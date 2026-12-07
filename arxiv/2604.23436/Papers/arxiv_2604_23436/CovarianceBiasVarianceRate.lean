module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.CovarianceBiasVariance

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Diagonalization, Four-Point Moments, and Bias Rate Helpers (Lemma B.11)

This module formalizes the spectral diagonalization, four-point stationary martingale moment
vanishing, four-fold index-reduction, and scalar bias rate lemmas for **Lemma B.11**
(`\label{appen:A4:lem3}`, `appendix.tex:1663–1779`) of Wang–Du–Na (`arXiv:2604.23436v2`), proved
under standard Lean axioms.

## Source correspondence

- Appendix B.11 (`appendix.tex`, lines 1665–1700): `transpose_mul_vecMulVec_mul`,
  `norm_le_one_of_transpose_mul_eq_one`, `norm_le_norm_conj_orthogonal`,
  `norm_sq_le_sum_sq_entries`, `sum_Icc_one_eq_sum_range`, `abs_mul4_le_sum_pow_four`,
  `sq_integral_le_integral_sq`, `integral_eta_two_eq`, `integral_eta_four_eq_zero`,
  `sum_four_cases_decomp`.
- Appendix B.11 (`appendix.tex`, lines 1715–1722): `bias_prod_avg_sq_bound`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section StationaryCovarianceHelpers

/-! ### 1. Orthogonal Diagonalization and Frobenius-Entry Norm Helpers -/

/-- Orthogonal conjugation of a rank-1 outer product `vecMulVec v v`. -/
theorem transpose_mul_vecMulVec_mul {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
    (Uᵀ * Matrix.vecMulVec v.ofLp v.ofLp * U) p q =
      (Uᵀ.toEuclideanLin v).ofLp p * (Uᵀ.toEuclideanLin v).ofLp q := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
  change ∑ a : Fin d, (∑ b : Fin d, U b p * (v.ofLp b * v.ofLp a)) * U a q =
    (∑ b : Fin d, U b p * v.ofLp b) * (∑ a : Fin d, U a q * v.ofLp a)
  calc ∑ a : Fin d, (∑ b : Fin d, U b p * (v.ofLp b * v.ofLp a)) * U a q
      = ∑ a : Fin d, ∑ b : Fin d, (U b p * v.ofLp b) * (U a q * v.ofLp a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b : Fin d, ∑ a : Fin d, (U b p * v.ofLp b) * (U a q * v.ofLp a) := Finset.sum_comm
    _ = (∑ b : Fin d, U b p * v.ofLp b) * (∑ a : Fin d, U a q * v.ofLp a) :=
        (Finset.sum_mul_sum _ _ _ _).symm

/-- An isometric matrix `U` (`Uᵀ * U = 1`) has `ℓ²` operator norm at most `1`. -/
theorem norm_le_one_of_transpose_mul_eq_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin d, ((U *ᵥ v.ofLp) i) ^ 2 ≤ ∑ i : Fin d, (v.ofLp i) ^ 2
  have hdot : ∑ i : Fin d, (U *ᵥ v.ofLp) i * (U *ᵥ v.ofLp) i =
      ∑ j : Fin d, v.ofLp j * v.ofLp j := by
    calc ∑ i : Fin d, (U *ᵥ v.ofLp) i * (U *ᵥ v.ofLp) i
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            (U i j * v.ofLp j) * (U i k * v.ofLp k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
      _ = ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
            (U i j * v.ofLp j) * (U i k * v.ofLp k) := Finset.sum_comm
      _ = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d,
            (U i j * v.ofLp j) * (U i k * v.ofLp k) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin d, ∑ k : Fin d, (∑ i : Fin d, Uᵀ j i * U i k) * (v.ofLp j * v.ofLp k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.transpose_apply]; ring
      _ = ∑ j : Fin d, ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j k * (v.ofLp j * v.ofLp k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Matrix.mul_apply, hU]
      _ = ∑ j : Fin d, v.ofLp j * v.ofLp j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.one_apply]
  simpa only [sq] using hdot.le

/-- Orthogonal invariance upper bound `‖M‖ ≤ ‖Uᵀ * M * U‖` (`appendix.tex:1675`). -/
theorem norm_le_norm_conj_orthogonal {d : ℕ} {U M : Matrix (Fin d) (Fin d) ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) : ‖M‖ ≤ ‖Uᵀ * M * U‖ := by
  have hU_le : ‖U‖ ≤ 1 := norm_le_one_of_transpose_mul_eq_one hU2
  have hUt_le : ‖Uᵀ‖ ≤ 1 :=
    norm_le_one_of_transpose_mul_eq_one (by rwa [Matrix.transpose_transpose])
  have hMeq : M = U * (Uᵀ * M * U) * Uᵀ := by
    calc M = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * M * U) * Uᵀ := by simp only [Matrix.mul_assoc]
  calc ‖M‖ = ‖U * (Uᵀ * M * U) * Uᵀ‖ := by conv_lhs => rw [hMeq]
    _ ≤ ‖U * (Uᵀ * M * U)‖ * ‖Uᵀ‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖Uᵀ * M * U‖) * ‖Uᵀ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Uᵀ * M * U‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hU_le (norm_nonneg _)) hUt_le (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖Uᵀ * M * U‖ := by ring

/-- Squared operator norm bounded by squared Frobenius norm (`appendix.tex:1676`). -/
theorem norm_sq_le_sum_sq_entries {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ p : Fin d, ∑ q : Fin d, (A p q) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ p : Fin d, ∑ q : Fin d, (A p q) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Matrix.l2_opNorm_def]
  have hop : ContinuousLinearMap.opNorm A.toEuclideanLin.toContinuousLinearMap ≤
      Real.sqrt (∑ p : Fin d, ∑ q : Fin d, (A p q) ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp ?_
    rw [mul_pow, Real.sq_sqrt hsum_nn, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    change ∑ p : Fin d, (A *ᵥ v.ofLp) p ^ 2 ≤ _
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q ↦ A p q) (fun q ↦ v.ofLp q)
  exact ((sq_le_sq₀ (ContinuousLinearMap.opNorm_nonneg _) (Real.sqrt_nonneg _)).mpr hop).trans_eq
    (Real.sq_sqrt hsum_nn)

/-- Reindexing `∑ i ∈ Finset.Icc 1 t, f i = ∑ m ∈ Finset.range t, f (m + 1)`. -/
theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, f i = ∑ m ∈ Finset.range t, f (m + 1) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Finset.sum_range_succ]

/-! ### 2. Fourth-Power Domination, Jensen, and Independence Helpers -/

/-- Four-factor product domination `|a * b * c * e| ≤ a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4`. -/
theorem abs_mul4_le_sum_pow_four (a b c e : ℝ) :
    |a * b * c * e| ≤ a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4 := by
  let u : ℝ := max (max |a| |b|) (max |c| |e|)
  have hu_nn : 0 ≤ u := le_trans (abs_nonneg a) ((le_max_left _ _).trans (le_max_left _ _))
  have ha : |a| ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  have hb : |b| ≤ u := (le_max_right _ _).trans (le_max_left _ _)
  have hc : |c| ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have he : |e| ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hprod : |a * b * c * e| ≤ u ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := mul_le_mul ha hb (abs_nonneg b) hu_nn
    have h2 := mul_le_mul h1 hc (abs_nonneg c) (mul_nonneg hu_nn hu_nn)
    have h3 := mul_le_mul h2 he (abs_nonneg e) (mul_nonneg (mul_nonneg hu_nn hu_nn) hu_nn)
    exact h3.trans_eq (by ring)
  have hpow4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
    have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  have hmax_le : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (max x y) ^ 4 ≤ x ^ 4 + y ^ 4 := fun x y hx hy ↦ by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; linarith [pow_nonneg hx 4]
    · rw [max_eq_left hyx]; linarith [pow_nonneg hy 4]
  have hu4 : u ^ 4 ≤ a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4 := by
    have h1 := hmax_le (max |a| |b|) (max |c| |e|)
      (le_trans (abs_nonneg a) (le_max_left _ _)) (le_trans (abs_nonneg c) (le_max_left _ _))
    have h2 := hmax_le |a| |b| (abs_nonneg a) (abs_nonneg b)
    have h3 := hmax_le |c| |e| (abs_nonneg c) (abs_nonneg e)
    rw [hpow4 a, hpow4 b] at h2
    rw [hpow4 c, hpow4 e] at h3
    dsimp [u]; linarith
  exact hprod.trans hu4

/-- Jensen inequality `(∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P` on a probability space. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_int : Integrable X P)
    (hX2_int : Integrable (fun ω ↦ X ω ^ 2) P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, X ω ∂P
  have hnn : 0 ≤ ∫ ω, (X ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (X ω - m) ^ 2) = fun ω ↦ (X ω ^ 2 - (2 * m) * X ω) + m ^ 2 := by
    ext ω; ring
  have h1 : Integrable (fun ω ↦ X ω ^ 2 - (2 * m) * X ω) P :=
    hX2_int.sub (hX_int.const_mul (2 * m))
  rw [hexp, integral_add h1 (integrable_const (m ^ 2)),
    integral_sub hX2_int (hX_int.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hnn
  change 0 ≤ (∫ ω, X ω ^ 2 ∂P) - 2 * m * m + m ^ 2 at hnn
  nlinarith

private lemma integral_mul_eq_mul_integral_of_filtration {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {M : ℕ}
    {X Y : Ω → ℝ} (hX : Measurable[ℱ M] X) (hY_m0 : Measurable[m0] Y)
    (hY_ind : Indep (MeasurableSpace.comap Y inferInstance) (ℱ M) P) :
    ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) := by
  have hX_m0 : Measurable[m0] X := hX.mono (ℱ.le M) le_rfl
  have hind_fun : ProbabilityTheory.IndepFun X Y P :=
    indep_of_indep_of_le_left hY_ind.symm (measurable_iff_comap_le.mp hX)
  exact hind_fun.integral_mul_eq_mul_integral hX_m0.aestronglyMeasurable
    hY_m0.aestronglyMeasurable

/-! ### 3. Coordinate Stationary Noise Moments and Four-Point Expectations -/

/-- Two-point covariance identity for independent mean-zero stationary coordinates
(`appendix.tex:1699`). -/
theorem integral_eta_two_eq {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0}
    {η : Fin d → ℕ → Ω → ℝ}
    (hη_meas : ∀ p k, Measurable[ℱ (k + 1)] (η p k))
    (hη_ind : ∀ p k, Indep (MeasurableSpace.comap (η p k) inferInstance) (ℱ k) P)
    (hη_mean : ∀ p k, ∫ ω, η p k ω ∂P = 0)
    (hη_cov : ∀ p q k, ∫ ω, η p k ω * η q k ω ∂P = ∫ ω, η p 0 ω * η q 0 ω ∂P)
    (p q : Fin d) (k₁ k₂ : ℕ) :
    ∫ ω, η p k₁ ω * η q k₂ ω ∂P = if k₁ = k₂ then ∫ ω, η p 0 ω * η q 0 ω ∂P else 0 := by
  by_cases hkeq : k₁ = k₂
  · subst hkeq; simp [hη_cov p q k₁]
  · simp only [hkeq, ↓reduceIte]
    rcases lt_or_gt_of_ne hkeq with hlt | hgt
    · rw [integral_mul_eq_mul_integral_of_filtration
          ((hη_meas p k₁).mono (ℱ.mono (Nat.succ_le_of_lt hlt)) le_rfl)
          ((hη_meas q k₂).mono (ℱ.le (k₂ + 1)) le_rfl) (hη_ind q k₂),
        hη_mean q k₂, mul_zero]
    · simp_rw [mul_comm (η p k₁ _)]
      rw [integral_mul_eq_mul_integral_of_filtration
          ((hη_meas q k₂).mono (ℱ.mono (Nat.succ_le_of_lt hgt)) le_rfl)
          ((hη_meas p k₁).mono (ℱ.le (k₁ + 1)) le_rfl) (hη_ind p k₁),
        hη_mean p k₁, mul_zero]

private lemma finset_card_two_fin4 {s : Finset (Fin 4)} (hs : s.card = 2) :
    ∃ r₁ r₂ : Fin 4, r₁ < r₂ ∧ s = {r₁, r₂} := by
  obtain ⟨r₁, r₂, hne, rfl⟩ := Finset.card_eq_two.mp hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨r₁, r₂, hlt, rfl⟩
  · exact ⟨r₂, r₁, hgt, Finset.pair_comm r₁ r₂⟩

/-- Vanishing of four-point expectations outside the three paired index configurations
(`appendix.tex:1734–1735`). -/
theorem integral_eta_four_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ_ind : ∀ k, Indep (MeasurableSpace.comap (θ k) inferInstance) (ℱ k) P)
    {η : Fin d → ℕ → Ω → ℝ}
    (hη_meas : ∀ p k, Measurable[ℱ (k + 1)] (η p k))
    (hη_comap : ∀ p k, Measurable[MeasurableSpace.comap (θ k) inferInstance] (η p k))
    (hη_ind : ∀ p k, Indep (MeasurableSpace.comap (η p k) inferInstance) (ℱ k) P)
    (hη_mean : ∀ p k, ∫ ω, η p k ω ∂P = 0)
    (hη_cov : ∀ p q k, ∫ ω, η p k ω * η q k ω ∂P = ∫ ω, η p 0 ω * η q 0 ω ∂P)
    (p q : Fin d) {k₁ k₁' k₂ k₂' : ℕ}
    (h1 : ¬ (k₁ = k₁' ∧ k₂ = k₂')) (h2 : ¬ (k₁ = k₂ ∧ k₁' = k₂'))
    (h3 : ¬ (k₁ = k₂' ∧ k₁' = k₂)) :
    ∫ ω, (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω) ∂P = 0 := by
  let idx : Fin 4 → ℕ := ![k₁, k₁', k₂, k₂']
  let coord : Fin 4 → Fin d := ![p, q, p, q]
  let M : ℕ := max (max k₁ k₁') (max k₂ k₂')
  have hle_M : ∀ r : Fin 4, idx r ≤ M := fun r ↦ by
    fin_cases r <;> dsimp [idx, M]
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let S_eq : Finset (Fin 4) := Finset.univ.filter fun r : Fin 4 ↦ idx r = M
  let S_lt : Finset (Fin 4) := Finset.univ.filter fun r : Fin 4 ↦ idx r < M
  have hnot_eq : Finset.univ.filter (fun r : Fin 4 ↦ ¬ idx r = M) = S_lt := by
    ext r
    simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hle_M r
    omega
  have hpart : ∀ ω, (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω) =
      (∏ r ∈ S_lt, η (coord r) (idx r) ω) * (∏ r ∈ S_eq, η (coord r) (idx r) ω) := fun ω ↦ by
    have h4 : (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω) =
        ∏ r : Fin 4, η (coord r) (idx r) ω := by
      simp [Fin.prod_univ_four, coord, idx]; ring
    rw [h4, mul_comm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r ↦ idx r = M),
      hnot_eq]
  let X : Ω → ℝ := fun ω ↦ ∏ r ∈ S_lt, η (coord r) (idx r) ω
  let Y : Ω → ℝ := fun ω ↦ ∏ r ∈ S_eq, η (coord r) (idx r) ω
  have hX_m : Measurable[ℱ M] X :=
    Finset.measurable_prod S_lt fun r hr ↦
      (hη_meas (coord r) (idx r)).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_filter.mp hr).2)) le_rfl
  have hY_cm : Measurable[MeasurableSpace.comap (θ M) inferInstance] Y :=
    Finset.measurable_prod S_eq fun r hr ↦ by
      have heq := (Finset.mem_filter.mp hr).2
      simpa only [heq] using hη_comap (coord r) M
  have hY_m0 : Measurable[m0] Y :=
    (Finset.measurable_prod S_eq fun r hr ↦ by
      have heq := (Finset.mem_filter.mp hr).2
      simpa only [heq] using hη_meas (coord r) M).mono (ℱ.le (M + 1)) le_rfl
  have hY_ind : Indep (MeasurableSpace.comap Y inferInstance) (ℱ M) P :=
    indep_of_indep_of_le_left (hθ_ind M) (measurable_iff_comap_le.mp hY_cm)
  have hsplit : ∫ ω, (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω) ∂P =
      (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) := by
    simp_rw [hpart]
    exact integral_mul_eq_mul_integral_of_filtration hX_m hY_m0 hY_ind
  rw [hsplit]
  have hcard_sum : S_eq.card + S_lt.card = 4 := by
    have hdisj : Disjoint S_eq S_lt :=
      Finset.disjoint_filter.mpr fun r _ h1' h2' ↦ by omega
    have hunion : S_eq ∪ S_lt = Finset.univ := by
      ext r
      simp only [S_eq, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := hle_M r
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcard_pos : 0 < S_eq.card := by
    rw [Finset.card_pos]
    rcases le_total (max k₁ k₁') (max k₂ k₂') with hm1 | hm2
    · rcases le_total k₂ k₂' with hk2 | hk2'
      · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx, M]; omega⟩⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx, M]; omega⟩⟩
    · rcases le_total k₁ k₁' with hk1 | hk1'
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx, M]; omega⟩⟩
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx, M]; omega⟩⟩
  have hcard_lt4 : S_eq.card < 4 := by
    by_contra hge
    have heq4 : S_eq = Finset.univ :=
      Finset.eq_univ_of_card S_eq (by rw [Fintype.card_fin]; omega)
    have hmem : ∀ r : Fin 4, r ∈ S_eq := fun r ↦ heq4.symm ▸ Finset.mem_univ r
    have h0 : idx 0 = M := (Finset.mem_filter.mp (hmem 0)).2
    have h1' : idx 1 = M := (Finset.mem_filter.mp (hmem 1)).2
    have h2' : idx 2 = M := (Finset.mem_filter.mp (hmem 2)).2
    have h3' : idx 3 = M := (Finset.mem_filter.mp (hmem 3)).2
    dsimp [idx] at h0 h1' h2' h3'
    exact h1 ⟨h0.trans h1'.symm, h2'.trans h3'.symm⟩
  have hcases : S_eq.card = 1 ∨ S_eq.card = 2 ∨ S_eq.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hc1
    have hY_eq : Y = η (coord r₀) (idx r₀) := by ext ω; simp [Y, hr₀]
    rw [hY_eq, hη_mean, mul_zero]
  · have hlt2 : S_lt.card = 2 := by omega
    obtain ⟨r₁, r₂, hr₁₂, hlt_eq⟩ := finset_card_two_fin4 hlt2
    have hX_eq : X = fun ω ↦ η (coord r₁) (idx r₁) ω * η (coord r₂) (idx r₂) ω := by
      ext ω; simp [X, hlt_eq, Finset.prod_pair hr₁₂.ne]
    by_cases hidx_eq : idx r₁ = idx r₂
    · exfalso
      have h_other : ∀ r : Fin 4, r ≠ r₁ → r ≠ r₂ → idx r = M := fun r hr1 hr2 ↦ by
        have hnot : r ∉ S_lt := by simp [hlt_eq, hr1, hr2]
        have hle := hle_M r
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        omega
      fin_cases r₁ <;> fin_cases r₂ <;> simp at hr₁₂
      · exact h1 ⟨hidx_eq, (h_other 2 (by decide) (by decide)).trans
          (h_other 3 (by decide) (by decide)).symm⟩
      · exact h2 ⟨hidx_eq, (h_other 1 (by decide) (by decide)).trans
          (h_other 3 (by decide) (by decide)).symm⟩
      · exact h3 ⟨hidx_eq, (h_other 1 (by decide) (by decide)).trans
          (h_other 2 (by decide) (by decide)).symm⟩
      · exact h3 ⟨(h_other 0 (by decide) (by decide)).trans
          (h_other 3 (by decide) (by decide)).symm, hidx_eq⟩
      · exact h2 ⟨(h_other 0 (by decide) (by decide)).trans
          (h_other 2 (by decide) (by decide)).symm, hidx_eq⟩
      · exact h1 ⟨(h_other 0 (by decide) (by decide)).trans
          (h_other 1 (by decide) (by decide)).symm, hidx_eq⟩
    · rw [hX_eq, integral_eta_two_eq hη_meas hη_ind hη_mean hη_cov _ _ _ _]
      simp [hidx_eq]
  · have hlt1 : S_lt.card = 1 := by omega
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hlt1
    have hX_eq : X = η (coord r₀) (idx r₀) := by ext ω; simp [X, hr₀]
    rw [hX_eq, hη_mean, zero_mul]

/-! ### 4. Four-Fold Sum Reduction and Bias Rate Bounds -/

private lemma sum_range_ite_eq {m a : ℕ} (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), if k = a then g k else 0) = if a < m + 1 then g a else 0 := by
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) a]
  simp only [Finset.mem_range]

private lemma sum_range_ite_lt {m₁ m₂ : ℕ} (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m₁ + 1), if k < m₂ + 1 then g k else 0) =
      ∑ k ∈ Finset.range (min m₁ m₂ + 1), g k := by
  rw [← Finset.sum_filter]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Reduction of a four-fold sum vanishing outside Cases 1–3 (`appendix.tex:1734–1774`). -/
theorem sum_four_cases_decomp (m₁ m₂ : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hzero : ∀ k₁ k₁' k₂ k₂', ¬ (k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂) →
      ¬ (k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂') → ¬ (k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂) →
      F k₁ k₁' k₂ k₂' = 0) :
    ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
      ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1), F k₁ k₁' k₂ k₂' =
      (∑ k ∈ Finset.range (min m₁ m₂ + 1), F k k k k) +
      (∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
        if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0) +
      (∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
        if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0) := by
  classical
  have hpt : ∀ k₁ k₁' k₂ k₂', F k₁ k₁' k₂ k₂' =
      (if k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0) +
      (if k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂' then F k₁ k₁' k₂ k₂' else 0) +
      (if k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₂' else 0) := by
    intro k₁ k₁' k₂ k₂'
    by_cases h1 : k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂ <;>
      by_cases h2 : k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂' <;>
      by_cases h3 : k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; ring
    · exfalso; omega
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hzero k₁ k₁' k₂ k₂' h1 h2 h3]
      ring
  have hsum_eq : ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
      ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1), F k₁ k₁' k₂ k₂' =
      ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
        ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
          ((if k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0) +
           (if k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂' then F k₁ k₁' k₂ k₂' else 0) +
           (if k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₂' else 0)) :=
    Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₁' _ ↦
      Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₂' _ ↦ hpt k₁ k₁' k₂ k₂'
  rw [hsum_eq]
  simp_rw [Finset.sum_add_distrib]
  have hs1 : (∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
      ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
        if k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0) =
      ∑ k ∈ Finset.range (min m₁ m₂ + 1), F k k k k := by
    have h1 : ∀ k₁ k₁' k₂, (∑ k₂' ∈ Finset.range (m₂ + 1),
        if k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0) =
        if k₂ < m₂ + 1 then (if k₁ = k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂ else 0) else 0 := by
      intro k₁ k₁' k₂
      rw [show (fun k₂' ↦ if k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0) =
          fun k₂' ↦ if k₂' = k₂ then (if k₁ = k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0)
            else 0 by ext k₂'; split_ifs <;> first | rfl | (exfalso; omega)]
      exact sum_range_ite_eq (fun k₂' ↦ if k₁ = k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0)
    have h2 : ∀ k₁ k₁', (∑ k₂ ∈ Finset.range (m₂ + 1),
        if k₂ < m₂ + 1 then (if k₁ = k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂ else 0) else 0) =
        if k₁ < m₂ + 1 then (if k₁ = k₁' then F k₁ k₁' k₁ k₁ else 0) else 0 := by
      intro k₁ k₁'
      rw [show (fun k₂ ↦ if k₂ < m₂ + 1 then
            (if k₁ = k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂ else 0) else 0) =
          fun k₂ ↦ if k₂ = k₁ then
            (if k₂ < m₂ + 1 then (if k₁ = k₁' then F k₁ k₁' k₂ k₂ else 0) else 0) else 0 by
        ext k₂; split_ifs <;> first | rfl | (exfalso; omega)]
      rw [sum_range_ite_eq (fun k₂ ↦
        if k₂ < m₂ + 1 then (if k₁ = k₁' then F k₁ k₁' k₂ k₂ else 0) else 0)]
      split_ifs <;> rfl
    have h3 : ∀ k₁ ∈ Finset.range (m₁ + 1), (∑ k₁' ∈ Finset.range (m₁ + 1),
        if k₁ < m₂ + 1 then (if k₁ = k₁' then F k₁ k₁' k₁ k₁ else 0) else 0) =
        if k₁ < m₂ + 1 then F k₁ k₁ k₁ k₁ else 0 := by
      intro k₁ hk₁
      have hk1 : k₁ < m₁ + 1 := Finset.mem_range.mp hk₁
      rw [show (fun k₁' ↦ if k₁ < m₂ + 1 then (if k₁ = k₁' then F k₁ k₁' k₁ k₁ else 0) else 0) =
          fun k₁' ↦ if k₁' = k₁ then (if k₁ < m₂ + 1 then F k₁ k₁' k₁ k₁ else 0) else 0 by
        ext k₁'; split_ifs <;> first | rfl | (exfalso; omega)]
      rw [sum_range_ite_eq (fun k₁' ↦ if k₁ < m₂ + 1 then F k₁ k₁' k₁ k₁ else 0)]
      exact ite_eq_left hk1
    simp_rw [h1, h2]
    rw [Finset.sum_congr rfl h3]
    exact sum_range_ite_lt (fun k₁ ↦ F k₁ k₁ k₁ k₁)
  have hs2 : (∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
      ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
        if k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂' then F k₁ k₁' k₂ k₂' else 0) =
      ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
        if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0 := by
    have h1 : ∀ k₁ k₁' k₂, (∑ k₂' ∈ Finset.range (m₂ + 1),
        if k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂' then F k₁ k₁' k₂ k₂' else 0) =
        if k₁' < m₂ + 1 then (if k₁ ≠ k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₁' else 0) else 0 := by
      intro k₁ k₁' k₂
      rw [show (fun k₂' ↦ if k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂' then F k₁ k₁' k₂ k₂' else 0) =
          fun k₂' ↦ if k₂' = k₁' then (if k₁ ≠ k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0)
            else 0 by ext k₂'; split_ifs <;> first | rfl | (exfalso; omega)]
      exact sum_range_ite_eq (fun k₂' ↦ if k₁ ≠ k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₂' else 0)
    have h2 : ∀ k₁ k₁', (∑ k₂ ∈ Finset.range (m₂ + 1),
        if k₁' < m₂ + 1 then (if k₁ ≠ k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₁' else 0) else 0) =
        if k₁ < m₂ + 1 then
          (if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0) else 0) else 0 := by
      intro k₁ k₁'
      rw [show (fun k₂ ↦ if k₁' < m₂ + 1 then
            (if k₁ ≠ k₁' ∧ k₁ = k₂ then F k₁ k₁' k₂ k₁' else 0) else 0) =
          fun k₂ ↦ if k₂ = k₁ then
            (if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₂ k₁' else 0) else 0) else 0 by
        ext k₂; split_ifs <;> first | rfl | (exfalso; omega)]
      exact sum_range_ite_eq (fun k₂ ↦
        if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₂ k₁' else 0) else 0)
    simp_rw [h1, h2]
    calc (∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
            if k₁ < m₂ + 1 then
              (if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0) else 0) else 0)
        = ∑ k₁ ∈ Finset.range (m₁ + 1),
            if k₁ < m₂ + 1 then
              (∑ k₁' ∈ Finset.range (m₁ + 1),
                if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0) else 0) else 0 :=
          Finset.sum_congr rfl fun k₁ _ ↦ by split_ifs <;> simp
      _ = ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1),
            ∑ k₁' ∈ Finset.range (m₁ + 1),
              if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0) else 0 :=
          sum_range_ite_lt (fun k₁ ↦ ∑ k₁' ∈ Finset.range (m₁ + 1),
            if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0) else 0)
      _ = ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
            if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0 :=
          Finset.sum_congr rfl fun k₁ _ ↦
            sum_range_ite_lt (fun k₁' ↦ if k₁ ≠ k₁' then F k₁ k₁' k₁ k₁' else 0)
  have hs3 : (∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
      ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
        if k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₂' else 0) =
      ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
        if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0 := by
    have h1 : ∀ k₁ k₁' k₂, (∑ k₂' ∈ Finset.range (m₂ + 1),
        if k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₂' else 0) =
        if k₁ < m₂ + 1 then (if k₁ ≠ k₁' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₁ else 0) else 0 := by
      intro k₁ k₁' k₂
      rw [show (fun k₂' ↦ if k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₂' else 0) =
          fun k₂' ↦ if k₂' = k₁ then (if k₁ ≠ k₁' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₂' else 0)
            else 0 by ext k₂'; split_ifs <;> first | rfl | (exfalso; omega)]
      exact sum_range_ite_eq (fun k₂' ↦ if k₁ ≠ k₁' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₂' else 0)
    have h2 : ∀ k₁ k₁', (∑ k₂ ∈ Finset.range (m₂ + 1),
        if k₁ < m₂ + 1 then (if k₁ ≠ k₁' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₁ else 0) else 0) =
        if k₁ < m₂ + 1 then
          (if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0) else 0) else 0 := by
      intro k₁ k₁'
      rw [show (fun k₂ ↦ if k₁ < m₂ + 1 then
            (if k₁ ≠ k₁' ∧ k₁' = k₂ then F k₁ k₁' k₂ k₁ else 0) else 0) =
          fun k₂ ↦ if k₂ = k₁' then
            (if k₁ < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₂ k₁ else 0) else 0) else 0 by
        ext k₂; split_ifs <;> first | rfl | (exfalso; omega)]
      rw [sum_range_ite_eq (fun k₂ ↦
        if k₁ < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₂ k₁ else 0) else 0)]
      split_ifs <;> rfl
    simp_rw [h1, h2]
    calc (∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
            if k₁ < m₂ + 1 then
              (if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0) else 0) else 0)
        = ∑ k₁ ∈ Finset.range (m₁ + 1),
            if k₁ < m₂ + 1 then
              (∑ k₁' ∈ Finset.range (m₁ + 1),
                if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0) else 0) else 0 :=
          Finset.sum_congr rfl fun k₁ _ ↦ by split_ifs <;> simp
      _ = ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1),
            ∑ k₁' ∈ Finset.range (m₁ + 1),
              if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0) else 0 :=
          sum_range_ite_lt (fun k₁ ↦ ∑ k₁' ∈ Finset.range (m₁ + 1),
            if k₁' < m₂ + 1 then (if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0) else 0)
      _ = ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
            if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0 :=
          Finset.sum_congr rfl fun k₁ _ ↦
            sum_range_ite_lt (fun k₁' ↦ if k₁ ≠ k₁' then F k₁ k₁' k₁' k₁ else 0)
  rw [hs1, hs2, hs3]

/-- Squared bias bound (`Term II`, `\eqref{appen:A4:equ8}`, `appendix.tex:1716–1722`). -/
theorem bias_prod_avg_sq_bound {C_φ φ lam_p lam_q Xi_pq : ℝ} (hC : 0 < C_φ)
    (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1) (hlamp : 0 < lam_p) (hlamq : 0 < lam_q) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ((1 / (t : ℝ)) *
          ∑ m ∈ Finset.range t,
            ((1 / stepSize C_φ φ m) *
              ∑ k ∈ Finset.range (m + 1),
                scalarStepProd (stepSize C_φ φ) lam_p (k + 1) (m + 1) *
                  scalarStepProd (stepSize C_φ φ) lam_q (k + 1) (m + 1) *
                  (stepSize C_φ φ k) ^ 2 * Xi_pq) -
          Xi_pq / (lam_p + lam_q)) ^ 2 ≤
        C / ((t : ℝ) * stepSize C_φ φ t) := by
  have hφ0 : 0 < φ := by linarith
  obtain ⟨C_b, hCb, hb_bd⟩ := bias_prod_sum_stepSize_bound hC hφ1 hφ2 hlamp hlamq
  obtain ⟨C_avg, hCavg, havg_bd⟩ := avg_inv_mul_stepSize_le hC hφ1 hφ2
  let B_sum : ℕ → ℝ := fun m ↦
    (1 / stepSize C_φ φ m) *
      ∑ k ∈ Finset.range (m + 1),
        scalarStepProd (stepSize C_φ φ) lam_p (k + 1) (m + 1) *
          scalarStepProd (stepSize C_φ φ) lam_q (k + 1) (m + 1) *
          (stepSize C_φ φ k) ^ 2
  let d₀ : ℝ := |B_sum 0 - 1 / (lam_p + lam_q)|
  let C_lin : ℝ := |Xi_pq| * (d₀ * C_φ + 2 * C_b * C_avg) + 1
  refine ⟨C_lin ^ 2 * (2 / C_φ), by positivity, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hφt_pos : 0 < stepSize C_φ φ t := stepSize_pos hC t
  have hφt_le : stepSize C_φ φ t ≤ C_φ :=
    (stepSize_antitone hC.le hφ0.le (Nat.zero_le t)).trans_eq (by simp [stepSize_def])
  have hterm : ∀ m ∈ Finset.range t,
      |B_sum m - 1 / (lam_p + lam_q)| ≤
        (if m = 0 then d₀ else 0) +
          2 * C_b * (1 / (((m : ℝ) + 1) * stepSize C_φ φ m)) := fun m _ ↦ by
    by_cases hm : m = 0
    · subst hm
      have hφ0_pos : 0 < stepSize C_φ φ 0 := stepSize_pos hC 0
      simp only [↓reduceIte, CharP.cast_eq_zero, zero_add, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hφm_pos : 0 < stepSize C_φ φ m := stepSize_pos hC m
      have hb := hb_bd m hm1
      have hprod_eq : (1 / stepSize C_φ φ m) *
          ∑ k ∈ Finset.range (m + 1),
            (∏ l ∈ Finset.Ico (k + 1) (m + 1),
              (1 - stepSize C_φ φ l * lam_p) * (1 - stepSize C_φ φ l * lam_q)) *
              (stepSize C_φ φ k) ^ 2 = B_sum m := by
        dsimp [B_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [scalarStepProd_def, scalarStepProd_def, Finset.prod_mul_distrib]
      rw [hprod_eq] at hb
      have hratio : C_b / ((m : ℝ) * stepSize C_φ φ m) ≤
          2 * C_b * (1 / (((m : ℝ) + 1) * stepSize C_φ φ m)) := by
        rw [mul_one_div, div_le_div_iff₀ (mul_pos hm_pos hφm_pos) (mul_pos (by positivity) hφm_pos)]
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith [mul_pos hCb hφm_pos]
      simp only [hm, ↓reduceIte, zero_add]
      exact hb.trans hratio
  have hlin_bd : |(1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (B_sum m * Xi_pq) -
      Xi_pq / (lam_p + lam_q)| ≤ C_lin / ((t : ℝ) * stepSize C_φ φ t) := by
    have hrewrite : (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (B_sum m * Xi_pq) -
        Xi_pq / (lam_p + lam_q) =
        Xi_pq * ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (B_sum m - 1 / (lam_p + lam_q))) := by
      have hcard : (1 / (t : ℝ)) * ∑ _m ∈ Finset.range t, (1 / (lam_p + lam_q)) =
          1 / (lam_p + lam_q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ht_pos.ne']
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, hcard]; ring
    rw [hrewrite, abs_mul]
    have hsum_le : ∑ m ∈ Finset.range t, |B_sum m - 1 / (lam_p + lam_q)| ≤
        d₀ + 2 * C_b * ∑ m ∈ Finset.range t, 1 / (((m : ℝ) + 1) * stepSize C_φ φ m) := by
      calc ∑ m ∈ Finset.range t, |B_sum m - 1 / (lam_p + lam_q)|
          ≤ ∑ m ∈ Finset.range t, ((if m = 0 then d₀ else 0) +
              2 * C_b * (1 / (((m : ℝ) + 1) * stepSize C_φ φ m))) :=
            Finset.sum_le_sum hterm
        _ = (∑ m ∈ Finset.range t, if m = 0 then d₀ else 0) +
              2 * C_b * ∑ m ∈ Finset.range t, 1 / (((m : ℝ) + 1) * stepSize C_φ φ m) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ d₀ + 2 * C_b * ∑ m ∈ Finset.range t, 1 / (((m : ℝ) + 1) * stepSize C_φ φ m) := by
            have ht_ne : t ≠ 0 := by omega
            have h0 : (∑ m ∈ Finset.range t, if m = 0 then d₀ else 0) = d₀ := by
              rw [Finset.sum_ite_eq' (Finset.range t) 0]
              simp [Nat.pos_of_ne_zero ht_ne]
            rw [h0]
    have hinv_t : (1 / (t : ℝ)) * d₀ ≤ (d₀ * C_φ) / ((t : ℝ) * stepSize C_φ φ t) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ ht_pos (mul_pos ht_pos hφt_pos)]
      have hd₀_nn : 0 ≤ d₀ := abs_nonneg _
      have hmul_le : d₀ * ((t : ℝ) * stepSize C_φ φ t) ≤ d₀ * ((t : ℝ) * C_φ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφt_le ht_pos.le) hd₀_nn
      linarith
    have havg := mul_le_mul_of_nonneg_left (havg_bd t ht) (by positivity : 0 ≤ 2 * C_b)
    have habs_sum : |(1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (B_sum m - 1 / (lam_p + lam_q))| ≤
        (d₀ * C_φ + 2 * C_b * C_avg) / ((t : ℝ) * stepSize C_φ φ t) := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr ht_pos)]
      calc (1 / (t : ℝ)) * |∑ m ∈ Finset.range t, (B_sum m - 1 / (lam_p + lam_q))|
          ≤ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, |B_sum m - 1 / (lam_p + lam_q)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (t : ℝ)) * (d₀ +
              2 * C_b * ∑ m ∈ Finset.range t, 1 / (((m : ℝ) + 1) * stepSize C_φ φ m)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (1 / (t : ℝ)) * d₀ +
              2 * C_b * ((1 / (t : ℝ)) *
                ∑ m ∈ Finset.range t, 1 / (((m : ℝ) + 1) * stepSize C_φ φ m)) := by ring
        _ ≤ (d₀ * C_φ) / ((t : ℝ) * stepSize C_φ φ t) +
              2 * C_b * (C_avg / ((t : ℝ) * stepSize C_φ φ t)) := by linarith
        _ = (d₀ * C_φ + 2 * C_b * C_avg) / ((t : ℝ) * stepSize C_φ φ t) := by ring
    calc |Xi_pq| * |(1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (B_sum m - 1 / (lam_p + lam_q))|
        ≤ |Xi_pq| * ((d₀ * C_φ + 2 * C_b * C_avg) / ((t : ℝ) * stepSize C_φ φ t)) :=
          mul_le_mul_of_nonneg_left habs_sum (abs_nonneg _)
      _ = (|Xi_pq| * (d₀ * C_φ + 2 * C_b * C_avg)) / ((t : ℝ) * stepSize C_φ φ t) := by ring
      _ ≤ C_lin / ((t : ℝ) * stepSize C_φ φ t) :=
          div_le_div_of_nonneg_right (by dsimp [C_lin]; linarith) (by positivity)
  have htφ_ge : C_φ / 2 ≤ (t : ℝ) * stepSize C_φ φ t := by
    rw [stepSize_def]
    have hpow : ((t : ℝ) + 1) ^ φ ≤ 2 * (t : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (t : ℝ) + 1) hφ2.le
      rw [Real.rpow_one] at h1
      linarith
    have hp_pos : 0 < ((t : ℝ) + 1) ^ φ := Real.rpow_pos_of_pos (by positivity) φ
    rw [mul_div_assoc', div_le_div_iff₀ two_pos hp_pos]
    nlinarith
  have hsq : (C_lin / ((t : ℝ) * stepSize C_φ φ t)) ^ 2 ≤
      (C_lin ^ 2 * (2 / C_φ)) / ((t : ℝ) * stepSize C_φ φ t) := by
    have htφ_pos : 0 < (t : ℝ) * stepSize C_φ φ t := mul_pos ht_pos hφt_pos
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos htφ_pos) htφ_pos]
    have h1 : 1 ≤ (2 / C_φ) * ((t : ℝ) * stepSize C_φ φ t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC]; linarith
    calc C_lin ^ 2 * ((t : ℝ) * stepSize C_φ φ t)
        ≤ C_lin ^ 2 * ((2 / C_φ) * ((t : ℝ) * stepSize C_φ φ t)) *
            ((t : ℝ) * stepSize C_φ φ t) := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg C_lin)
          nlinarith
      _ = C_lin ^ 2 * (2 / C_φ) * ((t : ℝ) * stepSize C_φ φ t) ^ 2 := by ring
  have hgoal_eq : (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
      ((1 / stepSize C_φ φ m) * ∑ k ∈ Finset.range (m + 1),
        scalarStepProd (stepSize C_φ φ) lam_p (k + 1) (m + 1) *
          scalarStepProd (stepSize C_φ φ) lam_q (k + 1) (m + 1) *
          (stepSize C_φ φ k) ^ 2 * Xi_pq) =
      (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (B_sum m * Xi_pq) := by
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [B_sum]; rw [← Finset.sum_mul]; ring
  rw [hgoal_eq, ← sq_abs]
  exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlin_bd).trans hsq

end StationaryCovarianceHelpers

end Papers.arxiv_2604_23436
