module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.SporadicIdentities

/-!
# Column-Stochastic Expected and Sporadic Contraction for `Spod-GT`

Formalization of `Lemma B.3(ii)` (`lemma:expected_contraction`) and `Lemma B.4(ii)`
(`lemma:sporadic_contraction`) of `arXiv:2602.00791v1`, proving deterministic expected
`π̂`-weighted contraction for `B̂`, mean-square sporadic consensus contraction for `B̂^(k)` in
expectation, and the polynomial link-probability threshold bound guaranteeing
`ρ̂_{0,B} ≤ (1 - ρ̂_B) / 2` (`ρ̃_B < 1`).

## Main declarations

* `expectedCol_contraction`, `expectedCol_contraction_integral`: deterministic and `L²`-integral
  `π̂`-weighted contraction bounds for `B̂` (`Lemma B.3(ii)`).
* `sporadicCol_contraction`, `sporadicCol_Y_contraction`: mean-square sporadic contraction bounds
  for `B̂^(k)` (`Lemma B.4(ii)`).
* `rho0B_le_half_sub_rhoHatB`, `rhoTildeB_lt_one_of_rHatB_le`: communication probability
  threshold bounds under `r̂_B ≤ p̂_{ij}`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemmas B.3(ii), B.4(ii)`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section ExpectedColContraction

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `Lemma B.3(ii)`: expected column-stochastic mixing matrix `B̂` contracts the `π̂`-weighted
scaled tracking deviation by `ρ̂_B ∈ [0, 1)`. -/
theorem expectedCol_contraction (R_B : Matrix.DirectedRouting M.B)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, expectedColMatrix M S.pHat i j • y j) -
          (m : ℝ) • meanVec y) ≤
      rhoHatB S R_B *
        weightedRowNormSq (piHat S) (fun i ↦ (piHat S i)⁻¹ • y i - (m : ℝ) • meanVec y) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  have hsum : (m : ℝ) • meanVec y = ∑ j, y j := by
    rw [meanVec_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  rw [hsum, rhoHatB_def, ← expectedColRouting_maxLength S R_B,
    ← expectedColRouting_maxEdgeUtility S R_B]
  simpa only [weightedRowNormSq_def] using
    Matrix.sum_weighted_norm_sub_sq_colStochastic_le
      (expectedColMatrix_mem_colStochastic M (fun i j ↦ (S.pHat_pos i j).le) S.pHat_le_one)
      (expectedColMatrix_diag_pos M S.pHat_le_one)
      (piHat_pos S) (piHat_sum S) (piHat_mulVec S)
      (expectedColRouting S R_B) y

/-- Integral form of `Lemma B.3(ii)` for square-integrable tracking vectors. -/
lemma expectedCol_contraction_integral (R_B : Matrix.DirectedRouting M.B)
    {y : Ω → Fin m → EuclideanSpace ℝ (Fin n)} (hy_mem : ∀ j, MemLp (fun ω ↦ y ω j) 2 μ) :
    ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, expectedColMatrix M S.pHat i j • y ω j) -
          (m : ℝ) • meanVec (y ω)) ∂μ ≤
      rhoHatB S R_B *
        ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) ∂μ := by
  have _ := S.prob
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  have hmean_mem : MemLp (fun ω ↦ (m : ℝ) • meanVec (y ω)) 2 μ := by
    simp_rw [meanVec_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    exact memLp_finsetSum Finset.univ fun j _ ↦ hy_mem j
  have hlhs_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • (∑ j, expectedColMatrix M S.pHat i j • y ω j) -
        (m : ℝ) • meanVec (y ω))) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((((memLp_finsetSum Finset.univ fun j _ ↦
        (hy_mem j).const_smul (expectedColMatrix M S.pHat i j)).const_smul
          (piHat S i)⁻¹).sub hmean_mem).integrable_norm_pow two_ne_zero).const_mul _
  have hrhs_int : Integrable (fun ω ↦ rhoHatB S R_B * weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω))) μ :=
    (integrable_finsetSum _ fun i _ ↦
      ((((hy_mem i).const_smul (piHat S i)⁻¹).sub hmean_mem).integrable_norm_pow
        two_ne_zero).const_mul _).const_mul _
  calc ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • (∑ j, expectedColMatrix M S.pHat i j • y ω j) -
            (m : ℝ) • meanVec (y ω)) ∂μ
      ≤ ∫ ω, rhoHatB S R_B * weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) ∂μ :=
          integral_mono hlhs_int hrhs_int fun ω ↦ expectedCol_contraction S R_B (y ω)
    _ = rhoHatB S R_B * ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) ∂μ :=
          integral_const_mul _ _

end ExpectedColContraction

section SporadicColContraction

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `Lemma B.4(ii)` contraction bound: for any `ℋ_k`-measurable `L²` vector family `y`,
`E[‖Λ_{π̂}⁻¹ B̂^(k) y - m 1 ȳ‖_{π̂}^2] ≤ (ρ̂_B + ρ̂_{0,B}) E[‖Λ_{π̂}⁻¹ y - m 1 ȳ‖_{π̂}^2] +
m^2 ρ̂_{0,B} E[‖ȳ‖^2]`. -/
theorem sporadicCol_contraction (R_B : Matrix.DirectedRouting M.B) (k : ℕ)
    {y : Ω → Fin m → EuclideanSpace ℝ (Fin n)} (hy_mem : ∀ j, MemLp (fun ω ↦ y ω j) 2 μ)
    (hy_meas : ∀ j, StronglyMeasurable[S.ℋ k] (fun ω ↦ y ω j)) :
    ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • y ω j) -
          (m : ℝ) • meanVec (y ω)) ∂μ ≤
      (rhoHatB S R_B + rho0B S) *
        ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) ∂μ +
        (m : ℝ) ^ 2 * rho0B S * ∫ ω, ‖meanVec (y ω)‖ ^ 2 ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let u : Ω → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun ω i ↦ ∑ j, sporadicColMatrix M (S.vHat k ω) i j • y ω j
  let v : Ω → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun ω i ↦ ∑ j, expectedColMatrix M S.pHat i j • y ω j
  have hu_mem : ∀ i, MemLp (fun ω ↦ u ω i) 2 μ := fun i ↦
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (hy_mem j)
  have hv_mem : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ := fun i ↦
    memLp_finsetSum Finset.univ fun j _ ↦ (hy_mem j).const_smul (expectedColMatrix M S.pHat i j)
  have hmean_u : ∀ ω, meanVec (u ω) = meanVec (y ω) := fun ω ↦ by
    have hsto := sporadicColMatrix_mem_colStochastic M
      (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).1)
      (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).2)
    rw [meanVec_def, meanVec_def]
    congr 1
    simp_rw [u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hsto j, one_smul]
  have hmean_v : ∀ ω, meanVec (v ω) = meanVec (y ω) := fun ω ↦ by
    have hsto := expectedColMatrix_mem_colStochastic M
      (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one
    rw [meanVec_def, meanVec_def]
    congr 1
    simp_rw [v]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hsto j, one_smul]
  have hmean_mem : MemLp (fun ω ↦ meanVec (y ω)) 2 μ := by
    rw [show (fun ω ↦ meanVec (y ω)) = fun ω ↦ (m : ℝ)⁻¹ • ∑ j, y ω j from rfl]
    exact (memLp_finsetSum Finset.univ fun j _ ↦ hy_mem j).const_smul (m : ℝ)⁻¹
  have hmean_sq_int : Integrable (fun ω ↦ (m : ℝ) ^ 2 * ‖meanVec (y ω)‖ ^ 2) μ :=
    (hmean_mem.integrable_norm_pow two_ne_zero).const_mul _
  have hu_pi_int : Integrable (fun ω ↦ weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (u ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((hu_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hv_pi_int : Integrable (fun ω ↦ weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (v ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((hv_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hy_pi_int : Integrable (fun ω ↦ weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (y ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((hy_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hlhs_eq : ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • u ω i - (m : ℝ) • meanVec (y ω)) ∂μ =
      (∑ i, (piHat S i)⁻¹ * ∫ ω, ‖u ω i‖ ^ 2 ∂μ) -
        ∫ ω, (m : ℝ) ^ 2 * ‖meanVec (y ω)‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • u ω i - (m : ℝ) • meanVec (y ω)) =
        weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (u ω) - (m : ℝ) ^ 2 * ‖meanVec (y ω)‖ ^ 2 :=
      fun ω ↦ by
        have := weightedRowNormSq_piInv_sub_mean_eq S (u ω)
        rwa [hmean_u ω] at this
    simp_rw [hpt, integral_sub hu_pi_int hmean_sq_int, weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ ((hu_mem i).integrable_norm_pow two_ne_zero).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hv_eq : ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • v ω i - (m : ℝ) • meanVec (y ω)) ∂μ =
      (∑ i, (piHat S i)⁻¹ * ∫ ω, ‖v ω i‖ ^ 2 ∂μ) -
        ∫ ω, (m : ℝ) ^ 2 * ‖meanVec (y ω)‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • v ω i - (m : ℝ) • meanVec (y ω)) =
        weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (v ω) - (m : ℝ) ^ 2 * ‖meanVec (y ω)‖ ^ 2 :=
      fun ω ↦ by
        have := weightedRowNormSq_piInv_sub_mean_eq S (v ω)
        rwa [hmean_v ω] at this
    simp_rw [hpt, integral_sub hv_pi_int hmean_sq_int, weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ ((hv_mem i).integrable_norm_pow two_ne_zero).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hcol_sum : ∑ i, (piHat S i)⁻¹ * ∫ ω, ‖u ω i‖ ^ 2 ∂μ =
      (∑ i, (piHat S i)⁻¹ * ∫ ω, ‖v ω i‖ ^ 2 ∂μ) +
        ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
          ((piHat S l)⁻¹ + (piHat S i)⁻¹) * (M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) *
            ∫ ω, ‖y ω i‖ ^ 2 ∂μ := by
    have hterm : ∀ i, (piHat S i)⁻¹ * ∫ ω, ‖u ω i‖ ^ 2 ∂μ =
        (piHat S i)⁻¹ * ∫ ω, ‖v ω i‖ ^ 2 ∂μ +
          (piHat S i)⁻¹ * ((∑ l ∈ Finset.univ.filter (· ≠ i),
            M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) * ∫ ω, ‖y ω i‖ ^ 2 ∂μ) +
          ∑ j ∈ Finset.univ.filter (· ≠ i),
            (piHat S i)⁻¹ * (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
              ∫ ω, ‖y ω j‖ ^ 2 ∂μ := fun i ↦ by
      rw [show ∫ ω, ‖u ω i‖ ^ 2 ∂μ = ∫ ω, ‖∑ j, sporadicColMatrix M (S.vHat k ω) i j • y ω j‖ ^ 2 ∂μ
        from rfl, integral_sporadicCol_mul_norm_sq S k i hy_mem hy_meas]
      simp only [v, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    have hswap : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
          (piHat S i)⁻¹ * (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖y ω j‖ ^ 2 ∂μ =
        ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
          (piHat S l)⁻¹ * (M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) *
            ∫ ω, ‖y ω i‖ ^ 2 ∂μ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hli : l = i
      · simp [hli]
      · simp [hli, Ne.symm hli]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  let supB : ℝ := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
    M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
  have hsupB_le : ∀ l i, M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i) ≤ supB := fun l i ↦
    Finset.le_sup' (f := fun e : Fin m × Fin m ↦
      M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) (Finset.mem_univ (l, i))
  have hpi_max : 0 < Matrix.maxVecEntry (piHat S) := Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
  have hpi_min : 0 < Matrix.minVecEntry (piHat S) := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hvar_le : ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
        ((piHat S l)⁻¹ + (piHat S i)⁻¹) * (M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) *
          ∫ ω, ‖y ω i‖ ^ 2 ∂μ ≤
      rho0B S * ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (y ω) ∂μ := by
    have hy_sum_eq : ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (y ω) ∂μ =
        ∑ i, (piHat S i)⁻¹ * ∫ ω, ‖y ω i‖ ^ 2 ∂μ := by
      simp_rw [weightedRowNormSq_def]
      rw [integral_finsetSum _ fun i _ ↦
        ((hy_mem i).integrable_norm_pow two_ne_zero).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [hy_sum_eq, rho0B_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcard : ((Finset.univ.filter (· ≠ i) : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
      have hm1 : 1 ≤ m := by have hm := M.hm; omega
      rw [show Finset.univ.filter (· ≠ i) = Finset.univ.erase i by
        ext l; simp [Finset.mem_erase, ne_comm], Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm1, Nat.cast_one]
    have hpi_inv_le : ∀ l : Fin m, (piHat S l)⁻¹ + (piHat S i)⁻¹ ≤
        2 * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) * (piHat S i)⁻¹ :=
      fun l ↦ by
        have h1 : (piHat S l)⁻¹ ≤ (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            (piHat S i)⁻¹ := by
          have ha : (piHat S l)⁻¹ ≤ (Matrix.minVecEntry (piHat S))⁻¹ :=
            inv_anti₀ hpi_min (Matrix.minVecEntry_le (piHat S) l)
          have hb : 1 ≤ Matrix.maxVecEntry (piHat S) / piHat S i :=
            (one_le_div (piHat_pos S i)).mpr (Matrix.le_maxVecEntry (piHat S) i)
          calc (piHat S l)⁻¹ ≤ (Matrix.minVecEntry (piHat S))⁻¹ * 1 := by simpa using ha
            _ ≤ (Matrix.minVecEntry (piHat S))⁻¹ * (Matrix.maxVecEntry (piHat S) / piHat S i) :=
                mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpi_min.le)
            _ = (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) * (piHat S i)⁻¹ := by
                ring
        have h2 : (piHat S i)⁻¹ ≤ (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            (piHat S i)⁻¹ := by
          have hb : 1 ≤ Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S) :=
            (one_le_div hpi_min).mpr (Matrix.minVecEntry_le_maxVecEntry (piHat S))
          calc (piHat S i)⁻¹ = 1 * (piHat S i)⁻¹ := (one_mul _).symm
            _ ≤ (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) * (piHat S i)⁻¹ :=
                mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (piHat_pos S i).le)
        linarith
    calc ∑ l ∈ Finset.univ.filter (· ≠ i),
          ((piHat S l)⁻¹ + (piHat S i)⁻¹) * (M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) *
            ∫ ω, ‖y ω i‖ ^ 2 ∂μ
        ≤ ∑ _ ∈ Finset.univ.filter (· ≠ i),
            2 * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) * (piHat S i)⁻¹ *
              supB * ∫ ω, ‖y ω i‖ ^ 2 ∂μ := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_
            (integral_nonneg fun ω ↦ sq_nonneg _)
          exact mul_le_mul (hpi_inv_le l) (hsupB_le l i)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos l i).le)
              (sub_nonneg.mpr (S.pHat_le_one l i)))
            (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hpi_max.le hpi_min.le))
              (inv_nonneg.mpr (piHat_pos S i).le))
      _ = 2 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            supB * ((piHat S i)⁻¹ * ∫ ω, ‖y ω i‖ ^ 2 ∂μ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hy_pi_eq : ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (y ω) ∂μ =
      (∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) ∂μ) +
        (m : ℝ) ^ 2 * ∫ ω, ‖meanVec (y ω)‖ ^ 2 ∂μ := by
    have hsub := integral_sub hy_pi_int hmean_sq_int
    have hid : ∀ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (y ω) -
          (m : ℝ) ^ 2 * ‖meanVec (y ω)‖ ^ 2 =
        weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) := fun ω ↦
      (weightedRowNormSq_piInv_sub_mean_eq S (y ω)).symm
    simp_rw [hid] at hsub
    rw [integral_const_mul] at hsub
    linarith
  calc ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • u ω i - (m : ℝ) • meanVec (y ω)) ∂μ
      = (∑ i, (piHat S i)⁻¹ * ∫ ω, ‖v ω i‖ ^ 2 ∂μ -
            ∫ ω, (m : ℝ) ^ 2 * ‖meanVec (y ω)‖ ^ 2 ∂μ) +
          ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
            ((piHat S l)⁻¹ + (piHat S i)⁻¹) * (M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) *
              ∫ ω, ‖y ω i‖ ^ 2 ∂μ := by rw [hlhs_eq, hcol_sum]; ring
    _ = ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • v ω i - (m : ℝ) • meanVec (y ω)) ∂μ +
          ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
            ((piHat S l)⁻¹ + (piHat S i)⁻¹) * (M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) *
              ∫ ω, ‖y ω i‖ ^ 2 ∂μ := by rw [← hv_eq]
    _ ≤ rhoHatB S R_B * ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) ∂μ +
          rho0B S * ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (y ω) ∂μ :=
          add_le_add (expectedCol_contraction_integral S R_B hy_mem) hvar_le
    _ = (rhoHatB S R_B + rho0B S) * ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • y ω i - (m : ℝ) • meanVec (y ω)) ∂μ +
          (m : ℝ) ^ 2 * rho0B S * ∫ ω, ‖meanVec (y ω)‖ ^ 2 ∂μ := by rw [hy_pi_eq]; ring

/-- Specialization of `Lemma B.4(ii)` to the `Spod-GT` tracking iterates `Y^(k)`. -/
lemma sporadicCol_Y_contraction (R_B : Matrix.DirectedRouting M.B) (k : ℕ) :
    ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
          (m : ℝ) • yBar S k ω) ∂μ ≤
      (rhoHatB S R_B + rho0B S) *
        ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * rho0B S * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ := by
  simpa only [yBar_def, meanVec_def] using
    sporadicCol_contraction S R_B k (Y_memLp S k) (S.Y_meas k)

private lemma expectedColMatrix_diag_ge (i : Fin m) :
    M.B i i ≤ expectedColMatrix M S.pHat i i := by
  rw [expectedColMatrix_apply_self]
  have hsum : ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * S.pHat l i ≤
      ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i :=
    Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right
      (Matrix.nonneg_of_mem_colStochastic M.B_colStoch) (S.pHat_le_one l i)
  have hcol : M.B i i + ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i = 1 := by
    have hpart : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
      ext l; simp [Finset.mem_erase, ne_comm]
    rw [← hpart, Finset.add_sum_erase Finset.univ (fun l ↦ M.B l i) (Finset.mem_univ i),
      Matrix.sum_col_of_mem_colStochastic M.B_colStoch i]
  linarith

private lemma leastPosEntry_expectedCol_ge (R_B : Matrix.DirectedRouting M.B)
    (hp : ∀ i j, rHatB M R_B ≤ S.pHat i j) :
    rHatB M R_B * Matrix.leastPosEntry M.B ≤
      Matrix.leastPosEntry (expectedColMatrix M S.pHat) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hr := rHatB_mem_Ioo M R_B
  refine Matrix.le_leastPosEntry_of_pos ⟨0, 0, expectedColMatrix_diag_pos M S.pHat_le_one 0⟩
    fun i j hij ↦ ?_
  by_cases h : i = j
  · subst h
    calc rHatB M R_B * Matrix.leastPosEntry M.B
        ≤ 1 * Matrix.leastPosEntry M.B :=
          mul_le_mul_of_nonneg_right hr.2.le (Matrix.leastPosEntry_nonneg M.B)
      _ = Matrix.leastPosEntry M.B := one_mul _
      _ ≤ M.B i i := Matrix.leastPosEntry_le (M.B_diag_pos i)
      _ ≤ expectedColMatrix M S.pHat i i := expectedColMatrix_diag_ge S i
  · rw [expectedColMatrix_apply_ne M S.pHat h] at hij ⊢
    have hB_pos : 0 < M.B i j := by
      by_contra! hle
      exact hij.not_ge (mul_nonpos_of_nonpos_of_nonneg hle (S.pHat_pos i j).le)
    rw [mul_comm (M.B i j) (S.pHat i j)]
    exact mul_le_mul (hp i j) (Matrix.leastPosEntry_le hB_pos)
      (Matrix.leastPosEntry_nonneg M.B) (S.pHat_pos i j).le

/-- Threshold bound in `Lemma B.4(ii)`: if `r̂_B ≤ p̂_{ij}` for all `i, j`, then
`ρ̂_{0,B} ≤ (1 - ρ̂_B) / 2`. -/
theorem rho0B_le_half_sub_rhoHatB (R_B : Matrix.DirectedRouting M.B)
    (hp : ∀ i j, rHatB M R_B ≤ S.pHat i j) :
    rho0B S ≤ (1 - rhoHatB S R_B) / 2 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  set x : ℝ := rHatB M R_B
  have hx := rHatB_mem_Ioo M R_B
  have hx0 : 0 < x := hx.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have hm := M.hm; omega)
  have hD_pos : (0 : ℝ) < R_B.maxLength := Nat.cast_pos.mpr R_B.one_le_maxLength
  have hK_pos : (0 : ℝ) < Matrix.maxEdgeUtility R_B :=
    Nat.cast_pos.mpr R_B.one_le_maxEdgeUtility
  have hpi_min_pos : 0 < Matrix.minVecEntry (piHat S) :=
    Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hpi_max_pos : 0 < Matrix.maxVecEntry (piHat S) :=
    Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
  have hpi_max_le : Matrix.maxVecEntry (piHat S) ≤ 1 :=
    Matrix.maxVecEntry_le_of_sum_eq_one (fun i ↦ (piHat_pos S i).le) (piHat_sum S)
  have hb_pos : 0 < Matrix.leastPosEntry M.B :=
    Matrix.leastPosEntry_pos_of_isIrreducible M.B_irred
  have hlpe_le : x * Matrix.leastPosEntry M.B ≤
      Matrix.leastPosEntry (expectedColMatrix M S.pHat) :=
    leastPosEntry_expectedCol_ge S R_B hp
  have hpi_min_lb : (x * Matrix.leastPosEntry M.B) ^ m / m ≤ Matrix.minVecEntry (piHat S) := by
    refine Matrix.le_minVecEntry_iff.mpr fun i ↦ ?_
    have hstat := Matrix.colStochastic_stationaryVec_min_ge_pow_card
      (expectedColMatrix_mem_colStochastic M (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
      (expectedColMatrix_isIrreducible M S.pHat_pos S.pHat_le_one)
      (fun a ↦ (piHat_pos S a).le) (piHat_sum S) (piHat_mulVec S) i
    simp only [Fintype.card_fin] at hstat
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hx0.le hb_pos.le) hlpe_le m) hm_pos.le).trans hstat
  let maxB : ℝ := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun e : Fin m × Fin m ↦ M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) ≤
      maxB ^ 2 * (1 - x) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun e _ ↦ ?_
    have hBe_nn : 0 ≤ M.B e.1 e.2 := Matrix.nonneg_of_mem_colStochastic M.B_colStoch
    have hBe_le : M.B e.1 e.2 ≤ maxB :=
      Finset.le_sup' (f := fun f : Fin m × Fin m ↦ M.B f.1 f.2) (Finset.mem_univ e)
    have hp_le : S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) ≤ 1 - x := by
      calc S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
          ≤ 1 * (1 - S.pHat e.1 e.2) :=
            mul_le_mul_of_nonneg_right (S.pHat_le_one e.1 e.2)
              (sub_nonneg.mpr (S.pHat_le_one e.1 e.2))
        _ = 1 - S.pHat e.1 e.2 := one_mul _
        _ ≤ 1 - x := sub_le_sub_left (hp e.1 e.2) 1
    calc M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
        = M.B e.1 e.2 ^ 2 * (S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) := by ring
      _ ≤ maxB ^ 2 * (1 - x) :=
          mul_le_mul (pow_le_pow_left₀ hBe_nn hBe_le 2) hp_le
            (mul_nonneg (S.pHat_pos e.1 e.2).le (sub_nonneg.mpr (S.pHat_le_one e.1 e.2)))
            (sq_nonneg _)
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  have h2rho0 : 2 * rho0B S * (Matrix.minVecEntry (piHat S) * R_B.maxLength *
      Matrix.maxEdgeUtility R_B) ≤
      4 * ((m : ℝ) - 1) * R_B.maxLength * Matrix.maxEdgeUtility R_B * maxB ^ 2 * (1 - x) := by
    have h1 : 2 * rho0B S ≤ 4 * ((m : ℝ) - 1) * (1 / Matrix.minVecEntry (piHat S)) *
        (maxB ^ 2 * (1 - x)) := by
      rw [rho0B_def]
      calc 2 * (2 * ((m : ℝ) - 1) *
            (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
              M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
          = 4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
              Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
                M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) := by ring
        _ ≤ 4 * ((m : ℝ) - 1) * (1 / Matrix.minVecEntry (piHat S)) * (maxB ^ 2 * (1 - x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hpi_max_le hpi_min_pos.le) (by positivity))
              hsup_le (by
                have h0 := mul_nonneg (mul_nonneg (sq_nonneg (M.B 0 0)) (S.pHat_pos 0 0).le)
                  (sub_nonneg.mpr (S.pHat_le_one 0 0))
                exact h0.trans (Finset.le_sup' (f := fun e : Fin m × Fin m ↦
                    M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
                  (Finset.mem_univ (0, 0))))
              (by positivity)
    calc 2 * rho0B S * (Matrix.minVecEntry (piHat S) * R_B.maxLength * Matrix.maxEdgeUtility R_B)
        ≤ 4 * ((m : ℝ) - 1) * (1 / Matrix.minVecEntry (piHat S)) * (maxB ^ 2 * (1 - x)) *
            (Matrix.minVecEntry (piHat S) * R_B.maxLength * Matrix.maxEdgeUtility R_B) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * ((m : ℝ) - 1) * R_B.maxLength * Matrix.maxEdgeUtility R_B *
            maxB ^ 2 * (1 - x) := by field_simp [hpi_min_pos.ne']
  have h1sub : (x * Matrix.leastPosEntry M.B) ^ (3 * m + 2) / m ^ 3 ≤
      (1 - rhoHatB S R_B) * (Matrix.minVecEntry (piHat S) * R_B.maxLength *
        Matrix.maxEdgeUtility R_B) := by
    have hrdef : rhoHatB S R_B =
        1 - (Matrix.minVecEntry (piHat S)) ^ 2 *
          (Matrix.leastPosEntry (expectedColMatrix M S.pHat)) ^ 2 /
          ((Matrix.maxVecEntry (piHat S)) ^ 3 * R_B.maxLength * Matrix.maxEdgeUtility R_B) := rfl
    have h1r : 1 - rhoHatB S R_B = (Matrix.minVecEntry (piHat S)) ^ 2 *
        (Matrix.leastPosEntry (expectedColMatrix M S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (piHat S)) ^ 3 * R_B.maxLength * Matrix.maxEdgeUtility R_B) := by
      rw [hrdef]; ring
    have hpow_id : ((x * Matrix.leastPosEntry M.B) ^ m / m) ^ 3 *
        (x * Matrix.leastPosEntry M.B) ^ 2 =
        (x * Matrix.leastPosEntry M.B) ^ (3 * m + 2) / m ^ 3 := by
      rw [div_pow, ← pow_mul, div_mul_eq_mul_div, ← pow_add]
      congr 2; omega
    calc (x * Matrix.leastPosEntry M.B) ^ (3 * m + 2) / m ^ 3
        = ((x * Matrix.leastPosEntry M.B) ^ m / m) ^ 3 * (x * Matrix.leastPosEntry M.B) ^ 2 :=
          hpow_id.symm
      _ ≤ (Matrix.minVecEntry (piHat S)) ^ 3 *
            (Matrix.leastPosEntry (expectedColMatrix M S.pHat)) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hpi_min_lb 3)
            (pow_le_pow_left₀ (mul_nonneg hx0.le hb_pos.le) hlpe_le 2) (by positivity)
            (pow_nonneg hpi_min_pos.le 3)
      _ ≤ (Matrix.minVecEntry (piHat S)) ^ 3 *
            (Matrix.leastPosEntry (expectedColMatrix M S.pHat)) ^ 2 /
            (Matrix.maxVecEntry (piHat S)) ^ 3 :=
          le_div_self (mul_nonneg (pow_nonneg hpi_min_pos.le 3) (sq_nonneg _))
            (pow_pos hpi_max_pos 3) (pow_le_one₀ hpi_max_pos.le hpi_max_le)
      _ = (1 - rhoHatB S R_B) * (Matrix.minVecEntry (piHat S) * R_B.maxLength *
            Matrix.maxEdgeUtility R_B) := by
          rw [h1r]; field_simp [hpi_max_pos.ne', hD_pos.ne', hK_pos.ne']
  have htau_def : tauHatB M R_B =
      4 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) * (R_B.maxLength : ℝ) * (Matrix.maxEdgeUtility R_B : ℝ) *
        maxB ^ 2 / Matrix.leastPosEntry M.B ^ (3 * m + 2) := rfl
  have hpoly : thresholdPoly (3 * m + 2) (tauHatB M R_B) x = 0 := thresholdRoot_eq_zero _ _
  rw [thresholdPoly_def] at hpoly
  have hroot_eq : tauHatB M R_B * (1 - x) = x ^ (3 * m + 2) := by linarith
  have hbridge : 4 * ((m : ℝ) - 1) * R_B.maxLength * Matrix.maxEdgeUtility R_B *
      maxB ^ 2 * (1 - x) = (x * Matrix.leastPosEntry M.B) ^ (3 * m + 2) / m ^ 3 := by
    have hmul := congrArg (· * (Matrix.leastPosEntry M.B ^ (3 * m + 2) / (m : ℝ) ^ 3)) hroot_eq
    rw [htau_def] at hmul
    calc 4 * ((m : ℝ) - 1) * R_B.maxLength * Matrix.maxEdgeUtility R_B * maxB ^ 2 * (1 - x)
        = (4 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) * R_B.maxLength * Matrix.maxEdgeUtility R_B *
            maxB ^ 2 / Matrix.leastPosEntry M.B ^ (3 * m + 2)) * (1 - x) *
            (Matrix.leastPosEntry M.B ^ (3 * m + 2) / (m : ℝ) ^ 3) := by
          field_simp [hb_pos.ne', hm_pos.ne']
      _ = x ^ (3 * m + 2) * (Matrix.leastPosEntry M.B ^ (3 * m + 2) / (m : ℝ) ^ 3) := hmul
      _ = (x * Matrix.leastPosEntry M.B) ^ (3 * m + 2) / m ^ 3 := by rw [mul_pow]; ring
  have hden_pos : 0 < Matrix.minVecEntry (piHat S) * R_B.maxLength *
      Matrix.maxEdgeUtility R_B := mul_pos (mul_pos hpi_min_pos hD_pos) hK_pos
  have h2le : 2 * rho0B S ≤ 1 - rhoHatB S R_B :=
    le_of_mul_le_mul_right (h2rho0.trans (hbridge.symm ▸ h1sub)) hden_pos
  linarith

lemma rhoTildeB_lt_one_of_rHatB_le (R_B : Matrix.DirectedRouting M.B)
    (hp : ∀ i j, rHatB M R_B ≤ S.pHat i j) :
    rhoTildeB S R_B < 1 := by
  rw [rhoTildeB_def]
  linarith [rho0B_le_half_sub_rhoHatB S R_B hp, (rhoHatB_mem_Ico S R_B).2]

end SporadicColContraction

end

end Papers.arxiv_2602_00791
