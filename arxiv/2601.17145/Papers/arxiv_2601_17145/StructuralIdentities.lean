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

public import Papers.arxiv_2601_17145.Defs

import PaperLib.Analysis.Matrix.WeylInequalities
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Structural Identities for Potential Outcomes, Homophily, Cuts, and Interference Kernels

Formalizes structural identities and examples for potential outcomes, centered decompositions,
normalized Laplacians, Rayleigh quotients, spectral clustering, noisy networks, neighborhood
interference, graph cuts, effective resistances, perturbed/heterogeneous/regularized
interference kernels, and linear exposure interference.

## Main declarations

* `potentialOutcome_zero_ones`, `mean_decomposition_equiv`, `mean_decomposition_nonunique`,
  `mean_decomposition_nonunique_of_mean_zero`: potential outcomes at `0`/`1`, centered vs.
  uncentered decompositions, shift invariance, and non-uniqueness (`[Nontrivial ι]`).
* `symmNormalizedLaplacian`, `isHermitian_symmNormalizedLaplacian`,
  `quadForm_symmNormalizedLaplacian`, `posSemidef_symmNormalizedLaplacian`: symmetric normalized
  Laplacian `I - D^{-1/2} W D^{-1/2}`, its quadratic form, and PSD property.
* `rayleigh_quotient_le_of_homophilous_norm`, `rayleigh_quotient_eq_of_homophilous_norm`,
  `spectral_homophily_of_mem_spanIndices`: Rayleigh quotient bound and spectral homophily.
* `homophilous_eq_sqrt_pseudoInverse_mulVec`, `noisy_network_homophily_decomp`: square-root
  pseudoinverse representation and noisy observed-graph decomposition.
* `normRWLaplacian`, `normRWLaplacian_eq_diag_inv_mul_weightedLaplacian`,
  `normRWLaplacian_mulVec_one`, `neighborhood_interference_rewrite`,
  `neighborhood_interference_regular_bound`, `neighborhood_interference_normRW_regular_bound`:
  random-walk normalized Laplacian `I - D^{-1} W`, spillover rewrite, and repaired `√γ` bounds.
* `cut_minimization_eq`, `effectiveResistanceMatrix`, `effective_resistance_quadForm_eq`,
  `full_network_interference_perturbation`, `heterogeneous_scaling_interference`,
  `alternative_interference_bound`: cuts, effective resistances, and interference kernel bounds.
* `quad_interference_linear_exposure_eq`, `quad_interference_linear_exposure_decomp`,
  `quad_interference_linear_exposure_bound`: linear exposure identity, repaired Horvitz--Thompson
  weight decomposition, and absolute-value upper bound.

## Source correspondence

* Section 2: `potentialOutcome_zero_ones`, `mean_decomposition_equiv`,
  `mean_decomposition_nonunique` (Remark 1).
* Section 2.1 and Appendix C.1 (Remarks 2, 7, 8): `symmNormalizedLaplacian`,
  `quadForm_symmNormalizedLaplacian`, `posSemidef_symmNormalizedLaplacian`,
  `rayleigh_quotient_le_of_homophilous_norm`, `spectral_homophily_of_mem_spanIndices`.
* Section 2.2, Example 1: `homophilous_eq_sqrt_pseudoInverse_mulVec`,
  `noisy_network_homophily_decomp`.
* Section 3, Example 2 and Appendix C.2, Example 5: `normRWLaplacian`,
  `neighborhood_interference_rewrite`, `neighborhood_interference_regular_bound`.
* Section 3, Example 3; Section 4.2; Appendix C.2, Example 7; and Appendix G:
  `full_network_interference_perturbation`, `cut_minimization_eq`,
  `effective_resistance_quadForm_eq`, `heterogeneous_scaling_interference`,
  `alternative_interference_bound`.
* Appendix F.3, Example 12: `quad_interference_linear_exposure_eq`,
  `quad_interference_linear_exposure_decomp`, `quad_interference_linear_exposure_bound`.

## Formalization notes

* Section 3, Example 2 (and Appendix C.2, Example 5): `arXiv:2601.17145v3` sets
  `s(z) = -(γ / √n) L_rw z` and claims `(γ, L_rw)`-interference, which yields `γ²` scaling in
  `s(z)ᵀ L_rw† s(z)` instead of `γ` (on `K₂` with `γ = 4`, `s(1,0)ᵀ L_rw† s(1,0) = 8 > 4`).
  Replacing `γ / √n` by `√γ / √(2 n)` (or `√γ / √(2 d n)` on `L`, equivalently
  `√(γ d) / √(2 n)` on `L_rw`) restores `γ`-interference on `d`-regular graphs; for non-regular
  graphs, `L_rw = I - D⁻¹ W` is generally asymmetric.
* Appendix F.3, Example 12: (i) writes `L` for slope `c`, drops `D⁻¹`, and flips the sign on
  `W x`; the exact identity is `s(1) - s(z) = (c / 2)(1 - D⁻¹ W x)`. (ii) omits `(1 - p)` in
  `(1 - z) / ((1 - p) n)`. (iii) writes `(c₁ - β₁) ⟨1, s(z) - s(1)⟩` instead of
  `(c₁ + β₁) ⟨1, s(z) - s(1)⟩` (with `c₁ + β₁ = 1 / (n p)`). (iv) omits `|·|` on the
  left-hand side of `|⟨1, s(z) - s(1)⟩| ≤ |vᵀ (1 - z)|`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

section SqrtHelper

local instance instNonUnitalCFCMatrixRealHelper {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

private theorem dotProduct_sqrt_mulVec {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (v : ι → ℝ) :
    dotProduct (CFC.sqrt A *ᵥ v) (CFC.sqrt A *ᵥ v) = dotProduct v (A *ᵥ v) := by
  rw [dotProduct_mulVec_left, transpose_sqrt A, Matrix.mulVec_mulVec,
    sqrt_mul_sqrt_of_posSemidef hA]

end SqrtHelper

private theorem quadForm_weightedLaplacian_le_of_isBinaryVec {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsWeightedGraph W) {d : ℝ} (hd : 0 ≤ d)
    (hdeg : ∀ i, weightedDegree W i ≤ d) {z : ι → ℝ} (hz : IsBinaryVec z) :
    dotProduct z (weightedLaplacian W *ᵥ z) ≤ 2 * d * (Fintype.card ι : ℝ) := by
  rw [quadForm_weightedLaplacian hW.1]
  have hsum1 : ∑ i, ∑ j, W i j * (z i - z j) ^ 2 ≤ ∑ i, weightedDegree W i := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hdiff : (z i - z j) ^ 2 ≤ 1 := by
      rcases hz i with hi | hi <;> rcases hz j with hj | hj <;> simp [hi, hj]
    nlinarith [hW.2.1 i j]
  have hsum2 : ∑ i, weightedDegree W i ≤ (Fintype.card ι : ℝ) * d :=
    (Finset.sum_le_sum fun i _ ↦ hdeg i).trans_eq (by simp)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hd]

section CutAndPerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cut minimization identity (Section 4.2): for `x ∈ {-1, 1}ⁿ` and cut
`S = {i | x_i = 1}`, `(1/4) xᵀ L x = ∑_{i ∈ S, j ∉ S} W_{ij}`. -/
theorem cut_minimization_eq {W : Matrix ι ι ℝ} (hSym : W.IsSymm)
    {x : ι → ℝ} (hx : IsRademacherVec x) :
    (1 / 4 : ℝ) * dotProduct x (weightedLaplacian W *ᵥ x) =
      ∑ i with x i = 1, ∑ j with x j ≠ 1, W i j := by
  have hW : ∀ i j, W j i = W i j := fun i j ↦ by
    simpa [Matrix.IsSymm] using congrFun (congrFun hSym i) j
  rw [quadForm_weightedLaplacian hSym]
  have hterm : ∀ i j, W i j * (x i - x j) ^ 2 =
      (if x i = 1 ∧ x j ≠ 1 then 4 * W i j else 0) +
      (if x i ≠ 1 ∧ x j = 1 then 4 * W i j else 0) := fun i j ↦ by
    rcases hx i with hi | hi <;> rcases hx j with hj | hj <;>
      simp [hi, hj, (by norm_num : (-1 : ℝ) ≠ 1)] <;> ring
  have hpart : ∀ (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q],
      (∑ i, ∑ j, if P i ∧ Q j then 4 * W i j else 0) =
        4 * ∑ i with P i, ∑ j with Q j, W i j := fun P Q _ _ ↦ by
    rw [Finset.mul_sum]; simp_rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : P i <;> simp [hi]
  have hsymSum : ∑ i with x i ≠ 1, ∑ j with x j = 1, W i j =
      ∑ i with x i = 1, ∑ j with x j ≠ 1, W i j := by
    rw [Finset.sum_comm (f := fun i j ↦ W i j)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hW i j
  have hsplit : ∑ i, ∑ j, W i j * (x i - x j) ^ 2 =
      4 * ∑ i with x i = 1, ∑ j with x j ≠ 1, W i j +
      4 * ∑ i with x i ≠ 1, ∑ j with x j = 1, W i j := by
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1 <;> exact hpart _ _
  rw [hsplit, hsymSum]; ring

/-- Effective resistance matrix `R_{ij} = L†_{ii} + L†_{jj} - 2 L†_{ij}`. -/
@[expose] def effectiveResistanceMatrix (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    L.covariancePseudoInverse i i + L.covariancePseudoInverse j j -
      2 * L.covariancePseudoInverse i j

/-- Effective resistance quadratic form identity (Section 4.2): for any PSD matrix
`L` with `L *ᵥ 1 = 0` and centering projection `P = I - (1/n) 1 1ᵀ`,
`xᵀ L† x = -(1/2) (P x)ᵀ R (P x)`. -/
theorem effective_resistance_quadForm_eq [Nonempty ι] {L : Matrix ι ι ℝ} (hL : L.PosSemidef)
    (hL1 : L *ᵥ onesVec ι = 0) (x : ι → ℝ) :
    let P : Matrix ι ι ℝ := 1 - ((1 / (Fintype.card ι : ℝ)) • onesMatrix ι)
    dotProduct x (L.covariancePseudoInverse *ᵥ x) =
      -(1 / 2 : ℝ) * dotProduct (P *ᵥ x) (effectiveResistanceMatrix L *ᵥ (P *ᵥ x)) := by
  intro P; set y : ι → ℝ := P *ᵥ x
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hy_sum : ∑ i, y i = 0 := by
    simp only [y, P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, onesMatrix_apply, one_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn]; ring
  have hLdag1 : L.covariancePseudoInverse *ᵥ onesVec ι = 0 :=
    (covariancePseudoInverse_mulVec_eq_zero_iff hL _).mpr hL1
  have h1Ldag (v : ι → ℝ) : dotProduct (onesVec ι) (L.covariancePseudoInverse *ᵥ v) = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec_left,
      Matrix.isHermitian_iff_isSymm.mp (Matrix.posSemidef_covariancePseudoInverse L).isHermitian,
      hLdag1, dotProduct_zero]
  have hy_quad : dotProduct y (L.covariancePseudoInverse *ᵥ y) =
      dotProduct x (L.covariancePseudoInverse *ᵥ x) := by
    have hdiff : y = x - (((∑ j, x j) / (Fintype.card ι : ℝ)) • onesVec ι) := by
      ext i; simp [y, P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec,
        dotProduct, div_eq_inv_mul]
    rw [hdiff, Matrix.mulVec_sub, Matrix.mulVec_smul, hLdag1, smul_zero, sub_zero,
      sub_dotProduct, smul_dotProduct, h1Ldag, smul_zero, sub_zero]
  rw [← hy_quad]
  have hexp : dotProduct y (effectiveResistanceMatrix L *ᵥ y) =
      (∑ i, y i * L.covariancePseudoInverse i i) * (∑ j, y j) +
      (∑ i, y i) * (∑ j, L.covariancePseudoInverse j j * y j) -
      2 * dotProduct y (L.covariancePseudoInverse *ᵥ y) := by
    have hpt : ∀ i j, y i * ((L.covariancePseudoInverse i i + L.covariancePseudoInverse j j -
        2 * L.covariancePseudoInverse i j) * y j) =
        y i * L.covariancePseudoInverse i i * y j + y i * (L.covariancePseudoInverse j j * y j) -
        2 * (y i * (L.covariancePseudoInverse i j * y j)) := fun i j ↦ by ring
    simp only [dotProduct, Matrix.mulVec, effectiveResistanceMatrix, Matrix.of_apply,
      Finset.mul_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1; · congr 1 <;> simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexp, hy_sum]; ring

/-- Full network interference perturbation bound (Example `example:noisy_interference`,
Section 3, Example 3): if `L` and `L̃` are connected Laplacians with `‖L̃† L‖_op ≤ c` and
`s` is `γ`-interferent with respect to `L`, then `s` is `c γ`-interferent with respect to `L̃`. -/
theorem full_network_interference_perturbation {L Ltilde : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) (hLtilde : IsConnectedLaplacian Ltilde)
    {c γ : ℝ} (hc : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Ltilde.covariancePseudoInverse * L)‖ ≤ c)
    {s : (ι → ℝ) → ι → ℝ} (hs : IsInterferent L γ s) :
    IsInterferent Ltilde (c * γ) s := by
  intro z hz
  set v : ι → ℝ := s z
  have hLdag := Matrix.posSemidef_covariancePseudoInverse L
  have hTdag := Matrix.posSemidef_covariancePseudoInverse Ltilde
  set M : Matrix ι ι ℝ := CFC.sqrt L * Ltilde.covariancePseudoInverse * CFC.sqrt L
  have hM_psd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_sqrt L] using
      hTdag.conjTranspose_mul_mul_same (CFC.sqrt L)
  have hM_le : matrixSchattenNorm ⊤ M ≤ c := by
    rcases isEmpty_or_nonempty ι with hempty | hne
    · rw [show M = 0 from Subsingleton.elim _ _, matrixSchattenNorm_zero]
      exact (norm_nonneg _).trans hc
    · rw [matrixSchattenNorm_top_of_posSemidef hM_psd]
      set lam : ℝ := hM_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
      let i₀ : ι :=
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) ⟨0, Fintype.card_pos⟩
      have hi₀ : hM_psd.isHermitian.eigenvalues i₀ = lam := by
        simp [Matrix.IsHermitian.eigenvalues, i₀, lam]
      have hlam_nn : 0 ≤ lam := hi₀ ▸ hM_psd.eigenvalues_nonneg i₀
      by_cases hlam0 : lam = 0
      · rw [hlam0]; exact (norm_nonneg _).trans hc
      · let u : EuclideanSpace ℝ ι := hM_psd.isHermitian.eigenvectorBasis i₀
        have hu_norm : ‖u‖ = 1 := hM_psd.isHermitian.eigenvectorBasis.orthonormal.1 i₀
        have hMu : M *ᵥ u.ofLp = lam • u.ofLp :=
          congrArg WithLp.ofLp (hi₀ ▸ hM_psd.isHermitian.toEuclideanLin_eigenvectorBasis i₀)
        set w : ι → ℝ := (Ltilde.covariancePseudoInverse * CFC.sqrt L) *ᵥ u.ofLp
        have hw_ne : w ≠ 0 := fun hw0 ↦ by
          have h0 : M *ᵥ u.ofLp = 0 := by
            dsimp only [M]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            change CFC.sqrt L *ᵥ w = 0; rw [hw0, Matrix.mulVec_zero]
          have hnorm0 : ‖u‖ = 0 := norm_eq_zero.mpr <|
            WithLp.ofLp_injective 2 ((smul_eq_zero.mp (hMu ▸ h0)).resolve_left hlam0)
          linarith
        have heig : (Ltilde.covariancePseudoInverse * L) *ᵥ w = lam • w := by
          calc (Ltilde.covariancePseudoInverse * L) *ᵥ w
              = (Ltilde.covariancePseudoInverse * (CFC.sqrt L * CFC.sqrt L) *
                  (Ltilde.covariancePseudoInverse * CFC.sqrt L)) *ᵥ u.ofLp := by
                  simp [w, sqrt_mul_sqrt_of_posSemidef hL.1, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (Ltilde.covariancePseudoInverse * CFC.sqrt L) *ᵥ (M *ᵥ u.ofLp) := by
                  simp [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = lam • w := by rw [hMu, Matrix.mulVec_smul]
        have hle := Matrix.norm_le_l2OpNorm_of_mulVec_eq_smul hw_ne heig
        rw [Real.norm_of_nonneg hlam_nn] at hle; exact hle.trans hc
  have hPeq : L * L.covariancePseudoInverse = Ltilde * Ltilde.covariancePseudoInverse := by
    have hP1 (M' : Matrix ι ι ℝ) (hM' : IsConnectedLaplacian M') :
        (M' * M'.covariancePseudoInverse) *ᵥ onesVec ι = 0 := by
      rw [← Matrix.mulVec_mulVec,
        (covariancePseudoInverse_mulVec_eq_zero_iff hM'.1 (onesVec ι)).mpr
          ((hM'.2 (onesVec ι)).mpr ⟨1, rfl⟩),
        Matrix.mulVec_zero]
    have hEq (x : ι → ℝ) : (L * L.covariancePseudoInverse) *ᵥ x =
        (Ltilde * Ltilde.covariancePseudoInverse) *ᵥ x := by
      rcases isEmpty_or_nonempty ι with hempty | hne
      · exact Subsingleton.elim _ _
      · let avg : ℝ := (∑ i, x i) / (Fintype.card ι : ℝ)
        let x₀ : ι → ℝ := x - avg • onesVec ι
        have hx₀ : dotProduct x₀ (onesVec ι) = 0 := by
          have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp only [x₀, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
            mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
          field_simp [hn]; ring
        rw [show x = x₀ + avg • onesVec ι by simp [x₀], Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hP1 L hL, hP1 Ltilde hLtilde, smul_zero, add_zero,
          add_zero, mul_pseudoInverse_mulVec_of_dotProduct_one_eq_zero hL hx₀,
          mul_pseudoInverse_mulVec_of_dotProduct_one_eq_zero hLtilde hx₀]
    ext i j; simpa [Matrix.mulVec_single] using congrFun (hEq (Pi.single j 1)) i
  set u : ι → ℝ := CFC.sqrt L.covariancePseudoInverse *ᵥ v
  have hEqQuad : dotProduct v (Ltilde.covariancePseudoInverse *ᵥ v) = dotProduct u (M *ᵥ u) := by
    have h1 : CFC.sqrt L.covariancePseudoInverse * CFC.sqrt L = L * L.covariancePseudoInverse := by
      rw [← (commute_sqrt_sqrt_pseudoInverse hL.1).eq, sqrt_mul_sqrt_pseudoInverse hL.1]
    have hTcomm := (Matrix.commute_covariancePseudoInverse Ltilde).eq
    have hprod : CFC.sqrt L.covariancePseudoInverse * M * CFC.sqrt L.covariancePseudoInverse =
        Ltilde.covariancePseudoInverse := by
      calc CFC.sqrt L.covariancePseudoInverse * M * CFC.sqrt L.covariancePseudoInverse
          = (CFC.sqrt L.covariancePseudoInverse * CFC.sqrt L) * Ltilde.covariancePseudoInverse *
              (CFC.sqrt L * CFC.sqrt L.covariancePseudoInverse) := by simp [M, Matrix.mul_assoc]
        _ = (Ltilde * Ltilde.covariancePseudoInverse) * Ltilde.covariancePseudoInverse *
              (Ltilde * Ltilde.covariancePseudoInverse) := by
              rw [h1, sqrt_mul_sqrt_pseudoInverse hL.1, hPeq]
        _ = (Ltilde.covariancePseudoInverse * Ltilde * Ltilde.covariancePseudoInverse) *
              (Ltilde.covariancePseudoInverse * Ltilde) := by rw [hTcomm]
        _ = Ltilde.covariancePseudoInverse * (Ltilde * Ltilde.covariancePseudoInverse) := by
              rw [Matrix.covariancePseudoInverse_mul_self_mul Ltilde, ← hTcomm]
        _ = Ltilde.covariancePseudoInverse := by
              rw [← Matrix.mul_assoc, Matrix.covariancePseudoInverse_mul_self_mul Ltilde]
    symm
    calc dotProduct u (M *ᵥ u)
        = dotProduct v ((CFC.sqrt L.covariancePseudoInverse)ᵀ *ᵥ
            (M *ᵥ (CFC.sqrt L.covariancePseudoInverse *ᵥ v))) := dotProduct_mulVec_left _ _ _
      _ = dotProduct v (Ltilde.covariancePseudoInverse *ᵥ v) := by
            rw [transpose_sqrt L.covariancePseudoInverse, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, hprod]
  have hu_norm : dotProduct u u = dotProduct v (L.covariancePseudoInverse *ᵥ v) :=
    dotProduct_sqrt_mulVec hLdag v
  have hu_nn : 0 ≤ dotProduct u u := by
    rw [hu_norm]; simpa [star_trivial] using hLdag.dotProduct_mulVec_nonneg v
  calc dotProduct v (Ltilde.covariancePseudoInverse *ᵥ v)
      = dotProduct u (M *ᵥ u) := hEqQuad
    _ ≤ matrixSchattenNorm ⊤ M * dotProduct u u := dotProduct_mulVec_le_opNorm M u
    _ ≤ c * dotProduct u u := mul_le_mul_of_nonneg_right hM_le hu_nn
    _ ≤ c * γ := by
        rw [hu_norm]; exact mul_le_mul_of_nonneg_left (hs z hz) ((norm_nonneg _).trans hc)

/-- Heterogeneous scaling interference (Appendix C.2, Example 7): for
`s(z) = L^{1/2} diag(γ_vec / √(2 d_max n)) L^{1/2} z` with `∀ i, (γ_vec i)^2 ≤ γ` and
`∀ i, d_i ≤ d_max`, `s` is `γ`-interferent. -/
theorem heterogeneous_scaling_interference {W : Matrix ι ι ℝ} (hW : IsWeightedGraph W)
    {dMax γ : ℝ} (hdMax : 0 < dMax) (hdeg : ∀ i, weightedDegree W i ≤ dMax)
    (hγ : 0 ≤ γ) (γVec : ι → ℝ) (hγVec : ∀ i, (γVec i) ^ 2 ≤ γ) :
    let L := weightedLaplacian W
    let scale : ι → ℝ := fun i ↦ γVec i / Real.sqrt (2 * dMax * (Fintype.card ι : ℝ))
    let s : (ι → ℝ) → ι → ℝ :=
      fun z ↦ CFC.sqrt L *ᵥ (Matrix.diagonal scale *ᵥ (CFC.sqrt L *ᵥ z))
    IsInterferent L γ s := by
  intro L scale s z hz
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp [dotProduct, hγ]
  have hL : L.PosSemidef := posSemidef_weightedLaplacian hW
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < 2 * dMax * (Fintype.card ι : ℝ) := by positivity
  set P : Matrix ι ι ℝ := CFC.sqrt L * L.covariancePseudoInverse * CFC.sqrt L
  have hLdag_eq : L.covariancePseudoInverse =
      CFC.sqrt L.covariancePseudoInverse * CFC.sqrt L.covariancePseudoInverse :=
    (sqrt_mul_sqrt_of_posSemidef (Matrix.posSemidef_covariancePseudoInverse L)).symm
  have hP_eq : P = L * L.covariancePseudoInverse := by
    calc P = (CFC.sqrt L * CFC.sqrt L.covariancePseudoInverse) *
              (CFC.sqrt L.covariancePseudoInverse * CFC.sqrt L) := by
            dsimp only [P]; conv_lhs => arg 1; arg 2; rw [hLdag_eq]
            simp only [Matrix.mul_assoc]
      _ = (L * L.covariancePseudoInverse) * (L * L.covariancePseudoInverse) := by
            rw [sqrt_mul_sqrt_pseudoInverse hL, ← (commute_sqrt_sqrt_pseudoInverse hL).eq,
              sqrt_mul_sqrt_pseudoInverse hL]
      _ = L * L.covariancePseudoInverse := by
            rw [← Matrix.mul_assoc, Matrix.mul_covariancePseudoInverse_mul hL]
  have hP_le_one (w : ι → ℝ) : dotProduct w (P *ᵥ w) ≤ dotProduct w w := by
    have hnn := (posSemidef_kernelProj hL).dotProduct_mulVec_nonneg w
    rwa [kernelProj_def, ← hP_eq, star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, sub_nonneg] at hnn
  set w : ι → ℝ := Matrix.diagonal scale *ᵥ (CFC.sqrt L *ᵥ z)
  have hquad : dotProduct (s z) (L.covariancePseudoInverse *ᵥ s z) = dotProduct w (P *ᵥ w) := by
    dsimp only [s]
    calc dotProduct (CFC.sqrt L *ᵥ w) (L.covariancePseudoInverse *ᵥ (CFC.sqrt L *ᵥ w))
        = dotProduct w ((CFC.sqrt L)ᵀ *ᵥ (L.covariancePseudoInverse *ᵥ (CFC.sqrt L *ᵥ w))) :=
            dotProduct_mulVec_left _ _ _
      _ = dotProduct w (P *ᵥ w) := by
            rw [transpose_sqrt L, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hw_le :
      dotProduct w w ≤ (γ / (2 * dMax * (Fintype.card ι : ℝ))) * dotProduct z (L *ᵥ z) := by
    have h1 : dotProduct w w = ∑ i, (scale i) ^ 2 * ((CFC.sqrt L *ᵥ z) i) ^ 2 := by
      simp only [w, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 (i : ι) : (scale i) ^ 2 ≤ γ / (2 * dMax * (Fintype.card ι : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hden.le]; exact div_le_div_of_nonneg_right (hγVec i) hden.le
    have h3 : ∑ i, ((CFC.sqrt L *ᵥ z) i) ^ 2 = dotProduct z (L *ᵥ z) := by
      simpa [dotProduct, sq] using dotProduct_sqrt_mulVec hL z
    rw [h1, ← h3, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h2 i) (sq_nonneg _)
  have hzLz_le := quadForm_weightedLaplacian_le_of_isBinaryVec hW hdMax.le hdeg hz
  rw [hquad]
  calc dotProduct w (P *ᵥ w) ≤ dotProduct w w := hP_le_one w
    _ ≤ (γ / (2 * dMax * (Fintype.card ι : ℝ))) * dotProduct z (L *ᵥ z) := hw_le
    _ ≤ (γ / (2 * dMax * (Fintype.card ι : ℝ))) * (2 * dMax * (Fintype.card ι : ℝ)) :=
        mul_le_mul_of_nonneg_left hzLz_le (div_nonneg hγ hden.le)
    _ = γ := div_mul_cancel₀ γ hden.ne'

/-- Alternative interference bound (Appendix G): for a connected Laplacian `L`
and `δ > 0`, `M = L + δ 1 1ᵀ` is positive definite, so for any `s` with `s(z)ᵀ M† s(z) ≤ γ`,
`𝔼[⟨x, s(z)⟩²] ≤ γ Tr((L + δ 1 1ᵀ) X)`. -/
theorem alternative_interference_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {δ γ : ℝ} (hδ : 0 < δ)
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P)
    {s : Ω → ι → ℝ}
    (hs_int : Integrable (fun ω ↦ (dotProduct (x ω) (s ω)) ^ 2) P)
    (hs_bd : ∀ ω, dotProduct (s ω) ((L + δ • onesMatrix ι).covariancePseudoInverse *ᵥ s ω) ≤ γ) :
    ∫ ω, (dotProduct (x ω) (s ω)) ^ 2 ∂P ≤
      γ * ((L + δ • onesMatrix ι) * secondMomentMatrix P x).trace := by
  set M : Matrix ι ι ℝ := L + δ • onesMatrix ι
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hL.1.isHermitian.add ((posSemidef_onesMatrix (ι := ι)).smul hδ.le).isHermitian,
      fun v hv ↦ ?_⟩
    simp only [star_trivial, M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ dotProduct v (L *ᵥ v) := by
      simpa [star_trivial] using hL.1.dotProduct_mulVec_nonneg v
    have h2 : dotProduct v (onesMatrix ι *ᵥ v) = (∑ i, v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, onesMatrix_apply, one_mul, sq, ← Finset.sum_mul]
    rw [h2]
    by_cases hsum : ∑ i, v i = 0
    · have hLv_ne : L *ᵥ v ≠ 0 := fun hLv ↦ by
        obtain ⟨c, rfl⟩ := (hL.2 v).mp hLv
        have hc : (Fintype.card ι : ℝ) * c = 0 := by simpa [Finset.sum_const] using hsum
        have hne : (Fintype.card ι : ℝ) ≠ 0 := fun h0 ↦
          have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0)
          hv (Subsingleton.elim _ _)
        exact hv (funext fun _ ↦ (mul_eq_zero.mp hc).resolve_left hne)
      have hpos : 0 < dotProduct v (L *ᵥ v) := lt_of_le_of_ne h1 (Ne.symm fun h0 ↦ hLv_ne <|
        (hL.1.dotProduct_mulVec_zero_iff).mp (by simpa [star_trivial] using h0))
      nlinarith [sq_nonneg (∑ i, v i)]
    · linarith [mul_pos hδ (sq_pos_of_ne_zero hsum)]
  have hM_psd : M.PosSemidef := hM_pd.posSemidef
  have hM_inv : M * M.covariancePseudoInverse = 1 := by
    rw [Matrix.covariancePseudoInverse_of_posDef hM_pd]
    exact Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit)
  have hpt (ω : Ω) : (dotProduct (x ω) (s ω)) ^ 2 ≤ γ * dotProduct (x ω) (M *ᵥ x ω) := by
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (CFC.sqrt M *ᵥ x ω)
    let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (CFC.sqrt M.covariancePseudoInverse *ᵥ s ω)
    have hinner : dotProduct (x ω) (s ω) = ⟪u, w⟫ := by
      calc dotProduct (x ω) (s ω)
          = dotProduct (x ω) ((CFC.sqrt M * CFC.sqrt M.covariancePseudoInverse) *ᵥ s ω) := by
              rw [sqrt_mul_sqrt_pseudoInverse hM_psd, hM_inv, Matrix.one_mulVec]
        _ = dotProduct (CFC.sqrt M *ᵥ x ω) (CFC.sqrt M.covariancePseudoInverse *ᵥ s ω) := by
              rw [dotProduct_mulVec_left, transpose_sqrt M, Matrix.mulVec_mulVec]
        _ = ⟪u, w⟫ := by simp [u, w, PiLp.inner_apply, dotProduct, mul_comm]
    have hcs : (dotProduct (x ω) (s ω)) ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [hinner]
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u w) 2
    have hu_sq : ‖u‖ ^ 2 = dotProduct (x ω) (M *ᵥ x ω) := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [u, dotProduct, sq] using dotProduct_sqrt_mulVec hM_psd (x ω)
    have hw_sq : ‖w‖ ^ 2 = dotProduct (s ω) (M.covariancePseudoInverse *ᵥ s ω) := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [w, dotProduct, sq] using
        dotProduct_sqrt_mulVec (Matrix.posSemidef_covariancePseudoInverse M) (s ω)
    have hxM_nn : 0 ≤ dotProduct (x ω) (M *ᵥ x ω) := by
      simpa [star_trivial] using hM_psd.dotProduct_mulVec_nonneg (x ω)
    calc (dotProduct (x ω) (s ω)) ^ 2
        ≤ dotProduct (x ω) (M *ᵥ x ω) * dotProduct (s ω) (M.covariancePseudoInverse *ᵥ s ω) := by
            rwa [hu_sq, hw_sq] at hcs
      _ ≤ dotProduct (x ω) (M *ᵥ x ω) * γ := mul_le_mul_of_nonneg_left (hs_bd ω) hxM_nn
      _ = γ * dotProduct (x ω) (M *ᵥ x ω) := mul_comm _ _
  have hint_rhs : Integrable (fun ω ↦ γ * dotProduct (x ω) (M *ᵥ x ω)) P := by
    refine Integrable.const_mul ?_ γ
    rw [show (fun ω ↦ dotProduct (x ω) (M *ᵥ x ω)) =
        fun ω ↦ ∑ i, ∑ j, M i j * (x ω i * x ω j) by
      funext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((hx i).integrable_mul (hx j)).const_mul _
  calc ∫ ω, (dotProduct (x ω) (s ω)) ^ 2 ∂P
      ≤ ∫ ω, γ * dotProduct (x ω) (M *ᵥ x ω) ∂P := integral_mono hs_int hint_rhs hpt
    _ = γ * (M * secondMomentMatrix P x).trace := by
        rw [integral_const_mul, integral_quadForm_eq_trace_secondMomentMatrix hx M]

end CutAndPerturbation

section PotentialOutcomeAndDecomp

/-- Under vanishing boundary interference (`s(0) = 0`, `s(1) = 0`), potential outcomes equal
`α` and `α + φ` (Section 2). -/
theorem potentialOutcome_zero_ones {ι : Type*} (α φ : ι → ℝ) (s : (ι → ℝ) → ι → ℝ)
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) :
    potentialOutcome α φ s 0 = α ∧ potentialOutcome α φ s (onesVec ι) = α + φ := by
  have hp (z : ι → ℝ) (i : ι) : potentialOutcome α φ s z i = α i + φ i * z i + s z i := rfl
  constructor <;> ext i <;> simp [hp, hs0, hs1]

private theorem quadForm_add_smul_onesVec {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) (c : ℝ) (v : ι → ℝ) :
    dotProduct (c • onesVec ι + v) (L *ᵥ (c • onesVec ι + v)) = dotProduct v (L *ᵥ v) := by
  have hL1 : L *ᵥ onesVec ι = 0 := (hL.2 _).mpr ⟨1, rfl⟩
  have h1L : dotProduct (onesVec ι) (L *ᵥ v) = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec_left,
      Matrix.isHermitian_iff_isSymm.mp hL.1.isHermitian, hL1, dotProduct_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hL1, smul_zero, zero_add,
    add_dotProduct, smul_dotProduct, h1L, smul_zero, zero_add]

/-- Equivalence between uncentered decompositions `α = h + ε` and mean-centered decompositions
`α = a • 1 + h₀ + ε₀` (`a = ⟨α, (1/n) • 1⟩`, `⟨h₀, 1⟩ = ⟨ε₀, 1⟩ = 0`), with `η`-homophily
invariance under constant shifts (`remark:mean_decomposition_nonunique`, `remark:decomposition`). -/
theorem mean_decomposition_equiv {ι : Type*} [Fintype ι] [Nonempty ι] (L : Matrix ι ι ℝ)
    (η : ℝ) (α : ι → ℝ) :
    let a : ℝ := dotProduct α ((1 / (Fintype.card ι : ℝ)) • onesVec ι)
    (∀ h ε : ι → ℝ, α = h + ε →
      let c := dotProduct h ((1 / (Fintype.card ι : ℝ)) • onesVec ι)
      let h₀ := h - c • onesVec ι
      let ε₀ := ε - (a - c) • onesVec ι
      α = a • onesVec ι + h₀ + ε₀ ∧ dotProduct h₀ (onesVec ι) = 0 ∧
        dotProduct ε₀ (onesVec ι) = 0 ∧
        (IsConnectedLaplacian L → (IsHomophilous L η h ↔ IsHomophilous L η h₀))) ∧
    (∀ h₀ ε₀ : ι → ℝ, dotProduct h₀ (onesVec ι) = 0 → dotProduct ε₀ (onesVec ι) = 0 →
      (α = a • onesVec ι + h₀ + ε₀ ↔ α = (a • onesVec ι + h₀) + ε₀) ∧
      (IsConnectedLaplacian L →
        (IsHomophilous L η h₀ ↔ IsHomophilous L η (a • onesVec ι + h₀)))) := by
  intro a
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h11 : dotProduct (onesVec ι) (onesVec ι) = (Fintype.card ι : ℝ) := by simp [dotProduct]
  have hdot (v : ι → ℝ) :
      dotProduct v (onesVec ι) =
        (Fintype.card ι : ℝ) * dotProduct v ((1 / (Fintype.card ι : ℝ)) • onesVec ι) := by
    simp [dotProduct_smul]
  refine ⟨fun h ε hα ↦ ?_, fun h₀ ε₀ _ _ ↦ ⟨by rw [add_assoc], fun hL ↦ ?_⟩⟩
  · dsimp only
    set c := dotProduct h ((1 / (Fintype.card ι : ℝ)) • onesVec ι)
    set h₀ := h - c • onesVec ι; set ε₀ := ε - (a - c) • onesVec ι
    refine ⟨by ext i; simp only [h₀, ε₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hα]; ring, ?_, ?_, fun hL ↦ ?_⟩
    · simp only [h₀, sub_dotProduct, smul_dotProduct, smul_eq_mul, h11, hdot h]; ring
    · simp only [ε₀, sub_dotProduct, smul_dotProduct, smul_eq_mul, h11,
        eq_sub_of_add_eq' hα.symm, hdot α, hdot h]; ring
    · have hq : dotProduct h (L *ᵥ h) = dotProduct h₀ (L *ᵥ h₀) := by
        rw [show h = c • onesVec ι + h₀ by ext i; simp [h₀], quadForm_add_smul_onesVec hL]
      change dotProduct h (L *ᵥ h) ≤ η ↔ dotProduct h₀ (L *ᵥ h₀) ≤ η
      rw [hq]
  · change dotProduct h₀ (L *ᵥ h₀) ≤ η ↔
      dotProduct (a • onesVec ι + h₀) (L *ᵥ (a • onesVec ι + h₀)) ≤ η
    rw [quadForm_add_smul_onesVec hL a h₀]

/-- Non-uniqueness of mean-zero decompositions `α = a • 1 + h + ε` for nontrivial index types
(`remark:mean_decomposition_nonunique`). -/
theorem mean_decomposition_nonunique {ι : Type*} [Fintype ι] [Nontrivial ι] (α : ι → ℝ) :
    let a : ℝ := dotProduct α ((1 / (Fintype.card ι : ℝ)) • onesVec ι)
    ∃ h₁ ε₁ h₂ ε₂ : ι → ℝ,
      a • onesVec ι + h₁ + ε₁ = α ∧ a • onesVec ι + h₂ + ε₂ = α ∧
      dotProduct h₁ (onesVec ι) = 0 ∧ dotProduct ε₁ (onesVec ι) = 0 ∧
      dotProduct h₂ (onesVec ι) = 0 ∧ dotProduct ε₂ (onesVec ι) = 0 ∧ h₁ ≠ h₂ := by
  classical
  intro a
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let v : ι → ℝ := Pi.single i₀ 1 - Pi.single i₁ 1
  have hv_m : dotProduct v (onesVec ι) = 0 := by simp [v, dotProduct, Pi.single_apply]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    simpa [v, Pi.single_eq_same, Pi.single_eq_of_ne hne] using congrFun h0 i₀
  let α₀ : ι → ℝ := α - a • onesVec ι
  have hα₀_m : dotProduct α₀ (onesVec ι) = 0 := by
    have h11 : dotProduct (onesVec ι) (onesVec ι) = (Fintype.card ι : ℝ) := by simp [dotProduct]
    simp only [α₀, sub_dotProduct, smul_dotProduct, smul_eq_mul, h11, a, dotProduct_smul]
    field_simp [hn]; ring
  exact ⟨0, α₀, v, α₀ - v, by ext i; simp [α₀], by ext i; simp [α₀], by simp, hα₀_m, hv_m,
    by simp [sub_dotProduct, hα₀_m, hv_m], Ne.symm hv_ne⟩

/-- Non-uniqueness of mean-zero decompositions `α = h + ε` for mean-zero `α` on nontrivial index
types (`remark:mean_decomposition_nonunique`). -/
theorem mean_decomposition_nonunique_of_mean_zero {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α : ι → ℝ} (hα : dotProduct α (onesVec ι) = 0) :
    ∃ h₁ ε₁ h₂ ε₂ : ι → ℝ,
      h₁ + ε₁ = α ∧ h₂ + ε₂ = α ∧ dotProduct h₁ (onesVec ι) = 0 ∧
      dotProduct ε₁ (onesVec ι) = 0 ∧ dotProduct h₂ (onesVec ι) = 0 ∧
      dotProduct ε₂ (onesVec ι) = 0 ∧ h₁ ≠ h₂ := by
  obtain ⟨h₁, ε₁, h₂, ε₂, h1, h2, hm1, em1, hm2, em2, hne⟩ := mean_decomposition_nonunique α
  have ha : dotProduct α ((1 / (Fintype.card ι : ℝ)) • onesVec ι) = 0 := by
    simp [dotProduct_smul, hα]
  rw [ha, zero_smul, zero_add] at h1 h2
  exact ⟨h₁, ε₁, h₂, ε₂, h1, h2, hm1, em1, hm2, em2, hne⟩

end PotentialOutcomeAndDecomp

section NormalizedAndSpectralHomophily

variable {ι : Type*} [Fintype ι]

/-- Symmetric normalized Laplacian `L_sym = I - D^{-1/2} W D^{-1/2}` (Appendix C.1, Remark 7). -/
@[expose] def symmNormalizedLaplacian [DecidableEq ι] (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - Matrix.diagonal (fun i ↦ (Real.sqrt (weightedDegree W i))⁻¹) * W *
    Matrix.diagonal (fun i ↦ (Real.sqrt (weightedDegree W i))⁻¹)

/-- The symmetric normalized Laplacian of a symmetric weight matrix is symmetric. -/
theorem isHermitian_symmNormalizedLaplacian [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hSym : W.IsSymm) : (symmNormalizedLaplacian W).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, symmNormalizedLaplacian]
  refine Matrix.IsSymm.sub Matrix.isSymm_one ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (Matrix.isSymm_diagonal _).eq, hSym.eq, Matrix.mul_assoc]

private theorem quadForm_symmNormalizedLaplacian_decomp [DecidableEq ι] (W : Matrix ι ι ℝ)
    (g : ι → ℝ) :
    let s : ι → ℝ := fun i ↦ (Real.sqrt (weightedDegree W i))⁻¹ * g i
    dotProduct g (symmNormalizedLaplacian W *ᵥ g) =
      (∑ i, (g i ^ 2 - weightedDegree W i * s i ^ 2)) +
        dotProduct s (weightedLaplacian W *ᵥ s) := by
  intro s
  let Dhalf : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (weightedDegree W i))⁻¹)
  have hDg : Dhalf *ᵥ g = s := by ext i; simp [Dhalf, s, Matrix.mulVec_diagonal]
  have hsymm : dotProduct g (symmNormalizedLaplacian W *ᵥ g) =
      dotProduct g g - dotProduct s (W *ᵥ s) := by
    rw [symmNormalizedLaplacian, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; congr 1
    change dotProduct g ((Dhalf * W * Dhalf) *ᵥ g) = dotProduct s (W *ᵥ s)
    rw [← Matrix.mulVec_mulVec, hDg, ← Matrix.mulVec_mulVec, dotProduct_comm,
      dotProduct_mulVec_left, (Matrix.isSymm_diagonal _).eq, hDg, dotProduct_comm]
  have hlap : dotProduct s (weightedLaplacian W *ᵥ s) =
      (∑ i, weightedDegree W i * s i ^ 2) - dotProduct s (W *ᵥ s) := by
    have hL : weightedLaplacian W = Matrix.diagonal (weightedDegree W) - W := rfl
    rw [hL, Matrix.sub_mulVec, dotProduct_sub]; congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsymm, hlap, show dotProduct g g = ∑ i, g i ^ 2 by simp [dotProduct, sq],
    Finset.sum_sub_distrib]; ring

/-- Quadratic form `gᵀ L_sym g = (1/2) ∑_{i, j} W_{ij} (g_i / √d_i - g_j / √d_j)²`
for positive degrees (Appendix C.1, Remark 7). -/
theorem quadForm_symmNormalizedLaplacian [DecidableEq ι] {W : Matrix ι ι ℝ} (hSym : W.IsSymm)
    (hdeg : ∀ i, 0 < weightedDegree W i) (g : ι → ℝ) :
    dotProduct g (symmNormalizedLaplacian W *ᵥ g) =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        W i j * (g i / Real.sqrt (weightedDegree W i) -
          g j / Real.sqrt (weightedDegree W j)) ^ 2 := by
  let s : ι → ℝ := fun i ↦ (Real.sqrt (weightedDegree W i))⁻¹ * g i
  have hzero : ∑ i, (g i ^ 2 - weightedDegree W i * s i ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [s, mul_pow, inv_pow, Real.sq_sqrt (hdeg i).le]; field_simp [(hdeg i).ne']; ring
  rw [quadForm_symmNormalizedLaplacian_decomp W g, hzero, zero_add,
    quadForm_weightedLaplacian hSym s]
  simp only [s, div_eq_inv_mul]

/-- The symmetric normalized Laplacian of any weighted graph is positive semidefinite
(Appendix C.1, Remark 7). -/
theorem posSemidef_symmNormalizedLaplacian [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : IsWeightedGraph W) : (symmNormalizedLaplacian W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_symmNormalizedLaplacian hW.1, fun g ↦ ?_⟩
  simp only [star_trivial]; rw [quadForm_symmNormalizedLaplacian_decomp W g]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    (by simpa [star_trivial] using (posSemidef_weightedLaplacian hW).dotProduct_mulVec_nonneg _)
  rcases eq_or_lt_of_le (show 0 ≤ weightedDegree W i from Finset.sum_nonneg fun j _ ↦ hW.2.1 i j)
    with h0 | hpos
  · rw [← h0]; simp [sq_nonneg]
  · have hEq : weightedDegree W i * ((Real.sqrt (weightedDegree W i))⁻¹ * g i) ^ 2 = g i ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']
    rw [hEq, sub_self]

/-- Rayleigh quotient bound for `η'`-homophilous vectors with `‖g‖² ≥ κ' > 0`
(Appendix C.1, Remark 8). -/
theorem rayleigh_quotient_le_of_homophilous_norm {L : Matrix ι ι ℝ} {η' κ' : ℝ}
    (hη : 0 ≤ η') (hκ : 0 < κ') {g : ι → ℝ} (hgL : IsHomophilous L η' g)
    (hgNorm : κ' ≤ dotProduct g g) : dotProduct g (L *ᵥ g) / dotProduct g g ≤ η' / κ' :=
  (div_le_div_of_nonneg_right hgL (hκ.trans_le hgNorm).le).trans
    (div_le_div_of_nonneg_left hη hκ hgNorm)

/-- Equality case for the Rayleigh quotient `gᵀ L g / ‖g‖²` (Appendix C.1, Remark 8). -/
theorem rayleigh_quotient_eq_of_homophilous_norm {L : Matrix ι ι ℝ} {η' κ' : ℝ} {g : ι → ℝ}
    (hgL : dotProduct g (L *ᵥ g) = η') (hgNorm : dotProduct g g = κ') :
    dotProduct g (L *ᵥ g) / dotProduct g g = η' / κ' := by rw [hgL, hgNorm]

/-- Spectral homophily (Appendix C.1, Remark 8): vectors in the span of eigenvectors of
`L.toEuclideanLin` with eigenvalues `≤ lamCut` are `(lamCut * ‖g‖², L)`-homophilous. -/
theorem spectral_homophily_of_mem_spanIndices [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.toEuclideanLin.IsSymmetric) {s : Set (Fin (Fintype.card ι))} {lamCut : ℝ}
    (hcut : ∀ i ∈ s, hL.eigenvalues finrank_euclideanSpace i ≤ lamCut) {g : ι → ℝ}
    (hg : WithLp.toLp 2 g ∈ (hL.eigenvectorBasis finrank_euclideanSpace).spanIndices s) :
    IsHomophilous L (lamCut * dotProduct g g) g := by
  have hspec := hL.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace hcut hg
  have hinner : RCLike.re ⟪L.toEuclideanLin (WithLp.toLp 2 g), WithLp.toLp 2 g⟫ =
      dotProduct g (L *ᵥ g) := by
    simp [RCLike.re_to_real, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]
  have hnorm : ‖WithLp.toLp 2 g‖ ^ 2 = dotProduct g g := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  change dotProduct g (L *ᵥ g) ≤ lamCut * dotProduct g g
  rw [← hinner, ← hnorm]; exact hspec

end NormalizedAndSpectralHomophily

section NoisyNetworkHomophily

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any mean-zero `η`-homophilous vector `α` for a connected Laplacian `L` satisfies
`α = L^{†/2} β` with `‖β‖² ≤ η` for `β = L^{1/2} α` (`example:noisy_misspecification`). -/
theorem homophilous_eq_sqrt_pseudoInverse_mulVec {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {η : ℝ} {α : ι → ℝ} (hαMean : dotProduct α (onesVec ι) = 0)
    (hαHom : IsHomophilous L η α) :
    let β : ι → ℝ := CFC.sqrt L *ᵥ α
    α = CFC.sqrt L.covariancePseudoInverse *ᵥ β ∧ dotProduct β β ≤ η := by
  intro β
  exact ⟨(sqrt_pseudoInverse_mulVec_sqrt_of_dotProduct_one_eq_zero hL hαMean).symm,
    by simpa [β] using (dotProduct_sqrt_mulVec hL.1 α).trans_le hαHom⟩

/-- Noisy network observation decomposition (`example:noisy_misspecification`): if
`α = L^{†/2} β` with `‖β‖² ≤ η` and `L_obs` is PSD, then `α = h + ε` where
`h = L_obs^{†/2} β` is `η`-homophilous for `L_obs` and `ε = (L^{†/2} - L_obs^{†/2}) β`. -/
theorem noisy_network_homophily_decomp {L L_obs : Matrix ι ι ℝ}
    (hL_obs : L_obs.PosSemidef) {η : ℝ} {α β : ι → ℝ}
    (hα : α = CFC.sqrt L.covariancePseudoInverse *ᵥ β) (hβ : dotProduct β β ≤ η) :
    let h : ι → ℝ := CFC.sqrt L_obs.covariancePseudoInverse *ᵥ β
    let ε : ι → ℝ :=
      (CFC.sqrt L.covariancePseudoInverse - CFC.sqrt L_obs.covariancePseudoInverse) *ᵥ β
    α = h + ε ∧ IsHomophilous L_obs η h := by
  intro h ε
  refine ⟨by simp [h, ε, hα, Matrix.sub_mulVec], ?_⟩
  have hLobs_eq : L_obs = CFC.sqrt L_obs * CFC.sqrt L_obs :=
    (sqrt_mul_sqrt_of_posSemidef hL_obs).symm
  have hprod : CFC.sqrt L_obs.covariancePseudoInverse * L_obs *
      CFC.sqrt L_obs.covariancePseudoInverse = 1 - kernelProj L_obs := by
    calc CFC.sqrt L_obs.covariancePseudoInverse * L_obs * CFC.sqrt L_obs.covariancePseudoInverse
        = (CFC.sqrt L_obs.covariancePseudoInverse * CFC.sqrt L_obs) *
            (CFC.sqrt L_obs * CFC.sqrt L_obs.covariancePseudoInverse) := by
            conv_lhs => arg 1; arg 2; rw [hLobs_eq]
            simp only [Matrix.mul_assoc]
      _ = (L_obs * L_obs.covariancePseudoInverse) * (L_obs * L_obs.covariancePseudoInverse) := by
            rw [← (commute_sqrt_sqrt_pseudoInverse hL_obs).eq, sqrt_mul_sqrt_pseudoInverse hL_obs]
      _ = 1 - kernelProj L_obs := by
            rw [← Matrix.mul_assoc, Matrix.mul_covariancePseudoInverse_mul hL_obs, kernelProj_def,
              sub_sub_cancel]
  have hquad : dotProduct h (L_obs *ᵥ h) = dotProduct β ((1 - kernelProj L_obs) *ᵥ β) := by
    rw [dotProduct_mulVec_left, transpose_sqrt L_obs.covariancePseudoInverse,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hprod]
  have hkp : 0 ≤ dotProduct β (kernelProj L_obs *ᵥ β) := by
    simpa [star_trivial] using (posSemidef_kernelProj hL_obs).dotProduct_mulVec_nonneg β
  change dotProduct h (L_obs *ᵥ h) ≤ η
  rw [hquad, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  linarith

end NoisyNetworkHomophily

section NeighborhoodAndLinearExposure

variable {ι : Type*} [Fintype ι]

/-- Random-walk normalized graph Laplacian `L_rw = I - D^{-1} W` (`neighborhood_interference`). -/
@[expose] def normRWLaplacian [DecidableEq ι] (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - Matrix.diagonal (fun i ↦ (weightedDegree W i)⁻¹) * W

/-- When all vertex degrees are nonzero, `normRWLaplacian W = D^{-1} L`. -/
theorem normRWLaplacian_eq_diag_inv_mul_weightedLaplacian [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hdeg : ∀ i, weightedDegree W i ≠ 0) :
    normRWLaplacian W = Matrix.diagonal (fun i ↦ (weightedDegree W i)⁻¹) * weightedLaplacian W := by
  have hL : weightedLaplacian W = Matrix.diagonal (weightedDegree W) - W := rfl
  rw [normRWLaplacian, hL, Matrix.mul_sub, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, hdeg]

/-- The all-ones vector lies in the kernel of `normRWLaplacian W` when all degrees are nonzero
(`neighborhood_interference`). -/
theorem normRWLaplacian_mulVec_one [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hdeg : ∀ i, weightedDegree W i ≠ 0) : normRWLaplacian W *ᵥ onesVec ι = 0 := by
  rw [normRWLaplacian_eq_diag_inv_mul_weightedLaplacian hdeg, ← Matrix.mulVec_mulVec,
    weightedLaplacian_mulVec_one, Matrix.mulVec_zero]

/-- Exact algebraic rewrite of linear neighborhood spillover into
`α_i + (β_i + c) z_i - c (L_rw z)_i` (`neighborhood_interference`). -/
theorem neighborhood_interference_rewrite [DecidableEq ι] (W : Matrix ι ι ℝ) (α β : ι → ℝ)
    (c : ℝ) (z : ι → ℝ) (i : ι) :
    α i + β i * z i + c * ∑ j, (W i j / weightedDegree W i) * z j =
      potentialOutcome α (fun k ↦ β k + c) (fun z' ↦ -c • (normRWLaplacian W *ᵥ z')) z i := by
  have hrow : (normRWLaplacian W *ᵥ z) i = z i - (weightedDegree W i)⁻¹ * ∑ j, W i j * z j := by
    rw [normRWLaplacian, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal]; rfl
  have hp : potentialOutcome α (fun k ↦ β k + c) (fun z' ↦ -c • (normRWLaplacian W *ᵥ z')) z i =
      α i + (β i + c) * z i + (-c • (normRWLaplacian W *ᵥ z)) i := rfl
  simp only [hp, Pi.smul_apply, smul_eq_mul, hrow, div_eq_inv_mul]
  rw [show ∑ j, (weightedDegree W i)⁻¹ * W i j * z j =
      (weightedDegree W i)⁻¹ * ∑ j, W i j * z j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

private theorem normRWLaplacian_eq_smul_of_regular [DecidableEq ι] {W : Matrix ι ι ℝ} {d : ℝ}
    (hd : 0 < d) (hreg : ∀ i, weightedDegree W i = d) :
    normRWLaplacian W = d⁻¹ • weightedLaplacian W := by
  rw [normRWLaplacian_eq_diag_inv_mul_weightedLaplacian fun i ↦ by rw [hreg i]; exact hd.ne']
  ext i j; simp [hreg i, Matrix.diagonal_mul]

/-- Repaired `γ`-interference scaling on a `d`-regular weighted graph (`neighborhood_interference`,
repairing `γ / √n` in Section 3, Example 2 to `√γ` scaling):
`s(z) = -(√γ / √(2 d n)) L z = -(√(γ d) / √(2 n)) L_rw z` is `(γ, L)`-interferent. -/
theorem neighborhood_interference_regular_bound [Nonempty ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : IsWeightedGraph W) {d γ : ℝ} (hd : 0 < d) (hreg : ∀ i, weightedDegree W i = d)
    (hγ : 0 ≤ γ) :
    let s : (ι → ℝ) → ι → ℝ := fun z ↦
      -(Real.sqrt γ / Real.sqrt (2 * d * (Fintype.card ι : ℝ))) • (weightedLaplacian W *ᵥ z)
    (∀ z, s z =
      -(Real.sqrt (γ * d) / Real.sqrt (2 * (Fintype.card ι : ℝ))) • (normRWLaplacian W *ᵥ z)) ∧
    IsInterferent (weightedLaplacian W) γ s := by
  intro s
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < 2 * d * (Fintype.card ι : ℝ) := by positivity
  have hLrw := normRWLaplacian_eq_smul_of_regular hd hreg
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hd_inv : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = d⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd.le]
  have h2 : Real.sqrt (2 * d * (Fintype.card ι : ℝ)) =
      Real.sqrt d * Real.sqrt (2 * (Fintype.card ι : ℝ)) := by
    rw [show 2 * d * (Fintype.card ι : ℝ) = d * (2 * (Fintype.card ι : ℝ)) by ring,
      Real.sqrt_mul hd.le]
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [s]; rw [hLrw, Matrix.smul_mulVec, smul_smul]; congr 1
    rw [h2, Real.sqrt_mul hγ d, ← hd_inv]
    calc -(Real.sqrt γ / (Real.sqrt d * Real.sqrt (2 * (Fintype.card ι : ℝ))))
        = -(Real.sqrt γ * (Real.sqrt d * (Real.sqrt d)⁻¹) /
            (Real.sqrt d * Real.sqrt (2 * (Fintype.card ι : ℝ)))) := by
            rw [mul_inv_cancel₀ hsd, mul_one]
      _ = -(Real.sqrt γ * Real.sqrt d / Real.sqrt (2 * (Fintype.card ι : ℝ))) *
            ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
  · set L := weightedLaplacian W
    have hL := posSemidef_weightedLaplacian hW
    have hmul : dotProduct (L *ᵥ z) (L.covariancePseudoInverse *ᵥ (L *ᵥ z)) =
        dotProduct z (L *ᵥ z) := by
      rw [dotProduct_mulVec_left, Matrix.isHermitian_iff_isSymm.mp hL.isHermitian,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_covariancePseudoInverse_mul hL]
    have hcsq : (-(Real.sqrt γ / Real.sqrt (2 * d * (Fintype.card ι : ℝ)))) *
        (-(Real.sqrt γ / Real.sqrt (2 * d * (Fintype.card ι : ℝ)))) =
        γ / (2 * d * (Fintype.card ι : ℝ)) := by
      rw [neg_mul_neg, ← sq, div_pow, Real.sq_sqrt hγ, Real.sq_sqrt hden.le]
    dsimp only [s]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hmul,
      ← mul_assoc, hcsq]
    have hzLz := quadForm_weightedLaplacian_le_of_isBinaryVec hW hd.le (fun i ↦ (hreg i).le) hz
    exact (mul_le_mul_of_nonneg_left hzLz (div_nonneg hγ hden.le)).trans_eq
      (div_mul_cancel₀ γ hden.ne')

/-- On a `d`-regular weighted graph, `s(z) = -(√γ / √(2 n)) L_rw z` is `(γ, L_rw)`-interferent
(Section 3, Example 2, repairing `γ / √n` to `√γ` scaling). -/
theorem neighborhood_interference_normRW_regular_bound [Nonempty ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : IsWeightedGraph W) {d γ : ℝ} (hd : 0 < d)
    (hreg : ∀ i, weightedDegree W i = d) (hγ : 0 ≤ γ) :
    IsInterferent (normRWLaplacian W) γ (fun z ↦
      -(Real.sqrt γ / Real.sqrt (2 * (Fintype.card ι : ℝ))) • (normRWLaplacian W *ᵥ z)) := by
  intro z hz; dsimp only
  have hLrw := normRWLaplacian_eq_smul_of_regular hd hreg
  have hLrw_dag : (normRWLaplacian W).covariancePseudoInverse =
      d • (weightedLaplacian W).covariancePseudoInverse := by
    rw [hLrw, Matrix.covariancePseudoInverse_smul _ (inv_nonneg.mpr hd.le), inv_inv]
  have hs := (neighborhood_interference_regular_bound hW hd hreg hγ).2 z hz
  have hd_inv : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = d⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd.le]
  have hscale : -(Real.sqrt γ / Real.sqrt (2 * (Fintype.card ι : ℝ))) • (normRWLaplacian W *ᵥ z) =
      (Real.sqrt d)⁻¹ • (-(Real.sqrt γ / Real.sqrt (2 * d * (Fintype.card ι : ℝ))) •
        (weightedLaplacian W *ᵥ z)) := by
    rw [hLrw, Matrix.smul_mulVec, smul_smul, smul_smul]; congr 1
    rw [show 2 * d * (Fintype.card ι : ℝ) = d * (2 * (Fintype.card ι : ℝ)) by ring,
      Real.sqrt_mul hd.le, ← hd_inv]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hcoef : (Real.sqrt d)⁻¹ * (d * (Real.sqrt d)⁻¹) = 1 := by
    rw [mul_left_comm, hd_inv, mul_inv_cancel₀ hd.ne']
  rw [hscale, hLrw_dag, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (Real.sqrt d)⁻¹ * (d * ((Real.sqrt d)⁻¹ * dotProduct _ _)) =
      ((Real.sqrt d)⁻¹ * (d * (Real.sqrt d)⁻¹)) * dotProduct _ _ by ring, hcoef, one_mul]
  exact hs

/-- Linear exposure interference identity (Appendix F.3, Example 12,
repairing `L/2` to `c/2` and restoring `D⁻¹` and the minus sign): if
`s(1) - s(z) = c • (D⁻¹ W (1 - z))`, then `s(1) - s(z) = (c / 2) • (1 - D⁻¹ W x)`. -/
theorem quad_interference_linear_exposure_eq [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hdeg : ∀ i, weightedDegree W i ≠ 0) (c : ℝ) (s : (ι → ℝ) → ι → ℝ) (z x : ι → ℝ)
    (hx : x = binaryToRademacher z)
    (hs : s (onesVec ι) - s z =
      c • ((Matrix.diagonal (fun i ↦ (weightedDegree W i)⁻¹) * W) *ᵥ (onesVec ι - z))) :
    s (onesVec ι) - s z =
      (c / 2) • (onesVec ι - (Matrix.diagonal (fun i ↦ (weightedDegree W i)⁻¹) * W) *ᵥ x) := by
  have hrad (i : ι) : binaryToRademacher z i = 2 * z i - 1 := rfl
  have h1z : onesVec ι - z = (1 / 2 : ℝ) • (onesVec ι - x) := by
    ext i
    simp only [Pi.sub_apply, onesVec_apply, Pi.smul_apply, smul_eq_mul, hx, hrad]
    ring
  have hDW1 : (Matrix.diagonal (fun i ↦ (weightedDegree W i)⁻¹) * W) *ᵥ onesVec ι =
      onesVec ι := by
    ext i; rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]; exact inv_mul_cancel₀ (hdeg i)
  rw [hs, h1z, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_sub, hDW1,
    show c * (1 / 2 : ℝ) = c / 2 by ring]

/-- Exact Horvitz--Thompson interference weight decomposition (Appendix F.3, Example 12,
restoring `(1 - p) n` and repairing `(c₁ - β₁)` to
`(c₁ + β₁)`):
`⟨s(z) - s(1), z / (n p) - (1 - z) / ((1 - p) n)⟩ = ⟨β₁ x + c₁ 1, s(z) - s(1)⟩
= 2 β₁ ⟨z - 1, s(z) - s(1)⟩ + (c₁ + β₁) ⟨1, s(z) - s(1)⟩`. -/
theorem quad_interference_linear_exposure_decomp {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hn : (Fintype.card ι : ℝ) ≠ 0) (s : (ι → ℝ) → ι → ℝ) (z : ι → ℝ) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let x : ι → ℝ := binaryToRademacher z
    let c₁ : ℝ := (1 / 2 : ℝ) * (1 / (n * p) - 1 / ((1 - p) * n))
    let β₁ : ℝ := 1 / (2 * n * p * (1 - p))
    dotProduct (s z - s (onesVec ι)) (fun i ↦ z i / (n * p) - (1 - z i) / ((1 - p) * n)) =
      dotProduct (β₁ • x + c₁ • onesVec ι) (s z - s (onesVec ι)) ∧
    dotProduct (s z - s (onesVec ι)) (fun i ↦ z i / (n * p) - (1 - z i) / ((1 - p) * n)) =
      2 * β₁ * dotProduct (z - onesVec ι) (s z - s (onesVec ι)) +
        (c₁ + β₁) * dotProduct (onesVec ι) (s z - s (onesVec ι)) := by
  intro n x c₁ β₁
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hnd : n = (Fintype.card ι : ℝ) := rfl
  have hrad (i : ι) : binaryToRademacher z i = 2 * z i - 1 := rfl
  have hpt₁ : ∀ i, β₁ * x i + c₁ = z i / (n * p) - (1 - z i) / ((1 - p) * n) := fun i ↦ by
    simp only [x, c₁, β₁, hrad, hnd]; field_simp [hp0, h1p, hn]; ring
  have hpt₂ : ∀ i, 2 * β₁ * (z i - 1) + (c₁ + β₁) =
      z i / (n * p) - (1 - z i) / ((1 - p) * n) := fun i ↦ by
    simp only [c₁, β₁, hnd]; field_simp [hp0, h1p, hn]; ring
  refine ⟨?_, ?_⟩
  · simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpt₁ i, mul_comm]
  · simp only [dotProduct, Pi.sub_apply, onesVec_apply, one_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hpt₂ i]; ring

/-- Upper bound on the linear-exposure interference term under quadratic domination
`|⟨z - 1, s(z) - s(1)⟩| ≤ (z - 1)ᵀ A (z - 1)` and linear bound
`|⟨1, s(z) - s(1)⟩| ≤ |⟨v, 1 - z⟩|` (Appendix F.3, Example 12). -/
theorem quad_interference_linear_exposure_bound {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hn : (Fintype.card ι : ℝ) ≠ 0) (s : (ι → ℝ) → ι → ℝ) (z : ι → ℝ)
    (A : Matrix ι ι ℝ) (v : ι → ℝ)
    (hquad : |dotProduct (z - onesVec ι) (s z - s (onesVec ι))| ≤
      dotProduct (z - onesVec ι) (A *ᵥ (z - onesVec ι)))
    (hlin : |dotProduct (onesVec ι) (s z - s (onesVec ι))| ≤ |dotProduct v (onesVec ι - z)|) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let c₁ : ℝ := (1 / 2 : ℝ) * (1 / (n * p) - 1 / ((1 - p) * n))
    let β₁ : ℝ := 1 / (2 * n * p * (1 - p))
    |dotProduct (s z - s (onesVec ι)) (fun i ↦ z i / (n * p) - (1 - z i) / ((1 - p) * n))| ≤
      2 * |β₁| * dotProduct (z - onesVec ι) (A *ᵥ (z - onesVec ι)) +
        |c₁ + β₁| * |dotProduct v (onesVec ι - z)| := by
  intro n c₁ β₁
  rw [(quad_interference_linear_exposure_decomp hp0 hp1 hn s z).2]
  calc |2 * β₁ * dotProduct (z - onesVec ι) (s z - s (onesVec ι)) +
          (c₁ + β₁) * dotProduct (onesVec ι) (s z - s (onesVec ι))|
      ≤ |2 * β₁ * dotProduct (z - onesVec ι) (s z - s (onesVec ι))| +
          |(c₁ + β₁) * dotProduct (onesVec ι) (s z - s (onesVec ι))| := abs_add_le _ _
    _ = 2 * |β₁| * |dotProduct (z - onesVec ι) (s z - s (onesVec ι))| +
          |c₁ + β₁| * |dotProduct (onesVec ι) (s z - s (onesVec ι))| := by simp [abs_mul]
    _ ≤ 2 * |β₁| * dotProduct (z - onesVec ι) (A *ᵥ (z - onesVec ι)) +
          |c₁ + β₁| * |dotProduct v (onesVec ι - z)| := by gcongr

end NeighborhoodAndLinearExposure

end Papers.arxiv_2601_17145
