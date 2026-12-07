module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Bergermann, Francesco Gravili, Valeria
   Simoncini, Martin Stoll, "Edge-based Katz centralities for spatio-temporal multiplex
   networks", arXiv:2609.24638 (v2), https://arxiv.org/abs/2609.24638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24638.ChebyshevApprox
public import Papers.arxiv_2609_24638.SpectralWalkLemmas

/-!
# Spectral `H^{-1/2}` Resolvent Decay Estimate

This module formalizes the spectral `H^{-1/2}` resolvent-vector exponential decay bound for
normalized resolvent columns `v_j = K(A) e_j / √(K(A)_{j,j})` supporting Proposition 4.7
(`prop:block_decay`) of Bergermann, Gravili, Simoncini, and Stoll (*Edge-based Katz centralities
for spatio-temporal multiplex networks*, `arXiv:2609.24638v2`), building on `ChebyshevApprox`
and `SpectralWalkLemmas`, verified under standard Lean axioms.

## Main declarations

* `abs_dotProduct_resUnitVec_le`: exponential decay bound
  `|y ⬝ᵥ v_j| ≤ √(2 C) λ^d ‖y‖₂` when `supp(y)` lies at graph distance `≥ d ≥ 1` from `j`.

## Source correspondence

* **Section 4, Lemma 4.5 & Proposition 4.7** (`lem:lemma2`, `prop:block_decay`,
  `main.tex:476-535`): spectral `H^{-1/2}` resolvent-vector decay
  (`abs_dotProduct_resUnitVec_le`).
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section SpectralHalfInverse

open Polynomial

private lemma aeval_entry_eq_zero_of_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {H : Matrix ι ι ℝ} (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → H u v = 0)
    (p : ℝ[X]) {i j : ι} (h : ¬G.Reachable i j ∨ p.natDegree < G.dist i j) :
    (aeval H p) i j = 0 := by
  rw [aeval_def, eval₂_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul]
  rcases h with hnr | hdeg
  · rw [pow_entry_eq_zero_of_not_reachable hsupp k hnr, mul_zero]
  · by_cases hreach : G.Reachable i j
    · rw [pow_entry_eq_zero_of_lt_dist hsupp k hreach (by omega), mul_zero]
    · rw [pow_entry_eq_zero_of_not_reachable hsupp k hreach, mul_zero]

private lemma repr_aeval_mulVec_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (p : ℝ[X]) (v : ι → ℝ) (k : ι) :
    hH.eigenvectorBasis.repr (WithLp.toLp 2 (aeval H p *ᵥ v)) k =
      p.eval (hH.eigenvalues k) * hH.eigenvectorBasis.repr (WithLp.toLp 2 v) k := by
  have hvec : WithLp.toLp 2 (aeval H p *ᵥ v) =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m • WithLp.toLp 2 ((H ^ m) *ᵥ v) := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, aeval_def, eval₂_eq_sum_range,
      Matrix.sum_mulVec, ← Algebra.smul_def, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [hvec, map_sum, WithLp.ofLp_sum, Finset.sum_apply, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    repr_pow_mulVec_of_isHermitian hH m v k]
  ring

/-- Spectral `H^{-1/2}` resolvent-column bound: if `y` is supported on vertices unreachable from
`j` or at graph distance at least `d ≥ 1` from `j`, then
`|y ⬝ᵥ (K(A) e_j)| ≤ √(2 C) λ^d ‖y‖₂ √(K(A)_{j,j})`. -/
lemma abs_dotProduct_resolvent_mulVec_le_of_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A : Matrix ι ι ℝ} {cα : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1)
    (hA : A.IsHermitian) (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0)
    (j : ι) (y : ι → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hy_dist : ∀ u : ι, y u ≠ 0 → ¬G.Reachable u j ∨ d ≤ G.dist u j) :
    |y ⬝ᵥ (resolvent A *ᵥ basisVec j)| ≤
      Real.sqrt (2 * decayConst cα) * (decayRate cα) ^ d * euclidNorm y *
        Real.sqrt (resolvent A j j) := by
  let a := 1 - cα; let b := 1 + cα
  have ha : 0 < a := sub_pos.mpr hc1
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨p, hp_deg, hp⟩ := exists_chebyshev_sqrt_approx (d - 1) ha hab
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hlam_eq : (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1) = decayRate cα := by
    rw [decayRate_def]
  have hC_le : (1 + Real.sqrt (b / a)) ^ 2 / (2 * b) ≤ decayConst cα := by
    rw [decayConst_def]; exact le_max_right _ _
  let hH := Matrix.isHermitian_one.sub hA
  have hH_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → (1 - A) u v = 0 := fun u v huv hnadj ↦ by
    simp [Matrix.sub_apply, huv, hsupp u v huv hnadj]
  have hy_ortho : y ⬝ᵥ (aeval (1 - A) p *ᵥ basisVec j) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hyu : y u = 0
    · simp [hyu]
    · have hae : (aeval (1 - A) p) u j = 0 := by
        refine aeval_entry_eq_zero_of_dist hH_supp p ?_
        rcases hy_dist u hyu with hnr | hle
        · exact .inl hnr
        · exact .inr (lt_of_le_of_lt hp_deg (by omega))
      have hmul : (aeval (1 - A) p *ᵥ basisVec j) u = (aeval (1 - A) p) u j := by
        simp [Matrix.mulVec, dotProduct, basisVec_apply]
      rw [hmul, hae, mul_zero]
  have hdiff : y ⬝ᵥ (resolvent A *ᵥ basisVec j) =
      y ⬝ᵥ (resolvent A *ᵥ basisVec j - aeval (1 - A) p *ᵥ basisVec j) := by
    rw [dotProduct_sub, hy_ortho, sub_zero]
  let eig := hH.eigenvectorBasis
  let γ : ι → ℝ := fun k ↦ eig.repr (WithLp.toLp 2 y) k
  let β : ι → ℝ := fun k ↦ eig.repr (WithLp.toLp 2 (basisVec j)) k
  let μ : ι → ℝ := hH.eigenvalues
  have hμ_mem : ∀ k, μ k ∈ Set.Icc a b := fun k ↦ eigenvalues_one_sub_mem_Icc hA hspec k
  have hμ_pos : ∀ k, 0 < μ k := fun k ↦ lt_of_lt_of_le ha (hμ_mem k).1
  have hdot_spec : y ⬝ᵥ (resolvent A *ᵥ basisVec j) =
      ∑ k : ι, (γ k * ((1 - μ k * p.eval (μ k)) / Real.sqrt (μ k))) *
        (β k / Real.sqrt (μ k)) := by
    rw [hdiff, dotProduct_eq_sum_repr eig]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub_rep : eig.repr (WithLp.toLp 2 (resolvent A *ᵥ basisVec j -
        aeval (1 - A) p *ᵥ basisVec j)) k = ((μ k)⁻¹ - p.eval (μ k)) * β k := by
      have hmin : WithLp.toLp 2 (resolvent A *ᵥ basisVec j - aeval (1 - A) p *ᵥ basisVec j) =
          WithLp.toLp 2 (resolvent A *ᵥ basisVec j) -
            WithLp.toLp 2 (aeval (1 - A) p *ᵥ basisVec j) := rfl
      rw [hmin, map_sub, WithLp.ofLp_sub, Pi.sub_apply, repr_resolvent_mulVec hA hc1 hspec,
        repr_aeval_mulVec_of_isHermitian hH p]
      ring
    rw [hsub_rep]
    have hμk_ne : μ k ≠ 0 := ne_of_gt (hμ_pos k)
    have hsq : Real.sqrt (μ k) * Real.sqrt (μ k) = μ k := Real.mul_self_sqrt (le_of_lt (hμ_pos k))
    have hsq_ne : Real.sqrt (μ k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hμ_pos k))
    calc γ k * (((μ k)⁻¹ - p.eval (μ k)) * β k)
        = γ k * (((1 - μ k * p.eval (μ k)) / (Real.sqrt (μ k) * Real.sqrt (μ k))) * β k) := by
          rw [hsq]; field_simp [hμk_ne]
      _ = (γ k * ((1 - μ k * p.eval (μ k)) / Real.sqrt (μ k))) * (β k / Real.sqrt (μ k)) := by
          field_simp [hsq_ne]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k ↦ γ k * ((1 - μ k * p.eval (μ k)) / Real.sqrt (μ k)))
    (fun k ↦ β k / Real.sqrt (μ k))
  rw [← hdot_spec] at hcs
  have hlam_nonneg := decayRate_nonneg (le_of_lt hc0) hc1
  have hC_pos := decayConst_pos hc1
  have hfirst : ∑ k : ι, (γ k * ((1 - μ k * p.eval (μ k)) / Real.sqrt (μ k))) ^ 2 ≤
      2 * decayConst cα * decayRate cα ^ (2 * d) * euclidNorm y ^ 2 := by
    have hterm : ∀ k : ι, (γ k * ((1 - μ k * p.eval (μ k)) / Real.sqrt (μ k))) ^ 2 ≤
        (2 * decayConst cα * decayRate cα ^ (2 * d)) * γ k ^ 2 := by
      intro k
      have hpk := hp (μ k) (hμ_mem k)
      rw [hd_eq, hlam_eq] at hpk
      have hpk2 : |1 - μ k * p.eval (μ k)| ≤
          Real.sqrt (2 * decayConst cα) * decayRate cα ^ d * Real.sqrt (μ k) := by
        refine le_trans hpk ?_
        gcongr
      have hsq1 : (1 - μ k * p.eval (μ k)) ^ 2 ≤
          (2 * decayConst cα * decayRate cα ^ (2 * d)) * μ k := by
        have hsq : (1 - μ k * p.eval (μ k)) ^ 2 ≤
            (Real.sqrt (2 * decayConst cα) * decayRate cα ^ d * Real.sqrt (μ k)) ^ 2 := by
          rw [← sq_abs (1 - μ k * p.eval (μ k))]
          exact pow_le_pow_left₀ (abs_nonneg _) hpk2 2
        refine le_trans hsq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt (hμ_pos k)),
          ← pow_mul, mul_comm d 2]
      have hdiv : (1 - μ k * p.eval (μ k)) ^ 2 / μ k ≤
          2 * decayConst cα * decayRate cα ^ (2 * d) :=
        (div_le_iff₀ (hμ_pos k)).mpr hsq1
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt (hμ_pos k)), mul_comm (γ k ^ 2)]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    refine le_trans (Finset.sum_le_sum fun k _ ↦ hterm k) ?_
    rw [← Finset.mul_sum, euclidNorm_sq_eq_sum_repr_sq eig y]
  have hsecond : ∑ k : ι, (β k / Real.sqrt (μ k)) ^ 2 = resolvent A j j := by
    rw [resolvent_diag_eq_sum hA hc1 hspec j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (le_of_lt (hμ_pos k)), div_eq_inv_mul]
  have hsum_nonneg : 0 ≤ ∑ k : ι, (β k / Real.sqrt (μ k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiag_nonneg : 0 ≤ resolvent A j j := by rwa [← hsecond]
  have hsq_bound : (y ⬝ᵥ (resolvent A *ᵥ basisVec j)) ^ 2 ≤
      (Real.sqrt (2 * decayConst cα) * decayRate cα ^ d * euclidNorm y *
        Real.sqrt (resolvent A j j)) ^ 2 := by
    refine le_trans hcs (le_trans (mul_le_mul_of_nonneg_right hfirst hsum_nonneg) ?_)
    rw [hsecond, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hdiag_nonneg, ← pow_mul, mul_comm d 2]
  exact abs_le_of_sq_le_sq hsq_bound (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg _) (pow_nonneg hlam_nonneg d)) (euclidNorm_nonneg y)) (Real.sqrt_nonneg _))

/-- Spectral `H^{-1/2}` resolvent-vector exponential decay bound: if `y` is supported on vertices
unreachable from `j` or at graph distance at least `d ≥ 1` from `j`, then
`|y ⬝ᵥ resUnitVec A j| ≤ √(2 C) λ^d ‖y‖₂`. -/
lemma abs_dotProduct_resUnitVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A : Matrix ι ι ℝ} {cα : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1)
    (hA : A.IsHermitian) (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0)
    (j : ι) (y : ι → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hy_dist : ∀ u : ι, y u ≠ 0 → ¬G.Reachable u j ∨ d ≤ G.dist u j) :
    |y ⬝ᵥ resUnitVec A j| ≤
      Real.sqrt (2 * decayConst cα) * (decayRate cα) ^ d * euclidNorm y := by
  have hdiag_pos : 0 < resolvent A j j := lt_of_lt_of_le (by norm_num)
    (one_half_le_resolvent_diag hA hc1 hspec j)
  have hsqrt_pos : 0 < Real.sqrt (resolvent A j j) := Real.sqrt_pos.mpr hdiag_pos
  have hdot := abs_dotProduct_resolvent_mulVec_le_of_dist hc0 hc1 hA hspec hsupp j y d hd hy_dist
  rw [resUnitVec_def, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsqrt_pos)]
  rw [one_div_mul_eq_div, div_le_iff₀ hsqrt_pos]
  exact hdot

end SpectralHalfInverse

end Papers.arxiv_2609_24638
