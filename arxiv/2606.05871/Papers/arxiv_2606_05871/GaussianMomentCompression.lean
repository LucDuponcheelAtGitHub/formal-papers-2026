module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Ali Darijani, Jürgen
   Beyerer, Steffen Staab, "Compositional Boundaries for Density Fusion", arXiv:2606.05871 (v2),
   https://arxiv.org/abs/2606.05871, DOI: https://doi.org/10.1007/978-3-032-43514-9_9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05871.GaussianMixtures

/-!
# Moment-Matching Compression Congruence for Gaussian Mixtures

Formalization of the moment-compression congruence example in Section 5 (`sec:gmm`, line 701) of
*Compositional Boundaries for Density Fusion*: for unnormalized finite Gaussian component measures
$M = \sum_r \beta_r \delta_{(\mu_r, \Sigma_r)}$, compressing $M \ne 0$ to the single Gaussian
$\delta_{(\bar{\mu}, \bar{\Sigma})} W(M)$ matching total mass $W(M) = \sum_r \beta_r$, first
moment $m(M) = \sum_r \beta_r \mu_r$, and second raw moment $S(M) = \sum_r \beta_r (\Sigma_r +
\mu_r \mu_r^\top)$ preserves positive definiteness of the covariance matrix, is idempotent, and
satisfies the incremental compatibility condition $C(C(M) + N) = C(M + N)$.

## Main declarations

- `vecOuter`: outer product $u v^\top \in \mathbb{R}^{d \times d}$ of two vectors in
  `EuclideanSpace ℝ (Fin d)`.
- `firstMoment`, `secondRawMoment`: additive first moment $m(M) = \sum_r \beta_r \mu_r$ and
  second raw moment $S(M) = \sum_r \beta_r (\Sigma_r + \mu_r \mu_r^\top)$.
- `momentMatchedCov_posDef`: proof that the moment-matched covariance
  $\bar{\Sigma} = W(M)^{-1} S(M) - \bar{\mu} \bar{\mu}^\top$ is positive definite whenever
  $M \ne 0$.
- `momentCompression`, `momentCompression_safe`: moment-matching compression operator to one
  Gaussian and verification of $C(0) = 0$, idempotence, moment preservation, and incremental
  compatibility $C(C(M) + N) = C(M + N)$.

## Source correspondence

- `main.tex`, Section 5 (`sec:gmm`), line 701 (moment compression to one Gaussian).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05871

section MomentCompression

/-- Outer product $u v^\top \in \mathbb{R}^{d \times d}$ of two vectors in
`EuclideanSpace ℝ (Fin d)`. -/
def vecOuter {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Entrywise evaluation of `vecOuter`. -/
@[simp]
theorem vecOuter_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    vecOuter u v i j = u i * v j := by
  simp [vecOuter]

/-- `vecOuter u u` is Hermitian (real symmetric). -/
theorem isHermitian_vecOuter_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (vecOuter u u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Quadratic form of `vecOuter u u` on `x : Fin d → ℝ` equals $(\sum_i u_i x_i)^2$. -/
theorem dotProduct_vecOuter_mulVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) :
    dotProduct x ((vecOuter u u).mulVec x) = (∑ i : Fin d, u i * x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, vecOuter_apply, sq]
  calc ∑ i : Fin d, x i * ∑ j : Fin d, u i * u j * x j
      = ∑ i : Fin d, ∑ j : Fin d, (u i * x i) * (u j * x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ i : Fin d, u i * x i) * ∑ j : Fin d, u j * x j :=
        (Finset.sum_mul_sum _ _ _ _).symm

/-- First raw moment $m(M) = \sum_r \beta_r \mu_r$ of an unnormalized Gaussian component
measure. -/
noncomputable def firstMoment {d : ℕ} (M : GaussianComponentMeasure d) :
    EuclideanSpace ℝ (Fin d) :=
  M.sum fun θ β ↦ (β : ℝ) • θ.1

/-- First moment of the zero component measure is `0`. -/
@[simp]
theorem firstMoment_zero {d : ℕ} :
    firstMoment (0 : GaussianComponentMeasure d) = 0 := by
  simp [firstMoment]

/-- First moment of a single Dirac component measure. -/
@[simp]
theorem firstMoment_single {d : ℕ} (θ : GaussianParam d) (β : NNReal) :
    firstMoment (Finsupp.single θ β) = (β : ℝ) • θ.1 := by
  simp [firstMoment]

/-- First moment is additive on unnormalized component measures. -/
theorem firstMoment_add {d : ℕ} (M N : GaussianComponentMeasure d) :
    firstMoment (M + N) = firstMoment M + firstMoment N := by
  simp only [firstMoment]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Second raw moment $S(M) = \sum_r \beta_r (\Sigma_r + \mu_r \mu_r^\top)$ of an unnormalized
Gaussian component measure. -/
noncomputable def secondRawMoment {d : ℕ} (M : GaussianComponentMeasure d) :
    Matrix (Fin d) (Fin d) ℝ :=
  M.sum fun θ β ↦ (β : ℝ) • (θ.2.1 + vecOuter θ.1 θ.1)

/-- Second raw moment of the zero component measure is `0`. -/
@[simp]
theorem secondRawMoment_zero {d : ℕ} :
    secondRawMoment (0 : GaussianComponentMeasure d) = 0 := by
  simp [secondRawMoment]

/-- Second raw moment of a single Dirac component measure. -/
@[simp]
theorem secondRawMoment_single {d : ℕ} (θ : GaussianParam d) (β : NNReal) :
    secondRawMoment (Finsupp.single θ β) = (β : ℝ) • (θ.2.1 + vecOuter θ.1 θ.1) := by
  simp [secondRawMoment]

/-- Second raw moment is additive on unnormalized component measures. -/
theorem secondRawMoment_add {d : ℕ} (M N : GaussianComponentMeasure d) :
    secondRawMoment (M + N) = secondRawMoment M + secondRawMoment N := by
  simp only [secondRawMoment]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Total mass of any unnormalized Gaussian component measure is non-negative. -/
theorem totalMass_nonneg {d : ℕ} (M : GaussianComponentMeasure d) : 0 ≤ totalMass M := by
  rw [totalMass_def]
  exact Finsupp.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- Total mass of a non-zero unnormalized Gaussian component measure is strictly positive. -/
theorem totalMass_pos_of_ne_zero {d : ℕ} {M : GaussianComponentMeasure d} (hM : M ≠ 0) :
    0 < totalMass M := by
  obtain ⟨θ, hθ⟩ := Finsupp.support_nonempty_iff.mpr hM
  have hβ_pos : 0 < (M θ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp hθ))
  rw [totalMass_def, Finsupp.sum]
  exact lt_of_lt_of_le hβ_pos
    (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hθ)

/-- Moment-matched mean $\bar{\mu} = W(M)^{-1} m(M)$. -/
noncomputable def momentMean {d : ℕ} (M : GaussianComponentMeasure d) :
    EuclideanSpace ℝ (Fin d) :=
  (totalMass M)⁻¹ • firstMoment M

/-- Moment-matched covariance $\bar{\Sigma} = W(M)^{-1} S(M) - \bar{\mu} \bar{\mu}^\top$. -/
noncomputable def momentCov {d : ℕ} (M : GaussianComponentMeasure d) :
    Matrix (Fin d) (Fin d) ℝ :=
  (totalMass M)⁻¹ • secondRawMoment M - vecOuter (momentMean M) (momentMean M)

private theorem isHermitian_momentCov {d : ℕ} (M : GaussianComponentMeasure d) :
    (momentCov M).IsHermitian := by
  dsimp [momentCov]
  refine Matrix.IsHermitian.sub ?_ (isHermitian_vecOuter_self _)
  rw [secondRawMoment, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_induction _ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun θ _ ↦ ?_
  have hθj : ∀ i j : Fin d, θ.2.1 j i = θ.2.1 i j := fun i j ↦ by
    simpa using congrFun (congrFun θ.2.2.1 i) j
  ext i j
  simp [Matrix.conjTranspose_apply, hθj i j]
  ring

private theorem finsupp_quad_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) =
      dotProduct (star ⇑x) (A.mulVec ⇑x) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive definiteness of the moment-matched covariance $\bar{\Sigma}$ whenever $M \ne 0$
(`main.tex`, Section 5, line 701). -/
theorem momentMatchedCov_posDef {d : ℕ} {M : GaussianComponentMeasure d} (hM : M ≠ 0) :
    (momentCov M).PosDef := by
  refine ⟨isHermitian_momentCov M, fun x hx ↦ ?_⟩
  rw [finsupp_quad_eq_dotProduct]
  have hW_pos : 0 < totalMass M := totalMass_pos_of_ne_zero hM
  have hW_ne : totalMass M ≠ 0 := hW_pos.ne'
  set μbar := momentMean M
  let a : GaussianParam d → ℝ := fun θ ↦ ∑ i : Fin d, θ.1 i * x i
  let abar : ℝ := ∑ i : Fin d, μbar i * x i
  have habar_sum : M.sum (fun θ β ↦ (β : ℝ) * a θ) = totalMass M * abar := by
    have hμbar_coord : ∀ i : Fin d, totalMass M * μbar i = M.sum fun θ β ↦ (β : ℝ) * θ.1 i := by
      intro i
      have h1 : totalMass M • μbar = firstMoment M := by
        dsimp [μbar, momentMean]
        rw [smul_smul, mul_inv_cancel₀ hW_ne, one_smul]
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h1
      simpa [firstMoment, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    calc M.sum (fun θ β ↦ (β : ℝ) * a θ)
        = ∑ θ ∈ M.support, ∑ i : Fin d, (M θ : ℝ) * (θ.1 i * x i) := by
          simp only [Finsupp.sum, a, Finset.mul_sum]
      _ = ∑ i : Fin d, (∑ θ ∈ M.support, (M θ : ℝ) * θ.1 i) * x i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun θ _ ↦ by ring
      _ = ∑ i : Fin d, (totalMass M * μbar i) * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hμbar_coord i]; rfl
      _ = totalMass M * abar := by
          simp only [abar, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hS_quad : dotProduct (star ⇑x) ((secondRawMoment M).mulVec ⇑x) =
      M.sum fun θ β ↦ (β : ℝ) * (dotProduct (star ⇑x) (θ.2.1.mulVec ⇑x) + a θ ^ 2) := by
    simp only [secondRawMoment, Finsupp.sum, Matrix.sum_mulVec, dotProduct_sum,
      Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, smul_eq_mul,
      star_trivial, dotProduct_vecOuter_mulVec]
    rfl
  have hcov_quad : totalMass M * dotProduct (star ⇑x) ((momentCov M).mulVec ⇑x) =
      M.sum fun θ β ↦ (β : ℝ) * (dotProduct (star ⇑x) (θ.2.1.mulVec ⇑x) + (a θ - abar) ^ 2) := by
    have h1 : dotProduct (star ⇑x) ((momentCov M).mulVec ⇑x) =
        (totalMass M)⁻¹ * dotProduct (star ⇑x) ((secondRawMoment M).mulVec ⇑x) - abar ^ 2 := by
      simp only [momentCov, μbar, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_vecOuter_mulVec, abar]
    rw [h1, mul_sub, mul_inv_cancel_left₀ hW_ne, hS_quad]
    have hvar : M.sum (fun θ β ↦ (β : ℝ) * (a θ - abar) ^ 2) =
        M.sum (fun θ β ↦ (β : ℝ) * a θ ^ 2) - totalMass M * abar ^ 2 := by
      have hW_sum : (∑ θ ∈ M.support, (M θ : ℝ)) = totalMass M := by
        rw [totalMass_def, Finsupp.sum]
      have ha_sum : (∑ θ ∈ M.support, (M θ : ℝ) * a θ) = totalMass M * abar := habar_sum
      simp only [Finsupp.sum]
      calc ∑ θ ∈ M.support, (M θ : ℝ) * (a θ - abar) ^ 2
          = ∑ θ ∈ M.support, (M θ : ℝ) * a θ ^ 2 -
              2 * abar * ∑ θ ∈ M.support, (M θ : ℝ) * a θ +
              abar ^ 2 * ∑ θ ∈ M.support, (M θ : ℝ) := by
            simp only [Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun θ _ ↦ by ring
        _ = ∑ θ ∈ M.support, (M θ : ℝ) * a θ ^ 2 -
              2 * abar * (totalMass M * abar) + abar ^ 2 * totalMass M := by
            rw [ha_sum, hW_sum]
        _ = ∑ θ ∈ M.support, (M θ : ℝ) * a θ ^ 2 - totalMass M * abar ^ 2 := by ring
    simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib] at hvar ⊢
    linarith
  obtain ⟨θ₀, hθ₀⟩ := Finsupp.support_nonempty_iff.mpr hM
  have hβ₀_pos : 0 < (M θ₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp hθ₀))
  have hq₀_pos : 0 < dotProduct (star ⇑x) (θ₀.2.1.mulVec ⇑x) := by
    have hpos := θ₀.2.2.2 hx
    rwa [finsupp_quad_eq_dotProduct] at hpos
  have hq_nonneg : ∀ θ : GaussianParam d, 0 ≤ dotProduct (star ⇑x) (θ.2.1.mulVec ⇑x) := by
    intro θ
    have hnn := θ.2.2.posSemidef.2 x
    rwa [finsupp_quad_eq_dotProduct] at hnn
  have hterm₀_pos : 0 < (M θ₀ : ℝ) *
      (dotProduct (star ⇑x) (θ₀.2.1.mulVec ⇑x) + (a θ₀ - abar) ^ 2) :=
    mul_pos hβ₀_pos (add_pos_of_pos_of_nonneg hq₀_pos (sq_nonneg _))
  have hsum_pos : 0 < M.sum fun θ β ↦
      (β : ℝ) * (dotProduct (star ⇑x) (θ.2.1.mulVec ⇑x) + (a θ - abar) ^ 2) := by
    rw [Finsupp.sum]
    have hle := Finset.single_le_sum
      (f := fun θ ↦ (M θ : ℝ) * (dotProduct (star ⇑x) (θ.2.1.mulVec ⇑x) + (a θ - abar) ^ 2))
      (fun θ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (add_nonneg (hq_nonneg θ) (sq_nonneg _))) hθ₀
    exact lt_of_lt_of_le hterm₀_pos hle
  rw [← hcov_quad] at hsum_pos
  exact pos_of_mul_pos_right hsum_pos hW_pos.le

/-- Moment-matching compression $C : \mathcal{M} \to \mathcal{M}$ mapping $0 \mapsto 0$ and any
$M \ne 0$ to the single Gaussian component $\delta_{(\bar{\mu}, \bar{\Sigma})} W(M)$ with
matched mass, mean, and covariance (`main.tex`, Section 5, line 701). -/
noncomputable def momentCompression {d : ℕ} (M : GaussianComponentMeasure d) :
    GaussianComponentMeasure d := by
  classical
  exact if hM : M = 0 then 0
    else Finsupp.single ⟨momentMean M, ⟨momentCov M, momentMatchedCov_posDef hM⟩⟩
      (NNReal.mk (totalMass M) (totalMass_nonneg M))

/-- `momentCompression` maps `0` to `0`. -/
@[simp]
theorem momentCompression_zero {d : ℕ} :
    momentCompression (0 : GaussianComponentMeasure d) = 0 := by
  simp [momentCompression]

/-- `momentCompression` preserves total mass, first moment, and second raw moment. -/
theorem momentCompression_moments {d : ℕ} (M : GaussianComponentMeasure d) :
    totalMass (momentCompression M) = totalMass M ∧
    firstMoment (momentCompression M) = firstMoment M ∧
    secondRawMoment (momentCompression M) = secondRawMoment M := by
  classical
  by_cases hM : M = 0
  · subst hM; simp
  · have hW_ne : totalMass M ≠ 0 := (totalMass_pos_of_ne_zero hM).ne'
    have hcomp : momentCompression M =
        Finsupp.single ⟨momentMean M, ⟨momentCov M, momentMatchedCov_posDef hM⟩⟩
          (NNReal.mk (totalMass M) (totalMass_nonneg M)) := by
      simp [momentCompression, hM]
    rw [hcomp]
    refine ⟨by simp, ?_, ?_⟩
    · rw [firstMoment_single]
      dsimp [momentMean]
      rw [smul_smul, mul_inv_cancel₀ hW_ne, one_smul]
    · rw [secondRawMoment_single]
      dsimp [momentCov]
      rw [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hW_ne, one_smul, sub_add_cancel]

private theorem momentCompression_eq_of_moments_eq {d : ℕ} {M N : GaussianComponentMeasure d}
    (hW : totalMass M = totalMass N) (hm : firstMoment M = firstMoment N)
    (hS : secondRawMoment M = secondRawMoment N) :
    momentCompression M = momentCompression N := by
  classical
  have hM0_iff : M = 0 ↔ N = 0 := by
    constructor
    · intro h0
      by_contra hN
      have hpos := totalMass_pos_of_ne_zero hN
      rw [← hW, h0, totalMass_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro h0
      by_contra hM
      have hpos := totalMass_pos_of_ne_zero hM
      rw [hW, h0, totalMass_zero] at hpos
      exact lt_irrefl 0 hpos
  by_cases hM : M = 0
  · have hN : N = 0 := hM0_iff.mp hM
    simp [momentCompression, hM, hN]
  · have hN : N ≠ 0 := fun hN0 ↦ hM (hM0_iff.mpr hN0)
    have hmean : momentMean M = momentMean N := by
      dsimp [momentMean]; rw [hW, hm]
    have hcov : momentCov M = momentCov N := by
      dsimp [momentCov]; rw [hW, hS, hmean]
    have hparam :
        (⟨momentMean M, ⟨momentCov M, momentMatchedCov_posDef hM⟩⟩ : GaussianParam d) =
          ⟨momentMean N, ⟨momentCov N, momentMatchedCov_posDef hN⟩⟩ := by
      ext1
      · exact hmean
      · exact Subtype.ext hcov
    have hwt : NNReal.mk (totalMass M) (totalMass_nonneg M) =
        NNReal.mk (totalMass N) (totalMass_nonneg N) := Subtype.ext hW
    simp only [momentCompression, hM, hN, ↓reduceDIte]
    rw [hparam, hwt]

/-- Moment-matching compression is safe (`main.tex`, Section 5, line 701): it maps `0` to `0`, is
idempotent, preserves total mass, first moment, and second raw moment, and satisfies the
incremental compatibility condition $C(C(M) + N) = C(M + N)$ of Theorem
`\ref{thm:compression-congruence}`. -/
theorem momentCompression_safe {d : ℕ} :
    momentCompression (0 : GaussianComponentMeasure d) = 0 ∧
    (∀ M : GaussianComponentMeasure d,
      momentCompression (momentCompression M) = momentCompression M) ∧
    (∀ M : GaussianComponentMeasure d,
      totalMass (momentCompression M) = totalMass M ∧
      firstMoment (momentCompression M) = firstMoment M ∧
      secondRawMoment (momentCompression M) = secondRawMoment M) ∧
    (∀ M N : GaussianComponentMeasure d,
      momentCompression (momentCompression M + N) = momentCompression (M + N)) := by
  refine ⟨momentCompression_zero, ?_, momentCompression_moments, ?_⟩
  · intro M
    obtain ⟨hW, hm, hS⟩ := momentCompression_moments M
    exact momentCompression_eq_of_moments_eq hW hm hS
  · intro M N
    obtain ⟨hW, hm, hS⟩ := momentCompression_moments M
    refine momentCompression_eq_of_moments_eq ?_ ?_ ?_
    · rw [totalMass_add, hW, totalMass_add]
    · rw [firstMoment_add, hm, firstMoment_add]
    · rw [secondRawMoment_add, hS, secondRawMoment_add]

end MomentCompression

end Papers.arxiv_2606_05871
