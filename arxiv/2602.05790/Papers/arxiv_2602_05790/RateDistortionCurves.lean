module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.RandomCodingCurves

/-!
# Basis-Invariant Encoder Scaling and Semi-Flat Spectrum Optimality

This module re-exports the implicit waterfilling and random-coding rate-distortion curves and
formalizes the optimal encoder scaling parameter $\tau$ and exact semi-flat spectrum optimality from
`arXiv:2602.05790v2` under standard Lean axioms:

* Optimal scaling parameter `tauVec`, basis-independent matrix form `tauMatrix`, clamped form
  `tauClamped`, and orthogonal-diagonalization invariance
  `tauMatrix_eq_tauVec_of_orthogonal_diagonal` (including repeated eigenvalues).
* Exact coincidence of random-coding and waterfilling tradeoffs on semi-flat spectra
  (`IsSemiFlatSpectrum`, `rcDistortion_eq_wfDistortionVec_of_isSemiFlat`,
  `rcRate_eq_wfRate_of_isSemiFlat`).

## Main declarations

* `Papers.arxiv_2602_05790.tauVec`
* `Papers.arxiv_2602_05790.tauMatrix`
* `Papers.arxiv_2602_05790.tauMatrix_eq_tauVec_of_orthogonal_diagonal`
* `Papers.arxiv_2602_05790.tauClamped`
* `Papers.arxiv_2602_05790.IsSemiFlatSpectrum`
* `Papers.arxiv_2602_05790.rcDistortion_eq_wfDistortionVec_of_isSemiFlat`
* `Papers.arxiv_2602_05790.rcRate_eq_wfRate_of_isSemiFlat`

## Source correspondence

* `intro.tex` (lines 302–305).
* `ProofSketch.tex` (`\label{subsec:geom_int}`, lines 58–65).
* `random_coding_general.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open Matrix Real BigOperators

/-! ### Optimal Encoder Scaling $\tau$ and Orthogonal-Basis Invariance -/

/-- Optimal encoder scaling parameter
$\tau(V, \lambda) = (T \sum_j V_j^2 \lambda_j^2 / (1 + \lambda_j T)^2)^{1/2}
(\sum_j \lambda_j / (1 + \lambda_j T))^{-1/2}$. -/
noncomputable def tauVec {n : ℕ} (lam V : Fin n → ℝ) (Rstar : ℝ) : ℝ :=
  let T := rcParamOfRate lam Rstar
  √(T * ∑ j : Fin n, V j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) /
    √(∑ j : Fin n, lam j / (1 + lam j * T))

theorem tauVec_def {n : ℕ} (lam V : Fin n → ℝ) (Rstar : ℝ) :
    tauVec lam V Rstar =
      √(rcParamOfRate lam Rstar *
          ∑ j : Fin n, V j ^ 2 * lam j ^ 2 / (1 + lam j * rcParamOfRate lam Rstar) ^ 2) /
        √(∑ j : Fin n, lam j / (1 + lam j * rcParamOfRate lam Rstar)) := by
  rfl

theorem tauVec_nonneg {n : ℕ} (lam V : Fin n → ℝ) (Rstar : ℝ) : 0 ≤ tauVec lam V Rstar :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem tauVec_smul_vec {n : ℕ} (lam : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) (V : Fin n → ℝ)
    (Rstar : ℝ) :
    tauVec lam (a • V) Rstar = a * tauVec lam V Rstar := by
  rw [tauVec_def, tauVec_def]
  have hsum : rcParamOfRate lam Rstar *
      ∑ j : Fin n, (a • V) j ^ 2 * lam j ^ 2 / (1 + lam j * rcParamOfRate lam Rstar) ^ 2 =
      a ^ 2 * (rcParamOfRate lam Rstar *
        ∑ j : Fin n, V j ^ 2 * lam j ^ 2 / (1 + lam j * rcParamOfRate lam Rstar) ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, mul_div_assoc, ← Finset.mul_sum]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha, mul_div_assoc]

/-- Basis-independent matrix form $\tau(W, \Sigma_X)$. -/
noncomputable def tauMatrix {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) : ℝ :=
  if hSigma : SigmaX.IsHermitian then
    tauVec hSigma.eigenvalues
      ((hSigma.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ W.ofLp) Rstar
  else
    0

theorem tauMatrix_nonneg {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) :
    0 ≤ tauMatrix W SigmaX Rstar := by
  by_cases hSigma : SigmaX.IsHermitian
  · have hd : tauMatrix W SigmaX Rstar =
        tauVec hSigma.eigenvalues
          ((hSigma.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ W.ofLp) Rstar :=
      dite_eq_left_of_eq_true (eq_true hSigma)
    rw [hd]
    exact tauVec_nonneg _ _ _
  · rw [show tauMatrix W SigmaX Rstar = 0 from dite_eq_right_of_eq_false (eq_false hSigma)]

private lemma one_add_smul_orthogonal_diagonal {n : ℕ} {V₀ : Matrix (Fin n) (Fin n) ℝ}
    (hV₀ : V₀ * V₀ᵀ = 1) (μ : Fin n → ℝ) (T : ℝ) :
    1 + T • (V₀ * Matrix.diagonal μ * V₀ᵀ) =
      V₀ * Matrix.diagonal (fun j ↦ 1 + μ j * T) * V₀ᵀ := by
  have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) + T • Matrix.diagonal μ =
      Matrix.diagonal (fun j ↦ 1 + μ j * T) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  calc
    1 + T • (V₀ * Matrix.diagonal μ * V₀ᵀ)
      = V₀ * 1 * V₀ᵀ + V₀ * (T • Matrix.diagonal μ) * V₀ᵀ := by
        rw [Matrix.mul_one, hV₀, ← Matrix.smul_mul, ← Matrix.mul_smul]
    _ = V₀ * (1 + T • Matrix.diagonal μ) * V₀ᵀ := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = V₀ * Matrix.diagonal (fun j ↦ 1 + μ j * T) * V₀ᵀ := by rw [hdiag]

private lemma resolvent_mul_orthogonal_diagonal {n : ℕ} {V₀ : Matrix (Fin n) (Fin n) ℝ}
    (hV₀ : V₀ᵀ * V₀ = 1) (μ : Fin n → ℝ) (T : ℝ) (hden : ∀ j : Fin n, 1 + μ j * T ≠ 0) :
    (V₀ * Matrix.diagonal (fun j ↦ μ j / (1 + μ j * T)) * V₀ᵀ) *
        (V₀ * Matrix.diagonal (fun j ↦ 1 + μ j * T) * V₀ᵀ) =
      V₀ * Matrix.diagonal μ * V₀ᵀ := by
  set d := fun j ↦ μ j / (1 + μ j * T)
  set r := fun j ↦ 1 + μ j * T
  have h1 : (V₀ * Matrix.diagonal d * V₀ᵀ) * (V₀ * Matrix.diagonal r * V₀ᵀ) =
      V₀ * Matrix.diagonal d * (V₀ᵀ * V₀) * Matrix.diagonal r * V₀ᵀ := by
    simp only [Matrix.mul_assoc]
  have h2 : V₀ * Matrix.diagonal d * Matrix.diagonal r * V₀ᵀ =
      V₀ * (Matrix.diagonal d * Matrix.diagonal r) * V₀ᵀ := by
    simp only [Matrix.mul_assoc]
  have hd : (fun j ↦ d j * r j) = μ := funext fun j ↦ div_mul_cancel₀ _ (hden j)
  rw [h1, hV₀, Matrix.mul_one, h2, Matrix.diagonal_mul_diagonal, hd]

/-- Basis-independence of `tauMatrix`: for *any* orthogonal eigendecomposition
$\Sigma_X = U \mathrm{diag}(\lambda) U^\top$ with $\lambda_i \ge 0$, `tauMatrix W SigmaX Rstar`
coincides with `tauVec lam (Uᵀ *ᵥ W.ofLp) Rstar`, even when $\Sigma_X$ has repeated eigenvalues. -/
theorem tauMatrix_eq_tauVec_of_orthogonal_diagonal {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) (Rstar : ℝ) :
    tauMatrix W (U * Matrix.diagonal lam * Uᵀ) Rstar = tauVec lam (Uᵀ *ᵥ W.ofLp) Rstar := by
  set SigmaX := U * Matrix.diagonal lam * Uᵀ
  have hSigma : SigmaX.IsHermitian := by
    simp [SigmaX, Matrix.IsHermitian, Matrix.mul_assoc]
  have hPSD : SigmaX.PosSemidef := by
    simpa [SigmaX, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hlam).mul_mul_conjTranspose_same U
  obtain ⟨σ, hσ⟩ := exists_perm_symmSpectrum_orthogonal_diagonal hU lam
  set μ₀ : Fin n → ℝ := hSigma.eigenvalues
  have heig_perm : μ₀ = lam ∘ σ := by
    ext i
    have := hσ i
    rwa [symmSpectrum_of_isHermitian hSigma] at this
  set U₀ : Matrix (Fin n) (Fin n) ℝ := (hSigma.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := hSigma.eigenvectorUnitary.2
  have hSigma_U₀ : SigmaX = U₀ * Matrix.diagonal μ₀ * U₀ᵀ := by
    simpa [U₀, μ₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hSigma.spectral_theorem
  set T := rcParamOfRate lam Rstar
  have hT_nn : 0 ≤ T := rcParamOfRate_nonneg lam Rstar
  have hT_eq : rcParamOfRate μ₀ Rstar = T := by
    rw [heig_perm, rcParamOfRate_comp_equiv]
  set d₁ : Fin n → ℝ := fun j ↦ μ₀ j / (1 + μ₀ j * T)
  set d₂ : Fin n → ℝ := fun j ↦ lam j / (1 + lam j * T)
  set M₁ : Matrix (Fin n) (Fin n) ℝ := U₀ * Matrix.diagonal d₁ * U₀ᵀ
  set M₂ : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d₂ * Uᵀ
  set Q₁ : Matrix (Fin n) (Fin n) ℝ :=
    U₀ * Matrix.diagonal (fun j ↦ (1 + μ₀ j * T)⁻¹) * U₀ᵀ
  have hU₀_mul : U₀ᵀ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU₀
  have hU₀_mul' : U₀ * U₀ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU₀
  have hU_mul : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_mul' : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU
  have hden₁ : ∀ j : Fin n, 1 + μ₀ j * T ≠ 0 := fun j ↦
    (by nlinarith [hPSD.eigenvalues_nonneg j] : 0 < 1 + μ₀ j * T).ne'
  have hden₂ : ∀ j : Fin n, 1 + lam j * T ≠ 0 := fun j ↦
    (by nlinarith [hlam j] : 0 < 1 + lam j * T).ne'
  have hRes₁ : 1 + T • SigmaX =
      U₀ * Matrix.diagonal (fun j ↦ 1 + μ₀ j * T) * U₀ᵀ := by
    calc
      1 + T • SigmaX = 1 + T • (U₀ * Matrix.diagonal μ₀ * U₀ᵀ) := by rw [hSigma_U₀]
      _ = U₀ * Matrix.diagonal (fun j ↦ 1 + μ₀ j * T) * U₀ᵀ :=
        one_add_smul_orthogonal_diagonal hU₀_mul' μ₀ T
  have hRes₂ : 1 + T • SigmaX =
      U * Matrix.diagonal (fun j ↦ 1 + lam j * T) * Uᵀ :=
    one_add_smul_orthogonal_diagonal hU_mul' lam T
  have hQ₁ : (1 + T • SigmaX) * Q₁ = 1 := by
    rw [hRes₁]
    set r₀ := fun j ↦ 1 + μ₀ j * T
    have ha1 : (U₀ * Matrix.diagonal r₀ * U₀ᵀ) * Q₁ =
        U₀ * Matrix.diagonal r₀ * (U₀ᵀ * U₀) *
          Matrix.diagonal (fun j ↦ (r₀ j)⁻¹) * U₀ᵀ := by
      simp only [Q₁, r₀, Matrix.mul_assoc]
    have ha2 : U₀ * Matrix.diagonal r₀ * Matrix.diagonal (fun j ↦ (r₀ j)⁻¹) * U₀ᵀ =
        U₀ * (Matrix.diagonal r₀ * Matrix.diagonal (fun j ↦ (r₀ j)⁻¹)) * U₀ᵀ := by
      simp only [Matrix.mul_assoc]
    have hinv : (fun j ↦ r₀ j * (r₀ j)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ mul_inv_cancel₀ (hden₁ j)
    rw [ha1, hU₀_mul, Matrix.mul_one, ha2, Matrix.diagonal_mul_diagonal, hinv,
      Matrix.diagonal_one, Matrix.mul_one, hU₀_mul']
  have hM₁ : M₁ * (1 + T • SigmaX) = SigmaX := by
    rw [hRes₁]
    exact (resolvent_mul_orthogonal_diagonal hU₀_mul μ₀ T hden₁).trans hSigma_U₀.symm
  have hM₂ : M₂ * (1 + T • SigmaX) = SigmaX := by
    rw [hRes₂]
    exact resolvent_mul_orthogonal_diagonal hU_mul lam T hden₂
  have hM_eq : M₁ = M₂ := by
    calc
      M₁ = M₁ * ((1 + T • SigmaX) * Q₁) := by rw [hQ₁, Matrix.mul_one]
      _ = (M₁ * (1 + T • SigmaX)) * Q₁ := (Matrix.mul_assoc _ _ _).symm
      _ = (M₂ * (1 + T • SigmaX)) * Q₁ := by rw [hM₁, hM₂]
      _ = M₂ * ((1 + T • SigmaX) * Q₁) := Matrix.mul_assoc _ _ _
      _ = M₂ := by rw [hQ₁, Matrix.mul_one]
  have hquad_orth : ∀ (V₀ : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      V₀ᵀ * V₀ = 1 →
      dotProduct ((V₀ * Matrix.diagonal d * V₀ᵀ) *ᵥ W.ofLp)
        ((V₀ * Matrix.diagonal d * V₀ᵀ) *ᵥ W.ofLp) =
        ∑ j : Fin n, (V₀ᵀ *ᵥ W.ofLp) j ^ 2 * d j ^ 2 := by
    intro V₀ d hV₀
    set u := Matrix.diagonal d *ᵥ (V₀ᵀ *ᵥ W.ofLp)
    have hmv : (V₀ * Matrix.diagonal d * V₀ᵀ) *ᵥ W.ofLp = V₀ *ᵥ u := by
      simp only [u, ← Matrix.mulVec_mulVec]
    rw [hmv, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hV₀, Matrix.vecMul_one]
    simp only [u, dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnum_eq : ∑ j : Fin n, (U₀ᵀ *ᵥ W.ofLp) j ^ 2 * μ₀ j ^ 2 / (1 + μ₀ j * T) ^ 2 =
      ∑ j : Fin n, (Uᵀ *ᵥ W.ofLp) j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2 := by
    have hq : dotProduct (M₁ *ᵥ W.ofLp) (M₁ *ᵥ W.ofLp) =
        dotProduct (M₂ *ᵥ W.ofLp) (M₂ *ᵥ W.ofLp) := by rw [hM_eq]
    rw [hquad_orth U₀ d₁ hU₀_mul, hquad_orth U d₂ hU_mul] at hq
    simpa only [d₁, d₂, div_pow, mul_div_assoc] using hq
  have hden_eq : ∑ j : Fin n, μ₀ j / (1 + μ₀ j * T) =
      ∑ j : Fin n, lam j / (1 + lam j * T) := by
    rw [heig_perm]
    exact Equiv.sum_comp σ fun j ↦ lam j / (1 + lam j * T)
  have hd : tauMatrix W SigmaX Rstar = tauVec μ₀ (U₀ᵀ *ᵥ W.ofLp) Rstar :=
    dite_eq_left_of_eq_true (eq_true hSigma)
  rw [hd, tauVec_def, tauVec_def, hT_eq, hnum_eq, hden_eq]

/-- Clamped basis-independent scaling factor
$\tau_{\mathrm{clamped}}(W, \Sigma_X) = \min\{\tau(W, \Sigma_X), n^\alpha\}$, matching
$\tau(W, \Sigma_X)$ whenever $\|U^\top W\|_\infty \le n^\alpha$ while remaining globally continuous
in $(W, \Sigma_X)$. -/
noncomputable def tauClamped {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) : ℝ :=
  min (tauMatrix W SigmaX Rstar) ((n : ℝ) ^ α)

theorem tauClamped_def {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) :
    tauClamped α W SigmaX Rstar = min (tauMatrix W SigmaX Rstar) ((n : ℝ) ^ α) := by
  rfl

theorem tauClamped_nonneg {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) :
    0 ≤ tauClamped α W SigmaX Rstar :=
  le_min (tauMatrix_nonneg W SigmaX Rstar)
    (Real.rpow_nonneg (Nat.cast_nonneg n) α)

theorem tauClamped_le {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) :
    tauClamped α W SigmaX Rstar ≤ (n : ℝ) ^ α :=
  min_le_right _ _

theorem tauVec_smul_spectrum {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (V : Fin n → ℝ) {a Rstar : ℝ} (ha : 0 < a) (hR : 0 < Rstar) :
    tauVec (a • lam) V Rstar = tauVec lam V Rstar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tauVec_def]
  have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · have hall0 : ∀ i : Fin n, lam i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp h0.symm i (Finset.mem_univ i)
    simp [tauVec_def, hall0]
  · rw [tauVec_def, tauVec_def, rcParamOfRate_smul hn hlam hpos ha hR]
    set T := rcParamOfRate lam Rstar
    have hnum : (T / a) * ∑ j : Fin n, V j ^ 2 * (a • lam) j ^ 2 /
          (1 + (a • lam) j * (T / a)) ^ 2 =
        a * (T * ∑ j : Fin n, V j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hden : 1 + a * lam j * (T / a) = 1 + lam j * T := by field_simp [ha.ne']
      rw [hden]; field_simp [ha.ne']
    have hden : ∑ j : Fin n, (a • lam) j / (1 + (a • lam) j * (T / a)) =
        a * ∑ j : Fin n, lam j / (1 + lam j * T) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdenj : 1 + a * lam j * (T / a) = 1 + lam j * T := by field_simp [ha.ne']
      rw [hdenj]; ring
    rw [hnum, hden, Real.sqrt_mul ha.le, Real.sqrt_mul ha.le,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr ha).ne']

theorem tauMatrix_smul_pos {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    {a Rstar : ℝ} (ha : 0 < a) (hR : 0 < Rstar) :
    tauMatrix W (a • SigmaX) Rstar = tauMatrix W SigmaX Rstar := by
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  have haSigma : a • SigmaX = U * Matrix.diagonal (a • lam) * Uᵀ := by
    rw [hSigma_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [haSigma, tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU (lam := a • lam)
    (fun i ↦ mul_nonneg ha.le (hlam i)) Rstar]
  conv_rhs => rw [hSigma_eq]
  rw [tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU (lam := lam) hlam Rstar]
  exact tauVec_smul_spectrum hlam _ ha hR

theorem tauClamped_smul_pos {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    {a Rstar : ℝ} (ha : 0 < a) (hR : 0 < Rstar) :
    tauClamped α W (a • SigmaX) Rstar = tauClamped α W SigmaX Rstar := by
  rw [tauClamped_def, tauClamped_def, tauMatrix_smul_pos W hSigma ha hR]

theorem abs_tauClamped_sub_le {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX Sigmat : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) :
    |tauClamped α W SigmaX Rstar - tauClamped α W Sigmat Rstar| ≤
      |tauMatrix W SigmaX Rstar - tauMatrix W Sigmat Rstar| := by
  rw [tauClamped_def, tauClamped_def, abs_sub_le_iff]
  have h1 := le_abs_self (tauMatrix W SigmaX Rstar - tauMatrix W Sigmat Rstar)
  have h2 := neg_le_abs (tauMatrix W SigmaX Rstar - tauMatrix W Sigmat Rstar)
  rcases le_total (tauMatrix W SigmaX Rstar) ((n : ℝ) ^ α) with ha | ha <;>
    rcases le_total (tauMatrix W Sigmat Rstar) ((n : ℝ) ^ α) with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left ha, min_eq_right hb]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right ha, min_eq_left hb]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right ha, min_eq_right hb]; simp [abs_nonneg]

/-! ### Exact Coincidence on Semi-Flat Spectra (`ProofSketch.tex`, lines 58–65) -/

/-- A spectrum $\lambda \in \mathbb{R}_+^n$ is $m$-semi-flat (`ProofSketch.tex`, Eq. (58)) if
$1 \le m \le n$, exactly $m$ coordinates equal $n / m$, and the remaining coordinates equal $0$. -/
def IsSemiFlatSpectrum {n : ℕ} (m : ℕ) (lam : Fin n → ℝ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧
    (Finset.univ.filter fun i : Fin n ↦ lam i = (n : ℝ) / (m : ℝ)).card = m ∧
    ∀ i : Fin n, lam i = (n : ℝ) / (m : ℝ) ∨ lam i = 0

theorem isSemiFlatSpectrum_iff {n : ℕ} (m : ℕ) (lam : Fin n → ℝ) :
    IsSemiFlatSpectrum m lam ↔
      1 ≤ m ∧ m ≤ n ∧
        (Finset.univ.filter fun i : Fin n ↦ lam i = (n : ℝ) / (m : ℝ)).card = m ∧
        ∀ i : Fin n, lam i = (n : ℝ) / (m : ℝ) ∨ lam i = 0 :=
  Iff.rfl

private lemma isSemiFlatSpectrum_sum_comp {n m : ℕ} {lam : Fin n → ℝ}
    (hsf : IsSemiFlatSpectrum m lam) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : Fin n, f (lam i) = (m : ℝ) * f ((n : ℝ) / (m : ℝ)) := by
  rcases hsf with ⟨_, _, hcard, hvals⟩
  set c := (n : ℝ) / (m : ℝ)
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ lam i = c)
      (fun i : Fin n ↦ f (lam i))).symm
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam i = c), f (lam i) = (m : ℝ) * f c := by
    have hc_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam i = c), f (lam i) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ lam i = c), f c :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hc_eq, Finset.sum_const, hcard, nsmul_eq_mul]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬lam i = c), f (lam i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : lam i ≠ c := (Finset.mem_filter.mp hi).2
    rcases hvals i with h_eq | h_zero
    · exact absurd h_eq hne
    · rw [h_zero, hf0]
  rw [hsplit, h1, h2, add_zero]

private lemma isSemiFlatSpectrum_basic {n m : ℕ} {lam : Fin n → ℝ}
    (hsf : IsSemiFlatSpectrum m lam) :
    0 < n ∧ 0 < (m : ℝ) ∧ 0 < (n : ℝ) ∧ 0 < (n : ℝ) / (m : ℝ) ∧
      (∀ i : Fin n, 0 ≤ lam i) ∧ ∑ i : Fin n, lam i = (n : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_le_iff.mp hsf.1) hsf.2.1
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hsf.1)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos hn_pos hm_pos
  have hlam : ∀ i : Fin n, 0 ≤ lam i := by
    intro i; rcases hsf.2.2.2 i with hi | hi <;> simp [hi, hc_pos.le]
  have hsum : ∑ i : Fin n, lam i = (n : ℝ) := by
    rw [isSemiFlatSpectrum_sum_comp hsf (fun x ↦ x) rfl]
    exact mul_div_cancel₀ _ hm_pos.ne'
  exact ⟨hn, hm_pos, hn_pos, hc_pos, hlam, hsum⟩

/-- On any semi-flat spectrum $\lambda = (n/m, \dots, n/m, 0, \dots, 0)$, the universal
random-coding distortion equals the oracle waterfilling distortion:
$\mathbf{D}_{\mathrm{rc}}(\lambda, R) = \mathbf{D}_{\mathrm{wf}}(\lambda, R)$
(`ProofSketch.tex`, line 64). -/
theorem rcDistortion_eq_wfDistortionVec_of_isSemiFlat {n m : ℕ}
    {lam : Fin n → ℝ} (hsf : IsSemiFlatSpectrum m lam) {R : ℝ} (hR : 0 < R) :
    rcDistortion lam R = wfDistortionVec lam R := by
  obtain ⟨hn, hm_pos, hn_pos, hc_pos, hlam, hsum_lam⟩ := isSemiFlatSpectrum_basic hsf
  set c := (n : ℝ) / (m : ℝ)
  have hpos_sum : 0 < ∑ i : Fin n, lam i := by rw [hsum_lam]; exact hn_pos
  set q : ℝ := (2 : ℝ) ^ (2 * (n : ℝ) * R / (m : ℝ))
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  set T₀ : ℝ := (q - 1) / c
  have hT₀_pos : 0 < T₀ := div_pos (by linarith) hc_pos
  have hT_eq : rcParamOfRate lam R = T₀ := by
    refine rcParamOfRate_eq_of_rcRateParam_eq hn hlam hpos_sum hR hT₀_pos ?_
    rw [rcRateParam_apply, isSemiFlatSpectrum_sum_comp hsf
      (fun x ↦ Real.logb 2 (1 + x * T₀)) (by simp)]
    have h1 : 1 + c * T₀ = q := by simp only [T₀]; field_simp [hc_pos.ne']; ring
    rw [h1, Real.logb_rpow (by norm_num) (by norm_num)]
    field_simp [hm_pos.ne', hn_pos.ne']
  set t₀ : ℝ := c / q
  have ht₀_pos : 0 < t₀ := div_pos hc_pos (by linarith)
  have ht_eq : wfLevelOfRate lam R = t₀ := by
    refine wfLevelOfRate_eq_of_wfRateParam_eq hn hlam hpos_sum hR ht₀_pos ?_
    rw [wfRateParam_apply, isSemiFlatSpectrum_sum_comp hsf
      (fun x ↦ max 0 (Real.logb 2 (x / t₀))) (by simp)]
    have h1 : c / t₀ = q := by simp only [t₀]; field_simp [hc_pos.ne', (by linarith : q ≠ 0)]
    rw [h1, Real.logb_rpow (by norm_num) (by norm_num), max_eq_right (by positivity)]
    field_simp [hm_pos.ne', hn_pos.ne']
  rw [rcDistortion_def, hT_eq, rcDistortionParam_apply,
    isSemiFlatSpectrum_sum_comp hsf (fun x ↦ x / (1 + x * T₀)) (by simp),
    wfDistortionVec_def, ht_eq, wfDistortionParam_apply,
    isSemiFlatSpectrum_sum_comp hsf (fun x ↦ min x t₀) (min_eq_left ht₀_pos.le)]
  have h1 : 1 + c * T₀ = q := by simp only [T₀]; field_simp [hc_pos.ne']; ring
  have hmin : min c t₀ = t₀ := min_eq_right (div_le_self hc_pos.le hq_gt1.le)
  rw [h1, hmin]

/-- On any semi-flat spectrum $\lambda = (n/m, \dots, n/m, 0, \dots, 0)$ and distortion
$D \in (0, 1)$, the universal random-coding rate equals the oracle waterfilling rate:
$\mathbf{R}_{\mathrm{rc}}(\lambda, D) = \mathbf{R}_{\mathrm{wf}}(\lambda, D)$
(`intro.tex`, lines 302–305). -/
theorem rcRate_eq_wfRate_of_isSemiFlat {n m : ℕ}
    {lam : Fin n → ℝ} (hsf : IsSemiFlatSpectrum m lam) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < 1) :
    rcRate lam D = wfRate lam D := by
  obtain ⟨hn, hm_pos, hn_pos, hc_pos, hlam, hsum_lam⟩ := isSemiFlatSpectrum_basic hsf
  set c := (n : ℝ) / (m : ℝ)
  have hmean : (1 / (n : ℝ)) * ∑ i : Fin n, lam i = 1 := by
    rw [hsum_lam]; field_simp [hn_pos.ne']
  have hD₁' : D < (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by linarith
  set T₀ : ℝ := (1 / D - 1) / c
  have h1D_gt : 1 < 1 / D := (one_lt_div hD₀).mpr hD₁
  have hT₀_pos : 0 < T₀ := div_pos (by linarith) hc_pos
  have hT_eq : rcParamOfDistortion lam D = T₀ := by
    refine rcParamOfDistortion_eq_of_rcDistortionParam_eq hn hlam hD₀ hD₁' hT₀_pos ?_
    rw [rcDistortionParam_apply, isSemiFlatSpectrum_sum_comp hsf
      (fun x ↦ x / (1 + x * T₀)) (by simp)]
    have h1 : 1 + c * T₀ = 1 / D := by simp only [T₀]; field_simp [hc_pos.ne']; ring
    rw [h1]
    change 1 / (n : ℝ) * ((m : ℝ) * (((n : ℝ) / (m : ℝ)) / (1 / D))) = D
    field_simp [hm_pos.ne', hn_pos.ne', hD₀.ne']
  set t₀ : ℝ := c * D
  have ht₀_pos : 0 < t₀ := mul_pos hc_pos hD₀
  have ht_eq : wfLevelOfDistortion lam D = t₀ := by
    refine wfLevelOfDistortion_eq_of_wfDistortionParam_eq hn hlam hD₀ hD₁' ht₀_pos ?_
    rw [wfDistortionParam_apply, isSemiFlatSpectrum_sum_comp hsf
      (fun x ↦ min x t₀) (min_eq_left ht₀_pos.le)]
    have hmin : min c t₀ = t₀ :=
      min_eq_right (by simpa [t₀] using mul_le_of_le_one_right hc_pos.le hD₁.le)
    rw [hmin]
    change 1 / (n : ℝ) * ((m : ℝ) * (((n : ℝ) / (m : ℝ)) * D)) = D
    field_simp [hm_pos.ne', hn_pos.ne']
  have hlog2_pos : 0 < Real.logb 2 (1 / D) :=
    div_pos (Real.log_pos h1D_gt) (Real.log_pos (by norm_num))
  rw [rcRate_def, hT_eq, rcRateParam_apply,
    isSemiFlatSpectrum_sum_comp hsf (fun x ↦ Real.logb 2 (1 + x * T₀)) (by simp),
    wfRate_def, ht_eq, wfRateParam_apply,
    isSemiFlatSpectrum_sum_comp hsf (fun x ↦ max 0 (Real.logb 2 (x / t₀))) (by simp)]
  have h1 : 1 + c * T₀ = 1 / D := by simp only [T₀]; field_simp [hc_pos.ne']; ring
  have h2 : c / t₀ = 1 / D := by simp only [t₀]; field_simp [hc_pos.ne', hD₀.ne']
  rw [h1, h2, max_eq_right hlog2_pos.le]

end Papers.arxiv_2602_05790
