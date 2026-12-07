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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2604_23436.AcceleratedSketching
public import Papers.arxiv_2604_23436.MatrixAndStepBounds

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Recursion, Contraction of $K_t$, and Block Perturbation Bounds

This module formalizes the spectral analysis of the accelerated sketching transition operator
$M_t$ and marginal operator $K_t$ from `arXiv:2604.23436v2`, proved under standard Lean axioms:

1. **Eigendirection $2 \times 2$ matrix and polynomial** (`eigendirectionMat`, `spectralPoly`):
   $G_t(z)$, $p_{t,\tau}(z) = e_1^\top G_t(z)^\tau \mathbf{1}$, and exact trace/determinant
   formulas at general $(\alpha, \beta, \gamma)$ and at $(\alpha(\mu,\nu), \beta(\mu,\nu),
   \gamma(\mu,\nu))$.
2. **Lemma 3.6 (`prop:spectral_recursion`)**: Cayley–Hamilton identity and second-order recursion
   for `spectralPoly`, spectral radius bound $\sup_{z \in [\mu, 1]} \rho(G_t(z)) \le
   1 - \sqrt{\mu / \nu} \le 1 - \gamma_S$, and $\sup_{z \in [\mu, 1]} |p_{t,\tau}(z)| \le
   2 \tau (1 - \sqrt{\mu / \nu})^{\tau - 2}$.
3. **Lemma A.1 (`lem:1`)**: block-diagonal power identity for `(expectedBlockStep α β γ
   (Matrix.diagonal z)) ^ τ` and `expectedMarginalOp_diagonal`.
4. **Lemma 3.7 (`lem:prop_sketch_solver`), symmetry of $K_t$, and positive definiteness of
   $I - K_t$**: orthogonal diagonalization of $K_t$, `isSymm_expectedMarginalOp`,
   `norm_expectedMarginalOp_le`, and Loewner / minimum-eigenvalue / positive-definiteness bounds
   for $I - K$ when $\|K\| \le c < 1$.
5. **Uniform norm bounds and perturbation estimates**: `sketchOpBound` ($C_K$),
   `norm_sketchBlockStep_le`, `norm_sketchMarginalOp_le`, `norm_expectedBlockStep_le`,
   `norm_expectedBlockStep_sub_le`, `norm_pow_sub_pow_le`, and `norm_expectedMarginalOp_sub_le`.

## Source correspondence

- Section 3.2 (`main.tex:356–393`) and Appendix A.2–A.4 (`appendix.tex:165–462`):
  `eigendirectionMat`, `spectralPoly`, `spectralPoly_recurrence`, `spectralRadius2x2`,
  `sSup_spectralRadius2x2_eigendirectionMat_le`, `abs_spectralPoly_le`, `sSup_abs_spectralPoly_le`,
  `expectedBlockStep_diagonal_pow`, `expectedMarginalOp_diagonal`,
  `transpose_eigenvectorUnitary_mul_expectedMarginalOp_mul`, `isSymm_expectedMarginalOp`,
  `norm_expectedMarginalOp_le`.
- Appendix A.5 (`appendix.tex:494–505`) and Appendix B.1 (`appendix.tex:653–682`):
  `sketchOpBound`, `norm_sketchBlockStep_le`, `norm_sketchMarginalOp_le`,
  `norm_expectedBlockStep_le`, `norm_expectedBlockStep_sub_le`, `norm_pow_sub_pow_le`,
  `norm_expectedBlockStep_pow_sub_le`, `norm_expectedMarginalOp_sub_le`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2604_23436

/-! ### 1. Eigendirection $2 \times 2$ Matrix $G_t(z)$ and Polynomial $p_{t,\tau}(z)$ -/

section EigendirectionMatrix

/-- The **$2 \times 2$ eigendirection transition matrix** $G_t(z)$ (`\eqref{def:G_tz}`,
`main.tex:357–363`) associated with parameters `(α, β, γ)` and eigenvalue `z` of $Z_t$. -/
def eigendirectionMat (α β γ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(1 - α) * (1 - z), α * (1 - z)],
    ![(1 - α) * (1 - β - γ * z), (α + β - α * β) - α * γ * z]]

/-- Definitional expansion of `eigendirectionMat`. -/
theorem eigendirectionMat_def (α β γ z : ℝ) :
    eigendirectionMat α β γ z =
      ![![(1 - α) * (1 - z), α * (1 - z)],
        ![(1 - α) * (1 - β - γ * z), (α + β - α * β) - α * γ * z]] :=
  rfl

/-- The **spectral contraction polynomial** $p_{t,\tau}(z) = e_1^\top G_t(z)^\tau \mathbf{1}$
(`main.tex:369`). -/
def spectralPoly (α β γ : ℝ) (τ : ℕ) (z : ℝ) : ℝ :=
  ((eigendirectionMat α β γ z) ^ τ) 0 0 + ((eigendirectionMat α β γ z) ^ τ) 0 1

/-- Definitional expansion of `spectralPoly`. -/
theorem spectralPoly_def (α β γ : ℝ) (τ : ℕ) (z : ℝ) :
    spectralPoly α β γ τ z =
      ((eigendirectionMat α β γ z) ^ τ) 0 0 + ((eigendirectionMat α β γ z) ^ τ) 0 1 :=
  rfl

/-- Initialization `spectralPoly α β γ 0 z = 1` (`main.tex:373`). -/
@[simp, grind =]
theorem spectralPoly_zero (α β γ z : ℝ) : spectralPoly α β γ 0 z = 1 := by
  simp [spectralPoly_def]

/-- Initialization `spectralPoly α β γ 1 z = 1 - z` (`main.tex:373`). -/
@[simp, grind =]
theorem spectralPoly_one (α β γ z : ℝ) : spectralPoly α β γ 1 z = 1 - z := by
  rw [spectralPoly_def, pow_one, eigendirectionMat_def]
  simp only [cons_val_zero, cons_val_one]
  ring

/-- Exact trace formula for `eigendirectionMat` (`appendix.tex:181`). -/
theorem trace_eigendirectionMat (α β γ z : ℝ) :
    (eigendirectionMat α β γ z).trace = 1 + β - α * β - z * (1 - α + α * γ) := by
  simp [eigendirectionMat_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

/-- Exact determinant formula for `eigendirectionMat` (`appendix.tex:181`). -/
theorem det_eigendirectionMat (α β γ z : ℝ) :
    (eigendirectionMat α β γ z).det = (1 - α) * β * (1 - z) := by
  rw [Matrix.det_fin_two]
  simp only [eigendirectionMat_def, cons_val_zero, cons_val_one]
  ring

/-- Simplified trace formula at `(paramAlpha μ ν, paramBeta μ ν, paramGamma μ ν)`
(`\eqref{def:Trace_Det}`, `appendix.tex:183`). -/
theorem trace_eigendirectionMat_params {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (z : ℝ) :
    (eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z).trace =
      (2 * ν - (ν + 1) * z) / (Real.sqrt ν * (Real.sqrt μ + Real.sqrt ν)) := by
  rw [trace_eigendirectionMat]
  have h1 : 1 + paramBeta μ ν - paramAlpha μ ν * paramBeta μ ν =
      1 + (1 - paramAlpha μ ν) * paramBeta μ ν := by ring
  rw [h1, one_sub_paramAlpha_mul_paramBeta hμ hν, one_sub_paramAlpha_eq_sqrt_div hμ hν,
    paramAlpha_mul_paramGamma hμ hν]
  set sμ : ℝ := Real.sqrt μ
  set sν : ℝ := Real.sqrt ν
  have hsμ : 0 < sμ := Real.sqrt_pos.mpr hμ
  have hsν : 0 < sν := Real.sqrt_pos.mpr hν
  have hsqν : sν ^ 2 = ν := Real.sq_sqrt hν.le
  have hne1 : sν + sμ ≠ 0 := (add_pos hsν hsμ).ne'
  have hne2 : sμ + sν ≠ 0 := (add_pos hsμ hsν).ne'
  rw [← hsqν]
  field_simp [hsν.ne', hne1, hne2]
  ring

/-- Simplified determinant formula at `(paramAlpha μ ν, paramBeta μ ν, paramGamma μ ν)`
(`\eqref{def:Trace_Det}`, `appendix.tex:183`). -/
theorem det_eigendirectionMat_params {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (z : ℝ) :
    (eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z).det =
      ((Real.sqrt ν - Real.sqrt μ) / (Real.sqrt ν + Real.sqrt μ)) * (1 - z) := by
  rw [det_eigendirectionMat, one_sub_paramAlpha_mul_paramBeta hμ hν]

end EigendirectionMatrix

/-! ### 2. Lemma 3.6: Cayley–Hamilton Recursion, Spectral Radius, and $|p_{t,\tau}(z)|$ Bound -/

section SpectralRecursionLemma

/-- Explicit Cayley–Hamilton identity for every real $2 \times 2$ matrix. -/
theorem cayley_hamilton_fin_two (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G ^ 2 - G.trace • G + G.det • 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Cayley–Hamilton identity for `eigendirectionMat α β γ z` (`appendix.tex:170`). -/
theorem eigendirectionMat_cayley_hamilton (α β γ z : ℝ) :
    (eigendirectionMat α β γ z) ^ 2 -
        (eigendirectionMat α β γ z).trace • eigendirectionMat α β γ z +
        (eigendirectionMat α β γ z).det • 1 = 0 :=
  cayley_hamilton_fin_two _

/-- **Lemma 3.6, Part 1 (`\eqref{eq:CH_recursion}`, `main.tex:371`)**:
second-order recurrence for `spectralPoly`. -/
theorem spectralPoly_recurrence (α β γ : ℝ) (τ : ℕ) (z : ℝ) :
    spectralPoly α β γ (τ + 2) z =
      (eigendirectionMat α β γ z).trace * spectralPoly α β γ (τ + 1) z -
        (eigendirectionMat α β γ z).det * spectralPoly α β γ τ z := by
  set G := eigendirectionMat α β γ z
  have hG2 : G ^ 2 = G.trace • G - G.det • 1 := by
    have hch := eigendirectionMat_cayley_hamilton α β γ z
    calc G ^ 2 = (G ^ 2 - G.trace • G + G.det • 1) + (G.trace • G - G.det • 1) := by abel
      _ = G.trace • G - G.det • 1 := by rw [hch, zero_add]
  have hpow : G ^ (τ + 2) = G.trace • G ^ (τ + 1) - G.det • G ^ τ := by
    rw [pow_add, hG2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← pow_succ, Matrix.mul_one]
  simp only [spectralPoly_def]
  change (G ^ (τ + 2)) 0 0 + (G ^ (τ + 2)) 0 1 =
    G.trace * ((G ^ (τ + 1)) 0 0 + (G ^ (τ + 1)) 0 1) - G.det * ((G ^ τ) 0 0 + (G ^ τ) 0 1)
  rw [hpow]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The **spectral radius** $\rho(M)$ of a real $2 \times 2$ matrix `M`, defined as the supremum
of complex norms `‖λ‖` over all roots `λ : ℂ` of $\lambda^2 - \mathrm{trace}(M)\,\lambda +
\det(M) = 0$. -/
noncomputable def spectralRadius2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ lam : ℂ, lam ^ 2 - (M.trace : ℂ) * lam + (M.det : ℂ) = 0 ∧ r = ‖lam‖}

/-- Definitional expansion of `spectralRadius2x2`. -/
theorem spectralRadius2x2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    spectralRadius2x2 M =
      sSup {r : ℝ | ∃ lam : ℂ, lam ^ 2 - (M.trace : ℂ) * lam + (M.det : ℂ) = 0 ∧ r = ‖lam‖} :=
  rfl

/-- Every real $2 \times 2$ matrix admits complex characteristic roots `λ₁, λ₂ : ℂ` satisfying
Vieta's formulas `λ₁ + λ₂ = trace M` and `λ₁ * λ₂ = det M`. -/
theorem exists_charRoots2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ lam₁ lam₂ : ℂ, lam₁ + lam₂ = (M.trace : ℂ) ∧ lam₁ * lam₂ = (M.det : ℂ) := by
  set b : ℝ := M.trace
  set c : ℝ := M.det
  set disc : ℝ := b ^ 2 - 4 * c
  by_cases hdisc : 0 ≤ disc
  · refine ⟨((b + Real.sqrt disc) / 2 : ℝ), ((b - Real.sqrt disc) / 2 : ℝ), by norm_cast; ring, ?_⟩
    norm_cast
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc
    nlinarith [hsq]
  · push Not at hdisc
    let s : ℝ := Real.sqrt (-disc)
    refine ⟨((b : ℂ) + (s : ℂ) * Complex.I) / 2, ((b : ℂ) - (s : ℂ) * Complex.I) / 2, by ring, ?_⟩
    have hsqC : (s : ℂ) ^ 2 = -((disc : ℂ)) := by
      exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -disc)
    have hdiscC : (disc : ℂ) = (b : ℂ) ^ 2 - 4 * (c : ℂ) := by dsimp [disc]; push_cast; ring
    linear_combination
      -(s : ℂ) ^ 2 / 4 * Complex.I_sq + (1 / 4 : ℂ) * hsqC - (1 / 4 : ℂ) * hdiscC

/-- Characterization of `spectralRadius2x2`: for any complex characteristic roots `λ₁, λ₂` with
`λ₁ + λ₂ = trace M` and `λ₁ * λ₂ = det M`, `spectralRadius2x2 M = max ‖λ₁‖ ‖λ₂‖`. -/
theorem spectralRadius2x2_eq_max {M : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ}
    (hsum : lam₁ + lam₂ = (M.trace : ℂ)) (hprod : lam₁ * lam₂ = (M.det : ℂ)) :
    spectralRadius2x2 M = max ‖lam₁‖ ‖lam₂‖ := by
  have hset :
      {r : ℝ | ∃ lam : ℂ, lam ^ 2 - (M.trace : ℂ) * lam + (M.det : ℂ) = 0 ∧ r = ‖lam‖} =
        {‖lam₁‖, ‖lam₂‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, hroot, rfl⟩
      have hfac : (lam - lam₁) * (lam - lam₂) = 0 := by
        linear_combination hroot - lam * hsum + hprod
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by rw [sub_eq_zero.mp h1])
      · exact Or.inr (by rw [sub_eq_zero.mp h2])
    · rintro (rfl | rfl)
      · exact ⟨lam₁, by rw [← hsum, ← hprod]; ring, rfl⟩
      · exact ⟨lam₂, by rw [← hsum, ← hprod]; ring, rfl⟩
  rw [spectralRadius2x2_def, hset, csSup_pair]

/-- `spectralRadius2x2 M` is always nonnegative. -/
theorem spectralRadius2x2_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ spectralRadius2x2 M := by
  obtain ⟨lam₁, lam₂, hsum, hprod⟩ := exists_charRoots2x2 M
  rw [spectralRadius2x2_eq_max hsum hprod]
  exact le_max_of_le_left (norm_nonneg lam₁)

/-- Every complex characteristic root `lam` of `M` satisfies `‖lam‖ ≤ spectralRadius2x2 M`. -/
theorem norm_le_spectralRadius2x2 {M : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℂ}
    (hroot : lam ^ 2 - (M.trace : ℂ) * lam + (M.det : ℂ) = 0) :
    ‖lam‖ ≤ spectralRadius2x2 M := by
  obtain ⟨lam₁, lam₂, hsum, hprod⟩ := exists_charRoots2x2 M
  rw [spectralRadius2x2_eq_max hsum hprod]
  have hfac : (lam - lam₁) * (lam - lam₂) = 0 := by
    linear_combination hroot - lam * hsum + hprod
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1]; exact le_max_left _ _
  · rw [sub_eq_zero.mp h2]; exact le_max_right _ _

/-- If every complex characteristic root `lam` of `M` satisfies `‖lam‖ ≤ r`, then
`spectralRadius2x2 M ≤ r`. -/
theorem spectralRadius2x2_le_of_forall_root_norm_le {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (h : ∀ lam : ℂ, lam ^ 2 - (M.trace : ℂ) * lam + (M.det : ℂ) = 0 → ‖lam‖ ≤ r) :
    spectralRadius2x2 M ≤ r := by
  obtain ⟨lam₁, lam₂, hsum, hprod⟩ := exists_charRoots2x2 M
  rw [spectralRadius2x2_eq_max hsum hprod]
  exact max_le (h lam₁ (by rw [← hsum, ← hprod]; ring))
    (h lam₂ (by rw [← hsum, ← hprod]; ring))

/-- Elementary Schur–Cohn bound for a real monic quadratic: if `r ≥ 0`, `|b| ≤ 2r`,
`r^2 ± b r + c ≥ 0`, and `c ≤ r^2`, then every complex root `λ` of `λ^2 - b λ + c = 0`
satisfies `‖λ‖ ≤ r`. -/
private lemma norm_root_quadratic_le {b c r : ℝ} (hr : 0 ≤ r)
    (hb_hi : b ≤ 2 * r) (hb_lo : -2 * r ≤ b)
    (hf_pos : 0 ≤ r ^ 2 - b * r + c) (hf_neg : 0 ≤ r ^ 2 + b * r + c)
    (hc : c ≤ r ^ 2) {lam : ℂ} (hroot : lam ^ 2 - (b : ℂ) * lam + (c : ℂ) = 0) :
    ‖lam‖ ≤ r := by
  have hre : lam.re ^ 2 - lam.im ^ 2 - b * lam.re + c = 0 := by
    have h := congrArg Complex.re hroot
    simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h
    linarith
  have him : lam.im * (2 * lam.re - b) = 0 := by
    have h := congrArg Complex.im hroot
    simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h
    linarith
  have hnorm_sq : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  refine (sq_le_sq₀ (norm_nonneg lam) hr).mp ?_
  rcases mul_eq_zero.mp him with him0 | h2x
  · have hx_le : lam.re ≤ r := by by_contra hgt; push Not at hgt; nlinarith
    have hx_ge : -r ≤ lam.re := by by_contra hlt; push Not at hlt; nlinarith
    nlinarith [hnorm_sq, him0]
  · nlinarith [hnorm_sq, hre, h2x, hc]

/-- An affine function `z ↦ u + v * z` that is nonnegative at endpoints `a, b` is nonnegative
throughout `[a, b]`. -/
private lemma affine_nonneg_on_Icc {u v a b z : ℝ} (hz : z ∈ Set.Icc a b)
    (ha : 0 ≤ u + v * a) (hb : 0 ≤ u + v * b) : 0 ≤ u + v * z := by
  rcases eq_or_lt_of_le (hz.1.trans hz.2) with rfl | hab
  · rwa [le_antisymm hz.2 hz.1]
  · have hcomb : (b - a) * (u + v * z) = (b - z) * (u + v * a) + (z - a) * (u + v * b) := by ring
    exact nonneg_of_mul_nonneg_right
      (hcomb ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) ha)
        (mul_nonneg (sub_nonneg.mpr hz.1) hb))
      (sub_pos.mpr hab)

/-- Every complex characteristic root `λ` of `eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν)
(paramGamma μ ν) z` satisfies `‖λ‖ ≤ 1 - √(μ / ν)` for `0 < μ ≤ 1 ≤ ν` and `z ∈ [μ, 1]`. -/
theorem norm_charRoot_eigendirectionMat_le {μ ν z : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hν1 : 1 ≤ ν)
    (hz : z ∈ Set.Icc μ 1) {lam : ℂ}
    (hroot : lam ^ 2 -
        ((eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z).trace : ℂ) * lam +
        ((eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z).det : ℂ) = 0) :
    ‖lam‖ ≤ 1 - Real.sqrt (μ / ν) := by
  have hν : 0 < ν := zero_lt_one.trans_le hν1
  set a : ℝ := Real.sqrt μ
  set b₀ : ℝ := Real.sqrt ν
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hμ
  have hb_ge1 : 1 ≤ b₀ := by simpa [b₀] using Real.sqrt_le_sqrt hν1
  have hb_pos : 0 < b₀ := zero_lt_one.trans_le hb_ge1
  have ha_le1 : a ≤ 1 := by simpa [a] using Real.sqrt_le_sqrt hμ1
  have ha_sq : a ^ 2 = μ := Real.sq_sqrt hμ.le
  have hb_sq : b₀ ^ 2 = ν := Real.sq_sqrt hν.le
  have hba : 0 ≤ b₀ - a := by linarith
  have hab_pos : 0 < a + b₀ := add_pos ha_pos hb_pos
  have hba_pos : 0 < b₀ + a := add_pos hb_pos ha_pos
  set r : ℝ := 1 - Real.sqrt (μ / ν)
  have hr_eq : r = (b₀ - a) / b₀ := by
    dsimp [r, a, b₀]; rw [Real.sqrt_div hμ.le]; field_simp [hb_pos.ne']
  have hr_nonneg : 0 ≤ r := hr_eq ▸ div_nonneg hba hb_pos.le
  set tr : ℝ := (eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z).trace
  set dt : ℝ := (eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z).det
  have htr_eq : tr = (2 * b₀ ^ 2 - (b₀ ^ 2 + 1) * z) / (b₀ * (a + b₀)) := by
    dsimp [tr]; rw [trace_eigendirectionMat_params hμ hν z, hb_sq]
  have hdt_eq : dt = ((b₀ - a) / (b₀ + a)) * (1 - z) := det_eigendirectionMat_params hμ hν z
  have htr_nonneg : 0 ≤ tr := by
    rw [htr_eq]
    refine div_nonneg ?_ (mul_pos hb_pos hab_pos).le
    have := affine_nonneg_on_Icc (u := 2 * b₀ ^ 2) (v := -(b₀ ^ 2 + 1)) hz
      (by nlinarith [ha_sq, ha_le1, hb_ge1]) (by nlinarith [hb_ge1])
    linarith
  have hdt_nonneg : 0 ≤ dt :=
    hdt_eq ▸ mul_nonneg (div_nonneg hba hba_pos.le) (sub_nonneg.mpr hz.2)
  have h2r_sub_tr : 0 ≤ 2 * r - tr := by
    have heq : 2 * r - tr =
        (2 * (b₀ - a) * (a + b₀) - 2 * b₀ ^ 2 + (b₀ ^ 2 + 1) * z) / (b₀ * (a + b₀)) := by
      rw [hr_eq, htr_eq]; field_simp [hb_pos.ne', hab_pos.ne']; ring
    rw [heq]
    refine div_nonneg ?_ (mul_pos hb_pos hab_pos).le
    exact affine_nonneg_on_Icc (u := 2 * (b₀ - a) * (a + b₀) - 2 * b₀ ^ 2) (v := b₀ ^ 2 + 1) hz
      (by rw [← ha_sq]; nlinarith [sq_nonneg a, hb_ge1]) (by nlinarith [ha_le1, hb_ge1])
  have hf_pos : 0 ≤ r ^ 2 - tr * r + dt := by
    have heq : r ^ 2 - tr * r + dt =
        ((b₀ - a) ^ 2 * (a + b₀) - (b₀ - a) * (2 * b₀ ^ 2 - (b₀ ^ 2 + 1) * z) +
          b₀ ^ 2 * (b₀ - a) * (1 - z)) / (b₀ ^ 2 * (a + b₀)) := by
      rw [hr_eq, htr_eq, hdt_eq]; field_simp [hb_pos.ne', hab_pos.ne', hba_pos.ne']; ring
    rw [heq]
    refine div_nonneg ?_ (mul_pos (sq_pos_of_pos hb_pos) hab_pos).le
    have := affine_nonneg_on_Icc
      (u := (b₀ - a) ^ 2 * (a + b₀) - (b₀ - a) * (2 * b₀ ^ 2) + b₀ ^ 2 * (b₀ - a))
      (v := (b₀ - a) * (b₀ ^ 2 + 1) - b₀ ^ 2 * (b₀ - a)) hz
      (by rw [← ha_sq]; linarith [show (b₀ - a) ^ 2 * (a + b₀) - (b₀ - a) * (2 * b₀ ^ 2) +
            b₀ ^ 2 * (b₀ - a) + ((b₀ - a) * (b₀ ^ 2 + 1) - b₀ ^ 2 * (b₀ - a)) * a ^ 2 = 0 by ring])
      (by nlinarith [hba, ha_le1, show (b₀ - a) ^ 2 * (a + b₀) - (b₀ - a) * (2 * b₀ ^ 2) +
            b₀ ^ 2 * (b₀ - a) + ((b₀ - a) * (b₀ ^ 2 + 1) - b₀ ^ 2 * (b₀ - a)) * 1 =
            (b₀ - a) * (1 - a ^ 2) by ring])
    linarith
  have hr2_sub_dt : 0 ≤ r ^ 2 - dt := by
    have heq : r ^ 2 - dt =
        ((b₀ - a) ^ 2 * (a + b₀) - b₀ ^ 2 * (b₀ - a) * (1 - z)) / (b₀ ^ 2 * (a + b₀)) := by
      rw [hr_eq, hdt_eq]; field_simp [hb_pos.ne', hab_pos.ne', hba_pos.ne']; ring
    rw [heq]
    refine div_nonneg ?_ (mul_pos (sq_pos_of_pos hb_pos) hab_pos).le
    have := affine_nonneg_on_Icc
      (u := (b₀ - a) ^ 2 * (a + b₀) - b₀ ^ 2 * (b₀ - a)) (v := b₀ ^ 2 * (b₀ - a)) hz
      (by
        rw [← ha_sq, show (b₀ - a) ^ 2 * (a + b₀) - b₀ ^ 2 * (b₀ - a) + b₀ ^ 2 * (b₀ - a) * a ^ 2 =
            (b₀ - a) * a ^ 2 * (b₀ ^ 2 - 1) by ring]
        exact mul_nonneg (mul_nonneg hba (sq_nonneg a)) (by nlinarith [hb_ge1]))
      (by
        rw [show (b₀ - a) ^ 2 * (a + b₀) - b₀ ^ 2 * (b₀ - a) + b₀ ^ 2 * (b₀ - a) * 1 =
            (b₀ - a) ^ 2 * (a + b₀) by ring]
        positivity)
    linarith
  exact norm_root_quadratic_le hr_nonneg (by linarith) (by linarith) hf_pos
    (by nlinarith [hr_nonneg, htr_nonneg, hdt_nonneg]) (by linarith) hroot

/-- Pointwise spectral radius bound for `eigendirectionMat` on `z ∈ [μ, 1]`. -/
theorem spectralRadius2x2_eigendirectionMat_le {μ ν z : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hν1 : 1 ≤ ν) (hz : z ∈ Set.Icc μ 1) :
    spectralRadius2x2 (eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z) ≤
      1 - Real.sqrt (μ / ν) :=
  spectralRadius2x2_le_of_forall_root_norm_le fun _ hroot ↦
    norm_charRoot_eigendirectionMat_le hμ hμ1 hν1 hz hroot

/-- **Lemma 3.6, Part 2 (`\eqref{eq:spectral_radius_bound}`, `main.tex:375`)**:
for `0 < γ_S ≤ μ ≤ 1` and `1 ≤ ν ≤ 1 / μ`,
`sSup_{z ∈ [μ, 1]} ρ(G_t(z)) ≤ 1 - √(μ / ν) ≤ 1 - γ_S`. -/
theorem sSup_spectralRadius2x2_eigendirectionMat_le {γ_S μ ν : ℝ} (hγS : 0 < γ_S) (hγμ : γ_S ≤ μ)
    (hμ1 : μ ≤ 1) (hν1 : 1 ≤ ν) (hμν : ν ≤ 1 / μ) :
    sSup ((fun z ↦
        spectralRadius2x2
          (eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z)) ''
        Set.Icc μ 1) ≤ 1 - Real.sqrt (μ / ν) ∧
      1 - Real.sqrt (μ / ν) ≤ 1 - γ_S := by
  have hμ : 0 < μ := hγS.trans_le hγμ
  have hne : ((fun z ↦
      spectralRadius2x2
        (eigendirectionMat (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) z)) ''
      Set.Icc μ 1).Nonempty := ⟨_, ⟨μ, ⟨le_rfl, hμ1⟩, rfl⟩⟩
  refine ⟨csSup_le hne fun _ ⟨z, hz, h⟩ ↦ h ▸ spectralRadius2x2_eigendirectionMat_le hμ hμ1 hν1 hz,
    ?_⟩
  have hcmp := paramBeta_le_one_sub_mu_le_one_sub hγS hγμ hν1 hμν
  rw [paramBeta_def] at hcmp
  exact hcmp.1.trans hcmp.2

private def homSym (lam₁ lam₂ : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, lam₁ ^ (n - 1 - k) * lam₂ ^ k

private lemma homSym_succ (lam₁ lam₂ : ℂ) (n : ℕ) :
    homSym lam₁ lam₂ (n + 1) = lam₁ * homSym lam₁ lam₂ n + lam₂ ^ n := by
  dsimp [homSym]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ']
  ring

private lemma homSym_recurrence (lam₁ lam₂ : ℂ) (n : ℕ) :
    homSym lam₁ lam₂ (n + 2) =
      (lam₁ + lam₂) * homSym lam₁ lam₂ (n + 1) - (lam₁ * lam₂) * homSym lam₁ lam₂ n := by
  have h1 := homSym_succ lam₁ lam₂ n
  have h2 := homSym_succ lam₁ lam₂ (n + 1)
  have hpow : lam₂ ^ (n + 1) = lam₂ * lam₂ ^ n := pow_succ' lam₂ n
  linear_combination h2 - lam₂ * h1 + hpow

private lemma norm_homSym_le {lam₁ lam₂ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h1 : ‖lam₁‖ ≤ r) (h2 : ‖lam₂‖ ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ‖homSym lam₁ lam₂ n‖ ≤ (n : ℝ) * r ^ (n - 1) := by
  dsimp [homSym]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range n, ‖lam₁ ^ (n - 1 - k) * lam₂ ^ k‖
      ≤ ∑ _k ∈ Finset.range n, r ^ (n - 1) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hexp : n - 1 - k + k = n - 1 := by omega
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖lam₁‖ ^ (n - 1 - k) * ‖lam₂‖ ^ k
            ≤ r ^ (n - 1 - k) * r ^ k :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
                (pow_le_pow_left₀ (norm_nonneg _) h2 _) (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg hr _)
          _ = r ^ (n - 1) := by rw [← pow_add, hexp]
    _ = (n : ℝ) * r ^ (n - 1) := by simp

/-- Unified complex closed form for `spectralPoly`: for any `τ ≥ 1` and any complex
characteristic roots `λ₁, λ₂` of `eigendirectionMat α β γ z`,
`(spectralPoly α β γ τ z : ℂ) = (1 - z) * h_τ(λ₁, λ₂) - (λ₁ * λ₂) * h_{τ-1}(λ₁, λ₂)`. -/
theorem spectralPoly_coe_complex_eq (α β γ z : ℝ) {lam₁ lam₂ : ℂ}
    (hsum : lam₁ + lam₂ = ((eigendirectionMat α β γ z).trace : ℂ))
    (hprod : lam₁ * lam₂ = ((eigendirectionMat α β γ z).det : ℂ))
    {τ : ℕ} (hτ : 1 ≤ τ) :
    (spectralPoly α β γ τ z : ℂ) =
      (1 - (z : ℂ)) * (∑ k ∈ Finset.range τ, lam₁ ^ (τ - 1 - k) * lam₂ ^ k) -
        (lam₁ * lam₂) * (∑ k ∈ Finset.range (τ - 1), lam₁ ^ (τ - 2 - k) * lam₂ ^ k) := by
  have hboth : ∀ n : ℕ,
      (spectralPoly α β γ (n + 1) z : ℂ) =
          (1 - (z : ℂ)) * homSym lam₁ lam₂ (n + 1) - (lam₁ * lam₂) * homSym lam₁ lam₂ n ∧
        (spectralPoly α β γ (n + 2) z : ℂ) =
          (1 - (z : ℂ)) * homSym lam₁ lam₂ (n + 2) - (lam₁ * lam₂) * homSym lam₁ lam₂ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [spectralPoly_one, homSym], ?_⟩
      have hrec : (spectralPoly α β γ 2 z : ℂ) =
          ((eigendirectionMat α β γ z).trace : ℂ) * (spectralPoly α β γ 1 z : ℂ) -
            ((eigendirectionMat α β γ z).det : ℂ) * (spectralPoly α β γ 0 z : ℂ) := by
        exact_mod_cast spectralPoly_recurrence α β γ 0 z
      rw [hrec, ← hsum, ← hprod, spectralPoly_zero, spectralPoly_one]
      simp only [homSym, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      push_cast; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (spectralPoly α β γ (n + 3) z : ℂ) =
          ((eigendirectionMat α β γ z).trace : ℂ) * (spectralPoly α β γ (n + 2) z : ℂ) -
            ((eigendirectionMat α β γ z).det : ℂ) * (spectralPoly α β γ (n + 1) z : ℂ) := by
        exact_mod_cast spectralPoly_recurrence α β γ (n + 1) z
      rw [hrec, ← hsum, ← hprod, ih.2, ih.1, homSym_recurrence lam₁ lam₂ (n + 1),
        homSym_recurrence lam₁ lam₂ n]
      ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hτ
  have hsub : n + 1 - 2 = n - 1 := by omega
  simpa only [homSym, Nat.add_sub_cancel, hsub] using (hboth n).1

/-- Pointwise polynomial bound (`\eqref{eq:ptau_bound}`): for `0 < μ ≤ 1 ≤ ν`, `z ∈ [μ, 1]`,
and `τ ≥ 2`, `|spectralPoly (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) τ z| ≤
  2 * τ * (1 - Real.sqrt (μ / ν)) ^ (τ - 2)`. -/
theorem abs_spectralPoly_le {μ ν z : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hν1 : 1 ≤ ν)
    (hz : z ∈ Set.Icc μ 1) {τ : ℕ} (hτ : 2 ≤ τ) :
    |spectralPoly (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) τ z| ≤
      2 * (τ : ℝ) * (1 - Real.sqrt (μ / ν)) ^ (τ - 2) := by
  set α := paramAlpha μ ν
  set β := paramBeta μ ν
  set γ := paramGamma μ ν
  set r : ℝ := 1 - Real.sqrt (μ / ν)
  have hr_nonneg : 0 ≤ r := (paramBeta_bounds hμ (hμ1.trans hν1)).1
  have hr_le1 : r ≤ 1 := (paramBeta_bounds hμ (hμ1.trans hν1)).2.le
  obtain ⟨lam₁, lam₂, hsum, hprod⟩ := exists_charRoots2x2 (eigendirectionMat α β γ z)
  have h1_le : ‖lam₁‖ ≤ r :=
    norm_charRoot_eigendirectionMat_le hμ hμ1 hν1 hz (by rw [← hsum, ← hprod]; ring)
  have h2_le : ‖lam₂‖ ≤ r :=
    norm_charRoot_eigendirectionMat_le hμ hμ1 hν1 hz (by rw [← hsum, ← hprod]; ring)
  have hclosed := spectralPoly_coe_complex_eq α β γ z hsum hprod (by omega : 1 ≤ τ)
  have h1z_le : ‖(1 - (z : ℂ))‖ ≤ 1 := by
    rw [show (1 - (z : ℂ)) = ((1 - z : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz.2)]
    linarith [hμ, hz.1]
  have hh1 : ‖homSym lam₁ lam₂ τ‖ ≤ (τ : ℝ) * r ^ (τ - 1) :=
    norm_homSym_le hr_nonneg h1_le h2_le (by omega)
  have hh2 : ‖homSym lam₁ lam₂ (τ - 1)‖ ≤ ((τ - 1 : ℕ) : ℝ) * r ^ (τ - 2) := by
    have hsub : τ - 1 - 1 = τ - 2 := by omega
    rw [← hsub]
    exact norm_homSym_le hr_nonneg h1_le h2_le (by omega)
  have hprod_le : ‖lam₁ * lam₂‖ ≤ r ^ 2 := by
    rw [norm_mul, sq]; exact mul_le_mul h1_le h2_le (norm_nonneg _) hr_nonneg
  have hr_pow1 : r ^ (τ - 1) ≤ r ^ (τ - 2) := by
    rw [show τ - 1 = (τ - 2) + 1 by omega, pow_succ]
    nlinarith [pow_nonneg hr_nonneg (τ - 2)]
  have hr_pow2 : r ^ 2 * r ^ (τ - 2) ≤ r ^ (τ - 2) := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg hr_nonneg (τ - 2), hr2]
  have htau_cast : ((τ - 1 : ℕ) : ℝ) ≤ (τ : ℝ) := by exact_mod_cast Nat.sub_le τ 1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hclosed]
  have h1_term : ‖(1 - (z : ℂ)) * homSym lam₁ lam₂ τ‖ ≤ (τ : ℝ) * r ^ (τ - 2) := by
    rw [norm_mul]
    calc ‖1 - (z : ℂ)‖ * ‖homSym lam₁ lam₂ τ‖
        ≤ 1 * ((τ : ℝ) * r ^ (τ - 1)) := mul_le_mul h1z_le hh1 (norm_nonneg _) zero_le_one
      _ ≤ (τ : ℝ) * r ^ (τ - 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hr_pow1 (Nat.cast_nonneg τ)
  have h2_term : ‖(lam₁ * lam₂) * homSym lam₁ lam₂ (τ - 1)‖ ≤ (τ : ℝ) * r ^ (τ - 2) := by
    rw [norm_mul]
    calc ‖lam₁ * lam₂‖ * ‖homSym lam₁ lam₂ (τ - 1)‖
        ≤ r ^ 2 * (((τ - 1 : ℕ) : ℝ) * r ^ (τ - 2)) :=
          mul_le_mul hprod_le hh2 (norm_nonneg _) (sq_nonneg r)
      _ = ((τ - 1 : ℕ) : ℝ) * (r ^ 2 * r ^ (τ - 2)) := by ring
      _ ≤ (τ : ℝ) * r ^ (τ - 2) :=
          mul_le_mul htau_cast hr_pow2 (by positivity) (Nat.cast_nonneg τ)
  change ‖(1 - (z : ℂ)) * homSym lam₁ lam₂ τ - (lam₁ * lam₂) * homSym lam₁ lam₂ (τ - 1)‖ ≤
    2 * (τ : ℝ) * r ^ (τ - 2)
  linarith [norm_sub_le ((1 - (z : ℂ)) * homSym lam₁ lam₂ τ)
    ((lam₁ * lam₂) * homSym lam₁ lam₂ (τ - 1))]

/-- **Lemma 3.6, Part 3 (`\eqref{eq:ptau_bound}`, `main.tex:379`)**:
for `0 < μ ≤ 1 ≤ ν` and `τ ≥ 2`,
`sSup_{z ∈ [μ, 1]} |p_{t,τ}(z)| ≤ 2 * τ * (1 - √(μ / ν)) ^ (τ - 2)`. -/
theorem sSup_abs_spectralPoly_le {μ ν : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hν1 : 1 ≤ ν)
    {τ : ℕ} (hτ : 2 ≤ τ) :
    sSup ((fun z ↦
        |spectralPoly (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) τ z|) ''
        Set.Icc μ 1) ≤ 2 * (τ : ℝ) * (1 - Real.sqrt (μ / ν)) ^ (τ - 2) :=
  csSup_le ⟨_, ⟨μ, ⟨le_rfl, hμ1⟩, rfl⟩⟩ fun _ ⟨_, hz, h⟩ ↦
    h ▸ abs_spectralPoly_le hμ hμ1 hν1 hz hτ

end SpectralRecursionLemma

/-! ### 3. Lemma A.1: Diagonal Block Power Identity -/

section DiagonalBlockPowers

variable {d : ℕ}

/-- **Lemma A.1 (`\label{lem:1}`, `appendix.tex:363–462`)**:
for a diagonal matrix `Matrix.diagonal z`, every block of `(expectedBlockStep α β γ
(Matrix.diagonal z)) ^ τ` is diagonal with `i`-th diagonal entry
`((eigendirectionMat α β γ (z i)) ^ τ) a b`. -/
theorem expectedBlockStep_diagonal_pow (α β γ : ℝ) (z : Fin d → ℝ) (τ : ℕ) :
    (expectedBlockStep α β γ (Matrix.diagonal z)) ^ τ =
      Matrix.fromBlocks
        (Matrix.diagonal fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 0 0)
        (Matrix.diagonal fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 0 1)
        (Matrix.diagonal fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 1 0)
        (Matrix.diagonal fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 1 1) := by
  have hstep : expectedBlockStep α β γ (Matrix.diagonal z) =
      Matrix.fromBlocks
        (Matrix.diagonal fun i ↦ eigendirectionMat α β γ (z i) 0 0)
        (Matrix.diagonal fun i ↦ eigendirectionMat α β γ (z i) 0 1)
        (Matrix.diagonal fun i ↦ eigendirectionMat α β γ (z i) 1 0)
        (Matrix.diagonal fun i ↦ eigendirectionMat α β γ (z i) 1 1) := by
    rw [expectedBlockStep_def, sketchBlockStep_def]
    congr 1
    · ext i j; by_cases hij : i = j <;> simp [hij, eigendirectionMat_def]
    · ext i j; by_cases hij : i = j <;> simp [hij, eigendirectionMat_def]
    · ext i j; by_cases hij : i = j <;> simp [hij, eigendirectionMat_def]
    · ext i j; by_cases hij : i = j
      · subst hij; simp [eigendirectionMat_def]; ring
      · simp [hij]
  induction τ with
  | zero =>
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij, Matrix.fromBlocks]
  | succ τ ih =>
    rw [pow_succ, ih, hstep, fromBlocks_multiply]
    have hblk : ∀ (a b : Fin 2),
        Matrix.diagonal (fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) a 0) *
            Matrix.diagonal (fun i ↦ eigendirectionMat α β γ (z i) 0 b) +
          Matrix.diagonal (fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) a 1) *
            Matrix.diagonal (fun i ↦ eigendirectionMat α β γ (z i) 1 b) =
          Matrix.diagonal (fun i ↦ ((eigendirectionMat α β γ (z i)) ^ (τ + 1)) a b) := by
      intro a b
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [hij]
    rw [hblk 0 0, hblk 0 1, hblk 1 0, hblk 1 1]

/-- Component-wise block identities of Lemma A.1 for all four blocks. -/
theorem expectedBlockStep_diagonal_pow_toBlocks (α β γ : ℝ) (z : Fin d → ℝ) (τ : ℕ) :
    ((expectedBlockStep α β γ (Matrix.diagonal z)) ^ τ).toBlocks₁₁ =
        Matrix.diagonal (fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 0 0) ∧
      ((expectedBlockStep α β γ (Matrix.diagonal z)) ^ τ).toBlocks₁₂ =
        Matrix.diagonal (fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 0 1) ∧
      ((expectedBlockStep α β γ (Matrix.diagonal z)) ^ τ).toBlocks₂₁ =
        Matrix.diagonal (fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 1 0) ∧
      ((expectedBlockStep α β γ (Matrix.diagonal z)) ^ τ).toBlocks₂₂ =
        Matrix.diagonal (fun i ↦ ((eigendirectionMat α β γ (z i)) ^ τ) 1 1) := by
  rw [expectedBlockStep_diagonal_pow]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Corollary of Lemma A.1**: `expectedMarginalOp α β γ (Matrix.diagonal z) τ` is diagonal
with entries `spectralPoly α β γ τ (z i)`. -/
theorem expectedMarginalOp_diagonal (α β γ : ℝ) (z : Fin d → ℝ) (τ : ℕ) :
    expectedMarginalOp α β γ (Matrix.diagonal z) τ =
      Matrix.diagonal (fun i ↦ spectralPoly α β γ τ (z i)) := by
  rw [expectedMarginalOp_def, ← expectedBlockStep_def, expectedBlockStep_diagonal_pow]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [spectralPoly_def, toBlocks₁₁, toBlocks₁₂]
  · simp [hij, toBlocks₁₁, toBlocks₁₂]

end DiagonalBlockPowers

/-! ### 4. Lemma 3.7, Symmetry of $K_t$, and Positive Definiteness of $I - K_t$ -/

section LemmaPropSketchSolver

variable {d : ℕ}

private lemma eigenvectorUnitary_orth {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm) :
    ((isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
        ((isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 ∧
      ((isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        ((isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
  ⟨by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp (isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary.2,
   by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp (isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary.2⟩

/-- Orthogonal block conjugation of `expectedBlockStep`. -/
theorem orthogonal_conj_expectedBlockStep {U : Matrix (Fin d) (Fin d) ℝ} (hUtU : Uᵀ * U = 1)
    (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.fromBlocks U 0 0 U)ᵀ * expectedBlockStep α β γ Z * Matrix.fromBlocks U 0 0 U =
      expectedBlockStep α β γ (Uᵀ * Z * U) := by
  rw [fromBlocks_transpose, transpose_zero, expectedBlockStep_def, sketchBlockStep_def,
    fromBlocks_multiply, fromBlocks_multiply]
  have hlin : ∀ (c₁ c₂ : ℝ),
      Uᵀ * (c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - c₂ • Z) * U =
        c₁ • 1 - c₂ • (Uᵀ * Z * U) := fun c₁ c₂ ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hUtU]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · simpa only [smul_sub, one_smul] using hlin (1 - α) (1 - α)
  · simpa only [smul_sub, one_smul] using hlin α α
  · simpa only [smul_sub, smul_smul] using hlin ((1 - α) * (1 - β)) ((1 - α) * γ)
  · exact hlin (β + α * (1 - β)) (α * γ)

/-- Orthogonal block conjugation of `(expectedBlockStep α β γ Z) ^ τ` (`appendix.tex:348–355`). -/
theorem orthogonal_conj_expectedBlockStep_pow {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    (Matrix.fromBlocks U 0 0 U)ᵀ * (expectedBlockStep α β γ Z) ^ τ * Matrix.fromBlocks U 0 0 U =
      (expectedBlockStep α β γ (Uᵀ * Z * U)) ^ τ := by
  set Ω : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks U 0 0 U
  have hΩtΩ : Ωᵀ * Ω = 1 := by
    dsimp [Ω]; rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
    simpa only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hUtU] using fromBlocks_one
  have hΩΩt : Ω * Ωᵀ = 1 := by
    dsimp [Ω]; rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
    simpa only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hUUt] using fromBlocks_one
  induction τ with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hΩtΩ]
  | succ τ ih =>
    have hsplit : Ωᵀ * ((expectedBlockStep α β γ Z) ^ τ * expectedBlockStep α β γ Z) * Ω =
        (Ωᵀ * (expectedBlockStep α β γ Z) ^ τ * Ω) * (Ωᵀ * expectedBlockStep α β γ Z * Ω) := by
      calc Ωᵀ * ((expectedBlockStep α β γ Z) ^ τ * expectedBlockStep α β γ Z) * Ω
          = Ωᵀ * (expectedBlockStep α β γ Z) ^ τ * ((Ω * Ωᵀ) * expectedBlockStep α β γ Z) * Ω := by
            rw [hΩΩt, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [pow_succ, hsplit, ih, orthogonal_conj_expectedBlockStep hUtU, ← pow_succ]

/-- Orthogonal conjugation of `expectedMarginalOp` (`\eqref{equ:17}`, `appendix.tex:358`). -/
theorem orthogonal_conj_expectedMarginalOp {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    Uᵀ * expectedMarginalOp α β γ Z τ * U = expectedMarginalOp α β γ (Uᵀ * Z * U) τ := by
  set M := (expectedBlockStep α β γ Z) ^ τ
  have hblocks :
      (Matrix.fromBlocks U 0 0 U)ᵀ * M * Matrix.fromBlocks U 0 0 U =
        Matrix.fromBlocks (Uᵀ * M.toBlocks₁₁ * U) (Uᵀ * M.toBlocks₁₂ * U)
          (Uᵀ * M.toBlocks₂₁ * U) (Uᵀ * M.toBlocks₂₂ * U) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hpow := orthogonal_conj_expectedBlockStep_pow hUtU hUUt α β γ Z τ
  rw [expectedMarginalOp_def, expectedMarginalOp_def, ← expectedBlockStep_def,
    ← expectedBlockStep_def, ← hpow, hblocks]
  change Uᵀ * (M.toBlocks₁₁ + M.toBlocks₁₂) * U = Uᵀ * M.toBlocks₁₁ * U + Uᵀ * M.toBlocks₁₂ * U
  rw [Matrix.mul_add, Matrix.add_mul]

/-- Spectral diagonalization of `expectedMarginalOp` for symmetric `Z` via `eigenvectorUnitary`. -/
theorem transpose_eigenvectorUnitary_mul_expectedMarginalOp_mul
    {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm) (α β γ : ℝ) (τ : ℕ) :
    ((isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
        expectedMarginalOp α β γ Z τ *
        ((isHermitian_iff_isSymm.mpr hZ).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal
        (fun i ↦ spectralPoly α β γ τ ((isHermitian_iff_isSymm.mpr hZ).eigenvalues i)) := by
  set hZh := isHermitian_iff_isSymm.mpr hZ
  obtain ⟨hUtU, hUUt⟩ := eigenvectorUnitary_orth hZ
  have hdiag : (hZh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ * Z *
      (hZh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal hZh.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hZh.conjStarAlgAut_star_eigenvectorUnitary
  rw [orthogonal_conj_expectedMarginalOp hUtU hUUt α β γ Z τ, hdiag, expectedMarginalOp_diagonal]

/-- **Symmetry of $K_t$**: whenever `Z` is symmetric, `expectedMarginalOp α β γ Z τ`
is symmetric. -/
theorem isSymm_expectedMarginalOp {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm)
    (α β γ : ℝ) (τ : ℕ) : (expectedMarginalOp α β γ Z τ).IsSymm := by
  let hZh := isHermitian_iff_isSymm.mpr hZ
  let U : Matrix (Fin d) (Fin d) ℝ := hZh.eigenvectorUnitary
  obtain ⟨_, hUUt⟩ := eigenvectorUnitary_orth hZ
  have hK : expectedMarginalOp α β γ Z τ =
      U * Matrix.diagonal (fun i ↦ spectralPoly α β γ τ (hZh.eigenvalues i)) * Uᵀ := by
    rw [← transpose_eigenvectorUnitary_mul_expectedMarginalOp_mul hZ α β γ τ]
    calc expectedMarginalOp α β γ Z τ
        = (U * Uᵀ) * expectedMarginalOp α β γ Z τ * (U * Uᵀ) := by
          rw [hUUt, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]; rfl
  rw [Matrix.IsSymm, hK]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- Exact spectral operator norm formula for `expectedMarginalOp` (`appendix.tex:386`). -/
theorem norm_expectedMarginalOp_eq {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm)
    (α β γ : ℝ) (τ : ℕ) :
    ‖expectedMarginalOp α β γ Z τ‖ =
      ‖fun i ↦ spectralPoly α β γ τ ((isHermitian_iff_isSymm.mpr hZ).eigenvalues i)‖ := by
  let hZh := isHermitian_iff_isSymm.mpr hZ
  let U : Matrix (Fin d) (Fin d) ℝ := hZh.eigenvectorUnitary
  obtain ⟨hUtU, hUUt⟩ := eigenvectorUnitary_orth hZ
  have hU_le : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hUtU]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUt_le : ‖Uᵀ‖ ≤ 1 := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hdiag := transpose_eigenvectorUnitary_mul_expectedMarginalOp_mul hZ α β γ τ
  set D := Matrix.diagonal (fun i ↦ spectralPoly α β γ τ (hZh.eigenvalues i))
  have hK : expectedMarginalOp α β γ Z τ = U * D * Uᵀ := by
    rw [← hdiag]
    calc expectedMarginalOp α β γ Z τ
        = (U * Uᵀ) * expectedMarginalOp α β γ Z τ * (U * Uᵀ) := by
          rw [hUUt, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]; rfl
  have hle1 : ‖expectedMarginalOp α β γ Z τ‖ ≤ ‖D‖ := by
    rw [hK]
    calc ‖U * D * Uᵀ‖ ≤ ‖U‖ * ‖D‖ * ‖Uᵀ‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖D‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hU_le (norm_nonneg _)) hUt_le
            (norm_nonneg _) (by positivity)
      _ = ‖D‖ := by ring
  have hle2 : ‖D‖ ≤ ‖expectedMarginalOp α β γ Z τ‖ := by
    rw [← hdiag]
    calc ‖Uᵀ * expectedMarginalOp α β γ Z τ * U‖
        ≤ ‖Uᵀ‖ * ‖expectedMarginalOp α β γ Z τ‖ * ‖U‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖expectedMarginalOp α β γ Z τ‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUt_le (norm_nonneg _)) hU_le
            (norm_nonneg _) (by positivity)
      _ = ‖expectedMarginalOp α β γ Z τ‖ := by ring
  rw [le_antisymm hle1 hle2]
  exact Matrix.l2_opNorm_diagonal _

/-- **Lemma 3.7 (`\label{lem:prop_sketch_solver}`, `main.tex:388–393`)**:
if `Z` is symmetric with `0 < γ_S`, `γ_S • 1 ≤ Z`, `Z ≤ 1`, `1 ≤ ν`, and `τ ≥ 2` on
`[Nonempty (Fin d)]`, then with `μ = paramMu Z hZ`,
`‖expectedMarginalOp (paramAlpha μ ν) (paramBeta μ ν) (paramGamma μ ν) Z τ‖ ≤
  2 * τ * (1 - Real.sqrt (μ / ν)) ^ (τ - 2)`. -/
theorem norm_expectedMarginalOp_le [Nonempty (Fin d)] {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsSymm) {γ_S ν : ℝ} (hγS : 0 < γ_S)
    (hγZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) (hZ1 : Z ≤ 1)
    (hν1 : 1 ≤ ν) {τ : ℕ} (hτ : 2 ≤ τ) :
    ‖expectedMarginalOp (paramAlpha (paramMu Z hZ) ν) (paramBeta (paramMu Z hZ) ν)
        (paramGamma (paramMu Z hZ) ν) Z τ‖ ≤
      2 * (τ : ℝ) * (1 - Real.sqrt (paramMu Z hZ / ν)) ^ (τ - 2) := by
  set hZh := isHermitian_iff_isSymm.mpr hZ
  set μ := paramMu Z hZ
  have hμ : 0 < μ := hγS.trans_le (le_paramMu_of_smul_one_le hZ hγZ)
  have hμ1 : μ ≤ 1 := paramMu_le_one hZ hZ1
  have hr_nonneg : 0 ≤ 1 - Real.sqrt (μ / ν) := (paramBeta_bounds hμ (hμ1.trans hν1)).1
  rw [norm_expectedMarginalOp_eq hZ]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  set v : Fin d → ℝ := (hZh.eigenvectorBasis i).ofLp
  have hv_dot : dotProduct v v = 1 := by
    calc dotProduct v v = ‖hZh.eigenvectorBasis i‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; simp [v, dotProduct, sq]
      _ = 1 := by rw [hZh.eigenvectorBasis.orthonormal.1 i, one_pow]
  have heig : Z *ᵥ v = (hZh.eigenvalues i) • v := hZh.mulVec_eigenvectorBasis i
  have hlo : μ ≤ hZh.eigenvalues i := by
    have h := paramMu_mul_dotProduct_le hZ v
    rwa [heig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one] at h
  have hhi : hZh.eigenvalues i ≤ 1 := by
    have h := (Matrix.le_iff.mp hZ1).dotProduct_mulVec_nonneg v
    rwa [star_trivial, sub_mulVec, one_mulVec, heig, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv_dot, mul_one, sub_nonneg] at h
  simpa only [Real.norm_eq_abs] using abs_spectralPoly_le hμ hμ1 hν1 ⟨hlo, hhi⟩ hτ

/-- Uniform contraction version of Lemma 3.7 with `ν ≤ 1 / paramMu Z hZ`, chaining to `1 - γ_S`. -/
theorem norm_expectedMarginalOp_le_uniform [Nonempty (Fin d)] {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsSymm) {γ_S ν : ℝ} (hγS : 0 < γ_S)
    (hγZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) (hZ1 : Z ≤ 1)
    (hν1 : 1 ≤ ν) (hμν : ν ≤ 1 / paramMu Z hZ) {τ : ℕ} (hτ : 2 ≤ τ) :
    ‖expectedMarginalOp (paramAlpha (paramMu Z hZ) ν) (paramBeta (paramMu Z hZ) ν)
        (paramGamma (paramMu Z hZ) ν) Z τ‖ ≤
      2 * (τ : ℝ) * (1 - Real.sqrt (paramMu Z hZ / ν)) ^ (τ - 2) ∧
      2 * (τ : ℝ) * (1 - Real.sqrt (paramMu Z hZ / ν)) ^ (τ - 2) ≤
        2 * (τ : ℝ) * (1 - γ_S) ^ (τ - 2) := by
  have hγμ : γ_S ≤ paramMu Z hZ := le_paramMu_of_smul_one_le hZ hγZ
  have hμ : 0 < paramMu Z hZ := hγS.trans_le hγμ
  have hr_nonneg : 0 ≤ 1 - Real.sqrt (paramMu Z hZ / ν) :=
    (paramBeta_bounds hμ ((paramMu_le_one hZ hZ1).trans hν1)).1
  have hcmp := paramBeta_le_one_sub_mu_le_one_sub hγS hγμ hν1 hμν
  rw [paramBeta_def] at hcmp
  exact ⟨norm_expectedMarginalOp_le hZ hγS hγZ hZ1 hν1 hτ,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nonneg (hcmp.1.trans hcmp.2) _) (by positivity)⟩

/-- Loewner sandwich for `1 - K` when `K` is symmetric with `‖K‖ ≤ c`:
`(1 - c) • 1 ≤ 1 - K` and `1 - K ≤ (1 + c) • 1`. -/
theorem one_sub_loewner_bounds {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsSymm) {c : ℝ}
    (hKc : ‖K‖ ≤ c) :
    (1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 - K ∧
      1 - K ≤ (1 + c) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hdot : ∀ v : Fin d → ℝ, 0 ≤ dotProduct v v := fun v ↦ by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_one.sub hK).sub (isSymm_one.smul (1 - c)))) fun v ↦ ?_
    have hK_le : dotProduct v (K *ᵥ v) ≤ c * dotProduct v v :=
      (le_abs_self _).trans ((abs_dotProduct_mulVec_le_norm_mul K v).trans
        (mul_le_mul_of_nonneg_right hKc (hdot v)))
    rw [star_trivial, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_one.smul (1 + c)).sub (isSymm_one.sub hK))) fun v ↦ ?_
    have hK_ge : -(c * dotProduct v v) ≤ dotProduct v (K *ᵥ v) :=
      (abs_le.mp ((abs_dotProduct_mulVec_le_norm_mul K v).trans
        (mul_le_mul_of_nonneg_right hKc (hdot v)))).1
    rw [star_trivial, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith

/-- If `K` is symmetric with `‖K‖ ≤ c < 1`, then `1 - K` is positive definite. -/
theorem posDef_one_sub_of_norm_le {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsSymm) {c : ℝ}
    (hKc : ‖K‖ ≤ c) (hc : c < 1) : (1 - K).PosDef :=
  posDef_of_smul_one_le (sub_pos.mpr hc) (one_sub_loewner_bounds hK hKc).1

/-- On `[Nonempty (Fin d)]`, if `K` is symmetric with `‖K‖ ≤ c`, then
`1 - c ≤ (isSymm_one.sub hK).minEigenvalue`. -/
theorem le_minEigenvalue_one_sub_of_norm_le [Nonempty (Fin d)] {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsSymm) {c : ℝ} (hKc : ‖K‖ ≤ c) :
    1 - c ≤ (isSymm_one.sub hK).minEigenvalue :=
  le_paramMu_of_smul_one_le (isSymm_one.sub hK) (one_sub_loewner_bounds hK hKc).1

end LemmaPropSketchSolver

/-! ### 5. Uniform Operator Norm Bounds and Perturbation Estimates -/

section UniformAndPerturbationBounds

variable {d : ℕ}

/-- The uniform marginal operator bound $C_K = \sqrt{2}(2 + 1 / \sqrt{\gamma_S})^\tau$
(`\eqref{equ:uniform_bound_tK}`, `appendix.tex:504`). -/
noncomputable def sketchOpBound (γ_S : ℝ) (τ : ℕ) : ℝ :=
  Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ

/-- Definitional expansion of `sketchOpBound`. -/
theorem sketchOpBound_def (γ_S : ℝ) (τ : ℕ) :
    sketchOpBound γ_S τ = Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ :=
  rfl

/-- `sketchOpBound γ_S τ` is always nonnegative. -/
theorem sketchOpBound_nonneg (γ_S : ℝ) (τ : ℕ) : 0 ≤ sketchOpBound γ_S τ := by
  dsimp [sketchOpBound]; positivity

private lemma norm_sq_sum_blocks (x : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    ‖x‖ ^ 2 =
      ‖WithLp.toLp 2 (fun i : Fin d ↦ x (Sum.inl i))‖ ^ 2 +
        ‖WithLp.toLp 2 (fun i : Fin d ↦ x (Sum.inr i))‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]

/-- Block-matrix operator norm bound: `‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖`. -/
theorem norm_fromBlocks_le (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
  set x₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ x (Sum.inr i))
  have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := norm_sq_sum_blocks x
  have hx₁ : ‖x₁‖ ≤ ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖x₂‖])
  have hx₂ : ‖x₂‖ ≤ ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖x₁‖])
  set y : EuclideanSpace ℝ (Fin d ⊕ Fin d) := (Matrix.fromBlocks A B C D).toEuclideanLin x
  set y₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ y (Sum.inl i))
  set y₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ y (Sum.inr i))
  have hy₁_eq : y₁ = A.toEuclideanLin x₁ + B.toEuclideanLin x₂ := by
    apply WithLp.ofLp_injective 2; ext i
    change ((Matrix.fromBlocks A B C D) *ᵥ x.ofLp) (Sum.inl i) =
      (A *ᵥ x₁.ofLp) i + (B *ᵥ x₂.ofLp) i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₁, x₂]
  have hy₂_eq : y₂ = C.toEuclideanLin x₁ + D.toEuclideanLin x₂ := by
    apply WithLp.ofLp_injective 2; ext i
    change ((Matrix.fromBlocks A B C D) *ᵥ x.ofLp) (Sum.inr i) =
      (C *ᵥ x₁.ofLp) i + (D *ᵥ x₂.ofLp) i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₁, x₂]
  have hy₁ : ‖y₁‖ ≤ (‖A‖ + ‖B‖) * ‖x‖ := by
    rw [hy₁_eq]
    calc ‖A.toEuclideanLin x₁ + B.toEuclideanLin x₂‖
        ≤ ‖A‖ * ‖x₁‖ + ‖B‖ * ‖x₂‖ :=
          (norm_add_le _ _).trans (add_le_add (A.l2_opNorm_mulVec x₁) (B.l2_opNorm_mulVec x₂))
      _ ≤ (‖A‖ + ‖B‖) * ‖x‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hx₁ (norm_nonneg A),
            mul_le_mul_of_nonneg_left hx₂ (norm_nonneg B)]
  have hy₂ : ‖y₂‖ ≤ (‖C‖ + ‖D‖) * ‖x‖ := by
    rw [hy₂_eq]
    calc ‖C.toEuclideanLin x₁ + D.toEuclideanLin x₂‖
        ≤ ‖C‖ * ‖x₁‖ + ‖D‖ * ‖x₂‖ :=
          (norm_add_le _ _).trans (add_le_add (C.l2_opNorm_mulVec x₁) (D.l2_opNorm_mulVec x₂))
      _ ≤ (‖C‖ + ‖D‖) * ‖x‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hx₁ (norm_nonneg C),
            mul_le_mul_of_nonneg_left hx₂ (norm_nonneg D)]
  have hy : ‖y‖ ≤ ‖y₁‖ + ‖y₂‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith [norm_sq_sum_blocks y, norm_nonneg y₁, norm_nonneg y₂])
  change ‖y‖ ≤ (‖A‖ + ‖B‖ + ‖C‖ + ‖D‖) * ‖x‖
  linarith

/-- Marginal operator extraction norm bound (`\eqref{equ:uniform_bound_tK}`,
`\eqref{equ:K_t-Kstar}`): `‖M.toBlocks₁₁ + M.toBlocks₁₂‖ ≤ Real.sqrt 2 * ‖M‖`. -/
theorem norm_toBlocks₁₁_add_toBlocks₁₂_le (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    ‖M.toBlocks₁₁ + M.toBlocks₁₂‖ ≤ Real.sqrt 2 * ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set z : EuclideanSpace ℝ (Fin d ⊕ Fin d) := WithLp.toLp 2 (Sum.elim x.ofLp x.ofLp)
  have hz_norm : ‖z‖ = Real.sqrt 2 * ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg z) (by positivity)).mp ?_
    rw [norm_sq_sum_blocks z, mul_pow, Real.sq_sqrt zero_le_two]
    change ‖x‖ ^ 2 + ‖x‖ ^ 2 = 2 * ‖x‖ ^ 2
    ring
  set w : EuclideanSpace ℝ (Fin d ⊕ Fin d) := M.toEuclideanLin z
  have hw₁_eq : WithLp.toLp 2 (fun i : Fin d ↦ w (Sum.inl i)) =
      (M.toBlocks₁₁ + M.toBlocks₁₂).toEuclideanLin x :=
    WithLp.ofLp_injective 2 (mulVec_sum_elim_same_inl M x.ofLp)
  have hw₁_le : ‖(M.toBlocks₁₁ + M.toBlocks₁₂).toEuclideanLin x‖ ≤ ‖w‖ := by
    rw [← hw₁_eq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [norm_sq_sum_blocks w,
        sq_nonneg ‖WithLp.toLp 2 (fun i : Fin d ↦ w (Sum.inr i))‖])
  change ‖(M.toBlocks₁₁ + M.toBlocks₁₂).toEuclideanLin x‖ ≤ Real.sqrt 2 * ‖M‖ * ‖x‖
  calc ‖(M.toBlocks₁₁ + M.toBlocks₁₂).toEuclideanLin x‖
      ≤ ‖w‖ := hw₁_le
    _ ≤ ‖M‖ * ‖z‖ := M.l2_opNorm_mulVec z
    _ = Real.sqrt 2 * ‖M‖ * ‖x‖ := by rw [hz_norm]; ring

/-- Sharp single-step block operator norm bound (`appendix.tex:503, 668`):
`‖sketchBlockStep α β γ Z‖ ≤ ‖1 - Z‖ + 1 + γ * ‖Z‖`. -/
theorem norm_sketchBlockStep_le_general {α β γ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1)
    (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : 0 ≤ γ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    ‖sketchBlockStep α β γ Z‖ ≤ ‖1 - Z‖ + 1 + γ * ‖Z‖ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hba : 0 ≤ β + α * (1 - β) := by nlinarith
  have h1_norm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hA : ‖(1 - α) • (1 - Z)‖ = (1 - α) * ‖1 - Z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1α]
  have hB : ‖α • (1 - Z)‖ = α * ‖1 - Z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]
  have hC : ‖(1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - γ • Z)‖ ≤
      (1 - α) * (1 - β) + (1 - α) * γ * ‖Z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1α]
    have hsub : ‖(1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - γ • Z‖ ≤ (1 - β) + γ * ‖Z‖ := by
      calc _ ≤ ‖(1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ + ‖γ • Z‖ := norm_sub_le _ _
        _ = (1 - β) * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + γ * ‖Z‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1β,
              abs_of_nonneg hγ]
        _ ≤ (1 - β) + γ * ‖Z‖ := by nlinarith
    nlinarith
  have hD : ‖(β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * γ) • Z‖ ≤
      (β + α * (1 - β)) + α * γ * ‖Z‖ := by
    calc _ ≤ ‖(β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ + ‖(α * γ) • Z‖ :=
          norm_sub_le _ _
      _ = (β + α * (1 - β)) * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + (α * γ) * ‖Z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hba,
            abs_of_nonneg (mul_nonneg hα.1 hγ)]
      _ ≤ (β + α * (1 - β)) + α * γ * ‖Z‖ := by nlinarith
  rw [sketchBlockStep_def]
  linarith [norm_fromBlocks_le ((1 - α) • (1 - Z)) (α • (1 - Z))
    ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - γ • Z))
    ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * γ) • Z)]

/-- Single-step block transition norm bound (`appendix.tex:504`):
`‖sketchBlockStep α β γ Z‖ ≤ 2 + γ`. -/
theorem norm_sketchBlockStep_le {α β γ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ) {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : ‖Z‖ ≤ 1) (h1Z : ‖1 - Z‖ ≤ 1) :
    ‖sketchBlockStep α β γ Z‖ ≤ 2 + γ := by
  nlinarith [norm_sketchBlockStep_le_general hα hβ hγ Z]

/-- Uniform norm bound on `sketchBlockProd` (`appendix.tex:501–504`):
`‖sketchBlockProd α β γ Z_seq τ‖ ≤ (2 + γ) ^ τ`. -/
theorem norm_sketchBlockProd_le {α β γ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ) {Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hZ : ∀ j, ‖Z_seq j‖ ≤ 1 ∧ ‖1 - Z_seq j‖ ≤ 1) (τ : ℕ) :
    ‖sketchBlockProd α β γ Z_seq τ‖ ≤ (2 + γ) ^ τ := by
  induction τ with
  | zero => rw [sketchBlockProd_zero, pow_zero]; exact Matrix.l2_opNorm_one_le
  | succ τ ih =>
    rw [sketchBlockProd_succ, pow_succ']
    exact (l2_opNorm_mul _ _).trans
      (mul_le_mul (norm_sketchBlockStep_le hα hβ hγ (hZ τ).1 (hZ τ).2) ih
        (norm_nonneg _) (by linarith))

/-- **Uniform bound on the random marginal operator $\tilde{K}_t$**
(`\eqref{equ:uniform_bound_tK}`, `appendix.tex:494–505`):
`‖sketchMarginalOp α β γ Z_seq τ‖ ≤ sketchOpBound γ_S τ`. -/
theorem norm_sketchMarginalOp_le {γ_S α β γ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1)
    (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1 / Real.sqrt γ_S)
    {Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hZ : ∀ j, ‖Z_seq j‖ ≤ 1 ∧ ‖1 - Z_seq j‖ ≤ 1) (τ : ℕ) :
    ‖sketchMarginalOp α β γ Z_seq τ‖ ≤ sketchOpBound γ_S τ := by
  rw [sketchMarginalOp_def, sketchOpBound_def]
  calc ‖(sketchBlockProd α β γ Z_seq τ).toBlocks₁₁ +
          (sketchBlockProd α β γ Z_seq τ).toBlocks₁₂‖
      ≤ Real.sqrt 2 * ‖sketchBlockProd α β γ Z_seq τ‖ := norm_toBlocks₁₁_add_toBlocks₁₂_le _
    _ ≤ Real.sqrt 2 * (2 + γ) ^ τ :=
        mul_le_mul_of_nonneg_left (norm_sketchBlockProd_le hα hβ hγ.1 hZ τ) (by positivity)
    _ ≤ Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [hγ.1]) (by linarith [hγ.2]) τ) (by positivity)

/-- Uniform bound on `expectedBlockStep` (`appendix.tex:666–669`):
`‖expectedBlockStep α β γ Z‖ ≤ 2 + 1 / Real.sqrt γ_S`. -/
theorem norm_expectedBlockStep_le {γ_S α β γ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1)
    (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1 / Real.sqrt γ_S)
    {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : ‖Z‖ ≤ 1) (h1Z : ‖1 - Z‖ ≤ 1) :
    ‖expectedBlockStep α β γ Z‖ ≤ 2 + 1 / Real.sqrt γ_S := by
  rw [expectedBlockStep_def]
  exact (norm_sketchBlockStep_le hα hβ hγ.1 hZ h1Z).trans (by linarith [hγ.2])

private lemma norm_smul_sub_smul_le (c₁ c₂ : ℝ) (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖c₁ • A₁ - c₂ • A₂‖ ≤ |c₁ - c₂| * ‖A₁‖ + |c₂| * ‖A₁ - A₂‖ := by
  have hid : c₁ • A₁ - c₂ • A₂ = (c₁ - c₂) • A₁ + c₂ • (A₁ - A₂) := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hid]
  calc ‖(c₁ - c₂) • A₁ + c₂ • (A₁ - A₂)‖
      ≤ ‖(c₁ - c₂) • A₁‖ + ‖c₂ • (A₁ - A₂)‖ := norm_add_le _ _
    _ = |c₁ - c₂| * ‖A₁‖ + |c₂| * ‖A₁ - A₂‖ := by simp [norm_smul]

private lemma norm_affine_sub_affine_le (p₁ p₂ q₁ q₂ : ℝ) (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖(p₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - q₁ • Z₁) - (p₂ • 1 - q₂ • Z₂)‖ ≤
      |p₁ - p₂| + |q₁ - q₂| * ‖Z₁‖ + |q₂| * ‖Z₁ - Z₂‖ := by
  have hid : (p₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - q₁ • Z₁) - (p₂ • 1 - q₂ • Z₂) =
      (p₁ - p₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - (q₁ • Z₁ - q₂ • Z₂) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hid]
  have h1 : ‖(p₁ - p₂) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ |p₁ - p₂| := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [Matrix.l2_opNorm_one_le (n := Fin d) (𝕜 := ℝ), abs_nonneg (p₁ - p₂)]
  linarith [norm_sub_le ((p₁ - p₂) • (1 : Matrix (Fin d) (Fin d) ℝ)) (q₁ • Z₁ - q₂ • Z₂),
    norm_smul_sub_smul_le q₁ q₂ Z₁ Z₂]

/-- **Explicit Lipschitz bound on `expectedBlockStep` (`\eqref{equ:M_bound}`,
`appendix.tex:654–658`)**: for `α₂, β₁ ∈ [0, 1]`, `0 ≤ γ₁, γ₂ ≤ 1 / √γ_S`, and `‖Z₁‖ ≤ 1`,
`‖expectedBlockStep α₁ β₁ γ₁ Z₁ - expectedBlockStep α₂ β₂ γ₂ Z₂‖ ≤
  (6 + 2 / Real.sqrt γ_S) * (|α₁ - α₂| + |β₁ - β₂| + |γ₁ - γ₂| + ‖Z₁ - Z₂‖)`. -/
theorem norm_expectedBlockStep_sub_le {γ_S α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1) (hβ₁ : 0 ≤ β₁ ∧ β₁ ≤ 1)
    (hγ₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1 / Real.sqrt γ_S) (hγ₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1 / Real.sqrt γ_S)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} (hZ₁ : ‖Z₁‖ ≤ 1) :
    ‖expectedBlockStep α₁ β₁ γ₁ Z₁ - expectedBlockStep α₂ β₂ γ₂ Z₂‖ ≤
      (6 + 2 / Real.sqrt γ_S) * (|α₁ - α₂| + |β₁ - β₂| + |γ₁ - γ₂| + ‖Z₁ - Z₂‖) := by
  set G : ℝ := 1 / Real.sqrt γ_S
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have h1α₂ : 0 ≤ 1 - α₂ := sub_nonneg.mpr hα₂.2
  have h1β₁ : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁.2
  have h1Z₁ : ‖1 - Z₁‖ ≤ 2 := by
    linarith [norm_sub_le (1 : Matrix (Fin d) (Fin d) ℝ) Z₁,
      Matrix.l2_opNorm_one_le (n := Fin d) (𝕜 := ℝ)]
  have hZ_diff : ‖(1 - Z₁) - (1 - Z₂)‖ = ‖Z₁ - Z₂‖ := by
    rw [show (1 - Z₁) - (1 - Z₂) = -(Z₁ - Z₂) by abel, norm_neg]
  have hdiff :
      expectedBlockStep α₁ β₁ γ₁ Z₁ - expectedBlockStep α₂ β₂ γ₂ Z₂ =
        Matrix.fromBlocks
          ((1 - α₁) • (1 - Z₁) - (1 - α₂) • (1 - Z₂))
          (α₁ • (1 - Z₁) - α₂ • (1 - Z₂))
          ((((1 - α₁) * (1 - β₁)) • (1 : Matrix (Fin d) (Fin d) ℝ) - ((1 - α₁) * γ₁) • Z₁) -
            (((1 - α₂) * (1 - β₂)) • 1 - ((1 - α₂) * γ₂) • Z₂))
          (((β₁ + α₁ * (1 - β₁)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α₁ * γ₁) • Z₁) -
            ((β₂ + α₂ * (1 - β₂)) • 1 - (α₂ * γ₂) • Z₂)) := by
    ext (i | i) (j | j) <;>
      simp [expectedBlockStep_def, sketchBlockStep_def, Matrix.fromBlocks]
    ring
  have hscal_ab : |(1 - α₁) * (1 - β₁) - (1 - α₂) * (1 - β₂)| ≤ |α₁ - α₂| + |β₁ - β₂| := by
    rw [show (1 - α₁) * (1 - β₁) - (1 - α₂) * (1 - β₂) =
        -(α₁ - α₂) * (1 - β₁) - (1 - α₂) * (β₁ - β₂) by ring]
    have h1 := abs_sub (-(α₁ - α₂) * (1 - β₁)) ((1 - α₂) * (β₁ - β₂))
    rw [abs_mul, abs_neg, abs_of_nonneg h1β₁, abs_mul, abs_of_nonneg h1α₂] at h1
    nlinarith [abs_nonneg (α₁ - α₂), abs_nonneg (β₁ - β₂)]
  have hscal_ba : |(β₁ + α₁ * (1 - β₁)) - (β₂ + α₂ * (1 - β₂))| ≤ |α₁ - α₂| + |β₁ - β₂| := by
    rw [show (β₁ + α₁ * (1 - β₁)) - (β₂ + α₂ * (1 - β₂)) =
        -((1 - α₁) * (1 - β₁) - (1 - α₂) * (1 - β₂)) by ring, abs_neg]
    exact hscal_ab
  have h11 : ‖(1 - α₁) • (1 - Z₁) - (1 - α₂) • (1 - Z₂)‖ ≤
      2 * |α₁ - α₂| + (1 - α₂) * ‖Z₁ - Z₂‖ := by
    have h := norm_smul_sub_smul_le (1 - α₁) (1 - α₂) (1 - Z₁) (1 - Z₂)
    rw [show (1 - α₁) - (1 - α₂) = -(α₁ - α₂) by ring, abs_neg, abs_of_nonneg h1α₂, hZ_diff] at h
    nlinarith [abs_nonneg (α₁ - α₂)]
  have h12 : ‖α₁ • (1 - Z₁) - α₂ • (1 - Z₂)‖ ≤ 2 * |α₁ - α₂| + α₂ * ‖Z₁ - Z₂‖ := by
    have h := norm_smul_sub_smul_le α₁ α₂ (1 - Z₁) (1 - Z₂)
    rw [abs_of_nonneg hα₂.1, hZ_diff] at h
    nlinarith [abs_nonneg (α₁ - α₂)]
  have hq21 : |(1 - α₁) * γ₁ - (1 - α₂) * γ₂| ≤ G * |α₁ - α₂| + (1 - α₂) * |γ₁ - γ₂| := by
    rw [show (1 - α₁) * γ₁ - (1 - α₂) * γ₂ = -(α₁ - α₂) * γ₁ + (1 - α₂) * (γ₁ - γ₂) by ring]
    have h := abs_add_le (-(α₁ - α₂) * γ₁) ((1 - α₂) * (γ₁ - γ₂))
    rw [abs_mul, abs_neg, abs_of_nonneg hγ₁.1, abs_mul, abs_of_nonneg h1α₂] at h
    nlinarith [abs_nonneg (α₁ - α₂), hγ₁.2]
  have hq22 : |α₁ * γ₁ - α₂ * γ₂| ≤ G * |α₁ - α₂| + α₂ * |γ₁ - γ₂| := by
    rw [show α₁ * γ₁ - α₂ * γ₂ = (α₁ - α₂) * γ₁ + α₂ * (γ₁ - γ₂) by ring]
    have h := abs_add_le ((α₁ - α₂) * γ₁) (α₂ * (γ₁ - γ₂))
    rw [abs_mul, abs_of_nonneg hγ₁.1, abs_mul, abs_of_nonneg hα₂.1] at h
    nlinarith [abs_nonneg (α₁ - α₂), hγ₁.2]
  have h21 : ‖(((1 - α₁) * (1 - β₁)) • (1 : Matrix (Fin d) (Fin d) ℝ) - ((1 - α₁) * γ₁) • Z₁) -
      (((1 - α₂) * (1 - β₂)) • 1 - ((1 - α₂) * γ₂) • Z₂)‖ ≤
      (1 + G) * |α₁ - α₂| + |β₁ - β₂| + (1 - α₂) * |γ₁ - γ₂| + (1 - α₂) * G * ‖Z₁ - Z₂‖ := by
    have h := norm_affine_sub_affine_le ((1 - α₁) * (1 - β₁)) ((1 - α₂) * (1 - β₂))
      ((1 - α₁) * γ₁) ((1 - α₂) * γ₂) Z₁ Z₂
    rw [abs_of_nonneg (mul_nonneg h1α₂ hγ₂.1)] at h
    have hq_mul : |(1 - α₁) * γ₁ - (1 - α₂) * γ₂| * ‖Z₁‖ ≤
        G * |α₁ - α₂| + (1 - α₂) * |γ₁ - γ₂| := by
      calc _ ≤ |(1 - α₁) * γ₁ - (1 - α₂) * γ₂| * 1 :=
            mul_le_mul_of_nonneg_left hZ₁ (abs_nonneg _)
        _ = |(1 - α₁) * γ₁ - (1 - α₂) * γ₂| := mul_one _
        _ ≤ _ := hq21
    have hq_z : (1 - α₂) * γ₂ * ‖Z₁ - Z₂‖ ≤ (1 - α₂) * G * ‖Z₁ - Z₂‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ₂.2 h1α₂) (norm_nonneg _)
    linarith
  have h22 : ‖((β₁ + α₁ * (1 - β₁)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α₁ * γ₁) • Z₁) -
      ((β₂ + α₂ * (1 - β₂)) • 1 - (α₂ * γ₂) • Z₂)‖ ≤
      (1 + G) * |α₁ - α₂| + |β₁ - β₂| + α₂ * |γ₁ - γ₂| + α₂ * G * ‖Z₁ - Z₂‖ := by
    have h := norm_affine_sub_affine_le (β₁ + α₁ * (1 - β₁)) (β₂ + α₂ * (1 - β₂))
      (α₁ * γ₁) (α₂ * γ₂) Z₁ Z₂
    rw [abs_of_nonneg (mul_nonneg hα₂.1 hγ₂.1)] at h
    have hq_mul : |α₁ * γ₁ - α₂ * γ₂| * ‖Z₁‖ ≤ G * |α₁ - α₂| + α₂ * |γ₁ - γ₂| := by
      calc _ ≤ |α₁ * γ₁ - α₂ * γ₂| * 1 := mul_le_mul_of_nonneg_left hZ₁ (abs_nonneg _)
        _ = |α₁ * γ₁ - α₂ * γ₂| := mul_one _
        _ ≤ _ := hq22
    have hq_z : α₂ * γ₂ * ‖Z₁ - Z₂‖ ≤ α₂ * G * ‖Z₁ - Z₂‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ₂.2 hα₂.1) (norm_nonneg _)
    linarith
  rw [hdiff, show 6 + 2 / Real.sqrt γ_S = 6 + 2 * G by dsimp [G]; ring]
  have hfb := norm_fromBlocks_le
    ((1 - α₁) • (1 - Z₁) - (1 - α₂) • (1 - Z₂))
    (α₁ • (1 - Z₁) - α₂ • (1 - Z₂))
    ((((1 - α₁) * (1 - β₁)) • (1 : Matrix (Fin d) (Fin d) ℝ) - ((1 - α₁) * γ₁) • Z₁) -
      (((1 - α₂) * (1 - β₂)) • 1 - ((1 - α₂) * γ₂) • Z₂))
    (((β₁ + α₁ * (1 - β₁)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α₁ * γ₁) • Z₁) -
      ((β₂ + α₂ * (1 - β₂)) • 1 - (α₂ * γ₂) • Z₂))
  nlinarith [abs_nonneg (β₁ - β₂), abs_nonneg (γ₁ - γ₂), norm_nonneg (Z₁ - Z₂), hG]

/-- Telescoping matrix power difference bound (`appendix.tex:663`):
if `‖A‖ ≤ R`, `‖B‖ ≤ R` with `0 ≤ R` and `1 ≤ τ`, then
`‖A ^ τ - B ^ τ‖ ≤ τ * R ^ (τ - 1) * ‖A - B‖`. -/
theorem norm_pow_sub_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {R : ℝ} (hR : 0 ≤ R) (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R)
    {τ : ℕ} (hτ : 1 ≤ τ) :
    ‖A ^ τ - B ^ τ‖ ≤ (τ : ℝ) * R ^ (τ - 1) * ‖A - B‖ := by
  have hpow_le : ∀ k : ℕ, ‖A ^ k‖ ≤ R ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact Matrix.l2_opNorm_one_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (l2_opNorm_mul _ _).trans (mul_le_mul ih hA (norm_nonneg _) (pow_nonneg hR _))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hτ
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : A ^ (n + 2) - B ^ (n + 2) =
        A ^ (n + 1) * (A - B) + (A ^ (n + 1) - B ^ (n + 1)) * B := by
      rw [pow_succ A (n + 1), pow_succ B (n + 1), Matrix.mul_sub, Matrix.sub_mul,
        sub_add_sub_cancel]
    have h1 : ‖A ^ (n + 1) * (A - B)‖ ≤ R ^ (n + 1) * ‖A - B‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (hpow_le (n + 1)) (norm_nonneg _))
    have h2 : ‖(A ^ (n + 1) - B ^ (n + 1)) * B‖ ≤ ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * ‖A - B‖ := by
      calc ‖(A ^ (n + 1) - B ^ (n + 1)) * B‖
          ≤ ‖A ^ (n + 1) - B ^ (n + 1)‖ * ‖B‖ := l2_opNorm_mul _ _
        _ ≤ (((n + 1 : ℕ) : ℝ) * R ^ n * ‖A - B‖) * R :=
            mul_le_mul (by simpa only [Nat.add_sub_cancel] using ih (by omega)) hB (norm_nonneg _)
              (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * ‖A - B‖ := by rw [pow_succ]; ring
    have hsum : ‖A ^ (n + 2) - B ^ (n + 2)‖ ≤
        R ^ (n + 1) * ‖A - B‖ + ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * ‖A - B‖ :=
      hsplit ▸ (norm_add_le _ _).trans (add_le_add h1 h2)
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      hsum.trans_eq (by push_cast; ring)

/-- **Block-power perturbation bound (`\eqref{equ:103}`, `appendix.tex:672`)**. -/
theorem norm_expectedBlockStep_pow_sub_le {γ_S α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1)
    (hβ₁ : 0 ≤ β₁ ∧ β₁ ≤ 1) (hβ₂ : 0 ≤ β₂ ∧ β₂ ≤ 1)
    (hγ₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1 / Real.sqrt γ_S) (hγ₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1 / Real.sqrt γ_S)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ}
    (hZ₁ : ‖Z₁‖ ≤ 1) (h1Z₁ : ‖1 - Z₁‖ ≤ 1) (hZ₂ : ‖Z₂‖ ≤ 1) (h1Z₂ : ‖1 - Z₂‖ ≤ 1)
    {τ : ℕ} (hτ : 1 ≤ τ) :
    ‖(expectedBlockStep α₁ β₁ γ₁ Z₁) ^ τ - (expectedBlockStep α₂ β₂ γ₂ Z₂) ^ τ‖ ≤
      (τ : ℝ) * (2 + 1 / Real.sqrt γ_S) ^ (τ - 1) *
        ‖expectedBlockStep α₁ β₁ γ₁ Z₁ - expectedBlockStep α₂ β₂ γ₂ Z₂‖ :=
  norm_pow_sub_pow_le (by positivity)
    (norm_expectedBlockStep_le hα₁ hβ₁ hγ₁ hZ₁ h1Z₁)
    (norm_expectedBlockStep_le hα₂ hβ₂ hγ₂ hZ₂ h1Z₂) hτ

/-- **Expected marginal operator perturbation bound (`\eqref{equ:103}`, `\eqref{equ:K_t-Kstar}`,
`appendix.tex:672–680`)**. -/
theorem norm_expectedMarginalOp_sub_le {γ_S α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1)
    (hβ₁ : 0 ≤ β₁ ∧ β₁ ≤ 1) (hβ₂ : 0 ≤ β₂ ∧ β₂ ≤ 1)
    (hγ₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1 / Real.sqrt γ_S) (hγ₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1 / Real.sqrt γ_S)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ}
    (hZ₁ : ‖Z₁‖ ≤ 1) (h1Z₁ : ‖1 - Z₁‖ ≤ 1) (hZ₂ : ‖Z₂‖ ≤ 1) (h1Z₂ : ‖1 - Z₂‖ ≤ 1)
    (τ : ℕ) :
    ‖expectedMarginalOp α₁ β₁ γ₁ Z₁ τ - expectedMarginalOp α₂ β₂ γ₂ Z₂ τ‖ ≤
      Real.sqrt 2 * (τ : ℝ) * (2 + 1 / Real.sqrt γ_S) ^ (τ - 1) *
        ‖expectedBlockStep α₁ β₁ γ₁ Z₁ - expectedBlockStep α₂ β₂ γ₂ Z₂‖ := by
  rcases Nat.eq_zero_or_pos τ with rfl | hτ_pos
  · simp
  · have hdiff :
        expectedMarginalOp α₁ β₁ γ₁ Z₁ τ - expectedMarginalOp α₂ β₂ γ₂ Z₂ τ =
          ((expectedBlockStep α₁ β₁ γ₁ Z₁) ^ τ - (expectedBlockStep α₂ β₂ γ₂ Z₂) ^ τ).toBlocks₁₁ +
            ((expectedBlockStep α₁ β₁ γ₁ Z₁) ^ τ -
              (expectedBlockStep α₂ β₂ γ₂ Z₂) ^ τ).toBlocks₁₂ := by
      ext i j
      simp only [expectedMarginalOp_def, expectedBlockStep_def, Matrix.sub_apply, Matrix.add_apply,
        toBlocks₁₁, toBlocks₁₂, Matrix.of_apply]
      ring
    rw [hdiff]
    calc ‖((expectedBlockStep α₁ β₁ γ₁ Z₁) ^ τ - (expectedBlockStep α₂ β₂ γ₂ Z₂) ^ τ).toBlocks₁₁ +
            ((expectedBlockStep α₁ β₁ γ₁ Z₁) ^ τ -
              (expectedBlockStep α₂ β₂ γ₂ Z₂) ^ τ).toBlocks₁₂‖
        ≤ Real.sqrt 2 *
            ‖(expectedBlockStep α₁ β₁ γ₁ Z₁) ^ τ - (expectedBlockStep α₂ β₂ γ₂ Z₂) ^ τ‖ :=
          norm_toBlocks₁₁_add_toBlocks₁₂_le _
      _ ≤ Real.sqrt 2 *
            ((τ : ℝ) * (2 + 1 / Real.sqrt γ_S) ^ (τ - 1) *
              ‖expectedBlockStep α₁ β₁ γ₁ Z₁ - expectedBlockStep α₂ β₂ γ₂ Z₂‖) :=
          mul_le_mul_of_nonneg_left
            (norm_expectedBlockStep_pow_sub_le hα₁ hα₂ hβ₁ hβ₂ hγ₁ hγ₂ hZ₁ h1Z₁ hZ₂ h1Z₂ hτ_pos)
            (by positivity)
      _ = Real.sqrt 2 * (τ : ℝ) * (2 + 1 / Real.sqrt γ_S) ^ (τ - 1) *
            ‖expectedBlockStep α₁ β₁ γ₁ Z₁ - expectedBlockStep α₂ β₂ γ₂ Z₂‖ := by ring

end UniformAndPerturbationBounds

end Papers.arxiv_2604_23436
