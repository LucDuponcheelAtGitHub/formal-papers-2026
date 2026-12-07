module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Calculations for a
   general maximum principle: 1993 notes on the normalized parabolic $p$-Laplacian",
   arXiv:2609.13209, https://arxiv.org/abs/2609.13209. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13209.BochnerIdentity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Coercivity Bound, Parabolic Bochner Inequality, and Non-Vacuity

This module formalizes the concluding inequalities of Parts II and III of Garofalo's 1993 notes
(`garofalo-1993-notes-scan.pdf`, PDF p. 10 and p. 4, reading p. 6 and p. 10), establishes a
non-vacuous solution witness for the normalized parabolic $p$-Laplacian ($p = 3$ on
$\mathbb{R}^2$), and provides a machine-checked counterexample to the intermediate bracket
coefficient slip on PDF p. 10.

## Main declarations

* `Papers.arxiv_2609_13209.trace_diffusionOp_comp_hessianOperator_sq_eq`: the trace formula
  $\mathrm{tr}(A(\Phi, v) \circ H^2) = 2\Phi''(\|v\|^2)\|Hv\|^2 +
  \Phi'(\|v\|^2)\mathrm{tr}(H^2)$ for any symmetric operator $H$.
* `Papers.arxiv_2609_13209.norm_sq_mul_trace_sq_ge`: Cauchy--Schwarz inequality
  $\|v\|^2 \mathrm{tr}(H^2) \ge \|Hv\|^2$ for symmetric endomorphisms $H$.
* `Papers.arxiv_2609_13209.trace_diffusionOp_comp_hessianOperator_sq_ge_norm_sq`: coercivity
  bound $\mathrm{tr}(A(\Phi, v) \circ H^2) \ge \frac{\Lambda(\|v\|^2)}{\|v\|^2}\|Hv\|^2$ when
  $\Phi'(\|v\|^2) \ge 0$ and $v \ne 0$.
* `Papers.arxiv_2609_13209.trace_diffusionOp_comp_hessianOperator_sq_ge_gradient_functional`:
  the sharp Cauchy--Schwarz lower bound
  $$\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) \ge
  \frac{\|\nabla P + 2f(u)\nabla u\|^2}{4\|\nabla u\|^2 \Lambda(\|\nabla u\|^2)} =
  \frac{f(u)^2}{\Lambda(\|\nabla u\|^2)} +
  \frac{\|\nabla P\|^2}{4\|\nabla u\|^2 \Lambda(\|\nabla u\|^2)} +
  \frac{f(u)}{\|\nabla u\|^2 \Lambda(\|\nabla u\|^2)}\langle \nabla u, \nabla P\rangle.$$
* `Papers.arxiv_2609_13209.bochner_parabolic_inequality_of_stationary`: the main parabolic
  Bochner inequality $-P_t + \mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P) =
  2\big(\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) - \frac{f(u)^2}{\Lambda(\|\nabla u\|^2)}\big)
  \ge 0$ at stationary points $\nabla P = 0$, $P_t = 0$ (PDF p. 10 and p. 4).
* `Papers.arxiv_2609_13209.normalizedPLaplacian3_planar_nonvacuity`: joint non-vacuity witness
  for the normalized parabolic $3$-Laplacian on $\mathbb{R}^2$.
* `Papers.arxiv_2609_13209.erratum_p10_cross_term_counterexample`: genuine-carrier
  counterexample to the intermediate bracket $+2f\langle Du, DP\rangle$ on PDF p. 10.

## Source correspondence

* `garofalo-1993-notes-scan.pdf`, Part II conclusion (PDF p. 10,
  reading p. 6) and Part III conclusion (PDF p. 4, reading p. 10):
  `trace_diffusionOp_comp_hessianOperator_sq_ge_gradient_functional`,
  `bochner_parabolic_inequality_of_stationary`.

## Formalization Notes

* On `garofalo-1993-notes-scan.pdf`, PDF p. 10 (reading p. 6), the intermediate bracket in
  $a_{ij}u_{ki}u_{kj} \ge \frac{1}{4|Du|^2\Lambda}[|DP|^2 + 4f^2|Du|^2 + 2f\langle Du, DP\rangle]$
  has coefficient $2f$ instead of $4f$ on $\langle Du, DP\rangle$ (before specializing to $DP = 0$);
  see `erratum_p10_cross_term_counterexample` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open InnerProductSpace Laplacian TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2609_13209

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma trace_smulRight_innerSL_comp_sq (v : E) {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) :
    LinearMap.trace ℝ E (((innerSL ℝ v).smulRight v).toLinearMap ∘ₗ (H ∘ₗ H)) = ‖H v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, inner_smul_right]
  have hsum : ∑ i, ⟪v, H (H (b i))⟫_ℝ * ⟪b i, v⟫_ℝ =
      ⟪H (H (∑ i, ⟪b i, v⟫_ℝ • b i)), v⟫_ℝ := by
    rw [map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    ring
  have hv : ∑ i, ⟪b i, v⟫_ℝ • b i = v := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr v
  rw [hsum, hv, hH (H v) v, real_inner_self_eq_norm_sq]

/-- Trace formula
$\mathrm{tr}(A(\Phi, v) \circ H^2) = 2\Phi''(\|v\|^2)\|Hv\|^2 + \Phi'(\|v\|^2)\mathrm{tr}(H^2)$
for any symmetric endomorphism $H$. -/
theorem trace_diffusionOp_comp_hessianOperator_sq_eq (Φ : ℝ → ℝ) (v : E)
    {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) :
    LinearMap.trace ℝ E ((diffusionOp Φ v).toLinearMap ∘ₗ (H ∘ₗ H)) =
      2 * deriv (deriv Φ) (‖v‖ ^ 2) * ‖H v‖ ^ 2 +
        deriv Φ (‖v‖ ^ 2) * LinearMap.trace ℝ E (H ∘ₗ H) := by
  have hop : (diffusionOp Φ v).toLinearMap ∘ₗ (H ∘ₗ H) =
      (2 * deriv (deriv Φ) (‖v‖ ^ 2)) •
        (((innerSL ℝ v).smulRight v).toLinearMap ∘ₗ (H ∘ₗ H)) +
      (deriv Φ (‖v‖ ^ 2)) • (H ∘ₗ H) := by
    ext w
    simp [diffusionOp_apply, smul_smul]
  rw [hop, map_add, map_smul, map_smul, trace_smulRight_innerSL_comp_sq v hH]
  simp only [smul_eq_mul]

/-- Hilbert--Schmidt Cauchy--Schwarz inequality $\|v\|^2 \mathrm{tr}(H^2) \ge \|Hv\|^2$ for any
symmetric endomorphism $H$ on a finite-dimensional real inner product space. -/
theorem norm_sq_mul_trace_sq_ge (v : E) {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) :
    ‖H v‖ ^ 2 ≤ ‖v‖ ^ 2 * LinearMap.trace ℝ E (H ∘ₗ H) := by
  let b := stdOrthonormalBasis ℝ E
  have hHv_norm : ‖H v‖ ^ 2 = ∑ i, ⟪H v, b i⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hv : H v = ∑ i, ⟪b i, H v⟫_ℝ • b i := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr (H v)).symm
    have h1 : ⟪H v, H v⟫_ℝ = ⟪∑ i, ⟪b i, H v⟫_ℝ • b i, H v⟫_ℝ := by rw [← hv]
    rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b i) (H v), sq]
  have htr_norm : LinearMap.trace ℝ E (H ∘ₗ H) = ∑ i, ‖H (b i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.coe_comp,
      Function.comp_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : ⟪H (H (b i)), b i⟫_ℝ = ⟪H (b i), H (b i)⟫_ℝ := hH (H (b i)) (b i)
    rw [← real_inner_comm (b i) (H (H (b i))), hs, real_inner_self_eq_norm_sq]
  rw [hHv_norm, htr_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsymm : ⟪H v, b i⟫_ℝ = ⟪v, H (b i)⟫_ℝ := hH v (b i)
  have hcs : |⟪v, H (b i)⟫_ℝ| ≤ ‖v‖ * ‖H (b i)‖ := abs_real_inner_le_norm v (H (b i))
  calc
    ⟪H v, b i⟫_ℝ ^ 2 = |⟪v, H (b i)⟫_ℝ| ^ 2 := by rw [hsymm, sq_abs]
    _ ≤ (‖v‖ * ‖H (b i)‖) ^ 2 := by gcongr
    _ = ‖v‖ ^ 2 * ‖H (b i)‖ ^ 2 := by ring

/-- Spectral coercivity bound
$\mathrm{tr}(A(\Phi, v) \circ H^2) \ge \frac{\Lambda(\|v\|^2)}{\|v\|^2}\|Hv\|^2$ whenever
$\Phi'(\|v\|^2) \ge 0$ and $v \ne 0$. -/
theorem trace_diffusionOp_comp_hessianOperator_sq_ge_norm_sq {Φ : ℝ → ℝ} {v : E}
    (hv : v ≠ 0) (hΦ' : 0 ≤ deriv Φ (‖v‖ ^ 2)) {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) :
    (structureFn Φ (‖v‖ ^ 2) / ‖v‖ ^ 2) * ‖H v‖ ^ 2 ≤
      LinearMap.trace ℝ E ((diffusionOp Φ v).toLinearMap ∘ₗ (H ∘ₗ H)) := by
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hcs := norm_sq_mul_trace_sq_ge v hH
  rw [trace_diffusionOp_comp_hessianOperator_sq_eq Φ v hH]
  have hmul : ‖v‖ ^ 2 * ((structureFn Φ (‖v‖ ^ 2) / ‖v‖ ^ 2) * ‖H v‖ ^ 2) ≤
      ‖v‖ ^ 2 * (2 * deriv (deriv Φ) (‖v‖ ^ 2) * ‖H v‖ ^ 2 +
        deriv Φ (‖v‖ ^ 2) * LinearMap.trace ℝ E (H ∘ₗ H)) := by
    have hlhs : ‖v‖ ^ 2 * ((structureFn Φ (‖v‖ ^ 2) / ‖v‖ ^ 2) * ‖H v‖ ^ 2) =
        (2 * ‖v‖ ^ 2 * deriv (deriv Φ) (‖v‖ ^ 2)) * ‖H v‖ ^ 2 +
          deriv Φ (‖v‖ ^ 2) * ‖H v‖ ^ 2 := by
      rw [structureFn_def]
      field_simp [hv2.ne']
    have hrhs : ‖v‖ ^ 2 * (2 * deriv (deriv Φ) (‖v‖ ^ 2) * ‖H v‖ ^ 2 +
        deriv Φ (‖v‖ ^ 2) * LinearMap.trace ℝ E (H ∘ₗ H)) =
        (2 * ‖v‖ ^ 2 * deriv (deriv Φ) (‖v‖ ^ 2)) * ‖H v‖ ^ 2 +
          deriv Φ (‖v‖ ^ 2) * (‖v‖ ^ 2 * LinearMap.trace ℝ E (H ∘ₗ H)) := by
      ring
    rw [hlhs, hrhs]
    gcongr
  exact le_of_mul_le_mul_left hmul hv2

/-- **Concluding coercivity bound of Part II** (`garofalo-1993-notes-scan.pdf`, PDF p. 10,
reading p. 6, with corrected cross-term $4f\langle \nabla u, \nabla P\rangle$):
$$\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) \ge
\frac{\|\nabla P + 2f(u)\nabla u\|^2}{4\|\nabla u\|^2 \Lambda(\|\nabla u\|^2)} =
\frac{f(u)^2}{\Lambda(\|\nabla u\|^2)} +
\frac{\|\nabla P\|^2}{4\|\nabla u\|^2 \Lambda(\|\nabla u\|^2)} +
\frac{f(u)}{\|\nabla u\|^2 \Lambda(\|\nabla u\|^2)}\langle \nabla u, \nabla P\rangle.$$ -/
theorem trace_diffusionOp_comp_hessianOperator_sq_ge_gradient_functional
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (u t) x)
    (hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hgrad : ∇ (u t) x ≠ 0)
    (hΦ' : 0 ≤ deriv Φ (‖∇ (u t) x‖ ^ 2))
    (hΛ : 0 < structureFn Φ (‖∇ (u t) x‖ ^ 2)) :
    f (u t x) ^ 2 / structureFn Φ (‖∇ (u t) x‖ ^ 2) +
        ‖∇ (auxiliaryFunctional ψ F u t) x‖ ^ 2 /
          (4 * ‖∇ (u t) x‖ ^ 2 * structureFn Φ (‖∇ (u t) x‖ ^ 2)) +
        (f (u t x) / (‖∇ (u t) x‖ ^ 2 * structureFn Φ (‖∇ (u t) x‖ ^ 2))) *
          ⟪∇ (u t) x, ∇ (auxiliaryFunctional ψ F u t) x⟫_ℝ ≤
      LinearMap.trace ℝ E
        ((diffusionOp Φ (∇ (u t) x)).toLinearMap ∘ₗ
          ((hessianOperator (u t) x).toLinearMap ∘ₗ (hessianOperator (u t) x).toLinearMap)) := by
  let v₀ : E := ∇ (u t) x
  let H : E →L[ℝ] E := hessianOperator (u t) x
  let Λ₀ : ℝ := structureFn Φ (‖v₀‖ ^ 2)
  let f₀ : ℝ := f (u t x)
  let DP : E := ∇ (auxiliaryFunctional ψ F u t) x
  have hH_symm : H.toLinearMap.IsSymmetric := by
    intro w₁ w₂
    simp only [ContinuousLinearMap.coe_coe, H]
    rw [← real_inner_comm w₁ _, inner_hessianOperator_left, inner_hessianOperator_left]
    exact (hu.isSymmSndFDerivAt (by norm_num)).eq w₁ w₂
  have hcoerc := trace_diffusionOp_comp_hessianOperator_sq_ge_norm_sq hgrad hΦ' hH_symm
  have hDP_eq : DP + (2 * f₀) • v₀ = (2 * Λ₀) • H v₀ := by
    have hgradP := gradient_auxiliaryFunctional hu hψ hF
    change DP = (2 * Λ₀) • H v₀ - (2 * f₀) • v₀ at hgradP
    rw [hgradP, sub_add_cancel]
  have hnorm_id : ‖DP‖ ^ 2 + 4 * f₀ ^ 2 * ‖v₀‖ ^ 2 + 4 * f₀ * ⟪v₀, DP⟫_ℝ =
      4 * Λ₀ ^ 2 * ‖H v₀‖ ^ 2 := by
    have h1 : ‖DP + (2 * f₀) • v₀‖ ^ 2 = ‖(2 * Λ₀) • H v₀‖ ^ 2 := congrArg (‖·‖ ^ 2) hDP_eq
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_right, ← real_inner_comm DP v₀] at h1
    linarith
  have hv2 : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  have hΛ0 : Λ₀ ≠ 0 := hΛ.ne'
  have h4vΛ : 4 * ‖v₀‖ ^ 2 * Λ₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hv2) hΛ0
  have hid_alg : f₀ ^ 2 / Λ₀ + ‖DP‖ ^ 2 / (4 * ‖v₀‖ ^ 2 * Λ₀) +
      (f₀ / (‖v₀‖ ^ 2 * Λ₀)) * ⟪v₀, DP⟫_ℝ = (Λ₀ / ‖v₀‖ ^ 2) * ‖H v₀‖ ^ 2 := by
    have hinv : ‖v₀‖ ^ 2 * ‖v₀‖⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgrad), one_pow]
    calc
      f₀ ^ 2 / Λ₀ + ‖DP‖ ^ 2 / (4 * ‖v₀‖ ^ 2 * Λ₀) +
          (f₀ / (‖v₀‖ ^ 2 * Λ₀)) * ⟪v₀, DP⟫_ℝ
        = (‖DP‖ ^ 2 + 4 * f₀ ^ 2 * ‖v₀‖ ^ 2 + 4 * f₀ * ⟪v₀, DP⟫_ℝ) /
            (4 * ‖v₀‖ ^ 2 * Λ₀) := by
            field_simp [h4vΛ, hv2, hΛ0]
            linear_combination -4 * f₀ ^ 2 * hinv
      _ = (4 * Λ₀ ^ 2 * ‖H v₀‖ ^ 2) / (4 * ‖v₀‖ ^ 2 * Λ₀) := by rw [hnorm_id]
      _ = (Λ₀ / ‖v₀‖ ^ 2) * ‖H v₀‖ ^ 2 := by
            field_simp [h4vΛ, hv2, hΛ0]
  change f₀ ^ 2 / Λ₀ + ‖DP‖ ^ 2 / (4 * ‖v₀‖ ^ 2 * Λ₀) +
      (f₀ / (‖v₀‖ ^ 2 * Λ₀)) * ⟪v₀, DP⟫_ℝ ≤ _
  rw [hid_alg]
  exact hcoerc

/-- **Main Parabolic Bochner Inequality** (`garofalo-1993-notes-scan.pdf`, PDF p. 10 and p. 4,
reading p. 6 and p. 10): at any space-time point where $\nabla P = 0$, $P_t = 0$,
$\nabla u \ne 0$, $\Phi'(\|\nabla u\|^2) > 0$, and $\Lambda(\|\nabla u\|^2) > 0$, a smooth
solution of the quasilinear parabolic equation satisfies
$$-P_t + \mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P) =
2\left(\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) - \frac{f(u)^2}{\Lambda(\|\nabla u\|^2)}\right)
\ge 0.$$ -/
theorem bochner_parabolic_inequality_of_stationary
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 3 (u t) x)
    (hΦ : ContDiffAt ℝ 3 Φ (‖∇ (u t) x‖ ^ 2))
    (hf : DifferentiableAt ℝ f (u t x))
    (hψ_eq : ∀ᶠ s in 𝓝 (‖∇ (u t) x‖ ^ 2), HasDerivAt ψ (structureFn Φ s) s)
    (hF_eq : ∀ᶠ r in 𝓝 (u t x), HasDerivAt F (f r) r)
    (hut_t : DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hgradt : HasDerivAt (fun τ ↦ ∇ (u τ) x) (∇ (timeDeriv u t) x) t)
    (hut : ContDiffAt ℝ 2 (timeDeriv u t) x)
    (hpde_nhds : ∀ᶠ y in 𝓝 x,
      quasilinearParabolicLHS Φ (u t) y =
        f (u t y) + deriv Φ (‖∇ (u t) y‖ ^ 2) * timeDeriv u t y)
    (hDP : ∇ (auxiliaryFunctional ψ F u t) x = 0)
    (hPt : timeDeriv (auxiliaryFunctional ψ F u) t x = 0)
    (hgrad : ∇ (u t) x ≠ 0)
    (hΦ' : 0 < deriv Φ (‖∇ (u t) x‖ ^ 2))
    (hΛ : 0 < structureFn Φ (‖∇ (u t) x‖ ^ 2)) :
    0 ≤ -timeDeriv (auxiliaryFunctional ψ F u) t x +
      bochnerDivTerm Φ ψ F u t x := by
  have hu2 : ContDiffAt ℝ 2 (u t) x := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hψ : HasDerivAt ψ (structureFn Φ (‖∇ (u t) x‖ ^ 2)) (‖∇ (u t) x‖ ^ 2) :=
    hψ_eq.self_of_nhds
  have hF : HasDerivAt F (f (u t x)) (u t x) := hF_eq.self_of_nhds
  have hid := bochnerDivTerm_eq_of_stationary hu hΦ hf hψ_eq hF_eq hut_t hgradt hut
    hpde_nhds hDP hPt hΦ'.ne' hΛ.ne'
  have hcoerc := trace_diffusionOp_comp_hessianOperator_sq_ge_gradient_functional
    hu2 hψ hF hgrad hΦ'.le hΛ
  rw [hDP, norm_zero, inner_zero_right] at hcoerc
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, mul_zero] at hcoerc
  rw [hPt, hid]
  linarith

end Coercivity

/-! ### Non-vacuity witness and erratum counterexample -/

section WitnessAndErratum

/-- **Non-vacuity witness** (`EuclideanSpace ℝ (Fin 2)`, normalized parabolic $3$-Laplacian with
$f = 0$, $\Phi_3(s) = \frac{2}{3} s^{3/2}$, $\psi_3(s) = \frac{4}{3} s^{3/2}$, and steady linear
profile $u(t, x) = x_0$): all 14 hypotheses of `bochner_parabolic_inequality_of_stationary`
(smoothness, calibration $\psi' = \Lambda$, $F' = f$, PDE, stationarity $\nabla P(0, 0) = 0$ and
$P_t(0, 0) = 0$, and non-degeneracy $\nabla u(0, 0) = e_0 \ne 0$, $\Phi_3'(1) = 1 > 0$,
$\Lambda_3(1) = 2 > 0$) hold jointly at $(t, x) = (0, 0)$, yielding the inequality. -/
theorem normalizedPLaplacian3_planar_nonvacuity :
    let E := EuclideanSpace ℝ (Fin 2)
    let Φ : ℝ → ℝ := pLaplacianPotential 3
    let ψ : ℝ → ℝ := fun s ↦ (4 / 3 : ℝ) * s ^ ((3 : ℝ) / 2)
    let f : ℝ → ℝ := fun _ ↦ 0
    let F : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → E → ℝ := fun _ x ↦ x 0
    let x₀ : E := 0
    (ContDiffAt ℝ 3 (u 0) x₀) ∧
    (ContDiffAt ℝ 3 Φ (‖∇ (u 0) x₀‖ ^ 2)) ∧
    (DifferentiableAt ℝ f (u 0 x₀)) ∧
    (∀ᶠ s in 𝓝 (‖∇ (u 0) x₀‖ ^ 2), HasDerivAt ψ (structureFn Φ s) s) ∧
    (∀ᶠ r in 𝓝 (u 0 x₀), HasDerivAt F (f r) r) ∧
    (DifferentiableAt ℝ (fun τ ↦ u τ x₀) 0) ∧
    (HasDerivAt (fun τ ↦ ∇ (u τ) x₀) (∇ (timeDeriv u 0) x₀) 0) ∧
    (ContDiffAt ℝ 2 (timeDeriv u 0) x₀) ∧
    (∀ᶠ y in 𝓝 x₀,
      quasilinearParabolicLHS Φ (u 0) y =
        f (u 0 y) + deriv Φ (‖∇ (u 0) y‖ ^ 2) * timeDeriv u 0 y) ∧
    (∇ (auxiliaryFunctional ψ F u 0) x₀ = 0) ∧
    (timeDeriv (auxiliaryFunctional ψ F u) 0 x₀ = 0) ∧
    (∇ (u 0) x₀ ≠ 0) ∧
    (0 < deriv Φ (‖∇ (u 0) x₀‖ ^ 2)) ∧
    (0 < structureFn Φ (‖∇ (u 0) x₀‖ ^ 2)) ∧
    (0 ≤ -timeDeriv (auxiliaryFunctional ψ F u) 0 x₀ +
      bochnerDivTerm Φ ψ F u 0 x₀) := by
  intro E Φ ψ f F u x₀
  have hu_inner : ∀ t : ℝ, u t = fun z : E ↦ ⟪EuclideanSpace.single (0 : Fin 2) 1, z⟫_ℝ := by
    intro t
    ext z
    simp [u, EuclideanSpace.inner_single_left]
  have hlin : ∀ t : ℝ, ∇ (u t) = fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1 := by
    intro t
    refine funext fun y ↦ ?_
    have hgrad : HasGradientAt (u t) (EuclideanSpace.single (0 : Fin 2) 1) y := by
      rw [hasGradientAt_iff_hasFDerivAt, hu_inner t]
      exact (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 1)).hasFDerivAt
    exact hgrad.gradient
  have hnorm : ∀ t y, ‖∇ (u t) y‖ ^ 2 = 1 := by
    intro t y
    rw [hlin t, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  have hu : ContDiffAt ℝ 3 (u 0) x₀ := by
    rw [hu_inner 0]
    exact (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) 1)).contDiff.contDiffAt
  have hΦ : ContDiffAt ℝ 3 Φ (‖∇ (u 0) x₀‖ ^ 2) := by
    rw [hnorm 0 x₀]
    have hrpow : ContDiffAt ℝ 3 (fun s : ℝ ↦ s ^ ((3 : ℝ) / 2)) (1 : ℝ) :=
      Real.contDiffAt_rpow_const_of_ne (x := (1 : ℝ)) one_ne_zero
    exact contDiffAt_const.mul hrpow
  have hf : DifferentiableAt ℝ f (u 0 x₀) := differentiableAt_const _
  have hψ_eq : ∀ᶠ s in 𝓝 (‖∇ (u 0) x₀‖ ^ 2), HasDerivAt ψ (structureFn Φ s) s := by
    rw [hnorm 0 x₀]
    filter_upwards [eventually_gt_nhds zero_lt_one] with s hs
    have hd : HasDerivAt ψ ((4 / 3 : ℝ) * (((3 : ℝ) / 2) * s ^ ((3 : ℝ) / 2 - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (4 / 3 : ℝ)
    dsimp [Φ]
    rw [structureFn_pLaplacianPotential (by norm_num) hs]
    convert hd using 1
    have hexp : ((3 : ℝ) - 2) / 2 = (3 : ℝ) / 2 - 1 := by norm_num
    rw [hexp]
    ring
  have hF_eq : ∀ᶠ r in 𝓝 (u 0 x₀), HasDerivAt F (f r) r :=
    Filter.Eventually.of_forall fun r ↦ hasDerivAt_const r 0
  have hut_t : DifferentiableAt ℝ (fun τ ↦ u τ x₀) 0 := differentiableAt_const _
  have ht0 : timeDeriv u 0 = fun _ ↦ (0 : ℝ) := by
    ext y
    simp [timeDeriv_def, u]
  have hgradt : HasDerivAt (fun τ ↦ ∇ (u τ) x₀) (∇ (timeDeriv u 0) x₀) 0 := by
    rw [ht0, (hasGradientAt_const x₀ (0 : ℝ)).gradient]
    have hconst : (fun τ : ℝ ↦ ∇ (u τ) x₀) = fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1 :=
      funext fun τ ↦ by rw [hlin τ]
    rw [hconst]
    exact hasDerivAt_const 0 _
  have hut : ContDiffAt ℝ 2 (timeDeriv u 0) x₀ := by
    rw [ht0]
    exact contDiffAt_const
  have hpde_nhds : ∀ᶠ y in 𝓝 x₀,
      quasilinearParabolicLHS Φ (u 0) y =
        f (u 0 y) + deriv Φ (‖∇ (u 0) y‖ ^ 2) * timeDeriv u 0 y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hhess : hessianOperator (u 0) y = 0 := by
      rw [← fderiv_gradient, hlin 0]
      exact fderiv_const_apply (EuclideanSpace.single (0 : Fin 2) 1)
    simp [quasilinearParabolicLHS_def, hhess, ht0, f]
  have hne : ∇ (u 0) x₀ ≠ 0 := by
    intro h0
    have h1 := hnorm 0 x₀
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hΦ' : 0 < deriv Φ (‖∇ (u 0) x₀‖ ^ 2) := by
    rw [hnorm 0 x₀]
    dsimp [Φ]
    rw [deriv_pLaplacianPotential (by norm_num) zero_lt_one]
    norm_num
  have hΛ : 0 < structureFn Φ (‖∇ (u 0) x₀‖ ^ 2) := by
    rw [hnorm 0 x₀]
    dsimp [Φ]
    rw [structureFn_pLaplacianPotential (by norm_num) zero_lt_one]
    norm_num
  have hPconst : ∀ t y, auxiliaryFunctional ψ F u t y = 4 / 3 := by
    intro t y
    rw [auxiliaryFunctional_def, hnorm t y]
    dsimp [ψ, F]
    norm_num
  have hDP : ∇ (auxiliaryFunctional ψ F u 0) x₀ = 0 := by
    have hfn : auxiliaryFunctional ψ F u 0 = fun _ ↦ (4 / 3 : ℝ) := funext (hPconst 0)
    rw [hfn]
    exact (hasGradientAt_const x₀ (4 / 3 : ℝ)).gradient
  have hPt : timeDeriv (auxiliaryFunctional ψ F u) 0 x₀ = 0 := by
    have hfn : (fun τ ↦ auxiliaryFunctional ψ F u τ x₀) = fun _ ↦ (4 / 3 : ℝ) :=
      funext fun τ ↦ hPconst τ x₀
    rw [timeDeriv_def, hfn]
    simp
  have hineq : 0 ≤ -timeDeriv (auxiliaryFunctional ψ F u) 0 x₀ +
      bochnerDivTerm Φ ψ F u 0 x₀ :=
    bochner_parabolic_inequality_of_stationary hu hΦ hf hψ_eq hF_eq hut_t hgradt hut
      hpde_nhds hDP hPt hne hΦ' hΛ
  exact ⟨hu, hΦ, hf, hψ_eq, hF_eq, hut_t, hgradt, hut, hpde_nhds,
    hDP, hPt, hne, hΦ', hΛ, hineq⟩

/-- **Counterexample to the intermediate bracket cross-term on PDF p. 10**
(`garofalo-1993-notes-scan.pdf`, PDF p. 10, reading p. 6):
on $E = \mathbb{R}$ with $\Phi(s) = \frac{1}{2} s$ ($\Phi' \equiv \frac{1}{2} > 0$,
$\Lambda \equiv \frac{1}{2} > 0$), $f(r) = -1$, $F(r) = -r$, $\psi(s) = \frac{1}{2} s$, and the
global smooth solution $u(t, x) = \frac{1}{2} x^2 + 3t$ of the quasilinear parabolic equation
$a_{ij}(\nabla u) u_{ij} = f(u) + \Phi'(\|\nabla u\|^2) u_t$ at $(t, x) = (0, 1)$, we have
$Du(0, 1) = 1 \ne 0$, $H_u(0, 1) = \mathrm{id}$, $DP(0, 1) = 3$, and
$\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) = \frac{1}{2}$, matching the exact lower bound
$\frac{1}{4|Du|^2\Lambda}[|DP|^2 + 4f^2|Du|^2 + 4f\langle Du, DP\rangle] =
\frac{1}{2}[9 + 4 - 12] = \frac{1}{2}$, whereas the printed bracket with $+2f\langle Du, DP\rangle$
evaluates to $\frac{1}{2}[9 + 4 - 6] = \frac{7}{2} > \frac{1}{2}$. -/
theorem erratum_p10_cross_term_counterexample :
    let Φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s
    let ψ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s
    let f : ℝ → ℝ := fun _ ↦ -1
    let F : ℝ → ℝ := fun r ↦ -r
    let u : ℝ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * x ^ 2 + 3 * t
    let x₀ : ℝ := 1
    let lhs := LinearMap.trace ℝ ℝ
      ((diffusionOp Φ (∇ (u 0) x₀)).toLinearMap ∘ₗ
        ((hessianOperator (u 0) x₀).toLinearMap ∘ₗ (hessianOperator (u 0) x₀).toLinearMap))
    let rhs_printed :=
      (1 / (4 * ‖∇ (u 0) x₀‖ ^ 2 * structureFn Φ (‖∇ (u 0) x₀‖ ^ 2))) *
        (‖∇ (auxiliaryFunctional ψ F u 0) x₀‖ ^ 2 +
          4 * f (u 0 x₀) ^ 2 * ‖∇ (u 0) x₀‖ ^ 2 +
          2 * f (u 0 x₀) * ⟪∇ (u 0) x₀, ∇ (auxiliaryFunctional ψ F u 0) x₀⟫_ℝ)
    (∀ t x, quasilinearParabolicLHS Φ (u t) x =
      f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x) ∧
    (∀ s, HasDerivAt ψ (structureFn Φ s) s) ∧
    (∀ r, HasDerivAt F (f r) r) ∧
    (0 < deriv Φ (‖∇ (u 0) x₀‖ ^ 2)) ∧
    (0 < structureFn Φ (‖∇ (u 0) x₀‖ ^ 2)) ∧
    (∇ (u 0) x₀ ≠ 0) ∧
    lhs = 1 / 2 ∧ rhs_printed = 7 / 2 ∧ lhs < rhs_printed := by
  intro Φ ψ f F u x₀ lhs rhs_printed
  have hΦ' : ∀ s, deriv Φ s = 1 / 2 := by
    intro s
    have hd : HasDerivAt Φ (1 / 2 : ℝ) s := by
      dsimp [Φ]
      simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
    exact hd.deriv
  have hΦ'' : ∀ s, deriv (deriv Φ) s = 0 := by
    intro s
    have hfn : deriv Φ = fun _ ↦ (1 / 2 : ℝ) := funext hΦ'
    rw [hfn]
    simp
  have hΛ : ∀ s, structureFn Φ s = 1 / 2 := by
    intro s
    rw [structureFn_def, hΦ'', hΦ']
    ring
  have hψ_cal : ∀ s, HasDerivAt ψ (structureFn Φ s) s := by
    intro s
    rw [hΛ]
    have hd : HasDerivAt ψ ((1 / 2 : ℝ) * 1) s :=
      (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
    convert hd using 1
    norm_num
  have hF_cal : ∀ r, HasDerivAt F (f r) r := by
    intro r
    exact (hasDerivAt_id r).neg
  have hgrad_u : ∀ t : ℝ, ∇ (u t) = fun x : ℝ ↦ x := by
    intro t
    refine funext fun x ↦ ?_
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 + 3 * t) x x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 + 3 * t)
          ((1 / 2 : ℝ) * (2 * x ^ (2 - 1) * 1)) x :=
        (((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ)).add_const (3 * t)
      convert h1 using 1
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).gradient
  have hhess_u : ∀ t x : ℝ, hessianOperator (u t) x = ContinuousLinearMap.id ℝ ℝ := by
    intro t x
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hg : HasFDerivAt (∇ (u t)) (ContinuousLinearMap.id ℝ ℝ) x := by
      rw [hgrad_u t]
      exact hasFDerivAt_id x
    rw [← hg.fderiv, fderiv_gradient]
  have hut : ∀ t x : ℝ, timeDeriv u t x = 3 := by
    intro t x
    have hd : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + 3 * τ) 3 t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + 3 * τ) ((3 : ℝ) * 1) t :=
        ((hasDerivAt_id t).const_mul (3 : ℝ)).const_add ((1 / 2 : ℝ) * x ^ 2)
      convert h1 using 1
      ring
    rw [timeDeriv_def]
    exact hd.deriv
  have hpde : ∀ t x, quasilinearParabolicLHS Φ (u t) x =
      f (u t x) + deriv Φ (‖∇ (u t) x‖ ^ 2) * timeDeriv u t x := by
    intro t x
    have hop : ((diffusionOp Φ (∇ (u t) x)).toLinearMap ∘ₗ
          (hessianOperator (u t) x).toLinearMap) =
        (1 / 2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext
      simp [diffusionOp_apply, hΦ'', hΦ', hhess_u]
    rw [quasilinearParabolicLHS_def, hop, map_smul, LinearMap.trace_id, Module.finrank_self,
      Nat.cast_one, smul_eq_mul, mul_one, hΦ', hut]
    dsimp [f]
    norm_num
  have hΦ'_pos : 0 < deriv Φ (‖∇ (u 0) x₀‖ ^ 2) := by
    rw [hΦ']
    norm_num
  have hΛ_pos : 0 < structureFn Φ (‖∇ (u 0) x₀‖ ^ 2) := by
    rw [hΛ]
    norm_num
  have hgrad_ne : ∇ (u 0) x₀ ≠ 0 := by
    rw [hgrad_u 0]
    norm_num [x₀]
  have hgrad_P : ∇ (auxiliaryFunctional ψ F u 0) x₀ = 3 := by
    have hψ : HasDerivAt ψ
        (structureFn Φ (‖∇ (u 0) x₀‖ ^ 2)) (‖∇ (u 0) x₀‖ ^ 2) :=
      hψ_cal (‖∇ (u 0) x₀‖ ^ 2)
    have hF : HasDerivAt F (f (u 0 x₀)) (u 0 x₀) :=
      hF_cal (u 0 x₀)
    have hu2 : ContDiffAt ℝ 2 (u 0) x₀ := by
      dsimp [u]
      exact (contDiffAt_const.mul (contDiffAt_id.pow 2)).add contDiffAt_const
    rw [gradient_auxiliaryFunctional hu2 hψ hF, hgrad_u 0, hhess_u 0, hΛ]
    dsimp [f, u, x₀]
    norm_num [real_inner_self_eq_norm_sq]
  have hlhs : lhs = 1 / 2 := by
    have hop : ((diffusionOp Φ (∇ (u 0) x₀)).toLinearMap ∘ₗ
          ((hessianOperator (u 0) x₀).toLinearMap ∘ₗ (hessianOperator (u 0) x₀).toLinearMap)) =
        (1 / 2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext
      simp [diffusionOp_apply, hΦ'', hΦ', hhess_u]
    dsimp [lhs]
    rw [hop, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  have hrhs : rhs_printed = 7 / 2 := by
    dsimp [rhs_printed]
    rw [hgrad_P, hgrad_u 0, hΛ]
    dsimp [f, u, x₀]
    norm_num
  refine ⟨hpde, hψ_cal, hF_cal, hΦ'_pos, hΛ_pos, hgrad_ne, hlhs, hrhs, ?_⟩
  linarith

end WitnessAndErratum

end Papers.arxiv_2609_13209
