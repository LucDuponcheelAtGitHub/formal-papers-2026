module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Local Linear Stability and Instability of Frozen Adam Dynamics

Formalization of the local quadratic stability and instability theory for gradient descent,
heavy-ball momentum, and frozen preconditioned Adam (`\label{lem:adam-local-stability}` and
`\label{proof:adam-local-stability}` in `main.tex`):

1. **Gradient descent and heavy-ball companion elimination**: exact elimination of the first
   moment `m_t` into the two-step recurrence
   `δ_{t+2} = (1 + β₁) δ_{t+1} - η (1 - β₁) M δ_{t+1} - β₁ δ_t`, reduction along eigenvectors
   to `Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam`, and characteristic polynomial
   identification `r^2 - ((1 + β₁) - η (1 - β₁) lam) r + β₁ = 0`.
2. **Jury stability criterion**: sharp necessary and sufficient condition
   `((1 - β₁) / (1 + β₁)) * lam < 2 / η` for Schur stability of the companion matrix when
   `0 ≤ β₁ < 1`, `0 < η`, `0 < lam`, together with the unstable real root `r < -1` when
   `((1 - β₁) / (1 + β₁)) * lam > 2 / η`.
3. **Preconditioned Hessian similarity and frozen Adam instability**: similarity of `D_t H_t` to
   the real symmetric matrix `D_t^{1/2} H_t D_t^{1/2}` (guaranteeing real eigenvalues) and the
   spectral/trajectory instability and stability criteria for `adamFrozenLinearMatrix`.

## Main declarations

- `Papers.arxiv_2609_18314.adamCharacteristicPoly`,
  `Papers.arxiv_2609_18314.gdPerturbation_eigenvector_pow`,
  `Papers.arxiv_2609_18314.gd_abs_one_sub_lt_one_iff`,
  `Papers.arxiv_2609_18314.momentumElimination_recurrence`,
  `Papers.arxiv_2609_18314.momentumEigenvector_companion`,
  `Papers.arxiv_2609_18314.charpoly_heavyBallCompanion_eq`,
  `Papers.arxiv_2609_18314.jury_adam_stability_iff`,
  `Papers.arxiv_2609_18314.jury_adam_instability_of_gt`.
- `Papers.arxiv_2609_18314.adamPreconditioner`,
  `Papers.arxiv_2609_18314.adamPreconditionerSqrt`,
  `Papers.arxiv_2609_18314.symmPreconditionedHessian`,
  `Papers.arxiv_2609_18314.isHermitian_symmPreconditionedHessian`,
  `Papers.arxiv_2609_18314.posDef_symmPreconditionedHessian`,
  `Papers.arxiv_2609_18314.preconditionedHessian_similarity`,
  `Papers.arxiv_2609_18314.complexifiedSpectrum_preconditionedHessian_eq`,
  `Papers.arxiv_2609_18314.exists_maxRealEigenvalue_preconditionedHessian`,
  `Papers.arxiv_2609_18314.adamFrozenLinearMatrix`,
  `Papers.arxiv_2609_18314.adamFrozenLinearRecurrence_eq`,
  `Papers.arxiv_2609_18314.adam_local_instability_of_maxEigenvalue_gt`,
  `Papers.arxiv_2609_18314.adam_local_stability_of_maxEigenvalue_lt`,
  `Papers.arxiv_2609_18314.witness_adam_local_2d_anisotropic`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{lem:adam-local-stability}` & `\label{proof:adam-local-stability}`:
  `adam_local_instability_of_maxEigenvalue_gt`, `adam_local_stability_of_maxEigenvalue_lt`,
  and supporting similarity and Jury stability lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open scoped Matrix

/-! ### Gradient descent, momentum elimination, and Jury stability criterion -/

/-- Characteristic polynomial `r^2 - ((1 + β₁) - η * (1 - β₁) * lam) * r + β₁` of a linearized
momentum / frozen-Adam mode with eigenvalue `lam`. -/
noncomputable def adamCharacteristicPoly (β₁ η lam : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 - Polynomial.C ((1 + β₁) - η * (1 - β₁) * lam) * Polynomial.X +
    Polynomial.C β₁

/-- Definitional unfolding of `adamCharacteristicPoly`. -/
theorem adamCharacteristicPoly_def (β₁ η lam : ℝ) :
    adamCharacteristicPoly β₁ η lam =
      Polynomial.X ^ 2 - Polynomial.C ((1 + β₁) - η * (1 - β₁) * lam) * Polynomial.X +
        Polynomial.C β₁ := by rfl

/-- Evaluation of `adamCharacteristicPoly` at a scalar `r`. -/
@[simp, grind =]
theorem adamCharacteristicPoly_eval (β₁ η lam r : ℝ) :
    (adamCharacteristicPoly β₁ η lam).eval r =
      r ^ 2 - ((1 + β₁) - η * (1 - β₁) * lam) * r + β₁ := by
  simp [adamCharacteristicPoly_def]

/-- Along an eigenvector `v` of `H` with eigenvalue `lam`, `k` steps of the local gradient-descent
perturbation operator `1 - η • H` scale `v` by `(1 - η * lam) ^ k`. -/
theorem gdPerturbation_eigenvector_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (η lam : ℝ) (v : ι → ℝ) (hv : H *ᵥ v = lam • v) (k : ℕ) :
    ((1 - η • H) ^ k) *ᵥ v = ((1 - η * lam) ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hv, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp_rw [ih]
    rw [smul_smul, smul_smul, ← sub_smul]
    have hsc : (1 - η * lam) ^ k - η * lam * (1 - η * lam) ^ k = (1 - η * lam) ^ (k + 1) := by
      ring
    rw [hsc]

/-- Gradient-descent stability equivalence `|1 - η * lam| < 1 ↔ lam < 2 / η` for positive `η` and
positive curvature `lam`. -/
theorem gd_abs_one_sub_lt_one_iff {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    |1 - η * lam| < 1 ↔ lam < 2 / η := by
  have hprod : 0 < η * lam := mul_pos hη hlam
  rw [abs_lt, lt_div_iff₀ hη, mul_comm lam η]
  constructor
  · intro ⟨hlt, _⟩; linarith
  · intro hlt; exact ⟨by linarith, by linarith⟩

/-- Eliminating the first-moment variable `m_t` from `m_{t+1} = β₁ • m_t + (1 - β₁) • M (δ_{t+1})`
and `δ_{t+1} = δ_t - η • m_t` yields the exact second-order recurrence
`δ_{t+2} = (1 + β₁) • δ_{t+1} - (η * (1 - β₁)) • M (δ_{t+1}) - β₁ • δ_t`. -/
theorem momentumElimination_recurrence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ₗ[ℝ] E) (η β₁ : ℝ) (δ m : ℕ → E)
    (hm : ∀ t : ℕ, m (t + 1) = β₁ • m t + (1 - β₁) • M (δ (t + 1)))
    (hδ : ∀ t : ℕ, δ (t + 1) = δ t - η • m t) (t : ℕ) :
    δ (t + 2) = (1 + β₁) • δ (t + 1) - (η * (1 - β₁)) • M (δ (t + 1)) - β₁ • δ t := by
  rw [hδ (t + 1), hm t]
  have hmt : η • m t = δ t - δ (t + 1) := by rw [hδ t]; abel
  rw [smul_add, smul_smul, mul_comm η β₁, ← smul_smul, hmt, smul_smul]
  module

/-- Along an eigenvector `v` of `M` with eigenvalue `lam`, scalar mode coordinates `c` obeying
the second-order momentum recurrence advance via `Optimization.heavyBallCompanion`. -/
theorem momentumEigenvector_companion {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (η β₁ lam : ℝ) (v : ι → ℝ) (hv : M *ᵥ v = lam • v)
    (c : ℕ → ℝ)
    (hrec : ∀ t : ℕ,
      c (t + 2) = (1 + β₁ - η * (1 - β₁) * lam) * c (t + 1) - β₁ * c t) :
    (∀ t : ℕ,
      (c (t + 2) • v) =
        (1 + β₁) • (c (t + 1) • v) - (η * (1 - β₁)) • (M *ᵥ (c (t + 1) • v)) -
          β₁ • (c t • v)) ∧
    (∀ t : ℕ,
      ![c (t + 2), c (t + 1)] =
        Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam *ᵥ ![c (t + 1), c t]) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [Matrix.mulVec_smul, hv, hrec t]
    module
  · ext i
    fin_cases i
    · simp [Optimization.heavyBallCompanion_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hrec t, sub_eq_add_neg]
    · simp [Optimization.heavyBallCompanion_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The characteristic polynomial of `Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam`
equals `adamCharacteristicPoly β₁ η lam`. -/
theorem charpoly_heavyBallCompanion_eq (β₁ η lam : ℝ) :
    (Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam).charpoly =
      adamCharacteristicPoly β₁ η lam := by
  refine Polynomial.funext fun r ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, adamCharacteristicPoly_eval]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Fin.reduceEq, ↓reduceIte, zero_sub, Optimization.heavyBallCompanion_def,
    Matrix.of_apply]
  ring

private lemma complex_quadratic_roots_norm_lt_one_iff (τ b : ℝ) :
    (∀ z : ℂ, z ^ 2 - (τ : ℂ) * z + (b : ℂ) = 0 → ‖z‖ < 1) ↔
      b < 1 ∧ 0 < 1 - τ + b ∧ 0 < 1 + τ + b := by
  constructor
  · intro hroot
    have hpoly_splits : ∃ z₁ z₂ : ℂ,
        (∀ z : ℂ, z ^ 2 - (τ : ℂ) * z + (b : ℂ) = (z - z₁) * (z - z₂)) ∧
        z₁ + z₂ = τ ∧ z₁ * z₂ = b := by
      by_cases hdisc : τ ^ 2 ≤ 4 * b
      · let s : ℝ := Real.sqrt (4 * b - τ ^ 2)
        have hs2 : (s : ℂ) ^ 2 = ((4 * b - τ ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hdisc)
        let disc : ℂ := Complex.I * (s : ℂ)
        have hdisc2 : disc ^ 2 = (τ : ℂ) ^ 2 - 4 * (b : ℂ) := by
          dsimp [disc]
          rw [mul_pow, Complex.I_sq, hs2]
          push_cast; ring
        refine ⟨((τ : ℂ) + disc) / 2, ((τ : ℂ) - disc) / 2, fun z ↦ ?_, ?_, ?_⟩
        · linear_combination (1 / 4 : ℂ) * hdisc2
        · ring
        · linear_combination -(1 / 4 : ℂ) * hdisc2
      · let s : ℝ := Real.sqrt (τ ^ 2 - 4 * b)
        have hdisc2 : (s : ℂ) ^ 2 = (τ : ℂ) ^ 2 - 4 * (b : ℂ) := by
          have hs : s ^ 2 = τ ^ 2 - 4 * b := Real.sq_sqrt (sub_pos.mpr (not_le.mp hdisc)).le
          exact_mod_cast hs
        refine ⟨((τ : ℂ) + (s : ℂ)) / 2, ((τ : ℂ) - (s : ℂ)) / 2, fun z ↦ ?_, ?_, ?_⟩
        · linear_combination (1 / 4 : ℂ) * hdisc2
        · ring
        · linear_combination -(1 / 4 : ℂ) * hdisc2
    obtain ⟨z₁, z₂, hfact, _, hmul⟩ := hpoly_splits
    have hz₁ : ‖z₁‖ < 1 := hroot z₁ (by rw [hfact z₁, sub_self, zero_mul])
    have hz₂ : ‖z₂‖ < 1 := hroot z₂ (by rw [hfact z₂, sub_self, mul_zero])
    have hb_lt : b < 1 := by
      have hnorm_b : ‖(b : ℂ)‖ < 1 := by
        rw [← hmul, norm_mul]
        calc ‖z₁‖ * ‖z₂‖ ≤ 1 * ‖z₂‖ := mul_le_mul_of_nonneg_right hz₁.le (norm_nonneg _)
          _ = ‖z₂‖ := one_mul _
          _ < 1 := hz₂
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_b
      exact (abs_lt.mp hnorm_b).2
    have hre_pos : ∀ w : ℂ, ‖w‖ < 1 → 0 < (1 - w).re ∧ 0 < (1 + w).re := fun w hw ↦ by
      have habs : |w.re| < 1 := (Complex.abs_re_le_norm w).trans_lt hw
      have h1 := (abs_lt.mp habs).1
      have h2 := (abs_lt.mp habs).2
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re]
      exact ⟨by linarith, by linarith⟩
    have hquad_pos : ∀ u v : ℂ,
        u * v = ((u * v).re : ℂ) → 0 < u.re → 0 < v.re → 0 < (u * v).re := by
      intro u v hreal hu hv
      by_cases him : u.im = 0
      · have hu_eq : u = (u.re : ℂ) := Complex.ext rfl him
        have hv_im : v.im = 0 := by
          have := congrArg Complex.im hreal
          simp only [Complex.mul_im, Complex.ofReal_im, him, zero_mul, add_zero] at this
          exact (mul_eq_zero.mp this).resolve_left hu.ne'
        have hv_eq : v = (v.re : ℂ) := Complex.ext rfl hv_im
        rw [hu_eq, hv_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_pos hu hv
      · have hprod_im : u.re * v.im + u.im * v.re = 0 := by
          have := congrArg Complex.im hreal
          simpa [Complex.mul_im, Complex.ofReal_im] using this
        have hv_im : v.im = -(u.im * v.re / u.re) := by
          field_simp [hu.ne']; linarith
        have hre_calc : (u * v).re = v.re / u.re * (u.re ^ 2 + u.im ^ 2) := by
          rw [Complex.mul_re, hv_im]; field_simp [hu.ne']; ring
        rw [hre_calc]
        have hsum : 0 < u.re ^ 2 + u.im ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him)
        exact mul_pos (div_pos hv hu) hsum
    have h1_real : (1 - z₁) * (1 - z₂) = (((1 - τ + b : ℝ) : ℂ)) := by
      have := hfact 1; push_cast; linear_combination -this
    have hm1_real : (1 + z₁) * (1 + z₂) = (((1 + τ + b : ℝ) : ℂ)) := by
      have := hfact (-1); push_cast; linear_combination -this
    have h1_pos : 0 < 1 - τ + b := by
      have hre := hquad_pos (1 - z₁) (1 - z₂) (by rw [h1_real, Complex.ofReal_re])
        (hre_pos z₁ hz₁).1 (hre_pos z₂ hz₂).1
      rwa [h1_real, Complex.ofReal_re] at hre
    have hm1_pos : 0 < 1 + τ + b := by
      have hre := hquad_pos (1 + z₁) (1 + z₂) (by rw [hm1_real, Complex.ofReal_re])
        (hre_pos z₁ hz₁).2 (hre_pos z₂ hz₂).2
      rwa [hm1_real, Complex.ofReal_re] at hre
    exact ⟨hb_lt, h1_pos, hm1_pos⟩
  · rintro ⟨hb_lt, h1_pos, hm1_pos⟩ z hz
    by_cases hdisc : τ ^ 2 ≤ 4 * b
    · have him_nn : 0 ≤ 4 * b - τ ^ 2 := sub_nonneg.mpr hdisc
      let s : ℝ := Real.sqrt (4 * b - τ ^ 2)
      have hs2 : (s : ℂ) ^ 2 = ((4 * b - τ ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt him_nn
      have hsq : (2 * z - (τ : ℂ)) ^ 2 = ((τ ^ 2 - 4 * b : ℝ) : ℂ) := by
        push_cast; linear_combination 4 * hz
      have hfac : (2 * z - (τ : ℂ) - Complex.I * s) * (2 * z - (τ : ℂ) + Complex.I * s) = 0 := by
        calc (2 * z - (τ : ℂ) - Complex.I * s) * (2 * z - (τ : ℂ) + Complex.I * s)
            = (2 * z - (τ : ℂ)) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
          _ = ((τ ^ 2 - 4 * b : ℝ) : ℂ) + ((4 * b - τ ^ 2 : ℝ) : ℂ) := by
              rw [hsq, Complex.I_sq, hs2]; ring
          _ = 0 := by rw [← Complex.ofReal_add]; norm_num
      have hnorm4 : ‖2 * z‖ ^ 2 = 4 * b := by
        rcases mul_eq_zero.mp hfac with hm | hp
        · rw [show 2 * z = (τ : ℂ) + (s : ℝ) * Complex.I by linear_combination hm,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; simp [s, Real.sq_sqrt him_nn]
        · rw [show 2 * z = (τ : ℂ) + ((-s : ℝ) : ℂ) * Complex.I by push_cast; linear_combination hp,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; simp [s, Real.sq_sqrt him_nn]
      rw [norm_mul, Complex.norm_ofNat, mul_pow] at hnorm4
      have hz2 : ‖z‖ ^ 2 < 1 := by linarith
      exact (sq_lt_one_iff₀ (norm_nonneg z)).mp hz2
    · have hdisc_pos : 0 < τ ^ 2 - 4 * b := sub_pos.mpr (not_le.mp hdisc)
      let s : ℝ := Real.sqrt (τ ^ 2 - 4 * b)
      have hs2 : (s : ℂ) ^ 2 = ((τ ^ 2 - 4 * b : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hdisc_pos.le
      let r₁ : ℝ := (τ + s) / 2
      let r₂ : ℝ := (τ - s) / 2
      have hfact_real : ∀ x : ℝ, x ^ 2 - τ * x + b = (x - r₁) * (x - r₂) := fun x ↦ by
        dsimp [r₁, r₂]; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt hdisc_pos.le
      have hfac : (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) = 0 := by
        calc (z - (r₁ : ℂ)) * (z - (r₂ : ℂ))
            = (z ^ 2 - (τ : ℂ) * z + (b : ℂ)) -
                (1 / 4 : ℂ) * ((s : ℂ) ^ 2 - ((τ ^ 2 - 4 * b : ℝ) : ℂ)) := by
              dsimp [r₁, r₂]; push_cast; ring
          _ = 0 := by rw [hz, hs2, sub_self, mul_zero, sub_zero]
      have hr_abs : ∀ {u v : ℝ}, (1 - u) * (1 - v) = 1 - τ + b →
          (1 + u) * (1 + v) = 1 + τ + b → u * v = b → |u| < 1 := fun {u v} h1 hm1 huv ↦ by
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · by_contra! hle
          have h1u : 1 + u ≤ 0 := by linarith
          have h1v : 1 + v < 0 := by nlinarith
          have huv_gt : 1 < u * v := by nlinarith
          linarith
        · by_contra! hle
          have h1u : 1 - u ≤ 0 := by linarith
          have h1v : 1 - v < 0 := by nlinarith
          have huv_gt : 1 < u * v := by nlinarith
          linarith
      have h1_eq : (1 - r₁) * (1 - r₂) = 1 - τ + b := (hfact_real 1).symm.trans (by ring)
      have hm1_eq : (1 + r₁) * (1 + r₂) = 1 + τ + b := by have := hfact_real (-1); linarith
      have hmul_eq : r₁ * r₂ = b := by have := hfact_real 0; linarith
      rcases mul_eq_zero.mp hfac with hz1 | hz2
      · rw [sub_eq_zero.mp hz1, Complex.norm_real, Real.norm_eq_abs]
        exact hr_abs h1_eq hm1_eq hmul_eq
      · rw [sub_eq_zero.mp hz2, Complex.norm_real, Real.norm_eq_abs]
        exact hr_abs (mul_comm (1 - r₁) (1 - r₂) ▸ h1_eq)
          (mul_comm (1 + r₁) (1 + r₂) ▸ hm1_eq) (mul_comm r₁ r₂ ▸ hmul_eq)

/-- **Jury Stability Criterion for Frozen Momentum / Adam Mode**: for `0 ≤ β₁ < 1`, `0 < η`, and
`0 < lam`, the companion matrix `Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam` is Schur
stable if and only if `((1 - β₁) / (1 + β₁)) * lam < 2 / η`. -/
theorem jury_adam_stability_iff {β₁ η lam : ℝ} (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hη : 0 < η) (hlam : 0 < lam) :
    Matrix.IsSchurStable (Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam) ↔
      ((1 - β₁) / (1 + β₁)) * lam < 2 / η := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  set τ : ℝ := (1 + β₁) - η * (1 - β₁) * lam
  have hspec : ∀ z : ℂ,
      z ∈ spectrum ℂ
        ((Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam).map Complex.ofRealHom) ↔
        z ^ 2 - (τ : ℂ) * z + (β₁ : ℂ) = 0 := fun z ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.charpoly_map, charpoly_heavyBallCompanion_eq]
    have heval : ((adamCharacteristicPoly β₁ η lam).map Complex.ofRealHom).eval z =
        z ^ 2 - (τ : ℂ) * z + (β₁ : ℂ) := by
      simp [adamCharacteristicPoly_def, τ]
    simpa only [Polynomial.eval_map] using iff_of_eq (congrArg (· = 0) heval)
  simp_rw [hspec]
  rw [complex_quadratic_roots_norm_lt_one_iff τ β₁]
  have h1 : 0 < 1 - τ + β₁ := by
    have hsub : 1 - τ + β₁ = η * (1 - β₁) * lam := by dsimp [τ]; ring
    rw [hsub]
    exact mul_pos (mul_pos hη (sub_pos.mpr hβ1_1)) hlam
  have h1β : 0 < 1 + β₁ := by linarith
  have hm1_iff : 0 < 1 + τ + β₁ ↔ ((1 - β₁) / (1 + β₁)) * lam < 2 / η := by
    have hsum : 1 + τ + β₁ = 2 * (1 + β₁) - η * (1 - β₁) * lam := by dsimp [τ]; ring
    rw [hsum, sub_pos]
    constructor <;> intro h
    · rw [div_mul_eq_mul_div, div_lt_div_iff₀ h1β hη]
      linarith
    · rw [div_mul_eq_mul_div, div_lt_div_iff₀ h1β hη] at h
      linarith
  exact ⟨fun ⟨_, _, hm1⟩ ↦ hm1_iff.mp hm1, fun hlt ↦ ⟨hβ1_1, h1, hm1_iff.mpr hlt⟩⟩

/-- **Unstable Real Eigenmode under Jury Violation**: when `0 ≤ β₁ < 1`, `0 < η`, and
`((1 - β₁) / (1 + β₁)) * lam > 2 / η`, the characteristic polynomial `adamCharacteristicPoly`
admits a real root `r < -1`, so `Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam` is not
Schur stable. -/
theorem jury_adam_instability_of_gt {β₁ η lam : ℝ} (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hη : 0 < η) (hgt : 2 / η < ((1 - β₁) / (1 + β₁)) * lam) :
    ∃ r : ℝ, r < -1 ∧ (adamCharacteristicPoly β₁ η lam).eval r = 0 ∧
      ¬ Matrix.IsSchurStable (Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam) := by
  have h1β : 0 < 1 + β₁ := by linarith
  have h1mβ : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  have hlam_pos : 0 < lam := by
    have hpos : 0 < ((1 - β₁) / (1 + β₁)) * lam := (div_pos zero_lt_two hη).trans hgt
    exact pos_of_mul_pos_right hpos (div_nonneg h1mβ.le h1β.le)
  have hm1_neg : 2 * (1 + β₁) < η * (1 - β₁) * lam := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hη h1β] at hgt
    linarith
  set τ : ℝ := (1 + β₁) - η * (1 - β₁) * lam
  have hsum_neg : 1 + τ + β₁ < 0 := by
    have hsum : 1 + τ + β₁ = 2 * (1 + β₁) - η * (1 - β₁) * lam := by dsimp [τ]; ring
    linarith
  have hdisc : 0 < τ ^ 2 - 4 * β₁ := by
    have hid : τ ^ 2 - 4 * β₁ =
        (1 + τ + β₁) ^ 2 - 2 * (1 + τ + β₁) * (1 + β₁) + (1 - β₁) ^ 2 := by ring
    rw [hid]
    have ht1 : 0 < (1 + τ + β₁) ^ 2 := sq_pos_of_neg hsum_neg
    have ht2 : 0 < -2 * (1 + τ + β₁) * (1 + β₁) := by nlinarith
    have ht3 : 0 < (1 - β₁) ^ 2 := sq_pos_of_pos h1mβ
    linarith
  let s : ℝ := Real.sqrt (τ ^ 2 - 4 * β₁)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs2 : s ^ 2 = τ ^ 2 - 4 * β₁ := Real.sq_sqrt hdisc.le
  let r : ℝ := (τ - s) / 2
  have hr_root : (adamCharacteristicPoly β₁ η lam).eval r = 0 := by
    rw [adamCharacteristicPoly_eval]
    change r ^ 2 - τ * r + β₁ = 0
    dsimp [r]; linear_combination (1 / 4 : ℝ) * hs2
  have hr_lt : r < -1 := by
    have hlt_s : τ + 2 < s := by
      by_cases hτ2 : τ + 2 ≤ 0
      · linarith
      · have hτ2_pos : 0 < τ + 2 := not_le.mp hτ2
        have hs_sq : (τ + 2) ^ 2 < s ^ 2 := by rw [hs2]; linarith
        nlinarith [sq_nonneg (s - (τ + 2))]
    have hr_eq : r = (τ - s) / 2 := by rfl
    linarith [hlt_s, hr_eq]
  have hnot_schur :
      ¬ Matrix.IsSchurStable (Optimization.heavyBallCompanion (η * (1 - β₁)) β₁ lam) := by
    rw [jury_adam_stability_iff hβ1_0 hβ1_1 hη hlam_pos]
    exact not_lt.mpr hgt.le
  exact ⟨r, hr_lt, hr_root, hnot_schur⟩

/-! ### Adam Preconditioner Similarity and Frozen Linearized Adam Stability -/

/-- Coordinate-wise diagonal Adam preconditioner `D_t = diag((√v̂_t + ε)⁻¹)`. -/
noncomputable def adamPreconditioner {ι : Type*} [DecidableEq ι] (vHat : ι → ℝ) (ε : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (vHat i) + ε)⁻¹

/-- Definitional unfolding of `adamPreconditioner`. -/
theorem adamPreconditioner_def {ι : Type*} [DecidableEq ι] (vHat : ι → ℝ) (ε : ℝ) :
    adamPreconditioner vHat ε = Matrix.diagonal fun i ↦ (Real.sqrt (vHat i) + ε)⁻¹ := by rfl

/-- Entrywise evaluation of `adamPreconditioner`. -/
@[simp, grind =]
theorem adamPreconditioner_apply {ι : Type*} [DecidableEq ι] (vHat : ι → ℝ) (ε : ℝ) (i j : ι) :
    adamPreconditioner vHat ε i j = if i = j then (Real.sqrt (vHat i) + ε)⁻¹ else 0 := by
  simp [adamPreconditioner_def, Matrix.diagonal_apply]

/-- Square root `D_t^{1/2} = diag(√((√v̂_t + ε)⁻¹))` of the Adam preconditioner. -/
noncomputable def adamPreconditionerSqrt {ι : Type*} [DecidableEq ι] (vHat : ι → ℝ) (ε : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹

/-- Definitional unfolding of `adamPreconditionerSqrt`. -/
theorem adamPreconditionerSqrt_def {ι : Type*} [DecidableEq ι] (vHat : ι → ℝ) (ε : ℝ) :
    adamPreconditionerSqrt vHat ε =
      Matrix.diagonal fun i ↦ Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹ := by rfl

/-- Entrywise evaluation of `adamPreconditionerSqrt`. -/
@[simp, grind =]
theorem adamPreconditionerSqrt_apply {ι : Type*} [DecidableEq ι] (vHat : ι → ℝ) (ε : ℝ)
    (i j : ι) :
    adamPreconditionerSqrt vHat ε i j =
      if i = j then Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹ else 0 := by
  simp [adamPreconditionerSqrt_def, Matrix.diagonal_apply]

/-- Symmetrized preconditioned Hessian `D_t^{1/2} * H * D_t^{1/2}`. -/
noncomputable def symmPreconditionedHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vHat : ι → ℝ) (ε : ℝ) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  adamPreconditionerSqrt vHat ε * H * adamPreconditionerSqrt vHat ε

/-- Definitional unfolding of `symmPreconditionedHessian`. -/
theorem symmPreconditionedHessian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vHat : ι → ℝ) (ε : ℝ) (H : Matrix ι ι ℝ) :
    symmPreconditionedHessian vHat ε H =
      adamPreconditionerSqrt vHat ε * H * adamPreconditionerSqrt vHat ε := by rfl

private lemma sqrt_precond_pos {vHat_i ε : ℝ} (hε : 0 < ε) :
    0 < Real.sqrt (Real.sqrt vHat_i + ε)⁻¹ :=
  Real.sqrt_pos.mpr (inv_pos.mpr (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε))

/-- When `H` is real symmetric (`H.IsHermitian`), `D_t^{1/2} * H * D_t^{1/2}` is real symmetric. -/
theorem isHermitian_symmPreconditionedHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vHat : ι → ℝ) (ε : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (symmPreconditionedHessian vHat ε H).IsHermitian := by
  rw [Matrix.IsHermitian, symmPreconditionedHessian_def, adamPreconditionerSqrt_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [star_trivial]
  rw [hH.eq, Matrix.mul_assoc]

/-- Positive definiteness of `H` is inherited by `D_t^{1/2} * H * D_t^{1/2}` whenever `0 < ε`. -/
theorem posDef_symmPreconditionedHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vHat : ι → ℝ) {ε : ℝ} (hε : 0 < ε) {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    (symmPreconditionedHessian vHat ε H).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_symmPreconditionedHessian vHat ε hH.isHermitian, fun x hx ↦ ?_⟩
  let Dhalf := adamPreconditionerSqrt vHat ε
  have hsymm_D : Dhalfᵀ = Dhalf := by
    ext i j
    by_cases hij : i = j <;> simp [Dhalf, hij, eq_comm]
  have hleft : Dhalf *ᵥ x = x ᵥ* Dhalf := by
    rw [← Matrix.vecMul_transpose, hsymm_D]
  have hquad : x ⬝ᵥ (symmPreconditionedHessian vHat ε H *ᵥ x) =
      (Dhalf *ᵥ x) ⬝ᵥ (H *ᵥ (Dhalf *ᵥ x)) := by
    calc x ⬝ᵥ (symmPreconditionedHessian vHat ε H *ᵥ x)
        = x ⬝ᵥ ((Dhalf * (H * Dhalf)) *ᵥ x) := by
            rw [symmPreconditionedHessian_def, Matrix.mul_assoc]
      _ = x ⬝ᵥ (Dhalf *ᵥ ((H * Dhalf) *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
      _ = (x ᵥ* Dhalf) ⬝ᵥ ((H * Dhalf) *ᵥ x) :=
            Matrix.dotProduct_mulVec x Dhalf ((H * Dhalf) *ᵥ x)
      _ = (Dhalf *ᵥ x) ⬝ᵥ (H *ᵥ (Dhalf *ᵥ x)) := by
            rw [← hleft, Matrix.mulVec_mulVec]
  rw [star_trivial, hquad]
  have hDx_ne : Dhalf *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    ext i
    have hi := congr_fun h0 i
    simp only [Dhalf, adamPreconditionerSqrt_def, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sqrt_precond_pos hε).ne'
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hDx_ne

/-- Similarity relation `D_t * H = D_t^{1/2} * (D_t^{1/2} * H * D_t^{1/2}) * D_t^{-1/2}` for
`0 < ε`. -/
theorem preconditionedHessian_similarity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vHat : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (H : Matrix ι ι ℝ) :
    let Dhalf := adamPreconditionerSqrt vHat ε
    let DinvHalf : Matrix ι ι ℝ :=
      Matrix.diagonal fun i ↦ (Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹)⁻¹
    Dhalf * DinvHalf = 1 ∧ DinvHalf * Dhalf = 1 ∧
      adamPreconditioner vHat ε * H = Dhalf * symmPreconditionedHessian vHat ε H * DinvHalf := by
  intro Dhalf DinvHalf
  have hne : ∀ i : ι, Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹ ≠ 0 :=
    fun i ↦ (sqrt_precond_pos hε).ne'
  have h1 : Dhalf * DinvHalf = 1 := by
    dsimp [Dhalf, DinvHalf]
    rw [adamPreconditionerSqrt_def, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hne i)
    · simp [hij]
  have h2 : DinvHalf * Dhalf = 1 := by
    dsimp [Dhalf, DinvHalf]
    rw [adamPreconditionerSqrt_def, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (hne i)
    · simp [hij]
  have hsq : Dhalf * Dhalf = adamPreconditioner vHat ε := by
    dsimp [Dhalf]
    rw [adamPreconditionerSqrt_def, Matrix.diagonal_mul_diagonal, adamPreconditioner_def]
    congr 1; ext i
    exact Real.mul_self_sqrt (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε).le)
  refine ⟨h1, h2, ?_⟩
  calc adamPreconditioner vHat ε * H
      = (Dhalf * Dhalf) * H * 1 := by rw [hsq, Matrix.mul_one]
    _ = (Dhalf * Dhalf) * H * (Dhalf * DinvHalf) := by rw [h1]
    _ = Dhalf * (Dhalf * H * Dhalf) * DinvHalf := by simp only [Matrix.mul_assoc]
    _ = Dhalf * symmPreconditionedHessian vHat ε H * DinvHalf := by rfl

private noncomputable def precondConjEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vHat : ι → ℝ) {ε : ℝ} (hε : 0 < ε) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toLinearMap := Matrix.toLin' (adamPreconditionerSqrt vHat ε)
  invFun x := (Matrix.diagonal fun i ↦ (Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹)⁻¹) *ᵥ x
  left_inv x := by
    have h2 := (preconditionedHessian_similarity vHat hε (1 : Matrix ι ι ℝ)).2.1
    change (Matrix.diagonal fun i ↦ (Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹)⁻¹) *ᵥ
      (adamPreconditionerSqrt vHat ε *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  right_inv x := by
    have h1 := (preconditionedHessian_similarity vHat hε (1 : Matrix ι ι ℝ)).1
    change adamPreconditionerSqrt vHat ε *ᵥ
      ((Matrix.diagonal fun i ↦ (Real.sqrt (Real.sqrt (vHat i) + ε)⁻¹)⁻¹) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

private lemma mem_complexifiedSpectrum_symm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' B) ↔
      ∃ i : ι, (hB.eigenvalues i : ℂ) = z := by
  constructor
  · intro hz
    rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, Matrix.charpoly_toLin'] at hz
    have haeval : Polynomial.aeval z B.charpoly =
        (B.map Complex.ofRealHom).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.aeval_def, ← Polynomial.eval_map]; rfl
    rw [haeval, ← Polynomial.IsRoot.def, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
    obtain ⟨w, hw_ne, hw_eig⟩ := hz
    have hBℂ : (B.map Complex.ofRealHom).IsHermitian := by
      ext i j
      have hij := congr_arg Complex.ofReal (congr_fun (congr_fun hB.eq i) j)
      simpa [Matrix.conjTranspose_apply] using hij
    have him : z.im = 0 := by
      have hdot_ne : star w ⬝ᵥ w ≠ 0 := by
        intro h0
        apply hw_ne
        ext i
        have hsum0 : ∑ j : ι, Complex.normSq (w j) = 0 := by
          have hre := congr_arg Complex.re h0
          simpa [dotProduct, Pi.star_apply, Complex.mul_re, Complex.normSq_apply, sq] using hre
        have hi0 : Complex.normSq (w i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (w j)).mp
            hsum0 i (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp hi0
      have hself : star (star w ⬝ᵥ ((B.map Complex.ofRealHom) *ᵥ w)) =
          star w ⬝ᵥ ((B.map Complex.ofRealHom) *ᵥ w) := by
        calc star (star w ⬝ᵥ ((B.map Complex.ofRealHom) *ᵥ w))
            = star ((B.map Complex.ofRealHom) *ᵥ w) ⬝ᵥ w :=
                (Matrix.star_dotProduct ((B.map Complex.ofRealHom) *ᵥ w) w).symm
          _ = (star w ᵥ* (B.map Complex.ofRealHom)ᴴ) ⬝ᵥ w := by
                rw [Matrix.star_mulVec]
          _ = (star w ᵥ* (B.map Complex.ofRealHom)) ⬝ᵥ w := by rw [hBℂ.eq]
          _ = star w ⬝ᵥ ((B.map Complex.ofRealHom) *ᵥ w) :=
                (Matrix.dotProduct_mulVec (star w) (B.map Complex.ofRealHom) w).symm
      have hdot_real : star (star w ⬝ᵥ w) = star w ⬝ᵥ w :=
        (Matrix.star_dotProduct w w).symm
      rw [hw_eig, dotProduct_smul, smul_eq_mul, star_mul', hdot_real] at hself
      have hz_conj : star z = z := mul_right_cancel₀ hdot_ne hself
      have him_eq := congr_arg Complex.im hz_conj
      simp only [Complex.star_def, Complex.conj_im] at him_eq
      linarith
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz_eq]
    obtain ⟨v, hv_ne, hv_eig⟩ :=
      (Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec B z.re).mp
        (hz_eq ▸ (by
          rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, Matrix.charpoly_toLin']
          rw [haeval, ← Polynomial.IsRoot.def, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
            Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
          exact ⟨w, hw_ne, hw_eig⟩))
    have hmem_real : z.re ∈ spectrum ℝ B :=
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul (A := B) (μ := z.re)).mpr ⟨v, hv_ne, hv_eig⟩
    rw [hB.spectrum_real_eq_range_eigenvalues] at hmem_real
    obtain ⟨i, hi⟩ := hmem_real
    exact ⟨i, congr_arg Complex.ofReal hi⟩
  · rintro ⟨i, rfl⟩
    let v : ι → ℝ := (hB.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm := hB.eigenvectorBasis.norm_eq_one i
      have hv0 : hB.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      rw [hv0, norm_zero] at hnorm
      exact one_ne_zero hnorm.symm
    have hv_eig : B *ᵥ v = hB.eigenvalues i • v := by
      simpa [v] using hB.mulVec_eigenvectorBasis i
    exact (Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec B (hB.eigenvalues i)).mpr
      ⟨v, hv_ne, hv_eig⟩

/-- Similarity invariance of the complexified spectrum: `D_t * H` and `D_t^{1/2} * H * D_t^{1/2}`
share the exact same complexified spectrum, so every eigenvalue of `D_t * H` is real when `H` is
symmetric and `0 < ε`. -/
theorem complexifiedSpectrum_preconditionedHessian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vHat : ι → ℝ) {ε : ℝ} (hε : 0 < ε) {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)) =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (symmPreconditionedHessian vHat ε H)) ∧
    ∀ z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)),
      z = (z.re : ℂ) := by
  have hsim := (preconditionedHessian_similarity vHat hε H).2.2
  have hconj : (precondConjEquiv vHat hε).conj
      (Matrix.toLin' (symmPreconditionedHessian vHat ε H)) =
      Matrix.toLin' (adamPreconditioner vHat ε * H) := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rw [LinearEquiv.conj_apply]
    dsimp [precondConjEquiv]
    rw [hsim, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hspec_eq : Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)) =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (symmPreconditionedHessian vHat ε H)) :=
    Dynamics.complexifiedSpectrum_toLin'_conj (precondConjEquiv vHat hε)
      (symmPreconditionedHessian vHat ε H) (adamPreconditioner vHat ε * H) hconj
  refine ⟨hspec_eq, fun z hz ↦ ?_⟩
  rw [hspec_eq, mem_complexifiedSpectrum_symm_iff (isHermitian_symmPreconditionedHessian vHat ε hH)]
    at hz
  rcases hz with ⟨i, rfl⟩
  simp

/-- Existence of the greatest real eigenvalue `λ_max(D_t H_t)` and a corresponding nonzero real
eigenvector `u` for `D_t * H` whenever `ι` is nonempty, `0 < ε`, and `H` is symmetric. -/
theorem exists_maxRealEigenvalue_preconditionedHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (vHat : ι → ℝ) {ε : ℝ} (hε : 0 < ε) {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ lamMax : ℝ,
      IsGreatest
        {r : ℝ | (r : ℂ) ∈
          Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H))}
        lamMax ∧
      ∃ u : ι → ℝ, u ≠ 0 ∧ (adamPreconditioner vHat ε * H) *ᵥ u = lamMax • u := by
  have hsymm := isHermitian_symmPreconditionedHessian vHat ε hH
  have hspec_eq := (complexifiedSpectrum_preconditionedHessian_eq vHat hε hH).1
  have hreal_iff : ∀ r : ℝ,
      (r : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)) ↔
        ∃ i : ι, hsymm.eigenvalues i = r := fun r ↦ by
    rw [hspec_eq, mem_complexifiedSpectrum_symm_iff hsymm]
    exact exists_congr fun i ↦ Complex.ofReal_inj
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ hsymm.eigenvalues
    Finset.univ_nonempty
  set lamMax : ℝ := hsymm.eigenvalues iMax
  have hgreatest : IsGreatest
      {r : ℝ | (r : ℂ) ∈
        Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H))}
      lamMax := by
    refine ⟨(hreal_iff lamMax).mpr ⟨iMax, rfl⟩, ?_⟩
    rintro r hr
    obtain ⟨i, rfl⟩ := (hreal_iff r).mp hr
    exact hiMax i (Finset.mem_univ i)
  have hmem : (lamMax : ℂ) ∈
      Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)) :=
    hgreatest.1
  obtain ⟨u, hu_ne, hu_mul⟩ :=
    (Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec
      (adamPreconditioner vHat ε * H) lamMax).mp hmem
  exact ⟨lamMax, hgreatest, u, hu_ne, hu_mul⟩

/-- Block state-transition matrix on `(δ_{t+1}, δ_t)` for the frozen linearized Adam perturbation
recurrence `δ_{t+2} = ((1 + β₁) I - η (1 - β₁) D_t H_t) δ_{t+1} - β₁ δ_t`. -/
noncomputable def adamFrozenLinearMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (vHat : ι → ℝ) (η β₁ ε : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    ((1 + β₁) • (1 : Matrix ι ι ℝ) - (η * (1 - β₁)) • (adamPreconditioner vHat ε * H))
    (-β₁ • (1 : Matrix ι ι ℝ))
    (1 : Matrix ι ι ℝ)
    0

/-- Definitional unfolding of `adamFrozenLinearMatrix`. -/
theorem adamFrozenLinearMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (vHat : ι → ℝ) (η β₁ ε : ℝ) :
    adamFrozenLinearMatrix H vHat η β₁ ε =
      Matrix.fromBlocks
        ((1 + β₁) • (1 : Matrix ι ι ℝ) - (η * (1 - β₁)) • (adamPreconditioner vHat ε * H))
        (-β₁ • (1 : Matrix ι ι ℝ))
        (1 : Matrix ι ι ℝ)
        0 := by rfl

/-- Exact matrix-vector evolution of frozen preconditioned momentum perturbations:
if `δ_{t+1} = δ_t - η (D_t *ᵥ m_t)` and `m_{t+1} = β₁ m_t + (1 - β₁) (H *ᵥ δ_{t+1})`, then
`Sum.elim (δ (t + 2)) (δ (t + 1))` advances by `adamFrozenLinearMatrix H vHat η β₁ ε`. -/
theorem adamFrozenLinearRecurrence_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (vHat : ι → ℝ) (η β₁ ε : ℝ) (δ m : ℕ → ι → ℝ)
    (hm : ∀ t : ℕ, m (t + 1) = β₁ • m t + (1 - β₁) • (H *ᵥ δ (t + 1)))
    (hδ : ∀ t : ℕ, δ (t + 1) = δ t - η • (adamPreconditioner vHat ε *ᵥ m t)) (t : ℕ) :
    Sum.elim (δ (t + 2)) (δ (t + 1)) =
      adamFrozenLinearMatrix H vHat η β₁ ε *ᵥ Sum.elim (δ (t + 1)) (δ t) := by
  let D : Matrix ι ι ℝ := adamPreconditioner vHat ε
  let mTilde : ℕ → ι → ℝ := fun s ↦ D *ᵥ m s
  have hmTilde : ∀ s : ℕ, mTilde (s + 1) = β₁ • mTilde s + (1 - β₁) • ((D * H) *ᵥ δ (s + 1)) := by
    intro s
    dsimp [mTilde, D]
    rw [hm s, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hδTilde : ∀ s : ℕ, δ (s + 1) = δ s - η • mTilde s := hδ
  have helim :=
    momentumElimination_recurrence (Matrix.toLin' (D * H)) η β₁ δ mTilde hmTilde hδTilde t
  rw [adamFrozenLinearMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.toLin'_apply, Sum.elim_comp_inl, Sum.elim_comp_inr] at helim ⊢
  congr 1
  · rw [helim, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    dsimp [D]
    module
  · simp

private lemma adamFrozenLinearMatrix_eigenvector_of_mode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (vHat : ι → ℝ) (η β₁ ε lam r : ℝ) (u : ι → ℝ)
    (hu : (adamPreconditioner vHat ε * H) *ᵥ u = lam • u)
    (hr : (adamCharacteristicPoly β₁ η lam).eval r = 0) :
    adamFrozenLinearMatrix H vHat η β₁ ε *ᵥ Sum.elim (r • u) u = r • Sum.elim (r • u) u := by
  rw [adamCharacteristicPoly_eval] at hr
  rw [adamFrozenLinearMatrix_def, Matrix.fromBlocks_mulVec]
  ext x
  rcases x with i | i
  · have h1 : (((1 + β₁) • (1 : Matrix ι ι ℝ) -
        (η * (1 - β₁)) • (adamPreconditioner vHat ε * H)) *ᵥ (r • u)) i =
        (1 + β₁) * (r * u i) - (η * (1 - β₁)) * (r * (lam * u i)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, hu]
      simp [smul_eq_mul]
    have h2 : ((-β₁ • (1 : Matrix ι ι ℝ)) *ᵥ u) i = -(β₁ * u i) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [smul_eq_mul]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h1, h2]
    linear_combination -(u i) * hr
  · simp

/-- **Local Instability Condition for Frozen Adam**:
for symmetric Hessian `H`, preconditioner `D_t = diag((√v̂_t + ε)⁻¹)` with `0 < ε`, `0 < η`,
`0 ≤ β₁ < 1`, every complex eigenvalue of `D_t H` is real, and if
`((1 - β₁) / (1 + β₁)) * λ_max(D_t H) > 2 / η`,
then the frozen linearized Adam state-transition matrix `adamFrozenLinearMatrix H vHat η β₁ ε` has a
real eigenvalue `r < -1` (hence is not Schur stable), and there exists a nonzero vector `u` and
an exponentially growing trajectory `δ_t = r ^ t • u` of the exact frozen linearized Adam
recurrence. -/
theorem adam_local_instability_of_maxEigenvalue_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (vHat : ι → ℝ)
    {η β₁ ε lamMax : ℝ} (hη : 0 < η) (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hε : 0 < ε)
    (hmax : IsGreatest
      {r : ℝ | (r : ℂ) ∈
        Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H))}
      lamMax)
    (hgt : 2 / η < ((1 - β₁) / (1 + β₁)) * lamMax) :
    (∀ z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)),
      z = (z.re : ℂ)) ∧
    ∃ r : ℝ, r < -1 ∧
      (r : ℂ) ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (adamFrozenLinearMatrix H vHat η β₁ ε)) ∧
      ¬ (adamFrozenLinearMatrix H vHat η β₁ ε).IsSchurStable ∧
      ∃ u : ι → ℝ, u ≠ 0 ∧
        ∀ t : ℕ,
          adamFrozenLinearMatrix H vHat η β₁ ε *ᵥ Sum.elim ((r ^ (t + 1)) • u) ((r ^ t) • u) =
            Sum.elim ((r ^ (t + 2)) • u) ((r ^ (t + 1)) • u) := by
  have hreal := (complexifiedSpectrum_preconditionedHessian_eq vHat hε hH).2
  obtain ⟨u, hu_ne, hu_mul⟩ :=
    (Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec
      (adamPreconditioner vHat ε * H) lamMax).mp hmax.1
  obtain ⟨r, hr_lt, hr_root, _⟩ := jury_adam_instability_of_gt hβ1_0 hβ1_1 hη hgt
  let w : ι ⊕ ι → ℝ := Sum.elim (r • u) u
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hu_ne
    ext i
    simpa [w] using congr_fun hw0 (Sum.inr i)
  have hw_eig : adamFrozenLinearMatrix H vHat η β₁ ε *ᵥ w = r • w :=
    adamFrozenLinearMatrix_eigenvector_of_mode H vHat η β₁ ε lamMax r u hu_mul hr_root
  have hmem : (r : ℂ) ∈
      Dynamics.complexifiedSpectrum (Matrix.toLin' (adamFrozenLinearMatrix H vHat η β₁ ε)) :=
    (Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec
      (adamFrozenLinearMatrix H vHat η β₁ ε) r).mpr ⟨w, hw_ne, hw_eig⟩
  have hnot_schur : ¬ (adamFrozenLinearMatrix H vHat η β₁ ε).IsSchurStable := by
    intro hschur
    have hspec_mem : (r : ℂ) ∈
        spectrum ℂ ((adamFrozenLinearMatrix H vHat η β₁ ε).map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map]
      have haeval := (Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly
        (adamFrozenLinearMatrix H vHat η β₁ ε) (r : ℂ)).mp hmem
      have hmap_eq : (algebraMap ℝ ℂ : ℝ →+* ℂ) = Complex.ofRealHom := rfl
      rw [Polynomial.eval_map, ← hmap_eq, ← Polynomial.aeval_def]
      exact haeval
    have hspec_lt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur
      (r : ℂ) hspec_mem
    rw [Complex.norm_real, Real.norm_eq_abs] at hspec_lt
    linarith [abs_lt.mp hspec_lt]
  refine ⟨hreal, r, hr_lt, hmem, hnot_schur, u, hu_ne, fun t ↦ ?_⟩
  have hpow : Sum.elim ((r ^ (t + 1)) • u) ((r ^ t) • u) = (r ^ t) • w := by
    ext x
    rcases x with i | i
    · simp only [w, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, pow_succ]; ring
    · simp [w]
  have hpow2 : Sum.elim ((r ^ (t + 2)) • u) ((r ^ (t + 1)) • u) = (r ^ (t + 1)) • w := by
    ext x
    rcases x with i | i
    · simp only [w, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, pow_succ]; ring
    · simp [w]
  rw [hpow, hpow2, Matrix.mulVec_smul, hw_eig, smul_smul, pow_succ]

/-- **Local Stability Condition for Frozen Adam**:
for positive-definite Hessian `H`, preconditioner `D_t = diag((√v̂_t + ε)⁻¹)` with `0 < ε`, `0 < η`,
`0 ≤ β₁ < 1`, if
`((1 - β₁) / (1 + β₁)) * λ_max(D_t H) < 2 / η`,
then every complex eigenvalue of `adamFrozenLinearMatrix H vHat η β₁ ε` has modulus strictly less
than `1` and `(adamFrozenLinearMatrix H vHat η β₁ ε).IsSchurStable`. -/
theorem adam_local_stability_of_maxEigenvalue_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosDef) (vHat : ι → ℝ)
    {η β₁ ε lamMax : ℝ} (hη : 0 < η) (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hε : 0 < ε)
    (hmax : IsGreatest
      {r : ℝ | (r : ℂ) ∈
        Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H))}
      lamMax)
    (hlt : ((1 - β₁) / (1 + β₁)) * lamMax < 2 / η) :
    (adamFrozenLinearMatrix H vHat η β₁ ε).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro z hz
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
  obtain ⟨w, hw_ne, hw_mul⟩ := hz
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; exact zero_lt_one
  let w₁ : ι → ℂ := fun i ↦ w (Sum.inl i)
  let w₂ : ι → ℂ := fun i ↦ w (Sum.inr i)
  have hw_eq : w = Sum.elim w₁ w₂ := funext fun x ↦ by rcases x with i | i <;> rfl
  have hmap_def : (adamFrozenLinearMatrix H vHat η β₁ ε).map Complex.ofRealHom =
      Matrix.fromBlocks
        (((1 + β₁ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
          ((η * (1 - β₁) : ℝ) : ℂ) • ((adamPreconditioner vHat ε * H).map Complex.ofRealHom))
        (-(((β₁ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)))
        (1 : Matrix ι ι ℂ)
        0 := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [adamFrozenLinearMatrix_def, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    · simp only [adamFrozenLinearMatrix_def, Matrix.map_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    · simp only [adamFrozenLinearMatrix_def, Matrix.map_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    · simp [adamFrozenLinearMatrix_def]
  rw [hw_eq, hmap_def, Matrix.fromBlocks_mulVec] at hw_mul
  have hw1_eq : w₁ = z • w₂ := by
    ext i
    have hbot := congr_fun hw_mul (Sum.inr i)
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul] at hbot
    simp [w₁, w₂, hbot]
  have hw2_ne : w₂ ≠ 0 := by
    intro hw2_0
    apply hw_ne
    rw [hw_eq, hw1_eq, hw2_0, smul_zero]
    ext x; rcases x with i | i <;> rfl
  have htop : (((1 + β₁ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ((η * (1 - β₁) : ℝ) : ℂ) • ((adamPreconditioner vHat ε * H).map Complex.ofRealHom)) *ᵥ w₁ +
      (-(((β₁ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) *ᵥ w₂ = z • w₁ := by
    ext i
    have h := congr_fun hw_mul (Sum.inl i)
    simpa [w₁, w₂] using h
  rw [hw1_eq] at htop
  have hηβ_ne : ((η * (1 - β₁) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hη (sub_pos.mpr hβ1_1)).ne'
  let μ : ℂ :=
    -((z ^ 2 - ((1 + β₁ : ℝ) : ℂ) * z + (β₁ : ℂ)) / (z * ((η * (1 - β₁) : ℝ) : ℂ)))
  have hDH_eig : ((adamPreconditioner vHat ε * H).map Complex.ofRealHom) *ᵥ w₂ = μ • w₂ := by
    ext i
    have hi := congr_fun htop i
    rw [Pi.add_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
    dsimp [μ]
    field_simp [hz0, hηβ_ne]
    push_cast at hi ⊢
    linear_combination -hi
  have hμ_spec :
      μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)) := by
    rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, Matrix.charpoly_toLin']
    have haeval : Polynomial.aeval μ (adamPreconditioner vHat ε * H).charpoly =
        ((adamPreconditioner vHat ε * H).map Complex.ofRealHom).charpoly.eval μ := by
      rw [Matrix.charpoly_map, Polynomial.aeval_def, ← Polynomial.eval_map]; rfl
    rw [haeval, ← Polynomial.IsRoot.def, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨w₂, hw2_ne, hDH_eig⟩
  have hμ_real := (complexifiedSpectrum_preconditionedHessian_eq vHat hε hH.isHermitian).2 μ hμ_spec
  set lam : ℝ := μ.re
  have hlam_mem : (lam : ℂ) ∈
      Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat ε * H)) := by
    rwa [← hμ_real]
  have hlam_pos : 0 < lam := by
    have hsymm_pd := posDef_symmPreconditionedHessian vHat hε hH
    have hspec_eq := (complexifiedSpectrum_preconditionedHessian_eq vHat hε hH.isHermitian).1
    have hmem_symm : (lam : ℂ) ∈
        Dynamics.complexifiedSpectrum (Matrix.toLin' (symmPreconditionedHessian vHat ε H)) :=
      hspec_eq ▸ hlam_mem
    obtain ⟨i, hi⟩ :=
      (mem_complexifiedSpectrum_symm_iff hsymm_pd.isHermitian (lam : ℂ)).mp hmem_symm
    have hi_real : hsymm_pd.isHermitian.eigenvalues i = lam := Complex.ofReal_injective hi
    rw [← hi_real]
    exact hsymm_pd.eigenvalues_pos i
  have hlam_le : lam ≤ lamMax := hmax.2 hlam_mem
  have h1mβ_nn : 0 ≤ (1 - β₁) / (1 + β₁) :=
    div_nonneg (sub_nonneg.mpr hβ1_1.le) (by linarith)
  have hlam_lt : ((1 - β₁) / (1 + β₁)) * lam < 2 / η :=
    (mul_le_mul_of_nonneg_left hlam_le h1mβ_nn).trans_lt hlt
  have hschur_mode := (jury_adam_stability_iff hβ1_0 hβ1_1 hη hlam_pos).mpr hlam_lt
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hschur_mode
  refine hschur_mode z ?_
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.charpoly_map, charpoly_heavyBallCompanion_eq]
  have heval : ((adamCharacteristicPoly β₁ η lam).map Complex.ofRealHom).eval z = 0 := by
    simp only [adamCharacteristicPoly_def, Polynomial.eval_map, Polynomial.eval₂_add,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    have hμ_eq : μ = (lam : ℂ) := hμ_real
    dsimp [μ] at hμ_eq
    have hcross : z ^ 2 - ((1 + β₁ : ℝ) : ℂ) * z + (β₁ : ℂ) =
        -((lam : ℂ) * (z * ((η * (1 - β₁) : ℝ) : ℂ))) := by
      rw [← hμ_eq]
      field_simp [hz0, hηβ_ne]
    change z ^ 2 - ((1 + β₁ - η * (1 - β₁) * lam : ℝ) : ℂ) * z + (β₁ : ℂ) = 0
    push_cast at hcross ⊢
    linear_combination hcross
  simpa only [Polynomial.eval_map] using heval

/-- Concrete 2D anisotropic witness: for the non-diagonal positive-definite Hessian
`H = [[2, 2], [2, 8]]` and anisotropic second-moment vector `vHat = ![0, 9]` with `ε = 1`, the
preconditioned operator `D_t H_t = [[2, 2], [1/2, 2]]` is non-symmetric (`(D_t H_t)_{0,1} = 2 ≠
1/2 = (D_t H_t)_{1,0}`), yet has real spectrum `{1, 3}` with greatest eigenvalue `3`, making
frozen Adam Schur stable at `(η, β₁) = (1, 1 / 2)` and unstable with a real root `r < -1` at
`(η, β₁) = (3, 1 / 2)`. -/
theorem witness_adam_local_2d_anisotropic :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 8
    let vHat : Fin 2 → ℝ := ![0, 9]
    H.PosDef ∧
    (adamPreconditioner vHat 1 * H) 0 1 ≠ (adamPreconditioner vHat 1 * H) 1 0 ∧
    IsGreatest
      {r : ℝ | (r : ℂ) ∈
        Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat 1 * H))} 3 ∧
    (adamFrozenLinearMatrix H vHat 1 (1 / 2) 1).IsSchurStable ∧
    ¬ (adamFrozenLinearMatrix H vHat 3 (1 / 2) 1).IsSchurStable := by
  intro H vHat
  have hH_symm : H.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH_pd : H.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH_symm, fun x hx ↦ ?_⟩
    have hnot : ¬ (x 0 = 0 ∧ x 1 = 0) := by
      rintro ⟨h0, h1⟩
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, H,
      Matrix.of_apply]
    have hsq : 2 * (x 0 + x 1) ^ 2 + 6 * x 1 ^ 2 =
        x 0 * (2 * x 0 + 2 * x 1) + x 1 * (2 * x 0 + 8 * x 1) := by ring
    rw [← hsq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hnot ⟨h0, hx1⟩
      have hp : 0 < (x 0 + x 1) ^ 2 := by rw [hx1, add_zero]; exact sq_pos_of_ne_zero hx0
      nlinarith [sq_nonneg (x 1)]
    · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (x 0 + x 1)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDH00 : (adamPreconditioner vHat 1 * H) 0 0 = 2 := by
    simp [Matrix.mul_apply, vHat, H]
  have hDH01 : (adamPreconditioner vHat 1 * H) 0 1 = 2 := by
    simp [Matrix.mul_apply, vHat, H]
  have hDH10 : (adamPreconditioner vHat 1 * H) 1 0 = 1 / 2 := by
    simp [Matrix.mul_apply, vHat, H, h9]; norm_num
  have hDH11 : (adamPreconditioner vHat 1 * H) 1 1 = 2 := by
    simp [Matrix.mul_apply, vHat, H, h9]; norm_num
  have hnonsymm : (adamPreconditioner vHat 1 * H) 0 1 ≠ (adamPreconditioner vHat 1 * H) 1 0 := by
    rw [hDH01, hDH10]; norm_num
  have hmax : IsGreatest
      {r : ℝ | (r : ℂ) ∈
        Dynamics.complexifiedSpectrum (Matrix.toLin' (adamPreconditioner vHat 1 * H))} 3 := by
    refine ⟨?_, ?_⟩
    · refine (Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec
        (adamPreconditioner vHat 1 * H) 3).mpr ⟨![2, 1], ?_, ?_⟩
      · intro h0; have := congr_fun h0 0; norm_num at this
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hDH00, hDH01]; norm_num
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hDH10, hDH11]; norm_num
    · intro r hr
      rw [Set.mem_ofPred_eq, Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly,
        Matrix.charpoly_toLin'] at hr
      have hchar : Polynomial.eval r (adamPreconditioner vHat 1 * H).charpoly =
          (r - 3) * (r - 1) := by
        rw [Matrix.eval_charpoly, Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, hDH00, hDH01, hDH10, hDH11, zero_sub]
        ring
      have haeval : Polynomial.aeval (r : ℂ) (adamPreconditioner vHat 1 * H).charpoly =
          ((Polynomial.eval r (adamPreconditioner vHat 1 * H).charpoly : ℝ) : ℂ) := by
        simpa using Polynomial.aeval_algebraMap_apply ℂ r (adamPreconditioner vHat 1 * H).charpoly
      rw [haeval, hchar] at hr
      have hreal : (r - 3) * (r - 1) = 0 := Complex.ofReal_eq_zero.mp hr
      rcases mul_eq_zero.mp hreal with h3 | h1 <;> linarith
  have hstab : (adamFrozenLinearMatrix H vHat 1 (1 / 2) 1).IsSchurStable :=
    adam_local_stability_of_maxEigenvalue_lt H hH_pd vHat zero_lt_one (by norm_num) (by norm_num)
      zero_lt_one hmax (by norm_num)
  have hinstab : ¬ (adamFrozenLinearMatrix H vHat 3 (1 / 2) 1).IsSchurStable :=
    (adam_local_instability_of_maxEigenvalue_gt H hH_symm vHat (by norm_num) (by norm_num)
      (by norm_num) zero_lt_one hmax (by norm_num)).2.choose_spec.2.2.1
  exact ⟨hH_pd, hnonsymm, hmax, hstab, hinstab⟩

end Papers.arxiv_2609_18314
