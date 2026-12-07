module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14695.RidgeInfluenceScaling
public import Papers.arxiv_2610_14695.RidgeResolvent
public import Papers.arxiv_2610_14695.RepresenterInfluence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ridge Influence Variance Scaling and Optimal Tuning

This module formalizes uniform small-`s` ridge variance scaling (Proposition 5.2,
eq. (23), Appendix C.5) and optimal ridge tuning analysis
(eq. (24), Section 5.7) of Michael Bücker's "The price of a weak shadow
variable: inference under nonignorable missingness as relevance vanishes" (`arXiv:2610.14695v3`),
building on `RidgeInfluenceScaling`:

- **Uniform small-`s` scaling with `ρ`-cancellation (`ridgeRepresenterIF_scaling_uniform`)**:
  combining `resolvent_schur_bound_uniform` and `orders_popEstimatingFn` under `relevanceSieve`
  to eliminate `λ / s` in favor of `ρ`-free bounds in `O(s / (s₂ - λ) + s + λ / ρ)` and
  `O(λ / s₂ + λ / ρ)`.
- **Optimal ridge tuning (eq. (24))**: `mseSurrogate`, `optimalRidgeApprox`,
  `existsUnique_mseSurrogate_minimizer` (quartic first-order condition),
  `isMinOn_mseSurrogate_iff_quartic`, `lamStar_div_optimalRidgeApprox_bounds`,
  `optimalRidgeApprox_eq_forms`, and `drifting_optimalRidgeApprox_eq`.

See `README.md` (`## Formalization Notes`) for the exact hypotheses and remainder terms in
Proposition 5.2. All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory ENNReal

/-! ### 3. Uniform Small-`s` Scaling with `ρ`-Cancellation (Proposition 5.2) -/

section UniformScaling

private lemma spectralNorm_submatrix_row_le {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    [DecidableEq κ] (A : Matrix α κ ℝ) (e : β ≃ α) :
    Matrix.spectralNorm (A.submatrix e id) ≤ Matrix.spectralNorm A := by
  refine (Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)).mpr fun x ↦
    le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Matrix.spectralNorm_nonneg A) (norm_nonneg x)) ?_
  have hact : ‖(A.submatrix e id).toEuclideanLin x‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    refine Fintype.sum_equiv e _ _ fun b ↦ congrArg (· ^ 2) ?_
    change (A.submatrix e id *ᵥ x.ofLp) b = (A *ᵥ x.ofLp) (e b)
    simp [Matrix.mulVec, dotProduct]
  rw [hact]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm A x) 2

private lemma spectralNorm_submatrix_sq_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℝ) (e : β ≃ α) :
    Matrix.spectralNorm (A.submatrix e e) ≤ Matrix.spectralNorm A := by
  refine (Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)).mpr fun x ↦
    le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Matrix.spectralNorm_nonneg A) (norm_nonneg x)) ?_
  let y : EuclideanSpace ℝ α := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, y, Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun a ↦ by simp
  have hact : ‖(A.submatrix e e).toEuclideanLin x‖ ^ 2 = ‖A.toEuclideanLin y‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    refine Fintype.sum_equiv e _ _ fun b ↦ congrArg (· ^ 2) ?_
    change (A.submatrix e e *ᵥ x.ofLp) b = (A *ᵥ y.ofLp) (e b)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e _ _ fun b' ↦ by simp [y]
  rw [hact, mul_pow, ← hy, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm A y) 2

private lemma norm_toLp_perm_eq {α β : Type*} [Fintype α] [Fintype β] (v : α → ℝ) (e : α ≃ β) :
    ‖WithLp.toLp 2 (v ∘ e.symm)‖ = ‖WithLp.toLp 2 v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Function.comp_apply]
    exact Fintype.sum_equiv e.symm (fun b ↦ v (e.symm b) ^ 2) (fun a ↦ v a ^ 2) fun _ ↦ rfl)

private lemma finEquiv_ridge_identities {Ω α β κ B : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (P : Measure Ω) (R : Ω → ℝ)
    (a b : Ω → α → ℝ) (ψ : Ω → B → κ → ℝ) (lam : ℝ) (β₀ : B) (e : α ≃ β) :
    let af := fun ω ↦ a ω ∘ e.symm; let bf := fun ω ↦ b ω ∘ e.symm
    designMatrix P R af bf = (designMatrix P R a b).submatrix e.symm e.symm ∧
    rhsMatrix P R af ψ β₀ = (rhsMatrix P R a ψ β₀).submatrix e.symm id ∧
    ridgeRepresenterWeight P R af bf lam = ridgeRepresenterWeight P R a b lam ∘ e.symm ∧
    representerWeight P R af bf = representerWeight P R a b ∘ e.symm ∧
    ridgeRepresenterIF P R af bf ψ lam β₀ = ridgeRepresenterIF P R a b ψ lam β₀ := by
  dsimp only
  have hM : designMatrix P R (fun ω ↦ a ω ∘ e.symm) (fun ω ↦ b ω ∘ e.symm) =
      (designMatrix P R a b).submatrix e.symm e.symm := rfl
  have hr : rhsMatrix P R (fun ω ↦ a ω ∘ e.symm) ψ β₀ =
      (rhsMatrix P R a ψ β₀).submatrix e.symm id := rfl
  have hv : missingSieveMean P R (fun ω ↦ b ω ∘ e.symm) = missingSieveMean P R b ∘ e.symm := rfl
  have hinv : ∀ l : ℝ, (designMatrix P R (fun ω ↦ a ω ∘ e.symm) (fun ω ↦ b ω ∘ e.symm) +
      l • (1 : Matrix β β ℝ))⁻¹ =
      ((designMatrix P R a b + l • (1 : Matrix α α ℝ))⁻¹).submatrix e.symm e.symm := fun l ↦ by
    have h1 : designMatrix P R (fun ω ↦ a ω ∘ e.symm) (fun ω ↦ b ω ∘ e.symm) +
        l • (1 : Matrix β β ℝ) = (designMatrix P R a b + l • 1).submatrix e.symm e.symm := by
      ext i j; by_cases h : i = j <;> simp [hM, h, e.symm.injective.eq_iff]
    rw [h1, Matrix.inv_submatrix_equiv]
  have hwt : ∀ l : ℝ, ridgeRepresenterWeight P R (fun ω ↦ a ω ∘ e.symm)
      (fun ω ↦ b ω ∘ e.symm) l = ridgeRepresenterWeight P R a b l ∘ e.symm := fun l ↦ by
    ext i
    simp only [ridgeRepresenterWeight_apply, hinv l, hv, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hΘ : ridgeRepresenterCoeff P R (fun ω ↦ a ω ∘ e.symm) (fun ω ↦ b ω ∘ e.symm) ψ lam β₀ =
      (ridgeRepresenterCoeff P R a b ψ lam β₀).submatrix e.symm id := by
    rw [ridgeRepresenterCoeff_def, hinv lam, hr,
      Matrix.submatrix_mul_equiv _ _ e.symm e.symm id]; rfl
  refine ⟨hM, hr, hwt lam, by simpa using hwt 0, funext fun ω ↦ funext fun j ↦ ?_⟩
  simp only [ridgeRepresenterIF_apply, representerIFVec_apply, hΘ, hwt lam]
  have hdot : (a ω ∘ e.symm) ⬝ᵥ (ridgeRepresenterWeight P R a b lam ∘ e.symm) =
      a ω ⬝ᵥ ridgeRepresenterWeight P R a b lam := Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hmv : (((ridgeRepresenterCoeff P R a b ψ lam β₀).submatrix e.symm id)ᵀ *ᵥ
      (b ω ∘ e.symm)) j = ((ridgeRepresenterCoeff P R a b ψ lam β₀)ᵀ *ᵥ b ω) j :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hdot, hmv]

private lemma memLp_toLp_perm_le {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    {P : Measure Ω} {f : Ω → α → ℝ} (hf : MemLp f 4 P) (e : α ≃ β) :
    MemLp (fun ω ↦ f ω ∘ e.symm) 4 P ∧
      (eLpNorm (fun ω ↦ WithLp.toLp 2 (f ω ∘ e.symm)) 4 P).toReal ≤
        (eLpNorm (fun ω ↦ WithLp.toLp 2 (f ω)) 4 P).toReal := by
  have hm : MemLp (fun ω ↦ f ω ∘ e.symm) 4 P :=
    memLp_pi_iff.mpr fun b ↦ memLp_pi_iff.mp hf (e.symm b)
  have hle : eLpNorm (fun ω ↦ WithLp.toLp 2 (f ω ∘ e.symm)) 4 P ≤
      eLpNorm (fun ω ↦ WithLp.toLp 2 (f ω)) 4 P := by
    refine eLpNorm_mono_ae (memLp_toLp_of_pi hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_toLp_perm_eq]
  exact ⟨hm, ENNReal.toReal_mono (memLp_toLp_of_pi hf).eLpNorm_lt_top.ne hle⟩

private lemma memLp_four_relevanceSieve_le {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (hb₀ : MemLp b₀ 4 P) (hSk : MemLp (fun ω j ↦ S ω * k ω j) 4 P)
    (hνk : MemLp (fun ω j ↦ ν ω * k ω j) 4 P) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    MemLp (relevanceSieve ρ S ν b₀ k) 4 P ∧
      (eLpNorm (fun ω ↦ WithLp.toLp 2 (relevanceSieve ρ S ν b₀ k ω)) 4 P).toReal ≤
        (eLpNorm (fun ω ↦ WithLp.toLp 2 (Sum.elim (b₀ ω) (0 : Fin d₂ → ℝ))) 4 P).toReal +
        (eLpNorm (fun ω ↦ WithLp.toLp 2
          (Sum.elim (0 : Fin d₁ → ℝ) (fun j ↦ S ω * k ω j))) 4 P).toReal +
        (eLpNorm (fun ω ↦ WithLp.toLp 2
          (Sum.elim (0 : Fin d₁ → ℝ) (fun j ↦ ν ω * k ω j))) 4 P).toReal := by
  let L₁ : (Fin d₁ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) :=
    ⟨{ toFun := fun v ↦ WithLp.toLp 2 (Sum.elim v (0 : Fin d₂ → ℝ))
       map_add' := fun _ _ ↦ by ext i; cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; cases i <;> simp },
      LinearMap.continuous_of_finiteDimensional _⟩
  let L₂ : (Fin d₂ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) :=
    ⟨{ toFun := fun w ↦ WithLp.toLp 2 (Sum.elim (0 : Fin d₁ → ℝ) w)
       map_add' := fun _ _ ↦ by ext i; cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; cases i <;> simp },
      LinearMap.continuous_of_finiteDimensional _⟩
  have h1 := L₁.comp_memLp' hb₀; have h2 := L₂.comp_memLp' hSk; have h3 := L₂.comp_memLp' hνk
  have heq : (fun ω ↦ WithLp.toLp 2 (relevanceSieve ρ S ν b₀ k ω)) = fun ω ↦
      ((⇑L₁ ∘ b₀) ω + (ρ • (⇑L₂ ∘ fun ω j ↦ S ω * k ω j)) ω) +
        (Real.sqrt (1 - ρ ^ 2) • (⇑L₂ ∘ fun ω j ↦ ν ω * k ω j)) ω := by
    ext ω i; rcases i with i | j <;> simp [L₁, L₂, relevanceParam_apply]; ring
  have hmLp : MemLp (fun ω ↦ WithLp.toLp 2 (relevanceSieve ρ S ν b₀ k ω)) 4 P := by
    rw [heq]; exact (h1.add (h2.const_smul ρ)).add (h3.const_smul (Real.sqrt (1 - ρ ^ 2)))
  have hm : MemLp (relevanceSieve ρ S ν b₀ k) 4 P :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d₁ ⊕ Fin d₂ ↦ ℝ)).toContinuousLinearMap.comp_memLp' hmLp
  have hsq_le : |Real.sqrt (1 - ρ ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith only [hρ_pos, hρ_le])
  have h2_smul : (eLpNorm (ρ • (⇑L₂ ∘ fun ω j ↦ S ω * k ω j)) 4 P).toReal ≤
      (eLpNorm (⇑L₂ ∘ fun ω j ↦ S ω * k ω j) 4 P).toReal := by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_pos hρ_pos]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hρ_le
  have h3_smul : (eLpNorm (Real.sqrt (1 - ρ ^ 2) •
      (⇑L₂ ∘ fun ω j ↦ ν ω * k ω j)) 4 P).toReal ≤
      (eLpNorm (⇑L₂ ∘ fun ω j ↦ ν ω * k ω j) 4 P).toReal := by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hsq_le
  have h12 : (eLpNorm (fun ω ↦ (⇑L₁ ∘ b₀) ω +
      (ρ • (⇑L₂ ∘ fun ω j ↦ S ω * k ω j)) ω) 4 P).toReal ≤
      (eLpNorm (⇑L₁ ∘ b₀) 4 P).toReal +
        (eLpNorm (⇑L₂ ∘ fun ω j ↦ S ω * k ω j) 4 P).toReal :=
    (eLpNorm_add_toReal_le (by norm_num) h1 (h2.const_smul ρ)).trans (add_le_add le_rfl h2_smul)
  have h123 : (eLpNorm (fun ω ↦ ((⇑L₁ ∘ b₀) ω +
        (ρ • (⇑L₂ ∘ fun ω j ↦ S ω * k ω j)) ω) +
        (Real.sqrt (1 - ρ ^ 2) • (⇑L₂ ∘ fun ω j ↦ ν ω * k ω j)) ω) 4 P).toReal ≤
      (eLpNorm (⇑L₁ ∘ b₀) 4 P).toReal +
        (eLpNorm (⇑L₂ ∘ fun ω j ↦ S ω * k ω j) 4 P).toReal +
        (eLpNorm (⇑L₂ ∘ fun ω j ↦ ν ω * k ω j) 4 P).toReal :=
    (eLpNorm_add_toReal_le (by norm_num) (h1.add (h2.const_smul ρ))
      (h3.const_smul (Real.sqrt (1 - ρ ^ 2)))).trans (add_le_add h12 h3_smul)
  rw [← heq] at h123
  exact ⟨hm, h123⟩

private lemma smin_le_spectralNorm {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (k : Fin d) :
    D.s k ≤ Matrix.spectralNorm M := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ D.U i k)
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ D.V j k)
  have hu : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    have h1 : (fun i ↦ D.U i k) ⬝ᵥ (fun i ↦ D.U i k) = 1 := by simpa using hD.dotProduct_col_U k k
    simpa [u, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, dotProduct, ← sq] using h1
  have hv : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    have h1 : (fun j ↦ D.V j k) ⬝ᵥ (fun j ↦ D.V j k) = 1 := by simpa using hD.dotProduct_col_V k k
    simpa [v, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, dotProduct, ← sq] using h1
  have hMv : M.toEuclideanLin v = D.s k • u := by
    ext i; change (M *ᵥ (fun j ↦ D.V j k)) i = _; rw [hD.mulVec_col_V k]; rfl
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm M v
  rw [hMv, norm_smul, Real.norm_of_nonneg (hD.2.2.1 k), hu, hv, mul_one, mul_one] at hle
  exact hle

private lemma uniform_scale_zero_factor {s s₂ M_ub cosθ lam ρ den C₁ C₂ C₃ C₄ C₅ C₆ : ℝ}
    (hs : 0 < s) (hs_s2 : s ≤ s₂) (hs_ub : s ≤ M_ub) (h0 : 0 ≤ lam) (h2l : 2 * lam ≤ s₂)
    (hlam_s2 : lam < s₂) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) (hden : 0 < den)
    (hden_ub : den ≤ 2 * s) (hcos : |cosθ| ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) :
    den * (C₁ * (lam / (s * (s₂ - lam))) + C₂ * (s₂⁻¹ * (lam / ρ)) +
        C₃ * (den⁻¹ * (lam / ρ)) + C₄ * (lam / ρ) +
        (lam * |cosθ| / den) * (C₅ * s₂⁻¹ + C₆)) ≤
      (4 * C₁ + C₅ + 2 * C₂ + C₃ + 2 * M_ub * C₄ + C₆ + 1) * (lam / s₂ + lam / ρ) := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs hs_s2
  have hs2l : 0 < s₂ - lam := sub_pos.mpr hlam_s2
  have hinv : (s₂ - lam)⁻¹ ≤ 2 / s₂ := by
    simpa using inv_anti₀ (half_pos hs₂) (by linarith : s₂ / 2 ≤ s₂ - lam)
  have ht1 : den * (C₁ * (lam / (s * (s₂ - lam)))) ≤ 4 * C₁ * (lam / s₂) := by
    calc den * (C₁ * (lam / (s * (s₂ - lam))))
        ≤ (2 * s) * (C₁ * (lam / (s * (s₂ - lam)))) :=
          mul_le_mul_of_nonneg_right hden_ub (by positivity [hC₁, h0, hs.le, hs2l.le])
      _ = 2 * C₁ * lam * (s₂ - lam)⁻¹ := by field_simp [hs.ne', hs2l.ne']
      _ ≤ 2 * C₁ * lam * (2 / s₂) := mul_le_mul_of_nonneg_left hinv (by positivity [hC₁, h0])
      _ = 4 * C₁ * (lam / s₂) := by ring
  have ht2 : den * (C₂ * (s₂⁻¹ * (lam / ρ))) ≤ 2 * C₂ * (lam / ρ) := by
    calc den * (C₂ * (s₂⁻¹ * (lam / ρ)))
        ≤ (2 * s) * (C₂ * (s₂⁻¹ * (lam / ρ))) :=
          mul_le_mul_of_nonneg_right hden_ub (by positivity [hC₂, hs₂.le, h0, hρ_pos.le])
      _ = 2 * C₂ * (s / s₂) * (lam / ρ) := by ring
      _ ≤ 2 * C₂ * 1 * (lam / ρ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((div_le_one hs₂).mpr hs_s2) (by positivity [hC₂])) (div_nonneg h0 hρ_pos.le)
      _ = 2 * C₂ * (lam / ρ) := by ring
  have ht3 : den * (C₃ * (den⁻¹ * (lam / ρ))) = C₃ * (lam / ρ) := by field_simp [hden.ne']
  have ht4 : den * (C₄ * (lam / ρ)) ≤ 2 * M_ub * C₄ * (lam / ρ) := by
    nlinarith [mul_nonneg hC₄ (div_nonneg h0 hρ_pos.le)]
  have ht5 : den * ((lam * |cosθ| / den) * (C₅ * s₂⁻¹ + C₆)) ≤
      C₅ * (lam / s₂) + C₆ * (lam / ρ) := by
    have heq : den * ((lam * |cosθ| / den) * (C₅ * s₂⁻¹ + C₆)) =
        |cosθ| * (C₅ * (lam / s₂) + C₆ * lam) := by field_simp [hden.ne']
    rw [heq]
    have hlam_ρ : lam ≤ lam / ρ := (le_div_iff₀ hρ_pos).mpr (by nlinarith)
    exact (mul_le_of_le_one_left (by positivity [hC₅, h0, hs₂.le, hC₆]) hcos).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlam_ρ hC₆))
  have hsum : den * (C₁ * (lam / (s * (s₂ - lam))) + C₂ * (s₂⁻¹ * (lam / ρ)) +
      C₃ * (den⁻¹ * (lam / ρ)) + C₄ * (lam / ρ) +
      (lam * |cosθ| / den) * (C₅ * s₂⁻¹ + C₆)) ≤
      (4 * C₁ + C₅) * (lam / s₂) + (2 * C₂ + C₃ + 2 * M_ub * C₄ + C₆) * (lam / ρ) := by linarith
  have hM0 : 0 ≤ M_ub := le_trans hs.le hs_ub
  have hA : 4 * C₁ + C₅ ≤ 4 * C₁ + C₅ + 2 * C₂ + C₃ + 2 * M_ub * C₄ + C₆ + 1 := by
    have : 0 ≤ 2 * C₂ + C₃ + 2 * M_ub * C₄ + C₆ + 1 := by positivity
    linarith
  have hB : 2 * C₂ + C₃ + 2 * M_ub * C₄ + C₆ ≤
      4 * C₁ + C₅ + 2 * C₂ + C₃ + 2 * M_ub * C₄ + C₆ + 1 := by
    have : 0 ≤ 4 * C₁ + C₅ + 1 := by positivity
    linarith
  exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_right hA (div_nonneg h0 hs₂.le))
    (mul_le_mul_of_nonneg_right hB (div_nonneg h0 hρ_pos.le))).trans_eq (by ring))

/-- **Uniform small-`s` scaling with `ρ`-cancellation** (Proposition 5.2,
eq. (23), Appendix C.5): under `relevanceSieve ρ S ν b₀ k`, combining
`resolvent_schur_bound_uniform` and `orders_popEstimatingFn` yields `ρ`-free constants `C_rem`,
`C_rel`, `C₀ > 0` (independent of `ρ, D, lam, n, τ_lb`) eliminating `λ/s` in favor of `λ/ρ`
for all `0 < ρ ≤ 1`, `0 ≤ cosθ`, `0 ≤ lam < min s (c_lam * ρ)`, and `2 λ² ≤ s (s₂ - λ)`. -/
theorem ridgeRepresenterIF_scaling_uniform {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ}
    {k : Ω → Fin d₂ → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hMt : IsUnit (tildeDesignMatrix P R a b₀ k S))
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb₀ : MemLp b₀ 4 P)
    (hSk : MemLp (fun ω j ↦ S ω * k ω j) 4 P)
    (hνk : MemLp (fun ω j ↦ ν ω * k ω j) 4 P)
    (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P) (H : Matrix κ κ ℝ) :
    let e := finSumFinEquiv (m := d₁) (n := d₂)
    let a_fin : Ω → Fin (d₁ + d₂) → ℝ := fun ω ↦ a ω ∘ e.symm
    let b_fin : ℝ → Ω → Fin (d₁ + d₂) → ℝ := fun ρ ω ↦ relevanceSieve ρ S ν b₀ k ω ∘ e.symm
    let M_tilde := tildeDesignMatrix P R a b₀ k S
    let v_tilde := tildeMissingSieveMean P R b₀ k S
    let k₁ : Fin (d₁ + d₂) := ⟨d₁ + d₂ - 1, by omega⟩
    let k₂ : Fin (d₁ + d₂) := ⟨d₁ + d₂ - 2, by omega⟩
    let c_lam : ℝ := (1 / 2 : ℝ) * (Matrix.spectralNorm M_tilde⁻¹)⁻¹
    0 < c_lam ∧
    ∃ C_rem C_rel C₀ : ℝ, 0 < C_rem ∧ 0 < C_rel ∧ 0 < C₀ ∧
      ∀ {ρ : ℝ} {D : Matrix.CompactSVD (d₁ + d₂) (d₁ + d₂) (d₁ + d₂)} {lam : ℝ},
        0 < ρ → ρ ≤ 1 →
        D.IsCompactSVD (designMatrix P R a_fin (b_fin ρ)) →
        Antitone D.s →
        0 ≤ svdCosTheta D k₁ →
        0 ≤ lam → lam < D.s k₁ → lam ≤ c_lam * ρ →
        2 * lam ^ 2 ≤ D.s k₁ * (D.s k₂ - lam) →
        designMatrix P R a (relevanceSieve ρ S ν b₀ k) =
          M_tilde * relevanceScaleMatrix d₁ d₂ ρ →
        missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
          relevanceScaleMatrix d₁ d₂ ρ *ᵥ v_tilde →
        popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ 0 β₀ = 0 →
        let M := designMatrix P R a (relevanceSieve ρ S ν b₀ k)
        let s := D.s k₁; let s₂ := D.s k₂; let cosθ := svdCosTheta D k₁
        let IF_lam : ℝ → Ω → EuclideanSpace ℝ κ := fun l ω ↦
          WithLp.toLp 2 (ridgeRepresenterIF P R a (relevanceSieve ρ S ν b₀ k) ψ l β₀ ω)
        let IF_lead : Ω → EuclideanSpace ℝ κ :=
          fun ω ↦ WithLp.toLp 2 (ridgeLeadIF P R a_fin (b_fin ρ) D k₁ ψ β₀ ω)
        let H_IF : ℝ → Ω → EuclideanSpace ℝ κ := fun l ω ↦
          WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a (relevanceSieve ρ S ν b₀ k) ψ l β₀ ω)
        let H_lead : Ω → EuclideanSpace ℝ κ :=
          fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeLeadIF P R a_fin (b_fin ρ) D k₁ ψ β₀ ω)
        let H_rem : Ω → EuclideanSpace ℝ κ :=
          fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRemIF P R a_fin (b_fin ρ) D k₁ ψ lam β₀ ω)
        let τ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lead)))
        let τ₀ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF 0))))
        let sd : ℕ → ℝ → ℝ := fun n l ↦
          Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF l))) / (n : ℝ))
        IsUnit (M + lam • 1) ∧ 0 < s + lam * cosθ ∧
        (let C_cross := Matrix.of fun i j ↦ cov[fun ω ↦ H_lead ω i, fun ω ↦ H_rem ω j; P]
         TauCeti.covMatrix (P.map (H_IF lam)) =
           (s + lam * cosθ)⁻¹ ^ 2 • TauCeti.covMatrix (P.map H_lead) +
           (s + lam * cosθ)⁻¹ • (C_cross + C_crossᵀ) +
           TauCeti.covMatrix (P.map H_rem)) ∧
        (eLpNorm (fun ω ↦ IF_lam lam ω - (s + lam * cosθ)⁻¹ • IF_lead ω) 2 P).toReal ≤
          C_rem * ((s₂ - lam)⁻¹ + 1 + (lam / ρ) * (s + lam * cosθ)⁻¹) ∧
        (∀ {n : ℕ} {τ_lb : ℝ}, 0 < n → 0 < τ_lb → τ_lb ≤ τ →
          |sd n lam / ((s + lam * cosθ)⁻¹ * τ / Real.sqrt (n : ℝ)) - 1| ≤
            (C_rel / τ_lb) * (s / s₂ + s + lam / ρ)) ∧
        (∀ {n : ℕ} {τ_lb : ℝ}, 0 < n → 0 < τ_lb → τ_lb ≤ s * τ₀ →
          |sd n lam / ((s / (s + lam * cosθ)) * sd n 0) - 1| ≤
            (C₀ / τ_lb) * (lam / s₂ + lam / ρ)) := by
  dsimp only
  set e := finSumFinEquiv (m := d₁) (n := d₂)
  set a_fin : Ω → Fin (d₁ + d₂) → ℝ := fun ω ↦ a ω ∘ e.symm
  set b_fin : ℝ → Ω → Fin (d₁ + d₂) → ℝ := fun ρ ω ↦ relevanceSieve ρ S ν b₀ k ω ∘ e.symm
  set M_tilde := tildeDesignMatrix P R a b₀ k S
  set v_tilde := tildeMissingSieveMean P R b₀ k S
  set q_tilde := M_tilde⁻¹ᵀ *ᵥ v_tilde
  set r := rhsMatrix P R a ψ β₀
  set k₁ : Fin (d₁ + d₂) := ⟨d₁ + d₂ - 1, by omega⟩
  set k₂ : Fin (d₁ + d₂) := ⟨d₁ + d₂ - 2, by omega⟩
  obtain ⟨hc_lam, h_ord, _⟩ := orders_popEstimatingFn (ψ := ψ) (β₀ := β₀) hd₁ hd₂ hMt
  obtain ⟨ha_fin, ha_le⟩ := memLp_toLp_perm_le ha e
  have ha_finL := memLp_toLp_of_pi ha_fin
  have hψL := memLp_toLp_of_pi hψ
  set Ca := (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal
  set Cψ := (eLpNorm (fun ω ↦ WithLp.toLp 2 (ψ ω β₀)) 4 P).toReal
  set Cb_unif := (eLpNorm (fun ω ↦ WithLp.toLp 2 (Sum.elim (b₀ ω) (0 : Fin d₂ → ℝ))) 4 P).toReal +
    (eLpNorm (fun ω ↦ WithLp.toLp 2
      (Sum.elim (0 : Fin d₁ → ℝ) (fun j ↦ S ω * k ω j))) 4 P).toReal +
    (eLpNorm (fun ω ↦ WithLp.toLp 2
      (Sum.elim (0 : Fin d₁ → ℝ) (fun j ↦ ν ω * k ω j))) 4 P).toReal
  set Cq := 2 * ‖WithLp.toLp 2 q_tilde‖
  set Cdq := 2 * Matrix.spectralNorm M_tilde⁻¹ * ‖WithLp.toLp 2 q_tilde‖
  set M_ub := Matrix.spectralNorm M_tilde
  set C_r1 := (1 + Cq * Ca) * (8 * Matrix.spectralNorm r * Cb_unif)
  set C_r2 := (Cdq * Ca) * (Matrix.spectralNorm r * Cb_unif)
  set C_r3 := (1 + Cq * Ca) * Cψ; set C_rem := C_r1 + C_r2 + C_r3 + 1
  set C_rel := 4 * (Matrix.spectralNorm H⁻¹ + 1) * C_rem
  set C_z1 := (1 + Cq * Ca) * (9 * Matrix.spectralNorm r * Cb_unif)
  set C_z2 := (Cdq * Ca) * (8 * Matrix.spectralNorm r * Cb_unif)
  set C_z4 := (Cdq * Ca) * Cψ
  set C₀ := (Matrix.spectralNorm H⁻¹ + 1) *
    (4 * C_z1 + C_r1 + 2 * C_z2 + C_r2 + 2 * M_ub * C_z4 + C_r3 + 1)
  have hCa : 0 ≤ Ca := ENNReal.toReal_nonneg; have hCψ : 0 ≤ Cψ := ENNReal.toReal_nonneg
  have hCb : 0 ≤ Cb_unif :=
    add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hCq : 0 ≤ Cq := by positivity
  have hCdq : 0 ≤ Cdq := mul_nonneg (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _))
    (norm_nonneg _)
  have hrn : 0 ≤ Matrix.spectralNorm r := Matrix.spectralNorm_nonneg r
  have hMub : 0 ≤ M_ub := Matrix.spectralNorm_nonneg M_tilde
  have hCr1 : 0 ≤ C_r1 := by positivity
  have hCr2 : 0 ≤ C_r2 := by positivity
  have hCr3 : 0 ≤ C_r3 := by positivity
  have hCz1 : 0 ≤ C_z1 := by positivity
  have hCz2 : 0 ≤ C_z2 := by positivity
  have hCz4 : 0 ≤ C_z4 := by positivity
  have hCrem_pos : 0 < C_rem := by positivity
  have hCrel_pos : 0 < C_rel := mul_pos (mul_pos (by norm_num)
    (add_pos_of_nonneg_of_pos (Matrix.spectralNorm_nonneg H⁻¹) one_pos)) hCrem_pos
  have hC0_pos : 0 < C₀ := mul_pos
    (add_pos_of_nonneg_of_pos (Matrix.spectralNorm_nonneg H⁻¹) one_pos) (by positivity)
  refine ⟨hc_lam, C_rem, C_rel, C₀, hCrem_pos, hCrel_pos, hC0_pos, ?_⟩
  intro ρ D lam hρ_pos hρ_le hD hanti hcos_nn h0 hlam_s hlam_c hquad hM_eq hv_eq hG0
  set s := D.s k₁; set s₂ := D.s k₂; set cosθ := svdCosTheta D k₁
  set b := relevanceSieve ρ S ν b₀ k
  set IF_lam := fun l ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ l β₀ ω)
  set IF_lead := fun ω ↦ WithLp.toLp 2 (ridgeLeadIF P R a_fin (b_fin ρ) D k₁ ψ β₀ ω)
  set IF_rem := fun l ω ↦ WithLp.toLp 2 (ridgeRemIF P R a_fin (b_fin ρ) D k₁ ψ l β₀ ω)
  set H_IF := fun l ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a b ψ l β₀ ω)
  set H_lead := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeLeadIF P R a_fin (b_fin ρ) D k₁ ψ β₀ ω)
  set H_rem := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRemIF P R a_fin (b_fin ρ) D k₁ ψ lam β₀ ω)
  set τ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lead)))
  set τ₀ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF 0))))
  have hs_pos : 0 < s := lt_of_le_of_lt h0 hlam_s
  have hs_s2 : s ≤ s₂ := hanti (by rw [Fin.le_def]; dsimp [k₁, k₂]; omega)
  have hs2_pos : 0 < s₂ := lt_of_lt_of_le hs_pos hs_s2
  have hlam_s2 : lam < s₂ := lt_of_lt_of_le hlam_s hs_s2
  have h2l : 2 * lam ≤ s₂ := by
    have hmul : (2 * lam - s₂) * (lam + s₂) ≤ 0 := by nlinarith only [hquad, hs_s2, hlam_s2]
    nlinarith only [hmul, h0, hs2_pos]
  have hcos_le : cosθ ≤ 1 := (abs_le.mp (abs_svdCosTheta_le_one hD k₁)).2
  have hden_pos : 0 < s + lam * cosθ := by nlinarith only [hs_pos, h0, hcos_nn]
  have hden_ub : s + lam * cosθ ≤ 2 * s := by nlinarith only [h0, hlam_s, hcos_le]
  obtain ⟨hMlam_u, hqdiff_b, _⟩ := h_ord hρ_pos hρ_le h0 hlam_c hM_eq hv_eq hG0
  have hq_lam_b : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam)‖ ≤ Cq := by
    have hlam_r : 2 * Matrix.spectralNorm M_tilde⁻¹ * (lam / ρ) ≤ 1 := by
      have hmt : Matrix.spectralNorm M_tilde⁻¹ ≠ 0 := fun h ↦ by
        dsimp only [M_tilde] at h
        rw [h, _root_.inv_zero, mul_zero] at hc_lam; exact lt_irrefl 0 hc_lam
      have h1 : lam / ρ ≤ (1 / 2) * (Matrix.spectralNorm M_tilde⁻¹)⁻¹ :=
        (div_le_iff₀ hρ_pos).mpr hlam_c
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le
        (Matrix.spectralNorm_nonneg _))).trans_eq (by field_simp [hmt])
    have hadd := norm_add_le (WithLp.toLp 2 q_tilde)
      (WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam - q_tilde))
    simp only [← WithLp.toLp_add, add_sub_cancel] at hadd
    have hsub : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam - q_tilde)‖ ≤
        ‖WithLp.toLp 2 q_tilde‖ := by
      refine hqdiff_b.trans ?_
      dsimp only [Cdq]
      calc 2 * Matrix.spectralNorm M_tilde⁻¹ * ‖WithLp.toLp 2 q_tilde‖ * (lam / ρ)
          = (2 * Matrix.spectralNorm M_tilde⁻¹ * (lam / ρ)) * ‖WithLp.toLp 2 q_tilde‖ := by ring
        _ ≤ 1 * ‖WithLp.toLp 2 q_tilde‖ := mul_le_mul_of_nonneg_right hlam_r (norm_nonneg _)
        _ = ‖WithLp.toLp 2 q_tilde‖ := one_mul _
    dsimp only [Cq]; linarith only [hadd, hsub]
  have hb_unif := memLp_four_relevanceSieve_le S ν b₀ k hb₀ hSk hνk hρ_pos hρ_le
  obtain ⟨hb_fin, hb_fin_le⟩ := memLp_toLp_perm_le hb_unif.1 e
  have hb_finL := memLp_toLp_of_pi hb_fin
  have hCb_fin : (eLpNorm (fun ω ↦ WithLp.toLp 2 (b_fin ρ ω)) 4 P).toReal ≤ Cb_unif :=
    hb_fin_le.trans hb_unif.2
  have hMom_fin : FourthMomentsFinite P a_fin (b_fin ρ) (fun ω ↦ ψ ω β₀) (fun ω ↦ ψ ω β₀) :=
    ⟨ha_fin, hb_fin, hψ, hψ⟩
  have hs_ub : s ≤ M_ub := by
    have h1 := smin_le_spectralNorm hD k₁
    have hMfin_eq : designMatrix P R a_fin (b_fin ρ) =
        (M_tilde * relevanceScaleMatrix d₁ d₂ ρ).submatrix e.symm e.symm := by
      rw [← hM_eq]; rfl
    rw [hMfin_eq] at h1
    refine h1.trans ((spectralNorm_submatrix_sq_le _ e.symm).trans
      ((Matrix.spectralNorm_mul_le _ _).trans_eq ?_))
    rw [spectralNorm_relevanceScaleMatrix hd₁ hρ_pos hρ_le, mul_one]
  obtain ⟨_, _, hE_lam, _, hE_diff⟩ :=
    resolvent_schur_bound_uniform (by omega) hD hanti hcos_nn h0 hlam_s hquad
  obtain ⟨_, _, hE_0, _, _⟩ :=
    resolvent_schur_bound_uniform (by omega) hD hanti hcos_nn le_rfl hs_pos
      (by simpa using mul_nonneg hs_pos.le hs2_pos.le)
  have hE_0' : Matrix.spectralNorm ((designMatrix P R a_fin (b_fin ρ))⁻¹ -
      (D.s k₁)⁻¹ • svdRankOne D k₁) ≤ 8 / s₂ := by
    simpa [zero_smul, add_zero, zero_mul, sub_zero, s₂, k₁, k₂] using hE_0
  have hid_lam := finEquiv_ridge_identities P R a b ψ lam β₀ e
  have hq0_eq : representerWeight P R a_fin (b_fin ρ) = q_tilde ∘ e.symm := by
    rw [hid_lam.2.2.2.1, representerWeight_eq_free_of_rho hρ_pos.ne' hM_eq hv_eq]
  have hqlam_fin : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a_fin (b_fin ρ) lam)‖ ≤ Cq := by
    rw [hid_lam.2.2.1, norm_toLp_perm_eq]; exact hq_lam_b
  have hqdiff_fin : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a_fin (b_fin ρ) lam -
      representerWeight P R a_fin (b_fin ρ))‖ ≤ Cdq * (lam / ρ) := by
    rw [hid_lam.2.2.1, hq0_eq, show ridgeRepresenterWeight P R a b lam ∘ e.symm - q_tilde ∘ e.symm =
      (ridgeRepresenterWeight P R a b lam - q_tilde) ∘ e.symm from rfl, norm_toLp_perm_eq]
    exact hqdiff_b
  have hr_fin : Matrix.spectralNorm (rhsMatrix P R a_fin ψ β₀) ≤ Matrix.spectralNorm r := by
    rw [hid_lam.2.1]; exact spectralNorm_submatrix_row_le r e.symm
  have hIF_eq : ∀ l, (fun ω ↦ ridgeRepresenterIF P R a_fin (b_fin ρ) ψ l β₀ ω) =
      fun ω ↦ ridgeRepresenterIF P R a b ψ l β₀ ω := fun l ↦
    (finEquiv_ridge_identities P R a b ψ l β₀ e).2.2.2.2
  have hHIF_eq : ∀ l, (fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a_fin
      (b_fin ρ) ψ l β₀ ω)) = H_IF l :=
    fun l ↦ by ext ω j; simp [H_IF, congrFun (hIF_eq l) ω]
  have hrem_b : (eLpNorm (IF_rem lam) 2 P).toReal ≤
      C_rem * ((s₂ - lam)⁻¹ + 1 + (lam / ρ) * (s + lam * cosθ)⁻¹) := by
    have h1 := eLpNorm_two_ridgeRemIF_le_of_bounds hD k₁ β₀ hR_aem hR_bin ha_finL hb_finL hψL
      ha_le hCb_fin le_rfl hr_fin hqlam_fin hqdiff_fin (by simpa [s₂, k₂] using hE_lam) hden_pos
    have hbd : (eLpNorm (IF_rem lam) 2 P).toReal ≤
        C_r1 * (s₂ - lam)⁻¹ + C_r2 * ((lam / ρ) * (s + lam * cosθ)⁻¹) + C_r3 :=
      h1.trans_eq (by dsimp only [C_r1, C_r2, C_r3, s, s₂, cosθ, r]; ring)
    have ha1 : 0 ≤ (s₂ - lam)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hlam_s2).le
    have ha2 : 0 ≤ (lam / ρ) * (s + lam * cosθ)⁻¹ :=
      mul_nonneg (div_nonneg h0 hρ_pos.le) (inv_nonneg.mpr hden_pos.le)
    have ht1 := mul_le_mul_of_nonneg_right
      (by dsimp only [C_rem]; linarith only [hCr2, hCr3] : C_r1 ≤ C_rem) ha1
    have ht2 := mul_le_mul_of_nonneg_right
      (by dsimp only [C_rem]; linarith only [hCr1, hCr3] : C_r2 ≤ C_rem) ha2
    have ht3 : C_r3 ≤ C_rem * 1 := by dsimp only [C_rem]; linarith only [hCr1, hCr2]
    exact hbd.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
  have hLead_m := memLp_two_ridgeLeadIF D k₁ ψ β₀ hR_aem hR_bin ha_fin hb_fin
  have hRem_m := fun l ↦ memLp_two_ridgeRemIF D k₁ ψ l β₀ hR_aem hR_bin ha_fin hb_fin hψ
  have hIF_m : ∀ l, MemLp (IF_lam l) 2 P := fun l ↦
    (memLp_two_ridgeRepresenterIF l β₀ hR_aem hR_bin hMom_fin).ae_eq
      (Eventually.of_forall fun ω ↦ by simp [IF_lam, congrFun (hIF_eq l) ω])
  have hsub_eq : (fun ω ↦ IF_lam lam ω - (s + lam * cosθ)⁻¹ • IF_lead ω) = IF_rem lam := by
    have hpt : (fun ω ↦ IF_lam lam ω - (s + lam * cosθ)⁻¹ • IF_lead ω) = fun ω ↦ WithLp.toLp 2
        (ridgeRepresenterIF P R a_fin (b_fin ρ) ψ lam β₀ ω -
          (s + lam * cosθ)⁻¹ • ridgeLeadIF P R a_fin (b_fin ρ) D k₁ ψ β₀ ω) := by
      ext ω j; simp [IF_lam, IF_lead, congrFun (hIF_eq lam) ω]
    rw [hpt]; exact ridgeRepresenterIF_sub_lead_eq_rem P R a_fin (b_fin ρ) D k₁ ψ lam β₀
  refine ⟨hMlam_u, hden_pos, ?_, by rw [hsub_eq]; exact hrem_b, ?_, ?_⟩
  · have hde := covMatrix_ridgeRepresenterIF_decomp D k₁ ψ lam β₀ hR_aem hR_bin ha_fin hb_fin hψ H
    change TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a_fin
      (b_fin ρ) ψ lam β₀ ω)) = _ at hde
    rw [hHIF_eq lam] at hde
    exact hde
  · intro n τ_lb hn hτ_pos hτ_le
    have hsd := sd_rel_diff_le H (inv_pos.mpr hden_pos) hden_pos hτ_pos (hIF_m lam) hLead_m
      (by rwa [mul_inv_cancel₀ hden_pos.ne', one_mul]) hn
    have hden_eq : (s + lam * cosθ)⁻¹ * Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lead)) /
        (n : ℝ)) = (s + lam * cosθ)⁻¹ * τ / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div (trace_covMatrix_map_nonneg (eLpNorm_toLp_mulVec_le H⁻¹ hLead_m).1),
        mul_div_assoc']
    have hdiff_eq : (fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω -
        (s + lam * cosθ)⁻¹ • ridgeLeadIF P R a_fin (b_fin ρ) D k₁ ψ β₀ ω)) = IF_rem lam :=
      hsub_eq
    rw [hden_eq, hdiff_eq] at hsd
    have hinv_s2 : (s₂ - lam)⁻¹ ≤ 2 / s₂ := by
      simpa using inv_anti₀ (half_pos hs2_pos) (by linarith only [h2l] : s₂ / 2 ≤ s₂ - lam)
    have hsc : (s + lam * cosθ) * ((s₂ - lam)⁻¹ + 1 + (lam / ρ) * (s + lam * cosθ)⁻¹) ≤
        4 * (s / s₂ + s + lam / ρ) := by
      have ht1 : (s + lam * cosθ) * (s₂ - lam)⁻¹ ≤ 4 * (s / s₂) :=
        (mul_le_mul hden_ub hinv_s2 (inv_nonneg.mpr (sub_pos.mpr hlam_s2).le)
          (by positivity)).trans_eq (by ring)
      have ht2 : (s + lam * cosθ) * ((lam / ρ) * (s + lam * cosθ)⁻¹) = lam / ρ := by
        field_simp [hden_pos.ne']
      have ht3 : (s + lam * cosθ) * 1 ≤ 4 * s := by linarith only [hden_ub, hs_pos]
      calc (s + lam * cosθ) * ((s₂ - lam)⁻¹ + 1 + (lam / ρ) * (s + lam * cosθ)⁻¹)
          = (s + lam * cosθ) * (s₂ - lam)⁻¹ + (s + lam * cosθ) * 1 +
              (s + lam * cosθ) * ((lam / ρ) * (s + lam * cosθ)⁻¹) := by ring
        _ ≤ 4 * (s / s₂) + 4 * s + lam / ρ := by linarith only [ht1, ht2, ht3]
        _ ≤ 4 * (s / s₂ + s + lam / ρ) := by linarith only [div_nonneg h0 hρ_pos.le]
    have hHn : Matrix.spectralNorm H⁻¹ ≤ Matrix.spectralNorm H⁻¹ + 1 :=
      le_add_of_nonneg_right zero_le_one
    refine hsd.trans ((div_le_div_of_nonneg_right (mul_le_mul hHn
      ((mul_le_mul_of_nonneg_left hrem_b hden_pos.le).trans
        ((mul_le_mul_of_nonneg_left hsc hCrem_pos.le).trans_eq' (by ring)))
      (mul_nonneg hden_pos.le ENNReal.toReal_nonneg)
      (by positivity [Matrix.spectralNorm_nonneg H⁻¹])) hτ_pos.le).trans_eq
        (by dsimp only [C_rel]; ring))
  · intro n τ_lb hn hτ₀_pos hτ₀_le
    have hsd2 := sd_rel_diff_le H (div_pos hs_pos hden_pos) hden_pos hτ₀_pos (hIF_m lam) (hIF_m 0)
      (by rwa [show (s + lam * cosθ) * (s / (s + lam * cosθ)) * τ₀ = s * τ₀ by
        field_simp [hden_pos.ne']]) hn
    have hEd_b : Matrix.spectralNorm (((designMatrix P R a_fin (b_fin ρ) + lam • 1)⁻¹ -
        (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ • svdRankOne D k₁) -
        ((designMatrix P R a_fin (b_fin ρ))⁻¹ - (D.s k₁)⁻¹ • svdRankOne D k₁)) ≤
        9 * lam / (s * (s₂ - lam)) := by
      simpa [zero_smul, add_zero, zero_mul, s, s₂, cosθ, k₁, k₂] using hE_diff
    have hIF_diff_b : (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a_fin (b_fin ρ) D k₁ ψ
        lam β₀ ω - ridgeRemIF P R a_fin (b_fin ρ) D k₁ ψ 0 β₀ ω)) 2 P).toReal ≤
        C_z1 * (lam / (s * (s₂ - lam))) + C_z2 * (s₂⁻¹ * (lam / ρ)) +
          C_r2 * ((s + lam * cosθ)⁻¹ * (lam / ρ)) + C_z4 * (lam / ρ) :=
      (eLpNorm_two_ridgeRemIF_sub_zero_le_of_bounds hD k₁ β₀ hR_aem hR_bin ha_finL hb_finL
        hψL ha_le hCb_fin le_rfl hr_fin hqlam_fin hqdiff_fin hEd_b hE_0' hden_pos).trans_eq
        (by dsimp only [C_z1, C_z2, C_r2, C_z4, s, s₂, cosθ, r]; ring)
    have hqlam0 : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a_fin (b_fin ρ) 0)‖ ≤ Cq := by
      rw [ridgeRepresenterWeight_zero, hq0_eq, norm_toLp_perm_eq]
      dsimp only [Cq]; linarith only [norm_nonneg (WithLp.toLp 2 q_tilde)]
    have hqdiff0 : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a_fin (b_fin ρ) 0 -
        representerWeight P R a_fin (b_fin ρ))‖ ≤ 0 := by simp
    have hIF0_b : (eLpNorm (fun ω ↦ WithLp.toLp 2
        (ridgeRemIF P R a_fin (b_fin ρ) D k₁ ψ 0 β₀ ω)) 2 P).toReal ≤
        C_r1 * s₂⁻¹ + C_r3 :=
      (eLpNorm_two_ridgeRemIF_le_of_bounds hD k₁ (lam := 0) β₀ hR_aem hR_bin ha_finL hb_finL
        hψL ha_le hCb_fin le_rfl hr_fin hqlam0 hqdiff0
        (by simpa [s, k₁] using hE_0') (by simpa using hs_pos)).trans_eq
        (by dsimp only [C_r1, C_r3, s, s₂, cosθ, r]; ring)
    have herr_b := (eLpNorm_two_ridgeIF_sub_zero_le D k₁ β₀ h0 hs_pos hden_pos
      (hRem_m lam) (hRem_m 0)).trans
      (add_le_add hIF_diff_b (mul_le_mul_of_nonneg_left hIF0_b (by positivity)))
    have hden_err := (mul_le_mul_of_nonneg_left herr_b hden_pos.le).trans
      (uniform_scale_zero_factor hs_pos hs_s2 hs_ub h0 h2l hlam_s2 hρ_pos hρ_le hden_pos
        hden_ub (abs_svdCosTheta_le_one hD k₁) hCz1 hCz2 hCr2 hCz4 hCr1 hCr3)
    have hdiff0 : (fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω -
        (s / (s + lam * cosθ)) • ridgeRepresenterIF P R a b ψ 0 β₀ ω)) =
        fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a_fin (b_fin ρ) ψ lam β₀ ω -
          (s / (s + lam * cosθ)) • ridgeRepresenterIF P R a_fin (b_fin ρ) ψ 0 β₀ ω) := by
      ext ω j; simp [congrFun (hIF_eq lam) ω, congrFun (hIF_eq 0) ω]
    rw [hdiff0] at hsd2
    have hHn : Matrix.spectralNorm H⁻¹ ≤ Matrix.spectralNorm H⁻¹ + 1 :=
      le_add_of_nonneg_right zero_le_one
    refine hsd2.trans ((div_le_div_of_nonneg_right (mul_le_mul hHn hden_err
      (mul_nonneg hden_pos.le ENNReal.toReal_nonneg)
      (by positivity [Matrix.spectralNorm_nonneg H⁻¹])) hτ₀_pos.le).trans_eq
      (by dsimp only [C₀]; ring))

end UniformScaling

/-! ### 4. Optimal Ridge Tuning (eq. (24)) -/

section OptimalTuning

/-- Surrogate MSE objective `B² λ² / ρ² + σ₀² s² / (s + λ cosθ)²` (eq. (24)). -/
noncomputable def mseSurrogate (B ρ σ₀ s cosθ lam : ℝ) : ℝ :=
  B ^ 2 * lam ^ 2 / ρ ^ 2 + σ₀ ^ 2 * s ^ 2 / (s + lam * cosθ) ^ 2

theorem mseSurrogate_def (B ρ σ₀ s cosθ lam : ℝ) :
    mseSurrogate B ρ σ₀ s cosθ lam =
      B ^ 2 * lam ^ 2 / ρ ^ 2 + σ₀ ^ 2 * s ^ 2 / (s + lam * cosθ) ^ 2 := by rfl

@[simp, grind =]
theorem mseSurrogate_apply (B ρ σ₀ s cosθ lam : ℝ) :
    mseSurrogate B ρ σ₀ s cosθ lam =
      B ^ 2 * lam ^ 2 / ρ ^ 2 + σ₀ ^ 2 * s ^ 2 / (s + lam * cosθ) ^ 2 := by rfl

/-- Small-`λ` approximate optimal ridge `σ₀² ρ² cosθ / (B² s)` (eq. (24)). -/
noncomputable def optimalRidgeApprox (σ₀ ρ cosθ B s : ℝ) : ℝ :=
  σ₀ ^ 2 * ρ ^ 2 * cosθ / (B ^ 2 * s)

theorem optimalRidgeApprox_def (σ₀ ρ cosθ B s : ℝ) :
    optimalRidgeApprox σ₀ ρ cosθ B s = σ₀ ^ 2 * ρ ^ 2 * cosθ / (B ^ 2 * s) := by rfl

@[simp, grind =]
theorem optimalRidgeApprox_apply (σ₀ ρ cosθ B s : ℝ) :
    optimalRidgeApprox σ₀ ρ cosθ B s = σ₀ ^ 2 * ρ ^ 2 * cosθ / (B ^ 2 * s) := by rfl

private lemma mseSurrogate_hasDerivAt {B ρ σ₀ s cosθ x : ℝ} (hρ : ρ ≠ 0)
    (hden : s + x * cosθ ≠ 0) :
    HasDerivAt (mseSurrogate B ρ σ₀ s cosθ)
      ((2 * B ^ 2 * x * (s + x * cosθ) ^ 3 - 2 * σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ) /
        (ρ ^ 2 * (s + x * cosθ) ^ 3)) x := by
  have ht1 : HasDerivAt (fun t ↦ B ^ 2 * t ^ 2 / ρ ^ 2) (B ^ 2 * (2 * x) / ρ ^ 2) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul (B ^ 2)).div_const (ρ ^ 2)
  have hc : HasDerivAt (fun t ↦ (s + t * cosθ) ^ 2) (2 * (s + x * cosθ) * cosθ) x := by
    have hlin : HasDerivAt (fun t ↦ s + t * cosθ) cosθ x := by
      simpa using ((hasDerivAt_id x).mul_const cosθ).const_add s
    refine ((hasDerivAt_pow 2 (s + x * cosθ)).comp x hlin).congr_deriv ?_
    norm_num
  have ht2 : HasDerivAt (fun t ↦ σ₀ ^ 2 * s ^ 2 / (s + t * cosθ) ^ 2)
      ((σ₀ ^ 2 * s ^ 2) * (-(2 * (s + x * cosθ) * cosθ) / ((s + x * cosθ) ^ 2) ^ 2)) x := by
    convert (((hasDerivAt_inv (pow_ne_zero 2 hden)).comp x hc).const_mul (σ₀ ^ 2 * s ^ 2))
      using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  have heq : mseSurrogate B ρ σ₀ s cosθ =
      fun t ↦ B ^ 2 * t ^ 2 / ρ ^ 2 + σ₀ ^ 2 * s ^ 2 / (s + t * cosθ) ^ 2 :=
    funext fun t ↦ mseSurrogate_apply B ρ σ₀ s cosθ t
  rw [heq]
  refine (ht1.add ht2).congr_deriv ?_
  field_simp [hρ, hden]; ring

private lemma quartic_strictMonoOn {B ρ σ₀ s cosθ : ℝ} (hs : 0 < s) (hcos : 0 < cosθ) :
    StrictMonoOn (fun x ↦ x * (s + x * cosθ) ^ 3 - σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ / B ^ 2)
      (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have h1 : 0 < s + x * cosθ := by nlinarith
  have h2 : s + x * cosθ < s + y * cosθ := by nlinarith
  have hpow : (s + x * cosθ) ^ 3 < (s + y * cosθ) ^ 3 :=
    pow_lt_pow_left₀ h2 h1.le (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left hpow.le hx0
  have h4 := mul_lt_mul_of_pos_right hxy (pow_pos (h1.trans h2) 3)
  linarith

private lemma mseSurrogate_unique_min {B ρ σ₀ s cosθ : ℝ}
    (hB : 0 < B) (hρ : 0 < ρ) (hσ : 0 < σ₀) (hs : 0 < s) (hcos : 0 < cosθ) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      lamStar * (s + lamStar * cosθ) ^ 3 = σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ / B ^ 2 ∧
      (∀ lam ∈ Set.Ici (0 : ℝ), lam ≠ lamStar →
        mseSurrogate B ρ σ₀ s cosθ lamStar < mseSurrogate B ρ σ₀ s cosθ lam) := by
  set rhs := σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ / B ^ 2
  set g : ℝ → ℝ := fun x ↦ x * (s + x * cosθ) ^ 3 - rhs
  have hrhs : 0 < rhs := by positivity
  have hg_cont : Continuous g :=
    (continuous_id.mul ((continuous_const.add (continuous_id.mul continuous_const)).pow 3)).sub
      continuous_const
  have hg_mono := quartic_strictMonoOn (B := B) (ρ := ρ) (σ₀ := σ₀) hs hcos
  set lamApp := optimalRidgeApprox σ₀ ρ cosθ B s
  have hlamApp : 0 < lamApp := by simp only [lamApp, optimalRidgeApprox_apply]; positivity
  have happ_eq : lamApp * s ^ 3 = rhs := by
    simp only [lamApp, optimalRidgeApprox_apply, rhs]; field_simp [hB.ne', hs.ne']
  have hg0 : g 0 < 0 := by dsimp [g]; linarith
  have hgApp : 0 < g lamApp := by
    have hlt : s ^ 3 < (s + lamApp * cosθ) ^ 3 :=
      pow_lt_pow_left₀ (by nlinarith) hs.le (by norm_num)
    have hmul : lamApp * s ^ 3 < lamApp * (s + lamApp * cosθ) ^ 3 :=
      mul_lt_mul_of_pos_left hlt hlamApp
    dsimp [g]; linarith
  obtain ⟨lamStar, hmem, hroot⟩ := intermediate_value_Icc hlamApp.le hg_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g 0) (g lamApp) from ⟨hg0.le, hgApp.le⟩)
  have hlamStar_pos : 0 < lamStar := lt_of_le_of_ne hmem.1 fun h ↦ by
    rw [← h] at hroot; linarith
  have hf_cont : ContinuousOn (mseSurrogate B ρ σ₀ s cosθ) (Set.Ici 0) := fun x hx ↦
    (mseSurrogate_hasDerivAt hρ.ne' (by nlinarith [hx.out])).continuousAt.continuousWithinAt
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), deriv (mseSurrogate B ρ σ₀ s cosθ) x =
      (2 * B ^ 2 * g x) / (ρ ^ 2 * (s + x * cosθ) ^ 3) := fun x hx ↦ by
    have hden : s + x * cosθ ≠ 0 := by nlinarith [hx.out]
    rw [(mseSurrogate_hasDerivAt hρ.ne' hden).deriv]
    dsimp only [g, rhs]; field_simp [hB.ne', hρ.ne', hden]
  have hf_anti : StrictAntiOn (mseSurrogate B ρ σ₀ s cosθ) (Set.Icc 0 lamStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 lamStar) (hf_cont.mono fun x hx ↦ hx.1)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_ici : x ∈ Set.Ici (0 : ℝ) := hx.1.le
    rw [hf_deriv x hx_ici]
    have hgx : g x < 0 := hroot ▸ hg_mono hx_ici hlamStar_pos.le hx.2
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hgx)
      (mul_pos (sq_pos_of_pos hρ) (pow_pos (by nlinarith [hx.1]) 3))
  have hf_mono : StrictMonoOn (mseSurrogate B ρ σ₀ s cosθ) (Set.Ici lamStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici lamStar)
      (hf_cont.mono (Set.Ici_subset_Ici.mpr hlamStar_pos.le)) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_ici : x ∈ Set.Ici (0 : ℝ) := le_trans hlamStar_pos.le hx.le
    rw [hf_deriv x hx_ici]
    have hgx : 0 < g x := hroot ▸ hg_mono hlamStar_pos.le hx_ici hx
    exact div_pos (mul_pos (by positivity) hgx)
      (mul_pos (sq_pos_of_pos hρ) (pow_pos (by nlinarith [hx_ici.out]) 3))
  refine ⟨lamStar, hlamStar_pos, sub_eq_zero.mp hroot, fun lam hlam hne ↦ ?_⟩
  rcases lt_trichotomy lam lamStar with hlt | rfl | hgt
  · exact hf_anti ⟨hlam, hlt.le⟩ ⟨hlamStar_pos.le, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact hf_mono le_rfl hgt.le hgt

/-- First-order characterization (eq. (24)): for `B, ρ, σ₀, s, cosθ > 0` and
`lam ≥ 0`, `lam` minimizes `mseSurrogate B ρ σ₀ s cosθ` on `Set.Ici 0` iff it solves the quartic
condition `lam * (s + lam * cosθ) ^ 3 = σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ / B ^ 2`. -/
theorem isMinOn_mseSurrogate_iff_quartic {B ρ σ₀ s cosθ lam : ℝ}
    (hB : 0 < B) (hρ : 0 < ρ) (hσ : 0 < σ₀) (hs : 0 < s) (hcos : 0 < cosθ) (hlam : 0 ≤ lam) :
    IsMinOn (mseSurrogate B ρ σ₀ s cosθ) (Set.Ici 0) lam ↔
      lam * (s + lam * cosθ) ^ 3 = σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ / B ^ 2 := by
  obtain ⟨lamStar, hpos, hfoc, hstrict⟩ := mseSurrogate_unique_min hB hρ hσ hs hcos
  constructor
  · intro hmin
    have heq : lam = lamStar := by
      by_contra hne
      exact not_lt_of_ge (hmin hpos.le) (hstrict lam hlam hne)
    simpa [heq] using hfoc
  · intro hq
    have hg_mono := quartic_strictMonoOn (B := B) (ρ := ρ) (σ₀ := σ₀) hs hcos
    have heq : lam = lamStar := hg_mono.injOn hlam hpos.le (by simp [hq, hfoc])
    subst heq
    intro x hx
    by_cases h : x = lam
    · simp [h]
    · exact (hstrict x hx h).le

/-- Existence and uniqueness of the positive global minimizer of `mseSurrogate` on `Set.Ici 0`
(eq. (24)). -/
theorem existsUnique_mseSurrogate_minimizer {B ρ σ₀ s cosθ : ℝ}
    (hB : 0 < B) (hρ : 0 < ρ) (hσ : 0 < σ₀) (hs : 0 < s) (hcos : 0 < cosθ) :
    ∃! lamStar ∈ Set.Ici (0 : ℝ),
      IsMinOn (mseSurrogate B ρ σ₀ s cosθ) (Set.Ici 0) lamStar ∧
      0 < lamStar ∧
      lamStar * (s + lamStar * cosθ) ^ 3 = σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ / B ^ 2 ∧
      (∀ lam ∈ Set.Ici (0 : ℝ), lam ≠ lamStar →
        mseSurrogate B ρ σ₀ s cosθ lamStar < mseSurrogate B ρ σ₀ s cosθ lam) := by
  obtain ⟨lamStar, hpos, hfoc, hstrict⟩ := mseSurrogate_unique_min hB hρ hσ hs hcos
  refine ⟨lamStar, ⟨hpos.le, ?_, hpos, hfoc, hstrict⟩, fun y hy ↦ ?_⟩
  · intro x hx
    by_cases h : x = lamStar
    · simp [h]
    · exact (hstrict x hx h).le
  · by_contra hne
    exact not_lt_of_ge (hy.2.1 hpos.le) (hstrict y hy.1 hne)

/-- Equivalent algebraic forms of `optimalRidgeApprox` (eq. (24)):
`σ₀² ρ² cosθ / (B² s) = κ cosθ / (B² n s) = C / (ρ n)` when `σ₀² = κ / (n ρ²)`. -/
theorem optimalRidgeApprox_eq_forms {σ₀ ρ cosθ B s κ : ℝ} {n : ℕ}
    (hB : B ≠ 0) (hρ : ρ ≠ 0) (hs : s ≠ 0) (hn : 0 < n)
    (hσ : σ₀ ^ 2 = κ / ((n : ℝ) * ρ ^ 2)) :
    let C := κ * cosθ / (B ^ 2 * (s / ρ))
    optimalRidgeApprox σ₀ ρ cosθ B s = κ * cosθ / (B ^ 2 * (n : ℝ) * s) ∧
      optimalRidgeApprox σ₀ ρ cosθ B s = C / (ρ * (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [optimalRidgeApprox_apply, hσ]
  refine ⟨?_, ?_⟩ <;> field_simp [hB, hρ, hs, hn_ne]

/-- Two-sided ratio bounds `(1 + lamApp * cosθ / s) ^ (-3 : ℝ) ≤ lamStar / lamApp < 1`
(`lamApp := optimalRidgeApprox σ₀ ρ cosθ B s`) for any non-negative solution `lamStar` to the
quartic first-order condition. -/
theorem lamStar_div_optimalRidgeApprox_bounds {B ρ σ₀ s cosθ lamStar : ℝ}
    (hB : 0 < B) (hρ : 0 < ρ) (hσ : 0 < σ₀) (hs : 0 < s) (hcos : 0 < cosθ)
    (hlam : 0 ≤ lamStar)
    (hfoc : lamStar * (s + lamStar * cosθ) ^ 3 = σ₀ ^ 2 * s ^ 2 * ρ ^ 2 * cosθ / B ^ 2) :
    let lamApp := optimalRidgeApprox σ₀ ρ cosθ B s
    (1 + lamApp * cosθ / s) ^ (-3 : ℝ) ≤ lamStar / lamApp ∧ lamStar / lamApp < 1 := by
  dsimp only
  set lamApp := optimalRidgeApprox σ₀ ρ cosθ B s
  have hApp_pos : 0 < lamApp := by simp only [lamApp, optimalRidgeApprox_apply]; positivity
  have hApp_eq : lamStar * (s + lamStar * cosθ) ^ 3 = lamApp * s ^ 3 := by
    rw [hfoc]; simp only [lamApp, optimalRidgeApprox_apply]; field_simp [hB.ne', hs.ne']
  have hstar_pos : 0 < lamStar := by
    by_contra hle
    have h0 : lamStar = 0 := le_antisymm (not_lt.mp hle) hlam
    rw [h0, zero_mul] at hApp_eq
    linarith [mul_pos hApp_pos (pow_pos hs 3)]
  have hlt : lamStar < lamApp := by
    have hpow : s ^ 3 < (s + lamStar * cosθ) ^ 3 :=
      pow_lt_pow_left₀ (by nlinarith) hs.le (by norm_num)
    have hm : lamStar * s ^ 3 < lamApp * s ^ 3 :=
      (mul_lt_mul_of_pos_left hpow hstar_pos).trans_eq hApp_eq
    exact lt_of_mul_lt_mul_right hm (pow_pos hs 3).le
  have hlt_one : lamStar / lamApp < 1 := (div_lt_one hApp_pos).mpr hlt
  have hpow_ub : (s + lamStar * cosθ) ^ 3 ≤ (s + lamApp * cosθ) ^ 3 :=
    pow_le_pow_left₀ (by nlinarith) (by nlinarith) 3
  have hfac : (s + lamApp * cosθ) ^ 3 = s ^ 3 * (1 + lamApp * cosθ / s) ^ 3 := by
    field_simp [hs.ne']
  have hden_pos : 0 < 1 + lamApp * cosθ / s := by positivity
  have hlow_mul : s ^ 3 * lamApp ≤ lamStar * (s ^ 3 * (1 + lamApp * cosθ / s) ^ 3) := calc
    s ^ 3 * lamApp = lamApp * s ^ 3 := by ring
    _ = lamStar * (s + lamStar * cosθ) ^ 3 := hApp_eq.symm
    _ ≤ lamStar * (s + lamApp * cosθ) ^ 3 := mul_le_mul_of_nonneg_left hpow_ub hstar_pos.le
    _ = lamStar * (s ^ 3 * (1 + lamApp * cosθ / s) ^ 3) := by rw [hfac]
  have hlow : ((1 + lamApp * cosθ / s) ^ (3 : ℕ))⁻¹ ≤ lamStar / lamApp := by
    rw [← one_div, div_le_div_iff₀ (pow_pos hden_pos 3) hApp_pos]
    calc 1 * lamApp = (s ^ 3)⁻¹ * (s ^ 3 * lamApp) := by field_simp [hs.ne']
      _ ≤ (s ^ 3)⁻¹ * (lamStar * (s ^ 3 * (1 + lamApp * cosθ / s) ^ 3)) :=
        mul_le_mul_of_nonneg_left hlow_mul (inv_nonneg.mpr (pow_pos hs 3).le)
      _ = lamStar * (1 + lamApp * cosθ / s) ^ 3 := by field_simp [hs.ne']
  rw [Real.rpow_neg hden_pos.le, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ⟨hlow, hlt_one⟩

/-- Drifting-relevance scaling of `optimalRidgeApprox` (eq. (24),
Section 5.4): when `ρ = c / √n` and `σ₀² = κ / (n ρ²)`, `√n * optimalRidgeApprox = C / c`. -/
theorem drifting_optimalRidgeApprox_eq {σ₀ ρ cosθ B s κ c : ℝ} {n : ℕ}
    (hB : B ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) (hn : 0 < n)
    (hρ : ρ = c / Real.sqrt (n : ℝ)) (hσ : σ₀ ^ 2 = κ / ((n : ℝ) * ρ ^ 2)) :
    let C := κ * cosθ / (B ^ 2 * (s / ρ))
    Real.sqrt (n : ℝ) * optimalRidgeApprox σ₀ ρ cosθ B s = C / c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hρ_ne : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero hc hsq_pos.ne'
  have hform := (optimalRidgeApprox_eq_forms (cosθ := cosθ) hB hρ_ne hs hn hσ).2
  dsimp only at hform ⊢
  rw [hform, hρ]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc Real.sqrt (n : ℝ) * (κ * cosθ / (B ^ 2 * (s / (c / Real.sqrt (n : ℝ)))) /
        (c / Real.sqrt (n : ℝ) * (n : ℝ)))
      = (κ * cosθ / (B ^ 2 * (s / (c / Real.sqrt (n : ℝ))))) *
          ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (c * (n : ℝ))) := by
        field_simp [hB, hc, hs, hn_pos.ne', hsq_pos.ne']
    _ = (κ * cosθ / (B ^ 2 * (s / (c / Real.sqrt (n : ℝ))))) / c := by
        rw [hsq]; field_simp [hc, hn_pos.ne']

end OptimalTuning

end Papers.arxiv_2610_14695
