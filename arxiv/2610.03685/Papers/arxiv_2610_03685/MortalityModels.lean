module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.FisherInfo

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gompertz--Makeham and Gamma-Gompertz--Makeham Models, Rank Proofs, and Narrow-Window Bound

Verification of the local Fisher information full-rank conditions (`I.PosDef` and `j_eff > 0`)
and smoothness properties for the two parametric mortality families of Section 2 and Appendix C:

1. **Gompertz--Makeham model**:
   age-dependent hazard `h(x, θ) = λ e^{β x}` with `θ = (log λ, β)^⊤`, exact gradient
   `r_i = (h_i, x_i h_i)^⊤`, `C^3` smoothness, and Rolle's theorem linear independence of
   `{e^{-β x}, 1, x}` at three pairwise distinct ages implying `I.PosDef` and `j_eff > 0`.
2. **Narrow age window information bound**: explicit candidate
   nuisance projection `q = ((1 + β x_0)/h_0, -β/h_0)^⊤` giving residual
   `1 - (1 - β (x_i - x_0)) e^{β (x_i - x_0)}` and `j_eff ≤ 4 β^4 w^4 ∑_i e_bar_i / h_i`
   whenever `|x_i - x_0| ≤ w` and `|β| w ≤ 1`.
3. **Gamma-Gompertz--Makeham model**:
   frailty hazard `g(x; λ, β, γ) = λ e^{β x} / (1 + γ (λ/β)(e^{β x} - 1))` with
   `θ = (log λ, β, γ)^⊤`, exact partial derivatives, exact `4 × 4` basis-transformation matrix `C`
   with `det C = -(1 - γ λ / β)^3 / β`, and Rolle's theorem linear independence of
   `{e^{-β x}, 1, x, e^{β x}}` at four pairwise distinct ages implying `I.PosDef` and `j_eff > 0`
   for both `γ_0 > 0` and `γ_0 = 0` whenever `λ γ_0 ≠ β`.

## Main declarations

* `Papers.arxiv_2610_03685.gmHazard`, `Papers.arxiv_2610_03685.gmMakehamModel`:
  Gompertz hazard and Gompertz--Makeham `MakehamModel m 2`.
* `Papers.arxiv_2610_03685.not_exists_three_roots_exp_add_linear`: Rolle's theorem
  three-point linear independence of `t ↦ exp (-β t)`, `1`, and `t`.
* `Papers.arxiv_2610_03685.gmMakehamModel_fisherInfoMatrix_posDef`,
  `Papers.arxiv_2610_03685.gmMakehamModel_efficientInfo_pos`: full rank of `I` and `j_eff > 0`
  from three distinct ages.
* `Papers.arxiv_2610_03685.qWindow`, `Papers.arxiv_2610_03685.abs_one_sub_one_sub_mul_exp_le`,
  `Papers.arxiv_2610_03685.gmMakehamModel_efficientInfo_le_window`: narrow-window upper bound on
  efficient information.
* `Papers.arxiv_2610_03685.ggQ`, `Papers.arxiv_2610_03685.ggS`,
  `Papers.arxiv_2610_03685.ggQBeta`, `Papers.arxiv_2610_03685.ggHazard`,
  `Papers.arxiv_2610_03685.ggmMakehamModel`: Gamma-Gompertz hazard and `MakehamModel m 3`.
* `Papers.arxiv_2610_03685.ggmCoeffMatrix`, `Papers.arxiv_2610_03685.det_ggmCoeffMatrix`:
  exact `4 × 4` basis transformation and its determinant `-(1 - γ λ / β)^3 / β`.
* `Papers.arxiv_2610_03685.not_exists_four_roots_exp_neg_add_linear_add_exp`,
  `Papers.arxiv_2610_03685.ggmMakehamModel_fisherInfoMatrix_posDef`,
  `Papers.arxiv_2610_03685.ggmMakehamModel_efficientInfo_pos`: Rolle's theorem four-point
  independence and full rank of `I` and `j_eff > 0` for `γ_0 ≥ 0` and `λ γ_0 ≠ β`.

## Source correspondence

* Section 2.3, Section 2.4, and Appendix C in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-! ### 1. Gompertz--Makeham Model and Three-Age Rank Proof -/

section GompertzMakeham

/-- Age-dependent Gompertz hazard `h(x, θ) = exp(θ_0) exp(θ_1 x) = λ e^{β x}` parameterized by
`θ = (log λ, β)^⊤ ∈ ℝ^2`. -/
def gmHazard (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (θ 0) * Real.exp (θ 1 * x)

theorem gmHazard_def (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gmHazard x θ = Real.exp (θ 0) * Real.exp (θ 1 * x) := by
  unfold gmHazard; rfl

theorem gmHazard_pos (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : 0 < gmHazard x θ :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Gompertz--Makeham mortality model on `m` age intervals with ages `x i`, baseline exposures
`eBar i > 0`, Makeham upper bound `kappaBar > 0`, nuisance parameter set `paramSet`, and true
null nuisance parameter `theta0 = (log λ, β)^⊤`. -/
def gmMakehamModel {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2)) :
    MakehamModel m 2 where
  h i θ := gmHazard (x i) θ
  eBar := eBar
  eBar_pos := heBar
  kappaBar := kappaBar
  kappaBar_pos := hkappaBar
  paramSet := paramSet
  theta0 := theta0

@[simp]
theorem gmMakehamModel_h {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2))
    (i : Fin m) (θ : EuclideanSpace ℝ (Fin 2)) :
    (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i θ =
      gmHazard (x i) θ := by
  dsimp only [gmMakehamModel]

@[simp]
theorem gmMakehamModel_eBar {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2)) :
    (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).eBar = eBar := by
  dsimp only [gmMakehamModel]

@[simp]
theorem gmMakehamModel_theta0 {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2)) :
    (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).theta0 = theta0 := by
  dsimp only [gmMakehamModel]

/-- Exact gradient of the Gompertz hazard `θ ↦ gmHazard x θ` with respect to `θ = (log λ, β)^⊤`. -/
theorem hasGradientAt_gmHazard (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (gmHazard x)
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![gmHazard x θ, x * gmHazard x θ]) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 := (p0.hasFDerivAt (x := θ)).exp
  have h1 := ((p1.hasFDerivAt (x := θ)).mul_const x).exp
  have hmul := h0.fun_mul h1
  refine hmul.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul, p0, p1, gmHazard_def]
  ring

theorem gradH_gmMakehamModel_zero {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    gradH (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) i 0 =
      gmHazard (x i) theta0 := by
  rw [gradH_def]
  have hfn : (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i =
      gmHazard (x i) := rfl
  rw [hfn, gmMakehamModel_theta0, (hasGradientAt_gmHazard (x i) theta0).gradient]
  rfl

theorem gradH_gmMakehamModel_one {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    gradH (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) i 1 =
      x i * gmHazard (x i) theta0 := by
  rw [gradH_def]
  have hfn : (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i =
      gmHazard (x i) := rfl
  rw [hfn, gmMakehamModel_theta0, (hasGradientAt_gmHazard (x i) theta0).gradient]
  rfl

/-- Three-times continuous differentiability of the Gompertz hazard for `(A3)`. -/
theorem gmMakehamModel_h_contDiff {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    ContDiff ℝ 3 ((gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : ContDiff ℝ 3 (fun φ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (φ 0)) :=
    Real.contDiff_exp.comp p0.contDiff
  have h1 : ContDiff ℝ 3 (fun φ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (φ 1 * x i)) :=
    Real.contDiff_exp.comp (p1.contDiff.mul contDiff_const)
  exact h0.mul h1

/-- **Rolle's theorem three-point linear independence**: for `β ≠ 0`, a linear
combination `ρ₁ exp(-β t) + ρ₂ + ρ₃ t` cannot vanish at three pairwise distinct real points unless
`ρ₁ = ρ₂ = ρ₃ = 0`. -/
theorem not_exists_three_roots_exp_add_linear {β ρ₁ ρ₂ ρ₃ : ℝ} (hβ : β ≠ 0)
    {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (hf₁ : ρ₁ * Real.exp (-β * t₁) + ρ₂ + ρ₃ * t₁ = 0)
    (hf₂ : ρ₁ * Real.exp (-β * t₂) + ρ₂ + ρ₃ * t₂ = 0)
    (hf₃ : ρ₁ * Real.exp (-β * t₃) + ρ₂ + ρ₃ * t₃ = 0) :
    ρ₁ = 0 ∧ ρ₂ = 0 ∧ ρ₃ = 0 := by
  let f : ℝ → ℝ := fun t ↦ ρ₁ * Real.exp (-β * t) + ρ₂ + ρ₃ * t
  let f' : ℝ → ℝ := fun t ↦ -β * ρ₁ * Real.exp (-β * t) + ρ₃
  let f'' : ℝ → ℝ := fun t ↦ β ^ 2 * ρ₁ * Real.exp (-β * t)
  have hf_deriv (t : ℝ) : HasDerivAt f (f' t) t := by
    have he : HasDerivAt (fun s ↦ ρ₁ * Real.exp (-β * s)) (-β * ρ₁ * Real.exp (-β * t)) t :=
      ((hasDerivAt_const t ρ₁).fun_mul
        ((hasDerivAt_const t (-β)).fun_mul (hasDerivAt_id' t)).exp).congr_deriv (by ring)
    have hl : HasDerivAt (fun s ↦ ρ₃ * s) ρ₃ t :=
      ((hasDerivAt_const t ρ₃).fun_mul (hasDerivAt_id' t)).congr_deriv (by ring)
    exact ((he.fun_add (hasDerivAt_const t ρ₂)).fun_add hl).congr_deriv (by dsimp only [f']; ring)
  have hf'_deriv (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have he : HasDerivAt (fun s ↦ -β * ρ₁ * Real.exp (-β * s))
        (β ^ 2 * ρ₁ * Real.exp (-β * t)) t :=
      ((hasDerivAt_const t (-β * ρ₁)).fun_mul
        ((hasDerivAt_const t (-β)).fun_mul (hasDerivAt_id' t)).exp).congr_deriv (by ring)
    exact (he.fun_add (hasDerivAt_const t ρ₃)).congr_deriv (by dsimp only [f'']; ring)
  let S : Finset ℝ := {t₁, t₂, t₃}
  have hS_card : S.card = 3 := by
    simp [S, ht₁₂, ht₁₃, ht₂₃]
  let e : Fin 3 ↪o ℝ := S.orderEmbOfFin hS_card
  have he_root (k : Fin 3) : f (e k) = 0 := by
    have hmem : e k ∈ S := Finset.orderEmbOfFin_mem S hS_card k
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rw [h]
    · exact hf₁
    · exact hf₂
    · exact hf₃
  have hs₁₂ : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have hs₂₃ : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  obtain ⟨u₁, hu₁_mem, hu₁_zero⟩ := exists_hasDerivAt_eq_zero hs₁₂
    (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
    ((he_root 0).trans (he_root 1).symm) (fun t _ ↦ hf_deriv t)
  obtain ⟨u₂, hu₂_mem, hu₂_zero⟩ := exists_hasDerivAt_eq_zero hs₂₃
    (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
    ((he_root 1).trans (he_root 2).symm) (fun t _ ↦ hf_deriv t)
  have hu₁₂ : u₁ < u₂ := lt_trans hu₁_mem.2 hu₂_mem.1
  obtain ⟨w, _, hw_zero⟩ := exists_hasDerivAt_eq_zero hu₁₂
    (fun t _ ↦ (hf'_deriv t).continuousAt.continuousWithinAt)
    (hu₁_zero.trans hu₂_zero.symm) (fun t _ ↦ hf'_deriv t)
  have hρ₁ : ρ₁ = 0 := by
    have h0 : β ^ 2 * ρ₁ * Real.exp (-β * w) = 0 := hw_zero
    have h1 : β ^ 2 * ρ₁ = 0 := (mul_eq_zero.mp h0).resolve_right (Real.exp_ne_zero _)
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hβ)
  have hlin₁ : ρ₂ + ρ₃ * t₁ = 0 := by simpa [hρ₁] using hf₁
  have hlin₂ : ρ₂ + ρ₃ * t₂ = 0 := by simpa [hρ₁] using hf₂
  have hρ₃ : ρ₃ = 0 := by
    have hdiff : ρ₃ * (t₁ - t₂) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr ht₁₂)
  have hρ₂ : ρ₂ = 0 := by rwa [hρ₃, zero_mul, add_zero] at hlin₁
  exact ⟨hρ₁, hρ₂, hρ₃⟩

/-- Positive definiteness of the normalized Fisher information matrix `I` for the
Gompertz--Makeham model whenever `β ≠ 0` and three pairwise distinct ages are observed. -/
theorem gmMakehamModel_fisherInfoMatrix_posDef {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2))
    (hβ : theta0 1 ≠ 0) {i₁ i₂ i₃ : Fin m}
    (hx₁₂ : x i₁ ≠ x i₂) (hx₁₃ : x i₁ ≠ x i₃) (hx₂₃ : x i₂ ≠ x i₃) :
    (fisherInfoMatrix
      (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0)).PosDef := by
  let M := gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0
  refine fisherInfoMatrix_posDef_of_injective M (fun i ↦ gmHazard_pos (x i) theta0) fun v hv ↦ ?_
  let lam := Real.exp (theta0 0)
  let β := theta0 1
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hroot (i : Fin m) : (v 0 / lam) * Real.exp (-β * x i) + v 1 + v 2 * x i = 0 := by
    have hvi := hv i
    rw [inner_scoreBasis_eq] at hvi
    simp only [M, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      tailVec_apply, gradH_gmMakehamModel_zero, gradH_gmMakehamModel_one, gmHazard_def,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hvi
    have hmul : lam * Real.exp (β * x i) *
        ((v 0 / lam) * Real.exp (-β * x i) + v 1 + v 2 * x i) = 0 := by
      calc lam * Real.exp (β * x i) *
              ((v 0 / lam) * Real.exp (-β * x i) + v 1 + v 2 * x i)
          = v 0 * (Real.exp (β * x i) * Real.exp (-β * x i)) +
              lam * Real.exp (β * x i) * v 1 + x i * (lam * Real.exp (β * x i)) * v 2 := by
            field_simp [hlam_pos.ne']
        _ = v 0 + lam * Real.exp (β * x i) * v 1 + x i * (lam * Real.exp (β * x i)) * v 2 := by
            rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
        _ = 0 := by linarith [hvi]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hlam_pos (Real.exp_pos _)).ne'
  obtain ⟨hρ₁, hρ₂, hρ₃⟩ := not_exists_three_roots_exp_add_linear hβ hx₁₂ hx₁₃ hx₂₃
    (hroot i₁) (hroot i₂) (hroot i₃)
  have hv0 : v 0 = 0 := (div_eq_zero_iff.mp hρ₁).resolve_right hlam_pos.ne'
  ext k
  fin_cases k
  · exact hv0
  · exact hρ₂
  · exact hρ₃

/-- Strict positivity `0 < j_eff` of the normalized efficient information for the
Gompertz--Makeham model under three distinct ages and `β ≠ 0`. -/
theorem gmMakehamModel_efficientInfo_pos {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2))
    (hβ : theta0 1 ≠ 0) {i₁ i₂ i₃ : Fin m}
    (hx₁₂ : x i₁ ≠ x i₂) (hx₁₃ : x i₁ ≠ x i₃) (hx₂₃ : x i₂ ≠ x i₃) :
    0 < efficientInfo
      (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) :=
  efficientInfo_pos _
    (gmMakehamModel_fisherInfoMatrix_posDef x eBar heBar kappaBar hkappaBar paramSet theta0
      hβ hx₁₂ hx₁₃ hx₂₃)

end GompertzMakeham

/-! ### 2. Narrow Age Window Information Bound -/

section NarrowWindowBound

/-- Candidate nuisance projection vector `q = ((1 + β x_0) / h_0, -β / h_0)^⊤` around reference
age `x_0` with `h_0 = λ exp(β x_0)`. -/
def qWindow (x₀ lam beta : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![(1 + beta * x₀) / (lam * Real.exp (beta * x₀)),
      -beta / (lam * Real.exp (beta * x₀))]

@[simp]
theorem qWindow_zero (x₀ lam beta : ℝ) :
    qWindow x₀ lam beta 0 = (1 + beta * x₀) / (lam * Real.exp (beta * x₀)) := by
  dsimp only [qWindow]; rfl

@[simp]
theorem qWindow_one (x₀ lam beta : ℝ) :
    qWindow x₀ lam beta 1 = -beta / (lam * Real.exp (beta * x₀)) := by
  dsimp only [qWindow]; rfl

/-- Exact residual identity `1 - r_i^⊤ q_window = 1 - (1 - β (x_i - x_0)) exp(β (x_i - x_0))`. -/
theorem one_sub_gradH_gmMakehamModel_inner_qWindow {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2))
    (x₀ : ℝ) (i : Fin m) :
    1 - ⟪gradH (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) i,
          qWindow x₀ (Real.exp (theta0 0)) (theta0 1)⟫ =
      1 - (1 - theta0 1 * (x i - x₀)) * Real.exp (theta0 1 * (x i - x₀)) := by
  let lam := Real.exp (theta0 0)
  let β := theta0 1
  have hlam_ne : lam ≠ 0 := Real.exp_ne_zero _
  have hexp0_ne : Real.exp (β * x₀) ≠ 0 := Real.exp_ne_zero _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    gradH_gmMakehamModel_zero, gradH_gmMakehamModel_one, gmHazard_def, qWindow_zero, qWindow_one]
  have hratio : Real.exp (β * x i) / Real.exp (β * x₀) = Real.exp (β * (x i - x₀)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hinner : lam * Real.exp (β * x i) * ((1 + β * x₀) / (lam * Real.exp (β * x₀))) +
      x i * (lam * Real.exp (β * x i)) * (-β / (lam * Real.exp (β * x₀))) =
      (1 - β * (x i - x₀)) * Real.exp (β * (x i - x₀)) := by
    calc lam * Real.exp (β * x i) * ((1 + β * x₀) / (lam * Real.exp (β * x₀))) +
            x i * (lam * Real.exp (β * x i)) * (-β / (lam * Real.exp (β * x₀)))
        = (1 - β * (x i - x₀)) * (Real.exp (β * x i) / Real.exp (β * x₀)) := by
          field_simp [hlam_ne, hexp0_ne]
          ring
      _ = (1 - β * (x i - x₀)) * Real.exp (β * (x i - x₀)) := by rw [hratio]
  linarith [hinner]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hinv : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at h2
    linarith
  calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
    _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_nonneg _) hinv
    _ = 4 := by norm_num

/-- Quadratic remainder bound `|1 - (1 - y) exp y| ≤ 2 y^2` for `|y| ≤ 1`. -/
theorem abs_one_sub_one_sub_mul_exp_le {y : ℝ} (hy : |y| ≤ 1) :
    |1 - (1 - y) * Real.exp y| ≤ 2 * y ^ 2 := by
  rw [abs_le] at hy
  let g : ℝ → ℝ := fun t ↦ 1 - (1 - t) * Real.exp t
  have hg_deriv (t : ℝ) : HasDerivAt g (t * Real.exp t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hprod : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp s)
        ((-1) * Real.exp t + (1 - t) * Real.exp t) t :=
      h1.fun_mul (Real.hasDerivAt_exp t)
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hprod).congr_deriv (by ring)
  let hp : ℝ → ℝ := fun t ↦ 2 * t ^ 2 - g t
  let hm : ℝ → ℝ := fun t ↦ 2 * t ^ 2 + g t
  have hp_deriv (t : ℝ) : HasDerivAt hp (t * (4 - Real.exp t)) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t :=
      ((hasDerivAt_const t (2 : ℝ)).fun_mul (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    exact (hsq.fun_sub (hg_deriv t)).congr_deriv (by ring)
  have hm_deriv (t : ℝ) : HasDerivAt hm (t * (4 + Real.exp t)) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t :=
      ((hasDerivAt_const t (2 : ℝ)).fun_mul (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    exact (hsq.fun_add (hg_deriv t)).congr_deriv (by ring)
  have hp0 : hp 0 = 0 := by simp [hp, g]
  have hm0 : hm 0 = 0 := by simp [hm, g]
  have hexp_le_four (t : ℝ) (ht : t ≤ 1) : Real.exp t ≤ 4 :=
    (Real.exp_le_exp.mpr ht).trans exp_one_le_four
  have hp_nonneg : 0 ≤ hp y := by
    rcases le_or_gt 0 y with hy0 | hy0
    · have hmono : MonotoneOn hp (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t _ ↦ (hp_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hp_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hp_deriv t).deriv]
        exact mul_nonneg ht.1.le (sub_nonneg.mpr (hexp_le_four t ht.2.le))
      simpa [hp0] using hmono ⟨le_rfl, zero_le_one⟩ ⟨hy0, hy.2⟩ hy0
    · have hanti : AntitoneOn hp (Set.Icc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
          (fun t _ ↦ (hp_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hp_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hp_deriv t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg ht.2.le
          (sub_nonneg.mpr (hexp_le_four t (ht.2.le.trans zero_le_one)))
      simpa [hp0] using hanti ⟨hy.1, hy0.le⟩ ⟨by norm_num, le_rfl⟩ hy0.le
  have hm_nonneg : 0 ≤ hm y := by
    rcases le_or_gt 0 y with hy0 | hy0
    · have hmono : MonotoneOn hm (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t _ ↦ (hm_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hm_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hm_deriv t).deriv]
        exact mul_nonneg ht.1.le (by linarith [Real.exp_pos t])
      simpa [hm0] using hmono ⟨le_rfl, zero_le_one⟩ ⟨hy0, hy.2⟩ hy0
    · have hanti : AntitoneOn hm (Set.Icc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
          (fun t _ ↦ (hm_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hm_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hm_deriv t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith [Real.exp_pos t])
      simpa [hm0] using hanti ⟨hy.1, hy0.le⟩ ⟨by norm_num, le_rfl⟩ hy0.le
  rw [abs_le]
  dsimp only [hp, hm, g] at hp_nonneg hm_nonneg
  constructor <;> linarith

/-- **Narrow age window upper bound on efficient information**: if
all fitted ages satisfy `|x_i - x_0| ≤ w` with `|β| w ≤ 1`, then
`j_eff ≤ 4 β^4 w^4 ∑_i e_bar_i / h_i`. -/
theorem gmMakehamModel_efficientInfo_le_window {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2))
    (hIθ : (infoThetaTheta
      (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0)).PosDef)
    {x₀ w : ℝ} (hxw : ∀ i : Fin m, |x i - x₀| ≤ w) (hβw : |theta0 1| * w ≤ 1) :
    efficientInfo (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) ≤
      4 * (theta0 1) ^ 4 * w ^ 4 *
        ∑ i : Fin m,
          (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).eBar i /
            (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i theta0 := by
  let M := gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0
  let q := qWindow x₀ (Real.exp (theta0 0)) (theta0 1)
  have hle := efficientInfo_le_wlsProjectionObj M hIθ q
  rw [wlsProjectionObj_def, gmMakehamModel_theta0] at hle
  refine hle.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw_pos : 0 ≤ M.eBar i / M.h i theta0 :=
    div_nonneg (M.eBar_pos i).le (gmHazard_pos (x i) theta0).le
  let y := theta0 1 * (x i - x₀)
  have hy_abs : |y| ≤ 1 := by
    calc |y| = |theta0 1| * |x i - x₀| := abs_mul _ _
      _ ≤ |theta0 1| * w := mul_le_mul_of_nonneg_left (hxw i) (abs_nonneg _)
      _ ≤ 1 := hβw
  have hrem : |1 - ⟪gradH M i, q⟫| ≤ 2 * y ^ 2 := by
    rw [one_sub_gradH_gmMakehamModel_inner_qWindow]
    exact abs_one_sub_one_sub_mul_exp_le hy_abs
  have hsq1 : (1 - ⟪gradH M i, q⟫) ^ 2 ≤ 4 * y ^ 4 := by
    have h1 := sq_le_sq.mpr (hrem.trans (le_abs_self _))
    linarith [show (2 * y ^ 2) ^ 2 = 4 * y ^ 4 by ring]
  have hy4 : y ^ 4 ≤ (theta0 1) ^ 4 * w ^ 4 := by
    have h0 : |y| ^ 4 ≤ (|theta0 1| * w) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _)
        (by
          rw [show y = theta0 1 * (x i - x₀) from rfl, abs_mul]
          exact mul_le_mul_of_nonneg_left (hxw i) (abs_nonneg _)) 4
    have heq1 : |y| ^ 4 = y ^ 4 := by
      calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
        _ = (y ^ 2) ^ 2 := by rw [sq_abs]
        _ = y ^ 4 := by ring
    have heq2 : (|theta0 1| * w) ^ 4 = (theta0 1) ^ 4 * w ^ 4 := by
      calc (|theta0 1| * w) ^ 4 = ((|theta0 1| ^ 2) ^ 2) * w ^ 4 := by ring
        _ = ((theta0 1 ^ 2) ^ 2) * w ^ 4 := by rw [sq_abs]
        _ = (theta0 1) ^ 4 * w ^ 4 := by ring
    linarith
  have hterm : (1 - ⟪gradH M i, q⟫) ^ 2 ≤ 4 * (theta0 1) ^ 4 * w ^ 4 := by linarith
  calc (M.eBar i / M.h i theta0) * (1 - ⟪gradH M i, q⟫) ^ 2
      ≤ (M.eBar i / M.h i theta0) * (4 * (theta0 1) ^ 4 * w ^ 4) :=
        mul_le_mul_of_nonneg_left hterm hw_pos
    _ = 4 * (theta0 1) ^ 4 * w ^ 4 * (M.eBar i / M.h i theta0) := by ring

end NarrowWindowBound

/-! ### 3. Gamma-Gompertz--Makeham Model and Four-Age Rank Proof -/

section GammaGompertzMakeham

/-- Cumulative Gompertz hazard factor `q(x) = (λ / β) (e^{β x} - 1)`. -/
def ggQ (x β lam : ℝ) : ℝ :=
  (lam / β) * (Real.exp (β * x) - 1)

/-- Gamma-frailty survival denominator `s(x) = 1 + γ q(x)`. -/
def ggS (x lam β γ : ℝ) : ℝ :=
  1 + γ * ggQ x β lam

/-- Partial derivative `q_β(x) = (λ / β^2) (β x e^{β x} - (e^{β x} - 1))`. -/
def ggQBeta (x β lam : ℝ) : ℝ :=
  (lam / β ^ 2) * (β * x * Real.exp (β * x) - (Real.exp (β * x) - 1))

/-- Gamma-Gompertz age-dependent hazard
`g(x; λ, β, γ) = λ e^{β x} / (1 + γ (λ / β) (e^{β x} - 1))` parameterized by
`θ = (log λ, β, γ)^⊤ ∈ ℝ^3`. -/
def ggHazard (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Real.exp (θ 0) * Real.exp (θ 1 * x)) / ggS x (Real.exp (θ 0)) (θ 1) (θ 2)

theorem ggS_pos_of_nonneg {x lam β γ : ℝ} (hx : 0 ≤ x) (hlam : 0 < lam) (hβ : 0 < β)
    (hγ : 0 ≤ γ) : 0 < ggS x lam β γ := by
  have hexp : 1 ≤ Real.exp (β * x) := Real.one_le_exp (mul_nonneg hβ.le hx)
  have hq : 0 ≤ ggQ x β lam := mul_nonneg (div_nonneg hlam.le hβ.le) (sub_nonneg.mpr hexp)
  dsimp only [ggS]
  linarith [mul_nonneg hγ hq]

theorem ggHazard_pos {x : ℝ} {θ : EuclideanSpace ℝ (Fin 3)}
    (hS : 0 < ggS x (Real.exp (θ 0)) (θ 1) (θ 2)) :
    0 < ggHazard x θ :=
  div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hS

/-- Gamma-Gompertz--Makeham mortality model on `m` age intervals with ages `x i`, baseline
exposures `eBar i > 0`, Makeham upper bound `kappaBar > 0`, nuisance parameter set `paramSet`,
and true null nuisance parameter `theta0 = (log λ, β, γ)^⊤`. -/
def ggmMakehamModel {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3)) :
    MakehamModel m 3 where
  h i θ := ggHazard (x i) θ
  eBar := eBar
  eBar_pos := heBar
  kappaBar := kappaBar
  kappaBar_pos := hkappaBar
  paramSet := paramSet
  theta0 := theta0

@[simp]
theorem ggmMakehamModel_h {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    (i : Fin m) (θ : EuclideanSpace ℝ (Fin 3)) :
    (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i θ =
      ggHazard (x i) θ := by
  dsimp only [ggmMakehamModel]

@[simp]
theorem ggmMakehamModel_theta0 {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3)) :
    (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).theta0 = theta0 := by
  dsimp only [ggmMakehamModel]

/-- Exact gradient of the Gamma-Gompertz hazard `θ ↦ ggHazard x θ` with respect to
`θ = (log λ, β, γ)^⊤` when `β ≠ 0` and `s(x) ≠ 0`. -/
theorem hasGradientAt_ggHazard (x : ℝ) (θ : EuclideanSpace ℝ (Fin 3))
    (hβ : θ 1 ≠ 0) (hS : ggS x (Real.exp (θ 0)) (θ 1) (θ 2) ≠ 0) :
    HasGradientAt (ggHazard x)
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![ggHazard x θ / ggS x (Real.exp (θ 0)) (θ 1) (θ 2),
          ggHazard x θ *
            (x - θ 2 * ggQBeta x (θ 1) (Real.exp (θ 0)) / ggS x (Real.exp (θ 0)) (θ 1) (θ 2)),
          -(ggHazard x θ * ggQ x (θ 1) (Real.exp (θ 0)) / ggS x (Real.exp (θ 0)) (θ 1) (θ 2))])
      θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  let lam : ℝ := Real.exp (θ 0)
  let β : ℝ := θ 1
  let γ : ℝ := θ 2
  let e : ℝ := Real.exp (β * x)
  let Q : ℝ := ggQ x β lam
  let QB : ℝ := ggQBeta x β lam
  let S : ℝ := ggS x lam β γ
  have hlam_fderiv := (p0.hasFDerivAt (x := θ)).exp
  have hexp_bx_fderiv := ((p1.hasFDerivAt (x := θ)).mul_const x).exp
  have hnum_fderiv := hlam_fderiv.fun_mul hexp_bx_fderiv
  have hβ_inv := (hasFDerivAt_inv hβ).comp θ (p1.hasFDerivAt (x := θ))
  have hq_raw := (hlam_fderiv.fun_mul hβ_inv).fun_mul (hexp_bx_fderiv.sub_const 1)
  have hq_fun : (fun φ : EuclideanSpace ℝ (Fin 3) ↦ ggQ x (φ 1) (Real.exp (φ 0))) =
      fun φ ↦ Real.exp (p0 φ) * ((fun y : ℝ ↦ y⁻¹) ∘ p1) φ * (Real.exp (p1 φ * x) - 1) := by
    ext φ; simp [ggQ, div_eq_mul_inv, p0, p1]
  have hq_fderiv : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 3) ↦ ggQ x (φ 1) (Real.exp (φ 0)))
      (Q • p0 + QB • p1) θ := by
    rw [hq_fun]
    refine hq_raw.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply,
      smul_eq_mul, p0, p1]
    change (lam * β⁻¹) * (e * (x * v 1)) +
        (e - 1) * (lam * ((v 1 * -(β ^ 2)⁻¹)) + β⁻¹ * (lam * v 0)) =
      Q * v 0 + QB * v 1
    dsimp only [Q, QB, ggQ, ggQBeta]
    field_simp [hβ]
    ring
  have hden_fderiv := ((p2.hasFDerivAt (x := θ)).fun_mul hq_fderiv).const_add 1
  have hS_inv := (hasFDerivAt_inv hS).comp θ hden_fderiv
  have hquot := hnum_fderiv.fun_mul hS_inv
  have hfun : ggHazard x = fun φ : EuclideanSpace ℝ (Fin 3) ↦
      (Real.exp (p0 φ) * Real.exp (p1 φ * x)) *
        ((fun y : ℝ ↦ y⁻¹) ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦
          1 + p2 y * ggQ x (y 1) (Real.exp (y 0))) φ := by
    ext φ; simp [ggHazard, ggS, div_eq_mul_inv, p0, p1, p2]
  refine (hquot.congr_of_eventuallyEq
    (Eventually.of_forall fun φ ↦ congrFun hfun φ)).congr_fderiv ?_
  ext v
  symm
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply,
    smul_eq_mul, p0, p1, p2]
  have hv0 : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![ggHazard x θ / S, ggHazard x θ * (x - γ * QB / S),
        -(ggHazard x θ * Q / S)]).ofLp 0 = ggHazard x θ / S := rfl
  have hv1 : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![ggHazard x θ / S, ggHazard x θ * (x - γ * QB / S),
        -(ggHazard x θ * Q / S)]).ofLp 1 = ggHazard x θ * (x - γ * QB / S) := rfl
  have hv2 : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![ggHazard x θ / S, ggHazard x θ * (x - γ * QB / S),
        -(ggHazard x θ * Q / S)]).ofLp 2 = -(ggHazard x θ * Q / S) := rfl
  have hHaz_eq : ggHazard x θ = (lam * e) / S := rfl
  have hS_eq : 1 + γ * Q = S := rfl
  change v 0 * _ + v 1 * _ + v 2 * _ = _
  rw [hv0, hv1, hv2, hHaz_eq]
  change v 0 * (lam * e / S / S) + v 1 * (lam * e / S * (x - γ * QB / S)) +
      v 2 * -(lam * e / S * Q / S) =
    (lam * e) * ((γ * (Q * v 0 + QB * v 1) + Q * v 2) * -(S ^ 2)⁻¹) +
      (1 + γ * Q)⁻¹ * (lam * (e * (x * v 1)) + e * (lam * v 0))
  have hS_ne : S ≠ 0 := hS
  have hS_val : S = 1 + γ * Q := rfl
  rw [hS_eq]
  field_simp [hS_ne]
  rw [hS_val]
  ring

theorem gradH_ggmMakehamModel_zero {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    (i : Fin m) (hβ : theta0 1 ≠ 0)
    (hS : ggS (x i) (Real.exp (theta0 0)) (theta0 1) (theta0 2) ≠ 0) :
    gradH (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) i 0 =
      ggHazard (x i) theta0 / ggS (x i) (Real.exp (theta0 0)) (theta0 1) (theta0 2) := by
  rw [gradH_def]
  have hfn : (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i =
      ggHazard (x i) := rfl
  rw [hfn, ggmMakehamModel_theta0, (hasGradientAt_ggHazard (x i) theta0 hβ hS).gradient]
  rfl

theorem gradH_ggmMakehamModel_one {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    (i : Fin m) (hβ : theta0 1 ≠ 0)
    (hS : ggS (x i) (Real.exp (theta0 0)) (theta0 1) (theta0 2) ≠ 0) :
    gradH (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) i 1 =
      ggHazard (x i) theta0 *
        (x i - theta0 2 * ggQBeta (x i) (theta0 1) (Real.exp (theta0 0)) /
          ggS (x i) (Real.exp (theta0 0)) (theta0 1) (theta0 2)) := by
  rw [gradH_def]
  have hfn : (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i =
      ggHazard (x i) := rfl
  rw [hfn, ggmMakehamModel_theta0, (hasGradientAt_ggHazard (x i) theta0 hβ hS).gradient]
  rfl

theorem gradH_ggmMakehamModel_two {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    (i : Fin m) (hβ : theta0 1 ≠ 0)
    (hS : ggS (x i) (Real.exp (theta0 0)) (theta0 1) (theta0 2) ≠ 0) :
    gradH (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) i 2 =
      -(ggHazard (x i) theta0 * ggQ (x i) (theta0 1) (Real.exp (theta0 0)) /
        ggS (x i) (Real.exp (theta0 0)) (theta0 1) (theta0 2)) := by
  rw [gradH_def]
  have hfn : (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i =
      ggHazard (x i) := rfl
  rw [hfn, ggmMakehamModel_theta0, (hasGradientAt_ggHazard (x i) theta0 hβ hS).gradient]
  rfl

/-- Local `C^3` smoothness of the Gamma-Gompertz hazard near `θ_0` for `(A3)` whenever
`β_0 ≠ 0` and `s(x_i) > 0`. -/
theorem ggmMakehamModel_h_contDiffOn {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    (hβ : theta0 1 ≠ 0)
    (hS : ∀ i : Fin m, 0 < ggS (x i) (Real.exp (theta0 0)) (theta0 1) (theta0 2)) :
    ∃ U ∈ 𝓝 theta0, ∀ i : Fin m,
      ContDiffOn ℝ 3
        ((ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i) U := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  let U₀ : Set (EuclideanSpace ℝ (Fin 3)) := {φ | φ 1 ≠ 0}
  have hU₀_open : IsOpen U₀ := isOpen_ne.preimage p1.continuous
  have hden_U₀ (i : Fin m) :
      ContDiffOn ℝ 3
        (fun φ : EuclideanSpace ℝ (Fin 3) ↦ ggS (x i) (Real.exp (φ 0)) (φ 1) (φ 2)) U₀ := by
    unfold ggS ggQ
    refine contDiffOn_const.add (p2.contDiff.contDiffOn.mul ?_)
    refine ContDiffOn.mul ?_
      ((Real.contDiff_exp.comp (p1.contDiff.mul contDiff_const)).sub contDiff_const).contDiffOn
    exact (Real.contDiff_exp.comp p0.contDiff).contDiffOn.div p1.contDiff.contDiffOn
      fun _ hφ ↦ hφ
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    U₀ ∩ ⋂ i : Fin m, (U₀ ∩ {φ | 0 < ggS (x i) (Real.exp (φ 0)) (φ 1) (φ 2)})
  have hU_open : IsOpen U :=
    hU₀_open.inter (isOpen_iInter_of_finite fun i ↦
      (hden_U₀ i).continuousOn.isOpen_inter_preimage hU₀_open isOpen_Ioi)
  have hU_mem : theta0 ∈ U :=
    ⟨hβ, Set.mem_iInter.mpr fun i ↦ ⟨hβ, hS i⟩⟩
  refine ⟨U, hU_open.mem_nhds hU_mem, fun i ↦ ?_⟩
  have hnum : ContDiffOn ℝ 3
      (fun φ : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (φ 0) * Real.exp (φ 1 * x i)) U :=
    ((Real.contDiff_exp.comp p0.contDiff).mul
      (Real.contDiff_exp.comp (p1.contDiff.mul contDiff_const))).contDiffOn
  exact hnum.div ((hden_U₀ i).mono Set.inter_subset_left) fun φ hφ ↦
    ((Set.mem_iInter.mp hφ.2 i).2).ne'

/-- Basis-transformation matrix `C ∈ ℝ^{4 × 4}` expressing the rescaled Gamma-Gompertz--Makeham
derivative columns in the basis `(e^{-β x}, 1, x, e^{β x})^⊤`. -/
def ggmCoeffMatrix (lam β γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := 1 - γ * lam / β
  let B := γ * lam / β
  ![![A ^ 2 / lam, 0, 0, 0],
    ![2 * A * B / lam, 1, -B / β, lam / β],
    ![0, 0, A, 0],
    ![B ^ 2 / lam, 0, B / β, -lam / β]]

/-- Exact determinant `det C = -(1 - γ λ / β)^3 / β`. -/
theorem det_ggmCoeffMatrix {lam β γ : ℝ} (hlam : lam ≠ 0) :
    (ggmCoeffMatrix lam β γ).det = -(1 - γ * lam / β) ^ 3 / β := by
  have h01 : ggmCoeffMatrix lam β γ 0 1 = 0 := rfl
  have h02 : ggmCoeffMatrix lam β γ 0 2 = 0 := rfl
  have h03 : ggmCoeffMatrix lam β γ 0 3 = 0 := rfl
  have h00 : ggmCoeffMatrix lam β γ 0 0 = (1 - γ * lam / β) ^ 2 / lam := rfl
  have hs0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hs1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, h01, h02, h03, h00, mul_zero, zero_mul, add_zero,
    Fin.succAbove_zero]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, hs0, hs1, hs2]
  have h11 : ggmCoeffMatrix lam β γ 1 1 = 1 := rfl
  have h12 : ggmCoeffMatrix lam β γ 1 2 = -(γ * lam / β) / β := rfl
  have h13 : ggmCoeffMatrix lam β γ 1 3 = lam / β := rfl
  have h21 : ggmCoeffMatrix lam β γ 2 1 = 0 := rfl
  have h22 : ggmCoeffMatrix lam β γ 2 2 = 1 - γ * lam / β := rfl
  have h23 : ggmCoeffMatrix lam β γ 2 3 = 0 := rfl
  have h31 : ggmCoeffMatrix lam β γ 3 1 = 0 := rfl
  have h32 : ggmCoeffMatrix lam β γ 3 2 = (γ * lam / β) / β := rfl
  have h33 : ggmCoeffMatrix lam β γ 3 3 = -lam / β := rfl
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  by_cases hβ0 : β = 0
  · subst hβ0; simp
  · field_simp [hlam, hβ0]; ring

/-- **Rolle's theorem four-point linear independence**: for `β ≠ 0`, a linear
combination `ρ₁ exp(-β t) + ρ₂ + ρ₃ t + ρ₄ exp(β t)` cannot vanish at four pairwise distinct real
points unless `ρ₁ = ρ₂ = ρ₃ = ρ₄ = 0`. -/
theorem not_exists_four_roots_exp_neg_add_linear_add_exp {β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (hβ : β ≠ 0)
    {t₁ t₂ t₃ t₄ : ℝ}
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₁₄ : t₁ ≠ t₄)
    (ht₂₃ : t₂ ≠ t₃) (ht₂₄ : t₂ ≠ t₄) (ht₃₄ : t₃ ≠ t₄)
    (hf₁ : ρ₁ * Real.exp (-β * t₁) + ρ₂ + ρ₃ * t₁ + ρ₄ * Real.exp (β * t₁) = 0)
    (hf₂ : ρ₁ * Real.exp (-β * t₂) + ρ₂ + ρ₃ * t₂ + ρ₄ * Real.exp (β * t₂) = 0)
    (hf₃ : ρ₁ * Real.exp (-β * t₃) + ρ₂ + ρ₃ * t₃ + ρ₄ * Real.exp (β * t₃) = 0)
    (hf₄ : ρ₁ * Real.exp (-β * t₄) + ρ₂ + ρ₃ * t₄ + ρ₄ * Real.exp (β * t₄) = 0) :
    ρ₁ = 0 ∧ ρ₂ = 0 ∧ ρ₃ = 0 ∧ ρ₄ = 0 := by
  let f : ℝ → ℝ := fun t ↦ ρ₁ * Real.exp (-β * t) + ρ₂ + ρ₃ * t + ρ₄ * Real.exp (β * t)
  let f' : ℝ → ℝ := fun t ↦ -β * ρ₁ * Real.exp (-β * t) + ρ₃ + β * ρ₄ * Real.exp (β * t)
  let f'' : ℝ → ℝ := fun t ↦ β ^ 2 * (ρ₁ * Real.exp (-β * t) + ρ₄ * Real.exp (β * t))
  have hf_deriv (t : ℝ) : HasDerivAt f (f' t) t := by
    have he1 : HasDerivAt (fun s ↦ ρ₁ * Real.exp (-β * s)) (-β * ρ₁ * Real.exp (-β * t)) t :=
      ((hasDerivAt_const t ρ₁).fun_mul
        ((hasDerivAt_const t (-β)).fun_mul (hasDerivAt_id' t)).exp).congr_deriv (by ring)
    have hl : HasDerivAt (fun s ↦ ρ₃ * s) ρ₃ t :=
      ((hasDerivAt_const t ρ₃).fun_mul (hasDerivAt_id' t)).congr_deriv (by ring)
    have he2 : HasDerivAt (fun s ↦ ρ₄ * Real.exp (β * s)) (β * ρ₄ * Real.exp (β * t)) t :=
      ((hasDerivAt_const t ρ₄).fun_mul
        ((hasDerivAt_const t β).fun_mul (hasDerivAt_id' t)).exp).congr_deriv (by ring)
    exact (((he1.fun_add (hasDerivAt_const t ρ₂)).fun_add hl).fun_add he2).congr_deriv
      (by dsimp only [f']; ring)
  have hf'_deriv (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have he1 : HasDerivAt (fun s ↦ -β * ρ₁ * Real.exp (-β * s))
        (β ^ 2 * ρ₁ * Real.exp (-β * t)) t :=
      ((hasDerivAt_const t (-β * ρ₁)).fun_mul
        ((hasDerivAt_const t (-β)).fun_mul (hasDerivAt_id' t)).exp).congr_deriv (by ring)
    have he2 : HasDerivAt (fun s ↦ β * ρ₄ * Real.exp (β * s))
        (β ^ 2 * ρ₄ * Real.exp (β * t)) t :=
      ((hasDerivAt_const t (β * ρ₄)).fun_mul
        ((hasDerivAt_const t β).fun_mul (hasDerivAt_id' t)).exp).congr_deriv (by ring)
    exact ((he1.fun_add (hasDerivAt_const t ρ₃)).fun_add he2).congr_deriv
      (by dsimp only [f'']; ring)
  let S : Finset ℝ := {t₁, t₂, t₃, t₄}
  have hS_card : S.card = 4 := by
    simp [S, ht₁₂, ht₁₃, ht₁₄, ht₂₃, ht₂₄, ht₃₄]
  let e : Fin 4 ↪o ℝ := S.orderEmbOfFin hS_card
  have he_root (k : Fin 4) : f (e k) = 0 := by
    have hmem : e k ∈ S := Finset.orderEmbOfFin_mem S hS_card k
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rw [h]
    · exact hf₁
    · exact hf₂
    · exact hf₃
    · exact hf₄
  have hs₀₁ : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hs₁₂ : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hs₂₃ : e 2 < e 3 := e.strictMono (by decide : (2 : Fin 4) < 3)
  obtain ⟨u₁, hu₁_mem, hu₁_zero⟩ := exists_hasDerivAt_eq_zero hs₀₁
    (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
    ((he_root 0).trans (he_root 1).symm) (fun t _ ↦ hf_deriv t)
  obtain ⟨u₂, hu₂_mem, hu₂_zero⟩ := exists_hasDerivAt_eq_zero hs₁₂
    (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
    ((he_root 1).trans (he_root 2).symm) (fun t _ ↦ hf_deriv t)
  obtain ⟨u₃, hu₃_mem, hu₃_zero⟩ := exists_hasDerivAt_eq_zero hs₂₃
    (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
    ((he_root 2).trans (he_root 3).symm) (fun t _ ↦ hf_deriv t)
  have hu₁₂ : u₁ < u₂ := lt_trans hu₁_mem.2 hu₂_mem.1
  have hu₂₃ : u₂ < u₃ := lt_trans hu₂_mem.2 hu₃_mem.1
  obtain ⟨w₁, hw₁_mem, hw₁_zero⟩ := exists_hasDerivAt_eq_zero hu₁₂
    (fun t _ ↦ (hf'_deriv t).continuousAt.continuousWithinAt)
    (hu₁_zero.trans hu₂_zero.symm) (fun t _ ↦ hf'_deriv t)
  obtain ⟨w₂, hw₂_mem, hw₂_zero⟩ := exists_hasDerivAt_eq_zero hu₂₃
    (fun t _ ↦ (hf'_deriv t).continuousAt.continuousWithinAt)
    (hu₂_zero.trans hu₃_zero.symm) (fun t _ ↦ hf'_deriv t)
  have hw₁₂ : w₁ ≠ w₂ := (lt_trans hw₁_mem.2 hw₂_mem.1).ne
  have hexp_eq (w : ℝ) (hw : f'' w = 0) : ρ₁ + ρ₄ * Real.exp (2 * β * w) = 0 := by
    have h1 : ρ₁ * Real.exp (-β * w) + ρ₄ * Real.exp (β * w) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hβ)
    calc ρ₁ + ρ₄ * Real.exp (2 * β * w)
        = ρ₁ * (Real.exp (-β * w) * Real.exp (β * w)) +
            ρ₄ * (Real.exp (β * w) * Real.exp (β * w)) := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add]
          congr 2; ring
      _ = (ρ₁ * Real.exp (-β * w) + ρ₄ * Real.exp (β * w)) * Real.exp (β * w) := by ring
      _ = 0 := by rw [h1, zero_mul]
  have heq1 := hexp_eq w₁ hw₁_zero
  have heq2 := hexp_eq w₂ hw₂_zero
  have hρ₄ : ρ₄ = 0 := by
    have hdiff : ρ₄ * (Real.exp (2 * β * w₁) - Real.exp (2 * β * w₂)) = 0 := by linarith
    refine (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr fun hexp ↦ hw₁₂ ?_)
    have harg := Real.exp_injective hexp
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hβ) harg
  have hρ₁ : ρ₁ = 0 := by simpa [hρ₄] using heq1
  have hlin₁ : ρ₂ + ρ₃ * t₁ = 0 := by simpa [hρ₁, hρ₄] using hf₁
  have hlin₂ : ρ₂ + ρ₃ * t₂ = 0 := by simpa [hρ₁, hρ₄] using hf₂
  have hρ₃ : ρ₃ = 0 := by
    have hdiff : ρ₃ * (t₁ - t₂) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr ht₁₂)
  have hρ₂ : ρ₂ = 0 := by rwa [hρ₃, zero_mul, add_zero] at hlin₁
  exact ⟨hρ₁, hρ₂, hρ₃, hρ₄⟩

/-- Positive definiteness of the normalized Fisher information matrix `I` for the
Gamma-Gompertz--Makeham model under both `γ_0 > 0` and `γ_0 = 0` whenever `β > 0`, `γ_0 ≥ 0`,
`λ γ_0 ≠ β`, ages are nonnegative (`0 ≤ x_i`), and four pairwise distinct ages are observed. -/
theorem ggmMakehamModel_fisherInfoMatrix_posDef {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    (hx_nonneg : ∀ i : Fin m, 0 ≤ x i) (hβ : 0 < theta0 1) (hγ : 0 ≤ theta0 2)
    (hident : Real.exp (theta0 0) * theta0 2 ≠ theta0 1)
    {i₁ i₂ i₃ i₄ : Fin m}
    (hx₁₂ : x i₁ ≠ x i₂) (hx₁₃ : x i₁ ≠ x i₃) (hx₁₄ : x i₁ ≠ x i₄)
    (hx₂₃ : x i₂ ≠ x i₃) (hx₂₄ : x i₂ ≠ x i₄) (hx₃₄ : x i₃ ≠ x i₄) :
    (fisherInfoMatrix
      (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0)).PosDef := by
  let M := ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0
  let lam : ℝ := Real.exp (theta0 0)
  let β : ℝ := theta0 1
  let γ : ℝ := theta0 2
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hS_pos (i : Fin m) : 0 < ggS (x i) lam β γ :=
    ggS_pos_of_nonneg (hx_nonneg i) hlam_pos hβ hγ
  refine fisherInfoMatrix_posDef_of_injective M (fun i ↦ ggHazard_pos (hS_pos i)) fun v hv ↦ ?_
  let C := ggmCoeffMatrix lam β γ
  let ρ : Fin 4 → ℝ := C.mulVec v.ofLp
  have hroot (i : Fin m) :
      ρ 0 * Real.exp (-β * x i) + ρ 1 + ρ 2 * x i + ρ 3 * Real.exp (β * x i) = 0 := by
    have hvi := hv i
    rw [inner_scoreBasis_eq] at hvi
    have hs0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have hs1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    simp only [M, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      tailVec_apply, hs0, hs1, hs2,
      gradH_ggmMakehamModel_zero _ _ _ _ _ _ _ i hβ.ne' (hS_pos i).ne',
      gradH_ggmMakehamModel_one _ _ _ _ _ _ _ i hβ.ne' (hS_pos i).ne',
      gradH_ggmMakehamModel_two _ _ _ _ _ _ _ i hβ.ne' (hS_pos i).ne'] at hvi
    let S := ggS (x i) lam β γ
    have hprod : (S ^ 2 / (lam * Real.exp (β * x i))) *
        (v 0 + (ggHazard (x i) theta0 / S) * v 1 +
          (ggHazard (x i) theta0 *
            (x i - γ * ggQBeta (x i) β lam / S)) * v 2 +
          (-(ggHazard (x i) theta0 * ggQ (x i) β lam / S)) * v 3) = 0 := by
      have hvi_ord : v 0 + (ggHazard (x i) theta0 / S) * v 1 +
          (ggHazard (x i) theta0 *
            (x i - γ * ggQBeta (x i) β lam / S)) * v 2 +
          (-(ggHazard (x i) theta0 * ggQ (x i) β lam / S)) * v 3 = 0 := by
        linarith [hvi]
      rw [hvi_ord, mul_zero]
    have hlin_comb :
        ρ 0 * Real.exp (-β * x i) + ρ 1 + ρ 2 * x i + ρ 3 * Real.exp (β * x i) =
          (S ^ 2 / (lam * Real.exp (β * x i))) *
            (v 0 + (ggHazard (x i) theta0 / S) * v 1 +
              (ggHazard (x i) theta0 *
                (x i - γ * ggQBeta (x i) β lam / S)) * v 2 +
              (-(ggHazard (x i) theta0 * ggQ (x i) β lam / S)) * v 3) := by
      let A := 1 - γ * lam / β
      let B := γ * lam / β
      let e := Real.exp (β * x i)
      have hρ0 : ρ 0 = (A ^ 2 / lam) * v 0 := by
        simp [ρ, C, ggmCoeffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, A]
      have hρ1 : ρ 1 = (2 * A * B / lam) * v 0 + v 1 + (-B / β) * v 2 + (lam / β) * v 3 := by
        simp [ρ, C, ggmCoeffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, A, B]
      have hρ2 : ρ 2 = A * v 2 := by
        simp [ρ, C, ggmCoeffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, A]
      have hρ3 : ρ 3 = (B ^ 2 / lam) * v 0 + (B / β) * v 2 + (-lam / β) * v 3 := by
        simp [ρ, C, ggmCoeffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, B]
      have hS_split : S = A + B * e := by dsimp only [S, ggS, ggQ, A, B, e]; ring
      have hγlam : γ * lam = B * β := by
        dsimp only [B]; rw [div_mul_cancel₀ _ hβ.ne']
      have hHaz_eq : ggHazard (x i) theta0 = (lam * e) / S := rfl
      have hS_ne : S ≠ 0 := (hS_pos i).ne'
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      have hexp_ne : e ≠ 0 := Real.exp_ne_zero _
      have hβ_ne : β ≠ 0 := hβ.ne'
      have hneg : Real.exp (-β * x i) = e⁻¹ := by rw [neg_mul, Real.exp_neg]
      have hc0 : (A ^ 2 / lam) * e⁻¹ + (2 * A * B / lam) + (B ^ 2 / lam) * e =
          S ^ 2 / (lam * e) := by
        rw [hS_split]; field_simp [hlam_ne, hexp_ne]; ring
      have hc1 : (1 : ℝ) = (S ^ 2 / (lam * e)) * ((lam * e / S) / S) := by
        field_simp [hS_ne, hlam_ne, hexp_ne]
      have hc2 : (-B / β) + A * x i + (B / β) * e =
          (S ^ 2 / (lam * e)) *
            ((lam * e / S) * (x i - γ * ggQBeta (x i) β lam / S)) := by
        have hq : γ * ggQBeta (x i) β lam = B * x i * e - (B / β) * (e - 1) := by
          dsimp only [ggQBeta]
          change γ * ((lam / β ^ 2) * (β * x i * e - (e - 1))) = _
          calc γ * ((lam / β ^ 2) * (β * x i * e - (e - 1)))
              = ((γ * lam) / β ^ 2) * (β * x i * e - (e - 1)) := by ring
            _ = ((B * β) / β ^ 2) * (β * x i * e - (e - 1)) := by rw [hγlam]
            _ = B * x i * e - (B / β) * (e - 1) := by field_simp [hβ_ne]
        rw [hq]
        have hnum : S * x i - (B * x i * e - (B / β) * (e - 1)) =
            (-B / β) + A * x i + (B / β) * e := by
          rw [hS_split]; ring
        calc (-B / β) + A * x i + (B / β) * e
            = S * x i - (B * x i * e - (B / β) * (e - 1)) := hnum.symm
          _ = (S ^ 2 / (lam * e)) *
                ((lam * e / S) * (x i - (B * x i * e - (B / β) * (e - 1)) / S)) := by
              field_simp [hS_ne, hlam_ne, hexp_ne]
      have hc3 : (lam / β) + (-lam / β) * e =
          (S ^ 2 / (lam * e)) * (-((lam * e / S) * ggQ (x i) β lam / S)) := by
        dsimp only [ggQ]
        change _ = (S ^ 2 / (lam * e)) * (-((lam * e / S) * ((lam / β) * (e - 1)) / S))
        field_simp [hS_ne, hlam_ne, hexp_ne, hβ_ne]; ring
      rw [hρ0, hρ1, hρ2, hρ3, hneg, hHaz_eq]
      change ((A ^ 2 / lam) * v 0) * e⁻¹ +
          ((2 * A * B / lam) * v 0 + v 1 + (-B / β) * v 2 + (lam / β) * v 3) +
          (A * v 2) * x i +
          ((B ^ 2 / lam) * v 0 + (B / β) * v 2 + (-lam / β) * v 3) * e =
        (S ^ 2 / (lam * e)) * (v 0 + (lam * e / S / S) * v 1 +
          ((lam * e / S) * (x i - γ * ggQBeta (x i) β lam / S)) * v 2 +
          (-((lam * e / S) * ggQ (x i) β lam / S)) * v 3)
      linear_combination (v 0 : ℝ) * hc0 + (v 1 : ℝ) * hc1 + (v 2 : ℝ) * hc2 + (v 3 : ℝ) * hc3
    rw [hlin_comb, hprod]
  obtain ⟨hρ₀, hρ₁, hρ₂, hρ₃⟩ := not_exists_four_roots_exp_neg_add_linear_add_exp hβ.ne'
    hx₁₂ hx₁₃ hx₁₄ hx₂₃ hx₂₄ hx₃₄ (hroot i₁) (hroot i₂) (hroot i₃) (hroot i₄)
  have hρ_zero : C.mulVec v.ofLp = 0 := by
    ext k
    fin_cases k
    · exact hρ₀
    · exact hρ₁
    · exact hρ₂
    · exact hρ₃
  have hA_ne : 1 - γ * lam / β ≠ 0 := by
    intro hA0
    apply hident
    have h1 : β - γ * lam = 0 := by
      have := mul_eq_zero_of_left hA0 β
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hβ.ne'] at this
      exact this
    linarith [mul_comm lam γ]
  have hdet_ne : C.det ≠ 0 := by
    rw [det_ggmCoeffMatrix hlam_pos.ne']
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hA_ne)) hβ.ne'
  have hv_lp : v.ofLp = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det C).mpr
      (isUnit_iff_ne_zero.mpr hdet_ne)) (hρ_zero.trans (Matrix.mulVec_zero C).symm)
  ext k
  exact congrFun hv_lp k

/-- Strict positivity `0 < j_eff` of the normalized efficient information for the
Gamma-Gompertz--Makeham model under both `γ_0 > 0` and `γ_0 = 0`. -/
theorem ggmMakehamModel_efficientInfo_pos {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    (hx_nonneg : ∀ i : Fin m, 0 ≤ x i) (hβ : 0 < theta0 1) (hγ : 0 ≤ theta0 2)
    (hident : Real.exp (theta0 0) * theta0 2 ≠ theta0 1)
    {i₁ i₂ i₃ i₄ : Fin m}
    (hx₁₂ : x i₁ ≠ x i₂) (hx₁₃ : x i₁ ≠ x i₃) (hx₁₄ : x i₁ ≠ x i₄)
    (hx₂₃ : x i₂ ≠ x i₃) (hx₂₄ : x i₂ ≠ x i₄) (hx₃₄ : x i₃ ≠ x i₄) :
    0 < efficientInfo
      (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) :=
  efficientInfo_pos _
    (ggmMakehamModel_fisherInfoMatrix_posDef x eBar heBar kappaBar hkappaBar paramSet theta0
      hx_nonneg hβ hγ hident hx₁₂ hx₁₃ hx₁₄ hx₂₃ hx₂₄ hx₃₄)

end GammaGompertzMakeham

end Papers.arxiv_2610_03685

end
