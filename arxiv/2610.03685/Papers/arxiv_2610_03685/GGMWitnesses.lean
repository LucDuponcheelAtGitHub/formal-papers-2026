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

public import Papers.arxiv_2610_03685.ZeroFrailtyTesting
public import Papers.arxiv_2610_03685.MortalityModels
public import Papers.arxiv_2610_03685.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Concrete Gamma-Gompertz--Makeham Non-Vacuity Witnesses

Four-age global identifiability on `{0, 1, 2, 3}`, `C^3` smoothness and positive-definite Fisher
information for the reordered zero-frailty model `ggmZeroFrailtyModel`, an active
`AssumptionsA1toA4` witness at `γ_0 = 1/10`, and an active
`JointBoundaryAssumptions` witness at `γ_0 = 0` with negative covariance
`k_{12} = -(20/13) / log 2 < 0`.

## Source correspondence

* Section 2.4, Section 2.5, Appendix D.1, and Appendix D.3 in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-! ### 0. Private Helpers -/

section Helpers
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev E2 := E 2
private abbrev P0 {m p : ℕ} (M : MakehamModel m p) (n : ℕ) := poissonExperiment M n 0 M.theta0
private abbrev clm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) A
private lemma dot_mulVec_inner {k} (A : Matrix (Fin k) (Fin k) ℝ) (x : E k) :
    x.ofLp ⬝ᵥ A.mulVec x.ofLp = ⟪x, clm A x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
end Helpers

/-! ### 6. Concrete Gamma-Gompertz--Makeham Witnesses -/

section GGMWitnesses
/-- Gamma-Gompertz--Makeham `MakehamModel m (1 + 2)` ordered as `(γ, log λ, β)^⊤` for joint
zero-frailty boundary asymptotics. -/
def ggmZeroFrailtyModel {m : ℕ} (x eBar : Fin m → ℝ) (heBar : ∀ i : Fin m, 0 < eBar i)
    (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (theta0 : EuclideanSpace ℝ (Fin (1 + 2))) : MakehamModel m (1 + 2) where
  h i φ := ggHazard (x i) ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![φ 1, φ 2, φ 0])
  eBar := eBar; eBar_pos := heBar; kappaBar := kappaBar; kappaBar_pos := hkappaBar
  paramSet := paramSet; theta0 := theta0
@[simp] theorem ggmZeroFrailtyModel_h {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (theta0 : EuclideanSpace ℝ (Fin (1 + 2))) (i : Fin m) (φ : EuclideanSpace ℝ (Fin (1 + 2))) :
    (ggmZeroFrailtyModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i φ =
      ggHazard (x i) ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![φ 1, φ 2, φ 0]) := by
  dsimp only [ggmZeroFrailtyModel]
@[simp] theorem ggmZeroFrailtyModel_theta0 {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (theta0 : EuclideanSpace ℝ (Fin (1 + 2))) :
    (ggmZeroFrailtyModel x eBar heBar kappaBar hkappaBar paramSet theta0).theta0 = theta0 := by
  dsimp only [ggmZeroFrailtyModel]
private def ggPermCLM : E (1 + 2) →L[ℝ] E 3 := (Matrix.of (fun (i : Fin 3) (j : Fin (1 + 2)) ↦
  ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] i j)).toEuclideanLin.toContinuousLinearMap
private lemma ggPermCLM_apply (φ : E (1 + 2)) :
    ggPermCLM φ = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![φ 1, φ 2, φ 0] := by
  ext i; fin_cases i <;>
    simp [ggPermCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- Local `C^3` smoothness of `ggmZeroFrailtyModel` near `theta0` whenever `β_0 ≠ 0` and
`s(x_i) > 0`. -/
theorem ggmZeroFrailtyModel_h_contDiffOn {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (theta0 : EuclideanSpace ℝ (Fin (1 + 2))) (hβ : theta0 2 ≠ 0)
    (hS : ∀ i : Fin m, 0 < ggS (x i) (Real.exp (theta0 1)) (theta0 2) (theta0 0)) :
    ∃ U ∈ 𝓝 theta0, ∀ i : Fin m, ContDiffOn ℝ 3
      ((ggmZeroFrailtyModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i) U := by
  let θ₀' := ggPermCLM theta0; have hθ₀' : θ₀' = _ := ggPermCLM_apply theta0
  obtain ⟨U₀, hU₀, hcd₀⟩ := ggmMakehamModel_h_contDiffOn x eBar heBar kappaBar hkappaBar
    (ggPermCLM '' paramSet) θ₀' (by simpa [hθ₀'] using hβ) (fun i ↦ by simpa [hθ₀'] using hS i)
  exact ⟨ggPermCLM ⁻¹' U₀, ggPermCLM.continuous.continuousAt.preimage_mem_nhds hU₀, fun i ↦
    ((hcd₀ i).comp ggPermCLM.contDiff.contDiffOn (Set.mapsTo_preimage _ _)).congr fun _ _ ↦ by
      simp [ggmMakehamModel_h, ggPermCLM_apply]⟩
/-- Positive definiteness of the Fisher information matrix for `ggmZeroFrailtyModel` under four
distinct nonnegative ages. -/
theorem ggmZeroFrailtyModel_fisherInfoMatrix_posDef {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (theta0 : EuclideanSpace ℝ (Fin (1 + 2))) (hx_nonneg : ∀ i : Fin m, 0 ≤ x i)
    (hβ : 0 < theta0 2) (hγ : 0 ≤ theta0 0) (hident : Real.exp (theta0 1) * theta0 0 ≠ theta0 2)
    {i₁ i₂ i₃ i₄ : Fin m} (hx₁₂ : x i₁ ≠ x i₂) (hx₁₃ : x i₁ ≠ x i₃) (hx₁₄ : x i₁ ≠ x i₄)
    (hx₂₃ : x i₂ ≠ x i₃) (hx₂₄ : x i₂ ≠ x i₄) (hx₃₄ : x i₃ ≠ x i₄) :
    (fisherInfoMatrix
      (ggmZeroFrailtyModel x eBar heBar kappaBar hkappaBar paramSet theta0)).PosDef := by
  let M := ggmZeroFrailtyModel x eBar heBar kappaBar hkappaBar paramSet theta0
  let θ₀' := ggPermCLM theta0; have hθ₀' : θ₀' = _ := ggPermCLM_apply theta0
  let M₀ := ggmMakehamModel x eBar heBar kappaBar hkappaBar (ggPermCLM '' paramSet) θ₀'
  have hS0' (i : Fin m) : 0 < ggS (x i) (Real.exp (θ₀' 0)) (θ₀' 1) (θ₀' 2) :=
    hθ₀'.symm ▸ ggS_pos_of_nonneg (hx_nonneg i) (Real.exp_pos _) hβ hγ
  have hI₀ := ggmMakehamModel_fisherInfoMatrix_posDef x eBar heBar kappaBar hkappaBar
    (ggPermCLM '' paramSet) θ₀' hx_nonneg (by simpa [hθ₀'] using hβ)
    (by simpa [hθ₀'] using hγ) (by simpa [hθ₀'] using hident) hx₁₂ hx₁₃ hx₁₄ hx₂₃ hx₂₄ hx₃₄
  refine fisherInfoMatrix_posDef_of_injective M (fun i ↦ by
    simpa only [M, ggmZeroFrailtyModel_h, ggmZeroFrailtyModel_theta0, ← hθ₀'] using
      ggHazard_pos (hS0' i)) fun v hv ↦ ?_
  let w := consVec (v 0) (ggPermCLM (tailVec v))
  have hsb (i : Fin m) : ⟪scoreBasis M₀ i, w⟫ = ⟪scoreBasis M i, v⟫ := by
    have hg0 := hasGradientAt_ggHazard (x i) θ₀' (by simpa [hθ₀'] using hβ.ne') (hS0' i).ne'
    have hMeq : M.h i = ggHazard (x i) ∘ ggPermCLM :=
      funext fun _ ↦ by rw [ggmZeroFrailtyModel_h, Function.comp_apply, ggPermCLM_apply]
    rw [inner_scoreBasis_eq, inner_scoreBasis_eq, consVec_zero, tailVec_consVec,
      gradH_def (M := M), ggmZeroFrailtyModel_theta0, hMeq, (hg0.hasFDerivAt.comp theta0
        ggPermCLM.hasFDerivAt).hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      gradH_def (M := M₀), show M₀.h i = ggHazard (x i) from
        funext (ggmMakehamModel_h _ _ _ _ _ _ _ i), ggmMakehamModel_theta0, hg0.gradient]
  have hv0 : w = 0 := by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hI₀; by_contra hne
    have hpos := hI₀.2 (x := w.ofLp) fun h0 ↦ hne (WithLp.ofLp_injective _ h0)
    rw [star_trivial, dot_mulVec_inner, fisherInfoMatrix_quadraticForm_sum] at hpos
    have hz : ∑ i : Fin m, (M₀.eBar i / M₀.h i M₀.theta0) *
        (w 0 + ⟪gradH M₀ i, tailVec w⟫) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [← inner_scoreBasis_eq, hsb i, hv i]; simp
    linarith
  have hvt : ggPermCLM (tailVec v) = 0 := by ext j; simpa [w] using congrArg (tailVec · j) hv0
  ext k; fin_cases k <;> [simpa [w] using congrArg (· 0) hv0;
    simpa [ggPermCLM_apply, tailVec_apply] using congrArg (· 2) hvt;
    simpa [ggPermCLM_apply, tailVec_apply] using congrArg (· 0) hvt;
    simpa [ggPermCLM_apply, tailVec_apply] using congrArg (· 1) hvt]

private abbrev proj3 (k : Fin 3) : E 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
private def ggQVal (x β lam : ℝ) : ℝ := (lam / β) * (Real.exp (β * x) - 1)
private def ggSVal (x lam β γ : ℝ) : ℝ := 1 + γ * ggQVal x β lam
private def ggQBetaVal (x β lam : ℝ) : ℝ :=
  (lam / β ^ 2) * (β * x * Real.exp (β * x) - (Real.exp (β * x) - 1))
private def ggHazVal (x : ℝ) (θ : E 3) : ℝ :=
  (Real.exp (θ 0) * Real.exp (θ 1 * x)) / ggSVal x (Real.exp (θ 0)) (θ 1) (θ 2)
private lemma ggSVal_pos {x lam β γ : ℝ} (hx : 0 ≤ x) (hlam : 0 < lam) (hβ : 0 < β)
    (hγ : 0 ≤ γ) : 0 < ggSVal x lam β γ := by
  have := Real.one_le_exp (mul_nonneg hβ.le hx); dsimp only [ggSVal, ggQVal]; positivity
private lemma hasGradientAt_ggHazVal (x : ℝ) (θ : E 3) (hβ : θ 1 ≠ 0)
    (hS : ggSVal x (Real.exp (θ 0)) (θ 1) (θ 2) ≠ 0) :
    HasGradientAt (ggHazVal x) ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![ggHazVal x θ / ggSVal x (Real.exp (θ 0)) (θ 1) (θ 2),
        ggHazVal x θ * (x - θ 2 * ggQBetaVal x (θ 1) (Real.exp (θ 0)) /
          ggSVal x (Real.exp (θ 0)) (θ 1) (θ 2)), -(ggHazVal x θ *
          ggQVal x (θ 1) (Real.exp (θ 0)) / ggSVal x (Real.exp (θ 0)) (θ 1) (θ 2))]) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Q := ggQVal x (θ 1) (Real.exp (θ 0)); let QB := ggQBetaVal x (θ 1) (Real.exp (θ 0))
  have hl := ((proj3 0).hasFDerivAt (x := θ)).exp
  have he := (((proj3 1).hasFDerivAt (x := θ)).mul_const x).exp
  have hq : HasFDerivAt (fun φ : E 3 ↦ ggQVal x (φ 1) (Real.exp (φ 0)))
      (Q • proj3 0 + QB • proj3 1) θ :=
    (((hl.fun_mul ((hasFDerivAt_inv hβ).comp θ ((proj3 1).hasFDerivAt (x := θ)))).fun_mul
      (he.sub_const 1)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
        simp [ggQVal, div_eq_mul_inv])).congr_fderiv (by
      ext v; dsimp only [Q, QB, ggQVal, ggQBetaVal]; simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul]
      field_simp [hβ]; ring)
  refine (((hl.fun_mul he).fun_mul ((hasFDerivAt_inv hS).comp θ
    ((((proj3 2).hasFDerivAt (x := θ)).fun_mul hq).const_add 1))).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by simp [ggHazVal, ggSVal, div_eq_mul_inv])).congr_fderiv ?_
  ext v; symm; simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, WithLp.equiv_symm_apply_ofLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    PiLp.proj_apply, smul_eq_mul]
  dsimp only [ggHazVal, ggSVal, Q, QB] at *; field_simp [hS]; ring
private lemma ggHazVal_contDiffOn {m : ℕ} (x : Fin m → ℝ) (θ₀ : E 3) (hβ : θ₀ 1 ≠ 0)
    (hS : ∀ i : Fin m, 0 < ggSVal (x i) (Real.exp (θ₀ 0)) (θ₀ 1) (θ₀ 2)) :
    ∃ U ∈ 𝓝 θ₀, ∀ i : Fin m, ContDiffOn ℝ 3 (ggHazVal (x i)) U := by
  let U₀ : Set (E 3) := {φ | φ 1 ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage (proj3 1).continuous
  have hden (i : Fin m) : ContDiffOn ℝ 3 (fun φ : E 3 ↦
      ggSVal (x i) (Real.exp (φ 0)) (φ 1) (φ 2)) U₀ :=
    contDiffOn_const.add ((proj3 2).contDiff.contDiffOn.mul (((Real.contDiff_exp.comp
      (proj3 0).contDiff).contDiffOn.div (proj3 1).contDiff.contDiffOn fun _ h ↦ h).mul
      ((Real.contDiff_exp.comp ((proj3 1).contDiff.mul contDiff_const)).sub
        contDiff_const).contDiffOn))
  exact ⟨U₀ ∩ ⋂ i : Fin m, (U₀ ∩ {φ | 0 < ggSVal (x i) (Real.exp (φ 0)) (φ 1) (φ 2)}),
    (hU₀.inter (isOpen_iInter_of_finite fun i ↦ (hden i).continuousOn.isOpen_inter_preimage hU₀
      isOpen_Ioi)).mem_nhds ⟨hβ, mem_iInter.mpr fun i ↦ ⟨hβ, hS i⟩⟩, fun i ↦
    ((Real.contDiff_exp.comp (proj3 0).contDiff).mul (Real.contDiff_exp.comp
      ((proj3 1).contDiff.mul contDiff_const))).contDiffOn.div ((hden i).mono
        Set.inter_subset_left) fun _ hφ ↦ ((Set.mem_iInter.mp hφ.2 i).2).ne'⟩
private def ggCoeff (lam β γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := 1 - γ * lam / β; let B := γ * lam / β
  Matrix.of ![![A ^ 2 / lam, 0, 0, 0], ![2 * A * B / lam, 1, -B / β, lam / β],
    ![0, 0, A, 0], ![B ^ 2 / lam, 0, B / β, -lam / β]]
private lemma ggHazVal_fisherInfoMatrix_posDef (M : MakehamModel 4 3) (x : Fin 4 → ℝ)
    (hh : ∀ i, M.h i = ggHazVal (x i)) (hx_nn : ∀ i, 0 ≤ x i)
    (hx_inj : ∀ i j : Fin 4, i ≠ j → x i ≠ x j) (hβ : 0 < M.theta0 1) (hγ : 0 ≤ M.theta0 2)
    (hno : Real.exp (M.theta0 0) * M.theta0 2 ≠ M.theta0 1) : (fisherInfoMatrix M).PosDef := by
  let lam : ℝ := Real.exp (M.theta0 0); let β : ℝ := M.theta0 1; let γ : ℝ := M.theta0 2
  have hβ_ne : β ≠ 0 := hβ.ne'; have hlam : lam ≠ 0 := (Real.exp_pos _).ne'
  have hS (i : Fin 4) : 0 < ggSVal (x i) lam β γ := ggSVal_pos (hx_nn i) (Real.exp_pos _) hβ hγ
  refine fisherInfoMatrix_posDef_of_injective M (fun i ↦ by
    rw [hh i]; exact div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (hS i)) fun v hv ↦ ?_
  let C := ggCoeff lam β γ; let ρ := C.mulVec v.ofLp
  have hroot (i : Fin 4) :
      ρ 0 * Real.exp (-β * x i) + ρ 1 + ρ 2 * x i + ρ 3 * Real.exp (β * x i) = 0 := by
    have hvi := hv i; rw [inner_scoreBasis_eq, gradH_def, hh i,
      (hasGradientAt_ggHazVal (x i) M.theta0 hβ.ne' (hS i).ne').gradient] at hvi
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      tailVec_apply, show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
      show (2 : Fin 3).succ = 3 from rfl, WithLp.equiv_symm_apply_ofLp, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hvi
    let S := ggSVal (x i) lam β γ; let e := Real.exp (β * x i)
    have hS_ne : S ≠ 0 := (hS i).ne'; have he_ne : e ≠ 0 := Real.exp_ne_zero _
    have hvi' : v 0 + (v 1 * (lam * e / S / S) + v 2 * (lam * e / S * (x i -
        γ * ggQBetaVal (x i) β lam / S)) + v 3 * -(lam * e / S * ggQVal (x i) β lam / S)) = 0 :=
      hvi
    have hMul : lam * e * (ρ 0 * Real.exp (-β * x i) + ρ 1 + ρ 2 * x i + ρ 3 * e) =
        S ^ 2 * (v 0 + (v 1 * (lam * e / S / S) + v 2 * (lam * e / S * (x i -
          γ * ggQBetaVal (x i) β lam / S)) +
          v 3 * -(lam * e / S * ggQVal (x i) β lam / S))) := by
      have hR : S ^ 2 * (v 0 + (v 1 * (lam * e / S / S) + v 2 * (lam * e / S * (x i -
          γ * ggQBetaVal (x i) β lam / S)) + v 3 * -(lam * e / S * ggQVal (x i) β lam / S))) =
          v 0 * S ^ 2 + v 1 * (lam * e) + v 2 * (lam * e * (S * x i -
            γ * ggQBetaVal (x i) β lam)) - v 3 * (lam * e * ggQVal (x i) β lam) := by
        field_simp [hS_ne]; ring
      rw [hR]; simp only [ρ, C, ggCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, S, ggSVal,
        ggQVal, ggQBetaVal]
      rw [neg_mul, Real.exp_neg, show Real.exp (β * x i) = e from rfl]; dsimp only [e]
      field_simp [hlam, hβ_ne, Real.exp_ne_zero]; ring
    exact (mul_eq_zero.mp (hMul.trans (by rw [hvi', mul_zero]))).resolve_left
      (mul_ne_zero hlam he_ne)
  obtain ⟨_, _, _, _⟩ := not_exists_four_roots_exp_neg_add_linear_add_exp hβ.ne'
    (hx_inj 0 1 (by decide)) (hx_inj 0 2 (by decide)) (hx_inj 0 3 (by decide))
    (hx_inj 1 2 (by decide)) (hx_inj 1 3 (by decide)) (hx_inj 2 3 (by decide))
    (hroot 0) (hroot 1) (hroot 2) (hroot 3)
  have hA_ne : 1 - γ * lam / β ≠ 0 := fun h0 ↦ hno <| by
    have h1 := mul_eq_zero_of_left h0 β; rw [sub_mul, one_mul, div_mul_cancel₀ _ hβ.ne'] at h1
    linarith
  have hdet : C.det = -(1 - γ * lam / β) ^ 3 / β := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three]
    simp [C, ggCoeff, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]; field_simp [hlam, hβ.ne']
  ext k; exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det
    C).mpr (isUnit_iff_ne_zero.mpr (hdet ▸ div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hA_ne))
    hβ.ne'))) ((by ext j; fin_cases j <;> assumption : C.mulVec v.ofLp = 0).trans
    (Matrix.mulVec_zero C).symm)) k
private lemma gg_crossRatio_aux (lam r A Delta s1 s2 s3 : ℝ) (h1 : s1 = A + (1 - A) * r)
    (h2 : s2 = A + (1 - A) * r ^ 2) (h3 : s3 = A + (1 - A) * r ^ 3)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hs3 : s3 ≠ 0) :
    (lam * r ^ 2 / s2 - lam * r / s1) ^ 2 * (lam + Delta) * (lam * r ^ 3 / s3 + Delta) -
        (lam * r / s1 - lam) * (lam * r ^ 3 / s3 - lam * r ^ 2 / s2) *
          (lam * r / s1 + Delta) * (lam * r ^ 2 / s2 + Delta) = A ^ 3 * Delta * lam ^ 2 * r ^ 2 *
      (r - 1) ^ 4 * (r + 1) * ((1 - A) * Delta + lam) / (s1 ^ 2 * s2 ^ 2 * s3) := by
  field_simp [hs1, hs2, hs3]; rw [h1, h2, h3]; ring
private lemma gg_pow_form (lam β γ : ℝ) (k : ℕ) :
    (lam * Real.exp (β * (k : ℝ))) / ggSVal (k : ℝ) lam β γ = lam * (Real.exp β) ^ k /
      ((1 - γ * lam / β) + (1 - (1 - γ * lam / β)) * (Real.exp β) ^ k) := by
  rw [ggSVal, ggQVal, ← Real.exp_nat_mul, mul_comm (k : ℝ) β]; ring_nf
private lemma gg_s_pos {lam β γ : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hA : lam * γ < β) (j : ℕ) :
    0 < (1 - γ * lam / β) + (1 - (1 - γ * lam / β)) * (Real.exp β) ^ j := by
  have h1 : 0 < 1 - γ * lam / β := sub_pos.mpr ((div_lt_one hβ).mpr (by linarith))
  rw [show 1 - (1 - γ * lam / β) = γ * lam / β by ring]; positivity
private lemma gg_ident_kappa_le {κ₁ lam₁ β₁ γ₁ κ₂ lam₂ β₂ γ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hβ₁ : 0 < β₁) (hγ₁ : 0 ≤ γ₁) (hA₁ : lam₁ * γ₁ < β₁)
    (hlam₂ : 0 < lam₂) (hβ₂ : 0 < β₂) (hγ₂ : 0 ≤ γ₂) (hA₂ : lam₂ * γ₂ < β₂) (hκ : κ₂ ≤ κ₁)
    (heq : ∀ k : Fin 4, κ₁ + (lam₁ * Real.exp (β₁ * (k : ℝ))) / ggSVal (k : ℝ) lam₁ β₁ γ₁ =
      κ₂ + (lam₂ * Real.exp (β₂ * (k : ℝ))) / ggSVal (k : ℝ) lam₂ β₂ γ₂) : κ₁ = κ₂ := by
  let Δ := κ₁ - κ₂; have hΔ : 0 ≤ Δ := sub_nonneg.mpr hκ
  let r₁ := Real.exp β₁; let r₂ := Real.exp β₂
  let A₁ := 1 - γ₁ * lam₁ / β₁; let A₂ := 1 - γ₂ * lam₂ / β₂
  have hs₁ := gg_s_pos hlam₁ hβ₁ hγ₁ hA₁; have hs₂ := gg_s_pos hlam₂ hβ₂ hγ₂ hA₂
  let g₁ (j : ℕ) := lam₁ * r₁ ^ j / (A₁ + (1 - A₁) * r₁ ^ j)
  let g₂ (j : ℕ) := lam₂ * r₂ ^ j / (A₂ + (1 - A₂) * r₂ ^ j)
  have hrel (j : ℕ) (hj : j < 4) : g₂ j = g₁ j + Δ := by
    have := heq ⟨j, hj⟩; rw [gg_pow_form, gg_pow_form] at this
    dsimp only [g₁, g₂, Δ, r₁, r₂, A₁, A₂]; linarith
  have hid2 : (g₂ 2 - g₂ 1) ^ 2 * g₂ 0 * g₂ 3 -
      (g₂ 1 - g₂ 0) * (g₂ 3 - g₂ 2) * g₂ 1 * g₂ 2 = 0 := by
    have h := gg_crossRatio_aux lam₂ r₂ A₂ 0 _ _ _ rfl rfl rfl
      (by simpa only [pow_one] using (hs₂ 1).ne') (hs₂ 2).ne' (hs₂ 3).ne'
    simpa only [g₂, pow_zero, mul_one, pow_one, add_zero, add_sub_cancel, div_one, mul_zero,
      zero_mul, zero_div] using h
  rw [hrel 0 (by decide), hrel 1 (by decide), hrel 2 (by decide), hrel 3 (by decide)] at hid2
  have hLHS : (g₁ 2 - g₁ 1) ^ 2 * (g₁ 0 + Δ) * (g₁ 3 + Δ) -
      (g₁ 1 - g₁ 0) * (g₁ 3 - g₁ 2) * (g₁ 1 + Δ) * (g₁ 2 + Δ) = 0 := by linear_combination hid2
  have hid1 := gg_crossRatio_aux lam₁ r₁ A₁ Δ _ _ _ rfl rfl rfl
    (by simpa only [pow_one] using (hs₁ 1).ne') (hs₁ 2).ne' (hs₁ 3).ne'
  dsimp only [g₁] at hLHS; simp only [pow_zero, mul_one, pow_one, add_sub_cancel, div_one] at hLHS
  let D := A₁ ^ 3 * lam₁ ^ 2 * r₁ ^ 2 * (r₁ - 1) ^ 4 * (r₁ + 1) * ((1 - A₁) * Δ + lam₁) /
    ((A₁ + (1 - A₁) * r₁) ^ 2 * (A₁ + (1 - A₁) * r₁ ^ 2) ^ 2 * (A₁ + (1 - A₁) * r₁ ^ 3))
  have hpos : 0 < D := by
    have := sub_pos.mpr (Real.one_lt_exp_iff.mpr hβ₁)
    have : 0 < A₁ := sub_pos.mpr ((div_lt_one hβ₁).mpr (by linarith))
    dsimp only [D]; rw [show 1 - A₁ = γ₁ * lam₁ / β₁ by dsimp only [A₁]; ring]; positivity
  linarith [(mul_eq_zero.mp (show Δ * D = 0 by
    linear_combination hid1.symm.trans hLHS)).resolve_right hpos.ne']
private lemma gg_ident_four_ages {κ₁ lam₁ β₁ γ₁ κ₂ lam₂ β₂ γ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hβ₁ : 0 < β₁) (hγ₁ : 0 ≤ γ₁) (hA₁ : lam₁ * γ₁ < β₁)
    (hlam₂ : 0 < lam₂) (hβ₂ : 0 < β₂) (hγ₂ : 0 ≤ γ₂) (hA₂ : lam₂ * γ₂ < β₂)
    (heq : ∀ k : Fin 4, κ₁ + (lam₁ * Real.exp (β₁ * (k : ℝ))) / ggSVal (k : ℝ) lam₁ β₁ γ₁ =
      κ₂ + (lam₂ * Real.exp (β₂ * (k : ℝ))) / ggSVal (k : ℝ) lam₂ β₂ γ₂) :
    κ₁ = κ₂ ∧ lam₁ = lam₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
  have hκ_eq : κ₁ = κ₂ := (le_total κ₂ κ₁).elim
    (fun h ↦ gg_ident_kappa_le hlam₁ hβ₁ hγ₁ hA₁ hlam₂ hβ₂ hγ₂ hA₂ h heq)
    (fun h ↦ (gg_ident_kappa_le hlam₂ hβ₂ hγ₂ hA₂ hlam₁ hβ₁ hγ₁ hA₁ h fun k ↦ (heq k).symm).symm)
  subst hκ_eq; have heq0 := heq 0
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
    ggSVal, ggQVal, sub_self, add_zero, div_one] at heq0
  have hlam : lam₁ = lam₂ := by linarith
  subst hlam; let r₁ := Real.exp β₁; let r₂ := Real.exp β₂
  have hr₁ : 1 < r₁ := Real.one_lt_exp_iff.mpr hβ₁
  have hr₂ : 1 < r₂ := Real.one_lt_exp_iff.mpr hβ₂
  let A₁ := 1 - γ₁ * lam₁ / β₁; let A₂ := 1 - γ₂ * lam₁ / β₂
  have hA₁p : 0 < A₁ := sub_pos.mpr ((div_lt_one hβ₁).mpr (by linarith))
  have hg_eq (k : Fin 4) : lam₁ * r₁ ^ (k : ℕ) / (A₁ + (1 - A₁) * r₁ ^ (k : ℕ)) =
      lam₁ * r₂ ^ (k : ℕ) / (A₂ + (1 - A₂) * r₂ ^ (k : ℕ)) := by
    have hk := heq k; rw [gg_pow_form, gg_pow_form] at hk; exact add_left_cancel hk
  have hg1 : lam₁ * r₁ / (A₁ + (1 - A₁) * r₁) = lam₁ * r₂ / (A₂ + (1 - A₂) * r₂) := by
    simpa using hg_eq 1
  have hg2 : lam₁ * r₁ ^ 2 / (A₁ + (1 - A₁) * r₁ ^ 2) =
      lam₁ * r₂ ^ 2 / (A₂ + (1 - A₂) * r₂ ^ 2) := by simpa using hg_eq 2
  have hinv (β γ : ℝ) (hβ : 0 < β) (hγ : 0 ≤ γ) (hA : lam₁ * γ < β) :
      let r := Real.exp β; let A := 1 - γ * lam₁ / β
      (lam₁ * r / (A + (1 - A) * r))⁻¹ - lam₁⁻¹ = -A * (r - 1) / (lam₁ * r) ∧
      (lam₁ * r ^ 2 / (A + (1 - A) * r ^ 2))⁻¹ - (lam₁ * r / (A + (1 - A) * r))⁻¹ =
        -A * (r - 1) / (lam₁ * r ^ 2) := by
    dsimp only; have hs := gg_s_pos hlam₁ hβ hγ hA
    have hs1 := (hs 1).ne'; rw [pow_one] at hs1; have hs2 := (hs 2).ne'
    exact ⟨by field_simp [hlam₁.ne', Real.exp_ne_zero]; ring,
      by field_simp [hlam₁.ne', Real.exp_ne_zero]; ring⟩
  have hd1 : -A₁ * (r₁ - 1) / (lam₁ * r₁) = -A₂ * (r₂ - 1) / (lam₁ * r₂) := by
    rw [← (hinv β₁ γ₁ hβ₁ hγ₁ hA₁).1, ← (hinv β₂ γ₂ hβ₂ hγ₂ hA₂).1, hg1]
  have hd2 : -A₁ * (r₁ - 1) / (lam₁ * r₁ ^ 2) = -A₂ * (r₂ - 1) / (lam₁ * r₂ ^ 2) := by
    rw [← (hinv β₁ γ₁ hβ₁ hγ₁ hA₁).2, ← (hinv β₂ γ₂ hβ₂ hγ₂ hA₂).2, hg1, hg2]
  have hr_eq : r₁ = r₂ := by
    have hdiv (A r : ℝ) (hA : A ≠ 0) (hr : r ≠ 0) (hr1 : r - 1 ≠ 0) :
        (-A * (r - 1) / (lam₁ * r)) / (-A * (r - 1) / (lam₁ * r ^ 2)) = r := by
      field_simp [hlam₁.ne']
    have hA₂p : 0 < A₂ := sub_pos.mpr ((div_lt_one hβ₂).mpr (by linarith))
    rw [← hdiv A₁ r₁ hA₁p.ne' (Real.exp_ne_zero _) (by linarith), hd1, hd2,
      hdiv A₂ r₂ hA₂p.ne' (Real.exp_ne_zero _) (by linarith)]
  have hβ_eq : β₁ = β₂ := Real.exp_injective hr_eq; subst hβ_eq
  have hA_eq : A₁ = A₂ := sub_eq_zero.mp ((mul_eq_zero.mp (show (A₁ - A₂) * ((r₁ - 1) /
      (lam₁ * r₁)) = 0 by rw [← hr_eq] at hd1; linear_combination -hd1)).resolve_right
    (div_ne_zero (by linarith) (by positivity)))
  exact ⟨rfl, rfl, rfl, sub_eq_zero.mp ((mul_eq_zero.mp (show (γ₁ - γ₂) * (lam₁ / β₁) = 0 by
    dsimp only [A₁, A₂] at hA_eq; linear_combination -hA_eq)).resolve_right
    (div_ne_zero hlam₁.ne' hβ₁.ne'))⟩
private lemma exp_lt_inv_one_sub {x : ℝ} (hx0 : x ≠ 0) (hx1 : x < 1) :
    Real.exp x < (1 - x)⁻¹ := by
  have h : 1 - x < (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx0)]
  have h2 := mul_lt_mul_of_pos_left h (Real.exp_pos x)
  rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at h2
  rw [← one_div, lt_div_iff₀ (sub_pos.mpr hx1)]; linarith
private lemma one_half_lt_log_two : 1 / 2 < Real.log 2 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr <|
    (exp_lt_inv_one_sub (by norm_num) (by norm_num)).trans_eq (by norm_num)
private lemma log_two_lt_two : Real.log 2 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
private def ggBox3 : Set (E 3) :=
  {θ | θ 0 ∈ Icc (-1 / 8 : ℝ) (1 / 8) ∧ θ 1 ∈ Icc (1 / 2 : ℝ) 2 ∧ θ 2 ∈ Icc (0 : ℝ) (1 / 5)}
private lemma ggBox3_props {θ : E 3} (hθ : θ ∈ ggBox3) :
    0 < θ 1 ∧ 0 ≤ θ 2 ∧ Real.exp (θ 0) * θ 2 < θ 1 ∧
      7 / 8 ≤ Real.exp (θ 0) ∧ Real.exp (θ 0) ≤ 8 / 7 := by
  have hhi : Real.exp (θ 0) ≤ 8 / 7 := (Real.exp_le_exp.mpr hθ.1.2).trans
    ((exp_lt_inv_one_sub (by norm_num) (by norm_num)).le.trans_eq (by norm_num))
  exact ⟨by linarith [hθ.2.1.1], hθ.2.2.1,
    by linarith [mul_le_mul hhi hθ.2.2.2 hθ.2.2.1 (by positivity), hθ.2.1.1],
    (by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))] : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8))).trans
      (Real.exp_le_exp.mpr (by linarith [hθ.1.1])), hhi⟩
private lemma ggHazVal_continuousOn_box3 {S : Set (E 3)} (hS : S ⊆ ggBox3) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (ggHazVal x) S := (((Real.continuous_exp.comp (proj3 0).continuous).mul
  (Real.continuous_exp.comp ((proj3 1).continuous.mul continuous_const))).continuousOn).div
  (continuousOn_const.add ((proj3 2).continuous.continuousOn.mul
    ((((Real.continuous_exp.comp (proj3 0).continuous).continuousOn.div
      (proj3 1).continuous.continuousOn fun _ hθ ↦ (ggBox3_props (hS hθ)).1.ne')).mul
      ((Real.continuous_exp.comp ((proj3 1).continuous.mul continuous_const)).sub
        continuous_const).continuousOn))) fun _ hθ ↦
  (ggSVal_pos hx (Real.exp_pos _) (ggBox3_props (hS hθ)).1 (ggBox3_props (hS hθ)).2.1).ne'
private lemma ggHazVal_low_bound {k : Fin 4} {κ : ℝ} (hκ : 0 ≤ κ) {θ : E 3} (hθ : θ ∈ ggBox3) :
    (7 / 8 : ℝ) / (1 + Real.exp 6) ≤ κ + ggHazVal (k : ℝ) θ := by
  obtain ⟨hβ, hγ, _, hexp_lo, hexp_hi⟩ := ggBox3_props hθ
  have hk3 : (k : ℝ) ≤ 3 := by fin_cases k <;> norm_num
  have hq : ggQVal (k : ℝ) (θ 1) (Real.exp (θ 0)) ≤ (8 / 7) / (1 / 2) * (Real.exp 6 - 1) :=
    mul_le_mul (div_le_div₀ (by positivity) hexp_hi (by positivity) hθ.2.1.1)
      (by linarith [Real.exp_le_exp.mpr (by nlinarith [hθ.2.1.2] : θ 1 * (k : ℝ) ≤ 6)])
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ.le (Nat.cast_nonneg k)))) (by positivity)
  have hS_le : ggSVal (k : ℝ) (Real.exp (θ 0)) (θ 1) (θ 2) ≤ 1 + Real.exp 6 := by
    have hθ2 : θ 2 * ((8 / 7) / (1 / 2)) ≤ 1 := by nlinarith [hθ.2.2.2]
    dsimp only [ggSVal]
    nlinarith [Real.exp_pos 6, hγ, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)]
  have hnum : (7 / 8 : ℝ) ≤ Real.exp (θ 0) * Real.exp (θ 1 * (k : ℝ)) := by
    nlinarith [Real.one_le_exp (mul_nonneg hβ.le (Nat.cast_nonneg k)), hexp_lo]
  exact le_add_of_nonneg_of_le hκ (div_le_div₀ (by positivity) hnum
    (ggSVal_pos (Nat.cast_nonneg k) (Real.exp_pos _) hβ hγ) hS_le)
private lemma isCompact_box3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact {θ : E 3 | θ 0 ∈ Icc a₀ b₀ ∧ θ 1 ∈ Icc a₁ b₁ ∧ θ 2 ∈ Icc a₂ b₂} := by
  rw [show {θ : E 3 | θ 0 ∈ Icc a₀ b₀ ∧ θ 1 ∈ Icc a₁ b₁ ∧ θ 2 ∈ Icc a₂ b₂} =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' (Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]) from
    Set.ext fun θ ↦ ⟨fun h ↦ ⟨θ.ofLp, fun i _ ↦ by fin_cases i <;> [exact h.1; exact h.2.1;
      exact h.2.2], rfl⟩, fun ⟨_, hp, h⟩ ↦ h ▸ ⟨hp 0 trivial, hp 1 trivial, hp 2 trivial⟩⟩]
  exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).image
    (PiLp.continuous_toLp 2 _)
private lemma mem_interior_box3 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {θ : E 3}
    (h0 : θ 0 ∈ Ioo a₀ b₀) (h1 : θ 1 ∈ Ioo a₁ b₁) (h2 : θ 2 ∈ Ioo a₂ b₂) :
    θ ∈ interior {φ : E 3 | φ 0 ∈ Icc a₀ b₀ ∧ φ 1 ∈ Icc a₁ b₁ ∧ φ 2 ∈ Icc a₂ b₂} :=
  mem_interior.mpr ⟨(proj3 0) ⁻¹' Ioo a₀ b₀ ∩ (proj3 1) ⁻¹' Ioo a₁ b₁ ∩ (proj3 2) ⁻¹' Ioo a₂ b₂,
    fun _ h ↦ ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2, Ioo_subset_Icc_self h.2⟩,
    ((isOpen_Ioo.preimage (proj3 0).continuous).inter (isOpen_Ioo.preimage
      (proj3 1).continuous)).inter (isOpen_Ioo.preimage (proj3 2).continuous), ⟨⟨h0, h1⟩, h2⟩⟩

private def ggmWitX : Fin 4 → ℝ := ![0, 1, 2, 3]
private def ggmWitEBar : Fin 4 → ℝ := ![1, 2, 4, 8]
private lemma ggmWitX_eq (k : Fin 4) : ggmWitX k = (k : ℝ) := by
  fin_cases k <;> norm_num [ggmWitX]
private lemma ggmWitX_inj (i j : Fin 4) (hij : i ≠ j) : ggmWitX i ≠ ggmWitX j := by
  fin_cases i <;> fin_cases j <;> simp_all [ggmWitX]
private lemma ggmWit_setup {d : ℕ} (M : MakehamModel 4 d) (f : E d → E 3)
    (hf : Function.Injective f) (hfc : Continuous f) (hcomp : IsCompact M.paramSet)
    (hθ0 : M.theta0 ∈ M.paramSet) (hsub : f '' M.paramSet ⊆ ggBox3)
    (hh : ∀ i θ, M.h i θ = ggHazVal (ggmWitX i) (f θ)) :
    (∀ i, ContinuousOn (M.h i) M.paramSet) ∧
    (∃ ε > 0, ∀ i κ, κ ∈ Icc 0 M.kappaBar → ∀ θ ∈ M.paramSet, ε ≤ totalHazard M κ θ i) ∧
    (∀ κ₁ ∈ Icc 0 M.kappaBar, ∀ θ₁ ∈ M.paramSet, ∀ κ₂ ∈ Icc 0 M.kappaBar, ∀ θ₂ ∈ M.paramSet,
      (∀ i : Fin 4, totalHazard M κ₁ θ₁ i = totalHazard M κ₂ θ₂ i) → κ₁ = κ₂ ∧ θ₁ = θ₂) ∧
    ∃ (kappa_hat : ℕ → (Fin 4 → ℕ) → ℝ) (theta_hat θ0_hat : ℕ → (Fin 4 → ℕ) → E d),
      (∀ n, Measurable (θ0_hat n)) ∧ (∀ n x, θ0_hat n x ∈ M.paramSet) ∧
      (∀ ε > 0, Tendsto (fun n ↦ (P0 M n).real {x | ∃ θ ∈ M.paramSet,
        logLik M n 0 (θ0_hat n x) x + ε ≤ logLik M n 0 θ x}) atTop (𝓝 0)) ∧
      (∀ n, Measurable (kappa_hat n)) ∧ (∀ n, Measurable (theta_hat n)) ∧
      (∀ n x, kappa_hat n x ∈ Icc 0 M.kappaBar) ∧ (∀ n x, theta_hat n x ∈ M.paramSet) ∧
      (∀ ε > 0, Tendsto (fun n ↦ (P0 M n).real {x | ∃ κ ∈ Icc 0 M.kappaBar, ∃ θ ∈ M.paramSet,
        logLik M n (kappa_hat n x) (theta_hat n x) x + ε ≤ logLik M n κ θ x}) atTop (𝓝 0)) := by
  have hh_cont : ∀ i, ContinuousOn (M.h i) M.paramSet := fun i ↦
    ((ggHazVal_continuousOn_box3 hsub (by fin_cases i <;> norm_num [ggmWitX])).comp
      hfc.continuousOn (Set.mapsTo_image _ _)).congr fun _ _ ↦ hh i _
  let ε₀ : ℝ := (7 / 8) / (1 + Real.exp 6)
  have hlow : ∀ (i : Fin 4) (κ : ℝ), κ ∈ Icc 0 M.kappaBar → ∀ θ ∈ M.paramSet,
      ε₀ ≤ totalHazard M κ θ i := by
    intro i κ hκ θ hθ
    simpa only [totalHazard_def, hh, ggmWitX_eq i] using
      ggHazVal_low_bound hκ.1 (hsub ⟨θ, hθ, rfl⟩)
  have hident : ∀ κ₁ ∈ Icc 0 M.kappaBar, ∀ θ₁ ∈ M.paramSet, ∀ κ₂ ∈ Icc 0 M.kappaBar,
      ∀ θ₂ ∈ M.paramSet, (∀ i : Fin 4, totalHazard M κ₁ θ₁ i = totalHazard M κ₂ θ₂ i) →
        κ₁ = κ₂ ∧ θ₁ = θ₂ := fun κ₁ _ θ₁ hθ₁ κ₂ _ θ₂ hθ₂ heq ↦ by
    obtain ⟨hβ₁, hγ₁, hA₁, _, _⟩ := ggBox3_props (hsub ⟨θ₁, hθ₁, rfl⟩)
    obtain ⟨hβ₂, hγ₂, hA₂, _, _⟩ := ggBox3_props (hsub ⟨θ₂, hθ₂, rfl⟩)
    obtain ⟨hκ, hl, hβ, hγ⟩ := gg_ident_four_ages (Real.exp_pos _) hβ₁ hγ₁ hA₁ (Real.exp_pos _)
      hβ₂ hγ₂ hA₂ fun k ↦ by simpa only [totalHazard_def, hh, ggmWitX_eq k, ggHazVal] using heq k
    exact ⟨hκ, hf (by ext k; fin_cases k <;> [exact Real.exp_injective hl; exact hβ; exact hγ])⟩
  have hlog (n : ℕ) (x : Fin 4 → ℕ) : ContinuousOn (fun q : ℝ × E d ↦ logLik M n q.1 q.2 x)
      (Icc 0 M.kappaBar ×ˢ M.paramSet) := by
    simp only [logLik_def]; refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hμ : ContinuousOn (fun q : ℝ × E d ↦ totalHazard M q.1 q.2 i)
        (Icc 0 M.kappaBar ×ˢ M.paramSet) := by
      simp only [totalHazard_def]
      exact continuous_fst.continuousOn.add ((hh_cont i).comp continuousOn_snd fun _ h ↦ h.2)
    exact (continuousOn_const.mul (Real.continuousOn_log.comp hμ fun q hq ↦
      ((by positivity : 0 < ε₀).trans_le (hlow i q.1 hq.1 q.2 hq.2)).ne')).sub
      (continuousOn_const.mul hμ)
  have hex0 (n x) := hcomp.exists_isMaxOn ⟨M.theta0, hθ0⟩ ((hlog n x).comp
    (continuous_const.prodMk continuous_id).continuousOn
    fun _ hθ ↦ ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hθ⟩)
  have hex (n x) := ((isCompact_Icc (a := (0 : ℝ)) (b := M.kappaBar)).prod hcomp).exists_isMaxOn
    ⟨((0 : ℝ), M.theta0), ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hθ0⟩⟩ (hlog n x)
  have hzero {S : ℕ → Set (Fin 4 → ℕ)} (hS : ∀ n x, x ∉ S n) :
      Tendsto (fun n ↦ (P0 M n).real (S n)) atTop (𝓝 0) := tendsto_const_nhds.congr fun n ↦ by
    rw [eq_empty_iff_forall_notMem.mpr (hS n), measureReal_empty]
  exact ⟨hh_cont, ⟨ε₀, by positivity, hlow⟩, hident, fun n x ↦ (hex n x).choose.1,
    fun n x ↦ (hex n x).choose.2, fun n x ↦ (hex0 n x).choose, fun _ ↦ .of_discrete,
    fun n x ↦ (hex0 n x).choose_spec.1, fun _ hε ↦ hzero fun n x ⟨_, hθ, h⟩ ↦ not_le.mpr
      (lt_add_of_le_of_pos ((hex0 n x).choose_spec.2 hθ) hε) h, fun _ ↦ .of_discrete,
    fun _ ↦ .of_discrete, fun n x ↦ (hex n x).choose_spec.1.1,
    fun n x ↦ (hex n x).choose_spec.1.2, fun _ hε ↦ hzero fun n x ⟨_, hκ, _, hθ, h⟩ ↦
      not_le.mpr (lt_add_of_le_of_pos ((hex n x).choose_spec.2 (mk_mem_prod hκ hθ)) hε) h⟩

private def ggmWit3Param : Set (E 3) :=
  {θ | θ 0 ∈ Icc (-1 / 8 : ℝ) (1 / 8) ∧ θ 1 ∈ Icc (1 / 2 : ℝ) 2 ∧ θ 2 ∈ Icc (1 / 20 : ℝ) (1 / 5)}
private def ggmWit3Theta0 : E 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, Real.log 2, 1 / 10]
private def ggmWit3 : MakehamModel 4 3 :=
  ⟨fun i θ ↦ ggHazVal (ggmWitX i) θ, ggmWitEBar,
    fun i ↦ by fin_cases i <;> norm_num [ggmWitEBar], 1, zero_lt_one, ggmWit3Param, ggmWit3Theta0⟩

/-- **Concrete Proposition 2.3 non-vacuity witness**: gamma-Gompertz--Makeham
model on `m = 4` ages `{0, 1, 2, 3}` with `γ_0 = 1/10 > 0`, satisfying `AssumptionsA1toA4`,
`0 < efficientInfo M`, and `T →_d (1/2) δ_0 + (1/2) χ²_1`. -/
theorem exists_ggmMakehamModel_assumptionsA1toA4_witness :
    Nontrivial (Fin 4 → ℝ) ∧
      ∃ (M : MakehamModel 4 3) (kappa_hat : ℕ → (Fin 4 → ℕ) → ℝ)
        (theta_hat θ0_hat : ℕ → (Fin 4 → ℕ) → EuclideanSpace ℝ (Fin 3)),
        0 < M.theta0 2 ∧ AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat ∧
        0 < efficientInfo M ∧
        TendstoInDistribution
          (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
          atTop (id : ℝ → ℝ) (fun n ↦ poissonExperiment M n 0 M.theta0) halfChiSqOneMeasure := by
  have hcomp : IsCompact ggmWit3Param := isCompact_box3 (-1/8) (1/8) (1/2) 2 (1/20) (1/5)
  have hint : ggmWit3Theta0 ∈ interior ggmWit3Param := mem_interior_box3
    (by norm_num [ggmWit3Theta0]) ⟨one_half_lt_log_two, log_two_lt_two⟩
    (by norm_num [ggmWit3Theta0])
  obtain ⟨hh_cont, hlow, hident, kappa_hat, theta_hat, θ0_hat,
      hm0, hmem0, hap0, hmk, hmt, hmkp, hmtp, hap⟩ :=
    ggmWit_setup ggmWit3 id Function.injective_id continuous_id hcomp (interior_subset hint)
      (fun _ ⟨_, hθ, rfl⟩ ↦ ⟨hθ.1, hθ.2.1, ⟨by linarith [hθ.2.2.1], hθ.2.2.2⟩⟩) fun _ _ ↦ rfl
  have ht0 : ggmWit3Theta0 0 = 0 ∧ ggmWit3Theta0 1 = Real.log 2 ∧ ggmWit3Theta0 2 = 1 / 10 := by
    norm_num [ggmWit3Theta0]
  have hβ0 : 0 < ggmWit3Theta0 1 := ht0.2.1 ▸ one_half_lt_log_two.trans' (by norm_num)
  have hI := ggHazVal_fisherInfoMatrix_posDef ggmWit3 ggmWitX (fun _ ↦ rfl)
    (fun i ↦ by fin_cases i <;> norm_num [ggmWitX]) ggmWitX_inj hβ0
    (by change 0 ≤ ggmWit3Theta0 2; rw [ht0.2.2]; norm_num) (by
      change Real.exp (ggmWit3Theta0 0) * ggmWit3Theta0 2 ≠ ggmWit3Theta0 1
      rw [ht0.1, ht0.2.1, ht0.2.2, Real.exp_zero]; linarith [one_half_lt_log_two])
  have hA : AssumptionsA1toA4 ggmWit3 kappa_hat theta_hat θ0_hat :=
    { paramSet_compact := hcomp, theta0_mem_interior := hint, identifiable := hident
      h_continuousOn := hh_cont, hazard_pos_lower := hlow, fisherInfo_posDef := hI
      h_contDiff := ggHazVal_contDiffOn ggmWitX ggmWit3Theta0 hβ0.ne'
        fun i ↦ ggSVal_pos (by fin_cases i <;> norm_num [ggmWitX]) (Real.exp_pos _) hβ0
          (ht0.2.2 ▸ by norm_num)
      θ0_hat_measurable := hm0, kappa_hat_measurable := hmk, theta_hat_measurable := hmt
      θ0_hat_mem := hmem0, kappa_hat_mem := hmkp, theta_hat_mem := hmtp
      θ0_hat_approxMax := hap0, full_hat_approxMax := hap }
  exact ⟨inferInstance, ggmWit3, kappa_hat, theta_hat, θ0_hat,
    by norm_num [ggmWit3, ggmWit3Theta0], hA, efficientInfo_pos ggmWit3 hI,
    lrtStat_tendstoInDistribution ggmWit3 hA⟩

private def ggmWitJEtaSet : Set E2 :=
  {η | η 0 ∈ Icc (-1 / 8 : ℝ) (1 / 8) ∧ η 1 ∈ Icc (1 / 2 : ℝ) 2}
private def ggmWitJParam : Set (E (1 + 2)) :=
  {φ | φ 0 ∈ Icc 0 (1 / 5 : ℝ) ∧ etaVec φ ∈ ggmWitJEtaSet}
private def ggmWitJTheta0 : E (1 + 2) :=
  (WithLp.equiv 2 (Fin (1 + 2) → ℝ)).symm ![0, 0, Real.log 2]
private def ggmWitJ : MakehamModel 4 (1 + 2) := ⟨fun i φ ↦ ggHazVal (ggmWitX i) (ggPermCLM φ),
  ggmWitEBar, fun i ↦ by fin_cases i <;> norm_num [ggmWitEBar], 1, zero_lt_one, ggmWitJParam,
  ggmWitJTheta0⟩

/-- **Concrete joint zero-frailty witness with negative covariance `k_{12} < 0`**:
gamma-Gompertz--Makeham model on `m = 4` ages `{0, 1, 2, 3}` with `γ_0 = 0`, `λ_0 = 1`,
`β_0 = log 2`, `eBar = ![1, 2, 4, 8]`, yielding `k_{12} = -(20/13) / log 2 < 0` and asymptotic
Type I error inflation `> α` under the half-chi-squared critical value. -/
theorem exists_ggm_jointBoundary_negCov_witness :
    Nontrivial (Fin 4 → ℝ) ∧
      ∃ (M : MakehamModel 4 (1 + 2)) (gammaBar : ℝ)
        (etaSet : Set (EuclideanSpace ℝ (Fin 2))) (kappa_hat : ℕ → (Fin 4 → ℕ) → ℝ)
        (theta_hat θ0_hat : ℕ → (Fin 4 → ℕ) → EuclideanSpace ℝ (Fin (1 + 2))),
        JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat ∧
        (jointInfoK M).PosDef ∧ jointInfoK M 0 1 < 0 ∧
        TendstoInDistribution
          (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
          atTop (zeroFrailtyLimitStat (jointInfoK M))
          (fun n ↦ poissonExperiment M n 0 M.theta0) (multivariateGaussian 0 (jointInfoK M)) ∧
        (∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ p_lim : ℝ, α < p_lim ∧
          Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
            {d : Fin 4 → ℕ | stdNormalUpperQuantile α ^ 2 <
              lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d})
            atTop (𝓝 p_lim)) := by
  let q (k : Fin 2) : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k
  have hP_comp : IsCompact ggmWitJParam := by
    simpa [ggmWitJParam, ggmWitJEtaSet, etaVec_apply] using
      isCompact_box3 0 (1 / 5) (-1 / 8) (1 / 8) (1 / 2) 2
  have heta_cont : Continuous (etaVec (q := 2)) := by
    rw [show (etaVec (q := 2)) = _ from funext (etaVec_def (q := 2))]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j : Fin 2 ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨1 + j.1, by omega⟩ : Fin (1 + 2))).continuous)
  have heta_comp : IsCompact ggmWitJEtaSet :=
    (show ggmWitJEtaSet = etaVec '' ggmWitJParam from Set.ext fun η ↦
      ⟨fun h ↦ ⟨consGammaEta 0 η, (by simp [ggmWitJParam, h] : consGammaEta 0 η ∈ ggmWitJParam),
        etaVec_consGammaEta 0 η⟩, fun ⟨_, h, he⟩ ↦ he ▸ h.2⟩) ▸ hP_comp.image heta_cont
  have heta_int : etaVec ggmWitJ.theta0 ∈ interior ggmWitJEtaSet := mem_interior.mpr
    ⟨q 0 ⁻¹' Ioo (-1 / 8) (1 / 8) ∩ q 1 ⁻¹' Ioo (1 / 2) 2,
      fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩,
      (isOpen_Ioo.preimage (q 0).continuous).inter (isOpen_Ioo.preimage (q 1).continuous),
      ⟨by norm_num [q, ggmWitJ, ggmWitJTheta0, etaVec_apply],
        by simpa [q, ggmWitJ, ggmWitJTheta0, etaVec_apply] using
          And.intro one_half_lt_log_two log_two_lt_two⟩⟩
  have hperm_inj : Function.Injective ggPermCLM := fun a b h ↦ by
    ext k; fin_cases k <;> [have := congrArg (· 2) h; have := congrArg (· 0) h;
      have := congrArg (· 1) h] <;> simpa [ggPermCLM_apply] using this
  obtain ⟨hh_cont, hlow, hident, kappa_hat, theta_hat, θ0_hat,
      hm0, hmem0, hap0, hmk, hmt, hmkp, hmtp, hap⟩ :=
    ggmWit_setup ggmWitJ ggPermCLM hperm_inj ggPermCLM.continuous hP_comp
      ⟨by norm_num [ggmWitJ, ggmWitJTheta0], interior_subset heta_int⟩
      (by rintro _ ⟨φ, hφ, rfl⟩; rw [ggPermCLM_apply]
          exact ⟨by simpa [etaVec_apply] using hφ.2.1,
            by simpa [etaVec_apply] using hφ.2.2, hφ.1⟩)
      fun _ _ ↦ rfl
  let θ₀' := ggPermCLM ggmWitJTheta0
  have hθ₀' : θ₀' = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, Real.log 2, 0] := by
    dsimp only [θ₀']; rw [ggPermCLM_apply]; ext i; fin_cases i <;> simp [ggmWitJTheta0]
  have hβ0' : 0 < θ₀' 1 := by rw [hθ₀']; exact one_half_lt_log_two.trans' (by norm_num)
  have hS0' (i : Fin 4) : 0 < ggSVal (ggmWitX i) (Real.exp (θ₀' 0)) (θ₀' 1) (θ₀' 2) :=
    ggSVal_pos (by fin_cases i <;> norm_num [ggmWitX]) (Real.exp_pos _) hβ0'
      (by rw [hθ₀']; norm_num)
  obtain ⟨U₀, hU₀, hcd₀⟩ := ggHazVal_contDiffOn ggmWitX θ₀' hβ0'.ne' hS0'
  let L2 := Real.log 2; have hL2 : 0 < L2 := one_half_lt_log_two.trans' (by norm_num)
  have hexpi (i : Fin 4) : Real.exp (Real.log 2 * (i : ℝ)) = (2 : ℝ) ^ i.1 := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hhi (i : Fin 4) : ggmWitJ.h i ggmWitJ.theta0 = (2 : ℝ) ^ i.1 := by
    change ggHazVal (ggmWitX i) θ₀' = _; simp [ggHazVal, ggSVal, hθ₀', ggmWitX_eq i, hexpi]
  have hgradM (i : Fin 4) : gradH ggmWitJ i = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![-((2 : ℝ) ^ i.1 * ((2 : ℝ) ^ i.1 - 1) / L2), (2 : ℝ) ^ i.1, (i : ℝ) * (2 : ℝ) ^ i.1] := by
    have hfd := (hasGradientAt_ggHazVal (ggmWitX i) θ₀' hβ0'.ne' (hS0' i).ne').hasFDerivAt.comp
      ggmWitJTheta0 ggPermCLM.hasFDerivAt
    rw [gradH_def]; change gradient (ggHazVal (ggmWitX i) ∘ ggPermCLM) ggmWitJTheta0 = _
    rw [hfd.hasGradientAt.gradient]
    have hSi : ggSVal (ggmWitX i) (Real.exp (θ₀' 0)) (θ₀' 1) (θ₀' 2) = 1 := by
      rw [hθ₀']; simp [ggSVal]
    have hgi : ggHazVal (ggmWitX i) θ₀' = (2 : ℝ) ^ i.1 := by
      rw [ggHazVal, hSi, hθ₀']; simp [ggmWitX_eq i, hexpi]
    have hqi : ggQVal (ggmWitX i) (θ₀' 1) (Real.exp (θ₀' 0)) = ((2 : ℝ) ^ i.1 - 1) / L2 := by
      rw [hθ₀', ggQVal]; simp [ggmWitX_eq i, hexpi, div_eq_mul_inv, L2]; ring
    ext j; rw [show ∀ v : E 3, v j = ⟪v, EuclideanSpace.single j 1⟫ from fun v ↦ by
        rw [EuclideanSpace.inner_single_right]; simp, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, ggPermCLM_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      WithLp.equiv_symm_apply_ofLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hgi, hqi, hSi, EuclideanSpace.single, PiLp.single_apply]
    fin_cases j <;> simp [show θ₀' 2 = 0 by rw [hθ₀']; simp, ggmWitX_eq i, L2] <;> ring
  have hI : (fisherInfoMatrix ggmWitJ).PosDef :=
    fisherInfoMatrix_posDef_of_injective ggmWitJ (fun i ↦ by rw [hhi i]; positivity) fun v hv ↦ by
      have heq (i : Fin 4) : v 0 - (v 1 / L2) * ((2 : ℝ) ^ i.1 * ((2 : ℝ) ^ i.1 - 1)) +
          v 2 * (2 : ℝ) ^ i.1 + v 3 * ((i : ℝ) * (2 : ℝ) ^ i.1) = 0 := by
        have hvi := hv i; rw [inner_scoreBasis_eq, PiLp.inner_apply, Fin.sum_univ_three] at hvi
        simp only [RCLike.inner_apply, conj_trivial, tailVec_apply, hgradM,
          show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
          show (2 : Fin 3).succ = 3 from rfl, WithLp.equiv_symm_apply_ofLp, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hvi
        linear_combination hvi
      have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3
      norm_num at h0 h1 h2 h3
      have hv1 : v 1 = 0 := (div_eq_zero_iff.mp (by linarith)).resolve_right hL2.ne'
      ext k; fin_cases k <;> dsimp <;> [linarith; exact hv1; linarith; linarith]
  have hA : JointBoundaryAssumptions ggmWitJ (1 / 5) ggmWitJEtaSet kappa_hat theta_hat θ0_hat :=
    { gammaBar_pos := by norm_num, gamma0_eq_zero := by norm_num [ggmWitJ, ggmWitJTheta0]
      etaSet_compact := heta_comp, eta0_mem_interior := heta_int, paramSet_eq := rfl
      h_continuousOn := hh_cont, identifiable := hident, hazard_pos_lower := hlow
      h_contDiff := ⟨ggPermCLM ⁻¹' U₀, ggPermCLM.continuous.continuousAt.preimage_mem_nhds hU₀,
        fun i ↦ (hcd₀ i).comp ggPermCLM.contDiff.contDiffOn (Set.mapsTo_preimage _ _)⟩
      fisherInfo_posDef := hI, θ0_hat_measurable := hm0, kappa_hat_measurable := hmk
      theta_hat_measurable := hmt, θ0_hat_mem := hmem0, kappa_hat_mem := hmkp
      theta_hat_mem := hmtp, θ0_hat_approxMax := hap0, full_hat_approxMax := hap }
  have hK01 : jointInfoK ggmWitJ 0 1 < 0 := by
    have hwt (i : Fin 4) : ggmWitJ.eBar i / ggmWitJ.h i ggmWitJ.theta0 = 1 := by
      rw [hhi i]; fin_cases i <;> norm_num [ggmWitJ, ggmWitEBar]
    have hI_entry (a b : Fin 4) : fisherInfoMatrix ggmWitJ a b =
        ∑ i : Fin 4, scoreBasis ggmWitJ i a * scoreBasis ggmWitJ i b := by
      rw [fisherInfoMatrix_def]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, hwt]
    have hsb (i : Fin 4) : scoreBasis ggmWitJ i = (WithLp.equiv 2 (Fin 4 → ℝ)).symm
        ![1, -((2 : ℝ) ^ i.1 * ((2 : ℝ) ^ i.1 - 1) / L2),
          (2 : ℝ) ^ i.1, (i : ℝ) * (2 : ℝ) ^ i.1] := by
      ext k; refine Fin.cases (by simp [scoreBasis_zero]) (fun j ↦ ?_) k
      rw [scoreBasis_succ, hgradM]; fin_cases j <;> simp
    have hEE : blockEtaEta ggmWitJ = Matrix.of ![![85, 228], ![228, 644]] := by
      ext a b; rw [blockEtaEta_apply, hI_entry, Fin.sum_univ_four]
      fin_cases a <;> fin_cases b <;> simp [hsb] <;> norm_num
    have hEE_inv : (blockEtaEta ggmWitJ)⁻¹ =
        Matrix.of ![![(644 / 2756 : ℝ), -228 / 2756], ![-228 / 2756, 85 / 2756]] :=
      Matrix.inv_eq_left_inv <| by
        rw [hEE]; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;> simp <;> norm_num
    have hK01_eq : jointInfoK ggmWitJ 0 1 = -(20 / 13) / L2 := by
      rw [jointInfoK_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hEE_inv]
      simp [blockPsiPsi_apply, blockPsiEta_apply, blockEtaPsi_apply, hI_entry, Fin.sum_univ_four,
        hsb]; field_simp [hL2.ne']; ring
    rw [hK01_eq]; exact div_neg_of_neg_of_pos (by norm_num) hL2
  exact ⟨inferInstance, ggmWitJ, 1 / 5, ggmWitJEtaSet, kappa_hat, theta_hat, θ0_hat, hA,
    jointInfoK_posDef ggmWitJ hI, hK01, lrtStat_zeroFrailty_tendstoInDistribution ggmWitJ hA,
    fun α hα0 hα1 ↦ lrtStat_zeroFrailty_naive_rejection_prob_tendsto_gt ggmWitJ hA hK01 hα0 hα1⟩
end GGMWitnesses

end Papers.arxiv_2610_03685

end
