module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09137.ObliqueToStreakForcing
public import Papers.arxiv_2602_09137.ParityOperatorAlgebra
public import Papers.arxiv_2602_09137.SpatialBoxAverage
public import Papers.arxiv_2602_09137.Theorem1StreakScaling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frequency-Response Galilean Symmetry, Block Parity, and Phase-Shift Alignment

Formalization of the frequency-response operator and Galilean transformation (`eq.Hfr`, `eq.Hinf`,
Section 2.1 & 3.1), the Appendix G `3 × 3` block-parity conjugation of `G_k(c) G_k^{ad}(c)` and
simple eigenmode symmetry (`\label{app.GalilTrEven}`, `\label{eq.Oeps-symmetry}`, `\label{eq.d3}`),
the universal wall-normal antisymmetry of `d_{ψ,2k_z}^{(2)}` and parity preservation of `d^{(3)}`,
and the Section 4.1 streak alignment cosine `cos θ` (Eq. `(29)`) and `O(ε³)` phase-shift scaling
(`\label{eq.u3app}`, Eq. `(31)` `\label{eq.d4app}`) of Dušan Božić, Anubhav Dwivedi,
and Mihailo R. Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms.

## Main declarations

* Frequency response, Galilean shift, and `H_∞` norm: `freqRespOp`, `galileanFreqResp_eq`,
  `galileanFreqResp_domain_eq`, `hinfNormSq`, `norm_sq_le_hinfNormSq`,
  `opNorm_apply_sq_le_hinfNormSq`, `galilean_hinfNormSq_eq`, `svd_singularValue_sq_le_opNorm_sq`.
* Appendix G `3 × 3` block parity and conjugation: `diagParity3`, `blockMatrixOp3`,
  `IsParityBlock3`, `diagScale3`, `isEvenOp_diagScale3_conj`,
  `obliqueWave_simple_eigenmode_parity`, `signFlipCrossL`, `isOddOp_signFlipCrossL`.
* Universal antisymmetry of `d_{ψ,2k_z}^{(2)}` and third-order forcing parity:
  `ObliqueParityCase1`, `ObliqueParityCase2`, `ObliqueDefiniteParity`,
  `obliqueStreakDPsiNum2kz_odd`, `obliqueStreakDu2kz_even`, `obliqueStreakDv2kz_odd`,
  `obliqueStreakDw2kz_even`, `streakDPsi2kzL2_odd_of_odd_num`,
  `poiseuilleSteadyStreakLiftUp2kz_even_of_obliqueParity`, `approxThirdOrderForcing`,
  `approxThirdOrderForcing_eq_nlCross`, `approxThirdOrderForcing_parity_case1`,
  `approxThirdOrderForcing_parity_case2`.
* Streak alignment cosine and phase-shift scaling: `streakCosTheta`,
  `abs_streakCosTheta_le_one`, `streakCosTheta_of_real_smul`,
  `eq_smul_of_streakCosTheta_abs_eq_one`, `fourierNlCross_phase_shift_cos`,
  `obliqueThirdOrder_d4_phase_cosine`, `streakCosTheta_of_phase_cosine`.

## Source correspondence

* Section 2.1 (`\label{eq.Hfr}`, `\label{eq.Hinf}`), Section 3.1 (`\mathcal{G}_{\mathbf{k}}(c)`),
  Section 4.1 (`\label{sec.streak-shape}`, Eq. `(29)`, `\label{eq.u3app}`, Eq. `(31)`
  `\label{eq.d4app}`), and Appendix G (`\label{app.GalilTrEven}`, `\label{eq.Oeps-symmetry}`,
  `\label{eq.d3}`) of `arXiv:2602.09137v3`.

## Formalization notes

* `erratum_osSqAPrinted_fails_kx0_decoupling` (`OrrSommerfeldSquire.lean`) also covers the repeated
  `A₁₁` formula in Appendix G Eq. `(G1)` (line 2442); `erratum_obliqueThirdOrder_d4_unscaled_fails`
  disproves the unscaled `2 cos φ` factor in Eq. `(31)` (`\eqref{eq.d4app}`, line 1537) when
  `σ₁ ≠ 1` (`u₁^{±} = σ₁ ϑ^{±}` with normalized singular vector `ϑ^{±}` and
  `u₃^{±} ≈ e^{±iφ} ϑ^{±}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Frequency-Response Operator, Galilean Shift, and `H_∞` Norm -/

section FrequencyResponse

/-- Bounded frequency-response operator `H(ω) = C ∘ (i ω I - A)⁻¹ ∘ B` (`eq.Hfr`). -/
def freqRespOp {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : X →L[ℂ] Y) (resInv : X →L[ℂ] X) (B : U →L[ℂ] X) : U →L[ℂ] Y :=
  C.comp (resInv.comp B)

/-- Pointwise evaluation formula for `freqRespOp`. -/
@[simp, grind =]
theorem freqRespOp_apply {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : X →L[ℂ] Y) (resInv : X →L[ℂ] X) (B : U →L[ℂ] X) (u : U) :
    freqRespOp C resInv B u = C (resInv (B u)) := rfl

/-- Galilean moving-frame frequency-response identity for bounded operators (`Sec. 3.1`):
for `ω = -c k_x`, `(i(-c k_x) I - A)⁻¹ = -(i c k_x I + A)⁻¹`, hence
`H(-c k_x) = -C (i c k_x I + A)⁻¹ B`. -/
theorem galileanFreqResp_eq {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : X →L[ℂ] X) (B : U →L[ℂ] X) (C : X →L[ℂ] Y) (c kx : ℝ) (resH resG : X →L[ℂ] X)
    (hHL : ((Complex.I * (-c * kx : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X - A).comp resH =
      ContinuousLinearMap.id ℂ X)
    (hGR : resG.comp ((Complex.I * (c * kx : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X + A) =
      ContinuousLinearMap.id ℂ X) :
    resH = -resG ∧ freqRespOp C resH B = -freqRespOp C resG B := by
  let L_H : X →L[ℂ] X := (Complex.I * (-c * kx : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X - A
  let L_G : X →L[ℂ] X := (Complex.I * (c * kx : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X + A
  have hL : L_G = -L_H := by
    ext x
    change (Complex.I * (c * kx : ℝ) : ℂ) • x + A x =
      -((Complex.I * (-c * kx : ℝ) : ℂ) • x - A x)
    simp only [neg_mul, Complex.ofReal_neg, mul_neg, neg_smul]
    abel
  have hres : resH = -resG := calc
    resH = (ContinuousLinearMap.id ℂ X).comp resH := (ContinuousLinearMap.id_comp resH).symm
    _ = (resG.comp L_G).comp resH := by rw [hGR]
    _ = resG.comp (L_G.comp resH) := ContinuousLinearMap.comp_assoc resG L_G resH
    _ = resG.comp ((-L_H).comp resH) := by rw [hL]
    _ = -(resG.comp (L_H.comp resH)) := by
        rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
    _ = -(resG.comp (ContinuousLinearMap.id ℂ X)) := by rw [hHL]
    _ = -resG := by rw [ContinuousLinearMap.comp_id]
  refine ⟨hres, ?_⟩
  rw [freqRespOp, freqRespOp, hres]
  ext u; simp

/-- Unbounded/domain linear-map form of the Galilean moving-frame resolvent identity (`Sec. 3.1`):
given domain embedding `ι : D →ₗ[ℂ] X` and generator `A : D →ₗ[ℂ] X`, if `resH` and `resG` invert
`i(-c k_x) ι - A` and `i(c k_x) ι + A` respectively, then
`C ∘ resH ∘ B = -(C ∘ resG ∘ B)`. -/
theorem galileanFreqResp_domain_eq {D X U Y : Type*}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    (ι : D →ₗ[ℂ] X) (A : D →ₗ[ℂ] X) (B : U →ₗ[ℂ] X) (C : D →ₗ[ℂ] Y) (c kx : ℝ)
    (resH resG : X →ₗ[ℂ] D)
    (hHL : ((Complex.I * (-c * kx : ℝ) : ℂ) • ι - A).comp resH = LinearMap.id)
    (hGR : resG.comp ((Complex.I * (c * kx : ℝ) : ℂ) • ι + A) = LinearMap.id) :
    resH = -resG ∧ C.comp (resH.comp B) = -(C.comp (resG.comp B)) := by
  let L_H : D →ₗ[ℂ] X := (Complex.I * (-c * kx : ℝ) : ℂ) • ι - A
  let L_G : D →ₗ[ℂ] X := (Complex.I * (c * kx : ℝ) : ℂ) • ι + A
  have hL : L_G = -L_H := by
    ext d
    change (Complex.I * (c * kx : ℝ) : ℂ) • ι d + A d =
      -((Complex.I * (-c * kx : ℝ) : ℂ) • ι d - A d)
    simp only [neg_mul, Complex.ofReal_neg, mul_neg, neg_smul]
    abel
  have hres : resH = -resG := calc
    resH = (LinearMap.id : D →ₗ[ℂ] D).comp resH := (LinearMap.id_comp resH).symm
    _ = (resG.comp L_G).comp resH := by rw [hGR]
    _ = resG.comp (L_G.comp resH) := LinearMap.comp_assoc resH L_G resG
    _ = resG.comp ((-L_H).comp resH) := by rw [hL]
    _ = -(resG.comp (L_H.comp resH)) := by
        rw [LinearMap.neg_comp, LinearMap.comp_neg]
    _ = -(resG.comp (LinearMap.id : X →ₗ[ℂ] X)) := by rw [hHL]
    _ = -resG := by rw [LinearMap.comp_id]
  refine ⟨hres, ?_⟩
  rw [hres]
  ext u; simp

/-- Squared `H_∞` system norm `‖H‖_∞² = sup_{ω : ℝ} ‖H(ω)‖²` (`eq.Hinf`). -/
def hinfNormSq {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (H : ℝ → U →L[ℂ] Y) : ℝ :=
  ⨆ ω : ℝ, ‖H ω‖ ^ 2

/-- Definitional unfolding of `hinfNormSq`. -/
theorem hinfNormSq_def {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (H : ℝ → U →L[ℂ] Y) :
    hinfNormSq H = ⨆ ω : ℝ, ‖H ω‖ ^ 2 := rfl

/-- Pointwise operator-norm square bound `‖H(ω)‖² ≤ ‖H‖_∞²` (`eq.Hinf`). -/
theorem norm_sq_le_hinfNormSq {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (H : ℝ → U →L[ℂ] Y)
    (hbdd : BddAbove (Set.range fun ω : ℝ ↦ ‖H ω‖ ^ 2)) (ω : ℝ) :
    ‖H ω‖ ^ 2 ≤ hinfNormSq H :=
  le_ciSup hbdd ω

/-- Energy amplification bound `‖H(ω) u‖² ≤ ‖H‖_∞² ‖u‖²` (`eq.Hinf`). -/
theorem opNorm_apply_sq_le_hinfNormSq {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (H : ℝ → U →L[ℂ] Y)
    (hbdd : BddAbove (Set.range fun ω : ℝ ↦ ‖H ω‖ ^ 2)) (ω : ℝ) (u : U) :
    ‖H ω u‖ ^ 2 ≤ hinfNormSq H * ‖u‖ ^ 2 := by
  have h1 : ‖H ω u‖ ^ 2 ≤ (‖H ω‖ * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((H ω).le_opNorm u) 2
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (norm_sq_le_hinfNormSq H hbdd ω) (sq_nonneg _))

/-- Reparametrizing frequency `ω = -c k_x` for `k_x ≠ 0` preserves the `H_∞` supremum (`Sec. 3.1`).
-/
theorem galilean_hinfNormSq_eq {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (H : ℝ → U →L[ℂ] Y) {kx : ℝ} (hkx : kx ≠ 0) :
    (⨆ c : ℝ, ‖H (-c * kx)‖ ^ 2) = hinfNormSq H := by
  let e : ℝ ≃ ℝ := Equiv.mulRight₀ (-kx) (neg_ne_zero.mpr hkx)
  have he : (fun c : ℝ ↦ ‖H (-c * kx)‖ ^ 2) = (fun ω : ℝ ↦ ‖H ω‖ ^ 2) ∘ e := by
    ext c
    change ‖H (-c * kx)‖ ^ 2 = ‖H (c * (-kx))‖ ^ 2
    rw [mul_neg, neg_mul]
  rw [hinfNormSq_def, iSup, iSup, he, EquivLike.range_comp]

/-- Squared energy and operator-norm bound for a singular pair `G (δ j) = σ_j ϑ_j` (`Sec. 2.1`). -/
theorem svd_singularValue_sq_le_opNorm_sq {H_in H_out ι : Type*}
    [NormedAddCommGroup H_in] [InnerProductSpace ℂ H_in]
    [NormedAddCommGroup H_out] [InnerProductSpace ℂ H_out]
    (G : H_in →L[ℂ] H_out) (σ : ι → ℝ) (δ : ι → H_in) (ϑ : ι → H_out)
    (hδ : Orthonormal ℂ δ) (hϑ : Orthonormal ℂ ϑ)
    (hG : ∀ j : ι, G (δ j) = (σ j : ℂ) • ϑ j) (j : ι) :
    ‖G (δ j)‖ ^ 2 = σ j ^ 2 ∧ σ j ^ 2 ≤ ‖G‖ ^ 2 := by
  have hnorm : ‖G (δ j)‖ ^ 2 = σ j ^ 2 := by
    rw [hG j, norm_smul, Complex.norm_real, Real.norm_eq_abs, hϑ.norm_eq_one j, mul_one, sq_abs]
  refine ⟨hnorm, ?_⟩
  rw [← hnorm]
  have hle : ‖G (δ j)‖ ≤ ‖G‖ := by
    simpa only [hδ.norm_eq_one j, mul_one] using G.le_opNorm (δ j)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end FrequencyResponse

/-! ### Section 2: Appendix G `3 × 3` Block Parity Conjugation and Simple-Mode Symmetry -/

section BlockParity

section AbstractBlockParity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Diagonal `3 × 3` parity involution `diag(P, P, P)` acting on `(Fin 3 → H)`. -/
def diagParity3 (P : H →L[ℂ] H) : (Fin 3 → H) →L[ℂ] (Fin 3 → H) :=
  ContinuousLinearMap.pi fun i ↦
    P.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ H) i)

/-- Pointwise evaluation formula for `diagParity3`. -/
@[simp, grind =]
theorem diagParity3_apply (P : H →L[ℂ] H) (x : Fin 3 → H) (i : Fin 3) :
    diagParity3 P x i = P (x i) := rfl

/-- `diagParity3 P` is involutive whenever `P` is involutive. -/
theorem diagParity3_involutive {P : H →L[ℂ] H} (hP : P.comp P = ContinuousLinearMap.id ℂ H) :
    (diagParity3 P).comp (diagParity3 P) = ContinuousLinearMap.id ℂ (Fin 3 → H) := by
  have hPP : ∀ z : H, P (P z) = z := DFunLike.congr_fun hP
  ext x i
  simp [hPP]

/-- Bounded `3 × 3` block operator on `Fin 3 → H` assembled from component operators `M i j`. -/
def blockMatrixOp3 (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) : (Fin 3 → H) →L[ℂ] (Fin 3 → H) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 3, (M i j).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ H) j)

/-- Pointwise evaluation formula for `blockMatrixOp3`. -/
@[simp, grind =]
theorem blockMatrixOp3_apply (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) (x : Fin 3 → H) (i : Fin 3) :
    blockMatrixOp3 M x i = ∑ j : Fin 3, M i j (x j) := by
  simp [blockMatrixOp3]

/-- Checkerboard parity condition for a `3 × 3` block operator (`Eq. (G3)`): entries
matching on `{1}` vs `{0, 2}` are even (`S_{ij}`), and cross entries are odd (`Q_{ij}`). -/
def IsParityBlock3 (P : H →L[ℂ] H) (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) : Prop :=
  ∀ i j : Fin 3, if (i = 1) = (j = 1) then IsEvenOp P (M i j) else IsOddOp P (M i j)

/-- Characterization of `IsParityBlock3`. -/
theorem isParityBlock3_iff (P : H →L[ℂ] H) (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    IsParityBlock3 P M ↔
      ∀ i j : Fin 3, if (i = 1) = (j = 1) then IsEvenOp P (M i j) else IsOddOp P (M i j) :=
  Iff.rfl

/-- Diagonal similarity operator `diag(I, Q, I)` on `Fin 3 → H` (`Eq. (G4)`). -/
def diagScale3 (Q : H →L[ℂ] H) : (Fin 3 → H) →L[ℂ] (Fin 3 → H) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 1 then Q.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ H) 1)
    else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ H) i

/-- Pointwise evaluation formula for `diagScale3`. -/
@[simp, grind =]
theorem diagScale3_apply (Q : H →L[ℂ] H) (x : Fin 3 → H) (i : Fin 3) :
    diagScale3 Q x i = if i = 1 then Q (x 1) else x i := by
  dsimp only [diagScale3]
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

private lemma diagScale3_comp_inv {Qstar Qinv : H →L[ℂ] H}
    (hQR : Qstar.comp Qinv = ContinuousLinearMap.id ℂ H) :
    (diagScale3 Qstar).comp (diagScale3 Qinv) = ContinuousLinearMap.id ℂ (Fin 3 → H) := by
  have hq : ∀ z : H, Qstar (Qinv z) = z := DFunLike.congr_fun hQR
  ext x i
  simp only [ContinuousLinearMap.comp_apply, diagScale3_apply, ContinuousLinearMap.id_apply]
  split_ifs with h
  · simp [h, hq]
  · rfl

/-- Conjugation by `diag(I, Q_*, I)` turns any `3 × 3` parity-block operator into an even
operator for `diagParity3 P` (`Eq. (G4)`). -/
theorem isEvenOp_diagScale3_conj {P : H →L[ℂ] H} {M : Fin 3 → Fin 3 → (H →L[ℂ] H)}
    {Qstar Qinv : H →L[ℂ] H} (hM : IsParityBlock3 P M) (hQ : IsOddOp P Qstar)
    (hQR : Qstar.comp Qinv = ContinuousLinearMap.id ℂ H)
    (hRQ : Qinv.comp Qstar = ContinuousLinearMap.id ℂ H) :
    IsEvenOp (diagParity3 P)
      ((diagScale3 Qstar).comp ((blockMatrixOp3 M).comp (diagScale3 Qinv))) := by
  have hQinv : IsOddOp P Qinv := isOddOp_of_inverse hQR hRQ hQ
  have hEntry : ∀ i j : Fin 3,
      IsEvenOp P
        ((if i = 1 then Qstar else ContinuousLinearMap.id ℂ H).comp
          ((M i j).comp (if j = 1 then Qinv else ContinuousLinearMap.id ℂ H))) := by
    intro i j
    have hij := hM i j
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · simp only [hi, hj, ↓reduceIte] at hij ⊢
      exact hQ.comp_odd (hij.comp_odd hQinv)
    · simp only [hi, hj, ↓reduceIte] at hij ⊢
      exact hQ.comp_odd (hij.comp_even isEvenOp_id)
    · simp only [hi, hj, ↓reduceIte] at hij ⊢
      exact isEvenOp_id.comp_even (hij.comp_odd hQinv)
    · simp only [hi, hj, ↓reduceIte] at hij ⊢
      exact isEvenOp_id.comp_even (hij.comp_even isEvenOp_id)
  rw [isEvenOp_iff_apply]
  intro x
  ext i
  simp only [ContinuousLinearMap.comp_apply, diagParity3_apply, diagScale3_apply]
  have hrow : ∀ (z : Fin 3 → H),
      (if i = 1 then Qstar (blockMatrixOp3 M (diagScale3 Qinv z) 1)
       else blockMatrixOp3 M (diagScale3 Qinv z) i) =
      ∑ j : Fin 3,
        ((if i = 1 then Qstar else ContinuousLinearMap.id ℂ H).comp
          ((M i j).comp (if j = 1 then Qinv else ContinuousLinearMap.id ℂ H))) (z j) := by
    intro z
    split_ifs with hi
    · subst hi
      rw [blockMatrixOp3_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, diagScale3_apply]
      split_ifs with hj
      · rw [hj]
      · simp
    · rw [blockMatrixOp3_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, diagScale3_apply]
      split_ifs with hj
      · rw [hj]
      · rfl
  rw [hrow (diagParity3 P x), hrow x, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagParity3_apply]
  exact isEvenOp_iff_apply.1 (hEntry i j) (x j)

/-- **Appendix G eigenmode symmetry** (`eq.Oeps-symmetry`): any simple eigenmode `[u₁, v₁, w₁]ᵀ`
of a `3 × 3` parity-block operator admits only Case 1 (`u₁, w₁` even, `v₁` odd) or Case 2
(`u₁, w₁` odd, `v₁` even), given any invertible odd operator `Q_*`. -/
theorem obliqueWave_simple_eigenmode_parity {P : H →L[ℂ] H}
    {M : Fin 3 → Fin 3 → (H →L[ℂ] H)} {Qstar Qinv : H →L[ℂ] H}
    (hP : P.comp P = ContinuousLinearMap.id ℂ H) (hM : IsParityBlock3 P M)
    (hQ : IsOddOp P Qstar) (hQR : Qstar.comp Qinv = ContinuousLinearMap.id ℂ H)
    (hRQ : Qinv.comp Qstar = ContinuousLinearMap.id ℂ H)
    {μ : ℂ} {u₁ v₁ w₁ : H} (hv : ![u₁, v₁, w₁] ≠ 0)
    (heig : blockMatrixOp3 M ![u₁, v₁, w₁] = μ • ![u₁, v₁, w₁])
    (hsimple : ∀ y : Fin 3 → H,
      blockMatrixOp3 M y = μ • y → ∃ c : ℂ, y = c • ![u₁, v₁, w₁]) :
    (P u₁ = u₁ ∧ P v₁ = -v₁ ∧ P w₁ = w₁) ∨ (P u₁ = -u₁ ∧ P v₁ = v₁ ∧ P w₁ = -w₁) := by
  let D : (Fin 3 → H) →L[ℂ] (Fin 3 → H) := diagScale3 Qstar
  let Dinv : (Fin 3 → H) →L[ℂ] (Fin 3 → H) := diagScale3 Qinv
  let S : (Fin 3 → H) →L[ℂ] (Fin 3 → H) := D.comp ((blockMatrixOp3 M).comp Dinv)
  let x : Fin 3 → H := D ![u₁, v₁, w₁]
  have hDDinv : ∀ z : Fin 3 → H, D (Dinv z) = z := DFunLike.congr_fun (diagScale3_comp_inv hQR)
  have hDinvD : ∀ z : Fin 3 → H, Dinv (D z) = z := DFunLike.congr_fun (diagScale3_comp_inv hRQ)
  have hx_ne : x ≠ 0 := by
    intro hx0; apply hv
    calc ![u₁, v₁, w₁] = Dinv x := (hDinvD _).symm
      _ = Dinv 0 := by rw [hx0]
      _ = 0 := map_zero Dinv
  have hx_eig : S x = μ • x := by
    dsimp only [S, x]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hDinvD, heig, map_smul]
  have hx_simple : ∀ y : Fin 3 → H, S y = μ • y → ∃ c : ℂ, y = c • x := by
    intro y hy
    have hy' : blockMatrixOp3 M (Dinv y) = μ • Dinv y := by
      have h1 := congrArg Dinv hy; dsimp only [S] at h1
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hDinvD, map_smul] at h1
      exact h1
    obtain ⟨c, hc⟩ := hsimple (Dinv y) hy'
    refine ⟨c, ?_⟩
    calc y = D (Dinv y) := (hDDinv y).symm
      _ = D (c • ![u₁, v₁, w₁]) := by rw [hc]
      _ = c • x := map_smul D c _
  have hS_even : IsEvenOp (diagParity3 P) S := isEvenOp_diagScale3_conj hM hQ hQR hRQ
  have hpar := IsEvenLinear.definite_parity_of_simple_eigenspace
    (congrArg ContinuousLinearMap.toLinearMap (diagParity3_involutive hP))
    (isEvenOp_iff_toLinearMap.1 hS_even) hx_ne hx_eig hx_simple
  have hQinv : ∀ z : H, Qinv (Qstar z) = z := DFunLike.congr_fun hRQ
  have hQodd : ∀ z : H, Qstar (P z) = -P (Qstar z) := isOddOp_iff_apply.1 hQ
  rcases hpar with h1 | h2
  · left
    have h0 := congrFun h1 0
    have h1' := congrFun h1 1
    have h2' := congrFun h1 2
    change diagParity3 P (diagScale3 Qstar ![u₁, v₁, w₁]) 0 =
      diagScale3 Qstar ![u₁, v₁, w₁] 0 at h0
    change diagParity3 P (diagScale3 Qstar ![u₁, v₁, w₁]) 1 =
      diagScale3 Qstar ![u₁, v₁, w₁] 1 at h1'
    change diagParity3 P (diagScale3 Qstar ![u₁, v₁, w₁]) 2 =
      diagScale3 Qstar ![u₁, v₁, w₁] 2 at h2'
    simp only [diagParity3_apply, diagScale3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]
      at h0 h1' h2'
    refine ⟨h0, ?_, h2'⟩
    have hQv : Qstar (P v₁) = Qstar (-v₁) := by rw [hQodd v₁, h1', map_neg]
    exact (hQinv (P v₁)).symm.trans (by rw [hQv, hQinv])
  · right
    have h0 := congrFun h2 0
    have h1' := congrFun h2 1
    have h2' := congrFun h2 2
    change diagParity3 P (diagScale3 Qstar ![u₁, v₁, w₁]) 0 =
      -(diagScale3 Qstar ![u₁, v₁, w₁]) 0 at h0
    change diagParity3 P (diagScale3 Qstar ![u₁, v₁, w₁]) 1 =
      -(diagScale3 Qstar ![u₁, v₁, w₁]) 1 at h1'
    change diagParity3 P (diagScale3 Qstar ![u₁, v₁, w₁]) 2 =
      -(diagScale3 Qstar ![u₁, v₁, w₁]) 2 at h2'
    simp only [diagParity3_apply, diagScale3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]
      at h0 h1' h2'
    refine ⟨h0, ?_, h2'⟩
    have hQv : Qstar (P v₁) = Qstar v₁ := by rw [hQodd v₁, h1', neg_neg]
    exact (hQinv (P v₁)).symm.trans (by rw [hQv, hQinv])

end AbstractBlockParity

section SignFlipCrossL

/-- Membership in `L²(-1, 1; ℂ)` after multiplying by the odd sign-flip weight `sgn(y)`. -/
theorem signFlipCrossL_memL2 (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.IsInL2Interval (-1) 1 (fun y ↦ (if 0 ≤ y then (1 : ℂ) else -1) * (f : ℝ → ℂ) y) := by
  rw [TauCeti.isInL2Interval_iff_integrableOn_norm_sq]
  let w : ℝ → ℂ := fun y ↦ if 0 ≤ y then 1 else -1
  have hm_w : Measurable w := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hm : AEStronglyMeasurable (fun y ↦ w y * (f : ℝ → ℂ) y)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    hm_w.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable f)
  have hf2 := (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 (crossSectionL2_isInL2 f)).2
  refine ⟨hm, hf2.mono' (hm.norm.pow 2) (Eventually.of_forall fun y ↦ ?_)⟩
  by_cases hy : 0 ≤ y <;> simp [hy]

/-- Concrete invertible odd operator on `CrossSectionL2` multiplying a.e. by `sgn(y)`. -/
def signFlipCrossL :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ toCrossSectionL2 (signFlipCrossL_memL2 f)
       map_add' := fun u v ↦ by
         have hae : (fun y ↦ (if 0 ≤ y then (1 : ℂ) else -1) *
             ((u + v : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) y) =ᵐ[
             volume.restrict (Set.Ioo (-1 : ℝ) 1)]
             (fun y ↦ (if 0 ≤ y then (1 : ℂ) else -1) * (u : ℝ → ℂ) y) +
               fun y ↦ (if 0 ≤ y then (1 : ℂ) else -1) * (v : ℝ → ℂ) y := by
           filter_upwards [MeasureTheory.Lp.coeFn_add u v] with y hy
           rw [hy, Pi.add_apply]; simp [mul_add]
         exact toCrossSectionL2_add_of_ae _ _ _ hae
       map_smul' := fun c u ↦ by
         have hae : (fun y ↦ (if 0 ≤ y then (1 : ℂ) else -1) *
             ((c • u : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) y) =ᵐ[
             volume.restrict (Set.Ioo (-1 : ℝ) 1)]
             c • fun y ↦ (if 0 ≤ y then (1 : ℂ) else -1) * (u : ℝ → ℂ) y := by
           filter_upwards [MeasureTheory.Lp.coeFn_smul c u] with y hy
           rw [hy, Pi.smul_apply, smul_eq_mul]; simp
         exact toCrossSectionL2_smul_of_ae c _ _ hae } :
      TauCeti.PDE.ChannelStokes.CrossSectionL2 →ₗ[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2)
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), toCrossSectionL2_norm_sq,
        crossSectionL2_norm_sq]
      refine le_of_eq (intervalIntegral_congr_Ioo fun y _ ↦ ?_)
      have hw : ‖if 0 ≤ y then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
      rw [norm_mul, hw, one_mul]

/-- Underlying `toCrossSectionL2` representation of `signFlipCrossL`. -/
theorem signFlipCrossL_def (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    signFlipCrossL f = toCrossSectionL2 (signFlipCrossL_memL2 f) := rfl

/-- Almost-everywhere evaluation formula for `signFlipCrossL` on `(-1, 1)`. -/
theorem signFlipCrossL_coeFn (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (signFlipCrossL f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (if 0 ≤ y then (1 : ℂ) else -1) * (f : ℝ → ℂ) y :=
  toCrossSectionL2_coeFn (signFlipCrossL_memL2 f)

/-- `signFlipCrossL` is an involution (`signFlipCrossL ∘L signFlipCrossL = id`). -/
theorem signFlipCrossL_involutive :
    signFlipCrossL.comp signFlipCrossL =
      ContinuousLinearMap.id ℂ TauCeti.PDE.ChannelStokes.CrossSectionL2 := by
  ext1 f; apply MeasureTheory.Lp.ext
  filter_upwards [signFlipCrossL_coeFn (signFlipCrossL f), signFlipCrossL_coeFn f] with y h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2]; simp only [ContinuousLinearMap.id_apply]
  split_ifs <;> ring

/-- `signFlipCrossL` is an odd operator with respect to `crossReflectL`. -/
theorem isOddOp_signFlipCrossL : IsOddOp crossReflectL signFlipCrossL := by
  rw [isOddOp_iff_apply]; intro f; apply MeasureTheory.Lp.ext
  have hae0 : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), y ≠ (0 : ℝ) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hae_ref := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (signFlipCrossL_coeFn f)
  filter_upwards [signFlipCrossL_coeFn (crossReflectL f), crossReflectL_coeFn f,
    MeasureTheory.Lp.coeFn_neg (crossReflectL (signFlipCrossL f)),
    crossReflectL_coeFn (signFlipCrossL f), hae_ref, hae0] with y h1 h2 h3 h4 h5 hy0
  rw [h1, h2, h3, Pi.neg_apply, h4, reflectFun_apply, reflectFun_apply, h5]
  by_cases hy : 0 ≤ y
  · have hny : ¬ (0 ≤ -y) := by linarith [lt_of_le_of_ne hy hy0.symm]
    simp [hy, hny]
  · have hny : 0 ≤ -y := by linarith
    simp [hy, hny]

end SignFlipCrossL

end BlockParity

/-! ### Section 3: Universal Antisymmetry of `d_{ψ,2k_z}^{(2)}` and Parity of `d^{(3)}` -/

section ObliqueParityAndForcing

/-- First oblique-wave wall-normal parity pattern (`eq.Oeps-symmetry` Case 1):
`û` even, `v̂` odd, `ŵ` even. -/
def ObliqueParityCase1 (uHat vHat wHat : ℝ → ℂ) : Prop :=
  Function.Even uHat ∧ Function.Odd vHat ∧ Function.Even wHat

/-- Second oblique-wave wall-normal parity pattern (`eq.Oeps-symmetry` Case 2):
`û` odd, `v̂` even, `ŵ` odd. -/
def ObliqueParityCase2 (uHat vHat wHat : ℝ → ℂ) : Prop :=
  Function.Odd uHat ∧ Function.Even vHat ∧ Function.Odd wHat

/-- Definite wall-normal parity of a principal `O(ε)` oblique-wave profile (`eq.Oeps-symmetry`). -/
def ObliqueDefiniteParity (uHat vHat wHat : ℝ → ℂ) : Prop :=
  ObliqueParityCase1 uHat vHat wHat ∨ ObliqueParityCase2 uHat vHat wHat

/-- Characterization of `ObliqueParityCase1`. -/
theorem obliqueParityCase1_iff (uHat vHat wHat : ℝ → ℂ) :
    ObliqueParityCase1 uHat vHat wHat ↔
      Function.Even uHat ∧ Function.Odd vHat ∧ Function.Even wHat := Iff.rfl

/-- Characterization of `ObliqueParityCase2`. -/
theorem obliqueParityCase2_iff (uHat vHat wHat : ℝ → ℂ) :
    ObliqueParityCase2 uHat vHat wHat ↔
      Function.Odd uHat ∧ Function.Even vHat ∧ Function.Odd wHat := Iff.rfl

/-- Characterization of `ObliqueDefiniteParity`. -/
theorem obliqueDefiniteParity_iff (uHat vHat wHat : ℝ → ℂ) :
    ObliqueDefiniteParity uHat vHat wHat ↔
      ObliqueParityCase1 uHat vHat wHat ∨ ObliqueParityCase2 uHat vHat wHat := Iff.rfl

private lemma even_deriv_of_odd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Function.Odd f) : Function.Even (deriv f) := by
  intro y
  have h1 : (fun s ↦ f (-s)) = -f := funext hf
  have h2 : deriv (fun s ↦ f (-s)) y = -deriv f y := by rw [h1, deriv.neg]
  rw [deriv_comp_neg f y] at h2
  exact neg_inj.1 h2

private lemma odd_deriv_of_even {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Function.Even f) : Function.Odd (deriv f) := by
  intro y
  have h1 : (fun s ↦ f (-s)) = f := funext hf
  have h2 : deriv (fun s ↦ f (-s)) y = deriv f y := by rw [h1]
  rw [deriv_comp_neg f y] at h2
  exact neg_eq_iff_eq_neg.1 h2

private lemma odd_im_mul_star_of_vw {vHat wHat : ℝ → ℂ}
    (hvw : (Function.Odd vHat ∧ Function.Even wHat) ∨
      (Function.Even vHat ∧ Function.Odd wHat)) :
    Function.Odd (fun s ↦ (vHat s * star (wHat s)).im) := by
  intro y
  rcases hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · simp [hv y, hw y]
  · simp [hv y, hw y]

private lemma even_norm_sq_add_norm_sq {vHat wHat : ℝ → ℂ}
    (hvw : (Function.Odd vHat ∧ Function.Even wHat) ∨
      (Function.Even vHat ∧ Function.Odd wHat)) :
    Function.Even (fun s ↦ ‖vHat s‖ ^ 2 + ‖wHat s‖ ^ 2) := by
  intro y
  rcases hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · simp [hv y, hw y]
  · simp [hv y, hw y]

/-- **Universal antisymmetry of `d_{ψ,2k_z}^{(2)}` numerator** (Appendix G): in both Case 1
(`v̂` odd, `ŵ` even) and Case 2 (`v̂` even, `ŵ` odd), `obliqueStreakDPsiNum2kz k_z vHat wHat` is
an odd function of `y` (without any differentiability assumption). -/
theorem obliqueStreakDPsiNum2kz_odd (k_z : ℝ) {vHat wHat : ℝ → ℂ}
    (hvw : (Function.Odd vHat ∧ Function.Even wHat) ∨
      (Function.Even vHat ∧ Function.Odd wHat)) :
    Function.Odd (obliqueStreakDPsiNum2kz k_z vHat wHat) := by
  have him_odd : Function.Odd (fun s ↦ (vHat s * star (wHat s)).im) :=
    odd_im_mul_star_of_vw hvw
  have hd2_odd : Function.Odd (deriv (deriv fun s ↦ (vHat s * star (wHat s)).im)) :=
    odd_deriv_of_even (even_deriv_of_odd him_odd)
  have hns_odd : Function.Odd (deriv fun s ↦ ‖vHat s‖ ^ 2 + ‖wHat s‖ ^ 2) :=
    odd_deriv_of_even (even_norm_sq_add_norm_sq hvw)
  intro y
  have him : (vHat (-y) * star (wHat (-y))).im = -(vHat y * star (wHat y)).im := him_odd y
  rw [obliqueStreakDPsiNum2kz_apply, obliqueStreakDPsiNum2kz_apply, hd2_odd y, him, hns_odd y]
  ring

/-- `obliqueStreakDPsiNum2kz` is odd under `ObliqueDefiniteParity`. -/
theorem obliqueStreakDPsiNum2kz_odd_of_definiteParity (k_z : ℝ) {uHat vHat wHat : ℝ → ℂ}
    (hpar : ObliqueDefiniteParity uHat vHat wHat) :
    Function.Odd (obliqueStreakDPsiNum2kz k_z vHat wHat) :=
  obliqueStreakDPsiNum2kz_odd k_z <| by
    rcases hpar with ⟨_, hv, hw⟩ | ⟨_, hv, hw⟩
    · exact Or.inl ⟨hv, hw⟩
    · exact Or.inr ⟨hv, hw⟩

/-- `obliqueStreakDu2kz` is an even function of `y` under `ObliqueDefiniteParity`. -/
theorem obliqueStreakDu2kz_even (k_z : ℝ) {uHat vHat wHat : ℝ → ℂ}
    (hpar : ObliqueDefiniteParity uHat vHat wHat) :
    Function.Even (obliqueStreakDu2kz k_z uHat vHat wHat) := by
  have huv_odd : Function.Odd (fun s ↦ (uHat s * star (vHat s)).re) := fun y ↦ by
    rcases hpar with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ <;> simp [hu y, hv y]
  have huw_even : Function.Even (fun s ↦ (uHat s * star (wHat s)).im) := fun y ↦ by
    rcases hpar with ⟨hu, _, hw⟩ | ⟨hu, _, hw⟩ <;> simp [hu y, hw y]
  have hd_even := even_deriv_of_odd huv_odd
  intro y
  have huw : (uHat (-y) * star (wHat (-y))).im = (uHat y * star (wHat y)).im := huw_even y
  rw [obliqueStreakDu2kz_apply, obliqueStreakDu2kz_apply, hd_even y, huw]

/-- `obliqueStreakDv2kz` is an odd function of `y` under `ObliqueDefiniteParity`. -/
theorem obliqueStreakDv2kz_odd (k_z : ℝ) {uHat vHat wHat : ℝ → ℂ}
    (hpar : ObliqueDefiniteParity uHat vHat wHat) :
    Function.Odd (obliqueStreakDv2kz k_z vHat wHat) := by
  have hv2_even : Function.Even (fun s ↦ ‖vHat s‖ ^ 2) := fun y ↦ by
    rcases hpar with ⟨_, hv, _⟩ | ⟨_, hv, _⟩ <;> simp [hv y]
  have hvw_odd : Function.Odd (fun s ↦ (vHat s * star (wHat s)).im) :=
    odd_im_mul_star_of_vw <| by
      rcases hpar with ⟨_, hv, hw⟩ | ⟨_, hv, hw⟩
      · exact Or.inl ⟨hv, hw⟩
      · exact Or.inr ⟨hv, hw⟩
  have hd_odd := odd_deriv_of_even hv2_even
  intro y
  have hvw : (vHat (-y) * star (wHat (-y))).im = -(vHat y * star (wHat y)).im := hvw_odd y
  rw [obliqueStreakDv2kz_apply, obliqueStreakDv2kz_apply, hd_odd y, hvw]
  ring

/-- `obliqueStreakDw2kz` is an even function of `y` under `ObliqueDefiniteParity`. -/
theorem obliqueStreakDw2kz_even (k_z : ℝ) {uHat vHat wHat : ℝ → ℂ}
    (hpar : ObliqueDefiniteParity uHat vHat wHat) :
    Function.Even (obliqueStreakDw2kz k_z vHat wHat) := by
  have hvw_odd : Function.Odd (fun s ↦ (vHat s * star (wHat s)).im) :=
    odd_im_mul_star_of_vw <| by
      rcases hpar with ⟨_, hv, hw⟩ | ⟨_, hv, hw⟩
      · exact Or.inl ⟨hv, hw⟩
      · exact Or.inr ⟨hv, hw⟩
  have hw2_even : Function.Even (fun s ↦ ‖wHat s‖ ^ 2) := fun y ↦ by
    rcases hpar with ⟨_, _, hw⟩ | ⟨_, _, hw⟩ <;> simp [hw y]
  have hd_even := even_deriv_of_odd hvw_odd
  intro y
  have hw2 : ‖wHat (-y)‖ ^ 2 = ‖wHat y‖ ^ 2 := hw2_even y
  rw [obliqueStreakDw2kz_apply, obliqueStreakDw2kz_apply, hd_even y, hw2]

/-- Whenever `obliqueStreakDPsiNum2kz k_z vHat wHat` is odd and in `L²(-1, 1)`, the streamfunction
forcing `streakDPsi2kzL2` is odd in `CrossSectionL2`. -/
theorem streakDPsi2kzL2_odd_of_odd_num (k_z : ℝ) {vHat wHat : ℝ → ℂ}
    (hodd : Function.Odd (obliqueStreakDPsiNum2kz k_z vHat wHat))
    (hmem : TauCeti.IsInL2Interval (-1) 1
      (fun y ↦ (obliqueStreakDPsiNum2kz k_z vHat wHat y : ℂ))) :
    crossReflectL (streakDPsi2kzL2 k_z (toCrossSectionL2 hmem)) =
      -(streakDPsi2kzL2 k_z (toCrossSectionL2 hmem)) := by
  have hoddC : Function.Odd (fun y ↦ (obliqueStreakDPsiNum2kz k_z vHat wHat y : ℂ)) := fun y ↦ by
    simp only [hodd y, Complex.ofReal_neg]
  have hnum : crossReflectL (toCrossSectionL2 hmem) = -(toCrossSectionL2 hmem) :=
    crossReflectL_toCrossSectionL2_eq_neg_of_odd hmem hoddC
  rw [streakDPsi2kzL2_apply, squireInv_reflect, hnum, map_neg]

/-- Under `ObliqueDefiniteParity`, the Poiseuille lift-up streak `u_{s1,2k_z}^{(2)}` is even in
`y` and orthogonal to every odd output singular vector `ϑ = (1/σ) L_{stream} δ` generated from an
even input singular vector `δ` (`App. G` & `liftUpStreakOp_odd_forcing_selection`). -/
theorem poiseuilleSteadyStreakLiftUp2kz_even_of_obliqueParity (Re k_z : ℝ)
    {uHat vHat wHat : ℝ → ℂ} (hpar : ObliqueDefiniteParity uHat vHat wHat)
    (hmem : TauCeti.IsInL2Interval (-1) 1
      (fun y ↦ (obliqueStreakDPsiNum2kz k_z vHat wHat y : ℂ)))
    (δ : TauCeti.PDE.ChannelStokes.CrossSectionL2) (σ : ℝ) (hδ : crossReflectL δ = δ) :
    let dPsi := streakDPsi2kzL2 k_z (toCrossSectionL2 hmem)
    let ϑ := (1 / (σ : ℂ)) • liftUpStreakOp (2 * k_z) δ
    crossReflectL dPsi = -dPsi ∧
      crossReflectL (poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi) =
        poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi ∧
      ⟪δ, dPsi⟫_ℂ = 0 ∧ crossReflectL ϑ = -ϑ ∧
      ⟪ϑ, poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi⟫_ℂ = 0 := by
  intro dPsi ϑ
  have hdPsi_odd : crossReflectL dPsi = -dPsi :=
    streakDPsi2kzL2_odd_of_odd_num k_z (obliqueStreakDPsiNum2kz_odd_of_definiteParity k_z hpar) hmem
  have hsel := liftUpStreakOp_odd_forcing_selection k_z σ hdPsi_odd hδ
  have hlu : poiseuilleSteadyStreakLiftUp2kz Re k_z dPsi =
      (Re ^ 2 : ℂ) • liftUpStreakOp (2 * k_z) dPsi := by
    rw [poiseuilleSteadyStreakLiftUp2kz_apply, liftUpStreakOp_apply]
  refine ⟨hdPsi_odd, ?_, hsel.2.1, hsel.2.2.1, ?_⟩
  · rw [hlu, map_smul, hsel.1]
  · rw [hlu, inner_smul_right, hsel.2.2.2, mul_zero]

/-- Approximate `O(ε³)` oblique-wave forcing `d^{(3)}(x̄, y, z)` driven by interaction between
the `O(ε²)` streak `u_s(y) cos(2 k_z z)` and `O(ε)` oblique wave `u₁` (`eq.d3`, Eq. `(G7)`). -/
def approxThirdOrderForcing (k_x k_z : ℝ) (uS2kz : ℝ → ℝ) (uHat vHat wHat : ℝ → ℂ)
    (xBar y z : ℝ) : Fin 3 → ℝ :=
  let E_x := Complex.exp (Complex.I * (k_x * xBar : ℂ))
  let u_s := uS2kz y * Real.cos (2 * k_z * z)
  let du_s_dy := deriv uS2kz y * Real.cos (2 * k_z * z)
  let du_s_dz := -2 * k_z * uS2kz y * Real.sin (2 * k_z * z)
  let dx_u1 := 2 * (Complex.I * (k_x : ℂ) * uHat y * E_x).re * Real.cos (k_z * z)
  let dx_v1 := 2 * (Complex.I * (k_x : ℂ) * vHat y * E_x).re * Real.cos (k_z * z)
  let dx_w1 := -2 * (Complex.I * (k_x : ℂ) * wHat y * E_x).im * Real.sin (k_z * z)
  let v1 := obliqueVelocityField k_x k_z uHat vHat wHat xBar y z 1
  let w1 := obliqueVelocityField k_x k_z uHat vHat wHat xBar y z 2
  ![-(u_s * dx_u1 + v1 * du_s_dy + w1 * du_s_dz),
    -(u_s * dx_v1),
    -(u_s * dx_w1)]

/-- Pointwise evaluation formula for `approxThirdOrderForcing`. -/
theorem approxThirdOrderForcing_apply (k_x k_z : ℝ) (uS2kz : ℝ → ℝ) (uHat vHat wHat : ℝ → ℂ)
    (xBar y z : ℝ) :
    approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z =
      let E_x := Complex.exp (Complex.I * (k_x * xBar : ℂ))
      let u_s := uS2kz y * Real.cos (2 * k_z * z)
      let du_s_dy := deriv uS2kz y * Real.cos (2 * k_z * z)
      let du_s_dz := -2 * k_z * uS2kz y * Real.sin (2 * k_z * z)
      let dx_u1 := 2 * (Complex.I * (k_x : ℂ) * uHat y * E_x).re * Real.cos (k_z * z)
      let dx_v1 := 2 * (Complex.I * (k_x : ℂ) * vHat y * E_x).re * Real.cos (k_z * z)
      let dx_w1 := -2 * (Complex.I * (k_x : ℂ) * wHat y * E_x).im * Real.sin (k_z * z)
      let v1 := obliqueVelocityField k_x k_z uHat vHat wHat xBar y z 1
      let w1 := obliqueVelocityField k_x k_z uHat vHat wHat xBar y z 2
      ![-(u_s * dx_u1 + v1 * du_s_dy + w1 * du_s_dz),
        -(u_s * dx_v1),
        -(u_s * dx_w1)] := rfl

/-- Exact identification of `approxThirdOrderForcing` (`eq.d3`, Eq. `(G7)`) with `nlCross`
applied to the streamwise streak `(u_{s,2k_z} cos(2k_z z), 0, 0)` and the oblique wave `u₁`. -/
theorem approxThirdOrderForcing_eq_nlCross (k_x k_z : ℝ) (uS2kz : ℝ → ℝ)
    (uHat vHat wHat : ℝ → ℂ) (xBar y z : ℝ)
    (huS : Differentiable ℝ uS2kz) (hu : Differentiable ℝ uHat)
    (hv : Differentiable ℝ vHat) (hw : Differentiable ℝ wHat) :
    WithLp.toLp 2 (approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z) =
      nlCross
        (fun q ↦ WithLp.toLp 2 (streakVelocityField uS2kz 0 0 k_z (q 1) (q 2)))
        (fun q ↦ WithLp.toLp 2 (obliqueVelocityField k_x k_z uHat vHat wHat (q 0) (q 1) (q 2)))
        !₂[xBar, y, z] := by
  let uS : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ WithLp.toLp 2 (streakVelocityField uS2kz 0 0 k_z (q 1) (q 2))
  let u1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ WithLp.toLp 2 (obliqueVelocityField k_x k_z uHat vHat wHat (q 0) (q 1) (q 2))
  let p : EuclideanSpace ℝ (Fin 3) := !₂[xBar, y, z]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let E_x := Complex.exp (Complex.I * (k_x * xBar : ℂ))
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) p0 p := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) p1 p := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) p2 p := p2.hasFDerivAt
  have hS0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ uS q 0)
      ((deriv uS2kz y * Real.cos (2 * k_z * z)) • p1 +
       (-2 * k_z * uS2kz y * Real.sin (2 * k_z * z)) • p2) p := by
    have huS_fd := (huS y).hasDerivAt.hasFDerivAt.comp p hp1
    have hcos : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (2 * k_z * q 2))
        ((-(2 * k_z) * Real.sin (2 * k_z * z)) • p2) p :=
      ((hp2.const_mul (2 * k_z)).cos).congr_fderiv <| by
        ext v; simp [p2, EuclideanSpace.proj, p]; ring
    have hfn : (fun q : EuclideanSpace ℝ (Fin 3) ↦ uS q 0) =
        fun q ↦ uS2kz (q 1) * Real.cos (2 * k_z * q 2) := funext fun q ↦ rfl
    rw [hfn]
    exact (huS_fd.mul hcos).congr_fderiv <| by
      ext v; simp [p1, p2, EuclideanSpace.proj, p]; ring
  have hS_eq : uS = fun q ↦ (uS q 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext q i
    fin_cases i <;> simp [uS, streakVelocityField_apply]
  have huS_fd : HasFDerivAt uS
      (((deriv uS2kz y * Real.cos (2 * k_z * z)) • p1 +
        (-2 * k_z * uS2kz y * Real.sin (2 * k_z * z)) • p2).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) p := by
    rw [hS_eq]
    exact hS0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hE : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (k_x * q 0 : ℂ)))
      ((Complex.I * (k_x : ℂ) * E_x) • (Complex.ofRealCLM.comp p0)) p := by
    have hk0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Complex.I * (k_x * q 0 : ℂ))
        ((Complex.I * (k_x : ℂ)) • (Complex.ofRealCLM.comp p0)) p := by
      have hc := ((Complex.ofRealCLM.hasFDerivAt.comp p hp0).const_mul (k_x : ℂ)).const_mul
        Complex.I
      exact hc.congr_fderiv <| by ext v; simp [p0, EuclideanSpace.proj]; ring
    exact hk0.cexp.congr_fderiv <| by ext v; simp [E_x, p, p0, EuclideanSpace.proj]; ring
  have re_fd : ∀ (f : ℝ → ℂ), DifferentiableAt ℝ f y →
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
        2 * (f (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re * Real.cos (k_z * q 2))
        (((2 * (Complex.I * (k_x : ℂ) * f y * E_x).re * Real.cos (k_z * z)) • p0) +
         ((2 * (deriv f y * E_x).re * Real.cos (k_z * z)) • p1) +
         ((-2 * k_z * (f y * E_x).re * Real.sin (k_z * z)) • p2)) p := fun f hf ↦ by
    have hre := (Complex.reCLM.hasFDerivAt.comp p
      ((hf.hasFDerivAt.comp p hp1).mul hE)).const_mul 2
    have hcos : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (k_z * q 2))
        ((-k_z * Real.sin (k_z * z)) • p2) p :=
      ((hp2.const_mul k_z).cos).congr_fderiv <| by ext q; simp [p2, p, EuclideanSpace.proj]; ring
    have hfun : (fun q : EuclideanSpace ℝ (Fin 3) ↦
        2 * (f (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re * Real.cos (k_z * q 2)) =
        fun q ↦ (2 * (f (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re) *
          Real.cos (k_z * q 2) := rfl
    rw [hfun]
    exact (hre.mul hcos).congr_fderiv <| by
      ext q; simp [p0, p1, p2, EuclideanSpace.proj, p, E_x, Complex.mul_re, Complex.mul_im]; ring
  have im_fd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
      -2 * (wHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).im * Real.sin (k_z * q 2))
      (((-2 * (Complex.I * (k_x : ℂ) * wHat y * E_x).im * Real.sin (k_z * z)) • p0) +
       ((-2 * (deriv wHat y * E_x).im * Real.sin (k_z * z)) • p1) +
       ((-2 * k_z * (wHat y * E_x).im * Real.cos (k_z * z)) • p2)) p := by
    have him := (Complex.imCLM.hasFDerivAt.comp p
      (((hw y).hasFDerivAt.comp p hp1).mul hE)).const_mul (-2)
    have hsin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (k_z * q 2))
        ((k_z * Real.cos (k_z * z)) • p2) p :=
      ((hp2.const_mul k_z).sin).congr_fderiv <| by ext q; simp [p2, p, EuclideanSpace.proj]; ring
    have hfun : (fun q : EuclideanSpace ℝ (Fin 3) ↦
        -2 * (wHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).im * Real.sin (k_z * q 2)) =
        fun q ↦ (-2 * (wHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).im) *
          Real.sin (k_z * q 2) := rfl
    rw [hfun]
    exact (him.mul hsin).congr_fderiv <| by
      ext q; simp [p0, p1, p2, EuclideanSpace.proj, p, E_x, Complex.mul_re, Complex.mul_im]; ring
  have hu1_eq : u1 = fun q ↦
      (2 * (uHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re * Real.cos (k_z * q 2)) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (2 * (vHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re * Real.cos (k_z * q 2)) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (-2 * (wHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).im * Real.sin (k_z * q 2)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext q i
    fin_cases i <;> simp [u1, obliqueVelocityField_apply]
  have hu1_fd_sum :=
    (((re_fd uHat (hu y)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      ((re_fd vHat (hv y)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (im_fd.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hu1_fd := hu1_fd_sum.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ congrFun hu1_eq q)
  ext i
  rw [nlCross_apply, PiLp.sub_apply, PiLp.neg_apply, TauCeti.PDE.directionalConvection_apply,
    TauCeti.PDE.directionalConvection_apply, huS_fd.fderiv, hu1_fd.fderiv]
  fin_cases i <;>
    · dsimp only [approxThirdOrderForcing, p, p0, p1, p2, E_x]
      simp [streakVelocityField_apply, obliqueVelocityField_apply, EuclideanSpace.proj, Fin.isValue]
      ring

/-- Under even `u_{s,2k_z}^{(2)}` and Case 1 oblique-wave parity (`û` even, `v̂` odd, `ŵ` even),
`approxThirdOrderForcing` inherits Case 1 parity: components `0, 2` are even and component `1` is
odd in `y` (`App. G`, `eq.d3`, without differentiability assumptions). -/
theorem approxThirdOrderForcing_parity_case1 (k_x k_z : ℝ) {uS2kz : ℝ → ℝ}
    {uHat vHat wHat : ℝ → ℂ} (hS : Function.Even uS2kz)
    (h1 : ObliqueParityCase1 uHat vHat wHat) (xBar z : ℝ) :
    Function.Even (fun y ↦ approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z 0) ∧
      Function.Odd (fun y ↦ approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z 1) ∧
      Function.Even (fun y ↦ approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z 2) := by
  have hdS : Function.Odd (deriv uS2kz) := odd_deriv_of_even hS
  rcases h1 with ⟨hu, hv, hw⟩
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · simp [approxThirdOrderForcing_apply, obliqueVelocityField_apply, hS y, hdS y, hu y, hv y,
      hw y]; ring
  · simp [approxThirdOrderForcing_apply, hS y, hv y]; ring
  · simp [approxThirdOrderForcing_apply, hS y, hw y]

/-- Under even `u_{s,2k_z}^{(2)}` and Case 2 oblique-wave parity (`û` odd, `v̂` even, `ŵ` odd),
`approxThirdOrderForcing` inherits Case 2 parity: components `0, 2` are odd and component `1` is
even in `y` (`App. G`, `eq.d3`, without differentiability assumptions). -/
theorem approxThirdOrderForcing_parity_case2 (k_x k_z : ℝ) {uS2kz : ℝ → ℝ}
    {uHat vHat wHat : ℝ → ℂ} (hS : Function.Even uS2kz)
    (h2 : ObliqueParityCase2 uHat vHat wHat) (xBar z : ℝ) :
    Function.Odd (fun y ↦ approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z 0) ∧
      Function.Even (fun y ↦ approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z 1) ∧
      Function.Odd (fun y ↦ approxThirdOrderForcing k_x k_z uS2kz uHat vHat wHat xBar y z 2) := by
  have hdS : Function.Odd (deriv uS2kz) := odd_deriv_of_even hS
  rcases h2 with ⟨hu, hv, hw⟩
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · simp [approxThirdOrderForcing_apply, obliqueVelocityField_apply, hS y, hdS y, hu y, hv y,
      hw y]; ring
  · simp [approxThirdOrderForcing_apply, hS y, hv y]
  · simp [approxThirdOrderForcing_apply, hS y, hw y]; ring

end ObliqueParityAndForcing

/-! ### Section 4: Section 4.1 Alignment Angle and Phase-Shift Scaling -/

section AlignmentAndPhaseShift

/-- Cosine of the alignment angle between `O(ε²)` and `O(ε⁴)` streaks in `CrossSectionL2`
(Eq. `(29)`, Sec. 4.1). -/
def streakCosTheta (u2 u4 : TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ :=
  Complex.re ⟪u2, u4⟫_ℂ / (‖u2‖ * ‖u4‖)

/-- Definitional unfolding of `streakCosTheta`. -/
theorem streakCosTheta_def (u2 u4 : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    streakCosTheta u2 u4 = Complex.re ⟪u2, u4⟫_ℂ / (‖u2‖ * ‖u4‖) := rfl

/-- Cauchy–Schwarz bound `|cos θ| ≤ 1` for `streakCosTheta` (Eq. `(29)`). -/
theorem abs_streakCosTheta_le_one (u2 u4 : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    |streakCosTheta u2 u4| ≤ 1 := by
  rw [streakCosTheta_def]
  by_cases h0 : ‖u2‖ * ‖u4‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖u2‖ * ‖u4‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact (Complex.abs_re_le_norm ⟪u2, u4⟫_ℂ).trans (norm_inner_le_norm u2 u4)

/-- Real colinearity `u₄ = α u₂` (`α ≠ 0`) forces `cos θ = +1` (in phase, `α > 0`) or
`cos θ = -1` (out of phase, `α < 0`) (`Sec. 4.1`). -/
theorem streakCosTheta_of_real_smul {u2 u4 : TauCeti.PDE.ChannelStokes.CrossSectionL2}
    (hu2 : u2 ≠ 0) {α : ℝ} (hα : α ≠ 0) (hu4 : u4 = (α : ℂ) • u2) :
    streakCosTheta u2 u4 = if 0 < α then 1 else -1 := by
  have hn2 : ‖u2‖ ≠ 0 := norm_ne_zero_iff.mpr hu2
  rw [streakCosTheta_def, hu4, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  simp only [pow_two, Complex.coe_algebraMap, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  split_ifs with hpos
  · rw [abs_of_pos hpos]; field_simp [hn2, hpos.ne']
  · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
    rw [abs_of_neg hneg]; field_simp [hn2, hneg.ne]

/-- Saturation `|cos θ| = 1` for nonzero streaks forces exact positive (`+‖u₄‖/‖u₂‖`) or negative
(`-‖u₄‖/‖u₂‖`) collinearity (`Sec. 4.1`). -/
theorem eq_smul_of_streakCosTheta_abs_eq_one
    {u2 u4 : TauCeti.PDE.ChannelStokes.CrossSectionL2} (hu2 : u2 ≠ 0) (hu4 : u4 ≠ 0) :
    (streakCosTheta u2 u4 = 1 → u4 = ((‖u4‖ / ‖u2‖ : ℝ) : ℂ) • u2) ∧
    (streakCosTheta u2 u4 = -1 → u4 = (-(‖u4‖ / ‖u2‖ : ℝ) : ℂ) • u2) := by
  have hn2 : 0 < ‖u2‖ := norm_pos_iff.mpr hu2
  have hn4 : 0 < ‖u4‖ := norm_pos_iff.mpr hu4
  have hden : 0 < ‖u2‖ * ‖u4‖ := mul_pos hn2 hn4
  have hnorm_sub : ∀ c : ℝ,
      ‖u4 - (c : ℂ) • u2‖ ^ 2 =
        ‖u4‖ ^ 2 - 2 * c * Complex.re ⟪u2, u4⟫_ℂ + c ^ 2 * ‖u2‖ ^ 2 := fun c ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, RCLike.re_to_complex, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← inner_conj_symm u2 u4,
      Complex.conj_re]
    simp only [pow_two, Complex.coe_algebraMap, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · rw [streakCosTheta_def, div_eq_one_iff_eq hden.ne'] at h1
    have hsq : ‖u4 - ((‖u4‖ / ‖u2‖ : ℝ) : ℂ) • u2‖ ^ 2 = 0 := by
      rw [hnorm_sub, h1]; field_simp [hn2.ne']; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rw [streakCosTheta_def, div_eq_iff hden.ne'] at hm1
    have hsq : ‖u4 - (-(‖u4‖ / ‖u2‖ : ℝ) : ℂ) • u2‖ ^ 2 = 0 := by
      rw [← Complex.ofReal_neg, hnorm_sub, hm1]; field_simp [hn2.ne']; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma fourierConvect_smul_left (k : ℝ × ℝ) (c : ℂ) (u₁ u₂ : ℝ → Fin 3 → ℂ) (y : ℝ) :
    fourierConvect k (fun s j ↦ c * u₁ s j) u₂ y = c • fourierConvect k u₁ u₂ y := by
  ext j
  simp only [fourierConvect_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma fourierConvect_smul_right (k : ℝ × ℝ) (c : ℂ) (u₁ u₂ : ℝ → Fin 3 → ℂ) (y : ℝ) :
    fourierConvect k u₁ (fun s j ↦ c * u₂ s j) y = c • fourierConvect k u₁ u₂ y := by
  ext j
  simp only [fourierConvect_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  fin_cases m <;> simp [fourierGrad_apply, deriv_const_mul_field] <;> ring

private lemma fourierNlCross_smul_right (k₁ k₂ : ℝ × ℝ) (c : ℂ) (u₁ u₂ : ℝ → Fin 3 → ℂ)
    (y : ℝ) :
    fourierNlCross k₁ k₂ u₁ (fun s j ↦ c * u₂ s j) y = c • fourierNlCross k₁ k₂ u₁ u₂ y := by
  ext j
  simp only [fourierNlCross_apply, fourierConvect_smul_right, fourierConvect_smul_left,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Section 4.1 phase-shift cosine identity** (`eq.u3app` → `eq.d4app`): when the third-order
modes satisfy `u₃⁺ = r e^{i φ} u₁⁺` and `u₃⁻ = r e^{-i φ} u₁⁻`, their quadratic cross-forcing
with `u₁` simplifies to `(2 r cos φ) • Ñ₂(u₁⁺, u₁⁻)` (without differentiability assumptions). -/
theorem fourierNlCross_phase_shift_cos (kx kz : ℝ) (r φ : ℂ)
    (u1Plus u1Minus u3Plus u3Minus : ℝ → Fin 3 → ℂ)
    (hp : u3Plus = fun s j ↦ r * Complex.exp (Complex.I * φ) * u1Plus s j)
    (hm : u3Minus = fun s j ↦ r * Complex.exp (-Complex.I * φ) * u1Minus s j) (y : ℝ) :
    fourierNlCross (kx, kz) (-kx, kz) u1Plus u3Minus y +
      fourierNlCross (-kx, kz) (kx, kz) u1Minus u3Plus y =
      (2 * r * Complex.cos φ) • fourierNlCross (kx, kz) (-kx, kz) u1Plus u1Minus y := by
  subst hp; subst hm
  rw [fourierNlCross_smul_right (kx, kz) (-kx, kz)
      (r * Complex.exp (-Complex.I * φ)) u1Plus u1Minus y,
    fourierNlCross_smul_right (-kx, kz) (kx, kz) (r * Complex.exp (Complex.I * φ)) u1Minus u1Plus y,
    fourierNlCross_comm (-kx, kz) (kx, kz) u1Minus u1Plus y, ← add_smul]
  have hexp_sum : Complex.exp (Complex.I * φ) + Complex.exp (-Complex.I * φ) =
      2 * Complex.cos φ := by
    have h1 := Complex.exp_mul_I φ
    have h2 := Complex.exp_mul_I (-φ)
    rw [Complex.cos_neg, Complex.sin_neg] at h2
    rw [mul_comm Complex.I φ, show -Complex.I * φ = -φ * Complex.I by ring]
    linear_combination h1 + h2
  congr 1
  calc r * Complex.exp (-Complex.I * φ) + r * Complex.exp (Complex.I * φ)
      = r * (Complex.exp (Complex.I * φ) + Complex.exp (-Complex.I * φ)) := by ring
    _ = r * (2 * Complex.cos φ) := by rw [hexp_sum]
    _ = 2 * r * Complex.cos φ := by ring

/-- Exact specialization of `fourierNlCross_phase_shift_cos` to `u₁^{±} = σ₁ ϑ^{±}` (`σ₁ ≠ 0`)
and `u₃^{±} = e^{± i φ} ϑ^{±}`, yielding the `2 cos φ / σ₁` phase-shift scaling (`eq.d4app`). -/
theorem obliqueThirdOrder_d4_phase_cosine (kx kz : ℝ) {σ₁ : ℝ} (hσ : σ₁ ≠ 0) (φ : ℝ)
    (θPlus θMinus : ℝ → Fin 3 → ℂ) (y : ℝ) :
    let u1Plus : ℝ → Fin 3 → ℂ := fun s j ↦ (σ₁ : ℂ) * θPlus s j
    let u1Minus : ℝ → Fin 3 → ℂ := fun s j ↦ (σ₁ : ℂ) * θMinus s j
    let u3Plus : ℝ → Fin 3 → ℂ := fun s j ↦ Complex.exp (Complex.I * (φ : ℂ)) * θPlus s j
    let u3Minus : ℝ → Fin 3 → ℂ := fun s j ↦ Complex.exp (-Complex.I * (φ : ℂ)) * θMinus s j
    fourierNlCross (kx, kz) (-kx, kz) u1Plus u3Minus y +
      fourierNlCross (-kx, kz) (kx, kz) u1Minus u3Plus y =
      ((2 * Real.cos φ / σ₁ : ℝ) : ℂ) • fourierNlCross (kx, kz) (-kx, kz) u1Plus u1Minus y := by
  intro u1Plus u1Minus u3Plus u3Minus
  have hσC : (σ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hp : u3Plus = fun s j ↦
      ((σ₁ : ℂ)⁻¹ * Complex.exp (Complex.I * (φ : ℂ))) * u1Plus s j := by
    ext s j; dsimp only [u3Plus, u1Plus]; field_simp [hσC]
  have hm : u3Minus = fun s j ↦
      ((σ₁ : ℂ)⁻¹ * Complex.exp (-Complex.I * (φ : ℂ))) * u1Minus s j := by
    ext s j; dsimp only [u3Minus, u1Minus]; field_simp [hσC]
  have hres := fourierNlCross_phase_shift_cos kx kz (σ₁ : ℂ)⁻¹ (φ : ℂ)
    u1Plus u1Minus u3Plus u3Minus hp hm y
  have hcos : ((2 * Real.cos φ / σ₁ : ℝ) : ℂ) = 2 * (σ₁ : ℂ)⁻¹ * Complex.cos (φ : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]; ring
  rwa [hcos]

/-- For positive principal singular value `σ₁ > 0` and non-orthogonal phase shift `cos φ ≠ 0`,
collinear `O(ε⁴)` streak amplification scaled by `2 cos φ / σ₁` has `cos θ = +1` when
`cos φ > 0` (in phase) and `cos θ = -1` when `cos φ < 0` (out of phase). -/
theorem streakCosTheta_of_phase_cosine {u2 : TauCeti.PDE.ChannelStokes.CrossSectionL2}
    (hu2 : u2 ≠ 0) {σ₁ : ℝ} (hσ : 0 < σ₁) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    streakCosTheta u2 (((2 * Real.cos φ / σ₁ : ℝ) : ℂ) • u2) =
      if 0 < Real.cos φ then 1 else -1 := by
  have hα : 2 * Real.cos φ / σ₁ ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hcos) hσ.ne'
  rw [streakCosTheta_of_real_smul hu2 hα rfl]
  have hiff : 0 < 2 * Real.cos φ / σ₁ ↔ 0 < Real.cos φ := by
    rw [div_pos_iff_of_pos_right hσ]
    constructor <;> intro h <;> linarith
  exact if_congr hiff rfl rfl

/-- **Source erratum (`eq.d4app`, Eq. `(31)`, line 1537)**: with `u₁^{±} = σ₁ ϑ^{±}`
(`eq.uhat-eps1`) and `u₃^{±} = e^{± i φ} ϑ^{±}` (`eq.u3app`), the exact quadratic cross-forcing
equals `(2 cos φ / σ₁) Ñ₂(u₁⁺, u₁⁻)` (`obliqueThirdOrder_d4_phase_cosine`), rather than the
unscaled `2 cos φ Ñ₂(u₁⁺, u₁⁻)` printed in Eq. `(31)` (`\eqref{eq.d4app}`) whenever `σ₁ ≠ 1`.
Concretely, on the non-degenerate divergence-free clamped channel profile
`(i k_z (1-y²)², 0, -i k_x (1-y²)²)` at `(k_x, k_z) = (1, 1)`, `σ₁ = 2`, `φ = 0`, and `y = 0`, the
LHS evaluates to `(0, 0, -16 i)` while the unscaled RHS evaluates to `(0, 0, -32 i)`. -/
theorem erratum_obliqueThirdOrder_d4_unscaled_fails :
    let kx : ℝ := 1
    let kz : ℝ := 1
    let σ₁ : ℝ := 2
    let φ : ℝ := 0
    let θPlus : ℝ → Fin 3 → ℂ :=
      fun y ↦ ![Complex.I * (1 - y ^ 2) ^ 2, 0, -Complex.I * (1 - y ^ 2) ^ 2]
    let θMinus : ℝ → Fin 3 → ℂ :=
      fun y ↦ ![Complex.I * (1 - y ^ 2) ^ 2, 0, Complex.I * (1 - y ^ 2) ^ 2]
    let u1Plus : ℝ → Fin 3 → ℂ := fun s j ↦ (σ₁ : ℂ) * θPlus s j
    let u1Minus : ℝ → Fin 3 → ℂ := fun s j ↦ (σ₁ : ℂ) * θMinus s j
    let u3Plus : ℝ → Fin 3 → ℂ := fun s j ↦ Complex.exp (Complex.I * (φ : ℂ)) * θPlus s j
    let u3Minus : ℝ → Fin 3 → ℂ := fun s j ↦ Complex.exp (-Complex.I * (φ : ℂ)) * θMinus s j
    (∀ y : ℝ, modeDiv (kx, kz) θPlus y = 0 ∧ modeDiv (-kx, kz) θMinus y = 0) ∧
    (∀ j : Fin 3, θPlus (-1) j = 0 ∧ θPlus 1 j = 0 ∧ θMinus (-1) j = 0 ∧ θMinus 1 j = 0) ∧
    (fourierNlCross (kx, kz) (-kx, kz) u1Plus u3Minus 0 +
        fourierNlCross (-kx, kz) (kx, kz) u1Minus u3Plus 0 ≠
      ((2 * Real.cos φ : ℝ) : ℂ) • fourierNlCross (kx, kz) (-kx, kz) u1Plus u1Minus 0) := by
  intro kx kz σ₁ φ θPlus θMinus u1Plus u1Minus u3Plus u3Minus
  refine ⟨fun y ↦ ?_, fun j ↦ ?_, fun heq ↦ ?_⟩
  · have hd0 : deriv (fun _ : ℝ ↦ (0 : ℂ)) y = 0 := by simp
    simp only [modeDiv_apply, θPlus, θMinus, kx, kz, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd0]
    push_cast
    constructor <;> ring
  · fin_cases j <;> simp [θPlus, θMinus]
  · have hphase := obliqueThirdOrder_d4_phase_cosine kx kz (σ₁ := σ₁) (by norm_num) φ
      θPlus θMinus 0
    have hcomp := congrFun (hphase.symm.trans heq) 2
    have hval1 : θPlus 0 0 = Complex.I := by simp [θPlus]
    have hval2 : θPlus 0 1 = 0 := by simp [θPlus]
    have hval3 : θPlus 0 2 = -Complex.I := by simp [θPlus]
    have hval4 : θMinus 0 0 = Complex.I := by simp [θMinus]
    have hval5 : θMinus 0 1 = 0 := by simp [θMinus]
    have hval6 : θMinus 0 2 = Complex.I := by simp [θMinus]
    simp only [Pi.smul_apply, smul_eq_mul, fourierNlCross_apply, fourierConvect_apply,
      Fin.sum_univ_three, fourierGrad_apply, u1Plus, u1Minus, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      hval1, hval2, hval3, hval4, hval5, hval6, kx, kz, σ₁, φ, Real.cos_zero] at hcomp
    ring_nf at hcomp
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [hI3] at hcomp
    norm_num at hcomp
    have him := congrArg Complex.im hcomp
    norm_num at him

end AlignmentAndPhaseShift

end Papers.arxiv_2602_09137

end
