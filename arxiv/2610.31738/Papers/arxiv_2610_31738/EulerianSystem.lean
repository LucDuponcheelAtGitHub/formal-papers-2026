module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiano Cominelli, Régis Cottereau,
   Sergey Gavrilyuk, Bruno Lombard, Fabien Petitpas, "Strongly non-linear continuous model for
   wave propagation in 2D granular media: derivation and hyperbolicity analysis",
   arXiv:2610.31738 (v2), https://arxiv.org/abs/2610.31738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2610_31738.Defs
public import Papers.arxiv_2610_31738.SpectralDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_31738.Homogenization
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Section 3 Intro, Section 4.1, Appendices A/B/D: Eulerian Continuum System

Formalization of the leading-order Eulerian equations of motion, Cauchy stress derivation,
quasi-conservative PDE equivalence, mass-deformation determinant compatibility and 2D rescaling
repair, and exact `x`- and `y`-direction flux Jacobians (including repaired `jacA37`) for
`arXiv:2610.31738v2`.

## Main declarations
- `Papers.«arxiv-2610.31738».hasDerivAt_leadingEnergy_entry`,
  `Papers.«arxiv-2610.31738».cauchyStress_eq_piola_pushforward`,
  `Papers.«arxiv-2610.31738».cauchyStress_transpose`,
  `Papers.«arxiv-2610.31738».cauchyStress_negSemidef`: Cauchy stress properties.
- `Papers.«arxiv-2610.31738».hasFDerivAt_quasiConservative_flux`,
  `Papers.«arxiv-2610.31738».quasiConservative_pde_eq_of_piola`: Eqs. (530) and (880) equivalence.
- `Papers.«arxiv-2610.31738».hasDerivAt_mass_mul_det_F_eq_zero`,
  `Papers.«arxiv-2610.31738».det_rescaling_2d_printed_eq`,
  `Papers.«arxiv-2610.31738».det_rescaling_2d_repaired`,
  `Papers.«arxiv-2610.31738».disproof_appD_det_rescaling_printed`:
  `D/Dt (ρ det F) = 0`, Appendix D 2D determinant-rescaling counterexample, and square-root repair.
- `Papers.«arxiv-2610.31738».consStateDeform`, `Papers.«arxiv-2610.31738».consFluxX`,
  `Papers.«arxiv-2610.31738».consFluxY`,
  `Papers.«arxiv-2610.31738».hasDerivAt_consFluxX_entry`,
  `Papers.«arxiv-2610.31738».hasDerivAt_consFluxX_row012_jacobianA`,
  `Papers.«arxiv-2610.31738».nonconservative_deform_x_coeff_eq_jacobianA`,
  `Papers.«arxiv-2610.31738».hasDerivAt_consFluxY_row012_jacobianB`,
  `Papers.«arxiv-2610.31738».nonconservative_deform_y_coeff_eq_jacobianB`:
  exact `x`- and `y`-direction flux Jacobians.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), Sections 3, 4.1, and
  Appendices A, B, D (lines 510–575, 870–889, 1085–1135, 1200–1206, 1323–1324).

## Formalization notes
- See `Papers/arxiv-2610.31738/README.md` (`## Formalization Notes`) for the `‖b‖^3` repair in
  `jacA37` and the Appendix D 2D square-root determinant rescaling repair.
-/

public section

namespace Papers.arxiv_2610_31738

open Asymptotics Filter
open scoped InnerProductSpace Matrix.Norms.Operator Topology

/-! ### 1. Cauchy Stress Derivation, Symmetry, and Negative Semidefiniteness -/

/-- Standard 2x2 matrix unit `E_{p q}` with `1` at `(p, q)` and `0` elsewhere. -/
def elemMat2 (p q : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = p ∧ j = q then 1 else 0

lemma elemMat2_def (p q : Fin 2) :
    elemMat2 p q = Matrix.of fun i j ↦ if i = p ∧ j = q then 1 else 0 := by rfl

@[simp]
lemma elemMat2_apply (p q i j : Fin 2) :
    elemMat2 p q i j = if i = p ∧ j = q then 1 else 0 := by rfl

private lemma matVec2_add (F G : Matrix (Fin 2) (Fin 2) ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 (F + G) a = matVec2 F a + matVec2 G a := by
  rw [vec2_ext_iff]
  simp only [PiLp.add_apply, matVec2_zero, matVec2_one, Matrix.add_apply]
  constructor <;> ring

private lemma matVec2_smul (s : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 (s • F) a = s • matVec2 F a := by
  rw [vec2_ext_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, matVec2_zero, matVec2_one, Matrix.smul_apply]
  constructor <;> ring

private lemma matVec2_elemMat2 (p J : Fin 2) (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 (elemMat2 p J) a = vec2 (if p = 0 then a J else 0) (if p = 1 then a J else 0) := by
  rw [vec2_ext_iff]
  simp only [matVec2_zero, matVec2_one, vec2_zero, vec2_one, elemMat2_apply]
  fin_cases p <;> fin_cases J <;> simp

private lemma inner_elemMat2 (u a : EuclideanSpace ℝ (Fin 2)) (p J : Fin 2) :
    ⟪u, matVec2 (elemMat2 p J) a⟫_ℝ = u p * a J := by
  rw [matVec2_elemMat2]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    vec2_zero, vec2_one]
  fin_cases p <;> simp [mul_comm]

/-- Partial derivative of `leadingEnergy` with respect to deformation entry `F_{p J}`. -/
theorem hasDerivAt_leadingEnergy_entry {m : ℕ} {kH n : ℝ} (hn : 0 < n)
    {a : Fin m → EuclideanSpace ℝ (Fin 2)} {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : ∀ i, matVec2 F (a i) ≠ 0) (hlt : ∀ i, ‖matVec2 F (a i)‖ < ‖a i‖)
    (p J : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ leadingEnergy kH n a (F + s • elemMat2 p J))
      (∑ i : Fin m, chainPotentialGrad kH n (a i) (matVec2 F (a i)) p * a i J) 0 := by
  have hfun : (fun s : ℝ ↦ leadingEnergy kH n a (F + s • elemMat2 p J)) =
      fun s ↦ ∑ i : Fin m, chainPotential kH n (a i) (matVec2 (F + s • elemMat2 p J) (a i)) := by
    ext s
    rw [leadingEnergy_def]
  rw [hfun]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have heq : (fun s : ℝ ↦ chainPotential kH n (a i) (matVec2 (F + s • elemMat2 p J) (a i))) =
      fun s : ℝ ↦ chainPotential kH n (a i)
        (matVec2 F (a i) + s • matVec2 (elemMat2 p J) (a i)) := by
    ext s
    rw [matVec2_add, matVec2_smul]
  rw [heq]
  have hline : HasDerivAt (fun s : ℝ ↦ matVec2 F (a i) + s • matVec2 (elemMat2 p J) (a i))
      (matVec2 (elemMat2 p J) (a i)) 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (matVec2 (elemMat2 p J) (a i))).const_add
      (matVec2 F (a i))
    exact hd.congr_deriv (one_smul ℝ _)
  have h0 : matVec2 F (a i) + (0 : ℝ) • matVec2 (elemMat2 p J) (a i) = matVec2 F (a i) := by
    rw [zero_smul, add_zero]
  have hfc : HasFDerivAt (chainPotential kH n (a i))
      (innerSL ℝ (chainPotentialGrad kH n (a i) (matVec2 F (a i))))
      (matVec2 F (a i) + (0 : ℝ) • matVec2 (elemMat2 p J) (a i)) := by
    rw [h0]
    exact hasFDerivAt_chainPotential hn (hb i) (hlt i)
  have hf : HasDerivAt (fun s : ℝ ↦ chainPotential kH n (a i)
        (matVec2 F (a i) + s • matVec2 (elemMat2 p J) (a i)))
        ((innerSL ℝ (chainPotentialGrad kH n (a i) (matVec2 F (a i))))
          (matVec2 (elemMat2 p J) (a i))) 0 :=
    hfc.comp_hasDerivAt (0 : ℝ) hline
  refine hf.congr_deriv ?_
  simp only [innerSL_apply_apply, inner_elemMat2]

/-- Piola pushforward identity `σ = ρ (∂e/∂F) Fᵀ`: for any matrix `d` realizing the entrywise
derivatives of `leadingEnergy`, `cauchyStress ρ kH n a F = ρ • (d * F.transpose)`. -/
theorem cauchyStress_eq_piola_pushforward {m : ℕ} {ρ kH n : ℝ} (hn : 0 < n)
    {a : Fin m → EuclideanSpace ℝ (Fin 2)} {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : ∀ i, matVec2 F (a i) ≠ 0) (hlt : ∀ i, ‖matVec2 F (a i)‖ < ‖a i‖)
    {d : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : ∀ p J : Fin 2,
      HasDerivAt (fun s : ℝ ↦ leadingEnergy kH n a (F + s • elemMat2 p J)) (d p J) 0) :
    cauchyStress ρ kH n a F = ρ • (d * F.transpose) := by
  have hd_eq : ∀ p J : Fin 2,
      d p J = ∑ i : Fin m, chainPotentialGrad kH n (a i) (matVec2 F (a i)) p * a i J :=
    fun p J ↦ (hd p J).unique (hasDerivAt_leadingEnergy_entry hn hb hlt p J)
  ext p q
  simp only [cauchyStress_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, hd_eq, Fin.sum_univ_two, chainPotentialGrad_apply]
  have hq : q = 0 ∨ q = 1 := by fin_cases q <;> simp
  have hr : ∀ i : Fin m,
      matVec2 F (a i) q = F q 0 * a i 0 + F q 1 * a i 1 := by
    intro i
    rcases hq with rfl | rfl
    · exact matVec2_zero F (a i)
    · exact matVec2_one F (a i)
  simp_rw [hr]
  rw [Finset.mul_sum]
  calc
    ∑ i : Fin m, -kH * ρ * ((compression (a i) (matVec2 F (a i)) ^ n / ‖matVec2 F (a i)‖) *
        (matVec2 F (a i) p * (F q 0 * a i 0 + F q 1 * a i 1)))
      = ρ * ((∑ i : Fin m, -kH * compression (a i) (matVec2 F (a i)) ^ n / ‖matVec2 F (a i)‖ *
          matVec2 F (a i) p * a i 0) * F q 0 +
          (∑ i : Fin m, -kH * compression (a i) (matVec2 F (a i)) ^ n / ‖matVec2 F (a i)‖ *
          matVec2 F (a i) p * a i 1) * F q 1) := by
        simp only [Finset.sum_mul]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Symmetry of the Cauchy stress tensor `σᵀ = σ`. -/
theorem cauchyStress_transpose {m : ℕ} (ρ kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (cauchyStress ρ kH n a F).transpose = cauchyStress ρ kH n a F := by
  ext p q
  simp only [Matrix.transpose_apply, cauchyStress_apply]
  refine congr_arg (-kH * ρ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- Denominator-layout variant `σ = ρ (F * dᵀ)` deduced from symmetry of `cauchyStress`. -/
theorem cauchyStress_eq_piola_pushforward_transpose {m : ℕ} {ρ kH n : ℝ} (hn : 0 < n)
    {a : Fin m → EuclideanSpace ℝ (Fin 2)} {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : ∀ i, matVec2 F (a i) ≠ 0) (hlt : ∀ i, ‖matVec2 F (a i)‖ < ‖a i‖)
    {d : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : ∀ p J : Fin 2,
      HasDerivAt (fun s : ℝ ↦ leadingEnergy kH n a (F + s • elemMat2 p J)) (d p J) 0) :
    cauchyStress ρ kH n a F = ρ • (F * d.transpose) := by
  have h1 := cauchyStress_eq_piola_pushforward (ρ := ρ) hn hb hlt hd
  have hsym := cauchyStress_transpose ρ kH n a F
  rw [← hsym, h1, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The Cauchy stress tensor is negative semidefinite (sum of uniaxial compressions). -/
theorem cauchyStress_negSemidef {m : ℕ} {ρ kH n : ℝ} (hρ : 0 ≤ ρ) (hkH : 0 ≤ kH)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪Matrix.toEuclideanLin (cauchyStress ρ kH n a F) w, w⟫_ℝ ≤ 0 := by
  have hexp : ⟪Matrix.toEuclideanLin (cauchyStress ρ kH n a F) w, w⟫_ℝ =
      -(kH * ρ * ∑ i : Fin m,
        let b := matVec2 F (a i)
        (compression (a i) b) ^ n / ‖b‖ * (b 0 * w 0 + b 1 * w 1) ^ 2) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, cauchyStress_apply, RCLike.inner_apply, conj_trivial]
    simp only [mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp]
  have hsum : 0 ≤ ∑ i : Fin m,
      let b := matVec2 F (a i)
      (compression (a i) b) ^ n / ‖b‖ * (b 0 * w 0 + b 1 * w 1) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hc : 0 ≤ compression (a i) (matVec2 F (a i)) := by
      rw [compression_def]
      exact le_max_right _ _
    positivity
  have hprod : 0 ≤ kH * ρ * ∑ i : Fin m,
      let b := matVec2 F (a i)
      (compression (a i) b) ^ n / ‖b‖ * (b 0 * w 0 + b 1 * w 1) ^ 2 := by positivity
  linarith

/-! ### 2. Quasi-Conservative PDE Equivalence (Eqs. 530 and 880) -/

/-- Exact product-rule equivalence between the quasi-conservative deformation flux divergence
`∇·(ρ F ⊗ v - ρ v ⊗ Fᵀ)` of Eq. (880) and the non-conservative operator of Eq. (530) plus
`-v ⊗ ∇·(ρ Fᵀ)`, proved via genuine 2D Fréchet derivatives. -/
theorem hasFDerivAt_quasiConservative_flux
    {ρ : ℝ × ℝ → ℝ} {v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {F : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {dρ : ℝ × ℝ →L[ℝ] ℝ} {dv : Fin 2 → (ℝ × ℝ →L[ℝ] ℝ)}
    {dF : Fin 2 → Fin 2 → (ℝ × ℝ →L[ℝ] ℝ)} {x : ℝ × ℝ}
    (hρ : HasFDerivAt ρ dρ x)
    (hv : ∀ k : Fin 2, HasFDerivAt (fun p ↦ v p k) (dv k) x)
    (hF : ∀ i J : Fin 2, HasFDerivAt (fun p ↦ F p i J) (dF i J) x)
    (i J : Fin 2) :
    ∃ (dFluxX dFluxY : ℝ × ℝ →L[ℝ] ℝ),
      HasFDerivAt (fun p ↦ ρ p * F p i J * v p 0 - ρ p * v p i * F p 0 J) dFluxX x ∧
      HasFDerivAt (fun p ↦ ρ p * F p i J * v p 1 - ρ p * v p i * F p 1 J) dFluxY x ∧
      (let dρF : Fin 2 → Fin 2 → (ℝ × ℝ →L[ℝ] ℝ) := fun r c ↦
          F x r c • dρ + ρ x • dF r c;
        dFluxX (1, 0) + dFluxY (0, 1) +
          v x i * (dρF 0 J (1, 0) + dρF 1 J (0, 1)) =
        v x 0 * dρF i J (1, 0) + v x 1 * dρF i J (0, 1) +
          ρ x * ((dv 0 (1, 0) + dv 1 (0, 1)) * F x i J -
            dv i (1, 0) * F x 0 J - dv i (0, 1) * F x 1 J)) := by
  have hρF : ∀ r c : Fin 2,
      HasFDerivAt (fun p ↦ ρ p * F p r c) (ρ x • dF r c + F x r c • dρ) x :=
    fun r c ↦ hρ.mul (hF r c)
  have hx_fderiv : HasFDerivAt
      (fun p ↦ ρ p * F p i J * v p 0 - ρ p * v p i * F p 0 J)
      (((ρ x * F x i J) • dv 0 + v x 0 • (ρ x • dF i J + F x i J • dρ)) -
        ((ρ x * F x 0 J) • dv i + v x i • (ρ x • dF 0 J + F x 0 J • dρ))) x := by
    have hsub := ((hρF i J).mul (hv 0)).sub ((hρF 0 J).mul (hv i))
    have heq : (((fun p ↦ ρ p * F p i J) * fun p ↦ v p 0) -
          (fun p ↦ ρ p * F p 0 J) * fun p ↦ v p i) =
        fun p ↦ ρ p * F p i J * v p 0 - ρ p * v p i * F p 0 J := by
      ext p
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    rwa [heq] at hsub
  have hy_fderiv : HasFDerivAt
      (fun p ↦ ρ p * F p i J * v p 1 - ρ p * v p i * F p 1 J)
      (((ρ x * F x i J) • dv 1 + v x 1 • (ρ x • dF i J + F x i J • dρ)) -
        ((ρ x * F x 1 J) • dv i + v x i • (ρ x • dF 1 J + F x 1 J • dρ))) x := by
    have hsub := ((hρF i J).mul (hv 1)).sub ((hρF 1 J).mul (hv i))
    have heq : (((fun p ↦ ρ p * F p i J) * fun p ↦ v p 1) -
          (fun p ↦ ρ p * F p 1 J) * fun p ↦ v p i) =
        fun p ↦ ρ p * F p i J * v p 1 - ρ p * v p i * F p 1 J := by
      ext p
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    rwa [heq] at hsub
  refine ⟨_, _, hx_fderiv, hy_fderiv, ?_⟩
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- When Piola's constraint `∇·(ρ Fᵀ) = 0` holds, the quasi-conservative flux divergence of
Eq. (880) equals the non-conservative advection/stretching term of Eq. (530). -/
theorem quasiConservative_pde_eq_of_piola
    {ρ : ℝ × ℝ → ℝ} {v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {F : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {dρ : ℝ × ℝ →L[ℝ] ℝ} {dv : Fin 2 → (ℝ × ℝ →L[ℝ] ℝ)}
    {dF : Fin 2 → Fin 2 → (ℝ × ℝ →L[ℝ] ℝ)} {x : ℝ × ℝ}
    (hρ : HasFDerivAt ρ dρ x)
    (hv : ∀ k : Fin 2, HasFDerivAt (fun p ↦ v p k) (dv k) x)
    (hF : ∀ i J : Fin 2, HasFDerivAt (fun p ↦ F p i J) (dF i J) x)
    (i J : Fin 2)
    (hpiola : (F x 0 J * dρ (1, 0) + ρ x * dF 0 J (1, 0)) +
      (F x 1 J * dρ (0, 1) + ρ x * dF 1 J (0, 1)) = 0)
    {dFluxX dFluxY : ℝ × ℝ →L[ℝ] ℝ}
    (hdX : HasFDerivAt (fun p ↦ ρ p * F p i J * v p 0 - ρ p * v p i * F p 0 J) dFluxX x)
    (hdY : HasFDerivAt (fun p ↦ ρ p * F p i J * v p 1 - ρ p * v p i * F p 1 J) dFluxY x) :
    dFluxX (1, 0) + dFluxY (0, 1) =
      v x 0 * (F x i J * dρ (1, 0) + ρ x * dF i J (1, 0)) +
      v x 1 * (F x i J * dρ (0, 1) + ρ x * dF i J (0, 1)) +
      ρ x * ((dv 0 (1, 0) + dv 1 (0, 1)) * F x i J -
        dv i (1, 0) * F x 0 J - dv i (0, 1) * F x 1 J) := by
  obtain ⟨dX', dY', hdX', hdY', hid⟩ := hasFDerivAt_quasiConservative_flux hρ hv hF i J
  rw [hdX.unique hdX', hdY.unique hdY']
  dsimp only at hid
  simp only [add_apply, smul_apply, smul_eq_mul] at hid
  rw [hpiola, mul_zero, add_zero] at hid
  exact hid

/-! ### 3. Mass-Deformation Determinant Compatibility (Appendix D, line 1323) -/

/-- Compatibility `D/Dt (ρ det F) = 0` along a trajectory via `Matrix.hasFDerivAt_det`. -/
theorem hasDerivAt_mass_mul_det_F_eq_zero
    {ρ divV : ℝ → ℝ} {F gradV : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t₀ : ℝ}
    (hρ : HasDerivAt ρ (-ρ t₀ * divV t₀) t₀)
    (hF : HasDerivAt F (gradV t₀ * F t₀) t₀)
    (hdiv : (gradV t₀).trace = divV t₀)
    (hU : IsUnit (F t₀).det) :
    HasDerivAt (fun t ↦ ρ t * (F t).det) 0 t₀ := by
  have hdet_comp : HasDerivAt (fun t ↦ (F t).det)
      ((F t₀).det * ((F t₀)⁻¹ * (gradV t₀ * F t₀)).trace) t₀ := by
    have hcomp : HasDerivAt (fun t ↦ (F t).det) _ t₀ :=
      (Matrix.hasFDerivAt_det hU).comp_hasDerivAt t₀ hF
    refine hcomp.congr_deriv ?_
    simp only [smul_apply, smul_eq_mul]
    rfl
  have htrace : ((F t₀)⁻¹ * (gradV t₀ * F t₀)).trace = divV t₀ := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv (F t₀) hU,
      Matrix.mul_one, hdiv]
  rw [htrace] at hdet_comp
  have hprod := hρ.mul hdet_comp
  have hzero : (-ρ t₀ * divV t₀) * (F t₀).det + ρ t₀ * ((F t₀).det * divV t₀) = 0 := by ring
  rwa [hzero] at hprod

/-- Printed Appendix D rescaling `F ↦ (ρ₀ / (ρ * det F)) • F` yields
`ρ * det F_printed = ρ₀² / (ρ * det F)` because `det (c • F) = c² * det F` in 2D
(`main_text.tex:1323-1324`). -/
theorem det_rescaling_2d_printed_eq {ρ₀ ρ : ℝ} {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hρ : ρ ≠ 0) (hF : F.det ≠ 0) :
    let F_printed := (ρ₀ / (ρ * F.det)) • F
    ρ * F_printed.det = ρ₀ ^ 2 / (ρ * F.det) := by
  dsimp only
  rw [Matrix.det_smul, Fintype.card_fin]
  field_simp

/-- Repaired 2D determinant rescaling `F ↦ √(ρ₀ / (ρ * det F)) • F` enforces
`ρ * det F' = ρ₀` (`main_text.tex:1323-1324`). -/
theorem det_rescaling_2d_repaired {ρ₀ ρ : ℝ} {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (hF : 0 < F.det) :
    let F' := Real.sqrt (ρ₀ / (ρ * F.det)) • F
    ρ * F'.det = ρ₀ := by
  dsimp only
  rw [Matrix.det_smul, Fintype.card_fin]
  have hnonneg : 0 ≤ ρ₀ / (ρ * F.det) := by positivity
  rw [Real.sq_sqrt hnonneg]
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hF_ne : F.det ≠ 0 := hF.ne'
  field_simp

/-- Counterexample disproof of the printed Appendix D 2D determinant-rescaling formula
`F ↦ (ρ₀ / (ρ * det F)) • F` (`main_text.tex:1323-1324`), which fails whenever
`ρ * det F ≠ ρ₀`. -/
theorem disproof_appD_det_rescaling_printed :
    ∃ (ρ₀ ρ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ),
      0 < ρ₀ ∧ 0 < ρ ∧ 0 < F.det ∧ ρ * F.det ≠ ρ₀ ∧
      let F_printed := (ρ₀ / (ρ * F.det)) • F
      ρ * F_printed.det ≠ ρ₀ := by
  refine ⟨1, 2, 1, by norm_num, by norm_num, by simp, by norm_num, ?_⟩
  dsimp only
  rw [det_rescaling_2d_printed_eq (by norm_num) (by simp)]
  norm_num

/-! ### 4. Exact Flux Jacobian Derivation (Appendix A & B) -/

/-- Deformation gradient `F` reconstructed from conservative state `U = (ρ, ρv₁, ρv₂, ρF)`. -/
noncomputable def consStateDeform (U : Fin 7 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![U 3 / U 0, U 4 / U 0; U 5 / U 0, U 6 / U 0]

lemma consStateDeform_def (U : Fin 7 → ℝ) :
    consStateDeform U = !![U 3 / U 0, U 4 / U 0; U 5 / U 0, U 6 / U 0] := by rfl

@[simp]
lemma consStateDeform_apply (U : Fin 7 → ℝ) (r c : Fin 2) :
    consStateDeform U r c =
      (match r, c with
        | 0, 0 => U 3 / U 0
        | 0, 1 => U 4 / U 0
        | 1, 0 => U 5 / U 0
        | 1, 1 => U 6 / U 0) := by
  rw [consStateDeform_def]
  fin_cases r <;> fin_cases c <;> simp

/-- Conservative `x`-flux vector `F_x(U)` of the quasi-conservative system Eq. (880). -/
noncomputable def consFluxX (kH n : ℝ) {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ) : Fin 7 → ℝ
  | 0 => U 1
  | 1 => U 1 ^ 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 0 0
  | 2 => U 1 * U 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 1 0
  | 3 => 0
  | 4 => 0
  | 5 => (U 5 * U 1 - U 2 * U 3) / U 0
  | 6 => (U 6 * U 1 - U 2 * U 4) / U 0

lemma consFluxX_def (kH n : ℝ) {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (U : Fin 7 → ℝ) (r : Fin 7) :
    consFluxX kH n a U r = match r with
      | 0 => U 1
      | 1 => U 1 ^ 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 0 0
      | 2 => U 1 * U 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 1 0
      | 3 => 0
      | 4 => 0
      | 5 => (U 5 * U 1 - U 2 * U 3) / U 0
      | 6 => (U 6 * U 1 - U 2 * U 4) / U 0 := by
  fin_cases r <;> rfl

/-- Conservative `y`-flux vector `F_y(U)` of the quasi-conservative system Eq. (880). -/
noncomputable def consFluxY (kH n : ℝ) {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ) : Fin 7 → ℝ
  | 0 => U 2
  | 1 => U 1 * U 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 0 1
  | 2 => U 2 ^ 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 1 1
  | 3 => (U 3 * U 2 - U 1 * U 5) / U 0
  | 4 => (U 4 * U 2 - U 1 * U 6) / U 0
  | 5 => 0
  | 6 => 0

lemma consFluxY_def (kH n : ℝ) {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (U : Fin 7 → ℝ) (r : Fin 7) :
    consFluxY kH n a U r = match r with
      | 0 => U 2
      | 1 => U 1 * U 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 0 1
      | 2 => U 2 ^ 2 / U 0 - cauchyStress (U 0) kH n a (consStateDeform U) 1 1
      | 3 => (U 3 * U 2 - U 1 * U 5) / U 0
      | 4 => (U 4 * U 2 - U 1 * U 6) / U 0
      | 5 => 0
      | 6 => 0 := by
  fin_cases r <;> rfl

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vec2 (f s) (g s)) (vec2 f' g') t := by
  have heq : (fun s ↦ vec2 (f s) (g s)) =
      fun s ↦ f s • vec2 1 0 + g s • vec2 0 1 := by
    ext s i
    fin_cases i <;> simp
  have hval : vec2 f' g' = f' • vec2 1 0 + g' • vec2 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [heq, hval]
  exact (hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1))

private lemma hasDerivAt_state_coord (U : Fin 7 → ℝ) (k j : Fin 7) :
    HasDerivAt (fun s : ℝ ↦ (U + s • fun m : Fin 7 ↦ if m = k then (1 : ℝ) else 0) j)
      (if j = k then 1 else 0) 0 := by
  have heq : (fun s : ℝ ↦ (U + s • fun m : Fin 7 ↦ if m = k then (1 : ℝ) else 0) j) =
      fun s : ℝ ↦ U j + s * (if j = k then 1 else 0) := by
    ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  have hd := ((hasDerivAt_id (0 : ℝ)).mul_const (if j = k then (1 : ℝ) else 0)).const_add (U j)
  exact hd.congr_deriv (one_mul _)

private lemma state_line_zero (U e : Fin 7 → ℝ) :
    U + (0 : ℝ) • e = U := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]

private lemma matVec2_consStateDeform (U : Fin 7 → ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 (consStateDeform U) a =
      vec2 ((U 3 * a 0 + U 4 * a 1) / U 0) ((U 5 * a 0 + U 6 * a 1) / U 0) := by
  rw [vec2_ext_iff]
  simp only [matVec2_zero, matVec2_one, consStateDeform_apply, vec2_zero, vec2_one]
  constructor <;> ring

private lemma norm_sq_vec2 (b : EuclideanSpace ℝ (Fin 2)) :
    b 0 ^ 2 + b 1 ^ 2 = ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]

private lemma hasDerivAt_stressTerm_clean {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ)
    (hρ : U 0 ≠ 0)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0)
    (hlt : ∀ i, ‖matVec2 (consStateDeform U) (a i)‖ < ‖a i‖)
    (p q : Fin 2) (k : Fin 7) :
    HasDerivAt
      (fun s : ℝ ↦ -cauchyStress ((U + s • fun j ↦ if j = k then (1 : ℝ) else 0) 0) kH n a
        (consStateDeform (U + s • fun j ↦ if j = k then (1 : ℝ) else 0)) p q)
      (let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
       kH * ∑ i : Fin m,
         let b := matVec2 (consStateDeform U) (a i)
         let ξ := compression (a i) b
         let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
         let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
         let dp := if p = 0 then d0 else d1
         let dq := if q = 0 then d0 else d1
         let bd := b 0 * d0 + b 1 * d1
         ξ ^ (n - 1) / ‖b‖ ^ 3 *
           (e 0 * ξ * ‖b‖ ^ 2 * (b p * b q) - n * ‖b‖ * bd * (b p * b q) -
             ξ * bd * (b p * b q) + ξ * ‖b‖ ^ 2 * (dp * b q + b p * dq))) 0 := by
  let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
  let u : ℝ → Fin 7 → ℝ := fun s ↦ U + s • e
  have hu : ∀ j, HasDerivAt (fun s ↦ u s j) (e j) 0 := fun j ↦ hasDerivAt_state_coord U k j
  have hu0 : u 0 = U := state_line_zero U e
  have hfun : (fun s : ℝ ↦ -cauchyStress (u s 0) kH n a (consStateDeform (u s)) p q) =
      fun s ↦ ∑ i : Fin m,
        let b := matVec2 (consStateDeform (u s)) (a i)
        (kH * u s 0) * ((compression (a i) b ^ n * ‖b‖⁻¹) * (b p * b q)) := by
    ext s
    simp only [cauchyStress_apply]
    have hneg : ∀ x y z : ℝ, -(-x * y * z) = x * y * z := fun x y z ↦ by ring
    rw [hneg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun]
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ i : Fin m,
        let b := matVec2 (consStateDeform (u s)) (a i)
        (kH * u s 0) * ((compression (a i) b ^ n * ‖b‖⁻¹) * (b p * b q)))
      (∑ i : Fin m,
        let b := matVec2 (consStateDeform U) (a i)
        let ξ := compression (a i) b
        let db0 := ((e 3 * a i 0 + e 4 * a i 1) * U 0 - (U 3 * a i 0 + U 4 * a i 1) * e 0) /
          U 0 ^ 2
        let db1 := ((e 5 * a i 0 + e 6 * a i 1) * U 0 - (U 5 * a i 0 + U 6 * a i 1) * e 0) /
          U 0 ^ 2
        let dnorm := (b 0 * db0 + b 1 * db1) / ‖b‖
        let dbp := if p = 0 then db0 else db1
        let dbq := if q = 0 then db0 else db1
        (kH * e 0) * (ξ ^ n * ‖b‖⁻¹ * (b p * b q)) +
          (kH * U 0) * (((-n * ξ ^ (n - 1) * dnorm) * ‖b‖⁻¹ +
            ξ ^ n * (-dnorm / ‖b‖ ^ 2)) * (b p * b q) +
            ξ ^ n * ‖b‖⁻¹ * (dbp * b q + b p * dbq))) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    let num0 : ℝ → ℝ := fun s ↦ u s 3 * a i 0 + u s 4 * a i 1
    let num1 : ℝ → ℝ := fun s ↦ u s 5 * a i 0 + u s 6 * a i 1
    have hnum0 : HasDerivAt num0 (e 3 * a i 0 + e 4 * a i 1) 0 :=
      ((hu 3).mul_const (a i 0)).add ((hu 4).mul_const (a i 1))
    have hnum1 : HasDerivAt num1 (e 5 * a i 0 + e 6 * a i 1) 0 :=
      ((hu 5).mul_const (a i 0)).add ((hu 6).mul_const (a i 1))
    have hb0 : HasDerivAt (fun s ↦ num0 s / u s 0)
        (((e 3 * a i 0 + e 4 * a i 1) * U 0 - (U 3 * a i 0 + U 4 * a i 1) * e 0) / U 0 ^ 2) 0 := by
      have hd := hnum0.div (hu 0) (by rw [hu0]; exact hρ)
      convert hd using 1
      dsimp only [num0]
      rw [hu0]
    have hb1 : HasDerivAt (fun s ↦ num1 s / u s 0)
        (((e 5 * a i 0 + e 6 * a i 1) * U 0 - (U 5 * a i 0 + U 6 * a i 1) * e 0) / U 0 ^ 2) 0 := by
      have hd := hnum1.div (hu 0) (by rw [hu0]; exact hρ)
      convert hd using 1
      dsimp only [num1]
      rw [hu0]
    have hbs : HasDerivAt (fun s ↦ matVec2 (consStateDeform (u s)) (a i))
        (vec2
          (((e 3 * a i 0 + e 4 * a i 1) * U 0 - (U 3 * a i 0 + U 4 * a i 1) * e 0) / U 0 ^ 2)
          (((e 5 * a i 0 + e 6 * a i 1) * U 0 - (U 5 * a i 0 + U 6 * a i 1) * e 0) / U 0 ^ 2))
        0 := by
      have hvec := hasDerivAt_vec2 hb0 hb1
      have heq : (fun s ↦ vec2 (num0 s / u s 0) (num1 s / u s 0)) =
          fun s ↦ matVec2 (consStateDeform (u s)) (a i) := by
        ext s j
        rw [matVec2_consStateDeform]
      rwa [heq] at hvec
    let b := matVec2 (consStateDeform U) (a i)
    let db0 := ((e 3 * a i 0 + e 4 * a i 1) * U 0 - (U 3 * a i 0 + U 4 * a i 1) * e 0) /
      U 0 ^ 2
    let db1 := ((e 5 * a i 0 + e 6 * a i 1) * U 0 - (U 5 * a i 0 + U 6 * a i 1) * e 0) /
      U 0 ^ 2
    have hb_norm : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hξ_pos : 0 < ‖a i‖ - ‖b‖ := sub_pos.mpr (hlt i)
    have hnorm : HasDerivAt (fun s ↦ ‖matVec2 (consStateDeform (u s)) (a i)‖)
        ((b 0 * db0 + b 1 * db1) / ‖b‖) 0 := by
      have hb' : matVec2 (consStateDeform (u 0)) (a i) ≠ 0 := by rw [hu0]; exact hb i
      have hf : HasDerivAt (fun s ↦ ‖matVec2 (consStateDeform (u s)) (a i)‖) _ 0 :=
        (TauCeti.hasFDerivAt_norm_of_ne hb').comp_hasDerivAt (0 : ℝ) hbs
      refine hf.congr_deriv ?_
      dsimp only [b]
      rw [hu0]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, vec2_zero, vec2_one]
      ring
    have hrpow_aux : HasDerivAt (fun s ↦ (‖a i‖ - ‖matVec2 (consStateDeform (u s)) (a i)‖) ^ n)
        (n * (‖a i‖ - ‖b‖) ^ (n - 1) * -((b 0 * db0 + b 1 * db1) / ‖b‖)) 0 := by
      have hsub := hnorm.const_sub ‖a i‖
      have hne : ‖a i‖ - ‖matVec2 (consStateDeform (u 0)) (a i)‖ ≠ 0 := by
        rw [hu0]; exact hξ_pos.ne'
      refine (hsub.rpow_const (p := n) (Or.inl hne)).congr_deriv ?_
      rw [hu0]
      ring
    have hev_comp : (fun s ↦ compression (a i) (matVec2 (consStateDeform (u s)) (a i)) ^ n) =ᶠ[𝓝 0]
        fun s ↦ (‖a i‖ - ‖matVec2 (consStateDeform (u s)) (a i)‖) ^ n := by
      have hcont : ContinuousAt (fun s ↦ ‖matVec2 (consStateDeform (u s)) (a i)‖) 0 :=
        hnorm.continuousAt
      have hlt0 : ‖matVec2 (consStateDeform (u 0)) (a i)‖ < ‖a i‖ := by rw [hu0]; exact hlt i
      filter_upwards [hcont.eventually_lt tendsto_const_nhds hlt0] with s hs
      rw [compression_def, max_eq_left (sub_nonneg.mpr hs.le)]
    have hrpow : HasDerivAt
        (fun s ↦ compression (a i) (matVec2 (consStateDeform (u s)) (a i)) ^ n)
        (-n * compression (a i) b ^ (n - 1) * ((b 0 * db0 + b 1 * db1) / ‖b‖)) 0 := by
      have hc := hrpow_aux.congr_of_eventuallyEq hev_comp
      convert hc using 1
      rw [compression_def, max_eq_left hξ_pos.le]
      ring
    have hinv : HasDerivAt (fun s ↦ ‖matVec2 (consStateDeform (u s)) (a i)‖⁻¹)
        (-((b 0 * db0 + b 1 * db1) / ‖b‖) / ‖b‖ ^ 2) 0 := by
      have hb_norm0 : ‖matVec2 (consStateDeform (u 0)) (a i)‖ ≠ 0 := by rw [hu0]; exact hb_norm
      convert hnorm.inv hb_norm0 using 1
      dsimp only [b]
      rw [hu0]
    have hbcoord : ∀ r : Fin 2,
        HasDerivAt (fun s ↦ matVec2 (consStateDeform (u s)) (a i) r)
          (if r = 0 then db0 else db1) 0 := by
      intro r
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases hr with rfl | rfl
      · simp only [↓reduceIte]
        convert hb0 using 1; ext s; rw [matVec2_consStateDeform, vec2_zero]
      · simp only [one_ne_zero, ↓reduceIte]
        convert hb1 using 1; ext s; rw [matVec2_consStateDeform, vec2_one]
    have hmul_b : HasDerivAt
        (fun s ↦ matVec2 (consStateDeform (u s)) (a i) p *
          matVec2 (consStateDeform (u s)) (a i) q)
        ((if p = 0 then db0 else db1) * b q + b p * (if q = 0 then db0 else db1)) 0 := by
      convert (hbcoord p).mul (hbcoord q) using 1
      dsimp only [b]
      simp only [hu0]
    have hmul_pow : HasDerivAt
        (fun s ↦ compression (a i) (matVec2 (consStateDeform (u s)) (a i)) ^ n *
          ‖matVec2 (consStateDeform (u s)) (a i)‖⁻¹)
        ((-n * compression (a i) b ^ (n - 1) * ((b 0 * db0 + b 1 * db1) / ‖b‖)) * ‖b‖⁻¹ +
          compression (a i) b ^ n * (-((b 0 * db0 + b 1 * db1) / ‖b‖) / ‖b‖ ^ 2)) 0 := by
      convert hrpow.mul hinv using 1
      dsimp only [b]
      simp only [hu0]
    have hfull := ((hu 0).const_mul kH).mul (hmul_pow.mul hmul_b)
    convert hfull using 1
    simp only [Pi.mul_apply, hu0]
    ring
  convert hsum_deriv using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b := matVec2 (consStateDeform U) (a i)
  let ξ := compression (a i) b
  have hb_norm : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
  have hξ_pos : 0 < ξ := by
    dsimp only [ξ]
    rw [compression_def, max_eq_left (sub_nonneg.mpr (hlt i).le)]
    exact sub_pos.mpr (hlt i)
  have hξ_pow : compression (a i) b ^ n = compression (a i) b ^ (n - 1) * compression (a i) b := by
    calc
      ξ ^ n = ξ ^ ((n - 1) + 1) := by ring_nf
      _ = ξ ^ (n - 1) * ξ ^ (1 : ℝ) := Real.rpow_add hξ_pos (n - 1) 1
      _ = ξ ^ (n - 1) * ξ := by rw [Real.rpow_one]
  have hb0_eq : U 3 * a i 0 + U 4 * a i 1 = b 0 * U 0 := by
    change U 3 * a i 0 + U 4 * a i 1 = matVec2 (consStateDeform U) (a i) 0 * U 0
    rw [matVec2_consStateDeform, vec2_zero, div_mul_cancel₀ _ hρ]
  have hb1_eq : U 5 * a i 0 + U 6 * a i 1 = b 1 * U 0 := by
    change U 5 * a i 0 + U 6 * a i 1 = matVec2 (consStateDeform U) (a i) 1 * U 0
    rw [matVec2_consStateDeform, vec2_one, div_mul_cancel₀ _ hρ]
  have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
  have hq : q = 0 ∨ q = 1 := by fin_cases q <;> simp
  dsimp only [b, ξ, e]
  rw [hb0_eq, hb1_eq, hξ_pow]
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    (simp only [Fin.reduceEq, ↓reduceIte]; field_simp; ring)

private lemma fin7_eq_cases (k : Fin 7) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  fin_cases k <;> simp

private lemma stressTerm_k1_or_k2 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ) (p q : Fin 2)
    {k : Fin 7} (hk : k = 1 ∨ k = 2) :
    (let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
     kH * ∑ i : Fin m,
       let b := matVec2 (consStateDeform U) (a i)
       let ξ := compression (a i) b
       let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
       let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
       let dp := if p = 0 then d0 else d1
       let dq := if q = 0 then d0 else d1
       let bd := b 0 * d0 + b 1 * d1
       ξ ^ (n - 1) / ‖b‖ ^ 3 *
         (e 0 * ξ * ‖b‖ ^ 2 * (b p * b q) - n * ‖b‖ * bd * (b p * b q) -
           ξ * bd * (b p * b q) + ξ * ‖b‖ ^ 2 * (dp * b q + b p * dq))) = 0 := by
  rcases hk with rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, sub_zero, ite_self, mul_zero,
      Finset.sum_const_zero]

private lemma stressTerm_k0_diag {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0) (p : Fin 2) :
    (let e : Fin 7 → ℝ := fun j ↦ if j = (0 : Fin 7) then 1 else 0
     kH * ∑ i : Fin m,
       let b := matVec2 (consStateDeform U) (a i)
       let ξ := compression (a i) b
       let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
       let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
       let dp := if p = 0 then d0 else d1
       let bd := b 0 * d0 + b 1 * d1
       ξ ^ (n - 1) / ‖b‖ ^ 3 *
         (e 0 * ξ * ‖b‖ ^ 2 * (b p * b p) - n * ‖b‖ * bd * (b p * b p) -
           ξ * bd * (b p * b p) + ξ * ‖b‖ ^ 2 * (dp * b p + b p * dp))) =
    kH * ∑ i : Fin m,
      let b := matVec2 (consStateDeform U) (a i)
      n * b p ^ 2 * compression (a i) b ^ (n - 1) := by
  have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
  rcases hp with rfl | rfl <;>
    (refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
     have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
     have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
     have hn3 : ‖matVec2 (consStateDeform U) (a i)‖ ^ 3 =
         ‖matVec2 (consStateDeform U) (a i)‖ ^ 2 * ‖matVec2 (consStateDeform U) (a i)‖ := by ring
     simp only [↓reduceIte, Fin.reduceEq, one_ne_zero, zero_mul, add_zero, one_mul, zero_sub,
       mul_one, ← hn]
     field_simp
     simp only [hn3, ← hn]
     ring)

private lemma stressTerm_match_row1 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0)
    (k : Fin 7) :
    (let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
     kH * ∑ i : Fin m,
       let b := matVec2 (consStateDeform U) (a i)
       let ξ := compression (a i) b
       let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
       let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
       let bd := b 0 * d0 + b 1 * d1
       ξ ^ (n - 1) / ‖b‖ ^ 3 *
         (e 0 * ξ * ‖b‖ ^ 2 * (b 0 * b 0) - n * ‖b‖ * bd * (b 0 * b 0) -
           ξ * bd * (b 0 * b 0) + ξ * ‖b‖ ^ 2 * (d0 * b 0 + b 0 * d0))) =
    match k with
      | 0 => kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 (consStateDeform U) (a i))
      | 1 => 0
      | 2 => 0
      | 3 => jacA24 kH n a (consStateDeform U)
      | 4 => jacA25 kH n a (consStateDeform U)
      | 5 => jacA26 kH n a (consStateDeform U)
      | 6 => jacA27 kH n a (consStateDeform U) := by
  rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · simpa only [stiffnessParallel_def, ↓reduceIte] using stressTerm_k0_diag kH n a U hb 0
  · exact stressTerm_k1_or_k2 kH n a U 0 0 (Or.inl rfl)
  · exact stressTerm_k1_or_k2 kH n a U 0 0 (Or.inr rfl)
  · rw [jacA24_def]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, one_mul]
    field_simp
    rw [← hn]
    ring
  · rw [jacA25_def]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add]
    field_simp
    rw [← hn]
    ring
  · rw [jacA26_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, one_mul]
    field_simp; ring
  · rw [jacA27_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add]
    field_simp; ring

private lemma stressTerm_match_row2 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0)
    (k : Fin 7) :
    (let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
     kH * ∑ i : Fin m,
       let b := matVec2 (consStateDeform U) (a i)
       let ξ := compression (a i) b
       let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
       let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
       let bd := b 0 * d0 + b 1 * d1
       ξ ^ (n - 1) / ‖b‖ ^ 3 *
         (e 0 * ξ * ‖b‖ ^ 2 * (b 1 * b 0) - n * ‖b‖ * bd * (b 1 * b 0) -
           ξ * bd * (b 1 * b 0) + ξ * ‖b‖ ^ 2 * (d1 * b 0 + b 1 * d0))) =
    match k with
      | 0 => kH * ∑ i : Fin m,
          let b := matVec2 (consStateDeform U) (a i)
          n * (b 0 * b 1) * compression (a i) b ^ (n - 1)
      | 1 => 0
      | 2 => 0
      | 3 => jacA34 kH n a (consStateDeform U)
      | 4 => jacA35 kH n a (consStateDeform U)
      | 5 => jacA36 kH n a (consStateDeform U)
      | 6 => jacA37 kH n a (consStateDeform U) := by
  rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
    have hn3 : ‖matVec2 (consStateDeform U) (a i)‖ ^ 3 =
        ‖matVec2 (consStateDeform U) (a i)‖ ^ 2 * ‖matVec2 (consStateDeform U) (a i)‖ := by ring
    simp only [↓reduceIte, Fin.reduceEq, zero_mul, add_zero, one_mul, mul_one, zero_sub, ← hn]
    field_simp
    simp only [hn3, ← hn]
    ring
  · exact stressTerm_k1_or_k2 kH n a U 1 0 (Or.inl rfl)
  · exact stressTerm_k1_or_k2 kH n a U 1 0 (Or.inr rfl)
  · rw [jacA34_def]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, one_mul]
    field_simp
    rw [← hn]
    ring
  · rw [jacA35_def]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add]
    field_simp
    rw [← hn]
    ring
  · rw [jacA36_def]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, one_mul]
    field_simp
    rw [← hn]
    ring
  · rw [jacA37_def]
    refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
    simp only [Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add]
    field_simp
    rw [← hn]
    ring

/-- Every entry `(r, k)` of the derivative of `consFluxX` with respect to conservative state `U`
equals `quasiConservativeJacobian r k`; in particular rows `0, 1, 2` match `jacobianA`
(including the repaired `jacA37` with denominator `‖b‖^3`). -/
theorem hasDerivAt_consFluxX_entry {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ) (hρ : U 0 ≠ 0)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0)
    (hlt : ∀ i, ‖matVec2 (consStateDeform U) (a i)‖ < ‖a i‖)
    (r k : Fin 7) :
    HasDerivAt
      (fun s : ℝ ↦ consFluxX kH n a (U + s • fun j ↦ if j = k then (1 : ℝ) else 0) r)
      (quasiConservativeJacobian kH n (U 1 / U 0) (U 2 / U 0) a (consStateDeform U) r k) 0 := by
  let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
  let u : ℝ → Fin 7 → ℝ := fun s ↦ U + s • e
  have hu : ∀ j, HasDerivAt (fun s ↦ u s j) (e j) 0 := fun j ↦ hasDerivAt_state_coord U k j
  have hu0 : u 0 = U := state_line_zero U e
  have hU0 : u 0 0 ≠ 0 := by rw [hu0]; exact hρ
  rcases fin7_eq_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : (fun s ↦ consFluxX kH n a (u s) 0) = fun s ↦ u s 1 := by
      ext s; rw [consFluxX_def]
    rw [heq, quasiConservativeJacobian_def, jacobianA_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa only [Matrix.of_apply, e, Fin.reduceEq, ↓reduceIte] using hu 1
  · have hkin : HasDerivAt (fun s ↦ u s 1 ^ 2 / u s 0)
        (((2 * U 1 * e 1) * U 0 - U 1 ^ 2 * e 0) / U 0 ^ 2) 0 := by
      have hsq : HasDerivAt (fun s ↦ u s 1 ^ 2) (2 * U 1 * e 1) 0 := by
        have hd := (hu 1).pow 2
        convert hd using 1
        rw [hu0, pow_one, Nat.cast_ofNat]
      have hd := hsq.div (hu 0) hU0
      convert hd using 1
      rw [hu0]
    have hstress := hasDerivAt_stressTerm_clean kH n a U hρ hb hlt 0 0 k
    have heq : (fun s ↦ consFluxX kH n a (u s) 1) =
        fun s ↦ u s 1 ^ 2 / u s 0 +
          (-cauchyStress (u s 0) kH n a (consStateDeform (u s)) 0 0) := by
      ext s; rw [consFluxX_def]; ring
    rw [heq]
    refine (hkin.add hstress).congr_deriv ?_
    have hmatch := stressTerm_match_row1 kH n a U hb k
    dsimp only at hmatch ⊢
    simp only [↓reduceIte]
    rw [hmatch, quasiConservativeJacobian_def, jacobianA_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [e, Matrix.of_apply]
      simp only [Fin.reduceEq, ↓reduceIte]
      field_simp; ring)
  · have hkin : HasDerivAt (fun s ↦ u s 1 * u s 2 / u s 0)
        (((e 1 * U 2 + U 1 * e 2) * U 0 - U 1 * U 2 * e 0) / U 0 ^ 2) 0 := by
      have hd := ((hu 1).mul (hu 2)).div (hu 0) hU0
      convert hd using 1
      simp only [Pi.mul_apply, hu0]
    have hstress := hasDerivAt_stressTerm_clean kH n a U hρ hb hlt 1 0 k
    have heq : (fun s ↦ consFluxX kH n a (u s) 2) =
        fun s ↦ u s 1 * u s 2 / u s 0 +
          (-cauchyStress (u s 0) kH n a (consStateDeform (u s)) 1 0) := by
      ext s; rw [consFluxX_def]; ring
    rw [heq]
    refine (hkin.add hstress).congr_deriv ?_
    have hmatch := stressTerm_match_row2 kH n a U hb k
    dsimp only at hmatch ⊢
    simp only [one_ne_zero, ↓reduceIte]
    rw [hmatch, quasiConservativeJacobian_def, jacobianA_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [e, Matrix.of_apply]
      simp only [Fin.reduceEq, ↓reduceIte]
      field_simp; ring)
  · have heq : (fun s ↦ consFluxX kH n a (u s) 3) = fun _ ↦ (0 : ℝ) := by
      ext s; rw [consFluxX_def]
    rw [heq, quasiConservativeJacobian_def, jacobianA_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have heq : (fun s ↦ consFluxX kH n a (u s) 4) = fun _ ↦ (0 : ℝ) := by
      ext s; rw [consFluxX_def]
    rw [heq, quasiConservativeJacobian_def, jacobianA_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have heq : (fun s ↦ consFluxX kH n a (u s) 5) =
        fun s ↦ (u s 5 * u s 1 - u s 2 * u s 3) / u s 0 := by
      ext s; rw [consFluxX_def]
    rw [heq]
    have hnum : HasDerivAt (fun s ↦ u s 5 * u s 1 - u s 2 * u s 3)
        ((e 5 * U 1 + U 5 * e 1) - (e 2 * U 3 + U 2 * e 3)) 0 := by
      have hd := ((hu 5).mul (hu 1)).sub ((hu 2).mul (hu 3))
      convert hd using 1
      simp only [hu0]
    have hdiv := hnum.div (hu 0) hU0
    refine (by convert hdiv using 1 :
        HasDerivAt (fun s ↦ (u s 5 * u s 1 - u s 2 * u s 3) / u s 0) _ 0).congr_deriv ?_
    rw [quasiConservativeJacobian_def, jacobianA_def, hu0]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [e, Matrix.of_apply]
      simp only [Fin.reduceEq, ↓reduceIte, consStateDeform_apply]
      field_simp; ring)
  · have heq : (fun s ↦ consFluxX kH n a (u s) 6) =
        fun s ↦ (u s 6 * u s 1 - u s 2 * u s 4) / u s 0 := by
      ext s; rw [consFluxX_def]
    rw [heq]
    have hnum : HasDerivAt (fun s ↦ u s 6 * u s 1 - u s 2 * u s 4)
        ((e 6 * U 1 + U 6 * e 1) - (e 2 * U 4 + U 2 * e 4)) 0 := by
      have hd := ((hu 6).mul (hu 1)).sub ((hu 2).mul (hu 4))
      convert hd using 1
      simp only [hu0]
    have hdiv := hnum.div (hu 0) hU0
    refine (by convert hdiv using 1 :
        HasDerivAt (fun s ↦ (u s 6 * u s 1 - u s 2 * u s 4) / u s 0) _ 0).congr_deriv ?_
    rw [quasiConservativeJacobian_def, jacobianA_def, hu0]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [e, Matrix.of_apply]
      simp only [Fin.reduceEq, ↓reduceIte, consStateDeform_apply]
      field_simp; ring)

/-- Rows `0, 1, 2` of `consFluxX` differentiate directly to rows `0, 1, 2` of `jacobianA`. -/
theorem hasDerivAt_consFluxX_row012_jacobianA {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ) (hρ : U 0 ≠ 0)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0)
    (hlt : ∀ i, ‖matVec2 (consStateDeform U) (a i)‖ < ‖a i‖)
    {r : Fin 7} (hr : r.1 < 3) (k : Fin 7) :
    HasDerivAt
      (fun s : ℝ ↦ consFluxX kH n a (U + s • fun j ↦ if j = k then (1 : ℝ) else 0) r)
      (jacobianA kH n (U 1 / U 0) (U 2 / U 0) a (consStateDeform U) r k) 0 := by
  have h := hasDerivAt_consFluxX_entry kH n a U hρ hb hlt r k
  have hrow : quasiConservativeJacobian kH n (U 1 / U 0) (U 2 / U 0) a (consStateDeform U) r k =
      jacobianA kH n (U 1 / U 0) (U 2 / U 0) a (consStateDeform U) r k := by
    rcases fin7_eq_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [quasiConservativeJacobian_def, Matrix.of_apply]; fin_cases k <;> rfl
    · rw [quasiConservativeJacobian_def, Matrix.of_apply]; fin_cases k <;> rfl
    · rw [quasiConservativeJacobian_def, Matrix.of_apply]; fin_cases k <;> rfl
    · exact absurd hr (by omega)
    · exact absurd hr (by omega)
    · exact absurd hr (by omega)
    · exact absurd hr (by omega)
  rwa [hrow] at h

/-- When `bᵢ 0 ≠ 0`, `A_{2,0}` equals the ratio formula `kH ∑ Aᵢ bᵢʸ/bᵢˣ - v₁ v₂` in
Eq. (1092). -/
theorem jacobianA_row2_zero_eq_div {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb0 : ∀ i, matVec2 F (a i) 0 ≠ 0) :
    jacobianA kH n v₁ v₂ a F 2 0 =
      kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        stiffnessParallel n (a i) b * (b 1 / b 0)) - v₁ * v₂ := by
  rw [jacobianA_def]
  simp only [Matrix.of_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stiffnessParallel_def]
  have h0 := hb0 i
  field_simp

/-- Rows `3..6` of `jacobianA` arise by rewriting the non-conservative `x`-derivative part of
Eq. (530) in terms of the conservative state derivatives `(ρ_x, (ρv₁)_x, (ρv₂)_x, (ρF)_x)`. -/
theorem nonconservative_deform_x_coeff_eq_jacobianA {m : ℕ} (kH n v₁ v₂ ρ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (dUx : Fin 7 → ℝ) (hρ : ρ ≠ 0) :
    let dv1x := (dUx 1 - v₁ * dUx 0) / ρ
    let dv2x := (dUx 2 - v₂ * dUx 0) / ρ
    v₁ * dUx 3 + ρ * (F 0 0 * dv1x - F 0 0 * dv1x) =
      ((jacobianA kH n v₁ v₂ a F).mulVec dUx) 3 ∧
    v₁ * dUx 4 + ρ * (F 0 1 * dv1x - F 0 1 * dv1x) =
      ((jacobianA kH n v₁ v₂ a F).mulVec dUx) 4 ∧
    v₁ * dUx 5 + ρ * (F 1 0 * dv1x - F 0 0 * dv2x) =
      ((jacobianA kH n v₁ v₂ a F).mulVec dUx) 5 ∧
    v₁ * dUx 6 + ρ * (F 1 1 * dv1x - F 0 1 * dv2x) =
      ((jacobianA kH n v₁ v₂ a F).mulVec dUx) 6 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, jacobianA_def, Matrix.of_apply]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> field_simp <;> ring

private lemma stressTerm_y_row2_k34 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0) (c : Fin 2) :
    (let k : Fin 7 := if c = 0 then 3 else 4
     let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
     kH * ∑ i : Fin m,
       let b := matVec2 (consStateDeform U) (a i)
       let ξ := compression (a i) b
       let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
       let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
       let bd := b 0 * d0 + b 1 * d1
       ξ ^ (n - 1) / ‖b‖ ^ 3 *
         (e 0 * ξ * ‖b‖ ^ 2 * (b 1 * b 1) - n * ‖b‖ * bd * (b 1 * b 1) -
           ξ * bd * (b 1 * b 1) + ξ * ‖b‖ ^ 2 * (d1 * b 1 + b 1 * d1))) =
    if c = 0 then jacB34 kH n a (consStateDeform U) else jacB35 kH n a (consStateDeform U) := by
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl <;>
    (dsimp only
     simp only [jacB34_def, jacB35_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
     refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
     have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
     simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul]
     field_simp; ring)

private lemma stressTerm_y_row2_k56 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0) (c : Fin 2) :
    (let k : Fin 7 := if c = 0 then 5 else 6
     let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
     kH * ∑ i : Fin m,
       let b := matVec2 (consStateDeform U) (a i)
       let ξ := compression (a i) b
       let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
       let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
       let bd := b 0 * d0 + b 1 * d1
       ξ ^ (n - 1) / ‖b‖ ^ 3 *
         (e 0 * ξ * ‖b‖ ^ 2 * (b 1 * b 1) - n * ‖b‖ * bd * (b 1 * b 1) -
           ξ * bd * (b 1 * b 1) + ξ * ‖b‖ ^ 2 * (d1 * b 1 + b 1 * d1))) =
    if c = 0 then jacB36 kH n a (consStateDeform U) else jacB37 kH n a (consStateDeform U) := by
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl <;>
    (dsimp only
     simp only [jacB36_def, jacB37_def]
     refine congr_arg (kH * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
     have hb_ne : ‖matVec2 (consStateDeform U) (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
     have hn := norm_sq_vec2 (matVec2 (consStateDeform U) (a i))
     simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul]
     field_simp
     rw [← hn]
     ring)

private lemma stressTerm_match_y_row2 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0)
    (k : Fin 7) :
    (let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
     kH * ∑ i : Fin m,
       let b := matVec2 (consStateDeform U) (a i)
       let ξ := compression (a i) b
       let d0 := e 3 * a i 0 + e 4 * a i 1 - b 0 * e 0
       let d1 := e 5 * a i 0 + e 6 * a i 1 - b 1 * e 0
       let bd := b 0 * d0 + b 1 * d1
       ξ ^ (n - 1) / ‖b‖ ^ 3 *
         (e 0 * ξ * ‖b‖ ^ 2 * (b 1 * b 1) - n * ‖b‖ * bd * (b 1 * b 1) -
           ξ * bd * (b 1 * b 1) + ξ * ‖b‖ ^ 2 * (d1 * b 1 + b 1 * d1))) =
    match k with
      | 0 => kH * ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 (consStateDeform U) (a i))
      | 1 => 0
      | 2 => 0
      | 3 => jacB34 kH n a (consStateDeform U)
      | 4 => jacB35 kH n a (consStateDeform U)
      | 5 => jacB36 kH n a (consStateDeform U)
      | 6 => jacB37 kH n a (consStateDeform U) := by
  rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · simpa only [stiffnessParallelY_def, one_ne_zero, ↓reduceIte] using
      stressTerm_k0_diag kH n a U hb 1
  · exact stressTerm_k1_or_k2 kH n a U 1 1 (Or.inl rfl)
  · exact stressTerm_k1_or_k2 kH n a U 1 1 (Or.inr rfl)
  · simpa only [↓reduceIte] using stressTerm_y_row2_k34 kH n a U hb 0
  · simpa only [one_ne_zero, ↓reduceIte] using stressTerm_y_row2_k34 kH n a U hb 1
  · simpa only [↓reduceIte] using stressTerm_y_row2_k56 kH n a U hb 0
  · simpa only [one_ne_zero, ↓reduceIte] using stressTerm_y_row2_k56 kH n a U hb 1

/-- Rows `0, 1, 2` of `consFluxY` differentiate directly to rows `0, 1, 2` of `jacobianB`. -/
theorem hasDerivAt_consFluxY_row012_jacobianB {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (U : Fin 7 → ℝ) (hρ : U 0 ≠ 0)
    (hb : ∀ i, matVec2 (consStateDeform U) (a i) ≠ 0)
    (hlt : ∀ i, ‖matVec2 (consStateDeform U) (a i)‖ < ‖a i‖)
    {r : Fin 7} (hr : r.1 < 3) (k : Fin 7) :
    HasDerivAt
      (fun s : ℝ ↦ consFluxY kH n a (U + s • fun j ↦ if j = k then (1 : ℝ) else 0) r)
      (jacobianB kH n (U 1 / U 0) (U 2 / U 0) a (consStateDeform U) r k) 0 := by
  let e : Fin 7 → ℝ := fun j ↦ if j = k then 1 else 0
  let u : ℝ → Fin 7 → ℝ := fun s ↦ U + s • e
  have hu : ∀ j, HasDerivAt (fun s ↦ u s j) (e j) 0 := fun j ↦ hasDerivAt_state_coord U k j
  have hu0 : u 0 = U := state_line_zero U e
  have hU0 : u 0 0 ≠ 0 := by rw [hu0]; exact hρ
  rcases fin7_eq_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : (fun s ↦ consFluxY kH n a (u s) 0) = fun s ↦ u s 2 := by
      ext s; rw [consFluxY_def]
    rw [heq, jacobianB_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa only [Matrix.of_apply, e, Fin.reduceEq, ↓reduceIte] using hu 2
  · have hkin : HasDerivAt (fun s ↦ u s 1 * u s 2 / u s 0)
        (((e 1 * U 2 + U 1 * e 2) * U 0 - U 1 * U 2 * e 0) / U 0 ^ 2) 0 := by
      have hd := ((hu 1).mul (hu 2)).div (hu 0) hU0
      convert hd using 1
      simp only [Pi.mul_apply, hu0]
    have hstress := hasDerivAt_stressTerm_clean kH n a U hρ hb hlt 1 0 k
    have heq : (fun s ↦ consFluxY kH n a (u s) 1) =
        fun s ↦ u s 1 * u s 2 / u s 0 +
          (-cauchyStress (u s 0) kH n a (consStateDeform (u s)) 1 0) := by
      ext s
      rw [consFluxY_def]
      have hsym : cauchyStress (u s 0) kH n a (consStateDeform (u s)) 0 1 =
          cauchyStress (u s 0) kH n a (consStateDeform (u s)) 1 0 := by
        simpa only [Matrix.transpose_apply] using
          congr_fun (congr_fun
            (cauchyStress_transpose (u s 0) kH n a (consStateDeform (u s))).symm 0) 1
      rw [hsym]
      ring
    rw [heq]
    refine (hkin.add hstress).congr_deriv ?_
    have hmatch := stressTerm_match_row2 kH n a U hb k
    dsimp only at hmatch ⊢
    simp only [one_ne_zero, ↓reduceIte]
    rw [hmatch, jacobianB_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [e, Matrix.of_apply]
      simp only [Fin.reduceEq, ↓reduceIte]
      field_simp; ring)
  · have hkin : HasDerivAt (fun s ↦ u s 2 ^ 2 / u s 0)
        (((2 * U 2 * e 2) * U 0 - U 2 ^ 2 * e 0) / U 0 ^ 2) 0 := by
      have hsq : HasDerivAt (fun s ↦ u s 2 ^ 2) (2 * U 2 * e 2) 0 := by
        have hd := (hu 2).pow 2
        convert hd using 1
        rw [hu0, pow_one, Nat.cast_ofNat]
      have hd := hsq.div (hu 0) hU0
      convert hd using 1
      rw [hu0]
    have hstress := hasDerivAt_stressTerm_clean kH n a U hρ hb hlt 1 1 k
    have heq : (fun s ↦ consFluxY kH n a (u s) 2) =
        fun s ↦ u s 2 ^ 2 / u s 0 +
          (-cauchyStress (u s 0) kH n a (consStateDeform (u s)) 1 1) := by
      ext s; rw [consFluxY_def]; ring
    rw [heq]
    refine (hkin.add hstress).congr_deriv ?_
    have hmatch := stressTerm_match_y_row2 kH n a U hb k
    dsimp only at hmatch ⊢
    simp only [one_ne_zero, ↓reduceIte]
    rw [hmatch, jacobianB_def]
    rcases fin7_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [e, Matrix.of_apply]
      simp only [Fin.reduceEq, ↓reduceIte]
      field_simp; ring)
  · exact absurd hr (by omega)
  · exact absurd hr (by omega)
  · exact absurd hr (by omega)
  · exact absurd hr (by omega)

/-- Rows `3..6` of `jacobianB` arise by rewriting the non-conservative `y`-derivative part of
Eq. (530) in terms of the conservative state derivatives `(ρ_y, (ρv₁)_y, (ρv₂)_y, (ρF)_y)`. -/
theorem nonconservative_deform_y_coeff_eq_jacobianB {m : ℕ} (kH n v₁ v₂ ρ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (dUy : Fin 7 → ℝ) (hρ : ρ ≠ 0) :
    let dv1y := (dUy 1 - v₁ * dUy 0) / ρ
    let dv2y := (dUy 2 - v₂ * dUy 0) / ρ
    v₂ * dUy 3 + ρ * (F 0 0 * dv2y - F 1 0 * dv1y) =
      ((jacobianB kH n v₁ v₂ a F).mulVec dUy) 3 ∧
    v₂ * dUy 4 + ρ * (F 0 1 * dv2y - F 1 1 * dv1y) =
      ((jacobianB kH n v₁ v₂ a F).mulVec dUy) 4 ∧
    v₂ * dUy 5 + ρ * (F 1 0 * dv2y - F 1 0 * dv2y) =
      ((jacobianB kH n v₁ v₂ a F).mulVec dUy) 5 ∧
    v₂ * dUy 6 + ρ * (F 1 1 * dv2y - F 1 1 * dv2y) =
      ((jacobianB kH n v₁ v₂ a F).mulVec dUy) 6 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, jacobianB_def, Matrix.of_apply]
  refine ⟨?_, ?_, by ring, by ring⟩ <;> field_simp <;> ring

end Papers.arxiv_2610_31738
