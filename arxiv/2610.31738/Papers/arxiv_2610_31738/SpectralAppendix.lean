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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Continuous
public import Papers.arxiv_2610_31738.AcousticTensor
public import Papers.arxiv_2610_31738.Defs
public import Papers.arxiv_2610_31738.SpectralDefs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Appendices A–C Spectral Analysis, Counterexample Disproofs, and Joint Non-Vacuity

Repaired eigenvectors and linear independence of `A(U)` (Appendix A), `Ã(U)` characteristic
polynomial factorization and zero-eigenvector discontinuity (Appendix B), `A₁₁(U)` and `B₁₁(U)`
eigenstructures (Appendix C), five counterexample disproofs, and a 3-contact hexagonal joint
non-vacuity witness for `arXiv:2610.31738v2`.

## Main declarations
- `Papers.«arxiv-2610.31738».jacobianA_mulVec_appAR1Repaired`,
  `Papers.«arxiv-2610.31738».jacobianA_mulVec_appAR2Repaired`,
  `Papers.«arxiv-2610.31738».jacobianA_mulVec_appAR3Repaired`,
  `Papers.«arxiv-2610.31738».linearIndependent_v1_eigenvectors`,
  `Papers.«arxiv-2610.31738».jacobianA_mulVec_appARj`,
  `Papers.«arxiv-2610.31738».jacobianA_mulVec_appARjTransverse`,
  `Papers.«arxiv-2610.31738».linearIndependent_full_eigenvectors`: Appendix A eigenbasis.
- `Papers.«arxiv-2610.31738».charpoly_quasiConservativeJacobian`,
  `Papers.«arxiv-2610.31738».quasiConservative_eigenvector_discontinuity`: Appendix B `Ã(U)`.
- `Papers.«arxiv-2610.31738».splitVelocityJacobian_mulVec_v1`,
  `Papers.«arxiv-2610.31738».splitVelocityJacobian_mulVec_repaired`,
  `Papers.«arxiv-2610.31738».splitVelocityJacobianY_eq_topLeft_jacobianB`,
  `Papers.«arxiv-2610.31738».splitVelocityJacobianY_mulVec_v2`,
  `Papers.«arxiv-2610.31738».splitVelocityJacobianY_mulVec_repaired`,
  `Papers.«arxiv-2610.31738».linearIndependent_splitVelocityJacobianY_eigenvectors`:
  Appendix C `A₁₁(U)` and `B₁₁(U)`.
- `Papers.«arxiv-2610.31738».disproof_appA_A37_printed`,
  `Papers.«arxiv-2610.31738».disproof_appA_r1_r2_r3_printed`,
  `Papers.«arxiv-2610.31738».disproof_appA_Fcal_Gcal_zero_branch`,
  `Papers.«arxiv-2610.31738».disproof_appC_split_eigs_printed`,
  `Papers.«arxiv-2610.31738».disproof_one_contact_transverse_prose_ratio`: counterexample disproofs.
- `Papers.«arxiv-2610.31738».nonvacuity_hexagonal_3contact_state`: joint non-vacuity witness.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), lines 637–661, 828, and
  1085–1255.

## Formalization notes
- See `Papers/arxiv-2610.31738/README.md` (`## Formalization Notes`) for the five formula
  discrepancies and their repaired counterparts.
-/

public section

namespace Papers.arxiv_2610_31738

open Polynomial
open scoped InnerProductSpace Topology

/-! ### 1. Appendix A Repaired Right Eigenvectors and Linear Independence -/

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private lemma fin7_eq (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by fin_cases i <;> simp
private lemma sum_univ_seven {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ c : Fin 7, f c = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]; rfl

section
variable {α : Type*}
private lemma vec3_0 (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma vec7_0 (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 0 = a := rfl
private lemma vec7_1 (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 1 = b := rfl
private lemma vec7_2 (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 2 = c := rfl
private lemma vec7_3 (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 3 = d := rfl
private lemma vec7_4 (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 4 = e := rfl
private lemma vec7_5 (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 5 = f := rfl
private lemma vec7_6 (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 6 = g := rfl
end

private lemma mulVec7_row {α : Type*} [CommRing α] {M : Matrix (Fin 7) (Fin 7) α} {r : Fin 7}
    {a b c d e f g : α} (hr : M r = ![a, b, c, d, e, f, g]) (w : Fin 7 → α) :
    M.mulVec w r = a * w 0 + b * w 1 + c * w 2 + d * w 3 + e * w 4 + f * w 5 + g * w 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven, hr,
    vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]
private lemma mulVec7_map_row {M : Matrix (Fin 7) (Fin 7) ℝ} {r : Fin 7} {a b c d e f g : ℝ}
    (hr : M r = ![a, b, c, d, e, f, g]) (w : Fin 7 → ℂ) :
    (M.map Complex.ofReal).mulVec w r = (a : ℂ) * w 0 + (b : ℂ) * w 1 + (c : ℂ) * w 2 +
      (d : ℂ) * w 3 + (e : ℂ) * w 4 + (f : ℂ) * w 5 + (g : ℂ) * w 6 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_seven, Matrix.map_apply, hr,
    vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]

private lemma jacA_row12 {m : ℕ} (kH n v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianA kH n v₁ v₂ a F 1 =
      ![kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)) - v₁ ^ 2, 2 * v₁, 0,
        jacA24 kH n a F, jacA25 kH n a F, jacA26 kH n a F, jacA27 kH n a F] ∧
    jacobianA kH n v₁ v₂ a F 2 = ![kH * (∑ i : Fin m, let b := matVec2 F (a i)
        n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂,
      v₂, v₁, jacA34 kH n a F, jacA35 kH n a F, jacA36 kH n a F, jacA37 kH n a F] := by
  constructor <;> (ext c; rw [jacobianA_def]; fin_cases c <;> rfl)
private lemma jacA_row03456 {m : ℕ} (kH n v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianA kH n v₁ v₂ a F 0 = ![0, 1, 0, 0, 0, 0, 0] ∧
    jacobianA kH n v₁ v₂ a F 3 = ![0, 0, 0, v₁, 0, 0, 0] ∧
    jacobianA kH n v₁ v₂ a F 4 = ![0, 0, 0, 0, v₁, 0, 0] ∧
    jacobianA kH n v₁ v₂ a F 5 = ![F 0 0 * v₂ - F 1 0 * v₁, F 1 0, -F 0 0, 0, 0, v₁, 0] ∧
    jacobianA kH n v₁ v₂ a F 6 = ![F 0 1 * v₂ - F 1 1 * v₁, F 1 1, -F 0 1, 0, 0, 0, v₁] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext c; rw [jacobianA_def]; fin_cases c <;> rfl)
private lemma jacobianA_mulVec_1 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 7 → ℝ) :
    (jacobianA kH n v₁ v₂ a F).mulVec w 1 =
      (kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)) - v₁ ^ 2) * w 0 +
        (2 * v₁) * w 1 + jacA24 kH n a F * w 3 + jacA25 kH n a F * w 4 +
        jacA26 kH n a F * w 5 + jacA27 kH n a F * w 6 := by
  rw [mulVec7_row (jacA_row12 kH n v₁ v₂ a F).1]; ring
private lemma jacA_mulVec_03456 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) {w : Fin 7 → ℝ}
    (hw1 : w 1 = v₁ * w 0) (hw2 : w 2 = v₂ * w 0) :
    ∀ r : Fin 7, r ≠ 1 → r ≠ 2 → (jacobianA kH n v₁ v₂ a F).mulVec w r = v₁ * w r := by
  have hr := jacA_row03456 kH n v₁ v₂ a F; intro r h1 h2
  rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (first | exact absurd rfl h1 | exact absurd rfl h2 |
      (simp only [mulVec7_row hr.1, mulVec7_row hr.2.1, mulVec7_row hr.2.2.1,
        mulVec7_row hr.2.2.2.1, mulVec7_row hr.2.2.2.2, hw1, hw2]; ring))
private lemma jacA_mulVec_v1_zero_hd {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) {w : Fin 7 → ℝ}
    (hw : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0)
    (hr1 : jacA24 kH n a F * w 3 + jacA25 kH n a F * w 4 +
      jacA26 kH n a F * w 5 + jacA27 kH n a F * w 6 = 0)
    (hr2 : jacA34 kH n a F * w 3 + jacA35 kH n a F * w 4 +
      jacA36 kH n a F * w 5 + jacA37 kH n a F * w 6 = 0) :
    (jacobianA kH n v₁ v₂ a F).mulVec w = v₁ • w := by
  ext r; rw [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne r 1 with rfl | h1
  · rw [jacobianA_mulVec_1, hw.1, hw.2.1]; linarith
  · rcases eq_or_ne r 2 with rfl | h2
    · rw [mulVec7_row (jacA_row12 kH n v₁ v₂ a F).2, hw.1, hw.2.1, hw.2.2]; linarith
    · exact jacA_mulVec_03456 kH n v₁ v₂ a F (by simp [hw]) (by simp [hw]) r h1 h2
private lemma jacA_map_mulVec_03456 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (lam g f : ℂ) :
    let w : Fin 7 → ℂ := ![g, lam * g, (v₂ : ℂ) * g + (lam - (v₁ : ℂ)) * f, 0, 0,
      (F 1 0 : ℂ) * g - (F 0 0 : ℂ) * f, (F 1 1 : ℂ) * g - (F 0 1 : ℂ) * f]
    ∀ r : Fin 7, r ≠ 1 → r ≠ 2 →
      ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec w r = lam * w r := by
  have hr := jacA_row03456 kH n v₁ v₂ a F; intro w r h1 h2
  rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (first | exact absurd rfl h1 | exact absurd rfl h2 |
      (simp only [mulVec7_map_row hr.1, mulVec7_map_row hr.2.1, mulVec7_map_row hr.2.2.1,
        mulVec7_map_row hr.2.2.2.1, mulVec7_map_row hr.2.2.2.2, w,
        vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]; push_cast; ring))

private lemma norm_sq_vec2_eq (b : EuclideanSpace ℝ (Fin 2)) : b 0 ^ 2 + b 1 ^ 2 = ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
private lemma norm_eq_of_sq {b : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : b 0 ^ 2 + b 1 ^ 2 = r ^ 2) : ‖b‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp (by rw [← norm_sq_vec2_eq b]; exact h)
private lemma appAFcal_eq_kH_K01 {m : ℕ} (kH n : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) : appAFcal kH n a F = kH * acousticTensor n a F 0 1 := by
  rw [appAFcal_def, acousticTensor_apply, acousticSymPart_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma acousticTensor_symm_01 {m : ℕ} (n : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) : acousticTensor n a F 1 0 = acousticTensor n a F 0 1 := by
  rw [acousticTensor_apply, acousticTensor_apply, acousticSymPart_apply, acousticSymPart_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma appAGcal_eq_sub_kH_K11 {m : ℕ} (kH n v₁ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) (hb : ∀ i, matVec2 F (a i) ≠ 0) (lam : ℂ) :
    appAGcal kH n v₁ a F lam =
      (lam - (v₁ : ℂ)) ^ 2 - ((kH : ℂ) * (acousticTensor n a F 1 1 : ℂ)) := by
  have hsum : (∑ i : Fin m, (matVec2 F (a i) 0 ^ 2 *
      stiffnessTransverse n (a i) (matVec2 F (a i)) -
      matVec2 F (a i) 1 ^ 2 * stiffnessParallel n (a i) (matVec2 F (a i))) /
      ‖matVec2 F (a i)‖ ^ 2) = -acousticTensor n a F 1 1 := by
    rw [acousticTensor_apply, acousticSymPart_apply]; simp only [Fin.isValue, ↓reduceIte]
    rw [neg_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : ‖matVec2 F (a i)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hb i))
    rw [← norm_sq_vec2_eq (matVec2 F (a i))] at hne ⊢; field_simp; ring
  rw [appAGcal_def, hsum]; push_cast; ring
private lemma sum_stiffnessParallel_mul_div {m : ℕ} {n : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin 2)} {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hb0 : ∀ i, matVec2 F (a i) 0 ≠ 0) :
    (∑ i : Fin m, let b := matVec2 F (a i); stiffnessParallel n (a i) b * (b 1 / b 0)) =
      ∑ i : Fin m, let b := matVec2 F (a i); n * (b 0 * b 1) * compression (a i) b ^ (n - 1) :=
  Finset.sum_congr rfl fun i _ ↦ by
    dsimp only; rw [stiffnessParallel_def]; have h0 := hb0 i; field_simp

/-- Repaired `λ = v₁` right eigenvector `r₁*` satisfies `A *ᵥ r₁* = v₁ • r₁*`. -/
theorem jacobianA_mulVec_appAR1Repaired {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : appACcal kH n a F ≠ 0) (hb0 : ∀ i, matVec2 F (a i) 0 ≠ 0) :
    (jacobianA kH n v₁ v₂ a F).mulVec (appAR1Repaired kH n v₁ v₂ a F) =
      v₁ • appAR1Repaired kH n v₁ v₂ a F := by
  ext r; rw [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne r 1 with rfl | h1
  · rw [jacobianA_mulVec_1, appAR1Repaired_def, appADcal_def, appAEcal_def]
    simp only [vec7_0, vec7_1, vec7_3, vec7_4, vec7_5, vec7_6]; field_simp [hc]
    rw [appACcal_def]; ring
  · rcases eq_or_ne r 2 with rfl | h2
    · rw [mulVec7_row (jacA_row12 kH n v₁ v₂ a F).2, (sum_stiffnessParallel_mul_div hb0).symm,
        appAR1Repaired_def, appADcal_def, appAEcal_def]
      simp only [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]; field_simp [hc]
      rw [appACcal_def]; ring
    · exact jacA_mulVec_03456 kH n v₁ v₂ a F (by rw [appAR1Repaired_def, vec7_0, vec7_1, mul_one])
        (by rw [appAR1Repaired_def, vec7_0, vec7_2, mul_one]) r h1 h2

/-- Repaired `λ = v₁` right eigenvector `r₂*` satisfies `A *ᵥ r₂* = v₁ • r₂*`. -/
theorem jacobianA_mulVec_appAR2Repaired {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (jacobianA kH n v₁ v₂ a F).mulVec (appAR2Repaired kH n a F) =
      v₁ • appAR2Repaired kH n a F :=
  jacA_mulVec_v1_zero_hd kH n v₁ v₂ a F
    (by rw [appAR2Repaired_def]; simp [vec7_2])
    (by rw [appAR2Repaired_def, appACcal_def, vec7_3, vec7_4, vec7_5, vec7_6]; ring)
    (by rw [appAR2Repaired_def, appACcal_def, vec7_3, vec7_4, vec7_5, vec7_6]; ring)

/-- Repaired `λ = v₁` right eigenvector `r₃*` satisfies `A *ᵥ r₃* = v₁ • r₃*`. -/
theorem jacobianA_mulVec_appAR3Repaired {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (jacobianA kH n v₁ v₂ a F).mulVec (appAR3Repaired kH n a F) =
      v₁ • appAR3Repaired kH n a F :=
  jacA_mulVec_v1_zero_hd kH n v₁ v₂ a F
    (by rw [appAR3Repaired_def]; simp [vec7_2])
    (by rw [appAR3Repaired_def, appACcal_def, vec7_3, vec7_4, vec7_5, vec7_6]; ring)
    (by rw [appAR3Repaired_def, appACcal_def, vec7_3, vec7_4, vec7_5, vec7_6]; ring)

/-- Complexified `λ = v₁` repaired eigenvectors are linearly independent over `ℂ`. -/
theorem linearIndependent_v1_eigenvectors_complex {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : appACcal kH n a F ≠ 0) :
    LinearIndependent ℂ ![Complex.ofReal ∘ appAR1Repaired kH n v₁ v₂ a F,
      Complex.ofReal ∘ appAR2Repaired kH n a F, Complex.ofReal ∘ appAR3Repaired kH n a F] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congr_fun hg 0; have h3 := congr_fun hg 3; have h5 := congr_fun hg 5
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three,
    vec3_0, vec3_1, vec3_2, Function.comp_apply, appAR1Repaired_def, appAR2Repaired_def,
    appAR3Repaired_def, vec7_0, vec7_3, vec7_5, Complex.ofReal_one, Complex.ofReal_zero]
    at h0 h3 h5
  have hcC : (appACcal kH n a F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hg0 : g 0 = 0 := by linear_combination h0
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by linear_combination h3)).resolve_right hcC
  have hg2 : g 2 = 0 := (mul_eq_zero.mp (by linear_combination h5)).resolve_right hcC
  intro i; fin_cases i <;> assumption

/-- Repaired `λ = v₁` eigenvectors are linearly independent over `ℝ` when `appACcal ≠ 0`. -/
theorem linearIndependent_v1_eigenvectors {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : appACcal kH n a F ≠ 0) :
    LinearIndependent ℝ
      ![appAR1Repaired kH n v₁ v₂ a F, appAR2Repaired kH n a F, appAR3Repaired kH n a F] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; apply Complex.ofReal_injective
  exact (Fintype.linearIndependent_iff.mp
    (linearIndependent_v1_eigenvectors_complex kH n v₁ v₂ a F hc)) (Complex.ofReal ∘ g)
    (by ext j; simpa [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2] using
      congrArg Complex.ofReal (congr_fun hg j)) i

/-- When `n ≠ 0`, `∀ i, bᵢ ≠ 0`, and `lam` solves the acoustic quartic, `appARjScaled` is a
`lam`-eigenvector of `jacobianA`. -/
theorem jacobianA_mulVec_appARjScaled {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {lam : ℂ}
    (hlam : (lam - (v₁ : ℂ)) ^ 4 - (kH : ℂ) * ((acousticTensor n a F).trace : ℂ) *
      (lam - (v₁ : ℂ)) ^ 2 + (kH : ℂ) ^ 2 * ((acousticTensor n a F).det : ℂ) = 0) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec (appARjScaled kH n v₁ v₂ a F lam) =
      lam • appARjScaled kH n v₁ v₂ a F lam := by
  have h00 := congrArg Complex.ofReal (acousticTensor_zero_zero_eq kH hn a F hb)
  have h01 := congrArg Complex.ofReal (acousticTensor_zero_one_eq kH hn a F hb)
  have h10 := congrArg Complex.ofReal (acousticTensor_sum_A36_A37_row1 kH hn a F hb)
  have h11 := congrArg Complex.ofReal (acousticTensor_sum_A36_A37_row0 kH hn a F hb)
  have hf := congrArg Complex.ofReal (appAFcal_eq_kH_K01 kH n a F)
  have hg := appAGcal_eq_sub_kH_K11 kH n v₁ a F hb lam
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.det_fin_two,
    acousticTensor_symm_01] at hlam
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
    acousticTensor_symm_01] at h00 h01 h10 h11 hf
  push_cast at h00 h10 hlam
  ext r; rw [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne r 1 with rfl | h1
  · rw [mulVec7_map_row (jacA_row12 kH n v₁ v₂ a F).1, appARjScaled_def, hf, hg]; dsimp only
    simp only [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]; push_cast
    linear_combination ((lam - (v₁ : ℂ)) ^ 2 - (kH : ℂ) * (acousticTensor n a F 1 1 : ℂ)) *
        h00 + (kH : ℂ) * (acousticTensor n a F 0 1 : ℂ) * h01 - hlam
  · rcases eq_or_ne r 2 with rfl | h2
    · rw [mulVec7_map_row (jacA_row12 kH n v₁ v₂ a F).2, appARjScaled_def, hf, hg]; dsimp only
      simp only [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]; push_cast
      linear_combination ((lam - (v₁ : ℂ)) ^ 2 - (kH : ℂ) * (acousticTensor n a F 1 1 : ℂ)) *
          h10 + (kH : ℂ) * (acousticTensor n a F 0 1 : ℂ) * h11
    · rw [appARjScaled_def]; exact jacA_map_mulVec_03456 kH n v₁ v₂ a F lam _ _ r h1 h2

/-- When `appAGcal ≠ 0`, `appARj` is a `lam`-eigenvector of `jacobianA`. -/
theorem jacobianA_mulVec_appARj {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {lam : ℂ}
    (hlam : (lam - (v₁ : ℂ)) ^ 4 - (kH : ℂ) * ((acousticTensor n a F).trace : ℂ) *
      (lam - (v₁ : ℂ)) ^ 2 + (kH : ℂ) ^ 2 * ((acousticTensor n a F).det : ℂ) = 0)
    (hG : appAGcal kH n v₁ a F lam ≠ 0) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec (appARj kH n v₁ v₂ a F lam) =
      lam • appARj kH n v₁ v₂ a F lam := by
  have hsc : appARj kH n v₁ v₂ a F lam =
      (appAGcal kH n v₁ a F lam)⁻¹ • appARjScaled kH n v₁ v₂ a F lam := by
    ext r; rw [Pi.smul_apply, smul_eq_mul, appARj_def, appARjScaled_def]; dsimp only
    rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6] <;>
      first | rw [mul_zero] | field_simp [hG]
  rw [hsc, Matrix.mulVec_smul, jacobianA_mulVec_appARjScaled kH hn v₁ v₂ a F hb hlam, smul_comm]

/-- On the transverse branch `appAFcal = 0, appAGcal = 0`, `appARjTransverse` is a
`lam`-eigenvector of `jacobianA` (`main_text.tex:1195`). -/
theorem jacobianA_mulVec_appARjTransverse {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {lam : ℂ}
    (hF : appAFcal kH n a F = 0) (hG : appAGcal kH n v₁ a F lam = 0) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec (appARjTransverse v₁ F lam) =
      lam • appARjTransverse v₁ F lam := by
  have h01 := congrArg Complex.ofReal (acousticTensor_zero_one_eq kH hn a F hb)
  have h11 := congrArg Complex.ofReal (acousticTensor_sum_A36_A37_row0 kH hn a F hb)
  have hf := congrArg Complex.ofReal (appAFcal_eq_kH_K01 kH n a F)
  have hg := appAGcal_eq_sub_kH_K11 kH n v₁ a F hb lam
  rw [hF] at hf; rw [hG] at hg
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_zero]
    at h01 h11 hf
  ext r; rw [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne r 1 with rfl | h1
  · rw [mulVec7_map_row (jacA_row12 kH n v₁ v₂ a F).1, appARjTransverse_def]
    simp only [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]; push_cast
    linear_combination h01 - hf
  · rcases eq_or_ne r 2 with rfl | h2
    · rw [mulVec7_map_row (jacA_row12 kH n v₁ v₂ a F).2, appARjTransverse_def]
      simp only [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]; push_cast
      linear_combination h11 + hg
    · rw [show appARjTransverse v₁ F lam = ![0, lam * 0, (v₂ : ℂ) * 0 + (lam - (v₁ : ℂ)) * 1,
          0, 0, (F 1 0 : ℂ) * 0 - (F 0 0 : ℂ) * 1, (F 1 1 : ℂ) * 0 - (F 0 1 : ℂ) * 1] by
        rw [appARjTransverse_def]; simp]
      exact jacA_map_mulVec_03456 kH n v₁ v₂ a F lam 0 1 r h1 h2

/-- `acousticEigenvalue` solves the acoustic quartic when `0 ≤ acousticDiscriminant n a F`. -/
theorem acousticEigenvalue_quartic {m : ℕ} (kH n v₁ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) (hdisc : 0 ≤ acousticDiscriminant n a F)
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (acousticEigenvalue kH n v₁ a F s₁ s₂ - (v₁ : ℂ)) ^ 4 -
      (kH : ℂ) * ((acousticTensor n a F).trace : ℂ) *
        (acousticEigenvalue kH n v₁ a F s₁ s₂ - (v₁ : ℂ)) ^ 2 +
      (kH : ℂ) ^ 2 * ((acousticTensor n a F).det : ℂ) = 0 := by
  have htr := acousticTensor_trace n a F hb; have hd := acousticTensor_discriminant_eq n a F hb
  have hs₁_sq : (s₁ : ℂ) ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : (s₂ : ℂ) ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hmul : (s₂ : ℂ) ^ 2 * (Real.sqrt (acousticDiscriminant n a F) : ℂ) ^ 2 =
      ((acousticTensor n a F).trace : ℂ) ^ 2 - 4 * ((acousticTensor n a F).det : ℂ) := by
    rw [hs₂_sq, one_mul]; exact_mod_cast (by rw [Real.sq_sqrt hdisc, hd])
  rw [show (acousticEigenvalue kH n v₁ a F s₁ s₂ - (v₁ : ℂ)) ^ 4 =
      ((acousticEigenvalue kH n v₁ a F s₁ s₂ - (v₁ : ℂ)) ^ 2) ^ 2 by ring,
    show (acousticEigenvalue kH n v₁ a F s₁ s₂ - (v₁ : ℂ)) ^ 2 = ((kH / 2 : ℝ) : ℂ) *
      (((acousticTensor n a F).trace : ℂ) +
        (s₂ : ℂ) * (Real.sqrt (acousticDiscriminant n a F) : ℂ)) by
      rw [show acousticEigenvalue kH n v₁ a F s₁ s₂ - (v₁ : ℂ) = (s₁ : ℂ) * Complex.sqrt
          (((kH / 2 : ℝ) * ((acousticTensor n a F).trace +
            s₂ * Real.sqrt (acousticDiscriminant n a F)) : ℝ) : ℂ) by
          rw [acousticEigenvalue_def, htr]; ring, mul_pow, hs₁_sq, one_mul, Complex.sq_sqrt]
      push_cast; ring]
  push_cast; linear_combination (kH : ℂ) ^ 2 / 4 * hmul

/-- Linear independence of all 7 eigenvectors `![r₁*, r₂*, r₃*, vec 0, vec 1, vec 2, vec 3]`. -/
theorem linearIndependent_full_eigenvectors {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : appACcal kH n a F ≠ 0) (hb0 : ∀ i, matVec2 F (a i) 0 ≠ 0)
    {lam : Fin 4 → ℂ} (hlam_inj : Function.Injective lam)
    (hlam_ne : ∀ j : Fin 4, lam j ≠ (v₁ : ℂ)) {vec : Fin 4 → Fin 7 → ℂ}
    (hvec_eig : ∀ j : Fin 4,
      ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec (vec j) = lam j • vec j)
    (hvec_ne : ∀ j : Fin 4, vec j ≠ 0) :
    LinearIndependent ℂ ![Complex.ofReal ∘ appAR1Repaired kH n v₁ v₂ a F,
      Complex.ofReal ∘ appAR2Repaired kH n a F, Complex.ofReal ∘ appAR3Repaired kH n a F,
      vec 0, vec 1, vec 2, vec 3] := by
  let T : Module.End ℂ (Fin 7 → ℂ) := ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).toLin'
  have hr : ∀ v : Fin 7 → ℝ, (jacobianA kH n v₁ v₂ a F).mulVec v = v₁ • v →
      T (Complex.ofReal ∘ v) = (v₁ : ℂ) • (Complex.ofReal ∘ v) := fun v hv ↦ by
    rw [Matrix.toLin'_apply]; ext k
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congr_fun hv k)
  have hli_ac := Module.End.eigenvectors_linearIndependent' T lam hlam_inj vec fun j ↦ by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact ⟨hvec_eig j, hvec_ne j⟩
  have hli_v1 := linearIndependent_v1_eigenvectors_complex kH n v₁ v₂ a F hc
  rw [Fintype.linearIndependent_iff] at hli_ac hli_v1 ⊢; intro c hsum
  have hS := congrArg (T - (v₁ : ℂ) • (LinearMap.id : Module.End ℂ (Fin 7 → ℂ))) hsum
  rw [map_zero, map_sum, sum_univ_seven] at hS
  have hvec_S : ∀ j : Fin 4, T (vec j) - (v₁ : ℂ) • vec j = (lam j - (v₁ : ℂ)) • vec j :=
    fun j ↦ by rw [Matrix.toLin'_apply, hvec_eig j, sub_smul]
  simp only [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, vec7_0,
    vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
    hr _ (jacobianA_mulVec_appAR1Repaired kH n v₁ v₂ a F hc hb0),
    hr _ (jacobianA_mulVec_appAR2Repaired kH n v₁ v₂ a F),
    hr _ (jacobianA_mulVec_appAR3Repaired kH n v₁ v₂ a F), sub_self, smul_zero, zero_add,
    hvec_S, smul_smul] at hS
  have hd0 := hli_ac ![c 3 * (lam 0 - v₁), c 4 * (lam 1 - v₁), c 5 * (lam 2 - v₁),
    c 6 * (lam 3 - v₁)] (by rw [Fin.sum_univ_four]; simpa [add_assoc] using hS)
  have hcz : ∀ j : Fin 4, c ⟨j.1 + 3, by omega⟩ = 0 := fun j ↦
    (mul_eq_zero.mp (by fin_cases j <;> [exact hd0 0; exact hd0 1; exact hd0 2; exact hd0 3])
      ).resolve_right (sub_ne_zero.mpr (hlam_ne j))
  have hc3 : c 3 = 0 := hcz 0; have hc4 : c 4 = 0 := hcz 1
  have hc5 : c 5 = 0 := hcz 2; have hc6 : c 6 = 0 := hcz 3
  rw [sum_univ_seven] at hsum
  simp only [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6, hc3, hc4, hc5, hc6,
    zero_smul, add_zero] at hsum
  have he0 := hli_v1 ![c 0, c 1, c 2]
    (by rw [Fin.sum_univ_three]; simpa [vec3_0, vec3_1, vec3_2, add_assoc] using hsum)
  intro k; fin_cases k <;>
    [exact he0 0; exact he0 1; exact he0 2; exact hc3; exact hc4; exact hc5; exact hc6]

/-! ### 2. Appendix B Quasi-Conservative Jacobian `Ã` -/

private lemma quasiConservative_mulVec_map_of_zero {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) {w : Fin 7 → ℂ}
    (hw3 : w 3 = 0) (hw4 : w 4 = 0) :
    ((quasiConservativeJacobian kH n v₁ v₂ a F).map Complex.ofReal).mulVec w =
      ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec w := by
  ext r; simp only [Matrix.mulVec, dotProduct, sum_univ_seven, Matrix.map_apply, hw3, hw4]
  have hc : ∀ c : Fin 7, c ≠ 3 → c ≠ 4 →
      quasiConservativeJacobian kH n v₁ v₂ a F r c = jacobianA kH n v₁ v₂ a F r c :=
    fun c _ _ ↦ by
      rw [quasiConservativeJacobian_def, Matrix.of_apply]; fin_cases r <;> fin_cases c <;> simp_all
  rw [hc 0 (by decide) (by decide), hc 1 (by decide) (by decide), hc 2 (by decide) (by decide),
    hc 5 (by decide) (by decide), hc 6 (by decide) (by decide)]; ring

/-- `Ã` shares the scaled acoustic eigenvector `appARjScaled` with `A`. -/
theorem quasiConservativeJacobian_mulVec_appARjScaled {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {lam : ℂ}
    (hlam : (lam - (v₁ : ℂ)) ^ 4 - (kH : ℂ) * ((acousticTensor n a F).trace : ℂ) *
      (lam - (v₁ : ℂ)) ^ 2 + (kH : ℂ) ^ 2 * ((acousticTensor n a F).det : ℂ) = 0) :
    ((quasiConservativeJacobian kH n v₁ v₂ a F).map Complex.ofReal).mulVec
      (appARjScaled kH n v₁ v₂ a F lam) = lam • appARjScaled kH n v₁ v₂ a F lam := by
  rw [quasiConservative_mulVec_map_of_zero kH n v₁ v₂ a F
    (by rw [appARjScaled_def, vec7_3]) (by rw [appARjScaled_def, vec7_4])]
  exact jacobianA_mulVec_appARjScaled kH hn v₁ v₂ a F hb hlam

/-- `Ã` shares the acoustic eigenvector `appARj` with `A`. -/
theorem quasiConservativeJacobian_mulVec_appARj {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {lam : ℂ}
    (hlam : (lam - (v₁ : ℂ)) ^ 4 - (kH : ℂ) * ((acousticTensor n a F).trace : ℂ) *
      (lam - (v₁ : ℂ)) ^ 2 + (kH : ℂ) ^ 2 * ((acousticTensor n a F).det : ℂ) = 0)
    (hG : appAGcal kH n v₁ a F lam ≠ 0) :
    ((quasiConservativeJacobian kH n v₁ v₂ a F).map Complex.ofReal).mulVec
      (appARj kH n v₁ v₂ a F lam) = lam • appARj kH n v₁ v₂ a F lam := by
  rw [quasiConservative_mulVec_map_of_zero kH n v₁ v₂ a F
    (by rw [appARj_def, vec7_3]) (by rw [appARj_def, vec7_4])]
  exact jacobianA_mulVec_appARj kH hn v₁ v₂ a F hb hlam hG

/-- `Ã` shares the transverse acoustic eigenvector `appARjTransverse` with `A`. -/
theorem quasiConservativeJacobian_mulVec_appARjTransverse {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {lam : ℂ}
    (hF : appAFcal kH n a F = 0) (hG : appAGcal kH n v₁ a F lam = 0) :
    ((quasiConservativeJacobian kH n v₁ v₂ a F).map Complex.ofReal).mulVec
      (appARjTransverse v₁ F lam) = lam • appARjTransverse v₁ F lam := by
  rw [quasiConservative_mulVec_map_of_zero kH n v₁ v₂ a F
    (by rw [appARjTransverse_def, vec7_3]) (by rw [appARjTransverse_def, vec7_4])]
  exact jacobianA_mulVec_appARjTransverse kH hn v₁ v₂ a F hb hF hG

private lemma det_update_charmatrix_single (M : Matrix (Fin 7) (Fin 7) ℝ[X]) (i : Fin 7)
    (B : Matrix (Fin 7) (Fin 7) ℝ) (d : ℝ) (hM : ∀ c, M i c = Matrix.charmatrix B i c)
    (hB : ∀ c, B i c = if c = i then d else 0) :
    M.det = (X - C d) * (M.updateRow i (fun c ↦ if c = i then 1 else 0)).det := by
  let u : Fin 7 → ℝ[X] := fun c ↦ if c = i then 1 else 0
  have hrow : M i = (X - C d) • u := funext fun c ↦ by
    rw [hM c, Pi.smul_apply, smul_eq_mul]; by_cases hc : c = i
    · subst hc; simp [Matrix.charmatrix_apply_eq, hB, u]
    · simp [Matrix.charmatrix_apply_ne _ _ _ (Ne.symm hc), hB, hc, u]
  have h1 : (M.updateRow i u).updateRow i ((X - C d) • u) = M := by
    ext r k
    by_cases hr : r = i
    · subst hr; simp [Matrix.updateRow_apply, hrow]
    · simp [Matrix.updateRow_apply, hr]
  have h2 : (M.updateRow i u).updateRow i u = M.updateRow i (fun c ↦ if c = i then 1 else 0) := by
    ext r k
    by_cases hr : r = i <;> simp [Matrix.updateRow_apply, hr, u]
  calc
    M.det = ((M.updateRow i u).updateRow i ((X - C d) • u)).det := by rw [h1]
    _ = (X - C d) * ((M.updateRow i u).updateRow i u).det := Matrix.det_updateRow_smul _ i _ _
    _ = (X - C d) * (M.updateRow i (fun c ↦ if c = i then 1 else 0)).det := by rw [h2]

private lemma charpoly_quasiConservative_rel {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (Polynomial.X - Polynomial.C v₁) ^ 2 *
        (quasiConservativeJacobian kH n v₁ v₂ a F).charpoly =
      Polynomial.X ^ 2 * (jacobianA kH n v₁ v₂ a F).charpoly := by
  let A := jacobianA kH n v₁ v₂ a F; let At := quasiConservativeJacobian kH n v₁ v₂ a F
  let M := Matrix.charmatrix A; let Mt := Matrix.charmatrix At
  let e₃ : Fin 7 → ℝ[X] := fun c ↦ if c = 3 then 1 else 0
  let e₄ : Fin 7 → ℝ[X] := fun c ↦ if c = 4 then 1 else 0
  let Q₁ := Mt.updateRow 3 e₃; let Q := Q₁.updateRow 4 e₄
  let Q' := Q.updateRow 5 (Q 5 + (-C v₂) • Q 3)
  let Q'' := Q'.updateRow 6 (Q' 6 + (-C v₂) • Q' 4)
  let M₁ := M.updateRow 3 e₃; let M₂ := M₁.updateRow 4 e₄
  have hQ₁ := det_update_charmatrix_single Mt 3 At 0 (fun _ ↦ rfl) fun c ↦ by
    dsimp [At]; rw [quasiConservativeJacobian_def, jacobianA_def]; fin_cases c <;> rfl
  have hQ := det_update_charmatrix_single Q₁ 4 At 0
    (fun c ↦ by simp [Q₁, Mt, Matrix.updateRow_apply]) fun c ↦ by
      dsimp [At]; rw [quasiConservativeJacobian_def, jacobianA_def]; fin_cases c <;> rfl
  have hM := det_update_charmatrix_single M 3 A v₁ (fun _ ↦ rfl) fun c ↦ by
    dsimp [A]; rw [jacobianA_def]; fin_cases c <;> rfl
  have hM₁ := det_update_charmatrix_single M₁ 4 A v₁
    (fun c ↦ by simp [M₁, M, Matrix.updateRow_apply]) fun c ↦ by
      dsimp [A]; rw [jacobianA_def]; fin_cases c <;> rfl
  have hQ'' : Q''.det = Q.det := by
    rw [Matrix.det_updateRow_add_smul_self Q' (by decide : (6 : Fin 7) ≠ 4),
      Matrix.det_updateRow_add_smul_self Q (by decide : (5 : Fin 7) ≠ 3)]
  have hMt_eq : ∀ r c : Fin 7, (r.1 < 3 ∨ (r = 5 ∧ c ≠ 3) ∨ (r = 6 ∧ c ≠ 4)) →
      Mt r c = M r c := fun r c h ↦ by
    have hAt : At r c = A r c := by
      dsimp only [At, A]; rw [quasiConservativeJacobian_def, Matrix.of_apply]
      rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases c <;> simp_all
    by_cases hrc : r = c
    · subst hrc; simp only [Mt, M, Matrix.charmatrix_apply_eq, hAt]
    · simp only [Mt, M, Matrix.charmatrix_apply_ne _ _ _ hrc, hAt]
  have hdiff : ∀ (r k : Fin 7), r ≠ k → At r k = -v₂ → A r k = 0 →
      Mt r k + (-C v₂) = M r k := fun r k hrk h1 h2 ↦ by
    simp [Mt, M, Matrix.charmatrix_apply_ne _ _ _ hrk, h1, h2]
  have hQ''_eq : Q'' = M₂ := Matrix.ext fun r c ↦ by
    simp only [Q'', Q', Q, Q₁, M₂, M₁, Matrix.updateRow_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact hMt_eq _ c (Or.inl (by decide)) |
      (by_cases hc : c = 3
       · subst hc; simpa [e₃] using hdiff 5 3 (by decide)
           (by dsimp [At]; rw [quasiConservativeJacobian_def]; rfl)
           (by dsimp [A]; rw [jacobianA_def]; rfl)
       · simp only [e₃, ite_eq_right hc, mul_zero, add_zero]
         exact hMt_eq 5 c (Or.inr (Or.inl ⟨rfl, hc⟩))) |
      (by_cases hc : c = 4
       · subst hc; simpa [e₄] using hdiff 6 4 (by decide)
           (by dsimp [At]; rw [quasiConservativeJacobian_def]; rfl)
           (by dsimp [A]; rw [jacobianA_def]; rfl)
       · simp only [e₄, ite_eq_right hc, mul_zero, add_zero]
         exact hMt_eq 6 c (Or.inr (Or.inr ⟨rfl, hc⟩)))
  change (X - C v₁) ^ 2 * Mt.det = X ^ 2 * M.det
  rw [hQ₁, hQ, hM, hM₁]
  change (X - C v₁) ^ 2 * ((X - C 0) * ((X - C 0) * Q.det)) =
    X ^ 2 * ((X - C v₁) * ((X - C v₁) * M₂.det))
  rw [← hQ'', hQ''_eq]; simp only [C_0, sub_zero]; ring

/-- Exact characteristic polynomial factorization:
`det(X I - Ã) = X^2 (X - v₁) P_K((X - v₁)^2)`. -/
theorem charpoly_quasiConservativeJacobian {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (quasiConservativeJacobian kH n v₁ v₂ a F).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C v₁) *
        (kH • acousticTensor n a F).charpoly.comp ((Polynomial.X - Polynomial.C v₁) ^ 2) := by
  have hrel := charpoly_quasiConservative_rel kH n v₁ v₂ a F
  rw [charpoly_jacobianA kH hn v₁ v₂ a F hb] at hrel
  apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero v₁)); rw [hrel]; ring

private lemma quasiConservative_mulVec_lt3 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 7 → ℝ)
    {r : Fin 7} (hr : r.1 < 3) :
    (quasiConservativeJacobian kH n v₁ v₂ a F).mulVec w r =
      (jacobianA kH n v₁ v₂ a F).mulVec w r := by
  simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [quasiConservativeJacobian_def, Matrix.of_apply]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> fin_cases c <;> rfl

private lemma quasiConservative_mulVec_3456 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 7 → ℝ) :
    (quasiConservativeJacobian kH n v₁ v₂ a F).mulVec w 3 = 0 ∧
    (quasiConservativeJacobian kH n v₁ v₂ a F).mulVec w 4 = 0 ∧
    (quasiConservativeJacobian kH n v₁ v₂ a F).mulVec w 5 =
      (F 0 0 * v₂ - F 1 0 * v₁) * w 0 + F 1 0 * w 1 - F 0 0 * w 2 - v₂ * w 3 + v₁ * w 5 ∧
    (quasiConservativeJacobian kH n v₁ v₂ a F).mulVec w 6 =
      (F 0 1 * v₂ - F 1 1 * v₁) * w 0 + F 1 1 * w 1 - F 0 1 * w 2 - v₂ * w 4 + v₁ * w 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mulVec, dotProduct, sum_univ_seven, quasiConservativeJacobian_def,
      Matrix.of_apply, jacobianA_def]; ring)

/-- Along `v₁ = 0` with `v₂ ≠ 0`, every `0`-eigenvector `w` of `Ã` satisfies `F₀₁ w₃ = F₀₀ w₄`. -/
theorem quasiConservative_zero_eigenvector_v1_zero {m : ℕ} (kH n : ℝ) {v₂ : ℝ} (hv₂ : v₂ ≠ 0)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) {w : Fin 7 → ℝ}
    (hw : (quasiConservativeJacobian kH n 0 v₂ a F).mulVec w = 0) : F 0 1 * w 3 = F 0 0 * w 4 := by
  have h0 := congr_fun hw 0; have h5 := congr_fun hw 5; have h6 := congr_fun hw 6
  have ht := quasiConservative_mulVec_3456 kH n 0 v₂ a F w
  rw [Pi.zero_apply, quasiConservative_mulVec_lt3 kH n 0 v₂ a F w (by decide),
    mulVec7_row (jacA_row03456 kH n 0 v₂ a F).1] at h0
  rw [Pi.zero_apply, ht.2.2.1] at h5; rw [Pi.zero_apply, ht.2.2.2] at h6
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination -F 0 1 * h5 + F 0 0 * h6 +
      (F 0 1 * F 1 0 - F 0 0 * F 1 1) * (by linarith : w 1 = 0))).resolve_left hv₂)

/-- Along `v₂ = 0`, when `n ≠ 0`, `∀ i, bᵢ ≠ 0`, `det(v₁² I - kH K) ≠ 0`, `Ã(v₁, 0)` has a
`0`-eigenvector with `w₃ = 0, w₄ = 1`. -/
theorem quasiConservative_zero_eigenvector_v2_zero {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0)
    (hdet : (kH • acousticTensor n a F).charpoly.eval (v₁ ^ 2) ≠ 0) :
    ∃ w : Fin 7 → ℝ, (quasiConservativeJacobian kH n v₁ 0 a F).mulVec w = 0 ∧
      w 3 = 0 ∧ w 4 = 1 := by
  let K := acousticTensor n a F; let Δ : ℝ := (kH • K).charpoly.eval (v₁ ^ 2)
  have hΔ_ne : Δ ≠ 0 := hdet
  have hΔ : Δ = (v₁ ^ 2 - kH * K 0 0) * (v₁ ^ 2 - kH * K 1 1) - (kH * K 0 1) * (kH * K 1 0) := by
    dsimp only [Δ, K]; rw [Matrix.eval_charpoly, Matrix.det_fin_two]; simp
  let x := ((v₁ ^ 2 - kH * K 1 1) * jacA25 kH n a F + (kH * K 0 1) * jacA35 kH n a F) / Δ
  let y := (-(kH * K 1 0) * jacA25 kH n a F - (v₁ ^ 2 - kH * K 0 0) * jacA35 kH n a F) / Δ
  let w : Fin 7 → ℝ := ![x, 0, v₁ * y, 0, 1, F 1 0 * x + F 0 0 * y, F 1 1 * x + F 0 1 * y]
  have htail := quasiConservative_mulVec_3456 kH n v₁ 0 a F w
  have hx : (v₁ ^ 2 - kH * K 0 0) * x + (kH * K 0 1) * y = jacA25 kH n a F := by
    dsimp only [x, y]; field_simp [hΔ_ne]; rw [hΔ]; ring
  have hy : (kH * K 1 0) * x + (v₁ ^ 2 - kH * K 1 1) * y = -jacA35 kH n a F := by
    dsimp only [x, y]; field_simp [hΔ_ne]; rw [hΔ]; ring
  refine ⟨w, ?_, by simp [w, vec7_3], by simp [w, vec7_4]⟩; ext r; rw [Pi.zero_apply]
  rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [quasiConservative_mulVec_lt3 kH n v₁ 0 a F w (by decide),
      mulVec7_row (jacA_row03456 kH n v₁ 0 a F).1]; dsimp only [w]; rw [vec7_1]; ring
  · rw [quasiConservative_mulVec_lt3 kH n v₁ 0 a F w (by decide), jacobianA_mulVec_1]
    dsimp only [w]; rw [vec7_0, vec7_1, vec7_3, vec7_4, vec7_5, vec7_6]
    linear_combination x * acousticTensor_zero_zero_eq kH hn a F hb -
      y * acousticTensor_zero_one_eq kH hn a F hb - hx
  · rw [quasiConservative_mulVec_lt3 kH n v₁ 0 a F w (by decide),
      mulVec7_row (jacA_row12 kH n v₁ 0 a F).2]
    dsimp only [w]; rw [vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6]
    linear_combination x * acousticTensor_sum_A36_A37_row1 kH hn a F hb -
      y * acousticTensor_sum_A36_A37_row0 kH hn a F hb + hy
  all_goals first | exact htail.1 | exact htail.2.1 |
    (rw [htail.2.2.1]; dsimp only [w]; rw [vec7_0, vec7_1, vec7_2, vec7_3, vec7_5]; ring) |
    (rw [htail.2.2.2]; dsimp only [w]; rw [vec7_0, vec7_1, vec7_2, vec7_4, vec7_6]; ring)

/-- Under non-degeneracy (`n ≠ 0, kH ≠ 0, ∀ i, bᵢ ≠ 0, det K ≠ 0`), a `0`-eigenvector branch
of `Ã(v₁, 0)` with `w₃ = 0, w₄ = 1` exists near `v₁ = 0`. -/
theorem quasiConservative_zero_eigenvector_branch_near_zero {m : ℕ} {kH n : ℝ} (hkH : kH ≠ 0)
    (hn : n ≠ 0) (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) (hK : (acousticTensor n a F).det ≠ 0) :
    ∃ δ > 0, ∀ v₁ : ℝ, |v₁| < δ →
      ∃ w : Fin 7 → ℝ, (quasiConservativeJacobian kH n v₁ 0 a F).mulVec w = 0 ∧
        w 3 = 0 ∧ w 4 = 1 ∧ F 0 1 * w 3 - F 0 0 * w 4 = -F 0 0 := by
  have hf0 : (kH • acousticTensor n a F).charpoly.eval ((0 : ℝ) ^ 2) ≠ 0 := by
    simp only [sq, mul_zero, Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.diagonal_zero,
      zero_sub, Matrix.det_fin_two, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show -(kH * acousticTensor n a F 0 0) * -(kH * acousticTensor n a F 1 1) -
        -(kH * acousticTensor n a F 0 1) * -(kH * acousticTensor n a F 1 0) =
        kH ^ 2 * (acousticTensor n a F).det by rw [Matrix.det_fin_two]; ring]
    exact mul_ne_zero (pow_ne_zero 2 hkH) hK
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (((Polynomial.continuous
    (kH • acousticTensor n a F).charpoly).comp (continuous_pow 2)).continuousAt.eventually_ne hf0)
  refine ⟨δ, hδ, fun v₁ hv₁ ↦ ?_⟩
  obtain ⟨w, hw, hw3, hw4⟩ := quasiConservative_zero_eigenvector_v2_zero kH hn v₁ a F hb
    (hball (by simpa [Real.dist_eq] using hv₁))
  exact ⟨w, hw, hw3, hw4, by rw [hw3, hw4]; ring⟩

/-- No map `w : ℝ × ℝ → Fin 7 → ℝ` continuous at `(0, 0)` selects `0`-eigenvectors of `Ã` near
`(0, 0)` with `c ≤ |F₀₁ w(v₁, 0)₃ - F₀₀ w(v₁, 0)₄|` (`c > 0`) for `v₁ ≠ 0`. -/
theorem quasiConservative_eigenvector_discontinuity {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℝ × ℝ → Fin 7 → ℝ) (U : Set (ℝ × ℝ)) (hU : U ∈ 𝓝 (0, 0))
    (heig : ∀ p ∈ U, (quasiConservativeJacobian kH n p.1 p.2 a F).mulVec (w p) = 0)
    (c : ℝ) (hc : 0 < c) (hbranch : ∀ v₁ : ℝ, v₁ ≠ 0 → (v₁, 0) ∈ U →
      c ≤ |F 0 1 * w (v₁, 0) 3 - F 0 0 * w (v₁, 0) 4|) : ¬ ContinuousAt w (0, 0) := by
  intro hw
  let g : ℝ × ℝ → ℝ := fun p ↦ F 0 1 * w p 3 - F 0 0 * w p 4
  have hg : ContinuousAt g (0, 0) := (continuousAt_const.mul (continuousAt_pi.mp hw 3)).sub
    (continuousAt_const.mul (continuousAt_pi.mp hw 4))
  let u : ℕ → ℝ × ℝ := fun k ↦ (0, 1 / ((k : ℝ) + 1))
  let v : ℕ → ℝ × ℝ := fun k ↦ (1 / ((k : ℝ) + 1), 0)
  have hu : Filter.Tendsto u Filter.atTop (𝓝 (0, 0)) := by
    rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Filter.Tendsto v Filter.atTop (𝓝 (0, 0)) := by
    rw [nhds_prod_eq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk tendsto_const_nhds
  have hg0 : g (0, 0) = 0 := tendsto_nhds_unique (hg.tendsto.comp hu) (tendsto_const_nhds.congr'
    (((hu.eventually hU).mono fun k hk ↦ sub_eq_zero.mpr (quasiConservative_zero_eigenvector_v1_zero
      kH n (by positivity) a F (heig _ hk))).mono fun k hk ↦ hk.symm))
  obtain ⟨k, hlt, hkU⟩ := (((hg.abs.tendsto.comp hv).eventually
    (gt_mem_nhds (by simpa [hg0] using hc))).and (hv.eventually hU)).exists
  dsimp only [Function.comp_def, g, v] at hlt
  linarith [hbranch (1 / ((k : ℝ) + 1)) (by positivity) hkU]

/-! ### 3. Appendix C Split Velocity Jacobians `A₁₁` and `B₁₁` -/

private lemma splitVelocityJacobian_mulVec_012 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 3 → ℝ) :
    (splitVelocityJacobian kH n v₁ v₂ a F).mulVec w 0 = w 1 ∧
    (splitVelocityJacobian kH n v₁ v₂ a F).mulVec w 1 =
      (kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)) - v₁ ^ 2) * w 0 +
        (2 * v₁) * w 1 ∧
    (splitVelocityJacobian kH n v₁ v₂ a F).mulVec w 2 =
      (kH * (∑ i : Fin m, let b := matVec2 F (a i)
          n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂) * w 0 +
        v₂ * w 1 + v₁ * w 2 := by
  have ⟨hr0, hr1, hr2⟩ : splitVelocityJacobian kH n v₁ v₂ a F 0 = ![0, 1, 0] ∧
      splitVelocityJacobian kH n v₁ v₂ a F 1 = ![kH * ∑ i : Fin m,
          stiffnessParallel n (a i) (matVec2 F (a i)) - v₁ ^ 2, 2 * v₁, 0] ∧
      splitVelocityJacobian kH n v₁ v₂ a F 2 = ![kH * (∑ i : Fin m, let b := matVec2 F (a i)
          n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂, v₂, v₁] := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext c; rw [splitVelocityJacobian_def]; fin_cases c <;> rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr0, vec3_0, vec3_1, vec3_2]; ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr1, vec3_0, vec3_1, vec3_2]; ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr2, vec3_0, vec3_1, vec3_2]

/-- Shear eigenvector `[0, 0, 1]ᵀ` of `A₁₁` for eigenvalue `v₁`. -/
theorem splitVelocityJacobian_mulVec_v1 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (splitVelocityJacobian kH n v₁ v₂ a F).mulVec ![0, 0, 1] = v₁ • ![0, 0, 1] := by
  have h := splitVelocityJacobian_mulVec_012 kH n v₁ v₂ a F ![0, 0, 1]
  ext r; rw [Pi.smul_apply, smul_eq_mul]
  rcases fin3_eq r with rfl | rfl | rfl <;> simp [h.1, h.2.1, h.2.2]

/-- Repaired acoustic eigenvectors `appCEigvecRepaired` of `A₁₁` satisfy
`A₁₁ *ᵥ r = appCEigvalRepaired • r`. -/
theorem splitVelocityJacobian_mulVec_repaired {m : ℕ} (kH n v₁ v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : s = 1 ∨ s = -1) (hkH : 0 ≤ kH)
    (hA : 0 < ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)))
    (hb0 : ∀ i, matVec2 F (a i) 0 ≠ 0) :
    (splitVelocityJacobian kH n v₁ v₂ a F).mulVec (appCEigvecRepaired kH n v₁ v₂ s a F) =
      appCEigvalRepaired kH n v₁ s a F • appCEigvecRepaired kH n v₁ v₂ s a F := by
  set sumA := ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq_kHA : Real.sqrt (kH * sumA) ^ 2 = kH * sumA := Real.sq_sqrt (mul_nonneg hkH hA.le)
  have hsq_kH : Real.sqrt kH ^ 2 = kH := Real.sq_sqrt hkH
  have hsqrt_A_ne : Real.sqrt sumA ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
  have hsc : (∑ i : Fin m, let b := matVec2 F (a i)
      n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) = ∑ i : Fin m,
      let b := matVec2 F (a i); (b 1 / b 0) * stiffnessParallel n (a i) b :=
    (sum_stiffnessParallel_mul_div hb0).symm.trans (Finset.sum_congr rfl fun i _ ↦ by ring)
  have h := splitVelocityJacobian_mulVec_012 kH n v₁ v₂ a F (appCEigvecRepaired kH n v₁ v₂ s a F)
  ext r; rw [Pi.smul_apply, smul_eq_mul]; rcases fin3_eq r with rfl | rfl | rfl
  · rw [h.1, appCEigvecRepaired_def, vec3_0, vec3_1]; ring
  · rw [h.2.1, appCEigvecRepaired_def, appCEigvalRepaired_def, vec3_0, vec3_1]
    change (kH * sumA - v₁ ^ 2) * 1 + 2 * v₁ * (v₁ + s * Real.sqrt (kH * sumA)) =
      (v₁ + s * Real.sqrt (kH * sumA)) * (v₁ + s * Real.sqrt (kH * sumA))
    linear_combination -s ^ 2 * hsq_kHA - (kH * sumA) * hs2
  · rw [h.2.2, hsc, appCEigvecRepaired_def, appCEigvalRepaired_def, vec3_0, vec3_1, vec3_2]
    set sumCross := ∑ i : Fin m,
      let b := matVec2 F (a i); (b 1 / b 0) * stiffnessParallel n (a i) b
    change (kH * sumCross - v₁ * v₂) * 1 + v₂ * (v₁ + s * Real.sqrt (kH * sumA)) +
        v₁ * (v₂ + s * Real.sqrt kH * sumCross / Real.sqrt sumA) =
      (v₁ + s * Real.sqrt (kH * sumA)) * (v₂ + s * Real.sqrt kH * sumCross / Real.sqrt sumA)
    rw [Real.sqrt_mul hkH sumA]; field_simp
    linear_combination -sumCross * Real.sqrt sumA *
      (by rw [hs2, hsq_kH, one_mul] : s ^ 2 * Real.sqrt kH ^ 2 = kH)

/-- `B₁₁` is the top-left 3x3 mass-momentum block of the `y`-direction Jacobian `B`. -/
theorem splitVelocityJacobianY_eq_topLeft_jacobianB {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 3) :
    splitVelocityJacobianY kH n v₁ v₂ a F r c =
      jacobianB kH n v₁ v₂ a F ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
  rw [splitVelocityJacobianY_def, jacobianB_def]
  fin_cases r <;> fin_cases c <;> rfl

private lemma splitVelocityJacobianY_mulVec_012 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 3 → ℝ) :
    (splitVelocityJacobianY kH n v₁ v₂ a F).mulVec w 0 = w 2 ∧
    (splitVelocityJacobianY kH n v₁ v₂ a F).mulVec w 1 =
      (kH * (∑ i : Fin m, let b := matVec2 F (a i)
          n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂) * w 0 +
        v₂ * w 1 + v₁ * w 2 ∧
    (splitVelocityJacobianY kH n v₁ v₂ a F).mulVec w 2 =
      (kH * ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i)) - v₂ ^ 2) * w 0 +
        (2 * v₂) * w 2 := by
  have ⟨hr0, hr1, hr2⟩ : splitVelocityJacobianY kH n v₁ v₂ a F 0 = ![0, 0, 1] ∧
      splitVelocityJacobianY kH n v₁ v₂ a F 1 = ![kH * (∑ i : Fin m, let b := matVec2 F (a i)
          n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂, v₂, v₁] ∧
      splitVelocityJacobianY kH n v₁ v₂ a F 2 = ![kH * ∑ i : Fin m,
          stiffnessParallelY n (a i) (matVec2 F (a i)) - v₂ ^ 2, 0, 2 * v₂] := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext c; rw [splitVelocityJacobianY_def]; fin_cases c <;> rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr0, vec3_0, vec3_1, vec3_2]; ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr1, vec3_0, vec3_1, vec3_2]
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr2, vec3_0, vec3_1, vec3_2]; ring

/-- Shear eigenvector `[0, 1, 0]ᵀ` of `B₁₁` for eigenvalue `v₂`. -/
theorem splitVelocityJacobianY_mulVec_v2 {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (splitVelocityJacobianY kH n v₁ v₂ a F).mulVec ![0, 1, 0] = v₂ • ![0, 1, 0] := by
  have h := splitVelocityJacobianY_mulVec_012 kH n v₁ v₂ a F ![0, 1, 0]
  ext r; rw [Pi.smul_apply, smul_eq_mul]
  rcases fin3_eq r with rfl | rfl | rfl <;> simp [h.1, h.2.1, h.2.2]

/-- Acoustic eigenvectors `appCYEigvec` of `B₁₁` satisfy `B₁₁ *ᵥ r = appCYEigval • r`. -/
theorem splitVelocityJacobianY_mulVec_repaired {m : ℕ} (kH n v₁ v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : s = 1 ∨ s = -1) (hkH : 0 ≤ kH)
    (hAy : 0 < ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) :
    (splitVelocityJacobianY kH n v₁ v₂ a F).mulVec (appCYEigvec kH n v₁ v₂ s a F) =
      appCYEigval kH n v₂ s a F • appCYEigvec kH n v₁ v₂ s a F := by
  set sumAy := ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))
  set sumCross := ∑ i : Fin m,
    let b := matVec2 F (a i); n * (b 0 * b 1) * compression (a i) b ^ (n - 1)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq_kHA : Real.sqrt (kH * sumAy) ^ 2 = kH * sumAy := Real.sq_sqrt (mul_nonneg hkH hAy.le)
  have hsq_kH : Real.sqrt kH ^ 2 = kH := Real.sq_sqrt hkH
  have hsqrt_Ay_ne : Real.sqrt sumAy ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAy)
  have h := splitVelocityJacobianY_mulVec_012 kH n v₁ v₂ a F (appCYEigvec kH n v₁ v₂ s a F)
  ext r; rw [Pi.smul_apply, smul_eq_mul]; rcases fin3_eq r with rfl | rfl | rfl
  · rw [h.1, appCYEigvec_def, vec3_0, vec3_2]; ring
  · rw [h.2.1, appCYEigvec_def, appCYEigval_def, vec3_0, vec3_1, vec3_2]
    change (kH * sumCross - v₁ * v₂) * 1 +
        v₂ * (v₁ + s * Real.sqrt kH * sumCross / Real.sqrt sumAy) +
        v₁ * (v₂ + s * Real.sqrt (kH * sumAy)) =
      (v₂ + s * Real.sqrt (kH * sumAy)) * (v₁ + s * Real.sqrt kH * sumCross / Real.sqrt sumAy)
    rw [Real.sqrt_mul hkH sumAy]; field_simp
    linear_combination -sumCross * Real.sqrt sumAy *
      (by rw [hs2, hsq_kH, one_mul] : s ^ 2 * Real.sqrt kH ^ 2 = kH)
  · rw [h.2.2, appCYEigvec_def, appCYEigval_def, vec3_0, vec3_2]
    change (kH * sumAy - v₂ ^ 2) * 1 + 2 * v₂ * (v₂ + s * Real.sqrt (kH * sumAy)) =
      (v₂ + s * Real.sqrt (kH * sumAy)) * (v₂ + s * Real.sqrt (kH * sumAy))
    linear_combination -s ^ 2 * hsq_kHA - (kH * sumAy) * hs2

/-- The three eigenvectors `[0, 1, 0]ᵀ` and `appCYEigvec (s = ±1)` of `B₁₁` are linearly
independent over `ℝ` whenever `kH > 0` and `∑ᵢ Aᵢ^y > 0`. -/
theorem linearIndependent_splitVelocityJacobianY_eigenvectors {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hkH : 0 < kH) (hAy : 0 < ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) :
    LinearIndependent ℝ ![(![0, 1, 0] : Fin 3 → ℝ),
      appCYEigvec kH n v₁ v₂ 1 a F, appCYEigvec kH n v₁ v₂ (-1) a F] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congr_fun hg 0; have h1 := congr_fun hg 1; have h2 := congr_fun hg 2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three,
    vec3_0, vec3_1, vec3_2, appCYEigvec_def, appCYEigval_def] at h0 h1 h2
  have hpos : 0 < Real.sqrt (kH * ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) :=
    Real.sqrt_pos.mpr (mul_pos hkH hAy)
  have hg12 : g 1 + g 2 = 0 := by linear_combination h0
  have hsub : (g 1 - g 2) *
      Real.sqrt (kH * ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) = 0 := by
    linear_combination h2 - v₂ * hg12
  have hg1_eq_g2 : g 1 = g 2 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hpos.ne')
  have hg1 : g 1 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  have hg0 : g 0 = 0 := by rw [hg1, hg2] at h1; linear_combination h1
  intro i; rcases fin3_eq i with rfl | rfl | rfl <;> assumption

/-! ### 4. Counterexample Disproof Theorems (Standard Lean Axioms Only) -/

private lemma rpow_half_of_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ ((3 / 2 : ℝ) - 1) = x := by
  rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hx]
private lemma sum_filter_lt_fin1 (f : Fin 1 → Fin 1 → ℝ) :
    (∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ i < j), f i j) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j; simp at hj
private lemma csqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  simp [show (x + x) / 2 = x by ring]

private lemma diag45_contact {u v r : ℝ} (hr : 0 ≤ r) (hsq : u ^ 2 + v ^ 2 = r ^ 2) :
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 4 / 5]; let a := vec2 u v
    matVec2 F a 0 = 4 / 5 * u ∧ matVec2 F a 1 = 4 / 5 * v ∧ ‖a‖ = r ∧
      ‖matVec2 F a‖ = 4 / 5 * r ∧ compression a (matVec2 F a) = 1 / 5 * r := by
  intro F a
  have hb0 : matVec2 F a 0 = 4 / 5 * u := by rw [matVec2_zero]; simp [a, F]
  have hb1 : matVec2 F a 1 = 4 / 5 * v := by rw [matVec2_one]; simp [a, F]
  have hna : ‖a‖ = r := norm_eq_of_sq hr (by simp [a, hsq])
  have hnb : ‖matVec2 F a‖ = 4 / 5 * r :=
    norm_eq_of_sq (by positivity) (by rw [hb0, hb1]; linear_combination (16 / 25 : ℝ) * hsq)
  exact ⟨hb0, hb1, hna, hnb, by rw [compression_def, hna, hnb,
    show r - 4 / 5 * r = 1 / 5 * r by ring, max_eq_left (by positivity)]⟩

private lemma diag45_unit {u v : ℝ} (hsq : u ^ 2 + v ^ 2 = 25) :
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 4 / 5]; let a := vec2 u v
    matVec2 F a 0 = 4 / 5 * u ∧ matVec2 F a 1 = 4 / 5 * v ∧ ‖matVec2 F a‖ = 4 ∧
      compression a (matVec2 F a) = 1 ∧
      stiffnessParallel (3 / 2) a (matVec2 F a) = 24 / 25 * u ^ 2 ∧
      stiffnessTransverse (3 / 2) a (matVec2 F a) = 4 / 25 * u ^ 2 := by
  intro F a; obtain ⟨hb0, hb1, _, hnb, hxi⟩ := diag45_contact (u := u) (v := v) (r := 5)
    (by norm_num) (by linarith)
  norm_num at hnb hxi
  exact ⟨hb0, hb1, hnb, hxi, by rw [stiffnessParallel_def, hb0, hxi, Real.one_rpow]; ring,
    by rw [stiffnessTransverse_def, hb0, hnb, hxi, Real.one_rpow]; ring⟩

/-- Counterexample disproof of printed `A_{3,7}` (`main_text.tex:1134`, `‖b‖²` denominator). -/
theorem disproof_appA_A37_printed :
    ∃ (m : ℕ) (kH n ρ v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ),
      0 < ρ ∧ 0 < kH ∧ n = 3 / 2 ∧ 0 < F.det ∧
      (∀ i, 0 < compression (a i) (matVec2 F (a i))) ∧
      (∀ i, matVec2 F (a i) ≠ 0) ∧ (∀ i, matVec2 F (a i) 0 ≠ 0) ∧
      (∀ i, ‖matVec2 F (a i)‖ ≠ 1) ∧ jacA37Printed kH n a F ≠ jacA37 kH n a F ∧
      lam = acousticEigenvalue kH n v₁ a F 1 1 ∧ appAGcal kH n v₁ a F lam ≠ 0 ∧
      ((jacobianAPrinted kH n v₁ v₂ a F).map Complex.ofReal).mulVec (appARj kH n v₁ v₂ a F lam) ≠
        lam • appARj kH n v₁ v₂ a F lam := by
  let a : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![vec2 3 4]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 4 / 5]
  let lam : ℂ := Complex.sqrt ((216 / 25 : ℝ) : ℂ)
  obtain ⟨hb0_r, hb1_r, hnb, hxi, hA0, hB0⟩ := diag45_unit (u := 3) (v := 4) (by norm_num)
  norm_num at hA0 hB0
  have hb0 : matVec2 F (vec2 3 4) 0 = 12 / 5 := by rw [hb0_r]; norm_num
  have hb1 : matVec2 F (vec2 3 4) 1 = 16 / 5 := by rw [hb1_r]; norm_num
  have ha0 : a 0 = vec2 3 4 := rfl
  have hb_ne : ∀ i : Fin 1, matVec2 F (a i) ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [Fin.eq_zero i, ha0, hnb]; norm_num)
  have hdisc : acousticDiscriminant (3 / 2) a F = (252 / 25) ^ 2 := by
    rw [acousticDiscriminant_def, sum_filter_lt_fin1, Fin.sum_univ_one, ha0, hA0, hB0]; norm_num
  have hlam_eq : lam = acousticEigenvalue 1 (3 / 2) 0 a F 1 1 := by
    rw [acousticEigenvalue_def, Fin.sum_univ_one, ha0, hA0, hB0, hdisc,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 252 / 25)]; simp [lam]; ring_nf
  have hlam_sq : lam ^ 2 = (216 / 25 : ℂ) := by dsimp only [lam]; rw [Complex.sq_sqrt]; norm_num
  have hG_ne : appAGcal 1 (3 / 2) 0 a F lam ≠ 0 := by
    rw [appAGcal_def, Fin.sum_univ_one]; dsimp only
    rw [ha0, hA0, hB0, hnb, hb0, hb1, Complex.ofReal_zero, sub_zero, hlam_sq]; push_cast; norm_num
  have heig := jacobianA_mulVec_appARj 1 (by norm_num) 0 0 a F hb_ne (by
    rw [Complex.ofReal_zero, sub_zero, show lam ^ 4 = (lam ^ 2) ^ 2 by ring, hlam_sq,
      acousticTensor_trace _ a F hb_ne, acousticTensor_det _ a F hb_ne, sum_filter_lt_fin1]
    simp only [Fin.sum_univ_one, ha0]
    rw [hA0, hB0]; push_cast; norm_num) hG_ne
  have ⟨h37_pr, h37_ex⟩ :
      jacA37Printed 1 (3 / 2) a F = -(4176 / 125) ∧ jacA37 1 (3 / 2) a F = -(1044 / 125) := by
    constructor <;> [rw [jacA37Printed_def]; rw [jacA37_def]] <;>
      (rw [Fin.sum_univ_one]; dsimp only; rw [ha0, vec2_one, hb0, hb1, hnb, hxi, Real.one_rpow]
       norm_num)
  refine ⟨1, 1, 3 / 2, 1, 0, 0, a, F, lam, by norm_num, by norm_num, rfl,
    by rw [Matrix.det_fin_two]; simp [F], fun i ↦ by rw [Fin.eq_zero i, ha0, hxi]; norm_num,
    hb_ne, fun i ↦ by rw [Fin.eq_zero i, ha0, hb0]; norm_num,
    fun i ↦ by rw [Fin.eq_zero i, ha0, hnb]; norm_num,
    by rw [h37_pr, h37_ex]; norm_num, hlam_eq, hG_ne, fun heq ↦ ?_⟩
  have h2c : ∀ c : Fin 7, jacobianAPrinted 1 (3 / 2) 0 0 a F 2 c =
      if c = 6 then jacA37Printed 1 (3 / 2) a F else jacobianA 1 (3 / 2) 0 0 a F 2 c :=
    fun c ↦ by rw [jacobianAPrinted_def, Matrix.of_apply]; simp
  have h0 : ((jacA37Printed 1 (3 / 2) a F : ℂ) - jacA37 1 (3 / 2) a F) *
      appARj 1 (3 / 2) 0 0 a F lam 6 = 0 := by
    have h2 := congr_fun heq 2; have h2e := congr_fun heig 2
    simp only [Matrix.mulVec, dotProduct, sum_univ_seven, Matrix.map_apply, h2c, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] at h2 h2e
    rw [show jacobianA 1 (3 / 2) 0 0 a F 2 6 = jacA37 1 (3 / 2) a F by rw [jacobianA_def]; rfl]
      at h2e
    linear_combination h2 - h2e
  rw [show appARj 1 (3 / 2) 0 0 a F lam 6 = (4 / 5 : ℂ) by rw [appARj_def, vec7_6]; simp [F],
    h37_pr, h37_ex] at h0; norm_num at h0

/-- Counterexample disproof of printed `r₁, r₂, r₃` in Appendix A (`main_text.tex:1140-1184`). -/
theorem disproof_appA_r1_r2_r3_printed :
    ∃ (kH n ρ v₁ v₂ : ℝ) (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℝ),
      0 < ρ ∧ 0 < kH ∧ n = 3 / 2 ∧ 0 < F.det ∧
      (∀ i, 0 < compression (a i) (matVec2 F (a i))) ∧
      (∀ i, matVec2 F (a i) ≠ 0) ∧ (∀ i, matVec2 F (a i) 0 ≠ 0) ∧ (∀ i, a i 0 ≠ 0) ∧
      appACcal kH n a F ≠ 0 ∧
      (jacobianA kH n v₁ v₂ a F).mulVec (appAR1Printed kH n v₁ v₂ a F) ≠
        v₁ • appAR1Printed kH n v₁ v₂ a F ∧
      (jacobianA kH n v₁ v₂ a F).mulVec (appAR2Printed n a F) ≠ v₁ • appAR2Printed n a F ∧
      (jacobianA kH n v₁ v₂ a F).mulVec (appAR3Printed n a F) ≠ v₁ • appAR3Printed n a F := by
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![vec2 5 0, vec2 3 4, vec2 (-12) 16]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 4 / 5]
  obtain ⟨hb00_r, hb01_r, hnb0_r, hxi0_r, _, _⟩ := diag45_unit (u := 5) (v := 0) (by norm_num)
  obtain ⟨hb10_r, hb11_r, hnb1_r, hxi1_r, _, _⟩ := diag45_unit (u := 3) (v := 4) (by norm_num)
  obtain ⟨hb20_r, hb21_r, _, hnb2_r, hxi2_r⟩ := diag45_contact (u := -12) (v := 16) (r := 20)
    (by norm_num) (by norm_num)
  have hnb0 : ‖matVec2 F (vec2 5 0)‖ = 4 := hnb0_r
  have hxi0 : compression (vec2 5 0) (matVec2 F (vec2 5 0)) = 1 := hxi0_r
  have hnb1 : ‖matVec2 F (vec2 3 4)‖ = 4 := hnb1_r
  have hxi1 : compression (vec2 3 4) (matVec2 F (vec2 3 4)) = 1 := hxi1_r
  have hnb2 : ‖matVec2 F (vec2 (-12) 16)‖ = 16 := by rw [hnb2_r]; norm_num
  have hxi2 : compression (vec2 (-12) 16) (matVec2 F (vec2 (-12) 16)) = 4 := by
    rw [hxi2_r]; norm_num
  have hb00 : matVec2 F (vec2 5 0) 0 = 4 := by rw [hb00_r]; norm_num
  have hb01 : matVec2 F (vec2 5 0) 1 = 0 := by rw [hb01_r]; norm_num
  have hb10 : matVec2 F (vec2 3 4) 0 = 12 / 5 := by rw [hb10_r]; norm_num
  have hb11 : matVec2 F (vec2 3 4) 1 = 16 / 5 := by rw [hb11_r]; norm_num
  have hb20 : matVec2 F (vec2 (-12) 16) 0 = -(48 / 5) := by rw [hb20_r]; norm_num
  have hb21 : matVec2 F (vec2 (-12) 16) 1 = 64 / 5 := by rw [hb21_r]; norm_num
  have ha0 : a 0 = vec2 5 0 := rfl; have ha1 : a 1 = vec2 3 4 := rfl
  have ha2 : a 2 = vec2 (-12) 16 := rfl
  have hrp2 : (4 : ℝ) ^ ((3 / 2 : ℝ) - 1) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, rpow_half_of_sq (by norm_num)]
  have ⟨hA24, hA25, hA26, hA27, hA35, hA37⟩ :
      jacA24 2 (3 / 2) a F = -(13972 / 125) ∧ jacA25 2 (3 / 2) a F = 9672 / 125 ∧
      jacA26 2 (3 / 2) a F = 46872 / 125 ∧ jacA27 2 (3 / 2) a F = -(66528 / 125) ∧
      jacA35 2 (3 / 2) a F = -(40128 / 125) ∧ jacA37 2 (3 / 2) a F = 64728 / 125 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | rw [jacA24_def] | rw [jacA25_def] | rw [jacA26_def] |
        rw [jacA27_def] | rw [jacA35_def] | rw [jacA37_def]) <;>
      (rw [Fin.sum_univ_three]; dsimp only; rw [ha0, ha1, ha2, hb00, hb01, hb10, hb11, hb20, hb21,
        hnb0, hnb1, hnb2, hxi0, hxi1, hxi2, Real.one_rpow, hrp2]; simp only [vec2_zero, vec2_one]
       norm_num)
  refine ⟨2, 3 / 2, 1, 0, 0, a, F, by norm_num, by norm_num, rfl,
    by rw [Matrix.det_fin_two]; simp [F],
    fun i ↦ by rcases fin3_eq i with rfl | rfl | rfl <;>
      [rw [ha0, hxi0]; rw [ha1, hxi1]; rw [ha2, hxi2]] <;> norm_num,
    fun i ↦ norm_ne_zero_iff.mp (by rcases fin3_eq i with rfl | rfl | rfl <;>
      [rw [ha0, hnb0]; rw [ha1, hnb1]; rw [ha2, hnb2]] <;> norm_num),
    fun i ↦ by rcases fin3_eq i with rfl | rfl | rfl <;>
      [rw [ha0, hb00]; rw [ha1, hb10]; rw [ha2, hb20]] <;> norm_num,
    fun i ↦ by rcases fin3_eq i with rfl | rfl | rfl <;> simp [a],
    by rw [appACcal_def, hA25, hA27, hA35, hA37]; norm_num, fun heq ↦ ?_, fun heq ↦ ?_,
    fun heq ↦ ?_⟩
  · have h1 := congr_fun heq 1; rw [jacobianA_mulVec_1] at h1
    rw [appAR1Printed_def, appADcal_def, appAEcalPrinted_def, appACcal_def, hA25, hA27,
      hA35, hA37] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, stiffnessParallel_def, vec7_0,
      vec7_1, vec7_3, vec7_4, vec7_5, vec7_6, mul_zero, add_zero] at h1
    rw [ha0, ha1, ha2, hb00, hb01, hb10, hb11, hb20, hb21, hxi0, hxi1, hxi2, Real.one_rpow,
      hrp2] at h1
    norm_num at h1
  · have h1 := congr_fun heq 1; rw [jacobianA_mulVec_1] at h1
    rw [appAR2Printed_def, hA24, hA26] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, vec7_0, vec7_1,
      vec7_3, vec7_4, vec7_5, vec7_6, mul_zero, add_zero] at h1
    rw [ha0, ha1, ha2, vec2_zero, hb00, hb01, hb10, hb11, hb20, hb21, hnb0, hnb1, hnb2,
      hxi0, hxi1, hxi2, Real.one_rpow, hrp2] at h1
    norm_num at h1
  · have h1 := congr_fun heq 1; rw [jacobianA_mulVec_1] at h1
    rw [appAR3Printed_def, hA24, hA25] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, vec7_0, vec7_1,
      vec7_3, vec7_4, vec7_5, vec7_6, mul_zero, add_zero] at h1
    rw [ha0, ha1, ha2, vec2_zero, vec2_one, hb00, hb01, hb10, hb11, hb20, hb21, hnb0, hnb1, hnb2,
      hxi0, hxi1, hxi2, Real.one_rpow, hrp2] at h1
    norm_num at h1

/-- Counterexample disproof of `0/0 = 0` for `appARj` on the `F = 0, G_j = 0` branch
(`main_text.tex:1195`). -/
theorem disproof_appA_Fcal_Gcal_zero_branch :
    ∃ (m : ℕ) (kH n ρ v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ),
      0 < ρ ∧ 0 < kH ∧ n = 3 / 2 ∧ 0 < F.det ∧ F 0 1 = 0 ∧ F 1 0 = 0 ∧
      (∀ i, 0 < compression (a i) (matVec2 F (a i))) ∧
      (∀ i, matVec2 F (a i) ≠ 0) ∧ (∀ i, matVec2 F (a i) 0 ≠ 0) ∧
      lam = acousticEigenvalue kH n v₁ a F 1 (-1) ∧
      appAFcal kH n a F = 0 ∧ appAGcal kH n v₁ a F lam = 0 ∧
      ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec
        (appARj kH n v₁ v₂ a F lam) ≠ lam • appARj kH n v₁ v₂ a F lam := by
  let a : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![vec2 5 0]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 4 / 5]
  let lam : ℂ := 2 * Complex.I
  obtain ⟨hb0_r, hb1_r, hnb, hxi, hA0, hB0⟩ := diag45_unit (u := 5) (v := 0) (by norm_num)
  norm_num at hA0 hB0
  have hb0 : matVec2 F (vec2 5 0) 0 = 4 := by rw [hb0_r]; norm_num
  have hb1 : matVec2 F (vec2 5 0) 1 = 0 := by rw [hb1_r]; norm_num
  have ha0 : a 0 = vec2 5 0 := rfl
  have hdisc : acousticDiscriminant (3 / 2) a F = 28 ^ 2 := by
    rw [acousticDiscriminant_def, sum_filter_lt_fin1, Fin.sum_univ_one, ha0, hA0, hB0]; norm_num
  have hlam_eq : lam = acousticEigenvalue 1 (3 / 2) 0 a F 1 (-1) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [acousticEigenvalue_def, Fin.sum_univ_one, ha0, hA0, hB0, hdisc,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28),
      show ((1 / 2 : ℝ) * (24 - 4 + (-1) * 28) : ℝ) = -4 by norm_num,
      show Complex.sqrt ((-4 : ℝ) : ℂ) = 2 * Complex.I by
        rw [Complex.sqrt_eq_real_add_ite]; simp [h4]]; simp [lam]
  have hF0 : appAFcal 1 (3 / 2) a F = 0 := by
    rw [appAFcal_def, Fin.sum_univ_one]; dsimp only; rw [ha0, hb1]; simp
  have hG0 : appAGcal 1 (3 / 2) 0 a F lam = 0 := by
    rw [appAGcal_def, Fin.sum_univ_one]; dsimp only
    rw [ha0, hA0, hB0, hnb, hb0, hb1]; simp [lam]; ring_nf; simp [Complex.I_sq]
  refine ⟨1, 1, 3 / 2, 1, 0, 0, a, F, lam, by norm_num, by norm_num, rfl,
    by rw [Matrix.det_fin_two]; simp [F], by simp [F], by simp [F],
    fun i ↦ by rw [Fin.eq_zero i, ha0, hxi]; norm_num,
    fun i ↦ norm_ne_zero_iff.mp (by rw [Fin.eq_zero i, ha0, hnb]; norm_num),
    fun i ↦ by rw [Fin.eq_zero i, ha0, hb0]; norm_num, hlam_eq, hF0, hG0, fun heq ↦ ?_⟩
  have h1 := congr_fun heq 1
  rw [mulVec7_map_row (jacA_row12 1 (3 / 2) 0 0 a F).1, Pi.smul_apply, smul_eq_mul, appARj_def,
    vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
    show jacA26 1 (3 / 2) a F = 0 by rw [jacA26_def, Fin.sum_univ_one]; dsimp; rw [ha0, hb1]; simp,
    show jacA27 1 (3 / 2) a F = 0 by
      rw [jacA27_def, Fin.sum_univ_one]; dsimp; rw [ha0, vec2_one]; simp,
    Fin.sum_univ_one, ha0, hA0] at h1
  simp [lam] at h1; ring_nf at h1; rw [Complex.I_sq] at h1; norm_num at h1

/-- Counterexample disproof of printed Appendix C eigenvalues and eigenvectors
(`main_text.tex:1250-1251`). -/
theorem disproof_appC_split_eigs_printed :
    ∃ (m : ℕ) (kH n ρ v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℝ),
      0 < ρ ∧ 0 < kH ∧ kH ≠ 1 ∧ n = 3 / 2 ∧ v₂ ≠ 0 ∧ 0 < F.det ∧
      (∀ i, 0 < compression (a i) (matVec2 F (a i))) ∧
      (∀ i, matVec2 F (a i) ≠ 0) ∧ (∀ i, matVec2 F (a i) 0 ≠ 0) ∧
      (0 < ∑ i, stiffnessParallel n (a i) (matVec2 F (a i))) ∧
      ∀ s ∈ ({-1, 1} : Set ℝ),
        (splitVelocityJacobian kH n v₁ v₂ a F).charpoly.eval (appCEigvalPrinted n v₁ s a F) ≠ 0 ∧
        ∀ μ : ℝ, (splitVelocityJacobian kH n v₁ v₂ a F).mulVec (appCEigvecPrinted n v₁ s a F) ≠
          μ • appCEigvecPrinted n v₁ s a F := by
  let a : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![vec2 3 4]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 4 / 5]
  obtain ⟨hb0_r, _, hnb, hxi, hA0, _⟩ := diag45_unit (u := 3) (v := 4) (by norm_num)
  norm_num at hA0
  have hb0 : matVec2 F (vec2 3 4) 0 = 12 / 5 := by rw [hb0_r]; norm_num
  have ha0 : a 0 = vec2 3 4 := rfl
  refine ⟨1, 2, 3 / 2, 1, 0, 1, a, F, by norm_num, by norm_num, by norm_num, rfl,
    by norm_num, by rw [Matrix.det_fin_two]; simp [F],
    fun i ↦ by rw [Fin.eq_zero i, ha0, hxi]; norm_num,
    fun i ↦ norm_ne_zero_iff.mp (by rw [Fin.eq_zero i, ha0, hnb]; norm_num),
    fun i ↦ by rw [Fin.eq_zero i, ha0, hb0]; norm_num,
    by rw [Fin.sum_univ_one, ha0, hA0]; norm_num, fun s hs ↦ ?_⟩
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hlam_sq : appCEigvalPrinted (3 / 2) 0 s a F ^ 2 = 216 / 25 := by
    rw [appCEigvalPrinted_def, Fin.sum_univ_one, ha0, hA0, zero_add, mul_pow, hs2, one_mul,
      Real.sq_sqrt (by norm_num)]
  have hmul :=
    splitVelocityJacobian_mulVec_012 2 (3 / 2) 0 1 a F (appCEigvecPrinted (3 / 2) 0 s a F)
  constructor
  · have hdet : (Matrix.scalar (Fin 3) (appCEigvalPrinted (3 / 2) 0 s a F) -
          splitVelocityJacobian 2 (3 / 2) 0 1 a F).det = appCEigvalPrinted (3 / 2) 0 s a F *
        (appCEigvalPrinted (3 / 2) 0 s a F ^ 2 - 432 / 25) := by
      rw [Matrix.det_fin_three]; simp only [Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, splitVelocityJacobian_def, Matrix.of_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]; rw [Fin.sum_univ_one, ha0, hA0]; ring
    rw [Matrix.eval_charpoly, hdet, hlam_sq]
    exact mul_ne_zero (fun h0 ↦ by rw [h0] at hlam_sq; norm_num at hlam_sq) (by norm_num)
  · intro μ heq; have hrow0 := congr_fun heq 0; have hrow1 := congr_fun heq 1
    rw [hmul.1, appCEigvecPrinted_def] at hrow0; dsimp only at hrow0
    simp only [Pi.smul_apply, smul_eq_mul, vec3_1, vec3_0, mul_one] at hrow0
    rw [hmul.2.1, appCEigvecPrinted_def] at hrow1; dsimp only at hrow1
    rw [vec3_0, vec3_1, Fin.sum_univ_one, ha0, hA0, ← hrow0, Pi.smul_apply, smul_eq_mul,
      vec3_1, ← sq, hlam_sq] at hrow1; norm_num at hrow1

/-- Counterexample disproof of the swapped ratio in the prose of `main_text.tex:658`. -/
theorem disproof_one_contact_transverse_prose_ratio :
    ∃ (kH n ρ : ℝ) (a : EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ),
      let b₁ := matVec2 F a
      0 < ρ ∧ 0 < kH ∧ n = 3 / 2 ∧ 0 < F.det ∧
      0 < compression a b₁ ∧ b₁ ≠ 0 ∧ b₁ 0 ≠ 0 ∧ b₁ 1 ≠ 0 ∧ |b₁ 0| ≠ |b₁ 1| ∧
      ⟪vec2 1 (-(b₁ 1 / b₁ 0)), b₁⟫_ℝ ≠ 0 ∧ ⟪vec2 1 (-(b₁ 0 / b₁ 1)), b₁⟫_ℝ = 0 := by
  let a : EuclideanSpace ℝ (Fin 2) := vec2 5 0
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![12 / 25, 0; 16 / 25, 1]
  have hb0 : matVec2 F a 0 = 12 / 5 := by rw [matVec2_zero]; simp [a, F]; norm_num
  have hb1 : matVec2 F a 1 = 16 / 5 := by rw [matVec2_one]; simp [a, F]; norm_num
  have hna : ‖a‖ = 5 := norm_eq_of_sq (by norm_num) (by simp [a])
  have hnb : ‖matVec2 F a‖ = 4 := norm_eq_of_sq (by norm_num) (by rw [hb0, hb1]; norm_num)
  refine ⟨1, 3 / 2, 1, a, F, by norm_num, by norm_num, rfl,
    by rw [Matrix.det_fin_two]; simp [F], by rw [compression_def, hna, hnb]; norm_num,
    norm_ne_zero_iff.mp (by rw [hnb]; norm_num), by rw [hb0]; norm_num, by rw [hb1]; norm_num,
    by rw [hb0, hb1]; norm_num, ?_, ?_⟩ <;>
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, star_trivial, vec2_zero, vec2_one, hb0, hb1]; norm_num

/-! ### 5. Joint Non-Vacuity Theorem (Compressed 3-Contact Hexagonal Configuration) -/

private lemma hex_vec_0 : isotropicHexVectors 1 0 0 = vec2 1 0 := by
  rw [isotropicHexVectors_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
private lemma hex_vec_1 : isotropicHexVectors 1 0 1 = vec2 (1 / 2) (Real.sqrt 3 / 2) := by
  rw [isotropicHexVectors_one, zero_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
    one_mul, one_mul]
private lemma hex_vec_2 : isotropicHexVectors 1 0 2 = vec2 (-1 / 2) (Real.sqrt 3 / 2) := by
  rw [isotropicHexVectors_two, zero_add, show 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 by ring,
    Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three, vec2_ext_iff]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [vec2_zero, vec2_one, one_mul]; constructor <;> [linear_combination -hs / 4; ring]

private lemma hex_state_invariants :
    let a := isotropicHexVectors 1 0
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![18 / 25, -(21 / 100); 21 / 100, 18 / 25]
    (∀ i : Fin 3, ‖a i‖ = 1) ∧ (∀ i : Fin 3, ‖matVec2 F (a i)‖ = 3 / 4) ∧
    (∀ i : Fin 3, compression (a i) (matVec2 F (a i)) = 1 / 4) ∧
    (∀ i : Fin 3, matVec2 F (a i) ≠ 0) ∧ (∀ i : Fin 3, matVec2 F (a i) 0 ≠ 0) ∧
    appACcal 2 (3 / 2) a F ≠ 0 ∧ acousticTensor (3 / 2) a F 0 0 = 225 / 512 ∧
    acousticTensor (3 / 2) a F 0 1 = 0 ∧ acousticTensor (3 / 2) a F 1 0 = 0 ∧
    acousticTensor (3 / 2) a F 1 1 = 27 / 512 := by
  intro a F
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
  have ha0 : a 0 = vec2 1 0 := hex_vec_0
  have ha1 : a 1 = vec2 (1 / 2) (Real.sqrt 3 / 2) := hex_vec_1
  have ha2 : a 2 = vec2 (-1 / 2) (Real.sqrt 3 / 2) := hex_vec_2
  have hna : ∀ i : Fin 3, ‖a i‖ = 1 := fun i ↦ by
    rcases fin3_eq i with rfl | rfl | rfl <;> apply norm_eq_of_sq (by norm_num)
    · rw [ha0]; simp only [vec2_zero, vec2_one]; norm_num
    · rw [ha1]; simp only [vec2_zero, vec2_one]; ring_nf; rw [hs2]; norm_num
    · rw [ha2]; simp only [vec2_zero, vec2_one]; ring_nf; rw [hs2]; norm_num
  have ⟨hb00, hb01, hb10, hb11, hb20, hb21⟩ :
      matVec2 F (a 0) 0 = 18 / 25 ∧ matVec2 F (a 0) 1 = 21 / 100 ∧
      matVec2 F (a 1) 0 = 9 / 25 - 21 / 200 * Real.sqrt 3 ∧
      matVec2 F (a 1) 1 = 21 / 200 + 9 / 25 * Real.sqrt 3 ∧
      matVec2 F (a 2) 0 = -(9 / 25) - 21 / 200 * Real.sqrt 3 ∧
      matVec2 F (a 2) 1 = -(21 / 200) + 9 / 25 * Real.sqrt 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> [rw [matVec2_zero, ha0]; rw [matVec2_one, ha0];
      rw [matVec2_zero, ha1]; rw [matVec2_one, ha1]; rw [matVec2_zero, ha2];
      rw [matVec2_one, ha2]] <;> (simp only [F, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, vec2_zero, vec2_one]; ring)
  have hnb : ∀ i : Fin 3, ‖matVec2 F (a i)‖ = 3 / 4 := fun i ↦ by
    rcases fin3_eq i with rfl | rfl | rfl <;> apply norm_eq_of_sq (by norm_num)
    · rw [hb00, hb01]; norm_num
    · rw [hb10, hb11]; ring_nf; rw [hs2]; norm_num
    · rw [hb20, hb21]; ring_nf; rw [hs2]; norm_num
  have hxi : ∀ i : Fin 3, compression (a i) (matVec2 F (a i)) = 1 / 4 := fun i ↦ by
    rw [compression_def, hna i, hnb i]; norm_num
  have hrp_half : (1 / 4 : ℝ) ^ ((3 / 2 : ℝ) - 1) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, rpow_half_of_sq (by norm_num)]
  have hrp_32 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hb_ne : ∀ i : Fin 3, matVec2 F (a i) ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [hnb i]; norm_num)
  have hb0_ne : ∀ i : Fin 3, matVec2 F (a i) 0 ≠ 0 := fun i ↦ by
    rcases fin3_eq i with rfl | rfl | rfl
    · rw [hb00]; norm_num
    · rw [hb10]; exact ne_of_gt (by nlinarith [hs2, Real.sqrt_nonneg 3])
    · rw [hb20]; exact ne_of_lt (by nlinarith [Real.sqrt_nonneg 3])
  have ⟨hA25, hA27, hA35, hA37⟩ :
      jacA25 2 (3 / 2) a F = 357 / 1600 ∧ jacA27 2 (3 / 2) a F = -(99 / 200) ∧
      jacA35 2 (3 / 2) a F = -(27 / 200) ∧ jacA37 2 (3 / 2) a F = 63 / 1600 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (first | rw [jacA25_def] | rw [jacA27_def] | rw [jacA35_def] | rw [jacA37_def]) <;>
      (rw [Fin.sum_univ_three]; dsimp only; rw [hb00, hb01, hb10, hb11, hb20, hb21, hnb 0, hnb 1,
        hnb 2, hxi 0, hxi 1, hxi 2, hrp_half, ha0, ha1, ha2]; simp only [vec2_one]; ring_nf
       simp only [hs3_4, hs2]; ring_nf)
  have ⟨hK00, hK01, hK11⟩ : acousticTensor (3 / 2) a F 0 0 = 225 / 512 ∧
      acousticTensor (3 / 2) a F 0 1 = 0 ∧ acousticTensor (3 / 2) a F 1 1 = 27 / 512 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [acousticTensor_apply, acousticSymPart_apply]
       simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, Fin.sum_univ_three,
         stiffnessParallel_def, stiffnessTransverse_def, hb00, hb01, hb10, hb11, hb20, hb21,
         hnb 0, hnb 1, hnb 2, hxi 0, hxi 1, hxi 2, hrp_half, hrp_32]
       ring_nf; simp only [hs3_4, hs2]; norm_num)
  exact ⟨hna, hnb, hxi, hb_ne, hb0_ne, by rw [appACcal_def, hA25, hA27, hA35, hA37]; norm_num,
    hK00, hK01, by rw [acousticTensor_symm_01, hK01], hK11⟩

/-- Joint non-vacuity witness: a compressed 3-contact hexagonal configuration satisfying all
standing hypotheses simultaneously, with 4 distinct real eigenvalues and 7 linearly independent
eigenvectors. -/
theorem nonvacuity_hexagonal_3contact_state (v₁ v₂ : ℝ) :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 4 → ℂ) (vec : Fin 4 → Fin 7 → ℂ),
      let a := isotropicHexVectors 1 0; let kH : ℝ := 2; let n : ℝ := 3 / 2; let ρ : ℝ := 1
      0 < ρ ∧ 0 < kH ∧ 0 < F.det ∧ (∀ i : Fin 3, ‖a i‖ = 1) ∧
      (∀ i : Fin 3, 0 < compression (a i) (matVec2 F (a i))) ∧
      (∀ i : Fin 3, matVec2 F (a i) ≠ 0) ∧ (∀ i : Fin 3, matVec2 F (a i) 0 ≠ 0) ∧
      appACcal kH n a F ≠ 0 ∧
      lam = ![acousticEigenvalue kH n v₁ a F 1 1, acousticEigenvalue kH n v₁ a F (-1) 1,
        acousticEigenvalue kH n v₁ a F 1 (-1), acousticEigenvalue kH n v₁ a F (-1) (-1)] ∧
      Function.Injective lam ∧ (∀ j : Fin 4, lam j ≠ (v₁ : ℂ)) ∧ (∀ j : Fin 4, (lam j).im = 0) ∧
      (∀ j : Fin 4,
        ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec (vec j) = lam j • vec j ∧
          vec j ≠ 0) ∧
      LinearIndependent ℂ ![Complex.ofReal ∘ appAR1Repaired kH n v₁ v₂ a F,
        Complex.ofReal ∘ appAR2Repaired kH n a F, Complex.ofReal ∘ appAR3Repaired kH n a F,
        vec 0, vec 1, vec 2, vec 3] := by
  let a := isotropicHexVectors 1 0
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![18 / 25, -(21 / 100); 21 / 100, 18 / 25]
  obtain ⟨hna, _, hxi, hb_ne, hb0_ne, hC_ne, hK00, hK01, hK10, hK11⟩ := hex_state_invariants
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hKtr : (acousticTensor (3 / 2) a F).trace = 63 / 128 := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, hK00, hK11]; norm_num
  have hdisc : acousticDiscriminant (3 / 2) a F = (99 / 256) ^ 2 := by
    rw [← acousticTensor_discriminant_eq (3 / 2) a F hb_ne, hKtr, Matrix.det_fin_two,
      hK00, hK01, hK10, hK11]; norm_num
  have hlam_aux : ∀ s₁ s₂ r : ℝ, 0 ≤ r →
      (2 / 2 : ℝ) * (63 / 128 + s₂ * (99 / 256)) = r ^ 2 →
      acousticEigenvalue 2 (3 / 2) v₁ a F s₁ s₂ = ((v₁ + s₁ * r : ℝ) : ℂ) :=
    fun s₁ s₂ r hr0 hsq ↦ by
    rw [acousticEigenvalue_def, ← acousticTensor_trace (3 / 2) a F hb_ne, hKtr, hdisc,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99 / 256), hsq, csqrt_ofReal_nonneg (sq_nonneg r),
      Real.sqrt_sq hr0]; push_cast; ring
  let lam : Fin 4 → ℂ := ![acousticEigenvalue 2 (3 / 2) v₁ a F 1 1,
    acousticEigenvalue 2 (3 / 2) v₁ a F (-1) 1,
    acousticEigenvalue 2 (3 / 2) v₁ a F 1 (-1), acousticEigenvalue 2 (3 / 2) v₁ a F (-1) (-1)]
  let vec : Fin 4 → Fin 7 → ℂ := ![appARj 2 (3 / 2) v₁ v₂ a F (lam 0),
    appARj 2 (3 / 2) v₁ v₂ a F (lam 1), appARjTransverse v₁ F (lam 2),
    appARjTransverse v₁ F (lam 3)]
  have hlam0 : lam 0 = ((v₁ + 15 / 16 : ℝ) : ℂ) := by
    change acousticEigenvalue 2 (3 / 2) v₁ a F 1 1 = _
    rw [hlam_aux 1 1 (15 / 16) (by norm_num) (by norm_num)]; congr 1; ring
  have hlam1 : lam 1 = ((v₁ - 15 / 16 : ℝ) : ℂ) := by
    change acousticEigenvalue 2 (3 / 2) v₁ a F (-1) 1 = _
    rw [hlam_aux (-1) 1 (15 / 16) (by norm_num) (by norm_num)]; congr 1; ring
  have hlam2 : lam 2 = ((v₁ + 3 * Real.sqrt 3 / 16 : ℝ) : ℂ) := by
    change acousticEigenvalue 2 (3 / 2) v₁ a F 1 (-1) = _
    rw [hlam_aux 1 (-1) (3 * Real.sqrt 3 / 16) (by positivity) (by ring_nf; rw [hs2]; norm_num)]
    congr 1; ring
  have hlam3 : lam 3 = ((v₁ - 3 * Real.sqrt 3 / 16 : ℝ) : ℂ) := by
    change acousticEigenvalue 2 (3 / 2) v₁ a F (-1) (-1) = _
    rw [hlam_aux (-1) (-1) (3 * Real.sqrt 3 / 16) (by positivity) (by ring_nf; rw [hs2]; norm_num)]
    congr 1; ring
  have hF0 : appAFcal 2 (3 / 2) a F = 0 := by rw [appAFcal_eq_kH_K01, hK01, mul_zero]
  have hs2C : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast hs2
  have hG0 : appAGcal 2 (3 / 2) v₁ a F (lam 0) ≠ 0 := by
    rw [appAGcal_eq_sub_kH_K11 2 (3 / 2) v₁ a F hb_ne, hK11, hlam0]; push_cast; norm_num
  have hG1 : appAGcal 2 (3 / 2) v₁ a F (lam 1) ≠ 0 := by
    rw [appAGcal_eq_sub_kH_K11 2 (3 / 2) v₁ a F hb_ne, hK11, hlam1]; push_cast; norm_num
  have hG2 : appAGcal 2 (3 / 2) v₁ a F (lam 2) = 0 := by
    rw [appAGcal_eq_sub_kH_K11 2 (3 / 2) v₁ a F hb_ne, hK11, hlam2]; push_cast
    linear_combination (9 / 256 : ℂ) * hs2C
  have hG3 : appAGcal 2 (3 / 2) v₁ a F (lam 3) = 0 := by
    rw [appAGcal_eq_sub_kH_K11 2 (3 / 2) v₁ a F hb_ne, hK11, hlam3]; push_cast
    linear_combination (9 / 256 : ℂ) * hs2C
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt : 3 * Real.sqrt 3 < 15 := by nlinarith [hs2, Real.sqrt_nonneg 3]
  have hlam_inj : Function.Injective lam := fun i j hij ↦ by
    have hre := congrArg Complex.re hij
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq j with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | ((try rw [hlam0] at hre)
         (try rw [hlam1] at hre)
         (try rw [hlam2] at hre)
         (try rw [hlam3] at hre)
         simp only [Complex.ofReal_re] at hre
         linarith)
  have hlam_ne : ∀ j : Fin 4, lam j ≠ (v₁ : ℂ) := fun j ↦ by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;> [rw [hlam0]; rw [hlam1]; rw [hlam2];
      rw [hlam3]] <;> exact Complex.ofReal_injective.ne (by linarith)
  have hvec_eig : ∀ j : Fin 4, ((jacobianA 2 (3 / 2) v₁ v₂ a F).map Complex.ofReal).mulVec
      (vec j) = lam j • vec j := fun j ↦ by
    rcases fin4_eq j with rfl | rfl | rfl | rfl
    · exact jacobianA_mulVec_appARj 2 (by norm_num) v₁ v₂ a F hb_ne (acousticEigenvalue_quartic 2
        (3 / 2) v₁ a F hb_ne (by rw [hdisc]; positivity) (Or.inl rfl) (Or.inl rfl)) hG0
    · exact jacobianA_mulVec_appARj 2 (by norm_num) v₁ v₂ a F hb_ne (acousticEigenvalue_quartic 2
        (3 / 2) v₁ a F hb_ne (by rw [hdisc]; positivity) (Or.inr rfl) (Or.inl rfl)) hG1
    · exact jacobianA_mulVec_appARjTransverse 2 (by norm_num) v₁ v₂ a F hb_ne hF0 hG2
    · exact jacobianA_mulVec_appARjTransverse 2 (by norm_num) v₁ v₂ a F hb_ne hF0 hG3
  have hvec_ne : ∀ j : Fin 4, vec j ≠ 0 := fun j h0 ↦ by
    rcases fin4_eq j with rfl | rfl | rfl | rfl <;> [have hc := congr_fun h0 0;
      have hc := congr_fun h0 0; have hc := congr_fun h0 5; have hc := congr_fun h0 5]
    · change appARj 2 (3 / 2) v₁ v₂ a F (lam 0) 0 = 0 at hc
      rw [appARj_def, vec7_0] at hc; norm_num at hc
    · change appARj 2 (3 / 2) v₁ v₂ a F (lam 1) 0 = 0 at hc
      rw [appARj_def, vec7_0] at hc; norm_num at hc
    · change appARjTransverse v₁ F (lam 2) 5 = 0 at hc
      rw [appARjTransverse_def, vec7_5] at hc
      simp only [F, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue] at hc
      norm_num at hc
    · change appARjTransverse v₁ F (lam 3) 5 = 0 at hc
      rw [appARjTransverse_def, vec7_5] at hc
      simp only [F, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue] at hc
      norm_num at hc
  refine ⟨F, lam, vec, by norm_num, by norm_num, by rw [Matrix.det_fin_two]; simp [F]; norm_num,
    hna, fun i ↦ by rw [hxi i]; norm_num, hb_ne, hb0_ne, hC_ne, rfl, hlam_inj, hlam_ne,
    fun j ↦ by rcases fin4_eq j with rfl | rfl | rfl | rfl <;> [rw [hlam0]; rw [hlam1];
      rw [hlam2]; rw [hlam3]] <;> exact Complex.ofReal_im _,
    fun j ↦ ⟨hvec_eig j, hvec_ne j⟩,
    linearIndependent_full_eigenvectors 2 (3 / 2) v₁ v₂ a F hC_ne hb0_ne hlam_inj hlam_ne
      hvec_eig hvec_ne⟩

end Papers.arxiv_2610_31738
