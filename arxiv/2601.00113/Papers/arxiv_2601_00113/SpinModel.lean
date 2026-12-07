module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Razvan Teodorescu, "The
   Lagrangian and symplectic structures of the Kuramoto oscillator model", arXiv:2601.00113
   (v2), https://arxiv.org/abs/2601.00113. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_00113.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Generalized Spin Kuramoto Model on `ℝ³` and Global Synchronization Dynamics

This module formalizes Section 3 and Section 3.1 of Kouchekian and Teodorescu
(`arXiv:2601.00113v2`), covering the generalized mean-field spin Kuramoto equations on `ℝ³`
(`thm_extended`, `eq_12`), norm and coplanarity invariance, equivalence to the angular Kuramoto
model on planar unit spins, order-parameter dynamics (`global`, `solution`, `critical`),
asymptotic equilibria expansions, equal-frequency monotonicity, and spin-flip kink dynamics
(`1-spin`, `relax`, `2-spins`).

## Formalization Notes

1. Section 3.1.1 (`L470`) omits the factor `1/N` in `(1/2) d/dt ‖J‖²`, and `L550` omits `‖J‖ / N`
   in the equal-frequency formula `d/dt ‖J‖ = λ ∑ sin² φ_j`.
2. Section 3.1.2 (`L584`) drops the minus sign from `L578` (`+Λ sin δ` vs `-Λ sin δ`), whereas
   `relax` (`L590`) solves `δ̇ = -Λ sin δ`.
3. Section 3.1.2 (`L614`) writes `-(λ/N) sin δ` instead of `-(λ/N) sin(2 δ)`.
-/

@[expose] public section

namespace Papers.arxiv_2601_00113

open Finset Filter
open scoped RealInnerProductSpace Topology

section GeneralizedSpinModel

private theorem sum_cross_left {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ k ∈ s, f k).cross v = ∑ k ∈ s, (f k).cross v := by
  classical
  refine Finset.induction_on s ?_ (fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EuclideanSpace.cross_add_left, ih])
  ext i; rw [Finset.sum_empty, Finset.sum_empty, EuclideanSpace.cross_def]
  fin_cases i <;> simp [crossProduct]

/-- The unit basis vector `e₃ = (0, 0, 1) ∈ ℝ³`. -/
noncomputable def e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem e3_def : e3 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl
@[simp] theorem e3_apply_zero : e3 0 = 0 := by simp [e3_def]
@[simp] theorem e3_apply_one : e3 1 = 0 := by simp [e3_def]
@[simp] theorem e3_apply_two : e3 2 = 1 := by simp [e3_def]
@[simp] theorem norm_e3 : ‖e3‖ = 1 := by simp [e3_def]
@[simp] theorem inner_e3_left (v : EuclideanSpace ℝ (Fin 3)) : ⟪e3, v⟫ = v 2 := by
  simp [e3_def, EuclideanSpace.inner_single_left]
@[simp] theorem inner_e3_right (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, e3⟫ = v 2 := by
  rw [real_inner_comm, inner_e3_left]

/-- Coordinate formula for `e₃ × v` in `ℝ³`. -/
theorem e3_cross (v : EuclideanSpace ℝ (Fin 3)) : e3.cross v = WithLp.toLp 2 ![-v 1, v 0, 0] := by
  ext i; rw [EuclideanSpace.cross_def]; fin_cases i <;> simp [crossProduct, e3_def]

/-- Coordinate formula for `v × e₃` in `ℝ³`. -/
theorem cross_e3 (v : EuclideanSpace ℝ (Fin 3)) : v.cross e3 = WithLp.toLp 2 ![v 1, -v 0, 0] := by
  ext i; rw [EuclideanSpace.cross_def]; fin_cases i <;> simp [crossProduct, e3_def]

/-- Two vectors orthogonal to `e₃` have cross product `⟪v × e₃, u⟫ • e₃`. -/
theorem cross_eq_inner_cross_e3_smul {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ⟪e3, u⟫ = 0) (hv : ⟪e3, v⟫ = 0) : u.cross v = ⟪v.cross e3, u⟫ • e3 := by
  have hu2 : u 2 = 0 := by simpa using hu
  have hv2 : v 2 = 0 := by simpa using hv
  have hinner : ⟪v.cross e3, u⟫ = u 0 * v 1 - u 1 * v 0 := by
    rw [cross_e3, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]; ring
  ext i; rw [EuclideanSpace.cross_def, hinner]
  fin_cases i <;> simp [crossProduct, e3_def, hu2, hv2]

/-- The spin mean field `J = (1 / N) ∑_k S_k ∈ ℝ³` (`L432`). -/
noncomputable def spinMeanField (N : ℕ) (S : Fin N → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (N : ℝ)⁻¹ • ∑ k : Fin N, S k
theorem spinMeanField_def (N : ℕ) (S : Fin N → EuclideanSpace ℝ (Fin 3)) :
    spinMeanField N S = (N : ℝ)⁻¹ • ∑ k : Fin N, S k := rfl

/-- Right-hand side of the generalized spin Kuramoto equation (`eq_12`):
`ω_j (e₃ × S_j) + λ S_j × (J × S_j)`. -/
noncomputable def spinRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  ω j • e3.cross (S j) + lam • (S j).cross ((spinMeanField N S).cross (S j))
theorem spinRHS_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    spinRHS N ω lam S j =
      ω j • e3.cross (S j) + lam • (S j).cross ((spinMeanField N S).cross (S j)) := rfl

/-- A differentiable spin trajectory `S : ℝ → Fin N → ℝ³` solves `eq_12`. -/
def IsSpinSolution (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t (j : Fin N), HasDerivAt (fun s ↦ S s j) (spinRHS N ω lam (S t) j) t
@[simp] theorem isSpinSolution_iff (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsSpinSolution N ω lam S ↔
      ∀ t (j : Fin N), HasDerivAt (fun s ↦ S s j) (spinRHS N ω lam (S t) j) t := Iff.rfl

/-- The spin vector field is everywhere orthogonal to `S_j`: `⟪S_j, Ṡ_j⟫ = 0` (`L446`). -/
theorem spinRHS_perp (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) : ⟪S j, spinRHS N ω lam S j⟫ = 0 := by
  rw [spinRHS_def, inner_add_right, inner_smul_right, inner_smul_right,
    EuclideanSpace.inner_cross_self, EuclideanSpace.inner_self_cross]; ring

/-- Along any solution of `eq_12`, `d/dt ‖S_j(t)‖² = 0`. -/
theorem hasDerivAt_norm_sq_of_isSpinSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N ω lam S)
    (t : ℝ) (j : Fin N) : HasDerivAt (fun s ↦ ‖S s j‖ ^ 2) 0 t := by
  rw [show (fun s ↦ ‖S s j‖ ^ 2) = fun s ↦ ⟪S s j, S s j⟫ from
    funext fun s ↦ (real_inner_self_eq_norm_sq (S s j)).symm]
  convert (hS t j).inner ℝ (hS t j) using 1
  rw [spinRHS_perp, real_inner_comm, spinRHS_perp, add_zero]

/-- Conservation of spin norms (`L446`): `‖S_j(t)‖ = ‖S_j(0)‖` for all `t : ℝ` and `j`. -/
theorem norm_eq_norm_zero_of_isSpinSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N ω lam S)
    (t : ℝ) (j : Fin N) : ‖S t j‖ = ‖S 0 j‖ := by
  have hsq : ‖S t j‖ ^ 2 = ‖S 0 j‖ ^ 2 := is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_norm_sq_of_isSpinSolution hS s j).differentiableAt)
    (fun s ↦ (hasDerivAt_norm_sq_of_isSpinSolution hS s j).deriv) t 0
  nlinarith [norm_nonneg (S t j), norm_nonneg (S 0 j)]

/-- Exact `e₃`-component of `spinRHS` via the BAC–CAB identity. -/
theorem inner_e3_spinRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    ⟪e3, spinRHS N ω lam S j⟫ =
      lam * (‖S j‖ ^ 2 * ⟪e3, spinMeanField N S⟫ - ⟪S j, spinMeanField N S⟫ * ⟪e3, S j⟫) := by
  rw [spinRHS_def, inner_add_right, inner_smul_right, inner_smul_right,
    EuclideanSpace.inner_self_cross, mul_zero, zero_add, EuclideanSpace.cross_cross_right,
    inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Global coplanarity invariance (`L446`): if all initial spins lie in the plane orthogonal to
`e₃`, then `⟪e₃, S_j(t)⟫ = 0` for all `t : ℝ` and `j`, via Gronwall's inequality. -/
theorem coplanar_of_isSpinSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N ω lam S)
    (h0 : ∀ j : Fin N, ⟪e3, S 0 j⟫ = 0) (t : ℝ) (j : Fin N) : ⟪e3, S t j⟫ = 0 := by
  let u : ℝ → (Fin N → ℝ) := fun s k ↦ ⟪e3, S s k⟫
  let u' : ℝ → (Fin N → ℝ) := fun s k ↦ ⟪e3, spinRHS N ω lam (S s) k⟫
  let M : ℝ := ∑ k : Fin N, ‖S 0 k‖
  let K : ℝ := 2 * |lam| * M ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_le : ∀ s (k : Fin N), ‖S s k‖ ≤ M := fun s k ↦ by
    rw [norm_eq_norm_zero_of_isSpinSolution hS s k]
    exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (S 0 m)) (Finset.mem_univ k)
  have hJ_le : ∀ s, ‖spinMeanField N (S s)‖ ≤ M := fun s ↦ by
    rw [spinMeanField_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have hsum : ‖∑ k : Fin N, S s k‖ ≤ M := (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ norm_eq_norm_zero_of_isSpinSolution hS s k)
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp [M]
    · have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hNpos)
      nlinarith [hM, norm_nonneg (∑ k : Fin N, S s k),
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have hu_coord : ∀ s (k : Fin N), HasDerivAt (fun r ↦ u r k) (u' s k) s := fun s k ↦ by
    simpa [u, u'] using (hasDerivAt_const s e3).inner ℝ (hS s k)
  have hu_deriv : ∀ s, HasDerivAt u (u' s) s := fun s ↦ hasDerivAt_pi.mpr (hu_coord s)
  have hu_bound : ∀ s, ‖u' s‖ ≤ K * ‖u s‖ := fun s ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
    rw [Real.norm_eq_abs]; dsimp only [u']; rw [inner_e3_spinRHS, abs_mul]
    have hle_u : ∀ m : Fin N, |u s m| ≤ ‖u s‖ := fun m ↦
      (Real.norm_eq_abs (u s m)).symm.le.trans (norm_le_pi_norm (u s) m)
    have hmean_u : |⟪e3, spinMeanField N (S s)⟫| ≤ ‖u s‖ := by
      rw [spinMeanField_def, inner_smul_right, inner_sum, abs_mul, abs_inv, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp
      · have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
        have h1 : |∑ m : Fin N, u s m| ≤ ∑ _m : Fin N, ‖u s‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ hle_u m)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNposR.le)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        exact h2.trans_eq (by field_simp [hNposR.ne'])
    have hSk_sq : ‖S s k‖ ^ 2 ≤ M ^ 2 := by nlinarith [hS_le s k, norm_nonneg (S s k)]
    have hSJ : |⟪S s k, spinMeanField N (S s)⟫| ≤ M ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [hS_le s k, hJ_le s, norm_nonneg (S s k)])
    have htri := abs_sub (‖S s k‖ ^ 2 * ⟪e3, spinMeanField N (S s)⟫)
      (⟪S s k, spinMeanField N (S s)⟫ * u s k)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖S s k‖)] at htri
    have hsub : |‖S s k‖ ^ 2 * ⟪e3, spinMeanField N (S s)⟫ -
        ⟪S s k, spinMeanField N (S s)⟫ * u s k| ≤ 2 * M ^ 2 * ‖u s‖ := by
      linarith [mul_le_mul hSk_sq hmean_u (abs_nonneg _) (sq_nonneg M),
        mul_le_mul hSJ (hle_u k) (abs_nonneg _) (sq_nonneg M)]
    have hmul := mul_le_mul_of_nonneg_left hsub (abs_nonneg lam)
    dsimp only [K]; linarith
  have hu0 : u 0 = 0 := funext h0
  have hu_zero : u t = 0 := by
    rcases le_total 0 t with ht | ht
    · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (fun s _ ↦ (hu_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hu_deriv s).hasDerivWithinAt) hu0 (fun s _ ↦ hu_bound s) t ⟨ht, le_rfl⟩
    · let g : ℝ → (Fin N → ℝ) := fun s ↦ u (-s)
      let g' : ℝ → (Fin N → ℝ) := fun s ↦ -(u' (-s))
      have hg : ∀ s, HasDerivAt g (g' s) s := fun s ↦ hasDerivAt_pi.mpr fun k ↦ by
        have hcomp := (hu_coord (-s) k).comp s (hasDerivAt_neg s)
        rw [mul_neg_one] at hcomp; exact hcomp
      have hg0 : g (-t) = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg s).hasDerivWithinAt) (by simpa [g] using hu0)
        (fun s _ ↦ by simpa [g, g', norm_neg] using hu_bound (-s))
        (-t) ⟨neg_nonneg.mpr ht, le_rfl⟩
      simpa [g] using hg0
  exact congr_fun hu_zero j

/-- Combined coplanar unit-sphere invariance (`L446`). -/
theorem coplanar_unit_of_isSpinSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N ω lam S)
    (hcopl : ∀ j : Fin N, ⟪e3, S 0 j⟫ = 0) (hunit : ∀ j : Fin N, ‖S 0 j‖ = 1)
    (t : ℝ) (j : Fin N) : ⟪e3, S t j⟫ = 0 ∧ ‖S t j‖ = 1 :=
  ⟨coplanar_of_isSpinSolution hS hcopl t j,
    (norm_eq_norm_zero_of_isSpinSolution hS t j).trans (hunit j)⟩

/-- Planar unit spin `⟨cos θ, sin θ, 0⟩ ∈ ℝ³` (`L443`). -/
noncomputable def planarSpin (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]
theorem planarSpin_def (θ : ℝ) : planarSpin θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] := rfl
@[simp] theorem planarSpin_apply_zero (θ : ℝ) : planarSpin θ 0 = Real.cos θ := rfl
@[simp] theorem planarSpin_apply_one (θ : ℝ) : planarSpin θ 1 = Real.sin θ := rfl
@[simp] theorem planarSpin_apply_two (θ : ℝ) : planarSpin θ 2 = 0 := rfl
theorem inner_e3_planarSpin (θ : ℝ) : ⟪e3, planarSpin θ⟫ = 0 := by simp [planarSpin_def]

@[simp] theorem norm_planarSpin (θ : ℝ) : ‖planarSpin θ‖ = 1 := by
  have hsq : ‖planarSpin θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, planarSpin_def, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarSpin θ)]

/-- `e₃ × planarSpin θ = ⟨-sin θ, cos θ, 0⟩`. -/
theorem e3_cross_planarSpin (θ : ℝ) :
    e3.cross (planarSpin θ) = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0] := by
  rw [e3_cross]; ext i; fin_cases i <;> rfl

@[simp] theorem norm_e3_cross_planarSpin (θ : ℝ) : ‖e3.cross (planarSpin θ)‖ = 1 := by
  have hsq : ‖e3.cross (planarSpin θ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_cross, norm_e3, norm_planarSpin, inner_e3_planarSpin]; ring
  nlinarith [norm_nonneg (e3.cross (planarSpin θ))]

/-- Cross product of two planar unit spins: `S(θ₁) × S(θ₂) = -sin(θ₁ - θ₂) • e₃`. -/
theorem planarSpin_cross_planarSpin (θ₁ θ₂ : ℝ) :
    (planarSpin θ₁).cross (planarSpin θ₂) = (-Real.sin (θ₁ - θ₂)) • e3 := by
  ext i; rw [EuclideanSpace.cross_def]
  fin_cases i <;> simp [crossProduct, planarSpin_def, e3_def, Real.sin_sub]

/-- Derivative of a planar unit spin trajectory (`L449`): `Ṡ = θ̇ (e₃ × S)`. -/
theorem hasDerivAt_planarSpin {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ planarSpin (θ s)) (θ' • e3.cross (planarSpin (θ t))) t := by
  have hpi : HasDerivAt (fun s ↦ (![Real.cos (θ s), Real.sin (θ s), (0 : ℝ)] : Fin 3 → ℝ))
      ![-Real.sin (θ t) * θ', Real.cos (θ t) * θ', 0] t := hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · simpa [mul_comm] using hθ.cos
    · simpa [mul_comm] using hθ.sin
    · simpa using hasDerivAt_const t (0 : ℝ)
  change HasDerivAt (⇑(EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
    fun s ↦ ![Real.cos (θ s), Real.sin (θ s), (0 : ℝ)]) _ t
  convert (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi using 1
  ext i; rw [e3_cross_planarSpin]; fin_cases i <;> simp [mul_comm]

/-- Mean-field cross product on planar spins (`L450`):
`J × S_j = -((1/N) ∑_k sin(θ_k - θ_j)) • e₃`. -/
theorem spinMeanField_cross_planarSpin (N : ℕ) (θ : Fin N → ℝ) (j : Fin N) :
    (spinMeanField N (fun k ↦ planarSpin (θ k))).cross (planarSpin (θ j)) =
      (-((N : ℝ)⁻¹ * ∑ k : Fin N, Real.sin (θ k - θ j))) • e3 := by
  rw [spinMeanField_def, EuclideanSpace.cross_smul_left, sum_cross_left]
  simp_rw [planarSpin_cross_planarSpin]
  rw [← Finset.sum_smul, smul_smul, Finset.sum_neg_distrib]; congr 1; ring

/-- Evaluation of the generalized spin vector field on planar spins (`L456`). -/
theorem spinRHS_planarSpin (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    spinRHS N ω lam (fun k ↦ planarSpin (θ k)) j =
      kuramotoRHS N ω lam θ j • e3.cross (planarSpin (θ j)) := by
  have hanti : (planarSpin (θ j)).cross e3 = -(e3.cross (planarSpin (θ j))) :=
    EuclideanSpace.cross_anticomm _ _
  rw [spinRHS_def, spinMeanField_cross_planarSpin, EuclideanSpace.cross_smul_right, hanti,
    smul_neg, neg_smul, neg_neg, smul_smul, ← add_smul, kuramotoRHS_def]; congr 1; ring

/-- Any angular Kuramoto solution induces a planar spin Kuramoto solution (`thm_extended`). -/
theorem isSpinSolution_planarSpin_of_isKuramotoSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} (hθ : IsKuramotoSolution N ω lam θ) :
    IsSpinSolution N ω lam (fun t j ↦ planarSpin (θ t j)) := fun t j ↦ by
  rw [spinRHS_planarSpin]; exact hasDerivAt_planarSpin (hθ t j)

/-- Equivalence of the planar generalized spin Kuramoto ODE and the angular Kuramoto ODE
(`thm_extended`, `L436`–`L461`) for differentiable angle trajectories `θ`. -/
theorem spin_planar_equiv_kuramoto {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} (hdiff : ∀ t (j : Fin N), DifferentiableAt ℝ (fun s ↦ θ s j) t) :
    IsSpinSolution N ω lam (fun t j ↦ planarSpin (θ t j)) ↔ IsKuramotoSolution N ω lam θ := by
  refine ⟨fun hS t j ↦ ?_, isSpinSolution_planarSpin_of_isKuramotoSolution⟩
  have hθd := (hdiff t j).hasDerivAt
  have h2 := hS t j; rw [spinRHS_planarSpin] at h2
  have hne : e3.cross (planarSpin (θ t j)) ≠ 0 := fun h0 ↦ by
    have hnorm := norm_e3_cross_planarSpin (θ t j); rw [h0, norm_zero] at hnorm; norm_num at hnorm
  rwa [smul_left_injective ℝ hne ((hasDerivAt_planarSpin hθd).unique h2)] at hθd

end GeneralizedSpinModel

section GlobalProperties

/-- Dual spin vector `P_j = S_j × e₃` (`L467`). -/
noncomputable def spinDual (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := v.cross e3
theorem spinDual_def (v : EuclideanSpace ℝ (Fin 3)) : spinDual v = v.cross e3 := rfl
@[simp] theorem inner_self_spinDual (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, spinDual v⟫ = 0 :=
  EuclideanSpace.inner_self_cross v e3
theorem inner_e3_spinDual (v : EuclideanSpace ℝ (Fin 3)) : ⟪e3, spinDual v⟫ = 0 :=
  EuclideanSpace.inner_cross_self v e3

/-- For `v ⊥ e₃`, the dual vector `spinDual v` has the same norm as `v`. -/
theorem norm_spinDual_of_perp {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪e3, v⟫ = 0) :
    ‖spinDual v‖ = ‖v‖ := by
  have hsq : ‖spinDual v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [spinDual_def, EuclideanSpace.norm_sq_cross, norm_e3, real_inner_comm, hv]; ring
  nlinarith [norm_nonneg (spinDual v), norm_nonneg v]

/-- For planar spins, `⟪P(θ), r • planarSpin θ₀⟫ = r sin(θ - θ₀)`. -/
theorem inner_spinDual_planarSpin (θ θ₀ r : ℝ) :
    ⟪spinDual (planarSpin θ), r • planarSpin θ₀⟫ = r * Real.sin (θ - θ₀) := by
  rw [inner_smul_right, spinDual_def, cross_e3, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [planarSpin_apply_zero, planarSpin_apply_one, planarSpin_apply_two, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    star_trivial, Real.sin_sub]; ring

/-- For planar spins, `⟪S(θ), r • planarSpin θ₀⟫ = r cos(θ - θ₀)`. -/
theorem inner_planarSpin_planarSpin (θ θ₀ r : ℝ) :
    ⟪planarSpin θ, r • planarSpin θ₀⟫ = r * Real.cos (θ - θ₀) := by
  rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [planarSpin_apply_zero, planarSpin_apply_one, planarSpin_apply_two, dotProduct,
    Fin.sum_univ_three, star_trivial, Real.cos_sub]; ring

/-- Exact identity `∑_j ⟪P_j, J⟫ = 0` for any spin configuration. -/
theorem sum_inner_spinDual_meanField_eq_zero (N : ℕ) (S : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin N, ⟪spinDual (S j), spinMeanField N S⟫ = 0 := by
  simp_rw [spinDual_def]; rw [← sum_inner, ← sum_cross_left, spinMeanField_def, inner_smul_right,
    real_inner_comm, EuclideanSpace.inner_self_cross, mul_zero]

/-- For planar spins with `J = r • planarSpin θ₀` (`r ≠ 0`), `∑_j sin(θ_j - θ₀) = 0` (`L479`). -/
theorem sum_sin_relPhase_eq_zero {N : ℕ} {θ : Fin N → ℝ} {θ₀ r : ℝ} (hr : r ≠ 0)
    (hJ : spinMeanField N (fun k ↦ planarSpin (θ k)) = r • planarSpin θ₀) :
    ∑ j : Fin N, Real.sin (θ j - θ₀) = 0 := by
  have h0 := sum_inner_spinDual_meanField_eq_zero N (fun k ↦ planarSpin (θ k))
  rw [hJ] at h0; simp_rw [inner_spinDual_planarSpin] at h0; rw [← Finset.mul_sum] at h0
  exact (mul_eq_zero.mp h0).resolve_left hr

/-- For planar spins with `J = r • planarSpin θ₀` (`r ≠ 0`),
`(1 / N) ∑_j cos(θ_j - θ₀) = r` (`L516`). -/
theorem mean_cos_relPhase_eq_norm {N : ℕ} {θ : Fin N → ℝ} {θ₀ r : ℝ} (hr : r ≠ 0)
    (hJ : spinMeanField N (fun k ↦ planarSpin (θ k)) = r • planarSpin θ₀) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j - θ₀) = r := by
  have hinner : ⟪spinMeanField N (fun k ↦ planarSpin (θ k)), r • planarSpin θ₀⟫ = r ^ 2 := by
    rw [hJ, real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_planarSpin]
    ring
  rw [spinMeanField_def, real_inner_smul_left, sum_inner] at hinner
  simp_rw [inner_planarSpin_planarSpin] at hinner; rw [← Finset.mul_sum] at hinner
  exact mul_left_cancel₀ hr (by linarith : r * ((N : ℝ)⁻¹ * ∑ j, Real.cos (θ j - θ₀)) = r * r)

/-- Exact time derivative of `(1/2) ‖J(t)‖²` for coplanar spin solutions (`L470` corrected by
restoring the factor `1/N` from `J = (1/N) ∑ S_j`). -/
theorem hasDerivAt_half_norm_sq_spinMeanField {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N ω lam S)
    (hcopl : ∀ t (j : Fin N), ⟪e3, S t j⟫ = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖spinMeanField N (S s)‖ ^ 2)
      ((N : ℝ)⁻¹ * (-∑ j : Fin N, ω j * ⟪spinDual (S t j), spinMeanField N (S t)⟫ +
        lam * ∑ j : Fin N, ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2)) t := by
  have hJ_deriv : HasDerivAt (fun s ↦ spinMeanField N (S s))
      ((N : ℝ)⁻¹ • ∑ j : Fin N, spinRHS N ω lam (S t) j) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hS t j)).const_smul (N : ℝ)⁻¹
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖spinMeanField N (S s)‖ ^ 2)
      ⟪spinMeanField N (S t), (N : ℝ)⁻¹ • ∑ j : Fin N, spinRHS N ω lam (S t) j⟫ t := by
    rw [show (fun s ↦ (1 / 2 : ℝ) * ‖spinMeanField N (S s)‖ ^ 2) =
      fun s ↦ (1 / 2 : ℝ) * ⟪spinMeanField N (S s), spinMeanField N (S s)⟫ from
        funext fun s ↦ by rw [real_inner_self_eq_norm_sq]]
    convert (hJ_deriv.inner ℝ hJ_deriv).const_mul (1 / 2 : ℝ) using 1
    rw [real_inner_comm ((N : ℝ)⁻¹ • ∑ j : Fin N, spinRHS N ω lam (S t) j)]; ring
  have hJ_perp : ⟪e3, spinMeanField N (S t)⟫ = 0 := by
    rw [spinMeanField_def, inner_smul_right, inner_sum]; simp [hcopl t]
  convert hsq using 1
  rw [inner_smul_right, inner_sum]
  have hterm : ∀ j : Fin N, ⟪spinMeanField N (S t), spinRHS N ω lam (S t) j⟫ =
      -(ω j * ⟪spinDual (S t j), spinMeanField N (S t)⟫) +
        lam * ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2 := fun j ↦ by
    rw [spinRHS_def, inner_add_right, inner_smul_right, inner_smul_right,
      show ⟪spinMeanField N (S t), e3.cross (S t j)⟫ =
        -⟪spinDual (S t j), spinMeanField N (S t)⟫ by
        rw [spinDual_def, EuclideanSpace.cross_anticomm (S t j) e3, inner_neg_right,
          real_inner_comm]]
    have h2 : ⟪spinMeanField N (S t),
        (S t j).cross ((spinMeanField N (S t)).cross (S t j))⟫ =
        ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2 := by
      have hcross := cross_eq_inner_cross_e3_smul hJ_perp (hcopl t j)
      rw [EuclideanSpace.cross_cross_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (S t j) (spinMeanField N (S t)), ← sq]
      have hnsq : ‖(spinMeanField N (S t)).cross (S t j)‖ ^ 2 =
          ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2 := by
        rw [hcross, norm_smul, norm_e3, mul_one, Real.norm_eq_abs, sq_abs, spinDual_def]
      have hlag := EuclideanSpace.norm_sq_cross (spinMeanField N (S t)) (S t j)
      rw [← real_inner_comm (spinMeanField N (S t)) (S t j), mul_comm] at hlag; linarith
    rw [h2]; ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Average natural frequency `Ω = (1 / N) ∑_k ω_k` (`L505`). -/
noncomputable def meanFreq (N : ℕ) (ω : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, ω k

theorem meanFreq_def (N : ℕ) (ω : Fin N → ℝ) : meanFreq N ω = (N : ℝ)⁻¹ * ∑ k : Fin N, ω k := rfl

/-- Sum of frequency deviations from the mean vanishes for `N ≠ 0`. -/
theorem sum_sub_meanFreq {N : ℕ} (hN : N ≠ 0) (ω : Fin N → ℝ) :
    ∑ k : Fin N, (ω k - meanFreq N ω) = 0 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, meanFreq_def]; field_simp [hNR]; ring

/-- Global synchronization equilibrium identity (`global`, `L483`–`L485`). -/
theorem global_sync_condition {N : ℕ} {ω : Fin N → ℝ} {lam θ₀ : ℝ} {θ : Fin N → ℝ}
    (hJ : spinMeanField N (fun k ↦ planarSpin (θ k)) =
      ‖spinMeanField N (fun k ↦ planarSpin (θ k))‖ • planarSpin θ₀)
    (hJne : ‖spinMeanField N (fun k ↦ planarSpin (θ k))‖ ≠ 0)
    (heq : ∑ j : Fin N, ω j * ⟪spinDual (planarSpin (θ j)),
        spinMeanField N (fun k ↦ planarSpin (θ k))⟫ =
      lam * ∑ j : Fin N, ⟪spinDual (planarSpin (θ j)),
        spinMeanField N (fun k ↦ planarSpin (θ k))⟫ ^ 2)
    (hsin : ∑ j : Fin N, Real.sin (θ j - θ₀) ^ 2 ≠ 0) :
    lam * ‖spinMeanField N (fun k ↦ planarSpin (θ k))‖ =
      (∑ j : Fin N, ω j * Real.sin (θ j - θ₀)) / (∑ j : Fin N, Real.sin (θ j - θ₀) ^ 2) ∧
    lam * ‖spinMeanField N (fun k ↦ planarSpin (θ k))‖ =
      (∑ j : Fin N, (ω j - meanFreq N ω) * Real.sin (θ j - θ₀)) /
        (∑ j : Fin N, Real.sin (θ j - θ₀) ^ 2) := by
  set r := ‖spinMeanField N (fun k ↦ planarSpin (θ k))‖
  rw [hJ] at heq; simp_rw [inner_spinDual_planarSpin] at heq
  have hlhs : ∑ j : Fin N, ω j * (r * Real.sin (θ j - θ₀)) =
      r * ∑ j : Fin N, ω j * Real.sin (θ j - θ₀) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : lam * ∑ j : Fin N, (r * Real.sin (θ j - θ₀)) ^ 2 =
      r * (lam * r * ∑ j : Fin N, Real.sin (θ j - θ₀) ^ 2) := by
    simp_rw [mul_pow, ← Finset.mul_sum]; ring
  have h1 : lam * r =
      (∑ j : Fin N, ω j * Real.sin (θ j - θ₀)) / (∑ j : Fin N, Real.sin (θ j - θ₀) ^ 2) :=
    (eq_div_iff hsin).mpr (mul_left_cancel₀ hJne (by linarith)).symm
  have hshift : ∑ j : Fin N, (ω j - meanFreq N ω) * Real.sin (θ j - θ₀) =
      ∑ j : Fin N, ω j * Real.sin (θ j - θ₀) := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_sin_relPhase_eq_zero hJne hJ, mul_zero, sub_zero]
  exact ⟨h1, h1.trans (by rw [hshift])⟩

/-- Mean-field form of the angular Kuramoto vector field (`L495`):
`F_j(θ) = ω_j - λ ⟪e₃, J × S_j⟫`. -/
theorem kuramotoRHS_eq_sub_inner_e3_cross (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    kuramotoRHS N ω lam θ j =
      ω j - lam * ⟪e3, (spinMeanField N (fun k ↦ planarSpin (θ k))).cross (planarSpin (θ j))⟫ := by
  rw [spinMeanField_cross_planarSpin, inner_smul_right, real_inner_self_eq_norm_sq, norm_e3,
    kuramotoRHS_def]; ring

/-- Phase-locking difference identity (`L501`):
`ω_j - ω_k = λ r (sin(θ_j - θ₀) - sin(θ_k - θ₀))`. -/
theorem phaseLocked_sin_diff {N : ℕ} {ω : Fin N → ℝ} {lam θ₀ r : ℝ} {θ : Fin N → ℝ} {j k : Fin N}
    (hJ : spinMeanField N (fun m ↦ planarSpin (θ m)) = r • planarSpin θ₀)
    (hlock : IsPhaseLockedAt N ω lam θ j k) :
    ω j - ω k = lam * r * (Real.sin (θ j - θ₀) - Real.sin (θ k - θ₀)) := by
  have hrel : ∀ m : Fin N, kuramotoRHS N ω lam θ m = ω m - lam * r * Real.sin (θ m - θ₀) := fun m ↦
    by rw [kuramotoRHS_eq_sub_inner_e3_cross, hJ,
      cross_eq_inner_cross_e3_smul (by rw [inner_smul_right, inner_e3_planarSpin, mul_zero])
        (inner_e3_planarSpin (θ m)), inner_smul_right, real_inner_self_eq_norm_sq, norm_e3,
      one_pow, mul_one, ← spinDual_def, inner_spinDual_planarSpin]; ring
  have heq : ω j - lam * r * Real.sin (θ j - θ₀) = ω k - lam * r * Real.sin (θ k - θ₀) := by
    simpa [isPhaseLockedAt_iff, hrel] using hlock
  linarith

/-- Sign-resolved cosine formula (`solution`, `L508`). -/
theorem cos_eq_sign_mul_sqrt {φ ω Ω lam Jnorm ε : ℝ}
    (hsin : Real.sin φ = (ω - Ω) / (lam * Jnorm))
    (hε : ε = 1 ∨ ε = -1) (hsign : 0 ≤ ε * Real.cos φ) :
    Real.cos φ = ε * Real.sqrt (1 - ((ω - Ω) / (lam * Jnorm)) ^ 2) := by
  have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hprod_sq : (ε * Real.cos φ) ^ 2 = 1 - ((ω - Ω) / (lam * Jnorm)) ^ 2 := by
    rw [mul_pow, hεsq, one_mul, ← hsin]; linarith [Real.sin_sq_add_cos_sq φ]
  rw [← hprod_sq, Real.sqrt_sq hsign]
  calc Real.cos φ = ε ^ 2 * Real.cos φ := by rw [hεsq, one_mul]
    _ = ε * (ε * Real.cos φ) := by ring

/-- Exact self-consistency equation for the order parameter magnitude (`critical`, `L516`). -/
theorem orderParam_critical_eq {N : ℕ} {ω φ ε : Fin N → ℝ} {lam Jnorm : ℝ}
    (hsin : ∀ j : Fin N, Real.sin (φ j) = (ω j - meanFreq N ω) / (lam * Jnorm))
    (hε : ∀ j : Fin N, ε j = 1 ∨ ε j = -1) (hsign : ∀ j : Fin N, 0 ≤ ε j * Real.cos (φ j))
    (hJ : Jnorm = (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (φ j)) :
    Jnorm = (N : ℝ)⁻¹ * ∑ j : Fin N,
      ε j * Real.sqrt (1 - ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 2) := by
  conv_lhs => rw [hJ]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ cos_eq_sign_mul_sqrt (hsin j) (hε j) (hsign j)

/-- Elementary quadratic remainder bound: for `0 ≤ x ≤ 1 / 2`,
`|√(1 - x) - (1 - x / 2)| ≤ x² / 4`. -/
theorem abs_sqrt_one_sub_sub_linear_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |Real.sqrt (1 - x) - (1 - x / 2)| ≤ x ^ 2 / 4 := by
  have hupper : Real.sqrt (1 - x) ≤ 1 - x / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hlower : 1 - x / 2 - x ^ 2 / 4 ≤ Real.sqrt (1 - x) := by
    refine (Real.le_sqrt (by nlinarith) (by linarith)).mpr ?_
    have hfac : (1 - x) - (1 - x / 2 - x ^ 2 / 4) ^ 2 = (x ^ 2 / 16) * (4 - 4 * x - x ^ 2) := by
      ring
    have hpos : 0 ≤ 4 - 4 * x - x ^ 2 := by nlinarith
    linarith [show 0 ≤ (1 - x) - (1 - x / 2 - x ^ 2 / 4) ^ 2 by rw [hfac]; positivity]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quantitative `O(1 / λ⁴)` asymptotic expansion bound for the order parameter (`L526`). -/
theorem orderParam_asymptotic_error_bound {N : ℕ} {ω ε : Fin N → ℝ} {lam Jnorm : ℝ}
    (hε : ∀ j : Fin N, ε j = 1 ∨ ε j = -1)
    (hJ : Jnorm = (N : ℝ)⁻¹ * ∑ j : Fin N,
      ε j * Real.sqrt (1 - ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 2))
    (hsmall : ∀ j : Fin N, ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 2 ≤ 1 / 2) :
    let Nplus : ℕ := (Finset.univ.filter fun j : Fin N ↦ ε j = 1).card
    let Nminus : ℕ := (Finset.univ.filter fun j : Fin N ↦ ε j = -1).card
    |Jnorm - (((Nplus : ℝ) - (Nminus : ℝ)) / N -
        (1 / (2 * (lam * Jnorm) ^ 2)) *
          ((N : ℝ)⁻¹ * ∑ j : Fin N, ε j * (ω j - meanFreq N ω) ^ 2))| ≤
      (N : ℝ)⁻¹ * ∑ j : Fin N, ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 4 := by
  intro Nplus Nminus
  have hsum_eps : ∑ j : Fin N, ε j = (Nplus : ℝ) - (Nminus : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ ε j = 1)]
    have hset : Finset.univ.filter (fun j : Fin N ↦ ¬ε j = 1) =
        Finset.univ.filter (fun j : Fin N ↦ ε j = -1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hε j with h1 | h1 <;> rw [h1] <;> norm_num
    rw [hset, Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  set x : Fin N → ℝ := fun j ↦ ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 2
  have hexpand : ∑ j : Fin N, ε j * (Real.sqrt (1 - x j) - (1 - x j / 2)) =
      (∑ j : Fin N, ε j * Real.sqrt (1 - x j)) - (∑ j : Fin N, ε j) +
        (1 / (2 * (lam * Jnorm) ^ 2)) * ∑ j : Fin N, ε j * (ω j - meanFreq N ω) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [x]; rw [div_pow]; ring
  rw [show Jnorm - (((Nplus : ℝ) - (Nminus : ℝ)) / N - (1 / (2 * (lam * Jnorm) ^ 2)) *
      ((N : ℝ)⁻¹ * ∑ j : Fin N, ε j * (ω j - meanFreq N ω) ^ 2)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ε j * (Real.sqrt (1 - x j) - (1 - x j / 2)) by
      rw [hexpand, ← hsum_eps, div_eq_inv_mul]; linarith [hJ], abs_mul, abs_inv, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hε_abs : |ε j| = 1 := by rcases hε j with h1 | h1 <;> simp [h1]
  rw [abs_mul, hε_abs, one_mul]
  have hrem := abs_sqrt_one_sub_sub_linear_le (sq_nonneg ((ω j - meanFreq N ω) / (lam * Jnorm)))
    (hsmall j)
  have hpow : x j ^ 2 = ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 4 := by dsimp only [x]; ring
  nlinarith [sq_nonneg (x j)]

/-- Complete synchronization limit (`L634`): specialization to `ε_j = 1` for all `j`. -/
theorem orderParam_complete_sync_asymptotic_bound {N : ℕ} (hN : N ≠ 0) {ω : Fin N → ℝ}
    {lam Jnorm : ℝ}
    (hJ : Jnorm = (N : ℝ)⁻¹ * ∑ j : Fin N,
      Real.sqrt (1 - ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 2))
    (hsmall : ∀ j : Fin N, ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 2 ≤ 1 / 2) :
    |Jnorm - (1 - (1 / (2 * (lam * Jnorm) ^ 2)) *
        ((N : ℝ)⁻¹ * ∑ j : Fin N, (ω j - meanFreq N ω) ^ 2))| ≤
      (N : ℝ)⁻¹ * ∑ j : Fin N, ((ω j - meanFreq N ω) / (lam * Jnorm)) ^ 4 := by
  have hb := orderParam_asymptotic_error_bound (ω := ω) (ε := fun _ : Fin N ↦ (1 : ℝ))
    (lam := lam) (Jnorm := Jnorm) (fun _ ↦ Or.inl rfl) (by simpa using hJ) hsmall
  dsimp only at hb
  rw [show (Finset.univ.filter fun _ : Fin N ↦ (1 : ℝ) = 1).card = N by simp,
    show (Finset.univ.filter fun _ : Fin N ↦ (1 : ℝ) = -1).card = 0 by
      simp [show (1 : ℝ) ≠ -1 by norm_num]] at hb
  simpa [div_self (Nat.cast_ne_zero (R := ℝ).mpr hN)] using hb

/-- Equal-frequency order-parameter dynamics (`L540`, exact with `1/N`):
`(1/2) d/dt ‖J‖² = (λ / N) ∑ ⟪P_j, J⟫²`. -/
theorem hasDerivAt_half_norm_sq_spinMeanField_constFreq {N : ℕ} {Ω lam : ℝ}
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N (fun _ ↦ Ω) lam S)
    (hcopl : ∀ t (j : Fin N), ⟪e3, S t j⟫ = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖spinMeanField N (S s)‖ ^ 2)
      ((lam / N) * ∑ j : Fin N, ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2) t := by
  have h := hasDerivAt_half_norm_sq_spinMeanField hS hcopl t
  rw [show ∑ j : Fin N, Ω * ⟪spinDual (S t j), spinMeanField N (S t)⟫ = 0 by
    rw [← Finset.mul_sum, sum_inner_spinDual_meanField_eq_zero, mul_zero]] at h
  convert h using 1; ring

/-- Equal-frequency equilibrium dichotomy (`L540`–`L543`) in vector form. -/
theorem equalFreq_equilibrium_iff {N : ℕ} (hN : N ≠ 0) (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (lam / N) * ∑ j : Fin N, ⟪spinDual (S j), spinMeanField N S⟫ ^ 2 = 0 ↔
      lam = 0 ∨ spinMeanField N S = 0 ∨
        ∀ j : Fin N, ⟪spinDual (S j), spinMeanField N S⟫ = 0 := by
  rw [mul_eq_zero, div_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (h1.resolve_right (Nat.cast_ne_zero.mpr hN)))
      (fun h2 ↦ Or.inr (Or.inr fun j ↦ sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j)))),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1)) (fun h2 ↦ h2.elim
      (fun hJ ↦ Or.inr fun _ _ ↦ by simp [hJ]) (fun ha ↦ Or.inr fun j _ ↦ by simp [ha j]))⟩

/-- Equal-frequency equilibrium dichotomy (`L540`–`L543`) in relative-angle form. -/
theorem equalFreq_equilibrium_sin_iff {N : ℕ} (lam : ℝ) (J : EuclideanSpace ℝ (Fin 3))
    (φ : Fin N → ℝ) :
    lam * ‖J‖ * ∑ j : Fin N, Real.sin (φ j) ^ 2 = 0 ↔
      lam = 0 ∨ J = 0 ∨ ∀ j : Fin N, Real.sin (φ j) = 0 := by
  rw [mul_eq_zero, mul_eq_zero, norm_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2)))
      (fun h2 ↦ Or.inr (Or.inr fun j ↦ sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j)))),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1)) (fun h2 ↦ h2.elim
      (fun hJ ↦ Or.inl (Or.inr hJ)) (fun ha ↦ Or.inr fun j _ ↦ by simp [ha j]))⟩

/-- Exact derivative of `‖J(t)‖` for equal frequencies (`L550` corrected with `‖J‖ / N`). -/
theorem hasDerivAt_norm_spinMeanField_constFreq {N : ℕ} {Ω lam : ℝ}
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N (fun _ ↦ Ω) lam S)
    (hcopl : ∀ t (j : Fin N), ⟪e3, S t j⟫ = 0) {t : ℝ} (hJne : spinMeanField N (S t) ≠ 0) :
    HasDerivAt (fun s ↦ ‖spinMeanField N (S s)‖)
      ((lam / ((N : ℝ) * ‖spinMeanField N (S t)‖)) *
        ∑ j : Fin N, ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2) t := by
  have hsq : HasDerivAt (fun s ↦ ‖spinMeanField N (S s)‖ ^ 2)
      (2 * ((lam / N) * ∑ j : Fin N, ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2)) t := by
    convert (hasDerivAt_half_norm_sq_spinMeanField_constFreq hS hcopl t).const_mul (2 : ℝ) using 1
    funext s; ring
  have hpos : 0 < ‖spinMeanField N (S t)‖ := norm_pos_iff.mpr hJne
  have hcomp : HasDerivAt (fun s ↦ Real.sqrt (‖spinMeanField N (S s)‖ ^ 2))
      (1 / (2 * Real.sqrt (‖spinMeanField N (S t)‖ ^ 2)) *
        (2 * ((lam / N) * ∑ j : Fin N, ⟪spinDual (S t j), spinMeanField N (S t)⟫ ^ 2))) t :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp t hsq
  rw [show (fun s ↦ Real.sqrt (‖spinMeanField N (S s)‖ ^ 2)) = fun s ↦ ‖spinMeanField N (S s)‖ from
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1; field_simp [hpos.ne']

/-- Relative-angle form of `d/dt ‖J(t)‖` for equal-frequency planar spins (`L550` corrected):
`d/dt ‖J(t)‖ = (λ ‖J(t)‖ / N) ∑ sin²(θ_j(t) - θ₀)`. -/
theorem hasDerivAt_norm_spinMeanField_constFreq_planar {N : ℕ} {Ω lam θ₀ : ℝ} {θ : ℝ → Fin N → ℝ}
    (hS : IsSpinSolution N (fun _ ↦ Ω) lam (fun s j ↦ planarSpin (θ s j)))
    {t : ℝ} (hJne : spinMeanField N (fun j ↦ planarSpin (θ t j)) ≠ 0)
    (hJ : spinMeanField N (fun j ↦ planarSpin (θ t j)) =
      ‖spinMeanField N (fun j ↦ planarSpin (θ t j))‖ • planarSpin θ₀) :
    HasDerivAt (fun s ↦ ‖spinMeanField N (fun j ↦ planarSpin (θ s j))‖)
      ((lam * ‖spinMeanField N (fun j ↦ planarSpin (θ t j))‖ / N) *
        ∑ j : Fin N, Real.sin (θ t j - θ₀) ^ 2) t := by
  have h := hasDerivAt_norm_spinMeanField_constFreq hS (fun s j ↦ inner_e3_planarSpin (θ s j)) hJne
  have hP : ∀ j : Fin N, ⟪spinDual (planarSpin (θ t j)),
      spinMeanField N (fun k ↦ planarSpin (θ t k))⟫ =
      ‖spinMeanField N (fun k ↦ planarSpin (θ t k))‖ * Real.sin (θ t j - θ₀) := fun j ↦ by
    conv_lhs => rw [hJ]; exact inner_spinDual_planarSpin (θ t j) θ₀ _
  convert h using 1; simp_rw [hP, mul_pow, ← Finset.mul_sum]
  field_simp [norm_ne_zero_iff.mpr hJne]

/-- Monotonicity of `‖J(t)‖` (`L550`–`L553`): for equal frequencies and `0 ≤ λ`,
`t ↦ ‖J(t)‖` is globally nondecreasing on `ℝ`. -/
theorem monotone_norm_spinMeanField_constFreq {N : ℕ} {Ω lam : ℝ} (hlam : 0 ≤ lam)
    {S : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} (hS : IsSpinSolution N (fun _ ↦ Ω) lam S)
    (hcopl : ∀ t (j : Fin N), ⟪e3, S t j⟫ = 0) : Monotone (fun t ↦ ‖spinMeanField N (S t)‖) := by
  have hmono : Monotone (fun t ↦ (1 / 2 : ℝ) * ‖spinMeanField N (S t)‖ ^ 2) :=
    monotone_of_deriv_nonneg
      (fun t ↦ (hasDerivAt_half_norm_sq_spinMeanField_constFreq hS hcopl t).differentiableAt)
      (fun t ↦ by
        rw [(hasDerivAt_half_norm_sq_spinMeanField_constFreq hS hcopl t).deriv]; positivity)
  intro t₁ t₂ hle
  nlinarith [hmono hle, norm_nonneg (spinMeanField N (S t₁)), norm_nonneg (spinMeanField N (S t₂))]

end GlobalProperties

section SpinFlipKinkDynamics

/-- Kink relaxation rate `Λ_ω = √((λ J)² - (ω - Ω)²)` (`L590`). -/
noncomputable def kinkRate (lam Jnorm ω Ω : ℝ) : ℝ := Real.sqrt ((lam * Jnorm) ^ 2 - (ω - Ω) ^ 2)
theorem kinkRate_def (lam Jnorm ω Ω : ℝ) :
    kinkRate lam Jnorm ω Ω = Real.sqrt ((lam * Jnorm) ^ 2 - (ω - Ω) ^ 2) := rfl

/-- Exact 1-spin kink relaxation trajectory `δ(t) = 2 arctan(tan(δ₀ / 2) e^{-Λ t})` (`relax`,
`L590`). -/
noncomputable def kinkRelaxation (Λ δ₀ t : ℝ) : ℝ :=
  2 * Real.arctan (Real.tan (δ₀ / 2) * Real.exp (-Λ * t))
theorem kinkRelaxation_def (Λ δ₀ t : ℝ) :
    kinkRelaxation Λ δ₀ t = 2 * Real.arctan (Real.tan (δ₀ / 2) * Real.exp (-Λ * t)) := rfl

/-- Exact solitary-spin perturbation identity (`L577`–`L581`). -/
theorem solitary_spin_perturbation_eq {ω Ω lam Jnorm φ₀ δ : ℝ}
    (hlJ : 0 < lam * Jnorm) (hsin : Real.sin φ₀ = (ω - Ω) / (lam * Jnorm))
    (hcos : 0 < Real.cos φ₀) :
    ω - Ω - lam * Jnorm * Real.sin (φ₀ + δ) =
      (ω - Ω) * (1 - Real.cos δ) - kinkRate lam Jnorm ω Ω * Real.sin δ := by
  have hfreq : ω - Ω = lam * Jnorm * Real.sin φ₀ := by rw [hsin, mul_div_cancel₀ _ hlJ.ne']
  have hrate : kinkRate lam Jnorm ω Ω = lam * Jnorm * Real.cos φ₀ := by
    rw [kinkRate_def, hfreq, show (lam * Jnorm) ^ 2 - (lam * Jnorm * Real.sin φ₀) ^ 2 =
      (lam * Jnorm * Real.cos φ₀) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq φ₀],
      Real.sqrt_sq (mul_pos hlJ hcos).le]
  rw [hrate, Real.sin_add, hfreq]; ring

/-- Trigonometric double-angle identity `sin(2 arctan x) = 2 x / (1 + x²)`. -/
theorem sin_two_mul_arctan (x : ℝ) : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  field_simp [Real.sqrt_ne_zero'.mpr hpos]; rw [Real.sq_sqrt hpos.le]

/-- Exact ODE verification for `relax` (`L590`): `kinkRelaxation Λ δ₀` solves
`δ̇(t) = -Λ sin(δ(t))` identically on `ℝ`. -/
theorem hasDerivAt_kinkRelaxation (Λ δ₀ t : ℝ) :
    HasDerivAt (kinkRelaxation Λ δ₀) (-Λ * Real.sin (kinkRelaxation Λ δ₀ t)) t := by
  let u : ℝ → ℝ := fun s ↦ Real.tan (δ₀ / 2) * Real.exp (-Λ * s)
  have hu : HasDerivAt u (-Λ * u t) t := by
    convert ((hasDerivAt_id t).const_mul (-Λ) |>.exp).const_mul (Real.tan (δ₀ / 2)) using 1
    · funext s; simp [u]
    · dsimp only [u, id]; ring
  change HasDerivAt (fun s ↦ 2 * (Real.arctan ∘ u) s) _ t
  convert (((Real.hasDerivAt_arctan (u t)).comp t hu).const_mul (2 : ℝ)) using 1
  rw [kinkRelaxation_def, sin_two_mul_arctan (u t)]; dsimp only [u]; ring

/-- Initial condition for `kinkRelaxation`: for `δ₀ ∈ (-π, π)`, `kinkRelaxation Λ δ₀ 0 = δ₀`. -/
theorem kinkRelaxation_zero (Λ : ℝ) {δ₀ : ℝ} (hδ : δ₀ ∈ Set.Ioo (-Real.pi) Real.pi) :
    kinkRelaxation Λ δ₀ 0 = δ₀ := by
  rw [kinkRelaxation_def, mul_zero, Real.exp_zero, mul_one,
    Real.arctan_tan (by linarith [hδ.1]) (by linarith [hδ.2])]; ring

/-- Exponential relaxation to equilibrium (`L638`): for `0 < Λ`, `kinkRelaxation Λ δ₀ t → 0`. -/
theorem tendsto_kinkRelaxation_atTop {Λ : ℝ} (hΛ : 0 < Λ) (δ₀ : ℝ) :
    Tendsto (kinkRelaxation Λ δ₀) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ ↦ Real.tan (δ₀ / 2) * Real.exp (-(Λ * t))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hΛ tendsto_id)).const_mul (Real.tan (δ₀ / 2))
  rw [show kinkRelaxation Λ δ₀ = fun t ↦ 2 * Real.arctan (Real.tan (δ₀ / 2) *
    Real.exp (-(Λ * t))) from funext fun t ↦ by simp [kinkRelaxation_def, neg_mul]]
  simpa [Real.arctan_zero] using (Real.continuous_arctan.continuousAt.tendsto.comp hu).const_mul 2

/-- In the equal-frequency limit `ω = Ω`, the kink decay rate equals `λ J` (`L593`, `L638`). -/
theorem kinkRate_eq_of_equalFreq {lam Jnorm Ω : ℝ} (hlJ : 0 ≤ lam * Jnorm) :
    kinkRate lam Jnorm Ω Ω = lam * Jnorm := by simp [kinkRate_def, Real.sqrt_sq hlJ]

/-- Concrete counterexample to the missing minus sign in `L584` at `Λ = 1`, `δ₀ = π / 2`, `t = 0`:
`δ̇(0) = -1 = -Λ sin(δ(0))`, whereas `L584` claims `+Λ sin(δ(0)) = 1`. -/
theorem kink_sign_erratum_example :
    deriv (kinkRelaxation 1 (Real.pi / 2)) 0 = -1 ∧
    (1 : ℝ) * Real.sin (kinkRelaxation 1 (Real.pi / 2) 0) = 1 ∧
    deriv (kinkRelaxation 1 (Real.pi / 2)) 0 ≠
      (1 : ℝ) * Real.sin (kinkRelaxation 1 (Real.pi / 2) 0) := by
  have h0 : kinkRelaxation 1 (Real.pi / 2) 0 = Real.pi / 2 :=
    kinkRelaxation_zero 1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hd : deriv (kinkRelaxation 1 (Real.pi / 2)) 0 = -1 := by
    rw [(hasDerivAt_kinkRelaxation 1 (Real.pi / 2) 0).deriv, h0, Real.sin_pi_div_two]; norm_num
  exact ⟨hd, by rw [h0, Real.sin_pi_div_two]; norm_num,
    by rw [hd, h0, Real.sin_pi_div_two]; norm_num⟩

/-- Concrete global `N = 2` counterexample to the missing `1/N` factor in `L470` and `‖J‖ / N`
factor in `L550`: `θ(t) = ![-φ t, φ t]` (`φ(t) = arctan(e^{-t})`, `ω = 0`, `λ = 1`) solves
`IsSpinSolution`, with `(1/2) d/dt ‖J‖² = 1/4 ≠ 1/2` and `d/dt ‖J‖ = √2 / 4 ≠ 1` at `t = 0`. -/
theorem order_param_deriv_erratum_example :
    let φ : ℝ → ℝ := fun t ↦ Real.arctan (Real.exp (-t))
    let θ : ℝ → Fin 2 → ℝ := fun t j ↦ if j = 0 then -φ t else φ t
    let S : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun t j ↦ planarSpin (θ t j)
    let J₀ : EuclideanSpace ℝ (Fin 3) := spinMeanField 2 (S 0)
    IsSpinSolution 2 (fun _ ↦ 0) 1 S ∧
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖spinMeanField 2 (S s)‖ ^ 2) (1 / 4 : ℝ) 0 ∧
    (-∑ j : Fin 2, (0 : ℝ) * ⟪spinDual (S 0 j), J₀⟫ +
      (1 : ℝ) * ∑ j : Fin 2, ⟪spinDual (S 0 j), J₀⟫ ^ 2) = 1 / 2 ∧
    HasDerivAt (fun s ↦ ‖spinMeanField 2 (S s)‖) (Real.sqrt 2 / 4) 0 ∧
    (1 : ℝ) * ∑ j : Fin 2, Real.sin (θ 0 j) ^ 2 = 1 := by
  intro φ θ S J₀
  have hφ_deriv : ∀ t, HasDerivAt φ (-(1 / 2 : ℝ) * Real.sin (2 * φ t)) t := fun t ↦ by
    have htan : Real.tan (Real.pi / 2 / 2) = 1 := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    rw [show φ = fun s ↦ (1 / 2 : ℝ) * kinkRelaxation 1 (Real.pi / 2) s from
      funext fun s ↦ by simp [φ, kinkRelaxation_def, htan]]
    convert (hasDerivAt_kinkRelaxation 1 (Real.pi / 2) t).const_mul (1 / 2 : ℝ) using 1
    simp [kinkRelaxation_def, htan]
  have hS : IsSpinSolution 2 (fun _ ↦ 0) 1 S := isSpinSolution_planarSpin_of_isKuramotoSolution
    fun t j ↦ by
      fin_cases j
      · simp only [Fin.zero_eta, ↓reduceIte, θ]; convert (hφ_deriv t).neg using 1
        simp only [kuramotoRHS_def, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
          sub_self, Real.sin_zero, zero_add]; rw [show φ t - -φ t = 2 * φ t by ring]; ring
      · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, θ]; convert hφ_deriv t using 1
        simp only [kuramotoRHS_def, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
          sub_self, Real.sin_zero, add_zero]
        rw [show -φ t - φ t = -(2 * φ t) by ring, Real.sin_neg]; ring
  have hφ0 : φ 0 = Real.pi / 4 := by simp [φ, Real.arctan_one]
  have hJ0_eq : J₀ = (Real.sqrt 2 / 2) • planarSpin 0 := by
    ext i
    simp only [J₀, spinMeanField_def, S, θ, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, hφ0, planarSpin_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Real.cos_zero, Real.sin_zero]
    fin_cases i <;> simp
    ring
  have hJ0_norm : ‖J₀‖ = Real.sqrt 2 / 2 := by
    rw [hJ0_eq, norm_smul, norm_planarSpin, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hJ0_ne : J₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hJ0_norm; linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum_P : ∑ j : Fin 2, ⟪spinDual (S 0 j), J₀⟫ ^ 2 = 1 / 2 := by
    rw [Fin.sum_univ_two]
    have h0 : ⟪spinDual (S 0 0), J₀⟫ = -(1 / 2 : ℝ) := by
      simp only [S, θ, ↓reduceIte, hφ0, hJ0_eq, inner_spinDual_planarSpin, sub_zero, Real.sin_neg,
        Real.sin_pi_div_four]; nlinarith
    have h1 : ⟪spinDual (S 0 1), J₀⟫ = 1 / 2 := by
      simp only [S, θ, one_ne_zero, ↓reduceIte, hφ0, hJ0_eq, inner_spinDual_planarSpin, sub_zero,
        Real.sin_pi_div_four]; nlinarith
    rw [h0, h1]; norm_num
  refine ⟨hS, ?_, by simp [hsum_P], ?_, ?_⟩
  · convert hasDerivAt_half_norm_sq_spinMeanField_constFreq hS
      (fun s j ↦ inner_e3_planarSpin (θ s j)) 0 using 1
    change (1 / 4 : ℝ) = (1 / (2 : ℕ)) * ∑ j : Fin 2, ⟪spinDual (S 0 j), J₀⟫ ^ 2
    rw [hsum_P]; norm_num
  · convert hasDerivAt_norm_spinMeanField_constFreq hS
      (fun s j ↦ inner_e3_planarSpin (θ s j)) hJ0_ne using 1
    change Real.sqrt 2 / 4 = (1 / ((2 : ℕ) * ‖J₀‖)) * ∑ j : Fin 2, ⟪spinDual (S 0 j), J₀⟫ ^ 2
    rw [hsum_P, hJ0_norm]; have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; norm_num [Real.sq_sqrt]
  · rw [Fin.sum_univ_two]
    simp only [θ, ↓reduceIte, one_ne_zero, hφ0, Real.sin_neg, Real.sin_pi_div_four]; nlinarith

/-- Right-hand side for the first spin in the two-spin system (`2-spins`, `L600`). -/
noncomputable def twoSpinRHS₁ (N : ℕ) (ω₁ Ω lam J φ₁ φ₂ : ℝ) : ℝ :=
  ω₁ - Ω - lam * J * Real.sin φ₁ - (lam / N) * Real.sin (φ₁ - φ₂)

/-- Right-hand side for the second spin in the two-spin system (`2-spins`, `L602`). -/
noncomputable def twoSpinRHS₂ (N : ℕ) (ω₂ Ω lam J φ₁ φ₂ : ℝ) : ℝ :=
  ω₂ - Ω - lam * J * Real.sin φ₂ - (lam / N) * Real.sin (φ₂ - φ₁)

private theorem sin_sum_sub_decomp (φ₁ φ₂ : ℝ) :
    Real.sin φ₁ = Real.sin ((φ₁ + φ₂) / 2) * Real.cos ((φ₁ - φ₂) / 2) +
      Real.cos ((φ₁ + φ₂) / 2) * Real.sin ((φ₁ - φ₂) / 2) ∧
    Real.sin φ₂ = Real.sin ((φ₁ + φ₂) / 2) * Real.cos ((φ₁ - φ₂) / 2) -
      Real.cos ((φ₁ + φ₂) / 2) * Real.sin ((φ₁ - φ₂) / 2) :=
  ⟨by rw [← Real.sin_add]; congr 1; ring, by rw [← Real.sin_sub]; congr 1; ring⟩

/-- Exact symmetric two-spin transformation (`L612`):
`(φ̇₁ + φ̇₂) / 2 = ((ω₁ + ω₂) / 2 - Ω) - λ J cos δ sin σ`. -/
theorem twoSpin_sigma_rhs (N : ℕ) (ω₁ ω₂ Ω lam J φ₁ φ₂ : ℝ) :
    (twoSpinRHS₁ N ω₁ Ω lam J φ₁ φ₂ + twoSpinRHS₂ N ω₂ Ω lam J φ₁ φ₂) / 2 =
      ((ω₁ + ω₂) / 2 - Ω) -
        lam * J * Real.cos ((φ₁ - φ₂) / 2) * Real.sin ((φ₁ + φ₂) / 2) := by
  rcases sin_sum_sub_decomp φ₁ φ₂ with ⟨h1, h2⟩
  have ho : Real.sin (φ₂ - φ₁) = -Real.sin (φ₁ - φ₂) := by rw [← Real.sin_neg, neg_sub]
  dsimp only [twoSpinRHS₁, twoSpinRHS₂]; rw [ho, h1, h2]; ring

/-- Exact antisymmetric two-spin transformation (`L614` corrected with `sin(2 δ)`):
`(φ̇₁ - φ̇₂) / 2 = (ω₁ - ω₂) / 2 - λ J sin δ cos σ - (λ / N) sin(2 δ)`. -/
theorem twoSpin_delta_rhs (N : ℕ) (ω₁ ω₂ Ω lam J φ₁ φ₂ : ℝ) :
    (twoSpinRHS₁ N ω₁ Ω lam J φ₁ φ₂ - twoSpinRHS₂ N ω₂ Ω lam J φ₁ φ₂) / 2 =
      (ω₁ - ω₂) / 2 - lam * J * Real.sin ((φ₁ - φ₂) / 2) * Real.cos ((φ₁ + φ₂) / 2) -
        (lam / N) * Real.sin (2 * ((φ₁ - φ₂) / 2)) := by
  rcases sin_sum_sub_decomp φ₁ φ₂ with ⟨h1, h2⟩
  have ho : Real.sin (φ₂ - φ₁) = -Real.sin (φ₁ - φ₂) := by rw [← Real.sin_neg, neg_sub]
  have hd : Real.sin (φ₁ - φ₂) = Real.sin (2 * ((φ₁ - φ₂) / 2)) := by congr 1; ring
  dsimp only [twoSpinRHS₁, twoSpinRHS₂]; rw [ho, h1, h2, hd]; ring

/-- ODE form of the two-spin `(σ, δ)` transformation (`L612`, corrected `L614`). -/
theorem hasDerivAt_twoSpin_sigma_delta {N : ℕ} {ω₁ ω₂ Ω lam J : ℝ} {φ₁ φ₂ : ℝ → ℝ} {t : ℝ}
    (h1 : HasDerivAt φ₁ (twoSpinRHS₁ N ω₁ Ω lam J (φ₁ t) (φ₂ t)) t)
    (h2 : HasDerivAt φ₂ (twoSpinRHS₂ N ω₂ Ω lam J (φ₁ t) (φ₂ t)) t) :
    HasDerivAt (fun s ↦ (φ₁ s + φ₂ s) / 2)
      (((ω₁ + ω₂) / 2 - Ω) -
        lam * J * Real.cos ((φ₁ t - φ₂ t) / 2) * Real.sin ((φ₁ t + φ₂ t) / 2)) t ∧
    HasDerivAt (fun s ↦ (φ₁ s - φ₂ s) / 2)
      ((ω₁ - ω₂) / 2 - lam * J * Real.sin ((φ₁ t - φ₂ t) / 2) * Real.cos ((φ₁ t + φ₂ t) / 2) -
        (lam / N) * Real.sin (2 * ((φ₁ t - φ₂ t) / 2))) t :=
  ⟨by rw [← twoSpin_sigma_rhs N ω₁ ω₂ Ω lam J (φ₁ t) (φ₂ t)]; exact (h1.add h2).div_const 2,
   by rw [← twoSpin_delta_rhs N ω₁ ω₂ Ω lam J (φ₁ t) (φ₂ t)]; exact (h1.sub h2).div_const 2⟩

/-- Non-degenerate counterexample to `L614`'s `-(λ / N) sin δ` term at `N = 2`, `λ = 1`, `J = 1`,
`ω₁ = 1`, `ω₂ = 0`, `Ω = 0`, `φ₁ = π / 4`, `φ₂ = -π / 4`: `sin(2 δ) = 1 ≠ √2 / 2 = sin δ`. -/
theorem twoSpin_delta_erratum_example :
    let φ₁ : ℝ := Real.pi / 4; let φ₂ : ℝ := -(Real.pi / 4)
    let σ : ℝ := (φ₁ + φ₂) / 2; let δ : ℝ := (φ₁ - φ₂) / 2
    (twoSpinRHS₁ 2 1 0 1 1 φ₁ φ₂ - twoSpinRHS₂ 2 0 0 1 1 φ₁ φ₂) / 2 ≠
      ((1 : ℝ) - 0) / 2 - 1 * 1 * Real.sin δ * Real.cos σ - (1 / (2 : ℕ)) * Real.sin δ := by
  intro φ₁ φ₂ σ δ; rw [twoSpin_delta_rhs]; dsimp only [φ₁, φ₂, σ, δ]
  rw [show (Real.pi / 4 - -(Real.pi / 4)) / 2 = Real.pi / 4 by ring,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show (Real.pi / 4 + -(Real.pi / 4)) / 2 = 0 by ring,
    Real.cos_zero, Real.sin_pi_div_two, Real.sin_pi_div_four]
  intro heq; have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  norm_num at heq; nlinarith

/-- Large-`N` linearized two-spin equilibrium (`L622`–`L626`). -/
theorem twoSpin_largeN_linearization {ω₁ ω₂ Ω lam J σ δ : ℝ}
    (hlJ : 0 < lam * J) (hcos : 0 < Real.cos σ)
    (hσ : ((ω₁ + ω₂) / 2 - Ω) - lam * J * Real.sin σ = 0)
    (hδ : (ω₁ - ω₂) / 2 - lam * J * Real.cos σ * δ = 0) :
    Real.sin σ = (ω₁ + ω₂ - 2 * Ω) / (2 * (lam * J)) ∧
    δ = (ω₁ - ω₂) / (2 * Real.sqrt ((lam * J) ^ 2 - ((ω₁ + ω₂) / 2 - Ω) ^ 2)) := by
  have hsqrt : Real.sqrt ((lam * J) ^ 2 - ((ω₁ + ω₂) / 2 - Ω) ^ 2) = lam * J * Real.cos σ := by
    rw [show (ω₁ + ω₂) / 2 - Ω = lam * J * Real.sin σ by linarith,
      show (lam * J) ^ 2 - (lam * J * Real.sin σ) ^ 2 = (lam * J * Real.cos σ) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq σ], Real.sqrt_sq (mul_pos hlJ hcos).le]
  exact ⟨(eq_div_iff (by positivity)).mpr (by linarith),
    by rw [hsqrt, eq_div_iff (by positivity)]; linarith⟩

end SpinFlipKinkDynamics
end Papers.arxiv_2601_00113
