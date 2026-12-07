module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2601_04407.FosterInterlacing

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2601_04407.CosineFock

/-!
# Ultraviolet Convergence, Foster Modal Sum Rules, and General Herglotz Bounds

Formalizes Sections 7.1–7.6 and Theorem 7.4 of `arXiv:2601.04407v3`:
- Standing UV assumptions (Assumptions 7.1–7.3: `\label{assumption:uv_capacitance}`).
- Foster-synthesized capacitance and inverse-inductance matrices,
  positive definiteness, explicit column-zero inverse, GEP mode equations
  (`\label{eq:phi_k_solution}`, repaired `\label{eq:bc_final_form}`),
  exact participation and weighted-participation sum rules, and the real-axis Foster resolvent.
- Repaired lumped ultraviolet suppression bounds (Sec. 7.6).
- General Herglotz cumulative sum rule and unconditional Theorem 7.4(iv),
  together with pointwise Theorem 7.4(i)–(iv) under finite parallel inductance.

Distributed transmission-line asymptotics (Sec. 7.7) are formalized in
`Papers.arxiv_2601_04407.DistributedTransmissionLine`, and concrete counterexamples to the
unrepaired printed lumped bounds, Debye-Waller constant, and pointwise lacunary growth are given
in `Papers.arxiv_2601_04407.Errata`.

## Main declarations

- `fosterCapMatrix`, `fosterInvIndMatrix`, `fosterCapMatrix_quadForm`, `fosterCapMatrix_posDef`,
  `fosterInvIndMatrix_posDef`, `fosterCapMatrix_mulVec_const_inv`,
  `fosterCapMatrix_inv_mulVec_single_zero`
- `foster_gep_internal_node`, `foster_gep_boundary_eq`, `foster_gep_participation_sq`,
  `foster_gep_participation_sq_eq_effectiveCapacitance_inv`, `foster_participation_sum`,
  `foster_weighted_participation_sum`, `foster_exists_orthonormal_modes`,
  `foster_resolvent_identity`
- `foster_participation_sq_le`, `foster_zpf_and_lambda_bound`, `foster_debyeWaller_sum_le`
- `herglotz_cumulative_sum_le`, `uv_convergence_summable_of_herglotz`,
  `uv_pointwise_decay_of_finite_inductance`

## Formalization Notes

In `arXiv:2601.04407v3`:
1. `\label{eq:bc_final_form}` prints denominator `ω_n^2 - ω_k^2`; the sign matching
   `\label{eq:phi_k_solution}` and `i * ω_n * Y(i * ω_n) + 1 / L_J = 0` is `ω_k^2 - ω_n^2`.
2. `\label{eq:sharp_bound}` omits the parallel branch inductances `∑ L_k⁻¹`, and
   `\label{eq:dw_total_bound}` omits `ω_min⁻¹`; exact repaired bounds are proved in
   `foster_participation_sq_le` and `foster_debyeWaller_sum_le`.
3. Theorem 7.4(iv) holds unconditionally from the Herglotz resolvent sum rule
   (`uv_convergence_summable_of_herglotz`), whereas parts (i)–(iii) hold under finite parallel
   inductance `σ * Y_rem(σ) ≤ M₁` (`uv_pointwise_decay_of_finite_inductance`), as shown by the
   lacunary Foster family in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Matrix Filter Topology Asymptotics

noncomputable section

/-! ### Section 1: Foster-Synthesized Circuit Matrices, GEP, and Exact Modal Sum Rules -/

/-- Foster-synthesized `(N + 1) × (N + 1)` capacitance matrix. -/
def fosterCapMatrix {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases (CJ + ∑ k, C k) (fun k ↦ -C k) j)
    (fun k ↦ Fin.cases (-C k) (fun l ↦ if k = l then C k else 0) j) i

@[simp] theorem fosterCapMatrix_zero_zero {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) :
    fosterCapMatrix CJ C 0 0 = CJ + ∑ k, C k := rfl

@[simp] theorem fosterCapMatrix_zero_succ {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) (k : Fin N) :
    fosterCapMatrix CJ C 0 k.succ = -C k := rfl

@[simp] theorem fosterCapMatrix_succ_zero {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) (k : Fin N) :
    fosterCapMatrix CJ C k.succ 0 = -C k := rfl

@[simp] theorem fosterCapMatrix_succ_succ {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) (k l : Fin N) :
    fosterCapMatrix CJ C k.succ l.succ = if k = l then C k else 0 := rfl

/-- Foster-synthesized diagonal inverse-inductance matrix `diag(L_J⁻¹, L_1⁻¹, ..., L_N⁻¹)`. -/
def fosterInvIndMatrix {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (Fin.cons LJ⁻¹ (fun k ↦ (L k)⁻¹))

theorem fosterInvIndMatrix_def {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ) :
    fosterInvIndMatrix LJ L = Matrix.diagonal (Fin.cons LJ⁻¹ (fun k ↦ (L k)⁻¹)) := rfl

@[simp] theorem fosterInvIndMatrix_mulVec_zero {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ)
    (v : Fin (N + 1) → ℝ) : (fosterInvIndMatrix LJ L *ᵥ v) 0 = LJ⁻¹ * v 0 := by
  simp [fosterInvIndMatrix_def, Matrix.mulVec_diagonal]

@[simp] theorem fosterInvIndMatrix_mulVec_succ {N : ℕ} (LJ : ℝ) (L : Fin N → ℝ)
    (v : Fin (N + 1) → ℝ) (k : Fin N) :
    (fosterInvIndMatrix LJ L *ᵥ v) k.succ = (L k)⁻¹ * v k.succ := by
  simp [fosterInvIndMatrix_def, Matrix.mulVec_diagonal]

/-- Symmetry of `fosterCapMatrix`. -/
theorem fosterCapMatrix_isHermitian {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) :
    (fosterCapMatrix CJ C).IsHermitian := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · simp
  · simp
  · simp
  · simp only [conjTranspose_apply, star_trivial, fosterCapMatrix_succ_succ]
    by_cases h : l = k
    · subst h; simp
    · simp [h, Ne.symm h]

theorem fosterCapMatrix_mulVec_zero {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) (v : Fin (N + 1) → ℝ) :
    (fosterCapMatrix CJ C *ᵥ v) 0 = CJ * v 0 + ∑ k : Fin N, C k * (v 0 - v k.succ) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, fosterCapMatrix_zero_zero,
    fosterCapMatrix_zero_succ, add_mul, Finset.sum_mul]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem fosterCapMatrix_mulVec_succ {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) (v : Fin (N + 1) → ℝ)
    (k : Fin N) : (fosterCapMatrix CJ C *ᵥ v) k.succ = C k * (v k.succ - v 0) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, fosterCapMatrix_succ_zero,
    fosterCapMatrix_succ_succ, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Quadratic form identity for the Foster capacitance matrix. -/
theorem fosterCapMatrix_quadForm {N : ℕ} (CJ : ℝ) (C : Fin N → ℝ) (v : Fin (N + 1) → ℝ) :
    v ⬝ᵥ (fosterCapMatrix CJ C *ᵥ v) =
      CJ * (v 0) ^ 2 + ∑ k : Fin N, C k * (v k.succ - v 0) ^ 2 := by
  rw [dotProduct, Fin.sum_univ_succ, fosterCapMatrix_mulVec_zero]
  simp_rw [fosterCapMatrix_mulVec_succ]
  rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive definiteness of `fosterCapMatrix` for `C_J > 0` and `C_k > 0`. -/
theorem fosterCapMatrix_posDef {N : ℕ} {CJ : ℝ} {C : Fin N → ℝ} (hCJ : 0 < CJ)
    (hC : ∀ k, 0 < C k) : (fosterCapMatrix CJ C).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨fosterCapMatrix_isHermitian CJ C, fun v hv ↦ ?_⟩
  simp only [star_trivial, fosterCapMatrix_quadForm]
  have hsum_nn : 0 ≤ ∑ k : Fin N, C k * (v k.succ - v 0) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ by positivity [hC k]
  by_cases hv0 : v 0 = 0
  · have hex : ∃ k : Fin N, v k.succ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (funext fun i ↦ Fin.cases hv0 hall i)
    obtain ⟨k, hk⟩ := hex
    have hpos : 0 < ∑ j : Fin N, C j * (v j.succ - v 0) ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ by positivity [hC j])
        ⟨k, Finset.mem_univ k, by rw [hv0, sub_zero]; exact mul_pos (hC k) (sq_pos_of_ne_zero hk)⟩
    linarith [show 0 ≤ CJ * (v 0) ^ 2 by positivity]
  · linarith [mul_pos hCJ (sq_pos_of_ne_zero hv0)]

/-- Positive definiteness of `fosterInvIndMatrix` for `L_J > 0` and `L_k > 0`. -/
theorem fosterInvIndMatrix_posDef {N : ℕ} {LJ : ℝ} {L : Fin N → ℝ} (hLJ : 0 < LJ)
    (hL : ∀ k, 0 < L k) : (fosterInvIndMatrix LJ L).PosDef := by
  rw [fosterInvIndMatrix_def, Matrix.posDef_diagonal_iff]
  intro i; refine Fin.cases (inv_pos.mpr hLJ) (fun k ↦ inv_pos.mpr (hL k)) i

/-- Explicit column-zero action: `C *ᵥ (fun _ ↦ C_J⁻¹) = e_0`. -/
theorem fosterCapMatrix_mulVec_const_inv {N : ℕ} {CJ : ℝ} (hCJ : CJ ≠ 0) (C : Fin N → ℝ) :
    fosterCapMatrix CJ C *ᵥ (fun _ ↦ CJ⁻¹) = Pi.single 0 1 := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [fosterCapMatrix_mulVec_zero, mul_inv_cancel₀ hCJ]
  · simp [fosterCapMatrix_mulVec_succ]

/-- Explicit column 0 of `(fosterCapMatrix CJ C)⁻¹`: `C⁻¹ *ᵥ e_0 = fun _ ↦ C_J⁻¹`. -/
theorem fosterCapMatrix_inv_mulVec_single_zero {N : ℕ} {CJ : ℝ} {C : Fin N → ℝ} (hCJ : 0 < CJ)
    (hC : ∀ k, 0 < C k) : (fosterCapMatrix CJ C)⁻¹ *ᵥ Pi.single 0 1 = fun _ ↦ CJ⁻¹ := by
  have hdet : IsUnit (fosterCapMatrix CJ C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (fosterCapMatrix_posDef hCJ hC).isUnit
  calc (fosterCapMatrix CJ C)⁻¹ *ᵥ Pi.single 0 1
      = (fosterCapMatrix CJ C)⁻¹ *ᵥ (fosterCapMatrix CJ C *ᵥ fun _ ↦ CJ⁻¹) := by
          rw [fosterCapMatrix_mulVec_const_inv hCJ.ne' C]
    _ = ((fosterCapMatrix CJ C)⁻¹ * fosterCapMatrix CJ C) *ᵥ fun _ ↦ CJ⁻¹ :=
          Matrix.mulVec_mulVec _ _ _
    _ = fun _ ↦ CJ⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Eq. (1763): internal node amplitude `φ_k = (w² / (w² - ω_k²)) * φ_0` of a Foster GEP mode. -/
theorem foster_gep_internal_node {N : ℕ} {CJ LJ w : ℝ} {C L ω : Fin N → ℝ} {φ : Fin (N + 1) → ℝ}
    (hC : ∀ k, 0 < C k) (hL : ∀ k, 0 < L k) (hω : ∀ k, (ω k) ^ 2 = (L k * C k)⁻¹)
    (hgep : fosterInvIndMatrix LJ L *ᵥ φ = w ^ 2 • (fosterCapMatrix CJ C *ᵥ φ))
    (hne : ∀ k, w ^ 2 ≠ (ω k) ^ 2) (k : Fin N) :
    φ k.succ = (w ^ 2 / (w ^ 2 - (ω k) ^ 2)) * φ 0 := by
  have hrow := congrFun hgep k.succ
  simp only [fosterInvIndMatrix_mulVec_succ, Pi.smul_apply, smul_eq_mul,
    fosterCapMatrix_mulVec_succ] at hrow
  have hsub : w ^ 2 - (ω k) ^ 2 ≠ 0 := sub_ne_zero.mpr (hne k)
  have hLC : (L k)⁻¹ = (ω k) ^ 2 * C k := by rw [hω k]; field_simp [(hL k).ne', (hC k).ne']
  rw [hLC] at hrow
  have hlin : (w ^ 2 - (ω k) ^ 2) * φ k.succ = w ^ 2 * φ 0 :=
    mul_right_cancel₀ (hC k).ne' (by linarith)
  rw [div_mul_eq_mul_div, eq_div_iff hsub, mul_comm]; exact hlin

/-- Repaired Eq. (1770): junction boundary condition from the Foster GEP, matching
`w * fosterSusceptance CJ C ω w = L_J⁻¹`. -/
theorem foster_gep_boundary_eq {N : ℕ} {CJ LJ w : ℝ} {C L ω : Fin N → ℝ} {φ : Fin (N + 1) → ℝ}
    (hC : ∀ k, 0 < C k) (hL : ∀ k, 0 < L k) (hω : ∀ k, (ω k) ^ 2 = (L k * C k)⁻¹)
    (hgep : fosterInvIndMatrix LJ L *ᵥ φ = w ^ 2 • (fosterCapMatrix CJ C *ᵥ φ))
    (hne : ∀ k, w ^ 2 ≠ (ω k) ^ 2) (hφ0 : φ 0 ≠ 0) :
    LJ⁻¹ = w ^ 2 * CJ + ∑ k : Fin N, w ^ 2 * C k * (ω k) ^ 2 / ((ω k) ^ 2 - w ^ 2) ∧
      LJ⁻¹ = w * fosterSusceptance CJ C ω w := by
  have hrow := congrFun hgep 0
  simp only [fosterInvIndMatrix_mulVec_zero, Pi.smul_apply, smul_eq_mul,
    fosterCapMatrix_mulVec_zero] at hrow
  have hterm : ∀ k : Fin N, C k * (φ 0 - φ k.succ) =
      (C k * (ω k) ^ 2 / ((ω k) ^ 2 - w ^ 2)) * φ 0 := fun k ↦ by
    rw [foster_gep_internal_node hC hL hω hgep hne k]
    have h1 : w ^ 2 - (ω k) ^ 2 ≠ 0 := sub_ne_zero.mpr (hne k)
    have h2 : (ω k) ^ 2 - w ^ 2 ≠ 0 := sub_ne_zero.mpr (hne k).symm
    field_simp [h1, h2]; ring
  simp_rw [hterm, ← Finset.sum_mul] at hrow
  have h1 : LJ⁻¹ = w ^ 2 * CJ + ∑ k : Fin N, w ^ 2 * C k * (ω k) ^ 2 / ((ω k) ^ 2 - w ^ 2) := by
    have hmul : LJ⁻¹ * φ 0 = (w ^ 2 * CJ +
        ∑ k : Fin N, w ^ 2 * C k * (ω k) ^ 2 / ((ω k) ^ 2 - w ^ 2)) * φ 0 := by
      rw [hrow, mul_add, add_mul, ← mul_assoc (w ^ 2) (∑ i : Fin N, _), Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact mul_right_cancel₀ hφ0 hmul
  refine ⟨h1, ?_⟩
  rw [h1, fosterSusceptance_apply, mul_add, Finset.mul_sum]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Eq. (1777) and positive-sum denominator identity for `C`-normalized Foster GEP modes. -/
theorem foster_gep_participation_sq {N : ℕ} {CJ LJ w : ℝ} {C L ω : Fin N → ℝ}
    {φ : Fin (N + 1) → ℝ} (hC : ∀ k, 0 < C k) (hL : ∀ k, 0 < L k)
    (hω : ∀ k, (ω k) ^ 2 = (L k * C k)⁻¹)
    (hgep : fosterInvIndMatrix LJ L *ᵥ φ = w ^ 2 • (fosterCapMatrix CJ C *ᵥ φ))
    (hne : ∀ k, w ^ 2 ≠ (ω k) ^ 2) (hnorm : φ ⬝ᵥ (fosterCapMatrix CJ C *ᵥ φ) = 1) :
    (φ 0) ^ 2 = (CJ + ∑ k : Fin N, C k * (ω k) ^ 4 / (w ^ 2 - (ω k) ^ 2) ^ 2)⁻¹ ∧
      CJ + ∑ k : Fin N, C k * (ω k) ^ 4 / (w ^ 2 - (ω k) ^ 2) ^ 2 =
        (CJ + ∑ k : Fin N, C k) +
          ∑ k : Fin N, C k * w ^ 2 * (2 * (ω k) ^ 2 - w ^ 2) / (w ^ 2 - (ω k) ^ 2) ^ 2 := by
  have hdiff : ∀ k : Fin N, (φ k.succ - φ 0) ^ 2 =
      ((ω k) ^ 4 / (w ^ 2 - (ω k) ^ 2) ^ 2) * (φ 0) ^ 2 := fun k ↦ by
    rw [foster_gep_internal_node hC hL hω hgep hne k]
    have hs : w ^ 2 - (ω k) ^ 2 ≠ 0 := sub_ne_zero.mpr (hne k)
    field_simp [hs]; ring
  rw [fosterCapMatrix_quadForm] at hnorm
  simp_rw [hdiff, ← mul_assoc, ← Finset.sum_mul] at hnorm
  have hfac : (CJ + ∑ k : Fin N, C k * (ω k) ^ 4 / (w ^ 2 - (ω k) ^ 2) ^ 2) * (φ 0) ^ 2 = 1 := by
    rw [add_mul]; simpa only [mul_div_assoc] using hnorm
  refine ⟨by rw [eq_inv_of_mul_eq_one_right hfac], ?_⟩
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs : w ^ 2 - (ω k) ^ 2 ≠ 0 := sub_ne_zero.mpr (hne k)
  field_simp [hs]; ring

/-- Consistency between the Foster GEP participation formula and the
admittance-derivative effective capacitance `fosterEffectiveCapacitance`. -/
theorem foster_gep_participation_sq_eq_effectiveCapacitance_inv {N : ℕ} {CJ LJ w : ℝ}
    {C L ω : Fin N → ℝ} {φ : Fin (N + 1) → ℝ} (hC : ∀ k, 0 < C k) (hL : ∀ k, 0 < L k)
    (hω : ∀ k, (ω k) ^ 2 = (L k * C k)⁻¹)
    (hgep : fosterInvIndMatrix LJ L *ᵥ φ = w ^ 2 • (fosterCapMatrix CJ C *ᵥ φ))
    (hw0 : w ≠ 0) (hne : ∀ k, w ^ 2 ≠ (ω k) ^ 2)
    (hnorm : φ ⬝ᵥ (fosterCapMatrix CJ C *ᵥ φ) = 1) :
    (φ 0) ^ 2 = (fosterEffectiveCapacitance CJ C ω w)⁻¹ := by
  rw [(foster_gep_participation_sq hC hL hω hgep hne hnorm).1,
    fosterEffectiveCapacitance_eq CJ C ω hw0 hne]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (w ^ 2 - (ω k) ^ 2) ^ 2 = ((ω k) ^ 2 - w ^ 2) ^ 2 by ring]

private lemma foster_modal_inv_eq {N : ℕ} {CJ : ℝ} {C : Fin N → ℝ}
    {Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hCJ : 0 < CJ) (hC : ∀ k, 0 < C k)
    (hC_orth : Ψᵀ * fosterCapMatrix CJ C * Ψ = 1) : Ψ * Ψᵀ = (fosterCapMatrix CJ C)⁻¹ := by
  have hdet : IsUnit (fosterCapMatrix CJ C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (fosterCapMatrix_posDef hCJ hC).isUnit
  have h1 : (Ψ * Ψᵀ) * fosterCapMatrix CJ C = 1 := by
    simpa [Matrix.mul_assoc] using mul_eq_one_comm.mp hC_orth
  calc Ψ * Ψᵀ = (Ψ * Ψᵀ) * (fosterCapMatrix CJ C * (fosterCapMatrix CJ C)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = ((Ψ * Ψᵀ) * fosterCapMatrix CJ C) * (fosterCapMatrix CJ C)⁻¹ := (Matrix.mul_assoc ..).symm
    _ = (fosterCapMatrix CJ C)⁻¹ := by rw [h1, Matrix.one_mul]

/-- Exact participation sum rule: `∑ n, (Ψ 0 n)^2 = C_J⁻¹`. -/
theorem foster_participation_sum {N : ℕ} {CJ : ℝ} {C : Fin N → ℝ}
    {Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hCJ : 0 < CJ) (hC : ∀ k, 0 < C k)
    (hC_orth : Ψᵀ * fosterCapMatrix CJ C * Ψ = 1) :
    ∑ n : Fin (N + 1), (Ψ 0 n) ^ 2 = CJ⁻¹ := by
  have hinv := foster_modal_inv_eq hCJ hC hC_orth
  have h00 : (Ψ * Ψᵀ) 0 0 = (fosterCapMatrix CJ C)⁻¹ 0 0 := congrFun (congrFun hinv 0) 0
  have hcol : (fosterCapMatrix CJ C)⁻¹ 0 0 = CJ⁻¹ := by
    have h := congrFun (fosterCapMatrix_inv_mulVec_single_zero hCJ hC) 0
    simpa [Matrix.mulVec_single] using h
  rw [hcol, Matrix.mul_apply] at h00
  simpa [sq, Matrix.transpose_apply] using h00

/-- Exact weighted participation sum rule:
`∑ n, ω_n² * (Ψ 0 n)² = C_J⁻² * (L_J⁻¹ + ∑ k, L_k⁻¹)`. -/
theorem foster_weighted_participation_sum {N : ℕ} {CJ LJ : ℝ} {C L : Fin N → ℝ}
    {Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {ω_sq : Fin (N + 1) → ℝ} (hCJ : 0 < CJ)
    (hC : ∀ k, 0 < C k) (hC_orth : Ψᵀ * fosterCapMatrix CJ C * Ψ = 1)
    (hL_diag : Ψᵀ * fosterInvIndMatrix LJ L * Ψ = Matrix.diagonal ω_sq) :
    ∑ n : Fin (N + 1), ω_sq n * (Ψ 0 n) ^ 2 = (CJ ^ 2)⁻¹ * (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) := by
  have hinv := foster_modal_inv_eq hCJ hC hC_orth
  have hmat : Ψ * Matrix.diagonal ω_sq * Ψᵀ =
      (fosterCapMatrix CJ C)⁻¹ * fosterInvIndMatrix LJ L * (fosterCapMatrix CJ C)⁻¹ := by
    calc Ψ * Matrix.diagonal ω_sq * Ψᵀ
        = Ψ * (Ψᵀ * fosterInvIndMatrix LJ L * Ψ) * Ψᵀ := by rw [hL_diag]
      _ = (Ψ * Ψᵀ) * fosterInvIndMatrix LJ L * (Ψ * Ψᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinv]
  have h00 : (Ψ * Matrix.diagonal ω_sq * Ψᵀ) 0 0 =
      ((fosterCapMatrix CJ C)⁻¹ * fosterInvIndMatrix LJ L * (fosterCapMatrix CJ C)⁻¹) 0 0 :=
    congrFun (congrFun hmat 0) 0
  have hlhs : (Ψ * Matrix.diagonal ω_sq * Ψᵀ) 0 0 = ∑ n : Fin (N + 1), ω_sq n * (Ψ 0 n) ^ 2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hsym_inv : ((fosterCapMatrix CJ C)⁻¹)ᵀ = (fosterCapMatrix CJ C)⁻¹ := by
    rw [← hinv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hrow : Pi.single 0 (1 : ℝ) ᵥ* (fosterCapMatrix CJ C)⁻¹ = fun _ ↦ CJ⁻¹ := by
    rw [← Matrix.mulVec_transpose, hsym_inv, fosterCapMatrix_inv_mulVec_single_zero hCJ hC]
  have hrhs : ((fosterCapMatrix CJ C)⁻¹ * fosterInvIndMatrix LJ L *
      (fosterCapMatrix CJ C)⁻¹) 0 0 = (CJ ^ 2)⁻¹ * (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) := by
    have hq : ((fosterCapMatrix CJ C)⁻¹ * fosterInvIndMatrix LJ L *
        (fosterCapMatrix CJ C)⁻¹) 0 0 =
        Pi.single 0 (1 : ℝ) ⬝ᵥ (((fosterCapMatrix CJ C)⁻¹ * fosterInvIndMatrix LJ L *
          (fosterCapMatrix CJ C)⁻¹) *ᵥ Pi.single 0 1) := by
      simp [Matrix.mulVec_single]
    rw [hq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      fosterCapMatrix_inv_mulVec_single_zero hCJ hC, Matrix.dotProduct_mulVec, hrow]
    simp only [dotProduct, Fin.sum_univ_succ, fosterInvIndMatrix_mulVec_zero,
      fosterInvIndMatrix_mulVec_succ]
    rw [mul_add, Finset.mul_sum]; congr 1; · ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hlhs, h00, hrhs]

/-- Existence of a `C`-orthonormal eigenbasis of the Foster GEP satisfying both sum rules,
directly via `gep_simultaneous_diagonalization`. -/
theorem foster_exists_orthonormal_modes {N : ℕ} {CJ LJ : ℝ} {C L : Fin N → ℝ}
    (hCJ : 0 < CJ) (hLJ : 0 < LJ) (hC : ∀ k, 0 < C k) (hL : ∀ k, 0 < L k) :
    ∃ (ω_sq : Fin (N + 1) → ℝ) (Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
      (∀ n, 0 < ω_sq n) ∧
      (∀ n, fosterInvIndMatrix LJ L *ᵥ (fun i ↦ Ψ i n) =
        ω_sq n • (fosterCapMatrix CJ C *ᵥ (fun i ↦ Ψ i n))) ∧
      Ψᵀ * fosterCapMatrix CJ C * Ψ = 1 ∧
      Ψᵀ * fosterInvIndMatrix LJ L * Ψ = Matrix.diagonal ω_sq ∧
      ∑ n : Fin (N + 1), (Ψ 0 n) ^ 2 = CJ⁻¹ ∧
      ∑ n : Fin (N + 1), ω_sq n * (Ψ 0 n) ^ 2 = (CJ ^ 2)⁻¹ * (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) := by
  obtain ⟨ω_sq, Ψ, hpos, hgep, hCo, hLd⟩ := gep_simultaneous_diagonalization
    (fosterCapMatrix_posDef hCJ hC) (fosterInvIndMatrix_posDef hLJ hL)
  exact ⟨ω_sq, Ψ, hpos, hgep, hCo, hLd, foster_participation_sum hCJ hC hCo,
    foster_weighted_participation_sum hCJ hC hCo hLd⟩

/-- Exact real-axis Foster resolvent identity bridging the finite Foster GEP to the general
Herglotz resolvent representation. -/
theorem foster_resolvent_identity {N : ℕ} {CJ LJ σ : ℝ} {C L ω : Fin N → ℝ}
    {Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {ω_sq : Fin (N + 1) → ℝ}
    (hCJ : 0 < CJ) (hLJ : 0 < LJ) (hC : ∀ k, 0 < C k) (hL : ∀ k, 0 < L k)
    (hω : ∀ k, (ω k) ^ 2 = (L k * C k)⁻¹) (hω_sq : ∀ n, 0 < ω_sq n)
    (hC_orth : Ψᵀ * fosterCapMatrix CJ C * Ψ = 1)
    (hL_diag : Ψᵀ * fosterInvIndMatrix LJ L * Ψ = Matrix.diagonal ω_sq) (hσ : 0 < σ) :
    ∑ n : Fin (N + 1), (Ψ 0 n) ^ 2 / (σ ^ 2 + ω_sq n) =
      (σ ^ 2 * CJ + σ * (∑ k : Fin N, σ * C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2)) + LJ⁻¹)⁻¹ := by
  set A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    σ ^ 2 • fosterCapMatrix CJ C + fosterInvIndMatrix LJ L
  set D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal fun n ↦ (σ ^ 2 + ω_sq n)⁻¹
  have hdiag : Ψᵀ * A * Ψ = Matrix.diagonal fun n ↦ σ ^ 2 + ω_sq n := by
    simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hC_orth,
      hL_diag]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmul : (Ψ * D * Ψᵀ) * A = 1 := by
    have h1 : (Ψᵀ * A) * (Ψ * D) = 1 := by
      rw [← Matrix.mul_assoc, show Ψᵀ * A * Ψ * D =
        Matrix.diagonal (fun n ↦ σ ^ 2 + ω_sq n) * D by rw [hdiag],
        Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (add_pos (sq_pos_of_pos hσ) (hω_sq i)).ne']
      · simp [hij]
    simpa [Matrix.mul_assoc] using mul_eq_one_comm.mp h1
  set Δ : ℝ := σ ^ 2 * CJ + σ * (∑ k : Fin N, σ * C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2)) + LJ⁻¹
  have hΔ : 0 < Δ := by
    have hsum : 0 ≤ ∑ k : Fin N, σ * C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2) :=
      Finset.sum_nonneg fun k _ ↦ by
        have hω2 : 0 < (ω k) ^ 2 := by rw [hω k]; positivity [hL k, hC k]
        positivity [hC k, hσ, hω2]
    have h1 : 0 < σ ^ 2 * CJ := mul_pos (sq_pos_of_pos hσ) hCJ
    have h2 : 0 < LJ⁻¹ := inv_pos.mpr hLJ
    linarith [mul_nonneg hσ.le hsum]
  set v : Fin (N + 1) → ℝ := Fin.cons Δ⁻¹ fun k ↦ (σ ^ 2 / (σ ^ 2 + (ω k) ^ 2)) * Δ⁻¹
  have hAv : A *ᵥ v = Pi.single 0 1 := by
    ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, fosterCapMatrix_mulVec_zero, fosterInvIndMatrix_mulVec_zero,
        Pi.single_eq_same]
      have hterm : ∀ k : Fin N, C k * (v 0 - v k.succ) =
          (C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2)) * Δ⁻¹ := fun k ↦ by
        have hd : σ ^ 2 + (ω k) ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos hσ)
          (by rw [hω k]; positivity [hL k, hC k])).ne'
        simp only [v, Fin.cons_zero, Fin.cons_succ]; field_simp [hd]; ring
      simp_rw [hterm, ← Finset.sum_mul, show v 0 = Δ⁻¹ from rfl]
      have hlhs : σ ^ 2 * (CJ * Δ⁻¹ + (∑ k : Fin N, C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2)) * Δ⁻¹)
          + LJ⁻¹ * Δ⁻¹ = Δ * Δ⁻¹ := by
        have hsum_eq : σ ^ 2 * (∑ k : Fin N, C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2)) =
            σ * ∑ k : Fin N, σ * C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        dsimp only [Δ]
        calc σ ^ 2 * (CJ * Δ⁻¹ + (∑ k : Fin N, C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2)) * Δ⁻¹) +
                LJ⁻¹ * Δ⁻¹
            = (σ ^ 2 * CJ + σ ^ 2 * (∑ k : Fin N, C k * (ω k) ^ 2 / (σ ^ 2 + (ω k) ^ 2)) +
                LJ⁻¹) * Δ⁻¹ := by ring
          _ = _ := by rw [hsum_eq]
      rw [hlhs, mul_inv_cancel₀ hΔ.ne']
    · simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, fosterCapMatrix_mulVec_succ, fosterInvIndMatrix_mulVec_succ,
        Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
      have hd : σ ^ 2 + (ω k) ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos hσ)
        (by rw [hω k]; positivity [hL k, hC k])).ne'
      have hLC : (L k)⁻¹ = (ω k) ^ 2 * C k := by rw [hω k]; field_simp [(hL k).ne', (hC k).ne']
      simp only [v, Fin.cons_zero, Fin.cons_succ, hLC]; field_simp [hd]; ring
  have hv0 : (Ψ * D * Ψᵀ) 0 0 = Δ⁻¹ := by
    have h := congrFun (show (Ψ * D * Ψᵀ) *ᵥ Pi.single 0 1 = v by
      rw [← hAv, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]) 0
    simpa [Matrix.mulVec_single, v] using h
  rw [← hv0, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, D]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-! ### Section 2: Sharp Lumped Ultraviolet Bounds (Repaired Section 7.6) -/

/-- Sharp lumped ultraviolet bound (repaired `\label{eq:sharp_bound}`):
`(Ψ 0 n)^2 ≤ (C_J^2 * ω_n^2)⁻¹ * (L_J⁻¹ + ∑ k, L_k⁻¹)`. -/
theorem foster_participation_sq_le {N : ℕ} {CJ LJ : ℝ} {C L : Fin N → ℝ}
    {Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {ω_sq : Fin (N + 1) → ℝ} (hCJ : 0 < CJ)
    (hC : ∀ k, 0 < C k) (hω_sq : ∀ n, 0 < ω_sq n)
    (hC_orth : Ψᵀ * fosterCapMatrix CJ C * Ψ = 1)
    (hL_diag : Ψᵀ * fosterInvIndMatrix LJ L * Ψ = Matrix.diagonal ω_sq) (n : Fin (N + 1)) :
    (Ψ 0 n) ^ 2 ≤ (CJ ^ 2 * ω_sq n)⁻¹ * (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) := by
  have hterm : ω_sq n * (Ψ 0 n) ^ 2 ≤ ∑ m : Fin (N + 1), ω_sq m * (Ψ 0 m) ^ 2 :=
    Finset.single_le_sum (fun m _ ↦ mul_nonneg (hω_sq m).le (sq_nonneg _)) (Finset.mem_univ n)
  rw [foster_weighted_participation_sum hCJ hC hC_orth hL_diag] at hterm
  rw [mul_inv, mul_comm (CJ ^ 2)⁻¹, mul_assoc]
  exact (le_inv_mul_iff₀ (hω_sq n)).mpr hterm

/-- Lumped zero-point flux and dimensionless coupling `O(ω_n^{-3/2})` bounds. -/
theorem foster_zpf_and_lambda_bound {N : ℕ} {CJ LJ ℏ φ0 : ℝ} {C L : Fin N → ℝ}
    {Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {ω_sq ω : Fin (N + 1) → ℝ}
    (hCJ : 0 < CJ) (hℏ : 0 < ℏ) (hφ0 : 0 < φ0)
    (hC : ∀ k, 0 < C k) (hω : ∀ n, 0 < ω n) (hsq : ∀ n, (ω n) ^ 2 = ω_sq n)
    (hC_orth : Ψᵀ * fosterCapMatrix CJ C * Ψ = 1)
    (hL_diag : Ψᵀ * fosterInvIndMatrix LJ L * Ψ = Matrix.diagonal ω_sq) (n : Fin (N + 1)) :
    let Φ_zpf : ℝ := |Ψ 0 n| * Real.sqrt (ℏ / (2 * ω n))
    let lam : ℝ := Φ_zpf / φ0
    Φ_zpf ≤ Real.sqrt (ℏ / 2) * Real.sqrt (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) / CJ *
        (ω n) ^ (-(3 / 2 : ℝ)) ∧
      lam ≤ Real.sqrt (ℏ / 2) * Real.sqrt (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) / (φ0 * CJ) *
        (ω n) ^ (-(3 / 2 : ℝ)) := by
  intro Φ_zpf lam
  have hω_sq : ∀ m, 0 < ω_sq m := fun m ↦ by rw [← hsq m]; exact sq_pos_of_pos (hω m)
  have hps := foster_participation_sq_le hCJ hC hω_sq hC_orth hL_diag n
  rw [← hsq n] at hps
  have habs : |Ψ 0 n| ≤ Real.sqrt (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) / (CJ * ω n) := by
    have hrt := Real.sqrt_le_sqrt hps
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_inv, ← mul_pow,
      Real.sqrt_sq (mul_pos hCJ (hω n)).le, inv_mul_eq_div] at hrt
    exact hrt
  have hpow : (ω n)⁻¹ * (Real.sqrt (ω n))⁻¹ = (ω n) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg (hω n).le,
      ← Real.rpow_add (hω n)]; norm_num
  have hzpf : Φ_zpf ≤ Real.sqrt (ℏ / 2) * Real.sqrt (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) / CJ *
      (ω n) ^ (-(3 / 2 : ℝ)) := by
    calc Φ_zpf = |Ψ 0 n| * (Real.sqrt (ℏ / 2) * (Real.sqrt (ω n))⁻¹) := by
            dsimp only [Φ_zpf]; rw [show ℏ / (2 * ω n) = (ℏ / 2) / ω n by ring,
              Real.sqrt_div (by positivity), div_eq_mul_inv]
      _ ≤ (Real.sqrt (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) / (CJ * ω n)) *
            (Real.sqrt (ℏ / 2) * (Real.sqrt (ω n))⁻¹) := by
            gcongr
      _ = Real.sqrt (ℏ / 2) * Real.sqrt (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) / CJ *
            ((ω n)⁻¹ * (Real.sqrt (ω n))⁻¹) := by ring
      _ = _ := by rw [hpow]
  refine ⟨hzpf, ?_⟩
  calc lam = Φ_zpf / φ0 := rfl
    _ ≤ (Real.sqrt (ℏ / 2) * Real.sqrt (LJ⁻¹ + ∑ k : Fin N, (L k)⁻¹) / CJ *
          (ω n) ^ (-(3 / 2 : ℝ))) / φ0 := by gcongr
    _ = _ := by ring

/-- Repaired Debye-Waller sum bound:
`∑ n, λ_n² / 2 ≤ ℏ / (4 * φ0² * C_J * ω_min)`. -/
theorem foster_debyeWaller_sum_le {N : ℕ} {CJ ℏ φ0 ω_min : ℝ} {C : Fin N → ℝ}
    {Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {ω : Fin (N + 1) → ℝ}
    (hCJ : 0 < CJ) (hℏ : 0 < ℏ) (hφ0 : 0 < φ0) (hmin : 0 < ω_min)
    (hC : ∀ k, 0 < C k) (hω_min : ∀ n, ω_min ≤ ω n)
    (hC_orth : Ψᵀ * fosterCapMatrix CJ C * Ψ = 1) :
    ∑ n : Fin (N + 1), (|Ψ 0 n| * Real.sqrt (ℏ / (2 * ω n)) / φ0) ^ 2 / 2 ≤
      ℏ / (4 * φ0 ^ 2 * CJ * ω_min) := by
  have hterm : ∀ n : Fin (N + 1),
      (|Ψ 0 n| * Real.sqrt (ℏ / (2 * ω n)) / φ0) ^ 2 / 2 ≤
        (ℏ / (4 * φ0 ^ 2 * ω_min)) * (Ψ 0 n) ^ 2 := fun n ↦ by
    have hωn : 0 < ω n := lt_of_lt_of_le hmin (hω_min n)
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have hinv : (ω n)⁻¹ ≤ ω_min⁻¹ := (inv_le_inv₀ hωn hmin).mpr (hω_min n)
    calc (Ψ 0 n) ^ 2 * (ℏ / (2 * ω n)) / φ0 ^ 2 / 2
        = (ℏ / (4 * φ0 ^ 2)) * (Ψ 0 n) ^ 2 * (ω n)⁻¹ := by ring
      _ ≤ (ℏ / (4 * φ0 ^ 2)) * (Ψ 0 n) ^ 2 * ω_min⁻¹ := by gcongr
      _ = (ℏ / (4 * φ0 ^ 2 * ω_min)) * (Ψ 0 n) ^ 2 := by ring
  calc ∑ n : Fin (N + 1), (|Ψ 0 n| * Real.sqrt (ℏ / (2 * ω n)) / φ0) ^ 2 / 2
      ≤ ∑ n : Fin (N + 1), (ℏ / (4 * φ0 ^ 2 * ω_min)) * (Ψ 0 n) ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (ℏ / (4 * φ0 ^ 2 * ω_min)) * ∑ n : Fin (N + 1), (Ψ 0 n) ^ 2 := (Finset.mul_sum ..).symm
    _ = (ℏ / (4 * φ0 ^ 2 * ω_min)) * CJ⁻¹ := by rw [foster_participation_sum hCJ hC hC_orth]
    _ = ℏ / (4 * φ0 ^ 2 * CJ * ω_min) := by ring

/-! ### Section 3: General Herglotz Sum Rule and Unconditional Theorem 7.4 -/

/-- Exact Herglotz cumulative sum rule from the positive-real dressed resolvent identity:
for every `σ > 0` with `0 ≤ Y_rem σ ≤ M` and every finite mode set `S` with `ω n ≤ σ`,
`∑ n ∈ S, w n * (ω n)^2 ≤ 2 * σ * (M + (σ * L_J)⁻¹) / C_J^2`. -/
theorem herglotz_cumulative_sum_le {CJ LJ M σ : ℝ} {ω w : ℕ → ℝ} {Y_rem : ℝ → ℝ}
    (hCJ : 0 < CJ) (hLJ : 0 < LJ) (hσ : 0 < σ)
    (hω_pos : ∀ n, 0 < ω n) (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : HasSum w CJ⁻¹)
    (hres : ∀ s : ℝ, 0 < s →
      HasSum (fun n ↦ w n / (s ^ 2 + (ω n) ^ 2)) ((s ^ 2 * CJ + s * Y_rem s + LJ⁻¹)⁻¹))
    (hY_nn : 0 ≤ Y_rem σ) (hY_le : Y_rem σ ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, ω n ≤ σ) :
    ∑ n ∈ S, w n * (ω n) ^ 2 ≤ 2 * σ * (M + (σ * LJ)⁻¹) / CJ ^ 2 := by
  have hM_nn : 0 ≤ M := le_trans hY_nn hY_le
  have hsub : HasSum (fun n ↦ w n * (ω n) ^ 2 / (σ ^ 2 + (ω n) ^ 2))
      (CJ⁻¹ - σ ^ 2 * (σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹)⁻¹) := by
    have h := hw_sum.sub ((hres σ hσ).mul_left (σ ^ 2))
    refine h.congr_fun fun n ↦ ?_
    have hd : σ ^ 2 + (ω n) ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ)
      (sq_nonneg _)).ne'
    field_simp [hd]; ring
  have hden_ge : σ ^ 2 * CJ ≤ σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹ := by
    linarith [mul_nonneg hσ.le hY_nn, inv_pos.mpr hLJ]
  have hden_pos : 0 < σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹ :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hσ) hCJ) hden_ge
  have hrhs_le : CJ⁻¹ - σ ^ 2 * (σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹)⁻¹ ≤
      (M + (σ * LJ)⁻¹) / (σ * CJ ^ 2) := by
    have hid : CJ⁻¹ - σ ^ 2 * (σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹)⁻¹ =
        (σ * Y_rem σ + LJ⁻¹) / (CJ * (σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹)) := by
      field_simp [hCJ.ne', hden_pos.ne']; ring
    rw [hid]
    calc (σ * Y_rem σ + LJ⁻¹) / (CJ * (σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹))
        ≤ (σ * M + LJ⁻¹) / (CJ * (σ ^ 2 * CJ)) := by
            have hnum : 0 ≤ σ * M + LJ⁻¹ := by positivity [hσ, hM_nn, hLJ]
            gcongr
      _ = (M + (σ * LJ)⁻¹) / (σ * CJ ^ 2) := by
          field_simp [hCJ.ne', hσ.ne', hLJ.ne']
  have hS_le : (∑ n ∈ S, w n * (ω n) ^ 2) / (2 * σ ^ 2) ≤
      ∑ n ∈ S, w n * (ω n) ^ 2 / (σ ^ 2 + (ω n) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hω_sq : (ω n) ^ 2 ≤ σ ^ 2 := by nlinarith [hω_pos n, hS n hn]
    have hd : σ ^ 2 + (ω n) ^ 2 ≤ 2 * σ ^ 2 := by linarith
    exact div_le_div_of_nonneg_left (mul_nonneg (hw_nn n) (sq_nonneg _))
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg _)) hd
  have hfin : ∑ n ∈ S, w n * (ω n) ^ 2 / (σ ^ 2 + (ω n) ^ 2) ≤
      CJ⁻¹ - σ ^ 2 * (σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹)⁻¹ :=
    sum_le_hasSum S (fun n _ ↦ div_nonneg (mul_nonneg (hw_nn n) (sq_nonneg _))
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg _)).le) hsub
  have htot : (∑ n ∈ S, w n * (ω n) ^ 2) / (2 * σ ^ 2) ≤ (M + (σ * LJ)⁻¹) / (σ * CJ ^ 2) :=
    le_trans hS_le (le_trans hfin hrhs_le)
  rw [div_le_iff₀ (by positivity [hσ])] at htot
  calc ∑ n ∈ S, w n * (ω n) ^ 2 ≤ (M + (σ * LJ)⁻¹) / (σ * CJ ^ 2) * (2 * σ ^ 2) := htot
    _ = 2 * σ * (M + (σ * LJ)⁻¹) / CJ ^ 2 := by field_simp [hσ.ne', hCJ.ne']

/-- Unconditional Theorem 7.4(iv): under the Herglotz resolvent identity
and bounded remainder `0 ≤ Y_rem(σ) ≤ M` for `σ ≥ σ₀`, every multimode sum
`∑ n, λ_n² * |f(ω_n)|` with `|f(ω_n)| ≤ A * ω_n^k` (`k < 2`) converges absolutely. -/
theorem uv_convergence_summable_of_herglotz {CJ LJ M σ₀ ℏ φ0 k : ℝ} {ω w : ℕ → ℝ}
    {Y_rem : ℝ → ℝ} (hCJ : 0 < CJ) (hLJ : 0 < LJ) (hσ₀ : 0 < σ₀) (hℏ : 0 < ℏ) (hφ0 : 0 < φ0)
    (hω_pos : ∀ n, 0 < ω n) (hω_top : Tendsto ω atTop atTop)
    (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : HasSum w CJ⁻¹)
    (hres : ∀ σ : ℝ, 0 < σ →
      HasSum (fun n ↦ w n / (σ ^ 2 + (ω n) ^ 2)) ((σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹)⁻¹))
    (hY_nn : ∀ σ, σ₀ ≤ σ → 0 ≤ Y_rem σ) (hY_le : ∀ σ, σ₀ ≤ σ → Y_rem σ ≤ M)
    (hk : k < 2) (f : ℝ → ℝ) (hf : ∃ A ≥ 0, ∀ n, |f (ω n)| ≤ A * (ω n) ^ k) :
    Summable (fun n ↦ (ℏ / (2 * φ0 ^ 2)) * (w n / ω n) * |f (ω n)|) := by
  classical
  obtain ⟨A, hA, hfb⟩ := hf
  set g : ℕ → ℝ := fun n ↦ (ℏ / (2 * φ0 ^ 2)) * (w n / ω n) * |f (ω n)|
  have hg_nn : 0 ≤ g := fun n ↦ by positivity [hℏ, hφ0, hw_nn n, hω_pos n]
  set R : ℝ := max σ₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_ge : σ₀ ≤ R := le_max_left _ _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω_top.eventually_ge_atTop R)
  set r : ℝ := (2 : ℝ) ^ (k - 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hk)
  have hM_nn : 0 ≤ M := le_trans (hY_nn σ₀ le_rfl) (hY_le σ₀ le_rfl)
  set K : ℝ := (ℏ / (2 * φ0 ^ 2)) * A * R ^ (k - 3) * (4 * R * (M + (R * LJ)⁻¹) / CJ ^ 2)
  have hK_nn : 0 ≤ K := by positivity [hℏ, hφ0, hA, hR_pos, hM_nn, hLJ, hCJ]
  refine summable_of_sum_le hg_nn (c := (∑ n ∈ Finset.range N₀, g n) + K * (1 - r)⁻¹) fun F ↦ ?_
  have hsplit : ∑ n ∈ F, g n =
      (∑ n ∈ F.filter (· < N₀), g n) + (∑ n ∈ F.filter (N₀ ≤ ·), g n) := by
    simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not F (· < N₀) g).symm
  rw [hsplit]
  have hlow : ∑ n ∈ F.filter (· < N₀), g n ≤ ∑ n ∈ Finset.range N₀, g n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) fun n _ _ ↦ hg_nn n
  set Fhi : Finset ℕ := F.filter (N₀ ≤ ·)
  obtain ⟨J, hJ⟩ := exists_nat_gt ((∑ n ∈ Fhi, ω n) / R)
  have hlt_J : ∀ n ∈ Fhi, ω n < R * (2 : ℝ) ^ J := fun n hn ↦ by
    have h1 : ω n ≤ ∑ m ∈ Fhi, ω m :=
      Finset.single_le_sum (fun m _ ↦ (hω_pos m).le) hn
    have h2 : (∑ m ∈ Fhi, ω m) < R * (J : ℝ) := by
      have := (div_lt_iff₀ hR_pos).mp hJ; linarith
    have h3 : (J : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self (n := J)
    calc ω n ≤ ∑ m ∈ Fhi, ω m := h1
      _ < R * (J : ℝ) := h2
      _ < R * (2 : ℝ) ^ J := mul_lt_mul_of_pos_left h3 hR_pos
  let S : ℕ → Finset ℕ := fun j ↦
    Fhi.filter (fun n ↦ R * (2 : ℝ) ^ j ≤ ω n ∧ ω n < R * (2 : ℝ) ^ (j + 1))
  have hcover : Fhi ⊆ (Finset.range J).biUnion S := fun n hn ↦ by
    have hge0 : R ≤ ω n := hN₀ n (Finset.mem_filter.mp hn).2
    have h2J : (0 : ℝ) < (2 : ℝ) ^ J := pow_pos (by norm_num) J
    have hex : ∃ j : ℕ, ω n < R * (2 : ℝ) ^ (j + 1) := ⟨J,
      lt_trans (hlt_J n hn) (mul_lt_mul_of_pos_left (by rw [pow_succ]; linarith) hR_pos)⟩
    set j := Nat.find hex with hj_eq
    have hj_hi : ω n < R * (2 : ℝ) ^ (j + 1) := Nat.find_spec hex
    have hj_lo : R * (2 : ℝ) ^ j ≤ ω n := by
      cases hj_case : j with
      | zero => simpa using hge0
      | succ m =>
        exact not_lt.mp (Nat.find_min hex (by rw [← hj_eq, hj_case]; exact Nat.lt_succ_self m))
    have hj_lt : j < J := by
      by_contra hge; push Not at hge
      have : R * (2 : ℝ) ^ J ≤ R * (2 : ℝ) ^ j := by gcongr; norm_num
      linarith [hlt_J n hn]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hn, hj_lo, hj_hi⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro n hni hnj
    have hi := (Finset.mem_filter.mp hni).2
    have hj := (Finset.mem_filter.mp hnj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : R * (2 : ℝ) ^ (i + 1) ≤ R * (2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hR_pos.le
      linarith
    · have : R * (2 : ℝ) ^ (j + 1) ≤ R * (2 : ℝ) ^ i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hR_pos.le
      linarith
  have hshell : ∀ j : ℕ, ∑ n ∈ S j, g n ≤ K * r ^ j := fun j ↦ by
    set σj : ℝ := R * (2 : ℝ) ^ (j + 1)
    have hσj_ge : σ₀ ≤ σj := le_trans hR_ge <|
      le_mul_of_one_le_right hR_pos.le (one_le_pow₀ (by norm_num))
    have hσj_pos : 0 < σj := lt_of_lt_of_le hσ₀ hσj_ge
    have hterm : ∀ n ∈ S j, g n ≤
        ((ℏ / (2 * φ0 ^ 2)) * A * (R * (2 : ℝ) ^ j) ^ (k - 3)) * (w n * (ω n) ^ 2) :=
      fun n hn ↦ by
      have hlo : R * (2 : ℝ) ^ j ≤ ω n := (Finset.mem_filter.mp hn).2.1
      have hωn : 0 < ω n := hω_pos n
      have hpow_le : (ω n) ^ (k - 3) ≤ (R * (2 : ℝ) ^ j) ^ (k - 3) :=
        Real.rpow_le_rpow_of_nonpos (by positivity [hR_pos]) hlo (by linarith)
      have halg : (ω n)⁻¹ * (ω n) ^ k = (ω n) ^ 2 * (ω n) ^ (k - 3) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hωn, ← Real.rpow_natCast (ω n) 2,
          ← Real.rpow_add hωn]; congr 1; push_cast; ring
      calc g n = (ℏ / (2 * φ0 ^ 2)) * (w n / ω n) * |f (ω n)| := rfl
        _ ≤ (ℏ / (2 * φ0 ^ 2)) * (w n / ω n) * (A * (ω n) ^ k) :=
            mul_le_mul_of_nonneg_left (hfb n) (by positivity [hℏ, hφ0, hw_nn n, hωn])
        _ = (ℏ / (2 * φ0 ^ 2)) * A * w n * ((ω n)⁻¹ * (ω n) ^ k) := by ring
        _ = (ℏ / (2 * φ0 ^ 2)) * A * (w n * (ω n) ^ 2) * (ω n) ^ (k - 3) := by rw [halg]; ring
        _ ≤ (ℏ / (2 * φ0 ^ 2)) * A * (w n * (ω n) ^ 2) * (R * (2 : ℝ) ^ j) ^ (k - 3) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity [hℏ, hφ0, hA, hw_nn n])
        _ = _ := by ring
    have hsum_w := herglotz_cumulative_sum_le hCJ hLJ hσj_pos hω_pos hw_nn hw_sum hres
      (hY_nn σj hσj_ge) (hY_le σj hσj_ge) (S j) (fun n hn ↦ (Finset.mem_filter.mp hn).2.2.le)
    have hinv_le : (σj * LJ)⁻¹ ≤ (R * LJ)⁻¹ := by
      refine (inv_le_inv₀ (mul_pos hσj_pos hLJ) (mul_pos hR_pos hLJ)).mpr ?_
      have : R ≤ σj := le_mul_of_one_le_right hR_pos.le (one_le_pow₀ (by norm_num))
      exact mul_le_mul_of_nonneg_right this hLJ.le
    have hsum_w' : ∑ n ∈ S j, w n * (ω n) ^ 2 ≤
        (4 * R * (M + (R * LJ)⁻¹) / CJ ^ 2) * (2 : ℝ) ^ j := by
      calc ∑ n ∈ S j, w n * (ω n) ^ 2
          ≤ 2 * σj * (M + (σj * LJ)⁻¹) / CJ ^ 2 := hsum_w
        _ ≤ 2 * σj * (M + (R * LJ)⁻¹) / CJ ^ 2 := by gcongr
        _ = (4 * R * (M + (R * LJ)⁻¹) / CJ ^ 2) * (2 : ℝ) ^ j := by
            dsimp only [σj]; rw [pow_succ]; ring
    have hpow2 : ((2 : ℝ) ^ j) ^ (k - 3) * (2 : ℝ) ^ j = r ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
        ← Real.rpow_natCast r j, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    calc ∑ n ∈ S j, g n
        ≤ ∑ n ∈ S j, ((ℏ / (2 * φ0 ^ 2)) * A * (R * (2 : ℝ) ^ j) ^ (k - 3)) *
            (w n * (ω n) ^ 2) := Finset.sum_le_sum hterm
      _ = ((ℏ / (2 * φ0 ^ 2)) * A * (R * (2 : ℝ) ^ j) ^ (k - 3)) *
            ∑ n ∈ S j, w n * (ω n) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ ((ℏ / (2 * φ0 ^ 2)) * A * (R * (2 : ℝ) ^ j) ^ (k - 3)) *
            ((4 * R * (M + (R * LJ)⁻¹) / CJ ^ 2) * (2 : ℝ) ^ j) := by gcongr
      _ = K * (((2 : ℝ) ^ j) ^ (k - 3) * (2 : ℝ) ^ j) := by
          dsimp only [K]; rw [Real.mul_rpow hR_pos.le (by positivity)]; ring
      _ = K * r ^ j := by rw [hpow2]
  have hhi : ∑ n ∈ Fhi, g n ≤ K * (1 - r)⁻¹ := by
    have hgeom : ∑ j ∈ Finset.range J, r ^ j = (1 - r ^ J) / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne]
      have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
      have h2 : 1 - r ≠ 0 := (sub_pos.mpr hr_lt1).ne'
      field_simp [h1, h2]; ring
    calc ∑ n ∈ Fhi, g n
        ≤ ∑ n ∈ (Finset.range J).biUnion S, g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun n _ _ ↦ hg_nn n
      _ = ∑ j ∈ Finset.range J, ∑ n ∈ S j, g n := Finset.sum_biUnion hdisj
      _ ≤ ∑ j ∈ Finset.range J, K * r ^ j := Finset.sum_le_sum fun j _ ↦ hshell j
      _ = K * ∑ j ∈ Finset.range J, r ^ j := (Finset.mul_sum ..).symm
      _ = K * ((1 - r ^ J) / (1 - r)) := by rw [hgeom]
      _ ≤ K * (1 / (1 - r)) := by
          gcongr; linarith [pow_pos hr_pos J]
      _ = K * (1 - r)⁻¹ := by rw [one_div]
  linarith

/-- Pointwise Theorem 7.4(i)–(iv) under finite parallel inductance (`σ * Y_rem(σ) ≤ M₁` for
`σ ≥ σ₀`), covering all lumped Foster networks and summable-inductance environments. -/
theorem uv_pointwise_decay_of_finite_inductance {CJ LJ M₁ σ₀ ℏ φ0 : ℝ} {ω w : ℕ → ℝ}
    {Y_rem : ℝ → ℝ} (hCJ : 0 < CJ) (hLJ : 0 < LJ) (hσ₀ : 0 < σ₀) (hℏ : 0 < ℏ) (hφ0 : 0 < φ0)
    (hω_pos : ∀ n, 0 < ω n) (hω_top : Tendsto ω atTop atTop)
    (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : HasSum w CJ⁻¹)
    (hres : ∀ σ : ℝ, 0 < σ →
      HasSum (fun n ↦ w n / (σ ^ 2 + (ω n) ^ 2)) ((σ ^ 2 * CJ + σ * Y_rem σ + LJ⁻¹)⁻¹))
    (hY_nn : ∀ σ, σ₀ ≤ σ → 0 ≤ Y_rem σ) (hY_ind : ∀ σ, σ₀ ≤ σ → σ * Y_rem σ ≤ M₁) :
    let phi_J : ℕ → ℝ := fun n ↦ Real.sqrt (w n)
    let Φ_zpf : ℕ → ℝ := fun n ↦ phi_J n * Real.sqrt (ℏ / (2 * ω n))
    let lam : ℕ → ℝ := fun n ↦ Φ_zpf n / φ0
    (∀ n, σ₀ ≤ ω n → w n ≤ 2 * (M₁ + LJ⁻¹) / (CJ ^ 2 * (ω n) ^ 2)) ∧
      phi_J =O[atTop] (fun n ↦ (ω n)⁻¹) ∧
      Φ_zpf =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) ∧
      lam =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) ∧
      ∀ (k : ℝ), k < 2 → ∀ f : ℝ → ℝ, (∃ A ≥ 0, ∀ n, |f (ω n)| ≤ A * (ω n) ^ k) →
        Summable (fun n ↦ (lam n) ^ 2 * |f (ω n)|) := by
  intro phi_J Φ_zpf lam
  have hM₁_nn : 0 ≤ M₁ := le_trans (mul_nonneg hσ₀.le (hY_nn σ₀ le_rfl)) (hY_ind σ₀ le_rfl)
  have hpt : ∀ n, σ₀ ≤ ω n → w n ≤ 2 * (M₁ + LJ⁻¹) / (CJ ^ 2 * (ω n) ^ 2) := fun n hωn ↦ by
    have hsum := herglotz_cumulative_sum_le hCJ hLJ (hω_pos n) hω_pos hw_nn hw_sum hres
      (hY_nn (ω n) hωn) le_rfl {n} (by simp)
    simp only [Finset.sum_singleton] at hsum
    have hbound : 2 * ω n * (Y_rem (ω n) + (ω n * LJ)⁻¹) / CJ ^ 2 ≤
        2 * (M₁ + LJ⁻¹) / CJ ^ 2 := by
      rw [show 2 * ω n * (Y_rem (ω n) + (ω n * LJ)⁻¹) = 2 * (ω n * Y_rem (ω n) + LJ⁻¹) by
        field_simp [(hω_pos n).ne', hLJ.ne']]
      gcongr; exact hY_ind (ω n) hωn
    have hmul : w n * (ω n) ^ 2 ≤ 2 * (M₁ + LJ⁻¹) / CJ ^ 2 := le_trans hsum hbound
    rw [show 2 * (M₁ + LJ⁻¹) / (CJ ^ 2 * (ω n) ^ 2) = (2 * (M₁ + LJ⁻¹) / CJ ^ 2) / (ω n) ^ 2 by
      ring]
    exact (le_div_iff₀ (sq_pos_of_pos (hω_pos n))).mpr hmul
  set K : ℝ := Real.sqrt (2 * (M₁ + LJ⁻¹)) / CJ
  have hphi_le : ∀ n, σ₀ ≤ ω n → phi_J n ≤ K * (ω n)⁻¹ := fun n hωn ↦ by
    calc Real.sqrt (w n) ≤ Real.sqrt (2 * (M₁ + LJ⁻¹) / (CJ ^ 2 * (ω n) ^ 2)) :=
          Real.sqrt_le_sqrt (hpt n hωn)
      _ = K * (ω n)⁻¹ := by
          dsimp only [K]
          rw [Real.sqrt_div (by positivity [hM₁_nn, hLJ]), ← mul_pow,
            Real.sqrt_sq (mul_pos hCJ (hω_pos n)).le]; ring
  have h1 : phi_J =O[atTop] (fun n ↦ (ω n)⁻¹) := by
    rw [isBigO_iff]; refine ⟨K, ?_⟩
    filter_upwards [hω_top.eventually_ge_atTop σ₀] with n hωn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (inv_pos.mpr (hω_pos n))]
    exact hphi_le n hωn
  have h2 : Φ_zpf =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) := by
    rw [isBigO_iff]; refine ⟨K * Real.sqrt (ℏ / 2), ?_⟩
    filter_upwards [hω_top.eventually_ge_atTop σ₀] with n hωn
    have hω0 := hω_pos n
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_pos (Real.rpow_pos_of_pos hω0 _)]
    have hpow : (ω n)⁻¹ * (Real.sqrt (ω n))⁻¹ = (ω n) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hω0.le,
        ← Real.rpow_add hω0]; norm_num
    calc Φ_zpf n = phi_J n * (Real.sqrt (ℏ / 2) * (Real.sqrt (ω n))⁻¹) := by
            dsimp only [Φ_zpf]; rw [show ℏ / (2 * ω n) = (ℏ / 2) / ω n by ring,
              Real.sqrt_div (by positivity), div_eq_mul_inv]
      _ ≤ (K * (ω n)⁻¹) * (Real.sqrt (ℏ / 2) * (Real.sqrt (ω n))⁻¹) := by
            gcongr; exact hphi_le n hωn
      _ = K * Real.sqrt (ℏ / 2) * ((ω n)⁻¹ * (Real.sqrt (ω n))⁻¹) := by ring
      _ = _ := by rw [hpow]
  have h3 : lam =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) := by
    simpa only [lam, div_eq_inv_mul] using h2.const_mul_left φ0⁻¹
  refine ⟨hpt, h1, h2, h3, fun k hk f hf ↦ ?_⟩
  have hY_le : ∀ σ, σ₀ ≤ σ → Y_rem σ ≤ M₁ / σ₀ := fun σ hσ ↦ by
    have hσp : 0 < σ := lt_of_lt_of_le hσ₀ hσ
    calc Y_rem σ = (σ * Y_rem σ) / σ := by field_simp [hσp.ne']
      _ ≤ M₁ / σ := by gcongr; exact hY_ind σ hσ
      _ ≤ M₁ / σ₀ := by gcongr
  have hsum := uv_convergence_summable_of_herglotz hCJ hLJ hσ₀ hℏ hφ0 hω_pos hω_top hw_nn hw_sum
    hres hY_nn hY_le hk f hf
  refine hsum.congr fun n ↦ ?_
  dsimp only [lam, Φ_zpf, phi_J]
  rw [div_pow, mul_pow, Real.sq_sqrt (hw_nn n), Real.sq_sqrt (by positivity [hℏ, hω_pos n])]; ring

end

end Papers.arxiv_2601_04407
