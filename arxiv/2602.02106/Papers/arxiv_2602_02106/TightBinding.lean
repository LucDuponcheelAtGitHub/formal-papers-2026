module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Krylov Tight-Binding Chain and Lanczos Tridiagonalization

Formalization of Section 2 (*Krylov dynamics as a tight-binding problem*, `arXiv:2602.02106v2`,
lines 68--142) of Murugan and van Zyl:
* **Operator Hilbert--Schmidt Space & Liouvillian**: `hsInner`, `liouvillian`,
  `hsInner_liouvillian_left`, `heisenbergOp`, `hasDerivAt_heisenbergOp`.
* **Krylov Chain, Tight-Binding Equation & Complexity**: `KrylovChain`, `krylovState`,
  `tightBindingAction`, `IsTightBindingWavefunction`, `tightBinding_normSq_const`,
  `spreadProb`, `krylovComplexity`, `krylovVariance`, `tightBindingMatrix`.
* **Finite-Dimensional Lanczos Tridiagonalization & Tight-Binding ODE**: `lanczosSeq`, `lanczosOp`,
  `lanczosCoeff`, `lanczosRank`, `lanczosOp_conjTranspose`, `hsInner_lanczosOp_eq`,
  `liouvillian_lanczosOp`, `lanczosRank_lt_sq`, `krylovSubmodule_span_eq`, `tbMatrixWavefunction`,
  `hasDerivAt_tbMatrixWavefunction`, and `hasDerivAt_lanczosCoeff_heisenbergOp` (noting the `+i`
  sign from `O(t) = e^{i H t} O₀ e^{-i H t}` relative to eq. (106)).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_02106

open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

/-! ## 1. Operator Hilbert--Schmidt Space and Liouvillian -/

/-- Normalized Hilbert--Schmidt inner product `⟨A | B⟩ = d⁻¹ Tr(A† B)` for `d ≠ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hsInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((d : ℂ)⁻¹) * Matrix.trace (Aᴴ * B)
theorem hsInner_def {d : ℕ} :
    (hsInner (d := d)) = fun A B ↦ ((d : ℂ)⁻¹) * Matrix.trace (Aᴴ * B) := rfl
@[simp] theorem hsInner_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    hsInner A B = ((d : ℂ)⁻¹) * Matrix.trace (Aᴴ * B) := rfl
theorem hsInner_add_left {d : ℕ} (A₁ A₂ B : Matrix (Fin d) (Fin d) ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  simp only [hsInner_apply, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]; ring
theorem hsInner_add_right {d : ℕ} (A B₁ B₂ : Matrix (Fin d) (Fin d) ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp only [hsInner_apply, Matrix.mul_add, Matrix.trace_add]; ring
theorem hsInner_smul_left {d : ℕ} (c : ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    hsInner (c • A) B = starRingEnd ℂ c * hsInner A B := by
  simp only [hsInner_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, starRingEnd_apply]; ring
theorem hsInner_smul_right {d : ℕ} (c : ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp only [hsInner_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
theorem hsInner_conj_symm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    starRingEnd ℂ (hsInner A B) = hsInner B A := by
  rw [hsInner_apply, hsInner_apply, map_mul, map_inv₀, Complex.conj_natCast, starRingEnd_apply,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
theorem hsInner_self_im {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (hsInner A A).im = 0 := by
  have h := congrArg Complex.im (hsInner_conj_symm A A); simp only [Complex.conj_im] at h
  linarith
theorem hsInner_self_re_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ (hsInner A A).re := by
  have hre : (Matrix.trace (Aᴴ * A)).re = ∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have him : ((d : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hre_d : 0 ≤ ((d : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; positivity
  rw [hsInner_apply, Complex.mul_re, him, zero_mul, sub_zero, hre]
  exact mul_nonneg hre_d (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem hsInner_self_eq_zero_iff {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) :
    hsInner A A = 0 ↔ A = 0 := by
  open scoped ComplexOrder in
  rw [hsInner_apply, mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
theorem hsInner_one_one {d : ℕ} [NeZero d] :
    hsInner (1 : Matrix (Fin d) (Fin d) ℂ) 1 = 1 := by
  simp [hsInner_apply, Nat.cast_ne_zero.mpr (NeZero.ne d)]

/-- The Liouvillian superoperator `ℒ(A) = [H, A] = H A - A H`. -/
@[expose, nolint defsWithUnderscore]
def liouvillian {d : ℕ} (H A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  H * A - A * H
theorem liouvillian_def {d : ℕ} : (liouvillian (d := d)) = fun H A ↦ H * A - A * H := rfl
@[simp] theorem liouvillian_apply {d : ℕ} (H A : Matrix (Fin d) (Fin d) ℂ) :
    liouvillian H A = H * A - A * H := rfl
theorem liouvillian_add {d : ℕ} (H A B : Matrix (Fin d) (Fin d) ℂ) :
    liouvillian H (A + B) = liouvillian H A + liouvillian H B := by
  simp only [liouvillian_apply]; noncomm_ring
theorem liouvillian_smul {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : liouvillian H (c • A) = c • liouvillian H A := by
  simp only [liouvillian_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- When `H` is Hermitian, `liouvillian H` is self-adjoint wrt `hsInner`. -/
theorem hsInner_liouvillian_left {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (A B : Matrix (Fin d) (Fin d) ℂ) :
    hsInner (liouvillian H A) B = hsInner A (liouvillian H B) := by
  simp only [hsInner_apply, liouvillian_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    hH, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm H (Aᴴ * B)]; simp only [Matrix.mul_assoc]

/-- Heisenberg-evolved operator `O(t) = exp(i H t) O₀ exp(-i H t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def heisenbergOp {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp ((Complex.I * t) • H) * O₀ * NormedSpace.exp ((-Complex.I * t) • H)
theorem heisenbergOp_def {d : ℕ} :
    (heisenbergOp (d := d)) = fun (H O₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) ↦
      NormedSpace.exp ((Complex.I * t) • H) * O₀ * NormedSpace.exp ((-Complex.I * t) • H) := rfl
@[simp] theorem heisenbergOp_apply {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    heisenbergOp H O₀ t =
      NormedSpace.exp ((Complex.I * t) • H) * O₀ * NormedSpace.exp ((-Complex.I * t) • H) := rfl
theorem heisenbergOp_zero {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) :
    heisenbergOp H O₀ 0 = O₀ := by simp [heisenbergOp_apply]
theorem heisenbergOp_isHermitian {d : ℕ} {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO : O₀ᴴ = O₀) (t : ℝ) : (heisenbergOp H O₀ t)ᴴ = heisenbergOp H O₀ t := by
  rw [heisenbergOp_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Matrix.exp_conjTranspose, ← Matrix.exp_conjTranspose, hO]
  simp [Matrix.conjTranspose_smul, hH, Matrix.mul_assoc]
theorem trace_heisenbergOp {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix.trace (heisenbergOp H O₀ t) = Matrix.trace O₀ := by
  rw [heisenbergOp_apply, Matrix.trace_mul_comm _ (NormedSpace.exp ((-Complex.I * t) • H)),
    ← Matrix.mul_assoc, show (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) by
      rw [← neg_smul, neg_mul], Matrix.exp_neg_mul_exp, Matrix.one_mul]

section MatrixCalculus
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma hasDerivAt_exp_c_smul {d : ℕ} (c : ℂ) (H : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * u) • H))
      ((c • H) * NormedSpace.exp ((c * t) • H)) t := by
  rw [show (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • H)) =
    fun u : ℝ ↦ NormedSpace.exp (u • (c • H)) from funext fun u ↦ by
      rw [← Complex.coe_smul, smul_smul, mul_comm (u : ℂ) c]]
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • H) t
  rwa [← Complex.coe_smul, smul_smul, mul_comm (t : ℂ) c] at h

/-- Heisenberg equation of motion `d/dt O(t) = i [H, O(t)]`. -/
theorem hasDerivAt_heisenbergOp {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (heisenbergOp H O₀) (Complex.I • liouvillian H (heisenbergOp H O₀ t)) t := by
  have hfn : heisenbergOp H O₀ = fun s : ℝ ↦
      NormedSpace.exp ((Complex.I * s) • H) * O₀ * NormedSpace.exp ((-Complex.I * s) • H) := rfl
  rw [hfn]; refine (((hasDerivAt_exp_c_smul Complex.I H t).mul_const O₀).mul
    (hasDerivAt_exp_c_smul (-Complex.I) H t)).congr_deriv ?_
  have hcomm : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * H =
      H * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by
    have hs : (-Complex.I * (t : ℂ)) • H = t • (-Complex.I • H) := by
      rw [← Complex.coe_smul, smul_smul, mul_comm (t : ℂ) (-Complex.I)]
    have hL := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Complex.I • H) t
    have hR := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Complex.I • H) t
    have hmul := congrArg (Complex.I • ·) (by simpa only [← hs] using hL.unique hR)
    simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_neg,
      one_smul, mul_neg] using hmul
  change (Complex.I • H) * NormedSpace.exp ((Complex.I * t) • H) * O₀ *
      NormedSpace.exp ((-Complex.I * t) • H) + NormedSpace.exp ((Complex.I * t) • H) * O₀ *
      ((-Complex.I • H) * NormedSpace.exp ((-Complex.I * t) • H)) =
    Complex.I • (H * (NormedSpace.exp ((Complex.I * t) • H) * O₀ *
      NormedSpace.exp ((-Complex.I * t) • H)) - (NormedSpace.exp ((Complex.I * t) • H) * O₀ *
        NormedSpace.exp ((-Complex.I * t) • H)) * H)
  simp only [smul_sub, Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]; rw [sub_eq_add_neg, hcomm]
end MatrixCalculus

/-! ## 2. Krylov Chain, Tight-Binding Equation and Complexity -/

/-- Canonical Hilbert space of the semi-infinite Krylov chain `ℓ²(ℕ, ℂ)`. -/
@[nolint defsWithUnderscore]
abbrev KrylovChain : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The `n`-th orthonormal Krylov basis state `|O_n⟩` on the semi-infinite chain. -/
@[expose, nolint defsWithUnderscore]
noncomputable def krylovState (n : ℕ) : KrylovChain := lp.single 2 n 1
theorem krylovState_def : krylovState = fun n ↦ lp.single 2 n 1 := rfl
@[simp] theorem krylovState_apply (n m : ℕ) : krylovState n m = if m = n then 1 else 0 := by
  rw [krylovState, lp.single_apply]; simp [Pi.single_apply, eq_comm]
theorem inner_krylovState_left (n : ℕ) (ψ : KrylovChain) : ⟪krylovState n, ψ⟫_ℂ = ψ n := by
  rw [krylovState, lp.inner_single_left]; simp
theorem inner_krylovState_right (n : ℕ) (ψ : KrylovChain) :
    ⟪ψ, krylovState n⟫_ℂ = starRingEnd ℂ (ψ n) := by rw [krylovState, lp.inner_single_right]; simp
theorem inner_krylovState_self (n : ℕ) : ⟪krylovState n, krylovState n⟫_ℂ = 1 := by
  rw [inner_krylovState_left, krylovState_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
theorem inner_krylovState_of_ne {m n : ℕ} (h : m ≠ n) :
    ⟪krylovState m, krylovState n⟫_ℂ = 0 := by
  rw [inner_krylovState_left, krylovState_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
theorem norm_krylovState (n : ℕ) : ‖krylovState n‖ = 1 := by simp [krylovState]
theorem orthonormal_krylovState : Orthonormal ℂ krylovState :=
  orthonormal_iff_ite.mpr fun i j ↦ by
    split_ifs with h
    · subst h; exact inner_krylovState_self i
    · exact inner_krylovState_of_ne h

/-- Tight-binding hopping action `(ℒ φ)_n = b_{n+1} φ_{n+1} + b_n φ_{n-1}` on the Krylov chain. -/
@[expose, nolint defsWithUnderscore]
def tightBindingAction (b : ℕ → ℝ) (φ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (b (n + 1) : ℂ) * φ (n + 1) + (b n : ℂ) * φ (n - 1)
theorem tightBindingAction_def :
    tightBindingAction = fun b φ n ↦ (b (n + 1) : ℂ) * φ (n + 1) + (b n : ℂ) * φ (n - 1) := rfl
@[simp] theorem tightBindingAction_apply (b : ℕ → ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    tightBindingAction b φ n = (b (n + 1) : ℂ) * φ (n + 1) + (b n : ℂ) * φ (n - 1) := rfl
theorem tightBindingAction_zero (b : ℕ → ℝ) (hb : b 0 = 0) (φ : ℕ → ℂ) :
    tightBindingAction b φ 0 = (b 1 : ℂ) * φ 1 := by simp [tightBindingAction_apply, hb]

/-- Tight-binding Schrödinger equation `i ∂_t φ_n(t) = b_{n+1} φ_{n+1}(t) + b_n φ_{n-1}(t)`. -/
@[expose, nolint defsWithUnderscore]
def IsTightBindingWavefunction (b : ℕ → ℝ) (φ : ℝ → ℕ → ℂ) : Prop :=
  ∀ t n, HasDerivAt (fun s ↦ φ s n) (-Complex.I * tightBindingAction b (φ t) n) t
theorem isTightBindingWavefunction_def :
    IsTightBindingWavefunction = fun b φ ↦
      ∀ t n, HasDerivAt (fun s ↦ φ s n) (-Complex.I * tightBindingAction b (φ t) n) t := rfl
@[simp] theorem isTightBindingWavefunction_iff (b : ℕ → ℝ) (φ : ℝ → ℕ → ℂ) :
    IsTightBindingWavefunction b φ ↔
      ∀ t n, HasDerivAt (fun s ↦ φ s n) (-Complex.I * tightBindingAction b (φ t) n) t := Iff.rfl

private def tbCurrent (b : ℕ → ℝ) (φ : ℝ → ℕ → ℂ) (s : ℝ) (n : ℕ) : ℝ :=
  2 * b (n + 1) * (φ s (n + 1) * starRingEnd ℂ (φ s n)).im
private def tbSiteDeriv (b : ℕ → ℝ) (φ : ℝ → ℕ → ℂ) (n : ℕ) (s : ℝ) : ℝ :=
  tbCurrent b φ s n - (if n = 0 then 0 else tbCurrent b φ s (n - 1))

private lemma tightBinding_site_deriv {b : ℕ → ℝ} (hb : b 0 = 0) {φ : ℝ → ℕ → ℂ}
    (hφ : IsTightBindingWavefunction b φ) (s : ℝ) (n : ℕ) :
    HasDerivAt (fun r ↦ ‖φ r n‖ ^ 2) (tbSiteDeriv b φ n s) s := by
  have hre : HasDerivAt (fun r ↦ (φ r n).re) (-Complex.I * tightBindingAction b (φ s) n).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hφ s n)
  have him : HasDerivAt (fun r ↦ (φ r n).im) (-Complex.I * tightBindingAction b (φ s) n).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hφ s n)
  have hnsq : HasDerivAt (fun r ↦ ‖φ r n‖ ^ 2)
      (2 * ((-Complex.I * tightBindingAction b (φ s) n) * starRingEnd ℂ (φ s n)).re) s := by
    refine (((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · rw [Complex.sq_norm, Complex.normSq_apply]; rfl
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]; ring
  refine hnsq.congr_deriv ?_
  have haux : ∀ (r : ℝ) (u v : ℂ),
      (-Complex.I * ((r : ℂ) * u) * starRingEnd ℂ v).re = r * (u * starRingEnd ℂ v).im :=
    fun r u v ↦ by
      rw [show -Complex.I * ((r : ℂ) * u) * starRingEnd ℂ v =
        (r : ℂ) * (-Complex.I * (u * starRingEnd ℂ v)) by ring, Complex.re_ofReal_mul]
      simp [Complex.mul_re]
  rw [tightBindingAction_apply, mul_add, add_mul, Complex.add_re, haux, haux]
  rcases n with _ | k
  · simp [tbSiteDeriv, tbCurrent, hb]; ring
  · have hconj : φ s k * starRingEnd ℂ (φ s (k + 1)) =
        starRingEnd ℂ (φ s (k + 1) * starRingEnd ℂ (φ s k)) := by simp [mul_comm]
    simp only [tbSiteDeriv, tbCurrent, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hconj, Complex.conj_im]; ring

/-- Probability conservation along the semi-infinite Krylov chain (`b 0 = 0` hard-wall). -/
theorem tightBinding_normSq_const {b : ℕ → ℝ} (hb : b 0 = 0) {φ : ℝ → ℕ → ℂ}
    (hφ : IsTightBindingWavefunction b φ) (t : ℝ) (hsum0 : Summable (fun n ↦ ‖φ 0 n‖ ^ 2))
    (hbound : ∃ u : ℕ → ℝ, Summable u ∧ ∀ s ∈ Set.Ioo (min 0 t - 1) (max 0 t + 1),
      ∀ n, |b (n + 1)| * ‖φ s (n + 1)‖ * ‖φ s n‖ ≤ u n) :
    ∑' n, ‖φ t n‖ ^ 2 = ∑' n, ‖φ 0 n‖ ^ 2 := by
  rcases hbound with ⟨u, hu, hbu⟩
  have hu_shift : Summable (fun n ↦ u (n - 1)) := by
    rw [← summable_nat_add_iff 1]; simpa using hu
  have hU : Summable (fun n ↦ 2 * u n + 2 * u (n - 1)) :=
    (hu.mul_left 2).add (hu_shift.mul_left 2)
  have hJ_bnd : ∀ s ∈ Set.Ioo (min 0 t - 1) (max 0 t + 1),
      ∀ n, |tbCurrent b φ s n| ≤ 2 * u n := fun s hs n ↦ by
    have him : |(φ s (n + 1) * starRingEnd ℂ (φ s n)).im| ≤ ‖φ s (n + 1)‖ * ‖φ s n‖ := by
      simpa [norm_mul, Complex.norm_conj] using
        Complex.abs_im_le_norm (φ s (n + 1) * starRingEnd ℂ (φ s n))
    have hbnd : |b (n + 1)| * |(φ s (n + 1) * starRingEnd ℂ (φ s n)).im| ≤ u n :=
      (mul_le_mul_of_nonneg_left him (abs_nonneg _)).trans (by simpa [mul_assoc] using hbu s hs n)
    simpa [tbCurrent, abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hbnd (by norm_num : (0 : ℝ) ≤ 2)
  have hg'_bnd : ∀ n s, s ∈ Set.Ioo (min 0 t - 1) (max 0 t + 1) →
      ‖tbSiteDeriv b φ n s‖ ≤ 2 * u n + 2 * u (n - 1) := by
    intro n s hs; rw [Real.norm_eq_abs]; rcases n with _ | k
    · have hu0 : 0 ≤ u 0 := le_trans (by positivity) (hbu s hs 0)
      simp only [tbSiteDeriv, ↓reduceIte, sub_zero, Nat.zero_sub]; linarith [hJ_bnd s hs 0]
    · simp only [tbSiteDeriv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact (abs_sub _ _).trans (add_le_add (hJ_bnd s hs (k + 1)) (hJ_bnd s hs k))
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (min 0 t - 1) (max 0 t + 1) :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  have ht_mem : t ∈ Set.Ioo (min 0 t - 1) (max 0 t + 1) :=
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  have hderiv0 : ∀ s ∈ Set.Ioo (min 0 t - 1) (max 0 t + 1),
      HasDerivWithinAt (fun r ↦ ∑' n, ‖φ r n‖ ^ 2) 0
        (Set.Ioo (min 0 t - 1) (max 0 t + 1)) s := fun s hs ↦ by
    have hd : HasDerivAt (fun r ↦ ∑' n, ‖φ r n‖ ^ 2) (∑' n, tbSiteDeriv b φ n s) s :=
      hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo isPreconnected_Ioo
        (fun n y _ ↦ tightBinding_site_deriv hb hφ y n) hg'_bnd h0_mem hsum0 hs
    have htel : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), tbSiteDeriv b φ n s = tbCurrent b φ s N := by
      intro N; induction N with
      | zero => simp [tbSiteDeriv]
      | succ k ih => rw [Finset.sum_range_succ, ih]; simp [tbSiteDeriv]
    have hJ_lim : Filter.Tendsto (fun N ↦ tbCurrent b φ s N) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by simpa [Real.norm_eq_abs] using hJ_bnd s hs N)
        (by simpa using hu.tendsto_atTop_zero.const_mul 2)
    have hsum_zero : HasSum (fun n ↦ tbSiteDeriv b φ n s) 0 :=
      (Summable.of_norm_bounded hU fun n ↦ hg'_bnd n s hs).hasSum_iff_tendsto_nat.mpr <|
        (Filter.tendsto_add_atTop_iff_nat 1).mp (hJ_lim.congr fun N ↦ (htel N).symm)
    exact (hd.congr_deriv hsum_zero.tsum_eq).hasDerivWithinAt
  have hdist := (convex_Ioo (min 0 t - 1) (max 0 t + 1)
    ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv0 (fun _ _ ↦ by rw [norm_zero]) h0_mem
    ht_mem
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdist; exact hdist

/-- Spread probability distribution `P(n) = |φ_n|²` along the Krylov chain. -/
@[expose, nolint defsWithUnderscore]
noncomputable def spreadProb (φ : ℕ → ℂ) (n : ℕ) : ℝ := ‖φ n‖ ^ 2
theorem spreadProb_def : spreadProb = fun φ n ↦ ‖φ n‖ ^ 2 := rfl
@[simp] theorem spreadProb_apply (φ : ℕ → ℂ) (n : ℕ) : spreadProb φ n = ‖φ n‖ ^ 2 := rfl
theorem spreadProb_nonneg (φ : ℕ → ℂ) (n : ℕ) : 0 ≤ spreadProb φ n := sq_nonneg _
theorem tsum_spreadProb_eq_one {ψ : KrylovChain} (hψ : ‖ψ‖ = 1) :
    ∑' n, spreadProb ψ n = 1 := by
  have hnorm_sq : ‖ψ‖ ^ 2 = ∑' n, ‖(ψ : ℕ → ℂ) n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ)) ψ
  simpa [spreadProb_apply, hψ] using hnorm_sq.symm

/-- Krylov complexity `K = ∑_{n ≥ 0} n |φ_n|²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def krylovComplexity (φ : ℕ → ℂ) : ℝ := ∑' n : ℕ, (n : ℝ) * ‖φ n‖ ^ 2
theorem krylovComplexity_def : krylovComplexity = fun φ ↦ ∑' n : ℕ, (n : ℝ) * ‖φ n‖ ^ 2 := rfl
@[simp] theorem krylovComplexity_apply (φ : ℕ → ℂ) :
    krylovComplexity φ = ∑' n : ℕ, (n : ℝ) * ‖φ n‖ ^ 2 := rfl
theorem krylovComplexity_nonneg (φ : ℕ → ℂ) : 0 ≤ krylovComplexity φ :=
  tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)

/-- Krylov complexity variance `Δn² = ⟨n̂²⟩ - ⟨n̂⟩²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def krylovVariance (φ : ℕ → ℂ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) ^ 2 * ‖φ n‖ ^ 2) - (krylovComplexity φ) ^ 2
theorem krylovVariance_def :
    krylovVariance = fun φ ↦ (∑' n : ℕ, (n : ℝ) ^ 2 * ‖φ n‖ ^ 2) - (krylovComplexity φ) ^ 2 := rfl
@[simp] theorem krylovVariance_apply (φ : ℕ → ℂ) :
    krylovVariance φ = (∑' n : ℕ, (n : ℝ) ^ 2 * ‖φ n‖ ^ 2) - (krylovComplexity φ) ^ 2 := rfl
theorem krylovVariance_nonneg {φ : ℕ → ℂ} (hnorm : ∑' n, ‖φ n‖ ^ 2 = 1)
    (h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖φ n‖ ^ 2)) : 0 ≤ krylovVariance φ := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖φ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (fun n ↦ by
      rcases n with _ | k; · simp
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) h2
  have h0 : Summable (fun n : ℕ ↦ ‖φ n‖ ^ 2) := by
    by_contra h; rw [tsum_eq_zero_of_not_summable h] at hnorm; exact zero_ne_one hnorm
  set μ := krylovComplexity φ; have hμ : (∑' n : ℕ, (n : ℝ) * ‖φ n‖ ^ 2) = μ := rfl
  have hdev : (fun n : ℕ ↦ ((n : ℝ) - μ) ^ 2 * ‖φ n‖ ^ 2) = fun n : ℕ ↦
      (n : ℝ) ^ 2 * ‖φ n‖ ^ 2 - 2 * μ * ((n : ℝ) * ‖φ n‖ ^ 2) + μ ^ 2 * ‖φ n‖ ^ 2 := by
    ext n; ring
  have hsum_dev : 0 ≤ ∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * ‖φ n‖ ^ 2 :=
    tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hdev, Summable.tsum_add (h2.sub (h1.mul_left (2 * μ))) (h0.mul_left (μ ^ 2)),
    Summable.tsum_sub h2 (h1.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left,
    hnorm, hμ] at hsum_dev
  rw [krylovVariance_apply]; change 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * ‖φ n‖ ^ 2 - μ ^ 2; linarith

/-! ## 3. Finite-Dimensional Tight-Binding Matrix and Lanczos Tridiagonalization -/

/-- Finite-dimensional tight-binding Hamiltonian `H_TB` on `Fin d`. -/
@[expose, nolint defsWithUnderscore]
def tightBindingMatrix {d : ℕ} (b : ℕ → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j : Fin d ↦
    if (i : ℕ) + 1 = (j : ℕ) then (b (j : ℕ) : ℂ)
    else if (j : ℕ) + 1 = (i : ℕ) then (b (i : ℕ) : ℂ) else 0
theorem tightBindingMatrix_def {d : ℕ} :
    (tightBindingMatrix (d := d)) = fun b ↦ Matrix.of fun i j : Fin d ↦
      if (i : ℕ) + 1 = (j : ℕ) then (b (j : ℕ) : ℂ)
      else if (j : ℕ) + 1 = (i : ℕ) then (b (i : ℕ) : ℂ) else 0 := rfl
@[simp] theorem tightBindingMatrix_apply {d : ℕ} (b : ℕ → ℝ) (i j : Fin d) :
    tightBindingMatrix b i j =
      if (i : ℕ) + 1 = (j : ℕ) then (b (j : ℕ) : ℂ)
      else if (j : ℕ) + 1 = (i : ℕ) then (b (i : ℕ) : ℂ) else 0 := rfl
theorem tightBindingMatrix_isSymm {d : ℕ} (b : ℕ → ℝ) :
    (tightBindingMatrix (d := d) b)ᵀ = tightBindingMatrix b := by
  ext i j; simp only [Matrix.transpose_apply, tightBindingMatrix_apply]
  split_ifs <;> first | rfl | omega
theorem tightBindingMatrix_isHermitian {d : ℕ} (b : ℕ → ℝ) :
    (tightBindingMatrix (d := d) b)ᴴ = tightBindingMatrix b := by
  ext i j; simp only [Matrix.conjTranspose_apply, tightBindingMatrix_apply]; split_ifs <;> simp
  omega
theorem tightBindingMatrix_mulVec {d : ℕ} (b : ℕ → ℝ) (v : Fin d → ℂ) (i : Fin d)
    (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < d) :
    (tightBindingMatrix b *ᵥ v) i =
      (b ((i : ℕ) + 1) : ℂ) * v ⟨(i : ℕ) + 1, hi1⟩ +
        (b (i : ℕ) : ℂ) * v ⟨(i : ℕ) - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let jPlus : Fin d := ⟨(i : ℕ) + 1, hi1⟩; let jMinus : Fin d := ⟨(i : ℕ) - 1, by omega⟩
  have hne : jPlus ≠ jMinus := by simp [jPlus, jMinus, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPlus),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jMinus⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase jPlus).erase jMinus, tightBindingMatrix b i j * v j =
      0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    have h1 : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj.2.1 (Fin.ext h.symm)
    have h2 : (j : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ hj.1 (Fin.ext (by
      change (j : ℕ) = (i : ℕ) - 1; omega))
    simp [tightBindingMatrix_apply, h1, h2]
  have h1 : ¬((i : ℕ) + 1 = (jMinus : ℕ)) := by simp [jMinus]; omega
  have h2 : (jMinus : ℕ) + 1 = (i : ℕ) := by simp [jMinus]; omega
  rw [hrest, add_zero]; simp [tightBindingMatrix_apply, jPlus, jMinus, h1, h2]

/-- Finite-dimensional tight-binding wavefunction `φ_i(t) = (exp(-i t H_TB) e_0)_i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tbMatrixWavefunction (b : ℕ → ℝ) (d : ℕ) (t : ℝ) (i : Fin d) : ℂ :=
  (NormedSpace.exp ((-Complex.I * t) • tightBindingMatrix b) *ᵥ
    (fun j : Fin d ↦ if (j : ℕ) = 0 then 1 else 0)) i
theorem tbMatrixWavefunction_def :
    tbMatrixWavefunction = fun (b : ℕ → ℝ) (d : ℕ) (t : ℝ) (i : Fin d) ↦
      (NormedSpace.exp ((-Complex.I * t) • tightBindingMatrix b) *ᵥ
        (fun j : Fin d ↦ if (j : ℕ) = 0 then 1 else 0)) i := rfl
@[simp] theorem tbMatrixWavefunction_apply (b : ℕ → ℝ) (d : ℕ) (t : ℝ) (i : Fin d) :
    tbMatrixWavefunction b d t i = (NormedSpace.exp ((-Complex.I * t) •
      tightBindingMatrix b) *ᵥ (fun j : Fin d ↦ if (j : ℕ) = 0 then 1 else 0)) i := rfl
theorem tbMatrixWavefunction_zero (b : ℕ → ℝ) (d : ℕ) (i : Fin d) :
    tbMatrixWavefunction b d 0 i = if (i : ℕ) = 0 then 1 else 0 := by
  simp [tbMatrixWavefunction_apply]

/-- Hilbert--Schmidt norm `‖A‖_HS = √⟨A | A⟩`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hsNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (hsInner A A).re
theorem hsNorm_def {d : ℕ} : (hsNorm (d := d)) = fun A ↦ Real.sqrt (hsInner A A).re := rfl
@[simp] theorem hsNorm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm A = Real.sqrt (hsInner A A).re := rfl
theorem hsNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _
theorem hsNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : (hsNorm A : ℂ) ^ 2 = hsInner A A := by
  rw [hsNorm_apply, ← Complex.ofReal_pow, Real.sq_sqrt (hsInner_self_re_nonneg A)]
  exact Complex.ext rfl (hsInner_self_im A).symm
theorem hsNorm_eq_zero_iff {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm A = 0 ↔ A = 0 := by
  rw [hsNorm_apply, Real.sqrt_eq_zero (hsInner_self_re_nonneg A), ← hsInner_self_eq_zero_iff]
  exact ⟨fun h ↦ Complex.ext h (hsInner_self_im A), fun h ↦ by rw [h, Complex.zero_re]⟩

/-- Recursive Lanczos sequence `n ↦ (O_n, b_n, O_{n-1})` from Hamiltonian `H` and seed `O₀`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lanczosSeq {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) :
    ℕ → Matrix (Fin d) (Fin d) ℂ × ℝ × Matrix (Fin d) (Fin d) ℂ
  | 0 => ((hsNorm O₀ : ℂ)⁻¹ • O₀, 0, 0)
  | n + 1 =>
    let prev := lanczosSeq H O₀ n
    let A := liouvillian H prev.1 - (prev.2.1 : ℂ) • prev.2.2
    ((hsNorm A : ℂ)⁻¹ • A, hsNorm A, prev.1)

/-- The `n`-th Lanczos Krylov basis operator `O_n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lanczosOp {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℂ := (lanczosSeq H O₀ n).1
theorem lanczosOp_def {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) :
    lanczosOp H O₀ = fun n ↦ (lanczosSeq H O₀ n).1 := rfl
@[simp] theorem lanczosOp_apply {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    lanczosOp H O₀ n = (lanczosSeq H O₀ n).1 := rfl

/-- The `n`-th Lanczos hopping coefficient `b_n` (`b_0 = 0`, `0 ≤ b_n`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lanczosCoeff {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : ℝ :=
  (lanczosSeq H O₀ n).2.1
theorem lanczosCoeff_def {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) :
    lanczosCoeff H O₀ = fun n ↦ (lanczosSeq H O₀ n).2.1 := rfl
@[simp] theorem lanczosCoeff_apply {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    lanczosCoeff H O₀ n = (lanczosSeq H O₀ n).2.1 := rfl
theorem lanczosCoeff_zero {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) :
    lanczosCoeff H O₀ 0 = 0 := rfl
theorem lanczosCoeff_nonneg {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    0 ≤ lanczosCoeff H O₀ n := by
  rcases n with _ | k; exacts [le_of_eq (lanczosCoeff_zero H O₀).symm, hsNorm_nonneg _]
theorem lanczosOp_zero {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) :
    lanczosOp H O₀ 0 = (hsNorm O₀ : ℂ)⁻¹ • O₀ := rfl
theorem lanczosCoeff_succ {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    lanczosCoeff H O₀ (n + 1) = hsNorm (liouvillian H (lanczosOp H O₀ n) -
      (lanczosCoeff H O₀ n : ℂ) • lanczosOp H O₀ (n - 1)) := by
  rcases n with _ | k; · simp only [lanczosCoeff_apply, lanczosOp_apply, lanczosSeq,
    Complex.ofReal_zero, zero_smul, sub_zero]
  rfl
theorem lanczosOp_succ {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    lanczosOp H O₀ (n + 1) = (lanczosCoeff H O₀ (n + 1) : ℂ)⁻¹ •
      (liouvillian H (lanczosOp H O₀ n) -
        (lanczosCoeff H O₀ n : ℂ) • lanczosOp H O₀ (n - 1)) := by
  rcases n with _ | k; · simp only [lanczosOp_apply, lanczosCoeff_apply, lanczosSeq,
    Complex.ofReal_zero, zero_smul, sub_zero]
  rfl

/-- Parity under Hermitian conjugation: `(O_n)† = (-1)^n O_n` for Hermitian `H` and `O₀`. -/
theorem lanczosOp_conjTranspose {d : ℕ} {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) (n : ℕ) :
    (lanczosOp H O₀ n)ᴴ = (-1 : ℂ) ^ n • lanczosOp H O₀ n := by
  have hL : ∀ A : Matrix (Fin d) (Fin d) ℂ, (liouvillian H A)ᴴ = -liouvillian H Aᴴ := fun A ↦ by
    simp only [liouvillian_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH]
    noncomm_ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · rw [lanczosOp_zero, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀,
        Complex.conj_ofReal, hO₀, pow_zero, one_smul]
    · rw [lanczosOp_succ, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀,
        Complex.conj_ofReal, Matrix.conjTranspose_sub, hL, ih k (Nat.lt_succ_self k),
        liouvillian_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      rcases k with _ | m
      · simp only [lanczosCoeff_zero, Complex.ofReal_zero, zero_smul, sub_zero,
          pow_zero, one_smul, zero_add, pow_one, smul_neg, neg_smul]
      · rw [Nat.succ_sub_one, ih m (by omega), show (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m + 2) by ring,
          ← neg_smul, show -((-1 : ℂ) ^ (m + 1)) = (-1 : ℂ) ^ (m + 2) by ring,
          smul_comm (lanczosCoeff H O₀ (m + 1) : ℂ) ((-1 : ℂ) ^ (m + 2)), ← smul_sub,
          smul_comm ((lanczosCoeff H O₀ (m + 2) : ℂ)⁻¹) ((-1 : ℂ) ^ (m + 2))]

private lemma hsInner_self_liouvillian_eq_zero {d : ℕ} {H A : Matrix (Fin d) (Fin d) ℂ}
    {c : ℂ} (hA : Aᴴ = c • A) : hsInner A (liouvillian H A) = 0 := by
  rw [hsInner_apply, hA, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, liouvillian_apply,
    Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A * H) A,
    sub_self, mul_zero, mul_zero]

/-- Tridiagonal action of the Liouvillian: `ℒ(O_n) = b_{n+1} O_{n+1} + b_n O_{n-1}`. -/
theorem liouvillian_lanczosOp {d : ℕ} [NeZero d] (H O₀ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    liouvillian H (lanczosOp H O₀ n) =
      (lanczosCoeff H O₀ (n + 1) : ℂ) • lanczosOp H O₀ (n + 1) +
        (lanczosCoeff H O₀ n : ℂ) • lanczosOp H O₀ (n - 1) := by
  set A := liouvillian H (lanczosOp H O₀ n) -
    (lanczosCoeff H O₀ n : ℂ) • lanczosOp H O₀ (n - 1)
  have hmul : (lanczosCoeff H O₀ (n + 1) : ℂ) • lanczosOp H O₀ (n + 1) = A := by
    by_cases h0 : lanczosCoeff H O₀ (n + 1) = 0
    · have hA0 : A = 0 := (hsNorm_eq_zero_iff A).mp (lanczosCoeff_succ H O₀ n ▸ h0)
      rw [h0, Complex.ofReal_zero, zero_smul, hA0]
    · rw [lanczosOp_succ, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
  rw [hmul]; simp [A]

private lemma eq_zero_of_lanczosOp_zero {d : ℕ} [NeZero d]
    {H O₀ : Matrix (Fin d) (Fin d) ℂ} (h0 : lanczosOp H O₀ 0 = 0) : O₀ = 0 := by
  by_contra hne
  rw [lanczosOp_zero, smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero, hsNorm_eq_zero_iff] at h0
  rcases h0 with h | h <;> exact hne h

private lemma lanczosCoeff_eq_zero_of_op_eq_zero {d : ℕ} [NeZero d]
    {H O₀ : Matrix (Fin d) (Fin d) ℂ} {m : ℕ} (hm : lanczosOp H O₀ m = 0) :
    lanczosCoeff H O₀ m = 0 := by
  rcases m with _ | k; · exact lanczosCoeff_zero H O₀
  rw [lanczosOp_succ, smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero] at hm
  rcases hm with h | h; · exact h
  rw [lanczosCoeff_succ, h, (hsNorm_eq_zero_iff 0).mpr rfl]

/-- Termination persistence: once `O_m = 0`, `O_{m+1} = 0`. -/
theorem lanczosOp_eq_zero_succ {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ} {m : ℕ}
    (hm : lanczosOp H O₀ m = 0) : lanczosOp H O₀ (m + 1) = 0 := by
  rw [lanczosOp_succ, hm, lanczosCoeff_eq_zero_of_op_eq_zero hm]; simp [liouvillian_apply]

theorem lanczosOp_eq_zero_of_le {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ} {m n : ℕ}
    (hm : lanczosOp H O₀ m = 0) (hmn : m ≤ n) : lanczosOp H O₀ n = 0 :=
  Nat.le_induction hm (fun _ _ ih ↦ lanczosOp_eq_zero_succ ih) n hmn

private lemma hsInner_lanczosOp_inv {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) (n : ℕ) :
    (∀ j < n, hsInner (lanczosOp H O₀ j) (lanczosOp H O₀ n) = 0) ∧
      (lanczosOp H O₀ n ≠ 0 → hsInner (lanczosOp H O₀ n) (lanczosOp H O₀ n) = 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun h0 ↦ ?_⟩
      have hne : hsNorm O₀ ≠ 0 := fun hz ↦ h0 (by rw [lanczosOp_zero, hz]; simp)
      rw [lanczosOp_zero, hsInner_smul_left, hsInner_smul_right, map_inv₀, Complex.conj_ofReal,
        ← hsNorm_sq O₀]; field_simp; exact div_self (Complex.ofReal_ne_zero.mpr hne)
    · have hself : lanczosOp H O₀ (k + 1) ≠ 0 →
          hsInner (lanczosOp H O₀ (k + 1)) (lanczosOp H O₀ (k + 1)) = 1 := fun hne ↦ by
        have hbne : lanczosCoeff H O₀ (k + 1) ≠ 0 := fun hz ↦ hne (by rw [lanczosOp_succ, hz]; simp)
        rw [lanczosOp_succ, hsInner_smul_left, hsInner_smul_right, map_inv₀, Complex.conj_ofReal,
          ← hsNorm_sq, ← lanczosCoeff_succ H O₀ k]
        field_simp; exact div_self (Complex.ofReal_ne_zero.mpr hbne)
      refine ⟨fun j hj ↦ ?_, hself⟩
      by_cases hOk : lanczosOp H O₀ k = 0
      · rw [lanczosOp_eq_zero_succ hOk]; simp [hsInner_apply]
      rw [lanczosOp_succ, hsInner_smul_right, sub_eq_add_neg, hsInner_add_right, ← neg_smul,
        hsInner_smul_right]
      suffices hzero : hsInner (lanczosOp H O₀ j) (liouvillian H (lanczosOp H O₀ k)) +
          -(lanczosCoeff H O₀ k : ℂ) *
            hsInner (lanczosOp H O₀ j) (lanczosOp H O₀ (k - 1)) = 0 by rw [hzero, mul_zero]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · rw [hsInner_self_liouvillian_eq_zero (lanczosOp_conjTranspose hH hO₀ j), zero_add]
        rcases j with _ | m
        · rw [lanczosCoeff_zero, Complex.ofReal_zero, neg_zero, zero_mul]
        · rw [Nat.succ_sub_one, ← hsInner_conj_symm,
            (ih (m + 1) (Nat.lt_succ_self _)).1 m (Nat.lt_succ_self _), map_zero, mul_zero]
      · rcases k with _ | m; · exact absurd hlt (Nat.not_lt_zero j)
        rw [Nat.succ_sub_one, ← hsInner_liouvillian_left hH, liouvillian_lanczosOp,
          hsInner_add_left, hsInner_smul_left, hsInner_smul_left, Complex.conj_ofReal,
          Complex.conj_ofReal]
        have hj_term : (lanczosCoeff H O₀ j : ℂ) *
            hsInner (lanczosOp H O₀ (j - 1)) (lanczosOp H O₀ (m + 1)) = 0 := by
          rcases j with _ | p
          · rw [lanczosCoeff_zero, Complex.ofReal_zero, zero_mul]
          · rw [Nat.succ_sub_one, (ih (m + 1) (Nat.lt_succ_self _)).1 p (by omega), mul_zero]
        rw [hj_term, add_zero]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hjm
        · rw [(ih (j + 1) (Nat.lt_succ_self _)).2 hOk, (ih j (Nat.lt_succ_of_lt
            (Nat.lt_succ_self _))).2 (fun hz ↦ hOk (lanczosOp_eq_zero_succ hz))]; ring
        · rw [(ih (m + 1) (Nat.lt_succ_self _)).1 (j + 1) (by omega),
            (ih m (Nat.lt_succ_of_lt (Nat.lt_succ_self _))).1 j hjm]; ring

/-- Mutual Hilbert--Schmidt orthogonality `⟨O_m | O_n⟩ = 0` for `m ≠ n`. -/
theorem hsInner_lanczosOp_of_ne {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) {m n : ℕ} (hmn : m ≠ n) :
    hsInner (lanczosOp H O₀ m) (lanczosOp H O₀ n) = 0 := by
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  exacts [(hsInner_lanczosOp_inv hH hO₀ n).1 m hlt, absurd rfl hmn,
    by rw [← hsInner_conj_symm, (hsInner_lanczosOp_inv hH hO₀ m).1 n hgt, map_zero]]

/-- Unit Hilbert--Schmidt normalization `⟨O_n | O_n⟩ = 1` before termination. -/
theorem hsInner_lanczosOp_self {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) {n : ℕ} (hn : lanczosOp H O₀ n ≠ 0) :
    hsInner (lanczosOp H O₀ n) (lanczosOp H O₀ n) = 1 :=
  (hsInner_lanczosOp_inv hH hO₀ n).2 hn

/-- Hilbert--Schmidt orthonormality of nonzero Lanczos operators. -/
theorem hsInner_lanczosOp_eq {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) {m n : ℕ} (hm : lanczosOp H O₀ m ≠ 0) :
    hsInner (lanczosOp H O₀ m) (lanczosOp H O₀ n) = if m = n then 1 else 0 := by
  split_ifs with h
  exacts [h ▸ hsInner_lanczosOp_self hH hO₀ hm, hsInner_lanczosOp_of_ne hH hO₀ h]

private lemma linearIndependent_lanczosOp {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) {k : ℕ} (hk : ∀ i : Fin k, lanczosOp H O₀ i ≠ 0) :
    LinearIndependent ℂ (fun i : Fin k ↦ lanczosOp H O₀ i) := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  let φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := hsInner (lanczosOp H O₀ i), map_add' := hsInner_add_right _,
      map_smul' := fun c B ↦ hsInner_smul_right c _ B }
  have hzero : ∑ j : Fin k, g j * hsInner (lanczosOp H O₀ i) (lanczosOp H O₀ j) = 0 := by
    simpa [φ, hsInner_apply] using congrArg φ hg
  rw [Finset.sum_eq_single i] at hzero
  · rwa [hsInner_lanczosOp_self hH hO₀ (hk i), mul_one] at hzero
  · intro j _ hji; rw [hsInner_lanczosOp_of_ne hH hO₀ (Fin.val_ne_of_ne hji.symm), mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma exists_lanczosOp_eq_zero {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) : ∃ r : ℕ, lanczosOp H O₀ (r + 1) = 0 := by
  by_cases hO₀0 : O₀ = 0
  · exact ⟨0, lanczosOp_eq_zero_succ (by rw [lanczosOp_zero, hO₀0, smul_zero])⟩
  · by_contra hne; push Not at hne
    have hnz : ∀ i : Fin (d ^ 2 + 1), lanczosOp H O₀ i ≠ 0 := fun ⟨m, _⟩ ↦ by
      rcases m with _ | p; exacts [fun hz ↦ hO₀0 (eq_zero_of_lanczosOp_zero hz), hne p]
    have hcard := (linearIndependent_lanczosOp hH hO₀ hnz).fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, ← sq] at hcard; omega

/-- First index `r` where `lanczosOp H O₀ (r + 1) = 0` (returns `0` if none exists). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lanczosRank {d : ℕ} (H O₀ : Matrix (Fin d) (Fin d) ℂ) : ℕ :=
  @dite ℕ (∃ r : ℕ, lanczosOp H O₀ (r + 1) = 0) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun r ↦ lanczosOp H O₀ (r + 1) = 0) (Classical.decPred _) h) (fun _ ↦ 0)
theorem lanczosOp_lanczosRank_succ {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) : lanczosOp H O₀ (lanczosRank H O₀ + 1) = 0 := by
  classical rw [lanczosRank]; split_ifs with h
  exacts [@Nat.find_spec _ (Classical.decPred _) h, absurd (exists_lanczosOp_eq_zero hH hO₀) h]
theorem lanczosOp_ne_zero_of_le_lanczosRank {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) (hO₀_ne : O₀ ≠ 0) {n : ℕ}
    (hn : n ≤ lanczosRank H O₀) : lanczosOp H O₀ n ≠ 0 := by
  classical rcases n with _ | m
  · exact fun hz ↦ hO₀_ne (eq_zero_of_lanczosOp_zero hz)
  · rw [lanczosRank] at hn; split_ifs at hn with h
    exacts [@Nat.find_min _ (Classical.decPred _) h _ (Nat.lt_of_succ_le hn),
      absurd (exists_lanczosOp_eq_zero hH hO₀) h]

/-- Finite-dimensional Krylov bound `lanczosRank H O₀ + 1 ≤ d ^ 2`. -/
theorem lanczosRank_add_one_le_sq {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) : lanczosRank H O₀ + 1 ≤ d ^ 2 := by
  classical by_cases hO₀_ne : O₀ = 0
  · rw [show lanczosRank H O₀ = 0 from by
      rw [lanczosRank]; split_ifs with h
      exacts [(@Nat.find_eq_zero _ (Classical.decPred _) h).mpr (lanczosOp_eq_zero_succ (by
        rw [lanczosOp_zero, hO₀_ne, smul_zero])), absurd (exists_lanczosOp_eq_zero hH hO₀) h]]
    have hd : 1 ≤ d := NeZero.pos d; nlinarith
  · have hnz : ∀ i : Fin (lanczosRank H O₀ + 1), lanczosOp H O₀ i ≠ 0 := fun i ↦
      lanczosOp_ne_zero_of_le_lanczosRank hH hO₀ hO₀_ne (Nat.lt_succ_iff.mp i.isLt)
    have hcard := (linearIndependent_lanczosOp hH hO₀ hnz).fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, ← sq] at hcard
theorem lanczosRank_lt_sq {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) : lanczosRank H O₀ < d ^ 2 :=
  lanczosRank_add_one_le_sq hH hO₀
theorem lanczosOp_eq_zero_of_lanczosRank_lt {d : ℕ} [NeZero d]
    {H O₀ : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀)
    {n : ℕ} (hn : lanczosRank H O₀ < n) : lanczosOp H O₀ n = 0 :=
  lanczosOp_eq_zero_of_le (lanczosOp_lanczosRank_succ hH hO₀) hn
theorem lanczosCoeff_eq_zero_of_lanczosRank_lt {d : ℕ} [NeZero d]
    {H O₀ : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀)
    {n : ℕ} (hn : lanczosRank H O₀ < n) : lanczosCoeff H O₀ n = 0 :=
  lanczosCoeff_eq_zero_of_op_eq_zero (lanczosOp_eq_zero_of_lanczosRank_lt hH hO₀ hn)

/-- Exact Krylov subspace invariance: the span of `{O_0, ..., O_r}` equals `span {ℒ^k O₀}`. -/
theorem krylovSubmodule_span_eq {d : ℕ} [NeZero d] {H O₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hO₀ : O₀ᴴ = O₀) :
    Submodule.span ℂ (Set.range fun i : Fin (lanczosRank H O₀ + 1) ↦ lanczosOp H O₀ i) =
      Submodule.span ℂ (Set.range fun k : ℕ ↦ (liouvillian H)^[k] O₀) := by
  let L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := liouvillian H, map_add' := liouvillian_add H,
      map_smul' := fun c X ↦ liouvillian_smul H c X }
  set S := Submodule.span ℂ (Set.range fun i : Fin (lanczosRank H O₀ + 1) ↦ lanczosOp H O₀ i)
  set K := Submodule.span ℂ (Set.range fun k : ℕ ↦ (liouvillian H)^[k] O₀)
  apply le_antisymm
  · have hK : K.map L ≤ K := by
      rw [Submodule.map_span_le]; rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k + 1, by simp [L, Function.iterate_succ_apply']⟩
    have hmem : ∀ n : ℕ, lanczosOp H O₀ n ∈ K := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases n with _ | m
        · rw [lanczosOp_zero]; exact K.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        · rw [lanczosOp_succ]; exact K.smul_mem _ (K.sub_mem (hK ⟨_, ih m (Nat.lt_succ_self m),
            rfl⟩) (K.smul_mem _ (ih (m - 1) (by omega))))
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hmem i
  · have hAll : ∀ n : ℕ, lanczosOp H O₀ n ∈ S := fun n ↦ by
      by_cases hn : n ≤ lanczosRank H O₀
      · exact Submodule.subset_span ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩
      · rw [lanczosOp_eq_zero_of_lanczosRank_lt hH hO₀ (Nat.lt_of_not_ge hn)]; exact S.zero_mem
    have hS : S.map L ≤ S := by
      rw [Submodule.map_span_le]; rintro _ ⟨i, rfl⟩; change liouvillian H (lanczosOp H O₀ i) ∈ S
      rw [liouvillian_lanczosOp]; exact S.add_mem (S.smul_mem _ (hAll _)) (S.smul_mem _ (hAll _))
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    induction k with
    | zero =>
      dsimp only; rw [Function.iterate_zero, id_eq]
      by_cases h0 : O₀ = 0; · rw [h0]; exact S.zero_mem
      have hnorm : (hsNorm O₀ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mt (hsNorm_eq_zero_iff O₀).mp h0)
      rw [show O₀ = (hsNorm O₀ : ℂ) • lanczosOp H O₀ 0 by
        rw [lanczosOp_zero, smul_smul, mul_inv_cancel₀ hnorm, one_smul]]
      exact S.smul_mem _ (hAll 0)
    | succ k ih => dsimp only; rw [Function.iterate_succ_apply']; exact hS ⟨_, ih, rfl⟩

section MatrixODE
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Finite-dimensional tight-binding Schrödinger ODE `i ∂_t φ(t) = H_TB φ(t)`. -/
theorem hasDerivAt_tbMatrixWavefunction (b : ℕ → ℝ) (d : ℕ) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ tbMatrixWavefunction b d s i)
      (-Complex.I * (tightBindingMatrix b *ᵥ tbMatrixWavefunction b d t) i) t := by
  let e₀ : Fin d → ℂ := fun j ↦ if (j : ℕ) = 0 then 1 else 0
  let evalL : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ (M *ᵥ e₀) i, map_add' := fun M N ↦ (by simp [Matrix.add_mulVec]),
      map_smul' := fun c M ↦ (by simp [Matrix.smul_mulVec]),
      cont := by
        rw [Matrix.linftyOpTopologicalSpace_eq]
        exact continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const }
  refine ((evalL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_c_smul (-Complex.I) (tightBindingMatrix b) t)).congr_deriv ?_
  change ((((-Complex.I : ℂ) • tightBindingMatrix b) *
    NormedSpace.exp ((-Complex.I * t) • tightBindingMatrix b)) *ᵥ e₀) i = _
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; rfl

/-- Exact Heisenberg-evolved Krylov coefficient ODE for `O(t) = exp(i H t) O₀ exp(-i H t)`:
`∂_t ⟨O_n | O(t)⟩ = +i (b_{n+1} ⟨O_{n+1} | O(t)⟩ + b_n ⟨O_{n-1} | O(t)⟩)`.
Note the `+i` sign relative to eq. (106), matching `d/dt O(t) = +i [H, O(t)]` for
`O(t) = e^{i H t} O₀ e^{-i H t}` (so `⟨O(t) | O_n⟩ = ⟨O_n | O(t)⟩*` satisfies eq. (106)). -/
theorem hasDerivAt_lanczosCoeff_heisenbergOp {d : ℕ} [NeZero d]
    {H O₀ : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ hsInner (lanczosOp H O₀ n) (heisenbergOp H O₀ s))
      (Complex.I * tightBindingAction (lanczosCoeff H O₀)
        (fun m ↦ hsInner (lanczosOp H O₀ m) (heisenbergOp H O₀ t)) n) t := by
  let On := lanczosOp H O₀ n
  let hsL : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
    { toFun := fun B ↦ hsInner On B, map_add' := hsInner_add_right On,
      map_smul' := fun c B ↦ hsInner_smul_right c On B,
      cont := by
        rw [Matrix.linftyOpTopologicalSpace_eq]
        exact continuous_const.mul (continuous_const.mul continuous_id).matrix_trace }
  refine ((hsL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_heisenbergOp H O₀ t)).congr_deriv ?_
  change hsInner On (Complex.I • liouvillian H (heisenbergOp H O₀ t)) = _
  rw [hsInner_smul_right, ← hsInner_liouvillian_left hH]
  change Complex.I * hsInner (liouvillian H (lanczosOp H O₀ n)) (heisenbergOp H O₀ t) = _
  rw [liouvillian_lanczosOp, hsInner_add_left, hsInner_smul_left, hsInner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, tightBindingAction_apply]
end MatrixODE

end Papers.arxiv_2602_02106
