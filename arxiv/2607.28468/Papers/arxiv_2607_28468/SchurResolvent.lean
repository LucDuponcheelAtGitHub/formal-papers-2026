module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Memory compression
   and physical state augmentation favor different AMOC prediction tasks", arXiv:2607.28468
   (v1), https://arxiv.org/abs/2607.28468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2607_28468.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Schur--Resolvent Criterion, Discrete Lag Kernels, and Slow-Mode Perturbation

Formalization of the discrete-time hidden-state elimination, the Schur--resolvent determinant
factorization and stationary unit-multiplier criterion (`Theorem 1`), the second-order
slow-mode multiplier perturbation expansion (deriving eigenbranch existence and smoothness via the
implicit function theorem), and a concrete 2+1 mode AMOC benchmark realization demonstrating
Schur-stable hidden memory with a unit full-Jacobian multiplier.

## Main declarations

* `Papers.arxiv_2607_28468.hiddenState_explicit` and
  `Papers.arxiv_2607_28468.resolvedState_volterra_elimination`: discrete elimination of the
  hidden state `z_n` generating the matrix lag kernel `K_k = B D^{k-1} C`.
* `Papers.arxiv_2607_28468.tendsto_sum_lagKernel_eq_resolventMoment_zero`: geometric
  convergence of the summed lag kernel to the zeroth resolvent moment `𝒩_0 = B (I - D)⁻¹ C`
  for Schur-stable `D`.
* `Papers.arxiv_2607_28468.schurResolvent_det_factorization` and
  `Papers.arxiv_2607_28468.schurResolvent_det_factorization_of_not_mem_spectrum`: Schur-complement
  characteristic determinant factorization `det(ζ I - J) = det(ζ I - D) det Φ(ζ)`.
* `Papers.arxiv_2607_28468.stationary_unit_multiplier_iff` and
  `Papers.arxiv_2607_28468.stationary_unit_multiplier_iff_of_isSchurStable`: stationary unit
  multiplier criterion `1 ∈ spec(J) ↔ det(I_d - A - 𝒩_0) = 0`.
* `Papers.arxiv_2607_28468.schurResolvent_one_add_exact` and
  `Papers.arxiv_2607_28468.slowModeMultiplier_asymptotic_expansion`: exact resolvent expansion
  around `ζ = 1`, implicit-function-theorem existence/smoothness of the simple slow-mode
  eigenbranch, and second-order slow-mode multiplier reconstruction
  `ρ_slow = 1 + δ / γ + (ℓᵀ (𝒩_2 + H G Q H) r / γ³) δ² + O(δ³)`.

## Source correspondence

* `manuscript_AMOC_MZ_npjCAS.tex`, Section
  `A resolvent criterion separates projected restoring feedback from full-map stability`
  (`Theorem 1`, Eqs. `(3)`--`(6)`) and Methods
  (`Continuous and sampled hidden-variable elimination`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28468

open Matrix Filter Topology Asymptotics

section DiscreteElimination

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] [Semiring R]

/-- Explicit solution of the hidden state recurrence `z_{n+1} = C q_n + D z_n` in terms of
`z_0` and the resolved trajectory `q_0, ..., q_{n-1}`. -/
theorem hiddenState_explicit {A : Matrix ι₁ ι₁ R} {B : Matrix ι₁ ι₂ R}
    {C : Matrix ι₂ ι₁ R} {D : Matrix ι₂ ι₂ R} {q : ℕ → ι₁ → R} {z : ℕ → ι₂ → R}
    (htraj : IsCoupledDiscreteTrajectory A B C D q z) (n : ℕ) :
    z n = (D ^ n) *ᵥ z 0 + ∑ k ∈ Finset.range n, (D ^ (n - 1 - k)) *ᵥ (C *ᵥ q k) := by
  rw [isCoupledDiscreteTrajectory_def] at htraj
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (htraj n).2
    rw [hstep, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
      Matrix.mulVec_sum]
    have hsum : ∑ x ∈ Finset.range n, D *ᵥ ((D ^ (n - 1 - x)) *ᵥ (C *ᵥ q x)) =
        ∑ x ∈ Finset.range n, (D ^ (n - x)) *ᵥ (C *ᵥ q x) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hexp : n - 1 - k + 1 = n - k := by omega
      rw [hexp]
    rw [hsum, add_comm (C *ᵥ q n), ← add_assoc]

/-- Discrete Mori--Zwanzig elimination of the hidden coordinate: `q_{n+1}` depends only on `q_n`,
the history `q_{n-k}` weighted by `lagKernel B C D k = B D^{k-1} C`, and the decaying initial
hidden transient `B D^n z_0`. -/
theorem resolvedState_volterra_elimination {A : Matrix ι₁ ι₁ R} {B : Matrix ι₁ ι₂ R}
    {C : Matrix ι₂ ι₁ R} {D : Matrix ι₂ ι₂ R} {q : ℕ → ι₁ → R} {z : ℕ → ι₂ → R}
    (htraj : IsCoupledDiscreteTrajectory A B C D q z) (n : ℕ) :
    q (n + 1) = A *ᵥ q n +
      (∑ k ∈ Finset.Icc 1 n, lagKernel B C D k *ᵥ q (n - k)) + (B * D ^ n) *ᵥ z 0 := by
  have hq := ((isCoupledDiscreteTrajectory_def A B C D q z).mp htraj n).1
  rw [hq, hiddenState_explicit htraj n, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_sum]
  have hreindex : ∑ j ∈ Finset.range n, B *ᵥ ((D ^ (n - 1 - j)) *ᵥ (C *ᵥ q j)) =
      ∑ k ∈ Finset.Icc 1 n, lagKernel B C D k *ᵥ q (n - k) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h_eq
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      refine ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : n - (n - j) = j := by omega
      have hexp : n - j - 1 = n - 1 - j := by omega
      rw [hsub, lagKernel_def, hexp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hreindex]
  abel

end DiscreteElimination

section LagKernelSeries

/-- Finite geometric partial-sum formula for the discrete lag kernel `K_k = B D^{k-1} C`. -/
theorem sum_lagKernel_range {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) {D : Matrix ι₂ ι₂ R}
    (hD : IsUnit ((1 : Matrix ι₂ ι₂ R) - D)) (N : ℕ) :
    ∑ k ∈ Finset.range N, lagKernel B C D (k + 1) =
      resolventMoment B C D 0 - B * D ^ N * (1 - D)⁻¹ * C := by
  have hdet : IsUnit ((1 - D).det) := (Matrix.isUnit_iff_isUnit_det (1 - D)).mp hD
  have hgeom : (∑ k ∈ Finset.range N, D ^ k) * (1 - D) = 1 - D ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel
  have hsumD : ∑ k ∈ Finset.range N, D ^ k = (1 - D ^ N) * (1 - D)⁻¹ := by
    calc ∑ k ∈ Finset.range N, D ^ k
        = (∑ k ∈ Finset.range N, D ^ k) * ((1 - D) * (1 - D)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (1 - D) hdet, Matrix.mul_one]
      _ = ((∑ k ∈ Finset.range N, D ^ k) * (1 - D)) * (1 - D)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (1 - D ^ N) * (1 - D)⁻¹ := by rw [hgeom]
  calc ∑ k ∈ Finset.range N, lagKernel B C D (k + 1)
      = ∑ k ∈ Finset.range N, B * D ^ k * C :=
        Finset.sum_congr rfl fun k _ ↦ lagKernel_succ B C D k
    _ = B * (∑ k ∈ Finset.range N, D ^ k) * C := by rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = B * ((1 - D ^ N) * (1 - D)⁻¹) * C := by rw [hsumD]
    _ = resolventMoment B C D 0 - B * D ^ N * (1 - D)⁻¹ * C := by
        rw [resolventMoment_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]

private lemma tendsto_finset_sum' {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For Schur-stable `D`, the cumulative sum of the matrix lag kernels converges to the zeroth
resolvent moment `𝒩_0 = B (I - D)⁻¹ C`. -/
theorem tendsto_sum_lagKernel_eq_resolventMoment_zero {ι₁ ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂]
    (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) {D : Matrix ι₂ ι₂ ℝ}
    (hD_stab : D.IsSchurStable) (hD_unit : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, lagKernel B C D (k + 1))
      atTop (𝓝 (resolventMoment B C D 0)) := by
  have hpow : Tendsto (fun N : ℕ ↦ D ^ N) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hD_stab
  have hBD : Tendsto (fun N : ℕ ↦ B * D ^ N) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    simpa using tendsto_finset_sum' (β := ℝ) Finset.univ (a := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
      simpa using Tendsto.const_mul (B i k) ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hpow) k)) j)
  have hrem : Tendsto (fun N : ℕ ↦ B * D ^ N * (1 - D)⁻¹ * C) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [Matrix.zero_apply]
    have hrew : (fun N : ℕ ↦ (B * D ^ N * (1 - D)⁻¹ * C) i j) =
        fun N : ℕ ↦ ∑ k, (B * D ^ N) i k * ((1 - D)⁻¹ * C) k j := by
      ext N; rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [hrew]
    simpa using tendsto_finset_sum' (β := ℝ) Finset.univ (a := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
      simpa using Tendsto.mul_const (((1 - D)⁻¹ * C) k j)
        ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hBD) i)) k)
  have hsub : Tendsto (fun N : ℕ ↦ resolventMoment B C D 0 - B * D ^ N * (1 - D)⁻¹ * C)
      atTop (𝓝 (resolventMoment B C D 0 - 0)) :=
    (tendsto_const_nhds (x := resolventMoment B C D 0)).sub hrem
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ (sum_lagKernel_range B C hD_unit N).symm

end LagKernelSeries

section SchurResolventTheorem

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- **Theorem 1 (Schur--resolvent determinant factorization, ring form)**: whenever `ζ I_m - D` is
invertible, `det(ζ I_{d+m} - J) = det(ζ I_m - D) det Φ(ζ)`. -/
theorem schurResolvent_det_factorization {R : Type*} [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    {ζ : R} (hζ : IsUnit (ζ • (1 : Matrix ι₂ ι₂ R) - D)) :
    (ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) - blockJacobian A B C D).det =
      (ζ • (1 : Matrix ι₂ ι₂ R) - D).det * (schurResolvent A B C D ζ).det := by
  have hblocks :
      ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) - blockJacobian A B C D =
        Matrix.fromBlocks (ζ • (1 : Matrix ι₁ ι₁ R) - A) (-B) (-C)
          (ζ • (1 : Matrix ι₂ ι₂ R) - D) := by
    ext i j
    cases i <;> cases j <;> simp [blockJacobian_def, Matrix.one_apply]
  have : Invertible (ζ • (1 : Matrix ι₂ ι₂ R) - D) := hζ.invertible
  rw [hblocks, Matrix.det_fromBlocks₂₂]
  congr 2
  rw [schurResolvent_def, Matrix.invOf_eq_nonsing_inv]
  simp [Matrix.neg_mul, Matrix.mul_neg]

/-- **Theorem 1 (Schur--resolvent determinant factorization, field spectrum form)**: for every
`ζ ∉ spec(D)`, `det(ζ I_{d+m} - J) = det(ζ I_m - D) det Φ(ζ)`. -/
theorem schurResolvent_det_factorization_of_not_mem_spectrum {𝕂 : Type*} [Field 𝕂]
    (A : Matrix ι₁ ι₁ 𝕂) (B : Matrix ι₁ ι₂ 𝕂) (C : Matrix ι₂ ι₁ 𝕂) (D : Matrix ι₂ ι₂ 𝕂)
    {ζ : 𝕂} (hζ : ζ ∉ spectrum 𝕂 D) :
    (ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕂) - blockJacobian A B C D).det =
      (ζ • (1 : Matrix ι₂ ι₂ 𝕂) - D).det * (schurResolvent A B C D ζ).det := by
  have hunit : IsUnit (ζ • (1 : Matrix ι₂ ι₂ 𝕂) - D) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hζ
    exact hζ
  exact schurResolvent_det_factorization A B C D hunit

/-- Complex spectral specialization of Theorem 1 for real state-space blocks `(A, B, C, D)` and
complex spectral parameter `ζ ∉ spec_ℂ(D)`. -/
theorem schurResolvent_det_factorization_real_complex
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) (D : Matrix ι₂ ι₂ ℝ)
    {ζ : ℂ} (hζ : ζ ∉ spectrum ℂ (D.map Complex.ofRealHom)) :
    (ζ • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) -
        (blockJacobian A B C D).map Complex.ofRealHom).det =
      (ζ • (1 : Matrix ι₂ ι₂ ℂ) - D.map Complex.ofRealHom).det *
        (schurResolvent (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) ζ).det := by
  rw [blockJacobian_map]
  exact schurResolvent_det_factorization_of_not_mem_spectrum
    (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
    (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) hζ

/-- **Theorem 1 (Stationary unit-multiplier criterion)**: when `1 ∉ spec(D)`, `J` has a
stationary unit multiplier `1 ∈ spec(J)` if and only if `det(I_d - A - 𝒩_0) = 0`. -/
theorem stationary_unit_multiplier_iff {𝕂 : Type*} [Field 𝕂]
    (A : Matrix ι₁ ι₁ 𝕂) (B : Matrix ι₁ ι₂ 𝕂) (C : Matrix ι₂ ι₁ 𝕂) (D : Matrix ι₂ ι₂ 𝕂)
    (hD : (1 : 𝕂) ∉ spectrum 𝕂 D) :
    (1 : 𝕂) ∈ spectrum 𝕂 (blockJacobian A B C D) ↔
      (1 - A - resolventMoment B C D 0).det = 0 := by
  have hunitD : IsUnit ((1 : Matrix ι₂ ι₂ 𝕂) - D) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, not_not] at hD
    exact hD
  have hdetD : ((1 : Matrix ι₂ ι₂ 𝕂) - D).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (1 - D)).mp hunitD).ne_zero
  have hfac := schurResolvent_det_factorization_of_not_mem_spectrum A B C D hD
  simp only [one_smul, schurResolvent_one] at hfac
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hfac,
    mul_eq_zero, or_iff_right hdetD]

/-- Schur stability of the hidden block `D` implies `1 ∉ spec_ℂ(D)`. -/
theorem one_not_mem_spectrum_complex_of_isSchurStable {D : Matrix ι₂ ι₂ ℝ}
    (hD : D.IsSchurStable) :
    (1 : ℂ) ∉ spectrum ℂ (D.map Complex.ofRealHom) := by
  intro h1
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hD 1 h1
  norm_num at hlt

/-- Schur stability of the hidden block `D` implies `1 ∉ spec_ℝ(D)` and invertibility of `I - D`. -/
theorem isUnit_one_sub_of_isSchurStable {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSchurStable) :
    IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D) := by
  have h1C : (1 : ℂ) ∉ spectrum ℂ (D.map Complex.ofRealHom) :=
    one_not_mem_spectrum_complex_of_isSchurStable hD
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, not_not] at h1C
  have hdetC : ((1 : Matrix ι₂ ι₂ ℂ) - D.map Complex.ofRealHom).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp h1C).ne_zero
  have hmap : Complex.ofRealHom.mapMatrix ((1 : Matrix ι₂ ι₂ ℝ) - D) =
      (1 : Matrix ι₂ ι₂ ℂ) - D.map Complex.ofRealHom := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdetR
  apply hdetC
  rw [← hmap, ← RingHom.map_det, hdetR, map_zero]

/-- Stationary unit-multiplier criterion for real state-space systems with Schur-stable hidden
block `D`: `1 ∈ spec_ℂ(J) ↔ det(I_d - A - 𝒩_0) = 0`. -/
theorem stationary_unit_multiplier_complex_iff_of_isSchurStable
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) {D : Matrix ι₂ ι₂ ℝ}
    (hD : D.IsSchurStable) :
    (1 : ℂ) ∈ spectrum ℂ ((blockJacobian A B C D).map Complex.ofRealHom) ↔
      (1 - A - resolventMoment B C D 0).det = 0 := by
  rw [blockJacobian_map,
    stationary_unit_multiplier_iff _ _ _ _ (one_not_mem_spectrum_complex_of_isSchurStable hD)]
  have hunitD : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D) := isUnit_one_sub_of_isSchurStable hD
  have hmap :
      Complex.ofRealHom.mapMatrix ((1 : Matrix ι₁ ι₁ ℝ) - A - resolventMoment B C D 0) =
        1 - A.map Complex.ofRealHom -
          resolventMoment (B.map Complex.ofRealHom) (C.map Complex.ofRealHom)
            (D.map Complex.ofRealHom) 0 := by
    change ((1 : Matrix ι₁ ι₁ ℝ) - A - resolventMoment B C D 0).map Complex.ofRealHom = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _),
      resolventMoment_map_of_isUnit Complex.ofRealHom B C D hunitD 0]
  rw [← hmap, ← RingHom.map_det, map_eq_zero]

/-- Stationary unit-multiplier criterion over `ℝ` for systems with Schur-stable hidden block `D`. -/
theorem stationary_unit_multiplier_iff_of_isSchurStable
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) {D : Matrix ι₂ ι₂ ℝ}
    (hD : D.IsSchurStable) :
    (1 : ℝ) ∈ spectrum ℝ (blockJacobian A B C D) ↔
      (1 - A - resolventMoment B C D 0).det = 0 := by
  refine stationary_unit_multiplier_iff A B C D ?_
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, not_not]
  exact isUnit_one_sub_of_isSchurStable hD

end SchurResolventTheorem

section SlowModePerturbation

private lemma inv_third_order_algebra {R M : Type*} [CommRing R] [Ring M] [Module R M]
    [IsScalarTower R M M] [SMulCommClass R M M]
    (X Xinv Y Yinv : M) (Δρ : R)
    (hY_eq : Y = X + Δρ • (1 : M))
    (hXX : X * Xinv = 1) (hYY : Y * Yinv = 1) (hYY' : Yinv * Y = 1) :
    Yinv = Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) - (Δρ ^ 3) • (Yinv * Xinv ^ 3) := by
  have h1 : Y * Xinv = 1 + Δρ • Xinv := by
    rw [hY_eq, add_mul, hXX, smul_mul_assoc, one_mul]
  have h2 : Y * (Xinv ^ 2) = Xinv + Δρ • (Xinv ^ 2) := by
    calc
      Y * (Xinv ^ 2) = (Y * Xinv) * Xinv := by rw [sq, mul_assoc]
      _ = (1 + Δρ • Xinv) * Xinv := by rw [h1]
      _ = Xinv + Δρ • (Xinv ^ 2) := by rw [add_mul, one_mul, smul_mul_assoc, sq]
  have h3 : Y * (Xinv ^ 3) = Xinv ^ 2 + Δρ • (Xinv ^ 3) := by
    calc
      Y * (Xinv ^ 3) = (Y * (Xinv ^ 2)) * Xinv := by rw [pow_succ, mul_assoc]
      _ = (Xinv + Δρ • (Xinv ^ 2)) * Xinv := by rw [h2]
      _ = Xinv ^ 2 + Δρ • (Xinv ^ 3) := by rw [add_mul, ← sq, smul_mul_assoc, ← pow_succ]
  have h4 : Y * (Yinv * Xinv ^ 3) = Xinv ^ 3 := by
    rw [← mul_assoc, hYY, one_mul]
  have hmul :
      Y * (Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) - (Δρ ^ 3) • (Yinv * Xinv ^ 3)) = 1 := by
    rw [mul_sub, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      h1, h2, h3, h4]
    module
  calc
    Yinv = (Yinv * Y) * Yinv := by rw [hYY', one_mul]
    _ = Yinv * 1 := by rw [mul_assoc, hYY]
    _ = Yinv * (Y * (Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) -
          (Δρ ^ 3) • (Yinv * Xinv ^ 3))) := by rw [hmul]
    _ = Xinv - Δρ • (Xinv ^ 2) + (Δρ ^ 2) • (Xinv ^ 3) - (Δρ ^ 3) • (Yinv * Xinv ^ 3) := by
        rw [← mul_assoc, hYY', one_mul]

/-- Exact third-order resolvent expansion around `ζ = 1 + Δρ` over any commutative ring `R`. -/
theorem schurResolvent_one_add_exact {ι₁ ι₂ R : Type*} [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    {Δρ : R} (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ R) - D))
    (hD₁ : IsUnit ((1 + Δρ) • (1 : Matrix ι₂ ι₂ R) - D)) :
    schurResolvent A B C D (1 + Δρ) =
      (1 - A - resolventMoment B C D 0)
      + Δρ • slowModeResolventOperator B C D
      - (Δρ ^ 2) • resolventMoment B C D 2
      + (Δρ ^ 3) • (B * ((1 + Δρ) • (1 : Matrix ι₂ ι₂ R) - D)⁻¹ * ((1 - D)⁻¹ ^ 3) * C) := by
  set X : Matrix ι₂ ι₂ R := (1 : Matrix ι₂ ι₂ R) - D
  set Y : Matrix ι₂ ι₂ R := (1 + Δρ) • (1 : Matrix ι₂ ι₂ R) - D
  have hY_eq : Y = X + Δρ • (1 : Matrix ι₂ ι₂ R) := by
    dsimp [X, Y]
    rw [add_smul, one_smul, sub_add_eq_add_sub]
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hD₀
  have hdetY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hD₁
  have hinv_exp :=
    inv_third_order_algebra X X⁻¹ Y Y⁻¹ Δρ hY_eq
      (Matrix.mul_nonsing_inv X hdetX) (Matrix.mul_nonsing_inv Y hdetY)
      (Matrix.nonsing_inv_mul Y hdetY)
  rw [schurResolvent_def, add_smul, one_smul, resolventMoment_zero, slowModeResolventOperator_def,
    resolventMoment_def, resolventMoment_def]
  change (1 : Matrix ι₁ ι₁ R) + Δρ • 1 - A - B * Y⁻¹ * C =
    (1 - A - B * X⁻¹ * C) + Δρ • (1 + B * (X⁻¹ ^ 2) * C) -
      (Δρ ^ 2) • (B * (X⁻¹ ^ 3) * C) + (Δρ ^ 3) • (B * Y⁻¹ * (X⁻¹ ^ 3) * C)
  conv_lhs => rw [hinv_exp]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma eq_zero_of_smul_isBigO_pow_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} (h : (fun δ : ℝ ↦ δ • c) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2)) : c = 0 := by
  by_contra hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rcases h.bound with ⟨C, hC⟩
  rcases Metric.eventually_nhds_iff.mp hC with ⟨ε, hε, hball⟩
  set δ : ℝ := min (ε / 2) (‖c‖ / (2 * (|C| + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos hc_pos (by positivity))
  have hδ_lt : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hbound := hball hδ_lt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg δ), sq, ← mul_assoc, mul_comm C δ, mul_assoc] at hbound
  have hle : ‖c‖ ≤ C * δ := le_of_mul_le_mul_left hbound hδ_pos
  have hCδ : C * δ ≤ |C| * (‖c‖ / (2 * (|C| + 1))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hδ_pos.le).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))
  have hlt : |C| * (‖c‖ / (2 * (|C| + 1))) < ‖c‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg C]
  linarith

private lemma eq_zero_of_mul_isBigO_pow_three {c : ℝ}
    (h : (fun δ : ℝ ↦ δ ^ 2 * c) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3)) : c = 0 := by
  by_contra hc
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rcases h.bound with ⟨C, hC⟩
  rcases Metric.eventually_nhds_iff.mp hC with ⟨ε, hε, hball⟩
  set δ : ℝ := min (ε / 2) (|c| / (2 * (|C| + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos hc_pos (by positivity))
  have hδ_lt : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hbound := hball hδ_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hδ_pos,
    abs_of_pos (pow_pos hδ_pos 3)] at hbound
  have hbound' : δ ^ 2 * |c| ≤ δ ^ 2 * (C * δ) := by
    calc δ ^ 2 * |c| ≤ C * δ ^ 3 := hbound
      _ = δ ^ 2 * (C * δ) := by ring
  have hle : |c| ≤ C * δ := le_of_mul_le_mul_left hbound' (sq_pos_of_pos hδ_pos)
  have hCδ : C * δ ≤ |C| * (|c| / (2 * (|C| + 1))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hδ_pos.le).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))
  have hlt : |C| * (|c| / (2 * (|C| + 1))) < |c| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg C]
  linarith

private lemma isBigO_mulVec_const_left {ι₁ α : Type*} [Fintype ι₁] {l : Filter α}
    (M : Matrix ι₁ ι₁ ℝ) {f : α → ι₁ → ℝ} {g : α → ℝ} (hf : f =O[l] g) :
    (fun x ↦ M *ᵥ f x) =O[l] g := by
  let L : (ι₁ → ℝ) →L[ℝ] (ι₁ → ℝ) := (Matrix.mulVecLin M).toContinuousLinearMap
  rcases hf.bound with ⟨C, hC⟩
  rw [isBigO_iff]
  refine ⟨‖L‖ * C, hC.mono fun x hx ↦ ?_⟩
  calc
    ‖M *ᵥ f x‖ = ‖L (f x)‖ := rfl
    _ ≤ ‖L‖ * ‖f x‖ := L.le_opNorm (f x)
    _ ≤ ‖L‖ * (C * ‖g x‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg L)
    _ = (‖L‖ * C) * ‖g x‖ := by ring

private lemma isBigO_dotProduct_const_left {ι₁ α : Type*} [Fintype ι₁] {l : Filter α}
    (u : ι₁ → ℝ) {f : α → ι₁ → ℝ} {g : α → ℝ} (hf : f =O[l] g) :
    (fun x ↦ u ⬝ᵥ f x) =O[l] g := by
  let L : (ι₁ → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun v ↦ u ⬝ᵥ v
       map_add' := fun v w ↦ dotProduct_add u v w
       map_smul' := fun c v ↦ dotProduct_smul c u v } : (ι₁ → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  rcases hf.bound with ⟨C, hC⟩
  rw [isBigO_iff]
  refine ⟨‖L‖ * C, hC.mono fun x hx ↦ ?_⟩
  calc
    ‖u ⬝ᵥ f x‖ = ‖L (f x)‖ := rfl
    _ ≤ ‖L‖ * ‖f x‖ := L.le_opNorm (f x)
    _ ≤ ‖L‖ * (C * ‖g x‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg L)
    _ = (‖L‖ * C) * ‖g x‖ := by ring

section PerturbationTheorems

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Scalar isotropic perturbation `E = I_d` satisfies the slow-mode alignment conditions when
`ℓ · r = 1`. -/
theorem slowModePerturbation_of_one {r l : ι₁ → ℝ} (hlr : l ⬝ᵥ r = 1) :
    l ⬝ᵥ ((1 : Matrix ι₁ ι₁ ℝ) *ᵥ r) = 1 ∧
      slowModeComplementProj r l *ᵥ ((1 : Matrix ι₁ ι₁ ℝ) *ᵥ r) = 0 ∧
      ∀ w : ι₁ → ℝ, l ⬝ᵥ ((1 : Matrix ι₁ ι₁ ℝ) *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hlr
  · simpa using slowModeComplementProj_mulVec_right_of_dotProduct_eq_one hlr
  · intro w
    simpa using dotProduct_left_slowModeComplementProj_mulVec_of_dotProduct_eq_one hlr w

/-- Rank-one slow-aligned perturbation `E = r ℓᵀ` satisfies the slow-mode alignment conditions
when `ℓ · r = 1`. -/
theorem slowModePerturbation_of_vecMulVec {r l : ι₁ → ℝ} (hlr : l ⬝ᵥ r = 1) :
    l ⬝ᵥ (Matrix.vecMulVec r l *ᵥ r) = 1 ∧
      slowModeComplementProj r l *ᵥ (Matrix.vecMulVec r l *ᵥ r) = 0 ∧
      ∀ w : ι₁ → ℝ, l ⬝ᵥ (Matrix.vecMulVec r l *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0 := by
  have hmul : ∀ u : ι₁ → ℝ, Matrix.vecMulVec r l *ᵥ u = (l ⬝ᵥ u) • r := by
    intro u
    ext i
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul, hlr, one_smul, hlr]
  · rw [hmul, hlr, one_smul]
    exact slowModeComplementProj_mulVec_right_of_dotProduct_eq_one hlr
  · intro w
    rw [hmul, dotProduct_left_slowModeComplementProj_mulVec_of_dotProduct_eq_one hlr, zero_smul,
      dotProduct_zero]

private lemma isBigO_pow_two_one : (fun δ : ℝ ↦ δ ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, one_mul]
  exact mul_le_of_le_one_left (abs_nonneg δ) hδ.le

private lemma isBigO_pow_three_two : (fun δ : ℝ ↦ δ ^ 3) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ, one_mul]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg δ) 2) hδ.le

private lemma isBigO_pow_three_one : (fun δ : ℝ ↦ δ ^ 3) =O[𝓝 0] (fun δ : ℝ ↦ δ) :=
  isBigO_pow_three_two.trans isBigO_pow_two_one

omit [Fintype ι₁] [DecidableEq ι₁] in
private lemma remOp_entry_isBigO_one
    (B₀ : Matrix ι₁ ι₂ ℝ) (C₀ : Matrix ι₂ ι₁ ℝ) (D₀ : Matrix ι₂ ι₂ ℝ)
    {Y : ℝ → Matrix ι₂ ι₂ ℝ}
    (hY : ∀ a b : ι₂, (fun δ : ℝ ↦ (Y δ)⁻¹ a b) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (i j : ι₁) :
    (fun δ : ℝ ↦ ((B₀ * (Y δ)⁻¹ * ((1 - D₀)⁻¹ ^ 3) * C₀ : Matrix ι₁ ι₁ ℝ) i j)) =O[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  let Mright : Matrix ι₂ ι₁ ℝ := ((1 - D₀)⁻¹ ^ 3) * C₀
  have hfun : (fun δ : ℝ ↦ ((B₀ * (Y δ)⁻¹ * ((1 - D₀)⁻¹ ^ 3) * C₀ : Matrix ι₁ ι₁ ℝ) i j)) =
      fun δ : ℝ ↦ ∑ a : ι₂, ∑ b : ι₂, B₀ i a * (Y δ)⁻¹ a b * Mright b j := by
    ext δ
    have hass : B₀ * (Y δ)⁻¹ * ((1 - D₀)⁻¹ ^ 3) * C₀ = B₀ * (Y δ)⁻¹ * Mright := by
      simp [Mright, Matrix.mul_assoc]
    rw [hass]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfun]
  refine IsBigO.fun_sum fun a _ ↦ IsBigO.fun_sum fun b _ ↦ ?_
  simpa using (((tendsto_const_nhds.isBigO_one ℝ).mul (hY a b)).mul
    (tendsto_const_nhds.isBigO_one ℝ))

private lemma resolvent_one_add_nhds_inv_isBigO
    (D₀ : Matrix ι₂ ι₂ ℝ) (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    {Δρ : ℝ → ℝ} (hΔρ : Tendsto Δρ (𝓝 0) (𝓝 0)) :
    (∀ᶠ δ in 𝓝 (0 : ℝ), IsUnit ((1 + Δρ δ) • (1 : Matrix ι₂ ι₂ ℝ) - D₀)) ∧
      ∀ a b : ι₂,
        (fun δ : ℝ ↦ ((1 + Δρ δ) • (1 : Matrix ι₂ ι₂ ℝ) - D₀)⁻¹ a b) =O[𝓝 0]
          (fun _ : ℝ ↦ (1 : ℝ)) := by
  let Y : ℝ → Matrix ι₂ ι₂ ℝ := fun δ ↦ (1 + Δρ δ) • (1 : Matrix ι₂ ι₂ ℝ) - D₀
  have hY_tendsto : Tendsto Y (𝓝 0) (𝓝 ((1 : Matrix ι₂ ι₂ ℝ) - D₀)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (1 + Δρ δ) • (1 : Matrix ι₂ ι₂ ℝ)) (𝓝 0)
        (𝓝 ((1 + (0 : ℝ)) • (1 : Matrix ι₂ ι₂ ℝ))) :=
      (tendsto_const_nhds.add hΔρ).smul tendsto_const_nhds
    simpa [Y] using h1.sub tendsto_const_nhds
  have hdet_tendsto : Tendsto (fun δ : ℝ ↦ (Y δ).det) (𝓝 0)
      (𝓝 ((1 : Matrix ι₂ ι₂ ℝ) - D₀).det) := by
    simp only [Matrix.det_apply]
    refine tendsto_finset_sum' Finset.univ fun σ _ ↦ Tendsto.const_smul
      (tendsto_finset_prod' Finset.univ fun i _ ↦
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hY_tendsto (σ i)) i)) (Equiv.Perm.sign σ)
  have hdet₀ : ((1 : Matrix ι₂ ι₂ ℝ) - D₀).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (1 - D₀)).mp hD₀).ne_zero
  refine ⟨?_, fun a b ↦ ?_⟩
  · filter_upwards [hdet_tendsto.eventually_ne hdet₀] with δ hδ
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hδ
  · have hadj_tendsto : Tendsto (fun δ : ℝ ↦ (Y δ).adjugate) (𝓝 0)
        (𝓝 ((1 : Matrix ι₂ ι₂ ℝ) - D₀).adjugate) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine tendsto_finset_sum' Finset.univ fun σ _ ↦
        Tendsto.const_smul (tendsto_finset_prod' Finset.univ fun k _ ↦ ?_) (Equiv.Perm.sign σ)
      by_cases hk : σ k = j
      · simp [Matrix.updateRow_apply, hk]
      · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
        exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hY_tendsto (σ k)) k)
    have hinv_tendsto : Tendsto (fun δ : ℝ ↦ (Y δ)⁻¹ a b) (𝓝 0)
        (𝓝 (((1 : Matrix ι₂ ι₂ ℝ) - D₀)⁻¹ a b)) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
      exact (hdet_tendsto.inv₀ hdet₀).mul
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hadj_tendsto a) b)
    exact hinv_tendsto.isBigO_one ℝ

private lemma slowModeMultiplier_asymptotic_expansion_of_expansion
    {A₀ E : Matrix ι₁ ι₁ ℝ} {B₀ : Matrix ι₁ ι₂ ℝ} {C₀ : Matrix ι₂ ι₁ ℝ} {D₀ : Matrix ι₂ ι₂ ℝ}
    {r l : ι₁ → ℝ} {G : Matrix ι₁ ι₁ ℝ} {ρ : ℝ → ℝ} {v : ℝ → ι₁ → ℝ}
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (hr₀ : (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ r = 0)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hlr : l ⬝ᵥ r = 1)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l)
    (hlEr : l ⬝ᵥ (E *ᵥ r) = 1)
    (hQEr : slowModeComplementProj r l *ᵥ (E *ᵥ r) = 0)
    (hlEQ : ∀ w : ι₁ → ℝ, l ⬝ᵥ (E *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0)
    (hbranch : ∀ᶠ δ in 𝓝 (0 : ℝ),
      schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) *ᵥ v δ = 0)
    (hnorm : ∀ᶠ δ in 𝓝 (0 : ℝ), l ⬝ᵥ v δ = 1)
    (hρ_exp : ∃ ρ₁ ρ₂ : ℝ,
      (fun δ : ℝ ↦ ρ δ - (1 + ρ₁ * δ + ρ₂ * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3))
    (hv_exp : ∃ v₁ : ι₁ → ℝ,
      (fun δ : ℝ ↦ v δ - (r + δ • v₁)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 2)) :
    (fun δ : ℝ ↦ ρ δ - (1 + δ / slowModeGamma B₀ C₀ D₀ r l +
      ((l ⬝ᵥ ((resolventMoment B₀ C₀ D₀ 2 +
        slowModeResolventOperator B₀ C₀ D₀ * G * slowModeComplementProj r l *
          slowModeResolventOperator B₀ C₀ D₀) *ᵥ r)) /
        slowModeGamma B₀ C₀ D₀ r l ^ 3) * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  rcases hρ_exp with ⟨ρ₁, ρ₂, hRρ⟩
  rcases hv_exp with ⟨v₁, hRv⟩
  set M₀ : Matrix ι₁ ι₁ ℝ := 1 - A₀ - resolventMoment B₀ C₀ D₀ 0
  set H : Matrix ι₁ ι₁ ℝ := slowModeResolventOperator B₀ C₀ D₀
  set Q : Matrix ι₁ ι₁ ℝ := slowModeComplementProj r l
  set 𝒩₂ : Matrix ι₁ ι₁ ℝ := resolventMoment B₀ C₀ D₀ 2
  set γ : ℝ := slowModeGamma B₀ C₀ D₀ r l
  set Rρ : ℝ → ℝ := fun δ ↦ ρ δ - (1 + ρ₁ * δ + ρ₂ * δ ^ 2)
  set Rv : ℝ → ι₁ → ℝ := fun δ ↦ v δ - (r + δ • v₁)
  set Δρ : ℝ → ℝ := fun δ ↦ ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ
  have hρ_eq : ∀ δ, ρ δ = 1 + Δρ δ := fun δ ↦ by dsimp [Δρ, Rρ]; ring
  have hv_eq : ∀ δ, v δ = r + δ • v₁ + Rv δ := fun δ ↦ by dsimp [Rv]; abel
  have h_id_O1 : (fun δ : ℝ ↦ δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) := isBigO_refl _ _
  have h_sq_O2 : (fun δ : ℝ ↦ δ ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := isBigO_refl _ _
  have hΔρ_O1 : Δρ =O[𝓝 0] (fun δ : ℝ ↦ δ) :=
    ((h_id_O1.const_mul_left ρ₁).add
      ((h_sq_O2.const_mul_left ρ₂).trans isBigO_pow_two_one)).add (hRρ.trans isBigO_pow_three_one)
  have hΔρ_tendsto : Tendsto Δρ (𝓝 0) (𝓝 0) := by simpa using hΔρ_O1.trans_tendsto tendsto_id
  let Y : ℝ → Matrix ι₂ ι₂ ℝ := fun δ ↦ (1 + Δρ δ) • (1 : Matrix ι₂ ι₂ ℝ) - D₀
  have ⟨hY_unit, hY_inv_O1⟩ := resolvent_one_add_nhds_inv_isBigO D₀ hD₀ hΔρ_tendsto
  have hΔρ_sq : (fun δ : ℝ ↦ Δρ δ ^ 2) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
    simpa [sq] using hΔρ_O1.mul hΔρ_O1
  have hΔρ_cu : (fun δ : ℝ ↦ Δρ δ ^ 3) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
    simpa [pow_succ] using hΔρ_sq.mul hΔρ_O1
  have hO0_vec : ∀ x : ι₁ → ℝ, (fun _ : ℝ ↦ x) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    fun _ ↦ tendsto_const_nhds.isBigO_one ℝ
  have hδv1_O1 : (fun δ : ℝ ↦ δ • v₁) =O[𝓝 0] (fun δ : ℝ ↦ δ) := by
    simpa [mul_one] using h_id_O1.smul (hO0_vec v₁)
  have h_tail_vec : (fun δ : ℝ ↦ δ • v₁ + Rv δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) :=
    hδv1_O1.add (hRv.trans isBigO_pow_two_one)
  have hv_O0 : v =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hO0_vec r).add (h_tail_vec.trans (tendsto_id.isBigO_one ℝ))).congr'
      (Eventually.of_forall fun δ ↦ by rw [hv_eq δ, add_assoc]) EventuallyEq.rfl
  let RemOp : ℝ → Matrix ι₁ ι₁ ℝ := fun δ ↦ B₀ * (Y δ)⁻¹ * ((1 - D₀)⁻¹ ^ 3) * C₀
  have hRemOp_mulVec_O0 :
      (fun δ : ℝ ↦ RemOp δ *ᵥ v δ) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine isBigO_pi.2 fun i ↦ ?_
    have hfun : (fun δ : ℝ ↦ (RemOp δ *ᵥ v δ) i) =
        fun δ : ℝ ↦ ∑ j : ι₁, RemOp δ i j * v δ j := by ext δ; rfl
    rw [hfun]
    refine IsBigO.fun_sum fun j _ ↦ ?_
    simpa only [mul_one] using (remOp_entry_isBigO_one B₀ C₀ D₀ hY_inv_O1 i j).mul
      (isBigO_pi.1 hv_O0 j)
  have hPhi_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) =
        M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ := by
    filter_upwards [hY_unit] with δ hYδ
    rw [hρ_eq δ, schurResolvent_one_add_exact (A₀ + δ • E) B₀ C₀ D₀ hD₀ hYδ]
    have hsub : 1 - (A₀ + δ • E) - resolventMoment B₀ C₀ D₀ 0 = M₀ - δ • E := by
      dsimp [M₀]; abel
    rw [hsub]; dsimp [H, 𝒩₂, RemOp, Y]; abel
  have hR_O2 : (fun δ : ℝ ↦ ρ₂ * δ ^ 2 + Rρ δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) :=
    (h_sq_O2.const_mul_left ρ₂).add (hRρ.trans isBigO_pow_three_two)
  have h_order1_vec : M₀ *ᵥ v₁ + (ρ₁ • H - E) *ᵥ r = 0 := by
    apply eq_zero_of_smul_isBigO_pow_two
    have h_eq : ∀ᶠ δ in 𝓝 (0 : ℝ),
        δ • (M₀ *ᵥ v₁ + (ρ₁ • H - E) *ᵥ r) =
          -(M₀ *ᵥ Rv δ + (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ) +
            ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ r -
            ((Δρ δ ^ 2) • 𝒩₂) *ᵥ v δ + ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) := by
      filter_upwards [hbranch, hPhi_ev] with δ hb hΦ
      have h0 : (M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ) *ᵥ
          (r + δ • v₁ + Rv δ) = 0 := by rw [← hΦ, ← hv_eq δ]; exact hb
      have hexp :
          (M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ) *ᵥ
            (r + δ • v₁ + Rv δ) =
          δ • (M₀ *ᵥ v₁ + (ρ₁ • H - E) *ᵥ r) +
            (M₀ *ᵥ Rv δ + (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ) +
              ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ r -
              ((Δρ δ ^ 2) • 𝒩₂) *ᵥ v δ + ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) := by
        rw [hv_eq δ]
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.smul_mulVec, hr₀, zero_add]
        have hΔH : Δρ δ • (H *ᵥ r) =
            δ • (ρ₁ • (H *ᵥ r)) + (ρ₂ * δ ^ 2 + Rρ δ) • (H *ᵥ r) := by dsimp [Δρ]; module
        rw [hΔH]; module
      rw [hexp] at h0; exact eq_neg_of_add_eq_zero_left h0
    refine IsBigO.congr' (IsBigO.neg_left ?_) (h_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl
    have t1 : (fun δ : ℝ ↦ M₀ *ᵥ Rv δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) :=
      isBigO_mulVec_const_left M₀ hRv
    have t2 : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ)) =O[𝓝 0]
        (fun δ : ℝ ↦ δ ^ 2) := by
      have hheq : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ (δ • v₁ + Rv δ)) =
          fun δ : ℝ ↦ Δρ δ • (H *ᵥ (δ • v₁ + Rv δ)) - δ • (E *ᵥ (δ • v₁ + Rv δ)) := by
        ext δ; simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
      have t2a : (fun δ : ℝ ↦ Δρ δ • (H *ᵥ (δ • v₁ + Rv δ))) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
        simpa [sq] using hΔρ_O1.smul (isBigO_mulVec_const_left H h_tail_vec)
      have t2b : (fun δ : ℝ ↦ δ • (E *ᵥ (δ • v₁ + Rv δ))) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
        simpa [sq] using h_id_O1.smul (isBigO_mulVec_const_left E h_tail_vec)
      rw [hheq]; exact t2a.sub t2b
    have t3 : (fun δ : ℝ ↦ ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ r) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      simpa [Matrix.smul_mulVec] using hR_O2.smul (hO0_vec (H *ᵥ r))
    have t4 : (fun δ : ℝ ↦ ((Δρ δ ^ 2) • 𝒩₂) *ᵥ v δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      simpa [Matrix.smul_mulVec] using hΔρ_sq.smul (isBigO_mulVec_const_left 𝒩₂ hv_O0)
    have t5 : (fun δ : ℝ ↦ ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
      simpa [Matrix.smul_mulVec] using (hΔρ_cu.trans isBigO_pow_three_two).smul hRemOp_mulVec_O0
    exact (((t1.add t2).add t3).sub t4).add t5
  have hρ₁ : ρ₁ = 1 / γ := by
    have hdot := congrArg (fun u ↦ l ⬝ᵥ u) h_order1_vec
    simp only [dotProduct_add, dotProduct_zero, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, dotProduct_smul] at hdot
    have hlM : l ⬝ᵥ (M₀ *ᵥ v₁) = 0 := by rw [Matrix.dotProduct_mulVec, hl₀, zero_dotProduct]
    have hγ_eq : l ⬝ᵥ (H *ᵥ r) = γ := (slowModeGamma_def B₀ C₀ D₀ r l).symm
    rw [hlM, hlEr, zero_add, smul_eq_mul, hγ_eq] at hdot
    exact eq_div_of_mul_eq hγ (sub_eq_zero.mp hdot)
  have hlv₁ : l ⬝ᵥ v₁ = 0 := by
    apply eq_zero_of_smul_isBigO_pow_two
    have h_eq : ∀ᶠ δ in 𝓝 (0 : ℝ), δ • (l ⬝ᵥ v₁) = -(l ⬝ᵥ Rv δ) := by
      filter_upwards [hnorm] with δ hn
      have h1 : l ⬝ᵥ (r + δ • v₁ + Rv δ) = 1 := by rw [← hv_eq δ]; exact hn
      simp only [dotProduct_add, dotProduct_smul, hlr, smul_eq_mul] at h1
      rw [smul_eq_mul]; linarith
    exact IsBigO.congr' (isBigO_dotProduct_const_left l hRv).neg_left
      (h_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  have hv₁_eq : v₁ = -(1 / γ) • (G *ᵥ (Q *ᵥ (H *ᵥ r))) := by
    have hQv₁ : Q *ᵥ v₁ = v₁ := by
      rw [slowModeComplementProj_mulVec, hlv₁, zero_smul, sub_zero]
    have hEr_eq : E *ᵥ r = r := by
      have hQ0 := hQEr
      rw [slowModeComplementProj_mulVec, hlEr, one_smul, sub_eq_zero] at hQ0; exact hQ0
    have hγ_eq : l ⬝ᵥ (H *ᵥ r) = γ := (slowModeGamma_def B₀ C₀ D₀ r l).symm
    have hHr_eq : H *ᵥ r = γ • r + Q *ᵥ (H *ᵥ r) := by
      rw [slowModeComplementProj_mulVec, hγ_eq]; abel
    have hQHr : Q *ᵥ (H *ᵥ r) = Q *ᵥ (γ • r + Q *ᵥ (H *ᵥ r)) := by
      have hidem : Q *ᵥ (Q *ᵥ (H *ᵥ r)) = Q *ᵥ (H *ᵥ r) := by
        rw [Matrix.mulVec_mulVec, slowModeComplementProj_mul_self_of_dotProduct_eq_one hlr]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul,
        slowModeComplementProj_mulVec_right_of_dotProduct_eq_one hlr, smul_zero, zero_add, hidem]
    have hM₀v₁ : M₀ *ᵥ v₁ = -(1 / γ) • (Q *ᵥ (H *ᵥ r)) := by
      have h1 : M₀ *ᵥ v₁ = -((ρ₁ • H - E) *ᵥ r) := eq_neg_of_add_eq_zero_left h_order1_vec
      rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, hρ₁, hEr_eq, hHr_eq, smul_add,
        smul_smul, one_div_mul_cancel hγ, one_smul, add_sub_cancel_left, ← hQHr, neg_smul]
    conv_lhs => rw [← hQv₁, ← hGM, ← Matrix.mulVec_mulVec, hM₀v₁, Matrix.mulVec_smul]
  have hρ₂ : ρ₂ = (l ⬝ᵥ ((𝒩₂ + H * G * Q * H) *ᵥ r)) / γ ^ 3 := by
    have h_coeff2_zero :
        ρ₁ * (l ⬝ᵥ (H *ᵥ v₁)) - l ⬝ᵥ (E *ᵥ v₁) + ρ₂ * γ - ρ₁ ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r)) = 0 := by
      apply eq_zero_of_mul_isBigO_pow_three
      have h_eq : ∀ᶠ δ in 𝓝 (0 : ℝ),
          δ ^ 2 * (ρ₁ * (l ⬝ᵥ (H *ᵥ v₁)) - l ⬝ᵥ (E *ᵥ v₁) + ρ₂ * γ - ρ₁ ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) =
            -(l ⬝ᵥ ((Δρ δ • H - δ • E) *ᵥ Rv δ + (Rρ δ • H) *ᵥ r +
              ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ (δ • v₁) -
              ((Δρ δ ^ 2) • 𝒩₂) *ᵥ (δ • v₁ + Rv δ) -
              (((ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) • 𝒩₂) *ᵥ r +
              ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ)) := by
        filter_upwards [hbranch, hPhi_ev] with δ hb hΦ
        have hdot0 : l ⬝ᵥ (schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) *ᵥ v δ) = 0 := by
          rw [hb, dotProduct_zero]
        rw [hΦ, hv_eq δ] at hdot0
        have hlM_any : ∀ w : ι₁ → ℝ, l ⬝ᵥ (M₀ *ᵥ w) = 0 := fun w ↦ by
          rw [Matrix.dotProduct_mulVec, hl₀, zero_dotProduct]
        have hl_order1 : ρ₁ * γ - l ⬝ᵥ (E *ᵥ r) = 0 := by
          have := congrArg (fun u ↦ l ⬝ᵥ u) h_order1_vec
          have hγ_eq : l ⬝ᵥ (H *ᵥ r) = γ := (slowModeGamma_def B₀ C₀ D₀ r l).symm
          rw [dotProduct_add, hlM_any v₁, zero_add, dotProduct_zero, Matrix.sub_mulVec,
            dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hγ_eq] at this
          exact this
        have hΔ_expand : Δρ δ • H - δ • E = δ • (ρ₁ • H - E) + (ρ₂ * δ ^ 2 + Rρ δ) • H := by
          dsimp [Δρ]; module
        have hΔsq_expand : Δρ δ ^ 2 =
            (ρ₁ ^ 2) * δ ^ 2 + (ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ) := by
          dsimp [Δρ]; ring
        have h_all :
            l ⬝ᵥ ((M₀ + (Δρ δ • H - δ • E) - (Δρ δ ^ 2) • 𝒩₂ + (Δρ δ ^ 3) • RemOp δ) *ᵥ
              (r + δ • v₁ + Rv δ)) =
            δ ^ 2 * (ρ₁ * (l ⬝ᵥ (H *ᵥ v₁)) - l ⬝ᵥ (E *ᵥ v₁) + ρ₂ * γ -
              ρ₁ ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) +
            l ⬝ᵥ ((Δρ δ • H - δ • E) *ᵥ Rv δ + (Rρ δ • H) *ᵥ r +
              ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ (δ • v₁) -
              ((Δρ δ ^ 2) • 𝒩₂) *ᵥ (δ • v₁ + Rv δ) -
              (((ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) • 𝒩₂) *ᵥ r +
              ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) := by
          rw [hv_eq δ, hΔ_expand, hΔsq_expand]
          simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
            Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
            dotProduct_smul, hlM_any, smul_eq_mul]
          have hγ_eq : l ⬝ᵥ (H *ᵥ r) = γ := (slowModeGamma_def B₀ C₀ D₀ r l).symm
          rw [hγ_eq]
          linear_combination δ * hl_order1
        rw [h_all] at hdot0; exact eq_neg_of_add_eq_zero_left hdot0
      refine IsBigO.congr' (IsBigO.neg_left (isBigO_dotProduct_const_left l ?_))
        (h_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl
      have s1 : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ Rv δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
        have heq : (fun δ : ℝ ↦ (Δρ δ • H - δ • E) *ᵥ Rv δ) =
            fun δ : ℝ ↦ Δρ δ • (H *ᵥ Rv δ) - δ • (E *ᵥ Rv δ) := by
          ext δ; simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
        have s1a : (fun δ : ℝ ↦ Δρ δ • (H *ᵥ Rv δ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
          simpa [pow_succ'] using hΔρ_O1.smul (isBigO_mulVec_const_left H hRv)
        have s1b : (fun δ : ℝ ↦ δ • (E *ᵥ Rv δ)) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
          simpa [pow_succ'] using h_id_O1.smul (isBigO_mulVec_const_left E hRv)
        rw [heq]; exact s1a.sub s1b
      have s2a : (fun δ : ℝ ↦ (Rρ δ • H) *ᵥ r) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec] using hRρ.smul (hO0_vec (H *ᵥ r))
      have s2b : (fun δ : ℝ ↦ ((ρ₂ * δ ^ 2 + Rρ δ) • H) *ᵥ (δ • v₁)) =O[𝓝 0]
          (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec, pow_succ] using hR_O2.smul (isBigO_mulVec_const_left H hδv1_O1)
      have s3 : (fun δ : ℝ ↦ ((Δρ δ ^ 2) • 𝒩₂) *ᵥ (δ • v₁ + Rv δ)) =O[𝓝 0]
          (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec, pow_succ] using
          hΔρ_sq.smul (isBigO_mulVec_const_left 𝒩₂ h_tail_vec)
      have s4 : (fun δ : ℝ ↦
          (((ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) • 𝒩₂) *ᵥ r) =O[𝓝 0]
          (fun δ : ℝ ↦ δ ^ 3) := by
        have h_lin : (fun δ : ℝ ↦ 2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ) =O[𝓝 0] (fun δ : ℝ ↦ δ) :=
          ((h_id_O1.const_mul_left (2 * ρ₁)).add
            ((h_sq_O2.const_mul_left ρ₂).trans isBigO_pow_two_one)).add
            (hRρ.trans isBigO_pow_three_one)
        have hprod : (fun δ : ℝ ↦ (ρ₂ * δ ^ 2 + Rρ δ) * (2 * ρ₁ * δ + ρ₂ * δ ^ 2 + Rρ δ)) =O[𝓝 0]
            (fun δ : ℝ ↦ δ ^ 3) := by simpa [pow_succ] using hR_O2.mul h_lin
        simpa [Matrix.smul_mulVec] using hprod.smul (hO0_vec (𝒩₂ *ᵥ r))
      have s5 : (fun δ : ℝ ↦ ((Δρ δ ^ 3) • RemOp δ) *ᵥ v δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
        simpa [Matrix.smul_mulVec] using hΔρ_cu.smul hRemOp_mulVec_O0
      exact (((((s1.add s2a).add s2b).sub s3).sub s4).add s5)
    have hEv1 : l ⬝ᵥ (E *ᵥ v₁) = 0 := by
      have hQv₁ : Q *ᵥ v₁ = v₁ := by
        rw [slowModeComplementProj_mulVec, hlv₁, zero_smul, sub_zero]
      rw [← hQv₁]; exact hlEQ v₁
    have hHv1 : l ⬝ᵥ (H *ᵥ v₁) = -(1 / γ) * (l ⬝ᵥ ((H * G * Q * H) *ᵥ r)) := by
      rw [hv₁_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      congr 1; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hEv1, sub_zero, hHv1, hρ₁] at h_coeff2_zero
    apply eq_div_of_mul_eq (pow_ne_zero 3 hγ)
    have h_cleared : γ ^ 2 * ((1 / γ) * (-(1 / γ) * (l ⬝ᵥ ((H * G * Q * H) *ᵥ r))) +
        ρ₂ * γ - (1 / γ) ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) = 0 := by rw [h_coeff2_zero, mul_zero]
    have h_alg : γ ^ 2 * ((1 / γ) * (-(1 / γ) * (l ⬝ᵥ ((H * G * Q * H) *ᵥ r))) +
        ρ₂ * γ - (1 / γ) ^ 2 * (l ⬝ᵥ (𝒩₂ *ᵥ r))) =
        ρ₂ * γ ^ 3 - l ⬝ᵥ ((𝒩₂ + H * G * Q * H) *ᵥ r) := by
      rw [Matrix.add_mulVec, dotProduct_add]; field_simp [hγ]; ring
    rw [h_alg] at h_cleared; exact sub_eq_zero.mp h_cleared
  have h_eq : (fun δ : ℝ ↦ ρ δ - (1 + δ / γ +
      ((l ⬝ᵥ ((𝒩₂ + H * G * Q * H) *ᵥ r)) / γ ^ 3) * δ ^ 2)) = Rρ := by
    ext δ; dsimp [Rρ]; rw [hρ₁, hρ₂]; ring
  rw [h_eq]; exact hRρ

private lemma contDiffAt_schurResolvent_system
    (A₀ E : Matrix ι₁ ι₁ ℝ) (B₀ : Matrix ι₁ ι₂ ℝ) (C₀ : Matrix ι₂ ι₁ ℝ) (D₀ : Matrix ι₂ ι₂ ℝ)
    (r l : ι₁ → ℝ) (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀)) :
    ContDiffAt ℝ ⊤
      (fun p : ℝ × (ℝ × (ι₁ → ℝ)) ↦
        (schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 *ᵥ p.2.2, l ⬝ᵥ p.2.2 - 1))
      (0, (1, r)) := by
  let P := ℝ × (ℝ × (ι₁ → ℝ))
  let M : ℝ → Matrix ι₂ ι₂ ℝ := fun ρ ↦ ρ • (1 : Matrix ι₂ ι₂ ℝ) - D₀
  have hp1 : ContDiff ℝ ⊤ (fun p : P ↦ p.1) := contDiff_fst
  have hp21 : ContDiff ℝ ⊤ (fun p : P ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hp22 : ∀ j : ι₁, ContDiff ℝ ⊤ (fun p : P ↦ p.2.2 j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ ↦ ℝ) j).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hM_entry : ∀ a b : ι₂, ContDiff ℝ ⊤ (fun p : P ↦ M p.2.1 a b) := fun a b ↦ by
    have hfun : (fun p : P ↦ M p.2.1 a b) =
        fun p : P ↦ p.2.1 * (1 : Matrix ι₂ ι₂ ℝ) a b - D₀ a b := by ext p; simp [M]
    rw [hfun]; exact (hp21.mul contDiff_const).sub contDiff_const
  have hdet : ContDiff ℝ ⊤ (fun p : P ↦ (M p.2.1).det) := by
    have hfun : (fun p : P ↦ (M p.2.1).det) = fun p : P ↦ ∑ σ : Equiv.Perm ι₂,
        (Equiv.Perm.sign σ : ℝ) * ∏ k : ι₂, M p.2.1 (σ k) k := by
      ext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦ hM_entry (σ k) k)
  have hadj : ∀ a b : ι₂, ContDiff ℝ ⊤ (fun p : P ↦ (M p.2.1).adjugate a b) := fun a b ↦ by
    have hfun : (fun p : P ↦ (M p.2.1).adjugate a b) =
        fun p : P ↦ ∑ σ : Equiv.Perm ι₂, (Equiv.Perm.sign σ : ℝ) *
          ∏ k : ι₂, if σ k = b then Pi.single a (1 : ℝ) k else M p.2.1 (σ k) k := by
      ext p; simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      by_cases hk : σ k = b <;> simp [Matrix.updateRow_apply, hk]
    rw [hfun]
    refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦ ?_)
    by_cases hk : σ k = b
    · simp [hk, contDiff_const]
    · simp [hk, hM_entry (σ k) k]
  have hdet₀ : (M 1).det ≠ 0 := by
    have hM1 : M 1 = (1 : Matrix ι₂ ι₂ ℝ) - D₀ := by simp [M]
    rw [hM1]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hD₀).ne_zero
  have hinv : ∀ a b : ι₂, ContDiffAt ℝ ⊤ (fun p : P ↦ (M p.2.1)⁻¹ a b) (0, (1, r)) := fun a b ↦ by
    have hfun : (fun p : P ↦ (M p.2.1)⁻¹ a b) =
        fun p : P ↦ (M p.2.1).det⁻¹ * (M p.2.1).adjugate a b := by
      ext p; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hfun]
    exact ((contDiffAt_inv ℝ hdet₀).comp (0, (1, r)) hdet.contDiffAt).mul (hadj a b).contDiffAt
  have hΦ : ∀ i j : ι₁, ContDiffAt ℝ ⊤
      (fun p : P ↦ schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 i j) (0, (1, r)) := fun i j ↦ by
    have hfun :
        (fun p : P ↦ schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 i j) =
        fun p : P ↦ p.2.1 * (1 : Matrix ι₁ ι₁ ℝ) i j - (A₀ i j + p.1 * E i j) -
          ∑ a : ι₂, ∑ b : ι₂, B₀ i a * (M p.2.1)⁻¹ a b * C₀ b j := by
      ext p; simp only [schurResolvent_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, Matrix.mul_apply, M, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hfun]
    exact ((hp21.contDiffAt.mul contDiffAt_const).sub
      (contDiffAt_const.add (hp1.contDiffAt.mul contDiffAt_const))).sub
      (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
        (contDiffAt_const.mul (hinv a b)).mul contDiffAt_const)
  have h1 : ContDiffAt ℝ ⊤
      (fun p : P ↦ schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 *ᵥ p.2.2) (0, (1, r)) := by
    refine contDiffAt_pi.2 fun i ↦ ?_
    have hfun : (fun p : P ↦ (schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 *ᵥ p.2.2) i) =
        fun p : P ↦ ∑ j : ι₁, schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 i j * p.2.2 j := by
      ext p; simp [Matrix.mulVec, dotProduct]
    rw [hfun]; exact ContDiffAt.sum fun j _ ↦ (hΦ i j).mul (hp22 j).contDiffAt
  have h2 : ContDiffAt ℝ ⊤ (fun p : P ↦ l ⬝ᵥ p.2.2 - 1) (0, (1, r)) := by
    have hfun : (fun p : P ↦ l ⬝ᵥ p.2.2 - 1) =
        fun p : P ↦ (∑ i : ι₁, l i * p.2.2 i) - 1 := by ext p; simp [dotProduct]
    rw [hfun]
    exact (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hp22 i).contDiffAt).sub contDiffAt_const
  exact h1.prodMk h2

omit [Fintype ι₁] in
private lemma hasDerivAt_schurResolvent_at_one
    (A₀ : Matrix ι₁ ι₁ ℝ) (B₀ : Matrix ι₁ ι₂ ℝ) (C₀ : Matrix ι₂ ι₁ ℝ) (D₀ : Matrix ι₂ ι₂ ℝ)
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀)) (i j : ι₁) :
    HasDerivAt (fun ρ : ℝ ↦ schurResolvent A₀ B₀ C₀ D₀ ρ i j)
      (slowModeResolventOperator B₀ C₀ D₀ i j) 1 := by
  let M₀ : Matrix ι₁ ι₁ ℝ := 1 - A₀ - resolventMoment B₀ C₀ D₀ 0
  let H : Matrix ι₁ ι₁ ℝ := slowModeResolventOperator B₀ C₀ D₀
  let 𝒩₂ : Matrix ι₁ ι₁ ℝ := resolventMoment B₀ C₀ D₀ 2
  let Y : ℝ → Matrix ι₂ ι₂ ℝ := fun Δρ ↦ (1 + Δρ) • (1 : Matrix ι₂ ι₂ ℝ) - D₀
  have ⟨hY_unit, hY_inv_O1⟩ :=
    resolvent_one_add_nhds_inv_isBigO (Δρ := fun x : ℝ ↦ x) D₀ hD₀ tendsto_id
  let RemOp : ℝ → Matrix ι₁ ι₁ ℝ := fun Δρ ↦ B₀ * (Y Δρ)⁻¹ * ((1 - D₀)⁻¹ ^ 3) * C₀
  have hrem_O1 : (fun Δρ : ℝ ↦ RemOp Δρ i j) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    remOp_entry_isBigO_one B₀ C₀ D₀ hY_inv_O1 i j
  have hO2 : (fun Δρ : ℝ ↦ schurResolvent A₀ B₀ C₀ D₀ (1 + Δρ) i j - M₀ i j - Δρ * H i j) =O[𝓝 0]
      (fun Δρ : ℝ ↦ Δρ ^ 2) := by
    have hev : (fun Δρ : ℝ ↦ schurResolvent A₀ B₀ C₀ D₀ (1 + Δρ) i j - M₀ i j - Δρ * H i j) =ᶠ[𝓝 0]
        fun Δρ : ℝ ↦ -(Δρ ^ 2 * 𝒩₂ i j) + Δρ ^ 3 * RemOp Δρ i j := by
      filter_upwards [hY_unit] with Δρ hY
      have hmat : schurResolvent A₀ B₀ C₀ D₀ (1 + Δρ) i j =
          M₀ i j + Δρ * H i j - Δρ ^ 2 * 𝒩₂ i j + Δρ ^ 3 * RemOp Δρ i j :=
        congrArg (fun X : Matrix ι₁ ι₁ ℝ ↦ X i j) (schurResolvent_one_add_exact A₀ B₀ C₀ D₀ hD₀ hY)
      rw [hmat]; ring
    have h_sq : (fun Δρ : ℝ ↦ -(Δρ ^ 2 * 𝒩₂ i j)) =O[𝓝 0] (fun Δρ : ℝ ↦ Δρ ^ 2) := by
      simpa [mul_comm] using (isBigO_refl (fun Δρ : ℝ ↦ Δρ ^ 2) (𝓝 0)).const_mul_left (-(𝒩₂ i j))
    exact (h_sq.add (by simpa using isBigO_pow_three_two.mul hrem_O1)).congr'
      hev.symm EventuallyEq.rfl
  have h2o1 : (fun Δρ : ℝ ↦ Δρ ^ 2) =o[𝓝 0] (fun Δρ : ℝ ↦ Δρ) := by
    rw [isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds 0 hc] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
    exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
  have hlo : (fun Δρ : ℝ ↦ schurResolvent A₀ B₀ C₀ D₀ (1 + Δρ) i j - M₀ i j - Δρ * H i j) =o[𝓝 0]
      (fun Δρ : ℝ ↦ Δρ) := hO2.trans_isLittleO h2o1
  rw [hasDerivAt_iff_isLittleO]
  have ht : Tendsto (fun ρ : ℝ ↦ ρ - 1) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_id.sub tendsto_const_nhds : Tendsto (fun ρ : ℝ ↦ ρ - 1) (𝓝 1) (𝓝 (1 - 1)))
  refine (hlo.comp_tendsto ht).congr'
    (Eventually.of_forall fun ρ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [Function.comp_apply, add_sub_cancel, schurResolvent_one, M₀, H, smul_eq_mul]

private lemma hasFDerivAt_schurResolvent_snd
    (A₀ : Matrix ι₁ ι₁ ℝ) (B₀ : Matrix ι₁ ι₂ ℝ) (C₀ : Matrix ι₂ ι₁ ℝ) (D₀ : Matrix ι₂ ι₂ ℝ)
    (r l : ι₁ → ℝ) (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (L : (ℝ × (ι₁ → ℝ)) →L[ℝ] ((ι₁ → ℝ) × ℝ))
    (hL : ∀ p : ℝ × (ι₁ → ℝ),
      L p = (p.1 • (slowModeResolventOperator B₀ C₀ D₀ *ᵥ r) +
        (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ p.2, l ⬝ᵥ p.2)) :
    HasFDerivAt
      (fun p : ℝ × (ι₁ → ℝ) ↦ (schurResolvent A₀ B₀ C₀ D₀ p.1 *ᵥ p.2, l ⬝ᵥ p.2 - 1))
      L ((1 : ℝ), r) := by
  let H : Matrix ι₁ ι₁ ℝ := slowModeResolventOperator B₀ C₀ D₀
  let M₀ : Matrix ι₁ ι₁ ℝ := 1 - A₀ - resolventMoment B₀ C₀ D₀ 0
  have h1 : ∀ i : ι₁,
      HasFDerivAt
        (fun p : ℝ × (ι₁ → ℝ) ↦ (schurResolvent A₀ B₀ C₀ D₀ p.1 *ᵥ p.2) i)
        (∑ j : ι₁, (r j • (H i j • ContinuousLinearMap.fst ℝ ℝ (ι₁ → ℝ)) +
          M₀ i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (ι₁ → ℝ)))))
        ((1 : ℝ), r) := by
    intro i
    have hfun :
        (fun p : ℝ × (ι₁ → ℝ) ↦ (schurResolvent A₀ B₀ C₀ D₀ p.1 *ᵥ p.2) i) =
        fun p : ℝ × (ι₁ → ℝ) ↦ ∑ j : ι₁, schurResolvent A₀ B₀ C₀ D₀ p.1 i j * p.2 j := by
      ext p; simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hA : HasFDerivAt (fun p : ℝ × (ι₁ → ℝ) ↦ schurResolvent A₀ B₀ C₀ D₀ p.1 i j)
        (H i j • ContinuousLinearMap.fst ℝ ℝ (ι₁ → ℝ)) ((1 : ℝ), r) := by
      have hderiv := (hasDerivAt_schurResolvent_at_one A₀ B₀ C₀ D₀ hD₀ i j).hasFDerivAt
      have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ (ι₁ → ℝ)) ((1 : ℝ), r) :=
        hasFDerivAt_fst
      refine (hderiv.comp ((1 : ℝ), r) hfst).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨ρ', v'⟩
      simp [H, smul_eq_mul, mul_comm]
    have hB : HasFDerivAt (fun p : ℝ × (ι₁ → ℝ) ↦ p.2 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ ℝ (ι₁ → ℝ))) ((1 : ℝ), r) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ ↦ ℝ) j).hasFDerivAt.comp
        ((1 : ℝ), r) hasFDerivAt_snd
    refine (hA.mul hB).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨ρ', v'⟩
    simp [M₀, schurResolvent_one, smul_eq_mul, add_comm, mul_comm]
  have hvec :
      HasFDerivAt
        (fun p : ℝ × (ι₁ → ℝ) ↦ schurResolvent A₀ B₀ C₀ D₀ p.1 *ᵥ p.2)
        (ContinuousLinearMap.fst ℝ (ι₁ → ℝ) ℝ ∘L L) ((1 : ℝ), r) := by
    refine (hasFDerivAt_pi.2 h1).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨ρ', v'⟩; funext i
    simp only [ContinuousLinearMap.coe_pi', sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hL,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 :
      HasFDerivAt (fun p : ℝ × (ι₁ → ℝ) ↦ l ⬝ᵥ p.2 - (1 : ℝ))
        (ContinuousLinearMap.snd ℝ (ι₁ → ℝ) ℝ ∘L L) ((1 : ℝ), r) := by
    have hsum :
        HasFDerivAt (fun p : ℝ × (ι₁ → ℝ) ↦ (∑ i : ι₁, l i * p.2 i) - (1 : ℝ))
          (∑ i : ι₁, l i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ ↦ ℝ) i).comp
            (ContinuousLinearMap.snd ℝ ℝ (ι₁ → ℝ))))
          ((1 : ℝ), r) := by
      refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).sub_const (1 : ℝ)
      have hB : HasFDerivAt (fun p : ℝ × (ι₁ → ℝ) ↦ p.2 i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ ↦ ℝ) i).comp
            (ContinuousLinearMap.snd ℝ ℝ (ι₁ → ℝ))) ((1 : ℝ), r) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ ↦ ℝ) i).hasFDerivAt.comp
          ((1 : ℝ), r) hasFDerivAt_snd
      exact hB.const_mul (l i)
    have hfun : (fun p : ℝ × (ι₁ → ℝ) ↦ l ⬝ᵥ p.2 - (1 : ℝ)) =
        fun p : ℝ × (ι₁ → ℝ) ↦ (∑ i : ι₁, l i * p.2 i) - (1 : ℝ) := by
      ext p; simp [dotProduct]
    rw [hfun]
    refine hsum.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨ρ', v'⟩
    simp [hL, dotProduct, smul_eq_mul]
  refine (hvec.prodMk h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨ρ', v'⟩; simp

private lemma isInvertible_slowModeJacobian
    (A₀ : Matrix ι₁ ι₁ ℝ) (B₀ : Matrix ι₁ ι₂ ℝ) (C₀ : Matrix ι₂ ι₁ ℝ) (D₀ : Matrix ι₂ ι₂ ℝ)
    (r l : ι₁ → ℝ) (G : Matrix ι₁ ι₁ ℝ)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l) :
    ∃ L : (ℝ × (ι₁ → ℝ)) →L[ℝ] ((ι₁ → ℝ) × ℝ),
      L.IsInvertible ∧
      ∀ p : ℝ × (ι₁ → ℝ),
        L p = (p.1 • (slowModeResolventOperator B₀ C₀ D₀ *ᵥ r) +
          (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ p.2, l ⬝ᵥ p.2) := by
  let H : Matrix ι₁ ι₁ ℝ := slowModeResolventOperator B₀ C₀ D₀
  let M₀ : Matrix ι₁ ι₁ ℝ := 1 - A₀ - resolventMoment B₀ C₀ D₀ 0
  let Q : Matrix ι₁ ι₁ ℝ := slowModeComplementProj r l
  let Lₗ : (ℝ × (ι₁ → ℝ)) →ₗ[ℝ] ((ι₁ → ℝ) × ℝ) :=
    { toFun := fun p ↦ (p.1 • (H *ᵥ r) + M₀ *ᵥ p.2, l ⬝ᵥ p.2)
      map_add' := fun p q ↦ by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp [add_smul, Matrix.mulVec_add]; ring
        · simp [dotProduct_add]
      map_smul' := fun c p ↦ by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · simp [smul_smul, Matrix.mulVec_smul, smul_eq_mul]
        · simp [dotProduct_smul, smul_eq_mul] }
  have hinj : Function.Injective Lₗ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨ρ', v'⟩ hp
    have h1 : ρ' • (H *ᵥ r) + M₀ *ᵥ v' = 0 := congrArg Prod.fst hp
    have h2 : l ⬝ᵥ v' = 0 := congrArg Prod.snd hp
    have hρ' : ρ' = 0 := by
      have hdot := congrArg (fun u ↦ l ⬝ᵥ u) h1
      have hlM : l ⬝ᵥ (M₀ *ᵥ v') = 0 := by
        dsimp [M₀]
        rw [Matrix.dotProduct_mulVec, hl₀, zero_dotProduct]
      rw [dotProduct_add, dotProduct_smul, dotProduct_zero, hlM, add_zero, smul_eq_mul] at hdot
      have hγ_eq : l ⬝ᵥ (H *ᵥ r) = slowModeGamma B₀ C₀ D₀ r l :=
        (slowModeGamma_def B₀ C₀ D₀ r l).symm
      rw [hγ_eq] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hγ
    rw [hρ', zero_smul, zero_add] at h1
    have hv' : v' = 0 := by
      have hQ : Q *ᵥ v' = 0 := by
        calc
          Q *ᵥ v' = (G * M₀) *ᵥ v' := by rw [hGM]
          _ = G *ᵥ (M₀ *ᵥ v') := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h1, Matrix.mulVec_zero]
      rw [slowModeComplementProj_mulVec, h2, zero_smul, sub_zero] at hQ
      exact hQ
    ext <;> simp [hρ', hv']
  have hfin : Module.finrank ℝ (ℝ × (ι₁ → ℝ)) = Module.finrank ℝ ((ι₁ → ℝ) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, add_comm]
  have hbij : Function.Bijective Lₗ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  let e : (ℝ × (ι₁ → ℝ)) ≃ₗ[ℝ] ((ι₁ → ℝ) × ℝ) := LinearEquiv.ofBijective Lₗ hbij
  let eC : (ℝ × (ι₁ → ℝ)) ≃L[ℝ] ((ι₁ → ℝ) × ℝ) := e.toContinuousLinearEquiv
  refine ⟨eC, ⟨eC, rfl⟩, fun p ↦ ?_⟩
  rfl

private lemma taylor_order_two_of_contDiffAt
    {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 1) (hρ : ContDiffAt ℝ ⊤ ρ 0) :
    ∃ ρ₁ ρ₂ : ℝ,
      (fun δ : ℝ ↦ ρ δ - (1 + ρ₁ * δ + ρ₂ * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  have h3 : ContDiffAt ℝ (3 : WithTop ℕ∞) ρ 0 := hρ.of_le (by simp)
  rcases h3.contDiffOn' le_rfl (by simp) with ⟨U, hUo, h0U, hρU⟩
  rcases Metric.isOpen_iff.mp hUo 0 h0U with ⟨r, hr, hrU⟩
  set s := Metric.ball (0 : ℝ) r
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr)
    (hρU.mono fun x hx ↦ ⟨Set.mem_insert_of_mem _ (Set.mem_univ _), hrU hx⟩)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr)] at hlo
  set c₁ := iteratedDerivWithin 1 ρ s 0
  set c₂ := ((2 : ℝ)⁻¹) * iteratedDerivWithin 2 ρ s 0
  set c₃ := ((6 : ℝ)⁻¹) * iteratedDerivWithin 3 ρ s 0
  refine ⟨c₁, c₂, ?_⟩
  have hexp : ∀ δ : ℝ, taylorWithinEval ρ 3 s 0 δ = 1 + c₁ * δ + c₂ * δ ^ 2 + c₃ * δ ^ 3 := by
    intro δ
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, hρ0, Nat.factorial_one, pow_one, smul_eq_mul,
      Nat.factorial_two, Nat.cast_ofNat, c₁, c₂, c₃]
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac3]; ring
  have hO3 : (fun δ : ℝ ↦ ρ δ - taylorWithinEval ρ 3 s 0 δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) := by
    simpa only [sub_zero] using hlo.isBigO
  have hc3 : (fun δ : ℝ ↦ c₃ * δ ^ 3) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 3) :=
    (isBigO_refl (fun δ : ℝ ↦ δ ^ 3) (𝓝 0)).const_mul_left c₃
  refine (hO3.add hc3).congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hexp δ]; ring

omit [DecidableEq ι₁] in
private lemma taylor_order_one_of_contDiffAt
    {v : ℝ → ι₁ → ℝ} {r : ι₁ → ℝ} (hv0 : v 0 = r) (hv : ContDiffAt ℝ ⊤ v 0) :
    ∃ v₁ : ι₁ → ℝ,
      (fun δ : ℝ ↦ v δ - (r + δ • v₁)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 2) := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) v 0 := hv.of_le (by simp)
  rcases h2.contDiffOn' le_rfl (by simp) with ⟨U, hUo, h0U, hvU⟩
  rcases Metric.isOpen_iff.mp hUo 0 h0U with ⟨rad, hrad, hradU⟩
  set s := Metric.ball (0 : ℝ) rad
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) rad) (Metric.mem_ball_self hrad)
    (hvU.mono fun x hx ↦ ⟨Set.mem_insert_of_mem _ (Set.mem_univ _), hradU hx⟩)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hrad)] at hlo
  set v₁ := iteratedDerivWithin 1 v s 0
  set v₂ := ((2 : ℝ)⁻¹) • iteratedDerivWithin 2 v s 0
  refine ⟨v₁, ?_⟩
  have hexp : ∀ δ : ℝ, taylorWithinEval v 2 s 0 δ = r + δ • v₁ + (δ ^ 2) • v₂ := by
    intro δ; rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
      iteratedDerivWithin_zero, hv0, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat, v₁, v₂, smul_smul]; module
  have hO2 : (fun δ : ℝ ↦ v δ - taylorWithinEval v 2 s 0 δ) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
    simpa only [sub_zero] using hlo.isBigO
  have hv2 : (fun δ : ℝ ↦ (δ ^ 2) • v₂) =O[𝓝 0] (fun δ : ℝ ↦ δ ^ 2) := by
    rw [isBigO_iff]; refine ⟨‖v₂‖, Eventually.of_forall fun δ ↦ ?_⟩; rw [norm_smul, mul_comm]
  refine (hO2.add hv2).congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hexp δ]; abel

private lemma slowModeBranch_ift_data
    (A₀ E : Matrix ι₁ ι₁ ℝ) (B₀ : Matrix ι₁ ι₂ ℝ) (C₀ : Matrix ι₂ ι₁ ℝ) (D₀ : Matrix ι₂ ι₂ ℝ)
    (r l : ι₁ → ℝ) (G : Matrix ι₁ ι₁ ℝ)
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (hr₀ : (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ r = 0)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hlr : l ⬝ᵥ r = 1)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l) :
    ∃ ψ : ℝ → ℝ × (ι₁ → ℝ),
      ψ 0 = (1, r) ∧
      ContDiffAt ℝ ⊤ ψ 0 ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ),
        schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ψ δ).1 *ᵥ (ψ δ).2 = 0 ∧
        l ⬝ᵥ (ψ δ).2 = 1) ∧
      (∀ᶠ p : ℝ × (ℝ × (ι₁ → ℝ)) in 𝓝 (0, (1, r)),
        (schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 *ᵥ p.2.2 = 0 ∧
          l ⬝ᵥ p.2.2 = 1) ↔ ψ p.1 = p.2) := by
  let F : ℝ × (ℝ × (ι₁ → ℝ)) → (ι₁ → ℝ) × ℝ := fun p ↦
    (schurResolvent (A₀ + p.1 • E) B₀ C₀ D₀ p.2.1 *ᵥ p.2.2, l ⬝ᵥ p.2.2 - 1)
  have hcd : ContDiffAt ℝ ⊤ F (0, (1, r)) :=
    contDiffAt_schurResolvent_system A₀ E B₀ C₀ D₀ r l hD₀
  rcases isInvertible_slowModeJacobian A₀ B₀ C₀ D₀ r l G hl₀ hγ hGM with ⟨L, hLinv, hL⟩
  have hG2 :
      HasFDerivAt (fun q : ℝ × (ι₁ → ℝ) ↦ F (0, q)) L ((1 : ℝ), r) := by
    have hfun : (fun q : ℝ × (ι₁ → ℝ) ↦ F (0, q)) =
        fun q : ℝ × (ι₁ → ℝ) ↦ (schurResolvent A₀ B₀ C₀ D₀ q.1 *ᵥ q.2, l ⬝ᵥ q.2 - 1) := by
      ext q <;> simp [F]
    rw [hfun]
    exact hasFDerivAt_schurResolvent_snd A₀ B₀ C₀ D₀ r l hD₀ L hL
  have hF_deriv : HasFDerivAt F (fderiv ℝ F (0, (1, r))) (0, (1, r)) :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  have hcomp :
      HasFDerivAt (fun q : ℝ × (ι₁ → ℝ) ↦ F (0, q))
        (fderiv ℝ F (0, (1, r)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × (ι₁ → ℝ))) ((1 : ℝ), r) :=
    hF_deriv.comp ((1 : ℝ), r) (ContinuousLinearMap.inr ℝ ℝ (ℝ × (ι₁ → ℝ))).hasFDerivAt
  have heq_L : fderiv ℝ F (0, (1, r)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × (ι₁ → ℝ)) = L :=
    hcomp.unique hG2
  have if₂ :
      (fderiv ℝ F (0, (1, r)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × (ι₁ → ℝ))).IsInvertible := by
    rw [heq_L]; exact hLinv
  let ψ := hcd.implicitFunction (by simp) if₂
  have hF0 : F (0, (1, r)) = (0, 0) := by
    refine Prod.ext ?_ ?_
    · simpa [F, schurResolvent_one, resolventMoment_zero] using hr₀
    · simp [F, hlr]
  refine ⟨ψ, hcd.implicitFunction_apply_self (by simp) if₂,
    hcd.contDiffAt_implicitFunction (by simp) if₂, ?_, ?_⟩
  · filter_upwards [hcd.eventually_apply_implicitFunction (by simp) if₂] with δ hδ
    rw [hF0] at hδ
    exact ⟨congrArg Prod.fst hδ, sub_eq_zero.mp (congrArg Prod.snd hδ)⟩
  · filter_upwards [hcd.eventually_apply_eq_iff_implicitFunction (by simp) if₂] with p hp
    rw [hF0] at hp
    refine ⟨fun ⟨h1, h2⟩ ↦ hp.mp (Prod.ext h1 (sub_eq_zero.mpr h2)), fun h ↦ ?_⟩
    have hFp := hp.mpr h
    exact ⟨congrArg Prod.fst hFp, sub_eq_zero.mp (congrArg Prod.snd hFp)⟩

/-- **Slow-mode multiplier perturbation expansion (`Eq. (6)`)**: for a simple slow mode
with stationary unit multiplier `1`, right/left null-vectors `r, ℓ` (`ℓᵀ r = 1`), slope factor
`γ = ℓᵀ (I + 𝒩_1) r ≠ 0`, oblique complement projection `Q = I - r ℓᵀ`, and reduced inverse `G`,
the implicit function theorem produces a smooth eigenbranch `(ρ(δ), v(δ))` around `δ = 0` with
`ρ(0) = 1`, `v(0) = r`, `ℓᵀ v(δ) = 1`, and
`ρ(δ) = 1 + δ / γ + (ℓᵀ (𝒩_2 + H G Q H) r / γ³) δ² + O(δ³)` under any slow-aligned drift
perturbation `A₀ + δ E`. -/
theorem slowModeMultiplier_asymptotic_expansion
    {A₀ E : Matrix ι₁ ι₁ ℝ} {B₀ : Matrix ι₁ ι₂ ℝ} {C₀ : Matrix ι₂ ι₁ ℝ} {D₀ : Matrix ι₂ ι₂ ℝ}
    {r l : ι₁ → ℝ} {G : Matrix ι₁ ι₁ ℝ}
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (hr₀ : (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ r = 0)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hlr : l ⬝ᵥ r = 1)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l)
    (hlEr : l ⬝ᵥ (E *ᵥ r) = 1)
    (hQEr : slowModeComplementProj r l *ᵥ (E *ᵥ r) = 0)
    (hlEQ : ∀ w : ι₁ → ℝ, l ⬝ᵥ (E *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0) :
    ∃ ρ : ℝ → ℝ, ∃ v : ℝ → ι₁ → ℝ,
      ρ 0 = 1 ∧ v 0 = r ∧
      ContDiffAt ℝ ⊤ ρ 0 ∧ ContDiffAt ℝ ⊤ v 0 ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ),
        schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) *ᵥ v δ = 0) ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ), l ⬝ᵥ v δ = 1) ∧
      (fun δ : ℝ ↦ ρ δ - (1 + δ / slowModeGamma B₀ C₀ D₀ r l +
        ((l ⬝ᵥ ((resolventMoment B₀ C₀ D₀ 2 +
          slowModeResolventOperator B₀ C₀ D₀ * G * slowModeComplementProj r l *
            slowModeResolventOperator B₀ C₀ D₀) *ᵥ r)) /
          slowModeGamma B₀ C₀ D₀ r l ^ 3) * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  rcases slowModeBranch_ift_data A₀ E B₀ C₀ D₀ r l G hD₀ hr₀ hl₀ hlr hγ hGM with
    ⟨ψ, hψ0, hψcd, hψsol, _⟩
  let ρ : ℝ → ℝ := fun δ ↦ (ψ δ).1
  let v : ℝ → ι₁ → ℝ := fun δ ↦ (ψ δ).2
  have hρ0 : ρ 0 = 1 := congrArg Prod.fst hψ0
  have hv0 : v 0 = r := congrArg Prod.snd hψ0
  have hρcd : ContDiffAt ℝ ⊤ ρ 0 := contDiffAt_fst.comp 0 hψcd
  have hvcd : ContDiffAt ℝ ⊤ v 0 := contDiffAt_snd.comp 0 hψcd
  have hbranch : ∀ᶠ δ in 𝓝 (0 : ℝ), schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) *ᵥ v δ = 0 :=
    hψsol.mono fun _ h ↦ h.1
  have hnorm : ∀ᶠ δ in 𝓝 (0 : ℝ), l ⬝ᵥ v δ = 1 :=
    hψsol.mono fun _ h ↦ h.2
  refine ⟨ρ, v, hρ0, hv0, hρcd, hvcd, hbranch, hnorm, ?_⟩
  exact slowModeMultiplier_asymptotic_expansion_of_expansion hD₀ hr₀ hl₀ hlr hγ hGM
    hlEr hQEr hlEQ hbranch hnorm
    (taylor_order_two_of_contDiffAt hρ0 hρcd)
    (taylor_order_one_of_contDiffAt hv0 hvcd)

/-- Any continuous eigenbranch `(ρ, v)` through `(1, r)` at `δ = 0` coincides locally with the
smooth implicit-function branch and satisfies the second-order expansion (`Eq. (6)`). -/
theorem slowModeMultiplier_asymptotic_expansion_of_continuousAt
    {A₀ E : Matrix ι₁ ι₁ ℝ} {B₀ : Matrix ι₁ ι₂ ℝ} {C₀ : Matrix ι₂ ι₁ ℝ} {D₀ : Matrix ι₂ ι₂ ℝ}
    {r l : ι₁ → ℝ} {G : Matrix ι₁ ι₁ ℝ} {ρ : ℝ → ℝ} {v : ℝ → ι₁ → ℝ}
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (hr₀ : (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ r = 0)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hlr : l ⬝ᵥ r = 1)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l)
    (hlEr : l ⬝ᵥ (E *ᵥ r) = 1)
    (hQEr : slowModeComplementProj r l *ᵥ (E *ᵥ r) = 0)
    (hlEQ : ∀ w : ι₁ → ℝ, l ⬝ᵥ (E *ᵥ (slowModeComplementProj r l *ᵥ w)) = 0)
    (hρ0 : ρ 0 = 1) (hv0 : v 0 = r)
    (hρc : ContinuousAt ρ 0) (hvc : ContinuousAt v 0)
    (hbranch : ∀ᶠ δ in 𝓝 (0 : ℝ),
      schurResolvent (A₀ + δ • E) B₀ C₀ D₀ (ρ δ) *ᵥ v δ = 0)
    (hnorm : ∀ᶠ δ in 𝓝 (0 : ℝ), l ⬝ᵥ v δ = 1) :
    ContDiffAt ℝ ⊤ ρ 0 ∧ ContDiffAt ℝ ⊤ v 0 ∧
    (fun δ : ℝ ↦ ρ δ - (1 + δ / slowModeGamma B₀ C₀ D₀ r l +
      ((l ⬝ᵥ ((resolventMoment B₀ C₀ D₀ 2 +
        slowModeResolventOperator B₀ C₀ D₀ * G * slowModeComplementProj r l *
          slowModeResolventOperator B₀ C₀ D₀) *ᵥ r)) /
        slowModeGamma B₀ C₀ D₀ r l ^ 3) * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  rcases slowModeBranch_ift_data A₀ E B₀ C₀ D₀ r l G hD₀ hr₀ hl₀ hlr hγ hGM with
    ⟨ψ, _, hψcd, hψsol, huniq⟩
  have hcont : ContinuousAt (fun δ : ℝ ↦ (δ, (ρ δ, v δ))) 0 :=
    continuousAt_id.prodMk (hρc.prodMk hvc)
  have htend : Tendsto (fun δ : ℝ ↦ (δ, (ρ δ, v δ))) (𝓝 0) (𝓝 (0, (1, r))) := by
    simpa [hρ0, hv0] using hcont.tendsto
  have hev_eq : ∀ᶠ δ in 𝓝 (0 : ℝ), (ρ δ, v δ) = ψ δ := by
    filter_upwards [htend.eventually huniq, hbranch, hnorm] with δ hδ hb hn
    exact (hδ.mp ⟨hb, hn⟩).symm
  have hρ_eq : ρ =ᶠ[𝓝 0] (fun δ ↦ (ψ δ).1) := hev_eq.mono fun _ h ↦ congrArg Prod.fst h
  have hv_eq : v =ᶠ[𝓝 0] (fun δ ↦ (ψ δ).2) := hev_eq.mono fun _ h ↦ congrArg Prod.snd h
  have hρcd : ContDiffAt ℝ ⊤ ρ 0 :=
    (contDiffAt_fst.comp 0 hψcd).congr_of_eventuallyEq hρ_eq
  have hvcd : ContDiffAt ℝ ⊤ v 0 :=
    (contDiffAt_snd.comp 0 hψcd).congr_of_eventuallyEq hv_eq
  refine ⟨hρcd, hvcd, ?_⟩
  exact slowModeMultiplier_asymptotic_expansion_of_expansion hD₀ hr₀ hl₀ hlr hγ hGM
    hlEr hQEr hlEQ hbranch hnorm
    (taylor_order_two_of_contDiffAt hρ0 hρcd)
    (taylor_order_one_of_contDiffAt hv0 hvcd)

/-- Specialization of `slowModeMultiplier_asymptotic_expansion` to the isotropic drift
perturbation `E = I_d`, where all slow-mode alignment conditions hold automatically from
`ℓ · r = 1`. -/
theorem slowModeMultiplier_asymptotic_expansion_of_one
    {A₀ : Matrix ι₁ ι₁ ℝ} {B₀ : Matrix ι₁ ι₂ ℝ} {C₀ : Matrix ι₂ ι₁ ℝ} {D₀ : Matrix ι₂ ι₂ ℝ}
    {r l : ι₁ → ℝ} {G : Matrix ι₁ ι₁ ℝ}
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (hr₀ : (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ r = 0)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hlr : l ⬝ᵥ r = 1)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l) :
    ∃ ρ : ℝ → ℝ, ∃ v : ℝ → ι₁ → ℝ,
      ρ 0 = 1 ∧ v 0 = r ∧
      ContDiffAt ℝ ⊤ ρ 0 ∧ ContDiffAt ℝ ⊤ v 0 ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ),
        schurResolvent (A₀ + δ • (1 : Matrix ι₁ ι₁ ℝ)) B₀ C₀ D₀ (ρ δ) *ᵥ v δ = 0) ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ), l ⬝ᵥ v δ = 1) ∧
      (fun δ : ℝ ↦ ρ δ - (1 + δ / slowModeGamma B₀ C₀ D₀ r l +
        ((l ⬝ᵥ ((resolventMoment B₀ C₀ D₀ 2 +
          slowModeResolventOperator B₀ C₀ D₀ * G * slowModeComplementProj r l *
            slowModeResolventOperator B₀ C₀ D₀) *ᵥ r)) /
          slowModeGamma B₀ C₀ D₀ r l ^ 3) * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  rcases slowModePerturbation_of_one hlr with ⟨h1, h2, h3⟩
  exact slowModeMultiplier_asymptotic_expansion hD₀ hr₀ hl₀ hlr hγ hGM h1 h2 h3

/-- Specialization of `slowModeMultiplier_asymptotic_expansion` to the rank-one slow-aligned
drift perturbation `E = r ℓᵀ`, where all alignment conditions hold automatically from
`ℓ · r = 1`. -/
theorem slowModeMultiplier_asymptotic_expansion_of_vecMulVec
    {A₀ : Matrix ι₁ ι₁ ℝ} {B₀ : Matrix ι₁ ι₂ ℝ} {C₀ : Matrix ι₂ ι₁ ℝ} {D₀ : Matrix ι₂ ι₂ ℝ}
    {r l : ι₁ → ℝ} {G : Matrix ι₁ ι₁ ℝ}
    (hD₀ : IsUnit ((1 : Matrix ι₂ ι₂ ℝ) - D₀))
    (hr₀ : (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) *ᵥ r = 0)
    (hl₀ : l ᵥ* (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = 0)
    (hlr : l ⬝ᵥ r = 1)
    (hγ : slowModeGamma B₀ C₀ D₀ r l ≠ 0)
    (hGM : G * (1 - A₀ - resolventMoment B₀ C₀ D₀ 0) = slowModeComplementProj r l) :
    ∃ ρ : ℝ → ℝ, ∃ v : ℝ → ι₁ → ℝ,
      ρ 0 = 1 ∧ v 0 = r ∧
      ContDiffAt ℝ ⊤ ρ 0 ∧ ContDiffAt ℝ ⊤ v 0 ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ),
        schurResolvent (A₀ + δ • Matrix.vecMulVec r l) B₀ C₀ D₀ (ρ δ) *ᵥ v δ = 0) ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ), l ⬝ᵥ v δ = 1) ∧
      (fun δ : ℝ ↦ ρ δ - (1 + δ / slowModeGamma B₀ C₀ D₀ r l +
        ((l ⬝ᵥ ((resolventMoment B₀ C₀ D₀ 2 +
          slowModeResolventOperator B₀ C₀ D₀ * G * slowModeComplementProj r l *
            slowModeResolventOperator B₀ C₀ D₀) *ᵥ r)) /
          slowModeGamma B₀ C₀ D₀ r l ^ 3) * δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  rcases slowModePerturbation_of_vecMulVec hlr with ⟨h1, h2, h3⟩
  exact slowModeMultiplier_asymptotic_expansion hD₀ hr₀ hl₀ hlr hγ hGM h1 h2 h3

end PerturbationTheorems

end SlowModePerturbation

section ConcreteAMOCWitness

/-- Two-dimensional resolved block `A_0` (slow AMOC mode + fast thermal mode) in a concrete
non-degenerate 2+1 mode state-space system. -/
@[expose] noncomputable def amocBenchmarkA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 / 3, -1 / 3], ![-1 / 2, 0]]

/-- Resolved-to-hidden coupling `B_0` in the concrete 2+1 mode AMOC benchmark system. -/
@[expose] noncomputable def amocBenchmarkB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1 / 6], ![1 / 4]]

/-- Hidden-to-resolved coupling `C_0` in the concrete 2+1 mode AMOC benchmark system. -/
@[expose] def amocBenchmarkC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 1]]

/-- Schur-stable hidden memory block `D_0 = [[1/2]]` in the concrete 2+1 mode AMOC benchmark
system. -/
@[expose] noncomputable def amocBenchmarkD : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![1 / 2]]

/-- The hidden memory block `D_0 = [[1/2]]` of the 2+1 mode AMOC benchmark is Schur stable. -/
theorem amocBenchmarkD_isSchurStable : amocBenchmarkD.IsSchurStable := by
  have hD : amocBenchmarkD = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [amocBenchmarkD]
  rw [hD]
  exact Matrix.isSchurStable_smul_one (by norm_num)

private lemma amocBenchmark_one_sub_inv :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - amocBenchmarkD)⁻¹ = Matrix.of ![![(2 : ℝ)]] := by
  apply Matrix.inv_eq_left_inv
  ext i j; fin_cases i; fin_cases j
  simp [amocBenchmarkD, Matrix.mul_apply]; norm_num

private lemma amocBenchmark_M0_eq :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - amocBenchmarkA -
      resolventMoment amocBenchmarkB amocBenchmarkC amocBenchmarkD 0 =
      Matrix.of ![![0, 0], ![0, 1 / 2]] := by
  rw [resolventMoment_zero, amocBenchmark_one_sub_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [amocBenchmarkA, amocBenchmarkB, amocBenchmarkC] <;> norm_num

/-- Even though the hidden block `D_0` is Schur stable, the complete 3×3 block Jacobian
`J = [[A_0, B_0], [C_0, D_0]]` has a stationary unit multiplier `1 ∈ spec_ℝ(J)`, showing that
hidden-pole stability does not guarantee contractivity of the complete learned map. -/
theorem one_mem_spectrum_amocBenchmarkJacobian :
    (1 : ℝ) ∈ spectrum ℝ
      (blockJacobian amocBenchmarkA amocBenchmarkB amocBenchmarkC amocBenchmarkD) := by
  rw [stationary_unit_multiplier_iff_of_isSchurStable
    amocBenchmarkA amocBenchmarkB amocBenchmarkC amocBenchmarkD_isSchurStable,
    amocBenchmark_M0_eq, Matrix.det_fin_two]
  norm_num

/-- Non-vacuity witness for `slowModeMultiplier_asymptotic_expansion_of_one` on the concrete 2+1
mode AMOC benchmark (`r = l = ![1, 0]`, `G = !![0, 0; 0, 2]`, `γ = 5/3`). -/
theorem amocBenchmark_slowModeMultiplier_expansion :
    ∃ ρ : ℝ → ℝ, ∃ v : ℝ → Fin 2 → ℝ,
      ρ 0 = 1 ∧ v 0 = ![1, 0] ∧
      ContDiffAt ℝ ⊤ ρ 0 ∧ ContDiffAt ℝ ⊤ v 0 ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ),
        schurResolvent (amocBenchmarkA + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          amocBenchmarkB amocBenchmarkC amocBenchmarkD (ρ δ) *ᵥ v δ = 0) ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ), (![1, 0] : Fin 2 → ℝ) ⬝ᵥ v δ = 1) ∧
      (fun δ : ℝ ↦ ρ δ - (1 + δ / slowModeGamma amocBenchmarkB amocBenchmarkC amocBenchmarkD
          ![1, 0] ![1, 0] +
        ((![1, 0] ⬝ᵥ ((resolventMoment amocBenchmarkB amocBenchmarkC amocBenchmarkD 2 +
          slowModeResolventOperator amocBenchmarkB amocBenchmarkC amocBenchmarkD *
            Matrix.of ![![0, 0], ![0, 2]] * slowModeComplementProj ![1, 0] ![1, 0] *
            slowModeResolventOperator amocBenchmarkB amocBenchmarkC amocBenchmarkD) *ᵥ ![1, 0])) /
          slowModeGamma amocBenchmarkB amocBenchmarkC amocBenchmarkD ![1, 0] ![1, 0] ^ 3) *
          δ ^ 2)) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 3) := by
  have hD₀ : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - amocBenchmarkD) :=
    isUnit_one_sub_of_isSchurStable amocBenchmarkD_isSchurStable
  have hr₀ : (1 - amocBenchmarkA -
      resolventMoment amocBenchmarkB amocBenchmarkC amocBenchmarkD 0) *ᵥ ![1, 0] = 0 := by
    rw [amocBenchmark_M0_eq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have hl₀ : ![1, 0] ᵥ* (1 - amocBenchmarkA -
      resolventMoment amocBenchmarkB amocBenchmarkC amocBenchmarkD 0) = 0 := by
    rw [amocBenchmark_M0_eq]; ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]
  have hlr : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct]
  have hγ : slowModeGamma amocBenchmarkB amocBenchmarkC amocBenchmarkD ![1, 0] ![1, 0] ≠ 0 := by
    simp only [slowModeGamma_def, slowModeResolventOperator_def, resolventMoment_def,
      amocBenchmark_one_sub_inv]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two, amocBenchmarkB, amocBenchmarkC]
    norm_num
  have hGM : Matrix.of ![![0, 0], ![0, 2]] * (1 - amocBenchmarkA -
      resolventMoment amocBenchmarkB amocBenchmarkC amocBenchmarkD 0) =
      slowModeComplementProj ![1, 0] ![1, 0] := by
    rw [amocBenchmark_M0_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [slowModeComplementProj_def, Matrix.vecMulVec]
  exact slowModeMultiplier_asymptotic_expansion_of_one hD₀ hr₀ hl₀ hlr hγ hGM

/-- Non-degenerate `2 + 1` coupled discrete-time trajectory witness for
`IsCoupledDiscreteTrajectory` and `resolvedState_volterra_elimination` on the AMOC benchmark. -/
theorem amocBenchmark_discreteTrajectory_witness :
    ∃ q : ℕ → Fin 2 → ℝ, ∃ z : ℕ → Fin 1 → ℝ,
      IsCoupledDiscreteTrajectory amocBenchmarkA amocBenchmarkB amocBenchmarkC
        amocBenchmarkD q z ∧ q 0 ≠ q 1 ∧ z 0 ≠ z 1 := by
  let step : ℕ → (Fin 2 → ℝ) × (Fin 1 → ℝ) := Nat.rec (![1, 0], ![1]) fun _ p ↦
    (amocBenchmarkA *ᵥ p.1 + amocBenchmarkB *ᵥ p.2,
     amocBenchmarkC *ᵥ p.1 + amocBenchmarkD *ᵥ p.2)
  refine ⟨fun n ↦ (step n).1, fun n ↦ (step n).2, ?_, ?_, ?_⟩
  · rw [isCoupledDiscreteTrajectory_def]; intro _; exact ⟨rfl, rfl⟩
  · intro h; have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h
    simp [step, amocBenchmarkA, amocBenchmarkB, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  · intro h; have h0 := congrArg (fun f : Fin 1 → ℝ ↦ f 0) h
    simp [step, amocBenchmarkC, amocBenchmarkD, dotProduct, Fin.sum_univ_two] at h0

end ConcreteAMOCWitness

end Papers.arxiv_2607_28468
