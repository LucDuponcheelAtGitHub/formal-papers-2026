module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13807.ZeroEigenvalueSystem
public import Papers.arxiv_2606_13807.VanDerPolSystem
public import Papers.arxiv_2606_13807.FittingAndRK4

/-!
# Formalization Notes: Counterexamples and Amended Statements

This module formalizes compiling Lean 4 counterexamples and sharp repaired theorems for the five
mathematical discrepancies identified in Rosemeier and Klein (`arXiv:2606.13807`), under standard
Lean axioms:

1. **Swapped complex eigenvectors for System 1 (Section 3.1, lines 306–308)**:
   `erratum1_swapped_eigenvector_counterexample` and `erratum1_repaired_eigenvectors`.
2. **Modal sign of second component and phase derivative (Section 3.1.1 eq. (11), Appendix B.2
   eqs. (41), (50)–(51))**: `erratum2_plusSin_phase_rate_counterexample`,
   `erratum2_plusSin_global_counterexample`, and `erratum2_repaired_zeroEig_ansatz`.
3. **Missing square on `a0` in the reduced slow ODEs (Section 3.1.2 eqs. (12), (14))**:
   `erratum3_linear_a0_exponent_counterexample`, `erratum3_repaired_quadratic_factor`, and
   `erratum3_repaired_benchmark_slow_system`.
4. **Inverse `eps` scaling in the van der Pol WKB phase ansatz (Appendix C.1 eq. (62))**:
   `phiWrong`, `phiWrong_def`, `phiWrong_apply`,
   `erratum4_inverse_eps_phase_scaling_counterexample`, and `erratum4_repaired_wkb_phase_scaling`.
5. **Fitting unadjusted wrapped phases on macro-steps `n > 0` (Algorithm 1, `main.tex` line 676)**:
   `erratum5_alg1_unadjusted_phase_fit_counterexample`,
   `erratum5_repaired_alg1_adjusted_phase_fit`, and
   `erratum5_repaired_alg1_adjusted_phase_fit_general`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_13807

private lemma euclid3_coord_hasDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f v t) (i : Fin 3) :
    HasDerivAt (fun s => f s i) (v i) t := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  exact ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_of_euclid3_coords {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt f v t := by
  let b0 : EuclideanSpace ℝ (Fin 3) := toEuclid ![1, 0, 0]
  let b1 : EuclideanSpace ℝ (Fin 3) := toEuclid ![0, 1, 0]
  let b2 : EuclideanSpace ℝ (Fin 3) := toEuclid ![0, 0, 1]
  have hsum : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 • b0 + u 1 • b1 + u 2 • b2 = u := by
    intro u; ext i; fin_cases i <;> simp [b0, b1, b2]
  have hd := (((hf 0).smul_const b0).add ((hf 1).smul_const b1)).add ((hf 2).smul_const b2)
  convert hd using 1
  · funext s; exact (hsum (f s)).symm
  · exact (hsum v).symm

/-! ### Erratum 1: Swapped Complex Eigenvectors for System 1 -/

/-- Counterexample showing that `(1 / √2) (1, -I, 0)` is not an eigenvector of
`zeroEigLinearMatrix` with eigenvalue `I`, and `(1 / √2) (1, I, 0)` is not an eigenvector with
eigenvalue `-I`. -/
theorem erratum1_swapped_eigenvector_counterexample :
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ
        toEuclid ![(1 : ℂ) / Real.sqrt 2, -Complex.I / Real.sqrt 2, 0] ≠
      Complex.I •
        (toEuclid ![(1 : ℂ) / Real.sqrt 2, -Complex.I / Real.sqrt 2, 0] : Fin 3 → ℂ) ∧
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ
        toEuclid ![(1 : ℂ) / Real.sqrt 2, Complex.I / Real.sqrt 2, 0] ≠
      (-Complex.I) •
        (toEuclid ![(1 : ℂ) / Real.sqrt 2, Complex.I / Real.sqrt 2, 0] : Fin 3 → ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [← conjEuclid_zeroEigVec1]
    exact zeroEigLinearMatrix_mulVec_conj_ne_I
  · rw [← zeroEigVec1_def, zeroEigLinearMatrix_mulVec_zeroEigVec1]
    intro h
    have h0 := congrFun h 0
    simp only [Pi.smul_apply, smul_eq_mul, zeroEigVec1_apply, Matrix.cons_val_zero] at h0
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hI : (2 : ℂ) * Complex.I * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
      rw [div_eq_mul_inv] at h0
      linear_combination h0
    simp [hsqrt2, Complex.I_ne_zero] at hI

/-- Repaired complex eigenvector identities for `zeroEigLinearMatrix`: `zeroEigVec1` has
eigenvalue `I` and `conjEuclid zeroEigVec1` has eigenvalue `-I`. -/
theorem erratum1_repaired_eigenvectors :
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ zeroEigVec1 =
      Complex.I • (zeroEigVec1 : Fin 3 → ℂ) ∧
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ conjEuclid zeroEigVec1 =
      (-Complex.I) • (conjEuclid zeroEigVec1 : Fin 3 → ℂ) :=
  ⟨zeroEigLinearMatrix_mulVec_zeroEigVec1, zeroEigLinearMatrix_mulVec_conjZeroEigVec1⟩

/-! ### Erratum 2: Modal Sign of Second Component and Phase Derivative -/

/-- Counterexample showing that if the `+sin` modal ansatz solves `zeroEigSystem lam` at `t` with
`eps ≠ 0` and `a1 t ≠ 0`, then `deriv psi1 t = -(2 / eps) ≠ 0` (contradicting `deriv psi1 t = 0`),
while `a1` and `a0` satisfy the slow amplitude equations. -/
theorem erratum2_plusSin_phase_rate_counterexample {lam eps : ℝ} (heps : eps ≠ 0)
    {a0 a1 psi1 : ℝ → ℝ} {t : ℝ}
    (ha0 : DifferentiableAt ℝ a0 t) (ha1 : DifferentiableAt ℝ a1 t)
    (hpsi1 : DifferentiableAt ℝ psi1 t) (ha1_ne : a1 t ≠ 0)
    (hy : HasDerivAt
      (fun s => toEuclid ![Real.sqrt 2 * a1 s * Real.cos (s / eps + psi1 s),
        Real.sqrt 2 * a1 s * Real.sin (s / eps + psi1 s), a0 s])
      (weaklyNonlinearField (zeroEigSystem lam) eps
        (toEuclid ![Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t),
          Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t), a0 t])) t) :
    deriv psi1 t = -(2 / eps) ∧ deriv psi1 t ≠ 0 ∧
      deriv a1 t = -lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t ∧
      deriv a0 t = -lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t := by
  have hc0 := euclid3_coord_hasDerivAt hy 0
  have hc1 := euclid3_coord_hasDerivAt hy 1
  have hc2 := euclid3_coord_hasDerivAt hy 2
  have ha0_eq := ha0.hasDerivAt.unique hc2
  have hθ : HasDerivAt (fun s => s / eps + psi1 s) (1 / eps + deriv psi1 t) t :=
    ((hasDerivAt_id t).div_const eps).add hpsi1.hasDerivAt
  have h0_d : HasDerivAt (fun s => Real.sqrt 2 * a1 s * Real.cos (s / eps + psi1 s))
      (Real.sqrt 2 * deriv a1 t * Real.cos (t / eps + psi1 t) +
        Real.sqrt 2 * a1 t * (-Real.sin (t / eps + psi1 t) * (1 / eps + deriv psi1 t))) t := by
    have hfn : (fun s => Real.sqrt 2 * a1 s * Real.cos (s / eps + psi1 s)) =
        (fun y => Real.sqrt 2 * a1 y) * (Real.cos ∘ fun s => s / eps + psi1 s) := by
      ext s; simp [Pi.mul_apply, mul_assoc]
    rw [hfn]
    refine ((ha1.hasDerivAt.const_mul (Real.sqrt 2)).mul
      ((Real.hasDerivAt_cos (t / eps + psi1 t)).comp t hθ)).congr_deriv ?_
    simp only [Function.comp_def]
  have h1_d : HasDerivAt (fun s => Real.sqrt 2 * a1 s * Real.sin (s / eps + psi1 s))
      (Real.sqrt 2 * deriv a1 t * Real.sin (t / eps + psi1 t) +
        Real.sqrt 2 * a1 t * (Real.cos (t / eps + psi1 t) * (1 / eps + deriv psi1 t))) t := by
    have hfn : (fun s => Real.sqrt 2 * a1 s * Real.sin (s / eps + psi1 s)) =
        (fun y => Real.sqrt 2 * a1 y) * (Real.sin ∘ fun s => s / eps + psi1 s) := by
      ext s; simp [Pi.mul_apply, mul_assoc]
    rw [hfn]
    refine ((ha1.hasDerivAt.const_mul (Real.sqrt 2)).mul
      ((Real.hasDerivAt_sin (t / eps + psi1 t)).comp t hθ)).congr_deriv ?_
    simp only [Function.comp_def]
  have h0_eq := h0_d.unique hc0
  have h1_eq := h1_d.unique hc1
  simp only [weaklyNonlinearField_apply, zeroEigSystem_L, zeroEigSystem_N,
    zeroEigNonlinearField_apply, zeroEigLinearMatrix_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0_eq h1_eq ha0_eq
  set c := Real.cos (t / eps + psi1 t)
  set sn := Real.sin (t / eps + psi1 t)
  set R := 2 * a1 t ^ 2 + a0 t ^ 2
  have hcs : sn ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / eps + psi1 t)
  have hnorm_sq : (Real.sqrt 2 * a1 t * c) ^ 2 + (Real.sqrt 2 * a1 t * sn) ^ 2 + a0 t ^ 2 = R := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 2 * a1 t * c) ^ 2 + (Real.sqrt 2 * a1 t * sn) ^ 2 + a0 t ^ 2
        = Real.sqrt 2 ^ 2 * a1 t ^ 2 * (sn ^ 2 + c ^ 2) + a0 t ^ 2 := by ring
      _ = R := by rw [hsq2, hcs]; ring
  rw [hnorm_sq] at h0_eq h1_eq ha0_eq
  have ha0_deriv : deriv a0 t = -lam * R * a0 t := by linear_combination ha0_eq
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hcomb_a1 : Real.sqrt 2 * (deriv a1 t + lam * R * a1 t) * (sn ^ 2 + c ^ 2) = 0 := by
    linear_combination c * h0_eq + sn * h1_eq
  rw [hcs, mul_one] at hcomb_a1
  have ha1_deriv : deriv a1 t = -lam * R * a1 t := by
    linear_combination (mul_eq_zero.mp hcomb_a1).resolve_left hsqrt2_ne
  have hcomb_psi : Real.sqrt 2 * a1 t * (1 / eps + deriv psi1 t) * (sn ^ 2 + c ^ 2) =
      -(1 / eps) * Real.sqrt 2 * a1 t * (sn ^ 2 + c ^ 2) := by
    linear_combination -sn * h0_eq + c * h1_eq
  rw [hcs, mul_one, mul_one] at hcomb_psi
  have hrate : 1 / eps + deriv psi1 t = -(1 / eps) := by
    apply mul_left_cancel₀ (mul_ne_zero hsqrt2_ne ha1_ne)
    linear_combination hcomb_psi
  have hderiv : deriv psi1 t = -(2 / eps) := by linear_combination hrate
  exact ⟨hderiv, hderiv ▸ neg_ne_zero.mpr (div_ne_zero two_ne_zero heps),
    ha1_deriv, ha0_deriv⟩

/-- Concrete global counterexample showing that the `+sin` modal ansatz with constant nonzero
amplitude and zero phase fails to solve `zeroEigSystem 0`. -/
theorem erratum2_plusSin_global_counterexample :
    ¬ IsWeaklyNonlinearSol (zeroEigSystem 0) 1
      (fun t => toEuclid ![Real.sqrt 2 * Real.cos t, Real.sqrt 2 * Real.sin t, 0]) :=
  not_isWeaklyNonlinearSol_plusSin_counterexample

/-- Repaired amplitude-phase equivalence for the zero-eigenvalue system using `zeroEigAnsatz` with
`-√2 * a1 t * sin (t / eps + psi1 t)` when `eps ≠ 0`. -/
theorem erratum2_repaired_zeroEig_ansatz {lam eps : ℝ} (heps : eps ≠ 0) {a0 a1 psi1 : ℝ → ℝ}
    (ha0 : DifferentiableOn ℝ a0 (Set.Ici 0)) (ha1 : DifferentiableOn ℝ a1 (Set.Ici 0))
    (hpsi1 : DifferentiableOn ℝ psi1 (Set.Ici 0)) (ha1_ne : ∀ t : ℝ, 0 ≤ t → a1 t ≠ 0) :
    IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1) ↔
      IsForwardZeroEigSlowSystem lam a0 a1 psi1 :=
  isForwardWeaklyNonlinearSol_zeroEigAnsatz_iff heps ha0 ha1 hpsi1 ha1_ne

/-! ### Erratum 3: Missing Square on `a0` in Reduced Slow ODEs -/

/-- Counterexample showing that for `lam ≠ 0`, `eps ≠ 0`, `a0 ≠ 0`, and `a0 ≠ 1`, the linear-`a0`
factor `2 * a1 ^ 2 + a0` disagrees with `2 * a1 ^ 2 + a0 ^ 2`, and along `zeroEigBenchmarkSol` the
true third-component derivative at `t = 0` disagrees with the linear-`a0` formula. -/
theorem erratum3_linear_a0_exponent_counterexample {lam eps a0 a1 : ℝ}
    (hlam : lam ≠ 0) (heps : eps ≠ 0) (ha0_ne0 : a0 ≠ 0) (ha0_ne1 : a0 ≠ 1) :
    -lam * (2 * a1 ^ 2 + a0 ^ 2) * a0 ≠ -lam * (2 * a1 ^ 2 + a0) * a0 ∧
      HasDerivAt (zeroEigBenchmarkSol eps lam)
        (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam 0)) 0 ∧
      deriv (fun s => zeroEigBenchmarkSol eps lam s 2) 0 = -lam * (Real.sqrt 2 / 2) ∧
      deriv (fun s => zeroEigBenchmarkSol eps lam s 2) 0 ≠
        -lam * (2 * (1 / 2 : ℝ) ^ 2 + Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ∧
      deriv (fun s => zeroEigBenchmarkSol eps lam s 1) 0 =
        -(1 / eps) * (Real.sqrt 2 / 2) ∧
      deriv (fun s => zeroEigBenchmarkSol eps lam s 1) 0 ≠ 0 := by
  have halg : ∀ x y : ℝ, x ≠ 0 → x ≠ 1 →
      -lam * (2 * y ^ 2 + x ^ 2) * x ≠ -lam * (2 * y ^ 2 + x) * x := by
    intro x y hx0 hx1 heq
    have hprod : lam * x * x * (x - 1) = 0 := by linear_combination -heq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam hx0) hx0) (sub_ne_zero.mpr hx1) hprod
  have hlin : HasDerivAt (fun s : ℝ => 1 + 2 * lam * s) (2 * lam) 0 := by
    have hfn : (fun s : ℝ => 1 + 2 * lam * s) = fun x : ℝ => 1 + (2 * lam) * id x := by
      ext s; simp [mul_assoc]
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * lam)).const_add 1
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 + 2 * lam * s)) lam 0 := by
    have h1 : (1 + 2 * lam * 0 : ℝ) ≠ 0 := by norm_num
    convert hlin.sqrt h1 using 1
    simp
  have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + 2 * lam * s))⁻¹) (-lam) 0 := by
    have h1 : Real.sqrt (1 + 2 * lam * 0) ≠ 0 := by simp
    convert hsqrt.inv h1 using 1
    simp
  have hθ : HasDerivAt (fun s : ℝ => s / eps) (1 / eps) 0 :=
    (hasDerivAt_id (0 : ℝ)).div_const eps
  have hc0 : HasDerivAt (fun s => zeroEigBenchmarkSol eps lam s 0)
      (-lam * (Real.sqrt 2 / 2)) 0 := by
    convert (hinv.const_mul (Real.sqrt 2 / 2)).mul hθ.cos using 1
    · ext s; simp [zeroEigBenchmarkSol_zero, div_eq_mul_inv]
    · simp; ring
  have hc1 : HasDerivAt (fun s => zeroEigBenchmarkSol eps lam s 1)
      (-(1 / eps) * (Real.sqrt 2 / 2)) 0 := by
    convert (hinv.const_mul (-(Real.sqrt 2 / 2))).mul hθ.sin using 1
    · ext s; simp [zeroEigBenchmarkSol_one, div_eq_mul_inv]
    · simp; ring
  have hc2 : HasDerivAt (fun s => zeroEigBenchmarkSol eps lam s 2)
      (-lam * (Real.sqrt 2 / 2)) 0 := by
    convert hinv.const_mul (Real.sqrt 2 / 2) using 1
    · ext s; simp [zeroEigBenchmarkSol_two, div_eq_mul_inv]
    · ring
  have hrhs : weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam 0) =
      toEuclid ![-lam * (Real.sqrt 2 / 2), -(1 / eps) * (Real.sqrt 2 / 2),
        -lam * (Real.sqrt 2 / 2)] := by
    have hsum : (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination hsq2 / 2
    rw [zeroEigBenchmarkSol_init]
    ext i
    rw [weaklyNonlinearField_apply, zeroEigSystem_L, zeroEigSystem_N,
      zeroEigNonlinearField_apply, zeroEigLinearMatrix_def]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsum]
  have hfield : HasDerivAt (zeroEigBenchmarkSol eps lam)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam 0)) 0 := by
    rw [hrhs]
    refine hasDerivAt_of_euclid3_coords fun i => ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hsqrt2_ne0 : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
  have hsqrt2_ne1 : (Real.sqrt 2 / 2 : ℝ) ≠ 1 := by
    intro h
    have hsq : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 ^ 2 := by rw [h]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith
  have hbench_ne : -lam * (Real.sqrt 2 / 2) ≠
      -lam * (2 * (1 / 2 : ℝ) ^ 2 + Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) := by
    have htrue : -lam * (Real.sqrt 2 / 2) =
        -lam * (2 * (1 / 2 : ℝ) ^ 2 + (Real.sqrt 2 / 2) ^ 2) * (Real.sqrt 2 / 2) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc -lam * (Real.sqrt 2 / 2)
          = -lam * (1 / 2 + Real.sqrt 2 ^ 2 / 4) * (Real.sqrt 2 / 2) := by rw [h2]; ring
        _ = -lam * (2 * (1 / 2 : ℝ) ^ 2 + (Real.sqrt 2 / 2) ^ 2) * (Real.sqrt 2 / 2) := by ring
    rw [htrue]
    exact halg (Real.sqrt 2 / 2) (1 / 2) hsqrt2_ne0 hsqrt2_ne1
  have hc1_ne : -(1 / eps) * (Real.sqrt 2 / 2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero heps)) hsqrt2_ne0
  exact ⟨halg a0 a1 ha0_ne0 ha0_ne1, hfield, hc2.deriv, hc2.deriv ▸ hbench_ne,
    hc1.deriv, hc1.deriv ▸ hc1_ne⟩

/-- Repaired reduced slow ODE characterization with the quadratic factor `2 * a1 t ^ 2 + a0 t ^ 2`
and its equivalence with `IsForwardWeaklyNonlinearSol (zeroEigSystem lam)` when `eps ≠ 0`. -/
theorem erratum3_repaired_quadratic_factor {lam eps : ℝ} (heps : eps ≠ 0) {a0 a1 psi1 : ℝ → ℝ}
    (ha0 : DifferentiableOn ℝ a0 (Set.Ici 0)) (ha1 : DifferentiableOn ℝ a1 (Set.Ici 0))
    (hpsi1 : DifferentiableOn ℝ psi1 (Set.Ici 0)) (ha1_ne : ∀ t : ℝ, 0 ≤ t → a1 t ≠ 0) :
    (IsForwardZeroEigSlowSystem lam a0 a1 psi1 ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) (Set.Ici 0) t ∧
        HasDerivWithinAt psi1 0 (Set.Ici 0) t ∧
        HasDerivWithinAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) (Set.Ici 0) t) ∧
    (IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1) ↔
      IsForwardZeroEigSlowSystem lam a0 a1 psi1) :=
  ⟨isForwardZeroEigSlowSystem_iff lam a0 a1 psi1,
    isForwardWeaklyNonlinearSol_zeroEigAnsatz_iff heps ha0 ha1 hpsi1 ha1_ne⟩

/-- Non-vacuity witness showing the explicit benchmark amplitudes satisfy the repaired slow ODE
system with `2 * a1 t ^ 2 + a0 t ^ 2` for `0 ≤ lam`. -/
theorem erratum3_repaired_benchmark_slow_system {lam : ℝ} (hlam : 0 ≤ lam) :
    IsForwardZeroEigSlowSystem lam
      (fun s => (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * s))
      (fun s => (1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * s)) (fun _ => 0) :=
  isForwardZeroEigSlowSystem_benchmark hlam

/-! ### Erratum 4: Inverse `eps` Scaling in the van der Pol WKB Phase Ansatz -/

/-- Erroneous inverse-`eps` phase relation `t + (1 / eps) * psi t` from the source appendix. -/
@[expose]
def phiWrong (psi : ℝ → ℝ) (eps t : ℝ) : ℝ := t + (1 / eps) * psi t

/-- Definitional equation for `phiWrong`. -/
theorem phiWrong_def (psi : ℝ → ℝ) (eps t : ℝ) :
    phiWrong psi eps t = t + (1 / eps) * psi t := rfl

/-- Evaluation formula for `phiWrong`. -/
@[simp, grind =]
theorem phiWrong_apply (psi : ℝ → ℝ) (eps t : ℝ) :
    phiWrong psi eps t = t + (1 / eps) * psi t := rfl

/-- Counterexample with a genuine ODE-satisfying witness `eps = 1 / 2`, `a t = 2 - 3 * t`, and
`psi t = π / 4 - (3 / 2) * t` at `t = 0`: `(a, psi)` satisfies the `(a, ψ)` van der Pol ODEs at
`t = 0` (`a' 0 = -3`, `psi' 0 = -3 / 2`) and the repaired phase `unitWkbPhase psi (1 / 2)`
satisfies the `(a, φ)` phase ODE (`deriv = vdpPhiRhs = 1 / 4`), whereas `phiWrong psi (1 / 2)`
gives `deriv = -2 ≠ 1 = vdpPhiRhs` and fast angle `2 * π ≠ π / 2`. -/
theorem erratum4_inverse_eps_phase_scaling_counterexample :
    let eps : ℝ := 1 / 2
    let a : ℝ → ℝ := fun t => 2 - 3 * t
    let psi : ℝ → ℝ := fun t => Real.pi / 4 - (3 / 2 : ℝ) * t
    0 < eps ∧
      eps ≠ 1 ∧
      0 < a 0 ∧
      HasDerivAt a (vdpAmpRhs eps a (unitWkbPhase psi eps) 0) 0 ∧
      HasDerivAt psi (vdpPsiRhs eps a psi 0) 0 ∧
      deriv (unitWkbPhase psi eps) 0 = 1 / 4 ∧
      vdpPhiRhs eps a (unitWkbPhase psi eps) 0 = 1 / 4 ∧
      deriv (unitWkbPhase psi eps) 0 = vdpPhiRhs eps a (unitWkbPhase psi eps) 0 ∧
      deriv (phiWrong psi eps) 0 = -2 ∧
      vdpPhiRhs eps a (phiWrong psi eps) 0 = 1 ∧
      deriv (phiWrong psi eps) 0 ≠ vdpPhiRhs eps a (phiWrong psi eps) 0 ∧
      2 * phiWrong psi eps 0 / eps ≠ 2 * (0 / eps + psi 0) := by
  intro eps a psi
  have ha_deriv : HasDerivAt a (-3) 0 := by
    have hfn : a = fun x : ℝ => 2 + (-3) * id x := by ext t; dsimp [a]; ring
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-3 : ℝ)).const_add 2
  have hpsi_deriv : HasDerivAt psi (-(3 / 2 : ℝ)) 0 := by
    have hfn : psi = fun x : ℝ => Real.pi / 4 + (-(3 / 2 : ℝ)) * id x := by
      ext t; dsimp [psi]; ring
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(3 / 2 : ℝ))).const_add (Real.pi / 4)
  have hunit_arg2 : 2 * unitWkbPhase psi eps 0 / eps = Real.pi / 2 := by
    rw [unitWkbPhase_apply]; dsimp [eps, psi]; ring
  have hunit_arg4 : 4 * unitWkbPhase psi eps 0 / eps = Real.pi := by
    rw [unitWkbPhase_apply]; dsimp [eps, psi]; ring
  have hamp_rhs : vdpAmpRhs eps a (unitWkbPhase psi eps) 0 = -3 := by
    rw [vdpAmpRhs_apply, hunit_arg2, hunit_arg4, Real.cos_pi_div_two, Real.cos_pi]
    dsimp [a]; norm_num
  have hpsi_rhs : vdpPsiRhs eps a psi 0 = -(3 / 2 : ℝ) := by
    rw [vdpPsiRhs_apply]
    have h2 : (2 / eps) * (0 + eps * psi 0) = Real.pi / 2 := by dsimp [eps, psi]; ring
    have h4 : (4 / eps) * (0 + eps * psi 0) = Real.pi := by dsimp [eps, psi]; ring
    rw [h2, h4, Real.sin_pi_div_two, Real.sin_pi]
    dsimp [a]; norm_num
  have hunit_deriv : deriv (unitWkbPhase psi eps) 0 = 1 / 4 := by
    have hfun : unitWkbPhase psi eps = fun x : ℝ => Real.pi / 8 + (1 / 4 : ℝ) * id x := by
      ext t; rw [unitWkbPhase_apply]; dsimp [eps, psi]; ring
    have hd : HasDerivAt (fun x : ℝ => Real.pi / 8 + (1 / 4 : ℝ) * id x) (1 / 4) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 4 : ℝ)).const_add (Real.pi / 8)
    rw [hfun]; exact hd.deriv
  have hunit_rhs : vdpPhiRhs eps a (unitWkbPhase psi eps) 0 = 1 / 4 := by
    rw [vdpPhiRhs_apply, hunit_arg2, hunit_arg4, Real.sin_pi_div_two, Real.sin_pi]
    dsimp [eps, a]; norm_num
  have hwrong_deriv : deriv (phiWrong psi eps) 0 = -2 := by
    have hfun : phiWrong psi eps = fun x : ℝ => Real.pi / 2 + (-2 : ℝ) * id x := by
      ext t; rw [phiWrong_apply]; dsimp [eps, psi]; ring
    have hd : HasDerivAt (fun x : ℝ => Real.pi / 2 + (-2 : ℝ) * id x) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).const_add (Real.pi / 2)
    rw [hfun]; exact hd.deriv
  have hwrong_arg2 : 2 * phiWrong psi eps 0 / eps = 2 * Real.pi := by
    rw [phiWrong_apply]; dsimp [eps, psi]; ring
  have hwrong_arg4 : 4 * phiWrong psi eps 0 / eps = 2 * Real.pi + 2 * Real.pi := by
    rw [phiWrong_apply]; dsimp [eps, psi]; ring
  have hwrong_rhs : vdpPhiRhs eps a (phiWrong psi eps) 0 = 1 := by
    rw [vdpPhiRhs_apply, hwrong_arg2, hwrong_arg4, Real.sin_add_two_pi, Real.sin_two_pi]
    dsimp [eps, a]; norm_num
  have hfast_ne : 2 * phiWrong psi eps 0 / eps ≠ 2 * (0 / eps + psi 0) := by
    rw [hwrong_arg2]
    have htrue : 2 * (0 / eps + psi 0) = Real.pi / 2 := by dsimp [eps, psi]; ring
    rw [htrue]
    linarith [Real.pi_pos]
  exact ⟨by dsimp [eps]; norm_num, by dsimp [eps]; norm_num, by dsimp [a]; norm_num,
    hamp_rhs ▸ ha_deriv, hpsi_rhs ▸ hpsi_deriv, hunit_deriv, hunit_rhs,
    hunit_deriv.trans hunit_rhs.symm, hwrong_deriv, hwrong_rhs,
    by rw [hwrong_deriv, hwrong_rhs]; norm_num, hfast_ne⟩

/-- Repaired WKB phase scaling `unitWkbPhase psi eps t = t + eps * psi t`, establishing exact
equivalence between `(a, φ)` and `(a, ψ)` van der Pol solutions and the fast-angle identity. -/
theorem erratum4_repaired_wkb_phase_scaling {eps : ℝ} (heps : eps ≠ 0) (a psi : ℝ → ℝ) :
    (IsVdpAmpPhaseSol eps a (unitWkbPhase psi eps) ↔ IsVdpAmpPsiSol eps a psi) ∧
      (∀ t : ℝ, 2 * unitWkbPhase psi eps t / eps = (2 / eps) * (t + eps * psi t)) :=
  ⟨isVdpAmpPhaseSol_iff_ampPsi heps a psi, fun t => by rw [unitWkbPhase_apply]; ring⟩

/-! ### Erratum 5: Fitting Unadjusted Phases on Macro-Steps `n > 0` -/

private lemma pi_lt_four_local : Real.pi < 4 := by
  refine lt_of_le_of_ne Real.pi_le_four fun h => ?_
  have hneg : Real.cos 2 < 0 := Real.cos_two_neg
  rw [show (2 : ℝ) = Real.pi / 2 by linarith, Real.cos_pi_div_two] at hneg
  exact lt_irrefl 0 hneg

private lemma findPhi_unitGrid_eq (k : ℕ) :
    findPhi (fun j : ℕ => Real.sqrt 2 * Real.cos (4 + (j : ℝ) * (1 / 2)))
      (fun j : ℕ => Real.sqrt 2 * Real.sin (4 + (j : ℝ) * (1 / 2))) 1 k =
      (-2 * Real.pi) + 1 * (4 + (k : ℝ) * (1 / 2)) := by
  let a : ℕ → ℝ := fun _ => 1
  let phiBranch : ℕ → ℝ := fun j => (4 - 2 * Real.pi) + (j : ℝ) * (1 / 2)
  have hcos : (fun j : ℕ => Real.sqrt 2 * a j * Real.cos (phiBranch j / 1)) =
      fun j : ℕ => Real.sqrt 2 * Real.cos (4 + (j : ℝ) * (1 / 2)) := by
    ext j
    have harg : phiBranch j / 1 = (4 + (j : ℝ) * (1 / 2)) - 2 * Real.pi := by
      dsimp only [phiBranch]; ring
    rw [harg, Real.cos_sub_two_pi]; dsimp only [a]; ring
  have hsin : (fun j : ℕ => Real.sqrt 2 * a j * Real.sin (phiBranch j / 1)) =
      fun j : ℕ => Real.sqrt 2 * Real.sin (4 + (j : ℝ) * (1 / 2)) := by
    ext j
    have harg : phiBranch j / 1 = (4 + (j : ℝ) * (1 / 2)) - 2 * Real.pi := by
      dsimp only [phiBranch]; ring
    rw [harg, Real.sin_sub_two_pi]; dsimp only [a]; ring
  have h0 : phiBranch 0 / 1 ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hpi4 : Real.pi < 4 := pi_lt_four_local
    refine ⟨?_, ?_⟩ <;> dsimp only [phiBranch] <;> simp <;> linarith
  have hstep : ∀ j : ℕ, |phiBranch (j + 1) - phiBranch j| < 1 * Real.pi := by
    intro j
    have hdiff : phiBranch (j + 1) - phiBranch j = 1 / 2 := by
      dsimp only [phiBranch]; push_cast; ring
    rw [hdiff, abs_of_pos (by positivity), one_mul]
    linarith [Real.two_le_pi]
  have hrec := findPhi_polar_recover zero_lt_one (fun _ : ℕ => zero_lt_one) h0 hstep k
  rw [hcos, hsin] at hrec
  rw [hrec]
  dsimp only [phiBranch]; ring

/-- Counterexample showing that fitting unadjusted `findPhi` output on a macro-step starting at
`t₀ = 4 ∈ (π, 3π)` with `eps = 1` and `dt = 1 / 2 < π` yields `phiRaw 0 = 4 - 2 * π` and
`linearFitIntercept tGrid phiRaw = -2 * π ≠ 0`. -/
theorem erratum5_alg1_unadjusted_phase_fit_counterexample :
    let tGrid : Fin 3 → ℝ := fun j => 4 + (j : ℝ) * (1 / 2)
    let y1 : ℕ → ℝ := fun j => Real.sqrt 2 * Real.cos (4 + (j : ℝ) * (1 / 2))
    let y2 : ℕ → ℝ := fun j => Real.sqrt 2 * Real.sin (4 + (j : ℝ) * (1 / 2))
    let phiRaw : Fin 3 → ℝ := fun j => findPhi y1 y2 1 j
    (1 / 2 : ℝ) < Real.pi ∧
      4 ∈ Set.Ioo Real.pi (3 * Real.pi) ∧
      phiRaw 0 = 4 - 2 * Real.pi ∧
      linearFitSlope tGrid phiRaw = 1 ∧
      linearFitIntercept tGrid phiRaw = -2 * Real.pi ∧
      linearFitIntercept tGrid phiRaw ≠ 0 := by
  intro tGrid y1 y2 phiRaw
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi4 : Real.pi < 4 := pi_lt_four_local
  have hdt : (1 / 2 : ℝ) < Real.pi := by linarith
  have hmem : (4 : ℝ) ∈ Set.Ioo Real.pi (3 * Real.pi) := ⟨hpi4, by linarith⟩
  have hraw0 : phiRaw 0 = 4 - 2 * Real.pi := by
    have h0 := findPhi_unitGrid_eq 0
    change findPhi y1 y2 1 0 = 4 - 2 * Real.pi
    rw [h0]; simp; ring
  have hraw_aff : phiRaw = fun j : Fin 3 => (-2 * Real.pi) + 1 * tGrid j := by
    ext j
    exact findPhi_unitGrid_eq j
  have hvar : 0 < linearFitVariance tGrid :=
    linearFitVariance_pos_of_ne ⟨0, 1, by simp [tGrid]⟩
  obtain ⟨hslope, hinter⟩ := linearFit_affine_exact hvar (-2 * Real.pi) 1
  rw [← hraw_aff] at hslope hinter
  have hinter_ne : linearFitIntercept tGrid phiRaw ≠ 0 := by
    rw [hinter]; linarith
  exact ⟨hdt, hmem, hraw0, hslope, hinter, hinter_ne⟩

/-- General repaired macro-step phase-fitting theorem: adjusting the unwrapped phase by
`phiAdj j = phiRaw j - phiRaw 0 + extrapPhi` with `extrapPhi = phi 0` cancels any initial `2π`
branch offset and recovers exact linear least-squares slope and intercept on affine phase data. -/
theorem erratum5_repaired_alg1_adjusted_phase_fit_general {M : ℕ} [NeZero M] {tGrid : Fin M → ℝ}
    (hvar : 0 < linearFitVariance tGrid) {a phi : ℕ → ℝ} {eps : ℝ}
    (heps : 0 < eps) (ha : ∀ k : ℕ, 0 < a k)
    (hstep : ∀ k : ℕ, |phi (k + 1) - phi k| < eps * Real.pi)
    {c₀ c₁ : ℝ} (haff : ∀ j : Fin M, phi j = c₀ + c₁ * tGrid j) :
    let y1 : ℕ → ℝ := fun j => Real.sqrt 2 * a j * Real.cos (phi j / eps)
    let y2 : ℕ → ℝ := fun j => Real.sqrt 2 * a j * Real.sin (phi j / eps)
    let phiRaw : Fin M → ℝ := fun j => findPhi y1 y2 eps j
    let extrapPhi : ℝ := phi 0
    let phiAdj : Fin M → ℝ := fun j => phiRaw j - phiRaw 0 + extrapPhi
    (∀ j : Fin M, phiAdj j = phi j) ∧
      linearFitSlope tGrid phiAdj = c₁ ∧
      linearFitIntercept tGrid phiAdj = c₀ := by
  intro y1 y2 phiRaw extrapPhi phiAdj
  have hadj : ∀ j : Fin M, phiAdj j = phi j := by
    intro j
    have hsub := findPhi_polar_recover_sub heps ha hstep j
    have h0 : ((0 : Fin M) : ℕ) = 0 := Fin.val_zero M
    dsimp only [phiAdj, phiRaw, y1, y2, extrapPhi]
    rw [h0]
    linarith
  have hadj_aff : phiAdj = fun j : Fin M => c₀ + c₁ * tGrid j := by
    ext j; rw [hadj j, haff j]
  obtain ⟨hslope, hinter⟩ := linearFit_affine_exact hvar c₀ c₁
  rw [← hadj_aff] at hslope hinter
  exact ⟨hadj, hslope, hinter⟩

/-- Repaired macro-step phase-fitting benchmark: fitting the adjusted phase
`phiAdj j = phiRaw j - phiRaw 0 + extrapPhi` with `extrapPhi = 4` recovers exact slope `1` and
intercept `0`. -/
theorem erratum5_repaired_alg1_adjusted_phase_fit :
    let tGrid : Fin 3 → ℝ := fun j => 4 + (j : ℝ) * (1 / 2)
    let y1 : ℕ → ℝ := fun j => Real.sqrt 2 * Real.cos (4 + (j : ℝ) * (1 / 2))
    let y2 : ℕ → ℝ := fun j => Real.sqrt 2 * Real.sin (4 + (j : ℝ) * (1 / 2))
    let phiRaw : Fin 3 → ℝ := fun j => findPhi y1 y2 1 j
    let extrapPhi : ℝ := 4
    let phiAdj : Fin 3 → ℝ := fun j => phiRaw j - phiRaw 0 + extrapPhi
    (∀ j : Fin 3, phiAdj j = tGrid j) ∧
      linearFitSlope tGrid phiAdj = 1 ∧
      linearFitIntercept tGrid phiAdj = 0 := by
  intro tGrid y1 y2 phiRaw extrapPhi phiAdj
  have hvar : 0 < linearFitVariance tGrid :=
    linearFitVariance_pos_of_ne ⟨0, 1, by simp [tGrid]⟩
  have hstep : ∀ k : ℕ,
      |(4 + ((k + 1 : ℕ) : ℝ) * (1 / 2)) - (4 + (k : ℝ) * (1 / 2))| < 1 * Real.pi := by
    intro k
    have hdiff : (4 + ((k + 1 : ℕ) : ℝ) * (1 / 2)) - (4 + (k : ℝ) * (1 / 2)) = 1 / 2 := by
      push_cast; ring
    rw [hdiff, abs_of_pos (by positivity), one_mul]
    linarith [Real.two_le_pi]
  have hgen := erratum5_repaired_alg1_adjusted_phase_fit_general hvar
    (a := fun _ : ℕ => 1) (phi := fun j : ℕ => 4 + (j : ℝ) * (1 / 2))
    zero_lt_one (fun _ : ℕ => zero_lt_one) hstep (c₀ := 0) (c₁ := 1)
    (fun j : Fin 3 => by dsimp only [tGrid]; ring)
  simpa [tGrid, y1, y2, phiRaw, extrapPhi, phiAdj] using hgen

/-- Counterexample showing that calling `findPhi y1 y2 eps` without negating `y2` (as written in
Algorithm 1, `main.tex` line 666) on the polar coordinates `y1 = √2 * a1 * cos(phi / eps)`,
`y2 = -√2 * a1 * sin(phi / eps)` produced by Algorithm 1 (`main.tex` line 688) returns `-1`
instead of `1` at `phi 0 = 1`, `a1 = 1`, `eps = 1`, whereas negating `y2`
(`findPhi y1 (fun j => -(y2 j)) eps`, as in Algorithm 2, `main.tex` line 719) recovers `1`. -/
theorem erratum5b_alg1_findPhi_sign_counterexample :
    let y1 : ℕ → ℝ := fun _ => Real.sqrt 2 * Real.cos 1
    let y2 : ℕ → ℝ := fun _ => -Real.sqrt 2 * Real.sin 1
    findPhi y1 y2 1 0 = -1 ∧
      findPhi y1 y2 1 0 ≠ 1 ∧
      findPhi y1 (fun j => -(y2 j)) 1 0 = 1 := by
  intro y1 y2
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h1mem : (1 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hneg1mem : (-1 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpos : findPhi y1 (fun j => -(y2 j)) 1 0 = 1 := by
    rw [findPhi_apply, unwrapAngles_zero, findWrappedAngle_apply, one_mul]
    have hy2' : -(y2 0) = Real.sqrt 2 * Real.sin 1 := by dsimp only [y2]; ring
    rw [hy2']
    exact Real.arctan2_mul_sin_cos hsqrt2 h1mem
  have hneg : findPhi y1 y2 1 0 = -1 := by
    rw [findPhi_apply, unwrapAngles_zero, findWrappedAngle_apply, one_mul]
    have hy1' : y1 0 = Real.sqrt 2 * Real.cos (-1) := by
      dsimp only [y1]; rw [Real.cos_neg]
    have hy2' : y2 0 = Real.sqrt 2 * Real.sin (-1) := by
      dsimp only [y2]; rw [Real.sin_neg]; ring
    rw [hy1', hy2']
    exact Real.arctan2_mul_sin_cos hsqrt2 hneg1mem
  exact ⟨hneg, by rw [hneg]; norm_num, hpos⟩

attribute [nolint defsWithUnderscore] phiWrong

end Papers.arxiv_2606_13807
