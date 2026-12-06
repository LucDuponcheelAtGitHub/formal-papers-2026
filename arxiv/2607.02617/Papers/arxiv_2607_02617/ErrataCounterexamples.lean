module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.RiccatiCorrespondence
public import Papers.arxiv_2607_02617.MatoneFormula
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2607.02617v1`)

Formal counterexamples on genuine carriers under standard Lean axioms establishing each of the
compiled-source mathematical discrepancies in `paper_partial_integration.tex`:
1. `erratum_witt_exponent` (`L220`): inline Witt generator exponent `n - 1` vs `n + 1`.
2. `erratum_witt_commutator_sign` (`L512`): Witt bracket sign `[L_n^S, L_m^S] = (m - n) L_{n+m}^S`.
3. `erratum_matone_sign` (`L516, 812, 869`): missing minus sign in Matone's `PSU(1, 1)` formula.
4. `erratum_ws_derivative_factor` (`L557`, `eq:dot_z_wspaper`): missing `(e^{iφ} w_j)` factor.
5. `erratum_ws_inv_sign` (`L561`, `eq:wj`): `e^{+iφ}` vs `e^{-iφ}` in inverse WS map.
6. `erratum_matone_nu_principal_branch` (`L527, 1095, 1109-1117`): principal-branch `ν(X)` failure.
-/

public section
namespace Papers.arxiv_2607_02617
open Complex Matrix
open scoped ComplexConjugate

/-! ### 1. Inline Witt operator exponent (`paper_partial_integration.tex:220`) -/

/-- Counterexample on `𝕋^1` showing that replacing `z_j^{n + 1} ∂_j` by the literal exponent
`z_j^{n - 1} ∂_j` printed at `paper_partial_integration.tex:220` contradicts `eq:kooku` (`L214`)
and the complex Kuramoto vector field `kuramotoComplexVec`. -/
theorem erratum_witt_exponent :
    let G : KuramotoGraph (Fin 1) :=
      { natFreq := fun _ ↦ -2, weight := 0, phaseLag := 0,
        diag_weight := fun _ ↦ rfl, diag_phaseLag := fun _ ↦ rfl }
    let z : Fin 1 → ℂ := fun _ ↦ I
    let f : (Fin 1 → ℂ) → ℂ := fun u ↦ u 0
    let wrongKoopman := ∑ j : Fin 1,
      (kuramotoOrderField (interactionMatrix G) z j *
          (z j ^ ((-1 : ℤ) - 1) * deriv (fun w ↦ f (coordUpdate z j w)) (z j)) -
        conj (kuramotoOrderField (interactionMatrix G) z j) *
          (z j ^ ((1 : ℤ) - 1) * deriv (fun w ↦ f (coordUpdate z j w)) (z j)))
    ‖z 0‖ = 1 ∧
      kuramotoOrderField (interactionMatrix G) z 0 = 1 ∧
      koopmanGen (interactionMatrix G) f z = 2 ∧
      koopmanGen (interactionMatrix G) f z = kuramotoComplexVec (interactionMatrix G) z 0 ∧
      wrongKoopman = -2 ∧
      wrongKoopman ≠ koopmanGen (interactionMatrix G) f z := by
  intro G z f wrongKoopman
  have hp : kuramotoOrderField (interactionMatrix G) z 0 = 1 := by
    simp only [kuramotoOrderField_apply, Fin.sum_univ_one, interactionMatrix_diag, G, z]
    push_cast; rw [show I * -2 / 2 * I = -(I ^ 2) by ring, I_sq, neg_neg]
  have hderiv : deriv (fun w ↦ f (coordUpdate z 0 w)) (z 0) = 1 := by
    have hfun : (fun w ↦ f (coordUpdate z 0 w)) = id := funext fun w ↦ by
      simp [f, coordUpdate_same]
    rw [hfun]; simp
  have hkoop : koopmanGen (interactionMatrix G) f z = 2 := by
    simp only [koopmanGen_apply, Fin.sum_univ_one, wittCoordOp_apply, hp, hderiv]
    norm_num [z]
  have hvec : kuramotoComplexVec (interactionMatrix G) z 0 = 2 := by
    simp only [kuramotoComplexVec_apply, hp, map_one, one_mul, z, I_sq]; norm_num
  have hwrong : wrongKoopman = -2 := by
    simp only [wrongKoopman, Fin.sum_univ_one, hp, hderiv, map_one, one_mul, mul_one, z]
    norm_num [show ((-1 : ℤ) - 1) = (-2 : ℤ) by omega, I_sq]
  refine ⟨by simp [z], hp, hkoop, hkoop.trans hvec.symm, hwrong, ?_⟩
  rw [hwrong, hkoop]; norm_num

/-! ### 2. Witt bracket sign (`L512`) and Matone formula exponent sign (`L516, 812, 869`) -/

/-- Counterexample on `Fin 1` showing `[L_{-1}, L_0] = +L_{-1}` rather than `(-1 - 0) L_{-1}`
as written in `paper_partial_integration.tex:512`. -/
theorem erratum_witt_commutator_sign :
    let S : Finset (Fin 1) := {0}
    let z : Fin 1 → ℂ := fun _ ↦ 1
    let f : (Fin 1 → ℂ) → ℂ := fun u ↦ u 0 ^ 2
    let comm := wittSubsetOp S (-1) (wittSubsetOp S 0 f) z -
      wittSubsetOp S 0 (wittSubsetOp S (-1) f) z
    let paperRHS := (((-1 : ℤ) - 0 : ℤ) : ℂ) * wittSubsetOp S (-1) f z
    wittSubsetOp S (-1) f z = 2 ∧ comm = 2 ∧ paperRHS = -2 ∧ comm ≠ paperRHS := by
  intro S z f comm paperRHS
  have hf : ContDiffAt ℂ 2 f z :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).contDiff
      (n := (2 : ℕ∞))).pow 2).contDiffAt
  have hderiv : deriv (fun w ↦ f (coordUpdate z 0 w)) (z 0) = 2 := by
    have hfun : (fun w ↦ f (coordUpdate z 0 w)) = fun w ↦ w ^ 2 :=
      funext fun w ↦ by simp [f, coordUpdate_same]
    rw [hfun, (hasDerivAt_pow 2 (z 0)).deriv]; simp [z]
  have hwitt : wittSubsetOp S (-1) f z = 2 := by
    dsimp only [S]
    simp only [wittSubsetOp_apply, Finset.sum_singleton, wittCoordOp_apply, hderiv]
    norm_num [z]
  have hcomm : comm = 2 := by
    dsimp only [comm]
    rw [wittSubsetOp_comm S (-1) 0 f z hf (fun _ _ ↦ Or.inl (by simp [z]))]
    rw [show (((0 : ℤ) - (-1 : ℤ) : ℤ) : ℂ) = 1 by norm_num, one_mul, add_zero]
    exact hwitt
  have hpaper : paperRHS = -2 := by
    dsimp only [paperRHS]; rw [hwitt]; norm_num
  refine ⟨hwitt, hcomm, hpaper, ?_⟩
  rw [hcomm, hpaper]; norm_num

/-- Counterexample in `SU(1, 1)` and `PSU(1, 1)` showing that the unnegated Matone exponential
printed at `paper_partial_integration.tex:516` (and `L812, 869`) evaluates to `γ⁻¹`, which agrees
with neither `γ` nor `-γ` in `SL_2(ℂ)` and yields a distinct coset in `PSU(1, 1)`. -/
theorem erratum_matone_sign :
    let U : ℂ := (Real.sqrt 2 : ℂ)
    let V : ℂ := 1
    have hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1 := by norm_num [U, V]
    have hUVn : ‖U‖ ^ 2 - ‖(-1 : ℂ)‖ ^ 2 = 1 := by norm_num [U]
    let γ : su11Subgroup := su11Mk U V hUV
    let gUnneg : su11Subgroup := su11Mk U (-1) hUVn
    let u : ℝ := ((U + conj U) / 2).re
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      V • sl2MatNegOne + (U - conj U) • sl2MatZero - conj V • sl2MatOne
    NormedSpace.exp ((- (matoneNu u : ℂ)) • M) =
        ((γ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∧
      NormedSpace.exp ((matoneNu u : ℂ) • M) =
        ((gUnneg : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((gUnneg : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠
        ((γ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((gUnneg : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠
        -((γ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (QuotientGroup.mk gUnneg : psu11Group) ≠ QuotientGroup.mk γ := by
  intro U V hUV hUVn γ gUnneg u M
  let r : ℝ := Real.log (Real.sqrt 2 + 1)
  have hr_pos : 0 < r := Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have hprod : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp_r : Real.exp r = Real.sqrt 2 + 1 :=
    Real.exp_log (by linarith [Real.sqrt_nonneg 2])
  have hexp_nr : Real.exp (-r) = Real.sqrt 2 - 1 := by
    rw [Real.exp_neg, hexp_r, inv_eq_of_mul_eq_one_right hprod]
  have hcosh_r : Real.cosh r = Real.sqrt 2 := by
    rw [Real.cosh_eq, hexp_r, hexp_nr]; ring
  have hsinh_r : Real.sinh r = 1 := by
    rw [Real.sinh_eq, hexp_r, hexp_nr]; ring
  have hu_eq : u = Real.sqrt 2 := by
    simp only [u, U, conj_ofReal]; norm_num
  have hnu_eq : matoneNu u = r := by
    have hinv := (matoneNu_hyperbolic_inversion (B := (r : ℂ)) (Y := 0)
      (by
        simp only [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, zero_pow two_ne_zero]
        positivity)).1
    have hX : Real.cosh (Real.sqrt (‖(r : ℂ)‖ ^ 2 - 0 ^ 2)) = Real.sqrt 2 := by
      simp only [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, zero_pow two_ne_zero,
        sub_zero, Real.sqrt_sq hr_pos.le, hcosh_r]
    rw [hX] at hinv
    have hsq : matoneNu (Real.sqrt 2) ^ 2 = r ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hinv
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hnu_pos : 0 < matoneNu (Real.sqrt 2) :=
      matoneNu_pos (by linarith [Real.sqrt_nonneg 2])
    rw [hu_eq]
    nlinarith [sq_nonneg (matoneNu (Real.sqrt 2) - r)]
  have hdet : U * conj U - V * conj V = 1 := by
    simp only [U, V, conj_ofReal, map_one, mul_one]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcosh_c : Complex.cosh (r : ℂ) = (U + conj U) / 2 := by
    rw [← Complex.ofReal_cosh, hcosh_r]; simp [U]
  have hsinh_c : (r : ℂ) = 0 ∨ Complex.sinh (r : ℂ) ≠ 0 := Or.inr (by
    rw [← Complex.ofReal_sinh, hsinh_r]; norm_num)
  have hinv_sinhc : complexInvSinhc (r : ℂ) = (r : ℂ) := by
    rw [complexInvSinhc_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_sinh, hsinh_r, Complex.ofReal_one, div_one]
  have htrue : NormedSpace.exp ((- (matoneNu u : ℂ)) • M) =
      ((γ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hnu_eq, ← hinv_sinhc]
    simpa [M, γ] using matone_exp_sl2 hdet hcosh_c hsinh_c
  have hbad : NormedSpace.exp ((matoneNu u : ℂ) • M) =
      ((gUnneg : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hnu_eq, ← hinv_sinhc]
    simpa [M, gUnneg, U, V] using matone_exp_sl2_unnegated_eq_inv hdet hcosh_c hsinh_c
  have hne1 : ((gUnneg : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠
      ((γ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [gUnneg, γ, V] at h01; norm_num at h01
  have hne2 : ((gUnneg : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠
      -((γ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [gUnneg, γ, coe_su11Mk, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero,
      U] at h00
    have hr0 : (Real.sqrt 2 : ℂ) = 0 := by linear_combination h00 / 2
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (Complex.ofReal_eq_zero.mp hr0)
  have hpsu : (QuotientGroup.mk gUnneg : psu11Group) ≠ QuotientGroup.mk γ := fun h ↦ by
    rw [QuotientGroup.eq] at h
    have hinv_eq : gUnneg⁻¹ = γ := by
      rw [inv_eq_iff_mul_eq_one]
      ext i j
      simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, Subgroup.coe_one,
        SpecialLinearGroup.coe_one, gUnneg, γ, coe_su11Mk]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, U, V] <;>
        norm_num [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hinv_eq] at h
    have hcomm := Subgroup.mem_center_iff.mp h (su11Mk Complex.I 0 (by simp))
    have h01 := congrArg (fun g : su11Subgroup ↦
      ((g : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hcomm
    simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, coe_su11Mk, γ, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, conj_I,
      map_zero, U, V] at h01
    norm_num at h01
    have hsq : Complex.I * (Real.sqrt 2 : ℂ) = 0 := by linear_combination h01 / 4
    exact absurd (mul_eq_zero.mp hsq) (by
      simp [Complex.I_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'])
  exact ⟨htrue, hbad, hne1, hne2, hpsu⟩

/-! ### 3. Watanabe-Strogatz derivative factor (`L557`) and inverse sign (`L561`) -/

/-- Counterexample showing `eq:dot_z_wspaper` (`paper_partial_integration.tex:557`) omits the
`(e^{iφ} w_j)` factor multiplying `(Ż conj Z - Z conj Ż)`: at `Z = 1/2 + t I`, `ζ = 1`, `w = -1`,
the true derivative at `t = 0` is `4 I`, whereas the paper's literal numerator yields `12 I`. -/
theorem erratum_ws_derivative_factor :
    let Z : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + (t : ℂ) * I
    let Z₀ : ℂ := Z 0
    let Z' : ℂ := I
    let φ' : ℝ := 0
    let ζ : ℂ := 1
    let w : ℂ := -1
    let paperDotZ := (Z' + (Z' * conj Z₀ - Z₀ * conj Z') +
        I * (1 - ‖Z₀‖ ^ 2) * (φ' : ℂ) * (ζ * w) - conj Z' * (ζ * w) ^ 2) /
      (1 + 2 * conj Z₀ * (ζ * w) + conj Z₀ ^ 2 * (ζ * w) ^ 2)
    ‖Z₀‖ < 1 ∧ ‖ζ‖ = 1 ∧ ‖w‖ = 1 ∧
      HasDerivAt (fun t ↦ wsMap (Z t) ζ w) (4 * I) 0 ∧
      deriv (fun t ↦ wsMap (Z t) ζ w) 0 = 4 * I ∧
      paperDotZ = 12 * I ∧
      paperDotZ ≠ deriv (fun t ↦ wsMap (Z t) ζ w) 0 := by
  intro Z Z₀ Z' φ' ζ w paperDotZ
  have hZ0 : Z₀ = (1 / 2 : ℂ) := by simp [Z₀, Z]
  have hZ_norm : ‖Z₀‖ < 1 := by rw [hZ0]; norm_num
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))).congr_deriv
      (by simp)
  have hZ_deriv : HasDerivAt Z I 0 := by
    simpa [Z] using (hofReal.mul_const I).const_add (1 / 2 : ℂ)
  have hcZ_eq : (fun t : ℝ ↦ conj (Z t)) = fun t : ℝ ↦ (1 / 2 : ℂ) - (t : ℂ) * I :=
    funext fun t ↦ by
      simp only [Z, map_add, map_div₀, map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
      ring
  have hcZ_deriv : HasDerivAt (fun t ↦ conj (Z t)) (-I) 0 := by
    rw [hcZ_eq]; simpa using ((hofReal.mul_const I).const_sub (1 / 2 : ℂ))
  have hN : HasDerivAt (fun t ↦ ζ * w + Z t) I 0 := by
    simpa using hZ_deriv.const_add (ζ * w)
  have hD : HasDerivAt (fun t ↦ 1 + ζ * conj (Z t) * w) I 0 := by
    have hmul : HasDerivAt (fun t ↦ 1 + ζ * conj (Z t) * w) (ζ * (-I) * w) 0 :=
      ((hcZ_deriv.const_mul ζ).mul_const w).const_add 1
    simpa [ζ, w] using hmul
  have hconj2 : conj (2 : ℂ) = 2 := by apply Complex.ext <;> simp
  have hD0 : 1 + ζ * conj (Z 0) * w ≠ 0 := by
    simp only [Z, ζ, w, Complex.ofReal_zero, zero_mul, add_zero, map_div₀, map_one, hconj2,
      one_mul, mul_neg, mul_one]
    norm_num
  have hws_deriv : HasDerivAt (fun t ↦ wsMap (Z t) ζ w) (4 * I) 0 := by
    have hdiv := hN.fun_div hD hD0
    have hval : (I * (1 + ζ * conj (Z 0) * w) - (ζ * w + Z 0) * I) /
        (1 + ζ * conj (Z 0) * w) ^ 2 = 4 * I := by
      simp only [Z, ζ, w, Complex.ofReal_zero, zero_mul, add_zero, map_div₀, map_one, hconj2,
        one_mul, mul_neg, mul_one]
      ring
    simpa only [wsMap_apply, hval] using hdiv
  have hpaper : paperDotZ = 12 * I := by
    simp only [paperDotZ, hZ0, Z', φ', ζ, w, map_div₀, map_one, hconj2, conj_I,
      Complex.ofReal_zero, mul_zero, zero_mul]
    ring
  refine ⟨hZ_norm, by simp [ζ], by simp [w], hws_deriv, hws_deriv.deriv, hpaper, ?_⟩
  rw [hpaper, hws_deriv.deriv]
  intro h
  have h0 : (8 : ℂ) * I = 0 := by linear_combination h
  exact absurd (mul_eq_zero.mp h0) (by norm_num [Complex.I_ne_zero])

/-- Counterexample showing `eq:wj` (`paper_partial_integration.tex:561`) has the wrong exponential
sign `e^{+iφ}` instead of `e^{-iφ}` (`conj ζ`): at `Z = 0`, `φ = π/2`, `w = 1`, `z = wsMap Z ζ w`,
`wsInvMap Z ζ z = 1 = w` whereas `ζ * (z - Z) / (1 - conj Z * z) = -1 ≠ 1`. -/
theorem erratum_ws_inv_sign :
    let Z : ℂ := 0
    let φ : ℝ := Real.pi / 2
    let ζ : ℂ := Complex.exp (I * (φ : ℂ))
    let w : ℂ := 1
    let z : ℂ := wsMap Z ζ w
    let paperW : ℂ := ζ * (z - Z) / (1 - conj Z * z)
    ‖Z‖ < 1 ∧ ‖ζ‖ = 1 ∧ ‖w‖ = 1 ∧ ‖z‖ = 1 ∧
      wsInvMap Z ζ z = w ∧ paperW = -1 ∧ paperW ≠ w := by
  intro Z φ ζ w z paperW
  have hζ_eq : ζ = I := by
    simp only [ζ, φ, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hz_eq : z = I := by simp [z, wsMap_apply, Z, w, hζ_eq]
  have hinv : wsInvMap Z ζ z = w := by simp [wsInvMap_apply, Z, hζ_eq, hz_eq, w]
  have hpaper : paperW = -1 := by simp [paperW, Z, hζ_eq, hz_eq]
  refine ⟨by simp [Z], by simp [hζ_eq], by simp [w], by simp [hz_eq], hinv, hpaper, ?_⟩
  rw [hpaper]; simp [w]; norm_num

/-! ### 4. Principal-branch failure of `ν(X)` (`paper_partial_integration.tex:527, 1095, 1109`) -/

/-- Exact global lower bound `-(π/2)² ≤ (x² - 1) ν(x)²` for the `k = 0` principal branch `matoneNu`
across all `x : ℝ` (matching Fig. S1), proved via `matoneNu_elliptic_inversion` and odd
symmetry. -/
theorem matoneNu_constraint_ge_neg_pi_div_two_sq (x : ℝ) :
    -(Real.pi / 2) ^ 2 ≤ (x ^ 2 - 1) * matoneNu x ^ 2 := by
  by_cases hhi : 1 ≤ |x|
  · have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith [sq_abs x]
    have hnonneg : 0 ≤ (x ^ 2 - 1) * matoneNu x ^ 2 := mul_nonneg hsq (sq_nonneg _)
    linarith [sq_nonneg (Real.pi / 2)]
  · have hlt : |x| < 1 := not_le.mp hhi
    by_cases hx0 : x = 0
    · subst hx0
      have heq : (0 ^ 2 - 1) * matoneNu 0 ^ 2 = -(Real.pi / 2) ^ 2 := by
        rw [matoneNu_zero]; ring
      linarith
    · have hpos : 0 < |x| := abs_pos.mpr hx0
      let y : ℝ := Real.arccos |x|
      have hy0 : 0 < y :=
        Real.arccos_one ▸ Real.strictAntiOn_arccos ⟨by linarith, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
      have hyhalf : y < Real.pi / 2 := Real.arccos_zero ▸
        Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, hlt.le⟩ hpos
      have hinv := (matoneNu_elliptic_inversion (B := (0 : ℂ)) (Y := y)
        (by simpa using sq_pos_of_pos hy0) (by simpa using sq_lt_sq' (by linarith) hyhalf)).1
      have hX : Real.cos (Real.sqrt (y ^ 2 - ‖(0 : ℂ)‖ ^ 2)) = |x| := by
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
          Real.sqrt_sq hy0.le, y, Real.cos_arccos (by linarith) hlt.le]
      rw [hX, norm_zero, zero_pow two_ne_zero, sub_zero] at hinv
      have hsq_eq : (x ^ 2 - 1) * matoneNu x ^ 2 = (|x| ^ 2 - 1) * matoneNu |x| ^ 2 := by
        rw [sq_abs]
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, matoneNu_neg h.ne, neg_sq]
      nlinarith [Real.pi_pos]

/-- Global lower bound `-π² < (x² - 1) ν(x)²` for the principal branch `matoneNu` across all
`x : ℝ`. -/
theorem matoneNu_constraint_gt_neg_pi_sq (x : ℝ) :
    -Real.pi ^ 2 < (x ^ 2 - 1) * matoneNu x ^ 2 := by
  have h := matoneNu_constraint_ge_neg_pi_div_two_sq x
  nlinarith [Real.pi_pos]

/-- Global lower bound `-π² < (x² - 1) ν_ell(x)²` for the continuous elliptic branch
`matoneNuElliptic x = arccos x / √(1 - x²)` across all `x ∈ (-1, 1)`. -/
theorem matoneNuElliptic_constraint_gt_neg_pi_sq {x : ℝ} (hxlo : -1 < x) (hxhi : x < 1) :
    -Real.pi ^ 2 < (x ^ 2 - 1) * matoneNuElliptic x ^ 2 := by
  let y : ℝ := Real.arccos x
  have hy0 : 0 < y :=
    Real.arccos_one ▸ Real.strictAntiOn_arccos ⟨hxlo.le, hxhi.le⟩ ⟨by norm_num, le_rfl⟩ hxhi
  have hypi : y < Real.pi :=
    Real.arccos_neg_one ▸ Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hxlo.le, hxhi.le⟩ hxlo
  have hinv := (matoneNuElliptic_inversion (B := (0 : ℂ)) (Y := y)
    (by simpa using sq_pos_of_pos hy0) (by simpa using sq_lt_sq' (by linarith) hypi)).1
  have hX : Real.cos (Real.sqrt (y ^ 2 - ‖(0 : ℂ)‖ ^ 2)) = x := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_sq hy0.le, y, Real.cos_arccos hxlo.le hxhi.le]
  rw [hX, norm_zero, zero_pow two_ne_zero, sub_zero] at hinv
  have heq : (x ^ 2 - 1) * matoneNuElliptic x ^ 2 = -(y ^ 2) := by linarith
  rw [heq]; nlinarith [Real.pi_pos]

/-- Counterexample showing that for `B = 0` and `Y = 3π/2`, the paper's principal-branch formula
`X = ± cos(√(Y² - |B|²)) = 0` gives `(X² - 1) ν(X)² + Y² - |B|² = 2π² ≠ 0`, and in fact NO
real `X` satisfies the principal-branch constraint `(X² - 1) ν(X)² + Y² - |B|² = 0` (nor even
the continuous elliptic continuation on `(-1, 1)`). -/
theorem erratum_matone_nu_principal_branch :
    let B : ℂ := 0
    let Y : ℝ := 3 * Real.pi / 2
    let X₀ : ℝ := Real.cos (Real.sqrt (Y ^ 2 - ‖B‖ ^ 2))
    ‖B‖ ^ 2 < Y ^ 2 ∧
      X₀ = 0 ∧
      (X₀ ^ 2 - 1) * matoneNu X₀ ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 2 * Real.pi ^ 2 ∧
      ∀ X : ℝ, (X ^ 2 - 1) * matoneNu X ^ 2 + Y ^ 2 - ‖B‖ ^ 2 ≠ 0 := by
  intro B Y X₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : ‖B‖ ^ 2 < Y ^ 2 := by
    simp only [B, Y, norm_zero, zero_pow two_ne_zero]; positivity
  have hX0 : X₀ = 0 := by
    have hY0 : 0 ≤ Y := by dsimp [Y]; positivity
    simp only [X₀, B, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hY0, Y]
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    simp
  have hnu0_sq : matoneNu 0 ^ 2 = (Real.pi / 2) ^ 2 := by
    rw [matoneNu_zero]
  have hval : (X₀ ^ 2 - 1) * matoneNu X₀ ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 2 * Real.pi ^ 2 := by
    rw [hX0, zero_pow two_ne_zero, zero_sub, neg_one_mul, hnu0_sq]
    simp [B, Y]; ring
  refine ⟨hlo, hX0, hval, fun X hzero ↦ ?_⟩
  have hgt := matoneNu_constraint_gt_neg_pi_sq X
  simp only [B, norm_zero, zero_pow two_ne_zero, sub_zero] at hzero
  dsimp only [Y] at hzero
  nlinarith [sq_pos_of_pos hpi]

end Papers.arxiv_2607_02617
