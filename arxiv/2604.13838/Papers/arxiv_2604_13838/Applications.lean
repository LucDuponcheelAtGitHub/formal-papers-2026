module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Werner Schürmann, Valery Serov, "On
   hyperbolic and rational solutions of the cubically nonlinear Schrödinger equation",
   arXiv:2604.13838 (v2), https://arxiv.org/abs/2604.13838v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13838.Defs

import Papers.arxiv_2604_13838.GeneralReduction
import Papers.arxiv_2604_13838.InvariantsAndRoots
import Papers.arxiv_2604_13838.RationalSolutions

/-!
# Applications, Worked Examples, Amplitude Bounds, and Peregrine Non-Vacuity

Formalizes Section 4 (Examples 1–5) and Section 5 rational Peregrine non-vacuity from
`Breather_solutions_26.tex`.

## Main declarations

- `Papers.arxiv_2604_13838.condC2_ex1`, `ex1_hSol`, `ex1_f0Sol`, `ex1_fSol`, `ex1_phiSol`,
  `ex1_psiSol`, `ex1_repairedEq5_eq_zero`, `ex1_isNLSSolution`, `ex1_literalEq5_ne_zero`
- `Papers.arxiv_2604_13838.brightHSol_zero`, `brightHSol_ode`, `brightHSol_r2Eval_nonpos`,
  `brightHSol_r2Eval_eq_zero_iff`, `brightHSol_ex1_f0_r2_ne_zero`
- `Papers.arxiv_2604_13838.condC2_ex3`, `ex3_hSol`, `ex3_f0Sol`, `ex3_isNLSSolution`,
  `ex3_paper_f0_erratum`
- `Papers.arxiv_2604_13838.condC2_ex4`, `ex4_hSol`, `ex4_f0Sol`, `ex4_fSol`, `ex4_isNLSSolution`,
  `fig8_caption_not_condC2`
- `Papers.arxiv_2604_13838.fSol_zero_zero_of_neg`, `fSol_zero_zero_of_pos`,
  `ex1_amp_bounds`, `ex3_amp_bounds`, `abs_fSol_le_norm_psiSol`,
  `norm_psiSol_le_abs_fSol_zero_zero`, `ex4_max_at_zero_zero_counterexample`
- `Papers.arxiv_2604_13838.condC2Star_peregrine`, `peregrine_psiSol_eq`,
  `peregrine_isNLSSolution`

## Source correspondence

- Example 1 (`Breather_solutions_26.tex:310-342`): `ex1_hSol`, `ex1_f0Sol`, `ex1_fSol`,
  `ex1_phiSol`, `ex1_psiSol`, `ex1_isNLSSolution`.
- Example 2 (`Breather_solutions_26.tex:399-405`): `brightHSol_zero`, `brightHSol_ode`,
  `brightHSol_r2Eval_nonpos`, `brightHSol_ex1_f0_r2_ne_zero`.
- Example 3 & Fig. 8 (`Breather_solutions_26.tex:407-416,443`): `ex3_hSol`, `ex3_f0Sol`,
  `ex3_isNLSSolution`, `fig8_caption_not_condC2`.
- Example 4 (`Breather_solutions_26.tex:418-419`): `ex4_hSol`, `ex4_f0Sol`, `ex4_fSol`,
  `ex4_isNLSSolution`.
- Example 5 (`Breather_solutions_26.tex:421-433`): `fSol_zero_zero_of_neg`,
  `fSol_zero_zero_of_pos`, `ex1_amp_bounds`, `ex3_amp_bounds`,
  `abs_fSol_le_norm_psiSol`, `norm_psiSol_le_abs_fSol_zero_zero`.
- Section 5 (`Breather_solutions_26.tex:494-508`): `condC2Star_peregrine`, `peregrine_psiSol_eq`,
  `peregrine_isNLSSolution`.

## Formalization Notes

- Eq. (5) relative sign at line 326: `ex1_literalEq5_ne_zero` vs `ex1_repairedEq5_eq_zero`.
- Example 2 at line 403: `(C₁)` fails since `brightHSol 0 = 1` (`brightHSol_zero`).
- Example 3 at line 413: printed `/ cosh z` fails `R₂ = 0` (`ex3_paper_f0_erratum`).
- Fig. 8 caption at line 443: printed parameters fail `(C₂)` (`fig8_caption_not_condC2`).
- Example 5 at lines 424–427: global maximum fails at `(0, 0)` when `c₁ < 0`
  (`ex4_max_at_zero_zero_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2604_13838

open Real Complex

/-! ### Auxiliary hyperbolic and radical identities -/

private lemma cosh_two_eq_sq_add_sq (z : ℝ) :
    Real.cosh (2 * z) = Real.cosh z ^ 2 + Real.sinh z ^ 2 :=
  Real.cosh_two_mul z

private lemma cosh_two_eq_two_sinh_sq_add_one (z : ℝ) :
    Real.cosh (2 * z) = 2 * Real.sinh z ^ 2 + 1 := by
  rw [Real.cosh_two_mul, Real.cosh_sq']; ring

private lemma cosh_two_eq_two_cosh_sq_sub_one (z : ℝ) :
    Real.cosh (2 * z) = 2 * Real.cosh z ^ 2 - 1 := by
  rw [Real.cosh_two_mul, Real.sinh_sq]; ring

private lemma sqrt_one_add_cosh_two (z : ℝ) :
    Real.sqrt (1 + Real.cosh (2 * z)) = Real.sqrt 2 * Real.cosh z := by
  rw [show 1 + Real.cosh (2 * z) = (Real.sqrt 2 * Real.cosh z) ^ 2 by
      rw [cosh_two_eq_two_cosh_sq_sub_one, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
    Real.sqrt_sq (by positivity)]

private lemma sign_mul_abs_sinh (z : ℝ) : Real.sign z * |Real.sinh z| = Real.sinh z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Real.sign_of_neg hz, abs_of_neg (Real.sinh_neg_iff.mpr hz)]; ring
  · simp
  · rw [Real.sign_of_pos hz, abs_of_pos (Real.sinh_pos_iff.mpr hz)]; ring

private lemma sqrt_two_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### 1. Example 1 (`a = 1, c₁ = 2, c₂ = 1/4, c₃ = 1`, Akhmediev breather) -/

/-- Parameter tuple `(a, c₁, c₂, c₃) = (1, 2, 1/4, 1)` satisfies `(C₂)`. -/
theorem condC2_ex1 : CondC2 1 2 (1 / 4) 1 := by
  rw [condC2_iff]; norm_num

/-- Closed form of `h(z)` in Example 1, Equation (28). -/
theorem ex1_hSol (z : ℝ) : hSol 2 (1 / 4) z = Real.sinh z ^ 2 / Real.cosh (2 * z) := by
  rw [hSol_def, show (8 : ℝ) * (1 / 4) / 2 = 1 by norm_num, show (2 : ℝ) * z / 2 = z by ring,
    one_mul]

/-- Closed form of `f₀(z)` in Example 1. -/
theorem ex1_f0Sol (z : ℝ) :
    f0Sol 2 (1 / 4) z = -(Real.cosh z + Real.sqrt 2) / Real.sqrt (Real.cosh (2 * z)) := by
  rw [f0Sol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
  have hsqrt8 : Real.sqrt ((1 / 4 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
    rw [show (1 / 4 : ℝ) / 2 = (1 / (2 * Real.sqrt 2)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt8, sqrt_one_add_cosh_two]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Closed form of `f(t, z)` in Example 1, Equation (29). -/
theorem ex1_fSol (t z : ℝ) :
    fSol 2 (1 / 4) t z =
      (Real.cos t * Real.cosh z + Real.sqrt 2 * Real.sinh z ^ 2) /
        (Real.sqrt (Real.cosh (2 * z)) * (Real.cos t - Real.sqrt 2 * Real.cosh z)) := by
  rw [fSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
  norm_num [show (2 : ℝ) * z / 2 = z by ring]

/-- Initial value `f(0, z) = f₀(z)` in Example 1. -/
theorem ex1_fSol_zero (z : ℝ) : fSol 2 (1 / 4) 0 z = f0Sol 2 (1 / 4) z :=
  fSol_zero_eq_f0Sol 2 (1 / 4) z

/-- Closed form of the phase `φ(z)` in Example 1, Equation (30). -/
theorem ex1_phiSol (z : ℝ) : phiSol 2 z = z + Real.arctan (Real.tanh z) := by
  rw [phiSol_def, show (2 : ℝ) * z / 2 = z by ring]

/-- Closed form of the Akhmediev breather `Ψ(t, z)` in Example 1, Equation (32). -/
theorem ex1_psiSol (t z : ℝ) :
    psiSol 2 (1 / 4) t z =
      (((Real.cos t : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 * Real.sinh z : ℝ) : ℂ)) /
        (((Real.cos t - Real.sqrt 2 * Real.cosh z : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (z : ℂ)) := by
  rw [psiSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
  norm_num [show (2 : ℝ) * z / 2 = z by ring]

/-- Vanishing of the sign-repaired compatibility residual `T_corr` in Example 1. -/
theorem ex1_repairedEq5_eq_zero (t z : ℝ) :
    repairedEq5Residual 1 2 (fSol 2 (1 / 4)) (hSol 2 (1 / 4)) t z = 0 :=
  repairedEq5Residual_fSol_eq_zero condC2_ex1 t z

/-- The Akhmediev breather of Example 1 is a global classical solution of the cubic NLSE. -/
theorem ex1_isNLSSolution : PaperLib.PDE.IsNLSSolution 1 id (fun z t ↦ psiSol 2 (1 / 4) t z) :=
  psiSol_isNLSSolution condC2_ex1

/-- Exact closed form of the literal Equation (5) residual at `t = 0` in Example 1. -/
theorem ex1_literalEq5_zero_eq (z : ℝ) :
    literalEq5Residual 1 2 (fSol 2 (1 / 4)) (hSol 2 (1 / 4)) 0 z =
      2 * Real.sinh z * (1 + 2 * Real.sqrt 2 * Real.cosh z) /
        (Real.cosh (2 * z) * Real.sqrt (Real.cosh (2 * z))) := by
  have hrep := ex1_repairedEq5_eq_zero 0 z
  rw [repairedEq5Residual_def] at hrep
  rw [literalEq5Residual_def, show deriv (fun s ↦ fSol 2 (1 / 4) 0 s) z =
      -(Real.sign z * Real.sqrt (hSol 2 (1 / 4) z) *
        (2 - 3 * 1 * hSol 2 (1 / 4) z - 1 * fSol 2 (1 / 4) 0 z ^ 2)) by linarith]
  rw [ex1_hSol, ex1_fSol_zero, ex1_f0Sol]
  have hch_pos := Real.cosh_pos (2 * z)
  have hsq : Real.sqrt (Real.sinh z ^ 2 / Real.cosh (2 * z)) =
      |Real.sinh z| / Real.sqrt (Real.cosh (2 * z)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsq, show Real.sign z * (|Real.sinh z| / Real.sqrt (Real.cosh (2 * z))) =
      (Real.sign z * |Real.sinh z|) / Real.sqrt (Real.cosh (2 * z)) by ring, sign_mul_abs_sinh,
    div_pow, Real.sq_sqrt hch_pos.le]
  have hD_ne : Real.sqrt (Real.cosh (2 * z)) ≠ 0 := Real.sqrt_ne_zero'.mpr hch_pos
  have hch_ne : Real.cosh (2 * z) ≠ 0 := hch_pos.ne'
  field_simp
  rw [add_sq, Real.sq_sqrt (by norm_num), cosh_two_eq_sq_add_sq, Real.cosh_sq]
  ring

/-- Counterexample showing that the literal sign in Equation (5) gives `T(0, z) ≠ 0` for all
`z ≠ 0` in Example 1. -/
theorem ex1_literalEq5_ne_zero {z : ℝ} (hz : z ≠ 0) :
    literalEq5Residual 1 2 (fSol 2 (1 / 4)) (hSol 2 (1 / 4)) 0 z ≠ 0 := by
  rw [ex1_literalEq5_zero_eq]
  have hsh : Real.sinh z ≠ 0 := Real.sinh_ne_zero.mpr hz
  have hfac : 0 < 1 + 2 * Real.sqrt 2 * Real.cosh z := by positivity
  have hden : Real.cosh (2 * z) * Real.sqrt (Real.cosh (2 * z)) ≠ 0 :=
    mul_ne_zero (Real.cosh_pos _).ne' (Real.sqrt_ne_zero'.mpr (Real.cosh_pos _))
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hsh) hfac.ne') hden

/-! ### 2. Example 2 (`h₀ = 1`, bright solitary profile `brightHSol`) -/

/-- At `z = 0`, `brightHSol 0 = 1`, so condition `(C₁)` fails. -/
theorem brightHSol_zero : brightHSol 0 = 1 ∧ ¬CondC1 (brightHSol 0) := by
  have h0 : brightHSol 0 = 1 := by simp [brightHSol_def]
  exact ⟨h0, by rw [h0, condC1_iff]; norm_num⟩

/-- Pointwise derivative of `brightHSol` on `ℝ`. -/
theorem brightHSol_hasDerivAt (z : ℝ) :
    HasDerivAt brightHSol (-Real.sinh (2 * z) / Real.cosh (2 * z) ^ 2) z := by
  have hfun : brightHSol = fun s ↦ (1 + (Real.cosh (2 * s))⁻¹) / 2 := funext fun s ↦ by
    have hch : Real.cosh (2 * s) ≠ 0 := (Real.cosh_pos _).ne'
    rw [brightHSol_def]
    field_simp
    rw [cosh_two_eq_two_cosh_sq_sub_one]; ring
  rw [hfun]
  have harg : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
  have hinv := (harg.cosh).inv (Real.cosh_pos _).ne'
  refine (((hasDerivAt_const z 1).fun_add hinv).div_const 2).congr_deriv ?_
  ring

/-- `brightHSol` satisfies the quartic ODE `(h')² = R₁(h)` with Example 1 parameters. -/
theorem brightHSol_ode (z : ℝ) :
    deriv brightHSol z ^ 2 = r1Eval 1 2 (1 / 4) 1 (brightHSol z) := by
  rw [(brightHSol_hasDerivAt z).deriv, ← four_mul_h_mul_r2Radicand_eq_r1Eval,
    r2Radicand_of_condC2 condC2_ex1, brightHSol_def]
  have hch_ne := (Real.cosh_pos (2 * z)).ne'
  field_simp
  rw [cosh_two_eq_two_cosh_sq_sub_one, Real.sinh_two_mul, mul_pow, mul_pow, Real.cosh_sq]
  ring

/-- Exact quartic factorization of `R₂(f, z)` along `brightHSol z`. -/
theorem brightHSol_r2Eval_eq (z f : ℝ) :
    r2Eval 1 2 (1 / 4) 1 (brightHSol z) f =
      -(1 / 2 : ℝ) * (f + |Real.sinh z| / Real.sqrt (Real.cosh (2 * z))) ^ 2 *
        ((f - |Real.sinh z| / Real.sqrt (Real.cosh (2 * z))) ^ 2 + 2 / Real.cosh (2 * z)) := by
  have hch_pos := Real.cosh_pos (2 * z)
  have hrad : r2Radicand 1 2 (1 / 4) 1 (brightHSol z) =
      (|Real.sinh z| / (Real.cosh (2 * z) * Real.sqrt (Real.cosh (2 * z)))) ^ 2 := by
    rw [r2Radicand_of_condC2 condC2_ex1, brightHSol_def]
    have hch_ne := hch_pos.ne'
    have hD_ne : Real.sqrt (Real.cosh (2 * z)) ≠ 0 := Real.sqrt_ne_zero'.mpr hch_pos
    rw [div_pow, mul_pow, Real.sq_sqrt hch_pos.le, sq_abs]
    field_simp
    rw [cosh_two_eq_two_cosh_sq_sub_one, Real.cosh_sq]
    ring
  rw [r2Eval_def, r2Alpha_apply, r2Gamma_apply, r2Delta_def, r2Epsilon_apply, hrad,
    Real.sqrt_sq (by positivity), brightHSol_def]
  set s := |Real.sinh z|
  set D := Real.sqrt (Real.cosh (2 * z))
  have hs2 : Real.sinh z ^ 2 = s ^ 2 := (sq_abs _).symm
  have hC2 : Real.cosh z ^ 2 = s ^ 2 + 1 := by rw [Real.cosh_sq, hs2]
  have hch_eq : Real.cosh (2 * z) = D ^ 2 := (Real.sq_sqrt hch_pos.le).symm
  have hD_sq : D ^ 2 = 2 * s ^ 2 + 1 := by
    rw [← hch_eq, cosh_two_eq_two_sinh_sq_add_one, hs2]
  have hD_ne : D ≠ 0 := Real.sqrt_ne_zero'.mpr hch_pos
  rw [hch_eq, hC2]
  field_simp
  ring_nf
  rw [show D ^ 4 = (D ^ 2) ^ 2 by ring, hD_sq]
  ring

/-- Along `brightHSol z`, `R₂(f, z) ≤ 0` globally for all `z, f : ℝ`. -/
theorem brightHSol_r2Eval_nonpos (z f : ℝ) : r2Eval 1 2 (1 / 4) 1 (brightHSol z) f ≤ 0 := by
  rw [brightHSol_r2Eval_eq]
  have hpos : 0 < (f - |Real.sinh z| / Real.sqrt (Real.cosh (2 * z))) ^ 2 +
      2 / Real.cosh (2 * z) := by
    have := Real.cosh_pos (2 * z); positivity
  have hsq : 0 ≤ (1 / 2 : ℝ) * (f + |Real.sinh z| / Real.sqrt (Real.cosh (2 * z))) ^ 2 := by
    positivity
  linarith [mul_nonneg hsq hpos.le]

/-- Characterization of the unique double real root of `R₂(f, z) = 0` along `brightHSol z`. -/
theorem brightHSol_r2Eval_eq_zero_iff (z f : ℝ) :
    r2Eval 1 2 (1 / 4) 1 (brightHSol z) f = 0 ↔
      f = -|Real.sinh z| / Real.sqrt (Real.cosh (2 * z)) := by
  rw [brightHSol_r2Eval_eq]
  have hpos : 0 < (f - |Real.sinh z| / Real.sqrt (Real.cosh (2 * z))) ^ 2 +
      2 / Real.cosh (2 * z) := by
    have := Real.cosh_pos (2 * z); positivity
  simp only [mul_eq_zero, hpos.ne', or_false, neg_eq_zero, one_div, inv_eq_zero,
    OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff]
  rw [add_eq_zero_iff_eq_neg, neg_div]

/-- The Example 1 initial profile `f₀(0)` does not annihilate `R₂` along `brightHSol 0`. -/
theorem brightHSol_ex1_f0_r2_ne_zero :
    r2Eval 1 2 (1 / 4) 1 (brightHSol 0) (f0Sol 2 (1 / 4) 0) ≠ 0 := by
  rw [ne_eq, brightHSol_r2Eval_eq_zero_iff, ex1_f0Sol]
  simp only [Real.sinh_zero, abs_zero, neg_zero, Real.cosh_zero, mul_zero, Real.sqrt_one, div_one]
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### 3. Example 3 (`a = 1/8, c₁ = 1, c₂ = 1/2, c₃ = 1`) -/

/-- Parameter tuple `(a, c₁, c₂, c₃) = (1/8, 1, 1/2, 1)` satisfies `(C₂)`. -/
theorem condC2_ex3 : CondC2 (1 / 8) 1 (1 / 2) 1 := by
  rw [condC2_iff]; norm_num

/-- Closed form of `h(z)` in Example 3, Equation (34). -/
theorem ex3_hSol (z : ℝ) : hSol 1 (1 / 2) z = 4 * Real.sinh (z / 2) ^ 2 / Real.cosh z := by
  rw [hSol_def, show (8 : ℝ) * (1 / 2) / 1 = 4 by norm_num, one_mul]

/-- Corrected closed form of `f₀(z)` in Example 3 (with `√(cosh z)` in the denominator). -/
theorem ex3_f0Sol (z : ℝ) :
    f0Sol 1 (1 / 2) z =
      -Real.sqrt 2 * (2 + Real.sqrt (1 + Real.cosh z)) / Real.sqrt (Real.cosh z) := by
  rw [f0Sol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
  have hsqrt : -2 * Real.sqrt ((1 / 2 : ℝ) / 1) = -Real.sqrt 2 := by
    rw [div_one, show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
    ring
  rw [one_mul, hsqrt]; ring

/-- Vanishing of `T_corr` for Example 3. -/
theorem ex3_repairedEq5_eq_zero (t z : ℝ) :
    repairedEq5Residual (1 / 8) 1 (fSol 1 (1 / 2)) (hSol 1 (1 / 2)) t z = 0 :=
  repairedEq5Residual_fSol_eq_zero condC2_ex3 t z

/-- Example 3 defines a global classical solution of `i Ψ_z + Ψ_{tt} + (1/8) |Ψ|² Ψ = 0`. -/
theorem ex3_isNLSSolution :
    PaperLib.PDE.IsNLSSolution (1 / 8) id (fun z t ↦ psiSol 1 (1 / 2) t z) :=
  psiSol_isNLSSolution condC2_ex3

private lemma cosh_one_lt_two : Real.cosh 1 < 1.61 := by
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv_le : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hbd := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum, abs_sub_le_iff] at hbd
  have hexp_le : Real.exp 1 ≤ 261 / 96 := by norm_num at hbd; linarith [hbd.2]
  rw [Real.cosh_eq]
  linarith

private lemma ex3_erratum_alg {C D : ℝ} (hD_ne : D ≠ 0) (hD2 : D ^ 2 = 2 * C ^ 2 - 1) :
    2 * D ^ 6 * (-(1 / 16 : ℝ) * ((-2 * (C + Real.sqrt 2) / D ^ 2) ^ 4 -
        (-2 * (C + Real.sqrt 2) / D) ^ 4) +
      ((C ^ 2 + 1) / (2 * D ^ 2)) * ((-2 * (C + Real.sqrt 2) / D ^ 2) ^ 2 -
        (-2 * (C + Real.sqrt 2) / D) ^ 2) +
      (-2 * C / D ^ 3) * (-2 * (C + Real.sqrt 2) / D ^ 2 - -2 * (C + Real.sqrt 2) / D)) =
    (-2 * (C + Real.sqrt 2) / D ^ 2 - -2 * (C + Real.sqrt 2) / D) *
      (2 * (C + Real.sqrt 2) * (1 + D) * (-C ^ 4 + 2 * Real.sqrt 2 * C ^ 3 + C ^ 2 + 1) -
        4 * C * (2 * C ^ 2 - 1) * D) := by
  set f₀ := -2 * (C + Real.sqrt 2) / D
  set fp := -2 * (C + Real.sqrt 2) / D ^ 2
  have hfact : -(1 / 16 : ℝ) * (fp ^ 4 - f₀ ^ 4) +
        ((C ^ 2 + 1) / (2 * D ^ 2)) * (fp ^ 2 - f₀ ^ 2) + (-2 * C / D ^ 3) * (fp - f₀) =
      (fp - f₀) * (-(1 / 16 : ℝ) * (fp ^ 3 + fp ^ 2 * f₀ + fp * f₀ ^ 2 + f₀ ^ 3) +
        ((C ^ 2 + 1) / (2 * D ^ 2)) * (fp + f₀) - 2 * C / D ^ 3) := by ring
  have hmul : 2 * D ^ 6 * ((fp - f₀) *
        (-(1 / 16 : ℝ) * (fp ^ 3 + fp ^ 2 * f₀ + fp * f₀ ^ 2 + f₀ ^ 3) +
          ((C ^ 2 + 1) / (2 * D ^ 2)) * (fp + f₀) - 2 * C / D ^ 3)) =
      (fp - f₀) * (2 * D ^ 6 *
        (-(1 / 16 : ℝ) * (fp ^ 3 + fp ^ 2 * f₀ + fp * f₀ ^ 2 + f₀ ^ 3) +
          ((C ^ 2 + 1) / (2 * D ^ 2)) * (fp + f₀) - 2 * C / D ^ 3)) := by ring
  change 2 * D ^ 6 * _ = (fp - f₀) * _
  rw [hfact, hmul]
  congr 1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2]
  have hD3 : D ^ 3 = (2 * C ^ 2 - 1) * D := by rw [pow_succ, hD2]
  dsimp only [f₀, fp]
  field_simp
  ring_nf
  simp only [hD3, hD2, hs3, hs2]
  ring

private lemma ex3_erratum_poly_pos {C D : ℝ} (hC1 : 1 ≤ C) (hC2 : C ≤ 1.2)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 1.42) (hCh : 2 * C ^ 2 - 1 ≤ 1.61) (hs2 : 1.4142 ≤ Real.sqrt 2) :
    0 < 2 * (C + Real.sqrt 2) * (1 + D) * (-C ^ 4 + 2 * Real.sqrt 2 * C ^ 3 + C ^ 2 + 1) -
      4 * C * (2 * C ^ 2 - 1) * D := by
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC1
  have hCsq : 1 ≤ C ^ 2 := one_le_pow₀ hC1
  have hlin : 1.6 ≤ 2 * Real.sqrt 2 - C := by linarith
  have hfac1 : 3.6 ≤ -C ^ 4 + 2 * Real.sqrt 2 * C ^ 3 + C ^ 2 + 1 := by
    rw [show -C ^ 4 + 2 * Real.sqrt 2 * C ^ 3 + C ^ 2 + 1 =
        C ^ 3 * (2 * Real.sqrt 2 - C) + C ^ 2 + 1 by ring]
    have hprod : 1.6 ≤ C ^ 3 * (2 * Real.sqrt 2 - C) := by
      have := mul_le_mul hC3 hlin (by norm_num) (by linarith)
      linarith
    linarith
  have h2 : 4.8 ≤ 2 * (C + Real.sqrt 2) := by linarith
  have h3 : 2 ≤ 1 + D := by linarith
  have h23 : 9.6 ≤ 2 * (C + Real.sqrt 2) * (1 + D) := by nlinarith only [h2, h3]
  have h4 : 34 ≤ 2 * (C + Real.sqrt 2) * (1 + D) *
      (-C ^ 4 + 2 * Real.sqrt 2 * C ^ 3 + C ^ 2 + 1) := by nlinarith only [h23, hfac1]
  have hch_nonneg : 0 ≤ 2 * C ^ 2 - 1 := by nlinarith only [hCsq]
  have hCD : 4 * C * (2 * C ^ 2 - 1) ≤ 8 := by nlinarith only [hC1, hC2, hCh, hch_nonneg]
  have h5 : 4 * C * (2 * C ^ 2 - 1) * D ≤ 12 := by nlinarith only [hCD, hD1, hD2]
  linarith

/-- Erratum verification for Equation (35): omitting the square root on `cosh z` causes
`R₂(f_paper(1), 1) ≠ 0`. -/
theorem ex3_paper_f0_erratum :
    r2Eval (1 / 8) 1 (1 / 2) 1 (hSol 1 (1 / 2) 1)
      (-Real.sqrt 2 * (2 + Real.sqrt (1 + Real.cosh 1)) / Real.cosh 1) ≠ 0 := by
  set h₁ := hSol 1 (1 / 2) 1
  set f₀ := f0Sol 1 (1 / 2) 1
  set fp := -Real.sqrt 2 * (2 + Real.sqrt (1 + Real.cosh 1)) / Real.cosh 1
  set C := Real.cosh (1 / 2)
  set D := Real.sqrt (Real.cosh 1)
  have hch_gt1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hch_lt : Real.cosh 1 < 1.61 := cosh_one_lt_two
  have hD_gt1 : 1 < D := by dsimp [D]; rw [Real.lt_sqrt zero_le_one, one_pow]; exact hch_gt1
  have hD2 : D ^ 2 = Real.cosh 1 := Real.sq_sqrt (Real.cosh_pos 1).le
  have hD_lt : D < 1.42 := by nlinarith only [hD2, hch_lt, Real.sqrt_nonneg (Real.cosh 1)]
  have hC_gt1 : 1 < C := Real.one_lt_cosh.mpr (by norm_num)
  have hC_sq : 2 * C ^ 2 - 1 = Real.cosh 1 := by
    have h := (cosh_two_eq_two_cosh_sq_sub_one (1 / 2)).symm
    rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  have hch_sh : Real.cosh 1 = 2 * Real.sinh (1 / 2) ^ 2 + 1 := by
    have h := cosh_two_eq_two_sinh_sq_add_one (1 / 2)
    rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  have h1ch : Real.sqrt (1 + Real.cosh 1) = Real.sqrt 2 * C := by
    have h := sqrt_one_add_cosh_two (1 / 2)
    rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  have hC_lt : C < 1.2 := by nlinarith only [hC_sq, hch_lt, hC_gt1]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_bd := sqrt_two_bounds
  have hf0_eq : f₀ = -2 * (C + Real.sqrt 2) / D := by
    dsimp [f₀, C, D]; rw [ex3_f0Sol, h1ch]; ring_nf; rw [hs2_sq]; ring
  have hfp_eq : fp = -2 * (C + Real.sqrt 2) / D ^ 2 := by
    dsimp [fp, C]; rw [hD2, h1ch]; ring_nf; rw [hs2_sq]; ring
  have hdiff_pos : 0 < fp - f₀ := by
    rw [hf0_eq, hfp_eq, show -2 * (C + Real.sqrt 2) / D ^ 2 - -2 * (C + Real.sqrt 2) / D =
        2 * (C + Real.sqrt 2) * (D - 1) / D ^ 2 by field_simp; ring]
    positivity
  have hr2_f0 : r2Eval (1 / 8) 1 (1 / 2) 1 h₁ f₀ = 0 := r2Eval_f0Sol_eq_zero condC2_ex3 1
  have hrad : Real.sqrt (r2Radicand (1 / 8) 1 (1 / 2) 1 h₁) = C / D ^ 3 := by
    have hsq : r2Radicand (1 / 8) 1 (1 / 2) 1 h₁ = (C / D ^ 3) ^ 2 := by
      rw [r2Radicand_of_condC2 condC2_ex3]
      dsimp [h₁]; rw [ex3_hSol]
      have hch_ne : Real.cosh 1 ≠ 0 := by linarith
      have hD_ne : D ≠ 0 := by linarith
      field_simp
      rw [show D ^ 6 = (D ^ 2) ^ 3 by ring, hD2, hch_sh, Real.cosh_sq]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hgam : 6 * r2Gamma (1 / 8) 1 h₁ = (C ^ 2 + 1) / (2 * D ^ 2) := by
    rw [r2Gamma_apply]; dsimp [h₁]; rw [ex3_hSol]
    have hch_ne : Real.cosh 1 ≠ 0 := by linarith
    field_simp; rw [hD2, hch_sh, Real.cosh_sq]; ring
  have hr2_diff : 2 * D ^ 6 * (r2Eval (1 / 8) 1 (1 / 2) 1 h₁ fp -
        r2Eval (1 / 8) 1 (1 / 2) 1 h₁ f₀) =
      (fp - f₀) * (2 * (C + Real.sqrt 2) * (1 + D) *
        (-C ^ 4 + 2 * Real.sqrt 2 * C ^ 3 + C ^ 2 + 1) - 4 * C * (2 * C ^ 2 - 1) * D) := by
    have halg := ex3_erratum_alg (C := C) (D := D) (by linarith) (hD2.trans hC_sq.symm)
    rw [r2Eval_def, r2Eval_def, r2Alpha_apply, hgam, r2Delta_def, hrad, hf0_eq, hfp_eq]
    convert halg using 2
    ring
  have hpoly_pos : 0 < 2 * (C + Real.sqrt 2) * (1 + D) *
      (-C ^ 4 + 2 * Real.sqrt 2 * C ^ 3 + C ^ 2 + 1) - 4 * C * (2 * C ^ 2 - 1) * D :=
    ex3_erratum_poly_pos hC_gt1.le hC_lt.le hD_gt1.le hD_lt.le
      (by linarith [hC_sq, hch_lt]) hs2_bd.1.le
  rw [hr2_f0, sub_zero] at hr2_diff
  have hlhs_pos : 0 < 2 * D ^ 6 * r2Eval (1 / 8) 1 (1 / 2) 1 h₁ fp := by
    rw [hr2_diff]; exact mul_pos hdiff_pos hpoly_pos
  intro h0
  rw [h0, mul_zero] at hlhs_pos
  exact lt_irrefl 0 hlhs_pos

/-! ### 4. Example 4 (`a = -1, c₁ = -2, c₂ = -1/4, c₃ = 1`) and Fig. 8 caption -/

/-- Parameter tuple `(a, c₁, c₂, c₃) = (-1, -2, -1/4, 1)` satisfies `(C₂)`. -/
theorem condC2_ex4 : CondC2 (-1) (-2) (-1 / 4) 1 := by
  rw [condC2_iff]; norm_num

/-- Closed form of `h(z)` in Example 4. -/
theorem ex4_hSol (z : ℝ) : hSol (-2) (-1 / 4) z = Real.sinh z ^ 2 / Real.cosh (2 * z) := by
  rw [hSol_def, show (8 : ℝ) * (-1 / 4) / (-2) = 1 by norm_num, show (-2 : ℝ) * z / 2 = -z by ring,
    Real.sinh_neg, neg_sq, show (-2 : ℝ) * z = -(2 * z) by ring, Real.cosh_neg, one_mul]

/-- Closed form of `f₀(z)` in Example 4. -/
theorem ex4_f0Sol (z : ℝ) :
    f0Sol (-2) (-1 / 4) z = (Real.cosh z - Real.sqrt 2) / Real.sqrt (Real.cosh (2 * z)) := by
  rw [f0Sol_def, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (-2 : ℝ) < 0) h]
  have hsqrt8 : Real.sqrt ((-1 / 4 : ℝ) / (-2)) = 1 / (2 * Real.sqrt 2) := by
    rw [show (-1 / 4 : ℝ) / (-2) = (1 / (2 * Real.sqrt 2)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt8, show (-2 : ℝ) * z = -(2 * z) by ring, Real.cosh_neg, sqrt_one_add_cosh_two]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Closed form of `f(t, z)` in Example 4. -/
theorem ex4_fSol (t z : ℝ) :
    fSol (-2) (-1 / 4) t z =
      (-Real.cosh t * Real.cosh z + Real.sqrt 2 * Real.sinh z ^ 2) /
        (Real.sqrt (Real.cosh (2 * z)) * (Real.cosh t + Real.sqrt 2 * Real.cosh z)) := by
  rw [fSol_def, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (-2 : ℝ) < 0) h]
  rw [show (-2 : ℝ) * z / 2 = -z by ring, show (-2 : ℝ) * z = -(2 * z) by ring,
    Real.cosh_neg, Real.sinh_neg, neg_sq]
  norm_num

/-- Vanishing of `T_corr` for Example 4. -/
theorem ex4_repairedEq5_eq_zero (t z : ℝ) :
    repairedEq5Residual (-1) (-2) (fSol (-2) (-1 / 4)) (hSol (-2) (-1 / 4)) t z = 0 :=
  repairedEq5Residual_fSol_eq_zero condC2_ex4 t z

/-- Example 4 defines a global classical solution of `i Ψ_z + Ψ_{tt} - |Ψ|² Ψ = 0`. -/
theorem ex4_isNLSSolution :
    PaperLib.PDE.IsNLSSolution (-1) id (fun z t ↦ psiSol (-2) (-1 / 4) t z) :=
  psiSol_isNLSSolution condC2_ex4

/-- The parameter tuple printed in the caption of Figure 8 (`a = 1/8, c₁ = -2, c₂ = -1/4, c₃ = 1`)
does not satisfy `(C₂)`. -/
theorem fig8_caption_not_condC2 : ¬CondC2 (1 / 8) (-2) (-1 / 4) 1 := by
  rw [condC2_iff]; norm_num

/-! ### 5. Example 5 (Maximal amplitude, Eqs. (36)–(37), and global bounds) -/

/-- Value `f(0, 0) = 2 (√2 - 2) √(c₂ / c₁)` when `c₁ < 0`. -/
theorem fSol_zero_zero_of_neg (c₁ c₂ : ℝ) (hc₁ : c₁ < 0) :
    fSol c₁ c₂ 0 0 = 2 * (Real.sqrt 2 - 2) * Real.sqrt (c₂ / c₁) := by
  rw [fSol_zero_eq_f0Sol c₁ c₂ 0, f0Sol_def, ite_eq_left_iff.mpr fun h ↦ absurd hc₁ h]
  simp only [mul_zero, Real.cosh_zero, one_add_one_eq_two, Real.sqrt_one, div_one]
  ring

/-- Value `f(0, 0) = -2 (√2 + 2) √(c₂ / c₁)` when `0 < c₁`. -/
theorem fSol_zero_zero_of_pos (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) :
    fSol c₁ c₂ 0 0 = -2 * (Real.sqrt 2 + 2) * Real.sqrt (c₂ / c₁) := by
  rw [fSol_zero_eq_f0Sol c₁ c₂ 0, f0Sol_def, ite_eq_right_iff.mpr fun h ↦ absurd h hc₁.not_gt]
  simp only [mul_zero, Real.cosh_zero, one_add_one_eq_two, Real.sqrt_one, div_one]
  ring

/-- Exact amplitude values and interval bounds `(2.41, 2.42)` and `(0.41, 0.42)` for Example 1
(`c₂ / c₁ = 1 / 8`). -/
theorem ex1_amp_bounds :
    |fSol 2 (1 / 4) 0 0| = 1 + Real.sqrt 2 ∧
      (2.41 : ℝ) < |fSol 2 (1 / 4) 0 0| ∧ |fSol 2 (1 / 4) 0 0| < 2.42 ∧
      |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 4 : ℝ) / 2)| = Real.sqrt 2 - 1 ∧
      (0.41 : ℝ) < |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 4 : ℝ) / 2)| ∧
      |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 4 : ℝ) / 2)| < 0.42 := by
  have hsqrt : Real.sqrt ((1 / 4 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
    rw [show (1 / 4 : ℝ) / 2 = (1 / (2 * Real.sqrt 2)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbd := sqrt_two_bounds
  have h1 : fSol 2 (1 / 4) 0 0 = -(1 + Real.sqrt 2) := by
    rw [fSol_zero_zero_of_pos 2 (1 / 4) (by norm_num), hsqrt]
    field_simp; ring_nf; rw [hs2_sq]; ring
  have h2 : 2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 4 : ℝ) / 2) = -(Real.sqrt 2 - 1) := by
    rw [hsqrt]; field_simp; ring_nf; rw [hs2_sq]; ring
  have ha1 : |fSol 2 (1 / 4) 0 0| = 1 + Real.sqrt 2 := by
    rw [h1, abs_neg, abs_of_nonneg (by positivity)]
  have ha2 : |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 4 : ℝ) / 2)| = Real.sqrt 2 - 1 := by
    rw [h2, abs_neg, abs_of_nonneg (by linarith)]
  exact ⟨ha1, by linarith, by linarith, ha2, by linarith, by linarith⟩

/-- Exact amplitude values and interval bounds `(4.82, 4.83)` and `(0.82, 0.83)` for Example 3
(`c₂ / c₁ = 1 / 2`). -/
theorem ex3_amp_bounds :
    |fSol 1 (1 / 2) 0 0| = 2 + 2 * Real.sqrt 2 ∧
      (4.82 : ℝ) < |fSol 1 (1 / 2) 0 0| ∧ |fSol 1 (1 / 2) 0 0| < 4.83 ∧
      |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 2 : ℝ) / 1)| = 2 * Real.sqrt 2 - 2 ∧
      (0.82 : ℝ) < |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 2 : ℝ) / 1)| ∧
      |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 2 : ℝ) / 1)| < 0.83 := by
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) / 1) = Real.sqrt 2 / 2 := by
    rw [div_one, show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbd := sqrt_two_bounds
  have h1 : fSol 1 (1 / 2) 0 0 = -(2 + 2 * Real.sqrt 2) := by
    rw [fSol_zero_zero_of_pos 1 (1 / 2) (by norm_num), hsqrt]
    ring_nf; rw [hs2_sq]; ring
  have h2 : 2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 2 : ℝ) / 1) = -(2 * Real.sqrt 2 - 2) := by
    rw [hsqrt]; ring_nf; rw [hs2_sq]; ring
  have ha1 : |fSol 1 (1 / 2) 0 0| = 2 + 2 * Real.sqrt 2 := by
    rw [h1, abs_neg, abs_of_nonneg (by positivity)]
  have ha2 : |2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 2 : ℝ) / 1)| = 2 * Real.sqrt 2 - 2 := by
    rw [h2, abs_neg, abs_of_nonneg (by linarith)]
  exact ⟨ha1, by linarith, by linarith, ha2, by linarith, by linarith⟩

/-- Globally under `(C₂)`, `|f(t, z)| ≤ ‖Ψ(t, z)‖` for all `t, z : ℝ`. -/
theorem abs_fSol_le_norm_psiSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (t z : ℝ) :
    |fSol c₁ c₂ t z| ≤ ‖psiSol c₁ c₂ t z‖ := by
  rw [← psiAnsatz_fSol_eq_psiSol hC t z, psiAnsatz_def]
  have hnorm_sq : ‖((fSol c₁ c₂ t z : ℂ) + Complex.I * (dSol c₁ c₂ z : ℂ)) *
      Complex.exp (Complex.I * (phiSol c₁ z : ℂ))‖ ^ 2 =
      fSol c₁ c₂ t z ^ 2 + dSol c₁ c₂ z ^ 2 := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Globally under `(C₂)` with `0 < c₁`, `‖Ψ(t, z)‖ ≤ |f(0, 0)|` (and hence `|f(t, z)| ≤ |f(0, 0)|`)
for all `t, z : ℝ`. -/
theorem norm_psiSol_le_abs_fSol_zero_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hc₁ : 0 < c₁) (t z : ℝ) :
    ‖psiSol c₁ c₂ t z‖ ≤ |fSol c₁ c₂ 0 0| := by
  have hc₂ : 0 < c₂ := pos_of_mul_pos_right (condC2_c1_mul_c2_pos hC) hc₁.le
  have hamp_pos : 0 < 8 * c₂ / c₁ := by positivity
  set u := Real.cos (Real.sqrt (|c₁| / 2) * t)
  set C := Real.cosh (c₁ * z / 2)
  set S := Real.sinh (c₁ * z / 2)
  have hu_bd : u ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hu_le : u ≤ 1 := Real.cos_le_one _
  have hC_ge : 1 ≤ C := Real.one_le_cosh _
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2_sq]
  have hs2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hden1_pos : 0 < Real.sqrt 2 * C - 1 := by nlinarith
  have hden_pos : 0 < Real.sqrt 2 * C - u := by linarith
  have hnorm_sq : ‖psiSol c₁ c₂ t z‖ ^ 2 =
      (8 * c₂ / c₁) * ((u ^ 2 + 2 * S ^ 2) / (Real.sqrt 2 * C - u) ^ 2) := by
    rw [psiSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h hc₁.not_gt, norm_mul, norm_div,
      norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : u - Real.sqrt 2 * C < 0), mul_div_assoc, mul_pow,
      Real.sq_sqrt hamp_pos.le, div_pow]
    have hnum : ‖(u : ℂ) + Complex.I * ((Real.sqrt 2 * S : ℝ) : ℂ)‖ ^ 2 = u ^ 2 + 2 * S ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, Complex.I_im,
        Complex.mul_im, add_zero, sub_self, Complex.add_im, one_mul, zero_add]
      rw [show Real.sqrt 2 * S * (Real.sqrt 2 * S) = Real.sqrt 2 ^ 2 * S ^ 2 by ring, hs2_sq]
      ring
    rw [hnum, show -(u - Real.sqrt 2 * C) = Real.sqrt 2 * C - u by ring]
  have hfrac_le : (u ^ 2 + 2 * S ^ 2) / (Real.sqrt 2 * C - u) ^ 2 ≤
      (2 * C ^ 2 - 1) / (Real.sqrt 2 * C - 1) ^ 2 := by
    have hnum_le : u ^ 2 + 2 * S ^ 2 ≤ 2 * C ^ 2 - 1 := by
      have hCS : C ^ 2 = S ^ 2 + 1 := Real.cosh_sq _
      linarith
    have hden_le : (Real.sqrt 2 * C - 1) ^ 2 ≤ (Real.sqrt 2 * C - u) ^ 2 :=
      pow_le_pow_left₀ hden1_pos.le (by linarith) 2
    exact div_le_div₀ (by have hCS : C ^ 2 = S ^ 2 + 1 := Real.cosh_sq _; nlinarith) hnum_le
      (sq_pos_of_pos hden1_pos) hden_le
  have hquad_le : (2 * C ^ 2 - 1) / (Real.sqrt 2 * C - 1) ^ 2 ≤ 3 + 2 * Real.sqrt 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hden1_pos), ← sub_nonneg]
    have halg : (3 + 2 * Real.sqrt 2) * (Real.sqrt 2 * C - 1) ^ 2 - (2 * C ^ 2 - 1) =
        (C - 1) * ((4 + 4 * Real.sqrt 2) * C - (4 + 2 * Real.sqrt 2)) := by
      ring_nf; rw [hs2_3, hs2_sq]; ring
    rw [halg]
    have hfac : 0 ≤ (4 + 4 * Real.sqrt 2) * C - (4 + 2 * Real.sqrt 2) := by nlinarith
    exact mul_nonneg (sub_nonneg.mpr hC_ge) hfac
  have hf0_sq : |fSol c₁ c₂ 0 0| ^ 2 = (8 * c₂ / c₁) * (3 + 2 * Real.sqrt 2) := by
    rw [sq_abs, fSol_zero_zero_of_pos c₁ c₂ hc₁, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)]
    ring_nf; rw [hs2_sq]; ring
  have hsq_le : ‖psiSol c₁ c₂ t z‖ ^ 2 ≤ |fSol c₁ c₂ 0 0| ^ 2 := by
    rw [hnorm_sq, hf0_sq]
    exact mul_le_mul_of_nonneg_left (hfrac_le.trans hquad_le) hamp_pos.le
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (abs_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Counterexample for `c₁ < 0` (Example 4): neither `|f(t, z)|` nor signed `f(t, z)` attains
its maximum at `(0, 0)`. -/
theorem ex4_max_at_zero_zero_counterexample :
    |fSol (-2) (-1 / 4) 0 0| < |fSol (-2) (-1 / 4) 2 0| ∧
      fSol (-2) (-1 / 4) 0 0 < fSol (-2) (-1 / 4) 0 2 := by
  have h00 : fSol (-2) (-1 / 4) 0 0 = -(Real.sqrt 2 - 1) := by
    rw [ex4_fSol, Real.cosh_zero, Real.sinh_zero]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : 1 + Real.sqrt 2 ≠ 0 := by positivity
    simp only [mul_zero, Real.cosh_zero, Real.sqrt_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, neg_mul]
    field_simp
    nlinarith
  have h20 : fSol (-2) (-1 / 4) 2 0 = -Real.cosh 2 / (Real.cosh 2 + Real.sqrt 2) := by
    rw [ex4_fSol]
    simp [mul_zero, Real.cosh_zero, Real.sinh_zero, Real.sqrt_one]
  have hs2_gt : 1 < Real.sqrt 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  have hch2_gt1 : 1 < Real.cosh 2 := Real.one_lt_cosh.mpr (by norm_num)
  have hch2_pos : 0 < Real.cosh 2 := by linarith
  have h1 : |fSol (-2) (-1 / 4) 0 0| < |fSol (-2) (-1 / 4) 2 0| := by
    rw [h00, h20, abs_neg, abs_of_nonneg (by linarith), abs_div, abs_neg,
      abs_of_pos hch2_pos, abs_of_pos (by positivity), lt_div_iff₀ (by positivity)]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h2 : fSol (-2) (-1 / 4) 0 0 < fSol (-2) (-1 / 4) 0 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hch2_gt2 : 2 < Real.cosh 2 := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-2 : ℝ)]
    have hnum_pos : 0 < -1 * Real.cosh 2 + Real.sqrt 2 * Real.sinh 2 ^ 2 := by
      have hsh : Real.sinh 2 ^ 2 = Real.cosh 2 ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq 2]
      rw [hsh]
      have hs2_14 : 1.4 < Real.sqrt 2 := sqrt_two_bounds.1.trans' (by norm_num)
      nlinarith
    have h02_pos : 0 < fSol (-2) (-1 / 4) 0 2 := by
      rw [ex4_fSol, Real.cosh_zero]
      exact div_pos hnum_pos (mul_pos (Real.sqrt_pos.mpr (Real.cosh_pos (2 * 2))) (by positivity))
    have h00_neg : fSol (-2) (-1 / 4) 0 0 < 0 := by rw [h00]; linarith
    exact h00_neg.trans h02_pos
  exact ⟨h1, h2⟩

/-! ### 6. Section 5 Rational Peregrine Breather Non-Vacuity -/

/-- Parameter tuple `(a, c₁, c₂, c₃) = (1, 3, 3/4, 4)` satisfies `(C₂^*)`. -/
theorem condC2Star_peregrine : CondC2Star 1 3 (3 / 4) 4 := by
  rw [condC2Star_iff]; norm_num

/-- At `(a, c₁, c₂, c₃) = (1, 3, 3/4, 4)`, `rationalPsiSol` specializes to the standard Peregrine
rational breather. -/
theorem peregrine_psiSol_eq (t z : ℝ) :
    rationalPsiSol 3 (3 / 4) t z =
      (1 - 4 * (1 + 2 * Complex.I * (z : ℂ)) /
        ((1 + 2 * t ^ 2 + 4 * z ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (z : ℂ)) := by
  rw [rationalPsiSol_def]
  norm_num [show (4 : ℝ) * (3 / 4) / 3 = 1 by norm_num,
    show (3 / 3 : ℝ) * z = z by ring,
    show 1 + 2 * (3 / 3 : ℝ) * t ^ 2 + 4 * (3 / 3 : ℝ) ^ 2 * z ^ 2 =
      1 + 2 * t ^ 2 + 4 * z ^ 2 by ring]

/-- The Peregrine rational breather is a global classical solution of
`i Ψ_z + Ψ_{tt} + |Ψ|² Ψ = 0`. -/
theorem peregrine_isNLSSolution :
    PaperLib.PDE.IsNLSSolution 1 id (fun z t ↦ rationalPsiSol 3 (3 / 4) t z) :=
  rationalPsiSol_isNLSSolution condC2Star_peregrine (by norm_num)

end Papers.arxiv_2604_13838

end
end
