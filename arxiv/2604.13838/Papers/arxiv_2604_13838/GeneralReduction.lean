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
import Papers.arxiv_2604_13838.InvariantsAndRoots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# General NLSE Reduction, Base ODEs, and Global Breather Solutions

Formalizes the Section 2 PDE reduction (`isNLSSolution_psiAnsatz`), `hSol`/`dSol`/`phiSol`
ODEs, degenerate Weierstrass `wpBranch` ODEs (and the `c₁ > 0` `sinh⁻²` counterexample),
Biermann–Weierstrass equivalence, and `TauCeti.IsNLSSolution` for `psiSol` across `P_C` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_13838.isNLSSolution_psiAnsatz`,
  `Papers.arxiv_2604_13838.iteratedDeriv_two_eq_of_sq_deriv_eq_r2`
- `Papers.arxiv_2604_13838.hEq9_eq_hSol`, `deriv_sq_hSol_eq_r1Eval`,
  `dSol_eq_dSolSmooth`, `deriv_dSol_eq_two_r2Delta`, `deriv_phiSol_eq`, `cexp_I_phiSol`
- `Papers.arxiv_2604_13838.wpBranch_neg_ode`, `wpBranch_pos_ode`,
  `wpBranchPaperErratum_ode_counterexample`
- `Papers.arxiv_2604_13838.fSol_zero_eq_f0Sol`, `deriv_sq_fSol_eq_r2Eval`,
  `repairedEq5Residual_fSol_eq_zero`, `biermannWeierstrass_hSol_eq_fSol`,
  `psiAnsatz_fSol_eq_psiSol`, `psiSol_isNLSSolution`

## Source correspondence

- Section 2 (`Breather_solutions_26.tex:127-166`): `isNLSSolution_psiAnsatz`,
  `iteratedDeriv_two_eq_of_sq_deriv_eq_r2`.
- Section 3 (`Breather_solutions_26.tex:174-303`): `hEq9_eq_hSol`, `deriv_sq_hSol_eq_r1Eval`,
  `deriv_dSol_eq_two_r2Delta`, `deriv_phiSol_eq`, `wpBranch_neg_ode`, `wpBranch_pos_ode`,
  `biermannWeierstrass_hSol_eq_fSol`, `psiAnsatz_fSol_eq_psiSol`, `psiSol_isNLSSolution`.
- Section 5 (`Breather_solutions_26.tex:486-490`, `P_C` conjecture):
  `repairedEq5Residual_fSol_eq_zero` and `psiSol_isNLSSolution`.

## Formalization Notes

- Relative sign between Eq. (4) (`δ₂ ≤ 0`) and Eq. (5) (`+sign(z) √h`): `dSol` uses
  `-sign(z) √h`, matching `repairedEq5Residual_fSol_eq_zero` and Eq. (31).
- Unnumbered display after Eq. (13): `c₁ > 0` requires trigonometric `sin⁻²` in `t`, whereas
  the printed `sinh⁻²` fails the Weierstrass ODE (`wpBranchPaperErratum_ode_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2604_13838

open Real Complex

/-! ### Section 2: General NLSE reduction -/

/-- Differentiating `(g')² = R₂(g)` on `(u, v)` gives `g''(t) = -a g³ + (c₁ - 3 a h) g + 2 δ₂`
at any `t ∈ (u, v)` with `g'(t) ≠ 0`. -/
theorem iteratedDeriv_two_eq_of_sq_deriv_eq_r2
    {a c₁ c₂ c₃ h : ℝ} {g : ℝ → ℝ} {u v t : ℝ} (ht : t ∈ Set.Ioo u v)
    (hg : ContDiff ℝ 2 g) (hode : ∀ s ∈ Set.Ioo u v, (deriv g s) ^ 2 = r2Eval a c₁ c₂ c₃ h (g s))
    (hne : deriv g t ≠ 0) :
    iteratedDeriv 2 g t = -a * g t ^ 3 + (c₁ - 3 * a * h) * g t + 2 * r2Delta a c₁ c₂ c₃ h := by
  have hg_at := ((hg.differentiable (by norm_num)) t).hasDerivAt
  have hlhs : HasDerivAt (fun s ↦ (deriv g s) ^ 2) (2 * deriv g t * iteratedDeriv 2 g t) t :=
    ((by simpa [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_one] using
      ((hg.differentiable_iteratedDeriv 1 (by norm_num) t).hasDerivAt) :
      HasDerivAt (deriv g) (iteratedDeriv 2 g t) t).fun_pow 2).congr_deriv (by ring)
  have hrhs : HasDerivAt (fun s ↦ r2Eval a c₁ c₂ c₃ h (g s)) ((4 * r2Alpha a * g t ^ 3 +
      12 * r2Gamma a c₁ h * g t + 4 * r2Delta a c₁ c₂ c₃ h) * deriv g t) t := by
    simp_rw [r2Eval_def]
    exact (((((hg_at.fun_pow 4).const_mul _).fun_add ((hg_at.fun_pow 2).const_mul _)).fun_add
      (hg_at.const_mul _)).fun_add (hasDerivAt_const t _)).congr_deriv (by ring)
  have hev : (fun s ↦ (deriv g s) ^ 2) =ᶠ[nhds t] (fun s ↦ r2Eval a c₁ c₂ c₃ h (g s)) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) hode
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  rw [r2Alpha_apply, r2Gamma_apply] at heq
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) (by linear_combination heq)

private lemma hasDerivAt_psiAnsatz_z {f : ℝ → ℝ → ℝ} {d phi : ℝ → ℝ}
    (hf_z : ∀ t z : ℝ, DifferentiableAt ℝ (fun s ↦ f t s) z)
    (hd : ∀ z : ℝ, DifferentiableAt ℝ d z) (hphi : ∀ z : ℝ, DifferentiableAt ℝ phi z) (t z : ℝ) :
    HasDerivAt (fun s ↦ psiAnsatz f d phi t s) (((Complex.ofReal (deriv (fun s ↦ f t s) z) +
      Complex.I * Complex.ofReal (deriv d z)) + ((Complex.ofReal (f t z) +
      Complex.I * Complex.ofReal (d z)) * (Complex.I * Complex.ofReal (deriv phi z)))) *
      Complex.exp (Complex.I * Complex.ofReal (phi z))) z := by
  simp_rw [psiAnsatz_def]
  exact (((hf_z t z).hasDerivAt.ofReal_comp.fun_add
    ((hd z).hasDerivAt.ofReal_comp.const_mul Complex.I)).fun_mul
    ((hphi z).hasDerivAt.ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by ring)

private lemma iteratedDeriv_two_psiAnsatz_t {f : ℝ → ℝ → ℝ} (d phi : ℝ → ℝ)
    (hf_t : ∀ z : ℝ, ContDiff ℝ 2 (fun t ↦ f t z)) (t z : ℝ) :
    iteratedDeriv 2 (fun s ↦ psiAnsatz f d phi s z) t = Complex.ofReal
      (iteratedDeriv 2 (fun s ↦ f s z) t) * Complex.exp (Complex.I * Complex.ofReal (phi z)) := by
  have hf1 := (hf_t z).differentiable (by norm_num)
  have hd1 : deriv (fun s ↦ psiAnsatz f d phi s z) = fun s ↦ Complex.ofReal
      (deriv (fun u ↦ f u z) s) * Complex.exp (Complex.I * Complex.ofReal (phi z)) := by
    funext s; simp_rw [psiAnsatz_def]
    exact ((((hf1 s).hasDerivAt.ofReal_comp.fun_add (hasDerivAt_const s _)).mul_const
      _).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact ((by simpa [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_one] using
    ((hf_t z).differentiable_iteratedDeriv 1 (by norm_num) t).hasDerivAt : HasDerivAt
    (fun s ↦ deriv (fun u ↦ f u z) s) (iteratedDeriv 2 (fun u ↦ f u z) t) t).ofReal_comp.mul_const
    _).deriv

/-- General Section 2 NLSE reduction: if `(f, d, phi)` satisfy the `R₂` second-order ODE for
`f`, the `δ₂` ODE for `d`, the phase ODE for `φ`, and `consistencyResidual = 0`, then
`Ψ(t, z) = (f(t, z) + i d(z)) exp(i φ(z))` is a global classical solution of
`i Ψ_z + Ψ_{tt} + a |Ψ|² Ψ = 0`. -/
theorem isNLSSolution_psiAnsatz
    {a c₁ c₂ c₃ : ℝ} {f : ℝ → ℝ → ℝ} {d phi h : ℝ → ℝ}
    (hf_t : ∀ z : ℝ, ContDiff ℝ 2 (fun t ↦ f t z))
    (hf_z : ∀ t z : ℝ, DifferentiableAt ℝ (fun s ↦ f t s) z)
    (hd : ∀ z : ℝ, DifferentiableAt ℝ d z) (hphi : ∀ z : ℝ, DifferentiableAt ℝ phi z)
    (hh : ∀ z : ℝ, h z = d z ^ 2) (hd_deriv : ∀ z : ℝ, deriv d z = 2 * r2Delta a c₁ c₂ c₃ (h z))
    (hphi_deriv : ∀ z : ℝ, deriv phi z = c₁ - 2 * a * h z)
    (hf_tt : ∀ t z : ℝ, iteratedDeriv 2 (fun s ↦ f s z) t =
      -a * f t z ^ 3 + (c₁ - 3 * a * h z) * f t z + 2 * r2Delta a c₁ c₂ c₃ (h z))
    (hcons : ∀ t z : ℝ, consistencyResidual a c₁ f d h t z = 0) :
    PaperLib.PDE.IsNLSSolution a id (fun z t ↦ psiAnsatz f d phi t z) := by
  rw [PaperLib.PDE.isNLSSolution_def]
  refine ⟨fun z t ↦
      (hasDerivAt_psiAnsatz_z hf_z hd hphi t z).differentiableAt, fun z ↦ ?_, fun z t ↦ ?_⟩
  · rw [show (fun t ↦ psiAnsatz f d phi t z) = fun t ↦ (Complex.ofRealCLM (f t z) +
        Complex.I * (d z : ℂ)) * Complex.exp (Complex.I * (phi z : ℂ)) from
        funext fun t ↦ psiAnsatz_def f d phi t z]
    exact ((Complex.ofRealCLM.contDiff.comp (hf_t z)).add contDiff_const).mul contDiff_const
  · have hnorm : ‖psiAnsatz f d phi t z‖ ^ 2 = f t z ^ 2 + d z ^ 2 := by
      rw [psiAnsatz_def, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.sq_norm,
        Complex.normSq_apply]; simp [sq]
    have hfz : deriv (fun s ↦ f t s) z = d z * (c₁ - 3 * a * h z - a * f t z ^ 2) := by
      have hc := hcons t z; rw [consistencyResidual_def] at hc; linarith
    rw [(hasDerivAt_psiAnsatz_z hf_z hd hphi t z).deriv, iteratedDeriv_two_psiAnsatz_t d phi hf_t
      t z, id_eq, hnorm, psiAnsatz_def, hfz, hd_deriv z, hphi_deriv z, hf_tt t z, hh z]
    push_cast; ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]; ring

/-! ### Base hyperbolic profiles `hSol`, `dSol`, `phiSol` under `(C₂)` -/

private lemma cosh_eq_sq_add_sq_half (x : ℝ) :
    Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 := by
  simpa [show 2 * (x / 2) = x by ring] using Real.cosh_two_mul (x / 2)
private lemma cosh_eq_two_sinh_sq_add_one (x : ℝ) :
    Real.cosh x = 2 * Real.sinh (x / 2) ^ 2 + 1 := by
  have h := cosh_eq_sq_add_sq_half x; rw [Real.cosh_sq'] at h; linarith
private lemma sinh_eq_two_mul_half (x : ℝ) :
    Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
  simpa [show 2 * (x / 2) = x by ring] using Real.sinh_two_mul (x / 2)
private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
private lemma condC2_amp_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) : 0 < 8 * c₂ / c₁ := by
  rw [mul_div_assoc]; exact mul_pos (by norm_num) (condC2_c2_div_c1_pos hC)
private lemma condC2_amp_ne {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    Real.sqrt (8 * c₂ / c₁) ≠ 0 := Real.sqrt_ne_zero'.mpr (condC2_amp_pos hC)
private lemma condC2_amp_sq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    Real.sqrt (8 * c₂ / c₁) ^ 2 = 8 * c₂ / c₁ := Real.sq_sqrt (condC2_amp_pos hC).le

/-- The hyperbolic amplitude profile `hSol` vanishes at `z = 0`. -/
lemma hSol_zero (c₁ c₂ : ℝ) : hSol c₁ c₂ 0 = 0 := by simp [hSol_def]

/-- The initial value `hSol c₁ c₂ 0` satisfies condition `(C₁)`. -/
lemma condC1_hSol_zero (c₁ c₂ : ℝ) : CondC1 (hSol c₁ c₂ 0) := condC1_iff.mpr (hSol_zero c₁ c₂)

/-- Under `(C₂)`, `hSol` is globally nonnegative on `ℝ`. -/
lemma hSol_nonneg {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) : 0 ≤ hSol c₁ c₂ z := by
  rw [hSol_def]
  exact div_nonneg (mul_nonneg (condC2_amp_pos hC).le (sq_nonneg _)) (Real.cosh_pos _).le

/-- Under `(C₂)`, `hSol` satisfies the strict upper bound `hSol c₁ c₂ z < 8 c₂ / c₁` on `ℝ`. -/
lemma hSol_lt_upper {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    hSol c₁ c₂ z < 8 * c₂ / c₁ := by
  rw [hSol_def, mul_div_assoc]
  exact mul_lt_of_lt_one_right (condC2_amp_pos hC) ((div_lt_one (Real.cosh_pos _)).mpr
    (by nlinarith [cosh_eq_two_sinh_sq_add_one (c₁ * z), sq_nonneg (Real.sinh (c₁ * z / 2))]))

/-- For `c₁ ≠ 0` and `z ≠ 0`, the invariant formula `hEq9` agrees with `hSol`. -/
theorem hEq9_eq_hSol {c₁ c₂ z : ℝ} (hc₁ : c₁ ≠ 0) (hz : z ≠ 0) :
    hEq9 c₁ c₂ z = hSol c₁ c₂ z := by
  rw [hEq9_def, hSol_def, g2h_apply]
  have h12 : Real.sqrt (12 * (c₁ ^ 4 / 12)) = c₁ ^ 2 := by
    rw [show 12 * (c₁ ^ 4 / 12) = (c₁ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c₁)]
  have hg : Real.sqrt (3 * Real.sqrt (c₁ ^ 4 / 12 / 12)) = |c₁| / 2 := by
    rw [show c₁ ^ 4 / 12 / 12 = (c₁ ^ 2 / 12) ^ 2 by ring, Real.sqrt_sq (by positivity),
      show 3 * (c₁ ^ 2 / 12) = (|c₁| / 2) ^ 2 by rw [div_pow, sq_abs]; ring,
      Real.sqrt_sq (by positivity)]
  have hsh_sq : Real.sinh (|c₁| / 2 * z) ^ 2 = Real.sinh (c₁ * z / 2) ^ 2 := by
    rcases abs_choice c₁ with h | h <;> rw [h]
    · ring_nf
    · rw [show (-c₁) / 2 * z = -(c₁ * z / 2) by ring, Real.sinh_neg, neg_sq]
  have hsh_ne := Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero hc₁ hz) two_ne_zero)
  have hch_ne := (Real.cosh_pos (c₁ * z)).ne'
  rw [h12, hg, inv_pow, hsh_sq, cosh_eq_two_sinh_sq_add_one (c₁ * z)]; field_simp; ring

/-- Pointwise derivative of `hSol c₁ c₂` on `ℝ`. -/
theorem hasDerivAt_hSol (c₁ c₂ z : ℝ) :
    HasDerivAt (hSol c₁ c₂) (4 * c₂ * Real.sinh (c₁ * z) / Real.cosh (c₁ * z) ^ 2) z := by
  rw [show hSol c₁ c₂ = fun s ↦ (4 * c₂ / c₁) * (1 - (Real.cosh (c₁ * s))⁻¹) from
    funext fun s ↦ by
      rw [hSol_def]; by_cases hc₁ : c₁ = 0; · simp [hc₁]
      have hch_ne := (Real.cosh_pos (c₁ * s)).ne'
      field_simp; rw [cosh_eq_two_sinh_sq_add_one (c₁ * s)]; ring]
  by_cases hc₁ : c₁ = 0
  · simp only [hc₁, div_zero, zero_mul, mul_zero, Real.sinh_zero]
    exact (hasDerivAt_const z 0).congr_deriv (by simp)
  · refine (((hasDerivAt_const z 1).fun_sub ((Real.hasDerivAt_inv_cosh (c₁ * z)).comp z
      (by simpa using (hasDerivAt_id z).const_mul c₁))).const_mul (4 * c₂ / c₁)).congr_deriv ?_
    have hch_ne := (Real.cosh_pos (c₁ * z)).ne'
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; ring

/-- Under `(C₂)`, `hSol` satisfies the quartic ODE `(h')² = R₁(h)` everywhere on `ℝ`. -/
theorem deriv_sq_hSol_eq_r1Eval {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    (deriv (hSol c₁ c₂) z) ^ 2 = r1Eval a c₁ c₂ c₃ (hSol c₁ c₂ z) := by
  have hr1 : ∀ h, r1Eval a c₁ c₂ c₃ h = 4 * h * r2Radicand a c₁ c₂ c₃ h := fun h ↦ by
    rw [r1Eval_def, r2Radicand_def, r1Alpha_apply, r1Beta_apply, r1Gamma_apply, r1Delta_apply]
    ring
  rw [(hasDerivAt_hSol c₁ c₂ z).deriv, hr1, r2Radicand_hSol_eq hC z, hSol_def]
  have hc₁ := condC2_c1_ne_zero hC; have hch_ne := (Real.cosh_pos (c₁ * z)).ne'
  rw [sinh_eq_two_mul_half (c₁ * z)]; field_simp; ring

/-- Under `(C₂)`, `dSol` agrees everywhere on `ℝ` with its smooth hyperbolic representation
`dSolSmooth`. -/
theorem dSol_eq_dSolSmooth {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    dSol c₁ c₂ z = dSolSmooth c₁ c₂ z := by
  rw [dSol_def, dSolSmooth_def, hSol_def]; have hpos := (condC2_amp_pos hC).le
  rw [Real.sqrt_div (mul_nonneg hpos (sq_nonneg _)), Real.sqrt_mul hpos, Real.sqrt_sq_eq_abs]
  have hsh : Real.sign z * |Real.sinh (c₁ * z / 2)| = Real.sinh (|c₁| * z / 2) := by
    rw [Real.abs_sinh, show |c₁ * z / 2| = |c₁| * |z| / 2 by rw [abs_div, abs_mul, abs_two]]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [Real.sign_of_neg hz, abs_of_neg hz, show |c₁| * (-z) / 2 = -(|c₁| * z / 2) by ring,
        Real.sinh_neg]; ring
    · simp
    · rw [Real.sign_of_pos hz, abs_of_pos hz]; ring
  rw [← hsh]; ring

/-- Under `(C₂)`, `dSol` satisfies `d(z)² = h(z)` for all `z : ℝ`. -/
theorem dSol_sq_eq_hSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    dSol c₁ c₂ z ^ 2 = hSol c₁ c₂ z := by
  rw [dSol_def]; rcases eq_or_ne z 0 with rfl | hz; · simp [hSol_zero]
  have hsgn : Real.sign z ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hz with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  rw [mul_pow, neg_sq, hsgn, one_mul, Real.sq_sqrt (hSol_nonneg hC z)]

/-- Pointwise derivative of `dSol c₁ c₂` under `(C₂)`. -/
theorem hasDerivAt_dSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    HasDerivAt (dSol c₁ c₂)
      (-(|c₁| / 2) * Real.sqrt (8 * c₂ / c₁) * Real.cosh (c₁ * z / 2) /
        (Real.cosh (c₁ * z) * Real.sqrt (Real.cosh (c₁ * z)))) z := by
  rw [show dSol c₁ c₂ = dSolSmooth c₁ c₂ from funext (dSol_eq_dSolSmooth hC)]
  set r := |c₁|; set C := Real.cosh (c₁ * z / 2); set chZ := Real.cosh (c₁ * z)
  set D := Real.sqrt chZ; have hch_pos := Real.cosh_pos (c₁ * z)
  have hch_abs : ∀ s, Real.cosh (r * s) = Real.cosh (c₁ * s) := fun s ↦ by
    rcases abs_choice c₁ with h | h <;> simp [r, h, neg_mul, Real.cosh_neg]
  have hch_half : Real.cosh (r * z / 2) = C := by simpa [C, mul_div_assoc] using hch_abs (z / 2)
  rw [show dSolSmooth c₁ c₂ = fun s ↦
      -Real.sqrt (8 * c₂ / c₁) * (Real.sinh (r * s / 2) / Real.sqrt (Real.cosh (r * s))) from
      funext fun s ↦ by rw [dSolSmooth_def, hch_abs s]; ring]
  refine ((((((hasDerivAt_id' z).const_mul r).div_const 2).sinh).fun_div
    (((hasDerivAt_id' z).const_mul r).cosh.sqrt (Real.cosh_pos _).ne')
    (Real.sqrt_ne_zero'.mpr (Real.cosh_pos _))).const_mul
    (-Real.sqrt (8 * c₂ / c₁))).congr_deriv ?_
  have hsub : chZ * C - Real.sinh (r * z) * Real.sinh (r * z / 2) = C := by
    dsimp only [chZ]; rw [← hch_abs z, ← hch_half, ← Real.cosh_sub]; congr 1; ring
  have hD_sq : D ^ 2 = chZ := Real.sq_sqrt hch_pos.le
  have hD_ne : D ≠ 0 := Real.sqrt_ne_zero'.mpr hch_pos; have hch_ne : chZ ≠ 0 := hch_pos.ne'
  rw [hch_abs z, hch_half]
  have hnum : C * (r / 2) * D - Real.sinh (r * z / 2) * (Real.sinh (r * z) * r / (2 * D)) =
      r * C / (2 * D) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hD_ne)]; field_simp; rw [hD_sq]
    linear_combination r * hsub
  simp only [mul_one]; rw [hnum]; field_simp; rw [hD_sq]

/-- Under `(C₂)`, `dSol` satisfies the first-order ODE `d'(z) = 2 δ₂(h(z))` on `ℝ`. -/
theorem deriv_dSol_eq_two_r2Delta {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    deriv (dSol c₁ c₂) z = 2 * r2Delta a c₁ c₂ c₃ (hSol c₁ c₂ z) := by
  rw [(hasDerivAt_dSol hC z).deriv, r2Delta_def, r2Radicand_hSol_eq hC z]
  have hc₁ := condC2_c1_ne_zero hC
  have hrad : 2 * c₁ * c₂ * Real.cosh (c₁ * z / 2) ^ 2 / Real.cosh (c₁ * z) ^ 3 =
      ((|c₁| / 2) * Real.sqrt (8 * c₂ / c₁) * Real.cosh (c₁ * z / 2) /
        (Real.cosh (c₁ * z) * Real.sqrt (Real.cosh (c₁ * z)))) ^ 2 := by
    simp only [div_pow, mul_pow, sq_abs, condC2_amp_sq hC, Real.sq_sqrt (Real.cosh_pos _).le]
    field_simp; ring
  rw [hrad, Real.sqrt_sq (by positivity)]; ring

/-- Pointwise derivative of the phase function `phiSol c₁` on `ℝ`. -/
theorem hasDerivAt_phiSol (c₁ z : ℝ) :
    HasDerivAt (phiSol c₁) (c₁ / 2 + c₁ / (2 * Real.cosh (c₁ * z))) z := by
  rw [show phiSol c₁ = fun s ↦ c₁ * s / 2 + Real.arctan (Real.tanh (c₁ * s / 2)) from
    funext (phiSol_def c₁)]
  have h1 : HasDerivAt (fun s ↦ c₁ * s / 2) (c₁ / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).div_const 2
  refine (h1.fun_add ((Real.hasDerivAt_tanh _).comp z h1).arctan).congr_deriv ?_
  have h1ne := (Real.cosh_pos (c₁ * z / 2)).ne'; have h2ne := (Real.cosh_pos (c₁ * z)).ne'
  dsimp only [Function.comp_apply]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [cosh_eq_sq_add_sq_half (c₁ * z)]; ring

/-- Under `(C₂)`, the phase derivative satisfies `φ'(z) = c₁ - 2 a h(z)` on `ℝ`. -/
lemma deriv_phiSol_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    deriv (phiSol c₁) z = c₁ - 2 * a * hSol c₁ c₂ z := by
  rw [(hasDerivAt_phiSol c₁ z).deriv, hSol_def, condC2_eight_c2_div_c1_eq hC]
  have ha := condC2_a_ne_zero hC; have hch := (Real.cosh_pos (c₁ * z)).ne'
  field_simp; rw [cosh_eq_two_sinh_sq_add_one (c₁ * z)]; ring

/-- Exponential factorization of `exp(i φ(z))` separating the hyperbolic factor from
`exp(i c₁ z / 2)`. -/
theorem cexp_I_phiSol (c₁ z : ℝ) :
    Complex.exp (Complex.I * (phiSol c₁ z : ℂ)) =
      (((Real.cosh (c₁ * z / 2) : ℝ) : ℂ) +
        Complex.I * ((Real.sinh (c₁ * z / 2) : ℝ) : ℂ)) /
        ((Real.sqrt (Real.cosh (c₁ * z)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c₁ * z / 2 : ℝ) : ℂ)) := by
  rw [phiSol_def, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm (Complex.exp _)]
  congr 1; rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
  have hch_half := Real.cosh_pos (c₁ * z / 2); have hch := Real.cosh_pos (c₁ * z)
  have h1 := hch_half.ne'; have h2 := Real.sqrt_ne_zero'.mpr hch
  have hsqrt : Real.sqrt (1 + Real.tanh (c₁ * z / 2) ^ 2) =
      Real.sqrt (Real.cosh (c₁ * z)) / Real.cosh (c₁ * z / 2) := by
    rw [show 1 + Real.tanh (c₁ * z / 2) ^ 2 = Real.cosh (c₁ * z) / Real.cosh (c₁ * z / 2) ^ 2 by
      rw [Real.tanh_eq_sinh_div_cosh, cosh_eq_sq_add_sq_half (c₁ * z)]; field_simp]
    rw [Real.sqrt_div hch.le, Real.sqrt_sq hch_half.le]
  rw [Real.cos_arctan, Real.sin_arctan, hsqrt, one_div, inv_div, Real.tanh_eq_sinh_div_cosh,
    show Real.sinh (c₁ * z / 2) / Real.cosh (c₁ * z / 2) /
      (Real.sqrt (Real.cosh (c₁ * z)) / Real.cosh (c₁ * z / 2)) =
      Real.sinh (c₁ * z / 2) / Real.sqrt (Real.cosh (c₁ * z)) by field_simp]
  simp only [Complex.ofReal_div]; ring

/-! ### Degenerate Weierstrass `wpBranch` ODEs and `c₁ > 0` erratum -/

private lemma sqrt_g2t_div_12 {c₁ : ℝ} : Real.sqrt (g2t c₁ / 12) = |c₁| / 24 := by
  rw [g2t_apply, show c₁ ^ 2 / 48 / 12 = (|c₁| / 24) ^ 2 by rw [div_pow, sq_abs]; ring,
    Real.sqrt_sq (by positivity)]
private lemma wpBranch_neg_eq {c₁ : ℝ} (hc₁ : c₁ < 0) :
    wpBranch c₁ = fun s ↦ (-c₁ / 24) * (1 + 3 * (Real.sinh (Real.sqrt (-c₁ / 8) * s))⁻¹ ^ 2) := by
  funext s; rw [wpBranch_def, sqrt_g2t_div_12, abs_of_neg hc₁]
  simp only [hc₁, ↓reduceIte, show 3 * (-c₁ / 24) = -c₁ / 8 by ring]
private lemma wpBranch_pos_eq {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    wpBranch c₁ = fun s ↦ -(c₁ / 24) * (1 - 3 * (Real.sin (Real.sqrt (c₁ / 8) * s))⁻¹ ^ 2) := by
  funext s; rw [wpBranch_def, sqrt_g2t_div_12, abs_of_nonneg hc₁]
  simp only [not_lt.mpr hc₁, ↓reduceIte, show 3 * (c₁ / 24) = c₁ / 8 by ring]

/-- For `c₁ < 0` and `t ≠ 0`, `wpBranch c₁` satisfies the Weierstrass ODE
`(℘')² = 4 ℘³ - g₂ₜ ℘ - g₃ₜ` and the lower bound `√(g₂ₜ / 12) ≤ ℘(t)`. -/
theorem wpBranch_neg_ode {c₁ t : ℝ} (hc₁ : c₁ < 0) (ht : t ≠ 0) :
    HasDerivAt (wpBranch c₁)
      ((c₁ / 4) * Real.sqrt (-c₁ / 8) * Real.cosh (Real.sqrt (-c₁ / 8) * t) /
        Real.sinh (Real.sqrt (-c₁ / 8) * t) ^ 3) t ∧
      (deriv (wpBranch c₁) t) ^ 2 = 4 * wpBranch c₁ t ^ 3 - g2t c₁ * wpBranch c₁ t - g3t c₁ ∧
      Real.sqrt (g2t c₁ / 12) ≤ wpBranch c₁ t := by
  set e := -c₁ / 24; set k := Real.sqrt (-c₁ / 8); have he_pos : 0 < e := by dsimp [e]; linarith
  have hk_3e : k ^ 2 = 3 * e := by
    dsimp [e]; linarith [Real.sq_sqrt (show 0 ≤ -c₁ / 8 by linarith)]
  have hfn : wpBranch c₁ = fun s ↦ e * (1 + 3 * (Real.sinh (k * s))⁻¹ ^ 2) := wpBranch_neg_eq hc₁
  have hsh_ne : Real.sinh (k * t) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr (by linarith : 0 < -c₁ / 8)).ne' ht)
  have hderiv : HasDerivAt (wpBranch c₁)
      ((c₁ / 4) * k * Real.cosh (k * t) / Real.sinh (k * t) ^ 3) t := by
    rw [hfn]
    refine (((hasDerivAt_const t 1).fun_add ((((hasDerivAt_id' t).const_mul k).sinh.fun_inv
      hsh_ne).fun_pow 2 |>.const_mul 3)).const_mul e).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one, inv_eq_one_div]; field_simp; dsimp [e]; ring
  refine ⟨hderiv, ?_, ?_⟩
  · rw [hderiv.deriv, hfn, g2t_apply, g3t_apply, show c₁ = -24 * e by dsimp [e]; ring]
    field_simp; rw [hk_3e, Real.cosh_sq' (k * t)]; ring
  · rw [sqrt_g2t_div_12, abs_of_neg hc₁, hfn]
    dsimp only [e] at he_pos ⊢
    nlinarith only [he_pos, show 0 ≤ 3 * (Real.sinh (k * t))⁻¹ ^ 2 by positivity]

/-- For `0 < c₁` away from the sine poles, the trigonometric Weierstrass branch `wpBranch c₁`
satisfies `(℘')² = 4 ℘³ - g₂ₜ ℘ - g₃ₜ` and `2 √(g₂ₜ / 12) ≤ ℘(t)`. -/
theorem wpBranch_pos_ode {c₁ t : ℝ} (hc₁ : 0 < c₁)
    (ht : Real.sin (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t) ≠ 0) :
    HasDerivAt (wpBranch c₁)
      (-(c₁ / 4) * Real.sqrt (c₁ / 8) * Real.cos (Real.sqrt (c₁ / 8) * t) /
        Real.sin (Real.sqrt (c₁ / 8) * t) ^ 3) t ∧
      (deriv (wpBranch c₁) t) ^ 2 = 4 * wpBranch c₁ t ^ 3 - g2t c₁ * wpBranch c₁ t - g3t c₁ ∧
      2 * Real.sqrt (g2t c₁ / 12) ≤ wpBranch c₁ t := by
  set e := c₁ / 24; set k := Real.sqrt (c₁ / 8); have he_pos : 0 < e := by dsimp [e]; linarith
  have hk_3e : k ^ 2 = 3 * e := by
    dsimp [e]; linarith [Real.sq_sqrt (show 0 ≤ c₁ / 8 by linarith)]
  have hsn_ne : Real.sin (k * t) ≠ 0 := by
    rwa [sqrt_g2t_div_12, abs_of_pos hc₁, show 3 * (c₁ / 24) = c₁ / 8 by ring] at ht
  have hfn : wpBranch c₁ = fun s ↦ -e * (1 - 3 * (Real.sin (k * s))⁻¹ ^ 2) :=
    wpBranch_pos_eq hc₁.le
  have hderiv : HasDerivAt (wpBranch c₁)
      (-(c₁ / 4) * k * Real.cos (k * t) / Real.sin (k * t) ^ 3) t := by
    rw [hfn]
    refine (((hasDerivAt_const t 1).fun_sub ((((hasDerivAt_id' t).const_mul k).sin.fun_inv
      hsn_ne).fun_pow 2 |>.const_mul 3)).const_mul (-e)).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one, inv_eq_one_div]; field_simp; dsimp [e]; ring
  refine ⟨hderiv, ?_, ?_⟩
  · rw [hderiv.deriv, hfn, g2t_apply, g3t_apply, show c₁ = 24 * e by dsimp [e]; ring]
    field_simp; rw [hk_3e, Real.cos_sq' (k * t)]; ring
  · rw [sqrt_g2t_div_12, abs_of_pos hc₁, hfn]
    have hinv_ge : 1 ≤ (Real.sin (k * t))⁻¹ ^ 2 := by
      rw [inv_pow, one_le_inv_iff₀]; exact ⟨sq_pos_of_ne_zero hsn_ne, Real.sin_sq_le_one (k * t)⟩
    dsimp only [e] at he_pos ⊢; nlinarith only [he_pos, hinv_ge]

/-- Counterexample at `c₁ = 2, t = 1` showing that the `sinh⁻²` expression printed for `c₁ > 0`
fails the Weierstrass ODE. -/
theorem wpBranchPaperErratum_ode_counterexample :
    (deriv (wpBranchPaperErratum 2) 1) ^ 2 ≠
      4 * wpBranchPaperErratum 2 1 ^ 3 - g2t 2 * wpBranchPaperErratum 2 1 - g3t 2 := by
  have hfn : wpBranchPaperErratum 2 =
      fun s ↦ -(1 / 12 : ℝ) * (1 - 3 * (Real.sinh ((1 / 2 : ℝ) * s))⁻¹ ^ 2) := funext fun s ↦ by
    rw [wpBranchPaperErratum_def, sqrt_g2t_div_12, abs_of_pos (by norm_num),
      show (2 : ℝ) / 24 = 1 / 12 by norm_num,
      show (3 : ℝ) * (1 / 12) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsh_ne0 : Real.sinh (1 / 2 : ℝ) ≠ 0 := Real.sinh_ne_zero.mpr (by norm_num)
  have hd : HasDerivAt (wpBranchPaperErratum 2)
      (-(1 / 4 : ℝ) * Real.cosh (1 / 2) / Real.sinh (1 / 2) ^ 3) 1 := by
    rw [hfn]
    refine (((hasDerivAt_const (1 : ℝ) 1).fun_sub ((((hasDerivAt_id' (1 : ℝ)).const_mul
      (1 / 2 : ℝ)).sinh.fun_inv (by rw [mul_one]; exact hsh_ne0)).fun_pow 2 |>.const_mul
      3)).const_mul (-(1 / 12 : ℝ))).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one, inv_eq_one_div, mul_one]; field_simp; ring
  rw [hd.deriv, hfn, g2t_apply, g3t_apply]
  intro heq; dsimp only at heq; rw [mul_one] at heq; field_simp at heq; rw [Real.cosh_sq'] at heq
  exact mul_ne_zero (by norm_num : (286654464 : ℝ) ≠ 0) (pow_ne_zero 2 hsh_ne0)
    (by linear_combination heq)

/-! ### Full `P_C` breather profiles and Section 3 & Section 5 main theorem -/

private def branchSign (c₁ : ℝ) : ℝ := if c₁ < 0 then -1 else 1
private def timeBranch (c₁ t : ℝ) : ℝ :=
  if c₁ < 0 then Real.cosh (Real.sqrt (|c₁| / 2) * t) else Real.cos (Real.sqrt (|c₁| / 2) * t)
private def timeBranchDeriv (c₁ t : ℝ) : ℝ :=
  if c₁ < 0 then Real.sqrt (|c₁| / 2) * Real.sinh (Real.sqrt (|c₁| / 2) * t)
  else -Real.sqrt (|c₁| / 2) * Real.sin (Real.sqrt (|c₁| / 2) * t)
private def fProfile (A s₂ C S D σ u : ℝ) : ℝ :=
  A * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C))
private lemma pow_sq_reduce {x y : ℝ} (h : x ^ 2 = y) :
    x ^ 3 = y * x ∧ x ^ 4 = y ^ 2 ∧ x ^ 5 = y ^ 2 * x ∧ x ^ 6 = y ^ 3 :=
  ⟨by rw [pow_succ, h, mul_comm], by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h],
   by rw [pow_succ, show x ^ 4 = (x ^ 2) ^ 2 by ring, h, mul_comm],
   by rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, h]⟩
private lemma branchSign_sq (c₁ : ℝ) : branchSign c₁ ^ 2 = 1 := by
  by_cases hc : c₁ < 0 <;> simp [branchSign, hc]
private lemma branchSign_mul (c₁ : ℝ) : branchSign c₁ * c₁ = |c₁| := by
  by_cases hc : c₁ < 0
  · simp [branchSign, hc, abs_of_neg hc]
  · simp [branchSign, hc, abs_of_nonneg (not_lt.mp hc)]
private lemma branchSign_sinh_half (c₁ z : ℝ) :
    Real.sinh (|c₁| * z / 2) = branchSign c₁ * Real.sinh (c₁ * z / 2) := by
  rw [← branchSign_mul c₁]; by_cases hc : c₁ < 0 <;> simp [branchSign, hc, neg_div, Real.sinh_neg]
private lemma timeBranch_zero (c₁ : ℝ) : timeBranch c₁ 0 = 1 := by
  by_cases hc : c₁ < 0 <;> simp [timeBranch, hc]
private lemma timeBranchDeriv_zero (c₁ : ℝ) : timeBranchDeriv c₁ 0 = 0 := by
  by_cases hc : c₁ < 0 <;> simp [timeBranchDeriv, hc]
private lemma timeBranch_sub_ne_zero (c₁ t z : ℝ) :
    timeBranch c₁ t - branchSign c₁ * Real.sqrt 2 * Real.cosh (c₁ * z / 2) ≠ 0 := by
  by_cases hc : c₁ < 0
  · simp only [timeBranch, branchSign, hc, ↓reduceIte]
    linarith [Real.cosh_pos (Real.sqrt (|c₁| / 2) * t),
      mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) (Real.cosh_pos (c₁ * z / 2))]
  · simp only [timeBranch, branchSign, hc, ↓reduceIte, one_mul]
    nlinarith only [Real.cos_le_one (Real.sqrt (|c₁| / 2) * t), Real.one_le_cosh (c₁ * z / 2),
      one_lt_sqrt_two]
private lemma contDiff_timeBranch (c₁ : ℝ) : ContDiff ℝ ⊤ (timeBranch c₁) := by
  have harg : ContDiff ℝ ⊤ (fun t ↦ Real.sqrt (|c₁| / 2) * t) := contDiff_const.mul contDiff_id
  change ContDiff ℝ ⊤ (fun t ↦ timeBranch c₁ t)
  by_cases hc : c₁ < 0 <;> simp only [timeBranch, hc, ↓reduceIte]
  · exact harg.cosh
  · exact harg.cos
private lemma hasDerivAt_timeBranch (c₁ t : ℝ) :
    HasDerivAt (timeBranch c₁) (timeBranchDeriv c₁ t) t := by
  let harg := (hasDerivAt_id' t).const_mul (Real.sqrt (|c₁| / 2))
  change HasDerivAt (fun s ↦ timeBranch c₁ s) (timeBranchDeriv c₁ t) t
  by_cases hc : c₁ < 0 <;> simp only [timeBranch, timeBranchDeriv, hc, ↓reduceIte]
  · exact harg.cosh.congr_deriv (by ring)
  · exact harg.cos.congr_deriv (by ring)
private lemma hasDerivAt_timeBranchDeriv (c₁ t : ℝ) :
    HasDerivAt (timeBranchDeriv c₁) (-(c₁ / 2) * timeBranch c₁ t) t := by
  let harg := (hasDerivAt_id' t).const_mul (Real.sqrt (|c₁| / 2))
  have hsq : Real.sqrt (|c₁| / 2) ^ 2 = |c₁| / 2 := Real.sq_sqrt (by positivity)
  change HasDerivAt (fun s ↦ timeBranchDeriv c₁ s) (-(c₁ / 2) * timeBranch c₁ t) t
  by_cases hc : c₁ < 0 <;> simp only [timeBranchDeriv, timeBranch, hc, ↓reduceIte]
  · exact (harg.sinh.const_mul (Real.sqrt (|c₁| / 2))).congr_deriv (by
      rw [abs_of_neg hc] at hsq ⊢; linear_combination Real.cosh (Real.sqrt (-c₁ / 2) * t) * hsq)
  · exact (harg.sin.const_mul (-Real.sqrt (|c₁| / 2))).congr_deriv (by
      rw [abs_of_nonneg (not_lt.mp hc)] at hsq ⊢
      linear_combination -Real.cos (Real.sqrt (c₁ / 2) * t) * hsq)
private lemma sq_timeBranchDeriv (c₁ t : ℝ) :
    timeBranchDeriv c₁ t ^ 2 = (c₁ / 2) * (1 - timeBranch c₁ t ^ 2) := by
  have hsq : Real.sqrt (|c₁| / 2) ^ 2 = |c₁| / 2 := Real.sq_sqrt (by positivity)
  by_cases hc : c₁ < 0
  · simp only [timeBranchDeriv, timeBranch, hc, ↓reduceIte]; rw [abs_of_neg hc] at hsq ⊢
    nlinarith only [hsq, Real.sinh_sq (Real.sqrt (-c₁ / 2) * t)]
  · simp only [timeBranchDeriv, timeBranch, hc, ↓reduceIte]
    rw [abs_of_nonneg (not_lt.mp hc)] at hsq ⊢
    nlinarith only [hsq, Real.sin_sq_add_cos_sq (Real.sqrt (c₁ / 2) * t)]
private lemma fSol_eq_fProfile (c₁ c₂ t z : ℝ) :
    fSol c₁ c₂ t z = fProfile (Real.sqrt (8 * c₂ / c₁)) (Real.sqrt 2)
      (Real.cosh (c₁ * z / 2)) (Real.sinh (c₁ * z / 2)) (Real.sqrt (Real.cosh (c₁ * z)))
      (branchSign c₁) (timeBranch c₁ t) := by
  rw [fSol_def, fProfile]; by_cases hc : c₁ < 0 <;> simp [branchSign, timeBranch, hc]
private lemma f0Sol_eq_branch (c₁ c₂ z : ℝ) :
    f0Sol c₁ c₂ z = -2 * branchSign c₁ * Real.sqrt (c₂ / c₁) *
      (Real.sqrt 2 * Real.cosh (c₁ * z / 2) + 2 * branchSign c₁) /
      Real.sqrt (Real.cosh (c₁ * z)) := by
  have h1_ch : Real.sqrt (1 + Real.cosh (c₁ * z)) = Real.sqrt 2 * Real.cosh (c₁ * z / 2) := by
    rw [show 1 + Real.cosh (c₁ * z) = 2 * Real.cosh (c₁ * z / 2) ^ 2 by
      linarith [cosh_eq_sq_add_sq_half (c₁ * z), Real.cosh_sq_sub_sinh_sq (c₁ * z / 2)],
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.cosh_pos _).le]
  rw [f0Sol_def, h1_ch]; by_cases hc : c₁ < 0 <;> simp only [branchSign, hc, ↓reduceIte] <;> ring
private lemma amp_eq_two_sqrt2_r (c₁ c₂ : ℝ) :
    Real.sqrt (8 * c₂ / c₁) = 2 * Real.sqrt 2 * Real.sqrt (c₂ / c₁) := by
  rw [show 8 * c₂ / c₁ = 2 ^ 2 * 2 * (c₂ / c₁) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Initial value `fSol c₁ c₂ 0 z = f0Sol c₁ c₂ z` for arbitrary `c₁, c₂, z : ℝ`. -/
theorem fSol_zero_eq_f0Sol (c₁ c₂ z : ℝ) : fSol c₁ c₂ 0 z = f0Sol c₁ c₂ z := by
  rw [fSol_eq_fProfile, fProfile, timeBranch_zero, f0Sol_eq_branch, amp_eq_two_sqrt2_r]
  have hD := Real.sqrt_ne_zero'.mpr (Real.cosh_pos (c₁ * z))
  have hM : 1 - branchSign c₁ * Real.sqrt 2 * Real.cosh (c₁ * z / 2) ≠ 0 := by
    simpa [timeBranch_zero] using timeBranch_sub_ne_zero c₁ 0 z
  rw [div_eq_div_iff (mul_ne_zero hD hM) hD]
  set C := Real.cosh (c₁ * z / 2); set S := Real.sinh (c₁ * z / 2); set s₂ := Real.sqrt 2
  have hCS : C ^ 2 = S ^ 2 + 1 := Real.cosh_sq _
  have hs2 : s₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases sq_eq_one_iff.mp (branchSign_sq c₁) with hσ | hσ <;>
    · rw [hσ]; ring_nf; simp only [hs2, hCS]; ring

/-- Smoothness `ContDiff ℝ ⊤` of `t ↦ fSol c₁ c₂ t z` for arbitrary `c₁, c₂, z : ℝ`. -/
theorem contDiff_fSol_t (c₁ c₂ z : ℝ) : ContDiff ℝ ⊤ (fun t ↦ fSol c₁ c₂ t z) := by
  rw [show (fun t ↦ fSol c₁ c₂ t z) = _ from funext fun t ↦ fSol_eq_fProfile c₁ c₂ t z]
  have hu := contDiff_timeBranch c₁
  exact (contDiff_const.mul (((contDiff_const.mul hu).mul contDiff_const).add
    contDiff_const)).div (contDiff_const.mul (hu.sub contDiff_const))
    fun t ↦ mul_ne_zero (Real.sqrt_ne_zero'.mpr (Real.cosh_pos _)) (timeBranch_sub_ne_zero c₁ t z)

private lemma hasDerivAt_fProfile_t {A s₂ C S D σ : ℝ} (hσ : σ ^ 2 = 1)
    (hD2 : D ^ 2 = C ^ 2 + S ^ 2) (hD : D ≠ 0) {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (hM : u t - σ * s₂ * C ≠ 0) :
    HasDerivAt (fun s ↦ fProfile A s₂ C S D σ (u s))
      (-A * s₂ * D * u' / (u t - σ * s₂ * C) ^ 2) t := by
  rw [show (fun s ↦ fProfile A s₂ C S D σ (u s)) = fun s ↦ (A / D) * ((σ * u s * C + s₂ * S ^ 2) /
      (u s - σ * s₂ * C)) from funext fun s ↦ by rw [fProfile, div_mul_div_comm]]
  refine (((((hu.const_mul σ).mul_const C).fun_add (hasDerivAt_const t _)).fun_div
    (hu.fun_sub (hasDerivAt_const t _)) hM).const_mul (A / D)).congr_deriv ?_
  set M := u t - σ * s₂ * C; have hM' : M ≠ 0 := hM
  field_simp; rw [hD2]; dsimp only [M]; rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
private lemma hasDerivAt_fSol_t (c₁ c₂ t z : ℝ) :
    HasDerivAt (fun s ↦ fSol c₁ c₂ s z)
      (-Real.sqrt (8 * c₂ / c₁) * Real.sqrt 2 * Real.sqrt (Real.cosh (c₁ * z)) *
        timeBranchDeriv c₁ t /
        (timeBranch c₁ t - branchSign c₁ * Real.sqrt 2 * Real.cosh (c₁ * z / 2)) ^ 2) t := by
  rw [show (fun s ↦ fSol c₁ c₂ s z) = fun s ↦ fProfile (Real.sqrt (8 * c₂ / c₁)) (Real.sqrt 2)
      (Real.cosh (c₁ * z / 2)) (Real.sinh (c₁ * z / 2)) (Real.sqrt (Real.cosh (c₁ * z)))
      (branchSign c₁) (timeBranch c₁ s) from funext fun s ↦ fSol_eq_fProfile c₁ c₂ s z]
  have hch := Real.cosh_pos (c₁ * z)
  exact hasDerivAt_fProfile_t (branchSign_sq c₁)
    (by rw [Real.sq_sqrt hch.le, cosh_eq_sq_add_sq_half]) (Real.sqrt_ne_zero'.mpr hch)
    (hasDerivAt_timeBranch c₁ t) (timeBranch_sub_ne_zero c₁ t z)
private lemma condC2_a_eq_amp {a c₁ c₂ c₃ A : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hA : A ^ 2 = 8 * c₂ / c₁) : a = c₁ / (2 * A ^ 2) := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  rw [condC2_a_eq hC, hA]; field_simp; ring
private lemma hSol_eq_amp {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    hSol c₁ c₂ z = Real.sqrt (8 * c₂ / c₁) ^ 2 * Real.sinh (c₁ * z / 2) ^ 2 /
      Real.cosh (c₁ * z) := by rw [hSol_def, condC2_amp_sq hC]
private lemma r2Gamma_hSol_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    r2Gamma a c₁ (hSol c₁ c₂ z) = c₁ * (Real.sinh (c₁ * z / 2) ^ 2 + 2) /
      (12 * Real.cosh (c₁ * z)) := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  have hch := (Real.cosh_pos (c₁ * z)).ne'; rw [r2Gamma_apply, hSol_def, condC2_a_eq hC]
  field_simp; rw [cosh_eq_two_sinh_sq_add_one (c₁ * z)]; ring
private lemma r2Delta_hSol_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    r2Delta a c₁ c₂ c₃ (hSol c₁ c₂ z) =
      -(branchSign c₁ * c₁) * Real.sqrt (8 * c₂ / c₁) * Real.cosh (c₁ * z / 2) /
        (4 * Real.cosh (c₁ * z) * Real.sqrt (Real.cosh (c₁ * z))) := by
  have h := deriv_dSol_eq_two_r2Delta hC z
  rw [(hasDerivAt_dSol hC z).deriv, ← branchSign_mul c₁] at h
  exact mul_left_cancel₀ two_ne_zero (by rw [← h]; ring)
private lemma r2Epsilon_hSol_eq {a c₁ c₂ c₃ A : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hA : A ^ 2 = 8 * c₂ / c₁) (z : ℝ) :
    r2Epsilon a c₁ c₂ (hSol c₁ c₂ z) =
      c₁ * A ^ 2 * (Real.cosh (c₁ * z) ^ 2 - 4 * Real.cosh (c₁ * z) * Real.sinh (c₁ * z / 2) ^ 2 +
        3 * Real.sinh (c₁ * z / 2) ^ 4) / (4 * Real.cosh (c₁ * z) ^ 2) := by
  have hc₁ := condC2_c1_ne_zero hC; have hch := (Real.cosh_pos (c₁ * z)).ne'
  have hc₂ : c₂ = c₁ * A ^ 2 / 8 := by rw [hA]; field_simp
  rw [r2Epsilon_apply, hSol_def, ← hA, condC2_a_eq_amp hC hA, hc₂]; field_simp; ring

private lemma deriv_sq_fSol_alg (c₁ : ℝ) {A s₂ D C S chZ σ u : ℝ} (hA : A ≠ 0) (hσ : σ ^ 2 = 1)
    (hs2 : s₂ ^ 2 = 2) (hD2 : D ^ 2 = chZ) (hchZ : chZ = 2 * S ^ 2 + 1) (hCS : C ^ 2 = S ^ 2 + 1)
    (hD : D ≠ 0) (hchZ_ne : chZ ≠ 0) (hM : u - σ * s₂ * C ≠ 0) :
    (-A * s₂ * D) ^ 2 * ((c₁ / 2) * (1 - u ^ 2)) / ((u - σ * s₂ * C) ^ 2) ^ 2 =
      (-(c₁ / (2 * A ^ 2)) / 2) * (A * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C))) ^ 4 +
        6 * (c₁ * (S ^ 2 + 2) / (12 * chZ)) *
          (A * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C))) ^ 2 +
        4 * (-(σ * c₁) * A * C / (4 * chZ * D)) *
          (A * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C))) +
        c₁ * A ^ 2 * (chZ ^ 2 - 4 * chZ * S ^ 2 + 3 * S ^ 4) / (4 * chZ ^ 2) := by
  set M := u - σ * s₂ * C; set P := σ * u * C + s₂ * S ^ 2; have hM' : M ≠ 0 := hM
  have hLHS : (-A * s₂ * D) ^ 2 * ((c₁ / 2) * (1 - u ^ 2)) / (M ^ 2) ^ 2 =
      c₁ * A ^ 2 * (4 * chZ ^ 3 * (1 - u ^ 2)) / (4 * chZ ^ 2 * M ^ 4) := by
    field_simp; rw [hD2, hs2]; ring
  have hRHS : (-(c₁ / (2 * A ^ 2)) / 2) * (A * P / (D * M)) ^ 4 +
        6 * (c₁ * (S ^ 2 + 2) / (12 * chZ)) * (A * P / (D * M)) ^ 2 +
        4 * (-(σ * c₁) * A * C / (4 * chZ * D)) * (A * P / (D * M)) +
        c₁ * A ^ 2 * (chZ ^ 2 - 4 * chZ * S ^ 2 + 3 * S ^ 4) / (4 * chZ ^ 2) =
      c₁ * A ^ 2 * (-P ^ 4 + 2 * (S ^ 2 + 2) * P ^ 2 * M ^ 2 - 4 * σ * C * P * M ^ 3 +
        (chZ ^ 2 - 4 * chZ * S ^ 2 + 3 * S ^ 4) * M ^ 4) / (4 * chZ ^ 2 * M ^ 4) := by
    field_simp; rw [show D ^ 4 = (D ^ 2) ^ 2 by ring, hD2]; ring
  have hpoly : 4 * chZ ^ 3 * (1 - u ^ 2) = -P ^ 4 + 2 * (S ^ 2 + 2) * P ^ 2 * M ^ 2 -
      4 * σ * C * P * M ^ 3 + (chZ ^ 2 - 4 * chZ * S ^ 2 + 3 * S ^ 4) * M ^ 4 := by
    obtain ⟨hs3, hs4, _, _⟩ := pow_sq_reduce hs2; obtain ⟨hC3, hC4, hC5, _⟩ := pow_sq_reduce hCS
    rw [hchZ]; dsimp [P, M]; rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      · ring_nf; simp only [hs2, hs3, hs4, hCS, hC3, hC4, hC5]; ring
  change _ = _; rw [hLHS, hRHS, hpoly]

/-- Under `(C₂)`, `fSol` satisfies `(f_t)² = R₂(f, z)` globally on `ℝ²`. -/
theorem deriv_sq_fSol_eq_r2Eval {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (t z : ℝ) :
    (deriv (fun s ↦ fSol c₁ c₂ s z) t) ^ 2 =
      r2Eval a c₁ c₂ c₃ (hSol c₁ c₂ z) (fSol c₁ c₂ t z) := by
  have hch := Real.cosh_pos (c₁ * z)
  rw [(hasDerivAt_fSol_t c₁ c₂ t z).deriv, div_pow, mul_pow, mul_pow, mul_pow,
    sq_timeBranchDeriv, r2Eval_def, r2Alpha_apply, r2Gamma_hSol_eq hC z, r2Delta_hSol_eq hC z,
    r2Epsilon_hSol_eq hC (condC2_amp_sq hC) z, condC2_a_eq_amp hC (condC2_amp_sq hC),
    fSol_eq_fProfile, fProfile]
  simpa [mul_pow, mul_assoc] using deriv_sq_fSol_alg c₁ (condC2_amp_ne hC) (branchSign_sq c₁)
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt hch.le) (cosh_eq_two_sinh_sq_add_one (c₁ * z))
    (Real.cosh_sq _) (Real.sqrt_ne_zero'.mpr hch) hch.ne' (timeBranch_sub_ne_zero c₁ t z)

private lemma fSol_tt_alg (c₁ : ℝ) {A s₂ D C S chZ σ u : ℝ} (hA : A ≠ 0) (hσ : σ ^ 2 = 1)
    (hs2 : s₂ ^ 2 = 2) (hD2 : D ^ 2 = chZ) (hchZ : chZ = 2 * S ^ 2 + 1) (hCS : C ^ 2 = S ^ 2 + 1)
    (hD : D ≠ 0) (hchZ_ne : chZ ≠ 0) (hM : u - σ * s₂ * C ≠ 0) :
    (-A * s₂ * D) * ((-(c₁ / 2) * u * (u - σ * s₂ * C) ^ 2 -
        2 * (u - σ * s₂ * C) * ((c₁ / 2) * (1 - u ^ 2))) / ((u - σ * s₂ * C) ^ 2) ^ 2) =
      -(c₁ / (2 * A ^ 2)) * (A * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C))) ^ 3 +
        (c₁ - 3 * (c₁ / (2 * A ^ 2)) * (A ^ 2 * S ^ 2 / chZ)) *
          (A * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C))) +
        -(σ * c₁) * A * C / (2 * chZ * D) := by
  set M := u - σ * s₂ * C; set P := σ * u * C + s₂ * S ^ 2; have hM' : M ≠ 0 := hM
  have hLHS : (-A * s₂ * D) * ((-(c₁ / 2) * u * M ^ 2 - 2 * M * ((c₁ / 2) * (1 - u ^ 2))) /
      (M ^ 2) ^ 2) = c₁ * A * (-s₂ * chZ ^ 2 * (u ^ 2 + σ * s₂ * C * u - 2)) /
      (2 * chZ * D * M ^ 3) := by field_simp; simp only [hD2]; dsimp [M]; ring
  have hRHS : -(c₁ / (2 * A ^ 2)) * (A * P / (D * M)) ^ 3 + (c₁ - 3 * (c₁ / (2 * A ^ 2)) *
        (A ^ 2 * S ^ 2 / chZ)) * (A * P / (D * M)) + -(σ * c₁) * A * C / (2 * chZ * D) =
      c₁ * A * (-P ^ 3 + (S ^ 2 + 2) * P * M ^ 2 - σ * C * M ^ 3) / (2 * chZ * D * M ^ 3) := by
    field_simp; simp only [hD2, hchZ]; ring
  have hpoly : -s₂ * chZ ^ 2 * (u ^ 2 + σ * s₂ * C * u - 2) =
      -P ^ 3 + (S ^ 2 + 2) * P * M ^ 2 - σ * C * M ^ 3 := by
    obtain ⟨hs3, _, _, _⟩ := pow_sq_reduce hs2; obtain ⟨hC3, hC4, _, _⟩ := pow_sq_reduce hCS
    rw [hchZ]; dsimp [P, M]; rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      · ring_nf; simp only [hs2, hs3, hCS, hC3, hC4]; ring
  change _ = _; rw [hLHS, hRHS, hpoly]

private lemma iteratedDeriv_two_fSol_t {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (t z : ℝ) :
    iteratedDeriv 2 (fun s ↦ fSol c₁ c₂ s z) t =
      -a * fSol c₁ c₂ t z ^ 3 + (c₁ - 3 * a * hSol c₁ c₂ z) * fSol c₁ c₂ t z +
        2 * r2Delta a c₁ c₂ c₃ (hSol c₁ c₂ z) := by
  have hch := Real.cosh_pos (c₁ * z); have hM := timeBranch_sub_ne_zero c₁ t z
  set u := timeBranch c₁; set u' := timeBranchDeriv c₁; set σ := branchSign c₁
  set C := Real.cosh (c₁ * z / 2); set M := fun s ↦ u s - σ * Real.sqrt 2 * C
  have hd1 : (deriv fun s ↦ fSol c₁ c₂ s z) = fun s ↦ (-Real.sqrt (8 * c₂ / c₁) * Real.sqrt 2 *
      Real.sqrt (Real.cosh (c₁ * z))) * (u' s / M s ^ 2) :=
    funext fun s ↦ by rw [(hasDerivAt_fSol_t c₁ c₂ s z).deriv]; ring
  have hd2 : HasDerivAt (deriv fun s ↦ fSol c₁ c₂ s z)
      ((-Real.sqrt (8 * c₂ / c₁) * Real.sqrt 2 * Real.sqrt (Real.cosh (c₁ * z))) *
        ((-(c₁ / 2) * u t * M t ^ 2 - u' t * (2 * M t * u' t)) / (M t ^ 2) ^ 2)) t := by
    rw [hd1]; exact ((hasDerivAt_timeBranchDeriv c₁ t).fun_div ((((hasDerivAt_timeBranch c₁
      t).fun_sub (hasDerivAt_const t _)).fun_pow 2).congr_deriv (by ring))
      (pow_ne_zero 2 hM)).const_mul _
  have hr2d : 2 * r2Delta a c₁ c₂ c₃ (hSol c₁ c₂ z) = -(σ * c₁) * Real.sqrt (8 * c₂ / c₁) * C /
      (2 * Real.cosh (c₁ * z) * Real.sqrt (Real.cosh (c₁ * z))) := by
    rw [r2Delta_hSol_eq hC z]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv, hr2d,
    condC2_a_eq_amp hC (condC2_amp_sq hC), hSol_eq_amp hC z, fSol_eq_fProfile, fProfile,
    show u' t * (2 * M t * u' t) = 2 * M t * u' t ^ 2 by ring]
  dsimp only [u, u', M, σ, C]; rw [sq_timeBranchDeriv]
  simpa [mul_assoc] using fSol_tt_alg c₁ (condC2_amp_ne hC) (branchSign_sq c₁)
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt hch.le) (cosh_eq_two_sinh_sq_add_one (c₁ * z))
    (Real.cosh_sq _) (Real.sqrt_ne_zero'.mpr hch) hch.ne' hM

private lemma hasDerivAt_fSol_z (c₁ c₂ t z : ℝ) :
    HasDerivAt (fun s ↦ fSol c₁ c₂ t s)
      (-(branchSign c₁ * c₁ * Real.sqrt (8 * c₂ / c₁) * Real.sinh (c₁ * z / 2) *
        ((Real.sinh (c₁ * z / 2) ^ 2 + 2) *
            (timeBranch c₁ t - branchSign c₁ * Real.sqrt 2 * Real.cosh (c₁ * z / 2)) ^ 2 -
          (branchSign c₁ * timeBranch c₁ t * Real.cosh (c₁ * z / 2) +
            Real.sqrt 2 * Real.sinh (c₁ * z / 2) ^ 2) ^ 2)) /
        (2 * Real.cosh (c₁ * z) * Real.sqrt (Real.cosh (c₁ * z)) *
          (timeBranch c₁ t - branchSign c₁ * Real.sqrt 2 * Real.cosh (c₁ * z / 2)) ^ 2)) z := by
  set u := timeBranch c₁ t; set σ := branchSign c₁; set A := Real.sqrt (8 * c₂ / c₁)
  set s₂ := Real.sqrt 2; have hch := Real.cosh_pos (c₁ * z)
  rw [show (fun s ↦ fSol c₁ c₂ t s) = fun s ↦ A * ((σ * u * Real.cosh (c₁ * s / 2) +
      s₂ * Real.sinh (c₁ * s / 2) ^ 2) / (Real.sqrt (Real.cosh (c₁ * s)) *
      (u - σ * s₂ * Real.cosh (c₁ * s / 2)))) from funext fun s ↦ by
    rw [fSol_eq_fProfile, fProfile]; ring]
  have h1 : HasDerivAt (fun s ↦ c₁ * s / 2) (c₁ / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).div_const 2
  have hD0 := Real.sqrt_ne_zero'.mpr hch; have hM0 := timeBranch_sub_ne_zero c₁ t z
  refine ((((h1.cosh.const_mul (σ * u)).fun_add ((h1.sinh.fun_pow 2).const_mul s₂)).fun_div
    ((((hasDerivAt_id' z).const_mul c₁).cosh.sqrt hch.ne').fun_mul
      ((hasDerivAt_const z u).fun_sub (h1.cosh.const_mul (σ * s₂))))
    (mul_ne_zero hD0 hM0)).const_mul A).congr_deriv ?_
  set C := Real.cosh (c₁ * z / 2); set S := Real.sinh (c₁ * z / 2); set chZ := Real.cosh (c₁ * z)
  set D := Real.sqrt chZ; set M := u - σ * s₂ * C; set P := σ * u * C + s₂ * S ^ 2
  have hD2 : D ^ 2 = chZ := Real.sq_sqrt hch.le; have hch_ne : chZ ≠ 0 := hch.ne'
  have hD_ne : D ≠ 0 := hD0; have hM_ne : M ≠ 0 := hM0
  have hpoly : chZ * (σ * u + 2 * s₂ * C) * M - P * (2 * C * M - σ * s₂ * chZ) +
      σ * ((S ^ 2 + 2) * M ^ 2 - P ^ 2) = 0 := by
    have hs2 : s₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hCS : C ^ 2 = S ^ 2 + 1 := Real.cosh_sq _; obtain ⟨hC3, _, _, _⟩ := pow_sq_reduce hCS
    have hσ2 : σ ^ 2 = 1 := branchSign_sq c₁
    rw [show chZ = 2 * S ^ 2 + 1 from cosh_eq_two_sinh_sq_add_one (c₁ * z)]; dsimp [P, M]
    rcases sq_eq_one_iff.mp hσ2 with hσ | hσ <;>
      · rw [hσ]; ring_nf; simp only [hs2, hCS, hC3]; ring
  trans c₁ * A * S * (chZ * (σ * u + 2 * s₂ * C) * M - P * (2 * C * M - σ * s₂ * chZ)) /
      (2 * chZ * D * M ^ 2)
  · rw [sinh_eq_two_mul_half (c₁ * z)]; simp only [Nat.reduceSub, pow_one, mul_one]
    field_simp; rw [hD2]; ring
  · rw [show chZ * (σ * u + 2 * s₂ * C) * M - P * (2 * C * M - σ * s₂ * chZ) =
        -(σ * ((S ^ 2 + 2) * M ^ 2 - P ^ 2)) by linear_combination hpoly]
    dsimp only [u, σ, A, s₂, C, S, chZ, D, M, P]; ring

/-- Global `z`-differentiability of `z ↦ fSol c₁ c₂ t z` for arbitrary `c₁, c₂, t : ℝ`. -/
theorem differentiable_fSol_z (c₁ c₂ t : ℝ) :
    Differentiable ℝ (fun z ↦ fSol c₁ c₂ t z) :=
  fun z ↦ (hasDerivAt_fSol_z c₁ c₂ t z).differentiableAt

/-- Global vanishing of the sign-repaired compatibility residual `T_corr = 0` for `fSol` and
`hSol` across all `(a, c₁, c₂, c₃)` satisfying `(C₂)`. -/
theorem repairedEq5Residual_fSol_eq_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (t z : ℝ) : repairedEq5Residual a c₁ (fSol c₁ c₂) (hSol c₁ c₂) t z = 0 := by
  have hch := Real.cosh_pos (c₁ * z)
  have hsgn_sqrt : Real.sign z * Real.sqrt (hSol c₁ c₂ z) = Real.sqrt (8 * c₂ / c₁) *
      (branchSign c₁ * Real.sinh (c₁ * z / 2)) / Real.sqrt (Real.cosh (c₁ * z)) := by
    have h := dSol_eq_dSolSmooth hC z; rw [dSol_def, dSolSmooth_def, branchSign_sinh_half] at h
    rw [neg_mul, neg_mul, neg_div, neg_inj] at h; exact h
  rw [repairedEq5Residual_def, hsgn_sqrt, (hasDerivAt_fSol_z c₁ c₂ t z).deriv,
    condC2_a_eq_amp hC (condC2_amp_sq hC), hSol_eq_amp hC z, fSol_eq_fProfile, fProfile]
  set D := Real.sqrt (Real.cosh (c₁ * z))
  have hD2 : D ^ 2 = Real.cosh (c₁ * z) := Real.sq_sqrt hch.le; have hA := condC2_amp_ne hC
  have hM := timeBranch_sub_ne_zero c₁ t z; have hchZ := cosh_eq_two_sinh_sq_add_one (c₁ * z)
  have hD : D ≠ 0 := Real.sqrt_ne_zero'.mpr hch; have hch_ne := hch.ne'
  field_simp; simp only [show D ^ 3 = D ^ 2 * D by ring, hD2, hchZ]; ring

/-- Under `(C₂)`, the initial profile `f0Sol` is a root of `R₂(·, hSol c₁ c₂ z)` on `ℝ`. -/
theorem r2Eval_hSol_f0Sol {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    r2Eval a c₁ c₂ c₃ (hSol c₁ c₂ z) (f0Sol c₁ c₂ z) = 0 := by
  rw [← fSol_zero_eq_f0Sol c₁ c₂ z, ← deriv_sq_fSol_eq_r2Eval hC 0 z,
    (hasDerivAt_fSol_t c₁ c₂ 0 z).deriv]; simp [timeBranchDeriv_zero]

private lemma sqrt_div_8_eq {c₁ : ℝ} (hc : 0 ≤ c₁) :
    Real.sqrt (c₁ / 8) = Real.sqrt (c₁ / 2) / 2 := by
  rw [show c₁ / 8 = (Real.sqrt (c₁ / 2) / 2) ^ 2 by
    rw [div_pow, Real.sq_sqrt (by linarith)]; ring, Real.sqrt_sq (by positivity)]

private lemma wpBranch_eq_branch {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) {t : ℝ}
    (ht : if c₁ < 0 then t ≠ 0 else
      Real.sin (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t) ≠ 0) :
    wpBranch c₁ t = (c₁ / 24) * (timeBranch c₁ t + 5) / (1 - timeBranch c₁ t) ∧
      1 - timeBranch c₁ t ≠ 0 := by
  have hc₁ := condC2_c1_ne_zero hC
  by_cases hc : c₁ < 0
  · simp only [hc, ↓reduceIte] at ht ⊢; set ω := Real.sqrt (-c₁ / 2)
    have hgk : Real.sqrt (-c₁ / 8) = ω / 2 := sqrt_div_8_eq (by linarith)
    have hsh : Real.sinh (ω / 2 * t) ^ 2 = (Real.cosh (ω * t) - 1) / 2 := by
      rw [div_mul_eq_mul_div]; linarith [cosh_eq_two_sinh_sq_add_one (ω * t)]
    have hU : 1 - Real.cosh (ω * t) ≠ 0 := by
      have hω : 0 < ω := Real.sqrt_pos.mpr (by linarith)
      linarith [Real.one_lt_cosh.mpr (mul_ne_zero hω.ne' ht)]
    simp only [timeBranch, hc, ↓reduceIte, abs_of_neg hc, wpBranch_neg_eq hc, hgk, inv_pow, hsh]
    dsimp only [ω] at hU ⊢; refine ⟨?_, hU⟩; set C := Real.cosh (Real.sqrt (-c₁ / 2) * t)
    have hC1 : 1 - C ≠ 0 := hU; have hC2 : C - 1 ≠ 0 := fun h ↦ hC1 (by linarith)
    field_simp; ring
  · simp only [hc, ↓reduceIte] at ht ⊢
    have hcpos : 0 < c₁ := lt_of_le_of_ne (not_lt.mp hc) hc₁.symm; set ω := Real.sqrt (c₁ / 2)
    have hgk : Real.sqrt (c₁ / 8) = ω / 2 := sqrt_div_8_eq hcpos.le
    have hsn : Real.sin (ω / 2 * t) ^ 2 = (1 - Real.cos (ω * t)) / 2 := by
      rw [show ω * t = 2 * (ω / 2 * t) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    have hU : 1 - Real.cos (ω * t) ≠ 0 := by
      rw [sqrt_g2t_div_12, abs_of_pos hcpos, show 3 * (c₁ / 24) = c₁ / 8 by ring, hgk] at ht
      have : 0 < Real.sin (ω / 2 * t) ^ 2 := sq_pos_of_ne_zero ht; linarith [hsn]
    simp only [timeBranch, hc, ↓reduceIte, abs_of_pos hcpos, wpBranch_pos_eq hcpos.le, hgk,
      inv_pow, hsn]
    dsimp only [ω] at hU ⊢; refine ⟨?_, hU⟩; field_simp; ring

private lemma biermann_den_fact (c₁ : ℝ) {r s₂ D C S chZ σ u : ℝ} (hr : r ≠ 0) (hσ : σ ^ 2 = 1)
    (hs2 : s₂ ^ 2 = 2) (hD2 : D ^ 2 = chZ) (hchZ : chZ = 2 * S ^ 2 + 1) (hCS : C ^ 2 = S ^ 2 + 1)
    (hD : D ≠ 0) (hchZ_ne : chZ ≠ 0) (hU : 1 - u ≠ 0) :
    2 * ((c₁ / 24) * (u + 5) / (1 - u)) - c₁ * (S ^ 2 + 2) / (12 * chZ) -
        (-c₁ / (32 * r ^ 2)) * (-2 * σ * r * (s₂ * C + 2 * σ) / D) ^ 2 =
      c₁ * (s₂ * C + σ) * (s₂ * C - σ * u) / (2 * (1 - u) * chZ) := by
  obtain ⟨hσ3, hσ4, _, _⟩ := pow_sq_reduce hσ
  field_simp; ring_nf; simp only [hσ4, hσ3, hσ, hs2, hD2, hchZ, hCS]; ring

private lemma biermann_alg (c₁ : ℝ) {r s₂ D C S chZ σ u : ℝ} (hc₁ : c₁ ≠ 0) (hr : r ≠ 0)
    (hσ : σ ^ 2 = 1) (hs2 : s₂ ^ 2 = 2) (hD2 : D ^ 2 = chZ) (hchZ : chZ = 2 * S ^ 2 + 1)
    (hCS : C ^ 2 = S ^ 2 + 1) (hD : D ≠ 0) (hchZ_ne : chZ ≠ 0) (hU : 1 - u ≠ 0)
    (hM : u - σ * s₂ * C ≠ 0)
    (hden : c₁ * (s₂ * C + σ) * (s₂ * C - σ * u) / (2 * (1 - u) * chZ) ≠ 0) :
    (-2 * (c₁ * (S ^ 2 + 2) / (12 * chZ)) * (-(σ * c₁ * s₂ * r * C) / (2 * chZ * D)) -
        (5 * (c₁ * (S ^ 2 + 2) / (12 * chZ)) ^ 2 - (-c₁ / (32 * r ^ 2)) *
            (2 * c₁ * r ^ 2 * (chZ ^ 2 - 4 * chZ * S ^ 2 + 3 * S ^ 4) / chZ ^ 2)) *
          (-2 * σ * r * (s₂ * C + 2 * σ) / D) + 2 * (-c₁ / (32 * r ^ 2)) *
          (-(σ * c₁ * s₂ * r * C) / (2 * chZ * D)) * (-2 * σ * r * (s₂ * C + 2 * σ) / D) ^ 2 +
        4 * ((c₁ / 24) * (u + 5) / (1 - u)) * (-(σ * c₁ * s₂ * r * C) / (2 * chZ * D) +
            2 * (c₁ * (S ^ 2 + 2) / (12 * chZ)) * (-2 * σ * r * (s₂ * C + 2 * σ) / D) +
            ((c₁ / 24) * (u + 5) / (1 - u)) * (-2 * σ * r * (s₂ * C + 2 * σ) / D))) /
      (c₁ * (s₂ * C + σ) * (s₂ * C - σ * u) / (2 * (1 - u) * chZ)) ^ 2 =
      2 * s₂ * r * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C)) := by
  set U := 1 - u; set M := u - σ * s₂ * C; set G := S ^ 2 + 2; set Q := s₂ * C + 2 * σ
  set E := chZ ^ 2 - 4 * chZ * S ^ 2 + 3 * S ^ 4; set wp := (c₁ / 24) * (u + 5) / U
  set δ₂ := -(σ * c₁ * s₂ * r * C) / (2 * chZ * D); set γ₂ := c₁ * G / (12 * chZ)
  set α₂ := -c₁ / (32 * r ^ 2); set ε₂ := 2 * c₁ * r ^ 2 * E / chZ ^ 2
  set f₀ := -2 * σ * r * Q / D; have hU' : U ≠ 0 := hU; have hM' : M ≠ 0 := hM
  have hσ3 : σ ^ 3 = σ := by rw [pow_succ, hσ, one_mul]
  have ht1 : -2 * γ₂ * δ₂ = c₁ ^ 2 * r * (6 * σ * s₂ * C * G * U ^ 2) /
      (72 * U ^ 2 * chZ ^ 2 * D) := by dsimp [γ₂, δ₂]; field_simp; ring
  have ht2 : (5 * γ₂ ^ 2 - α₂ * ε₂) * f₀ = -(c₁ ^ 2 * r * (5 * σ * G ^ 2 * Q * U ^ 2 +
      9 * σ * E * Q * U ^ 2) / (72 * U ^ 2 * chZ ^ 2 * D)) := by
    dsimp [γ₂, α₂, ε₂, f₀]; field_simp; ring
  have ht3 : 2 * α₂ * δ₂ * f₀ ^ 2 = c₁ ^ 2 * r * (9 * σ * s₂ * C * Q ^ 2 * U ^ 2) /
      (72 * U ^ 2 * chZ ^ 2 * D) := by
    dsimp [α₂, δ₂, f₀]; field_simp; simp only [hD2, hσ3]; ring
  have ht4 : 4 * wp * (δ₂ + 2 * γ₂ * f₀ + wp * f₀) = c₁ ^ 2 * r * (-6 * σ * s₂ * C * (u + 5) *
      U * chZ - 4 * σ * G * Q * (u + 5) * U * chZ - σ * Q * (u + 5) ^ 2 * chZ ^ 2) /
      (72 * U ^ 2 * chZ ^ 2 * D) := by dsimp [wp, δ₂, γ₂, f₀]; field_simp; ring
  have hpoly : 6 * σ * s₂ * C * G * U ^ 2 + 5 * σ * G ^ 2 * Q * U ^ 2 +
      9 * σ * E * Q * U ^ 2 + 9 * σ * s₂ * C * Q ^ 2 * U ^ 2 - 6 * σ * s₂ * C * (u + 5) * U *
      chZ - 4 * σ * G * Q * (u + 5) * U * chZ - σ * Q * (u + 5) ^ 2 * chZ ^ 2 =
      36 * s₂ * (σ * u * C + s₂ * S ^ 2) * (s₂ * C + σ) ^ 2 * M := by
    obtain ⟨hs3, hs4, hs5, _⟩ := pow_sq_reduce hs2; obtain ⟨hC3, hC4, _, _⟩ := pow_sq_reduce hCS
    dsimp [U, M, G, E, Q]; rw [hchZ]; rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      · ring_nf; simp only [hs2, hs3, hs4, hs5, hCS, hC3, hC4]; ring
  have hsum : -2 * γ₂ * δ₂ - (5 * γ₂ ^ 2 - α₂ * ε₂) * f₀ + 2 * α₂ * δ₂ * f₀ ^ 2 + 4 * wp *
      (δ₂ + 2 * γ₂ * f₀ + wp * f₀) = c₁ ^ 2 * r * (36 * s₂ * (σ * u * C + s₂ * S ^ 2) *
      (s₂ * C + σ) ^ 2 * M) / (72 * U ^ 2 * chZ ^ 2 * D) := by
    rw [ht1, ht2, ht3, ht4, ← hpoly]; ring
  have hsq : (s₂ * C - σ * u) ^ 2 = M ^ 2 := by
    dsimp [M]; rcases sq_eq_one_iff.mp hσ with h | h <;> simp [h] <;> ring
  rw [hsum, div_eq_div_iff (pow_ne_zero 2 hden) (mul_ne_zero hD hM')]; field_simp; rw [hsq]; ring

/-- Away from the poles of `wpBranch c₁`, the Biermann–Weierstrass formula along
`(hSol, f0Sol)` equals `fSol c₁ c₂ t z`. -/
theorem biermannWeierstrass_hSol_eq_fSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    {wp' : ℝ → ℝ} {t z : ℝ} (ht : if c₁ < 0 then t ≠ 0 else
      Real.sin (Real.sqrt (3 * Real.sqrt (g2t c₁ / 12)) * t) ≠ 0) :
    biermannWeierstrass a c₁ c₂ c₃ (hSol c₁ c₂) (f0Sol c₁ c₂) (wpBranch c₁) wp' t z =
      fSol c₁ c₂ t z := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  have hpos := condC2_c2_div_c1_pos hC
  have hr : Real.sqrt (c₂ / c₁) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hr2 := Real.sq_sqrt hpos.le; have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hch := Real.cosh_pos (c₁ * z); have hD := Real.sqrt_ne_zero'.mpr hch
  obtain ⟨hwp, hU⟩ := wpBranch_eq_branch hC ht; have hM := timeBranch_sub_ne_zero c₁ t z
  have hden_ne : c₁ * (Real.sqrt 2 * Real.cosh (c₁ * z / 2) + branchSign c₁) *
      (Real.sqrt 2 * Real.cosh (c₁ * z / 2) - branchSign c₁ * timeBranch c₁ t) /
      (2 * (1 - timeBranch c₁ t) * Real.cosh (c₁ * z)) ≠ 0 := by
    have h1 : Real.sqrt 2 * Real.cosh (c₁ * z / 2) + branchSign c₁ ≠ 0 := by
      by_cases hc : c₁ < 0 <;> simp only [branchSign, hc, ↓reduceIte] <;>
        nlinarith only [Real.one_le_cosh (c₁ * z / 2), one_lt_sqrt_two]
    have h2 : Real.sqrt 2 * Real.cosh (c₁ * z / 2) - branchSign c₁ * timeBranch c₁ t ≠ 0 :=
      fun h0 ↦ hM (by linear_combination -branchSign c₁ * h0 - timeBranch c₁ t * branchSign_sq c₁)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hc₁ h1) h2)
      (mul_ne_zero (mul_ne_zero two_ne_zero hU) hch.ne')
  have hr2a : r2Alpha a = -c₁ / (32 * Real.sqrt (c₂ / c₁) ^ 2) := by
    rw [r2Alpha_apply, condC2_a_eq hC]; field_simp; rw [hr2]; field_simp; ring
  have hr2d : r2Delta a c₁ c₂ c₃ (hSol c₁ c₂ z) = -(branchSign c₁ * c₁ * Real.sqrt 2 *
      Real.sqrt (c₂ / c₁) * Real.cosh (c₁ * z / 2)) / (2 * Real.cosh (c₁ * z) *
      Real.sqrt (Real.cosh (c₁ * z))) := by rw [r2Delta_hSol_eq hC z, amp_eq_two_sqrt2_r]; ring
  have hr2e : r2Epsilon a c₁ c₂ (hSol c₁ c₂ z) = 2 * c₁ * Real.sqrt (c₂ / c₁) ^ 2 *
      (Real.cosh (c₁ * z) ^ 2 - 4 * Real.cosh (c₁ * z) * Real.sinh (c₁ * z / 2) ^ 2 +
        3 * Real.sinh (c₁ * z / 2) ^ 4) / Real.cosh (c₁ * z) ^ 2 := by
    rw [r2Epsilon_hSol_eq hC (condC2_amp_sq hC) z, condC2_amp_sq hC, hr2]; field_simp; ring
  rw [biermannWeierstrass_def, r2Eval_hSol_f0Sol hC z, Real.sqrt_zero, mul_zero, add_zero,
    mul_zero, sub_zero, hr2a, r2Gamma_hSol_eq hC z, hr2d, hr2e, f0Sol_eq_branch, hwp,
    fSol_eq_fProfile, fProfile, amp_eq_two_sqrt2_r,
    biermann_den_fact c₁ hr (branchSign_sq c₁) hs2 (Real.sq_sqrt hch.le)
      (cosh_eq_two_sinh_sq_add_one (c₁ * z)) (Real.cosh_sq _) hD hch.ne' hU,
    biermann_alg c₁ hc₁ hr (branchSign_sq c₁) hs2 (Real.sq_sqrt hch.le)
      (cosh_eq_two_sinh_sq_add_one (c₁ * z)) (Real.cosh_sq _) hD hch.ne' hU hM hden_ne]

private lemma psiAnsatz_fSol_alg {A s₂ D C S chZ σ u : ℝ} (E : ℂ) (hσ : σ ^ 2 = 1)
    (hD2 : D ^ 2 = chZ) (hchZ : chZ = C ^ 2 + S ^ 2) (hD : (D : ℂ) ≠ 0)
    (hM : ((u - σ * s₂ * C : ℝ) : ℂ) ≠ 0) :
    ((A * (σ * u * C + s₂ * S ^ 2) / (D * (u - σ * s₂ * C)) : ℝ) +
        Complex.I * ((-A * (σ * S) / D : ℝ) : ℂ)) * (((C : ℂ) + Complex.I * (S : ℂ)) /
      (D : ℂ) * E) = (A : ℂ) * ((σ * u : ℝ) + Complex.I * (s₂ * S : ℝ)) /
      ((u - σ * s₂ * C : ℝ) : ℂ) * E := by
  have hD2c : (D : ℂ) ^ 2 = (chZ : ℂ) := by exact_mod_cast hD2
  have hchZc : (chZ : ℂ) = (C : ℂ) ^ 2 + (S : ℂ) ^ 2 := by exact_mod_cast hchZ
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_pow]
  set M : ℂ := ((u - σ * s₂ * C : ℝ) : ℂ); have hM' : M ≠ 0 := hM
  field_simp; dsimp only [M]; simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  ring_nf; simp only [Complex.I_sq, hD2c, hchZc, hσc]; ring

/-- Under `(C₂)`, assembling `(fSol, dSol, phiSol)` via `psiAnsatz` recovers `psiSol`. -/
theorem psiAnsatz_fSol_eq_psiSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (t z : ℝ) :
    psiAnsatz (fSol c₁ c₂) (dSol c₁ c₂) (phiSol c₁) t z = psiSol c₁ c₂ t z := by
  have hch := Real.cosh_pos (c₁ * z)
  have hD := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hch)
  have hM := Complex.ofReal_ne_zero.mpr (timeBranch_sub_ne_zero c₁ t z)
  have hpsi : psiSol c₁ c₂ t z = (Real.sqrt (8 * c₂ / c₁) : ℂ) *
      ((branchSign c₁ * timeBranch c₁ t : ℝ) + Complex.I * (Real.sqrt 2 *
        Real.sinh (c₁ * z / 2) : ℝ)) / ((timeBranch c₁ t - branchSign c₁ * Real.sqrt 2 *
        Real.cosh (c₁ * z / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((c₁ * z / 2 : ℝ) : ℂ)) := by
    rw [psiSol_def]; by_cases hc : c₁ < 0 <;> simp [branchSign, timeBranch, hc, sub_eq_add_neg]
  rw [psiAnsatz_def, cexp_I_phiSol, dSol_eq_dSolSmooth hC z, dSolSmooth_def, branchSign_sinh_half,
    fSol_eq_fProfile, fProfile, hpsi]
  simpa [neg_mul, mul_assoc] using psiAnsatz_fSol_alg (A := Real.sqrt (8 * c₂ / c₁))
    (Complex.exp (Complex.I * ((c₁ * z / 2 : ℝ) : ℂ))) (branchSign_sq c₁) (Real.sq_sqrt hch.le)
    (cosh_eq_sq_add_sq_half (c₁ * z)) hD hM

/-- Main theorem of Section 3 & 5: for every `(a, c₁, c₂, c₃)` in `P_C` (`CondC2 a c₁ c₂ c₃`),
`psiSol c₁ c₂` is a global classical solution of `i Ψ_z + Ψ_{tt} + a |Ψ|² Ψ = 0`. -/
theorem psiSol_isNLSSolution {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    PaperLib.PDE.IsNLSSolution a id (fun z t ↦ psiSol c₁ c₂ t z) := by
  rw [show (fun z t ↦ psiSol c₁ c₂ t z) = fun z t ↦ psiAnsatz (fSol c₁ c₂) (dSol c₁ c₂)
      (phiSol c₁) t z from funext fun z ↦ funext fun t ↦ (psiAnsatz_fSol_eq_psiSol hC t z).symm]
  refine isNLSSolution_psiAnsatz (fun z ↦ (contDiff_fSol_t c₁ c₂ z).of_le le_top)
    (fun t z ↦ differentiable_fSol_z c₁ c₂ t z) (fun z ↦ (hasDerivAt_dSol hC z).differentiableAt)
    (fun z ↦ (hasDerivAt_phiSol c₁ z).differentiableAt) (fun z ↦ (dSol_sq_eq_hSol hC z).symm)
    (fun z ↦ deriv_dSol_eq_two_r2Delta hC z) (fun z ↦ deriv_phiSol_eq hC z)
    (fun t z ↦ iteratedDeriv_two_fSol_t hC t z) fun t z ↦ by
      have hres := repairedEq5Residual_fSol_eq_zero hC t z
      rw [consistencyResidual_def, dSol_def]; rw [repairedEq5Residual_def] at hres; linarith

end Papers.arxiv_2604_13838

end
end
