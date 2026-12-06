module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs
public import Papers.arxiv_2608_05338.ExteriorCharRoots
public import Papers.arxiv_2608_05338.ExteriorTBC

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Lattice Bessel Green Function Witness and Errata #1–#2 Disproofs

Formalizes the exact whole-lattice Bessel Green function witness `besselGreenFun` and refutes
Errata #1 and #2 in Section 2.2 of `arXiv:2608.05338v1` under standard Lean axioms (see
`NormEvolution.lean` for whole-lattice norm conservation $M_{\mathbb{Z}}(t) = h$ and finite-box
evacuation $M(t) \to 0$ for the same lattice Green function):

- `besselGreenFun h j t = \mathrm{i}^{j-1}\mathrm{e}^{-\mathrm{i} t/h^2} J_{j-1}(t/h^2)` as a
  bounded, exponentially Laplace-integrable whole-lattice $\ell^2(\mathbb{Z})$ solution and
  right-exterior solution for $J \ge 2$, jointly inhabiting the hypotheses of
  `forwardDiff_rightExterior_eq_exteriorForwardDtN`,
  `backwardDiff_wholeLattice_eq_repairedRightTBC`, and
  `forwardDiff_wholeLattice_zero_eq_repairedLeftTBC`.
- Erratum #1 disproofs (`paper.tex:212-213, 286-290`): `not_backwardDiff_eq_forwardDiff_right`,
  `not_tbc1_literal_for_backwardDiff`, and `not_forwardDiff_zero_eq_backwardDiff_left`.
- Erratum #2 disproofs (`paper.tex:274, 278`): `not_sqrt_neg_eq_i_mul_sqrt_shift` and
  `not_sqrt_neg_eq_laplace_shift`.

## Main declarations

- `Papers.arxiv_2608_05338.besselGreenFun`, `Papers.arxiv_2608_05338.besselGreenFun_def`,
  `Papers.arxiv_2608_05338.besselGreenFun_norm_le_one`,
  `Papers.arxiv_2608_05338.besselGreenFun_isWholeLatticeSchrodingerSol`,
  `Papers.arxiv_2608_05338.besselGreenFun_isRightExteriorSol`,
  `Papers.arxiv_2608_05338.besselGreenFun_exponential_integrable`,
  `Papers.arxiv_2608_05338.besselGreenFun_joint_nonvacuity_witness`,
  `Papers.arxiv_2608_05338.besselJ_one_one_pos`
- `Papers.arxiv_2608_05338.not_backwardDiff_eq_forwardDiff_right`,
  `Papers.arxiv_2608_05338.not_tbc1_literal_for_backwardDiff`,
  `Papers.arxiv_2608_05338.not_forwardDiff_zero_eq_backwardDiff_left`
- `Papers.arxiv_2608_05338.not_sqrt_neg_eq_i_mul_sqrt_shift`,
  `Papers.arxiv_2608_05338.not_sqrt_neg_eq_laplace_shift`

## Source correspondence

- Eq. `\eqref{sdse}`, `\eqref{interior}`, `\eqref{exterior}` (`paper.tex:169-209`):
  `besselGreenFun`, `besselGreenFun_isWholeLatticeSchrodingerSol`,
  `besselGreenFun_isRightExteriorSol`, `besselGreenFun_joint_nonvacuity_witness`
- Erratum #1 (`paper.tex:212-213, 286-290`): `not_backwardDiff_eq_forwardDiff_right`,
  `not_tbc1_literal_for_backwardDiff`, `not_forwardDiff_zero_eq_backwardDiff_left`
- Erratum #2 (`paper.tex:274, 278`): `not_sqrt_neg_eq_i_mul_sqrt_shift`,
  `not_sqrt_neg_eq_laplace_shift`

## Formalization Notes

Disproofs of Errata #1 and #2 (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Exact whole-lattice Bessel Green function solution centered at site $j = 1$:
$\Psi_j(t) = \mathrm{i}^{j-1}\mathrm{e}^{-\mathrm{i} t / h^2} J_{j-1}(t / h^2)$. -/
noncomputable def besselGreenFun (h : ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  Complex.I ^ (j - 1) * Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) *
    (Real.besselJ (j - 1 : ℤ) (t / h ^ 2) : ℂ)

/-- Unfolding formula for `besselGreenFun`. -/
lemma besselGreenFun_def (h : ℝ) (j : ℤ) (t : ℝ) :
    besselGreenFun h j t =
      Complex.I ^ (j - 1) * Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) *
        (Real.besselJ (j - 1 : ℤ) (t / h ^ 2) : ℂ) := by
  unfold besselGreenFun; rfl

private lemma besselJ_int_zero_eq (n : ℤ) :
    Real.besselJ n 0 = if n = 0 then 1 else 0 := by
  rw [Real.besselJ_int_eq_integral]
  split_ifs with hn
  · subst hn
    simp [Real.pi_ne_zero]
  · have hcongr : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (0 * Real.sin θ - (n : ℝ) * θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [zero_mul, zero_sub, Real.cos_neg]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Real.sin ((n : ℝ) * x) / (n : ℝ))
          (Real.cos ((n : ℝ) * θ)) θ := fun θ _ ↦ by
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hd := (Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ
        ((hasDerivAt_id' θ).const_mul (n : ℝ))
      refine (hd.div_const (n : ℝ)).congr_deriv ?_
      field_simp [hn']
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)).intervalIntegrable _ _)]
    simp [Real.sin_int_mul_pi]

private lemma continuous_besselGreenFun (h : ℝ) (j : ℤ) : Continuous (besselGreenFun h j) := by
  have heq : besselGreenFun h j = fun t : ℝ ↦
      Complex.I ^ (j - 1) * Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) *
        (Real.besselJ (j - 1 : ℤ) (t / h ^ 2) : ℂ) := funext (besselGreenFun_def h j)
  rw [heq]
  have hcontJ : Continuous fun t : ℝ ↦ (Real.besselJ (j - 1 : ℤ) (t / h ^ 2) : ℂ) :=
    Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int (j - 1)).comp
      (continuous_id.div_const (h ^ 2)))
  exact (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.div_const (h ^ 2)))))).mul hcontJ

private lemma memℓp_comp_of_injective {α β E : Type*} [NormedAddCommGroup E]
    (f : β → E) (g : α → β) (hf : Memℓp f 2) (hg : Function.Injective g) :
    Memℓp (fun a ↦ f (g a)) 2 := by
  rw [memℓp_gen_iff (p := 2) (by norm_num)] at hf ⊢
  exact hf.comp_injective hg

/-- Uniform modulus bound `‖besselGreenFun h j t‖ ≤ 1` for all `h, j, t`. -/
lemma besselGreenFun_norm_le_one (h : ℝ) (j : ℤ) (t : ℝ) :
    ‖besselGreenFun h j t‖ ≤ 1 := by
  rw [besselGreenFun_def, norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul]
  have hexp : ‖Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((t / h ^ 2 : ℝ) : ℂ) = ((-(t / h ^ 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_besselJ_int_le_one (j - 1) (t / h ^ 2)

/-- For $h > 0$, `besselGreenFun h` is a whole-lattice $\ell^2(\mathbb{Z})$ solution of
`\eqref{sdse}` (`paper.tex:169-176`). -/
theorem besselGreenFun_isWholeLatticeSchrodingerSol {h : ℝ} (hh : 0 < h) :
    IsWholeLatticeSchrodingerSol h (besselGreenFun h) := by
  rw [isWholeLatticeSchrodingerSol_iff]
  refine ⟨hh, ?_, fun j ↦ (continuous_besselGreenFun h j).continuousOn, ?_⟩
  · intro t _
    rw [memℓp_gen_iff (p := 2) (by norm_num)]
    have hnorm : ∀ j : ℤ, ‖besselGreenFun h j t‖ ^ ((2 : ℝ≥0∞).toReal) =
        (Real.besselJ (j - 1 : ℤ) (t / h ^ 2)) ^ 2 := fun j ↦ by
      rw [besselGreenFun_def, norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
        show -Complex.I * ((t / h ^ 2 : ℝ) : ℂ) = ((-(t / h ^ 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    simp_rw [hnorm]
    have heqv := (Equiv.subRight (1 : ℤ)).summable_iff (f := fun n : ℤ ↦
      (Real.besselJ n (t / h ^ 2)) ^ 2)
    exact heqv.mpr (Real.hasSum_besselJ_sq (t / h ^ 2)).summable
  · intro j t _
    rw [isDiscreteSchrodingerAt_iff]
    let n : ℤ := j - 1
    let x : ℝ := t / h ^ 2
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ / h ^ 2) (1 / h ^ 2) t := by
      simpa using (hasDerivAt_id' t).div_const (h ^ 2)
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * ((τ / h ^ 2 : ℝ) : ℂ)))
        ((-Complex.I / (h : ℂ) ^ 2) * Complex.exp (-Complex.I * ((x : ℝ) : ℂ))) t := by
      have harg : HasDerivAt (fun τ : ℝ ↦ -Complex.I * ((τ / h ^ 2 : ℝ) : ℂ))
          (-Complex.I / (h : ℂ) ^ 2) t := by
        refine (hlin.ofReal_comp.const_mul (-Complex.I)).congr_deriv ?_
        push_cast
        ring
      refine harg.cexp.congr_deriv ?_
      dsimp only [x]
      ring
    have hJ_d : HasDerivAt (fun τ : ℝ ↦ (Real.besselJ n (τ / h ^ 2) : ℂ))
        (((((Real.besselJ (n - 1 : ℤ) x - Real.besselJ (n + 1 : ℤ) x) / 2) / h ^ 2 : ℝ) : ℂ))
        t := by
      have hreal : HasDerivAt (fun τ : ℝ ↦ Real.besselJ n (τ / h ^ 2))
          (((Real.besselJ (n - 1 : ℤ) x - Real.besselJ (n + 1 : ℤ) x) / 2) / h ^ 2) t := by
        have h1 := (Real.hasDerivAt_besselJ_int n x).comp t hlin
        have hsub : ((n : ℝ) - 1) = ((n - 1 : ℤ) : ℝ) := by push_cast; ring
        have hadd : ((n : ℝ) + 1) = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hsub, hadd] at h1
        refine h1.congr_deriv ?_
        ring
      exact hreal.ofReal_comp
    have hprod := (hexp_d.const_mul (Complex.I ^ n)).mul hJ_d
    have hfun : besselGreenFun h j = fun τ : ℝ ↦
        Complex.I ^ n * Complex.exp (-Complex.I * ((τ / h ^ 2 : ℝ) : ℂ)) *
          (Real.besselJ n (τ / h ^ 2) : ℂ) := funext (besselGreenFun_def h j)
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [discreteLaplacian_def]
    have hm : Complex.I ^ (j - 1 - 1) = -Complex.I * Complex.I ^ n := by
      rw [show j - 1 - 1 = n - 1 by omega, zpow_sub_one₀ Complex.I_ne_zero, Complex.inv_I]
      ring
    have hp : Complex.I ^ (j + 1 - 1) = Complex.I * Complex.I ^ n := by
      rw [show j + 1 - 1 = n + 1 by omega, zpow_add_one₀ Complex.I_ne_zero]
      ring
    have hidx_m : j - 1 - 1 = n - 1 := by omega
    have hidx_p : j + 1 - 1 = n + 1 := by omega
    rw [besselGreenFun_def, besselGreenFun_def, besselGreenFun_def, hm, hp, hidx_m, hidx_p]
    have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    dsimp only [n, x]
    push_cast
    field_simp [hc]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- For $h > 0$ and $J \ge 2$, `besselGreenFun h` is a right-exterior solution
`IsRightExteriorSol h J (besselGreenFun h J) (besselGreenFun h)`. -/
theorem besselGreenFun_isRightExteriorSol {h : ℝ} (hh : 0 < h) {J : ℤ} (hJ : 2 ≤ J) :
    IsRightExteriorSol h J (besselGreenFun h J) (besselGreenFun h) := by
  obtain ⟨-, hℓ2, hcont, hschrod⟩ :=
    isWholeLatticeSchrodingerSol_iff.mp (besselGreenFun_isWholeLatticeSchrodingerSol hh)
  rw [isRightExteriorSol_iff]
  refine ⟨hh, fun j _ ↦ hcont j, fun j _ t ht ↦ hschrod j t ht, fun j hj ↦ ?_,
    fun _ _ ↦ rfl, fun t ht ↦ memℓp_comp_of_injective (fun j ↦ besselGreenFun h j t)
      (fun k : ℕ ↦ J + (k : ℤ)) (hℓ2 t ht) fun a b hab ↦ by dsimp only at hab; omega⟩
  have hne : j - 1 ≠ 0 := by omega
  rw [besselGreenFun_def, zero_div, besselJ_int_zero_eq (j - 1),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)]
  simp

/-- Exponential Laplace integrability of `besselGreenFun h j` for all $h, j$ and
$\mathrm{Re}(s) > 0$. -/
theorem besselGreenFun_exponential_integrable (h : ℝ) (j : ℤ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * besselGreenFun h j t) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * besselGreenFun h j t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuous_besselGreenFun h j).continuousOn).aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t _
  rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
  simpa using mul_le_of_le_one_right (Real.exp_pos _).le (besselGreenFun_norm_le_one h j t)

/-- Joint non-vacuity witness: `besselGreenFun 1` at $h = 1, J = 2$ simultaneously satisfies
every hypothesis of `forwardDiff_rightExterior_eq_exteriorForwardDtN`,
`backwardDiff_wholeLattice_eq_repairedRightTBC`, and
`forwardDiff_wholeLattice_zero_eq_repairedLeftTBC`. -/
theorem besselGreenFun_joint_nonvacuity_witness :
    IsWholeLatticeSchrodingerSol 1 (besselGreenFun 1) ∧
      IsInteriorSchrodingerSol 1 2 (besselGreenFun 1) ∧
      IsRightExteriorSol 1 2 (besselGreenFun 1 2) (besselGreenFun 1) ∧
      (∀ j : ℤ, j ≤ 0 → besselGreenFun 1 j 0 = 0) ∧
      (∀ j : ℤ, 2 ≤ j → besselGreenFun 1 j 0 = 0) ∧
      (∀ j : ℤ, ∀ t : ℝ, 0 ≤ t → ‖besselGreenFun 1 j t‖ ≤ 1 * Real.exp (0 * t)) := by
  have hwhole := besselGreenFun_isWholeLatticeSchrodingerSol zero_lt_one
  have hext := besselGreenFun_isRightExteriorSol zero_lt_one (le_refl (2 : ℤ))
  obtain ⟨-, -, hcont, hschrod⟩ := isWholeLatticeSchrodingerSol_iff.mp hwhole
  refine ⟨hwhole, ?_, hext, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j t _ ↦ ?_⟩
  · rw [isInteriorSchrodingerSol_iff]
    exact ⟨zero_lt_one, by norm_num, hcont, fun j _ _ t ht ↦ hschrod j t ht⟩
  · rw [besselGreenFun_def, zero_div, besselJ_int_zero_eq (j - 1),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]
    simp
  · rw [besselGreenFun_def, zero_div, besselJ_int_zero_eq (j - 1),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]
    simp
  · simpa only [zero_mul, Real.exp_zero, mul_one] using besselGreenFun_norm_le_one 1 j t

/-- Strict positivity $J_1(1) > 0$ via Poisson's integral representation. -/
theorem besselJ_one_one_pos : 0 < Real.besselJ 1 1 := by
  rw [Real.besselJ_eq_poisson_integral (by norm_num : (-1 / 2 : ℝ) < 1) zero_lt_one]
  have hpref : 0 < ((1 : ℝ) / 2) ^ (1 : ℝ) / (Real.sqrt Real.pi * Real.Gamma (1 + 1 / 2)) := by
    positivity
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (1 * t)
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    refine (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).mul
      (Real.continuous_cos.comp (continuous_const_mul 1))
  have hg_nn : ∀ t ∈ Ioc (-1 : ℝ) 1, 0 ≤ g t := fun t ht ↦ by
    have hpow : 0 ≤ (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) :=
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have hcos : 0 ≤ Real.cos (1 * t) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [ht.1, Real.two_le_pi], by linarith [ht.2, Real.two_le_pi]⟩
    exact mul_nonneg hpow hcos
  have hg_pos : ∃ c ∈ Icc (-1 : ℝ) 1, 0 < g c :=
    ⟨0, ⟨by norm_num, by norm_num⟩, by norm_num [g]⟩
  exact mul_pos hpref (intervalIntegral.integral_pos (by norm_num) hg_cont hg_nn hg_pos)

private lemma deriv_besselGreenFun_one_two_at_one_ne_zero :
    deriv (besselGreenFun 1 2) 1 ≠ 0 := by
  have h0 : besselGreenFun 1 2 = fun t : ℝ ↦
      Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) * (Real.besselJ (1 : ℤ) t : ℂ)) := by
    ext t
    simp only [besselGreenFun_def, Int.reduceSub, zpow_one, one_pow, div_one, Int.cast_one]
    ring
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I)) 1 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ)) (-Complex.I) 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).const_mul (-Complex.I)
    refine hlin.cexp.congr_deriv ?_
    simp only [Complex.ofReal_one, mul_one]
    ring
  have hJ_d : HasDerivAt (fun t : ℝ ↦ (Real.besselJ (1 : ℤ) t : ℂ))
      ((deriv (Real.besselJ (1 : ℤ)) 1 : ℝ) : ℂ) 1 := by
    have hr := (Real.hasDerivAt_besselJ_int 1 1)
    rw [← hr.deriv] at hr
    exact hr.ofReal_comp
  have hd : HasDerivAt (besselGreenFun 1 2)
      (Complex.I * ((-Complex.I * Complex.exp (-Complex.I)) * (Real.besselJ (1 : ℤ) 1 : ℂ) +
        Complex.exp (-Complex.I * ((1 : ℝ) : ℂ)) * ((deriv (Real.besselJ (1 : ℤ)) 1 : ℝ) : ℂ)))
      1 := by
    have hd0 := (hexp_d.mul hJ_d).const_mul Complex.I
    rw [h0]
    exact hd0
  have hd_val : deriv (besselGreenFun 1 2) 1 =
      Complex.exp (-Complex.I) *
        ((Real.besselJ 1 1 : ℂ) + Complex.I * ((deriv (Real.besselJ (1 : ℤ)) 1 : ℝ) : ℂ)) := by
    rw [hd.deriv]
    simp only [Int.cast_one, Complex.ofReal_one, mul_one]
    linear_combination (Real.besselJ 1 1 : ℂ) * Complex.exp (-Complex.I) * (-Complex.I_sq)
  intro hzero
  have hre : (Complex.exp Complex.I * deriv (besselGreenFun 1 2) 1).re = Real.besselJ 1 1 := by
    rw [hd_val, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    simp [Complex.mul_re]
  have hz : (Complex.exp Complex.I * deriv (besselGreenFun 1 2) 1).re = 0 := by
    simp [hzero]
  linarith [besselJ_one_one_pos]

/-- **Erratum #1 disproof (right boundary flux continuity, `paper.tex:212`)**:
it is false in general that $D_x^- \Psi_J(t) = D_x^+ \Phi_J(t)$ for whole-lattice and matched
right-exterior solutions with compactly supported interior initial data; `besselGreenFun 1` at
$h = 1, J = 2, t = 1$ gives an explicit counterexample since
$D_x^- \Psi_2(1) - D_x^+ \Phi_2(1) = 2\mathrm{i}\,\Psi_2'(1) \ne 0$. -/
theorem not_backwardDiff_eq_forwardDiff_right :
    ¬ (∀ (h : ℝ) (J : ℤ) (Ψ Φ : ℤ → ℝ → ℂ),
      IsWholeLatticeSchrodingerSol h Ψ →
      IsInteriorSchrodingerSol h J Ψ →
      IsRightExteriorSol h J (Ψ J) Φ →
      (∀ j : ℤ, j ≤ 0 → Ψ j 0 = 0) →
      (∀ j : ℤ, J ≤ j → Ψ j 0 = 0) →
      (∀ j : ℤ, J ≤ j → ∀ t : ℝ, 0 ≤ t → Φ j t = Ψ j t) →
      ∀ t : ℝ, 0 < t →
        backwardDiff h (fun j ↦ Ψ j t) J = forwardDiff h (fun j ↦ Φ j t) J) := by
  intro hall
  obtain ⟨hwhole, hint, hext, hinitL, hinitR, -⟩ := besselGreenFun_joint_nonvacuity_witness
  have heq := hall 1 2 (besselGreenFun 1) (besselGreenFun 1) hwhole hint hext hinitL hinitR
    (fun _ _ _ _ ↦ rfl) 1 zero_lt_one
  have hrep := backwardDiff_wholeLattice_eq_repairedRightTBC 2 hwhole hinitR
    zero_lt_one ⟨1, zero_le_one, 0, zero_lt_one, fun j _ t _ ↦ by
      simpa only [zero_mul, Real.exp_zero, mul_one] using besselGreenFun_norm_le_one 1 j t⟩
    zero_lt_one
  have hfwd := forwardDiff_rightExterior_eq_exteriorForwardDtN hext zero_lt_one
    ⟨1, zero_le_one, 0, zero_lt_one, fun j _ t _ ↦ by
      simpa only [zero_mul, Real.exp_zero, mul_one] using besselGreenFun_norm_le_one 1 j t⟩
    1 zero_le_one
  rw [repairedRightTBC_def, ← hfwd] at hrep
  rw [heq] at hrep
  have hzero : 2 * Complex.I * ((1 : ℝ) : ℂ) * deriv (besselGreenFun 1 2) 1 = 0 := by
    linear_combination -hrep
  have hc : 2 * Complex.I * ((1 : ℝ) : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  exact deriv_besselGreenFun_one_two_at_one_ne_zero ((mul_eq_zero.mp hzero).resolve_left hc)

/-- **Erratum #1 disproof (literal `\eqref{tbc1}` for $D_x^- \Psi_J$, `paper.tex:286-290`)**:
it is false in general that $D_x^- \Psi_J(t) = \mathrm{exteriorForwardDtN}\ h\ \Psi_J\ t$ without
the $2\mathrm{i} h\,\Psi_J'(t)$ term, even for bounded whole-lattice solutions with compactly
supported interior initial data ($h = 1, J = 2, t = 1$ via `besselGreenFun 1`). -/
theorem not_tbc1_literal_for_backwardDiff :
    ¬ (∀ (h : ℝ) (J : ℤ) (Ψ : ℤ → ℝ → ℂ),
      IsWholeLatticeSchrodingerSol h Ψ →
      IsInteriorSchrodingerSol h J Ψ →
      (∀ j : ℤ, j ≤ 0 → Ψ j 0 = 0) →
      (∀ j : ℤ, J ≤ j → Ψ j 0 = 0) →
      (∀ j : ℤ, ∀ t : ℝ, 0 ≤ t → ‖Ψ j t‖ ≤ 1) →
      ∀ t : ℝ, 0 < t →
        backwardDiff h (fun j ↦ Ψ j t) J = exteriorForwardDtN h (Ψ J) t) := by
  intro hall
  obtain ⟨hwhole, hint, _, hinitL, hinitR, _⟩ := besselGreenFun_joint_nonvacuity_witness
  have heq := hall 1 2 (besselGreenFun 1) hwhole hint hinitL hinitR
    (fun j t _ ↦ besselGreenFun_norm_le_one 1 j t) 1 zero_lt_one
  have hrep := backwardDiff_wholeLattice_eq_repairedRightTBC 2 hwhole hinitR
    zero_lt_one ⟨1, zero_le_one, 0, zero_lt_one, fun j _ t _ ↦ by
      simpa only [zero_mul, Real.exp_zero, mul_one] using besselGreenFun_norm_le_one 1 j t⟩
    zero_lt_one
  rw [repairedRightTBC_def, heq] at hrep
  have hzero : 2 * Complex.I * ((1 : ℝ) : ℂ) * deriv (besselGreenFun 1 2) 1 = 0 := by
    linear_combination -hrep
  have hc : 2 * Complex.I * ((1 : ℝ) : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  exact deriv_besselGreenFun_one_two_at_one_ne_zero ((mul_eq_zero.mp hzero).resolve_left hc)

/-- **Erratum #1 disproof (left boundary flux continuity, `paper.tex:213`)**:
it is false in general that $D_x^+ \Psi_0(t) = D_x^- \Phi_0(t)$ for whole-lattice and matched
left-exterior solutions with compactly supported interior initial data; `besselGreenFun 1` at
$h = 1, J = 2, t = 1$ gives an explicit counterexample since
$D_x^+ \Psi_0(1) - D_x^- \Psi_0(1) = -2\mathrm{i}\,\Psi_0'(1) = -2\mathrm{i}\,\Psi_2'(1) \ne 0$. -/
theorem not_forwardDiff_zero_eq_backwardDiff_left :
    ¬ (∀ (h : ℝ) (J : ℤ) (Ψ Φ : ℤ → ℝ → ℂ),
      IsWholeLatticeSchrodingerSol h Ψ →
      IsInteriorSchrodingerSol h J Ψ →
      IsLeftExteriorSol h (Ψ 0) Φ →
      (∀ j : ℤ, j ≤ 0 → Ψ j 0 = 0) →
      (∀ j : ℤ, J ≤ j → Ψ j 0 = 0) →
      (∀ j : ℤ, j ≤ 0 → ∀ t : ℝ, 0 ≤ t → Φ j t = Ψ j t) →
      ∀ t : ℝ, 0 < t →
        forwardDiff h (fun j ↦ Ψ j t) 0 = backwardDiff h (fun j ↦ Φ j t) 0) := by
  intro hall
  obtain ⟨hwhole, hint, -, hinitL, hinitR, -⟩ := besselGreenFun_joint_nonvacuity_witness
  obtain ⟨-, hℓ2, hcont, hschrod⟩ := isWholeLatticeSchrodingerSol_iff.mp hwhole
  have hleft : IsLeftExteriorSol 1 (besselGreenFun 1 0) (besselGreenFun 1) := by
    rw [isLeftExteriorSol_iff]
    refine ⟨zero_lt_one, fun j _ ↦ hcont j, fun j _ t ht ↦ hschrod j t ht, hinitL,
      fun _ _ ↦ rfl, fun t ht ↦ memℓp_comp_of_injective (fun j ↦ besselGreenFun 1 j t)
        (fun k : ℕ ↦ -(k : ℤ)) (hℓ2 t ht) fun a b hab ↦ by dsimp only at hab; omega⟩
  have heq := hall 1 2 (besselGreenFun 1) (besselGreenFun 1) hwhole hint hleft hinitL hinitR
    (fun _ _ _ _ ↦ rfl) 1 zero_lt_one
  obtain ⟨_, hschrod0⟩ := isDiscreteSchrodingerAt_iff_deriv.mp (hschrod 0 1 zero_lt_one)
  rw [discreteLaplacian_eq_forward_sub_backward one_ne_zero, heq, sub_self, zero_div, add_zero]
    at hschrod0
  have hsym : besselGreenFun 1 0 = besselGreenFun 1 2 := by
    ext t
    rw [besselGreenFun_def, besselGreenFun_def]
    simp only [zero_sub, Int.reduceSub, zpow_neg, zpow_one, Complex.inv_I]
    rw [Real.besselJ_neg_int 1]
    simp only [zpow_one, neg_one_mul, Complex.ofReal_neg]
    ring
  rw [hsym] at hschrod0
  exact deriv_besselGreenFun_one_two_at_one_ne_zero
    ((mul_eq_zero.mp hschrod0).resolve_left Complex.I_ne_zero)

/-- **Erratum #2 disproof (`paper.tex:274`)**:
on the principal complex square root branch `Complex.sqrt`, the identity
$\sqrt{-2\mathrm{i} s - h^2 s^2} = \mathrm{i} h \sqrt{(s + \mathrm{i}/h^2)^2 + 1/h^4}$
fails even for positive real $h$ and $s$, as witnessed at $h = 1, s = 1$ where the LHS has
strictly negative imaginary part and the RHS has strictly positive imaginary part. -/
theorem not_sqrt_neg_eq_i_mul_sqrt_shift :
    ¬ (∀ (h : ℝ), 0 < h → ∀ (s : ℂ), 0 < s.re →
      Complex.sqrt (-2 * Complex.I * s - (h : ℂ) ^ 2 * s ^ 2) =
        Complex.I * (h : ℂ) *
          Complex.sqrt ((s + Complex.I / (h : ℂ) ^ 2) ^ 2 + 1 / (h : ℂ) ^ 4)) := by
  intro hall
  have h1 := hall 1 zero_lt_one 1 (by simp)
  have hL_val : -2 * Complex.I * (1 : ℂ) - ((1 : ℝ) : ℂ) ^ 2 * (1 : ℂ) ^ 2 =
      -1 - 2 * Complex.I := by
    push_cast; ring
  have hR_val : ((1 : ℂ) + Complex.I / ((1 : ℝ) : ℂ) ^ 2) ^ 2 + 1 / ((1 : ℝ) : ℂ) ^ 4 =
      1 + 2 * Complex.I := by
    push_cast
    linear_combination Complex.I_sq
  rw [hL_val, hR_val, Complex.ofReal_one, mul_one] at h1
  have hL_im : (Complex.sqrt (-1 - 2 * Complex.I)).im < 0 := by
    rw [Complex.sqrt_eq_real_add_ite]
    have him : (-1 - 2 * Complex.I).im = -2 := by simp
    have hre : (-1 - 2 * Complex.I).re = -1 := by simp
    have hnot : ¬ (0 : ℝ) ≤ -2 := by norm_num
    rw [him, hre, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    simp only [Nat.ofNat_nonneg, Real.sqrt_div', Complex.ofReal_div, sub_neg_eq_add, neg_mul,
      one_mul, Complex.add_im, Complex.div_ofReal_im, Complex.ofReal_im, zero_div, Complex.neg_im,
      Complex.mul_im, Complex.div_ofReal_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Left.neg_neg_iff, Real.sqrt_pos, Nat.ofNat_pos,
      div_pos_iff_of_pos_right, gt_iff_lt]
    have hnorm : 1 < ‖(-1 - 2 * Complex.I : ℂ)‖ := by
      have hsq : (1 : ℝ) < ‖(-1 - 2 * Complex.I : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        norm_num
      nlinarith [norm_nonneg (-1 - 2 * Complex.I : ℂ)]
    have hpos : 0 < Real.sqrt ((‖(-1 - 2 * Complex.I : ℂ)‖ - -1) / 2) :=
      Real.sqrt_pos.mpr (by linarith)
    linarith
  have hR_im : 0 < (Complex.I * Complex.sqrt (1 + 2 * Complex.I)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.sqrt_eq_real_add_ite]
    have hre : (1 + 2 * Complex.I).re = 1 := by simp
    have him : (1 + 2 * Complex.I).im = 2 := by simp
    rw [hre, him, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 2) h)]
    simp only [Nat.ofNat_nonneg, Real.sqrt_div', Complex.ofReal_div, one_mul, Complex.add_re,
      Complex.div_ofReal_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.div_ofReal_im, Complex.ofReal_im, zero_div, Complex.I_im, mul_one, sub_self,
      add_zero, Real.sqrt_pos, Nat.ofNat_pos, div_pos_iff_of_pos_right, gt_iff_lt]
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have him_eq := congrArg Complex.im h1
  linarith

/-- **Erratum #2 disproof (literal Laplace-shift identity, `paper.tex:278`)**:
on the principal branch `Complex.sqrt`, the identity
$\sqrt{-2\mathrm{i} s - h^2 s^2} = \mathrm{i} h s - \frac{1}{h}
+ \frac{\mathrm{i}}{h}\,\mathcal{L}[K_h](s)$
fails for $h > 0$ and $\mathrm{Re}(s) > 0$ (witnessed at $h = 1, s = 1$), since the RHS equals
$\mathrm{i} h \sqrt{(s + \mathrm{i}/h^2)^2 + 1/h^4}$ via `exteriorDtNSymbol_eq_laplace_tbcKernel`
and `complex_I_mul_sqrt_two_mul_I_mul_add_sq`, contradicting `not_sqrt_neg_eq_i_mul_sqrt_shift`. -/
theorem not_sqrt_neg_eq_laplace_shift :
    ¬ (∀ (h : ℝ), 0 < h → ∀ (s : ℂ), 0 < s.re →
      Complex.sqrt (-2 * Complex.I * s - (h : ℂ) ^ 2 * s ^ 2) =
        Complex.I * (h : ℂ) * s - 1 / (h : ℂ) +
          (Complex.I / (h : ℂ)) * LaplaceTransform.complexLaplace (tbcKernel h) s) := by
  intro hall
  refine not_sqrt_neg_eq_i_mul_sqrt_shift fun h hh s hs ↦ ?_
  have h1 := hall h hh s hs
  have h2 := exteriorDtNSymbol_eq_laplace_tbcKernel hh hs
  have h3 := exteriorDtNSymbol_eq hh.ne' s
  have h4 := complex_I_mul_sqrt_two_mul_I_mul_add_sq hh s
  linear_combination h1 - h2 + h3 + h4

end Papers.arxiv_2608_05338

end
