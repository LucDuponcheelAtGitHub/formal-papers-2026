module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Pazarci, Nadir Ghazanfari, Ilmar
   Gahramanov, "Generalized Hamiltonian formalism for spatially nonlocal nonlinear differential
   equations", arXiv:2609.22066 (v1), https://arxiv.org/abs/2609.22066. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2609_22066.JetSpaces
public import Papers.arxiv_2609_22066.NonlocalCalculus
public import Papers.arxiv_2609_22066.FunctionalDerivative
public import Papers.arxiv_2609_22066.HamiltonianFormalism
public import Papers.arxiv_2609_22066.DiracBergmann
public import Papers.arxiv_2609_22066.ExactSolitons
public import Papers.arxiv_2609_22066.AblowitzMusslimani

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex Ablowitz–Musslimani Hamilton Equations and Integrals of Motion

Formalizes Section 3 (lines 337–384) of Pazarci, Ghazanfari, and Gahramanov (`arXiv:2609.22066v1`)
under standard Lean axioms: the complex AM Hamiltonian, the complex conjugate-Wirtinger Hamilton
equation `i q_t = δH_AM / δq^*(-x)`, the three integrals of motion `I_1, I_2, I_3`
(Eqs. (54)–(56), lines 359–367), parity antisymmetry and vanishing of their imaginary parts,
Poisson involution `{I_i, H_AM} ≈ 0`, and the symmetrization identity
`H_AM = 1/2 (I_3 + I_3|_{x ↦ -x})`.

## Main declarations

* `Papers.arxiv_2609_22066.amReducedHamComplex_eq_ofReal`,
  `Papers.arxiv_2609_22066.conjWirtingerGenFuncDeriv_amReducedHamComplex`,
  `Papers.arxiv_2609_22066.amComplexPDE_eq_zero_iff_complex_hamilton`,
  `Papers.arxiv_2609_22066.sechSoliton_am_complex_hamilton`: complex AM Hamiltonian equivalence,
  Wirtinger generalized functional derivative, complex Hamilton equation, and `sechSoliton`
  verification.
* `Papers.arxiv_2609_22066.amIntegral1Complex`, `Papers.arxiv_2609_22066.amIntegral1Real`,
  `Papers.arxiv_2609_22066.amIntegral1Imag`, `Papers.arxiv_2609_22066.amIntegral2Complex`,
  `Papers.arxiv_2609_22066.amIntegral2Real`, `Papers.arxiv_2609_22066.amIntegral2Imag`,
  `Papers.arxiv_2609_22066.amIntegral3Complex`, `Papers.arxiv_2609_22066.amIntegral3Real`,
  `Papers.arxiv_2609_22066.amIntegral3Imag`: complex densities and real/imaginary parity
  decompositions of the three integrals of motion, with vanishing imaginary integrals and functional
  derivatives.
* `Papers.arxiv_2609_22066.phiJetProjCLM`, `Papers.arxiv_2609_22066.liftPhiDensity`,
  `Papers.arxiv_2609_22066.genPoissonBracket_amIntegral1Real_amHamWithMomenta`,
  `Papers.arxiv_2609_22066.genPoissonBracket_amIntegral2Real_amHamWithMomenta`,
  `Papers.arxiv_2609_22066.genPoissonBracket_amIntegral3Real_amHamWithMomenta`: phase-space lift
  and involution `{I_i, H_AM} = 0` (`WeakEq amConstraints`) for Schwartz fields.
* `Papers.arxiv_2609_22066.half_amIntegral3Complex_add_refl`,
  `Papers.arxiv_2609_22066.integral_amReducedHamComplex_eq_half_sum_refl_of_schwartz`:
  pointwise and integrated symmetrization `H_AM = 1/2 (I_3 + I_3|_{x ↦ -x})`.

## Source correspondence

Section 3 (lines 337–384) of
`article_arxiv.tex` (`arXiv:2609.22066v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff SchwartzMap

namespace Papers.arxiv_2609_22066

/-! ### 1. Schwartz Helpers and Complex AM Wirtinger Hamilton Equation -/

private def amCompS (φ : 𝓢(ℝ, Fin 2 → ℝ)) (α : Fin 2) : 𝓢(ℝ, ℝ) :=
  φ.postcompCLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) α)

private def amReflS (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) f

private def amMulS (f g : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (⇑f) g

private def amComplexRealS (q : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℝ) := q.postcompCLM Complex.reCLM
private def amComplexImagS (q : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℝ) := q.postcompCLM Complex.imCLM

private lemma amCompS_apply (φ : 𝓢(ℝ, Fin 2 → ℝ)) (α : Fin 2) (x : ℝ) :
    amCompS φ α x = φ x α := rfl

private lemma amReflS_apply (f : 𝓢(ℝ, ℝ)) (x : ℝ) : amReflS f x = f (-x) := by
  simp only [amReflS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_neg, Pi.neg_apply, id_eq]

private lemma amMulS_apply (f g : 𝓢(ℝ, ℝ)) (x : ℝ) : amMulS f g x = f x * g x := by
  simp only [amMulS, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]

private lemma amComplexRealS_apply (q : 𝓢(ℝ, ℂ)) (x : ℝ) : amComplexRealS q x = (q x).re := rfl
private lemma amComplexImagS_apply (q : 𝓢(ℝ, ℂ)) (x : ℝ) : amComplexImagS q x = (q x).im := rfl

private lemma am_integrable_mul_deriv (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ f x * deriv g x) := by
  have heq : (fun x : ℝ ↦ f x * deriv g x) = ⇑f * ⇑(SchwartzMap.derivCLM ℝ ℝ g) := by
    ext x; simp [SchwartzMap.derivCLM_apply]
  rw [heq]; exact (f.memLp 2).integrable_mul ((SchwartzMap.derivCLM ℝ ℝ g).memLp 2)

private lemma am_integrable_deriv_mul (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ deriv f x * g x) := by
  have heq : (fun x : ℝ ↦ deriv f x * g x) = ⇑(SchwartzMap.derivCLM ℝ ℝ f) * ⇑g := by
    ext x; simp [SchwartzMap.derivCLM_apply]
  rw [heq]; exact ((SchwartzMap.derivCLM ℝ ℝ f).memLp 2).integrable_mul (g.memLp 2)

private lemma am_integrable_mul_refl (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ f x * g (-x)) := by
  have heq : (fun x : ℝ ↦ f x * g (-x)) = ⇑f * ⇑(amReflS g) := by
    ext x; simp [amReflS_apply]
  rw [heq]; exact (f.memLp 2).integrable_mul ((amReflS g).memLp 2)

private lemma am_integrable_refl_mul (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ f (-x) * g x) := by
  have heq : (fun x : ℝ ↦ f (-x) * g x) = ⇑(amReflS f) * ⇑g := by
    ext x; simp [amReflS_apply]
  rw [heq]; exact ((amReflS f).memLp 2).integrable_mul (g.memLp 2)

private lemma am_integrable_refl_deriv (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ f (-x) * deriv g x) := by
  have heq : (fun x : ℝ ↦ f (-x) * deriv g x) =
      ⇑(amReflS f) * ⇑(SchwartzMap.derivCLM ℝ ℝ g) := by
    ext x; simp [amReflS_apply, SchwartzMap.derivCLM_apply]
  rw [heq]; exact ((amReflS f).memLp 2).integrable_mul ((SchwartzMap.derivCLM ℝ ℝ g).memLp 2)

private lemma am_integrable_deriv_refl_mul (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ deriv f (-x) * g x) := by
  have heq : (fun x : ℝ ↦ deriv f (-x) * g x) =
      ⇑(amReflS (SchwartzMap.derivCLM ℝ ℝ f)) * ⇑g := by
    ext x; simp [amReflS_apply, SchwartzMap.derivCLM_apply]
  rw [heq]
  exact ((amReflS (SchwartzMap.derivCLM ℝ ℝ f)).memLp 2).integrable_mul (g.memLp 2)

private lemma am_schwartz_quartic_int (a b c d : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ a x * b x * c x * d x) := by
  have heq : (fun x : ℝ ↦ a x * b x * c x * d x) =
      ⇑(amMulS a (amMulS b (amMulS c d))) := by
    ext x; simp only [amMulS_apply]; ring
  rw [heq]; exact (amMulS a (amMulS b (amMulS c d))).integrable

private lemma am_integral_deriv_mul_eq_zero (f g : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ, deriv (fun y ↦ f y * g y) x = 0 := by
  have hpt : (fun x : ℝ ↦ deriv (fun y ↦ f y * g y) x) =
      fun x ↦ deriv f x * g x + f x * deriv g x := funext fun x ↦
    ((f.differentiableAt (x := x)).hasDerivAt.mul
      (g.differentiableAt (x := x)).hasDerivAt).deriv
  rw [hpt, integral_add (am_integrable_deriv_mul f g) (am_integrable_mul_deriv f g),
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f g]
  ring

private lemma am_integral_refl_deriv_eq (f g : 𝓢(ℝ, ℝ)) :
    (∫ x : ℝ, f (-x) * deriv g x) = ∫ x : ℝ, deriv f (-x) * g x := by
  have hdr : deriv (fun y ↦ (amReflS f) y) = fun y ↦ -deriv f (-y) := funext fun y ↦ by
    have heq : (fun z : ℝ ↦ amReflS f z) = fun z ↦ f (-z) := funext (amReflS_apply f)
    rw [heq]
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ((f.differentiableAt (x := -y)).hasDerivAt.comp y (hasDerivAt_id y).neg).deriv
  have hibp := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (amReflS f) g
  simp only [amReflS_apply] at hibp
  rw [hdr] at hibp
  rw [hibp, show (fun x : ℝ ↦ -deriv f (-x) * g x) = fun x ↦ -(deriv f (-x) * g x) from
    funext fun x ↦ by ring, integral_neg, neg_neg]

private lemma am_integral_deriv_refl_symm_eq (f g : 𝓢(ℝ, ℝ)) :
    (∫ x : ℝ, f (-x) * deriv g x) = ∫ x : ℝ, g (-x) * deriv f x := by
  rw [am_integral_refl_deriv_eq f g, ← integral_mul_comp_neg_eq (deriv f) g]
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

private lemma am_integral_deriv_schwartz_add_eq_zero (f₁ g₁ f₂ g₂ : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ, deriv (fun y ↦ f₁ y * g₁ y + f₂ y * g₂ y) x = 0 := by
  have hi : ∀ f g : 𝓢(ℝ, ℝ), Integrable (fun x : ℝ ↦ deriv (fun y ↦ f y * g y) x) :=
    fun f g ↦ by
      rw [show (fun x ↦ deriv (fun y ↦ f y * g y) x) = fun x ↦ deriv f x * g x + f x * deriv g x
        from funext fun x ↦ ((f.differentiableAt (x := x)).hasDerivAt.mul
          (g.differentiableAt (x := x)).hasDerivAt).deriv]
      exact (am_integrable_deriv_mul f g).add (am_integrable_mul_deriv f g)
  have hsum : (fun x : ℝ ↦ deriv (fun y ↦ f₁ y * g₁ y + f₂ y * g₂ y) x) =
      fun x ↦ deriv (fun y ↦ f₁ y * g₁ y) x + deriv (fun y ↦ f₂ y * g₂ y) x := funext fun x ↦
    deriv_fun_add ((f₁.differentiableAt (x := x)).mul (g₁.differentiableAt (x := x)))
      ((f₂.differentiableAt (x := x)).mul (g₂.differentiableAt (x := x)))
  rw [hsum, integral_add (hi f₁ g₁) (hi f₂ g₂),
    am_integral_deriv_mul_eq_zero f₁ g₁, am_integral_deriv_mul_eq_zero f₂ g₂, add_zero]

private lemma iter2_complex_re_im {q : ℝ → ℂ} (hq : ContDiff ℝ 2 q) (x : ℝ) :
    (iteratedDeriv 2 q x).re = iteratedDeriv 2 (fun y ↦ (q y).re) x ∧
      (iteratedDeriv 2 q x).im = iteratedDeriv 2 (fun y ↦ (q y).im) x := by
  have h1 := fun y ↦ ((hq.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
  have hr : deriv (fun y ↦ (q y).re) = fun y ↦ (deriv q y).re := funext fun y ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (h1 y)).deriv
  have hi : deriv (fun y ↦ (q y).im) = fun y ↦ (deriv q y).im := funext fun y ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (h1 y)).deriv
  have hd2 : DifferentiableAt ℝ (deriv q) x := by
    have hq2 : ContDiff ℝ (1 + 1) q := by simpa [one_add_one_eq_two] using hq
    exact (contDiff_succ_iff_deriv.mp hq2).2.2.differentiable one_ne_zero x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_succ', iteratedDeriv_one, hr]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd2.hasDerivAt).deriv.symm
  · rw [iteratedDeriv_succ', iteratedDeriv_one, hi]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd2.hasDerivAt).deriv.symm

/-- Real-pair flattening compatibility for `amReducedHamComplex`
(Eq. (49), line 344). -/
theorem amReducedHamComplex_eq_ofReal (σ : ℝ) (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    amReducedHamComplex σ p = (amReducedHamReal σ (complexJetPairToRealCLM 1 p) : ℂ) := by
  rw [amReducedHamComplex_def, amReducedHamReal_def,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      complexJetPairToRealCLM_fst, complexJetPairToRealCLM_snd, complexJetToRealCLM_apply,
      ↓reduceIte, h10, sq]
  all_goals ring

@[simp] theorem amReducedHamComplex_im_eq_zero (σ : ℝ)
    (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) : (amReducedHamComplex σ p).im = 0 := by
  rw [amReducedHamComplex_eq_ofReal, Complex.ofReal_im]

/-- Integrated equality between complex and real reduced AM Hamiltonians for `C¹` fields. -/
theorem integral_amReducedHamComplex_eq_ofReal (σ : ℝ) {q : ℝ → ℂ} (hq : ContDiff ℝ 1 q) :
    (∫ x : ℝ, amReducedHamComplex σ (complexSpatialJetPair 1 q x)) =
      Complex.ofReal
        (∫ x : ℝ, amReducedHamReal σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) := by
  simp_rw [amReducedHamComplex_eq_ofReal,
    complexJetPairToRealCLM_complexSpatialJetPair (n := 1) hq]
  exact integral_ofReal

/-- Complex conjugate-Wirtinger generalized functional derivative `δH_AM / δq^*(x)`. -/
theorem conjWirtingerGenFuncDeriv_amReducedHamComplex (σ : ℝ) {q : ℝ → ℂ}
    (hq : ContDiff ℝ 2 q) (x : ℝ) :
    conjWirtingerGenFuncDeriv (amReducedHamComplex σ) q x =
      iteratedDeriv 2 q (-x) - 2 * (σ : ℂ) * q (-x) ^ 2 * star (q x) := by
  have hφ : ContDiff ℝ 2 (complexFieldToRealPair q) := contDiff_complexFieldToRealPair hq
  have hbridge := conjWirtingerGenFuncDeriv_eq_ofReal_genFuncDeriv
    (amReducedHamComplex_eq_ofReal σ)
    ((contDiff_amReducedHamReal σ).of_le (WithTop.coe_le_coe.mpr le_top)) hq x
  have hg := genFuncDeriv_amReducedHamReal σ hφ x
  have hdx := iter2_complex_re_im hq (-x)
  rw [hbridge, hg.1, hg.2,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; rfl]
  simp only [complexFieldToRealPair_zero, complexFieldToRealPair_one, spatialIterDeriv_def,
    ← hdx.1, ← hdx.2]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im, sq]
  all_goals ring

/-- Complex conjugate-Wirtinger generalized functional derivative at the reflected point
`δH_AM / δq^*(-x)` (Eq. (50), line 348). -/
theorem conjWirtingerGenFuncDeriv_amReducedHamComplex_neg (σ : ℝ) {q : ℝ → ℂ}
    (hq : ContDiff ℝ 2 q) (x : ℝ) :
    conjWirtingerGenFuncDeriv (amReducedHamComplex σ) q (-x) =
      iteratedDeriv 2 q x - 2 * (σ : ℂ) * q x ^ 2 * star (q (-x)) := by
  simpa only [neg_neg] using conjWirtingerGenFuncDeriv_amReducedHamComplex σ hq (-x)

/-- Exact identity `amComplexPDE σ q x t = i q_t - δH_AM / δq^*(-x)`. -/
theorem amComplexPDE_eq_sub_conjWirtinger (σ : ℝ) {q : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 2 (fun y ↦ q y t)) :
    amComplexPDE σ q x t = Complex.I * deriv (fun s ↦ q x s) t -
      conjWirtingerGenFuncDeriv (amReducedHamComplex σ) (fun y ↦ q y t) (-x) := by
  rw [amComplexPDE_def, conjWirtingerGenFuncDeriv_amReducedHamComplex_neg σ hx x]; ring

/-- Equivalence of the AM equation `amComplexPDE σ q x t = 0` with the complex Hamilton equation
`i q_t = δH_AM / δq^*(-x)` (Eq. (50), line 348). -/
theorem amComplexPDE_eq_zero_iff_complex_hamilton (σ : ℝ) {q : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 2 (fun y ↦ q y t)) :
    amComplexPDE σ q x t = 0 ↔
      Complex.I * deriv (fun s ↦ q x s) t =
        conjWirtingerGenFuncDeriv (amReducedHamComplex σ) (fun y ↦ q y t) (-x) := by
  rw [amComplexPDE_eq_sub_conjWirtinger σ hx, sub_eq_zero]

/-- Exact focusing soliton `sechSoliton` satisfies the complex Wirtinger Hamilton equation
`i q_t = δH_AM / δq^*(-x)` for `σ = -1`. -/
theorem sechSoliton_am_complex_hamilton (x t : ℝ) :
    Complex.I * deriv (fun s ↦ sechSoliton x s) t =
      conjWirtingerGenFuncDeriv (amReducedHamComplex (-1)) (fun y ↦ sechSoliton y t) (-x) := by
  have hqx : ContDiff ℝ 2 (fun y ↦ sechSoliton y t) := by
    rw [show (fun y : ℝ ↦ sechSoliton y t) =
      fun y : ℝ ↦ (sech y : ℂ) * Complex.exp (-Complex.I * t) from
        funext fun y ↦ sechSoliton_def y t]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_sech).mul contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact (amComplexPDE_eq_zero_iff_complex_hamilton (-1) hqx).mp (sechSoliton_amComplexPDE x t)

/-- Integrability of `amReducedHamReal` on Schwartz spatial fields `φ : 𝓢(ℝ, Fin 2 → ℝ)`. -/
theorem integrable_amReducedHamReal_of_schwartz (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) :
    Integrable (fun x : ℝ ↦ amReducedHamReal σ (spatialJetPair 2 1 φ x)) := by
  let f₀ := amCompS φ 0; let f₁ := amCompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  let r₀ := amReflS f₀; let r₁ := amReflS f₁
  have hfun_comp : ∀ α : Fin 2, ⇑(amCompS φ α) = fun z : ℝ ↦ φ z α :=
    fun α ↦ funext (amCompS_apply φ α)
  have hfun : (fun x : ℝ ↦ amReducedHamReal σ (spatialJetPair 2 1 φ x)) = fun x ↦
      d₀ x * d₀ (-x) + d₁ x * d₁ (-x) - σ * (
        f₀ x * f₀ x * r₀ x * r₀ x - f₀ x * f₀ x * r₁ x * r₁ x -
        f₁ x * f₁ x * r₀ x * r₀ x + f₁ x * f₁ x * r₁ x * r₁ x +
        4 * (f₀ x * f₁ x * r₀ x * r₁ x)) := by
    ext x
    simp only [amReducedHamReal_def, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      Fin.val_zero, Fin.val_one, spatialIterDeriv_zero, spatialIterDeriv_one, f₀, f₁, d₀, d₁, r₀,
      r₁, amCompS_apply, amReflS_apply, SchwartzMap.derivCLM_apply, hfun_comp 0, hfun_comp 1]
    ring
  rw [hfun]
  have hk : Integrable (fun x : ℝ ↦ d₀ x * d₀ (-x) + d₁ x * d₁ (-x)) :=
    (am_integrable_mul_refl d₀ d₀).add (am_integrable_mul_refl d₁ d₁)
  have hq : Integrable (fun x : ℝ ↦
      f₀ x * f₀ x * r₀ x * r₀ x - f₀ x * f₀ x * r₁ x * r₁ x -
      f₁ x * f₁ x * r₀ x * r₀ x + f₁ x * f₁ x * r₁ x * r₁ x +
      4 * (f₀ x * f₁ x * r₀ x * r₁ x)) :=
    ((((am_schwartz_quartic_int f₀ f₀ r₀ r₀).sub (am_schwartz_quartic_int f₀ f₀ r₁ r₁)).sub
      (am_schwartz_quartic_int f₁ f₁ r₀ r₀)).add (am_schwartz_quartic_int f₁ f₁ r₁ r₁)).add
      ((am_schwartz_quartic_int f₀ f₁ r₀ r₁).const_mul 4)
  exact hk.sub (hq.const_mul σ)

/-- Equality of integrated `amHamWithMomenta` and `amReducedHamReal` on the AM constraint surface
for Schwartz spatial fields. -/
theorem integral_amHamWithMomenta_eq_amReducedHamReal (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ))
    {π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface amConstraints φ π) :
    (∫ x : ℝ, amHamWithMomenta σ (spatialJetPair (2 + 2) 2 (packPhase φ π) x)) =
      ∫ x : ℝ, amReducedHamReal σ (spatialJetPair 2 1 φ x) := by
  let f₀ := amCompS φ 0; let f₁ := amCompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  let r₀ := amReflS f₀; let r₁ := amReflS f₁
  have hfun_comp : ∀ α : Fin 2, (fun z : ℝ ↦ φ z α) = ⇑(amCompS φ α) :=
    fun α ↦ funext fun z ↦ (amCompS_apply φ α z).symm
  have hprod_eq : (fun y : ℝ ↦ deriv (fun z ↦ φ z 0) y * φ (-y) 0 +
        deriv (fun z ↦ φ z 1) y * φ (-y) 1) = fun y ↦ d₀ y * r₀ y + d₁ y * r₁ y := by
    ext y
    simp only [d₀, d₁, r₀, r₁, f₀, f₁, amReflS_apply, SchwartzMap.derivCLM_apply, ← hfun_comp 0,
      ← hfun_comp 1]
  have hpt : (fun x : ℝ ↦ deriv (fun y ↦ d₀ y * r₀ y + d₁ y * r₁ y) x) =
      fun x ↦ deriv (fun y ↦ d₀ y * r₀ y) x + deriv (fun y ↦ d₁ y * r₁ y) x := funext fun x ↦
    deriv_fun_add ((d₀.differentiableAt (x := x)).mul (r₀.differentiableAt (x := x)))
      ((d₁.differentiableAt (x := x)).mul (r₁.differentiableAt (x := x)))
  have hi0 : Integrable (fun x : ℝ ↦ deriv (fun y ↦ d₀ y * r₀ y) x) := by
    rw [show (fun x ↦ deriv (fun y ↦ d₀ y * r₀ y) x) = fun x ↦
        deriv d₀ x * r₀ x + d₀ x * deriv r₀ x from funext fun x ↦
        ((d₀.differentiableAt (x := x)).hasDerivAt.mul
          (r₀.differentiableAt (x := x)).hasDerivAt).deriv]
    exact (am_integrable_deriv_mul d₀ r₀).add (am_integrable_mul_deriv d₀ r₀)
  have hi1 : Integrable (fun x : ℝ ↦ deriv (fun y ↦ d₁ y * r₁ y) x) := by
    rw [show (fun x ↦ deriv (fun y ↦ d₁ y * r₁ y) x) = fun x ↦
        deriv d₁ x * r₁ x + d₁ x * deriv r₁ x from funext fun x ↦
        ((d₁.differentiableAt (x := x)).hasDerivAt.mul
          (r₁.differentiableAt (x := x)).hasDerivAt).deriv]
    exact (am_integrable_deriv_mul d₁ r₁).add (am_integrable_mul_deriv d₁ r₁)
  have hb_int : Integrable (fun x : ℝ ↦ deriv (fun y ↦ d₀ y * r₀ y + d₁ y * r₁ y) x) := by
    rw [hpt]; exact hi0.add hi1
  have hb_zero : ∫ x : ℝ, deriv (fun y ↦ d₀ y * r₀ y + d₁ y * r₁ y) x = 0 := by
    rw [hpt, integral_add hi0 hi1, am_integral_deriv_mul_eq_zero d₀ r₀,
      am_integral_deriv_mul_eq_zero d₁ r₁, add_zero]
  have hsub : (fun x : ℝ ↦ amHamWithMomenta σ (spatialJetPair (2 + 2) 2 (packPhase φ π) x)) =
      fun x ↦ amReducedHamReal σ (spatialJetPair 2 1 φ x) +
        deriv (fun y ↦ d₀ y * r₀ y + d₁ y * r₁ y) x := funext fun x ↦ by
    rw [← hprod_eq]
    linarith [amReducedHamReal_sub_amHamWithMomenta σ (φ.smooth 2) hc x]
  rw [hsub, integral_add (integrable_amReducedHamReal_of_schwartz σ φ) hb_int, hb_zero, add_zero]

/-- On the AM constraint surface, integrated `amTotalHamWithMultipliers` coincides with the
integrated reduced Hamiltonian `amReducedHamReal`. -/
theorem integral_amTotalHamWithMultipliers_eq_amReducedHamReal (σ : ℝ) (lam1 lam2 : ℝ → ℝ)
    (φ : ℝ → Fin 2 → ℝ) {π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface amConstraints φ π) :
    (∫ x : ℝ, amTotalHamWithMultipliers σ lam1 lam2 x
        (spatialJetPair (2 + 2) 1 (packPhase φ π) x)) =
      ∫ x : ℝ, amReducedHamReal σ (spatialJetPair 2 1 φ x) := by
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [amTotalHamWithMultipliers_def, smearConstraintDensity_def, smearConstraintDensity_def,
    (onConstraintSurface_def amConstraints φ π).mp hc 0 x,
    (onConstraintSurface_def amConstraints φ π).mp hc 1 x, mul_zero, mul_zero, add_zero, add_zero]
  simp only [amBaseHamDensity_def, amReducedHamReal_def, spatialJetPair_fst, spatialJetPair_snd,
    spatialJet_apply, spatialIterDeriv_packPhase_castAdd]

/-! ### 2. Three Integrals of Motion `I₁, I₂, I₃`, Parity Antisymmetry, and Symmetrization -/

/-- Complex integrand density of the first integral of motion `I₁ = ∫ q q^*(-x) dx`. -/
def amIntegral1Complex (p : ComplexSpatialJet 0 × ComplexSpatialJet 0) : ℂ :=
  p.1 0 * star (p.2 0)
theorem amIntegral1Complex_def (p : ComplexSpatialJet 0 × ComplexSpatialJet 0) :
    amIntegral1Complex p = p.1 0 * star (p.2 0) := (rfl)

/-- Real part density of `I₁`: `φ φ(-x) + ψ ψ(-x)`. -/
def amIntegral1Real (p : SpatialJet 2 0 × SpatialJet 2 0) : ℝ :=
  p.1 0 0 * p.2 0 0 + p.1 1 0 * p.2 1 0
theorem amIntegral1Real_def (p : SpatialJet 2 0 × SpatialJet 2 0) :
    amIntegral1Real p = p.1 0 0 * p.2 0 0 + p.1 1 0 * p.2 1 0 := (rfl)
theorem contDiff_amIntegral1Real : ContDiff ℝ ∞ amIntegral1Real := by
  change ContDiff ℝ ∞ (fun p ↦ amIntegral1Real p); simp only [amIntegral1Real_def]; fun_prop

/-- Imaginary part density of `I₁`: `ψ φ(-x) - φ ψ(-x)`. -/
def amIntegral1Imag (p : SpatialJet 2 0 × SpatialJet 2 0) : ℝ :=
  p.1 1 0 * p.2 0 0 - p.1 0 0 * p.2 1 0
theorem amIntegral1Imag_def (p : SpatialJet 2 0 × SpatialJet 2 0) :
    amIntegral1Imag p = p.1 1 0 * p.2 0 0 - p.1 0 0 * p.2 1 0 := (rfl)

/-- Real-imaginary decomposition of `amIntegral1Complex`. -/
theorem amIntegral1Complex_eq (p : ComplexSpatialJet 0 × ComplexSpatialJet 0) :
    amIntegral1Complex p =
      (amIntegral1Real (complexJetPairToRealCLM 0 p) : ℂ) +
        Complex.I * (amIntegral1Imag (complexJetPairToRealCLM 0 p) : ℂ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [amIntegral1Complex_def, amIntegral1Real_def, amIntegral1Imag_def]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, complexJetPairToRealCLM_fst, complexJetPairToRealCLM_snd,
      complexJetToRealCLM_apply, ↓reduceIte, h10]
  all_goals ring

theorem amIntegral1Imag_parity_antisymm (p₁ p₂ : SpatialJet 2 0) :
    amIntegral1Imag (p₂, p₁) = -amIntegral1Imag (p₁, p₂) := by
  simp only [amIntegral1Imag_def]; ring

/-- Vanishing of the integral and functional derivative of `Im(I₁)` (line 373). -/
theorem integral_amIntegral1Imag_eq_zero (φ : ℝ → Fin 2 → ℝ) :
    ∫ x : ℝ, amIntegral1Imag (spatialJetPair 2 0 φ x) = 0 :=
  integral_eq_zero_of_parity_antisymm amIntegral1Imag_parity_antisymm φ

theorem genFuncDeriv_amIntegral1Imag_eq_zero (φ : ℝ → Fin 2 → ℝ) (x : ℝ) (α : Fin 2) :
    genFuncDeriv amIntegral1Imag φ x α = 0 :=
  genFuncDeriv_eq_zero_of_parity_antisymm amIntegral1Imag_parity_antisymm φ x α

/-- Reduction of the complex integral `I₁` to its real part integral under integrability. -/
theorem integral_amIntegral1Complex_eq_ofReal {q : ℝ → ℂ} (hq : Continuous q)
    (hint_re : Integrable (fun x : ℝ ↦
      amIntegral1Real (spatialJetPair 2 0 (complexFieldToRealPair q) x)))
    (hint_im : Integrable (fun x : ℝ ↦
      amIntegral1Imag (spatialJetPair 2 0 (complexFieldToRealPair q) x))) :
    (∫ x : ℝ, amIntegral1Complex (complexSpatialJetPair 0 q x)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral1Real (spatialJetPair 2 0 (complexFieldToRealPair q) x)) := by
  have hcd : ContDiff ℝ (0 : ℕ) q := contDiff_zero.mpr hq
  simp_rw [amIntegral1Complex_eq, complexJetPairToRealCLM_complexSpatialJetPair (n := 0) hcd]
  have hre_c : Integrable (fun x : ℝ ↦
      (amIntegral1Real (spatialJetPair 2 0 (complexFieldToRealPair q) x) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_re
  have him_c : Integrable (fun x : ℝ ↦
      Complex.I * (amIntegral1Imag (spatialJetPair 2 0 (complexFieldToRealPair q) x) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I
  have hre_eq : (∫ x : ℝ,
        (amIntegral1Real (spatialJetPair 2 0 (complexFieldToRealPair q) x) : ℂ)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral1Real (spatialJetPair 2 0 (complexFieldToRealPair q) x)) :=
    integral_ofReal
  have him_eq : (∫ x : ℝ,
        (amIntegral1Imag (spatialJetPair 2 0 (complexFieldToRealPair q) x) : ℂ)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral1Imag (spatialJetPair 2 0 (complexFieldToRealPair q) x)) :=
    integral_ofReal
  rw [integral_add hre_c him_c, integral_const_mul, hre_eq, him_eq,
    integral_amIntegral1Imag_eq_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- Unconditional reduction of `I₁` to its real part integral for Schwartz complex fields. -/
theorem integral_amIntegral1Complex_schwartz_eq_ofReal (q : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, amIntegral1Complex (complexSpatialJetPair 0 q x)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral1Real (spatialJetPair 2 0 (complexFieldToRealPair q) x)) := by
  let f₀ := amComplexRealS q; let f₁ := amComplexImagS q
  have hre : (fun x : ℝ ↦ amIntegral1Real (spatialJetPair 2 0 (complexFieldToRealPair q) x)) =
      fun x ↦ f₀ x * f₀ (-x) + f₁ x * f₁ (-x) := funext fun x ↦ by
    simp [amIntegral1Real_def, complexFieldToRealPair_zero, complexFieldToRealPair_one, f₀, f₁,
      amComplexRealS_apply, amComplexImagS_apply]
  have him : (fun x : ℝ ↦ amIntegral1Imag (spatialJetPair 2 0 (complexFieldToRealPair q) x)) =
      fun x ↦ f₁ x * f₀ (-x) - f₀ x * f₁ (-x) := funext fun x ↦ by
    simp [amIntegral1Imag_def, complexFieldToRealPair_zero, complexFieldToRealPair_one, f₀, f₁,
      amComplexRealS_apply, amComplexImagS_apply]
  exact integral_amIntegral1Complex_eq_ofReal q.continuous
    (by rw [hre]; exact (am_integrable_mul_refl f₀ f₀).add (am_integrable_mul_refl f₁ f₁))
    (by rw [him]; exact (am_integrable_mul_refl f₁ f₀).sub (am_integrable_mul_refl f₀ f₁))

/-- Complex integrand density of the second integral of motion
`I₂ = ∫ [q_x q^*(-x) + q q_x^*(-x)] dx`. -/
def amIntegral2Complex (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) : ℂ :=
  p.1 1 * star (p.2 0) + p.1 0 * star (p.2 1)
theorem amIntegral2Complex_def (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    amIntegral2Complex p = p.1 1 * star (p.2 0) + p.1 0 * star (p.2 1) := (rfl)

/-- Real part density of `I₂`. -/
def amIntegral2Real (p : SpatialJet 2 1 × SpatialJet 2 1) : ℝ :=
  p.1 0 1 * p.2 0 0 + p.1 0 0 * p.2 0 1 + p.1 1 1 * p.2 1 0 + p.1 1 0 * p.2 1 1
theorem amIntegral2Real_def (p : SpatialJet 2 1 × SpatialJet 2 1) :
    amIntegral2Real p =
      p.1 0 1 * p.2 0 0 + p.1 0 0 * p.2 0 1 + p.1 1 1 * p.2 1 0 + p.1 1 0 * p.2 1 1 := (rfl)
theorem contDiff_amIntegral2Real : ContDiff ℝ ∞ amIntegral2Real := by
  change ContDiff ℝ ∞ (fun p ↦ amIntegral2Real p); simp only [amIntegral2Real_def]; fun_prop

/-- Imaginary part density of `I₂`. -/
def amIntegral2Imag (p : SpatialJet 2 1 × SpatialJet 2 1) : ℝ :=
  p.1 1 1 * p.2 0 0 + p.1 1 0 * p.2 0 1 - p.1 0 1 * p.2 1 0 - p.1 0 0 * p.2 1 1
theorem amIntegral2Imag_def (p : SpatialJet 2 1 × SpatialJet 2 1) :
    amIntegral2Imag p =
      p.1 1 1 * p.2 0 0 + p.1 1 0 * p.2 0 1 - p.1 0 1 * p.2 1 0 - p.1 0 0 * p.2 1 1 := (rfl)

/-- Real-imaginary decomposition of `amIntegral2Complex`. -/
theorem amIntegral2Complex_eq (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    amIntegral2Complex p =
      (amIntegral2Real (complexJetPairToRealCLM 1 p) : ℂ) +
        Complex.I * (amIntegral2Imag (complexJetPairToRealCLM 1 p) : ℂ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [amIntegral2Complex_def, amIntegral2Real_def, amIntegral2Imag_def]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, complexJetPairToRealCLM_fst, complexJetPairToRealCLM_snd,
      complexJetToRealCLM_apply, ↓reduceIte, h10]
  all_goals ring

theorem amIntegral2Imag_parity_antisymm (p₁ p₂ : SpatialJet 2 1) :
    amIntegral2Imag (p₂, p₁) = -amIntegral2Imag (p₁, p₂) := by
  simp only [amIntegral2Imag_def]; ring

/-- Vanishing of the integral and functional derivative of `Im(I₂)` (line 373). -/
theorem integral_amIntegral2Imag_eq_zero (φ : ℝ → Fin 2 → ℝ) :
    ∫ x : ℝ, amIntegral2Imag (spatialJetPair 2 1 φ x) = 0 :=
  integral_eq_zero_of_parity_antisymm amIntegral2Imag_parity_antisymm φ

theorem genFuncDeriv_amIntegral2Imag_eq_zero (φ : ℝ → Fin 2 → ℝ) (x : ℝ) (α : Fin 2) :
    genFuncDeriv amIntegral2Imag φ x α = 0 :=
  genFuncDeriv_eq_zero_of_parity_antisymm amIntegral2Imag_parity_antisymm φ x α

/-- Reduction of the complex integral `I₂` to its real part integral under integrability. -/
theorem integral_amIntegral2Complex_eq_ofReal {q : ℝ → ℂ} (hq : ContDiff ℝ 1 q)
    (hint_re : Integrable (fun x : ℝ ↦
      amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x)))
    (hint_im : Integrable (fun x : ℝ ↦
      amIntegral2Imag (spatialJetPair 2 1 (complexFieldToRealPair q) x))) :
    (∫ x : ℝ, amIntegral2Complex (complexSpatialJetPair 1 q x)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x)) := by
  simp_rw [amIntegral2Complex_eq, complexJetPairToRealCLM_complexSpatialJetPair (n := 1) hq]
  have hre_c : Integrable (fun x : ℝ ↦
      (amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_re
  have him_c : Integrable (fun x : ℝ ↦
      Complex.I * (amIntegral2Imag (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I
  have hre_eq : (∫ x : ℝ,
        (amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x)) :=
    integral_ofReal
  have him_eq : (∫ x : ℝ,
        (amIntegral2Imag (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral2Imag (spatialJetPair 2 1 (complexFieldToRealPair q) x)) :=
    integral_ofReal
  rw [integral_add hre_c him_c, integral_const_mul, hre_eq, him_eq,
    integral_amIntegral2Imag_eq_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- Unconditional reduction of `I₂` to its real part integral for Schwartz complex fields. -/
theorem integral_amIntegral2Complex_schwartz_eq_ofReal (q : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, amIntegral2Complex (complexSpatialJetPair 1 q x)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x)) := by
  let f₀ := amComplexRealS q; let f₁ := amComplexImagS q
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  have hf₀ : (fun z : ℝ ↦ (q z).re) = ⇑f₀ := funext (amComplexRealS_apply q)
  have hf₁ : (fun z : ℝ ↦ (q z).im) = ⇑f₁ := funext (amComplexImagS_apply q)
  have hre : (fun x : ℝ ↦ amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x)) =
      fun x ↦ d₀ x * f₀ (-x) + f₀ x * d₀ (-x) + d₁ x * f₁ (-x) + f₁ x * d₁ (-x) :=
    funext fun x ↦ by
      simp [amIntegral2Real_def, spatialIterDeriv_zero, spatialIterDeriv_one,
        complexFieldToRealPair_zero, complexFieldToRealPair_one, d₀, d₁, f₀, f₁,
        SchwartzMap.derivCLM_apply, hf₀, hf₁, amComplexRealS_apply, amComplexImagS_apply]
  have him : (fun x : ℝ ↦ amIntegral2Imag (spatialJetPair 2 1 (complexFieldToRealPair q) x)) =
      fun x ↦ d₁ x * f₀ (-x) + f₁ x * d₀ (-x) - d₀ x * f₁ (-x) - f₀ x * d₁ (-x) :=
    funext fun x ↦ by
      simp [amIntegral2Imag_def, spatialIterDeriv_zero, spatialIterDeriv_one,
        complexFieldToRealPair_zero, complexFieldToRealPair_one, d₀, d₁, f₀, f₁,
        SchwartzMap.derivCLM_apply, hf₀, hf₁, amComplexRealS_apply, amComplexImagS_apply]
  have hint_re : Integrable (fun x : ℝ ↦
      amIntegral2Real (spatialJetPair 2 1 (complexFieldToRealPair q) x)) := by
    rw [hre]
    exact (((am_integrable_mul_refl d₀ f₀).add (am_integrable_mul_refl f₀ d₀)).add
      (am_integrable_mul_refl d₁ f₁)).add (am_integrable_mul_refl f₁ d₁)
  have hint_im : Integrable (fun x : ℝ ↦
      amIntegral2Imag (spatialJetPair 2 1 (complexFieldToRealPair q) x)) := by
    rw [him]
    exact (((am_integrable_mul_refl d₁ f₀).add (am_integrable_mul_refl f₁ d₀)).sub
      (am_integrable_mul_refl d₀ f₁)).sub (am_integrable_mul_refl f₀ d₁)
  exact integral_amIntegral2Complex_eq_ofReal (q.smooth 1) hint_re hint_im

/-- Complex integrand density of the third integral of motion
`I₃ = ∫ [q_x q_x^*(-x) - σ q^2 (q^*)^2(-x)] dx`. -/
def amIntegral3Complex (σ : ℝ) (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) : ℂ :=
  p.1 1 * star (p.2 1) - (σ : ℂ) * p.1 0 ^ 2 * star (p.2 0) ^ 2
theorem amIntegral3Complex_def (σ : ℝ) (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    amIntegral3Complex σ p =
      p.1 1 * star (p.2 1) - (σ : ℂ) * p.1 0 ^ 2 * star (p.2 0) ^ 2 := (rfl)

/-- Real part density of `I₃`, coinciding with `amReducedHamReal σ`. -/
def amIntegral3Real (σ : ℝ) (p : SpatialJet 2 1 × SpatialJet 2 1) : ℝ := amReducedHamReal σ p
theorem amIntegral3Real_def (σ : ℝ) (p : SpatialJet 2 1 × SpatialJet 2 1) :
    amIntegral3Real σ p = p.1 0 1 * p.2 0 1 + p.1 1 1 * p.2 1 1 -
      σ * ((p.1 0 0 ^ 2 - p.1 1 0 ^ 2) * (p.2 0 0 ^ 2 - p.2 1 0 ^ 2) +
        4 * p.1 0 0 * p.1 1 0 * p.2 0 0 * p.2 1 0) :=
  amReducedHamReal_def σ p
theorem contDiff_amIntegral3Real (σ : ℝ) : ContDiff ℝ ∞ (amIntegral3Real σ) :=
  contDiff_amReducedHamReal σ

/-- Imaginary part density of `I₃`. -/
def amIntegral3Imag (σ : ℝ) (p : SpatialJet 2 1 × SpatialJet 2 1) : ℝ :=
  p.1 1 1 * p.2 0 1 - p.1 0 1 * p.2 1 1 - 2 * σ * (
    p.1 0 0 * p.1 1 0 * (p.2 0 0 ^ 2 - p.2 1 0 ^ 2) -
    p.2 0 0 * p.2 1 0 * (p.1 0 0 ^ 2 - p.1 1 0 ^ 2))
theorem amIntegral3Imag_def (σ : ℝ) (p : SpatialJet 2 1 × SpatialJet 2 1) :
    amIntegral3Imag σ p = p.1 1 1 * p.2 0 1 - p.1 0 1 * p.2 1 1 - 2 * σ * (
      p.1 0 0 * p.1 1 0 * (p.2 0 0 ^ 2 - p.2 1 0 ^ 2) -
      p.2 0 0 * p.2 1 0 * (p.1 0 0 ^ 2 - p.1 1 0 ^ 2)) := (rfl)

/-- Real-imaginary decomposition of `amIntegral3Complex`. -/
theorem amIntegral3Complex_eq (σ : ℝ) (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    amIntegral3Complex σ p =
      (amIntegral3Real σ (complexJetPairToRealCLM 1 p) : ℂ) +
        Complex.I * (amIntegral3Imag σ (complexJetPairToRealCLM 1 p) : ℂ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [amIntegral3Complex_def, amIntegral3Real_def, amIntegral3Imag_def]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      complexJetPairToRealCLM_fst, complexJetPairToRealCLM_snd, complexJetToRealCLM_apply,
      ↓reduceIte, h10, sq]
  all_goals ring

theorem amIntegral3Imag_parity_antisymm (σ : ℝ) (p₁ p₂ : SpatialJet 2 1) :
    amIntegral3Imag σ (p₂, p₁) = -amIntegral3Imag σ (p₁, p₂) := by
  simp only [amIntegral3Imag_def]; ring

/-- Vanishing of the integral and functional derivative of `Im(I₃)` (line 373). -/
theorem integral_amIntegral3Imag_eq_zero (σ : ℝ) (φ : ℝ → Fin 2 → ℝ) :
    ∫ x : ℝ, amIntegral3Imag σ (spatialJetPair 2 1 φ x) = 0 :=
  integral_eq_zero_of_parity_antisymm (amIntegral3Imag_parity_antisymm σ) φ

theorem genFuncDeriv_amIntegral3Imag_eq_zero (σ : ℝ) (φ : ℝ → Fin 2 → ℝ) (x : ℝ) (α : Fin 2) :
    genFuncDeriv (amIntegral3Imag σ) φ x α = 0 :=
  genFuncDeriv_eq_zero_of_parity_antisymm (amIntegral3Imag_parity_antisymm σ) φ x α

/-- Reduction of the complex integral `I₃` to its real part integral under integrability. -/
theorem integral_amIntegral3Complex_eq_ofReal (σ : ℝ) {q : ℝ → ℂ} (hq : ContDiff ℝ 1 q)
    (hint_re : Integrable (fun x : ℝ ↦
      amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)))
    (hint_im : Integrable (fun x : ℝ ↦
      amIntegral3Imag σ (spatialJetPair 2 1 (complexFieldToRealPair q) x))) :
    (∫ x : ℝ, amIntegral3Complex σ (complexSpatialJetPair 1 q x)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) := by
  simp_rw [amIntegral3Complex_eq, complexJetPairToRealCLM_complexSpatialJetPair (n := 1) hq]
  have hre_c : Integrable (fun x : ℝ ↦
      (amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_re
  have him_c : Integrable (fun x : ℝ ↦
      Complex.I * (amIntegral3Imag σ (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I
  have hre_eq : (∫ x : ℝ,
        (amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) :=
    integral_ofReal
  have him_eq : (∫ x : ℝ,
        (amIntegral3Imag σ (spatialJetPair 2 1 (complexFieldToRealPair q) x) : ℂ)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral3Imag σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) :=
    integral_ofReal
  rw [integral_add hre_c him_c, integral_const_mul, hre_eq, him_eq,
    integral_amIntegral3Imag_eq_zero, Complex.ofReal_zero, mul_zero, add_zero]

private lemma integrable_amIntegral3_parts_of_schwartz (σ : ℝ) (q : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦
      amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) ∧
    Integrable (fun x : ℝ ↦
      amIntegral3Imag σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) := by
  let f₀ := amComplexRealS q; let f₁ := amComplexImagS q
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  let r₀ := amReflS f₀; let r₁ := amReflS f₁
  have hf₀ : (fun z : ℝ ↦ (q z).re) = ⇑f₀ := funext (amComplexRealS_apply q)
  have hf₁ : (fun z : ℝ ↦ (q z).im) = ⇑f₁ := funext (amComplexImagS_apply q)
  have hre : (fun x : ℝ ↦ amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) =
      fun x ↦ d₀ x * d₀ (-x) + d₁ x * d₁ (-x) - σ * (
        f₀ x * f₀ x * r₀ x * r₀ x - f₀ x * f₀ x * r₁ x * r₁ x -
        f₁ x * f₁ x * r₀ x * r₀ x + f₁ x * f₁ x * r₁ x * r₁ x +
        4 * (f₀ x * f₁ x * r₀ x * r₁ x)) := funext fun x ↦ by
    simp only [amIntegral3Real_def, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      Fin.val_zero, Fin.val_one, spatialIterDeriv_zero, spatialIterDeriv_one,
      complexFieldToRealPair_zero, complexFieldToRealPair_one, d₀, d₁, r₀, r₁, f₀, f₁,
      amReflS_apply, SchwartzMap.derivCLM_apply, hf₀, hf₁, amComplexRealS_apply,
      amComplexImagS_apply]
    ring
  have him : (fun x : ℝ ↦ amIntegral3Imag σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) =
      fun x ↦ d₁ x * d₀ (-x) - d₀ x * d₁ (-x) - (2 * σ) * (
        f₀ x * f₁ x * r₀ x * r₀ x - f₀ x * f₁ x * r₁ x * r₁ x -
        r₀ x * r₁ x * f₀ x * f₀ x + r₀ x * r₁ x * f₁ x * f₁ x) := funext fun x ↦ by
    simp only [amIntegral3Imag_def, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      Fin.val_zero, Fin.val_one, spatialIterDeriv_zero, spatialIterDeriv_one,
      complexFieldToRealPair_zero, complexFieldToRealPair_one, d₀, d₁, r₀, r₁, f₀, f₁,
      amReflS_apply, SchwartzMap.derivCLM_apply, hf₀, hf₁, amComplexRealS_apply,
      amComplexImagS_apply]
    ring
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact ((am_integrable_mul_refl d₀ d₀).add (am_integrable_mul_refl d₁ d₁)).sub
      (((((am_schwartz_quartic_int f₀ f₀ r₀ r₀).sub (am_schwartz_quartic_int f₀ f₀ r₁ r₁)).sub
        (am_schwartz_quartic_int f₁ f₁ r₀ r₀)).add (am_schwartz_quartic_int f₁ f₁ r₁ r₁)).add
        ((am_schwartz_quartic_int f₀ f₁ r₀ r₁).const_mul 4) |>.const_mul σ)
  · rw [him]
    exact ((am_integrable_mul_refl d₁ d₀).sub (am_integrable_mul_refl d₀ d₁)).sub
      ((((am_schwartz_quartic_int f₀ f₁ r₀ r₀).sub (am_schwartz_quartic_int f₀ f₁ r₁ r₁)).sub
        (am_schwartz_quartic_int r₀ r₁ f₀ f₀)).add (am_schwartz_quartic_int r₀ r₁ f₁ f₁)
        |>.const_mul (2 * σ))

/-- Unconditional reduction of `I₃` to its real part integral for Schwartz complex fields. -/
theorem integral_amIntegral3Complex_schwartz_eq_ofReal (σ : ℝ) (q : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, amIntegral3Complex σ (complexSpatialJetPair 1 q x)) =
      Complex.ofReal
        (∫ x : ℝ, amIntegral3Real σ (spatialJetPair 2 1 (complexFieldToRealPair q) x)) :=
  let hp := integrable_amIntegral3_parts_of_schwartz σ q
  integral_amIntegral3Complex_eq_ofReal σ (q.smooth 1) hp.1 hp.2

/-- Pointwise symmetrization identity `H_AM = 1/2 (I_3 + I_3|_{x ↦ -x})` (lines 378–383). -/
theorem half_amIntegral3Complex_add_refl (σ : ℝ) (p₁ p₂ : ComplexSpatialJet 1) :
    amReducedHamComplex σ (p₁, p₂) =
      (1 / 2 : ℂ) * (amIntegral3Complex σ (p₁, p₂) + amIntegral3Complex σ (p₂, p₁)) := by
  simp only [amReducedHamComplex_def, amIntegral3Complex_def]; ring

/-- Integrated symmetrization `∫ H_AM = 1/2 (∫ I_3(x) + ∫ I_3(-x)) = ∫ I_3` for Schwartz fields
(lines 378–383). -/
theorem integral_amReducedHamComplex_eq_half_sum_refl_of_schwartz (σ : ℝ) (q : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, amReducedHamComplex σ (complexSpatialJetPair 1 q x)) =
      (1 / 2 : ℂ) * ((∫ x : ℝ, amIntegral3Complex σ (complexSpatialJetPair 1 q x)) +
        (∫ x : ℝ, amIntegral3Complex σ (complexSpatialJetPair 1 q (-x)))) := by
  have h1 : Integrable (fun x : ℝ ↦ amIntegral3Complex σ (complexSpatialJetPair 1 q x)) := by
    have hp := integrable_amIntegral3_parts_of_schwartz σ q
    simp_rw [amIntegral3Complex_eq, complexJetPairToRealCLM_complexSpatialJetPair (q.smooth 1)]
    exact (Complex.ofRealCLM.integrable_comp hp.1).add
      ((Complex.ofRealCLM.integrable_comp hp.2).const_mul Complex.I)
  have h2 : Integrable (fun x : ℝ ↦ amIntegral3Complex σ (complexSpatialJetPair 1 q (-x))) :=
    h1.comp_neg
  rw [← integral_add h1 h2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hpair : ∀ y : ℝ, complexSpatialJetPair 1 q y =
      (complexSpatialJet 1 q y, complexSpatialJet 1 q (-y)) := fun y ↦
    complexSpatialJetPair_def 1 q y
  rw [hpair x, hpair (-x), neg_neg]
  exact half_amIntegral3Complex_add_refl σ _ _

theorem integral_amReducedHamComplex_eq_amIntegral3Complex_of_schwartz (σ : ℝ) (q : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, amReducedHamComplex σ (complexSpatialJetPair 1 q x)) =
      ∫ x : ℝ, amIntegral3Complex σ (complexSpatialJetPair 1 q x) := by
  rw [integral_amReducedHamComplex_eq_half_sum_refl_of_schwartz,
    integral_comp_neg_eq_self (fun x ↦ amIntegral3Complex σ (complexSpatialJetPair 1 q x))]
  ring

/-! ### 3. Functional Derivatives, Phase-Space Lift, and Involution `{I_i, H_AM} ≈ 0` -/

private lemma am_fderiv_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {p v : E} (hf : DifferentiableAt ℝ f p) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (p + s • v)) d 0) : fderiv ℝ f p v = d :=
  ((by simpa using hf.hasFDerivAt : HasFDerivAt f _ (p + (0 : ℝ) • v)).comp_hasDerivAt 0 (by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)).unique hd

private lemma am_hasDerivAt_aff (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

private lemma am_iterDeriv_zero_fun (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := iteratedDeriv_const_zero

private lemma am_iteratedDeriv_two_schwartz (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    iteratedDeriv 2 (⇑f) x = deriv (⇑(SchwartzMap.derivCLM ℝ ℝ f)) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  congr 1

/-- Generalized functional derivative of `amIntegral1Real`: `δI₁/δφ^α = 2 φ^α(-x)`. -/
theorem genFuncDeriv_amIntegral1Real (φ : ℝ → Fin 2 → ℝ) (x : ℝ) (α : Fin 2) :
    genFuncDeriv amIntegral1Real φ x α = 2 * φ (-x) α := by
  have hd : Differentiable ℝ amIntegral1Real := fun p ↦ by
    change DifferentiableAt ℝ (fun q ↦ amIntegral1Real q) p; simp_rw [amIntegral1Real_def]; fun_prop
  have hfd : ∀ p v : SpatialJet 2 0 × SpatialJet 2 0,
      fderiv ℝ amIntegral1Real p v =
        v.1 0 0 * p.2 0 0 + p.1 0 0 * v.2 0 0 + v.1 1 0 * p.2 1 0 + p.1 1 0 * v.2 1 0 :=
    fun p v ↦ by
      refine am_fderiv_of_line (hd p) ?_
      have hb := fun i : Fin 2 ↦ (am_hasDerivAt_aff (p.1 i 0) (v.1 i 0)).mul
        (am_hasDerivAt_aff (p.2 i 0) (v.2 i 0))
      refine ((hb 0).add (hb 1)).congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
      · simp [amIntegral1Real_def]
      · simp; ring
  rw [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def, Fin.sum_univ_one,
    Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, spatialPartialLoc_def,
    spatialPartialRefl_def, hfd, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
    spatialIterDeriv_zero, neg_neg]
  fin_cases α <;> simp <;> ring

/-- Generalized functional derivative of `amIntegral2Real`: `δI₂/δφ^α = 4 ∂_x φ^α(-x)`. -/
theorem genFuncDeriv_amIntegral2Real {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 1 φ) (x : ℝ)
    (α : Fin 2) :
    genFuncDeriv amIntegral2Real φ x α = 4 * spatialIterDeriv 1 φ α (-x) := by
  have hd : Differentiable ℝ amIntegral2Real := fun p ↦ by
    change DifferentiableAt ℝ (fun q ↦ amIntegral2Real q) p; simp_rw [amIntegral2Real_def]; fun_prop
  have hfd : ∀ p v : SpatialJet 2 1 × SpatialJet 2 1,
      fderiv ℝ amIntegral2Real p v =
        v.1 0 1 * p.2 0 0 + p.1 0 1 * v.2 0 0 + v.1 0 0 * p.2 0 1 + p.1 0 0 * v.2 0 1 +
        v.1 1 1 * p.2 1 0 + p.1 1 1 * v.2 1 0 + v.1 1 0 * p.2 1 1 + p.1 1 0 * v.2 1 1 :=
    fun p v ↦ by
      refine am_fderiv_of_line (hd p) ?_
      have hb : ∀ (i : Fin 2) (k₁ k₂ : Fin 2), HasDerivAt
          (fun s ↦ (p.1 i k₁ + s * v.1 i k₁) * (p.2 i k₂ + s * v.2 i k₂))
          (v.1 i k₁ * p.2 i k₂ + p.1 i k₁ * v.2 i k₂) 0 := fun i k₁ k₂ ↦
        ((am_hasDerivAt_aff (p.1 i k₁) (v.1 i k₁)).mul (am_hasDerivAt_aff (p.2 i k₂) (v.2 i k₂)))
          |>.congr_deriv (by simp)
      refine (((((hb 0 1 0).add (hb 0 0 1)).add (hb 1 1 0)).add (hb 1 0 1)).congr_of_eventuallyEq
        (.of_forall fun s ↦ ?_)).congr_deriv (by ring)
      simp [amIntegral2Real_def]
  have hdn : ∀ β : Fin 2, deriv (fun y ↦ φ (-y) β) x = -spatialIterDeriv 1 φ β (-x) := fun β ↦ by
    have hβ : DifferentiableAt ℝ (fun y ↦ φ y β) (-x) :=
      ((contDiff_pi.mp hφ β).differentiable one_ne_zero (-x))
    simpa only [Function.comp_def, spatialIterDeriv_one, mul_neg, mul_one] using
      (hβ.hasDerivAt.comp x (hasDerivAt_id x).neg).deriv
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def, Fin.sum_univ_two,
    Fin.sum_univ_two]
  fin_cases α <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
      neg_one_mul, iteratedDeriv_zero, iteratedDeriv_one, spatialPartialLoc_def,
      spatialPartialRefl_def, hfd, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      spatialIterDeriv_zero, Pi.zero_apply, Pi.single_apply, ↓reduceIte, h10, h01,
      zero_mul, mul_zero, mul_one, add_zero, zero_add]
    simp only [hdn 0, hdn 1, spatialIterDeriv_one]
    ring

/-- Generalized functional derivative of `amIntegral3Real`: `-2 λ₂(-x)` and `2 λ₁(-x)`. -/
theorem genFuncDeriv_amIntegral3Real_zero (σ : ℝ) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : ℝ) : genFuncDeriv (amIntegral3Real σ) φ x 0 = -2 * amLambda2 σ φ (-x) := by
  change genFuncDeriv (amReducedHamReal σ) φ x 0 = -2 * amLambda2 σ φ (-x)
  rw [(genFuncDeriv_amReducedHamReal σ hφ x).1, amLambda2_def, neg_neg]; ring

theorem genFuncDeriv_amIntegral3Real_one (σ : ℝ) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : ℝ) : genFuncDeriv (amIntegral3Real σ) φ x 1 = 2 * amLambda1 σ φ (-x) := by
  change genFuncDeriv (amReducedHamReal σ) φ x 1 = 2 * amLambda1 σ φ (-x)
  rw [(genFuncDeriv_amReducedHamReal σ hφ x).2, amLambda1_def, neg_neg]; ring

/-- Continuous linear projection forgetting canonical momenta `π` and higher spatial derivatives. -/
def phiJetProjCLM (n m : ℕ) (h : n ≤ m) :
    (SpatialJet (2 + 2) m × SpatialJet (2 + 2) m) →L[ℝ] (SpatialJet 2 n × SpatialJet 2 n) where
  toFun p :=
    ((fun α k ↦ p.1 (Fin.castAdd 2 α) ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ h)⟩),
     (fun α k ↦ p.2 (Fin.castAdd 2 α) ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ h)⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp] theorem phiJetProjCLM_spatialJetPair {n m : ℕ} (h : n ≤ m) (φ π : ℝ → Fin 2 → ℝ)
    (y : ℝ) :
    phiJetProjCLM n m h (spatialJetPair (2 + 2) m (packPhase φ π) y) = spatialJetPair 2 n φ y := by
  ext α k <;> simp [phiJetProjCLM, spatialIterDeriv_packPhase_castAdd]

/-- Lift a `φ`-only spatial density `F` to the canonical `(φ, π)` phase space of order `m`. -/
def liftPhiDensity {n m : ℕ} (h : n ≤ m) (F : SpatialJet 2 n × SpatialJet 2 n → ℝ)
    (p : SpatialJet (2 + 2) m × SpatialJet (2 + 2) m) : ℝ :=
  F (phiJetProjCLM n m h p)

theorem liftPhiDensity_def {n m : ℕ} (h : n ≤ m) (F : SpatialJet 2 n × SpatialJet 2 n → ℝ)
    (p : SpatialJet (2 + 2) m × SpatialJet (2 + 2) m) :
    liftPhiDensity h F p = F (phiJetProjCLM n m h p) := (rfl)

theorem contDiff_liftPhiDensity {n m : ℕ} (h : n ≤ m) {k : WithTop ℕ∞}
    {F : SpatialJet 2 n × SpatialJet 2 n → ℝ} (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (liftPhiDensity h F) :=
  hF.comp (phiJetProjCLM n m h).contDiff

/-- Any lifted `φ`-only density has identically zero functional derivative wrt `π`. -/
@[simp] theorem genFuncDerivPi_liftPhiDensity {n m : ℕ} (h : n ≤ m)
    {F : SpatialJet 2 n × SpatialJet 2 n → ℝ} (hF : Differentiable ℝ F)
    (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) (β : Fin 2) :
    genFuncDerivPi (liftPhiDensity h F) φ π x β = 0 := by
  have hpi : ∀ (y : ℝ) (v : SpatialJet (2 + 2) m × SpatialJet (2 + 2) m),
      phiJetProjCLM n m h v = 0 →
      fderiv ℝ (liftPhiDensity h F) (spatialJetPair (2 + 2) m (packPhase φ π) y) v = 0 := by
    intro y v hv
    have hfd : HasFDerivAt (liftPhiDensity h F)
        ((fderiv ℝ F (phiJetProjCLM n m h (spatialJetPair (2 + 2) m (packPhase φ π) y))).comp
          (phiJetProjCLM n m h))
        (spatialJetPair (2 + 2) m (packPhase φ π) y) :=
      ((hF _).hasFDerivAt).comp _ (phiJetProjCLM n m h).hasFDerivAt
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, hv, map_zero]
  have hne : ∀ (α : Fin 2), Fin.castAdd 2 α ≠ Fin.natAdd 2 β := fun α ↦
    Fin.ne_of_val_ne (by simp; omega)
  have hv1 : ∀ k : Fin (m + 1),
      phiJetProjCLM n m h (Pi.single (Fin.natAdd 2 β) (Pi.single k 1), 0) = 0 := fun k ↦ by
    ext α j
    · dsimp [phiJetProjCLM]
      rw [Pi.single_eq_of_ne (hne α)]; rfl
    · rfl
  have hv2 : ∀ k : Fin (m + 1),
      phiJetProjCLM n m h (0, Pi.single (Fin.natAdd 2 β) (Pi.single k 1)) = 0 := fun k ↦ by
    ext α j
    · rfl
    · dsimp [phiJetProjCLM]
      rw [Pi.single_eq_of_ne (hne α)]; rfl
  have hl : ∀ y k, spatialPartialLoc (liftPhiDensity h F)
      (spatialJetPair (2 + 2) m (packPhase φ π) y) (Fin.natAdd 2 β) k = 0 := fun y k ↦ by
    rw [spatialPartialLoc_def, hpi y _ (hv1 k)]
  have hr : ∀ y k, spatialPartialRefl (liftPhiDensity h F)
      (spatialJetPair (2 + 2) m (packPhase φ π) y) (Fin.natAdd 2 β) k = 0 := fun y k ↦ by
    rw [spatialPartialRefl_def, hpi y _ (hv2 k)]
  simp only [genFuncDerivPi_def, genFuncDeriv_def, genFuncDerivLocal_def,
    genFuncDerivReflected_def, hl, hr, am_iterDeriv_zero_fun, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Generalized functional derivative of `liftPhiDensity h F` wrt `φ` equals `genFuncDeriv F φ`. -/
theorem genFuncDerivPhi_liftPhiDensity {n m : ℕ} (h : n ≤ m)
    {F : SpatialJet 2 n × SpatialJet 2 n → ℝ} (hF : Differentiable ℝ F)
    (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) (β : Fin 2) :
    genFuncDerivPhi (liftPhiDensity h F) φ π x β = genFuncDeriv F φ x β := by
  classical
  let ι : Fin (n + 1) → Fin (m + 1) := Fin.castLE (Nat.succ_le_succ h)
  have hfd : ∀ (y : ℝ) (v : SpatialJet (2 + 2) m × SpatialJet (2 + 2) m),
      fderiv ℝ (liftPhiDensity h F) (spatialJetPair (2 + 2) m (packPhase φ π) y) v =
        fderiv ℝ F (spatialJetPair 2 n φ y) (phiJetProjCLM n m h v) := fun y v ↦ by
    have h1 : HasFDerivAt (liftPhiDensity h F)
        ((fderiv ℝ F (phiJetProjCLM n m h (spatialJetPair (2 + 2) m (packPhase φ π) y))).comp
          (phiJetProjCLM n m h))
        (spatialJetPair (2 + 2) m (packPhase φ π) y) :=
      ((hF _).hasFDerivAt).comp _ (phiJetProjCLM n m h).hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, phiJetProjCLM_spatialJetPair]
  have hproj_hi : ∀ k : Fin (m + 1), k ∉ Set.range ι →
      phiJetProjCLM n m h (Pi.single (Fin.castAdd 2 β) (Pi.single k 1), 0) = 0 ∧
      phiJetProjCLM n m h (0, Pi.single (Fin.castAdd 2 β) (Pi.single k 1)) = 0 := fun k hk ↦ by
    have hlt : n < k.1 := by
      by_contra hle; apply hk; exact ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩
    have hne : ∀ (j : Fin (n + 1)),
        (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ h)⟩ : Fin (m + 1)) ≠ k := fun j hj ↦ by
      have := congrArg Fin.val hj; dsimp at this; omega
    constructor <;> ext α j <;> first
    | rfl
    | simp only [phiJetProjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.single_apply, Pi.zero_apply]
      by_cases hα : Fin.castAdd 2 α = Fin.castAdd 2 β
      · simp [hα, hne j]
      · simp [hα]
  have hproj_lo : ∀ k : Fin (n + 1),
      phiJetProjCLM n m h (Pi.single (Fin.castAdd 2 β) (Pi.single (ι k) 1), 0) =
        (Pi.single β (Pi.single k 1), 0) ∧
      phiJetProjCLM n m h (0, Pi.single (Fin.castAdd 2 β) (Pi.single (ι k) 1)) =
        (0, Pi.single β (Pi.single k 1)) := fun k ↦ by
    have heq_k : ∀ (j : Fin (n + 1)),
        (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ h)⟩ : Fin (m + 1)) = ι k ↔ j = k :=
      fun j ↦ by simp [ι, Fin.ext_iff]
    have heq_α : ∀ α : Fin 2, Fin.castAdd 2 α = Fin.castAdd 2 β ↔ α = β := fun α ↦
      (Fin.castAdd_injective 2 2).eq_iff
    constructor
    · ext α j
      · simp only [phiJetProjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.single_apply, heq_α α]
        by_cases hα : α = β
        · simp [hα, Pi.single_apply, heq_k j]
        · simp [hα]
      · rfl
    · ext α j
      · rfl
      · simp only [phiJetProjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.single_apply, heq_α α]
        by_cases hα : α = β
        · simp [hα, Pi.single_apply, heq_k j]
        · simp [hα]
  have hsum_loc : (∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
      iteratedDeriv k (fun y ↦ spatialPartialLoc (liftPhiDensity h F)
        (spatialJetPair (2 + 2) m (packPhase φ π) y) (Fin.castAdd 2 β) k) x) =
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv k (fun y ↦ spatialPartialLoc F (spatialJetPair 2 n φ y) β k) x := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ)) (fun k _ hk ↦ by
      have hk' : k ∉ Set.range ι :=
        fun ⟨a, ha⟩ ↦ hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
      simp only [spatialPartialLoc_def, hfd, (hproj_hi k hk').1, map_zero,
        am_iterDeriv_zero_fun, mul_zero]),
      Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_inj.mp hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_castLE, spatialPartialLoc_def, hfd]
    rw [show (fun y ↦ fderiv ℝ F (spatialJetPair 2 n φ y)
        (phiJetProjCLM n m h (Pi.single (Fin.castAdd 2 β) (Pi.single (ι k) 1), 0))) =
      fun y ↦ fderiv ℝ F (spatialJetPair 2 n φ y) (Pi.single β (Pi.single k 1), 0) from
        funext fun y ↦ congrArg (fderiv ℝ F (spatialJetPair 2 n φ y)) (hproj_lo k).1]
  have hsum_refl : (∑ k : Fin (m + 1),
      iteratedDeriv k (fun y ↦ spatialPartialRefl (liftPhiDensity h F)
        (spatialJetPair (2 + 2) m (packPhase φ π) y) (Fin.castAdd 2 β) k) (-x)) =
      ∑ k : Fin (n + 1),
        iteratedDeriv k (fun y ↦ spatialPartialRefl F (spatialJetPair 2 n φ y) β k) (-x) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ)) (fun k _ hk ↦ by
      have hk' : k ∉ Set.range ι :=
        fun ⟨a, ha⟩ ↦ hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
      simp only [spatialPartialRefl_def, hfd, (hproj_hi k hk').2, map_zero,
        am_iterDeriv_zero_fun]),
      Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_inj.mp hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_castLE, spatialPartialRefl_def, hfd]
    rw [show (fun y ↦ fderiv ℝ F (spatialJetPair 2 n φ y)
        (phiJetProjCLM n m h (0, Pi.single (Fin.castAdd 2 β) (Pi.single (ι k) 1)))) =
      fun y ↦ fderiv ℝ F (spatialJetPair 2 n φ y) (0, Pi.single β (Pi.single k 1)) from
        funext fun y ↦ congrArg (fderiv ℝ F (spatialJetPair 2 n φ y)) (hproj_lo k).2]
  rw [genFuncDerivPhi_def, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    hsum_loc, hsum_refl, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def]

private lemma genFuncDerivPi_amHamWithMomenta_eq_lambda (σ : ℝ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ)
    (β : Fin 2) :
    genFuncDerivPi (amHamWithMomenta σ) φ π x β =
      if β = 0 then amLambda1 σ φ x else amLambda2 σ φ x := by
  fin_cases β
  · simp only [Fin.zero_eta, ↓reduceIte, genFuncDerivPi_amHamWithMomenta_zero, amLambda1_def]; ring
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      genFuncDerivPi_amHamWithMomenta_one, amLambda2_def]; ring

private def amLambda1S (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) : 𝓢(ℝ, ℝ) :=
  let f₀ := amCompS φ 0; let f₁ := amCompS φ 1
  let s₁ := SchwartzMap.derivCLM ℝ ℝ (SchwartzMap.derivCLM ℝ ℝ f₁)
  let r₀ := amReflS f₀; let r₁ := amReflS f₁
  s₁ - (2 * σ) • (-(amMulS r₁ (amMulS f₀ f₀ - amMulS f₁ f₁)) +
    (2 : ℝ) • amMulS r₀ (amMulS f₀ f₁))

private def amLambda2S (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) : 𝓢(ℝ, ℝ) :=
  let f₀ := amCompS φ 0; let f₁ := amCompS φ 1
  let s₀ := SchwartzMap.derivCLM ℝ ℝ (SchwartzMap.derivCLM ℝ ℝ f₀)
  let r₀ := amReflS f₀; let r₁ := amReflS f₁
  (-s₀) + (2 * σ) • (amMulS r₀ (amMulS f₀ f₀ - amMulS f₁ f₁) +
    (2 : ℝ) • amMulS r₁ (amMulS f₀ f₁))

private lemma amLambda1S_apply (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) (x : ℝ) :
    amLambda1S σ φ x = amLambda1 σ φ x := by
  have h1 : (fun z : ℝ ↦ φ z 1) = ⇑(amCompS φ 1) := funext fun z ↦ (amCompS_apply φ 1 z).symm
  dsimp only [amLambda1S]
  rw [amLambda1_def, spatialIterDeriv_def, h1, am_iteratedDeriv_two_schwartz]
  simp only [sub_apply, smul_apply, add_apply, neg_apply, smul_eq_mul, SchwartzMap.derivCLM_apply,
    amMulS_apply, amReflS_apply, amCompS_apply]
  ring

private lemma amLambda2S_apply (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) (x : ℝ) :
    amLambda2S σ φ x = amLambda2 σ φ x := by
  have h0 : (fun z : ℝ ↦ φ z 0) = ⇑(amCompS φ 0) := funext fun z ↦ (amCompS_apply φ 0 z).symm
  dsimp only [amLambda2S]
  rw [amLambda2_def, spatialIterDeriv_def, h0, am_iteratedDeriv_two_schwartz]
  simp only [add_apply, neg_apply, smul_apply, sub_apply, smul_eq_mul, SchwartzMap.derivCLM_apply,
    amMulS_apply, amReflS_apply, amCompS_apply]
  ring

private lemma involution_I1_integral_zero (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) :
    (∑ α : Fin 2, ∫ x : ℝ, (2 * φ (-x) α) *
      (if α = 0 then amLambda1 σ φ x else amLambda2 σ φ x)) = 0 := by
  let f₀ := amCompS φ 0; let f₁ := amCompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  let r₀ := amReflS f₀; let r₁ := amReflS f₁
  have hf0 : (fun z : ℝ ↦ φ z 0) = ⇑f₀ := funext fun z ↦ (amCompS_apply φ 0 z).symm
  have hf1 : (fun z : ℝ ↦ φ z 1) = ⇑f₁ := funext fun z ↦ (amCompS_apply φ 1 z).symm
  have h0_eq : (fun x : ℝ ↦ 2 * φ (-x) 0 * amLambda1 σ φ x) =
      fun x ↦ 2 * (f₀ (-x) * deriv d₁ x) +
        (4 * σ) * (r₀ x * r₁ x * f₀ x * f₀ x - r₀ x * r₁ x * f₁ x * f₁ x -
          2 * (r₀ x * r₀ x * f₀ x * f₁ x)) := funext fun x ↦ by
    rw [amLambda1_def, spatialIterDeriv_def, hf1, am_iteratedDeriv_two_schwartz]
    simp only [d₁, f₀, f₁, r₀, r₁, amReflS_apply, amCompS_apply]
    ring
  have h1_eq : (fun x : ℝ ↦ 2 * φ (-x) 1 * amLambda2 σ φ x) =
      fun x ↦ -(2 * (f₁ (-x) * deriv d₀ x)) +
        (4 * σ) * (r₀ x * r₁ x * f₀ x * f₀ x - r₀ x * r₁ x * f₁ x * f₁ x +
          2 * (r₁ x * r₁ x * f₀ x * f₁ x)) := funext fun x ↦ by
    rw [amLambda2_def, spatialIterDeriv_def, hf0, am_iteratedDeriv_two_schwartz]
    simp only [d₀, f₀, f₁, r₀, r₁, amReflS_apply, amCompS_apply]
    ring
  have int_kin0 : Integrable (fun x : ℝ ↦ 2 * (f₀ (-x) * deriv d₁ x)) :=
    (am_integrable_refl_deriv f₀ d₁).const_mul 2
  have int_kin1 : Integrable (fun x : ℝ ↦ -(2 * (f₁ (-x) * deriv d₀ x))) :=
    (am_integrable_refl_deriv f₁ d₀).const_mul 2 |>.neg
  have int_pot0 : Integrable (fun x : ℝ ↦ (4 * σ) * (r₀ x * r₁ x * f₀ x * f₀ x -
      r₀ x * r₁ x * f₁ x * f₁ x - 2 * (r₀ x * r₀ x * f₀ x * f₁ x))) :=
    (((am_schwartz_quartic_int r₀ r₁ f₀ f₀).sub (am_schwartz_quartic_int r₀ r₁ f₁ f₁)).sub
      ((am_schwartz_quartic_int r₀ r₀ f₀ f₁).const_mul 2)).const_mul (4 * σ)
  have int_pot1 : Integrable (fun x : ℝ ↦ (4 * σ) * (r₀ x * r₁ x * f₀ x * f₀ x -
      r₀ x * r₁ x * f₁ x * f₁ x + 2 * (r₁ x * r₁ x * f₀ x * f₁ x))) :=
    (((am_schwartz_quartic_int r₀ r₁ f₀ f₀).sub (am_schwartz_quartic_int r₀ r₁ f₁ f₁)).add
      ((am_schwartz_quartic_int r₁ r₁ f₀ f₁).const_mul 2)).const_mul (4 * σ)
  have hkin_sum : (∫ x : ℝ, 2 * (f₀ (-x) * deriv d₁ x)) +
      (∫ x : ℝ, -(2 * (f₁ (-x) * deriv d₀ x))) = 0 := by
    rw [integral_neg, integral_const_mul, integral_const_mul, am_integral_refl_deriv_eq f₀ d₁,
      am_integral_refl_deriv_eq f₁ d₀, show (fun x : ℝ ↦ deriv f₀ (-x) * d₁ x) =
        fun x ↦ d₀ (-x) * d₁ x from rfl,
      show (fun x : ℝ ↦ deriv f₁ (-x) * d₀ x) = fun x ↦ d₁ (-x) * d₀ x from rfl,
      ← integral_mul_comp_neg_eq d₀ d₁]
    simp_rw [mul_comm (d₀ _) (d₁ (-_))]
    ring
  have hpot_odd : (∫ x : ℝ, (4 * σ) * (r₀ x * r₁ x * f₀ x * f₀ x -
      r₀ x * r₁ x * f₁ x * f₁ x - 2 * (r₀ x * r₀ x * f₀ x * f₁ x))) +
      (∫ x : ℝ, (4 * σ) * (r₀ x * r₁ x * f₀ x * f₀ x -
      r₀ x * r₁ x * f₁ x * f₁ x + 2 * (r₁ x * r₁ x * f₀ x * f₁ x))) = 0 := by
    rw [← integral_add int_pot0 int_pot1]
    refine integral_eq_zero_of_odd fun x ↦ ?_
    simp only [r₀, r₁, f₀, f₁, amReflS_apply, amCompS_apply, neg_neg]; ring
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, h0_eq, h1_eq]
  rw [integral_add int_kin0 int_pot0, integral_add int_kin1 int_pot1]
  linarith

private lemma involution_I2_integral_zero (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) :
    (∑ α : Fin 2, ∫ x : ℝ, (4 * spatialIterDeriv 1 φ α (-x)) *
      (if α = 0 then amLambda1 σ φ x else amLambda2 σ φ x)) = 0 := by
  let f₀ := amCompS φ 0; let f₁ := amCompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  let r₀ := amReflS f₀; let r₁ := amReflS f₁
  let A : 𝓢(ℝ, ℝ) := amMulS f₀ f₀ - amMulS f₁ f₁
  let B : 𝓢(ℝ, ℝ) := amMulS f₀ f₁
  have hf0 : (fun z : ℝ ↦ φ z 0) = ⇑f₀ := funext fun z ↦ (amCompS_apply φ 0 z).symm
  have hf1 : (fun z : ℝ ↦ φ z 1) = ⇑f₁ := funext fun z ↦ (amCompS_apply φ 1 z).symm
  have hdA : ∀ y : ℝ, deriv A y = 2 * (f₀ y * d₀ y - f₁ y * d₁ y) := fun y ↦ by
    have hfunA : ⇑A = fun z : ℝ ↦ f₀ z * f₀ z - f₁ z * f₁ z := funext fun z ↦ by
      simp [A, amMulS_apply]
    rw [hfunA]
    have h0 :=
      (f₀.differentiableAt (x := y)).hasDerivAt.fun_mul (f₀.differentiableAt (x := y)).hasDerivAt
    have h1 :=
      (f₁.differentiableAt (x := y)).hasDerivAt.fun_mul (f₁.differentiableAt (x := y)).hasDerivAt
    rw [(h0.fun_sub h1).deriv]; simp [d₀, d₁, SchwartzMap.derivCLM_apply]; ring
  have hdB : ∀ y : ℝ, deriv B y = d₀ y * f₁ y + f₀ y * d₁ y := fun y ↦ by
    have hfunB : ⇑B = fun z : ℝ ↦ f₀ z * f₁ z := funext fun z ↦ by simp [B, amMulS_apply]
    rw [hfunB]
    have h :=
      (f₀.differentiableAt (x := y)).hasDerivAt.fun_mul (f₁.differentiableAt (x := y)).hasDerivAt
    rw [h.deriv]; simp [d₀, d₁, SchwartzMap.derivCLM_apply]
  have h0_eq : (fun x : ℝ ↦ 4 * spatialIterDeriv 1 φ 0 (-x) * amLambda1 σ φ x) =
      fun x ↦ 4 * (d₀ (-x) * deriv d₁ x) +
        (8 * σ) * (d₀ (-x) * r₁ x * A x - 2 * (d₀ (-x) * r₀ x * B x)) := funext fun x ↦ by
    rw [amLambda1_def, spatialIterDeriv_def, spatialIterDeriv_def, hf0, hf1,
      iteratedDeriv_one, am_iteratedDeriv_two_schwartz]
    simp only [A, B, d₀, d₁, r₀, r₁, f₀, f₁, amReflS_apply, amCompS_apply, amMulS_apply,
      sub_apply, SchwartzMap.derivCLM_apply]
    ring
  have h1_eq : (fun x : ℝ ↦ 4 * spatialIterDeriv 1 φ 1 (-x) * amLambda2 σ φ x) =
      fun x ↦ -(4 * (d₁ (-x) * deriv d₀ x)) +
        (8 * σ) * (d₁ (-x) * r₀ x * A x + 2 * (d₁ (-x) * r₁ x * B x)) := funext fun x ↦ by
    rw [amLambda2_def, spatialIterDeriv_def, spatialIterDeriv_def, hf0, hf1,
      iteratedDeriv_one, am_iteratedDeriv_two_schwartz]
    simp only [A, B, d₀, d₁, r₀, r₁, f₀, f₁, amReflS_apply, amCompS_apply, amMulS_apply,
      sub_apply, SchwartzMap.derivCLM_apply]
    ring
  have int_kin0 : Integrable (fun x : ℝ ↦ 4 * (d₀ (-x) * deriv d₁ x)) :=
    (am_integrable_refl_deriv d₀ d₁).const_mul 4
  have int_kin1 : Integrable (fun x : ℝ ↦ -(4 * (d₁ (-x) * deriv d₀ x))) :=
    (am_integrable_refl_deriv d₁ d₀).const_mul 4 |>.neg
  have int_pot0 : Integrable (fun x : ℝ ↦
      (8 * σ) * (d₀ (-x) * r₁ x * A x - 2 * (d₀ (-x) * r₀ x * B x))) := by
    have ha : Integrable (fun x : ℝ ↦ d₀ (-x) * r₁ x * A x) := by
      have heq : (fun x : ℝ ↦ d₀ (-x) * r₁ x * A x) =
          fun x ↦ (amReflS d₀) x * r₁ x * f₀ x * f₀ x - (amReflS d₀) x * r₁ x * f₁ x * f₁ x :=
        funext fun x ↦ by simp [A, amReflS_apply, amMulS_apply]; ring
      rw [heq]; exact (am_schwartz_quartic_int (amReflS d₀) r₁ f₀ f₀).sub
        (am_schwartz_quartic_int (amReflS d₀) r₁ f₁ f₁)
    have hb : Integrable (fun x : ℝ ↦ d₀ (-x) * r₀ x * B x) := by
      have heq : (fun x : ℝ ↦ d₀ (-x) * r₀ x * B x) =
          fun x ↦ (amReflS d₀) x * r₀ x * f₀ x * f₁ x :=
        funext fun x ↦ by simp [B, amReflS_apply, amMulS_apply]; ring
      rw [heq]; exact am_schwartz_quartic_int (amReflS d₀) r₀ f₀ f₁
    exact (ha.sub (hb.const_mul 2)).const_mul (8 * σ)
  have int_pot1 : Integrable (fun x : ℝ ↦
      (8 * σ) * (d₁ (-x) * r₀ x * A x + 2 * (d₁ (-x) * r₁ x * B x))) := by
    have ha : Integrable (fun x : ℝ ↦ d₁ (-x) * r₀ x * A x) := by
      have heq : (fun x : ℝ ↦ d₁ (-x) * r₀ x * A x) =
          fun x ↦ (amReflS d₁) x * r₀ x * f₀ x * f₀ x - (amReflS d₁) x * r₀ x * f₁ x * f₁ x :=
        funext fun x ↦ by simp [A, amReflS_apply, amMulS_apply]; ring
      rw [heq]; exact (am_schwartz_quartic_int (amReflS d₁) r₀ f₀ f₀).sub
        (am_schwartz_quartic_int (amReflS d₁) r₀ f₁ f₁)
    have hb : Integrable (fun x : ℝ ↦ d₁ (-x) * r₁ x * B x) := by
      have heq : (fun x : ℝ ↦ d₁ (-x) * r₁ x * B x) =
          fun x ↦ (amReflS d₁) x * r₁ x * f₀ x * f₁ x :=
        funext fun x ↦ by simp [B, amReflS_apply, amMulS_apply]; ring
      rw [heq]; exact am_schwartz_quartic_int (amReflS d₁) r₁ f₀ f₁
    exact (ha.add (hb.const_mul 2)).const_mul (8 * σ)
  have hkin_sum : (∫ x : ℝ, 4 * (d₀ (-x) * deriv d₁ x)) +
      (∫ x : ℝ, -(4 * (d₁ (-x) * deriv d₀ x))) = 0 := by
    rw [integral_neg, integral_const_mul, integral_const_mul, am_integral_deriv_refl_symm_eq d₀ d₁,
      add_neg_cancel]
  have hpot_sum : (∫ x : ℝ, (8 * σ) * (d₀ (-x) * r₁ x * A x - 2 * (d₀ (-x) * r₀ x * B x))) +
      (∫ x : ℝ, (8 * σ) * (d₁ (-x) * r₀ x * A x + 2 * (d₁ (-x) * r₁ x * B x))) = 0 := by
    rw [← integral_add int_pot0 int_pot1]
    have hcomb : (fun x : ℝ ↦
        (8 * σ) * (d₀ (-x) * r₁ x * A x - 2 * (d₀ (-x) * r₀ x * B x)) +
        (8 * σ) * (d₁ (-x) * r₀ x * A x + 2 * (d₁ (-x) * r₁ x * B x))) =
        fun x ↦ (8 * σ) * (deriv B (-x) * A x - deriv A (-x) * B x) := funext fun x ↦ by
      rw [hdA (-x), hdB (-x)]; simp only [r₀, r₁, amReflS_apply]; ring
    rw [hcomb, integral_const_mul,
      integral_sub (am_integrable_deriv_refl_mul B A) (am_integrable_deriv_refl_mul A B),
      ← am_integral_refl_deriv_eq B A, am_integral_deriv_refl_symm_eq B A,
      am_integral_refl_deriv_eq A B, sub_self, mul_zero]
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, h0_eq, h1_eq]
  rw [integral_add int_kin0 int_pot0, integral_add int_kin1 int_pot1]
  linarith

private lemma involution_I3_integral_zero (σ : ℝ) (φ : 𝓢(ℝ, Fin 2 → ℝ)) :
    (∑ α : Fin 2, ∫ x : ℝ, (if α = 0 then -2 * amLambda2 σ φ (-x) else 2 * amLambda1 σ φ (-x)) *
      (if α = 0 then amLambda1 σ φ x else amLambda2 σ φ x)) = 0 := by
  let L₁ := amLambda1S σ φ; let L₂ := amLambda2S σ φ
  have h0 : Integrable (fun x : ℝ ↦ (-2 * amLambda2 σ φ (-x)) * amLambda1 σ φ x) := by
    have heq : (fun x : ℝ ↦ (-2 * amLambda2 σ φ (-x)) * amLambda1 σ φ x) =
        fun x ↦ (-2 : ℝ) * (L₂ (-x) * L₁ x) := funext fun x ↦ by
      rw [amLambda1S_apply, amLambda2S_apply]; ring
    rw [heq]; exact (am_integrable_refl_mul L₂ L₁).const_mul (-2)
  have h1 : Integrable (fun x : ℝ ↦ (2 * amLambda1 σ φ (-x)) * amLambda2 σ φ x) := by
    have heq : (fun x : ℝ ↦ (2 * amLambda1 σ φ (-x)) * amLambda2 σ φ x) =
        fun x ↦ (2 : ℝ) * (L₁ (-x) * L₂ x) := funext fun x ↦ by
      rw [amLambda1S_apply, amLambda2S_apply]; ring
    rw [heq]; exact (am_integrable_refl_mul L₁ L₂).const_mul 2
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [← integral_add h0 h1]
  refine integral_eq_zero_of_odd fun x ↦ ?_
  simp only [neg_neg]; ring

/-- Involution `{I₁, H_AM} = 0` for Schwartz spatial fields (line 370). -/
theorem genPoissonBracket_amIntegral1Real_amHamWithMomenta (σ : ℝ)
    (φ : 𝓢(ℝ, Fin 2 → ℝ)) (π : ℝ → Fin 2 → ℝ) :
    genPoissonBracket (liftPhiDensity (by decide : 0 ≤ 2) amIntegral1Real)
      (amHamWithMomenta σ) φ π = 0 := by
  rw [genPoissonBracket_def, poissonBracketOfDeriv_def]
  have hd : Differentiable ℝ amIntegral1Real :=
    contDiff_amIntegral1Real.differentiable (by simp)
  have hpi := genFuncDerivPi_liftPhiDensity (by decide : 0 ≤ 2) hd φ π
  have hphi : ∀ x α,
      genFuncDerivPhi (liftPhiDensity (by decide : 0 ≤ 2) amIntegral1Real) φ π x α =
        2 * φ (-x) α := fun x α ↦ by
    rw [genFuncDerivPhi_liftPhiDensity (by decide : 0 ≤ 2) hd φ π x α,
      genFuncDeriv_amIntegral1Real]
  simp_rw [hpi, zero_mul, sub_zero, hphi, genFuncDerivPi_amHamWithMomenta_eq_lambda]
  exact involution_I1_integral_zero σ φ

/-- Involution `{I₂, H_AM} = 0` for Schwartz spatial fields (line 370). -/
theorem genPoissonBracket_amIntegral2Real_amHamWithMomenta (σ : ℝ)
    (φ : 𝓢(ℝ, Fin 2 → ℝ)) (π : ℝ → Fin 2 → ℝ) :
    genPoissonBracket (liftPhiDensity (by decide : 1 ≤ 2) amIntegral2Real)
      (amHamWithMomenta σ) φ π = 0 := by
  rw [genPoissonBracket_def, poissonBracketOfDeriv_def]
  have hd : Differentiable ℝ amIntegral2Real :=
    contDiff_amIntegral2Real.differentiable (by simp)
  have hpi := genFuncDerivPi_liftPhiDensity (by decide : 1 ≤ 2) hd φ π
  have hphi : ∀ x α,
      genFuncDerivPhi (liftPhiDensity (by decide : 1 ≤ 2) amIntegral2Real) φ π x α =
        4 * spatialIterDeriv 1 φ α (-x) := fun x α ↦ by
    rw [genFuncDerivPhi_liftPhiDensity (by decide : 1 ≤ 2) hd φ π x α,
      genFuncDeriv_amIntegral2Real (φ.smooth 1) x α]
  simp_rw [hpi, zero_mul, sub_zero, hphi, genFuncDerivPi_amHamWithMomenta_eq_lambda]
  exact involution_I2_integral_zero σ φ

/-- Involution `{I₃, H_AM} = 0` for Schwartz spatial fields (line 370). -/
theorem genPoissonBracket_amIntegral3Real_amHamWithMomenta (σ : ℝ)
    (φ : 𝓢(ℝ, Fin 2 → ℝ)) (π : ℝ → Fin 2 → ℝ) :
    genPoissonBracket (liftPhiDensity (by decide : 1 ≤ 2) (amIntegral3Real σ))
      (amHamWithMomenta σ) φ π = 0 := by
  rw [genPoissonBracket_def, poissonBracketOfDeriv_def]
  have hd : Differentiable ℝ (amIntegral3Real σ) :=
    (contDiff_amIntegral3Real σ).differentiable (by simp)
  have hpi := genFuncDerivPi_liftPhiDensity (by decide : 1 ≤ 2) hd φ π
  have hphi : ∀ x α,
      genFuncDerivPhi (liftPhiDensity (by decide : 1 ≤ 2) (amIntegral3Real σ)) φ π x α =
        if α = 0 then -2 * amLambda2 σ φ (-x) else 2 * amLambda1 σ φ (-x) := fun x α ↦ by
    rw [genFuncDerivPhi_liftPhiDensity (by decide : 1 ≤ 2) hd φ π x α]
    fin_cases α
    · exact genFuncDeriv_amIntegral3Real_zero σ (φ.smooth 2) x
    · exact genFuncDeriv_amIntegral3Real_one σ (φ.smooth 2) x
  simp_rw [hpi, zero_mul, sub_zero, hphi, genFuncDerivPi_amHamWithMomenta_eq_lambda]
  exact involution_I3_integral_zero σ φ

private lemma amTotalHamWithMultipliers_gfdPi (σ : ℝ) (lam1 lam2 : ℝ → ℝ)
    (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) (β : Fin 2) :
    genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x β =
      if β = 0 then lam1 x else lam2 x := by
  have hd : ∀ y, Differentiable ℝ (amTotalHamWithMultipliers σ lam1 lam2 y) := fun y p ↦ by
    change DifferentiableAt ℝ (fun q ↦ amTotalHamWithMultipliers σ lam1 lam2 y q) p
    simp only [amTotalHamWithMultipliers_def, amBaseHamDensity_def, smearConstraintDensity_def,
      amConstraints_zero_apply, amConstraints_one_apply]
    fun_prop
  have hl : ∀ y k, spatialPartialLoc (amTotalHamWithMultipliers σ lam1 lam2 y)
      (spatialJetPair (2 + 2) 1 (packPhase φ π) y) (Fin.natAdd 2 β) k =
      if k = 0 then (if β = 0 then lam1 y else lam2 y) else 0 := fun y k ↦ by
    rw [spatialPartialLoc_def]
    refine am_fderiv_of_line ((hd y) _) ?_
    have hlin : (fun s : ℝ ↦ amTotalHamWithMultipliers σ lam1 lam2 y
        (spatialJetPair (2 + 2) 1 (packPhase φ π) y +
          s • (Pi.single (Fin.natAdd 2 β) (Pi.single k (1 : ℝ)), 0))) = fun s ↦
        amTotalHamWithMultipliers σ lam1 lam2 y (spatialJetPair (2 + 2) 1 (packPhase φ π) y) +
          s * (if k = 0 then (if β = 0 then lam1 y else lam2 y) else 0) := funext fun s ↦ by
      simp only [amTotalHamWithMultipliers_def, amBaseHamDensity_def, smearConstraintDensity_def,
        amConstraints_zero_apply, amConstraints_one_apply, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_zero, add_zero]
      have hne0 : ∀ γ : Fin 2, Fin.castAdd 2 γ ≠ Fin.natAdd 2 β := fun γ ↦
        Fin.ne_of_val_ne (by simp; omega)
      simp only [Pi.single_eq_of_ne (hne0 0), Pi.single_eq_of_ne (hne0 1), Pi.zero_apply,
        mul_zero, add_zero]
      fin_cases β <;> fin_cases k <;> simp <;> ring
    rw [hlin]
    exact am_hasDerivAt_aff _ _
  have hr : ∀ y k, spatialPartialRefl (amTotalHamWithMultipliers σ lam1 lam2 y)
      (spatialJetPair (2 + 2) 1 (packPhase φ π) y) (Fin.natAdd 2 β) k = 0 := fun y k ↦ by
    rw [spatialPartialRefl_def]
    refine am_fderiv_of_line ((hd y) _) ?_
    have hconst : (fun s : ℝ ↦ amTotalHamWithMultipliers σ lam1 lam2 y
        (spatialJetPair (2 + 2) 1 (packPhase φ π) y +
          s • (0, Pi.single (Fin.natAdd 2 β) (Pi.single k (1 : ℝ))))) = fun _ ↦
        amTotalHamWithMultipliers σ lam1 lam2 y
          (spatialJetPair (2 + 2) 1 (packPhase φ π) y) := funext fun s ↦ by
      simp only [amTotalHamWithMultipliers_def, amBaseHamDensity_def, smearConstraintDensity_def,
        amConstraints_zero_apply, amConstraints_one_apply, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_zero, add_zero]
      have hne0 : ∀ γ : Fin 2, Fin.castAdd 2 γ ≠ Fin.natAdd 2 β := fun γ ↦
        Fin.ne_of_val_ne (by simp; omega)
      simp only [Pi.single_eq_of_ne (hne0 0), Pi.single_eq_of_ne (hne0 1), Pi.zero_apply,
        mul_zero, add_zero]
    rw [hconst]
    exact hasDerivAt_const 0 _
  rw [genFuncDerivPiNonAut_def, genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def,
    genFuncDerivNonAutReflected_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
    iteratedDeriv_zero, hl, hr, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, am_iterDeriv_zero_fun, mul_zero, add_zero]

/-- Total-Hamiltonian involution `{I₁, H_total} = 0`, `{I₂, H_total} = 0`, `{I₃, H_total} = 0`
at the Dirac–Bergmann multipliers `(amLambda1 σ φ, amLambda2 σ φ)` (line 370). -/
theorem genPoissonBracketNonAut_amIntegrals_amTotalHam (σ : ℝ)
    (φ : 𝓢(ℝ, Fin 2 → ℝ)) (π : ℝ → Fin 2 → ℝ) :
    genPoissonBracketNonAut (n := 1) (fun _ ↦ liftPhiDensity (by decide : 0 ≤ 1) amIntegral1Real)
      (amTotalHamWithMultipliers σ (amLambda1 σ φ) (amLambda2 σ φ)) φ π = 0 ∧
    genPoissonBracketNonAut (n := 1) (fun _ ↦ liftPhiDensity (by decide : 1 ≤ 1) amIntegral2Real)
      (amTotalHamWithMultipliers σ (amLambda1 σ φ) (amLambda2 σ φ)) φ π = 0 ∧
    genPoissonBracketNonAut (n := 1)
      (fun _ ↦ liftPhiDensity (by decide : 1 ≤ 1) (amIntegral3Real σ))
      (amTotalHamWithMultipliers σ (amLambda1 σ φ) (amLambda2 σ φ)) φ π = 0 := by
  have hd1 : Differentiable ℝ amIntegral1Real :=
    contDiff_amIntegral1Real.differentiable (by simp)
  have hd2 : Differentiable ℝ amIntegral2Real :=
    contDiff_amIntegral2Real.differentiable (by simp)
  have hd3 : Differentiable ℝ (amIntegral3Real σ) :=
    (contDiff_amIntegral3Real σ).differentiable (by simp)
  have hpiT := amTotalHamWithMultipliers_gfdPi σ (amLambda1 σ φ) (amLambda2 σ φ) φ π
  refine ⟨?_, ?_, ?_⟩
  · rw [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def]
    simp_rw [← genFuncDerivPi_eq_nonAut, ← genFuncDerivPhi_eq_nonAut,
      genFuncDerivPi_liftPhiDensity (by decide : 0 ≤ 1) hd1, zero_mul, sub_zero,
      genFuncDerivPhi_liftPhiDensity (by decide : 0 ≤ 1) hd1, genFuncDeriv_amIntegral1Real, hpiT]
    exact involution_I1_integral_zero σ φ
  · rw [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def]
    simp_rw [← genFuncDerivPi_eq_nonAut, ← genFuncDerivPhi_eq_nonAut,
      genFuncDerivPi_liftPhiDensity (by decide : 1 ≤ 1) hd2, zero_mul, sub_zero,
      genFuncDerivPhi_liftPhiDensity (by decide : 1 ≤ 1) hd2,
      genFuncDeriv_amIntegral2Real (φ.smooth 1), hpiT]
    exact involution_I2_integral_zero σ φ
  · rw [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def]
    simp_rw [← genFuncDerivPi_eq_nonAut, ← genFuncDerivPhi_eq_nonAut,
      genFuncDerivPi_liftPhiDensity (by decide : 1 ≤ 1) hd3, zero_mul, sub_zero,
      genFuncDerivPhi_liftPhiDensity (by decide : 1 ≤ 1) hd3, hpiT]
    have hphi3 : ∀ x (α : Fin 2), genFuncDeriv (amIntegral3Real σ) φ x α =
        if α = 0 then -2 * amLambda2 σ φ (-x) else 2 * amLambda1 σ φ (-x) := fun x α ↦ by
      fin_cases α
      · exact genFuncDeriv_amIntegral3Real_zero σ (φ.smooth 2) x
      · exact genFuncDeriv_amIntegral3Real_one σ (φ.smooth 2) x
    simp_rw [hphi3]
    exact involution_I3_integral_zero σ φ

/-! ### 4. Concrete `sechSoliton` and `asymSchwartz` Non-Vacuity Witnesses -/

/-- Exact standing-wave soliton `(sech x cos t, -sech x sin t)` packaged as a Schwartz map
`𝓢(ℝ, Fin 2 → ℝ)`. -/
def sechRealSchwartz (t : ℝ) : 𝓢(ℝ, Fin 2 → ℝ) :=
  sechSchwartz.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ ![Real.cos t, -Real.sin t])

@[simp] theorem sechRealSchwartz_apply (t x : ℝ) :
    sechRealSchwartz t x = sechSolitonRealField x t := by
  ext α; fin_cases α <;>
    simp [sechRealSchwartz, sechSolitonRealField_zero, sechSolitonRealField_one,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

/-- Non-parity-symmetric two-component field `(asymSchwartz x cos t, -asymSchwartz x sin t)`
packaged as a Schwartz map `𝓢(ℝ, Fin 2 → ℝ)`. -/
def asymRealSchwartz (t : ℝ) : 𝓢(ℝ, Fin 2 → ℝ) :=
  asymSchwartz.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ ![Real.cos t, -Real.sin t])

@[simp] theorem asymRealSchwartz_apply (t x : ℝ) :
    asymRealSchwartz t x = asymField x t := by
  ext α; fin_cases α <;>
    simp [asymRealSchwartz, asymField_zero, asymField_one,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

/-- Strictly positive first integral of motion `I₁(sechSoliton · t) = ∫ sech² > 0`. -/
theorem sechSoliton_amIntegral1Complex_eq_integral_sech_sq (t : ℝ) :
    (∫ x : ℝ, amIntegral1Complex (complexSpatialJetPair 0 (fun y ↦ sechSoliton y t) x)) =
      ((∫ x : ℝ, sech x ^ 2 : ℝ) : ℂ) := by
  have hpt : (fun x : ℝ ↦
      amIntegral1Complex (complexSpatialJetPair 0 (fun y ↦ sechSoliton y t) x)) =
      fun x ↦ ((sech x ^ 2 : ℝ) : ℂ) := funext fun x ↦ by
    simp only [amIntegral1Complex_def, complexSpatialJetPair_fst, complexSpatialJetPair_snd,
      complexSpatialJet_apply, Fin.val_zero, iteratedDeriv_zero, sechSoliton_def, sech_neg,
      RCLike.star_def, map_mul, Complex.conj_ofReal]
    have hexp : Complex.exp (-Complex.I * (t : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (-Complex.I * (t : ℂ))) = (1 : ℂ) := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      rw [show -Complex.I * (t : ℂ) + -(-Complex.I) * (t : ℂ) = 0 by ring, Complex.exp_zero]
    calc ((sech x : ℂ) * Complex.exp (-Complex.I * t)) *
          ((sech x : ℂ) * (starRingEnd ℂ) (Complex.exp (-Complex.I * t)))
        = (sech x : ℂ) ^ 2 * (Complex.exp (-Complex.I * (t : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (-Complex.I * (t : ℂ)))) := by ring
      _ = ((sech x ^ 2 : ℝ) : ℂ) := by rw [hexp, mul_one]; push_cast; ring
  rw [hpt]; exact integral_ofReal

theorem sechSoliton_amIntegral1Complex_pos (t : ℝ) :
    0 < (∫ x : ℝ, amIntegral1Complex (complexSpatialJetPair 0 (fun y ↦ sechSoliton y t) x)).re := by
  rw [sechSoliton_amIntegral1Complex_eq_integral_sech_sq t, Complex.ofReal_re]
  exact integral_sech_sq_pos

/-- Complete non-vacuity witness for the focusing AM (`σ = -1`) `sechSoliton`: lies on the
constraint surface, solves all four real Hamilton equations, and has `I₁, I₂, I₃` in involution
with `H_AM` while `I₁ > 0`. -/
theorem sechSoliton_involution_witness (σ t : ℝ) :
    OnConstraintSurface amConstraints (sechRealSchwartz t) (fun y ↦ sechSolitonMomentum y t) ∧
    (∫ x : ℝ, amHamWithMomenta σ (spatialJetPair (2 + 2) 2
        (packPhase (sechRealSchwartz t) (fun y ↦ sechSolitonMomentum y t)) x)) =
      (∫ x : ℝ, amReducedHamReal σ (spatialJetPair 2 1 (sechRealSchwartz t) x)) ∧
    genPoissonBracket (liftPhiDensity (by decide : 0 ≤ 2) amIntegral1Real)
      (amHamWithMomenta σ) (sechRealSchwartz t) (fun y ↦ sechSolitonMomentum y t) = 0 ∧
    genPoissonBracket (liftPhiDensity (by decide : 1 ≤ 2) amIntegral2Real)
      (amHamWithMomenta σ) (sechRealSchwartz t) (fun y ↦ sechSolitonMomentum y t) = 0 ∧
    genPoissonBracket (liftPhiDensity (by decide : 1 ≤ 2) (amIntegral3Real σ))
      (amHamWithMomenta σ) (sechRealSchwartz t) (fun y ↦ sechSolitonMomentum y t) = 0 := by
  have hc : OnConstraintSurface amConstraints (sechRealSchwartz t)
      (fun y ↦ sechSolitonMomentum y t) := by
    rw [show (⇑(sechRealSchwartz t) : ℝ → Fin 2 → ℝ) = fun y ↦ sechSolitonRealField y t from
      funext (sechRealSchwartz_apply t)]
    exact sechSoliton_onConstraintSurface t
  exact ⟨hc,
    integral_amHamWithMomenta_eq_amReducedHamReal σ (sechRealSchwartz t) hc,
    genPoissonBracket_amIntegral1Real_amHamWithMomenta σ (sechRealSchwartz t) _,
    genPoissonBracket_amIntegral2Real_amHamWithMomenta σ (sechRealSchwartz t) _,
    genPoissonBracket_amIntegral3Real_amHamWithMomenta σ (sechRealSchwartz t) _⟩

/-- Non-parity-symmetric Schwartz witness (`asymRealSchwartz`) demonstrating non-triviality of the
involution and separation of local vs. reflected norms (`asymField_normSq_neg_ne`). -/
theorem asymField_involution_witness (σ t : ℝ) :
    asymRealSchwartz t (-1) 0 ^ 2 + asymRealSchwartz t (-1) 1 ^ 2 ≠
      asymRealSchwartz t 1 0 ^ 2 + asymRealSchwartz t 1 1 ^ 2 ∧
    genPoissonBracket (liftPhiDensity (by decide : 0 ≤ 2) amIntegral1Real)
      (amHamWithMomenta σ) (asymRealSchwartz t) 0 = 0 ∧
    genPoissonBracket (liftPhiDensity (by decide : 1 ≤ 2) amIntegral2Real)
      (amHamWithMomenta σ) (asymRealSchwartz t) 0 = 0 ∧
    genPoissonBracket (liftPhiDensity (by decide : 1 ≤ 2) (amIntegral3Real σ))
      (amHamWithMomenta σ) (asymRealSchwartz t) 0 = 0 := by
  simp only [asymRealSchwartz_apply]
  exact ⟨asymField_normSq_neg_ne t,
    genPoissonBracket_amIntegral1Real_amHamWithMomenta σ (asymRealSchwartz t) 0,
    genPoissonBracket_amIntegral2Real_amHamWithMomenta σ (asymRealSchwartz t) 0,
    genPoissonBracket_amIntegral3Real_amHamWithMomenta σ (asymRealSchwartz t) 0⟩

end Papers.arxiv_2609_22066
