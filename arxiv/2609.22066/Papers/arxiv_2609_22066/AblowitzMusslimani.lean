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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2609_22066.JetSpaces
public import Papers.arxiv_2609_22066.NonlocalCalculus
public import Papers.arxiv_2609_22066.FunctionalDerivative
public import Papers.arxiv_2609_22066.HamiltonianFormalism
public import Papers.arxiv_2609_22066.DiracBergmann
public import Papers.arxiv_2609_22066.ExactSolitons

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hamiltonian Formalism of the Ablowitz–Musslimani Equation

Formalizes Section 3 (lines 197–336) of Pazarci, Ghazanfari, and
Gahramanov (`arXiv:2609.22066v1`) on the Ablowitz–Musslimani (AM) nonlocal nonlinear Schrödinger
equation, including its complex and real Lagrangians, Dirac–Bergmann constraints, total and
reduced Hamiltonians, real Hamilton equations, and exact `sechSoliton` solution witness under
standard Lean axioms (lines 337–384 continue in `AblowitzMusslimaniIntegrals`).

## Main declarations

* `Papers.arxiv_2609_22066.amComplexPDE`, `Papers.arxiv_2609_22066.amEomPsi`,
  `Papers.arxiv_2609_22066.amEomPhi`, `Papers.arxiv_2609_22066.amComplexPDE_eq_zero_iff`: AM
  nonlocal NLS equation and real component decomposition.
* `Papers.arxiv_2609_22066.amComplexLag`, `Papers.arxiv_2609_22066.amRealLag`,
  `Papers.arxiv_2609_22066.generalizedEulerLagrange_amRealLag_zero`,
  `Papers.arxiv_2609_22066.generalizedEulerLagrange_amRealLag_one`: complex/real AM
  Lagrangians and generalized Euler–Lagrange equations.
* `Papers.arxiv_2609_22066.amConstraints`, `Papers.arxiv_2609_22066.amBaseHamDensity`,
  `Papers.arxiv_2609_22066.amTotalHamWithMultipliers`, `Papers.arxiv_2609_22066.amLambda1`,
  `Papers.arxiv_2609_22066.amLambda2`, `Papers.arxiv_2609_22066.amMultipliers_unique_iff`:
  Dirac–Bergmann primary constraints and multiplier uniqueness.
* `Papers.arxiv_2609_22066.amHamWithMomenta`,
  `Papers.arxiv_2609_22066.momentum_hamilton_eom_reduction`,
  `Papers.arxiv_2609_22066.amReducedHamReal`, `Papers.arxiv_2609_22066.amReducedHamComplex`,
  `Papers.arxiv_2609_22066.sechSoliton_real_hamilton_eoms`: Hamilton equations, reduced
  Hamiltonians, and `sechSoliton` witness.

## Source correspondence

Section 3 (lines 197–336) of
`article_arxiv.tex` (`arXiv:2609.22066v1`).

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2609_22066

private lemma fin_ne : ((0 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 0) ∧
    ((0 : Fin (1 + 1)) ≠ 1 ∧ (1 : Fin (1 + 1)) ≠ 0) ∧
    ((0 : Fin (2 + 1)) ≠ 1 ∧ (0 : Fin (2 + 1)) ≠ 2 ∧ (1 : Fin (2 + 1)) ≠ 0 ∧
      (1 : Fin (2 + 1)) ≠ 2 ∧ (2 : Fin (2 + 1)) ≠ 0 ∧ (2 : Fin (2 + 1)) ≠ 1) ∧
    ((0 : Fin (2 + 2)) ≠ 1 ∧ (0 : Fin (2 + 2)) ≠ 2 ∧ (0 : Fin (2 + 2)) ≠ 3 ∧
      (1 : Fin (2 + 2)) ≠ 0 ∧ (1 : Fin (2 + 2)) ≠ 2 ∧ (1 : Fin (2 + 2)) ≠ 3 ∧
      (2 : Fin (2 + 2)) ≠ 0 ∧ (2 : Fin (2 + 2)) ≠ 1 ∧ (2 : Fin (2 + 2)) ≠ 3 ∧
      (3 : Fin (2 + 2)) ≠ 0 ∧ (3 : Fin (2 + 2)) ≠ 1 ∧ (3 : Fin (2 + 2)) ≠ 2) := by decide
private lemma fin4_idx : (Fin.castAdd 2 (0 : Fin 2) = 0) ∧ (Fin.castAdd 2 (1 : Fin 2) = 1) ∧
    (Fin.natAdd 2 (0 : Fin 2) = 2) ∧ (Fin.natAdd 2 (1 : Fin 2) = 3) := by decide
private lemma packPhase_0 (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    packPhase φ π x 0 = φ x 0 := packPhase_castAdd φ π x 0
private lemma packPhase_1 (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    packPhase φ π x 1 = φ x 1 := packPhase_castAdd φ π x 1
private lemma packPhase_2 (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    packPhase φ π x 2 = π x 0 := packPhase_natAdd φ π x 0
private lemma packPhase_3 (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    packPhase φ π x 3 = π x 1 := packPhase_natAdd φ π x 1
private lemma spatialIterDeriv_packPhase_0 (k : ℕ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) 0 x = spatialIterDeriv k φ 0 x := by
  simp only [spatialIterDeriv_def, packPhase_0]
private lemma spatialIterDeriv_packPhase_1 (k : ℕ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) 1 x = spatialIterDeriv k φ 1 x := by
  simp only [spatialIterDeriv_def, packPhase_1]

/-! ### 1. AM Equation and Real Two-Component Decomposition -/

/-- Ablowitz–Musslimani (AM) nonlocal NLS operator. -/
def amComplexPDE (σ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ q x s) t - iteratedDeriv 2 (fun y ↦ q y t) x +
    2 * (σ : ℂ) * q x t ^ 2 * star (q (-x) t)
theorem amComplexPDE_def (σ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    amComplexPDE σ q x t = Complex.I * deriv (fun s ↦ q x s) t -
      iteratedDeriv 2 (fun y ↦ q y t) x + 2 * (σ : ℂ) * q x t ^ 2 * star (q (-x) t) := (rfl)

/-- Real coupled equation (Eq. (23)) for `(φ, ψ) = (u · 0, u · 1)`. -/
def amEomPsi (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u 1 x t + spaceIterDeriv 2 u 0 x t - 2 * σ * (u x t 0 ^ 2 * u (-x) t 0 +
    2 * u x t 0 * u x t 1 * u (-x) t 1 - u x t 1 ^ 2 * u (-x) t 0)
theorem amEomPsi_def (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    amEomPsi σ u x t = timeDeriv u 1 x t + spaceIterDeriv 2 u 0 x t - 2 * σ *
      (u x t 0 ^ 2 * u (-x) t 0 + 2 * u x t 0 * u x t 1 * u (-x) t 1 -
        u x t 1 ^ 2 * u (-x) t 0) := (rfl)

/-- Real coupled equation (Eq. (24)) for `(φ, ψ) = (u · 0, u · 1)`. -/
def amEomPhi (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u 0 x t - spaceIterDeriv 2 u 1 x t + 2 * σ * (-(u x t 0 ^ 2 * u (-x) t 1) +
    2 * u x t 0 * u x t 1 * u (-x) t 0 + u x t 1 ^ 2 * u (-x) t 1)
theorem amEomPhi_def (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    amEomPhi σ u x t = timeDeriv u 0 x t - spaceIterDeriv 2 u 1 x t + 2 * σ *
      (-(u x t 0 ^ 2 * u (-x) t 1) + 2 * u x t 0 * u x t 1 * u (-x) t 0 +
        u x t 1 ^ 2 * u (-x) t 1) := (rfl)

private lemma deriv_complex_re_im {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    (deriv f t).re = deriv (fun s ↦ (f s).re) t ∧
      (deriv f t).im = deriv (fun s ↦ (f s).im) t :=
  ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm,
   (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm⟩

private lemma amComplexPDE_parts (σ : ℝ) {q : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ q x s) t) (hx : ContDiff ℝ 2 (fun y ↦ q y t)) :
    (amComplexPDE σ q x t).re =
        -amEomPsi σ (fun y s ↦ complexFieldToRealPair (fun z ↦ q z s) y) x t ∧
      (amComplexPDE σ q x t).im =
        amEomPhi σ (fun y s ↦ complexFieldToRealPair (fun z ↦ q z s) y) x t := by
  have hdt := deriv_complex_re_im ht
  have hr : (fun y ↦ (deriv (fun z ↦ q z t) y).re) = deriv (fun y ↦ (q y t).re) :=
    funext fun y ↦ (deriv_complex_re_im (hx.differentiable (by decide) y)).1
  have hi : (fun y ↦ (deriv (fun z ↦ q z t) y).im) = deriv (fun y ↦ (q y t).im) :=
    funext fun y ↦ (deriv_complex_re_im (hx.differentiable (by decide) y)).2
  have hdx := deriv_complex_re_im (by
    simpa only [iteratedDeriv_one] using hx.differentiable_iteratedDeriv 1 (by norm_num) x)
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)] at hdx
  rw [hr, ← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)] at hdx
  rw [hi, ← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)] at hdx
  change (iteratedDeriv 2 (fun y ↦ q y t) x).re = iteratedDeriv 2 (fun y ↦ (q y t).re) x ∧
    (iteratedDeriv 2 (fun y ↦ q y t) x).im = iteratedDeriv 2 (fun y ↦ (q y t).im) x at hdx
  constructor <;>
  · simp only [amComplexPDE_def, amEomPsi_def, amEomPhi_def, timeDeriv_def, spaceIterDeriv_def,
      pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, RCLike.star_def, Complex.conj_re, Complex.conj_im,
      complexFieldToRealPair_zero, complexFieldToRealPair_one, hdt.1, hdt.2, hdx.1, hdx.2]; ring

/-- Real and imaginary parts and zero equivalence for `amComplexPDE`. -/
theorem amComplexPDE_re (σ : ℝ) {q : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ q x s) t) (hx : ContDiff ℝ 2 (fun y ↦ q y t)) :
    (amComplexPDE σ q x t).re =
      -amEomPsi σ (fun y s ↦ complexFieldToRealPair (fun z ↦ q z s) y) x t :=
  (amComplexPDE_parts σ ht hx).1
theorem amComplexPDE_im (σ : ℝ) {q : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ q x s) t) (hx : ContDiff ℝ 2 (fun y ↦ q y t)) :
    (amComplexPDE σ q x t).im =
      amEomPhi σ (fun y s ↦ complexFieldToRealPair (fun z ↦ q z s) y) x t :=
  (amComplexPDE_parts σ ht hx).2
theorem amComplexPDE_eq_zero_iff (σ : ℝ) {q : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ q x s) t) (hx : ContDiff ℝ 2 (fun y ↦ q y t)) :
    amComplexPDE σ q x t = 0 ↔
      amEomPsi σ (fun y s ↦ complexFieldToRealPair (fun z ↦ q z s) y) x t = 0 ∧
      amEomPhi σ (fun y s ↦ complexFieldToRealPair (fun z ↦ q z s) y) x t = 0 := by
  rw [Complex.ext_iff, amComplexPDE_re σ ht hx, amComplexPDE_im σ ht hx]; simp

/-! ### 2. Complex and Real AM Lagrangians -/

/-- Complex AM Lagrangian density (Section 3, lines 211–214). -/
def amComplexLag (σ : ℝ) (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) : ℂ :=
  -(Complex.I / 4) * (star p.2.1 * p.1.2 0 - p.2.1 * star (p.1.2 0) + star p.1.1 * p.2.2 0 -
    p.1.1 * star (p.2.2 0)) - (1 / 2 : ℂ) * (p.1.2 1 * star (p.2.2 1) + p.2.2 1 * star (p.1.2 1) -
      (σ : ℂ) * (p.2.2 0 ^ 2 * star (p.1.2 0) ^ 2 + p.1.2 0 ^ 2 * star (p.2.2 0) ^ 2))
theorem amComplexLag_def (σ : ℝ) (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) :
    amComplexLag σ p = -(Complex.I / 4) * (star p.2.1 * p.1.2 0 - p.2.1 * star (p.1.2 0) +
      star p.1.1 * p.2.2 0 - p.1.1 * star (p.2.2 0)) - (1 / 2 : ℂ) * (p.1.2 1 * star (p.2.2 1) +
        p.2.2 1 * star (p.1.2 1) - (σ : ℂ) * (p.2.2 0 ^ 2 * star (p.1.2 0) ^ 2 +
          p.1.2 0 ^ 2 * star (p.2.2 0) ^ 2)) := (rfl)

/-- Real AM Lagrangian density (Section 3, lines 226–231). -/
def amRealLag (σ : ℝ) (p : FieldJet 2 1 × FieldJet 2 1) : ℝ :=
  (1 / 2 : ℝ) * (p.1.1 0 * p.2.2 1 0 + p.2.1 0 * p.1.2 1 0 - p.1.2 0 0 * p.2.1 1 -
    p.2.2 0 0 * p.1.1 1) - p.1.2 0 1 * p.2.2 0 1 - p.1.2 1 1 * p.2.2 1 1 + σ *
    ((p.1.2 0 0 ^ 2 - p.1.2 1 0 ^ 2) * (p.2.2 0 0 ^ 2 - p.2.2 1 0 ^ 2) +
      4 * p.1.2 0 0 * p.1.2 1 0 * p.2.2 0 0 * p.2.2 1 0)
theorem amRealLag_def (σ : ℝ) (p : FieldJet 2 1 × FieldJet 2 1) :
    amRealLag σ p = (1 / 2 : ℝ) * (p.1.1 0 * p.2.2 1 0 + p.2.1 0 * p.1.2 1 0 -
      p.1.2 0 0 * p.2.1 1 - p.2.2 0 0 * p.1.1 1) - p.1.2 0 1 * p.2.2 0 1 -
      p.1.2 1 1 * p.2.2 1 1 + σ * ((p.1.2 0 0 ^ 2 - p.1.2 1 0 ^ 2) *
        (p.2.2 0 0 ^ 2 - p.2.2 1 0 ^ 2) + 4 * p.1.2 0 0 * p.1.2 1 0 * p.2.2 0 0 * p.2.2 1 0) :=
  (rfl)

/-- Map a complex space-time 1-jet pair to its real two-component form. -/
def complexFieldJetPairToReal (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) :
    FieldJet 2 1 × FieldJet 2 1 :=
  ((fun α : Fin 2 ↦ if α = 0 then p.1.1.re else p.1.1.im,
      fun α k ↦ if α = 0 then (p.1.2 k).re else (p.1.2 k).im),
   (fun α : Fin 2 ↦ if α = 0 then p.2.1.re else p.2.1.im,
      fun α k ↦ if α = 0 then (p.2.2 k).re else (p.2.2 k).im))
theorem complexFieldJetPairToReal_def
    (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) :
    complexFieldJetPairToReal p = ((fun α : Fin 2 ↦ if α = 0 then p.1.1.re else p.1.1.im,
        fun α k ↦ if α = 0 then (p.1.2 k).re else (p.1.2 k).im),
      (fun α : Fin 2 ↦ if α = 0 then p.2.1.re else p.2.1.im,
        fun α k ↦ if α = 0 then (p.2.2 k).re else (p.2.2 k).im)) := (rfl)

/-- Real equivalence and smoothness of `amComplexLag` and `amRealLag`. -/
theorem amComplexLag_eq_ofReal (σ : ℝ)
    (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) :
    amComplexLag σ p = (amRealLag σ (complexFieldJetPairToReal p) : ℂ) := by
  rw [amComplexLag_def, amRealLag_def, complexFieldJetPairToReal_def]
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    RCLike.star_def, Complex.conj_re, Complex.conj_im, sq, ite_true] <;> (norm_num; ring)
@[simp] theorem amComplexLag_im_eq_zero (σ : ℝ)
    (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) :
    (amComplexLag σ p).im = 0 := by rw [amComplexLag_eq_ofReal, Complex.ofReal_im]
theorem contDiff_amRealLag (σ : ℝ) : ContDiff ℝ ∞ (amRealLag σ) := by
  change ContDiff ℝ ∞ (fun p : FieldJet 2 1 × FieldJet 2 1 ↦ amRealLag σ p)
  simp only [amRealLag_def]; fun_prop

/-! ### 3. Directional-Derivative Helpers & Generalized Euler–Lagrange -/

private lemma fderiv_apply_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (p + s • v)) d 0) : fderiv ℝ f p v = d :=
  ((by simpa using hf.hasFDerivAt : HasFDerivAt f _ (p + (0 : ℝ) • v)).comp_hasDerivAt 0 (by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)).unique hd
private lemma hasDerivAt_aff (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
private lemma hasDerivAt_bilin (a b da db : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (a + s * da) * (b + s * db)) (da * b + a * db) 0 :=
  ((hasDerivAt_aff a da).mul (hasDerivAt_aff b db)).congr_deriv (by simp)
private def dQuartic (a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁ : ℝ) : ℝ :=
  2 * (a₀ * (b₀ ^ 2 - b₁ ^ 2) + 2 * a₁ * b₀ * b₁) * da₀ +
  2 * (-a₁ * (b₀ ^ 2 - b₁ ^ 2) + 2 * a₀ * b₀ * b₁) * da₁ +
  2 * (b₀ * (a₀ ^ 2 - a₁ ^ 2) + 2 * a₀ * a₁ * b₁) * db₀ +
  2 * (-b₁ * (a₀ ^ 2 - a₁ ^ 2) + 2 * a₀ * a₁ * b₀) * db₁
private lemma hasDerivAt_quartic (a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((a₀ + s * da₀) ^ 2 - (a₁ + s * da₁) ^ 2) *
        ((b₀ + s * db₀) ^ 2 - (b₁ + s * db₁) ^ 2) +
        4 * (a₀ + s * da₀) * (a₁ + s * da₁) * (b₀ + s * db₀) * (b₁ + s * db₁))
      (dQuartic a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁) 0 := by
  let L := hasDerivAt_aff
  exact (((((L a₀ da₀).pow 2).sub ((L a₁ da₁).pow 2)).mul
    (((L b₀ db₀).pow 2).sub ((L b₁ db₁).pow 2))).add
    ((((((L a₀ da₀).const_mul 4).mul (L a₁ da₁)).mul (L b₀ db₀)).mul (L b₁ db₁))))
    |>.congr_deriv (by simp [dQuartic]; ring)

private lemma fderiv_amRealLag_apply (σ : ℝ) (p v : FieldJet 2 1 × FieldJet 2 1) :
    fderiv ℝ (amRealLag σ) p v = (1 / 2 : ℝ) * (v.1.1 0 * p.2.2 1 0 + p.1.1 0 * v.2.2 1 0 +
      v.2.1 0 * p.1.2 1 0 + p.2.1 0 * v.1.2 1 0 - v.1.2 0 0 * p.2.1 1 - p.1.2 0 0 * v.2.1 1 -
      v.2.2 0 0 * p.1.1 1 - p.2.2 0 0 * v.1.1 1) - (v.1.2 0 1 * p.2.2 0 1 +
      p.1.2 0 1 * v.2.2 0 1) - (v.1.2 1 1 * p.2.2 1 1 + p.1.2 1 1 * v.2.2 1 1) +
      σ * dQuartic (p.1.2 0 0) (p.1.2 1 0) (p.2.2 0 0) (p.2.2 1 0)
        (v.1.2 0 0) (v.1.2 1 0) (v.2.2 0 0) (v.2.2 1 0) := by
  refine fderiv_apply_eq_of_hasDerivAt ((contDiff_amRealLag σ).differentiable (by simp) p) ?_
  have hkin := ((((hasDerivAt_bilin (p.1.1 0) (p.2.2 1 0) (v.1.1 0) (v.2.2 1 0)).add
    (hasDerivAt_bilin (p.2.1 0) (p.1.2 1 0) (v.2.1 0) (v.1.2 1 0))).sub
    (hasDerivAt_bilin (p.1.2 0 0) (p.2.1 1) (v.1.2 0 0) (v.2.1 1))).sub
    (hasDerivAt_bilin (p.2.2 0 0) (p.1.1 1) (v.2.2 0 0) (v.1.1 1))).const_mul (1 / 2 : ℝ)
  have hgrad := (hasDerivAt_bilin (p.1.2 0 1) (p.2.2 0 1) (v.1.2 0 1) (v.2.2 0 1)).add
    (hasDerivAt_bilin (p.1.2 1 1) (p.2.2 1 1) (v.1.2 1 1) (v.2.2 1 1))
  have htot := (hkin.sub hgrad).add ((hasDerivAt_quartic (p.1.2 0 0) (p.1.2 1 0)
    (p.2.2 0 0) (p.2.2 1 0) (v.1.2 0 0) (v.1.2 1 0) (v.2.2 0 0) (v.2.2 1 0)).const_mul σ)
  refine (htot.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  simp only [amRealLag_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma deriv_spaceIterDeriv_one_neg {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (α : Fin 2) (x t : ℝ) :
    deriv (fun y ↦ spaceIterDeriv 1 u α (-y) t) x = -spaceIterDeriv 2 u α (-x) t := by
  have hc1 : ContDiff ℝ 1 (fun y : ℝ ↦ spaceIterDeriv 1 u α y t) :=
    (contDiff_spaceIterDeriv (k := 1) (m := 1) (by simpa [one_add_one_eq_two] using hu) α).comp
      (contDiff_id.prodMk contDiff_const)
  simpa only [Function.comp_def, ← spaceIterDeriv_succ 1, mul_neg, mul_one] using
    ((hc1.differentiable one_ne_zero (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).deriv

/-- Generalized Euler–Lagrange equations for `amRealLag σ` (`-2 * amEomPsi` and
`2 * amEomPhi`). -/
theorem generalizedEulerLagrange_amRealLag_zero (σ : ℝ) {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrange (amRealLag σ) u x t 0 = -2 * amEomPsi σ u (-x) t := by
  rw [generalizedEulerLagrange_def, eulerLagrangeLocal_def, eulerLagrangeReflected_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, neg_one_mul, iteratedDeriv_zero,
    iteratedDeriv_one, partialVelLoc_def, partialVelRefl_def, partialJetLoc_def,
    partialJetRefl_def, fderiv_amRealLag_apply, dQuartic, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, Pi.single_apply, fin_ne, ↓reduceIte, spaceTimeJetPair_fst, spaceTimeJetPair_snd,
    spaceTimeJet_fst, spaceTimeJet_snd, spaceIterDeriv_zero, neg_neg, zero_mul, mul_zero,
    add_zero, sub_zero, zero_sub, zero_add, mul_one, deriv.fun_neg, deriv_const_mul_field,
    deriv_spaceIterDeriv_one_neg hu, ← spaceIterDeriv_succ 1, amEomPsi_def, timeDeriv_def]; ring

theorem generalizedEulerLagrange_amRealLag_one (σ : ℝ) {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrange (amRealLag σ) u x t 1 = 2 * amEomPhi σ u (-x) t := by
  rw [generalizedEulerLagrange_def, eulerLagrangeLocal_def, eulerLagrangeReflected_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, neg_one_mul, iteratedDeriv_zero,
    iteratedDeriv_one, partialVelLoc_def, partialVelRefl_def, partialJetLoc_def,
    partialJetRefl_def, fderiv_amRealLag_apply, dQuartic, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, Pi.single_apply, fin_ne, ↓reduceIte, spaceTimeJetPair_fst, spaceTimeJetPair_snd,
    spaceTimeJet_fst, spaceTimeJet_snd, spaceIterDeriv_zero, neg_neg, zero_mul, mul_zero,
    add_zero, sub_zero, zero_sub, zero_add, mul_one, deriv.fun_neg, deriv_const_mul_field,
    deriv_spaceIterDeriv_one_neg hu, ← spaceIterDeriv_succ 1, amEomPhi_def, timeDeriv_def]; ring

/-- Reflected generalized Euler–Lagrange equations and equivalence with
Eqs. (23)–(24). -/
theorem generalizedEulerLagrangeRefl_amRealLag_zero (σ : ℝ) {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrangeRefl (amRealLag σ) u x t 0 = -2 * amEomPsi σ u x t := by
  rw [generalizedEulerLagrangeRefl_eq_neg, generalizedEulerLagrange_amRealLag_zero σ hu, neg_neg]
theorem generalizedEulerLagrangeRefl_amRealLag_one (σ : ℝ) {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrangeRefl (amRealLag σ) u x t 1 = 2 * amEomPhi σ u x t := by
  rw [generalizedEulerLagrangeRefl_eq_neg, generalizedEulerLagrange_amRealLag_one σ hu, neg_neg]
theorem forall_generalizedEulerLagrangeRefl_amRealLag_eq_zero_iff (σ : ℝ)
    {u : ℝ → ℝ → Fin 2 → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    (∀ (x : ℝ) (α : Fin 2), generalizedEulerLagrangeRefl (amRealLag σ) u x t α = 0) ↔
      (∀ x : ℝ, amEomPsi σ u x t = 0 ∧ amEomPhi σ u x t = 0) := by
  refine ⟨fun h x ↦ ?_, fun h x α ↦ ?_⟩
  · have h0 := h x 0; have h1 := h x 1
    rw [generalizedEulerLagrangeRefl_amRealLag_zero σ hu] at h0
    rw [generalizedEulerLagrangeRefl_amRealLag_one σ hu] at h1
    exact ⟨by linarith, by linarith⟩
  · fin_cases α
    · rw [Fin.zero_eta, generalizedEulerLagrangeRefl_amRealLag_zero σ hu, (h x).1, mul_zero]
    · rw [Fin.mk_one, generalizedEulerLagrangeRefl_amRealLag_one σ hu, (h x).2, mul_zero]

/-! ### 4. Velocity Hessian, Primary Constraints, and Dirac–Bergmann Consistency -/

private lemma amRealLag_affineVel (σ : ℝ) (v₁ v₂ : Fin 2 → ℝ) (s₁ s₂ : SpatialJet 2 1) :
    amRealLag σ ((v₁, s₁), (v₂, s₂)) =
      (-s₁ 0 1 * s₂ 0 1 - s₁ 1 1 * s₂ 1 1 + σ * ((s₁ 0 0 ^ 2 - s₁ 1 0 ^ 2) *
        (s₂ 0 0 ^ 2 - s₂ 1 0 ^ 2) + 4 * s₁ 0 0 * s₁ 1 0 * s₂ 0 0 * s₂ 1 0)) +
      (∑ α : Fin 2, (if α = 0 then (1 / 2 : ℝ) * s₂ 1 0 else -(1 / 2 : ℝ) * s₂ 0 0) * v₁ α) +
      (∑ α : Fin 2, (if α = 0 then (1 / 2 : ℝ) * s₁ 1 0 else -(1 / 2 : ℝ) * s₁ 0 0) * v₂ α) := by
  rw [amRealLag_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp only [↓reduceIte, fin_ne]; ring

/-- The local velocity Hessian matrix of `amRealLag σ` vanishes identically. -/
@[simp] theorem velocityHessian_amRealLag (σ : ℝ) (p : FieldJet 2 1 × FieldJet 2 1)
    (i j : Fin 2) : velocityHessian (amRealLag σ) p i j = 0 :=
  velocityHessian_eq_zero_of_affineVel (amRealLag_affineVel σ) p i j

/-- All four local, cross, and reflected blocks of `genVelocityHessian` vanish for
`amRealLag σ` (Eq. (25), line 244). -/
@[simp] theorem genVelocityHessian_amRealLag (σ : ℝ) (p : FieldJet 2 1 × FieldJet 2 1)
    (a b i j : Fin 2) : genVelocityHessian (amRealLag σ) p a b i j = 0 :=
  genVelocityHessian_eq_zero_of_affineVel (amRealLag_affineVel σ) p a b i j

@[simp] theorem genVelocityHessianDiag_amRealLag (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ)
    (x t : ℝ) (i j : Fin 2) : genVelocityHessianDiag (amRealLag σ) u x t i j = 0 :=
  genVelocityHessianDiag_eq_zero_of_affineVel (amRealLag_affineVel σ) u x t i j

@[simp] theorem genVelocityHessianRefl_amRealLag (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ)
    (x t : ℝ) (i j : Fin 2) : genVelocityHessianRefl (amRealLag σ) u x t i j = 0 :=
  genVelocityHessianRefl_eq_zero_of_affineVel (amRealLag_affineVel σ) u x t i j

/-- Canonical momenta `π_φ = ψ(-x)` and `π_ψ = -φ(-x)` (Eqs. (27)–(28)). -/
@[simp] theorem genVelocityMomentum_amRealLag_zero (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    genVelocityMomentum (amRealLag σ) u x t 0 = u (-x) t 1 := by
  rw [genVelocityMomentum_def, partialVelLoc_def, partialVelRefl_def]
  simp only [fderiv_amRealLag_apply, dQuartic, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Pi.single_apply, fin_ne, ↓reduceIte, spaceTimeJetPair_fst, spaceTimeJetPair_snd,
    spaceTimeJet_snd, Fin.val_zero, spaceIterDeriv_zero, zero_mul, mul_zero, add_zero, sub_zero,
    zero_add]; ring
@[simp] theorem genVelocityMomentum_amRealLag_one (σ : ℝ) (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    genVelocityMomentum (amRealLag σ) u x t 1 = -u (-x) t 0 := by
  rw [genVelocityMomentum_def, partialVelLoc_def, partialVelRefl_def]
  simp only [fderiv_amRealLag_apply, dQuartic, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Pi.single_apply, fin_ne, ↓reduceIte, spaceTimeJetPair_fst, spaceTimeJetPair_snd,
    spaceTimeJet_snd, Fin.val_zero, spaceIterDeriv_zero, zero_mul, mul_zero, add_zero, sub_zero,
    mul_one]; ring

/-- Primary constraints `c₁ = π_φ - ψ(-x)` and `c₂ = π_ψ + φ(-x)` (lines 260–263). -/
def amConstraints : Fin 2 → ℝ → SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1 → ℝ
  | 0 => linearMomentumConstraint 0 (fun _ _ φm ↦ φm 1)
  | 1 => linearMomentumConstraint 1 (fun _ _ φm ↦ -φm 0)
theorem amConstraints_zero_def :
    amConstraints 0 = linearMomentumConstraint 0 (fun _ _ φm ↦ φm 1) := (rfl)
theorem amConstraints_one_def :
    amConstraints 1 = linearMomentumConstraint 1 (fun _ _ φm ↦ -φm 0) := (rfl)
@[simp] theorem amConstraints_zero_apply (x : ℝ)
    (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    amConstraints 0 x p = p.1 (Fin.natAdd 2 0) 0 - p.2 (Fin.castAdd 2 1) 0 := by
  rw [amConstraints_zero_def, linearMomentumConstraint_def]
@[simp] theorem amConstraints_one_apply (x : ℝ)
    (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    amConstraints 1 x p = p.1 (Fin.natAdd 2 1) 0 + p.2 (Fin.castAdd 2 0) 0 := by
  rw [amConstraints_one_def, linearMomentumConstraint_def, sub_neg_eq_add]

/-- Characterization of the AM primary constraint surface `π_φ(x) = ψ(-x)`, `π_ψ(x) = -φ(-x)`. -/
theorem onConstraintSurface_amConstraints_iff (φ π : ℝ → Fin 2 → ℝ) :
    OnConstraintSurface amConstraints φ π ↔ ∀ x : ℝ, π x 0 = φ (-x) 1 ∧ π x 1 = -φ (-x) 0 := by
  rw [onConstraintSurface_def]
  refine ⟨fun h x ↦ ?_, fun h i x ↦ ?_⟩
  · have h0 := h 0 x; have h1 := h 1 x
    simp only [amConstraints_zero_apply, amConstraints_one_apply, spatialJetPair_fst,
      spatialJetPair_snd, spatialJet_apply, Fin.val_zero, spatialIterDeriv_zero,
      packPhase_castAdd, packPhase_natAdd] at h0 h1
    exact ⟨sub_eq_zero.mp h0, eq_neg_of_add_eq_zero_left h1⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, amConstraints_zero_apply,
      amConstraints_one_apply, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      Fin.val_zero, spatialIterDeriv_zero, packPhase_castAdd, packPhase_natAdd]
    · exact sub_eq_zero.mpr (h x).1
    · rw [(h x).2, neg_add_cancel]

/-- Base canonical Hamiltonian density `ℋ_L` (lines 279–280). -/
def amBaseHamDensity (σ : ℝ) (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) : ℝ :=
  p.1 (Fin.castAdd 2 0) 1 * p.2 (Fin.castAdd 2 0) 1 +
    p.1 (Fin.castAdd 2 1) 1 * p.2 (Fin.castAdd 2 1) 1 -
    σ * ((p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2) *
        (p.2 (Fin.castAdd 2 0) 0 ^ 2 - p.2 (Fin.castAdd 2 1) 0 ^ 2) +
      4 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 *
        p.2 (Fin.castAdd 2 0) 0 * p.2 (Fin.castAdd 2 1) 0)
theorem amBaseHamDensity_def (σ : ℝ) (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    amBaseHamDensity σ p = p.1 (Fin.castAdd 2 0) 1 * p.2 (Fin.castAdd 2 0) 1 +
      p.1 (Fin.castAdd 2 1) 1 * p.2 (Fin.castAdd 2 1) 1 -
      σ * ((p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2) *
          (p.2 (Fin.castAdd 2 0) 0 ^ 2 - p.2 (Fin.castAdd 2 1) 0 ^ 2) +
        4 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 *
          p.2 (Fin.castAdd 2 0) 0 * p.2 (Fin.castAdd 2 1) 0) := (rfl)

/-- Pointwise & integrated equivalence of Legendre Hamiltonian of `amRealLag σ` and
`amBaseHamDensity`. -/
theorem legendreHamSym_amRealLag_eq (σ : ℝ) {φ π φ_t : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface amConstraints φ π) (x : ℝ) :
    legendreHamSym (amRealLag σ) φ π φ_t x =
      amBaseHamDensity σ (spatialJetPair (2 + 2) 1 (packPhase φ π) x) := by
  have h0 := (onConstraintSurface_amConstraints_iff φ π).mp hc x
  have h1 := (onConstraintSurface_amConstraints_iff φ π).mp hc (-x); rw [neg_neg] at h1
  rw [legendreHamSym_def, amRealLag_def, amBaseHamDensity_def, Fin.sum_univ_two]
  simp only [spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero, Fin.val_one,
    spatialIterDeriv_zero, spatialIterDeriv_packPhase_castAdd, h0.1, h0.2, h1.1, h1.2]; ring
theorem integral_legendreHamStd_amRealLag_eq (σ : ℝ) {φ π φ_t : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface amConstraints φ π)
    (hπ : ∀ α : Fin 2, Integrable (fun x : ℝ ↦ π x α * φ_t x α))
    (hL : Integrable (fun x : ℝ ↦
      amRealLag σ ((φ_t x, spatialJet 2 1 φ x), (φ_t (-x), spatialJet 2 1 φ (-x))))) :
    ∫ x : ℝ, legendreHamStd (amRealLag σ) φ π φ_t x =
      ∫ x : ℝ, amBaseHamDensity σ (spatialJetPair (2 + 2) 1 (packPhase φ π) x) := by
  rw [← integral_legendreHamSym_eq_std (amRealLag σ) φ π φ_t hπ hL]
  exact integral_congr_ae (.of_forall fun x ↦ legendreHamSym_amRealLag_eq σ hc x)

/-- Total AM Hamiltonian density with Lagrange multipliers `lam1, lam2` (lines 279–284). -/
def amTotalHamWithMultipliers (σ : ℝ) (lam1 lam2 : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) : ℝ :=
  amBaseHamDensity σ p + smearConstraintDensity lam1 (amConstraints 0) x p +
    smearConstraintDensity lam2 (amConstraints 1) x p
theorem amTotalHamWithMultipliers_def (σ : ℝ) (lam1 lam2 : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    amTotalHamWithMultipliers σ lam1 lam2 x p = amBaseHamDensity σ p +
      smearConstraintDensity lam1 (amConstraints 0) x p +
      smearConstraintDensity lam2 (amConstraints 1) x p := (rfl)

/-- First Dirac–Bergmann Lagrange multiplier `λ₁(x)` (line 296). -/
def amLambda1 (σ : ℝ) (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  spatialIterDeriv 2 φ 1 x - 2 * σ * (-(φ (-x) 1 * (φ x 0 ^ 2 - φ x 1 ^ 2)) +
    2 * φ (-x) 0 * φ x 0 * φ x 1)
theorem amLambda1_def (σ : ℝ) (φ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    amLambda1 σ φ x = spatialIterDeriv 2 φ 1 x - 2 * σ *
      (-(φ (-x) 1 * (φ x 0 ^ 2 - φ x 1 ^ 2)) + 2 * φ (-x) 0 * φ x 0 * φ x 1) := (rfl)
/-- Second Dirac–Bergmann Lagrange multiplier `λ₂(x)` (line 299). -/
def amLambda2 (σ : ℝ) (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  -spatialIterDeriv 2 φ 0 x + 2 * σ * (φ (-x) 0 * (φ x 0 ^ 2 - φ x 1 ^ 2) +
    2 * φ (-x) 1 * φ x 0 * φ x 1)
theorem amLambda2_def (σ : ℝ) (φ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    amLambda2 σ φ x = -spatialIterDeriv 2 φ 0 x + 2 * σ *
      (φ (-x) 0 * (φ x 0 ^ 2 - φ x 1 ^ 2) + 2 * φ (-x) 1 * φ x 0 * φ x 1) := (rfl)

private lemma hasDerivAt_quadPart {N : ℕ} (σ : ℝ) (p v : SpatialJet N 1 × SpatialJet N 1)
    (a b : Fin N) :
    HasDerivAt (fun s : ℝ ↦ (p.1 a 1 + s * v.1 a 1) * (p.2 a 1 + s * v.2 a 1) +
        (p.1 b 1 + s * v.1 b 1) * (p.2 b 1 + s * v.2 b 1) -
        σ * (((p.1 a 0 + s * v.1 a 0) ^ 2 - (p.1 b 0 + s * v.1 b 0) ^ 2) *
          ((p.2 a 0 + s * v.2 a 0) ^ 2 - (p.2 b 0 + s * v.2 b 0) ^ 2) +
          4 * (p.1 a 0 + s * v.1 a 0) * (p.1 b 0 + s * v.1 b 0) *
            (p.2 a 0 + s * v.2 a 0) * (p.2 b 0 + s * v.2 b 0)))
      ((v.1 a 1 * p.2 a 1 + p.1 a 1 * v.2 a 1) + (v.1 b 1 * p.2 b 1 + p.1 b 1 * v.2 b 1) -
        σ * dQuartic (p.1 a 0) (p.1 b 0) (p.2 a 0) (p.2 b 0)
          (v.1 a 0) (v.1 b 0) (v.2 a 0) (v.2 b 0)) 0 :=
  ((hasDerivAt_bilin (p.1 a 1) (p.2 a 1) (v.1 a 1) (v.2 a 1)).add
    (hasDerivAt_bilin (p.1 b 1) (p.2 b 1) (v.1 b 1) (v.2 b 1))).sub
    ((hasDerivAt_quartic (p.1 a 0) (p.1 b 0) (p.2 a 0) (p.2 b 0)
      (v.1 a 0) (v.1 b 0) (v.2 a 0) (v.2 b 0)).const_mul σ)

private lemma fderiv_amTotalHamWithMultipliers_apply (σ : ℝ) (lam1 lam2 : ℝ → ℝ) (y : ℝ)
    (p v : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    fderiv ℝ (amTotalHamWithMultipliers σ lam1 lam2 y) p v =
      (v.1 0 1 * p.2 0 1 + p.1 0 1 * v.2 0 1) + (v.1 1 1 * p.2 1 1 + p.1 1 1 * v.2 1 1) -
      σ * dQuartic (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)
        (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0) +
      lam1 y * (v.1 2 0 - v.2 1 0) + lam2 y * (v.1 3 0 + v.2 0 0) := by
  have hdiff : Differentiable ℝ (fun q : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1 ↦
      amTotalHamWithMultipliers σ lam1 lam2 y q) := by
    simp only [amTotalHamWithMultipliers_def, amBaseHamDensity_def, smearConstraintDensity_def,
      amConstraints_zero_apply, amConstraints_one_apply]; fun_prop
  refine fderiv_apply_eq_of_hasDerivAt (hdiff p) ?_
  have hc1 := ((hasDerivAt_aff (p.1 2 0) (v.1 2 0)).sub (hasDerivAt_aff (p.2 1 0) (v.2 1 0)))
    |>.const_mul (lam1 y)
  have hc2 := ((hasDerivAt_aff (p.1 3 0) (v.1 3 0)).add (hasDerivAt_aff (p.2 0 0) (v.2 0 0)))
    |>.const_mul (lam2 y)
  refine ((((hasDerivAt_quadPart σ p v 0 1).add hc1).add hc2).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)).congr_deriv (by simp)
  simp only [amTotalHamWithMultipliers_def, amBaseHamDensity_def, smearConstraintDensity_def,
    amConstraints_zero_apply, amConstraints_one_apply, fin4_idx, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private lemma deriv_spatialIterDeriv_one_neg {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (α : Fin 2) (z : ℝ) :
    deriv (fun y ↦ spatialIterDeriv 1 φ α (-y)) z = -spatialIterDeriv 2 φ α (-z) := by
  have hc1 : ContDiff ℝ 1 (fun y : ℝ ↦ spatialIterDeriv 1 φ α y) :=
    contDiff_spatialIterDeriv (k := 1) (m := 1) (by simpa [one_add_one_eq_two] using hφ) α
  simpa only [Function.comp_def, spatialIterDeriv_succ 1, mul_neg, mul_one] using
    ((hc1.differentiable one_ne_zero (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).deriv

private lemma amTotalHamWithMultipliers_derivs (σ : ℝ) (lam1 lam2 : ℝ → ℝ)
    {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPhiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x 0 =
        2 * (spatialIterDeriv 2 φ 0 (-x) - 2 * σ * (φ x 0 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2) +
          2 * φ x 1 * φ (-x) 0 * φ (-x) 1)) + lam2 (-x) ∧
      genFuncDerivPhiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x 1 =
        2 * (spatialIterDeriv 2 φ 1 (-x) - 2 * σ * (-φ x 1 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2) +
          2 * φ x 0 * φ (-x) 0 * φ (-x) 1)) - lam1 (-x) ∧
      genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x 0 = lam1 x ∧
      genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x 1 = lam2 x := by
  have hpi : ∀ β : Fin 2, genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x β =
      if β = 0 then lam1 x else lam2 x := fun β ↦ by
    rw [genFuncDerivPiNonAut_def, genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def,
      genFuncDerivNonAutReflected_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases β <;> simp [spatialPartialLoc_def, spatialPartialRefl_def,
      fderiv_amTotalHamWithMultipliers_apply, dQuartic, fin_ne]
  refine ⟨?_, ?_, by simpa using hpi 0, by simpa using hpi 1⟩ <;>
  · rw [genFuncDerivPhiNonAut_def, genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def,
      genFuncDerivNonAutReflected_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, neg_one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, spatialPartialLoc_def, spatialPartialRefl_def,
      fderiv_amTotalHamWithMultipliers_apply, dQuartic, fin4_idx, fin_ne, Pi.zero_apply,
      Pi.single_apply, ↓reduceIte, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      spatialIterDeriv_zero, zero_mul, mul_zero, add_zero, sub_zero, zero_sub, zero_add, mul_one,
      spatialIterDeriv_packPhase_0, spatialIterDeriv_packPhase_1,
      deriv_spatialIterDeriv_one_neg hφ, ← spatialIterDeriv_succ 1, one_add_one_eq_two]; ring

private lemma amTotalHamWithMultipliers_derivs_cont (σ : ℝ) {lam1 lam2 : ℝ → ℝ}
    (hl1 : Continuous lam1) (hl2 : Continuous lam2) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (π : ℝ → Fin 2 → ℝ) (β : Fin 2) :
    Continuous (fun x ↦ genFuncDerivPhiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x β) ∧
      Continuous (fun x ↦
        genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x β) := by
  have hc : ∀ α, Continuous (fun x ↦ φ x α) := fun α ↦ ((contDiff_pi.mp hφ) α).continuous
  have hd : ∀ α, Continuous (spatialIterDeriv 2 φ α) := fun α ↦
    (contDiff_spatialIterDeriv (k := 2) (m := 0) (by simpa using hφ) α).continuous
  fin_cases β
  · refine ⟨by simp only [Fin.zero_eta,
      fun x ↦ (amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π x).1]; fun_prop,
      by simpa only [Fin.zero_eta,
        fun x ↦ (amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π x).2.2.1] using hl1⟩
  · refine ⟨by simp only [Fin.mk_one,
      fun x ↦ (amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π x).2.1]; fun_prop,
      by simpa only [Fin.mk_one,
        fun x ↦ (amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π x).2.2.2] using hl2⟩

private lemma genPoissonBracketNonAut_amConstraint_aux (σ : ℝ) {lam1 lam2 : ℝ → ℝ}
    (hl1 : Continuous lam1) (hl2 : Continuous lam2) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (π : ℝ → Fin 2 → ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηsupp : HasCompactSupport η)
    (α β0 : Fin 2) (c : ℝ) (rhs : ℝ → ℝ)
    (hrhs : ∀ x, -(genFuncDerivPhiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x α) -
        c * genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π (-x) β0 =
      2 * rhs (-x)) :
    genPoissonBracketNonAut (n := 1)
        (smearConstraintDensity η (linearMomentumConstraint α (fun _ _ φm ↦ c * φm β0)))
        (amTotalHamWithMultipliers σ lam1 lam2) φ π = 2 * ∫ x : ℝ, η (-x) * rhs x := by
  let L : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    c • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) β0).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  have hL : ∀ x, HasFDerivAt (Function.uncurry fun (_ : Fin 2 → ℝ) (φm : Fin 2 → ℝ) ↦ c * φm β0)
      L (φ x, φ (-x)) := fun _ ↦ L.hasFDerivAt
  rw [genPoissonBracketNonAut_smear_linearMomentumConstraint 1 α (fun _ _ φm ↦ c * φm β0) η
    (amTotalHamWithMultipliers σ lam1 lam2) φ π hη.continuous hηsupp
    (fun x ↦ (hL x).differentiableAt)
    (fun β ↦ ⟨by simp_rw [(hL _).fderiv]; exact continuous_const,
      by simp_rw [(hL _).fderiv]; exact continuous_const⟩)
    (amTotalHamWithMultipliers_derivs_cont σ hl1 hl2 hφ π)]
  have hint : (fun x ↦ η x * (-(genFuncDerivPhiNonAut (amTotalHamWithMultipliers σ lam1 lam2)
      φ π x α) - ∑ β : Fin 2,
        (fderiv ℝ (Function.uncurry fun _ φm ↦ c * φm β0) (φ x, φ (-x)) (Pi.single β 1, 0) *
            genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π x β +
          fderiv ℝ (Function.uncurry fun _ φm ↦ c * φm β0) (φ x, φ (-x)) (0, Pi.single β 1) *
            genFuncDerivPiNonAut (amTotalHamWithMultipliers σ lam1 lam2) φ π (-x) β))) =
      fun x ↦ η x * (2 * rhs (-x)) := funext fun x ↦ by
    simp only [(hL x).fderiv, L, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply,
      mul_zero, zero_mul, zero_add, Fin.sum_univ_two, Pi.single_apply]
    have hβ : β0 = 0 ∨ β0 = 1 := by fin_cases β0 <;> simp
    rcases hβ with rfl | rfl <;>
      simp only [fin_ne, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add, hrhs x]
  rw [hint, integral_mul_comp_neg_eq (fun x ↦ η x) (fun x ↦ 2 * rhs x)]
  simp_rw [show ∀ x, η (-x) * (2 * rhs x) = 2 * (η (-x) * rhs x) from fun x ↦ by ring]
  exact integral_const_mul _ _

/-- Dirac–Bergmann consistency brackets. -/
theorem genPoissonBracketNonAut_amConstraint_zero (σ : ℝ) {lam1 lam2 : ℝ → ℝ}
    (hl1 : Continuous lam1) (hl2 : Continuous lam2) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (π : ℝ → Fin 2 → ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηsupp : HasCompactSupport η) :
    genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (amConstraints 0))
        (amTotalHamWithMultipliers σ lam1 lam2) φ π =
      2 * ∫ x : ℝ, η (-x) * (amLambda2 σ φ x - lam2 x) := by
  rw [amConstraints_zero_def]
  simpa only [one_mul] using genPoissonBracketNonAut_amConstraint_aux σ hl1 hl2 hφ π hη hηsupp
    0 1 1 (fun x ↦ amLambda2 σ φ x - lam2 x) fun x ↦ by
      rw [(amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π x).1,
        (amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π (-x)).2.2.2, amLambda2_def, neg_neg]
      ring

theorem genPoissonBracketNonAut_amConstraint_one (σ : ℝ) {lam1 lam2 : ℝ → ℝ}
    (hl1 : Continuous lam1) (hl2 : Continuous lam2) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (π : ℝ → Fin 2 → ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηsupp : HasCompactSupport η) :
    genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (amConstraints 1))
        (amTotalHamWithMultipliers σ lam1 lam2) φ π =
      2 * ∫ x : ℝ, η (-x) * (lam1 x - amLambda1 σ φ x) := by
  rw [amConstraints_one_def]
  simpa only [neg_one_mul] using genPoissonBracketNonAut_amConstraint_aux σ hl1 hl2 hφ π hη hηsupp
    1 0 (-1) (fun x ↦ lam1 x - amLambda1 σ φ x) fun x ↦ by
      rw [(amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π x).2.1,
        (amTotalHamWithMultipliers_derivs σ lam1 lam2 hφ π (-x)).2.2.1, amLambda1_def, neg_neg]
      ring

private lemma eq_zero_of_integral_refl_test {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → ∫ x : ℝ, η (-x) * f x = 0)
    (x : ℝ) : f x = 0 :=
  eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero hf (fun g hg hgsupp ↦ by
    simpa [mul_comm] using
      h (fun y ↦ g (-y)) (hg.comp contDiff_neg) (hgsupp.comp_homeomorph (Homeomorph.neg ℝ))) x

/-- Dirac–Bergmann uniqueness theorem determining
`(lam1, lam2) = (amLambda1 σ φ, amLambda2 σ φ)`. -/
theorem amMultipliers_unique_iff (σ : ℝ) {lam1 lam2 : ℝ → ℝ}
    (hl1 : Continuous lam1) (hl2 : Continuous lam2) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (π : ℝ → Fin 2 → ℝ) :
    (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (amConstraints 0))
        (amTotalHamWithMultipliers σ lam1 lam2) φ π = 0 ∧
      genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (amConstraints 1))
        (amTotalHamWithMultipliers σ lam1 lam2) φ π = 0) ↔
      (lam1 = amLambda1 σ φ ∧ lam2 = amLambda2 σ φ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hc : ∀ α, Continuous (fun x ↦ φ x α) := fun α ↦ ((contDiff_pi.mp hφ) α).continuous
    have hd : ∀ α, Continuous (spatialIterDeriv 2 φ α) := fun α ↦
      (contDiff_spatialIterDeriv (k := 2) (m := 0) (by simpa using hφ) α).continuous
    have hlam2 := eq_zero_of_integral_refl_test (f := fun x ↦ amLambda2 σ φ x - lam2 x)
      (by simp_rw [amLambda2_def]; fun_prop) fun η hη hηs ↦ by
        have hbr := (h η hη hηs).1
        rw [genPoissonBracketNonAut_amConstraint_zero σ hl1 hl2 hφ π hη hηs] at hbr; linarith
    have hlam1 := eq_zero_of_integral_refl_test (f := fun x ↦ lam1 x - amLambda1 σ φ x)
      (by simp_rw [amLambda1_def]; fun_prop) fun η hη hηs ↦ by
        have hbr := (h η hη hηs).2
        rw [genPoissonBracketNonAut_amConstraint_one σ hl1 hl2 hφ π hη hηs] at hbr; linarith
    exact ⟨funext fun x ↦ sub_eq_zero.mp (hlam1 x),
      funext fun x ↦ (sub_eq_zero.mp (hlam2 x)).symm⟩
  · rintro ⟨rfl, rfl⟩ η hη hηs
    rw [genPoissonBracketNonAut_amConstraint_zero σ hl1 hl2 hφ π hη hηs,
      genPoissonBracketNonAut_amConstraint_one σ hl1 hl2 hφ π hη hηs]; simp

/-- AM Hamiltonian density with canonical momenta. -/
def amHamWithMomenta (σ : ℝ) (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) : ℝ :=
  σ * ((p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2) *
      (p.2 (Fin.castAdd 2 0) 0 ^ 2 - p.2 (Fin.castAdd 2 1) 0 ^ 2) +
    4 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 *
      p.2 (Fin.castAdd 2 0) 0 * p.2 (Fin.castAdd 2 1) 0) +
  p.1 (Fin.natAdd 2 0) 0 * (p.1 (Fin.castAdd 2 1) 2 -
    2 * σ * (-(p.2 (Fin.castAdd 2 1) 0 *
        (p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2)) +
      2 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 * p.2 (Fin.castAdd 2 0) 0)) +
  p.1 (Fin.natAdd 2 1) 0 * (-p.1 (Fin.castAdd 2 0) 2 +
    2 * σ * (p.2 (Fin.castAdd 2 0) 0 *
        (p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2) +
      2 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 * p.2 (Fin.castAdd 2 1) 0))
theorem amHamWithMomenta_def (σ : ℝ) (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    amHamWithMomenta σ p = σ * ((p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2) *
        (p.2 (Fin.castAdd 2 0) 0 ^ 2 - p.2 (Fin.castAdd 2 1) 0 ^ 2) +
      4 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 *
        p.2 (Fin.castAdd 2 0) 0 * p.2 (Fin.castAdd 2 1) 0) +
    p.1 (Fin.natAdd 2 0) 0 * (p.1 (Fin.castAdd 2 1) 2 - 2 * σ * (-(p.2 (Fin.castAdd 2 1) 0 *
        (p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2)) +
      2 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 * p.2 (Fin.castAdd 2 0) 0)) +
    p.1 (Fin.natAdd 2 1) 0 * (-p.1 (Fin.castAdd 2 0) 2 + 2 * σ * (p.2 (Fin.castAdd 2 0) 0 *
        (p.1 (Fin.castAdd 2 0) 0 ^ 2 - p.1 (Fin.castAdd 2 1) 0 ^ 2) +
      2 * p.1 (Fin.castAdd 2 0) 0 * p.1 (Fin.castAdd 2 1) 0 * p.2 (Fin.castAdd 2 1) 0)) := (rfl)

/-- Exact total-derivative difference between `amTotalHamWithMultipliers` and
`amHamWithMomenta`. -/
theorem amTotalHamWithMultipliers_sub_amHamWithMomenta (σ : ℝ) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    amTotalHamWithMultipliers σ (amLambda1 σ φ) (amLambda2 σ φ) x
        (spatialJetPair (2 + 2) 1 (packPhase φ π) x) -
      amHamWithMomenta σ (spatialJetPair (2 + 2) 2 (packPhase φ π) x) =
    -deriv (fun y ↦ deriv (fun z ↦ φ z 0) y * φ (-y) 0 +
      deriv (fun z ↦ φ z 1) y * φ (-y) 1) x := by
  have hd_prod : ∀ α : Fin 2, HasDerivAt (fun y ↦ deriv (fun z ↦ φ z α) y * φ (-y) α)
      (iteratedDeriv 2 (fun z ↦ φ z α) x * φ (-x) α -
        deriv (fun z ↦ φ z α) x * deriv (fun z ↦ φ z α) (-x)) x := fun α ↦ by
    have hda : ContDiff ℝ 1 (fun y ↦ deriv (fun z ↦ φ z α) y) := by
      simpa only [spatialIterDeriv_one, Nat.cast_one] using contDiff_spatialIterDeriv
        (k := 1) (m := 1) (by simpa [one_add_one_eq_two] using hφ) α
    have h1 : HasDerivAt (fun y ↦ deriv (fun z ↦ φ z α) y)
        (iteratedDeriv 2 (fun z ↦ φ z α) x) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
      exact (hda.differentiable one_ne_zero x).hasDerivAt
    have h2 : HasDerivAt (fun y ↦ φ (-y) α) (-deriv (fun z ↦ φ z α) (-x)) x := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (((contDiff_pi.mp hφ) α).of_le one_le_two |>.differentiable one_ne_zero (-x))
          |>.hasDerivAt.comp x (hasDerivAt_id x).neg
    convert h1.mul h2 using 1; ring
  have hdtot := ((hd_prod 0).add (hd_prod 1)).deriv
  change deriv (fun y ↦ deriv (fun z ↦ φ z 0) y * φ (-y) 0 +
      deriv (fun z ↦ φ z 1) y * φ (-y) 1) x = _ at hdtot
  rw [hdtot, amTotalHamWithMultipliers_def, amBaseHamDensity_def, amHamWithMomenta_def,
    smearConstraintDensity_def, smearConstraintDensity_def, amConstraints_zero_apply,
    amConstraints_one_apply, amLambda1_def, amLambda2_def]
  simp only [spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, packPhase_castAdd, packPhase_natAdd, spatialIterDeriv_def,
    iteratedDeriv_zero, iteratedDeriv_one]; ring

/-! ### 5. Real and Complex Hamilton Equations and `sechSoliton` Witness -/

private def nl1 (a₀ a₁ b₀ b₁ : ℝ) : ℝ := -(b₁ * (a₀ ^ 2 - a₁ ^ 2)) + 2 * a₀ * a₁ * b₀
private def dNL1 (a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁ : ℝ) : ℝ :=
  2 * (-a₀ * b₁ + a₁ * b₀) * da₀ + 2 * (a₁ * b₁ + a₀ * b₀) * da₁ +
  2 * a₀ * a₁ * db₀ - (a₀ ^ 2 - a₁ ^ 2) * db₁
private def nl2 (a₀ a₁ b₀ b₁ : ℝ) : ℝ := b₀ * (a₀ ^ 2 - a₁ ^ 2) + 2 * a₀ * a₁ * b₁
private def dNL2 (a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁ : ℝ) : ℝ :=
  2 * (a₀ * b₀ + a₁ * b₁) * da₀ + 2 * (-a₁ * b₀ + a₀ * b₁) * da₁ +
  (a₀ ^ 2 - a₁ ^ 2) * db₀ + 2 * a₀ * a₁ * db₁

private lemma fderiv_amHamWithMomenta_apply (σ : ℝ)
    (p v : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    fderiv ℝ (amHamWithMomenta σ) p v =
      σ * dQuartic (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)
        (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0) +
      v.1 2 0 * (p.1 1 2 - 2 * σ * nl1 (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)) +
      p.1 2 0 * (v.1 1 2 - 2 * σ * dNL1 (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)
        (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0)) +
      v.1 3 0 * (-p.1 0 2 + 2 * σ * nl2 (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)) +
      p.1 3 0 * (-v.1 0 2 + 2 * σ * dNL2 (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)
        (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0)) := by
  have hdiff : Differentiable ℝ (fun q : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2 ↦
      amHamWithMomenta σ q) := by simp only [amHamWithMomenta_def]; fun_prop
  refine fderiv_apply_eq_of_hasDerivAt (hdiff p) ?_
  let L := hasDerivAt_aff
  have ha0 := L (p.1 0 0) (v.1 0 0); have ha1 := L (p.1 1 0) (v.1 1 0)
  have hb0 := L (p.2 0 0) (v.2 0 0); have hb1 := L (p.2 1 0) (v.2 1 0)
  have hq := (hasDerivAt_quartic (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)
    (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0)).const_mul σ
  have hnl1 := (((hb1.mul ((ha0.pow 2).sub (ha1.pow 2))).neg.add
    (((ha0.const_mul 2).mul ha1).mul hb0)).const_mul (2 * σ))
  have hnl2 := (((hb0.mul ((ha0.pow 2).sub (ha1.pow 2))).add
    (((ha0.const_mul 2).mul ha1).mul hb1)).const_mul (2 * σ))
  have h3 := (L (p.1 2 0) (v.1 2 0)).mul ((L (p.1 1 2) (v.1 1 2)).sub hnl1)
  have h4 := (L (p.1 3 0) (v.1 3 0)).mul ((L (p.1 0 2) (v.1 0 2)).neg.add hnl2)
  refine (((hq.add h3).add h4).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv
    (by simp [nl1, nl2, dNL1, dNL2]; ring)
  simp only [amHamWithMomenta_def, fin4_idx, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Hamilton equations for `φ_t, ψ_t` (Eqs. (43)–(44)). -/
theorem genFuncDerivPi_amHamWithMomenta_zero (σ : ℝ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPi (amHamWithMomenta σ) φ π x 0 = spatialIterDeriv 2 φ 1 x -
      2 * σ * (-(φ x 0 ^ 2 * φ (-x) 1) + 2 * φ x 0 * φ x 1 * φ (-x) 0 +
        φ x 1 ^ 2 * φ (-x) 1) := by
  rw [genFuncDerivPi_def, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_two, pow_zero, pow_two, iteratedDeriv_zero,
    spatialPartialLoc_def, spatialPartialRefl_def, fderiv_amHamWithMomenta_apply, dQuartic, nl1,
    nl2, dNL1, dNL2, fin4_idx, fin_ne, Pi.zero_apply, Pi.single_apply, ↓reduceIte, ite_self,
    spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, spatialIterDeriv_zero, zero_mul,
    mul_zero, add_zero, sub_zero, zero_add, neg_zero, iteratedDeriv_const,
    spatialIterDeriv_packPhase_0, spatialIterDeriv_packPhase_1]; ring

theorem genFuncDerivPi_amHamWithMomenta_one (σ : ℝ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPi (amHamWithMomenta σ) φ π x 1 = -spatialIterDeriv 2 φ 0 x +
      2 * σ * (φ x 0 ^ 2 * φ (-x) 0 + 2 * φ x 0 * φ x 1 * φ (-x) 1 -
        φ x 1 ^ 2 * φ (-x) 0) := by
  rw [genFuncDerivPi_def, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_two, pow_zero, pow_two, iteratedDeriv_zero,
    spatialPartialLoc_def, spatialPartialRefl_def, fderiv_amHamWithMomenta_apply, dQuartic, nl1,
    nl2, dNL1, dNL2, fin4_idx, fin_ne, Pi.zero_apply, Pi.single_apply, ↓reduceIte, ite_self,
    spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, spatialIterDeriv_zero, zero_mul,
    mul_zero, add_zero, sub_zero, zero_add, neg_zero, iteratedDeriv_const,
    spatialIterDeriv_packPhase_0, spatialIterDeriv_packPhase_1]; ring

/-- Hamilton equations for `(π_φ)_t, (π_ψ)_t` (Eqs. (45)–(46)). -/
theorem neg_genFuncDerivPhi_amHamWithMomenta_zero (σ : ℝ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    -genFuncDerivPhi (amHamWithMomenta σ) φ π x 0 =
      4 * σ * (-(φ x 0 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2)) - 2 * φ x 1 * φ (-x) 0 * φ (-x) 1) -
        4 * σ * π x 0 * (φ x 0 * φ (-x) 1 - φ x 1 * φ (-x) 0) +
        4 * σ * π (-x) 0 * φ (-x) 0 * φ (-x) 1 + spatialIterDeriv 2 π 1 x -
        2 * σ * π (-x) 1 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2) -
        4 * σ * π x 1 * (φ x 1 * φ (-x) 1 + φ x 0 * φ (-x) 0) := by
  rw [genFuncDerivPhi_def, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one, pow_two,
    iteratedDeriv_zero, iteratedDeriv_const, ite_self, spatialPartialLoc_def,
    spatialPartialRefl_def, fderiv_amHamWithMomenta_apply, dQuartic, nl1, nl2, dNL1, dNL2,
    fin4_idx, fin_ne, Pi.zero_apply, Pi.single_apply, ↓reduceIte, spatialJetPair_fst,
    spatialJetPair_snd, spatialJet_apply, packPhase_0, packPhase_1, packPhase_2, packPhase_3,
    neg_neg, zero_mul, mul_zero, add_zero, sub_zero, zero_add, mul_one, mul_neg_one,
    iteratedDeriv_fun_neg, neg_zero, spatialIterDeriv_def]; ring

theorem neg_genFuncDerivPhi_amHamWithMomenta_one (σ : ℝ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    -genFuncDerivPhi (amHamWithMomenta σ) φ π x 1 =
      4 * σ * (φ x 1 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2) - 2 * φ x 0 * φ (-x) 0 * φ (-x) 1) -
        spatialIterDeriv 2 π 0 x - 2 * σ * π (-x) 0 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2) +
        4 * σ * π x 0 * (φ x 1 * φ (-x) 1 + φ x 0 * φ (-x) 0) -
        4 * σ * π x 1 * (φ x 0 * φ (-x) 1 - φ x 1 * φ (-x) 0) -
        4 * σ * π (-x) 1 * φ (-x) 0 * φ (-x) 1 := by
  rw [genFuncDerivPhi_def, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one, neg_one_mul,
    pow_two, iteratedDeriv_zero, iteratedDeriv_const, ite_self, spatialPartialLoc_def,
    spatialPartialRefl_def, fderiv_amHamWithMomenta_apply, dQuartic, nl1, nl2, dNL1, dNL2,
    fin4_idx, fin_ne, Pi.zero_apply, Pi.single_apply, ↓reduceIte, spatialJetPair_fst,
    spatialJetPair_snd, spatialJet_apply, packPhase_0, packPhase_1, packPhase_2, packPhase_3,
    neg_neg, zero_mul, mul_zero, add_zero, sub_zero, zero_add, mul_one, neg_zero,
    spatialIterDeriv_def]; ring

/-- Momentum reduction on the constraint surface (line 331) reproducing Eqs. (23) and (24). -/
theorem momentum_hamilton_eom_reduction (σ : ℝ) (u π : ℝ → ℝ → Fin 2 → ℝ)
    (hc : ∀ s : ℝ, OnConstraintSurface amConstraints (fun y ↦ u y s) (fun y ↦ π y s))
    (x t : ℝ) :
    (timeDeriv u 0 x t -
        genFuncDerivPi (amHamWithMomenta σ) (fun y ↦ u y t) (fun y ↦ π y t) x 0 =
        amEomPhi σ u x t) ∧
      (timeDeriv u 1 x t -
        genFuncDerivPi (amHamWithMomenta σ) (fun y ↦ u y t) (fun y ↦ π y t) x 1 =
        amEomPsi σ u x t) ∧
      (timeDeriv π 0 x t -
        (-genFuncDerivPhi (amHamWithMomenta σ) (fun y ↦ u y t) (fun y ↦ π y t) x 0) =
        amEomPsi σ u (-x) t) ∧
      (timeDeriv π 1 x t -
        (-genFuncDerivPhi (amHamWithMomenta σ) (fun y ↦ u y t) (fun y ↦ π y t) x 1) =
        -amEomPhi σ u (-x) t) := by
  have hc_eq := fun s y ↦ (onConstraintSurface_amConstraints_iff _ _).mp (hc s) y
  have ht0 : timeDeriv π 0 x t = timeDeriv u 1 (-x) t := by
    rw [timeDeriv_def, timeDeriv_def, show (fun s ↦ π x s 0) = fun s ↦ u (-x) s 1 from
      funext fun s ↦ (hc_eq s x).1]
  have ht1 : timeDeriv π 1 x t = -timeDeriv u 0 (-x) t := by
    rw [timeDeriv_def, timeDeriv_def, show (fun s ↦ π x s 1) = fun s ↦ -u (-x) s 0 from
      funext fun s ↦ (hc_eq s x).2, deriv.fun_neg]
  have hxx0 : spatialIterDeriv 2 (fun y ↦ π y t) 0 x = spaceIterDeriv 2 u 1 (-x) t := by
    rw [spatialIterDeriv_def, show (fun y ↦ π y t 0) = fun y ↦ u (-y) t 1 from
      funext fun y ↦ (hc_eq t y).1, spaceIterDeriv_def]
    simpa only [smul_eq_mul, neg_one_sq, one_mul] using
      iteratedDeriv_comp_neg 2 (fun y ↦ u y t 1) x
  have hxx1 : spatialIterDeriv 2 (fun y ↦ π y t) 1 x = -spaceIterDeriv 2 u 0 (-x) t := by
    rw [spatialIterDeriv_def, show (fun y ↦ π y t 1) = fun y ↦ -u (-y) t 0 from
      funext fun y ↦ (hc_eq t y).2, iteratedDeriv_fun_neg, spaceIterDeriv_def]
    simpa only [smul_eq_mul, neg_one_sq, one_mul] using
      congrArg Neg.neg (iteratedDeriv_comp_neg 2 (fun y ↦ u y t 0) x)
  have h0x := hc_eq t x; have h0n := hc_eq t (-x); rw [neg_neg] at h0n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genFuncDerivPi_amHamWithMomenta_zero, amEomPhi_def,
      spaceIterDeriv_eq_spatialIterDeriv]; ring
  · rw [genFuncDerivPi_amHamWithMomenta_one, amEomPsi_def,
      spaceIterDeriv_eq_spatialIterDeriv]; ring
  · rw [neg_genFuncDerivPhi_amHamWithMomenta_zero, ht0, hxx1, h0x.1, h0x.2, h0n.1, h0n.2,
      amEomPsi_def, neg_neg]; ring
  · rw [neg_genFuncDerivPhi_amHamWithMomenta_one, ht1, hxx0, h0x.1, h0x.2, h0n.1, h0n.2,
      amEomPhi_def, neg_neg]; ring

/-- Reduced real AM Hamiltonian density (Eq. (47), line 335). -/
def amReducedHamReal (σ : ℝ) (p : SpatialJet 2 1 × SpatialJet 2 1) : ℝ :=
  p.1 0 1 * p.2 0 1 + p.1 1 1 * p.2 1 1 -
    σ * ((p.1 0 0 ^ 2 - p.1 1 0 ^ 2) * (p.2 0 0 ^ 2 - p.2 1 0 ^ 2) +
      4 * p.1 0 0 * p.1 1 0 * p.2 0 0 * p.2 1 0)
theorem amReducedHamReal_def (σ : ℝ) (p : SpatialJet 2 1 × SpatialJet 2 1) :
    amReducedHamReal σ p = p.1 0 1 * p.2 0 1 + p.1 1 1 * p.2 1 1 -
      σ * ((p.1 0 0 ^ 2 - p.1 1 0 ^ 2) * (p.2 0 0 ^ 2 - p.2 1 0 ^ 2) +
        4 * p.1 0 0 * p.1 1 0 * p.2 0 0 * p.2 1 0) := (rfl)
theorem contDiff_amReducedHamReal (σ : ℝ) : ContDiff ℝ ∞ (amReducedHamReal σ) := by
  change ContDiff ℝ ∞ (fun p : SpatialJet 2 1 × SpatialJet 2 1 ↦ amReducedHamReal σ p)
  simp only [amReducedHamReal_def]; fun_prop

private lemma fderiv_amReducedHamReal_apply (σ : ℝ) (p v : SpatialJet 2 1 × SpatialJet 2 1) :
    fderiv ℝ (amReducedHamReal σ) p v =
      (v.1 0 1 * p.2 0 1 + p.1 0 1 * v.2 0 1) + (v.1 1 1 * p.2 1 1 + p.1 1 1 * v.2 1 1) -
      σ * dQuartic (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)
        (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0) := by
  refine fderiv_apply_eq_of_hasDerivAt
    ((contDiff_amReducedHamReal σ).differentiable (by simp) p) ?_
  refine ((hasDerivAt_quadPart σ p v 0 1).congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
    |>.congr_deriv (by ring)
  simp only [amReducedHamReal_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Generalized functional derivative of `amReducedHamReal σ` and reduction from
`amHamWithMomenta` (lines 333–336). -/
theorem genFuncDeriv_amReducedHamReal (σ : ℝ) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : ℝ) :
    genFuncDeriv (amReducedHamReal σ) φ x 0 = 2 * (spatialIterDeriv 2 φ 0 (-x) -
        2 * σ * (φ x 0 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2) + 2 * φ x 1 * φ (-x) 0 * φ (-x) 1)) ∧
      genFuncDeriv (amReducedHamReal σ) φ x 1 = 2 * (spatialIterDeriv 2 φ 1 (-x) -
        2 * σ * (-φ x 1 * (φ (-x) 0 ^ 2 - φ (-x) 1 ^ 2) + 2 * φ x 0 * φ (-x) 0 * φ (-x) 1)) := by
  constructor <;>
  · rw [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, neg_one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, spatialPartialLoc_def, spatialPartialRefl_def,
      fderiv_amReducedHamReal_apply, dQuartic, Pi.zero_apply, Pi.single_apply, fin_ne, ↓reduceIte,
      spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, spatialIterDeriv_zero, zero_mul,
      mul_zero, add_zero, sub_zero, zero_sub, zero_add, mul_one,
      deriv_spatialIterDeriv_one_neg hφ, ← spatialIterDeriv_succ 1, one_add_one_eq_two]; ring

theorem amReducedHamReal_sub_amHamWithMomenta (σ : ℝ) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) {π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface amConstraints φ π)
    (x : ℝ) :
    amReducedHamReal σ (spatialJetPair 2 1 φ x) -
        amHamWithMomenta σ (spatialJetPair (2 + 2) 2 (packPhase φ π) x) =
      -deriv (fun y ↦ deriv (fun z ↦ φ z 0) y * φ (-y) 0 +
        deriv (fun z ↦ φ z 1) y * φ (-y) 1) x := by
  have hsub := amTotalHamWithMultipliers_sub_amHamWithMomenta σ hφ π x
  rw [amTotalHamWithMultipliers_def, smearConstraintDensity_def, smearConstraintDensity_def,
    (onConstraintSurface_def amConstraints φ π).mp hc 0 x,
    (onConstraintSurface_def amConstraints φ π).mp hc 1 x, mul_zero, mul_zero,
    add_zero, add_zero] at hsub
  have heq : amBaseHamDensity σ (spatialJetPair (2 + 2) 1 (packPhase φ π) x) =
      amReducedHamReal σ (spatialJetPair 2 1 φ x) := by
    simp only [amBaseHamDensity_def, amReducedHamReal_def, spatialJetPair_fst, spatialJetPair_snd,
      spatialJet_apply, spatialIterDeriv_packPhase_castAdd]
  rwa [heq] at hsub

/-- Reduced complex AM Hamiltonian density. -/
def amReducedHamComplex (σ : ℝ) (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) : ℂ :=
  (1 / 2 : ℂ) * (p.1 1 * star (p.2 1) + p.2 1 * star (p.1 1)) -
    ((σ : ℂ) / 2) * (p.2 0 ^ 2 * star (p.1 0) ^ 2 + p.1 0 ^ 2 * star (p.2 0) ^ 2)
theorem amReducedHamComplex_def (σ : ℝ) (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    amReducedHamComplex σ p = (1 / 2 : ℂ) * (p.1 1 * star (p.2 1) + p.2 1 * star (p.1 1)) -
      ((σ : ℂ) / 2) * (p.2 0 ^ 2 * star (p.1 0) ^ 2 + p.1 0 ^ 2 * star (p.2 0) ^ 2) := (rfl)

/-- `sechSoliton` (`σ = -1`) solves `amComplexPDE`, real coupled EOMs, and generalized EL. -/
theorem sechSoliton_amComplexPDE (x t : ℝ) : amComplexPDE (-1) sechSoliton x t = 0 := by
  simpa only [amComplexPDE_def, Complex.ofReal_neg, Complex.ofReal_one] using
    sechSoliton_am_solution x t
theorem sechSolitonRealField_amEomPsi (x t : ℝ) : amEomPsi (-1) sechSolitonRealField x t = 0 := by
  rw [amEomPsi_def, sechSolitonRealField_neg_x]
  linear_combination sechSolitonRealField_eom_first x t
theorem sechSolitonRealField_amEomPhi (x t : ℝ) : amEomPhi (-1) sechSolitonRealField x t = 0 := by
  rw [amEomPhi_def, sechSolitonRealField_neg_x]
  linear_combination sechSolitonRealField_eom_second x t
theorem sechSolitonRealField_generalizedEulerLagrange (x t : ℝ) (α : Fin 2) :
    generalizedEulerLagrange (amRealLag (-1)) sechSolitonRealField x t α = 0 := by
  have hc2 : ContDiff ℝ 2 (Function.uncurry sechSolitonRealField) :=
    contDiff_sechSolitonRealField.of_le (by simp)
  fin_cases α
  · rw [Fin.zero_eta, generalizedEulerLagrange_amRealLag_zero (-1) hc2,
      sechSolitonRealField_amEomPsi, mul_zero]
  · rw [Fin.mk_one, generalizedEulerLagrange_amRealLag_one (-1) hc2,
      sechSolitonRealField_amEomPhi, mul_zero]

/-- Conjugate momentum field for `sechSolitonRealField` on the AM constraint surface. -/
def sechSolitonMomentum (x t : ℝ) : Fin 2 → ℝ :=
  ![sechSolitonRealField (-x) t 1, -sechSolitonRealField (-x) t 0]
theorem sechSolitonMomentum_def (x t : ℝ) :
    sechSolitonMomentum x t =
      ![sechSolitonRealField (-x) t 1, -sechSolitonRealField (-x) t 0] := (rfl)
@[simp] theorem sechSolitonMomentum_zero (x t : ℝ) :
    sechSolitonMomentum x t 0 = sechSolitonRealField (-x) t 1 := by simp [sechSolitonMomentum_def]
@[simp] theorem sechSolitonMomentum_one (x t : ℝ) :
    sechSolitonMomentum x t 1 = -sechSolitonRealField (-x) t 0 := by
  simp [sechSolitonMomentum_def]

/-- `(sechSolitonRealField, sechSolitonMomentum)` lies on the AM constraint surface and solves
all four real Hamilton equations (Eqs. (43)–(46)). -/
theorem sechSoliton_onConstraintSurface (t : ℝ) :
    OnConstraintSurface amConstraints (fun y ↦ sechSolitonRealField y t)
      (fun y ↦ sechSolitonMomentum y t) := by
  rw [onConstraintSurface_amConstraints_iff]; intro x; simp
theorem sechSoliton_real_hamilton_eoms (x t : ℝ) :
    timeDeriv sechSolitonRealField 0 x t =
        genFuncDerivPi (amHamWithMomenta (-1))
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonMomentum y t) x 0 ∧
      timeDeriv sechSolitonRealField 1 x t =
        genFuncDerivPi (amHamWithMomenta (-1))
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonMomentum y t) x 1 ∧
      timeDeriv sechSolitonMomentum 0 x t =
        -genFuncDerivPhi (amHamWithMomenta (-1))
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonMomentum y t) x 0 ∧
      timeDeriv sechSolitonMomentum 1 x t =
        -genFuncDerivPhi (amHamWithMomenta (-1))
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonMomentum y t) x 1 := by
  have hred := momentum_hamilton_eom_reduction (-1) sechSolitonRealField sechSolitonMomentum
    sechSoliton_onConstraintSurface x t
  have hp1 := sechSolitonRealField_amEomPsi x t; have hp2 := sechSolitonRealField_amEomPhi x t
  have hp1n := sechSolitonRealField_amEomPsi (-x) t
  have hp2n := sechSolitonRealField_amEomPhi (-x) t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2609_22066
