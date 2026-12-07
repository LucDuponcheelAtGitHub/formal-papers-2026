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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Hamiltonian Formalism of the LN2 Equation

Formalizes Section 5 (lines 478–555) of Pazarci, Ghazanfari, and
Gahramanov (`arXiv:2609.22066v1`) under standard Lean axioms.

## Source correspondence

Section 5 (lines 478–555) of
`article_arxiv.tex` (`arXiv:2609.22066v1`).

## Formalization Notes

Line 543 claims the momentum Hamilton equations reduce to the spatially reflected equations at
`(-x, t)`; in fact they reduce to the unreflected equations at `(x, t)` (proved in
`ln2Ham_eq_mom_zero_onConstraintSurface`, `ln2Ham_eq_mom_one_onConstraintSurface`, and refuted
pointwise by `ln2Counter_ham_eqs` and `ln2Counter_eom1_at_neg_one_pos`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff SchwartzMap

namespace Papers.arxiv_2609_22066

private def dPot (a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁ : ℝ) : ℝ :=
  (2 * (a₀ ^ 2 + a₁ ^ 2) + (b₀ ^ 2 + b₁ ^ 2)) * (a₀ * da₀ + a₁ * da₁) +
    (a₀ ^ 2 + a₁ ^ 2) * (b₀ * db₀ + b₁ * db₁)
private lemma hda_aff (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
private lemma hda_sq (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ (a + t * b) ^ 2) (2 * a * b) 0 := by
  convert (hda_aff a b).pow 2 using 1; ring
private lemma hda_nsq (a₀ b₀ a₁ b₁ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a₀ + t * b₀) ^ 2 + (a₁ + t * b₁) ^ 2)
      (2 * (a₀ * b₀ + a₁ * b₁)) 0 := by
  convert (hda_sq a₀ b₀).fun_add (hda_sq a₁ b₁) using 1; ring
private lemma hda_pot (a₀ a₁ da₀ da₁ b₀ b₁ db₀ db₁ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((a₀ + t * da₀) ^ 2 + (a₁ + t * da₁) ^ 2) ^ 2 +
        (1 / 2 : ℝ) * ((a₀ + t * da₀) ^ 2 + (a₁ + t * da₁) ^ 2) *
          ((b₀ + t * db₀) ^ 2 + (b₁ + t * db₁) ^ 2))
      (dPot a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁) 0 := by
  have hL := hda_nsq a₀ da₀ a₁ da₁; have hR := hda_nsq b₀ db₀ b₁ db₁
  convert ((hL.pow 2).const_mul (1 / 2 : ℝ)).fun_add
    ((hL.const_mul (1 / 2 : ℝ)).fun_mul hR) using 1; simp [dPot]; ring
private lemma fderiv_apply_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {p : E} (hF : DifferentiableAt ℝ F p) (v : E) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ F (p + t • v)) d 0) : fderiv ℝ F p v = d := by
  have hl : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp0 : p + (0 : ℝ) • v = p := by simp
  have hF0 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := hp0.symm ▸ hF.hasFDerivAt
  exact (by convert hF0.comp_hasDerivAt 0 hl; rfl :
    HasDerivAt (fun t : ℝ ↦ F (p + t • v)) (fderiv ℝ F p v) 0).unique hd
private lemma deriv_re_im {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    (deriv f t).re = deriv (fun s ↦ (f s).re) t ∧
      (deriv f t).im = deriv (fun s ↦ (f s).im) t :=
  ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm⟩
private lemma deriv_neg_two_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (fun y ↦ -(2 * deriv f y)) x = -(2 * iteratedDeriv 2 f x) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from by norm_num] at hf
  have hd := (contDiff_succ_iff_deriv.mp hf).2.2.differentiable one_ne_zero x
  rw [show (fun y ↦ -(2 * deriv f y)) = -fun y ↦ 2 * deriv f y from rfl,
    deriv.neg, deriv_const_mul _ hd, ← iteratedDeriv_one, ← iteratedDeriv_succ']
private lemma fin4_idx : (Fin.castAdd 2 (0 : Fin 2) = 0) ∧ (Fin.castAdd 2 (1 : Fin 2) = 1) ∧
    (Fin.natAdd 2 (0 : Fin 2) = 2) ∧ (Fin.natAdd 2 (1 : Fin 2) = 3) := by decide
private lemma packPhase_idx (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    packPhase φ π x 0 = φ x 0 ∧ packPhase φ π x 1 = φ x 1 ∧
      packPhase φ π x 2 = π x 0 ∧ packPhase φ π x 3 = π x 1 :=
  ⟨packPhase_castAdd φ π x 0, packPhase_castAdd φ π x 1,
    packPhase_natAdd φ π x 0, packPhase_natAdd φ π x 1⟩

/-! ### Section 5.1: LN2 Equation and Real Field Decomposition -/

/-- Complex LN2 nonlocal NLS equation `i u_t - u_{xx} - (|u|^2 + |u(-x)|^2) u = 0`. -/
def ln2ComplexPDE (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ u x s) t - iteratedDeriv 2 (fun y ↦ u y t) x -
    (((‖u x t‖ ^ 2 + ‖u (-x) t‖ ^ 2 : ℝ) : ℂ) * u x t)
theorem ln2ComplexPDE_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : ln2ComplexPDE u x t =
    Complex.I * deriv (fun s ↦ u x s) t - iteratedDeriv 2 (fun y ↦ u y t) x -
      (((‖u x t‖ ^ 2 + ‖u (-x) t‖ ^ 2 : ℝ) : ℂ) * u x t) := (rfl)

/-- First coupled real LN2 equation (Eq. (80)). -/
def ln2Eom1 (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ := timeDeriv u 1 x t +
  spaceIterDeriv 2 u 0 x t + u x t 0 * (u x t 0 ^ 2 + u x t 1 ^ 2) +
  u x t 0 * (u (-x) t 0 ^ 2 + u (-x) t 1 ^ 2)
/-- Second coupled real LN2 equation (Eq. (81)). -/
def ln2Eom2 (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ := timeDeriv u 0 x t -
  spaceIterDeriv 2 u 1 x t - u x t 1 * (u x t 0 ^ 2 + u x t 1 ^ 2) -
  u x t 1 * (u (-x) t 0 ^ 2 + u (-x) t 1 ^ 2)
theorem ln2Eom1_def (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ln2Eom1 u x t = timeDeriv u 1 x t +
    spaceIterDeriv 2 u 0 x t + u x t 0 * (u x t 0 ^ 2 + u x t 1 ^ 2) +
    u x t 0 * (u (-x) t 0 ^ 2 + u (-x) t 1 ^ 2) := (rfl)
theorem ln2Eom2_def (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ln2Eom2 u x t = timeDeriv u 0 x t -
    spaceIterDeriv 2 u 1 x t - u x t 1 * (u x t 0 ^ 2 + u x t 1 ^ 2) -
    u x t 1 * (u (-x) t 0 ^ 2 + u (-x) t 1 ^ 2) := (rfl)

/-- Equivalence between `ln2ComplexPDE u x t = 0` and Eqs. (80)–(81). -/
theorem ln2ComplexPDE_eq_zero_iff {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u x s) t) (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    ln2ComplexPDE u x t = 0 ↔
      ln2Eom1 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t = 0 ∧
        ln2Eom2 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t = 0 := by
  have hdt := deriv_re_im ht
  have h1 : ∀ y, DifferentiableAt ℝ (fun z ↦ u z t) y :=
    fun y ↦ (hx.of_le one_le_two).differentiable one_ne_zero y
  have hdx : (iteratedDeriv 2 (fun y ↦ u y t) x).re = iteratedDeriv 2 (fun y ↦ (u y t).re) x ∧
      (iteratedDeriv 2 (fun y ↦ u y t) x).im = iteratedDeriv 2 (fun y ↦ (u y t).im) x := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from by norm_num] at hx
    simp only [iteratedDeriv_succ' (n := 1), iteratedDeriv_one,
      show deriv (fun y ↦ (u y t).re) = fun y ↦ (deriv (fun z ↦ u z t) y).re from
        funext fun y ↦ (deriv_re_im (h1 y)).1.symm,
      show deriv (fun y ↦ (u y t).im) = fun y ↦ (deriv (fun z ↦ u z t) y).im from
        funext fun y ↦ (deriv_re_im (h1 y)).2.symm]
    exact deriv_re_im ((contDiff_succ_iff_deriv.mp hx).2.2.differentiable one_ne_zero x)
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  simp only [ln2ComplexPDE_def, ln2Eom1_def, ln2Eom2_def, timeDeriv_def, spaceIterDeriv_def,
    complexFieldToRealPair_zero, complexFieldToRealPair_one, Complex.sub_re, Complex.mul_re,
    Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, hdt.1, hdt.2, hdx.1, hdx.2, hn]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Section 5.2: Complex and Real Lagrangians and Generalized Euler–Lagrange Equations -/

/-- Complex LN2 Lagrangian density. -/
def ln2ComplexLag (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  -(star (u x t) * deriv (fun s ↦ u x s) t).im + ‖deriv (fun y ↦ u y t) x‖ ^ 2 -
    (1 / 2 : ℝ) * ‖u x t‖ ^ 4 - (1 / 2 : ℝ) * ‖u x t‖ ^ 2 * ‖u (-x) t‖ ^ 2
theorem ln2ComplexLag_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : ln2ComplexLag u x t =
    -(star (u x t) * deriv (fun s ↦ u x s) t).im + ‖deriv (fun y ↦ u y t) x‖ ^ 2 -
      (1 / 2 : ℝ) * ‖u x t‖ ^ 4 - (1 / 2 : ℝ) * ‖u x t‖ ^ 2 * ‖u (-x) t‖ ^ 2 := (rfl)

/-- Real two-component LN2 Lagrangian density on `FieldJet 2 1 × FieldJet 2 1`. -/
def ln2RealLag (p : FieldJet 2 1 × FieldJet 2 1) : ℝ :=
  -(p.1.2 0 0) * p.1.1 1 + p.1.2 1 0 * p.1.1 0 + p.1.2 0 1 ^ 2 + p.1.2 1 1 ^ 2 -
    (1 / 2 : ℝ) * (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) ^ 2 -
    (1 / 2 : ℝ) * (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) * (p.2.2 0 0 ^ 2 + p.2.2 1 0 ^ 2)
theorem ln2RealLag_def (p : FieldJet 2 1 × FieldJet 2 1) : ln2RealLag p =
    -(p.1.2 0 0) * p.1.1 1 + p.1.2 1 0 * p.1.1 0 + p.1.2 0 1 ^ 2 + p.1.2 1 1 ^ 2 -
      (1 / 2 : ℝ) * (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) ^ 2 -
      (1 / 2 : ℝ) * (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) * (p.2.2 0 0 ^ 2 + p.2.2 1 0 ^ 2) := (rfl)

/-- Equivalence of the complex and real LN2 Lagrangian densities. -/
theorem ln2ComplexLag_eq_ln2RealLag {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u x s) t) (hx : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    ln2ComplexLag u x t = ln2RealLag (spaceTimeJetPair 2 1
      (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t) := by
  have hdt := deriv_re_im ht; have hdx := deriv_re_im hx
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn4 : ‖u x t‖ ^ 4 = ((u x t).re ^ 2 + (u x t).im ^ 2) ^ 2 := by
    rw [show ‖u x t‖ ^ 4 = (‖u x t‖ ^ 2) ^ 2 by ring, hn]
  simp only [ln2ComplexLag_def, ln2RealLag_def, spaceTimeJetPair_fst, spaceTimeJetPair_snd,
    spaceTimeJet_fst, spaceTimeJet_snd, Fin.val_zero, Fin.val_one, spaceIterDeriv_zero,
    spaceIterDeriv_one, timeDeriv_def, complexFieldToRealPair_zero, complexFieldToRealPair_one,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hdt.1, hdt.2, hdx.1, hdx.2, hn, hn4]; ring

/-- `ln2RealLag` is `C^∞`-smooth on `FieldJet 2 1 × FieldJet 2 1`. -/
theorem contDiff_ln2RealLag : ContDiff ℝ ∞ ln2RealLag := by
  change ContDiff ℝ ∞ (fun p ↦ ln2RealLag p); simp_rw [ln2RealLag_def]; fun_prop

private lemma fderiv_ln2RealLag (p v : FieldJet 2 1 × FieldJet 2 1) :
    fderiv ℝ ln2RealLag p v = -(v.1.2 0 0 * p.1.1 1 + p.1.2 0 0 * v.1.1 1) +
      (v.1.2 1 0 * p.1.1 0 + p.1.2 1 0 * v.1.1 0) + 2 * p.1.2 0 1 * v.1.2 0 1 +
      2 * p.1.2 1 1 * v.1.2 1 1 - dPot (p.1.2 0 0) (p.1.2 1 0) (p.2.2 0 0) (p.2.2 1 0)
        (v.1.2 0 0) (v.1.2 1 0) (v.2.2 0 0) (v.2.2 1 0) := by
  refine fderiv_apply_eq_of_hasDerivAt (contDiff_ln2RealLag.differentiable (by simp) p) v ?_
  have h1 := ((hda_aff (p.1.2 0 0) (v.1.2 0 0)).neg.fun_mul (hda_aff (p.1.1 1) (v.1.1 1))).fun_add
    ((hda_aff (p.1.2 1 0) (v.1.2 1 0)).fun_mul (hda_aff (p.1.1 0) (v.1.1 0)))
  convert (h1.fun_add ((hda_sq (p.1.2 0 1) (v.1.2 0 1)).fun_add
    (hda_sq (p.1.2 1 1) (v.1.2 1 1)))).fun_sub (hda_pot (p.1.2 0 0) (p.1.2 1 0)
    (v.1.2 0 0) (v.1.2 1 0) (p.2.2 0 0) (p.2.2 1 0) (v.2.2 0 0) (v.2.2 1 0)) using 1
  · ext t; simp only [ln2RealLag_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  · simp [dPot]; ring

private lemma partialVelLoc_ln2RealLag (p : FieldJet 2 1 × FieldJet 2 1) (α : Fin 2) :
    partialVelLoc ln2RealLag p α = if α = 0 then p.1.2 1 0 else -p.1.2 0 0 := by
  rw [partialVelLoc_def, fderiv_ln2RealLag]; fin_cases α <;> simp [dPot]
private lemma partialVelRefl_ln2RealLag (p : FieldJet 2 1 × FieldJet 2 1) (α : Fin 2) :
    partialVelRefl ln2RealLag p α = 0 := by
  rw [partialVelRefl_def, fderiv_ln2RealLag]; fin_cases α <;> simp [dPot]
private lemma partialJetLoc_ln2RealLag (p : FieldJet 2 1 × FieldJet 2 1) (α k : Fin 2) :
    partialJetLoc ln2RealLag p α k = if k = 0 then (if α = 0 then -p.1.1 1 else p.1.1 0) -
        2 * p.1.2 α 0 * (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) -
        p.1.2 α 0 * (p.2.2 0 0 ^ 2 + p.2.2 1 0 ^ 2) else 2 * p.1.2 α 1 := by
  rw [partialJetLoc_def, fderiv_ln2RealLag]; fin_cases α <;> fin_cases k <;> simp [dPot] <;> ring
private lemma partialJetRefl_ln2RealLag (p : FieldJet 2 1 × FieldJet 2 1) (α k : Fin 2) :
    partialJetRefl ln2RealLag p α k =
      if k = 0 then -(p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) * p.2.2 α 0 else 0 := by
  rw [partialJetRefl_def, fderiv_ln2RealLag]; fin_cases α <;> fin_cases k <;> simp [dPot] <;> ring
private lemma gel_ln2RealLag {u : ℝ → ℝ → Fin 2 → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x t : ℝ) (α : Fin 2) : generalizedEulerLagrange ln2RealLag u x t α =
      if α = 0 then -2 * ln2Eom1 u x t else 2 * ln2Eom2 u x t := by
  have hd2 : ∀ β : Fin 2, deriv (fun y ↦ 2 * spaceIterDeriv 1 u β y t) x =
      2 * spaceIterDeriv 2 u β x t := fun β ↦ by
    have h1 : ContDiff ℝ 1 (fun y ↦ spaceIterDeriv 1 u β y t) :=
      (contDiff_spaceIterDeriv (k := 1) (m := 1) hu β).comp (contDiff_id.prodMk contDiff_const)
    rw [deriv_const_mul _ (h1.differentiable one_ne_zero x), ← spaceIterDeriv_succ 1]
  rw [generalizedEulerLagrange_def, eulerLagrangeLocal_def, eulerLagrangeReflected_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [partialJetLoc_ln2RealLag, partialVelLoc_ln2RealLag, partialJetRefl_ln2RealLag,
    partialVelRefl_ln2RealLag, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
    neg_one_mul, iteratedDeriv_zero, iteratedDeriv_one, spaceTimeJetPair_fst,
    spaceTimeJetPair_snd, spaceTimeJet_fst, spaceTimeJet_snd, spaceIterDeriv_zero, neg_neg]
  fin_cases α <;> dsimp only <;> [rw [Fin.zero_eta]; rw [Fin.mk_one]]
  · simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, deriv_const, timeDeriv_def,
      ln2Eom1_def]; rw [hd2 0]; ring
  · simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, deriv_const, timeDeriv_def,
      ln2Eom2_def]
    rw [hd2 1, show (fun s : ℝ ↦ -u x s 0) = -fun s : ℝ ↦ u x s 0 from rfl, deriv.neg]; ring

/-- First generalized Euler–Lagrange equation of `ln2RealLag` reproduces `-2 * ln2Eom1`. -/
theorem generalizedEulerLagrange_ln2RealLag_zero {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrange ln2RealLag u x t 0 = -2 * ln2Eom1 u x t := by
  simp [gel_ln2RealLag hu x t 0]
/-- Second generalized Euler–Lagrange equation of `ln2RealLag` reproduces `2 * ln2Eom2`. -/
theorem generalizedEulerLagrange_ln2RealLag_one {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrange ln2RealLag u x t 1 = 2 * ln2Eom2 u x t := by
  simp [gel_ln2RealLag hu x t 1]
theorem generalizedEulerLagrangeRefl_ln2RealLag_zero {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrangeRefl ln2RealLag u x t 0 = -2 * ln2Eom1 u (-x) t := by
  rw [generalizedEulerLagrangeRefl_eq_neg, generalizedEulerLagrange_ln2RealLag_zero hu (-x) t]
theorem generalizedEulerLagrangeRefl_ln2RealLag_one {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrangeRefl ln2RealLag u x t 1 = 2 * ln2Eom2 u (-x) t := by
  rw [generalizedEulerLagrangeRefl_eq_neg, generalizedEulerLagrange_ln2RealLag_one hu (-x) t]
theorem generalizedEulerLagrange_ln2RealLag_eq_zero_iff {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    (∀ α : Fin 2, generalizedEulerLagrange ln2RealLag u x t α = 0) ↔
      ln2Eom1 u x t = 0 ∧ ln2Eom2 u x t = 0 := by
  rw [Fin.forall_fin_two, generalizedEulerLagrange_ln2RealLag_zero hu x t,
    generalizedEulerLagrange_ln2RealLag_one hu x t]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Section 5.3: Velocity Hessian, Momenta, Constraints, and Dirac–Bergmann Consistency -/

private lemma ln2RealLag_affineVel (v₁ v₂ : Fin 2 → ℝ) (s₁ s₂ : SpatialJet 2 1) :
    ln2RealLag ((v₁, s₁), (v₂, s₂)) =
      (s₁ 0 1 ^ 2 + s₁ 1 1 ^ 2 - (1 / 2 : ℝ) * (s₁ 0 0 ^ 2 + s₁ 1 0 ^ 2) ^ 2 -
        (1 / 2 : ℝ) * (s₁ 0 0 ^ 2 + s₁ 1 0 ^ 2) * (s₂ 0 0 ^ 2 + s₂ 1 0 ^ 2)) +
      (∑ α : Fin 2, (if α = 0 then s₁ 1 0 else -s₁ 0 0) * v₁ α) +
      (∑ α : Fin 2, (0 : ℝ) * v₂ α) := by
  simp only [ln2RealLag_def, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, zero_mul, add_zero]; ring

/-- The local velocity Hessian matrix of `ln2RealLag` vanishes identically. -/
@[simp] theorem velocityHessian_ln2RealLag_eq_zero (p : FieldJet 2 1 × FieldJet 2 1)
    (i j : Fin 2) : velocityHessian ln2RealLag p i j = 0 :=
  velocityHessian_eq_zero_of_affineVel ln2RealLag_affineVel p i j

/-- All four local, cross, and reflected blocks of `genVelocityHessian` vanish for `ln2RealLag`
(line 502). -/
@[simp] theorem genVelocityHessian_ln2RealLag_eq_zero (p : FieldJet 2 1 × FieldJet 2 1)
    (a b i j : Fin 2) : genVelocityHessian ln2RealLag p a b i j = 0 :=
  genVelocityHessian_eq_zero_of_affineVel ln2RealLag_affineVel p a b i j

@[simp] theorem genVelocityHessianDiag_ln2RealLag_eq_zero (u : ℝ → ℝ → Fin 2 → ℝ)
    (x t : ℝ) (i j : Fin 2) : genVelocityHessianDiag ln2RealLag u x t i j = 0 :=
  genVelocityHessianDiag_eq_zero_of_affineVel ln2RealLag_affineVel u x t i j

@[simp] theorem genVelocityHessianRefl_ln2RealLag_eq_zero (u : ℝ → ℝ → Fin 2 → ℝ)
    (x t : ℝ) (i j : Fin 2) : genVelocityHessianRefl ln2RealLag u x t i j = 0 :=
  genVelocityHessianRefl_eq_zero_of_affineVel ln2RealLag_affineVel u x t i j

@[simp] theorem genVelocityMomentum_ln2RealLag_zero (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    genVelocityMomentum ln2RealLag u x t 0 = u x t 1 := by
  rw [genVelocityMomentum_def, partialVelLoc_ln2RealLag, partialVelRefl_ln2RealLag]; simp
@[simp] theorem genVelocityMomentum_ln2RealLag_one (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    genVelocityMomentum ln2RealLag u x t 1 = -u x t 0 := by
  rw [genVelocityMomentum_def, partialVelLoc_ln2RealLag, partialVelRefl_ln2RealLag]; simp

/-- Primary Dirac–Bergmann constraints `c₁ = π_φ - ψ` and `c₂ = π_ψ + φ`. -/
def ln2Constraints : Fin 2 → ℝ → SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2 → ℝ :=
  ![linearMomentumConstraint 0 (fun _ φLoc _ ↦ φLoc 1),
    linearMomentumConstraint 1 (fun _ φLoc _ ↦ -φLoc 0)]
theorem ln2Constraints_def : ln2Constraints =
    ![linearMomentumConstraint 0 (fun _ φLoc _ ↦ φLoc 1),
      linearMomentumConstraint 1 (fun _ φLoc _ ↦ -φLoc 0)] := (rfl)
@[simp] theorem ln2Constraints_zero (x : ℝ) (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    ln2Constraints 0 x p = linearMomentumConstraint (n := 2) 0 (fun _ φL _ ↦ φL 1) x p := by
  simp [ln2Constraints_def]
@[simp] theorem ln2Constraints_one (x : ℝ) (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    ln2Constraints 1 x p = linearMomentumConstraint (n := 2) 1 (fun _ φL _ ↦ -φL 0) x p := by
  simp [ln2Constraints_def]

@[simp] theorem onConstraintSurface_ln2Constraints_iff (φ π : ℝ → Fin 2 → ℝ) :
    OnConstraintSurface ln2Constraints φ π ↔ ∀ x : ℝ, π x 0 = φ x 1 ∧ π x 1 = -φ x 0 := by
  simp only [onConstraintSurface_def, Fin.forall_fin_two, ln2Constraints_zero,
    ln2Constraints_one, linearMomentumConstraint_def, spatialJetPair_fst, spatialJet_apply,
    Fin.val_zero, spatialIterDeriv_zero, packPhase_castAdd, packPhase_natAdd, sub_eq_zero,
    sub_neg_eq_add, add_eq_zero_iff_eq_neg]
  exact ⟨fun ⟨h0, h1⟩ x ↦ ⟨h0 x, h1 x⟩, fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩⟩

/-- Canonical Legendre Hamiltonian density `ℋ_L` of LN2. -/
def ln2BaseHamDensity (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) : ℝ :=
  -(p.1 (Fin.castAdd 2 0) 1 ^ 2) - p.1 (Fin.castAdd 2 1) 1 ^ 2 +
    (1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2) ^ 2 +
    (1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2) *
      (p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2)
theorem ln2BaseHamDensity_def (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    ln2BaseHamDensity p = -(p.1 (Fin.castAdd 2 0) 1 ^ 2) - p.1 (Fin.castAdd 2 1) 1 ^ 2 +
      (1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2) ^ 2 +
      (1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2) *
        (p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2) := (rfl)

theorem legendreHamStd_ln2RealLag_eq (φ π φ_t : ℝ → Fin 2 → ℝ) (x : ℝ) :
    legendreHamStd ln2RealLag φ π φ_t x = ln2BaseHamDensity (spatialJetPair 4 2 (packPhase φ π) x)
      + (π x 0 - φ x 1) * φ_t x 0 + (π x 1 + φ x 0) * φ_t x 1 := by
  simp only [legendreHamStd_def, Fin.sum_univ_two, ln2RealLag_def, ln2BaseHamDensity_def,
    spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero, Fin.val_one,
    spatialIterDeriv_zero, spatialIterDeriv_packPhase_castAdd]; ring
theorem legendreHamStd_ln2RealLag_onConstraintSurface {φ π : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface ln2Constraints φ π) (φ_t : ℝ → Fin 2 → ℝ) (x : ℝ) :
    legendreHamStd ln2RealLag φ π φ_t x =
      ln2BaseHamDensity (spatialJetPair 4 2 (packPhase φ π) x) := by
  have h := (onConstraintSurface_ln2Constraints_iff φ π).mp hc x
  rw [legendreHamStd_ln2RealLag_eq, h.1, h.2]; ring
theorem legendreHamSym_ln2RealLag_eq (φ π φ_t : ℝ → Fin 2 → ℝ) (x : ℝ) :
    legendreHamSym ln2RealLag φ π φ_t x =
      ln2BaseHamDensity (spatialJetPair 4 2 (packPhase φ π) x) +
        (1 / 2 : ℝ) * (π x 0 * φ_t x 0 + π (-x) 0 * φ_t (-x) 0 +
          π x 1 * φ_t x 1 + π (-x) 1 * φ_t (-x) 1) - (φ x 1 * φ_t x 0 - φ x 0 * φ_t x 1) := by
  simp only [legendreHamSym_def, Fin.sum_univ_two, ln2RealLag_def, ln2BaseHamDensity_def,
    spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero, Fin.val_one,
    spatialIterDeriv_zero, spatialIterDeriv_packPhase_castAdd]; ring
theorem integral_legendreHamSym_ln2RealLag_onConstraintSurface {φ π : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface ln2Constraints φ π) (φ_t : ℝ → Fin 2 → ℝ)
    (hπ : ∀ α : Fin 2, Integrable (fun x : ℝ ↦ π x α * φ_t x α))
    (hL : Integrable (fun x : ℝ ↦
      ln2RealLag ((φ_t x, spatialJet 2 1 φ x), (φ_t (-x), spatialJet 2 1 φ (-x))))) :
    (∫ x : ℝ, legendreHamSym ln2RealLag φ π φ_t x) =
      ∫ x : ℝ, ln2BaseHamDensity (spatialJetPair 4 2 (packPhase φ π) x) := by
  rw [integral_legendreHamSym_eq_std ln2RealLag φ π φ_t hπ hL]
  exact integral_congr_ae (.of_forall fun x ↦
    legendreHamStd_ln2RealLag_onConstraintSurface hc φ_t x)

/-- Total Hamiltonian density `ℋ_{LN2} = ℋ_L + λ_1 c_1 + λ_2 c_2`. -/
def ln2TotalHamWithMultipliers (lam : Fin 2 → ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) : ℝ :=
  ln2BaseHamDensity p + smearConstraintDensity (lam 0) (ln2Constraints 0) x p +
    smearConstraintDensity (lam 1) (ln2Constraints 1) x p
theorem ln2TotalHamWithMultipliers_def (lam : Fin 2 → ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) : ln2TotalHamWithMultipliers lam x p =
    ln2BaseHamDensity p + smearConstraintDensity (lam 0) (ln2Constraints 0) x p +
      smearConstraintDensity (lam 1) (ln2Constraints 1) x p := (rfl)

/-- First Lagrange multiplier `λ_1`. -/
def ln2Lambda1 (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ := iteratedDeriv 2 (fun y ↦ φ y 1) x +
  φ x 1 * (φ x 0 ^ 2 + φ x 1 ^ 2) + φ x 1 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2)
/-- Second Lagrange multiplier `λ_2`. -/
def ln2Lambda2 (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ := -iteratedDeriv 2 (fun y ↦ φ y 0) x -
  φ x 0 * (φ x 0 ^ 2 + φ x 1 ^ 2) - φ x 0 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2)
theorem ln2Lambda1_def (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ln2Lambda1 φ x =
    iteratedDeriv 2 (fun y ↦ φ y 1) x + φ x 1 * (φ x 0 ^ 2 + φ x 1 ^ 2) +
      φ x 1 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) := (rfl)
theorem ln2Lambda2_def (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ln2Lambda2 φ x =
    -iteratedDeriv 2 (fun y ↦ φ y 0) x - φ x 0 * (φ x 0 ^ 2 + φ x 1 ^ 2) -
      φ x 0 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) := (rfl)

private lemma fderiv_ln2TotalHamWithMultipliers (lam : Fin 2 → ℝ → ℝ) (y : ℝ)
    (p v : SpatialJet 4 2 × SpatialJet 4 2) :
    fderiv ℝ (ln2TotalHamWithMultipliers lam y) p v = -(2 * p.1 0 1 * v.1 0 1) -
      2 * p.1 1 1 * v.1 1 1 + dPot (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0) (v.1 0 0) (v.1 1 0)
        (v.2 0 0) (v.2 1 0) + lam 0 y * (v.1 2 0 - v.1 1 0) + lam 1 y * (v.1 3 0 + v.1 0 0) := by
  have hcd : ContDiff ℝ ∞ (ln2TotalHamWithMultipliers lam y) := by
    change ContDiff ℝ ∞ (fun q ↦ ln2TotalHamWithMultipliers lam y q)
    simp_rw [ln2TotalHamWithMultipliers_def, ln2BaseHamDensity_def, smearConstraintDensity_def,
      ln2Constraints_zero, ln2Constraints_one, linearMomentumConstraint_def]; fun_prop
  refine fderiv_apply_eq_of_hasDerivAt (hcd.differentiable (by simp) p) v ?_
  have h1 := (hda_sq (p.1 0 1) (v.1 0 1)).neg.fun_sub (hda_sq (p.1 1 1) (v.1 1 1))
  have hc1 := ((hda_aff (p.1 2 0) (v.1 2 0)).fun_sub (hda_aff (p.1 1 0) (v.1 1 0))).const_mul
    (lam 0 y)
  have hc2 := ((hda_aff (p.1 3 0) (v.1 3 0)).fun_add (hda_aff (p.1 0 0) (v.1 0 0))).const_mul
    (lam 1 y)
  convert ((h1.fun_add (hda_pot (p.1 0 0) (p.1 1 0) (v.1 0 0) (v.1 1 0)
    (p.2 0 0) (p.2 1 0) (v.2 0 0) (v.2 1 0))).fun_add hc1).fun_add hc2 using 1
  · ext t; simp only [ln2TotalHamWithMultipliers_def, ln2BaseHamDensity_def,
      smearConstraintDensity_def, ln2Constraints_zero, ln2Constraints_one,
      linearMomentumConstraint_def, fin4_idx, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

private lemma spatialPartial_ln2TotalHam_pos {lam : Fin 2 → ℝ → ℝ} {y : ℝ}
    {k : Fin 3} (hk : k ≠ 0) (p : SpatialJet 4 2 × SpatialJet 4 2) (α : Fin 4) :
    spatialPartialLoc (ln2TotalHamWithMultipliers lam y) p α k =
      (if α = 0 ∧ k = 1 then -(2 * p.1 0 1) else if α = 1 ∧ k = 1 then -(2 * p.1 1 1) else 0) ∧
    spatialPartialRefl (ln2TotalHamWithMultipliers lam y) p α k = 0 := by
  rw [spatialPartialLoc_def, spatialPartialRefl_def,
    fderiv_ln2TotalHamWithMultipliers, fderiv_ln2TotalHamWithMultipliers]
  fin_cases α <;> fin_cases k <;> simp [dPot] at hk ⊢

private lemma genFuncDerivPiNonAut_ln2TotalHam (lam : Fin 2 → ℝ → ℝ)
    (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) (β : Fin 2) :
    genFuncDerivPiNonAut (n := 2) (ln2TotalHamWithMultipliers lam) φ π x β = lam β x := by
  rw [genFuncDerivPiNonAut_def, genFuncDerivNonAut_orderZero _ (packPhase φ π) x
      (Fin.natAdd 2 β) (fun y k hk ↦ by
        fin_cases β
        · simpa [show Fin.natAdd 2 ⟨0, Nat.zero_lt_two⟩ = (2 : Fin 4) from rfl,
            show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide] using
            spatialPartial_ln2TotalHam_pos hk (spatialJetPair 4 2 (packPhase φ π) y) 2
        · simpa [show Fin.natAdd 2 ⟨1, Nat.one_lt_two⟩ = (3 : Fin 4) from rfl,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide] using
            spatialPartial_ln2TotalHam_pos hk (spatialJetPair 4 2 (packPhase φ π) y) 3),
    spatialPartialLoc_def, spatialPartialRefl_def, fderiv_ln2TotalHamWithMultipliers,
    fderiv_ln2TotalHamWithMultipliers]
  fin_cases β <;> simp [dPot]

private lemma genFuncDerivPhiNonAut_ln2TotalHam (lam : Fin 2 → ℝ → ℝ)
    {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ) (x : ℝ) (β : Fin 2) :
    genFuncDerivPhiNonAut (n := 2) (ln2TotalHamWithMultipliers lam) φ π x β =
      if β = 0 then 2 * iteratedDeriv 2 (fun y ↦ φ y 0) x +
          2 * φ x 0 * (φ x 0 ^ 2 + φ x 1 ^ 2) +
          2 * φ x 0 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) + lam 1 x
      else 2 * iteratedDeriv 2 (fun y ↦ φ y 1) x +
          2 * φ x 1 * (φ x 0 ^ 2 + φ x 1 ^ 2) +
          2 * φ x 1 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) - lam 0 x := by
  have hk1 : (1 : Fin 3) ≠ 0 := by decide
  have hk2 : (2 : Fin 3) ≠ 0 := by decide
  have hP : ∀ y, spatialPartialLoc (ln2TotalHamWithMultipliers lam y)
      (spatialJetPair 4 2 (packPhase φ π) y) (Fin.castAdd 2 β) 1 =
      -(2 * deriv (fun z ↦ φ z β) y) ∧
      spatialPartialLoc (ln2TotalHamWithMultipliers lam y)
        (spatialJetPair 4 2 (packPhase φ π) y) (Fin.castAdd 2 β) 2 = 0 ∧
      spatialPartialRefl (ln2TotalHamWithMultipliers lam y)
        (spatialJetPair 4 2 (packPhase φ π) y) (Fin.castAdd 2 β) 1 = 0 ∧
      spatialPartialRefl (ln2TotalHamWithMultipliers lam y)
        (spatialJetPair 4 2 (packPhase φ π) y) (Fin.castAdd 2 β) 2 = 0 := fun y ↦ by
    fin_cases β <;> dsimp only <;>
        [rw [Fin.zero_eta, fin4_idx.1]; rw [Fin.mk_one, fin4_idx.2.1]] <;>
      exact ⟨by simp [(spatialPartial_ln2TotalHam_pos hk1 _ _).1, spatialIterDeriv_one,
          (packPhase_idx φ π _).1, (packPhase_idx φ π _).2.1],
        (spatialPartial_ln2TotalHam_pos hk2 _ _).1, (spatialPartial_ln2TotalHam_pos hk1 _ _).2,
        (spatialPartial_ln2TotalHam_pos hk2 _ _).2⟩
  rw [genFuncDerivPhiNonAut_def, genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def,
    genFuncDerivNonAutReflected_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_one_mul,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, funext fun y ↦ (hP y).1, funext fun y ↦ (hP y).2.1,
    funext fun y ↦ (hP y).2.2.1, funext fun y ↦ (hP y).2.2.2, iteratedDeriv_zero,
    iteratedDeriv_one, deriv_neg_two_deriv (contDiff_pi.mp hφ β) x, neg_neg]
  rw [spatialPartialLoc_def, spatialPartialRefl_def, fderiv_ln2TotalHamWithMultipliers,
    fderiv_ln2TotalHamWithMultipliers]
  fin_cases β <;> dsimp only <;>
    simp [dPot, spatialIterDeriv_zero, (packPhase_idx φ π _).1, (packPhase_idx φ π _).2.1] <;>
    ring

private lemma ln2_pb_step {lam : Fin 2 → ℝ → ℝ}
    (hlam : Continuous (lam 0) ∧ Continuous (lam 1)) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (i : Fin 2) :
    genPoissonBracketNonAut (n := 2) (smearConstraintDensity η (ln2Constraints i))
        (ln2TotalHamWithMultipliers lam) φ π =
      ∫ x : ℝ, η x * (if i = 0 then 2 * (ln2Lambda2 φ x - lam 1 x)
        else 2 * (lam 0 x - ln2Lambda1 φ x)) := by
  have hcφ : ∀ γ : Fin 2, Continuous (fun y ↦ φ y γ) := fun γ ↦ (contDiff_pi.mp hφ γ).continuous
  have hc2 : ∀ γ : Fin 2, Continuous (iteratedDeriv 2 fun y ↦ φ y γ) :=
    fun γ ↦ (contDiff_pi.mp hφ γ).continuous_iteratedDeriv 2 le_rfl
  have hH : ∀ β : Fin 2,
      Continuous (fun x ↦
        genFuncDerivPhiNonAut (n := 2) (ln2TotalHamWithMultipliers lam) φ π x β) ∧
      Continuous (fun x ↦
        genFuncDerivPiNonAut (n := 2) (ln2TotalHamWithMultipliers lam) φ π x β) := fun β ↦ by
    simp_rw [genFuncDerivPhiNonAut_ln2TotalHam lam hφ π, genFuncDerivPiNonAut_ln2TotalHam]
    fin_cases β <;> dsimp only <;> [rw [Fin.zero_eta]; rw [Fin.mk_one]]
    · refine ⟨?_, hlam.1⟩; simp only [↓reduceIte]; have := hlam.2; fun_prop
    · refine ⟨?_, hlam.2⟩; simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
      have := hlam.1; fun_prop
  let G : Fin 2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    ![(ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)),
      -((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))]
  have hstep : ∀ (j : Fin 2) (g : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ),
      ln2Constraints j = linearMomentumConstraint j g →
      (∀ x p, HasFDerivAt (Function.uncurry (g x)) (G j) p) →
      genPoissonBracketNonAut (n := 2) (smearConstraintDensity η (ln2Constraints j))
          (ln2TotalHamWithMultipliers lam) φ π =
        ∫ x : ℝ, η x * (-(genFuncDerivPhiNonAut (n := 2) (ln2TotalHamWithMultipliers lam) φ π x j)
          - ∑ β : Fin 2, G j (Pi.single β 1, 0) * lam β x) := fun j g hcj hg ↦ by
    have hfg : ∀ x, fderiv ℝ (Function.uncurry (g x)) (φ x, φ (-x)) = G j :=
      fun x ↦ (hg x _).fderiv
    rw [hcj, genPoissonBracketNonAut_smear_linearMomentumConstraint 2 j g η _ φ π hη.continuous hs
      (fun x ↦ (hg x _).differentiableAt)
      (fun x ↦ by simp_rw [hfg]; exact ⟨continuous_const, continuous_const⟩) hH]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    have h0 : ∀ β, G j (0, Pi.single β 1) = 0 := fun β ↦ by
      fin_cases j <;> simp [G]
    simp [hfg, genFuncDerivPiNonAut_ln2TotalHam, h0]
  fin_cases i <;> dsimp only <;> [rw [Fin.zero_eta]; rw [Fin.mk_one]]
  · rw [hstep 0 (fun _ φL _ ↦ φL 1) (funext fun _ ↦ funext fun _ ↦ ln2Constraints_zero _ _)
      (fun _ _ ↦ (G 0).hasFDerivAt)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [Fin.sum_univ_two]
    have hg0 : G 0 (Pi.single 0 1, 0) = 0 ∧ G 0 (Pi.single 1 1, 0) = 1 := by simp [G]
    simp only [genFuncDerivPhiNonAut_ln2TotalHam lam hφ π, ln2Lambda2_def, hg0.1, hg0.2,
      Fin.isValue, ↓reduceIte, zero_mul, one_mul, zero_add]; ring
  · rw [hstep 1 (fun _ φL _ ↦ -φL 0) (funext fun _ ↦ funext fun _ ↦ ln2Constraints_one _ _)
      (fun _ _ ↦ (G 1).hasFDerivAt)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [Fin.sum_univ_two]
    have hg1 : G 1 (Pi.single 0 1, 0) = -1 ∧ G 1 (Pi.single 1 1, 0) = 0 := by simp [G]
    simp only [genFuncDerivPhiNonAut_ln2TotalHam lam hφ π, ln2Lambda1_def, hg1.1, hg1.2,
      Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_mul, add_zero]; ring

/-- Dirac–Bergmann consistency conditions `{∫ η c_i, H_T} = 0` uniquely determine `λ_1, λ_2`. -/
theorem ln2_consistency_iff {lam : Fin 2 → ℝ → ℝ}
    (hlam : Continuous (lam 0) ∧ Continuous (lam 1)) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ) :
    (∀ (i : Fin 2) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      genPoissonBracketNonAut (n := 2) (smearConstraintDensity η (ln2Constraints i))
        (ln2TotalHamWithMultipliers lam) φ π = 0) ↔
      (∀ x : ℝ, lam 0 x = ln2Lambda1 φ x) ∧ (∀ x : ℝ, lam 1 x = ln2Lambda2 φ x) := by
  have hcφ : ∀ γ : Fin 2, Continuous (fun y ↦ φ y γ) := fun γ ↦ (contDiff_pi.mp hφ γ).continuous
  have hc2 : ∀ γ : Fin 2, Continuous (iteratedDeriv 2 fun y ↦ φ y γ) :=
    fun γ ↦ (contDiff_pi.mp hφ γ).continuous_iteratedDeriv 2 le_rfl
  have hc1 : Continuous (fun x ↦ 2 * (lam 0 x - ln2Lambda1 φ x)) := by
    simp_rw [ln2Lambda1_def]; have := hlam.1; fun_prop
  have hc2' : Continuous (fun x ↦ 2 * (ln2Lambda2 φ x - lam 1 x)) := by
    simp_rw [ln2Lambda2_def]; have := hlam.2; fun_prop
  rw [Fin.forall_fin_two]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨hl1, hl2⟩ ↦
    ⟨fun η hη hs ↦ by rw [ln2_pb_step hlam hφ π hη hs 0]; simp [hl2],
     fun η hη hs ↦ by rw [ln2_pb_step hlam hφ π hη hs 1]; simp [hl1]⟩⟩
  · have hz := eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero hc1 (fun η hη hs ↦ by
      have h := h1 η hη hs; rw [ln2_pb_step hlam hφ π hη hs 1] at h
      simpa only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, mul_comm] using h) x; linarith
  · have hz := eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero hc2' (fun η hη hs ↦ by
      have h := h0 η hη hs; rw [ln2_pb_step hlam hφ π hη hs 0] at h
      simpa only [↓reduceIte, mul_comm] using h) x; linarith

/-- Complete total Hamiltonian density `ℋ_{LN2}`. -/
def ln2HamWithMomenta (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) : ℝ :=
  -(1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2) ^ 2 -
    (1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2) *
      (p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2) +
    p.1 (Fin.natAdd 2 0) 0 * (p.1 (Fin.castAdd 2 1) 2 + p.1 (Fin.castAdd 2 1) 0 *
      (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2 +
        p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2)) -
    p.1 (Fin.natAdd 2 1) 0 * (p.1 (Fin.castAdd 2 0) 2 + p.1 (Fin.castAdd 2 0) 0 *
      (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2 +
        p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2))
theorem ln2HamWithMomenta_def (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    ln2HamWithMomenta p = -(1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 +
        p.1 (Fin.castAdd 2 1) 0 ^ 2) ^ 2 -
      (1 / 2 : ℝ) * (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2) *
        (p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2) +
      p.1 (Fin.natAdd 2 0) 0 * (p.1 (Fin.castAdd 2 1) 2 + p.1 (Fin.castAdd 2 1) 0 *
        (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2 +
          p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2)) -
      p.1 (Fin.natAdd 2 1) 0 * (p.1 (Fin.castAdd 2 0) 2 + p.1 (Fin.castAdd 2 0) 0 *
        (p.1 (Fin.castAdd 2 0) 0 ^ 2 + p.1 (Fin.castAdd 2 1) 0 ^ 2 +
          p.2 (Fin.castAdd 2 0) 0 ^ 2 + p.2 (Fin.castAdd 2 1) 0 ^ 2)) := (rfl)

theorem ln2TotalHamWithMultipliers_sub_ln2HamWithMomenta {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    ln2TotalHamWithMultipliers ![ln2Lambda1 φ, ln2Lambda2 φ] x
        (spatialJetPair 4 2 (packPhase φ π) x) -
      ln2HamWithMomenta (spatialJetPair 4 2 (packPhase φ π) x) =
      -deriv (fun y ↦ φ y 0 * deriv (fun z ↦ φ z 0) y + φ y 1 * deriv (fun z ↦ φ z 1) y) x := by
  have hd : ∀ α : Fin 2, HasDerivAt (fun y ↦ φ y α * deriv (fun z ↦ φ z α) y)
      (deriv (fun z ↦ φ z α) x ^ 2 + φ x α * iteratedDeriv 2 (fun z ↦ φ z α) x) x := fun α ↦ by
    have hα : ContDiff ℝ 2 (fun y ↦ φ y α) := contDiff_pi.mp hφ α
    have h1 := ((hα.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from by norm_num] at hα
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    convert h1.fun_mul
      ((contDiff_succ_iff_deriv.mp hα).2.2.differentiable one_ne_zero x).hasDerivAt using 1; ring
  rw [((hd 0).fun_add (hd 1)).deriv]
  simp only [ln2TotalHamWithMultipliers_def, ln2BaseHamDensity_def, ln2HamWithMomenta_def,
    smearConstraintDensity_def, ln2Constraints_zero, ln2Constraints_one,
    linearMomentumConstraint_def, ln2Lambda1_def, ln2Lambda2_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, spatialIterDeriv_def, iteratedDeriv_zero, iteratedDeriv_one,
    packPhase_castAdd, packPhase_natAdd]; ring

theorem ln2BaseHamDensity_sub_ln2HamWithMomenta_onConstraintSurface {φ π : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : OnConstraintSurface ln2Constraints φ π) (x : ℝ) :
    ln2BaseHamDensity (spatialJetPair 4 2 (packPhase φ π) x) -
      ln2HamWithMomenta (spatialJetPair 4 2 (packPhase φ π) x) =
      -deriv (fun y ↦ φ y 0 * deriv (fun z ↦ φ z 0) y + φ y 1 * deriv (fun z ↦ φ z 1) y) x := by
  rw [onConstraintSurface_def] at hc
  have htot := ln2TotalHamWithMultipliers_sub_ln2HamWithMomenta hφ π x
  simp only [ln2TotalHamWithMultipliers_def, smearConstraintDensity_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, hc 0 x, hc 1 x, mul_zero, add_zero] at htot; exact htot

/-! ### Section 5.4: Hamilton Equations, Unreflected Momentum Reduction, and Counterexample -/

/-- `ln2HamWithMomenta` is `C^∞`-smooth on `SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2`. -/
theorem contDiff_ln2HamWithMomenta : ContDiff ℝ ∞ ln2HamWithMomenta := by
  change ContDiff ℝ ∞ (fun p ↦ ln2HamWithMomenta p); simp_rw [ln2HamWithMomenta_def]; fun_prop

private lemma fderiv_ln2HamWithMomenta (p v : SpatialJet 4 2 × SpatialJet 4 2) :
    fderiv ℝ ln2HamWithMomenta p v =
      -dPot (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0) (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0) +
        (v.1 2 0 * (p.1 1 2 + p.1 1 0 * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2 +
            p.2 0 0 ^ 2 + p.2 1 0 ^ 2)) + p.1 2 0 * (v.1 1 2 +
            v.1 1 0 * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2 + p.2 0 0 ^ 2 + p.2 1 0 ^ 2) +
            p.1 1 0 * (2 * (p.1 0 0 * v.1 0 0 + p.1 1 0 * v.1 1 0 +
              p.2 0 0 * v.2 0 0 + p.2 1 0 * v.2 1 0)))) -
        (v.1 3 0 * (p.1 0 2 + p.1 0 0 * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2 +
            p.2 0 0 ^ 2 + p.2 1 0 ^ 2)) + p.1 3 0 * (v.1 0 2 +
            v.1 0 0 * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2 + p.2 0 0 ^ 2 + p.2 1 0 ^ 2) +
            p.1 0 0 * (2 * (p.1 0 0 * v.1 0 0 + p.1 1 0 * v.1 1 0 +
              p.2 0 0 * v.2 0 0 + p.2 1 0 * v.2 1 0)))) := by
  refine fderiv_apply_eq_of_hasDerivAt (contDiff_ln2HamWithMomenta.differentiable (by simp) p) v ?_
  have hr := (hda_nsq (p.1 0 0) (v.1 0 0) (p.1 1 0) (v.1 1 0)).fun_add
    (hda_nsq (p.2 0 0) (v.2 0 0) (p.2 1 0) (v.2 1 0))
  have hm0 := (hda_aff (p.1 2 0) (v.1 2 0)).fun_mul
    ((hda_aff (p.1 1 2) (v.1 1 2)).fun_add ((hda_aff (p.1 1 0) (v.1 1 0)).fun_mul hr))
  have hm1 := (hda_aff (p.1 3 0) (v.1 3 0)).fun_mul
    ((hda_aff (p.1 0 2) (v.1 0 2)).fun_add ((hda_aff (p.1 0 0) (v.1 0 0)).fun_mul hr))
  convert ((hda_pot (p.1 0 0) (p.1 1 0) (v.1 0 0) (v.1 1 0) (p.2 0 0) (p.2 1 0)
    (v.2 0 0) (v.2 1 0)).neg.fun_add hm0).fun_sub hm1 using 1
  · ext t; simp only [ln2HamWithMomenta_def, fin4_idx, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  · simp [dPot]; ring

private lemma spatialPartial_ln2Ham_pos {k : Fin 3} (hk : k ≠ 0)
    (p : SpatialJet 4 2 × SpatialJet 4 2) (α : Fin 4) :
    spatialPartialLoc ln2HamWithMomenta p α k =
      (if k = 2 then if α = 0 then -p.1 3 0 else if α = 1 then p.1 2 0 else 0 else 0) ∧
    spatialPartialRefl ln2HamWithMomenta p α k = 0 := by
  rw [spatialPartialLoc_def, spatialPartialRefl_def,
    fderiv_ln2HamWithMomenta, fderiv_ln2HamWithMomenta]
  fin_cases α <;> fin_cases k <;> simp [dPot] at hk ⊢

/-- First momentum derivative `δH_{LN2} / δπ_φ(x)`. -/
theorem genFuncDerivPi_ln2HamWithMomenta_zero (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPi ln2HamWithMomenta φ π x 0 = iteratedDeriv 2 (fun y ↦ φ y 1) x +
      φ x 1 * (φ x 0 ^ 2 + φ x 1 ^ 2) + φ x 1 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) := by
  rw [genFuncDerivPi_def, genFuncDeriv_eq_nonAut, genFuncDerivNonAut_orderZero _ (packPhase φ π)
      x (Fin.natAdd 2 0) (fun y _ hk ↦ by simpa [fin4_idx] using spatialPartial_ln2Ham_pos hk _ 2),
    fin4_idx.2.2.1, spatialPartialLoc_def, spatialPartialRefl_def,
    fderiv_ln2HamWithMomenta, fderiv_ln2HamWithMomenta]
  simp [dPot, (packPhase_idx φ π _).1, (packPhase_idx φ π _).2.1, spatialIterDeriv_def]; ring

/-- Second momentum derivative `δH_{LN2} / δπ_ψ(x)`. -/
theorem genFuncDerivPi_ln2HamWithMomenta_one (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPi ln2HamWithMomenta φ π x 1 = -(iteratedDeriv 2 (fun y ↦ φ y 0) x +
      φ x 0 * (φ x 0 ^ 2 + φ x 1 ^ 2) + φ x 0 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2)) := by
  rw [genFuncDerivPi_def, genFuncDeriv_eq_nonAut, genFuncDerivNonAut_orderZero _ (packPhase φ π)
      x (Fin.natAdd 2 1) (fun y _ hk ↦ by simpa [fin4_idx] using spatialPartial_ln2Ham_pos hk _ 3),
    fin4_idx.2.2.2, spatialPartialLoc_def, spatialPartialRefl_def,
    fderiv_ln2HamWithMomenta, fderiv_ln2HamWithMomenta]
  simp [dPot, (packPhase_idx φ π _).1, (packPhase_idx φ π _).2.1, spatialIterDeriv_def]; ring

private lemma genFuncDerivPhi_ln2Ham_aux (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) (α : Fin 2) :
    genFuncDerivPhi ln2HamWithMomenta φ π x α =
      spatialPartialLoc ln2HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) x)
          (Fin.castAdd 2 α) 0 +
        iteratedDeriv 2 (fun y ↦ if α = 0 then -π y 1 else π y 0) x +
      spatialPartialRefl ln2HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) (-x))
          (Fin.castAdd 2 α) 0 := by
  have hk1 : (1 : Fin 3) ≠ 0 := by decide
  have hk2 : (2 : Fin 3) ≠ 0 := by decide
  have h1 : ∀ y, spatialPartialLoc ln2HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) y)
      (Fin.castAdd 2 α) 1 = 0 ∧
      spatialPartialLoc ln2HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) y)
        (Fin.castAdd 2 α) 2 = (if α = 0 then -π y 1 else π y 0) ∧
      spatialPartialRefl ln2HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) y)
        (Fin.castAdd 2 α) 1 = 0 ∧
      spatialPartialRefl ln2HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) y)
        (Fin.castAdd 2 α) 2 = 0 := fun y ↦ by
    fin_cases α <;> dsimp only <;>
        [rw [Fin.zero_eta, fin4_idx.1]; rw [Fin.mk_one, fin4_idx.2.1]] <;>
      simp [(spatialPartial_ln2Ham_pos hk1 _ _).1, (spatialPartial_ln2Ham_pos hk2 _ _).1,
        (spatialPartial_ln2Ham_pos hk1 _ _).2, (spatialPartial_ln2Ham_pos hk2 _ _).2,
        (packPhase_idx φ π y).2.2]
  have hz2 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) (-x) = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]; simp
  rw [genFuncDerivPhi_def, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_one_mul,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, funext fun y ↦ (h1 y).1, funext fun y ↦ (h1 y).2.1,
    funext fun y ↦ (h1 y).2.2.1, funext fun y ↦ (h1 y).2.2.2, iteratedDeriv_zero,
    iteratedDeriv_one, hz2, deriv_const, add_zero, neg_zero]

/-- First field derivative `δH_{LN2} / δφ(x)` of `ln2HamWithMomenta`. -/
theorem genFuncDerivPhi_ln2HamWithMomenta_zero (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPhi ln2HamWithMomenta φ π x 0 = -iteratedDeriv 2 (fun y ↦ π y 1) x -
      2 * φ x 0 * (φ x 0 ^ 2 + φ x 1 ^ 2) - 2 * φ x 0 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) +
      2 * π x 0 * φ x 0 * φ x 1 -
      π x 1 * (3 * φ x 0 ^ 2 + φ x 1 ^ 2 + (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2)) +
      2 * π (-x) 0 * φ (-x) 1 * φ x 0 - 2 * π (-x) 1 * φ (-x) 0 * φ x 0 := by
  rw [genFuncDerivPhi_ln2Ham_aux, fin4_idx.1, spatialPartialLoc_def, spatialPartialRefl_def,
    fderiv_ln2HamWithMomenta, fderiv_ln2HamWithMomenta]
  simp [dPot, spatialIterDeriv_zero, packPhase_idx, iteratedDeriv_fun_neg]; ring

/-- Second field derivative `δH_{LN2} / δψ(x)` of `ln2HamWithMomenta`. -/
theorem genFuncDerivPhi_ln2HamWithMomenta_one (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPhi ln2HamWithMomenta φ π x 1 = iteratedDeriv 2 (fun y ↦ π y 0) x -
      2 * φ x 1 * (φ x 0 ^ 2 + φ x 1 ^ 2) - 2 * φ x 1 * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) +
      π x 0 * (φ x 0 ^ 2 + 3 * φ x 1 ^ 2 + (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2)) -
      2 * π x 1 * φ x 0 * φ x 1 +
      2 * π (-x) 0 * φ (-x) 1 * φ x 1 - 2 * π (-x) 1 * φ (-x) 0 * φ x 1 := by
  rw [genFuncDerivPhi_ln2Ham_aux, fin4_idx.2.1, spatialPartialLoc_def, spatialPartialRefl_def,
    fderiv_ln2HamWithMomenta, fderiv_ln2HamWithMomenta]
  simp [dPot, spatialIterDeriv_zero, packPhase_idx]; ring

/-- First velocity Hamilton equation `φ_t - δH_{LN2}/δπ_φ = ln2Eom2`. -/
theorem ln2Ham_eq_vel_zero (u π : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    timeDeriv u 0 x t - genFuncDerivPi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0 =
      ln2Eom2 u x t := by
  rw [genFuncDerivPi_ln2HamWithMomenta_zero, ln2Eom2_def, spaceIterDeriv_def]; ring
/-- Second velocity Hamilton equation `ψ_t - δH_{LN2}/δπ_ψ = ln2Eom1`. -/
theorem ln2Ham_eq_vel_one (u π : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    timeDeriv u 1 x t - genFuncDerivPi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1 =
      ln2Eom1 u x t := by
  rw [genFuncDerivPi_ln2HamWithMomenta_one, ln2Eom1_def, spaceIterDeriv_def]; ring

/-- First momentum Hamilton equation on the constraint surface reduces to the unreflected
Eq. (80) at `(x, t)` (rather than `(-x, t)`). -/
theorem ln2Ham_eq_mom_zero_onConstraintSurface {u π : ℝ → ℝ → Fin 2 → ℝ}
    (hc : ∀ s : ℝ, OnConstraintSurface ln2Constraints (fun y ↦ u y s) (fun y ↦ π y s))
    (x t : ℝ) : timeDeriv π 0 x t -
      (-genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0) =
      ln2Eom1 u x t := by
  have h := fun s y ↦ (onConstraintSurface_ln2Constraints_iff _ _).mp (hc s) y
  rw [genFuncDerivPhi_ln2HamWithMomenta_zero,
    show (fun y ↦ π y t 1) = fun y ↦ -u y t 0 from funext fun y ↦ (h t y).2,
    iteratedDeriv_fun_neg, (h t x).1, (h t x).2, (h t (-x)).1, (h t (-x)).2, timeDeriv_def,
    show (fun s ↦ π x s 0) = fun s ↦ u x s 1 from funext fun s ↦ (h s x).1,
    ← timeDeriv_def, ln2Eom1_def, spaceIterDeriv_def]; ring

/-- Second momentum Hamilton equation on the constraint surface reduces to `-ln2Eom2` at
`(x, t)`. -/
theorem ln2Ham_eq_mom_one_onConstraintSurface {u π : ℝ → ℝ → Fin 2 → ℝ}
    (hc : ∀ s : ℝ, OnConstraintSurface ln2Constraints (fun y ↦ u y s) (fun y ↦ π y s))
    (x t : ℝ) : timeDeriv π 1 x t -
      (-genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1) =
      -ln2Eom2 u x t := by
  have h := fun s y ↦ (onConstraintSurface_ln2Constraints_iff _ _).mp (hc s) y
  rw [genFuncDerivPhi_ln2HamWithMomenta_one,
    show (fun y ↦ π y t 0) = fun y ↦ u y t 1 from funext fun y ↦ (h t y).1,
    (h t x).1, (h t x).2, (h t (-x)).1, (h t (-x)).2, timeDeriv_def,
    show (fun s ↦ π x s 1) = fun s ↦ -u x s 0 from funext fun s ↦ (h s x).2,
    show (fun s ↦ -u x s 0) = -fun s ↦ u x s 0 from rfl, deriv.neg, ← timeDeriv_def,
    ln2Eom2_def, spaceIterDeriv_def]; ring

private lemma ln2Eom_even {u : ℝ → ℝ → Fin 2 → ℝ}
    (heven : ∀ y s : ℝ, u (-y) s = u y s) (x t : ℝ) :
    ln2Eom1 u (-x) t = ln2Eom1 u x t ∧ ln2Eom2 u (-x) t = ln2Eom2 u x t := by
  have hi : ∀ α : Fin 2, iteratedDeriv 2 (fun y ↦ u y t α) (-x) =
      iteratedDeriv 2 (fun y ↦ u y t α) x := fun α ↦ by
    conv_lhs => rw [show (fun y ↦ u y t α) = fun y ↦ u (-y) t α from
      funext fun y ↦ by rw [heven y t]]
    rw [iteratedDeriv_comp_neg 2 (fun y ↦ u y t α) (-x), neg_neg, smul_eq_mul]; norm_num
  have ht : ∀ α : Fin 2, deriv (fun s ↦ u (-x) s α) t = deriv (fun s ↦ u x s α) t := fun α ↦ by
    rw [show (fun s ↦ u (-x) s α) = fun s ↦ u x s α from funext fun s ↦ by rw [heven x s]]
  simp [ln2Eom1_def, ln2Eom2_def, timeDeriv_def, spaceIterDeriv_def, hi 0, hi 1, ht 0, ht 1,
    heven x t]

/-- Under spatial parity symmetry, the first momentum Hamilton equation also equals the reflected
equation at `(-x, t)`. -/
theorem ln2Ham_eq_mom_zero_of_even {u π : ℝ → ℝ → Fin 2 → ℝ}
    (hc : ∀ s : ℝ, OnConstraintSurface ln2Constraints (fun y ↦ u y s) (fun y ↦ π y s))
    (heven : ∀ y s : ℝ, u (-y) s = u y s) (x t : ℝ) : timeDeriv π 0 x t -
      (-genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0) =
      ln2Eom1 u (-x) t := by
  rw [ln2Ham_eq_mom_zero_onConstraintSurface hc x t, (ln2Eom_even heven x t).1]
/-- Under spatial parity symmetry, the second momentum Hamilton equation equals
`-ln2Eom2 u (-x) t`. -/
theorem ln2Ham_eq_mom_one_of_even {u π : ℝ → ℝ → Fin 2 → ℝ}
    (hc : ∀ s : ℝ, OnConstraintSurface ln2Constraints (fun y ↦ u y s) (fun y ↦ π y s))
    (heven : ∀ y s : ℝ, u (-y) s = u y s) (x t : ℝ) : timeDeriv π 1 x t -
      (-genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1) =
      -ln2Eom2 u (-x) t := by
  rw [ln2Ham_eq_mom_one_onConstraintSurface hc x t, (ln2Eom_even heven x t).2]
theorem ln2_forall_eom_iff_refl (u : ℝ → ℝ → Fin 2 → ℝ) (t : ℝ) :
    (∀ x : ℝ, ln2Eom1 u x t = 0 ∧ ln2Eom2 u x t = 0) ↔
      (∀ x : ℝ, ln2Eom1 u (-x) t = 0 ∧ ln2Eom2 u (-x) t = 0) :=
  ⟨fun h x ↦ h (-x), fun h x ↦ by simpa only [neg_neg] using h (-x)⟩

/-- On the primary constraint surface, all four real Hamilton equations for `ln2HamWithMomenta`
at `(x, t)` are equivalent to the unreflected generalized Euler–Lagrange equations at `(x, t)`. -/
theorem hamilton_eqs_ln2HamWithMomenta_iff {u π : ℝ → ℝ → Fin 2 → ℝ}
    (hc : ∀ s : ℝ, OnConstraintSurface ln2Constraints (fun y ↦ u y s) (fun y ↦ π y s))
    (x t : ℝ) :
    (timeDeriv u 0 x t =
        genFuncDerivPi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0 ∧
      timeDeriv u 1 x t =
        genFuncDerivPi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1 ∧
      timeDeriv π 0 x t =
        -genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0 ∧
      timeDeriv π 1 x t =
        -genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1) ↔
      ln2Eom1 u x t = 0 ∧ ln2Eom2 u x t = 0 := by
  have hv0 := ln2Ham_eq_vel_zero u π x t
  have hv1 := ln2Ham_eq_vel_one u π x t
  have hm0 := ln2Ham_eq_mom_zero_onConstraintSurface hc x t
  have hm1 := ln2Ham_eq_mom_one_onConstraintSurface hc x t
  constructor
  · rintro ⟨_, h1, h2, _⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨he1, he2⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Scalar rate `k₁` calibrating `ln2CounterField` at `(x, t) = (1, 0)`. -/
def ln2CounterK1 : ℝ := -(iteratedDeriv 2 asymSchwartz 1 +
    asymSchwartz 1 * (asymSchwartz 1 ^ 2 + asymSchwartz (-1) ^ 2)) / asymSchwartz 1
theorem ln2CounterK1_def : ln2CounterK1 = -(iteratedDeriv 2 asymSchwartz 1 +
    asymSchwartz 1 * (asymSchwartz 1 ^ 2 + asymSchwartz (-1) ^ 2)) / asymSchwartz 1 := (rfl)

/-- Smooth Schwartz-in-`x` counterexample field refuting the pointwise reflected momentum
reduction claim. -/
def ln2CounterField (x t : ℝ) : Fin 2 → ℝ := ![asymSchwartz x, t * ln2CounterK1 * asymSchwartz x]
/-- Conjugate momenta `![ψ, -φ]` on `OnConstraintSurface ln2Constraints` for `ln2CounterField`. -/
def ln2CounterMomenta (x t : ℝ) : Fin 2 → ℝ := ![ln2CounterField x t 1, -ln2CounterField x t 0]
theorem ln2CounterField_def (x t : ℝ) :
    ln2CounterField x t = ![asymSchwartz x, t * ln2CounterK1 * asymSchwartz x] := (rfl)
theorem ln2CounterMomenta_def (x t : ℝ) :
    ln2CounterMomenta x t = ![ln2CounterField x t 1, -ln2CounterField x t 0] := (rfl)
@[simp] theorem ln2CounterField_zero (x t : ℝ) :
    ln2CounterField x t 0 = asymSchwartz x := by simp [ln2CounterField]
@[simp] theorem ln2CounterField_one (x t : ℝ) :
    ln2CounterField x t 1 = t * ln2CounterK1 * asymSchwartz x := by simp [ln2CounterField]
@[simp] theorem ln2CounterMomenta_zero (x t : ℝ) :
    ln2CounterMomenta x t 0 = t * ln2CounterK1 * asymSchwartz x := by simp [ln2CounterMomenta]
@[simp] theorem ln2CounterMomenta_one (x t : ℝ) :
    ln2CounterMomenta x t 1 = -asymSchwartz x := by simp [ln2CounterMomenta]

theorem contDiff_ln2CounterField : ContDiff ℝ ∞ (Function.uncurry ln2CounterField) := by
  refine contDiff_pi' fun i ↦ ?_; fin_cases i
  · exact asymSchwartz.smooth'.comp contDiff_fst
  · exact (contDiff_snd.mul contDiff_const).mul (asymSchwartz.smooth'.comp contDiff_fst)

/-- At every fixed time `t`, `x ↦ ln2CounterField x t` belongs to `𝓢(ℝ, Fin 2 → ℝ)`. -/
def ln2CounterFieldSchwartz (t : ℝ) : 𝓢(ℝ, Fin 2 → ℝ) where
  toFun x := ln2CounterField x t
  smooth' := contDiff_ln2CounterField.comp (contDiff_id.prodMk contDiff_const)
  decay' m k := by
    let T : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ ![1, t * ln2CounterK1]
    have hfun : (fun x : ℝ ↦ ln2CounterField x t) = ⇑T ∘ ⇑asymSchwartz := by
      ext x i; fin_cases i <;> simp [T, ln2CounterField, mul_comm]
    obtain ⟨C, _, hC⟩ := asymSchwartz.decay m k; refine ⟨‖T‖ * C, fun x ↦ ?_⟩
    rw [hfun, T.iteratedFDeriv_comp_left (asymSchwartz.smooth ⊤).contDiffAt (by simp)]
    exact (mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _)
      (by positivity)).trans (by linear_combination ‖T‖ * hC x)
@[simp] theorem ln2CounterFieldSchwartz_apply (t x : ℝ) :
    ln2CounterFieldSchwartz t x = ln2CounterField x t := (rfl)

theorem onConstraintSurface_ln2Counter (t : ℝ) :
    OnConstraintSurface ln2Constraints (fun y ↦ ln2CounterField y t)
      (fun y ↦ ln2CounterMomenta y t) :=
  (onConstraintSurface_ln2Constraints_iff _ _).mpr fun _ ↦ ⟨rfl, rfl⟩

/-- All four Hamilton equations hold for `(ln2CounterField, ln2CounterMomenta)` at `(1, 0)`. -/
theorem ln2Counter_ham_eqs :
    let φ := fun y ↦ ln2CounterField y 0; let π := fun y ↦ ln2CounterMomenta y 0
    timeDeriv ln2CounterMomenta 0 1 0 = -genFuncDerivPhi ln2HamWithMomenta φ π 1 0 ∧
      timeDeriv ln2CounterMomenta 1 1 0 = -genFuncDerivPhi ln2HamWithMomenta φ π 1 1 ∧
      timeDeriv ln2CounterField 0 1 0 = genFuncDerivPi ln2HamWithMomenta φ π 1 0 ∧
      timeDeriv ln2CounterField 1 1 0 = genFuncDerivPi ln2HamWithMomenta φ π 1 1 := by
  have he1 : ln2Eom1 ln2CounterField 1 0 = 0 := by
    simp only [ln2Eom1_def, timeDeriv_def, spaceIterDeriv_def, ln2CounterField_one,
      ln2CounterField_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [show deriv (fun s ↦ s * ln2CounterK1 * asymSchwartz 1) 0 =
        ln2CounterK1 * asymSchwartz 1 by simp [mul_assoc],
      ln2CounterK1_def, div_mul_cancel₀ _ asymSchwartz_value_at_one_ne]; ring
  have he2 : ln2Eom2 ln2CounterField 1 0 = 0 := by
    simp [ln2Eom2_def, timeDeriv_def, spaceIterDeriv_def]
  have h0 := ln2Ham_eq_mom_zero_onConstraintSurface onConstraintSurface_ln2Counter 1 0
  have h1 := ln2Ham_eq_mom_one_onConstraintSurface onConstraintSurface_ln2Counter 1 0
  have h2 := ln2Ham_eq_vel_zero ln2CounterField ln2CounterMomenta 1 0
  have h3 := ln2Ham_eq_vel_one ln2CounterField ln2CounterMomenta 1 0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma iteratedDeriv_two_asymSchwartz (x : ℝ) :
    iteratedDeriv 2 asymSchwartz x =
      ((Real.sqrt 2 * x ^ 3 + x ^ 2 - 3 * Real.sqrt 2 * x - 1) * Real.exp (-(x ^ 2 / 2))) /
        Real.sqrt (Real.sqrt Real.pi) := by
  let c := Real.sqrt (Real.sqrt Real.pi)
  have hexp : ∀ y, HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)))
      ((-y) * Real.exp (-(y ^ 2 / 2))) y := fun y ↦ by
    simpa [mul_comm] using (by convert ((hasDerivAt_pow 2 y).div_const 2).neg using 1; ring :
      HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y).exp
  have hd1 : ∀ y : ℝ, HasDerivAt asymSchwartz
      (((Real.sqrt 2 - y - Real.sqrt 2 * y ^ 2) * Real.exp (-(y ^ 2 / 2))) / c) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ 1 + Real.sqrt 2 * z) (Real.sqrt 2) y := by
      simpa using ((hasDerivAt_id y).const_mul (Real.sqrt 2)).const_add 1
    rw [show asymSchwartz = fun z ↦ ((1 + Real.sqrt 2 * z) * Real.exp (-(z ^ 2 / 2))) / c from
      funext fun z ↦ by rw [asymSchwartz_eq_factor z]; dsimp only [c]; ring]
    convert (hlin.fun_mul (hexp y)).div_const c using 1; congr 1; ring
  have hpoly : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 - y - Real.sqrt 2 * y ^ 2)
      (-1 - 2 * Real.sqrt 2 * x) x :=
    (((hasDerivAt_const x (Real.sqrt 2)).fun_sub (hasDerivAt_id x)).fun_sub
      ((hasDerivAt_pow 2 x).const_mul (Real.sqrt 2))).congr_deriv (by simp; ring)
  rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one,
    show deriv asymSchwartz = _ from funext fun y ↦ (hd1 y).deriv]
  convert ((hpoly.fun_mul (hexp x)).div_const c).deriv using 1; congr 1; ring

/-- Yet the spatially reflected equation Eq. (80) at `(-1, 0)` is strictly positive,
refuting the pointwise reflected momentum reduction claim. -/
theorem ln2Counter_eom1_at_neg_one_pos : 0 < ln2Eom1 ln2CounterField (-1) 0 := by
  let c : ℝ := Real.exp (-((1 : ℝ) ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)
  have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hc_pos : 0 < c := by positivity
  suffices h : ln2Eom1 ln2CounterField (-1) 0 = 4 * Real.sqrt 2 * c / (1 + Real.sqrt 2) by
    rw [h]; positivity
  have h1_pos : (1 + Real.sqrt 2) ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hex : Real.exp (-((-1 : ℝ) ^ 2 / 2)) = Real.exp (-((1 : ℝ) ^ 2 / 2)) := by norm_num
  simp only [ln2Eom1_def, timeDeriv_def, spaceIterDeriv_def, ln2CounterField_one,
    ln2CounterField_zero, neg_neg, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [show deriv (fun s ↦ s * ln2CounterK1 * asymSchwartz (-1)) 0 =
      ln2CounterK1 * asymSchwartz (-1) by simp [mul_assoc],
    ln2CounterK1_def, asymSchwartz_eq_factor 1, asymSchwartz_eq_factor (-1),
    iteratedDeriv_two_asymSchwartz 1, iteratedDeriv_two_asymSchwartz (-1), hex]
  dsimp only [c]; field_simp; ring
theorem ln2Counter_eom1_at_neg_one_ne_zero : ln2Eom1 ln2CounterField (-1) 0 ≠ 0 :=
  ln2Counter_eom1_at_neg_one_pos.ne'

/-- The momentum Hamilton equation residual at `(1, 0)` vanishes while `ln2Eom1` at `(-1, 0)` is
strictly positive. -/
theorem ln2Counter_mom_zero_ne_eom1_refl :
    timeDeriv ln2CounterMomenta 0 1 0 -
        (-genFuncDerivPhi ln2HamWithMomenta (fun y ↦ ln2CounterField y 0)
          (fun y ↦ ln2CounterMomenta y 0) 1 0) ≠
      ln2Eom1 ln2CounterField (-1) 0 := by
  rw [sub_eq_zero.mpr ln2Counter_ham_eqs.1]
  exact ln2Counter_eom1_at_neg_one_ne_zero.symm

/-- Formal refutation of the Section 5 line 543 prose claim: even for smooth, Schwartz-in-`x`
fields on the LN2 constraint surface satisfying all four Hamilton equations at `(x, t)`, the
spatially reflected generalized Euler–Lagrange equation at `(-x, t)` need not hold. -/
theorem not_ln2_pointwise_reflected_mom_reduction :
    ¬ ∀ (u π : ℝ → ℝ → Fin 2 → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) →
      (∀ t : ℝ, ∃ f : 𝓢(ℝ, Fin 2 → ℝ), ∀ x : ℝ, u x t = f x) →
      (∀ s : ℝ, OnConstraintSurface ln2Constraints (fun y ↦ u y s) (fun y ↦ π y s)) →
      ∀ x t : ℝ,
        (timeDeriv u 0 x t =
            genFuncDerivPi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0 ∧
          timeDeriv u 1 x t =
            genFuncDerivPi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1 ∧
          timeDeriv π 0 x t =
            -genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0 ∧
          timeDeriv π 1 x t =
            -genFuncDerivPhi ln2HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1) →
        ln2Eom1 u (-x) t = 0 ∧ ln2Eom2 u (-x) t = 0 := by
  intro h
  have hres := h ln2CounterField ln2CounterMomenta contDiff_ln2CounterField
    (fun t ↦ ⟨ln2CounterFieldSchwartz t, fun _ ↦ rfl⟩) onConstraintSurface_ln2Counter 1 0
    ⟨ln2Counter_ham_eqs.2.2.1, ln2Counter_ham_eqs.2.2.2,
      ln2Counter_ham_eqs.1, ln2Counter_ham_eqs.2.1⟩
  exact ln2Counter_eom1_at_neg_one_ne_zero hres.1

/-! ### Section 5.5: Reduced Hamiltonians and `sechSoliton` Witness -/

/-- Reduced real LN2 Hamiltonian density on `SpatialJet 2 1 × SpatialJet 2 1`. -/
def ln2ReducedHamReal (p : SpatialJet 2 1 × SpatialJet 2 1) : ℝ :=
  -(p.1 0 1 ^ 2) - p.1 1 1 ^ 2 + (1 / 2 : ℝ) * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) ^ 2 +
    (1 / 2 : ℝ) * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) * (p.2 0 0 ^ 2 + p.2 1 0 ^ 2)
theorem ln2ReducedHamReal_def (p : SpatialJet 2 1 × SpatialJet 2 1) : ln2ReducedHamReal p =
    -(p.1 0 1 ^ 2) - p.1 1 1 ^ 2 + (1 / 2 : ℝ) * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) ^ 2 +
      (1 / 2 : ℝ) * (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) * (p.2 0 0 ^ 2 + p.2 1 0 ^ 2) := (rfl)

/-- Reduced complex LN2 Hamiltonian density. -/
def ln2ReducedHamComplex (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) : ℂ :=
  -((‖p.1 1‖ ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * ((‖p.1 0‖ ^ 2 : ℝ) : ℂ) ^ 2 +
    (1 / 2 : ℂ) * ((‖p.1 0‖ ^ 2 : ℝ) : ℂ) * ((‖p.2 0‖ ^ 2 : ℝ) : ℂ)
theorem ln2ReducedHamComplex_def (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    ln2ReducedHamComplex p = -((‖p.1 1‖ ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) *
      ((‖p.1 0‖ ^ 2 : ℝ) : ℂ) ^ 2 + (1 / 2 : ℂ) * ((‖p.1 0‖ ^ 2 : ℝ) : ℂ) *
      ((‖p.2 0‖ ^ 2 : ℝ) : ℂ) := (rfl)

theorem ln2BaseHamDensity_eq_ln2ReducedHamReal (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    ln2BaseHamDensity (spatialJetPair 4 2 (packPhase φ π) x) =
      ln2ReducedHamReal (spatialJetPair 2 1 φ x) := by
  simp only [ln2BaseHamDensity_def, ln2ReducedHamReal_def, spatialJetPair_fst,
    spatialJetPair_snd, spatialJet_apply, Fin.val_zero, Fin.val_one, spatialIterDeriv_def,
    packPhase_castAdd]

theorem contDiff_ln2ReducedHamReal : ContDiff ℝ ∞ ln2ReducedHamReal := by
  change ContDiff ℝ ∞ (fun p ↦ ln2ReducedHamReal p); simp_rw [ln2ReducedHamReal_def]; fun_prop

private lemma fderiv_ln2ReducedHamReal (p v : SpatialJet 2 1 × SpatialJet 2 1) :
    fderiv ℝ ln2ReducedHamReal p v = -(2 * p.1 0 1 * v.1 0 1) - 2 * p.1 1 1 * v.1 1 1 +
      dPot (p.1 0 0) (p.1 1 0) (p.2 0 0) (p.2 1 0)
        (v.1 0 0) (v.1 1 0) (v.2 0 0) (v.2 1 0) := by
  refine fderiv_apply_eq_of_hasDerivAt (contDiff_ln2ReducedHamReal.differentiable (by simp) p) v ?_
  have h1 := (hda_sq (p.1 0 1) (v.1 0 1)).neg.fun_sub (hda_sq (p.1 1 1) (v.1 1 1))
  convert h1.fun_add (hda_pot (p.1 0 0) (p.1 1 0) (v.1 0 0) (v.1 1 0)
    (p.2 0 0) (p.2 1 0) (v.2 0 0) (v.2 1 0)) using 1
  · ext t; simp only [ln2ReducedHamReal_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Generalized functional derivative of `ln2ReducedHamReal` wrt `φ` and `ψ`. -/
theorem genFuncDeriv_ln2ReducedHamReal {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ)
    (α : Fin 2) :
    genFuncDeriv ln2ReducedHamReal φ x α = 2 * iteratedDeriv 2 (fun y ↦ φ y α) x +
      2 * φ x α * (φ x 0 ^ 2 + φ x 1 ^ 2) + 2 * φ x α * (φ (-x) 0 ^ 2 + φ (-x) 1 ^ 2) := by
  have h1 : ∀ y, spatialPartialLoc ln2ReducedHamReal (spatialJetPair 2 1 φ y) α 1 =
      -(2 * deriv (fun z ↦ φ z α) y) ∧
      spatialPartialRefl ln2ReducedHamReal (spatialJetPair 2 1 φ y) α 1 = 0 := fun y ↦ by
    rw [spatialPartialLoc_def, spatialPartialRefl_def,
      fderiv_ln2ReducedHamReal, fderiv_ln2ReducedHamReal]
    fin_cases α <;> simp [dPot, spatialIterDeriv_one]
  rw [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
    funext fun y ↦ (h1 y).1, funext fun y ↦ (h1 y).2, iteratedDeriv_zero, iteratedDeriv_one,
    deriv_const, deriv_neg_two_deriv (contDiff_pi.mp hφ α) x, neg_neg]
  rw [spatialPartialLoc_def, spatialPartialRefl_def,
    fderiv_ln2ReducedHamReal, fderiv_ln2ReducedHamReal]
  fin_cases α <;> simp [dPot, spatialIterDeriv_zero] <;> ring

@[simp] theorem ln2ComplexPDE_sechSoliton (x t : ℝ) : ln2ComplexPDE sechSoliton x t = 0 :=
  sechSoliton_ln2_solution x t

theorem sechSolitonRealField_ln2Eom (x t : ℝ) :
    ln2Eom1 sechSolitonRealField x t = 0 ∧ ln2Eom2 sechSolitonRealField x t = 0 := by
  have h1 := sechSolitonRealField_eom_first x t
  have h2 := sechSolitonRealField_eom_second x t
  have hns : sechSolitonRealField (-x) t 0 ^ 2 + sechSolitonRealField (-x) t 1 ^ 2 =
      sechSolitonRealField x t 0 ^ 2 + sechSolitonRealField x t 1 ^ 2 := by
    rw [sechSolitonRealField_neg_x]
  exact ⟨by simp only [ln2Eom1_def, hns]; linarith, by simp only [ln2Eom2_def, hns]; linarith⟩

theorem sechSolitonRealField_generalizedEulerLagrange_eq_zero (x t : ℝ) (α : Fin 2) :
    generalizedEulerLagrange ln2RealLag sechSolitonRealField x t α = 0 :=
  (generalizedEulerLagrange_ln2RealLag_eq_zero_iff
    (contDiff_sechSolitonRealField.of_le (by simp)) x t).mpr (sechSolitonRealField_ln2Eom x t) α

theorem sechSolitonRealField_hamilton_eqs (x t : ℝ) :
    let π := fun y s ↦ ![sechSolitonRealField y s 1, -sechSolitonRealField y s 0]
    let φ := fun y ↦ sechSolitonRealField y t; let πt := fun y ↦ π y t
    OnConstraintSurface ln2Constraints φ πt ∧
      timeDeriv sechSolitonRealField 0 x t = genFuncDerivPi ln2HamWithMomenta φ πt x 0 ∧
      timeDeriv sechSolitonRealField 1 x t = genFuncDerivPi ln2HamWithMomenta φ πt x 1 ∧
      timeDeriv π 0 x t = -genFuncDerivPhi ln2HamWithMomenta φ πt x 0 ∧
      timeDeriv π 1 x t = -genFuncDerivPhi ln2HamWithMomenta φ πt x 1 := by
  intro π _ _
  have hc : ∀ s, OnConstraintSurface ln2Constraints (fun y ↦ sechSolitonRealField y s)
      (fun y ↦ π y s) := fun _ ↦
    (onConstraintSurface_ln2Constraints_iff _ _).mpr fun _ ↦ ⟨rfl, rfl⟩
  have h0 := sechSolitonRealField_ln2Eom x t
  have h1 := ln2Ham_eq_vel_zero sechSolitonRealField π x t
  have h2 := ln2Ham_eq_vel_one sechSolitonRealField π x t
  have h3 := ln2Ham_eq_mom_zero_onConstraintSurface hc x t
  have h4 := ln2Ham_eq_mom_one_onConstraintSurface hc x t
  exact ⟨hc t, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Section 5.6: Integrated Hamiltonians and Complex Wirtinger Equation -/

private def ln2CompS (φ : 𝓢(ℝ, Fin 2 → ℝ)) (α : Fin 2) : 𝓢(ℝ, ℝ) :=
  φ.postcompCLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) α)
private def ln2ReflS (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) f
private def ln2MulS (f g : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (⇑f) g

private lemma ln2CompS_apply (φ : 𝓢(ℝ, Fin 2 → ℝ)) (α : Fin 2) (x : ℝ) :
    ln2CompS φ α x = φ x α := rfl
private lemma ln2ReflS_apply (f : 𝓢(ℝ, ℝ)) (x : ℝ) : ln2ReflS f x = f (-x) := by
  simp only [ln2ReflS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_neg, Pi.neg_apply, id_eq]
private lemma ln2MulS_apply (f g : 𝓢(ℝ, ℝ)) (x : ℝ) : ln2MulS f g x = f x * g x := by
  simp only [ln2MulS, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]

private lemma ln2_integrable_mul_deriv (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ f x * deriv g x) := by
  have heq : (fun x : ℝ ↦ f x * deriv g x) = ⇑f * ⇑(SchwartzMap.derivCLM ℝ ℝ g) := by
    ext x; simp [SchwartzMap.derivCLM_apply]
  rw [heq]
  exact (f.memLp 2).integrable_mul ((SchwartzMap.derivCLM ℝ ℝ g).memLp 2)

private lemma ln2_integrable_deriv_mul (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ deriv f x * g x) := by
  have heq : (fun x : ℝ ↦ deriv f x * g x) = ⇑(SchwartzMap.derivCLM ℝ ℝ f) * ⇑g := by
    ext x; simp [SchwartzMap.derivCLM_apply]
  rw [heq]
  exact ((SchwartzMap.derivCLM ℝ ℝ f).memLp 2).integrable_mul (g.memLp 2)

private lemma ln2_integral_deriv_mul_eq_zero (f g : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ, deriv (fun y ↦ f y * g y) x = 0 := by
  have hpt : (fun x : ℝ ↦ deriv (fun y ↦ f y * g y) x) =
      fun x ↦ deriv f x * g x + f x * deriv g x := funext fun x ↦
    ((f.differentiableAt (x := x)).hasDerivAt.mul
      (g.differentiableAt (x := x)).hasDerivAt).deriv
  rw [hpt, integral_add (ln2_integrable_deriv_mul f g) (ln2_integrable_mul_deriv f g),
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f g]
  ring

private lemma ln2_schwartz_quartic_int (a b c d : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ a x * b x * c x * d x) := by
  have heq : (fun x : ℝ ↦ a x * b x * c x * d x) =
      ⇑(ln2MulS a (ln2MulS b (ln2MulS c d))) := by
    ext x; simp only [ln2MulS_apply]; ring
  rw [heq]
  exact (ln2MulS a (ln2MulS b (ln2MulS c d))).integrable

/-- On the LN2 constraint surface, `ln2TotalHamWithMultipliers` coincides pointwise with
`ln2ReducedHamReal`. -/
theorem ln2TotalHamWithMultipliers_onConstraintSurface (lam : Fin 2 → ℝ → ℝ)
    {φ π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface ln2Constraints φ π) (x : ℝ) :
    ln2TotalHamWithMultipliers lam x (spatialJetPair 4 2 (packPhase φ π) x) =
      ln2ReducedHamReal (spatialJetPair 2 1 φ x) := by
  rw [onConstraintSurface_def] at hc
  rw [ln2TotalHamWithMultipliers_def, smearConstraintDensity_def, smearConstraintDensity_def,
    hc 0 x, hc 1 x, mul_zero, mul_zero, add_zero, add_zero,
    ln2BaseHamDensity_eq_ln2ReducedHamReal]

/-- Total-derivative relation between `ln2ReducedHamReal` and `ln2HamWithMomenta` on the LN2
constraint surface. -/
theorem ln2ReducedHamReal_sub_ln2HamWithMomenta_onConstraintSurface {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) {π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface ln2Constraints φ π)
    (x : ℝ) :
    ln2ReducedHamReal (spatialJetPair 2 1 φ x) -
        ln2HamWithMomenta (spatialJetPair 4 2 (packPhase φ π) x) =
      -deriv (fun y ↦ φ y 0 * deriv (fun z ↦ φ z 0) y +
        φ y 1 * deriv (fun z ↦ φ z 1) y) x := by
  rw [← ln2BaseHamDensity_eq_ln2ReducedHamReal φ π x]
  exact ln2BaseHamDensity_sub_ln2HamWithMomenta_onConstraintSurface hφ hc x

/-- Integrability of the reduced real LN2 Hamiltonian density for Schwartz fields. -/
theorem integrable_ln2ReducedHamReal_of_schwartz (φ : 𝓢(ℝ, Fin 2 → ℝ)) :
    Integrable (fun x : ℝ ↦ ln2ReducedHamReal (spatialJetPair 2 1 φ x)) := by
  let f₀ := ln2CompS φ 0; let f₁ := ln2CompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  let r₀ := ln2ReflS f₀; let r₁ := ln2ReflS f₁
  have hfun_comp : ∀ α : Fin 2, ⇑(ln2CompS φ α) = fun z : ℝ ↦ φ z α :=
    fun α ↦ funext (ln2CompS_apply φ α)
  have hfun : (fun x : ℝ ↦ ln2ReducedHamReal (spatialJetPair 2 1 φ x)) = fun x ↦
      -(d₀ x ^ 2) - d₁ x ^ 2 + (1 / 2 : ℝ) * (f₀ x * f₀ x * f₀ x * f₀ x +
        2 * (f₀ x * f₀ x * f₁ x * f₁ x) + f₁ x * f₁ x * f₁ x * f₁ x +
        (f₀ x * f₀ x * r₀ x * r₀ x + f₀ x * f₀ x * r₁ x * r₁ x +
          f₁ x * f₁ x * r₀ x * r₀ x + f₁ x * f₁ x * r₁ x * r₁ x)) := by
    ext x
    simp only [ln2ReducedHamReal_def, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      Fin.val_zero, Fin.val_one, spatialIterDeriv_zero, spatialIterDeriv_one, d₀, d₁, r₀, r₁,
      f₀, f₁, ln2CompS_apply, ln2ReflS_apply, SchwartzMap.derivCLM_apply, hfun_comp 0,
      hfun_comp 1]
    ring
  rw [hfun]
  have hd0 : Integrable (fun x : ℝ ↦ d₀ x ^ 2) := by
    simpa only [Pi.pow_apply] using (d₀.memLp 2).integrable_sq
  have hd1 : Integrable (fun x : ℝ ↦ d₁ x ^ 2) := by
    simpa only [Pi.pow_apply] using (d₁.memLp 2).integrable_sq
  have hq : Integrable (fun x ↦ f₀ x * f₀ x * f₀ x * f₀ x +
      2 * (f₀ x * f₀ x * f₁ x * f₁ x) + f₁ x * f₁ x * f₁ x * f₁ x +
      (f₀ x * f₀ x * r₀ x * r₀ x + f₀ x * f₀ x * r₁ x * r₁ x +
        f₁ x * f₁ x * r₀ x * r₀ x + f₁ x * f₁ x * r₁ x * r₁ x)) :=
    (((ln2_schwartz_quartic_int f₀ f₀ f₀ f₀).add
      ((ln2_schwartz_quartic_int f₀ f₀ f₁ f₁).const_mul 2)).add
      (ln2_schwartz_quartic_int f₁ f₁ f₁ f₁)).add
      ((((ln2_schwartz_quartic_int f₀ f₀ r₀ r₀).add (ln2_schwartz_quartic_int f₀ f₀ r₁ r₁)).add
        (ln2_schwartz_quartic_int f₁ f₁ r₀ r₀)).add (ln2_schwartz_quartic_int f₁ f₁ r₁ r₁))
  exact (hd0.neg.sub hd1).add (hq.const_mul (1 / 2 : ℝ))

/-- Equality of integrated `ln2HamWithMomenta` and `ln2ReducedHamReal` on the constraint surface
for Schwartz fields. -/
theorem integral_ln2HamWithMomenta_eq_ln2ReducedHamReal (φ : 𝓢(ℝ, Fin 2 → ℝ))
    {π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface ln2Constraints φ π) :
    (∫ x : ℝ, ln2HamWithMomenta (spatialJetPair 4 2 (packPhase φ π) x)) =
      ∫ x : ℝ, ln2ReducedHamReal (spatialJetPair 2 1 φ x) := by
  let f₀ := ln2CompS φ 0; let f₁ := ln2CompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  have hfun_comp : ∀ α : Fin 2, (fun z : ℝ ↦ φ z α) = ⇑(ln2CompS φ α) :=
    fun α ↦ funext fun z ↦ (ln2CompS_apply φ α z).symm
  have hprod_eq : (fun y : ℝ ↦ φ y 0 * deriv (fun z ↦ φ z 0) y +
        φ y 1 * deriv (fun z ↦ φ z 1) y) = fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y := by
    ext y; simp only [f₀, f₁, d₀, d₁, SchwartzMap.derivCLM_apply, ← hfun_comp 0, ← hfun_comp 1]
  have hpt : (fun x : ℝ ↦ deriv (fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y) x) =
      fun x ↦ deriv (fun y ↦ f₀ y * d₀ y) x + deriv (fun y ↦ f₁ y * d₁ y) x := funext fun x ↦
    deriv_fun_add ((f₀.differentiableAt (x := x)).mul (d₀.differentiableAt (x := x)))
      ((f₁.differentiableAt (x := x)).mul (d₁.differentiableAt (x := x)))
  have hi0 : Integrable (fun x : ℝ ↦ deriv (fun y ↦ f₀ y * d₀ y) x) := by
    rw [show (fun x ↦ deriv (fun y ↦ f₀ y * d₀ y) x) = fun x ↦
        deriv f₀ x * d₀ x + f₀ x * deriv d₀ x from funext fun x ↦
        ((f₀.differentiableAt (x := x)).hasDerivAt.mul
          (d₀.differentiableAt (x := x)).hasDerivAt).deriv]
    exact (ln2_integrable_deriv_mul f₀ d₀).add (ln2_integrable_mul_deriv f₀ d₀)
  have hi1 : Integrable (fun x : ℝ ↦ deriv (fun y ↦ f₁ y * d₁ y) x) := by
    rw [show (fun x ↦ deriv (fun y ↦ f₁ y * d₁ y) x) = fun x ↦
        deriv f₁ x * d₁ x + f₁ x * deriv d₁ x from funext fun x ↦
        ((f₁.differentiableAt (x := x)).hasDerivAt.mul
          (d₁.differentiableAt (x := x)).hasDerivAt).deriv]
    exact (ln2_integrable_deriv_mul f₁ d₁).add (ln2_integrable_mul_deriv f₁ d₁)
  have hb_int : Integrable (fun x : ℝ ↦ deriv (fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y) x) := by
    rw [hpt]; exact hi0.add hi1
  have hb_zero : ∫ x : ℝ, deriv (fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y) x = 0 := by
    rw [hpt, integral_add hi0 hi1, ln2_integral_deriv_mul_eq_zero f₀ d₀,
      ln2_integral_deriv_mul_eq_zero f₁ d₁, add_zero]
  have hsub : (fun x : ℝ ↦ ln2HamWithMomenta (spatialJetPair 4 2 (packPhase φ π) x)) =
      fun x ↦ ln2ReducedHamReal (spatialJetPair 2 1 φ x) +
        deriv (fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y) x := funext fun x ↦ by
    rw [← hprod_eq]
    linarith [ln2ReducedHamReal_sub_ln2HamWithMomenta_onConstraintSurface (φ.smooth 2) hc x]
  rw [hsub, integral_add (integrable_ln2ReducedHamReal_of_schwartz φ) hb_int, hb_zero, add_zero]

/-- Real-pair flattening compatibility for `ln2ReducedHamComplex`. -/
theorem ln2ReducedHamComplex_eq_ofReal (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    ln2ReducedHamComplex p = (ln2ReducedHamReal (complexJetPairToRealCLM 1 p) : ℂ) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [ln2ReducedHamComplex_def, ln2ReducedHamReal_def, hn (p.1 1), hn (p.1 0), hn (p.2 0),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      complexJetPairToRealCLM_fst, complexJetPairToRealCLM_snd, complexJetToRealCLM_apply,
      ↓reduceIte, h10, sq] <;>
    ring

/-- Complex conjugate-Wirtinger generalized functional derivative `δH_{LN2} / δu^*(x)`. -/
theorem conjWirtingerGenFuncDeriv_ln2ReducedHamComplex {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (x : ℝ) :
    conjWirtingerGenFuncDeriv ln2ReducedHamComplex u x =
      iteratedDeriv 2 u x + (((‖u x‖ ^ 2 + ‖u (-x)‖ ^ 2 : ℝ) : ℂ) * u x) := by
  have hφ : ContDiff ℝ 2 (complexFieldToRealPair u) := contDiff_complexFieldToRealPair hu
  have h1 := fun y ↦ ((hu.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
  have hr : deriv (fun y ↦ (u y).re) = fun y ↦ (deriv u y).re := funext fun y ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (h1 y)).deriv
  have hi : deriv (fun y ↦ (u y).im) = fun y ↦ (deriv u y).im := funext fun y ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (h1 y)).deriv
  have hd2 : DifferentiableAt ℝ (deriv u) x := by
    have hu2 : ContDiff ℝ (1 + 1) u := by simpa [one_add_one_eq_two] using hu
    exact (contDiff_succ_iff_deriv.mp hu2).2.2.differentiable one_ne_zero x
  have hdx0 : (iteratedDeriv 2 u x).re = iteratedDeriv 2 (fun y ↦ (u y).re) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
      iteratedDeriv_succ', iteratedDeriv_one, hr]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd2.hasDerivAt).deriv.symm
  have hdx1 : (iteratedDeriv 2 u x).im = iteratedDeriv 2 (fun y ↦ (u y).im) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
      iteratedDeriv_succ', iteratedDeriv_one, hi]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd2.hasDerivAt).deriv.symm
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [conjWirtingerGenFuncDeriv_eq_ofReal_genFuncDeriv ln2ReducedHamComplex_eq_ofReal
      (contDiff_ln2ReducedHamReal.of_le (WithTop.coe_le_coe.mpr le_top)) hu x,
    genFuncDeriv_ln2ReducedHamReal hφ x 0, genFuncDeriv_ln2ReducedHamReal hφ x 1]
  simp only [complexFieldToRealPair_zero, complexFieldToRealPair_one, ← hdx0, ← hdx1, hn]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, sq] <;>
    (norm_num; ring)

/-- Equivalence of `ln2ComplexPDE u x t = 0` with `i u_t = δH_{LN2} / δu^*(x)`. -/
theorem ln2ComplexPDE_eq_zero_iff_complex_hamilton {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    ln2ComplexPDE u x t = 0 ↔
      Complex.I * deriv (fun s ↦ u x s) t =
        conjWirtingerGenFuncDeriv ln2ReducedHamComplex (fun y ↦ u y t) x := by
  rw [ln2ComplexPDE_def, conjWirtingerGenFuncDeriv_ln2ReducedHamComplex hx x, sub_sub, sub_eq_zero]

/-- Exact `sechSoliton` solution satisfies the complex Wirtinger Hamilton equation for LN2. -/
theorem sechSoliton_ln2_complex_hamilton (x t : ℝ) :
    Complex.I * deriv (fun s ↦ sechSoliton x s) t =
      conjWirtingerGenFuncDeriv ln2ReducedHamComplex (fun y ↦ sechSoliton y t) x := by
  have hqx : ContDiff ℝ 2 (fun y ↦ sechSoliton y t) := by
    rw [show (fun y : ℝ ↦ sechSoliton y t) =
      fun y : ℝ ↦ (sech y : ℂ) * Complex.exp (-Complex.I * t) from
        funext fun y ↦ sechSoliton_def y t]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_sech).mul contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact (ln2ComplexPDE_eq_zero_iff_complex_hamilton hqx).mp (ln2ComplexPDE_sechSoliton x t)

end Papers.arxiv_2609_22066
