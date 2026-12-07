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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Hamiltonian Formalism of the LN1 Nonlocal NLS Equation

Formalizes Section 4 (lines 387–475) of Pazarci, Ghazanfari, and
Gahramanov (`arXiv:2609.22066v1`) under standard Lean axioms.

## Source correspondence

Section 4 (lines 387–475) of
`article_arxiv.tex` (`arXiv:2609.22066v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff SchwartzMap

namespace Papers.arxiv_2609_22066

private lemma ne_10_2 : (1 : Fin 2) ≠ 0 := by decide
private lemma ne_01_j : (0 : Fin (1 + 1)) ≠ 1 := by decide
private lemma ne_10_j : (1 : Fin (1 + 1)) ≠ 0 := by decide
private lemma ne_01_4 : (0 : Fin (2 + 2)) ≠ 1 := by decide
private lemma ne_10_4 : (1 : Fin (2 + 2)) ≠ 0 := by decide
private lemma iterDeriv_zero_fun (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := iteratedDeriv_const_zero
private lemma sid_pack0 (k : ℕ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) 0 x = spatialIterDeriv k φ 0 x :=
  spatialIterDeriv_packPhase_castAdd k φ π 0 x
private lemma sid_pack1 (k : ℕ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) 1 x = spatialIterDeriv k φ 1 x :=
  spatialIterDeriv_packPhase_castAdd k φ π 1 x
private lemma sid_pack2 (k : ℕ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) 2 x = spatialIterDeriv k π 0 x :=
  spatialIterDeriv_packPhase_natAdd k φ π 0 x
private lemma sid_pack3 (k : ℕ) (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) 3 x = spatialIterDeriv k π 1 x :=
  spatialIterDeriv_packPhase_natAdd k φ π 1 x

private lemma fderiv_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (hF : Differentiable ℝ F) (p v : E) {g : ℝ → ℝ} {c c' : ℝ} (hd : HasDerivAt g c 0)
    (hg : ∀ s : ℝ, F (p + s • v) = g s) (hc : c = c') : fderiv ℝ F p v = c' := by
  have hl : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hFd : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hF p).hasFDerivAt
  rw [← hc]; exact (hFd.comp_hasDerivAt 0 hl).unique
    (show HasDerivAt (fun s ↦ F (p + s • v)) c 0 from (funext hg).symm ▸ hd)

private lemma hd_aff (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + b * s) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
private lemma hd_sq (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ (a + b * s) ^ 2) (2 * a * b) 0 :=
  ((hd_aff a b).fun_pow 2).congr_deriv (by norm_num)

private lemma diffAt_sid1 {N : ℕ} (φ : ℝ → Fin N → ℝ) (hφ : ContDiff ℝ 2 φ) (α : Fin N)
    (x : ℝ) : DifferentiableAt ℝ (fun y ↦ spatialIterDeriv 1 φ α y) x := by
  have hy : ContDiff ℝ (1 + 1) (fun y ↦ φ y α) := (contDiff_pi.mp hφ) α
  rw [show (fun y ↦ spatialIterDeriv 1 φ α y) = deriv (fun y ↦ φ y α) from
    funext fun y ↦ spatialIterDeriv_one φ α y]
  exact (contDiff_succ_iff_deriv.mp hy).2.2.differentiable one_ne_zero x

/-! ### 1. LN1 Complex Equation and Real Decomposition -/

/-- The LN1 nonlocal NLS PDE operator (Eq. (59), line 390). -/
def ln1ComplexPDE (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ u x s) t - iteratedDeriv 2 (fun y ↦ u y t) x -
    (1 / 2 : ℂ) * u x t ^ 2 * star (u (-x) t) -
    (((‖u x t‖ ^ 2 + 1 / 2 * ‖u (-x) t‖ ^ 2 : ℝ) : ℂ) * u (-x) t)
theorem ln1ComplexPDE_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : ln1ComplexPDE u x t =
    Complex.I * deriv (fun s ↦ u x s) t - iteratedDeriv 2 (fun y ↦ u y t) x -
      (1 / 2 : ℂ) * u x t ^ 2 * star (u (-x) t) -
      (((‖u x t‖ ^ 2 + 1 / 2 * ‖u (-x) t‖ ^ 2 : ℝ) : ℂ) * u (-x) t) := (rfl)

/-- First coupled real LN1 equation of motion (Eq. (63), line 414). -/
def ln1Eom1 (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  2 * timeDeriv u 0 x t - 2 * spaceIterDeriv 2 u 1 x t - u x t 0 ^ 2 * u (-x) t 1 -
    2 * u x t 0 * u x t 1 * u (-x) t 0 - 3 * u x t 1 ^ 2 * u (-x) t 1 -
    u (-x) t 0 ^ 2 * u (-x) t 1 - u (-x) t 1 ^ 3
theorem ln1Eom1_def (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ln1Eom1 u x t =
    2 * timeDeriv u 0 x t - 2 * spaceIterDeriv 2 u 1 x t - u x t 0 ^ 2 * u (-x) t 1 -
      2 * u x t 0 * u x t 1 * u (-x) t 0 - 3 * u x t 1 ^ 2 * u (-x) t 1 -
      u (-x) t 0 ^ 2 * u (-x) t 1 - u (-x) t 1 ^ 3 := (rfl)

/-- Second coupled real LN1 equation of motion (Eq. (64), line 416). -/
def ln1Eom2 (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  2 * timeDeriv u 1 x t + 2 * spaceIterDeriv 2 u 0 x t + 3 * u x t 0 ^ 2 * u (-x) t 0 +
    2 * u x t 0 * u x t 1 * u (-x) t 1 + u x t 1 ^ 2 * u (-x) t 0 +
    u (-x) t 0 ^ 3 + u (-x) t 0 * u (-x) t 1 ^ 2
theorem ln1Eom2_def (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) : ln1Eom2 u x t =
    2 * timeDeriv u 1 x t + 2 * spaceIterDeriv 2 u 0 x t + 3 * u x t 0 ^ 2 * u (-x) t 0 +
      2 * u x t 0 * u x t 1 * u (-x) t 1 + u x t 1 ^ 2 * u (-x) t 0 +
      u (-x) t 0 ^ 3 + u (-x) t 0 * u (-x) t 1 ^ 2 := (rfl)

private lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
private lemma deriv_re_im {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    (deriv f t).re = deriv (fun s ↦ (f s).re) t ∧
      (deriv f t).im = deriv (fun s ↦ (f s).im) t :=
  ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm,
   (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm⟩
private lemma iter2_re_im {f : ℝ → ℂ} (x : ℝ) (hf : ContDiff ℝ 2 f) :
    (iteratedDeriv 2 f x).re = iteratedDeriv 2 (fun y ↦ (f y).re) x ∧
      (iteratedDeriv 2 f x).im = iteratedDeriv 2 (fun y ↦ (f y).im) x := by
  have hd : Differentiable ℝ (deriv f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from by norm_num] at hf
    exact (contDiff_succ_iff_deriv.mp hf).2.2.differentiable one_ne_zero
  have h1 := (hf.of_le one_le_two).differentiable one_ne_zero
  have h2C : iteratedDeriv 2 f x = deriv (deriv f) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h2R : ∀ g : ℝ → ℝ, iteratedDeriv 2 g x = deriv (deriv g) x := fun g ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2C, h2R, h2R, show (deriv fun y ↦ (f y).re) = fun y ↦ (deriv f y).re from funext fun y ↦
    (deriv_re_im (h1 y)).1.symm, show (deriv fun y ↦ (f y).im) = fun y ↦ (deriv f y).im from
    funext fun y ↦ (deriv_re_im (h1 y)).2.symm]; exact deriv_re_im (hd x)

private lemma ln1ComplexPDE_re_im {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u x s) t) (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    (ln1ComplexPDE u x t).re =
      -(1 / 2 : ℝ) * ln1Eom2 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t ∧
    (ln1ComplexPDE u x t).im =
      (1 / 2 : ℝ) * ln1Eom1 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t := by
  have hdt := deriv_re_im ht; have hdx := iter2_re_im x hx
  simp only [ln1ComplexPDE_def, ln1Eom1_def, ln1Eom2_def, timeDeriv_def, spaceIterDeriv_def,
    complexFieldToRealPair_zero, complexFieldToRealPair_one,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
  rw [norm_sq_re_im (u x t), norm_sq_re_im (u (-x) t)]
  exact ⟨by simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.ofReal_re, Complex.ofReal_im, add_zero,
      Complex.star_def, Complex.conj_re, Complex.conj_im, pow_two, ← hdt.2, ← hdx.1]; ring,
    by simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, pow_two, ← hdt.1, ← hdx.2]; ring⟩

/-- Real part of `ln1ComplexPDE` equals `-(1 / 2) * ln1Eom2` on the real decomposition. -/
theorem ln1ComplexPDE_re {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u x s) t) (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    (ln1ComplexPDE u x t).re = -(1 / 2 : ℝ) *
      ln1Eom2 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t :=
  (ln1ComplexPDE_re_im ht hx).1

/-- Imaginary part of `ln1ComplexPDE` equals `(1 / 2) * ln1Eom1` on the real decomposition. -/
theorem ln1ComplexPDE_im {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u x s) t) (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    (ln1ComplexPDE u x t).im = (1 / 2 : ℝ) *
      ln1Eom1 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t :=
  (ln1ComplexPDE_re_im ht hx).2

/-- Equivalence of `ln1ComplexPDE = 0` with `ln1Eom1 = 0 ∧ ln1Eom2 = 0` (line 419). -/
theorem ln1ComplexPDE_eq_zero_iff {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u x s) t) (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    ln1ComplexPDE u x t = 0 ↔
      ln1Eom1 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t = 0 ∧
      ln1Eom2 (fun y s ↦ complexFieldToRealPair (fun z ↦ u z s) y) x t = 0 := by
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im,
    ln1ComplexPDE_re ht hx, ln1ComplexPDE_im ht hx]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! ### 2. Complex and Real Nonlocal Lagrangians -/

/-- Complex Lagrangian density `ℒ_LN1` (Eq. (60), lines 394–395). -/
def ln1ComplexLag (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) : ℝ :=
  -(star (p.1.2 0) * p.1.1).im + ‖p.1.2 1‖ ^ 2 - ‖p.1.2 0‖ ^ 2 * (p.1.2 0 * star (p.2.2 0)).re
theorem ln1ComplexLag_def (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) :
    ln1ComplexLag p = -(star (p.1.2 0) * p.1.1).im + ‖p.1.2 1‖ ^ 2 -
      ‖p.1.2 0‖ ^ 2 * (p.1.2 0 * star (p.2.2 0)).re := (rfl)

/-- Real two-component Lagrangian density `ℒ_LN1` (lines 407–408). -/
def ln1RealLag (p : FieldJet 2 1 × FieldJet 2 1) : ℝ :=
  -(p.1.2 0 0 * p.1.1 1) + p.1.2 1 0 * p.1.1 0 + p.1.2 0 1 ^ 2 + p.1.2 1 1 ^ 2 -
    (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) * (p.1.2 0 0 * p.2.2 0 0 + p.1.2 1 0 * p.2.2 1 0)
theorem ln1RealLag_def (p : FieldJet 2 1 × FieldJet 2 1) : ln1RealLag p =
    -(p.1.2 0 0 * p.1.1 1) + p.1.2 1 0 * p.1.1 0 + p.1.2 0 1 ^ 2 + p.1.2 1 1 ^ 2 -
      (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) * (p.1.2 0 0 * p.2.2 0 0 + p.1.2 1 0 * p.2.2 1 0) := (rfl)

/-- Real two-component embedding of a complex 1-jet pair. -/
def ln1ComplexFieldJetPairToReal
    (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) : FieldJet 2 1 × FieldJet 2 1 :=
  ((fun α ↦ if α = 0 then p.1.1.re else p.1.1.im,
    fun α k ↦ if α = 0 then (p.1.2 k).re else (p.1.2 k).im),
   (fun α ↦ if α = 0 then p.2.1.re else p.2.1.im,
    fun α k ↦ if α = 0 then (p.2.2 k).re else (p.2.2 k).im))
theorem ln1ComplexFieldJetPairToReal_def
    (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) : ln1ComplexFieldJetPairToReal p =
    ((fun α ↦ if α = 0 then p.1.1.re else p.1.1.im,
      fun α k ↦ if α = 0 then (p.1.2 k).re else (p.1.2 k).im),
     (fun α ↦ if α = 0 then p.2.1.re else p.2.1.im,
      fun α k ↦ if α = 0 then (p.2.2 k).re else (p.2.2 k).im)) := (rfl)

/-- Equivalence of the complex and real LN1 Lagrangian densities (lines 406–409). -/
theorem ln1ComplexLag_eq_ln1RealLag
    (p : (ℂ × ComplexSpatialJet 1) × (ℂ × ComplexSpatialJet 1)) :
    ln1ComplexLag p = ln1RealLag (ln1ComplexFieldJetPairToReal p) := by
  rw [ln1ComplexLag_def, ln1RealLag_def, ln1ComplexFieldJetPairToReal_def,
    norm_sq_re_im (p.1.2 1), norm_sq_re_im (p.1.2 0)]
  simp only [↓reduceIte, ne_10_2, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-- `ln1RealLag` is `C^∞`-smooth on `FieldJet 2 1 × FieldJet 2 1`. -/
theorem contDiff_ln1RealLag : ContDiff ℝ ∞ ln1RealLag := by
  rw [show ln1RealLag = fun p ↦ -(jetLocCLM 0 0 p * velLocCLM 1 p) +
      jetLocCLM 1 0 p * velLocCLM 0 p + jetLocCLM 0 1 p ^ 2 + jetLocCLM 1 1 p ^ 2 -
      (jetLocCLM 0 0 p ^ 2 + jetLocCLM 1 0 p ^ 2) *
        (jetLocCLM 0 0 p * jetReflCLM 0 0 p + jetLocCLM 1 0 p * jetReflCLM 1 0 p) from
    funext fun p ↦ by simp [ln1RealLag_def]]; fun_prop

/-! ### 3. Generalized Euler–Lagrange Equivalence -/

private lemma fderiv_ln1RealLag (p v : FieldJet 2 1 × FieldJet 2 1) :
    fderiv ℝ ln1RealLag p v = -(v.1.2 0 0 * p.1.1 1 + p.1.2 0 0 * v.1.1 1) +
      (v.1.2 1 0 * p.1.1 0 + p.1.2 1 0 * v.1.1 0) + 2 * p.1.2 0 1 * v.1.2 0 1 +
      2 * p.1.2 1 1 * v.1.2 1 1 - ((2 * p.1.2 0 0 * v.1.2 0 0 + 2 * p.1.2 1 0 * v.1.2 1 0) *
      (p.1.2 0 0 * p.2.2 0 0 + p.1.2 1 0 * p.2.2 1 0) + (p.1.2 0 0 ^ 2 + p.1.2 1 0 ^ 2) *
      (v.1.2 0 0 * p.2.2 0 0 + p.1.2 0 0 * v.2.2 0 0 + v.1.2 1 0 * p.2.2 1 0 +
        p.1.2 1 0 * v.2.2 1 0)) := by
  let a := hd_aff (p.1.2 0 0) (v.1.2 0 0); let b := hd_aff (p.1.2 1 0) (v.1.2 1 0)
  let c := hd_aff (p.2.2 0 0) (v.2.2 0 0); let d := hd_aff (p.2.2 1 0) (v.2.2 1 0)
  have hv := (((((a.fun_mul (hd_aff (p.1.1 1) (v.1.1 1))).fun_neg).fun_add
    (b.fun_mul (hd_aff (p.1.1 0) (v.1.1 0)))).fun_add (hd_sq (p.1.2 0 1) (v.1.2 0 1))).fun_add
    (hd_sq (p.1.2 1 1) (v.1.2 1 1)))
  have hnl := ((hd_sq (p.1.2 0 0) (v.1.2 0 0)).fun_add (hd_sq (p.1.2 1 0) (v.1.2 1 0))).fun_mul
    ((a.fun_mul c).fun_add (b.fun_mul d))
  exact fderiv_of_line (contDiff_ln1RealLag.differentiable (by simp)) p v (hv.fun_sub hnl)
    (fun s ↦ by simp only [ln1RealLag_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) (by ring)

private lemma partialVelLoc_ln1RealLag (p : FieldJet 2 1 × FieldJet 2 1) (α : Fin 2) :
    partialVelLoc ln1RealLag p α = if α = 0 then p.1.2 1 0 else -p.1.2 0 0 := by
  rw [partialVelLoc_def, fderiv_ln1RealLag]; fin_cases α <;> simp
private lemma partialVelRefl_ln1RealLag (p : FieldJet 2 1 × FieldJet 2 1) (α : Fin 2) :
    partialVelRefl ln1RealLag p α = 0 := by rw [partialVelRefl_def, fderiv_ln1RealLag]; simp

private lemma diffAt_spaceIter1 {N : ℕ} {u : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (α : Fin N) (x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ spaceIterDeriv 1 u α y t) x := by
  rw [show (fun y ↦ spaceIterDeriv 1 u α y t) = fun y ↦ spatialIterDeriv 1 (fun z ↦ u z t) α y
    from funext fun y ↦ by rw [spaceIterDeriv_one, spatialIterDeriv_one]]
  exact diffAt_sid1 (fun z ↦ u z t) (hu.comp (contDiff_id.prodMk contDiff_const)) α x

private lemma el_ln1RealLag_both {u : ℝ → ℝ → Fin 2 → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x t : ℝ) : generalizedEulerLagrange ln1RealLag u x t 0 = -ln1Eom2 u x t ∧
      generalizedEulerLagrange ln1RealLag u x t 1 = ln1Eom1 u x t := by
  have h2 : ∀ α : Fin 2, deriv (fun y ↦ 2 * spaceIterDeriv 1 u α y t) x =
      2 * spaceIterDeriv 2 u α x t := fun α ↦ by
    rw [deriv_const_mul _ (diffAt_spaceIter1 hu α x t), ← spaceIterDeriv_succ]
  have ht : deriv (fun s ↦ -u x s 0) t = -timeDeriv u 0 x t := by
    rw [show (fun s ↦ -u x s 0) = -(fun s ↦ u x s 0) from rfl, deriv.neg, timeDeriv_def]
  constructor <;>
  · rw [generalizedEulerLagrange_def, eulerLagrangeLocal_def, eulerLagrangeReflected_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, partialVelLoc_ln1RealLag, partialVelRefl_ln1RealLag,
      partialJetLoc_def, partialJetRefl_def, fderiv_ln1RealLag, ne_10_j, ne_01_j, ↓reduceIte,
      spaceTimeJetPair_fst, spaceTimeJetPair_snd, spaceTimeJet_fst, spaceTimeJet_snd,
      spaceIterDeriv_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.single_apply, mul_zero,
      zero_mul, mul_one, sub_zero, add_zero, zero_add, neg_zero, deriv_const]
    first | (rw [h2 0, ← timeDeriv_def, ln1Eom2_def]; ring) |
      (rw [h2 1, ht, ln1Eom1_def]; ring)

/-- Generalized Euler–Lagrange equation wrt `φ(x)` reproduces `-ln1Eom2` (Eq. (64)). -/
theorem generalizedEulerLagrange_ln1RealLag_zero {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrange ln1RealLag u x t 0 = -ln1Eom2 u x t := (el_ln1RealLag_both hu x t).1
/-- Generalized Euler–Lagrange equation wrt `ψ(x)` reproduces `ln1Eom1` (Eq. (63)). -/
theorem generalizedEulerLagrange_ln1RealLag_one {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrange ln1RealLag u x t 1 = ln1Eom1 u x t := (el_ln1RealLag_both hu x t).2
/-- Reflected Euler–Lagrange equation wrt `φ(-x)` reproduces `-ln1Eom2` at `(-x, t)`. -/
theorem generalizedEulerLagrangeRefl_ln1RealLag_zero {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrangeRefl ln1RealLag u x t 0 = -ln1Eom2 u (-x) t := by
  rw [generalizedEulerLagrangeRefl_eq_neg, generalizedEulerLagrange_ln1RealLag_zero hu (-x) t]
/-- Reflected Euler–Lagrange equation wrt `ψ(-x)` reproduces `ln1Eom1` at `(-x, t)`. -/
theorem generalizedEulerLagrangeRefl_ln1RealLag_one {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    generalizedEulerLagrangeRefl ln1RealLag u x t 1 = ln1Eom1 u (-x) t := by
  rw [generalizedEulerLagrangeRefl_eq_neg, generalizedEulerLagrange_ln1RealLag_one hu (-x) t]

/-- Equivalence of generalized Euler–Lagrange equations for `ln1RealLag` with
Eqs. (63)–(64) and their reflected counterparts (lines 412–419). -/
theorem generalizedEulerLagrange_ln1RealLag_iff {u : ℝ → ℝ → Fin 2 → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    ((∀ x : ℝ, generalizedEulerLagrange ln1RealLag u x t 0 = 0 ∧
        generalizedEulerLagrange ln1RealLag u x t 1 = 0) ↔
      (∀ x : ℝ, ln1Eom1 u x t = 0 ∧ ln1Eom2 u x t = 0)) ∧
    ((∀ x : ℝ, generalizedEulerLagrangeRefl ln1RealLag u x t 0 = 0 ∧
        generalizedEulerLagrangeRefl ln1RealLag u x t 1 = 0) ↔
      (∀ x : ℝ, ln1Eom1 u (-x) t = 0 ∧ ln1Eom2 u (-x) t = 0)) := by
  constructor <;> [simp_rw [generalizedEulerLagrange_ln1RealLag_zero hu,
    generalizedEulerLagrange_ln1RealLag_one hu, neg_eq_zero, and_comm];
    simp_rw [generalizedEulerLagrangeRefl_ln1RealLag_zero hu,
    generalizedEulerLagrangeRefl_ln1RealLag_one hu, neg_eq_zero, and_comm]]

/-! ### 4. Velocity Hessian, Momenta, Constraints, and Total Hamiltonian -/

private lemma ln1RealLag_affineVel (v₁ v₂ : Fin 2 → ℝ) (s₁ s₂ : SpatialJet 2 1) :
    ln1RealLag ((v₁, s₁), (v₂, s₂)) =
      (s₁ 0 1 ^ 2 + s₁ 1 1 ^ 2 -
        (s₁ 0 0 ^ 2 + s₁ 1 0 ^ 2) * (s₁ 0 0 * s₂ 0 0 + s₁ 1 0 * s₂ 1 0)) +
      (∑ α : Fin 2, (if α = 0 then s₁ 1 0 else -s₁ 0 0) * v₁ α) +
      (∑ α : Fin 2, (0 : ℝ) * v₂ α) := by
  rw [ln1RealLag_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp [zero_mul, add_zero]; ring

/-- The local velocity Hessian of `ln1RealLag` vanishes identically (line 421). -/
@[simp] theorem velocityHessian_ln1RealLag (p : FieldJet 2 1 × FieldJet 2 1) (i j : Fin 2) :
    velocityHessian ln1RealLag p i j = 0 :=
  velocityHessian_eq_zero_of_affineVel ln1RealLag_affineVel p i j

/-- All four local, cross, and reflected blocks of `genVelocityHessian` vanish for `ln1RealLag`
(line 421). -/
@[simp] theorem genVelocityHessian_ln1RealLag (p : FieldJet 2 1 × FieldJet 2 1)
    (a b i j : Fin 2) : genVelocityHessian ln1RealLag p a b i j = 0 :=
  genVelocityHessian_eq_zero_of_affineVel ln1RealLag_affineVel p a b i j

@[simp] theorem genVelocityHessianDiag_ln1RealLag (u : ℝ → ℝ → Fin 2 → ℝ)
    (x t : ℝ) (i j : Fin 2) : genVelocityHessianDiag ln1RealLag u x t i j = 0 :=
  genVelocityHessianDiag_eq_zero_of_affineVel ln1RealLag_affineVel u x t i j

@[simp] theorem genVelocityHessianRefl_ln1RealLag (u : ℝ → ℝ → Fin 2 → ℝ)
    (x t : ℝ) (i j : Fin 2) : genVelocityHessianRefl ln1RealLag u x t i j = 0 :=
  genVelocityHessianRefl_eq_zero_of_affineVel ln1RealLag_affineVel u x t i j

/-- Canonical momentum `π_φ = ψ` (Eq. (65), line 423). -/
@[simp] theorem genVelocityMomentum_ln1RealLag_zero (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    genVelocityMomentum ln1RealLag u x t 0 = u x t 1 := by
  rw [genVelocityMomentum_def, partialVelLoc_ln1RealLag, partialVelRefl_ln1RealLag]; simp
/-- Canonical momentum `π_ψ = -φ` (Eq. (66), line 425). -/
@[simp] theorem genVelocityMomentum_ln1RealLag_one (u : ℝ → ℝ → Fin 2 → ℝ) (x t : ℝ) :
    genVelocityMomentum ln1RealLag u x t 1 = -u x t 0 := by
  rw [genVelocityMomentum_def, partialVelLoc_ln1RealLag, partialVelRefl_ln1RealLag]; simp

/-- Primary Dirac–Bergmann constraints `c₁ = π_φ - ψ` and `c₂ = π_ψ + φ`
(Eqs. (67)–(68), lines 430–433). -/
def ln1Constraints : Fin 2 → ℝ → SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1 → ℝ
  | 0 => linearMomentumConstraint 0 (fun _ φ _ ↦ φ 1)
  | 1 => linearMomentumConstraint 1 (fun _ φ _ ↦ -φ 0)
theorem ln1Constraints_zero_def :
    ln1Constraints 0 = linearMomentumConstraint 0 (fun _ φ _ ↦ φ 1) := (rfl)
theorem ln1Constraints_one_def :
    ln1Constraints 1 = linearMomentumConstraint 1 (fun _ φ _ ↦ -φ 0) := (rfl)

/-- Characterization of the LN1 primary constraint surface `π_φ = ψ` and `π_ψ = -φ`. -/
theorem onConstraintSurface_ln1Constraints_iff (φ π : ℝ → Fin 2 → ℝ) :
    OnConstraintSurface ln1Constraints φ π ↔ ∀ x : ℝ, π x 0 = φ x 1 ∧ π x 1 = -φ x 0 := by
  rw [onConstraintSurface_def]; refine ⟨fun h x ↦ ?_, fun h i x ↦ ?_⟩
  · have h0 := h 0 x; have h1 := h 1 x
    rw [ln1Constraints_zero_def, linearMomentumConstraint_def] at h0
    rw [ln1Constraints_one_def, linearMomentumConstraint_def] at h1
    simp only [spatialJetPair_fst, spatialJet_apply, Fin.val_zero, spatialIterDeriv_zero,
      packPhase_castAdd, packPhase_natAdd] at h0 h1
    exact ⟨sub_eq_zero.mp h0, by linarith⟩
  · fin_cases i <;> dsimp <;> [rw [ln1Constraints_zero_def]; rw [ln1Constraints_one_def]] <;>
      simp only [linearMomentumConstraint_def, spatialJetPair_fst, spatialJet_apply,
        Fin.val_zero, spatialIterDeriv_zero, packPhase_castAdd, packPhase_natAdd] <;>
      linarith [(h x).1, (h x).2]

/-- Canonical Legendre Hamiltonian density `ℋ_L` of the LN1 system (line 442). -/
def ln1BaseHamDensity (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) : ℝ :=
  -(p.1 0 1 ^ 2) - p.1 1 1 ^ 2 + p.1 0 0 ^ 3 * p.2 0 0 + p.1 0 0 ^ 2 * p.1 1 0 * p.2 1 0 +
    p.1 0 0 * p.1 1 0 ^ 2 * p.2 0 0 + p.1 1 0 ^ 3 * p.2 1 0
theorem ln1BaseHamDensity_def (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    ln1BaseHamDensity p = -(p.1 0 1 ^ 2) - p.1 1 1 ^ 2 + p.1 0 0 ^ 3 * p.2 0 0 +
      p.1 0 0 ^ 2 * p.1 1 0 * p.2 1 0 + p.1 0 0 * p.1 1 0 ^ 2 * p.2 0 0 +
      p.1 1 0 ^ 3 * p.2 1 0 := (rfl)

/-- On the primary constraint surface, `legendreHamStd ln1RealLag` equals `ln1BaseHamDensity`. -/
theorem legendreHamStd_ln1RealLag_eq {φ π φ_t : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface ln1Constraints φ π) (x : ℝ) :
    legendreHamStd ln1RealLag φ π φ_t x =
      ln1BaseHamDensity (spatialJetPair (2 + 2) 1 (packPhase φ π) x) := by
  have hs := (onConstraintSurface_ln1Constraints_iff φ π).mp hc x
  rw [legendreHamStd_def, ln1BaseHamDensity_def, ln1RealLag_def, Fin.sum_univ_two]
  simp only [spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero,
    spatialIterDeriv_zero, sid_pack0, sid_pack1, hs.1, hs.2]; ring

/-- On the primary constraint surface, the spatial integral of `legendreHamSym ln1RealLag` equals
the spatial integral of `ln1BaseHamDensity`. -/
theorem legendreHamSym_ln1RealLag_eq {φ π φ_t : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface ln1Constraints φ π)
    (hπ : ∀ α : Fin 2, Integrable (fun x : ℝ ↦ π x α * φ_t x α))
    (hL : Integrable (fun x : ℝ ↦
      ln1RealLag ((φ_t x, spatialJet 2 1 φ x), (φ_t (-x), spatialJet 2 1 φ (-x))))) :
    ∫ x : ℝ, legendreHamSym ln1RealLag φ π φ_t x =
      ∫ x : ℝ, ln1BaseHamDensity (spatialJetPair (2 + 2) 1 (packPhase φ π) x) := by
  rw [integral_legendreHamSym_eq_std ln1RealLag φ π φ_t hπ hL]
  exact integral_congr_ae (.of_forall fun x ↦ legendreHamStd_ln1RealLag_eq hc x)

/-- Total Hamiltonian density `ℋ_LN1` with multipliers (Eq. (70), lines 441–444). -/
def ln1TotalHamWithMultipliers (lam1 lam2 : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) : ℝ :=
  ln1BaseHamDensity p + smearConstraintDensity lam1 (ln1Constraints 0) x p +
    smearConstraintDensity lam2 (ln1Constraints 1) x p
theorem ln1TotalHamWithMultipliers_def (lam1 lam2 : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    ln1TotalHamWithMultipliers lam1 lam2 x p = ln1BaseHamDensity p +
      smearConstraintDensity lam1 (ln1Constraints 0) x p +
      smearConstraintDensity lam2 (ln1Constraints 1) x p := (rfl)

/-- Consistency-determined Lagrange multiplier `λ₁` (line 452). -/
def ln1Lambda1 (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  spatialIterDeriv 2 φ 1 x + (1 / 2 : ℝ) * φ x 0 ^ 2 * φ (-x) 1 + φ x 0 * φ x 1 * φ (-x) 0 +
    (3 / 2 : ℝ) * φ x 1 ^ 2 * φ (-x) 1 + (1 / 2 : ℝ) * φ (-x) 0 ^ 2 * φ (-x) 1 +
    (1 / 2 : ℝ) * φ (-x) 1 ^ 3
theorem ln1Lambda1_def (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ln1Lambda1 φ x =
    spatialIterDeriv 2 φ 1 x + (1 / 2 : ℝ) * φ x 0 ^ 2 * φ (-x) 1 + φ x 0 * φ x 1 * φ (-x) 0 +
      (3 / 2 : ℝ) * φ x 1 ^ 2 * φ (-x) 1 + (1 / 2 : ℝ) * φ (-x) 0 ^ 2 * φ (-x) 1 +
      (1 / 2 : ℝ) * φ (-x) 1 ^ 3 := (rfl)

/-- Consistency-determined Lagrange multiplier `λ₂` (line 453). -/
def ln1Lambda2 (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  -spatialIterDeriv 2 φ 0 x - (3 / 2 : ℝ) * φ x 0 ^ 2 * φ (-x) 0 - φ x 0 * φ x 1 * φ (-x) 1 -
    (1 / 2 : ℝ) * φ x 1 ^ 2 * φ (-x) 0 - (1 / 2 : ℝ) * φ (-x) 0 ^ 3 -
    (1 / 2 : ℝ) * φ (-x) 0 * φ (-x) 1 ^ 2
theorem ln1Lambda2_def (φ : ℝ → Fin 2 → ℝ) (x : ℝ) : ln1Lambda2 φ x =
    -spatialIterDeriv 2 φ 0 x - (3 / 2 : ℝ) * φ x 0 ^ 2 * φ (-x) 0 - φ x 0 * φ x 1 * φ (-x) 1 -
      (1 / 2 : ℝ) * φ x 1 ^ 2 * φ (-x) 0 - (1 / 2 : ℝ) * φ (-x) 0 ^ 3 -
      (1 / 2 : ℝ) * φ (-x) 0 * φ (-x) 1 ^ 2 := (rfl)

private lemma diff_ln1BaseHam : Differentiable ℝ ln1BaseHamDensity := fun p ↦ by
  change DifferentiableAt ℝ (fun q ↦ ln1BaseHamDensity q) p; simp_rw [ln1BaseHamDensity_def]
  fun_prop

private lemma fderiv_ln1BaseHam (p v : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    fderiv ℝ ln1BaseHamDensity p v = -(2 * p.1 0 1 * v.1 0 1) - 2 * p.1 1 1 * v.1 1 1 +
      (2 * p.1 0 0 * v.1 0 0 + 2 * p.1 1 0 * v.1 1 0) *
        (p.1 0 0 * p.2 0 0 + p.1 1 0 * p.2 1 0) + (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) *
        (v.1 0 0 * p.2 0 0 + p.1 0 0 * v.2 0 0 + v.1 1 0 * p.2 1 0 + p.1 1 0 * v.2 1 0) := by
  let a := hd_aff (p.1 0 0) (v.1 0 0); let b := hd_aff (p.1 1 0) (v.1 1 0)
  let c := hd_aff (p.2 0 0) (v.2 0 0); let d := hd_aff (p.2 1 0) (v.2 1 0)
  have h1 := ((hd_sq (p.1 0 1) (v.1 0 1)).fun_neg).fun_sub (hd_sq (p.1 1 1) (v.1 1 1))
  have h2 := ((hd_sq (p.1 0 0) (v.1 0 0)).fun_add (hd_sq (p.1 1 0) (v.1 1 0))).fun_mul
    ((a.fun_mul c).fun_add (b.fun_mul d))
  exact fderiv_of_line diff_ln1BaseHam p v (h1.fun_add h2) (fun s ↦ by
    simp only [ln1BaseHamDensity_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) (by ring)

private lemma deriv_neg2_sid {N : ℕ} {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ 2 φ) (α : Fin N)
    (x : ℝ) : deriv (fun y ↦ -(2 * spatialIterDeriv 1 φ α y)) x =
      -2 * spatialIterDeriv 2 φ α x := by
  rw [show (fun y ↦ -(2 * spatialIterDeriv 1 φ α y)) = -(fun y ↦ 2 * spatialIterDeriv 1 φ α y)
    from rfl, deriv.neg, deriv_const_mul _ (diffAt_sid1 φ hφ α x), ← spatialIterDeriv_succ]; ring

private lemma gfd_ln1BaseHam {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ)
    (x : ℝ) : (∀ β : Fin 2, genFuncDeriv ln1BaseHamDensity (packPhase φ π) x (Fin.natAdd 2 β) = 0)
    ∧ genFuncDeriv ln1BaseHamDensity (packPhase φ π) x 0 = -2 * ln1Lambda2 φ x ∧
    genFuncDeriv ln1BaseHamDensity (packPhase φ π) x 1 = 2 * ln1Lambda1 φ x := by
  refine ⟨fun β ↦ ?_, ?_, ?_⟩
  · have hl : ∀ p k, spatialPartialLoc ln1BaseHamDensity p (Fin.natAdd 2 β) k = 0 := fun p k ↦ by
      rw [spatialPartialLoc_def, fderiv_ln1BaseHam]; fin_cases β <;> simp
    have hr : ∀ p k, spatialPartialRefl ln1BaseHamDensity p (Fin.natAdd 2 β) k = 0 := fun p k ↦ by
      rw [spatialPartialRefl_def, fderiv_ln1BaseHam]; fin_cases β <;> simp
    simp only [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def, hl, hr,
      iterDeriv_zero_fun, mul_zero, Finset.sum_const_zero, add_zero]
  all_goals
  · rw [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, spatialPartialLoc_def, spatialPartialRefl_def,
      fderiv_ln1BaseHam, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, sid_pack0,
      sid_pack1, spatialIterDeriv_zero, Pi.zero_apply, Pi.single_apply, ne_01_4, ne_10_4, ne_01_j,
      ne_10_j, ↓reduceIte, mul_zero, zero_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add,
      neg_zero]
    first | rw [deriv_neg2_sid hφ 0 x, ln1Lambda2_def] |
      rw [deriv_neg2_sid hφ 1 x, ln1Lambda1_def]
    simp; ring

private def ln1ConstraintCLM (lam1 lam2 : ℝ → ℝ) (y : ℝ) :
    (SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) →L[ℝ] ℝ where
  toFun p := lam1 y * (p.1 2 0 - p.1 1 0) + lam2 y * (p.1 3 0 + p.1 0 0)
  map_add' _ _ := by simp only [Prod.fst_add, Pi.add_apply]; ring
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := by fun_prop

private lemma fderiv_ln1Total (lam1 lam2 : ℝ → ℝ) (y : ℝ)
    (p v : SpatialJet (2 + 2) 1 × SpatialJet (2 + 2) 1) :
    fderiv ℝ (ln1TotalHamWithMultipliers lam1 lam2 y) p v = fderiv ℝ ln1BaseHamDensity p v +
      (lam1 y * (v.1 2 0 - v.1 1 0) + lam2 y * (v.1 3 0 + v.1 0 0)) := by
  have heq : ln1TotalHamWithMultipliers lam1 lam2 y =
      ln1BaseHamDensity + ln1ConstraintCLM lam1 lam2 y := by
    ext q; have h0 : (Fin.castAdd 2 0 : Fin (2 + 2)) = 0 := by decide
    have h1 : (Fin.castAdd 2 1 : Fin (2 + 2)) = 1 := by decide
    have h2 : (Fin.natAdd 2 0 : Fin (2 + 2)) = 2 := by decide
    have h3 : (Fin.natAdd 2 1 : Fin (2 + 2)) = 3 := by decide
    simp only [ln1TotalHamWithMultipliers_def, smearConstraintDensity_def,
      ln1Constraints_zero_def, ln1Constraints_one_def, linearMomentumConstraint_def,
      h0, h1, h2, h3, Pi.add_apply, ln1ConstraintCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]; ring
  rw [heq, fderiv_add (diff_ln1BaseHam p) ((ln1ConstraintCLM lam1 lam2 y).differentiable p),
    (ln1ConstraintCLM lam1 lam2 y).hasFDerivAt.fderiv]; rfl

private lemma gfd_ln1Total (lam1 lam2 : ℝ → ℝ) {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    (∀ β : Fin 2, genFuncDerivPiNonAut (ln1TotalHamWithMultipliers lam1 lam2) φ π x β =
      if β = 0 then lam1 x else lam2 x) ∧
    (∀ β : Fin 2, genFuncDerivPhiNonAut (ln1TotalHamWithMultipliers lam1 lam2) φ π x β =
      if β = 0 then -2 * ln1Lambda2 φ x + lam2 x else 2 * ln1Lambda1 φ x - lam1 x) := by
  have hgen : ∀ γ : Fin 4,
      genFuncDerivNonAut (ln1TotalHamWithMultipliers lam1 lam2) (packPhase φ π) x γ =
        genFuncDeriv ln1BaseHamDensity (packPhase φ π) x γ + (if γ = 0 then lam2 x else
          if γ = 1 then -lam1 x else if γ = 2 then lam1 x else lam2 x) := fun γ ↦ by
    have h1 : ∀ y p, spatialPartialLoc (ln1TotalHamWithMultipliers lam1 lam2 y) p γ 1 =
        spatialPartialLoc ln1BaseHamDensity p γ 1 := fun y p ↦ by
      rw [spatialPartialLoc_def, fderiv_ln1Total, spatialPartialLoc_def]; fin_cases γ <;> simp
    have hr : ∀ y p k, spatialPartialRefl (ln1TotalHamWithMultipliers lam1 lam2 y) p γ k =
        spatialPartialRefl ln1BaseHamDensity p γ k := fun y p k ↦ by
      rw [spatialPartialRefl_def, fderiv_ln1Total, spatialPartialRefl_def]; simp
    have h0 : ∀ y p, spatialPartialLoc (ln1TotalHamWithMultipliers lam1 lam2 y) p γ 0 =
        spatialPartialLoc ln1BaseHamDensity p γ 0 + (if γ = 0 then lam2 y else
          if γ = 1 then -lam1 y else if γ = 2 then lam1 y else lam2 y) := fun y p ↦ by
      rw [spatialPartialLoc_def, fderiv_ln1Total, spatialPartialLoc_def]; fin_cases γ <;> simp
    rw [genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def, genFuncDerivNonAutReflected_def,
      genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, h0, h1, hr]; ring
  refine ⟨fun β ↦ ?_, fun β ↦ ?_⟩
  · rw [genFuncDerivPiNonAut_def, hgen, (gfd_ln1BaseHam hφ π x).1 β]; fin_cases β <;> simp
  · rw [genFuncDerivPhiNonAut_def, hgen]
    fin_cases β <;> [simp [(gfd_ln1BaseHam hφ π x).2.1];
      (simp [(gfd_ln1BaseHam hφ π x).2.2]; ring)]

private lemma continuous_ln1Lambdas {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (ln1Lambda1 φ) ∧ Continuous (ln1Lambda2 φ) := by
  have hc := fun α ↦ ((contDiff_pi.mp hφ) α).continuous
  have hd := fun α ↦ ((contDiff_pi.mp hφ) α).continuous_iteratedDeriv (m := 2) le_rfl
  refine ⟨?_, ?_⟩
  · rw [show ln1Lambda1 φ = _ from funext (ln1Lambda1_def φ)]; simp_rw [spatialIterDeriv_def]
    fun_prop
  · rw [show ln1Lambda2 φ = _ from funext (ln1Lambda2_def φ)]; simp_rw [spatialIterDeriv_def]
    fun_prop

private lemma continuous_ln1Total_derivs (lam1 lam2 : ℝ → ℝ) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hl1 : Continuous lam1) (hl2 : Continuous lam2) (π : ℝ → Fin 2 → ℝ)
    (β : Fin 2) :
    Continuous (fun x ↦ genFuncDerivPhiNonAut (ln1TotalHamWithMultipliers lam1 lam2) φ π x β) ∧
    Continuous (fun x ↦ genFuncDerivPiNonAut (ln1TotalHamWithMultipliers lam1 lam2) φ π x β) := by
  have hl := continuous_ln1Lambdas hφ
  simp_rw [fun x ↦ (gfd_ln1Total lam1 lam2 hφ π x).2 β,
    fun x ↦ (gfd_ln1Total lam1 lam2 hφ π x).1 β]
  fin_cases β <;> dsimp <;>
    [exact ⟨(continuous_const.mul hl.2).add hl2, hl1⟩;
     exact ⟨(continuous_const.mul hl.1).sub hl1, hl2⟩]

private lemma db_ln1_aux (lam1 lam2 η : ℝ → ℝ) (i : Fin 2) (L : (Fin 2 → ℝ) →L[ℝ] ℝ)
    {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) (hlam1 : Continuous lam1) (hlam2 : Continuous lam2)
    (hηc : Continuous η) (hηs : HasCompactSupport η) (π : ℝ → Fin 2 → ℝ) :
    genPoissonBracketNonAut (n := 1)
        (smearConstraintDensity η (linearMomentumConstraint i (fun _ ψ _ ↦ L ψ)))
        (ln1TotalHamWithMultipliers lam1 lam2) φ π =
      ∫ x : ℝ, η x * (-(if i = 0 then -2 * ln1Lambda2 φ x + lam2 x else
        2 * ln1Lambda1 φ x - lam1 x) - (L (Pi.single 0 1) * lam1 x +
        L (Pi.single 1 1) * lam2 x)) := by
  let L' : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.fst ℝ _ _)
  have hfd : ∀ p, fderiv ℝ (Function.uncurry (fun ψ (_ : Fin 2 → ℝ) ↦ L ψ)) p = L' :=
    fun p ↦ L'.hasFDerivAt.fderiv
  rw [genPoissonBracketNonAut_smear_linearMomentumConstraint 1 i (fun _ ψ _ ↦ L ψ) η _ φ π
    hηc hηs (fun _ ↦ L'.differentiableAt) (fun _ ↦ by simp_rw [hfd]; exact ⟨continuous_const,
      continuous_const⟩) (continuous_ln1Total_derivs lam1 lam2 hφ hlam1 hlam2 π)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp_rw [Fin.sum_univ_two, hfd, (gfd_ln1Total lam1 lam2 hφ π x).2,
    (gfd_ln1Total lam1 lam2 hφ π x).1]
  fin_cases i <;> simp [L']

/-- Dirac–Bergmann consistency bracket for `c₁`: `{∫ η c₁, H_LN1} = 2 ∫ η (λ₂^* - λ₂)`. -/
theorem diracBergmann_ln1_c1 (lam1 lam2 η : ℝ → ℝ) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hlam1 : Continuous lam1) (hlam2 : Continuous lam2)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) (π : ℝ → Fin 2 → ℝ) :
    genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (ln1Constraints 0))
        (ln1TotalHamWithMultipliers lam1 lam2) φ π =
      2 * ∫ x : ℝ, η x * (ln1Lambda2 φ x - lam2 x) := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  rw [ln1Constraints_zero_def, show (fun (_ : ℝ) (ψ _ : Fin 2 → ℝ) ↦ ψ 1) = fun _ ψ _ ↦ L ψ from
    rfl, db_ln1_aux lam1 lam2 η 0 L hφ hlam1 hlam2 hη_cont hη_supp π, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); simp [L]; ring

/-- Dirac–Bergmann consistency bracket for `c₂`: `{∫ η c₂, H_LN1} = 2 ∫ η (λ₁ - λ₁^*)`. -/
theorem diracBergmann_ln1_c2 (lam1 lam2 η : ℝ → ℝ) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hlam1 : Continuous lam1) (hlam2 : Continuous lam2)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) (π : ℝ → Fin 2 → ℝ) :
    genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (ln1Constraints 1))
        (ln1TotalHamWithMultipliers lam1 lam2) φ π =
      2 * ∫ x : ℝ, η x * (lam1 x - ln1Lambda1 φ x) := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
  rw [ln1Constraints_one_def, show (fun (_ : ℝ) (ψ _ : Fin 2 → ℝ) ↦ -ψ 0) = fun _ ψ _ ↦ L ψ from
    rfl, db_ln1_aux lam1 lam2 η 1 L hφ hlam1 hlam2 hη_cont hη_supp π, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); simp [L]; ring

/-- Dirac–Bergmann consistency holds for all smooth compactly supported test weights `η` if and
only if `(lam1, lam2) = (ln1Lambda1 φ, ln1Lambda2 φ)` (lines 446–454). -/
theorem diracBergmann_ln1_multipliers_iff {lam1 lam2 : ℝ → ℝ} {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hlam1 : Continuous lam1) (hlam2 : Continuous lam2)
    (π : ℝ → Fin 2 → ℝ) :
    ((∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (ln1Constraints 0))
          (ln1TotalHamWithMultipliers lam1 lam2) φ π = 0) ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        genPoissonBracketNonAut (n := 1) (smearConstraintDensity η (ln1Constraints 1))
          (ln1TotalHamWithMultipliers lam1 lam2) φ π = 0)) ↔
      lam1 = ln1Lambda1 φ ∧ lam2 = ln1Lambda2 φ := by
  have hl := continuous_ln1Lambdas hφ; refine ⟨fun ⟨hc1, hc2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h2 := eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero (hl.2.sub hlam2)
      fun η hη hs ↦ by
        have h := hc1 η hη hs
        rw [diracBergmann_ln1_c1 lam1 lam2 η hφ hlam1 hlam2 hη.continuous hs π] at h
        simp_rw [Pi.sub_apply, mul_comm _ (η _)]; linarith
    have h1 := eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero (hlam1.sub hl.1)
      fun η hη hs ↦ by
        have h := hc2 η hη hs
        rw [diracBergmann_ln1_c2 lam1 lam2 η hφ hlam1 hlam2 hη.continuous hs π] at h
        simp_rw [Pi.sub_apply, mul_comm _ (η _)]; linarith
    exact ⟨funext fun x ↦ sub_eq_zero.mp (h1 x), funext fun x ↦ (sub_eq_zero.mp (h2 x)).symm⟩
  · subst h1; subst h2
    exact ⟨fun η hη hs ↦ by rw [diracBergmann_ln1_c1 _ _ η hφ hl.1 hl.2 hη.continuous hs π]; simp,
      fun η hη hs ↦ by rw [diracBergmann_ln1_c2 _ _ η hφ hl.1 hl.2 hη.continuous hs π]; simp⟩

/-- Total Hamiltonian density `ℋ_LN1` after substituting multipliers and integrating by parts
(lines 457–460). -/
def ln1HamWithMomenta (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) : ℝ :=
  -(1 / 2 : ℝ) * p.1 0 0 ^ 3 * p.2 0 0 - (1 / 2 : ℝ) * p.1 0 0 ^ 2 * p.1 1 0 * p.2 1 0 -
    (1 / 2 : ℝ) * p.1 0 0 * p.1 1 0 ^ 2 * p.2 0 0 - (1 / 2 : ℝ) * p.1 1 0 ^ 3 * p.2 1 0 -
    (1 / 2 : ℝ) * p.1 0 0 * p.2 0 0 ^ 3 - (1 / 2 : ℝ) * p.2 0 0 ^ 2 * p.1 1 0 * p.2 1 0 -
    (1 / 2 : ℝ) * p.1 0 0 * p.2 0 0 * p.2 1 0 ^ 2 - (1 / 2 : ℝ) * p.1 1 0 * p.2 1 0 ^ 3 +
    p.1 2 0 * (p.1 1 2 + (1 / 2 : ℝ) * p.1 0 0 ^ 2 * p.2 1 0 + p.1 0 0 * p.1 1 0 * p.2 0 0 +
      (3 / 2 : ℝ) * p.1 1 0 ^ 2 * p.2 1 0 + (1 / 2 : ℝ) * p.2 0 0 ^ 2 * p.2 1 0 +
      (1 / 2 : ℝ) * p.2 1 0 ^ 3) -
    p.1 3 0 * (p.1 0 2 + (3 / 2 : ℝ) * p.1 0 0 ^ 2 * p.2 0 0 + p.1 0 0 * p.1 1 0 * p.2 1 0 +
      (1 / 2 : ℝ) * p.1 1 0 ^ 2 * p.2 0 0 + (1 / 2 : ℝ) * p.2 0 0 ^ 3 +
      (1 / 2 : ℝ) * p.2 0 0 * p.2 1 0 ^ 2)
theorem ln1HamWithMomenta_def (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    ln1HamWithMomenta p = -(1 / 2 : ℝ) * p.1 0 0 ^ 3 * p.2 0 0 -
      (1 / 2 : ℝ) * p.1 0 0 ^ 2 * p.1 1 0 * p.2 1 0 -
      (1 / 2 : ℝ) * p.1 0 0 * p.1 1 0 ^ 2 * p.2 0 0 - (1 / 2 : ℝ) * p.1 1 0 ^ 3 * p.2 1 0 -
      (1 / 2 : ℝ) * p.1 0 0 * p.2 0 0 ^ 3 - (1 / 2 : ℝ) * p.2 0 0 ^ 2 * p.1 1 0 * p.2 1 0 -
      (1 / 2 : ℝ) * p.1 0 0 * p.2 0 0 * p.2 1 0 ^ 2 - (1 / 2 : ℝ) * p.1 1 0 * p.2 1 0 ^ 3 +
      p.1 2 0 * (p.1 1 2 + (1 / 2 : ℝ) * p.1 0 0 ^ 2 * p.2 1 0 + p.1 0 0 * p.1 1 0 * p.2 0 0 +
        (3 / 2 : ℝ) * p.1 1 0 ^ 2 * p.2 1 0 + (1 / 2 : ℝ) * p.2 0 0 ^ 2 * p.2 1 0 +
        (1 / 2 : ℝ) * p.2 1 0 ^ 3) -
      p.1 3 0 * (p.1 0 2 + (3 / 2 : ℝ) * p.1 0 0 ^ 2 * p.2 0 0 + p.1 0 0 * p.1 1 0 * p.2 1 0 +
        (1 / 2 : ℝ) * p.1 1 0 ^ 2 * p.2 0 0 + (1 / 2 : ℝ) * p.2 0 0 ^ 3 +
        (1 / 2 : ℝ) * p.2 0 0 * p.2 1 0 ^ 2) := (rfl)

/-- Exact total spatial derivative identity relating `ln1TotalHamWithMultipliers` and
`ln1HamWithMomenta` (lines 455–461). -/
theorem ln1TotalHamWithMultipliers_sub_ln1HamWithMomenta {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    ln1TotalHamWithMultipliers (ln1Lambda1 φ) (ln1Lambda2 φ) x
        (spatialJetPair (2 + 2) 1 (packPhase φ π) x) -
      ln1HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) x) =
      -deriv (fun y ↦ φ y 0 * deriv (fun z ↦ φ z 0) y +
        φ y 1 * deriv (fun z ↦ φ z 1) y) x := by
  have hd := fun α : Fin 2 ↦ (((contDiff_pi.mp hφ) α).of_le one_le_two).differentiable
    one_ne_zero x
  have hdd := fun α : Fin 2 ↦ by simpa only [spatialIterDeriv_one] using diffAt_sid1 φ hφ α x
  have hs : ∀ α : Fin 2, deriv (deriv (fun z ↦ φ z α)) x =
      iteratedDeriv 2 (fun z ↦ φ z α) x := fun α ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [(((hd 0).hasDerivAt.fun_mul (hdd 0).hasDerivAt).fun_add
      ((hd 1).hasDerivAt.fun_mul (hdd 1).hasDerivAt)).deriv, hs 0, hs 1,
    ln1TotalHamWithMultipliers_def, ln1BaseHamDensity_def, ln1HamWithMomenta_def,
    smearConstraintDensity_def, smearConstraintDensity_def, ln1Constraints_zero_def,
    ln1Constraints_one_def, linearMomentumConstraint_def, linearMomentumConstraint_def,
    ln1Lambda1_def, ln1Lambda2_def]
  simp only [spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, sid_pack0, sid_pack1, sid_pack2, sid_pack3, spatialIterDeriv_zero,
    spatialIterDeriv_one, packPhase_castAdd, packPhase_natAdd]
  simp only [spatialIterDeriv_def]; ring

/-! ### 5. Hamilton Equations, Reduced Hamiltonians, and Soliton Witness -/

private lemma fderiv_ln1H (p v : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2) :
    fderiv ℝ ln1HamWithMomenta p v = -(1 / 2 : ℝ) * ((2 * p.1 0 0 * v.1 0 0 +
      2 * p.1 1 0 * v.1 1 0 + 2 * p.2 0 0 * v.2 0 0 + 2 * p.2 1 0 * v.2 1 0) *
      (p.1 0 0 * p.2 0 0 + p.1 1 0 * p.2 1 0) + (p.1 0 0 ^ 2 + p.1 1 0 ^ 2 + p.2 0 0 ^ 2 +
      p.2 1 0 ^ 2) * (v.1 0 0 * p.2 0 0 + p.1 0 0 * v.2 0 0 + v.1 1 0 * p.2 1 0 +
      p.1 1 0 * v.2 1 0)) + (v.1 2 0 * (p.1 1 2 + (1 / 2 : ℝ) * (p.1 0 0 ^ 2 + 3 * p.1 1 0 ^ 2 +
      p.2 0 0 ^ 2 + p.2 1 0 ^ 2) * p.2 1 0 + p.1 0 0 * p.1 1 0 * p.2 0 0) + p.1 2 0 * (v.1 1 2 +
      (p.1 0 0 * v.1 0 0 + 3 * p.1 1 0 * v.1 1 0 + p.2 0 0 * v.2 0 0 + p.2 1 0 * v.2 1 0) *
      p.2 1 0 + (1 / 2 : ℝ) * (p.1 0 0 ^ 2 + 3 * p.1 1 0 ^ 2 + p.2 0 0 ^ 2 + p.2 1 0 ^ 2) *
      v.2 1 0 + v.1 0 0 * p.1 1 0 * p.2 0 0 + p.1 0 0 * v.1 1 0 * p.2 0 0 +
      p.1 0 0 * p.1 1 0 * v.2 0 0)) - (v.1 3 0 * (p.1 0 2 + (1 / 2 : ℝ) * (3 * p.1 0 0 ^ 2 +
      p.1 1 0 ^ 2 + p.2 0 0 ^ 2 + p.2 1 0 ^ 2) * p.2 0 0 + p.1 0 0 * p.1 1 0 * p.2 1 0) +
      p.1 3 0 * (v.1 0 2 + (3 * p.1 0 0 * v.1 0 0 + p.1 1 0 * v.1 1 0 + p.2 0 0 * v.2 0 0 +
      p.2 1 0 * v.2 1 0) * p.2 0 0 + (1 / 2 : ℝ) * (3 * p.1 0 0 ^ 2 + p.1 1 0 ^ 2 +
      p.2 0 0 ^ 2 + p.2 1 0 ^ 2) * v.2 0 0 + v.1 0 0 * p.1 1 0 * p.2 1 0 +
      p.1 0 0 * v.1 1 0 * p.2 1 0 + p.1 0 0 * p.1 1 0 * v.2 1 0)) := by
  have hd : Differentiable ℝ ln1HamWithMomenta := fun q ↦ by
    change DifferentiableAt ℝ (fun r ↦ ln1HamWithMomenta r) q; simp_rw [ln1HamWithMomenta_def]
    fun_prop
  let a := hd_aff (p.1 0 0) (v.1 0 0); let b := hd_aff (p.1 1 0) (v.1 1 0)
  let c := hd_aff (p.2 0 0) (v.2 0 0); let d := hd_aff (p.2 1 0) (v.2 1 0)
  let a₂ := hd_sq (p.1 0 0) (v.1 0 0); let b₂ := hd_sq (p.1 1 0) (v.1 1 0)
  let c₂ := hd_sq (p.2 0 0) (v.2 0 0); let d₂ := hd_sq (p.2 1 0) (v.2 1 0)
  have hq := (((a₂.fun_add b₂).fun_add c₂).fun_add d₂).fun_mul ((a.fun_mul c).fun_add
    (b.fun_mul d))
  have hl1 := (hd_aff (p.1 2 0) (v.1 2 0)).fun_mul (((hd_aff (p.1 1 2) (v.1 1 2)).fun_add
    (((((a₂.fun_add (b₂.const_mul 3)).fun_add c₂).fun_add d₂).const_mul (1 / 2)).fun_mul
      d)).fun_add ((a.fun_mul b).fun_mul c))
  have hl2 := (hd_aff (p.1 3 0) (v.1 3 0)).fun_mul (((hd_aff (p.1 0 2) (v.1 0 2)).fun_add
    ((((((a₂.const_mul 3).fun_add b₂).fun_add c₂).fun_add d₂).const_mul (1 / 2)).fun_mul
      c)).fun_add ((a.fun_mul b).fun_mul d))
  exact fderiv_of_line hd p v (((hq.const_mul (-(1 / 2 : ℝ))).fun_add hl1).fun_sub hl2)
    (fun s ↦ by simp only [ln1HamWithMomenta_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) (by ring)

private lemma partialLoc_ln1H_zero (p : SpatialJet (2 + 2) 2 × SpatialJet (2 + 2) 2)
    (β : Fin 2) :
    (∀ k : Fin 3, k ≠ 0 → spatialPartialLoc ln1HamWithMomenta p (Fin.natAdd 2 β) k = 0) ∧
    (∀ k : Fin 3, spatialPartialRefl ln1HamWithMomenta p (Fin.natAdd 2 β) k = 0) ∧
    (spatialPartialLoc ln1HamWithMomenta p (Fin.castAdd 2 β) 1 = 0) ∧
    (∀ k : Fin 3, k ≠ 0 → spatialPartialRefl ln1HamWithMomenta p (Fin.castAdd 2 β) k = 0) := by
  refine ⟨fun k hk ↦ ?_, fun k ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [spatialPartialLoc_def, fderiv_ln1H]; fin_cases β <;> fin_cases k <;> simp_all
  · rw [spatialPartialRefl_def, fderiv_ln1H]; fin_cases β <;> fin_cases k <;> simp
  · rw [spatialPartialLoc_def, fderiv_ln1H]; fin_cases β <;> simp
  · rw [spatialPartialRefl_def, fderiv_ln1H]; fin_cases β <;> fin_cases k <;> simp_all

private lemma genFuncDerivPi_ln1H (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) (β : Fin 2) :
    genFuncDerivPi ln1HamWithMomenta φ π x β =
      if β = 0 then ln1Lambda1 φ x else ln1Lambda2 φ x := by
  rw [genFuncDerivPi_def, genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, iteratedDeriv_zero,
    (partialLoc_ln1H_zero _ β).1 1 (by decide), (partialLoc_ln1H_zero _ β).1 2 (by decide),
    (partialLoc_ln1H_zero _ β).2.1, iterDeriv_zero_fun, mul_zero, add_zero,
    spatialPartialLoc_def, fderiv_ln1H]
  fin_cases β <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, sid_pack0, sid_pack1,
    ln1Lambda1_def, ln1Lambda2_def] <;> ring

/-- First momentum Hamilton equation right-hand side `δH/δπ_φ = ln1Lambda1`. -/
@[simp] theorem genFuncDerivPi_ln1HamWithMomenta_zero (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPi ln1HamWithMomenta φ π x 0 = ln1Lambda1 φ x := by
  simpa using genFuncDerivPi_ln1H φ π x 0
/-- Second momentum Hamilton equation right-hand side `δH/δπ_ψ = ln1Lambda2`. -/
@[simp] theorem genFuncDerivPi_ln1HamWithMomenta_one (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    genFuncDerivPi ln1HamWithMomenta φ π x 1 = ln1Lambda2 φ x := by
  simpa using genFuncDerivPi_ln1H φ π x 1

private lemma neg_gfdPhi_ln1H_eval (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) (β : Fin 2) :
    -genFuncDerivPhi ln1HamWithMomenta φ π x β =
      -(spatialPartialLoc ln1HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) x)
          (Fin.castAdd 2 β) 0 +
        iteratedDeriv 2 (fun y ↦ spatialPartialLoc ln1HamWithMomenta
          (spatialJetPair (2 + 2) 2 (packPhase φ π) y) (Fin.castAdd 2 β) 2) x +
        spatialPartialRefl ln1HamWithMomenta
          (spatialJetPair (2 + 2) 2 (packPhase φ π) (-x)) (Fin.castAdd 2 β) 0) := by
  rw [genFuncDerivPhi_def, genFuncDeriv_def, genFuncDerivLocal_def,
    genFuncDerivReflected_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, iteratedDeriv_zero,
    (partialLoc_ln1H_zero _ β).2.2.1, (partialLoc_ln1H_zero _ β).2.2.2 1 (by decide),
    (partialLoc_ln1H_zero _ β).2.2.2 2 (by decide), iterDeriv_zero_fun, mul_zero,
    add_zero]

/-- Explicit formula for `-δH/δφ(x)` of `ln1HamWithMomenta`. -/
theorem neg_genFuncDerivPhi_ln1HamWithMomenta_zero (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    -genFuncDerivPhi ln1HamWithMomenta φ π x 0 =
      spatialIterDeriv 2 π 1 x + φ (-x) 0 ^ 3 + φ (-x) 0 * φ (-x) 1 ^ 2 +
        3 * φ x 0 ^ 2 * φ (-x) 0 + 2 * φ x 0 * φ x 1 * φ (-x) 1 + φ x 1 ^ 2 * φ (-x) 0 -
        π x 0 * (φ x 0 * φ (-x) 1 + φ x 1 * φ (-x) 0) +
        π x 1 * (3 * φ x 0 * φ (-x) 0 + φ x 1 * φ (-x) 1) -
        π (-x) 0 * (φ (-x) 0 * φ (-x) 1 + φ x 0 * φ x 1) +
        π (-x) 1 * ((3 / 2 : ℝ) * φ (-x) 0 ^ 2 + (1 / 2 : ℝ) * φ (-x) 1 ^ 2 +
          (3 / 2 : ℝ) * φ x 0 ^ 2 + (1 / 2 : ℝ) * φ x 1 ^ 2) := by
  rw [neg_gfdPhi_ln1H_eval]; simp only [spatialPartialLoc_def, spatialPartialRefl_def, fderiv_ln1H]
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, sid_pack0, sid_pack1, sid_pack2, sid_pack3,
    ← spatialIterDeriv_def]; ring

/-- Explicit formula for `-δH/δψ(x)` of `ln1HamWithMomenta`. -/
theorem neg_genFuncDerivPhi_ln1HamWithMomenta_one (φ π : ℝ → Fin 2 → ℝ) (x : ℝ) :
    -genFuncDerivPhi ln1HamWithMomenta φ π x 1 =
      -spatialIterDeriv 2 π 0 x + φ (-x) 0 ^ 2 * φ (-x) 1 + φ (-x) 1 ^ 3 +
        φ x 0 ^ 2 * φ (-x) 1 + 2 * φ x 0 * φ x 1 * φ (-x) 0 + 3 * φ x 1 ^ 2 * φ (-x) 1 -
        π x 0 * (φ x 0 * φ (-x) 0 + 3 * φ x 1 * φ (-x) 1) +
        π x 1 * (φ x 0 * φ (-x) 1 + φ x 1 * φ (-x) 0) -
        π (-x) 0 * ((1 / 2 : ℝ) * φ (-x) 0 ^ 2 + (3 / 2 : ℝ) * φ (-x) 1 ^ 2 +
          (1 / 2 : ℝ) * φ x 0 ^ 2 + (3 / 2 : ℝ) * φ x 1 ^ 2) +
        π (-x) 1 * (φ (-x) 0 * φ (-x) 1 + φ x 0 * φ x 1) := by
  rw [neg_gfdPhi_ln1H_eval]; simp only [spatialPartialLoc_def, spatialPartialRefl_def, fderiv_ln1H]
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, sid_pack0, sid_pack1, sid_pack2, sid_pack3,
    ← spatialIterDeriv_def]; ring

/-- On the primary constraint surface, `-δH/δφ = ln1Lambda2` and `-δH/δψ = -ln1Lambda1`. -/
theorem neg_genFuncDerivPhi_ln1HamWithMomenta_onConstraintSurface {φ π : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface ln1Constraints φ π) (x : ℝ) :
    -genFuncDerivPhi ln1HamWithMomenta φ π x 0 = ln1Lambda2 φ x ∧
      -genFuncDerivPhi ln1HamWithMomenta φ π x 1 = -ln1Lambda1 φ x := by
  have hs := (onConstraintSurface_ln1Constraints_iff φ π).mp hc
  have hd0 : spatialIterDeriv 2 π 0 x = spatialIterDeriv 2 φ 1 x := by
    simp only [spatialIterDeriv_def, show (fun y : ℝ ↦ π y 0) = fun y : ℝ ↦ φ y 1 from
      funext fun y ↦ (hs y).1]
  have hd1 : spatialIterDeriv 2 π 1 x = -spatialIterDeriv 2 φ 0 x := by
    simp only [spatialIterDeriv_def, show (fun y : ℝ ↦ π y 1) = fun y : ℝ ↦ -φ y 0 from
      funext fun y ↦ (hs y).2]; rw [iteratedDeriv_fun_neg]
  rw [neg_genFuncDerivPhi_ln1HamWithMomenta_zero, neg_genFuncDerivPhi_ln1HamWithMomenta_one,
    hd0, hd1, (hs x).1, (hs x).2, (hs (-x)).1, (hs (-x)).2, ln1Lambda1_def, ln1Lambda2_def]
  constructor <;> ring

/-- On the primary constraint surface, the Hamilton equations for `ln1HamWithMomenta` reproduce
Eqs. (63) and (64) (line 462). -/
theorem hamilton_eqs_ln1HamWithMomenta_iff (u π : ℝ → ℝ → Fin 2 → ℝ)
    (hc : ∀ s : ℝ, OnConstraintSurface ln1Constraints (fun y ↦ u y s) (fun y ↦ π y s))
    (x t : ℝ) :
    (timeDeriv u 0 x t = genFuncDerivPi ln1HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0 ∧
      timeDeriv u 1 x t = genFuncDerivPi ln1HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1 ∧
      timeDeriv π 0 x t = -genFuncDerivPhi ln1HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 0 ∧
      timeDeriv π 1 x t =
        -genFuncDerivPhi ln1HamWithMomenta (fun y ↦ u y t) (fun y ↦ π y t) x 1) ↔
      ln1Eom1 u x t = 0 ∧ ln1Eom2 u x t = 0 := by
  have hneg := neg_genFuncDerivPhi_ln1HamWithMomenta_onConstraintSurface (hc t) x
  have hpi0 : timeDeriv π 0 x t = timeDeriv u 1 x t := by
    rw [timeDeriv_def, show (fun s : ℝ ↦ π x s 0) = fun s : ℝ ↦ u x s 1 from funext fun s ↦
      ((onConstraintSurface_ln1Constraints_iff _ _).mp (hc s) x).1, ← timeDeriv_def]
  have hpi1 : timeDeriv π 1 x t = -timeDeriv u 0 x t := by
    rw [timeDeriv_def, show (fun s : ℝ ↦ π x s 1) = fun s : ℝ ↦ -u x s 0 from funext fun s ↦
      ((onConstraintSurface_ln1Constraints_iff _ _).mp (hc s) x).2,
      show (fun s ↦ -u x s 0) = -(fun s ↦ u x s 0) from rfl, deriv.neg, ← timeDeriv_def]
  rw [genFuncDerivPi_ln1HamWithMomenta_zero, genFuncDerivPi_ln1HamWithMomenta_one,
    hneg.1, hneg.2, hpi0, hpi1, ln1Lambda1_def, ln1Lambda2_def, ln1Eom1_def, ln1Eom2_def]
  simp only [spatialIterDeriv_def, ← spaceIterDeriv_def]
  constructor <;> [rintro ⟨hu0, hu1, _, _⟩; rintro ⟨he1, he2⟩] <;>
    first | exact ⟨by linarith, by linarith⟩ |
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Reduced real LN1 Hamiltonian density (Eq. (75), line 466). -/
def ln1ReducedHamReal (p : SpatialJet 2 1 × SpatialJet 2 1) : ℝ :=
  -(p.1 0 1 ^ 2) - p.1 1 1 ^ 2 +
    (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) * (p.1 0 0 * p.2 0 0 + p.1 1 0 * p.2 1 0)
theorem ln1ReducedHamReal_def (p : SpatialJet 2 1 × SpatialJet 2 1) : ln1ReducedHamReal p =
    -(p.1 0 1 ^ 2) - p.1 1 1 ^ 2 +
      (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) * (p.1 0 0 * p.2 0 0 + p.1 1 0 * p.2 1 0) := (rfl)

/-- Reduced complex LN1 Hamiltonian density (Eq. (76), lines 471–472). -/
def ln1ReducedHamComplex (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) : ℂ :=
  -((‖p.1 1‖ ^ 2 : ℝ) : ℂ) +
    (1 / 2 : ℂ) * ((‖p.1 0‖ ^ 2 : ℝ) : ℂ) * (p.1 0 * star (p.2 0) + star (p.1 0) * p.2 0)
theorem ln1ReducedHamComplex_def (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    ln1ReducedHamComplex p = -((‖p.1 1‖ ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) *
      ((‖p.1 0‖ ^ 2 : ℝ) : ℂ) * (p.1 0 * star (p.2 0) + star (p.1 0) * p.2 0) := (rfl)

/-- Algebraic equivalence of `ln1ReducedHamComplex` and `ln1ReducedHamReal` under real-pair
flattening (lines 466–473). -/
theorem ln1ReducedHamComplex_eq_ln1ReducedHamReal
    (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) : ln1ReducedHamComplex p =
    (ln1ReducedHamReal (fun α k ↦ if α = 0 then (p.1 k).re else (p.1 k).im,
      fun α k ↦ if α = 0 then (p.2 k).re else (p.2 k).im) : ℂ) := by
  rw [ln1ReducedHamComplex_def, ln1ReducedHamReal_def, norm_sq_re_im (p.1 1),
    norm_sq_re_im (p.1 0), show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ext_iff]
  exact ⟨by simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ↓reduceIte, ne_10_2, zero_mul, sub_zero, add_zero]; ring,
    by simp only [Complex.add_im, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
       ring⟩

/-- On the primary constraint surface, `ln1TotalHamWithMultipliers` simplifies to
`ln1ReducedHamReal` (Eq. (75), line 466). -/
theorem ln1TotalHamWithMultipliers_onConstraintSurface (lam1 lam2 : ℝ → ℝ) {φ π : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface ln1Constraints φ π) (x : ℝ) :
    ln1TotalHamWithMultipliers lam1 lam2 x (spatialJetPair (2 + 2) 1 (packPhase φ π) x) =
      ln1ReducedHamReal (spatialJetPair 2 1 φ x) := by
  rw [onConstraintSurface_def] at hc; have h0 := hc 0 x; have h1 := hc 1 x
  rw [ln1TotalHamWithMultipliers_def, smearConstraintDensity_def, smearConstraintDensity_def,
    h0, h1, ln1BaseHamDensity_def, ln1ReducedHamReal_def]
  simp only [spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, Fin.val_zero, Fin.val_one,
    spatialIterDeriv_zero, sid_pack0, sid_pack1]; ring

theorem contDiff_ln1ReducedHamReal : ContDiff ℝ ∞ ln1ReducedHamReal := by
  rw [show ln1ReducedHamReal = _ from funext ln1ReducedHamReal_def]; fun_prop

private lemma fderiv_ln1ReducedHam (p v : SpatialJet 2 1 × SpatialJet 2 1) :
    fderiv ℝ ln1ReducedHamReal p v = -(2 * p.1 0 1 * v.1 0 1) - 2 * p.1 1 1 * v.1 1 1 +
      (2 * p.1 0 0 * v.1 0 0 + 2 * p.1 1 0 * v.1 1 0) * (p.1 0 0 * p.2 0 0 + p.1 1 0 * p.2 1 0) +
      (p.1 0 0 ^ 2 + p.1 1 0 ^ 2) *
        (v.1 0 0 * p.2 0 0 + p.1 0 0 * v.2 0 0 + v.1 1 0 * p.2 1 0 + p.1 1 0 * v.2 1 0) := by
  let a := hd_aff (p.1 0 0) (v.1 0 0); let b := hd_aff (p.1 1 0) (v.1 1 0)
  let c := hd_aff (p.2 0 0) (v.2 0 0); let d := hd_aff (p.2 1 0) (v.2 1 0)
  have h1 := ((hd_sq (p.1 0 1) (v.1 0 1)).fun_neg).fun_sub (hd_sq (p.1 1 1) (v.1 1 1))
  have h2 := ((hd_sq (p.1 0 0) (v.1 0 0)).fun_add (hd_sq (p.1 1 0) (v.1 1 0))).fun_mul
    ((a.fun_mul c).fun_add (b.fun_mul d))
  exact fderiv_of_line (contDiff_ln1ReducedHamReal.differentiable (by simp)) p v (h1.fun_add h2)
    (fun s ↦ by simp only [ln1ReducedHamReal_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) (by ring)

theorem genFuncDeriv_ln1ReducedHamReal {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    genFuncDeriv ln1ReducedHamReal φ x 0 = -2 * ln1Lambda2 φ x ∧
      genFuncDeriv ln1ReducedHamReal φ x 1 = 2 * ln1Lambda1 φ x := by
  constructor <;>
  · rw [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, spatialPartialLoc_def, spatialPartialRefl_def,
      fderiv_ln1ReducedHam, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      spatialIterDeriv_zero, Pi.zero_apply, Pi.single_apply, ne_10_j, ne_01_j, ↓reduceIte,
      mul_zero, zero_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add, neg_zero, deriv_const]
    first | rw [deriv_neg2_sid hφ 0 x, ln1Lambda2_def] |
      rw [deriv_neg2_sid hφ 1 x, ln1Lambda1_def]
    ring

/-! ### Exact `sechSoliton` Non-Vacuity Witness -/

/-- Conjugate momentum field `(π_φ, π_ψ)` induced by `sechSolitonRealField` on the LN1
constraint surface. -/
def sechSolitonLN1Momentum (x t : ℝ) : Fin 2 → ℝ :=
  fun α ↦ genVelocityMomentum ln1RealLag sechSolitonRealField x t α
theorem sechSolitonLN1Momentum_def (x t : ℝ) : sechSolitonLN1Momentum x t =
    fun α ↦ genVelocityMomentum ln1RealLag sechSolitonRealField x t α := (rfl)

@[simp] theorem ln1ComplexPDE_sechSoliton (x t : ℝ) : ln1ComplexPDE sechSoliton x t = 0 :=
  sechSoliton_ln1_solution x t

theorem sechSolitonRealField_ln1_witness (x t : ℝ) :
    ln1Eom1 sechSolitonRealField x t = 0 ∧ ln1Eom2 sechSolitonRealField x t = 0 ∧
      generalizedEulerLagrange ln1RealLag sechSolitonRealField x t 0 = 0 ∧
      generalizedEulerLagrange ln1RealLag sechSolitonRealField x t 1 = 0 ∧
      OnConstraintSurface ln1Constraints (fun y ↦ sechSolitonRealField y t)
        (fun y ↦ sechSolitonLN1Momentum y t) := by
  have hcd : ContDiff ℝ 2 (Function.uncurry sechSolitonRealField) :=
    contDiff_sechSolitonRealField.of_le (WithTop.coe_le_coe.mpr le_top)
  have hqt : DifferentiableAt ℝ (fun s ↦ sechSoliton x s) t :=
    (hasDerivAt_t_sechSoliton x t).differentiableAt
  have hqx : ContDiff ℝ 2 (fun y ↦ sechSoliton y t) := by
    rw [show (fun y : ℝ ↦ sechSoliton y t) =
      fun y : ℝ ↦ (sech y : ℂ) * Complex.exp (-Complex.I * t) from
        funext fun y ↦ sechSoliton_def y t]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_sech).mul contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have heq : (fun y s ↦ complexFieldToRealPair (fun z ↦ sechSoliton z s) y) =
      sechSolitonRealField := by
    ext y s i; fin_cases i <;> [simp [sechSoliton_re]; simp [sechSoliton_im]]
  have heom := (ln1ComplexPDE_eq_zero_iff hqt hqx).mp (ln1ComplexPDE_sechSoliton x t)
  rw [heq] at heom; refine ⟨heom.1, heom.2, ?_, ?_, ?_⟩
  · rw [generalizedEulerLagrange_ln1RealLag_zero hcd, heom.2, neg_zero]
  · rw [generalizedEulerLagrange_ln1RealLag_one hcd, heom.1]
  · rw [onConstraintSurface_ln1Constraints_iff]; intro y; simp [sechSolitonLN1Momentum_def]

/-! ### 6. Integrated Hamiltonians, Wirtinger Hamilton Equation, and `sechSoliton` Witness -/

private def ln1CompS (φ : 𝓢(ℝ, Fin 2 → ℝ)) (α : Fin 2) : 𝓢(ℝ, ℝ) :=
  φ.postcompCLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) α)
private def ln1ReflS (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) f
private def ln1MulS (f g : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (⇑f) g

private lemma ln1CompS_apply (φ : 𝓢(ℝ, Fin 2 → ℝ)) (α : Fin 2) (x : ℝ) :
    ln1CompS φ α x = φ x α := rfl
private lemma ln1ReflS_apply (f : 𝓢(ℝ, ℝ)) (x : ℝ) : ln1ReflS f x = f (-x) := by
  simp only [ln1ReflS, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_neg, Pi.neg_apply, id_eq]
private lemma ln1MulS_apply (f g : 𝓢(ℝ, ℝ)) (x : ℝ) : ln1MulS f g x = f x * g x := by
  simp only [ln1MulS, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]

private lemma ln1_integrable_mul_deriv (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ f x * deriv g x) := by
  have heq : (fun x : ℝ ↦ f x * deriv g x) = ⇑f * ⇑(SchwartzMap.derivCLM ℝ ℝ g) := by
    ext x; simp [SchwartzMap.derivCLM_apply]
  rw [heq]
  exact (f.memLp 2).integrable_mul ((SchwartzMap.derivCLM ℝ ℝ g).memLp 2)

private lemma ln1_integrable_deriv_mul (f g : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ deriv f x * g x) := by
  have heq : (fun x : ℝ ↦ deriv f x * g x) = ⇑(SchwartzMap.derivCLM ℝ ℝ f) * ⇑g := by
    ext x; simp [SchwartzMap.derivCLM_apply]
  rw [heq]
  exact ((SchwartzMap.derivCLM ℝ ℝ f).memLp 2).integrable_mul (g.memLp 2)

private lemma ln1_integral_deriv_mul_eq_zero (f g : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ, deriv (fun y ↦ f y * g y) x = 0 := by
  have hpt : (fun x : ℝ ↦ deriv (fun y ↦ f y * g y) x) =
      fun x ↦ deriv f x * g x + f x * deriv g x := funext fun x ↦
    ((f.differentiableAt (x := x)).hasDerivAt.mul
      (g.differentiableAt (x := x)).hasDerivAt).deriv
  rw [hpt, integral_add (ln1_integrable_deriv_mul f g) (ln1_integrable_mul_deriv f g),
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f g]
  ring

private lemma ln1_schwartz_quartic_int (a b c d : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ a x * b x * c x * d x) := by
  have heq : (fun x : ℝ ↦ a x * b x * c x * d x) =
      ⇑(ln1MulS a (ln1MulS b (ln1MulS c d))) := by
    ext x; simp only [ln1MulS_apply]; ring
  rw [heq]
  exact (ln1MulS a (ln1MulS b (ln1MulS c d))).integrable

/-- Pointwise total-derivative relation between `ln1ReducedHamReal` and `ln1HamWithMomenta` on
the LN1 primary constraint surface. -/
theorem ln1ReducedHamReal_sub_ln1HamWithMomenta_onConstraintSurface
    {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) {π : ℝ → Fin 2 → ℝ}
    (hc : OnConstraintSurface ln1Constraints φ π) (x : ℝ) :
    ln1ReducedHamReal (spatialJetPair 2 1 φ x) -
        ln1HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) x) =
      -deriv (fun y ↦ φ y 0 * deriv (fun z ↦ φ z 0) y +
        φ y 1 * deriv (fun z ↦ φ z 1) y) x := by
  rw [← ln1TotalHamWithMultipliers_onConstraintSurface (ln1Lambda1 φ) (ln1Lambda2 φ) hc x]
  exact ln1TotalHamWithMultipliers_sub_ln1HamWithMomenta hφ π x

/-- Integrability of the reduced real LN1 Hamiltonian density for Schwartz fields. -/
theorem integrable_ln1ReducedHamReal_of_schwartz (φ : 𝓢(ℝ, Fin 2 → ℝ)) :
    Integrable (fun x : ℝ ↦ ln1ReducedHamReal (spatialJetPair 2 1 φ x)) := by
  let f₀ := ln1CompS φ 0; let f₁ := ln1CompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  let r₀ := ln1ReflS f₀; let r₁ := ln1ReflS f₁
  have hfun_comp : ∀ α : Fin 2, ⇑(ln1CompS φ α) = fun z : ℝ ↦ φ z α :=
    fun α ↦ funext (ln1CompS_apply φ α)
  have hfun : (fun x : ℝ ↦ ln1ReducedHamReal (spatialJetPair 2 1 φ x)) = fun x ↦
      -(d₀ x ^ 2) - d₁ x ^ 2 +
        (f₀ x * f₀ x * f₀ x * r₀ x + f₀ x * f₀ x * f₁ x * r₁ x +
          f₁ x * f₁ x * f₀ x * r₀ x + f₁ x * f₁ x * f₁ x * r₁ x) := by
    ext x
    simp only [ln1ReducedHamReal_def, spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply,
      Fin.val_zero, Fin.val_one, spatialIterDeriv_zero, spatialIterDeriv_one, d₀, d₁, r₀, r₁,
      f₀, f₁, ln1CompS_apply, ln1ReflS_apply, SchwartzMap.derivCLM_apply, hfun_comp 0,
      hfun_comp 1]
    ring
  rw [hfun]
  have hd0 : Integrable (fun x : ℝ ↦ d₀ x ^ 2) := by
    simpa only [Pi.pow_apply] using (d₀.memLp 2).integrable_sq
  have hd1 : Integrable (fun x : ℝ ↦ d₁ x ^ 2) := by
    simpa only [Pi.pow_apply] using (d₁.memLp 2).integrable_sq
  exact (hd0.neg.sub hd1).add
    ((((ln1_schwartz_quartic_int f₀ f₀ f₀ r₀).add (ln1_schwartz_quartic_int f₀ f₀ f₁ r₁)).add
      (ln1_schwartz_quartic_int f₁ f₁ f₀ r₀)).add (ln1_schwartz_quartic_int f₁ f₁ f₁ r₁))

/-- Equality of integrated `ln1TotalHamWithMultipliers`, `ln1HamWithMomenta`, and
`ln1ReducedHamReal` on the constraint surface for Schwartz fields. -/
theorem integral_ln1HamWithMomenta_eq_ln1ReducedHamReal (φ : 𝓢(ℝ, Fin 2 → ℝ))
    {π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface ln1Constraints φ π) :
    (∫ x : ℝ, ln1HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) x)) =
      ∫ x : ℝ, ln1ReducedHamReal (spatialJetPair 2 1 φ x) := by
  let f₀ := ln1CompS φ 0; let f₁ := ln1CompS φ 1
  let d₀ := SchwartzMap.derivCLM ℝ ℝ f₀; let d₁ := SchwartzMap.derivCLM ℝ ℝ f₁
  have hfun_comp : ∀ α : Fin 2, (fun z : ℝ ↦ φ z α) = ⇑(ln1CompS φ α) :=
    fun α ↦ funext fun z ↦ (ln1CompS_apply φ α z).symm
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
    exact (ln1_integrable_deriv_mul f₀ d₀).add (ln1_integrable_mul_deriv f₀ d₀)
  have hi1 : Integrable (fun x : ℝ ↦ deriv (fun y ↦ f₁ y * d₁ y) x) := by
    rw [show (fun x ↦ deriv (fun y ↦ f₁ y * d₁ y) x) = fun x ↦
        deriv f₁ x * d₁ x + f₁ x * deriv d₁ x from funext fun x ↦
        ((f₁.differentiableAt (x := x)).hasDerivAt.mul
          (d₁.differentiableAt (x := x)).hasDerivAt).deriv]
    exact (ln1_integrable_deriv_mul f₁ d₁).add (ln1_integrable_mul_deriv f₁ d₁)
  have hb_int : Integrable (fun x : ℝ ↦ deriv (fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y) x) := by
    rw [hpt]; exact hi0.add hi1
  have hb_zero : ∫ x : ℝ, deriv (fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y) x = 0 := by
    rw [hpt, integral_add hi0 hi1, ln1_integral_deriv_mul_eq_zero f₀ d₀,
      ln1_integral_deriv_mul_eq_zero f₁ d₁, add_zero]
  have hsub : (fun x : ℝ ↦ ln1HamWithMomenta (spatialJetPair (2 + 2) 2 (packPhase φ π) x)) =
      fun x ↦ ln1ReducedHamReal (spatialJetPair 2 1 φ x) +
        deriv (fun y ↦ f₀ y * d₀ y + f₁ y * d₁ y) x := funext fun x ↦ by
    rw [← hprod_eq]
    linarith [ln1ReducedHamReal_sub_ln1HamWithMomenta_onConstraintSurface (φ.smooth 2) hc x]
  rw [hsub, integral_add (integrable_ln1ReducedHamReal_of_schwartz φ) hb_int, hb_zero, add_zero]

theorem integral_ln1TotalHamWithMultipliers_eq_ln1ReducedHamReal (lam1 lam2 : ℝ → ℝ)
    (φ : ℝ → Fin 2 → ℝ) {π : ℝ → Fin 2 → ℝ} (hc : OnConstraintSurface ln1Constraints φ π) :
    (∫ x : ℝ, ln1TotalHamWithMultipliers lam1 lam2 x (spatialJetPair (2 + 2) 1 (packPhase φ π) x)) =
      ∫ x : ℝ, ln1ReducedHamReal (spatialJetPair 2 1 φ x) :=
  integral_congr_ae (.of_forall fun x ↦
    ln1TotalHamWithMultipliers_onConstraintSurface lam1 lam2 hc x)

/-- Real-pair flattening compatibility for `ln1ReducedHamComplex`. -/
theorem ln1ReducedHamComplex_eq_ofReal (p : ComplexSpatialJet 1 × ComplexSpatialJet 1) :
    ln1ReducedHamComplex p = (ln1ReducedHamReal (complexJetPairToRealCLM 1 p) : ℂ) := by
  rw [ln1ReducedHamComplex_eq_ln1ReducedHamReal p]
  congr 2
  ext α k <;> fin_cases α <;> simp

/-- Complex conjugate-Wirtinger generalized functional derivative `δH_{LN1} / δu^*(x)`. -/
theorem conjWirtingerGenFuncDeriv_ln1ReducedHamComplex {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (x : ℝ) :
    conjWirtingerGenFuncDeriv ln1ReducedHamComplex u x =
      iteratedDeriv 2 u x + (1 / 2 : ℂ) * u x ^ 2 * star (u (-x)) +
        (((‖u x‖ ^ 2 + 1 / 2 * ‖u (-x)‖ ^ 2 : ℝ) : ℂ) * u (-x)) := by
  have hφ : ContDiff ℝ 2 (complexFieldToRealPair u) := contDiff_complexFieldToRealPair hu
  have hbridge := conjWirtingerGenFuncDeriv_eq_ofReal_genFuncDeriv
    ln1ReducedHamComplex_eq_ofReal
    (contDiff_ln1ReducedHamReal.of_le (WithTop.coe_le_coe.mpr le_top)) hu x
  have hg := genFuncDeriv_ln1ReducedHamReal hφ x
  have hdx := iter2_re_im x hu
  rw [hbridge, hg.1, hg.2, ln1Lambda1_def, ln1Lambda2_def]
  simp only [complexFieldToRealPair_zero, complexFieldToRealPair_one, spatialIterDeriv_def,
    ← hdx.1, ← hdx.2, norm_sq_re_im]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im, sq] <;>
    (norm_num; ring)

/-- Complex LN1 PDE expressed via `conjWirtingerGenFuncDeriv ln1ReducedHamComplex`. -/
theorem ln1ComplexPDE_eq_sub_conjWirtinger {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    ln1ComplexPDE u x t = Complex.I * deriv (fun s ↦ u x s) t -
      conjWirtingerGenFuncDeriv ln1ReducedHamComplex (fun y ↦ u y t) x := by
  rw [ln1ComplexPDE_def, conjWirtingerGenFuncDeriv_ln1ReducedHamComplex hx x]; ring

/-- Equivalence of `ln1ComplexPDE u x t = 0` with `i u_t = δH_{LN1} / δu^*(x)`. -/
theorem ln1ComplexPDE_eq_zero_iff_complex_hamilton {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 2 (fun y ↦ u y t)) :
    ln1ComplexPDE u x t = 0 ↔
      Complex.I * deriv (fun s ↦ u x s) t =
        conjWirtingerGenFuncDeriv ln1ReducedHamComplex (fun y ↦ u y t) x := by
  rw [ln1ComplexPDE_eq_sub_conjWirtinger hx, sub_eq_zero]

/-- Concrete `sechSoliton` satisfies all four real Hamilton equations and the complex Wirtinger
Hamilton equation for the LN1 system. -/
theorem sechSolitonRealField_ln1_hamilton_eqs (x t : ℝ) :
    timeDeriv sechSolitonRealField 0 x t =
        genFuncDerivPi ln1HamWithMomenta
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonLN1Momentum y t) x 0 ∧
      timeDeriv sechSolitonRealField 1 x t =
        genFuncDerivPi ln1HamWithMomenta
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonLN1Momentum y t) x 1 ∧
      timeDeriv sechSolitonLN1Momentum 0 x t =
        -genFuncDerivPhi ln1HamWithMomenta
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonLN1Momentum y t) x 0 ∧
      timeDeriv sechSolitonLN1Momentum 1 x t =
        -genFuncDerivPhi ln1HamWithMomenta
          (fun y ↦ sechSolitonRealField y t) (fun y ↦ sechSolitonLN1Momentum y t) x 1 := by
  have hw := fun s ↦ sechSolitonRealField_ln1_witness x s
  exact (hamilton_eqs_ln1HamWithMomenta_iff sechSolitonRealField sechSolitonLN1Momentum
    (fun s ↦ (hw s).2.2.2.2) x t).mpr ⟨(hw t).1, (hw t).2.1⟩

theorem sechSoliton_ln1_complex_hamilton (x t : ℝ) :
    Complex.I * deriv (fun s ↦ sechSoliton x s) t =
      conjWirtingerGenFuncDeriv ln1ReducedHamComplex (fun y ↦ sechSoliton y t) x := by
  have hqx : ContDiff ℝ 2 (fun y ↦ sechSoliton y t) := by
    rw [show (fun y : ℝ ↦ sechSoliton y t) =
      fun y : ℝ ↦ (sech y : ℂ) * Complex.exp (-Complex.I * t) from
        funext fun y ↦ sechSoliton_def y t]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_sech).mul contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact (ln1ComplexPDE_eq_zero_iff_complex_hamilton hqx).mp (ln1ComplexPDE_sechSoliton x t)

end Papers.arxiv_2609_22066
