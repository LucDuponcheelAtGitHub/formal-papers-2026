module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masashi Aiki, Mitsuo Higaki, "Lyapunov
   Unstable Motion Bifurcating from a Circular Vortex Filament", arXiv:2604.15655,
   https://arxiv.org/abs/2604.15655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Masashi Aiki and Mitsuo Higaki.
Title: "Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament",
arXiv:2604.15655 (v2), https://arxiv.org/abs/2604.15655.
Copyright © 2026 Masashi Aiki and Mitsuo Higaki, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import Papers.arxiv_2604_15655.Reduction

import PaperLib.Analysis.Bifurcation.BifurcationDirection
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Crandall–Rabinowitz Transversality and Lyapunov Unstable Axial Screw Bifurcation

This module completes the formalization of Masashi Aiki and Mitsuo Higaki, *Lyapunov Unstable
Motion Bifurcating from a Circular Vortex Filament* (`arXiv:2604.15655v2`), establishing:
1. **Lemma 3.2**: Fredholmness of $\mathcal{L}_{\Omega_k}$, the Hilbert
   codimension-one range characterization
   $\mathrm{ran}\,\mathcal{L}_{\Omega_k} = \ker\langle\,\cdot\,,\Phi_k\rangle_{H^2}$, the
   transversality inner product
   $\langle \mathcal{L}'_{\Omega_k}\Phi_k, \Phi_k \rangle_{H^2} =
   -2\pi R k^2\sqrt{k^2 - 1}(1 + k^2/R^2 + k^4/R^4) \ne 0$, and the Crandall–Rabinowitz
   simple-eigenvalue condition `isCrandallRabinowitzAt_reducedOp` for every integer $k \ge 2$;
2. **Theorem 1.1**: existence of infinitely many smooth branches
   $\lambda \mapsto (\Omega^\lambda, \bm{y}^\lambda, c^\lambda, V^\lambda)$ of axial screw motions
   $\bm{x}^{(\lambda)}$ bifurcating from the circular vortex filament $\bm{x}^R$ at
   $\Omega_k = \sqrt{k^2 - 1}/R^2$ ($k \ge 2$), staying within $O(|\lambda|)$ of the symmetry
   orbit manifold $\Sigma$ while exhibiting $V^\lambda = \frac{1}{R} - \frac{k^2(k^2-1)}{2R^3}
   \lambda^2 + o(\lambda^2)$ and linear-in-time pointwise drift
   $|\bm{x}^{(\lambda)}(s, t) - \bm{x}^R(s, t)| \ge \gamma t$ for $t \ge t_0$.

## Main declarations

- **Lemma 3.2**: `VortexFilament.nullModeGeneratorCodom`,
  `VortexFilament.nullModeDualCLM`, `VortexFilament.nullModeDualCLM_apply`,
  `VortexFilament.inner_linearizedOp_nullModeGenerator`,
  `VortexFilament.range_linearizedOp_criticalAngVel`,
  `VortexFilament.inner_linearizedOpDeriv_nullModeGenerator`,
  `VortexFilament.isClosed_range_linearizedOp_criticalAngVel`,
  `VortexFilament.rank_quotient_range_linearizedOp_criticalAngVel`,
  `VortexFilament.linearizedOpDeriv_nullModeGenerator_not_mem_range`,
  `VortexFilament.isCrandallRabinowitzAt_reducedOp`,
  `VortexFilament.isFredholm_linearizedOp_criticalAngVel`.
- **Theorem 1.1**:
  `VortexFilament.lyapunov_unstable_axial_screw_bifurcation`.

## Source correspondence

Read against `arXiv_Manuscript.tex` (`arXiv:2604.15655v2`):
- Lemma 3.2 (`\label{lem.CRT}`, `arXiv_Manuscript.tex:1308-1411`):
  `VortexFilament.nullModeGeneratorCodom`, `VortexFilament.nullModeDualCLM`,
  `VortexFilament.nullModeDualCLM_apply`, `VortexFilament.inner_linearizedOp_nullModeGenerator`,
  `VortexFilament.range_linearizedOp_criticalAngVel`,
  `VortexFilament.inner_linearizedOpDeriv_nullModeGenerator`,
  `VortexFilament.isClosed_range_linearizedOp_criticalAngVel`,
  `VortexFilament.rank_quotient_range_linearizedOp_criticalAngVel`,
  `VortexFilament.linearizedOpDeriv_nullModeGenerator_not_mem_range`,
  `VortexFilament.isCrandallRabinowitzAt_reducedOp`,
  `VortexFilament.isFredholm_linearizedOp_criticalAngVel`.
- Theorem 1.1 (`\label{thm.main}`,
  `arXiv_Manuscript.tex:300-353` & `1414-1637`):
  `VortexFilament.lyapunov_unstable_axial_screw_bifurcation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open AddCircle Filter Matrix Real Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2604_15655

namespace VortexFilament

/-! ### 1. Hilbert Codimension-1 Range and Transversality (Lemma 3.2) -/

section CrandallRabinowitzLemma

variable (R : ℝ) [Fact (0 < R)]

/-- The kernel generator $\Phi_k$ embedded into the codomain Hilbert space
$\dot{Y}_{\mathrm{even}} \times Y_{\mathrm{odd}} \subset H^2(\mathbb{T}) \times H^2(\mathbb{T})$. -/
def nullModeGeneratorCodom (k : ℕ) : BifurcationCodom R :=
  (AddCircle.Sobolev.inclusionEvenZeroMean (by decide : 2 ≤ 4) (nullModeGenerator R k).1,
   AddCircle.Sobolev.inclusionOdd (by decide : 2 ≤ 4) (nullModeGenerator R k).2)

/-- Definitional unfolding of `nullModeGeneratorCodom`. -/
theorem nullModeGeneratorCodom_def (k : ℕ) :
    nullModeGeneratorCodom R k =
      (AddCircle.Sobolev.inclusionEvenZeroMean (by decide : 2 ≤ 4) (nullModeGenerator R k).1,
       AddCircle.Sobolev.inclusionOdd (by decide : 2 ≤ 4) (nullModeGenerator R k).2) := by
  rw [nullModeGeneratorCodom]

/-- Continuous linear functional $\langle \,\cdot\,, \Phi_k \rangle_{H^2}$ on
$\dot{Y}_{\mathrm{even}} \times Y_{\mathrm{odd}}$. -/
def nullModeDualCLM (k : ℕ) : BifurcationCodom R →L[ℝ] ℝ :=
  ((innerSL ℝ (nullModeGeneratorCodom R k).1).comp
      (ContinuousLinearMap.fst ℝ (YEvenDot R) (YOdd R))) +
    ((innerSL ℝ (nullModeGeneratorCodom R k).2).comp
      (ContinuousLinearMap.snd ℝ (YEvenDot R) (YOdd R)))

/-- Explicit Fourier-coefficient evaluation of `nullModeDualCLM R k`. -/
theorem nullModeDualCLM_apply {k : ℕ} (hk : 1 ≤ k) (y : BifurcationCodom R) :
    nullModeDualCLM R k y =
      ((filamentPeriod R / 2) * AddCircle.Sobolev.derivWeightSq (filamentPeriod R) 2 k) *
        ((k : ℝ) * AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 k y.1.1 +
          Real.sqrt ((k : ℝ) ^ 2 - 1) *
            AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 k y.2.1) := by
  have h1 : (nullModeGeneratorCodom R k).1.1 =
      (k : ℝ) • AddCircle.Sobolev.cosMode (filamentPeriod R) 2 k := by
    rw [nullModeGeneratorCodom_def, AddCircle.Sobolev.coe_inclusionEvenZeroMean,
      nullModeGenerator_def_of_one_le R hk]
    simp
  have h2 : (nullModeGeneratorCodom R k).2.1 =
      Real.sqrt ((k : ℝ) ^ 2 - 1) • AddCircle.Sobolev.sinMode (filamentPeriod R) 2 k := by
    rw [nullModeGeneratorCodom_def, AddCircle.Sobolev.coe_inclusionOdd,
      nullModeGenerator_def_of_one_le R hk]
    simp
  have heval : nullModeDualCLM R k y =
      ⟪y.1.1, (nullModeGeneratorCodom R k).1.1⟫_ℝ +
        ⟪y.2.1, (nullModeGeneratorCodom R k).2.1⟫_ℝ := by
    simp only [nullModeDualCLM, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply]
    exact congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _)
  rw [heval, h1, h2, inner_smul_right, inner_smul_right,
    AddCircle.Sobolev.inner_cosMode_eq_cosCoeff (filamentPeriod R) 2 y.1.1 hk,
    AddCircle.Sobolev.inner_sinMode_eq_sinCoeff (filamentPeriod R) 2 y.2.1 hk]
  ring

private lemma period_half_mul_derivWeightSq_two (k : ℕ) :
    (filamentPeriod R / 2) * AddCircle.Sobolev.derivWeightSq (filamentPeriod R) 2 k =
      Real.pi * R * (1 + (k : ℝ) ^ 2 / R ^ 2 + (k : ℝ) ^ 4 / R ^ 4) := by
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [AddCircle.Sobolev.derivWeightSq_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, filamentPeriod_def]
  have hquot : 2 * Real.pi * (k : ℝ) / (2 * Real.pi * R) = (k : ℝ) / R := by field_simp
  simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.reduceMul, Int.cast_natCast, hquot]
  field_simp

private lemma period_half_mul_derivWeightSq_pos (k : ℕ) :
    0 < (filamentPeriod R / 2) * AddCircle.Sobolev.derivWeightSq (filamentPeriod R) 2 k :=
  mul_pos (half_pos (filamentPeriod_pos R))
    (AddCircle.Sobolev.derivWeightSq_pos (filamentPeriod R) 2 k)

/-- Symmetry orthogonality (`\label{eq.lem.CRT}`, inclusion `⊆`):
$\langle \mathcal{L}_{\Omega_k} q, \Phi_k \rangle_{H^2} = 0$ for every $q$ and $k \ge 1$. -/
theorem inner_linearizedOp_nullModeGenerator {k : ℕ} (hk : 1 ≤ k) (q : BifurcationState R) :
    nullModeDualCLM R k (linearizedOp R (criticalAngVel R k) q) = 0 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
  have hsq : Real.sqrt ((k : ℝ) ^ 2 - 1) ^ 2 = (k : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hm0 := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) k q) 0
  have hm1 := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) k q) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_def,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
  rw [criticalAngVel_def] at hm0 hm1
  rw [nullModeDualCLM_apply R hk, criticalAngVel_def, ← hm0, ← hm1]
  have hcomb : (k : ℝ) *
        ((((k : ℝ) ^ 2 - 1) / R ^ 2) *
            AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 k q.1.1 +
          -(k : ℝ) * (Real.sqrt ((k : ℝ) ^ 2 - 1) / R ^ 2) *
            AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 k q.2.1) +
      Real.sqrt ((k : ℝ) ^ 2 - 1) *
        (-(k : ℝ) * (Real.sqrt ((k : ℝ) ^ 2 - 1) / R ^ 2) *
            AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 k q.1.1 +
          ((k : ℝ) ^ 2 / R ^ 2) *
            AddCircle.Sobolev.sinCoeff (filamentPeriod R) 4 k q.2.1) = 0 := by
    calc _ = (k : ℝ) * ((k : ℝ) ^ 2 - 1 - Real.sqrt ((k : ℝ) ^ 2 - 1) ^ 2) / R ^ 2 *
          AddCircle.Sobolev.cosCoeff (filamentPeriod R) 4 k q.1.1 := by ring
      _ = 0 := by rw [hsq]; ring
  rw [hcomb, mul_zero]

private def preimageCosCoeff {k : ℕ} (f : BifurcationCodom R) (l : ℕ) : ℝ :=
  if l = 0 then 0
  else if l = k then (R ^ 2 / ((k : ℝ) ^ 2 - 1)) *
      AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 k f.1.1
  else (R ^ 2 / ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
      AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1 +
    (R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
      AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1

private def preimageSinCoeff {k : ℕ} (f : BifurcationCodom R) (l : ℕ) : ℝ :=
  if l = 0 then 0
  else if l = k then 0
  else (R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
      AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1 +
    (R ^ 2 * ((l : ℝ) ^ 2 - 1) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
      AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1

private def preimageCosRealSeq {k : ℕ} (f : BifurcationCodom R) : ℤ → ℝ
  | Int.ofNat 0 => 0
  | Int.ofNat (j + 1) =>
      (AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 (j + 1) / Real.sqrt 2) *
        preimageCosCoeff R (k := k) f (j + 1)
  | Int.negSucc _ => 0

private def preimageSinRealSeq {k : ℕ} (f : BifurcationCodom R) : ℤ → ℝ
  | Int.ofNat _ => 0
  | Int.negSucc j =>
      (AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 (j + 1) / Real.sqrt 2) *
        preimageSinCoeff R (k := k) f (j + 1)

private lemma nat_sq_le_four_mul_sq_mul_abs_sub {k l : ℕ} (hk : 2 ≤ k) (hlk : l ≠ k) :
    (l : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.2 hk
  by_cases hle : l ≤ 2 * k
  · have hl_le : (l : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hle
    have habs : (1 : ℝ) ≤ |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · have h1 : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by nlinarith)]; nlinarith
      · have h1 : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by nlinarith)]; nlinarith
    calc (l : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 * 1 := by nlinarith
      _ ≤ (2 * (k : ℝ)) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by nlinarith
  · have hgt : 2 * (k : ℝ) < (l : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hle
    have hsq_lt : (2 * (k : ℝ)) ^ 2 < (l : ℝ) ^ 2 := by nlinarith
    have hk2 : (4 : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith
    rw [abs_of_pos (by nlinarith)]
    nlinarith

private lemma derivWeight_four_div_two_sq_le (l : ℕ) :
    (AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 l /
        AddCircle.Sobolev.derivWeight (filamentPeriod R) 2 l) ^ 2 ≤
      1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4 := by
  let T := filamentPeriod R
  have hT : 0 < T := filamentPeriod_pos R
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hw2_pos : 0 < AddCircle.Sobolev.derivWeight T 2 l :=
    AddCircle.Sobolev.derivWeight_pos T 2 l
  have hquot : 2 * Real.pi * ((l : ℤ) : ℝ) / T = (l : ℝ) / R := by
    simp only [T, filamentPeriod_def, Int.cast_natCast]; field_simp
  have hdw2 : AddCircle.Sobolev.derivWeightSq T 2 l =
      1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4 := by
    rw [AddCircle.Sobolev.derivWeightSq_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.mul_zero, pow_zero, Nat.mul_one, hquot]
  have hdw4 : AddCircle.Sobolev.derivWeightSq T 4 l =
      1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4 + ((l : ℝ) / R) ^ 6 + ((l : ℝ) / R) ^ 8 := by
    rw [AddCircle.Sobolev.derivWeightSq_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.mul_zero, pow_zero, Nat.mul_one, hquot]
  have hsq2 : AddCircle.Sobolev.derivWeight T 2 l ^ 2 = T * AddCircle.Sobolev.derivWeightSq T 2 l :=
    AddCircle.Sobolev.sq_derivWeight T 2 l
  have hsq4 : AddCircle.Sobolev.derivWeight T 4 l ^ 2 = T * AddCircle.Sobolev.derivWeightSq T 4 l :=
    AddCircle.Sobolev.sq_derivWeight T 4 l
  have hpoly : AddCircle.Sobolev.derivWeightSq T 4 l ≤
      (1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) * AddCircle.Sobolev.derivWeightSq T 2 l := by
    rw [hdw2, hdw4]
    have h2 : 0 ≤ ((l : ℝ) / R) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ((l : ℝ) / R) ^ 4 := by positivity
    have h6 : ((l : ℝ) / R) ^ 6 ≤
        ((l : ℝ) / R) ^ 2 * (1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) := by
      calc ((l : ℝ) / R) ^ 6 = ((l : ℝ) / R) ^ 2 * ((l : ℝ) / R) ^ 4 := by ring
        _ ≤ ((l : ℝ) / R) ^ 2 * (1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith) h2
    have h8 : ((l : ℝ) / R) ^ 8 ≤
        ((l : ℝ) / R) ^ 4 * (1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) := by
      calc ((l : ℝ) / R) ^ 8 = ((l : ℝ) / R) ^ 4 * ((l : ℝ) / R) ^ 4 := by ring
        _ ≤ ((l : ℝ) / R) ^ 4 * (1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith) h4
    linarith
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hw2_pos), hsq4, hsq2]
  nlinarith

private lemma summable_derivWeight_two_cosCoeff (u : Sobolev (filamentPeriod R) 2) :
    Summable fun j : ℕ ↦
      (AddCircle.Sobolev.derivWeight (filamentPeriod R) 2 (j + 1) *
        AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 (j + 1) u) ^ 2 := by
  let T := filamentPeriod R
  have hm := (lp.memℓp (AddCircle.Sobolev.toRealℓ2 T 2 u)).summable (by simp)
  have hnat : Summable fun j : ℕ ↦
      (AddCircle.Sobolev.toRealℓ2 T 2 u ((j + 1 : ℕ) : ℤ)) ^ 2 := by
    have h1 := hm.comp_injective Nat.cast_injective
    rw [← summable_nat_add_iff 1] at h1
    simpa [Real.rpow_two] using h1
  have heq : (fun j : ℕ ↦
      (AddCircle.Sobolev.derivWeight T 2 (j + 1) *
        AddCircle.Sobolev.cosCoeff T 2 (j + 1) u) ^ 2) =
      fun j : ℕ ↦ 2 * (AddCircle.Sobolev.toRealℓ2 T 2 u ((j + 1 : ℕ) : ℤ)) ^ 2 := by
    ext j
    rw [AddCircle.Sobolev.toRealℓ2_apply_nat_succ, AddCircle.Sobolev.cosCoeff_apply]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (AddCircle.Sobolev.derivWeight T 2 (j + 1) * (2 * (u.coeff (j + 1)).re)) ^ 2
        = 2 * Real.sqrt 2 ^ 2 *
            (AddCircle.Sobolev.derivWeight T 2 (j + 1) * (u.coeff (j + 1)).re) ^ 2 := by
          rw [hsq2]; ring
      _ = 2 * (Real.sqrt 2 * AddCircle.Sobolev.derivWeight T 2 (j + 1) *
            (u.coeff (j + 1)).re) ^ 2 := by ring
  rw [heq]
  exact hnat.mul_left 2

private lemma summable_derivWeight_two_sinCoeff (u : Sobolev (filamentPeriod R) 2) :
    Summable fun j : ℕ ↦
      (AddCircle.Sobolev.derivWeight (filamentPeriod R) 2 (j + 1) *
        AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 (j + 1) u) ^ 2 := by
  let T := filamentPeriod R
  have hm := (lp.memℓp (AddCircle.Sobolev.toRealℓ2 T 2 u)).summable (by simp)
  have hneg : Summable fun j : ℕ ↦
      (AddCircle.Sobolev.toRealℓ2 T 2 u (Int.negSucc j)) ^ 2 := by
    have hinj : Function.Injective Int.negSucc := fun _ _ h ↦ Int.negSucc.inj h
    convert hm.comp_injective hinj using 1
    ext j
    simp
  have heq : (fun j : ℕ ↦
      (AddCircle.Sobolev.derivWeight T 2 (j + 1) *
        AddCircle.Sobolev.sinCoeff T 2 (j + 1) u) ^ 2) =
      fun j : ℕ ↦ 2 * (AddCircle.Sobolev.toRealℓ2 T 2 u (Int.negSucc j)) ^ 2 := by
    ext j
    rw [AddCircle.Sobolev.toRealℓ2_apply_negSucc, AddCircle.Sobolev.sinCoeff_apply]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (AddCircle.Sobolev.derivWeight T 2 (j + 1) * (-2 * (u.coeff (j + 1)).im)) ^ 2
        = 2 * Real.sqrt 2 ^ 2 *
            (AddCircle.Sobolev.derivWeight T 2 (j + 1) * -(u.coeff (j + 1)).im) ^ 2 := by
          rw [hsq2]; ring
      _ = 2 * (Real.sqrt 2 * AddCircle.Sobolev.derivWeight T 2 (j + 1) *
            -(u.coeff (j + 1)).im) ^ 2 := by ring
  rw [heq]
  exact hneg.mul_left 2

private lemma abs_preimageCoeff_le {k : ℕ} (hk : 2 ≤ k) (f : BifurcationCodom R) {j : ℕ}
    (hjk : j + 1 ≠ k) :
    let l : ℕ := j + 1
    let C₀ : ℝ := (2 * (k : ℝ)) ^ 2 * (R ^ 2 + R ^ 4 * |criticalAngVel R k|)
    |preimageCosCoeff R (k := k) f l| ≤ C₀ *
        (|AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1| +
         |AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1|) / (l : ℝ) ^ 2 ∧
      |preimageSinCoeff R (k := k) f l| ≤ C₀ *
        (|AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1| +
         |AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1|) / (l : ℝ) ^ 2 := by
  intro l C₀
  have hl0 : l ≠ 0 := Nat.succ_ne_zero j
  have hlk : l ≠ k := hjk
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hR_pos : 0 < R := Fact.out
  have hbound : (l : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| :=
    nat_sq_le_four_mul_sq_mul_abs_sub hk hlk
  have habs_pos : 0 < |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
    rw [abs_pos]; intro h0
    have h1 : ((l : ℝ) - (k : ℝ)) * ((l : ℝ) + (k : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with hsub | hadd
    · exact hlk (Nat.cast_injective (sub_eq_zero.1 hsub))
    · have : (0 : ℝ) < (l : ℝ) + (k : ℝ) := by positivity
      linarith
  have hcoeff1 : R ^ 2 / |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| ≤ C₀ / (l : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ habs_pos (sq_pos_of_pos hl_pos)]
    have hmul : R ^ 2 * (l : ℝ) ^ 2 ≤
        (2 * (k : ℝ)) ^ 2 * R ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
      calc R ^ 2 * (l : ℝ) ^ 2 ≤ R ^ 2 * ((2 * (k : ℝ)) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) :=
            mul_le_mul_of_nonneg_left hbound (sq_nonneg R)
        _ = (2 * (k : ℝ)) ^ 2 * R ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by ring
    have hnonneg : 0 ≤ (2 * (k : ℝ)) ^ 2 * (R ^ 4 * |criticalAngVel R k|) *
        |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by positivity
    dsimp only [C₀]; nlinarith
  have hcoeff2 : R ^ 4 * |criticalAngVel R k| / ((l : ℝ) * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) ≤
      C₀ / (l : ℝ) ^ 2 := by
    have hden : 0 < (l : ℝ) * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := mul_pos hl_pos habs_pos
    rw [div_le_div_iff₀ hden (sq_pos_of_pos hl_pos)]
    have hl2_le_mul : (l : ℝ) ^ 2 ≤ (l : ℝ) * (l : ℝ) ^ 2 := by nlinarith [sq_nonneg (l : ℝ)]
    have hmul : R ^ 4 * |criticalAngVel R k| * (l : ℝ) ^ 2 ≤
        (2 * (k : ℝ)) ^ 2 * (R ^ 4 * |criticalAngVel R k|) *
          ((l : ℝ) * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) := by
      calc R ^ 4 * |criticalAngVel R k| * (l : ℝ) ^ 2
          ≤ R ^ 4 * |criticalAngVel R k| * ((l : ℝ) * (l : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hl2_le_mul (by positivity)
        _ = R ^ 4 * |criticalAngVel R k| * (l : ℝ) * (l : ℝ) ^ 2 := by ring
        _ ≤ R ^ 4 * |criticalAngVel R k| * (l : ℝ) *
              ((2 * (k : ℝ)) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = (2 * (k : ℝ)) ^ 2 * (R ^ 4 * |criticalAngVel R k|) *
              ((l : ℝ) * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) := by ring
    have hnonneg : 0 ≤ (2 * (k : ℝ)) ^ 2 * R ^ 2 * ((l : ℝ) * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) := by
      positivity
    dsimp only [C₀]; nlinarith
  have hcoeff3 : R ^ 2 * |(l : ℝ) ^ 2 - 1| / ((l : ℝ) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) ≤
      C₀ / (l : ℝ) ^ 2 := by
    have habs_l1 : |(l : ℝ) ^ 2 - 1| ≤ (l : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by nlinarith)]; linarith
    have hden : 0 < (l : ℝ) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| :=
      mul_pos (sq_pos_of_pos hl_pos) habs_pos
    calc R ^ 2 * |(l : ℝ) ^ 2 - 1| / ((l : ℝ) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|)
        ≤ R ^ 2 * (l : ℝ) ^ 2 / ((l : ℝ) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_l1 (sq_nonneg R)) hden.le
      _ = R ^ 2 / |(l : ℝ) ^ 2 - (k : ℝ) ^ 2| := by field_simp
      _ ≤ C₀ / (l : ℝ) ^ 2 := hcoeff1
  let c₁ := |AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1|
  let s₂ := |AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1|
  refine ⟨?_, ?_⟩
  · have hdef : preimageCosCoeff R (k := k) f l =
        (R ^ 2 / ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
          AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1 +
        (R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
          AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1 := by
      simp [preimageCosCoeff, hl0, hlk]
    rw [hdef]
    calc |(R ^ 2 / ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
            AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1 +
          (R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
            AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1|
        ≤ |(R ^ 2 / ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
            AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1| +
          |(R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
            AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1| := abs_add_le _ _
      _ = (R ^ 2 / |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|) * c₁ +
          (R ^ 4 * |criticalAngVel R k| / ((l : ℝ) * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|)) * s₂ := by
          rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (sq_pos_of_pos hR_pos),
            abs_mul, abs_of_pos (pow_pos hR_pos 4), abs_mul, abs_of_pos hl_pos]
      _ ≤ (C₀ / (l : ℝ) ^ 2) * c₁ + (C₀ / (l : ℝ) ^ 2) * s₂ := by gcongr
      _ = C₀ * (c₁ + s₂) / (l : ℝ) ^ 2 := by ring
  · have hdef : preimageSinCoeff R (k := k) f l =
        (R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
          AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1 +
        (R ^ 2 * ((l : ℝ) ^ 2 - 1) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
          AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1 := by
      simp [preimageSinCoeff, hl0, hlk]
    rw [hdef]
    calc |(R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
            AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1 +
          (R ^ 2 * ((l : ℝ) ^ 2 - 1) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
            AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1|
        ≤ |(R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
            AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 l f.1.1| +
          |(R ^ 2 * ((l : ℝ) ^ 2 - 1) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
            AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 l f.2.1| := abs_add_le _ _
      _ = (R ^ 4 * |criticalAngVel R k| / ((l : ℝ) * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|)) * c₁ +
          (R ^ 2 * |(l : ℝ) ^ 2 - 1| / ((l : ℝ) ^ 2 * |(l : ℝ) ^ 2 - (k : ℝ) ^ 2|)) * s₂ := by
          rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_of_pos (pow_pos hR_pos 4),
            abs_mul, abs_of_pos hl_pos, abs_mul, abs_of_pos (sq_pos_of_pos hR_pos),
            abs_mul, abs_of_pos (sq_pos_of_pos hl_pos)]
      _ ≤ (C₀ / (l : ℝ) ^ 2) * c₁ + (C₀ / (l : ℝ) ^ 2) * s₂ := by gcongr
      _ = C₀ * (c₁ + s₂) / (l : ℝ) ^ 2 := by ring

private lemma summable_preimage_sq_aux {k : ℕ} (hk : 2 ≤ k) (f : BifurcationCodom R)
    {seq : ℕ → ℝ}
    (hbound_seq : ∀ j : ℕ, j + 1 ≠ k →
      |seq (j + 1)| ≤
        ((2 * (k : ℝ)) ^ 2 * (R ^ 2 + R ^ 4 * |criticalAngVel R k|)) *
          (|AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 (j + 1) f.1.1| +
           |AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 (j + 1) f.2.1|) /
          ((j + 1 : ℕ) : ℝ) ^ 2) :
    Summable fun j : ℕ ↦
      ((AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 (j + 1) / Real.sqrt 2) *
        seq (j + 1)) ^ 2 := by
  let T := filamentPeriod R
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hR_pos : 0 < R := Fact.out
  let C₀ : ℝ := (2 * (k : ℝ)) ^ 2 * (R ^ 2 + R ^ 4 * |criticalAngVel R k|)
  let K : ℝ := C₀ ^ 2 * (1 + 1 / R ^ 2 + 1 / R ^ 4)
  have hdom : Summable fun j : ℕ ↦
      K * ((AddCircle.Sobolev.derivWeight T 2 (j + 1) *
              AddCircle.Sobolev.cosCoeff T 2 (j + 1) f.1.1) ^ 2 +
            (AddCircle.Sobolev.derivWeight T 2 (j + 1) *
              AddCircle.Sobolev.sinCoeff T 2 (j + 1) f.2.1) ^ 2) :=
    ((summable_derivWeight_two_cosCoeff R f.1.1).add
      (summable_derivWeight_two_sinCoeff R f.2.1)).mul_left K
  rw [← summable_nat_add_iff k] at hdom ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hdom
  have hjk : (n + k) + 1 ≠ k := by omega
  let l : ℕ := (n + k) + 1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.succ_pos (n + k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hw2_pos : 0 < AddCircle.Sobolev.derivWeight T 2 l :=
    AddCircle.Sobolev.derivWeight_pos T 2 l
  have hw_ratio := derivWeight_four_div_two_sq_le R l
  have hseq := hbound_seq (n + k) hjk
  have hseq_sq : seq l ^ 2 ≤
      (C₀ * (|AddCircle.Sobolev.cosCoeff T 2 l f.1.1| +
             |AddCircle.Sobolev.sinCoeff T 2 l f.2.1|) / (l : ℝ) ^ 2) ^ 2 := by
    rw [← sq_abs (seq l)]
    exact pow_le_pow_left₀ (abs_nonneg _) hseq 2
  have hpoly_div : (1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) / (l : ℝ) ^ 4 ≤
      1 + 1 / R ^ 2 + 1 / R ^ 4 := by
    have hl2_ge : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    have hl4_ge : (1 : ℝ) ≤ (l : ℝ) ^ 4 := by nlinarith
    have h1 : 1 / (l : ℝ) ^ 4 ≤ 1 := div_le_one_of_le₀ hl4_ge (by positivity)
    have h2 : ((l : ℝ) / R) ^ 2 / (l : ℝ) ^ 4 ≤ 1 / R ^ 2 := by
      have heq : ((l : ℝ) / R) ^ 2 / (l : ℝ) ^ 4 = (1 / R ^ 2) / (l : ℝ) ^ 2 := by field_simp
      rw [heq]; exact div_le_self (by positivity) hl2_ge
    have h3 : ((l : ℝ) / R) ^ 4 / (l : ℝ) ^ 4 = 1 / R ^ 4 := by field_simp
    calc (1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) / (l : ℝ) ^ 4
        = 1 / (l : ℝ) ^ 4 + ((l : ℝ) / R) ^ 2 / (l : ℝ) ^ 4 +
            ((l : ℝ) / R) ^ 4 / (l : ℝ) ^ 4 := by ring
      _ ≤ 1 + 1 / R ^ 2 + 1 / R ^ 4 := by linarith
  have hsq2_pos : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_sq : (|AddCircle.Sobolev.cosCoeff T 2 l f.1.1| +
      |AddCircle.Sobolev.sinCoeff T 2 l f.2.1|) ^ 2 ≤
      2 * (AddCircle.Sobolev.cosCoeff T 2 l f.1.1 ^ 2 +
           AddCircle.Sobolev.sinCoeff T 2 l f.2.1 ^ 2) := by
    have hnonneg : 0 ≤ (|AddCircle.Sobolev.cosCoeff T 2 l f.1.1| -
        |AddCircle.Sobolev.sinCoeff T 2 l f.2.1|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (AddCircle.Sobolev.cosCoeff T 2 l f.1.1),
      sq_abs (AddCircle.Sobolev.sinCoeff T 2 l f.2.1)]
  have hw2_ne : AddCircle.Sobolev.derivWeight T 2 l ≠ 0 := hw2_pos.ne'
  calc ((AddCircle.Sobolev.derivWeight T 4 l / Real.sqrt 2) * seq l) ^ 2
      = (1 / 2) * (AddCircle.Sobolev.derivWeight T 2 l ^ 2 *
          ((AddCircle.Sobolev.derivWeight T 4 l / AddCircle.Sobolev.derivWeight T 2 l) ^ 2 *
            seq l ^ 2)) := by
        rw [div_pow, mul_pow, div_pow, hsq2_pos]; field_simp
    _ ≤ (1 / 2) * (AddCircle.Sobolev.derivWeight T 2 l ^ 2 *
          ((1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) *
            (C₀ * (|AddCircle.Sobolev.cosCoeff T 2 l f.1.1| +
                   |AddCircle.Sobolev.sinCoeff T 2 l f.2.1|) / (l : ℝ) ^ 2) ^ 2)) := by
        gcongr
    _ = (1 / 2) * (C₀ ^ 2 * ((1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) / (l : ℝ) ^ 4) *
          (AddCircle.Sobolev.derivWeight T 2 l ^ 2 *
            (|AddCircle.Sobolev.cosCoeff T 2 l f.1.1| +
             |AddCircle.Sobolev.sinCoeff T 2 l f.2.1|) ^ 2)) := by ring
    _ ≤ (1 / 2) * (K * (AddCircle.Sobolev.derivWeight T 2 l ^ 2 *
          (2 * (AddCircle.Sobolev.cosCoeff T 2 l f.1.1 ^ 2 +
                AddCircle.Sobolev.sinCoeff T 2 l f.2.1 ^ 2)))) := by
        have hC₀ : 0 ≤ C₀ ^ 2 := sq_nonneg _
        have hK : 0 ≤ K := by dsimp only [K]; positivity
        have h1 : C₀ ^ 2 * ((1 + ((l : ℝ) / R) ^ 2 + ((l : ℝ) / R) ^ 4) / (l : ℝ) ^ 4) ≤ K :=
          mul_le_mul_of_nonneg_left hpoly_div hC₀
        have h2 : AddCircle.Sobolev.derivWeight T 2 l ^ 2 *
              (|AddCircle.Sobolev.cosCoeff T 2 l f.1.1| +
               |AddCircle.Sobolev.sinCoeff T 2 l f.2.1|) ^ 2 ≤
            AddCircle.Sobolev.derivWeight T 2 l ^ 2 *
              (2 * (AddCircle.Sobolev.cosCoeff T 2 l f.1.1 ^ 2 +
                    AddCircle.Sobolev.sinCoeff T 2 l f.2.1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
        have h3 := mul_le_mul h1 h2 (by positivity) hK
        linarith
    _ = K * ((AddCircle.Sobolev.derivWeight T 2 l *
              AddCircle.Sobolev.cosCoeff T 2 l f.1.1) ^ 2 +
            (AddCircle.Sobolev.derivWeight T 2 l *
              AddCircle.Sobolev.sinCoeff T 2 l f.2.1) ^ 2) := by ring

private lemma memℓp_preimageCosRealSeq {k : ℕ} (hk : 2 ≤ k) (f : BifurcationCodom R) :
    Memℓp (preimageCosRealSeq R (k := k) f) 2 := by
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofNat, summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff 1]
    have hsum := summable_preimage_sq_aux R hk f
      (fun j hjk ↦ (abs_preimageCoeff_le R hk f hjk).1)
    refine hsum.congr fun j ↦ ?_
    calc ((AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 (j + 1) / Real.sqrt 2) *
          preimageCosCoeff R (k := k) f (j + 1)) ^ 2
        = |(AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 (j + 1) / Real.sqrt 2) *
            preimageCosCoeff R (k := k) f (j + 1)| ^ 2 := (sq_abs _).symm
      _ = ‖preimageCosRealSeq R (k := k) f ((j + 1 : ℕ) : ℤ)‖ ^ (2 : ℝ) := by
          simp [preimageCosRealSeq, abs_div]
  · rw [← summable_nat_add_iff 1]
    refine (summable_zero (α := ℝ)).congr fun j ↦ ?_
    have hneg : -((j + 1 : ℕ) : ℤ) = Int.negSucc j := rfl
    rw [hneg]
    simp [preimageCosRealSeq]

private lemma memℓp_preimageSinRealSeq {k : ℕ} (hk : 2 ≤ k) (f : BifurcationCodom R) :
    Memℓp (preimageSinRealSeq R (k := k) f) 2 := by
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofNat, summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine (summable_zero (α := ℝ)).congr fun n ↦ ?_
    simp [preimageSinRealSeq]
  · rw [← summable_nat_add_iff 1]
    have hsum := summable_preimage_sq_aux R hk f
      (fun j hjk ↦ (abs_preimageCoeff_le R hk f hjk).2)
    refine hsum.congr fun j ↦ ?_
    calc ((AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 (j + 1) / Real.sqrt 2) *
          preimageSinCoeff R (k := k) f (j + 1)) ^ 2
        = |(AddCircle.Sobolev.derivWeight (filamentPeriod R) 4 (j + 1) / Real.sqrt 2) *
            preimageSinCoeff R (k := k) f (j + 1)| ^ 2 := (sq_abs _).symm
      _ = ‖preimageSinRealSeq R (k := k) f (-((j + 1 : ℕ) : ℤ))‖ ^ (2 : ℝ) := by
          have hneg : -((j + 1 : ℕ) : ℤ) = Int.negSucc j := rfl
          rw [hneg]
          simp [preimageSinRealSeq, abs_div]

private lemma exists_preimage_linearizedOp_of_inner_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {f : BifurcationCodom R} (horth : nullModeDualCLM R k f = 0) :
    ∃ q : BifurcationState R, linearizedOp R (criticalAngVel R k) q = f := by
  let T := filamentPeriod R
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.2 hk
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  let y_lp : lp (fun _ : ℤ ↦ ℝ) 2 :=
    ⟨preimageCosRealSeq R (k := k) f, memℓp_preimageCosRealSeq R hk f⟩
  let z_lp : lp (fun _ : ℤ ↦ ℝ) 2 :=
    ⟨preimageSinRealSeq R (k := k) f, memℓp_preimageSinRealSeq R hk f⟩
  let v_raw : Sobolev T 4 := (AddCircle.Sobolev.toRealℓ2 T 4).symm y_lp
  let w_raw : Sobolev T 4 := (AddCircle.Sobolev.toRealℓ2 T 4).symm z_lp
  have hv_zero : v_raw.coeff 0 = 0 := by
    rw [AddCircle.Sobolev.coeff_toRealℓ2_symm_zero]; simp [y_lp, preimageCosRealSeq]
  have hw_zero : w_raw.coeff 0 = 0 := by
    rw [AddCircle.Sobolev.coeff_toRealℓ2_symm_zero]; simp [z_lp, preimageSinRealSeq]
  have hv_sin (l : ℕ) (hl : 1 ≤ l) : AddCircle.Sobolev.sinCoeff T 4 l v_raw = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [AddCircle.Sobolev.sinCoeff_apply, AddCircle.Sobolev.coeff_toRealℓ2_symm_nat_succ]
    simp [y_lp, preimageCosRealSeq]
  have hw_cos (l : ℕ) (hl : 1 ≤ l) : AddCircle.Sobolev.cosCoeff T 4 l w_raw = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [AddCircle.Sobolev.cosCoeff_apply, AddCircle.Sobolev.coeff_toRealℓ2_symm_nat_succ]
    simp [z_lp, preimageSinRealSeq]
  have hv_cos (l : ℕ) (hl : 1 ≤ l) :
      AddCircle.Sobolev.cosCoeff T 4 l v_raw = preimageCosCoeff R (k := k) f l := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have hw_ne : AddCircle.Sobolev.derivWeight T 4 (j + 1) ≠ 0 :=
      (AddCircle.Sobolev.derivWeight_pos T 4 (j + 1)).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [AddCircle.Sobolev.cosCoeff_apply, AddCircle.Sobolev.coeff_toRealℓ2_symm_nat_succ]
    change 2 * (((AddCircle.Sobolev.derivWeight T 4 (j + 1) / Real.sqrt 2) *
        preimageCosCoeff R (k := k) f (j + 1)) /
      (Real.sqrt 2 * AddCircle.Sobolev.derivWeight T 4 (j + 1))) = _
    calc 2 * (((AddCircle.Sobolev.derivWeight T 4 (j + 1) / Real.sqrt 2) *
          preimageCosCoeff R (k := k) f (j + 1)) /
        (Real.sqrt 2 * AddCircle.Sobolev.derivWeight T 4 (j + 1)))
        = (2 / Real.sqrt 2 ^ 2) * preimageCosCoeff R (k := k) f (j + 1) := by field_simp
      _ = preimageCosCoeff R (k := k) f (j + 1) := by rw [hsq2]; ring
  have hw_sin (l : ℕ) (hl : 1 ≤ l) :
      AddCircle.Sobolev.sinCoeff T 4 l w_raw = preimageSinCoeff R (k := k) f l := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have hw_ne : AddCircle.Sobolev.derivWeight T 4 (j + 1) ≠ 0 :=
      (AddCircle.Sobolev.derivWeight_pos T 4 (j + 1)).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [AddCircle.Sobolev.sinCoeff_apply, AddCircle.Sobolev.coeff_toRealℓ2_symm_nat_succ]
    change -2 * -(((AddCircle.Sobolev.derivWeight T 4 (j + 1) / Real.sqrt 2) *
        preimageSinCoeff R (k := k) f (j + 1)) /
      (Real.sqrt 2 * AddCircle.Sobolev.derivWeight T 4 (j + 1))) = _
    calc -2 * -(((AddCircle.Sobolev.derivWeight T 4 (j + 1) / Real.sqrt 2) *
          preimageSinCoeff R (k := k) f (j + 1)) /
        (Real.sqrt 2 * AddCircle.Sobolev.derivWeight T 4 (j + 1)))
        = (2 / Real.sqrt 2 ^ 2) * preimageSinCoeff R (k := k) f (j + 1) := by field_simp
      _ = preimageSinCoeff R (k := k) f (j + 1) := by rw [hsq2]; ring
  let vPerp : XEvenDot R := ⟨v_raw,
    AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff_meanCLM_and_sinCoeff.2
      ⟨AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.1
        (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.2 hv_zero), hv_sin⟩⟩
  let w : XOdd R := ⟨w_raw,
    AddCircle.Sobolev.mem_oddSubmodule_iff_meanCLM_and_cosCoeff.2
      ⟨AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.1
        (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.2 hw_zero), hw_cos⟩⟩
  refine ⟨(vPerp, w), ?_⟩
  rw [nullModeDualCLM_apply R hk1, mul_eq_zero] at horth
  have hmode_k : (k : ℝ) * AddCircle.Sobolev.cosCoeff T 2 k f.1.1 +
      Real.sqrt ((k : ℝ) ^ 2 - 1) * AddCircle.Sobolev.sinCoeff T 2 k f.2.1 = 0 :=
    horth.resolve_left (period_half_mul_derivWeightSq_pos R k).ne'
  have hsq_k : Real.sqrt ((k : ℝ) ^ 2 - 1) ^ 2 = (k : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hk_sub_ne : (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hsqrt_k_ne : Real.sqrt ((k : ℝ) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hcomp_eq (l : ℕ) (hl : 1 ≤ l) :
      AddCircle.Sobolev.cosCoeff T 2 l (linearizedOp R (criticalAngVel R k) (vPerp, w)).1.1 =
        AddCircle.Sobolev.cosCoeff T 2 l f.1.1 ∧
      AddCircle.Sobolev.sinCoeff T 2 l (linearizedOp R (criticalAngVel R k) (vPerp, w)).2.1 =
        AddCircle.Sobolev.sinCoeff T 2 l f.2.1 := by
    have hl0 : l ≠ 0 := by omega
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl0
    have hm0 := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) l (vPerp, w)) 0
    have hm1 := congrFun (modeMatrix_mulVec_coeff R (criticalAngVel R k) l (vPerp, w)) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeMatrix_def,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
    rw [← hm0, ← hm1]
    change (((l : ℝ) ^ 2 - 1) / R ^ 2) * AddCircle.Sobolev.cosCoeff T 4 l v_raw +
          -(l : ℝ) * criticalAngVel R k * AddCircle.Sobolev.sinCoeff T 4 l w_raw = _ ∧
        -(l : ℝ) * criticalAngVel R k * AddCircle.Sobolev.cosCoeff T 4 l v_raw +
          ((l : ℝ) ^ 2 / R ^ 2) * AddCircle.Sobolev.sinCoeff T 4 l w_raw = _
    rw [hv_cos l hl, hw_sin l hl]
    by_cases hlk : l = k
    · subst hlk
      simp only [preimageCosCoeff, preimageSinCoeff, hl0, ↓reduceIte, criticalAngVel_def]
      refine ⟨?_, ?_⟩
      · dsimp only [T]; field_simp; ring
      · have hsin_k : AddCircle.Sobolev.sinCoeff T 2 l f.2.1 =
            -((l : ℝ) * AddCircle.Sobolev.cosCoeff T 2 l f.1.1) / Real.sqrt ((l : ℝ) ^ 2 - 1) := by
          rw [eq_div_iff hsqrt_k_ne]; linarith
        rw [hsin_k]
        calc -(l : ℝ) * (Real.sqrt ((l : ℝ) ^ 2 - 1) / R ^ 2) *
              (R ^ 2 / ((l : ℝ) ^ 2 - 1) * AddCircle.Sobolev.cosCoeff T 2 l f.1.1) +
            ((l : ℝ) ^ 2 / R ^ 2) * 0
            = -(l : ℝ) * Real.sqrt ((l : ℝ) ^ 2 - 1) *
                AddCircle.Sobolev.cosCoeff T 2 l f.1.1 / ((l : ℝ) ^ 2 - 1) := by
              field_simp; ring
          _ = -(l : ℝ) * Real.sqrt ((l : ℝ) ^ 2 - 1) *
                AddCircle.Sobolev.cosCoeff T 2 l f.1.1 / Real.sqrt ((l : ℝ) ^ 2 - 1) ^ 2 := by
              rw [hsq_k]
          _ = -((l : ℝ) * AddCircle.Sobolev.cosCoeff T 2 l f.1.1) /
                Real.sqrt ((l : ℝ) ^ 2 - 1) := by
              field_simp
    · simp only [preimageCosCoeff, preimageSinCoeff, hl0, hlk, ↓reduceIte]
      have hdiff : (l : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
        intro h0
        have h1 : ((l : ℝ) - (k : ℝ)) * ((l : ℝ) + (k : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.1 h1 with hsub | hadd
        · exact hlk (Nat.cast_injective (sub_eq_zero.1 hsub))
        · have : (0 : ℝ) < (l : ℝ) + (k : ℝ) := by positivity
          linarith
      have hdet : (((l : ℝ) ^ 2 - 1) * (l : ℝ) ^ 2 -
          (l : ℝ) ^ 2 * (R ^ 4 * criticalAngVel R k ^ 2)) =
          (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
        rw [criticalAngVel_sq R hk1]; field_simp; ring
      refine ⟨?_, ?_⟩
      · calc (((l : ℝ) ^ 2 - 1) / R ^ 2) *
              (R ^ 2 / ((l : ℝ) ^ 2 - (k : ℝ) ^ 2) * AddCircle.Sobolev.cosCoeff T 2 l f.1.1 +
                R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
                  AddCircle.Sobolev.sinCoeff T 2 l f.2.1) +
            -(l : ℝ) * criticalAngVel R k *
              (R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
                  AddCircle.Sobolev.cosCoeff T 2 l f.1.1 +
                R ^ 2 * ((l : ℝ) ^ 2 - 1) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
                  AddCircle.Sobolev.sinCoeff T 2 l f.2.1)
            = ((((l : ℝ) ^ 2 - 1) * (l : ℝ) ^ 2 -
                (l : ℝ) ^ 2 * (R ^ 4 * criticalAngVel R k ^ 2)) /
                ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
              AddCircle.Sobolev.cosCoeff T 2 l f.1.1 := by field_simp; ring
          _ = AddCircle.Sobolev.cosCoeff T 2 l f.1.1 := by rw [hdet]; field_simp
      · calc -(l : ℝ) * criticalAngVel R k *
              (R ^ 2 / ((l : ℝ) ^ 2 - (k : ℝ) ^ 2) * AddCircle.Sobolev.cosCoeff T 2 l f.1.1 +
                R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
                  AddCircle.Sobolev.sinCoeff T 2 l f.2.1) +
            ((l : ℝ) ^ 2 / R ^ 2) *
              (R ^ 4 * criticalAngVel R k / ((l : ℝ) * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
                  AddCircle.Sobolev.cosCoeff T 2 l f.1.1 +
                R ^ 2 * ((l : ℝ) ^ 2 - 1) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
                  AddCircle.Sobolev.sinCoeff T 2 l f.2.1)
            = ((((l : ℝ) ^ 2 - 1) * (l : ℝ) ^ 2 -
                (l : ℝ) ^ 2 * (R ^ 4 * criticalAngVel R k ^ 2)) /
                ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
              AddCircle.Sobolev.sinCoeff T 2 l f.2.1 := by field_simp; ring
          _ = AddCircle.Sobolev.sinCoeff T 2 l f.2.1 := by rw [hdet]; field_simp
  refine Prod.ext (Subtype.ext (AddCircle.Sobolev.ext_coeff fun n ↦ ?_))
    (Subtype.ext (AddCircle.Sobolev.ext_coeff fun n ↦ ?_))
  · have hu := AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff_meanCLM_and_sinCoeff.1
      (linearizedOp R (criticalAngVel R k) (vPerp, w)).1.2
    have hf := AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff_meanCLM_and_sinCoeff.1 f.1.2
    match n with
    | Int.ofNat 0 =>
      change (linearizedOp R (criticalAngVel R k) (vPerp, w)).1.1.coeff 0 = f.1.1.coeff 0
      rw [AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
            (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2 hu.1),
          AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
            (AddCircle.Sobolev.mem_zeroMeanSubmodule_iff.2 hf.1)]
    | Int.ofNat (j + 1) =>
      change (linearizedOp R (criticalAngVel R k) (vPerp, w)).1.1.coeff (j + 1 : ℕ) =
        f.1.1.coeff (j + 1 : ℕ)
      have hc := (hcomp_eq (j + 1) (Nat.succ_pos j)).1
      have hs := (hu.2 (j + 1) (Nat.succ_pos j)).trans (hf.2 (j + 1) (Nat.succ_pos j)).symm
      rw [AddCircle.Sobolev.cosCoeff_apply, AddCircle.Sobolev.cosCoeff_apply] at hc
      rw [AddCircle.Sobolev.sinCoeff_apply, AddCircle.Sobolev.sinCoeff_apply] at hs
      exact Complex.ext (by linarith) (by linarith)
    | Int.negSucc j =>
      rw [(by omega : (Int.negSucc j : ℤ) = -((j + 1 : ℕ) : ℤ)),
        AddCircle.Sobolev.mem_evenSubmodule_iff_coeff_neg.1
          (AddCircle.Sobolev.mem_evenSubmodule_iff.2
            (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1
              (linearizedOp R (criticalAngVel R k) (vPerp, w)).1.2).1),
        AddCircle.Sobolev.mem_evenSubmodule_iff_coeff_neg.1
          (AddCircle.Sobolev.mem_evenSubmodule_iff.2
            (AddCircle.Sobolev.mem_evenZeroMeanSubmodule_iff.1 f.1.2).1)]
      have hc := (hcomp_eq (j + 1) (Nat.succ_pos j)).1
      have hs := (hu.2 (j + 1) (Nat.succ_pos j)).trans (hf.2 (j + 1) (Nat.succ_pos j)).symm
      rw [AddCircle.Sobolev.cosCoeff_apply, AddCircle.Sobolev.cosCoeff_apply] at hc
      rw [AddCircle.Sobolev.sinCoeff_apply, AddCircle.Sobolev.sinCoeff_apply] at hs
      exact Complex.ext (by linarith) (by linarith)
  · have hu := AddCircle.Sobolev.mem_oddSubmodule_iff_meanCLM_and_cosCoeff.1
      (linearizedOp R (criticalAngVel R k) (vPerp, w)).2.2
    have hf := AddCircle.Sobolev.mem_oddSubmodule_iff_meanCLM_and_cosCoeff.1 f.2.2
    match n with
    | Int.ofNat 0 =>
      change (linearizedOp R (criticalAngVel R k) (vPerp, w)).2.1.coeff 0 = f.2.1.coeff 0
      rw [AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
            (AddCircle.Sobolev.oddSubmodule_le_zeroMeanSubmodule
              (linearizedOp R (criticalAngVel R k) (vPerp, w)).2.2),
          AddCircle.Sobolev.mem_zeroMeanSubmodule_iff_coeff_zero.1
            (AddCircle.Sobolev.oddSubmodule_le_zeroMeanSubmodule f.2.2)]
    | Int.ofNat (j + 1) =>
      change (linearizedOp R (criticalAngVel R k) (vPerp, w)).2.1.coeff (j + 1 : ℕ) =
        f.2.1.coeff (j + 1 : ℕ)
      have hc := (hu.2 (j + 1) (Nat.succ_pos j)).trans (hf.2 (j + 1) (Nat.succ_pos j)).symm
      have hs := (hcomp_eq (j + 1) (Nat.succ_pos j)).2
      rw [AddCircle.Sobolev.cosCoeff_apply, AddCircle.Sobolev.cosCoeff_apply] at hc
      rw [AddCircle.Sobolev.sinCoeff_apply, AddCircle.Sobolev.sinCoeff_apply] at hs
      exact Complex.ext (by linarith) (by linarith)
    | Int.negSucc j =>
      rw [(by omega : (Int.negSucc j : ℤ) = -((j + 1 : ℕ) : ℤ)),
        AddCircle.Sobolev.mem_oddSubmodule_iff_coeff_neg.1
          (linearizedOp R (criticalAngVel R k) (vPerp, w)).2.2,
        AddCircle.Sobolev.mem_oddSubmodule_iff_coeff_neg.1 f.2.2]
      congr 1
      have hc := (hu.2 (j + 1) (Nat.succ_pos j)).trans (hf.2 (j + 1) (Nat.succ_pos j)).symm
      have hs := (hcomp_eq (j + 1) (Nat.succ_pos j)).2
      rw [AddCircle.Sobolev.cosCoeff_apply, AddCircle.Sobolev.cosCoeff_apply] at hc
      rw [AddCircle.Sobolev.sinCoeff_apply, AddCircle.Sobolev.sinCoeff_apply] at hs
      exact Complex.ext (by linarith) (by linarith)

/-- **Range characterization**: for every wavenumber $k \ge 2$,
$\mathrm{ran}\,\mathcal{L}_{\Omega_k} = \ker\langle\,\cdot\,,\Phi_k\rangle_{H^2}$ in
$\dot{Y}_{\mathrm{even}} \times Y_{\mathrm{odd}}$. -/
theorem range_linearizedOp_criticalAngVel {k : ℕ} (hk : 2 ≤ k) :
    (linearizedOp R (criticalAngVel R k)).range =
      LinearMap.ker (nullModeDualCLM R k).toLinearMap := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨?_, exists_preimage_linearizedOp_of_inner_eq_zero R hk⟩
  rintro ⟨q, rfl⟩
  exact inner_linearizedOp_nullModeGenerator R (by omega : 1 ≤ k) q

/-- Exact transversality inner product (`arXiv_Manuscript.tex:1404-1407`):
$\langle \mathcal{L}'_{\Omega_k}\Phi_k, \Phi_k \rangle_{H^2} =
-2\pi R k^2\sqrt{k^2 - 1}\bigl(1 + \frac{k^2}{R^2} + \frac{k^4}{R^4}\bigr)$. -/
theorem inner_linearizedOpDeriv_nullModeGenerator {k : ℕ} (hk : 1 ≤ k) :
    nullModeDualCLM R k (linearizedOpDeriv R (nullModeGenerator R k)) =
      -2 * Real.pi * R * (k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) ^ 2 - 1) *
        (1 + (k : ℝ) ^ 2 / R ^ 2 + (k : ℝ) ^ 4 / R ^ 4) := by
  have hk0 : k ≠ 0 := by omega
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hquot : 2 * Real.pi * (k : ℝ) / filamentPeriod R = (k : ℝ) / R := by
    rw [filamentPeriod_def]; field_simp
  have hd1 := congrArg Prod.fst
    (linearizedOpDeriv_apply_val R (nullModeGenerator R k).1 (nullModeGenerator R k).2)
  have hd2 := congrArg Prod.snd
    (linearizedOpDeriv_apply_val R (nullModeGenerator R k).1 (nullModeGenerator R k).2)
  dsimp only at hd1 hd2
  have hc_cos : AddCircle.Sobolev.cosCoeff (filamentPeriod R) 2 k
      (linearizedOpDeriv R (nullModeGenerator R k)).1.1 =
      -(k : ℝ) * Real.sqrt ((k : ℝ) ^ 2 - 1) := by
    rw [hd1, map_neg, map_smul, smul_eq_mul, AddCircle.Sobolev.cosCoeff_inclusion,
      AddCircle.Sobolev.cosCoeff_derivCLM, hquot, nullModeGenerator_def_of_one_le R hk]
    simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_sinModeOdd, map_smul,
      smul_eq_mul, AddCircle.Sobolev.sinCoeff_sinMode, ↓reduceIte, hk0, mul_one]
    field_simp
  have hc_sin : AddCircle.Sobolev.sinCoeff (filamentPeriod R) 2 k
      (linearizedOpDeriv R (nullModeGenerator R k)).2.1 = -(k : ℝ) ^ 2 := by
    rw [hd2, map_smul, smul_eq_mul, AddCircle.Sobolev.sinCoeff_inclusion,
      AddCircle.Sobolev.sinCoeff_derivCLM, hquot, nullModeGenerator_def_of_one_le R hk]
    simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_cosModeEvenZeroMean, map_smul,
      smul_eq_mul, AddCircle.Sobolev.cosCoeff_cosMode, ↓reduceIte, hk0, mul_one]
    field_simp
  rw [nullModeDualCLM_apply R hk, period_half_mul_derivWeightSq_two R k, hc_cos, hc_sin]
  ring

private lemma existsUnique_dual_linearizedOp_criticalAngVel {k : ℕ} (hk : 2 ≤ k) :
    ∃! ℓ₀ : BifurcationCodom R →L[ℝ] ℝ,
      LinearMap.ker (ℓ₀ : BifurcationCodom R →ₗ[ℝ] ℝ) =
        (linearizedOp R (criticalAngVel R k)).range ∧
      ℓ₀ (linearizedOpDeriv R (nullModeGenerator R k)) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.2 hk
  have hR_pos : 0 < R := Fact.out
  let c : ℝ := nullModeDualCLM R k (linearizedOpDeriv R (nullModeGenerator R k))
  have hc_ne : c ≠ 0 := by
    change nullModeDualCLM R k (linearizedOpDeriv R (nullModeGenerator R k)) ≠ 0
    rw [inner_linearizedOpDeriv_nullModeGenerator R hk1]
    have hsqrt : 0 < Real.sqrt ((k : ℝ) ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    have hpoly : 0 < 1 + (k : ℝ) ^ 2 / R ^ 2 + (k : ℝ) ^ 4 / R ^ 4 := by positivity
    have hprod : 0 < 2 * Real.pi * R * (k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) ^ 2 - 1) *
        (1 + (k : ℝ) ^ 2 / R ^ 2 + (k : ℝ) ^ 4 / R ^ 4) := by positivity
    linarith
  let ℓ₀ : BifurcationCodom R →L[ℝ] ℝ := c⁻¹ • nullModeDualCLM R k
  have hℓ₀_ker : LinearMap.ker (ℓ₀ : BifurcationCodom R →ₗ[ℝ] ℝ) =
      (linearizedOp R (criticalAngVel R k)).range := by
    ext y
    rw [range_linearizedOp_criticalAngVel R hk]
    simp only [ℓ₀, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul,
      mul_eq_zero, inv_eq_zero, or_iff_right hc_ne]
  have hℓ₀_val : ℓ₀ (linearizedOpDeriv R (nullModeGenerator R k)) = 1 := by
    simp only [ℓ₀, smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hc_ne
  refine ⟨ℓ₀, ⟨hℓ₀_ker, hℓ₀_val⟩, fun ℓ ⟨hℓ_ker, hℓ_val⟩ ↦ ?_⟩
  refine ContinuousLinearMap.ext fun y ↦ ?_
  let y₁ : BifurcationCodom R := linearizedOpDeriv R (nullModeGenerator R k)
  have hsub_mem : y - (ℓ₀ y) • y₁ ∈ LinearMap.ker (ℓ : BifurcationCodom R →ₗ[ℝ] ℝ) := by
    rw [hℓ_ker, ← hℓ₀_ker]
    change ℓ₀ (y - (ℓ₀ y) • y₁) = 0
    rw [map_sub, map_smul, hℓ₀_val, smul_eq_mul, mul_one, sub_self]
  change ℓ (y - (ℓ₀ y) • y₁) = 0 at hsub_mem
  rw [map_sub, map_smul, hℓ_val, smul_eq_mul, mul_one, sub_eq_zero] at hsub_mem
  exact hsub_mem

/-- Closed range of $\mathcal{L}_{\Omega_k}$ for $k \ge 2$ (**Lemma 3.2 (2)**). -/
theorem isClosed_range_linearizedOp_criticalAngVel {k : ℕ} (hk : 2 ≤ k) :
    IsClosed ((linearizedOp R (criticalAngVel R k)).range : Set (BifurcationCodom R)) :=
  ((Bifurcation.isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
      (linearizedOp R (criticalAngVel R k)) (linearizedOpDeriv R (nullModeGenerator R k))).2
    (existsUnique_dual_linearizedOp_criticalAngVel R hk)).1

/-- Codimension-one range of $\mathcal{L}_{\Omega_k}$ for $k \ge 2$ (**Lemma 3.2 (2)**). -/
theorem rank_quotient_range_linearizedOp_criticalAngVel {k : ℕ} (hk : 2 ≤ k) :
    Module.rank ℝ (BifurcationCodom R ⧸ (linearizedOp R (criticalAngVel R k)).range) = 1 :=
  ((Bifurcation.isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
      (linearizedOp R (criticalAngVel R k)) (linearizedOpDeriv R (nullModeGenerator R k))).2
    (existsUnique_dual_linearizedOp_criticalAngVel R hk)).2.1

/-- Spectral transversality
$\mathcal{L}'_{\Omega_k}\Phi_k \notin \mathrm{ran}\,\mathcal{L}_{\Omega_k}$ for $k \ge 2$
(**Lemma 3.2 (3)**). -/
theorem linearizedOpDeriv_nullModeGenerator_not_mem_range {k : ℕ} (hk : 2 ≤ k) :
    linearizedOpDeriv R (nullModeGenerator R k) ∉
      (linearizedOp R (criticalAngVel R k)).range :=
  ((Bifurcation.isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
      (linearizedOp R (criticalAngVel R k)) (linearizedOpDeriv R (nullModeGenerator R k))).2
    (existsUnique_dual_linearizedOp_criticalAngVel R hk)).2.2

/-- **Lemma 3.2**: for every wavenumber $k \ge 2$, the reduced bifurcation
operator $\mathcal{G}$ satisfies the Crandall–Rabinowitz simple-eigenvalue condition
`Bifurcation.IsCrandallRabinowitzAt` at $(\Omega_k, 0)$ with kernel generator $\Phi_k$. -/
theorem isCrandallRabinowitzAt_reducedOp {k : ℕ} (hk : 2 ≤ k) :
    Bifurcation.IsCrandallRabinowitzAt (reducedOp R (criticalAngVel R k)) (criticalAngVel R k)
      (nullModeGenerator R k) := by
  let Ω₀ := criticalAngVel R k
  have hmem := mem_elimImplicitDomain_trivial R Ω₀
  have hcd : ContDiffAt ℝ 2 (reducedOp R Ω₀) (Ω₀, 0) :=
    ((contDiffOn_reducedOp R Ω₀).contDiffAt
      ((isOpen_elimImplicitDomain R Ω₀).mem_nhds hmem)).of_le (by simp)
  have hsp : _root_.spatialFDeriv (𝕜 := ℝ) (reducedOp R Ω₀) 0 Ω₀ = linearizedOp R Ω₀ :=
    spatialFDeriv_reducedOp_eq_linearizedOp R hmem
  have hd : _root_.deriv (_root_.spatialFDeriv (𝕜 := ℝ) (reducedOp R Ω₀) 0) Ω₀ =
      linearizedOpDeriv R := by
    have hev : _root_.spatialFDeriv (𝕜 := ℝ) (reducedOp R Ω₀) 0 =ᶠ[𝓝 Ω₀] linearizedOp R := by
      have hnhds : ∀ᶠ Ω in 𝓝 Ω₀, (Ω, (0 : BifurcationState R)) ∈ elimImplicitDomain R Ω₀ :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          ((isOpen_elimImplicitDomain R Ω₀).mem_nhds hmem)
      filter_upwards [hnhds] with Ω hΩ
      exact spatialFDeriv_reducedOp_eq_linearizedOp R hΩ
    rw [hev.deriv_eq, (hasDerivAt_linearizedOp R Ω₀).deriv]
  refine ⟨hcd, reducedOp_trivial R Ω₀, nullModeGenerator_ne_zero R hk, ?_, ?_, ?_, ?_⟩
  · rw [hsp]; exact ker_linearizedOp_criticalAngVel R hk
  · rw [hsp]; exact isClosed_range_linearizedOp_criticalAngVel R hk
  · rw [hsp]; exact rank_quotient_range_linearizedOp_criticalAngVel R hk
  · rw [hd, hsp]; exact linearizedOpDeriv_nullModeGenerator_not_mem_range R hk

/-- **Lemma 3.2 (1)**: $\mathcal{L}_{\Omega_k}$ is a Fredholm operator
of index $0$ for every integer $k \ge 2$. -/
theorem isFredholm_linearizedOp_criticalAngVel {k : ℕ} (hk : 2 ≤ k) :
    (linearizedOp R (criticalAngVel R k)).IsFredholm := by
  have hf := (isCrandallRabinowitzAt_reducedOp R hk).isFredholm
  rwa [spatialFDeriv_reducedOp_eq_linearizedOp R
    (mem_elimImplicitDomain_trivial R (criticalAngVel R k))] at hf

end CrandallRabinowitzLemma

/-! ### 2. Bifurcating Axial Screw Branch and Lyapunov Instability (Theorem 1.1) -/

section MainTheorem

variable (R : ℝ) [Fact (0 < R)]

private lemma meanCLM_mulCLM_cosMode_self {T : ℝ} [Fact (0 < T)] {k : ℕ} (hk : 1 ≤ k) :
    AddCircle.Sobolev.meanCLM T 2
      (AddCircle.Sobolev.mulCLM T (by decide : 1 ≤ 2)
        (AddCircle.Sobolev.cosMode T 2 k) (AddCircle.Sobolev.cosMode T 2 k)) = 1 / 2 := by
  have hk0 : k ≠ 0 := by omega
  have hk_ne : (k : ℤ) ≠ -(k : ℤ) := by omega
  rw [AddCircle.Sobolev.meanCLM_def, AddCircle.Sobolev.coeff_mulCLM]
  have hsum : (∑' n : ℤ, (AddCircle.Sobolev.cosMode T 2 k).coeff (0 - n) *
      (AddCircle.Sobolev.cosMode T 2 k).coeff n) =
      ∑ n ∈ ({(k : ℤ), -(k : ℤ)} : Finset ℤ),
        (AddCircle.Sobolev.cosMode T 2 k).coeff (0 - n) *
          (AddCircle.Sobolev.cosMode T 2 k).coeff n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [AddCircle.Sobolev.coeff_cosMode, hn.1, hn.2]
  rw [hsum, Finset.sum_pair hk_ne]
  simp [AddCircle.Sobolev.coeff_cosMode, hk_ne]
  norm_num

private def normalCorrTerm (vPerp : XEvenDot R) (w : XOdd R) : ℝ :=
  Sobolev.meanCLM (filamentPeriod R) 2
    (Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
      (Sobolev.inclusion (by decide : 2 ≤ 4) vPerp.1)
      (Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM (filamentPeriod R) w.1)))

private lemma normalCorrTerm_smul (c : ℝ) (vPerp : XEvenDot R) (w : XOdd R) :
    normalCorrTerm R (c • vPerp) (c • w) = (c * c) * normalCorrTerm R vPerp w := by
  simp only [normalCorrTerm, Submodule.coe_smul_of_tower, map_smul, smul_apply, smul_eq_mul]
  ring

private lemma continuous_normalCorrTerm :
    Continuous fun p : BifurcationState R ↦ normalCorrTerm R p.1 p.2 := by
  let M₂ := Sobolev.mulCLM (filamentPeriod R) (by decide : 1 ≤ 2)
  have h1 : Continuous fun p : BifurcationState R ↦
      Sobolev.inclusion (by decide : 2 ≤ 4) p.1.1 :=
    (Sobolev.inclusion (by decide : 2 ≤ 4)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun p : BifurcationState R ↦
      Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM (filamentPeriod R) p.2.1) :=
    ((Sobolev.inclusion (by decide : 2 ≤ 3)).comp
      (Sobolev.derivCLM (filamentPeriod R))).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  exact (Sobolev.meanCLM (filamentPeriod R) 2).continuous.comp
    (M₂.isBoundedBilinearMap.continuous.comp (h1.prodMk h2))

private lemma normalCorrTerm_nullModeGenerator {k : ℕ} (hk : 1 ≤ k) :
    normalCorrTerm R (nullModeGenerator R k).1 (nullModeGenerator R k).2 =
      (k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) ^ 2 - 1) / (2 * R) := by
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hquot : 2 * Real.pi * (k : ℝ) / filamentPeriod R = (k : ℝ) / R := by
    rw [filamentPeriod_def]; field_simp
  rw [normalCorrTerm, nullModeGenerator_def_of_one_le R hk]
  simp only [Submodule.coe_smul_of_tower, AddCircle.Sobolev.coe_cosModeEvenZeroMean,
    AddCircle.Sobolev.coe_sinModeOdd, map_smul, smul_apply,
    AddCircle.Sobolev.inclusion_cosMode, AddCircle.Sobolev.derivCLM_sinMode, hquot,
    smul_eq_mul, meanCLM_mulCLM_cosMode_self hk]
  ring

/-- **Main Theorem 1.1**: for every radius $R > 0$ and integer wavenumber
$k \ge 2$ with critical angular velocity $\Omega_k = \sqrt{k^2 - 1}/R^2$, there exist
$\varepsilon_k > 0$ and a smooth family
$(-\varepsilon_k, \varepsilon_k) \ni \lambda \mapsto (\Omega^\lambda, \bm{y}^\lambda, c^\lambda,
V^\lambda) \in \mathbb{R} \times H^4(\mathbb{T})^3 \times \mathbb{R} \times \mathbb{R}$
with $(\Omega^0, \bm{y}^0, c^0, V^0) = (\Omega_k, \bm{x}_0^R, -R\Omega_k, 1/R)$ generating axial
screw motions $\bm{x}^{(\lambda)}$ from $\bm{x}^{(0)} = \bm{x}^R$ such that:
1. $\mathrm{dist}(\bm{x}^{(\lambda)}(t), \Sigma) \le C|\lambda|$
   for all $\lambda \in (-\varepsilon_k, \varepsilon_k)$ and $t \ge 0$;
2. $V^\lambda = \frac{1}{R} - \frac{k^2(k^2 - 1)}{2R^3}\lambda^2 +
   o(\lambda^2)$ as $\lambda \to 0$, and for every $\lambda \in (-\varepsilon_k, \varepsilon_k)
   \setminus \{0\}$ there exist $\gamma, t_0 > 0$ with
   $|\bm{x}^{(\lambda)}(s, t) - \bm{x}^R(s, t)| \ge \gamma t$ for all $(s, t) \in \mathbb{T} \times
   [t_0, \infty)$. -/
theorem lyapunov_unstable_axial_screw_bifurcation {k : ℕ} (hk : 2 ≤ k) :
    ∃ (ε_k : ℝ) (Ω_curve : ℝ → ℝ) (y_curve : ℝ → FilamentSobolev R 4)
      (c_curve : ℝ → ℝ) (V_curve : ℝ → ℝ),
      0 < ε_k ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ω_curve (Ioo (-ε_k) ε_k) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) y_curve (Ioo (-ε_k) ε_k) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c_curve (Ioo (-ε_k) ε_k) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) V_curve (Ioo (-ε_k) ε_k) ∧
      (Ω_curve 0, y_curve 0, c_curve 0, V_curve 0) =
        (criticalAngVel R k, circleProfile R 4, -R * criticalAngVel R k, 1 / R) ∧
      screwMotion R (Ω_curve 0) (y_curve 0) (c_curve 0) (V_curve 0) = circularFilament R ∧
      (∀ lam ∈ Ioo (-ε_k) ε_k,
        IsAxialScrewMotion R
          (screwMotion R (Ω_curve lam) (y_curve lam) (c_curve lam) (V_curve lam))) ∧
      (∃ C > (0 : ℝ), ∀ lam ∈ Ioo (-ε_k) ε_k, ∀ t ≥ (0 : ℝ),
        distToOrbit R
          (screwMotion R (Ω_curve lam) (y_curve lam) (c_curve lam) (V_curve lam) t) ≤
          C * |lam|) ∧
      Tendsto (fun lam : ℝ ↦
        (V_curve lam - (1 / R - ((k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / (2 * R ^ 3)) * lam ^ 2)) /
          lam ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
      (∀ lam ∈ Ioo (-ε_k) ε_k, lam ≠ 0 →
        ∃ γ > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ s : AddCircle (filamentPeriod R), ∀ t ≥ t₀,
          γ * t ≤
            ‖filamentEval R (by decide : 1 ≤ 2)
                (screwMotion R (Ω_curve lam) (y_curve lam) (c_curve lam) (V_curve lam) t) s -
              filamentEval R (by decide : 1 ≤ 2) (circularFilament R t) s‖) := by
  let Ω₀ := criticalAngVel R k
  let Φ := nullModeGenerator R k
  let T := filamentPeriod R
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.2 hk
  have hR_pos : 0 < R := Fact.out
  have hR0 : R ≠ 0 := hR_pos.ne'
  obtain ⟨Z, ε₀, W, Ω_curve, z_curve, hZ_cl, _, hε₀, _, _, hWU,
    hΩ0, hz0, hΩ_cd, hz_cd, hstate_hd, _, hbr, _⟩ :=
    Bifurcation.exists_crandallRabinowitz_branch_of_simple (k := (⊤ : ℕ∞))
      (isOpen_elimImplicitDomain R Ω₀) (mem_elimImplicitDomain_trivial R Ω₀) (by simp)
      ((contDiffOn_reducedOp R Ω₀).of_le le_top) (isCrandallRabinowitzAt_reducedOp R hk)
  let state_curve : ℝ → BifurcationState R :=
    fun lam ↦ lam • Φ + lam • (z_curve lam : BifurcationState R)
  have hstate0 : state_curve 0 = 0 := by simp [state_curve, hz0]
  have hstate_cd : ContDiffOn ℝ (⊤ : ℕ∞) state_curve (Ioo (-ε₀) ε₀) :=
    (contDiffOn_id.smul contDiffOn_const).add
      (contDiffOn_id.smul ((Z.subtypeL.contDiff.of_le le_top).comp_contDiffOn hz_cd))
  let elim_curve : ℝ → ElimVars R :=
    fun lam ↦ elimImplicitFn R Ω₀ (Ω_curve lam, state_curve lam)
  let δV_curve : ℝ → ℝ := fun lam ↦ (elim_curve lam).1
  let u_curve : ℝ → XOdd R := fun lam ↦ (elim_curve lam).2.1
  let v0_curve : ℝ → ℝ := fun lam ↦ (elim_curve lam).2.2
  let v_curve : ℝ → Sobolev T 4 :=
    fun lam ↦ normalReconstructCLM R (v0_curve lam, (state_curve lam).1)
  let y_curve : ℝ → FilamentSobolev R 4 :=
    fun lam ↦ frenetPertProfile R (u_curve lam).1 (v_curve lam) (state_curve lam).2.1
  let V_curve : ℝ → ℝ := fun lam ↦ 1 / R + δV_curve lam
  let c_curve : ℝ → ℝ := fun lam ↦ screwSlipFn R (Ω_curve lam) (y_curve lam) (V_curve lam) 0
  have helim0 : elim_curve 0 = 0 := by
    simp [elim_curve, hΩ0, hstate0]
  have hy0 : y_curve 0 = circleProfile R 4 := by
    simp [y_curve, u_curve, v_curve, v0_curve, state_curve, helim0, hz0]
  have hV0 : V_curve 0 = 1 / R := by simp [V_curve, δV_curve, helim0]
  have hc0 : c_curve 0 = -R * Ω₀ := by
    simp [c_curve, hΩ0, hy0, hV0]
  have helim_cd : ContDiffOn ℝ (⊤ : ℕ∞) elim_curve (Ioo (-ε₀) ε₀) :=
    ((contDiffOn_elimImplicitFn R Ω₀).of_le le_top).comp (hΩ_cd.prodMk hstate_cd)
      fun lam hlam ↦ hWU (hbr lam hlam).1
  have hδV_cd : ContDiffOn ℝ (⊤ : ℕ∞) δV_curve (Ioo (-ε₀) ε₀) :=
    contDiff_fst.comp_contDiffOn helim_cd
  have hu_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun lam ↦ (u_curve lam).1) (Ioo (-ε₀) ε₀) :=
    (((AddCircle.Sobolev.oddSubmodule T 4).subtypeL.contDiff.of_le le_top).comp_contDiffOn
      (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn helim_cd)))
  have hv0_cd : ContDiffOn ℝ (⊤ : ℕ∞) v0_curve (Ioo (-ε₀) ε₀) :=
    contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn helim_cd)
  have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) v_curve (Ioo (-ε₀) ε₀) :=
    ((normalReconstructCLM R).contDiff.of_le le_top).comp_contDiffOn
      (hv0_cd.prodMk (contDiff_fst.comp_contDiffOn hstate_cd))
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun lam ↦ (state_curve lam).2.1) (Ioo (-ε₀) ε₀) :=
    (((AddCircle.Sobolev.oddSubmodule T 4).subtypeL.contDiff.of_le le_top).comp_contDiffOn
      (contDiff_snd.comp_contDiffOn hstate_cd))
  have hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_curve (Ioo (-ε₀) ε₀) := by
    have hsmul := (filamentSMul R (by decide : 1 ≤ 4)).isBoundedBilinearMap.contDiff.of_le
      (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun lam ↦ filamentSMul R (by decide : 1 ≤ 4) (u_curve lam).1 (frenetTangent R 4))
        (Ioo (-ε₀) ε₀) := hsmul.comp_contDiffOn (hu_cd.prodMk contDiffOn_const)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun lam ↦ filamentSMul R (by decide : 1 ≤ 4) (v_curve lam) (frenetNormal R 4))
        (Ioo (-ε₀) ε₀) := hsmul.comp_contDiffOn (hv_cd.prodMk contDiffOn_const)
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun lam ↦ filamentSMul R (by decide : 1 ≤ 4) (state_curve lam).2.1
          (frenetBinormalSobolev R 4))
        (Ioo (-ε₀) ε₀) := hsmul.comp_contDiffOn (hw_cd.prodMk contDiffOn_const)
    have hy_eq : y_curve = fun lam ↦ circleProfile R 4 +
        filamentSMul R (by decide : 1 ≤ 4) (u_curve lam).1 (frenetTangent R 4) +
        filamentSMul R (by decide : 1 ≤ 4) (v_curve lam) (frenetNormal R 4) +
        filamentSMul R (by decide : 1 ≤ 4) (state_curve lam).2.1 (frenetBinormalSobolev R 4) :=
      funext fun lam ↦ frenetPertProfile_def R (u_curve lam).1 (v_curve lam) (state_curve lam).2.1
    rw [hy_eq]
    exact ((contDiffOn_const.add h1).add h2).add h3
  have hV_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_curve (Ioo (-ε₀) ε₀) := contDiffOn_const.add hδV_cd
  have hc_cd : ContDiffOn ℝ (⊤ : ℕ∞) c_curve (Ioo (-ε₀) ε₀) := by
    let ev₃ : FilamentSobolev R 4 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ContinuousMap.evalCLM ℝ (0 : AddCircle T)).comp
        ((filamentEval R (by decide : 1 ≤ 3)).comp (filamentDeriv R))
    let ev₄ : FilamentSobolev R 4 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ContinuousMap.evalCLM ℝ (0 : AddCircle T)).comp
        (filamentEval R (by decide : 1 ≤ 4))
    have hev₃ : ContDiffOn ℝ (⊤ : ℕ∞) (fun lam ↦ ev₃ (y_curve lam)) (Ioo (-ε₀) ε₀) :=
      (ev₃.contDiff.of_le le_top).comp_contDiffOn hy_cd
    have hev₄ : ContDiffOn ℝ (⊤ : ℕ∞) (fun lam ↦ ev₄ (y_curve lam)) (Ioo (-ε₀) ε₀) :=
      (ev₄.contDiff.of_le le_top).comp_contDiffOn hy_cd
    have hcr : ContDiffOn ℝ (⊤ : ℕ∞) (fun lam ↦ euclidCross basisVec3 (ev₄ (y_curve lam)))
        (Ioo (-ε₀) ε₀) :=
      ((euclidCross basisVec3).contDiff.of_le le_top).comp_contDiffOn hev₄
    have hinner : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun lam ↦ ⟪ev₃ (y_curve lam),
          Ω_curve lam • euclidCross basisVec3 (ev₄ (y_curve lam)) +
            V_curve lam • basisVec3⟫_ℝ) (Ioo (-ε₀) ε₀) :=
      hev₃.inner ℝ ((hΩ_cd.smul hcr).add (hV_cd.smul contDiffOn_const))
    have hc_eq : c_curve = fun lam ↦ -⟪ev₃ (y_curve lam),
        Ω_curve lam • euclidCross basisVec3 (ev₄ (y_curve lam)) +
          V_curve lam • basisVec3⟫_ℝ :=
      funext fun lam ↦ screwSlipFn_def R (Ω_curve lam) (y_curve lam) (V_curve lam) 0
    rw [hc_eq]
    exact hinner.neg
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_neg_of_pos hε₀, hε₀⟩
  have hIoo_nhds : Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
  let stretch : ℝ → C(AddCircle T, ℝ) := fun lam ↦
    Sobolev.toContinuousMap T (by decide : 1 ≤ 3) (Sobolev.derivCLM T (u_curve lam).1) -
      (1 / R) • Sobolev.toContinuousMap T (by decide : 1 ≤ 4) (v_curve lam)
  have hstretch_cont : ContinuousAt stretch 0 := by
    have hu_cont : ContinuousAt (fun lam ↦ (u_curve lam).1) 0 :=
      (hu_cd.contDiffAt hIoo_nhds).continuousAt
    have hv_cont : ContinuousAt v_curve 0 := (hv_cd.contDiffAt hIoo_nhds).continuousAt
    exact ((Sobolev.toContinuousMap T (by decide : 1 ≤ 3)).continuous.comp
        (Sobolev.derivCLM T).continuous).continuousAt.comp hu_cont |>.sub
      (((Sobolev.toContinuousMap T (by decide : 1 ≤ 4)).continuous.continuousAt.comp
        hv_cont).const_smul (1 / R))
  have hstretch0 : stretch 0 = 0 := by
    simp [stretch, u_curve, v_curve, v0_curve, state_curve, helim0, hz0]
  have hstretch_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), ‖stretch lam‖ < 1 / 2 := by
    have hnorm : ContinuousAt (fun lam ↦ ‖stretch lam‖) 0 := hstretch_cont.norm
    exact hnorm.eventually (gt_mem_nhds (by simp [hstretch0]))
  have hv0_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), |(1 / R) * v0_curve lam| < 1 / 2 := by
    have hv0_cont : ContinuousAt (fun lam ↦ |(1 / R) * v0_curve lam|) 0 :=
      (((hv0_cd.contDiffAt hIoo_nhds).continuousAt.const_mul (1 / R)).abs)
    exact hv0_cont.eventually (gt_mem_nhds (by simp [v0_curve, helim0]))
  let y₂_curve : ℝ → FilamentSobolev R 2 :=
    fun lam ↦ filamentInclusion (by decide : 2 ≤ 4) (y_curve lam)
  have hy₂_diff : DifferentiableAt ℝ y₂_curve 0 := by
    have hcd2 : ContDiffOn ℝ (⊤ : ℕ∞) y₂_curve (Ioo (-ε₀) ε₀) :=
      ((filamentInclusion (R := R) (by decide : 2 ≤ 4)).contDiff.of_le le_top).comp_contDiffOn hy_cd
    exact (hcd2.contDiffAt hIoo_nhds).differentiableAt (by simp)
  obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hy₂_diff.isBigO_sub.exists_pos
  have hdist_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), ‖y₂_curve lam - circleProfile R 2‖ ≤ C₀ * |lam| := by
    refine hC₀_ev.bound.mono fun lam hlam ↦ ?_
    have hy₂0 : y₂_curve 0 = circleProfile R 2 := by simp [y₂_curve, hy0]
    simpa [hy₂0, Real.norm_eq_abs] using hlam
  let A : ℝ := (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / (2 * R ^ 3)
  have hA_pos : 0 < A := by
    have hk_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hnum : 0 < (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) := by nlinarith
    dsimp only [A]; positivity
  have hslope_state : Tendsto (fun lam : ℝ ↦ lam⁻¹ • state_curve lam)
      (nhdsWithin 0 {0}ᶜ) (nhds Φ) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.1 hstate_hd
    refine hd.congr fun t ↦ ?_
    dsimp only [state_curve, Φ]
    simp only [zero_add, zero_smul, add_zero, sub_zero, smul_add]
  have hcorr_lim : Tendsto
      (fun lam : ℝ ↦ normalCorrTerm R (state_curve lam).1 (state_curve lam).2 / lam ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (normalCorrTerm R Φ.1 Φ.2)) := by
    have hcomp := (continuous_normalCorrTerm R).continuousAt.tendsto.comp hslope_state
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam0 : lam ≠ 0 := hlam
    change normalCorrTerm R (lam⁻¹ • (state_curve lam).1) (lam⁻¹ • (state_curve lam).2) = _
    rw [normalCorrTerm_smul]
    field_simp
  have hδV_lim : Tendsto (fun lam : ℝ ↦ δV_curve lam / lam ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (-A)) := by
    have hlim_num : Tendsto
        (fun lam : ℝ ↦
          (-Ω_curve lam *
            (normalCorrTerm R (state_curve lam).1 (state_curve lam).2 / lam ^ 2)) /
          (1 - (1 / R) * v0_curve lam))
        (nhdsWithin 0 {0}ᶜ)
        (nhds ((-Ω₀ * normalCorrTerm R Φ.1 Φ.2) / (1 - (1 / R) * 0))) := by
      have hΩ_lim : Tendsto Ω_curve (nhdsWithin 0 {0}ᶜ) (nhds Ω₀) := by
        have hc := (hΩ_cd.contDiffAt hIoo_nhds).continuousAt.continuousWithinAt (s := {0}ᶜ)
        rw [ContinuousWithinAt, hΩ0] at hc
        exact hc
      have hv0_lim : Tendsto v0_curve (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hv00 : v0_curve 0 = 0 := by simp [v0_curve, helim0]
        have hc := (hv0_cd.contDiffAt hIoo_nhds).continuousAt.continuousWithinAt (s := {0}ᶜ)
        rw [ContinuousWithinAt, hv00] at hc
        exact hc
      exact (hΩ_lim.neg.mul hcorr_lim).div
        (tendsto_const_nhds.sub (hv0_lim.const_mul (1 / R))) (by norm_num)
    have hval_eq : (-Ω₀ * normalCorrTerm R Φ.1 Φ.2) / (1 - (1 / R) * 0) = -A := by
      have hsq : Real.sqrt ((k : ℝ) ^ 2 - 1) ^ 2 = (k : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      rw [normalCorrTerm_nullModeGenerator R hk1]
      dsimp only [Ω₀, A]
      rw [criticalAngVel_def]
      calc (-(Real.sqrt ((k : ℝ) ^ 2 - 1) / R ^ 2) *
              ((k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) ^ 2 - 1) / (2 * R))) / (1 - 1 / R * 0)
          = -((k : ℝ) ^ 2 * Real.sqrt ((k : ℝ) ^ 2 - 1) ^ 2) / (2 * R ^ 3) := by field_simp; ring
        _ = -((k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / (2 * R ^ 3)) := by rw [hsq]; ring
    rw [hval_eq] at hlim_num
    refine hlim_num.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hIoo_nhds, nhdsWithin_le_nhds hv0_ev,
      self_mem_nhdsWithin] with lam hlam_in hv0_lt hlam_ne
    have hlam0 : lam ≠ 0 := hlam_ne
    have hp_mem : (Ω_curve lam, state_curve lam) ∈ elimImplicitDomain R Ω₀ :=
      hWU (hbr lam hlam_in).1
    have helim_eq := elimMap_fst_eq R ((Ω_curve lam, state_curve lam), elim_curve lam)
    rw [elimMap_elimImplicitFn R Ω₀ hp_mem] at helim_eq
    have hden_ne : 1 - (1 / R) * v0_curve lam ≠ 0 := by
      have hlt := (abs_lt.1 hv0_lt).2; linarith
    have hrel : δV_curve lam * (1 - (1 / R) * v0_curve lam) =
        -Ω_curve lam * normalCorrTerm R (state_curve lam).1 (state_curve lam).2 := by
      change (0 : ℝ) = Ω_curve lam * normalCorrTerm R (state_curve lam).1 (state_curve lam).2 +
        δV_curve lam * (1 - (1 / R) * v0_curve lam) at helim_eq
      linarith
    have hdiv : δV_curve lam =
        (-Ω_curve lam * normalCorrTerm R (state_curve lam).1 (state_curve lam).2) /
          (1 - (1 / R) * v0_curve lam) :=
      eq_div_of_mul_eq hden_ne hrel
    rw [hdiv]; field_simp
  have hδV_neg_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), lam ≠ 0 → δV_curve lam < 0 := by
    have hlt := hδV_lim.eventually (gt_mem_nhds (by linarith : -A < -A / 2))
    rw [eventually_nhdsWithin_iff] at hlt
    refine hlt.mono fun lam hlam hne ↦ ?_
    have hdiv_lt : δV_curve lam / lam ^ 2 < -A / 2 := hlam hne
    have hsq_pos : 0 < lam ^ 2 := sq_pos_of_ne_zero hne
    have hmul : δV_curve lam < (-A / 2) * lam ^ 2 := (div_lt_iff₀ hsq_pos).1 hdiv_lt
    nlinarith
  obtain ⟨ε_k, hε_k, hball_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem hIoo_nhds hstretch_ev) (Filter.inter_mem hv0_ev hdist_ev))
      hδV_neg_ev)
  have hmem_ball : ∀ lam ∈ Ioo (-ε_k) ε_k,
      lam ∈ Ioo (-ε₀) ε₀ ∧ ‖stretch lam‖ < 1 / 2 ∧
        |(1 / R) * v0_curve lam| < 1 / 2 ∧
        ‖y₂_curve lam - circleProfile R 2‖ ≤ C₀ * |lam| ∧
        (lam ≠ 0 → δV_curve lam < 0) := fun lam hlam ↦ by
    have h := hball_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩
  have hsub_Ioo : Ioo (-ε_k) ε_k ⊆ Ioo (-ε₀) ε₀ := fun lam hlam ↦ (hmem_ball lam hlam).1
  refine ⟨ε_k, Ω_curve, y_curve, c_curve, V_curve, hε_k,
    hΩ_cd.mono hsub_Ioo, hy_cd.mono hsub_Ioo, hc_cd.mono hsub_Ioo, hV_cd.mono hsub_Ioo,
    by dsimp only [Ω₀] at hΩ0 hc0; exact Prod.ext hΩ0 (Prod.ext hy0 (Prod.ext hc0 hV0)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΩ0, hy0, hc0, hV0]
    exact funext (screwMotion_circleProfile_eq_circularFilament R Ω₀)
  · intro lam hlam
    obtain ⟨hlam₀, hstr_lt, hv0_lt, _, _⟩ := hmem_ball lam hlam
    have hp_mem : (Ω_curve lam, state_curve lam) ∈ elimImplicitDomain R Ω₀ :=
      hWU (hbr lam hlam₀).1
    have helim_zero := elimMap_elimImplicitFn R Ω₀ hp_mem
    have hred_zero : reducedOp R Ω₀ (Ω_curve lam, state_curve lam) = 0 := (hbr lam hlam₀).2
    have hN_mean : Sobolev.meanCLM T 2
        (pertNormalSobolev R (Ω_curve lam) (δV_curve lam)
          (u_curve lam).1 (v_curve lam) (state_curve lam).2.1) = 0 := by
      have h1 := congrArg Prod.fst helim_zero
      rw [elimMap_def] at h1
      exact h1
    have hN_fluct : Sobolev.fluctCLM T 2
        (pertNormalSobolev R (Ω_curve lam) (δV_curve lam)
          (u_curve lam).1 (v_curve lam) (state_curve lam).2.1) = 0 := by
      have h1 := congrArg (fun p : BifurcationCodom R ↦ (p.1 : Sobolev T 2)) hred_zero
      rw [reducedOp_def, AddCircle.Sobolev.coe_fluctEvenToEvenZeroMeanCLM T 2] at h1
      exact h1
    have hN : pertNormalSobolev R (Ω_curve lam) (δV_curve lam)
        (u_curve lam).1 (v_curve lam) (state_curve lam).2.1 = 0 := by
      have hf := AddCircle.Sobolev.fluctCLM_apply T 2
        (pertNormalSobolev R (Ω_curve lam) (δV_curve lam)
          (u_curve lam).1 (v_curve lam) (state_curve lam).2.1)
      rw [hN_fluct, hN_mean, map_zero, sub_zero] at hf
      exact hf.symm
    have hB : pertBinormalSobolev R (Ω_curve lam)
        (u_curve lam).1 (v_curve lam) (state_curve lam).2.1 = 0 := by
      have h2 := congrArg (fun p : BifurcationCodom R ↦ (p.2 : Sobolev T 2)) hred_zero
      rw [reducedOp_def] at h2
      exact h2
    have hC_fluct : Sobolev.fluctCLM T 3
        (pertArcDefectSobolev R (u_curve lam).1 (v_curve lam) (state_curve lam).2.1) = 0 := by
      have h1 := congrArg (fun p : ElimCodom R ↦ (p.2.1 : Sobolev T 3)) helim_zero
      rw [elimMap_def, AddCircle.Sobolev.coe_fluctEvenToEvenZeroMeanCLM T 3] at h1
      exact h1
    have hC_mean : Sobolev.meanCLM T 3
        (pertArcDefectSobolev R (u_curve lam).1 (v_curve lam) (state_curve lam).2.1) = 0 := by
      have h1 := congrArg (fun p : ElimCodom R ↦ p.2.2) helim_zero
      rw [elimMap_def] at h1
      exact h1
    have hC : pertArcDefectSobolev R (u_curve lam).1 (v_curve lam) (state_curve lam).2.1 = 0 := by
      have hf := AddCircle.Sobolev.fluctCLM_apply T 3
        (pertArcDefectSobolev R (u_curve lam).1 (v_curve lam) (state_curve lam).2.1)
      rw [hC_fluct, hC_mean, map_zero, sub_zero] at hf
      exact hf.symm
    have hpos : ∀ s : AddCircle T,
        0 < 1 + Sobolev.toContinuousMap T (by decide : 1 ≤ 3)
            (Sobolev.derivCLM T (u_curve lam).1) s -
          (1 / R) * Sobolev.toContinuousMap T (by decide : 1 ≤ 4) (v_curve lam) s := by
      intro s
      have hpt : |stretch lam s| ≤ ‖stretch lam‖ := ContinuousMap.norm_coe_le_norm (stretch lam) s
      have hlo := (abs_lt.1 (lt_of_le_of_lt hpt hstr_lt)).1
      have hev : stretch lam s =
          Sobolev.toContinuousMap T (by decide : 1 ≤ 3) (Sobolev.derivCLM T (u_curve lam).1) s -
            (1 / R) * Sobolev.toContinuousMap T (by decide : 1 ≤ 4) (v_curve lam) s := by
        simp [stretch]
      linarith
    exact (isAxialScrewMotion_frenetPertProfile_of_nbc hN hB hC hpos).2.2.2
  · refine ⟨C₀, hC₀_pos, fun lam hlam t _ ↦ ?_⟩
    rw [distToOrbit_screwMotion]
    exact (distToOrbit_le_norm_sub_circleProfile R (y₂_curve lam)).trans
      (hmem_ball lam hlam).2.2.2.1
  · have hlim0 : Tendsto (fun lam : ℝ ↦ δV_curve lam / lam ^ 2 + A)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using hδV_lim.add_const A
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam0 : lam ≠ 0 := hlam
    dsimp only [V_curve, A]
    field_simp; ring
  · intro lam hlam hlam0
    have hδV_neg : δV_curve lam < 0 := (hmem_ball lam hlam).2.2.2.2 hlam0
    have hδV_ne : δV_curve lam ≠ 0 := hδV_neg.ne
    let M : ℝ := ‖filamentEval R (by decide : 1 ≤ 4) (y_curve lam)‖
    let γ : ℝ := |δV_curve lam| / 2
    let t₀ : ℝ := (2 * M + 1) / |δV_curve lam|
    have habs_pos : 0 < |δV_curve lam| := abs_pos.2 hδV_ne
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    refine ⟨γ, half_pos habs_pos, t₀, by positivity, fun s t ht ↦ ?_⟩
    have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht
    have hcoord2 :
        (filamentEval R (by decide : 1 ≤ 2)
            (screwMotion R (Ω_curve lam) (y_curve lam) (c_curve lam) (V_curve lam) t) s -
          filamentEval R (by decide : 1 ≤ 2) (circularFilament R t) s) 2 =
        δV_curve lam * t +
          (filamentEval R (by decide : 1 ≤ 4) (y_curve lam) (s + (c_curve lam * t : ℝ))) 2 := by
      simp [filamentEval_screwMotion, circularFilament_def, circleProfile_def, V_curve]
      ring
    have hy_bound :
        |(filamentEval R (by decide : 1 ≤ 4) (y_curve lam) (s + (c_curve lam * t : ℝ))) 2| ≤ M := by
      have h1 : |(filamentEval R (by decide : 1 ≤ 4) (y_curve lam)
          (s + (c_curve lam * t : ℝ))) 2| ≤
          ‖filamentEval R (by decide : 1 ≤ 4) (y_curve lam) (s + (c_curve lam * t : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (filamentEval R (by decide : 1 ≤ 4) (y_curve lam)
            (s + (c_curve lam * t : ℝ))) (2 : Fin 3)
      exact h1.trans (ContinuousMap.norm_coe_le_norm _ _)
    have hnorm_ge :
        |(filamentEval R (by decide : 1 ≤ 2)
            (screwMotion R (Ω_curve lam) (y_curve lam) (c_curve lam) (V_curve lam) t) s -
          filamentEval R (by decide : 1 ≤ 2) (circularFilament R t) s) 2| ≤
        ‖filamentEval R (by decide : 1 ≤ 2)
            (screwMotion R (Ω_curve lam) (y_curve lam) (c_curve lam) (V_curve lam) t) s -
          filamentEval R (by decide : 1 ≤ 2) (circularFilament R t) s‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (filamentEval R (by decide : 1 ≤ 2)
            (screwMotion R (Ω_curve lam) (y_curve lam) (c_curve lam) (V_curve lam) t) s -
          filamentEval R (by decide : 1 ≤ 2) (circularFilament R t) s) (2 : Fin 3)
    have htri : |δV_curve lam| * t - M ≤
        |δV_curve lam * t +
          (filamentEval R (by decide : 1 ≤ 4) (y_curve lam) (s + (c_curve lam * t : ℝ))) 2| := by
      have h1 : |δV_curve lam * t| -
          |(filamentEval R (by decide : 1 ≤ 4) (y_curve lam) (s + (c_curve lam * t : ℝ))) 2| ≤
          |δV_curve lam * t +
            (filamentEval R (by decide : 1 ≤ 4) (y_curve lam) (s + (c_curve lam * t : ℝ))) 2| := by
        simpa [sub_neg_eq_add] using
          abs_sub_abs_le_abs_sub (δV_curve lam * t)
            (-(filamentEval R (by decide : 1 ≤ 4) (y_curve lam) (s + (c_curve lam * t : ℝ))) 2)
      rw [abs_mul, abs_of_nonneg ht_nonneg] at h1
      linarith
    have ht_mul : 2 * M + 1 ≤ |δV_curve lam| * t := by
      have h1 : t₀ * |δV_curve lam| ≤ t * |δV_curve lam| :=
        mul_le_mul_of_nonneg_right ht habs_pos.le
      dsimp only [t₀] at h1
      rw [div_mul_cancel₀ _ habs_pos.ne'] at h1
      linarith
    have hfinal : γ * t ≤ |δV_curve lam| * t - M := by
      dsimp only [γ]; linarith
    exact hfinal.trans (htri.trans (hcoord2 ▸ hnorm_ge))

end MainTheorem

end VortexFilament

end Papers.arxiv_2604_15655

end
