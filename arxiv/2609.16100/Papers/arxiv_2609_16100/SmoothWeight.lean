module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2609_16100.Barrier
public import PaperLib.Analysis.Matrix.SpectralFunction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Hadamard
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Globally $C^1$ Spectral Extension of the Modified Barrier Weight

This module defines the $C^1$ scalar barrier weight $w_{b, \alpha}(x)$ and its matrix spectral
extension $W_{b, \alpha}(Y) = \det(w_{b, \alpha}(Y))$, establishing boundedness, vanishing outside
$\{\|Y\| < 1\}$, global differentiability via the Daleckii--Krein formula, uniform gradient bounds,
and the uniform resolvent-weight bound $\|W_{b,\alpha}(Y)(I - Y)^{-1}\| \le C_{b,\alpha}$.

## Main declarations

- `Papers.«arxiv-2609.16100».scalarBarrierWeight`,
  `Papers.«arxiv-2609.16100».contDiff_scalarBarrierWeight`,
  `Papers.«arxiv-2609.16100».abs_deriv_scalarBarrierWeight_le`: the scalar weight
  $w_{b,\alpha}(x) = \exp((\alpha - b)x^2)(1 - x^2)^\alpha \mathbf{1}_{|x|<1}$, its global
  $C^1$ regularity for $\alpha > 1$, and uniform derivative bound.
- `Papers.«arxiv-2609.16100».smoothBarrierWeight`,
  `Papers.«arxiv-2609.16100».smoothBarrierWeight_eq_exp_neg_barrierPotential`,
  `Papers.«arxiv-2609.16100».smoothBarrierWeight_eq_zero_of_one_le_norm`,
  `Papers.«arxiv-2609.16100».smoothBarrierWeight_nonneg`,
  `Papers.«arxiv-2609.16100».smoothBarrierWeight_le_one`,
  `Papers.«arxiv-2609.16100».differentiable_smoothBarrierWeight`,
  `Papers.«arxiv-2609.16100».exists_norm_fderiv_smoothBarrierWeight_le`,
  `Papers.«arxiv-2609.16100».norm_smoothBarrierWeight_smul_inv_one_sub_le`: the spectral matrix
  weight $W_{b,\alpha}(Y)$, global Fréchet differentiability, uniform Fréchet derivative bound, and
  uniform bound on $W_{b,\alpha}(Y)(I - Y)^{-1}$.

## Source correspondence

- Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem*
  (`arXiv:2609.16100`), Section 2.1 (`\label{sec:modified-barrier}`), eqs.
  `\eqref{eq:general-potential}`–`\eqref{eq3}`: `scalarBarrierWeight`, `smoothBarrierWeight`,
  `smoothBarrierWeight_eq_exp_neg_barrierPotential`, `smoothBarrierWeight_eq_zero_of_one_le_norm`,
  `differentiable_smoothBarrierWeight`, `norm_smoothBarrierWeight_smul_inv_one_sub_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_16100

section ScalarWeight

/-- The scalar weight $w_{b, \alpha}(x) = \exp(( \alpha - b ) x^2) (1 - x^2)^\alpha$ for $|x| < 1$
and $0$ for $|x| \ge 1$. -/
def scalarBarrierWeight (b α x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp ((α - b) * x ^ 2) * (1 - x ^ 2) ^ α else 0

/-- Definitional equation for `Papers.«arxiv-2609.16100».scalarBarrierWeight`. -/
theorem scalarBarrierWeight_def (b α x : ℝ) :
    scalarBarrierWeight b α x =
      if |x| < 1 then Real.exp ((α - b) * x ^ 2) * (1 - x ^ 2) ^ α else 0 := rfl

/-- Evaluation of `scalarBarrierWeight` on `|x| < 1`. -/
theorem scalarBarrierWeight_of_abs_lt_one {b α x : ℝ} (hx : |x| < 1) :
    scalarBarrierWeight b α x = Real.exp ((α - b) * x ^ 2) * (1 - x ^ 2) ^ α :=
  ite_eq_left hx

/-- Vanishing of `scalarBarrierWeight` for `1 ≤ |x|`. -/
theorem scalarBarrierWeight_of_one_le_abs {b α x : ℝ} (hx : 1 ≤ |x|) :
    scalarBarrierWeight b α x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Evenness of `scalarBarrierWeight`. -/
@[simp]
theorem scalarBarrierWeight_even (b α x : ℝ) :
    scalarBarrierWeight b α (-x) = scalarBarrierWeight b α x := by
  simp only [scalarBarrierWeight_def, abs_neg, neg_sq]

/-- Value of `scalarBarrierWeight` at zero. -/
@[simp]
theorem scalarBarrierWeight_zero (b α : ℝ) :
    scalarBarrierWeight b α 0 = 1 := by
  simp [scalarBarrierWeight_def]

/-- Nonnegativity of `scalarBarrierWeight`. -/
theorem scalarBarrierWeight_nonneg (b α x : ℝ) : 0 ≤ scalarBarrierWeight b α x := by
  rw [scalarBarrierWeight_def]
  split_ifs with hx
  · have h := abs_lt.mp hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith [h.1, h.2]) α)
  · exact le_rfl

/-- Upper bound `scalarBarrierWeight b α x ≤ 1` when `0 ≤ b ≤ α`. -/
theorem scalarBarrierWeight_le_one {b α : ℝ} (hb : 0 ≤ b) (hbα : b ≤ α) (x : ℝ) :
    scalarBarrierWeight b α x ≤ 1 := by
  rw [scalarBarrierWeight_def]
  split_ifs with hx
  · have h := abs_lt.mp hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [h.1, h.2]
    rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log _), ← Real.exp_add]
    have hlog := Real.log_le_sub_one_of_pos hpos
    have h1 : α * (x ^ 2 + Real.log (1 - x ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hb.trans hbα) (by linarith)
    have h2 : -b * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg x)
    exact Real.exp_le_one_iff.mpr (by linarith)
  · exact zero_le_one

private def scalarBarrierWeightDeriv (b α x : ℝ) : ℝ :=
  if |x| < 1 then
    Real.exp ((α - b) * x ^ 2) * (-2 * x * (b + (α - b) * x ^ 2)) * (1 - x ^ 2) ^ (α - 1)
  else 0

private lemma hasDerivAt_sq_real' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  convert (hasDerivAt_id' x).pow 2 using 1
  ring

private lemma exp_sub_mul_sq_le {b α y : ℝ} (hy : y ^ 2 ≤ 1) :
    Real.exp ((α - b) * y ^ 2) ≤ Real.exp (max (α - b) 0) :=
  Real.exp_le_exp.mpr <| calc
    (α - b) * y ^ 2 ≤ max (α - b) 0 * y ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y)
    _ ≤ max (α - b) 0 * 1 := mul_le_mul_of_nonneg_left hy (le_max_right _ _)
    _ = max (α - b) 0 := mul_one _

private lemma prod_nonneg_le_prod' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma hasDerivAt_scalarBarrierWeight {b α : ℝ} (hα : 1 < α) (x : ℝ) :
    HasDerivAt (scalarBarrierWeight b α) (scalarBarrierWeightDeriv b α x) x := by
  rcases lt_trichotomy |x| 1 with hx | hx | hx
  · have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : scalarBarrierWeight b α =ᶠ[𝓝 x]
        fun y : ℝ ↦ Real.exp ((α - b) * y ^ 2) * (1 - y ^ 2) ^ α :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ ite_eq_left hy
    have hexp := ((hasDerivAt_sq_real' x).const_mul (α - b)).exp
    have hpos : 0 < 1 - x ^ 2 := by
      have h := abs_lt.mp hx
      nlinarith [h.1, h.2]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_sq_real' x) using 1
      ring
    have hrpow := h1.rpow_const (p := α) (Or.inl hpos.ne')
    refine (HasDerivAt.congr_of_eventuallyEq
      (f := fun y : ℝ ↦ Real.exp ((α - b) * y ^ 2) * (1 - y ^ 2) ^ α)
      (hexp.mul hrpow) hev).congr_deriv ?_
    rw [scalarBarrierWeightDeriv, ite_eq_left hx, Real.rpow_sub_one hpos.ne']
    field_simp
    ring
  · have hnot : ¬ |x| < 1 := by
      rw [hx]
      exact lt_irrefl 1
    rw [scalarBarrierWeightDeriv, ite_eq_right hnot, hasDerivAt_iff_tendsto,
      scalarBarrierWeight, ite_eq_right hnot]
    simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs]
    have hbound : ∀ y : ℝ, |y - x|⁻¹ * |scalarBarrierWeight b α y| ≤
        Real.exp (max (α - b) 0) * (2 : ℝ) ^ α * |y - x| ^ (α - 1) := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx
        simp only [sub_self, abs_zero, inv_zero, scalarBarrierWeight_def, zero_mul]
        positivity
      · rw [scalarBarrierWeight_def]
        split_ifs with hy
        · have hxy_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
          have h1 := abs_lt.mp hy
          have hpos1 : 0 < 1 - y ^ 2 := by nlinarith [h1.1, h1.2]
          have hsq_eq : 1 - y ^ 2 = |y - x| * |y + x| := by
            rcases (abs_eq zero_le_one).mp hx with rfl | rfl
            · rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
              ring
            · rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
              ring
          have hexp_le :=
            exp_sub_mul_sq_le (b := b) (α := α) (by nlinarith [h1.1, h1.2] : y ^ 2 ≤ 1)
          have hrpow_eq : |y - x|⁻¹ * |(1 - y ^ 2) ^ α| = |y - x| ^ (α - 1) * |y + x| ^ α := by
            rw [abs_of_pos (Real.rpow_pos_of_pos hpos1 α), hsq_eq,
              Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.rpow_sub_one hxy_pos.ne']
            field_simp
          rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm, hrpow_eq]
          have hp1 : |y + x| ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (abs_nonneg _)
            ((abs_add_le y x).trans (by linarith [hy.le, hx.le])) (by linarith)
          calc Real.exp ((α - b) * y ^ 2) * (|y - x| ^ (α - 1) * |y + x| ^ α)
              ≤ Real.exp (max (α - b) 0) * (|y - x| ^ (α - 1) * (2 : ℝ) ^ α) := mul_le_mul hexp_le
                  (mul_le_mul_of_nonneg_left hp1 (Real.rpow_nonneg (abs_nonneg _) _))
                  (by positivity) (Real.exp_pos _).le
            _ = Real.exp (max (α - b) 0) * (2 : ℝ) ^ α * |y - x| ^ (α - 1) := by ring
        · simp only [abs_zero, mul_zero]
          positivity
    have htend0 : Tendsto (fun y : ℝ ↦ |y - x|) (𝓝 x) (𝓝 |x - x|) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt
    rw [sub_self, abs_zero] at htend0
    have htend1 : Tendsto (fun y : ℝ ↦ |y - x| ^ (α - 1)) (𝓝 x) (𝓝 ((0 : ℝ) ^ (α - 1))) :=
      htend0.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ α - 1))
    rw [Real.zero_rpow (sub_pos.mpr hα).ne.symm] at htend1
    have htend := htend1.const_mul (Real.exp (max (α - b) 0) * (2 : ℝ) ^ α)
    rw [mul_zero] at htend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) htend
      (fun _ ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))
      (fun y ↦ by simpa only [mul_zero, sub_zero] using hbound y)
  · have hopen : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
    have hev : scalarBarrierWeight b α =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ ite_eq_right (not_lt.mpr hy.le)
    rw [scalarBarrierWeightDeriv, ite_eq_right (not_lt.mpr hx.le)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_scalarBarrierWeightDeriv {b α : ℝ} (hα : 1 < α) :
    Continuous (scalarBarrierWeightDeriv b α) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy |x| 1 with hx | hx | hx
  · have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : scalarBarrierWeightDeriv b α =ᶠ[𝓝 x]
        fun y : ℝ ↦ Real.exp ((α - b) * y ^ 2) * (-2 * y * (b + (α - b) * y ^ 2)) *
          (1 - y ^ 2) ^ (α - 1) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ ite_eq_left hy
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · have hnot : ¬ |x| < 1 := by
      rw [hx]
      exact lt_irrefl 1
    have h0 : scalarBarrierWeightDeriv b α x = 0 := by
      rw [scalarBarrierWeightDeriv, ite_eq_right hnot]
    rw [ContinuousAt, h0]
    have hbound : ∀ y : ℝ, |scalarBarrierWeightDeriv b α y| ≤
        Real.exp (max (α - b) 0) * (2 * (|b| + |α - b|)) * max (1 - y ^ 2) 0 ^ (α - 1) := by
      intro y
      rw [scalarBarrierWeightDeriv]
      split_ifs with hy
      · have hy1 := abs_lt.mp hy
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy1.1, hy1.2]
        have hexp_le := exp_sub_mul_sq_le (b := b) (α := α)
          (by nlinarith [hy1.1, hy1.2] : y ^ 2 ≤ 1)
        have hpoly_le : |-2 * y * (b + (α - b) * y ^ 2)| ≤ 2 * (|b| + |α - b|) := by
          have habs_inner : |b + (α - b) * y ^ 2| ≤ |b| + |α - b| := calc
            |b + (α - b) * y ^ 2| ≤ |b| + |(α - b) * y ^ 2| := abs_add_le _ _
            _ = |b| + |α - b| * y ^ 2 := by rw [abs_mul, abs_sq]
            _ ≤ |b| + |α - b| * 1 := by gcongr; nlinarith [hy1.1, hy1.2]
            _ = |b| + |α - b| := by rw [mul_one]
          calc |-2 * y * (b + (α - b) * y ^ 2)| = 2 * |y| * |b + (α - b) * y ^ 2| := by
                rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
            _ ≤ 2 * 1 * (|b| + |α - b|) := mul_le_mul (mul_le_mul_of_nonneg_left hy.le
                (by norm_num)) habs_inner (abs_nonneg _) (by positivity)
            _ = 2 * (|b| + |α - b|) := by ring
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hpos _), max_eq_left hpos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hexp_le hpoly_le (abs_nonneg _)
          (Real.exp_pos _).le) (Real.rpow_nonneg hpos.le _)
      · simp only [abs_zero]
        positivity
    have hx2 : x ^ 2 = 1 := by simpa [hx] using (sq_abs x).symm
    have htend0 : Tendsto (fun y : ℝ ↦ max (1 - y ^ 2) 0) (𝓝 x) (𝓝 (max (1 - x ^ 2) 0)) :=
      ((continuous_const.sub (continuous_id.pow 2)).max continuous_const).continuousAt
    rw [hx2, sub_self, max_self] at htend0
    have htend1 : Tendsto (fun y : ℝ ↦ max (1 - y ^ 2) 0 ^ (α - 1)) (𝓝 x)
        (𝓝 ((0 : ℝ) ^ (α - 1))) :=
      htend0.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ α - 1))
    rw [Real.zero_rpow (sub_pos.mpr hα).ne.symm] at htend1
    have htend := htend1.const_mul (Real.exp (max (α - b) 0) * (2 * (|b| + |α - b|)))
    rw [mul_zero] at htend
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) htend
      (fun _ ↦ abs_nonneg _) hbound
  · have hopen : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
    have hev : scalarBarrierWeightDeriv b α =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ ite_eq_right (not_lt.mpr hy.le)
    exact continuousAt_const.congr hev.symm

/-- Global $C^1$ regularity of `scalarBarrierWeight b α` for `1 < α`. -/
theorem contDiff_scalarBarrierWeight {b α : ℝ} (hα : 1 < α) :
    ContDiff ℝ 1 (scalarBarrierWeight b α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_scalarBarrierWeight hα x).differentiableAt, ?_⟩
  rw [show deriv (scalarBarrierWeight b α) = scalarBarrierWeightDeriv b α from
    funext fun x ↦ (hasDerivAt_scalarBarrierWeight hα x).deriv]
  exact continuous_scalarBarrierWeightDeriv hα

/-- Uniform derivative bound `|deriv (scalarBarrierWeight b α) x| ≤ 2 * α * exp (α - b)` for
`1 < α` and `0 ≤ b ≤ α`. -/
theorem abs_deriv_scalarBarrierWeight_le {b α : ℝ} (hα : 1 < α) (hb : 0 ≤ b) (hbα : b ≤ α)
    (x : ℝ) : |deriv (scalarBarrierWeight b α) x| ≤ 2 * α * Real.exp (α - b) := by
  rw [(hasDerivAt_scalarBarrierWeight hα x).deriv, scalarBarrierWeightDeriv]
  split_ifs with hx
  · have hx1 := abs_lt.mp hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx1.1, hx1.2]
    have hexp : Real.exp ((α - b) * x ^ 2) ≤ Real.exp (α - b) := Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (sub_nonneg.mpr hbα) (by nlinarith [hx1.1, hx1.2]))
    have hpoly : |-2 * x * (b + (α - b) * x ^ 2)| ≤ 2 * α := by
      have hinner : 0 ≤ b + (α - b) * x ^ 2 :=
        add_nonneg hb (mul_nonneg (sub_nonneg.mpr hbα) (sq_nonneg x))
      have hinner_le : b + (α - b) * x ^ 2 ≤ α := by
        nlinarith [sub_nonneg.mpr hbα, sq_nonneg x, hx1.1, hx1.2]
      rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hinner]
      nlinarith [hx.le]
    have hrpow : (1 - x ^ 2) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one hpos.le (by nlinarith [sq_nonneg x]) (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc Real.exp ((α - b) * x ^ 2) * |-2 * x * (b + (α - b) * x ^ 2)| * (1 - x ^ 2) ^ (α - 1)
        ≤ Real.exp (α - b) * (2 * α) * 1 := mul_le_mul (mul_le_mul hexp hpoly (abs_nonneg _)
            (Real.exp_pos _).le) hrpow (Real.rpow_nonneg hpos.le _) (by positivity)
      _ = 2 * α * Real.exp (α - b) := by ring
  · rw [abs_zero]
    positivity

end ScalarWeight

section MatrixWeight

/-- The spectral extension of the barrier weight (globally $C^1$ for $1 < \alpha$):
$W_{b, \alpha}(Y) = \det(w_{b, \alpha}(Y))$ on real symmetric matrices. -/
def smoothBarrierWeight (b α : ℝ) {d : ℕ}
    (Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
  (Matrix.spectralFun (scalarBarrierWeight b α) Y).det

/-- Definitional equation for `Papers.«arxiv-2609.16100».smoothBarrierWeight`. -/
theorem smoothBarrierWeight_def (b α : ℝ) {d : ℕ}
    (Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    smoothBarrierWeight b α Y = (Matrix.spectralFun (scalarBarrierWeight b α) Y).det := rfl

/-- Determinant of a spectral matrix function expressed as the product over eigenvalues. -/
theorem det_spectralFun_eq_prod {d : ℕ} (f : ℝ → ℝ)
    (Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    (Matrix.spectralFun f Y).det =
      ∏ i : Fin d, f ((Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2).eigenvalues i) := by
  have hY : (Y : Matrix (Fin d) (Fin d) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
  rw [Matrix.spectralFun_def, hY.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2, Matrix.det_one, one_mul,
    Matrix.det_diagonal]
  rfl

/-- Inside `‖Y‖ < 1`, `smoothBarrierWeight b α Y = exp (-barrierPotential b α Y)`. -/
theorem smoothBarrierWeight_eq_exp_neg_barrierPotential {b α : ℝ} {d : ℕ}
    {Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hnorm : ‖(Y : Matrix (Fin d) (Fin d) ℝ)‖ < 1) :
    smoothBarrierWeight b α Y =
      Real.exp (-barrierPotential b α (Y : Matrix (Fin d) (Fin d) ℝ)) := by
  have hY : (Y : Matrix (Fin d) (Fin d) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
  rw [smoothBarrierWeight_def, det_spectralFun_eq_prod]
  have heig : ∀ i : Fin d, |hY.eigenvalues i| < 1 := fun i ↦
    (abs_eigenvalue_le_l2_opNorm hY i).trans_lt hnorm
  have hprod : ∏ i : Fin d, scalarBarrierWeight b α (hY.eigenvalues i) =
      ∏ i : Fin d, Real.exp ((α - b) * hY.eigenvalues i ^ 2 +
        α * Real.log (1 - hY.eigenvalues i ^ 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := abs_lt.mp (heig i)
    rw [scalarBarrierWeight_of_abs_lt_one (heig i),
      Real.rpow_def_of_pos (by nlinarith [hi.1, hi.2]), mul_comm (Real.log _), ← Real.exp_add]
  rw [hprod, ← Real.exp_sum]
  congr 1
  have htr : ((Y : Matrix (Fin d) (Fin d) ℝ) * (Y : Matrix (Fin d) (Fin d) ℝ)).trace =
      ∑ i : Fin d, hY.eigenvalues i ^ 2 := by
    rw [← sq]
    simpa using hY.trace_pow_eq_sum_eigenvalues_pow 2
  have hlog : Real.log (1 - (Y : Matrix (Fin d) (Fin d) ℝ) * (Y : Matrix (Fin d) (Fin d) ℝ)).det =
      ∑ i : Fin d, Real.log (1 - hY.eigenvalues i ^ 2) := by
    have hpos : ∀ i : Fin d, 0 < 1 - hY.eigenvalues i ^ 2 := fun i ↦ by
      have hi := abs_lt.mp (heig i)
      nlinarith [hi.1, hi.2]
    rw [det_one_sub_sq_eq_prod hY, Real.log_prod fun i _ ↦ (hpos i).ne']
  rw [barrierPotential_def, htr, hlog, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Vanishing of `smoothBarrierWeight` whenever `1 ≤ ‖Y‖`. -/
theorem smoothBarrierWeight_eq_zero_of_one_le_norm {b α : ℝ} {d : ℕ}
    {Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hnorm : 1 ≤ ‖(Y : Matrix (Fin d) (Fin d) ℝ)‖) : smoothBarrierWeight b α Y = 0 := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd
    have h0 : (Y : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Matrix.ext fun i ↦ Fin.elim0 i
    rw [h0, norm_zero] at hnorm
    linarith
  have hY : (Y : Matrix (Fin d) (Fin d) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
  rw [hY.l2_opNorm_eq_norm_eigenvalues] at hnorm
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    (fun i : Fin d ↦ ‖hY.eigenvalues i‖₊)
  have hsup : ‖hY.eigenvalues‖ = ‖hY.eigenvalues i₀‖ := by
    rw [Pi.norm_def]
    exact congrArg NNReal.toReal hi₀
  have hi₀_ge : 1 ≤ |hY.eigenvalues i₀| := by
    rw [← Real.norm_eq_abs, ← hsup]
    exact hnorm
  rw [smoothBarrierWeight_def, det_spectralFun_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (scalarBarrierWeight_of_one_le_abs hi₀_ge)

/-- Nonnegativity of `smoothBarrierWeight`. -/
theorem smoothBarrierWeight_nonneg (b α : ℝ) {d : ℕ}
    (Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : 0 ≤ smoothBarrierWeight b α Y := by
  rw [smoothBarrierWeight_def, det_spectralFun_eq_prod]
  exact Finset.prod_nonneg fun i _ ↦ scalarBarrierWeight_nonneg b α _

/-- Upper bound `smoothBarrierWeight b α Y ≤ 1` when `0 ≤ b ≤ α`. -/
theorem smoothBarrierWeight_le_one {b α : ℝ} {d : ℕ} (hb : 0 ≤ b) (hbα : b ≤ α)
    (Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : smoothBarrierWeight b α Y ≤ 1 := by
  rw [smoothBarrierWeight_def, det_spectralFun_eq_prod]
  set eig := (Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2).eigenvalues
  simpa using prod_nonneg_le_prod' Finset.univ (fun i ↦ scalarBarrierWeight b α (eig i))
    (fun _ ↦ 1) (fun i _ ↦ scalarBarrierWeight_nonneg b α (eig i))
    (fun i _ ↦ scalarBarrierWeight_le_one hb hbα (eig i))

/-- Evenness of `smoothBarrierWeight`. -/
@[simp]
theorem smoothBarrierWeight_neg (b α : ℝ) {d : ℕ}
    (Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    smoothBarrierWeight b α (-Y) = smoothBarrierWeight b α Y := by
  rw [smoothBarrierWeight_def, smoothBarrierWeight_def, Matrix.spectralFun_def,
    Matrix.spectralFun_def]
  have hneg : ((-Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) =
      -(Y : Matrix (Fin d) (Fin d) ℝ) := rfl
  rw [hneg]
  have h1 : cfc (fun x : ℝ ↦ -x) (Y : Matrix (Fin d) (Fin d) ℝ) =
      -(Y : Matrix (Fin d) (Fin d) ℝ) := by
    change cfc (fun x : ℝ ↦ -id x) (Y : Matrix (Fin d) (Fin d) ℝ) = _
    rw [cfc_neg id _, cfc_id ℝ (Y : Matrix (Fin d) (Fin d) ℝ)]
  have hcw : ContinuousOn (scalarBarrierWeight b α)
      ((fun x : ℝ ↦ -x) '' spectrum ℝ (Y : Matrix (Fin d) (Fin d) ℝ)) :=
    ((Y : Matrix (Fin d) (Fin d) ℝ).finite_real_spectrum.image _).continuousOn _
  have hcn : ContinuousOn (fun x : ℝ ↦ -x) (spectrum ℝ (Y : Matrix (Fin d) (Fin d) ℝ)) :=
    continuous_neg.continuousOn
  have hcomp : cfc (fun x : ℝ ↦ scalarBarrierWeight b α (-x)) (Y : Matrix (Fin d) (Fin d) ℝ) =
      cfc (scalarBarrierWeight b α) (cfc (fun x : ℝ ↦ -x) (Y : Matrix (Fin d) (Fin d) ℝ)) :=
    cfc_comp (scalarBarrierWeight b α) (fun x : ℝ ↦ -x) (Y : Matrix (Fin d) (Fin d) ℝ) Y.2 hcw hcn
  rw [← h1, ← hcomp]
  congr 1
  exact cfc_congr fun x _ ↦ scalarBarrierWeight_even b α x

/-- Value of `smoothBarrierWeight` at zero. -/
@[simp]
theorem smoothBarrierWeight_zero (b α : ℝ) {d : ℕ} :
    smoothBarrierWeight b α (0 : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  have hnorm : ‖((0 : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
      Matrix (Fin d) (Fin d) ℝ)‖ < 1 := by simp
  rw [smoothBarrierWeight_eq_exp_neg_barrierPotential hnorm]
  simp

private lemma continuous_matrix_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) :=
  continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {N} hNM ↦ by
      rw [Real.dist_eq, dist_eq_norm] at *
      exact (Matrix.norm_apply_le_l2_opNorm (N - M) i j).trans_lt hNM⟩

/-- Continuous `C^1` regularity of `Matrix.det` with respect to the `ℓ²` operator norm. -/
theorem contDiff_det_l2Op (d : ℕ) :
    ContDiff ℝ 1 (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  let entryCLM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_matrix_entry i j }
  have hdet_eq : (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) = fun M ↦
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, entryCLM (σ i) i M := by
    ext M
    simp only [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [hdet_eq]
  fun_prop

/-- Global Fréchet differentiability of `smoothBarrierWeight b α` for `1 < α`. -/
theorem differentiable_smoothBarrierWeight {b α : ℝ} (d : ℕ) (hα : 1 < α) :
    Differentiable ℝ (smoothBarrierWeight b α :
      selfAdjoint (Matrix (Fin d) (Fin d) ℝ) → ℝ) := fun Y ↦
  ((contDiff_det_l2Op d).differentiable one_ne_zero
    (Matrix.spectralFun (scalarBarrierWeight b α) Y)).comp Y
    (Matrix.hasFDerivAt_spectralFun (contDiff_scalarBarrierWeight (b := b) hα) Y).differentiableAt

/-- Uniform bound on `‖fderiv ℝ (smoothBarrierWeight b α) Y‖` across all self-adjoint `Y`. -/
theorem exists_norm_fderiv_smoothBarrierWeight_le {b α : ℝ} (d : ℕ)
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ),
      ‖fderiv ℝ (smoothBarrierWeight b α) Y‖ ≤ C := by
  let w := scalarBarrierWeight b α
  obtain ⟨C_det, hC_det⟩ := (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) 1)
    |>.exists_bound_of_continuousOn
      ((contDiff_det_l2Op d).continuous_fderiv one_ne_zero).continuousOn
  set C₁ : ℝ := 2 * α * Real.exp (α - b)
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  refine ⟨max C_det 0 * (C₁ * (d : ℝ)), by positivity, fun Y ↦ ?_⟩
  have hspec_norm : ‖Matrix.spectralFun w Y‖ ≤ 1 := by
    have hY : (Y : Matrix (Fin d) (Fin d) ℝ).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
    have hU : (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) ∈
        unitary (Matrix (Fin d) (Fin d) ℝ) := hY.eigenvectorUnitary.2
    rw [Matrix.spectralFun_def, hY.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      CStarRing.norm_mul_mem_unitary _
        (by simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU),
      CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    dsimp only [w]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs,
      abs_of_nonneg (scalarBarrierWeight_nonneg b α _)]
    exact scalarBarrierWeight_le_one hb hbα _
  have hfderiv_eq : fderiv ℝ (smoothBarrierWeight b α) Y =
      (fderiv ℝ (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) (Matrix.spectralFun w Y)).comp
        (Matrix.daleckiiKreinCLM w Y) :=
    (((contDiff_det_l2Op d).differentiable one_ne_zero (Matrix.spectralFun w Y)).hasFDerivAt.comp Y
      (Matrix.hasFDerivAt_spectralFun (contDiff_scalarBarrierWeight (b := b) hα) Y)).fderiv
  rw [hfderiv_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  have hdet_le : ‖fderiv ℝ (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) (Matrix.spectralFun w Y)‖ ≤
      max C_det 0 := (hC_det (Matrix.spectralFun w Y)
    (by simpa [dist_zero_right] using hspec_norm)).trans (le_max_left _ _)
  have hdk_le : ‖Matrix.daleckiiKreinCLM w Y H‖ ≤ C₁ * (d : ℝ) * ‖H‖ := by
    have hY : (Y : Matrix (Fin d) (Fin d) ℝ).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
    set U : Matrix (Fin d) (Fin d) ℝ := ↑hY.eigenvectorUnitary
    have hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℝ) := hY.eigenvectorUnitary.2
    rw [Matrix.daleckiiKreinCLM_apply]
    change ‖U * Matrix.hadamard
        ((Matrix.dividedDiffMatrix w (Y : Matrix (Fin d) (Fin d) ℝ) hY).map (algebraMap ℝ ℝ))
        (Matrix.conjTranspose U * (H : Matrix (Fin d) (Fin d) ℝ) * U) *
      Matrix.conjTranspose U‖ ≤ _
    rw [CStarRing.norm_mul_mem_unitary _
        (by simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU),
      CStarRing.norm_mem_unitary_mul _ hU]
    have hconj_norm : ‖Matrix.conjTranspose U * (H : Matrix (Fin d) (Fin d) ℝ) * U‖ = ‖H‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ hU, CStarRing.norm_mem_unitary_mul _
        (by simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU)]
      rfl
    have hΓ : ∀ i j : Fin d,
        |(Matrix.dividedDiffMatrix w (Y : Matrix (Fin d) (Fin d) ℝ) hY) i j| ≤ C₁ := by
      intro i j
      rw [Matrix.dividedDiffMatrix_apply]
      rcases eq_or_ne (hY.eigenvalues j) (hY.eigenvalues i) with heq | hne
      · rw [heq, dslope_same]
        exact abs_deriv_scalarBarrierWeight_le hα hb hbα _
      · rw [dslope_of_ne _ hne, slope_def_field, abs_div]
        have hlt : min (hY.eigenvalues i) (hY.eigenvalues j) <
            max (hY.eigenvalues i) (hY.eigenvalues j) := min_lt_max.mpr hne.symm
        obtain ⟨c, _, hderiv_c⟩ := exists_hasDerivAt_eq_slope w (deriv w) hlt
          (fun z _ ↦ (hasDerivAt_scalarBarrierWeight hα z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hasDerivAt_scalarBarrierWeight hα z).differentiableAt.hasDerivAt)
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hderiv_c
        have habs_diff : |w (hY.eigenvalues j) - w (hY.eigenvalues i)| ≤
            C₁ * |hY.eigenvalues j - hY.eigenvalues i| := by
          rcases le_total (hY.eigenvalues i) (hY.eigenvalues j) with hij | hji
          · rw [min_eq_left hij, max_eq_right hij] at hderiv_c
            rw [← hderiv_c, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_deriv_scalarBarrierWeight_le hα hb hbα c)
              (abs_nonneg _)
          · rw [min_eq_right hji, max_eq_left hji] at hderiv_c
            rw [abs_sub_comm (w (hY.eigenvalues j)), abs_sub_comm (hY.eigenvalues j),
              ← hderiv_c, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_deriv_scalarBarrierWeight_le hα hb hbα c)
              (abs_nonneg _)
        exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr habs_diff
    set Γ := Matrix.dividedDiffMatrix w (Y : Matrix (Fin d) (Fin d) ℝ) hY
    set M := Matrix.conjTranspose U * (H : Matrix (Fin d) (Fin d) ℝ) * U
    refine Matrix.l2_opNorm_def (Matrix.hadamard (Γ.map (algebraMap ℝ ℝ)) M) ▸
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖(Matrix.hadamard (Γ.map (algebraMap ℝ ℝ)) M).toEuclideanLin y‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin d,
        ‖((Matrix.hadamard (Γ.map (algebraMap ℝ ℝ)) M).toEuclideanLin y).ofLp i‖ ^ 2 ≤
          (d : ℝ) * (C₁ * ‖M‖) ^ 2 * ‖y‖ ^ 2 := fun i ↦ calc
      ‖((Matrix.hadamard (Γ.map (algebraMap ℝ ℝ)) M).toEuclideanLin y).ofLp i‖ ^ 2
          = ‖∑ j : Fin d, Γ i j * M i j * y.ofLp j‖ ^ 2 := by
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        _ ≤ (∑ j : Fin d, (C₁ * ‖M‖) * ‖y.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              simp only [Real.norm_eq_abs, abs_mul]
              have hMij : |M i j| ≤ ‖M‖ := by
                simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M i j
              exact mul_le_mul_of_nonneg_right (mul_le_mul (hΓ i j) hMij
                (abs_nonneg _) hC₁_nonneg) (abs_nonneg _))) 2
        _ ≤ (∑ _j : Fin d, (C₁ * ‖M‖) ^ 2) * ∑ j : Fin d, ‖y.ofLp j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ C₁ * ‖M‖) (fun j ↦ ‖y.ofLp j‖)
        _ = (d : ℝ) * (C₁ * ‖M‖) ^ 2 * ‖y‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq ?_
    simp [hconj_norm]
    ring
  calc ‖fderiv ℝ (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) (Matrix.spectralFun w Y)
          (Matrix.daleckiiKreinCLM w Y H)‖
      ≤ ‖fderiv ℝ (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) (Matrix.spectralFun w Y)‖ *
          ‖Matrix.daleckiiKreinCLM w Y H‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C_det 0 * (C₁ * (d : ℝ) * ‖H‖) :=
        mul_le_mul hdet_le hdk_le (norm_nonneg _) (le_max_right _ _)
    _ = max C_det 0 * (C₁ * (d : ℝ)) * ‖H‖ := by ring

/-- Uniform bound `‖smoothBarrierWeight b α Y • (1 - Y)⁻¹‖ ≤ exp (α - b) * (2^(α - 1) * 2^α)`
for `0 ≤ b ≤ α` and `1 < α` across all self-adjoint `Y`. -/
theorem norm_smoothBarrierWeight_smul_inv_one_sub_le {b α : ℝ} {d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    ‖smoothBarrierWeight b α Y • (1 - (Y : Matrix (Fin d) (Fin d) ℝ))⁻¹‖ ≤
      Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α) := by
  set Ym : Matrix (Fin d) (Fin d) ℝ := (Y : Matrix (Fin d) (Fin d) ℝ)
  rcases lt_or_ge ‖Ym‖ 1 with hlt | hge
  · have hY : Ym.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
    rw [norm_smul, Real.norm_of_nonneg (smoothBarrierWeight_nonneg b α Y)]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have h0 : (1 - Ym)⁻¹ = 0 := Matrix.ext fun i ↦ Fin.elim0 i
      rw [h0, norm_zero, mul_zero]
      positivity
    · have hdiag : (1 - Ym)⁻¹ =
          Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hY.eigenvectorUnitary
            (Matrix.diagonal fun i ↦ (1 - hY.eigenvalues i)⁻¹) := by
        refine Matrix.inv_eq_right_inv ?_
        have h1Y : 1 - Ym =
            Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hY.eigenvectorUnitary
              (Matrix.diagonal fun i ↦ 1 - hY.eigenvalues i) := by
          nth_rw 1 [← one_smul ℝ Ym]
          rw [hY.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : ℝ)]
          congr 2
          ext i
          simp
        rw [h1Y, ← map_mul]
        have hd1 : (Matrix.diagonal fun i ↦ 1 - hY.eigenvalues i) *
            (Matrix.diagonal fun i ↦ (1 - hY.eigenvalues i)⁻¹) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hi := abs_lt.mp ((abs_eigenvalue_le_l2_opNorm hY i).trans_lt hlt)
            simp [show 1 - hY.eigenvalues i ≠ 0 by linarith]
          · simp [hij]
        rw [hd1, map_one]
      have hU : (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) ∈
          unitary (Matrix (Fin d) (Fin d) ℝ) := hY.eigenvectorUnitary.2
      have hinv_norm : ‖(1 - Ym)⁻¹‖ = ‖fun i : Fin d ↦ (1 - hY.eigenvalues i)⁻¹‖ := by
        rw [hdiag, Unitary.conjStarAlgAut_apply, CStarRing.norm_mul_mem_unitary _
          (by simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU),
          CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal]
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ ‖(1 - hY.eigenvalues i)⁻¹‖₊)
      have hsup : ‖fun i : Fin d ↦ (1 - hY.eigenvalues i)⁻¹‖ = ‖(1 - hY.eigenvalues i₀)⁻¹‖ := by
        rw [Pi.norm_def]
        exact congrArg NNReal.toReal hi₀
      have hi₀_lt := abs_lt.mp ((abs_eigenvalue_le_l2_opNorm hY i₀).trans_lt hlt)
      have h1m_pos : 0 < 1 - hY.eigenvalues i₀ := by linarith
      have h1p_pos : 0 < 1 + hY.eigenvalues i₀ := by linarith
      rw [hinv_norm, hsup, Real.norm_of_nonneg (inv_nonneg.mpr h1m_pos.le),
        smoothBarrierWeight_def, det_spectralFun_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← mul_assoc,
        mul_comm _ (1 - _)⁻¹]
      have hprod_le :
          ∏ i ∈ Finset.univ.erase i₀, scalarBarrierWeight b α (hY.eigenvalues i) ≤ 1 := by
        simpa using prod_nonneg_le_prod' (Finset.univ.erase i₀)
          (fun i ↦ scalarBarrierWeight b α (hY.eigenvalues i)) (fun _ ↦ 1)
          (fun i _ ↦ scalarBarrierWeight_nonneg b α (hY.eigenvalues i))
          (fun i _ ↦ scalarBarrierWeight_le_one hb hbα (hY.eigenvalues i))
      have hfac_le : (1 - hY.eigenvalues i₀)⁻¹ * scalarBarrierWeight b α (hY.eigenvalues i₀) ≤
          Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α) := by
        rw [scalarBarrierWeight_of_abs_lt_one ((abs_eigenvalue_le_l2_opNorm hY i₀).trans_lt hlt)]
        have hrpow_eq : (1 - hY.eigenvalues i₀)⁻¹ * (1 - hY.eigenvalues i₀ ^ 2) ^ α =
            (1 - hY.eigenvalues i₀) ^ (α - 1) * (1 + hY.eigenvalues i₀) ^ α := by
          rw [show 1 - hY.eigenvalues i₀ ^ 2 =
                (1 - hY.eigenvalues i₀) * (1 + hY.eigenvalues i₀) by ring,
            Real.mul_rpow h1m_pos.le h1p_pos.le, Real.rpow_sub_one h1m_pos.ne']
          field_simp
        rw [mul_left_comm, hrpow_eq]
        have hexp : Real.exp ((α - b) * hY.eigenvalues i₀ ^ 2) ≤ Real.exp (α - b) :=
          (exp_sub_mul_sq_le (b := b) (α := α)
            (by nlinarith [hi₀_lt.1, hi₀_lt.2])).trans_eq (by rw [max_eq_left (sub_nonneg.mpr hbα)])
        exact mul_le_mul hexp
          (mul_le_mul (Real.rpow_le_rpow h1m_pos.le (by linarith) (by linarith))
            (Real.rpow_le_rpow h1p_pos.le (by linarith) (by linarith))
            (Real.rpow_nonneg h1p_pos.le _) (by positivity))
          (by positivity) (Real.exp_pos _).le
      simpa only [mul_assoc] using (mul_le_mul hfac_le hprod_le
        (Finset.prod_nonneg fun i _ ↦ scalarBarrierWeight_nonneg b α _) (by positivity)).trans_eq
        (mul_one _)
  · rw [smoothBarrierWeight_eq_zero_of_one_le_norm hge, zero_smul, norm_zero]
    positivity

end MatrixWeight

end Papers.arxiv_2609_16100
