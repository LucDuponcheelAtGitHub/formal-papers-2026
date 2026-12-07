module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Sobko, "Maximal Transcendentality of
   the Double-Scaled PCM", arXiv:2606.09972 (v2), https://arxiv.org/abs/2606.09972v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09972.ZetaRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc

import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-$b$ Expansion, Contraction Mapping, and Explicit Vacuum Energy

Formalization of the coordinate-space Double-Scaled PCM integral equation, kernel Taylor series,
boundary-eliminated contraction mapping for small $b$, iterative polynomial recursion $\phi_n(x)$,
and explicit vacuum energy expansion up to $b^{13}/\pi^{13}$ from Evgeny Sobko,
*Maximal Transcendentality of the Double-Scaled PCM* (`arXiv:2606.09972v2`), under standard Lean
axioms.

## Formalization Notes
None.
-/

public section
noncomputable section

open scoped Topology NNReal BoundedContinuousFunction
open Filter MeasureTheory

namespace Papers.arxiv_2606_09972

/-! ### 1. Coordinate Kernel $\mathcal{K}(t)$ and Small-$t$ Series -/

/-- Coordinate-space Bethe-ansatz kernel
$\mathcal{K}(t) = \frac{1}{\pi^2}\bigl(2\psi(1) - \psi(1 - \frac{it}{\pi}) -
\psi(1 + \frac{it}{\pi})\bigr)$. -/
def dsKernel (t : ℝ) : ℝ := (Real.pi ^ 2)⁻¹ * (2 * (Complex.digamma 1).re -
  (Complex.digamma (1 - Complex.I * t / Real.pi)).re -
  (Complex.digamma (1 + Complex.I * t / Real.pi)).re)
theorem dsKernel_def (t : ℝ) : dsKernel t = (Real.pi ^ 2)⁻¹ * (2 * (Complex.digamma 1).re -
    (Complex.digamma (1 - Complex.I * t / Real.pi)).re -
    (Complex.digamma (1 + Complex.I * t / Real.pi)).re) := by rfl
@[simp] theorem dsKernel_zero : dsKernel 0 = 0 := by simp [dsKernel_def]; ring
@[simp] theorem dsKernel_neg (t : ℝ) : dsKernel (-t) = dsKernel t := by
  simp only [dsKernel_def, Complex.ofReal_neg, mul_neg, neg_div, sub_eq_add_neg, neg_neg]; ring

/-- The coordinate kernel `dsKernel` is continuous on all of `ℝ`. -/
theorem continuous_dsKernel : Continuous dsKernel := by
  have hc (s : ℝ) : Continuous fun t : ℝ ↦
      (Complex.digamma (1 + Complex.I * ((s * t : ℝ) : ℂ) / Real.pi)).re := by
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hnp (k : ℕ) (h : (1 + Complex.I * ((s * t : ℝ) : ℂ) / Real.pi) + k = 0) : False := by
      have hre := congrArg Complex.re h
      rw [mul_div_assoc, ← Complex.ofReal_div] at hre; simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ((by simpa [funext Complex.polygamma_zero] using (Complex.analyticAt_polygamma 0
      hnp).continuousAt : ContinuousAt Complex.digamma _)).comp (by fun_prop)
  exact continuous_const.mul ((continuous_const.sub (by
    simpa [sub_eq_add_neg, mul_neg, neg_div] using hc (-1))).sub (by simpa using hc 1))

private theorem hurwitzZetaNat_one_eq_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    SelbergClass.hurwitzZetaNat k 1 = riemannZeta (k : ℂ) := by
  rw [SelbergClass.hurwitzZetaNat_def, zeta_eq_tsum_one_div_nat_add_one_cpow
    (by simpa using (show (1 : ℝ) < k by exact_mod_cast (by omega : 1 < k)))]
  exact tsum_congr fun n ↦ by rw [Complex.cpow_natCast]

/-- Small-$t$ Taylor expansion `\eqref{Ksmallb}`: for $|t| < \pi$,
$\mathcal{K}(t) = \sum_{m=1}^\infty \frac{2(-1)^m \zeta(2m+1)}{\pi^{2m+2}} t^{2m}$. -/
theorem hasSum_dsKernel_small {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun m : ℕ ↦ 2 * (-1 : ℝ) ^ (m + 1) * (riemannZeta (2 * m + 3 : ℕ)).re /
      Real.pi ^ (2 * m + 4) * t ^ (2 * m + 2)) (dsKernel t) := by
  let w : ℂ := Complex.I * (t : ℂ) / (Real.pi : ℂ)
  have hw : ‖w‖ < (1 : ℂ).re := by
    rw [Complex.one_re, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le,
      div_lt_one Real.pi_pos]; exact ht
  have hw_neg : ‖-w‖ < (1 : ℂ).re := by simpa [norm_neg] using hw
  have h1 := SelbergClass.digamma_sub_digamma_eq_tsum (z := 1) (w := w) (by simp) hw
  have h2 := SelbergClass.digamma_sub_digamma_eq_tsum (z := 1) (w := -w) (by simp) hw_neg
  have hs1 := SelbergClass.summable_pow_mul_hurwitzZetaNat (z := 1) (w := w) (by simp) hw
  have hs2 := SelbergClass.summable_pow_mul_hurwitzZetaNat (z := 1) (w := -w) (by simp) hw_neg
  have heq : (∑' k : ℕ, w ^ (k + 1) * SelbergClass.hurwitzZetaNat (k + 2) 1) +
      (∑' k : ℕ, (-w) ^ (k + 1) * SelbergClass.hurwitzZetaNat (k + 2) 1) =
      2 * Complex.digamma 1 - Complex.digamma (1 - w) - Complex.digamma (1 + w) := by
    rw [sub_neg_eq_add] at h2; linear_combination h1 + h2
  have hsum : HasSum (fun k : ℕ ↦ (w ^ (k + 1) + (-w) ^ (k + 1)) *
      SelbergClass.hurwitzZetaNat (k + 2) 1)
      (2 * Complex.digamma 1 - Complex.digamma (1 - w) - Complex.digamma (1 + w)) := by
    simpa [heq] using (hs1.hasSum.add hs2.hasSum).congr_fun fun k ↦ by ring
  have hodd : HasSum (fun m : ℕ ↦ (w ^ (2 * m + 2) + (-w) ^ (2 * m + 2)) *
      SelbergClass.hurwitzZetaNat (2 * m + 3) 1)
      (2 * Complex.digamma 1 - Complex.digamma (1 - w) - Complex.digamma (1 + w)) := by
    refine ((Function.Injective.hasSum_iff (g := fun m : ℕ ↦ 2 * m + 1) (fun _ _ h ↦ by
        dsimp at h; omega) fun k hk ↦ by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by omega, pow_succ', pow_succ', neg_mul,
          show (-w) ^ (2 * m) = w ^ (2 * m) by rw [pow_mul, neg_sq, ← pow_mul]]; ring
      · exact absurd ⟨m, rfl⟩ hk).mpr hsum).congr_fun fun m ↦ by
      simp [show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 1 + 2 = 2 * m + 3 by omega]
  have hre := Complex.hasSum_re (hodd.mul_left ((Real.pi ^ 2)⁻¹ : ℂ))
  rw [show (((Real.pi ^ 2)⁻¹ : ℂ) * (2 * Complex.digamma 1 - Complex.digamma (1 - w) -
      Complex.digamma (1 + w))).re = dsKernel t by
    rw [show ((Real.pi ^ 2)⁻¹ : ℂ) = (((Real.pi ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, dsKernel_def]; simp [w]] at hre
  refine hre.congr_fun fun m ↦ ?_
  have hev : (-w) ^ (2 * m + 2) = w ^ (2 * m + 2) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_sq, ← pow_mul]
  have htm : (((Real.pi ^ 2)⁻¹ : ℂ) * ((w ^ (2 * m + 2) + (-w) ^ (2 * m + 2)) *
      SelbergClass.hurwitzZetaNat (2 * m + 3) 1)) = (((2 * (-1 : ℝ) ^ (m + 1) /
      Real.pi ^ (2 * m + 4) * t ^ (2 * m + 2) : ℝ) : ℂ) * riemannZeta (2 * m + 3 : ℕ)) := by
    rw [hev, hurwitzZetaNat_one_eq_riemannZeta (by omega), show w ^ (2 * m + 2) = (-1 : ℂ) ^
        (m + 1) * (t : ℂ) ^ (2 * m + 2) / (Real.pi : ℂ) ^ (2 * m + 2) by
      dsimp [w]; rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, div_pow, mul_pow,
        Complex.I_sq, neg_one_mul, neg_div, neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul,
        ← pow_mul, mul_comm 2 (m + 1)]; ring]
    push_cast; rw [show 2 * m + 4 = 2 + (2 * m + 2) by omega, pow_add]; ring
  rw [htm, Complex.re_ofReal_mul]; ring

/-- `tsum` form of the small-$t$ Taylor expansion `\eqref{Ksmallb}`. -/
theorem dsKernel_eq_tsum_small {t : ℝ} (ht : |t| < Real.pi) :
    dsKernel t = ∑' m : ℕ, 2 * (-1 : ℝ) ^ (m + 1) * (riemannZeta (2 * m + 3 : ℕ)).re /
      Real.pi ^ (2 * m + 4) * t ^ (2 * m + 2) := (hasSum_dsKernel_small ht).tsum_eq.symm

/-- Elementary bound $|\zeta(k)| \le 1 + \frac{1}{k - 1}$ for integer $k \ge 2$. -/
theorem abs_riemannZeta_nat_re_le {k : ℕ} (hk : 2 ≤ k) :
    |(riemannZeta (k : ℕ)).re| ≤ 1 + 1 / ((k : ℝ) - 1) := by
  have h := SelbergClass.norm_hurwitzZetaNat_le hk (z := 1) (by simp)
  rw [hurwitzZetaNat_one_eq_riemannZeta hk] at h
  simp only [Complex.one_re, one_pow, one_div, inv_one, mul_one] at h
  exact (Complex.abs_re_le_norm _).trans (by simpa [one_div] using h)

private theorem abs_riemannZeta_odd_le (m : ℕ) :
    |(riemannZeta (2 * m + 3 : ℕ)).re| ≤ 3 / 2 := by
  have h := abs_riemannZeta_nat_re_le (k := 2 * m + 3) (by omega)
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤
    ((2 * m + 3 : ℕ) : ℝ) - 1 by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])]

private theorem abs_dsKernel_term_le {u : ℝ} (hu : |u| ≤ 1) (m : ℕ) :
    |2 * (-1 : ℝ) ^ (m + 1) * (riemannZeta (2 * m + 3 : ℕ)).re /
      Real.pi ^ (2 * m + 4) * u ^ (2 * m + 2)| ≤ (1 / 27 : ℝ) * (1 / 9 : ℝ) ^ m := by
  have hzeta := abs_riemannZeta_odd_le m; have hpi3 := Real.pi_gt_three
  have hupow : |u| ^ (2 * m + 2) ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
  have hpipow : (3 : ℝ) ^ (2 * m + 4) ≤ Real.pi ^ (2 * m + 4) := by gcongr
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |(riemannZeta (2 * m + 3 : ℕ)).re| / Real.pi ^ (2 * m + 4) * |u| ^ (2 * m + 2)
      ≤ 2 * (3 / 2) / (3 : ℝ) ^ (2 * m + 4) * 1 := by gcongr
    _ = (1 / 27 : ℝ) * (1 / 9 : ℝ) ^ m := by
        rw [show (3 : ℝ) ^ (2 * m + 4) = 81 * (9 : ℝ) ^ m by
          rw [pow_add, pow_mul]; norm_num; ring, div_pow, one_pow]; ring

/-- Uniform bound on $|t| \le 1$: $|\mathcal{K}(t)| \le \frac{1}{24}$. -/
theorem abs_dsKernel_le_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : |dsKernel t| ≤ 1 / 24 := by
  have hsum := hasSum_dsKernel_small (ht.trans_lt (by linarith [Real.pi_gt_three]))
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 27 : ℝ) * (1 / 9 : ℝ) ^ m) (1 / 24 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 27 : ℝ) using 1; norm_num
  rw [← hsum.tsum_eq]
  have hnorm := norm_tsum_le_tsum_norm hsum.summable.norm; rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans ((hsum.summable.norm.tsum_le_tsum (fun m ↦ by
    simpa only [Real.norm_eq_abs] using abs_dsKernel_term_le ht m) hgeom.summable).trans_eq
    hgeom.tsum_eq)

/-! ### 2. Integral Equation, Vacuum Energy, and Small-$b$ Contraction -/

/-- Predicate asserting `(ε, δ)` solves `\eqref{DSinCoord}` on `[-b, b]` with `ε (±b) = 0`. -/
def IsDsSolution (b : ℝ) (ε : ℝ → ℝ) (δ : ℝ) : Prop := ContinuousOn ε (Set.Icc (-b) b) ∧
  ε (-b) = 0 ∧ ε b = 0 ∧
  ∀ t ∈ Set.Icc (-b) b, ε t + ∫ t' in (-b)..b, dsKernel (t - t') * ε t' = δ - t ^ 2 / 2
theorem isDsSolution_def (b : ℝ) (ε : ℝ → ℝ) (δ : ℝ) : IsDsSolution b ε δ ↔
    ContinuousOn ε (Set.Icc (-b) b) ∧ ε (-b) = 0 ∧ ε b = 0 ∧
      ∀ t ∈ Set.Icc (-b) b, ε t + ∫ t' in (-b)..b, dsKernel (t - t') * ε t' = δ - t ^ 2 / 2 :=
  Iff.rfl

/-- Coordinate-space vacuum energy `E = (4 π³)⁻¹ ∫_{-b}^b ε(t) dt` (`\eqref{DSenergy}`). -/
def dsEnergy (b : ℝ) (ε : ℝ → ℝ) : ℝ := (4 * Real.pi ^ 3)⁻¹ * ∫ t in (-b)..b, ε t
theorem dsEnergy_def (b : ℝ) (ε : ℝ → ℝ) :
    dsEnergy b ε = (4 * Real.pi ^ 3)⁻¹ * ∫ t in (-b)..b, ε t := by rfl

/-- Boundary-eliminated integral operator on $C([-1, 1], \mathbb{R})$. -/
def smallBOperator (b : ℝ) (φ : C(Set.Icc (-1 : ℝ) 1, ℝ)) : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := (1 - (x : ℝ) ^ 2) / 2 - b * ∫ y in (-1 : ℝ)..1,
    (dsKernel (b * ((x : ℝ) - y)) - dsKernel (b * (1 - y))) *
      φ (Set.projIcc (-1) 1 (by norm_num) y)
  continuous_toFun := Continuous.sub (by fun_prop) (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_dsKernel.comp (by fun_prop)).sub (continuous_dsKernel.comp
        (by fun_prop))).mul (φ.continuous.comp ((continuous_projIcc (h := by norm_num)).comp
        continuous_snd))) (-1) 1))
theorem smallBOperator_def (b : ℝ) (φ : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ⇑(smallBOperator b φ) =
    fun (x : Set.Icc (-1 : ℝ) 1) ↦ (1 - (x : ℝ) ^ 2) / 2 - b * ∫ y in (-1 : ℝ)..1,
      (dsKernel (b * ((x : ℝ) - y)) - dsKernel (b * (1 - y))) *
        φ (Set.projIcc (-1) 1 (by norm_num) y) := by rfl
@[simp] theorem smallBOperator_apply (b : ℝ) (φ : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (x : Set.Icc (-1 : ℝ) 1) : smallBOperator b φ x = (1 - (x : ℝ) ^ 2) / 2 -
      b * ∫ y in (-1 : ℝ)..1, (dsKernel (b * ((x : ℝ) - y)) - dsKernel (b * (1 - y))) *
        φ (Set.projIcc (-1) 1 (by norm_num) y) := by rfl

/-- Evenness predicate on $C([-1, 1], \mathbb{R})$: $\phi(-x) = \phi(x)$ on $[-1, 1]$. -/
def IsEvenOnUnit (φ : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Prop := ∀ x : Set.Icc (-1 : ℝ) 1,
  φ ⟨-x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩ = φ x
theorem isEvenOnUnit_def (φ : C(Set.Icc (-1 : ℝ) 1, ℝ)) : IsEvenOnUnit φ ↔
    ∀ x : Set.Icc (-1 : ℝ) 1,
      φ ⟨-x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩ = φ x := Iff.rfl
theorem smallBOperator_apply_one (b : ℝ) (φ : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    smallBOperator b φ ⟨1, by norm_num⟩ = 0 := by simp

theorem smallBOperator_isEvenOnUnit (b : ℝ) {φ : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hφ : IsEvenOnUnit φ) : IsEvenOnUnit (smallBOperator b φ) := by
  intro x; simp only [smallBOperator_apply, neg_sq]; congr 2
  let p := Set.projIcc (-1 : ℝ) 1 (by norm_num)
  have hsplit (c : ℝ) : ∫ y in (-1 : ℝ)..1, (dsKernel (b * (c - y)) - dsKernel (b * (1 - y))) *
      φ (p y) = (∫ y in (-1 : ℝ)..1, dsKernel (b * (c - y)) * φ (p y)) -
      ∫ y in (-1 : ℝ)..1, dsKernel (b * (1 - y)) * φ (p y) := by
    have hi (d : ℝ) : IntervalIntegrable (fun y ↦ dsKernel (b * (d - y)) * φ (p y)) volume
        (-1) 1 := ((continuous_dsKernel.comp (by fun_prop)).mul
      (φ.continuous.comp continuous_projIcc)).intervalIntegrable (-1) 1
    simp_rw [sub_mul]; exact intervalIntegral.integral_sub (hi c) (hi 1)
  have hcomp := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (f := fun y : ℝ ↦ dsKernel (b * (-x.1 - y)) * φ (p y))
  simp only [neg_neg] at hcomp; rw [hsplit (-x.1), hsplit x.1, ← hcomp]; congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
  have hy' : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [show b * (-x.1 - -y) = -(b * (x.1 - y)) by ring, dsKernel_neg]
  simp only [p, Set.projIcc_of_mem (by norm_num) hy', Set.projIcc_of_mem (by norm_num) hy]
  exact congrArg _ (hφ ⟨y, hy⟩)

private theorem integral_rescaled_kernel_diff {b c : ℝ} (hb : 0 < b) {ε : ℝ → ℝ}
    (hcont : ContinuousOn ε (Set.Icc (-b) b)) (φ : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hscale : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      b⁻¹ ^ 2 * ε (b * y) = φ (Set.projIcc (-1) 1 (by norm_num) y)) :
    ∫ y in (-1 : ℝ)..1, (dsKernel (b * (c - y)) - dsKernel (b * (1 - y))) *
        φ (Set.projIcc (-1) 1 (by norm_num) y) = b⁻¹ * (b⁻¹ ^ 2 *
      ((∫ t' in (-b)..b, dsKernel (b * c - t') * ε t') -
        ∫ t' in (-b)..b, dsKernel (b - t') * ε t')) := by
  have hint (a : ℝ) : IntervalIntegrable (fun t' ↦ dsKernel (a - t') * ε t') volume (-b) b :=
    ((continuous_dsKernel.comp (by fun_prop)).continuousOn.mul hcont).intervalIntegrable_of_Icc
      (by linarith)
  have hsub := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) (c := b)
    (f := fun t' ↦ b⁻¹ ^ 2 * (dsKernel (b * c - t') * ε t' - dsKernel (b - t') * ε t')) hb.ne'
  simp only [mul_neg, mul_one, smul_eq_mul] at hsub
  have hcongr : ∫ y in (-1 : ℝ)..1, (dsKernel (b * (c - y)) - dsKernel (b * (1 - y))) *
      φ (Set.projIcc (-1) 1 (by norm_num) y) = ∫ y in (-1 : ℝ)..1, b⁻¹ ^ 2 *
        (dsKernel (b * c - b * y) * ε (b * y) - dsKernel (b - b * y) * ε (b * y)) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      rw [← hscale y hy, mul_sub, mul_sub, mul_one]; ring
  rw [hcongr, hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint _)
    (hint _)]

/-- Equivalence (forward): an even fixed point of `smallBOperator b` yields `IsDsSolution b`. -/
theorem isDsSolution_of_fixedPt {b : ℝ} (hb : 0 < b) {φ : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hfix : smallBOperator b φ = φ) (heven : IsEvenOnUnit φ) :
    let ε : ℝ → ℝ := fun t ↦ b ^ 2 * φ (Set.projIcc (-1) 1 (by norm_num) (t / b))
    let δ : ℝ := b ^ 2 / 2 + ∫ t' in (-b)..b, dsKernel (b - t') * ε t'
    IsDsSolution b ε δ := by
  intro ε δ
  have hcont : ContinuousOn ε (Set.Icc (-b) b) :=
    (continuous_const.mul (φ.continuous.comp (continuous_projIcc.comp (by fun_prop)))).continuousOn
  have h1 : φ ⟨1, by norm_num⟩ = 0 := by rw [← hfix]; exact smallBOperator_apply_one b φ
  refine ⟨hcont, ?_, ?_, fun t ht ↦ ?_⟩
  · dsimp [ε]; rw [neg_div, div_self hb.ne', Set.projIcc_left (by norm_num),
      show (⟨-1, by norm_num⟩ : Set.Icc (-1 : ℝ) 1) = ⟨-(1 : ℝ), by norm_num, by norm_num⟩
        from rfl, heven ⟨1, by norm_num⟩, h1, mul_zero]
  · dsimp [ε]; rw [div_self hb.ne', Set.projIcc_right (by norm_num), h1, mul_zero]
  · let x : Set.Icc (-1 : ℝ) 1 := ⟨t / b, (le_div_iff₀ hb).mpr (by linarith [ht.1]),
      (div_le_iff₀ hb).mpr (by linarith [ht.2])⟩
    have hfx := congrFun (congrArg (⇑) hfix.symm) x
    rw [smallBOperator_apply, integral_rescaled_kernel_diff hb hcont φ fun y _ ↦ by
      dsimp [ε]; rw [mul_div_cancel_left₀ _ hb.ne']; field_simp [hb.ne']] at hfx
    have hmul := congrArg (b ^ 2 * ·) hfx
    rw [← show ε t = b ^ 2 * φ x by dsimp [ε]; rw [Set.projIcc_of_mem (by norm_num) x.2],
      show b * x.1 = t by dsimp [x]; field_simp [hb.ne']] at hmul
    have hxt : x.1 = t / b := rfl
    rw [hxt] at hmul; field_simp [hb.ne'] at hmul; dsimp [δ]; linarith

/-- Equivalence (converse): any solution of `IsDsSolution b` rescales to a fixed point. -/
theorem fixedPt_of_isDsSolution {b : ℝ} (hb : 0 < b) {ε : ℝ → ℝ} {δ : ℝ}
    (hsol : IsDsSolution b ε δ) :
    ∃ φ : C(Set.Icc (-1 : ℝ) 1, ℝ), smallBOperator b φ = φ ∧
      (∀ x : Set.Icc (-1 : ℝ) 1, φ x = b⁻¹ ^ 2 * ε (b * x.1)) ∧
      (∀ t ∈ Set.Icc (-b) b, ε t = b ^ 2 * φ (Set.projIcc (-1) 1 (by norm_num) (t / b))) ∧
      δ = b ^ 2 / 2 + ∫ t' in (-b)..b, dsKernel (b - t') * ε t' := by
  rcases hsol with ⟨hcont, _, hbc, heq⟩
  let φ : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ b⁻¹ ^ 2 * ε (b * x.1), continuous_const.mul
    (hcont.comp_continuous (by fun_prop) fun x ↦ ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩)⟩
  have hδ : δ = b ^ 2 / 2 + ∫ t' in (-b)..b, dsKernel (b - t') * ε t' := by
    have h0 := heq b ⟨by linarith, le_rfl⟩; rw [hbc, zero_add] at h0; linarith
  refine ⟨φ, ?_, fun _ ↦ rfl, fun t ht ↦ ?_, hδ⟩
  · ext x; rw [smallBOperator_apply, integral_rescaled_kernel_diff hb hcont φ fun y hy ↦ by
      rw [Set.projIcc_of_mem (by norm_num) hy]; rfl]
    have htx := heq (b * x.1) ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
    rw [show (b * x.1) ^ 2 = b ^ 2 * x.1 ^ 2 by ring] at htx
    dsimp [φ]; field_simp [hb.ne']; simp_rw [mul_comm x.1 b]; linarith
  · have hmem : t / b ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hb).mpr (by linarith [ht.1]), (div_le_iff₀ hb).mpr (by linarith [ht.2])⟩
    dsimp [φ]; rw [Set.projIcc_of_mem (by norm_num) hmem, mul_div_cancel₀ _ hb.ne']
    field_simp [hb.ne']

private theorem abs_b_mul_sub_le_one {b a y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : |b * (a - y)| ≤ 1 := by
  have hay : |a - y| ≤ 2 := abs_le.mpr ⟨by linarith [ha.1, hy.2], by linarith [ha.2, hy.1]⟩
  rw [abs_mul, abs_of_nonneg hb0]; nlinarith [abs_nonneg (a - y)]

/-- **Contraction Theorem**: for `0 ≤ b ≤ 1/2`, `smallBOperator b` is a contraction on
$C([-1, 1], \mathbb{R})$ with Lipschitz constant `1 / 12`. -/
theorem contractingWith_smallBOperator {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    ContractingWith (1 / 12 : ℝ≥0) (smallBOperator b) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
  rw [ContinuousMap.dist_le (by positivity)]; intro x; rw [Real.dist_eq]
  let K (y : ℝ) : ℝ := dsKernel (b * ((x : ℝ) - y)) - dsKernel (b * (1 - y))
  let p := Set.projIcc (-1 : ℝ) 1 (by norm_num)
  have hi (ψ : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
      IntervalIntegrable (fun y : ℝ ↦ K y * ψ (p y)) volume (-1) 1 :=
    (((continuous_dsKernel.comp (by fun_prop)).sub (continuous_dsKernel.comp (by fun_prop))).mul
      (ψ.continuous.comp continuous_projIcc)).intervalIntegrable (-1) 1
  have hsub : smallBOperator b φ₁ x - smallBOperator b φ₂ x =
      -b * ∫ y in (-1 : ℝ)..1, K y * (φ₁ (p y) - φ₂ (p y)) := by
    simp only [smallBOperator_apply]
    rw [show ∀ a c d : ℝ, (a - b * c) - (a - b * d) = -b * (c - d) by intros; ring,
      ← intervalIntegral.integral_sub (hi φ₁) (hi φ₂)]
    exact congrArg (-b * ·) (intervalIntegral.integral_congr fun y _ ↦ by ring)
  have hbound : ‖∫ y in (-1 : ℝ)..1, K y * (φ₁ (p y) - φ₂ (p y))‖ ≤
      (1 / 12 : ℝ) * dist φ₁ φ₂ * |(1 : ℝ) - (-1)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    have hk_bd : |K y| ≤ 1 / 12 := (abs_sub _ _).trans (by
      linarith [abs_dsKernel_le_of_abs_le_one (abs_b_mul_sub_le_one hb0 hb1 x.2 ⟨hy.1.le, hy.2⟩),
        abs_dsKernel_le_of_abs_le_one (abs_b_mul_sub_le_one (a := (1 : ℝ)) hb0 hb1
          ⟨by norm_num, by norm_num⟩ ⟨hy.1.le, hy.2⟩)])
    have hphi_bd : |φ₁ (p y) - φ₂ (p y)| ≤ dist φ₁ φ₂ := by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := φ₁) (g := φ₂) (p y)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hk_bd hphi_bd (abs_nonneg _) (by norm_num)
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg hb0, Real.norm_eq_abs,
    show |(1 : ℝ) - (-1)| = 2 by norm_num] at *
  nlinarith [mul_le_mul_of_nonneg_left hbound hb0, show (0 : ℝ) ≤ dist φ₁ φ₂ from dist_nonneg,
    show ((1 / 12 : ℝ≥0) : ℝ) = 1 / 12 by norm_num]

/-- Unique fixed point of `smallBOperator b` in $C([-1, 1], \mathbb{R})$ for $0 \le b \le 1/2$
(and `0` outside that range). -/
def smallBPhi (b : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  if hb : 0 ≤ b ∧ b ≤ 1 / 2 then
    let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (-1 : ℝ) 1) ℝ
    let hf : ContractingWith (1 / 12 : ℝ≥0) (fun f ↦ e (smallBOperator b (e.symm f))) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ by simpa [e.dist_eq, e.symm.dist_eq]
        using (contractingWith_smallBOperator hb.1 hb.2).2.dist_le_mul (e.symm f) (e.symm g)⟩
    e.symm hf.fixedPoint
  else 0
theorem smallBPhi_def (b : ℝ) : smallBPhi b = if hb : 0 ≤ b ∧ b ≤ 1 / 2 then
      let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (-1 : ℝ) 1) ℝ
      let hf : ContractingWith (1 / 12 : ℝ≥0) (fun f ↦ e (smallBOperator b (e.symm f))) :=
        ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ by simpa [e.dist_eq, e.symm.dist_eq]
          using (contractingWith_smallBOperator hb.1 hb.2).2.dist_le_mul (e.symm f) (e.symm g)⟩
      e.symm hf.fixedPoint
    else 0 := by rfl

private theorem contractingWith_bcfOp {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (-1 : ℝ) 1) ℝ
    ContractingWith (1 / 12 : ℝ≥0) (fun f ↦ e (smallBOperator b (e.symm f))) :=
  ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ by
    set e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (-1 : ℝ) 1) ℝ
    simpa [e.dist_eq, e.symm.dist_eq] using
      (contractingWith_smallBOperator hb0 hb1).2.dist_le_mul (e.symm f₁) (e.symm f₂)⟩

theorem smallBPhi_isFixedPt {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    smallBOperator b (smallBPhi b) = smallBPhi b := by
  rw [smallBPhi_def, dite_eq_left (⟨hb0, hb1⟩ : 0 ≤ b ∧ b ≤ 1 / 2)]
  set e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (-1 : ℝ) 1) ℝ
  have hfx := congrArg e.symm (contractingWith_bcfOp hb0 hb1).fixedPoint_isFixedPt
  change e.symm (e (smallBOperator b (e.symm _))) = _ at hfx; rwa [e.symm_apply_apply] at hfx

theorem smallBPhi_unique {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    {φ : C(Set.Icc (-1 : ℝ) 1, ℝ)} (hφ : smallBOperator b φ = φ) : φ = smallBPhi b :=
  (contractingWith_smallBOperator hb0 hb1).fixedPoint_unique' hφ (smallBPhi_isFixedPt hb0 hb1)

theorem smallBPhi_isEven {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    IsEvenOnUnit (smallBPhi b) := by
  set e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (-1 : ℝ) 1) ℝ
  set g := fun f ↦ e (smallBOperator b (e.symm f))
  have hg := contractingWith_bcfOp hb0 hb1
  have hconv : Tendsto (fun n : ℕ ↦ g^[n] (e 0)) atTop (𝓝 hg.fixedPoint) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hg.apriori_dist_iterate_fixedPoint_le (e 0) n) ?_)
    simpa [zero_div, mul_zero] using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((1 / 12 : ℝ≥0) : ℝ)) (by norm_num)
        (by norm_num))).div_const (1 - (1 / 12 : ℝ))
  have heq : (fun n : ℕ ↦ g^[n] (e 0)) = fun n : ℕ ↦ e ((smallBOperator b)^[n] 0) := by
    ext n x; induction n generalizing x with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          show g^[n] (e 0) = e ((smallBOperator b)^[n] 0) from BoundedContinuousFunction.ext ih]
        rfl
  have hlim : Tendsto (fun n : ℕ ↦ (smallBOperator b)^[n] 0) atTop (𝓝 (smallBPhi b)) := by
    rw [heq] at hconv
    simpa only [Function.comp_def, e.symm_apply_apply, smallBPhi_def, dite_eq_left
      (⟨hb0, hb1⟩ : 0 ≤ b ∧ b ≤ 1 / 2)] using e.symm.continuous.continuousAt.tendsto.comp hconv
  have heven_iter : ∀ n : ℕ, IsEvenOnUnit ((smallBOperator b)^[n] 0) := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact smallBOperator_isEvenOnUnit b ih
  intro x; let nx : Set.Icc (-1 : ℝ) 1 := ⟨-x.1, by linarith [x.2.1, x.2.2], by
    linarith [x.2.1, x.2.2]⟩
  exact tendsto_nhds_unique
    ((((continuous_eval_const nx).continuousAt.tendsto).comp hlim).congr fun n ↦ heven_iter n x)
    (((continuous_eval_const x).continuousAt.tendsto).comp hlim)

/-- Unique small-$b$ coordinate pseudoenergy $\epsilon(t) = b^2 \phi(t/b)$. -/
def smallBEps (b t : ℝ) : ℝ := b ^ 2 * smallBPhi b (Set.projIcc (-1) 1 (by norm_num) (t / b))
theorem smallBEps_def (b t : ℝ) :
    smallBEps b t = b ^ 2 * smallBPhi b (Set.projIcc (-1) 1 (by norm_num) (t / b)) := by rfl

/-- Unique boundary constant $\delta(b)$ corresponding to `smallBEps b`. -/
def smallBDelta (b : ℝ) : ℝ := b ^ 2 / 2 + ∫ t' in (-b)..b, dsKernel (b - t') * smallBEps b t'
theorem smallBDelta_def (b : ℝ) :
    smallBDelta b = b ^ 2 / 2 + ∫ t' in (-b)..b, dsKernel (b - t') * smallBEps b t' := by rfl

/-- Existence of a solution to `IsDsSolution b` for $0 < b \le 1/2$. -/
theorem isDsSolution_smallBEps {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 2) :
    IsDsSolution b (smallBEps b) (smallBDelta b) :=
  isDsSolution_of_fixedPt hb0 (smallBPhi_isFixedPt hb0.le hb1) (smallBPhi_isEven hb0.le hb1)

/-- Uniqueness of `(ε, δ)` solving `IsDsSolution b` on `[-b, b]` for $0 < b \le 1/2$. -/
theorem existsUnique_isDsSolution {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 2) {ε : ℝ → ℝ} {δ : ℝ}
    (hsol : IsDsSolution b ε δ) :
    (∀ t ∈ Set.Icc (-b) b, ε t = smallBEps b t) ∧ δ = smallBDelta b := by
  obtain ⟨φ, hfix, _, hε, hδ⟩ := fixedPt_of_isDsSolution hb0 hsol
  have hε_eq : ∀ t ∈ Set.Icc (-b) b, ε t = smallBEps b t := fun t ht ↦ by
    rw [hε t ht, smallBPhi_unique hb0.le hb1 hfix]; rfl
  refine ⟨hε_eq, ?_⟩; rw [hδ, smallBDelta_def]
  exact congrArg (b ^ 2 / 2 + ·) (intervalIntegral.integral_congr fun t' ht' ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht'; rw [hε_eq t' ht'])

/-- Rescaled vacuum energy formula $E = \frac{b^3}{4\pi^3} \int_{-1}^1 \phi(x)\,dx$. -/
theorem dsEnergy_smallBEps_eq {b : ℝ} (hb0 : 0 ≤ b) :
    dsEnergy b (smallBEps b) = (4 * Real.pi ^ 3)⁻¹ * b ^ 3 *
      ∫ x in (-1 : ℝ)..1, smallBPhi b (Set.projIcc (-1) 1 (by norm_num) x) := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp [dsEnergy_def]
  · rw [dsEnergy_def]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) (c := b)
      (f := fun t ↦ smallBEps b t) hb_pos.ne'
    simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
    have heq : ∫ x in (-1 : ℝ)..1, smallBEps b (b * x) =
        b ^ 2 * ∫ x in (-1 : ℝ)..1, smallBPhi b (Set.projIcc (-1) 1 (by norm_num) x) := by
      simp_rw [smallBEps_def, mul_div_cancel_left₀ _ hb_pos.ne']
      exact intervalIntegral.integral_const_mul _ _
    rw [heq] at hcomp; have hmul := congrArg (b * ·) hcomp
    have hint : ∫ t in (-b)..b, smallBEps b t =
        b ^ 3 * ∫ x in (-1 : ℝ)..1, smallBPhi b (Set.projIcc (-1) 1 (by norm_num) x) := by
      field_simp [hb_pos.ne'] at hmul ⊢; linarith
    rw [hint]; ring

/-! ### 3. Polynomial Recursion $\phi_n(x)$, Symbolic Ring, and Small-$b$ Series -/

/-- Moment linear map $\int_{-1}^1 p(y)\,dy$ on `Polynomial R` sending
$X^k \mapsto \frac{1 - (-1)^{k+1}}{k+1}$. -/
def polyIntM1One (R : Type*) [CommRing R] [Algebra ℚ R] : Polynomial R →ₗ[R] R where
  toFun p := ∑ k ∈ p.support, p.coeff k * algebraMap ℚ R ((1 - (-1 : ℚ) ^ (k + 1)) / (k + 1))
  map_add' p q := by
    have hs (r : Polynomial R) (hr : r.support ⊆ p.support ∪ q.support) :
        ∑ k ∈ r.support, r.coeff k * algebraMap ℚ R ((1 - (-1 : ℚ) ^ (k + 1)) / (k + 1)) =
          ∑ k ∈ p.support ∪ q.support,
            r.coeff k * algebraMap ℚ R ((1 - (-1 : ℚ) ^ (k + 1)) / (k + 1)) :=
      Finset.sum_subset hr fun _ _ hk ↦ by rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
    rw [hs _ Polynomial.support_add, hs _ Finset.subset_union_left,
      hs _ Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.coeff_add, add_mul]
  map_smul' c p := by
    rw [Finset.sum_subset (Polynomial.support_smul c p) fun _ _ hk ↦ by
        rw [Polynomial.notMem_support_iff.mp hk, zero_mul], RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
theorem polyIntM1One_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    (polyIntM1One R : Polynomial R → R) = fun (p : Polynomial R) ↦ ∑ k ∈ p.support,
      p.coeff k * algebraMap ℚ R ((1 - (-1 : ℚ) ^ (k + 1)) / ((k : ℚ) + 1)) := by rfl
theorem polyIntM1One_apply (R : Type*) [CommRing R] [Algebra ℚ R] (p : Polynomial R) :
    polyIntM1One R p = ∑ k ∈ p.support,
      p.coeff k * algebraMap ℚ R ((1 - (-1 : ℚ) ^ (k + 1)) / ((k : ℚ) + 1)) := by rfl

theorem polyIntM1One_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (p : Polynomial R) :
    f (polyIntM1One R p) = polyIntM1One S (p.map f.toRingHom) := by
  classical rw [polyIntM1One_apply, map_sum, polyIntM1One_apply, Finset.sum_subset
    (Polynomial.support_map_subset _ _) fun _ _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, zero_mul]]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, f.commutes, Polynomial.coeff_map]; rfl

/-- Over `ℝ`, `polyIntM1One ℝ p` equals the interval integral $\int_{-1}^1 p(y)\,dy$. -/
theorem polyIntM1One_real_eq_intervalIntegral (p : Polynomial ℝ) :
    polyIntM1One ℝ p = ∫ y in (-1 : ℝ)..1, p.eval y := by
  rw [show (fun y : ℝ ↦ p.eval y) = fun y ↦ ∑ k ∈ p.support, p.coeff k * y ^ k from
      funext fun _ ↦ Polynomial.eval_eq_sum,
    intervalIntegral.integral_finsetSum (f := fun k y ↦ p.coeff k * y ^ k)
      (fun k _ ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable (-1) 1),
    polyIntM1One_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [intervalIntegral.integral_const_mul]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (f := fun x : ℝ ↦ x ^ (k + 1) / ((k : ℝ) + 1)) (f' := fun y ↦ y ^ k) (fun y _ ↦ by
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      convert (hasDerivAt_pow (k + 1) y).div_const ((k : ℝ) + 1) using 1; push_cast
      field_simp [hne]) ((continuous_pow k).intervalIntegrable (-1) 1)
  rw [one_pow, ← sub_div] at hint; rw [hint]; congr 1; simp [eq_ratCast]

/-- Algebraic integral operator
$I_m[p](x) = \int_{-1}^1 ((1 - y)^{2m} - (x - y)^{2m})\, p(y)\, dy$ on `Polynomial R`. -/
def smallBIm (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    Polynomial R →ₗ[R] Polynomial R where
  toFun p := Polynomial.C (polyIntM1One R ((1 - Polynomial.X) ^ (2 * m) * p)) -
    ∑ j ∈ Finset.range (2 * m + 1), Polynomial.C (algebraMap ℚ R
      ((Nat.choose (2 * m) j : ℚ) * (-1 : ℚ) ^ j) * polyIntM1One R (Polynomial.X ^ j * p)) *
      Polynomial.X ^ (2 * m - j)
  map_add' p q := by
    simp only [mul_add, LinearMap.map_add, Polynomial.C_add, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, RingHom.id_apply, Polynomial.C_mul]
    rw [Polynomial.smul_eq_C_mul, mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem smallBIm_def (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    (smallBIm R m : Polynomial R → Polynomial R) = fun p ↦ Polynomial.C (polyIntM1One R
      ((1 - Polynomial.X) ^ (2 * m) * p)) - ∑ j ∈ Finset.range (2 * m + 1), Polynomial.C
      (algebraMap ℚ R ((Nat.choose (2 * m) j : ℚ) * (-1 : ℚ) ^ j) *
      polyIntM1One R (Polynomial.X ^ j * p)) * Polynomial.X ^ (2 * m - j) := by rfl
@[simp] theorem smallBIm_apply (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) (p : Polynomial R) :
    smallBIm R m p = Polynomial.C (polyIntM1One R ((1 - Polynomial.X) ^ (2 * m) * p)) -
      ∑ j ∈ Finset.range (2 * m + 1), Polynomial.C (algebraMap ℚ R
        ((Nat.choose (2 * m) j : ℚ) * (-1 : ℚ) ^ j) * polyIntM1One R (Polynomial.X ^ j * p)) *
        Polynomial.X ^ (2 * m - j) := by rfl

theorem smallBIm_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (m : ℕ) (p : Polynomial R) :
    (smallBIm R m p).map f.toRingHom = smallBIm S m (p.map f.toRingHom) := by
  simp only [smallBIm_apply, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes]; congr 1
  · rw [polyIntM1One_map]; simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, AlgHom.toRingHom_eq_coe]
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [polyIntM1One_map]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        AlgHom.toRingHom_eq_coe]

/-- Over `ℝ`, `(smallBIm ℝ m p).eval x` equals
$\int_{-1}^1 ((1 - y)^{2m} - (x - y)^{2m}) p(y)\,dy$. -/
theorem smallBIm_real_eval (m : ℕ) (p : Polynomial ℝ) (x : ℝ) :
    (smallBIm ℝ m p).eval x =
      ∫ y in (-1 : ℝ)..1, ((1 - y) ^ (2 * m) - (x - y) ^ (2 * m)) * p.eval y := by
  have hi (c : ℝ) : IntervalIntegrable (fun y : ℝ ↦ (c - y) ^ (2 * m) * p.eval y) volume (-1) 1 :=
    ((continuous_const.sub continuous_id).pow _ |>.mul p.continuous).intervalIntegrable (-1) 1
  have h1 : polyIntM1One ℝ ((1 - Polynomial.X) ^ (2 * m) * p) =
      ∫ y in (-1 : ℝ)..1, (1 - y) ^ (2 * m) * p.eval y := by
    rw [polyIntM1One_real_eq_intervalIntegral]; simp
  have h2 : (∑ j ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) j : ℝ) * (-1 : ℝ) ^ j *
        polyIntM1One ℝ (Polynomial.X ^ j * p)) * x ^ (2 * m - j)) =
      ∫ y in (-1 : ℝ)..1, (x - y) ^ (2 * m) * p.eval y := by
    have hbin (y : ℝ) : (x - y) ^ (2 * m) * p.eval y = ∑ j ∈ Finset.range (2 * m + 1),
        ((Nat.choose (2 * m) j : ℝ) * (-1 : ℝ) ^ j * x ^ (2 * m - j)) * (y ^ j * p.eval y) := by
      rw [sub_eq_add_neg, add_comm x (-y), add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring
    simp_rw [hbin]; rw [intervalIntegral.integral_finsetSum
      (f := fun j y ↦ ((Nat.choose (2 * m) j : ℝ) * (-1 : ℝ) ^ j * x ^ (2 * m - j)) *
        (y ^ j * p.eval y))
      fun j _ ↦ (continuous_const.mul ((continuous_pow j).mul p.continuous)).intervalIntegrable
        (-1) 1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [intervalIntegral.integral_const_mul]
    have hpj := polyIntM1One_real_eq_intervalIntegral (Polynomial.X ^ j * p)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hpj
    rw [← hpj]; ring
  rw [smallBIm_apply, ← Polynomial.coe_evalRingHom, map_sub, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_C]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_ratCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  rw [h1, h2]; simp_rw [sub_mul]; exact (intervalIntegral.integral_sub (hi 1) (hi x)).symm

/-- Symbolic coefficient ring $\mathbb{Q}[\pi^{-1}, \zeta(3), \zeta(5), \ldots]$ for the
small-$b$ expansion (`none` = $\pi^{-1}$, `some k` = $\zeta(2k + 3)$). -/
abbrev SmallBSym : Type := MvPolynomial (Option ℕ) ℚ
/-- Symbolic indeterminate representing $\pi^{-1}$. -/
def symInvPi : SmallBSym := MvPolynomial.X none
theorem symInvPi_def : symInvPi = MvPolynomial.X none := by rfl
/-- Symbolic indeterminate representing $\zeta(2k + 3)$. -/
def symZetaOdd (k : ℕ) : SmallBSym := MvPolynomial.X (some k)
theorem symZetaOdd_def (k : ℕ) : symZetaOdd k = MvPolynomial.X (some k) := by rfl

/-- Real evaluation `SmallBSym →ₐ[ℚ] ℝ` sending `none ↦ π⁻¹`,
`some k ↦ (riemannZeta (2k+3)).re`. -/
def smallBSymEval : SmallBSym →ₐ[ℚ] ℝ := MvPolynomial.aeval fun v : Option ℕ ↦
  match v with | none => Real.pi⁻¹ | some k => (riemannZeta (2 * k + 3 : ℕ)).re
theorem smallBSymEval_def : smallBSymEval = MvPolynomial.aeval fun v : Option ℕ ↦
    match v with | none => Real.pi⁻¹ | some k => (riemannZeta (2 * k + 3 : ℕ)).re := by rfl
@[simp] theorem smallBSymEval_symInvPi : smallBSymEval symInvPi = Real.pi⁻¹ := by
  simp [smallBSymEval_def, symInvPi_def]
@[simp] theorem smallBSymEval_symZetaOdd (k : ℕ) :
    smallBSymEval (symZetaOdd k) = (riemannZeta (2 * k + 3 : ℕ)).re := by
  simp [smallBSymEval_def, symZetaOdd_def]

/-- Symbolic small-$b$ recursion polynomials $\phi_n(x)$. -/
def smallBPhiSym : ℕ → Polynomial SmallBSym
  | 0 => Polynomial.C (algebraMap ℚ SmallBSym (1 / 2)) * (1 - Polynomial.X ^ 2)
  | n + 1 => ∑ m ∈ Finset.Icc 1 (n / 2),
      Polynomial.C (2 * (-1 : SmallBSym) ^ m * symZetaOdd (m - 1) * symInvPi) *
        smallBIm SmallBSym m (smallBPhiSym (n - 2 * m))
termination_by n => n
decreasing_by omega
theorem smallBPhiSym_zero : smallBPhiSym 0 =
    Polynomial.C (algebraMap ℚ SmallBSym (1 / 2)) * (1 - Polynomial.X ^ 2) := by rw [smallBPhiSym]
theorem smallBPhiSym_succ (n : ℕ) : smallBPhiSym (n + 1) = ∑ m ∈ Finset.Icc 1 (n / 2),
    Polynomial.C (2 * (-1 : SmallBSym) ^ m * symZetaOdd (m - 1) * symInvPi) *
      smallBIm SmallBSym m (smallBPhiSym (n - 2 * m)) := by rw [smallBPhiSym]

/-- Real-coefficient polynomial $\phi_n(x) \in \mathbb{R}[X]$. -/
def smallBPhiPoly (n : ℕ) : Polynomial ℝ := (smallBPhiSym n).map smallBSymEval.toRingHom
theorem smallBPhiPoly_def (n : ℕ) :
    smallBPhiPoly n = (smallBPhiSym n).map smallBSymEval.toRingHom := by rfl

/-- Real-valued iterative polynomial $\phi_n(x)$ at `x : ℝ`. -/
def smallBPhiReal (n : ℕ) (x : ℝ) : ℝ := (smallBPhiPoly n).eval x
theorem smallBPhiReal_def (n : ℕ) (x : ℝ) :
    smallBPhiReal n x = ((smallBPhiSym n).map smallBSymEval.toRingHom).eval x := by rfl
@[simp] theorem smallBPhiReal_zero (x : ℝ) : smallBPhiReal 0 x = (1 - x ^ 2) / 2 := by
  rw [smallBPhiReal_def, smallBPhiSym_zero]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, eq_ratCast]; norm_num; ring
theorem smallBPhiReal_succ (n : ℕ) (x : ℝ) :
    smallBPhiReal (n + 1) x = ∑ m ∈ Finset.Icc 1 (n / 2),
      (2 * (-1 : ℝ) ^ m * (riemannZeta (2 * m + 1 : ℕ)).re / Real.pi) *
        ∫ y in (-1 : ℝ)..1, ((1 - y) ^ (2 * m) - (x - y) ^ (2 * m)) *
          smallBPhiReal (n - 2 * m) y := by
  rw [smallBPhiReal_def, smallBPhiSym_succ, Polynomial.map_sum, ← Polynomial.coe_evalRingHom,
    map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, smallBIm_map,
    Polynomial.eval_mul, Polynomial.eval_C, smallBIm_real_eval,
    show smallBSymEval.toRingHom (2 * (-1 : SmallBSym) ^ m * symZetaOdd (m - 1) * symInvPi) =
      2 * (-1 : ℝ) ^ m * (riemannZeta (2 * m + 1 : ℕ)).re / Real.pi by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      map_ofNat, smallBSymEval_symZetaOdd, smallBSymEval_symInvPi]
    rw [show 2 * (m - 1) + 3 = 2 * m + 1 by omega, div_eq_mul_inv]]; rfl

/-- Symbolic energy coefficient of `(b / π)^(n + 3)` in `SmallBSym`. -/
def smallBEnergyCoeffSym (n : ℕ) : SmallBSym :=
  algebraMap ℚ SmallBSym (1 / 4) * polyIntM1One SmallBSym (smallBPhiSym n)
theorem smallBEnergyCoeffSym_def (n : ℕ) : smallBEnergyCoeffSym n =
    algebraMap ℚ SmallBSym (1 / 4) * polyIntM1One SmallBSym (smallBPhiSym n) := by rfl

/-- Real energy coefficient of `(b / π)^(n + 3)`. -/
def smallBEnergyCoeffReal (n : ℕ) : ℝ := smallBSymEval (smallBEnergyCoeffSym n)
theorem smallBEnergyCoeffReal_def (n : ℕ) :
    smallBEnergyCoeffReal n = smallBSymEval (smallBEnergyCoeffSym n) := by rfl
theorem smallBEnergyCoeffReal_eq (n : ℕ) :
    smallBEnergyCoeffReal n = (1 / 4 : ℝ) * ∫ x in (-1 : ℝ)..1, smallBPhiReal n x := by
  rw [smallBEnergyCoeffReal_def, smallBEnergyCoeffSym_def, map_mul, smallBSymEval.commutes,
    polyIntM1One_map, ← smallBPhiPoly_def, polyIntM1One_real_eq_intervalIntegral]; norm_num; rfl

private theorem ker_pow_diff_le {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) : |(1 - y) ^ (2 * m) - (x - y) ^ (2 * m)| ≤ 4 ^ m := by
  have ha : (1 - y) ^ (2 * m) ∈ Set.Icc 0 (4 ^ m) := ⟨pow_nonneg (by linarith [hy.2]) _,
    (pow_le_pow_left₀ (by linarith [hy.2]) (by linarith [hy.1] : 1 - y ≤ 2) (2 * m)).trans_eq
      (by rw [pow_mul]; norm_num)⟩
  have hb : (x - y) ^ (2 * m) ∈ Set.Icc 0 (4 ^ m) := by
    rw [pow_mul]; exact ⟨pow_nonneg (sq_nonneg _) _,
      pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [hx.1, hx.2, hy.1, hy.2]) m⟩
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private theorem abs_zeta_odd_mul_two_div_pi_le (m : ℕ) :
    |2 * (-1 : ℝ) ^ (m + 1) * (riemannZeta (2 * m + 3 : ℕ)).re / Real.pi| ≤ 1 := by
  have := abs_riemannZeta_odd_le m
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]

/-- Growth bound on `[-1, 1]`: $|\phi_n(x)| \le 3^n$ for all $n \in \mathbb{N}$ and
$x \in [-1, 1]$. -/
theorem abs_smallBPhiReal_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |smallBPhiReal n x| ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih => cases n with
    | zero =>
      rw [smallBPhiReal_zero, pow_zero]
      have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
      rw [abs_of_nonneg (by linarith)]; linarith
    | succ n =>
      rw [smallBPhiReal_succ]
      have hterm : ∀ m ∈ Finset.Icc 1 (n / 2),
          |(2 * (-1 : ℝ) ^ m * (riemannZeta (2 * m + 1 : ℕ)).re / Real.pi) *
            ∫ y in (-1 : ℝ)..1, ((1 - y) ^ (2 * m) - (x - y) ^ (2 * m)) *
              smallBPhiReal (n - 2 * m) y| ≤ 2 * (3 : ℝ) ^ n * (4 / 9 : ℝ) ^ m := by
        intro m hm; have hm1 := (Finset.mem_Icc.mp hm).1; have h2m := (Finset.mem_Icc.mp hm).2
        have hc : |2 * (-1 : ℝ) ^ m * (riemannZeta (2 * m + 1 : ℕ)).re / Real.pi| ≤ 1 := by
          have hz := abs_zeta_odd_mul_two_div_pi_le (m - 1)
          rw [show 2 * (m - 1) + 3 = 2 * m + 1 by omega] at hz
          simpa only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] using hz
        have hint : ‖∫ y in (-1 : ℝ)..1, ((1 - y) ^ (2 * m) - (x - y) ^ (2 * m)) *
            smallBPhiReal (n - 2 * m) y‖ ≤ (4 ^ m * 3 ^ (n - 2 * m)) * |(1 : ℝ) - (-1)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (ker_pow_diff_le hx ⟨hy.1.le, hy.2⟩ m)
              (ih _ (by omega) ⟨hy.1.le, hy.2⟩) (abs_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, show |(1 : ℝ) - (-1)| = 2 by norm_num] at hint
        rw [abs_mul]; refine (mul_le_mul hc hint (abs_nonneg _) (by norm_num)).trans_eq ?_
        rw [div_pow, show (9 : ℝ) ^ m = 3 ^ (2 * m) by rw [pow_mul]; norm_num,
          show (3 : ℝ) ^ n = 3 ^ (n - 2 * m) * 3 ^ (2 * m) by rw [← pow_add]; congr 1; omega]
        field_simp
      have hsum_49 (k : ℕ) : ∑ m ∈ Finset.Icc 1 k, (4 / 9 : ℝ) ^ m =
          4 / 5 * (1 - (4 / 9 : ℝ) ^ k) := by
        induction k with
        | zero => simp
        | succ k ihk => rw [Finset.sum_Icc_succ_top (by omega), ihk]; ring
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.mul_sum, hsum_49 (n / 2)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 9) (n / 2),
        pow_pos (by norm_num : (0 : ℝ) < 3) n, show (3 : ℝ) ^ (n + 1) = 3 * 3 ^ n by ring]

private def smallBSeriesEquiv : (ℕ × ℕ) ≃ Σ n : ℕ, Finset.Icc 1 (n / 2) where
  toFun p := ⟨p.2 + 2 * p.1 + 2, ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 p.1, by omega⟩⟩⟩
  invFun s := (s.2.1 - 1, s.1 - 2 * s.2.1)
  left_inv p := by ext <;> simp; omega
  right_inv s := by
    obtain ⟨n, ⟨m, hm⟩⟩ := s; have := (Finset.mem_Icc.mp hm).1; have := (Finset.mem_Icc.mp hm).2
    ext <;> simp <;> omega

private noncomputable def smallBPhiC (n : ℕ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ smallBPhiReal n x.1, (smallBPhiPoly n).continuous.comp continuous_subtype_val⟩
private noncomputable def smallBPhiSeriesBcf (b : ℝ) : Set.Icc (-1 : ℝ) 1 →ᵇ ℝ :=
  ∑' n : ℕ, (b / Real.pi) ^ n • BoundedContinuousFunction.mkOfCompact (smallBPhiC n)
private theorem b_div_pi_mul_three_le {b : ℝ} (hb1 : b ≤ 1 / 2) : b / Real.pi * 3 ≤ 1 / 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]

private theorem abs_b_div_pi_pow_mul_phi_le {b y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    |(b / Real.pi) ^ n * smallBPhiReal n y| ≤ (1 / 2) ^ n := by
  have hb3 := b_div_pi_mul_three_le hb1
  rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hb0 Real.pi_pos.le) n)]
  exact (mul_le_mul_of_nonneg_left (abs_smallBPhiReal_le n hy) (by positivity)).trans
    (by rw [← mul_pow]; gcongr)

private theorem smallBPhiSeriesBcf_summable {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Summable fun n : ℕ ↦
      (b / Real.pi) ^ n • BoundedContinuousFunction.mkOfCompact (smallBPhiC n) := by
  have hb3 := b_div_pi_mul_three_le hb1
  refine Summable.of_norm ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  have hle : ‖smallBPhiC n‖ ≤ 3 ^ n := (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_smallBPhiReal_le n x.2
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (div_nonneg hb0 Real.pi_pos.le) n),
    BoundedContinuousFunction.norm_mkOfCompact]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (by rw [← mul_pow]; gcongr)

private theorem hasSum_smallBPhiSeriesBcf {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (x : Set.Icc (-1 : ℝ) 1) : HasSum (fun n : ℕ ↦ (b / Real.pi) ^ n * smallBPhiReal n x.1)
      ((smallBPhiSeriesBcf b).toContinuousMap x) := by
  let ev : (Set.Icc (-1 : ℝ) 1 →ᵇ ℝ) →L[ℝ] ℝ :=
    { toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (BoundedContinuousFunction.lipschitz_eval_const x).continuous }
  refine ((smallBPhiSeriesBcf_summable hb0 hb1).hasSum.map ev ev.continuous).congr_fun fun n ↦ ?_
  dsimp [ev, smallBPhiC]; rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    BoundedContinuousFunction.mkOfCompact_apply]; rfl

private theorem smallBPhiSeriesBcf_abs_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (x : Set.Icc (-1 : ℝ) 1) : |(smallBPhiSeriesBcf b).toContinuousMap x| ≤ 2 := by
  have hsum := hasSum_smallBPhiSeriesBcf hb0 hb1 x
  have h2 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  rw [← hsum.tsum_eq]; exact ((norm_tsum_le_tsum_norm hsum.summable.norm).trans
    (hsum.summable.norm.tsum_le_tsum (fun n ↦ by
      simpa only [Real.norm_eq_abs] using abs_b_div_pi_pow_mul_phi_le hb0 hb1 x.2 n)
      h2.summable)).trans_eq h2.tsum_eq

private theorem setIntegral_Ioc_norm_le {f : ℝ → ℝ} {C : ℝ}
    (hbd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖f y‖ ≤ C) : ∫ y in Set.Ioc (-1 : ℝ) 1, ‖f y‖ ≤ 2 * C := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y ↦ ‖f y‖)
    (a := -1) (b := 1) (C := C) fun y hy ↦ by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    simpa [Real.norm_eq_abs] using hbd y ⟨hy.1.le, hy.2⟩
  rw [show |(1 : ℝ) - (-1)| = 2 by norm_num, Real.norm_of_nonneg
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _)] at hle; linarith

private theorem smallBPhiReal_fixedPt {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    smallBOperator b (smallBPhiSeriesBcf b).toContinuousMap =
      (smallBPhiSeriesBcf b).toContinuousMap := by
  set Φ := (smallBPhiSeriesBcf b).toContinuousMap; ext x; rw [smallBOperator_apply]
  let p := Set.projIcc (-1 : ℝ) 1 (by norm_num)
  let c (m : ℕ) : ℝ := 2 * (-1 : ℝ) ^ (m + 1) * (riemannZeta (2 * m + 3 : ℕ)).re / Real.pi
  let D (m : ℕ) (y : ℝ) : ℝ := (1 - y) ^ (2 * m + 2) - (x.1 - y) ^ (2 * m + 2)
  let F (m : ℕ) (y : ℝ) : ℝ := (c m / Real.pi ^ (2 * m + 3) *
    ((b * (1 - y)) ^ (2 * m + 2) - (b * (x.1 - y)) ^ (2 * m + 2))) * Φ (p y)
  have hF_int (m : ℕ) : Integrable (F m) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ((continuous_const.mul (((continuous_const.mul (continuous_const.sub continuous_id)).pow
      _).sub ((continuous_const.mul (continuous_const.sub continuous_id)).pow _))).mul
      (Φ.continuous.comp continuous_projIcc)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF_sum : Summable fun m : ℕ ↦ ∫ y in Set.Ioc (-1 : ℝ) 1, ‖F m y‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦
      (setIntegral_Ioc_norm_le (C := (4 / 27 : ℝ) * (1 / 9 : ℝ) ^ m) fun y hy ↦ ?_).trans_eq
        (by ring)) ((summable_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num)
        (by norm_num)).mul_left (2 * (4 / 27 : ℝ)))
    have h1 := abs_dsKernel_term_le (abs_b_mul_sub_le_one (a := (1 : ℝ)) hb0 hb1
      ⟨by norm_num, by norm_num⟩ hy) m
    have h2 := abs_dsKernel_term_le (abs_b_mul_sub_le_one hb0 hb1 x.2 hy) m
    have hbd : |c m / Real.pi ^ (2 * m + 3) * ((b * (1 - y)) ^ (2 * m + 2) -
        (b * (x.1 - y)) ^ (2 * m + 2))| ≤ (2 / 27 : ℝ) * (1 / 9 : ℝ) ^ m := by
      have hfac (u : ℝ) : c m / Real.pi ^ (2 * m + 3) * u =
          2 * (-1 : ℝ) ^ (m + 1) * (riemannZeta (2 * m + 3 : ℕ)).re /
            Real.pi ^ (2 * m + 4) * u := by
        dsimp [c]; rw [show 2 * m + 4 = 1 + (2 * m + 3) by omega, pow_add, pow_one]; ring
      rw [mul_sub, hfac, hfac]; exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hbd (smallBPhiSeriesBcf_abs_le hb0 hb1 _)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htsum_m : -b * ∫ y in (-1 : ℝ)..1, (dsKernel (b * (x.1 - y)) - dsKernel (b * (1 - y))) *
      Φ (p y) = ∑' m : ℕ, b * ∫ y in (-1 : ℝ)..1, F m y := by
    rw [show -b * ∫ y in (-1 : ℝ)..1, (dsKernel (b * (x.1 - y)) - dsKernel (b * (1 - y))) *
        Φ (p y) = b * ∫ y in Set.Ioc (-1 : ℝ) 1, ∑' m : ℕ, F m y by
      rw [neg_mul, ← mul_neg, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine congrArg (b * ·) (setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_)
      have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have hs := ((hasSum_dsKernel_small ((abs_b_mul_sub_le_one (a := (1 : ℝ)) hb0 hb1
        ⟨by norm_num, by norm_num⟩ ⟨hy.1.le, hy.2⟩).trans_lt hpi)).sub (hasSum_dsKernel_small
        ((abs_b_mul_sub_le_one hb0 hb1 x.2 ⟨hy.1.le, hy.2⟩).trans_lt hpi))).mul_right (Φ (p y))
      rw [← neg_mul, neg_sub, ← hs.tsum_eq]; refine tsum_congr fun m ↦ ?_
      dsimp [F, c]; rw [show 2 * m + 4 = 1 + (2 * m + 3) by omega, pow_add, pow_one]; ring,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let G : ℕ → ℕ → ℝ := fun m k ↦ (b / Real.pi) ^ (k + 2 * m + 3) * c m *
    ∫ y in (-1 : ℝ)..1, D m y * smallBPhiReal k y
  have hinner (m : ℕ) : b * ∫ y in (-1 : ℝ)..1, F m y = ∑' k : ℕ, G m k := by
    let H (k : ℕ) (y : ℝ) : ℝ := D m y * ((b / Real.pi) ^ k * smallBPhiReal k y)
    have hH_int (k : ℕ) : Integrable (H k) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
      (((((continuous_const.sub continuous_id).pow _).sub ((continuous_const.sub
        continuous_id).pow _)).mul (continuous_const.mul
        (smallBPhiPoly k).continuous)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hH_sum : Summable fun k : ℕ ↦ ∫ y in Set.Ioc (-1 : ℝ) 1, ‖H k y‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
        (setIntegral_Ioc_norm_le (C := 4 ^ (m + 1) * (1 / 2 : ℝ) ^ k) fun y hy ↦ by
          have hker := ker_pow_diff_le x.2 hy (m + 1)
          rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hker; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hker (abs_b_div_pi_pow_mul_phi_le hb0 hb1 hy k) (abs_nonneg _)
            (by positivity)).trans_eq (by ring)) ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_left (2 * 4 ^ (m + 1)))
    have hF_fac : b * ∫ y in (-1 : ℝ)..1, F m y =
        (b * (c m / Real.pi ^ (2 * m + 3) * b ^ (2 * m + 2))) *
          ∫ y in Set.Ioc (-1 : ℝ) 1, ∑' k : ℕ, H k y := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hy_icc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      have hts := ((hasSum_smallBPhiSeriesBcf hb0 hb1 ⟨y, hy_icc⟩).mul_left (D m y)).tsum_eq
      change (∑' k : ℕ, D m y * ((b / Real.pi) ^ k * smallBPhiReal k y)) = D m y * Φ ⟨y, hy_icc⟩
        at hts
      dsimp [F, H]; rw [show p y = ⟨y, hy_icc⟩ from Set.projIcc_of_mem (by norm_num) hy_icc,
        show (b * (1 - y)) ^ (2 * m + 2) - (b * (x.1 - y)) ^ (2 * m + 2) =
          b ^ (2 * m + 2) * D m y by dsimp [D]; rw [mul_pow, mul_pow]; ring]
      simp_rw [mul_assoc]; rw [← hts]
    rw [hF_fac, ← integral_tsum_of_summable_integral_norm hH_int hH_sum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show ∫ y in (-1 : ℝ)..1, H k y = (b / Real.pi) ^ k * ∫ y in (-1 : ℝ)..1,
        D m y * smallBPhiReal k y by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [H]; ring]
    dsimp [G]
    simp only [div_pow, show k + 2 * m + 3 = (2 * m + 2) + 1 + k by omega, pow_add, pow_one]
    have hpi_ne := Real.pi_ne_zero; field_simp [hpi_ne]
  have hG_sum : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded (g := fun q : ℕ × ℕ ↦ (8 : ℝ) * (1 / 9) ^ q.1 * (1 / 2) ^ q.2)
      (((summable_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
        8).mul_of_nonneg (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun ⟨m, k⟩ ↦ ?_
    have hint : |∫ y in (-1 : ℝ)..1, D m y * smallBPhiReal k y| ≤ 8 * 4 ^ m * 3 ^ k := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
        (C := 4 ^ (m + 1) * 3 ^ k) fun y hy ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy; rw [Real.norm_eq_abs, abs_mul]
        have hker := ker_pow_diff_le x.2 ⟨hy.1.le, hy.2⟩ (m + 1)
        rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hker
        exact mul_le_mul hker (abs_smallBPhiReal_le k ⟨hy.1.le, hy.2⟩) (abs_nonneg _)
          (by positivity)
      rw [Real.norm_eq_abs, show |(1 : ℝ) - (-1)| = 2 by norm_num, pow_succ'] at hle; linarith
    have hbpi : b / Real.pi ≤ 1 / 6 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hpow_b : (b / Real.pi) ^ (k + 2 * m + 3) ≤
        (1 / 6 : ℝ) ^ 3 * (1 / 36 : ℝ) ^ m * (1 / 6 : ℝ) ^ k := by
      rw [show k + 2 * m + 3 = 3 + 2 * m + k by omega, pow_add, pow_add, pow_mul (b / Real.pi) 2 m]
      have hsq : (b / Real.pi) ^ 2 ≤ 1 / 36 :=
        (pow_le_pow_left₀ (div_nonneg hb0 Real.pi_pos.le) hbpi 2).trans_eq (by norm_num); gcongr
    dsimp [Function.uncurry, G]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hb0 Real.pi_pos.le) _)]
    calc (b / Real.pi) ^ (k + 2 * m + 3) * |c m| * |∫ y in (-1 : ℝ)..1, D m y * smallBPhiReal k y|
        ≤ ((1 / 6 : ℝ) ^ 3 * (1 / 36 : ℝ) ^ m * (1 / 6 : ℝ) ^ k) * 1 * (8 * 4 ^ m * 3 ^ k) := by
          gcongr; exact abs_zeta_odd_mul_two_div_pi_le m
      _ = (1 / 27 : ℝ) * (1 / 9 : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by
          rw [← show (1 / 36 : ℝ) ^ m * 4 ^ m = (1 / 9 : ℝ) ^ m by rw [← mul_pow]; norm_num,
            ← show (1 / 6 : ℝ) ^ k * 3 ^ k = (1 / 2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
          norm_num; ring
      _ ≤ 8 * (1 / 9 : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by
          nlinarith [show (0 : ℝ) ≤ (1 / 9 : ℝ) ^ m * (1 / 2 : ℝ) ^ k by positivity]
  have hsum_all : ∑' m : ℕ, ∑' k : ℕ, G m k =
      ∑' n : ℕ, (b / Real.pi) ^ (n + 1) * smallBPhiReal (n + 1) x.1 := by
    rw [show (∑' m : ℕ, ∑' k : ℕ, G m k) = ∑' q : ℕ × ℕ, Function.uncurry G q from
        (hG_sum.tsum_prod' fun m ↦ hG_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2).symm,
      ← smallBSeriesEquiv.symm.tsum_eq]
    simp_rw [← Function.comp_apply (f := Function.uncurry G) (g := smallBSeriesEquiv.symm)]
    rw [(smallBSeriesEquiv.symm.summable_iff.mpr hG_sum).tsum_sigma'
      fun _ ↦ (hasSum_fintype _).summable]
    refine tsum_congr fun n ↦ ?_; rw [tsum_fintype, Finset.univ_eq_attach]
    simp only [Function.comp_apply, smallBSeriesEquiv, Equiv.coe_fn_symm_mk,
      Function.uncurry_apply_pair]
    rw [Finset.sum_attach (Finset.Icc 1 (n / 2)) (fun m ↦ G (m - 1) (n - 2 * m)),
      smallBPhiReal_succ, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 := (Finset.mem_Icc.mp hm).1; have h2m := (Finset.mem_Icc.mp hm).2
    dsimp [G, c, D]; rw [show m - 1 + 1 = m by omega, show 2 * (m - 1) + 3 = 2 * m + 1 by omega,
      show 2 * (m - 1) + 2 = 2 * m by omega, show n - 2 * m + 2 * (m - 1) + 3 = n + 1 by omega]
    ring
  rw [show (1 - x.1 ^ 2) / 2 - b * ∫ y in (-1 : ℝ)..1,
      (dsKernel (b * (x.1 - y)) - dsKernel (b * (1 - y))) * Φ (p y) =
      (b / Real.pi) ^ 0 * smallBPhiReal 0 x.1 + (-b * ∫ y in (-1 : ℝ)..1,
      (dsKernel (b * (x.1 - y)) - dsKernel (b * (1 - y))) * Φ (p y)) by simp [sub_eq_add_neg],
    htsum_m, tsum_congr hinner, hsum_all,
    ← (hasSum_smallBPhiSeriesBcf hb0 hb1 x).summable.tsum_eq_zero_add,
    (hasSum_smallBPhiSeriesBcf hb0 hb1 x).tsum_eq]

/-- Pointwise convergence of the small-$b$ expansion
$\phi(x) = \sum_{n=0}^\infty \left(\frac{b}{\pi}\right)^n \phi_n(x)$ for $0 \le b \le 1/2$. -/
theorem hasSum_smallBPhi {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (x : Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (b / Real.pi) ^ n * smallBPhiReal n x.1) (smallBPhi b x) := by
  rw [← smallBPhi_unique hb0 hb1 (smallBPhiReal_fixedPt hb0 hb1)]
  exact hasSum_smallBPhiSeriesBcf hb0 hb1 x

/-- Convergent small-$b$ series expansion for the vacuum energy:
$E(b) = \frac{1}{4}\sum_{n=0}^\infty \left(\int_{-1}^1 \phi_n(x)\,dx\right)$
$\left(\frac{b}{\pi}\right)^{n+3}$. -/
theorem hasSum_dsEnergy_smallBEps {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    HasSum (fun n : ℕ ↦ smallBEnergyCoeffReal n * (b / Real.pi) ^ (n + 3))
      (dsEnergy b (smallBEps b)) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ (b / Real.pi) ^ n * smallBPhiReal n x
  have hF_int (n : ℕ) : Integrable (F n) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ((continuous_const.mul (smallBPhiPoly n).continuous).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF_sum : Summable fun n : ℕ ↦ ∫ x in Set.Ioc (-1 : ℝ) 1, ‖F n x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      (setIntegral_Ioc_norm_le (C := (1 / 2 : ℝ) ^ n) fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact abs_b_div_pi_pow_mul_phi_le hb0 hb1 hx n).trans_eq (by ring))
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
  have hint_phi : ∫ x in (-1 : ℝ)..1, smallBPhi b (Set.projIcc (-1) 1 (by norm_num) x) =
      ∑' n : ℕ, (b / Real.pi) ^ n * ∫ x in (-1 : ℝ)..1, smallBPhiReal n x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show ∫ x in Set.Ioc (-1 : ℝ) 1, smallBPhi b (Set.projIcc (-1) 1 (by norm_num) x) =
          ∫ x in Set.Ioc (-1 : ℝ) 1, ∑' n : ℕ, F n x from
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          rw [Set.projIcc_of_mem (by norm_num) ⟨hx.1.le, hx.2⟩]
          exact (hasSum_smallBPhi hb0 hb1 ⟨x, hx.1.le, hx.2⟩).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    exact tsum_congr fun n ↦ by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul]
  have hint_summ : Summable fun n : ℕ ↦ ∫ x in Set.Ioc (-1 : ℝ) 1, F n x :=
    hF_sum.of_norm_bounded fun n ↦ by rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs
  have hs_final : Summable fun n : ℕ ↦ smallBEnergyCoeffReal n * (b / Real.pi) ^ (n + 3) :=
    (hint_summ.mul_left ((4 * Real.pi ^ 3)⁻¹ * b ^ 3)).congr fun n ↦ by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      dsimp [F]; rw [intervalIntegral.integral_const_mul, smallBEnergyCoeffReal_eq, pow_add,
        div_pow]; have hpi_ne := Real.pi_ne_zero; field_simp [hpi_ne]
  rw [dsEnergy_smallBEps_eq hb0, hint_phi, ← tsum_mul_left, ← show ∑' n : ℕ,
      smallBEnergyCoeffReal n * (b / Real.pi) ^ (n + 3) = ∑' n : ℕ, (4 * Real.pi ^ 3)⁻¹ * b ^ 3 *
      ((b / Real.pi) ^ n * ∫ x in (-1 : ℝ)..1, smallBPhiReal n x) from tsum_congr fun n ↦ by
      rw [smallBEnergyCoeffReal_eq, pow_add, div_pow]; have hpi_ne := Real.pi_ne_zero
      field_simp [hpi_ne]]
  exact hs_final.hasSum

/-! ### 4. Explicit Small-$b$ Energy Coefficients ($n = 0, \dots, 10$) and Odd-Zeta Structure -/

private def qMom (k : ℕ) : ℚ := (1 - (-1 : ℚ) ^ (k + 1)) / ((k : ℚ) + 1)
private def qPolyIntAux : ℕ → List ℚ → ℚ
  | _, [] => 0 | i, x :: xs => x * qMom i + qPolyIntAux (i + 1) xs
private def qPolyInt (l : List ℚ) : ℚ := qPolyIntAux 0 l
private def qPolyScale (c : ℚ) (l : List ℚ) : List ℚ := l.map (c * ·)
private def qPolyAdd : List ℚ → List ℚ → List ℚ
  | [], b => b | a, [] => a | x :: xs, y :: ys => (x + y) :: qPolyAdd xs ys
private def qSumRange : ℕ → (ℕ → ℚ) → ℚ | 0, _ => 0 | n + 1, f => qSumRange n f + f n
private def qPolyImTerm (m : ℕ) (l : List ℚ) (j : ℕ) : ℚ :=
  (-1 : ℚ) ^ j * (Nat.choose (2 * m) j : ℚ) * qPolyInt (List.replicate j 0 ++ l)
private def qPolyImList (m : ℕ) (l : List ℚ) (c0 : ℚ) : ℕ → List ℚ
  | 0 => [] | r + 1 => ((if 2 * m - r = 0 then c0 else 0) -
    qPolyImTerm m l (2 * m - (2 * m - r))) :: qPolyImList m l c0 r
private def qPolyIm (m : ℕ) (l : List ℚ) : List ℚ :=
  qPolyImList m l (qSumRange (2 * m + 1) (qPolyImTerm m l)) (2 * m + 1)
private def qPhiStep (m : ℕ) (l : List ℚ) : List ℚ :=
  qPolyScale (2 * (-1 : ℚ) ^ m) (qPolyIm m l)
private noncomputable def ofList : List ℚ → Polynomial ℚ
  | [] => 0 | x :: xs => Polynomial.C x + Polynomial.X * ofList xs

private theorem qSumRange_eq_finset_sum (n : ℕ) (f : ℕ → ℚ) :
    qSumRange n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [qSumRange] | succ n ih => simp [qSumRange, ih, Finset.sum_range_succ]

private theorem polyIntM1One_ofList_aux (i : ℕ) (l : List ℚ) :
    polyIntM1One ℚ (Polynomial.X ^ i * ofList l) = qPolyIntAux i l := by
  induction l generalizing i with
  | nil => simp [ofList, qPolyIntAux]
  | cons x xs ih =>
    rw [ofList, mul_add, map_add, mul_comm (Polynomial.X ^ i) (Polynomial.C x),
      ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    have hX : polyIntM1One ℚ (Polynomial.X ^ i) = qMom i := by
      classical
      have hs : (Polynomial.X ^ i : Polynomial ℚ).support ⊆ {i} := fun k hk ↦ by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hk
        split_ifs at hk with h; exacts [Finset.mem_singleton.mpr h, absurd rfl hk]
      rw [polyIntM1One_apply, Finset.sum_subset hs (fun _ _ hk ↦ by
        rw [Polynomial.notMem_support_iff.mp hk, zero_mul]), Finset.sum_singleton,
        Polynomial.coeff_X_pow_self, one_mul, Algebra.algebraMap_self, RingHom.id_apply, qMom]
    rw [hX, show Polynomial.X ^ i * (Polynomial.X * ofList xs) = Polynomial.X ^ (i + 1) *
      ofList xs by rw [pow_succ]; ring, ih (i + 1), qPolyIntAux]

private theorem polyIntM1One_ofList (l : List ℚ) : polyIntM1One ℚ (ofList l) = qPolyInt l := by
  simpa [qPolyInt] using polyIntM1One_ofList_aux 0 l
private theorem ofList_replicate_zero (j : ℕ) (l : List ℚ) :
    ofList (List.replicate j 0 ++ l) = Polynomial.X ^ j * ofList l := by
  induction j with
  | zero => simp | succ j ih => simp [List.replicate_succ, ofList, ih, pow_succ']; ring
private theorem ofList_qPolyScale (c : ℚ) (l : List ℚ) :
    ofList (qPolyScale c l) = c • ofList l := by
  induction l with
  | nil => simp [qPolyScale, ofList]
  | cons x xs ih =>
    rw [qPolyScale, List.map_cons, ofList, show List.map (c * ·) xs = qPolyScale c xs from rfl,
      ih, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ofList]; simp [Polynomial.C_mul]; ring
private theorem ofList_qPolyAdd (a b : List ℚ) : ofList (qPolyAdd a b) = ofList a + ofList b := by
  induction a generalizing b with
  | nil => cases b <;> simp [qPolyAdd, ofList]
  | cons x xs ih => cases b with
    | nil => simp [qPolyAdd, ofList] | cons y ys => simp [qPolyAdd, ofList, ih ys]; ring

private theorem ofList_qPolyImList (m : ℕ) (l : List ℚ) (c0 : ℚ) (r : ℕ) (hr : r ≤ 2 * m + 1) :
    ofList (qPolyImList m l c0 r) = ∑ j ∈ Finset.range r, Polynomial.C
      ((if 2 * m + 1 - r + j = 0 then c0 else 0) -
        qPolyImTerm m l (2 * m - (2 * m + 1 - r + j))) * Polynomial.X ^ j := by
  induction r with
  | zero => simp [qPolyImList, ofList]
  | succ r ih =>
    rw [qPolyImList, ofList, ih (by omega), Finset.sum_range_succ', Finset.mul_sum,
      show 2 * m - r = 2 * m + 1 - (r + 1) by omega, add_comm]
    simp only [add_zero, pow_zero, mul_one, pow_succ']; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show 2 * m + 1 - (r + 1) + (j + 1) = 2 * m + 1 - r + j by omega]; ring

private theorem smallBIm_ofList (m : ℕ) (l : List ℚ) :
    smallBIm ℚ m (ofList l) = ofList (qPolyIm m l) := by
  have hbin : (1 - Polynomial.X : Polynomial ℚ) ^ (2 * m) = ∑ j ∈ Finset.range (2 * m + 1),
      Polynomial.C ((-1 : ℚ) ^ j * (Nat.choose (2 * m) j : ℚ)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_comm 1 (-Polynomial.X : Polynomial ℚ), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul (Polynomial.X : Polynomial ℚ), mul_pow,
      show (-1 : Polynomial ℚ) ^ j = Polynomial.C ((-1 : ℚ) ^ j) by simp,
      ← map_natCast Polynomial.C, Polynomial.C_mul]; ring
  have h1 : polyIntM1One ℚ ((1 - Polynomial.X) ^ (2 * m) * ofList l) =
      ∑ j ∈ Finset.range (2 * m + 1), qPolyImTerm m l j := by
    rw [hbin, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      ← ofList_replicate_zero j l, polyIntM1One_ofList, qPolyImTerm]
  have h2 : ∑ j ∈ Finset.range (2 * m + 1), Polynomial.C (algebraMap ℚ ℚ
        ((Nat.choose (2 * m) j : ℚ) * (-1 : ℚ) ^ j) * polyIntM1One ℚ (Polynomial.X ^ j * ofList l))
        * Polynomial.X ^ (2 * m - j) =
      ∑ r ∈ Finset.range (2 * m + 1), Polynomial.C (qPolyImTerm m l (2 * m - r)) *
        Polynomial.X ^ r := by
    rw [Finset.sum_congr rfl (fun j _ ↦ by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, ← ofList_replicate_zero,
        polyIntM1One_ofList]; rw [mul_comm (Nat.choose (2 * m) j : ℚ), ← qPolyImTerm]),
      ← Finset.sum_range_reflect (fun j ↦ Polynomial.C (qPolyImTerm m l j) *
        Polynomial.X ^ (2 * m - j)) (2 * m + 1)]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have := Finset.mem_range.mp hr; rw [Nat.add_sub_cancel, show 2 * m - (2 * m - r) = r by omega]
  rw [smallBIm_apply, h1, h2, qPolyIm, ofList_qPolyImList m l _ (2 * m + 1) le_rfl]
  simp_rw [Nat.sub_self, zero_add, qSumRange_eq_finset_sum, Polynomial.C_sub, sub_mul,
    Finset.sum_sub_distrib]
  have hsum0 : (∑ j ∈ Finset.range (2 * m + 1), Polynomial.C
      (if j = 0 then ∑ k ∈ Finset.range (2 * m + 1), qPolyImTerm m l k else 0) * Polynomial.X ^ j)
      = Polynomial.C (∑ k ∈ Finset.range (2 * m + 1), qPolyImTerm m l k) := by
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi]) (fun h0 ↦ by simp at h0)]; simp
  rw [hsum0]

private def qPhi0 : List ℚ := [1 / 2, 0, -1 / 2]
private def qPhi3 : List ℚ := qPhiStep 1 qPhi0
private def qPhi5 : List ℚ := qPhiStep 2 qPhi0
private def qPhi6 : List ℚ := qPhiStep 1 qPhi3
private def qPhi7 : List ℚ := qPhiStep 3 qPhi0
private def qPhi8 : List ℚ := qPolyAdd (qPhiStep 1 qPhi5) (qPhiStep 2 qPhi3)
private def qPhi9a : List ℚ := qPhiStep 4 qPhi0
private def qPhi9b : List ℚ := qPhiStep 1 qPhi6
private def qPhi10a : List ℚ := qPhiStep 2 qPhi5
private def qPhi10b : List ℚ := qPolyAdd (qPhiStep 1 qPhi7) (qPhiStep 3 qPhi3)

section QComp
attribute [local simp] qPhiStep qPolyScale qPolyAdd qPolyIm qPolyImList qSumRange qPolyImTerm
  qPolyInt qPolyIntAux qMom
private theorem qPhi3_eq : qPhi3 = [-4 / 3, 0, 4 / 3] := by
  simp [qPhi3, qPhi0, Nat.choose_zero_right, Nat.choose_self]; norm_num
private theorem qPhi5_eq : qPhi5 = [44 / 15, 0, -8 / 5, 0, -4 / 3] := by
  simp [qPhi5, qPhi0, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num
private theorem qPhi6_eq : qPhi6 = [32 / 9, 0, -32 / 9] := by
  simp [qPhi6, qPhi3_eq, Nat.choose_zero_right, Nat.choose_self]; norm_num
private theorem qPhi7_eq : qPhi7 = [-148 / 21, 0, 12 / 7, 0, 4, 0, 4 / 3] := by
  simp [qPhi7, qPhi0, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num
private theorem qPhi8_eq : qPhi8 = [-736 / 45, 0, 64 / 5, 0, 32 / 9] := by
  simp [qPhi8, qPhi5_eq, qPhi3_eq, Nat.choose_succ_succ, Nat.choose_zero_right,
    Nat.choose_self]; norm_num
private theorem qPhi9a_eq : qPhi9a = [836 / 45, 0, -16 / 9, 0, -8, 0, -112 / 15, 0, -4 / 3] := by
  simp [qPhi9a, qPhi0, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num
private theorem qPhi9b_eq : qPhi9b = [-256 / 27, 0, 256 / 27] := by
  simp [qPhi9b, qPhi6_eq, Nat.choose_zero_right, Nat.choose_self]; norm_num
private theorem qPhi10a_eq : qPhi10a = [3456 / 175, 0, -5888 / 525, 0, -128 / 15] := by
  simp [qPhi10a, qPhi5_eq, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num
private theorem qPhi10b_eq : qPhi10b = [12832 / 315, 0, -928 / 35, 0, -32 / 3, 0, -32 / 9] := by
  simp [qPhi10b, qPhi7_eq, qPhi3_eq, Nat.choose_succ_succ, Nat.choose_zero_right,
    Nat.choose_self]; norm_num
end QComp

private noncomputable def liftQ (l : List ℚ) : Polynomial SmallBSym :=
  (ofList l).map (algebraMap ℚ SmallBSym)
private theorem liftQ_add (a b : List ℚ) : liftQ (qPolyAdd a b) = liftQ a + liftQ b := by
  simp [liftQ, ofList_qPolyAdd, Polynomial.map_add]
private theorem liftQ_scale (c : ℚ) (l : List ℚ) :
    liftQ (qPolyScale c l) = Polynomial.C (algebraMap ℚ SmallBSym c) * liftQ l := by
  simp [liftQ, ofList_qPolyScale, Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]
private theorem smallBIm_liftQ (m : ℕ) (l : List ℚ) :
    smallBIm SmallBSym m (liftQ l) = liftQ (qPolyIm m l) := by
  rw [liftQ, show algebraMap ℚ SmallBSym = (Algebra.ofId ℚ SmallBSym).toRingHom from rfl,
    ← smallBIm_map (Algebra.ofId ℚ SmallBSym) m (ofList l), smallBIm_ofList]; rfl
private theorem smallBIm_C_mul (m : ℕ) (c : SmallBSym) (p : Polynomial SmallBSym) :
    smallBIm SmallBSym m (Polynomial.C c * p) = Polynomial.C c * smallBIm SmallBSym m p := by
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul]
private theorem polyIntM1One_liftQ (l : List ℚ) :
    polyIntM1One SmallBSym (liftQ l) = algebraMap ℚ SmallBSym (qPolyInt l) := by
  rw [liftQ, show algebraMap ℚ SmallBSym = (Algebra.ofId ℚ SmallBSym).toRingHom from rfl,
    ← polyIntM1One_map (Algebra.ofId ℚ SmallBSym) (ofList l), polyIntM1One_ofList]; rfl
private noncomputable def symZetaPi (m : ℕ) : SmallBSym := symZetaOdd (m - 1) * symInvPi
private theorem symTerm_liftQ (m : ℕ) (s : SmallBSym) (l : List ℚ) :
    Polynomial.C (2 * (-1 : SmallBSym) ^ m * symZetaOdd (m - 1) * symInvPi) *
      smallBIm SmallBSym m (Polynomial.C s * liftQ l) =
      Polynomial.C (s * symZetaPi m) * liftQ (qPhiStep m l) := by
  rw [smallBIm_C_mul, smallBIm_liftQ, qPhiStep, liftQ_scale]
  simp only [symZetaPi, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
private theorem symTerm_liftQ_one (m : ℕ) (l : List ℚ) :
    Polynomial.C (2 * (-1 : SmallBSym) ^ m * symZetaOdd (m - 1) * symInvPi) *
      smallBIm SmallBSym m (liftQ l) = Polynomial.C (symZetaPi m) * liftQ (qPhiStep m l) := by
  simpa using symTerm_liftQ m 1 l

private theorem sum_Icc_expand {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ m ∈ Finset.Icc 1 1, f m = f 1) ∧ (∑ m ∈ Finset.Icc 1 2, f m = f 1 + f 2) ∧
    (∑ m ∈ Finset.Icc 1 3, f m = f 1 + f 2 + f 3) ∧
    (∑ m ∈ Finset.Icc 1 4, f m = f 1 + f 2 + f 3 + f 4) := by
  have h1 : ∑ m ∈ Finset.Icc 1 1, f m = f 1 := by simp
  have h2 : ∑ m ∈ Finset.Icc 1 2, f m = f 1 + f 2 := by
    rw [Finset.sum_Icc_succ_top (by decide), h1]
  have h3 : ∑ m ∈ Finset.Icc 1 3, f m = f 1 + f 2 + f 3 := by
    rw [Finset.sum_Icc_succ_top (by decide), h2]
  exact ⟨h1, h2, h3, by rw [Finset.sum_Icc_succ_top (by decide), h3]⟩

private theorem smallBPhiSym_0 : smallBPhiSym 0 = liftQ qPhi0 := by
  rw [smallBPhiSym_zero, liftQ, qPhi0, ofList, ofList, ofList, ofList]
  simp only [map_zero, Polynomial.map_zero, mul_zero, add_zero, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
  rw [show (-1 / 2 : ℚ) = -(1 / 2) by norm_num, map_neg, Polynomial.C_neg]; ring
private theorem smallBPhiSym_1 : smallBPhiSym 1 = 0 := by rw [smallBPhiSym_succ]; simp
private theorem smallBPhiSym_2 : smallBPhiSym 2 = 0 := by rw [smallBPhiSym_succ]; simp
private theorem smallBPhiSym_3 : smallBPhiSym 3 = Polynomial.C (symZetaPi 1) * liftQ qPhi3 := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).1, smallBPhiSym_0, symTerm_liftQ_one, qPhi3]
private theorem smallBPhiSym_4 : smallBPhiSym 4 = 0 := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).1, smallBPhiSym_1, LinearMap.map_zero, mul_zero]
private theorem smallBPhiSym_5 : smallBPhiSym 5 = Polynomial.C (symZetaPi 2) * liftQ qPhi5 := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).2.1, smallBPhiSym_2, smallBPhiSym_0,
    LinearMap.map_zero, mul_zero, zero_add, symTerm_liftQ_one, qPhi5]
private theorem smallBPhiSym_6 :
    smallBPhiSym 6 = Polynomial.C (symZetaPi 1 ^ 2) * liftQ qPhi6 := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).2.1, smallBPhiSym_1, smallBPhiSym_3,
    LinearMap.map_zero, mul_zero, add_zero, symTerm_liftQ, sq, qPhi6]
private theorem smallBPhiSym_7 : smallBPhiSym 7 = Polynomial.C (symZetaPi 3) * liftQ qPhi7 := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).2.2.1, smallBPhiSym_4, smallBPhiSym_2, smallBPhiSym_0]
  simp only [LinearMap.map_zero, mul_zero, zero_add]; rw [symTerm_liftQ_one, qPhi7]
private theorem smallBPhiSym_8 :
    smallBPhiSym 8 = Polynomial.C (symZetaPi 1 * symZetaPi 2) * liftQ qPhi8 := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).2.2.1, smallBPhiSym_1, smallBPhiSym_5, smallBPhiSym_3]
  simp only [LinearMap.map_zero, mul_zero, add_zero]
  rw [symTerm_liftQ, symTerm_liftQ, qPhi8, liftQ_add, mul_add, mul_comm (symZetaPi 2)]
private theorem smallBPhiSym_9 : smallBPhiSym 9 =
    Polynomial.C (symZetaPi 4) * liftQ qPhi9a + Polynomial.C (symZetaPi 1 ^ 3) * liftQ qPhi9b := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).2.2.2, smallBPhiSym_4, smallBPhiSym_2,
    smallBPhiSym_6, smallBPhiSym_0]; simp only [LinearMap.map_zero, mul_zero, add_zero]
  rw [symTerm_liftQ, symTerm_liftQ_one, qPhi9a, qPhi9b,
    show symZetaPi 1 ^ 2 * symZetaPi 1 = symZetaPi 1 ^ 3 by ring, add_comm]
private theorem smallBPhiSym_10 : smallBPhiSym 10 =
    Polynomial.C (symZetaPi 2 ^ 2) * liftQ qPhi10a +
      Polynomial.C (symZetaPi 1 * symZetaPi 3) * liftQ qPhi10b := by
  rw [smallBPhiSym_succ, (sum_Icc_expand _).2.2.2, smallBPhiSym_1, smallBPhiSym_7,
    smallBPhiSym_5, smallBPhiSym_3]; simp only [LinearMap.map_zero, mul_zero, add_zero]
  rw [symTerm_liftQ, symTerm_liftQ, symTerm_liftQ, qPhi10a, qPhi10b, liftQ_add, mul_add, sq,
    mul_comm (symZetaPi 3)]; ring

section QEval
attribute [local simp] qPolyInt qPolyIntAux qMom

/-- Explicit symbolic vacuum energy coefficients for $n = 0, \dots, 10$
($b^3/\pi^3$ through $b^{13}/\pi^{13}$). -/
theorem smallBEnergyCoeff_explicit :
    smallBEnergyCoeffSym 0 = algebraMap ℚ SmallBSym (1 / 6) ∧
    smallBEnergyCoeffSym 1 = 0 ∧ smallBEnergyCoeffSym 2 = 0 ∧
    smallBEnergyCoeffSym 3 = algebraMap ℚ SmallBSym (-4 / 9) * symZetaOdd 0 * symInvPi ∧
    smallBEnergyCoeffSym 4 = 0 ∧
    smallBEnergyCoeffSym 5 = algebraMap ℚ SmallBSym (16 / 15) * symZetaOdd 1 * symInvPi ∧
    smallBEnergyCoeffSym 6 =
      algebraMap ℚ SmallBSym (32 / 27) * symZetaOdd 0 ^ 2 * symInvPi ^ 2 ∧
    smallBEnergyCoeffSym 7 = algebraMap ℚ SmallBSym (-96 / 35) * symZetaOdd 2 * symInvPi ∧
    smallBEnergyCoeffSym 8 =
      algebraMap ℚ SmallBSym (-256 / 45) * symZetaOdd 0 * symZetaOdd 1 * symInvPi ^ 2 ∧
    smallBEnergyCoeffSym 9 =
      algebraMap ℚ SmallBSym (1024 / 135) * symZetaOdd 3 * symInvPi +
        algebraMap ℚ SmallBSym (-256 / 81) * symZetaOdd 0 ^ 3 * symInvPi ^ 3 ∧
    smallBEnergyCoeffSym 10 =
      algebraMap ℚ SmallBSym (11264 / 1575) * symZetaOdd 1 ^ 2 * symInvPi ^ 2 +
        algebraMap ℚ SmallBSym (512 / 35) * symZetaOdd 0 * symZetaOdd 2 * symInvPi ^ 2 := by
  simp only [smallBEnergyCoeffSym_def, smallBPhiSym_0, smallBPhiSym_1, smallBPhiSym_2,
    smallBPhiSym_3, smallBPhiSym_4, smallBPhiSym_5, smallBPhiSym_6, smallBPhiSym_7,
    smallBPhiSym_8, smallBPhiSym_9, smallBPhiSym_10, map_zero, map_add,
    ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, polyIntM1One_liftQ, symZetaPi,
    mul_zero, true_and]
  have hq (d : ℚ) (l : List ℚ) (hl : (1 / 4 : ℚ) * qPolyInt l = d) (s : SmallBSym) :
      algebraMap ℚ SmallBSym (1 / 4) * (s * algebraMap ℚ SmallBSym (qPolyInt l)) =
        algebraMap ℚ SmallBSym d * s := by rw [mul_left_comm, ← map_mul, hl, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, show (1 / 4 : ℚ) * qPolyInt qPhi0 = 1 / 6 by simp [qPhi0]; norm_num]
  · rw [hq (-4 / 9) qPhi3 (by simp [qPhi3_eq]; norm_num)]; ring
  · rw [hq (16 / 15) qPhi5 (by simp [qPhi5_eq]; norm_num)]; ring
  · rw [hq (32 / 27) qPhi6 (by simp [qPhi6_eq]; norm_num)]; ring
  · rw [hq (-96 / 35) qPhi7 (by simp [qPhi7_eq]; norm_num)]; ring
  · rw [hq (-256 / 45) qPhi8 (by simp [qPhi8_eq]; norm_num)]; ring
  · rw [mul_add, hq (1024 / 135) qPhi9a (by simp [qPhi9a_eq]; norm_num),
      hq (-256 / 81) qPhi9b (by simp [qPhi9b_eq]; norm_num)]; ring
  · rw [mul_add, hq (11264 / 1575) qPhi10a (by simp [qPhi10a_eq]; norm_num),
      hq (512 / 35) qPhi10b (by simp [qPhi10b_eq]; norm_num)]; ring

end QEval

/-- Real-valued explicit vacuum energy coefficients for $n = 0, \dots, 10$. -/
theorem smallBEnergyCoeffReal_explicit :
    smallBEnergyCoeffReal 0 = 1 / 6 ∧
    smallBEnergyCoeffReal 1 = 0 ∧ smallBEnergyCoeffReal 2 = 0 ∧
    smallBEnergyCoeffReal 3 = -(4 * (riemannZeta 3).re / (9 * Real.pi)) ∧
    smallBEnergyCoeffReal 4 = 0 ∧
    smallBEnergyCoeffReal 5 = 16 * (riemannZeta 5).re / (15 * Real.pi) ∧
    smallBEnergyCoeffReal 6 = 32 * (riemannZeta 3).re ^ 2 / (27 * Real.pi ^ 2) ∧
    smallBEnergyCoeffReal 7 = -(96 * (riemannZeta 7).re / (35 * Real.pi)) ∧
    smallBEnergyCoeffReal 8 =
      -(256 * (riemannZeta 3).re * (riemannZeta 5).re / (45 * Real.pi ^ 2)) ∧
    smallBEnergyCoeffReal 9 =
      1024 * (riemannZeta 9).re / (135 * Real.pi) -
        256 * (riemannZeta 3).re ^ 3 / (81 * Real.pi ^ 3) ∧
    smallBEnergyCoeffReal 10 =
      11264 * (riemannZeta 5).re ^ 2 / (1575 * Real.pi ^ 2) +
        512 * (riemannZeta 3).re * (riemannZeta 7).re / (35 * Real.pi ^ 2) := by
  rcases smallBEnergyCoeff_explicit with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  simp only [smallBEnergyCoeffReal_def, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, map_zero,
    map_add, map_mul, map_pow, smallBSymEval.commutes, smallBSymEval_symInvPi,
    smallBSymEval_symZetaOdd]
  repeat' constructor
  all_goals first | (norm_num [div_eq_mul_inv]; done) | (norm_num [div_eq_mul_inv]; ring)

private theorem smallBPhiSym_deg_invPi (n k : ℕ) :
    MvPolynomial.degreeOf none ((smallBPhiSym n).coeff k) ≤ n / 3 := by
  have hcoeff_sum (s : Finset ℕ) (f : ℕ → Polynomial SmallBSym) (i : ℕ) :
      (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
    classical induction s using Finset.induction_on <;> simp_all
  have hpolyInt (p : Polynomial SmallBSym) (d : ℕ)
      (hp : ∀ i, MvPolynomial.degreeOf none (p.coeff i) ≤ d) :
      MvPolynomial.degreeOf none (polyIntM1One SmallBSym p) ≤ d := by
    rw [polyIntM1One_apply]; refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le
      fun i _ ↦ (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C, add_zero]; exact hp i
  have hliftQ_mul (q : Polynomial ℚ) (p : Polynomial SmallBSym) (d : ℕ)
      (hp : ∀ i, MvPolynomial.degreeOf none (p.coeff i) ≤ d) (i : ℕ) :
      MvPolynomial.degreeOf none ((q.map (algebraMap ℚ SmallBSym) * p).coeff i) ≤ d := by
    rw [Polynomial.coeff_mul]; refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le
      fun ab _ ↦ (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
    rw [Polynomial.coeff_map, MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C, zero_add]
    exact hp ab.2
  have him (m : ℕ) (p : Polynomial SmallBSym) (d : ℕ)
      (hp : ∀ i, MvPolynomial.degreeOf none (p.coeff i) ≤ d) (i : ℕ) :
      MvPolynomial.degreeOf none ((smallBIm SmallBSym m p).coeff i) ≤ d := by
    rw [smallBIm_apply, Polynomial.coeff_sub, hcoeff_sum]
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.coeff_C]; split_ifs
      · rw [← show ((1 - Polynomial.X : Polynomial ℚ) ^ (2 * m)).map (algebraMap ℚ SmallBSym) =
          (1 - Polynomial.X) ^ (2 * m) by simp]; exact hpolyInt _ d (hliftQ_mul _ p d hp)
      · simp
    · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
      · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C, zero_add,
          ← show ((Polynomial.X : Polynomial ℚ) ^ j).map (algebraMap ℚ SmallBSym) =
            Polynomial.X ^ j by simp]; exact hpolyInt _ d (hliftQ_mul _ p d hp)
      · simp
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih => cases n with
    | zero =>
      rw [smallBPhiSym_zero, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X_pow]
      refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
        split_ifs <;> simp [MvPolynomial.algebraMap_eq]
    | succ n =>
      rw [smallBPhiSym_succ, hcoeff_sum]
      refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      have hm1 := (Finset.mem_Icc.mp hm).1; have h2m := (Finset.mem_Icc.mp hm).2
      rw [Polynomial.coeff_C_mul]; refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have hc : MvPolynomial.degreeOf none
          (2 * (-1 : SmallBSym) ^ m * symZetaOdd (m - 1) * symInvPi) ≤ 1 := by
        have h2 : MvPolynomial.degreeOf none (2 : SmallBSym) = 0 := by
          rw [← map_ofNat (MvPolynomial.C (σ := Option ℕ) (R := ℚ)) 2, MvPolynomial.degreeOf_C]
        have hm1_pow : MvPolynomial.degreeOf none ((-1 : SmallBSym) ^ m) ≤ 0 :=
          (MvPolynomial.degreeOf_pow_le none (-1 : SmallBSym) m).trans (by
            rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_one, mul_zero])
        have hzeta : MvPolynomial.degreeOf none (symZetaOdd (m - 1)) = 0 := by
          rw [symZetaOdd_def, MvPolynomial.degreeOf_X_of_ne (by simp)]
        have hpi : MvPolynomial.degreeOf none symInvPi = 1 := by
          rw [symInvPi_def, MvPolynomial.degreeOf_X_self]
        have hm1 := MvPolynomial.degreeOf_mul_le none
          (2 * (-1 : SmallBSym) ^ m * symZetaOdd (m - 1)) symInvPi
        have hm2 := MvPolynomial.degreeOf_mul_le none
          (2 * (-1 : SmallBSym) ^ m) (symZetaOdd (m - 1))
        have hm3 := MvPolynomial.degreeOf_mul_le none (2 : SmallBSym) ((-1 : SmallBSym) ^ m)
        omega
      exact (add_le_add hc (him m _ ((n - 2 * m) / 3)
        (fun i ↦ ih (n - 2 * m) (by omega) i) k)).trans (by omega)

/-- Every `smallBEnergyCoeffReal n` decomposes as $\sum_{r \le \lfloor n/3 \rfloor} c_r \pi^{-r}$
with $c_r \in \mathbb{Q}[\zeta(3), \zeta(5), \ldots]$ (`oddZetaSubring`). -/
theorem smallBEnergyCoeffReal_mem_oddZetaSubring_sum (n : ℕ) :
    ∃ c : ℕ → ℝ, (∀ r, c r ∈ oddZetaSubring) ∧
      smallBEnergyCoeffReal n = ∑ r ∈ Finset.range (n / 3 + 1), c r * Real.pi⁻¹ ^ r := by
  classical
  have hdeg : MvPolynomial.degreeOf none (smallBEnergyCoeffSym n) ≤ n / 3 := by
    rw [smallBEnergyCoeffSym_def, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add, polyIntM1One_apply]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ ↦
      (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C, add_zero]
    exact smallBPhiSym_deg_invPi n k
  let p := smallBEnergyCoeffSym n
  let monVal (m : Option ℕ →₀ ℕ) : ℝ := (p.coeff m : ℝ) * ∏ v ∈ m.support.erase none,
    (match v with | none => 1 | some k => (riemannZeta (2 * k + 3 : ℕ)).re) ^ m v
  have hmonVal_mem (m : Option ℕ →₀ ℕ) : monVal m ∈ oddZetaSubring := by
    refine oddZetaSubring.mul_mem (ratCast_mem_oddZetaSubring _)
      (oddZetaSubring.prod_mem fun v hv ↦ oddZetaSubring.pow_mem ?_ _)
    rcases v with _ | k
    · exact absurd rfl (Finset.mem_erase.mp hv).1
    · exact oddZeta_re_mem_oddZetaSubring k
  refine ⟨fun r ↦ ∑ m ∈ p.support.filter (· none = r), monVal m,
    fun r ↦ oddZetaSubring.sum_mem fun m _ ↦ hmonVal_mem m, ?_⟩
  rw [smallBEnergyCoeffReal_def, show smallBEnergyCoeffSym n = p from rfl]
  conv_lhs => rw [p.as_sum, map_sum]
  have hsplit : ∑ m ∈ p.support, smallBSymEval (MvPolynomial.monomial m (p.coeff m)) =
      ∑ m ∈ p.support, monVal m * Real.pi⁻¹ ^ m none := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, smallBSymEval.commutes,
      eq_ratCast, map_finsuppProd, Finsupp.prod]; simp_rw [map_pow]
    have hsub : (∏ v ∈ m.support.erase none, smallBSymEval (MvPolynomial.X v) ^ m v) =
        ∏ v ∈ m.support.erase none, (match v with
          | none => (1 : ℝ) | some k => (riemannZeta (2 * k + 3 : ℕ)).re) ^ m v :=
      Finset.prod_congr rfl fun v hv ↦ by
        rcases v with _ | k
        · exact absurd rfl (Finset.mem_erase.mp hv).1
        · rw [← symZetaOdd_def, smallBSymEval_symZetaOdd]
    dsimp [monVal]; rw [← hsub]; by_cases hm0 : none ∈ m.support
    · rw [← Finset.mul_prod_erase m.support _ hm0, ← symInvPi_def, smallBSymEval_symInvPi]; ring
    · rw [Finset.erase_eq_of_notMem hm0, Finsupp.notMem_support_iff.mp hm0, pow_zero, mul_one]
  rw [hsplit, ← Finset.sum_fiberwise_of_maps_to (g := fun m : Option ℕ →₀ ℕ ↦ m none)
    (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((MvPolynomial.le_degreeOf_of_mem_support none hm).trans hdeg)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]

end Papers.arxiv_2606_09972
