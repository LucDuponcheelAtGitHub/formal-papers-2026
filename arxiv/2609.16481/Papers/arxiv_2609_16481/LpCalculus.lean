module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_16481.RadialEnergy
public import Papers.arxiv_2609_16481.RadialSpaces
public import TauCeti.MeasureTheory.Function.Lp.Duality
public import TauCeti.MeasureTheory.Function.Lp.StrictConvex
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nonlinear $L^p$ Duality Map, Norm Differentiability, Radon--Riesz, and Hölder Extremals

Banach-space $L^p$ calculus for Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite
inverse nodal problems for singular weighted Sturm--Liouville equations: variational selection and
spectral matching* (`arXiv:2609.16481v2`,
`radial_inverse_nodal260916.tex`).

For $1 < p < \infty$ and $p^\dagger = p / (p - 1)$, we formalize: (1) the scalar duality bijection
$\varphi_p(s) = |s|^{p - 2} s$ with inverse $\varphi_{p^\dagger}$ and the continuous Nemytskii map
$\Phi_p : L^p(\mu) \to L^{p^\dagger}(\mu)$; (2) $C^1$ and strict Fréchet differentiability of
$f \mapsto \|f\|_{L^p}^p$ and $q \mapsto \|q - q_0\|_{L^p}$ ($q \ne q_0$); (3) the Radon--Riesz
theorem and reflexive direct-method existence in $L^p(\mu)$; and (4) explicit construction and
strict-convexity uniqueness of the unit-pairing Hölder extremal $\Theta \in L^p(\mu)$ for $G \ne 0$
in $L^{p^\dagger}(\mu)$, verified on $L^3_w(0, 1)$.

## Main declarations

- **Pointwise $p$-power duality**: `phiP`, `phiP_def`, `phiP_zero`, `phiP_neg`, `abs_phiP`,
  `phiP_eq_sign_mul`, `phiP_mul_self`, `phiP_conjugateExp_phiP`, `phiP_phiP_conjugateExp`,
  `continuous_phiP`, `toReal_conjExponent_eq_conjugateExp`.
- **Nemytskii $L^p \to L^{p^\dagger}$ map**: `memLp_phiP_of_holderConjugate`, `memLp_phiP`,
  `phiPLp`, `phiPLp_ae`, `norm_phiPLp`, `integral_phiP_mul_self`, `continuous_phiPLp`.
- **$C^1$ and strict Fréchet derivatives on $L^p$**: `lpNormRpowDeriv`, `lpNormRpowDeriv_apply`,
  `norm_lpNormRpowDeriv_le`, `norm_lpNormRpowDeriv`, `lpNormRpowDeriv_eq_smul_toDual`,
  `continuous_lpNormRpowDeriv`, `hasFDerivAt_norm_rpow_Lp`, `contDiff_one_norm_rpow_Lp`,
  `hasStrictFDerivAt_norm_rpow_Lp`, `hasStrictFDerivAt_norm_sub_Lp`, `norm_sub_Lp_deriv_apply`.
- **Radon--Riesz and variational existence**: `tendsto_of_tendsto_weakSpace_of_tendsto_norm`,
  `tendsto_Lp_of_tendsto_weakSpace_of_tendsto_norm`, `exists_isMinOn_norm_sub_Lp`.
- **Sharp Hölder extremal uniqueness & radial witness**: `dualExtremal`, `dualExtremal_ae`,
  `integral_mul_dualExtremal`, `norm_dualExtremal`,
  `eq_dualExtremal_of_integral_eq_one_and_norm_le`, `exists_radialLp_dualExtremal_witness`.

## Source correspondence

`radial_inverse_nodal260916.tex` (`arXiv:2609.16481v2`):
- Section 4, lines 1660--1674 (`exists_isMinOn_norm_sub_Lp`, `phiP`, `phiP_conjugateExp_phiP`,
  `phiP_phiP_conjugateExp`, `phiPLp`, `continuous_phiPLp`) and lines 1721--1728
  (`\label{thm:EL-full}`, `lpNormRpowDeriv`, `hasStrictFDerivAt_norm_sub_Lp`,
  `norm_sub_Lp_deriv_apply`).
- Section 6, lines 1992--2068 (`\label{eq:benchmark-dual-gradient}`, `dualExtremal`,
  `dualExtremal_ae`,
  `integral_mul_dualExtremal`, `norm_dualExtremal`,
  `eq_dualExtremal_of_integral_eq_one_and_norm_le`,
  `tendsto_Lp_of_tendsto_weakSpace_of_tendsto_norm`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise `p`-Power Duality Map `phiP` -/

section PointwisePhiP

/-- The scalar `p`-power duality map `\varphi_p(s) = |s| ^ (p - 2) * s`. -/
def phiP (p s : ℝ) : ℝ := |s| ^ (p - 2) * s

/-- Definitional formula for `phiP`. -/
theorem phiP_def (p s : ℝ) : phiP p s = |s| ^ (p - 2) * s := rfl

@[simp, grind =] theorem phiP_zero (p : ℝ) : phiP p 0 = 0 := by simp [phiP_def]
@[simp, grind =] theorem phiP_neg (p s : ℝ) : phiP p (-s) = -phiP p s := by simp [phiP_def]
@[simp] theorem phiP_two (s : ℝ) : phiP 2 s = s := by simp [phiP_def]

/-- Multiplicativity `\varphi_p(a * s) = \varphi_p(a) * \varphi_p(s)` for all real `p, a, s`. -/
theorem phiP_mul (p a s : ℝ) : phiP p (a * s) = phiP p a * phiP p s := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne s 0 with rfl | hs; · simp
  rw [phiP_def, phiP_def, phiP_def, abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg s)]; ring

/-- Evaluation `\varphi_p(s) = s ^ (p - 1)` for `1 < p` and `0 ≤ s`. -/
theorem phiP_of_nonneg {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) : phiP p s = s ^ (p - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [phiP_def, abs_of_pos hs_pos, ← Real.rpow_add_one hs_pos.ne']; ring_nf

/-- Nonnegative homogeneity `\varphi_p(c * s) = c ^ (p - 1) * \varphi_p(s)` (`1 < p`, `0 ≤ c`). -/
theorem phiP_mul_of_nonneg {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (s : ℝ) :
    phiP p (c * s) = c ^ (p - 1) * phiP p s := by rw [phiP_mul, phiP_of_nonneg hp hc]

/-- Modulus identity `|\varphi_p(s)| = |s| ^ (p - 1)` for `1 < p`. -/
@[simp, grind =] theorem abs_phiP {p : ℝ} (hp : 1 < p) (s : ℝ) : |phiP p s| = |s| ^ (p - 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [phiP_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
      ← Real.rpow_add_one (abs_pos.mpr hs).ne']; ring_nf

/-- Sign-modulus representation `\varphi_p(s) = \mathrm{sgn}(s) * |s| ^ (p - 1)` for `1 < p`. -/
theorem phiP_eq_sign_mul {p : ℝ} (hp : 1 < p) (s : ℝ) :
    phiP p s = Real.sign s * |s| ^ (p - 1) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, phiP_def]
    have hpow : |s| ^ (p - 1) = |s| ^ (p - 2) * |s| := by
      rw [← Real.rpow_add_one (abs_pos.mpr hs.ne).ne']; ring_nf
    rw [hpow, abs_of_neg hs]; ring
  · simp
  · rw [Real.sign_of_pos hs, one_mul, phiP_of_nonneg hp hs.le, abs_of_pos hs]

/-- Diagonal pairing identity `\varphi_p(s) * s = |s| ^ p` for `1 < p`. -/
@[simp, grind =] theorem phiP_mul_self {p : ℝ} (hp : 1 < p) (s : ℝ) : phiP p s * s = |s| ^ p := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · calc phiP p s * s = |s| ^ (p - 2) * s ^ 2 := by rw [phiP_def]; ring
      _ = |s| ^ (p - 2) * |s| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
      _ = |s| ^ p := by rw [← Real.rpow_add (abs_pos.mpr hs)]; ring_nf

/-- Pointwise inversion `\varphi_{p^\dagger}(\varphi_p(s)) = s` for `1 < p`. -/
@[simp, grind =] theorem phiP_conjugateExp_phiP {p : ℝ} (hp : 1 < p) (s : ℝ) :
    phiP (conjugateExp p) (phiP p s) = s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hpos : 0 < |s| := abs_pos.mpr hs
    have hexp : (p - 1) * (conjugateExp p - 2) + (p - 2) = 0 := by
      rw [conjugateExp_def]; field_simp [(sub_pos.mpr hp).ne']; ring
    calc phiP (conjugateExp p) (phiP p s)
        = (|s| ^ (p - 1)) ^ (conjugateExp p - 2) * |s| ^ (p - 2) * s := by
            rw [phiP_def (conjugateExp p), abs_phiP hp, phiP_def p]; ring
      _ = |s| ^ ((p - 1) * (conjugateExp p - 2) + (p - 2)) * s := by
          rw [← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
      _ = s := by rw [hexp, Real.rpow_zero, one_mul]

/-- Reverse pointwise inversion `\varphi_p(\varphi_{p^\dagger}(s)) = s` for `1 < p`. -/
@[simp, grind =] theorem phiP_phiP_conjugateExp {p : ℝ} (hp : 1 < p) (s : ℝ) :
    phiP p (phiP (conjugateExp p) s) = s := by
  simpa only [conjugateExp_involutive hp.ne'] using
    phiP_conjugateExp_phiP (one_lt_conjugateExp hp) s

/-- Continuity of `s ↦ phiP p s` on `ℝ` for `1 < p`. -/
theorem continuous_phiP {p : ℝ} (hp : 1 < p) : Continuous (phiP p) := by
  rw [continuous_iff_continuousAt]; intro s
  rcases eq_or_ne s 0 with rfl | hs
  · rw [ContinuousAt, phiP_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : ContinuousAt (fun y : ℝ ↦ |y| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    simpa [Real.norm_eq_abs, abs_phiP hp, Real.zero_rpow (sub_pos.mpr hp).ne'] using hcont.tendsto
  · change ContinuousAt (fun y : ℝ ↦ |y| ^ (p - 2) * y) s
    exact (continuousAt_id.abs.rpow_const (Or.inl (abs_pos.mpr hs).ne')).mul continuousAt_id

/-- Strict inequality `1 < p.conjExponent` for `1 ≤ p < ∞`. -/
theorem one_lt_ennreal_conjExponent {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    1 < p.conjExponent := by
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp
  exact (ENNReal.HolderConjugate.lt_top_iff_one_lt p p.conjExponent).mp hp_top.lt_top

/-- Finiteness `p.conjExponent ≠ ∞` for `1 < p`. -/
theorem ennreal_conjExponent_ne_top {p : ℝ≥0∞} (hp : 1 < p) : p.conjExponent ≠ ∞ := by
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  exact ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).mpr hp).ne

/-- Involution `p.conjExponent.conjExponent = p` on `ℝ≥0∞` for `1 ≤ p`. -/
theorem ennreal_conjExponent_involutive {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p.conjExponent.conjExponent = p := by
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp
  exact ENNReal.HolderConjugate.conjExponent_eq (p := p.conjExponent) (q := p)

/-- Agreement `p.conjExponent.toReal = conjugateExp p.toReal` for `1 < p < ∞`. -/
theorem toReal_conjExponent_eq_conjugateExp {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    p.conjExponent.toReal = conjugateExp p.toReal := by
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  rw [conjugateExp_def]
  exact (ENNReal.HolderConjugate.toReal (q := p.conjExponent)
    (by simpa using ENNReal.toReal_strict_mono hp_top hp)).conjugate_eq

end PointwisePhiP

/-! ### 2. Nemytskii `L^p → L^{p†}` Operator `phiPLp` and Continuity -/

section NemytskiiPhiP

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For Hölder conjugate `p, q` (`1 < p < ∞`), `f ∈ L^p(μ)` implies `phiP p (f ·) ∈ L^q(μ)`. -/
theorem memLp_phiP_of_holderConjugate {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) {f : α → ℝ} (hf : MemLp f p μ) :
    MemLp (fun x ↦ phiP p.toReal (f x)) q μ := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hq_eq : q.toReal = p.toReal / (p.toReal - 1) :=
    (ENNReal.HolderConjugate.toReal (q := q) hp_gt).conjugate_eq
  rw [← integrable_norm_rpow_iff
    ((continuous_phiP hp_gt).comp_aestronglyMeasurable hf.aestronglyMeasurable) hq0 hq_top]
  have hnorm : (fun x ↦ ‖phiP p.toReal (f x)‖ ^ q.toReal) = fun x ↦ ‖f x‖ ^ p.toReal := by
    ext x; rw [Real.norm_eq_abs, abs_phiP hp_gt, hq_eq, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne', Real.norm_eq_abs]
  rw [hnorm]; exact hf.integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top

/-- For `1 < p < ∞` and `f : Lp ℝ p μ`, `x ↦ phiP p.toReal (f x)` lies in `L^{p†}(μ)`. -/
theorem memLp_phiP {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    MemLp (fun x ↦ phiP p.toReal (f x)) p.conjExponent μ := by
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  exact memLp_phiP_of_holderConjugate hp hp_top (Lp.memLp f)

/-- Dual-direction `MemLp`: for `1 < p < ∞` and `G : Lp ℝ p.conjExponent μ`,
`x ↦ phiP p.conjExponent.toReal (G x)` lies in `L^p(μ)`. -/
theorem memLp_phiP_conj {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (G : Lp ℝ p.conjExponent μ) :
    MemLp (fun x ↦ phiP p.conjExponent.toReal (G x)) p μ := by
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  exact memLp_phiP_of_holderConjugate
    (one_lt_ennreal_conjExponent hp.le hp_top) (ennreal_conjExponent_ne_top hp) (Lp.memLp G)

/-- Nonlinear Nemytskii duality map `Lp ℝ p μ → Lp ℝ p.conjExponent μ` sending `f` to the `L^{p†}`
class of `x ↦ phiP p.toReal (f x)` for `1 < p < ∞` (and `0` outside `1 < p < ∞`). -/
def phiPLp {p : ℝ≥0∞} (f : Lp ℝ p μ) : Lp ℝ p.conjExponent μ := by
  classical
  exact if h : 1 < p ∧ p ≠ ∞ then (memLp_phiP h.1 h.2 f).toLp (fun x ↦ phiP p.toReal (f x)) else 0

/-- Definitional formula for `phiPLp` when `1 < p < ∞`. -/
theorem phiPLp_eq_toLp {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    phiPLp f = (memLp_phiP hp hp_top f).toLp (fun x ↦ phiP p.toReal (f x)) := by
  classical rw [phiPLp, dite_eq_left ⟨hp, hp_top⟩]

/-- Almost-everywhere representative of `phiPLp f` for `1 < p < ∞`. -/
theorem phiPLp_ae {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    (phiPLp f : α → ℝ) =ᵐ[μ] fun x ↦ phiP p.toReal (f x) := by
  rw [phiPLp_eq_toLp hp hp_top f]; exact (memLp_phiP hp hp_top f).coeFn_toLp

@[simp, grind =] theorem phiPLp_zero {p : ℝ≥0∞} : phiPLp (0 : Lp ℝ p μ) = 0 := by
  classical
  by_cases h : 1 < p ∧ p ≠ ∞
  · let _ : p.HolderConjugate p.conjExponent := .conjExponent h.1.le
    let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
    rw [phiPLp_eq_toLp h.1 h.2, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [(memLp_phiP h.1 h.2 0).coeFn_toLp, Lp.coeFn_zero ℝ p μ] with x hx h0
    rw [hx, h0, Pi.zero_apply, phiP_zero]
  · simp [phiPLp, h]

/-- Norm identity `‖phiPLp f‖ = ‖f‖ ^ (p.toReal - 1)` for `1 < p < ∞`. -/
@[simp, grind =] theorem norm_phiPLp {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ‖phiPLp f‖ = ‖f‖ ^ (p.toReal - 1) := by
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hq0 : p.conjExponent ≠ 0 := ENNReal.HolderConjugate.ne_zero p.conjExponent p
  have hq_top : p.conjExponent ≠ ∞ := ennreal_conjExponent_ne_top hp
  have hq_eq : p.conjExponent.toReal = p.toReal / (p.toReal - 1) := by
    rw [toReal_conjExponent_eq_conjugateExp hp hp_top, conjugateExp_def]
  have hq_pos : 0 < p.conjExponent.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpow : ‖phiPLp f‖ ^ p.conjExponent.toReal = ‖f‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top (phiPLp f),
      ← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top f]
    refine integral_congr_ae ((phiPLp_ae hp hp_top f).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Real.norm_eq_abs, abs_phiP hp_gt, hq_eq, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne', Real.norm_eq_abs]
  rw [← Real.rpow_rpow_inv (norm_nonneg (phiPLp f)) hq_pos.ne', hpow, hq_eq,
    ← Real.rpow_mul (norm_nonneg f), inv_div]
  congr 1; field_simp [hp_pos.ne']

/-- Integrability of `x ↦ phiP p.toReal (f x) * g x` for `f, g : Lp ℝ p μ` (`1 < p < ∞`). -/
theorem integrable_phiP_mul {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f g : Lp ℝ p μ) :
    Integrable (fun x ↦ phiP p.toReal (f x) * g x) μ := by
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  exact (memLp_phiP hp hp_top f).integrable_mul (Lp.memLp g)

/-- Diagonal integral identity `∫ x, phiP p.toReal (f x) * f x ∂μ = ‖f‖ ^ p.toReal`
(`1 < p < ∞`). -/
theorem integral_phiP_mul_self {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ∫ x, phiP p.toReal (f x) * f x ∂μ = ‖f‖ ^ p.toReal := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  rw [← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top f]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [phiP_mul_self hp_gt, Real.norm_eq_abs])

/-- `L^p` class form `∫ x, phiPLp f x * f x ∂μ = ‖f‖ ^ p.toReal` (`1 < p < ∞`). -/
theorem integral_phiPLp_mul_self {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ∫ x, phiPLp f x * f x ∂μ = ‖f‖ ^ p.toReal := by
  rw [← integral_phiP_mul_self hp hp_top f]
  exact integral_congr_ae ((phiPLp_ae hp hp_top f).mono fun x hx ↦ by dsimp only; rw [hx])

/-- Scalar real Hölder inequality `|∫ x, g x * h x ∂μ| ≤ ‖g‖ * ‖h‖` (`[q.HolderConjugate p]`). -/
theorem abs_integral_mul_le {q p : ℝ≥0∞} [q.HolderConjugate p]
    (g : Lp ℝ q μ) (h : Lp ℝ p μ) : |∫ x, g x * h x ∂μ| ≤ ‖g‖ * ‖h‖ := by
  have hen := TauCeti.enorm_integral_mul_le (μ := μ) (p := q) (q := p) (u := g) (v := h)
  rw [← Real.norm_eq_abs, ← toReal_eNorm, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) (Lp.eLpNorm_ne_top h)) hen

private lemma exists_subseq_tendsto_phiPLp {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p.conjExponent)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → Lp ℝ p μ} {f : Lp ℝ p μ}
    (hu : Tendsto u atTop (𝓝 f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ phiPLp (u (φ k))) atTop (𝓝 (phiPLp f)) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq_top : p.conjExponent ≠ ∞ := ennreal_conjExponent_ne_top hp
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(u n) - ⇑f) p μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u f).mp hu
  have hev : ∀ k : ℕ, ∀ᶠ n in atTop, eLpNorm (⇑(u n) - ⇑f) p μ < (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦
    (tendsto_order.mp heLp).2 _ (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k)
  obtain ⟨φ, hφ, hφ_bound⟩ := Filter.extraction_forall_of_eventually hev
  let d : ℕ → α → ℝ≥0∞ := fun k x ↦ ‖u (φ k) x - f x‖ₑ
  let S : α → ℝ≥0∞ := fun x ↦ ∑' k, d k x
  have hd_meas (k : ℕ) : AEMeasurable (d k) μ :=
    ((Lp.aestronglyMeasurable (u (φ k))).sub (Lp.aestronglyMeasurable f)).eNorm
  have hS_meas : AEMeasurable S μ := AEMeasurable.tsum hd_meas
  have hS_eLp : eLpNorm S p μ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
    refine TauCeti.eLpNorm_ennreal_le_of_ae_tendsto (u := atTop)
      (fun N ↦ (Finset.range N).aemeasurable_fun_sum fun k _ ↦ hd_meas k)
      (.of_forall fun x ↦ ENNReal.tendsto_nat_tsum fun k ↦ d k x) (.of_forall fun N ↦ ?_)
    rw [show (fun x ↦ ∑ k ∈ Finset.range N, d k x) = ∑ k ∈ Finset.range N, d k by ext x; simp]
    refine (eLpNorm_sum_le Fact.out).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_le_tsum _))
    exact (eLpNorm_eNorm (⇑(u (φ k)) - ⇑f)
      ((Lp.aestronglyMeasurable (u (φ k))).sub (Lp.aestronglyMeasurable f))).trans_le
      (hφ_bound k).le
  have htsum_ne_top : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ≠ ∞ := by
    simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  have hS_ne_top : eLpNorm S p μ ≠ ∞ := ne_top_of_le_ne_top htsum_ne_top hS_eLp
  have hS_fin : ∀ᵐ x ∂μ, S x < ∞ := TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 hS_ne_top
  have hS_real_mem : MemLp (fun x ↦ (S x).toReal) p μ := by
    rw [memLp_iff]
    have hae_enorm : (fun x ↦ ‖(S x).toReal‖ₑ) =ᵐ[μ] S := hS_fin.mono fun x hx ↦ by
      dsimp only
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    rw [← eLpNorm_eNorm _ hS_meas.ennreal_toReal.aestronglyMeasurable, eLpNorm_congr_ae hae_enorm]
    exact hS_ne_top.lt_top
  let w : α → ℝ := fun x ↦ |f x| + (S x).toReal
  let B : α → ℝ := fun x ↦ phiP p.toReal (w x)
  have hB_mem : MemLp B p.conjExponent μ :=
    memLp_phiP_of_holderConjugate hp hp_top ((Lp.memLp f).abs.add hS_real_mem)
  refine ⟨φ, hφ, ?_⟩
  have hconv : Tendsto (fun k ↦ eLpNorm
      ((fun x ↦ phiP p.toReal (u (φ k) x)) - fun x ↦ phiP p.toReal (f x)) p.conjExponent μ)
      atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) hq_top
      (.of_forall fun k ↦ (continuous_phiP hp_gt).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (u (φ k))))
      hB_mem (.of_forall fun k ↦ hS_fin.mono fun x hx ↦ ?_) (hS_fin.mono fun x hx ↦ ?_)
    · have hdk_le : d k x ≤ S x := le_tsum (fun m ↦ d m x) k
      have hdiff_le : |u (φ k) x - f x| ≤ (S x).toReal := (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
        (by simpa only [d, ← ofReal_norm, Real.norm_eq_abs] using hdk_le)
      have hu_le : |u (φ k) x| ≤ w x := by
        dsimp only [w]; linarith [abs_sub_abs_le_abs_sub (u (φ k) x) (f x), hdiff_le]
      have hf_le : |f x| ≤ w x := le_add_of_nonneg_right ENNReal.toReal_nonneg
      have hw_nn : 0 ≤ w x := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
      have hBx : B x = w x ^ (p.toReal - 1) := phiP_of_nonneg hp_gt hw_nn
      have htri : |phiP p.toReal (u (φ k) x) - phiP p.toReal (f x)| ≤ 2 * |B x| :=
        (abs_sub _ _).trans <| by
          rw [abs_phiP hp_gt, abs_phiP hp_gt, hBx, abs_of_nonneg (Real.rpow_nonneg hw_nn _)]
          linarith [Real.rpow_le_rpow (abs_nonneg _) hu_le (sub_pos.mpr hp_gt).le,
            Real.rpow_le_rpow (abs_nonneg _) hf_le (sub_pos.mpr hp_gt).le]
      rw [← ofReal_norm, Real.norm_eq_abs, ← ofReal_norm, Real.norm_eq_abs,
        show (2 : ℝ≥0) * ENNReal.ofReal |B x| = ENNReal.ofReal (2 * |B x|) by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; rfl]
      exact ENNReal.ofReal_le_ofReal htri
    · have hd0 : Tendsto (fun k ↦ d k x) atTop (𝓝 0) :=
        ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
      have hux : Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (f x)) :=
        tendsto_iff_dist_tendsto_zero.mpr <| ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          hd0).congr fun k ↦ by
            dsimp only [Function.comp_apply, d]
            rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), dist_eq_norm]
      exact ((continuous_phiP hp_gt).tendsto (f x)).comp hux
  simpa only [← phiPLp_eq_toLp hp hp_top] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun k x ↦ phiP p.toReal (u (φ k) x)) (fun k ↦ memLp_phiP hp hp_top (u (φ k)))
    (fun x ↦ phiP p.toReal (f x)) (memLp_phiP hp hp_top f)).mpr hconv

/-- Continuity of the nonlinear Nemytskii operator `phiPLp : Lp ℝ p μ → Lp ℝ p.conjExponent μ`
(`1 < p < ∞`). -/
theorem continuous_phiPLp {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ p.conjExponent)] : Continuous (phiPLp : Lp ℝ p μ → Lp ℝ p.conjExponent μ) :=
  SeqContinuous.continuous fun _ _ hu ↦ tendsto_of_subseq_tendsto fun _ hns ↦
    let ⟨φ, _, hφ⟩ := exists_subseq_tendsto_phiPLp hp hp_top (hu.comp hns); ⟨φ, hφ⟩

end NemytskiiPhiP

/-! ### 3. `C^1` and Strict Fréchet Differentiability of `‖·‖^p` and `‖· - q₀‖` on `L^p` -/

section LpNormDifferentiability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Continuous linear functional on `Lp ℝ p μ` representing the Fréchet derivative of
`f ↦ ‖f‖ ^ p.toReal` (`1 < p < ∞`), sending `h` to `p.toReal * ∫ x, phiP p.toReal (f x) * h x ∂μ`.
-/
def lpNormRpowDeriv (f : Lp ℝ p μ) : StrongDual ℝ (Lp ℝ p μ) := by
  classical
  exact if h : 1 < p ∧ p ≠ ∞ then
    let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
    p.toReal • (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.conjExponent p (phiPLp f)
  else 0

/-- Evaluation of `lpNormRpowDeriv f` on `h : Lp ℝ p μ` for `1 < p < ∞`. -/
@[simp, grind =]
theorem lpNormRpowDeriv_apply (hp : 1 < p) (hp_top : p ≠ ∞) (f h : Lp ℝ p μ) :
    lpNormRpowDeriv f h = p.toReal * ∫ x, phiP p.toReal (f x) * h x ∂μ := by
  classical
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  rw [lpNormRpowDeriv, dite_eq_left ⟨hp, hp_top⟩, smul_apply,
    ContinuousLinearMap.lpPairing_mul_eq_integral, smul_eq_mul]
  exact congrArg (p.toReal * ·)
    (integral_congr_ae ((phiPLp_ae hp hp_top f).mono fun x hx ↦ by dsimp only; rw [hx]))

/-- Diagonal evaluation `lpNormRpowDeriv f f = p.toReal * ‖f‖ ^ p.toReal` for `1 < p < ∞`. -/
theorem lpNormRpowDeriv_self (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    lpNormRpowDeriv f f = p.toReal * ‖f‖ ^ p.toReal := by
  rw [lpNormRpowDeriv_apply hp hp_top, integral_phiP_mul_self hp hp_top]

/-- Dual-norm Hölder bound `‖lpNormRpowDeriv f‖ ≤ p.toReal * ‖f‖ ^ (p.toReal - 1)` (`1 < p < ∞`). -/
theorem norm_lpNormRpowDeriv_le (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ‖lpNormRpowDeriv f‖ ≤ p.toReal * ‖f‖ ^ (p.toReal - 1) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [lpNormRpowDeriv_apply hp hp_top, Real.norm_eq_abs, abs_mul, abs_of_pos hp_pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
  rw [integral_congr_ae ((phiPLp_ae hp hp_top f).mono fun x hx ↦
    show phiP p.toReal (f x) * h x = phiPLp f x * h x by rw [hx]), ← norm_phiPLp hp hp_top f]
  exact abs_integral_mul_le (phiPLp f) h

/-- Exact dual-norm identity `‖lpNormRpowDeriv f‖ = p.toReal * ‖f‖ ^ (p.toReal - 1)`
(`1 < p < ∞`). -/
theorem norm_lpNormRpowDeriv (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    ‖lpNormRpowDeriv f‖ = p.toReal * ‖f‖ ^ (p.toReal - 1) := by
  refine le_antisymm (norm_lpNormRpowDeriv_le hp hp_top f) ?_
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [norm_zero, Real.zero_rpow (sub_pos.mpr hp_gt).ne', mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hle := (lpNormRpowDeriv f).le_opNorm f
    rw [lpNormRpowDeriv_self hp hp_top, Real.norm_of_nonneg (by positivity),
      show ‖f‖ ^ p.toReal = ‖f‖ ^ (p.toReal - 1) * ‖f‖ by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle hpos

/-- Identification `lpNormRpowDeriv f = p.toReal • Lp.toDual ℝ μ p.conjExponent p (phiPLp f)`
on `σ`-finite measure spaces (`1 < p < ∞`). -/
theorem lpNormRpowDeriv_eq_smul_toDual [SigmaFinite μ] (hp : 1 < p) (hp_top : p ≠ ∞)
    [Fact (1 ≤ p.conjExponent)] (f : Lp ℝ p μ) :
    lpNormRpowDeriv f = p.toReal • Lp.toDual ℝ μ p.conjExponent p (phiPLp f) := by
  ext h
  rw [lpNormRpowDeriv_apply hp hp_top, smul_apply, Lp.toDual_apply, smul_eq_mul]
  exact congrArg (p.toReal * ·)
    (integral_congr_ae ((phiPLp_ae hp hp_top f).mono fun x hx ↦ by dsimp only; rw [hx]))

/-- Continuity of `lpNormRpowDeriv : Lp ℝ p μ → StrongDual ℝ (Lp ℝ p μ)` for `1 < p < ∞`. -/
theorem continuous_lpNormRpowDeriv (hp : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (lpNormRpowDeriv (p := p) (μ := μ)) := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have heq : (lpNormRpowDeriv (p := p) (μ := μ)) =
      fun f ↦ p.toReal • (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.conjExponent p (phiPLp f) := by
    ext f h; classical rw [lpNormRpowDeriv, dite_eq_left ⟨hp, hp_top⟩]
  rw [heq]
  exact (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.conjExponent p).continuous.const_smul
    p.toReal).comp (continuous_phiPLp hp hp_top)

/-- Directional derivative of `t ↦ ‖f + t • h‖ ^ p.toReal` at `t = 0` (`1 < p < ∞`). -/
theorem hasDerivAt_norm_rpow_Lp_zero (hp : 1 < p) (hp_top : p ≠ ∞) (f h : Lp ℝ p μ) :
    HasDerivAt (fun t : ℝ ↦ ‖f + t • h‖ ^ p.toReal) (lpNormRpowDeriv f h) 0 := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  let F : ℝ → α → ℝ := fun t x ↦ |f x + t * h x| ^ p.toReal
  let F' : ℝ → α → ℝ := fun t x ↦ p.toReal * (phiP p.toReal (f x + t * h x) * h x)
  let bound : α → ℝ := fun x ↦ p.toReal * (phiP p.toReal (|f x| + |h x|) * |h x|)
  have hline : (fun t : ℝ ↦ ‖f + t • h‖ ^ p.toReal) = fun t : ℝ ↦ ∫ x, F t x ∂μ := funext fun t ↦ by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + t • h)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f (t • h), Lp.coeFn_smul t h] with x hadd hsmul
    dsimp only [F]; rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable f).add ((Lp.aestronglyMeasurable h).const_smul t))
  have hF_int : Integrable (F 0) μ := by
    simpa [F, Real.norm_eq_abs] using (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    simpa [F'] using ((integrable_phiP_mul hp hp_top f h).const_mul p.toReal).aestronglyMeasurable
  have hbound_int : Integrable bound μ :=
    ((memLp_phiP_of_holderConjugate (q := p.conjExponent) hp hp_top
      ((Lp.memLp f).abs.add (Lp.memLp h).abs)).integrable_mul (Lp.memLp h).abs).const_mul p.toReal
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ f x + s * h x) (h x) t := by
        simpa using ((hasDerivAt_id t).mul_const (h x)).const_add (f x)
      refine (hasDerivAt_comp_abs_rpow_of_one_lt hpath hp_gt).congr_deriv ?_
      dsimp only [F']; rw [phiP_def]; ring
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x :=
    Eventually.of_forall fun x t ht ↦ by
      have hth : |t * h x| ≤ |h x| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (mem_ball_zero_iff.mp ht).le
      have htri : |f x + t * h x| ≤ |f x| + |h x| := by linarith [abs_add_le (f x) (t * h x)]
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp_pos, abs_mul, abs_phiP hp_gt,
        phiP_of_nonneg hp_gt (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) htri (sub_pos.mpr hp_gt).le) (abs_nonneg _)) hp_pos.le
  rw [hline, lpNormRpowDeriv_apply hp hp_top, ← integral_const_mul]
  simpa only [F', zero_mul, add_zero] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

/-- Directional derivative of `t ↦ ‖f + t • h‖ ^ p.toReal` at any `t₀ : ℝ` (`1 < p < ∞`). -/
theorem hasDerivAt_norm_rpow_Lp_line (hp : 1 < p) (hp_top : p ≠ ∞)
    (f h : Lp ℝ p μ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖f + t • h‖ ^ p.toReal) (lpNormRpowDeriv (f + t₀ • h) h) t₀ := by
  have h0 : HasDerivAt (fun s : ℝ ↦ ‖(f + t₀ • h) + s • h‖ ^ p.toReal)
      (lpNormRpowDeriv (f + t₀ • h) h) (t₀ - t₀) := by
    rw [sub_self]; exact hasDerivAt_norm_rpow_Lp_zero hp hp_top (f + t₀ • h) h
  have hshift : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).sub_const t₀
  refine ((h0.comp (h := fun t : ℝ ↦ t - t₀) t₀ hshift).congr_deriv
    (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]; congr 2; rw [sub_smul]; abel

/-- Fréchet derivative of `f ↦ ‖f‖ ^ p.toReal` on `Lp ℝ p μ` for `1 < p < ∞`. -/
theorem hasFDerivAt_norm_rpow_Lp (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    HasFDerivAt (fun g : Lp ℝ p μ ↦ ‖g‖ ^ p.toReal) (lpNormRpowDeriv f) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_lpNormRpowDeriv (α := α) (μ := μ) (p := p) hp hp_top).continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ p μ) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  · let γ : ℝ → ℝ := fun t ↦ ‖f + t • h‖ ^ p.toReal - t * lpNormRpowDeriv f h
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt γ ((lpNormRpowDeriv (f + t • h) - lpNormRpowDeriv f) h) t := fun t _ ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ s * lpNormRpowDeriv f h) (lpNormRpowDeriv f h) t := by
        simpa using (hasDerivAt_id t).mul_const (lpNormRpowDeriv f h)
      exact ((hasDerivAt_norm_rpow_Lp_line hp hp_top f h t).sub h2).congr_deriv rfl
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope γ _ zero_lt_one
      (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ hγ_deriv t (Ioo_subset_Icc_self ht)
    have hdiff : γ 1 - γ 0 = (lpNormRpowDeriv (f + θ • h) - lpNormRpowDeriv f) h := by
      simpa [sub_zero, div_one] using hslope.symm
    have hγ10 : γ 1 - γ 0 = ‖f + h‖ ^ p.toReal - ‖f‖ ^ p.toReal - lpNormRpowDeriv f h := by
      dsimp only [γ]; rw [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]; ring
    have hdist : dist (f + θ • h) f < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg h) hθ.2.le).trans_lt hh
    have hop : ‖lpNormRpowDeriv (f + θ • h) - lpNormRpowDeriv f‖ ≤ ε :=
      (dist_eq_norm (lpNormRpowDeriv (f + θ • h)) (lpNormRpowDeriv f) ▸ hball hdist).le
    rw [← hγ10, hdiff]
    exact ((lpNormRpowDeriv (f + θ • h) - lpNormRpowDeriv f).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg h))

/-- Explicit `fderiv` formula for `f ↦ ‖f‖ ^ p.toReal` on `Lp ℝ p μ` (`1 < p < ∞`). -/
theorem fderiv_norm_rpow_Lp (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    fderiv ℝ (fun g : Lp ℝ p μ ↦ ‖g‖ ^ p.toReal) f = lpNormRpowDeriv f :=
  (hasFDerivAt_norm_rpow_Lp hp hp_top f).fderiv

/-- Continuous Fréchet differentiability (`C^1`) of `f ↦ ‖f‖ ^ p.toReal` on `Lp ℝ p μ`
(`1 < p < ∞`). -/
theorem contDiff_one_norm_rpow_Lp (hp : 1 < p) (hp_top : p ≠ ∞) :
    ContDiff ℝ 1 (fun f : Lp ℝ p μ ↦ ‖f‖ ^ p.toReal) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun f ↦ (hasFDerivAt_norm_rpow_Lp hp hp_top f).differentiableAt, ?_⟩
  rw [funext (fderiv_norm_rpow_Lp hp hp_top)]; exact continuous_lpNormRpowDeriv hp hp_top

/-- Strict Fréchet derivative of `f ↦ ‖f‖ ^ p.toReal` on `Lp ℝ p μ` (`1 < p < ∞`). -/
theorem hasStrictFDerivAt_norm_rpow_Lp (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    HasStrictFDerivAt (fun g : Lp ℝ p μ ↦ ‖g‖ ^ p.toReal) (lpNormRpowDeriv f) f :=
  (contDiff_one_norm_rpow_Lp hp hp_top).contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_norm_rpow_Lp hp hp_top f) one_ne_zero

/-- Strict Fréchet derivative of `z ↦ ‖z - q₀‖` on `Lp ℝ p μ` at `q ≠ q₀` (`1 < p < ∞`). -/
theorem hasStrictFDerivAt_norm_sub_Lp (hp : 1 < p) (hp_top : p ≠ ∞) {q q₀ : Lp ℝ p μ}
    (hq : q ≠ q₀) :
    HasStrictFDerivAt (fun z : Lp ℝ p μ ↦ ‖z - q₀‖)
      ((‖q - q₀‖ ^ (1 - p.toReal)) • (p.toReal⁻¹ • lpNormRpowDeriv (q - q₀))) q := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have hnorm_pos : 0 < ‖q - q₀‖ := norm_sub_pos_iff.mpr hq
  have hx₀_pos : 0 < ‖q - q₀‖ ^ p.toReal := Real.rpow_pos_of_pos hnorm_pos p.toReal
  have houter : HasStrictDerivAt (fun s : ℝ ↦ s ^ p.toReal⁻¹)
      (‖q - q₀‖ ^ (1 - p.toReal) * p.toReal⁻¹) (‖q - q₀‖ ^ p.toReal) := by
    refine (Real.hasStrictDerivAt_rpow_const (Or.inl hx₀_pos.ne')).congr_deriv ?_
    rw [← Real.rpow_mul hnorm_pos.le, mul_sub, mul_inv_cancel₀ hr_pos.ne', mul_one, mul_comm]
  have hinner : HasStrictFDerivAt (fun z : Lp ℝ p μ ↦ ‖z - q₀‖ ^ p.toReal)
      (lpNormRpowDeriv (q - q₀)) q :=
    ((hasStrictFDerivAt_norm_rpow_Lp hp hp_top (q - q₀)).comp q
      ((hasStrictFDerivAt_id q).sub_const q₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
  have hcomp := houter.comp_hasStrictFDerivAt q hinner
  have hfn : (fun s : ℝ ↦ s ^ p.toReal⁻¹) ∘ (fun z : Lp ℝ p μ ↦ ‖z - q₀‖ ^ p.toReal) =
      fun z : Lp ℝ p μ ↦ ‖z - q₀‖ := funext fun z ↦
    Real.rpow_rpow_inv (norm_nonneg (z - q₀)) hr_pos.ne'
  rwa [hfn, mul_smul] at hcomp

/-- Standard Fréchet derivative of `z ↦ ‖z - q₀‖` on `Lp ℝ p μ` at `q ≠ q₀` (`1 < p < ∞`). -/
theorem hasFDerivAt_norm_sub_Lp (hp : 1 < p) (hp_top : p ≠ ∞) {q q₀ : Lp ℝ p μ} (hq : q ≠ q₀) :
    HasFDerivAt (fun z : Lp ℝ p μ ↦ ‖z - q₀‖)
      ((‖q - q₀‖ ^ (1 - p.toReal)) • (p.toReal⁻¹ • lpNormRpowDeriv (q - q₀))) q :=
  (hasStrictFDerivAt_norm_sub_Lp hp hp_top hq).hasFDerivAt

/-- Local `C^1` regularity of `z ↦ ‖z - q₀‖` at any `q ≠ q₀` (`1 < p < ∞`). -/
theorem contDiffAt_one_norm_sub_Lp (hp : 1 < p) (hp_top : p ≠ ∞) {q q₀ : Lp ℝ p μ}
    (hq : q ≠ q₀) : ContDiffAt ℝ 1 (fun z : Lp ℝ p μ ↦ ‖z - q₀‖) q := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have hx₀_pos : 0 < ‖q - q₀‖ ^ p.toReal :=
    Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hq) p.toReal
  have hfn : (fun z : Lp ℝ p μ ↦ ‖z - q₀‖) =
      (fun s : ℝ ↦ s ^ p.toReal⁻¹) ∘ (fun z : Lp ℝ p μ ↦ ‖z - q₀‖ ^ p.toReal) :=
    funext fun z ↦ (Real.rpow_rpow_inv (norm_nonneg (z - q₀)) hr_pos.ne').symm
  rw [hfn]
  exact (Real.contDiffAt_rpow_const_of_ne hx₀_pos.ne').comp q
    (((contDiff_one_norm_rpow_Lp hp hp_top).comp (contDiff_id.sub contDiff_const)).contDiffAt)

/-- Explicit integral formula for the Fréchet derivative of `z ↦ ‖z - q₀‖` at `q ≠ q₀` evaluated
in direction `h`: `‖q - q₀‖ ^ (1 - p.toReal) * ∫ x, phiP p.toReal ((q - q₀) x) * h x ∂μ`. -/
theorem norm_sub_Lp_deriv_apply (hp : 1 < p) (hp_top : p ≠ ∞) (q q₀ h : Lp ℝ p μ) :
    (((‖q - q₀‖ ^ (1 - p.toReal)) • (p.toReal⁻¹ • lpNormRpowDeriv (q - q₀))) h) =
      ‖q - q₀‖ ^ (1 - p.toReal) * ∫ x, phiP p.toReal ((q - q₀) x) * h x ∂μ := by
  have hr0 : p.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top).ne'
  rw [smul_apply, smul_apply, lpNormRpowDeriv_apply hp hp_top, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hr0]

end LpNormDifferentiability

/-! ### 4. Radon--Riesz Theorem and Reflexive Variational Existence in `L^p` -/

section RadonRieszAndDirectMethod

/-- **Radon--Riesz theorem** in uniformly convex real normed spaces: if `u_k ⇀ x` weakly and
`‖u_k‖ → ‖x‖`, then `u_k → x` strongly in norm. -/
theorem tendsto_of_tendsto_weakSpace_of_tendsto_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] {u : ℕ → E} {x : E}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖x‖)) :
    Tendsto u atTop (𝓝 x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (norm_zero (E := E) ▸ hnorm)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set w : E := ‖x‖⁻¹ • x
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    let v : ℕ → E := fun k ↦ ‖u k‖⁻¹ • u k
    have hev_pos : ∀ᶠ k in atTop, 0 < ‖u k‖ := hnorm.eventually (Ioi_mem_nhds hx_pos)
    have hev_vnorm : ∀ᶠ k in atTop, ‖v k‖ = 1 := hev_pos.mono fun k hk ↦ by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne']
    obtain ⟨ℓ, hℓ_norm, hℓw⟩ := exists_dual_vector ℝ w (by rw [hw_norm]; exact one_ne_zero)
    rw [hw_norm, RCLike.ofReal_one] at hℓw
    have hℓ_u : Tendsto (fun k ↦ ℓ (u k)) atTop (𝓝 (ℓ x)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak ℓ
    have hxw : ‖x‖ • w = x := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hℓx : ℓ x = ‖x‖ :=
      (congrArg ℓ hxw.symm).trans (by rw [map_smul, hℓw, smul_eq_mul, mul_one])
    have hℓ_v : Tendsto (fun k ↦ ℓ (v k)) atTop (𝓝 1) := by
      have hprod := (hnorm.inv₀ hx_pos.ne').mul hℓ_u
      rw [hℓx, inv_mul_cancel₀ hx_pos.ne'] at hprod
      simpa only [v, map_smul, smul_eq_mul] using hprod
    have hsum_norm : Tendsto (fun k ↦ ‖w + v k‖) atTop (𝓝 2) := by
      have hlow : Tendsto (fun k ↦ ℓ (w + v k)) atTop (𝓝 (1 + 1)) := by
        simpa only [map_add, hℓw] using (tendsto_const_nhds (x := (1 : ℝ))).add hℓ_v
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at hlow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
        (Eventually.of_forall fun k ↦ (le_abs_self _).trans
          (Real.norm_eq_abs _ ▸ (ℓ.le_opNorm (w + v k)).trans (by rw [hℓ_norm, one_mul])))
        (hev_vnorm.mono fun k hk ↦ (norm_add_le w (v k)).trans_eq (by rw [hw_norm, hk]; norm_num))
    have hv_tendsto : Tendsto v atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, hconv⟩ := exists_forall_sphere_dist_add_le_two_sub E hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hev_vnorm.and (hsum_norm.eventually (Ioi_mem_nhds (sub_lt_self 2 hδ))))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      by_contra! hge; exact (hN k hk).2.not_ge (hconv hw_norm (hN k hk).1 hge)
    exact (hxw ▸ hnorm.smul hv_tendsto).congr' (hev_pos.mono fun k hk ↦ by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul])

/-- **Radon--Riesz theorem in `Lp ℝ p μ`** (`1 < p < ∞`): weak convergence in `Lp ℝ p μ` together
with convergence of `L^p` norms implies strong convergence in `Lp ℝ p μ`. -/
theorem tendsto_Lp_of_tendsto_weakSpace_of_tendsto_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → Lp ℝ p μ} {x : Lp ℝ p μ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x)))
    (hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖x‖)) : Tendsto u atTop (𝓝 x) := by
  have : UniformConvexSpace (Lp ℝ p μ) := MeasureTheory.Lp.uniformConvexSpace hp hp_top
  exact tendsto_of_tendsto_weakSpace_of_tendsto_norm hweak hnorm

/-- **Direct-method existence of minimum-norm potentials in `Lp ℝ p μ`** (`1 < p < ∞`): on any
nonempty sequentially weakly closed `S ⊆ Lp ℝ p μ`, `q ↦ ‖q - q₀‖` attains its minimum on `S`. -/
theorem exists_isMinOn_norm_sub_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (q₀ : Lp ℝ p μ)
    {S : Set (Lp ℝ p μ)} (hS_ne : S.Nonempty) (hS_closed : TauCeti.IsWeakSeqClosed S) :
    ∃ q_hat ∈ S, IsMinOn (fun q ↦ ‖q - q₀‖) S q_hat := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top
  let φ : Lp ℝ p μ → EReal := fun q ↦ (‖q - q₀‖ : EReal)
  have hconv : ConvexOn ℝ univ (fun q : Lp ℝ p μ ↦ ‖q - q₀‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsplit : a • x + b • y - q₀ = a • (x - q₀) + b • (y - q₀) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    dsimp only; rw [hsplit]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)
  have hlsc : TauCeti.IsWeakSeqLowerSemicontinuousOn φ S :=
    (hconv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (((continuous_id.sub continuous_const).norm).lowerSemicontinuous.lowerSemicontinuousOn
        univ)).mono (subset_univ S)
  have hcoerc : TauCeti.IsNormCoerciveOn φ S := by
    rw [TauCeti.isNormCoerciveOn_iff]; intro t
    refine (Metric.isBounded_closedBall (x := q₀) (r := t)).subset fun q hq ↦ ?_
    rw [mem_closedBall, dist_eq_norm]; exact EReal.coe_le_coe_iff.mp hq.2
  obtain ⟨q_hat, hq_mem, hmin, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hrefl hS_ne hS_closed hlsc (Or.inr hcoerc)
  exact ⟨q_hat, hq_mem, fun q hq ↦ EReal.coe_le_coe_iff.mp (hmin hq)⟩

end RadonRieszAndDirectMethod

/-! ### 5. Sharp Hölder Extremal Uniqueness (`dualExtremal`) -/

section HolderExtremal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- Unit-pairing Hölder extremal `\Theta ∈ Lp ℝ p μ` associated to `G : Lp ℝ p.conjExponent μ`
(`1 < p < ∞`), given by `(‖G‖ ^ (-p.conjExponent.toReal)) • \Phi_{p^\dagger}(G)`. -/
def dualExtremal (G : Lp ℝ p.conjExponent μ) : Lp ℝ p μ := by
  classical
  exact if h : 1 < p ∧ p ≠ ∞ then
    (‖G‖ ^ (-p.conjExponent.toReal)) •
      (memLp_phiP_conj h.1 h.2 G).toLp (fun x ↦ phiP p.conjExponent.toReal (G x))
  else 0

/-- Definitional formula for `dualExtremal` when `1 < p < ∞`. -/
theorem dualExtremal_eq (hp : 1 < p) (hp_top : p ≠ ∞) (G : Lp ℝ p.conjExponent μ) :
    dualExtremal G = (‖G‖ ^ (-p.conjExponent.toReal)) •
      (memLp_phiP_conj hp hp_top G).toLp (fun x ↦ phiP p.conjExponent.toReal (G x)) := by
  classical rw [dualExtremal, dite_eq_left ⟨hp, hp_top⟩]

/-- Almost-everywhere `phiP` formula for `dualExtremal G` (`1 < p < ∞`). -/
theorem dualExtremal_ae_phiP (hp : 1 < p) (hp_top : p ≠ ∞)
    (G : Lp ℝ p.conjExponent μ) :
    (dualExtremal G : α → ℝ) =ᵐ[μ]
      fun x ↦ ‖G‖ ^ (-p.conjExponent.toReal) * phiP p.conjExponent.toReal (G x) := by
  rw [dualExtremal_eq hp hp_top G]
  filter_upwards [Lp.coeFn_smul (‖G‖ ^ (-p.conjExponent.toReal))
    ((memLp_phiP_conj hp hp_top G).toLp _), (memLp_phiP_conj hp hp_top G).coeFn_toLp]
    with x hsmul htoLp
  rw [hsmul, Pi.smul_apply, smul_eq_mul, htoLp]

/-- Almost-everywhere agreement of `dualExtremal G` with
`(‖G‖ ^ (-p.conjExponent.toReal)) • phiPLp G` (`1 < p < ∞`). -/
theorem dualExtremal_ae_smul_phiPLp (hp : 1 < p) (hp_top : p ≠ ∞)
    (G : Lp ℝ p.conjExponent μ) :
    (dualExtremal G : α → ℝ) =ᵐ[μ] fun x ↦ ‖G‖ ^ (-p.conjExponent.toReal) * phiPLp G x := by
  filter_upwards [dualExtremal_ae_phiP hp hp_top G,
    phiPLp_ae (one_lt_ennreal_conjExponent hp.le hp_top) (ennreal_conjExponent_ne_top hp) G]
    with x hx hphi
  rw [hx, hphi]

/-- Almost-everywhere sign-power representation of `dualExtremal G`:
`dualExtremal G =ᵐ[μ] fun x ↦ Real.sign (G x) * |G x| ^ (conjugateExp p.toReal - 1) / ‖G‖ ^ p†`. -/
theorem dualExtremal_ae [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {G : Lp ℝ p.conjExponent μ} (hG : G ≠ 0) :
    (dualExtremal G : α → ℝ) =ᵐ[μ] fun x ↦
      Real.sign (G x) * |G x| ^ (conjugateExp p.toReal - 1) / ‖G‖ ^ conjugateExp p.toReal := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hGpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  filter_upwards [dualExtremal_ae_phiP hp hp_top G] with x hx
  rw [hx, toReal_conjExponent_eq_conjugateExp hp hp_top,
    phiP_eq_sign_mul (one_lt_conjugateExp hp_gt) (G x), Real.rpow_neg hGpos.le, inv_mul_eq_div]

/-- Unit-pairing normalization `∫ x, G x * dualExtremal G x ∂μ = 1` for `G ≠ 0` (`1 < p < ∞`). -/
@[simp] theorem integral_mul_dualExtremal [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {G : Lp ℝ p.conjExponent μ} (hG : G ≠ 0) : ∫ x, G x * dualExtremal G x ∂μ = 1 := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hGpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have hq1 : 1 < p.conjExponent := one_lt_ennreal_conjExponent hp.le hp_top
  have hq_top : p.conjExponent ≠ ∞ := ennreal_conjExponent_ne_top hp
  have hq_gt : 1 < p.conjExponent.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  have hcongr : (fun x ↦ G x * dualExtremal G x) =ᵐ[μ]
      fun x ↦ ‖G‖ ^ (-p.conjExponent.toReal) * ‖G x‖ ^ p.conjExponent.toReal :=
    (dualExtremal_ae_phiP hp hp_top G).mono fun x hx ↦ by
      calc G x * dualExtremal G x
          = ‖G‖ ^ (-p.conjExponent.toReal) * (phiP p.conjExponent.toReal (G x) * G x) := by
              rw [hx]; ring
        _ = ‖G‖ ^ (-p.conjExponent.toReal) * ‖G x‖ ^ p.conjExponent.toReal := by
            rw [phiP_mul_self hq_gt, Real.norm_eq_abs]
  rw [integral_congr_ae hcongr, integral_const_mul,
    Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hq1).ne' hq_top G,
    ← Real.rpow_add hGpos, neg_add_cancel, Real.rpow_zero]

/-- Exact reciprocal norm `‖dualExtremal G‖ = ‖G‖⁻¹` for `G ≠ 0` (`1 < p < ∞`). -/
@[simp, grind =] theorem norm_dualExtremal [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {G : Lp ℝ p.conjExponent μ} (hG : G ≠ 0) : ‖dualExtremal G‖ = ‖G‖⁻¹ := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hGpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have hq1 : 1 < p.conjExponent := one_lt_ennreal_conjExponent hp.le hp_top
  have hq_top : p.conjExponent ≠ ∞ := ennreal_conjExponent_ne_top hp
  have hnorm_toLp : ‖(memLp_phiP_conj hp hp_top G).toLp
      (fun x ↦ phiP p.conjExponent.toReal (G x))‖ = ‖G‖ ^ (p.conjExponent.toReal - 1) := by
    rw [Lp.norm_toLp, ← norm_phiPLp hq1 hq_top G, phiPLp_eq_toLp hq1 hq_top G,
      Lp.norm_toLp, ennreal_conjExponent_involutive hp.le]
  rw [dualExtremal_eq hp hp_top G, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hGpos.le _),
    hnorm_toLp, ← Real.rpow_add hGpos,
    show -p.conjExponent.toReal + (p.conjExponent.toReal - 1) = -1 by ring, Real.rpow_neg_one]

/-- **Sharp Hölder extremal uniqueness** (`1 < p < ∞`): for `G ≠ 0` in `Lp ℝ p.conjExponent μ`,
`dualExtremal G` is the unique `h : Lp ℝ p μ` with `∫ x, G x * h x ∂μ = 1` and `‖h‖ ≤ ‖G‖⁻¹`. -/
theorem eq_dualExtremal_of_integral_eq_one_and_norm_le [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {G : Lp ℝ p.conjExponent μ} (hG : G ≠ 0)
    {h : Lp ℝ p μ} (hint : ∫ x, G x * h x ∂μ = 1) (hnorm : ‖h‖ ≤ ‖G‖⁻¹) :
    h = dualExtremal G := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have : StrictConvexSpace ℝ (Lp ℝ p μ) := MeasureTheory.Lp.strictConvexSpace hp hp_top
  have hGpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
  by_contra hne
  set m : Lp ℝ p μ := (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • dualExtremal G
  have hm_lt : ‖m‖ < ‖G‖⁻¹ := norm_combo_lt_of_ne hnorm (norm_dualExtremal hp hp_top hG).le hne
    one_half_pos one_half_pos (add_halves 1)
  have hint_h : Integrable (fun x ↦ G x * h x) μ := (Lp.memLp G).integrable_mul (Lp.memLp h)
  have hint_Θ : Integrable (fun x ↦ G x * dualExtremal G x) μ :=
    (Lp.memLp G).integrable_mul (Lp.memLp (dualExtremal G))
  have hm_int : ∫ x, G x * m x ∂μ = 1 := by
    have hae : (fun x ↦ G x * m x) =ᵐ[μ]
        fun x ↦ (1 / 2 : ℝ) * (G x * h x) + (1 / 2 : ℝ) * (G x * dualExtremal G x) := by
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • dualExtremal G),
        Lp.coeFn_smul (1 / 2 : ℝ) h, Lp.coeFn_smul (1 / 2 : ℝ) (dualExtremal G)]
        with x hadd hs1 hs2
      dsimp only [m]
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [integral_congr_ae hae, integral_add (hint_h.const_mul _) (hint_Θ.const_mul _),
      integral_const_mul, integral_const_mul, hint, integral_mul_dualExtremal hp hp_top hG]
    norm_num
  have hholder : (1 : ℝ) ≤ ‖G‖ * ‖m‖ := by simpa [hm_int] using abs_integral_mul_le G m
  exact hholder.not_gt ((mul_lt_mul_of_pos_left hm_lt hGpos).trans_eq (mul_inv_cancel₀ hGpos.ne'))

end HolderExtremal

/-! ### 6. Intended-Domain Non-Vacuity Witness on `L^p_w(0, R)` -/

/-- Intended-domain non-vacuity witness on the infinite-dimensional space `L^3_w(0, 1)` (`n = 3`,
`R = 1`, `p = 3`, `p† = 3 / 2`): a nonzero `G ∈ L^{3/2}_w(0, 1)` whose extremal `dualExtremal G`
achieves unit pairing and reciprocal norm, uniquely solves the linearized problem, and lies in the
strict-differentiability locus of `q ↦ ‖q‖_{3,w}`. -/
theorem exists_radialLp_dualExtremal_witness :
    let μ := radialMeasure 3 1
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ G : Lp ℝ (3 : ℝ≥0∞).conjExponent μ,
      G ≠ 0 ∧ ∫ r, G r * dualExtremal G r ∂μ = 1 ∧ ‖dualExtremal G‖ = ‖G‖⁻¹ ∧
      (∀ h : Lp ℝ 3 μ, ∫ r, G r * h r ∂μ = 1 → ‖h‖ ≤ ‖G‖⁻¹ → h = dualExtremal G) ∧
      HasStrictFDerivAt (fun z : Lp ℝ 3 μ ↦ ‖z - 0‖)
        ((‖dualExtremal G - 0‖ ^ (1 - (3 : ℝ≥0∞).toReal)) •
          ((3 : ℝ≥0∞).toReal⁻¹ • lpNormRpowDeriv (dualExtremal G - 0))) (dualExtremal G) := by
  let μ := radialMeasure 3 1
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (1 : ℝ≥0∞) < 3 := by norm_num
  have hp_top : (3 : ℝ≥0∞) ≠ ∞ := by norm_num
  let _ : Fact (1 ≤ (3 : ℝ≥0∞).conjExponent) :=
    ⟨ENNReal.HolderConjugate.one_le (3 : ℝ≥0∞).conjExponent 3⟩
  have _ : NeZero μ := neZero_radialMeasure (n := 3) zero_lt_one
  let G : Lp ℝ (3 : ℝ≥0∞).conjExponent μ :=
    indicatorConstLp (3 : ℝ≥0∞).conjExponent MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)
  have hG : G ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0
    rw [norm_indicatorConstLp (ENNReal.HolderConjugate.ne_zero (3 : ℝ≥0∞).conjExponent 3)
      (ennreal_conjExponent_ne_top hp), norm_one, one_mul, norm_zero] at hn
    exact (Real.rpow_pos_of_pos (measureReal_univ_pos (μ := μ)) _).ne' hn
  have hΘ_ne : dualExtremal G ≠ 0 := fun h0 ↦ hG <| by
    have hn := congrArg norm h0
    rwa [norm_dualExtremal hp hp_top hG, norm_zero, inv_eq_zero, norm_eq_zero] at hn
  exact ⟨G, hG, integral_mul_dualExtremal hp hp_top hG, norm_dualExtremal hp hp_top hG,
    fun h hi hn ↦ eq_dualExtremal_of_integral_eq_one_and_norm_le hp hp_top hG hi hn,
    hasStrictFDerivAt_norm_sub_Lp hp hp_top hΘ_ne⟩

end Papers.arxiv_2609_16481

end
