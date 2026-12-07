module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2609_25457.LatticeWindow

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Asymptotic Constants, Euler Products, and One-Dimensional Gap Densities

Formalizes the unit-ball volume $v_{d,q}$, real zeta values $\zeta(s)$ and Euler product for
$\zeta(s)^{-1}$, the asymptotic constants and profiles $K^0_{d,r,q}(R)$, $\Phi_s$, $I_s$, $b_s$,
$\beta_s$, $\Psi_s$, $\mathcal{R}(x)$, $a_{d,r,q}$, $\Upsilon_{d,r,q}$, $\Lambda_{d,r,q}$,
$\widehat{\Upsilon}_r$, $\widehat{\Lambda}_r$, and the 1D gap and run sets and densities
$D_r^{\ge}(g)$, $D_r(g)$, $\Delta_k^{(r)}$ from Section 1 and Appendix B of Francesco Cellarosi,
*Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Constants & Euler product**: `unitBallVol`, `zetaReal`, `zetaReal_two`, `one_lt_zetaReal`,
  `zetaReal_lt_two`, `hasProd_inv_zetaReal`, `tprod_inv_zetaReal`, `K0Const`, `Phi`, `Iconst`,
  `bconst`, `betaconst`, `Psi`, `errScale`, `aConst`, `UpsilonConst`, `LambdaConst`,
  `upsilonHat`, `lambdaHat`, `UpsilonConst_eq_beta_sub`, `LambdaConst_eq_r_mul`,
  `upsilonHat_eq_UpsilonConst_add`, `lambdaHat_eq_LambdaConst_add`.
- **1D gap & run densities**: `gapAtLeastSet`, `gapExactSet`, `runSet`, `gapAtLeastDensity`,
  `gapExactDensity`, `runDensity`, `gapExactSet_eq_sdiff`, `runSet_eq_union_gapAtLeastSet`,
  `disjoint_gapAtLeastSet_image_runSet`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{def:K^0}`–`\label{eq:volumes}`: `K0Const`, `Phi`, `Iconst`, `bconst`, `betaconst`, `Psi`,
  `errScale`, `unitBallVol`.
- `\label{eq:a-constant}`–`\label{eq:Lambda-constant}`: `aConst`, `UpsilonConst`, `LambdaConst`,
  `UpsilonConst_eq_beta_sub`, `LambdaConst_eq_r_mul`.
- `\label{eq:at-least-gap-density}`–`\label{eq:at-least-gap-Lambda}`: `gapAtLeastSet`,
  `gapExactSet`, `gapAtLeastDensity`, `gapExactDensity`, `upsilonHat`, `lambdaHat`,
  `upsilonHat_eq_UpsilonConst_add`, `lambdaHat_eq_LambdaConst_add`.
- `\label{eq:jiang-run-density-definition}`: `runSet`, `runDensity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped ENNReal Topology

/-! ### Constants and Riemann zeta values -/

section Constants

/-- The volume $v_{d,q}$ of the $d$-dimensional unit $\ell_q$-ball. -/
noncomputable def unitBallVol (d : ℕ) (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then (2 : ℝ) ^ d
  else (2 * Real.Gamma (1 + 1 / q.toReal)) ^ d / Real.Gamma (1 + (d : ℝ) / q.toReal)

theorem unitBallVol_def (d : ℕ) (q : ℝ≥0∞) : unitBallVol d q = if q = ⊤ then (2 : ℝ) ^ d
    else (2 * Real.Gamma (1 + 1 / q.toReal)) ^ d / Real.Gamma (1 + (d : ℝ) / q.toReal) := rfl

@[simp] theorem unitBallVol_top (d : ℕ) : unitBallVol d ⊤ = (2 : ℝ) ^ d := by simp [unitBallVol]

theorem unitBallVol_of_ne_top (d : ℕ) {q : ℝ≥0∞} (hq : q ≠ ⊤) : unitBallVol d q =
    (2 * Real.Gamma (1 + 1 / q.toReal)) ^ d / Real.Gamma (1 + (d : ℝ) / q.toReal) := by
  simp [unitBallVol, hq]

theorem unitBallVol_pos (d : ℕ) (q : ℝ≥0∞) : 0 < unitBallVol d q := by
  rcases eq_or_ne q ⊤ with rfl | hq
  · rw [unitBallVol_top]; positivity
  · rw [unitBallVol_of_ne_top d hq]
    exact div_pos (pow_pos (mul_pos two_pos (Real.Gamma_pos_of_pos (by positivity))) d)
      (Real.Gamma_pos_of_pos (by positivity))

@[simp]
theorem unitBallVol_one_dim (q : ℝ≥0∞) : unitBallVol 1 q = 2 := by
  rcases eq_or_ne q ⊤ with rfl | hq
  · simp
  · rw [unitBallVol_of_ne_top 1 hq]
    have hpos : 0 < Real.Gamma (1 + 1 / q.toReal) := Real.Gamma_pos_of_pos (by positivity)
    simp only [Nat.cast_one, pow_one]; field_simp [hpos.ne']

theorem unitBallVol_one (d : ℕ) : unitBallVol d 1 = (2 : ℝ) ^ d / (Nat.factorial d : ℝ) := by
  rw [unitBallVol_of_ne_top d ENNReal.one_ne_top, ENNReal.toReal_one, div_one, div_one,
    show (1 + 1 : ℝ) = 2 from by norm_num, Real.Gamma_two, mul_one,
    show (1 + (d : ℝ) : ℝ) = (d : ℝ) + 1 from add_comm _ _, Real.Gamma_nat_eq_factorial]

theorem unitBallVol_two_two : unitBallVol 2 2 = Real.pi := by
  rw [unitBallVol_of_ne_top 2 (by norm_num), ENNReal.toReal_ofNat]
  have h1 : (1 + 1 / (2 : ℝ) : ℝ) = 1 / 2 + 1 := by ring
  have h2 : (1 + ((2 : ℕ) : ℝ) / 2 : ℝ) = 2 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, h2, Real.Gamma_two, div_one]
  calc (2 * (1 / 2 * √Real.pi)) ^ 2 = (√Real.pi) ^ 2 := by ring
    _ = Real.pi := Real.sq_sqrt Real.pi_pos.le

/-- The real part $\zeta(s) = \mathrm{Re}\,\zeta(s)$ of the Riemann zeta function. -/
noncomputable def zetaReal (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

theorem zetaReal_def (s : ℝ) : zetaReal s = (riemannZeta (s : ℂ)).re := rfl

/-- Exact value $\zeta(2) = \pi^2 / 6$. -/
@[simp]
theorem zetaReal_two : zetaReal 2 = Real.pi ^ 2 / 6 := by
  rw [zetaReal, show ((2 : ℝ) : ℂ) = 2 by norm_num, riemannZeta_two]
  rw [show ((Real.pi : ℂ) ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Strict positivity $\zeta(s) > 1$ for real $s > 1$. -/
theorem one_lt_zetaReal {s : ℝ} (hs : 1 < s) : 1 < zetaReal s := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hle : ∑ n ∈ ({0, 1} : Finset ℕ), ((n : ℝ) + 1) ^ (-s) ≤ zetaReal s := by
    rw [zetaReal, ← hsum.tsum_eq]; exact hsum.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
  rw [sum_pair zero_ne_one] at hle; have h2 : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
  norm_num at hle; linarith

theorem zetaReal_pos {s : ℝ} (hs : 1 < s) : 0 < zetaReal s := zero_lt_one.trans (one_lt_zetaReal hs)

theorem zetaReal_antitone {s₁ s₂ : ℝ} (hs₁ : 1 < s₁) (hs : s₁ ≤ s₂) :
    zetaReal s₂ ≤ zetaReal s₁ := by
  have h₁ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs₁
  have h₂ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (hs₁.trans_le hs)
  refine hasSum_le (fun n ↦ Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (neg_le_neg hs)) h₂ h₁

/-- Upper bound $\zeta(s) < 2$ for $s \ge 2$. -/
theorem zetaReal_lt_two {s : ℝ} (hs : 2 ≤ s) : zetaReal s < 2 := by
  have hle := (zetaReal_antitone one_lt_two hs).trans_eq zetaReal_two
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- Euler product for $1 / \zeta(s)$ over primes ($s > 1$):
$\prod_p (1 - p^{-s}) = \zeta(s)^{-1}$. -/
theorem hasProd_inv_zetaReal {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes ↦ 1 - ((p : ℕ) : ℝ) ^ (-s)) (zetaReal s)⁻¹ := by
  have hC := riemannZeta_eulerProduct_hasProd (s := (s : ℂ)) (by simpa using hs)
  have hne : riemannZeta (s : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hs)
  have hCinv : Tendsto (fun t : Finset Nat.Primes ↦ ∏ p ∈ t, (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))))
      (SummationFilter.unconditional Nat.Primes).filter (𝓝 (riemannZeta (s : ℂ))⁻¹) := by
    refine (Filter.Tendsto.inv₀ hC hne).congr fun t ↦ ?_
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun p _ ↦ inv_inv _
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hCinv
  have hre_rhs : ((riemannZeta (s : ℂ))⁻¹).re = (zetaReal s)⁻¹ := by
    have hCeq : riemannZeta (s : ℂ) = ((zetaReal s : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [riemannZeta_im_eq_zero_of_one_lt hs])
    rw [hCeq, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre_rhs] at hRe
  refine hRe.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  have hprod : ∏ p ∈ t, (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
      ((∏ p ∈ t, (1 - ((p : ℕ) : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  rw [hprod, Complex.ofReal_re]

/-- Infinite Euler product value $\prod'_p (1 - p^{-s}) = \zeta(s)^{-1}$ for $s > 1$. -/
theorem tprod_inv_zetaReal {s : ℝ} (hs : 1 < s) :
    ∏' p : Nat.Primes, (1 - ((p : ℕ) : ℝ) ^ (-s)) = (zetaReal s)⁻¹ :=
  (hasProd_inv_zetaReal hs).tprod_eq

/-- Rescaled window size $K^0_{d,r,q}(R) = N_{d,q}(R) / \zeta(dr)$. -/
noncomputable def K0Const (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : ℝ :=
  (windowCount d q R : ℝ) / zetaReal ((d * r : ℕ) : ℝ)

theorem K0Const_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    K0Const d r q R = (windowCount d q R : ℝ) / zetaReal ((d * r : ℕ) : ℝ) := rfl

/-- Leading exponent profile $\Phi_s(K) = (s - 1) K \log K + s K \log\log K$. -/
noncomputable def Phi (s K : ℝ) : ℝ := (s - 1) * K * Real.log K + s * K * Real.log (Real.log K)

theorem Phi_def (s K : ℝ) :
    Phi s K = (s - 1) * K * Real.log K + s * K * Real.log (Real.log K) := rfl

/-- Constant $I_s = \frac{\pi}{s \sin(\pi / s)}$ ($s \ge 2$). -/
noncomputable def Iconst (s : ℝ) : ℝ := Real.pi / (s * Real.sin (Real.pi / s))

theorem Iconst_def (s : ℝ) : Iconst s = Real.pi / (s * Real.sin (Real.pi / s)) := rfl

/-- Constant $b_s = \frac{\pi}{s} \cot(\frac{\pi}{s})$ ($s \ge 2$). -/
noncomputable def bconst (s : ℝ) : ℝ := (Real.pi / s) * Real.cot (Real.pi / s)

theorem bconst_def (s : ℝ) : bconst s = (Real.pi / s) * Real.cot (Real.pi / s) := rfl

/-- Constant $\beta_s = s - 1 + s \log I_s$ ($s \ge 2$). -/
noncomputable def betaconst (s : ℝ) : ℝ := s - 1 + s * Real.log (Iconst s)

theorem betaconst_def (s : ℝ) : betaconst s = s - 1 + s * Real.log (Iconst s) := rfl

/-- Secondary asymptotic profile $\Psi_s(K)$. -/
noncomputable def Psi (s K : ℝ) : ℝ := Phi s K - betaconst s * K +
    (s * K / Real.log K) * (Real.log (Real.log K) - Real.log (Iconst s) - 1 - bconst s)

theorem Psi_def (s K : ℝ) : Psi s K = Phi s K - betaconst s * K +
    (s * K / Real.log K) * (Real.log (Real.log K) - Real.log (Iconst s) - 1 - bconst s) := rfl

/-- Error scale $\mathcal{R}(x) = \frac{x (\log\log x)^2}{(\log x)^2}$. -/
noncomputable def errScale (x : ℝ) : ℝ := x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2

theorem errScale_def (x : ℝ) :
    errScale x = x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := rfl

/-- Volume-to-zeta constant $a_{d,r,q} = v_{d,q} / \zeta(dr)$. -/
noncomputable def aConst (d r : ℕ) (q : ℝ≥0∞) : ℝ :=
  unitBallVol d q / zetaReal ((d * r : ℕ) : ℝ)

theorem aConst_def (d r : ℕ) (q : ℝ≥0∞) :
    aConst d r q = unitBallVol d q / zetaReal ((d * r : ℕ) : ℝ) := rfl

/-- Linear-in-$R^d$ radius constant $\Upsilon_{d,r,q}$. -/
noncomputable def UpsilonConst (d r : ℕ) (q : ℝ≥0∞) : ℝ :=
  let s : ℝ := ((d * r : ℕ) : ℝ)
  (s - 1) * (1 - Real.log (aConst d r q)) +
    s * Real.log (Real.pi / ((d : ℝ) * s * Real.sin (Real.pi / s)))

theorem UpsilonConst_def (d r : ℕ) (q : ℝ≥0∞) : UpsilonConst d r q =
    let s : ℝ := ((d * r : ℕ) : ℝ)
    (s - 1) * (1 - Real.log (aConst d r q)) +
      s * Real.log (Real.pi / ((d : ℝ) * s * Real.sin (Real.pi / s))) := rfl

/-- Subleading $1/\log R$ radius constant $\Lambda_{d,r,q}$. -/
noncomputable def LambdaConst (d r : ℕ) (q : ℝ≥0∞) : ℝ :=
  let s : ℝ := ((d * r : ℕ) : ℝ)
  (Real.pi / (d : ℝ)) * Real.cot (Real.pi / s) +
    (r : ℝ) * (1 + Real.log (Real.pi / (aConst d r q * (d : ℝ) * s * Real.sin (Real.pi / s))))

theorem LambdaConst_def (d r : ℕ) (q : ℝ≥0∞) : LambdaConst d r q =
    let s : ℝ := ((d * r : ℕ) : ℝ)
    (Real.pi / (d : ℝ)) * Real.cot (Real.pi / s) +
      (r : ℝ) *
        (1 + Real.log (Real.pi / (aConst d r q * (d : ℝ) * s * Real.sin (Real.pi / s)))) := rfl

/-- One-dimensional gap constant $\widehat{\Upsilon}_r$. -/
noncomputable def upsilonHat (r : ℕ) : ℝ :=
  ((r : ℝ) - 1) * (1 + Real.log (zetaReal (r : ℝ))) +
    (r : ℝ) * Real.log (Real.pi / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ))))

theorem upsilonHat_def (r : ℕ) : upsilonHat r =
    ((r : ℝ) - 1) * (1 + Real.log (zetaReal (r : ℝ))) +
      (r : ℝ) * Real.log (Real.pi / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ)))) := rfl

/-- One-dimensional subleading gap constant $\widehat{\Lambda}_r$. -/
noncomputable def lambdaHat (r : ℕ) : ℝ :=
  Real.pi * Real.cot (Real.pi / (r : ℝ)) +
    (r : ℝ) *
      (1 + Real.log (Real.pi * zetaReal (r : ℝ) / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ)))))

theorem lambdaHat_def (r : ℕ) : lambdaHat r = Real.pi * Real.cot (Real.pi / (r : ℝ)) +
    (r : ℝ) *
      (1 + Real.log (Real.pi * zetaReal (r : ℝ) / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ))))) := rfl

private lemma sin_pi_div_pos {s : ℝ} (hs : 1 < s) : 0 < Real.sin (Real.pi / s) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (zero_lt_one.trans hs))
    (div_lt_self Real.pi_pos hs)

theorem Iconst_pos {s : ℝ} (hs : 1 < s) : 0 < Iconst s :=
  div_pos Real.pi_pos (mul_pos (zero_lt_one.trans hs) (sin_pi_div_pos hs))

theorem one_lt_Iconst {s : ℝ} (hs : 1 < s) : 1 < Iconst s := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  rw [Iconst, one_lt_div (mul_pos hs_pos (sin_pi_div_pos hs))]
  calc s * Real.sin (Real.pi / s) < s * (Real.pi / s) :=
        mul_lt_mul_of_pos_left (Real.sin_lt (div_pos Real.pi_pos hs_pos)) hs_pos
    _ = Real.pi := mul_div_cancel₀ Real.pi hs_pos.ne'

theorem bconst_nonneg {s : ℝ} (hs : 2 ≤ s) : 0 ≤ bconst s := by
  have hs_pos : 0 < s := by linarith
  have hcos : 0 ≤ Real.cos (Real.pi / s) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le hs_pos.le],
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hs⟩
  rw [bconst, Real.cot_eq_cos_div_sin]
  exact mul_nonneg (div_pos Real.pi_pos hs_pos).le
    (div_nonneg hcos (sin_pi_div_pos (by linarith)).le)

theorem aConst_pos {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) : 0 < aConst d r q :=
  div_pos (unitBallVol_pos d q) (zetaReal_pos (by exact_mod_cast hdr))

/-- Expresses $\Upsilon_{d,r,q}$ in terms of $\beta_{dr}$, $\log a_{d,r,q}$, and $\log d$. -/
theorem UpsilonConst_eq_beta_sub {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    UpsilonConst d r q = betaconst ((d * r : ℕ) : ℝ) -
      (((d * r : ℕ) : ℝ) - 1) * Real.log (aConst d r q) - ((d * r : ℕ) : ℝ) * Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdr)
  have hI_pos := Iconst_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  have harg : Real.pi / ((d : ℝ) * ((d * r : ℕ) : ℝ) * Real.sin (Real.pi / ((d * r : ℕ) : ℝ))) =
      Iconst ((d * r : ℕ) : ℝ) / (d : ℝ) := by rw [Iconst_def]; ring
  rw [UpsilonConst_def]; dsimp only
  rw [harg, Real.log_div hI_pos.ne' hd_pos.ne', betaconst_def]; ring

/-- Factors $\Lambda_{d,r,q}$ as $r (1 + b_{dr} + \log(I_{dr} / (d \, a_{d,r,q})))$. -/
theorem LambdaConst_eq_r_mul {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    LambdaConst d r q = (r : ℝ) * (1 + bconst ((d * r : ℕ) : ℝ) +
      Real.log (Iconst ((d * r : ℕ) : ℝ) / ((d : ℝ) * aConst d r q))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdr)
  have hcot : (Real.pi / (d : ℝ)) * Real.cot (Real.pi / ((d * r : ℕ) : ℝ)) =
      (r : ℝ) * bconst ((d * r : ℕ) : ℝ) := by rw [bconst_def]; push_cast; field_simp
  have harg : Real.pi / (aConst d r q * (d : ℝ) * ((d * r : ℕ) : ℝ) *
      Real.sin (Real.pi / ((d * r : ℕ) : ℝ))) =
      Iconst ((d * r : ℕ) : ℝ) / ((d : ℝ) * aConst d r q) := by rw [Iconst_def]; ring
  rw [LambdaConst_def]; dsimp only; rw [hcot, harg]; ring

/-- Expanded form $\Lambda_{d,r,q} = r (1 + b_{dr} + \log I_{dr} - \log d - \log a_{d,r,q})$. -/
theorem LambdaConst_eq_r_mul_sub {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) :
    LambdaConst d r q = (r : ℝ) * (1 + bconst ((d * r : ℕ) : ℝ) +
      Real.log (Iconst ((d * r : ℕ) : ℝ)) - Real.log (d : ℝ) - Real.log (aConst d r q)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdr)
  have hI_pos := Iconst_pos (by exact_mod_cast hdr : (1 : ℝ) < ((d * r : ℕ) : ℝ))
  have ha_pos := aConst_pos hdr q
  rw [LambdaConst_eq_r_mul hdr q, Real.log_div hI_pos.ne' (mul_pos hd_pos ha_pos).ne',
    Real.log_mul hd_pos.ne' ha_pos.ne']; ring

/-- Relation $\widehat{\Upsilon}_r = \Upsilon_{1,r,1} + (r - 1) \log 2$ for $r \ge 2$. -/
theorem upsilonHat_eq_UpsilonConst_add {r : ℕ} (hr : 2 ≤ r) :
    upsilonHat r = UpsilonConst 1 r 1 + ((r : ℝ) - 1) * Real.log 2 := by
  have hzeta_pos := zetaReal_pos (by exact_mod_cast hr : (1 : ℝ) < r)
  have ha : aConst 1 r 1 = 2 / zetaReal (r : ℝ) := by simp [aConst_def, unitBallVol_one_dim]
  rw [UpsilonConst_def, upsilonHat_def]; dsimp only
  rw [ha, Real.log_div two_ne_zero hzeta_pos.ne']; simp only [Nat.cast_one, one_mul]; ring

/-- Relation $\widehat{\Lambda}_r = \Lambda_{1,r,1} + r \log 2$ for $r \ge 2$. -/
theorem lambdaHat_eq_LambdaConst_add {r : ℕ} (hr : 2 ≤ r) :
    lambdaHat r = LambdaConst 1 r 1 + (r : ℝ) * Real.log 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hzeta_pos := zetaReal_pos (by exact_mod_cast hr : (1 : ℝ) < r)
  have hsin_pos := sin_pi_div_pos (by exact_mod_cast hr : (1 : ℝ) < r)
  have ha : aConst 1 r 1 = 2 / zetaReal (r : ℝ) := by simp [aConst_def, unitBallVol_one_dim]
  have harg : Real.pi / (aConst 1 r 1 * 1 * (r : ℝ) * Real.sin (Real.pi / (r : ℝ))) =
      (Real.pi * zetaReal (r : ℝ) / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ)))) / 2 := by
    rw [ha]; field_simp
  have hnum_ne := (div_pos (mul_pos Real.pi_pos hzeta_pos) (mul_pos hr_pos hsin_pos)).ne'
  rw [LambdaConst_def, lambdaHat_def]; dsimp only
  simp only [Nat.one_mul, Nat.cast_one, div_one, mul_one]
  rw [show Real.pi / (aConst 1 r 1 * (r : ℝ) * Real.sin (Real.pi / (r : ℝ))) =
      Real.pi / (aConst 1 r 1 * 1 * (r : ℝ) * Real.sin (Real.pi / (r : ℝ))) by ring,
    harg, Real.log_div hnum_ne two_ne_zero]; ring

theorem upsilonHat_pos {r : ℕ} (hr : 2 ≤ r) : 0 < upsilonHat r := by
  have hr_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  rw [upsilonHat_def]
  exact add_pos
    (mul_pos (sub_pos.mpr hr_gt) (add_pos zero_lt_one (Real.log_pos (one_lt_zetaReal hr_gt))))
    (mul_pos (zero_lt_one.trans hr_gt) (Real.log_pos (one_lt_Iconst hr_gt)))

theorem lambdaHat_pos {r : ℕ} (hr : 2 ≤ r) : 0 < lambdaHat r := by
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_gt : (1 : ℝ) < (r : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hr_gt
  have hcos : 0 ≤ Real.cos (Real.pi / (r : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le hr_pos.le],
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hr_real⟩
  have hcot : 0 ≤ Real.pi * Real.cot (Real.pi / (r : ℝ)) := by
    rw [Real.cot_eq_cos_div_sin]
    exact mul_nonneg Real.pi_pos.le (div_nonneg hcos (sin_pi_div_pos hr_gt).le)
  have hprod_gt : 1 < Iconst (r : ℝ) * zetaReal (r : ℝ) := by
    nlinarith [one_lt_Iconst hr_gt, one_lt_zetaReal hr_gt]
  have heq : Real.pi * zetaReal (r : ℝ) / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ))) =
      Iconst (r : ℝ) * zetaReal (r : ℝ) := by rw [Iconst_def]; ring
  rw [lambdaHat_def, heq]
  linarith [mul_pos hr_pos (add_pos zero_lt_one (Real.log_pos hprod_gt))]

end Constants

/-! ### One-dimensional gap and run sets and densities -/

section OneDimGaps

/-- The set $\{a \in \mathbb{Z} : a \in \mathcal{V}_{1,r},\, a+j \notin \mathcal{V}_{1,r}
\text{ for } 1 \le j < g\}$. -/
def gapAtLeastSet (r g : ℕ) : Set ℤ :=
  {a | (fun _ : Fin 1 ↦ a) ∈ rFreeSet 1 r ∧
    ∀ j : ℕ, 1 ≤ j → j < g → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r}

/-- The set $\{a \in \mathbb{Z} : a, a+g \in \mathcal{V}_{1,r},\, a+j \notin \mathcal{V}_{1,r}
\text{ for } 1 \le j < g\}$. -/
def gapExactSet (r g : ℕ) : Set ℤ :=
  {a | (fun _ : Fin 1 ↦ a) ∈ rFreeSet 1 r ∧ (fun _ : Fin 1 ↦ a + (g : ℤ)) ∈ rFreeSet 1 r ∧
    ∀ j : ℕ, 1 ≤ j → j < g → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r}

/-- The set $\{a \in \mathbb{Z} : a+1, \ldots, a+k \in \mathcal{W}_{1,r}\}$ of starting points of
runs of $k$ consecutive non-$r$-free integers (matching symmetric-box density on $\mathbb{Z}$). -/
def runSet (r k : ℕ) : Set ℤ :=
  {a | ∀ j : ℕ, 1 ≤ j → j ≤ k → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r}

theorem gapAtLeastSet_def (r g : ℕ) : gapAtLeastSet r g =
    {a | (fun _ : Fin 1 ↦ a) ∈ rFreeSet 1 r ∧
      ∀ j : ℕ, 1 ≤ j → j < g → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r} := rfl

theorem gapExactSet_def (r g : ℕ) : gapExactSet r g =
    {a | (fun _ : Fin 1 ↦ a) ∈ rFreeSet 1 r ∧ (fun _ : Fin 1 ↦ a + (g : ℤ)) ∈ rFreeSet 1 r ∧
      ∀ j : ℕ, 1 ≤ j → j < g → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r} := rfl

theorem runSet_def (r k : ℕ) : runSet r k =
    {a | ∀ j : ℕ, 1 ≤ j → j ≤ k → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r} := rfl

@[grind =]
theorem mem_gapAtLeastSet_iff {r g : ℕ} {a : ℤ} :
    a ∈ gapAtLeastSet r g ↔ (fun _ : Fin 1 ↦ a) ∈ rFreeSet 1 r ∧
      ∀ j : ℕ, 1 ≤ j → j < g → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r := Iff.rfl

@[grind =]
theorem mem_gapExactSet_iff {r g : ℕ} {a : ℤ} :
    a ∈ gapExactSet r g ↔ (fun _ : Fin 1 ↦ a) ∈ rFreeSet 1 r ∧
      (fun _ : Fin 1 ↦ a + (g : ℤ)) ∈ rFreeSet 1 r ∧
      ∀ j : ℕ, 1 ≤ j → j < g → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r := Iff.rfl

@[grind =]
theorem mem_runSet_iff {r k : ℕ} {a : ℤ} :
    a ∈ runSet r k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ k → (fun _ : Fin 1 ↦ a + (j : ℤ)) ∈ nonRFreeSet 1 r := Iff.rfl

/-- The density $D_r^{\ge}(g)$ of $r$-free integers followed by at least $g - 1$ non-$r$-free
integers. -/
noncomputable def gapAtLeastDensity (r g : ℕ) : ℝ :=
  latDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' gapAtLeastSet r g)

/-- The density $D_r(g)$ of $r$-free integers with exact gap $g$ to the next $r$-free integer. -/
noncomputable def gapExactDensity (r g : ℕ) : ℝ :=
  latDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' gapExactSet r g)

/-- The density $\Delta_k^{(r)}$ of starting points of runs of $k$ consecutive non-$r$-free
integers. -/
noncomputable def runDensity (r k : ℕ) : ℝ :=
  latDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' runSet r k)

theorem gapAtLeastDensity_def (r g : ℕ) : gapAtLeastDensity r g =
    latDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' gapAtLeastSet r g) := rfl

theorem gapExactDensity_def (r g : ℕ) : gapExactDensity r g =
    latDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' gapExactSet r g) := rfl

theorem runDensity_def (r k : ℕ) : runDensity r k =
    latDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' runSet r k) := rfl

theorem gapExactSet_eq_sdiff {r g : ℕ} (hg : 1 ≤ g) :
    gapExactSet r g = gapAtLeastSet r g \ gapAtLeastSet r (g + 1) := by
  ext a; simp only [Set.mem_sdiff, mem_gapExactSet_iff, mem_gapAtLeastSet_iff]
  refine ⟨fun ⟨ha, hag, hmid⟩ ↦ ⟨⟨ha, hmid⟩, fun ⟨_, hn⟩ ↦ hag (hn g hg (Nat.lt_succ_self g))⟩,
    fun ⟨⟨ha, hmid⟩, hnot⟩ ↦ ⟨ha, by_contra fun hag ↦ hnot ⟨ha, fun j hj1 hjlt ↦ ?_⟩, hmid⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hjg | rfl
  · exact hmid j hj1 hjg
  · exact notMem_rFreeSet_iff.mp hag

theorem runSet_eq_union_gapAtLeastSet (r k : ℕ) :
    runSet r k = gapAtLeastSet r (k + 1) ∪ (fun b : ℤ ↦ b + 1) '' runSet r (k + 1) := by
  ext a; simp only [Set.mem_union, Set.mem_image, mem_runSet_iff, mem_gapAtLeastSet_iff]
  constructor
  · intro ha
    by_cases ha0 : (fun _ : Fin 1 ↦ a) ∈ rFreeSet 1 r
    · exact Or.inl ⟨ha0, fun j hj1 hjlt ↦ ha j hj1 (Nat.lt_succ_iff.mp hjlt)⟩
    · refine Or.inr ⟨a - 1, fun j hj1 hjk ↦ ?_, sub_add_cancel a 1⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · simpa using notMem_rFreeSet_iff.mp ha0
      · rw [show a - 1 + (j : ℤ) = a + ((j - 1 : ℕ) : ℤ) by omega]
        exact ha (j - 1) (by omega) (by omega)
  · rintro (⟨_, hmid⟩ | ⟨b, hb, rfl⟩) j hj1 hjk
    · exact hmid j hj1 (Nat.lt_succ_of_le hjk)
    · rw [show b + 1 + (j : ℤ) = b + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hb (j + 1) (by omega) (Nat.add_le_add_right hjk 1)

theorem disjoint_gapAtLeastSet_image_runSet (r k : ℕ) :
    Disjoint (gapAtLeastSet r (k + 1)) ((fun b : ℤ ↦ b + 1) '' runSet r (k + 1)) := by
  rw [Set.disjoint_left]; rintro a ha ⟨b, hb, rfl⟩
  exact ha.1 (by simpa using hb 1 le_rfl (by omega))

end OneDimGaps

end Papers.arxiv_2609_25457
