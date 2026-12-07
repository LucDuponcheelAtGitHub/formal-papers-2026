module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Analytic.Pringsheim
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Inverse Conformal Map, Functional Equation, and Raney Coefficients

This module formalizes Section `\ref{sec:inversion}` of Oleg Alekseev, *Spectral Structure of the
Mixed Hessian of the Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`): the scale-free
generating series $U(x;\zeta)$ of the inverse branch to the $s$-fold symmetric one-harmonic
conformal map $f(w) = r w + a w^{1-s}$, the algebraic functional equation $U = 1 + \zeta x^s U^s$,
the exact Raney closed form $R_{s,p}(n) = \frac{p}{sn + p} \binom{sn + p}{n}$ via
Lagrange–Bürmann inversion, the Raney convolution identity for arbitrary integer exponents
$p_1, \dots, p_k \in \mathbb{Z}$, and the convergent series expansion for $w(z)^{-p}$.

## Main declarations

* Critical and geometric constants: `zetaC`, `MVal`, `zetaUniv`, `kappaVal`, `conformalMap`.
* Formal Raney series and integer-exponent coefficients: `USeries`, `USeriesPow`, `raneyCoeff`,
  `raneyCoeff_eq_choose`, `raneyCoeff_convolution`, `raneyCoeff_mul_convolution`.
* Analytic generating function and inverse conformal branch: `UFunc`, `wInv`,
  `analyticOnNhd_UFunc`, `UFunc_functional_eq`, `wInv_functional_eq`, `UFunc_zpow_hasSum`,
  `wInv_zpow_neg_hasSum`.

## Source correspondence

* Section `\ref{sec:inversion}` (`sections/inversion.tex`):
  `\label{prop:functional-eq}`, `\label{prop:raney-lagrange}`, `\label{cor:convolution}`,
  `\label{lem:inverse-powers}`, `\label{rem:raney-negative}`.
-/

@[expose] public section

open Filter Topology
open scoped PowerSeries ENNReal

namespace Papers.arxiv_2603_23424

/-! ### Critical thresholds and the one-harmonic conformal map -/

section Constants

/-- The analytic threshold $\zeta_c := \frac{(s-1)^{s-1}}{s^s}$ at which the dominant square-root
branch point of the inverse conformal map reaches the circle $|x| = 1$. -/
noncomputable def zetaC (s : ℕ) : ℝ :=
  ((s - 1 : ℝ) ^ (s - 1)) / (s : ℝ) ^ s

/-- Unfolding identity for `zetaC`. -/
theorem zetaC_def (s : ℕ) :
    zetaC s = ((s - 1 : ℝ) ^ (s - 1)) / (s : ℝ) ^ s :=
  rfl

/-- Positivity of `zetaC s` for `2 ≤ s`. -/
theorem zetaC_pos {s : ℕ} (hs : 2 ≤ s) : 0 < zetaC s := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hs0 : (0 : ℝ) < s := by positivity
  rw [zetaC_def]
  positivity

/-- Nonzeroness of `zetaC s` for `2 ≤ s`. -/
theorem zetaC_ne_zero {s : ℕ} (hs : 2 ≤ s) : zetaC s ≠ 0 :=
  (zetaC_pos hs).ne'

/-- Explicit reciprocal formula $\zeta_c^{-1} = \frac{s^s}{(s-1)^{s-1}}$. -/
theorem inv_zetaC_eq (s : ℕ) :
    (zetaC s)⁻¹ = (s : ℝ) ^ s / (s - 1 : ℝ) ^ (s - 1) := by
  rw [zetaC_def, inv_div]

/-- Exponential growth base $M := \frac{s}{s-1}$ (which also equals the critical value $U_c$). -/
noncomputable def MVal (s : ℕ) : ℝ :=
  (s : ℝ) / (s - 1 : ℝ)

/-- Unfolding identity for `MVal`. -/
theorem MVal_def (s : ℕ) : MVal s = (s : ℝ) / (s - 1 : ℝ) :=
  rfl

/-- Strict lower bound `1 < MVal s` for `2 ≤ s`. -/
theorem one_lt_MVal {s : ℕ} (hs : 2 ≤ s) : 1 < MVal s := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  rw [MVal_def, one_lt_div hs1]
  linarith

/-- Positivity of `MVal s` for `2 ≤ s`. -/
theorem MVal_pos {s : ℕ} (hs : 2 ≤ s) : 0 < MVal s :=
  zero_lt_one.trans (one_lt_MVal hs)

/-- Key critical identity $s \cdot \zeta_c \cdot M^{s-1} = 1$. -/
theorem mul_zetaC_mul_MVal_pow {s : ℕ} (hs : 2 ≤ s) :
    (s : ℝ) * zetaC s * MVal s ^ (s - 1) = 1 := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hs1 : (s : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hpow : (s : ℝ) ^ s = (s : ℝ) * (s : ℝ) ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [zetaC_def, MVal_def, div_pow, hpow]
  field_simp [hs0, hs1]

/-- Key critical identity $\zeta_c \cdot M^s = \frac{1}{s-1}$. -/
theorem zetaC_mul_MVal_pow {s : ℕ} (hs : 2 ≤ s) :
    zetaC s * MVal s ^ s = 1 / ((s : ℝ) - 1) := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hs1 : (s : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hpow : (s - 1 : ℝ) ^ s = (s - 1 : ℝ) * (s - 1 : ℝ) ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [zetaC_def, MVal_def, div_pow, hpow]
  field_simp [hs0, hs1]

/-- The geometric univalence threshold $\zeta_{\mathrm{univ}} := \frac{1}{s-1}$. -/
noncomputable def zetaUniv (s : ℕ) : ℝ :=
  1 / (s - 1 : ℝ)

/-- Unfolding identity for `zetaUniv`. -/
theorem zetaUniv_def (s : ℕ) : zetaUniv s = 1 / (s - 1 : ℝ) :=
  rfl

/-- Positivity of `zetaUniv s` for `2 ≤ s`. -/
theorem zetaUniv_pos {s : ℕ} (hs : 2 ≤ s) : 0 < zetaUniv s := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  rw [zetaUniv_def]
  positivity

/-- The square-root singularity amplitude $\kappa := \sqrt{\frac{2s}{(s-1)^3}}$. -/
noncomputable def kappaVal (s : ℕ) : ℝ :=
  Real.sqrt (2 * (s : ℝ) / (s - 1 : ℝ) ^ 3)

/-- Unfolding identity for `kappaVal`. -/
theorem kappaVal_def (s : ℕ) :
    kappaVal s = Real.sqrt (2 * (s : ℝ) / (s - 1 : ℝ) ^ 3) :=
  rfl

/-- Positivity of `kappaVal s` for `2 ≤ s`. -/
theorem kappaVal_pos {s : ℕ} (hs : 2 ≤ s) : 0 < kappaVal s := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hs0 : (0 : ℝ) < s := by positivity
  rw [kappaVal_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square of `kappaVal s`: $\kappa^2 = \frac{2s}{(s-1)^3}$. -/
theorem kappaVal_sq {s : ℕ} (hs : 2 ≤ s) :
    kappaVal s ^ 2 = 2 * (s : ℝ) / (s - 1 : ℝ) ^ 3 := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  rw [kappaVal_def, Real.sq_sqrt (by positivity)]

/-- The $s$-fold symmetric one-harmonic exterior conformal map $f(w) = r w + a w^{1-s}$. -/
noncomputable def conformalMap (r a : ℂ) (s : ℕ) (w : ℂ) : ℂ :=
  r * w + a * w ^ (1 - (s : ℤ))

/-- Unfolding identity for `conformalMap`. -/
theorem conformalMap_def (r a : ℂ) (s : ℕ) (w : ℂ) :
    conformalMap r a s w = r * w + a * w ^ (1 - (s : ℤ)) :=
  rfl

end Constants

/-! ### Formal Raney power series, Lagrange–Bürmann closed form, and convolution -/

section FormalRaney

/-- The formal generating series $U_s(t) := \sum_{n=0}^{\infty} R_{s,1}(n) t^n \in
\mathbb{Z}\llbracket t \rrbracket$ solving $U_s = 1 + t U_s^s$. -/
noncomputable def USeries (s : ℕ) : PowerSeries ℤ :=
  (PowerSeries.raneyCatalanSeries s).map (Nat.castRingHom ℤ)

/-- Unfolding identity for `USeries`. -/
theorem USeries_def (s : ℕ) :
    USeries s = (PowerSeries.raneyCatalanSeries s).map (Nat.castRingHom ℤ) :=
  rfl

/-- Constant coefficient of `USeries s` is `1`. -/
@[simp, grind =]
theorem constantCoeff_USeries (s : ℕ) : PowerSeries.constantCoeff (USeries s) = 1 := by
  rw [USeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_raneyCatalanSeries,
    map_one]

/-- `PowerSeries.constantCoeff (USeries s)` is a unit in `ℤ`. -/
theorem isUnit_constantCoeff_USeries (s : ℕ) :
    IsUnit (PowerSeries.constantCoeff (USeries s)) := by
  rw [constantCoeff_USeries]
  exact isUnit_one

/-- Formal functional equation $U_s = 1 + t U_s^s$ in $\mathbb{Z}\llbracket t \rrbracket$. -/
theorem USeries_eq_one_add_X_mul_pow (s : ℕ) :
    USeries s = 1 + PowerSeries.X * USeries s ^ s :=
  (PowerSeries.eq_map_raneyCatalanSeries_iff s).mp rfl

/-- Explicit formal inverse identity $U_s \cdot (1 - t U_s^{s-1}) = 1$ for `1 ≤ s`. -/
theorem USeries_mul_one_sub_X_mul_pow {s : ℕ} (hs : 1 ≤ s) :
    USeries s * (1 - PowerSeries.X * USeries s ^ (s - 1)) = 1 := by
  have hpow : USeries s * USeries s ^ (s - 1) = USeries s ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have hfunc := USeries_eq_one_add_X_mul_pow s
  calc
    USeries s * (1 - PowerSeries.X * USeries s ^ (s - 1))
      = USeries s - PowerSeries.X * (USeries s * USeries s ^ (s - 1)) := by ring
    _ = USeries s - PowerSeries.X * USeries s ^ s := by rw [hpow]
    _ = 1 := sub_eq_iff_eq_add.mpr hfunc

/-- Integer power $U_s(t)^p \in \mathbb{Z}\llbracket t \rrbracket$ for $p \in \mathbb{Z}$. -/
noncomputable def USeriesPow (s : ℕ) (p : ℤ) : PowerSeries ℤ :=
  (((PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_constantCoeff_USeries s)).unit ^ p :
    (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

/-- Unfolding identity for `USeriesPow`. -/
theorem USeriesPow_def (s : ℕ) (p : ℤ) :
    USeriesPow s p =
      (((PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_constantCoeff_USeries s)).unit ^ p :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) :=
  rfl

private theorem unit_USeries_coe (s : ℕ) :
    (((PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_constantCoeff_USeries s)).unit :
      (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = USeries s :=
  IsUnit.unit_spec _

@[simp, grind =]
theorem USeriesPow_zero (s : ℕ) : USeriesPow s 0 = 1 := by
  simp [USeriesPow_def]

@[simp, grind =]
theorem USeriesPow_one (s : ℕ) : USeriesPow s 1 = USeries s := by
  rw [USeriesPow_def, zpow_one, unit_USeries_coe]

@[simp]
theorem USeriesPow_natCast (s p : ℕ) : USeriesPow s (p : ℤ) = USeries s ^ p := by
  rw [USeriesPow_def, zpow_natCast, Units.val_pow_eq_pow_val, unit_USeries_coe]

/-- Multiplicative law $U_s^{p_1 + p_2} = U_s^{p_1} U_s^{p_2}$ for all $p_1, p_2 \in \mathbb{Z}$. -/
theorem USeriesPow_add (s : ℕ) (p₁ p₂ : ℤ) :
    USeriesPow s (p₁ + p₂) = USeriesPow s p₁ * USeriesPow s p₂ := by
  simp only [USeriesPow_def, zpow_add, Units.val_mul]

/-- Explicit representation of $U_s^{-1}$ for `1 ≤ s`: $U_s^{-1} = 1 - t U_s^{s-1}$. -/
theorem USeriesPow_neg_one {s : ℕ} (hs : 1 ≤ s) :
    USeriesPow s (-1) = 1 - PowerSeries.X * USeries s ^ (s - 1) := by
  apply (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_constantCoeff_USeries s)).mul_left_cancel
  calc
    USeries s * USeriesPow s (-1)
      = USeriesPow s 1 * USeriesPow s (-1) := by rw [USeriesPow_one]
    _ = USeriesPow s (1 + (-1)) := (USeriesPow_add s 1 (-1)).symm
    _ = 1 := by simp
    _ = USeries s * (1 - PowerSeries.X * USeries s ^ (s - 1)) :=
      (USeries_mul_one_sub_X_mul_pow hs).symm

/-- Constant coefficient of `USeriesPow s p` is `1` for all `p : ℤ`. -/
@[simp, grind =]
theorem constantCoeff_USeriesPow (s : ℕ) (p : ℤ) :
    PowerSeries.constantCoeff (USeriesPow s p) = 1 := by
  induction p using Int.induction_on with
  | zero => simp
  | succ p ih =>
    rw [USeriesPow_add, map_mul, ih, USeriesPow_one, constantCoeff_USeries, mul_one]
  | pred p ih =>
    have hmul : PowerSeries.constantCoeff (USeriesPow s (-(p : ℤ) - 1)) *
        PowerSeries.constantCoeff (USeries s) = 1 := by
      rw [← map_mul, ← USeriesPow_one s, ← USeriesPow_add]
      have harg : (-(p : ℤ) - 1) + 1 = -(p : ℤ) := by ring
      rwa [harg]
    rw [constantCoeff_USeries, mul_one] at hmul
    exact hmul

/-- The generalized Raney coefficient $R_{s,p}(n) := [t^n] U_s(t)^p$ for $p \in \mathbb{Z}$
and $n \in \mathbb{N}$. -/
noncomputable def raneyCoeff (s : ℕ) (p : ℤ) (n : ℕ) : ℤ :=
  PowerSeries.coeff n (USeriesPow s p)

/-- Unfolding identity for `raneyCoeff`. -/
theorem raneyCoeff_def (s : ℕ) (p : ℤ) (n : ℕ) :
    raneyCoeff s p n = PowerSeries.coeff n (USeriesPow s p) :=
  rfl

@[simp, grind =]
theorem raneyCoeff_zero_right (s : ℕ) (p : ℤ) : raneyCoeff s p 0 = 1 := by
  rw [raneyCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_USeriesPow]

@[simp, grind =]
theorem raneyCoeff_zero_left (s : ℕ) (n : ℕ) :
    raneyCoeff s 0 n = if n = 0 then 1 else 0 := by
  rw [raneyCoeff_def, USeriesPow_zero, PowerSeries.coeff_one]

@[simp, grind =]
theorem raneyCoeff_one_left (s n : ℕ) :
    raneyCoeff s 1 n = (Nat.raneyCatalan s n : ℤ) := by
  rw [raneyCoeff_def, USeriesPow_one, USeries_def, PowerSeries.coeff_map,
    PowerSeries.coeff_raneyCatalanSeries, Nat.coe_castRingHom]

private theorem coeff_one_add_X_pow_int (N k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : ℤ⟦X⟧) ^ N) = (N.choose k : ℤ) := by
  have hpoly : (((1 + Polynomial.X : Polynomial ℤ) ^ N : Polynomial ℤ) : ℤ⟦X⟧) =
      (1 + PowerSeries.X : ℤ⟦X⟧) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]

/-- **Division-free Raney closed form (`\label{prop:raney-lagrange}`):** for all `s`, `1 ≤ p`,
and `n ≥ 0`, $(sn + p) R_{s,p}(n) = p \binom{sn + p}{n}$. -/
theorem mul_raneyCoeff_eq_choose (s : ℕ) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ((s * n + p : ℕ) : ℤ) * raneyCoeff s (p : ℤ) n = (p : ℤ) * ((s * n + p).choose n : ℤ) := by
  rw [raneyCoeff_def, USeriesPow_natCast]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    let φ : ℤ⟦X⟧ := (1 + PowerSeries.X) ^ s
    have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ]
    let T : ℤ⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
    have hTs : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
    have hUT : USeries s = 1 + T := by
      have hu : USeries s = 1 + PowerSeries.X * USeries s ^ s := USeries_eq_one_add_X_mul_pow s
      have hU0 : PowerSeries.constantCoeff (USeries s - 1) = 0 := by simp
      have hsubst : φ.subst (USeries s - 1) = USeries s ^ s := by
        have hsub : PowerSeries.HasSubst (USeries s - 1) := .of_constantCoeff_zero' hU0
        rw [← PowerSeries.coe_substAlgHom hsub, map_pow, map_add, map_one,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub, add_sub_cancel]
      have hTeq : USeries s - 1 = PowerSeries.X * φ.subst (USeries s - 1) := by
        rw [hsubst]
        calc
          USeries s - 1 = (1 + PowerSeries.X * USeries s ^ s) - 1 := by nth_rw 1 [hu]
          _ = PowerSeries.X * USeries s ^ s := add_sub_cancel_left 1 _
      have hT_eq := (PowerSeries.eq_lagrangeSeries_iff φ hφ).mpr ⟨hU0, hTeq⟩
      exact (sub_eq_iff_eq_add'.mp hT_eq)
    have hg_subst : ((1 + PowerSeries.X : ℤ⟦X⟧) ^ p).subst T = USeries s ^ p := by
      rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs, ← hUT]
    have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ ((1 + PowerSeries.X) ^ p) hφ k
    rw [hg_subst] at hlag
    have hderiv : d⁄dX ((1 + PowerSeries.X : ℤ⟦X⟧) ^ p) =
        PowerSeries.C (p : ℤ) * (1 + PowerSeries.X : ℤ⟦X⟧) ^ (p - 1) := by
      rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one,
        PowerSeries.derivative_X, zero_add, mul_one, map_natCast]
    have hpow_mul :
        (1 + PowerSeries.X : ℤ⟦X⟧) ^ (p - 1) * φ ^ (k + 1) =
          (1 + PowerSeries.X : ℤ⟦X⟧) ^ (s * (k + 1) + (p - 1)) := by
      dsimp only [φ]
      rw [← pow_mul, ← pow_add, add_comm (p - 1)]
    rw [hderiv, mul_assoc, hpow_mul, PowerSeries.coeff_C_mul, coeff_one_add_X_pow_int] at hlag
    have hchoose := Nat.add_one_mul_choose_eq (s * (k + 1) + (p - 1)) k
    have hsum_eq : s * (k + 1) + (p - 1) + 1 = s * (k + 1) + p := by omega
    rw [hsum_eq] at hchoose
    have hchZ := congrArg (Nat.cast (R := ℤ)) hchoose
    push_cast at hchZ
    have hkmul : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    have hmul : ((k + 1 : ℕ) : ℤ) *
        (((s * (k + 1) + p : ℕ) : ℤ) * PowerSeries.coeff (k + 1) (USeries s ^ p)) =
        ((k + 1 : ℕ) : ℤ) * ((p : ℤ) * ((s * (k + 1) + p).choose (k + 1) : ℤ)) := by
      calc
        ((k + 1 : ℕ) : ℤ) *
            (((s * (k + 1) + p : ℕ) : ℤ) * PowerSeries.coeff (k + 1) (USeries s ^ p))
          = ((s * (k + 1) + p : ℕ) : ℤ) *
              (((k + 1 : ℕ) : ℤ) * PowerSeries.coeff (k + 1) (USeries s ^ p)) := by ring
        _ = ((s * (k + 1) + p : ℕ) : ℤ) *
              ((p : ℤ) * (((s * (k + 1) + (p - 1)).choose k : ℕ) : ℤ)) := by
            rw [nsmul_eq_mul] at hlag
            rw [hlag]
        _ = (p : ℤ) * (((s * (k + 1) + p : ℕ) : ℤ) *
              (((s * (k + 1) + (p - 1)).choose k : ℕ) : ℤ)) := by ring
        _ = (p : ℤ) * (((s * (k + 1) + p).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ)) := by
            push_cast at hchZ ⊢
            rw [hchZ]
        _ = ((k + 1 : ℕ) : ℤ) * ((p : ℤ) * ((s * (k + 1) + p).choose (k + 1) : ℤ)) := by ring
    exact mul_left_cancel₀ hkmul hmul

/-- **Exact Raney coefficient formula over `ℝ` (`\label{prop:raney-lagrange}`):**
for integers `s`, `1 ≤ p`, and `n ≥ 0`,
$R_{s,p}(n) = \frac{p}{sn + p} \binom{sn + p}{n}$. -/
theorem raneyCoeff_eq_choose (s : ℕ) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (raneyCoeff s (p : ℤ) n : ℝ) =
      (p : ℝ) / ((s * n + p : ℕ) : ℝ) * ((s * n + p).choose n : ℝ) := by
  have hden : ((s * n + p : ℕ) : ℝ) ≠ 0 := by positivity
  have hZ := congrArg (Int.cast (R := ℝ)) (mul_raneyCoeff_eq_choose s hp n)
  push_cast at hZ
  have heq : (raneyCoeff s (p : ℤ) n : ℝ) * ((s * n + p : ℕ) : ℝ) =
      (p : ℝ) * ((s * n + p).choose n : ℝ) := by
    push_cast
    linear_combination hZ
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  exact heq

/-- Nonnegativity of `raneyCoeff s (p : ℤ) n` for natural exponents `p : ℕ`. -/
theorem raneyCoeff_natCast_nonneg (s p n : ℕ) : 0 ≤ raneyCoeff s (p : ℤ) n := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Nat.cast_zero, raneyCoeff_zero_left]
    split_ifs <;> omega
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have hR := raneyCoeff_eq_choose s hp1 n
    have hnonneg : (0 : ℝ) ≤ (raneyCoeff s (p : ℤ) n : ℝ) := by
      rw [hR]
      positivity
    exact_mod_cast hnonneg

/-- Positivity of `(raneyCoeff s (p : ℤ) n : ℝ)` for `1 ≤ s` and `1 ≤ p`. -/
theorem raneyCoeff_pos {s : ℕ} (hs : 1 ≤ s) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    0 < (raneyCoeff s (p : ℤ) n : ℝ) := by
  rw [raneyCoeff_eq_choose s hp n]
  have hle : n ≤ s * n + p := by nlinarith
  have hch : 0 < (s * n + p).choose n := Nat.choose_pos hle
  positivity

private theorem units_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} (S : Finset ι)
    (u : G) (p : ι → ℤ) : u ^ (∑ i ∈ S, p i) = ∏ i ∈ S, u ^ p i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, zpow_add, ih, Finset.prod_insert ha]

/-- **Raney convolution property (`\label{cor:convolution}`):**
for any `k ≥ 1`, any `p : Fin k → ℤ`, and any `m : ℕ`,
$\sum_{n_1 + \cdots + n_k = m} \prod_{i=1}^k R_{s,p_i}(n_i) = R_{s, p_1 + \cdots + p_k}(m)$. -/
theorem raneyCoeff_convolution (s k : ℕ) (p : Fin k → ℤ) (m : ℕ) :
    ∑ l ∈ (Finset.univ : Finset (Fin k)).finsuppAntidiag m,
        ∏ i : Fin k, raneyCoeff s (p i) (l i) =
      raneyCoeff s (∑ i : Fin k, p i) m := by
  have hpow : USeriesPow s (∑ i : Fin k, p i) = ∏ i : Fin k, USeriesPow s (p i) := by
    let u := (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_constantCoeff_USeries s)).unit
    have hz : u ^ (∑ i : Fin k, p i) = ∏ i : Fin k, u ^ p i :=
      units_zpow_sum Finset.univ u p
    rw [USeriesPow_def, hz, Units.coe_prod]
    rfl
  rw [raneyCoeff_def, hpow, PowerSeries.coeff_prod]
  rfl

/-- Two-factor specialization of the Raney convolution property (`\label{cor:convolution}`). -/
theorem raneyCoeff_mul_convolution (s : ℕ) (p₁ p₂ : ℤ) (m : ℕ) :
    ∑ n ∈ Finset.antidiagonal m, raneyCoeff s p₁ n.1 * raneyCoeff s p₂ n.2 =
      raneyCoeff s (p₁ + p₂) m := by
  rw [raneyCoeff_def, USeriesPow_add, PowerSeries.coeff_mul]
  rfl

end FormalRaney

/-! ### Open-disc convergence, functional equation, and inverse powers -/

section AnalyticU

/-- Elementary binomial upper bound `((s * m).choose m : ℝ) ≤ (zetaC s)⁻¹ ^ m` for `2 ≤ s`. -/
theorem choose_mul_le_inv_zetaC_pow {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    ((s * m).choose m : ℝ) ≤ (zetaC s)⁻¹ ^ m := by
  have hterm : ((s * m).choose m : ℝ) * (s - 1 : ℝ) ^ ((s - 1) * m) ≤ (s : ℝ) ^ (s * m) := by
    have hbin := add_pow ((s : ℝ) - 1) (1 : ℝ) (s * m)
    have hsub : ((s : ℝ) - 1) + 1 = (s : ℝ) := by ring
    rw [hsub] at hbin
    let k : ℕ := (s - 1) * m
    have hk_le : k ≤ s * m := Nat.mul_le_mul_right m (Nat.sub_le s 1)
    have hk_lt : k < s * m + 1 := Nat.lt_succ_of_le hk_le
    have hsingle := Finset.single_le_sum (f := fun j ↦
      ((s : ℝ) - 1) ^ j * (1 : ℝ) ^ (s * m - j) * ((s * m).choose j : ℝ))
      (fun j _ ↦ by
        have hs1 : (0 : ℝ) ≤ s - 1 := by
          have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
          linarith
        positivity)
      (Finset.mem_range.mpr hk_lt)
    have hsym : (s * m).choose k = (s * m).choose m := by
      have hadd : k + m = s * m := by
        dsimp only [k]
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      rw [← hadd, Nat.choose_symm_add]
    dsimp only [k] at hsym hsingle
    rw [hsym, one_pow, mul_one, mul_comm] at hsingle
    exact hsingle.trans_eq hbin.symm
  have hs1_pos : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hden_pos : (0 : ℝ) < ((s : ℝ) - 1) ^ ((s - 1) * m) := pow_pos hs1_pos _
  rw [inv_zetaC_eq s, div_pow, ← pow_mul, ← pow_mul, le_div_iff₀ hden_pos]
  exact hterm

/-- Geometric upper bound `raneyCoeff s 1 m ≤ (zetaC s)⁻¹ ^ m` for `2 ≤ s`. -/
theorem raneyCoeff_one_le_inv_zetaC_pow {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    (raneyCoeff s 1 m : ℝ) ≤ (zetaC s)⁻¹ ^ m := by
  have h1 : raneyCoeff s 1 m = (Nat.raneyCatalan s m : ℤ) := raneyCoeff_one_left s m
  rw [h1, Int.cast_natCast]
  have hnat : ((s - 1) * m + 1) * Nat.raneyCatalan s m = (s * m).choose m := by
    have hmul : (s * m + 1) * Nat.raneyCatalan s m = (s * m + 1).choose m :=
      Nat.mul_raneyCatalan_eq_choose s m
    have hsym := Nat.choose_symm_of_eq_add (a := m) (b := (s - 1) * m + 1) (n := s * m + 1)
      (by
        have h : (s - 1) * m + m = s * m := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        omega)
    have hsym2 := Nat.choose_symm_of_eq_add (a := m) (b := (s - 1) * m) (n := s * m)
      (by
        have h : (s - 1) * m + m = s * m := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        omega)
    have hm1 : (s * m + 1) * ((s * m).choose m) =
        ((s - 1) * m + 1) * ((s * m + 1).choose m) := by
      calc
        (s * m + 1) * (s * m).choose m
          = (s * m + 1) * (s * m).choose ((s - 1) * m) := by rw [hsym2]
        _ = (s * m + 1).choose ((s - 1) * m + 1) * ((s - 1) * m + 1) :=
            Nat.add_one_mul_choose_eq (s * m) ((s - 1) * m)
        _ = ((s - 1) * m + 1) * (s * m + 1).choose m := by rw [hsym, mul_comm]
    rw [← hmul] at hm1
    have hpos : 0 < s * m + 1 := Nat.succ_pos _
    have hm2 : (s * m + 1) * (Nat.raneyCatalan s m * ((s - 1) * m + 1)) =
        (s * m + 1) * (s * m).choose m := by
      calc
        (s * m + 1) * (Nat.raneyCatalan s m * ((s - 1) * m + 1))
          = ((s - 1) * m + 1) * ((s * m + 1) * Nat.raneyCatalan s m) := by ring
        _ = (s * m + 1) * (s * m).choose m := hm1.symm
    have hnat' := Nat.eq_of_mul_eq_mul_left hpos hm2
    simpa [mul_comm] using hnat'
  have hle : Nat.raneyCatalan s m ≤ (s * m).choose m := by
    calc
      Nat.raneyCatalan s m = 1 * Nat.raneyCatalan s m := (one_mul _).symm
      _ ≤ ((s - 1) * m + 1) * Nat.raneyCatalan s m :=
          Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)
      _ = (s * m).choose m := hnat
  exact (Nat.cast_le.mpr hle).trans (choose_mul_le_inv_zetaC_pow hs m)

/-- The real power series corresponding to `USeries s`. -/
noncomputable def USeriesR (s : ℕ) : ℝ⟦X⟧ :=
  (USeries s).map (Int.castRingHom ℝ)

/-- The complex power series corresponding to `USeries s`. -/
noncomputable def USeriesC (s : ℕ) : ℂ⟦X⟧ :=
  (USeries s).map (Int.castRingHom ℂ)

/-- Unfolding identity for `USeriesR`. -/
theorem USeriesR_def (s : ℕ) : USeriesR s = (USeries s).map (Int.castRingHom ℝ) :=
  rfl

/-- Unfolding identity for `USeriesC`. -/
theorem USeriesC_def (s : ℕ) : USeriesC s = (USeries s).map (Int.castRingHom ℂ) :=
  rfl

/-- Coefficient of `USeriesR s` at `n` is `(raneyCoeff s 1 n : ℝ)`. -/
@[simp]
theorem coeff_USeriesR (s n : ℕ) :
    PowerSeries.coeff n (USeriesR s) = (raneyCoeff s 1 n : ℝ) := by
  rw [USeriesR_def, PowerSeries.coeff_map, Int.coe_castRingHom, raneyCoeff_def, USeriesPow_one]

/-- Coefficient of `USeriesC s` at `n` is `(raneyCoeff s 1 n : ℂ)`. -/
@[simp]
theorem coeff_USeriesC (s n : ℕ) :
    PowerSeries.coeff n (USeriesC s) = (raneyCoeff s 1 n : ℂ) := by
  rw [USeriesC_def, PowerSeries.coeff_map, Int.coe_castRingHom, raneyCoeff_def, USeriesPow_one]

/-- `USeriesR s` has nonnegative coefficients. -/
instance instHasNonnegCoeffsUSeriesR (s : ℕ) : PowerSeries.HasNonnegCoeffs (USeriesR s) := by
  rw [PowerSeries.hasNonnegCoeffs_iff]
  intro n
  rw [coeff_USeriesR, raneyCoeff_one_left, Int.cast_natCast]
  positivity

/-- `USeriesC s` is the complexification of `USeriesR s`. -/
theorem USeriesC_eq_map_ofReal (s : ℕ) :
    USeriesC s = (USeriesR s).map (algebraMap ℝ ℂ) := by
  ext n
  simp

/-- `USeriesR s` has bounded Gauss norm at radius `zetaC s` (`2 ≤ s`). -/
theorem hasGaussNorm_USeriesR {s : ℕ} (hs : 2 ≤ s) :
    (USeriesR s).HasGaussNorm norm (zetaC s) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [coeff_USeriesR, Real.norm_of_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)]
  have hbd := raneyCoeff_one_le_inv_zetaC_pow hs n
  have hzc : 0 < zetaC s := zetaC_pos hs
  calc
    (raneyCoeff s 1 n : ℝ) * zetaC s ^ n
      ≤ (zetaC s)⁻¹ ^ n * zetaC s ^ n := by gcongr
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hzc.ne', one_pow]

/-- `USeriesR s` lies on the open disc of radius `zetaC s`. -/
theorem onOpenDisc_USeriesR {s : ℕ} (hs : 2 ≤ s) :
    (USeriesR s).OnOpenDisc (zetaC s) :=
  (hasGaussNorm_USeriesR hs).onOpenDisc

/-- `USeriesC s` lies on the open disc of radius `zetaC s`. -/
theorem onOpenDisc_USeriesC {s : ℕ} (hs : 2 ≤ s) :
    (USeriesC s).OnOpenDisc (zetaC s) := by
  rw [USeriesC_eq_map_ofReal]
  exact (onOpenDisc_USeriesR hs).map_ofReal

/-- Every integer power `(USeriesPow s p).map (Int.castRingHom ℂ)` lies on the open disc
of radius `zetaC s` for `2 ≤ s`. -/
theorem onOpenDisc_USeriesPowC {s : ℕ} (hs : 2 ≤ s) (p : ℤ) :
    ((USeriesPow s p).map (Int.castRingHom ℂ)).OnOpenDisc (zetaC s) := by
  have hs1 : 1 ≤ s := by omega
  have h1 : (USeriesPow s 1).map (Int.castRingHom ℂ) = USeriesC s := by
    rw [USeriesPow_one, USeriesC_def]
  have hm1 : ((USeriesPow s (-1)).map (Int.castRingHom ℂ)).OnOpenDisc (zetaC s) := by
    rw [USeriesPow_neg_one hs1, map_sub, map_one, map_mul, PowerSeries.map_X, map_pow,
      ← USeriesC_def]
    exact PowerSeries.onOpenDisc_one.sub
      (PowerSeries.onOpenDisc_X.mul ((onOpenDisc_USeriesC hs).pow (s - 1)))
  induction p using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [USeriesPow_add, map_mul, h1]
    exact ih.mul (onOpenDisc_USeriesC hs)
  | pred n ih =>
    have hsub : -(n : ℤ) - 1 = -(n : ℤ) + (-1) := rfl
    rw [hsub, USeriesPow_add, map_mul]
    exact ih.mul hm1

/-- The complex analytic function $U(t) := \sum_{n=0}^{\infty} R_{s,1}(n) t^n$ (evaluated at
$t = \zeta x^s$). -/
noncomputable def UFunc (s : ℕ) (t : ℂ) : ℂ :=
  (USeriesC s).evalAt t

/-- Unfolding identity for `UFunc`. -/
theorem UFunc_def (s : ℕ) (t : ℂ) : UFunc s t = (USeriesC s).evalAt t :=
  rfl

/-- Value of `UFunc s` at `0` is `1`. -/
@[simp, grind =]
theorem UFunc_zero (s : ℕ) : UFunc s 0 = 1 := by
  rw [UFunc_def, PowerSeries.evalAt_def]
  have h0 : (0 : ℂ) = 0 • (1 : ℂ) := by simp
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Convergent power-series expansion of `UFunc s t` on the open disc `‖t‖ < zetaC s`. -/
theorem hasSum_UFunc {s : ℕ} (hs : 2 ≤ s) {t : ℂ} (ht : ‖t‖ < zetaC s) :
    HasSum (fun n : ℕ ↦ (raneyCoeff s 1 n : ℂ) * t ^ n) (UFunc s t) := by
  have hsum : Summable fun n : ℕ ↦ (raneyCoeff s 1 n : ℂ) * t ^ n := by
    have h0 := (onOpenDisc_USeriesC hs).summable_coeff_mul_pow ht
    simpa only [coeff_USeriesC] using h0
  rw [UFunc_def, PowerSeries.evalAt_def]
  have heq : (∑' n : ℕ, PowerSeries.coeff n (USeriesC s) • t ^ n) =
      ∑' n : ℕ, (raneyCoeff s 1 n : ℂ) * t ^ n := by
    refine tsum_congr fun n ↦ ?_
    rw [coeff_USeriesC, smul_eq_mul]
  rw [heq]
  exact hsum.hasSum

/-- Radius of convergence of `USeriesC s` is at least `zetaC s`. -/
theorem zetaC_le_radius_USeriesC {s : ℕ} (hs : 2 ≤ s) :
    ENNReal.ofReal (zetaC s) ≤ (USeriesC s).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (zetaC_pos hs).le]
  refine PowerSeries.le_radius_of_bound 1 fun n ↦ ?_
  rw [coeff_USeriesC, Complex.norm_intCast]
  have hnn : (0 : ℝ) ≤ (raneyCoeff s 1 n : ℝ) := by
    exact_mod_cast raneyCoeff_natCast_nonneg s 1 n
  have habs : |(raneyCoeff s 1 n : ℝ)| = (raneyCoeff s 1 n : ℝ) := abs_of_nonneg hnn
  rw [habs]
  change (raneyCoeff s 1 n : ℝ) * zetaC s ^ n ≤ 1
  calc
    (raneyCoeff s 1 n : ℝ) * zetaC s ^ n
      ≤ (zetaC s)⁻¹ ^ n * zetaC s ^ n :=
        mul_le_mul_of_nonneg_right (raneyCoeff_one_le_inv_zetaC_pow hs n)
          (pow_nonneg (zetaC_pos hs).le n)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (zetaC_ne_zero hs), one_pow]

/-- Analyticity of `UFunc s` on the open disk `Metric.ball 0 (zetaC s)` (`2 ≤ s`). -/
theorem analyticOnNhd_UFunc {s : ℕ} (hs : 2 ≤ s) :
    AnalyticOnNhd ℂ (UFunc s) (Metric.ball (0 : ℂ) (zetaC s)) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n (USeriesC s)
  have hrad : ENNReal.ofReal (zetaC s) ≤ p.radius := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ (USeriesC s)]
    exact zetaC_le_radius_USeriesC hs
  have hp_pos : 0 < p.radius := (ENNReal.ofReal_pos.mpr (zetaC_pos hs)).trans_le hrad
  have hsum : UFunc s = p.sum := funext fun z ↦ PowerSeries.evalAt_eq_ofScalarsSum (USeriesC s) z
  have hball : HasFPowerSeriesOnBall (UFunc s) p 0 (ENNReal.ofReal (zetaC s)) :=
    (hsum ▸ p.hasFPowerSeriesOnBall hp_pos).mono (ENNReal.ofReal_pos.mpr (zetaC_pos hs)) hrad
  simpa only [Metric.eball_ofReal] using hball.analyticOnNhd

/-- **Functional equation for $U(t)$ (`\label{prop:functional-eq}`):**
$U(t) = 1 + t U(t)^s$ on the open disk `‖t‖ < zetaC s`. -/
theorem UFunc_functional_eq {s : ℕ} (hs : 2 ≤ s) {t : ℂ} (ht : ‖t‖ < zetaC s) :
    UFunc s t = 1 + t * UFunc s t ^ s := by
  have hformal : USeriesC s = 1 + PowerSeries.X * USeriesC s ^ s := by
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (USeries_eq_one_add_X_mul_pow s)
    simpa only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow, ← USeriesC_def] using h0
  have hpow : ∀ k : ℕ, (USeriesC s ^ k).evalAt t = UFunc s t ^ k := by
    intro k
    rw [UFunc_def]
    induction k with
    | zero => simp [PowerSeries.evalAt_one]
    | succ k ih =>
      rw [pow_succ, (onOpenDisc_USeriesC hs).pow k |>.evalAt_mul (onOpenDisc_USeriesC hs) ht,
        ih, pow_succ]
  have hmul : (PowerSeries.X * USeriesC s ^ s).evalAt t = t * UFunc s t ^ s := by
    rw [PowerSeries.onOpenDisc_X.evalAt_mul ((onOpenDisc_USeriesC hs).pow s) ht,
      PowerSeries.evalAt_X, hpow s]
  have hadd : (1 + PowerSeries.X * USeriesC s ^ s).evalAt t = 1 + t * UFunc s t ^ s := by
    rw [PowerSeries.onOpenDisc_one.evalAt_add
        (PowerSeries.onOpenDisc_X.mul ((onOpenDisc_USeriesC hs).pow s)) ht,
      PowerSeries.evalAt_one, hmul]
  rw [UFunc_def]
  nth_rw 1 [hformal]
  exact hadd

/-- `UFunc s t ≠ 0` everywhere on the open disk `‖t‖ < zetaC s` (`2 ≤ s`). -/
theorem UFunc_ne_zero {s : ℕ} (hs : 2 ≤ s) {t : ℂ} (ht : ‖t‖ < zetaC s) :
    UFunc s t ≠ 0 := by
  intro h0
  have hfeq := UFunc_functional_eq hs ht
  rw [h0, zero_pow (by omega : s ≠ 0), mul_zero, add_zero] at hfeq
  exact zero_ne_one hfeq

/-- **Generating series for all integer powers $U(t)^p$ (`\label{eq:raney-generating}`):**
for `2 ≤ s`, every `p : ℤ`, and every `‖t‖ < zetaC s`,
$U(t)^p = \sum_{n=0}^\infty R_{s,p}(n) t^n$. -/
theorem UFunc_zpow_hasSum {s : ℕ} (hs : 2 ≤ s) (p : ℤ) {t : ℂ} (ht : ‖t‖ < zetaC s) :
    HasSum (fun n : ℕ ↦ (raneyCoeff s p n : ℂ) * t ^ n) (UFunc s t ^ p) := by
  have hdisc := onOpenDisc_USeriesPowC hs p
  have heval : ((USeriesPow s p).map (Int.castRingHom ℂ)).evalAt t = UFunc s t ^ p := by
    have hp_eq : ∀ q : ℤ, ((USeriesPow s q).map (Int.castRingHom ℂ)).evalAt t = UFunc s t ^ q := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [USeriesPow_add, map_mul,
          (onOpenDisc_USeriesPowC hs k).evalAt_mul (onOpenDisc_USeriesPowC hs 1) ht, ih,
          USeriesPow_one, ← USeriesC_def, ← UFunc_def, zpow_add₀ (UFunc_ne_zero hs ht), zpow_one]
      | pred k ih =>
        have hsub : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := rfl
        have hm1 : ((USeriesPow s (-1)).map (Int.castRingHom ℂ)).evalAt t = (UFunc s t)⁻¹ := by
          apply mul_left_cancel₀ (UFunc_ne_zero hs ht)
          rw [mul_inv_cancel₀ (UFunc_ne_zero hs ht), UFunc_def,
            ← (onOpenDisc_USeriesC hs).evalAt_mul (onOpenDisc_USeriesPowC hs (-1)) ht,
            USeriesC_def, ← USeriesPow_one s, ← map_mul, ← USeriesPow_add]
          simp
        rw [hsub, USeriesPow_add, map_mul,
          (onOpenDisc_USeriesPowC hs (-(k : ℤ))).evalAt_mul (onOpenDisc_USeriesPowC hs (-1)) ht,
          ih, hm1, ← zpow_neg_one, ← zpow_add₀ (UFunc_ne_zero hs ht)]
    exact hp_eq p
  have hsum : Summable fun n : ℕ ↦ (raneyCoeff s p n : ℂ) * t ^ n := by
    have h0 := hdisc.summable_coeff_mul_pow ht
    simpa only [PowerSeries.coeff_map, Int.coe_castRingHom, raneyCoeff_def] using h0
  rw [← heval, PowerSeries.evalAt_def]
  have heq : (∑' n : ℕ, PowerSeries.coeff n ((USeriesPow s p).map (Int.castRingHom ℂ)) • t ^ n) =
      ∑' n : ℕ, (raneyCoeff s p n : ℂ) * t ^ n := by
    refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, raneyCoeff_def, smul_eq_mul]
  rw [heq]
  exact hsum.hasSum

/-- Value of `UFunc s` on real inputs `t : ℝ` is real, namely `(USeriesR s).evalAt t`. -/
theorem UFunc_ofReal (s : ℕ) (t : ℝ) :
    UFunc s (t : ℂ) = (((USeriesR s).evalAt t : ℝ) : ℂ) := by
  rw [UFunc_def, USeriesC_eq_map_ofReal, PowerSeries.evalAt_map_algebraMap,
    PowerSeries.evalAt_complex_ofReal]

/-- On `0 ≤ t < zetaC s`, `1 ≤ UFunc s t` as real numbers. -/
theorem one_le_USeriesR_evalAt {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < zetaC s) :
    1 ≤ (USeriesR s).evalAt t := by
  have hnorm : ‖t‖ < zetaC s := by rwa [Real.norm_of_nonneg ht0]
  have hsum := (onOpenDisc_USeriesR hs).hasSum_evalAt hnorm
  have h0 : (1 : ℝ) = PowerSeries.coeff 0 (USeriesR s) • t ^ 0 := by simp
  rw [h0, ← hsum.tsum_eq]
  exact hsum.summable.le_tsum 0 fun n _ ↦
    smul_nonneg (PowerSeries.coeff_nonneg (USeriesR s) n) (pow_nonneg ht0 n)

/-- The normalized inverse branch $w(z) = \frac{z}{r} U\bigl(\frac{a}{r} (\frac{r}{z})^s\bigr)^{-1}$
to the conformal map $f(w) = r w + a w^{1-s}$. -/
noncomputable def wInv (s : ℕ) (r a z : ℂ) : ℂ :=
  (z / r) * (UFunc s ((a / r) * (r / z) ^ s))⁻¹

/-- Unfolding identity for `wInv`. -/
theorem wInv_def (s : ℕ) (r a z : ℂ) :
    wInv s r a z = (z / r) * (UFunc s ((a / r) * (r / z) ^ s))⁻¹ :=
  rfl

/-- **Algebraic equivalence for the functional equation (`\label{prop:functional-eq}`):**
for `r ≠ 0`, `z ≠ 0`, `U ≠ 0`, `w = (z / r) * U⁻¹`, $f(w) = z$ iff $U = 1 + (a/r)(r/z)^s U^s$. -/
theorem conformalMap_eq_iff_U_eq {r a z U : ℂ} (s : ℕ) (hr : r ≠ 0) (hz : z ≠ 0) (hU : U ≠ 0) :
    conformalMap r a s ((z / r) * U⁻¹) = z ↔
      U = 1 + (a / r) * (r / z) ^ s * U ^ s := by
  have hw : (z / r) * U⁻¹ ≠ 0 := mul_ne_zero (div_ne_zero hz hr) (inv_ne_zero hU)
  have hprod : conformalMap r a s ((z / r) * U⁻¹) =
      z * U⁻¹ * (1 + (a / r) * (r / z) ^ s * U ^ s) := by
    rw [conformalMap_def, zpow_sub₀ hw, zpow_one, zpow_natCast, mul_pow, inv_pow, div_pow,
      div_pow]
    field_simp [hr, hz, hU]
  rw [hprod]
  have hzU : z * U⁻¹ ≠ 0 := mul_ne_zero hz (inv_ne_zero hU)
  constructor
  · intro h
    have h' : z * U⁻¹ * (1 + (a / r) * (r / z) ^ s * U ^ s) = z * U⁻¹ * U := by
      rw [h]
      field_simp [hU]
    exact (mul_left_cancel₀ hzU h').symm
  · intro h
    rw [← h]
    field_simp [hU]

/-- **Inverse branch property and normalization at infinity (`\label{prop:functional-eq}`):**
for `2 ≤ s`, `r ≠ 0`, `z ≠ 0` with `‖(a/r) * (r/z)^s‖ < zetaC s`, `wInv s r a z` satisfies
$f(w(z)) = z$. -/
theorem wInv_functional_eq {s : ℕ} (hs : 2 ≤ s) {r a z : ℂ} (hr : r ≠ 0) (hz : z ≠ 0)
    (ht : ‖(a / r) * (r / z) ^ s‖ < zetaC s) :
    conformalMap r a s (wInv s r a z) = z := by
  rw [wInv_def]
  exact (conformalMap_eq_iff_U_eq s hr hz (UFunc_ne_zero hs ht)).mpr (UFunc_functional_eq hs ht)

/-- Normalization at infinity: `wInv s r a z / (z / r) → 1` along `Bornology.cobounded ℂ`. -/
theorem tendsto_wInv_div_cobounded {s : ℕ} (hs : 2 ≤ s) {r a : ℂ} (hr : r ≠ 0) :
    Tendsto (fun z : ℂ ↦ wInv s r a z / (z / r)) (Bornology.cobounded ℂ) (𝓝 1) := by
  have harg : Tendsto (fun z : ℂ ↦ (a / r) * (r / z) ^ s) (Bornology.cobounded ℂ) (𝓝 0) := by
    have hinv : Tendsto (fun z : ℂ ↦ r / z) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.mul (Filter.tendsto_inv₀_cobounded (α := ℂ))
    have hpow : Tendsto (fun z : ℂ ↦ (r / z) ^ s) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa only [zero_pow (by omega : s ≠ 0)] using hinv.pow s
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have hcont : ContinuousAt (fun t : ℂ ↦ (UFunc s t)⁻¹) 0 := by
    have hU : ContinuousAt (UFunc s) 0 :=
      (analyticOnNhd_UFunc hs (0 : ℂ) (Metric.mem_ball_self (zetaC_pos hs))).continuousAt
    exact hU.inv₀ (by rw [UFunc_zero]; exact one_ne_zero)
  have hlim : Tendsto (fun z : ℂ ↦ (UFunc s ((a / r) * (r / z) ^ s))⁻¹)
      (Bornology.cobounded ℂ) (𝓝 1) := by
    have h1 : (UFunc s 0)⁻¹ = 1 := by simp
    exact h1 ▸ hcont.tendsto.comp harg
  refine hlim.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
  rw [wInv_def, mul_div_cancel_left₀ _ (div_ne_zero hz hr)]

/-- **Powers of the inverse map (`\label{lem:inverse-powers}`):**
for `2 ≤ s`, `p : ℕ`, `r a z : ℂ`, `ζ = a / r`, `x = r / z` with `‖ζ * x^s‖ < zetaC s`,
$w(z)^{-p} = x^p U(\zeta x^s)^p = \sum_{m=0}^\infty R_{s,p}(m) \zeta^m x^{p + m s}$. -/
theorem wInv_zpow_neg_hasSum {s : ℕ} (hs : 2 ≤ s) (p : ℕ) {r a z : ℂ}
    (ht : ‖(a / r) * (r / z) ^ s‖ < zetaC s) :
    (wInv s r a z) ^ (-(p : ℤ)) =
        (r / z) ^ p * UFunc s ((a / r) * (r / z) ^ s) ^ p ∧
      HasSum (fun m : ℕ ↦
          (raneyCoeff s p m : ℂ) * (a / r) ^ m * (r / z) ^ (p + m * s))
        ((wInv s r a z) ^ (-(p : ℤ))) := by
  have hw_eq : (wInv s r a z) ^ (-(p : ℤ)) =
      (r / z) ^ p * UFunc s ((a / r) * (r / z) ^ s) ^ p := by
    rw [wInv_def, zpow_neg, zpow_natCast, ← inv_pow, mul_inv, inv_div, inv_inv, mul_pow]
  refine ⟨hw_eq, ?_⟩
  rw [hw_eq]
  have hhas := (UFunc_zpow_hasSum hs p ht).mul_left ((r / z) ^ p)
  rw [zpow_natCast] at hhas
  refine hhas.congr_fun fun m ↦ ?_
  rw [mul_pow, ← pow_mul, mul_comm s m]
  ring

end AnalyticU

end Papers.arxiv_2603_23424
