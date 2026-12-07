module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_05804.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Feller One-Allele Poisson–Gamma Mixture, Laplace Transform, and Single-Ancestor Limit

This module formalizes the one-allele Feller Poisson–Gamma mixture probability measures,
exponentially scaled densities, exact Laplace transforms, one-allele characteristic/LT-PDE
equations, and single-ancestor survival limit for Conrad J. Burden, *Multi-type branching
diffusions with small mutation rates* (`arXiv:2610.05804`), under standard Lean axioms.

## Main declarations

* `fellerMixtureTerm`, `fellerContDensity`,
  `fellerMeasure`, `isProbabilityMeasure_fellerMeasure`:
  Feller's Poisson–Gamma mixture density and probability measure on `ℝ`.
* `scaledFellerContDensity`, `scaledFellerMeasure`,
  `scaledFellerMeasure_eq_map`, `scaledFellerLimitContDensity`,
  `scaledFellerLimitMeasure`: exponentially scaled Feller law
  $Z(t) = e^{-\alpha t} X(t)$, pushforward from `fellerMeasure`, and supercritical $t = \infty$
  limit law.
* `zetaOneAllele`, `zetaOneAlleleLimit`,
  `integral_exp_neg_scaledFellerMeasure`,
  `integral_exp_neg_scaledFellerLimitMeasure`,
  `hasDerivAt_charOneAllele`, `hasDerivAt_zetaOneAllele_pde`:
  exact 1-allele Laplace transforms, characteristic curve solution, and LT PDE.
* `oneAncestorOneAlleleDensity`,
  `tendsto_oneAncestorOneAlleleDensity`,
  `integral_exp_neg_oneAncestorOneAlleleDensity`: single-ancestor conditional
  survival density, $x_0 \to 0^+$ limit, and exact Laplace transform $(1 + \phi / \mu(t))^{-1}$.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 2, Section 3.1:
  all declarations above.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2610_05804

open ProbabilityTheory

section FellerOneAllele

/-- Continuous Poisson–Gamma mixture density term for $X(t)$
at index `l : ℕ` (corresponding to `l + 1` founders). -/
noncomputable def fellerMixtureTerm (x₀ μ β x : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-x₀ * μ) * (x₀ * μ) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ) *
    (x ^ l / (β ^ (l + 1) * ((l ! : ℕ) : ℝ)) * Real.exp (-x / β))

/-- Pointwise evaluation of `fellerMixtureTerm`. -/
@[simp, grind =] theorem fellerMixtureTerm_apply (x₀ μ β x : ℝ) (l : ℕ) :
    fellerMixtureTerm x₀ μ β x l =
      Real.exp (-x₀ * μ) * (x₀ * μ) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ) *
        (x ^ l / (β ^ (l + 1) * ((l ! : ℕ) : ℝ)) * Real.exp (-x / β)) := by rfl

/-- Continuous part of Feller's Poisson–Gamma mixture density
on `(0, ∞)` (zero on `x ≤ 0`). -/
noncomputable def fellerContDensity (α x₀ t x : ℝ) : ℝ :=
  if 0 < x then ∑' l : ℕ, fellerMixtureTerm x₀ (fellerMu α t) (fellerBeta α t) x l else 0

/-- Definitional expansion of `fellerContDensity`. -/
theorem fellerContDensity_def (α x₀ t x : ℝ) :
    fellerContDensity α x₀ t x =
      if 0 < x then ∑' l : ℕ, fellerMixtureTerm x₀ (fellerMu α t) (fellerBeta α t) x l else 0 := by
  rfl

/-- Evaluation of `fellerContDensity` for `0 < x`. -/
@[simp, grind =] theorem fellerContDensity_of_pos (α x₀ t : ℝ) {x : ℝ} (hx : 0 < x) :
    fellerContDensity α x₀ t x =
      ∑' l : ℕ, fellerMixtureTerm x₀ (fellerMu α t) (fellerBeta α t) x l := by
  simp [fellerContDensity_def, hx]

/-- Vanishing of `fellerContDensity` for `x ≤ 0`. -/
@[simp, grind =] theorem fellerContDensity_of_nonpos (α x₀ t : ℝ) {x : ℝ} (hx : x ≤ 0) :
    fellerContDensity α x₀ t x = 0 := by
  simp [fellerContDensity_def, hx]

private lemma fellerMixtureTerm_nonneg {x₀ μ β x : ℝ} (hx₀ : 0 ≤ x₀) (hμ : 0 ≤ μ)
    (hβ : 0 ≤ β) (hx : 0 ≤ x) (l : ℕ) : 0 ≤ fellerMixtureTerm x₀ μ β x l := by
  rw [fellerMixtureTerm_apply]; positivity

private lemma summable_fellerMixtureTerm {x₀ μ β x : ℝ} (hβ : 0 < β) :
    Summable (fellerMixtureTerm x₀ μ β x) := by
  have hmaj : Summable (fun l : ℕ ↦
      |Real.exp (-x₀ * μ) * (x₀ * μ / β) * Real.exp (-x / β)| *
        (|x₀ * μ * x / β| ^ l / ((l ! : ℕ) : ℝ))) :=
    (by simpa using (NormedSpace.expSeries_div_hasSum_exp |x₀ * μ * x / β|).summable :
      Summable fun l : ℕ ↦ |x₀ * μ * x / β| ^ l / ((l ! : ℕ) : ℝ)).mul_left _
  have hbound : ∀ l : ℕ, ‖fellerMixtureTerm x₀ μ β x l‖ ≤
      |Real.exp (-x₀ * μ) * (x₀ * μ / β) * Real.exp (-x / β)| *
        (|x₀ * μ * x / β| ^ l / ((l ! : ℕ) : ℝ)) := fun l ↦ by
    have hfac : (l + 1)! = (l + 1) * l ! := Nat.factorial_succ l
    have heq : fellerMixtureTerm x₀ μ β x l =
        (Real.exp (-x₀ * μ) * (x₀ * μ / β) * Real.exp (-x / β) *
          ((x₀ * μ * x / β) ^ l / ((l ! : ℕ) : ℝ))) /
            (((l : ℝ) + 1) * ((l ! : ℕ) : ℝ)) := by
      rw [fellerMixtureTerm_apply, hfac]; push_cast
      rw [pow_succ (x₀ * μ) l, pow_succ β l, div_pow, mul_pow, mul_pow, mul_pow x₀ μ l]
      have hβ0 : β ≠ 0 := hβ.ne'; have hl0 : ((l ! : ℕ) : ℝ) ≠ 0 := by positivity
      have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [heq, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((l : ℝ) + 1) * ((l ! : ℕ) : ℝ))]
    have hden1 : (1 : ℝ) ≤ ((l : ℝ) + 1) * ((l ! : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_pos l
      have h2 : (1 : ℝ) ≤ ((l ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos l
      nlinarith
    refine (div_le_self (abs_nonneg _) hden1).trans ?_
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((l ! : ℕ) : ℝ))]
  exact Summable.of_norm_bounded hmaj hbound

/-- Summability of the Poisson–Gamma series defining `fellerContDensity α x₀ t x` for `0 < t`. -/
theorem summable_fellerMixtureTerm_of_pos (α x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fellerMixtureTerm x₀ (fellerMu α t) (fellerBeta α t) x) :=
  summable_fellerMixtureTerm (fellerBeta_pos α ht)

private lemma measurable_fellerMixtureTerm (x₀ μ β : ℝ) (l : ℕ) :
    Measurable (fun x ↦ fellerMixtureTerm x₀ μ β x l) := by
  simp only [fellerMixtureTerm_apply]; fun_prop

/-- Measurability of `x ↦ fellerContDensity α x₀ t x`. -/
@[fun_prop] theorem measurable_fellerContDensity (α x₀ t : ℝ) :
    Measurable (fellerContDensity α x₀ t) :=
  Measurable.ite measurableSet_Ioi
    (Measurable.tsum fun l ↦ measurable_fellerMixtureTerm x₀ (fellerMu α t) (fellerBeta α t) l)
    measurable_const

/-- Nonnegativity of `fellerContDensity α x₀ t x` for `0 ≤ x₀` and `0 < t`. -/
theorem fellerContDensity_nonneg (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t) (x : ℝ) :
    0 ≤ fellerContDensity α x₀ t x := by
  by_cases hx : 0 < x
  · rw [fellerContDensity_of_pos _ _ _ hx]
    exact tsum_nonneg fun l ↦
      fellerMixtureTerm_nonneg hx₀ (fellerMu_pos α ht).le (fellerBeta_pos α ht).le hx.le l
  · rw [fellerContDensity_of_nonpos _ _ _ (not_lt.mp hx)]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-(r * x))) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ (a - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun y ↦ Real.exp (-y) * y ^ (a - 1)) 0 hr).mpr
      (by simpa [mul_zero] using h1)
  have h3 : IntegrableOn (fun x : ℝ ↦ r ^ (1 - a) * (Real.exp (-(r * x)) * (r * x) ^ (a - 1)))
      (Set.Ioi 0) := Integrable.const_mul h2 (r ^ (1 - a))
  refine h3.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.mul_rpow hr.le (le_of_lt hx)]
  calc r ^ (1 - a) * (Real.exp (-(r * x)) * (r ^ (a - 1) * x ^ (a - 1)))
    _ = (r ^ (1 - a) * r ^ (a - 1)) * (x ^ (a - 1) * Real.exp (-(r * x))) := by ring
    _ = x ^ (a - 1) * Real.exp (-(r * x)) := by
        rw [← Real.rpow_add hr, show (1 - a) + (a - 1) = 0 by ring, Real.rpow_zero, one_mul]

private lemma integrableOn_fellerMixtureTerm_exp (x₀ μ β phi : ℝ) (hβ : 0 < β) (hphi : 0 ≤ phi)
    (l : ℕ) :
    IntegrableOn (fun x ↦ Real.exp (-phi * x) * fellerMixtureTerm x₀ μ β x l) (Set.Ioi 0) := by
  have hrate : 0 < phi + β⁻¹ := add_pos_of_nonneg_of_pos hphi (inv_pos.mpr hβ)
  have hfun : (fun x : ℝ ↦ Real.exp (-phi * x) * fellerMixtureTerm x₀ μ β x l) =
      fun x : ℝ ↦ (Real.exp (-x₀ * μ) * (x₀ * μ) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ) /
          (β ^ (l + 1) * ((l ! : ℕ) : ℝ))) *
        (x ^ ((l + 1 : ℝ) - 1) * Real.exp (-((phi + β⁻¹) * x))) := by
    ext x; rw [fellerMixtureTerm_apply, show (l + 1 : ℝ) - 1 = (l : ℝ) by ring, Real.rpow_natCast,
      show -((phi + β⁻¹) * x) = (-phi * x) + (-x / β) by ring, Real.exp_add]; ring
  rw [hfun]
  exact Integrable.const_mul
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < l + 1) hrate) _

private lemma integral_fellerMixtureTerm_exp (x₀ μ β phi : ℝ) (hβ : 0 < β) (hphi : 0 ≤ phi)
    (l : ℕ) :
    ∫ x in Set.Ioi 0, Real.exp (-phi * x) * fellerMixtureTerm x₀ μ β x l =
      Real.exp (-x₀ * μ) * ((x₀ * μ / (1 + phi * β)) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ)) := by
  have hrate : 0 < phi + β⁻¹ := add_pos_of_nonneg_of_pos hphi (inv_pos.mpr hβ)
  have hfun : (fun x : ℝ ↦ Real.exp (-phi * x) * fellerMixtureTerm x₀ μ β x l) =
      fun x : ℝ ↦ (Real.exp (-x₀ * μ) * (x₀ * μ) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ) /
          (β ^ (l + 1) * ((l ! : ℕ) : ℝ))) *
        (x ^ ((l + 1 : ℝ) - 1) * Real.exp (-((phi + β⁻¹) * x))) := by
    ext x; rw [fellerMixtureTerm_apply, show (l + 1 : ℝ) - 1 = (l : ℝ) by ring, Real.rpow_natCast,
      show -((phi + β⁻¹) * x) = (-phi * x) + (-x / β) by ring, Real.exp_add]; ring
  rw [hfun, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < l + 1) hrate]
  have hgam : Real.Gamma ((l : ℝ) + 1) = ((l ! : ℕ) : ℝ) := Real.Gamma_nat_eq_factorial l
  rw [show (l + 1 : ℝ) = ((l + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    show ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 by push_cast; rfl, hgam]
  have hden : 1 + phi * β ≠ 0 := by positivity
  have hrate_eq : (1 / (phi + β⁻¹)) ^ (l + 1) / β ^ (l + 1) =
      (1 / (1 + phi * β)) ^ (l + 1) := by rw [← div_pow]; congr 1; field_simp; ring
  have hl : ((l ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hl1 : (((l + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  calc Real.exp (-x₀ * μ) * (x₀ * μ) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ) /
        (β ^ (l + 1) * ((l ! : ℕ) : ℝ)) *
        ((1 / (phi + β⁻¹)) ^ (l + 1) * ((l ! : ℕ) : ℝ))
    _ = Real.exp (-x₀ * μ) * ((x₀ * μ) ^ (l + 1) *
          ((1 / (phi + β⁻¹)) ^ (l + 1) / β ^ (l + 1)) / (((l + 1)! : ℕ) : ℝ)) := by
        field_simp
    _ = Real.exp (-x₀ * μ) * ((x₀ * μ / (1 + phi * β)) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ)) := by
        rw [hrate_eq, div_pow, one_pow, mul_one_div, div_pow]

private lemma hasSum_exp_sub_one (r : ℝ) :
    HasSum (fun l : ℕ ↦ r ^ (l + 1) / (((l + 1)! : ℕ) : ℝ)) (Real.exp r - 1) := by
  have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ r ^ n / ((n ! : ℕ) : ℝ))).mpr
    (NormedSpace.expSeries_div_hasSum_exp r)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun fun l ↦ by rw [add_comm]

private lemma lintegral_fellerMixture_exp {x₀ μ β phi : ℝ} (hx₀ : 0 ≤ x₀) (hμ : 0 ≤ μ)
    (hβ : 0 < β) (hphi : 0 ≤ phi) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal
        (Real.exp (-phi * x) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β x l) =
      ENNReal.ofReal (Real.exp (-x₀ * μ) * (Real.exp (x₀ * μ / (1 + phi * β)) - 1)) := by
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-phi * x) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β x l) =
      ∑' l : ℕ, ENNReal.ofReal (Real.exp (-phi * x) * fellerMixtureTerm x₀ μ β x l) := fun x hx ↦ by
    rw [← tsum_mul_left]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun l ↦ mul_nonneg (Real.exp_pos _).le (fellerMixtureTerm_nonneg hx₀ hμ hβ.le hx.le l))
      ((summable_fellerMixtureTerm hβ).mul_left _)
  rw [setLIntegral_congr_fun measurableSet_Ioi heq]
  have htsum := lintegral_tsum (μ := volume.restrict (Set.Ioi 0))
    (f := fun l x ↦ ENNReal.ofReal (Real.exp (-phi * x) * fellerMixtureTerm x₀ μ β x l))
    (fun l ↦ (((Real.measurable_exp.comp (measurable_const_mul (-phi))).mul
      (measurable_fellerMixtureTerm x₀ μ β l)).ennreal_ofReal.aemeasurable))
  rw [htsum]
  have hterm : ∀ l : ℕ,
      (∫⁻ x in Set.Ioi 0, ENNReal.ofReal (Real.exp (-phi * x) * fellerMixtureTerm x₀ μ β x l)) =
      ENNReal.ofReal (Real.exp (-x₀ * μ) *
        ((x₀ * μ / (1 + phi * β)) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ))) := fun l ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_fellerMixtureTerm_exp x₀ μ β phi hβ hphi l)
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun x hx ↦
        mul_nonneg (Real.exp_pos _).le (fellerMixtureTerm_nonneg hx₀ hμ hβ.le hx.le l)),
      integral_fellerMixtureTerm_exp x₀ μ β phi hβ hphi l]
  simp_rw [hterm]
  have hsum := (hasSum_exp_sub_one (x₀ * μ / (1 + phi * β))).mul_left (Real.exp (-x₀ * μ))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) hsum.summable, hsum.tsum_eq]

private lemma integrableOn_fellerMixture_exp {x₀ μ β phi : ℝ} (hx₀ : 0 ≤ x₀) (hμ : 0 ≤ μ)
    (hβ : 0 < β) (hphi : 0 ≤ phi) :
    IntegrableOn (fun x ↦ Real.exp (-phi * x) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β x l)
      (Set.Ioi 0) := by
  refine ⟨(((Real.measurable_exp.comp (measurable_const_mul (-phi))).mul
    (Measurable.tsum fun l ↦ measurable_fellerMixtureTerm x₀ μ β l))).aestronglyMeasurable, ?_⟩
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖Real.exp (-phi * x) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β x l‖ₑ =
      ENNReal.ofReal (Real.exp (-phi * x) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β x l) := fun x hx ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (tsum_nonneg fun l ↦ fellerMixtureTerm_nonneg hx₀ hμ hβ.le hx.le l))]
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi hnn,
    lintegral_fellerMixture_exp hx₀ hμ hβ hphi]
  exact ENNReal.ofReal_lt_top

private lemma integral_fellerMixture_exp {x₀ μ β phi : ℝ} (hx₀ : 0 ≤ x₀) (hμ : 0 ≤ μ)
    (hβ : 0 < β) (hphi : 0 ≤ phi) :
    ∫ x in Set.Ioi 0, Real.exp (-phi * x) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β x l =
      Real.exp (-x₀ * μ) * (Real.exp (x₀ * μ / (1 + phi * β)) - 1) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun x ↦ Real.exp (-phi * x) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β x l :=
    (ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun x hx ↦ mul_nonneg
      (Real.exp_pos _).le (tsum_nonneg fun l ↦ fellerMixtureTerm_nonneg hx₀ hμ hβ.le hx.le l)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (((Real.measurable_exp.comp (measurable_const_mul (-phi))).mul
      (Measurable.tsum fun l ↦ measurable_fellerMixtureTerm x₀ μ β l))).aestronglyMeasurable,
    lintegral_fellerMixture_exp hx₀ hμ hβ hphi, ENNReal.toReal_ofReal]
  have harg : 0 ≤ x₀ * μ / (1 + phi * β) := by positivity
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp harg))

/-- Feller's Poisson–Gamma mixture probability measure for $X(t)$: `ENNReal.ofReal (exp (-x₀ *
fellerMu α t)) • dirac 0 +
(volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (fellerContDensity α x₀ t x))`. -/
noncomputable def fellerMeasure (α x₀ t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) • Measure.dirac 0 +
    (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (fellerContDensity α x₀ t x))

/-- Definitional expansion of `fellerMeasure`. -/
theorem fellerMeasure_def (α x₀ t : ℝ) :
    fellerMeasure α x₀ t =
      ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) • Measure.dirac 0 +
        (volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (fellerContDensity α x₀ t x)) := by rfl

private lemma lintegral_fellerContDensity_Ioi (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (fellerContDensity α x₀ t x) =
      ENNReal.ofReal (1 - Real.exp (-x₀ * fellerMu α t)) := by
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (fellerContDensity α x₀ t x) =
      ENNReal.ofReal (Real.exp (-0 * x) *
        ∑' l : ℕ, fellerMixtureTerm x₀ (fellerMu α t) (fellerBeta α t) x l) := fun x hx ↦ by
    rw [fellerContDensity_of_pos _ _ _ hx]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioi heq,
    lintegral_fellerMixture_exp hx₀ (fellerMu_pos α ht).le (fellerBeta_pos α ht) le_rfl]
  congr 1; simp only [zero_mul, add_zero, div_one, mul_sub, mul_one, ← Real.exp_add]; ring_nf; simp

/-- For `0 ≤ x₀` and `0 < t`, `fellerMeasure α x₀ t` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_fellerMeasure (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t) :
    IsProbabilityMeasure (fellerMeasure α x₀ t) := by
  refine ⟨?_⟩
  rw [fellerMeasure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fellerContDensity_Ioi α hx₀ ht, ← ENNReal.ofReal_add (Real.exp_pos _).le]
  · simp
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hx₀) (fellerMu_pos α ht).le))

/-- Continuous part of the exponentially scaled Feller density $f_{\text{1-allele}}(t, z; x_0)$:
`exp (α * t) * fellerContDensity α x₀ t (z * exp (α * t))`. -/
noncomputable def scaledFellerContDensity (α x₀ t z : ℝ) : ℝ :=
  Real.exp (α * t) * fellerContDensity α x₀ t (z * Real.exp (α * t))

/-- Definitional expansion of `scaledFellerContDensity`. -/
theorem scaledFellerContDensity_def (α x₀ t z : ℝ) :
    scaledFellerContDensity α x₀ t z =
      Real.exp (α * t) * fellerContDensity α x₀ t (z * Real.exp (α * t)) := by rfl

/-- Evaluation of `scaledFellerContDensity` for `0 < t` and `0 < z` as the
explicit `μ(t)` series in Burden, matching `fellerMixtureTerm` with `β = μ⁻¹`.
-/
theorem scaledFellerContDensity_eq_series (α x₀ : ℝ) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    scaledFellerContDensity α x₀ t z =
      ∑' l : ℕ, Real.exp (-x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ (l + 1) /
        (((l + 1)! : ℕ) : ℝ) * (fellerMu α t ^ (l + 1) * z ^ l * Real.exp (-z * fellerMu α t) /
          ((l ! : ℕ) : ℝ)) := by
  have hz_pos : 0 < z * Real.exp (α * t) := mul_pos hz (Real.exp_pos _)
  rw [scaledFellerContDensity_def, fellerContDensity_of_pos _ _ _ hz_pos, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  have hmul : fellerMu α t * fellerBeta α t = Real.exp (α * t) := fellerMu_mul_fellerBeta α ht
  have hβ : fellerBeta α t ≠ 0 := (fellerBeta_pos α ht).ne'
  have hexp : Real.exp (α * t) ≠ 0 := (Real.exp_pos _).ne'
  have heq1 : -(z * Real.exp (α * t)) / fellerBeta α t = -z * fellerMu α t := by
    rw [← hmul]; field_simp
  have heq2 : Real.exp (α * t) * ((z * Real.exp (α * t)) ^ l /
      (fellerBeta α t ^ (l + 1) * ((l ! : ℕ) : ℝ))) =
      fellerMu α t ^ (l + 1) * z ^ l / ((l ! : ℕ) : ℝ) := by
    calc Real.exp (α * t) * ((z * Real.exp (α * t)) ^ l /
          (fellerBeta α t ^ (l + 1) * ((l ! : ℕ) : ℝ)))
      _ = (Real.exp (α * t)) ^ (l + 1) * z ^ l /
            (fellerBeta α t ^ (l + 1) * ((l ! : ℕ) : ℝ)) := by
          rw [mul_pow, pow_succ (Real.exp (α * t)) l]; ring
      _ = (fellerMu α t * fellerBeta α t) ^ (l + 1) * z ^ l /
            (fellerBeta α t ^ (l + 1) * ((l ! : ℕ) : ℝ)) := by rw [hmul]
      _ = fellerMu α t ^ (l + 1) * z ^ l / ((l ! : ℕ) : ℝ) := by rw [mul_pow]; field_simp
  rw [fellerMixtureTerm_apply]
  calc Real.exp (α * t) * (Real.exp (-x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ (l + 1) /
          (((l + 1)! : ℕ) : ℝ) * ((z * Real.exp (α * t)) ^ l / (fellerBeta α t ^ (l + 1) *
          ((l ! : ℕ) : ℝ)) * Real.exp (-(z * Real.exp (α * t)) / fellerBeta α t)))
    _ = Real.exp (-x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ) *
          (Real.exp (α * t) * ((z * Real.exp (α * t)) ^ l / (fellerBeta α t ^ (l + 1) *
          ((l ! : ℕ) : ℝ))) * Real.exp (-(z * Real.exp (α * t)) / fellerBeta α t)) := by ring
    _ = Real.exp (-x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ (l + 1) / (((l + 1)! : ℕ) : ℝ) *
          (fellerMu α t ^ (l + 1) * z ^ l * Real.exp (-z * fellerMu α t) /
          ((l ! : ℕ) : ℝ)) := by rw [heq1, heq2]; ring

/-- Scaled density expressed in `fellerMixtureTerm` coordinates with `β = (fellerMu α t)⁻¹`. -/
theorem scaledFellerContDensity_eq_tsum_inv (α x₀ : ℝ) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    scaledFellerContDensity α x₀ t z =
      ∑' l : ℕ, fellerMixtureTerm x₀ (fellerMu α t) (fellerMu α t)⁻¹ z l := by
  rw [scaledFellerContDensity_eq_series α x₀ ht hz]
  refine tsum_congr fun l ↦ ?_
  rw [fellerMixtureTerm_apply, inv_pow]
  have hμ : fellerMu α t ≠ 0 := (fellerMu_pos α ht).ne'
  have h1 : fellerMu α t ^ (l + 1) * z ^ l * Real.exp (-z * fellerMu α t) / ((l ! : ℕ) : ℝ) =
      z ^ l / ((fellerMu α t ^ (l + 1))⁻¹ * ((l ! : ℕ) : ℝ)) *
        Real.exp (-z / (fellerMu α t)⁻¹) := by rw [div_inv_eq_mul, neg_mul]; field_simp
  rw [h1]

/-- Measurability of `z ↦ scaledFellerContDensity α x₀ t z`. -/
@[fun_prop] theorem measurable_scaledFellerContDensity (α x₀ t : ℝ) :
    Measurable (scaledFellerContDensity α x₀ t) :=
  measurable_const.mul ((measurable_fellerContDensity α x₀ t).comp (measurable_id.mul_const _))

/-- Vanishing of `scaledFellerContDensity α x₀ t z` for `z ≤ 0`. -/
@[simp, grind =] theorem scaledFellerContDensity_of_nonpos (α x₀ t : ℝ) {z : ℝ} (hz : z ≤ 0) :
    scaledFellerContDensity α x₀ t z = 0 := by
  rw [scaledFellerContDensity_def, fellerContDensity_of_nonpos _ _ _
    (mul_nonpos_of_nonpos_of_nonneg hz (Real.exp_pos _).le), mul_zero]

/-- Probability measure for the exponentially scaled Feller diffusion
$Z(t) = e^{-\alpha t} X(t)$: `ENNReal.ofReal (exp (-x₀ * fellerMu α t)) •
dirac 0 + (volume.restrict (Ioi 0)).withDensity
(fun z ↦ ENNReal.ofReal (scaledFellerContDensity α x₀ t z))`. -/
noncomputable def scaledFellerMeasure (α x₀ t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) • Measure.dirac 0 +
    (volume.restrict (Set.Ioi 0)).withDensity
      (fun z ↦ ENNReal.ofReal (scaledFellerContDensity α x₀ t z))

/-- Definitional expansion of `scaledFellerMeasure`. -/
theorem scaledFellerMeasure_def (α x₀ t : ℝ) :
    scaledFellerMeasure α x₀ t =
      ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) • Measure.dirac 0 +
        (volume.restrict (Set.Ioi 0)).withDensity
          (fun z ↦ ENNReal.ofReal (scaledFellerContDensity α x₀ t z)) := by rfl

/-- Pushforward bridge from `fellerMeasure α x₀ t` to `scaledFellerMeasure α x₀ t`:
`scaledFellerMeasure α x₀ t = (fellerMeasure α x₀ t).map (fun x ↦ x * exp (-α * t))`. -/
theorem scaledFellerMeasure_eq_map (α x₀ t : ℝ) :
    scaledFellerMeasure α x₀ t = (fellerMeasure α x₀ t).map (fun x ↦ x * Real.exp (-α * t)) := by
  classical
  have hc_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
  have hc_inv : (Real.exp (-α * t))⁻¹ = Real.exp (α * t) := by rw [← Real.exp_neg]; congr 1; ring
  have hmeas : Measurable (fun x : ℝ ↦ x * Real.exp (-α * t)) := measurable_id.mul_const _
  ext s hs
  rw [Measure.map_apply hmeas hs, fellerMeasure_def, scaledFellerMeasure_def,
    add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (hmeas hs), Measure.dirac_apply' _ hs]
  have h0 : (0 : ℝ) ∈ (fun x ↦ x * Real.exp (-α * t)) ⁻¹' s ↔ (0 : ℝ) ∈ s := by simp
  rw [Set.indicator_apply, Set.indicator_apply, h0]
  congr 1
  rw [withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
    Measure.restrict_restrict hs, Measure.restrict_restrict (hmeas hs)]
  have hpre : (fun x ↦ x * Real.exp (-α * t)) ⁻¹' s ∩ Set.Ioi 0 =
      (fun z ↦ z * Real.exp (α * t)) '' (s ∩ Set.Ioi 0) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_image]
    constructor
    · rintro ⟨hx_s, hx_pos⟩
      refine ⟨x * Real.exp (-α * t), ⟨hx_s, mul_pos hx_pos hc_pos⟩, ?_⟩
      rw [mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, mul_one]
    · rintro ⟨z, ⟨hz_s, hz_pos⟩, rfl⟩
      refine ⟨?_, mul_pos hz_pos (Real.exp_pos _)⟩
      rwa [mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, mul_one]
  rw [hpre]
  have h_emb : MeasurableEmbedding (fun z : ℝ ↦ z * Real.exp (α * t)) :=
    (Homeomorph.mulRight₀ (Real.exp (α * t)) (Real.exp_pos _).ne').measurableEmbedding
  have h_emb_set := h_emb.lintegral_map (μ := volume.restrict (s ∩ Set.Ioi 0))
    (fun x ↦ ENNReal.ofReal (fellerContDensity α x₀ t x))
  have hmap_vol : Measure.map (fun z : ℝ ↦ z * Real.exp (α * t)) volume =
      ENNReal.ofReal (Real.exp (-α * t)) • volume := by
    rw [Real.map_volume_mul_right (Real.exp_pos _).ne', abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
      hc_inv.symm, inv_inv]
  have h_map_res :
      Measure.map (fun z : ℝ ↦ z * Real.exp (α * t)) (volume.restrict (s ∩ Set.Ioi 0)) =
      ENNReal.ofReal (Real.exp (-α * t)) •
        volume.restrict ((fun z : ℝ ↦ z * Real.exp (α * t)) '' (s ∩ Set.Ioi 0)) := by
    have hpre_eq : (fun z ↦ z * Real.exp (α * t)) ⁻¹'
        ((fun z ↦ z * Real.exp (α * t)) '' (s ∩ Set.Ioi 0)) = s ∩ Set.Ioi 0 :=
      Set.preimage_image_eq _ h_emb.injective
    calc Measure.map (fun z : ℝ ↦ z * Real.exp (α * t)) (volume.restrict (s ∩ Set.Ioi 0))
      _ = Measure.map (fun z : ℝ ↦ z * Real.exp (α * t))
            (volume.restrict ((fun z ↦ z * Real.exp (α * t)) ⁻¹'
              ((fun z ↦ z * Real.exp (α * t)) '' (s ∩ Set.Ioi 0)))) := by rw [hpre_eq]
      _ = (Measure.map (fun z ↦ z * Real.exp (α * t)) volume).restrict
            ((fun z ↦ z * Real.exp (α * t)) '' (s ∩ Set.Ioi 0)) :=
          (h_emb.restrict_map volume _).symm
      _ = ENNReal.ofReal (Real.exp (-α * t)) •
            volume.restrict ((fun z ↦ z * Real.exp (α * t)) '' (s ∩ Set.Ioi 0)) := by
          rw [hmap_vol, Measure.restrict_smul]
  have h1 : volume.restrict ((fun z ↦ z * Real.exp (α * t)) '' (s ∩ Set.Ioi 0)) =
      ENNReal.ofReal (Real.exp (α * t)) •
        (Measure.map (fun z ↦ z * Real.exp (α * t)) (volume.restrict (s ∩ Set.Ioi 0))) := by
    rw [h_map_res, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show α * t + -α * t = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_smul]
  rw [h1, lintegral_smul_measure, h_emb_set]
  change (∫⁻ a in s ∩ Set.Ioi 0, ENNReal.ofReal (scaledFellerContDensity α x₀ t a)) =
    ENNReal.ofReal (Real.exp (α * t)) *
      ∫⁻ a in s ∩ Set.Ioi 0, ENNReal.ofReal (fellerContDensity α x₀ t (a * Real.exp (α * t)))
  have hconst := lintegral_const_mul (ENNReal.ofReal (Real.exp (α * t)))
    ((measurable_fellerContDensity α x₀ t).comp h_emb.measurable).ennreal_ofReal
    (μ := volume.restrict (s ∩ Set.Ioi 0))
  have hconst' :
      ∫⁻ a in s ∩ Set.Ioi 0,
        ENNReal.ofReal (Real.exp (α * t)) *
          ENNReal.ofReal (fellerContDensity α x₀ t (a * Real.exp (α * t))) =
      ENNReal.ofReal (Real.exp (α * t)) *
        ∫⁻ a in s ∩ Set.Ioi 0, ENNReal.ofReal (fellerContDensity α x₀ t (a * Real.exp (α * t))) :=
    hconst
  rw [← hconst']
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun z _ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, scaledFellerContDensity_def]

/-- For `0 ≤ x₀` and `0 < t`, `scaledFellerMeasure α x₀ t` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_scaledFellerMeasure (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t) :
    IsProbabilityMeasure (scaledFellerMeasure α x₀ t) := by
  have hprob : IsProbabilityMeasure (fellerMeasure α x₀ t) :=
    isProbabilityMeasure_fellerMeasure α hx₀ ht
  rw [scaledFellerMeasure_eq_map α x₀ t]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob

/-- Supercritical (`0 < α`) large-time limit density for $Z(\infty)$ (Eq. (12), `t = ∞`
case), obtained by replacing `fellerMu α t` with `2 * α`. -/
noncomputable def scaledFellerLimitContDensity (α x₀ z : ℝ) : ℝ :=
  if 0 < z then ∑' l : ℕ, fellerMixtureTerm x₀ (2 * α) (2 * α)⁻¹ z l else 0

/-- Definitional expansion of `scaledFellerLimitContDensity`. -/
theorem scaledFellerLimitContDensity_def (α x₀ z : ℝ) :
    scaledFellerLimitContDensity α x₀ z =
      if 0 < z then ∑' l : ℕ, fellerMixtureTerm x₀ (2 * α) (2 * α)⁻¹ z l else 0 := by rfl

/-- Measurability of `z ↦ scaledFellerLimitContDensity α x₀ z`. -/
@[fun_prop] theorem measurable_scaledFellerLimitContDensity (α x₀ : ℝ) :
    Measurable (scaledFellerLimitContDensity α x₀) :=
  Measurable.ite measurableSet_Ioi
    (Measurable.tsum fun l ↦ measurable_fellerMixtureTerm x₀ (2 * α) (2 * α)⁻¹ l) measurable_const

/-- Supercritical (`0 < α`) large-time limit measure for $Z(\infty)$:
`ENNReal.ofReal (exp (-x₀ * (2 * α))) • dirac 0 + (volume.restrict (Ioi 0)).withDensity
(fun z ↦ ENNReal.ofReal (scaledFellerLimitContDensity α x₀ z))`. -/
noncomputable def scaledFellerLimitMeasure (α x₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-x₀ * (2 * α))) • Measure.dirac 0 +
    (volume.restrict (Set.Ioi 0)).withDensity
      (fun z ↦ ENNReal.ofReal (scaledFellerLimitContDensity α x₀ z))

/-- Definitional expansion of `scaledFellerLimitMeasure`. -/
theorem scaledFellerLimitMeasure_def (α x₀ : ℝ) :
    scaledFellerLimitMeasure α x₀ =
      ENNReal.ofReal (Real.exp (-x₀ * (2 * α))) • Measure.dirac 0 +
        (volume.restrict (Set.Ioi 0)).withDensity
          (fun z ↦ ENNReal.ofReal (scaledFellerLimitContDensity α x₀ z)) := by rfl

/-- For `0 < α` and `0 ≤ x₀`, `scaledFellerLimitMeasure α x₀` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_scaledFellerLimitMeasure {α x₀ : ℝ} (hα : 0 < α) (hx₀ : 0 ≤ x₀) :
    IsProbabilityMeasure (scaledFellerLimitMeasure α x₀) := by
  refine ⟨?_⟩
  rw [scaledFellerLimitMeasure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : ∀ z ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (scaledFellerLimitContDensity α x₀ z) =
      ENNReal.ofReal (Real.exp (-0 * z) *
        ∑' l : ℕ, fellerMixtureTerm x₀ (2 * α) (2 * α)⁻¹ z l) :=
    fun z (hz : 0 < z) ↦ by simp [scaledFellerLimitContDensity_def, hz]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq,
    lintegral_fellerMixture_exp hx₀ (by positivity) (by positivity) le_rfl,
    ← ENNReal.ofReal_add (Real.exp_pos _).le]
  · simp only [zero_mul, add_zero, div_one, mul_sub, mul_one, ← Real.exp_add]; ring_nf; simp
  · have harg : 0 ≤ x₀ * (2 * α) / (1 + 0 * (2 * α)⁻¹) := by positivity
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp harg))

/-- Exact 1-allele Laplace transform $\zeta_{\text{1-allele}}(t, \phi; x_0)$: `exp (-x₀ * φ / (1
+ φ / fellerMu α t))`. -/
noncomputable def zetaOneAllele (α x₀ t phi : ℝ) : ℝ :=
  Real.exp (-x₀ * phi / (1 + phi / fellerMu α t))

/-- Definitional expansion of `zetaOneAllele`. -/
theorem zetaOneAllele_def (α x₀ t phi : ℝ) :
    zetaOneAllele α x₀ t phi = Real.exp (-x₀ * phi / (1 + phi / fellerMu α t)) := by rfl

/-- Supercritical $t = \infty$ limit of the 1-allele Laplace transform:
`exp (-x₀ * φ / (1 + φ / (2 * α)))`. -/
noncomputable def zetaOneAlleleLimit (α x₀ phi : ℝ) : ℝ :=
  Real.exp (-x₀ * phi / (1 + phi / (2 * α)))

/-- Definitional expansion of `zetaOneAlleleLimit`. -/
theorem zetaOneAlleleLimit_def (α x₀ phi : ℝ) :
    zetaOneAlleleLimit α x₀ phi = Real.exp (-x₀ * phi / (1 + phi / (2 * α))) := by rfl

private lemma integral_mixture_measure_exp {x₀ μ β phi : ℝ} (hx₀ : 0 ≤ x₀) (hμ : 0 < μ)
    (hβ : β = μ⁻¹) (hphi : 0 ≤ phi) {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_eq : ∀ z ∈ Set.Ioi (0 : ℝ), ρ z = ∑' l : ℕ, fellerMixtureTerm x₀ μ β z l) :
    ∫ z, Real.exp (-phi * z) ∂(ENNReal.ofReal (Real.exp (-x₀ * μ)) • Measure.dirac 0 +
      (volume.restrict (Set.Ioi 0)).withDensity (fun z ↦ ENNReal.ofReal (ρ z))) =
      Real.exp (-x₀ * phi / (1 + phi / μ)) := by
  have hβ_pos : 0 < β := hβ ▸ inv_pos.mpr hμ
  have hdirac_int : Integrable (fun z ↦ Real.exp (-phi * z))
      (ENNReal.ofReal (Real.exp (-x₀ * μ)) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hρ_top : ∀ᵐ z ∂(volume.restrict (Set.Ioi 0)), ENNReal.ofReal (ρ z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_Ioi : Integrable (fun z ↦ Real.exp (-phi * z))
      ((volume.restrict (Set.Ioi 0)).withDensity (fun z ↦ ENNReal.ofReal (ρ z))) := by
    rw [integrable_withDensity_iff hρ_meas.ennreal_ofReal hρ_top]
    have hcongr : Integrable (fun z ↦ Real.exp (-phi * z) * (ENNReal.ofReal (ρ z)).toReal)
        (volume.restrict (Set.Ioi 0)) := by
      refine (integrableOn_fellerMixture_exp hx₀ hμ.le hβ_pos hphi).congr_fun
        (fun z hz ↦ ?_) measurableSet_Ioi
      have hnonneg : 0 ≤ ρ z := by
        rw [hρ_eq z hz]
        exact tsum_nonneg fun l ↦ fellerMixtureTerm_nonneg hx₀ hμ.le hβ_pos.le hz.le l
      rw [ENNReal.toReal_ofReal hnonneg, hρ_eq z hz]
    exact hcongr.congr (ae_of_all _ fun z ↦ by simp [mul_comm])
  rw [integral_add_measure hdirac_int hint_Ioi, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_zero, Real.exp_zero, mul_one,
    integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal hρ_top]
  have heq_int : (∫ z in Set.Ioi 0, (ENNReal.ofReal (ρ z)).toReal • Real.exp (-phi * z)) =
      ∫ z in Set.Ioi 0, Real.exp (-phi * z) * ∑' l : ℕ, fellerMixtureTerm x₀ μ β z l := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hnonneg : 0 ≤ ρ z := by
      rw [hρ_eq z hz]
      exact tsum_nonneg fun l ↦ fellerMixtureTerm_nonneg hx₀ hμ.le hβ_pos.le hz.le l
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnonneg, hρ_eq z hz, mul_comm]
  rw [heq_int, integral_fellerMixture_exp hx₀ hμ.le hβ_pos hphi]
  have hdiv : 1 + phi * β = 1 + phi / μ := by rw [hβ, div_eq_mul_inv]
  have hden : 1 + phi / μ ≠ 0 := by positivity
  rw [hdiv, mul_sub, mul_one, ← Real.exp_add]
  have hexp_eq : -x₀ * μ + x₀ * μ / (1 + phi / μ) = -x₀ * phi / (1 + phi / μ) := by
    field_simp; ring
  rw [hexp_eq]; ring

/-- Exact Laplace transform of `scaledFellerMeasure α x₀ t`: for `0 ≤ x₀`, `0 < t`, and `0 ≤ φ`,
`∫ z, exp (-φ * z) ∂(scaledFellerMeasure α x₀ t) = zetaOneAllele α x₀ t φ`. -/
theorem integral_exp_neg_scaledFellerMeasure (α : ℝ) {x₀ t phi : ℝ} (hx₀ : 0 ≤ x₀)
    (ht : 0 < t) (hphi : 0 ≤ phi) :
    ∫ z, Real.exp (-phi * z) ∂(scaledFellerMeasure α x₀ t) = zetaOneAllele α x₀ t phi := by
  rw [scaledFellerMeasure_def, zetaOneAllele_def]
  exact integral_mixture_measure_exp hx₀ (fellerMu_pos α ht) rfl hphi
    (measurable_scaledFellerContDensity α x₀ t)
    (fun z hz ↦ scaledFellerContDensity_eq_tsum_inv α x₀ ht hz)

/-- Exact Laplace transform of `scaledFellerLimitMeasure α x₀`: for `0 < α`, `0 ≤ x₀`, and
`0 ≤ φ`, `∫ z, exp (-φ * z) ∂(scaledFellerLimitMeasure α x₀) = zetaOneAlleleLimit α x₀ φ`. -/
theorem integral_exp_neg_scaledFellerLimitMeasure {α x₀ phi : ℝ} (hα : 0 < α) (hx₀ : 0 ≤ x₀)
    (hphi : 0 ≤ phi) :
    ∫ z, Real.exp (-phi * z) ∂(scaledFellerLimitMeasure α x₀) = zetaOneAlleleLimit α x₀ phi := by
  rw [scaledFellerLimitMeasure_def, zetaOneAlleleLimit_def]
  exact integral_mixture_measure_exp hx₀ (by positivity) rfl hphi
    (measurable_scaledFellerLimitContDensity α x₀)
    (fun z (hz : 0 < z) ↦ by simp [scaledFellerLimitContDensity_def, hz])

/-- 1-allele characteristic ODE solution (Eq. (8), lines 230–239):
for `0 < t` and `0 ≤ φ`, `s ↦ φ / (1 + φ * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))` has
nonvanishing denominator on `(0, t]` (and extends continuously to `s = 0` with value
`φ / (1 + φ / fellerMu α t)`), solving `dφ/ds = (1 / 2) * exp (-α * s) * φ(s)^2` on `(0, t]`
and matching `φ` at `s = t`. -/
theorem hasDerivAt_charOneAllele (α : ℝ) {t phi : ℝ} (ht : 0 < t) (hphi : 0 ≤ phi) :
    let phiCurve : ℝ → ℝ := fun s ↦ phi / (1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))
    (∀ s ∈ Set.Ioc 0 t,
      1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹) ≠ 0 ∧
      HasDerivAt phiCurve ((1 / 2 : ℝ) * Real.exp (-α * s) * (phiCurve s) ^ 2) s) ∧
      phiCurve t = phi ∧
      Tendsto phiCurve (𝓝[>] 0) (𝓝 (phi / (1 + phi / fellerMu α t))) := by
  have hμ_inv_antitone : ∀ s ∈ Set.Ioc (0 : ℝ) t, (fellerMu α s)⁻¹ ≤ (fellerMu α t)⁻¹ := by
    intro s hs
    have hcont : ContinuousOn (fun r ↦ (fellerMu α r)⁻¹) (Set.Icc s t) := fun r hr ↦
      (hasDerivAt_fellerMu_inv α (hs.1.trans_le hr.1)).continuousAt.continuousWithinAt
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) hcont
      (fun r hr ↦ (hasDerivAt_fellerMu_inv α
        (hs.1.trans_le (interior_Icc (a := s) (b := t) ▸ hr).1.le)).hasDerivWithinAt)
      (fun r _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le)
    exact hmono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
  have hden_pos : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      0 < 1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹) := fun s hs ↦
    by linarith [mul_nonneg hphi (sub_nonneg.mpr (hμ_inv_antitone s hs))]
  refine ⟨fun s hs ↦ ⟨(hden_pos s hs).ne', ?_⟩, ?_, ?_⟩
  · have hd_den : HasDerivAt (fun r ↦ 1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α r)⁻¹))
        (-phi * ((1 / 2 : ℝ) * Real.exp (-α * s))) s := by
      have hsub := ((hasDerivAt_fellerMu_inv α hs.1).const_sub (fellerMu α t)⁻¹).const_mul phi
      convert hsub.const_add 1 using 1; ring
    have hquot := (hasDerivAt_const s phi).div hd_den (hden_pos s hs).ne'
    convert hquot using 1
    have hne := (hden_pos s hs).ne'
    change 1 / 2 * Real.exp (-α * s) *
        (phi / (1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))) ^ 2 =
      (0 * (1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹)) -
          phi * (-phi * (1 / 2 * Real.exp (-α * s)))) /
        (1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹)) ^ 2
    field_simp; ring
  · simp
  · have hlim_inv : Tendsto (fun s ↦ (fellerMu α s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have heq_f : ∀ s ∈ Set.Ioi (0 : ℝ),
          Real.exp (-α * s) * fellerBeta α s = (fellerMu α s)⁻¹ :=
        fun s hs ↦ (fellerMu_inv α hs).symm
      have hct : Continuous (fun s ↦ Real.exp (-α * s) * fellerBeta α s) := by
        by_cases hα : α = 0
        · subst hα
          simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, fellerBeta_zero]; fun_prop
        · simp_rw [fellerBeta_of_ne_zero hα]; fun_prop
      have h0 : Real.exp (-α * 0) * fellerBeta α 0 = 0 := by
        by_cases hα : α = 0 <;> simp [fellerBeta_def, hα]
      have hlim0 : Tendsto (fun s ↦ Real.exp (-α * s) * fellerBeta α s) (𝓝[>] 0) (𝓝 0) := by
        have hct0 : Tendsto (fun s ↦ Real.exp (-α * s) * fellerBeta α s)
            (𝓝 0) (𝓝 (Real.exp (-α * 0) * fellerBeta α 0)) := hct.continuousAt.tendsto
        rw [h0] at hct0; exact hct0.mono_left nhdsWithin_le_nhds
      exact hlim0.congr' (eventually_nhdsWithin_of_forall heq_f)
    have hden_lim : Tendsto (fun s ↦ 1 + phi * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))
        (𝓝[>] 0) (𝓝 (1 + phi / fellerMu α t)) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim_inv))
    have hμt := fellerMu_pos α ht
    exact tendsto_const_nhds.div hden_lim (by positivity)

/-- 1-allele LT PDE (`∂_t ζ_{1-allele} + (1/2) * exp (-α * t) * φ ^ 2 * ∂_φ ζ_{1-allele} = 0`,
line 226) for `0 < t` and `0 ≤ φ`. -/
theorem hasDerivAt_zetaOneAllele_pde (α x₀ : ℝ) {t phi : ℝ} (ht : 0 < t) (hphi : 0 ≤ phi) :
    HasDerivAt (fun s ↦ zetaOneAllele α x₀ s phi)
      (-(1 / 2 : ℝ) * Real.exp (-α * t) * phi ^ 2 *
        deriv (fun ψ ↦ zetaOneAllele α x₀ t ψ) phi) t := by
  have hμ_pos : 0 < fellerMu α t := fellerMu_pos α ht
  have hden_pos : 0 < 1 + phi / fellerMu α t := by positivity
  have harg_t : HasDerivAt (fun s ↦ -x₀ * phi / (1 + phi / fellerMu α s))
      (-x₀ * phi * -(phi * ((1 / 2 : ℝ) * Real.exp (-α * t))) /
        (1 + phi / fellerMu α t) ^ 2) t := by
    have h1 : HasDerivAt (fun s ↦ 1 + phi * (fellerMu α s)⁻¹)
        (phi * ((1 / 2 : ℝ) * Real.exp (-α * t))) t := by
      simpa using ((hasDerivAt_fellerMu_inv α ht).const_mul phi).const_add 1
    have h2 : HasDerivAt (fun s ↦ (-x₀ * phi) * (1 + phi * (fellerMu α s)⁻¹)⁻¹)
        ((-x₀ * phi) * -(phi * ((1 / 2 : ℝ) * Real.exp (-α * t)) /
          (1 + phi / fellerMu α t) ^ 2)) t := by
      have hinv := h1.inv (by simpa [div_eq_mul_inv] using hden_pos.ne')
      convert hinv.const_mul (-x₀ * phi) using 1; simp only [div_eq_mul_inv]; ring
    have heq_fn : (fun s ↦ -x₀ * phi / (1 + phi / fellerMu α s)) =
        fun s ↦ (-x₀ * phi) * (1 + phi * (fellerMu α s)⁻¹)⁻¹ :=
      funext fun s ↦ by simp only [div_eq_mul_inv]
    rw [heq_fn]; convert h2 using 1; ring
  have hζ_t := harg_t.exp
  have harg_phi : HasDerivAt (fun ψ ↦ -x₀ * ψ / (1 + ψ / fellerMu α t))
      (-x₀ / (1 + phi / fellerMu α t) ^ 2) phi := by
    have hn : HasDerivAt (fun ψ ↦ -x₀ * ψ) (-x₀) phi := by
      simpa using (hasDerivAt_id phi).const_mul (-x₀)
    have hd : HasDerivAt (fun ψ ↦ 1 + ψ / fellerMu α t) (fellerMu α t)⁻¹ phi := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id phi).mul_const (fellerMu α t)⁻¹).const_add 1
    have hq := hn.div hd hden_pos.ne'
    convert hq using 1; field_simp; ring
  have hζ_phi := harg_phi.exp
  have hd_eq : deriv (fun ψ ↦ zetaOneAllele α x₀ t ψ) phi =
      Real.exp (-x₀ * phi / (1 + phi / fellerMu α t)) *
        (-x₀ / (1 + phi / fellerMu α t) ^ 2) := hζ_phi.deriv
  have heq_s : (fun s ↦ zetaOneAllele α x₀ s phi) =
      fun s ↦ Real.exp (-x₀ * phi / (1 + phi / fellerMu α s)) := rfl
  rw [hd_eq, heq_s]; convert hζ_t using 1; ring

/-- Single-ancestor conditional survival density $f_{\text{1-allele}}^{\text{1-ancestor}}(t,
z)$: equals `fellerMu α t * exp (-z * fellerMu α t)` on `0 ≤ z`,
and `0` on `z < 0`. -/
noncomputable def oneAncestorOneAlleleDensity (α t z : ℝ) : ℝ :=
  if 0 ≤ z then fellerMu α t * Real.exp (-z * fellerMu α t) else 0

/-- Definitional expansion of `oneAncestorOneAlleleDensity`. -/
theorem oneAncestorOneAlleleDensity_def (α t z : ℝ) :
    oneAncestorOneAlleleDensity α t z =
      if 0 ≤ z then fellerMu α t * Real.exp (-z * fellerMu α t) else 0 := by rfl

/-- Single-ancestor limit (Eq. (11), lines 252–255): for `0 < t` and `0 < z`,
`scaledFellerContDensity α x₀ t z / (1 - exp (-x₀ * fellerMu α t)) →
fellerMu α t * exp (-z * fellerMu α t)` as `x₀ → 0⁺`. -/
theorem tendsto_oneAncestorOneAlleleDensity (α : ℝ) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    Tendsto (fun x₀ ↦ scaledFellerContDensity α x₀ t z / (1 - Real.exp (-x₀ * fellerMu α t)))
      (𝓝[>] 0) (𝓝 (fellerMu α t * Real.exp (-z * fellerMu α t))) := by
  set μ : ℝ := fellerMu α t
  have hμ : 0 < μ := fellerMu_pos α ht
  have hsum_split : ∀ x₀ : ℝ,
      scaledFellerContDensity α x₀ t z -
        Real.exp (-x₀ * μ) * (x₀ * μ) * μ * Real.exp (-z * μ) =
      ∑' k : ℕ, Real.exp (-x₀ * μ) * (x₀ * μ) ^ (k + 2) / (((k + 2)! : ℕ) : ℝ) *
        (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ) / (((k + 1)! : ℕ) : ℝ)) := fun x₀ ↦ by
    have hs := summable_fellerMixtureTerm (x₀ := x₀) (μ := μ) (β := μ⁻¹) (x := z) (inv_pos.mpr hμ)
    rw [scaledFellerContDensity_eq_tsum_inv α x₀ ht hz, hs.tsum_eq_zero_add]
    have hterm0 : fellerMixtureTerm x₀ μ μ⁻¹ z 0 =
        Real.exp (-x₀ * μ) * (x₀ * μ) * μ * Real.exp (-z * μ) := by
      simp [fellerMixtureTerm_apply]; ring
    rw [hterm0, add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    rw [fellerMixtureTerm_apply, inv_pow]
    have hμ0 : μ ≠ 0 := hμ.ne'
    have heq_r : z ^ (k + 1) / ((μ ^ (k + 2))⁻¹ * (((k + 1)! : ℕ) : ℝ)) *
        Real.exp (-z / μ⁻¹) =
        μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ) / (((k + 1)! : ℕ) : ℝ) := by
      rw [div_inv_eq_mul, neg_mul]; field_simp
    rw [heq_r]
  have hbound : ∀ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      |scaledFellerContDensity α x₀ t z -
          Real.exp (-x₀ * μ) * (x₀ * μ) * μ * Real.exp (-z * μ)| ≤
        (μ ^ 4 * z * Real.exp (-z * μ) * Real.exp (μ ^ 2 * z)) * x₀ ^ 2 := fun x₀ hx₀ ↦ by
    rw [hsum_split x₀]
    have hterm_nonneg : ∀ k : ℕ, 0 ≤
        Real.exp (-x₀ * μ) * (x₀ * μ) ^ (k + 2) / (((k + 2)! : ℕ) : ℝ) *
          (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ) / (((k + 1)! : ℕ) : ℝ)) := fun k ↦
      mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg
        (mul_nonneg hx₀.1.le hμ.le) _)) (by positivity))
        (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hμ.le _) (pow_nonneg hz.le _))
          (Real.exp_pos _).le) (by positivity))
    have hle_exp : ∀ k : ℕ,
        Real.exp (-x₀ * μ) * (x₀ * μ) ^ (k + 2) / (((k + 2)! : ℕ) : ℝ) *
          (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ) / (((k + 1)! : ℕ) : ℝ)) ≤
        (μ ^ 4 * z * Real.exp (-z * μ)) * x₀ ^ 2 * ((μ ^ 2 * z) ^ k / ((k ! : ℕ) : ℝ)) := fun k ↦ by
      have hexp_le : Real.exp (-x₀ * μ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx₀.1.le) hμ.le)
      have hxpow : x₀ ^ (k + 2) ≤ x₀ ^ 2 := by
        rw [pow_add]
        exact mul_le_of_le_one_left (pow_nonneg hx₀.1.le _) (pow_le_one₀ hx₀.1.le hx₀.2.le)
      have hfac1 : ((k ! : ℕ) : ℝ) ≤ (((k + 2)! : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hfac2 : (1 : ℝ) ≤ (((k + 1)! : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k + 1)
      have hpow_le : x₀ ^ (k + 2) * μ ^ (k + 2) ≤ x₀ ^ 2 * μ ^ (k + 2) :=
        mul_le_mul_of_nonneg_right hxpow (pow_nonneg hμ.le _)
      have hnum_le : Real.exp (-x₀ * μ) * (x₀ * μ) ^ (k + 2) *
          (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ)) ≤
          1 * (x₀ ^ 2 * μ ^ (k + 2)) * (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ)) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right (mul_le_mul hexp_le hpow_le
          (mul_nonneg (pow_nonneg hx₀.1.le _) (pow_nonneg hμ.le _)) zero_le_one) ?_
        exact mul_nonneg (mul_nonneg (pow_nonneg hμ.le _) (pow_nonneg hz.le _)) (Real.exp_pos _).le
      have hden_ge : ((k ! : ℕ) : ℝ) * 1 ≤ (((k + 2)! : ℕ) : ℝ) * (((k + 1)! : ℕ) : ℝ) := by
        gcongr
      have hl0 : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
      calc Real.exp (-x₀ * μ) * (x₀ * μ) ^ (k + 2) / (((k + 2)! : ℕ) : ℝ) *
            (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ) / (((k + 1)! : ℕ) : ℝ))
        _ = (Real.exp (-x₀ * μ) * (x₀ * μ) ^ (k + 2) *
              (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ))) /
              ((((k + 2)! : ℕ) : ℝ) * (((k + 1)! : ℕ) : ℝ)) := by ring
        _ ≤ (1 * (x₀ ^ 2 * μ ^ (k + 2)) * (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ))) /
              (((k ! : ℕ) : ℝ) * 1) := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (μ ^ 4 * z * Real.exp (-z * μ)) * x₀ ^ 2 *
              ((μ ^ 2 * z) ^ k / ((k ! : ℕ) : ℝ)) := by
            have hμ4 : μ ^ (k + 2) * μ ^ (k + 2) = (μ ^ 2) ^ k * μ ^ 4 := by
              rw [pow_add μ k 2, ← pow_mul, mul_comm 2 k, pow_mul]; ring
            rw [mul_pow, pow_succ z k]
            calc 1 * (x₀ ^ 2 * μ ^ (k + 2)) *
                  (μ ^ (k + 2) * (z ^ k * z) * Real.exp (-z * μ)) / (((k ! : ℕ) : ℝ) * 1)
              _ = x₀ ^ 2 * (μ ^ (k + 2) * μ ^ (k + 2)) *
                    (z ^ k * z * Real.exp (-z * μ)) / ((k ! : ℕ) : ℝ) := by ring
              _ = x₀ ^ 2 * ((μ ^ 2) ^ k * μ ^ 4) *
                    (z ^ k * z * Real.exp (-z * μ)) / ((k ! : ℕ) : ℝ) := by rw [hμ4]
              _ = μ ^ 4 * z * Real.exp (-z * μ) * x₀ ^ 2 *
                    ((μ ^ 2) ^ k * z ^ k / ((k ! : ℕ) : ℝ)) := by ring
    have hsum_maj := (NormedSpace.expSeries_div_hasSum_exp (μ ^ 2 * z)).mul_left
      ((μ ^ 4 * z * Real.exp (-z * μ)) * x₀ ^ 2)
    rw [abs_of_nonneg (tsum_nonneg hterm_nonneg)]
    have hs_lhs : Summable (fun k : ℕ ↦
        Real.exp (-x₀ * μ) * (x₀ * μ) ^ (k + 2) / (((k + 2)! : ℕ) : ℝ) *
          (μ ^ (k + 2) * z ^ (k + 1) * Real.exp (-z * μ) / (((k + 1)! : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le hterm_nonneg hle_exp hsum_maj.summable
    refine (hs_lhs.tsum_le_tsum hle_exp hsum_maj.summable).trans_eq ?_
    rw [hsum_maj.tsum_eq, ← Real.exp_eq_exp_ℝ]; ring
  have h_rem_div : Tendsto (fun x₀ : ℝ ↦
      (scaledFellerContDensity α x₀ t z -
        Real.exp (-x₀ * μ) * (x₀ * μ) * μ * Real.exp (-z * μ)) / x₀) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x₀ : ℝ ↦
        (μ ^ 4 * z * Real.exp (-z * μ) * Real.exp (μ ^ 2 * z)) * x₀) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x₀ hx₀
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx₀.1, div_le_iff₀ hx₀.1]
      exact (hbound x₀ hx₀).trans_eq (by ring)
    · have hct : Continuous (fun x₀ : ℝ ↦
          (μ ^ 4 * z * Real.exp (-z * μ) * Real.exp (μ ^ 2 * z)) * x₀) := by fun_prop
      simpa using (hct.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h_num : Tendsto (fun x₀ : ℝ ↦ scaledFellerContDensity α x₀ t z / x₀) (𝓝[>] 0)
      (𝓝 (μ ^ 2 * Real.exp (-z * μ))) := by
    have hct : Continuous (fun x₀ : ℝ ↦ Real.exp (-x₀ * μ) * μ ^ 2 * Real.exp (-z * μ)) := by
      fun_prop
    have hfirst : Tendsto (fun x₀ : ℝ ↦ Real.exp (-x₀ * μ) * μ ^ 2 * Real.exp (-z * μ))
        (𝓝[>] 0) (𝓝 (μ ^ 2 * Real.exp (-z * μ))) := by
      simpa using (hct.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hmain := hfirst.add h_rem_div
    rw [add_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
    have hne : x₀ ≠ 0 := hx₀.ne'; field_simp; ring
  have h_den : Tendsto (fun x₀ : ℝ ↦ (1 - Real.exp (-x₀ * μ)) / x₀) (𝓝[>] 0) (𝓝 μ) := by
    have hd : HasDerivAt (fun x₀ : ℝ ↦ 1 - Real.exp (-x₀ * μ)) μ 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const μ).exp).const_sub 1
    have hslope := hd.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ hx ↦ hx.ne'))
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x₀ _
    simp [sub_zero, div_eq_mul_inv, mul_comm]
  have hdiv := h_num.div h_den hμ.ne'
  rw [show μ ^ 2 * Real.exp (-z * μ) / μ = μ * Real.exp (-z * μ) by
    have hμ0 : μ ≠ 0 := hμ.ne'; field_simp] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  have hx₀' : x₀ ≠ 0 := hx₀.ne'
  change (scaledFellerContDensity α x₀ t z / x₀) / ((1 - Real.exp (-x₀ * μ)) / x₀) =
    scaledFellerContDensity α x₀ t z / (1 - Real.exp (-x₀ * μ))
  field_simp

/-- Exact Laplace transform of the single-ancestor density (Section 4.1, line 428):
for `0 < t` and `0 ≤ φ`,
`∫ z in Ioi 0, exp (-φ * z) * (fellerMu α t * exp (-z * fellerMu α t)) =
(1 + φ / fellerMu α t)⁻¹`. -/
theorem integral_exp_neg_oneAncestorOneAlleleDensity (α : ℝ) {t phi : ℝ} (ht : 0 < t)
    (hphi : 0 ≤ phi) :
    ∫ z in Set.Ioi 0, Real.exp (-phi * z) * (fellerMu α t * Real.exp (-z * fellerMu α t)) =
      (1 + phi / fellerMu α t)⁻¹ := by
  have hμ := fellerMu_pos α ht
  have hr : 0 < phi + fellerMu α t := add_pos_of_nonneg_of_pos hphi hμ
  have hfun : (fun z : ℝ ↦ Real.exp (-phi * z) * (fellerMu α t * Real.exp (-z * fellerMu α t))) =
      fun z : ℝ ↦ fellerMu α t * Real.exp (-((phi + fellerMu α t) * z)) := by
    ext z; rw [show -((phi + fellerMu α t) * z) = (-phi * z) + (-z * fellerMu α t) by ring,
      Real.exp_add]; ring
  rw [hfun, integral_const_mul]
  have hint := integral_comp_mul_left_Ioi (fun u ↦ Real.exp (-u)) 0 hr
  rw [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at hint
  have hlin : ∫ z in Set.Ioi 0, Real.exp (-((phi + fellerMu α t) * z)) =
      (phi + fellerMu α t)⁻¹ := by
    simpa only [neg_mul] using hint
  rw [hlin]
  have hne : fellerMu α t ≠ 0 := hμ.ne'
  have hden : fellerMu α t + phi ≠ 0 := by positivity
  field_simp; ring

end FellerOneAllele

end Papers.arxiv_2610_05804
