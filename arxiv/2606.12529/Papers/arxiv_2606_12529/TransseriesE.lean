module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v1), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.ResurgenceBell
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-!
# Large-`N` Inversion of `α₀` and Transseries `ℰ^±` Recurrence

Formalization of Section 5.2 (the odd-power structure of
`\eqref{eq:Large_N_expansion_of_mathcal_E}`) and Appendix E.2 of `arXiv:2606.12529v1` under
standard Lean axioms:

1. **Odd-parity large-`N` expansion of `ℰ^{(0)}`**: compositional inversion
   `wkbLargeNInvSeries` of `wkbAlpha0RecipSeries` via `PowerSeries.substInvOfIsUnit`, odd
   reflection symmetry `subst (-X)` for both series, and vanishing of all even coefficients
   `coeff (2 * m) (wkbLargeNInvSeries nu c) = 0`.
2. **Transseries `ℰ^±` recurrence**: `wkbE0ShiftInv`, `transBeta0Coeff`, `delta := exp(β₀(ℰ₀))`
   factorization `exp_beta0_factorization`, `transLogCoeff` (`L_n`), `transLogSeries`,
   existence and uniqueness of `wkbTransEDelta`, and the corrected Bell-polynomial recurrence
   `coeff_wkbTransEDelta_recurrence`.

## Source correspondence

- `article.tex` (`arXiv:2606.12529v1`):
  `\label{eq:Large_N_expansion_of_mathcal_E}`,
  `\label{mathcal E transseries rec}`.

## Formalization notes

- Appendix E.2 (line 2573) omits `1 / n!` in `e^{β_0(ℰ^±)} = δ ∑ (δ^n / n!) B_n(β_0)`, whereas
  line 2594 (`L_n`) uses the `1 / n!`-normalized coefficient `m B_{m-1}(β_0)`.
- Appendix E.2 (line 2598) writes `(∓ 1)^k` instead of `(∓ 1 / (2 π i))^k` in the `ℰ_±^{(n)}`
  recurrence derived from `\label{mathcal E inverse 2}` (line 2561).
-/

namespace Papers.arxiv_2606_12529

open Complex Polynomial Finset
open scoped Real

public section

/-! ### Section 5.2 & Appendix E.2: Inversion of `α₀(ℰ)` and odd-parity structure -/

/-- Reciprocal formal series `P(y) = y / (ν + ∑_{m≥1} c_{m, 2m} y^{2m})` representing
`1 / α₀(y⁻¹)` in `y = ℰ⁻¹`. -/
noncomputable def wkbAlpha0RecipSeries (nu : ℂ) (c : ℕ → ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.X *
    (PowerSeries.C nu +
      PowerSeries.mk fun r ↦ if Even r ∧ 2 ≤ r then c (r / 2) r else 0)⁻¹

theorem wkbAlpha0RecipSeries_def :
    wkbAlpha0RecipSeries = fun nu c ↦ PowerSeries.X *
      (PowerSeries.C nu +
        PowerSeries.mk fun r ↦ if Even r ∧ 2 ≤ r then c (r / 2) r else 0)⁻¹ := by
  rfl

@[simp]
theorem constantCoeff_wkbAlpha0RecipSeries (nu : ℂ) (c : ℕ → ℕ → ℂ) :
    PowerSeries.constantCoeff (wkbAlpha0RecipSeries nu c) = 0 := by
  rw [wkbAlpha0RecipSeries_def, map_mul, PowerSeries.constantCoeff_X, zero_mul]

theorem coeff_one_wkbAlpha0RecipSeries (nu : ℂ) (c : ℕ → ℕ → ℂ) :
    PowerSeries.coeff 1 (wkbAlpha0RecipSeries nu c) = nu⁻¹ := by
  rw [wkbAlpha0RecipSeries_def]
  dsimp only
  rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, map_add,
    PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk]
  simp

/-- Odd reflection symmetry `P(-X) = -P(X)` for `wkbAlpha0RecipSeries`. -/
theorem wkbAlpha0RecipSeries_subst_neg_X (nu : ℂ) (c : ℕ → ℕ → ℂ) :
    (wkbAlpha0RecipSeries nu c).subst (-PowerSeries.X) = -(wkbAlpha0RecipSeries nu c) := by
  let D : PowerSeries ℂ :=
    PowerSeries.C nu + PowerSeries.mk fun r ↦ if Even r ∧ 2 ≤ r then c (r / 2) r else 0
  have hD_res : PowerSeries.rescale (-1 : ℂ) D = D := by
    ext n
    rw [PowerSeries.coeff_rescale]
    by_cases hn : Even n
    · simp [hn.neg_one_pow]
    · have hn0 : n ≠ 0 := by
        intro h0
        subst h0
        exact hn ⟨0, rfl⟩
      simp [D, PowerSeries.coeff_C, hn, hn0]
  have hDinv_res : PowerSeries.rescale (-1 : ℂ) D⁻¹ = D⁻¹ := by
    by_cases hnu : nu = 0
    · have hD0 : PowerSeries.constantCoeff D = 0 := by
        simp [D, hnu]
      rw [PowerSeries.inv_eq_zero.mpr hD0, map_zero]
    · have hD0 : PowerSeries.constantCoeff D ≠ 0 := by
        simpa [D] using hnu
      symm
      rw [PowerSeries.inv_eq_iff_mul_eq_one hD0]
      calc
        PowerSeries.rescale (-1 : ℂ) D⁻¹ * D
          = PowerSeries.rescale (-1 : ℂ) D⁻¹ * PowerSeries.rescale (-1 : ℂ) D := by rw [hD_res]
        _ = PowerSeries.rescale (-1 : ℂ) (D⁻¹ * D) := by rw [← map_mul]
        _ = 1 := by rw [mul_comm, PowerSeries.mul_inv_cancel D hD0, map_one]
  have hres : (wkbAlpha0RecipSeries nu c).subst (-PowerSeries.X) =
      PowerSeries.rescale (-1 : ℂ) (wkbAlpha0RecipSeries nu c) := by
    rw [PowerSeries.rescale_eq_subst, neg_one_smul]
  rw [hres, wkbAlpha0RecipSeries_def]
  dsimp only
  change PowerSeries.rescale (-1 : ℂ) (PowerSeries.X * D⁻¹) = -(PowerSeries.X * D⁻¹)
  rw [map_mul, PowerSeries.rescale_neg_one_X, hDinv_res]
  ring

/-- Formal large-`N` compositional inverse `Q = P.substInv` of `1 / α₀(y⁻¹)`
(`\label{mathcal E inverse}`, line 2553), defined via `PowerSeries.substInvOfIsUnit`. -/
noncomputable def wkbLargeNInvSeries (nu : ℂ) (c : ℕ → ℕ → ℂ) : PowerSeries ℂ :=
  @dite _ (IsUnit (PowerSeries.coeff 1 (wkbAlpha0RecipSeries nu c)))
    (Classical.propDecidable _)
    (fun h ↦ (wkbAlpha0RecipSeries nu c).substInvOfIsUnit h)
    (fun _ ↦ 0)

theorem wkbLargeNInvSeries_def :
    wkbLargeNInvSeries = fun nu c ↦
      @dite _ (IsUnit (PowerSeries.coeff 1 (wkbAlpha0RecipSeries nu c)))
        (Classical.propDecidable _)
        (fun h ↦ (wkbAlpha0RecipSeries nu c).substInvOfIsUnit h)
        (fun _ ↦ 0) := by
  rfl

@[simp]
theorem constantCoeff_wkbLargeNInvSeries (nu : ℂ) (c : ℕ → ℕ → ℂ) :
    PowerSeries.constantCoeff (wkbLargeNInvSeries nu c) = 0 := by
  classical
  rw [wkbLargeNInvSeries_def]
  dsimp only
  split_ifs <;> simp

theorem wkbLargeNInvSeries_subst_right {nu : ℂ} (hnu : nu ≠ 0) (c : ℕ → ℕ → ℂ) :
    (wkbAlpha0RecipSeries nu c).subst (wkbLargeNInvSeries nu c) = PowerSeries.X := by
  have hunit : IsUnit (PowerSeries.coeff 1 (wkbAlpha0RecipSeries nu c)) := by
    rw [coeff_one_wkbAlpha0RecipSeries nu c]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hnu)
  rw [wkbLargeNInvSeries_def]
  dsimp only
  rw [dite_eq_left hunit]
  exact PowerSeries.subst_substInvOfIsUnit_right _ (constantCoeff_wkbAlpha0RecipSeries nu c) hunit

theorem wkbLargeNInvSeries_subst_left {nu : ℂ} (hnu : nu ≠ 0) (c : ℕ → ℕ → ℂ) :
    (wkbLargeNInvSeries nu c).subst (wkbAlpha0RecipSeries nu c) = PowerSeries.X := by
  have hunit : IsUnit (PowerSeries.coeff 1 (wkbAlpha0RecipSeries nu c)) := by
    rw [coeff_one_wkbAlpha0RecipSeries nu c]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hnu)
  rw [wkbLargeNInvSeries_def]
  dsimp only
  rw [dite_eq_left hunit]
  exact PowerSeries.subst_substInvOfIsUnit_left _ (constantCoeff_wkbAlpha0RecipSeries nu c) hunit

/-- Odd reflection symmetry `Q(-X) = -Q(X)` inherited from `P(-X) = -P(X)`. -/
theorem wkbLargeNInvSeries_subst_neg_X (nu : ℂ) (c : ℕ → ℕ → ℂ) :
    (wkbLargeNInvSeries nu c).subst (-PowerSeries.X) = -(wkbLargeNInvSeries nu c) := by
  classical
  let P : PowerSeries ℂ := wkbAlpha0RecipSeries nu c
  let Q : PowerSeries ℂ := wkbLargeNInvSeries nu c
  by_cases hunit : IsUnit (PowerSeries.coeff 1 P)
  · have hQ : Q = P.substInvOfIsUnit hunit := by
      rw [show Q = wkbLargeNInvSeries nu c from rfl, wkbLargeNInvSeries_def]
      dsimp only
      exact dite_eq_left hunit
    have hP0 : PowerSeries.constantCoeff P = 0 := constantCoeff_wkbAlpha0RecipSeries nu c
    have hQ0 : PowerSeries.constantCoeff Q = 0 := constantCoeff_wkbLargeNInvSeries nu c
    have hPQ : P.subst Q = PowerSeries.X := by
      rw [hQ]
      exact PowerSeries.subst_substInvOfIsUnit_right P hP0 hunit
    have hsubP : PowerSeries.HasSubst P := PowerSeries.HasSubst.of_constantCoeff_zero' hP0
    have hsubQ : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero' hQ0
    have hsubNegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℂ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    let U : PowerSeries ℂ := Q.subst (-PowerSeries.X)
    have hU0 : PowerSeries.constantCoeff U = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_subst_zero_of_constantCoeff_zero (by simp), hQ0]
    have hsubU : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero' hU0
    have hsubNegU : PowerSeries.HasSubst (-U) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hU0])
    have hPU : P.subst U = -PowerSeries.X := by
      rw [show U = Q.subst (-PowerSeries.X) from rfl,
        ← PowerSeries.subst_comp_subst_apply hsubQ hsubNegX P, hPQ, PowerSeries.subst_X hsubNegX]
    have hNegPU : (-P).subst U = PowerSeries.X := by
      rw [← PowerSeries.coe_substAlgHom hsubU, map_neg, PowerSeries.coe_substAlgHom, hPU, neg_neg]
    have hPnegU : P.subst (-U) = PowerSeries.X := by
      have hcomp := PowerSeries.subst_comp_subst_apply hsubNegX hsubU P
      rw [wkbAlpha0RecipSeries_subst_neg_X nu c, hNegPU, ← PowerSeries.coe_substAlgHom hsubU,
        map_neg, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsubU] at hcomp
      exact hcomp.symm
    have heq := PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X P hP0 hunit hsubNegU hPnegU
    rw [← hQ] at heq
    exact neg_eq_iff_eq_neg.mp heq
  · have hQ : Q = 0 := by
      rw [show Q = wkbLargeNInvSeries nu c from rfl, wkbLargeNInvSeries_def]
      dsimp only
      exact dite_eq_right hunit
    change Q.subst (-PowerSeries.X) = -Q
    rw [hQ, neg_zero, PowerSeries.subst_zero]

/-- Vanishing of all even-degree coefficients in `wkbLargeNInvSeries`, justifying why the large-`N`
expansion `\label{eq:Large_N_expansion_of_mathcal_E}` (`\mathcal{E} = ∑ λ_m (N + 1/2)^{1 - 2m}`)
contains solely odd powers of `(N + 1 / 2)`. -/
theorem coeff_even_wkbLargeNInvSeries (nu : ℂ) (c : ℕ → ℕ → ℂ) (m : ℕ) :
    PowerSeries.coeff (2 * m) (wkbLargeNInvSeries nu c) = 0 := by
  have hres : PowerSeries.rescale (-1 : ℂ) (wkbLargeNInvSeries nu c) =
      -(wkbLargeNInvSeries nu c) := by
    rw [PowerSeries.rescale_eq_subst, neg_one_smul]
    exact wkbLargeNInvSeries_subst_neg_X nu c
  have hcoeff := congrArg (PowerSeries.coeff (2 * m)) hres
  rw [PowerSeries.coeff_rescale, pow_mul, neg_one_sq, one_pow, one_mul, map_neg] at hcoeff
  have h2 : (2 : ℂ) * PowerSeries.coeff (2 * m) (wkbLargeNInvSeries nu c) = 0 := by
    linear_combination hcoeff
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Appendix E.2: Transseries `δ`, `log(1 + e^{β₀})`, and corrected `ℰ_±^{(n)}` recurrence -/

/-- Local compositional inverse of a Taylor series `α₀_taylor` around `(ℰ₀, 2 π i x₀)` giving
`ℰ^{(0)}(x₀ + X) - ℰ₀`. -/
noncomputable def wkbE0ShiftInv (alpha0Taylor : PowerSeries ℂ) (x₀ : ℂ) : PowerSeries ℂ :=
  let F : PowerSeries ℂ :=
    (1 / (2 * Real.pi * Complex.I)) •
      (alpha0Taylor - PowerSeries.C (2 * Real.pi * Complex.I * x₀))
  @dite _ (IsUnit (PowerSeries.coeff 1 F)) (Classical.propDecidable _)
    (fun h ↦ F.substInvOfIsUnit h) (fun _ ↦ 0)

theorem wkbE0ShiftInv_def :
    wkbE0ShiftInv = fun alpha0Taylor x₀ ↦
      let F : PowerSeries ℂ :=
        (1 / (2 * Real.pi * Complex.I)) •
          (alpha0Taylor - PowerSeries.C (2 * Real.pi * Complex.I * x₀))
      @dite _ (IsUnit (PowerSeries.coeff 1 F)) (Classical.propDecidable _)
        (fun h ↦ F.substInvOfIsUnit h) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem constantCoeff_wkbE0ShiftInv (alpha0Taylor : PowerSeries ℂ) (x₀ : ℂ) :
    PowerSeries.constantCoeff (wkbE0ShiftInv alpha0Taylor x₀) = 0 := by
  classical
  rw [wkbE0ShiftInv_def]
  dsimp only
  split_ifs <;> simp

private lemma wkbE0ShiftInv_subst_aux {alpha0Taylor : PowerSeries ℂ} {x₀ : ℂ}
    (h0 : PowerSeries.constantCoeff alpha0Taylor = 2 * Real.pi * Complex.I * x₀)
    (h1 : PowerSeries.coeff 1 alpha0Taylor ≠ 0) :
    let F : PowerSeries ℂ := (1 / (2 * Real.pi * Complex.I)) •
      (alpha0Taylor - PowerSeries.C (2 * Real.pi * Complex.I * x₀))
    PowerSeries.constantCoeff F = 0 ∧
      F.subst (wkbE0ShiftInv alpha0Taylor x₀) = PowerSeries.X ∧
      (wkbE0ShiftInv alpha0Taylor x₀).subst F = PowerSeries.X := by
  intro F
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    dsimp [F]
    rw [map_sub, PowerSeries.constantCoeff_C, h0, sub_self, mul_zero]
  have hF1 : PowerSeries.coeff 1 F ≠ 0 := by
    dsimp [F]
    rw [map_sub, PowerSeries.coeff_C]
    simp [h1]
  have hunit : IsUnit (PowerSeries.coeff 1 F) := isUnit_iff_ne_zero.mpr hF1
  have hshift : wkbE0ShiftInv alpha0Taylor x₀ = F.substInvOfIsUnit hunit := by
    rw [wkbE0ShiftInv_def]
    dsimp only
    exact dite_eq_left hunit
  refine ⟨hF0, ?_, ?_⟩
  · rw [hshift]
    exact PowerSeries.subst_substInvOfIsUnit_right F hF0 hunit
  · rw [hshift]
    exact PowerSeries.subst_substInvOfIsUnit_left F hF0 hunit

theorem alpha0Taylor_subst_wkbE0ShiftInv {alpha0Taylor : PowerSeries ℂ} {x₀ : ℂ}
    (h0 : PowerSeries.constantCoeff alpha0Taylor = 2 * Real.pi * Complex.I * x₀)
    (h1 : PowerSeries.coeff 1 alpha0Taylor ≠ 0) :
    alpha0Taylor.subst (wkbE0ShiftInv alpha0Taylor x₀) =
      PowerSeries.C (2 * Real.pi * Complex.I * x₀) + (2 * Real.pi * Complex.I) • PowerSeries.X := by
  let F : PowerSeries ℂ := (1 / (2 * Real.pi * Complex.I)) •
    (alpha0Taylor - PowerSeries.C (2 * Real.pi * Complex.I * x₀))
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨_, hright, _⟩ := wkbE0ShiftInv_subst_aux h0 h1
  have hsub : PowerSeries.HasSubst (wkbE0ShiftInv alpha0Taylor x₀) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_wkbE0ShiftInv alpha0Taylor x₀)
  have hF_eq : alpha0Taylor =
      PowerSeries.C (2 * Real.pi * Complex.I * x₀) + (2 * Real.pi * Complex.I) • F := by
    simp only [F, smul_smul, mul_one_div_cancel hpiI, one_smul]
    ring
  have hF_subst : alpha0Taylor.subst (wkbE0ShiftInv alpha0Taylor x₀) =
      (PowerSeries.C (2 * Real.pi * Complex.I * x₀) + (2 * Real.pi * Complex.I) • F).subst
        (wkbE0ShiftInv alpha0Taylor x₀) :=
    congrArg (PowerSeries.subst (wkbE0ShiftInv alpha0Taylor x₀)) hF_eq
  rw [hF_subst, PowerSeries.subst_add hsub, PowerSeries.subst_C, PowerSeries.subst_smul hsub,
    hright]
  rfl

/-- `n`-th transseries coefficient `β_0^{(n)}` of `β_0(ℰ^±)` (`\label{app:large q and N expansion}`,
line 2569). -/
noncomputable def transBeta0Coeff (beta0Deriv : ℕ → ℂ) (deltaE : PowerSeries ℂ) (n : ℕ) : ℂ :=
  seriesD n ((taylorSeriesOfDeriv beta0Deriv).subst deltaE)

theorem transBeta0Coeff_def :
    transBeta0Coeff = fun beta0Deriv deltaE n ↦
      seriesD n ((taylorSeriesOfDeriv beta0Deriv).subst deltaE) := by
  rfl

@[simp]
theorem transBeta0Coeff_zero (beta0Deriv : ℕ → ℂ) {deltaE : PowerSeries ℂ}
    (hdelta0 : PowerSeries.constantCoeff deltaE = 0) :
    transBeta0Coeff beta0Deriv deltaE 0 = beta0Deriv 0 := by
  rw [transBeta0Coeff_def]
  dsimp only
  rw [seriesD_eq_coeff, coeff_subst_zero_of_constantCoeff_zero hdelta0,
    constantCoeff_taylorSeriesOfDeriv]

theorem transBeta0Coeff_eq_bell {beta0Deriv : ℕ → ℂ} {deltaE : PowerSeries ℂ}
    (hdelta0 : PowerSeries.constantCoeff deltaE = 0) {n : ℕ} (hn : 1 ≤ n) :
    transBeta0Coeff beta0Deriv deltaE n =
      (1 / (n.factorial : ℂ)) * ∑ k ∈ Finset.Icc 1 n,
        beta0Deriv k *
          Combinatorics.incompleteBellPoly n k
            (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j deltaE) := by
  rw [transBeta0Coeff_def]
  dsimp only
  rw [seriesD_eq_coeff, faa_di_bruno_coeff_subst hdelta0 hn]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [coeff_taylorSeriesOfDeriv]
  field_simp

/-- Corrected small-`δ` expansion of `exp(β_0(ℰ^±)) / δ` (`1 / n!` restored relative to
line 2573). -/
theorem exp_beta0_pert_eq_completeBellSeries (beta0Deriv : ℕ → ℂ) {deltaE : PowerSeries ℂ}
    (hdelta0 : PowerSeries.constantCoeff deltaE = 0) :
    (PowerSeries.exp ℂ).subst
        ((taylorSeriesOfDeriv beta0Deriv).subst deltaE - PowerSeries.C (beta0Deriv 0)) =
      PowerSeries.completeBellSeries
        (fun m ↦ (m.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE m) := by
  have hconst : PowerSeries.constantCoeff
      ((taylorSeriesOfDeriv beta0Deriv).subst deltaE - PowerSeries.C (beta0Deriv 0)) = 0 := by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_subst_zero_of_constantCoeff_zero hdelta0, constantCoeff_taylorSeriesOfDeriv,
      PowerSeries.constantCoeff_C, sub_self]
  rw [exp_subst_eq_completeBellSeries hconst]
  ext n
  rw [PowerSeries.coeff_completeBellSeries, PowerSeries.coeff_completeBellSeries]
  congr 1
  refine Combinatorics.completeBellPoly_congr fun m hm1 _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  rw [transBeta0Coeff_def]
  dsimp only
  rw [seriesD_eq_coeff, map_sub,
    show PowerSeries.coeff (k + 1) (PowerSeries.C (beta0Deriv 0)) = 0 from by
      rw [PowerSeries.coeff_C]; simp,
    sub_zero]

/-- `δ = exp(β₀(ℰ₀))` factorization of `exp(β₀(ℰ^±))` matching line 2573 with the missing
`1 / n!` restored: `δ * ∑_{n=0}^∞ (δ^n / n!) B_n(β₀)`. -/
theorem exp_beta0_factorization (beta0Deriv : ℕ → ℂ) {deltaE : PowerSeries ℂ}
    (hdelta0 : PowerSeries.constantCoeff deltaE = 0) :
    let delta : ℂ := Complex.exp (beta0Deriv 0)
    PowerSeries.C delta *
        (PowerSeries.exp ℂ).subst
          ((taylorSeriesOfDeriv beta0Deriv).subst deltaE - PowerSeries.C (beta0Deriv 0)) =
      PowerSeries.C delta *
        PowerSeries.completeBellSeries
          (fun m ↦ (m.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE m) := by
  intro delta
  rw [exp_beta0_pert_eq_completeBellSeries beta0Deriv hdelta0]

/-- Transseries log coefficient `L_n` in `log(1 + e^{β_0(ℰ^±)}) = ∑_{n≥1} L_n δ^n` (line 2594). -/
noncomputable def transLogCoeff (Bbeta0 : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (1 / (n.factorial : ℂ)) * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k + 1) * ((k - 1).factorial : ℂ) *
        Combinatorics.incompleteBellPoly n k (fun m ↦ (m : ℂ) * Bbeta0 (m - 1))

theorem transLogCoeff_def :
    transLogCoeff = fun Bbeta0 n ↦
      if n = 0 then 0 else
        (1 / (n.factorial : ℂ)) * ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (k + 1) * ((k - 1).factorial : ℂ) *
            Combinatorics.incompleteBellPoly n k (fun m ↦ (m : ℂ) * Bbeta0 (m - 1)) := by
  rfl

/-- Formal `log(1 + e^{β_0(ℰ^±)})` series in the transseries variable `X = δ`. -/
noncomputable def transLogSeries (beta0Deriv : ℕ → ℂ) (deltaE : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.logOf
    (1 + PowerSeries.X *
      (PowerSeries.exp ℂ).subst
        ((taylorSeriesOfDeriv beta0Deriv).subst deltaE - PowerSeries.C (beta0Deriv 0)))

theorem transLogSeries_def :
    transLogSeries = fun beta0Deriv deltaE ↦ PowerSeries.logOf
      (1 + PowerSeries.X *
        (PowerSeries.exp ℂ).subst
          ((taylorSeriesOfDeriv beta0Deriv).subst deltaE - PowerSeries.C (beta0Deriv 0))) := by
  rfl

@[simp]
theorem constantCoeff_transLogSeries (beta0Deriv : ℕ → ℂ) (deltaE : PowerSeries ℂ) :
    PowerSeries.constantCoeff (transLogSeries beta0Deriv deltaE) = 0 := by
  rw [transLogSeries_def]
  dsimp only
  exact PowerSeries.constantCoeff_logOf (by simp)

/-- Rewriting `transLogSeries` directly via `completeBellSeries` after factoring out
`δ = exp(β₀(ℰ₀))` (`\label{app:large q and N expansion}`, line 2573). -/
theorem transLogSeries_eq_logOf_completeBellSeries (beta0Deriv : ℕ → ℂ)
    {deltaE : PowerSeries ℂ} (hdelta0 : PowerSeries.constantCoeff deltaE = 0) :
    transLogSeries beta0Deriv deltaE =
      PowerSeries.logOf
        (1 + PowerSeries.X *
          PowerSeries.completeBellSeries
            (fun m ↦ (m.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE m)) := by
  rw [transLogSeries_def]
  dsimp only
  rw [exp_beta0_pert_eq_completeBellSeries beta0Deriv hdelta0]

/-- Coefficient formula for `transLogSeries` matching `L_n` (line 2594) verbatim, showing
that `L_n` depends only on `coeff j deltaE` for `j < n`. -/
theorem coeff_transLogSeries_eq_transLogCoeff (beta0Deriv : ℕ → ℂ) {deltaE : PowerSeries ℂ}
    (hdelta0 : PowerSeries.constantCoeff deltaE = 0) (n : ℕ) :
    PowerSeries.coeff n (transLogSeries beta0Deriv deltaE) =
      transLogCoeff
        (fun m ↦ Combinatorics.completeBellPoly m
          (fun j ↦ (j.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE j)) n := by
  let Bbeta0 : ℕ → ℂ := fun m ↦
    Combinatorics.completeBellPoly m
      (fun j ↦ (j.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE j)
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_transLogSeries,
      transLogCoeff_def]
    simp
  | succ n =>
    let f : PowerSeries ℂ :=
      PowerSeries.X *
        (PowerSeries.exp ℂ).subst
          ((taylorSeriesOfDeriv beta0Deriv).subst deltaE - PowerSeries.C (beta0Deriv 0))
    have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
    have hlog : transLogSeries beta0Deriv deltaE = (PowerSeries.log ℂ).subst f := by
      rw [transLogSeries_def]
      dsimp only
      rw [PowerSeries.logOf_eq]
      simp [f]
    rw [hlog, faa_di_bruno_coeff_subst hf0 (Nat.succ_pos n), transLogCoeff_def]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [PowerSeries.coeff_log, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    have hfac : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      ring
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbell : Combinatorics.incompleteBellPoly (n + 1) k
          (fun j ↦ (j.factorial : ℂ) * PowerSeries.coeff j f) =
        Combinatorics.incompleteBellPoly (n + 1) k (fun m ↦ (m : ℂ) * Bbeta0 (m - 1)) := by
      refine Combinatorics.incompleteBellPoly_congr fun j hj1 _ ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [show f = PowerSeries.X * PowerSeries.completeBellSeries
            (fun r ↦ (r.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE r) from by
          simp only [f, exp_beta0_pert_eq_completeBellSeries beta0Deriv hdelta0],
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_completeBellSeries,
        map_inv₀, map_natCast, Nat.add_sub_cancel]
      have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ]
      push_cast
      dsimp only [Bbeta0]
      field_simp
    rw [hbell]
    push_cast [hfac]
    dsimp only [Bbeta0]
    field_simp

private lemma coeff_transLogSeries_eq_trunc (beta0Deriv : ℕ → ℂ) {deltaE : PowerSeries ℂ}
    (hdelta0 : PowerSeries.constantCoeff deltaE = 0) (n : ℕ) :
    PowerSeries.coeff n (transLogSeries beta0Deriv deltaE) =
      PowerSeries.coeff n
        (transLogSeries beta0Deriv
          ((PowerSeries.trunc n deltaE : Polynomial ℂ) : PowerSeries ℂ)) := by
  let d' : PowerSeries ℂ := (PowerSeries.trunc n deltaE : Polynomial ℂ)
  have hd'0 : PowerSeries.constantCoeff d' = 0 := by
    cases n with
    | zero => simp [d']
    | succ m =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos m) h,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hdelta0]
  have hagree : ∀ m, m < n → PowerSeries.coeff m deltaE = PowerSeries.coeff m d' := fun m hm ↦ by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_transLogSeries, constantCoeff_transLogSeries]
  | succ m =>
    rw [coeff_transLogSeries_eq_transLogCoeff beta0Deriv hdelta0 (m + 1),
      coeff_transLogSeries_eq_transLogCoeff beta0Deriv hd'0 (m + 1), transLogCoeff_def]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Combinatorics.incompleteBellPoly_congr fun j _ _ ↦ ?_
    congr 1
    refine Combinatorics.completeBellPoly_congr fun r _ _ ↦ ?_
    congr 1
    rw [transBeta0Coeff_def]
    dsimp only
    rw [seriesD_eq_coeff, seriesD_eq_coeff]
    exact coeff_subst_congr_trunc hdelta0 hd'0 fun s hs ↦ hagree s (by omega)

/-- Truncated polynomials generating the unique transseries increment `Δℰ = ℰ^± - ℰ₀` solving
`\label{alpha0 np condition}` (`α₀(ℰ^±) = 2 π i (N + 1/2) ∓ log(1 + e^{β₀(ℰ^±)})`). -/
noncomputable def wkbTransETrunc (alpha0Taylor : PowerSeries ℂ) (x₀ : ℂ) (beta0Deriv : ℕ → ℂ)
    (sign : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | n + 1 =>
      let T := wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign n
      T + Polynomial.C
        (PowerSeries.coeff (n + 1)
          ((wkbE0ShiftInv alpha0Taylor x₀).subst
            ((sign / (2 * Real.pi * Complex.I)) •
              transLogSeries beta0Deriv (T : PowerSeries ℂ)))) *
        Polynomial.X ^ (n + 1)

/-- Formal transseries increment `Δℰ = ∑_{n≥1} ℰ_±^{(n)} δ^n` derived via
`PowerSeries.substInvOfIsUnit` inversion of `α₀`. -/
noncomputable def wkbTransEDelta (alpha0Taylor : PowerSeries ℂ) (x₀ : ℂ) (beta0Deriv : ℕ → ℂ)
    (sign : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign n).coeff n

theorem wkbTransEDelta_def :
    wkbTransEDelta = fun alpha0Taylor x₀ beta0Deriv sign ↦
      PowerSeries.mk fun n ↦ (wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign n).coeff n := by
  rfl

private lemma coeff_wkbTransETrunc_of_le (alpha0Taylor : PowerSeries ℂ) (x₀ : ℂ)
    (beta0Deriv : ℕ → ℂ) (sign : ℂ) :
    ∀ {m n : ℕ}, m ≤ n →
      (wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign n).coeff m =
        (wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign m).coeff m
  | m, n, hmn => by
    induction n with
    | zero =>
      have : m = 0 := Nat.le_zero.mp hmn
      subst this; rfl
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
      · rw [wkbTransETrunc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero, ih (Nat.lt_succ_iff.mp hlt)]
      · rfl

@[simp]
theorem constantCoeff_wkbTransEDelta (alpha0Taylor : PowerSeries ℂ) (x₀ : ℂ)
    (beta0Deriv : ℕ → ℂ) (sign : ℂ) :
    PowerSeries.constantCoeff (wkbTransEDelta alpha0Taylor x₀ beta0Deriv sign) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, wkbTransEDelta_def, PowerSeries.coeff_mk,
    wkbTransETrunc, Polynomial.coeff_zero]

private lemma trunc_wkbTransEDelta (alpha0Taylor : PowerSeries ℂ) (x₀ : ℂ)
    (beta0Deriv : ℕ → ℂ) (sign : ℂ) (n : ℕ) :
    PowerSeries.trunc (n + 1) (wkbTransEDelta alpha0Taylor x₀ beta0Deriv sign) =
      wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign n := by
  ext m
  rw [PowerSeries.coeff_trunc]
  split_ifs with hm
  · rw [wkbTransEDelta_def]
    dsimp only
    rw [PowerSeries.coeff_mk]
    exact (coeff_wkbTransETrunc_of_le alpha0Taylor x₀ beta0Deriv sign (by omega)).symm
  · have hdeg : (wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign n).natDegree ≤ n := by
      clear hm
      induction n with
      | zero => simp [wkbTransETrunc]
      | succ k ih =>
        rw [wkbTransETrunc]
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans ih (Nat.le_succ _)) (Polynomial.natDegree_C_mul_X_pow_le _ _))
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma wkbTransEDelta_eq_subst_of_sol {alpha0Taylor : PowerSeries ℂ} {x₀ : ℂ}
    (h0 : PowerSeries.constantCoeff alpha0Taylor = 2 * Real.pi * Complex.I * x₀)
    (h1 : PowerSeries.coeff 1 alpha0Taylor ≠ 0) (beta0Deriv : ℕ → ℂ) (sign : ℂ)
    {deltaE : PowerSeries ℂ} (hdelta0 : PowerSeries.constantCoeff deltaE = 0)
    (hsol : alpha0Taylor.subst deltaE =
      PowerSeries.C (2 * Real.pi * Complex.I * x₀) + sign • transLogSeries beta0Deriv deltaE) :
    deltaE = (wkbE0ShiftInv alpha0Taylor x₀).subst
      ((sign / (2 * Real.pi * Complex.I)) • transLogSeries beta0Deriv deltaE) := by
  let F : PowerSeries ℂ := (1 / (2 * Real.pi * Complex.I)) •
    (alpha0Taylor - PowerSeries.C (2 * Real.pi * Complex.I * x₀))
  obtain ⟨hF0, _, hleft⟩ := wkbE0ShiftInv_subst_aux h0 h1
  have hsubD : PowerSeries.HasSubst deltaE := PowerSeries.HasSubst.of_constantCoeff_zero' hdelta0
  have hFdelta : F.subst deltaE =
      (sign / (2 * Real.pi * Complex.I)) • transLogSeries beta0Deriv deltaE := by
    rw [show F = (1 / (2 * Real.pi * Complex.I)) •
          (alpha0Taylor - PowerSeries.C (2 * Real.pi * Complex.I * x₀)) from rfl,
      PowerSeries.subst_smul hsubD, PowerSeries.subst_sub hsubD, PowerSeries.subst_C,
      ← PowerSeries.C_apply, hsol, add_sub_cancel_left, smul_smul]
    congr 1
    ring
  have hcomp := PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' hF0) hsubD (wkbE0ShiftInv alpha0Taylor x₀)
  rw [hleft, PowerSeries.subst_X hsubD, hFdelta] at hcomp
  exact hcomp

/-- Fixed-point characterization & corrected `ℰ_±^{(n)}` recurrence
(`\label{mathcal E transseries rec}`, line 2598 with `1 / n!` and the omitted
`(1 / (2 π i))^k` restored) for any solution `Δℰ` of `\label{alpha0 np condition}`
(`sign = -1` for `+`, `+1` for `-`). -/
theorem wkbTransEDelta_fixedPoint_and_recurrence {alpha0Taylor : PowerSeries ℂ} {x₀ : ℂ}
    (h0 : PowerSeries.constantCoeff alpha0Taylor = 2 * Real.pi * Complex.I * x₀)
    (h1 : PowerSeries.coeff 1 alpha0Taylor ≠ 0) (beta0Deriv : ℕ → ℂ) (sign : ℂ) :
    ∃! deltaE : PowerSeries ℂ,
      PowerSeries.constantCoeff deltaE = 0 ∧
        alpha0Taylor.subst deltaE =
          PowerSeries.C (2 * Real.pi * Complex.I * x₀) +
            sign • transLogSeries beta0Deriv deltaE := by
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hinvEq : ∀ deltaE : PowerSeries ℂ, PowerSeries.constantCoeff deltaE = 0 →
      (alpha0Taylor.subst deltaE =
        PowerSeries.C (2 * Real.pi * Complex.I * x₀) + sign • transLogSeries beta0Deriv deltaE ↔
       deltaE = (wkbE0ShiftInv alpha0Taylor x₀).subst
         ((sign / (2 * Real.pi * Complex.I)) • transLogSeries beta0Deriv deltaE)) := by
    intro deltaE hdelta0
    have hsubL : PowerSeries.HasSubst
        ((sign / (2 * Real.pi * Complex.I)) • transLogSeries beta0Deriv deltaE) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    refine ⟨wkbTransEDelta_eq_subst_of_sol h0 h1 beta0Deriv sign hdelta0, fun hde ↦ ?_⟩
    have hcomp := PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_wkbE0ShiftInv alpha0Taylor x₀))
      hsubL alpha0Taylor
    rw [alpha0Taylor_subst_wkbE0ShiftInv h0 h1, ← hde, PowerSeries.subst_add hsubL,
      PowerSeries.subst_C, ← PowerSeries.C_apply, PowerSeries.subst_smul hsubL,
      PowerSeries.subst_X hsubL] at hcomp
    rw [← hcomp, smul_smul]
    congr 2
    field_simp
  let dStar := wkbTransEDelta alpha0Taylor x₀ beta0Deriv sign
  have hdStar0 : PowerSeries.constantCoeff dStar = 0 :=
    constantCoeff_wkbTransEDelta alpha0Taylor x₀ beta0Deriv sign
  have hdStar_fp : dStar = (wkbE0ShiftInv alpha0Taylor x₀).subst
      ((sign / (2 * Real.pi * Complex.I)) • transLogSeries beta0Deriv dStar) := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply dStar, hdStar0,
        coeff_subst_zero_of_constantCoeff_zero (by simp), constantCoeff_wkbE0ShiftInv]
    | succ m =>
      have hLHS : PowerSeries.coeff (m + 1) dStar =
          PowerSeries.coeff (m + 1) ((wkbE0ShiftInv alpha0Taylor x₀).subst
            ((sign / (2 * Real.pi * Complex.I)) •
              transLogSeries beta0Deriv
                ((wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign m : Polynomial ℂ) :
                  PowerSeries ℂ))) := by
        conv_lhs =>
          rw [show dStar = wkbTransEDelta alpha0Taylor x₀ beta0Deriv sign from rfl,
            wkbTransEDelta_def]
          dsimp only
          rw [PowerSeries.coeff_mk]
        rw [wkbTransETrunc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hmdeg : (wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign m).natDegree ≤ m := by
          induction m with
          | zero => simp [wkbTransETrunc]
          | succ k ih =>
            rw [wkbTransETrunc]
            exact le_trans (Polynomial.natDegree_add_le _ _)
              (max_le (le_trans ih (Nat.le_succ _)) (Polynomial.natDegree_C_mul_X_pow_le _ _))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_add]
      rw [hLHS]
      symm
      refine coeff_subst_congr_trunc (by simp) (by simp) fun j _ ↦ ?_
      simp only [PowerSeries.coeff_smul, smul_eq_mul]
      congr 1
      let Tm : PowerSeries ℂ :=
        (wkbTransETrunc alpha0Taylor x₀ beta0Deriv sign m : Polynomial ℂ)
      have hTm0 : PowerSeries.constantCoeff Tm = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        dsimp only [Tm]
        rw [Polynomial.coeff_coe,
          ← trunc_wkbTransEDelta alpha0Taylor x₀ beta0Deriv sign m,
          PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos m) h,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hdStar0]
      rw [coeff_transLogSeries_eq_trunc beta0Deriv hdStar0 j,
        coeff_transLogSeries_eq_trunc beta0Deriv hTm0 j]
      have htrunc : PowerSeries.trunc j dStar = PowerSeries.trunc j Tm := by
        ext r
        rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
        split_ifs with hr
        · have hr' : r < m + 1 := by omega
          dsimp only [Tm]
          rw [Polynomial.coeff_coe, ← trunc_wkbTransEDelta alpha0Taylor x₀ beta0Deriv sign m,
            PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd hr' h]
        · rfl
      rw [htrunc]
  refine ⟨dStar, ⟨hdStar0, (hinvEq dStar hdStar0).mpr hdStar_fp⟩, ?_⟩
  rintro d ⟨hd0, hdsol⟩
  have hdfp := (hinvEq d hd0).mp hdsol
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hd0, hdStar0]
    | succ m =>
      have hL : ∀ j, j ≤ m + 1 →
          PowerSeries.coeff j (transLogSeries beta0Deriv d) =
            PowerSeries.coeff j (transLogSeries beta0Deriv dStar) := by
        intro j hj
        rw [coeff_transLogSeries_eq_trunc beta0Deriv hd0 j,
          coeff_transLogSeries_eq_trunc beta0Deriv hdStar0 j]
        have htruncj : PowerSeries.trunc j d = PowerSeries.trunc j dStar := by
          ext r
          rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
          split_ifs with hr
          · exact ih r (by omega)
          · rfl
        rw [htruncj]
      conv_lhs => rw [hdfp]
      conv_rhs => rw [hdStar_fp]
      refine coeff_subst_congr_trunc (by simp) (by simp) fun j hj ↦ ?_
      simp only [PowerSeries.coeff_smul, smul_eq_mul, hL j hj]

/-- Corrected `ℰ_±^{(n)}` recurrence (`\label{mathcal E transseries rec}`, line 2598 with
`1 / n!` and the factor `(∓ 1 / (2 π i))^k` restored) for any solution `Δℰ` of
`\label{alpha0 np condition}`. -/
theorem coeff_wkbTransEDelta_recurrence {alpha0Taylor : PowerSeries ℂ} {x₀ : ℂ}
    (h0 : PowerSeries.constantCoeff alpha0Taylor = 2 * Real.pi * Complex.I * x₀)
    (h1 : PowerSeries.coeff 1 alpha0Taylor ≠ 0) (beta0Deriv : ℕ → ℂ) (sign : ℂ)
    {deltaE : PowerSeries ℂ} (hdelta0 : PowerSeries.constantCoeff deltaE = 0)
    (hsol : alpha0Taylor.subst deltaE =
      PowerSeries.C (2 * Real.pi * Complex.I * x₀) + sign • transLogSeries beta0Deriv deltaE)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n deltaE =
      (1 / (n.factorial : ℂ)) * ∑ k ∈ Finset.Icc 1 n,
        (sign / (2 * Real.pi * Complex.I)) ^ k *
          ((k.factorial : ℂ) * PowerSeries.coeff k (wkbE0ShiftInv alpha0Taylor x₀)) *
          Combinatorics.incompleteBellPoly n k
            (fun j ↦ (j.factorial : ℂ) *
              transLogCoeff
                (fun m ↦ Combinatorics.completeBellPoly m
                  (fun r ↦ (r.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE r)) j) := by
  have hdelta_eq := wkbTransEDelta_eq_subst_of_sol h0 h1 beta0Deriv sign hdelta0 hsol
  conv_lhs => rw [hdelta_eq]
  rw [faa_di_bruno_coeff_subst (by simp) hn]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : Combinatorics.incompleteBellPoly n k
        (fun j ↦ (j.factorial : ℂ) *
          PowerSeries.coeff j
            ((sign / (2 * Real.pi * Complex.I)) • transLogSeries beta0Deriv deltaE)) =
      (sign / (2 * Real.pi * Complex.I)) ^ k *
        Combinatorics.incompleteBellPoly n k
          (fun j ↦ (j.factorial : ℂ) *
            transLogCoeff
              (fun m ↦ Combinatorics.completeBellPoly m
                (fun r ↦ (r.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE r)) j) := by
    have hcongr' : Combinatorics.incompleteBellPoly n k
          (fun j ↦ (j.factorial : ℂ) *
            PowerSeries.coeff j
              ((sign / (2 * Real.pi * Complex.I)) • transLogSeries beta0Deriv deltaE)) =
        Combinatorics.incompleteBellPoly n k
          (fun j ↦ (sign / (2 * Real.pi * Complex.I)) * ((j.factorial : ℂ) *
            transLogCoeff
              (fun m ↦ Combinatorics.completeBellPoly m
                (fun r ↦ (r.factorial : ℂ) * transBeta0Coeff beta0Deriv deltaE r)) j)) := by
      refine Combinatorics.incompleteBellPoly_congr fun j _ _ ↦ ?_
      rw [PowerSeries.coeff_smul, smul_eq_mul,
        coeff_transLogSeries_eq_transLogCoeff beta0Deriv hdelta0 j]
      ring
    rw [hcongr', Combinatorics.incompleteBellPoly_smul]
  rw [hcongr]
  ring

end

end Papers.arxiv_2606_12529
