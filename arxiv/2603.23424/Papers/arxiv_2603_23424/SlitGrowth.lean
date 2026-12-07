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

public import Papers.arxiv_2603_23424.SlitContinuation
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Canonical Hypergeometric Differential Equation and Slit-Plane Growth at Infinity

Formalizes the bridge from `genHypergeomSeries` and `gpCont` to canonical
`Hypergeometric.generalized` and `Hypergeometric.hypergeometricDiffOp` across the unit-cut slit
plane `cutSlitPlane 1` (`\label{prop:Gp-hypergeom}`, `\label{lem:reduced-hypergeom-data}`,
`\label{lem:xi-one-exponents}`), together with the global slit-plane growth bound
`\label{lem:Gp-infty}` (`\eqref{eq:Gp-infty}`, `\eqref{eq:Fp-zero}`) for $\mathcal G_p(u)$ as
$|u| \to \infty$ in $\mathbb{C} \setminus [\zeta_c^2, \infty)$ and for
$F_p(\eta) := \eta^{-1} \mathcal G_p(1/\eta)$ as $\eta \to 0$ outside $[0, \zeta_c^{-2}]$ in
Section `\ref{sec:regime-2}` of `arXiv:2603.23424v2`.

## Main declarations

* Canonical hypergeometric and Fuchsian ODE bridges:
  `genHypergeomCoeff_mul_pow_eq_generalizedCoeff`,
  `genHypergeomSeries_eq_hypergeometric_generalized`,
  `gpAlphaVec`, `gpBetaVec`, `gpReducedAlphaList`, `gpReducedBetaList`, `gpReducedOrder`,
  `gpReducedAlphaVec`, `gpReducedBetaVec`,
  `gpCont_eq_hypergeometric_generalized`, `gpCont_eq_reduced_hypergeometric_generalized`,
  `hypergeometricDiffOp_generalized_eq_zero`,
  `gpCont_hypergeometricDiffOp_eq_zero`, `gpCont_reduced_hypergeometricDiffOp_eq_zero`.
* Slit-plane Raney bounds and growth at infinity (`\label{lem:Gp-infty}`):
  `exists_raneyStieltjes_slit_bounds`, `abs_raneyDensity_le`,
  `exists_norm_gpCont_le`, `gpCont_isBigO_infty`,
  `gpReciprocal`, `analyticOnNhd_gpReciprocal`,
  `exists_norm_gpReciprocal_le`, `gpReciprocal_isBigO_zero`, `gpReciprocal_isBigO_nhdsNE_zero`,
  `lem_gp_infty`.

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex` of `arXiv:2603.23424v2`) and
  Section `\ref{sec:univalence}` (`sections/univalence.tex`):
  `\label{prop:Gp-hypergeom}`, `\label{lem:reduced-hypergeom-data}`,
  `\label{lem:xi-one-exponents}`, `\label{lem:Gp-infty}` (`\eqref{eq:Gp-infty}`,
  `\eqref{eq:Fp-zero}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23424

open Asymptotics Filter Finset MeasureTheory Polynomial Set Topology
open scoped ENNReal Filter NNReal Topology

/-! ### 1. Canonical `Hypergeometric.generalized` and Fuchsian ODE Bridge -/

section HypergeometricODEBridge

private lemma list_map_prod_eq_fin_prod (L : List ℂ) (f : ℂ → ℂ) :
    (L.map f).prod = ∏ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a as ih => rw [List.map_cons, List.prod_cons, ih]; simp [Fin.prod_univ_succ]

/-- Bridge from list-indexed `genHypergeomCoeff αs βs m * z ^ m` to canonical `Fin`-indexed
`Hypergeometric.generalizedCoeff`. -/
theorem genHypergeomCoeff_mul_pow_eq_generalizedCoeff (αs βs : List ℂ) (z : ℂ) (m : ℕ) :
    genHypergeomCoeff αs βs m * z ^ m =
      Hypergeometric.generalizedCoeff
        (fun i : Fin αs.length ↦ αs[i]) (fun j : Fin βs.length ↦ βs[j]) z m := by
  change ((αs.map fun a ↦ (ascPochhammer ℂ m).eval a).prod) /
      ((m.factorial : ℂ) * (βs.map fun b ↦ (ascPochhammer ℂ m).eval b).prod) * z ^ m = _
  rw [Hypergeometric.generalizedCoeff_def, list_map_prod_eq_fin_prod, list_map_prod_eq_fin_prod,
    div_mul_eq_mul_div]

/-- Bridge from list-indexed `genHypergeomSeries` to canonical `Hypergeometric.generalized`. -/
theorem genHypergeomSeries_eq_hypergeometric_generalized (αs βs : List ℂ) (z : ℂ) :
    genHypergeomSeries αs βs z =
      Hypergeometric.generalized
        (fun i : Fin αs.length ↦ αs[i]) (fun j : Fin βs.length ↦ βs[j]) z := by
  rw [genHypergeomSeries_def, Hypergeometric.generalized_def]
  exact tsum_congr fun m ↦ genHypergeomCoeff_mul_pow_eq_generalizedCoeff αs βs z m

/-- Canonical `Fin`-indexed upper parameter vector of $\mathcal G_p$ (`\label{prop:Gp-hypergeom}`).
-/
noncomputable def gpAlphaVec (s p : ℕ) : Fin (gpAlphaList s p).length → ℂ :=
  fun i ↦ (gpAlphaList s p)[i]

theorem gpAlphaVec_def (s p : ℕ) :
    gpAlphaVec s p = fun i : Fin (gpAlphaList s p).length ↦ (gpAlphaList s p)[i] := by rfl

@[simp] theorem gpAlphaVec_apply (s p : ℕ) (i : Fin (gpAlphaList s p).length) :
    gpAlphaVec s p i = (gpAlphaList s p)[i] := by rfl

/-- Canonical `Fin`-indexed lower parameter vector of $\mathcal G_p$ (`\label{prop:Gp-hypergeom}`).
-/
noncomputable def gpBetaVec (s p : ℕ) : Fin (gpBetaList s p).length → ℂ :=
  fun j ↦ (gpBetaList s p)[j]

theorem gpBetaVec_def (s p : ℕ) :
    gpBetaVec s p = fun j : Fin (gpBetaList s p).length ↦ (gpBetaList s p)[j] := by rfl

@[simp] theorem gpBetaVec_apply (s p : ℕ) (j : Fin (gpBetaList s p).length) :
    gpBetaVec s p j = (gpBetaList s p)[j] := by rfl

/-- Reduced upper hypergeometric parameter list after cancelling common upper and lower parameters
(`\label{lem:reduced-hypergeom-data}`). -/
noncomputable def gpReducedAlphaList (s p : ℕ) : List ℂ :=
  (cancelCommonParams (gpAlphaList s p) (gpBetaList s p)).1

theorem gpReducedAlphaList_def (s p : ℕ) :
    gpReducedAlphaList s p = (cancelCommonParams (gpAlphaList s p) (gpBetaList s p)).1 := by rfl

/-- Reduced lower hypergeometric parameter list after cancelling common upper and lower parameters
(`\label{lem:reduced-hypergeom-data}`). -/
noncomputable def gpReducedBetaList (s p : ℕ) : List ℂ :=
  (cancelCommonParams (gpAlphaList s p) (gpBetaList s p)).2

theorem gpReducedBetaList_def (s p : ℕ) :
    gpReducedBetaList s p = (cancelCommonParams (gpAlphaList s p) (gpBetaList s p)).2 := by rfl

/-- Reduced lower parameter count $q_p$ in ${}_{q_p+1}F_{q_p}$
(`\label{lem:reduced-hypergeom-data}`). -/
noncomputable def gpReducedOrder (s p : ℕ) : ℕ := (gpReducedBetaList s p).length

theorem gpReducedOrder_def (s p : ℕ) : gpReducedOrder s p = (gpReducedBetaList s p).length := by
  rfl

/-- Positivity $q_p \ge 1$ of `gpReducedOrder s p` (`\label{lem:reduced-hypergeom-data}`). -/
theorem one_le_gpReducedOrder {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) : 1 ≤ gpReducedOrder s p :=
  (gp_reduced_hypergeom_data hs hp).1

/-- Canonical `Fin`-indexed reduced upper parameter vector (`\label{lem:reduced-hypergeom-data}`).
-/
noncomputable def gpReducedAlphaVec (s p : ℕ) : Fin (gpReducedAlphaList s p).length → ℂ :=
  fun i ↦ (gpReducedAlphaList s p)[i]

theorem gpReducedAlphaVec_def (s p : ℕ) :
    gpReducedAlphaVec s p =
      fun i : Fin (gpReducedAlphaList s p).length ↦ (gpReducedAlphaList s p)[i] := by rfl

@[simp] theorem gpReducedAlphaVec_apply (s p : ℕ) (i : Fin (gpReducedAlphaList s p).length) :
    gpReducedAlphaVec s p i = (gpReducedAlphaList s p)[i] := by rfl

/-- Canonical `Fin`-indexed reduced lower parameter vector (`\label{lem:reduced-hypergeom-data}`).
-/
noncomputable def gpReducedBetaVec (s p : ℕ) : Fin (gpReducedBetaList s p).length → ℂ :=
  fun j ↦ (gpReducedBetaList s p)[j]

theorem gpReducedBetaVec_def (s p : ℕ) :
    gpReducedBetaVec s p =
      fun j : Fin (gpReducedBetaList s p).length ↦ (gpReducedBetaList s p)[j] := by rfl

@[simp] theorem gpReducedBetaVec_apply (s p : ℕ) (j : Fin (gpReducedBetaList s p).length) :
    gpReducedBetaVec s p j = (gpReducedBetaList s p)[j] := by rfl

/-- Length relation `(gpBetaList s p).length + 1 = (gpAlphaList s p).length` (`= 2 * s`) for
`2 ≤ s`. -/
theorem gpBetaList_length_add_one_eq {s : ℕ} (hs : 2 ≤ s) (p : ℕ) :
    (gpBetaList s p).length + 1 = (gpAlphaList s p).length := by
  rw [gpAlphaList_length, gpBetaList_length (by omega : 1 ≤ s)]; omega

/-- Length relation `(gpReducedBetaList s p).length + 1 = (gpReducedAlphaList s p).length` for
`2 ≤ s` and `1 ≤ p` (`\label{lem:reduced-hypergeom-data}`). -/
theorem gpReducedBetaList_length_add_one_eq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (gpReducedBetaList s p).length + 1 = (gpReducedAlphaList s p).length :=
  (gp_reduced_hypergeom_data hs hp).2.2.1.symm

private lemma inv_zetaC_sq_mul_eq_div (s : ℕ) (u : ℂ) :
    (((zetaC s)⁻¹ ^ 2 : ℝ) : ℂ) * u = u / ((zetaC s ^ 2 : ℝ) : ℂ) := by
  rw [inv_pow, Complex.ofReal_inv, inv_mul_eq_div]

/-- **Unreduced canonical hypergeometric representation (`\label{prop:Gp-hypergeom}`):**
on `‖u‖ < zetaC s ^ 2`, `gpCont s p u` agrees with
`Hypergeometric.generalized (gpAlphaVec s p) (gpBetaVec s p) (u / ζ_c^2)`. -/
theorem gpCont_eq_hypergeometric_generalized {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ < zetaC s ^ 2) :
    gpCont s p u =
      Hypergeometric.generalized (gpAlphaVec s p) (gpBetaVec s p)
        (u / ((zetaC s ^ 2 : ℝ) : ℂ)) := by
  rw [gpCont_eq_gpPowerSeries hs hp hu, gpPowerSeries_eq_genHypergeomSeries hs hp u,
    inv_zetaC_sq_mul_eq_div, genHypergeomSeries_eq_hypergeometric_generalized]; rfl

/-- **Reduced canonical hypergeometric representation (`\label{lem:reduced-hypergeom-data}`):**
on `‖u‖ < zetaC s ^ 2`, `gpCont s p u` agrees with
`Hypergeometric.generalized (gpReducedAlphaVec s p) (gpReducedBetaVec s p) (u / ζ_c^2)`. -/
theorem gpCont_eq_reduced_hypergeometric_generalized {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ < zetaC s ^ 2) :
    gpCont s p u =
      Hypergeometric.generalized (gpReducedAlphaVec s p) (gpReducedBetaVec s p)
        (u / ((zetaC s ^ 2 : ℝ) : ℂ)) := by
  rw [gpCont_eq_gpPowerSeries hs hp hu, gpPowerSeries_eq_genHypergeomSeries hs hp u,
    inv_zetaC_sq_mul_eq_div, ← (gp_reduced_hypergeom_data hs hp).2.2.2.2.2.2.2 _,
    ← gpReducedAlphaList_def, ← gpReducedBetaList_def,
    genHypergeomSeries_eq_hypergeometric_generalized]; rfl

private lemma nonResonantLower_of_pos_real {L : List ℂ}
    (hpos : ∀ b ∈ L, ∃ r : ℝ, 0 < r ∧ b = (r : ℂ)) :
    Hypergeometric.NonResonantLower (fun j : Fin L.length ↦ L[j]) := by
  intro j m h0
  obtain ⟨r, hr, hbj⟩ := hpos L[j] (List.getElem_mem _)
  dsimp only at h0
  rw [hbj] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Lower non-resonance of `gpBetaVec s p` for `2 ≤ s`, `1 ≤ p`. -/
theorem nonResonantLower_gpBetaVec {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Hypergeometric.NonResonantLower (gpBetaVec s p) :=
  nonResonantLower_of_pos_real (gpBetaList_pos_real hs hp)

/-- Lower non-resonance of `gpReducedBetaVec s p` for `2 ≤ s`, `1 ≤ p`. -/
theorem nonResonantLower_gpReducedBetaVec {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Hypergeometric.NonResonantLower (gpReducedBetaVec s p) :=
  nonResonantLower_of_pos_real (gp_reduced_hypergeom_data hs hp).2.2.2.2.2.2.1

/-- **Holomorphic unit-disk Fuchsian ODE for ${}_{n+1}F_n$:** for any `α : Fin (n + 1) → ℂ` and
non-resonant `β : Fin n → ℂ`, `Hypergeometric.generalized α β` satisfies
`Hypergeometric.hypergeometricDiffOp α (Fin.cons 1 β) (Hypergeometric.generalized α β) ξ = 0` on
the entire open unit disk `‖ξ‖ < 1`. -/
theorem hypergeometricDiffOp_generalized_eq_zero {n : ℕ} (α : Fin (n + 1) → ℂ)
    {β : Fin n → ℂ} (hβ : Hypergeometric.NonResonantLower β) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    Hypergeometric.hypergeometricDiffOp α (Fin.cons 1 β)
      (Hypergeometric.generalized α β) ξ = 0 := by
  let g : ℂ → ℂ := Hypergeometric.generalized α β
  have hg_sum : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun m : ℕ ↦ Hypergeometric.generalizedCoeff α β 1 m * w ^ m) (g w) :=
    fun w hw ↦ Hypergeometric.hasSum_generalized_of_norm_lt_one (le_refl (n + 1)) α hβ hw
  let P_R : ℂ[X] := Hypergeometric.hypergeometricPolyRight (Fin.cons (1 : ℂ) β)
  let P_L : ℂ[X] := Hypergeometric.hypergeometricPolyLeft α
  have hR := Hypergeometric.hasSum_evalThetaOp_pow_series P_R hg_sum hξ
  have hL := (Hypergeometric.hasSum_evalThetaOp_pow_series P_L hg_sum hξ).mul_left ξ
  have hR_eval : ∀ m : ℕ, P_R.eval (m : ℂ) = (m : ℂ) * ∏ k : Fin n, ((m : ℂ) + (β k - 1)) := by
    intro m; dsimp only [P_R]; rw [Hypergeometric.eval_hypergeometricPolyRight, Fin.prod_univ_succ]
    simp
  have hR_shift : HasSum (fun r : ℕ ↦
      (((r : ℂ) + 1) * ∏ k : Fin n, (β k + (r : ℂ))) *
        (Hypergeometric.generalizedCoeff α β 1 (r + 1) * ξ ^ (r + 1)))
      (Hypergeometric.evalThetaOp P_R g ξ) := by
    rw [← hasSum_nat_add_iff' 1] at hR
    have h0 : ∑ i ∈ range 1,
        P_R.eval (i : ℂ) * Hypergeometric.generalizedCoeff α β 1 i * ξ ^ i = 0 := by
      rw [sum_range_one, hR_eval 0]; simp
    rw [h0, sub_zero] at hR
    refine hR.congr_fun fun r ↦ ?_
    rw [hR_eval (r + 1), Nat.cast_add, Nat.cast_one]
    have hprod : ∏ k : Fin n, ((r : ℂ) + 1 + (β k - 1)) = ∏ k : Fin n, (β k + (r : ℂ)) :=
      prod_congr rfl fun _ _ ↦ by ring
    rw [hprod]; ring
  have hL_eq : HasSum (fun r : ℕ ↦
      (((r : ℂ) + 1) * ∏ k : Fin n, (β k + (r : ℂ))) *
        (Hypergeometric.generalizedCoeff α β 1 (r + 1) * ξ ^ (r + 1)))
      (ξ * Hypergeometric.evalThetaOp P_L g ξ) := by
    refine hL.congr_fun fun r ↦ ?_
    rw [Hypergeometric.eval_hypergeometricPolyLeft]
    have hfac : (((r + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpoch : ∀ k : Fin n, (ascPochhammer ℂ (r + 1)).eval (β k) ≠ 0 := fun k hk0 ↦ by
      rw [ascPochhammer_eval_eq_zero_iff] at hk0
      rcases hk0 with ⟨m, _, hm⟩
      exact hβ k m (by linear_combination hm)
    have hrec := Hypergeometric.mul_generalizedCoeff_succ α β 1 r hfac hpoch
    have hprod_a : ∏ i : Fin (n + 1), ((r : ℂ) + α i) = ∏ i : Fin (n + 1), (α i + (r : ℂ)) :=
      prod_congr rfl fun _ _ ↦ add_comm _ _
    rw [hprod_a, pow_succ]; linear_combination ξ ^ r * ξ * hrec
  rw [Hypergeometric.hypergeometricDiffOp_apply, hR_shift.unique hL_eq, sub_self]

private lemma zetaC_sq_mul_mem_gpSlitPlane {s : ℕ} (hs : 2 ≤ s) {ξ : ℂ}
    (hξ : ξ ∈ cutSlitPlane 1) : ((zetaC s ^ 2 : ℝ) : ℂ) * ξ ∈ gpSlitPlane s := by
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hzc2_ne : ((zetaC s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzc2_pos.ne'
  rw [cutSlitPlane_def] at hξ
  rw [gpSlitPlane_eq_setOf]
  intro x hx hmul
  have hξ_eq : ξ = ((x / zetaC s ^ 2 : ℝ) : ℂ) := by
    calc ξ = (((zetaC s ^ 2 : ℝ) : ℂ) * ξ) / ((zetaC s ^ 2 : ℝ) : ℂ) :=
          (mul_div_cancel_left₀ ξ hzc2_ne).symm
      _ = ((x / zetaC s ^ 2 : ℝ) : ℂ) := by rw [hmul, Complex.ofReal_div]
  exact hξ (x / zetaC s ^ 2) ((one_le_div hzc2_pos).mpr hx) hξ_eq

private lemma generalized_comp_cast_upper {p p' q : ℕ} (h : p' = p) (α : Fin p → ℂ)
    (β : Fin q → ℂ) (z : ℂ) :
    Hypergeometric.generalized (α ∘ Fin.cast h) β z = Hypergeometric.generalized α β z := by
  subst h; rfl

private lemma slit_hypergeometricDiffOp_eq_zero {s p n : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p)
    (α : Fin (n + 1) → ℂ) {β : Fin n → ℂ} (hβ : Hypergeometric.NonResonantLower β)
    (hball : ∀ u : ℂ, ‖u‖ < zetaC s ^ 2 →
      gpCont s p u = Hypergeometric.generalized α β (u / ((zetaC s ^ 2 : ℝ) : ℂ)))
    {ξ : ℂ} (hξ : ξ ∈ cutSlitPlane 1) :
    Hypergeometric.hypergeometricDiffOp α (Fin.cons 1 β)
      (fun w : ℂ ↦ gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * w)) ξ = 0 := by
  let β' : Fin (n + 1) → ℂ := Fin.cons 1 β
  let F : ℂ → ℂ := fun w ↦ gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * w)
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hzc2_ne : ((zetaC s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzc2_pos.ne'
  have hF_an : AnalyticOnNhd ℂ F (cutSlitPlane 1) := fun w hw ↦
    (analyticOnNhd_gpCont hs hp _ (zetaC_sq_mul_mem_gpSlitPlane hs hw)).comp
      (analyticAt_const.mul analyticAt_id)
  have hdiff_an : AnalyticOnNhd ℂ (Hypergeometric.hypergeometricDiffOp α β' F) (cutSlitPlane 1) :=
    fun z hz ↦ by
      rw [Hypergeometric.hypergeometricDiffOp_def]
      exact (Hypergeometric.analyticAt_evalThetaOp _ (hF_an z hz)).sub
        (analyticAt_id.mul (Hypergeometric.analyticAt_evalThetaOp _ (hF_an z hz)))
  have h0_mem : (0 : ℂ) ∈ cutSlitPlane 1 := mem_cutSlitPlane_iff.mpr (Or.inr zero_lt_one)
  have hball_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = Hypergeometric.generalized α β w :=
    fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hu : ‖((zetaC s ^ 2 : ℝ) : ℂ) * w‖ < zetaC s ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hzc2_pos.le]
        exact mul_lt_of_lt_one_right hzc2_pos hw
      dsimp only [F]
      rw [hball _ hu, mul_div_cancel_left₀ w hzc2_ne]
  have hev : Hypergeometric.hypergeometricDiffOp α β' F =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    have hw_ev : F =ᶠ[𝓝 w] Hypergeometric.generalized α β :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hball_eq
    rw [Pi.zero_apply, Hypergeometric.hypergeometricDiffOp_apply,
      Hypergeometric.evalThetaOp_congr_of_eventuallyEq _ hw_ev,
      Hypergeometric.evalThetaOp_congr_of_eventuallyEq _ hw_ev,
      ← Hypergeometric.hypergeometricDiffOp_apply]
    exact hypergeometricDiffOp_generalized_eq_zero α hβ
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  exact hdiff_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (isConnected_cutSlitPlane zero_lt_one).isPreconnected h0_mem hev hξ

/-- **Unreduced Fuchsian hypergeometric ODE on the slit plane (`\label{prop:Gp-hypergeom}`):**
for every `ξ ∈ cutSlitPlane 1`, `w ↦ gpCont s p (ζ_c^2 * w)` satisfies the order-`2s`
generalized hypergeometric differential equation with parameters `gpAlphaVec s p` and
`Fin.cons 1 (gpBetaVec s p)`. -/
theorem gpCont_hypergeometricDiffOp_eq_zero {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {ξ : ℂ}
    (hξ : ξ ∈ cutSlitPlane 1) :
    Hypergeometric.hypergeometricDiffOp
      (gpAlphaVec s p ∘ Fin.cast (gpBetaList_length_add_one_eq hs p))
      (Fin.cons 1 (gpBetaVec s p))
      (fun w : ℂ ↦ gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * w)) ξ = 0 :=
  slit_hypergeometricDiffOp_eq_zero hs hp _ (nonResonantLower_gpBetaVec hs hp)
    (fun _ hu ↦ (gpCont_eq_hypergeometric_generalized hs hp hu).trans
      (generalized_comp_cast_upper _ _ _ _).symm) hξ

/-- **Reduced Fuchsian hypergeometric ODE on the slit plane (`\label{lem:reduced-hypergeom-data}`,
`\label{lem:xi-one-exponents}`):** for every `ξ ∈ cutSlitPlane 1`, `w ↦ gpCont s p (ζ_c^2 * w)`
satisfies the reduced order-`(q_p + 1)` generalized hypergeometric differential equation on
`cutSlitPlane 1`. -/
theorem gpCont_reduced_hypergeometricDiffOp_eq_zero {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {ξ : ℂ}
    (hξ : ξ ∈ cutSlitPlane 1) :
    Hypergeometric.hypergeometricDiffOp
      (gpReducedAlphaVec s p ∘ Fin.cast (gpReducedBetaList_length_add_one_eq hs hp))
      (Fin.cons 1 (gpReducedBetaVec s p))
      (fun w : ℂ ↦ gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * w)) ξ = 0 :=
  slit_hypergeometricDiffOp_eq_zero hs hp _ (nonResonantLower_gpReducedBetaVec hs hp)
    (fun _ hu ↦ (gpCont_eq_reduced_hypergeometric_generalized hs hp hu).trans
      (generalized_comp_cast_upper _ _ _ _).symm) hξ

end HypergeometricODEBridge

/-! ### 2. Slit-Plane Bounds and Growth at Infinity (`\label{lem:Gp-infty}`) -/

section SlitPlaneGrowth

private noncomputable def raneySlitBoundConst (s : ℕ) : ℝ := max 2 (4 / zetaC s)

private lemma two_le_raneySlitBoundConst (s : ℕ) : 2 ≤ raneySlitBoundConst s := le_max_left 2 _

private lemma raneySlitBoundConst_pos (s : ℕ) : 0 < raneySlitBoundConst s :=
  lt_of_lt_of_le zero_lt_two (two_le_raneySlitBoundConst s)

private lemma norm_raneyStieltjes_one_le {s : ℕ} (hs : 2 ≤ s) {w : ℂ}
    (hw : w ∈ raneySlitPlane s) : ‖raneyStieltjes s 1 w‖ ≤ raneySlitBoundConst s := by
  have hzc_pos : 0 < zetaC s := zetaC_pos hs
  rcases le_or_gt ‖w‖ (zetaC s / 2) with hw_le | hw_gt
  · have hw_lt : ‖w‖ < zetaC s := hw_le.trans_lt (half_lt_self hzc_pos)
    rw [raneyStieltjes_eq_UFunc_pow hs le_rfl hw_lt, pow_one]
    have hsum := hasSum_UFunc hs hw_lt
    have hterm : ∀ n : ℕ, ‖(raneyCoeff s 1 n : ℂ) * w ^ n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_intCast,
        abs_of_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)]
      calc (raneyCoeff s 1 n : ℝ) * ‖w‖ ^ n
          ≤ (zetaC s)⁻¹ ^ n * (zetaC s / 2) ^ n :=
            mul_le_mul (raneyCoeff_one_le_inv_zetaC_pow hs n)
              (pow_le_pow_left₀ (norm_nonneg w) hw_le n)
              (pow_nonneg (norm_nonneg w) n) (pow_nonneg (inv_nonneg.mpr hzc_pos.le) n)
        _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; congr 1; field_simp [hzc_pos.ne']
    have hsum_bd := Summable.of_norm_bounded summable_geometric_two hterm
    have hnorm_le : ‖UFunc s w‖ ≤ 2 := by
      rw [← hsum.tsum_eq]
      exact ((norm_tsum_le_tsum_norm hsum_bd.norm).trans
        (hsum_bd.norm.tsum_le_tsum hterm summable_geometric_two)).trans_eq tsum_geometric_two
    exact hnorm_le.trans (two_le_raneySlitBoundConst s)
  · by_contra hgt; push Not at hgt
    set U : ℂ := raneyStieltjes s 1 w
    have hU2 : 2 < ‖U‖ := (two_le_raneySlitBoundConst s).trans_lt hgt
    have hU4 : 4 / zetaC s < ‖U‖ := (le_max_right 2 (4 / zetaC s)).trans_lt hgt
    have hsub : w * U ^ s = U - 1 := by
      linear_combination -(raneyStieltjes_functional_eq hs le_rfl hw).1
    have hprod_le : ‖w‖ * ‖U‖ ^ s ≤ ‖U‖ + 1 := by
      calc ‖w‖ * ‖U‖ ^ s = ‖w * U ^ s‖ := by rw [norm_mul, norm_pow]
        _ = ‖U - 1‖ := by rw [hsub]
        _ ≤ ‖U‖ + 1 := by simpa using norm_sub_le U 1
    have hpow_ge : ‖U‖ ^ 2 ≤ ‖U‖ ^ s := pow_le_pow_right₀ (by linarith) hs
    have hmul_gt : 2 < (zetaC s / 2) * ‖U‖ := by
      calc (2 : ℝ) = (zetaC s / 2) * (4 / zetaC s) := by field_simp [hzc_pos.ne']; ring
        _ < (zetaC s / 2) * ‖U‖ := mul_lt_mul_of_pos_left hU4 (half_pos hzc_pos)
    have hsq_gt : 2 * ‖U‖ < (zetaC s / 2) * ‖U‖ ^ 2 := by
      calc 2 * ‖U‖ < ((zetaC s / 2) * ‖U‖) * ‖U‖ :=
            mul_lt_mul_of_pos_right hmul_gt (by linarith)
        _ = (zetaC s / 2) * ‖U‖ ^ 2 := by ring
    have hchain : (zetaC s / 2) * ‖U‖ ^ 2 ≤ ‖w‖ * ‖U‖ ^ s :=
      (mul_le_mul_of_nonneg_left hpow_ge (half_pos hzc_pos).le).trans
        (mul_le_mul_of_nonneg_right hw_gt.le (by positivity))
    linarith

private lemma norm_raneyStieltjes_one_decay {s : ℕ} (hs : 2 ≤ s) {w : ℂ}
    (hw : w ∈ raneySlitPlane s) (hw0 : w ≠ 0) :
    ‖raneyStieltjes s 1 w‖ ≤ ((raneySlitBoundConst s + 1) / ‖w‖) ^ ((1 : ℝ) / s) := by
  set U : ℂ := raneyStieltjes s 1 w
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hsub : w * U ^ s = U - 1 := by
    linear_combination -(raneyStieltjes_functional_eq hs le_rfl hw).1
  have hprod_le : ‖w‖ * ‖U‖ ^ s ≤ raneySlitBoundConst s + 1 := by
    calc ‖w‖ * ‖U‖ ^ s = ‖w * U ^ s‖ := by rw [norm_mul, norm_pow]
      _ = ‖U - 1‖ := by rw [hsub]
      _ ≤ ‖U‖ + 1 := by simpa using norm_sub_le U 1
      _ ≤ raneySlitBoundConst s + 1 := by linarith [norm_raneyStieltjes_one_le hs hw]
  have hpow_le : ‖U‖ ^ s ≤ (raneySlitBoundConst s + 1) / ‖w‖ := by
    rw [le_div_iff₀ hw_pos, mul_comm]; exact hprod_le
  have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg U) s) hpow_le
    (div_nonneg zero_le_one hs_pos.le)
  rwa [← Real.rpow_natCast ‖U‖ s, ← Real.rpow_mul (norm_nonneg U),
    mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hrpow

/-- **Global slit-plane boundedness and algebraic decay of `raneyStieltjes s p`:**
for `2 ≤ s` and `1 ≤ p`, there exists `M₀ > 0` (depending only on `s`) such that for all
`w ∈ raneySlitPlane s`, `‖raneyStieltjes s p w‖ ≤ M₀ ^ p` and, for `w ≠ 0`,
`‖raneyStieltjes s p w‖ ≤ (M₀ + 1) ^ ((p : ℝ) / s) * ‖w‖ ^ (-(p : ℝ) / s)`. -/
theorem exists_raneyStieltjes_slit_bounds {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∃ M₀ > 0, ∀ w ∈ raneySlitPlane s,
      ‖raneyStieltjes s p w‖ ≤ M₀ ^ p ∧
        (w ≠ 0 → ‖raneyStieltjes s p w‖ ≤ (M₀ + 1) ^ ((p : ℝ) / s) * ‖w‖ ^ (-(p : ℝ) / s)) := by
  refine ⟨raneySlitBoundConst s, raneySlitBoundConst_pos s, fun w hw ↦ ?_⟩
  rw [(raneyStieltjes_functional_eq hs hp hw).2, norm_pow]
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) (norm_raneyStieltjes_one_le hs hw) p, fun hw0 ↦ ?_⟩
  have hM1_nn : 0 ≤ raneySlitBoundConst s + 1 := by linarith [raneySlitBoundConst_pos s]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  calc ‖raneyStieltjes s 1 w‖ ^ p
      ≤ (((raneySlitBoundConst s + 1) / ‖w‖) ^ ((1 : ℝ) / s)) ^ p :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_raneyStieltjes_one_decay hs hw hw0) p
    _ = ((raneySlitBoundConst s + 1) / ‖w‖) ^ ((p : ℝ) / s) := by
        rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (div_nonneg hM1_nn hw_pos.le)]; congr 1; ring
    _ = (raneySlitBoundConst s + 1) ^ ((p : ℝ) / s) * ‖w‖ ^ (-(p : ℝ) / s) := by
        rw [Real.div_rpow hM1_nn hw_pos.le, div_eq_mul_inv,
          show -(p : ℝ) / s = -((p : ℝ) / s) by ring, Real.rpow_neg hw_pos.le]

/-- Endpoint power-law bound on the Raney spectral density `raneyDensity s p` on `(0, τ_s)`:
`|\omega_{s,p}(x)| \le \pi^{-1} x^{p/s - 1}`. -/
theorem abs_raneyDensity_le {s : ℕ} (hs : 2 ≤ s) (p : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (tauS s)) :
    |raneyDensity s p x| ≤ Real.pi⁻¹ * x ^ ((p : ℝ) / s - 1) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < x := hx.1
  let θ := raneyTheta s x
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / s) := raneyTheta_mem_Ioo hs hx
  have hR_pos : 0 < raneyCurveR s θ := raneyCurveR_pos hs hθ
  have hR_pow_s : raneyCurveR s θ ^ s ≤ x :=
    raneyCurveT_raneyTheta hs hx ▸ raneyCurveR_pow_le_raneyCurveT hs hθ
  have hR_le : raneyCurveR s θ ≤ x ^ ((1 : ℝ) / s) := by
    have hr := Real.rpow_le_rpow (pow_nonneg hR_pos.le s) hR_pow_s
      (div_nonneg zero_le_one hs_pos.le)
    rwa [← Real.rpow_natCast (raneyCurveR s θ) s, ← Real.rpow_mul hR_pos.le,
      mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hr
  have hR_pow_p : raneyCurveR s θ ^ p ≤ x ^ ((p : ℝ) / s) := by
    calc raneyCurveR s θ ^ p ≤ (x ^ ((1 : ℝ) / s)) ^ p := pow_le_pow_left₀ hR_pos.le hR_le p
      _ = x ^ ((p : ℝ) / s) := by
          rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hrd : raneyDensity s p x =
      1 / (Real.pi * x) * (raneyCurveR s θ) ^ p * Real.sin ((p : ℝ) * θ) :=
    ite_eq_left_iff.mpr fun h ↦ (h hx).elim
  rw [hrd, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos Real.pi_pos hx0)),
    abs_of_pos (pow_pos hR_pos p)]
  calc 1 / (Real.pi * x) * raneyCurveR s θ ^ p * |Real.sin ((p : ℝ) * θ)|
      ≤ 1 / (Real.pi * x) * x ^ ((p : ℝ) / s) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR_pow_p (by positivity))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _ = Real.pi⁻¹ * (x ^ ((p : ℝ) / s) * x ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div, mul_inv]; ring
    _ = Real.pi⁻¹ * x ^ ((p : ℝ) / s - 1) := by rw [← Real.rpow_add hx0, sub_eq_add_neg]

private lemma two_le_tauS {s : ℕ} (hs : 2 ≤ s) : 2 ≤ tauS s := by
  have hs2 : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
  have hM1 : 1 ≤ MVal s ^ (s - 1) := one_le_pow₀ (one_lt_MVal hs).le
  have h1 : ((s : ℝ) * MVal s ^ (s - 1)) * zetaC s = 1 := by
    linear_combination mul_zetaC_mul_MVal_pow hs
  rw [tauS_eq_inv_zetaC, (eq_inv_of_mul_eq_one_left h1).symm]
  nlinarith

/-- **Explicit uniform growth bound at infinity (`\label{lem:Gp-infty}`, `\eqref{eq:Gp-infty}`):**
for `2 ≤ s` and `1 ≤ p`, there exists `C > 0` such that
`‖gpCont s p u‖ ≤ C * (‖u‖ ^ (-p / s) * (1 + Real.log ‖u‖))` for all `u ∈ gpSlitPlane s` with
`2 ≤ ‖u‖`. -/
theorem exists_norm_gpCont_le {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∃ C > 0, ∀ u ∈ gpSlitPlane s, 2 ≤ ‖u‖ →
      ‖gpCont s p u‖ ≤ C * (‖u‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖u‖)) := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_raneyStieltjes_slit_bounds hs hp
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hps_pos : 0 < (p : ℝ) / s := div_pos hp_pos hs_pos
  have htau2 : 2 ≤ tauS s := two_le_tauS hs
  have htau_pos : 0 < tauS s := lt_of_lt_of_le zero_lt_two htau2
  let L₀ : ℝ := max 1 (Real.log (tauS s))
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left 1 _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge1
  let C₁ : ℝ := Real.pi⁻¹ * M₀ ^ p / ((p : ℝ) / s)
  let C₂ : ℝ := Real.pi⁻¹ * (M₀ + 1) ^ ((p : ℝ) / s)
  let C : ℝ := C₁ + C₂ * L₀
  refine ⟨C, by dsimp only [C, C₁, C₂]; positivity, fun u hu hu2 ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_two hu2
  let a : ℝ := ‖u‖⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hu_pos
  have ha_le_half : a ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hu2
  have ha_lt_tau : a < tauS s := by linarith
  have hlog_pos : 0 < Real.log ‖u‖ :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hu2)
  let g₁ : ℝ → ℝ :=
    (Set.Ioc 0 a).indicator fun x ↦ Real.pi⁻¹ * M₀ ^ p * x ^ ((p : ℝ) / s - 1)
  let g₂ : ℝ → ℝ :=
    (Set.Ioc a (tauS s)).indicator fun x ↦ C₂ * ‖u‖ ^ (-(p : ℝ) / s) * x⁻¹
  have hg₁_int : Integrable g₁ volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hg₂_int : Integrable g₂ volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have h0_not : (0 : ℝ) ∉ Set.uIcc a (tauS s) := by
      rw [Set.uIcc_of_le ha_lt_tau.le, Set.mem_Icc]; intro h0; linarith [h0.1]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt_tau.le).mp
      (intervalIntegral.intervalIntegrable_inv (fun _ hx h0 ↦ h0_not (h0 ▸ hx))
        continuousOn_id)).const_mul _
  have hpt : ∀ x : ℝ, ‖(raneyDensity s p x : ℂ) * raneyStieltjes s p (u * (x : ℂ))‖ ≤
      g₁ x + g₂ x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo 0 (tauS s)
    · have hx0 : 0 < x := hx.1
      have hux_mem : u * (x : ℂ) ∈ raneySlitPlane s := mul_ofReal_mem_raneySlitPlane hs hu hx
      have hd_bd := abs_raneyDensity_le hs p hx
      have hrhs_d_nn : 0 ≤ Real.pi⁻¹ * x ^ ((p : ℝ) / s - 1) :=
        mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.rpow_nonneg hx0.le _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases le_or_gt x a with hxa | hax
      · have hx1 : x ∈ Set.Ioc 0 a := ⟨hx0, hxa⟩
        have hx2 : x ∉ Set.Ioc a (tauS s) := fun h ↦ hxa.not_gt h.1
        simp only [g₁, g₂, Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, add_zero]
        calc |raneyDensity s p x| * ‖raneyStieltjes s p (u * (x : ℂ))‖
            ≤ (Real.pi⁻¹ * x ^ ((p : ℝ) / s - 1)) * M₀ ^ p :=
              mul_le_mul hd_bd (hM₀ _ hux_mem).1 (norm_nonneg _) hrhs_d_nn
          _ = Real.pi⁻¹ * M₀ ^ p * x ^ ((p : ℝ) / s - 1) := by ring
      · have hx1 : x ∉ Set.Ioc 0 a := fun h ↦ hax.not_ge h.2
        have hx2 : x ∈ Set.Ioc a (tauS s) := ⟨hax, hx.2.le⟩
        simp only [g₁, g₂, Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_add]
        have hux_ne : u * (x : ℂ) ≠ 0 :=
          mul_ne_zero (norm_ne_zero_iff.mp hu_pos.ne') (Complex.ofReal_ne_zero.mpr hx0.ne')
        have hux_norm : ‖u * (x : ℂ)‖ = ‖u‖ * x := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        have hrs_bd := (hM₀ _ hux_mem).2 hux_ne
        rw [hux_norm, Real.mul_rpow hu_pos.le hx0.le] at hrs_bd
        calc |raneyDensity s p x| * ‖raneyStieltjes s p (u * (x : ℂ))‖
            ≤ (Real.pi⁻¹ * x ^ ((p : ℝ) / s - 1)) *
                ((M₀ + 1) ^ ((p : ℝ) / s) * (‖u‖ ^ (-(p : ℝ) / s) * x ^ (-(p : ℝ) / s))) :=
              mul_le_mul hd_bd hrs_bd (norm_nonneg _) hrhs_d_nn
          _ = C₂ * ‖u‖ ^ (-(p : ℝ) / s) * (x ^ ((p : ℝ) / s - 1) * x ^ (-(p : ℝ) / s)) := by
              dsimp only [C₂]; ring
          _ = C₂ * ‖u‖ ^ (-(p : ℝ) / s) * x⁻¹ := by
              congr 1; rw [← Real.rpow_add hx0, show (p : ℝ) / s - 1 + -(p : ℝ) / s = -1 by ring,
                Real.rpow_neg_one]
    · rw [raneyDensity_eq_zero_of_not_mem s p hx, Complex.ofReal_zero, zero_mul, norm_zero]
      have hg₁_nn : 0 ≤ g₁ x := Set.indicator_nonneg (fun y (hy : y ∈ Set.Ioc 0 a) ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)) x
      have hg₂_nn : 0 ≤ g₂ x := Set.indicator_nonneg (fun y (hy : y ∈ Set.Ioc a (tauS s)) ↦ by
        have hy_pos : 0 < y := ha_pos.trans hy.1
        exact mul_nonneg (mul_nonneg (by dsimp only [C₂]; positivity)
          (Real.rpow_nonneg hu_pos.le _)) (inv_nonneg.mpr hy_pos.le)) x
      linarith
  have hint1 : ∫ x : ℝ, g₁ x = C₁ * ‖u‖ ^ (-(p : ℝ) / s) := by
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le ha_pos.le,
      integral_rpow (Or.inl (by linarith : -1 < (p : ℝ) / s - 1))]
    rw [show (p : ℝ) / s - 1 + 1 = (p : ℝ) / s by ring, Real.zero_rpow hps_pos.ne', sub_zero]
    have ha_rpow : a ^ ((p : ℝ) / s) = ‖u‖ ^ (-(p : ℝ) / s) := by
      dsimp only [a]
      rw [Real.inv_rpow hu_pos.le, show -(p : ℝ) / s = -((p : ℝ) / s) by ring,
        Real.rpow_neg hu_pos.le]
    rw [ha_rpow]; dsimp only [C₁]; ring
  have hint2 : ∫ x : ℝ, g₂ x =
      C₂ * ‖u‖ ^ (-(p : ℝ) / s) * (Real.log (tauS s) + Real.log ‖u‖) := by
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le ha_lt_tau.le, integral_inv_of_pos ha_pos htau_pos]
    rw [show tauS s / a = tauS s * ‖u‖ by dsimp only [a]; rw [div_inv_eq_mul],
      Real.log_mul htau_pos.ne' hu_pos.ne']
  rw [gpCont_eq_integral_raneyStieltjes hs hp hu]
  calc ‖∫ x : ℝ, (raneyDensity s p x : ℂ) * raneyStieltjes s p (u * (x : ℂ))‖
      ≤ ∫ x : ℝ, ‖(raneyDensity s p x : ℂ) * raneyStieltjes s p (u * (x : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (g₁ x + g₂ x) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hg₁_int.add hg₂_int)
          (ae_of_all _ hpt)
    _ = (∫ x : ℝ, g₁ x) + ∫ x : ℝ, g₂ x := integral_add hg₁_int hg₂_int
    _ = C₁ * ‖u‖ ^ (-(p : ℝ) / s) +
          C₂ * ‖u‖ ^ (-(p : ℝ) / s) * (Real.log (tauS s) + Real.log ‖u‖) := by rw [hint1, hint2]
    _ ≤ C₁ * (‖u‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖u‖)) +
          C₂ * ‖u‖ ^ (-(p : ℝ) / s) * (L₀ * (1 + Real.log ‖u‖)) := by
        have h1 : ‖u‖ ^ (-(p : ℝ) / s) ≤ ‖u‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖u‖) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hu_pos.le _) (by linarith)
        have h2 : Real.log (tauS s) + Real.log ‖u‖ ≤ L₀ * (1 + Real.log ‖u‖) := by
          nlinarith [le_max_right 1 (Real.log (tauS s))]
        have hc2_nn : 0 ≤ C₂ * ‖u‖ ^ (-(p : ℝ) / s) :=
          mul_nonneg (by dsimp only [C₂]; positivity) (Real.rpow_nonneg hu_pos.le _)
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by dsimp only [C₁]; positivity))
          (mul_le_mul_of_nonneg_left h2 hc2_nn)
    _ = C * (‖u‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖u‖)) := by dsimp only [C]; ring

/-- Non-emptiness (`Filter.NeBot`) of the slit-plane filter at infinity
`Filter.cocompact ℂ ⊓ 𝓟 (gpSlitPlane s)`. -/
theorem neBot_cocompact_inf_gpSlitPlane (s : ℕ) :
    Filter.NeBot (Filter.cocompact ℂ ⊓ 𝓟 (gpSlitPlane s)) := by
  let seq : ℕ → ℂ := fun n ↦ ((n : ℝ) : ℂ) * Complex.I + Complex.I
  have him : ∀ n : ℕ, (seq n).im = (n : ℝ) + 1 := fun n ↦ by simp [seq]
  have hnorm : Tendsto (fun n : ℕ ↦ ‖seq n‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    calc (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      _ = |(seq n).im| := by rw [him n, abs_of_nonneg (by positivity)]
      _ ≤ ‖seq n‖ := Complex.abs_im_le_norm (seq n)
  have hcoc : Tendsto seq atTop (Filter.cocompact ℂ) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [hnorm.eventually_gt_atTop R] with n hn hmem
    have hle := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    linarith
  have hslit : Tendsto seq atTop (𝓟 (gpSlitPlane s)) :=
    Filter.tendsto_principal.mpr (Eventually.of_forall fun n ↦
      mem_gpSlitPlane_iff.mpr (Or.inl (by rw [him n]; positivity)))
  exact Filter.neBot_of_le (f := Filter.map seq atTop) (le_inf hcoc hslit)

/-- **Slit-plane Big-O growth at infinity (`\label{lem:Gp-infty}`, `\eqref{eq:Gp-infty}`):**
as `|u| → ∞` in `gpSlitPlane s`, $\mathcal G_p(u) = O\bigl(|u|^{-p/s}(1 + \log|u|)\bigr)$. -/
theorem gpCont_isBigO_infty {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    gpCont s p =O[Filter.cocompact ℂ ⊓ 𝓟 (gpSlitPlane s)]
      (fun u : ℂ ↦ ‖u‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖u‖)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_gpCont_le hs hp
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev_norm : ∀ᶠ u : ℂ in Filter.cocompact ℂ ⊓ 𝓟 (gpSlitPlane s), 2 ≤ ‖u‖ :=
    ((tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 2).filter_mono inf_le_left
  have hev_slit : ∀ᶠ u : ℂ in Filter.cocompact ℂ ⊓ 𝓟 (gpSlitPlane s), u ∈ gpSlitPlane s :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ ↦ id)
  filter_upwards [hev_norm, hev_slit] with u hu2 hu
  have hlog_pos : 0 < Real.log ‖u‖ :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hu2)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _) (by linarith))]
  exact hC u hu hu2

/-- Reciprocal resolvent transform $F_p(\eta) := \eta^{-1} \mathcal G_p(1/\eta)$
(`\label{lem:Gp-infty}`). -/
noncomputable def gpReciprocal (s p : ℕ) (η : ℂ) : ℂ := η⁻¹ * gpCont s p η⁻¹

theorem gpReciprocal_def (s p : ℕ) (η : ℂ) : gpReciprocal s p η = η⁻¹ * gpCont s p η⁻¹ := by rfl

/-- Characterization of the complement of `[0, ζ_c^{-2}]` in `ℂ`: `η` avoids `[0, (zetaC s ^ 2)⁻¹]`
if and only if `η ≠ 0` and `η⁻¹ ∈ gpSlitPlane s`. -/
theorem mem_gpReciprocal_slit_iff {s : ℕ} (hs : 2 ≤ s) {η : ℂ} :
    η ∈ {z : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, z ≠ (t : ℂ)} ↔
      η ≠ 0 ∧ η⁻¹ ∈ gpSlitPlane s := by
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  rw [gpSlitPlane_eq_setOf]
  constructor
  · intro hη
    have hη0 : η ≠ 0 := by simpa using hη 0 ⟨le_rfl, inv_nonneg.mpr hzc2_pos.le⟩
    refine ⟨hη0, fun x hx hinv ↦ ?_⟩
    have hx_pos : 0 < x := hzc2_pos.trans_le hx
    have hη_eq : η = ((x⁻¹ : ℝ) : ℂ) := by rw [← inv_inv η, hinv, Complex.ofReal_inv]
    exact hη x⁻¹ ⟨inv_nonneg.mpr hx_pos.le, inv_anti₀ hzc2_pos hx⟩ hη_eq
  · rintro ⟨hη0, hinv⟩ t ht rfl
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h0 ↦ hη0 (by simp [h0.symm]))
    have hge : zetaC s ^ 2 ≤ t⁻¹ := by
      rw [← inv_inv (zetaC s ^ 2)]; exact inv_anti₀ ht_pos ht.2
    exact hinv t⁻¹ hge (Complex.ofReal_inv t).symm

/-- **Holomorphicity of `gpReciprocal s p` outside `[0, ζ_c^{-2}]` (`\label{lem:Gp-infty}`):**
`gpReciprocal s p` is complex-analytic on a neighborhood of every point in
`ℂ \ [0, (zetaC s ^ 2)⁻¹]`. -/
theorem analyticOnNhd_gpReciprocal {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    AnalyticOnNhd ℂ (gpReciprocal s p)
      {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)} := fun η hη ↦ by
  obtain ⟨hη0, hinv⟩ := (mem_gpReciprocal_slit_iff hs).mp hη
  rw [funext (gpReciprocal_def s p)]
  exact (analyticAt_inv hη0).mul
    ((analyticOnNhd_gpCont hs hp η⁻¹ hinv).comp (analyticAt_inv hη0))

/-- **Explicit near-zero bound for `gpReciprocal` (`\label{lem:Gp-infty}`, `\eqref{eq:Fp-zero}`):**
for `2 ≤ s` and `1 ≤ p`, there exists `C > 0` such that for every
`η ∉ [0, (zetaC s ^ 2)⁻¹]` with `‖η‖ ≤ 1 / 2`,
`‖gpReciprocal s p η‖ ≤ C * (‖η‖ ^ (p / s - 1) * (1 + Real.log (1 / ‖η‖)))`. -/
theorem exists_norm_gpReciprocal_le {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∃ C > 0, ∀ η ∈ {z : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, z ≠ (t : ℂ)},
      ‖η‖ ≤ 1 / 2 →
      ‖gpReciprocal s p η‖ ≤ C * (‖η‖ ^ ((p : ℝ) / s - 1) * (1 + Real.log (1 / ‖η‖))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_gpCont_le hs hp
  refine ⟨C, hC_pos, fun η hη hη_le ↦ ?_⟩
  obtain ⟨hη0, hinv⟩ := (mem_gpReciprocal_slit_iff hs).mp hη
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
  have hinv_ge : 2 ≤ ‖η⁻¹‖ := by
    rw [norm_inv]
    exact (show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num).trans_le (inv_anti₀ hη_pos hη_le)
  have hbd := hC η⁻¹ hinv hinv_ge
  have hrpow : (‖η⁻¹‖) ^ (-(p : ℝ) / s) = ‖η‖ ^ ((p : ℝ) / s) := by
    rw [norm_inv, ← Real.rpow_neg_one ‖η‖, ← Real.rpow_mul hη_pos.le]; congr 1; ring
  rw [gpReciprocal_def, norm_mul, norm_inv]
  calc ‖η‖⁻¹ * ‖gpCont s p η⁻¹‖
      ≤ ‖η‖⁻¹ * (C * (‖η⁻¹‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖η⁻¹‖))) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hη_pos.le)
    _ = C * ((‖η‖ ^ ((p : ℝ) / s) * ‖η‖ ^ (-1 : ℝ)) * (1 + Real.log (1 / ‖η‖))) := by
        rw [hrpow, norm_inv, one_div, Real.rpow_neg_one]; ring
    _ = C * (‖η‖ ^ ((p : ℝ) / s - 1) * (1 + Real.log (1 / ‖η‖))) := by
        rw [← Real.rpow_add hη_pos, sub_eq_add_neg]

/-- Non-emptiness (`Filter.NeBot`) of the cut-complement filter at `0`. -/
theorem neBot_nhds_zero_inf_gpReciprocal_domain (s : ℕ) :
    Filter.NeBot
      (𝓝 (0 : ℂ) ⊓ 𝓟 {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)}) := by
  let rseq : ℕ → ℝ := fun n ↦ -(((n + 1 : ℕ) : ℝ)⁻¹)
  let seq : ℕ → ℂ := fun n ↦ (rseq n : ℂ)
  have htend_real : Tendsto rseq atTop (𝓝 (0 : ℝ)) := by
    simpa [rseq] using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).neg
  have htend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have hc := (Complex.continuous_ofReal.tendsto 0).comp htend_real
    rw [Complex.ofReal_zero] at hc
    exact hc.congr fun _ ↦ rfl
  have hmem : Tendsto seq atTop
      (𝓟 {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)}) :=
    Filter.tendsto_principal.mpr (Eventually.of_forall fun n t ht heq ↦ by
      have hre := congrArg Complex.re heq
      simp only [seq, rseq, Complex.ofReal_re] at hre
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      linarith [ht.1])
  exact Filter.neBot_of_le (f := Filter.map seq atTop) (le_inf htend hmem)

/-- **Near-zero Big-O bound for `gpReciprocal` (`\label{lem:Gp-infty}`, `\eqref{eq:Fp-zero}`):**
as `η → 0` outside `[0, (zetaC s ^ 2)⁻¹]`,
$F_p(\eta) = O\bigl(|\eta|^{p/s - 1}(1 + \log(1/|\eta|))\bigr)$. -/
theorem gpReciprocal_isBigO_zero {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    gpReciprocal s p
      =O[𝓝 (0 : ℂ) ⊓ 𝓟 {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)}]
      (fun η : ℂ ↦ ‖η‖ ^ ((p : ℝ) / s - 1) * (1 + Real.log (1 / ‖η‖))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_gpReciprocal_le hs hp
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev_ball : ∀ᶠ η : ℂ in
      𝓝 (0 : ℂ) ⊓ 𝓟 {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)},
      ‖η‖ ≤ 1 / 2 := by
    have hb : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 (by norm_num)
    exact (eventually_of_mem hb fun η hη ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hη; exact hη.le).filter_mono inf_le_left
  have hev_dom : ∀ᶠ η : ℂ in
      𝓝 (0 : ℂ) ⊓ 𝓟 {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)},
      η ∈ {z : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, z ≠ (t : ℂ)} :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ ↦ id)
  filter_upwards [hev_ball, hev_dom] with η hη_le hη
  obtain ⟨hη0, _⟩ := (mem_gpReciprocal_slit_iff hs).mp hη
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
  have hinv_ge : 2 ≤ 1 / ‖η‖ := by
    rw [one_div]
    exact (show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num).trans_le (inv_anti₀ hη_pos hη_le)
  have hlog_pos : 0 < Real.log (1 / ‖η‖) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hinv_ge)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hη_pos.le _) (by linarith))]
  exact hC η hη hη_le

/-- Punctured-neighborhood formulation of `\eqref{eq:Fp-zero}` (`\label{lem:Gp-infty}`). -/
theorem gpReciprocal_isBigO_nhdsNE_zero {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    gpReciprocal s p
      =O[𝓝[≠] (0 : ℂ) ⊓ 𝓟 {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)}]
      (fun η : ℂ ↦ ‖η‖ ^ ((p : ℝ) / s - 1) * (1 + Real.log (1 / ‖η‖))) :=
  (gpReciprocal_isBigO_zero hs hp).mono (inf_le_inf_right _ nhdsWithin_le_nhds)

/-- **Lemma (`\label{lem:Gp-infty}`, growth at infinity and near-zero reciprocal bound):**
combines `\eqref{eq:Gp-infty}` and `\eqref{eq:Fp-zero}` for all `2 ≤ s` and `1 ≤ p`. -/
theorem lem_gp_infty {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (gpCont s p =O[Filter.cocompact ℂ ⊓ 𝓟 (gpSlitPlane s)]
      (fun u : ℂ ↦ ‖u‖ ^ (-(p : ℝ) / s) * (1 + Real.log ‖u‖))) ∧
    (gpReciprocal s p
      =O[𝓝 (0 : ℂ) ⊓ 𝓟 {η : ℂ | ∀ t ∈ Set.Icc (0 : ℝ) (zetaC s ^ 2)⁻¹, η ≠ (t : ℂ)}]
      (fun η : ℂ ↦ ‖η‖ ^ ((p : ℝ) / s - 1) * (1 + Real.log (1 / ‖η‖)))) :=
  ⟨gpCont_isBigO_infty hs hp, gpReciprocal_isBigO_zero hs hp⟩

end SlitPlaneGrowth

end Papers.arxiv_2603_23424
