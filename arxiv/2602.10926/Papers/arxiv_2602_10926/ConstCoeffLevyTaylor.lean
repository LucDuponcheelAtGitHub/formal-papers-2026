module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10926.ConstCoeffLevyMoments

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Directional Taylor Differentiation and Coefficient Matching for Lévy Generators

Auxiliary analytical lemmas supporting Section 8.3b (Theorem 115) of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».levyCumulantSeq`: the cumulant sequence $(a_\alpha)$ associated to a
  unit-ball-truncated Lévy–Khintchine tuple $(b, \Sigma, \nu)$.
* `Papers.«arxiv-2602.10926».coeff_eq_levyCumulantSeq_of_charFun_eq`: extracts the generator
  coefficients of $A \in \mathfrak{d}_{c,+}$ from the characteristic function identity
  $\widehat{\mu}(t) = \exp(\psi_{b,\Sigma,\nu}(t))$.
* `Papers.«arxiv-2602.10926».integral_monomial_eq_coeff_constCoeffExp_of_charFun_eq`: recovers
  $\int x^\alpha\,\mathrm{d}\mu(x) = \alpha!\,(\exp A)_\alpha$ from the characteristic function
  identity $\widehat{\mu}(t) = \exp(\psi_{b,\Sigma,\nu}(t))$ when $A$ matches `levyCumulantSeq`.

## Source correspondence

Supports Chapter 8, Section 8.3 (Theorem 115,
lines 4430–4472) of `arXiv:2602.10926v1`.

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10926

open Filter MeasureTheory MvPolynomial ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory MvPowerSeries.WithPiTopology NNReal RealInnerProductSpace

/-! ### 1. Directional Power Series and Formal Exponential Substitution -/

section DirectionalPowerSeries
variable {n : ℕ}

private def dirSeriesFun (u : Fin n → ℝ) (q : ConstCoeffSeries n) : PowerSeries ℂ :=
  PowerSeries.mk fun k : ℕ ↦
    ∑ α ∈ multiIndexEq n k,
      ((MvPowerSeries.coeff α q : ℝ) : ℂ) * ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j

private lemma coeff_dirSeriesFun (u : Fin n → ℝ) (q : ConstCoeffSeries n) (k : ℕ) :
    PowerSeries.coeff k (dirSeriesFun u q) =
      ∑ α ∈ multiIndexEq n k,
        ((MvPowerSeries.coeff α q : ℝ) : ℂ) * ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j := by
  simp [dirSeriesFun]

private def dirSeries (u : Fin n → ℝ) : ConstCoeffSeries n →ₐ[ℝ] PowerSeries ℂ where
  toFun := dirSeriesFun u
  map_one' := by
    ext k
    rw [coeff_dirSeriesFun]
    rcases k with _ | k
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro α _ h0
        rw [MvPowerSeries.coeff_one, ite_eq_right h0, Complex.ofReal_zero, zero_mul]
      · intro h0
        exact absurd (mem_multiIndexEq.mpr multiDeg_zero) h0
    · rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hne : α ≠ 0 := by
        intro h0
        subst h0
        have := mem_multiIndexEq.mp hα
        rw [multiDeg_zero] at this
        omega
      rw [MvPowerSeries.coeff_one, ite_eq_right hne, Complex.ofReal_zero, zero_mul]
  map_mul' q₁ q₂ := by
    ext k
    rw [coeff_dirSeriesFun, PowerSeries.coeff_mul]
    simp_rw [coeff_dirSeriesFun, MvPowerSeries.coeff_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, Finset.mul_sum]
    have hprod : ∀ (γ : Fin n →₀ ℕ) (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)),
        p ∈ Finset.antidiagonal γ →
        (((MvPowerSeries.coeff p.1 q₁ : ℝ) : ℂ) *
            ((MvPowerSeries.coeff p.2 q₂ : ℝ) : ℂ)) *
          ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ γ j =
        (((MvPowerSeries.coeff p.1 q₁ : ℝ) : ℂ) *
            ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ p.1 j) *
          (((MvPowerSeries.coeff p.2 q₂ : ℝ) : ℂ) *
            ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ p.2 j) :=
      fun γ p hp ↦ by
        have hadd : p.1 + p.2 = γ := Finset.mem_antidiagonal.mp hp
        have hpow : ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ γ j =
            (∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ p.1 j) *
              (∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ p.2 j) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← pow_add, ← Finsupp.add_apply, hadd]
        rw [hpow]
        ring
    calc ∑ γ ∈ multiIndexEq n k, ∑ p ∈ Finset.antidiagonal γ,
            (((MvPowerSeries.coeff p.1 q₁ : ℝ) : ℂ) *
                ((MvPowerSeries.coeff p.2 q₂ : ℝ) : ℂ)) *
              ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ γ j
        = ∑ γ ∈ multiIndexEq n k, ∑ p ∈ Finset.antidiagonal γ,
            (((MvPowerSeries.coeff p.1 q₁ : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ p.1 j) *
              (((MvPowerSeries.coeff p.2 q₂ : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ p.2 j) :=
          Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun p hp ↦ hprod γ p hp
      _ = ∑ a ∈ (multiIndexEq n k).sigma (fun γ ↦ Finset.antidiagonal γ),
            (((MvPowerSeries.coeff a.2.1 q₁ : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ a.2.1 j) *
              (((MvPowerSeries.coeff a.2.2 q₂ : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ a.2.2 j) := by
          rw [Finset.sum_sigma']
      _ = ∑ b ∈ (Finset.antidiagonal k).sigma
              (fun d ↦ multiIndexEq n d.1 ×ˢ multiIndexEq n d.2),
            (((MvPowerSeries.coeff b.2.1 q₁ : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ b.2.1 j) *
              (((MvPowerSeries.coeff b.2.2 q₂ : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ b.2.2 j) := by
          refine Finset.sum_bij (fun a _ ↦ ⟨(multiDeg a.2.1, multiDeg a.2.2), a.2⟩)
            ?_ ?_ ?_ ?_
          · intro a ha
            rw [Finset.mem_sigma] at ha ⊢
            have hdeg := mem_multiIndexEq.mp ha.1
            have hadd := Finset.mem_antidiagonal.mp ha.2
            refine ⟨Finset.mem_antidiagonal.mpr ?_, Finset.mem_product.mpr
              ⟨mem_multiIndexEq.mpr rfl, mem_multiIndexEq.mpr rfl⟩⟩
            rw [← multiDeg_add, hadd, hdeg]
          · intro a₁ ha₁ a₂ ha₂ heq
            rw [Finset.mem_sigma] at ha₁ ha₂
            have h2 : a₁.2 = a₂.2 := by
              have := congrArg Sigma.snd heq
              simpa using this
            have h1 : a₁.1 = a₂.1 := by
              rw [← Finset.mem_antidiagonal.mp ha₁.2, ← Finset.mem_antidiagonal.mp ha₂.2, h2]
            exact Sigma.ext h1 (by simp [h2])
          · intro b hb
            rw [Finset.mem_sigma, Finset.mem_product] at hb
            have hadd_k := Finset.mem_antidiagonal.mp hb.1
            have hb1 := mem_multiIndexEq.mp hb.2.1
            have hb2 := mem_multiIndexEq.mp hb.2.2
            refine ⟨⟨b.2.1 + b.2.2, b.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
            · exact mem_multiIndexEq.mpr (by rw [multiDeg_add, hb1, hb2, hadd_k])
            · exact Finset.mem_antidiagonal.mpr rfl
            · exact Sigma.ext (Prod.ext hb1 hb2) (by simp)
          · intro a _; rfl
      _ = ∑ d ∈ Finset.antidiagonal k,
            ∑ α ∈ multiIndexEq n d.1, ∑ β ∈ multiIndexEq n d.2,
              (((MvPowerSeries.coeff α q₁ : ℝ) : ℂ) *
                  ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j) *
                (((MvPowerSeries.coeff β q₂ : ℝ) : ℂ) *
                  ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ β j) := by
          rw [Finset.sum_sigma]
          dsimp only
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_product]
  map_zero' := by
    ext k
    simp [coeff_dirSeriesFun]
  map_add' q₁ q₂ := by
    ext k
    rw [map_add, coeff_dirSeriesFun, coeff_dirSeriesFun, coeff_dirSeriesFun]
    simp_rw [map_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  commutes' r := by
    ext k
    rw [coeff_dirSeriesFun, MvPowerSeries.algebraMap_apply,
      IsScalarTower.algebraMap_apply ℝ ℂ (PowerSeries ℂ), ← PowerSeries.C_eq_algebraMap,
      show (algebraMap ℝ ℂ r) = (r : ℂ) from rfl, PowerSeries.coeff_C]
    rcases k with _ | k
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro α _ h0; simp [MvPowerSeries.coeff_C, ite_eq_right h0]
      · intro h0; exact absurd (mem_multiIndexEq.mpr multiDeg_zero) h0
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hne : α ≠ 0 := fun h0 ↦ by
        subst h0; have := mem_multiIndexEq.mp hα; rw [multiDeg_zero] at this; omega
      simp [MvPowerSeries.coeff_C, ite_eq_right hne]

private lemma coeff_dirSeries (u : Fin n → ℝ) (q : ConstCoeffSeries n) (k : ℕ) :
    PowerSeries.coeff k (dirSeries u q) =
      ∑ α ∈ multiIndexEq n k,
        ((MvPowerSeries.coeff α q : ℝ) : ℂ) * ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j :=
  coeff_dirSeriesFun u q k

private lemma constantCoeff_dirSeries (u : Fin n → ℝ) (q : ConstCoeffSeries n) :
    PowerSeries.constantCoeff (dirSeries u q) = ((MvPowerSeries.constantCoeff q : ℝ) : ℂ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dirSeries]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro α hα h0
    have := mem_multiIndexEq.mp hα
    exact absurd ((multiDeg_eq_zero_iff α).mp this) h0
  · intro h0
    exact absurd (mem_multiIndexEq.mpr multiDeg_zero) h0

private lemma dirSeries_constCoeffExp (u : Fin n → ℝ) (A : constCoeffLieAlg n) :
    dirSeries u (constCoeffExp A).val =
      PowerSeries.subst (dirSeries u A.1) (PowerSeries.exp ℂ) := by
  have hA0 : PowerSeries.constantCoeff (dirSeries u A.1) = 0 := by
    rw [constantCoeff_dirSeries, mem_constCoeffLieAlg_iff.mp A.2, Complex.ofReal_zero]
  have hsubst : PowerSeries.HasSubst (dirSeries u A.1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hA0
  ext k
  rw [coeff_dirSeries, PowerSeries.coeff_subst' hsubst]
  have hfin : finsum (fun m : ℕ ↦
        PowerSeries.coeff m (PowerSeries.exp ℂ) • PowerSeries.coeff k ((dirSeries u A.1) ^ m)) =
      ∑ m ∈ Finset.range (k + 1),
        (m.factorial : ℂ)⁻¹ * PowerSeries.coeff k (dirSeries u (A.1 ^ m)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_eq_mul, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, one_div,
        ← map_pow (dirSeries u) A.1 m]
    · intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hge
      have hpow0 : PowerSeries.coeff k ((dirSeries u A.1) ^ m) = 0 := by
        rw [← map_pow (dirSeries u) A.1 m, coeff_dirSeries]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hlt : multiDeg α < m := (mem_multiIndexEq.mp hα).symm ▸ Nat.lt_of_succ_le hge
        rw [coeff_pow_eq_zero_of_multiDeg_lt (mem_constCoeffLieAlg_iff.mp A.2) m α hlt,
          Complex.ofReal_zero, zero_mul]
      exact hm (by rw [hpow0, smul_zero])
  rw [hfin]
  have hsum_exp :
      ∑ α ∈ multiIndexEq n k,
          ((MvPowerSeries.coeff α (constCoeffExp A).val : ℝ) : ℂ) *
            ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
        ∑ α ∈ multiIndexEq n k, ∑ m ∈ Finset.range (k + 1),
          (m.factorial : ℂ)⁻¹ *
            (((MvPowerSeries.coeff α (A.1 ^ m) : ℝ) : ℂ) *
              ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j) := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [coeff_constCoeffExp, mem_multiIndexEq.mp hα, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  rw [hsum_exp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum, coeff_dirSeries]

private lemma derivative_dirSeries_constCoeffExp (u : Fin n → ℝ) (A : constCoeffLieAlg n) :
    PowerSeries.derivative (dirSeries u (constCoeffExp A).val) =
      PowerSeries.derivative (dirSeries u A.1) * dirSeries u (constCoeffExp A).val := by
  have hA0 : PowerSeries.constantCoeff (dirSeries u A.1) = 0 := by
    rw [constantCoeff_dirSeries, mem_constCoeffLieAlg_iff.mp A.2, Complex.ofReal_zero]
  have hsubst : PowerSeries.HasSubst (dirSeries u A.1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hA0
  rw [dirSeries_constCoeffExp, PowerSeries.derivative_subst hsubst, PowerSeries.derivative_exp ℂ,
    mul_comm]

private lemma eq_of_dirSeries_eq {q₁ q₂ : ConstCoeffSeries n}
    (h : ∀ u : Fin n → ℝ, dirSeries u q₁ = dirSeries u q₂) : q₁ = q₂ := by
  ext α
  let k := multiDeg α
  have hpoly : ∀ u : Fin n → ℝ,
      ∑ β ∈ multiIndexEq n k, MvPowerSeries.coeff β q₁ * ∏ j : Fin n, u j ^ β j =
        ∑ β ∈ multiIndexEq n k, MvPowerSeries.coeff β q₂ * ∏ j : Fin n, u j ^ β j := fun u ↦ by
    have hc := congrArg (PowerSeries.coeff k) (h u)
    rw [coeff_dirSeries, coeff_dirSeries] at hc
    have hfactor : ∀ q : ConstCoeffSeries n,
        ∑ β ∈ multiIndexEq n k,
            ((MvPowerSeries.coeff β q : ℝ) : ℂ) * ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ β j =
          Complex.I ^ k * ((∑ β ∈ multiIndexEq n k,
            MvPowerSeries.coeff β q * ∏ j : Fin n, u j ^ β j : ℝ) : ℂ) := fun q ↦ by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hdeg := mem_multiIndexEq.mp hβ
      have hprod : ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ β j =
          Complex.I ^ k * ((∏ j : Fin n, u j ^ β j : ℝ) : ℂ) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          ← multiDeg_eq_sum, hdeg, Complex.ofReal_prod, Complex.ofReal_pow, mul_comm]
      rw [hprod, Complex.ofReal_mul]
      ring
    rw [hfactor q₁, hfactor q₂] at hc
    exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero k Complex.I_ne_zero) hc)
  let P₁ : MvPolynomial (Fin n) ℝ :=
    ∑ β ∈ multiIndexEq n k, MvPolynomial.monomial β (MvPowerSeries.coeff β q₁)
  let P₂ : MvPolynomial (Fin n) ℝ :=
    ∑ β ∈ multiIndexEq n k, MvPolynomial.monomial β (MvPowerSeries.coeff β q₂)
  have heval : ∀ u : Fin n → ℝ, MvPolynomial.eval u P₁ = MvPolynomial.eval u P₂ := fun u ↦ by
    have hev (q : ConstCoeffSeries n) :
        MvPolynomial.eval u (∑ β ∈ multiIndexEq n k, MvPolynomial.monomial β
          (MvPowerSeries.coeff β q)) =
          ∑ β ∈ multiIndexEq n k, MvPowerSeries.coeff β q * ∏ j : Fin n, u j ^ β j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), mul_comm]
    rw [hev q₁, hev q₂, hpoly u]
  have hP := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff α) (MvPolynomial.funext heval)
  have hα_mem : α ∈ multiIndexEq n k := mem_multiIndexEq.mpr rfl
  have hc (q : ConstCoeffSeries n) :
      (∑ β ∈ multiIndexEq n k, MvPolynomial.monomial β (MvPowerSeries.coeff β q)).coeff α =
        MvPowerSeries.coeff α q := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [MvPolynomial.coeff_monomial, ite_eq_right hβα]
    · intro hna; exact absurd hα_mem hna
  change P₁.coeff α = P₂.coeff α at hP
  dsimp only [P₁, P₂] at hP
  rwa [hc q₁, hc q₂] at hP

end DirectionalPowerSeries

/-! ### 2. Smooth Taylor Power Series and Exponential ODE Uniqueness -/

section SmoothTaylorODE

private def taylorPS (f : ℝ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

private lemma coeff_taylorPS (f : ℝ → ℂ) (k : ℕ) :
    PowerSeries.coeff k (taylorPS f) = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := by
  simp [taylorPS]

private lemma constantCoeff_taylorPS (f : ℝ → ℂ) :
    PowerSeries.constantCoeff (taylorPS f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_taylorPS, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, iteratedDeriv_zero]

private lemma derivative_taylorPS (f : ℝ → ℂ) :
    PowerSeries.derivative (taylorPS f) = taylorPS (deriv f) := by
  ext k
  rw [PowerSeries.coeff_derivative, coeff_taylorPS, coeff_taylorPS, iteratedDeriv_succ']
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
  field_simp [hk1, hfk]

private lemma taylorPS_exp_deriv_eq {g : ℝ → ℂ}
    (hg : ∀ k : ℕ, ContDiffOn ℝ k g (Set.Ioo (-1 : ℝ) 1)) :
    PowerSeries.derivative (taylorPS fun s : ℝ ↦ Complex.exp (g s)) =
      PowerSeries.derivative (taylorPS g) * taylorPS fun s : ℝ ↦ Complex.exp (g s) := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (g s)
  have hg_cont : ∀ k : ℕ, ContDiffAt ℝ k g 0 := fun k ↦
    (hg k).contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))
  have hf_cont : ∀ k : ℕ, ContDiffAt ℝ k f 0 := fun k ↦
    Complex.contDiff_exp.contDiffAt.comp 0 (hg_cont k)
  have hdg_cont : ∀ k : ℕ, ContDiffAt ℝ k (deriv g) 0 := fun k ↦
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp (hg (k + 1))).2.2.contDiffAt
      (isOpen_Ioo.mem_nhds (by norm_num))
  have hev : deriv f =ᶠ[𝓝 0] deriv g * f := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)] with s hs
    have hd : DifferentiableAt ℝ g s :=
      ((hg 1).differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hexp : HasDerivAt f (Complex.exp (g s) * deriv g s) s := (hd.hasDerivAt).cexp
    change deriv f s = deriv g s * f s
    rw [hexp.deriv, mul_comm]
  ext k
  rw [derivative_taylorPS, derivative_taylorPS, coeff_taylorPS, PowerSeries.coeff_mul]
  rw [Filter.EventuallyEq.iteratedDeriv_eq k hev,
    iteratedDeriv_mul (hdg_cont k) (hf_cont k),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (taylorPS (deriv g)) * PowerSeries.coeff j (taylorPS f)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [coeff_taylorPS, coeff_taylorPS]
  have hchoose : (k.choose i : ℂ) * ((k.factorial : ℂ)⁻¹) =
      (i.factorial : ℂ)⁻¹ * (((k - i).factorial : ℂ)⁻¹) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hik
    have hc : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
        (k.factorial : ℂ) := by exact_mod_cast hnat
    have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hki0 : ((k - i).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hi0, hki0, hk0]
    linear_combination hc
  calc (k.factorial : ℂ)⁻¹ *
        ((k.choose i : ℂ) * iteratedDeriv i (deriv g) 0 * iteratedDeriv (k - i) f 0)
      = ((k.choose i : ℂ) * (k.factorial : ℂ)⁻¹) *
          iteratedDeriv i (deriv g) 0 * iteratedDeriv (k - i) f 0 := by ring
    _ = ((i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹) *
          iteratedDeriv i (deriv g) 0 * iteratedDeriv (k - i) f 0 := by rw [hchoose]
    _ = ((i.factorial : ℂ)⁻¹ * iteratedDeriv i (deriv g) 0) *
          (((k - i).factorial : ℂ)⁻¹ * iteratedDeriv (k - i) f 0) := by ring

private lemma eq_of_derivative_eq_mul {D H₁ H₂ : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff H₁ = PowerSeries.constantCoeff H₂)
    (h1 : PowerSeries.derivative H₁ = D * H₁)
    (h2 : PowerSeries.derivative H₂ = D * H₂) :
    H₁ = H₂ := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ m =>
      have hcoeff (H : PowerSeries ℂ) (hD : PowerSeries.derivative H = D * H) :
          (m + 1 : ℂ) * PowerSeries.coeff (m + 1) H =
            ∑ p ∈ Finset.antidiagonal m,
              PowerSeries.coeff p.1 D * PowerSeries.coeff p.2 H := by
        rw [mul_comm, ← PowerSeries.coeff_derivative, hD, PowerSeries.coeff_mul]
      have hsum :
          ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 D * PowerSeries.coeff p.2 H₁ =
          ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 D * PowerSeries.coeff p.2 H₂ :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hle : p.2 < m + 1 := Nat.lt_succ_of_le
            (by rw [← Finset.mem_antidiagonal.mp hp]; exact le_add_self)
          rw [ih p.2 hle]
      have hm0 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact mul_left_cancel₀ hm0 ((hcoeff H₁ h1).trans (hsum.trans (hcoeff H₂ h2).symm))

end SmoothTaylorODE

/-! ### 3. Characteristic Function Slices and Ball-Truncated Lévy Slices -/

section SliceDerivatives
variable {n : ℕ}

private lemma integral_dotProduct_pow {ν : Measure (Fin n → ℝ)} (k : ℕ)
    (hν : ∀ α ∈ multiIndexEq n k, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) ν)
    (u : Fin n → ℝ) :
    ∫ x : Fin n → ℝ, (u ⬝ᵥ x) ^ k ∂ν =
      ∑ α ∈ multiIndexEq n k, ((k.factorial : ℝ) / (multiFactorial α : ℝ)) *
        (∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν) * (∏ i : Fin n, u i ^ α i) := by
  simp_rw [dotProduct_pow_eq_sum_multiIndexEq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hc : (fun x : Fin n → ℝ ↦ ((k.factorial : ℝ) / (multiFactorial α : ℝ)) *
          (∏ i : Fin n, x i ^ α i) * (∏ i : Fin n, u i ^ α i)) =
        fun x ↦ (((k.factorial : ℝ) / (multiFactorial α : ℝ)) * (∏ i : Fin n, u i ^ α i)) *
          (∏ i : Fin n, x i ^ α i) := funext fun x ↦ by ring
    rw [hc, integral_const_mul]; ring
  · intro α hα
    have hc : (fun x : Fin n → ℝ ↦ ((k.factorial : ℝ) / (multiFactorial α : ℝ)) *
          (∏ i : Fin n, x i ^ α i) * (∏ i : Fin n, u i ^ α i)) =
        fun x ↦ (((k.factorial : ℝ) / (multiFactorial α : ℝ)) * (∏ i : Fin n, u i ^ α i)) *
          (∏ i : Fin n, x i ^ α i) := funext fun x ↦ by ring
    rw [hc]; exact (hν α hα).const_mul _

private def charFunSlice (μ : Measure (Fin n → ℝ)) (u : Fin n → ℝ) (s : ℝ) : ℂ :=
  ∫ x : Fin n → ℝ, Complex.exp ((((s • u) ⬝ᵥ x : ℝ) : ℂ) * Complex.I) ∂μ

private lemma taylorPS_charFunSlice {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hmon : ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ)
    (u : Fin n → ℝ) :
    taylorPS (charFunSlice μ u) = dirSeries u (seqEquivMvPowerSeries n ℝ
      (fun α ↦ (multiFactorial α : ℝ)⁻¹ * ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ)) := by
  let Lu : (Fin n → ℝ) → ℝ := fun x ↦ u ⬝ᵥ x
  have hLu_cont : Continuous Lu :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  let ν : Measure ℝ := μ.map Lu
  have hφ_eq : charFunSlice μ u = charFun ν := funext fun s ↦ by
    rw [charFunSlice, charFun_apply, integral_map hLu_cont.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp ((⟪y, s⟫ : ℂ) * Complex.I)
        ).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hdot : (s • u) ⬝ᵥ x = ⟪Lu x, s⟫ := by
      rw [smul_dotProduct, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm s (u ⬝ᵥ x)]
    rw [hdot]
  have hto_meas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable
  have hmem : ∀ k : ℕ, MemLp (id : ℝ → ℝ) k ν := fun k ↦ by
    rw [memLp_map_measure_iff continuous_id.aestronglyMeasurable hLu_cont.aemeasurable]
    rcases k with _ | k
    · rw [Nat.cast_zero]
      exact memLp_zero_iff_aestronglyMeasurable.mpr hLu_cont.aestronglyMeasurable
    · change MemLp Lu ((k + 1 : ℕ) : ℝ≥0∞) μ
      have hnorm_int : Integrable (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ (k + 1)) μ := by
        have hmem_e := (memLp_map_toLp_of_integrable_monomials hmon (k + 1)).integrable_norm_pow'
        exact (integrable_map_measure (continuous_norm.pow (k + 1)).aestronglyMeasurable
          hto_meas.aemeasurable).mp hmem_e
      have hLu_int : Integrable (fun x : Fin n → ℝ ↦ |Lu x| ^ (k + 1)) μ := by
        refine (hnorm_int.const_mul (‖WithLp.toLp 2 u‖ ^ (k + 1))).mono'
          (hLu_cont.abs.pow (k + 1)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        have hdot : Lu x = ⟪WithLp.toLp 2 x, WithLp.toLp 2 u⟫ := by
          simp only [Lu, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        have hcs : |Lu x| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 x‖ := by
          rw [hdot, mul_comm]
          exact abs_real_inner_le_norm _ _
        exact (pow_le_pow_left₀ (abs_nonneg _) hcs (k + 1)).trans_eq (mul_pow _ _ _)
      have hne0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
      have hnet : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hne0 hnet
        hLu_cont.aestronglyMeasurable]
      have hr : ∫⁻ x : Fin n → ℝ, ‖Lu x‖ₑ ^ ((k + 1 : ℕ) : ℝ≥0∞).toReal ∂μ =
          ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (|Lu x| ^ (k + 1)) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        simp only [ENNReal.toReal_natCast, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_natCast]
      rw [hr]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ pow_nonneg (abs_nonneg _) _)).mp
        hLu_int.2
  ext k
  rw [coeff_taylorPS, coeff_dirSeries, hφ_eq, iteratedDeriv_charFun_zero (hmem k)]
  have hint_pow : ∫ y : ℝ, y ^ k ∂ν = ∫ x : Fin n → ℝ, (u ⬝ᵥ x) ^ k ∂μ := by
    rw [integral_map hLu_cont.aemeasurable (continuous_pow k).aestronglyMeasurable]
  rw [hint_pow]
  have hdot_int : ∫ x : Fin n → ℝ, (u ⬝ᵥ x) ^ k ∂μ =
      ∑ α ∈ multiIndexEq n k, ((k.factorial : ℝ) / (multiFactorial α : ℝ)) *
        (∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ) * (∏ i : Fin n, u i ^ α i) :=
    integral_dotProduct_pow k (fun α _ ↦ hmon α) u
  rw [hdot_int, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [seqEquivMvPowerSeries_apply]
  have hdeg := mem_multiIndexEq.mp hα
  have hprod : ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
      Complex.I ^ k * ((∏ j : Fin n, u j ^ α j : ℝ) : ℂ) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← multiDeg_eq_sum, hdeg, Complex.ofReal_prod, Complex.ofReal_pow, mul_comm]
  rw [hprod]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [hk0]

/-- The cumulant sequence $(a_\alpha)_{\alpha \in \mathbb{N}_0^n}$ associated to a
unit-ball-truncated Lévy–Khintchine tuple $(b, \Sigma, \nu)$. -/
@[nolint defsWithUnderscore]
def levyCumulantSeq (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) (α : Fin n →₀ ℕ) : ℝ :=
  if α = 0 then 0
  else if multiDeg α = 1 then
    ∑ i : Fin n, if α = Finsupp.single i 1 then
      b i + ∫ x in {x : Fin n → ℝ | 1 ≤ ‖WithLp.toLp 2 x‖}, x i ∂ν
    else 0
  else if multiDeg α = 2 then
    (∑ i : Fin n, ∑ j : Fin n,
      if α = Finsupp.single i 1 + Finsupp.single j 1 then
        if i = j then S i i else S i j / 2
      else 0) +
    ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν
  else
    ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν

theorem levyCumulantSeq_zero (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) : levyCumulantSeq b S ν 0 = 0 := by
  simp [levyCumulantSeq]

theorem levyCumulantSeq_single (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) (i : Fin n) :
    levyCumulantSeq b S ν (Finsupp.single i 1) =
      b i + ∫ x in {x : Fin n → ℝ | 1 ≤ ‖WithLp.toLp 2 x‖}, x i ∂ν := by
  have hne : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hdeg : multiDeg (Finsupp.single i 1) = 1 := multiDeg_single i 1
  simp only [levyCumulantSeq, hne, ↓reduceIte, hdeg]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right (fun h ↦ hji (Finsupp.single_left_injective one_ne_zero h).symm)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma single_add_single_eq_iff {p q i j : Fin n} :
    Finsupp.single p (1 : ℕ) + Finsupp.single q (1 : ℕ) =
        Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) ↔
      (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by
  constructor
  · intro h
    have hp := congrArg (fun f : Fin n →₀ ℕ ↦ f p) h
    have hq := congrArg (fun f : Fin n →₀ ℕ ↦ f q) h
    have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hp hq hi
    by_cases hij : i = j
    · subst hij
      have hpi : p = i := by by_contra hne; split_ifs at hp <;> omega
      have hqi : q = i := by by_contra hne; split_ifs at hq <;> omega
      exact Or.inl ⟨hpi, hqi⟩
    · have hp_mem : p = i ∨ p = j := by by_contra hne; push Not at hne; split_ifs at hp <;> omega
      rcases hp_mem with rfl | rfl
      · have hq_mem : q = j := by by_contra hqj; split_ifs at hq hi <;> omega
        exact Or.inl ⟨rfl, hq_mem⟩
      · have hq_mem : q = i := by by_contra hqi; split_ifs at hq hi <;> omega
        exact Or.inr ⟨rfl, hq_mem⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

theorem levyCumulantSeq_single_add_single {b : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (ν : Measure (Fin n → ℝ)) (i j : Fin n) :
    levyCumulantSeq b S ν (Finsupp.single i 1 + Finsupp.single j 1) =
      S i j + ∫ x : Fin n → ℝ, x i * x j ∂ν := by
  have hdeg : multiDeg (Finsupp.single i 1 + Finsupp.single j 1) = 2 := by
    rw [multiDeg_add, multiDeg_single, multiDeg_single]
  have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ 0 := by
    intro h0; have := congrArg multiDeg h0; rw [multiDeg_zero, hdeg] at this; omega
  simp only [levyCumulantSeq, hne, ↓reduceIte, hdeg, show (2 : ℕ) ≠ 1 by omega]
  have hprod : (fun x : Fin n → ℝ ↦
        ∏ k : Fin n, x k ^ (Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) k) =
      fun x : Fin n → ℝ ↦ x i * x j := funext fun x ↦ by
    simp_rw [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    have h1 : ∀ m : Fin n, ∏ k : Fin n, x k ^ (Finsupp.single m 1) k = x m := fun m ↦ by
      rw [Finset.prod_eq_single m]
      · simp
      · intro k _ hkm; simp [Finsupp.single_eq_of_ne hkm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [h1 i, h1 j]
  rw [hprod]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hqi
        rw [ite_eq_right (fun h ↦ hqi (single_add_single_eq_iff.mp h.symm |>.elim
          (fun ⟨_, hq⟩ ↦ hq) (fun ⟨_, hq⟩ ↦ hq)))]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hpi (single_add_single_eq_iff.mp h.symm |>.elim
        (fun ⟨hp, _⟩ ↦ hp) (fun ⟨hp, _⟩ ↦ hp)))]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hsum_p :
        (∑ p : Fin n, ∑ q : Fin n,
          if Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single p 1 + Finsupp.single q 1
          then if p = q then S p p else S p q / 2 else 0) =
        (∑ q : Fin n, if Finsupp.single i 1 + Finsupp.single j 1 =
            Finsupp.single i 1 + Finsupp.single q 1
          then if i = q then S i i else S i q / 2 else 0) +
        (∑ q : Fin n, if Finsupp.single i 1 + Finsupp.single j 1 =
            Finsupp.single j 1 + Finsupp.single q 1
          then if j = q then S j j else S j q / 2 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        ← add_assoc]
      refine add_eq_left.mpr ?_
      refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hpj := (Finset.mem_erase.mp hp).1
      have hpi := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      rw [ite_eq_right (fun h ↦ (single_add_single_eq_iff.mp h.symm).elim
        (fun ⟨h1, _⟩ ↦ hpi h1) (fun ⟨h1, _⟩ ↦ hpj h1))]
    rw [hsum_p]
    have hq1 : (∑ q : Fin n, if Finsupp.single i 1 + Finsupp.single j 1 =
        Finsupp.single i 1 + Finsupp.single q 1
      then if i = q then S i i else S i q / 2 else 0) = S i j / 2 := by
      rw [Finset.sum_eq_single j]
      · simp [hij]
      · intro q _ hqj
        rw [ite_eq_right (fun h ↦ hqj (by
          rcases single_add_single_eq_iff.mp h.symm with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 hij))]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hq2 : (∑ q : Fin n, if Finsupp.single i 1 + Finsupp.single j 1 =
        Finsupp.single j 1 + Finsupp.single q 1
      then if j = q then S j j else S j q / 2 else 0) = S j i / 2 := by
      rw [Finset.sum_eq_single i]
      · simp [Ne.symm hij, add_comm]
      · intro q _ hqi
        rw [ite_eq_right (fun h ↦ hqi (by
          rcases single_add_single_eq_iff.mp h.symm with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 (Ne.symm hij)
          · exact h2))]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hq1, hq2, hS.apply j i, add_halves]

theorem levyCumulantSeq_of_three_le (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) {α : Fin n →₀ ℕ} (hα : 3 ≤ multiDeg α) :
    levyCumulantSeq b S ν α = ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν := by
  have hne0 : α ≠ 0 := by intro h0; subst h0; rw [multiDeg_zero] at hα; omega
  simp [levyCumulantSeq, hne0, show multiDeg α ≠ 1 by omega, show multiDeg α ≠ 2 by omega]

private lemma multiFactorial_single_add_single (i j : Fin n) :
    multiFactorial (Finsupp.single i 1 + Finsupp.single j 1) = if i = j then 2 else 1 := by
  rw [multiFactorial_def]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [Finsupp.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hij]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj]

private lemma sum_multiIndexEq_one_levyCumulantSeq (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) (u : Fin n → ℝ) :
    ∑ α ∈ multiIndexEq n 1,
        (levyCumulantSeq b S ν α / (multiFactorial α : ℝ)) * (∏ i : Fin n, u i ^ α i) =
      ∑ i : Fin n, u i *
        (b i + ∫ x in {x : Fin n → ℝ | 1 ≤ ‖WithLp.toLp 2 x‖}, x i ∂ν) := by
  refine (Finset.sum_bij (fun i _ ↦ Finsupp.single i 1)
    (fun i _ ↦ mem_multiIndexEq.mpr (multiDeg_single i 1))
    (fun i _ j _ h ↦ Finsupp.single_left_injective one_ne_zero h) ?_ ?_).symm
  · intro α hα
    have hdeg : ∑ i : Fin n, α i = 1 := by
      rw [← multiDeg_eq_sum]; exact mem_multiIndexEq.mp hα
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin n, α i ≠ 0)
    refine ⟨i, Finset.mem_univ i, Finsupp.ext fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki
      have hle : α k ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      have h1 : α k = 1 := by omega
      simp [h1]
    · have hadd : α i + α k ≤ ∑ j : Fin n, α j :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k)
          (Ne.symm hki)
      have hk0 : α k = 0 := by omega
      simp [Finsupp.single_eq_of_ne hki, hk0]
  · intro i _
    have hfac : multiFactorial (Finsupp.single i 1) = 1 := by
      rw [multiFactorial_def, Finset.prod_eq_single i]
      · simp
      · intro k _ hki; simp [Finsupp.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hprod : ∏ k : Fin n, u k ^ (Finsupp.single i 1) k = u i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hki; simp [Finsupp.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [levyCumulantSeq_single, hfac, Nat.cast_one, div_one, hprod, mul_comm]

private lemma sum_multiIndexEq_two_levyCumulantSeq (b : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ))
    (hν_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν)
    (u : Fin n → ℝ) :
    ∑ α ∈ multiIndexEq n 2,
        (levyCumulantSeq b S ν α / (multiFactorial α : ℝ)) * (∏ i : Fin n, u i ^ α i) =
      (1 / 2 : ℝ) * (u ⬝ᵥ S.mulVec u) +
        (1 / 2 : ℝ) * ∫ x : Fin n → ℝ, (u ⬝ᵥ x) ^ 2 ∂ν := by
  have hterm : ∀ α ∈ multiIndexEq n 2,
      (levyCumulantSeq b S ν α / (multiFactorial α : ℝ)) * (∏ i : Fin n, u i ^ α i) =
      ((∑ i : Fin n, ∑ j : Fin n,
          if α = Finsupp.single i 1 + Finsupp.single j 1 then
            if i = j then S i i else S i j / 2
          else 0) / (multiFactorial α : ℝ)) * (∏ k : Fin n, u k ^ α k) +
        ((∫ x : Fin n → ℝ, (∏ k : Fin n, x k ^ α k) ∂ν) / (multiFactorial α : ℝ)) *
          (∏ k : Fin n, u k ^ α k) := fun α hα ↦ by
    have hdeg : multiDeg α = 2 := mem_multiIndexEq.mp hα
    have hne0 : α ≠ 0 := by intro h0; subst h0; rw [multiDeg_zero] at hdeg; omega
    simp only [levyCumulantSeq, hne0, ↓reduceIte, hdeg, show (2 : ℕ) ≠ 1 by omega]
    rw [add_div, add_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · have hswap1 :
        ∑ α ∈ multiIndexEq n 2,
          ((∑ i : Fin n, ∑ j : Fin n,
            if α = Finsupp.single i 1 + Finsupp.single j 1 then
              if i = j then S i i else S i j / 2
            else 0) / (multiFactorial α : ℝ)) * (∏ k : Fin n, u k ^ α k) =
        ∑ α ∈ multiIndexEq n 2, ∑ i : Fin n, ∑ j : Fin n,
          if α = Finsupp.single i 1 + Finsupp.single j 1 then
            ((if i = j then S i i else S i j / 2) / (multiFactorial α : ℝ)) *
              (∏ k : Fin n, u k ^ α k)
          else 0 := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hswap1, Finset.sum_comm]
    have hswap2 :
        ∑ i : Fin n, ∑ α ∈ multiIndexEq n 2, ∑ j : Fin n,
          (if α = Finsupp.single i 1 + Finsupp.single j 1 then
            ((if i = j then S i i else S i j / 2) / (multiFactorial α : ℝ)) *
              (∏ k : Fin n, u k ^ α k)
          else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ multiIndexEq n 2,
          (if α = Finsupp.single i 1 + Finsupp.single j 1 then
            ((if i = j then S i i else S i j / 2) / (multiFactorial α : ℝ)) *
              (∏ k : Fin n, u k ^ α k)
          else 0) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap2]
    have hdot : (1 / 2 : ℝ) * (u ⬝ᵥ S.mulVec u) =
        ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * S i j * (u i * u j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    let α₀ := Finsupp.single i 1 + Finsupp.single j 1
    have hmem : α₀ ∈ multiIndexEq n 2 := by
      rw [mem_multiIndexEq, multiDeg_add, multiDeg_single, multiDeg_single]
    rw [Finset.sum_eq_single α₀]
    · rw [ite_eq_left rfl, multiFactorial_single_add_single]
      have hprod_u : ∏ k : Fin n, u k ^ α₀ k = u i * u j := by
        simp_rw [α₀, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
        have h1 : ∀ m : Fin n, ∏ k : Fin n, u k ^ (Finsupp.single m 1) k = u m := fun m ↦ by
          rw [Finset.prod_eq_single m]
          · simp
          · intro k _ hkm; simp [Finsupp.single_eq_of_ne hkm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [h1 i, h1 j]
      rw [hprod_u]
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
    · intro α _ hne
      rw [ite_eq_right hne]
    · intro hna
      exact absurd hmem hna
  · have hint2 : ∀ α ∈ multiIndexEq n 2,
        Integrable (fun x : Fin n → ℝ ↦ ∏ k : Fin n, x k ^ α k) ν :=
      fun α hα ↦ (hν_mon α (mem_multiIndexEq.mp hα).ge).mono'
        (continuous_finsetProd _ fun k _ ↦ (continuous_apply k).pow (α k)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs])
    rw [integral_dotProduct_pow 2 hint2 u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by norm_num; ring

private def ballLevySlice (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) (u : Fin n → ℝ) (s : ℝ) : ℂ :=
  (((s • u) ⬝ᵥ b : ℝ) : ℂ) * Complex.I -
    (((1 / 2 : ℝ) * ((s • u) ⬝ᵥ S.mulVec (s • u)) : ℝ) : ℂ) +
    ∫ x : Fin n → ℝ, (Complex.exp ((((s • u) ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1 -
      (((((s • u) ⬝ᵥ x) *
        {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x : ℝ) : ℂ) * Complex.I)) ∂ν

private def ballLevyKernelSlice (u : Fin n → ℝ) (k : ℕ) (s : ℝ) (x : Fin n → ℝ) : ℂ :=
  let ind : ℝ := {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x
  let c : ℂ := ((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I
  match k with
  | 0 => Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) - 1 - c * ((s : ℂ) * (ind : ℂ))
  | 1 => c * (Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) - (ind : ℂ))
  | m + 2 => c ^ (m + 2) * Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I)

private lemma ballLevyKernelSlice_zero (u : Fin n → ℝ) (s : ℝ) (x : Fin n → ℝ) :
    ballLevyKernelSlice u 0 s x =
      Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) - 1 -
        (((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I) *
          ((s : ℂ) * ({y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x : ℝ)) := rfl

private lemma ballLevyKernelSlice_one (u : Fin n → ℝ) (s : ℝ) (x : Fin n → ℝ) :
    ballLevyKernelSlice u 1 s x =
      (((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) -
          ({y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x : ℝ)) := rfl

private lemma ballLevyKernelSlice_add_two (u : Fin n → ℝ) (m : ℕ) (s : ℝ) (x : Fin n → ℝ) :
    ballLevyKernelSlice u (m + 2) s x =
      (((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I) ^ (m + 2) *
        Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) := rfl

private def ballSliceBound (u : Fin n → ℝ) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  if k ≤ 1 then
    (‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 x‖ ^ 2
  else
    ‖WithLp.toLp 2 u‖ ^ k * ‖WithLp.toLp 2 x‖ ^ k

private lemma ballSliceBound_one (u x : Fin n → ℝ) :
    ballSliceBound u 1 x =
      (‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 x‖ ^ 2 := rfl

private lemma ballSliceBound_add_two (u : Fin n → ℝ) (m : ℕ) (x : Fin n → ℝ) :
    ballSliceBound u (m + 2) x = ‖WithLp.toLp 2 u‖ ^ (m + 2) * ‖WithLp.toLp 2 x‖ ^ (m + 2) := by
  simp [ballSliceBound, show ¬(m + 2 ≤ 1) by omega]

private lemma hasDerivAt_ballLevyKernelSlice (u : Fin n → ℝ) (k : ℕ) (s : ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ballLevyKernelSlice u k t x) (ballLevyKernelSlice u (k + 1) s x) s := by
  let ind : ℝ := {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x
  let c : ℂ := ((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasDerivAt (x := s)
  have hc : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c s :=
    (hofReal.const_mul c).congr_deriv (by ring)
  have hexp_eq : (fun t : ℝ ↦ Complex.exp (((t * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) := funext fun t ↦ by
    congr 1; simp only [c, Complex.ofReal_mul]; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (((t * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I))
      (c * Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I)) s := by
    rw [hexp_eq]
    refine hc.cexp.congr_deriv ?_
    have : Complex.exp (c * (s : ℂ)) = Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) := by
      congr 1; simp only [c, Complex.ofReal_mul]; ring
    rw [this, mul_comm]
  rcases k with _ | _ | m
  · have hlin : HasDerivAt (fun t : ℝ ↦ c * ((t : ℂ) * (ind : ℂ))) (c * (ind : ℂ)) s :=
      ((hofReal.mul_const (ind : ℂ)).const_mul c).congr_deriv (by ring)
    simp_rw [ballLevyKernelSlice_zero]
    rw [show (0 + 1 : ℕ) = 1 from rfl, ballLevyKernelSlice_one]
    refine ((hexp.sub_const (1 : ℂ)).fun_sub hlin).congr_deriv ?_
    dsimp only [c, ind]
    ring
  · simp_rw [show (0 + 1 : ℕ) = 1 from rfl, ballLevyKernelSlice_one]
    rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, ballLevyKernelSlice_add_two]
    refine ((hexp.sub_const (ind : ℂ)).const_mul c).congr_deriv ?_
    dsimp only [c, ind]
    ring
  · simp_rw [ballLevyKernelSlice_add_two]
    refine (hexp.const_mul (c ^ (m + 2))).congr_deriv ?_
    dsimp only [c]
    ring

private lemma measurable_ballLevyKernelSlice (u : Fin n → ℝ) (k : ℕ) (s : ℝ) :
    Measurable (ballLevyKernelSlice u k s) := by
  have hto : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hs : MeasurableSet {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1} :=
    (isOpen_lt (continuous_norm.comp hto) continuous_const).measurableSet
  have hind : Measurable (fun x : Fin n → ℝ ↦
      ({y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x : ℝ)) :=
    measurable_const.indicator hs
  have hdot : Measurable (fun x : Fin n → ℝ ↦ u ⬝ᵥ x) :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i)).measurable
  have hc : Measurable (fun x : Fin n → ℝ ↦ ((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp hdot).mul_const Complex.I
  have hexp : Measurable (fun x : Fin n → ℝ ↦
      Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hdot)).mul_const Complex.I)
  rcases k with _ | _ | m
  · change Measurable fun x ↦ ballLevyKernelSlice u 0 s x
    simp_rw [ballLevyKernelSlice_zero]
    exact (hexp.sub measurable_const).sub
      (hc.mul (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hind)))
  · change Measurable fun x ↦ ballLevyKernelSlice u 1 s x
    simp_rw [ballLevyKernelSlice_one]
    exact hc.mul (hexp.sub (Complex.continuous_ofReal.measurable.comp hind))
  · change Measurable fun x ↦ ballLevyKernelSlice u (m + 2) s x
    simp_rw [ballLevyKernelSlice_add_two]
    exact (hc.pow_const (m + 2)).mul hexp

private lemma norm_ballLevyKernelSlice_le (u : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (x : Fin n → ℝ) :
    ‖ballLevyKernelSlice u k s x‖ ≤ ballSliceBound u k x := by
  have hdot : u ⬝ᵥ x = ⟪WithLp.toLp 2 x, WithLp.toLp 2 u⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  have hcs : |u ⬝ᵥ x| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 x‖ := by
    rw [hdot, mul_comm]; exact abs_real_inner_le_norm _ _
  have hnc : ‖((u ⬝ᵥ x : ℝ) : ℂ) * Complex.I‖ = |u ⬝ᵥ x| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rcases k with _ | _ | m
  · omega
  · change ‖ballLevyKernelSlice u 1 s x‖ ≤ ballSliceBound u 1 x
    rw [ballLevyKernelSlice_one, ballSliceBound_one, norm_mul, hnc]
    by_cases hx : ‖WithLp.toLp 2 x‖ < 1
    · have hind : {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator (1 : (Fin n → ℝ) → ℝ) x = 1 :=
        Set.indicator_of_mem hx _
      rw [hind, Complex.ofReal_one]
      have harg : Complex.exp (((s * (u ⬝ᵥ x) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((s * (u ⬝ᵥ x) : ℝ) : ℂ)) := by
        congr 1; ring
      rw [harg]
      have h1 : ‖Complex.exp (Complex.I * ((s * (u ⬝ᵥ x) : ℝ) : ℂ)) - 1‖ ≤ |u ⬝ᵥ x| := by
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hs1 : |s| ≤ 1 := (abs_lt.mpr hs).le
        exact (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)).trans_eq (one_mul _)
      calc |u ⬝ᵥ x| * ‖Complex.exp (Complex.I * ((s * (u ⬝ᵥ x) : ℝ) : ℂ)) - 1‖
          ≤ |u ⬝ᵥ x| * |u ⬝ᵥ x| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 x‖) * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 x‖) :=
            mul_le_mul hcs hcs (abs_nonneg _) (by positivity)
        _ = ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by ring
        _ ≤ (‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact le_add_of_nonneg_right (norm_nonneg _)
    · have hind : {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator (1 : (Fin n → ℝ) → ℝ) x = 0 :=
        Set.indicator_of_notMem hx _
      rw [hind, Complex.ofReal_zero, sub_zero, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hge1 : 1 ≤ ‖WithLp.toLp 2 x‖ := not_lt.mp hx
      calc |u ⬝ᵥ x|
          ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 x‖ := hcs
        _ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            nlinarith [norm_nonneg (WithLp.toLp 2 x)]
        _ ≤ (‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [ballLevyKernelSlice_add_two, ballSliceBound_add_two, norm_mul, norm_pow, hnc,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs (m + 2)).trans_eq (mul_pow _ _ _)

private lemma norm_ballLevyKernelSlice_zero_le (u : Fin n → ℝ)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (x : Fin n → ℝ) :
    ‖ballLevyKernelSlice u 0 s x‖ ≤ ballSliceBound u 1 x := by
  have h0 : ballLevyKernelSlice u 0 0 x = 0 := by simp [ballLevyKernelSlice_zero]
  have hint : IntervalIntegrable (fun t : ℝ ↦ ballLevyKernelSlice u 1 t x)
      MeasureTheory.volume 0 s :=
    Continuous.intervalIntegrable (by simp_rw [ballLevyKernelSlice_one]; fun_prop) 0 s
  have heq : ballLevyKernelSlice u 0 s x = ∫ t in (0 : ℝ)..s, ballLevyKernelSlice u 1 t x := by
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_ballLevyKernelSlice u 0 t x) hint
    rw [h0, sub_zero] at hid
    exact hid.symm
  rw [heq]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ballSliceBound u 1 x)
    (a := (0 : ℝ)) (b := s) (f := fun t ↦ ballLevyKernelSlice u 1 t x) fun t ht ↦ by
      refine norm_ballLevyKernelSlice_le u le_rfl ?_ x
      rcases Set.mem_uIoc.mp ht with ⟨h0t, hts⟩ | ⟨hst, ht0⟩
      · exact ⟨by linarith [hs.1], hts.trans_lt hs.2⟩
      · exact ⟨hs.1.trans hst, ht0.trans_lt (by norm_num)⟩
  refine hbd.trans ?_
  have hs1 : |s - 0| ≤ 1 := by rw [sub_zero]; exact (abs_lt.mpr hs).le
  have hB_nn : 0 ≤ ballSliceBound u 1 x := by rw [ballSliceBound_one]; positivity
  exact (mul_le_mul_of_nonneg_left hs1 hB_nn).trans_eq (mul_one _)

private lemma integrable_ballSliceBound {ν : Measure (Fin n → ℝ)}
    (hν_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν)
    (u : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (ballSliceBound u k) ν := by
  rcases k with _ | _ | m
  · omega
  · change Integrable (fun x ↦ ballSliceBound u 1 x) ν
    simp_rw [ballSliceBound_one]
    exact (integrable_norm_pow_of_ge_two_integrable_abs_monomials hν_mon le_rfl).const_mul _
  · change Integrable (fun x ↦ ballSliceBound u (m + 2) x) ν
    simp_rw [ballSliceBound_add_two]
    exact (integrable_norm_pow_of_ge_two_integrable_abs_monomials hν_mon (by omega)).const_mul _

private lemma contDiffOn_and_iteratedDeriv_ballLevyJump {ν : Measure (Fin n → ℝ)}
    (hν_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν)
    (u : Fin n → ℝ) :
    ∀ k m : ℕ,
      ContDiffOn ℝ k (fun s : ℝ ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u m s x ∂ν)
        (Set.Ioo (-1 : ℝ) 1) ∧
      ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        iteratedDeriv k (fun t : ℝ ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u m t x ∂ν) s =
          ∫ x : Fin n → ℝ, ballLevyKernelSlice u (m + k) s x ∂ν := by
  have hint_m : ∀ (m : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 →
      Integrable (ballLevyKernelSlice u m s) ν := fun m s hs ↦ by
    rcases m with _ | m
    · refine (integrable_ballSliceBound hν_mon u le_rfl).mono'
        (measurable_ballLevyKernelSlice u 0 s).aestronglyMeasurable
        (ae_of_all _ fun x ↦ norm_ballLevyKernelSlice_zero_le u hs x)
    · refine (integrable_ballSliceBound hν_mon u (Nat.succ_pos m)).mono'
        (measurable_ballLevyKernelSlice u (m + 1) s).aestronglyMeasurable
        (ae_of_all _ fun x ↦ norm_ballLevyKernelSlice_le u (Nat.succ_pos m) hs x)
  have hhasDeriv : ∀ (m : ℕ) (s₀ : ℝ), s₀ ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun s : ℝ ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u m s x ∂ν)
        (∫ x : Fin n → ℝ, ballLevyKernelSlice u (m + 1) s₀ x ∂ν) s₀ := fun m s₀ hs₀ ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hs₀)
      (Eventually.of_forall fun s ↦ (measurable_ballLevyKernelSlice u m s).aestronglyMeasurable)
      (hint_m m s₀ hs₀)
      (measurable_ballLevyKernelSlice u (m + 1) s₀).aestronglyMeasurable
      (ae_of_all _ fun x s hs ↦ norm_ballLevyKernelSlice_le u (Nat.succ_pos m) hs x)
      (integrable_ballSliceBound hν_mon u (Nat.succ_pos m))
      (ae_of_all _ fun x s _ ↦ hasDerivAt_ballLevyKernelSlice u m s x)).2
  intro k
  induction k with
  | zero =>
    intro m
    refine ⟨?_, fun s _ ↦ by simp⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_of_forall_continuousAt fun s hs ↦ (hhasDeriv m s hs).continuousAt
  | succ k ih =>
    intro m
    have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u m s x ∂ν)
        (Set.Ioo (-1 : ℝ) 1) :=
      fun s hs ↦ (hhasDeriv m s hs).differentiableAt.differentiableWithinAt
    have heqOn : Set.EqOn
        (deriv fun s : ℝ ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u m s x ∂ν)
        (fun s : ℝ ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u (m + 1) s x ∂ν)
        (Set.Ioo (-1 : ℝ) 1) := fun s hs ↦ (hhasDeriv m s hs).deriv
    have hih := ih (m + 1)
    have hcont_deriv : ContDiffOn ℝ k
        (deriv fun s : ℝ ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u m s x ∂ν)
        (Set.Ioo (-1 : ℝ) 1) := hih.1.congr heqOn
    refine ⟨(contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨hdiff, ?_, hcont_deriv⟩, ?_⟩
    · intro htop; exact absurd htop (WithTop.natCast_ne_top _)
    · intro s hs
      rw [iteratedDeriv_succ', Set.EqOn.iteratedDeriv_of_isOpen heqOn isOpen_Ioo k hs,
        hih.2 s hs, add_assoc, add_comm 1 k]

private lemma contDiffOn_and_taylorPS_ballLevySlice (b : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) {ν : Measure (Fin n → ℝ)}
    (hν0 : ν {0} = 0)
    (hν_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν)
    (u : Fin n → ℝ) :
    (∀ k : ℕ, ContDiffOn ℝ k (ballLevySlice b S ν u) (Set.Ioo (-1 : ℝ) 1)) ∧
      taylorPS (ballLevySlice b S ν u) = dirSeries u (seqEquivMvPowerSeries n ℝ
        (fun α ↦ levyCumulantSeq b S ν α / (multiFactorial α : ℝ))) := by
  let CL : ℂ := ((u ⬝ᵥ b : ℝ) : ℂ) * Complex.I
  let CQ : ℂ := (((1 / 2 : ℝ) * (u ⬝ᵥ S.mulVec u) : ℝ) : ℂ)
  let L : ℝ → ℂ := fun s ↦ (s : ℂ) * CL
  let Q : ℝ → ℂ := fun s ↦ ((s : ℂ) ^ 2) * CQ
  let J : ℝ → ℂ := fun s ↦ ∫ x : Fin n → ℝ, ballLevyKernelSlice u 0 s x ∂ν
  have hL_cont : ContDiff ℝ ⊤ L := Complex.ofRealCLM.contDiff.mul contDiff_const
  have hQ_cont : ContDiff ℝ ⊤ Q := (Complex.ofRealCLM.contDiff.pow 2).mul contDiff_const
  have hJ := contDiffOn_and_iteratedDeriv_ballLevyJump hν_mon u
  have hslice_eq : ballLevySlice b S ν u = L - Q + J := funext fun s ↦ by
    simp only [ballLevySlice, Pi.add_apply, Pi.sub_apply, L, Q, J, CL, CQ]
    have hs1 : (((s • u) ⬝ᵥ b : ℝ) : ℂ) * Complex.I =
        (s : ℂ) * (((u ⬝ᵥ b : ℝ) : ℂ) * Complex.I) := by
      rw [smul_dotProduct, smul_eq_mul, Complex.ofReal_mul]; ring
    have hs2 : (((1 / 2 : ℝ) * ((s • u) ⬝ᵥ S.mulVec (s • u)) : ℝ) : ℂ) =
        ((s : ℂ) ^ 2) * (((1 / 2 : ℝ) * (u ⬝ᵥ S.mulVec u) : ℝ) : ℂ) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    have hs3 : (fun x : Fin n → ℝ ↦
          Complex.exp ((((s • u) ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1 -
            (((((s • u) ⬝ᵥ x) *
              {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x : ℝ) : ℂ) * Complex.I)) =
        fun x ↦ ballLevyKernelSlice u 0 s x := funext fun x ↦ by
      rw [ballLevyKernelSlice_zero, smul_dotProduct, smul_eq_mul]
      push_cast; ring
    rw [hs1, hs2, hs3]
  have hcont : ∀ k : ℕ, ContDiffOn ℝ k (ballLevySlice b S ν u) (Set.Ioo (-1 : ℝ) 1) := fun k ↦ by
    rw [hslice_eq]
    exact (((hL_cont.of_le le_top).contDiffOn).sub
      ((hQ_cont.of_le le_top).contDiffOn)).add (hJ k 0).1
  refine ⟨hcont, ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hL_at : ∀ k : ℕ, ContDiffAt ℝ k L 0 := fun k ↦ (hL_cont.of_le le_top).contDiffAt
  have hQ_at : ∀ k : ℕ, ContDiffAt ℝ k Q 0 := fun k ↦ (hQ_cont.of_le le_top).contDiffAt
  have hJ_at : ∀ k : ℕ, ContDiffAt ℝ k J 0 := fun k ↦
    (hJ k 0).1.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
  have hderiv_L_fn : deriv L = fun _ : ℝ ↦ CL := funext fun t ↦
    (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const CL).congr_deriv (one_mul CL)).deriv
  have hderiv_L : ∀ k : ℕ, iteratedDeriv k L 0 = if k = 1 then CL else 0 := fun k ↦ by
    rcases k with _ | _ | m
    · simp [L]
    · rw [iteratedDeriv_one, hderiv_L_fn]; simp
    · rw [iteratedDeriv_succ', hderiv_L_fn, iteratedDeriv_const]; simp
  have hderiv_Q_fn : deriv Q = fun t : ℝ ↦ (t : ℂ) * ((2 : ℂ) * CQ) := funext fun t ↦ by
    have hq := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow 2).mul_const CQ
    exact (hq.congr_deriv (by simp; ring)).deriv
  have hderiv_Q : ∀ k : ℕ, iteratedDeriv k Q 0 = if k = 2 then (2 : ℂ) * CQ else 0 := fun k ↦ by
    rcases k with _ | _ | _ | m
    · simp [Q]
    · rw [iteratedDeriv_one, hderiv_Q_fn]; simp
    · rw [iteratedDeriv_succ', hderiv_Q_fn, show (1 : ℕ) + 1 = 2 from rfl]
      simp only [↓reduceIte]
      rw [iteratedDeriv_one]
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((2 : ℂ) * CQ)) ((2 : ℂ) * CQ) 0 :=
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((2 : ℂ) * CQ)).congr_deriv
          (one_mul _)
      exact hd.deriv
    · rw [iteratedDeriv_succ', hderiv_Q_fn, iteratedDeriv_succ']
      have hd2 : deriv (fun t : ℝ ↦ (t : ℂ) * ((2 : ℂ) * CQ)) = fun _ : ℝ ↦ (2 : ℂ) * CQ :=
        funext fun t ↦ (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
          ((2 : ℂ) * CQ)).congr_deriv (one_mul _)).deriv
      rw [hd2, iteratedDeriv_const]; simp
  have hlevy := isLevyMeasure_map_toLp_of_integrable_abs_monomials hν0 hν_mon
  ext k
  rw [coeff_taylorPS, coeff_dirSeries, hslice_eq]
  have hsum_d : iteratedDeriv k (L - Q + J) 0 =
      iteratedDeriv k L 0 - iteratedDeriv k Q 0 + iteratedDeriv k J 0 := by
    rw [iteratedDeriv_add (f := L - Q) (g := J) ((hL_at k).sub (hQ_at k)) (hJ_at k),
      iteratedDeriv_sub (f := L) (g := Q) (hL_at k) (hQ_at k)]
  rw [hsum_d, (hJ k 0).2 0 h0_mem, zero_add, hderiv_L k, hderiv_Q k]
  rcases k with _ | _ | _ | m
  · have hJ0 : ∫ x : Fin n → ℝ, ballLevyKernelSlice u 0 0 x ∂ν = 0 := by
      simp [ballLevyKernelSlice_zero]
    simp only [Nat.zero_ne_add_one, ↓reduceIte, OfNat.zero_ne_ofNat, sub_self, zero_add, hJ0,
      mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp [seqEquivMvPowerSeries_apply, levyCumulantSeq_zero]
    · intro α hα h0
      have := mem_multiIndexEq.mp hα
      exact absurd ((multiDeg_eq_zero_iff α).mp this) h0
    · intro h0
      exact absurd (mem_multiIndexEq.mpr multiDeg_zero) h0
  · simp only [↓reduceIte, Nat.reduceEqDiff, sub_zero]
    let Sge : Set (Fin n → ℝ) := {y : Fin n → ℝ | 1 ≤ ‖WithLp.toLp 2 y‖}
    have hto : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
    have hSge_meas : MeasurableSet Sge :=
      (isClosed_le continuous_const (continuous_norm.comp hto)).measurableSet
    have hker1 : (fun x : Fin n → ℝ ↦ ballLevyKernelSlice u 1 0 x) =
        fun x ↦ ((Sge.indicator (fun y ↦ u ⬝ᵥ y) x : ℝ) : ℂ) * Complex.I := funext fun x ↦ by
      rw [ballLevyKernelSlice_one]
      simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero]
      by_cases hx : ‖WithLp.toLp 2 x‖ < 1
      · have hnot : x ∉ Sge := not_le.mpr hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot]
        simp
      · have hmem : x ∈ Sge := not_lt.mp hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hmem]
        simp
    have hJ1 : ∫ x : Fin n → ℝ, ballLevyKernelSlice u 1 0 x ∂ν =
        ((∑ i : Fin n, u i * ∫ x in Sge, x i ∂ν : ℝ) : ℂ) * Complex.I := by
      rw [hker1, integral_mul_const, integral_complex_ofReal, integral_indicator hSge_meas]
      congr 2
      have heq : ∫ x in Sge, (u ⬝ᵥ x) ∂ν = ∑ i : Fin n, u i * ∫ x in Sge, x i ∂ν := by
        simp_rw [dotProduct]
        rw [integral_finsetSum Finset.univ fun i _ ↦ (hlevy.2.2 i).const_mul (u i)]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (u i) _
      exact heq
    rw [hJ1]
    have hsum1 :
        ∑ α ∈ multiIndexEq n 1,
            ((MvPowerSeries.coeff α (seqEquivMvPowerSeries n ℝ
              (fun α ↦ levyCumulantSeq b S ν α / (multiFactorial α : ℝ))) : ℝ) : ℂ) *
              ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
          Complex.I * ((∑ i : Fin n, u i * (b i + ∫ x in Sge, x i ∂ν) : ℝ) : ℂ) := by
      have hfactor :
          ∑ α ∈ multiIndexEq n 1,
              ((MvPowerSeries.coeff α (seqEquivMvPowerSeries n ℝ
                (fun α ↦ levyCumulantSeq b S ν α / (multiFactorial α : ℝ))) : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
            Complex.I * ((∑ α ∈ multiIndexEq n 1,
              (levyCumulantSeq b S ν α / (multiFactorial α : ℝ)) *
                (∏ j : Fin n, u j ^ α j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [seqEquivMvPowerSeries_apply]
        have hdeg := mem_multiIndexEq.mp hα
        have hprod : ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
            Complex.I * ((∏ j : Fin n, u j ^ α j : ℝ) : ℂ) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            ← multiDeg_eq_sum, hdeg, pow_one, Complex.ofReal_prod, Complex.ofReal_pow, mul_comm]
        rw [hprod, Complex.ofReal_mul]
        ring
      rw [hfactor, sum_multiIndexEq_one_levyCumulantSeq]
    rw [hsum1]
    simp only [CL, dotProduct, mul_add, Finset.sum_add_distrib, Complex.ofReal_sum,
      Complex.ofReal_add]
    ring
  · simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_sub]
    have hker2 : (fun x : Fin n → ℝ ↦ ballLevyKernelSlice u 2 0 x) =
        fun x ↦ -(((u ⬝ᵥ x) ^ 2 : ℝ) : ℂ) := funext fun x ↦ by
      rw [show (2 : ℕ) = 0 + 2 from rfl, ballLevyKernelSlice_add_two]
      simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, mul_pow,
        Complex.ofReal_pow]
      rw [Complex.I_sq]
      ring
    have hJ2 : ∫ x : Fin n → ℝ, ballLevyKernelSlice u 2 0 x ∂ν =
        - ((∫ x : Fin n → ℝ, (u ⬝ᵥ x) ^ 2 ∂ν : ℝ) : ℂ) := by
      rw [hker2, integral_neg, integral_complex_ofReal]
    rw [hJ2]
    have hsum2 :
        ∑ α ∈ multiIndexEq n 2,
            ((MvPowerSeries.coeff α (seqEquivMvPowerSeries n ℝ
              (fun α ↦ levyCumulantSeq b S ν α / (multiFactorial α : ℝ))) : ℝ) : ℂ) *
              ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
          - (((1 / 2 : ℝ) * (u ⬝ᵥ S.mulVec u) +
              (1 / 2 : ℝ) * ∫ x : Fin n → ℝ, (u ⬝ᵥ x) ^ 2 ∂ν : ℝ) : ℂ) := by
      have hfactor :
          ∑ α ∈ multiIndexEq n 2,
              ((MvPowerSeries.coeff α (seqEquivMvPowerSeries n ℝ
                (fun α ↦ levyCumulantSeq b S ν α / (multiFactorial α : ℝ))) : ℝ) : ℂ) *
                ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
            (-1 : ℂ) * ((∑ α ∈ multiIndexEq n 2,
              (levyCumulantSeq b S ν α / (multiFactorial α : ℝ)) *
                (∏ j : Fin n, u j ^ α j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [seqEquivMvPowerSeries_apply]
        have hdeg := mem_multiIndexEq.mp hα
        have hprod : ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
            (-1 : ℂ) * ((∏ j : Fin n, u j ^ α j : ℝ) : ℂ) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            ← multiDeg_eq_sum, hdeg, Complex.I_sq, Complex.ofReal_prod,
            Complex.ofReal_pow, mul_comm]
        rw [hprod, Complex.ofReal_mul]
        ring
      rw [hfactor, sum_multiIndexEq_two_levyCumulantSeq b S ν hν_mon u]
      ring
    rw [hsum2]
    simp only [CQ]
    push_cast
    ring
  · simp only [show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega, ↓reduceIte, sub_zero, zero_add]
    have hker_k : (fun x : Fin n → ℝ ↦ ballLevyKernelSlice u (m + 3) 0 x) =
        fun x ↦ Complex.I ^ (m + 3) * (((u ⬝ᵥ x) ^ (m + 3) : ℝ) : ℂ) := funext fun x ↦ by
      rw [show m + 3 = (m + 1) + 2 from rfl, ballLevyKernelSlice_add_two]
      simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, mul_pow,
        Complex.ofReal_pow]
      ring
    have hJ_k : ∫ x : Fin n → ℝ, ballLevyKernelSlice u (m + 3) 0 x ∂ν =
        Complex.I ^ (m + 3) * ((∫ x : Fin n → ℝ, (u ⬝ᵥ x) ^ (m + 3) ∂ν : ℝ) : ℂ) := by
      rw [hker_k, integral_const_mul, integral_complex_ofReal]
    have hint_k : ∀ α ∈ multiIndexEq n (m + 3),
        Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) ν := fun α hα ↦
      (hν_mon α (by rw [mem_multiIndexEq.mp hα]; omega)).mono'
        (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (α i)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs])
    have hdot_int := integral_dotProduct_pow (m + 3) hint_k u
    rw [hJ_k, hdot_int, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [seqEquivMvPowerSeries_apply]
    have hdeg := mem_multiIndexEq.mp hα
    rw [levyCumulantSeq_of_three_le b S ν (by omega)]
    have hprod : ∏ j : Fin n, ((u j : ℂ) * Complex.I) ^ α j =
        Complex.I ^ (m + 3) * ((∏ j : Fin n, u j ^ α j : ℝ) : ℂ) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← multiDeg_eq_sum, hdeg, Complex.ofReal_prod, Complex.ofReal_pow, mul_comm]
    rw [hprod]
    have hk0 : ((m + 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hk0]

end SliceDerivatives

/-! ### 4. Main Coefficient-Extraction and Moment-Recovery Bridges -/

section CoefficientBridges
variable {n : ℕ}

/-- **Forward coefficient extraction**: if $\mu$ is a probability measure whose moments equal
$\alpha!\, (\exp A)_\alpha$ and whose Fourier characteristic function equals
$\exp(\psi_{b,\Sigma,\nu}(t))$, then
$\alpha!\, A_\alpha = \mathrm{levyCumulantSeq}\; b\; \Sigma\; \nu\; \alpha$. -/
theorem coeff_eq_levyCumulantSeq_of_charFun_eq {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ]
    (hmon : ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ)
    {A : constCoeffLieAlg n}
    (hexp : ∀ α : Fin n →₀ ℕ, MvPowerSeries.coeff α (constCoeffExp A).val =
      (multiFactorial α : ℝ)⁻¹ * ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ)
    {b : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {ν : Measure (Fin n → ℝ)}
    (hν0 : ν {0} = 0)
    (hν_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν)
    (hchar : ∀ t : Fin n → ℝ,
      ∫ x : Fin n → ℝ, Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) ∂μ =
        Complex.exp (((t ⬝ᵥ b : ℝ) : ℂ) * Complex.I -
          (((1 / 2 : ℝ) * (t ⬝ᵥ S.mulVec t) : ℝ) : ℂ) +
          ∫ x : Fin n → ℝ, (Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1 -
            ((((t ⬝ᵥ x) * {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x : ℝ) : ℂ) *
              Complex.I)) ∂ν)) :
    ∀ α : Fin n →₀ ℕ,
      (multiFactorial α : ℝ) * MvPowerSeries.coeff α A.1 = levyCumulantSeq b S ν α := by
  let Aν : ConstCoeffSeries n :=
    seqEquivMvPowerSeries n ℝ (fun α ↦ levyCumulantSeq b S ν α / (multiFactorial α : ℝ))
  let Mser : ConstCoeffSeries n :=
    seqEquivMvPowerSeries n ℝ
      (fun α ↦ (multiFactorial α : ℝ)⁻¹ * ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ)
  have hMser_eq : Mser = (constCoeffExp A).val := by
    ext α
    rw [seqEquivMvPowerSeries_apply, hexp]
  have hdir_eq : ∀ u : Fin n → ℝ, dirSeries u A.1 = dirSeries u Aν := fun u ↦ by
    have hslice : charFunSlice μ u = fun s : ℝ ↦ Complex.exp (ballLevySlice b S ν u s) :=
      funext fun s ↦ hchar (s • u)
    have hball := contDiffOn_and_taylorPS_ballLevySlice b S hν0 hν_mon u
    have hH_eq : taylorPS (charFunSlice μ u) = dirSeries u (constCoeffExp A).val := by
      rw [taylorPS_charFunSlice hmon u]
      change dirSeries u Mser = dirSeries u (constCoeffExp A).val
      rw [hMser_eq]
    have hderiv1 : PowerSeries.derivative (dirSeries u (constCoeffExp A).val) =
        PowerSeries.derivative (dirSeries u A.1) * dirSeries u (constCoeffExp A).val :=
      derivative_dirSeries_constCoeffExp u A
    have hderiv2 : PowerSeries.derivative (dirSeries u (constCoeffExp A).val) =
        PowerSeries.derivative (dirSeries u Aν) * dirSeries u (constCoeffExp A).val := by
      rw [← hH_eq, hslice, taylorPS_exp_deriv_eq hball.1, hball.2]
    have hunit : IsUnit (dirSeries u (constCoeffExp A).val) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_dirSeries,
        (constCoeffExp A).constantCoeff_eq_one, Complex.ofReal_one]
      exact isUnit_one
    have hD : PowerSeries.derivative (dirSeries u A.1) =
        PowerSeries.derivative (dirSeries u Aν) :=
      hunit.mul_right_cancel (hderiv1.symm.trans hderiv2)
    have h0_1 : PowerSeries.constantCoeff (dirSeries u A.1) = 0 := by
      rw [constantCoeff_dirSeries, mem_constCoeffLieAlg_iff.mp A.2, Complex.ofReal_zero]
    have h0_2 : PowerSeries.constantCoeff (dirSeries u Aν) = 0 := by
      rw [constantCoeff_dirSeries, ← coeff_zero_eq_constantCoeff, seqEquivMvPowerSeries_apply,
        levyCumulantSeq_zero, zero_div, Complex.ofReal_zero]
    exact PowerSeries.derivative.ext hD (h0_1.trans h0_2.symm)
  have hA_eq : A.1 = Aν := eq_of_dirSeries_eq hdir_eq
  intro α
  have hc := congrArg (MvPowerSeries.coeff α) hA_eq
  rw [seqEquivMvPowerSeries_apply] at hc
  rw [hc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]

/-- **Backward moment recovery**: if $\mu$ is a probability measure with all polynomial moments and
characteristic function $\exp(\psi_{b,\Sigma,\nu}(t))$, and $A \in \mathfrak{d}_c$ satisfies
$\alpha!\, A_\alpha = \mathrm{levyCumulantSeq}\; b\; \Sigma\; \nu\; \alpha$, then
$\alpha!\, (\exp A)_\alpha = \int x^\alpha\,\mathrm{d}\mu(x)$ for all $\alpha$. -/
theorem integral_monomial_eq_coeff_constCoeffExp_of_charFun_eq {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ]
    (hmon : ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ)
    {A : constCoeffLieAlg n}
    {b : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {ν : Measure (Fin n → ℝ)}
    (hν0 : ν {0} = 0)
    (hν_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
      Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν)
    (hA_eq : ∀ α : Fin n →₀ ℕ,
      (multiFactorial α : ℝ) * MvPowerSeries.coeff α A.1 = levyCumulantSeq b S ν α)
    (hchar : ∀ t : Fin n → ℝ,
      ∫ x : Fin n → ℝ, Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) ∂μ =
        Complex.exp (((t ⬝ᵥ b : ℝ) : ℂ) * Complex.I -
          (((1 / 2 : ℝ) * (t ⬝ᵥ S.mulVec t) : ℝ) : ℂ) +
          ∫ x : Fin n → ℝ, (Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1 -
            ((((t ⬝ᵥ x) * {y : Fin n → ℝ | ‖WithLp.toLp 2 y‖ < 1}.indicator 1 x : ℝ) : ℂ) *
              Complex.I)) ∂ν)) :
    ∀ α : Fin n →₀ ℕ,
      (multiFactorial α : ℝ) * MvPowerSeries.coeff α (constCoeffExp A).val =
        ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ := by
  let Aν : ConstCoeffSeries n :=
    seqEquivMvPowerSeries n ℝ (fun α ↦ levyCumulantSeq b S ν α / (multiFactorial α : ℝ))
  let Mser : ConstCoeffSeries n :=
    seqEquivMvPowerSeries n ℝ
      (fun α ↦ (multiFactorial α : ℝ)⁻¹ * ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ)
  have hAν_eq : A.1 = Aν := by
    ext α
    rw [seqEquivMvPowerSeries_apply]
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))
      (mul_comm _ _ |>.trans (hA_eq α))
  have hdir_eq : ∀ u : Fin n → ℝ, dirSeries u (constCoeffExp A).val = dirSeries u Mser := fun u ↦ by
    have hslice : charFunSlice μ u = fun s : ℝ ↦ Complex.exp (ballLevySlice b S ν u s) :=
      funext fun s ↦ hchar (s • u)
    have hball := contDiffOn_and_taylorPS_ballLevySlice b S hν0 hν_mon u
    have hderiv1 : PowerSeries.derivative (dirSeries u (constCoeffExp A).val) =
        PowerSeries.derivative (dirSeries u A.1) * dirSeries u (constCoeffExp A).val :=
      derivative_dirSeries_constCoeffExp u A
    have hderiv2 : PowerSeries.derivative (dirSeries u Mser) =
        PowerSeries.derivative (dirSeries u A.1) * dirSeries u Mser := by
      rw [← taylorPS_charFunSlice hmon u, hslice, taylorPS_exp_deriv_eq hball.1, hball.2, hAν_eq]
    have h0_1 : PowerSeries.constantCoeff (dirSeries u (constCoeffExp A).val) = 1 := by
      rw [constantCoeff_dirSeries, (constCoeffExp A).constantCoeff_eq_one, Complex.ofReal_one]
    have h0_2 : PowerSeries.constantCoeff (dirSeries u Mser) = 1 := by
      rw [constantCoeff_dirSeries, ← coeff_zero_eq_constantCoeff, seqEquivMvPowerSeries_apply]
      simp [multiFactorial_zero]
    exact eq_of_derivative_eq_mul (h0_1.trans h0_2.symm) hderiv1 hderiv2
  have hexp_eq : (constCoeffExp A).val = Mser := eq_of_dirSeries_eq hdir_eq
  intro α
  have hc := congrArg (MvPowerSeries.coeff α) hexp_eq
  rw [seqEquivMvPowerSeries_apply] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)), one_mul]

end CoefficientBridges

end Papers.arxiv_2602_10926
end
