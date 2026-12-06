module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.MellinMoment
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Singular-Series Dirichlet Series and Continuation (`§5`, `Lemma \ref{lem:singular-Dirichlet}`)

Formalization of the singular-series Dirichlet series `D_𝔖(z)` (`§5`, `(5.1)`--`(5.3)`) from
SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a
uniform zeta-ratios conjecture* (`arXiv:2610.32672`):

- `Papers.«arxiv-2610.32672».singularSeriesDirichlet`:
  `D_𝔖(z) = ∑_{k ≥ 1} 𝔖(k) k^{-z}` (`Re z > 1`).
- `Papers.«arxiv-2610.32672».singularSeriesDirichletCont`: meromorphic continuation
  `ζ(z) ζ(1 + z) A(z)` (`(5.2)`).
- `Papers.«arxiv-2610.32672».zetaFunctionalFactorOneSub`: functional-equation factor
  `χ(1 - z) = 2 (2 π)^{-z} Γ(z) cos(π z / 2)` (`(5.3)`).
- `Papers.«arxiv-2610.32672».singularSeriesDirichlet_eq_cont`,
  `Papers.«arxiv-2610.32672».singularSeriesDirichlet_eq_euler`:
  `Lemma \ref{lem:singular-Dirichlet}` Euler products and continuation identity `(5.2)`.
- `Papers.«arxiv-2610.32672».ratiosConstantFactor_eq_chi_mul_singularSeriesDirichletCont`: `(5.3)`
  `C(z) = χ(1 - z) D_𝔖(z)`.
- `Papers.«arxiv-2610.32672».singularSeriesDirichletCont_residue_one`: simple pole of residue `1`
  at `z = 1`.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 5
  (`\label{sec:singular}`, `Lemma \ref{lem:singular-Dirichlet}`, `(5.1)`--`(5.3)`).

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

namespace Papers.arxiv_2610_32672

/-- The singular-series Dirichlet series `D_𝔖(z) = ∑_{k ≥ 1} 𝔖(k) k^{-z}` (`§5`, `Re z > 1`). -/
noncomputable def singularSeriesDirichlet (z : ℂ) : ℂ :=
  ∑' k : ℕ, if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0

/-- Definitional unfolding of `singularSeriesDirichlet`. -/
theorem singularSeriesDirichlet_def (z : ℂ) :
    singularSeriesDirichlet z =
      ∑' k : ℕ, if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0 := rfl

/-- Meromorphic continuation `ζ(z) ζ(1 + z) A(z)` of `D_𝔖(z)` to `Re z > 0` (`(5.2)`). -/
noncomputable def singularSeriesDirichletCont (z : ℂ) : ℂ :=
  riemannZeta z * riemannZeta (1 + z) * primePairEulerProduct z

/-- Definitional unfolding of `singularSeriesDirichletCont`. -/
theorem singularSeriesDirichletCont_def (z : ℂ) :
    singularSeriesDirichletCont z =
      riemannZeta z * riemannZeta (1 + z) * primePairEulerProduct z := rfl

/-- The functional-equation factor `χ(1 - z) = 2 (2 π)^{-z} Γ(z) cos(π z / 2)` (`(5.3)`). -/
noncomputable def zetaFunctionalFactorOneSub (z : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos ((Real.pi : ℂ) * z / 2)

/-- Definitional unfolding of `zetaFunctionalFactorOneSub`. -/
theorem zetaFunctionalFactorOneSub_def (z : ℂ) :
    zetaFunctionalFactorOneSub z =
      2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
        Complex.cos ((Real.pi : ℂ) * z / 2) := rfl

private noncomputable def oddPrimePartProd (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private lemma oddPrimePartProd_one : oddPrimePartProd 1 = 1 := by
  simp [oddPrimePartProd]

private lemma oddPrimePartProd_mul_two (m : ℕ) :
    oddPrimePartProd (2 * m) = oddPrimePartProd m := by
  dsimp only [oddPrimePartProd]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
      hm, or_self, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨hp, hd⟩, hp2⟩
      have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd).mpr (fun h2 ↦ by
        have hle := Nat.le_of_dvd (by decide) h2
        omega) |>.symm
      exact ⟨⟨hp, (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hd⟩, hp2⟩
    · rintro ⟨⟨hp, hd⟩, hp2⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hd 2⟩, hp2⟩

private lemma oddPrimePartProd_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    oddPrimePartProd (a * b) = oddPrimePartProd a * oddPrimePartProd b := by
  dsimp only [oddPrimePartProd]
  have hmul := Nat.primeFactors_mul ha hb
  rw [hmul, Finset.filter_union]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have h1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
  have h2 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpb).1
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2)

private lemma oddPrimePartProd_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    oddPrimePartProd (p ^ k) = if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
  dsimp only [oddPrimePartProd]
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  by_cases hp2 : 2 < p <;> simp [Finset.filter_singleton, hp2]

private lemma oddPrimePartProd_bound_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → oddPrimePartProd m ≤ C * (m : ℝ) ^ ε := by
  have hlim : Tendsto (fun p : ℕ ↦ ((p : ℝ) - 1) / ((p : ℝ) - 2) * (p : ℝ) ^ (-ε))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ ↦ ((p : ℝ) - 1) / ((p : ℝ) - 2)) atTop (𝓝 1) := by
      have hcast : Tendsto (fun p : ℕ ↦ (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hsub : (fun x : ℝ ↦ (x - 1) / (x - 2)) =ᶠ[atTop]
          fun x : ℝ ↦ (1 - 1 / x) / (1 - 2 / x) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      have hcomp : Tendsto (fun p : ℕ ↦ (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ))) atTop (𝓝 1) := by
        have hinv1 : Tendsto (fun p : ℕ ↦ 1 - 1 / (p : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcast)
        have hinv2 : Tendsto (fun p : ℕ ↦ 1 - 2 / (p : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcast)
        have hdiv := hinv1.div hinv2 (by norm_num)
        rw [sub_zero, div_one] at hdiv
        exact hdiv.congr (fun p ↦ rfl)
      exact hcomp.congr' (EventuallyEq.symm (hsub.comp_tendsto hcast))
    have h2 : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-ε)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
    simpa using h1.mul h2
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  let P : ℕ := max 3 P₀
  let C : ℝ := ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hC_pos : 0 < C := Finset.prod_pos fun p hp ↦ by
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    exact div_pos (by linarith) (by linarith)
  refine ⟨C, hC_pos, fun m hm ↦ ?_⟩
  dsimp only [oddPrimePartProd]
  have hsplit : m.primeFactors.filter (2 < ·) =
      (m.primeFactors.filter (2 < ·)).filter (· ≤ P) ∪
      (m.primeFactors.filter (2 < ·)).filter (P < ·) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hP : p ≤ P
      · exact Or.inl ⟨⟨h1, h2⟩, hP⟩
      · exact Or.inr ⟨⟨h1, h2⟩, Nat.lt_of_not_le hP⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  have hdisj : Disjoint ((m.primeFactors.filter (2 < ·)).filter (· ≤ P))
      ((m.primeFactors.filter (2 < ·)).filter (P < ·)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hle := (Finset.mem_filter.mp h1).2
    have hlt := (Finset.mem_filter.mp h2).2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hsmall_sub : (m.primeFactors.filter (2 < ·)).filter (· ≤ P) ⊆
      (Finset.Icc 3 P).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hp.2⟩, hp.1.1.1⟩
  have hsmall_le : ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (· ≤ P),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ C := by
    dsimp only [C]
    rw [← Finset.prod_sdiff hsmall_sub]
    have hnn : 0 ≤ ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (· ≤ P),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := Finset.prod_nonneg fun p hp ↦ by
      have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact div_nonneg (by linarith) (by linarith)
    have hge1 : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ (Finset.Icc 3 P).filter Nat.Prime) →
        1 ≤ ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro S hS
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha3 : 3 ≤ a :=
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS a (Finset.mem_insert_self a s))).1).1
          have ha_r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
          have hfa : 1 ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by rw [one_le_div (by linarith)]; linarith
          exact one_le_mul_of_one_le_of_one_le hfa
            (ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
    exact le_mul_of_one_le_left hnn (hge1 _ fun _ hp ↦ Finset.sdiff_subset hp)
  have hbig_le : ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (m : ℝ) ^ ε := by
    have hfac : ∀ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (p : ℝ) ^ ε := by
      intro p hp
      have hpP : P < p := (Finset.mem_filter.mp hp).2
      have hpP₀ : P₀ ≤ p := (le_max_right 3 P₀).trans hpP.le
      have hlt := hP₀ p hpP₀
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [Real.rpow_neg hp_pos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hp_pos ε),
        one_mul] at hlt
      exact hlt.le
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, 2 < p) →
        (∀ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (p : ℝ) ^ ε) →
        ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ ∏ p ∈ S, (p : ℝ) ^ ε := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
          intro hge3 hle
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hge3 a (Finset.mem_insert_self a s)
          have hfa_nn : 0 ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
          exact mul_le_mul (hle a (Finset.mem_insert_self a s))
            (ih (fun q hq ↦ hge3 q (Finset.mem_insert_of_mem hq))
              (fun q hq ↦ hle q (Finset.mem_insert_of_mem hq)))
            (Finset.prod_nonneg fun q hq ↦ by
              have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge3 q (Finset.mem_insert_of_mem hq)
              exact div_nonneg (by linarith) (by linarith))
            (hfa_nn.trans (hle a (Finset.mem_insert_self a s)))
    have h1 : ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
        ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·), (p : ℝ) ^ ε :=
      haux _ (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) hfac
    have h2 : ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·), (p : ℝ) ^ ε =
        ((∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·), p : ℕ) : ℝ) ^ ε := by
      let S := (m.primeFactors.filter (2 < ·)).filter (P < ·)
      change ∏ p ∈ S, (p : ℝ) ^ ε = ((∏ p ∈ S, p : ℕ) : ℝ) ^ ε
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
    have h3 : ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·), p ∣ m := by
      refine Finset.prod_primes_dvd _ (fun p hp ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).prime)
        fun p hp ↦ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have h4 : ∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·), p ≤ m := Nat.le_of_dvd hm h3
    have h5 : ((∏ p ∈ (m.primeFactors.filter (2 < ·)).filter (P < ·), p : ℕ) : ℝ) ^ ε ≤
        (m : ℝ) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h4) hε.le
    exact h1.trans (h2 ▸ h5)
  exact mul_le_mul hsmall_le hbig_le (Finset.prod_nonneg fun p hp ↦ by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact div_nonneg (by linarith) (by linarith)) hC_pos.le

private lemma twinPrimeEulerFactor_norm_bound (p : Nat.Primes) :
    |twinPrimeEulerFactor p - 1| ≤ 4 * ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
  rw [twinPrimeEulerFactor_def]
  by_cases hp2 : 2 < (p : ℕ)
  · simp only [hp2, ↓reduceIte, sub_sub_cancel_left, abs_neg, one_div, abs_inv]
    have hp3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
    have hden : (1 / 2 : ℝ) * ((p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := by linarith
    have hsq : (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ 2 ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
    rw [abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by linarith), Real.rpow_two,
      ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  · simp only [hp2, ↓reduceIte, sub_self, abs_zero]
    positivity

private lemma multipliable_twinPrimeEulerFactor :
    Multipliable (fun p : Nat.Primes ↦ twinPrimeEulerFactor p) := by
  have hsum : Summable (fun p : Nat.Primes ↦ 4 * ((p : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
      Subtype.val_injective).mul_left 4
  have hsub : Summable (fun p : Nat.Primes ↦ twinPrimeEulerFactor p - 1) :=
    Summable.of_norm_bounded hsum fun p ↦ by
      simpa [Real.norm_eq_abs] using twinPrimeEulerFactor_norm_bound p
  exact (Real.multipliable_one_add_of_summable hsub).congr fun p ↦ by ring

private lemma multipliable_cplx_twinPrimeEulerFactor :
    Multipliable (fun p : Nat.Primes ↦ (twinPrimeEulerFactor p : ℂ)) :=
  multipliable_twinPrimeEulerFactor.map Complex.ofRealHom Complex.continuous_ofReal

private lemma tprod_cplx_twinPrimeEulerFactor :
    (∏' p : Nat.Primes, (twinPrimeEulerFactor p : ℂ)) = (twinPrimeConst : ℂ) := by
  rw [twinPrimeConst_def]
  exact (multipliable_twinPrimeEulerFactor.map_tprod Complex.ofRealHom
    Complex.continuous_ofReal).symm

private lemma primePairEulerProduct_multipliable_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Multipliable (fun p : Nat.Primes ↦ primePairEulerFactor z p) := by
  let σ : ℝ := 1 + min z.re 1
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [lt_min hz zero_lt_one]
  have hsum : Summable (fun p : Nat.Primes ↦ 16 * ((p : ℕ) : ℝ) ^ (-σ)) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).comp_injective
      Subtype.val_injective).mul_left 16
  have hsub : Summable (fun p : Nat.Primes ↦ primePairEulerFactor z p - 1) := by
    refine Summable.of_norm_bounded hsum fun p ↦ ?_
    rw [primePairEulerFactor_def, sub_sub_cancel_left, norm_neg, norm_div]
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hpz : ‖((p : ℕ) : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hnum : ‖(((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2‖ ≤ 4 := by
      rw [norm_pow]
      have htri : ‖((p : ℕ) : ℂ) ^ (-z) - 1‖ ≤ 2 := by
        have := norm_sub_le (((p : ℕ) : ℂ) ^ (-z)) 1
        simp only [norm_one] at this; linarith
      nlinarith [norm_nonneg (((p : ℕ) : ℂ) ^ (-z) - 1)]
    have hden : (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) ≤ ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
      rw [norm_pow, show (((p : ℕ) : ℂ) - 1) = ((((p : ℕ) : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.rpow_two]
      nlinarith
    have hden_pos : 0 < ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
      have : (0 : ℝ) < (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
      linarith
    rw [div_le_iff₀ hden_pos]
    have hp_rpow1 : ((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ σ = 1 := by
      rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
    have hp_rpow2 : ((p : ℕ) : ℝ) ^ σ ≤ ((p : ℕ) : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by dsimp only [σ]; linarith [min_le_right z.re 1])
    calc ‖(((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2‖ ≤ 4 := hnum
      _ = 4 * (((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ σ) := by rw [hp_rpow1, mul_one]
      _ = (16 * ((p : ℕ) : ℝ) ^ (-σ)) * ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ σ) := by ring
      _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-σ)) * ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ)) := by gcongr
      _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-σ)) * ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by gcongr
  exact (Complex.multipliable_one_add_of_summable hsub).congr fun p ↦ by ring

private lemma primePairEulerFactor_eq_twinPrime_mul {z : ℂ} (hz : 0 < z.re) (p : Nat.Primes) :
    primePairEulerFactor z p * (1 - ((p : ℕ) : ℂ) ^ (-1 - z))⁻¹ =
      if 2 < (p : ℕ) then
        (twinPrimeEulerFactor p : ℂ) * (1 + ((p : ℕ) : ℂ) ^ (-z) / (((p : ℕ) : ℂ) - 2))
      else (2 : ℂ) * (2 : ℂ) ^ (-z) := by
  have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hp1_ne : ((p : ℕ) : ℂ) - 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [sub_re, natCast_re, one_re, Complex.zero_re] at hre
    have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    linarith
  have hcpow_split : ((p : ℕ) : ℂ) ^ (-1 - z) = ((p : ℕ) : ℂ)⁻¹ * ((p : ℕ) : ℂ) ^ (-z) := by
    rw [show (-1 - z : ℂ) = (-1 : ℂ) + (-z) by ring, Complex.cpow_add _ _ hp_ne,
      Complex.cpow_neg_one]
  have h1m1z_ne : 1 - ((p : ℕ) : ℂ)⁻¹ * ((p : ℕ) : ℂ) ^ (-z) ≠ 0 := by
    rw [← hcpow_split]
    intro h0
    have hnorm : ‖((p : ℕ) : ℂ) ^ (-1 - z)‖ = 1 := by
      rw [show ((p : ℕ) : ℂ) ^ (-1 - z) = 1 from (sub_eq_zero.mp h0).symm, norm_one]
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
    rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, sub_re, neg_re, one_re] at hnorm
    have hlt : ((p : ℕ) : ℝ) ^ (-1 - z.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
    linarith
  have hpz_sub_ne : ((p : ℕ) : ℂ) - ((p : ℕ) : ℂ) ^ (-z) ≠ 0 := by
    intro h0
    apply h1m1z_ne
    rw [show 1 - ((p : ℕ) : ℂ)⁻¹ * ((p : ℕ) : ℂ) ^ (-z) =
      (((p : ℕ) : ℂ) - ((p : ℕ) : ℂ) ^ (-z)) / ((p : ℕ) : ℂ) by field_simp [hp_ne], h0, zero_div]
  by_cases hp2 : 2 < (p : ℕ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h)]
    simp only [primePairEulerFactor_def, twinPrimeEulerFactor_def, hp2, ↓reduceIte]
    have hp2_ne : ((p : ℕ) : ℂ) - 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, natCast_re, Complex.re_ofNat, Complex.zero_re] at hre
      have h3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
      linarith
    push_cast
    rw [hcpow_split]
    field_simp [hp_ne, hp1_ne, hp2_ne, h1m1z_ne, hpz_sub_ne]
    ring
  · have hp_eq2 : (p : ℕ) = 2 := by
      have := p.prop.two_le
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
    simp only [primePairEulerFactor_def, hp_eq2]
    push_cast
    have hpow2 : (2 : ℂ) ^ (-1 - z) = (2 : ℂ)⁻¹ * (2 : ℂ) ^ (-z) := by
      rw [show (-1 - z : ℂ) = (-1 : ℂ) + (-z) by ring, Complex.cpow_add _ _ two_ne_zero,
        Complex.cpow_neg_one]
    have h1m2_ne : 1 - (2 : ℂ)⁻¹ * (2 : ℂ) ^ (-z) ≠ 0 := by
      simpa [hp_eq2] using h1m1z_ne
    have h2sub_ne : (2 : ℂ) - (2 : ℂ) ^ (-z) ≠ 0 := by
      simpa [hp_eq2] using hpz_sub_ne
    rw [hpow2]
    field_simp [h1m2_ne, h2sub_ne]
    ring

private lemma primePairEulerFactor_mul_inv_zeta_eq {z : ℂ} (hz : 1 < z.re) (p : Nat.Primes) :
    primePairEulerFactor z p * (1 - ((p : ℕ) : ℂ) ^ (-1 - z))⁻¹ *
        (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹ =
      if 2 < (p : ℕ) then
        (twinPrimeEulerFactor p : ℂ) *
          (1 + ((((p : ℕ) : ℂ) - 1) / (((p : ℕ) : ℂ) - 2)) *
            (((p : ℕ) : ℂ) ^ (-z) * (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹))
      else (2 : ℂ) * (2 : ℂ) ^ (-z) * (1 - (2 : ℂ) ^ (-z))⁻¹ := by
  rw [primePairEulerFactor_eq_twinPrime_mul (zero_lt_one.trans hz)]
  by_cases hp2 : 2 < (p : ℕ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h), ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h),
      mul_assoc]
    congr 1
    have hp2_ne : ((p : ℕ) : ℂ) - 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, natCast_re, Complex.re_ofNat, Complex.zero_re] at hre
      have h3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
      linarith
    have hz_pos : 0 < z.re := zero_lt_one.trans hz
    have h1mz_ne : 1 - ((p : ℕ) : ℂ) ^ (-z) ≠ 0 := by
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
      intro h0
      have hnorm : ‖((p : ℕ) : ℂ) ^ (-z)‖ = 1 := by
        rw [show ((p : ℕ) : ℂ) ^ (-z) = 1 from (sub_eq_zero.mp h0).symm, norm_one]
      rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re] at hnorm
      have hlt : ((p : ℕ) : ℝ) ^ (-z.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
      linarith
    field_simp [hp2_ne, h1mz_ne]
    ring
  · have hp_eq2 : (p : ℕ) = 2 := by
      have := p.prop.two_le
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2), ite_eq_right_iff.mpr (fun h ↦ absurd h hp2),
      hp_eq2]
    push_cast
    ring

/-- **`Lemma \ref{lem:singular-Dirichlet}` (`(5.2)`)**: for `Re z > 1`, `D_𝔖(z)` converges
absolutely and equals `ζ(z) ζ(1 + z) A(z)`. -/
theorem singularSeriesDirichlet_eq_cont {z : ℂ} (hz : 1 < z.re) :
    Summable (fun k : ℕ ↦ if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0) ∧
    singularSeriesDirichlet z = singularSeriesDirichletCont z := by
  let ε : ℝ := (z.re - 1) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hz)
  obtain ⟨C, hC, hodd_bd⟩ := oddPrimePartProd_bound_eps hε
  have hC2_nn : 0 ≤ twinPrimeConst := by
    rw [twinPrimeConst_def]
    refine tprod_nonneg fun p ↦ ?_
    rw [twinPrimeEulerFactor_def]
    split_ifs with hp2
    · have hp3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
      have hsq : (1 : ℝ) ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
      rw [sub_nonneg, div_le_one (by positivity)]; exact hsq
    · norm_num
  have hsum_bd : Summable (fun k : ℕ ↦
      if 1 ≤ k then (2 * twinPrimeConst * C) * (k : ℝ) ^ (-(1 + ε)) else 0) := by
    refine ((Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1)).mul_left
      (2 * twinPrimeConst * C)).of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs
    · exact le_rfl
    · positivity
  have hterm_le : ∀ k : ℕ, ‖if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0‖ ≤
      if 1 ≤ k then (2 * twinPrimeConst * C) * (k : ℝ) ^ (-(1 + ε)) else 0 := fun k ↦ by
    split_ifs with hk
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show (k : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
        Complex.neg_re]
      have hss_bd : |singularSeries k| ≤ 2 * twinPrimeConst * (C * (k : ℝ) ^ ε) := by
        rw [singularSeries_def]
        split_ifs with hke
        · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC2_nn)
            (Finset.prod_nonneg fun p hp ↦ by
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
              exact div_nonneg (by linarith) (by linarith)))]
          exact mul_le_mul_of_nonneg_left (hodd_bd k hk) (by positivity)
        · rw [abs_zero]; positivity
      have hk_rpow : (k : ℝ) ^ ε * (k : ℝ) ^ (-z.re) = (k : ℝ) ^ (-(1 + ε)) := by
        rw [← Real.rpow_add hk_pos]; congr 1; dsimp only [ε]; ring
      calc |singularSeries k| * (k : ℝ) ^ (-z.re)
          ≤ (2 * twinPrimeConst * (C * (k : ℝ) ^ ε)) * (k : ℝ) ^ (-z.re) :=
            mul_le_mul_of_nonneg_right hss_bd (Real.rpow_nonneg hk_pos.le _)
        _ = (2 * twinPrimeConst * C) * ((k : ℝ) ^ ε * (k : ℝ) ^ (-z.re)) := by ring
        _ = (2 * twinPrimeConst * C) * (k : ℝ) ^ (-(1 + ε)) := by rw [hk_rpow]
    · simp
  have hsumm : Summable (fun k : ℕ ↦
      if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0) :=
    Summable.of_norm_bounded hsum_bd hterm_le
  refine ⟨hsumm, ?_⟩
  let g : ℕ → ℂ := fun m ↦ if m = 0 then 0 else (oddPrimePartProd m : ℂ) * (m : ℂ) ^ (-z)
  have hg_zero : g 0 = 0 := rfl
  have hg_one : g 1 = 1 := by simp [g, oddPrimePartProd_one]
  have hg_cop : ∀ {a b : ℕ}, a.Coprime b → g (a * b) = g a * g b := by
    intro a b hcop
    rcases eq_or_ne a 0 with rfl | ha
    · simp [g]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [g]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [g, ha, ↓reduceIte, hb, hab]
    rw [oddPrimePartProd_coprime ha hb hcop, Complex.ofReal_mul, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  have hg_norm_sum : Summable (fun m : ℕ ↦ ‖g m‖) := by
    have hsum_m : Summable (fun m : ℕ ↦ C * (m : ℝ) ^ (-(1 + ε))) :=
      (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1)).mul_left C
    refine hsum_m.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [g, ↓reduceIte, norm_zero]
      positivity
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hodd_nn : 0 ≤ oddPrimePartProd m := by
        dsimp only [oddPrimePartProd]
        refine Finset.prod_nonneg fun p hp ↦ ?_
        have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        exact div_nonneg (by linarith) (by linarith)
      dsimp only [g]
      simp only [hm, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
        Complex.neg_re, abs_of_nonneg hodd_nn]
      have hm_rpow : (m : ℝ) ^ ε * (m : ℝ) ^ (-z.re) = (m : ℝ) ^ (-(1 + ε)) := by
        rw [← Real.rpow_add hm_pos]; congr 1; dsimp only [ε]; ring
      calc oddPrimePartProd m * (m : ℝ) ^ (-z.re)
          ≤ (C * (m : ℝ) ^ ε) * (m : ℝ) ^ (-z.re) :=
            mul_le_mul_of_nonneg_right (hodd_bd m hm1) (Real.rpow_nonneg hm_pos.le _)
        _ = C * (m : ℝ) ^ (-(1 + ε)) := by rw [← hm_rpow]; ring
  have hg_sum : Summable g := Summable.of_norm hg_norm_sum
  have hdir_eq : singularSeriesDirichlet z =
      (2 : ℂ) * (twinPrimeConst : ℂ) * (2 : ℂ) ^ (-z) * ∑' m : ℕ, g m := by
    rw [singularSeriesDirichlet_def, ← tsum_mul_left]
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by
      dsimp only at h; omega
    have hsupp : Function.support
        (fun k : ℕ ↦ if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0) ⊆
        Set.range (fun m : ℕ ↦ 2 * m) := by
      intro k hk
      rw [Function.mem_support] at hk
      by_cases hk1 : 1 ≤ k
      · have hev : Even k := by
          by_contra hne
          exact hk (by simp [singularSeries_of_odd (Nat.not_even_iff_odd.mp hne)])
        obtain ⟨m, hm⟩ := hev
        exact ⟨m, by dsimp only; omega⟩
      · exfalso; apply hk; simp [hk1]
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [g]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have h2m1 : 1 ≤ 2 * m := by omega
      have hpos_2m : 0 < 2 * m ∧ Even (2 * m) := ⟨by omega, ⟨m, by omega⟩⟩
      dsimp only [g]
      simp only [h2m1, ↓reduceIte, hm, singularSeries_def, hpos_2m]
      change ((2 * twinPrimeConst * oddPrimePartProd (2 * m) : ℝ) : ℂ) *
          ((2 * m : ℕ) : ℂ) ^ (-z) =
        (2 : ℂ) * (twinPrimeConst : ℂ) * (2 : ℂ) ^ (-z) *
          ((oddPrimePartProd m : ℂ) * (m : ℂ) ^ (-z))
      have hpow2m : ((2 * m : ℕ) : ℂ) ^ (-z) = (2 : ℂ) ^ (-z) * (m : ℂ) ^ (-z) := by
        simpa using Complex.natCast_mul_natCast_cpow 2 m (-z)
      rw [oddPrimePartProd_mul_two, hpow2m]
      push_cast
      ring
  have heuler_g := EulerProduct.eulerProduct_tprod hg_one hg_cop hg_norm_sum hg_zero
  have hz_pos : 0 < z.re := zero_lt_one.trans hz
  have hz1_pos : 1 < (1 + z).re := by simp only [add_re, one_re]; linarith
  have hzeta_prod1 := riemannZeta_eulerProduct_tprod hz
  have hzeta_prod2 := riemannZeta_eulerProduct_tprod hz1_pos
  have hmult1 : Multipliable (fun p : Nat.Primes ↦ (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹) :=
    (riemannZeta_eulerProduct_hasProd hz).multipliable
  have hmult2 : Multipliable (fun p : Nat.Primes ↦ (1 - ((p : ℕ) : ℂ) ^ (-1 - z))⁻¹) :=
    ((riemannZeta_eulerProduct_hasProd hz1_pos).multipliable).congr fun p ↦ by
      rw [show (-1 - z : ℂ) = -(1 + z) by ring]
  have hmultA := primePairEulerProduct_multipliable_of_re_pos hz_pos
  rw [hdir_eq, ← heuler_g, singularSeriesDirichletCont_def, ← hzeta_prod1, ← hzeta_prod2,
    primePairEulerProduct_def]
  have hmul_rhs :
      (∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹) *
        (∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-(1 + z)))⁻¹) *
        (∏' p : Nat.Primes, primePairEulerFactor z p) =
      ∏' p : Nat.Primes,
        (primePairEulerFactor z p * (1 - ((p : ℕ) : ℂ) ^ (-1 - z))⁻¹ *
          (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹) := by
    have hprod12 :
        (∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹) *
          (∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-(1 + z)))⁻¹) =
        ∏' p : Nat.Primes,
          ((1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹ * (1 - ((p : ℕ) : ℂ) ^ (-1 - z))⁻¹) := by
      rw [← hmult1.tprod_mul (hmult2.congr fun p ↦ by rw [show (-1 - z : ℂ) = -(1 + z) by ring])]
      congr 1 with p; rw [show (-1 - z : ℂ) = -(1 + z) by ring]
    rw [hprod12, ← (hmult1.mul hmult2).tprod_mul hmultA]
    congr 1 with p; ring
  rw [hmul_rhs]
  simp_rw [primePairEulerFactor_mul_inv_zeta_eq hz]
  let F_odd : Nat.Primes → ℂ := fun p ↦
    if 2 < (p : ℕ) then
      1 + ((((p : ℕ) : ℂ) - 1) / (((p : ℕ) : ℂ) - 2)) *
        (((p : ℕ) : ℂ) ^ (-z) * (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹)
    else 1
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h12 : 1 - (2 : ℂ) ^ (-z) ≠ 0 := by
    intro h0
    have hn : ‖(2 : ℂ) ^ (-z)‖ = 1 := by
      rw [show (2 : ℂ) ^ (-z) = 1 from (sub_eq_zero.mp h0).symm, norm_one]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos two_pos, Complex.neg_re] at hn
    linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : -z.re < 0)]
  have hcpow_nat_pow : ∀ (a : ℕ) (k : ℕ), ((a : ℂ) ^ k) ^ (-z) = ((a : ℂ) ^ (-z)) ^ k := by
    intro a k
    rcases eq_or_ne a 0 with rfl | ha
    · cases k with
      | zero => simp
      | succ k =>
          have hnz : (-z : ℂ) ≠ 0 := by
            intro hz0
            have hre := congrArg Complex.re hz0
            simp only [neg_re, Complex.zero_re] at hre
            linarith
          simp [zero_pow (Nat.succ_ne_zero k), hnz]
    · induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ, ← Nat.cast_pow, ← Nat.cast_mul]
          have h1 : (((a ^ k * a : ℕ) : ℂ)) ^ (-z) =
              ((a ^ k : ℕ) : ℂ) ^ (-z) * (a : ℂ) ^ (-z) := by
            rw [Nat.cast_mul]
            exact Complex.natCast_mul_natCast_cpow (a ^ k) a (-z)
          rw [h1]
          push_cast at ih ⊢
          rw [ih]
  have hprime_pow_tsum : ∀ p : Nat.Primes, ∑' k : ℕ, g ((p : ℕ) ^ k) =
      if 2 < (p : ℕ) then F_odd p else (1 - (2 : ℂ) ^ (-z))⁻¹ := by
    intro p
    by_cases hp2 : 2 < (p : ℕ)
    · simp only [hp2, ↓reduceIte, F_odd]
      let q : ℂ := ((p : ℕ) : ℂ) ^ (-z)
      have hq_norm : ‖q‖ < 1 := by
        have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by positivity
        have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
        dsimp only [q]
        rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have hq_geom : HasSum (fun k : ℕ ↦ q ^ (k + 1)) (q * (1 - q)⁻¹) := by
        have hg := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left q
        simpa [pow_succ'] using hg
      have hsumm_p : Summable (fun k : ℕ ↦ g ((p : ℕ) ^ k)) :=
        hg_sum.comp_injective (Nat.pow_right_injective p.prop.two_le)
      rw [hsumm_p.tsum_eq_zero_add, pow_zero, hg_one]
      congr 1
      have hterm : ∀ k : ℕ, g ((p : ℕ) ^ (k + 1)) =
          ((((p : ℕ) : ℂ) - 1) / (((p : ℕ) : ℂ) - 2)) * q ^ (k + 1) := fun k ↦ by
        dsimp only [g, q]
        simp only [pow_ne_zero _ p.prop.ne_zero, ↓reduceIte]
        rw [oddPrimePartProd_prime_pow p.prop (Nat.succ_le_succ (Nat.zero_le k))]
        simp only [hp2, ↓reduceIte, Nat.cast_pow, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_natCast, Complex.ofReal_one]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Complex.ofReal_natCast, hcpow_nat_pow]
        norm_num
      simp_rw [hterm, tsum_mul_left]
      rw [hq_geom.tsum_eq]
    · have hp_eq2 : (p : ℕ) = 2 := by
        have := p.prop.two_le
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2), hp_eq2]
      have hq_norm : ‖(2 : ℂ) ^ (-z)‖ < 1 := by
        rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos two_pos, Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      have hterm : ∀ k : ℕ, g (2 ^ k) = ((2 : ℂ) ^ (-z)) ^ k := fun k ↦ by
        dsimp only [g]
        simp only [pow_ne_zero _ two_ne_zero, ↓reduceIte]
        rcases eq_or_ne k 0 with rfl | hk
        · simp [oddPrimePartProd_one]
        · rw [oddPrimePartProd_prime_pow Nat.prime_two (Nat.pos_of_ne_zero hk)]
          simp only [show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte, Complex.ofReal_one, one_mul,
            Nat.cast_pow]
          simpa using hcpow_nat_pow 2 k
      simp_rw [hterm]
      exact (hasSum_geometric_of_norm_lt_one hq_norm).tsum_eq
  have hmult_G : Multipliable (fun p : Nat.Primes ↦ ∑' k : ℕ, g ((p : ℕ) ^ k)) :=
    (EulerProduct.eulerProduct_hasProd hg_one hg_cop hg_norm_sum hg_zero).multipliable
  have hmult_s : Multipliable (fun p : Nat.Primes ↦ if p = p2 then 1 - (2 : ℂ) ^ (-z) else 1) :=
    (hasProd_single p2 (fun p hp ↦ by simp [hp])).multipliable
  have hF_odd_eq : ∀ p : Nat.Primes,
      F_odd p = (if p = p2 then 1 - (2 : ℂ) ^ (-z) else 1) * ∑' k : ℕ, g ((p : ℕ) ^ k) := by
    intro p
    rw [hprime_pow_tsum]
    by_cases hp : p = p2
    · rw [hp]
      simp only [↓reduceIte, F_odd, p2, lt_self_iff_false]
      exact (mul_inv_cancel₀ h12).symm
    · have hp2 : 2 < (p : ℕ) := by
        have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
        have := p.prop.two_le; omega
      simp [hp, hp2]
  have hmult_F_odd : Multipliable F_odd :=
    (hmult_s.mul hmult_G).congr (fun p ↦ (hF_odd_eq p).symm)
  have htprod_G : (∏' p : Nat.Primes, ∑' k : ℕ, g ((p : ℕ) ^ k)) =
      (1 - (2 : ℂ) ^ (-z))⁻¹ * ∏' p : Nat.Primes, F_odd p := by
    have hmult_G_upd :
        Multipliable (Function.update (fun p : Nat.Primes ↦ ∑' k : ℕ, g ((p : ℕ) ^ k)) p2 1) :=
      hmult_F_odd.congr fun p ↦ by
        by_cases hp : p = p2
        · rw [hp, Function.update_self]; simp [F_odd, p2]
        · have hp2 : 2 < (p : ℕ) := by
            have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
            have := p.prop.two_le; omega
          rw [Function.update_of_ne hp, hprime_pow_tsum]
          simp only [hp2, ↓reduceIte]
    have hsplit_G := hmult_G_upd.tprod_eq_mul_tprod_ite' p2
    have hmult_F_upd : Multipliable (Function.update F_odd p2 1) :=
      hmult_F_odd.congr fun p ↦ by
        by_cases hp : p = p2
        · rw [hp, Function.update_self]; simp [F_odd, p2]
        · rw [Function.update_of_ne hp]
    have hsplit_F := hmult_F_upd.tprod_eq_mul_tprod_ite' p2
    have hp2_G : ∑' k : ℕ, g ((p2 : ℕ) ^ k) = (1 - (2 : ℂ) ^ (-z))⁻¹ := by
      rw [hprime_pow_tsum]; simp [p2]
    have hp2_F : F_odd p2 = 1 := by
      dsimp only [F_odd, p2]; simp
    have htail_eq : (∏' p : Nat.Primes, if p = p2 then 1 else ∑' k : ℕ, g ((p : ℕ) ^ k)) =
        ∏' p : Nat.Primes, if p = p2 then 1 else F_odd p := by
      congr 1 with p
      split_ifs with hp
      · rfl
      · have hp2 : 2 < (p : ℕ) := by
          have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
          have := p.prop.two_le; omega
        rw [hprime_pow_tsum]; simp only [hp2, ↓reduceIte]
    have htprod_F : ∏' p : Nat.Primes, F_odd p =
        ∏' p : Nat.Primes, if p = p2 then 1 else F_odd p := by
      rw [hsplit_F, hp2_F, one_mul]
    rw [hsplit_G, hp2_G, htail_eq, ← htprod_F]
  have hp2_CF : (twinPrimeEulerFactor p2 : ℂ) * F_odd p2 = 1 := by
    have h2 : ¬ 2 < (p2 : ℕ) := by decide
    rw [twinPrimeEulerFactor_def]
    dsimp only [F_odd]
    simp [h2]
  have hmult_rhs_upd : Multipliable (Function.update (fun p : Nat.Primes ↦
      if 2 < (p : ℕ) then
        (twinPrimeEulerFactor p : ℂ) *
          (1 + ((((p : ℕ) : ℂ) - 1) / (((p : ℕ) : ℂ) - 2)) *
            (((p : ℕ) : ℂ) ^ (-z) * (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹))
      else (2 : ℂ) * (2 : ℂ) ^ (-z) * (1 - (2 : ℂ) ^ (-z))⁻¹) p2 1) := by
    have hmult_C2_F := multipliable_cplx_twinPrimeEulerFactor.mul hmult_F_odd
    have hmult_tail : Multipliable (fun p : Nat.Primes ↦
        if p = p2 then 1 else (twinPrimeEulerFactor p : ℂ) * F_odd p) := by
      refine hmult_C2_F.congr fun p ↦ ?_
      by_cases hp : p = p2
      · rw [hp]; simp [hp2_CF]
      · simp [hp]
    refine hmult_tail.congr fun p ↦ ?_
    by_cases hp : p = p2
    · subst hp; rw [Function.update_self]; split_ifs with h1 <;> [rfl; exact absurd rfl h1]
    · have hp2 : 2 < (p : ℕ) := by
        have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
        have := p.prop.two_le; omega
      rw [Function.update_of_ne hp, ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h)]
      simp only [hp2, ↓reduceIte, F_odd]
  have htprod_rhs :
      (∏' p : Nat.Primes,
        if 2 < (p : ℕ) then
          (twinPrimeEulerFactor p : ℂ) *
            (1 + ((((p : ℕ) : ℂ) - 1) / (((p : ℕ) : ℂ) - 2)) *
              (((p : ℕ) : ℂ) ^ (-z) * (1 - ((p : ℕ) : ℂ) ^ (-z))⁻¹))
        else (2 : ℂ) * (2 : ℂ) ^ (-z) * (1 - (2 : ℂ) ^ (-z))⁻¹) =
      (2 : ℂ) * (2 : ℂ) ^ (-z) * (1 - (2 : ℂ) ^ (-z))⁻¹ *
        ((twinPrimeConst : ℂ) * ∏' p : Nat.Primes, F_odd p) := by
    rw [hmult_rhs_upd.tprod_eq_mul_tprod_ite' p2, ← tprod_cplx_twinPrimeEulerFactor,
      ← multipliable_cplx_twinPrimeEulerFactor.tprod_mul hmult_F_odd]
    simp only [p2, lt_self_iff_false, ↓reduceIte]
    congr 1
    have hmult_CF_upd : Multipliable
        (Function.update (fun p : Nat.Primes ↦ (twinPrimeEulerFactor p : ℂ) * F_odd p) p2 1) :=
      (multipliable_cplx_twinPrimeEulerFactor.mul hmult_F_odd).congr fun p ↦ by
        by_cases hp : p = p2
        · rw [hp, Function.update_self, hp2_CF]
        · rw [Function.update_of_ne hp]
    have hsplit_CF := hmult_CF_upd.tprod_eq_mul_tprod_ite' p2
    rw [hsplit_CF, hp2_CF, one_mul]
    congr 1 with p
    by_cases hp : p = p2
    · rw [hp]
      change (if p2 = p2 then (1 : ℂ) else _) = if p2 = p2 then 1 else _
      simp only [↓reduceIte]
    · have hp_ne : p ≠ ⟨2, Nat.prime_two⟩ := hp
      have hp2 : 2 < (p : ℕ) := by
        have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
        have := p.prop.two_le; omega
      simp only [hp, hp_ne, hp2, ↓reduceIte, F_odd]
  rw [htprod_G, htprod_rhs]
  ring

/-- Middle Euler product identity in `(5.2)` (`Lemma \ref{lem:singular-Dirichlet}`): for `Re z > 1`,
`D_𝔖(z) = 2^{1 - z} C_2 ζ(z) ∏_{p > 2} (1 + p^{-z} / (p - 2))`. -/
theorem singularSeriesDirichlet_eq_euler {z : ℂ} (hz : 1 < z.re) :
    singularSeriesDirichlet z =
      (2 : ℂ) ^ (1 - z) * (twinPrimeConst : ℂ) * riemannZeta z *
        ∏' p : Nat.Primes,
          if 2 < (p : ℕ) then 1 + ((p : ℕ) : ℂ) ^ (-z) / (((p : ℕ) : ℂ) - 2) else 1 := by
  have hz_pos : 0 < z.re := zero_lt_one.trans hz
  have hz1_pos : 1 < (1 + z).re := by simp only [add_re, one_re]; linarith
  let E_odd : Nat.Primes → ℂ := fun p ↦
    if 2 < (p : ℕ) then 1 + ((p : ℕ) : ℂ) ^ (-z) / (((p : ℕ) : ℂ) - 2) else 1
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hsum_z : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-z.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -z.re < -1)).comp_injective Subtype.val_injective
  have hmult_E : Multipliable E_odd := by
    have hsub : Summable (fun p : Nat.Primes ↦ E_odd p - 1) := by
      refine Summable.of_norm_bounded hsum_z fun p ↦ ?_
      dsimp only [E_odd]
      split_ifs with hp2
      · simp only [add_sub_cancel_left, norm_div]
        have hp3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
        have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
        have hnum : ‖((p : ℕ) : ℂ) ^ (-z)‖ = ((p : ℕ) : ℝ) ^ (-z.re) := by
          rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
            Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
        have hden : (1 : ℝ) ≤ ‖((p : ℕ) : ℂ) - 2‖ := by
          rw [show (((p : ℕ) : ℂ) - 2) = ((((p : ℕ) : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        rw [hnum]
        exact div_le_self (Real.rpow_nonneg hp_pos.le _) hden
      · simp [Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-z.re)]
    exact (Complex.multipliable_one_add_of_summable hsub).congr fun p ↦ by ring
  let zetaInv2 : Nat.Primes → ℂ := fun p ↦ (1 - ((p : ℕ) : ℂ) ^ (-1 - z))⁻¹
  have hmult2 : Multipliable zetaInv2 :=
    ((riemannZeta_eulerProduct_hasProd hz1_pos).multipliable).congr fun p ↦ by
      dsimp only [zetaInv2]
      rw [show (-1 - z : ℂ) = -(1 + z) by ring]
  have hmultA := primePairEulerProduct_multipliable_of_re_pos hz_pos
  have hzeta2 := riemannZeta_eulerProduct_tprod hz1_pos
  have hp2_CE : (twinPrimeEulerFactor p2 : ℂ) * E_odd p2 = 1 := by
    have h2 : ¬ 2 < (p2 : ℕ) := by decide
    simp [twinPrimeEulerFactor_def, E_odd, h2]
  have hmult_lhs_upd :
      Multipliable (Function.update (fun p : Nat.Primes ↦ primePairEulerFactor z p * zetaInv2 p)
        p2 1) := by
    have hmult_CE := multipliable_cplx_twinPrimeEulerFactor.mul hmult_E
    have hmult_tail : Multipliable (fun p : Nat.Primes ↦
        if p = p2 then 1 else (twinPrimeEulerFactor p : ℂ) * E_odd p) :=
      hmult_CE.congr fun p ↦ by
        by_cases hp : p = p2
        · rw [hp]; simp [hp2_CE]
        · simp [hp]
    refine hmult_tail.congr fun p ↦ ?_
    have hfac : primePairEulerFactor z p * zetaInv2 p =
        if 2 < (p : ℕ) then
          (twinPrimeEulerFactor p : ℂ) * (1 + ((p : ℕ) : ℂ) ^ (-z) / (((p : ℕ) : ℂ) - 2))
        else (2 : ℂ) * (2 : ℂ) ^ (-z) :=
      primePairEulerFactor_eq_twinPrime_mul hz_pos p
    by_cases hp : p = p2
    · rw [hp, Function.update_self]; simp only [↓reduceIte]
    · have hp2 : 2 < (p : ℕ) := by
        have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
        have := p.prop.two_le; omega
      rw [Function.update_of_ne hp, hfac]
      simp only [hp, hp2, ↓reduceIte, E_odd]
  have hsplit_lhs := hmult_lhs_upd.tprod_eq_mul_tprod_ite' p2
  have hmult_CE_upd : Multipliable
      (Function.update (fun p : Nat.Primes ↦ (twinPrimeEulerFactor p : ℂ) * E_odd p) p2 1) :=
    (multipliable_cplx_twinPrimeEulerFactor.mul hmult_E).congr fun p ↦ by
      by_cases hp : p = p2
      · rw [hp, Function.update_self, hp2_CE]
      · rw [Function.update_of_ne hp]
  have hsplit_CE := hmult_CE_upd.tprod_eq_mul_tprod_ite' p2
  have htprod_CE :
      (∏' p : Nat.Primes, if p = p2 then 1 else (twinPrimeEulerFactor p : ℂ) * E_odd p) =
        (twinPrimeConst : ℂ) * ∏' p : Nat.Primes, E_odd p := by
    have h1 := hsplit_CE
    rw [hp2_CE, one_mul] at h1
    rw [← h1, multipliable_cplx_twinPrimeEulerFactor.tprod_mul hmult_E,
      tprod_cplx_twinPrimeEulerFactor]
  have htail_eq :
      (∏' p : Nat.Primes, if p = p2 then 1 else primePairEulerFactor z p * zetaInv2 p) =
        ∏' p : Nat.Primes, if p = p2 then 1 else (twinPrimeEulerFactor p : ℂ) * E_odd p := by
    congr 1 with p
    have hfac : primePairEulerFactor z p * zetaInv2 p =
        if 2 < (p : ℕ) then
          (twinPrimeEulerFactor p : ℂ) * (1 + ((p : ℕ) : ℂ) ^ (-z) / (((p : ℕ) : ℂ) - 2))
        else (2 : ℂ) * (2 : ℂ) ^ (-z) :=
      primePairEulerFactor_eq_twinPrime_mul hz_pos p
    by_cases hp : p = p2
    · rw [hp]; simp only [↓reduceIte]
    · have hp2 : 2 < (p : ℕ) := by
        have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
        have := p.prop.two_le; omega
      rw [hfac]
      simp only [hp, hp2, ↓reduceIte, E_odd]
  have h2pow : (2 : ℂ) ^ (1 - z) = (2 : ℂ) * (2 : ℂ) ^ (-z) := by
    rw [show (1 - z : ℂ) = 1 + (-z) by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hprod_id : riemannZeta (1 + z) * primePairEulerProduct z =
      (2 : ℂ) ^ (1 - z) * (twinPrimeConst : ℂ) * ∏' p : Nat.Primes, E_odd p := by
    rw [← hzeta2, primePairEulerProduct_def]
    have h1 : (∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-(1 + z)))⁻¹) =
        ∏' p : Nat.Primes, zetaInv2 p := by
      congr 1 with p; dsimp only [zetaInv2]; rw [show (-1 - z : ℂ) = -(1 + z) by ring]
    rw [h1, ← hmult2.tprod_mul hmultA]
    have hcomm : (∏' p : Nat.Primes, zetaInv2 p * primePairEulerFactor z p) =
        ∏' p : Nat.Primes, primePairEulerFactor z p * zetaInv2 p := by
      congr 1 with p; ring
    rw [hcomm, hsplit_lhs]
    have hp2_fac : primePairEulerFactor z p2 * zetaInv2 p2 = (2 : ℂ) * (2 : ℂ) ^ (-z) := by
      simpa [zetaInv2, show ¬ 2 < (p2 : ℕ) by decide] using
        primePairEulerFactor_eq_twinPrime_mul hz_pos p2
    rw [hp2_fac, htail_eq, htprod_CE, h2pow]
    ring
  rw [(singularSeriesDirichlet_eq_cont hz).2, singularSeriesDirichletCont_def, mul_assoc, hprod_id]
  change riemannZeta z * ((2 : ℂ) ^ (1 - z) * (twinPrimeConst : ℂ) * ∏' p, E_odd p) = _
  ring

/-- Functional-equation relation `(5.3)`: for `Re z > 0` and `z ≠ 1`,
`C(z) = χ(1 - z) D_𝔖(z)`. -/
theorem ratiosConstantFactor_eq_chi_mul_singularSeriesDirichletCont {z : ℂ} (hz_re : 0 < z.re)
    (hz_ne : z ≠ 1) :
    ratiosConstantFactor z =
      zetaFunctionalFactorOneSub z * singularSeriesDirichletCont z := by
  have hz_neg : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [ratiosConstantFactor_def, singularSeriesDirichletCont_def, zetaFunctionalFactorOneSub_def,
    riemannZeta_one_sub hz_neg hz_ne]
  ring

/-- The meromorphic continuation `singularSeriesDirichletCont` is analytic on
`{z : ℂ | 0 < z.re ∧ z ≠ 1}` (`Lemma \ref{lem:singular-Dirichlet}`). -/
theorem analyticOnNhd_singularSeriesDirichletCont :
    AnalyticOnNhd ℂ singularSeriesDirichletCont {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
  intro z hz
  have hz_re : 0 < z.re := hz.1
  have hz_ne : z ≠ 1 := hz.2
  have hz1_ne : 1 + z ≠ 1 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, one_re] at this
    linarith
  have hζ₁ : AnalyticAt ℂ riemannZeta z :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_ne) z hz_ne
  have hζ₂ : AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta (1 + w)) z :=
    ((differentiableOn_riemannZeta.analyticOnNhd isOpen_ne) (1 + z) hz1_ne).comp_of_eq
      (analyticAt_const.add analyticAt_id) rfl
  have hA : AnalyticAt ℂ primePairEulerProduct z := by
    have hopen : IsOpen {w : ℂ | (1 / 16 : ℝ) < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    by_cases h16 : (1 / 16 : ℝ) < z.re
    · exact (differentiableOn_primePairEulerProduct_halfplane.analyticOnNhd hopen) z h16
    · let δ : ℝ := z.re / 2
      have hδ_pos : 0 < δ := half_pos hz_re
      have hopenδ : IsOpen {w : ℂ | δ < w.re} := isOpen_lt continuous_const Complex.continuous_re
      let f : Nat.Primes → ℂ → ℂ := fun p w ↦
        -((((p : ℕ) : ℂ) ^ (-w) - 1) ^ 2 / (((p : ℕ) : ℂ) - 1) ^ 2)
      let σ : ℝ := 1 + min δ 1
      have hσ1 : 1 < σ := by dsimp only [σ]; linarith [lt_min hδ_pos zero_lt_one]
      let m : Nat.Primes → ℝ := fun p ↦ 16 * ((p : ℕ) : ℝ) ^ (-σ)
      have hm_sum : Summable m :=
        ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).comp_injective
          Subtype.val_injective).mul_left 16
      have hM : Summable (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, m p) :=
        summable_finsetProd_of_summable_norm
          (hm_sum.congr fun p ↦ (Real.norm_of_nonneg (by dsimp [m]; positivity)).symm)
      let F : Finset Nat.Primes → ℂ → ℂ := fun S w ↦ ∏ p ∈ S, f p w
      have hF_diff : ∀ S : Finset Nat.Primes, DifferentiableOn ℂ (F S) {w : ℂ | δ < w.re} := by
        intro S
        have hd : Differentiable ℂ (F S) := by
          dsimp only [F]
          induction S using Finset.induction_on with
          | empty => simp [differentiable_const]
          | @insert p s hp ih =>
              simp only [Finset.prod_insert hp]
              have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
              exact (((((Differentiable.const_cpow differentiable_id.neg (Or.inl hp0)).sub_const
                1).pow 2).div_const ((((p : ℕ) : ℂ) - 1) ^ 2))).neg.mul ih
        exact hd.differentiableOn
      have hf_bd : ∀ p : Nat.Primes, ∀ w ∈ {w : ℂ | δ < w.re}, ‖f p w‖ ≤ m p := by
        intro p w hw
        have hw_gt : δ < w.re := Set.mem_ofPred_eq.mp hw
        dsimp only [f, m]
        rw [norm_neg, norm_div]
        have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
        have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
        have hpz : ‖((p : ℕ) : ℂ) ^ (-w)‖ ≤ 1 := by
          rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
            Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hnum : ‖(((p : ℕ) : ℂ) ^ (-w) - 1) ^ 2‖ ≤ 4 := by
          rw [norm_pow]
          have htri : ‖((p : ℕ) : ℂ) ^ (-w) - 1‖ ≤ 2 := by
            have := norm_sub_le (((p : ℕ) : ℂ) ^ (-w)) 1
            simp only [norm_one] at this; linarith
          nlinarith [norm_nonneg (((p : ℕ) : ℂ) ^ (-w) - 1)]
        have hden : (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) ≤ ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
          rw [norm_pow, show (((p : ℕ) : ℂ) - 1) = ((((p : ℕ) : ℝ) - 1 : ℝ) : ℂ) by
              push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.rpow_two]
          nlinarith
        have hden_pos : 0 < ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
          have : (0 : ℝ) < (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
          linarith
        rw [div_le_iff₀ hden_pos]
        have hp_rpow1 : ((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ σ = 1 := by
          rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
        have hp_rpow2 : ((p : ℕ) : ℝ) ^ σ ≤ ((p : ℕ) : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by dsimp only [σ]; linarith [min_le_right δ 1])
        calc ‖(((p : ℕ) : ℂ) ^ (-w) - 1) ^ 2‖ ≤ 4 := hnum
          _ = 4 * (((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ σ) := by rw [hp_rpow1, mul_one]
          _ = (16 * ((p : ℕ) : ℝ) ^ (-σ)) * ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ σ) := by ring
          _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-σ)) * ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ)) := by gcongr
          _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-σ)) * ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by gcongr
      have hF_bd : ∀ S w, w ∈ {w : ℂ | δ < w.re} → ‖F S w‖ ≤ ∏ p ∈ S, m p := by
        intro S w hw
        refine (Finset.norm_prod_le _ _).trans ?_
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.prod_insert hp]
            exact mul_le_mul (hf_bd p w hw) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              ((norm_nonneg _).trans (hf_bd p w hw))
      have hP_eq : ∀ w ∈ {w : ℂ | δ < w.re}, primePairEulerProduct w = ∑' S, F S w := by
        intro w hw
        rw [primePairEulerProduct_def]
        have heq : (fun p : Nat.Primes ↦ primePairEulerFactor w p) = fun p ↦ 1 + f p w := by
          ext p; rw [primePairEulerFactor_def]; dsimp only [f]; ring
        rw [heq]
        exact tprod_one_add (hM.of_norm_bounded fun S ↦ hF_bd S w hw)
      have hdiff_δ : DifferentiableOn ℂ primePairEulerProduct {w : ℂ | δ < w.re} :=
        (Complex.differentiableOn_tsum_of_summable_norm hM hF_diff hopenδ hF_bd).congr hP_eq
      exact (hdiff_δ.analyticOnNhd hopenδ) z (by change δ < z.re; dsimp [δ]; linarith)
  exact (hζ₁.mul hζ₂).mul hA

/-- The meromorphic continuation `singularSeriesDirichletCont` has a simple pole of residue `1`
at `z = 1` (`Lemma \ref{lem:singular-Dirichlet}`). -/
theorem singularSeriesDirichletCont_residue_one :
    MeromorphicAt singularSeriesDirichletCont 1 ∧
    meromorphicOrderAt singularSeriesDirichletCont 1 = (-1 : ℤ) ∧
    TauCeti.Contour.residue singularSeriesDirichletCont 1 = 1 := by
  have hA_an : AnalyticAt ℂ primePairEulerProduct 1 := by
    have hopen : IsOpen {z : ℂ | (1 / 16 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact (differentiableOn_primePairEulerProduct_halfplane.analyticOnNhd hopen) 1
      (by change (1 / 16 : ℝ) < (1 : ℂ).re; norm_num)
  have hzeta2_an : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (1 + z)) 1 := by
    have h12 : (1 + (1 : ℂ)) ≠ 1 := by
      intro h0
      have hre := congrArg Complex.re h0
      norm_num at hre
    exact (differentiableOn_riemannZeta.analyticOnNhd isOpen_ne _ h12).comp_of_eq
      (analyticAt_const.add analyticAt_id) rfl
  have hnum_an : AnalyticAt ℂ
      (fun z : ℂ ↦ riemannZeta₁ z * riemannZeta (1 + z) * primePairEulerProduct z) 1 :=
    ((RiemannZeta.analyticAt_riemannZeta₁ 1).mul hzeta2_an).mul hA_an
  have hmero : MeromorphicAt singularSeriesDirichletCont 1 := by
    refine (((analyticAt_id.sub (analyticAt_const (v := (1 : ℂ)))).meromorphicAt.inv).mul
      hnum_an.meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    dsimp only [singularSeriesDirichletCont, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, id_eq]
    rw [riemannZeta_eq_inv_sub_mul hz]
    ring
  have hA1_eq : riemannZeta 2 * primePairEulerProduct 1 = 1 := by
    have h2re : (1 : ℝ) < (2 : ℂ).re := by norm_num
    have hzeta2 := (riemannZeta_eulerProduct_hasProd h2re).tprod_eq
    have hmultZ : Multipliable (fun p : Nat.Primes ↦ (1 - ((p : ℕ) : ℂ) ^ (-2 : ℂ))⁻¹) :=
      (riemannZeta_eulerProduct_hasProd h2re).multipliable
    have hmultA := primePairEulerProduct_multipliable_of_re_pos (z := 1) (by norm_num)
    rw [← hzeta2, primePairEulerProduct_def, ← hmultZ.tprod_mul hmultA]
    have hfac : ∀ p : Nat.Primes,
        (1 - ((p : ℕ) : ℂ) ^ (-2 : ℂ))⁻¹ * primePairEulerFactor 1 p = 1 := by
      intro p
      rw [primePairEulerFactor_def]
      have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      have hp1_ne : ((p : ℕ) : ℂ) - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [sub_re, natCast_re, one_re, Complex.zero_re] at hre
        linarith
      have hp_cpow1 : ((p : ℕ) : ℂ) ^ (-1 : ℂ) = ((p : ℕ) : ℂ)⁻¹ := Complex.cpow_neg_one _
      have hp_cpow2 : ((p : ℕ) : ℂ) ^ (-2 : ℂ) = (((p : ℕ) : ℂ) ^ 2)⁻¹ := by
        rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
      have h1mz_ne : 1 - ((p : ℕ) : ℂ) ^ (-2 : ℂ) ≠ 0 := by
        intro h0
        have hnorm : ‖((p : ℕ) : ℂ) ^ (-2 : ℂ)‖ = 1 := by
          rw [show ((p : ℕ) : ℂ) ^ (-2 : ℂ) = 1 from (sub_eq_zero.mp h0).symm, norm_one]
        rw [hp_cpow2, norm_inv, norm_pow, Complex.norm_natCast] at hnorm
        have hlt : (((p : ℕ) : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
        linarith
      have hp2_ne1 : ((p : ℕ) : ℂ) ^ 2 - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [sub_re, sq, mul_re, natCast_re, natCast_im, mul_zero, sub_zero, one_re,
          Complex.zero_re] at hre
        nlinarith
      rw [hp_cpow1, hp_cpow2]
      field_simp [hp_ne, hp1_ne, h1mz_ne, hp2_ne1]
      ring
    simp_rw [hfac, tprod_one]
  have hlim : riemannZeta₁ 1 * riemannZeta (1 + 1) * primePairEulerProduct 1 = 1 := by
    rw [_root_.riemannZeta₁_one, one_mul, show (1 + 1 : ℂ) = 2 by norm_num, hA1_eq]
  have hord : meromorphicOrderAt singularSeriesDirichletCont 1 = (-1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hmero]
    refine ⟨fun z : ℂ ↦ riemannZeta₁ z * riemannZeta (1 + z) * primePairEulerProduct z,
      hnum_an, by dsimp only; rw [hlim]; exact one_ne_zero, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    dsimp only [singularSeriesDirichletCont]
    rw [riemannZeta_eq_inv_sub_mul hz, zpow_neg_one, smul_eq_mul]
    ring
  have htend : Tendsto (fun z : ℂ ↦ (z - 1) * singularSeriesDirichletCont z) (𝓝[≠] 1) (𝓝 1) := by
    have ht1 : Tendsto (fun z : ℂ ↦ riemannZeta₁ z * riemannZeta (1 + z) * primePairEulerProduct z)
        (𝓝[≠] 1) (𝓝 (riemannZeta₁ 1 * riemannZeta (1 + 1) * primePairEulerProduct 1)) :=
      hnum_an.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    rw [hlim] at ht1
    refine ht1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    dsimp only [singularSeriesDirichletCont]
    rw [riemannZeta_eq_inv_sub_mul hz]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hsub]
  exact ⟨hmero, hord, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

end Papers.arxiv_2610_32672
