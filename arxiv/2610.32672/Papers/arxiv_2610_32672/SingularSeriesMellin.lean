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

public import Papers.arxiv_2610_32672.FourierMellinInversion

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Singular-Series Mellin Evaluation (`§5`, `Proposition \ref{prop:Q-evaluation}`, `(5.6)`--`(5.7)`)

Formalization of `Proposition \ref{prop:Q-evaluation}` (equations `(5.6)`--`(5.7)`) in Section 5
(`\label{sec:singular}`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of
fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`).

## Main definitions and theorems

- `Papers.«arxiv-2610.32672».shiftWeightedIntegral`: the shifted integral
  `K_{W, a} = ∫_0^∞ W(u)^2 a(u) / u du` in `(5.6)`.
- `Papers.«arxiv-2610.32672».isSmoothCompactWeight_sq`: closure of `C_c^∞((1, κ_h))` under
  squaring.
- `Papers.«arxiv-2610.32672».contourRemainder_weighted_mean_sq_evaluated`: `Proposition`
  `\ref{prop:Q-evaluation}` evaluating the `(2 η)`-contour main term in `(4.10)` as
  `± T 𝔖(h) K_{W, a}` via contour shifting to `Re z = 3/2`, Dirichlet series expansion,
  Mellin inversion, and Fourier gap separation.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 5
  (`\label{sec:singular}`, `(5.6)`--`(5.7)`, `Proposition \ref{prop:Q-evaluation}`).

## Formalization notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

namespace Papers.arxiv_2610_32672

/-! ### Shifted Integral `K_{W, a}` and Smooth Square Closure -/

/-- The shifted Mellin--Fourier integral `K_{W, a} = ∫_0^∞ W(u)^2 a(u) / u du` (`§5`, `(5.6)`). -/
@[expose] noncomputable def shiftWeightedIntegral (h : ℕ) (W : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 * shiftWeightA h u / u

/-- Definitional unfolding of `shiftWeightedIntegral`. -/
theorem shiftWeightedIntegral_def (h : ℕ) (W : ℝ → ℝ) :
    shiftWeightedIntegral h W =
      ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 * shiftWeightA h u / u := rfl

/-- If `W ∈ C_c^∞((1, κ_h))`, then `W^2 ∈ C_c^∞((1, κ_h))`. -/
theorem isSmoothCompactWeight_sq {h : ℕ} {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) :
    IsSmoothCompactWeight h (fun u ↦ W u ^ 2) := by
  rw [isSmoothCompactWeight_iff] at hW ⊢
  have hmul : (fun u : ℝ ↦ W u ^ 2) = fun u ↦ W u * W u := by ext u; ring
  refine ⟨hW.1.pow 2, ?_, ?_⟩
  · rw [hmul]; exact hW.2.1.mul_left
  · rw [hmul]; exact (tsupport_mul_subset_left (f := W) (g := W)).trans hW.2.2

/-! ### Uniform Bounds on `primePairEulerProduct` and `singularSeries` -/

private lemma exists_norm_primePairEulerProduct_le :
    ∃ C_A > 0, ∀ z : ℂ, (1 / 16 : ℝ) < z.re → ‖primePairEulerProduct z‖ ≤ C_A := by
  let f : Nat.Primes → ℂ → ℂ := fun p z ↦
    -((((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2 / (((p : ℕ) : ℂ) - 1) ^ 2)
  let m : Nat.Primes → ℝ := fun p ↦ 16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))
  have hm_sum : Summable m :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(17 / 16 : ℝ)) < -1)).comp_injective
      Subtype.val_injective).mul_left 16
  have hm_nn : ∀ p, 0 ≤ m p := fun p ↦ by dsimp only [m]; positivity
  have hM : Summable (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, m p) :=
    summable_finsetProd_of_summable_norm
      (hm_sum.congr fun p ↦ (Real.norm_of_nonneg (hm_nn p)).symm)
  let C_A : ℝ := max (∑' S : Finset Nat.Primes, ∏ p ∈ S, m p) 1
  refine ⟨C_A, by positivity, fun z hz ↦ ?_⟩
  let F : Finset Nat.Primes → ℂ → ℂ := fun S w ↦ ∏ p ∈ S, f p w
  have hf_bd : ∀ p : Nat.Primes, ‖f p z‖ ≤ m p := fun p ↦ by
    dsimp only [f, m]
    rw [norm_neg, norm_div]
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
      rw [norm_pow, show (((p : ℕ) : ℂ) - 1) = ((((p : ℕ) : ℝ) - 1 : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.rpow_two]
      nlinarith
    have hden_pos : 0 < ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
      have : (0 : ℝ) < (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
      linarith
    rw [div_le_iff₀ hden_pos]
    have hp_rpow1 : ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) * ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ) = 1 := by
      rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
    have hp_rpow2 : ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc ‖(((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2‖ ≤ 4 := hnum
      _ = 4 * (((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) * ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ)) := by
            rw [hp_rpow1, mul_one]
      _ = (16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) *
            ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ)) := by ring
      _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) *
            ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ)) := by gcongr
      _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) * ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by gcongr
  have hF_bd : ∀ S : Finset Nat.Primes, ‖F S z‖ ≤ ∏ p ∈ S, m p := fun S ↦ by
    refine (Finset.norm_prod_le _ _).trans ?_
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        exact mul_le_mul (hf_bd p) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          ((norm_nonneg _).trans (hf_bd p))
  have hP_eq : primePairEulerProduct z = ∑' S : Finset Nat.Primes, F S z := by
    rw [primePairEulerProduct_def]
    have heq : (fun p : Nat.Primes ↦ primePairEulerFactor z p) = fun p ↦ 1 + f p z := by
      ext p; rw [primePairEulerFactor_def]; dsimp only [f]; ring
    rw [heq]
    exact tprod_one_add (hM.of_norm_bounded hF_bd)
  have hsumm_norm : Summable (fun S : Finset Nat.Primes ↦ ‖F S z‖) :=
    hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_bd
  rw [hP_eq]
  exact ((norm_tsum_le_tsum_norm hsumm_norm).trans
    (hsumm_norm.tsum_le_tsum hF_bd hM)).trans (le_max_left _ _)

private lemma abs_singularSeries_le_rpow_quarter :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ k : ℕ, 1 ≤ k → |singularSeries k| ≤ C_s * (k : ℝ) ^ (1 / 4 : ℝ) := by
  let P₁₆ : ℝ := ∏ p ∈ Finset.Icc (3 : ℕ) 16, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hP₁₆_pos : 0 < P₁₆ := Finset.prod_pos fun p hp ↦ by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    exact div_pos (by linarith) (by linarith)
  refine ⟨(|2 * twinPrimeConst| + 1) * P₁₆, by positivity, fun k hk ↦ ?_⟩
  rw [singularSeries_def]
  split_ifs with hke
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let S := k.primeFactors.filter (2 < ·)
    have hfac_ge_one :
        ∀ p ∈ Finset.Icc (3 : ℕ) 16, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      rw [le_div_iff₀ (by linarith)]; linarith
    have hS₁ : ∏ p ∈ S.filter (· ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ P₁₆ := by
      have hsub : S.filter (· ≤ 16) ⊆ Finset.Icc (3 : ℕ) 16 := fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.2, hp.2⟩
      have hrem_gen : ∀ U : Finset ℕ, (∀ p ∈ U, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2)) →
          (1 : ℝ) ≤ ∏ p ∈ U, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        intro U hU
        induction U using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
            rw [Finset.prod_insert hp]
            exact one_le_mul_of_one_le_of_one_le (hU p (Finset.mem_insert_self p s))
              (ih fun q hq ↦ hU q (Finset.mem_insert_of_mem hq))
      have hrem : (1 : ℝ) ≤ ∏ p ∈ Finset.Icc (3 : ℕ) 16 \ S.filter (· ≤ 16),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        hrem_gen _ fun p hp ↦ hfac_ge_one p (Finset.sdiff_subset hp)
      have hhead : 0 ≤ ∏ p ∈ S.filter (· ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        Finset.prod_nonneg fun p hp ↦ by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact div_nonneg (by linarith) (by linarith)
      calc ∏ p ∈ S.filter (· ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2)
          ≤ (∏ p ∈ Finset.Icc (3 : ℕ) 16 \ S.filter (· ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ S.filter (· ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
            le_mul_of_one_le_left hhead hrem
        _ = P₁₆ := Finset.prod_sdiff hsub
    have hS₂ : ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
        (k : ℝ) ^ (1 / 4 : ℝ) := by
      have hle_rpow :
          ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ 16), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
            ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ 16), (p : ℝ) ^ (1 / 4 : ℝ) := by
        have hpt : ∀ p ∈ S.filter (fun p ↦ ¬ p ≤ 16),
            0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) ∧
              ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
          intro p hp
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hp16 : (16 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 16 ≤ p)
          have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have h2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
            have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]
              norm_num
            exact h16 ▸ Real.rpow_le_rpow (by norm_num) hp16 (by norm_num)
          exact ⟨div_nonneg (by linarith) (by linarith), h1.trans h2⟩
        have hprod_gen : ∀ U : Finset ℕ,
            (∀ p ∈ U, 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) ∧
              ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (p : ℝ) ^ (1 / 4 : ℝ)) →
            ∏ p ∈ U, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ ∏ p ∈ U, (p : ℝ) ^ (1 / 4 : ℝ) := by
          intro U hU
          induction U using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
              rw [Finset.prod_insert hp, Finset.prod_insert hp]
              have hcur := hU p (Finset.mem_insert_self p s)
              have hrest := ih fun q hq ↦ hU q (Finset.mem_insert_of_mem hq)
              exact mul_le_mul hcur.2 hrest
                (Finset.prod_nonneg fun q hq ↦ (hU q (Finset.mem_insert_of_mem hq)).1)
                (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact hprod_gen _ hpt
      have hprod_rpow :
          ∀ T : Finset ℕ, ∏ p ∈ T, (p : ℝ) ^ (1 / 4 : ℝ) = (∏ p ∈ T, (p : ℝ)) ^ (1 / 4 : ℝ) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.prod_insert hp, ih,
              Real.mul_rpow (Nat.cast_nonneg p) (Finset.prod_nonneg fun q _ ↦ Nat.cast_nonneg q)]
      have hdvd : ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ 16), p ∣ k :=
        (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp ↦ (Finset.mem_filter.mp
          (Finset.mem_filter.mp hp).1).1)).trans (Nat.prod_primeFactors_dvd k)
      have hnat_le : (∏ p ∈ S.filter (fun p ↦ ¬ p ≤ 16), (p : ℝ)) ≤ (k : ℝ) := by
        have hnat : ∏ p ∈ S.filter (fun p ↦ ¬ p ≤ 16), p ≤ k := Nat.le_of_dvd hk hdvd
        simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr hnat)
      rw [hprod_rpow] at hle_rpow
      exact hle_rpow.trans (Real.rpow_le_rpow
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hnat_le (by norm_num))
    have hprod_le : ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ P₁₆ * (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ 16)]
      exact mul_le_mul hS₁ hS₂ (Finset.prod_nonneg fun p hp ↦ by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact div_nonneg (by linarith) (by linarith)) hP₁₆_pos.le
    have hS_nn : 0 ≤ ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      Finset.prod_nonneg fun p hp ↦ by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        exact div_nonneg (by linarith) (by linarith)
    rw [abs_mul, abs_of_nonneg hS_nn]
    calc |2 * twinPrimeConst| * ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ (|2 * twinPrimeConst| + 1) * (P₁₆ * (k : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (by linarith) hprod_le hS_nn (by positivity)
      _ = ((|2 * twinPrimeConst| + 1) * P₁₆) * (k : ℝ) ^ (1 / 4 : ℝ) := by ring
  · rw [abs_zero]; positivity

private lemma fourier_timeWeight_compact_props {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
    Continuous φ ∧ (∃ M_φ > 0, ∀ v : ℝ, ‖φ v‖ ≤ M_φ) ∧
      (∀ v : ℝ, (h : ℝ) + 1 / 2 < |v| → φ v = 0) := by
  intro φ
  have hcont_H : Continuous fun v : ℝ ↦ (fourierKernelH v : ℂ) :=
    Complex.continuous_ofReal.comp fourierKernelH_contDiff.continuous
  have hcont : Continuous φ := by
    rcases hg with rfl | rfl
    · have hfn : φ = fun v ↦ (fourierKernelH v : ℂ) +
          (1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) +
          (1 / 2 : ℂ) * (fourierKernelH (v + (h : ℝ)) : ℂ) := by
        ext v; exact fourierTransform_timeWeightPlus h v
      rw [hfn]
      exact (hcont_H.add (continuous_const.mul (hcont_H.comp (continuous_id.sub continuous_const)))
        ).add (continuous_const.mul (hcont_H.comp (continuous_id.add continuous_const)))
    · have hfn : φ = fun v ↦ (fourierKernelH v : ℂ) -
          (1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) -
          (1 / 2 : ℂ) * (fourierKernelH (v + (h : ℝ)) : ℂ) := by
        ext v; exact fourierTransform_timeWeightMinus h v
      rw [hfn]
      exact (hcont_H.sub (continuous_const.mul (hcont_H.comp (continuous_id.sub continuous_const)))
        ).sub (continuous_const.mul (hcont_H.comp (continuous_id.add continuous_const)))
  have hsupp : ∀ v : ℝ, (h : ℝ) + 1 / 2 < |v| → φ v = 0 := fun v hv ↦ by
    have hv1 : 1 / 4 < |v| := by linarith [Nat.cast_nonneg (α := ℝ) h]
    have hv2 : 1 / 4 < |v - (h : ℝ)| := by
      have htri : |v| ≤ |v - (h : ℝ)| + |(h : ℝ)| := by
        simpa [sub_add_cancel] using abs_add_le (v - (h : ℝ)) (h : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)] at htri; linarith
    have hv3 : 1 / 4 < |v + (h : ℝ)| := by
      have htri : |v| ≤ |v + (h : ℝ)| + |-(h : ℝ)| := by
        simpa using abs_add_le (v + (h : ℝ)) (-(h : ℝ))
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)] at htri; linarith
    have hft := fourierTransform_timeWeight_eq_zero_of_not_mem_support hv1 hv2 hv3
    rcases hg with rfl | rfl <;> [exact hft.1; exact hft.2]
  let R : ℝ := (h : ℝ) + 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨hcont, ⟨max M₀ 1, by positivity, fun v ↦ ?_⟩, hsupp⟩
  by_cases hv : |v| ≤ R
  · exact (hM₀ v (abs_le.mp hv)).trans (le_max_left M₀ 1)
  · push Not at hv
    rw [hsupp v (by dsimp only [R] at hv; linarith), norm_zero]
    positivity

/-! ### Vertical Strip Bound and Cauchy Contour Shift -/

private noncomputable def shiftedSingularIntegrand (W : ℝ → ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) z *
    Function.update (fun w ↦ singularSeriesDirichletCont w * fourierMellinPhi g w) 1
      (deriv (fourierMellinPhi g) 1) z

private lemma strip_integrand_bound {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    DifferentiableOn ℂ (shiftedSingularIntegrand W g) {z : ℂ | 0 < z.re} ∧
    ∃ C_strip > 0, ∀ x y : ℝ, (1 / 8 : ℝ) ≤ x → x ≤ 3 / 2 →
      ‖shiftedSingularIntegrand W g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C_strip * (1 + y ^ 2)⁻¹ := by
  let W₂ : ℝ → ℝ := fun v ↦ W v ^ 2
  have hW₂ : IsSmoothCompactWeight h W₂ := isSmoothCompactWeight_sq hW
  have hM_diff : Differentiable ℂ (mellinTransform (fun v ↦ (W₂ v : ℂ))) :=
    mellinTransform_smoothCompact_differentiable hh hW₂
  have hF_an := analyticOnNhd_singularSeriesDirichletCont_mul_fourierMellinPhi hh hg
  have hI_diff : DifferentiableOn ℂ (shiftedSingularIntegrand W g) {z : ℂ | 0 < z.re} :=
    hM_diff.differentiableOn.mul hF_an.differentiableOn
  obtain ⟨C_A, hC_A, hA_bd⟩ := exists_norm_primePairEulerProduct_le
  obtain ⟨C_W, hC_W, hW_bd⟩ :=
    mellinTransform_smoothCompact_rpow_decay hh hW₂ (1 / 8) (3 / 2) 4
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ :=
    fourierMellinPhi_rpow_decay hh hg (a := 1 / 8) (b := 3 / 2) (by norm_num) 4
  have hK_sub : Set.Icc (1 / 8 : ℝ) (3 / 2) ×ℂ Set.Icc (-2 : ℝ) 2 ⊆ {z : ℂ | 0 < z.re} :=
    fun z hz ↦ by change 0 < z.re; linarith [hz.1.1]
  have hK_comp : IsCompact (Set.Icc (1 / 8 : ℝ) (3 / 2) ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
    (hI_diff.continuousOn.mono hK_sub)
  let C_strip : ℝ := max (640000 * C_A * C_W * C_Φ) (5 * M₀) + 1
  refine ⟨hI_diff, C_strip, by positivity, fun x y hx1 hx2 ↦ ?_⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  by_cases hy : 2 ≤ |y|
  · have hzne : z ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.im h1
      rw [hz_im, Complex.one_im] at this
      rw [this, abs_zero] at hy; linarith
    have hz_id : shiftedSingularIntegrand W g z =
        mellinTransform (fun v ↦ (W₂ v : ℂ)) z *
          (riemannZeta z * riemannZeta (1 + z) * primePairEulerProduct z *
            fourierMellinPhi g z) := by
      dsimp only [shiftedSingularIntegrand, W₂]
      rw [Function.update_of_ne hzne, singularSeriesDirichletCont_def]
    rw [hz_id, norm_mul, norm_mul, norm_mul, norm_mul]
    have hζ₁ : ‖riemannZeta z‖ ≤ 200 * (|y| + 2) ^ 2 := by
      simpa [hz_im] using ExplicitPrimeAbundancy.norm_riemannZeta_le_of_neg_half_le_re
        (s := z) (by linarith) (by simpa [hz_im] using hy)
    have hζ₂ : ‖riemannZeta (1 + z)‖ ≤ 200 * (|y| + 2) ^ 2 := by
      have hre1 : -(1 / 2 : ℝ) ≤ (1 + z).re := by
        simp only [z, add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        linarith
      have him1 : 2 ≤ |(1 + z).im| := by
        simp only [z, add_im, one_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          add_zero, zero_add]
        exact hy
      have him2 : (1 + z).im = y := by
        simp only [z, add_im, one_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          add_zero, zero_add]
      have h := ExplicitPrimeAbundancy.norm_riemannZeta_le_of_neg_half_le_re hre1 him1
      rwa [him2] at h
    have hA_z : ‖primePairEulerProduct z‖ ≤ C_A := hA_bd z (by linarith)
    have hW_z : ‖mellinTransform (fun v ↦ (W₂ v : ℂ)) z‖ ≤ C_W * (1 + |y|) ^ (-4 : ℝ) := by
      simpa [hz_im] using hW_bd z (by linarith) (by linarith)
    have hΦ_z : ‖fourierMellinPhi g z‖ ≤ C_Φ * (1 + |y|) ^ (-4 : ℝ) := by
      simpa [hz_im] using hΦ_bd z (by linarith) (by linarith)
    have hy2 : |y| + 2 ≤ 2 * (1 + |y|) := by linarith [abs_nonneg y]
    have hζ_prod : ‖riemannZeta z‖ * ‖riemannZeta (1 + z)‖ ≤ 640000 * (1 + |y|) ^ (4 : ℝ) := by
      have h1 : (|y| + 2) ^ 2 ≤ 4 * (1 + |y|) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hy2 2; linarith
      have hsq4 : (1 + |y|) ^ 2 * (1 + |y|) ^ 2 = (1 + |y|) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      calc ‖riemannZeta z‖ * ‖riemannZeta (1 + z)‖
          ≤ (200 * (|y| + 2) ^ 2) * (200 * (|y| + 2) ^ 2) := by gcongr
        _ ≤ (200 * (4 * (1 + |y|) ^ 2)) * (200 * (4 * (1 + |y|) ^ 2)) := by gcongr
        _ = 640000 * ((1 + |y|) ^ 2 * (1 + |y|) ^ 2) := by ring
        _ = 640000 * (1 + |y|) ^ (4 : ℝ) := by rw [hsq4]
    have hy1_pos : 0 < 1 + |y| := by linarith [abs_nonneg y]
    have hpow_simp : (1 + |y|) ^ (4 : ℝ) * (1 + |y|) ^ (-4 : ℝ) * (1 + |y|) ^ (-4 : ℝ) =
        (1 + |y|) ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hy1_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hinv_le : (1 + |y|) ^ (-4 : ℝ) ≤ (1 + y ^ 2)⁻¹ := by
      have hle2 : (1 + |y|) ^ (-4 : ℝ) ≤ (1 + |y|) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num)
      refine hle2.trans ?_
      rw [Real.rpow_neg hy1_pos.le, Real.rpow_two]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [abs_nonneg y, sq_abs y]
    calc ‖mellinTransform (fun v ↦ (W₂ v : ℂ)) z‖ *
          (‖riemannZeta z‖ * ‖riemannZeta (1 + z)‖ * ‖primePairEulerProduct z‖ *
            ‖fourierMellinPhi g z‖)
        ≤ (C_W * (1 + |y|) ^ (-4 : ℝ)) *
            (640000 * (1 + |y|) ^ (4 : ℝ) * C_A * (C_Φ * (1 + |y|) ^ (-4 : ℝ))) := by gcongr
      _ = 640000 * C_A * C_W * C_Φ *
            ((1 + |y|) ^ (4 : ℝ) * (1 + |y|) ^ (-4 : ℝ) * (1 + |y|) ^ (-4 : ℝ)) := by ring
      _ = 640000 * C_A * C_W * C_Φ * (1 + |y|) ^ (-4 : ℝ) := by rw [hpow_simp]
      _ ≤ 640000 * C_A * C_W * C_Φ * (1 + y ^ 2)⁻¹ := by gcongr
      _ ≤ C_strip * (1 + y ^ 2)⁻¹ := by
          gcongr; dsimp only [C_strip]; linarith [le_max_left (640000 * C_A * C_W * C_Φ) (5 * M₀)]
  · push Not at hy
    have hz_mem : z ∈ Set.Icc (1 / 8 : ℝ) (3 / 2) ×ℂ Set.Icc (-2 : ℝ) 2 :=
      ⟨⟨by rw [hz_re]; exact hx1, by rw [hz_re]; exact hx2⟩, abs_le.mp (by rw [hz_im]; exact hy.le)⟩
    have h1 : ‖shiftedSingularIntegrand W g z‖ ≤ M₀ := hM₀ z hz_mem
    have hy_sq : 1 + y ^ 2 ≤ 5 := by
      have habs : -2 ≤ y ∧ y ≤ 2 := abs_le.mp hy.le
      nlinarith
    have hinv : (1 : ℝ) / 5 ≤ (1 + y ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) hy_sq
    have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans h1
    calc ‖shiftedSingularIntegrand W g z‖ ≤ M₀ := h1
      _ = (5 * M₀) * (1 / 5) := by ring
      _ ≤ (5 * M₀) * (1 + y ^ 2)⁻¹ := by gcongr
      _ ≤ C_strip * (1 + y ^ 2)⁻¹ := by
          gcongr; dsimp only [C_strip]; linarith [le_max_right (640000 * C_A * C_W * C_Φ) (5 * M₀)]

private lemma contour_shift_halfplane {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    ∫ u : ℝ, shiftedSingularIntegrand W g ((2 * eta : ℝ) + (u : ℂ) * Complex.I) =
      ∫ u : ℝ, shiftedSingularIntegrand W g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) := by
  let I_fn : ℂ → ℂ := shiftedSingularIntegrand W g
  obtain ⟨hI_diff, C_strip, hC_strip, hbd⟩ := strip_integrand_bound hh hW hg
  have hline_int : ∀ x : ℝ, (1 / 8 : ℝ) ≤ x → x ≤ 3 / 2 →
      Integrable (fun u : ℝ ↦ I_fn ((x : ℂ) + (u : ℂ) * Complex.I)) := fun x hx1 hx2 ↦ by
    have hcont : Continuous (fun u : ℝ ↦ I_fn ((x : ℂ) + (u : ℂ) * Complex.I)) :=
      hI_diff.continuousOn.comp_continuous (by fun_prop) fun u ↦ by
        change 0 < ((x : ℂ) + (u : ℂ) * Complex.I).re; simp; linarith
    refine (integrable_inv_one_add_sq.const_mul C_strip).mono hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbd x u hx1 hx2
  have hcauchy : ∀ Y : ℝ, 0 < Y →
      (∫ y in (-Y)..Y, I_fn ((3 / 2 : ℝ) + (y : ℂ) * Complex.I)) -
        (∫ y in (-Y)..Y, I_fn ((1 / 8 : ℝ) + (y : ℂ) * Complex.I)) =
      Complex.I * ((∫ x in (1 / 8 : ℝ)..(3 / 2 : ℝ), I_fn ((x : ℂ) + (-Y : ℝ) * Complex.I)) -
        (∫ x in (1 / 8 : ℝ)..(3 / 2 : ℝ), I_fn ((x : ℂ) + (Y : ℝ) * Complex.I))) := by
    intro Y hY
    let z₀ : ℂ := ((1 / 8 : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I
    let w₀ : ℂ := ((3 / 2 : ℝ) : ℂ) + ((Y : ℝ) : ℂ) * Complex.I
    have hrect : [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]] ⊆ {s : ℂ | 0 < s.re} := by
      intro s hs
      have hre := hs.1
      rw [show z₀.re = 1 / 8 by simp [z₀], show w₀.re = 3 / 2 by simp [w₀],
        Set.uIcc_of_le (by norm_num)] at hre
      change 0 < s.re; linarith [hre.1]
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn I_fn z₀ w₀
      (hI_diff.mono hrect)
    simp only [smul_eq_mul, z₀, w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add] at h0
    norm_num at h0
    have hneg : (∫ x in (1 / 8 : ℝ)..(3 / 2 : ℝ), I_fn ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)) =
        ∫ x in (1 / 8 : ℝ)..(3 / 2 : ℝ), I_fn ((x : ℂ) + -((Y : ℂ) * Complex.I)) := by
      simp only [Complex.ofReal_neg, neg_mul]
    rw [hneg]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    have hmul := congrArg (fun t : ℂ ↦ (-Complex.I) * t) h0
    simp only [mul_zero] at hmul
    rw [← sub_eq_zero, ← hmul]
    ring_nf
    rw [Complex.I_sq]
    ring_nf
  have hnorm_bot_top : ∀ Y : ℝ, 0 < Y →
      ‖(∫ y in (-Y)..Y, I_fn ((3 / 2 : ℝ) + (y : ℂ) * Complex.I)) -
        (∫ y in (-Y)..Y, I_fn ((1 / 8 : ℝ) + (y : ℂ) * Complex.I))‖ ≤
        (2 * (11 / 8) * C_strip) * (1 + Y ^ 2)⁻¹ := fun Y hY ↦ by
    rw [hcauchy Y hY, norm_mul, Complex.norm_I, one_mul]
    have h_hor : ∀ εy : ℝ, |εy| = Y →
        ‖∫ x in (1 / 8 : ℝ)..(3 / 2 : ℝ), I_fn ((x : ℂ) + (εy : ℂ) * Complex.I)‖ ≤
          C_strip * (1 + Y ^ 2)⁻¹ * (11 / 8) := fun εy hεy ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_strip * (1 + Y ^ 2)⁻¹)
        (a := (1 / 8 : ℝ)) (b := (3 / 2 : ℝ)) fun x hx ↦ by
          rw [Set.uIoc_of_le (by norm_num)] at hx
          have hbd_x := hbd x εy hx.1.le hx.2
          have hsq : εy ^ 2 = Y ^ 2 := by rw [← sq_abs εy, hεy]
          exact hsq ▸ hbd_x
      rwa [show |(3 / 2 : ℝ) - 1 / 8| = 11 / 8 by norm_num] at h1
    have h1 := h_hor (-Y) (by rw [abs_neg, abs_of_pos hY])
    have h2 := h_hor Y (abs_of_pos hY)
    exact (norm_sub_le _ _).trans (by linarith)
  have htend0 : Tendsto (fun Y : ℝ ↦
      (∫ y in (-Y)..Y, I_fn ((3 / 2 : ℝ) + (y : ℂ) * Complex.I)) -
        (∫ y in (-Y)..Y, I_fn ((1 / 8 : ℝ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun Y : ℝ ↦ (2 * (11 / 8) * C_strip) * (1 + Y ^ 2)⁻¹)
        atTop (𝓝 ((2 * (11 / 8) * C_strip) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))))
    rw [mul_zero] at hlim_rhs
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact hnorm_bot_top Y hY
  have htend_L : Tendsto (fun Y : ℝ ↦ ∫ y in (-Y)..Y, I_fn ((1 / 8 : ℝ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ u : ℝ, I_fn ((1 / 8 : ℝ) + (u : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral
      (hline_int (1 / 8) le_rfl (by norm_num)) tendsto_neg_atTop_atBot tendsto_id
  have htend_R : Tendsto (fun Y : ℝ ↦ ∫ y in (-Y)..Y, I_fn ((3 / 2 : ℝ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ u : ℝ, I_fn ((3 / 2 : ℝ) + (u : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral
      (hline_int (3 / 2) (by norm_num) le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have heq0 := tendsto_nhds_unique (htend_R.sub htend_L) htend0
  rw [show (2 * eta : ℝ) = 1 / 8 by rw [eta_def]; norm_num]
  exact (sub_eq_zero.mp heq0).symm

/-! ### Dirichlet Expansion, Fubini-Mellin Inversion, and Gap Separation on `Re z = 3/2` -/

private lemma shifted_integral_eq_tsum {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    ∫ u : ℝ, shiftedSingularIntegrand W g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) =
      ∑' k : ℕ, ∫ u : ℝ,
        if 1 ≤ k then
          (singularSeries k : ℂ) * (k : ℂ) ^ (-((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) *
            mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ))
              ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) *
            fourierMellinPhi g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I)
        else 0 := by
  let W₂ : ℝ → ℝ := fun v ↦ W v ^ 2
  have hW₂ : IsSmoothCompactWeight h W₂ := isSmoothCompactWeight_sq hW
  let term : ℕ → ℝ → ℂ := fun k u ↦
    if 1 ≤ k then
      (singularSeries k : ℂ) * (k : ℂ) ^ (-((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) *
        mellinTransform (fun v ↦ (W₂ v : ℂ)) ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) *
        fourierMellinPhi g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I)
    else 0
  have hI_eq : ∀ u : ℝ,
      shiftedSingularIntegrand W g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) =
        ∑' k : ℕ, term k u := by
    intro u
    let z : ℂ := ((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hz_re : (1 : ℝ) < z.re := by simp [z]; norm_num
    have hz_ne : z ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1
      simp only [one_re] at this
      linarith
    obtain ⟨hsumm, hcont⟩ := singularSeriesDirichlet_eq_cont hz_re
    dsimp only [shiftedSingularIntegrand, W₂]
    rw [Function.update_of_ne hz_ne, ← hcont, singularSeriesDirichlet_def]
    have heq : mellinTransform (fun v ↦ (W₂ v : ℂ)) z *
        ((∑' k : ℕ, if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0) *
          fourierMellinPhi g z) =
        (∑' k : ℕ, if 1 ≤ k then (singularSeries k : ℂ) * (k : ℂ) ^ (-z) else 0) *
          (mellinTransform (fun v ↦ (W₂ v : ℂ)) z * fourierMellinPhi g z) := by ring
    rw [heq, ← hsumm.tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [term, z]; split_ifs <;> ring
  simp_rw [hI_eq]
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (term k) volume := fun k ↦ by
    dsimp only [term]
    split_ifs with hk
    · have hc1 : Continuous fun u : ℝ ↦
          (k : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have hc2 : Continuous fun u : ℝ ↦
          mellinTransform (fun v ↦ (W₂ v : ℂ)) (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
        (mellinTransform_smoothCompact_differentiable hh hW₂).continuous.comp (by fun_prop)
      have hc3 : Continuous fun u : ℝ ↦
          fourierMellinPhi g (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
        (fourierMellinPhi_analyticOnNhd hh hg).continuousOn.comp_continuous (by fun_prop) fun u ↦ by
          change 0 < (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I).re; simp
      exact (((continuous_const.mul hc1).mul hc2).mul hc3).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  obtain ⟨C_s, hC_s, hss_bd⟩ := abs_singularSeries_le_rpow_quarter
  obtain ⟨C_W, hC_W, hW_bd⟩ := mellinTransform_smoothCompact_rpow_decay hh hW₂ (3 / 2) (3 / 2) 2
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ :=
    fourierMellinPhi_rpow_decay hh hg (a := 3 / 2) (b := 3 / 2) (by norm_num) 0
  let C_tot : ℝ := C_s * C_W * C_Φ
  let c : ℕ → ℝ := fun k ↦ if 1 ≤ k then C_tot * (k : ℝ) ^ (-(5 / 4 : ℝ)) else 0
  have hbound : ∀ k : ℕ, ∀ u : ℝ, ‖term k u‖ ≤ c k * (1 + u ^ 2)⁻¹ := fun k u ↦ by
    dsimp only [term, c]
    split_ifs with hk
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      let z : ℂ := ((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
      have hpow_k : ‖(k : ℂ) ^ (-z)‖ = (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re]
        simp [z]
      have hW_u : ‖mellinTransform (fun v ↦ (W₂ v : ℂ)) z‖ ≤ C_W * (1 + u ^ 2)⁻¹ := by
        have h1 := hW_bd z (by simp [z]) (by simp [z])
        have him : z.im = u := by simp [z]
        rw [him] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC_W.le)
        have hu1 : 0 < 1 + |u| := by linarith [abs_nonneg u]
        rw [Real.rpow_neg hu1.le, Real.rpow_two]
        exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg u, sq_abs u])
      have hΦ_u : ‖fourierMellinPhi g z‖ ≤ C_Φ := by
        have h1 := hΦ_bd z (by simp [z]) (by simp [z])
        simpa using h1
      have hss_u := hss_bd k hk
      have hrpow_k : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) =
          (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add hk_pos]; congr 1; norm_num
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hpow_k]
      calc |singularSeries k| * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            ‖mellinTransform (fun v ↦ (W₂ v : ℂ)) z‖ * ‖fourierMellinPhi g z‖
          ≤ (C_s * (k : ℝ) ^ (1 / 4 : ℝ)) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
              (C_W * (1 + u ^ 2)⁻¹) * C_Φ := by gcongr
        _ = C_tot * ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) * (1 + u ^ 2)⁻¹ := by
            dsimp only [C_tot]; ring
        _ = C_tot * (k : ℝ) ^ (-(5 / 4 : ℝ)) * (1 + u ^ 2)⁻¹ := by rw [hrpow_k]
    · simp
  have hc_sum : Summable c := by
    have hbase : Summable (fun k : ℕ ↦ C_tot * (k : ℝ) ^ (-(5 / 4 : ℝ))) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left C_tot
    refine hbase.of_nonneg_of_le
      (fun k ↦ by dsimp only [c]; split_ifs <;> positivity)
      (fun k ↦ by dsimp only [c]; split_ifs <;> [exact le_rfl; positivity])
  have hfin : ∑' k : ℕ, ∫⁻ u : ℝ, ‖term k u‖ₑ ≠ ⊤ := by
    let I₀ : ENNReal := ∫⁻ u : ℝ, ‖(1 + u ^ 2)⁻¹‖ₑ
    have hI₀_lt : I₀ < ⊤ := integrable_inv_one_add_sq.hasFiniteIntegral
    have hle_k : ∀ k : ℕ, ∫⁻ u : ℝ, ‖term k u‖ₑ ≤ ENNReal.ofReal (c k) * I₀ := fun k ↦ by
      have hpt : ∀ u : ℝ, ‖term k u‖ₑ ≤ ENNReal.ofReal (c k) * ‖(1 + u ^ 2)⁻¹‖ₑ := fun u ↦ by
        have h1 : ‖term k u‖ ≤ c k * |(1 + u ^ 2)⁻¹| := by
          simpa [abs_of_pos (by positivity : (0 : ℝ) < (1 + u ^ 2)⁻¹)] using hbound k u
        calc ‖term k u‖ₑ = ENNReal.ofReal ‖term k u‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (c k * |(1 + u ^ 2)⁻¹|) := ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal (c k) * ENNReal.ofReal |(1 + u ^ 2)⁻¹| :=
              ENNReal.ofReal_mul (by dsimp [c]; split_ifs <;> positivity)
          _ = ENNReal.ofReal (c k) * ‖(1 + u ^ 2)⁻¹‖ₑ := by rw [Real.eNorm_eq_ofReal_abs]
      refine (lintegral_mono hpt).trans ?_
      have hcont_inv : Continuous fun u : ℝ ↦ (1 + u ^ 2)⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun u ↦ by positivity
      exact (lintegral_const_mul'' (ENNReal.ofReal (c k))
        hcont_inv.measurable.eNorm.aemeasurable).le
    have hsum_le : ∑' k : ℕ, ∫⁻ u : ℝ, ‖term k u‖ₑ ≤
        ENNReal.ofReal (∑' k : ℕ, c k) * I₀ := by
      have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by dsimp [c]; split_ifs <;> positivity
      calc ∑' k : ℕ, ∫⁻ u : ℝ, ‖term k u‖ₑ
          ≤ ∑' k : ℕ, ENNReal.ofReal (c k) * I₀ := tsum_le_tsum hle_k
        _ = (∑' k : ℕ, ENNReal.ofReal (c k)) * I₀ := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (∑' k : ℕ, c k) * I₀ := by
            rw [ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum]
    exact ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₀_lt).ne hsum_le
  exact MeasureTheory.integral_tsum hmeas hfin

private lemma eval_single_k_term {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {k : ℕ} (hk : 1 ≤ k) :
    let W₂ : ℝ → ℝ := fun v ↦ W v ^ 2
    let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
    ∫ u : ℝ, (k : ℂ) ^ (-((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) *
        mellinTransform (fun v ↦ (W₂ v : ℂ)) ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) *
        fourierMellinPhi g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ)) *
        ∫ u in Set.Ioi (0 : ℝ), (W₂ u : ℂ) * φ ((k : ℝ) / u) / (u : ℂ) := by
  intro W₂ φ
  have hW₂ : IsSmoothCompactWeight h W₂ := isSmoothCompactWeight_sq hW
  obtain ⟨hφ_cont, ⟨M_φ, hM_φ, hφ_bd⟩, hφ_supp⟩ := fourier_timeWeight_compact_props hg
  obtain ⟨C_W, hC_W, hW_bd⟩ := mellinTransform_smoothCompact_rpow_decay hh hW₂ (3 / 2) (3 / 2) 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let A : ℝ → ℂ := fun u ↦
    (k : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
      mellinTransform (fun v ↦ (W₂ v : ℂ)) (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  let B : ℝ → ℝ → ℂ := fun u v ↦ φ v * (v : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  have hA_cont : Continuous A :=
    (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).mul
      ((mellinTransform_smoothCompact_differentiable hh hW₂).continuous.comp (by fun_prop))
  have hA_bd : ∀ u : ℝ, ‖A u‖ ≤ ((k : ℝ) ^ (-(3 / 2 : ℝ)) * C_W) * (1 + u ^ 2)⁻¹ := fun u ↦ by
    dsimp only [A]
    rw [norm_mul, show (k : ℂ) = ((k : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re]
    have hre : (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I).re = 3 / 2 := by simp
    have him : (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I).im = u := by simp
    have hW1 := hW_bd (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) (by linarith) (by linarith)
    rw [him] at hW1
    have hu1 : 0 < 1 + |u| := by linarith [abs_nonneg u]
    have hinv : (1 + |u|) ^ (-2 : ℝ) ≤ (1 + u ^ 2)⁻¹ := by
      rw [Real.rpow_neg hu1.le, Real.rpow_two]
      exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg u, sq_abs u])
    rw [hre]
    calc (k : ℝ) ^ (-(3 / 2 : ℝ)) *
          ‖mellinTransform (fun v ↦ (W₂ v : ℂ)) (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ (k : ℝ) ^ (-(3 / 2 : ℝ)) * (C_W * (1 + |u|) ^ (-2 : ℝ)) := by gcongr
      _ ≤ (k : ℝ) ^ (-(3 / 2 : ℝ)) * (C_W * (1 + u ^ 2)⁻¹) := by gcongr
      _ = ((k : ℝ) ^ (-(3 / 2 : ℝ)) * C_W) * (1 + u ^ 2)⁻¹ := by ring
  have hΦ_eq : ∀ u : ℝ,
      A u * fourierMellinPhi g (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
        ∫ v in Set.Ioi (0 : ℝ), A u * B u v := fun u ↦ by
    rw [fourierMellinPhi_apply, mellinTransform_def, ← MeasureTheory.integral_const_mul]
    congr 1 with v
    dsimp only [B, φ]
    rw [show (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1 =
      ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I by push_cast; ring]
  let R : ℝ := (h : ℝ) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let b_v : ℝ → ℝ := fun v ↦ if v ≤ 0 then 0 else if v ≤ R then M_φ * R ^ (1 / 2 : ℝ) else 0
  have hb_v_int : Integrable b_v (volume.restrict (Set.Ioi 0)) := by
    change IntegrableOn b_v (Set.Ioi 0)
    have h1 : IntegrableOn b_v (Set.Ioc 0 R) := by
      refine (integrableOn_const (C := M_φ * R ^ (1 / 2 : ℝ)) (hs := measure_Ioc_lt_top.ne)
        ).congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only [b_v]; split_ifs <;> linarith [hv.1, hv.2]
    have h2 : IntegrableOn b_v (Set.Ioi R) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun (fun v hv ↦ ?_)
        measurableSet_Ioi
      dsimp only [b_v]; split_ifs <;> linarith [Set.mem_Ioi.mp hv]
    exact (Set.Ioc_union_Ioi_eq_Ioi hR_pos.le) ▸ h1.union h2
  have hAB_int : Integrable (Function.uncurry (fun u v ↦ A u * B u v))
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have haes : AEStronglyMeasurable (Function.uncurry (fun u v ↦ A u * B u v))
        (volume.prod (volume.restrict (Set.Ioi 0))) := by
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
      refine (hA_cont.comp continuous_fst).continuousOn.mul
        ((hφ_cont.comp continuous_snd).continuousOn.mul ?_)
      refine ContinuousOn.cpow (continuous_ofReal.comp continuous_snd).continuousOn
        (continuous_const.add ((continuous_ofReal.comp continuous_fst).mul continuous_const)
          ).continuousOn fun p hp ↦ Or.inl ?_
      simpa using hp.2
    have hdom := ((integrable_inv_one_add_sq.const_mul ((k : ℝ) ^ (-(3 / 2 : ℝ)) * C_W)).mul_prod
      hb_v_int)
    refine hdom.mono' haes ?_
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    have hv_pos : 0 < p.2 := hp.2
    dsimp only [Function.uncurry]
    rw [norm_mul]
    have hB_bd : ‖B p.1 p.2‖ ≤ b_v p.2 := by
      dsimp only [B, b_v]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos]
      have hre : (((1 / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re = 1 / 2 := by simp
      rw [hre, ite_eq_right_iff.mpr fun hle ↦ absurd hv_pos (not_lt.mpr hle)]
      split_ifs with hvR
      · exact mul_le_mul (hφ_bd p.2) (Real.rpow_le_rpow hv_pos.le hvR (by norm_num))
          (Real.rpow_nonneg hv_pos.le _) (by positivity)
      · push Not at hvR
        have h0 : φ p.2 = 0 := hφ_supp p.2 (by
          rw [abs_of_pos hv_pos]; dsimp only [R] at hvR; linarith)
        rw [h0, norm_zero, zero_mul]
    exact mul_le_mul (hA_bd p.1) hB_bd (norm_nonneg _) (by positivity)
  have hswap : ∫ u : ℝ, A u * fourierMellinPhi g (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, A u * B u v := by
    simp_rw [hΦ_eq]
    exact MeasureTheory.integral_integral_swap hAB_int
  have hinner : ∀ v ∈ Set.Ioi (0 : ℝ),
      (∫ u : ℝ, A u * B u v) =
        (2 * (Real.pi : ℂ)) * ((W₂ ((k : ℝ) / v) : ℂ) * φ v * (v : ℂ)⁻¹) := by
    intro v hv
    have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    have hpow_id : ∀ u : ℝ,
        (k : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
          (v : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
        (v : ℂ)⁻¹ * (((k : ℝ) / v : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
      intro u
      let z : ℂ := ((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
      have hkv_pos : 0 < (k : ℝ) / v := div_pos hk_pos hv_pos
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      have hkv_ne : (((k : ℝ) / v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkv_pos.ne'
      rw [Complex.cpow_def_of_ne_zero hkv_ne, Complex.cpow_def_of_ne_zero hk_ne,
        Complex.cpow_def_of_ne_zero hv_ne, show (k : ℂ) = ((k : ℝ) : ℂ) by simp,
        ← Complex.ofReal_log hkv_pos.le, ← Complex.ofReal_log hk_pos.le,
        ← Complex.ofReal_log hv_pos.le, Real.log_div hk_pos.ne' hv_pos.ne',
        show (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) = z by rfl,
        show (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) = z - 1 by dsimp only [z]; push_cast; ring,
        show ((Real.log (k : ℝ) - Real.log v : ℝ) : ℂ) * (-z) =
          ((Real.log (k : ℝ) : ℂ) * (-z)) + ((Real.log v : ℂ) * z) by push_cast; ring,
        Complex.exp_add, show ((Real.log v : ℂ) * (z - 1)) =
          ((Real.log v : ℂ) * z) + (-Complex.log (v : ℂ)) by
            rw [← Complex.ofReal_log hv_pos.le]; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_log hv_ne]
      ring
    have hrew : (fun u : ℝ ↦ A u * B u v) = fun u : ℝ ↦
        (φ v * (v : ℂ)⁻¹) *
          ((((k : ℝ) / v : ℝ) : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
            mellinTransform (fun w ↦ (W₂ w : ℂ)) (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
      ext u; dsimp only [A, B]
      calc (k : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
            mellinTransform (fun w ↦ (W₂ w : ℂ)) (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
            (φ v * (v : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))
          = φ v * ((k : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
              (v : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
              mellinTransform (fun w ↦ (W₂ w : ℂ)) (((3 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
            ring
        _ = _ := by rw [hpow_id u]; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have hinv := mellinTransform_smoothCompact_inversion hh hW₂ (3 / 2) ((k : ℝ) / v)
      (div_pos hk_pos hv_pos)
    have hinv2 := congrArg (fun t : ℂ ↦ (2 * (Real.pi : ℂ)) * t) hinv
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [← mul_assoc, mul_one_div_cancel h2pi_ne, one_mul] at hinv2
    rw [hinv2]; ring
  have hcov : ∫ v in Set.Ioi (0 : ℝ), (W₂ ((k : ℝ) / v) : ℂ) * φ v * (v : ℂ)⁻¹ =
      ∫ u in Set.Ioi (0 : ℝ), (W₂ u : ℂ) * φ ((k : ℝ) / u) / (u : ℂ) := by
    let f : ℝ → ℝ := fun u ↦ (k : ℝ) / u
    have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext v; simp only [Set.mem_image, Set.mem_Ioi, f]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact div_pos hk_pos hu
      · intro hv; exact ⟨(k : ℝ) / v, div_pos hk_pos hv, by field_simp [hk_pos.ne', hv.ne']⟩
    have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      dsimp only [f] at heq
      have h1 : (k : ℝ) * u₂ = (k : ℝ) * u₁ := by
        calc (k : ℝ) * u₂ = ((k : ℝ) / u₁) * u₁ * u₂ := by field_simp [(Set.mem_Ioi.mp hu₁).ne']
          _ = ((k : ℝ) / u₂) * u₂ * u₁ := by rw [heq]; ring
          _ = (k : ℝ) * u₁ := by field_simp [(Set.mem_Ioi.mp hu₂).ne']
      exact mul_left_cancel₀ hk_pos.ne' h1.symm
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt f (-((k : ℝ) / u ^ 2)) (Set.Ioi (0 : ℝ)) u := fun u hu ↦ by
      have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hd := (hasDerivAt_const u (k : ℝ)).div (hasDerivAt_id u) hu_ne
      simp only [zero_mul, id_eq, mul_one, zero_sub, neg_div] at hd
      exact hd.hasDerivWithinAt
    have hc := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun v : ℝ ↦ (W₂ ((k : ℝ) / v) : ℂ) * φ v * (v : ℂ)⁻¹)
    rw [himg] at hc
    rw [hc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [abs_neg, abs_of_pos (div_pos hk_pos (sq_pos_of_pos hu_pos)), Complex.real_smul]
    dsimp only [f]
    have hdiv_u : (k : ℝ) / ((k : ℝ) / u) = u := by field_simp [hk_pos.ne', hu_pos.ne']
    rw [hdiv_u]
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hu_ne, hk_ne]
  have houter : ∫ v in Set.Ioi (0 : ℝ), (∫ u : ℝ, A u * B u v) =
      (2 * (Real.pi : ℂ)) *
        ∫ v in Set.Ioi (0 : ℝ), (W₂ ((k : ℝ) / v) : ℂ) * φ v * (v : ℂ)⁻¹ := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner,
      MeasureTheory.integral_const_mul]
  simpa only [A, mul_assoc] using hswap.trans (houter.trans (congrArg _ hcov))

private lemma gap_separation_eval {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ} {s : ℝ}
    (hgs : (g = timeWeightPlus h ∧ s = 1) ∨ (g = timeWeightMinus h ∧ s = -1))
    {k : ℕ} (hk : 1 ≤ k) :
    let W₂ : ℝ → ℝ := fun v ↦ W v ^ 2
    let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
    ∫ u in Set.Ioi (0 : ℝ), (W₂ u : ℂ) * φ ((k : ℝ) / u) / (u : ℂ) =
      if k = h then (s : ℂ) * (shiftWeightedIntegral h W : ℂ) else 0 := by
  intro W₂ φ
  have hW_supp : ∀ u : ℝ, W u ≠ 0 → u ∈ Set.Ioo 1 (kappa h) :=
    fun u hu ↦ hW.2.2 (subset_tsupport W (Function.mem_support.mpr hu))
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  by_cases hkh : k = h
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hkh hne]
    subst k
    have hcont_sw : ContinuousOn (fun u : ℝ ↦ W u ^ 2 * shiftWeightA h u / u) (Set.Icc 1 2) := by
      refine ((hW.1.continuous.pow 2).continuousOn.mul
        ((shiftWeightA_contDiffOn h).continuousOn.mono fun u hu ↦
          by change 0 < u; linarith [hu.1])).div continuousOn_id fun u hu ↦ by linarith [hu.1]
    have hint_sw : IntegrableOn (fun u : ℝ ↦ W u ^ 2 * shiftWeightA h u / u) (Set.Ioi 0) := by
      have hint_ioc :
          IntegrableOn (fun u : ℝ ↦ W u ^ 2 * shiftWeightA h u / u) (Set.Ioc 1 2) :=
        hcont_sw.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hint_ind :
          IntegrableOn ((Set.Ioc (1 : ℝ) 2).indicator
            (fun u : ℝ ↦ W u ^ 2 * shiftWeightA h u / u)) (Set.Ioi 0) :=
        (hint_ioc.integrable_indicator (measurableSet_Ioc (α := ℝ))).integrableOn
      refine hint_ind.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      by_cases hu : u ∈ Set.Ioc (1 : ℝ) 2
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
        have hWu : W u = 0 := by
          by_contra hne
          have hioo := hW_supp u hne
          have hkappa2 : kappa h < 2 := by
            rw [kappa_def]
            have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
            linarith
          rcases hu with h1 | h2 <;> linarith [hioo.1, hioo.2]
        simp [hWu]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ (W₂ u : ℂ) * φ ((h : ℝ) / u) / (u : ℂ))
        (fun u : ℝ ↦ (s : ℂ) * ((W u ^ 2 * shiftWeightA h u / u : ℝ) : ℂ))
        (Set.Ioi 0) := fun u hu ↦ by
      by_cases hWu : W u = 0
      · simp [W₂, hWu]
      · have hioo := hW_supp u hWu
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        have h_neg : (h : ℝ) / u - (h : ℝ) < 0 := by
          rw [sub_lt_zero, div_lt_iff₀ hu_pos]; nlinarith [hioo.1]
        have h_lo : -(1 / 4 : ℝ) ≤ (h : ℝ) / u - (h : ℝ) := by
          have h1 : (h : ℝ) - (h : ℝ) / u = (h : ℝ) * (u - 1) / u := by field_simp [hu_pos.ne']
          have h2 : (h : ℝ) * (u - 1) < 1 / 25 := by
            have hu2 : u < 1 + 1 / (25 * (h : ℝ)) := by simpa [kappa_def] using hioo.2
            exact (mul_lt_mul_of_pos_left (show u - 1 < 1 / (25 * (h : ℝ)) by linarith)
              hh_pos).trans_eq (by field_simp [hh_pos.ne'])
          have h3 : (h : ℝ) * (u - 1) / u < 1 / 25 := by
            rw [div_lt_iff₀ hu_pos]; nlinarith [hioo.1]
          linarith
        have hmem_side : |(h : ℝ) / u - (h : ℝ)| ≤ 1 / 4 := by
          rw [abs_of_neg h_neg]; linarith
        have hft := fourierTransform_timeWeight_of_mem_side hh hmem_side
        have hφ_eq : φ ((h : ℝ) / u) = (s : ℂ) * (shiftWeightA h u : ℂ) := by
          dsimp only [φ]
          rw [shiftWeightA_def]
          rcases hgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hft.1]; push_cast; ring
          · rw [hft.2]; push_cast; ring
        dsimp only [W₂]
        rw [hφ_eq]
        push_cast
        ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_const_mul]
    rw [show (∫ a in Set.Ioi (0 : ℝ), ((W a ^ 2 * shiftWeightA h a / a : ℝ) : ℂ)) =
        ((∫ a in Set.Ioi (0 : ℝ), W a ^ 2 * shiftWeightA h a / a : ℝ) : ℂ) by
      exact integral_ofReal]
    simp [shiftWeightedIntegral_def]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hkh]
    have hzero : Set.EqOn (fun u : ℝ ↦ (W₂ u : ℂ) * φ ((k : ℝ) / u) / (u : ℂ)) 0
        (Set.Ioi 0) := fun u _ ↦ by
      dsimp only [Pi.zero_apply]
      by_cases hWu : W u = 0
      · simp [W₂, hWu]
      · have hioo := hW_supp u hWu
        have hu_pos : 0 < u := by linarith [hioo.1]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hkappa_pos : 0 < kappa h := by linarith [one_lt_kappa hh]
        have hkappa_le : kappa h ≤ 26 / 25 := by
          rw [kappa_def]
          have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          linarith
        let v : ℝ := (k : ℝ) / u
        have hv_pos : 0 < v := div_pos hk_pos hu_pos
        have hv1 : 1 / 4 < |v| := by
          rw [abs_of_pos hv_pos]
          have h1 : 1 / kappa h < v := by
            dsimp only [v]
            rw [div_lt_div_iff₀ hkappa_pos hu_pos]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
            nlinarith [hioo.2]
          have h2 : 1 / 4 < 1 / kappa h := by
            rw [div_lt_div_iff₀ (by norm_num) hkappa_pos]; linarith
          linarith
        have hv3 : 1 / 4 < |v + (h : ℝ)| := by
          rw [abs_of_pos (by linarith)]; linarith
        have hv2 : 1 / 4 < |v - (h : ℝ)| := by
          rcases lt_or_gt_of_ne hkh with hlt | hgt
          · have hkh1 : (k : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hlt
            have hv_lt : v < (k : ℝ) := by
              dsimp only [v]; rw [div_lt_iff₀ hu_pos]; nlinarith [hioo.1]
            rw [abs_of_neg (by linarith)]; linarith
          · have hhk1 : (h : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
            have hv_gt : ((h : ℝ) + 1) / kappa h < v := by
              dsimp only [v]; rw [div_lt_div_iff₀ hkappa_pos hu_pos]
              nlinarith [hioo.2]
            have hgap : (1 / 2 : ℝ) < ((h : ℝ) + 1) / kappa h - (h : ℝ) := by
              have hid : ((h : ℝ) + 1) / kappa h - (h : ℝ) =
                  24 * (h : ℝ) / (25 * (h : ℝ) + 1) := by
                rw [kappa_def]
                field_simp [show 25 * (h : ℝ) ≠ 0 by positivity,
                  show 25 * (h : ℝ) + 1 ≠ 0 by positivity]
                ring
              rw [hid, div_lt_div_iff₀ (by norm_num) (by positivity)]
              linarith
            rw [abs_of_pos (by linarith)]; linarith
        have hft := fourierTransform_timeWeight_eq_zero_of_not_mem_support hv1 hv2 hv3
        have hφ0 : φ ((k : ℝ) / u) = 0 := by
          dsimp only [φ]
          rcases hgs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hft.1; exact hft.2]
        simp [hφ0]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero]; simp

/-! ### Main Evaluation (`Proposition \ref{prop:Q-evaluation}`, `(5.6)`--`(5.7)`) -/

private lemma contourRemainder_weighted_mean_sq_signed {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ} {s : ℝ}
    (hgs : (g = timeWeightPlus h ∧ s = 1) ∨ (g = timeWeightMinus h ∧ s = -1))
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let T : ℝ := 2 * Real.pi * x
      IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) (Set.Ioi 0) ∧
      |(∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
        (diagonalTerm W x + s * (T * singularSeries h * shiftWeightedIntegral h W))| ≤
          C * x ^ (ϑ + 1 / 8 + ε) := by
  have hg : g = timeWeightPlus h ∨ g = timeWeightMinus h :=
    hgs.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)
  obtain ⟨C, x₀, hC, hx₀, hmain⟩ := contourRemainder_weighted_mean_sq_asymptotic
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW hg hε_lo hε_hi
  let W₂ : ℝ → ℝ := fun v ↦ W v ^ 2
  let I_fn : ℂ → ℂ := shiftedSingularIntegrand W g
  have h2eta_id : (fun u : ℝ ↦
      mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) =
      fun u : ℝ ↦ I_fn ((2 * eta : ℝ) + (u : ℂ) * Complex.I) := by
    ext u
    let z : ℂ := ((2 * eta : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hz_pos : 0 < z.re := by simp [z, eta_def]
    have hz_lt : z.re < 3 := by simp [z, eta_def]; norm_num
    have hz_ne : z ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, one_re, eta_def] at this
      norm_num at this
    have hrat_eq := ratiosConstantFactor_eq_chi_mul_singularSeriesDirichletCont hz_pos hz_ne
    have hphi_eq := fourierMellinPhi_eq_chi_mul_weightMellinG hh hg hz_pos hz_lt
    dsimp only [I_fn, shiftedSingularIntegrand]
    rw [Function.update_of_ne hz_ne]
    change mellinTransform (fun v ↦ (W₂ v : ℂ)) z * ratiosConstantFactor z *
        weightMellinG g (1 - z) =
      mellinTransform (fun v ↦ (W₂ v : ℂ)) z *
        (singularSeriesDirichletCont z * fourierMellinPhi g z)
    rw [hrat_eq, hphi_eq]
    ring
  have hshift := contour_shift_halfplane hh hW hg
  have htsum := shifted_integral_eq_tsum hh hW hg
  have h_eval_u :
      (∫ u : ℝ,
        mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
        ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
        weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) =
      (2 * (Real.pi : ℂ)) * (singularSeries h : ℂ) *
        ((s : ℂ) * (shiftWeightedIntegral h W : ℂ)) := by
    rw [h2eta_id, hshift, htsum]
    have hsingle : ∀ k : ℕ,
        (∫ u : ℝ,
          if 1 ≤ k then
            (singularSeries k : ℂ) * (k : ℂ) ^ (-((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) *
              mellinTransform (fun v ↦ (W₂ v : ℂ)) ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) *
              fourierMellinPhi g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I)
          else 0) =
        if k = h then
          (2 * (Real.pi : ℂ)) * (singularSeries h : ℂ) *
            ((s : ℂ) * (shiftWeightedIntegral h W : ℂ))
        else 0 := fun k ↦ by
      by_cases hk1 : 1 ≤ k
      · simp only [hk1, ↓reduceIte]
        have hrew : (fun u : ℝ ↦
            (singularSeries k : ℂ) * (k : ℂ) ^ (-((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) *
              mellinTransform (fun v ↦ (W₂ v : ℂ)) ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) *
              fourierMellinPhi g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) =
            fun u : ℝ ↦ (singularSeries k : ℂ) *
              ((k : ℂ) ^ (-((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) *
                mellinTransform (fun v ↦ (W₂ v : ℂ)) ((3 / 2 : ℝ) + (u : ℂ) * Complex.I) *
                fourierMellinPhi g ((3 / 2 : ℝ) + (u : ℂ) * Complex.I)) := by
          ext u; ring
        rw [hrew, MeasureTheory.integral_const_mul, eval_single_k_term hh hW hg hk1,
          gap_separation_eval hh hW hgs hk1]
        split_ifs with hkh
        · subst hkh; ring
        · simp
      · have hne : k ≠ h := by omega
        simp [hk1, hne]
    rw [tsum_congr hsingle]
    simp only [tsum_ite_eq]
  refine ⟨C, x₀, hC, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨hint_t, _, hbd_x⟩ := hmain x hx
  refine ⟨hint_t, ?_⟩
  have hdiag :
      (((2 * Real.pi * x / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
          ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
            ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) =
        (diagonalTerm W x : ℂ) := by
    have hft0 : fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0 = (fourierKernelH 0 : ℂ) := by
      rcases hg with rfl | rfl
      · exact (fourierTransform_timeWeight_zero hh).1
      · exact (fourierTransform_timeWeight_zero hh).2
    rw [hft0, diagonalTerm_def]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hsec :
      ((2 * Real.pi * x : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) *
          ((2 * (Real.pi : ℂ)) * (singularSeries h : ℂ) *
            ((s : ℂ) * (shiftWeightedIntegral h W : ℂ))) =
        ((s * ((2 * Real.pi * x) * singularSeries h * shiftWeightedIntegral h W) : ℝ) : ℂ) := by
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [h2pi_ne]
  rw [h_eval_u, hdiag, hsec, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hbd_x
  exact hbd_x

/-- **`Proposition \ref{prop:Q-evaluation}` (`(5.6)`--`(5.7)`)**: under `ZetaRatiosHypothesis ϑ ν`
with `1/2 ≤ ϑ < ϑ_*`, `0 < ν ≤ 1/4`, `h ≥ 1`, `W ∈ C_c^∞((1, κ_h))`, and
`0 < ε < 7/8 - ϑ`, for `T = 2 π x` and all sufficiently large `x`,
`∫_0^∞ g_±(t / T) |Q_x(t)|^2 dt = D_x ± T 𝔖(h) K_{W, a} + O_{W, ε}(x^{ϑ + 1/8 + ε})`. -/
theorem contourRemainder_weighted_mean_sq_evaluated {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let T : ℝ := 2 * Real.pi * x
      IntegrableOn (fun t : ℝ ↦ timeWeightPlus h (t / T) * ‖contourRemainderQ W x t‖ ^ 2)
        (Set.Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ timeWeightMinus h (t / T) * ‖contourRemainderQ W x t‖ ^ 2)
        (Set.Ioi 0) ∧
      |(∫ t in Set.Ioi (0 : ℝ), timeWeightPlus h (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
        (diagonalTerm W x + T * singularSeries h * shiftWeightedIntegral h W)| ≤
          C * x ^ (ϑ + 1 / 8 + ε) ∧
      |(∫ t in Set.Ioi (0 : ℝ), timeWeightMinus h (t / T) * ‖contourRemainderQ W x t‖ ^ 2) -
        (diagonalTerm W x - T * singularSeries h * shiftWeightedIntegral h W)| ≤
          C * x ^ (ϑ + 1 / 8 + ε) := by
  obtain ⟨C₁, x₁, hC₁, hx₁, hplus⟩ := contourRemainder_weighted_mean_sq_signed
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inl ⟨rfl, rfl⟩) hε_lo hε_hi
  obtain ⟨C₂, x₂, hC₂, hx₂, hminus⟩ := contourRemainder_weighted_mean_sq_signed
    hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW (Or.inr ⟨rfl, rfl⟩) hε_lo hε_hi
  refine ⟨max C₁ C₂, max x₁ x₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    hx₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith [hx₁.trans (le_max_left x₁ x₂)]
  have hpow_nn : 0 ≤ x ^ (ϑ + 1 / 8 + ε) := Real.rpow_nonneg hx_pos.le _
  obtain ⟨hint_p, hbd_p⟩ := hplus x ((le_max_left x₁ x₂).trans hx)
  obtain ⟨hint_m, hbd_m⟩ := hminus x ((le_max_right x₁ x₂).trans hx)
  refine ⟨hint_p, hint_m, ?_, ?_⟩
  · simp only [one_mul] at hbd_p
    exact hbd_p.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow_nn)
  · simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hbd_m
    exact hbd_m.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpow_nn)

end Papers.arxiv_2610_32672
