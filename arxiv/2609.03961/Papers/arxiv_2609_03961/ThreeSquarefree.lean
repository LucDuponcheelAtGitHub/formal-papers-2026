module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2609_03961.BruedernPerelliDefs

import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Papers.arxiv_2609_03961.BruedernPerelliFourthMoment
import Papers.arxiv_2609_03961.BruedernPerelliLemma4
import Papers.arxiv_2609_03961.BruedernPerelliMainTerm
import Papers.arxiv_2609_03961.MinorArcDiscrepancy

/-!
# Ternary Squarefree Asymptotic (`cor:r3`, $E_4$, and $E_5$)

This module completes the Section 6 (`sec:three`) formalization of Nicolas Robles, Alexandru
Zaharescu, and Dirk Zeindler, *On the exponential sum over squarefree integers*
(`arXiv:2609.03961v1`):

- **Positivity of the singular series**: `singularSeriesThree_pos`, showing
  $\mathfrak{S}_3(N) \ge 6/\pi^2 > 0$ unconditionally under standard Lean axioms for
  all $N \in \mathbb{N}$.
- **Error integrals $E_4$ and $E_5$**:
  `exists_integral_zero_one_majorArcApprox_sq_mul_discrepancy_le` and
  `exists_integral_zero_one_majorArcDiscrepancy_cube_le`, proved under standard Lean axioms
  conditional on an explicit `(hGRH : GeneralizedRiemannHypothesis)` hypothesis via dyadic
  decomposition of the major arcs $\mathfrak{M}(Q_1)$ with $Q_1 = \frac{1}{2} N^{1/2}$ into
  $O(\log(2N))$ shells $\mathfrak{M}(2Q) \setminus \mathfrak{M}(Q) \subseteq \mathfrak{m}(Q)$.
- **Main ternary asymptotic (`cor:r3`, `eq:r3`)**:
  `exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` proves the asymptotic under
  standard Lean axioms from an explicit `GeneralizedRiemannHypothesis` hypothesis, and
  the headline theorem `exists_sqfreeRepCount_three_sub_mainTerm_le` discharges it via
  the registered Dirichlet `GRH` megatheorem
  (`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`).
- **Concrete non-vacuity checks**: `sqfreeRepCount_three_three` ($r_3(3) = 1$) and
  `cor_r3_params_nonempty` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_03961.singularSeriesThree_pos`
- `Papers.arxiv_2609_03961.exists_integral_zero_one_majorArcApprox_sq_mul_discrepancy_le`
- `Papers.arxiv_2609_03961.exists_integral_zero_one_majorArcDiscrepancy_cube_le`
- `Papers.arxiv_2609_03961.exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh`
- `Papers.arxiv_2609_03961.exists_sqfreeRepCount_three_sub_mainTerm_le`
- `Papers.arxiv_2609_03961.sqfreeRepCount_three_three`
- `Papers.arxiv_2609_03961.cor_r3_params_nonempty`

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 6, `sec:three`,
  `cor:r3`, `eq:r3`, `eq:singular-series`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open Complex Filter MeasureTheory Real Set
open scoped BigOperators Topology

/-! ### Positivity of the singular series $\mathfrak{S}_3(N)$ -/

section SingularSeriesPos

/-- Unconditional positivity of the three-squarefree singular series $\mathfrak{S}_3(N)$:
every prime Euler factor dominates $1 - p^{-2}$, so $\mathfrak{S}_3(N) \ge 6 / \pi^2 > 0$. -/
theorem singularSeriesThree_pos (N : ℕ) : 0 < singularSeriesThree N := by
  have hterm_nn : ∀ p : Nat.Primes, (0 : ℝ) ≤ 1 - 1 / (p : ℝ) ^ 2 := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    have hp_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hterm_le : ∀ p : Nat.Primes,
      1 - 1 / (p : ℝ) ^ 2 ≤ singularSeriesLocalFactor N p := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    have hp_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [singularSeriesLocalFactor_def]
    split_ifs
    · have hden : (p : ℝ) ^ 2 ≤ (1 - (p : ℝ) ^ 2) ^ 2 := by nlinarith
      have hinv : 1 / (1 - (p : ℝ) ^ 2) ^ 2 ≤ 1 / (p : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hden
      linarith
    · have hcub : (1 - (p : ℝ) ^ 2) ^ 3 < 0 := by
        have hneg : 1 - (p : ℝ) ^ 2 < 0 := by linarith
        nlinarith [sq_nonneg (1 - (p : ℝ) ^ 2)]
      have hdiv_neg : 1 / (1 - (p : ℝ) ^ 2) ^ 3 ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos zero_le_one hcub.le
      have hinv_nn : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
      linarith
  have hprod_le : ∀ S : Finset Nat.Primes,
      0 ≤ ∏ p ∈ S, ((1 : ℝ) - 1 / (p : ℝ) ^ 2) ∧
        ∏ p ∈ S, ((1 : ℝ) - 1 / (p : ℝ) ^ 2) ≤ ∏ p ∈ S, singularSeriesLocalFactor N p := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      exact ⟨mul_nonneg (hterm_nn p) ih.1,
        mul_le_mul (hterm_le p) ih.2 ih.1 ((hterm_nn p).trans (hterm_le p))⟩
  have h1 := hasProd_one_sub_inv_prime_sq
  have h2 := hasProd_singularSeriesLocalFactor N
  rw [HasProd, SummationFilter.unconditional_filter] at h1 h2
  have hge : 6 / Real.pi ^ 2 ≤ singularSeriesThree N :=
    le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun S ↦ (hprod_le S).2)
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 6 / Real.pi ^ 2) hge

end SingularSeriesPos

/-! ### Shared Cauchy–Schwarz, logarithmic, and dyadic-shell helpers -/

section DyadicHelpers

private lemma setIntegral_mul_le_sqrt_mul_sqrt {S : Set ℝ} {f g : ℝ → ℝ}
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) S)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) S)
    (hfg : IntegrableOn (fun x ↦ f x * g x) S) :
    ∫ x in S, f x * g x ≤
      Real.sqrt (∫ x in S, f x ^ 2) * Real.sqrt (∫ x in S, g x ^ 2) := by
  set I : ℝ := ∫ x in S, f x * g x
  set A : ℝ := ∫ x in S, f x ^ 2
  set B : ℝ := ∫ x in S, g x ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad : ∀ {t : ℝ}, 0 < t → 2 * I ≤ t * A + t⁻¹ * B := fun {t} ht ↦ by
    have hpt : ∀ x : ℝ, 2 * (f x * g x) ≤ t * f x ^ 2 + t⁻¹ * g x ^ 2 := fun x ↦ by
      have hsq : 0 ≤ t⁻¹ * (t * f x - g x) ^ 2 := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)
      have hid : t⁻¹ * (t * f x - g x) ^ 2 = t * f x ^ 2 + t⁻¹ * g x ^ 2 - 2 * (f x * g x) := by
        field_simp [ht.ne']; ring
      linarith
    have hint : ∫ x in S, 2 * (f x * g x) ≤ ∫ x in S, (t * f x ^ 2 + t⁻¹ * g x ^ 2) :=
      integral_mono (hfg.const_mul 2) ((hf2.const_mul t).add (hg2.const_mul t⁻¹)) hpt
    rw [integral_const_mul, integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hint
    exact hint
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt; push Not at hlt
    have hbd := hquad (by positivity : 0 < (B + 1) / I)
    rw [← hA0, mul_zero, zero_add, inv_div] at hbd
    have hle1 : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hmul : I / (B + 1) * B ≤ I := by
      rw [show I / (B + 1) * B = I * (B / (B + 1)) by ring]
      exact mul_le_of_le_one_right hlt.le hle1
    linarith
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt; push Not at hlt
      have hbd := hquad (by positivity : 0 < I / (A + 1))
      rw [← hB0, mul_zero, add_zero] at hbd
      have hle1 : A / (A + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hmul : I / (A + 1) * A ≤ I := by
        rw [show I / (A + 1) * A = I * (A / (A + 1)) by ring]
        exact mul_le_of_le_one_right hlt.le hle1
      linarith
    · have ht_pos : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hbd := hquad ht_pos
      have hsqA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsqB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      have ht1 : Real.sqrt (B / A) * A = Real.sqrt A * Real.sqrt B := by
        calc Real.sqrt (B / A) * A
            = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
              rw [Real.sqrt_div hB_pos.le, Real.mul_self_sqrt hA_pos.le]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqA]
      have ht2 : (Real.sqrt (B / A))⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        calc (Real.sqrt (B / A))⁻¹ * B
            = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
              rw [Real.sqrt_div hB_pos.le, inv_div, Real.mul_self_sqrt hB_pos.le]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqB]
      rw [ht1, ht2] at hbd
      linarith

private lemma exists_logScale_pow_le_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 2 ≤ N → logScale N ^ k ≤ C * N ^ δ := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, zero_lt_one, fun {N} hN ↦ ?_⟩
    have hN1 : 1 ≤ N := by linarith
    simpa using Real.one_le_rpow hN1 hδ.le
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let η : ℝ := δ / k
    have hη : 0 < η := div_pos hδ hk_pos
    refine ⟨(2 ^ η / η) ^ k, by positivity, fun {N} hN ↦ ?_⟩
    have hN_pos : 0 < N := by linarith
    have hL_nn : 0 ≤ logScale N := (one_le_logScale hN).trans' zero_le_one
    have hlog := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * N) hη
    rw [← logScale_def, Real.mul_rpow (by norm_num) hN_pos.le] at hlog
    have hlog' : logScale N ≤ (2 ^ η / η) * N ^ η := by
      have heq : 2 ^ η * N ^ η / η = (2 ^ η / η) * N ^ η := by ring
      exact hlog.trans_eq heq
    calc logScale N ^ k
        ≤ ((2 ^ η / η) * N ^ η) ^ k := pow_le_pow_left₀ hL_nn hlog' k
      _ = (2 ^ η / η) ^ k * (N ^ η) ^ k := mul_pow _ _ k
      _ = (2 ^ η / η) ^ k * N ^ δ := by
          congr 1
          rw [← Real.rpow_natCast (N ^ η) k, ← Real.rpow_mul hN_pos.le,
            show η * (k : ℝ) = δ by dsimp [η]; field_simp [hk_pos.ne']]

private lemma setIntegral_union_le {A₁ A₂ : Set ℝ} {f : ℝ → ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hf₁ : IntegrableOn f A₁) (hf₂ : IntegrableOn f A₂) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in A₁ ∪ A₂, f x ≤ (∫ x in A₁, f x) + ∫ x in A₂, f x := by
  rw [← integral_indicator (hA₁.union hA₂), ← integral_indicator hA₁, ← integral_indicator hA₂,
    ← integral_add (hf₁.integrable_indicator hA₁) (hf₂.integrable_indicator hA₂)]
  refine integral_mono ((hf₁.union hf₂).integrable_indicator (hA₁.union hA₂))
    ((hf₁.integrable_indicator hA₁).add (hf₂.integrable_indicator hA₂)) fun x ↦ ?_
  by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂ <;> simp [Set.indicator, h1, h2, hf_nn x]

private lemma setIntegral_biUnion_finset_le {ι : Type*} (s : Finset ι) {A : ι → Set ℝ}
    {f : ℝ → ℝ} (hA_meas : ∀ i ∈ s, MeasurableSet (A i))
    (hA_int : ∀ i ∈ s, IntegrableOn f (A i)) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ s, A i, f x ≤ ∑ i ∈ s, ∫ x in A i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hi_meas := hA_meas i (Finset.mem_insert_self i s)
    have hs_meas : ∀ j ∈ s, MeasurableSet (A j) := fun j hj ↦
      hA_meas j (Finset.mem_insert_of_mem hj)
    have hi_int := hA_int i (Finset.mem_insert_self i s)
    have hs_int : ∀ j ∈ s, IntegrableOn f (A j) := fun j hj ↦
      hA_int j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    refine (setIntegral_union_le hi_meas (Finset.measurableSet_biUnion s hs_meas)
      hi_int (integrableOn_finset_iUnion.mpr hs_int) hf_nn).trans ?_
    exact add_le_add le_rfl (ih hs_meas hs_int)

private lemma set_chain_subset_union_sdiff (A : ℕ → Set ℝ) :
    ∀ n : ℕ, A n ⊆ A 0 ∪ ⋃ k ∈ Finset.range n, (A (k + 1) \ A k) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    intro x hx
    by_cases hxk : x ∈ A k
    · rcases ih hxk with h0 | hU
      · exact Or.inl h0
      · right
        rcases Set.mem_iUnion₂.mp hU with ⟨j, hj, hxj⟩
        exact Set.mem_iUnion₂.mpr
          ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self k)), hxj⟩
    · right
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ⟨hx, hxk⟩⟩

private lemma setIntegral_zero_one_eq_majorArcs_add_minorArcs {N Q : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Icc 0 1)) :
    ∫ α in (0 : ℝ)..1, F α =
      (∫ α in majorArcs Q N, F α) + ∫ α in minorArcs Q N, F α := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc,
    ← majorArcs_union_minorArcs Q N]
  exact setIntegral_union (disjoint_majorArcs_minorArcs Q N) (measurableSet_minorArcs Q N)
    (hF.mono_set (majorArcs_subset_Icc Q N)) (hF.mono_set (minorArcs_subset_Icc Q N))

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_lt : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
  rwa [Real.log_exp] at hlog

private lemma dyadic_shell_params {N : ℝ} (hN : 4 ≤ N) :
    let Q₁ : ℝ := (1 / 2) * Real.sqrt N
    let K : ℕ := Nat.log 2 ⌊Q₁⌋₊ + 1
    let cap : ℕ → ℝ := fun k ↦ min Q₁ ((2 : ℝ) ^ k)
    1 ≤ Q₁ ∧ 1 ≤ K ∧ (K : ℝ) ≤ 4 * logScale N ∧ cap 0 = 1 ∧ cap K = Q₁ ∧
      (∀ k : ℕ, 1 ≤ cap k ∧ cap k ≤ Q₁ ∧ cap (k + 1) ≤ 2 * cap k) ∧
      (∀ k < K, majorArcs (cap (k + 1)) N \ majorArcs (cap k) N ⊆ minorArcs (cap k) N ∧
        majorArcs (cap (k + 1)) N \ majorArcs (cap k) N ⊆ majorArcs (cap (k + 1)) N) := by
  intro Q₁ K cap
  have hN_pos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN2 : 2 ≤ N := by linarith
  have hsqrt2 : 2 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have hQ₁ : 1 ≤ Q₁ := by dsimp [Q₁]; linarith
  have hQ₁_pos : 0 < Q₁ := by linarith
  have hfl_pos : 1 ≤ ⌊Q₁⌋₊ := Nat.floor_pos.mpr hQ₁
  have hK1 : 1 ≤ K := Nat.succ_pos _
  have h2pow_pred : (2 : ℝ) ^ (K - 1) ≤ Q₁ := by
    have hnat : 2 ^ (K - 1) ≤ ⌊Q₁⌋₊ := by
      simpa [K] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hfl_pos)
    exact (by exact_mod_cast hnat : (2 : ℝ) ^ (K - 1) ≤ ⌊Q₁⌋₊).trans (Nat.floor_le hQ₁_pos.le)
  have h2pow_K_gt : Q₁ < (2 : ℝ) ^ K := by
    have hnat : ⌊Q₁⌋₊ < 2 ^ K := by
      simpa [K] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊Q₁⌋₊
    have hle : (⌊Q₁⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast hnat
    exact (Nat.lt_floor_add_one Q₁).trans_le hle
  have h2pow_K_le_N : (2 : ℝ) ^ K ≤ N := by
    have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    have hsqrt_le_N : Real.sqrt N ≤ N := by
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg N, hsqrt2]
    calc (2 : ℝ) ^ K
        = 2 * (2 : ℝ) ^ (K - 1) := hpow
      _ ≤ 2 * Q₁ := by linarith
      _ = Real.sqrt N := by dsimp [Q₁]; ring
      _ ≤ N := hsqrt_le_N
  have hK_le : (K : ℝ) ≤ 4 * logScale N := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) h2pow_K_le_N
    rw [Real.log_pow] at hlog
    have hlog_N : Real.log N ≤ logScale N := by
      rw [logScale_def]
      exact Real.log_le_log hN_pos (by linarith)
    have h1 : (K : ℝ) * (1 / 2) ≤ (K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left one_half_lt_log_two.le (Nat.cast_nonneg K)
    linarith [one_le_logScale hN2]
  have hcap0 : cap 0 = 1 := by
    dsimp [cap]; rw [pow_zero]; exact min_eq_right hQ₁
  have hcapK : cap K = Q₁ := by
    dsimp [cap]; exact min_eq_left h2pow_K_gt.le
  have hcap_props : ∀ k : ℕ, 1 ≤ cap k ∧ cap k ≤ Q₁ ∧ cap (k + 1) ≤ 2 * cap k := fun k ↦ by
    refine ⟨le_min hQ₁ (one_le_pow₀ (by norm_num)), min_le_left _ _, ?_⟩
    dsimp [cap]
    rw [mul_min_of_nonneg _ _ zero_le_two, pow_succ']
    exact min_le_min (by linarith) le_rfl
  have hshells : ∀ k < K,
      majorArcs (cap (k + 1)) N \ majorArcs (cap k) N ⊆ minorArcs (cap k) N ∧
        majorArcs (cap (k + 1)) N \ majorArcs (cap k) N ⊆ majorArcs (cap (k + 1)) N :=
    fun k _ ↦ ⟨fun α hα ↦ mem_minorArcs_iff.mpr ⟨majorArcs_subset_Icc _ _ hα.1, hα.2⟩,
      Set.sdiff_subset⟩
  exact ⟨hQ₁, hK1, hK_le, hcap0, hcapK, hcap_props, hshells⟩

private lemma setIntegral_majorArcs_cap_le {N : ℝ} (hN4 : 4 ≤ N) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Icc 0 1)) (hF_nn : ∀ x, 0 ≤ F x) :
    let Q₁ : ℝ := (1 / 2) * Real.sqrt N
    let K : ℕ := Nat.log 2 ⌊Q₁⌋₊ + 1
    let cap : ℕ → ℝ := fun k ↦ min Q₁ ((2 : ℝ) ^ k)
    ∫ α in majorArcs Q₁ N, F α ≤
      (∫ α in majorArcs 1 N, F α) +
        ∑ k ∈ Finset.range K, ∫ α in majorArcs (cap (k + 1)) N \ majorArcs (cap k) N, F α := by
  intro Q₁ K cap
  obtain ⟨-, -, -, hcap0, hcapK, -, -⟩ := dyadic_shell_params hN4
  let S : ℕ → Set ℝ := fun k ↦ majorArcs (cap k) N
  have hS0 : S 0 = majorArcs 1 N := congrArg (majorArcs · N) hcap0
  have hSK : S K = majorArcs Q₁ N := congrArg (majorArcs · N) hcapK
  have hsub : majorArcs Q₁ N ⊆
      majorArcs 1 N ∪ ⋃ k ∈ Finset.range K, (S (k + 1) \ S k) := by
    rw [← hSK, ← hS0]
    exact set_chain_subset_union_sdiff S K
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦ measurableSet_majorArcs (cap k) N
  have hshell_meas : ∀ k ∈ Finset.range K, MeasurableSet (S (k + 1) \ S k) := fun k _ ↦
    (hS_meas (k + 1)).diff (hS_meas k)
  have hshell_int : ∀ k ∈ Finset.range K, IntegrableOn F (S (k + 1) \ S k) := fun k _ ↦
    hF.mono_set (Set.sdiff_subset.trans (majorArcs_subset_Icc _ _))
  have hU_meas : MeasurableSet (⋃ k ∈ Finset.range K, (S (k + 1) \ S k)) :=
    Finset.measurableSet_biUnion _ hshell_meas
  have hU_int : IntegrableOn F (⋃ k ∈ Finset.range K, (S (k + 1) \ S k)) :=
    integrableOn_finset_iUnion.mpr hshell_int
  have h1_int : IntegrableOn F (majorArcs 1 N) := hF.mono_set (majorArcs_subset_Icc 1 N)
  have hmono := setIntegral_mono_set (h1_int.union hU_int) (Eventually.of_forall hF_nn)
    (Eventually.of_forall hsub)
  have hunion := setIntegral_union_le (measurableSet_majorArcs 1 N) hU_meas h1_int hU_int hF_nn
  have hbi := setIntegral_biUnion_finset_le (Finset.range K) hshell_meas hshell_int hF_nn
  linarith

end DyadicHelpers

/-! ### Error bounds $E_4$ and $E_5$ -/

section ErrorBounds

private lemma norm_majorArcApprox_le_two_mul_local {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcApprox N α‖ ≤ 2 * N := by
  have hNpos : 0 < N := by linarith
  have hq : (1 : ℝ) ≤ (fareyCenter N α).den := by exact_mod_cast (fareyCenter N α).den_pos
  have hden : (1 : ℝ) ≤ 1 + N * |Int.fract α - (fareyCenter N α : ℝ)| := by
    linarith [mul_nonneg hNpos.le (abs_nonneg (Int.fract α - (fareyCenter N α : ℝ)))]
  exact (norm_majorArcApprox_le_on_arc hN α).trans <| by
    calc 2 * (N / (fareyCenter N α).den) / (1 + N * |Int.fract α - (fareyCenter N α : ℝ)|)
        ≤ 2 * (N / 1) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hNpos.le zero_lt_one hq)
            zero_le_two)
          zero_lt_one hden
      _ = 2 * N := by ring

private lemma norm_majorArcDiscrepancy_le_three_mul_local {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcDiscrepancy N α‖ ≤ 3 * N := by
  rw [majorArcDiscrepancy_def]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_abelSqfreeExpSum_le α (by linarith))
    (norm_majorArcApprox_le_two_mul_local hN α)).trans_eq (by ring))

private lemma one_le_sqrt_div_two_mul_rpow_five_two {N : ℝ} (hN : 4 ≤ N) :
    ((1 / 2 : ℝ) * Real.sqrt N) ^ (-5 / 2 : ℝ) ≤ 8 * N ^ (-5 / 4 : ℝ) := by
  have hN_pos : 0 < N := by linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  rw [Real.mul_rpow (by positivity) hsqrt_pos.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hN_pos.le]
  have hexp : (1 / 2 : ℝ) * (-5 / 2 : ℝ) = (-5 / 4 : ℝ) := by norm_num
  have hhalf : (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) ≤ 8 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by ring, Real.rpow_neg zero_le_two, inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (5 / 2 : ℝ) ≤ (3 : ℕ))).trans_eq (by norm_num)
  rw [hexp]
  exact mul_le_mul_of_nonneg_right hhalf (by positivity)

private lemma two_rpow_five_two_le_eight : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (5 / 2 : ℝ) ≤ (3 : ℕ))).trans_eq (by norm_num)

/-- Error-term estimate $E_4$ (`[BP, (42)]`): assuming `GeneralizedRiemannHypothesis`, for
every $\varepsilon > 0$ there exists $C > 0$ such that for all $N \ge 1$,
$$\int_0^1 \|\tilde S^*(\alpha; N)\|^2 \|\Xi(\alpha; N)\|\,d\alpha
  \le C N^{5/4 + \varepsilon}.$$ -/
theorem exists_integral_zero_one_majorArcApprox_sq_mul_discrepancy_le
    (hGRH : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 1 ≤ N →
      ∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖ ≤
        C * N ^ (5 / 4 + ε) := by
  obtain ⟨C₄, hC₄, hS4_full⟩ := exists_integral_zero_one_majorArcApprox_pow_four_le
  obtain ⟨C₄', hC₄', hS4_min⟩ := exists_integral_minorArcs_majorArcApprox_pow_four_le
  obtain ⟨C_M, hC_M, hXi_maj⟩ := exists_integral_majorArcs_majorArcDiscrepancy_sq_le hGRH hε
  obtain ⟨C_01, hC_01, hXi_full⟩ := exists_integral_zero_one_majorArcDiscrepancy_sq_le hGRH hε
  obtain ⟨C_log, hC_log, hlog1⟩ := exists_logScale_pow_le_rpow 1 (half_pos hε)
  let C_big : ℝ :=
    max 768
      (Real.sqrt (8 * C₄' * C_01) + Real.sqrt (C₄ * C_M) + 4 * C_log * Real.sqrt (8 * C₄' * C_M))
  refine ⟨C_big, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {N} hN ↦ ?_⟩
  by_cases hN4 : N < 4
  · have hint := intervalIntegrable_norm_majorArcApprox_sq_mul_norm_majorArcDiscrepancy hN
    have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖ ≤ (768 : ℝ) := fun α _ ↦ by
      have hS := (norm_majorArcApprox_le_two_mul_local hN α).trans (by linarith : 2 * N ≤ 8)
      have hX := (norm_majorArcDiscrepancy_le_three_mul_local hN α).trans
        (by linarith : 3 * N ≤ 12)
      calc ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖
          ≤ 8 ^ 2 * 12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS 2) hX
            (norm_nonneg _) (by positivity)
        _ = 768 := by norm_num
    have hle_768 : ∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖ ≤
        768 := by
      have hbd := intervalIntegral.integral_mono_on zero_le_one hint
        (intervalIntegrable_const (c := (768 : ℝ))) hpt
      simpa using hbd
    have h1_le_N : (1 : ℝ) ≤ N ^ (5 / 4 + ε) := Real.one_le_rpow hN (by linarith)
    calc ∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖
        ≤ 768 := hle_768
      _ ≤ C_big * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ C_big * N ^ (5 / 4 + ε) := mul_le_mul_of_nonneg_left h1_le_N (by positivity)
  · push Not at hN4
    have hN_pos : 0 < N := by linarith
    have hN2 : 2 ≤ N := by linarith
    set Q₁ : ℝ := (1 / 2) * Real.sqrt N
    set K : ℕ := Nat.log 2 ⌊Q₁⌋₊ + 1
    let cap : ℕ → ℝ := fun k ↦ min Q₁ ((2 : ℝ) ^ k)
    obtain ⟨hQ₁, -, hK_le, -, -, hcap_props, hshells⟩ := dyadic_shell_params hN4
    let f : ℝ → ℝ := fun α ↦ ‖majorArcApprox N α‖ ^ 2
    let g : ℝ → ℝ := fun α ↦ ‖majorArcDiscrepancy N α‖
    have hf_nn : ∀ α, 0 ≤ f α := fun _ ↦ by dsimp [f]; positivity
    have hg_nn : ∀ α, 0 ≤ g α := fun _ ↦ by dsimp [g]; positivity
    have hf2_eq : (fun α ↦ f α ^ 2) = fun α ↦ ‖majorArcApprox N α‖ ^ 4 :=
      funext fun α ↦ by dsimp [f]; ring
    have hf2_Icc : IntegrableOn (fun α ↦ f α ^ 2) (Set.Icc 0 1) := by
      rw [hf2_eq]; exact integrableOn_majorArcApprox_norm_pow_four hN
    have hg2_Icc : IntegrableOn (fun α ↦ g α ^ 2) (Set.Icc 0 1) :=
      integrableOn_majorArcDiscrepancy_norm_sq hN
    have hfg_Icc : IntegrableOn (fun α ↦ f α * g α) (Set.Icc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_norm_majorArcApprox_sq_mul_norm_majorArcDiscrepancy hN)).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hf4_full : ∫ α in Set.Icc (0 : ℝ) 1, ‖majorArcApprox N α‖ ^ 4 ≤ C₄ * N ^ 3 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
      exact hS4_full hN2
    have hg2_full : ∫ α in Set.Icc (0 : ℝ) 1, ‖majorArcDiscrepancy N α‖ ^ 2 ≤
        C_01 * N ^ (3 / 4 + ε) := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
      exact hXi_full hN2
    have hpow_min : N ^ (7 / 4 : ℝ) * N ^ (3 / 4 + ε) = N ^ (5 / 2 + ε) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hpow_maj : N ^ 3 * N ^ (ε - 1 / 2) = N ^ (5 / 2 + ε) := by
      rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN_pos]; congr 1; ring
    have hsqrt_pow : Real.sqrt (N ^ (5 / 2 + ε)) = N ^ (5 / 4 + ε / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hpow_le_full : N ^ (5 / 4 + ε / 2) ≤ N ^ (5 / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have hmin_bd : ∫ α in minorArcs Q₁ N, f α * g α ≤
        Real.sqrt (8 * C₄' * C_01) * N ^ (5 / 4 + ε) := by
      have hcs := setIntegral_mul_le_sqrt_mul_sqrt
        (hf2_Icc.mono_set (minorArcs_subset_Icc Q₁ N))
        (hg2_Icc.mono_set (minorArcs_subset_Icc Q₁ N))
        (hfg_Icc.mono_set (minorArcs_subset_Icc Q₁ N))
      have hf_min : ∫ α in minorArcs Q₁ N, f α ^ 2 ≤ 8 * C₄' * N ^ (7 / 4 : ℝ) := by
        rw [hf2_eq]
        calc ∫ α in minorArcs Q₁ N, ‖majorArcApprox N α‖ ^ 4
            ≤ C₄' * N ^ 3 * Q₁ ^ (-5 / 2 : ℝ) := hS4_min hN2 hQ₁ le_rfl
          _ ≤ C₄' * N ^ 3 * (8 * N ^ (-5 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (one_le_sqrt_div_two_mul_rpow_five_two hN4)
                (by positivity)
          _ = 8 * C₄' * (N ^ (3 : ℕ) * N ^ (-5 / 4 : ℝ)) := by ring
          _ = 8 * C₄' * N ^ (7 / 4 : ℝ) := by
              rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN_pos]; congr 2; norm_num
      have hg_min : ∫ α in minorArcs Q₁ N, g α ^ 2 ≤ C_01 * N ^ (3 / 4 + ε) :=
        (setIntegral_mono_set hg2_Icc (Eventually.of_forall fun α ↦ sq_nonneg (g α))
          (Eventually.of_forall (minorArcs_subset_Icc Q₁ N))).trans hg2_full
      calc ∫ α in minorArcs Q₁ N, f α * g α
          ≤ Real.sqrt (∫ α in minorArcs Q₁ N, f α ^ 2) *
              Real.sqrt (∫ α in minorArcs Q₁ N, g α ^ 2) := hcs
        _ ≤ Real.sqrt (8 * C₄' * N ^ (7 / 4 : ℝ)) * Real.sqrt (C_01 * N ^ (3 / 4 + ε)) :=
            mul_le_mul (Real.sqrt_le_sqrt hf_min) (Real.sqrt_le_sqrt hg_min)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((8 * C₄' * C_01) * N ^ (5 / 2 + ε)) := by
            rw [← Real.sqrt_mul (by positivity),
              show (8 * C₄' * N ^ (7 / 4 : ℝ)) * (C_01 * N ^ (3 / 4 + ε)) =
                (8 * C₄' * C_01) * (N ^ (7 / 4 : ℝ) * N ^ (3 / 4 + ε)) by ring, hpow_min]
        _ = Real.sqrt (8 * C₄' * C_01) * N ^ (5 / 4 + ε / 2) := by
            rw [Real.sqrt_mul (by positivity), hsqrt_pow]
        _ ≤ Real.sqrt (8 * C₄' * C_01) * N ^ (5 / 4 + ε) :=
            mul_le_mul_of_nonneg_left hpow_le_full (Real.sqrt_nonneg _)
    have hmaj1_bd : ∫ α in majorArcs 1 N, f α * g α ≤
        Real.sqrt (C₄ * C_M) * N ^ (5 / 4 + ε) := by
      have hcs := setIntegral_mul_le_sqrt_mul_sqrt
        (hf2_Icc.mono_set (majorArcs_subset_Icc 1 N))
        (hg2_Icc.mono_set (majorArcs_subset_Icc 1 N))
        (hfg_Icc.mono_set (majorArcs_subset_Icc 1 N))
      have hf_maj1 : ∫ α in majorArcs 1 N, f α ^ 2 ≤ C₄ * N ^ 3 := by
        rw [hf2_eq]
        exact (setIntegral_mono_set (hf2_eq ▸ hf2_Icc)
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall (majorArcs_subset_Icc 1 N))).trans hf4_full
      have hg_maj1 : ∫ α in majorArcs 1 N, g α ^ 2 ≤ C_M * N ^ (ε - 1 / 2) := by
        simpa using hXi_maj hN2 le_rfl hQ₁
      calc ∫ α in majorArcs 1 N, f α * g α
          ≤ Real.sqrt (∫ α in majorArcs 1 N, f α ^ 2) *
              Real.sqrt (∫ α in majorArcs 1 N, g α ^ 2) := hcs
        _ ≤ Real.sqrt (C₄ * N ^ 3) * Real.sqrt (C_M * N ^ (ε - 1 / 2)) :=
            mul_le_mul (Real.sqrt_le_sqrt hf_maj1) (Real.sqrt_le_sqrt hg_maj1)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((C₄ * C_M) * N ^ (5 / 2 + ε)) := by
            rw [← Real.sqrt_mul (by positivity),
              show (C₄ * N ^ 3) * (C_M * N ^ (ε - 1 / 2)) =
                (C₄ * C_M) * (N ^ 3 * N ^ (ε - 1 / 2)) by ring, hpow_maj]
        _ = Real.sqrt (C₄ * C_M) * N ^ (5 / 4 + ε / 2) := by
            rw [Real.sqrt_mul (by positivity), hsqrt_pow]
        _ ≤ Real.sqrt (C₄ * C_M) * N ^ (5 / 4 + ε) :=
            mul_le_mul_of_nonneg_left hpow_le_full (Real.sqrt_nonneg _)
    have hshell_bd : ∀ k < K,
        ∫ α in majorArcs (cap (k + 1)) N \ majorArcs (cap k) N, f α * g α ≤
          Real.sqrt (8 * C₄' * C_M) * N ^ (5 / 4 + ε / 2) := fun k hk ↦ by
      obtain ⟨hk_ge, hk_leQ, hstep_le⟩ := hcap_props k
      obtain ⟨hk1_ge, hk1_leQ, _⟩ := hcap_props (k + 1)
      obtain ⟨hsub_min, hsub_maj⟩ := hshells k hk
      let A := majorArcs (cap (k + 1)) N \ majorArcs (cap k) N
      have hA_sub : A ⊆ Set.Icc 0 1 := hsub_maj.trans (majorArcs_subset_Icc _ _)
      have hcs := setIntegral_mul_le_sqrt_mul_sqrt
        (hf2_Icc.mono_set hA_sub) (hg2_Icc.mono_set hA_sub) (hfg_Icc.mono_set hA_sub)
      have hf_sh : ∫ α in A, f α ^ 2 ≤ C₄' * N ^ 3 * (cap k) ^ (-5 / 2 : ℝ) := by
        have hmono := setIntegral_mono_set (hf2_Icc.mono_set (minorArcs_subset_Icc (cap k) N))
          (Eventually.of_forall fun α ↦ sq_nonneg (f α)) (Eventually.of_forall hsub_min)
        rw [hf2_eq] at hmono ⊢
        exact hmono.trans (hS4_min hN2 hk_ge hk_leQ)
      have hg_sh : ∫ α in A, g α ^ 2 ≤
          8 * C_M * N ^ (ε - 1 / 2) * (cap k) ^ (5 / 2 : ℝ) := by
        have hmono := setIntegral_mono_set
          (hg2_Icc.mono_set (majorArcs_subset_Icc (cap (k + 1)) N))
          (Eventually.of_forall fun α ↦ sq_nonneg (g α)) (Eventually.of_forall hsub_maj)
        have hmaj := hmono.trans (hXi_maj hN2 hk1_ge hk1_leQ)
        have hcap_pow : (cap (k + 1)) ^ (5 / 2 : ℝ) ≤ 8 * (cap k) ^ (5 / 2 : ℝ) := by
          calc (cap (k + 1)) ^ (5 / 2 : ℝ)
              ≤ (2 * cap k) ^ (5 / 2 : ℝ) :=
                Real.rpow_le_rpow (by linarith) hstep_le (by norm_num)
            _ = (2 : ℝ) ^ (5 / 2 : ℝ) * (cap k) ^ (5 / 2 : ℝ) :=
                Real.mul_rpow zero_le_two (by linarith)
            _ ≤ 8 * (cap k) ^ (5 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right two_rpow_five_two_le_eight (by positivity)
        calc ∫ α in A, g α ^ 2
            ≤ C_M * N ^ (ε - 1 / 2) * (cap (k + 1)) ^ (5 / 2 : ℝ) := hmaj
          _ ≤ C_M * N ^ (ε - 1 / 2) * (8 * (cap k) ^ (5 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcap_pow (by positivity)
          _ = 8 * C_M * N ^ (ε - 1 / 2) * (cap k) ^ (5 / 2 : ℝ) := by ring
      have hcap_cancel : (cap k) ^ (-5 / 2 : ℝ) * (cap k) ^ (5 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      calc ∫ α in A, f α * g α
          ≤ Real.sqrt (∫ α in A, f α ^ 2) * Real.sqrt (∫ α in A, g α ^ 2) := hcs
        _ ≤ Real.sqrt (C₄' * N ^ 3 * (cap k) ^ (-5 / 2 : ℝ)) *
              Real.sqrt (8 * C_M * N ^ (ε - 1 / 2) * (cap k) ^ (5 / 2 : ℝ)) :=
            mul_le_mul (Real.sqrt_le_sqrt hf_sh) (Real.sqrt_le_sqrt hg_sh)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((8 * C₄' * C_M) * N ^ (5 / 2 + ε)) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1
            calc (C₄' * N ^ 3 * (cap k) ^ (-5 / 2 : ℝ)) *
                  (8 * C_M * N ^ (ε - 1 / 2) * (cap k) ^ (5 / 2 : ℝ))
                = (8 * C₄' * C_M) * (N ^ 3 * N ^ (ε - 1 / 2)) *
                    ((cap k) ^ (-5 / 2 : ℝ) * (cap k) ^ (5 / 2 : ℝ)) := by ring
              _ = (8 * C₄' * C_M) * N ^ (5 / 2 + ε) := by rw [hpow_maj, hcap_cancel, mul_one]
        _ = Real.sqrt (8 * C₄' * C_M) * N ^ (5 / 4 + ε / 2) := by
            rw [Real.sqrt_mul (by positivity), hsqrt_pow]
    have hsum_shells :
        ∑ k ∈ Finset.range K,
            ∫ α in majorArcs (cap (k + 1)) N \ majorArcs (cap k) N, f α * g α ≤
          4 * C_log * Real.sqrt (8 * C₄' * C_M) * N ^ (5 / 4 + ε) := by
      have hK_rpow : (K : ℝ) ≤ 4 * C_log * N ^ (ε / 2) := by
        have hlog_N : logScale N ≤ C_log * N ^ (ε / 2) := by simpa using hlog1 hN2
        linarith
      calc ∑ k ∈ Finset.range K,
            ∫ α in majorArcs (cap (k + 1)) N \ majorArcs (cap k) N, f α * g α
          ≤ ∑ _k ∈ Finset.range K, Real.sqrt (8 * C₄' * C_M) * N ^ (5 / 4 + ε / 2) :=
            Finset.sum_le_sum fun k hk ↦ hshell_bd k (Finset.mem_range.mp hk)
        _ = (K : ℝ) * (Real.sqrt (8 * C₄' * C_M) * N ^ (5 / 4 + ε / 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * C_log * N ^ (ε / 2)) * (Real.sqrt (8 * C₄' * C_M) * N ^ (5 / 4 + ε / 2)) :=
            mul_le_mul_of_nonneg_right hK_rpow (by positivity)
        _ = 4 * C_log * Real.sqrt (8 * C₄' * C_M) * (N ^ (ε / 2) * N ^ (5 / 4 + ε / 2)) := by
            ring
        _ = 4 * C_log * Real.sqrt (8 * C₄' * C_M) * N ^ (5 / 4 + ε) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hsplit_01 := setIntegral_zero_one_eq_majorArcs_add_minorArcs (Q := Q₁) (N := N) hfg_Icc
    have hsplit_maj := setIntegral_majorArcs_cap_le hN4 hfg_Icc
      (fun α ↦ mul_nonneg (hf_nn α) (hg_nn α))
    dsimp [f, g] at hsplit_01 hsplit_maj hmin_bd hmaj1_bd hsum_shells
    calc ∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖
        = (∫ α in majorArcs Q₁ N, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖) +
            ∫ α in minorArcs Q₁ N, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖ :=
          hsplit_01
      _ ≤ (Real.sqrt (8 * C₄' * C_01) + Real.sqrt (C₄ * C_M) +
            4 * C_log * Real.sqrt (8 * C₄' * C_M)) * N ^ (5 / 4 + ε) := by
          linarith
      _ ≤ C_big * N ^ (5 / 4 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Error-term estimate $E_5$: assuming `GeneralizedRiemannHypothesis`, for every
$\varepsilon > 0$ there exists $C > 0$ such that for all $N \ge 1$,
$$\int_0^1 \|\Xi(\alpha; N)\|^3\,d\alpha \le C N^{5/4 + \varepsilon}.$$ -/
theorem exists_integral_zero_one_majorArcDiscrepancy_cube_le
    (hGRH : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 1 ≤ N →
      ∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 3 ≤ C * N ^ (5 / 4 + ε) := by
  obtain ⟨C_sup, hC_sup, hXi_sup⟩ := exists_majorArcDiscrepancy_minorArcs_pointwise_bound
  obtain ⟨C_M, hC_M, hXi_maj⟩ :=
    exists_integral_majorArcs_majorArcDiscrepancy_sq_le hGRH (half_pos hε)
  obtain ⟨C_01, hC_01, hXi_full⟩ :=
    exists_integral_zero_one_majorArcDiscrepancy_sq_le hGRH (half_pos hε)
  obtain ⟨C_log, hC_log, hlog6⟩ := exists_logScale_pow_le_rpow 6 (half_pos hε)
  let C_big : ℝ :=
    max 1728 (2 * C_sup * C_01 * C_log + 3 * C_M + 32 * C_sup * C_M * C_log)
  refine ⟨C_big, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {N} hN ↦ ?_⟩
  by_cases hN4 : N < 4
  · have hint := intervalIntegrable_norm_majorArcDiscrepancy_cube hN
    have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖majorArcDiscrepancy N α‖ ^ 3 ≤ (1728 : ℝ) :=
      fun α _ ↦ by
        have hX := (norm_majorArcDiscrepancy_le_three_mul_local hN α).trans
          (by linarith : 3 * N ≤ 12)
        exact (pow_le_pow_left₀ (norm_nonneg _) hX 3).trans_eq (by norm_num)
    have hle_1728 : ∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 3 ≤ 1728 := by
      have hbd := intervalIntegral.integral_mono_on zero_le_one hint
        (intervalIntegrable_const (c := (1728 : ℝ))) hpt
      simpa using hbd
    have h1_le_N : (1 : ℝ) ≤ N ^ (5 / 4 + ε) := Real.one_le_rpow hN (by linarith)
    calc ∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 3
        ≤ 1728 := hle_1728
      _ ≤ C_big * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ C_big * N ^ (5 / 4 + ε) := mul_le_mul_of_nonneg_left h1_le_N (by positivity)
  · push Not at hN4
    have hN_pos : 0 < N := by linarith
    have hN2 : 2 ≤ N := by linarith
    have hL1 : 1 ≤ logScale N := one_le_logScale hN2
    have hL5_le_L6 : logScale N ^ 5 ≤ logScale N ^ 6 :=
      pow_le_pow_right₀ hL1 (by decide)
    have hL6_bd : logScale N ^ 6 ≤ C_log * N ^ (ε / 2) := hlog6 hN2
    have hL5_bd : logScale N ^ 5 ≤ C_log * N ^ (ε / 2) := hL5_le_L6.trans hL6_bd
    set Q₁ : ℝ := (1 / 2) * Real.sqrt N
    set K : ℕ := Nat.log 2 ⌊Q₁⌋₊ + 1
    let cap : ℕ → ℝ := fun k ↦ min Q₁ ((2 : ℝ) ^ k)
    obtain ⟨hQ₁, -, hK_le, -, -, hcap_props, hshells⟩ := dyadic_shell_params hN4
    let g : ℝ → ℝ := fun α ↦ ‖majorArcDiscrepancy N α‖
    have hg_nn : ∀ α, 0 ≤ g α := fun _ ↦ by dsimp [g]; positivity
    have hg2_Icc : IntegrableOn (fun α ↦ g α ^ 2) (Set.Icc 0 1) :=
      integrableOn_majorArcDiscrepancy_norm_sq hN
    have hg3_Icc : IntegrableOn (fun α ↦ g α ^ 3) (Set.Icc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_norm_majorArcDiscrepancy_cube hN)).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hg2_full : ∫ α in Set.Icc (0 : ℝ) 1, g α ^ 2 ≤ C_01 * N ^ (3 / 4 + ε / 2) := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
      exact hXi_full hN2
    have hmin_bd : ∫ α in minorArcs Q₁ N, g α ^ 3 ≤
        2 * C_sup * C_01 * C_log * N ^ (5 / 4 + ε) := by
      have hsup_bd : ∀ α ∈ minorArcs Q₁ N, g α ^ 3 ≤
          (2 * C_sup * N ^ (1 / 2 : ℝ) * logScale N ^ 5) * g α ^ 2 := fun α hα ↦ by
        have h1 := hXi_sup hN2 hQ₁ le_rfl α hα
        have hNQ₁ : N / Q₁ = 2 * N ^ (1 / 2 : ℝ) := by
          dsimp [Q₁]
          rw [Real.sqrt_eq_rpow,
            show N / ((1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) =
              2 * (N ^ (1 : ℝ) / N ^ (1 / 2 : ℝ)) by rw [Real.rpow_one]; ring,
            ← Real.rpow_sub hN_pos]
          congr 2; norm_num
        rw [hNQ₁] at h1
        have h1' : g α ≤ 2 * C_sup * N ^ (1 / 2 : ℝ) * logScale N ^ 5 := by
          simpa [g, mul_assoc, mul_left_comm, mul_comm] using h1
        calc g α ^ 3 = g α * g α ^ 2 := by ring
          _ ≤ (2 * C_sup * N ^ (1 / 2 : ℝ) * logScale N ^ 5) * g α ^ 2 :=
              mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
      have hint_mono := setIntegral_mono_on (hg3_Icc.mono_set (minorArcs_subset_Icc Q₁ N))
        ((hg2_Icc.mono_set (minorArcs_subset_Icc Q₁ N)).const_mul
          (2 * C_sup * N ^ (1 / 2 : ℝ) * logScale N ^ 5))
        (measurableSet_minorArcs Q₁ N) hsup_bd
      rw [integral_const_mul] at hint_mono
      have h2_min : ∫ α in minorArcs Q₁ N, g α ^ 2 ≤ C_01 * N ^ (3 / 4 + ε / 2) :=
        (setIntegral_mono_set hg2_Icc (Eventually.of_forall fun α ↦ sq_nonneg (g α))
          (Eventually.of_forall (minorArcs_subset_Icc Q₁ N))).trans hg2_full
      calc ∫ α in minorArcs Q₁ N, g α ^ 3
          ≤ (2 * C_sup * N ^ (1 / 2 : ℝ) * logScale N ^ 5) *
              (C_01 * N ^ (3 / 4 + ε / 2)) :=
            hint_mono.trans (mul_le_mul_of_nonneg_left h2_min (by positivity))
        _ ≤ (2 * C_sup * N ^ (1 / 2 : ℝ) * (C_log * N ^ (ε / 2))) *
              (C_01 * N ^ (3 / 4 + ε / 2)) := by
            gcongr
        _ = 2 * C_sup * C_01 * C_log *
              (N ^ (1 / 2 : ℝ) * N ^ (3 / 4 + ε / 2) * N ^ (ε / 2)) := by ring
        _ = 2 * C_sup * C_01 * C_log * N ^ (5 / 4 + ε) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
    have hmaj1_bd : ∫ α in majorArcs 1 N, g α ^ 3 ≤ 3 * C_M * N ^ (5 / 4 + ε) := by
      have hsup_bd : ∀ α ∈ majorArcs 1 N, g α ^ 3 ≤ (3 * N) * g α ^ 2 := fun α _ ↦ by
        calc g α ^ 3 = g α * g α ^ 2 := by ring
          _ ≤ (3 * N) * g α ^ 2 :=
              mul_le_mul_of_nonneg_right (norm_majorArcDiscrepancy_le_three_mul_local hN α)
                (sq_nonneg _)
      have hint_mono := setIntegral_mono_on (hg3_Icc.mono_set (majorArcs_subset_Icc 1 N))
        ((hg2_Icc.mono_set (majorArcs_subset_Icc 1 N)).const_mul (3 * N))
        (measurableSet_majorArcs 1 N) hsup_bd
      rw [integral_const_mul] at hint_mono
      have h2_maj1 : ∫ α in majorArcs 1 N, g α ^ 2 ≤ C_M * N ^ (ε / 2 - 1 / 2) := by
        simpa using hXi_maj hN2 le_rfl hQ₁
      have hpow_le : N * N ^ (ε / 2 - 1 / 2) ≤ N ^ (5 / 4 + ε) := by
        rw [show N * N ^ (ε / 2 - 1 / 2) = N ^ (1 : ℝ) * N ^ (ε / 2 - 1 / 2) by
          rw [Real.rpow_one], ← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      calc ∫ α in majorArcs 1 N, g α ^ 3
          ≤ (3 * N) * (C_M * N ^ (ε / 2 - 1 / 2)) :=
            hint_mono.trans (mul_le_mul_of_nonneg_left h2_maj1 (by positivity))
        _ = 3 * C_M * (N * N ^ (ε / 2 - 1 / 2)) := by ring
        _ ≤ 3 * C_M * N ^ (5 / 4 + ε) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hshell_bd : ∀ k < K,
        ∫ α in majorArcs (cap (k + 1)) N \ majorArcs (cap k) N, g α ^ 3 ≤
          8 * C_sup * C_M * logScale N ^ 5 * N ^ (5 / 4 + ε / 2) := fun k hk ↦ by
      obtain ⟨hk_ge, hk_leQ, hstep_le⟩ := hcap_props k
      obtain ⟨hk1_ge, hk1_leQ, _⟩ := hcap_props (k + 1)
      obtain ⟨hsub_min, hsub_maj⟩ := hshells k hk
      let A := majorArcs (cap (k + 1)) N \ majorArcs (cap k) N
      have hA_meas : MeasurableSet A :=
        (measurableSet_majorArcs _ _).diff (measurableSet_majorArcs _ _)
      have hA_sub : A ⊆ Set.Icc 0 1 := hsub_maj.trans (majorArcs_subset_Icc _ _)
      have hsup_bd : ∀ α ∈ A, g α ^ 3 ≤ (C_sup * (N / cap k) * logScale N ^ 5) * g α ^ 2 :=
        fun α hα ↦ by
          calc g α ^ 3 = g α * g α ^ 2 := by ring
            _ ≤ (C_sup * (N / cap k) * logScale N ^ 5) * g α ^ 2 :=
                mul_le_mul_of_nonneg_right (hXi_sup hN2 hk_ge hk_leQ α (hsub_min hα))
                  (sq_nonneg _)
      have hint_mono := setIntegral_mono_on (hg3_Icc.mono_set hA_sub)
        ((hg2_Icc.mono_set hA_sub).const_mul (C_sup * (N / cap k) * logScale N ^ 5))
        hA_meas hsup_bd
      rw [integral_const_mul] at hint_mono
      have hg_sh : ∫ α in A, g α ^ 2 ≤
          8 * C_M * N ^ (ε / 2 - 1 / 2) * (cap k) ^ (5 / 2 : ℝ) := by
        have hmono := setIntegral_mono_set
          (hg2_Icc.mono_set (majorArcs_subset_Icc (cap (k + 1)) N))
          (Eventually.of_forall fun α ↦ sq_nonneg (g α)) (Eventually.of_forall hsub_maj)
        have hmaj := hmono.trans (hXi_maj hN2 hk1_ge hk1_leQ)
        have hcap_pow : (cap (k + 1)) ^ (5 / 2 : ℝ) ≤ 8 * (cap k) ^ (5 / 2 : ℝ) := by
          calc (cap (k + 1)) ^ (5 / 2 : ℝ)
              ≤ (2 * cap k) ^ (5 / 2 : ℝ) :=
                Real.rpow_le_rpow (by linarith) hstep_le (by norm_num)
            _ = (2 : ℝ) ^ (5 / 2 : ℝ) * (cap k) ^ (5 / 2 : ℝ) :=
                Real.mul_rpow zero_le_two (by linarith)
            _ ≤ 8 * (cap k) ^ (5 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right two_rpow_five_two_le_eight (by positivity)
        calc ∫ α in A, g α ^ 2
            ≤ C_M * N ^ (ε / 2 - 1 / 2) * (cap (k + 1)) ^ (5 / 2 : ℝ) := hmaj
          _ ≤ C_M * N ^ (ε / 2 - 1 / 2) * (8 * (cap k) ^ (5 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcap_pow (by positivity)
          _ = 8 * C_M * N ^ (ε / 2 - 1 / 2) * (cap k) ^ (5 / 2 : ℝ) := by ring
      have hcap_rpow : (cap k)⁻¹ * (cap k) ^ (5 / 2 : ℝ) ≤ N ^ (3 / 4 : ℝ) := by
        have hk_pos : 0 < cap k := by linarith
        rw [← Real.rpow_neg_one (cap k), ← Real.rpow_add hk_pos,
          show (-1 : ℝ) + 5 / 2 = 3 / 2 by norm_num]
        have hcap_sqrt : cap k ≤ N ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact hk_leQ.trans (by linarith [Real.sqrt_nonneg N])
        calc (cap k) ^ (3 / 2 : ℝ)
            ≤ (N ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow hk_pos.le hcap_sqrt (by norm_num)
          _ = N ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_mul hN_pos.le]; congr 1; norm_num
      have hN_pow : N * N ^ (ε / 2 - 1 / 2) * N ^ (3 / 4 : ℝ) = N ^ (5 / 4 + ε / 2) := by
        rw [show N * N ^ (ε / 2 - 1 / 2) * N ^ (3 / 4 : ℝ) =
          N ^ (1 : ℝ) * N ^ (ε / 2 - 1 / 2) * N ^ (3 / 4 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 1; ring
      calc ∫ α in A, g α ^ 3
          ≤ (C_sup * (N / cap k) * logScale N ^ 5) *
              (8 * C_M * N ^ (ε / 2 - 1 / 2) * (cap k) ^ (5 / 2 : ℝ)) :=
            hint_mono.trans (mul_le_mul_of_nonneg_left hg_sh (by positivity))
        _ = 8 * C_sup * C_M * logScale N ^ 5 *
              (N * N ^ (ε / 2 - 1 / 2) * ((cap k)⁻¹ * (cap k) ^ (5 / 2 : ℝ))) := by ring
        _ ≤ 8 * C_sup * C_M * logScale N ^ 5 * (N * N ^ (ε / 2 - 1 / 2) * N ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap_rpow (by positivity))
              (by positivity)
        _ = 8 * C_sup * C_M * logScale N ^ 5 * N ^ (5 / 4 + ε / 2) := by rw [hN_pow]
    have hsum_shells :
        ∑ k ∈ Finset.range K,
            ∫ α in majorArcs (cap (k + 1)) N \ majorArcs (cap k) N, g α ^ 3 ≤
          32 * C_sup * C_M * C_log * N ^ (5 / 4 + ε) := by
      calc ∑ k ∈ Finset.range K,
            ∫ α in majorArcs (cap (k + 1)) N \ majorArcs (cap k) N, g α ^ 3
          ≤ ∑ _k ∈ Finset.range K,
              8 * C_sup * C_M * logScale N ^ 5 * N ^ (5 / 4 + ε / 2) :=
            Finset.sum_le_sum fun k hk ↦ hshell_bd k (Finset.mem_range.mp hk)
        _ = (K : ℝ) * (8 * C_sup * C_M * logScale N ^ 5 * N ^ (5 / 4 + ε / 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * logScale N) * (8 * C_sup * C_M * logScale N ^ 5 * N ^ (5 / 4 + ε / 2)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 32 * C_sup * C_M * (logScale N ^ 6 * N ^ (5 / 4 + ε / 2)) := by ring
        _ ≤ 32 * C_sup * C_M * ((C_log * N ^ (ε / 2)) * N ^ (5 / 4 + ε / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hL6_bd (by positivity)) (by positivity)
        _ = 32 * C_sup * C_M * C_log * (N ^ (ε / 2) * N ^ (5 / 4 + ε / 2)) := by ring
        _ = 32 * C_sup * C_M * C_log * N ^ (5 / 4 + ε) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hsplit_01 := setIntegral_zero_one_eq_majorArcs_add_minorArcs (Q := Q₁) (N := N) hg3_Icc
    have hsplit_maj := setIntegral_majorArcs_cap_le hN4 hg3_Icc
      (fun α ↦ pow_nonneg (hg_nn α) 3)
    dsimp [g] at hsplit_01 hsplit_maj hmin_bd hmaj1_bd hsum_shells
    calc ∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 3
        = (∫ α in majorArcs Q₁ N, ‖majorArcDiscrepancy N α‖ ^ 3) +
            ∫ α in minorArcs Q₁ N, ‖majorArcDiscrepancy N α‖ ^ 3 := hsplit_01
      _ ≤ (2 * C_sup * C_01 * C_log + 3 * C_M + 32 * C_sup * C_M * C_log) *
            N ^ (5 / 4 + ε) := by linarith
      _ ≤ C_big * N ^ (5 / 4 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ErrorBounds

/-! ### Main ternary asymptotic (`cor:r3`, `eq:r3`) and non-vacuity checks -/

section MainCorollary

/-- Conditional asymptotic for the number $r_3(N)$ of representations of a positive integer
$N \ge 1$ as a sum of three squarefree positive integers (`cor:r3`, `eq:r3`): assuming
`GeneralizedRiemannHypothesis`, for every $\varepsilon > 0$ there exists $C > 0$ such that
$$\left|r_3(N) - \frac{1}{2}\left(\frac{6}{\pi^2}\right)^3 \mathfrak{S}_3(N) N^2\right|
  \le C N^{5/4 + \varepsilon}.$$ -/
theorem exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh
    (hGRH : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      |(sqfreeRepCount 3 N : ℝ) -
          (1 / 2) * (6 / Real.pi ^ 2) ^ 3 * singularSeriesThree N * (N : ℝ) ^ 2| ≤
        C * (N : ℝ) ^ (5 / 4 + ε) := by
  obtain ⟨C_main, hC_main, hmain⟩ :=
    exists_integral_majorArcApprox_cube_sub_singularSeriesThree_le
  obtain ⟨C_4, hC_4, hE4⟩ :=
    exists_integral_zero_one_majorArcApprox_sq_mul_discrepancy_le hGRH hε
  obtain ⟨C_5, hC_5, hE5⟩ := exists_integral_zero_one_majorArcDiscrepancy_cube_le hGRH hε
  refine ⟨Real.exp 1 * (5 * C_4 + 4 * C_5 + C_main), by positivity, fun {N} hN ↦ ?_⟩
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let M : ℝ := (1 / 2) * (6 / Real.pi ^ 2) ^ 3 * singularSeriesThree N * (N : ℝ) ^ 2
  let I_approx : ℂ := ∫ α in (0 : ℝ)..1, majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N)
  have hM_eq : Real.exp (-1) * M =
      (N : ℝ) ^ 2 / (2 * Real.exp 1) * (6 / Real.pi ^ 2) ^ 3 * singularSeriesThree N := by
    dsimp [M]; rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
  have hred := norm_exp_neg_one_mul_sqfreeRepCount_three_sub_majorArcApprox_le hN
  have hm := hmain hN
  have he4 := hE4 hNR
  have he5 := hE5 hNR
  have hrpow : (N : ℝ) ^ (5 / 4 : ℝ) ≤ (N : ℝ) ^ (5 / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  have htri : ‖(Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) -
        ((Real.exp (-1) * M : ℝ) : ℂ)‖ ≤
      (5 * C_4 + 4 * C_5 + C_main) * (N : ℝ) ^ (5 / 4 + ε) := by
    have hsplit : (Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) -
          ((Real.exp (-1) * M : ℝ) : ℂ) =
        ((Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) - I_approx) +
          (I_approx - ((Real.exp (-1) * M : ℝ) : ℂ)) := by ring
    have h2 : ‖I_approx - ((Real.exp (-1) * M : ℝ) : ℂ)‖ ≤ C_main * (N : ℝ) ^ (5 / 4 + ε) := by
      rw [hM_eq]
      exact hm.trans (mul_le_mul_of_nonneg_left hrpow hC_main.le)
    have h3 : ‖(Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) - I_approx‖ ≤
        5 * C_4 * (N : ℝ) ^ (5 / 4 + ε) + 4 * C_5 * (N : ℝ) ^ (5 / 4 + ε) := by
      calc ‖(Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) - I_approx‖
          ≤ 5 * (∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖) +
              4 * (∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 3) := hred
        _ ≤ 5 * (C_4 * (N : ℝ) ^ (5 / 4 + ε)) + 4 * (C_5 * (N : ℝ) ^ (5 / 4 + ε)) := by gcongr
        _ = 5 * C_4 * (N : ℝ) ^ (5 / 4 + ε) + 4 * C_5 * (N : ℝ) ^ (5 / 4 + ε) := by ring
    calc ‖(Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) - ((Real.exp (-1) * M : ℝ) : ℂ)‖
        ≤ ‖(Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) - I_approx‖ +
            ‖I_approx - ((Real.exp (-1) * M : ℝ) : ℂ)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (5 * C_4 * (N : ℝ) ^ (5 / 4 + ε) + 4 * C_5 * (N : ℝ) ^ (5 / 4 + ε)) +
            C_main * (N : ℝ) ^ (5 / 4 + ε) := add_le_add h3 h2
      _ = (5 * C_4 + 4 * C_5 + C_main) * (N : ℝ) ^ (5 / 4 + ε) := by ring
  have hnorm_lhs : ‖(Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) -
        ((Real.exp (-1) * M : ℝ) : ℂ)‖ =
      Real.exp (-1) * |(sqfreeRepCount 3 N : ℝ) - M| := by
    rw [show (Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) - ((Real.exp (-1) * M : ℝ) : ℂ) =
      ((Real.exp (-1) * ((sqfreeRepCount 3 N : ℝ) - M) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-1))]
  rw [hnorm_lhs] at htri
  have hexp_mul := mul_le_mul_of_nonneg_left htri (Real.exp_pos 1).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hexp_mul
  simpa [M, mul_assoc] using hexp_mul

/-- Ternary squarefree asymptotic (`cor:r3`, `eq:r3`) obtained by discharging
`exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh` with the registered Dirichlet `GRH`
megatheorem `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem exists_sqfreeRepCount_three_sub_mainTerm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      |(sqfreeRepCount 3 N : ℝ) -
          (1 / 2) * (6 / Real.pi ^ 2) ^ 3 * singularSeriesThree N * (N : ℝ) ^ 2| ≤
        C * (N : ℝ) ^ (5 / 4 + ε) :=
  exists_sqfreeRepCount_three_sub_mainTerm_le_of_grh
    PaperLib.DirichletCharacter.generalizedRiemannHypothesis hε

/-- Benchmark check: $3 = 1 + 1 + 1$ is the unique ordered representation of $3$ as a sum of
three squarefree positive integers, so $r_3(3) = 1$. -/
theorem sqfreeRepCount_three_three : sqfreeRepCount 3 3 = 1 := by
  rw [sqfreeRepCount_eq_card_filter, Finset.card_eq_one]
  refine ⟨fun _ ↦ 1, ?_⟩
  ext n
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hsum, _⟩
    have hsum3 : n 0 + n 1 + n 2 = 3 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have h0 := (hn 0).1
    have h1 := (hn 1).1
    have h2 := (hn 2).1
    have hn0 : n 0 = 1 := by omega
    have hn1 : n 1 = 1 := by omega
    have hn2 : n 2 = 1 := by omega
    ext i
    fin_cases i <;> simp [hn0, hn1, hn2]
  · rintro rfl
    refine ⟨fun _ ↦ by norm_num, by simp, fun _ ↦ squarefree_one⟩

/-- Joint non-vacuity witness for the parameters and singular series of `cor:r3` at $N = 3$. -/
theorem cor_r3_params_nonempty : 0 < (1 / 2 : ℝ) ∧ 1 ≤ (3 : ℕ) ∧ 0 < singularSeriesThree 3 :=
  ⟨by norm_num, by decide, singularSeriesThree_pos 3⟩

end MainCorollary

end Papers.arxiv_2609_03961
