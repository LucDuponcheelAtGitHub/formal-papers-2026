module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.RandomCertificates
public import Papers.arxiv_2608_18048.SemirandomRefutation

import Mathlib.Probability.Independence.Integration

/-!
# Sherali–Adams Refutation of Random $k$-XOR (Theorem 3.4), Theorem 1.5, and Non-Vacuity

This module completes the formalization of `arXiv:2608.18048v1` under standard Lean axioms:

1. **Theorem 3.4**: `randomRefutationRoundsBound` and
   `random_xor_refutation_whp` combine Lemma 3.7 (`exists_random_spectral_certificate_whp`),
   Lemma 3.10 (`random_xor_refutation_of_certificate`), relative Binomial Chernoff bounds for
   the last-coordinate slices $|\mathcal{H}_i|$, and the $n$-independent locality bound
   `os19PosLocality_le_const_of_int`.
2. **Theorem 1.5 (Section 1 main application)**: `sherali_adams_refutation_random_and_semirandom`
   packages Theorems 3.4 and 4.2 in a single headline theorem.
3. **Joint non-vacuity witnesses**: `nonvacuity_random_and_semirandom_models` constructs
   non-degenerate intended-domain witnesses (`k = 3, n = 2`, nonempty clause sets, genuine
   probability models, regular partitions, and induced $2$-XOR instances) satisfying the
   paper's core structures and predicates.

## Main declarations

- `randomRefutationRoundsBound`, `random_xor_refutation_whp`.
- `sherali_adams_refutation_random_and_semirandom`.
- `nonvacuity_random_and_semirandom_models`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Section 1, Theorem 1.5 (lines 310–311): `sherali_adams_refutation_random_and_semirandom`.
  - Section 3, Theorem 3.4 (lines 432–434, 481–483):
    `randomRefutationRoundsBound`, `random_xor_refutation_whp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory Cslib.BitString
open scoped BigOperators ENNReal NNReal

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Relative Binomial Chernoff Bounds for Slice Concentration -/

private lemma exp_le_quad_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 3) (by rw [abs_of_nonneg hx0]; linarith)
  have h' : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (4 / (6 * 3)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have habs := (abs_le.mp h').2
  have hx3 : |x| ^ 3 ≤ x ^ 2 / 4 := by
    rw [abs_of_nonneg hx0]; nlinarith [sq_nonneg x]
  have h1 : Real.exp x - (1 + x + x ^ 2 / 2) ≤ x ^ 2 / 2 := by
    have hmul : |x| ^ 3 * (4 / (6 * 3) : ℝ) ≤ x ^ 2 / 2 := by nlinarith [abs_nonneg x]
    linarith
  linarith

private lemma exp_neg_le_quad_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have h := Real.exp_bound (x := -x) (n := 3) (by rw [abs_neg, abs_of_nonneg hx0]; linarith)
  have h' : |Real.exp (-x) - (1 + -x + x ^ 2 / 2)| ≤ |x| ^ 3 * (4 / (6 * 3)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have habs := (abs_le.mp h').2
  have hx3 : |x| ^ 3 ≤ x ^ 2 / 4 := by
    rw [abs_of_nonneg hx0]; nlinarith [sq_nonneg x]
  have h1 : Real.exp (-x) - (1 + -x + x ^ 2 / 2) ≤ x ^ 2 / 2 := by
    have hmul : |x| ^ 3 * (4 / (6 * 3) : ℝ) ≤ x ^ 2 / 2 := by nlinarith [abs_nonneg x]
    linarith
  linarith

private lemma chernoff_bernoulli_upper_rel {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hbdd : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) {μ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hmean : (∑ i : ι, ∫ ω, X i ω ∂P) = μ) :
    P.real {ω | (1 + ε) * μ ≤ ∑ i : ι, X i ω} ≤ Real.exp (-(ε ^ 2 / 4) * μ) := by
  let t : ℝ := ε / 2
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ 1 / 4 := by dsimp only [t]; linarith
  have hExp_int : ∀ i, Integrable (fun ω ↦ Real.exp (t * X i ω)) P := fun i ↦
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmeas i)))).aestronglyMeasurable
      (Real.exp t) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_of_le_one_right ht0 (hbdd i ω).2))
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd i ω).1]; exact (hbdd i ω).2)
  have hmgf_i : ∀ i, ∫ ω, Real.exp (t * X i ω) ∂P ≤ Real.exp ((t + t ^ 2) * (∫ ω, X i ω ∂P)) :=
    fun i ↦ by
    have hpt : ∀ ω, Real.exp (t * X i ω) ≤ 1 + (t + t ^ 2) * X i ω := fun ω ↦ by
      have h1 := exp_le_quad_small (mul_nonneg ht0 (hbdd i ω).1) (by nlinarith [(hbdd i ω).2])
      have hsq : (t * X i ω) ^ 2 ≤ t ^ 2 * X i ω := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [(hbdd i ω).1,
          (hbdd i ω).2]) (sq_nonneg t)
      linarith
    have h1 := integral_mono (hExp_int i) ((integrable_const _).add ((hX_int i).const_mul _)) hpt
    have h2 : ∫ ω, (1 + (t + t ^ 2) * X i ω) ∂P = 1 + (t + t ^ 2) * ∫ ω, X i ω ∂P := by
      rw [integral_add (integrable_const _) ((hX_int i).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    exact (h1.trans_eq h2).trans <| by
      have := Real.add_one_le_exp ((t + t ^ 2) * ∫ ω, X i ω ∂P)
      linarith
  have hind_exp : iIndepFun (fun i ω ↦ Real.exp (t * X i ω)) P :=
    hIndep.comp (fun _ x ↦ Real.exp (t * x))
      (fun _ ↦ Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hprod_le : ∫ ω, (∏ i : ι, Real.exp (t * X i ω)) ∂P ≤ Real.exp ((t + t ^ 2) * μ) := by
    rw [hind_exp.integral_fun_prod_eq_prod_integral (fun i ↦ (hExp_int i).aestronglyMeasurable)]
    calc (∏ i : ι, ∫ ω, Real.exp (t * X i ω) ∂P)
        ≤ ∏ i : ι, Real.exp ((t + t ^ 2) * ∫ ω, X i ω ∂P) :=
          Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun i _ ↦ hmgf_i i)
      _ = Real.exp ((t + t ^ 2) * μ) := by rw [← Real.exp_sum, ← Finset.mul_sum, hmean]
  have hprod_int : Integrable (fun ω ↦ ∏ i : ι, Real.exp (t * X i ω)) P :=
    Integrable.of_bound
      (by
        have hprod := Finset.aemeasurable_prod Finset.univ fun i _ ↦ (hExp_int i).aemeasurable
        convert hprod.aestronglyMeasurable using 1; ext ω; simp)
      (Real.exp ((Fintype.card ι : ℝ) * t))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        calc (∑ i : ι, t * X i ω) ≤ ∑ _i : ι, t :=
          Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right ht0 (hbdd i ω).2
          _ = (Fintype.card ι : ℝ) * t := by simp)
  have hmarkov : Real.exp (t * (1 + ε) * μ) * P.real {ω | (1 + ε) * μ ≤ ∑ i : ι, X i ω} ≤
      ∫ ω, (∏ i : ι, Real.exp (t * X i ω)) ∂P := by
    have hsub : {ω | (1 + ε) * μ ≤ ∑ i : ι, X i ω} ⊆
        {ω | Real.exp (t * (1 + ε) * μ) ≤ ∏ i : ι, Real.exp (t * X i ω)} := by
      intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hω ht0)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        hprod_int (Real.exp (t * (1 + ε) * μ)))
  have hdiv := (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hprod_le)
  exact hdiv.trans_eq (by rw [← Real.exp_sub]; congr 1; dsimp only [t]; ring)

private lemma chernoff_bernoulli_lower_rel {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hbdd : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) {μ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hmean : (∑ i : ι, ∫ ω, X i ω ∂P) = μ) :
    P.real {ω | ∑ i : ι, X i ω ≤ (1 - ε) * μ} ≤ Real.exp (-(ε ^ 2 / 4) * μ) := by
  let t : ℝ := ε / 2
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ 1 / 4 := by dsimp only [t]; linarith
  have hExp_int : ∀ i, Integrable (fun ω ↦ Real.exp (-(t * X i ω))) P := fun i ↦
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmeas i)).neg)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ht0 (hbdd i ω).1]))
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd i ω).1]; exact (hbdd i ω).2)
  have hmgf_i : ∀ i, ∫ ω, Real.exp (-(t * X i ω)) ∂P ≤ Real.exp (-(t - t ^ 2) * (∫ ω, X i ω ∂P)) :=
    fun i ↦ by
    have hpt : ∀ ω, Real.exp (-(t * X i ω)) ≤ 1 - (t - t ^ 2) * X i ω := fun ω ↦ by
      have h1 := exp_neg_le_quad_small (mul_nonneg ht0 (hbdd i ω).1) (by nlinarith [(hbdd i ω).2])
      have hsq : (t * X i ω) ^ 2 ≤ t ^ 2 * X i ω := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [(hbdd i ω).1,
          (hbdd i ω).2]) (sq_nonneg t)
      linarith
    have h1 := integral_mono (hExp_int i) ((integrable_const _).sub ((hX_int i).const_mul _)) hpt
    have h2 : ∫ ω, (1 - (t - t ^ 2) * X i ω) ∂P = 1 - (t - t ^ 2) * ∫ ω, X i ω ∂P := by
      rw [integral_sub (integrable_const _) ((hX_int i).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    exact (h1.trans_eq h2).trans <| by
      have := Real.add_one_le_exp (-(t - t ^ 2) * ∫ ω, X i ω ∂P)
      linarith
  have hind_exp : iIndepFun (fun i ω ↦ Real.exp (-(t * X i ω))) P :=
    hIndep.comp (fun _ x ↦ Real.exp (-(t * x)))
      (fun _ ↦ Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)
  have hprod_le : ∫ ω, (∏ i : ι, Real.exp (-(t * X i ω))) ∂P ≤ Real.exp (-(t - t ^ 2) * μ) := by
    rw [hind_exp.integral_fun_prod_eq_prod_integral (fun i ↦ (hExp_int i).aestronglyMeasurable)]
    calc (∏ i : ι, ∫ ω, Real.exp (-(t * X i ω)) ∂P)
        ≤ ∏ i : ι, Real.exp (-(t - t ^ 2) * ∫ ω, X i ω ∂P) :=
          Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun i _ ↦ hmgf_i i)
      _ = Real.exp (-(t - t ^ 2) * μ) := by rw [← Real.exp_sum, ← Finset.mul_sum, hmean]
  have hprod_int : Integrable (fun ω ↦ ∏ i : ι, Real.exp (-(t * X i ω))) P :=
    Integrable.of_bound
      (by
        have hprod := Finset.aemeasurable_prod Finset.univ fun i _ ↦ (hExp_int i).aemeasurable
        convert hprod.aestronglyMeasurable using 1; ext ω; simp) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Real.exp_sum]
        exact Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun i _ ↦ by
          linarith [mul_nonneg ht0 (hbdd i ω).1]))
  have hmarkov : Real.exp (-(t * (1 - ε) * μ)) * P.real {ω | ∑ i : ι, X i ω ≤ (1 - ε) * μ} ≤
      ∫ ω, (∏ i : ι, Real.exp (-(t * X i ω))) ∂P := by
    have hsub : {ω | ∑ i : ι, X i ω ≤ (1 - ε) * μ} ⊆
        {ω | Real.exp (-(t * (1 - ε) * μ)) ≤ ∏ i : ι, Real.exp (-(t * X i ω))} := by
      intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (by rw [mul_assoc]; linarith [mul_le_mul_of_nonneg_left hω ht0])
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        hprod_int (Real.exp (-(t * (1 - ε) * μ))))
  have hdiv := (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hprod_le)
  exact hdiv.trans_eq (by rw [← Real.exp_sub]; congr 1; dsimp only [t]; ring)

/-! ### 2. Theorem 3.4: Sherali–Adams Refutation of Random Odd $k$-XOR -/

/-- Explicit $n$-independent Sherali–Adams locality bound $R = O_{\gamma, \delta, k}(1)$ for
Theorem 3.4. -/
@[expose] def randomRefutationRoundsBound (k : ℕ) (γ δ : ℝ) : ℕ :=
  let ℓ₀ := max 1 ⌈(1 / 4 : ℝ) * (Real.log (25 / (2 * (γ ^ 2 / 2) ^ 2)) /
    (((δ / 2) / 2) * Real.log 2) + 2 * ((2 * k : ℕ) : ℝ) / (δ / 2))⌉₊
  max ((k - 1) * (os19SampleCount (γ ^ 2 / 2) ℓ₀ * ℓ₀ + 2))
    (k * ⌈9 * (1 + γ) ^ 2 / γ ^ 2⌉₊)

/-- **Theorem 3.4**: for an odd-$k$ ($k \ge 3$) random $k$-XOR
instance with $p = n^{-k/2 + \delta}$ ($0 < \delta < 1/2$), $50 \le n^{1/2 - \delta}$,
$2688 k^2 \log^3 n \le n^{\delta / 2}$, and $0 < \gamma \le 1/2$ with $5 / \gamma^2 \le n^{\delta /
4}$,
every `randomRefutationRoundsBound k γ δ`-local Sherali–Adams pseudodistribution $D$ satisfies
$|\tilde{\mathbb{E}}_D[\psi(x)]| \le 2 \gamma |\mathcal{H}|$ with high probability. -/
theorem random_xor_refutation_whp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {δ γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (h50 : 50 ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ))
    {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hR : IsRandomKXOR P ((n : ℝ) ^ (-(k : ℝ) / 2 + δ)) H b)
    (hlog : 2688 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2))
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hscale : 5 / γ ^ 2 ≤ (n : ℝ) ^ (δ / 4)) :
    P.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (randomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly (H ω) (b ω))| ≤ 2 * γ * ((H ω).card : ℝ)} ≤
      2 * (n : ℝ) ^ (-(10 : ℝ) * (k : ℝ)) +
      2 * (n : ℝ) ^ (k -
        1) * Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) +
      1 / (n : ℝ) +
      4 * (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) +
      Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 + δ) / 64) +
      (n : ℝ) * Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) / 64) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let p : ℝ := (n : ℝ) ^ (-(k : ℝ) / 2 + δ)
  obtain ⟨_, _, inc, sgn, hIndep, hinc_m, _, _, hinc_p, hsgn_law, hH_eq, hb_eq⟩ :=
    (isRandomKXOR_def P ((n : ℝ) ^ (-(k : ℝ) / 2 + δ)) H b).mp hR
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hind_inc : iIndepFun inc P := hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  -- Lemma 3.7 certificate tail:
  have hcert_tail := exists_random_spectral_certificate_whp hk hk3 hn2 hδ0 hδ1 h50 hR hlog
  -- Total size lower tail: `P[|H| ≤ (1 - γ/4) n^{k/2 + δ}] ≤ exp(-γ^2 n^{k/2 + δ} / 64)`:
  have htot_tail : P.real {ω | ((H ω).card : ℝ) ≤ (1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ)} ≤
      Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 + δ) / 64) := by
    let X : (Fin k → Fin n) → Ω → ℝ := fun U ω ↦ if inc U ω then 1 else 0
    have hX_ind : iIndepFun X P :=
      hind_inc.comp (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_finite _)
    have hX_m : ∀ U, Measurable (X U) := fun U ↦
      (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (hinc_m U)
    have hX_mean : (∑ U : Fin k → Fin n, ∫ ω, X U ω ∂P) = (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by
      have h1 : ∀ U, ∫ ω, X U ω ∂P = p := fun U ↦ by
        rw [show X U = Set.indicator (inc U ⁻¹' {true}) (1 : Ω → ℝ) from by
            ext ω; simp [X, Set.indicator],
          integral_indicator_one (hinc_m U (measurableSet_singleton true)),
          show (inc U ⁻¹' {true}) = {ω | inc U ω = true} from rfl, hinc_p U]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [p]
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn_pos]
      congr 1; ring
    have hch := chernoff_bernoulli_lower_rel hX_ind hX_m
      (fun U ω ↦ by dsimp only [X]; split_ifs <;> norm_num)
      (by positivity : (0 : ℝ) ≤ γ / 4) (by linarith) hX_mean
    have hset : {ω | ((H ω).card : ℝ) ≤ (1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ)} =
        {ω | ∑ U, X U ω ≤ (1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ)} := by
      ext ω; simp [X, hH_eq ω]
    rw [hset]
    exact hch.trans (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
  -- Slice upper tail: `P[∃ i, |H_i| ≥ (1 + γ/4) n^{k/2 - 1 + δ}] ≤ n * exp(-γ^2 n^{k/2 - 1 + δ} /
  -- 64)`:
  have hslice_tail : P.real {ω | ¬ ∀ i : Fin n,
      ((lastCoordSlice (H ω) i).card : ℝ) ≤ (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ)} ≤
      (n : ℝ) * Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) / 64) := by
    have hper : ∀ i : Fin n, P.real {ω | (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) ≤
        ((lastCoordSlice (H ω) i).card : ℝ)} ≤
        Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) / 64) := fun i ↦ by
      let emb : (Fin (k - 1) → Fin n) → (Fin k → Fin n) :=
        fun V ↦ let q := (pairIdxEquivTuple hk).symm V; joinOddTuple q.1 q.2 i
      have hemb_inj : Function.Injective emb := fun V₁ V₂ h ↦ by
        have q := congrArg (joinOddTupleEquiv hk).symm h
        simp only [emb, ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
        exact (pairIdxEquivTuple hk).symm.injective (Prod.ext q.1 q.2.1)
      let X : (Fin (k - 1) → Fin n) → Ω → ℝ := fun V ω ↦ if inc (emb V) ω then 1 else 0
      have hX_ind : iIndepFun X P :=
        (hind_inc.precomp hemb_inj).comp (fun _ b ↦ if b then (1 : ℝ) else 0)
          (fun _ ↦ measurable_of_finite _)
      have hX_m : ∀ V, Measurable (X V) := fun V ↦
        (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (hinc_m (emb V))
      have hX_mean : (∑ V : Fin (k - 1) →
        Fin n, ∫ ω, X V ω ∂P) = (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) := by
        have h1 : ∀ V, ∫ ω, X V ω ∂P = p := fun V ↦ by
          rw [show X V = Set.indicator (inc (emb V) ⁻¹' {true}) (1 : Ω → ℝ) from by
              ext ω; simp [X, Set.indicator],
            integral_indicator_one (hinc_m (emb V) (measurableSet_singleton true)),
            show (inc (emb V) ⁻¹' {true}) = {ω | inc (emb V) ω = true} from rfl, hinc_p (emb V)]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        dsimp only [p]
        rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_add hn_pos,
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        congr 1; ring
      have hch := chernoff_bernoulli_upper_rel hX_ind hX_m
        (fun V ω ↦ by dsimp only [X]; split_ifs <;> norm_num)
        (by positivity : (0 : ℝ) ≤ γ / 4) (by linarith) hX_mean
      have hsum_eq : ∀ ω, (∑ V : Fin (k - 1) →
        Fin n, X V ω) = ((lastCoordSlice (H ω) i).card : ℝ) := fun ω ↦ by
        have hbij : (Finset.univ.filter fun V : Fin (k - 1) → Fin n ↦ inc (emb V) ω = true).card =
            (lastCoordSlice (H ω) i).card := by
          refine Finset.card_bij (fun V _ ↦ emb V) (fun V hV ↦ ?_) (fun _ _ _ _ h ↦ hemb_inj h) ?_
          · exact mem_lastCoordSlice_iff.mpr
              ⟨hH_eq ω ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hV).2⟩,
                lastCoord_joinOddTuple hk _ _ i⟩
          · intro U hU
            obtain ⟨hUH, hUi⟩ := mem_lastCoordSlice_iff.mp hU
            let q := (joinOddTupleEquiv hk).symm U
            have hqi : q.2.2 = i := by
              have hu_eq := (joinOddTupleEquiv hk).apply_symm_apply U
              rw [joinOddTupleEquiv_apply] at hu_eq
              rw [← hu_eq, lastCoord_joinOddTuple hk] at hUi; exact hUi
            refine ⟨pairIdxEquivTuple hk (q.1, q.2.1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have heq : emb (pairIdxEquivTuple hk (q.1, q.2.1)) = U := by
                dsimp only [emb]; rw [Equiv.symm_apply_apply, ← hqi]
                have hu_eq := (joinOddTupleEquiv hk).apply_symm_apply U
                rwa [joinOddTupleEquiv_apply] at hu_eq
              rw [heq]
              exact (Finset.mem_filter.mp
                (show U ∈ Finset.univ.filter (fun V ↦ inc V ω = true) from hH_eq ω ▸ hUH)).2
            · dsimp only [emb]; rw [Equiv.symm_apply_apply, ← hqi]
              have hu_eq := (joinOddTupleEquiv hk).apply_symm_apply U
              rwa [joinOddTupleEquiv_apply] at hu_eq
        simp [X, hbij]
      have hset : {ω | (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) ≤
        ((lastCoordSlice (H ω) i).card : ℝ)} =
          {ω | (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) ≤ ∑ V, X V ω} := by
        ext ω; simp [hsum_eq ω]
      rw [hset]
      exact hch.trans (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
    have hsub : {ω | ¬ ∀ i : Fin n, ((lastCoordSlice (H ω) i).card : ℝ) ≤
          (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ)} ⊆
        ⋃ i : Fin n, {ω | (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) ≤
          ((lastCoordSlice (H ω) i).card : ℝ)} := by
      intro ω hω; push Not at hω; obtain ⟨i, hi⟩ := hω
      exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
    calc P.real _ ≤ ∑ i : Fin n, P.real {ω | (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) ≤
            ((lastCoordSlice (H ω) i).card : ℝ)} :=
          (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _i : Fin n, Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) / 64) :=
          Finset.sum_le_sum fun i _ ↦ hper i
      _ = (n : ℝ) * Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) / 64) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  -- Combine with a.e. `±1` signs:
  have hae_signs : P.real {ω | ¬ ∀ U ∈ H ω, b ω U = 1 ∨ b ω U = -1} = 0 := by
    have h0 : P {ω | ¬ ∀ U ∈ H ω, b ω U = 1 ∨ b ω U = -1} = 0 := by
      have hae : ∀ᵐ ω ∂P, ∀ U : Fin k → Fin n, sgn U ω = 1 ∨ sgn U ω = -1 :=
        ((Filter.eventually_all_finset Finset.univ).mpr fun U _ ↦
          hasLaw_rademacher_ae_eq_one_or_neg_one (hsgn_law U)).mono
            fun _ h U ↦ h U (Finset.mem_univ U)
      refine ae_iff.mp (hae.mono fun ω hω U hU ↦ ?_)
      have hinc_t : inc U ω = true :=
        (Finset.mem_filter.mp (show U ∈ Finset.univ.filter (fun V ↦ inc V ω = true) from
          hH_eq ω ▸ hU)).2
      rw [hb_eq ω U]; simp only [hinc_t, ↓reduceIte]; exact hω U
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hsub_all :
      {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
          IsLocalPseudoDist (randomRefutationRoundsBound k γ δ) D →
            |pseudoExpect D (xorPoly (H ω) (b ω))| ≤ 2 * γ * ((H ω).card : ℝ)} ⊆
      {ω | ¬ ∀ U ∈ H ω, b ω U = 1 ∨ b ω U = -1} ∪
      ({ω | ¬ IsDeltaSpectralCertificate (H ω) (b ω) (δ / 2)} ∪
       ({ω | ((H ω).card : ℝ) ≤ (1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ)} ∪
        {ω | ¬ ∀ i : Fin n, ((lastCoordSlice (H ω) i).card : ℝ) ≤
          (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ)})) := by
    intro ω hω
    by_cases hsigns : ∀ U ∈ H ω, b ω U = 1 ∨ b ω U = -1
    · right
      by_cases hcert : IsDeltaSpectralCertificate (H ω) (b ω) (δ / 2)
      · right
        by_cases htot : (1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) < ((H ω).card : ℝ)
        · right; intro hsl; apply hω; intro D hD
          -- Check all hypotheses of Lemma 3.10 and `os19PosLocality_le_const_of_int`:
          have hHcard : 36 * (n : ℝ) / γ ^ 2 ≤ ((H ω).card : ℝ) := by
            have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ ((H ω).card : ℝ) := by
              have : (1 / 2 : ℝ) ≤ 1 - γ / 4 := by linarith
              exact (mul_le_mul_of_nonneg_right this (by positivity)).trans htot.le
            have h2 : 72 / γ ^ 2 ≤ (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) := by
              have hγ2 : 5 * (n : ℝ) ^ (-δ / 4) ≤ γ ^ 2 := by
                have := (div_le_iff₀ (pow_pos hγ0 2)).mp hscale
                have hmul := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hn_pos.le (-δ / 4))
                rw [show (n : ℝ) ^ (δ / 4) * γ ^ 2 * (n : ℝ) ^ (-δ / 4) =
                    γ ^ 2 * ((n : ℝ) ^ (δ / 4) * (n : ℝ) ^ (-δ / 4)) by ring,
                  ← Real.rpow_add hn_pos, show δ / 4 + -δ / 4 = 0 by ring,
                  Real.rpow_zero, mul_one] at hmul
                linarith
              have hpow : (n : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ (n : ℝ) ^ ((k : ℝ) / 2 - 1 + 3 * δ / 4) :=
                Real.rpow_le_rpow_of_exponent_le hn1 (by
                  have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
                  linarith)
              have hprod : 72 ≤ γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) := by
                calc 72 ≤ 5 * 50 := by norm_num
                  _ ≤ 5 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) := by linarith
                  _ ≤ 5 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + 3 * δ / 4) := by linarith
                  _ = (5 * (n : ℝ) ^ (-δ / 4)) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) := by
                      rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
                  _ ≤ γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) :=
                      mul_le_mul_of_nonneg_right hγ2 (by positivity)
              exact (div_le_iff₀ (pow_pos hγ0 2)).mpr (by linarith)
            have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
            have hrew : (n : ℝ) / 2 * ((n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ)) =
                (1 / 2 : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by
              rw [show (n : ℝ) / 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) =
                (1 / 2 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 +
                  δ)) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add hn_pos]
              congr 2; ring
            rw [hrew, show (n : ℝ) / 2 * (72 / γ ^ 2) = 36 * (n : ℝ) / γ ^ 2 by ring] at hmul
            linarith
          have hslice : ∀ i : Fin n, ((lastCoordSlice (H ω) i).card : ℝ) ≤
              ((H ω).card : ℝ) / (n : ℝ) * (1 + γ) := fun i ↦ by
            have hrat : 1 + γ / 4 ≤ (1 + γ) * (1 - γ / 4) := by nlinarith
            have h1 : (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) ≤
                (1 + γ) * ((1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) / (n : ℝ)) := by
              have hdiv : (n : ℝ) ^ ((k : ℝ) / 2 + δ) / (n : ℝ) =
                (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
              rw [mul_div_assoc, hdiv]
              nlinarith [Real.rpow_nonneg hn_pos.le ((k : ℝ) / 2 - 1 + δ)]
            have h2 : (1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) / (n : ℝ) ≤
              ((H ω).card : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right htot.le hn_pos.le
            calc ((lastCoordSlice (H ω) i).card : ℝ)
                ≤ (1 + γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) := hsl i
              _ ≤ (1 + γ) * ((1 - γ / 4) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) / (n : ℝ)) := h1
              _ ≤ (1 + γ) * (((H ω).card : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
              _ = ((H ω).card : ℝ) / (n : ℝ) * (1 + γ) := by ring
          have hδ_lt : 5 * (n : ℝ) ^ (-(δ / 2)) < γ ^ 2 := by
            have h1 : (n : ℝ) ^ (-(δ / 2)) = (n : ℝ) ^ (-δ / 4) * (n : ℝ) ^ (-δ / 4) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
            have hlt1 : (n : ℝ) ^ (-δ / 4) < 1 := by
              rw [show -δ / 4 = -(δ / 4) by ring, Real.rpow_neg hn_pos.le]
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hn2) (by positivity))
            have hinv : (5 / γ ^ 2) * (n : ℝ) ^ (-δ / 4) ≤ 1 := by
              have := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hn_pos.le (-δ / 4))
              rw [← Real.rpow_add hn_pos, show δ / 4 + -δ / 4 = 0 by ring, Real.rpow_zero] at this
              exact this
            have hlt2 : (5 / γ ^ 2) * (n : ℝ) ^ (-(δ / 2)) < 1 := by
              rw [h1]; calc _ = ((5 / γ ^ 2) * (n : ℝ) ^ (-δ / 4)) * (n : ℝ) ^ (-δ / 4) := by ring
                _ ≤ 1 * (n : ℝ) ^ (-δ / 4) := mul_le_mul_of_nonneg_right hinv (by positivity)
                _ < 1 := by rwa [one_mul]
            have := mul_lt_mul_of_pos_right hlt2 (pow_pos hγ0 2)
            field_simp [hγ0.ne'] at this ⊢; linarith
          -- Bound `randomRefutationRounds hk (H ω) (b ω) γ ≤ randomRefutationRoundsBound k γ δ`:
          have hloc_le : randomRefutationRounds hk (H ω) (b ω) γ ≤
            randomRefutationRoundsBound k γ δ := by
            let A := Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk)
              (kikuchiMatrix (H ω) (b ω))
            have hA_symm : A.IsSymm := isSymm_reindex _ (kikuchiMatrix_isSymm (H ω) (b ω))
            have hA_int : ∀ u v, ∃ z : ℤ, A u v = (z : ℝ) := fun u v ↦
              exists_int_kikuchiMatrix_apply hsigns _ _
            have hb_abs : ∀ U ∈ H ω, |b ω U| ≤ 1 :=
              fun U hU ↦ by rcases hsigns U hU with h | h <;> simp [h]
            have hL1 : matrixL1Norm A ≤ 2 * (n : ℝ) ^ (2 * k) := by
              rw [matrixL1Norm_reindex]
              refine (matrixL1Norm_kikuchiMatrix_le hk hb_abs).trans ?_
              have hsum_s : (∑ i : Fin n, ((lastCoordSlice (H ω) i).card : ℝ) *
                  (((lastCoordSlice (H ω) i).card : ℝ) - 1)) ≤ ((H ω).card : ℝ) ^ 2 := by
                have htot_c : (∑ i : Fin n, ((lastCoordSlice (H ω) i).card : ℝ)) =
                  ((H ω).card : ℝ) := by
                  exact_mod_cast sum_card_lastCoordSlice (H ω)
                calc _ ≤ ∑ i : Fin n, ((H ω).card : ℝ) * ((lastCoordSlice (H ω) i).card : ℝ) :=
                      Finset.sum_le_sum fun i _ ↦ by
                        have hle : ((lastCoordSlice (H ω) i).card : ℝ) ≤ ((H ω).card : ℝ) := by
                          exact_mod_cast Finset.card_le_card (lastCoordSlice_subset _ i)
                        nlinarith [show (0 : ℝ) ≤
                          ((lastCoordSlice (H ω) i).card : ℝ) from Nat.cast_nonneg _]
                  _ = ((H ω).card : ℝ) ^ 2 := by rw [← Finset.mul_sum, htot_c, sq]
              have hnk : ((H ω).card : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) := by
                have hc : (H ω).card ≤ n ^ k := by
                  simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (H ω)
                have hcr : ((H ω).card : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hc
                calc ((H ω).card : ℝ) ^ 2 ≤ ((n : ℝ) ^ k) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hcr 2
                  _ = (n : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
              linarith
            have hρ : realMatrixSpectralRadius (normWalkMatrix A) ≤ (n : ℝ) ^ (-(δ / 2)) := by
              rw [show A = Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk)
                (kikuchiMatrix (H ω) (b ω)) from rfl,
                normWalkMatrix_reindex, realMatrixSpectralRadius_reindex]
              exact hcert.realMatrixSpectralRadius_le
            have hsc_e : 5 / (2 * (γ ^ 2 / 2)) ≤ (n : ℝ) ^ ((δ / 2) / 2) := by
              simpa [show 2 * (γ ^ 2 / 2) = γ ^ 2 by ring, show (δ / 2) / 2 =
                δ / 4 by ring] using hscale
            have hpos := os19PosLocality_le_const_of_int hn2 hA_symm hA_int (by positivity)
              hL1 hρ (by positivity) (by nlinarith) hsc_e
            exact max_le_max_right _ (Nat.mul_le_mul_left (k - 1) hpos)
          exact random_xor_refutation_of_certificate hk (by omega) hsigns hγ0 hγ1 hHcard
            hslice hcert hδ_lt (hD.of_le hloc_le)
        · exact Or.inl (le_of_not_gt htot)
      · exact Or.inl hcert
    · exact Or.inl hsigns
  exact ((measureReal_mono hsub_all).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))))).trans
    (by rw [hae_signs, zero_add]; linarith [hcert_tail, htot_tail, hslice_tail])

/-! ### 3. Theorem 1.5: Unified Random & Semirandom Refutation Headline -/

/-- **Theorem 1.5 (Section 1 main theorem)**: combines Theorem 3.4 (random odd $k$-XOR refutation
at $n^{k/2 + \delta}$ expected clauses) and Theorem 4.2 (semirandom $k$-XOR refutation at
$n^{k/2 + \delta}$ total clauses for all $k \ge 2$) in a single package under standard Lean
axioms. -/
theorem sherali_adams_refutation_random_and_semirandom :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n k : ℕ} [NeZero k],
      Odd k → 3 ≤ k → 2 ≤ n →
      ∀ {δ γ : ℝ}, 0 < δ → δ < 1 / 2 → 50 ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ) →
      ∀ {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ},
      IsRandomKXOR P ((n : ℝ) ^ (-(k : ℝ) / 2 + δ)) H b →
      2688 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2) →
      0 < γ → γ ≤ 1 / 2 → 5 / γ ^ 2 ≤ (n : ℝ) ^ (δ / 4) →
      P.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
          IsLocalPseudoDist (randomRefutationRoundsBound k γ δ) D →
            |pseudoExpect D (xorPoly (H ω) (b ω))| ≤ 2 * γ * ((H ω).card : ℝ)} ≤
        2 * (n : ℝ) ^ (-(10 : ℝ) * (k : ℝ)) +
        2 * (n : ℝ) ^ (k -
          1) * Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) +
        1 / (n : ℝ) +
        4 * (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) +
        Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 + δ) / 64) +
        (n : ℝ) * Real.exp (-γ ^ 2 * (n : ℝ) ^ ((k : ℝ) / 2 - 1 + δ) / 64)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} {n k : ℕ},
      2 ≤ k → 2 ≤ n →
      ∀ {H : Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ},
      IsSemirandomKXOR P_meas H b → ∀ {γ δ : ℝ}, 0 < δ →
      (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ) →
      5 * (n : ℝ) ^ (-δ / 36) ≤ γ → γ ≤ 1 / 2 →
      16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤
        γ ^ ((1 : ℝ) / 18) * (n : ℝ) ^ (δ / 18) →
      P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
          IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
            |pseudoExpect D (xorPoly H (b ω))| ≤ 2 * γ * (H.card : ℝ)} ≤
        6 * (n : ℝ) ^ (-(2 / 3 : ℝ))) :=
  by
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ _ hk hk3 hn2 _ _ hδ0 hδ1 h50 _ _ hR hlog hγ0 hγ1 hscale
      exact random_xor_refutation_whp hk hk3 hn2 hδ0 hδ1 h50 hR hlog hγ0 hγ1 hscale
    · intro _ _ _ _ _ hk2 hn2 _ _ hSR _ _ hδ0 hH hγ_lb hγ_ub hlog
      exact semirandom_xor_refutation_whp hk2 hn2 hSR hδ0 hH hγ_lb hγ_ub hlog

/-! ### 4. Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

/-- Joint non-vacuity witness confirming that all core definitions (`IsLocalPseudoDist`,
`IsRandomKXOR`, `IsSemirandomKXOR`, `RegularPartition`, `InducedTwoXOR`) are jointly satisfied by
non-degenerate intended-domain objects (non-trivial `n ≥ 2`, `k ≥ 2`, nonempty clause sets, and
genuine non-PSD Sherali–Adams pseudodistributions). -/
theorem nonvacuity_random_and_semirandom_models :
    (∃ D : Ω[Fin 3] → ℝ, IsLocalPseudoDist 2 D ∧
      pseudoExpect D (fun x ↦ linearSumPoly 3 x ^ 2) = 0 ∧
      pseudoExpect D (linearSumPoly 3) = 3 / 4 ∧ ∃ x, D x < 0) ∧
    (IsRandomKXOR (randomKXORMeasure 2 3 (1 / 2) (by norm_num) (by norm_num)) (1 / 2)
      randomKXORClauses randomKXORSigns) ∧
    (∃ (H : Finset (Fin 3 → Fin 2)), H.Nonempty ∧
      IsSemirandomKXOR (semirandomKXORMeasure H) H (semirandomKXORSigns H) ∧
      Nonempty (RegularPartition H)) ∧
    (∃ (H : Finset (Fin 2 → Fin 2)), H.Nonempty ∧
      (evenInducedTwoXOR (by decide : Even 2) H).vars.card ≤ 2) := by
  refine ⟨exists_two_local_counterexample_fin_three,
    isRandomKXOR_randomKXORMeasure 2 3 (1 / 2) (by norm_num) (by norm_num), ?_, ?_⟩
  · refine ⟨Finset.univ, Finset.univ_nonempty, isSemirandomKXOR_semirandomKXORMeasure Finset.univ,
    ?_⟩
    exact exists_regularPartition (by omega) (Finset.univ : Finset (Fin 3 → Fin 2))
      (Or.inr (by decide))
  · refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    simpa using card_vars_evenInducedTwoXOR_le (by decide : Even 2) (Finset.univ : Finset (Fin 2 →
      Fin 2))

end Papers.arxiv_2608_18048
