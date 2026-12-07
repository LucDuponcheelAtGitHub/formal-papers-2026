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


public import Papers.arxiv_2608_18048.KikuchiMatrices
public import Papers.arxiv_2608_18048.TraceMethod

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_18048.ReadKChernoff

/-!
# Concentration and Conditioning Helpers for Random $k$-XOR Certificates

Elementary multiplicative Chernoff bounds (upper, tilt-$1/4$ lower, and adapted slice-peeling),
exact product-measure law decomposition for `IsRandomKXOR`, and block independence lemmas used by
`RandomSpecNorm` (Fact A.1) and `RandomCertificates` (Proposition A.2 and Lemma 3.7).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Elementary Exponential & Multiplicative Chernoff Bounds -/

lemma half_le_log_two_rc : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (Real.exp (1 / 2) : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

lemma two_pow_neg_two_mul_ceil_le_rc {n k : ℕ} (hn2 : 2 ≤ n) (_hk1 : 1 ≤ k) :
    ((1 / 2 : ℝ) ^ (2 * ⌈(k : ℝ) * Real.log (n : ℝ)⌉₊)) ≤ (n : ℝ) ^ (-((4 / 3 : ℝ) * (k : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (2 / 3) ≤ 2 := by
      have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      nlinarith [Real.exp_pos (2 / 3), sq_nonneg (Real.exp (2 / 3) - 2)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hceil : (k : ℝ) * Real.log (n : ℝ) ≤ (⌈(k : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hexp_eq : ((1 / 2 : ℝ) ^ (2 * ⌈(k : ℝ) * Real.log (n : ℝ)⌉₊)) =
      Real.exp (-(2 * (⌈(k : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) * Real.log 2)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.exp_log (pow_pos (by norm_num) _),
      ← Real.exp_neg, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [hexp_eq, Real.rpow_def_of_pos hn_pos]
  refine Real.exp_le_exp.mpr ?_
  have h1 : ((k : ℝ) * Real.log (n : ℝ)) * (2 / 3 : ℝ) ≤
      (⌈(k : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) * Real.log 2 :=
    mul_le_mul hceil hlog2 (by positivity) (by positivity)
  linarith

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hconv : ConvexOn ℝ (Set.Icc 0 1) Real.exp :=
    convexOn_exp.subset (Set.subset_univ _) (convex_Icc 0 1)
  have hle := hconv.2 (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hle
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

private lemma exp_neg_quarter_x_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x / 4) ≤ 1 - (7 / 32 : ℝ) * x := by
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun t ↦ Real.exp (-t / 4)) := by
    have hcomp := convexOn_exp.comp_affineMap
      ((-1 / 4 : ℝ) • (AffineMap.id ℝ ℝ))
    exact hcomp.subset (Set.subset_univ _) (convex_Icc 0 1) |> fun h ↦ by
      refine h.congr fun t _ ↦ ?_
      simp [div_eq_mul_inv, mul_comm]
  have hle := hconv.2 (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, neg_zero, zero_div, Real.exp_zero] at hle
  have hq : Real.exp (-1 / 4 : ℝ) ≤ 25 / 32 := by
    have hpos : (41 / 32 : ℝ) ≤ Real.exp (1 / 4) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) 3
      simp [Finset.sum_range_succ] at hsum
      linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 41 / 32) hpos
    rw [← Real.exp_neg] at hinv
    linarith
  nlinarith

/-- Multiplicative upper-tail Chernoff bound for mutually independent RVs $0 \le X_i \le M$
with $\sum_i \mathbb{E}[X_i] \le \mu$: $\Pr[\sum_i X_i \ge t] \le \exp((2\mu - t) / M)$. -/
lemma chernoff_upper_bounded_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {M μ t : ℝ} (hM : 0 < M)
    (hbdd : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ M)
    (hmean : (∑ i : ι, ∫ ω, X i ω ∂P) ≤ μ) :
    P.real {ω | t ≤ ∑ i : ι, X i ω} ≤ Real.exp ((2 * μ - t) / M) := by
  have hExp_int : ∀ i, Integrable (fun ω ↦ Real.exp (X i ω / M)) P := fun i ↦
    Integrable.of_bound
      ((Real.continuous_exp.comp
        (continuous_id.div_const M)).measurable.comp (hmeas i)).aestronglyMeasurable
      (Real.exp 1) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((div_le_one hM).mpr (hbdd i ω).2))
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    Integrable.of_bound (hmeas i).aestronglyMeasurable M (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd i ω).1]; exact (hbdd i ω).2)
  have hmgf_i : ∀ i, ∫ ω, Real.exp (X i ω / M) ∂P ≤ Real.exp (2 * (∫ ω, X i ω ∂P) / M) := fun i ↦ by
    have hpt : ∀ ω, Real.exp (X i ω / M) ≤ 1 + 2 * (X i ω / M) := fun ω ↦
      exp_le_one_add_two_mul (div_nonneg (hbdd i ω).1 hM.le) ((div_le_one hM).mpr (hbdd i ω).2)
    have h1 : ∫ ω, Real.exp (X i ω / M) ∂P ≤ ∫ ω, (1 + 2 * (X i ω / M)) ∂P :=
      integral_mono (hExp_int i)
        ((integrable_const _).add (((hX_int i).div_const M).const_mul 2)) hpt
    have h2 : ∫ ω, (1 + 2 * (X i ω / M)) ∂P = 1 + 2 * (∫ ω, X i ω ∂P) / M := by
      rw [integral_add (integrable_const _) (((hX_int i).div_const M).const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_div]
      ring
    exact (h1.trans_eq h2).trans (by
      have := Real.add_one_le_exp (2 * (∫ ω, X i ω ∂P) / M); linarith)
  have hind_exp : iIndepFun (fun i ω ↦ Real.exp (X i ω / M)) P :=
    hIndep.comp (fun _ x ↦ Real.exp (x / M))
      (fun _ ↦ Real.continuous_exp.measurable.comp (measurable_id.div_const M))
  have hprod_le : ∫ ω, (∏ i : ι, Real.exp (X i ω / M)) ∂P ≤ Real.exp (2 * μ / M) := by
    rw [hind_exp.integral_fun_prod_eq_prod_integral (fun i ↦ (hExp_int i).aestronglyMeasurable)]
    calc (∏ i : ι, ∫ ω, Real.exp (X i ω / M) ∂P)
        ≤ ∏ i : ι, Real.exp (2 * (∫ ω, X i ω ∂P) / M) :=
          Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun i _ ↦ hmgf_i i)
      _ = Real.exp (∑ i : ι, 2 * (∫ ω, X i ω ∂P) / M) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * μ / M) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show (∑ i : ι, 2 * (∫ ω, X i ω ∂P) / M) = 2 * (∑ i : ι, ∫ ω, X i ω ∂P) / M by
            rw [Finset.mul_sum, Finset.sum_div]]
          gcongr
  have hprod_integrable : Integrable (fun ω ↦ ∏ i : ι, Real.exp (X i ω / M)) P :=
    Integrable.of_bound
      (by
        have hprod := Finset.aemeasurable_prod Finset.univ fun i _ ↦ (hExp_int i).aemeasurable
        convert hprod.aestronglyMeasurable using 1; ext ω; simp)
      (Real.exp (Fintype.card ι : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun i _ ↦ Real.exp_pos _), ← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        calc (∑ i : ι, X i ω / M) ≤ ∑ _i : ι, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ (div_le_one hM).mpr (hbdd i ω).2
          _ = (Fintype.card ι : ℝ) := by simp)
  have hmarkov : Real.exp (t / M) * P.real {ω | t ≤ ∑ i : ι, X i ω} ≤
      ∫ ω, (∏ i : ι, Real.exp (X i ω / M)) ∂P := by
    have hsub : {ω | t ≤ ∑ i : ι, X i ω} ⊆ {ω | Real.exp (t / M) ≤
      ∏ i : ι, Real.exp (X i ω / M)} := by
      intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← Real.exp_sum, ← Finset.sum_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hω hM.le)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        hprod_integrable (Real.exp (t / M)))
  have hdiv : P.real {ω | t ≤ ∑ i : ι, X i ω} ≤ Real.exp (2 * μ / M) / Real.exp (t / M) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hprod_le)
  exact hdiv.trans_eq (by rw [← Real.exp_sub]; congr 1; ring)

/-- Multiplicative lower-tail Chernoff bound with tilt $\lambda = 1 / 4$ for mutually independent
$[0, 1]$-valued RVs with $\sum_i \mathbb{E}[X_i] \ge \mu$:
$\Pr[\sum_i X_i \le t] \le \exp(t / 4 - (7 / 32)\,\mu)$. -/
lemma chernoff_lower_quarter_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {μ t : ℝ} (hbdd : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (hmean : μ ≤ ∑ i : ι, ∫ ω, X i ω ∂P) :
    P.real {ω | ∑ i : ι, X i ω ≤ t} ≤ Real.exp (t / 4 - (7 / 32 : ℝ) * μ) := by
  have hExp_int : ∀ i, Integrable (fun ω ↦ Real.exp (-X i ω / 4)) P := fun i ↦
    Integrable.of_bound
      ((Real.continuous_exp.comp
        (continuous_id.div_const 4)).measurable.comp (hmeas i).neg).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith [(hbdd i ω).1]))
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd i ω).1]; exact (hbdd i ω).2)
  have hmgf_i : ∀ i, ∫ ω, Real.exp (-X i ω / 4) ∂P ≤ Real.exp (-(7 / 32 : ℝ) * (∫ ω, X i ω ∂P)) :=
    fun i ↦ by
    have hpt : ∀ ω, Real.exp (-X i ω / 4) ≤ 1 - (7 / 32 : ℝ) * X i ω := fun ω ↦
      exp_neg_quarter_x_le (hbdd i ω).1 (hbdd i ω).2
    have h1 := integral_mono (hExp_int i) ((integrable_const _).sub ((hX_int i).const_mul _)) hpt
    have h2 : ∫ ω, (1 - (7 / 32 : ℝ) * X i ω) ∂P = 1 - (7 / 32 : ℝ) * (∫ ω, X i ω ∂P) := by
      rw [integral_sub (integrable_const _) ((hX_int i).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    exact (h1.trans_eq h2).trans (by
      have := Real.add_one_le_exp (-(7 / 32 : ℝ) * (∫ ω, X i ω ∂P)); linarith)
  have hind_exp : iIndepFun (fun i ω ↦ Real.exp (-X i ω / 4)) P :=
    hIndep.comp (fun _ x ↦ Real.exp (-x / 4))
      (fun _ ↦ Real.continuous_exp.measurable.comp (measurable_neg.div_const 4))
  have hprod_le : ∫ ω, (∏ i : ι, Real.exp (-X i ω / 4)) ∂P ≤ Real.exp (-(7 / 32 : ℝ) * μ) := by
    rw [hind_exp.integral_fun_prod_eq_prod_integral (fun i ↦ (hExp_int i).aestronglyMeasurable)]
    calc (∏ i : ι, ∫ ω, Real.exp (-X i ω / 4) ∂P)
        ≤ ∏ i : ι, Real.exp (-(7 / 32 : ℝ) * (∫ ω, X i ω ∂P)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun i _ ↦ hmgf_i i)
      _ = Real.exp (∑ i : ι, -(7 / 32 : ℝ) * (∫ ω, X i ω ∂P)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(7 / 32 : ℝ) * μ) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum]; nlinarith
  have hprod_int : Integrable (fun ω ↦ ∏ i : ι, Real.exp (-X i ω / 4)) P :=
    Integrable.of_bound
      (by
        have hprod := Finset.aemeasurable_prod Finset.univ fun i _ ↦ (hExp_int i).aemeasurable
        convert hprod.aestronglyMeasurable using 1; ext ω; simp) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun i _ ↦ Real.exp_pos _), ← Real.exp_sum]
        exact Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun i _ ↦ by linarith [(hbdd i ω).1]))
  have hmarkov : Real.exp (-t / 4) * P.real {ω | ∑ i : ι, X i ω ≤ t} ≤
      ∫ ω, (∏ i : ι, Real.exp (-X i ω / 4)) ∂P := by
    have hsub : {ω | ∑ i : ι, X i ω ≤ t} ⊆ {ω | Real.exp (-t / 4) ≤
      ∏ i : ι, Real.exp (-X i ω / 4)} := by
      intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← Real.exp_sum, show (∑ i : ι, -X i ω / 4) = -(∑ i : ι, X i ω) / 4 by
        rw [← Finset.sum_div, Finset.sum_neg_distrib]]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        hprod_int (Real.exp (-t / 4)))
  have hdiv : P.real {ω | ∑ i : ι, X i ω ≤ t} ≤ Real.exp (-(7 / 32 : ℝ) * μ) / Real.exp (-t / 4) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hprod_le)
  exact hdiv.trans_eq (by rw [← Real.exp_sub]; congr 1; ring)

/-- Adapted (peeling) upper-tail Chernoff bound on a product space `Measure.pi μ`:
if `E j` depends only on coordinates `≤ j` and has conditional probability `≤ q` given
coordinates `< j`, then $\Pr[\sum_{j=0}^{m-1} \mathbf{1}_{E_j} \ge t] \le \exp(2 m q - t)$. -/
lemma adapted_chernoff_pi {α : Type*} [MeasurableSpace α] [Finite α]
    [DiscreteMeasurableSpace α] {m : ℕ} {μ : Fin m → Measure α} [∀ j, IsProbabilityMeasure (μ j)]
    (E : ∀ j : Fin m, (Fin j.1 → α) → α → Prop)
    [∀ j prev x, Decidable (E j prev x)]
    {q : ℝ} (hq : ∀ (j : Fin m) (prev : Fin j.1 → α),
      (μ j).real {x | E j prev x} ≤ q) (t : ℝ) :
    (Measure.pi μ).real {ω : Fin m → α |
        t ≤ ∑ j : Fin m,
          if E j (fun i : Fin j.1 ↦ ω ⟨i.1, lt_trans i.2 j.2⟩) (ω j) then (1 : ℝ) else 0} ≤
      Real.exp (2 * (m : ℝ) * q - t) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hmgf : ∀ (m' : ℕ) (μ' : Fin m' → Measure α) [∀ j, IsProbabilityMeasure (μ' j)]
      (E' : ∀ j : Fin m', (Fin j.1 → α) → α → Prop)
      (hq' : ∀ (j : Fin m') (prev : Fin j.1 → α), (μ' j).real {x | E' j prev x} ≤ q),
      ∫ ω, Real.exp (∑ j : Fin m',
        if E' j (fun i : Fin j.1 ↦ ω ⟨i.1, lt_trans i.2 j.2⟩) (ω j) then (1 : ℝ) else 0)
        ∂(Measure.pi μ') ≤ Real.exp (2 * (m' : ℝ) * q) := by
    intro m'
    induction m' with
    | zero => intro μ' _ E' _; simp
    | succ m' ih =>
      intro μ' _ E' hq'
      let μ_init : Fin m' → Measure α := fun i ↦ μ' i.castSucc
      let e_snoc : (Fin (m' + 1) → α) ≃ᵐ (Fin m' → α) × α :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ α) (Fin.last m')).trans
          MeasurableEquiv.prodComm
      have hmp : MeasurePreserving e_snoc (Measure.pi μ')
        ((Measure.pi μ_init).prod (μ' (Fin.last m'))) := by
        have h1 : MeasurePreserving
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ α) (Fin.last m'))
            (Measure.pi μ') ((μ' (Fin.last m')).prod (Measure.pi μ_init)) := by
          simpa [μ_init, Fin.succAbove_last] using
            (measurePreserving_piFinSuccAbove μ' (Fin.last m'))
        exact Measure.measurePreserving_swap.comp h1
      have hrew :
          ∫ ω, Real.exp (∑ j : Fin (m' + 1),
            if E' j (fun i : Fin j.1 ↦ ω ⟨i.1,
              lt_trans i.2 j.2⟩) (ω j) then (1 : ℝ) else 0) ∂(Measure.pi μ') =
          ∫ p : (Fin m' → α) × α,
            Real.exp (∑ j : Fin m',
              if E' j.castSucc (fun i : Fin j.1 ↦ p.1 ⟨i.1,
                lt_trans i.2 j.2⟩) (p.1 j) then (1 : ℝ) else 0) *
            Real.exp (if E' (Fin.last m') (fun i : Fin m' ↦ p.1 i) p.2 then (1 : ℝ) else 0)
          ∂((Measure.pi μ_init).prod (μ' (Fin.last m'))) := by
        rw [← hmp.integral_comp' (g := fun p : (Fin m' → α) × α ↦
          Real.exp (∑ j : Fin m',
            if E' j.castSucc (fun i : Fin j.1 ↦ p.1 ⟨i.1,
              lt_trans i.2 j.2⟩) (p.1 j) then (1 : ℝ) else 0) *
          Real.exp (if E' (Fin.last m') (fun i : Fin m' ↦ p.1 i) p.2 then (1 : ℝ) else 0))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Fin.sum_univ_castSucc, Real.exp_add]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : (e_snoc ω).1 j = ω j.castSucc := by
            simp [e_snoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.init]
          have h2 : (fun i : Fin j.1 ↦ (e_snoc ω).1 ⟨i.1, lt_trans i.2 j.2⟩) =
              (fun i : Fin j.1 ↦ ω ⟨i.1, lt_trans i.2 j.castSucc.2⟩) := funext fun i ↦ by
            simp [e_snoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.init]
          rw [h1, h2]; split_ifs <;> first | rfl | contradiction
        · congr 1
          have h1 : (e_snoc ω).2 = ω (Fin.last m') := by
            simp [e_snoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
          have h2 : (fun i : Fin m' ↦ (e_snoc ω).1 i) =
              (fun i : Fin m' ↦ ω ⟨i.1, lt_trans i.2 (Fin.last m').2⟩) := funext fun i ↦ by
            simp [e_snoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.init]; rfl
          rw [h1, h2]; split_ifs <;> first | rfl | contradiction
      rw [hrew, integral_prod _ Integrable.of_finite]
      have hinner : ∀ prev : Fin m' → α,
          ∫ x, Real.exp (if E' (Fin.last m') prev x then (1 : ℝ) else 0) ∂(μ' (Fin.last m')) ≤
            Real.exp (2 * q) := fun prev ↦ by
        have h1 : ∫ x,
          Real.exp (if E' (Fin.last m') prev x then (1 : ℝ) else 0) ∂(μ' (Fin.last m')) ≤
            ∫ x, (1 + 2 * (if E' (Fin.last m') prev x then (1 : ℝ) else 0)) ∂(μ' (Fin.last m')) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ by
            split_ifs
            · exact exp_le_one_add_two_mul (by norm_num) (by norm_num)
            · simp
        have h2 : ∫ x, (1 +
          2 * (if E' (Fin.last m') prev x then (1 : ℝ) else 0)) ∂(μ' (Fin.last m')) =
            1 + 2 * (μ' (Fin.last m')).real {x | E' (Fin.last m') prev x} := by
          rw [integral_add (integrable_const _) Integrable.of_finite,
            integral_const, probReal_univ, one_smul, integral_const_mul]
          congr 2
          change ∫ x, {x | E' (Fin.last m') prev x}.indicator (1 : α → ℝ) x ∂(μ' (Fin.last m')) = _
          rw [integral_indicator_one MeasurableSet.of_discrete]
        calc ∫ x, Real.exp (if E' (Fin.last m') prev x then (1 : ℝ) else 0) ∂(μ' (Fin.last m'))
            ≤ 1 + 2 * (μ' (Fin.last m')).real {x | E' (Fin.last m') prev x} := h1.trans_eq h2
          _ ≤ 1 + 2 * q := by linarith [hq' (Fin.last m') prev]
          _ ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]
      calc ∫ prev, (∫ x, Real.exp (∑ j : Fin m',
              if E' j.castSucc (fun i : Fin j.1 ↦ prev ⟨i.1,
                lt_trans i.2 j.2⟩) (prev j) then (1 : ℝ) else 0) *
              Real.exp (if E' (Fin.last m') prev x then (1 : ℝ) else 0) ∂(μ' (Fin.last m')))
              ∂(Measure.pi μ_init)
          = ∫ prev, Real.exp (∑ j : Fin m',
              if E' j.castSucc (fun i : Fin j.1 ↦ prev ⟨i.1,
                lt_trans i.2 j.2⟩) (prev j) then (1 : ℝ) else 0) *
              (∫ x, Real.exp (if E' (Fin.last m') prev x then (1 : ℝ) else 0)
                ∂(μ' (Fin.last m'))) ∂(Measure.pi μ_init) :=
            integral_congr_ae (Filter.Eventually.of_forall fun prev ↦ integral_const_mul _ _)
        _ ≤ ∫ prev, Real.exp (∑ j : Fin m',
              if E' j.castSucc (fun i : Fin j.1 ↦ prev ⟨i.1,
                lt_trans i.2 j.2⟩) (prev j) then (1 : ℝ) else 0) *
              Real.exp (2 * q) ∂(Measure.pi μ_init) :=
            integral_mono Integrable.of_finite Integrable.of_finite fun prev ↦
              mul_le_mul_of_nonneg_left (hinner prev) (Real.exp_pos _).le
        _ = (∫ prev, Real.exp (∑ j : Fin m',
              if E' j.castSucc (fun i : Fin j.1 ↦ prev ⟨i.1,
                lt_trans i.2 j.2⟩) (prev j) then (1 : ℝ) else 0)
              ∂(Measure.pi μ_init)) * Real.exp (2 * q) := integral_mul_const _ _
        _ ≤ Real.exp (2 * (m' : ℝ) * q) * Real.exp (2 * q) :=
            mul_le_mul_of_nonneg_right (ih μ_init (fun j ↦ E' j.castSucc) (fun j ↦ hq' j.castSucc))
              (Real.exp_pos _).le
        _ = Real.exp (2 * ((m' + 1 : ℕ) : ℝ) * q) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  let f_exp : (Fin m → α) → ℝ := fun ω ↦
    Real.exp (∑ j : Fin m, if E j (fun i : Fin j.1 ↦ ω ⟨i.1, lt_trans i.2 j.2⟩) (ω j)
      then (1 : ℝ) else 0)
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
    (Integrable.of_finite : Integrable f_exp (Measure.pi μ)) (Real.exp t)
  have hsub : {ω : Fin m → α |
      t ≤ ∑ j : Fin m, if E j (fun i : Fin j.1 ↦ ω ⟨i.1,
        lt_trans i.2 j.2⟩) (ω j) then (1 : ℝ) else 0} ⊆
      {ω : Fin m → α | Real.exp t ≤
        Real.exp (∑ j : Fin m, if E j (fun i : Fin j.1 ↦ ω ⟨i.1,
          lt_trans i.2 j.2⟩) (ω j) then (1 : ℝ) else 0)} :=
    fun _ hω ↦ Real.exp_le_exp.mpr hω
  have hmgf_eq : ∫ ω, f_exp ω ∂(Measure.pi μ) ≤ Real.exp (2 * (m : ℝ) * q) := by
    refine le_trans (le_of_eq ?_) (hmgf m μ E hq)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrArg Real.exp ?_)
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : E j (fun i : Fin j.1 ↦ ω ⟨i.1, lt_trans i.2 j.2⟩) (ω j) <;> simp [h]
  have hmarkov :=
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans h1).trans
    hmgf_eq
  have hdiv : (Measure.pi μ).real _ ≤ Real.exp (2 * (m : ℝ) * q) / Real.exp t :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
  exact hdiv.trans_eq (by rw [← Real.exp_sub])

/-! ### 2. Product-Measure Conditioning for `IsRandomKXOR` -/

lemma isRandomKXOR_law_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {p : ℝ} {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hR : IsRandomKXOR P p H b) :
    ∃ (inc : (Fin k → Fin n) → Ω → Bool) (sgn : (Fin k → Fin n) → Ω → ℝ)
      (μ_inc : Measure ((Fin k → Fin n) → Bool)),
      IsProbabilityMeasure μ_inc ∧
      IsProbabilityMeasure P ∧
      iIndepFun inc P ∧
      (∀ ω, H ω = Finset.univ.filter fun U ↦ inc U ω = true) ∧
      (∀ ω U, b ω U = if inc U ω then sgn U ω else 0) ∧
      (μ_inc = Measure.pi fun U : Fin k → Fin n ↦ P.map (inc U)) ∧
      (∀ U, P.real {ω | inc U ω = true} = p) ∧
      (∀ U, Measurable (inc U)) ∧
      (∀ U, Measurable (sgn U)) ∧
      (P.map (fun ω ↦ (fun U ↦ inc U ω, fun U ↦ sgn U ω)) =
        μ_inc.prod (Measure.pi fun _ : Fin k → Fin n ↦ rademacherMeasure)) := by
  classical
  obtain ⟨_, _, inc, sgn, hIndep, hinc_m, hsgn_m, hind_pair, hinc_p, hsgn_law, hH_eq, hb_eq⟩ :=
    (isRandomKXOR_def P p H b).mp hR
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let μ_inc : Measure ((Fin k → Fin n) → Bool) := Measure.pi fun U ↦ P.map (inc U)
  let μ_sgn : Measure ((Fin k → Fin n) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  have : ∀ U, IsProbabilityMeasure (P.map (inc U)) :=
    fun U ↦ (HasLaw.isProbabilityMeasure_iff ⟨(hinc_m U).aemeasurable, rfl⟩).mp inferInstance
  have hpi_law : P.map (fun ω U ↦ (inc U ω, sgn U ω)) =
      Measure.pi fun U ↦ (P.map (inc U)).prod rademacherMeasure := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun U ↦
      ((hinc_m U).prodMk (hsgn_m U)).aemeasurable)).mp hIndep
    refine h1.trans (congrArg Measure.pi (funext fun U ↦ ?_))
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hinc_m U).aemeasurable (hsgn_m U).aemeasurable).mp
      (hind_pair U), (hsgn_law U).map_eq]
  let e := MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (Fin k → Fin n)
  have hmap_e : P.map (fun ω ↦ (fun U ↦ inc U ω, fun U ↦ sgn U ω)) =
      (Measure.pi fun U ↦ (P.map (inc U)).prod rademacherMeasure).map e := by
    rw [← hpi_law, Measure.map_map e.measurable
      (Measurable.of_eval fun U ↦ (hinc_m U).prodMk (hsgn_m U))]
    rfl
  have hsym : (μ_inc.prod μ_sgn).map e.symm =
      Measure.pi fun U ↦ (P.map (inc U)).prod rademacherMeasure := by
    symm
    refine Measure.pi_eq fun S hS ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hS)]
    have hmeas_pre : MeasurableSet (e.symm ⁻¹' Set.univ.pi S) :=
      (MeasurableSet.univ_pi hS).preimage e.symm.measurable
    rw [Measure.prod_apply hmeas_pre]
    have hfib : ∀ c : (Fin k → Fin n) → Bool,
        μ_sgn (Prod.mk c ⁻¹' (e.symm ⁻¹' Set.univ.pi S)) =
          ∏ U : Fin k → Fin n, rademacherMeasure {x | (c U, x) ∈ S U} := fun c ↦ by
      have heq : Prod.mk c ⁻¹' (e.symm ⁻¹' Set.univ.pi S) =
          Set.univ.pi fun U ↦ {x | (c U, x) ∈ S U} := by ext s; rfl
      rw [heq, Measure.pi_pi]
    simp_rw [hfib]
    have hprod_eq :
        ∫⁻ c, (∏ U : Fin k → Fin n, rademacherMeasure {x | (c U, x) ∈ S U}) ∂μ_inc =
        ∏ U : Fin k → Fin n, ∫⁻ b : Bool, rademacherMeasure {x | (b,
          x) ∈ S U} ∂(P.map (inc U)) := by
      rw [lintegral_fintype, Finset.prod_congr rfl (fun U _ ↦ lintegral_fintype _)]
      have h1 : ∀ c : (Fin k → Fin n) → Bool,
          (∏ U : Fin k → Fin n, rademacherMeasure {x | (c U, x) ∈ S U}) * μ_inc {c} =
          ∏ U : Fin k → Fin n, (P.map (inc U) {c U} * rademacherMeasure {x | (c U, x) ∈ S U}) :=
            fun c ↦ by
        rw [Measure.pi_singleton, mul_comm, ← Finset.prod_mul_distrib]
      simp_rw [h1]
      have h2 := Fintype.prod_sum (fun (U : Fin k → Fin n) (b : Bool) ↦
        P.map (inc U) {b} * rademacherMeasure {x | (b, x) ∈ S U})
      refine h2.symm.trans (Finset.prod_congr rfl fun U _ ↦
        Finset.sum_congr rfl fun b _ ↦ mul_comm _ _)
    rw [hprod_eq]
    refine Finset.prod_congr rfl fun U _ ↦ ?_
    rw [Measure.prod_apply (hS U)]; rfl
  have hpi_e : (Measure.pi fun U ↦ (P.map (inc U)).prod rademacherMeasure).map e =
      μ_inc.prod μ_sgn := by
    rw [← hsym, Measure.map_map e.measurable e.symm.measurable]; simp
  exact ⟨inc, sgn, μ_inc, inferInstance, inferInstance,
    hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst),
    hH_eq, hb_eq, rfl, hinc_p, hinc_m, hsgn_m, hmap_e.trans hpi_e⟩

lemma isRandomKXOR_cond_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {p : ℝ} {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hR : IsRandomKXOR P p H b)
    (GoodH : Finset (Fin k → Fin n) → Prop)
    (Bad : Finset (Fin k → Fin n) → ((Fin k → Fin n) → ℝ) → Prop)
    (hBad_meas : ∀ H₀, MeasurableSet {s : (Fin k → Fin n) → ℝ | Bad H₀ s})
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hcond : ∀ H₀, GoodH H₀ →
      (Measure.pi fun _ : Fin k → Fin n ↦ rademacherMeasure).real
        {s | Bad H₀ (fun U ↦ if U ∈ H₀ then s U else 0)} ≤ ε) :
    P.real {ω | Bad (H ω) (b ω)} ≤ P.real {ω | ¬ GoodH (H ω)} + ε := by
  classical
  obtain ⟨inc, sgn, μ_inc, _, _, _, hH_eq, hb_eq, _, _, hinc_m, hsgn_m, hlaw⟩ :=
    isRandomKXOR_law_decomposition hR
  let μ_sgn : Measure ((Fin k → Fin n) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  let cToH : ((Fin k → Fin n) → Bool) → Finset (Fin k → Fin n) :=
    fun c ↦ Finset.univ.filter fun U ↦ c U = true
  let E_prod : Set (((Fin k → Fin n) → Bool) × ((Fin k → Fin n) → ℝ)) :=
    {q | Bad (cToH q.1) (fun U ↦ if q.1 U then q.2 U else 0)}
  have hE_meas : MeasurableSet E_prod := by
    have hdis : E_prod = ⋃ c : (Fin k → Fin n) → Bool,
        ({c} : Set ((Fin k → Fin n) → Bool)) ×ˢ
          {s | Bad (cToH c) (fun U ↦ if c U then s U else 0)} := by ext ⟨c, s⟩; simp [E_prod]
    rw [hdis]
    refine MeasurableSet.iUnion fun c ↦ MeasurableSet.of_discrete.prod ?_
    have hsub_m : Measurable (fun s : (Fin k → Fin n) → ℝ ↦ fun U ↦ if c U then s U else 0) :=
      Measurable.of_eval fun U ↦ by
        by_cases hc : c U
        · simpa [hc] using measurable_pi_apply U
        · simp [hc]
    exact (hBad_meas (cToH c)).preimage hsub_m
  have hpre_eq : (fun ω ↦ (fun U ↦ inc U ω, fun U ↦ sgn U ω)) ⁻¹' E_prod =
    {ω | Bad (H ω) (b ω)} := by
    ext ω
    simp only [Set.mem_preimage, E_prod, Set.mem_ofPred_eq, cToH, ← hH_eq ω]
    have hb' : (fun U ↦ if inc U ω then sgn U ω else 0) = b ω := funext fun U ↦ (hb_eq ω U).symm
    rw [hb']
  have hmeas_map : Measurable (fun ω ↦ (fun U ↦ inc U ω, fun U ↦ sgn U ω)) :=
    (Measurable.of_eval hinc_m).prodMk (Measurable.of_eval hsgn_m)
  have hprob_eq : P.real {ω | Bad (H ω) (b ω)} = (μ_inc.prod μ_sgn).real E_prod := by
    rw [← hpre_eq, measureReal_def, ← Measure.map_apply hmeas_map hE_meas, hlaw, ← measureReal_def]
  have hbadH_eq : P.real {ω | ¬ GoodH (H ω)} = μ_inc.real {c | ¬ GoodH (cToH c)} := by
    have h1 : (fun ω ↦ (fun U ↦ inc U ω,
      fun U ↦ sgn U ω)) ⁻¹' ({c | ¬ GoodH (cToH c)} ×ˢ Set.univ) =
        {ω | ¬ GoodH (H ω)} := by ext ω; simp [cToH, ← hH_eq ω]
    rw [← h1, measureReal_def,
      ← Measure.map_apply hmeas_map (MeasurableSet.of_discrete.prod MeasurableSet.univ),
      hlaw, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  rw [hprob_eq, hbadH_eq, measureReal_def, Measure.prod_apply hE_meas, lintegral_fintype]
  have hfib_le : ∀ c : (Fin k → Fin n) → Bool,
      (μ_sgn (Prod.mk c ⁻¹' E_prod) * μ_inc {c}).toReal ≤
        (if ¬ GoodH (cToH c) then 1 else ε) * μ_inc.real {c} := fun c ↦ by
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    split_ifs with hng
    · have hEq : Prod.mk c ⁻¹' E_prod =
        {s | Bad (cToH c) (fun U ↦ if U ∈ cToH c then s U else 0)} := by
        ext s; simp [E_prod, cToH]
      rw [hEq]; exact hcond (cToH c) hng
    · exact measureReal_le_one
  calc (∑ c : (Fin k → Fin n) → Bool, μ_sgn (Prod.mk c ⁻¹' E_prod) * μ_inc {c}).toReal
      = ∑ c : (Fin k → Fin n) → Bool, (μ_sgn (Prod.mk c ⁻¹' E_prod) * μ_inc {c}).toReal :=
        ENNReal.toReal_sum fun c _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ ∑ c : (Fin k → Fin n) → Bool, (if ¬ GoodH (cToH c) then 1 else ε) * μ_inc.real {c} :=
        Finset.sum_le_sum fun c _ ↦ hfib_le c
    _ ≤ ∑ c : (Fin k → Fin n) → Bool,
          ((if ¬ GoodH (cToH c) then (1 : ℝ) else 0) * μ_inc.real {c} + ε * μ_inc.real {c}) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        split_ifs <;> nlinarith [measureReal_nonneg (μ := μ_inc) (s := {c})]
    _ = (∑ c : (Fin k → Fin n) → Bool, if ¬ GoodH (cToH c) then μ_inc.real {c} else 0) +
          ε * ∑ c : (Fin k → Fin n) → Bool, μ_inc.real {c} := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
    _ = μ_inc.real {c | ¬ GoodH (cToH c)} + ε := by
        congr 1
        · rw [← Finset.sum_filter, show μ_inc.real {c | ¬ GoodH (cToH c)} =
              ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ GoodH (cToH c)), μ_inc.real {c} by
            rw [← measureReal_biUnion_finset (fun c₁ _ c₂ _ h ↦ Set.disjoint_singleton.mpr h)
              (fun _ _ ↦ MeasurableSet.of_discrete)]
            congr 1; ext c; simp]
        · have htot : ∑ c : (Fin k → Fin n) → Bool, μ_inc.real {c} = 1 := by
            rw [← measureReal_biUnion_finset (fun c₁ _ c₂ _ h ↦ Set.disjoint_singleton.mpr h)
              (fun _ _ ↦ MeasurableSet.of_discrete)]
            have hu : (⋃ c ∈ (Finset.univ : Finset ((Fin k → Fin n) →
              Bool)), ({c} : Set _)) = Set.univ := by
              ext c; simp
            rw [hu, probReal_univ]
          rw [htot, mul_one]

/-- Block independence: functions of disjoint index blocks of an independent family are
mutually independent. -/
lemma iIndepFun_slice_comp {Ω ι β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω}
    {X : ι → Ω → β} (hIndep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {α : Type*} (block : α → Finset ι)
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (block a₁) (block a₂))
    (g : ∀ a : α, (↥(block a) → β) → γ) (hg : ∀ a, Measurable (g a)) :
    iIndepFun (fun a ω ↦ g a (fun j : ↥(block a) ↦ X j.1 ω)) P :=
  iIndepFun_block_comp (fun i ↦ (hmeas i).aemeasurable) hIndep block
    (fun _ _ h ↦ hdisj _ _ h) g hg


end Papers.arxiv_2608_18048
