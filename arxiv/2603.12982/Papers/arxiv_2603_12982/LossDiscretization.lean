module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.Stochastic.SiegelP3

import Mathlib.Topology.Algebra.Polynomial

/-!
# Stratified Reference-Interval Pullback and Order-3 Siegel–O'Brien ($P_3$) Discretization

Formalization of Sections 4.1–4.2 (*Loss Discretization*: *Vanilla Monte Carlo* and *Stratified
Monte Carlo Methods* with the *Order-3 Unbiased Quadrature Rule ($P_3$)*) of Herrera, Taylor,
Uriarte, Muga, Pardo, and van der Zee, *RUNNs: Ritz-Uzawa Neural Networks for Solving Variational
Problems* (`arXiv:2603.12982v2`):

- Reference-interval integrand `subintervalRefIntegrand` ($L_i(\hat{x})$ on $(-1, 1)$) and
  partition integral decomposition (`integral_Ioo_eq_volume_mul_subintervalRefIntegrand`,
  `integral_partition_eq_sum_subintervalRefIntegrand`).
- Composite $K$-stratum $P_3$ collocation count `siegelP3CollocationCount` ($N_K = 3 K$),
  unbiasedness (`integral_compositeSiegelP3_refInterval`), cubic polynomial exactness and zero
  variance (`compositeSiegelP3_refInterval_poly_eq_integral`,
  `variance_compositeSiegelP3_refInterval_poly`), and explicit $\frac{729}{112} M_4^2 N_K^{-9}$
  variance scaling on $[-1, 1]$ (`variance_compositeSiegelP3_refInterval_le`).

## Main declarations

- `Papers.arxiv_2603_12982.subintervalRefIntegrand`,
  `Papers.arxiv_2603_12982.integral_Ioo_eq_volume_mul_subintervalRefIntegrand`,
  `Papers.arxiv_2603_12982.integral_partition_eq_sum_subintervalRefIntegrand`.
- `Papers.arxiv_2603_12982.siegelP3CollocationCount`,
  `Papers.arxiv_2603_12982.integral_compositeSiegelP3_refInterval`,
  `Papers.arxiv_2603_12982.compositeSiegelP3_refInterval_poly_eq_integral`,
  `Papers.arxiv_2603_12982.variance_compositeSiegelP3_refInterval_poly`,
  `Papers.arxiv_2603_12982.variance_compositeSiegelP3_refInterval_le`.

## Source correspondence

- `main.tex` (`arXiv:2603.12982v2`, Sections 4.1–4.2, lines 577–619):
  `subintervalRefIntegrand`, `integral_Ioo_eq_volume_mul_subintervalRefIntegrand`,
  `integral_partition_eq_sum_subintervalRefIntegrand`, `siegelP3CollocationCount`,
  `integral_compositeSiegelP3_refInterval`, `compositeSiegelP3_refInterval_poly_eq_integral`,
  `variance_compositeSiegelP3_refInterval_poly`, `variance_compositeSiegelP3_refInterval_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_12982

open PaperLib MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Polynomial RealInnerProductSpace

/-! ### Stratified Reference-Interval Pullback and Order-3 Siegel-O'Brien ($P_3$) Discretization -/

section LossDiscretization

/-- Transformed integrand $L_i(\hat{x}) = \frac{1}{2} L\bigl(\frac{b - a}{2} \hat{x} +
\frac{a + b}{2}\bigr)$ pulling an integral over $(a, b)$ back to $(-1, 1)$. -/
def subintervalRefIntegrand (a b : ℝ) (L : ℝ → ℝ) (xHat : ℝ) : ℝ :=
  (1 / 2 : ℝ) * L (((b - a) / 2) * xHat + (a + b) / 2)

theorem subintervalRefIntegrand_def (a b : ℝ) (L : ℝ → ℝ) (xHat : ℝ) :
    subintervalRefIntegrand a b L xHat =
      (1 / 2 : ℝ) * L (((b - a) / 2) * xHat + (a + b) / 2) := rfl

@[simp, grind =] theorem subintervalRefIntegrand_zero (a b xHat : ℝ) :
    subintervalRefIntegrand a b (0 : ℝ → ℝ) xHat = 0 := by simp [subintervalRefIntegrand_def]

@[simp] theorem subintervalRefIntegrand_const (a b c xHat : ℝ) :
    subintervalRefIntegrand a b (fun _ ↦ c) xHat = (1 / 2 : ℝ) * c := rfl

@[simp, grind =] theorem subintervalRefIntegrand_neg_one_one (L : ℝ → ℝ) (xHat : ℝ) :
    subintervalRefIntegrand (-1) 1 L xHat = (1 / 2 : ℝ) * L xHat := by
  rw [subintervalRefIntegrand_def]; congr 1; congr 1; ring

theorem subintervalRefIntegrand_add (a b : ℝ) (L₁ L₂ : ℝ → ℝ) (xHat : ℝ) :
    subintervalRefIntegrand a b (fun x ↦ L₁ x + L₂ x) xHat =
      subintervalRefIntegrand a b L₁ xHat + subintervalRefIntegrand a b L₂ xHat := by
  simp only [subintervalRefIntegrand_def]; ring

theorem subintervalRefIntegrand_smul (a b c : ℝ) (L : ℝ → ℝ) (xHat : ℝ) :
    subintervalRefIntegrand a b (fun x ↦ c * L x) xHat =
      c * subintervalRefIntegrand a b L xHat := by
  simp only [subintervalRefIntegrand_def]; ring

/-- Affine pullback of $\int_{(a, b)} L(x)\,dx$ ($a \le b$) to $(-1, 1)$ scaled by $|(a, b)|$. -/
theorem integral_Ioo_eq_volume_mul_subintervalRefIntegrand {a b : ℝ} (hab : a ≤ b) (L : ℝ → ℝ) :
    ∫ x in Ioo a b, L x =
      volume.real (Ioo a b) * ∫ xHat in Ioo (-1 : ℝ) 1, subintervalRefIntegrand a b L xHat := by
  have hvol : volume.real (Ioo a b) = b - a := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [Quadrature.integral_Ioo_affine_pullback hab L, hvol]
  simp_rw [subintervalRefIntegrand_def, integral_const_mul]; ring

/-- Decomposition of $\int_{\mathrm{Dom}} L(x)\,dx$ over a pairwise disjoint finite open-interval
partition $\mathrm{Dom} = \bigcup_{i = 0}^{K - 1} (a_i, b_i)$ ($a_i \le b_i$) into reference
integrals on $(-1, 1)$. -/
theorem integral_partition_eq_sum_subintervalRefIntegrand {K : ℕ} {a b : Fin K → ℝ}
    {Dom : Set ℝ} (hDom : Dom = ⋃ i : Fin K, Ioo (a i) (b i)) (hab : ∀ i : Fin K, a i ≤ b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    {L : ℝ → ℝ} (hL : IntegrableOn L Dom volume) :
    ∫ x in Dom, L x =
      ∑ i : Fin K, volume.real (Ioo (a i) (b i)) *
        ∫ xHat in Ioo (-1 : ℝ) 1, subintervalRefIntegrand (a i) (b i) L xHat := by
  rw [Quadrature.setIntegral_iUnion_partition volume hDom (fun _ ↦ measurableSet_Ioo) hdisj hL]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_Ioo_eq_volume_mul_subintervalRefIntegrand (hab i) L

/-- Total number of collocation points $N_K = 3 K$ for composite order-3 Siegel-O'Brien ($P_3$)
quadrature across $K$ subintervals. -/
def siegelP3CollocationCount (K : ℕ) : ℕ := 3 * K

theorem siegelP3CollocationCount_def (K : ℕ) : siegelP3CollocationCount K = 3 * K := rfl

@[simp, grind =] theorem siegelP3CollocationCount_zero : siegelP3CollocationCount 0 = 0 := rfl

@[simp, grind =] theorem siegelP3CollocationCount_succ (K : ℕ) :
    siegelP3CollocationCount (K + 1) = siegelP3CollocationCount K + 3 := by
  simp only [siegelP3CollocationCount_def]; ring

@[simp, grind =] theorem cast_siegelP3CollocationCount (K : ℕ) :
    (siegelP3CollocationCount K : ℝ) = 3 * (K : ℝ) := by simp [siegelP3CollocationCount_def]

/-- Unbiasedness of the $K$-panel composite Siegel-O'Brien ($P_3$) estimator on $(-1, 1)$. -/
theorem integral_compositeSiegelP3_refInterval {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {L : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hL : IntegrableOn L (Ioo (-1 : ℝ) 1) volume) {Y : Fin K → Ω_prob → ℝ}
    (hY : ∀ k : Fin K, HasLaw (Y k) Quadrature.siegelP3Measure P) :
    ∫ ω, Quadrature.compositeSiegelP3Estimator L (-1) 1 K Y ω ∂P =
      ∫ x in Ioo (-1 : ℝ) 1, L x := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [Quadrature.integral_compositeSiegelP3Estimator hle hK
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).2 hL) hY,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

/-- Pointwise cubic polynomial exactness of the $K$-panel composite Siegel-O'Brien ($P_3$)
estimator on $[-1, 1]$ for all $p \in \mathbb{R}[X]$ with $\deg p \le 3$, $K \ge 1$, and
$Y_k(\omega) \ne 0$. -/
theorem compositeSiegelP3_refInterval_poly_eq_integral {Ω_prob : Type*} (p : ℝ[X])
    (hp : p.degree ≤ 3) {K : ℕ} (hK : 1 ≤ K) {Y : Fin K → Ω_prob → ℝ} {ω : Ω_prob}
    (hY : ∀ k : Fin K, Y k ω ≠ 0) :
    Quadrature.compositeSiegelP3Estimator (fun x ↦ p.eval x) (-1) 1 K Y ω =
      ∫ x in Ioo (-1 : ℝ) 1, p.eval x := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hnat : p.natDegree ≤ 3 := Polynomial.natDegree_le_of_degree_le hp
  have hpanel (k : Fin K) :
      Quadrature.siegelP3RuleOn (fun x ↦ p.eval x)
          (Quadrature.uniformSubintervalLeft (-1) 1 K k)
          (Quadrature.uniformSubintervalRight (-1) 1 K k) (Y k ω) =
        ∫ x in Quadrature.uniformSubintervalLeft (-1) 1 K k..
          Quadrature.uniformSubintervalRight (-1) 1 K k, p.eval x := by
    set ak := Quadrature.uniformSubintervalLeft (-1) 1 K k
    set bk := Quadrature.uniformSubintervalRight (-1) 1 K k
    let aff : ℝ[X] := Polynomial.C ((bk - ak) / 2) * Polynomial.X + Polynomial.C ((ak + bk) / 2)
    let q : ℝ[X] := p.comp aff
    have hdeg_aff : aff.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
    have hdeg_q : q.natDegree ≤ 3 := p.natDegree_comp_le.trans (by nlinarith [hnat, hdeg_aff])
    have hfun : (fun y : ℝ ↦ p.eval (((bk - ak) / 2) * y + (ak + bk) / 2)) = fun y ↦ q.eval y := by
      ext y; simp [q, aff]
    rw [Quadrature.siegelP3RuleOn_def, hfun,
      Quadrature.siegelP3Rule_poly_eq_integral q hdeg_q (hY k)]
    simp_rw [← hfun]
    exact (Quadrature.intervalIntegral_affine_pullback_symm ak bk (fun x ↦ p.eval x)).symm
  rw [Quadrature.compositeSiegelP3Estimator_def]; simp_rw [hpanel]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub (j : ℕ) (hj : j ≤ K) :
      (-1 : ℝ) + (j : ℝ) * ((1 - (-1 : ℝ)) / K) ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hle]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hw : 0 ≤ (1 - (-1 : ℝ)) / K := div_nonneg (by norm_num) hKpos.le
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) ≤ K) hw
    rw [mul_div_cancel₀ _ hK0] at hmul
    exact ⟨by nlinarith, by linarith⟩
  have hsum : ∑ k : Fin K, ∫ x in Quadrature.uniformSubintervalLeft (-1) 1 K k..
        Quadrature.uniformSubintervalRight (-1) 1 K k, p.eval x =
      ∑ j ∈ Finset.range K, ∫ x in ((-1 : ℝ) + (j : ℝ) * ((1 - (-1 : ℝ)) / K))..
        ((-1 : ℝ) + ((j + 1 : ℕ) : ℝ) * ((1 - (-1 : ℝ)) / K)), p.eval x := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [Quadrature.uniformSubintervalLeft_def, Quadrature.uniformSubintervalRight_def,
        Nat.cast_add]
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals (fun j hj ↦
    (p.continuous.intervalIntegrable (-1) 1).mono_set
      (uIcc_subset_uIcc (hsub j (le_of_lt hj)) (hsub (j + 1) hj)))]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [show (-1 : ℝ) + (K : ℝ) * ((1 - (-1 : ℝ)) / K) = 1 by field_simp [hK0]; ring,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

/-- Zero variance of the $K$-panel composite Siegel-O'Brien ($P_3$) estimator on $[-1, 1]$ for all
polynomials $p \in \mathbb{R}[X]$ of degree at most $3$ whenever $K \ge 1$ and $Y_k \sim \nu_3$. -/
theorem variance_compositeSiegelP3_refInterval_poly {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} (p : ℝ[X]) (hp : p.degree ≤ 3) {K : ℕ} (hK : 1 ≤ K)
    {Y : Fin K → Ω_prob → ℝ} (hY : ∀ k : Fin K, HasLaw (Y k) Quadrature.siegelP3Measure P) :
    Var[Quadrature.compositeSiegelP3Estimator (fun x ↦ p.eval x) (-1) 1 K Y; P] = 0 := by
  have hk0 : Fin K := ⟨0, by omega⟩
  have hprob : IsProbabilityMeasure P := ⟨by
    rw [← preimage_univ (f := Y hk0),
      ← Measure.map_apply_of_aemeasurable (hY hk0).aemeasurable MeasurableSet.univ,
      (hY hk0).map_eq, measure_univ]⟩
  have hae_k (k : Fin K) : ∀ᵐ ω ∂P, Y k ω ≠ 0 := by
    have hpre : P (Y k ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hY k).aemeasurable measurableSet_Ioo.compl,
        (hY k).map_eq]
      exact Quadrature.ae_mem_Ioo_siegelP3Measure
    filter_upwards [ae_iff.2 hpre] with ω hω using (mem_Ioo.1 hω).1.ne'
  have hae : Quadrature.compositeSiegelP3Estimator (fun x ↦ p.eval x) (-1) 1 K Y =ᵐ[P]
      fun _ ↦ ∫ x in Ioo (-1 : ℝ) 1, p.eval x := by
    filter_upwards [ae_all_iff.2 hae_k] with ω hω
    exact compositeSiegelP3_refInterval_poly_eq_integral p hp hK hω
  rw [variance_congr hae, variance_eq_integral aemeasurable_const]; simp

/-- Explicit $\mathcal{O}(N_K^{-9})$ variance bound for the $K$-panel composite Siegel-O'Brien
($P_3$) estimator on $[-1, 1]$ in terms of $N_K = 3 K$:
$\mathrm{Var}_P[\widehat{I}_{P_3, K}(L, -1, 1; Y)] \le \frac{729}{112} M_4^2 N_K^{-9}$. -/
theorem variance_compositeSiegelP3_refInterval_le {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {L : ℝ → ℝ} {M4 : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hL : ContDiffOn ℝ 4 L (Icc (-1) 1))
    (hM4 : ∀ t ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 4 L t| ≤ M4)
    {Y : Fin K → Ω_prob → ℝ} (hY : ∀ k : Fin K, HasLaw (Y k) Quadrature.siegelP3Measure P)
    (hindep : Pairwise fun k₁ k₂ ↦ IndepFun (Y k₁) (Y k₂) P) :
    Var[Quadrature.compositeSiegelP3Estimator L (-1) 1 K Y; P] ≤
      (729 / 112 : ℝ) * M4 ^ 2 * ((siegelP3CollocationCount K : ℝ) ^ (-9 : ℤ)) := by
  have h := Quadrature.variance_compositeSiegelP3Estimator_evalCount_le
    (by norm_num : (-1 : ℝ) ≤ 1) hK hL hM4 hY hindep
  rw [cast_siegelP3CollocationCount]
  exact h.trans_eq (by ring)

end LossDiscretization


end Papers.arxiv_2603_12982

end
