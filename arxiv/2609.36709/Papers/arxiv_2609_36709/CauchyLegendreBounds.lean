module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.BernsteinChebyshev

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Cauchy Derivative Bounds and Repaired Legendre Coefficient Decay (`arXiv:2609.36709`)

Establishes complex Cauchy derivative bounds and the repaired multivariate Cauchy estimate for
Legendre coefficients `legCoeff f n` of $(\bm{b}, \varepsilon; \mathcal{Y})$-holomorphic functions
(`IsBEpsHolomorphicExt` / `UnitHoloBall`).

## Main declarations

- `deriv_norm_le_of_differentiableOn_closedBall`, `deriv_norm_le_of_differentiableOn_ball`:
  Cauchy first-derivative bounds on complex discs.
- `norm_legCoeff_le_of_isBEpsHolomorphicExt` and `norm_legCoeff_le_of_mem_UnitHoloBall`: repaired
  Cauchy coefficient decay bound
  $\|c_{\bm{n}}(f)\| \le M \prod_{k \in \mathrm{supp}(\bm{n})} \frac{2 \rho_k}{\rho_k - 1}
  \rho_k^{-n_k}$.

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.2`, repaired
`Eq. Leg-coeffics-bd`).
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

@[expose] public section

/-! ### 1. Cauchy Derivative Bounds and Repaired Legendre Coefficient Decay -/

section CauchyLegendreBound

/-- Cauchy first-derivative estimate: if $g : \mathbb{C} \to E$ is complex differentiable on
$\overline{B}(c, R)$ ($R > 0$) and bounded by $M \ge 0$ on the boundary sphere $\partial B(c, R)$,
then $\|g'(c)\| \le M / R$. -/
theorem deriv_norm_le_of_differentiableOn_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℂ → E} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.closedBall c R))
    (hbd : ∀ z ∈ Metric.sphere c R, ‖g z‖ ≤ M) :
    ‖deriv g c‖ ≤ M / R := by
  have hcif := DifferentiableOn.deriv_eq_smul_circleIntegral hR hg
  have hnorm_lhs : ‖(2 * Real.pi * Complex.I) • deriv g c‖ = (2 * Real.pi) * ‖deriv g c‖ := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hnorm_int :
      ‖∮ z in C(c, R), (1 / (z - c) ^ 2) • g z‖ ≤ 2 * Real.pi * R * (M / R ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz ↦ ?_
    have hz_dist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [norm_smul, one_div, norm_inv, norm_pow, hz_dist, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hbd z hz) (sq_nonneg R)
  have heq : ‖(2 * Real.pi * Complex.I) • deriv g c‖ =
      ‖∮ z in C(c, R), (1 / (z - c) ^ 2) • g z‖ := by rw [← hcif]
  rw [hnorm_lhs] at heq
  have hle : (2 * Real.pi) * ‖deriv g c‖ ≤ (2 * Real.pi) * (M / R) :=
    heq.le.trans (hnorm_int.trans_eq (by field_simp [Real.pi_pos.ne', hR.ne']))
  exact le_of_mul_le_mul_left hle Real.two_pi_pos

/-- Cauchy derivative estimate for functions holomorphic on an open ball $B(c, 2r)$. -/
theorem deriv_norm_le_of_differentiableOn_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℂ → E} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball c (2 * r)))
    (hbd : ∀ z ∈ Metric.ball c (2 * r), ‖g z‖ ≤ M) {w : ℂ} (hw : w ∈ Metric.ball c r) :
    ‖deriv g w‖ ≤ M / r := by
  have hsub : Metric.closedBall w r ⊆ Metric.ball c (2 * r) := by
    intro ζ hζ
    rw [Metric.mem_closedBall] at hζ
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle ζ w c]
  exact deriv_norm_le_of_differentiableOn_closedBall hr (hg.mono hsub)
    fun ζ hζ ↦ hbd ζ (hsub (Metric.sphere_subset_closedBall hζ))

private lemma exists_eq_sum_legendre_map {p : Polynomial ℝ} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range n,
      Polynomial.C (c k) * (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ) := by
  induction n generalizing p with
  | zero =>
      have hp0 : p = 0 := by
        by_contra hne
        rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hp
        omega
      exact ⟨fun _ ↦ 0, by simp [hp0]⟩
  | succ n ih =>
      by_cases hlt : p.degree < (n : WithBot ℕ)
      · obtain ⟨c, hc⟩ := ih hlt
        refine ⟨fun k ↦ if k < n then c k else 0, ?_⟩
        rw [Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
        rw [hc]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
      · have hp_ne : p ≠ 0 := by rintro rfl; exact hlt (by simp)
        have hdeg : p.natDegree = n := by
          rw [Polynomial.degree_eq_natDegree hp_ne] at hp hlt
          have h1 := Nat.cast_lt.mp hp
          have h2 : ¬ p.natDegree < n := fun h ↦ hlt (Nat.cast_lt.mpr h)
          omega
        let L : Polynomial ℝ := (PaperLib.Polynomial.legendre n).map (algebraMap ℚ ℝ)
        have hL_ne : L ≠ 0 := by
          intro hz
          have h1 : L.eval 1 = 0 := by rw [hz, Polynomial.eval_zero]
          simp only [L, Polynomial.eval_map, ← Polynomial.aeval_def,
            PaperLib.Polynomial.aeval_one_legendre, one_ne_zero] at h1
        have hL_deg : L.natDegree = n := by
          rw [show L = Polynomial.jacobiPoly ℝ 0 0 n from Polynomial.legendre_map_eq_jacobiPoly ℝ n]
          exact Polynomial.natDegree_jacobiPoly 0 0 n fun k _ ↦ by
            exact_mod_cast (Nat.succ_ne_zero (k + n) : k + n + 1 ≠ 0)
        let α : ℝ := p.leadingCoeff / L.leadingCoeff
        let q : Polynomial ℝ := p - Polynomial.C α * L
        have hq_deg : q.degree < (n : WithBot ℕ) := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · refine (Polynomial.degree_lt_iff_coeff_zero q n).mpr fun m hm ↦ ?_
            have hq_nat : q.natDegree < n := by
              refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans
                (max_le hdeg.le ((Polynomial.natDegree_C_mul_le _ _).trans hL_deg.le)))
                fun hq_eq ↦ Polynomial.leadingCoeff_ne_zero.mpr hq0 ?_
              rw [Polynomial.leadingCoeff, hq_eq]
              simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                show p.coeff n = p.leadingCoeff by rw [← hdeg, Polynomial.coeff_natDegree],
                show L.coeff n = L.leadingCoeff by rw [← hL_deg, Polynomial.coeff_natDegree], α]
              field_simp [Polynomial.leadingCoeff_ne_zero.mpr hL_ne]
              ring
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hq_nat hm)
        obtain ⟨c, hc⟩ := ih hq_deg
        refine ⟨fun k ↦ if k < n then c k else α, ?_⟩
        rw [Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte]
        have hsum : ∑ k ∈ Finset.range n,
            Polynomial.C (if k < n then c k else α) *
              (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ) = q := by
          rw [hc]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
        rw [hsum]
        dsimp only [q, L]
        abel

private lemma oneDim_legCoeff_cauchy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ρ M : ℝ} (hρ : 1 < ρ) {k : ℕ} (hk : 1 ≤ k) {g : ℂ → E}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hbd : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖g w‖ ≤ M) :
    ‖∫ x : ℝ, (univLegPoly k x : ℂ) • g (x : ℂ)
        ∂(TauCeti.Probability.uniformMeasure (-1) 1)‖ ≤
      M * (2 * ρ / (ρ - 1)) * ρ ^ (-(k : ℤ)) := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  let c : ℕ → E := vectorChebyshevCoeff g
  have hcn : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ 2 * M * ρ ^ (-(n : ℤ)) := fun n hn ↦
    norm_vectorChebyshevCoeff_le hρ hg hbd hn
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom : Summable (fun n : ℕ ↦ ‖c n‖) := by
    have hbase : Summable (fun n : ℕ ↦ (2 * M) * (ρ⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr hρ_pos.le) hinv_lt).mul_left (2 * M)
    rw [← summable_nat_add_iff 1] at hbase ⊢
    refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    calc ‖c (n + 1)‖
      _ ≤ 2 * M * ρ ^ (-((n + 1 : ℕ) : ℤ)) := hcn (n + 1) h1
      _ = (2 * M) * (ρ⁻¹) ^ (n + 1) := by rw [zpow_neg, zpow_natCast, inv_pow, mul_assoc]
  let term : ℕ → ℝ → E := fun n x ↦
    ((univLegPoly k x * (Polynomial.Chebyshev.T ℝ n).eval x : ℝ) : ℂ) • c n
  have hae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1 := by
    have hIoc : μ (Set.Ioc (-1 : ℝ) 1) = 1 := by
      rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
        show (1 : ℝ) - (-1) = 2 by norm_num]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    have hcompl : μ (Set.Ioc (-1 : ℝ) 1)ᶜ = 0 := by
      rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), hIoc, measure_univ, tsub_self]
    exact (ae_iff.mpr hcompl).mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx
  have hterm_meas : ∀ n : ℕ, AEStronglyMeasurable (term n) μ := fun n ↦ by
    have hc1 : Continuous fun x : ℝ ↦
        ((univLegPoly k x * (Polynomial.Chebyshev.T ℝ n).eval x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_univLegPoly k).mul (Polynomial.Chebyshev.T ℝ n).continuous)
    exact (hc1.smul continuous_const).aestronglyMeasurable
  have hterm_bound : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ‖term n x‖ ≤ Real.sqrt (2 * (k : ℝ) + 1) * ‖c n‖ := fun n ↦
    hae_Icc.mono fun x hx ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hψ := abs_univLegPoly_le_of_mem_Icc k hx
      have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr hx)
      calc |univLegPoly k x| * |(Polynomial.Chebyshev.T ℝ n).eval x| * ‖c n‖
        _ ≤ (Real.sqrt (2 * (k : ℝ) + 1) * 1) * ‖c n‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hψ hT (abs_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ = Real.sqrt (2 * (k : ℝ) + 1) * ‖c n‖ := by rw [mul_one]
  have hterm_int : ∀ n : ℕ, Integrable (term n) μ := fun n ↦
    Integrable.of_bound (hterm_meas n) (Real.sqrt (2 * (k : ℝ) + 1) * ‖c n‖) (hterm_bound n)
  have hint_sum_norm : Summable (fun n : ℕ ↦ ∫ x, ‖term n x‖ ∂μ) := by
    refine (hgeom.mul_left (Real.sqrt (2 * (k : ℝ) + 1))).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have h1 := integral_mono_ae (hterm_int n).norm (integrable_const _) (hterm_bound n)
    simpa [integral_const, probReal_univ] using h1
  have htsum_eq : ∀ᵐ x ∂μ, (univLegPoly k x : ℂ) • g (x : ℂ) = ∑' n : ℕ, term n x :=
    hae_Icc.mono fun x hx ↦ by
      have hw : (x : ℂ) ∈ Complex.bernsteinEllipse ρ :=
        Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩
      have hsum := hasSum_vectorChebyshevCoeff hρ hg hw
      have hsmul : HasSum (fun n : ℕ ↦
            (univLegPoly k x : ℂ) • ((Polynomial.Chebyshev.T ℂ n).eval (x : ℂ) • c n))
          ((univLegPoly k x : ℂ) • g (x : ℂ)) :=
        HasSum.const_smul (univLegPoly k x : ℂ) hsum
      have hcongr : (fun n : ℕ ↦
            (univLegPoly k x : ℂ) • ((Polynomial.Chebyshev.T ℂ n).eval (x : ℂ) • c n)) =
          fun n ↦ term n x := by
        ext n
        dsimp only [term]
        rw [smul_smul, ← Complex.coe_algebraMap,
          ← Polynomial.Chebyshev.algebraMap_eval_T (R := ℝ) (R' := ℂ) x (n : ℤ),
          Complex.coe_algebraMap, ← Complex.ofReal_mul]
      rw [hcongr] at hsmul
      exact hsmul.tsum_eq.symm
  have hint_eq :
      ∫ x : ℝ, (univLegPoly k x : ℂ) • g (x : ℂ) ∂μ = ∑' n : ℕ, ∫ x, term n x ∂μ := by
    rw [integral_congr_ae htsum_eq,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hint_sum_norm]
  have hint_term : ∀ n : ℕ, ∫ x, term n x ∂μ =
      ((∫ x, univLegPoly k x * (Polynomial.Chebyshev.T ℝ n).eval x ∂μ : ℝ) : ℂ) • c n := fun n ↦ by
    have heq : term n = fun x ↦
        (univLegPoly k x * (Polynomial.Chebyshev.T ℝ n).eval x) • c n := by
      ext x; dsimp only [term]; rfl
    rw [heq, integral_smul_const]
    rfl
  have hcoeff_zero : ∀ n : ℕ, n < k →
      ∫ x, univLegPoly k x * (Polynomial.Chebyshev.T ℝ n).eval x ∂μ = 0 := fun n hnk ↦ by
    have hdeg : (Polynomial.Chebyshev.T ℝ n).degree < (k : WithBot ℕ) := by
      have hnat : (Polynomial.Chebyshev.T ℝ n).natDegree = n := by
        rw [Polynomial.Chebyshev.natDegree_T]; simp
      by_cases h0 : Polynomial.Chebyshev.T ℝ n = 0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt]
        omega
    obtain ⟨a, ha⟩ := exists_eq_sum_legendre_map hdeg
    have heq_fn : (fun x : ℝ ↦ univLegPoly k x * (Polynomial.Chebyshev.T ℝ n).eval x) =
        fun x ↦ ∑ j ∈ Finset.range k,
          (a j / Real.sqrt (2 * (j : ℝ) + 1)) * (univLegPoly k x * univLegPoly j x) := by
      ext x
      rw [ha, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← Polynomial.aeval_def]
      have hpos : 0 < Real.sqrt (2 * (j : ℝ) + 1) := by positivity
      have huv : univLegPoly j x =
          Real.sqrt (2 * (j : ℝ) + 1) * Polynomial.aeval x (PaperLib.Polynomial.legendre j) := rfl
      rw [huv]
      field_simp [hpos.ne']
    have hint_j : ∀ j ∈ Finset.range k,
        Integrable (fun x : ℝ ↦
          (a j / Real.sqrt (2 * (j : ℝ) + 1)) * (univLegPoly k x * univLegPoly j x)) μ :=
      fun j _ ↦ by
        have hcont : Continuous fun x : ℝ ↦
            (a j / Real.sqrt (2 * (j : ℝ) + 1)) * (univLegPoly k x * univLegPoly j x) :=
          continuous_const.mul ((continuous_univLegPoly k).mul (continuous_univLegPoly j))
        refine Integrable.of_bound hcont.aestronglyMeasurable
            (|a j / Real.sqrt (2 * (j : ℝ) + 1)| *
              (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1))) ?_
        filter_upwards [hae_Icc] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_univLegPoly_le_of_mem_Icc k hx)
            (abs_univLegPoly_le_of_mem_Icc j hx) (abs_nonneg _) (Real.sqrt_nonneg _))
          (abs_nonneg _)
    rw [heq_fn, integral_finsetSum (Finset.range k) hint_j]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_const_mul, integral_univLegPoly_mul_uniformMeasure k j]
    have hkj : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [hkj]
  have hcoeff_cs : ∀ n : ℕ,
      |∫ x, univLegPoly k x * (Polynomial.Chebyshev.T ℝ n).eval x ∂μ| ≤ 1 := fun n ↦ by
    let α_x : ℝ → ℝ := fun x ↦ univLegPoly k x
    let β_x : ℝ → ℝ := fun x ↦ (Polynomial.Chebyshev.T ℝ n).eval x
    have hα_int : Integrable (fun x ↦ α_x x ^ 2) μ := by
      have hbd : ∀ᵐ x ∂μ, ‖α_x x ^ 2‖ ≤ 2 * (k : ℝ) + 1 := hae_Icc.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have hψ := abs_univLegPoly_le_of_mem_Icc k hx
        calc |univLegPoly k x| ^ 2 ≤ Real.sqrt (2 * (k : ℝ) + 1) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hψ 2
          _ = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      exact Integrable.of_bound ((continuous_univLegPoly k).pow 2).aestronglyMeasurable _ hbd
    have hβ_int : Integrable (fun x ↦ β_x x ^ 2) μ := by
      have hbd : ∀ᵐ x ∂μ, ‖β_x x ^ 2‖ ≤ 1 := hae_Icc.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr hx)
        nlinarith [abs_nonneg (β_x x)]
      exact Integrable.of_bound
        ((Polynomial.Chebyshev.T ℝ n).continuous.pow 2).aestronglyMeasurable 1 hbd
    have hαβ_int : Integrable (fun x ↦ α_x x * β_x x) μ := by
      have hbd : ∀ᵐ x ∂μ, ‖α_x x * β_x x‖ ≤ Real.sqrt (2 * (k : ℝ) + 1) :=
        hae_Icc.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (abs_univLegPoly_le_of_mem_Icc k hx)
            (Polynomial.Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr hx))
            (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)
      exact Integrable.of_bound
        ((continuous_univLegPoly k).mul
          (Polynomial.Chebyshev.T ℝ n).continuous).aestronglyMeasurable
        _ hbd
    have hα_val : ∫ x, α_x x ^ 2 ∂μ = 1 := by
      dsimp only [α_x]
      simp_rw [sq]
      rw [integral_univLegPoly_mul_uniformMeasure k k]
      simp
    have hβ_val : ∫ x, β_x x ^ 2 ∂μ ≤ 1 := by
      have hpt : ∀ᵐ x ∂μ, β_x x ^ 2 ≤ 1 := hae_Icc.mono fun x hx ↦ by
        have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr hx)
        rw [← sq_abs]
        nlinarith [abs_nonneg (β_x x)]
      exact (integral_mono_ae hβ_int (integrable_const 1) hpt).trans_eq
        (by simp [integral_const, probReal_univ])
    have hsq_le : ∀ t : ℝ, 0 ≤ ∫ x, (α_x x + t * β_x x) ^ 2 ∂μ := fun t ↦
      integral_nonneg fun _ ↦ sq_nonneg _
    let B : ℝ := ∫ x, α_x x * β_x x ∂μ
    have hquad : ∀ t : ℝ, 0 ≤ 1 + 2 * B * t + t ^ 2 * (∫ x, β_x x ^ 2 ∂μ) := fun t ↦ by
      have hexp : (fun x ↦ (α_x x + t * β_x x) ^ 2) =
          fun x ↦ α_x x ^ 2 + (2 * t) * (α_x x * β_x x) + t ^ 2 * β_x x ^ 2 := by
        ext x; ring
      have h1 : Integrable (fun x ↦ α_x x ^ 2 + (2 * t) * (α_x x * β_x x)) μ :=
        hα_int.add (hαβ_int.const_mul (2 * t))
      have h2 : Integrable (fun x ↦ t ^ 2 * β_x x ^ 2) μ := hβ_int.const_mul (t ^ 2)
      have h0 := hsq_le t
      rw [hexp, integral_add h1 h2, integral_add hα_int (hαβ_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul, hα_val] at h0
      linarith
    have hdiscr := hquad (-B)
    have hB_nn : 0 ≤ ∫ x, β_x x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hB2_le : B ^ 2 ≤ 1 := by nlinarith [sq_nonneg B, hB_nn, hβ_val]
    exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact hB2_le)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖∫ x, term n x ∂μ‖) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hint_term n, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff_cs n)
  have htail_bound :
      ‖∑' n : ℕ, ∫ x, term n x ∂μ‖ ≤ M * (2 * ρ / (ρ - 1)) * ρ ^ (-(k : ℤ)) := by
    have h1 := norm_tsum_le_tsum_norm hnorm_sum
    have hzero_shift : (∑' n : ℕ, ‖∫ x, term n x ∂μ‖) =
        ∑' m : ℕ, ‖∫ x, term (m + k) x ∂μ‖ := by
      rw [← Summable.sum_add_tsum_nat_add k hnorm_sum]
      have hhead : ∑ n ∈ Finset.range k, ‖∫ x, term n x ∂μ‖ = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [hint_term n, hcoeff_zero n (Finset.mem_range.mp hn)]
          simp
      rw [hhead, zero_add]
    have htail_summ : Summable (fun m : ℕ ↦ (2 * M) * (ρ⁻¹) ^ (m + k)) := by
      have hbase := (summable_geometric_of_lt_one (inv_nonneg.mpr hρ_pos.le) hinv_lt).mul_left
        (2 * M)
      exact (summable_nat_add_iff k).mpr hbase
    have hle_tail : ∑' m : ℕ, ‖∫ x, term (m + k) x ∂μ‖ ≤
        ∑' m : ℕ, (2 * M) * (ρ⁻¹) ^ (m + k) := by
      refine Summable.tsum_le_tsum (fun m ↦ ?_) ((summable_nat_add_iff k).mpr hnorm_sum)
        htail_summ
      rw [hint_term (m + k), norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hm1 : 1 ≤ m + k := by omega
      have hcm := hcn (m + k) hm1
      calc |∫ x, univLegPoly k x * (Polynomial.Chebyshev.T ℝ (m + k)).eval x ∂μ| * ‖c (m + k)‖
        _ ≤ 1 * ‖c (m + k)‖ := mul_le_mul_of_nonneg_right (hcoeff_cs (m + k)) (norm_nonneg _)
        _ = ‖c (m + k)‖ := one_mul _
        _ ≤ 2 * M * ρ ^ (-((m + k : ℕ) : ℤ)) := hcm
        _ = (2 * M) * (ρ⁻¹) ^ (m + k) := by rw [zpow_neg, zpow_natCast, inv_pow, mul_assoc]
    have hgeom_val : ∑' m : ℕ, (2 * M) * (ρ⁻¹) ^ (m + k) =
        M * (2 * ρ / (ρ - 1)) * ρ ^ (-(k : ℤ)) := by
      have hpow : (fun m : ℕ ↦ (2 * M) * (ρ⁻¹) ^ (m + k)) =
          fun m ↦ ((2 * M) * (ρ⁻¹) ^ k) * (ρ⁻¹) ^ m := by
        ext m; rw [pow_add]; ring
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hρ_pos.le) hinv_lt]
      rw [zpow_neg, zpow_natCast, inv_pow]
      have hρ1 : ρ - 1 ≠ 0 := by linarith
      field_simp [hρ_pos.ne', hρ1]
    exact h1.trans (hzero_shift.symm ▸ hle_tail.trans_eq hgeom_val)
  rw [hint_eq]
  exact htail_bound

private lemma fin_legCoeff_cauchy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {M : ℝ} :
    ∀ {d : ℕ} (ρ : Fin d → ℝ) (_ : ∀ i, 1 < ρ i) (m : Fin d → ℕ) (_ : ∀ i, 1 ≤ m i)
      (G : (Fin d → ℂ) → E),
      ContinuousOn G {y | ∀ i, y i ∈ Complex.bernsteinEllipse (ρ i)} →
      (∀ y, (∀ i, y i ∈ Complex.bernsteinEllipse (ρ i)) → ‖G y‖ ≤ M) →
      (∀ y, (∀ i, y i ∈ Complex.bernsteinEllipse (ρ i)) → ∀ i : Fin d,
        DifferentiableOn ℂ (fun w ↦ G (Function.update y i w))
          (Complex.bernsteinEllipse (ρ i))) →
      ‖∫ y : Fin d → ℝ, (∏ i : Fin d, univLegPoly (m i) (y i) : ℂ) •
            G (fun i ↦ (y i : ℂ))
          ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1)‖ ≤
        M * ∏ i : Fin d, (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(m i : ℤ)) := by
  intro d
  induction d with
  | zero =>
      intro ρ _ m _ G _ hbd _
      let μ0 : Measure (Fin 0 → ℝ) :=
        Measure.pi fun _ : Fin 0 ↦ TauCeti.Probability.uniformMeasure (-1) 1
      have _ : IsProbabilityMeasure μ0 := by dsimp only [μ0]; infer_instance
      have hconst : (fun y : Fin 0 → ℝ ↦
            (∏ i : Fin 0, univLegPoly (m i) (y i) : ℂ) • G (fun i ↦ (y i : ℂ))) =
          fun _ ↦ G (fun i ↦ i.elim0) := by
        ext y
        simp [Subsingleton.elim (fun i ↦ (y i : ℂ)) (fun i ↦ i.elim0)]
      rw [hconst, integral_const, probReal_univ, one_smul, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one]
      exact hbd _ fun i ↦ i.elim0
  | succ d ih =>
      intro ρ hρ m hm G hG_cont hG_bd hG_diff
      let u := TauCeti.Probability.uniformMeasure (-1) 1
      let μ_succ : Measure (Fin (d + 1) → ℝ) := Measure.pi fun _ : Fin (d + 1) ↦ u
      let μ_d : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ u
      have _ : IsProbabilityMeasure u :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
      have _ : IsProbabilityMeasure μ_d := by dsimp only [μ_d]; infer_instance
      have _ : IsProbabilityMeasure μ_succ := by dsimp only [μ_succ]; infer_instance
      let e : (Fin (d + 1) → ℝ) ≃ᵐ (ℝ × (Fin d → ℝ)) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e μ_succ (u.prod μ_d) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ u) 0
      have hae_Icc_d : ∀ᵐ y' ∂μ_d, ∀ i : Fin d, y' i ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [ae_all_iff]
        intro i
        have hIoc : u (Set.Ioc (-1 : ℝ) 1) = 1 := by
          rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
            show (1 : ℝ) - (-1) = 2 by norm_num]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        have hcompl : u (Set.Ioc (-1 : ℝ) 1)ᶜ = 0 := by
          rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), hIoc, measure_univ, tsub_self]
        have hae1 : ∀ᵐ t ∂u, t ∈ Set.Icc (-1 : ℝ) 1 :=
          (ae_iff.mpr hcompl).mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht
        exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ u) i).tendsto_ae.eventually
          hae1
      let M' : ℝ := M * ∏ i : Fin d,
        (2 * ρ i.succ / (ρ i.succ - 1)) * (ρ i.succ) ^ (-(m i.succ : ℤ))
      let g : ℂ → E := fun w ↦ ∫ y' : Fin d → ℝ,
        (∏ i : Fin d, univLegPoly (m i.succ) (y' i) : ℂ) •
          G (Fin.cons w (fun i ↦ (y' i : ℂ))) ∂μ_d
      have hcons_mem : ∀ {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse (ρ 0))
          {y' : Fin d → ℂ} (hy' : ∀ i : Fin d, y' i ∈ Complex.bernsteinEllipse (ρ i.succ)),
          ∀ i : Fin (d + 1), (Fin.cons w y' : Fin (d + 1) → ℂ) i ∈
            Complex.bernsteinEllipse (ρ i) := by
        intro w hw y' hy' i
        cases i using Fin.cases with
        | zero => exact hw
        | succ j => exact hy' j
      have hg_bd : ∀ w ∈ Complex.bernsteinEllipse (ρ 0), ‖g w‖ ≤ M' := fun w hw ↦ by
        refine ih (fun i ↦ ρ i.succ) (fun i ↦ hρ i.succ) (fun i ↦ m i.succ) (fun i ↦ hm i.succ)
          (fun y' ↦ G (Fin.cons w y')) ?_ ?_ ?_
        · refine hG_cont.comp ?_ fun y' hy' ↦ hcons_mem hw hy'
          have hcont : Continuous fun y' : Fin d → ℂ ↦ (Fin.cons w y' : Fin (d + 1) → ℂ) := by
            rw [continuous_pi_iff]
            intro i
            cases i using Fin.cases with
            | zero => simpa using continuous_const
            | succ j => simpa using continuous_apply j
          exact hcont.continuousOn
        · exact fun y' hy' ↦ hG_bd _ (hcons_mem hw hy')
        · intro y' hy' j
          have hupd : (fun ζ ↦ G (Fin.cons w (Function.update y' j ζ))) =
              fun ζ ↦ G (Function.update (Fin.cons w y' : Fin (d + 1) → ℂ) j.succ ζ) := by
            funext ζ
            congr 1
            funext i
            refine Fin.cases
              (by rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm,
                Fin.cons_zero])
              (fun k ↦ by by_cases hkj : k = j <;> simp [hkj]) i
          rw [hupd]
          exact hG_diff (Fin.cons w y') (hcons_mem hw hy') j.succ
      let C_poly : ℝ := ∏ i : Fin d, Real.sqrt (2 * (m i.succ : ℝ) + 1)
      have hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse (ρ 0)) := by
        intro w₀ hw₀
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
          (Complex.isOpen_bernsteinEllipse (hρ 0)) w₀ hw₀
        let r' : ℝ := r / 2
        have hr'_pos : 0 < r' := half_pos hr_pos
        have hr'_ball : Metric.ball w₀ (2 * r') ⊆ Complex.bernsteinEllipse (ρ 0) := by
          have hr2 : 2 * r' = r := by dsimp [r']; ring
          rwa [hr2]
        let Φ : ℂ → (Fin d → ℝ) → E := fun w y' ↦
          (∏ i : Fin d, univLegPoly (m i.succ) (y' i) : ℂ) •
            G (Fin.cons w (fun i ↦ (y' i : ℂ)))
        let Φ' : ℂ → (Fin d → ℝ) → E := fun w y' ↦ deriv (Φ · y') w
        have hΦ_cont_y' : ∀ w ∈ Complex.bernsteinEllipse (ρ 0),
            ContinuousOn (Φ w) (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
          intro w hw
          have h1 : Continuous fun y' : Fin d → ℝ ↦
              ∏ i : Fin d, (univLegPoly (m i.succ) (y' i) : ℂ) :=
            continuous_finsetProd _ fun i _ ↦
              Complex.continuous_ofReal.comp
                ((continuous_univLegPoly (m i.succ)).comp (continuous_apply i))
          have h2 : Continuous fun y' : Fin d → ℝ ↦
              (Fin.cons w (fun i ↦ (y' i : ℂ)) : Fin (d + 1) → ℂ) := by
            rw [continuous_pi_iff]
            intro i
            cases i using Fin.cases with
            | zero => exact continuous_const
            | succ j => exact Complex.continuous_ofReal.comp (continuous_apply j)
          have hmaps : Set.MapsTo (fun y' : Fin d → ℝ ↦
                (Fin.cons w (fun i ↦ (y' i : ℂ)) : Fin (d + 1) → ℂ))
              (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)
              {y | ∀ i, y i ∈ Complex.bernsteinEllipse (ρ i)} := by
            intro y' hy'
            refine hcons_mem hw fun j ↦ ?_
            exact Complex.ofReal_Icc_subset_bernsteinEllipse (hρ j.succ)
              ⟨y' j, hy' j trivial, rfl⟩
          exact h1.continuousOn.smul (hG_cont.comp h2.continuousOn hmaps)
        have hK_meas : MeasurableSet (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) :=
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
        have hK_ae : ∀ᵐ y' ∂μ_d, y' ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1 :=
          hae_Icc_d.mono fun y' hy' i _ ↦ hy' i
        have hμd_rest : μ_d.restrict (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) = μ_d :=
          Measure.restrict_eq_self_of_ae_mem hK_ae
        have hΦ_meas : ∀ w ∈ Complex.bernsteinEllipse (ρ 0), AEStronglyMeasurable (Φ w) μ_d :=
          fun w hw ↦ hμd_rest ▸
            (hΦ_cont_y' w hw).aestronglyMeasurable (μ := μ_d) hK_meas
        have hΦ_diff : ∀ y' ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1),
            DifferentiableOn ℂ (Φ · y') (Complex.bernsteinEllipse (ρ 0)) := by
          intro y' hy'
          have hy'_mem : ∀ i : Fin d, (y' i : ℂ) ∈ Complex.bernsteinEllipse (ρ i.succ) := fun i ↦
            Complex.ofReal_Icc_subset_bernsteinEllipse (hρ i.succ) ⟨y' i, hy' i trivial, rfl⟩
          have hdiff_G : DifferentiableOn ℂ (fun w ↦ G (Fin.cons w fun i ↦ (y' i : ℂ)))
              (Complex.bernsteinEllipse (ρ 0)) := by
            let y0 : Fin (d + 1) → ℂ := Fin.cons w₀ fun i ↦ (y' i : ℂ)
            have hupd : (fun w ↦ G (Fin.cons w fun i ↦ (y' i : ℂ))) =
                fun w ↦ G (Function.update y0 0 w) := by
              funext w
              congr 1
              funext i
              refine Fin.cases (by simp [y0]) (fun j ↦ by simp [y0]) i
            rw [hupd]
            exact hG_diff y0 (hcons_mem hw₀ hy'_mem) 0
          exact hdiff_G.const_smul _
        have hΦ_int0 : Integrable (Φ w₀) μ_d := by
          refine Integrable.of_bound (hΦ_meas w₀ hw₀) (C_poly * M) ?_
          filter_upwards [hae_Icc_d] with y' hy'
          rw [norm_smul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
            Finset.abs_prod]
          have h1 : (∏ i : Fin d, |univLegPoly (m i.succ) (y' i)|) ≤ C_poly :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
              abs_univLegPoly_le_of_mem_Icc (m i.succ) (hy' i)
          have h2 : ‖G (Fin.cons w₀ fun i ↦ (y' i : ℂ))‖ ≤ M :=
            hG_bd _ (hcons_mem hw₀ fun i ↦
              Complex.ofReal_Icc_subset_bernsteinEllipse (hρ i.succ) ⟨y' i, hy' i, rfl⟩)
          exact mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        have hΦ'_meas : AEStronglyMeasurable (Φ' w₀) μ_d := by
          let seq : ℕ → ℂ := fun N ↦ Complex.ofReal (r' / ((N + 2 : ℕ) : ℝ))
          let Q : ℕ → (Fin d → ℝ) → E := fun N y' ↦ (seq N)⁻¹ • (Φ (w₀ + seq N) y' - Φ w₀ y')
          have hQ_meas : ∀ N : ℕ, AEStronglyMeasurable (Q N) μ_d := fun N ↦ by
            have hstep : w₀ + seq N ∈ Complex.bernsteinEllipse (ρ 0) := by
              refine hr'_ball ?_
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
              dsimp only [seq]
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
              have hlt : r' / ((N + 2 : ℕ) : ℝ) < r' := by
                refine div_lt_self hr'_pos ?_
                exact_mod_cast (by omega : 1 < N + 2)
              linarith
            exact ((hΦ_meas _ hstep).sub (hΦ_meas w₀ hw₀)).const_smul (seq N)⁻¹
          have hQ_lim : ∀ᵐ y' ∂μ_d, Filter.Tendsto (fun N ↦ Q N y') Filter.atTop (𝓝 (Φ' w₀ y')) :=
            hK_ae.mono fun y' hy' ↦ by
              have hda : HasDerivAt (Φ · y') (Φ' w₀ y') w₀ :=
                ((hΦ_diff y' hy' w₀ hw₀).differentiableAt
                  ((Complex.isOpen_bernsteinEllipse (hρ 0)).mem_nhds hw₀)).hasDerivAt
              have hlim := hda.tendsto_slope_zero
              have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝[≠] (0 : ℂ)) := by
                rw [tendsto_nhdsWithin_iff]
                refine ⟨?_, Filter.Eventually.of_forall fun N ↦ ?_⟩
                · have hr_t : Filter.Tendsto (fun N : ℕ ↦ r' / ((N + 2 : ℕ) : ℝ))
                      Filter.atTop (𝓝 0) := by
                    simpa using tendsto_const_nhds.div_atTop
                      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
                  have hcomp_t := Complex.continuous_ofReal.continuousAt.tendsto.comp hr_t
                  rw [Complex.ofReal_zero] at hcomp_t
                  exact hcomp_t
                · dsimp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff]
                  exact Complex.ofReal_ne_zero.mpr (div_pos hr'_pos (by positivity)).ne'
              exact (hlim.comp hseq_lim).congr fun N ↦ by
                simp [Q]
          exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hQ_meas hQ_lim
        have hΦ'_bound : ∀ᵐ y' ∂μ_d, ∀ w ∈ Metric.ball w₀ r', ‖Φ' w y'‖ ≤ (C_poly * M) / r' :=
          hK_ae.mono fun y' hy' w hw ↦ by
            have hdiff_ball : DifferentiableOn ℂ (Φ · y') (Metric.ball w₀ (2 * r')) :=
              (hΦ_diff y' hy').mono hr'_ball
            have hbd_ball : ∀ ζ ∈ Metric.ball w₀ (2 * r'), ‖Φ ζ y'‖ ≤ C_poly * M := fun ζ hζ ↦ by
              dsimp only [Φ]
              rw [norm_smul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
                Finset.abs_prod]
              have h1 : (∏ i : Fin d, |univLegPoly (m i.succ) (y' i)|) ≤ C_poly :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
                  abs_univLegPoly_le_of_mem_Icc (m i.succ) (hy' i trivial)
              have h2 : ‖G (Fin.cons ζ fun i ↦ (y' i : ℂ))‖ ≤ M :=
                hG_bd _ (hcons_mem (hr'_ball hζ) fun i ↦
                  Complex.ofReal_Icc_subset_bernsteinEllipse (hρ i.succ) ⟨y' i, hy' i trivial, rfl⟩)
              exact mul_le_mul h1 h2 (norm_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
            exact deriv_norm_le_of_differentiableOn_ball hr'_pos hdiff_ball hbd_ball hw
        have hΦ_hasDeriv : ∀ᵐ y' ∂μ_d, ∀ w ∈ Metric.ball w₀ r',
            HasDerivAt (Φ · y') (Φ' w y') w :=
          hK_ae.mono fun y' hy' w hw ↦ by
            have hw_in : w ∈ Complex.bernsteinEllipse (ρ 0) :=
              hr'_ball (Metric.ball_subset_ball (by linarith) hw)
            exact ((hΦ_diff y' hy' w hw_in).differentiableAt
              ((Complex.isOpen_bernsteinEllipse (hρ 0)).mem_nhds hw_in)).hasDerivAt
        have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
          (Metric.ball_mem_nhds w₀ hr'_pos)
          (eventually_of_mem ((Complex.isOpen_bernsteinEllipse (hρ 0)).mem_nhds hw₀) hΦ_meas)
          hΦ_int0 hΦ'_meas hΦ'_bound (integrable_const _) hΦ_hasDeriv
        exact hres.2.differentiableAt.differentiableWithinAt
      have h1d := oneDim_legCoeff_cauchy_bound (hρ 0) (hm 0) hg_diff hg_bd
      have hreord :
          (∫ y : Fin (d + 1) → ℝ, (∏ i : Fin (d + 1), univLegPoly (m i) (y i) : ℂ) •
              G (fun i ↦ (y i : ℂ)) ∂μ_succ) =
            ∫ x : ℝ, (univLegPoly (m 0) x : ℂ) • g (x : ℂ) ∂u := by
        let F_prod : ℝ × (Fin d → ℝ) → E := fun p ↦
          ((univLegPoly (m 0) p.1 * ∏ i : Fin d, univLegPoly (m i.succ) (p.2 i) : ℝ) : ℂ) •
            G (Fin.cons (p.1 : ℂ) fun i ↦ (p.2 i : ℂ))
        have hIcc1 : u (Set.Icc (-1 : ℝ) 1) = 1 := by
          have hIoc : u (Set.Ioc (-1 : ℝ) 1) = 1 := by
            rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
              show (1 : ℝ) - (-1) = 2 by norm_num]
            exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
          exact le_antisymm prob_le_one (hIoc ▸ measure_mono Set.Ioc_subset_Icc_self)
        have hae_Icc1 : ∀ᵐ x ∂u, x ∈ Set.Icc (-1 : ℝ) 1 := by
          have hcompl : u (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
            rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hIcc1, measure_univ,
              tsub_self]
          exact ae_iff.mpr hcompl
        let K_prod : Set (ℝ × (Fin d → ℝ)) :=
          Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)
        have hK_meas : MeasurableSet K_prod :=
          measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        have hK_comp : IsCompact K_prod :=
          isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        have hK_ae : ∀ᵐ p ∂(u.prod μ_d), p ∈ K_prod := by
          have h1 : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂(u.prod μ_d), p.1 ∈ Set.Icc (-1 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hae_Icc1
          have h2 : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂(u.prod μ_d),
              p.2 ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
              (hae_Icc_d.mono fun _ hy' _ _ ↦ hy' _)
          exact (h1.and h2).mono fun p ⟨hp1, hp2⟩ ↦ ⟨hp1, hp2⟩
        have hF_cont : ContinuousOn F_prod K_prod := by
          have h1 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
              ((univLegPoly (m 0) p.1 *
                ∏ i : Fin d, univLegPoly (m i.succ) (p.2 i) : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp
              (((continuous_univLegPoly (m 0)).comp continuous_fst).mul
                (continuous_finsetProd _ fun i _ ↦
                  (continuous_univLegPoly (m i.succ)).comp
                    ((continuous_apply i).comp continuous_snd)))
          have h2 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
              (Fin.cons (p.1 : ℂ) fun i ↦ (p.2 i : ℂ) : Fin (d + 1) → ℂ) := by
            rw [continuous_pi_iff]
            intro i
            cases i using Fin.cases with
            | zero => exact Complex.continuous_ofReal.comp continuous_fst
            | succ j =>
                exact Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)
          have hmaps : Set.MapsTo (fun p : ℝ × (Fin d → ℝ) ↦
                (Fin.cons (p.1 : ℂ) fun i ↦ (p.2 i : ℂ) : Fin (d + 1) → ℂ)) K_prod
              {y | ∀ i, y i ∈ Complex.bernsteinEllipse (ρ i)} := fun p ⟨hp1, hp2⟩ ↦
            hcons_mem (Complex.ofReal_Icc_subset_bernsteinEllipse (hρ 0) ⟨p.1, hp1, rfl⟩)
              fun j ↦ Complex.ofReal_Icc_subset_bernsteinEllipse (hρ j.succ)
                ⟨p.2 j, hp2 j trivial, rfl⟩
          exact h1.continuousOn.smul (hG_cont.comp h2.continuousOn hmaps)
        have hF_meas : AEStronglyMeasurable F_prod (u.prod μ_d) :=
          (Measure.restrict_eq_self_of_ae_mem hK_ae) ▸
            hF_cont.aestronglyMeasurable_of_isCompact (μ := u.prod μ_d) hK_comp hK_meas
        have hF_int : Integrable F_prod (u.prod μ_d) := by
          refine Integrable.of_bound hF_meas
              ((Real.sqrt (2 * (m 0 : ℝ) + 1) * C_poly) * M) ?_
          filter_upwards [hK_ae] with p ⟨hp1, hp2⟩
          dsimp only [F_prod]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
          have h0_bd := abs_univLegPoly_le_of_mem_Icc (m 0) hp1
          have hd_bd : (∏ i : Fin d, |univLegPoly (m i.succ) (p.2 i)|) ≤ C_poly :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
              abs_univLegPoly_le_of_mem_Icc (m i.succ) (hp2 i trivial)
          have hG_norm : ‖G (Fin.cons (p.1 : ℂ) fun i ↦ (p.2 i : ℂ))‖ ≤ M :=
            hG_bd _ (hcons_mem (Complex.ofReal_Icc_subset_bernsteinEllipse (hρ 0) ⟨p.1, hp1, rfl⟩)
              fun j ↦ Complex.ofReal_Icc_subset_bernsteinEllipse (hρ j.succ)
                ⟨p.2 j, hp2 j trivial, rfl⟩)
          exact mul_le_mul (mul_le_mul h0_bd hd_bd (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (Real.sqrt_nonneg _)) hG_norm (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
        have hmp_symm : MeasurePreserving e.symm (u.prod μ_d) μ_succ := hmp.symm e
        have hcomp : (fun p : ℝ × (Fin d → ℝ) ↦
              (∏ i : Fin (d + 1), univLegPoly (m i) (e.symm p i) : ℂ) •
                G (fun i ↦ (e.symm p i : ℂ))) = F_prod := by
          funext p
          have he_eq : e.symm p = (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) := by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hprod : (∏ i : Fin (d + 1),
                univLegPoly (m i) ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) i)) =
              univLegPoly (m 0) p.1 * ∏ i : Fin d, univLegPoly (m i.succ) (p.2 i) := by
            rw [Fin.prod_univ_succ]; simp
          have hcons_c : (fun i : Fin (d + 1) ↦ ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) i : ℂ)) =
              (Fin.cons (p.1 : ℂ) fun i ↦ (p.2 i : ℂ) : Fin (d + 1) → ℂ) := by
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl
          simp only [he_eq, hcons_c, F_prod]
          rw [← Complex.ofReal_prod, hprod]
        have hmeas_succ : AEStronglyMeasurable (fun y : Fin (d + 1) → ℝ ↦
              (∏ i : Fin (d + 1), univLegPoly (m i) (y i) : ℂ) • G (fun i ↦ (y i : ℂ)))
            ((u.prod μ_d).map e.symm) := by
          rw [hmp_symm.map_eq]
          have h_eq : (fun y : Fin (d + 1) → ℝ ↦ F_prod (e y)) =
              fun y ↦ (∏ i : Fin (d + 1), univLegPoly (m i) (y i) : ℂ) •
                G (fun i ↦ (y i : ℂ)) := by
            funext y
            have hc := congrArg (fun f ↦ f (e y)) hcomp
            dsimp only at hc
            simpa using hc.symm
          rw [← h_eq]
          exact hF_meas.comp_quasiMeasurePreserving hmp_symm.symm.quasiMeasurePreserving
        rw [← hmp_symm.map_eq, integral_map e.symm.measurable.aemeasurable hmeas_succ,
          hcomp, integral_prod F_prod hF_int]
        refine integral_congr_ae (hae_Icc1.mono fun x _ ↦ ?_)
        dsimp only [F_prod, g]
        have heq_in : (fun y' : Fin d → ℝ ↦
              ((univLegPoly (m 0) x * ∏ i : Fin d, univLegPoly (m i.succ) (y' i) : ℝ) : ℂ) •
                G (Fin.cons (x : ℂ) fun i ↦ (y' i : ℂ))) =
            fun y' ↦ (univLegPoly (m 0) x : ℂ) •
              ((∏ i : Fin d, univLegPoly (m i.succ) (y' i) : ℂ) •
                G (Fin.cons (x : ℂ) fun i ↦ (y' i : ℂ))) := by
          funext y'
          rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_prod]
        rw [heq_in, integral_smul]
      rw [hreord]
      calc ‖∫ x : ℝ, (univLegPoly (m 0) x : ℂ) • g (x : ℂ) ∂u‖
        _ ≤ M' * (2 * ρ 0 / (ρ 0 - 1)) * (ρ 0) ^ (-(m 0 : ℤ)) := h1d
        _ = M * ∏ i : Fin (d + 1), (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(m i : ℤ)) := by
            rw [Fin.prod_univ_succ]
            dsimp only [M']
            ring

private noncomputable def piComplFinEquiv (S : Finset ℕ) :
    (ℕ → ℝ) ≃ᵐ ((Fin S.card → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ)) where
  toFun x := (fun i ↦ x (S.equivFin.symm i).1, (S : Set ℕ)ᶜ.domRestrict x)
  invFun p i := if hi : i ∈ S then p.1 (S.equivFin ⟨i, hi⟩) else p.2 ⟨i, hi⟩
  left_inv x := by
    ext i
    dsimp only
    split_ifs with hi
    · simp
    · rfl
  right_inv p := by
    ext j
    · dsimp only
      simp
    · dsimp only [Set.domRestrict_apply]
      have hj : j.1 ∉ S := j.2
      simp [hj]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk (Set.measurable_restrict _)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ S
    · convert (measurable_pi_apply (a := S.equivFin ⟨i, hi⟩)).comp measurable_fst using 1
      ext p; simp [hi]
    · convert (measurable_pi_apply (a := (⟨i, hi⟩ : ↥((S : Set ℕ)ᶜ)))).comp
          measurable_snd using 1
      ext p; simp [hi]

private lemma measurePreserving_piComplFinEquiv_symm (S : Finset ℕ) :
    MeasurePreserving (piComplFinEquiv S).symm
      ((Measure.pi fun _ : Fin S.card ↦ TauCeti.Probability.uniformMeasure (-1) 1).prod
        (Measure.infinitePi fun _ : ↥((S : Set ℕ)ᶜ) ↦
          TauCeti.Probability.uniformMeasure (-1) 1))
      uniformProdMeasure := by
  let u := TauCeti.Probability.uniformMeasure (-1) 1
  let eSet : (ℕ → ℝ) → (↥(S : Set ℕ) → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ) :=
    fun x ↦ ((S : Set ℕ).domRestrict x, (S : Set ℕ)ᶜ.domRestrict x)
  let φ : (↥(S : Set ℕ) → ℝ) → (Fin S.card → ℝ) :=
    fun y i ↦ y ⟨(S.equivFin.symm i).1, Finset.mem_coe.mpr (S.equivFin.symm i).2⟩
  have heSet_meas : Measurable eSet :=
    (Set.measurable_restrict (S : Set ℕ)).prodMk (Set.measurable_restrict (S : Set ℕ)ᶜ)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hcomp : (piComplFinEquiv S : (ℕ → ℝ) → _) = (Prod.map φ id) ∘ eSet := rfl
  have hpair := TauCeti.Probability.infinitePi_map_pair_domRestrict (S := (S : Set ℕ))
    (T := (S : Set ℕ)ᶜ) (fun _ : ℕ ↦ u) disjoint_compl_right
  have hinj : Function.Injective (fun i : Fin S.card ↦
      (⟨(S.equivFin.symm i).1, Finset.mem_coe.mpr (S.equivFin.symm i).2⟩ : ↥(S : Set ℕ))) := by
    intro a b hab
    have hsub : S.equivFin.symm a = S.equivFin.symm b :=
      Subtype.ext (congrArg Subtype.val hab)
    exact S.equivFin.symm.injective hsub
  have hφ_map : (Measure.infinitePi (fun _ : ↥(S : Set ℕ) ↦ u)).map φ =
      Measure.infinitePi (fun _ : Fin S.card ↦ u) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ↥(S : Set ℕ) ↦ u) hinj
  have hφ_mp : MeasurePreserving φ (Measure.infinitePi fun _ : ↥(S : Set ℕ) ↦ u)
      (Measure.pi fun _ : Fin S.card ↦ u) :=
    ⟨hφ_meas, hφ_map.trans (Measure.infinitePi_eq_pi (μ := fun _ : Fin S.card ↦ u))⟩
  have hmap : uniformProdMeasure.map (piComplFinEquiv S) =
      (Measure.pi fun _ : Fin S.card ↦ u).prod
        (Measure.infinitePi fun _ : ↥((S : Set ℕ)ᶜ) ↦ u) := by
    rw [uniformProdMeasure_def, hcomp, ← Measure.map_map (hφ_meas.prodMap measurable_id) heSet_meas]
    change Measure.map (Prod.map φ id) (Measure.map eSet (Measure.infinitePi fun _ ↦ u)) = _
    rw [hpair]
    exact (hφ_mp.prod (MeasurePreserving.id _)).map_eq
  refine ⟨(piComplFinEquiv S).symm.measurable, ?_⟩
  rw [← hmap, Measure.map_map (piComplFinEquiv S).symm.measurable (piComplFinEquiv S).measurable]
  have hid : (((piComplFinEquiv S).symm : _ → _) ∘ (piComplFinEquiv S : _ → _)) = id :=
    funext fun x ↦ (piComplFinEquiv S).symm_apply_apply x
  rw [hid, Measure.map_id]

/-- **Repaired Cauchy bound for Legendre coefficients** of a $(\bm{b}, \varepsilon;
\mathcal{Y})$-holomorphic function (`Eq. Leg-coeffics-bd`, corrected): for any admissible
$\bm{\rho}$ with $\rho_k > 1$ for all $k \in \mathrm{supp}(\bm{n})$ and $\|F(\bm{z})\| \le M$ on
$\mathcal{E}_{\bm{\rho}}$,
$$\|c_{\bm{n}}(f)\|_{\mathcal{Y}} \le M \prod_{k \in \mathrm{supp}(\bm{n})}
  \frac{2 \rho_k}{\rho_k - 1} \rho_k^{-n_k}.$$ -/
theorem norm_legCoeff_le_of_isBEpsHolomorphicExt {b : ℕ → ℝ} {ε M : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : (ℕ → ℝ) → Y} {F : (ℕ → ℂ) → TauCeti.Complexification Y}
    (hF : IsBEpsHolomorphicExt b ε f F) {ρ : ℕ → ℝ} (hρ : IsAdmissibleRho b ε ρ)
    (hM : ∀ z ∈ bernsteinPolyEllipse ρ, ‖F z‖ ≤ M)
    (n : ℕ →₀ ℕ) (hn : ∀ k ∈ n.support, 1 < ρ k) :
    ‖legCoeff f n‖ ≤
      M * ∏ k ∈ n.support, (2 * ρ k / (ρ k - 1)) * (ρ k) ^ (-(n k : ℤ)) := by
  let S : Finset ℕ := n.support
  let u := TauCeti.Probability.uniformMeasure (-1) 1
  let μ_S : Measure (Fin S.card → ℝ) := Measure.pi fun _ : Fin S.card ↦ u
  let μ_Sc : Measure (↥((S : Set ℕ)ᶜ) → ℝ) := Measure.infinitePi fun _ : ↥((S : Set ℕ)ᶜ) ↦ u
  have _ : IsProbabilityMeasure u :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have _ : IsProbabilityMeasure μ_S := by dsimp only [μ_S]; infer_instance
  have _ : IsProbabilityMeasure μ_Sc := by dsimp only [μ_Sc]; infer_instance
  let embed : (Fin S.card → ℂ) → (↥((S : Set ℕ)ᶜ) → ℝ) → (ℕ → ℂ) := fun y z i ↦
    if hi : i ∈ S then y (S.equivFin ⟨i, hi⟩) else ((z ⟨i, hi⟩ : ℝ) : ℂ)
  have hembed_mem : ∀ {y : Fin S.card → ℂ}
      (hy : ∀ i : Fin S.card, y i ∈ Complex.bernsteinEllipse (ρ (S.equivFin.symm i).1))
      {z : ↥((S : Set ℕ)ᶜ) → ℝ} (hz : ∀ j : ↥((S : Set ℕ)ᶜ), |z j| ≤ 1),
      embed y z ∈ bernsteinPolyEllipse ρ := by
    intro y hy z hz i
    dsimp only [embed]
    split_ifs with hi
    · have hi' : 1 < ρ i := hn i hi
      rw [bernsteinSlice_def]
      simp only [hi', ↓reduceIte]
      have hsub : (S.equivFin.symm (S.equivFin ⟨i, hi⟩)).1 = i := by simp
      simpa [hsub] using hy (S.equivFin ⟨i, hi⟩)
    · exact mem_bernsteinSlice_of_mem_Icc (ρ i) (abs_le.mp (hz ⟨i, hi⟩))
  let K_Sc : Set (↥((S : Set ℕ)ᶜ) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hK_Sc_meas : MeasurableSet K_Sc := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hK_Sc_comp : IsCompact K_Sc := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hae_K_Sc : ∀ᵐ z ∂μ_Sc, z ∈ K_Sc := by
    have hIoc_prob : μ_Sc (Set.univ.pi fun _ ↦ Set.Ioc (-1 : ℝ) 1) = 1 := by
      have hfac : u (Set.Ioc (-1 : ℝ) 1) = 1 := by
        rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
          show (1 : ℝ) - (-1) = 2 by norm_num]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      rw [show μ_Sc = Measure.infinitePi fun _ : ↥((S : Set ℕ)ᶜ) ↦ u from rfl,
        Measure.infinitePi_pi_univ _ fun _ ↦ measurableSet_Ioc]
      simp [hfac]
    have hcompl : μ_Sc (Set.univ.pi fun _ ↦ Set.Ioc (-1 : ℝ) 1)ᶜ = 0 := by
      rw [measure_compl (MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ioc)
        (measure_ne_top _ _), hIoc_prob, measure_univ, tsub_self]
    have hae_Ioc : ∀ᵐ z ∂μ_Sc, z ∈ Set.univ.pi fun _ ↦ Set.Ioc (-1 : ℝ) 1 := by
      rw [ae_iff]
      exact hcompl
    exact hae_Ioc.mono fun z hz j _ ↦ Set.Ioc_subset_Icc_self (hz j trivial)
  have hμSc_rest : μ_Sc.restrict K_Sc = μ_Sc := Measure.restrict_eq_self_of_ae_mem hae_K_Sc
  let E_S : Set (Fin S.card → ℂ) :=
    {y | ∀ i : Fin S.card, y i ∈ Complex.bernsteinEllipse (ρ (S.equivFin.symm i).1)}
  let G : (Fin S.card → ℂ) → TauCeti.Complexification Y :=
    fun y ↦ ∫ z, F (embed y z) ∂μ_Sc
  have hF_ext := hF.2 ρ hρ
  have hG_meas : ∀ y ∈ E_S, AEStronglyMeasurable (fun z ↦ F (embed y z)) μ_Sc := fun y hy ↦ by
    have hcont : ContinuousOn (fun z ↦ F (embed y z)) K_Sc := by
      refine hF_ext.1.comp ?_ fun z hz ↦ hembed_mem hy fun j ↦ abs_le.mpr (hz j trivial)
      exact (continuous_pi fun i ↦ by
        dsimp only [embed]
        split_ifs
        · exact continuous_const
        · exact Complex.continuous_ofReal.comp (continuous_apply _)).continuousOn
    exact hμSc_rest ▸
      hcont.aestronglyMeasurable_of_isCompact (μ := μ_Sc) hK_Sc_comp hK_Sc_meas
  have hG_cont : ContinuousOn G E_S := by
    refine MeasureTheory.continuousOn_of_dominated hG_meas (fun y hy ↦ hae_K_Sc.mono fun z hz ↦ ?_)
      (integrable_const M) (hae_K_Sc.mono fun z hz ↦ ?_)
    · exact hM _ (hembed_mem hy fun j ↦ abs_le.mpr (hz j trivial))
    · refine hF_ext.1.comp ?_ fun y hy ↦ hembed_mem hy fun j ↦ abs_le.mpr (hz j trivial)
      exact (continuous_pi fun i ↦ by
        dsimp only [embed]
        split_ifs
        · exact continuous_apply _
        · exact continuous_const).continuousOn
  have hG_bd : ∀ y ∈ E_S, ‖G y‖ ≤ M := fun y hy ↦ by
    have hint : Integrable (fun z ↦ F (embed y z)) μ_Sc :=
      Integrable.of_bound (hG_meas y hy) M
        (hae_K_Sc.mono fun z hz ↦ hM _ (hembed_mem hy fun j ↦ abs_le.mpr (hz j trivial)))
    have hbd_ae : ∀ᵐ z ∂μ_Sc, ‖F (embed y z)‖ ≤ M :=
      hae_K_Sc.mono fun z hz ↦ hM _ (hembed_mem hy fun j ↦ abs_le.mpr (hz j trivial))
    calc ‖∫ z, F (embed y z) ∂μ_Sc‖
      _ ≤ ∫ z, ‖F (embed y z)‖ ∂μ_Sc := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, M ∂μ_Sc := integral_mono_ae hint.norm (integrable_const M) hbd_ae
      _ = M := by simp [integral_const, probReal_univ]
  have hG_diff : ∀ y ∈ E_S, ∀ i : Fin S.card,
      DifferentiableOn ℂ (fun w ↦ G (Function.update y i w))
        (Complex.bernsteinEllipse (ρ (S.equivFin.symm i).1)) := by
    intro y hy i w₀ hw₀
    let idx : ℕ := (S.equivFin.symm i).1
    have hidx_S : idx ∈ S := (S.equivFin.symm i).2
    have hidx_gt : 1 < ρ idx := hn idx hidx_S
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (Complex.isOpen_bernsteinEllipse hidx_gt)
      w₀ hw₀
    let r' : ℝ := r / 2
    have hr'_pos : 0 < r' := half_pos hr_pos
    have hr'_ball : Metric.ball w₀ (2 * r') ⊆ Complex.bernsteinEllipse (ρ idx) := by
      have hr2 : 2 * r' = r := by dsimp [r']; ring
      rwa [hr2]
    let Φ : ℂ → (↥((S : Set ℕ)ᶜ) → ℝ) → TauCeti.Complexification Y :=
      fun w z ↦ F (embed (Function.update y i w) z)
    let Φ' : ℂ → (↥((S : Set ℕ)ᶜ) → ℝ) → TauCeti.Complexification Y :=
      fun w z ↦ deriv (Φ · z) w
    have hupd_mem : ∀ {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse (ρ idx)),
        Function.update y i w ∈ E_S := fun {w} hw j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hw
      · simpa [hj] using hy j
    have hΦ_meas : ∀ w ∈ Complex.bernsteinEllipse (ρ idx), AEStronglyMeasurable (Φ w) μ_Sc :=
      fun w hw ↦ hG_meas (Function.update y i w) (hupd_mem hw)
    have hΦ_diff : ∀ z ∈ K_Sc, DifferentiableOn ℂ (Φ · z) (Complex.bernsteinEllipse (ρ idx)) := by
      intro z hz
      have hupd_z : (fun w ↦ Φ w z) =
          fun w ↦ F (Function.update (embed y z) idx w) := by
        funext w
        dsimp only [Φ]
        congr 1
        funext k
        dsimp only [embed]
        by_cases hkS : k ∈ S
        · by_cases hki : S.equivFin ⟨k, hkS⟩ = i
          · have hke : k = idx := by
              have hsub : (⟨k, hkS⟩ : ↥S) = S.equivFin.symm i :=
                (S.equivFin.eq_symm_apply).mpr hki
              exact congrArg Subtype.val hsub
            have hidx_eq : S.equivFin ⟨idx, hidx_S⟩ = i := by
              change S.equivFin (S.equivFin.symm i) = i
              exact S.equivFin.apply_symm_apply i
            subst hke
            simp [hkS, hidx_eq]
          · have hne : k ≠ idx := fun h ↦ by
              apply hki
              subst h
              change S.equivFin (S.equivFin.symm i) = i
              exact S.equivFin.apply_symm_apply i
            simp [hkS, hki, hne]
        · have hne : k ≠ idx := fun h ↦ hkS (h ▸ hidx_S)
          simp [hkS, hne]
      rw [hupd_z]
      exact hF_ext.2 (embed y z) (hembed_mem hy fun j ↦ abs_le.mpr (hz j trivial)) idx hidx_gt
    have hΦ_int0 : Integrable (Φ w₀) μ_Sc :=
      Integrable.of_bound (hΦ_meas w₀ hw₀) M
        (hae_K_Sc.mono fun z hz ↦
          hM _ (hembed_mem (hupd_mem hw₀) fun j ↦ abs_le.mpr (hz j trivial)))
    have hΦ'_meas : AEStronglyMeasurable (Φ' w₀) μ_Sc := by
      let seq : ℕ → ℂ := fun N ↦ Complex.ofReal (r' / ((N + 2 : ℕ) : ℝ))
      let Q : ℕ → (↥((S : Set ℕ)ᶜ) → ℝ) → TauCeti.Complexification Y :=
        fun N z ↦ (seq N)⁻¹ • (Φ (w₀ + seq N) z - Φ w₀ z)
      have hQ_meas : ∀ N : ℕ, AEStronglyMeasurable (Q N) μ_Sc := fun N ↦ by
        have hstep : w₀ + seq N ∈ Complex.bernsteinEllipse (ρ idx) := by
          refine hr'_ball ?_
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          dsimp only [seq]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hlt : r' / ((N + 2 : ℕ) : ℝ) < r' := by
            refine div_lt_self hr'_pos ?_
            exact_mod_cast (by omega : 1 < N + 2)
          linarith
        exact ((hΦ_meas _ hstep).sub (hΦ_meas w₀ hw₀)).const_smul (seq N)⁻¹
      have hQ_lim : ∀ᵐ z ∂μ_Sc, Filter.Tendsto (fun N ↦ Q N z) Filter.atTop (𝓝 (Φ' w₀ z)) :=
        hae_K_Sc.mono fun z hz ↦ by
          have hda : HasDerivAt (Φ · z) (Φ' w₀ z) w₀ :=
            ((hΦ_diff z hz w₀ hw₀).differentiableAt
              ((Complex.isOpen_bernsteinEllipse hidx_gt).mem_nhds hw₀)).hasDerivAt
          have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun N ↦ ?_⟩
            · have hr_t : Filter.Tendsto (fun N : ℕ ↦ r' / ((N + 2 : ℕ) : ℝ))
                  Filter.atTop (𝓝 0) := by
                simpa using tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
              have hcomp_t := Complex.continuous_ofReal.continuousAt.tendsto.comp hr_t
              rw [Complex.ofReal_zero] at hcomp_t
              exact hcomp_t
            · dsimp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff]
              exact Complex.ofReal_ne_zero.mpr (div_pos hr'_pos (by positivity)).ne'
          exact (hda.tendsto_slope_zero.comp hseq_lim).congr fun N ↦ by
            simp [Q]
      exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hQ_meas hQ_lim
    have hΦ'_bound : ∀ᵐ z ∂μ_Sc, ∀ w ∈ Metric.ball w₀ r', ‖Φ' w z‖ ≤ M / r' :=
      hae_K_Sc.mono fun z hz w hw ↦ by
        have hdiff_ball : DifferentiableOn ℂ (Φ · z) (Metric.ball w₀ (2 * r')) :=
          (hΦ_diff z hz).mono hr'_ball
        have hbd_ball : ∀ ζ ∈ Metric.ball w₀ (2 * r'), ‖Φ ζ z‖ ≤ M := fun ζ hζ ↦
          hM _ (hembed_mem (hupd_mem (hr'_ball hζ)) fun j ↦ abs_le.mpr (hz j trivial))
        exact deriv_norm_le_of_differentiableOn_ball hr'_pos hdiff_ball hbd_ball hw
    have hΦ_hasDeriv : ∀ᵐ z ∂μ_Sc, ∀ w ∈ Metric.ball w₀ r', HasDerivAt (Φ · z) (Φ' w z) w :=
      hae_K_Sc.mono fun z hz w hw ↦ by
        have hw_in : w ∈ Complex.bernsteinEllipse (ρ idx) :=
          hr'_ball (Metric.ball_subset_ball (by linarith) hw)
        exact ((hΦ_diff z hz w hw_in).differentiableAt
          ((Complex.isOpen_bernsteinEllipse hidx_gt).mem_nhds hw_in)).hasDerivAt
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (Metric.ball_mem_nhds w₀ hr'_pos)
      (eventually_of_mem ((Complex.isOpen_bernsteinEllipse hidx_gt).mem_nhds hw₀) hΦ_meas)
      hΦ_int0 hΦ'_meas hΦ'_bound (integrable_const _) hΦ_hasDeriv
    exact hres.2.differentiableAt.differentiableWithinAt
  have hfin := fin_legCoeff_cauchy_bound (d := S.card)
    (fun i ↦ ρ (S.equivFin.symm i).1) (fun i ↦ hn _ (S.equivFin.symm i).2)
    (fun i ↦ n (S.equivFin.symm i).1)
    (fun i ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (S.equivFin.symm i).2))
    G hG_cont hG_bd hG_diff
  have hunit_meas : MeasurableSet unitCube := by
    have heq : unitCube = Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp only [mem_unitCube_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hf_cont_cube : ContinuousOn f unitCube := by
    let g_real : (ℕ → ℝ) → Y := fun x ↦
      TauCeti.Complexification.reCLM Y (F (fun i ↦ (x i : ℂ)))
    have hg_cont : ContinuousOn g_real unitCube :=
      (TauCeti.Complexification.reCLM Y).continuous.comp_continuousOn
        (hF_ext.1.comp (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
          (continuous_apply i)).continuousOn
          fun x hx ↦ unitCube_subset_bernsteinPolyEllipse ρ hx)
    refine hg_cont.congr fun x hx ↦ ?_
    have hholo : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε :=
      mem_holoDomain_iff.mpr ⟨ρ, hρ, unitCube_subset_bernsteinPolyEllipse ρ hx⟩
    dsimp only [g_real]
    rw [TauCeti.Complexification.reCLM_apply, hF.1 x hholo, TauCeti.Complexification.ofReal_re]
  have hf_meas : AEStronglyMeasurable f uniformProdMeasure :=
    (Measure.restrict_eq_self_of_ae_mem ae_mem_unitCube_uniformProdMeasure) ▸
      hf_cont_cube.aestronglyMeasurable_of_isCompact (μ := uniformProdMeasure)
        isCompact_unitCube hunit_meas
  have hf_memLp : MemLp f 2 uniformProdMeasure := by
    refine MemLp.of_bound hf_meas M (ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ ?_)
    have hholo : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε :=
      mem_holoDomain_iff.mpr ⟨ρ, hρ, unitCube_subset_bernsteinPolyEllipse ρ hx⟩
    rw [← TauCeti.Complexification.norm_ofReal (f x), ← hF.1 x hholo]
    exact hM _ (unitCube_subset_bernsteinPolyEllipse ρ hx)
  have hint_fn : Integrable (fun x ↦ tensorLegPoly n x • f x) uniformProdMeasure :=
    integrable_tensorLegPoly_smul hf_memLp n
  have hofReal_eq :
      TauCeti.Complexification.ofReal (legCoeff f n) =
        ∫ y : Fin S.card → ℝ,
          (∏ i : Fin S.card, univLegPoly (n (S.equivFin.symm i).1) (y i) : ℂ) •
            G (fun i ↦ (y i : ℂ)) ∂μ_S := by
    let φ_real := (TauCeti.Complexification.ofRealLI Y).toContinuousLinearMap
    have hcomm : TauCeti.Complexification.ofReal (legCoeff f n) =
        ∫ x, tensorLegPoly n x • TauCeti.Complexification.ofReal (f x) ∂uniformProdMeasure := by
      have hφ_def : φ_real (∫ x, tensorLegPoly n x • f x ∂uniformProdMeasure) =
          (TauCeti.Complexification.ofRealLI Y)
            (∫ x, tensorLegPoly n x • f x ∂uniformProdMeasure) := rfl
      rw [legCoeff_def, ← TauCeti.Complexification.ofRealLI_apply (X := Y), ← hφ_def,
        ← φ_real.integral_comp_comm hint_fn]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [φ_real, map_smul, TauCeti.Complexification.ofRealLI_apply]
    have hae_eq : (fun x ↦ tensorLegPoly n x • TauCeti.Complexification.ofReal (f x)) =ᵐ[
        uniformProdMeasure]
        fun x ↦ tensorLegPoly n x • F (fun i ↦ (x i : ℂ)) :=
      ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ by
        have hholo : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε :=
          mem_holoDomain_iff.mpr ⟨ρ, hρ, unitCube_subset_bernsteinPolyEllipse ρ hx⟩
        dsimp only
        rw [hF.1 x hholo]
    rw [hcomm, integral_congr_ae hae_eq]
    let e := piComplFinEquiv S
    have hmp := measurePreserving_piComplFinEquiv_symm S
    let H_prod : (Fin S.card → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ) → TauCeti.Complexification Y :=
      fun p ↦ (∏ i : Fin S.card, univLegPoly (n (S.equivFin.symm i).1) (p.1 i)) •
        F (embed (fun i ↦ (p.1 i : ℂ)) p.2)
    let K_prod : Set ((Fin S.card → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ)) :=
      (Set.univ.pi fun _ : Fin S.card ↦ Set.Icc (-1 : ℝ) 1) ×ˢ K_Sc
    have hK_prod_meas : MeasurableSet K_prod :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod hK_Sc_meas
    have hK_prod_comp : IsCompact K_prod :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod hK_Sc_comp
    have hae_K_prod : ∀ᵐ p ∂(μ_S.prod μ_Sc), p ∈ K_prod := by
      have hae_S : ∀ᵐ y ∂μ_S, y ∈ Set.univ.pi fun _ : Fin S.card ↦ Set.Icc (-1 : ℝ) 1 := by
        have hIoc : u (Set.Ioc (-1 : ℝ) 1) = 1 := by
          rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
            show (1 : ℝ) - (-1) = 2 by norm_num]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        have hae1 : ∀ᵐ t ∂u, t ∈ Set.Icc (-1 : ℝ) 1 := by
          have hIoc_ae : ∀ᵐ t ∂u, t ∈ Set.Ioc (-1 : ℝ) 1 := by
            rw [ae_iff]
            exact show u (Set.Ioc (-1 : ℝ) 1)ᶜ = 0 by
              rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), hIoc, measure_univ,
                tsub_self]
          exact hIoc_ae.mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht
        have hall : ∀ᵐ y ∂μ_S, ∀ i : Fin S.card, y i ∈ Set.Icc (-1 : ℝ) 1 :=
          (ae_all_iff).mpr fun i ↦
            (Measure.quasiMeasurePreserving_eval (fun _ : Fin S.card ↦ u) i).tendsto_ae.eventually
              hae1
        exact hall.mono fun y hy i _ ↦ hy i
      exact (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hae_S).and
        (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_K_Sc)
    have hH_cont : ContinuousOn H_prod K_prod := by
      have h1 : Continuous fun p : (Fin S.card → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ) ↦
          ∏ i : Fin S.card, univLegPoly (n (S.equivFin.symm i).1) (p.1 i) :=
        continuous_finsetProd _ fun i _ ↦
          (continuous_univLegPoly _).comp ((continuous_apply i).comp continuous_fst)
      have h2 : Continuous fun p : (Fin S.card → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ) ↦
          embed (fun i ↦ (p.1 i : ℂ)) p.2 :=
        continuous_pi fun j ↦ by
          dsimp only [embed]
          split_ifs
          · exact Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
          · exact Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_snd)
      have hmaps : Set.MapsTo (fun p : (Fin S.card → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ) ↦
            embed (fun i ↦ (p.1 i : ℂ)) p.2) K_prod (bernsteinPolyEllipse ρ) := by
        intro p ⟨hp1, hp2⟩
        exact hembed_mem (fun i ↦ Complex.ofReal_Icc_subset_bernsteinEllipse
          (hn _ (S.equivFin.symm i).2) ⟨p.1 i, hp1 i trivial, rfl⟩)
          fun j ↦ abs_le.mpr (hp2 j trivial)
      exact h1.continuousOn.smul (hF_ext.1.comp h2.continuousOn hmaps)
    have hH_meas : AEStronglyMeasurable H_prod (μ_S.prod μ_Sc) :=
      (Measure.restrict_eq_self_of_ae_mem hae_K_prod) ▸
        hH_cont.aestronglyMeasurable_of_isCompact (μ := μ_S.prod μ_Sc)
          hK_prod_comp hK_prod_meas
    have hH_int : Integrable H_prod (μ_S.prod μ_Sc) := by
      refine Integrable.of_bound hH_meas (idWeight n * M) ?_
      filter_upwards [hae_K_prod] with p ⟨hp1, hp2⟩
      dsimp only [H_prod]
      rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      have hid_eq : (∏ i : Fin S.card, Real.sqrt (2 * (n (S.equivFin.symm i).1 : ℝ) + 1)) =
          idWeight n := by
        rw [idWeight_def, ← Finset.prod_coe_sort S]
        exact Fintype.prod_equiv S.equivFin.symm _ _ fun _ ↦ rfl
      have h1 : (∏ i : Fin S.card, |univLegPoly (n (S.equivFin.symm i).1) (p.1 i)|) ≤
          idWeight n := by
        rw [← hid_eq]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
          abs_univLegPoly_le_of_mem_Icc _ (hp1 i trivial)
      have h2 : ‖F (embed (fun i ↦ (p.1 i : ℂ)) p.2)‖ ≤ M :=
        hM _ (hembed_mem (fun i ↦ Complex.ofReal_Icc_subset_bernsteinEllipse
          (hn _ (S.equivFin.symm i).2) ⟨p.1 i, hp1 i trivial, rfl⟩)
          fun j ↦ abs_le.mpr (hp2 j trivial))
      exact mul_le_mul h1 h2 (norm_nonneg _) (zero_le_one.trans (one_le_idWeight n))
    have hcomp_eq : (fun p : (Fin S.card → ℝ) × (↥((S : Set ℕ)ᶜ) → ℝ) ↦
          tensorLegPoly n (e.symm p) • F (fun i ↦ (e.symm p i : ℂ))) = H_prod := by
      funext p
      have hpoly : tensorLegPoly n (e.symm p) =
          ∏ i : Fin S.card, univLegPoly (n (S.equivFin.symm i).1) (p.1 i) := by
        rw [tensorLegPoly_def, ← Finset.prod_coe_sort S]
        refine (Fintype.prod_equiv S.equivFin.symm _ _ fun i ↦ ?_).symm
        have hev : e.symm p (S.equivFin.symm i).1 = p.1 i := by
          simp [e, piComplFinEquiv]
        rw [hev]
      have hemb : (fun i ↦ (e.symm p i : ℂ)) = embed (fun i ↦ (p.1 i : ℂ)) p.2 := by
        funext i
        dsimp only [e, piComplFinEquiv, embed]
        split_ifs with hi <;> simp [hi]
      rw [hpoly, hemb]
    have hLHS_meas : AEStronglyMeasurable (fun x ↦ tensorLegPoly n x • F (fun i ↦ (x i : ℂ)))
        uniformProdMeasure := by
      have h0 : AEStronglyMeasurable (fun x ↦ tensorLegPoly n x • φ_real (f x))
          uniformProdMeasure :=
        (measurable_tensorLegPoly n).aestronglyMeasurable.smul
          (φ_real.continuous.comp_aestronglyMeasurable hf_meas)
      have h1 : AEStronglyMeasurable
          (fun x ↦ tensorLegPoly n x • TauCeti.Complexification.ofReal (f x))
          uniformProdMeasure := by
        simpa only [φ_real, LinearIsometry.coe_toContinuousLinearMap,
          TauCeti.Complexification.ofRealLI_apply] using h0
      exact h1.congr hae_eq
    have hLHS_meas' : AEStronglyMeasurable (fun x ↦ tensorLegPoly n x • F (fun i ↦ (x i : ℂ)))
        ((μ_S.prod μ_Sc).map e.symm) := by
      dsimp only [e]
      rwa [hmp.map_eq]
    rw [← show ((μ_S.prod μ_Sc).map e.symm) = uniformProdMeasure from hmp.map_eq,
      integral_map e.symm.measurable.aemeasurable hLHS_meas', hcomp_eq,
      integral_prod H_prod hH_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [H_prod, G]
    rw [integral_smul, ← Complex.coe_smul, Complex.ofReal_prod]
  rw [← TauCeti.Complexification.norm_ofReal (legCoeff f n), hofReal_eq]
  have hprod_eq : (∏ i : Fin S.card,
        (2 * ρ (S.equivFin.symm i).1 / (ρ (S.equivFin.symm i).1 - 1)) *
          (ρ (S.equivFin.symm i).1) ^ (-(n (S.equivFin.symm i).1 : ℤ))) =
      ∏ k ∈ S, (2 * ρ k / (ρ k - 1)) * (ρ k) ^ (-(n k : ℤ)) := by
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv S.equivFin.symm _ _ fun _ ↦ rfl
  exact hfin.trans_eq (by rw [hprod_eq])

/-- **Repaired Cauchy bound for Legendre coefficients** on `UnitHoloBall b ε Y`: for any
admissible $\bm{\rho}$ with $\rho_k > 1$ for all $k \in \mathrm{supp}(\bm{n})$,
$$\|c_{\bm{n}}(f)\|_{\mathcal{Y}} \le \prod_{k \in \mathrm{supp}(\bm{n})}
  \frac{2 \rho_k}{\rho_k - 1} \rho_k^{-n_k}.$$ -/
theorem norm_legCoeff_le_of_mem_UnitHoloBall {b : ℕ → ℝ} {ε : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b ε Y) {ρ : ℕ → ℝ} (hρ : IsAdmissibleRho b ε ρ)
    (n : ℕ →₀ ℕ) (hn : ∀ k ∈ n.support, 1 < ρ k) :
    ‖legCoeff f n‖ ≤
      ∏ k ∈ n.support, (2 * ρ k / (ρ k - 1)) * (ρ k) ^ (-(n k : ℤ)) := by
  obtain ⟨F, hF, hbd⟩ := hf
  simpa using norm_legCoeff_le_of_isBEpsHolomorphicExt hF hρ
    (fun z hz ↦ hbd z (mem_holoDomain_iff.mpr ⟨ρ, hρ, hz⟩)) n hn

end CauchyLegendreBound

end

end Papers.arxiv_2609_36709
