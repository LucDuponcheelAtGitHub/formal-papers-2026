module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.ResurgenceBorel
public import Papers.arxiv_2606_28271.CatastropheSeriesAndWick
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# General Padé Convergence and First-Principles Darboux Stokes Extraction

This module strengthens the Padé and resurgence foundations of `arXiv:2606.28271v2` under standard
Lean axioms in three directions:

1. **General $[M/N]$ row Padé and Montessus de Ballore $[M/1]$ convergence**: `IsRowPade`,
   `isRowPade_diagonal_iff`, `isRowPade_mul_eq`, `montessusPadeDenom`, `montessusPadeNumer`,
   `isRowPade_montessus`, `montessus_simple_pole_one_pade_convergence`,
   `conformalRegularizedBorel_eq_simplePole_plus_analytic`,
   `conformalPade_transcendental_stokesConstant_tendsto`, and
   `conformalPade_transcendental_witness`, proving unconditional pole convergence $s_M \to 1$,
   residue convergence $\frac{2i\sqrt{\pi}}{T_0}\mathrm{Res}_{s=s_M}(P_M/Q_M) \to K$, and
   punctured-disk convergence on $B(0, R) \setminus \{1\}$ ($R > 1$) for arbitrary transcendental
   analytic Borel remainders.
2. **First-principles $A_2$ Stokes constant computation**:
   `foldTransseriesIntegralCoeff_airy_stokesConstant`, proving via Stirling's asymptotic
   (`TauCeti.norm_logGamma_sub_stirling_le`) that the fold ($A_2$) transseries integral
   coefficients satisfy $\lim_{m \to \infty} T_{A_2, m}^{(+)} / \bigl(\frac{1}{2\pi i}
   \frac{(m-1)!}{F_{+-}^m} T_{A_2, 0}^{(-)}\bigr) = 1$, computing the exact Stokes constant
   $K_{+-} = 1$ from the catastrophe integral expansion.
3. **Non-collapse Borel pushforward witnesses**:
   `borelPushforward_euclidean_half_sq_witness` and
   `borelPushforwardDomain_oscillatory_unitInterval_witness`.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology

noncomputable section

/-! ### 1. General $[M/N]$ Row Padé Approximants and Montessus de Ballore Convergence -/

/-- General $[M/N]$ Padé approximant predicate at $s = 0$ for a formal power series
$a : \mathbb{N} \to \mathbb{C}$: $\deg P \le M$, $\deg Q \le N$, $Q(0) \neq 0$, and the linearized
remainder $P(X) - Q(X)\sum_{k=0}^{M+N} a_k X^k$ vanishes to order $> M + N$ at $s = 0$. -/
def IsRowPade (M N : ℕ) (a : ℕ → ℂ) (P Q : Polynomial ℂ) : Prop :=
  P.natDegree ≤ M ∧ Q.natDegree ≤ N ∧ Q.eval 0 ≠ 0 ∧
    ∀ n ≤ M + N,
      (P - Q * ∑ k ∈ Finset.range (M + N + 1), Polynomial.C (a k) * Polynomial.X ^ k).coeff n = 0

/-- Definitional unfolding of `IsRowPade`. -/
theorem isRowPade_def (M N : ℕ) (a : ℕ → ℂ) (P Q : Polynomial ℂ) :
    IsRowPade M N a P Q ↔
      P.natDegree ≤ M ∧ Q.natDegree ≤ N ∧ Q.eval 0 ≠ 0 ∧
        ∀ n ≤ M + N,
          (P - Q * ∑ k ∈ Finset.range (M + N + 1),
            Polynomial.C (a k) * Polynomial.X ^ k).coeff n = 0 :=
  Iff.rfl

/-- Diagonal row Padé `IsRowPade M M` coincides with `IsDiagonalPade M`. -/
theorem isRowPade_diagonal_iff (M : ℕ) (a : ℕ → ℂ) (P Q : Polynomial ℂ) :
    IsRowPade M M a P Q ↔ IsDiagonalPade M a P Q := by
  rw [isRowPade_def, isDiagonalPade_def, two_mul]

/-- Uniqueness of the $[M/N]$ Padé rational function: any two $[M/N]$ Padé pairs $(P_1, Q_1)$ and
$(P_2, Q_2)$ of the same series $a$ satisfy $P_1 Q_2 = P_2 Q_1$ in $\mathbb{C}[X]$. -/
theorem isRowPade_mul_eq {M N : ℕ} {a : ℕ → ℂ} {P₁ Q₁ P₂ Q₂ : Polynomial ℂ}
    (h₁ : IsRowPade M N a P₁ Q₁) (h₂ : IsRowPade M N a P₂ Q₂) :
    P₁ * Q₂ = P₂ * Q₁ := by
  let S : Polynomial ℂ := ∑ k ∈ Finset.range (M + N + 1), Polynomial.C (a k) * Polynomial.X ^ k
  have hdeg : (P₁ * Q₂ - P₂ * Q₁).natDegree ≤ M + N := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by have := h₁.1; have := h₂.2.1; omega))
      (Polynomial.natDegree_mul_le.trans (by have := h₂.1; have := h₁.2.1; omega)))
  have hcoeff : ∀ n ≤ M + N, (P₁ * Q₂ - P₂ * Q₁).coeff n = 0 := by
    intro n _
    have hid : P₁ * Q₂ - P₂ * Q₁ = (P₁ - Q₁ * S) * Q₂ - (P₂ - Q₂ * S) * Q₁ := by ring
    rw [hid, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hs1 : ∑ x ∈ Finset.antidiagonal n, (P₁ - Q₁ * S).coeff x.1 * Q₂.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [h₁.2.2.2 x.1 (by linarith [Finset.mem_antidiagonal.mp hx]), zero_mul]
    have hs2 : ∑ x ∈ Finset.antidiagonal n, (P₂ - Q₂ * S).coeff x.1 * Q₁.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [h₂.2.2.2 x.1 (by linarith [Finset.mem_antidiagonal.mp hx]), zero_mul]
    rw [hs1, hs2, sub_zero]
  refine sub_eq_zero.mp ?_
  ext n
  change (P₁ * Q₂ - P₂ * Q₁).coeff n = 0
  by_cases hn : n ≤ M + N
  · exact hcoeff n hn
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_le hn))

/-- Canonical normalized $[M/1]$ Padé denominator $Q_M(X) = 1 - \frac{a_{M+1}}{a_M} X$. -/
def montessusPadeDenom (a : ℕ → ℂ) (M : ℕ) : Polynomial ℂ :=
  1 - Polynomial.C (a (M + 1) / a M) * Polynomial.X

/-- Definitional unfolding of `montessusPadeDenom`. -/
theorem montessusPadeDenom_def (a : ℕ → ℂ) (M : ℕ) :
    montessusPadeDenom a M = 1 - Polynomial.C (a (M + 1) / a M) * Polynomial.X := by rfl

/-- Canonical normalized $[M/1]$ Padé numerator
$P_M(X) = a_0 + \sum_{n=1}^{M} \left(a_n - \frac{a_{M+1}}{a_M} a_{n-1}\right) X^n$. -/
def montessusPadeNumer (a : ℕ → ℂ) (M : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (M + 1),
    Polynomial.C (a n - if n = 0 then 0 else (a (M + 1) / a M) * a (n - 1)) * Polynomial.X ^ n

/-- Definitional unfolding of `montessusPadeNumer`. -/
theorem montessusPadeNumer_def (a : ℕ → ℂ) (M : ℕ) :
    montessusPadeNumer a M = ∑ n ∈ Finset.range (M + 1),
      Polynomial.C (a n - if n = 0 then 0 else (a (M + 1) / a M) * a (n - 1)) *
        Polynomial.X ^ n := by rfl

private lemma coeff_X_mul_sum {K : ℕ} (f : ℕ → ℂ) (n : ℕ) :
    (Polynomial.X * ∑ k ∈ Finset.range K, Polynomial.C (f k) * Polynomial.X ^ k).coeff n =
      if n = 0 then 0 else if n - 1 < K then f (n - 1) else 0 := by
  rw [Finset.mul_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ k ∈ Finset.range K,
      (Polynomial.X * (Polynomial.C (f k) * Polynomial.X ^ k)).coeff n =
        if k + 1 = n then f k else 0 := fun k _ ↦ by
    rw [← mul_assoc, Polynomial.X_mul_C, mul_assoc, ← pow_succ', Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  rw [Finset.sum_congr rfl hterm]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.succ_inj]
    rw [Finset.sum_ite_eq']
    simp

private lemma montessusPade_poly_identity (a : ℕ → ℂ) {M : ℕ} (haM : a M ≠ 0) :
    montessusPadeNumer a M -
      montessusPadeDenom a M *
        ∑ k ∈ Finset.range (M + 1 + 1), Polynomial.C (a k) * Polynomial.X ^ k =
      Polynomial.C (a (M + 1) / a M * a (M + 1)) * Polynomial.X ^ (M + 2) := by
  let b : ℂ := a (M + 1) / a M
  let S : Polynomial ℂ :=
    ∑ k ∈ Finset.range (M + 2), Polynomial.C (a k) * Polynomial.X ^ k
  have hden : montessusPadeDenom a M = 1 - Polynomial.C b * Polynomial.X := rfl
  ext n
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hden, sub_mul, one_mul,
    Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
  change (montessusPadeNumer a M).coeff n - (S.coeff n - b * (Polynomial.X * S).coeff n) = _
  have hnum : (montessusPadeNumer a M).coeff n =
      if n < M + 1 then a n - if n = 0 then 0 else b * a (n - 1) else 0 := by
    dsimp only [montessusPadeNumer]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
    rfl
  have hS : S.coeff n = if n < M + 2 then a n else 0 := by
    dsimp only [S]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
  have hXS : (Polynomial.X * S).coeff n =
      if n = 0 then 0 else if n - 1 < M + 2 then a (n - 1) else 0 :=
    coeff_X_mul_sum a n
  rw [hnum, hS, hXS]
  rcases Nat.lt_trichotomy n (M + 1) with hn_lt | rfl | hn_gt
  · have hn2 : n < M + 2 := by omega
    have hne : M + 2 ≠ n := by omega
    have hrhs : (if n = M + 2 then a (M + 1) / a M * a (M + 1) else 0) = 0 := by
      simp [hne.symm]
    rw [hrhs]
    simp only [hn_lt, ↓reduceIte, hn2]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, show n < M + 2 by omega]
      ring
  · have hM1 : ¬ M + 1 < M + 1 := lt_irrefl _
    have hM2 : M + 1 < M + 2 := by omega
    have hrhs : (if M + 1 = M + 2 then a (M + 1) / a M * a (M + 1) else 0) = 0 := by simp
    rw [hrhs]
    simp only [hM1, ↓reduceIte, hM2, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, show M < M + 2 by omega]
    dsimp only [b]
    field_simp [haM]
    ring
  · have hn1 : ¬ n < M + 1 := by omega
    have hn2 : ¬ n < M + 2 := by omega
    have hn0 : n ≠ 0 := by omega
    simp only [hn1, ↓reduceIte, hn2, hn0]
    rcases eq_or_ne n (M + 2) with rfl | hne
    · simp [b]
    · have hn3' : ¬ n - 1 < M + 2 := by omega
      simp [hn3', hne]

/-- Whenever $a_M \neq 0$, `(montessusPadeNumer a M, montessusPadeDenom a M)` is an exact $[M/1]$
Padé approximant of $a$. -/
theorem isRowPade_montessus (a : ℕ → ℂ) {M : ℕ} (haM : a M ≠ 0) :
    IsRowPade M 1 a (montessusPadeNumer a M) (montessusPadeDenom a M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change Finset.sup (Finset.range (M + 1)) (fun n ↦
      (Polynomial.C (a n - if n = 0 then 0 else (a (M + 1) / a M) * a (n - 1)) *
        Polynomial.X ^ n).natDegree) ≤ M
    rw [Finset.sup_le_iff]
    intro n hn
    have hn' : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hn'
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_one.le.trans (by omega)
    · simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (a (M + 1) / a M) 1
  · simp [montessusPadeDenom]
  · intro n hn
    rw [montessusPade_poly_identity a haM, Polynomial.coeff_C_mul_X_pow]
    simp [show n ≠ M + 2 by omega]

/-- Geometric coefficient decay on any disk of radius $r < R$ strictly inside the domain of
convergence $B(0, R)$. -/
theorem exists_norm_coeff_le_of_hasSum_ball {g : ℕ → ℂ} {G : ℂ → ℂ} {r R : ℝ} (hr0 : 0 < r)
    (hrR : r < R) (hg : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ g n * z ^ n) (G z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C * r ^ (-(n : ℤ)) := by
  have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hrR
  have hsum : Summable (fun n : ℕ ↦ g n * (r : ℂ) ^ n) := (hg _ hmem).summable
  have htend : Tendsto (fun n : ℕ ↦ ‖g n * (r : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 one_pos))
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup' (by simp) (fun n ↦ ‖g n * (r : ℂ) ^ n‖))
  refine ⟨C, le_trans zero_le_one (le_max_left _ _), fun n ↦ ?_⟩
  have hbound : ‖g n * (r : ℂ) ^ n‖ ≤ C := by
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun k ↦ ‖g k * (r : ℂ) ^ k‖)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    · have hlt : ‖g n * (r : ℂ) ^ n‖ < 1 := by
        simpa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hN n (by omega)
      exact le_trans hlt.le (le_max_left _ _)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hbound
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr0 n)]
  exact hbound

private lemma tendsto_add_one_mul_geom_zero {r : ℝ} (hr : 1 < r) :
    Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) * r⁻¹ ^ M) atTop (𝓝 0) := by
  let δ : ℝ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  have hr_eq : r = 1 + δ := by dsimp [δ]; ring
  have hbound : ∀ M : ℕ, ((M : ℝ) + 1) * r⁻¹ ^ M ≤ (2 * r ^ 2 / δ ^ 2) / ((M : ℝ) + 2) := by
    intro M
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hbin : (((M + 2).choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ r ^ (M + 2) := by
      have hsum : ∑ k ∈ Finset.range (M + 3), δ ^ k * 1 ^ (M + 2 - k) * ((M + 2).choose k : ℝ) =
          (1 + δ) ^ (M + 2) := by
        rw [add_comm 1 δ, add_pow]
      rw [← hr_eq] at hsum
      calc (((M + 2).choose 2 : ℕ) : ℝ) * δ ^ 2
          = δ ^ 2 * 1 ^ (M + 2 - 2) * ((M + 2).choose 2 : ℝ) := by ring
        _ ≤ ∑ k ∈ Finset.range (M + 3), δ ^ k * 1 ^ (M + 2 - k) * ((M + 2).choose k : ℝ) :=
            Finset.single_le_sum (f := fun k ↦ δ ^ k * 1 ^ (M + 2 - k) * ((M + 2).choose k : ℝ))
              (fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hδ.le k) (by norm_num))
                (Nat.cast_nonneg _))
              (Finset.mem_range.mpr (by omega))
        _ = r ^ (M + 2) := hsum
    have hch : (((M + 2).choose 2 : ℕ) : ℝ) = ((M : ℝ) + 2) * ((M : ℝ) + 1) / 2 := by
      have hnat : 2 * (M + 2).choose 2 = (M + 1) * (M + 2) := by
        simpa [Nat.descFactorial_succ, Nat.descFactorial_one] using
          (Nat.descFactorial_eq_factorial_mul_choose (M + 2) 2).symm
      have hreal : 2 * (((M + 2).choose 2 : ℕ) : ℝ) = ((M : ℝ) + 1) * ((M : ℝ) + 2) := by
        exact_mod_cast hnat
      linarith
    rw [hch] at hbin
    have hrM2 : r ^ (M + 2) = r ^ 2 * r ^ M := by rw [pow_add, mul_comm]
    rw [hrM2] at hbin
    rw [inv_pow, mul_inv_le_iff₀ (pow_pos hr_pos M), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 2)]
    have hmul : ((M : ℝ) + 1) * ((M : ℝ) + 2) * δ ^ 2 ≤ 2 * r ^ 2 * r ^ M := by linarith
    calc ((M : ℝ) + 1) * ((M : ℝ) + 2) ≤ (2 * r ^ 2 * r ^ M) / δ ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hδ)).mpr hmul
      _ = 2 * r ^ 2 / δ ^ 2 * r ^ M := by ring
  refine squeeze_zero (fun M ↦ by positivity) hbound ?_
  have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinv' : Tendsto (fun M : ℕ ↦ (2 * r ^ 2 / δ ^ 2) * ((M : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (2 * r ^ 2 / δ ^ 2)
  convert hinv' using 2 with M
  ring

private lemma tendsto_pow_add_one_of_sub_le_geom {s : ℕ → ℂ} {r C : ℝ} (hr : 1 < r) (_hC : 0 ≤ C)
    (hs : ∀ᶠ M in atTop, ‖s M - 1‖ ≤ C * r ^ (-(M : ℤ))) :
    Tendsto (fun M : ℕ ↦ s M ^ (M + 1)) atTop (𝓝 1) := by
  have hlin : Tendsto (fun M : ℕ ↦ C * ((M : ℝ) + 1) * r⁻¹ ^ M) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_add_one_mul_geom_zero hr).const_mul C
  have h_small : ∀ᶠ M : ℕ in atTop, C * ((M : ℝ) + 1) * r⁻¹ ^ M ≤ 1 / 2 :=
    hlin.eventually (Iic_mem_nhds (by norm_num))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlin2 : Tendsto (fun M : ℕ ↦ 2 * (C * ((M : ℝ) + 1) * r⁻¹ ^ M)) atTop (𝓝 0) := by
    simpa using hlin.const_mul 2
  have h_eps : ∀ᶠ M : ℕ in atTop, 2 * (C * ((M : ℝ) + 1) * r⁻¹ ^ M) < ε :=
    hlin2.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hs.and (h_small.and h_eps))
  refine ⟨N, fun M hM ↦ ?_⟩
  rcases hN M hM with ⟨hM_sub, hM_half, hM_eps⟩
  rw [dist_eq_norm]
  let w : ℂ := s M - 1
  have hs_eq : s M = 1 + w := by dsimp [w]; ring
  have hw_le : ‖w‖ ≤ C * r⁻¹ ^ M := by
    simpa [w, zpow_neg, zpow_natCast, inv_pow] using hM_sub
  have hM_mul : ((M : ℝ) + 1) * ‖w‖ ≤ 1 / 2 := by
    calc ((M : ℝ) + 1) * ‖w‖ ≤ ((M : ℝ) + 1) * (C * r⁻¹ ^ M) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = C * ((M : ℝ) + 1) * r⁻¹ ^ M := by ring
      _ ≤ 1 / 2 := hM_half
  have hpow : ‖(1 + w) ^ (M + 1) - 1‖ ≤ (1 + ‖w‖) ^ (M + 1) - 1 := by
    have hbin : (1 + w) ^ (M + 1) - 1 =
        ∑ k ∈ Finset.Ico 1 (M + 2), ((M + 1).choose k : ℂ) * w ^ k := by
      rw [add_comm 1 w, add_pow]
      have hsplit : ∑ k ∈ Finset.range (M + 2), w ^ k * 1 ^ (M + 1 - k) * ((M + 1).choose k : ℂ) =
          1 + ∑ k ∈ Finset.Ico 1 (M + 2), ((M + 1).choose k : ℂ) * w ^ k := by
        conv_lhs =>
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 2)]
        simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [show M + 1 + 1 = M + 2 from rfl, hsplit]
      ring
    have hbin_real : (1 + ‖w‖) ^ (M + 1) - 1 =
        ∑ k ∈ Finset.Ico 1 (M + 2), ((M + 1).choose k : ℝ) * ‖w‖ ^ k := by
      rw [add_comm 1 ‖w‖, add_pow]
      have hsplit : ∑ k ∈ Finset.range (M + 2),
            ‖w‖ ^ k * 1 ^ (M + 1 - k) * ((M + 1).choose k : ℝ) =
          1 + ∑ k ∈ Finset.Ico 1 (M + 2), ((M + 1).choose k : ℝ) * ‖w‖ ^ k := by
        conv_lhs =>
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 2)]
        simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [show M + 1 + 1 = M + 2 from rfl, hsplit]
      ring
    rw [hbin, hbin_real]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hexp_bound : (1 + ‖w‖) ^ (M + 1) - 1 ≤ 2 * ((M : ℝ) + 1) * ‖w‖ := by
    have hexp1 : (1 + ‖w‖) ^ (M + 1) ≤ Real.exp (((M : ℝ) + 1) * ‖w‖) := by
      rw [add_comm 1 ‖w‖]
      calc (‖w‖ + 1) ^ (M + 1) ≤ (Real.exp ‖w‖) ^ (M + 1) :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ‖w‖) (M + 1)
        _ = Real.exp (((M : ℝ) + 1) * ‖w‖) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hexp2 : Real.exp (((M : ℝ) + 1) * ‖w‖) - 1 ≤ 2 * (((M : ℝ) + 1) * ‖w‖) := by
      let t : ℝ := ((M : ℝ) + 1) * ‖w‖
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      have ht_half : t ≤ 1 / 2 := hM_mul
      have hpos : 0 < 1 - t := by linarith
      have hinv : 1 - t ≤ (Real.exp t)⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-t)]
      have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
        rw [← inv_inv (Real.exp t)]
        exact inv_anti₀ hpos hinv
      have hdiv : (1 - t)⁻¹ - 1 ≤ 2 * t := by
        rw [← one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
        nlinarith [ht0, ht_half]
      exact (sub_le_sub_right hexp_le 1).trans hdiv
    linarith
  rw [hs_eq]
  refine hpow.trans_lt (hexp_bound.trans_lt ?_)
  calc 2 * ((M : ℝ) + 1) * ‖w‖ ≤ 2 * (C * ((M : ℝ) + 1) * r⁻¹ ^ M) := by
        have := mul_le_mul_of_nonneg_left hw_le (by positivity : (0 : ℝ) ≤ 2 * ((M : ℝ) + 1))
        linarith
    _ < ε := hM_eps

/-- **Montessus de Ballore Theorem for a Simple Pole ($[M/1]$ Padé Convergence)**: let
$f(s) = \frac{c}{s - 1} + G(s)$ where $c \neq 0$ and $G(s) = \sum_{n=0}^\infty g_n s^n$ is
holomorphic on an open disk $B(0, R)$ with $R > 1$, so the Maclaurin coefficients of $f$ at
$s = 0$ are $a_n = g_n - c$. Then for all sufficiently large $M$:
1. `(montessusPadeNumer a M, montessusPadeDenom a M)` is an exact $[M/1]$ Padé approximant;
2. `montessusPadeDenom a M` has a unique simple root $s_M = a_M / a_{M+1}$;
3. $s_M \to 1$ as $M \to \infty$;
4. the Padé residue converges to $c$: $\frac{P_M(s_M)}{Q_M'(s_M)} \to c$;
5. for every $s \in B(0, R) \setminus \{1\}$, $P_M(s) / Q_M(s) \to \frac{c}{s - 1} + G(s)$. -/
theorem montessus_simple_pole_one_pade_convergence {c : ℂ} (hc : c ≠ 0)
    {g : ℕ → ℂ} {G : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ g n * z ^ n) (G z)) :
    let a : ℕ → ℂ := fun n ↦ g n - c
    let P := montessusPadeNumer a
    let Q := montessusPadeDenom a
    let sPole := fun M : ℕ ↦ a M / a (M + 1)
    (∀ᶠ M in atTop, IsRowPade M 1 a (P M) (Q M) ∧
      (Q M).eval (sPole M) = 0 ∧ (Q M).derivative.eval (sPole M) ≠ 0 ∧
      ∀ z : ℂ, (Q M).eval z = 0 → z = sPole M) ∧
      Tendsto sPole atTop (𝓝 1) ∧
      Tendsto (fun M ↦ (P M).eval (sPole M) / (Q M).derivative.eval (sPole M)) atTop (𝓝 c) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) R, s ≠ 1 →
        Tendsto (fun M ↦ (P M).eval s / (Q M).eval s) atTop (𝓝 (c / (s - 1) + G s)) := by
  intro a P Q sPole
  let r : ℝ := (1 + R) / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  obtain ⟨C, _hC, hdecay⟩ := exists_norm_coeff_le_of_hasSum_ball hr_pos hrR hg
  have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hdecay ?_
    simpa [zpow_neg, zpow_natCast, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_inv_lt).const_mul C
  have ha_lim : Tendsto a atTop (𝓝 (-c)) := by
    simpa [a] using hg_zero.sub_const c
  have ha_shift : Tendsto (fun M : ℕ ↦ a (M + 1)) atTop (𝓝 (-c)) :=
    ha_lim.comp (tendsto_add_atTop_nat 1)
  have ha_ne : ∀ᶠ M in atTop, a M ≠ 0 := ha_lim.eventually_ne (neg_ne_zero.mpr hc)
  have ha1_ne : ∀ᶠ M in atTop, a (M + 1) ≠ 0 := ha_shift.eventually_ne (neg_ne_zero.mpr hc)
  have hb_lim : Tendsto (fun M ↦ a (M + 1) / a M) atTop (𝓝 1) := by
    have hdiv := ha_shift.div ha_lim (neg_ne_zero.mpr hc)
    rw [div_self (neg_ne_zero.mpr hc)] at hdiv
    exact hdiv
  have hs_lim : Tendsto sPole atTop (𝓝 1) := by
    have hdiv := ha_lim.div ha_shift (neg_ne_zero.mpr hc)
    rw [div_self (neg_ne_zero.mpr hc)] at hdiv
    exact hdiv
  have ha_lower : ∀ᶠ M in atTop, ‖c‖ / 2 ≤ ‖a (M + 1)‖ := by
    have hball : ∀ᶠ M in atTop, ‖g (M + 1)‖ < ‖c‖ / 2 :=
      ((tendsto_zero_iff_norm_tendsto_zero.mp hg_zero).comp (tendsto_add_atTop_nat 1)).eventually
        (Iio_mem_nhds (by positivity : 0 < ‖c‖ / 2))
    filter_upwards [hball] with M hM
    have htri : ‖c‖ ≤ ‖g (M + 1)‖ + ‖a (M + 1)‖ := by
      calc ‖c‖ = ‖g (M + 1) - a (M + 1)‖ := by dsimp [a]; ring_nf
        _ ≤ ‖g (M + 1)‖ + ‖a (M + 1)‖ := norm_sub_le _ _
    linarith
  have hs_geom : ∀ᶠ M in atTop, ‖sPole M - 1‖ ≤ (2 * (C + C * r⁻¹) / ‖c‖) * r ^ (-(M : ℤ)) := by
    filter_upwards [ha1_ne, ha_lower] with M h1 hlow
    have hsub : sPole M - 1 = (g M - g (M + 1)) / a (M + 1) := by
      dsimp only [sPole, a]
      have h1' : g (M + 1) - c ≠ 0 := h1
      field_simp [h1']
      ring
    rw [hsub, norm_div]
    have hnum : ‖g M - g (M + 1)‖ ≤ (C + C * r⁻¹) * r ^ (-(M : ℤ)) := by
      calc ‖g M - g (M + 1)‖ ≤ ‖g M‖ + ‖g (M + 1)‖ := norm_sub_le _ _
        _ ≤ C * r ^ (-(M : ℤ)) + C * r ^ (-((M + 1 : ℕ) : ℤ)) :=
            add_le_add (hdecay M) (hdecay (M + 1))
        _ = (C + C * r⁻¹) * r ^ (-(M : ℤ)) := by
            rw [Nat.cast_succ, neg_add, zpow_add₀ hr_pos.ne', zpow_neg_one]; ring
    have hc_pos : 0 < ‖c‖ / 2 := by positivity
    calc ‖g M - g (M + 1)‖ / ‖a (M + 1)‖
        ≤ ((C + C * r⁻¹) * r ^ (-(M : ℤ))) / (‖c‖ / 2) :=
          div_le_div₀ (by positivity) hnum hc_pos hlow
      _ = (2 * (C + C * r⁻¹) / ‖c‖) * r ^ (-(M : ℤ)) := by ring
  have hs_pow : Tendsto (fun M : ℕ ↦ sPole M ^ (M + 1)) atTop (𝓝 1) :=
    tendsto_pow_add_one_of_sub_le_geom hr1 (by positivity) hs_geom
  refine ⟨?_, hs_lim, ?_, ?_⟩
  · filter_upwards [ha_ne, ha1_ne] with M h0 h1
    have hb0 : a (M + 1) / a M ≠ 0 := div_ne_zero h1 h0
    refine ⟨isRowPade_montessus a h0, ?_, ?_, ?_⟩
    · simp only [Q, montessusPadeDenom, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sPole]
      field_simp [h0, h1]; ring
    · have hderiv : (Q M).derivative = -Polynomial.C (a (M + 1) / a M) := by
        simp [Q, montessusPadeDenom, Polynomial.derivative_sub, Polynomial.derivative_X]
      rw [hderiv, Polynomial.eval_neg, Polynomial.eval_C, neg_ne_zero]
      exact hb0
    · intro z hz
      simp only [Q, montessusPadeDenom, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hz
      have hz' : z = (a (M + 1) / a M)⁻¹ := by
        calc z = (a (M + 1) / a M)⁻¹ * ((a (M + 1) / a M) * z) := by
              rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
          _ = (a (M + 1) / a M)⁻¹ := by rw [← hz, mul_one]
      rw [hz', inv_div]
  · have hres_ev :
        (fun M ↦ (P M).eval (sPole M) / (Q M).derivative.eval (sPole M)) =ᶠ[atTop]
          (fun M ↦ -a M * sPole M ^ (M + 1)) := by
      filter_upwards [ha_ne, ha1_ne] with M h0 h1
      have hQ0 : (Q M).eval (sPole M) = 0 := by
        simp only [Q, montessusPadeDenom, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sPole]
        field_simp [h0, h1]; ring
      have hQ' : (Q M).derivative.eval (sPole M) = -(a (M + 1) / a M) := by
        have hderiv : (Q M).derivative = -Polynomial.C (a (M + 1) / a M) := by
          simp [Q, montessusPadeDenom, Polynomial.derivative_sub, Polynomial.derivative_X]
        rw [hderiv, Polynomial.eval_neg, Polynomial.eval_C]
      have hpoly_eval := congrArg (Polynomial.eval (sPole M)) (montessusPade_poly_identity a h0)
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hpoly_eval
      change (P M).eval (sPole M) - (Q M).eval (sPole M) *
          (∑ k ∈ Finset.range (M + 1 + 1), Polynomial.C (a k) * Polynomial.X ^ k).eval (sPole M) =
        (a (M + 1) / a M * a (M + 1)) * sPole M ^ (M + 2) at hpoly_eval
      rw [hQ0, zero_mul, sub_zero] at hpoly_eval
      rw [hpoly_eval, hQ']
      have hpow_split : sPole M ^ (M + 2) = sPole M * sPole M ^ (M + 1) := pow_succ' _ _
      rw [hpow_split]
      dsimp only [sPole]
      field_simp [h0, h1]
    rw [tendsto_congr' hres_ev]
    simpa [neg_neg] using ha_lim.neg.mul hs_pow
  · intro s hs hne1
    have hsmem : s ∈ Metric.ball (0 : ℂ) R := hs
    have hGs : Tendsto (fun M ↦ ∑ n ∈ Finset.range (M + 1), g n * s ^ n) atTop (𝓝 (G s)) :=
      (hg s hsmem).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hden_lim : Tendsto (fun M ↦ (Q M).eval s) atTop (𝓝 (1 - s)) := by
      have hev : (fun M ↦ (Q M).eval s) = fun M ↦ 1 - (a (M + 1) / a M) * s := by
        ext M; simp [Q, montessusPadeDenom]
      rw [hev]
      simpa using tendsto_const_nhds.sub (hb_lim.mul_const s)
    have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hne1.symm
    have hQ_ne : ∀ᶠ M in atTop, (Q M).eval s ≠ 0 := hden_lim.eventually_ne h1s_ne
    have heval_eq :
        (fun M ↦ (P M).eval s / (Q M).eval s) =ᶠ[atTop]
          (fun M ↦ (∑ n ∈ Finset.range (M + 1), g n * s ^ n) + c / (s - 1) +
            s ^ (M + 1) * (c / (1 - s) + a (M + 1) / (1 - (a (M + 1) / a M) * s))) := by
      filter_upwards [ha_ne, hQ_ne] with M h0 hQs
      have hpoly := congrArg (Polynomial.eval s) (montessusPade_poly_identity a h0)
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hpoly
      have hSeval : (∑ k ∈ Finset.range (M + 1 + 1), Polynomial.C (a k) * Polynomial.X ^ k).eval s =
          ∑ k ∈ Finset.range (M + 1 + 1), a k * s ^ k := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Polynomial.coe_evalRingHom]
      change (P M).eval s - (Q M).eval s *
          (∑ k ∈ Finset.range (M + 1 + 1), Polynomial.C (a k) * Polynomial.X ^ k).eval s =
        (a (M + 1) / a M * a (M + 1)) * s ^ (M + 2) at hpoly
      rw [hSeval] at hpoly
      have hS_split : (∑ k ∈ Finset.range (M + 1 + 1), a k * s ^ k) =
          (∑ k ∈ Finset.range (M + 1), a k * s ^ k) + a (M + 1) * s ^ (M + 1) :=
        Finset.sum_range_succ _ _
      have hQeval : (Q M).eval s = 1 - (a (M + 1) / a M) * s := by simp [Q, montessusPadeDenom]
      have hP_eq : (P M).eval s = (Q M).eval s * (∑ k ∈ Finset.range (M + 1), a k * s ^ k) +
          a (M + 1) * s ^ (M + 1) := by
        rw [hS_split] at hpoly
        have hpow2 : s ^ (M + 2) = s * s ^ (M + 1) := pow_succ' _ _
        rw [hpow2] at hpoly
        calc (P M).eval s = (Q M).eval s * ((∑ k ∈ Finset.range (M + 1), a k * s ^ k) +
                a (M + 1) * s ^ (M + 1)) + (a (M + 1) / a M * a (M + 1)) * (s * s ^ (M + 1)) := by
              linear_combination hpoly
          _ = (Q M).eval s * (∑ k ∈ Finset.range (M + 1), a k * s ^ k) +
                a (M + 1) * s ^ (M + 1) := by
              rw [hQeval]; ring
      have hgeom : (∑ k ∈ Finset.range (M + 1), a k * s ^ k) =
          (∑ k ∈ Finset.range (M + 1), g k * s ^ k) - c * ((1 - s ^ (M + 1)) / (1 - s)) := by
        have hsum_sub : (∑ k ∈ Finset.range (M + 1), a k * s ^ k) =
            (∑ k ∈ Finset.range (M + 1), g k * s ^ k) -
              c * (∑ k ∈ Finset.range (M + 1), s ^ k) := by
          simp only [a, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum_sub, geom_sum_eq hne1]
        congr 2
        rw [show (s ^ (M + 1) - 1) / (s - 1) = (-(1 - s ^ (M + 1))) / (-(1 - s)) by ring_nf,
          neg_div_neg_eq]
      rw [hP_eq, add_div, mul_div_cancel_left₀ _ hQs, hgeom]
      have hQne' : 1 - a (M + 1) / a M * s ≠ 0 := hQeval ▸ hQs
      rw [hQeval]
      field_simp [h1s_ne, hQne']
      ring
    rw [tendsto_congr' heval_eq]
    have hs_lt_R : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hsmem
    let r₂ : ℝ := (max 1 ‖s‖ + R) / 2
    have hr₂_gt_one : 1 < r₂ := by
      dsimp [r₂]; linarith [le_max_left (1 : ℝ) ‖s‖, max_lt hR hs_lt_R]
    have hr₂_gt_s : ‖s‖ < r₂ := by
      dsimp [r₂]; linarith [le_max_right (1 : ℝ) ‖s‖, max_lt hR hs_lt_R]
    have hr₂_lt_R : r₂ < R := by dsimp [r₂]; linarith [max_lt hR hs_lt_R]
    have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt_one
    obtain ⟨C₂, hC₂, hdecay₂⟩ := exists_norm_coeff_le_of_hasSum_ball hr₂_pos hr₂_lt_R hg
    have ha_lower' : ∀ᶠ M in atTop, ‖c‖ / 2 ≤ ‖a M‖ := by
      have hball : ∀ᶠ M in atTop, ‖g M‖ < ‖c‖ / 2 :=
        (tendsto_zero_iff_norm_tendsto_zero.mp hg_zero).eventually
          (Iio_mem_nhds (by positivity : 0 < ‖c‖ / 2))
      filter_upwards [hball] with M hM
      have htri : ‖c‖ ≤ ‖g M‖ + ‖a M‖ := by
        calc ‖c‖ = ‖g M - a M‖ := by dsimp [a]; ring_nf
          _ ≤ ‖g M‖ + ‖a M‖ := norm_sub_le _ _
      linarith
    have hden_lower : ∀ᶠ M in atTop, ‖1 - s‖ / 2 ≤ ‖1 - (a (M + 1) / a M) * s‖ := by
      have hlim' : Tendsto (fun M ↦ ‖1 - (a (M + 1) / a M) * s‖) atTop (𝓝 ‖1 - s‖) := by
        have hev : (fun M ↦ ‖1 - (a (M + 1) / a M) * s‖) = fun M ↦ ‖(Q M).eval s‖ := by
          ext M; simp [Q, montessusPadeDenom]
        rw [hev]
        exact hden_lim.norm
      exact hlim'.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr h1s_ne)))
    have hrem : Tendsto
        (fun M ↦ s ^ (M + 1) * (c / (1 - s) + a (M + 1) / (1 - (a (M + 1) / a M) * s)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let Kbound : ℝ := ‖s‖ * ((‖c * s‖ * (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) +
          C₂ * r₂⁻¹ * ‖1 - s‖) / (‖1 - s‖ * (‖1 - s‖ / 2)))
      have h_ev_bound : ∀ᶠ M in atTop,
          ‖s ^ (M + 1) * (c / (1 - s) + a (M + 1) / (1 - (a (M + 1) / a M) * s))‖ ≤
            Kbound * (‖s‖ / r₂) ^ M := by
        filter_upwards [ha_ne, ha_lower', hden_lower] with M h0 hlowM hdenM
        have hQne' : 1 - (a (M + 1) / a M) * s ≠ 0 := fun hz ↦ by
          rw [hz, norm_zero] at hdenM; linarith [norm_pos_iff.mpr h1s_ne]
        have hcomb : c / (1 - s) + a (M + 1) / (1 - (a (M + 1) / a M) * s) =
            (c * s * (1 - a (M + 1) / a M) + g (M + 1) * (1 - s)) /
              ((1 - s) * (1 - (a (M + 1) / a M) * s)) := by
          let b : ℂ := a (M + 1) / a M
          have hbne : 1 - s * b ≠ 0 := by rw [mul_comm]; exact hQne'
          change c / (1 - s) + (g (M + 1) - c) / (1 - b * s) =
            (c * s * (1 - b) + g (M + 1) * (1 - s)) / ((1 - s) * (1 - b * s))
          rw [mul_comm b s]
          field_simp [h1s_ne, hbne]
          ring
        have hb_diff : 1 - a (M + 1) / a M = (g M - g (M + 1)) / a M := by
          dsimp [a]
          have h0' : g M - c ≠ 0 := h0
          field_simp [h0']
          ring
        have hg_pair : ‖g M - g (M + 1)‖ ≤ (C₂ + C₂ * r₂⁻¹) * r₂ ^ (-(M : ℤ)) := by
          calc ‖g M - g (M + 1)‖ ≤ ‖g M‖ + ‖g (M + 1)‖ := norm_sub_le _ _
            _ ≤ C₂ * r₂ ^ (-(M : ℤ)) + C₂ * r₂ ^ (-((M + 1 : ℕ) : ℤ)) :=
                add_le_add (hdecay₂ M) (hdecay₂ (M + 1))
            _ = (C₂ + C₂ * r₂⁻¹) * r₂ ^ (-(M : ℤ)) := by
                rw [Nat.cast_succ, neg_add, zpow_add₀ hr₂_pos.ne', zpow_neg_one]; ring
        have hhb : ‖1 - a (M + 1) / a M‖ ≤ (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) * r₂ ^ (-(M : ℤ)) := by
          rw [hb_diff, norm_div]
          calc ‖g M - g (M + 1)‖ / ‖a M‖
              ≤ ((C₂ + C₂ * r₂⁻¹) * r₂ ^ (-(M : ℤ))) / (‖c‖ / 2) :=
                div_le_div₀ (by positivity) hg_pair (by positivity) hlowM
            _ = (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) * r₂ ^ (-(M : ℤ)) := by ring
        have hnum_le : ‖c * s * (1 - a (M + 1) / a M) + g (M + 1) * (1 - s)‖ ≤
            (‖c * s‖ * (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) + C₂ * r₂⁻¹ * ‖1 - s‖) *
              r₂ ^ (-(M : ℤ)) := by
          have hg1 : ‖g (M + 1)‖ ≤ C₂ * r₂⁻¹ * r₂ ^ (-(M : ℤ)) := by
            have := hdecay₂ (M + 1)
            rw [Nat.cast_succ, neg_add, zpow_add₀ hr₂_pos.ne', zpow_neg_one] at this
            linarith [this]
          calc ‖c * s * (1 - a (M + 1) / a M) + g (M + 1) * (1 - s)‖
              ≤ ‖c * s‖ * ‖1 - a (M + 1) / a M‖ + ‖g (M + 1)‖ * ‖1 - s‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            _ ≤ ‖c * s‖ * ((2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) * r₂ ^ (-(M : ℤ))) +
                  (C₂ * r₂⁻¹ * r₂ ^ (-(M : ℤ))) * ‖1 - s‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hhb (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right hg1 (norm_nonneg _))
            _ = (‖c * s‖ * (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) + C₂ * r₂⁻¹ * ‖1 - s‖) *
                  r₂ ^ (-(M : ℤ)) := by ring
        have hden_ge : ‖1 - s‖ * (‖1 - s‖ / 2) ≤ ‖(1 - s) * (1 - (a (M + 1) / a M) * s)‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hdenM (norm_nonneg _)
        rw [norm_mul, norm_pow, hcomb, norm_div]
        have hpow_s : ‖s‖ ^ (M + 1) = ‖s‖ * ‖s‖ ^ M := pow_succ' ‖s‖ M
        rw [hpow_s]
        have hfrac : ‖c * s * (1 - a (M + 1) / a M) + g (M + 1) * (1 - s)‖ /
              ‖(1 - s) * (1 - (a (M + 1) / a M) * s)‖ ≤
            ((‖c * s‖ * (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) + C₂ * r₂⁻¹ * ‖1 - s‖) /
              (‖1 - s‖ * (‖1 - s‖ / 2))) * r₂ ^ (-(M : ℤ)) := by
          have hp : 0 < ‖1 - s‖ * (‖1 - s‖ / 2) := mul_pos (norm_pos_iff.mpr h1s_ne)
            (half_pos (norm_pos_iff.mpr h1s_ne))
          calc ‖c * s * (1 - a (M + 1) / a M) + g (M + 1) * (1 - s)‖ /
                  ‖(1 - s) * (1 - (a (M + 1) / a M) * s)‖
              ≤ ((‖c * s‖ * (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) + C₂ * r₂⁻¹ * ‖1 - s‖) *
                    r₂ ^ (-(M : ℤ))) / (‖1 - s‖ * (‖1 - s‖ / 2)) :=
                div_le_div₀ (by positivity) hnum_le hp hden_ge
            _ = _ := by ring
        calc ‖s‖ * ‖s‖ ^ M * (‖c * s * (1 - a (M + 1) / a M) + g (M + 1) * (1 - s)‖ /
                ‖(1 - s) * (1 - (a (M + 1) / a M) * s)‖)
            ≤ ‖s‖ * ‖s‖ ^ M * (((‖c * s‖ * (2 * (C₂ + C₂ * r₂⁻¹) / ‖c‖) +
                  C₂ * r₂⁻¹ * ‖1 - s‖) / (‖1 - s‖ * (‖1 - s‖ / 2))) * r₂ ^ (-(M : ℤ))) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = Kbound * (‖s‖ / r₂) ^ M := by
              rw [div_pow, zpow_neg, zpow_natCast]
              dsimp only [Kbound]; ring
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev_bound ?_
      have hratio : ‖s‖ / r₂ < 1 := (div_lt_one hr₂_pos).mpr hr₂_gt_s
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio).const_mul Kbound
    have hsum_lim : Tendsto
        (fun M ↦ (∑ n ∈ Finset.range (M + 1), g n * s ^ n) + c / (s - 1) +
          s ^ (M + 1) * (c / (1 - s) + a (M + 1) / (1 - (a (M + 1) / a M) * s)))
        atTop (𝓝 (G s + c / (s - 1) + 0)) :=
      (hGs.add tendsto_const_nhds).add hrem
    simpa only [add_zero, add_comm (G s) (c / (s - 1))] using hsum_lim

/-! ### 2. Conformal Padé Transcendental Extraction and First-Principles $A_2$ Stokes Constant -/

/-- Darboux--analytic simple-pole decomposition compatibility: for any remainder $R$ continuous at
$F \in \mathrm{slitPlane}$ and any analytic function $G$ continuous at $s = 1$,
`conformalRegularizedBorel F K T₀ R` differs from the simple-pole plus analytic model
$\frac{c}{s - 1} + G(s)$ with $c = \frac{K T_0}{2 i \sqrt{\pi}}$ by $o((s - 1)^{-1})$ along the
unfolded sheet $\mathrm{Re}(i F^{1/2} (s - 1)) > 0$. -/
theorem conformalRegularizedBorel_eq_simplePole_plus_analytic {F T₀ : ℂ} {K : ℤ} {R G : ℂ → ℂ}
    (hF : F ∈ Complex.slitPlane) (hR : ContinuousAt R F) (hG : ContinuousAt G 1) :
    let c : ℂ := (K : ℂ) * T₀ / (2 * Complex.I * (Real.sqrt Real.pi : ℂ))
    Tendsto
      (fun s : ℂ ↦ (s - 1) * (conformalRegularizedBorel F K T₀ R s - (c / (s - 1) + G s)))
      (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}) (nhds 0) := by
  intro c
  let S : Set ℂ := {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}
  have hphi := tendsto_mul_sub_conformalRegularizedBorel (F := F) (T₀ := T₀) (K := K) (R := R) hF hR
  have hcongr :
      (fun s : ℂ ↦ (s - 1) * (conformalRegularizedBorel F K T₀ R s - (c / (s - 1) + G s))) =ᶠ[
        nhdsWithin 1 S]
        (fun s : ℂ ↦
          (s - 1) * conformalRegularizedBorel F K T₀ R s - (c + (s - 1) * G s)) := by
    filter_upwards [self_mem_nhdsWithin] with s
      (hs : 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re)
    have hsub : s - 1 ≠ 0 := fun h0 ↦ by simp [h0] at hs
    field_simp [hsub]
  rw [tendsto_congr' hcongr]
  have hGlim : Tendsto (fun s : ℂ ↦ c + (s - 1) * G s) (nhdsWithin 1 S) (𝓝 c) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ c + (s - 1) * G s) 1 :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hG)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hsub_zero : (K : ℂ) * T₀ / (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) - c = 0 := sub_self c
  simpa [S, hsub_zero] using hphi.sub hGlim

/-- **Conformal $[M/1]$ Padé Extraction of the Stokes Constant for Transcendental Analytic
Remainders**: for any $F \in \mathrm{slitPlane}$, $T_0 \neq 0$, nonzero integer Stokes constant
$K \neq 0$, radius $R > 1$, and arbitrary convergent analytic remainder
$G(s) = \sum_{n=0}^\infty g_n s^n$ on $B(0, R)$ with $c = \frac{K T_0}{2 i \sqrt{\pi}}$ and
$a_n = g_n - c$, the conformal $[M/1]$ Padé approximant `(montessusPadeNumer a M,
montessusPadeDenom a M)` satisfies:
1. conformal basepoint/pole geometry (`0 ↦ 0` with derivative `2 F ≠ 0`, `1 ↦ F`);
2. eventually exact `[M/1]` Padé approximation with unique simple pole $s_M = a_M / a_{M+1}$;
3. pole convergence $s_M \to 1$;
4. scaled residue convergence $\frac{2 i \sqrt{\pi}}{T_0} \frac{P_M(s_M)}{Q_M'(s_M)} \to K$;
5. pointwise convergence $P_M(s) / Q_M(s) \to \frac{c}{s - 1} + G(s)$ on $B(0, R) \setminus \{1\}$.
-/
theorem conformalPade_transcendental_stokesConstant_tendsto {F T₀ : ℂ} {K : ℤ}
    (hF : F ∈ Complex.slitPlane) (hT₀ : T₀ ≠ 0) (hK : K ≠ 0)
    {g : ℕ → ℂ} {G : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ g n * z ^ n) (G z)) :
    let c : ℂ := (K : ℂ) * T₀ / (2 * Complex.I * (Real.sqrt Real.pi : ℂ))
    let a : ℕ → ℂ := fun n ↦ g n - c
    let P := montessusPadeNumer a
    let Q := montessusPadeDenom a
    let sPole := fun M : ℕ ↦ a M / a (M + 1)
    conformalPoleMap F 0 = 0 ∧
      HasDerivAt (conformalPoleMap F) (2 * F) 0 ∧
      2 * F ≠ 0 ∧
      conformalPoleMap F 1 = F ∧
      (∀ᶠ M in atTop, IsRowPade M 1 a (P M) (Q M) ∧
        (Q M).eval (sPole M) = 0 ∧ (Q M).derivative.eval (sPole M) ≠ 0 ∧
        ∀ z : ℂ, (Q M).eval z = 0 → z = sPole M) ∧
      Tendsto sPole atTop (𝓝 1) ∧
      Tendsto (fun M ↦
        (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
          ((P M).eval (sPole M) / (Q M).derivative.eval (sPole M)))
        atTop (𝓝 (K : ℂ)) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) R, s ≠ 1 →
        Tendsto (fun M ↦ (P M).eval s / (Q M).eval s) atTop (𝓝 (c / (s - 1) + G s)) := by
  intro c a P Q sPole
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hK_ne : (K : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hK
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hK_ne hT₀)
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hpi)
  obtain ⟨hPade, hs_lim, hres_lim, hpt_lim⟩ :=
    montessus_simple_pole_one_pade_convergence hc hR hg
  have hF0 : F ≠ 0 := Complex.slitPlane_ne_zero hF
  obtain ⟨hd, hd_ne⟩ := hasDerivAt_conformalPoleMap_basepoint F
  have hK_lim : Tendsto (fun M ↦
      (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
        ((P M).eval (sPole M) / (Q M).derivative.eval (sPole M)))
      atTop (𝓝 (K : ℂ)) := by
    have hmul := hres_lim.const_mul ((2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀)
    have hid : (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ * c = (K : ℂ) := by
      dsimp only [c]
      field_simp [hT₀, Complex.I_ne_zero, hpi]
    simpa only [hid] using hmul
  exact ⟨conformalPoleMap_basepoint F, hd, hd_ne hF0, conformalPoleMap_one F,
    hPade, hs_lim, hK_lim, hpt_lim⟩

/-- Unconditional non-vacuous transcendental witness for
`montessus_simple_pole_one_pade_convergence` and
`conformalPade_transcendental_stokesConstant_tendsto` using the non-rational analytic remainder
$G(s) = \exp(s / 2)$ ($R = 2 > 1$, $F = 1$, $K = 1$, $T_0 = 2 i \sqrt{\pi}$). -/
theorem conformalPade_transcendental_witness :
    let F : ℂ := 1
    let T₀ : ℂ := 2 * Complex.I * (Real.sqrt Real.pi : ℂ)
    let K : ℤ := 1
    let g : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ n / (n.factorial : ℂ)
    let G : ℂ → ℂ := fun s ↦ Complex.exp (s / 2)
    let R : ℝ := 2
    let c : ℂ := (K : ℂ) * T₀ / (2 * Complex.I * (Real.sqrt Real.pi : ℂ))
    let a : ℕ → ℂ := fun n ↦ g n - c
    let P := montessusPadeNumer a
    let Q := montessusPadeDenom a
    let sPole := fun M : ℕ ↦ a M / a (M + 1)
    F ∈ Complex.slitPlane ∧ T₀ ≠ 0 ∧ K ≠ 0 ∧ 1 < R ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ g n * z ^ n) (G z)) ∧
      Tendsto sPole atTop (𝓝 1) ∧
      Tendsto (fun M ↦
        (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
          ((P M).eval (sPole M) / (Q M).derivative.eval (sPole M)))
        atTop (𝓝 (K : ℂ)) := by
  intro F T₀ K g G R c a P Q sPole
  have hF : F ∈ Complex.slitPlane := by simp [F, Complex.mem_slitPlane_iff]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hT₀ : T₀ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hpi
  have hK : K ≠ 0 := one_ne_zero
  have hR : 1 < R := by norm_num [R]
  have hg : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ g n * z ^ n) (G z) := by
    intro z _
    have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z / 2 : ℂ)
    rw [← Complex.exp_eq_exp_ℂ] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [NormedSpace.expSeries_apply_eq, smul_eq_mul]
    dsimp only [g]
    simp only [div_eq_mul_inv]; ring
  have hmain := conformalPade_transcendental_stokesConstant_tendsto hF hT₀ hK hR hg
  exact ⟨hF, hT₀, hK, hR, hg, hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.1⟩

private lemma real_log_factorial_pred_eq_logGamma_re {n : ℕ} (hn : 0 < n) :
    Real.log (((n - 1).factorial : ℕ) : ℝ) = (TauCeti.logGamma (n : ℂ)).re := by
  have hmem : (n : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.natCast_re, Nat.cast_pos]; exact hn)
  have hexp := TauCeti.exp_logGamma hmem
  have hgam : Complex.Gamma (n : ℂ) = (((n - 1).factorial : ℕ) : ℂ) := by
    have hnat : (n : ℂ) = (((n - 1 : ℕ) : ℂ) + 1) := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      exact_mod_cast this
    rw [hnat, Complex.Gamma_nat_eq_factorial]
  rw [hgam] at hexp
  have hnorm := congrArg norm hexp
  rw [Complex.norm_exp, Complex.norm_natCast] at hnorm
  rw [← hnorm, Real.log_exp]

private lemma abs_log_factorial_pred_sub_stirling_le {n : ℕ} (hn : 0 < n) :
    |Real.log (((n - 1).factorial : ℕ) : ℝ) -
        (((n : ℝ) - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi) / 2)| ≤
      2 / (n : ℝ) := by
  have harg : |(n : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n), abs_zero]
    linarith [Real.pi_pos]
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hst := TauCeti.norm_logGamma_sub_stirling_le (s := (n : ℂ)) (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (by linarith [Real.pi_pos]) harg hne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.norm_natCast] at hst
  have hre := (Complex.abs_re_le_norm _).trans hst
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  have hcast :
      ((n : ℂ) - 1 / 2) * (Real.log (n : ℝ) : ℂ) - (n : ℂ) +
          (Real.log (2 * Real.pi) / 2 : ℝ) =
        ((((n : ℝ) - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
          Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hre_sub :
      (TauCeti.logGamma (n : ℂ) -
        (((n : ℂ) - 1 / 2) * Complex.log (n : ℂ) - (n : ℂ) +
          (Real.log (2 * Real.pi) / 2 : ℝ))).re =
        Real.log (((n - 1).factorial : ℕ) : ℝ) -
          (((n : ℝ) - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi) / 2) := by
    rw [hlog, hcast, Complex.sub_re, real_log_factorial_pred_eq_logGamma_re hn,
      Complex.ofReal_re]
  simpa only [hre_sub, Real.norm_eq_abs] using hre

/-- **First-Principles Fold ($A_2$) Stokes Constant Computation**: for the normalized Airy/fold
phase `catastropheA2 3` ($f(u) = u^3 + 3u$), the two critical points are $u_\pm = \pm i$ with
singulant $F_{+-} = -4$ and second derivatives $\lambda_\pm = \pm 6 i$. Using the exact integral
representation `foldTransseriesIntegralCoeff` and Stirling's asymptotic
(`TauCeti.norm_logGamma_sub_stirling_le`), the Darboux ratio converges unconditionally to
$K_{+-} = 1$:
$$\lim_{m \to \infty} \frac{T_{A_2, m}^{(+)}}{\frac{1}{2\pi i} \frac{(m - 1)!}{F_{+-}^m}
T_{A_2, 0}^{(-)}} = 1.$$ -/
theorem foldTransseriesIntegralCoeff_airy_stokesConstant :
    let uPlus : EuclideanSpace ℂ (Fin 1) := toLp 2 ![Complex.I]
    let uMinus : EuclideanSpace ℂ (Fin 1) := toLp 2 ![-Complex.I]
    let lamPlus : ℂ := deriv (deriv (catastropheA2Phase 3)) Complex.I
    let lamMinus : ℂ := deriv (deriv (catastropheA2Phase 3)) (-Complex.I)
    let F : ℂ := singulant (catastropheA2 3) uPlus uMinus
    let T0Minus : ℂ := (2 * Real.pi * Complex.I / lamMinus) ^ (1 / 2 : ℂ)
    IsHolomorphicCriticalPoint (catastropheA2 3) uPlus ∧
      IsHolomorphicCriticalPoint (catastropheA2 3) uMinus ∧
      F = -4 ∧
      Tendsto
        (fun m : ℕ ↦
          foldTransseriesIntegralCoeff lamPlus m /
            (1 / (2 * Real.pi * Complex.I) * (((m - 1).factorial : ℂ) / F ^ m) * T0Minus))
        atTop (𝓝 (1 : ℂ)) := by
  intro uPlus uMinus lamPlus lamMinus F T0Minus
  have hcritP : IsHolomorphicCriticalPoint (catastropheA2 3) uPlus := by
    rw [isHolomorphicCriticalPoint_catastropheA2_iff]
    change 3 * Complex.I ^ 2 + 3 = 0
    rw [Complex.I_sq]; ring
  have hcritM : IsHolomorphicCriticalPoint (catastropheA2 3) uMinus := by
    rw [isHolomorphicCriticalPoint_catastropheA2_iff]
    change 3 * (-Complex.I) ^ 2 + 3 = 0
    rw [neg_sq, Complex.I_sq]; ring
  have hF : F = -4 := by
    dsimp only [F]
    rw [singulant_def, catastropheA2_apply, catastropheA2_apply]
    simp only [uPlus, uMinus, Matrix.cons_val_zero]
    calc Complex.I * ((Complex.I ^ 3 + 3 * Complex.I) -
            ((-Complex.I) ^ 3 + 3 * (-Complex.I)))
        = Complex.I * (2 * Complex.I * Complex.I ^ 2 + 6 * Complex.I) := by ring
      _ = Complex.I * (2 * Complex.I * (-1) + 6 * Complex.I) := by rw [Complex.I_sq]
      _ = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; ring
  have hlamP : lamPlus = 6 * Complex.I := by
    dsimp only [lamPlus]
    rw [deriv_deriv_catastropheA2Phase]
  have hlamM : lamMinus = -6 * Complex.I := by
    dsimp only [lamMinus]
    rw [deriv_deriv_catastropheA2Phase]; ring
  have hsqrtP : (2 * Real.pi * Complex.I / lamPlus) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / 3) : ℂ) := by
    rw [hlamP]
    have hq : (2 * (Real.pi : ℂ) * Complex.I) / (6 * Complex.I) = ((Real.pi / 3 : ℝ) : ℂ) := by
      field_simp [Complex.I_ne_zero]; push_cast; ring
    rw [hq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / 3), ← Real.sqrt_eq_rpow]
  have hT0M : T0Minus = Complex.I * (Real.sqrt (Real.pi / 3) : ℂ) := by
    dsimp only [T0Minus]
    rw [hlamM]
    have hq : (2 * (Real.pi : ℂ) * Complex.I) / (-6 * Complex.I) =
        (-(Real.pi / 3 : ℝ) : ℂ) := by
      field_simp [Complex.I_ne_zero]; push_cast; ring
    rw [hq, Complex.cpow_def_of_ne_zero
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))]
    have hlog : Complex.log (-((Real.pi / 3 : ℝ) : ℂ)) =
        (Real.log (Real.pi / 3) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [Complex.log, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < Real.pi / 3),
        ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith [Real.pi_pos])]
    rw [hlog, add_mul, Complex.exp_add]
    have h1 : Complex.exp ((Real.log (Real.pi / 3) : ℂ) * (1 / 2 : ℂ)) =
        (Real.sqrt (Real.pi / 3) : ℂ) := by
      rw [show (Real.log (Real.pi / 3) : ℂ) * (1 / 2 : ℂ) =
          (((1 / 2 : ℝ) * Real.log (Real.pi / 3) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      ring_nf
    have h2 : Complex.exp (((Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ)) = Complex.I := by
      rw [show ((Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [h1, h2, mul_comm]
  have hlamP_im : 0 < lamPlus.im := by rw [hlamP]; simp
  let r : ℕ → ℝ := fun m ↦
    2 * Real.pi * (m : ℝ) * ((6 * m).factorial : ℝ) /
      (((2 * m).factorial : ℝ) * ((3 * m).factorial : ℝ) * (m.factorial : ℝ) * 432 ^ m)
  have hr_eq : ∀ᶠ m in atTop,
      foldTransseriesIntegralCoeff lamPlus m /
          (1 / (2 * Real.pi * Complex.I) * (((m - 1).factorial : ℂ) / F ^ m) * T0Minus) =
        (r m : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [foldTransseriesIntegralCoeff_eq_of_im_pos hlamP_im m, hF, hsqrtP, hT0M]
    have hdiv_lam : (2 * Complex.I / lamPlus) ^ (3 * m) = (1 / 3 : ℂ) ^ (3 * m) := by
      rw [hlamP]
      congr 1
      field_simp [Complex.I_ne_zero]
      ring
    rw [hdiv_lam, show (6 * (m : ℤ) - 1) = 2 * ((3 * m : ℕ) : ℤ) - 1 by push_cast; ring,
      Nat.cast_intDoubleFactorial_two_mul_sub_one (3 * m)]
    have h6m : 2 * (3 * m) = 6 * m := by ring
    rw [h6m]
    have hm_fact : ((m - 1).factorial : ℂ) * (m : ℂ) = (m.factorial : ℂ) := by
      have := Nat.mul_factorial_pred (by omega : m ≠ 0)
      rw [mul_comm] at this
      exact_mod_cast this
    have hsqrt_ne : (Real.sqrt (Real.pi / 3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfac1 : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((3 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac3 : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_id : (-4 : ℂ) ^ m / ((-1 : ℂ) ^ m * (2 : ℂ) ^ (3 * m) * (2 : ℂ) ^ (3 * m) *
        (3 : ℂ) ^ (3 * m)) = (1 / (432 : ℂ) ^ m) := by
      have h4 : (-4 : ℂ) ^ m = (-1 : ℂ) ^ m * (2 : ℂ) ^ (2 * m) := by
        rw [show (-4 : ℂ) = (-1 : ℂ) * (2 : ℂ) ^ 2 by norm_num, mul_pow, ← pow_mul]
      rw [h4]
      have h432 : (432 : ℂ) ^ m = (2 : ℂ) ^ (4 * m) * (3 : ℂ) ^ (3 * m) := by
        rw [show (432 : ℂ) = (2 : ℂ) ^ 4 * (3 : ℂ) ^ 3 by norm_num, mul_pow, ← pow_mul, ← pow_mul]
      rw [h432]
      have h_m1 : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      have h_3 : (3 : ℂ) ^ (3 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h_m1, pow_ne_zero (3 * m) two_ne_zero, h_3]
      rw [← pow_add, ← pow_mul, show 2 * m + 4 * m = 3 * m * 2 by ring]
    dsimp only [r]
    push_cast
    rw [← hm_fact]
    calc (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
            (((6 * m).factorial : ℂ) / (2 ^ (3 * m) * ((3 * m).factorial : ℂ)) / 2 ^ (3 * m)) *
            (Real.sqrt (Real.pi / 3) : ℂ) * (1 / 3 : ℂ) ^ (3 * m) /
          (1 / (2 * (Real.pi : ℂ) * Complex.I) * (((m - 1).factorial : ℂ) / (-4) ^ m) *
            (Complex.I * (Real.sqrt (Real.pi / 3) : ℂ)))
        = (2 * (Real.pi : ℂ) * ((6 * m).factorial : ℂ) /
            (((2 * m).factorial : ℂ) * ((3 * m).factorial : ℂ) * ((m - 1).factorial : ℂ))) *
            ((-4 : ℂ) ^ m / ((-1 : ℂ) ^ m * (2 : ℂ) ^ (3 * m) * (2 : ℂ) ^ (3 * m) *
              (3 : ℂ) ^ (3 * m))) := by
          rw [div_pow, one_pow]
          field_simp [Complex.I_ne_zero, hsqrt_ne, hfac1, hfac2, hfac3, hpi_ne,
            pow_ne_zero (3 * m) (by norm_num : (3 : ℂ) ≠ 0), pow_ne_zero (3 * m) two_ne_zero,
            pow_ne_zero m (by norm_num : (-4 : ℂ) ≠ 0)]
          rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (2 * (Real.pi : ℂ) * ((6 * m).factorial : ℂ) /
            (((2 * m).factorial : ℂ) * ((3 * m).factorial : ℂ) * ((m - 1).factorial : ℂ))) *
            (1 / (432 : ℂ) ^ m) := by rw [hpow_id]
      _ = 2 * (Real.pi : ℂ) * (m : ℂ) * ((6 * m).factorial : ℂ) /
            (((2 * m).factorial : ℂ) * ((3 * m).factorial : ℂ) *
              (((m - 1).factorial : ℂ) * (m : ℂ)) * 432 ^ m) := by
          field_simp [hm_ne, hfac1, hfac2, hfac3, pow_ne_zero m (by norm_num : (432 : ℂ) ≠ 0)]
  have hlog_tend : Tendsto (fun m : ℕ ↦ Real.log (r m)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ m in atTop, ‖Real.log (r m)‖ ≤ 4 / (m : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h_pred : ∀ k : ℕ, 0 < k →
          ((k * m).factorial : ℝ) = (k : ℝ) * (m : ℝ) * (((k * m - 1).factorial : ℕ) : ℝ) := by
        intro k hk
        have hkm : 0 < k * m := mul_pos hk hm
        have hnat : (k * m).factorial = k * m * (k * m - 1).factorial :=
          (Nat.mul_factorial_pred hkm.ne').symm
        exact_mod_cast hnat
      have hm1 : (m.factorial : ℝ) = (m : ℝ) * (((m - 1).factorial : ℕ) : ℝ) := by
        simpa using h_pred 1 one_pos
      have hr_pred : r m =
          (2 * Real.pi / (m : ℝ)) * (((6 * m - 1).factorial : ℕ) : ℝ) /
            ((((2 * m - 1).factorial : ℕ) : ℝ) * (((3 * m - 1).factorial : ℕ) : ℝ) *
              (((m - 1).factorial : ℕ) : ℝ) * 432 ^ m) := by
        dsimp only [r]
        rw [h_pred 6 (by norm_num), h_pred 2 (by norm_num), h_pred 3 (by norm_num), hm1]
        push_cast
        have hf2 : (((2 * m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : (((3 * m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf1 : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hm_pos.ne', hf2, hf3, hf1, pow_ne_zero m (by norm_num : (432 : ℝ) ≠ 0)]
        ring
      have hf6_pos : (0 : ℝ) < ((6 * m - 1).factorial : ℕ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf2_pos : (0 : ℝ) < ((2 * m - 1).factorial : ℕ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf3_pos : (0 : ℝ) < ((3 * m - 1).factorial : ℕ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf1_pos : (0 : ℝ) < ((m - 1).factorial : ℕ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hlog_rm : Real.log (r m) =
          Real.log (((6 * m - 1).factorial : ℕ) : ℝ) -
            Real.log (((2 * m - 1).factorial : ℕ) : ℝ) -
            Real.log (((3 * m - 1).factorial : ℕ) : ℝ) -
            Real.log (((m - 1).factorial : ℕ) : ℝ) +
            Real.log (2 * Real.pi) - Real.log (m : ℝ) - (m : ℝ) * Real.log 432 := by
        rw [hr_pred, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) hf6_pos.ne',
          Real.log_div (by positivity) hm_pos.ne',
          Real.log_mul (by positivity) (pow_ne_zero m (by norm_num : (432 : ℝ) ≠ 0)),
          Real.log_mul (by positivity) hf1_pos.ne',
          Real.log_mul hf2_pos.ne' hf3_pos.ne',
          Real.log_pow]
        ring
      let S : ℕ → ℝ := fun n ↦
        ((n : ℝ) - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi) / 2
      have hlog_mul : ∀ k : ℕ, 0 < k → Real.log ((k * m : ℕ) : ℝ) = Real.log k + Real.log m := by
        intro k hk
        push_cast
        exact Real.log_mul (Nat.cast_ne_zero.mpr hk.ne') hm_pos.ne'
      have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      have hlog432 : Real.log (432 : ℝ) = 4 * Real.log 2 + 3 * Real.log 3 := by
        rw [show (432 : ℝ) = (2 : ℝ) ^ 4 * (3 : ℝ) ^ 3 by norm_num,
          Real.log_mul (pow_ne_zero 4 two_ne_zero) (pow_ne_zero 3 (by norm_num)),
          Real.log_pow, Real.log_pow]
        ring
      have hS_cancel : S (6 * m) - S (2 * m) - S (3 * m) - S m =
          Real.log (m : ℝ) + (m : ℝ) * Real.log 432 - Real.log (2 * Real.pi) := by
        dsimp only [S]
        rw [hlog_mul 6 (by norm_num), hlog_mul 2 (by norm_num), hlog_mul 3 (by norm_num)]
        norm_num [hlog6, hlog432]
        ring
      have hdiff_id : Real.log (r m) =
          (Real.log (((6 * m - 1).factorial : ℕ) : ℝ) - S (6 * m)) -
            (Real.log (((2 * m - 1).factorial : ℕ) : ℝ) - S (2 * m)) -
            (Real.log (((3 * m - 1).factorial : ℕ) : ℝ) - S (3 * m)) -
            (Real.log (((m - 1).factorial : ℕ) : ℝ) - S m) := by
        linear_combination hlog_rm + hS_cancel
      have hb6 := abs_log_factorial_pred_sub_stirling_le (by omega : 0 < 6 * m)
      have hb2 := abs_log_factorial_pred_sub_stirling_le (by omega : 0 < 2 * m)
      have hb3 := abs_log_factorial_pred_sub_stirling_le (by omega : 0 < 3 * m)
      have hb1 := abs_log_factorial_pred_sub_stirling_le hm
      rw [hdiff_id, Real.norm_eq_abs]
      have htri : |Real.log (((6 * m - 1).factorial : ℕ) : ℝ) - S (6 * m) -
            (Real.log (((2 * m - 1).factorial : ℕ) : ℝ) - S (2 * m)) -
            (Real.log (((3 * m - 1).factorial : ℕ) : ℝ) - S (3 * m)) -
            (Real.log (((m - 1).factorial : ℕ) : ℝ) - S m)| ≤
          |Real.log (((6 * m - 1).factorial : ℕ) : ℝ) - S (6 * m)| +
            |Real.log (((2 * m - 1).factorial : ℕ) : ℝ) - S (2 * m)| +
            |Real.log (((3 * m - 1).factorial : ℕ) : ℝ) - S (3 * m)| +
            |Real.log (((m - 1).factorial : ℕ) : ℝ) - S m| := by
        linarith [abs_sub (Real.log (((6 * m - 1).factorial : ℕ) : ℝ) - S (6 * m) -
            (Real.log (((2 * m - 1).factorial : ℕ) : ℝ) - S (2 * m)) -
            (Real.log (((3 * m - 1).factorial : ℕ) : ℝ) - S (3 * m)))
            (Real.log (((m - 1).factorial : ℕ) : ℝ) - S m),
          abs_sub (Real.log (((6 * m - 1).factorial : ℕ) : ℝ) - S (6 * m) -
            (Real.log (((2 * m - 1).factorial : ℕ) : ℝ) - S (2 * m)))
            (Real.log (((3 * m - 1).factorial : ℕ) : ℝ) - S (3 * m)),
          abs_sub (Real.log (((6 * m - 1).factorial : ℕ) : ℝ) - S (6 * m))
            (Real.log (((2 * m - 1).factorial : ℕ) : ℝ) - S (2 * m))]
      refine htri.trans ?_
      have hsum_bd : 2 / ((6 * m : ℕ) : ℝ) + 2 / ((2 * m : ℕ) : ℝ) +
          2 / ((3 * m : ℕ) : ℝ) + 2 / (m : ℝ) = 4 / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith [hb6, hb2, hb3, hb1, hsum_bd]
    have h4_zero : Tendsto (fun m : ℕ ↦ (4 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (4 : ℝ)
    exact squeeze_zero_norm' hbound h4_zero
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have hexp_lim : Tendsto (fun m ↦ Real.exp (Real.log (r m))) atTop (𝓝 1) := by
      simpa only [Real.exp_zero, Function.comp_def] using
        (Real.continuous_exp.tendsto 0).comp hlog_tend
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    exact Real.exp_log (by dsimp only [r]; positivity)
  exact ⟨hcritP, hcritM, hF, (tendsto_congr' hr_eq).mpr
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend)⟩

/-! ### 3. Non-Collapse Borel Pushforward Witnesses -/

/-- Non-collapse witness for `euclideanOscillatoryIntegral_eq_integral_borelPushforward` and
`rotatedOscillatoryIntegral_eq_integral_borelPushforward` at $d = 1$, $f(x) = x_0^2 / 2$, $k = 1$,
and $\theta = \pi / 2$: integrability holds and the pushforward Borel integral equals
$\sqrt{2\pi} \neq 0$. -/
theorem borelPushforward_euclidean_half_sq_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2 / 2
    AEMeasurable f volume ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp (-((1 : ℝ) : ℂ) * (f x : ℂ))) volume ∧
      (∫ t : ℝ, Complex.exp (((1 : ℝ) : ℂ) * (t : ℂ)) ∂(borelPushforwardMeasure 1 f)) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ∧
      euclideanOscillatoryIntegral 1 f 1 ≠ 0 := by
  intro f
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.measurePreserving_funUnique volume (Fin 1))
  have hf_cont : Continuous f := by
    dsimp [f]; fun_prop
  have hreal_int : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hint_real_eucl : Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) volume :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hreal_int
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (-((1 : ℝ) : ℂ) * (f x : ℂ))) volume := by
    refine hint_real_eucl.mono'
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hf_cont))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    dsimp [f]
    rw [show (-1 : ℂ) * (((x 0) ^ 2 / 2 : ℝ) : ℂ) =
      ((-(1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hint_eval : (∫ x : EuclideanSpace ℝ (Fin 1), Complex.exp (-((1 : ℝ) : ℂ) * (f x : ℂ))) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have hcomp :
        (∫ x : EuclideanSpace ℝ (Fin 1), Complex.exp (-((1 : ℝ) : ℂ) * (f x : ℂ))) =
          ∫ u : ℝ, ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) := by
      rw [← he.integral_comp' (fun u : ℝ ↦ ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hex : e x = x 0 := rfl
      dsimp only [f]
      rw [hex, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hcomp, integral_complex_ofReal, integral_gaussian (1 / 2 : ℝ)]
    congr 1
    rw [div_eq_mul_inv, inv_div, mul_comm, show (2 : ℝ) / 1 = 2 by norm_num]
  have hpush :
      (∫ t : ℝ, Complex.exp (((1 : ℝ) : ℂ) * (t : ℂ)) ∂(borelPushforwardMeasure 1 f)) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have hbp :=
      euclideanOscillatoryIntegral_eq_integral_borelPushforward hf_cont.aemeasurable 1 hint
    rw [euclideanOscillatoryIntegral_def, hint_eval] at hbp
    have hpref_ne : oscillatoryPrefactor 1 1 ≠ 0 := by
      rw [oscillatoryPrefactor_def, Nat.cast_one]
      intro h0
      rw [Complex.cpow_eq_zero_iff] at h0
      have hdiv : (1 : ℂ) / (2 * Real.pi * Complex.I) ≠ 0 :=
        one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      exact hdiv h0.1
    exact (mul_left_cancel₀ hpref_ne hbp).symm
  have heuc_ne : euclideanOscillatoryIntegral 1 f 1 ≠ 0 := by
    rw [euclideanOscillatoryIntegral_def, hint_eval]
    have hpref_ne : oscillatoryPrefactor 1 1 ≠ 0 := by
      rw [oscillatoryPrefactor_def, Nat.cast_one]
      intro h0
      rw [Complex.cpow_eq_zero_iff] at h0
      exact (one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)) h0.1
    have hsq_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    exact mul_ne_zero hpref_ne hsq_ne
  exact ⟨hf_cont.aemeasurable, hint, hpush, heuc_ne⟩

/-- Non-collapse witness for `setIntegral_oscillatory_eq_integral_borelPushforwardDomain` on the
finite-measure unit interval $\Omega = \{x \in \mathbb{R}^1 \mid x_0 \in [0, 1]\}$ with
constant phase $f = 0$ and $k = 1$, evaluating to $1 \neq 0$. -/
theorem borelPushforwardDomain_oscillatory_unitInterval_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc 0 1}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    AEMeasurable f (volume.restrict Ω) ∧
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (f x : ℂ))) Ω volume ∧
      (∫ t : ℝ, Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ))
        ∂(borelPushforwardDomainMeasure 1 Ω f)) = 1 := by
  intro Ω f
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.measurePreserving_funUnique volume (Fin 1))
  have hvol : volume Ω = 1 := by
    have hpre := he.measure_preimage (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc.nullMeasurableSet
    have hset : e ⁻¹' Set.Icc (0 : ℝ) 1 = Ω := rfl
    rw [hset, Real.volume_Icc] at hpre
    simpa using hpre
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (f x : ℂ))) Ω volume := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ)) (volume.restrict Ω) :=
      integrableOn_const (hs := hvol ▸ ENNReal.one_ne_top)
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by simp [f])
  have heval : (∫ t : ℝ, Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ))
      ∂(borelPushforwardDomainMeasure 1 Ω f)) = 1 := by
    rw [← setIntegral_oscillatory_eq_integral_borelPushforwardDomain
      (aemeasurable_const : AEMeasurable f (volume.restrict Ω)) 1 hint]
    simp [Measure.real, hvol]
  exact ⟨aemeasurable_const, hint, heval⟩

end

end Papers.arxiv_2606_28271
