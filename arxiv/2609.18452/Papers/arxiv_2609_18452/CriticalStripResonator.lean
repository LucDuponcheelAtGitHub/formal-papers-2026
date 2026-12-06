module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
public import PaperLib.NumberTheory.FunctionField.QuadraticCharSum
public import PaperLib.NumberTheory.FunctionField.QuadraticLFunction

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Critical-Strip Long Resonator, Euler Products, and Exact `S₁(σ)` / `S₂(σ)` Bounds

Section 5 (Section 6 in v2) long-resonator construction, exact Euler-product identities, and
non-asymptotic main-term plus Weil error bounds for `S₁(σ)` and `S₂(σ)` of Hossain
(`arXiv:2609.18452v3`, `New_version.tex`), parametrized by $Y$-smooth exponent tuples.
-/

public section
open Polynomial
namespace Papers.arxiv_2609_18452

/-! ### 1. Constants from Eq. (1.3) -/

/-- The parameter $\alpha_q(b) = \frac{2\zeta_q(2)}{\ln q}\ln\frac{(1+b)^2}{1+b^2}$ (Eq. (1.3)). -/
@[expose] noncomputable def alphaQ (F : Type*) (b : ℝ) : ℝ :=
  2 * Polynomial.polyZeta F 2 / Real.log (Nat.card F) * Real.log ((1 + b) ^ 2 / (1 + b ^ 2))

/-- The parameter $\beta_q(b) = q\,\alpha_q(b)$ from Eq. (1.3). -/
@[expose] noncomputable def betaQ (F : Type*) (b : ℝ) : ℝ := (Nat.card F : ℝ) * alphaQ F b

/-- The constant $\beta_q(\sigma, b) = b\zeta_q(2 - \sigma)\beta_q(b)^{\sigma - 1}$ (Eq. (1.3)). -/
@[expose] noncomputable def betaQSigma (F : Type*) (σ b : ℝ) : ℝ :=
  b * Polynomial.polyZeta F (2 - σ) * (betaQ F b) ^ (σ - 1)

/-- The diagonal resonator logarithm $\lambda(b) = \ln\frac{1 + b^2}{(1 - b^2)^2}$ (Section 6). -/
@[expose] noncomputable def lambdaB (b : ℝ) : ℝ := Real.log ((1 + b ^ 2) / (1 - b ^ 2) ^ 2)

/-- Definitional unfolding of `alphaQ`. -/
theorem alphaQ_def (F : Type*) (b : ℝ) :
    alphaQ F b =
      2 * Polynomial.polyZeta F 2 / Real.log (Nat.card F) *
        Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) := rfl

/-- Definitional unfolding of `betaQ`. -/
theorem betaQ_def (F : Type*) (b : ℝ) : betaQ F b = (Nat.card F : ℝ) * alphaQ F b := rfl

/-- Definitional unfolding of `betaQSigma`. -/
theorem betaQSigma_def (F : Type*) (σ b : ℝ) :
    betaQSigma F σ b = b * Polynomial.polyZeta F (2 - σ) * (betaQ F b) ^ (σ - 1) := rfl

/-- Definitional unfolding of `lambdaB`. -/
theorem lambdaB_def (b : ℝ) :
    lambdaB b = Real.log ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) := rfl

/-- For any finite nontrivial `F` and `b > 0`, `alphaQ F b > 0`. -/
theorem alphaQ_pos {F : Type*} [Finite F] [Nontrivial F] {b : ℝ} (hb : 0 < b) : 0 < alphaQ F b :=
  mul_pos (div_pos (mul_pos two_pos (polyZeta_pos (by norm_num)))
      (Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))))
    (Real.log_pos (by rw [one_lt_div (by positivity)]; nlinarith))

/-- For any finite nontrivial `F` and `b > 0`, `betaQ F b > 0`. -/
theorem betaQ_pos {F : Type*} [Finite F] [Nontrivial F] {b : ℝ} (hb : 0 < b) : 0 < betaQ F b :=
  mul_pos (by exact_mod_cast Nat.card_pos (α := F)) (alphaQ_pos hb)

/-- For any finite nontrivial `F`, `σ < 1`, and `b > 0`, `betaQSigma F σ b > 0`. -/
theorem betaQSigma_pos {F : Type*} [Finite F] [Nontrivial F] {σ b : ℝ} (hσ : σ < 1) (hb : 0 < b) :
    0 < betaQSigma F σ b :=
  mul_pos (mul_pos hb (polyZeta_pos (by linarith))) (Real.rpow_pos_of_pos (betaQ_pos hb) _)

/-- For `0 < b < 1`, `lambdaB b > 0`. -/
theorem lambdaB_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < lambdaB b := by
  have h1mb2 : 0 < 1 - b ^ 2 := by nlinarith
  exact Real.log_pos (by rw [one_lt_div (sq_pos_of_pos h1mb2)]; nlinarith [sq_pos_of_pos hb0])

/-- Exponential unfolding: `exp (lambdaB b) = (1 + b ^ 2) / (1 - b ^ 2) ^ 2` for `0 ≤ b < 1`. -/
theorem exp_lambdaB {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Real.exp (lambdaB b) = (1 + b ^ 2) / (1 - b ^ 2) ^ 2 :=
  Real.exp_log (div_pos (by positivity) (sq_pos_of_pos (by nlinarith : 0 < 1 - b ^ 2)))

/-- Key identity: `lambdaB b + 2 * Real.log (1 - b) = -Real.log ((1 + b) ^ 2 / (1 + b ^ 2))`. -/
theorem lambdaB_add_two_mul_log_one_sub {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    lambdaB b + 2 * Real.log (1 - b) = -Real.log ((1 + b) ^ 2 / (1 + b ^ 2)) := by
  have h1mb : 0 < 1 - b := by linarith
  have h1mb2 : 0 < 1 - b ^ 2 := by nlinarith
  have h1pb2 : 0 < 1 + b ^ 2 := by positivity
  unfold lambdaB
  rw [show 2 * Real.log (1 - b) = Real.log ((1 - b) ^ 2) by rw [Real.log_pow]; norm_num,
    ← Real.log_mul (div_pos h1pb2 (sq_pos_of_pos h1mb2)).ne' (sq_pos_of_pos h1mb).ne',
    show ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) * (1 - b) ^ 2 = ((1 + b) ^ 2 / (1 + b ^ 2))⁻¹ by
      field_simp [h1mb2.ne', h1pb2.ne', (by linarith : (1 + b) ≠ 0), h1mb.ne']; ring,
    Real.log_inv]

/-! ### 2. Critical-Strip Resonator, Prime Log Approximation, and Sums `S₁`, `S₂` -/

/-- Prime-sum approximation `S_P(σ, Y₀) = ∑_{deg Q ≤ Y₀} χ_P(Q) / |Q|^σ` to `log L(σ, χ_P)`. -/
@[expose] noncomputable def primeLogApprox (F : Type*) [Field F] [Finite F]
    (σ : ℝ) (Y₀ : ℕ) (P : F[X]) : ℝ :=
  ∑ Q ∈ monicIrreduciblesLeFinset F Y₀, (quadChar P Q : ℝ) / (polyNorm Q : ℝ) ^ σ

/-- Long resonator `R_P = ∏_{deg Q ≤ Y} (1 - b χ_P(Q))⁻¹` from Section 6. -/
@[expose] noncomputable def critResonator (F : Type*) [Field F] [Finite F]
    (Y : ℕ) (b : ℝ) (P : F[X]) : ℝ :=
  ∏ Q ∈ monicIrreduciblesLeFinset F Y, (1 - b * (quadChar P Q : ℝ))⁻¹

/-- First weighted resonator sum `S₁(σ) = ∑_{P ∈ P_N} R_P ^ 2`. -/
@[expose] noncomputable def critS1 (F : Type*) [Field F] [Finite F] (N Y : ℕ) (b : ℝ) : ℝ :=
  ∑ P ∈ monicIrreduciblesFinset F N, critResonator F Y b P ^ 2

/-- Second weighted resonator sum `S₂(σ) = ∑_{P ∈ P_N} S_P(σ, Y₀) R_P ^ 2`. -/
@[expose] noncomputable def critS2 (F : Type*) [Field F] [Finite F]
    (N : ℕ) (σ : ℝ) (Y₀ Y : ℕ) (b : ℝ) : ℝ :=
  ∑ P ∈ monicIrreduciblesFinset F N, primeLogApprox F σ Y₀ P * critResonator F Y b P ^ 2

/-- Definitional unfolding of `primeLogApprox`. -/
theorem primeLogApprox_def (F : Type*) [Field F] [Finite F] (σ : ℝ) (Y₀ : ℕ) (P : F[X]) :
    primeLogApprox F σ Y₀ P =
      ∑ Q ∈ monicIrreduciblesLeFinset F Y₀, (quadChar P Q : ℝ) / (polyNorm Q : ℝ) ^ σ := rfl

/-- Definitional unfolding of `critResonator`. -/
theorem critResonator_def (F : Type*) [Field F] [Finite F] (Y : ℕ) (b : ℝ) (P : F[X]) :
    critResonator F Y b P =
      ∏ Q ∈ monicIrreduciblesLeFinset F Y, (1 - b * (quadChar P Q : ℝ))⁻¹ := rfl

/-- Definitional unfolding of `critS1`. -/
theorem critS1_def (F : Type*) [Field F] [Finite F] (N Y : ℕ) (b : ℝ) :
    critS1 F N Y b = ∑ P ∈ monicIrreduciblesFinset F N, critResonator F Y b P ^ 2 := rfl

/-- Definitional unfolding of `critS2`. -/
theorem critS2_def (F : Type*) [Field F] [Finite F] (N : ℕ) (σ : ℝ) (Y₀ Y : ℕ) (b : ℝ) :
    critS2 F N σ Y₀ Y b =
      ∑ P ∈ monicIrreduciblesFinset F N, primeLogApprox F σ Y₀ P * critResonator F Y b P ^ 2 := rfl

section ResonatorAndEuler
variable {F : Type*} [Field F] [Finite F]

/-- Every Euler factor of `critResonator` is positive, so `critResonator F Y b P > 0`. -/
theorem critResonator_pos {Y : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (P : F[X]) :
    0 < critResonator F Y b P :=
  Finset.prod_pos fun Q _ ↦ inv_pos.mpr (by
    have hchi : (quadChar P Q : ℝ) ≤ 1 := by
      exact_mod_cast (le_abs_self _).trans (quadChar_abs_le_one P Q)
    nlinarith)

/-- Pointwise upper bound `R_P ≤ (1 - b)⁻¹ ^ Π_q(Y)`. -/
theorem critResonator_le {Y : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (P : F[X]) :
    critResonator F Y b P ≤ (1 - b)⁻¹ ^ monicIrreducibleCountLe F Y := by
  have h1mb : 0 < 1 - b := by linarith
  have hchi : ∀ Q, (quadChar P Q : ℝ) ≤ 1 := fun Q ↦ by
    exact_mod_cast (le_abs_self _).trans (quadChar_abs_le_one P Q)
  exact (Finset.prod_le_prod₀ (fun Q _ ↦ inv_nonneg.mpr (by nlinarith [hchi Q]))
    (fun Q _ ↦ inv_anti₀ h1mb (by nlinarith [hchi Q]))).trans_eq
    (by rw [Finset.prod_const, monicIrreducibleCountLe_def])

/-- Pointwise square upper bound `R_P ^ 2 ≤ (1 - b)⁻¹ ^ (2 * Π_q(Y))` (Eq. (6.15)). -/
theorem critResonator_sq_le {Y : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (P : F[X]) :
    critResonator F Y b P ^ 2 ≤ (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y) :=
  (pow_le_pow_left₀ (critResonator_pos hb0 hb1 P).le (critResonator_le hb0 hb1 P) 2).trans_eq
    (by rw [← pow_mul, mul_comm])

/-- Whenever `π_q(N) > 0` and `0 ≤ b < 1`, the denominator sum `critS1 F N Y b` is positive. -/
theorem critS1_pos {N Y : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hN : 0 < monicIrreducibleCount F N) : 0 < critS1 F N Y b :=
  Finset.sum_pos (fun P _ ↦ sq_pos_of_pos (critResonator_pos hb0 hb1 P))
    (Finset.card_pos.mp (by rwa [card_monicIrreduciblesFinset]))

/-- Averaging inequality (Eq. (6.3)): there exists `P ∈ P_N` with `S_P(σ, Y₀) ≥ S₂ / S₁`. -/
theorem exists_primeLogApprox_ge_div {N : ℕ} {σ : ℝ} {Y₀ Y : ℕ} {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hN : 0 < monicIrreducibleCount F N) :
    ∃ P ∈ monicIrreduciblesFinset F N,
      critS2 F N σ Y₀ Y b / critS1 F N Y b ≤ primeLogApprox F σ Y₀ P := by
  have hne : (monicIrreduciblesFinset F N).Nonempty :=
    Finset.card_pos.mp (by rwa [card_monicIrreduciblesFinset])
  by_contra hall; push Not at hall
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun P hP ↦
    mul_lt_mul_of_pos_right (hall P hP) (sq_pos_of_pos (critResonator_pos (Y := Y) hb0 hb1 P))
  rw [← Finset.mul_sum, show (∑ P ∈ monicIrreduciblesFinset F N,
      critResonator F Y b P ^ 2) = critS1 F N Y b from rfl,
    div_mul_cancel₀ _ (critS1_pos hb0 hb1 hN).ne'] at hlt
  exact lt_irrefl _ hlt

end ResonatorAndEuler

/-! ### 3. Smooth Exponent Tuples and Algebraic Properties -/

private abbrev ExpTuple (F : Type*) [Field F] [Finite F] (Y : ℕ) :=
  ↑(monicIrreduciblesLeFinset F Y) → ℕ
private abbrev ExpPair (F : Type*) [Field F] [Finite F] (Y : ℕ) := ExpTuple F Y × ExpTuple F Y

/-- The $Y$-smooth monic polynomial `∏_{Q ∈ I} Q ^ (e Q)` attached to exponent tuple `e`. -/
@[expose] noncomputable def smoothPoly (F : Type*) [Field F] [Finite F] (Y : ℕ)
    (e : ↑(monicIrreduciblesLeFinset F Y) → ℕ) : F[X] :=
  ∏ Q : ↑(monicIrreduciblesLeFinset F Y), Q.1 ^ (e Q)

/-- The completely multiplicative resonator weight `r(M_e) = ∏_{Q ∈ I} b ^ (e Q)`. -/
@[expose] noncomputable def critWeightExp (F : Type*) [Field F] [Finite F] (Y : ℕ) (b : ℝ)
    (e : ↑(monicIrreduciblesLeFinset F Y) → ℕ) : ℝ :=
  ∏ Q : ↑(monicIrreduciblesLeFinset F Y), b ^ (e Q)

section SmoothAndMain
variable {F : Type*} [Field F] [Finite F]

/-- Every smooth polynomial `smoothPoly F Y e` is monic. -/
theorem smoothPoly_monic {Y : ℕ} (e : ↑(monicIrreduciblesLeFinset F Y) → ℕ) :
    (smoothPoly F Y e).Monic :=
  monic_prod_of_monic _ _ fun Q _ ↦ ((mem_monicIrreduciblesLeFinset Y).mp Q.2).1.pow (e Q)

/-- Degree formula: `deg(smoothPoly F Y e) = ∑ Q, e Q * deg Q`. -/
theorem smoothPoly_natDegree {Y : ℕ} (e : ↑(monicIrreduciblesLeFinset F Y) → ℕ) :
    (smoothPoly F Y e).natDegree =
      ∑ Q : ↑(monicIrreduciblesLeFinset F Y), e Q * Q.1.natDegree := by
  unfold smoothPoly
  rw [natDegree_prod_of_monic _ _ fun Q _ ↦ ((mem_monicIrreduciblesLeFinset Y).mp Q.2).1.pow _]
  exact Finset.sum_congr rfl fun Q _ ↦ ((mem_monicIrreduciblesLeFinset Y).mp Q.2).1.natDegree_pow _

/-- Multiplicativity: `smoothPoly F Y (e₁ + e₂) = smoothPoly F Y e₁ * smoothPoly F Y e₂`. -/
theorem smoothPoly_add {Y : ℕ} (e₁ e₂ : ↑(monicIrreduciblesLeFinset F Y) → ℕ) :
    smoothPoly F Y (e₁ + e₂) = smoothPoly F Y e₁ * smoothPoly F Y e₂ := by
  unfold smoothPoly; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun Q _ ↦ pow_add Q.1 (e₁ Q) (e₂ Q)

/-- Nonnegativity of `critWeightExp` for `0 ≤ b`. -/
theorem critWeightExp_nonneg {Y : ℕ} {b : ℝ} (hb0 : 0 ≤ b)
    (e : ↑(monicIrreduciblesLeFinset F Y) → ℕ) : 0 ≤ critWeightExp F Y b e :=
  Finset.prod_nonneg fun Q _ ↦ pow_nonneg hb0 (e Q)

/-- Multiplicativity of `critWeightExp` under pointwise addition of exponent tuples. -/
theorem critWeightExp_add {Y : ℕ} (b : ℝ) (e₁ e₂ : ↑(monicIrreduciblesLeFinset F Y) → ℕ) :
    critWeightExp F Y b (e₁ + e₂) = critWeightExp F Y b e₁ * critWeightExp F Y b e₂ := by
  unfold critWeightExp; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun Q _ ↦ pow_add b (e₁ Q) (e₂ Q)

private lemma smoothPoly_single {Y : ℕ} [DecidableEq ↑(monicIrreduciblesLeFinset F Y)]
    (Q₀ : ↑(monicIrreduciblesLeFinset F Y)) : smoothPoly F Y (Pi.single Q₀ 1) = Q₀.1 := by
  unfold smoothPoly; rw [Finset.prod_eq_single Q₀ (fun Q _ hQ ↦ by simp [Pi.single_eq_of_ne hQ])
    (fun h ↦ absurd (Finset.mem_univ Q₀) h)]; simp

private lemma critWeightExp_single {Y : ℕ} {b : ℝ} [DecidableEq ↑(monicIrreduciblesLeFinset F Y)]
    (Q₀ : ↑(monicIrreduciblesLeFinset F Y)) : critWeightExp F Y b (Pi.single Q₀ 1) = b := by
  unfold critWeightExp; rw [Finset.prod_eq_single Q₀ (fun Q _ hQ ↦ by simp [Pi.single_eq_of_ne hQ])
    (fun h ↦ absurd (Finset.mem_univ Q₀) h)]; simp

/-- Complete multiplicativity of `quadChar` on `smoothPoly`. -/
theorem quadChar_smoothPoly (h2 : (2 : F) ≠ 0) {P : F[X]} (hP : P.Monic) {Y : ℕ}
    (e : ↑(monicIrreduciblesLeFinset F Y) → ℕ) :
    quadChar P (smoothPoly F Y e) =
      ∏ Q : ↑(monicIrreduciblesLeFinset F Y), quadChar P Q.1 ^ (e Q) := by
  classical
  suffices ∀ s : Finset ↑(monicIrreduciblesLeFinset F Y),
      quadChar P (∏ Q ∈ s, Q.1 ^ (e Q)) = ∏ Q ∈ s, quadChar P Q.1 ^ (e Q) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [quadChar_one_right h2 hP]
  | insert Q s hQs ih =>
    rw [Finset.prod_insert hQs, Finset.prod_insert hQs, quadChar_mul_right h2 hP,
      quadChar_pow_right h2 hP, ih]

private lemma count_normalizedFactors_prod_smooth {Y : ℕ} (e : ExpTuple F Y)
    (s : Finset ↑(monicIrreduciblesLeFinset F Y)) (Q₀ : ↑(monicIrreduciblesLeFinset F Y))
    [DecidableEq F] :
    (UniqueFactorizationMonoid.normalizedFactors (∏ Q ∈ s, Q.1 ^ (e Q))).count Q₀.1 =
      if Q₀ ∈ s then e Q₀ else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    obtain ⟨hQm, hQi, _⟩ := (mem_monicIrreduciblesLeFinset Y).mp Q.2
    have hs_mon : (∏ R ∈ s, R.1 ^ (e R)).Monic :=
      monic_prod_of_monic _ _ fun R _ ↦ ((mem_monicIrreduciblesLeFinset Y).mp R.2).1.pow _
    rw [Finset.prod_insert hQs,
      UniqueFactorizationMonoid.normalizedFactors_mul (hQm.pow _).ne_zero hs_mon.ne_zero,
      Multiset.count_add, Irreducible.normalizedFactors_pow hQi,
      (normalize_eq_self_iff_monic hQm.ne_zero).mpr hQm, Multiset.count_replicate, ih]
    by_cases hEQ : Q = Q₀
    · subst hEQ; simp [hQs]
    · simp [show Q.1 ≠ Q₀.1 from fun h ↦ hEQ (Subtype.ext h), Ne.symm hEQ]

/-- Square criterion for `smoothPoly`: `IsSquare (smoothPoly F Y e) ↔ ∀ Q, Even (e Q)`. -/
theorem isSquare_smoothPoly_iff {Y : ℕ} (e : ↑(monicIrreduciblesLeFinset F Y) → ℕ) :
    IsSquare (smoothPoly F Y e) ↔ ∀ Q : ↑(monicIrreduciblesLeFinset F Y), Even (e Q) := by
  classical
  constructor
  · rintro ⟨r, hr⟩ Q
    have hr0 : r ≠ 0 := fun h0 ↦ (smoothPoly_monic e).ne_zero (by rw [hr, h0, mul_zero])
    have hcnt := count_normalizedFactors_prod_smooth e Finset.univ Q
    simp only [Finset.mem_univ, ↓reduceIte] at hcnt
    change (UniqueFactorizationMonoid.normalizedFactors (smoothPoly F Y e)).count Q.1 = e Q at hcnt
    rw [hr, UniqueFactorizationMonoid.normalizedFactors_mul hr0 hr0, Multiset.count_add] at hcnt
    exact ⟨(UniqueFactorizationMonoid.normalizedFactors r).count Q.1, hcnt.symm⟩
  · intro heven
    refine ⟨∏ Q : ↑(monicIrreduciblesLeFinset F Y), Q.1 ^ (e Q / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun Q _ ↦ by
      obtain ⟨k, hk⟩ := heven Q; rw [← pow_add]; congr 1; omega

private lemma not_dvd_smoothPoly_of_natDegree_gt {Y : ℕ} {P : F[X]} (hPi : Irreducible P)
    (hdeg : Y < P.natDegree) (e : ExpTuple F Y) : ¬ P ∣ smoothPoly F Y e := by
  classical
  suffices ∀ s : Finset ↑(monicIrreduciblesLeFinset F Y), ¬ P ∣ ∏ Q ∈ s, Q.1 ^ (e Q) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using fun h ↦ hPi.not_isUnit (isUnit_of_dvd_one h)
  | insert Q s hQs ih =>
    rw [Finset.prod_insert hQs]; intro hdvd
    rcases hPi.prime.dvd_or_dvd hdvd with hQ | hs
    · have hQmem := (mem_monicIrreduciblesLeFinset Y).mp Q.2
      have := natDegree_le_of_dvd (hPi.prime.dvd_of_dvd_pow hQ) hQmem.1.ne_zero; omega
    · exact ih hs

/-! ### 4. Exact Infinite-Sum Factorizations (Euler Products) -/

private lemma summable_norm_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (h0 : ∀ i, 0 ≤ f i) : Summable fun i ↦ ‖f i‖ := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 _)] using hf

private lemma hasSum_mul_of_norm {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable fun i ↦ ‖f i‖) (hgn : Summable fun j ↦ ‖g j‖) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (a * b) ∧
      Summable (fun p : ι × κ ↦ ‖f p.1 * g p.2‖) := by
  have hnorm : Summable (fun p : ι × κ ↦ ‖f p.1 * g p.2‖) := by
    simpa only [norm_mul] using
      Summable.mul_of_nonneg hfn hgn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  exact ⟨hf.mul hg hnorm.of_norm, hnorm⟩

private lemma hasSum_mul_of_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (a * b) :=
  (hasSum_mul_of_norm hf hg (summable_norm_of_nonneg hf.summable hf0)
    (summable_norm_of_nonneg hg.summable hg0)).1

private lemma hasSum_prod_fin {β : Type*} :
    ∀ {n : ℕ} (f : Fin n → β → ℝ) (s : Fin n → ℝ),
      (∀ i, HasSum (f i) (s i)) → (∀ i, Summable fun x ↦ ‖f i x‖) →
      HasSum (fun e : Fin n → β ↦ ∏ i : Fin n, f i (e i)) (∏ i : Fin n, s i) ∧
        Summable (fun e : Fin n → β ↦ ‖∏ i : Fin n, f i (e i)‖) := by
  intro n; induction n with
  | zero =>
    intro f s _ _; simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨by simp, (hasSum_fintype (fun _ : Fin 0 → β ↦ (1 : ℝ))).summable⟩
  | succ n ih =>
    intro f s hf hnorm
    obtain ⟨hih_s, hih_n⟩ := ih (f ∘ Fin.succ) (s ∘ Fin.succ) (fun i ↦ hf _) (fun i ↦ hnorm _)
    obtain ⟨hmul_s, hmul_n⟩ := hasSum_mul_of_norm (hf 0) hih_s (hnorm 0) hih_n
    let eqv : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv (fun _ ↦ β)
    have hcomp : ∀ p : β × (Fin n → β),
        (∏ i : Fin (n + 1), f i (eqv p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      fun ⟨_, _⟩ ↦ Fin.prod_univ_succ _
    rw [Fin.prod_univ_succ]
    refine ⟨(eqv.hasSum_iff).mp ?_, (eqv.summable_iff).mp ?_⟩
    · exact hmul_s.congr_fun hcomp
    · simpa only [Function.comp_def, hcomp] using hmul_n

private lemma hasSum_prod_pi {α β : Type*} [Fintype α] (f : α → β → ℝ) (s : α → ℝ)
    (hf : ∀ a, HasSum (f a) (s a)) (hnorm : ∀ a, Summable fun x ↦ ‖f a x‖) :
    HasSum (fun e : α → β ↦ ∏ a : α, f a (e a)) (∏ a : α, s a) := by
  let eFin := Fintype.equivFin α
  have hsum := (hasSum_prod_fin (f ∘ eFin.symm) (s ∘ eFin.symm)
    (fun i ↦ hf _) (fun i ↦ hnorm _)).1
  let eqv := Equiv.arrowCongr eFin.symm (Equiv.refl β)
  rw [← Fintype.prod_equiv eFin.symm _ _ fun _ ↦ rfl]
  exact (eqv.hasSum_iff).mp (hsum.congr_fun fun g ↦
    (Fintype.prod_equiv eFin.symm _ _ fun i ↦ by simp [eqv]).symm)

private lemma hasSum_even_add_pow {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun mn : ℕ × ℕ ↦ if Even (mn.1 + mn.2) then b ^ (mn.1 + mn.2) else 0)
      ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) := by
  have hb2 : b ^ 2 < 1 := by nlinarith
  have he : HasSum (fun m : ℕ ↦ if Even m then b ^ m else 0) (1 - b ^ 2)⁻¹ := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp at h; omega
    refine (hinj.hasSum_iff fun m hm ↦ by
      simp [show ¬ Even m from fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp; omega⟩]).mp
      ((hasSum_geometric_of_lt_one (sq_nonneg b) hb2).congr_fun fun k ↦ by simp [pow_mul])
  have ho : HasSum (fun m : ℕ ↦ if Odd m then b ^ m else 0) (b * (1 - b ^ 2)⁻¹) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp at h; omega
    refine (hinj.hasSum_iff fun m hm ↦ by
      simp [show ¬ Odd m from fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp; omega⟩]).mp
      (((hasSum_geometric_of_lt_one (sq_nonneg b) hb2).mul_left b).congr_fun fun k ↦ by
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩; simp [hodd, pow_succ', pow_mul])
  have hnn : ∀ {p : ℕ → Prop} [DecidablePred p] (m : ℕ), 0 ≤ if p m then b ^ m else 0 := fun _ ↦ by
    split_ifs <;> positivity
  rw [show (1 + b ^ 2) / (1 - b ^ 2) ^ 2 = (1 - b ^ 2)⁻¹ * (1 - b ^ 2)⁻¹ +
      (b * (1 - b ^ 2)⁻¹) * (b * (1 - b ^ 2)⁻¹) by field_simp [(by nlinarith : 1 - b ^ 2 ≠ 0)]]
  refine ((hasSum_mul_of_nonneg he he hnn hnn).add (hasSum_mul_of_nonneg ho ho hnn hnn)).congr_fun
    fun ⟨m, n⟩ ↦ ?_
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · simp [hm, hn, hm.add hn, Nat.not_odd_iff_even.mpr hm, pow_add]
  · simp [hm, hn, Nat.not_even_iff_odd.mpr (hm.add_odd hn), Nat.not_odd_iff_even.mpr hm,
      Nat.not_even_iff_odd.mpr hn]
  · simp [hm, hn, Nat.not_even_iff_odd.mpr (hm.add_even hn), Nat.not_even_iff_odd.mpr hm,
      Nat.not_odd_iff_even.mpr hn]
  · simp [hm, hn, hm.add_odd hn, Nat.not_even_iff_odd.mpr hm, pow_add]

/-- **Resonator Euler-Product Identity (Eq. (6.3))**: `∑_e r(M_e) χ_P(M_e) = R_P`. -/
theorem hasSum_critResonator (h2 : (2 : F) ≠ 0) {P : F[X]} (hP : P.Monic)
    (Y : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun e : ↑(monicIrreduciblesLeFinset F Y) → ℕ ↦
        critWeightExp F Y b e * (quadChar P (smoothPoly F Y e) : ℝ))
      (critResonator F Y b P) := by
  have habs : ∀ Q : ↑(monicIrreduciblesLeFinset F Y), |b * (quadChar P Q.1 : ℝ)| < 1 := fun Q ↦ by
    rw [abs_mul, abs_of_nonneg hb0]
    have : |(quadChar P Q.1 : ℝ)| ≤ 1 := by exact_mod_cast quadChar_abs_le_one P Q.1
    nlinarith
  have hprod := hasSum_prod_pi _ _ (fun Q ↦ hasSum_geometric_of_abs_lt_one (habs Q)) fun Q ↦ by
    simpa only [Real.norm_eq_abs, abs_pow] using
      summable_geometric_of_lt_one (abs_nonneg _) (habs Q)
  rw [show (∏ Q : ↑(monicIrreduciblesLeFinset F Y), (1 - b * (quadChar P Q.1 : ℝ))⁻¹) =
      critResonator F Y b P by
    unfold critResonator; rw [Finset.univ_eq_attach,
      Finset.prod_attach _ (fun Q ↦ (1 - b * (quadChar P Q : ℝ))⁻¹)]] at hprod
  refine hprod.congr_fun fun e ↦ ?_
  rw [quadChar_smoothPoly h2 hP e, Int.cast_prod, critWeightExp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun Q _ ↦ by rw [mul_pow, Int.cast_pow]

/-- **Total Weight Sum**: `∑_e r(M_e) = (1 - b)⁻¹ ^ Π_q(Y)`. -/
theorem hasSum_critWeightExp (Y : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun e : ↑(monicIrreduciblesLeFinset F Y) → ℕ ↦ critWeightExp F Y b e)
      ((1 - b)⁻¹ ^ monicIrreducibleCountLe F Y) := by
  have h1d : ∀ _Q : ↑(monicIrreduciblesLeFinset F Y), HasSum (fun n : ℕ ↦ b ^ n) (1 - b)⁻¹ :=
    fun _ ↦ hasSum_geometric_of_lt_one hb0 hb1
  simpa [critWeightExp, Finset.prod_const, Fintype.card_coe, monicIrreducibleCountLe_def] using
    hasSum_prod_pi _ _ h1d fun Q ↦ summable_norm_of_nonneg (h1d Q).summable (pow_nonneg hb0)

/-- **Degree-Weighted Resonator Sum**:
`∑_e deg(M_e) r(M_e) = (b / (1 - b)) * (∑_{deg Q ≤ Y} deg Q) * (1 - b)⁻¹ ^ Π_q(Y)`. -/
theorem hasSum_natDegree_mul_critWeightExp (Y : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum
      (fun e : ↑(monicIrreduciblesLeFinset F Y) → ℕ ↦
        ((smoothPoly F Y e).natDegree : ℝ) * critWeightExp F Y b e)
      ((b / (1 - b)) * (∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
        (1 - b)⁻¹ ^ monicIrreducibleCountLe F Y) := by
  classical
  have h1mb : 0 < 1 - b := by linarith
  have hnb : ‖b‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hb0]; exact hb1
  have hcoord : ∀ Q₀ : ↑(monicIrreduciblesLeFinset F Y),
      HasSum (fun e : ExpTuple F Y ↦ (e Q₀ : ℝ) * critWeightExp F Y b e)
        ((b / (1 - b)) * (1 - b)⁻¹ ^ monicIrreducibleCountLe F Y) := fun Q₀ ↦ by
    let f : ↑(monicIrreduciblesLeFinset F Y) → ℕ → ℝ :=
      fun Q n ↦ if Q = Q₀ then (n : ℝ) * b ^ n else b ^ n
    let s : ↑(monicIrreduciblesLeFinset F Y) → ℝ :=
      fun Q ↦ if Q = Q₀ then b / (1 - b) ^ 2 else (1 - b)⁻¹
    have hf : ∀ Q, HasSum (f Q) (s Q) := fun Q ↦ by
      dsimp only [f, s]; split_ifs
      · exact hasSum_coe_mul_geometric_of_norm_lt_one hnb
      · exact hasSum_geometric_of_lt_one hb0 hb1
    have hprod := hasSum_prod_pi f s hf fun Q ↦
      summable_norm_of_nonneg (hf Q).summable fun n ↦ by dsimp only [f]; split_ifs <;> positivity
    rw [show (∏ Q : ↑(monicIrreduciblesLeFinset F Y), s Q) =
        (b / (1 - b)) * (1 - b)⁻¹ ^ monicIrreducibleCountLe F Y by
      rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ Q₀),
        Finset.prod_congr rfl (fun Q hQ ↦ show s Q = (1 - b)⁻¹ by
          simp [s, (Finset.mem_erase.mp hQ).1]),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ Q₀), Finset.card_univ,
        Fintype.card_coe, monicIrreducibleCountLe_def]
      simp only [s, ↓reduceIte]
      rw [show (1 - b)⁻¹ ^ (monicIrreduciblesLeFinset F Y).card =
          (1 - b)⁻¹ * (1 - b)⁻¹ ^ ((monicIrreduciblesLeFinset F Y).card - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr ⟨Q₀.1, Q₀.2⟩), pow_succ']]
      field_simp [h1mb.ne']] at hprod
    refine hprod.congr_fun fun e ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun Q ↦ f Q (e Q)) (Finset.mem_univ Q₀)]
    unfold critWeightExp
    rw [← Finset.mul_prod_erase Finset.univ (fun Q ↦ b ^ (e Q)) (Finset.mem_univ Q₀),
      Finset.prod_congr rfl (fun Q hQ ↦ show f Q (e Q) = b ^ (e Q) by
        simp [f, (Finset.mem_erase.mp hQ).1])]
    simp only [f, ↓reduceIte, mul_assoc]
  have hsum := hasSum_sum (s := (Finset.univ : Finset ↑(monicIrreduciblesLeFinset F Y)))
    fun Q _ ↦ (hcoord Q).mul_left (Q.1.natDegree : ℝ)
  rw [show (∑ Q : ↑(monicIrreduciblesLeFinset F Y),
      (Q.1.natDegree : ℝ) * ((b / (1 - b)) * (1 - b)⁻¹ ^ monicIrreducibleCountLe F Y)) =
      (b / (1 - b)) * (∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
        (1 - b)⁻¹ ^ monicIrreducibleCountLe F Y by
    rw [← Finset.sum_mul, Finset.univ_eq_attach,
      Finset.sum_attach (monicIrreduciblesLeFinset F Y) (fun Q ↦ (Q.natDegree : ℝ))]; ring] at hsum
  refine hsum.congr_fun fun e ↦ ?_
  rw [smoothPoly_natDegree e, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun Q _ ↦ by rw [Nat.cast_mul]; ring

/-- **Diagonal Square Sum (Eq. (6.9))**:
`∑_{M, N : M N = □} r(M) r(N) = ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ Π_q(Y)`. -/
theorem hasSum_critWeightExp_sq_diag [DecidablePred (IsSquare : F[X] → Prop)]
    (Y : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum
      (fun p : (↑(monicIrreduciblesLeFinset F Y) → ℕ) × (↑(monicIrreduciblesLeFinset F Y) → ℕ) ↦
        if IsSquare (smoothPoly F Y p.1 * smoothPoly F Y p.2) then
          critWeightExp F Y b p.1 * critWeightExp F Y b p.2
        else 0)
      (((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y) := by
  let I := monicIrreduciblesLeFinset F Y
  have h1d : ∀ _Q : ↑I,
      HasSum (fun mn : ℕ × ℕ ↦ if Even (mn.1 + mn.2) then b ^ (mn.1 + mn.2) else 0)
        ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) := fun _ ↦ hasSum_even_add_pow hb0 hb1
  have hprod := hasSum_prod_pi _ _ h1d fun Q ↦ summable_norm_of_nonneg (h1d Q).summable
    fun mn ↦ by split_ifs <;> [exact pow_nonneg hb0 _; exact le_rfl]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← monicIrreducibleCountLe_def] at hprod
  refine ((Equiv.arrowProdEquivProdArrow (↑I) (fun _ ↦ ℕ) (fun _ ↦ ℕ)).hasSum_iff).mp
    (hprod.congr_fun fun g ↦ ?_)
  symm
  change (∏ Q : ↑I, if Even ((g Q).1 + (g Q).2) then b ^ ((g Q).1 + (g Q).2) else 0) =
    if IsSquare (smoothPoly F Y (fun Q ↦ (g Q).1) * smoothPoly F Y (fun Q ↦ (g Q).2)) then
      critWeightExp F Y b (fun Q ↦ (g Q).1) * critWeightExp F Y b (fun Q ↦ (g Q).2)
    else 0
  simp only [← smoothPoly_add, isSquare_smoothPoly_iff, ← critWeightExp_add, Pi.add_apply]
  split_ifs with hall
  · unfold critWeightExp
    exact Finset.prod_congr rfl fun Q _ ↦ by simp only [hall Q, ↓reduceIte, Pi.add_apply]
  · push Not at hall; obtain ⟨Q₀, hQ₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ Q₀) (by simp [Nat.not_even_iff_odd.mpr hQ₀])

/-! ### 5. Degree-Sum Bounds and Exact `S₁(σ)` / `S₂(σ)` Estimates (Eqs. (6.7)–(6.8)) -/

private lemma sum_Icc_pow_le_div_mul {r : ℝ} (hr : 1 < r) (Y : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, r ^ d ≤ r / (r - 1) * r ^ Y := by
  have hr1 : 0 < r - 1 := by linarith
  have hid : ∑ d ∈ Finset.Icc 1 Y, r ^ d = (r ^ (Y + 1) - r) / (r - 1) := by
    induction Y with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]; field_simp [hr1.ne']; ring
  rw [hid, show r / (r - 1) * r ^ Y = r ^ (Y + 1) / (r - 1) by rw [pow_succ']; ring]
  exact div_le_div_of_nonneg_right (by linarith) hr1.le

/-- Weighted degree-sum bound for `σ < 1`:
`∑_{deg Q ≤ Y} deg Q / |Q|^σ ≤ ζ_q(2 - σ) * q^{Y (1 - σ)}`. -/
theorem sum_monicIrreduciblesLeFinset_natDegree_div_polyNorm_rpow_le
    {σ : ℝ} (hσ : σ < 1) (Y : ℕ) :
    ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ ≤
      polyZeta F (2 - σ) * (Nat.card F : ℝ) ^ ((Y : ℝ) * (1 - σ)) := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  set r : ℝ := (Nat.card F : ℝ) ^ (1 - σ)
  have hzeta : r / (r - 1) = polyZeta F (2 - σ) := by
    have hr1 : 1 < r := Real.one_lt_rpow hq1 (by linarith)
    rw [polyZeta_def, show 1 - (2 - σ) = -(1 - σ) by ring, Real.rpow_neg hq0.le]
    change r / (r - 1) = (1 - r⁻¹)⁻¹; field_simp [(by linarith : r ≠ 0), (by linarith : r - 1 ≠ 0)]
  rw [sum_monicIrreduciblesLeFinset]
  calc ∑ d ∈ Finset.Icc 1 Y,
        ∑ Q ∈ monicIrreduciblesFinset F d, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ
      ≤ ∑ d ∈ Finset.Icc 1 Y, r ^ d := Finset.sum_le_sum fun d hd ↦ by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [Finset.sum_congr rfl (fun Q hQ ↦ show (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ =
              (d : ℝ) / ((Nat.card F : ℝ) ^ d) ^ σ by
            obtain ⟨hQm, _, hdeg⟩ := mem_monicIrreduciblesFinset.mp hQ
            rw [hdeg, hQm.polyNorm, hdeg, Nat.cast_pow]),
          Finset.sum_const, card_monicIrreduciblesFinset, nsmul_eq_mul,
          show (monicIrreducibleCount F d : ℝ) * ((d : ℝ) / ((Nat.card F : ℝ) ^ d) ^ σ) =
            ((d * monicIrreducibleCount F d : ℕ) : ℝ) / ((Nat.card F : ℝ) ^ d) ^ σ by
              rw [Nat.cast_mul]; ring]
        calc ((d * monicIrreducibleCount F d : ℕ) : ℝ) / ((Nat.card F : ℝ) ^ d) ^ σ
            ≤ (Nat.card F : ℝ) ^ d / ((Nat.card F : ℝ) ^ d) ^ σ := div_le_div_of_nonneg_right
                (by exact_mod_cast mul_monicIrreducibleCount_le_natCard_pow F (by omega))
                (Real.rpow_nonneg (pow_nonneg hq0.le d) σ)
          _ = r ^ d := by
              rw [← Real.rpow_natCast (Nat.card F : ℝ) d, ← Real.rpow_mul hq0.le,
                ← Real.rpow_sub hq0, ← Real.rpow_natCast r d, ← Real.rpow_mul hq0.le]; congr 1; ring
    _ ≤ r / (r - 1) * r ^ Y := sum_Icc_pow_le_div_mul (Real.one_lt_rpow hq1 (by linarith)) Y
    _ = polyZeta F (2 - σ) * (Nat.card F : ℝ) ^ ((Y : ℝ) * (1 - σ)) := by
        rw [hzeta, ← Real.rpow_natCast r Y, ← Real.rpow_mul hq0.le]; congr 2; ring

/-- Degree-sum bound over primes of degree at most `Y`: `∑_{deg Q ≤ Y} deg Q ≤ q/(q-1) * q^Y`. -/
theorem sum_monicIrreduciblesLeFinset_natDegree_le (Y : ℕ) :
    ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ) ≤
      (Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1) * (Nat.card F : ℝ) ^ Y := by
  simpa [Real.rpow_zero, div_one, sub_zero, mul_one, Real.rpow_natCast, polyZeta_two] using
    sum_monicIrreduciblesLeFinset_natDegree_div_polyNorm_rpow_le (F := F) one_pos Y

private lemma hasSum_critResonator_sq (h2 : (2 : F) ≠ 0) {P : F[X]} (hP : P.Monic)
    (Y : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun p : ExpPair F Y ↦ critWeightExp F Y b p.1 * critWeightExp F Y b p.2 *
        (quadChar P (smoothPoly F Y p.1 * smoothPoly F Y p.2) : ℝ))
      (critResonator F Y b P ^ 2) := by
  have h1 := hasSum_critResonator h2 hP Y hb0 hb1
  have hnorm : Summable (fun e : ExpTuple F Y ↦
      ‖critWeightExp F Y b e * (quadChar P (smoothPoly F Y e) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun e ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (critWeightExp_nonneg hb0 e)]
      exact mul_le_of_le_one_right (critWeightExp_nonneg hb0 e)
        (by exact_mod_cast quadChar_abs_le_one P (smoothPoly F Y e)))
      (hasSum_critWeightExp (F := F) Y hb0 hb1).summable
  simpa only [← sq] using (hasSum_mul_of_norm h1 h1 hnorm hnorm).1.congr_fun fun p ↦ by
    rw [quadChar_mul_right h2 hP, Int.cast_mul]; ring

private lemma hasSum_pair_natDegree_weight (Y : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun p : ExpPair F Y ↦
        (((smoothPoly F Y p.1).natDegree : ℝ) + ((smoothPoly F Y p.2).natDegree : ℝ)) *
          (critWeightExp F Y b p.1 * critWeightExp F Y b p.2))
      ((2 * (b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
        ((1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y))) := by
  have hw := hasSum_critWeightExp (F := F) Y hb0 hb1
  have hd := hasSum_natDegree_mul_critWeightExp (F := F) Y hb0 hb1
  have hdn : ∀ e, 0 ≤ ((smoothPoly F Y e).natDegree : ℝ) * critWeightExp F Y b e := fun e ↦
    mul_nonneg (Nat.cast_nonneg _) (critWeightExp_nonneg hb0 e)
  convert (hasSum_mul_of_nonneg hd hw hdn (critWeightExp_nonneg hb0)).add
    (hasSum_mul_of_nonneg hw hd (critWeightExp_nonneg hb0) hdn) using 1
  · ext p; ring
  · rw [two_mul (monicIrreducibleCountLe F Y), pow_add]; ring

private lemma abs_sum_quadChar_mul_critResonator_sq_sub_diag_le (h2 : (2 : F) ≠ 0)
    {N Y : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hYN : Y < N)
    {M : F[X]} (hMm : M.Monic) (hMndvd : ∀ P ∈ monicIrreduciblesFinset F N, ¬ P ∣ M)
    [DecidablePred (IsSquare : F[X] → Prop)] :
    let fSq : ExpPair F Y → ℝ := fun p ↦
      if IsSquare (smoothPoly F Y p.1 * smoothPoly F Y p.2 * M) then
        (monicIrreducibleCount F N : ℝ) * (critWeightExp F Y b p.1 * critWeightExp F Y b p.2)
      else 0
    Summable fSq ∧
      |(∑ P ∈ monicIrreduciblesFinset F N, (quadChar P M : ℝ) * critResonator F Y b P ^ 2) -
          ∑' p, fSq p| ≤
        (2 * (Nat.card F : ℝ) ^ ((N : ℝ) / 2) / N) *
          ((1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)) *
          (2 * (b / (1 - b)) * (∑ R ∈ monicIrreduciblesLeFinset F Y, (R.natDegree : ℝ)) +
            (M.natDegree : ℝ)) := by
  classical
  intro fSq; have hN1 : 1 ≤ N := by omega
  set C : ℝ := 2 * (Nat.card F : ℝ) ^ ((N : ℝ) / 2) / N; have hC_nn : 0 ≤ C := by positivity
  have hw := hasSum_critWeightExp (F := F) Y hb0 hb1
  have hw2_nn : ∀ p : ExpPair F Y, 0 ≤ critWeightExp F Y b p.1 * critWeightExp F Y b p.2 :=
    fun p ↦ mul_nonneg (critWeightExp_nonneg hb0 p.1) (critWeightExp_nonneg hb0 p.2)
  have hmul_nn : ∀ p : ExpPair F Y,
      0 ≤ (monicIrreducibleCount F N : ℝ) * (critWeightExp F Y b p.1 * critWeightExp F Y b p.2) :=
    fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hw2_nn p)
  have hw2 : HasSum (fun p : ExpPair F Y ↦ critWeightExp F Y b p.1 * critWeightExp F Y b p.2)
      ((1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)) := by
    convert hasSum_mul_of_nonneg hw hw (critWeightExp_nonneg hb0) (critWeightExp_nonneg hb0) using 1
    rw [two_mul, pow_add]
  have hfSq_sum : Summable fSq := Summable.of_nonneg_of_le
    (fun p ↦ by dsimp only [fSq]; split_ifs <;> [exact hmul_nn p; exact le_rfl])
    (fun p ↦ by dsimp only [fSq]; split_ifs <;> [exact le_rfl; exact hmul_nn p])
    (hw2.summable.mul_left (monicIrreducibleCount F N : ℝ))
  have hTot : HasSum (fun p : ExpPair F Y ↦ critWeightExp F Y b p.1 * critWeightExp F Y b p.2 *
        ∑ P ∈ monicIrreduciblesFinset F N,
          (quadChar P (smoothPoly F Y p.1 * smoothPoly F Y p.2 * M) : ℝ))
      (∑ P ∈ monicIrreduciblesFinset F N, (quadChar P M : ℝ) * critResonator F Y b P ^ 2) := by
    refine (hasSum_sum fun P (hP : P ∈ monicIrreduciblesFinset F N) ↦
      (hasSum_critResonator_sq h2 (mem_monicIrreduciblesFinset.mp hP).1 Y hb0 hb1).mul_left
        (quadChar P M : ℝ)).congr_fun fun p ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun P hP ↦ by
      rw [quadChar_mul_right h2 (mem_monicIrreduciblesFinset.mp hP).1, Int.cast_mul]; ring
  have hMaj := ((hasSum_pair_natDegree_weight (F := F) Y hb0 hb1).add
    (hw2.mul_left (M.natDegree : ℝ))).mul_left C
  have hpt : ∀ p : ExpPair F Y,
      ‖critWeightExp F Y b p.1 * critWeightExp F Y b p.2 *
          (∑ P ∈ monicIrreduciblesFinset F N,
            (quadChar P (smoothPoly F Y p.1 * smoothPoly F Y p.2 * M) : ℝ)) - fSq p‖ ≤
      C * ((((smoothPoly F Y p.1).natDegree : ℝ) + ((smoothPoly F Y p.2).natDegree : ℝ)) *
          (critWeightExp F Y b p.1 * critWeightExp F Y b p.2) +
        (M.natDegree : ℝ) * (critWeightExp F Y b p.1 * critWeightExp F Y b p.2)) := fun p ↦ by
    dsimp only [fSq]
    by_cases hsq : IsSquare (smoothPoly F Y p.1 * smoothPoly F Y p.2 * M)
    · have hsum_card : ∑ P ∈ monicIrreduciblesFinset F N,
          (quadChar P (smoothPoly F Y p.1 * smoothPoly F Y p.2 * M) : ℝ) =
          (monicIrreducibleCount F N : ℝ) := by
        obtain ⟨B, hB⟩ := hsq
        rw [Finset.sum_congr rfl (fun P hP ↦ show
              (quadChar P (smoothPoly F Y p.1 * smoothPoly F Y p.2 * M) : ℝ) = 1 by
            obtain ⟨hPm, hPi, hPdeg⟩ := mem_monicIrreduciblesFinset.mp hP
            have hndB : ¬ P ∣ B := fun hPB ↦ by
              rcases hPi.prime.dvd_or_dvd (hB ▸ dvd_mul_of_dvd_left hPB B) with h1 | h2'
              · rw [← smoothPoly_add] at h1
                exact not_dvd_smoothPoly_of_natDegree_gt hPi (hPdeg ▸ hYN) (p.1 + p.2) h1
              · exact hMndvd P hP h2'
            rw [hB, ← sq, quadChar_prime_sq_right h2 hPm hPi B]; simp [hndB]),
          Finset.sum_const, card_monicIrreduciblesFinset, nsmul_eq_mul, mul_one]
      simp only [hsq, ↓reduceIte, hsum_card]; rw [mul_comm, sub_self, norm_zero]
      exact mul_nonneg hC_nn (add_nonneg
        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hw2_nn p))
        (mul_nonneg (Nat.cast_nonneg _) (hw2_nn p)))
    · simp only [hsq, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw2_nn p)]
      have hweil := abs_sum_quadChar_le_of_not_isSquare h2
        (((smoothPoly_monic p.1).mul (smoothPoly_monic p.2)).mul hMm) hsq hN1
      rw [((smoothPoly_monic p.1).mul (smoothPoly_monic p.2)).natDegree_mul hMm,
        (smoothPoly_monic p.1).natDegree_mul (smoothPoly_monic p.2),
        Nat.cast_add, Nat.cast_add] at hweil
      exact (mul_le_mul_of_nonneg_left (show |∑ P ∈ monicIrreduciblesFinset F N,
          (quadChar P (smoothPoly F Y p.1 * smoothPoly F Y p.2 * M) : ℝ)| ≤
          C * (((smoothPoly F Y p.1).natDegree : ℝ) + ((smoothPoly F Y p.2).natDegree : ℝ) +
            (M.natDegree : ℝ)) by
        simpa only [C, mul_div_right_comm, mul_comm, mul_left_comm, mul_assoc] using hweil)
        (hw2_nn p)).trans_eq (by ring)
  have hDiff_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hMaj.summable
  refine ⟨hfSq_sum, ?_⟩
  rw [← (hTot.sub hfSq_sum.hasSum).tsum_eq, ← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm hDiff_norm).trans
    (hDiff_norm.tsum_le_tsum hpt hMaj.summable)).trans_eq (by rw [hMaj.tsum_eq]; ring)

/-- **Exact Non-Asymptotic Estimate for `S₁(σ)` (Eq. (6.8))**: explicit diagonal main term plus
Weil error bound with sharp constant `4`, valid for `(2 : F) ≠ 0`, `0 ≤ b < 1`, and `Y < N`. -/
theorem critS1_sub_main_abs_le (h2 : (2 : F) ≠ 0) {N Y : ℕ} {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hYN : Y < N) :
    |critS1 F N Y b -
        (monicIrreducibleCount F N : ℝ) *
          ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y| ≤
      (4 * (Nat.card F : ℝ) ^ ((N : ℝ) / 2) / N) *
        ((b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
        ((1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)) := by
  classical
  have hbound := (abs_sum_quadChar_mul_critResonator_sq_sub_diag_le h2 hb0 hb1 hYN monic_one
    fun P hP h1 ↦ (mem_monicIrreduciblesFinset.mp hP).2.1.not_isUnit (isUnit_of_dvd_one h1)).2
  rw [show (∑ P ∈ monicIrreduciblesFinset F N, (quadChar P 1 : ℝ) * critResonator F Y b P ^ 2) =
      critS1 F N Y b from Finset.sum_congr rfl fun P hP ↦ by
        rw [quadChar_one_right h2 (mem_monicIrreduciblesFinset.mp hP).1, Int.cast_one, one_mul],
    show (∑' p : ExpPair F Y,
        if IsSquare (smoothPoly F Y p.1 * smoothPoly F Y p.2 * 1) then
          (monicIrreducibleCount F N : ℝ) * (critWeightExp F Y b p.1 * critWeightExp F Y b p.2)
        else 0) = (monicIrreducibleCount F N : ℝ) *
          ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y by
      rw [← ((hasSum_critWeightExp_sq_diag (F := F) Y hb0 hb1).mul_left
        (monicIrreducibleCount F N : ℝ)).tsum_eq]
      exact tsum_congr fun p ↦ by rw [mul_one]; split_ifs <;> ring,
    natDegree_one, Nat.cast_zero, add_zero] at hbound
  exact hbound.trans_eq (by ring)

/-- **Exact Non-Asymptotic Lower Bound for `S₂(σ)` (Eq. (6.7))**: explicit diagonal main term minus
Weil error bound, valid for `(2 : F) ≠ 0`, `0 ≤ b < 1`, any `σ : ℝ`, and `Y ≤ Y₀ < N`. -/
theorem critS2_ge_main_sub_err (h2 : (2 : F) ≠ 0) {N : ℕ} {σ : ℝ} {Y₀ Y : ℕ} {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hYY₀ : Y ≤ Y₀) (hY₀N : Y₀ < N) :
    (monicIrreducibleCount F N : ℝ) *
        (b * ∑ Q ∈ monicIrreduciblesLeFinset F Y, ((polyNorm Q : ℝ) ^ σ)⁻¹) *
        ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y -
      (2 * (Nat.card F : ℝ) ^ ((N : ℝ) / 2) / N) *
        ((1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)) *
        ((2 * (b / (1 - b)) * ∑ Q ∈ monicIrreduciblesLeFinset F Y, (Q.natDegree : ℝ)) *
            (∑ Q ∈ monicIrreduciblesLeFinset F Y₀, ((polyNorm Q : ℝ) ^ σ)⁻¹) +
          ∑ Q ∈ monicIrreduciblesLeFinset F Y₀, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ) ≤
      critS2 F N σ Y₀ Y b := by
  classical
  have hYN : Y < N := lt_of_le_of_lt hYY₀ hY₀N
  set I := monicIrreduciblesLeFinset F Y; set I₀ := monicIrreduciblesLeFinset F Y₀
  set C : ℝ := 2 * (Nat.card F : ℝ) ^ ((N : ℝ) / 2) / N
  set W2 : ℝ := (1 - b)⁻¹ ^ (2 * monicIrreducibleCountLe F Y)
  set Dsum : ℝ := 2 * (b / (1 - b)) * ∑ Q ∈ I, (Q.natDegree : ℝ)
  set Diag : ℝ := ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ^ monicIrreducibleCountLe F Y
  have hsub : I ⊆ I₀ := fun Q hQ ↦
    let ⟨hQm, hQi, hdeg⟩ := (mem_monicIrreduciblesLeFinset Y).mp hQ
    (mem_monicIrreduciblesLeFinset Y₀).mpr ⟨hQm, hQi, hdeg.trans hYY₀⟩
  have hQ_ge : ∀ Q ∈ I₀,
      (if Q ∈ I then (monicIrreducibleCount F N : ℝ) * b * Diag else 0) -
        C * W2 * (Dsum + (Q.natDegree : ℝ)) ≤
      ∑ P ∈ monicIrreduciblesFinset F N, (quadChar P Q : ℝ) * critResonator F Y b P ^ 2 := by
    intro Q hQ₀; obtain ⟨hQm, -, hQdeg⟩ := (mem_monicIrreduciblesLeFinset Y₀).mp hQ₀
    obtain ⟨hfSq_sum, hbound⟩ := abs_sum_quadChar_mul_critResonator_sq_sub_diag_le h2 hb0 hb1 hYN
      hQm fun P hP hPQ ↦ by
        have := natDegree_le_of_dvd hPQ hQm.ne_zero
        have := (mem_monicIrreduciblesFinset.mp hP).2.2; omega
    let fSq : ExpPair F Y → ℝ := fun p ↦
      if IsSquare (smoothPoly F Y p.1 * smoothPoly F Y p.2 * Q) then
        (monicIrreducibleCount F N : ℝ) * (critWeightExp F Y b p.1 * critWeightExp F Y b p.2)
      else 0
    have hfSq_nn : ∀ p, 0 ≤ fSq p := fun p ↦ by
      dsimp only [fSq]; split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (critWeightExp_nonneg hb0 p.1) (critWeightExp_nonneg hb0 p.2))
      · exact le_rfl
    have hSq_ge : (if Q ∈ I then (monicIrreducibleCount F N : ℝ) * b * Diag else 0) ≤
        ∑' p, fSq p := by
      split_ifs with hQI
      · let Q' : ↑I := ⟨Q, hQI⟩
        let ι : ExpPair F Y → ExpPair F Y := fun p ↦ (p.1, p.2 + Pi.single Q' 1)
        have hι_inj : Function.Injective ι := fun _ _ heq ↦
          let ⟨h1, h2'⟩ := Prod.mk.inj heq
          Prod.ext h1 (funext fun R ↦ Nat.add_right_cancel (congrFun h2' R))
        have hDiag := (hasSum_critWeightExp_sq_diag (F := F) Y hb0 hb1).mul_left
          ((monicIrreducibleCount F N : ℝ) * b)
        rw [← hDiag.tsum_eq]
        refine hDiag.summable.tsum_le_tsum_of_inj ι hι_inj (fun p _ ↦ hfSq_nn p) (fun p ↦ ?_)
          hfSq_sum
        by_cases hsq : IsSquare (smoothPoly F Y p.1 * smoothPoly F Y p.2)
        · have hsq' : IsSquare (smoothPoly F Y (ι p).1 * smoothPoly F Y (ι p).2 * Q) := by
            obtain ⟨r, hr⟩ := hsq; refine ⟨r * Q, ?_⟩
            dsimp only [ι]; rw [smoothPoly_add, smoothPoly_single Q', ← mul_assoc, hr]; ring
          dsimp only [fSq]; simp only [hsq, hsq', ↓reduceIte]
          dsimp only [ι]; rw [critWeightExp_add, critWeightExp_single Q']; exact le_of_eq (by ring)
        · simp only [hsq, ↓reduceIte, mul_zero]; exact hfSq_nn (ι p)
      · exact tsum_nonneg hfSq_nn
    linarith [(abs_le.mp hbound).1]
  calc (monicIrreducibleCount F N : ℝ) * (b * ∑ Q ∈ I, ((polyNorm Q : ℝ) ^ σ)⁻¹) * Diag -
        C * W2 * (Dsum * (∑ Q ∈ I₀, ((polyNorm Q : ℝ) ^ σ)⁻¹) +
          ∑ Q ∈ I₀, (Q.natDegree : ℝ) / (polyNorm Q : ℝ) ^ σ)
      = ∑ Q ∈ I₀, ((polyNorm Q : ℝ) ^ σ)⁻¹ *
          ((if Q ∈ I then (monicIrreducibleCount F N : ℝ) * b * Diag else 0) -
            C * W2 * (Dsum + (Q.natDegree : ℝ))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        · simp_rw [mul_ite, mul_zero]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            ← Finset.sum_mul]; ring
        · simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun Q _ ↦ by rw [div_eq_mul_inv]; ring
    _ ≤ ∑ Q ∈ I₀, ((polyNorm Q : ℝ) ^ σ)⁻¹ *
          ∑ P ∈ monicIrreduciblesFinset F N, (quadChar P Q : ℝ) * critResonator F Y b P ^ 2 :=
        Finset.sum_le_sum fun Q hQ₀ ↦ mul_le_mul_of_nonneg_left (hQ_ge Q hQ₀)
          (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = critS2 F N σ Y₀ Y b := by
        unfold critS2 primeLogApprox; simp_rw [Finset.sum_mul, div_eq_mul_inv]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Q _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end SmoothAndMain

/-! ### 6. Concrete Non-Vacuity Witness over `ZMod 3` -/

/-- Local primality witness `Fact (Nat.Prime 3)` for the `ZMod 3` non-vacuity check. -/
local instance instCritResFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Intended-domain witness over `ZMod 3` (`N = 2`, `Y = Y₀ = 1`, `b = 1/2`, `σ = 3/4`). -/
theorem critResonator_zmod_three_witness :
    (2 : ZMod 3) ≠ 0 ∧ 0 < alphaQ (ZMod 3) (1 / 2) ∧ 0 < betaQSigma (ZMod 3) (3 / 4) (1 / 2) ∧
      0 < lambdaB (1 / 2) ∧ 0 < critS1 (ZMod 3) 2 1 (1 / 2) := by
  have hcount : 0 < monicIrreducibleCount (ZMod 3) 2 := by
    have hppt := abs_monicIrreducibleCount_sub_div_le (F := ZMod 3) (n := 2) (by omega)
    rw [Nat.card_zmod] at hppt; norm_num at hppt
    exact_mod_cast (by linarith [(abs_le.mp hppt).1] :
      (0 : ℝ) < (monicIrreducibleCount (ZMod 3) 2 : ℝ))
  exact ⟨by decide, alphaQ_pos (by norm_num), betaQSigma_pos (by norm_num) (by norm_num),
    lambdaB_pos (by norm_num) (by norm_num), critS1_pos (by norm_num) (by norm_num) hcount⟩

end Papers.arxiv_2609_18452
