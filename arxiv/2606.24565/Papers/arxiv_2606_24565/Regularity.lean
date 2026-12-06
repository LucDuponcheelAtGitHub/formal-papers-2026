module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Paicu, Dorian Popa, Mircea Dan
   Rus, "An integral formula for the inhomogeneous Jordan--von Neumann equation",
   arXiv:2606.24565, https://arxiv.org/abs/2606.24565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2606_24565.IntegralFormula
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Iterated Integral Form and Regularity Preservation (`arXiv:2606.24565`, Section 3)

Equivalence of the single-integral representation formula `jvnIntegralSolution` with the
iterated double-integral form `jvnIteratedSolution` (`Remark 3.1`), and preservation of the
$C^k$, $C^\infty$, and polynomial classes (`Corollary 3.2`).

## Main declarations

* `Papers.«arxiv-2606.24565».jvnIntegralSolution_eq_jvnIteratedSolution`: equivalence with the
  iterated double-integral formula (`Remark 3.1`).
* `Papers.«arxiv-2606.24565».jvnIntegralSolution_contDiff_nat`: preservation of $C^k$ regularity
  for $2 \le k$ (`Corollary 3.2`).
* `Papers.«arxiv-2606.24565».jvnIntegralSolution_contDiff_top`: preservation of $C^\infty$
  regularity (`Corollary 3.2`).
* `Papers.«arxiv-2606.24565».contDiff_mvPolynomial_eval`: two-variable real polynomials induce
  $C^\infty$ functions on $\mathbb{R}^2$.
* `Papers.«arxiv-2606.24565».jvnIntegralSolution_isPolynomial`: if $g(x, y) = P(x, y)$ is a
  two-variable polynomial of total degree $d$, then `jvnIntegralSolution g` is a one-variable
  polynomial of degree at most $d + 2$ (`Corollary 3.2`).

## Source correspondence

* `rem:forms`, `eq:iterated` (`integral-formula-quadratic-arxiv.tex:335`, `338`):
  `jvnIntegralSolution_eq_jvnIteratedSolution`.
* `cor:regularity` (`integral-formula-quadratic-arxiv.tex:347`):
  `jvnIntegralSolution_contDiff_nat`, `jvnIntegralSolution_contDiff_top`,
  `jvnIntegralSolution_isPolynomial`.
-/

public section

namespace Papers.arxiv_2606_24565

open MeasureTheory intervalIntegral

/-! ### Remark 3.1: Equivalence with the iterated double integral -/

/-- `Remark 3.1`: when $t \mapsto (\partial_2^2 g)(t, 0)$ is continuous (in particular whenever
$g \in C^2(\mathbb{R}^2)$), the single-integral representation `jvnIntegralSolution` coincides
with the iterated double-integral representation `jvnIteratedSolution`. -/
theorem jvnIntegralSolution_eq_jvnIteratedSolution {g : ℝ × ℝ → ℝ}
    (hh : Continuous (fun t : ℝ ↦ secondPartialTwo g t 0)) (x : ℝ) :
    jvnIntegralSolution g x = jvnIteratedSolution g x := by
  let I₁ : ℝ → ℝ := fun v ↦ ∫ t in (0 : ℝ)..v, secondPartialTwo g t 0
  have hI1_deriv : ∀ v : ℝ, HasDerivAt I₁ (secondPartialTwo g v 0) v := fun v ↦
    integral_hasDerivAt_right (hh.intervalIntegrable 0 v)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  have hI1_cont : Continuous I₁ := continuous_iff_continuousAt.2 fun v ↦ (hI1_deriv v).continuousAt
  let D : ℝ → ℝ := fun u ↦
    (∫ t in (0 : ℝ)..u, (u - t) * secondPartialTwo g t 0) - ∫ v in (0 : ℝ)..u, I₁ v
  have hD : ∀ u : ℝ, HasDerivAt D 0 u := by
    intro u
    have h1 := hasDerivAt_integral_kernel hh u
    have h2 : HasDerivAt (fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, I₁ v) (I₁ u) u :=
      integral_hasDerivAt_right (hI1_cont.intervalIntegrable 0 u)
        (hI1_cont.stronglyMeasurableAtFilter _ _) hI1_cont.continuousAt
    exact (h1.sub h2).congr_deriv (by ring)
  have hD0 := eq_const_of_hasDerivAt_zero hD x
  simp only [D, integral_same, sub_self, sub_eq_zero] at hD0
  simp only [jvnIntegralSolution_def, jvnIteratedSolution_def, I₁, hD0]

/-! ### Corollary 3.2: Regularity preservation along $C^k$, $C^\infty$, and polynomial classes -/

/-- `Corollary 3.2` ($C^k$ case): if $g \in C^k(\mathbb{R}^2)$ with $2 \le k$, then
`jvnIntegralSolution g` belongs to $C^k(\mathbb{R})$. -/
theorem jvnIntegralSolution_contDiff_nat {k : ℕ} (hk : 2 ≤ k) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (jvnIntegralSolution g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : ContDiff ℝ ((m : ℕ∞) + 2) g := by
    simpa [Nat.cast_add, Nat.add_comm] using hg
  simpa [Nat.cast_add, Nat.add_comm] using contDiff_jvnIntegralSolution hm

/-- `Corollary 3.2` ($C^\infty$ case): if $g \in C^\infty(\mathbb{R}^2)$, then
`jvnIntegralSolution g` belongs to $C^\infty(\mathbb{R})$. -/
theorem jvnIntegralSolution_contDiff_top {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (jvnIntegralSolution g) := by
  have htop : ContDiff ℝ ((⊤ : ℕ∞) + 2) g := by
    have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) + 2 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    rwa [h1]
  have hres := contDiff_jvnIntegralSolution htop
  have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) + 2 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
  rwa [h1] at hres

/-- Every two-variable real polynomial defines a $C^\infty$ function on $\mathbb{R}^2$. -/
theorem contDiff_mvPolynomial_eval (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [map_add] using hP.add hQ
  | monomial s c =>
    have hmon : (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] (MvPolynomial.monomial s c)) =
        (fun p : ℝ × ℝ ↦ c * p.1 ^ (s 0) * p.2 ^ (s 1)) := by
      ext ⟨x, y⟩
      simp [MvPolynomial.eval_monomial, Fin.prod_univ_two, mul_assoc]
    rw [hmon]
    exact (contDiff_const.mul (contDiff_fst.pow (s 0))).mul (contDiff_snd.pow (s 1))

private lemma hasDerivAt_polynomial_eval (P : Polynomial ℝ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ P.eval x) ((Polynomial.derivative P).eval u) u := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have hsum : (fun x : ℝ ↦ (P + Q).eval x) =
        (fun x : ℝ ↦ P.eval x + Q.eval x) := by
      ext x
      simp
    rw [hsum]
    exact (hP.add hQ).congr_deriv (by simp)
  | monomial m c =>
    have hp := (hasDerivAt_pow m u).const_mul c
    have heq : (fun x : ℝ ↦ (Polynomial.monomial m c).eval x) = fun x : ℝ ↦ c * x ^ m := by
      ext x
      simp
    rw [heq]
    refine hp.congr_deriv ?_
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    ring

/-- Double antiderivative operator on one-variable real polynomials sending $\sum_m c_m X^m$ to
$\sum_m \frac{c_m}{(m + 1)(m + 2)} X^{m + 2}$. -/
private noncomputable def doubleAntiderivPoly (H : Polynomial ℝ) : Polynomial ℝ :=
  H.sum fun m c ↦ (c * ((m + 1 : ℝ) * (m + 2 : ℝ))⁻¹) • Polynomial.X ^ (m + 2)

private lemma doubleAntiderivPoly_add (P Q : Polynomial ℝ) :
    doubleAntiderivPoly (P + Q) = doubleAntiderivPoly P + doubleAntiderivPoly Q := by
  unfold doubleAntiderivPoly
  exact Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, add_smul])

private lemma doubleAntiderivPoly_monomial (m : ℕ) (c : ℝ) :
    doubleAntiderivPoly (Polynomial.monomial m c) =
      (c * ((m + 1 : ℝ) * (m + 2 : ℝ))⁻¹) • Polynomial.X ^ (m + 2) := by
  unfold doubleAntiderivPoly
  exact Polynomial.sum_monomial_index _ _ (by simp)

private lemma doubleAntiderivPoly_eval_zero (H : Polynomial ℝ) :
    (doubleAntiderivPoly H).eval 0 = 0 := by
  induction H using Polynomial.induction_on' with
  | add P Q hP hQ => simp [doubleAntiderivPoly_add, hP, hQ]
  | monomial m c => simp [doubleAntiderivPoly_monomial]

private lemma derivative_doubleAntiderivPoly_eval_zero (H : Polynomial ℝ) :
    (Polynomial.derivative (doubleAntiderivPoly H)).eval 0 = 0 := by
  induction H using Polynomial.induction_on' with
  | add P Q hP hQ => simp [doubleAntiderivPoly_add, hP, hQ]
  | monomial m c =>
    rw [doubleAntiderivPoly_monomial, Polynomial.derivative_smul, Polynomial.derivative_X_pow]
    simp

private lemma derivative_derivative_doubleAntiderivPoly (H : Polynomial ℝ) :
    Polynomial.derivative (Polynomial.derivative (doubleAntiderivPoly H)) = H := by
  induction H using Polynomial.induction_on' with
  | add P Q hP hQ => simp [doubleAntiderivPoly_add, hP, hQ]
  | monomial m c =>
    rw [doubleAntiderivPoly_monomial, Polynomial.derivative_smul, Polynomial.derivative_X_pow,
      Polynomial.derivative_smul, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    ext k
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hk : k = m
    · subst hk
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hsub : k + 2 - 1 - 1 = k := by omega
      rw [hsub]
      simp only [↓reduceIte]
      push_cast
      field_simp
      simp
    · have hsub : m + 2 - 1 - 1 = m := by omega
      rw [hsub]
      simp [hk]

private lemma natDegree_doubleAntiderivPoly_le (H : Polynomial ℝ) :
    (doubleAntiderivPoly H).natDegree ≤ H.natDegree + 2 := by
  unfold doubleAntiderivPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
  have hm_le : m ≤ H.natDegree := Polynomial.le_natDegree_of_mem_supp m hm
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

private lemma integral_kernel_polynomial (H : Polynomial ℝ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, (x - t) * H.eval t) = (doubleAntiderivPoly H).eval x := by
  have hH_cont : Continuous (fun t : ℝ ↦ H.eval t) := Polynomial.continuous H
  let F : ℝ → ℝ := fun u ↦ (doubleAntiderivPoly H).eval u
  let J : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, (u - t) * H.eval t
  have hF1 : ∀ u : ℝ, HasDerivAt F ((Polynomial.derivative (doubleAntiderivPoly H)).eval u) u :=
    hasDerivAt_polynomial_eval (doubleAntiderivPoly H)
  have hF2 : ∀ u : ℝ,
      HasDerivAt (deriv F)
        ((Polynomial.derivative (Polynomial.derivative (doubleAntiderivPoly H))).eval u) u := by
    intro u
    have hd : deriv F = fun s : ℝ ↦ (Polynomial.derivative (doubleAntiderivPoly H)).eval s :=
      funext fun s ↦ (hF1 s).deriv
    rw [hd]
    exact hasDerivAt_polynomial_eval (Polynomial.derivative (doubleAntiderivPoly H)) u
  have hJ1 : ∀ u : ℝ, HasDerivAt J (∫ t in (0 : ℝ)..u, H.eval t) u :=
    hasDerivAt_integral_kernel hH_cont
  have hJ2 : ∀ u : ℝ, HasDerivAt (deriv J) (H.eval u) u := by
    intro u
    have hd : deriv J = fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, H.eval t :=
      funext fun s ↦ (hJ1 s).deriv
    rw [hd]
    exact integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 u)
      (hH_cont.stronglyMeasurableAtFilter _ _) hH_cont.continuousAt
  let D : ℝ → ℝ := fun u ↦ J u - F u
  have hD_diff : Differentiable ℝ D :=
    fun u ↦ ((hJ1 u).sub (hF1 u)).differentiableAt
  have hD2 : ∀ u : ℝ, HasDerivAt (deriv D) 0 u := by
    intro u
    have hd : deriv D = fun s : ℝ ↦ deriv J s - deriv F s := by
      ext s
      exact (((hJ1 s).differentiableAt.hasDerivAt).sub
        ((hF1 s).differentiableAt.hasDerivAt)).deriv
    rw [hd]
    have hsub := (hJ2 u).sub (hF2 u)
    rw [derivative_derivative_doubleAntiderivPoly] at hsub
    exact hsub.congr_deriv (by ring)
  have hD_eq := eq_add_mul_of_secondDeriv_eq_zero hD_diff hD2 x
  have hD0 : D 0 = 0 := by
    simp [D, J, F, doubleAntiderivPoly_eval_zero]
  have hdD0 : deriv D 0 = 0 := by
    have h0 : HasDerivAt D (deriv J 0 - deriv F 0) 0 :=
      ((hJ1 0).sub (hF1 0)).congr_deriv (by rw [(hJ1 0).deriv, (hF1 0).deriv])
    rw [h0.deriv, (hJ1 0).deriv, (hF1 0).deriv]
    simp [derivative_doubleAntiderivPoly_eval_zero]
  rw [hD0, hdD0, mul_zero, add_zero] at hD_eq
  exact sub_eq_zero.1 hD_eq

/-- One-variable polynomial representing the axial second partial derivative
$t \mapsto (\partial_2^2 g)(t, 0)$ of $g(x, y) = P(x, y)$. -/
private noncomputable def secondPartialAtZeroPoly (P : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  ∑ s ∈ P.support, if s 1 = 2 then Polynomial.monomial (s 0) (2 * P.coeff s) else 0

private lemma natDegree_secondPartialAtZeroPoly_le (P : MvPolynomial (Fin 2) ℝ) :
    (secondPartialAtZeroPoly P).natDegree ≤ P.totalDegree := by
  unfold secondPartialAtZeroPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
  dsimp only [Function.comp_def]
  split_ifs with h2
  · refine (Polynomial.natDegree_monomial_le _).trans ?_
    have hs_le : s 0 + s 1 ≤ P.totalDegree := by
      have := MvPolynomial.le_totalDegree hs
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
    omega
  · simp

private lemma secondPartialTwo_monomial_zero (s : Fin 2 →₀ ℕ) (c : ℝ) (t : ℝ) :
    secondPartialTwo
      (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] (MvPolynomial.monomial s c)) t 0 =
      (if s 1 = 2 then Polynomial.monomial (s 0) (2 * c) else 0).eval t := by
  have hev : (fun y : ℝ ↦ MvPolynomial.eval ![t, y] (MvPolynomial.monomial s c)) =
      (fun y : ℝ ↦ (c * t ^ (s 0)) * y ^ (s 1)) := by
    ext y
    simp [MvPolynomial.eval_monomial, Fin.prod_univ_two, mul_assoc]
  rw [secondPartialTwo_def, hev]
  rcases eq_or_ne (s 1) 2 with h2 | hne2
  · simp only [h2, ite_true, Polynomial.eval_monomial]
    have hd1 : ∀ y : ℝ, deriv (fun u : ℝ ↦ (c * t ^ (s 0)) * u ^ 2) y =
        (c * t ^ (s 0)) * (2 * y) := by
      intro y
      have h := ((hasDerivAt_pow 2 y).const_mul (c * t ^ (s 0))).deriv
      exact h.trans (by push_cast; ring)
    have hd2 : deriv (fun y : ℝ ↦ (c * t ^ (s 0)) * (2 * y)) 0 = 2 * c * t ^ (s 0) := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_mul (c * t ^ (s 0))).deriv
      simp only [id_eq, mul_one] at h
      linarith
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1, hd2]
  · simp only [hne2, ite_false, Polynomial.eval_zero]
    rcases lt_trichotomy (s 1) 2 with hlt | heq2 | hgt
    · interval_cases h1 : s 1
      · have hd1 : deriv (fun u : ℝ ↦ (c * t ^ (s 0)) * u ^ 0) = fun _ ↦ 0 := by
          ext y
          simp
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        simp
      · have hd1 : deriv (fun u : ℝ ↦ (c * t ^ (s 0)) * u ^ 1) = fun _ ↦ c * t ^ (s 0) := by
          ext y
          simp
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        simp
    · exact absurd heq2 hne2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
      rw [hk]
      have hd1 : ∀ y : ℝ, deriv (fun u : ℝ ↦ (c * t ^ (s 0)) * u ^ (3 + k)) y =
          (c * t ^ (s 0)) * ((3 + k : ℝ) * y ^ (2 + k)) := by
        intro y
        have h := ((hasDerivAt_pow (3 + k) y).const_mul (c * t ^ (s 0))).deriv
        simp at h ⊢
      have hd2 : HasDerivAt (fun y : ℝ ↦ (c * t ^ (s 0)) * ((3 + k : ℝ) * y ^ (2 + k))) 0 0 := by
        have hp := ((hasDerivAt_pow (2 + k) (0 : ℝ)).const_mul (3 + k : ℝ)).const_mul
          (c * t ^ (s 0))
        have hpow0 : (0 : ℝ) ^ (2 + k - 1) = 0 := zero_pow (by omega)
        rw [hpow0] at hp
        simpa using hp
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
      exact hd2.deriv

private lemma secondPartialTwo_mvPolynomial_zero (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    secondPartialTwo (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] P) t 0 =
      (secondPartialAtZeroPoly P).eval t := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    have hlin : secondPartialTwo
        (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] (P + Q)) t 0 =
        secondPartialTwo (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] P) t 0 +
          secondPartialTwo (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] Q) t 0 := by
      have hP2 := contDiff_slice_right (contDiff_mvPolynomial_eval P) t
      have hQ2 := contDiff_slice_right (contDiff_mvPolynomial_eval Q) t
      have hP1 : Differentiable ℝ (fun y ↦ MvPolynomial.eval ![t, y] P) :=
        hP2.differentiable (by decide)
      have hQ1 : Differentiable ℝ (fun y ↦ MvPolynomial.eval ![t, y] Q) :=
        hQ2.differentiable (by decide)
      have hdP1 : Differentiable ℝ (deriv (fun y ↦ MvPolynomial.eval ![t, y] P)) := by
        rw [← iteratedDeriv_one]
        exact hP2.differentiable_iteratedDeriv 1 (by decide)
      have hdQ1 : Differentiable ℝ (deriv (fun y ↦ MvPolynomial.eval ![t, y] Q)) := by
        rw [← iteratedDeriv_one]
        exact hQ2.differentiable_iteratedDeriv 1 (by decide)
      rw [secondPartialTwo_def]
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hstep1 : deriv (fun y ↦ MvPolynomial.eval ![(t, y).1, (t, y).2] (P + Q)) =
          fun y ↦ deriv (fun u ↦ MvPolynomial.eval ![t, u] P) y +
            deriv (fun u ↦ MvPolynomial.eval ![t, u] Q) y := by
        ext y
        simp only [map_add]
        exact deriv_add (hP1 y) (hQ1 y)
      rw [hstep1]
      simpa only [Pi.add_def, secondPartialTwo_def, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_zero] using (((hdP1 0).hasDerivAt).add ((hdQ1 0).hasDerivAt)).deriv
    have hsum_add : secondPartialAtZeroPoly (P + Q) =
        secondPartialAtZeroPoly P + secondPartialAtZeroPoly Q := by
      classical
      let f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℝ → Polynomial ℝ := fun s R ↦
        if s 1 = 2 then Polynomial.monomial (s 0) (2 * R.coeff s) else 0
      have hP_sub : secondPartialAtZeroPoly P = ∑ s ∈ P.support ∪ Q.support, f s P := by
        refine Finset.sum_subset Finset.subset_union_left fun s _ hs ↦ ?_
        rw [MvPolynomial.notMem_support_iff] at hs
        simp only [hs, mul_zero, map_zero, ite_self]
      have hQ_sub : secondPartialAtZeroPoly Q = ∑ s ∈ P.support ∪ Q.support, f s Q := by
        refine Finset.sum_subset Finset.subset_union_right fun s _ hs ↦ ?_
        rw [MvPolynomial.notMem_support_iff] at hs
        simp only [hs, mul_zero, map_zero, ite_self]
      have hPQ_sub : secondPartialAtZeroPoly (P + Q) =
          ∑ s ∈ P.support ∪ Q.support, f s (P + Q) := by
        refine Finset.sum_subset MvPolynomial.support_add fun s _ hs ↦ ?_
        rw [MvPolynomial.notMem_support_iff] at hs
        simp only [hs, mul_zero, map_zero, ite_self]
      rw [hPQ_sub, hP_sub, hQ_sub, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcoeff : (P + Q).coeff s = P.coeff s + Q.coeff s := by
        rw [AddMonoidAlgebra.coeff_add]
        rfl
      simp only [f, hcoeff]
      split_ifs
      · simp [mul_add, map_add]
      · simp
    rw [hlin, hP, hQ, hsum_add, Polynomial.eval_add]
  | monomial s c =>
    rw [secondPartialTwo_monomial_zero]
    unfold secondPartialAtZeroPoly
    by_cases hc : c = 0
    · simp [hc]
    · simp [MvPolynomial.support_monomial, hc]

/-- `Corollary 3.2` (polynomial case): if $g(x, y) = P(x, y)$ is a real polynomial in two
variables of total degree $d$, then `jvnIntegralSolution g` is represented by a one-variable
real polynomial $p \in \mathbb{R}[X]$ of degree at most $d + 2$. -/
theorem jvnIntegralSolution_isPolynomial (P : MvPolynomial (Fin 2) ℝ) :
    ∃ p : Polynomial ℝ,
      (∀ x : ℝ, jvnIntegralSolution (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] P) x =
        p.eval x) ∧
      p.natDegree ≤ P.totalDegree + 2 := by
  let g : ℝ × ℝ → ℝ := fun q ↦ MvPolynomial.eval ![q.1, q.2] P
  let H : Polynomial ℝ := secondPartialAtZeroPoly P
  let p : Polynomial ℝ :=
    Polynomial.C (-(1 / 2) * g (0, 0)) +
      Polynomial.C (-(1 / 2) * partialTwo g 0 0) * Polynomial.X +
      Polynomial.C (1 / 2 : ℝ) * doubleAntiderivPoly H
  refine ⟨p, fun x ↦ ?_, ?_⟩
  · have hsec : ∀ t : ℝ, secondPartialTwo g t 0 = H.eval t :=
      fun t ↦ secondPartialTwo_mvPolynomial_zero P t
    change jvnIntegralSolution g x = p.eval x
    rw [jvnIntegralSolution_def]
    simp_rw [hsec]
    rw [integral_kernel_polynomial]
    dsimp only [p]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  · have hdeg0 : (Polynomial.C (-(1 / 2) * g (0, 0))).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_C]
      exact Nat.zero_le 1
    have hdeg1 : (Polynomial.C (-(1 / 2) * partialTwo g 0 0) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hdeg2 : (Polynomial.C (1 / 2 : ℝ) * doubleAntiderivPoly H).natDegree ≤
        P.totalDegree + 2 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (natDegree_doubleAntiderivPoly_le H).trans
        (Nat.add_le_add_right (natDegree_secondPartialAtZeroPoly_le P) 2)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hdeg2)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hdeg0.trans (by omega)
    · exact hdeg1.trans (by omega)

end Papers.arxiv_2606_24565
