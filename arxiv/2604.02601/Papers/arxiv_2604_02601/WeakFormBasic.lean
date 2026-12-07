module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Sur Richard Park, Auroni Huque Hashim,
   Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin, "WGFINNs: Weak formulation-based GENERIC
   formalism informed neural networks", arXiv:2604.02601 (v2), https://arxiv.org/abs/2604.02601.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Weak-Form Estimator Identities and Test-Function Construction

This module formalizes the foundational definitions, finite-difference truncation identities,
exact weak-form relative error representation, noiseless recovery, printed-denominator
counterexample, and smooth $m = 1$ test-function construction for one-dimensional linear dynamics
$\dot{x} = \lambda x$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_02601.psi`, `Papers.arxiv_2604_02601.symmInner`,
  `Papers.arxiv_2604_02601.psiComb`: quadrature-weighted test evaluations $\psi_i = w_i \phi_i$,
  symmetric inner product $\langle u, v \rangle$, and linear combinations $\Psi_{a,b}$.
* `Papers.arxiv_2604_02601.weakFormLoss1D`, `Papers.arxiv_2604_02601.thetaWeakStar`:
  1D weak-form loss $\mathcal{L}^{\mathrm{weak}}(\theta)$ and its unique global minimizer
  $\theta^*_{\mathrm{weak}}$ (`weakFormLoss1D_eq_zero_iff`, `thetaWeakStar_unique_minimizer`).
* `Papers.arxiv_2604_02601.eLambda`, `Papers.arxiv_2604_02601.eLambdaDeriv`:
  hyperbolic truncation functions $e_\lambda(t) = \sinh(\lambda t) - \lambda t$ and
  $e'_\lambda(t) = \lambda \cosh(\lambda t) - \lambda$ (`lemma_Taylor_central`,
  `lemma_Taylor_second_diff`).
* `Papers.arxiv_2604_02601.thm_weak_form_error`,
  `Papers.arxiv_2604_02601.thm_weak_form_error_centered`,
  `Papers.arxiv_2604_02601.thm_weak_form_error_mul_sigma`,
  `Papers.arxiv_2604_02601.thetaWeakStar_eq_lam_of_noiseless`,
  `Papers.arxiv_2604_02601.thm_weak_form_printed_counterexample`: exact relative error
  representation under symmetry and moment conditions, general center $t^*$ corollary, noiseless
  recovery, and counterexample to the literal printed denominator in `Analysis.tex:142-143`.
* `Papers.arxiv_2604_02601.phiL1`, `Papers.arxiv_2604_02601.phiDerivL1`,
  `Papers.arxiv_2604_02601.phiL1_satisfies_thm_weak_form`,
  `Papers.arxiv_2604_02601.exists_smooth_phiL1`: explicit $m = 1$ test-function grid values,
  verification of conditions (1)--(5), and an explicit $C^\infty$ even quartic interpolant.

## Source correspondence

* Section 4.2 (`Analysis.tex:89-104`, Eq. (4.3)) $\leftrightarrow$
  `psi`, `weakFormLoss1D`, `thetaWeakStar`, `weakFormLoss1D_thetaWeakStar`,
  `weakFormLoss1D_eq_zero_iff`, `thetaWeakStar_unique_minimizer`.
* Appendix A.2, Lemma A.1 (`Appendix.tex:131-164`) $\leftrightarrow$
  `eLambda`, `eLambdaDeriv`, `hasDerivAt_eLambda`, `lemma_Taylor_central`,
  `lemma_Taylor_second_diff`.
* Section 4.2, Theorem 4.2 (`Analysis.tex:128-147`) and Appendix A.2
  (`Appendix.tex:166-205`) $\leftrightarrow$ `thm_weak_form_intermediate`, `thm_weak_form_error`,
  `thm_weak_form_error_centered`, `thm_weak_form_error_mul_sigma`,
  `thetaWeakStar_eq_lam_of_noiseless`, `thm_weak_form_printed_counterexample`.
  (In `Analysis.tex:142-143`, the displayed formula omits the factor of $\sigma$ multiplying
  $\langle \bm{E}, \Psi_{1,0} \rangle$ in the denominator relative to `Appendix.tex:200-202`; see
  `README.md#formalization-notes`.)
* Section 4.2, Theorem 4.3 (`Analysis.tex:158-175`) and Appendix A.3
  (`Appendix.tex:206-230`) $\leftrightarrow$ `phiL1`, `phiDerivL1`,
  `phiL1_satisfies_thm_weak_form`, `exists_smooth_phiL1`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2604_02601

/-! ### 1. One-Dimensional Weak-Form Loss and Closed-Form Minimizer -/

/-- Quadrature-weighted test function evaluation $\psi_i = w_i \phi_i$. -/
def psi (w phi : ℤ → ℝ) (i : ℤ) : ℝ := w i * phi i
theorem psi_def (w phi : ℤ → ℝ) : psi w phi = fun i ↦ w i * phi i := by rfl
@[simp, grind =] theorem psi_apply (w phi : ℤ → ℝ) (i : ℤ) : psi w phi i = w i * phi i := by rfl

/-- Symmetric finite inner product $\langle u, v \rangle = \sum_{i=-m}^m u_i v_i$. -/
def symmInner (m : ℕ) (u v : ℤ → ℝ) : ℝ := ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), u i * v i
@[simp, grind =] theorem symmInner_def (m : ℕ) (u v : ℤ → ℝ) :
    symmInner m u v = ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), u i * v i := by rfl
theorem symmInner_comm (m : ℕ) (u v : ℤ → ℝ) :
    symmInner m u v = symmInner m v u := by simp only [symmInner, mul_comm]

/-- Linear combination vector $\Psi_{a,b} = (a \psi_i + b \psi'_i)_{i \in \mathbb{Z}}$. -/
def psiComb (psiVal psiDeriv : ℤ → ℝ) (a b : ℝ) (i : ℤ) : ℝ := a * psiVal i + b * psiDeriv i
theorem psiComb_def (psiVal psiDeriv : ℤ → ℝ) (a b : ℝ) :
    psiComb psiVal psiDeriv a b = fun i ↦ a * psiVal i + b * psiDeriv i := by rfl
@[simp, grind =] theorem psiComb_apply (psiVal psiDeriv : ℤ → ℝ) (a b : ℝ) (i : ℤ) :
    psiComb psiVal psiDeriv a b i = a * psiVal i + b * psiDeriv i := by rfl
theorem psiComb_one_zero (psiVal psiDeriv : ℤ → ℝ) (i : ℤ) :
    psiComb psiVal psiDeriv 1 0 i = psiVal i := by simp [psiComb]

/-- The one-dimensional weak-form loss
$\mathcal{L}^{\mathrm{weak}}(\theta) =
\left|\theta \sum_{i=-m}^m \tilde{y}_i \psi_i + \sum_{i=-m}^m \tilde{y}_i \psi'_i\right|^2$. -/
def weakFormLoss1D (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ) (θ : ℝ) : ℝ :=
  |θ * (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i) +
    (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiDeriv i)| ^ 2
@[simp, grind =] theorem weakFormLoss1D_def (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ) (θ : ℝ) :
    weakFormLoss1D m yTilde psiVal psiDeriv θ =
      |θ * (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i) +
        (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiDeriv i)| ^ 2 := by rfl

/-- Closed-form minimizer
$\theta^*_{\mathrm{weak}} =
-\left(\sum_{i=-m}^m \tilde{y}_i \psi'_i\right) / \left(\sum_{i=-m}^m \tilde{y}_i \psi_i\right)$
of the one-dimensional weak-form loss. -/
noncomputable def thetaWeakStar (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ) : ℝ :=
  -(∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiDeriv i) /
    (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i)
@[simp, grind =] theorem thetaWeakStar_def (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ) :
    thetaWeakStar m yTilde psiVal psiDeriv =
      -(∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiDeriv i) /
        (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i) := by rfl

/-- The one-dimensional weak-form loss is always non-negative. -/
theorem weakFormLoss1D_nonneg (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ) (θ : ℝ) :
    0 ≤ weakFormLoss1D m yTilde psiVal psiDeriv θ := sq_nonneg _

/-- Whenever $\sum_{i=-m}^m \tilde{y}_i \psi_i \ne 0$, the weak-form estimator
$\theta^*_{\mathrm{weak}}$ achieves zero weak-form loss. -/
theorem weakFormLoss1D_thetaWeakStar (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i ≠ 0) :
    weakFormLoss1D m yTilde psiVal psiDeriv (thetaWeakStar m yTilde psiVal psiDeriv) = 0 := by
  unfold weakFormLoss1D thetaWeakStar
  rw [div_mul_cancel₀ _ hden, neg_add_cancel, abs_zero, zero_pow (by decide)]

/-- Whenever $\sum_{i=-m}^m \tilde{y}_i \psi_i \ne 0$, the weak-form loss vanishes at $\theta$ if
and only if $\theta = \theta^*_{\mathrm{weak}}$. -/
theorem weakFormLoss1D_eq_zero_iff (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i ≠ 0) (θ : ℝ) :
    weakFormLoss1D m yTilde psiVal psiDeriv θ = 0 ↔
      θ = thetaWeakStar m yTilde psiVal psiDeriv := by
  constructor
  · intro h
    unfold weakFormLoss1D at h
    have hlin := abs_eq_zero.mp (sq_eq_zero_iff.mp h)
    unfold thetaWeakStar; rw [eq_div_iff hden]; linarith
  · rintro rfl; exact weakFormLoss1D_thetaWeakStar m yTilde psiVal psiDeriv hden

/-- Whenever $\sum_{i=-m}^m \tilde{y}_i \psi_i \ne 0$, $\theta^*_{\mathrm{weak}}$ is a global
minimizer of the one-dimensional weak-form loss. -/
theorem weakFormLoss1D_thetaWeakStar_le (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i ≠ 0) (θ : ℝ) :
    weakFormLoss1D m yTilde psiVal psiDeriv (thetaWeakStar m yTilde psiVal psiDeriv) ≤
      weakFormLoss1D m yTilde psiVal psiDeriv θ := by
  rw [weakFormLoss1D_thetaWeakStar m yTilde psiVal psiDeriv hden]
  exact weakFormLoss1D_nonneg m yTilde psiVal psiDeriv θ

/-- Whenever $\sum_{i=-m}^m \tilde{y}_i \psi_i \ne 0$, $\theta^*_{\mathrm{weak}}$ is the unique
global minimizer of the one-dimensional weak-form loss. -/
theorem thetaWeakStar_unique_minimizer (m : ℕ) (yTilde psiVal psiDeriv : ℤ → ℝ)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), yTilde i * psiVal i ≠ 0) (θ : ℝ) :
    (∀ θ' : ℝ, weakFormLoss1D m yTilde psiVal psiDeriv θ ≤
      weakFormLoss1D m yTilde psiVal psiDeriv θ') ↔
      θ = thetaWeakStar m yTilde psiVal psiDeriv := by
  constructor
  · intro hmin
    have hle := hmin (thetaWeakStar m yTilde psiVal psiDeriv)
    rw [weakFormLoss1D_thetaWeakStar m yTilde psiVal psiDeriv hden] at hle
    exact (weakFormLoss1D_eq_zero_iff m yTilde psiVal psiDeriv hden θ).mp
      (le_antisymm hle (weakFormLoss1D_nonneg m yTilde psiVal psiDeriv θ))
  · rintro rfl θ'; exact weakFormLoss1D_thetaWeakStar_le m yTilde psiVal psiDeriv hden θ'

/-! ### 2. Hyperbolic Truncation Functions and Exact Finite-Difference Identities -/

/-- The hyperbolic truncation function $e_\lambda(t) = \sinh(\lambda t) - \lambda t$. -/
noncomputable def eLambda (lam t : ℝ) : ℝ := Real.sinh (lam * t) - lam * t
@[simp, grind =]
theorem eLambda_def (lam t : ℝ) : eLambda lam t = Real.sinh (lam * t) - lam * t := by rfl

/-- The time derivative $e'_\lambda(t) = \lambda \cosh(\lambda t) - \lambda$ of $e_\lambda(t)$. -/
noncomputable def eLambdaDeriv (lam t : ℝ) : ℝ := lam * Real.cosh (lam * t) - lam
@[simp, grind =] theorem eLambdaDeriv_def (lam t : ℝ) :
    eLambdaDeriv lam t = lam * Real.cosh (lam * t) - lam := by rfl
theorem eLambda_zero (lam : ℝ) : eLambda lam 0 = 0 := by simp [eLambda]
theorem eLambdaDeriv_zero (lam : ℝ) : eLambdaDeriv lam 0 = 0 := by simp [eLambdaDeriv]

/-- Odd symmetry of $e_\lambda$: $e_\lambda(-t) = -e_\lambda(t)$. -/
theorem eLambda_neg (lam t : ℝ) : eLambda lam (-t) = -eLambda lam t := by
  unfold eLambda; rw [mul_neg, Real.sinh_neg]; ring

/-- Even symmetry of $e'_\lambda$: $e'_\lambda(-t) = e'_\lambda(t)$. -/
theorem eLambdaDeriv_neg (lam t : ℝ) : eLambdaDeriv lam (-t) = eLambdaDeriv lam t := by
  unfold eLambdaDeriv; rw [mul_neg, Real.cosh_neg]

/-- The derivative of $t \mapsto e_\lambda(t)$ is $e'_\lambda(t)$. -/
theorem hasDerivAt_eLambda (lam t : ℝ) : HasDerivAt (eLambda lam) (eLambdaDeriv lam t) t := by
  unfold eLambda eLambdaDeriv
  have h1 : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sinh (lam * s)) (Real.cosh (lam * t) * lam) t :=
    (Real.hasDerivAt_sinh (lam * t)).comp t h1
  convert h2.sub h1 using 1; ring

/-- For any non-zero real number $u \ne 0$, $\cosh(u) > 1$. -/
theorem one_lt_cosh_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 1 < Real.cosh u := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_ne : Real.exp u - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hu (Real.exp_injective (by rwa [Real.exp_zero]))
  have hsq : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_ne_zero hexp_ne
  have hident : Real.cosh u - 1 = (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp [hexp_pos.ne']; ring
  linarith [div_pos hsq (mul_pos zero_lt_two hexp_pos)]
theorem cosh_sub_one_pos_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 0 < Real.cosh u - 1 :=
  sub_pos.mpr (one_lt_cosh_of_ne_zero hu)
theorem cosh_sub_one_ne_zero_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.cosh u - 1 ≠ 0 :=
  (cosh_sub_one_pos_of_ne_zero hu).ne'

/-- For $\lambda \ne 0$ and $t \ne 0$, $e'_\lambda(t)$ has the same sign as $\lambda$. -/
theorem eLambdaDeriv_pos {lam t : ℝ} (hlam : lam ≠ 0) (ht : t ≠ 0) :
    0 < eLambdaDeriv lam t ↔ 0 < lam := by
  have hcosh : 0 < Real.cosh (lam * t) - 1 := cosh_sub_one_pos_of_ne_zero (mul_ne_zero hlam ht)
  have hfac : eLambdaDeriv lam t = lam * (Real.cosh (lam * t) - 1) := by unfold eLambdaDeriv; ring
  rw [hfac, mul_pos_iff]
  exact ⟨fun h ↦ h.elim And.left (fun h2 ↦ by linarith), fun h1 ↦ Or.inl ⟨h1, hcosh⟩⟩

/-- For $\lambda \ne 0$ and $t \ne 0$, $e'_\lambda(t) \ne 0$. -/
theorem eLambdaDeriv_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) (ht : t ≠ 0) :
    eLambdaDeriv lam t ≠ 0 := by
  have hfac : eLambdaDeriv lam t = lam * (Real.cosh (lam * t) - 1) := by unfold eLambdaDeriv; ring
  rw [hfac]; exact mul_ne_zero hlam (cosh_sub_one_ne_zero_of_ne_zero (mul_ne_zero hlam ht))

/-- For $u > 0$, $\sinh(u) > u$. -/
theorem lt_sinh_of_pos {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
    fun t _ ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  obtain ⟨c, ⟨hc0, _⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun s ↦ Real.sinh s - s) (fun t ↦ Real.cosh t - 1) hu
      (by fun_prop) hderiv
  have hc_pos : 0 < Real.cosh c - 1 := cosh_sub_one_pos_of_ne_zero hc0.ne'
  simp only [Real.sinh_zero, sub_zero] at hslope
  have hsub : Real.sinh u - u = (Real.cosh c - 1) * u := by rw [hslope, div_mul_cancel₀ _ hu.ne']
  linarith [mul_pos hc_pos hu]

/-- For $\lambda \ne 0$ and $t \ne 0$, $e_\lambda(t) / (\lambda t) > 0$. -/
theorem eLambda_div_mul_pos {lam t : ℝ} (hlam : lam ≠ 0) (ht : t ≠ 0) :
    0 < eLambda lam t / (lam * t) := by
  unfold eLambda
  rcases lt_or_gt_of_ne (mul_ne_zero hlam ht) with hneg | hpos
  · have hlt := lt_sinh_of_pos (neg_pos.mpr hneg)
    rw [Real.sinh_neg] at hlt; exact div_pos_of_neg_of_neg (by linarith) hneg
  · exact div_pos (sub_pos.mpr (lt_sinh_of_pos hpos)) hpos

/-- For $\lambda \ne 0$ and $t \ne 0$, $e_\lambda(t) \ne 0$. -/
theorem eLambda_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) (ht : t ≠ 0) : eLambda lam t ≠ 0 := by
  intro hzero; have hpos := eLambda_div_mul_pos hlam ht; rw [hzero, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- Non-divided central difference identity for $x(t) = x_0 e^{\lambda t}$:
$x(t) - x(-t) = 2 \lambda x_0 t + 2 x_0 e_\lambda(t)$. -/
theorem exp_central_diff_eq_eLambda (x₀ lam t : ℝ) :
    x₀ * Real.exp (lam * t) - x₀ * Real.exp (lam * (-t)) =
      2 * (lam * x₀) * t + 2 * x₀ * eLambda lam t := by
  unfold eLambda; rw [Real.sinh_eq, mul_neg]; ring

/-- Non-divided symmetric second difference identity for $x(t) = x_0 e^{\lambda t}$:
$\lambda (x(t) - x(0) + x(-t) - x(0)) = 2 x_0 e'_\lambda(t)$. -/
theorem exp_second_diff_eq_eLambdaDeriv (x₀ lam t : ℝ) :
    lam * (x₀ * Real.exp (lam * t) - x₀ + (x₀ * Real.exp (lam * (-t)) - x₀)) =
      2 * x₀ * eLambdaDeriv lam t := by
  unfold eLambdaDeriv; rw [Real.cosh_eq, mul_neg]; ring

/-- Central difference truncation identity for $x(t) = x_0 e^{\lambda t}$ with $x_k = x(kh)$ and
$x'_0 = \lambda x_0$:
$$\frac{x_k - x_{-k}}{2kh} = \lambda x_0 + x_0 \frac{e_\lambda(kh)}{kh}.$$ -/
theorem lemma_Taylor_central (x₀ lam k h : ℝ) (hkh : k * h ≠ 0) :
    (x₀ * Real.exp (lam * (k * h)) - x₀ * Real.exp (lam * (-(k * h)))) / (2 * (k * h)) =
      lam * x₀ + x₀ * (eLambda lam (k * h) / (k * h)) := by
  rw [exp_central_diff_eq_eLambda x₀ lam (k * h), div_eq_iff (mul_ne_zero two_ne_zero hkh)]
  calc
    2 * (lam * x₀) * (k * h) + 2 * x₀ * eLambda lam (k * h) =
        2 * (lam * x₀) * (k * h) + 2 * x₀ * (eLambda lam (k * h) / (k * h) * (k * h)) := by
      rw [div_mul_cancel₀ _ hkh]
    _ = (lam * x₀ + x₀ * (eLambda lam (k * h) / (k * h))) * (2 * (k * h)) := by ring

/-- Symmetric difference truncation identity for $x(t) = x_0 e^{\lambda t}$ with $x_k = x(kh)$:
$$\frac{x_k - x_0 + x_{-k} - x_0}{kh} = \frac{2 x_0}{\lambda} \frac{e'_\lambda(kh)}{kh}.$$ -/
theorem lemma_Taylor_second_diff (x₀ lam k h : ℝ) (hkh : k * h ≠ 0) (hlam : lam ≠ 0) :
    (x₀ * Real.exp (lam * (k * h)) - x₀ + x₀ * Real.exp (lam * (-(k * h))) - x₀) / (k * h) =
      (2 * x₀ / lam) * (eLambdaDeriv lam (k * h) / (k * h)) := by
  rw [div_eq_iff hkh]; apply mul_left_cancel₀ hlam
  calc
    lam * (x₀ * Real.exp (lam * (k * h)) - x₀ + x₀ * Real.exp (lam * -(k * h)) - x₀) =
        lam * (x₀ * Real.exp (lam * (k * h)) - x₀ + (x₀ * Real.exp (lam * -(k * h)) - x₀)) := by
      ring
    _ = 2 * x₀ * eLambdaDeriv lam (k * h) := exp_second_diff_eq_eLambdaDeriv x₀ lam (k * h)
    _ = (2 * x₀ / lam * lam) * (eLambdaDeriv lam (k * h) / (k * h) * (k * h)) := by
      rw [div_mul_cancel₀ _ hlam, div_mul_cancel₀ _ hkh]
    _ = lam * (2 * x₀ / lam * (eLambdaDeriv lam (k * h) / (k * h)) * (k * h)) := by ring

/-! ### 3. Weak-Form Relative Error Representation and Printed Denominator Counterexample -/

/-- Decomposition of a symmetric integer interval sum $\sum_{i=-m}^m f(i)$ into the origin term
$f(0)$ and paired positive/negative index terms $\sum_{k=1}^m (f(k) + f(-k))$. -/
theorem sum_Icc_neg_to_pos (m : ℕ) (f : ℤ → ℝ) : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f i =
      f 0 + ∑ k ∈ Finset.Icc 1 m, (f (k : ℤ) + f (-(k : ℤ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc_int : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ))
            (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnot1 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot2 :
        -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hIcc_nat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_nat : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc_int, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih,
      hIcc_nat, Finset.sum_insert hnot_nat]
    ring

/-- Decomposition of the numerator sum $\sum_{i=-m}^m \tilde{y}_i \psi'_i$ for noisy exponential
trajectory samples $\tilde{y}_i = x_0 e^{\lambda i h} + \varepsilon_i$ under antisymmetry of
$\psi'$ on $\{1, \dots, m\}$ and $\psi'_0 = 0$. -/
theorem weak_numerator_sum_eq (m : ℕ) (x₀ lam h : ℝ) (ε psiDeriv : ℤ → ℝ)
    (hpsiDeriv_odd : ∀ k ∈ Finset.Icc 1 m, psiDeriv (-(k : ℤ)) = -psiDeriv (k : ℤ))
    (hpsiDeriv0 : psiDeriv 0 = 0) :
    ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psiDeriv i =
      (lam * x₀) * (∑ k ∈ Finset.Icc 1 m, 2 * (k : ℝ) * h * psiDeriv (k : ℤ)) +
        2 * x₀ * (∑ k ∈ Finset.Icc 1 m, psiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h)) +
        ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psiDeriv i := by
  have hsplit : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psiDeriv i =
        (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), x₀ * Real.exp (lam * (i : ℝ) * h) * psiDeriv i) +
          ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psiDeriv i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, sum_Icc_neg_to_pos m (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * h) * psiDeriv i)]
  have hterm : ∀ k ∈ Finset.Icc 1 m, x₀ * Real.exp (lam * ((k : ℤ) : ℝ) * h) * psiDeriv (k : ℤ) +
            x₀ * Real.exp (lam * Int.cast (-(k : ℤ)) * h) * psiDeriv (-(k : ℤ)) =
          (lam * x₀) * (2 * (k : ℝ) * h * psiDeriv (k : ℤ)) +
            2 * x₀ * (psiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h)) := by
    intro k hk
    rw [hpsiDeriv_odd k hk]; push_cast
    rw [mul_assoc lam (k : ℝ) h, mul_assoc lam (-(k : ℝ)) h, neg_mul (k : ℝ) h]
    have hexp := exp_central_diff_eq_eLambda x₀ lam ((k : ℝ) * h)
    calc
      x₀ * Real.exp (lam * ((k : ℝ) * h)) * psiDeriv (k : ℤ) +
          x₀ * Real.exp (lam * -((k : ℝ) * h)) * -psiDeriv (k : ℤ) =
        (x₀ * Real.exp (lam * ((k : ℝ) * h)) - x₀ * Real.exp (lam * -((k : ℝ) * h))) *
          psiDeriv (k : ℤ) := by ring
      _ = _ := by rw [hexp]; ring
  rw [hpsiDeriv0, mul_zero, zero_add, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- Decomposition of the denominator sum $\sum_{i=-m}^m \tilde{y}_i \psi_i$ for noisy exponential
trajectory samples $\tilde{y}_i = x_0 e^{\lambda i h} + \varepsilon_i$ under symmetry of $\psi$
on $\{1, \dots, m\}$. -/
theorem weak_denominator_sum_eq (m : ℕ) (x₀ lam h : ℝ) (ε psiVal : ℤ → ℝ) (hlam : lam ≠ 0)
    (hpsi_even : ∀ k ∈ Finset.Icc 1 m, psiVal (-(k : ℤ)) = psiVal (k : ℤ)) :
    ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psiVal i =
      x₀ * (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), psiVal i) +
        (2 * x₀ / lam) * (∑ k ∈ Finset.Icc 1 m, psiVal (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) +
        ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psiVal i := by
  have hsplit : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psiVal i =
        x₀ * (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), psiVal i) +
          (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            (x₀ * Real.exp (lam * (i : ℝ) * h) - x₀) * psiVal i) +
          ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psiVal i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, sum_Icc_neg_to_pos m (fun i ↦ (x₀ * Real.exp (lam * (i : ℝ) * h) - x₀) * psiVal i)]
  have hzero : (x₀ * Real.exp (lam * ((0 : ℤ) : ℝ) * h) - x₀) * psiVal 0 = 0 := by simp
  have hterm : ∀ k ∈ Finset.Icc 1 m,
        (x₀ * Real.exp (lam * ((k : ℤ) : ℝ) * h) - x₀) * psiVal (k : ℤ) +
            (x₀ * Real.exp (lam * Int.cast (-(k : ℤ)) * h) - x₀) * psiVal (-(k : ℤ)) =
          (2 * x₀ / lam) * (psiVal (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) := by
    intro k hk
    rw [hpsi_even k hk]; push_cast
    rw [mul_assoc lam (k : ℝ) h, mul_assoc lam (-(k : ℝ)) h, neg_mul (k : ℝ) h]
    have hexp := exp_second_diff_eq_eLambdaDeriv x₀ lam ((k : ℝ) * h)
    apply mul_left_cancel₀ hlam
    calc
      lam * ((x₀ * Real.exp (lam * ((k : ℝ) * h)) - x₀) * psiVal (k : ℤ) +
          (x₀ * Real.exp (lam * -((k : ℝ) * h)) - x₀) * psiVal (k : ℤ)) =
        lam * (x₀ * Real.exp (lam * ((k : ℝ) * h)) - x₀ +
          (x₀ * Real.exp (lam * -((k : ℝ) * h)) - x₀)) * psiVal (k : ℤ) := by ring
      _ = (2 * x₀ / lam * lam) * (psiVal (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) := by
        rw [hexp, div_mul_cancel₀ _ hlam]; ring
      _ = lam * ((2 * x₀ / lam) * (psiVal (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h))) := by ring
  rw [hzero, zero_add, Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- Intermediate weak-form estimator decomposition under symmetry, antisymmetry, vanishing
central derivative, normalization, and first-moment conditions: $\theta^*_{\mathrm{weak}} =
\lambda - R$ where $R$ separates the deterministic truncation sum from standardized noise. -/
theorem thm_weak_form_intermediate (m : ℕ) (x₀ lam h σ : ℝ) (w phi phiDeriv ε : ℤ → ℝ)
    (hlam : lam ≠ 0) (hσ : σ ≠ 0)
    (hw_symm : ∀ k ∈ Finset.Icc 1 m, w (-(k : ℤ)) = w (k : ℤ))
    (hphi_symm : ∀ k ∈ Finset.Icc 1 m, phi (-(k : ℤ)) = phi (k : ℤ))
    (hphiDeriv_asym : ∀ k ∈ Finset.Icc 1 m, phiDeriv (-(k : ℤ)) = -phiDeriv (k : ℤ))
    (hphiDeriv0 : phiDeriv 0 = 0)
    (hsum_psi : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), phi i * w i = 1)
    (hcond4 : ∑ k ∈ Finset.Icc 1 m, 2 * (k : ℝ) * h * psi w phiDeriv (k : ℤ) = -1)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psi w phi i ≠ 0) :
    thetaWeakStar m (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * h) + ε i)
        (psi w phi) (psi w phiDeriv) = lam - ((2 * x₀ / σ) * (∑ k ∈ Finset.Icc 1 m,
              (psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h) +
                psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h))) +
          lam * symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 lam⁻¹)) /
        ((x₀ / σ) * (1 + 2 * lam⁻¹ *
              ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) +
          symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 0)) := by
  have hpsi_even : ∀ k ∈ Finset.Icc 1 m, psi w phi (-(k : ℤ)) = psi w phi (k : ℤ) :=
    fun k hk ↦ by simp only [psi, hw_symm k hk, hphi_symm k hk]
  have hpsiDeriv_odd :
      ∀ k ∈ Finset.Icc 1 m, psi w phiDeriv (-(k : ℤ)) = -psi w phiDeriv (k : ℤ) :=
    fun k hk ↦ by simp only [psi, hw_symm k hk, hphiDeriv_asym k hk, mul_neg]
  have hpsiDeriv0 : psi w phiDeriv 0 = 0 := by simp [psi, hphiDeriv0]
  have hsum_psi' : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), psi w phi i = 1 := by
    rw [← hsum_psi]; exact Finset.sum_congr rfl fun i _ ↦ by simp [psi, mul_comm]
  have hnum_eq := weak_numerator_sum_eq m x₀ lam h ε (psi w phiDeriv) hpsiDeriv_odd hpsiDeriv0
  have hden_eq := weak_denominator_sum_eq m x₀ lam h ε (psi w phi) hlam hpsi_even
  rw [hcond4] at hnum_eq; rw [hsum_psi'] at hden_eq
  have hinner_num :
      lam * symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 lam⁻¹) =
        σ⁻¹ * (lam * (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psi w phi i) +
          ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psi w phiDeriv i) := by
    unfold symmInner psiComb
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hlam]
  have hinner_den : symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 0) =
        σ⁻¹ * ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psi w phi i := by
    unfold symmInner psiComb; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcomb_sum : ∑ k ∈ Finset.Icc 1 m, (psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h) +
            psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) =
        (∑ k ∈ Finset.Icc 1 m, psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h)) +
          ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h) :=
    Finset.sum_add_distrib
  unfold thetaWeakStar; dsimp only; rw [hinner_num, hinner_den, hcomb_sum]
  set S1 := ∑ k ∈ Finset.Icc 1 m, psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h)
  set S2 := ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)
  have hden_scaled : (x₀ / σ) * (1 + 2 * lam⁻¹ * S2) +
        σ⁻¹ * ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ε i * psi w phi i =
      σ⁻¹ * ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psi w phi i := by
    rw [hden_eq]; field_simp [hlam, hσ]
  rw [hden_scaled, div_eq_iff hden, sub_mul, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hden, hnum_eq, hden_eq]
  field_simp [hlam, hσ]; ring

/-- Exact weak-form relative error formula in the $\sigma^{-1}$-normalized denominator form under
symmetry, normalization, first-moment, and hyperbolic cancellation conditions:
$$\frac{\theta^*_{\mathrm{weak}} - \lambda}{\lambda} =
\frac{-\langle \bm{E}, \Psi_{1,\lambda^{-1}} \rangle}{
\frac{x_0}{\sigma}\left(1 + 2\lambda^{-1} \sum_{k=1}^m \psi_k e'_\lambda(kh)\right) +
\langle \bm{E}, \Psi_{1,0} \rangle}.$$ -/
theorem thm_weak_form_error (m : ℕ) (x₀ lam h σ : ℝ) (w phi phiDeriv ε : ℤ → ℝ)
    (hlam : lam ≠ 0) (hσ : σ ≠ 0)
    (hw_symm : ∀ k ∈ Finset.Icc 1 m, w (-(k : ℤ)) = w (k : ℤ))
    (hphi_symm : ∀ k ∈ Finset.Icc 1 m, phi (-(k : ℤ)) = phi (k : ℤ))
    (hphiDeriv_asym : ∀ k ∈ Finset.Icc 1 m, phiDeriv (-(k : ℤ)) = -phiDeriv (k : ℤ))
    (hphiDeriv0 : phiDeriv 0 = 0)
    (hsum_psi : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), phi i * w i = 1)
    (hcond4 : ∑ k ∈ Finset.Icc 1 m, 2 * (k : ℝ) * h * psi w phiDeriv (k : ℤ) = -1)
    (hcond5 : ∑ k ∈ Finset.Icc 1 m, (psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h) +
        psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) = 0)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psi w phi i ≠ 0) :
    (thetaWeakStar m (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * h) + ε i)
        (psi w phi) (psi w phiDeriv) - lam) / lam =
      -symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 lam⁻¹) /
        ((x₀ / σ) * (1 + 2 * lam⁻¹ *
              ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) +
          symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 0)) := by
  have hinter := thm_weak_form_intermediate m x₀ lam h σ w phi phiDeriv ε hlam hσ
      hw_symm hphi_symm hphiDeriv_asym hphiDeriv0 hsum_psi hcond4 hden
  rw [hinter, hcond5, mul_zero, zero_add, sub_sub_cancel_left, ← neg_div,
    div_right_comm, neg_div, mul_div_cancel_left₀ _ hlam]

/-- General center $t^* \in \mathbb{R}$ corollary of the weak-form relative error formula for
samples $\tilde{y}_i = x(t^* + i h) + \varepsilon_i = x(t^*) e^{\lambda i h} + \varepsilon_i$,
replacing $x_0$ by $x(t^*) = x_0 e^{\lambda t^*}$. -/
theorem thm_weak_form_error_centered (m : ℕ) (x₀ lam tStar h σ : ℝ) (w phi phiDeriv ε : ℤ → ℝ)
    (hlam : lam ≠ 0) (hσ : σ ≠ 0)
    (hw_symm : ∀ k ∈ Finset.Icc 1 m, w (-(k : ℤ)) = w (k : ℤ))
    (hphi_symm : ∀ k ∈ Finset.Icc 1 m, phi (-(k : ℤ)) = phi (k : ℤ))
    (hphiDeriv_asym : ∀ k ∈ Finset.Icc 1 m, phiDeriv (-(k : ℤ)) = -phiDeriv (k : ℤ))
    (hphiDeriv0 : phiDeriv 0 = 0)
    (hsum_psi : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), phi i * w i = 1)
    (hcond4 : ∑ k ∈ Finset.Icc 1 m, 2 * (k : ℝ) * h * psi w phiDeriv (k : ℤ) = -1)
    (hcond5 : ∑ k ∈ Finset.Icc 1 m, (psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h) +
        psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) = 0)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (x₀ * Real.exp (lam * (tStar + (i : ℝ) * h)) + ε i) * psi w phi i ≠ 0) :
    (thetaWeakStar m (fun i ↦ x₀ * Real.exp (lam * (tStar + (i : ℝ) * h)) + ε i)
        (psi w phi) (psi w phiDeriv) - lam) / lam =
      -symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 lam⁻¹) /
        (((x₀ * Real.exp (lam * tStar)) / σ) * (1 + 2 * lam⁻¹ *
              ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) +
          symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 0)) := by
  have hexp : (fun i : ℤ ↦ x₀ * Real.exp (lam * (tStar + (i : ℝ) * h)) + ε i) =
      fun i : ℤ ↦ (x₀ * Real.exp (lam * tStar)) * Real.exp (lam * (i : ℝ) * h) + ε i := by
    ext i; rw [mul_add, Real.exp_add, ← mul_assoc x₀, ← mul_assoc lam]
  have hden' : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      ((x₀ * Real.exp (lam * tStar)) * Real.exp (lam * (i : ℝ) * h) + ε i) * psi w phi i ≠ 0 := by
    convert hden using 2 with i; rw [congrFun hexp i]
  rw [hexp]
  exact thm_weak_form_error m (x₀ * Real.exp (lam * tStar)) lam h σ w phi phiDeriv ε hlam hσ
    hw_symm hphi_symm hphiDeriv_asym hphiDeriv0 hsum_psi hcond4 hcond5 hden'

/-- Weak-form relative error formula with $\sigma$ cleared from the denominator:
$$\frac{\theta^*_{\mathrm{weak}} - \lambda}{\lambda} =
\sigma \cdot \frac{-\langle \bm{E}, \Psi_{1,\lambda^{-1}} \rangle}{
x_0\left(1 + 2\lambda^{-1} \sum_{k=1}^m \psi_k e'_\lambda(kh)\right) +
\sigma \langle \bm{E}, \Psi_{1,0} \rangle}.$$ -/
theorem thm_weak_form_error_mul_sigma (m : ℕ) (x₀ lam h σ : ℝ) (w phi phiDeriv ε : ℤ → ℝ)
    (hlam : lam ≠ 0) (hσ : σ ≠ 0)
    (hw_symm : ∀ k ∈ Finset.Icc 1 m, w (-(k : ℤ)) = w (k : ℤ))
    (hphi_symm : ∀ k ∈ Finset.Icc 1 m, phi (-(k : ℤ)) = phi (k : ℤ))
    (hphiDeriv_asym : ∀ k ∈ Finset.Icc 1 m, phiDeriv (-(k : ℤ)) = -phiDeriv (k : ℤ))
    (hphiDeriv0 : phiDeriv 0 = 0)
    (hsum_psi : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), phi i * w i = 1)
    (hcond4 : ∑ k ∈ Finset.Icc 1 m, 2 * (k : ℝ) * h * psi w phiDeriv (k : ℤ) = -1)
    (hcond5 : ∑ k ∈ Finset.Icc 1 m, (psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h) +
        psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) = 0)
    (hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psi w phi i ≠ 0) :
    (thetaWeakStar m (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * h) + ε i)
        (psi w phi) (psi w phiDeriv) - lam) / lam =
      σ * (-symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 lam⁻¹)) /
        (x₀ * (1 + 2 * lam⁻¹ *
              ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) +
          σ * symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 0)) := by
  rw [thm_weak_form_error m x₀ lam h σ w phi phiDeriv ε hlam hσ
    hw_symm hphi_symm hphiDeriv_asym hphiDeriv0 hsum_psi hcond4 hcond5 hden]
  set T := 1 + 2 * lam⁻¹ * ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)
  have hden_eq : x₀ * T +
        σ * symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 0) =
      σ * ((x₀ / σ) * T +
        symmInner m (fun i ↦ σ⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 0)) := by
    rw [mul_add σ, ← mul_assoc σ, mul_div_cancel₀ _ hσ]
  rw [hden_eq, mul_div_mul_left _ _ hσ]

/-- Exact recovery of $\lambda$ by the weak-form estimator in the noiseless regime
($\varepsilon_i = 0$) under the five test-function conditions. -/
theorem thetaWeakStar_eq_lam_of_noiseless (m : ℕ) (x₀ lam h : ℝ) (w phi phiDeriv ε : ℤ → ℝ)
    (hlam : lam ≠ 0)
    (hw_symm : ∀ k ∈ Finset.Icc 1 m, w (-(k : ℤ)) = w (k : ℤ))
    (hphi_symm : ∀ k ∈ Finset.Icc 1 m, phi (-(k : ℤ)) = phi (k : ℤ))
    (hphiDeriv_asym : ∀ k ∈ Finset.Icc 1 m, phiDeriv (-(k : ℤ)) = -phiDeriv (k : ℤ))
    (hphiDeriv0 : phiDeriv 0 = 0)
    (hsum_psi : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), phi i * w i = 1)
    (hcond4 : ∑ k ∈ Finset.Icc 1 m, 2 * (k : ℝ) * h * psi w phiDeriv (k : ℤ) = -1)
    (hcond5 : ∑ k ∈ Finset.Icc 1 m, (psi w phiDeriv (k : ℤ) * eLambda lam ((k : ℝ) * h) +
        psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) = 0)
    (hε : ∀ i, ε i = 0) (hden0 : x₀ * (1 + 2 * lam⁻¹ *
      ∑ k ∈ Finset.Icc 1 m, psi w phi (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) ≠ 0) :
    thetaWeakStar m (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * h) + ε i)
      (psi w phi) (psi w phiDeriv) = lam := by
  have hpsi_even : ∀ k ∈ Finset.Icc 1 m, psi w phi (-(k : ℤ)) = psi w phi (k : ℤ) :=
    fun k hk ↦ by simp only [psi, hw_symm k hk, hphi_symm k hk]
  have hsum_psi' : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), psi w phi i = 1 := by
    rw [← hsum_psi]; exact Finset.sum_congr rfl fun i _ ↦ by simp [psi, mul_comm]
  have hden_eq := weak_denominator_sum_eq m x₀ lam h ε (psi w phi) hlam hpsi_even
  have hden : ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (x₀ * Real.exp (lam * (i : ℝ) * h) + ε i) * psi w phi i ≠ 0 := by
    rw [hden_eq, hsum_psi']; simp only [hε, zero_mul, Finset.sum_const_zero, add_zero]
    convert hden0 using 1; ring
  have hinter := thm_weak_form_intermediate m x₀ lam h 1 w phi phiDeriv ε hlam one_ne_zero
      hw_symm hphi_symm hphiDeriv_asym hphiDeriv0 hsum_psi hcond4 hden
  have hinner0 :
      symmInner m (fun i ↦ (1 : ℝ)⁻¹ * ε i) (psiComb (psi w phi) (psi w phiDeriv) 1 lam⁻¹) = 0 := by
    simp [symmInner, hε]
  rw [hinter, hcond5, hinner0, mul_zero, mul_zero, add_zero, zero_div, sub_zero]

/-- Candidate right-hand side omitting the factor of $\sigma$ multiplying
$\langle \bm{E}, \Psi_{1,0} \rangle$ in the denominator of the cleared-$\sigma$ relative error
expression. -/
noncomputable def weakFormErrorPrintedRHS (m : ℕ) (x₀ lam h σ : ℝ)
    (psiVal psiDeriv E : ℤ → ℝ) : ℝ :=
  σ * (-symmInner m E (psiComb psiVal psiDeriv 1 lam⁻¹)) /
    (x₀ * (1 + 2 * lam⁻¹ * ∑ k ∈ Finset.Icc 1 m, psiVal (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) +
      symmInner m E (psiComb psiVal psiDeriv 1 0))
@[simp, grind =] theorem weakFormErrorPrintedRHS_def (m : ℕ) (x₀ lam h σ : ℝ)
    (psiVal psiDeriv E : ℤ → ℝ) :
    weakFormErrorPrintedRHS m x₀ lam h σ psiVal psiDeriv E =
      σ * (-symmInner m E (psiComb psiVal psiDeriv 1 lam⁻¹)) / (x₀ * (1 + 2 * lam⁻¹ *
            ∑ k ∈ Finset.Icc 1 m, psiVal (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * h)) +
          symmInner m E (psiComb psiVal psiDeriv 1 0)) := by rfl

/-! ### 4. Explicit $m = 1$ Test Function Construction and Smooth Interpolant -/

/-- The explicit $m = 1$ test function evaluation $\phi_i$ on $\{-1, 0, 1\}$ with support length
$S = 2h$:
$$\phi_0 = \frac{1}{w_0}\left(1 - 2\frac{e_\lambda(S/2)}{S e'_\lambda(S/2)}\right), \qquad
\phi_{\pm 1} = \frac{1}{w_1}\frac{e_\lambda(S/2)}{S e'_\lambda(S/2)}.$$ -/
noncomputable def phiL1 (lam S : ℝ) (w : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = 0 then (w 0)⁻¹ * (1 - 2 * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2))))
  else if i = 1 ∨ i = -1 then (w 1)⁻¹ * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2)))
  else 0
theorem phiL1_def (lam S : ℝ) (w : ℤ → ℝ) :
    phiL1 lam S w = fun i ↦
      if i = 0 then (w 0)⁻¹ * (1 - 2 * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2))))
      else if i = 1 ∨ i = -1 then (w 1)⁻¹ * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2)))
      else 0 := by rfl
@[simp, grind =] theorem phiL1_zero (lam S : ℝ) (w : ℤ → ℝ) : phiL1 lam S w 0 =
    (w 0)⁻¹ * (1 - 2 * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2)))) := by simp [phiL1]
@[simp, grind =] theorem phiL1_one (lam S : ℝ) (w : ℤ → ℝ) :
    phiL1 lam S w 1 = (w 1)⁻¹ * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2))) := by
  simp [phiL1]
@[simp, grind =] theorem phiL1_neg_one (lam S : ℝ) (w : ℤ → ℝ) :
    phiL1 lam S w (-1) = (w 1)⁻¹ * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2))) := by
  simp [phiL1]

/-- The explicit $m = 1$ test function derivative evaluation $\phi'_i$ on $\{-1, 0, 1\}$:
$\phi'_0 = 0$, $\phi'_1 = -(w_1 S)^{-1}$, $\phi'_{-1} = (w_1 S)^{-1}$. -/
noncomputable def phiDerivL1 (S : ℝ) (w : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = 1 then -(w 1 * S)⁻¹ else if i = -1 then (w 1 * S)⁻¹ else 0
theorem phiDerivL1_def (S : ℝ) (w : ℤ → ℝ) : phiDerivL1 S w = fun i ↦
    if i = 1 then -(w 1 * S)⁻¹ else if i = -1 then (w 1 * S)⁻¹ else 0 := by rfl
@[simp, grind =] theorem phiDerivL1_zero (S : ℝ) (w : ℤ → ℝ) :
    phiDerivL1 S w 0 = 0 := by simp [phiDerivL1]
@[simp, grind =] theorem phiDerivL1_one (S : ℝ) (w : ℤ → ℝ) :
    phiDerivL1 S w 1 = -(w 1 * S)⁻¹ := by simp [phiDerivL1]
@[simp, grind =] theorem phiDerivL1_neg_one (S : ℝ) (w : ℤ → ℝ) :
    phiDerivL1 S w (-1) = (w 1 * S)⁻¹ := by simp [phiDerivL1]

/-- Helper for expanding a sum over `Finset.Icc (-1 : ℤ) 1` into the three terms at `-1, 0, 1`. -/
theorem sum_Icc_neg_one_one (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) 1, f i = f (-1) + f 0 + f 1 := by
  have h := sum_Icc_neg_to_pos 1 f
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton] at h; linarith

/-- Expansion of `symmInner 1 u v` into its three terms at $-1, 0, 1$. -/
theorem symmInner_one (u v : ℤ → ℝ) :
    symmInner 1 u v = u (-1) * v (-1) + u 0 * v 0 + u 1 * v 1 := by
  unfold symmInner; change ∑ i ∈ Finset.Icc (-1 : ℤ) 1, u i * v i = _
  exact sum_Icc_neg_one_one (fun i ↦ u i * v i)

theorem psi_phiL1_zero (lam S : ℝ) {w : ℤ → ℝ} (hw0 : w 0 ≠ 0) : psi w (phiL1 lam S w) 0 =
    1 - 2 * (eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2))) := by simp [psi, hw0]
theorem psi_phiL1_one (lam S : ℝ) {w : ℤ → ℝ} (hw1 : w 1 ≠ 0) :
    psi w (phiL1 lam S w) 1 = eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2)) := by
  simp [psi, hw1]
theorem psi_phiL1_neg_one (lam S : ℝ) {w : ℤ → ℝ} (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    psi w (phiL1 lam S w) (-1) = eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2)) := by
  simp [psi, hwsym, hw1]
theorem psi_phiDerivL1_zero (S : ℝ) (w : ℤ → ℝ) : psi w (phiDerivL1 S w) 0 = 0 := by simp [psi]
theorem psi_phiDerivL1_one (S : ℝ) {w : ℤ → ℝ} (hw1 : w 1 ≠ 0) :
    psi w (phiDerivL1 S w) 1 = -S⁻¹ := by
  unfold psi; rw [phiDerivL1_one, mul_inv, mul_neg, ← mul_assoc, mul_inv_cancel₀ hw1, one_mul]
theorem psi_phiDerivL1_neg_one (S : ℝ) {w : ℤ → ℝ} (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    psi w (phiDerivL1 S w) (-1) = S⁻¹ := by
  unfold psi; rw [phiDerivL1_neg_one, hwsym, mul_inv, ← mul_assoc, mul_inv_cancel₀ hw1, one_mul]

/-- The weighted test values `psi w (phiL1 lam S w)` are independent of the quadrature weights `w`
whenever $w_0 \ne 0$, $w_1 \ne 0$, and $w_{-1} = w_1$. -/
theorem psi_phiL1_eq_unit (lam S : ℝ) {w : ℤ → ℝ}
    (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    psi w (phiL1 lam S w) = psi (fun _ ↦ 1) (phiL1 lam S (fun _ ↦ 1)) := by
  ext i
  rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1 ∨ (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ -1)) with
    rfl | rfl | rfl | ⟨h0, h1, h2⟩
  · rw [psi_phiL1_neg_one lam S hw1 hwsym, psi_phiL1_neg_one lam S one_ne_zero rfl]
  · rw [psi_phiL1_zero lam S hw0, psi_phiL1_zero lam S one_ne_zero]
  · rw [psi_phiL1_one lam S hw1, psi_phiL1_one lam S one_ne_zero]
  · simp [psi, phiL1, h0, h1, h2]

/-- The weighted test derivative values `psi w (phiDerivL1 S w)` are independent of the quadrature
weights `w` whenever $w_1 \ne 0$ and $w_{-1} = w_1$. -/
theorem psi_phiDerivL1_eq_unit (S : ℝ) {w : ℤ → ℝ} (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    psi w (phiDerivL1 S w) = psi (fun _ ↦ 1) (phiDerivL1 S (fun _ ↦ 1)) := by
  ext i
  rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1 ∨ (i ≠ 1 ∧ i ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h2⟩
  · rw [psi_phiDerivL1_neg_one S hw1 hwsym, psi_phiDerivL1_neg_one S one_ne_zero rfl]
  · simp [psi]
  · rw [psi_phiDerivL1_one S hw1, psi_phiDerivL1_one S one_ne_zero]
  · simp [psi, phiDerivL1, h1, h2]

/-- The explicit $m = 1$ test function pair `(phiL1, phiDerivL1)` with step size $h = S / 2$
satisfies all five conditions of the weak-form error representation theorem. -/
theorem phiL1_satisfies_thm_weak_form (lam S : ℝ) (w : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : 0 < S) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    (∀ k ∈ Finset.Icc (1 : ℕ) 1, w (-(k : ℤ)) = w (k : ℤ)) ∧
    (∀ k ∈ Finset.Icc (1 : ℕ) 1, phiL1 lam S w (-(k : ℤ)) = phiL1 lam S w (k : ℤ)) ∧
    (∀ k ∈ Finset.Icc (1 : ℕ) 1, phiDerivL1 S w (-(k : ℤ)) = -phiDerivL1 S w (k : ℤ)) ∧
    phiDerivL1 S w 0 = 0 ∧ (∑ i ∈ Finset.Icc (-1 : ℤ) 1, phiL1 lam S w i * w i = 1) ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 1, 2 * (k : ℝ) * (S / 2) * psi w (phiDerivL1 S w) (k : ℤ) = -1) ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 1,
      (psi w (phiDerivL1 S w) (k : ℤ) * eLambda lam ((k : ℝ) * (S / 2)) +
        psi w (phiL1 lam S w) (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * (S / 2))) = 0) := by
  have hS_ne : S ≠ 0 := hS.ne'
  have heDeriv_ne : eLambdaDeriv lam (S / 2) ≠ 0 :=
    eLambdaDeriv_ne_zero hlam (div_ne_zero hS_ne two_ne_zero)
  refine ⟨?_, ?_, ?_, phiDerivL1_zero S w, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk; simpa using hwsym
  · intro k hk; simp only [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk; simp [phiL1]
  · intro k hk
    simp only [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk; simp [phiDerivL1]
  · rw [sum_Icc_neg_one_one]
    have hmul : ∀ i : ℤ, phiL1 lam S w i * w i = psi w (phiL1 lam S w) i :=
      fun i ↦ by simp [psi, mul_comm]
    rw [hmul (-1), hmul 0, hmul 1, psi_phiL1_neg_one lam S hw1 hwsym, psi_phiL1_zero lam S hw0,
      psi_phiL1_one lam S hw1]; ring
  · rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.cast_one,
      psi_phiDerivL1_one S hw1]; field_simp [hS_ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.cast_one, one_mul,
      psi_phiDerivL1_one S hw1, psi_phiL1_one lam S hw1]; field_simp [hS_ne, heDeriv_ne]; ring

/-- Existence of a smooth ($C^\infty$) test function $p : \mathbb{R} \to \mathbb{R}$ matching the
explicit $m = 1$ values `phiL1` and derivatives `phiDerivL1` at $\{-S/2, 0, S/2\}$, constructed
as an explicit even quartic polynomial $p(t) = a + b t^2 + c t^4$. -/
theorem exists_smooth_phiL1 (lam S : ℝ) (w : ℤ → ℝ) (hS : 0 < S) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ⊤ p ∧
      p 0 = phiL1 lam S w 0 ∧ p (S / 2) = phiL1 lam S w 1 ∧ p (-(S / 2)) = phiL1 lam S w (-1) ∧
      HasDerivAt p (phiDerivL1 S w 0) 0 ∧ HasDerivAt p (phiDerivL1 S w 1) (S / 2) ∧
      HasDerivAt p (phiDerivL1 S w (-1)) (-(S / 2)) := by
  let h : ℝ := S / 2
  have hh : h ≠ 0 := div_ne_zero hS.ne' two_ne_zero
  let a : ℝ := phiL1 lam S w 0
  let y1 : ℝ := phiL1 lam S w 1
  let d1 : ℝ := phiDerivL1 S w 1
  let b : ℝ := (4 * (y1 - a) - h * d1) / (2 * h ^ 2)
  let c : ℝ := (h * d1 - 2 * (y1 - a)) / (2 * h ^ 4)
  let p : ℝ → ℝ := fun t ↦ a + b * t ^ 2 + c * t ^ 4
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (2 * b * t + 4 * c * t ^ 3) t := by
    intro t
    have h1 := (hasDerivAt_pow 2 t).const_mul b
    have h2 := (hasDerivAt_pow 4 t).const_mul c
    convert ((hasDerivAt_const t a).add h1).add h2 using 1; ring
  refine ⟨p, by dsimp only [p]; fun_prop, by simp [p, a], ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p, b, c, y1, a]; field_simp [hh]; ring
  · rw [phiL1_neg_one, ← phiL1_one]; dsimp only [p, b, c, y1, a]; field_simp [hh]; ring
  · convert hp_deriv 0 using 1; simp [phiDerivL1_zero]
  · convert hp_deriv h using 1; dsimp only [b, c, d1]; field_simp [hh]; ring
  · convert hp_deriv (-h) using 1
    rw [phiDerivL1_neg_one]
    have hd_neg : -d1 = (w 1 * S)⁻¹ := by simp [d1, phiDerivL1_one]
    rw [← hd_neg]; dsimp only [b, c]; field_simp [hh]; ring

/-- Concrete counterexample showing that omitting $\sigma$ before
$\langle \bm{E}, \Psi_{1,0} \rangle$ in the denominator of the cleared-$\sigma$ relative error
expression fails to equal $(\theta^*_{\mathrm{weak}} - \lambda) / \lambda$ at $m = 1$,
$x_0 = 1$, $\lambda = 1$, $h = 1$, $S = 2$, trapezoidal weights $w_{-1} = 1/2, w_0 = 1, w_1 = 1/2$
($\sum_{i=-1}^1 w_i = 2 = S$), $\sigma = 2$, test function `phiL1`, and noise
$E_{-1} = 1$, $E_0 = 1$, $E_1 = 2$, even though all standing and local hypotheses of Theorem 4.2
hold and both denominators are nonzero. -/
theorem thm_weak_form_printed_counterexample :
    let w : ℤ → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else (2 : ℝ)⁻¹
    let phi : ℤ → ℝ := phiL1 1 2 w
    let phiDeriv : ℤ → ℝ := phiDerivL1 2 w
    let E : ℤ → ℝ := fun i ↦ if i = -1 then 1 else if i = 0 then 1 else if i = 1 then 2 else 0
    let ε : ℤ → ℝ := fun i ↦ 2 * E i
    let yTilde : ℤ → ℝ := fun i ↦ 1 * Real.exp (1 * (i : ℝ) * 1) + ε i
    (∀ i ∈ Finset.Icc (-1 : ℤ) 1, 0 < w i) ∧
    (∑ i ∈ Finset.Icc (-1 : ℤ) 1, w i = 2) ∧
    (∀ k ∈ Finset.Icc (1 : ℕ) 1, w (-(k : ℤ)) = w (k : ℤ)) ∧
    (∀ k ∈ Finset.Icc (1 : ℕ) 1, phi (-(k : ℤ)) = phi (k : ℤ)) ∧
    (∀ k ∈ Finset.Icc (1 : ℕ) 1, phiDeriv (-(k : ℤ)) = -phiDeriv (k : ℤ)) ∧ phiDeriv 0 = 0 ∧
    (∑ i ∈ Finset.Icc (-1 : ℤ) 1, phi i * w i = 1) ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 1, 2 * (k : ℝ) * 1 * psi w phiDeriv (k : ℤ) = -1) ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 1, (psi w phiDeriv (k : ℤ) * eLambda 1 ((k : ℝ) * 1) +
        psi w phi (k : ℤ) * eLambdaDeriv 1 ((k : ℝ) * 1)) = 0) ∧
    (∑ i ∈ Finset.Icc (-1 : ℤ) 1, yTilde i * psi w phi i ≠ 0) ∧
    ((1 : ℝ) * (1 + 2 * (1 : ℝ)⁻¹ *
      ∑ k ∈ Finset.Icc (1 : ℕ) 1, psi w phi (k : ℤ) * eLambdaDeriv 1 ((k : ℝ) * 1)) +
      symmInner 1 E (psiComb (psi w phi) (psi w phiDeriv) 1 0) ≠ 0) ∧
    (thetaWeakStar 1 yTilde (psi w phi) (psi w phiDeriv) - 1) / 1 ≠
      weakFormErrorPrintedRHS 1 1 1 1 2 (psi w phi) (psi w phiDeriv) E := by
  let w : ℤ → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else (2 : ℝ)⁻¹
  let E : ℤ → ℝ := fun i ↦ if i = -1 then 1 else if i = 0 then 1 else if i = 1 then 2 else 0
  dsimp only
  have hw0 : w 0 ≠ 0 := by simp [w]
  have hw1 : w 1 ≠ 0 := by norm_num [w]
  have hwsym : w (-1) = w 1 := by norm_num [w]
  have hw_pos : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, 0 < w i := by
    intro i hi; simp only [Finset.mem_Icc] at hi
    rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1) with rfl | rfl | rfl <;> norm_num [w]
  have hw_sum : ∑ i ∈ Finset.Icc (-1 : ℤ) 1, w i = 2 := by
    rw [sum_Icc_neg_one_one]; norm_num [w]
  have hsat := phiL1_satisfies_thm_weak_form 1 2 w one_ne_zero zero_lt_two hw0 hw1 hwsym
  have hhalf : (2 : ℝ) / 2 = 1 := by norm_num
  rcases hsat with ⟨hw, hphi, hphiD, hphiD0, hsum, hcond4, hcond5⟩
  rw [hhalf] at hcond4 hcond5
  have he1_pos : 0 < eLambda 1 1 := by
    have h := eLambda_div_mul_pos (lam := 1) (t := 1) one_ne_zero one_ne_zero
    rwa [mul_one, div_one] at h
  have heD1_pos : 0 < eLambdaDeriv 1 1 :=
    (eLambdaDeriv_pos one_ne_zero one_ne_zero).mpr zero_lt_one
  have hr_pos : 0 < eLambda 1 1 / (2 * eLambdaDeriv 1 1) :=
    div_pos he1_pos (mul_pos zero_lt_two heD1_pos)
  have hinner10 : symmInner 1 E (psiComb (psi w (phiL1 1 2 w))
            (psi w (phiDerivL1 2 w)) 1 0) =
        1 + eLambda 1 1 / (2 * eLambdaDeriv 1 1) := by
    rw [symmInner_one]
    simp only [psiComb_one_zero, E, psi_phiL1_neg_one 1 2 hw1 hwsym,
      psi_phiL1_zero 1 2 hw0, psi_phiL1_one 1 2 hw1]
    rw [hhalf]; norm_num; ring
  have hinner11 : symmInner 1 E (psiComb (psi w (phiL1 1 2 w))
            (psi w (phiDerivL1 2 w)) 1 (1 : ℝ)⁻¹) =
        1 / 2 + eLambda 1 1 / (2 * eLambdaDeriv 1 1) := by
    rw [symmInner_one]
    simp only [psiComb_apply, E, psi_phiL1_neg_one 1 2 hw1 hwsym,
      psi_phiL1_zero 1 2 hw0, psi_phiL1_one 1 2 hw1,
      psi_phiDerivL1_neg_one 2 hw1 hwsym, psi_phiDerivL1_zero 2 w,
      psi_phiDerivL1_one 2 hw1]
    rw [hhalf]; norm_num; ring
  have hdet : (1 : ℝ) * (1 + 2 * (1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (1 : ℕ) 1,
            psi w (phiL1 1 2 w) (k : ℤ) * eLambdaDeriv 1 ((k : ℝ) * 1)) =
        1 + eLambda 1 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.cast_one, one_mul, inv_one,
      psi_phiL1_one 1 2 hw1, hhalf]
    field_simp [heD1_pos.ne']
  have hpsi_even : ∀ k ∈ Finset.Icc (1 : ℕ) 1,
      psi w (phiL1 1 2 w) (-(k : ℤ)) = psi w (phiL1 1 2 w) (k : ℤ) :=
    fun k hk ↦ by simp only [psi, hw k hk, hphi k hk]
  have hsum_psi' : ∑ i ∈ Finset.Icc (-1 : ℤ) 1, psi w (phiL1 1 2 w) i = 1 := by
    convert hsum using 2 with i; simp [psi, mul_comm]
  have hden_val : ∑ i ∈ Finset.Icc (-1 : ℤ) 1, (1 * Real.exp (1 * (i : ℝ) * 1) + 2 * E i) *
            psi w (phiL1 1 2 w) i =
        (1 + eLambda 1 1) + 2 * (1 + eLambda 1 1 / (2 * eLambdaDeriv 1 1)) := by
    have hdeq := weak_denominator_sum_eq 1 1 1 1 (fun i ↦ 2 * E i)
        (psi w (phiL1 1 2 w)) one_ne_zero hpsi_even
    have hε_sum : ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
            (2 * E i) * psi w (phiL1 1 2 w) i = 2 * symmInner 1 E
            (psiComb (psi w (phiL1 1 2 w)) (psi w (phiDerivL1 2 w)) 1 0) := by
      unfold symmInner; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [psiComb]; ring
    change ∑ i ∈ Finset.Icc (-1 : ℤ) 1, _ =
      1 * ∑ i ∈ Finset.Icc (-1 : ℤ) 1, _ +
        2 * 1 / 1 * ∑ k ∈ Finset.Icc (1 : ℕ) 1, _ +
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1, _ at hdeq
    rw [hdeq, hsum_psi', hε_sum, hinner10, Finset.Icc_self, Finset.sum_singleton,
      Nat.cast_one, Nat.cast_one, one_mul, psi_phiL1_one 1 2 hw1, hhalf]
    field_simp [heD1_pos.ne']
  have hden_ne : ∑ i ∈ Finset.Icc (-1 : ℤ) 1, (1 * Real.exp (1 * (i : ℝ) * 1) + 2 * E i) *
          psi w (phiL1 1 2 w) i ≠ 0 := by rw [hden_val]; linarith
  have hden1_pos : 0 < (1 + eLambda 1 1) + 2 * (1 + eLambda 1 1 / (2 * eLambdaDeriv 1 1)) := by
    linarith
  have hden2_pos : 0 < (1 + eLambda 1 1) + (1 + eLambda 1 1 / (2 * eLambdaDeriv 1 1)) := by
    linarith
  have hprinted_den_ne : (1 : ℝ) * (1 + 2 * (1 : ℝ)⁻¹ *
      ∑ k ∈ Finset.Icc (1 : ℕ) 1, psi w (phiL1 1 2 w) (k : ℤ) * eLambdaDeriv 1 ((k : ℝ) * 1)) +
      symmInner 1 E (psiComb (psi w (phiL1 1 2 w)) (psi w (phiDerivL1 2 w)) 1 0) ≠ 0 := by
    rw [hdet, hinner10]; exact hden2_pos.ne'
  refine ⟨hw_pos, hw_sum, hw, hphi, hphiD, hphiD0, hsum, hcond4, hcond5, hden_ne,
    hprinted_den_ne, ?_⟩
  have herr := thm_weak_form_error_mul_sigma 1 1 1 1 2 w (phiL1 1 2 w)
      (phiDerivL1 2 w) (fun i ↦ 2 * E i)
      one_ne_zero two_ne_zero hw hphi hphiD hphiD0 hsum hcond4 hcond5 hden_ne
  have hE_eq : (fun i ↦ (2 : ℝ)⁻¹ * (2 * E i)) = E := by ext i; simp
  rw [hE_eq] at herr; rw [herr, weakFormErrorPrintedRHS_def, hdet, hinner11, hinner10]
  intro heq
  have hnum_neg : (2 : ℝ) * -(1 / 2 + eLambda 1 1 / (2 * eLambdaDeriv 1 1)) ≠ 0 := by linarith
  rw [div_eq_div_iff hden1_pos.ne' hden2_pos.ne'] at heq
  have hden_eq := mul_left_cancel₀ hnum_neg heq
  linarith

end Papers.arxiv_2604_02601
