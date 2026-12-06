module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.FalseThetaFormula
public import Papers.arxiv_2606_11011.QuantumCocycleRegularity

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Strong Quantum Modularity of $\Theta(\tau)$ and Section 6 Adjustments

This module formalizes the boundary weight-$1/2$ slash action on $\mathbb{Q}$, the strong quantum
modularity of $\vartheta_\psi$ under $\Gamma_\theta$ and of $\Theta(\tau) = \vartheta_\psi(2\tau)$
under $\Gamma_\Theta = D^{-1}\Gamma_1(16)D \cap \mathrm{SL}_2(\mathbb{Z})$ (Theorem 3), and the
verified Section 6 discrepancy counterexamples.

## Main declarations

- `Papers.«arxiv-2606.11011».seriesF_neg_one_eq_tsum_psi`,
  `Papers.«arxiv-2606.11011».thetaUpper_eq_cexp_mul_seriesF`,
  `Papers.«arxiv-2606.11011».thetaUpper_eq_cexp_sub_calAEval`:
  bridge between $F(-1, q)$, $\psi$, $A(q)$, and $\Theta(\tau) = \vartheta_\psi(2\tau)$ for
  $q = e^{2\pi i \tau}$ (Eqs. (6.1) and (6.2)).
- `Papers.«arxiv-2606.11011».jHalfLower`, `Papers.«arxiv-2606.11011».halfSlashRat`,
  `Papers.«arxiv-2606.11011».nuTheta`:
  boundary weight-$1/2$ automorphy factor, slash operator on $\mathbb{Q}$, and dilated multiplier.
- `Papers.«arxiv-2606.11011».varthetaPsiRat_sub_slash_eq_rGammaPsi`:
  boundary weight-$1/2$ quantum modularity of $\vartheta_\psi$ on $\mathbb{Q}$ under
  $\Gamma_\theta$ (Eq. (6.4)).
- `Papers.«arxiv-2606.11011».halfSlashRat_varthetaPsiRat_two_mul`:
  slash compatibility under $\tau \mapsto 2\tau$ (Eq. (6.6)).
- `Papers.«arxiv-2606.11011».thetaRat_sub_slash_eq_RDeltaPsi`:
  strong quantum modularity of $\Theta$ on $\mathbb{Q}$ under $\Gamma_\Theta$ (Theorem 3).
- `Papers.«arxiv-2606.11011».RDeltaPsiEightI`,
  `Papers.«arxiv-2606.11011».thetaRat_sub_slash_ne_RDeltaPsiEightI`,
  `Papers.«arxiv-2606.11011».varthetaPsiRat_one`,
  `Papers.«arxiv-2606.11011».not_exists_multiplier_varthetaPsiRat_T`:
  verified counterexamples for the $(8i)^{-1/2}$ normalization and the $T$-multiplier
  discrepancies in Section 6.

## Source correspondence

Corresponds to Section 6 (lines 981--1109) of `ABDGL_joint_final.tex`:
- False theta bridge between $A(q)$, $F(-1, q)$, $\psi$, and $\Theta(\tau)$
  (Eqs. (6.1) and (6.2), lines 981--1028):
  `Papers.«arxiv-2606.11011».seriesF_neg_one_eq_tsum_psi`,
  `Papers.«arxiv-2606.11011».thetaUpper_eq_cexp_mul_seriesF`,
  `Papers.«arxiv-2606.11011».thetaUpper_eq_cexp_sub_calAEval`.
- Boundary quantum modularity of $\vartheta_\psi$ (Eq. (6.4), lines 1061--1067):
  `Papers.«arxiv-2606.11011».varthetaPsiRat_sub_slash_eq_rGammaPsi`.
- Slash compatibility (Eq. (6.6), lines 1092--1097) and Theorem 3 (lines 1080--1109):
  `Papers.«arxiv-2606.11011».halfSlashRat_varthetaPsiRat_two_mul`,
  `Papers.«arxiv-2606.11011».thetaRat_sub_slash_eq_RDeltaPsi` (combined with the regularity
  theorems in `Papers.«arxiv-2606.11011».QuantumCocycleRegularity`).

## Formalization notes

In `arXiv:2606.11011`, Eq. (6.3) defines $\Theta_\psi(z)$ as the bilateral
sum over $r \in \mathbb{Z}$ (which equals twice the unilateral sum over $r \ge 1$), while the
Eichler integrals in lines 1054--1059 and Eq. (6.5) retain the unilateral
normalization $(8i)^{-1/2}$ instead of $(32i)^{-1/2} = (2\sqrt{8i})^{-1}$; see
`Papers.«arxiv-2606.11011».thetaRat_sub_slash_ne_RDeltaPsiEightI`. Moreover, $T \in \Gamma_1(16)$
does not preserve $\vartheta_\psi$ up to a scalar multiplier (see
`Papers.«arxiv-2606.11011».not_exists_multiplier_varthetaPsiRat_T`), whereas conjugation by
$D = \mathrm{diag}(2, 1)$ maps $\Gamma_\Theta$ into $\Gamma_1(16) \cap \Gamma^0(2) \le
\Gamma_\theta$, so Theorem 3 holds on all of $\Gamma_\Theta$ with the
$(32i)^{-1/2}$ normalization and standard cusp exclusion $c\alpha + d \neq 0$.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set
  Topology UpperHalfPlane
open scoped MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

private lemma cpow_neg_half_rot_neg_I {u : ℂ} (hu : 0 < u.im) :
    Complex.exp (-Real.pi * Complex.I / 4) * (-Complex.I * u) ^ (-(1 / 2 : ℂ)) =
      u ^ (-(1 / 2 : ℂ)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hIu0 : -Complex.I * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu0
  have harg_pos : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu.le) fun h ↦ by
    have := Complex.arg_eq_zero_iff.mp h.symm; linarith
  have harg_lt : u.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hu.ne')
  have hlog : Complex.log (-Complex.I * u) = Complex.log u - (Real.pi / 2 : ℝ) * Complex.I := by
    have hexp : Complex.exp (Complex.log u - (Real.pi / 2 : ℝ) * Complex.I) = -Complex.I * u := by
      rw [Complex.exp_sub, Complex.exp_log hu0, Complex.exp_mul_I]; simp [div_I]; ring
    rw [← hexp, Complex.log_exp] <;>
    · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      linarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hIu0, Complex.cpow_def_of_ne_zero hu0, hlog, sub_mul,
    ← Complex.exp_add]; congr 1; push_cast; ring


/-! ### 1. False theta bridge between $A(q)$, $F(-1, q)$, $\psi$, and $\Theta(\tau)$ -/

private lemma norm_exp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * τ = ((2 * Real.pi : ℝ) : ℂ) * (τ * Complex.I) by
      push_cast; ring,
    Complex.norm_exp, Complex.re_ofReal_mul, Complex.mul_I_re, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma psi_four_mul_mod (n : ℕ) :
    psi (4 * n : ℤ) = 0 ∧ psi (4 * n + 1 : ℤ) = (-1 : ℤ) ^ n ∧
      psi (4 * n + 2 : ℤ) = 0 ∧ psi (4 * n + 3 : ℤ) = (-1 : ℤ) ^ n := by
  have hm : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
  have hneg1 : ∀ k : ℕ, (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      by_cases hk : k % 2 = 0
      · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
      · simp [hk, show (k + 1) % 2 = 0 by omega]
  rw [psi_def, psi_def, psi_def, psi_def, hneg1 n]
  rcases hm with h | h
  · have hk : n % 2 = 0 := by omega
    simp only [hk, ↓reduceIte]
    split_ifs <;> omega
  · have hk : n % 2 ≠ 0 := by omega
    simp only [hk, ↓reduceIte]
    split_ifs <;> omega

private lemma tsum_nat_block_four_complex {f : ℕ → ℂ} (hf : Summable f) :
    (∑' r : ℕ, f r) = ∑' n : ℕ, (f (4 * n) + f (4 * n + 1) + f (4 * n + 2) + f (4 * n + 3)) := by
  let e : ℕ × Fin 4 ≃ ℕ :=
    { toFun := fun p ↦ 4 * p.1 + p.2.1
      invFun := fun m ↦ (m / 4, ⟨m % 4, Nat.mod_lt m (by decide)⟩)
      left_inv := fun ⟨n, ⟨a, ha⟩⟩ ↦ by
        ext
        · dsimp; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt ha, add_zero]
        · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      right_inv := fun m ↦ Nat.div_add_mod m 4 }
  have hfe : Summable (fun p : ℕ × Fin 4 ↦ f (e p)) := e.summable_iff.mpr hf
  calc (∑' r : ℕ, f r)
      = ∑' p : ℕ × Fin 4, f (e p) := (e.tsum_eq f).symm
    _ = ∑' n : ℕ, ∑' a : Fin 4, f (e (n, a)) := hfe.tsum_prod' fun _ ↦ Summable.of_finite
    _ = ∑' n : ℕ, ∑ a : Fin 4, f (4 * n + a.1) :=
        tsum_congr fun n ↦ tsum_fintype fun a : Fin 4 ↦ f (e (n, a))
    _ = ∑' n : ℕ, (f (4 * n) + f (4 * n + 1) + f (4 * n + 2) + f (4 * n + 3)) := by
        refine tsum_congr fun n ↦ ?_
        rw [Fin.sum_univ_four]
        change f (4 * n + 0) + f (4 * n + 1) + f (4 * n + 2) + f (4 * n + 3) = _
        rw [add_zero]

/-- Eq. (6.2) relating $F(-1, q)$ to the $\psi$-weighted series:
for any $\lVert q \rVert < 1$,
$F(-1, q) = \sum_{r \ge 0} \psi(r)\, q^{(r^2 - 1)/8}$ (where $(r^2 - 1)/8$ denotes Euclidean
integer division, and $\psi(r) = 0$ whenever $r$ is even). -/
theorem seriesF_neg_one_eq_tsum_psi {q : ℂ} (hq : ‖q‖ < 1) :
    seriesF (-1 : ℂ) q = ∑' r : ℕ, (psi r : ℂ) * q ^ ((r ^ 2 - 1) / 8) := by
  have hs_psi : Summable fun r : ℕ ↦ (psi r : ℂ) * q ^ ((r ^ 2 - 1) / 8) := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (norm_nonneg q) hq) ?_
    rw [Filter.eventually_atTop]
    refine ⟨9, fun r hr ↦ ?_⟩
    have hpsi_bd : ‖(psi r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast (by rw [psi_def]; split_ifs <;> norm_num : |psi r| ≤ 1)
    have h8 : 8 * r ≤ r ^ 2 - 1 := by
      have hsub : 8 * r + 1 ≤ r ^ 2 := by nlinarith
      omega
    have hexp_ge : r ≤ (r ^ 2 - 1) / 8 := by
      have hdiv := Nat.div_le_div_right (c := 8) h8
      rwa [Nat.mul_div_cancel_left r (by decide)] at hdiv
    rw [norm_mul, norm_pow]
    exact (mul_le_mul hpsi_bd (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp_ge)
      (by positivity) (by positivity)).trans_eq (by rw [one_mul])
  rw [seriesF_neg_one_eq_alternating hq, tsum_nat_block_four_complex hs_psi]
  refine tsum_congr fun n ↦ ?_
  rcases psi_four_mul_mod n with ⟨h0, h1, h2, h3⟩
  have he1 : ((4 * n + 1) ^ 2 - 1) / 8 = 2 * n ^ 2 + n := by
    rw [show (4 * n + 1) ^ 2 - 1 = 8 * (2 * n ^ 2 + n) by
      have : (4 * n + 1) ^ 2 = 8 * (2 * n ^ 2 + n) + 1 := by ring
      omega, Nat.mul_div_right _ (by decide)]
  have he3 : ((4 * n + 3) ^ 2 - 1) / 8 = 2 * n ^ 2 + 3 * n + 1 := by
    rw [show (4 * n + 3) ^ 2 - 1 = 8 * (2 * n ^ 2 + 3 * n + 1) by
      have : (4 * n + 3) ^ 2 = 8 * (2 * n ^ 2 + 3 * n + 1) + 1 := by ring
      omega, Nat.mul_div_right _ (by decide)]
  push_cast
  rw [h0, h1, h2, h3, he1, he3]
  simp only [Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [mul_add, mul_one, show 2 * n ^ 2 + 3 * n + 1 = (2 * n ^ 2 + n) + (2 * n + 1) by ring,
    pow_add]; ring

private lemma thetaUpper_term_eq_cexp_mul_psi {τ : ℂ} (r : ℕ) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ * (r : ℂ) ^ 2 / 8) =
      Complex.exp (Real.pi * Complex.I * τ / 4) * ((psi r : ℂ) * q ^ ((r ^ 2 - 1) / 8)) := by
  intro q
  by_cases hpsi0 : psi (r : ℤ) = 0
  · simp [hpsi0]
  · have hmod : (r : ℤ) ^ 2 % 8 = 1 := sq_mod_eight_of_psi_ne_zero hpsi0
    have hr2_ge : 1 ≤ r ^ 2 := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp at hmod
      · exact Nat.one_le_pow 2 r (Nat.pos_of_ne_zero hr0)
    have hnat : 1 + 8 * ((r ^ 2 - 1) / 8) = r ^ 2 := by
      have hdiv_z : ((r : ℤ) ^ 2 - 1) = 8 * (((r : ℤ) ^ 2 - 1) / 8) := by omega
      have hdiv_n : r ^ 2 - 1 = 8 * ((r ^ 2 - 1) / 8) := by zify [hr2_ge]; omega
      omega
    have hr_cast : (1 : ℂ) + 8 * (((r ^ 2 - 1) / 8 : ℕ) : ℂ) = (r : ℂ) ^ 2 := by
      exact_mod_cast hnat
    dsimp only [q]
    rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [← hr_cast]
    ring

/-- Eq. (6.1) relating $\Theta(\tau) = \vartheta_\psi(2\tau)$ to
$F(-1, q)$: for $\mathrm{im}\,\tau > 0$ and $q = e^{2\pi i \tau}$,
$\Theta(\tau) = e^{\pi i \tau / 4} F(-1, q)$. -/
theorem thetaUpper_eq_cexp_mul_seriesF {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    thetaUpper τ = Complex.exp (Real.pi * Complex.I * τ / 4) * seriesF (-1 : ℂ) q := by
  intro q
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  rw [thetaUpper_eq_tsum, seriesF_neg_one_eq_tsum_psi hq, ← tsum_mul_left]
  exact tsum_congr fun r ↦ thetaUpper_term_eq_cexp_mul_psi r

/-- Expression for $\Theta(\tau) = \vartheta_\psi(2\tau)$ in terms of the signed generating
function $A(q)$ (Section 6, line 983): for $\mathrm{im}\,\tau > 0$ and $q = e^{2\pi i \tau}$,
$\Theta(\tau) = \frac{q^{1/8}}{1 - q} - q^{-7/8} (1 + q) A(q)$, where $q^{1/8} = e^{\pi i \tau / 4}$
and $q^{-7/8} = e^{-7\pi i \tau / 4}$. -/
theorem thetaUpper_eq_cexp_sub_calAEval {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    thetaUpper τ = Complex.exp (Real.pi * Complex.I * τ / 4) / (1 - q) -
      Complex.exp (-7 * Real.pi * Complex.I * τ / 4) * (1 + q) * calAEval (-1 : ℂ) q := by
  intro q
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have h1q : 1 + q ≠ 0 := fun h ↦ by
    have hlt := hq; rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := hq; rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hrel : Complex.exp (Real.pi * Complex.I * τ / 4) =
      Complex.exp (-7 * Real.pi * Complex.I * τ / 4) * q := by
    dsimp only [q]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hA := calAEval_neg_one_eq_sub_seriesF hq
  rw [thetaUpper_eq_cexp_mul_seriesF hτ]
  have hsol : seriesF (-1 : ℂ) q = 1 / (1 - q) - (1 + q) / q * calAEval (-1 : ℂ) q := by
    rw [hA, show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
    field_simp [hq0, h1q, h1mq]
    ring
  rw [hsol, mul_sub, mul_one_div, hrel]
  field_simp [hq0]

/-! ### 2. Boundary weight-$1/2$ slash action and quantum modularity on $\mathbb{Q}$ -/

/-- Boundary weight-$1/2$ lower-half-plane automorphy factor
$j_{\mathrm{lower}}(\gamma, \alpha) = \lim_{z \to \alpha,\, \mathrm{im}\,z < 0} (cz + d)^{-1/2}$
for $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ and
$\alpha \in \mathbb{Q}$. -/
@[nolint defsWithUnderscore]
noncomputable def jHalfLower (γ : SL(2, ℤ)) (α : ℚ) : ℂ :=
  let v : ℝ := (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ)
  if v < 0 then
    (if 0 < γ 1 0 then Complex.I else -Complex.I) * ((-v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))
  else (v : ℂ) ^ (-(1 / 2 : ℂ))

/-- Definitional equation for `jHalfLower`. -/
lemma jHalfLower_def (γ : SL(2, ℤ)) (α : ℚ) :
    jHalfLower γ α =
      let v : ℝ := (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ)
      if v < 0 then
        (if 0 < γ 1 0 then Complex.I else -Complex.I) * ((-v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))
      else (v : ℂ) ^ (-(1 / 2 : ℂ)) := by rfl

/-- Boundary weight-$1/2$ slash operator on functions $f : \mathbb{Q} \to \mathbb{C}$:
$(f|_{1/2,\mu}\gamma)(\alpha) = \mu^{-1}\, j_{\mathrm{lower}}(\gamma,\alpha)\,
f(\gamma \cdot \alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def halfSlashRat (f : ℚ → ℂ) (μ : ℂ) (γ : SL(2, ℤ)) (α : ℚ) : ℂ :=
  μ⁻¹ * jHalfLower γ α *
    f (((γ 0 0 : ℚ) * α + (γ 0 1 : ℚ)) / ((γ 1 0 : ℚ) * α + (γ 1 1 : ℚ)))

/-- Definitional equation for `halfSlashRat`. -/
lemma halfSlashRat_def (f : ℚ → ℂ) (μ : ℂ) (γ : SL(2, ℤ)) (α : ℚ) :
    halfSlashRat f μ γ α =
      μ⁻¹ * jHalfLower γ α *
        f (((γ 0 0 : ℚ) * α + (γ 0 1 : ℚ)) / ((γ 1 0 : ℚ) * α + (γ 1 1 : ℚ))) := by rfl

/-- The dilated weight-$3/2$ multiplier $\nu_\Theta(\delta) = \mu_\psi(D \delta D^{-1})$ for
$\delta \in \Gamma_\Theta$. -/
@[nolint defsWithUnderscore]
noncomputable def nuTheta (δ : gammaThetaConj) : ℂ := muPsi (conjByD δ)

/-- Definitional equation for `nuTheta`. -/
lemma nuTheta_def (δ : gammaThetaConj) : nuTheta δ = muPsi (conjByD δ) := by rfl

private lemma cpow_neg_half_rot_pos_I {u : ℂ} (hu : u.im < 0) :
    Complex.exp (Real.pi * Complex.I / 4) * (Complex.I * u) ^ (-(1 / 2 : ℂ)) =
      u ^ (-(1 / 2 : ℂ)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hIu0 : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu0
  have harg_gt : -Real.pi < u.arg := Complex.neg_pi_lt_arg u
  have harg_neg : u.arg < 0 := Complex.arg_neg_iff.mpr hu
  have hlog : Complex.log (Complex.I * u) = Complex.log u + (Real.pi / 2 : ℝ) * Complex.I := by
    have hexp : Complex.exp (Complex.log u + (Real.pi / 2 : ℝ) * Complex.I) = Complex.I * u := by
      rw [Complex.exp_add, Complex.exp_log hu0, Complex.exp_mul_I]; simp; ring
    rw [← hexp, Complex.log_exp] <;>
    · simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      linarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hIu0, Complex.cpow_def_of_ne_zero hu0, hlog, add_mul,
    ← Complex.exp_add]; congr 1; push_cast; ring

private lemma cpow_neg_half_pos_mul_neg_I {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) * (-Complex.I)) ^ (-(1 / 2 : ℂ)) =
      ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I / 4) := by
  have hc0 : (c : ℂ) * (-Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (neg_ne_zero.mpr Complex.I_ne_zero)
  have hlog : Complex.log ((c : ℂ) * (-Complex.I)) =
      (Real.log c : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp ((Real.log c : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        (c : ℂ) * (-Complex.I) := by
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hc, Complex.exp_mul_I]; simp
    rw [← hexp, Complex.log_exp] <;>
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_sub]
      linarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hc0, hlog, sub_mul, Complex.exp_sub,
    show (Real.log c : ℂ) * -(1 / 2 : ℂ) = ((Real.log c * -(1 / 2 : ℝ) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hc,
    div_eq_mul_inv, ← Complex.exp_neg]; congr 2; push_cast; ring

private lemma tendsto_denom_cpow_neg_half_lower {γ : SL(2, ℤ)} {α : ℚ}
    (hv : (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ) ≠ 0) :
    Tendsto (fun z : ℂ ↦ ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)))
      (nhdsWithin (α : ℂ) {z : ℂ | z.im < 0}) (nhds (jHalfLower γ α)) := by
  let v : ℝ := (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ)
  have hv_ne : v ≠ 0 := hv
  have hden_lim : Tendsto (fun z : ℂ ↦ (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))
      (nhdsWithin (α : ℂ) {z : ℂ | z.im < 0}) (nhds (v : ℂ)) := by
    have hcont : Continuous (fun z : ℂ ↦ (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by fun_prop
    have hv_eq : (γ 1 0 : ℂ) * (α : ℂ) + (γ 1 1 : ℂ) = (v : ℂ) := by dsimp [v]; push_cast; rfl
    exact hv_eq ▸ (hcont.tendsto (α : ℂ)).mono_left (nhdsWithin_le_nhds (s := {z : ℂ | z.im < 0}))
  rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
  · have hj_neg : jHalfLower γ α =
        (if 0 < γ 1 0 then Complex.I else -Complex.I) * ((-v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [jHalfLower_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hv_neg).elim
    rw [hj_neg]
    rcases lt_trichotomy (γ 1 0) 0 with hc_neg | hc_zero | hc_pos
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hc_neg.le h).elim]
      have hev : (fun z : ℂ ↦ ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ))) =ᶠ[
          nhdsWithin (α : ℂ) {z : ℂ | z.im < 0}] fun z : ℂ ↦
            Complex.exp (-Real.pi * Complex.I / 4) *
              (-Complex.I * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) ^ (-(1 / 2 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hc_real : (γ 1 0 : ℝ) < 0 := Int.cast_lt_zero.mpr hc_neg
        have hz_neg : z.im < 0 := hz
        refine (cpow_neg_half_rot_neg_I ?_).symm
        simp only [Fin.isValue, Complex.add_im, Complex.mul_im, Complex.intCast_re,
          Complex.intCast_im, zero_mul, add_zero]
        exact mul_pos_of_neg_of_neg hc_real hz_neg
      have hlim_val : Complex.exp (-Real.pi * Complex.I / 4) *
          (-Complex.I * (v : ℂ)) ^ (-(1 / 2 : ℂ)) =
          -Complex.I * ((-v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
        have hv_pos' : 0 < -v := by linarith
        rw [show -Complex.I * (v : ℂ) = ((-v : ℝ) : ℂ) * Complex.I by push_cast; ring,
          cpow_neg_half_pos_mul_I hv_pos', ← mul_assoc,
          Complex.ofReal_cpow hv_pos'.le (-(1 / 2 : ℝ))]
        have hexp_negI : Complex.exp (-Real.pi * Complex.I / 4) *
            Complex.exp (-Real.pi * Complex.I / 4) = -Complex.I := by
          rw [← Complex.exp_add, show -Real.pi * Complex.I / 4 + -Real.pi * Complex.I / 4 =
              ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_div, Real.cos_neg, Real.sin_neg,
            Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp
        rw [mul_right_comm, hexp_negI]; push_cast; rfl
      rw [← hlim_val]
      refine Tendsto.congr' hev.symm ?_
      exact ((_root_.continuousAt_cpow_const (Or.inr (by simp; linarith))).tendsto.comp
        (hden_lim.const_mul (-Complex.I))).const_mul _
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      have hval : (fun z : ℂ ↦ ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ))) =
          fun _ ↦ -Complex.I * ((-v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
        ext z
        have hv_eq : (v : ℂ) = (γ 1 1 : ℂ) := by dsimp [v]; simp [hc_zero]
        rw [hc_zero, Int.cast_zero, zero_mul, zero_add, ← hv_eq,
          Complex.ofReal_cpow_of_nonpos hv_neg.le]
        have hexp_negI : Complex.exp (Real.pi * Complex.I * -(1 / 2 : ℂ)) = -Complex.I := by
          rw [show (Real.pi : ℂ) * Complex.I * -(1 / 2 : ℂ) =
              ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_div, Real.cos_neg, Real.sin_neg,
            Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp
        rw [hexp_negI]; push_cast; ring
      rw [hval]; exact tendsto_const_nhds
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hc_pos).elim]
      have hev : (fun z : ℂ ↦ ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ))) =ᶠ[
          nhdsWithin (α : ℂ) {z : ℂ | z.im < 0}] fun z : ℂ ↦
            Complex.exp (Real.pi * Complex.I / 4) *
              (Complex.I * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) ^ (-(1 / 2 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hc_real : (0 : ℝ) < γ 1 0 := Int.cast_pos.mpr hc_pos
        have hz_neg : z.im < 0 := hz
        refine (cpow_neg_half_rot_pos_I ?_).symm
        simp only [Fin.isValue, Complex.add_im, Complex.mul_im, Complex.intCast_re,
          Complex.intCast_im, zero_mul, add_zero]
        exact mul_neg_of_pos_of_neg hc_real hz_neg
      have hlim_val : Complex.exp (Real.pi * Complex.I / 4) *
          (Complex.I * (v : ℂ)) ^ (-(1 / 2 : ℂ)) =
          Complex.I * ((-v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
        have hv_pos' : 0 < -v := by linarith
        rw [show Complex.I * (v : ℂ) = ((-v : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
          cpow_neg_half_pos_mul_neg_I hv_pos', ← mul_assoc,
          Complex.ofReal_cpow hv_pos'.le (-(1 / 2 : ℝ))]
        have hexp_posI : Complex.exp (Real.pi * Complex.I / 4) *
            Complex.exp (Real.pi * Complex.I / 4) = Complex.I := by
          rw [← Complex.exp_add, show Real.pi * Complex.I / 4 + Real.pi * Complex.I / 4 =
              ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
          simp
        rw [mul_right_comm, hexp_posI]; push_cast; rfl
      rw [← hlim_val]
      refine Tendsto.congr' hev.symm ?_
      exact ((_root_.continuousAt_cpow_const (Or.inr (by simp; linarith))).tendsto.comp
        (hden_lim.const_mul Complex.I)).const_mul _
  · have hj_pos : jHalfLower γ α = (v : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [jHalfLower_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hv_pos.le h).elim
    rw [hj_pos]
    exact (_root_.continuousAt_cpow_const (Or.inl hv_pos)).tendsto.comp hden_lim

/-- Boundary weight-$1/2$ quantum modularity of $\vartheta_\psi$ on $\mathbb{Q}$ under
$\Gamma_\theta$ (away from $\gamma^{-1}(i\infty)$ when $\gamma_{1,0} \neq 0$, and with
$\gamma_{1,1} > 0$ when $\gamma_{1,0} = 0$). -/
theorem varthetaPsiRat_sub_slash_eq_rGammaPsi {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hden : γ 1 0 ≠ 0 ∨ 0 < γ 1 1) {α : ℚ}
    (hα : (γ 1 0 : ℝ) * (α : ℝ) + (γ 1 1 : ℝ) ≠ 0) :
    varthetaPsiRat α - halfSlashRat varthetaPsiRat (muPsi γ) γ α = rGammaPsi γ α := by
  let z : ℝ → ℂ := fun t ↦ (α : ℂ) - (t : ℂ) * Complex.I
  let z' : ℝ → ℂ := fun t ↦
    ((γ 0 0 : ℂ) * z t + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z t + (γ 1 1 : ℂ))
  let β : ℚ := ((γ 0 0 : ℚ) * α + (γ 0 1 : ℚ)) / ((γ 1 0 : ℚ) * α + (γ 1 1 : ℚ))
  let c : ℝ := γ 1 0
  let v : ℝ := c * (α : ℝ) + (γ 1 1 : ℝ)
  have hv : v ≠ 0 := hα
  have hz_cont : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds (α : ℂ)) := by
    have hc_z : Continuous z := by fun_prop
    simpa [z] using (hc_z.tendsto 0).mono_left nhdsWithin_le_nhds
  have hz_cone : Tendsto z (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (α : ℂ) {w : ℂ | w.im < 0 ∧ |w.re - (α : ℝ)| ≤ 1 * (-w.im)}) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hz_cont, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        ⟨by
          dsimp [z]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero, zero_sub, Left.neg_neg_iff]
          exact ht,
        by
          dsimp [z]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
            Complex.I_im, mul_one, sub_self, sub_zero, abs_zero, Complex.mul_im, add_zero, zero_sub,
            neg_neg, one_mul]
          exact ht.le⟩⟩
  have hL1 : Tendsto (fun t : ℝ ↦ eichlerLower (z t)) (nhdsWithin 0 (Ioi 0))
      (nhds (varthetaPsiRat α)) :=
    (tendsto_eichlerLower_cone_rat α one_pos).comp hz_cone
  have hz_low_lim : Tendsto z (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (α : ℂ) {w : ℂ | w.im < 0}) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hz_cont, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        dsimp [z]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_sub, Left.neg_neg_iff]
        exact ht⟩
  have hden_lim : Tendsto (fun t : ℝ ↦ ((γ 1 0 : ℂ) * z t + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (jHalfLower γ α)) :=
    (tendsto_denom_cpow_neg_half_lower hα).comp hz_low_lim
  let K' : ℝ := |c| / |v| + 1
  have hz'_cone : Tendsto z' (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (β : ℂ) {w : ℂ | w.im < 0 ∧ |w.re - (β : ℝ)| ≤ K' * (-w.im)}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc_eq : (γ 1 0 : ℂ) * (α : ℂ) + (γ 1 1 : ℂ) = (v : ℂ) := by
        dsimp [v, c]; push_cast; rfl
      have hβ_c : (β : ℂ) = ((γ 0 0 : ℂ) * (α : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (α : ℂ) + (γ 1 1 : ℂ)) := by dsimp [β]; push_cast; rfl
      have hlim_z' : Tendsto z' (nhdsWithin 0 (Ioi 0))
          (nhds (((γ 0 0 : ℂ) * (α : ℂ) + (γ 0 1 : ℂ)) /
            ((γ 1 0 : ℂ) * (α : ℂ) + (γ 1 1 : ℂ)))) :=
        ((hz_cont.const_mul _).add_const _).div ((hz_cont.const_mul _).add_const _)
          (hc_eq ▸ Complex.ofReal_ne_zero.mpr hv)
      rwa [← hβ_c] at hlim_z'
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Iic_mem_nhds zero_lt_one] with t ht_le ht_pos
      have ht_p : 0 < t := ht_pos
      have hden_ne : (γ 1 0 : ℂ) * z t + (γ 1 1 : ℂ) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [z, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          zero_mul, sub_zero, Complex.sub_re, Complex.ratCast_re, Complex.ofReal_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_one, mul_zero, sub_self,
          Complex.zero_re] at hre
        exact hv (by linear_combination hre)
      have hden_eq : (γ 1 0 : ℂ) * z t + (γ 1 1 : ℂ) = (v : ℂ) - (c * t : ℝ) * Complex.I := by
        apply Complex.ext <;> simp [z, v, c]
      have hdet_c : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
        exact_mod_cast sl_det_one γ
      have hβ_c : (β : ℂ) = ((γ 0 0 : ℂ) * (α : ℂ) + (γ 0 1 : ℂ)) / (v : ℂ) := by
        dsimp [β, v, c]; push_cast; rfl
      have hv_c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
      have hden_c : (v : ℂ) - (c * t : ℝ) * Complex.I ≠ 0 := hden_eq ▸ hden_ne
      have hvc_pos : 0 < v ^ 2 + c ^ 2 * t ^ 2 := by positivity
      have hvc_c : ((v ^ 2 + c ^ 2 * t ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hvc_pos.ne'
      have hsub_eq : z' t - (β : ℂ) =
          (((c * t ^ 2 / (v * (v ^ 2 + c ^ 2 * t ^ 2)) : ℝ) : ℂ)) +
            (((-(t / (v ^ 2 + c ^ 2 * t ^ 2)) : ℝ) : ℂ)) * Complex.I := by
        have h1 : z' t - (β : ℂ) =
            -(t : ℂ) * Complex.I / ((v : ℂ) * ((v : ℂ) - (c * t : ℝ) * Complex.I)) := by
          rw [eq_div_iff (mul_ne_zero hv_c hden_c), hβ_c]
          dsimp [z', z]; rw [hden_eq]
          have hv' : (v : ℂ) = (γ 1 0 : ℂ) * (α : ℂ) + (γ 1 1 : ℂ) := by
            dsimp [v, c]; push_cast; rfl
          have hct : ((c * t : ℝ) : ℂ) = (γ 1 0 : ℂ) * (t : ℂ) := by dsimp [c]; push_cast; rfl
          rw [div_sub_div _ _ hden_c hv_c]
          have hnum : ((γ 0 0 : ℂ) * ((α : ℂ) - (t : ℂ) * Complex.I) + (γ 0 1 : ℂ)) * (v : ℂ) -
              ((v : ℂ) - (c * t : ℝ) * Complex.I) * ((γ 0 0 : ℂ) * (α : ℂ) + (γ 0 1 : ℂ)) =
              -(t : ℂ) * Complex.I := by
            rw [hct, hv']; linear_combination -(t : ℂ) * Complex.I * hdet_c
          rw [hnum, div_mul_eq_mul_div, mul_comm (v : ℂ), mul_div_cancel_right₀ _
            (mul_ne_zero hden_c hv_c)]
        rw [h1, div_eq_iff (mul_ne_zero hv_c hden_c)]
        push_cast
        have hlhs : ((c : ℂ) * (t : ℂ) ^ 2 / ((v : ℂ) * ((v : ℂ) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2)) +
              -((t : ℂ) / ((v : ℂ) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2)) * Complex.I) *
            ((v : ℂ) * ((v : ℂ) - (c : ℂ) * (t : ℂ) * Complex.I)) =
            ((c : ℂ) * (t : ℂ) ^ 2 - (t : ℂ) * (v : ℂ) * Complex.I) *
              ((v : ℂ) - (c : ℂ) * (t : ℂ) * Complex.I) /
              ((v : ℂ) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2) := by
          field_simp [hv_c, hvc_c]; ring
        rw [hlhs, eq_div_iff (by push_cast at hvc_c ⊢; exact hvc_c)]
        norm_cast
        apply Complex.ext <;>
        · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
      have him_eq : (z' t).im = -t / (v ^ 2 + c ^ 2 * t ^ 2) := by
        have h := congrArg Complex.im hsub_eq
        simp only [Complex.sub_im, Complex.ratCast_im, sub_zero, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_add, add_zero] at h
        rw [h, neg_div]
      have hre_eq : (z' t).re - (β : ℝ) = c * t ^ 2 / (v * (v ^ 2 + c ^ 2 * t ^ 2)) := by
        have h := congrArg Complex.re hsub_eq
        simp only [Complex.sub_re, Complex.ratCast_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, add_zero] at h
        exact h
      refine ⟨by rw [him_eq, neg_div, neg_lt_zero]; exact div_pos ht_p hvc_pos, ?_⟩
      rw [hre_eq, him_eq, neg_div, neg_neg, abs_div, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg t), abs_of_pos hvc_pos]
      calc |c| * t ^ 2 / (|v| * (v ^ 2 + c ^ 2 * t ^ 2))
          = (|c| / |v|) * t * (t / (v ^ 2 + c ^ 2 * t ^ 2)) := by
              field_simp [abs_ne_zero.mpr hv, hvc_pos.ne']
        _ ≤ K' * (t / (v ^ 2 + c ^ 2 * t ^ 2)) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left ht_le (by positivity)).trans (by dsimp [K']; linarith))
              (by positivity)
  have hL2 : Tendsto (fun t : ℝ ↦ eichlerLower (z' t)) (nhdsWithin 0 (Ioi 0))
      (nhds (varthetaPsiRat β)) :=
    (tendsto_eichlerLower_cone_rat β (by positivity : 0 < K')).comp hz'_cone
  have hR_lim : Tendsto (fun t : ℝ ↦ rGammaPsi γ (z t)) (nhdsWithin 0 (Ioi 0))
      (nhds (rGammaPsi γ (α : ℂ))) := by
    have hz_cl : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhdsWithin (α : ℂ) {w : ℂ | w.im ≤ 0}) :=
      hz_low_lim.mono_right (nhdsWithin_mono _ fun w (hw : w.im < 0) ↦ le_of_lt hw)
    exact ((continuousOn_rGammaPsi_closedLowerHalfPlane hγ).continuousWithinAt
      (by simp : (α : ℂ).im ≤ 0)).tendsto.comp hz_cl
  have hlhs_lim : Tendsto (fun t : ℝ ↦ eichlerLower (z t) -
      (muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z t + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) * eichlerLower (z' t))
      (nhdsWithin 0 (Ioi 0))
      (nhds (varthetaPsiRat α - halfSlashRat varthetaPsiRat (muPsi γ) γ α)) := by
    rw [halfSlashRat_def]
    exact hL1.sub ((tendsto_const_nhds.mul hden_lim).mul hL2)
  have heq_ray : (fun t : ℝ ↦ eichlerLower (z t) -
        (muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z t + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) * eichlerLower (z' t))
      =ᶠ[nhdsWithin 0 (Ioi 0)] fun t : ℝ ↦ rGammaPsi γ (z t) :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
      eichlerLower_sub_slash_eq_rGammaPsi hγ hden (by
        dsimp [z]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, zero_sub, Left.neg_neg_iff]
        exact ht)
  exact tendsto_nhds_unique (hlhs_lim.congr' heq_ray) hR_lim

/-- Compatibility of the boundary weight-$1/2$ slash actions under $\tau \mapsto 2\tau$
(Eq. (6.6)):
$(\vartheta_\psi|_{1/2,\mu_\psi}(D\delta D^{-1}))(2\alpha) =
(\Theta|_{1/2,\nu_\Theta}\delta)(\alpha)$. -/
theorem halfSlashRat_varthetaPsiRat_two_mul (δ : gammaThetaConj) (α : ℚ) :
    halfSlashRat varthetaPsiRat (muPsi (conjByD δ)) (conjByD δ) (2 * α) =
      halfSlashRat thetaRat (nuTheta δ) δ.1 α := by
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv_z : 2 * (δ.1 1 0 / 2) = δ.1 1 0 := Int.mul_ediv_cancel' (by omega)
  have hdiv_r : (2 : ℝ) * ((δ.1 1 0 / 2 : ℤ) : ℝ) = (δ.1 1 0 : ℝ) := by exact_mod_cast hdiv_z
  have hdiv_q : (2 : ℚ) * ((δ.1 1 0 / 2 : ℤ) : ℚ) = (δ.1 1 0 : ℚ) := by exact_mod_cast hdiv_z
  have hj : jHalfLower (conjByD δ) (2 * α) = jHalfLower δ.1 α := by
    rw [jHalfLower_def, jHalfLower_def]
    simp only [conjByD_apply_one_zero, conjByD_apply_one_one, Rat.cast_mul, Rat.cast_ofNat]
    have hv_eq : ((δ.1 1 0 / 2 : ℤ) : ℝ) * (2 * (α : ℝ)) + (δ.1 1 1 : ℝ) =
        (δ.1 1 0 : ℝ) * (α : ℝ) + (δ.1 1 1 : ℝ) := by linear_combination (α : ℝ) * hdiv_r
    rw [hv_eq]
    by_cases hc : 0 < δ.1 1 0
    · have hc2 : 0 < δ.1 1 0 / 2 := by omega
      simp only [hc, hc2, ↓reduceIte]
    · have hc2 : ¬ 0 < δ.1 1 0 / 2 := by omega
      simp only [hc, hc2, ↓reduceIte]
  have harg : 2 * (((δ.1 0 0 : ℚ) * α + (δ.1 0 1 : ℚ)) / ((δ.1 1 0 : ℚ) * α + (δ.1 1 1 : ℚ))) =
      (((conjByD δ) 0 0 : ℚ) * (2 * α) + ((conjByD δ) 0 1 : ℚ)) /
        (((conjByD δ) 1 0 : ℚ) * (2 * α) + ((conjByD δ) 1 1 : ℚ)) := by
    simp only [conjByD_apply_zero_zero, conjByD_apply_zero_one, conjByD_apply_one_zero,
      conjByD_apply_one_one, Int.cast_mul, Int.cast_ofNat]
    rw [show ((δ.1 1 0 / 2 : ℤ) : ℚ) * (2 * α) + (δ.1 1 1 : ℚ) =
        (δ.1 1 0 : ℚ) * α + (δ.1 1 1 : ℚ) by linear_combination α * hdiv_q]
    ring
  rw [halfSlashRat_def, halfSlashRat_def, nuTheta_def, hj, thetaRat_def, harg]

/-- Strong quantum modularity of $\Theta(\tau) = \vartheta_\psi(2\tau)$ on $\mathbb{Q}$ under
$\Gamma_\Theta = D^{-1}\Gamma_1(16)D \cap \mathrm{SL}_2(\mathbb{Z})$ (Theorem 3):
$\Theta(\alpha) - (\Theta|_{1/2,\nu_\Theta}\delta)(\alpha) = R_{\delta,\psi}(\alpha)$ for every
$\delta \in \Gamma_\Theta$ and $\alpha \in \mathbb{Q}$ with
$\delta_{1,0}\alpha + \delta_{1,1} \neq 0$. -/
theorem thetaRat_sub_slash_eq_RDeltaPsi (δ : gammaThetaConj) {α : ℚ}
    (hα : (δ.1 1 0 : ℝ) * (α : ℝ) + (δ.1 1 1 : ℝ) ≠ 0) :
    thetaRat α - halfSlashRat thetaRat (nuTheta δ) δ.1 α = RDeltaPsi δ α := by
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv_r : (2 : ℝ) * ((δ.1 1 0 / 2 : ℤ) : ℝ) = (δ.1 1 0 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (by omega)
  have hden : (conjByD δ) 1 0 ≠ 0 ∨ 0 < (conjByD δ) 1 1 := by
    by_cases hc : (conjByD δ) 1 0 = 0
    · right
      have hc0 : δ.1 1 0 = 0 := by simp only [conjByD_apply_one_zero] at hc; omega
      have hdet := sl_det_one δ.1; rw [hc0, mul_zero, sub_zero] at hdet
      have hd11 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.1
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩
      · simp [hd]
      · omega
    · exact Or.inl hc
  have hα2 : ((conjByD δ) 1 0 : ℝ) * ((2 * α : ℚ) : ℝ) + ((conjByD δ) 1 1 : ℝ) ≠ 0 := by
    simp only [conjByD_apply_one_zero, conjByD_apply_one_one, Rat.cast_mul, Rat.cast_ofNat]
    intro h0; apply hα; linear_combination h0 - (α : ℝ) * hdiv_r
  have hqm := varthetaPsiRat_sub_slash_eq_rGammaPsi (conjByD_mem_gammaTheta δ) hden hα2
  rw [halfSlashRat_varthetaPsiRat_two_mul] at hqm
  rw [thetaRat_def, RDeltaPsi_def]
  simpa [Rat.cast_mul, Rat.cast_ofNat] using hqm

/-! ### 4. Verified Section 6 discrepancy counterexamples -/

/-- The unadjusted obstruction cocycle $R_{\delta,\psi}^{(8i)}(\tau)$ using the $(8i)^{-1/2}$
prefactor from Eq. (6.5) in `arXiv:2606.11011`, equal to
$2\, R_{\delta,\psi}(\tau)$ when paired with the bilateral shadow $\Theta_\psi$. -/
@[nolint defsWithUnderscore]
noncomputable def RDeltaPsiEightI (δ : gammaThetaConj) (τ : ℂ) : ℂ := 2 * RDeltaPsi δ τ

/-- Definitional equation for `RDeltaPsiEightI`. -/
lemma RDeltaPsiEightI_def (δ : gammaThetaConj) (τ : ℂ) :
    RDeltaPsiEightI δ τ = 2 * RDeltaPsi δ τ := by rfl

private lemma varthetaPsiRat_one_eighth_sum_reduction :
    varthetaPsiRat (1 / 8) =
      ∑ r ∈ Finset.Icc (1 : ℕ) 15,
        (psi (r : ℤ) : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64) := by
  have hden : (1 / 8 : ℚ).den = 8 := by norm_num
  rw [varthetaPsiRat_def, hden, show 16 * 8 = 128 from rfl]
  have hsplit128 (f : ℕ → ℂ) :
      ∑ r ∈ Finset.Icc 1 128, f r = ∑ r ∈ Finset.Icc 1 64, (f r + f (r + 64)) := by
    have hU : Finset.Icc 1 128 = Finset.Icc 1 64 ∪ Finset.Icc 65 128 := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hD : Disjoint (Finset.Icc 1 64) (Finset.Icc 65 128) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hbij : ∑ r ∈ Finset.Icc 65 128, f r = ∑ r ∈ Finset.Icc 1 64, f (r + 64) := by
      refine (Finset.sum_bij (fun r _ ↦ r + 64)
        (fun _ hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 64, by simp only [Finset.mem_Icc] at hb ⊢; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩) (fun _ _ ↦ rfl)).symm
    rw [hU, Finset.sum_union hD, hbij, Finset.sum_add_distrib]
  have hstep1 (r : ℕ) :
      (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) * (r : ℂ) ^ 2 / 16) *
          ((r : ℂ) / (128 : ℂ) - 1 / 2) +
        (psi (r + 64 : ℕ) : ℂ) * Complex.exp
            (2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) * ((r + 64 : ℕ) : ℂ) ^ 2 / 16) *
            (((r + 64 : ℕ) : ℂ) / (128 : ℂ) - 1 / 2) =
        (psi r : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64) *
          ((r : ℂ) / 64 - 1 / 2) := by
    have hpsi : psi ((r + 64 : ℕ) : ℤ) = psi (r : ℤ) := by
      rw [← psi_emod, show (((r + 64 : ℕ) : ℤ)) % 8 = (r : ℤ) % 8 by omega, psi_emod]
    have hexp1 : 2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) * (r : ℂ) ^ 2 / 16 =
        Real.pi * Complex.I * (r : ℂ) ^ 2 / 64 := by push_cast; ring
    have hexp2 : 2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) *
          ((r + 64 : ℕ) : ℂ) ^ 2 / 16 =
        Real.pi * Complex.I * (r : ℂ) ^ 2 / 64 +
          ((r + 32 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hpsi, hexp1, hexp2, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    push_cast; ring
  have hsplit64 (f : ℕ → ℂ) (hf32 : f 32 = 0) (hf64 : f 64 = 0) :
      ∑ r ∈ Finset.Icc 1 64, f r = ∑ r ∈ Finset.Icc 1 31, (f r + f (64 - r)) := by
    have hU : Finset.Icc 1 64 =
        insert 64 (insert 32 (Finset.Icc 1 31 ∪ Finset.Icc 33 63)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
    have hD : Disjoint (Finset.Icc 1 31) (Finset.Icc 33 63) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hbij : ∑ r ∈ Finset.Icc 33 63, f r = ∑ r ∈ Finset.Icc 1 31, f (64 - r) := by
      refine (Finset.sum_bij (fun r _ ↦ 64 - r)
        (fun _ hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun _ hr₁ _ hr₂ h ↦ by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
        (fun b hb ↦ ⟨64 - b, by simp only [Finset.mem_Icc] at hb ⊢; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩) (fun _ _ ↦ rfl)).symm
    rw [hU, Finset.sum_insert (by simp), hf64, zero_add, Finset.sum_insert (by simp), hf32,
      zero_add, Finset.sum_union hD, hbij, Finset.sum_add_distrib]
  have hstep2 (r : ℕ) (hr : r ∈ Finset.Icc 1 31) :
      (psi r : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64) *
          ((r : ℂ) / 64 - 1 / 2) +
        (psi ((64 - r : ℕ) : ℤ) : ℂ) *
            Complex.exp (Real.pi * Complex.I * ((64 - r : ℕ) : ℂ) ^ 2 / 64) *
            (((64 - r : ℕ) : ℂ) / 64 - 1 / 2) =
        2 * ((psi r : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64) *
          ((r : ℂ) / 64 - 1 / 2)) := by
    simp only [Finset.mem_Icc] at hr
    have hpsi : psi ((64 - r : ℕ) : ℤ) = -psi (r : ℤ) := by
      rw [show ((64 - r : ℕ) : ℤ) = 8 * 8 + -(r : ℤ) by omega, ← psi_emod,
        Int.mul_add_emod_self_left, psi_emod, psi_neg]
    have hsub : ((64 - r : ℕ) : ℂ) = 64 - (r : ℂ) := by exact_mod_cast Nat.cast_sub (by omega)
    have hexp : Real.pi * Complex.I * (64 - (r : ℂ)) ^ 2 / 64 =
        Real.pi * Complex.I * (r : ℂ) ^ 2 / 64 +
          ((32 - r : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show ((32 - r : ℕ) : ℂ) = 32 - (r : ℂ) by exact_mod_cast Nat.cast_sub (by omega)]
      ring
    rw [hpsi, hsub, hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    push_cast; ring
  have hsplit31 (f : ℕ → ℂ) (hf16 : f 16 = 0) :
      ∑ r ∈ Finset.Icc 1 31, 2 * f r = ∑ r ∈ Finset.Icc 1 15, 2 * (f r + f (32 - r)) := by
    have hU : Finset.Icc 1 31 = insert 16 (Finset.Icc 1 15 ∪ Finset.Icc 17 31) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
    have hD : Disjoint (Finset.Icc 1 15) (Finset.Icc 17 31) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hbij : ∑ r ∈ Finset.Icc 17 31, 2 * f r = ∑ r ∈ Finset.Icc 1 15, 2 * f (32 - r) := by
      refine (Finset.sum_bij (fun r _ ↦ 32 - r)
        (fun _ hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun _ hr₁ _ hr₂ h ↦ by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
        (fun b hb ↦ ⟨32 - b, by simp only [Finset.mem_Icc] at hb ⊢; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩) (fun _ _ ↦ rfl)).symm
    rw [hU, Finset.sum_insert (by simp), hf16, mul_zero, zero_add, Finset.sum_union hD, hbij,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hstep3 (r : ℕ) (hr : r ∈ Finset.Icc 1 15) :
      -(2 * ((psi r : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64) *
          ((r : ℂ) / 64 - 1 / 2) +
        (psi ((32 - r : ℕ) : ℤ) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ((32 - r : ℕ) : ℂ) ^ 2 / 64) *
          (((32 - r : ℕ) : ℂ) / 64 - 1 / 2))) =
      (psi r : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64) := by
    simp only [Finset.mem_Icc] at hr
    by_cases heven : r % 2 = 0
    · have h1 : psi (r : ℤ) = 0 := by
        rw [psi_def]; have : (r : ℤ) % 8 = 0 ∨ (r : ℤ) % 8 = 2 ∨ (r : ℤ) % 8 = 4 ∨
          (r : ℤ) % 8 = 6 := by omega
        rcases this with h | h | h | h <;> simp [h]
      have h2 : psi ((32 - r : ℕ) : ℤ) = 0 := by
        rw [psi_def]; have : ((32 - r : ℕ) : ℤ) % 8 = 0 ∨ ((32 - r : ℕ) : ℤ) % 8 = 2 ∨
          ((32 - r : ℕ) : ℤ) % 8 = 4 ∨ ((32 - r : ℕ) : ℤ) % 8 = 6 := by omega
        rcases this with h | h | h | h <;> simp [h]
      simp [h1, h2]
    · have hpsi2 : psi ((32 - r : ℕ) : ℤ) = -psi (r : ℤ) := by
        rw [show ((32 - r : ℕ) : ℤ) = 8 * 4 + -(r : ℤ) by omega, ← psi_emod,
          Int.mul_add_emod_self_left, psi_emod, psi_neg]
      have hsub : ((32 - r : ℕ) : ℂ) = 32 - (r : ℂ) := by exact_mod_cast Nat.cast_sub (by omega)
      let k : ℕ := (15 - r) / 2
      have hk : (16 : ℂ) - (r : ℂ) = 2 * (k : ℂ) + 1 := by
        have h16 : ((16 - r : ℕ) : ℂ) = (16 : ℂ) - (r : ℂ) := by
          rw [Nat.cast_sub (by omega : r ≤ 16)]; push_cast; rfl
        rw [← h16, show 16 - r = 2 * k + 1 by omega]; push_cast; ring
      have hexp : Real.pi * Complex.I * (32 - (r : ℂ)) ^ 2 / 64 =
          Real.pi * Complex.I * (r : ℂ) ^ 2 / 64 + Real.pi * Complex.I +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc Real.pi * Complex.I * (32 - (r : ℂ)) ^ 2 / 64
            = Real.pi * Complex.I * (r : ℂ) ^ 2 / 64 +
                ((16 : ℂ) - (r : ℂ)) * (Real.pi * Complex.I) := by ring
          _ = Real.pi * Complex.I * (r : ℂ) ^ 2 / 64 +
                (2 * (k : ℂ) + 1) * (Real.pi * Complex.I) := by rw [hk]
          _ = _ := by ring
      rw [hpsi2, hsub, hexp, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_nat_mul_two_pi_mul_I, mul_one]; push_cast; ring
  rw [hsplit128]
  rw [Finset.sum_congr rfl fun r _ ↦ by simpa only [Nat.cast_ofNat] using hstep1 r]
  rw [hsplit64 _ (by simp [psi_def]) (by simp [psi_def]), Finset.sum_congr rfl hstep2]
  rw [hsplit31 _ (by simp [psi_def]), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r hr ↦ hstep3 r hr

private lemma varthetaPsiRat_one_eighth_re_add_im_pos :
    0 < (varthetaPsiRat (1 / 8)).re + (varthetaPsiRat (1 / 8)).im := by
  rw [varthetaPsiRat_one_eighth_sum_reduction]
  have hsum15 (f : ℕ → ℂ) : ∑ r ∈ Finset.Icc 1 15, f r =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
        f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
    simp only [show Finset.Icc 1 15 = (Finset.range 16).erase 0 by decide,
      Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by norm_num : 0 < 16)),
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hsum15_app := hsum15 (fun r : ℕ ↦
    (psi (r : ℤ) : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64))
  rw [hsum15_app]
  have hval (r : ℕ) (θ : ℝ) (hθ : Real.pi * Complex.I * (r : ℂ) ^ 2 / 64 = (θ : ℂ) * Complex.I) :
      ((psi (r : ℤ) : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64)).re =
          (psi (r : ℤ) : ℝ) * Real.cos θ ∧
        ((psi (r : ℤ) : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64)).im =
          (psi (r : ℤ) : ℝ) * Real.sin θ := by
    rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      sub_zero, add_zero, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero]
    exact ⟨by simp, by simp⟩
  have h0 (r : ℕ) (hpsi : psi (r : ℤ) = 0) :
      ((psi (r : ℤ) : ℂ) * Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 / 64)) = 0 := by
    simp [hpsi]
  rw [h0 2 (by simp [psi_def]), h0 4 (by simp [psi_def]), h0 6 (by simp [psi_def]),
    h0 8 (by simp [psi_def]), h0 10 (by simp [psi_def]), h0 12 (by simp [psi_def]),
    h0 14 (by simp [psi_def])]
  have hv1 := hval 1 (Real.pi / 64) (by push_cast; ring)
  have hv3 := hval 3 (9 * Real.pi / 64) (by push_cast; ring)
  have hv5 := hval 5 (25 * Real.pi / 64) (by push_cast; ring)
  have hv7 := hval 7 (49 * Real.pi / 64) (by push_cast; ring)
  have hv9 := hval 9 (81 * Real.pi / 64) (by push_cast; ring)
  have hv11 := hval 11 (121 * Real.pi / 64) (by push_cast; ring)
  have hv13 := hval 13 (169 * Real.pi / 64) (by push_cast; ring)
  have hv15 := hval 15 (225 * Real.pi / 64) (by push_cast; ring)
  simp only [Complex.add_re, Complex.add_im, add_zero, hv1.1, hv1.2, hv3.1, hv3.2, hv5.1, hv5.2,
    hv7.1, hv7.2, hv9.1, hv9.2, hv11.1, hv11.2, hv13.1, hv13.2, hv15.1, hv15.2]
  have hps : psi ((1 : ℕ) : ℤ) = 1 ∧ psi ((3 : ℕ) : ℤ) = 1 ∧ psi ((5 : ℕ) : ℤ) = -1 ∧
      psi ((7 : ℕ) : ℤ) = -1 ∧ psi ((9 : ℕ) : ℤ) = 1 ∧ psi ((11 : ℕ) : ℤ) = 1 ∧
      psi ((13 : ℕ) : ℤ) = -1 ∧ psi ((15 : ℕ) : ℤ) = -1 := by simp [psi_def]
  rw [hps.1, hps.2.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2.1, hps.2.2.2.2.2.1, hps.2.2.2.2.2.2.1,
    hps.2.2.2.2.2.2.2]
  have h81 : Real.cos (81 * Real.pi / 64) + Real.sin (81 * Real.pi / 64) =
      Real.cos (49 * Real.pi / 64) - Real.sin (49 * Real.pi / 64) := by
    rw [show (81 * Real.pi / 64 : ℝ) = 49 * Real.pi / 64 + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have h121 : Real.cos (121 * Real.pi / 64) + Real.sin (121 * Real.pi / 64) =
      Real.sin (25 * Real.pi / 64) - Real.cos (25 * Real.pi / 64) := by
    rw [show (121 * Real.pi / 64 : ℝ) = (25 * Real.pi / 64 + Real.pi / 2) + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have h169 : Real.cos (169 * Real.pi / 64) + Real.sin (169 * Real.pi / 64) =
      Real.cos (9 * Real.pi / 64) - Real.sin (9 * Real.pi / 64) := by
    rw [show (169 * Real.pi / 64 : ℝ) = (9 * Real.pi / 64 + Real.pi / 2) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    ring
  have h225 : Real.cos (225 * Real.pi / 64) + Real.sin (225 * Real.pi / 64) =
      Real.sin (Real.pi / 64) - Real.cos (Real.pi / 64) := by
    rw [show (225 * Real.pi / 64 : ℝ) = ((Real.pi / 64 + Real.pi / 2) + Real.pi) + 2 * Real.pi
        by ring, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  have h25 : Real.cos (25 * Real.pi / 64) = Real.sin (7 * Real.pi / 64) := by
    rw [show (25 * Real.pi / 64 : ℝ) = Real.pi / 2 - 7 * Real.pi / 64 by ring,
      Real.cos_pi_div_two_sub]
  have h49 : Real.sin (49 * Real.pi / 64) = Real.sin (15 * Real.pi / 64) := by
    rw [show (49 * Real.pi / 64 : ℝ) = Real.pi - 15 * Real.pi / 64 by ring, Real.sin_pi_sub]
  have hcos_lb : (0.85 : ℝ) < Real.cos (Real.pi / 64) := by
    have hle : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 64) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_six] at hle
    have hsq3 : (1.7 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsin9_lb : (9 : ℝ) / 32 ≤ Real.sin (9 * Real.pi / 64) := by
    have h := Real.mul_le_sin (by positivity : 0 ≤ 9 * Real.pi / 64) (by linarith [Real.pi_pos])
    exact le_trans (le_of_eq (by field_simp [Real.pi_ne_zero]; ring)) h
  have hsin7_ub : Real.sin (7 * Real.pi / 64) ≤ 7 * 3.15 / 64 :=
    (Real.sin_le (by positivity)).trans (by linarith [Real.pi_lt_d2])
  have hsin15_ub : Real.sin (15 * Real.pi / 64) ≤ 15 * 3.15 / 64 :=
    (Real.sin_le (by positivity)).trans (by linarith [Real.pi_lt_d2])
  push_cast; linarith

/-- Verified Section 6 discrepancy witness for the $(8i)^{-1/2}$ normalization in
Eq. (6.5) of `arXiv:2606.11011`: at
$\delta = \begin{pmatrix} 1 & 0 \\ 32 & 1 \end{pmatrix} \in \Gamma_\Theta$ and
$\alpha = -1/16$, the bilateral shadow requires `RDeltaPsi` rather than
`RDeltaPsiEightI = 2 * RDeltaPsi`. -/
theorem thetaRat_sub_slash_ne_RDeltaPsiEightI :
    ∃ δ : gammaThetaConj, δ.1.1 = !![1, 0; 32, 1] ∧
      ((δ.1 1 0 : ℝ) * ((-1 / 16 : ℚ) : ℝ) + (δ.1 1 1 : ℝ) ≠ 0) ∧
      thetaRat (-1 / 16) - halfSlashRat thetaRat (nuTheta δ) δ.1 (-1 / 16) ≠
        RDeltaPsiEightI δ (-1 / 16 : ℚ) := by
  let δ₀ : SL(2, ℤ) := ⟨!![1, 0; 32, 1], by decide⟩
  have hδ₀ : δ₀ ∈ gammaThetaConj := by rw [mem_gammaThetaConj_iff]; decide
  let δ : gammaThetaConj := ⟨δ₀, hδ₀⟩
  have hδ10 : δ.1 1 0 = 32 := rfl
  have hδ11 : δ.1 1 1 = 1 := rfl
  have hδ00 : δ.1 0 0 = 1 := rfl
  have hδ01 : δ.1 0 1 = 0 := rfl
  have hα : (δ.1 1 0 : ℝ) * ((-1 / 16 : ℚ) : ℝ) + (δ.1 1 1 : ℝ) ≠ 0 := by
    rw [hδ10, hδ11]; push_cast; norm_num
  refine ⟨δ, rfl, hα, fun hbad ↦ ?_⟩
  have hqm := thetaRat_sub_slash_eq_RDeltaPsi δ hα
  rw [hqm, RDeltaPsiEightI_def] at hbad
  have hR0 : RDeltaPsi δ (-1 / 16 : ℚ) = 0 := by linear_combination -hbad
  have hnu : nuTheta δ = 1 := by
    rw [nuTheta_def]
    let γ : SL(2, ℤ) := conjByD δ
    have hγ10 : γ 1 0 = 16 := by simp [γ, hδ10]
    have hγ11 : γ 1 1 = 1 := by simp [γ, hδ11]
    have hγ00 : γ 0 0 = 1 := by simp [γ, hδ00]
    have hγ01 : γ 0 1 = 0 := by simp [γ, hδ01]
    have hsmul_I : ((γ • UpperHalfPlane.I : ℍ) : ℂ) = -1 / (Complex.I - 16) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_I]
      simp only [eq_intCast, hγ00, hγ01, hγ10, hγ11, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
      push_cast
      have hne1 : 16 * Complex.I + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this
      have hne2 : Complex.I - 16 ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this
      rw [div_eq_div_iff hne1 hne2]; linear_combination Complex.I_sq
    have hshift8 : thetaShadowPsi (Complex.I - 16) = thetaShadowPsi Complex.I := by
      have hstep (k : ℕ) : ∀ z : ℂ, thetaShadowPsi (z + 2 * (k : ℂ)) =
          (Complex.exp (Real.pi * Complex.I / 4)) ^ k * thetaShadowPsi z := by
        induction k with
        | zero => intro z; simp
        | succ k ih =>
          intro z
          rw [show z + 2 * ((k + 1 : ℕ) : ℂ) = (z + 2 * (k : ℂ)) + 2 by push_cast; ring,
            thetaShadowPsi_add_two, ih z, pow_succ]; ring
      have h16 := hstep 8 (Complex.I - 16)
      have hexp8 : (Complex.exp (Real.pi * Complex.I / 4)) ^ 8 = 1 := by
        rw [← Complex.exp_nat_mul, show ((8 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) =
            ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [show Complex.I - 16 + 2 * ((8 : ℕ) : ℂ) = Complex.I by push_cast; ring, hexp8,
        one_mul] at h16
      exact h16.symm
    have hden_eq : UpperHalfPlane.denom γ UpperHalfPlane.I = -Complex.I * (Complex.I - 16) := by
      rw [ModularGroup.denom_apply, UpperHalfPlane.coe_I, hγ10, hγ11]
      push_cast; linear_combination Complex.I_sq
    have hθ_direct : thetaShadowPsi ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
        (UpperHalfPlane.denom γ UpperHalfPlane.I) ^ (3 / 2 : ℂ) * thetaShadowPsi Complex.I := by
      rw [hsmul_I, thetaShadowPsi_S (by simp : 0 < (Complex.I - 16).im), hden_eq, hshift8]
    have hθ_smul := thetaShadowPsi_smul (conjByD_mem_gammaTheta δ) UpperHalfPlane.I
    rw [UpperHalfPlane.coe_I] at hθ_smul
    have hden0 : (UpperHalfPlane.denom γ UpperHalfPlane.I) ^ (3 / 2 : ℂ) ≠ 0 :=
      (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
        (UpperHalfPlane.denom_ne_zero γ UpperHalfPlane.I)
    have hdiff : (muPsi γ - 1) * ((UpperHalfPlane.denom γ UpperHalfPlane.I) ^ (3 / 2 : ℂ) *
        thetaShadowPsi Complex.I) = 0 := by
      change thetaShadowPsi ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
        muPsi γ * (UpperHalfPlane.denom γ UpperHalfPlane.I) ^ (3 / 2 : ℂ) *
          thetaShadowPsi Complex.I at hθ_smul
      linear_combination hθ_direct - hθ_smul
    rcases mul_eq_zero.mp hdiff with h | h
    · exact sub_eq_zero.mp h
    · exfalso; rcases mul_eq_zero.mp h with h1 | h2
      · exact hden0 h1
      · exact thetaShadowPsi_I_ne_zero h2
  have hj_val : jHalfLower δ.1 (-1 / 16) = Complex.I := by
    rw [jHalfLower_def, hδ10, hδ11]
    dsimp only
    have hv_val : ((32 : ℤ) : ℝ) * ((-1 / 16 : ℚ) : ℝ) + ((1 : ℤ) : ℝ) = -1 := by
      push_cast; norm_num
    rw [hv_val, ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim]
    simp
  have hact : ((δ.1 0 0 : ℚ) * (-1 / 16 : ℚ) + (δ.1 0 1 : ℚ)) /
      ((δ.1 1 0 : ℚ) * (-1 / 16 : ℚ) + (δ.1 1 1 : ℚ)) = (1 / 16 : ℚ) := by
    rw [hδ00, hδ01, hδ10, hδ11]; norm_num
  have hR_val : RDeltaPsi δ (-1 / 16 : ℚ) =
      starRingEnd ℂ (varthetaPsiRat (1 / 8)) - Complex.I * varthetaPsiRat (1 / 8) := by
    rw [← hqm, thetaRat_def, halfSlashRat_def, hnu, inv_one, one_mul, hj_val, hact, thetaRat_def,
      show 2 * (-1 / 16 : ℚ) = -(1 / 8 : ℚ) by norm_num,
      show 2 * (1 / 16 : ℚ) = (1 / 8 : ℚ) by norm_num, varthetaPsiRat_neg]
  rw [hR0] at hR_val
  have hre : 0 = (starRingEnd ℂ (varthetaPsiRat (1 / 8)) -
      Complex.I * varthetaPsiRat (1 / 8)).re := congrArg Complex.re hR_val
  simp only [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, sub_neg_eq_add] at hre
  linarith [varthetaPsiRat_one_eighth_re_add_im_pos]

/-- Exact value of $\vartheta_\psi$ at $\alpha = 1$:
$\vartheta_\psi(1) = \frac{1}{2} e^{\pi i / 8}$. -/
theorem varthetaPsiRat_one : varthetaPsiRat 1 = Complex.exp (Real.pi * Complex.I / 8) / 2 := by
  have hden : (1 : ℚ).den = 1 := rfl
  rw [varthetaPsiRat_def, hden, show 16 * 1 = 16 from rfl]
  have hsum16 (f : ℕ → ℂ) : ∑ r ∈ Finset.Icc 1 16, f r =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
        f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
    simp only [show Finset.Icc 1 16 = (Finset.range 17).erase 0 by decide,
      Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by norm_num : 0 < 17)),
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsum16]
  have he (r : ℕ) (k : ℤ) (hr : (r : ℤ) ^ 2 = 16 * k + 1) :
      (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((1 : ℚ) : ℂ) * (r : ℂ) ^ 2 / 16) *
          ((r : ℂ) / ((16 : ℕ) : ℂ) - 1 / 2) =
        (psi r : ℂ) * Complex.exp (Real.pi * Complex.I / 8) * ((r : ℂ) / 16 - 1 / 2) := by
    have hrc : (r : ℂ) ^ 2 = 16 * (k : ℂ) + 1 := by exact_mod_cast hr
    have hexp : 2 * Real.pi * Complex.I * ((1 : ℚ) : ℂ) * (r : ℂ) ^ 2 / 16 =
        Real.pi * Complex.I / 8 + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hrc]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; push_cast; rfl
  have ho (r : ℕ) (k : ℤ) (hr : (r : ℤ) ^ 2 = 16 * k + 9) :
      (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((1 : ℚ) : ℂ) * (r : ℂ) ^ 2 / 16) *
          ((r : ℂ) / ((16 : ℕ) : ℂ) - 1 / 2) =
        -(psi r : ℂ) * Complex.exp (Real.pi * Complex.I / 8) * ((r : ℂ) / 16 - 1 / 2) := by
    have hrc : (r : ℂ) ^ 2 = 16 * (k : ℂ) + 9 := by exact_mod_cast hr
    have hexp : 2 * Real.pi * Complex.I * ((1 : ℚ) : ℂ) * (r : ℂ) ^ 2 / 16 =
        Real.pi * Complex.I / 8 + Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hrc]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]; push_cast; ring
  have h0 (r : ℕ) (hpsi : psi (r : ℤ) = 0) :
      (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((1 : ℚ) : ℂ) * (r : ℂ) ^ 2 / 16) *
          ((r : ℂ) / ((16 : ℕ) : ℂ) - 1 / 2) = 0 := by simp [hpsi]
  rw [he 1 0 (by norm_num), h0 2 (by simp [psi_def]), ho 3 0 (by norm_num),
    h0 4 (by simp [psi_def]), ho 5 1 (by norm_num), h0 6 (by simp [psi_def]),
    he 7 3 (by norm_num), h0 8 (by simp [psi_def]), he 9 5 (by norm_num),
    h0 10 (by simp [psi_def]), ho 11 7 (by norm_num), h0 12 (by simp [psi_def]),
    ho 13 10 (by norm_num), h0 14 (by simp [psi_def]), he 15 14 (by norm_num),
    h0 16 (by simp [psi_def])]
  have hps : psi ((1 : ℕ) : ℤ) = 1 ∧ psi ((3 : ℕ) : ℤ) = 1 ∧ psi ((5 : ℕ) : ℤ) = -1 ∧
      psi ((7 : ℕ) : ℤ) = -1 ∧ psi ((9 : ℕ) : ℤ) = 1 ∧ psi ((11 : ℕ) : ℤ) = 1 ∧
      psi ((13 : ℕ) : ℤ) = -1 ∧ psi ((15 : ℕ) : ℤ) = -1 := by
    simp [psi_def]
  rw [hps.1, hps.2.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2.1, hps.2.2.2.2.2.1, hps.2.2.2.2.2.2.1,
    hps.2.2.2.2.2.2.2]
  push_cast; ring

/-- Non-modularity counterexample for $T \in \Gamma_1(16)$: there is no constant $c \in \mathbb{C}$
satisfying $\vartheta_\psi(\alpha + 1) = c\,\vartheta_\psi(\alpha)$ for all $\alpha \in \mathbb{Q}$.
-/
theorem not_exists_multiplier_varthetaPsiRat_T :
    ¬ ∃ c : ℂ, ∀ α : ℚ, varthetaPsiRat (α + 1) = c * varthetaPsiRat α := by
  rintro ⟨c, hc⟩
  have h1 : c = Complex.exp (Real.pi * Complex.I / 8) / 2 := by
    have h0 := hc 0; simp [varthetaPsiRat_one] at h0; exact h0.symm
  have h2 : varthetaPsiRat 2 = c * varthetaPsiRat 1 := by
    simpa [one_add_one_eq_two] using hc 1
  have h2' : varthetaPsiRat 2 = Complex.exp (Real.pi * Complex.I / 4) := by
    simpa using varthetaPsiRat_add_two 0
  have h2c : Complex.exp (Real.pi * Complex.I / 4) =
      Complex.exp (Real.pi * Complex.I / 4) / 4 := by
    have hsq : Complex.exp (Real.pi * Complex.I / 8) * Complex.exp (Real.pi * Complex.I / 8) =
        Complex.exp (Real.pi * Complex.I / 4) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (Real.pi * Complex.I / 4)
        = varthetaPsiRat 2 := h2'.symm
      _ = (Complex.exp (Real.pi * Complex.I / 8) / 2) *
            (Complex.exp (Real.pi * Complex.I / 8) / 2) := by rw [h2, h1, varthetaPsiRat_one]
      _ = (Complex.exp (Real.pi * Complex.I / 8) * Complex.exp (Real.pi * Complex.I / 8)) / 4 := by
            ring
      _ = Complex.exp (Real.pi * Complex.I / 4) / 4 := by rw [hsq]
  have hnorm := congrArg norm h2c
  rw [norm_div, Complex.norm_ofNat,
    show (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I] at hnorm
  norm_num at hnorm

end Papers.arxiv_2606_11011
