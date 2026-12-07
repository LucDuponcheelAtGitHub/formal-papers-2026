module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao, "Extreme values of derivatives of
Dirichlet L-functions", arXiv:2607.04084v1 (2026-07-07), https://arxiv.org/abs/2607.04084. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Papers.arxiv_2607_04084.Preliminaries

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Resonator Moments and Character Orthogonality

This module formalizes the first part of Section 3 (`\label{sec-prove}`) of Xinghua Cui, Zhifeng
Peng, Yutong Song, and Shengbo Zhao, *Extreme values of derivatives of Dirichlet $L$-functions*
(`arXiv:2607.04084v1`, 2026-07-07), establishing the resonator moment sums $S_1$, $S_2$, $S_1^*$,
$S_2^*$, character orthogonality identities, principal-character negligible bounds, and the moment
ratio lower bound in terms of $Q_\ell(q)$:

- **Resonator moments and non-principal sums**: $S_1 = \sum_{\chi} |R(\chi)|^2$,
  $S_2 = \sum_{\chi} P_\ell(\chi) |R(\chi)|^2$, their non-principal restrictions $S_1^*$ and
  $S_2^*$ over $\chi \ne \chi_0$, and $Q_\ell(q) = \sum_{k=1}^q (\log k)^\ell r(k)\,k^{-\sigma}$.
- **Orthogonality and lower bound for $S_1$**: for prime $q > Y$,
  $S_1 = \varphi(q) \sum_{m \equiv n \pmod q} r(m) r(n)$, yielding $S_1 \ge \varphi(q) = q - 1 > 0$.
- **Negligibility of the principal character**: using the rational Prime Number Theorem for
  $\pi(Y)$, $|R(\chi_0)|^2 \le q^{\eta \log 4 + \varepsilon}$ eventually, so $S_1^* \ge S_1 / 2$
  and $2 |P_\ell(\chi_0)| |R(\chi_0)|^2 / S_1 \le 1$ eventually when
  $0 < \eta < (2 \log 4)^{-1} \sigma$ and $1/2 < \sigma < 1$, yielding a non-principal character
  $\chi \ne \chi_0$ with $|P_\ell(\chi)| \ge \mathrm{Re}(S_2) / S_1 - 1$.
- **Orthogonality for $S_2$ and the ratio bound $S_2 / S_1 \ge Q_\ell(q)$**: expanding
  $S_2$ by character orthogonality shows $\mathrm{Im}(S_2) = 0$, $\mathrm{Re}(S_2) \ge 0$, and
  $\mathrm{Re}(S_2) / S_1 \ge Q_\ell(q)$ for every prime $q > Y$.

## Main declarations

- `Papers.arxiv_2607_04084.resonatorS1`, `Papers.arxiv_2607_04084.resonatorS1_def`,
  `Papers.arxiv_2607_04084.resonatorS2`, `Papers.arxiv_2607_04084.resonatorS2_def`,
  `Papers.arxiv_2607_04084.resonatorS1Star`, `Papers.arxiv_2607_04084.resonatorS1Star_def`,
  `Papers.arxiv_2607_04084.resonatorS2Star`, `Papers.arxiv_2607_04084.resonatorS2Star_def`,
  `Papers.arxiv_2607_04084.resonatorQ`, `Papers.arxiv_2607_04084.resonatorQ_def`
- `Papers.arxiv_2607_04084.resonatorS1_nonneg`, `Papers.arxiv_2607_04084.resonatorS1Star_nonneg`,
  `Papers.arxiv_2607_04084.resonatorS1Star_le_resonatorS1`,
  `Papers.arxiv_2607_04084.resonatorS1_eq_add_resonatorS1Star`,
  `Papers.arxiv_2607_04084.resonatorS2_eq_add_resonatorS2Star`
- `Papers.arxiv_2607_04084.resonatorS1_eq`, `Papers.arxiv_2607_04084.totient_le_resonatorS1`,
  `Papers.arxiv_2607_04084.pred_le_resonatorS1_of_prime`
- `Papers.arxiv_2607_04084.eventually_norm_resonator_one_sq_le`,
  `Papers.arxiv_2607_04084.eventually_resonatorS1_div_two_le_resonatorS1Star`,
  `Papers.arxiv_2607_04084.eventually_principal_ratio_lt_half`,
  `Papers.arxiv_2607_04084.resonatorS2_im_eq_zero`, `Papers.arxiv_2607_04084.resonatorS2_re_nonneg`,
  `Papers.arxiv_2607_04084.exists_nonprincipal_norm_truncDerivPoly_ge`
- `Papers.arxiv_2607_04084.resonatorS2_eq`, `Papers.arxiv_2607_04084.resonatorS2_re_ge`,
  `Papers.arxiv_2607_04084.resonatorQ_le_resonatorS2_re_div_resonatorS1`
- Concrete sanity witnesses: `Papers.arxiv_2607_04084.resonatorS1_three_zero`,
  `Papers.arxiv_2607_04084.resonatorQ_five_zero_one_zero`

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec-prove}`),
lines 291–369:
- Definitions of $S_1$, $S_2$, $S_1^*$, $S_2^*$, and $Q_\ell(q)$: `resonatorS1`,
  `Papers.arxiv_2607_04084.resonatorS2`, `Papers.arxiv_2607_04084.resonatorS1Star`,
  `Papers.arxiv_2607_04084.resonatorS2Star`, `Papers.arxiv_2607_04084.resonatorQ`.
- Equations `\eqref{S1eq}` and `\eqref{S1lower}`: `Papers.arxiv_2607_04084.resonatorS1_eq`,
  `totient_le_resonatorS1`, `pred_le_resonatorS1_of_prime`.
- Principal-character bounds and `\eqref{max1}`:
  `Papers.arxiv_2607_04084.eventually_norm_resonator_one_sq_le`,
  `Papers.arxiv_2607_04084.eventually_resonatorS1_div_two_le_resonatorS1Star`,
  `Papers.arxiv_2607_04084.eventually_principal_ratio_lt_half`,
  `Papers.arxiv_2607_04084.exists_nonprincipal_norm_truncDerivPoly_ge`.
- Equations `\eqref{S2lower}` and `\eqref{S2S1lower}`: `Papers.arxiv_2607_04084.resonatorS2_eq`,
  `Papers.arxiv_2607_04084.resonatorS2_im_eq_zero`, `Papers.arxiv_2607_04084.resonatorS2_re_nonneg`,
  `Papers.arxiv_2607_04084.resonatorS2_re_ge`,
  `Papers.arxiv_2607_04084.resonatorQ_le_resonatorS2_re_div_resonatorS1`.
-/

@[expose] public section

open Complex Filter Finset DirichletCharacter
open scoped Topology

namespace Papers.arxiv_2607_04084

/-! ### Moment Definitions and Basic Identities -/

/-- The second moment of the resonator over all Dirichlet characters modulo $q$:
$S_1 = \sum_{\chi \pmod q} |R(\chi)|^2$. -/
noncomputable def resonatorS1 (q : ℕ) (Y : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, ‖resonator Y χ‖ ^ 2

/-- Definitional unfolding of `DirichletCharacter.resonatorS1`. -/
theorem resonatorS1_def (q : ℕ) (Y : ℝ) :
    resonatorS1 q Y = ∑ χ : DirichletCharacter ℂ q, ‖resonator Y χ‖ ^ 2 :=
  rfl

/-- The weighted resonator moment over all Dirichlet characters modulo $q$:
$S_2 = \sum_{\chi \pmod q} P_\ell(\chi)\,|R(\chi)|^2$. -/
noncomputable def resonatorS2 (q ℓ : ℕ) (σ Y : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, truncDerivPoly ℓ σ χ * ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `DirichletCharacter.resonatorS2`. -/
theorem resonatorS2_def (q ℓ : ℕ) (σ Y : ℝ) :
    resonatorS2 q ℓ σ Y =
      ∑ χ : DirichletCharacter ℂ q, truncDerivPoly ℓ σ χ * ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- The second moment of the resonator over non-principal Dirichlet characters modulo $q$:
$S_1^* = \sum_{\chi \ne \chi_0} |R(\chi)|^2$. -/
noncomputable def resonatorS1Star (q : ℕ) (Y : ℝ) : ℝ :=
  ∑ χ ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (1 : DirichletCharacter ℂ q),
    ‖resonator Y χ‖ ^ 2

/-- Definitional unfolding of `DirichletCharacter.resonatorS1Star`. -/
theorem resonatorS1Star_def (q : ℕ) (Y : ℝ) :
    resonatorS1Star q Y =
      ∑ χ ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (1 : DirichletCharacter ℂ q),
        ‖resonator Y χ‖ ^ 2 :=
  rfl

/-- The weighted resonator moment over non-principal Dirichlet characters modulo $q$:
$S_2^* = \sum_{\chi \ne \chi_0} P_\ell(\chi)\,|R(\chi)|^2$. -/
noncomputable def resonatorS2Star (q ℓ : ℕ) (σ Y : ℝ) : ℂ :=
  ∑ χ ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (1 : DirichletCharacter ℂ q),
    truncDerivPoly ℓ σ χ * ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `DirichletCharacter.resonatorS2Star`. -/
theorem resonatorS2Star_def (q ℓ : ℕ) (σ Y : ℝ) :
    resonatorS2Star q ℓ σ Y =
      ∑ χ ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (1 : DirichletCharacter ℂ q),
        truncDerivPoly ℓ σ χ * ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- The truncated logarithmic resonator sum
$Q_\ell(q) = \sum_{k=1}^q (\log k)^\ell r(k)\,k^{-\sigma}$. -/
noncomputable def resonatorQ (q ℓ : ℕ) (σ Y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 q, (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ

/-- Definitional unfolding of `DirichletCharacter.resonatorQ`. -/
theorem resonatorQ_def (q ℓ : ℕ) (σ Y : ℝ) :
    resonatorQ q ℓ σ Y =
      ∑ k ∈ Finset.Icc 1 q, (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ :=
  rfl

/-- Nonnegativity of `resonatorS1`. -/
theorem resonatorS1_nonneg (q : ℕ) (Y : ℝ) : 0 ≤ resonatorS1 q Y := by
  rw [resonatorS1_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `resonatorS1Star`. -/
theorem resonatorS1Star_nonneg (q : ℕ) (Y : ℝ) : 0 ≤ resonatorS1Star q Y := by
  rw [resonatorS1Star_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Splitting $S_1 = |R(\chi_0)|^2 + S_1^*$. -/
theorem resonatorS1_eq_add_resonatorS1Star (q : ℕ) (Y : ℝ) :
    resonatorS1 q Y = ‖resonator Y (1 : DirichletCharacter ℂ q)‖ ^ 2 + resonatorS1Star q Y := by
  classical
  rw [resonatorS1_def, resonatorS1Star_def]
  exact (Finset.add_sum_erase Finset.univ (fun χ ↦ ‖resonator Y χ‖ ^ 2)
    (Finset.mem_univ (1 : DirichletCharacter ℂ q))).symm

/-- Monotonicity $S_1^* \le S_1$. -/
theorem resonatorS1Star_le_resonatorS1 (q : ℕ) (Y : ℝ) :
    resonatorS1Star q Y ≤ resonatorS1 q Y := by
  rw [resonatorS1_eq_add_resonatorS1Star]
  linarith [sq_nonneg ‖resonator Y (1 : DirichletCharacter ℂ q)‖]

/-- Splitting $S_2 = P_\ell(\chi_0)\,|R(\chi_0)|^2 + S_2^*$. -/
theorem resonatorS2_eq_add_resonatorS2Star (q ℓ : ℕ) (σ Y : ℝ) :
    resonatorS2 q ℓ σ Y =
      truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q) *
          ((‖resonator Y (1 : DirichletCharacter ℂ q)‖ ^ 2 : ℝ) : ℂ) +
        resonatorS2Star q ℓ σ Y := by
  classical
  rw [resonatorS2_def, resonatorS2Star_def]
  exact (Finset.add_sum_erase Finset.univ
    (fun χ ↦ truncDerivPoly ℓ σ χ * ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ))
    (Finset.mem_univ (1 : DirichletCharacter ℂ q))).symm

/-! ### Character Orthogonality for `S₁` and `S₂` -/

private lemma summable_resonatorCoeff_self (Y : ℝ) : Summable (resonatorCoeff Y) := by
  simpa using summable_resonatorCoeff_div_rpow Y le_rfl

private lemma summable_resonatorCoeff_prod (Y : ℝ) :
    Summable (fun p : ℕ × ℕ ↦ resonatorCoeff Y p.1 * resonatorCoeff Y p.2) :=
  (summable_resonatorCoeff_self Y).mul_of_nonneg (summable_resonatorCoeff_self Y)
    (resonatorCoeff_nonneg Y) (resonatorCoeff_nonneg Y)

private lemma summable_resonatorCoeff_prod_ite (Y : ℝ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    Summable (fun p : ℕ × ℕ ↦ if P p then resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) := by
  refine (summable_resonatorCoeff_prod Y).of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · split_ifs
    · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)

private lemma resonatorCoeff_mul_star_char_eq_inv {q : ℕ} (hq : q.Prime) {Y : ℝ} (hYq : Y < q)
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (resonatorCoeff Y n : ℂ) * star (χ n) = (resonatorCoeff Y n : ℂ) * χ (n : ZMod q)⁻¹ := by
  by_cases hr : resonatorCoeff Y n = 0
  · rw [hr, Complex.ofReal_zero, zero_mul, zero_mul]
  · have hunit : IsUnit (n : ZMod q) := isUnit_of_resonatorCoeff_ne_zero hq hYq hr
    have hnorm : ‖χ n‖ = 1 := by
      rw [← hunit.unit_spec]
      exact χ.unit_norm_eq_one hunit.unit
    have hmul_star : χ n * star (χ n) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hnorm]
      norm_num
    have hmul_inv : χ n * χ (n : ZMod q)⁻¹ = 1 := by
      rw [← map_mul, ZMod.mul_inv_of_unit _ hunit, map_one]
    have hstar_eq : star (χ n) = χ (n : ZMod q)⁻¹ := by
      calc
        star (χ n) = (χ (n : ZMod q)⁻¹ * χ n) * star (χ n) := by
          rw [mul_comm (χ (n : ZMod q)⁻¹) (χ n), hmul_inv, one_mul]
        _ = χ (n : ZMod q)⁻¹ * (χ n * star (χ n)) := by ring
        _ = χ (n : ZMod q)⁻¹ := by rw [hmul_star, mul_one]
    rw [hstar_eq]

private lemma norm_resonator_sq_eq_tsum_prod {q : ℕ} (hq : q.Prime) {Y : ℝ} (hYq : Y < q)
    (χ : DirichletCharacter ℂ q) :
    ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : ℕ × ℕ,
        ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
          (χ p.1 * χ (p.2 : ZMod q)⁻¹) := by
  have hsumm1 : Summable (fun m : ℕ ↦ ‖(resonatorCoeff Y m : ℂ) * χ m‖) :=
    summable_norm_resonatorCoeff_mul_char Y χ
  have hsumm2 : Summable (fun n : ℕ ↦ ‖(resonatorCoeff Y n : ℂ) * star (χ n)‖) := by
    refine hsumm1.congr fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_star]
  have hstar_res : star (resonator Y χ) = ∑' n : ℕ, (resonatorCoeff Y n : ℂ) * star (χ n) := by
    rw [resonator_def]
    have hcont : Continuous (star : ℂ → ℂ) := continuous_star
    have h := hcont.continuousAt.tendsto.comp hsumm1.of_norm.hasSum
    have hstar_sum :
        HasSum (fun n : ℕ ↦ (resonatorCoeff Y n : ℂ) * star (χ n))
          (star (∑' n : ℕ, (resonatorCoeff Y n : ℂ) * χ n)) := by
      refine h.congr fun s ↦ ?_
      dsimp only [Function.comp_def]
      rw [star_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    exact hstar_sum.tsum_eq.symm
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hstar_res, resonator_def,
    tsum_mul_tsum_of_summable_norm hsumm1 hsumm2]
  refine tsum_congr fun p ↦ ?_
  rw [resonatorCoeff_mul_star_char_eq_inv hq hYq χ p.2, Complex.ofReal_mul]
  ring

private lemma summable_resonatorCoeff_prod_char {q : ℕ} (Y : ℝ) (χ : DirichletCharacter ℂ q)
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦
      ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) * (c p.1 * χ (p.2 : ZMod q)⁻¹)) := by
  refine ((summable_resonatorCoeff_prod Y).of_nonneg_of_le (fun p ↦ norm_nonneg _)
    (fun p ↦ ?_)).of_norm
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2))]
  calc
    resonatorCoeff Y p.1 * resonatorCoeff Y p.2 * (‖c p.1‖ * ‖χ (p.2 : ZMod q)⁻¹‖)
      ≤ resonatorCoeff Y p.1 * resonatorCoeff Y p.2 * (1 * 1) := by
        gcongr
        · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
        · exact hc p.1
        · exact χ.norm_le_one _
    _ = resonatorCoeff Y p.1 * resonatorCoeff Y p.2 := by ring

private lemma sum_char_resonatorCoeff_prod_mul_eq {q : ℕ} (hq : q.Prime) {Y : ℝ} (hYq : Y < q)
    [NeZero q] (k : ℕ) (p : ℕ × ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
        ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
          (χ (p.1 * k : ℕ) * χ (p.2 : ZMod q)⁻¹)) =
      (q.totient : ℂ) *
        ((if ((p.1 * k : ℕ) : ZMod q) = (p.2 : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 : ℝ) : ℂ) := by
  rw [← Finset.mul_sum]
  by_cases hr1 : resonatorCoeff Y p.1 = 0
  · simp [hr1]
  by_cases hr2 : resonatorCoeff Y p.2 = 0
  · simp [hr2]
  have hp2 : IsUnit (p.2 : ZMod q) := isUnit_of_resonatorCoeff_ne_zero hq hYq hr2
  have hcomm :
      (∑ χ : DirichletCharacter ℂ q, χ (p.1 * k : ℕ) * χ (p.2 : ZMod q)⁻¹) =
        ∑ χ : DirichletCharacter ℂ q, χ (p.2 : ZMod q)⁻¹ * χ (p.1 * k : ℕ) :=
    Finset.sum_congr rfl fun χ _ ↦ mul_comm _ _
  rw [hcomm, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hp2 ((p.1 * k : ℕ) : ZMod q)]
  simp only [eq_comm]
  split_ifs <;> simp [mul_comm]

/-- **Character orthogonality identity for $S_1$**: for a prime modulus $q > Y$,
$S_1 = \varphi(q) \sum_{m \equiv n \pmod q} r(m) r(n)$. -/
theorem resonatorS1_eq {q : ℕ} (hq : q.Prime) {Y : ℝ} (hYq : Y < q) :
    resonatorS1 q Y =
      (q.totient : ℝ) *
        ∑' p : ℕ × ℕ,
          if (p.1 : ZMod q) = (p.2 : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 := by
  classical
  have hne : NeZero q := ⟨hq.ne_zero⟩
  let _ := hne
  have hS1_complex :
      (resonatorS1 q Y : ℂ) =
        ∑' p : ℕ × ℕ,
          ∑ χ : DirichletCharacter ℂ q,
            ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
              (χ (p.1 * 1 : ℕ) * χ (p.2 : ZMod q)⁻¹) := by
    rw [resonatorS1_def, Complex.ofReal_sum]
    have hterm :
        ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ) =
            ∑' p : ℕ × ℕ,
              ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
                (χ (p.1 * 1 : ℕ) * χ (p.2 : ZMod q)⁻¹) := fun χ _ ↦ by
      simpa only [mul_one] using norm_resonator_sq_eq_tsum_prod hq hYq χ
    rw [Finset.sum_congr rfl hterm]
    symm
    refine Summable.tsum_finsetSum fun χ _ ↦ by
      simpa only [mul_one] using
        summable_resonatorCoeff_prod_char Y χ (fun n ↦ χ n) (fun n ↦ χ.norm_le_one n)
  have hinner :
      ∀ p : ℕ × ℕ,
        (∑ χ : DirichletCharacter ℂ q,
            ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
              (χ (p.1 * 1 : ℕ) * χ (p.2 : ZMod q)⁻¹)) =
          (q.totient : ℂ) *
            ((if (p.1 : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 : ℝ) : ℂ) := by
    intro p
    simpa only [mul_one] using sum_char_resonatorCoeff_prod_mul_eq hq hYq 1 p
  have hrhs_tsum :
      ∑' p : ℕ × ℕ,
          (q.totient : ℂ) *
            ((if (p.1 : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 : ℝ) : ℂ) =
        (((q.totient : ℝ) *
            ∑' p : ℕ × ℕ,
              (if (p.1 : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 : ℝ) : ℝ) : ℂ) := by
    rw [tsum_mul_left, ← Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_natCast]
  have heq_c :
      (resonatorS1 q Y : ℂ) =
        (((q.totient : ℝ) *
            ∑' p : ℕ × ℕ,
              if (p.1 : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 : ℝ) : ℂ) := by
    calc
      (resonatorS1 q Y : ℂ)
        = ∑' p : ℕ × ℕ,
            ∑ χ : DirichletCharacter ℂ q,
              ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
                (χ (p.1 * 1 : ℕ) * χ (p.2 : ZMod q)⁻¹) := hS1_complex
      _ = ∑' p : ℕ × ℕ,
            (q.totient : ℂ) *
              ((if (p.1 : ZMod q) = (p.2 : ZMod q) then
                  resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 : ℝ) : ℂ) :=
          tsum_congr hinner
      _ = _ := hrhs_tsum
  exact Complex.ofReal_inj.mp heq_c

/-- Totient lower bound $S_1 \ge \varphi(q)$ for prime $q > Y$, obtained by retaining the
diagonal term $m = n = 1$. -/
theorem totient_le_resonatorS1 {q : ℕ} (hq : q.Prime) {Y : ℝ} (hYq : Y < q) :
    (q.totient : ℝ) ≤ resonatorS1 q Y := by
  classical
  rw [resonatorS1_eq hq hYq]
  have hsumm :=
    summable_resonatorCoeff_prod_ite Y (fun p : ℕ × ℕ ↦ (p.1 : ZMod q) = (p.2 : ZMod q))
  have hle :
      (1 : ℝ) ≤
        ∑' p : ℕ × ℕ,
          if (p.1 : ZMod q) = (p.2 : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 := by
    have h11 := hsumm.le_tsum (1, 1) fun p _ ↦ by
      split_ifs
      · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
      · exact le_rfl
    simpa [resonatorCoeff_one] using h11
  calc
    (q.totient : ℝ) = (q.totient : ℝ) * 1 := (mul_one _).symm
    _ ≤ (q.totient : ℝ) *
        ∑' p : ℕ × ℕ,
          if (p.1 : ZMod q) = (p.2 : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- Prime lower bound $S_1 \ge q - 1$ and strict positivity $0 < S_1$ for prime $q > Y$. -/
theorem pred_le_resonatorS1_of_prime {q : ℕ} (hq : q.Prime) {Y : ℝ} (hYq : Y < q) :
    (q : ℝ) - 1 ≤ resonatorS1 q Y ∧ 0 < resonatorS1 q Y := by
  have htot : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.pos, Nat.cast_one]
  have hle : (q : ℝ) - 1 ≤ resonatorS1 q Y := htot ▸ totient_le_resonatorS1 hq hYq
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  exact ⟨hle, by linarith⟩

/-- **Character orthogonality identity for $S_2$**: for prime $q > Y$,
$S_2 = \sum_{k=1}^q (\log k)^\ell k^{-\sigma} \varphi(q) \sum_{mk \equiv n \pmod q} r(m) r(n)$. -/
theorem resonatorS2_eq {q : ℕ} (hq : q.Prime) (ℓ : ℕ) (σ : ℝ) {Y : ℝ} (hYq : Y < q) :
    resonatorS2 q ℓ σ Y =
      ∑ k ∈ Finset.Icc 1 q,
        (((Real.log k) ^ ℓ / (k : ℝ) ^ σ * (q.totient : ℝ) *
            ∑' p : ℕ × ℕ,
              if ((p.1 * k : ℕ) : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 : ℝ) : ℂ) := by
  classical
  have hne : NeZero q := ⟨hq.ne_zero⟩
  let _ := hne
  rw [resonatorS2_def]
  have hexpand :
      ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        truncDerivPoly ℓ σ χ * ((‖resonator Y χ‖ ^ 2 : ℝ) : ℂ) =
          ∑ k ∈ Finset.Icc 1 q,
            (((Real.log k) ^ ℓ / (k : ℝ) ^ σ : ℝ) : ℂ) *
              ∑' p : ℕ × ℕ,
                ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
                  (χ (p.1 * k : ℕ) * χ (p.2 : ZMod q)⁻¹) := by
    intro χ _
    rw [truncDerivPoly_def, norm_resonator_sq_eq_tsum_prod hq hYq χ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcpow : (k : ℂ) ^ (σ : ℂ) = (((k : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hk_nonneg]
    have hlog : (Real.log k : ℂ) ^ ℓ = (((Real.log k) ^ ℓ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
    have hcoeff :
        (Real.log k : ℂ) ^ ℓ * χ k / (k : ℂ) ^ (σ : ℂ) =
          (((Real.log k) ^ ℓ / (k : ℝ) ^ σ : ℝ) : ℂ) * χ k := by
      rw [hlog, hcpow, Complex.ofReal_div]
      ring
    rw [hcoeff, mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun p ↦ ?_
    rw [Nat.cast_mul, map_mul]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  have hswap :
      (∑ χ : DirichletCharacter ℂ q,
          ∑' p : ℕ × ℕ,
            ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
              (χ (p.1 * k : ℕ) * χ (p.2 : ZMod q)⁻¹)) =
        ∑' p : ℕ × ℕ,
          ∑ χ : DirichletCharacter ℂ q,
            ((resonatorCoeff Y p.1 * resonatorCoeff Y p.2 : ℝ) : ℂ) *
              (χ (p.1 * k : ℕ) * χ (p.2 : ZMod q)⁻¹) := by
    symm
    refine Summable.tsum_finsetSum fun χ _ ↦
      summable_resonatorCoeff_prod_char Y χ (fun m ↦ χ (m * k : ℕ)) (fun m ↦ χ.norm_le_one _)
  rw [hswap, tsum_congr (sum_char_resonatorCoeff_prod_mul_eq hq hYq k), tsum_mul_left,
    ← Complex.ofReal_tsum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  ring

/-- Vanishing of the imaginary part $\mathrm{Im}(S_2) = 0$ for prime $q > Y$. -/
theorem resonatorS2_im_eq_zero {q : ℕ} (hq : q.Prime) (ℓ : ℕ) (σ : ℝ) {Y : ℝ} (hYq : Y < q) :
    (resonatorS2 q ℓ σ Y).im = 0 := by
  rw [resonatorS2_eq hq ℓ σ hYq, ← Complex.ofReal_sum, Complex.ofReal_im]

/-- Nonnegativity $\mathrm{Re}(S_2) \ge 0$ for prime $q > Y$. -/
theorem resonatorS2_re_nonneg {q : ℕ} (hq : q.Prime) (ℓ : ℕ) (σ : ℝ) {Y : ℝ} (hYq : Y < q) :
    0 ≤ (resonatorS2 q ℓ σ Y).re := by
  classical
  rw [resonatorS2_eq hq ℓ σ hYq, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hlog : 0 ≤ (Real.log k) ^ ℓ := pow_nonneg (Real.log_nonneg hk1) ℓ
  have hpow : 0 ≤ (k : ℝ) ^ σ := Real.rpow_nonneg (zero_le_one.trans hk1) σ
  have htsum : 0 ≤ ∑' p : ℕ × ℕ,
      if ((p.1 * k : ℕ) : ZMod q) = (p.2 : ZMod q) then
        resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 := by
    refine tsum_nonneg fun p ↦ ?_
    split_ifs
    · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
    · exact le_rfl
  exact mul_nonneg (mul_nonneg (div_nonneg hlog hpow) (Nat.cast_nonneg _)) htsum

/-- Lower bound for $\mathrm{Re}(S_2)$ obtained by retaining multiples $n = k n'$ in the congruence
sum $mk \equiv n \pmod q$. -/
theorem resonatorS2_re_ge {q : ℕ} (hq : q.Prime) (ℓ : ℕ) (σ : ℝ) {Y : ℝ} (hYq : Y < q) :
    (q.totient : ℝ) *
        ∑ k ∈ Finset.Icc 1 q,
          (Real.log k) ^ ℓ / (k : ℝ) ^ σ * resonatorCoeff Y k *
            ∑' p : ℕ × ℕ,
              (if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) ≤
      (resonatorS2 q ℓ σ Y).re := by
  classical
  rw [resonatorS2_eq hq ℓ σ hYq, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  let f : ℕ × ℕ → ℝ := fun p ↦
    if ((p.1 * k : ℕ) : ZMod q) = (p.2 : ZMod q) then
      resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0
  have hsumm_f : Summable f :=
    summable_resonatorCoeff_prod_ite Y (fun p : ℕ × ℕ ↦ ((p.1 * k : ℕ) : ZMod q) = (p.2 : ZMod q))
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p := fun p ↦ by
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
    · exact le_rfl
  let ι : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 * k)
  have hι_inj : Function.Injective ι := by
    intro p₁ p₂ h
    dsimp only [ι] at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (mul_right_cancel₀ hk_pos.ne' h2)
  have hinj_le : ∑' p : ℕ × ℕ, f (ι p) ≤ ∑' p : ℕ × ℕ, f p :=
    tsum_comp_le_tsum_of_inj hsumm_f hf_nn hι_inj
  have hcomp_eq :
      (∑' p : ℕ × ℕ, f (ι p)) =
        resonatorCoeff Y k *
          ∑' p : ℕ × ℕ,
            if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
              resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp only [f, ι]
    split_ifs with h
    · rw [resonatorCoeff_mul]
      ring
    · rw [mul_zero]
  rw [hcomp_eq] at hinj_le
  have hpref_nn : 0 ≤ (q.totient : ℝ) * ((Real.log k) ^ ℓ / (k : ℝ) ^ σ) :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (pow_nonneg (Real.log_nonneg hk1) ℓ) (Real.rpow_nonneg (zero_le_one.trans hk1) σ))
  calc
    (q.totient : ℝ) *
        ((Real.log k) ^ ℓ / (k : ℝ) ^ σ * resonatorCoeff Y k *
          ∑' p : ℕ × ℕ,
            if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
              resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0)
      = (q.totient : ℝ) * ((Real.log k) ^ ℓ / (k : ℝ) ^ σ) *
          (resonatorCoeff Y k *
            ∑' p : ℕ × ℕ,
              if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) := by ring
    _ ≤ (q.totient : ℝ) * ((Real.log k) ^ ℓ / (k : ℝ) ^ σ) * ∑' p : ℕ × ℕ, f p :=
        mul_le_mul_of_nonneg_left hinj_le hpref_nn
    _ = (Real.log k) ^ ℓ / (k : ℝ) ^ σ * (q.totient : ℝ) * ∑' p : ℕ × ℕ, f p := by ring

/-- Moment ratio lower bound $\mathrm{Re}(S_2) / S_1 \ge Q_\ell(q)$ for prime $q > Y$. -/
theorem resonatorQ_le_resonatorS2_re_div_resonatorS1 {q : ℕ} (hq : q.Prime) (ℓ : ℕ) (σ : ℝ)
    {Y : ℝ} (hYq : Y < q) :
    resonatorQ q ℓ σ Y ≤ (resonatorS2 q ℓ σ Y).re / resonatorS1 q Y := by
  classical
  have hS1_pos : 0 < resonatorS1 q Y := (pred_le_resonatorS1_of_prime hq hYq).2
  rw [le_div_iff₀ hS1_pos]
  have hprod_eq :
      resonatorQ q ℓ σ Y * resonatorS1 q Y =
        (q.totient : ℝ) *
          ∑ k ∈ Finset.Icc 1 q,
            (Real.log k) ^ ℓ / (k : ℝ) ^ σ * resonatorCoeff Y k *
              ∑' p : ℕ × ℕ,
                if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
                  resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 := by
    rw [resonatorQ_def, resonatorS1_eq hq hYq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    rcases eq_or_lt_of_le hk_mem.2 with hk_eq | hkq
    · have hrq : resonatorCoeff Y q = 0 := resonatorCoeff_prime_of_gt hq hYq
      rw [hk_eq, hrq]
      ring
    · have hk_unit : IsUnit (k : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hq.coprime_iff_not_dvd]
        exact Nat.not_dvd_of_pos_of_lt hk_mem.1 hkq
      have htsum_eq :
          (∑' p : ℕ × ℕ,
              if (p.1 : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) =
            ∑' p : ℕ × ℕ,
              if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0 := by
        refine tsum_congr fun p ↦ ?_
        have hiff :
            ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) ↔
              (p.1 : ZMod q) = (p.2 : ZMod q) := by
          simp only [Nat.cast_mul]
          exact hk_unit.mul_left_inj
        simp only [hiff]
      rw [← htsum_eq]
      ring
  rw [hprod_eq]
  exact resonatorS2_re_ge hq ℓ σ hYq

/-! ### Principal Character Negligibility and `\eqref{max1}` -/

private lemma eventually_resonatorCutoff_lt_id (η : ℝ) :
    ∀ᶠ q : ℕ in Filter.atTop, resonatorCutoff η q < q := by
  have hball := (Metric.tendsto_nhds.mp (tendsto_resonatorCutoff_div_id_zero η)) 1 one_pos
  filter_upwards [Filter.eventually_ge_atTop 1, hball] with q hq1 hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  rw [Real.dist_eq, sub_zero] at hq
  exact (div_lt_one hq_pos).mp (lt_of_abs_lt hq)

/-- Asymptotic upper bound on the principal resonator: for any $\eta > 0$ and $\varepsilon > 0$,
eventually for primes $q$, $\|R(\chi_0)\|^2 \le q^{\eta \log 4 + \varepsilon}$. -/
theorem eventually_norm_resonator_one_sq_le {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in Filter.atTop, q.Prime →
      ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
        (q : ℝ) ^ (η * Real.log 4 + ε) := by
  have hcut_top : Filter.Tendsto (resonatorCutoff η) Filter.atTop Filter.atTop :=
    tendsto_resonatorCutoff_atTop hη
  have hPNT :
      Filter.Tendsto
        (fun q : ℕ ↦
          (Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) /
            (resonatorCutoff η q / Real.log (resonatorCutoff η q)))
        Filter.atTop (nhds 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp hcut_top
  have hlog_ratio :
      Filter.Tendsto
        (fun q : ℕ ↦ Real.log (resonatorCutoff η q) / Real.log (Real.log q))
        Filter.atTop (nhds 1) :=
    tendsto_log_resonatorCutoff_div_log_log hη
  have hquot_one :
      Filter.Tendsto
        (fun q : ℕ ↦ (Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) / (η * Real.log q))
        Filter.atTop (nhds 1) := by
    have hdiv := hPNT.div hlog_ratio one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 16, hcut_top.eventually_gt_atTop 1] with q hq hY1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlog_q_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hlog_q_gt1 : 1 < Real.log q := by
      have hexp1 : Real.exp 1 < (q : ℝ) := Real.exp_one_lt_d9.trans_le (by
        have hq16 : (16 : ℝ) ≤ q := by exact_mod_cast hq
        linarith)
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log q := Real.log_lt_log (Real.exp_pos 1) hexp1
    have hlog_log_q_pos : 0 < Real.log (Real.log q) := Real.log_pos hlog_q_gt1
    have hY_eq : resonatorCutoff η q = η * Real.log q * Real.log (Real.log q) :=
      resonatorCutoff_def η q
    have hlog_Y_pos : 0 < Real.log (η * Real.log q * Real.log (Real.log q)) := by
      rw [← hY_eq]
      exact Real.log_pos hY1
    dsimp only [Pi.div_apply]
    rw [hY_eq]
    field_simp [hη.ne', hlog_q_pos.ne', hlog_log_q_pos.ne', hlog_Y_pos.ne']
  have hlim_pi :
      Filter.Tendsto
        (fun q : ℕ ↦
          (Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) * Real.log 4 / Real.log q)
        Filter.atTop (nhds (η * Real.log 4)) := by
    have hmul :
        Filter.Tendsto
          (fun q : ℕ ↦
            Real.log 4 * (η * ((Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) / (η * Real.log q))))
          Filter.atTop (nhds (η * Real.log 4)) := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        (hquot_one.const_mul η).const_mul (Real.log 4)
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with q hq
    have hlog_q_ne : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
    field_simp [hη.ne', hlog_q_ne]
  have hpi_le :
      ∀ᶠ q : ℕ in Filter.atTop,
        (Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) * Real.log 4 / Real.log q ≤
          η * Real.log 4 + ε := by
    have hball := (Metric.tendsto_nhds.mp hlim_pi) ε hε
    refine hball.mono fun q hq ↦ ?_
    rw [Real.dist_eq] at hq
    linarith [(abs_lt.mp hq).2]
  filter_upwards [Filter.eventually_ge_atTop 16, eventually_resonatorCutoff_lt_id η, hpi_le] with
    q hq hYq hle hp_prime
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hY_nonneg : 0 ≤ resonatorCutoff η q := (resonatorCutoff_pos hη hq).le
  have hlog_q_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hexp_le :
      Real.log 4 * (Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) ≤
        Real.log q * (η * Real.log 4 + ε) := by
    have hdiv := (div_le_iff₀ hlog_q_pos).mp hle
    linarith
  rw [norm_resonator_one_sq hp_prime hY_nonneg hYq, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hq_pos]
  exact Real.exp_le_exp.mpr hexp_le

/-- For $0 < \sigma < 1$ and $0 < \eta < (2 \log 4)^{-1} \sigma$, eventually for primes $q$ we
have $S_1 / 2 \le S_1^*$ and $0 < S_1^*$. -/
theorem eventually_resonatorS1_div_two_le_resonatorS1Star {σ η : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hη₀ : 0 < η) (hη₁ : η < (2 * Real.log 4)⁻¹ * σ) :
    ∀ᶠ q : ℕ in Filter.atTop, q.Prime →
      resonatorS1 q (resonatorCutoff η q) / 2 ≤ resonatorS1Star q (resonatorCutoff η q) ∧
        0 < resonatorS1Star q (resonatorCutoff η q) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hη_bound : 2 * η * Real.log 4 < σ := by
    have hmul := (lt_inv_mul_iff₀ (by positivity : 0 < 2 * Real.log 4)).mp hη₁
    linarith
  have hηlog4_lt : η * Real.log 4 < 1 / 2 := by linarith
  let ε : ℝ := (1 - η * Real.log 4) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let α : ℝ := η * Real.log 4 + ε
  have hα_lt1 : α < 1 := by dsimp only [α, ε]; linarith
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hrpow_top : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 - α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1mα_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_resonatorCutoff_lt_id η,
    eventually_norm_resonator_one_sq_le hη₀ hε, hrpow_top.eventually_ge_atTop 4] with
    q hYq hR1 hq_pow hp_prime
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hp_prime.pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp_prime.two_le
  obtain ⟨hS1_pred, hS1_pos⟩ := pred_le_resonatorS1_of_prime hp_prime hYq
  have hqα_le : (q : ℝ) ^ α ≤ (q : ℝ) / 4 := by
    have hmul : (q : ℝ) ^ α * 4 ≤ (q : ℝ) ^ α * (q : ℝ) ^ (1 - α) :=
      mul_le_mul_of_nonneg_left hq_pow (Real.rpow_nonneg hq_pos.le α)
    rw [← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_one] at hmul
    linarith
  have hR1_le_half :
      ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
        resonatorS1 q (resonatorCutoff η q) / 2 := by
    calc
      ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤ (q : ℝ) ^ α :=
          hR1 hp_prime
      _ ≤ (q : ℝ) / 4 := hqα_le
      _ ≤ ((q : ℝ) - 1) / 2 := by linarith
      _ ≤ resonatorS1 q (resonatorCutoff η q) / 2 := by linarith
  have hsplit := resonatorS1_eq_add_resonatorS1Star q (resonatorCutoff η q)
  refine ⟨by linarith, by linarith⟩

/-- For $\ell \in \mathbb{N}$, $1/2 < \sigma < 1$, and $0 < \eta < (2 \log 4)^{-1} \sigma$,
eventually for primes $q$ we have $2 \|P_\ell(\chi_0)\| \|R(\chi_0)\|^2 / S_1 \le 1$. -/
theorem eventually_principal_ratio_lt_half (ℓ : ℕ) {σ η : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1)
    (hη₀ : 0 < η) (hη₁ : η < (2 * Real.log 4)⁻¹ * σ) :
    ∀ᶠ q : ℕ in Filter.atTop, q.Prime →
      2 * ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
          ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
        resonatorS1 q (resonatorCutoff η q) ≤ 1 := by
  have hσ₀ : 0 < σ := by linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hη_bound : 2 * η * Real.log 4 < σ := by
    have hmul := (lt_inv_mul_iff₀ (by positivity : 0 < 2 * Real.log 4)).mp hη₁
    linarith
  let ε : ℝ := (σ - 2 * η * Real.log 4) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hexp_le : (1 - σ) + (η * Real.log 4 + ε) - 1 ≤ -(σ / 4) := by
    dsimp only [ε]
    linarith [mul_pos hη₀ hlog4_pos]
  have hlim0 :
      Filter.Tendsto (fun q : ℕ ↦ 4 * (1 - σ)⁻¹ * ((Real.log q) ^ ℓ / (q : ℝ) ^ (σ / 4)))
        Filter.atTop (nhds 0) := by
    have hlo :=
      (isLittleO_log_rpow_rpow_atTop (ℓ : ℝ) (by linarith : 0 < σ / 4)).tendsto_div_nhds_zero
    have hnat :
        Filter.Tendsto (fun q : ℕ ↦ (Real.log q) ^ (ℓ : ℝ) / (q : ℝ) ^ (σ / 4))
          Filter.atTop (nhds 0) :=
      hlo.comp tendsto_natCast_atTop_atTop
    have hnat' :
        Filter.Tendsto (fun q : ℕ ↦ 4 * (1 - σ)⁻¹ * ((Real.log q) ^ (ℓ : ℝ) / (q : ℝ) ^ (σ / 4)))
          Filter.atTop (nhds (4 * (1 - σ)⁻¹ * 0)) :=
      hnat.const_mul (4 * (1 - σ)⁻¹)
    rw [mul_zero] at hnat'
    refine hnat'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with q hq
    rw [Real.rpow_natCast]
  have hlim_le1 :
      ∀ᶠ q : ℕ in Filter.atTop, 4 * (1 - σ)⁻¹ * ((Real.log q) ^ ℓ / (q : ℝ) ^ (σ / 4)) ≤ 1 := by
    have hball := (Metric.tendsto_nhds.mp hlim0) 1 one_pos
    refine hball.mono fun q hq ↦ ?_
    rw [Real.dist_eq, sub_zero] at hq
    linarith [(abs_lt.mp hq).2]
  filter_upwards [eventually_resonatorCutoff_lt_id η,
    eventually_norm_resonator_one_sq_le hη₀ hε, hlim_le1] with
    q hYq hR1 hbound hp_prime
  have hq1 : 1 ≤ q := hp_prime.one_lt.le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp_prime.two_le
  obtain ⟨hS1_pred, hS1_pos⟩ := pred_le_resonatorS1_of_prime hp_prime hYq
  have hP1 := norm_truncDerivPoly_one_le hq1 hσ₀ hσ_hi ℓ
  have hR1_q := hR1 hp_prime
  have hS1_inv : (resonatorS1 q (resonatorCutoff η q))⁻¹ ≤ 2 * (q : ℝ)⁻¹ := by
    have hq_half : (q : ℝ) / 2 ≤ resonatorS1 q (resonatorCutoff η q) := by linarith
    have h1 := one_div_le_one_div_of_le (by positivity) hq_half
    simpa [one_div, div_eq_mul_inv] using h1
  have hpow_comb :
      (q : ℝ) ^ (1 - σ) * (q : ℝ) ^ (η * Real.log 4 + ε) * (q : ℝ)⁻¹ ≤
        ((q : ℝ) ^ (σ / 4))⁻¹ := by
    have hq_inv : (q : ℝ)⁻¹ = (q : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one q).symm
    rw [hq_inv, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_neg hq_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le
  have hlog_nn : 0 ≤ (Real.log q) ^ ℓ :=
    pow_nonneg (Real.log_nonneg hq_ge1) ℓ
  have h1mσ_inv : 0 ≤ (1 - σ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hσ_hi).le
  calc
    2 * ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
          ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
        resonatorS1 q (resonatorCutoff η q)
      = 2 * ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
          ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 *
          (resonatorS1 q (resonatorCutoff η q))⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ 2 * ((1 - σ)⁻¹ * (q : ℝ) ^ (1 - σ) * (Real.log q) ^ ℓ) *
          (q : ℝ) ^ (η * Real.log 4 + ε) * (2 * (q : ℝ)⁻¹) := by
        gcongr
    _ = 4 * (1 - σ)⁻¹ * ((Real.log q) ^ ℓ *
          ((q : ℝ) ^ (1 - σ) * (q : ℝ) ^ (η * Real.log 4 + ε) * (q : ℝ)⁻¹)) := by ring
    _ ≤ 4 * (1 - σ)⁻¹ * ((Real.log q) ^ ℓ * ((q : ℝ) ^ (σ / 4))⁻¹) := by
        gcongr
    _ = 4 * (1 - σ)⁻¹ * ((Real.log q) ^ ℓ / (q : ℝ) ^ (σ / 4)) := by
        simp only [div_eq_mul_inv]
    _ ≤ 1 := hbound

/-- **Maximum non-principal truncated-polynomial bound**: for $\ell \in \mathbb{N}$,
$1/2 < \sigma < 1$, and $0 < \eta < (2 \log 4)^{-1} \sigma$, eventually for primes $q$ there
exists a non-principal character $\chi \ne 1 \pmod q$ with
$\|P_\ell(\chi)\| \ge \mathrm{Re}(S_2) / S_1 - 1$. -/
theorem exists_nonprincipal_norm_truncDerivPoly_ge (ℓ : ℕ) {σ η : ℝ} (hσ_lo : 1 / 2 < σ)
    (hσ_hi : σ < 1) (hη₀ : 0 < η) (hη₁ : η < (2 * Real.log 4)⁻¹ * σ) :
    ∀ᶠ q : ℕ in Filter.atTop, q.Prime →
      ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
        (resonatorS2 q ℓ σ (resonatorCutoff η q)).re / resonatorS1 q (resonatorCutoff η q) - 1 ≤
          ‖truncDerivPoly ℓ σ χ‖ := by
  have hσ₀ : 0 < σ := by linarith
  filter_upwards [Filter.eventually_ge_atTop 16, eventually_resonatorCutoff_lt_id η,
    eventually_resonatorS1_div_two_le_resonatorS1Star hσ₀ hσ_hi hη₀ hη₁,
    eventually_principal_ratio_lt_half ℓ hσ_lo hσ_hi hη₀ hη₁] with
    q hq hYq hS1Star_ev hratio hp_prime
  classical
  have hne : NeZero q := ⟨hp_prime.ne_zero⟩
  let _ := hne
  obtain ⟨hS1_half, hS1Star_pos⟩ := hS1Star_ev hp_prime
  have hratio_le := hratio hp_prime
  have hS1_pos : 0 < resonatorS1 q (resonatorCutoff η q) :=
    (pred_le_resonatorS1_of_prime hp_prime hYq).2
  have hS1Star_le : resonatorS1Star q (resonatorCutoff η q) ≤ resonatorS1 q (resonatorCutoff η q) :=
    resonatorS1Star_le_resonatorS1 q (resonatorCutoff η q)
  have hS2_nn : 0 ≤ (resonatorS2 q ℓ σ (resonatorCutoff η q)).re :=
    resonatorS2_re_nonneg hp_prime ℓ σ hYq
  have hS_ne : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).Nonempty := by
    have hneg1_ne : (-1 : ZMod q) ≠ 1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod q) = 0 := by
        calc
          ((2 : ℕ) : ZMod q) = 1 - (-1) := by norm_num
          _ = 1 - 1 := by rw [h]
          _ = 0 := sub_self 1
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
      have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    obtain ⟨χ₀, hχ₀⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := q) hneg1_ne
    have hχ₀_ne : χ₀ ≠ 1 := by
      intro h1
      rw [h1] at hχ₀
      exact hχ₀ DirichletCharacter.even_one
    exact ⟨χ₀, Finset.mem_erase.mpr ⟨hχ₀_ne, Finset.mem_univ χ₀⟩⟩
  obtain ⟨χ, hχ_mem, hχ_sup⟩ :=
    Finset.exists_mem_eq_sup' hS_ne (fun χ' : DirichletCharacter ℂ q ↦ ‖truncDerivPoly ℓ σ χ'‖)
  have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ_mem).1
  refine ⟨χ, hχ_ne, ?_⟩
  have hS2Star_le :
      (resonatorS2Star q ℓ σ (resonatorCutoff η q)).re ≤
        ‖truncDerivPoly ℓ σ χ‖ * resonatorS1Star q (resonatorCutoff η q) := by
    calc
      (resonatorS2Star q ℓ σ (resonatorCutoff η q)).re
        ≤ ‖resonatorS2Star q ℓ σ (resonatorCutoff η q)‖ := Complex.re_le_norm _
      _ ≤ ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖truncDerivPoly ℓ σ χ' * ((‖resonator (resonatorCutoff η q) χ'‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [resonatorS2Star_def]
          exact norm_sum_le _ _
      _ = ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖truncDerivPoly ℓ σ χ'‖ * ‖resonator (resonatorCutoff η q) χ'‖ ^ 2 := by
          refine Finset.sum_congr rfl fun χ' _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖truncDerivPoly ℓ σ χ‖ * ‖resonator (resonatorCutoff η q) χ'‖ ^ 2 := by
          refine Finset.sum_le_sum fun χ' hχ' ↦ ?_
          have hle_sup : ‖truncDerivPoly ℓ σ χ'‖ ≤ ‖truncDerivPoly ℓ σ χ‖ := by
            rw [← hχ_sup]
            exact Finset.le_sup' (fun ψ ↦ ‖truncDerivPoly ℓ σ ψ‖) hχ'
          exact mul_le_mul_of_nonneg_right hle_sup (sq_nonneg _)
      _ = ‖truncDerivPoly ℓ σ χ‖ * resonatorS1Star q (resonatorCutoff η q) := by
          rw [← Finset.mul_sum, ← resonatorS1Star_def]
  have hS2Star_div_le :
      (resonatorS2Star q ℓ σ (resonatorCutoff η q)).re /
          resonatorS1Star q (resonatorCutoff η q) ≤
        ‖truncDerivPoly ℓ σ χ‖ :=
    (div_le_iff₀ hS1Star_pos).mpr hS2Star_le
  have hS2Star_re_ge :
      (resonatorS2 q ℓ σ (resonatorCutoff η q)).re -
          ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
            ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
        (resonatorS2Star q ℓ σ (resonatorCutoff η q)).re := by
    have hsplit :
        (resonatorS2Star q ℓ σ (resonatorCutoff η q)).re =
          (resonatorS2 q ℓ σ (resonatorCutoff η q)).re -
            (truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q) *
              ((‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 : ℝ) :
                ℂ)).re := by
      have h2 :=
        congrArg Complex.re (resonatorS2_eq_add_resonatorS2Star q ℓ σ (resonatorCutoff η q))
      simp only [Complex.add_re] at h2
      linarith
    have hre_le :
        (truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q) *
            ((‖resonator (resonatorCutoff η q)
              (1 : DirichletCharacter ℂ q)‖ ^ 2 : ℝ) : ℂ)).re ≤
          ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
            ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 := by
      have hnorm :
          ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q) *
              ((‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 : ℝ) : ℂ)‖ =
            ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
              ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact (Complex.re_le_norm _).trans_eq hnorm
    linarith
  have hterm1 :
      (resonatorS2 q ℓ σ (resonatorCutoff η q)).re / resonatorS1 q (resonatorCutoff η q) ≤
        (resonatorS2 q ℓ σ (resonatorCutoff η q)).re / resonatorS1Star q (resonatorCutoff η q) :=
    div_le_div_of_nonneg_left hS2_nn hS1Star_pos hS1Star_le
  have hterm2 :
      ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
            ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
          resonatorS1Star q (resonatorCutoff η q) ≤
        2 * ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
            ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
          resonatorS1 q (resonatorCutoff η q) := by
    have hnum_nn :
        0 ≤ ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
          ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 :=
      mul_nonneg (norm_nonneg _) (sq_nonneg _)
    have hle :=
      div_le_div_of_nonneg_left hnum_nn
        (by positivity : 0 < resonatorS1 q (resonatorCutoff η q) / 2) hS1_half
    have hrewrite :
        ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
              ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
            (resonatorS1 q (resonatorCutoff η q) / 2) =
          2 * ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
              ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
            resonatorS1 q (resonatorCutoff η q) := by
      ring
    exact hle.trans_eq hrewrite
  calc
    (resonatorS2 q ℓ σ (resonatorCutoff η q)).re / resonatorS1 q (resonatorCutoff η q) - 1
      ≤ (resonatorS2 q ℓ σ (resonatorCutoff η q)).re / resonatorS1 q (resonatorCutoff η q) -
          2 * ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
              ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
            resonatorS1 q (resonatorCutoff η q) := sub_le_sub_left hratio_le _
    _ ≤ (resonatorS2 q ℓ σ (resonatorCutoff η q)).re / resonatorS1Star q (resonatorCutoff η q) -
          ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
              ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2 /
            resonatorS1Star q (resonatorCutoff η q) := sub_le_sub hterm1 hterm2
    _ = ((resonatorS2 q ℓ σ (resonatorCutoff η q)).re -
          ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ *
            ‖resonator (resonatorCutoff η q) (1 : DirichletCharacter ℂ q)‖ ^ 2) /
          resonatorS1Star q (resonatorCutoff η q) := (sub_div _ _ _).symm
    _ ≤ (resonatorS2Star q ℓ σ (resonatorCutoff η q)).re /
          resonatorS1Star q (resonatorCutoff η q) :=
        div_le_div_of_nonneg_right hS2Star_re_ge hS1Star_pos.le
    _ ≤ ‖truncDerivPoly ℓ σ χ‖ := hS2Star_div_le

/-! ### Concrete Sanity Witnesses -/

/-- Sanity check on `resonatorS1`: at cutoff $Y = 0$ and prime modulus $q = 3$, every character
satisfies $R(\chi) = 1$, so $S_1 = \varphi(3) = 2$. -/
theorem resonatorS1_three_zero : resonatorS1 3 0 = 2 := by
  have hres : ∀ χ : DirichletCharacter ℂ 3, resonator 0 χ = 1 := by
    intro χ
    rw [resonator_def]
    have hterm : ∀ n : ℕ, (resonatorCoeff 0 n : ℂ) * χ n = if n = 1 then 1 else 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · have hp : n.minFac.Prime := Nat.minFac_prime hn1
        have hp_gt : (0 : ℝ) < n.minFac := by exact_mod_cast hp.pos
        have hr0 : resonatorCoeff 0 n = 0 :=
          resonatorCoeff_eq_zero_of_dvd_of_gt hp hp_gt (Nat.minFac_dvd n)
        simp [hn1, hr0]
    simp only [hterm, tsum_ite_eq]
  rw [resonatorS1_def]
  have hsum : ∑ χ : DirichletCharacter ℂ 3, ‖resonator 0 χ‖ ^ 2 =
      ∑ _χ : DirichletCharacter ℂ 3, (1 : ℝ) :=
    Finset.sum_congr rfl fun χ _ ↦ by simp [hres χ]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 3,
    show Nat.totient 3 = 2 by decide]
  norm_num

/-- Sanity check on `resonatorQ`: at cutoff $Y = 0$, $\ell = 0$, $\sigma = 1$, and $q = 5$, only
$k = 1$ contributes, giving $Q_0(5) = 1$. -/
theorem resonatorQ_five_zero_one_zero : resonatorQ 5 0 1 0 = 1 := by
  rw [resonatorQ_def]
  have hterm :
      ∀ k ∈ Finset.Icc (1 : ℕ) 5,
        (Real.log k) ^ 0 * resonatorCoeff 0 k / (k : ℝ) ^ (1 : ℝ) =
          if k = 1 then 1 else 0 := by
    intro k hk
    rcases eq_or_ne k 1 with rfl | hk1
    · simp
    · have hp : k.minFac.Prime := Nat.minFac_prime hk1
      have hp_gt : (0 : ℝ) < k.minFac := by exact_mod_cast hp.pos
      have hr0 : resonatorCoeff 0 k = 0 :=
        resonatorCoeff_eq_zero_of_dvd_of_gt hp hp_gt (Nat.minFac_dvd k)
      simp [hk1, hr0]
  rw [Finset.sum_congr rfl hterm]
  simp

end Papers.arxiv_2607_04084
