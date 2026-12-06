module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16010.DedekindZetaIdentities
public import Papers.arxiv_2610_16010.WeightExpansions

import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic

/-!
# Comparison Weight and Shifted Stechkin Identities

Formalizes §3.0–§3.4 and the combined comparison-weight identity (`\label{Identity:5}`) of §4 in
Trudgian and Zuniga-Alterman (`arXiv:2610.16010v2`) under standard Lean axioms.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`).

* §3.0–§3.1 (`\label{delta_K}`, `\label{F1:def}`, Lemma 3.1 `\label{Identity:1}`): `deltaK`,
  `tildeF1`, `calF1`, `identity_one`.
* §3.2 (`\label{Hadamard2}`, `\label{F2:def}`, `\label{Identity:2:2}`, Lemma 3.2
  `\label{Identity:2}`): `paperXi_ofReal_eq`, `tildeF2`, `calF2`, `identity_two_unshifted`,
  `identity_two`.
* §3.3 (`\label{eq:F3def}`, Lemma 3.3 `\label{Identity:3}`): `tildeF3`, `calF3`, `identity_three`.
* §3.4 (`\label{IDD:1}`, `\label{IDD:2}`): `identity_idd_one`, `identity_idd_two`.
* §4 (`\label{Identity:5}`): `combinedF`, `summable_upper_phiWeight`, `identity_five`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Module NumberField NumberField.Hecke
  NumberField.InfinitePlace Set TauCeti Topology
open scoped ComplexConjugate NumberField

namespace Papers.arxiv_2610_16010

private lemma tsum_sub_mul_eq {α : Type*} {f g h : α → ℝ} (c : ℝ)
    (hf : Summable f) (hg : Summable g) (heq : ∀ x, f x - c * g x = h x) :
    (∑' x, f x) - c * (∑' x, g x) = ∑' x, h x := by
  rw [← tsum_mul_left, ← hf.tsum_sub (hg.mul_left c)]; exact tsum_congr heq

private lemma tsum_add_mul_eq {α : Type*} {f g h : α → ℝ} (c : ℝ)
    (hf : Summable f) (hg : Summable g) (heq : ∀ x, f x + c * g x = h x) :
    (∑' x, f x) + c * (∑' x, g x) = ∑' x, h x := by
  rw [← tsum_mul_left, ← hf.tsum_add (hg.mul_left c)]; exact tsum_congr heq

/-! ### 1. First Identity (§3.0–§3.1) -/

section FirstIdentity

/-- The discriminant scale $\delta_K = |d_K| / (2^{2 r_2} \pi^{n_K})$ (`\label{delta_K}`). -/
def deltaK (K : Type*) [Field K] [NumberField K] : ℝ :=
  ((discr K).natAbs : ℝ) / ((2 : ℝ) ^ (2 * nrComplexPlaces K) * Real.pi ^ (finrank ℚ K))

/-- Definitional unfolding of `deltaK`. -/
theorem deltaK_def (K : Type*) [Field K] [NumberField K] :
    deltaK K =
      ((discr K).natAbs : ℝ) / ((2 : ℝ) ^ (2 * nrComplexPlaces K) * Real.pi ^ (finrank ℚ K)) := by
  rfl

/-- Strict positivity $\delta_K > 0$ for every number field $K$. -/
theorem deltaK_pos (K : Type*) [Field K] [NumberField K] : 0 < deltaK K := by
  rw [deltaK_def]
  have hd : 0 < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  positivity

/-- Logarithmic expansion $\log \delta_K = \log |d_K| - r_1 \log \pi - 2 r_2 \log(2\pi)$. -/
theorem log_deltaK_eq (K : Type*) [Field K] [NumberField K] :
    Real.log (deltaK K) =
      Real.log ((discr K).natAbs : ℝ) - (nrRealPlaces K : ℝ) * Real.log Real.pi -
        2 * (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi) := by
  rw [deltaK_def]
  have hd : ((discr K).natAbs : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))).ne'
  rw [Real.log_div hd (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, ← card_add_two_mul_card_eq_rank (K := K),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
  push_cast; ring

/-- The archimedean/zeta functional $\widetilde{F}_1(\sigma)$ of §3.1. -/
def tildeF1 (K : Type*) [Field K] [NumberField K] (σ : ℝ) : ℝ :=
  -(nrRealPlaces K : ℝ) / 2 * Real.digamma (σ / 2) -
    (nrComplexPlaces K : ℝ) * Real.digamma σ -
    1 / σ - 1 / (σ - 1) - (logDeriv (dedekindZeta K) σ).re

/-- Definitional unfolding of `tildeF1`. -/
theorem tildeF1_def (K : Type*) [Field K] [NumberField K] (σ : ℝ) :
    tildeF1 K σ =
      -(nrRealPlaces K : ℝ) / 2 * Real.digamma (σ / 2) -
        (nrComplexPlaces K : ℝ) * Real.digamma σ -
        1 / σ - 1 / (σ - 1) - (logDeriv (dedekindZeta K) σ).re := by
  rfl

/-- The shifted Stechkin functional $\mathcal{F}_1(\sigma_0; h, \eta)$ (`\label{F1:def}`). -/
def calF1 (K : Type*) [Field K] [NumberField K] (σ₀ h η : ℝ) : ℝ :=
  tildeF1 K σ₀ - η * tildeF1 K (σ₀ + h)

/-- Definitional unfolding of `calF1`. -/
theorem calF1_def (K : Type*) [Field K] [NumberField K] (σ₀ h η : ℝ) :
    calF1 K σ₀ h η = tildeF1 K σ₀ - η * tildeF1 K (σ₀ + h) := by
  rfl

/-- **Lemma 3.1 (`\label{Identity:1}`)**: shifted Landau–Stark–Stechkin identity for
$\sigma_0 > 1$ and $h \ge 0$. -/
theorem identity_one {K : Type*} [Field K] [NumberField K] {σ₀ h η : ℝ}
    (hσ₀ : 1 < σ₀) (hh : 0 ≤ h) :
    ((1 - η) / 2) * Real.log (deltaK K) =
      calF1 K σ₀ h η +
        (∑' ρ : realNontrivialZeros K,
          (zeroMult K ρ : ℝ) * (1 / (σ₀ - ρ.1.re) - η / (σ₀ + h - ρ.1.re))) +
        (∑' ρ : upperNontrivialZeros K,
          (zeroMult K ρ : ℝ) *
            (2 * (σ₀ - ρ.1.re) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) -
              2 * η * (σ₀ + h - ρ.1.re) / ((σ₀ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) := by
  have hls := landau_stark_stechkin_real (K := K) (η := η) hσ₀ (by linarith : 1 < σ₀ + h)
  have hreal :
      (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) * ((σ₀ - ρ.1.re)⁻¹ - η * (σ₀ + h - ρ.1.re)⁻¹)) =
      ∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) * (1 / (σ₀ - ρ.1.re) - η / (σ₀ + h - ρ.1.re)) :=
    tsum_congr fun ρ ↦ by rw [one_div, div_eq_mul_inv]
  rw [hreal] at hls
  rw [log_deltaK_eq, calF1_def, tildeF1_def, tildeF1_def]
  linear_combination hls / 2

end FirstIdentity

/-! ### 2. Second Identity (§3.2) -/

section SecondIdentity

private lemma dedekindZeta_ofReal_pos_and_im {K : Type*} [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    0 < (dedekindZeta K (σ : ℂ)).re ∧ (dedekindZeta K (σ : ℂ)).im = 0 := by
  rw [TauCeti.dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub (K := K) hσ,
    Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Real.exp_pos _, rfl⟩

/-- Explicit real-valued archimedean factorization of $\xi_K(\sigma) = \sigma(\sigma - 1)
\Lambda_K(\sigma)$ for real $\sigma > 1$ (`\label{Hadamard2}`). -/
theorem paperXi_ofReal_eq {K : Type*} [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    paperXi K (σ : ℂ) =
      ((deltaK K ^ (σ / 2) * Real.Gamma (σ / 2) ^ nrRealPlaces K *
          Real.Gamma σ ^ nrComplexPlaces K * (dedekindZeta K (σ : ℂ)).re *
          σ * (σ - 1) : ℝ) : ℂ) := by
  have hσ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hσ).ne'
  have hσ1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  rw [paperXi_eq_mul_paperLambda K hσ0 hσ1, paperLambda_eq_of_one_lt_re (by simpa using hσ)]
  have hζ_eq : dedekindZeta K (σ : ℂ) = ((dedekindZeta K (σ : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [(dedekindZeta_ofReal_pos_and_im hσ).2])
  have hd_nn : (0 : ℝ) ≤ ((discr K).natAbs : ℝ) := Nat.cast_nonneg _
  have hpi_nn : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  rw [hζ_eq, show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_cpow hd_nn,
    ← Complex.ofReal_cpow hpi_nn, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hreal :
      σ * (σ - 1) * (((discr K).natAbs : ℝ) ^ (σ / 2) *
          (Real.Gamma (σ / 2) / Real.pi ^ (σ / 2)) ^ nrRealPlaces K *
          (Real.Gamma σ / (2 * Real.pi) ^ σ) ^ nrComplexPlaces K *
          (dedekindZeta K (σ : ℂ)).re) =
        deltaK K ^ (σ / 2) * Real.Gamma (σ / 2) ^ nrRealPlaces K *
          Real.Gamma σ ^ nrComplexPlaces K * (dedekindZeta K (σ : ℂ)).re * σ * (σ - 1) := by
    rw [deltaK_def]
    have hden :
        ((2 : ℝ) ^ (2 * nrComplexPlaces K) * Real.pi ^ (finrank ℚ K)) ^ (σ / 2) =
          (Real.pi ^ (σ / 2)) ^ nrRealPlaces K * ((2 * Real.pi) ^ σ) ^ nrComplexPlaces K := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_natCast Real.pi, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul hpi_nn, ← Real.rpow_natCast (Real.pi ^ (σ / 2)), ← Real.rpow_mul hpi_nn,
        ← Real.rpow_natCast ((2 * Real.pi) ^ σ),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpi_nn, ← mul_assoc, mul_comm (Real.pi ^ _),
        mul_assoc, ← Real.rpow_add Real.pi_pos, ← card_add_two_mul_card_eq_rank (K := K)]
      congr 1 <;> (congr 1; push_cast; ring)
    rw [Real.div_rpow hd_nn (by positivity), hden, div_pow, div_pow]
    field_simp [(by positivity : (Real.pi ^ (σ / 2)) ^ nrRealPlaces K ≠ 0),
      (by positivity : ((2 * Real.pi) ^ σ) ^ nrComplexPlaces K ≠ 0)]
  exact_mod_cast hreal

/-- Reality and strict positivity of $\xi_K(\sigma)$ for real $\sigma > 1$. -/
theorem paperXi_ofReal_pos {K : Type*} [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    0 < (paperXi K (σ : ℂ)).re ∧ (paperXi K (σ : ℂ)).im = 0 := by
  rw [paperXi_ofReal_eq hσ, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hδ := Real.rpow_pos_of_pos (deltaK_pos K) (σ / 2)
  have hΓ1 := pow_pos (Real.Gamma_pos_of_pos (by linarith : 0 < σ / 2)) (nrRealPlaces K)
  have hΓ2 := pow_pos (Real.Gamma_pos_of_pos (by linarith : 0 < σ)) (nrComplexPlaces K)
  have hζ := (dedekindZeta_ofReal_pos_and_im (K := K) hσ).1
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  positivity

/-- The archimedean/zeta functional $\widetilde{F}_2(\sigma_0, \sigma_1)$ of §3.2. -/
def tildeF2 (K : Type*) [Field K] [NumberField K] (σ₀ σ₁ : ℝ) : ℝ :=
  (nrRealPlaces K : ℝ) * Real.log (Real.Gamma (σ₁ / 2) / Real.Gamma (σ₀ / 2)) +
    (nrComplexPlaces K : ℝ) * Real.log (Real.Gamma σ₁ / Real.Gamma σ₀) +
    Real.log (((dedekindZeta K (σ₁ : ℂ)).re * (σ₁ - 1)) /
      ((dedekindZeta K (σ₀ : ℂ)).re * (σ₀ - 1))) +
    Real.log (σ₁ / σ₀)

/-- Definitional unfolding of `tildeF2`. -/
theorem tildeF2_def (K : Type*) [Field K] [NumberField K] (σ₀ σ₁ : ℝ) :
    tildeF2 K σ₀ σ₁ =
      (nrRealPlaces K : ℝ) * Real.log (Real.Gamma (σ₁ / 2) / Real.Gamma (σ₀ / 2)) +
        (nrComplexPlaces K : ℝ) * Real.log (Real.Gamma σ₁ / Real.Gamma σ₀) +
        Real.log (((dedekindZeta K (σ₁ : ℂ)).re * (σ₁ - 1)) /
          ((dedekindZeta K (σ₀ : ℂ)).re * (σ₀ - 1))) +
        Real.log (σ₁ / σ₀) := by
  rfl

/-- The shifted Stechkin functional $\mathcal{F}_2(\sigma_0, \sigma_1; h, \eta)$
(`\label{F2:def}`). -/
def calF2 (K : Type*) [Field K] [NumberField K] (σ₀ σ₁ h η : ℝ) : ℝ :=
  tildeF2 K σ₀ σ₁ - η * tildeF2 K (σ₀ + h) (σ₁ + h)

/-- Definitional unfolding of `calF2`. -/
theorem calF2_def (K : Type*) [Field K] [NumberField K] (σ₀ σ₁ h η : ℝ) :
    calF2 K σ₀ σ₁ h η = tildeF2 K σ₀ σ₁ - η * tildeF2 K (σ₀ + h) (σ₁ + h) := by
  rfl

private lemma log_paperXi_div_eq_tildeF2 {K : Type*} [Field K] [NumberField K]
    {σ₀ σ₁ : ℝ} (hσ₀ : 1 < σ₀) (hσ₁ : 1 < σ₁) :
    Real.log ((paperXi K (σ₁ : ℂ)).re / (paperXi K (σ₀ : ℂ)).re) =
      ((σ₁ - σ₀) / 2) * Real.log (deltaK K) + tildeF2 K σ₀ σ₁ := by
  have hδ := deltaK_pos K
  have hΓ0h := Real.Gamma_pos_of_pos (by linarith : 0 < σ₀ / 2)
  have hΓ1h := Real.Gamma_pos_of_pos (by linarith : 0 < σ₁ / 2)
  have hΓ0 := Real.Gamma_pos_of_pos (by linarith : 0 < σ₀)
  have hΓ1 := Real.Gamma_pos_of_pos (by linarith : 0 < σ₁)
  have hζ0 := (dedekindZeta_ofReal_pos_and_im (K := K) hσ₀).1
  have hζ1 := (dedekindZeta_ofReal_pos_and_im (K := K) hσ₁).1
  have hratio :
      (paperXi K (σ₁ : ℂ)).re / (paperXi K (σ₀ : ℂ)).re =
        deltaK K ^ ((σ₁ - σ₀) / 2) *
          (Real.Gamma (σ₁ / 2) / Real.Gamma (σ₀ / 2)) ^ nrRealPlaces K *
          (Real.Gamma σ₁ / Real.Gamma σ₀) ^ nrComplexPlaces K *
          (((dedekindZeta K (σ₁ : ℂ)).re * (σ₁ - 1)) /
            ((dedekindZeta K (σ₀ : ℂ)).re * (σ₀ - 1))) * (σ₁ / σ₀) := by
    rw [paperXi_ofReal_eq hσ₁, paperXi_ofReal_eq hσ₀, Complex.ofReal_re, Complex.ofReal_re,
      show (σ₁ - σ₀) / 2 = σ₁ / 2 - σ₀ / 2 by ring, Real.rpow_sub hδ, div_pow, div_pow]
    field_simp [(Real.rpow_pos_of_pos hδ _).ne', (pow_pos hΓ0h _).ne', (pow_pos hΓ0 _).ne',
      hζ0.ne', (by linarith : 0 < σ₀).ne', (by linarith : 0 < σ₀ - 1).ne']
  rw [hratio, tildeF2_def]
  have h1 : deltaK K ^ ((σ₁ - σ₀) / 2) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have h2 : (Real.Gamma (σ₁ / 2) / Real.Gamma (σ₀ / 2)) ^ nrRealPlaces K ≠ 0 :=
    (pow_pos (div_pos hΓ1h hΓ0h) _).ne'
  have h3 : (Real.Gamma σ₁ / Real.Gamma σ₀) ^ nrComplexPlaces K ≠ 0 :=
    (pow_pos (div_pos hΓ1 hΓ0) _).ne'
  have h4 : ((dedekindZeta K (σ₁ : ℂ)).re * (σ₁ - 1)) /
      ((dedekindZeta K (σ₀ : ℂ)).re * (σ₀ - 1)) ≠ 0 :=
    (div_pos (mul_pos hζ1 (by linarith)) (mul_pos hζ0 (by linarith))).ne'
  have h5 : σ₁ / σ₀ ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  rw [Real.log_mul (by positivity) h5, Real.log_mul (by positivity) h4,
    Real.log_mul (by positivity) h3, Real.log_mul h1 h2,
    Real.log_rpow hδ, Real.log_pow, Real.log_pow]
  ring

/-- Summability of the conjugate-paired logarithmic zero sum over `upperNontrivialZeros K` for
$1 < \sigma_0 < \sigma_1$. -/
theorem summable_upper_real_zero_log {K : Type*} [Field K] [NumberField K]
    {σ₀ σ₁ : ℝ} (hσ₀ : 1 < σ₀) (hσ₀₁ : σ₀ < σ₁) :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) *
        Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) := by
  set M : ℝ := (σ₁ - σ₀) * (σ₁ + σ₀) / (2 * (σ₀ - 1))
  refine Summable.of_nonneg_of_le (fun ρ ↦ ?_) (fun ρ ↦ ?_)
    ((summable_upper_real_zero_inv (K := K) hσ₀).mul_left M)
  · have hmem := mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp ρ.2).1
    have h0 : 0 < σ₀ - ρ.1.re := by linarith [hmem.2.1]
    have hden : 0 < (σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by positivity
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg ((one_le_div hden).mpr (by nlinarith)))
  · have hmem := mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp ρ.2).1
    have hσ01 : 0 < σ₀ - 1 := by linarith
    have h0_pos : 0 < σ₀ - ρ.1.re := by linarith [hmem.2.1]
    have h1_pos : 0 < σ₁ - ρ.1.re := by linarith [hmem.2.1]
    have hden : 0 < (σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by positivity
    have hnum : 0 < (σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by positivity
    have hlog :
        Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) ≤
          ((σ₁ - σ₀) * (σ₁ + σ₀ - 2 * ρ.1.re)) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) :=
      (Real.log_le_sub_one_of_pos (div_pos hnum hden)).trans_eq (by field_simp [hden.ne']; ring)
    have hcmp : (σ₁ - σ₀) * (σ₁ + σ₀ - 2 * ρ.1.re) ≤ M * (2 * (σ₀ - ρ.1.re)) := by
      have h1 : (σ₁ - σ₀) * (σ₁ + σ₀ - 2 * ρ.1.re) ≤ (σ₁ - σ₀) * (σ₁ + σ₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hmem.1]) (sub_nonneg.mpr hσ₀₁.le)
      have h2 : (σ₁ - σ₀) * (σ₁ + σ₀) ≤
          (σ₁ - σ₀) * (σ₁ + σ₀) * ((σ₀ - ρ.1.re) / (σ₀ - 1)) :=
        le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr hσ₀₁.le) (by linarith))
          ((one_le_div hσ01).mpr (by linarith [hmem.2.1]))
      have h3 : (σ₁ - σ₀) * (σ₁ + σ₀) * ((σ₀ - ρ.1.re) / (σ₀ - 1)) =
          M * (2 * (σ₀ - ρ.1.re)) := by dsimp [M]; field_simp [hσ01.ne']
      linarith
    have hdiv := (div_le_div_of_nonneg_right hcmp hden.le).trans_eq (mul_div_assoc _ _ _)
    calc (zeroMult K ρ : ℝ) *
            Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2))
        ≤ (zeroMult K ρ : ℝ) *
            (M * (2 * (σ₀ - ρ.1.re) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) :=
          mul_le_mul_of_nonneg_left (hlog.trans hdiv) (Nat.cast_nonneg _)
      _ = M * ((zeroMult K ρ : ℝ) *
            (2 * (σ₀ - ρ.1.re) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) := by ring

private lemma hadamard_pair_ofReal (σ : ℝ) (ρ : ℂ) (hρ : ρ ≠ 0) :
    (1 - (σ : ℂ) / ρ) * (1 - (σ : ℂ) / starRingEnd ℂ ρ) =
      ((((σ - ρ.re) ^ 2 + ρ.im ^ 2) / (ρ.re ^ 2 + ρ.im ^ 2) : ℝ) : ℂ) := by
  have hρc : starRingEnd ℂ ρ ≠ 0 := (map_ne_zero _).mpr hρ
  have hnorm_pos : 0 < ρ.re ^ 2 + ρ.im ^ 2 := by
    have h := Complex.ext_iff.not.mp hρ
    simp only [Complex.zero_re, Complex.zero_im, not_and_or] at h
    rcases h with hre | him
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hre) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him)
  have hnorm_c : ((ρ.re ^ 2 + ρ.im ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  rw [Complex.ofReal_div]
  field_simp [hρ, hρc, hnorm_c]
  apply Complex.ext <;>
    simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;>
    ring

/-- **Unshifted Second Identity (`\label{Identity:2:2}`)**: comparison of $\xi_K(\sigma_1)$ and
$\xi_K(\sigma_0)$ for $1 < \sigma_0 < \sigma_1$. -/
theorem identity_two_unshifted {K : Type*} [Field K] [NumberField K]
    {σ₀ σ₁ : ℝ} (hσ₀ : 1 < σ₀) (hσ₀₁ : σ₀ < σ₁) :
    ((σ₁ - σ₀) / 2) * Real.log (deltaK K) + tildeF2 K σ₀ σ₁ =
      (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) * Real.log ((σ₁ - ρ.1.re) / (σ₀ - ρ.1.re))) +
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) := by
  have hσ₁ : 1 < σ₁ := hσ₀.trans hσ₀₁
  rw [← log_paperXi_div_eq_tildeF2 hσ₀ hσ₁]
  obtain ⟨C, hC_pos, hXi⟩ := paperXi_eq_grouped_tprod K
  have hXi0 := hXi (σ₀ : ℂ)
  have hXi1 := hXi (σ₁ : ℂ)
  have hXi0_pos := paperXi_ofReal_pos (K := K) hσ₀
  have hXi1_pos := paperXi_ofReal_pos (K := K) hσ₁
  have hXi0_ne : paperXi K (σ₀ : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [hXi0_pos.1]
  have hP0_up_ne :
      (∏' ρ : upperNontrivialZeros K,
        ((1 - (σ₀ : ℂ) / (ρ : ℂ)) * (1 - (σ₀ : ℂ) / starRingEnd ℂ (ρ : ℂ))) ^
          zeroMult K ρ) ≠ 0 := fun hz ↦ hXi0_ne (by rw [hz, mul_zero] at hXi0; exact hXi0)
  have hP0_re_ne :
      (∏' ρ : realNontrivialZeros K, (1 - (σ₀ : ℂ) / (ρ : ℂ)) ^ zeroMult K ρ) ≠ 0 :=
    fun hz ↦ hXi0_ne (by rw [hz, mul_zero, zero_mul] at hXi0; exact hXi0)
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  set L_real : ℝ := ∑' ρ : realNontrivialZeros K,
    (zeroMult K ρ : ℝ) * Real.log ((σ₁ - ρ.1.re) / (σ₀ - ρ.1.re))
  set L_up : ℝ := ∑' ρ : upperNontrivialZeros K,
    (zeroMult K ρ : ℝ) *
      Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2))
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  have hratio_real :
      (∏' ρ : realNontrivialZeros K, (1 - (σ₁ : ℂ) / (ρ : ℂ)) ^ zeroMult K ρ) /
        (∏' ρ : realNontrivialZeros K, (1 - (σ₀ : ℂ) / (ρ : ℂ)) ^ zeroMult K ρ) =
        ((Real.exp L_real : ℝ) : ℂ) := by
    have hprod_div :=
      (Multipliable.of_finite (f := fun ρ : realNontrivialZeros K ↦
        (1 - (σ₁ : ℂ) / (ρ : ℂ)) ^ zeroMult K ρ)).hasProd.div₀
      (Multipliable.of_finite (f := fun ρ : realNontrivialZeros K ↦
        (1 - (σ₀ : ℂ) / (ρ : ℂ)) ^ zeroMult K ρ)).hasProd hP0_re_ne
    have hexp_prod :=
      ((Summable.of_finite (f := fun ρ : realNontrivialZeros K ↦
        (zeroMult K ρ : ℝ) * Real.log ((σ₁ - ρ.1.re) / (σ₀ - ρ.1.re)))).hasSum.rexp).map
        Complex.ofRealHom Complex.continuous_ofReal
    refine hprod_div.unique (hexp_prod.congr_fun fun ρ ↦ ?_)
    have hmem := mem_realNontrivialZeros_iff.mp ρ.2
    have hnt := mem_nontrivialZeros_iff.mp hmem.1
    set β : ℝ := ρ.1.re
    have hρ_eq : (ρ : ℂ) = (β : ℂ) := Complex.ext rfl (by simp [hmem.2])
    have h0 : 0 < σ₀ - β := by linarith [hnt.2.1]
    have h1 : 0 < σ₁ - β := by linarith [hnt.2.1]
    change _ = ((Real.exp ((zeroMult K ρ : ℝ) * Real.log ((σ₁ - β) / (σ₀ - β))) : ℝ) : ℂ)
    rw [Real.exp_nat_mul, Real.exp_log (div_pos h1 h0), Complex.ofReal_pow, ← div_pow]
    congr 1
    rw [hρ_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub]
    have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnt.1.ne'
    have hsub0_ne : (σ₀ : ℂ) - (β : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr h0.ne'
    have hsub0_ne' : (β : ℂ) - (σ₀ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
    have h1sub_ne : (1 : ℂ) - (σ₀ : ℂ) / (β : ℂ) ≠ 0 := fun h ↦ by
      have h' : (β : ℂ) - (σ₀ : ℂ) = 0 := by
        have := congrArg (· * (β : ℂ)) h
        simpa [sub_mul, div_mul_cancel₀ _ hβ_ne] using this
      exact hsub0_ne' h'
    field_simp [hβ_ne, hsub0_ne, hsub0_ne', h1sub_ne]; ring
  have hratio_up :
      (∏' ρ : upperNontrivialZeros K,
          ((1 - (σ₁ : ℂ) / (ρ : ℂ)) * (1 - (σ₁ : ℂ) / starRingEnd ℂ (ρ : ℂ))) ^ zeroMult K ρ) /
        (∏' ρ : upperNontrivialZeros K,
          ((1 - (σ₀ : ℂ) / (ρ : ℂ)) * (1 - (σ₀ : ℂ) / starRingEnd ℂ (ρ : ℂ))) ^ zeroMult K ρ) =
        ((Real.exp L_up : ℝ) : ℂ) := by
    have hprod_div :=
      ((multipliable_upperZeros_pair K (σ₁ : ℂ)).hasProd).div₀
        ((multipliable_upperZeros_pair K (σ₀ : ℂ)).hasProd) hP0_up_ne
    have hexp_prod :=
      (((summable_upper_real_zero_log (K := K) hσ₀ hσ₀₁).hasSum).rexp).map
        Complex.ofRealHom Complex.continuous_ofReal
    refine hprod_div.unique (hexp_prod.congr_fun fun ρ ↦ ?_)
    have hnt := mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp ρ.2).1
    have hρ_ne : (ρ : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [hnt.1]
    have h0 : 0 < σ₀ - ρ.1.re := by linarith [hnt.2.1]
    have h1 : 0 < σ₁ - ρ.1.re := by linarith [hnt.2.1]
    have hden0 : 0 < (σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by positivity
    have hden1 : 0 < (σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by positivity
    have hnorm : 0 < ρ.1.re ^ 2 + ρ.1.im ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hnt.1) (sq_nonneg _)
    change _ = ((Real.exp ((zeroMult K ρ : ℝ) *
      Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) : ℝ) : ℂ)
    rw [Real.exp_nat_mul, Real.exp_log (div_pos hden1 hden0), Complex.ofReal_pow, ← div_pow,
      hadamard_pair_ofReal σ₁ ρ.1 hρ_ne, hadamard_pair_ofReal σ₀ ρ.1 hρ_ne, ← Complex.ofReal_div]
    congr 2; field_simp [hden0.ne', hnorm.ne']
  have hXi_div :
      paperXi K (σ₁ : ℂ) / paperXi K (σ₀ : ℂ) = ((Real.exp (L_real + L_up) : ℝ) : ℂ) := by
    rw [hXi1, hXi0, Real.exp_add, Complex.ofReal_mul, ← hratio_real, ← hratio_up]
    field_simp [hC_ne, hP0_re_ne, hP0_up_ne]
  have hre_div :
      (paperXi K (σ₁ : ℂ)).re / (paperXi K (σ₀ : ℂ)).re = Real.exp (L_real + L_up) := by
    have h1 : paperXi K (σ₁ : ℂ) = ((paperXi K (σ₁ : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [hXi1_pos.2])
    have h0 : paperXi K (σ₀ : ℂ) = ((paperXi K (σ₀ : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [hXi0_pos.2])
    rw [h1, h0, ← Complex.ofReal_div] at hXi_div
    exact Complex.ofReal_injective hXi_div
  rw [hre_div, Real.log_exp]

/-- **Lemma 3.2 (`\label{Identity:2}`)**: shifted Stechkin deformation of the Hadamard ratio
identity for $1 < \sigma_0 < \sigma_1$ and $h \ge 0$. -/
theorem identity_two {K : Type*} [Field K] [NumberField K] {σ₀ σ₁ h η : ℝ}
    (hσ₀ : 1 < σ₀) (hσ₀₁ : σ₀ < σ₁) (hh : 0 ≤ h) :
    ((1 - η) * (σ₁ - σ₀) / 2) * Real.log (deltaK K) + calF2 K σ₀ σ₁ h η =
      (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (Real.log ((σ₁ - ρ.1.re) / (σ₀ - ρ.1.re)) -
            η * Real.log ((σ₁ + h - ρ.1.re) / (σ₀ + h - ρ.1.re)))) +
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) -
            η * Real.log (((σ₁ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2) /
              ((σ₀ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2)))) := by
  have h1 := identity_two_unshifted (K := K) hσ₀ hσ₀₁
  have h2 := identity_two_unshifted (K := K) (by linarith : 1 < σ₀ + h)
    (by linarith : σ₀ + h < σ₁ + h)
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  rw [calF2_def,
    ← tsum_sub_mul_eq η
      (f := fun ρ : realNontrivialZeros K ↦
        (zeroMult K ρ : ℝ) * Real.log ((σ₁ - ρ.1.re) / (σ₀ - ρ.1.re)))
      (g := fun ρ : realNontrivialZeros K ↦
        (zeroMult K ρ : ℝ) * Real.log ((σ₁ + h - ρ.1.re) / (σ₀ + h - ρ.1.re)))
      Summable.of_finite Summable.of_finite (fun _ ↦ by ring),
    ← tsum_sub_mul_eq η (summable_upper_real_zero_log (K := K) hσ₀ hσ₀₁)
      (summable_upper_real_zero_log (K := K) (by linarith : 1 < σ₀ + h)
        (by linarith : σ₀ + h < σ₁ + h)) (fun _ ↦ by ring)]
  linear_combination h1 - η * h2

end SecondIdentity

/-! ### 3. Third Identity (§3.3) -/

section ThirdIdentity

/-- The differentiated archimedean/zeta functional $\widetilde{F}_3(\sigma)$ of §3.3. -/
def tildeF3 (K : Type*) [Field K] [NumberField K] (σ : ℝ) : ℝ :=
  -(nrRealPlaces K : ℝ) / 4 * Real.polygamma 1 (σ / 2) -
    (nrComplexPlaces K : ℝ) * Real.polygamma 1 σ +
    1 / σ ^ 2 + 1 / (σ - 1) ^ 2 - (deriv (logDeriv (dedekindZeta K)) σ).re

/-- Definitional unfolding of `tildeF3`. -/
theorem tildeF3_def (K : Type*) [Field K] [NumberField K] (σ : ℝ) :
    tildeF3 K σ =
      -(nrRealPlaces K : ℝ) / 4 * Real.polygamma 1 (σ / 2) -
        (nrComplexPlaces K : ℝ) * Real.polygamma 1 σ +
        1 / σ ^ 2 + 1 / (σ - 1) ^ 2 - (deriv (logDeriv (dedekindZeta K)) σ).re := by
  rfl

/-- The shifted Stechkin functional $\mathcal{F}_3(\sigma_2; h, \eta)$ (`\label{eq:F3def}`). -/
def calF3 (K : Type*) [Field K] [NumberField K] (σ₂ h η : ℝ) : ℝ :=
  tildeF3 K σ₂ - η * tildeF3 K (σ₂ + h)

/-- Definitional unfolding of `calF3`. -/
theorem calF3_def (K : Type*) [Field K] [NumberField K] (σ₂ h η : ℝ) :
    calF3 K σ₂ h η = tildeF3 K σ₂ - η * tildeF3 K (σ₂ + h) := by
  rfl

/-- **Lemma 3.3 (`\label{Identity:3}`)**: differentiated shifted Landau–Stark–Stechkin identity
for $\sigma_2 > 1$ and $h \ge 0$. -/
theorem identity_three {K : Type*} [Field K] [NumberField K] {σ₂ h η : ℝ}
    (hσ₂ : 1 < σ₂) (hh : 0 ≤ h) :
    calF3 K σ₂ h η =
      (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) * (1 / (σ₂ - ρ.1.re) ^ 2 - η / (σ₂ + h - ρ.1.re) ^ 2)) +
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (2 * ((σ₂ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / (ρ.1.im ^ 2 + (σ₂ - ρ.1.re) ^ 2) ^ 2 -
            2 * η * ((σ₂ + h - ρ.1.re) ^ 2 - ρ.1.im ^ 2) /
              (ρ.1.im ^ 2 + (σ₂ + h - ρ.1.re) ^ 2) ^ 2)) := by
  have hd := landau_stark_stechkin_deriv_real (K := K) (η := η) hσ₂ (by linarith : 1 < σ₂ + h)
  rw [tsum_congr fun ρ : realNontrivialZeros K ↦
      show (zeroMult K ρ : ℝ) * ((σ₂ - ρ.1.re)⁻¹ ^ 2 - η * (σ₂ + h - ρ.1.re)⁻¹ ^ 2) =
        (zeroMult K ρ : ℝ) * (1 / (σ₂ - ρ.1.re) ^ 2 - η / (σ₂ + h - ρ.1.re) ^ 2) by
        rw [inv_pow, inv_pow, one_div, div_eq_mul_inv],
    tsum_congr fun ρ : upperNontrivialZeros K ↦ by
      rw [add_comm ((σ₂ - ρ.1.re) ^ 2), add_comm ((σ₂ + h - ρ.1.re) ^ 2)]] at hd
  rw [calF3_def, tildeF3_def, tildeF3_def]
  linear_combination -hd

end ThirdIdentity

/-! ### 4. Asymptotic Expansion and Elimination Identities (§3.4) -/

section ComparisonIdentities

private lemma summable_upper_inv_shifted {K : Type*} [Field K] [NumberField K]
    {σ₀ h η : ℝ} (hσ₀ : 1 < σ₀) (hh : 0 ≤ h) :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) *
        (2 * (σ₀ - ρ.1.re) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) -
          2 * η * (σ₀ + h - ρ.1.re) / ((σ₀ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) :=
  ((summable_upper_real_zero_inv (K := K) hσ₀).sub
    ((summable_upper_real_zero_inv (K := K) (by linarith : 1 < σ₀ + h)).mul_left η)).congr
    fun _ ↦ by ring

private lemma summable_upper_log_shifted {K : Type*} [Field K] [NumberField K]
    {σ₀ σ₁ h η : ℝ} (hσ₀ : 1 < σ₀) (hσ₀₁ : σ₀ < σ₁) (hh : 0 ≤ h) :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) *
        (Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) -
          η * Real.log (((σ₁ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2) /
            ((σ₀ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) :=
  ((summable_upper_real_zero_log (K := K) hσ₀ hσ₀₁).sub
    ((summable_upper_real_zero_log (K := K) (by linarith : 1 < σ₀ + h)
      (by linarith : σ₀ + h < σ₁ + h)).mul_left η)).congr fun _ ↦ by ring

private lemma summable_upper_inv_sq_shifted {K : Type*} [Field K] [NumberField K]
    {σ₂ h η : ℝ} (hσ₂ : 1 < σ₂) (hh : 0 ≤ h) :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) *
        (2 * ((σ₂ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / (ρ.1.im ^ 2 + (σ₂ - ρ.1.re) ^ 2) ^ 2 -
          2 * η * ((σ₂ + h - ρ.1.re) ^ 2 - ρ.1.im ^ 2) /
            (ρ.1.im ^ 2 + (σ₂ + h - ρ.1.re) ^ 2) ^ 2) := by
  refine ((summable_upper_real_zero_inv_sq (K := K) hσ₂).sub
    ((summable_upper_real_zero_inv_sq (K := K) (by linarith : 1 < σ₂ + h)).mul_left η)).congr
    fun ρ ↦ ?_
  rw [add_comm ((σ₂ - ρ.1.re) ^ 2), add_comm ((σ₂ + h - ρ.1.re) ^ 2)]; ring

/-- Summability of $\sum_{\gamma > 0} m(\rho) / \gamma^2$ over upper half-plane zeros. -/
theorem summable_upper_zero_inv_im_sq (K : Type*) [Field K] [NumberField K] :
    Summable fun ρ : upperNontrivialZeros K ↦ (zeroMult K ρ : ℝ) / ρ.1.im ^ 2 := by
  classical
  let tail : Set (upperNontrivialZeros K) := {ρ | 1 ≤ ρ.1.im}
  have hfin : tailᶜ.Finite := by
    have hsub : Subtype.val '' tailᶜ ⊆ upperZerosLE K 1 := by
      rintro _ ⟨ρ, hρ, rfl⟩
      have hup := mem_upperNontrivialZeros_iff.mp ρ.2
      exact mem_upperZerosLE_iff.mpr ⟨hup.1, hup.2, le_of_not_ge hρ⟩
    exact ((upperZerosLE_finite K 1).subset hsub).of_finite_image Subtype.val_injective.injOn
  let f : upperNontrivialZeros K → ℝ := fun ρ ↦ (zeroMult K ρ : ℝ) / ρ.1.im ^ 2
  have htail : Summable (f ∘ (Subtype.val : tail → upperNontrivialZeros K)) := by
    have hdom := ((summable_upper_real_zero_inv (K := K) one_lt_two).mul_left (5 / 2 : ℝ)).subtype
      (fun ρ : upperNontrivialZeros K ↦ 1 ≤ ρ.1.im)
    refine Summable.of_nonneg_of_le (fun ρ ↦ by dsimp [f]; positivity) (fun ρ ↦ ?_) hdom
    have hmem := mem_nontrivialZeros_iff.mp (mem_upperNontrivialZeros_iff.mp ρ.1.2).1
    have him : 1 ≤ ρ.1.1.im := ρ.2
    have h2b1 : 1 < 2 - ρ.1.1.re := by linarith [hmem.2.1]
    have h2b2 : 2 - ρ.1.1.re < 2 := by linarith [hmem.1]
    have hden_pos : 0 < (2 - ρ.1.1.re) ^ 2 + ρ.1.1.im ^ 2 := by positivity
    have hfrac : 1 / ρ.1.1.im ^ 2 ≤
        (5 / 2 : ℝ) * (2 * (2 - ρ.1.1.re) / ((2 - ρ.1.1.re) ^ 2 + ρ.1.1.im ^ 2)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
    calc f ρ.1 = (zeroMult K ρ.1 : ℝ) * (1 / ρ.1.1.im ^ 2) := by dsimp [f]; ring
      _ ≤ (zeroMult K ρ.1 : ℝ) *
            ((5 / 2 : ℝ) * (2 * (2 - ρ.1.1.re) / ((2 - ρ.1.1.re) ^ 2 + ρ.1.1.im ^ 2))) :=
          mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      _ = _ := by dsimp [Function.comp_apply]; ring
  have h1 := summable_subtype_iff_indicator.mp htail
  have : Finite (tailᶜ : Set (upperNontrivialZeros K)) := hfin.to_subtype
  have h2 := summable_subtype_iff_indicator.mp
    (Summable.of_finite (f := f ∘ (Subtype.val : (tailᶜ : Set _) → upperNontrivialZeros K)))
  refine (h1.add h2).congr fun ρ ↦ ?_
  by_cases hρ : ρ ∈ tail <;> simp [Set.indicator, hρ, f]

private lemma abs_deriv_single_sub_le (a γ : ℝ) (hγ : 0 < γ) :
    |2 * (a ^ 2 - γ ^ 2) / (γ ^ 2 + a ^ 2) ^ 2 - (-2 / γ ^ 2)| ≤ 6 * a ^ 2 / γ ^ 4 := by
  have hden : 0 < γ ^ 2 + a ^ 2 := by positivity
  have hγ2 : 0 < γ ^ 2 := by positivity
  have heq :
      2 * (a ^ 2 - γ ^ 2) / (γ ^ 2 + a ^ 2) ^ 2 - (-2 / γ ^ 2) =
        (6 * a ^ 2 * γ ^ 2 + 2 * a ^ 4) / (γ ^ 2 * (γ ^ 2 + a ^ 2) ^ 2) := by
    field_simp [hden.ne', hγ2.ne']; ring
  rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hnonneg : 0 ≤ 10 * a ^ 4 * γ ^ 4 + 6 * a ^ 6 * γ ^ 2 := by positivity
  linarith

/-- Explicit pointwise form of `\label{IDD:1}` for $\beta \in [0, 1]$, $\gamma > 0$, $\sigma_2 > 1$,
and $h \ge 0$. -/
theorem identity_idd_one_pointwise {σ₂ β γ h η : ℝ}
    (hσ₂ : 1 < σ₂) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hh : 0 ≤ h) (hγ : 0 < γ) :
    |(2 * ((σ₂ - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ - β) ^ 2) ^ 2 -
        2 * η * ((σ₂ + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ + h - β) ^ 2) ^ 2) -
        (-2 * (1 - η) / γ ^ 2)| ≤
      (6 * σ₂ ^ 2 + 6 * |η| * (σ₂ + h) ^ 2) / γ ^ 4 := by
  have hsplit :
      (2 * ((σ₂ - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ - β) ^ 2) ^ 2 -
          2 * η * ((σ₂ + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ + h - β) ^ 2) ^ 2) -
          (-2 * (1 - η) / γ ^ 2) =
        (2 * ((σ₂ - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ - β) ^ 2) ^ 2 - (-2 / γ ^ 2)) -
          η * (2 * ((σ₂ + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ + h - β) ^ 2) ^ 2 - (-2 / γ ^ 2)) :=
    by ring
  rw [hsplit]
  have hb1 := abs_deriv_single_sub_le (σ₂ - β) γ hγ
  have hb2 := abs_deriv_single_sub_le (σ₂ + h - β) γ hγ
  have htri := abs_sub
    (2 * ((σ₂ - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ - β) ^ 2) ^ 2 - (-2 / γ ^ 2))
    (η * (2 * ((σ₂ + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ₂ + h - β) ^ 2) ^ 2 - (-2 / γ ^ 2)))
  rw [abs_mul] at htri
  have h1 : 6 * (σ₂ - β) ^ 2 / γ ^ 4 ≤ 6 * σ₂ ^ 2 / γ ^ 4 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : |η| * (6 * (σ₂ + h - β) ^ 2 / γ ^ 4) ≤ |η| * (6 * (σ₂ + h) ^ 2 / γ ^ 4) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      (abs_nonneg η)
  calc _ ≤ 6 * (σ₂ - β) ^ 2 / γ ^ 4 + |η| * (6 * (σ₂ + h - β) ^ 2 / γ ^ 4) :=
        htri.trans (add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 (abs_nonneg η)))
    _ ≤ 6 * σ₂ ^ 2 / γ ^ 4 + |η| * (6 * (σ₂ + h) ^ 2 / γ ^ 4) := add_le_add h1 h2
    _ = (6 * σ₂ ^ 2 + 6 * |η| * (σ₂ + h) ^ 2) / γ ^ 4 := by ring

/-- **Equation `\label{IDD:1}`**: asymptotic decomposition of the complex-zero sum in Lemma 3.3
into $-2(1 - \eta) / \gamma^2 + O_{\sigma_2, h, \eta}(1 / \gamma^4)$, with both parts summable. -/
theorem identity_idd_one {K : Type*} [Field K] [NumberField K] {σ₂ h η : ℝ}
    (hσ₂ : 1 < σ₂) (hh : 0 ≤ h) :
    ∃ R : upperNontrivialZeros K → ℝ,
      (∀ ρ : upperNontrivialZeros K,
        |R ρ| ≤ (6 * σ₂ ^ 2 + 6 * |η| * (σ₂ + h) ^ 2) / ρ.1.im ^ 4) ∧
      Summable (fun ρ : upperNontrivialZeros K ↦
        (zeroMult K ρ : ℝ) * (-2 * (1 - η) / ρ.1.im ^ 2)) ∧
      Summable (fun ρ : upperNontrivialZeros K ↦ (zeroMult K ρ : ℝ) * R ρ) ∧
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (2 * ((σ₂ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / (ρ.1.im ^ 2 + (σ₂ - ρ.1.re) ^ 2) ^ 2 -
            2 * η * ((σ₂ + h - ρ.1.re) ^ 2 - ρ.1.im ^ 2) /
              (ρ.1.im ^ 2 + (σ₂ + h - ρ.1.re) ^ 2) ^ 2)) =
      ∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) * (-2 * (1 - η) / ρ.1.im ^ 2 + R ρ) := by
  let R : upperNontrivialZeros K → ℝ := fun ρ ↦
    (2 * ((σ₂ - ρ.1.re) ^ 2 - ρ.1.im ^ 2) / (ρ.1.im ^ 2 + (σ₂ - ρ.1.re) ^ 2) ^ 2 -
      2 * η * ((σ₂ + h - ρ.1.re) ^ 2 - ρ.1.im ^ 2) /
        (ρ.1.im ^ 2 + (σ₂ + h - ρ.1.re) ^ 2) ^ 2) - (-2 * (1 - η) / ρ.1.im ^ 2)
  have hsum_main : Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) * (-2 * (1 - η) / ρ.1.im ^ 2) :=
    ((summable_upper_zero_inv_im_sq K).mul_left (-2 * (1 - η))).congr fun _ ↦ by ring
  have hsum_R : Summable fun ρ : upperNontrivialZeros K ↦ (zeroMult K ρ : ℝ) * R ρ :=
    ((summable_upper_inv_sq_shifted (K := K) (η := η) hσ₂ hh).sub hsum_main).congr
      fun _ ↦ by dsimp [R]; ring
  refine ⟨R, fun ρ ↦ ?_, hsum_main, hsum_R, tsum_congr fun _ ↦ by dsimp [R]; ring⟩
  have hup := mem_upperNontrivialZeros_iff.mp ρ.2
  have hnt := mem_nontrivialZeros_iff.mp hup.1
  exact identity_idd_one_pointwise hσ₂ hnt.1.le hnt.2.1.le hh hup.2

/-- **Equation `\label{IDD:2}`**: eliminating $\log \delta_K$ between Lemma 3.1 and Lemma 3.2. -/
theorem identity_idd_two {K : Type*} [Field K] [NumberField K] {σ₀ σ₁ h η : ℝ}
    (hσ₀ : 1 < σ₀) (hσ₀₁ : σ₀ < σ₁) (hh : 0 ≤ h) :
    (σ₁ - σ₀) * calF1 K σ₀ h η + calF2 K σ₀ σ₁ h η =
      (∑' ρ : realNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (Real.log ((σ₁ - ρ.1.re) / (σ₀ - ρ.1.re)) -
            η * Real.log ((σ₁ + h - ρ.1.re) / (σ₀ + h - ρ.1.re)) -
            (σ₁ - σ₀) / (σ₀ - ρ.1.re) + η * (σ₁ - σ₀) / (σ₀ + h - ρ.1.re))) +
      (∑' ρ : upperNontrivialZeros K,
        (zeroMult K ρ : ℝ) *
          (Real.log (((σ₁ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) -
            η * Real.log (((σ₁ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2) /
              ((σ₀ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) -
            2 * (σ₀ - ρ.1.re) * (σ₁ - σ₀) / ((σ₀ - ρ.1.re) ^ 2 + ρ.1.im ^ 2) +
            2 * η * (σ₀ + h - ρ.1.re) * (σ₁ - σ₀) / ((σ₀ + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2))) := by
  have h1 := identity_one (K := K) (η := η) hσ₀ hh
  have h2 := identity_two (K := K) (η := η) hσ₀ hσ₀₁ hh
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  rw [← tsum_sub_mul_eq (σ₁ - σ₀) (f := fun ρ : realNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) * (Real.log ((σ₁ - ρ.1.re) / (σ₀ - ρ.1.re)) -
        η * Real.log ((σ₁ + h - ρ.1.re) / (σ₀ + h - ρ.1.re))))
      (g := fun ρ : realNontrivialZeros K ↦
        (zeroMult K ρ : ℝ) * (1 / (σ₀ - ρ.1.re) - η / (σ₀ + h - ρ.1.re)))
      Summable.of_finite Summable.of_finite (fun _ ↦ by ring),
    ← tsum_sub_mul_eq (σ₁ - σ₀) (summable_upper_log_shifted (K := K) (η := η) hσ₀ hσ₀₁ hh)
      (summable_upper_inv_shifted (K := K) (η := η) hσ₀ hh) (fun _ ↦ by ring)]
  linear_combination h2 - (σ₁ - σ₀) * h1

end ComparisonIdentities

/-! ### 5. Symmetrised Weight Identities (§4) -/

section SymmetrisedIdentities

/-- The combined right-hand side
$(\sigma_1 - \sigma_0) \mathcal{F}_1(\sigma_0; h, \eta) +
\mathcal{F}_2(\sigma_0, \sigma_1; h, \eta) +
\tfrac{1}{2} (\sigma_1 - \sigma_0)^2 \mathcal{F}_3(\sigma_2; h, \eta)$
of `\label{Identity:5}`. -/
def combinedF (K : Type*) [Field K] [NumberField K] (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  (σ.2.1 - σ.1) * calF1 K σ.1 h η + calF2 K σ.1 σ.2.1 h η +
    (1 / 2) * (σ.2.1 - σ.1) ^ 2 * calF3 K σ.2.2 h η

/-- Definitional unfolding of `combinedF`. -/
theorem combinedF_def (K : Type*) [Field K] [NumberField K] (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    combinedF K σ h η =
      (σ.2.1 - σ.1) * calF1 K σ.1 h η + calF2 K σ.1 σ.2.1 h η +
        (1 / 2) * (σ.2.1 - σ.1) ^ 2 * calF3 K σ.2.2 h η := by
  rfl

/-- Summability of the comparison weight $\Phi_{\boldsymbol{\sigma}}$ over upper half-plane
zeros of $\zeta_K$. -/
theorem summable_upper_phiWeight {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re ρ.1.im h η :=
  (((summable_upper_log_shifted (K := K) (η := η) h0 h01 hh).sub
    ((summable_upper_inv_shifted (K := K) (η := η) h0 hh).mul_left (σ.2.1 - σ.1))).add
    ((summable_upper_inv_sq_shifted (K := K) (η := η) h2 hh).mul_left
      ((1 / 2 : ℝ) * (σ.2.1 - σ.1) ^ 2))).congr fun _ ↦ by rw [phiWeight_eq_grouped_terms]; ring

/-- **Comparison-weight identity (`\label{Identity:5}`)**:
$\sum_{\gamma > 0} \Phi_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) +
\tfrac{1}{2} \sum_{\rho = \beta} \Phi_{\boldsymbol{\sigma}}(\beta, 0; h, \eta) =
(\sigma_1 - \sigma_0) \mathcal{F}_1 + \mathcal{F}_2 +
\tfrac{1}{2} (\sigma_1 - \sigma_0)^2 \mathcal{F}_3$. -/
theorem identity_five {K : Type*} [Field K] [NumberField K]
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    (∑' ρ : upperNontrivialZeros K, (zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re ρ.1.im h η) +
      (1 / 2) * (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re 0 h η) =
      combinedF K σ h η := by
  have hidd2 := identity_idd_two (K := K) (η := η) h0 h01 hh
  have hid3 := identity_three (K := K) (η := η) h2 hh
  have hreal_fin : Finite (realNontrivialZeros K) := (realNontrivialZeros_finite K).to_subtype
  have hup_s2 : Summable fun ρ : upperNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) *
        (Real.log (((σ.2.1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2) / ((σ.1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) -
          η * Real.log (((σ.2.1 + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2) /
            ((σ.1 + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) -
          2 * (σ.1 - ρ.1.re) * (σ.2.1 - σ.1) / ((σ.1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2) +
          2 * η * (σ.1 + h - ρ.1.re) * (σ.2.1 - σ.1) /
            ((σ.1 + h - ρ.1.re) ^ 2 + ρ.1.im ^ 2)) :=
    ((summable_upper_log_shifted (K := K) (η := η) h0 h01 hh).sub
      ((summable_upper_inv_shifted (K := K) (η := η) h0 hh).mul_left (σ.2.1 - σ.1))).congr
      fun _ ↦ by ring
  have hup_eq := tsum_add_mul_eq ((1 / 2 : ℝ) * (σ.2.1 - σ.1) ^ 2) hup_s2
    (summable_upper_inv_sq_shifted (K := K) (η := η) h2 hh)
    (h := fun ρ : upperNontrivialZeros K ↦ (zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re ρ.1.im h η)
    (fun _ ↦ by rw [phiWeight_eq_grouped_terms]; ring)
  have hre_eq := tsum_add_mul_eq ((1 / 2 : ℝ) * (σ.2.1 - σ.1) ^ 2)
    (f := fun ρ : realNontrivialZeros K ↦ (zeroMult K ρ : ℝ) *
      (Real.log ((σ.2.1 - ρ.1.re) / (σ.1 - ρ.1.re)) -
        η * Real.log ((σ.2.1 + h - ρ.1.re) / (σ.1 + h - ρ.1.re)) -
        (σ.2.1 - σ.1) / (σ.1 - ρ.1.re) + η * (σ.2.1 - σ.1) / (σ.1 + h - ρ.1.re)))
    (g := fun ρ : realNontrivialZeros K ↦
      (zeroMult K ρ : ℝ) * (1 / (σ.2.2 - ρ.1.re) ^ 2 - η / (σ.2.2 + h - ρ.1.re) ^ 2))
    (h := fun ρ : realNontrivialZeros K ↦
      (1 / 2 : ℝ) * ((zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re 0 h η))
    Summable.of_finite Summable.of_finite fun ρ ↦ by
      have hnt := mem_nontrivialZeros_iff.mp (mem_realNontrivialZeros_iff.mp ρ.2).1
      have hhalf := half_mul_phiWeight_zero (σ := σ) (β := ρ.1.re) (h := h) (η := η)
        (by linarith [hnt.2.1]) (by linarith [hnt.2.1]) (by linarith [hnt.2.1]) hh
      rw [show (1 / 2 : ℝ) * ((zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re 0 h η) =
        (zeroMult K ρ : ℝ) * ((1 / 2 : ℝ) * phiWeight σ ρ.1.re 0 h η) by ring, hhalf]
      ring
  have hre_half : (1 / 2 : ℝ) *
      (∑' ρ : realNontrivialZeros K, (zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re 0 h η) =
      ∑' ρ : realNontrivialZeros K,
        (1 / 2 : ℝ) * ((zeroMult K ρ : ℝ) * phiWeight σ ρ.1.re 0 h η) :=
    tsum_mul_left.symm
  rw [← hup_eq, hre_half, ← hre_eq, combinedF_def, hidd2, hid3]; ring

end SymmetrisedIdentities

end Papers.arxiv_2610_16010
