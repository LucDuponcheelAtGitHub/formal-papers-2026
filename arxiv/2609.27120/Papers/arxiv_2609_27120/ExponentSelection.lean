module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27120.Operator

/-!
# Exponent Selection, Aggregation Sensitivity, and Centred Log-Ratio Geometry

This module formalizes Section 6 ("One Family, Two Readings") of `arXiv:2609.27120v1`:
identity and Bayesian-covariance characterizations of the exponent $\lambda > 0$ in the
equal-exponent family $W^*_\lambda[f, b] = \mathcal{C}[(fb)^\lambda]$, accidental satisfaction on
degenerate inputs and failure of external Bayesianity for the unit-exponent DBCI operator, failure
of outcome ordering invariance under subset aggregation, and the centred log-ratio ($\mathrm{clr}$)
form.

## Main declarations

- `Papers.arxiv_2609_27120.unanimity_preservation_iff`: unanimity preservation selects
  $\lambda = 1 / 2$.
- `Papers.arxiv_2609_27120.neutral_boundary_iff`: neutral backward boundary selects
  $\lambda = 1$.
- `Papers.arxiv_2609_27120.external_bayesian_iff`: external Bayesianity under a common
  likelihood selects $\lambda = 1 / 2$.
- `Papers.arxiv_2609_27120.individualwise_bayesian_iff`: individualwise Bayesianity under a
  single-coordinate likelihood selects $\lambda = 1$.
- `Papers.arxiv_2609_27120.unanimity_uniformWeight`,
  `Papers.arxiv_2609_27120.external_bayesian_const_likelihood`,
  `Papers.arxiv_2609_27120.individualwise_bayesian_const_likelihood`,
  `Papers.arxiv_2609_27120.dbciOperator_fails_external_bayesian`: accidental satisfaction on
  uniform/constant inputs for all $\lambda$ and failure of external Bayesianity at $\lambda = 1$.
- `Papers.arxiv_2609_27120.expFamilyWeight_le_iff_mul_le_of_nonneg`,
  `Papers.arxiv_2609_27120.aggregation_breaks_invariance`: outcome-order invariance for all
  $\lambda > 0$ versus reversal of subset mass order between $\lambda = 1$ and $\lambda = 1 / 2$.
- `Papers.arxiv_2609_27120.clr`,
  `Papers.arxiv_2609_27120.clr_sum_eq_zero`,
  `Papers.arxiv_2609_27120.clr_smul_pos`,
  `Papers.arxiv_2609_27120.clr_normalizeWeight`,
  `Papers.arxiv_2609_27120.clr_uniformWeight`,
  `Papers.arxiv_2609_27120.clr_expFamilyWeight`,
  `Papers.arxiv_2609_27120.clr_dbciOperator`,
  `Papers.arxiv_2609_27120.clr_geoMean`: centred log-ratio map and its linearity/midpoint
  identities.
- `Papers.arxiv_2609_27120.exists_exponentSelection_and_clr_witness`: joint non-vacuity
  witness on `Fin 3`.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`, Section 6):
- Proposition 15 (i)–(iv): `unanimity_preservation_iff`,
  `neutral_boundary_iff`, `external_bayesian_iff`, `individualwise_bayesian_iff`.
- Accidental satisfaction and failure of $W^*_1$ at external Bayesianity:
  `unanimity_uniformWeight`, `external_bayesian_const_likelihood`,
  `individualwise_bayesian_const_likelihood`, `dbciOperator_fails_external_bayesian`.
- Proposition 13 (pointwise order invariance) and Remark 16:
  `expFamilyWeight_le_iff_mul_le_of_nonneg`, `aggregation_breaks_invariance`.
- Remark 17: `clr`, `clr_def`, `clr_apply`, `clr_sum_eq_zero`, `clr_smul_pos`,
  `clr_normalizeWeight`, `clr_uniformWeight`, `clr_expFamilyWeight`, `clr_dbciOperator`,
  `clr_geoMean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open ProbabilityTheory
open scoped BigOperators

section ExponentSelection

variable {X : Type*}

private def twoPointWeight (x₀ x : X) : ℝ := by
  classical exact if x = x₀ then 2 else 1

private lemma twoPointWeight_self (x₀ : X) : twoPointWeight x₀ x₀ = 2 := by
  classical simp [twoPointWeight]

private lemma twoPointWeight_ne {x₀ x : X} (hx : x ≠ x₀) : twoPointWeight x₀ x = 1 := by
  classical simp [twoPointWeight, hx]

private lemma twoPointWeight_pos (x₀ x : X) : 0 < twoPointWeight x₀ x := by
  classical
  simp only [twoPointWeight]
  split_ifs <;> norm_num

private lemma normalizeWeight_eq_ratio [Fintype X] {u v : X → ℝ}
    (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x) {x₀ x₁ : X}
    (h : normalizeWeight u = normalizeWeight v) :
    u x₀ / u x₁ = v x₀ / v x₁ := by
  have : Nonempty X := ⟨x₀⟩
  have hZu : 0 < ∑ y : X, u y := Finset.sum_pos (fun y _ ↦ hu y) Finset.univ_nonempty
  have hZv : 0 < ∑ y : X, v y := Finset.sum_pos (fun y _ ↦ hv y) Finset.univ_nonempty
  have h0 := congr_fun h x₀
  have h1 := congr_fun h x₁
  rw [normalizeWeight_apply, normalizeWeight_apply] at h0 h1
  calc
    u x₀ / u x₁ = (u x₀ / ∑ y : X, u y) / (u x₁ / ∑ y : X, u y) := by
      rw [div_div_div_cancel_right₀ hZu.ne']
    _ = (v x₀ / ∑ y : X, v y) / (v x₁ / ∑ y : X, v y) := by rw [h0, h1]
    _ = v x₀ / v x₁ := by rw [div_div_div_cancel_right₀ hZv.ne']

private lemma exponent_eq_one_of_normalizeWeight_rpow [Fintype X]
    {x₀ x₁ : X} (hne : x₀ ≠ x₁) {α : ℝ}
    (h : normalizeWeight (fun x : X ↦ twoPointWeight x₀ x ^ α) =
      normalizeWeight (twoPointWeight x₀)) :
    α = 1 := by
  have hratio := normalizeWeight_eq_ratio
    (fun x ↦ Real.rpow_pos_of_pos (twoPointWeight_pos x₀ x) α)
    (twoPointWeight_pos x₀) (x₀ := x₀) (x₁ := x₁) h
  rw [twoPointWeight_self, twoPointWeight_ne hne.symm, Real.one_rpow, div_one, div_one] at hratio
  have hpow : (2 : ℝ) ^ α = (2 : ℝ) ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using hratio
  exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow

private lemma expFamilyWeight_smul_left [Fintype X] {c : ℝ} (hc : 0 < c)
    {f b : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, 0 ≤ b x) (lam : ℝ) :
    expFamilyWeight (fun x ↦ c * f x) b lam = expFamilyWeight f b lam := by
  ext x
  simp only [expFamilyWeight_apply]
  have hmul : ∀ y : X, (c * f y * b y) ^ lam = c ^ lam * (f y * b y) ^ lam := fun y ↦ by
    rw [mul_assoc]
    exact Real.mul_rpow hc.le (mul_nonneg (hf y) (hb y))
  simp_rw [hmul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc lam).ne'

private lemma expFamilyWeight_smul_right [Fintype X] {c : ℝ} (hc : 0 < c)
    {f b : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, 0 ≤ b x) (lam : ℝ) :
    expFamilyWeight f (fun x ↦ c * b x) lam = expFamilyWeight f b lam := by
  rw [expFamilyWeight_comm, expFamilyWeight_smul_left hc hb hf, expFamilyWeight_comm]

private lemma expFamilyWeight_bayesianUpdate_left [Fintype X] [Nonempty X] {f b L : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) (hL : ∀ x, 0 < L x) (lam : ℝ) :
    expFamilyWeight (bayesianUpdate L f) b lam =
      normalizeWeight (fun x ↦ L x ^ lam * (f x * b x) ^ lam) := by
  have hZ : 0 < ∑ y : X, L y * f y :=
    Finset.sum_pos (fun y _ ↦ mul_pos (hL y) (hf y)) Finset.univ_nonempty
  have hupd : bayesianUpdate L f = fun x ↦ (∑ y : X, L y * f y)⁻¹ * (L x * f x) := by
    ext x
    rw [bayesianUpdate_apply, div_eq_inv_mul]
  rw [hupd, expFamilyWeight_smul_left (inv_pos.mpr hZ) (fun x ↦ mul_pos (hL x) (hf x) |>.le)
    (fun x ↦ (hb x).le), expFamilyWeight_def]
  congr 1
  ext x
  rw [mul_assoc, Real.mul_rpow (hL x).le (mul_pos (hf x) (hb x)).le]

private lemma expFamilyWeight_bayesianUpdate_both [Fintype X] [Nonempty X] {f b L : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) (hL : ∀ x, 0 < L x) (lam : ℝ) :
    expFamilyWeight (bayesianUpdate L f) (bayesianUpdate L b) lam =
      normalizeWeight (fun x ↦ L x ^ (2 * lam) * (f x * b x) ^ lam) := by
  have hZf : 0 < ∑ y : X, L y * f y :=
    Finset.sum_pos (fun y _ ↦ mul_pos (hL y) (hf y)) Finset.univ_nonempty
  have hZb : 0 < ∑ y : X, L y * b y :=
    Finset.sum_pos (fun y _ ↦ mul_pos (hL y) (hb y)) Finset.univ_nonempty
  have hupdf : bayesianUpdate L f = fun x ↦ (∑ y : X, L y * f y)⁻¹ * (L x * f x) := by
    ext x
    rw [bayesianUpdate_apply, div_eq_inv_mul]
  have hupdb : bayesianUpdate L b = fun x ↦ (∑ y : X, L y * b y)⁻¹ * (L x * b x) := by
    ext x
    rw [bayesianUpdate_apply, div_eq_inv_mul]
  rw [hupdf, hupdb,
    expFamilyWeight_smul_left (inv_pos.mpr hZf) (fun x ↦ mul_pos (hL x) (hf x) |>.le)
      (fun x ↦ mul_pos (inv_pos.mpr hZb) (mul_pos (hL x) (hb x)) |>.le),
    expFamilyWeight_smul_right (inv_pos.mpr hZb) (fun x ↦ mul_pos (hL x) (hf x) |>.le)
      (fun x ↦ mul_pos (hL x) (hb x) |>.le),
    expFamilyWeight_def]
  congr 1
  ext x
  have hmul : (L x * f x) * (L x * b x) = L x ^ (2 : ℝ) * (f x * b x) := by
    rw [Real.rpow_two]
    ring
  rw [hmul, Real.mul_rpow (Real.rpow_pos_of_pos (hL x) 2).le (mul_pos (hf x) (hb x)).le,
    ← Real.rpow_mul (hL x).le]

private lemma bayesianUpdate_expFamilyWeight [Fintype X] [Nonempty X] {f b L : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) (lam : ℝ) :
    bayesianUpdate L (expFamilyWeight f b lam) =
      normalizeWeight (fun x ↦ L x * (f x * b x) ^ lam) := by
  have hZ : 0 < ∑ y : X, (f y * b y) ^ lam :=
    Finset.sum_pos (fun y _ ↦ Real.rpow_pos_of_pos (mul_pos (hf y) (hb y)) lam)
      Finset.univ_nonempty
  have hexp : expFamilyWeight f b lam =
      fun x ↦ (∑ y : X, (f y * b y) ^ lam)⁻¹ * (f x * b x) ^ lam := by
    ext x
    rw [expFamilyWeight_apply, div_eq_inv_mul]
  rw [hexp, bayesianUpdate_eq_dbciOperator, dbciOperator_smul_right (inv_pos.mpr hZ).ne',
    ← bayesianUpdate_eq_dbciOperator, bayesianUpdate_def]

/-- Unanimity preservation ($W^*_\lambda[p, p] = \mathcal{C}[p]$ for every strictly positive
weight $p$) holds on a finite outcome space with $|X| \ge 2$ and $\lambda > 0$ if and only if
$\lambda = 1 / 2$. -/
theorem unanimity_preservation_iff [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ p : X → ℝ, (∀ x, 0 < p x) → expFamilyWeight p p lam = normalizeWeight p) ↔
      lam = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun hlam_eq p hp ↦ ?_⟩
  · obtain ⟨x₀, x₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    let p : X → ℝ := twoPointWeight x₀
    have hp_eq := h p (twoPointWeight_pos x₀)
    have hnorm : normalizeWeight (fun x : X ↦ p x ^ (2 * lam)) = normalizeWeight p := by
      rw [← hp_eq, expFamilyWeight_def]
      congr 1
      ext x
      rw [← sq (p x), ← Real.rpow_two (p x), ← Real.rpow_mul (twoPointWeight_pos x₀ x).le]
    have h2lam : 2 * lam = 1 := exponent_eq_one_of_normalizeWeight_rpow hne hnorm
    linarith
  · subst hlam_eq
    rw [expFamilyWeight_def]
    congr 1
    ext x
    rw [← sq (p x), ← Real.rpow_two (p x), ← Real.rpow_mul (hp x).le]
    norm_num

/-- The neutral-boundary requirement ($W^*_\lambda[f, u] = \mathcal{C}[f]$ for every strictly
positive weight $f$) holds on a finite outcome space with $|X| \ge 2$ and $\lambda > 0$ if and
only if $\lambda = 1$. -/
theorem neutral_boundary_iff [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ f : X → ℝ, (∀ x, 0 < f x) →
        expFamilyWeight f (uniformWeight X) lam = normalizeWeight f) ↔
      lam = 1 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  refine ⟨fun h ↦ ?_, fun hlam_eq f _ ↦ ?_⟩
  · obtain ⟨x₀, x₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    let f : X → ℝ := twoPointWeight x₀
    have hf_eq := h f (twoPointWeight_pos x₀)
    have hunif : uniformWeight X = fun _ ↦ (Fintype.card X : ℝ)⁻¹ * (1 : ℝ) := by
      ext x
      rw [uniformWeight_apply, mul_one]
    have hnorm : normalizeWeight (fun x : X ↦ f x ^ lam) = normalizeWeight f := by
      rw [← hf_eq, hunif, expFamilyWeight_smul_right
        (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
        (fun x ↦ (twoPointWeight_pos x₀ x).le) (fun _ ↦ zero_le_one), expFamilyWeight_def]
      congr 1
      ext x
      rw [mul_one]
    exact exponent_eq_one_of_normalizeWeight_rpow hne hnorm
  · subst hlam_eq
    rw [expFamilyWeight_one, dbciOperator_uniform_right]

/-- External Bayesianity ($W^*_\lambda[U_L f, U_L b] = U_L W^*_\lambda[f, b]$ for all strictly
positive $f, b, L$) holds on a finite outcome space with $|X| \ge 2$ and $\lambda > 0$ if and only
if $\lambda = 1 / 2$. -/
theorem external_bayesian_iff [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ f b L : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < b x) → (∀ x, 0 < L x) →
        expFamilyWeight (bayesianUpdate L f) (bayesianUpdate L b) lam =
          bayesianUpdate L (expFamilyWeight f b lam)) ↔
      lam = 1 / 2 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  refine ⟨fun h ↦ ?_, fun hlam_eq f b L hf hb hL ↦ ?_⟩
  · obtain ⟨x₀, x₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    let L : X → ℝ := twoPointWeight x₀
    have hL_eq := h (fun _ ↦ 1) (fun _ ↦ 1) L (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      (twoPointWeight_pos x₀)
    rw [expFamilyWeight_bayesianUpdate_both (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
        (twoPointWeight_pos x₀),
      bayesianUpdate_expFamilyWeight (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)] at hL_eq
    simp only [mul_one, Real.one_rpow] at hL_eq
    have h2lam : 2 * lam = 1 := exponent_eq_one_of_normalizeWeight_rpow hne hL_eq
    linarith
  · subst hlam_eq
    rw [expFamilyWeight_bayesianUpdate_both hf hb hL, bayesianUpdate_expFamilyWeight hf hb]
    norm_num

/-- Individualwise Bayesianity ($W^*_\lambda[U_L f, b] = U_L W^*_\lambda[f, b]$ for all strictly
positive $f, b, L$) holds on a finite outcome space with $|X| \ge 2$ and $\lambda > 0$ if and only
if $\lambda = 1$. -/
theorem individualwise_bayesian_iff [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ f b L : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < b x) → (∀ x, 0 < L x) →
        expFamilyWeight (bayesianUpdate L f) b lam =
          bayesianUpdate L (expFamilyWeight f b lam)) ↔
      lam = 1 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  refine ⟨fun h ↦ ?_, fun hlam_eq f b L hf hb hL ↦ ?_⟩
  · obtain ⟨x₀, x₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    let L : X → ℝ := twoPointWeight x₀
    have hL_eq := h (fun _ ↦ 1) (fun _ ↦ 1) L (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      (twoPointWeight_pos x₀)
    rw [expFamilyWeight_bayesianUpdate_left (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
        (twoPointWeight_pos x₀),
      bayesianUpdate_expFamilyWeight (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)] at hL_eq
    simp only [mul_one, Real.one_rpow] at hL_eq
    exact exponent_eq_one_of_normalizeWeight_rpow hne hL_eq
  · subst hlam_eq
    rw [expFamilyWeight_bayesianUpdate_left hf hb hL, bayesianUpdate_expFamilyWeight hf hb]
    simp only [Real.rpow_one]

/-- Accidental satisfaction: the uniform weight satisfies the unanimity-preservation equation for
every exponent $\lambda \in \mathbb{R}$. -/
theorem unanimity_uniformWeight [Fintype X] (lam : ℝ) :
    expFamilyWeight (uniformWeight X) (uniformWeight X) lam =
      normalizeWeight (uniformWeight X) := by
  by_cases hne : Nonempty X
  · have hc : ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹) ^ lam ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
        (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))) lam).ne'
    have hunif : (fun x : X ↦ (uniformWeight X x * uniformWeight X x) ^ lam) =
        fun _ ↦ ((Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹) ^ lam := by
      ext x
      rw [uniformWeight_apply]
    rw [expFamilyWeight_def, hunif, normalizeWeight_const hc,
      normalizeWeight_eq_of_isProbDist (isProbDist_uniformWeight X)]
  · ext x
    exact False.elim (hne ⟨x⟩)

/-- Accidental satisfaction: any positive constant likelihood satisfies the external-Bayesianity
equation for every exponent $\lambda \in \mathbb{R}$. -/
theorem external_bayesian_const_likelihood [Fintype X] {f b : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    expFamilyWeight (bayesianUpdate (fun _ ↦ c) f) (bayesianUpdate (fun _ ↦ c) b) lam =
      bayesianUpdate (fun _ ↦ c) (expFamilyWeight f b lam) := by
  by_cases hne : Nonempty X
  · rw [expFamilyWeight_bayesianUpdate_both hf hb (fun _ ↦ hc),
      bayesianUpdate_expFamilyWeight hf hb,
      normalizeWeight_smul_pos (Real.rpow_pos_of_pos hc (2 * lam)),
      normalizeWeight_smul_pos hc]
  · ext x
    exact False.elim (hne ⟨x⟩)

/-- Accidental satisfaction: any positive constant likelihood satisfies the
individualwise-Bayesianity equation for every exponent $\lambda \in \mathbb{R}$. -/
theorem individualwise_bayesian_const_likelihood [Fintype X] {f b : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    expFamilyWeight (bayesianUpdate (fun _ ↦ c) f) b lam =
      bayesianUpdate (fun _ ↦ c) (expFamilyWeight f b lam) := by
  by_cases hne : Nonempty X
  · rw [expFamilyWeight_bayesianUpdate_left hf hb (fun _ ↦ hc),
      bayesianUpdate_expFamilyWeight hf hb,
      normalizeWeight_smul_pos (Real.rpow_pos_of_pos hc lam),
      normalizeWeight_smul_pos hc]
  · ext x
    exact False.elim (hne ⟨x⟩)

/-- On any finite outcome space with $|X| \ge 2$, the unit-exponent DBCI operator ($\lambda = 1$)
fails external Bayesianity on strictly positive, non-constant probability distributions and
likelihoods. -/
theorem dbciOperator_fails_external_bayesian [Fintype X] (hcard : 2 ≤ Fintype.card X) :
    ∃ (f b L : X → ℝ),
      IsProbDist f ∧ IsProbDist b ∧
        (∀ x, 0 < f x) ∧ (∀ x, 0 < b x) ∧ (∀ x, 0 < L x) ∧
        (∃ x y, f x ≠ f y) ∧ (∃ x y, b x ≠ b y) ∧ (∃ x y, L x ≠ L y) ∧
        dbciOperator (bayesianUpdate L f) (bayesianUpdate L b) ≠
          bayesianUpdate L (dbciOperator f b) := by
  obtain ⟨x₀, x₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
  have : Nonempty X := ⟨x₀⟩
  let w : X → ℝ := twoPointWeight x₀
  let f : X → ℝ := normalizeWeight w
  have hw_pos : ∀ x, 0 < w x := twoPointWeight_pos x₀
  have hZw : 0 < ∑ y : X, w y := Finset.sum_pos (fun y _ ↦ hw_pos y) Finset.univ_nonempty
  have hf_prob : IsProbDist f := isProbDist_normalizeWeight (fun y ↦ (hw_pos y).le) hZw
  have hf_pos : ∀ x, 0 < f x := normalizeWeight_pos hw_pos
  have hL0 : w x₀ = 2 := twoPointWeight_self x₀
  have hL1 : w x₁ = 1 := twoPointWeight_ne hne.symm
  have hf_nonconst : ∃ x y, f x ≠ f y := ⟨x₀, x₁, fun heq ↦ by
    have h01 : w x₀ = w x₁ := by
      have h' := congrArg (· * ∑ y : X, w y) heq
      simpa [f, normalizeWeight_apply, div_mul_cancel₀ _ hZw.ne'] using h'
    linarith⟩
  have hL_nonconst : ∃ x y, w x ≠ w y := ⟨x₀, x₁, by linarith⟩
  refine ⟨f, f, w, hf_prob, hf_prob, hf_pos, hf_pos, hw_pos,
    hf_nonconst, hf_nonconst, hL_nonconst, fun heq ↦ ?_⟩
  rw [← expFamilyWeight_one, expFamilyWeight_bayesianUpdate_both hf_pos hf_pos hw_pos,
    ← expFamilyWeight_one, bayesianUpdate_expFamilyWeight hf_pos hf_pos] at heq
  have hratio := normalizeWeight_eq_ratio
    (fun x ↦ mul_pos (Real.rpow_pos_of_pos (hw_pos x) _)
      (Real.rpow_pos_of_pos (mul_pos (hf_pos x) (hf_pos x)) 1))
    (fun x ↦ mul_pos (hw_pos x) (Real.rpow_pos_of_pos (mul_pos (hf_pos x) (hf_pos x)) 1))
    (x₀ := x₀) (x₁ := x₁) heq
  have hf_ratio : f x₀ / f x₁ = 2 := by
    have hnorm := normalizeWeight_eq_ratio hf_pos hw_pos (x₀ := x₀) (x₁ := x₁)
      (normalizeWeight_idem w)
    rw [hnorm, hL0, hL1, div_one]
  have hf0 : f x₀ = 2 * f x₁ := (div_eq_iff (hf_pos x₁).ne').mp hf_ratio
  simp only [Real.rpow_one, show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two] at hratio
  rw [hL0, hL1, hf0] at hratio
  have hf1 : f x₁ ≠ 0 := (hf_pos x₁).ne'
  field_simp at hratio
  norm_num at hratio

end ExponentSelection

section AggregationAndOrdering

variable {X : Type*}

/-- For nonnegative boundary weights with positive normalizing sum, every positive exponent
$\lambda > 0$ preserves the pairwise ordering of individual outcomes induced by
$p_{\mathrm{fwd}} \cdot p_{\mathrm{bwd}}$. -/
theorem expFamilyWeight_le_iff_mul_le_of_nonneg [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 ≤ pfwd x) (hbwd : ∀ x, 0 ≤ pbwd x) {lam : ℝ} (hlam : 0 < lam)
    (hZ : 0 < ∑ y : X, (pfwd y * pbwd y) ^ lam) (i j : X) :
    expFamilyWeight pfwd pbwd lam i ≤ expFamilyWeight pfwd pbwd lam j ↔
      pfwd i * pbwd i ≤ pfwd j * pbwd j := by
  rw [expFamilyWeight_apply, expFamilyWeight_apply, div_le_div_iff_of_pos_right hZ,
    Real.rpow_le_rpow_iff (mul_nonneg (hfwd i) (hbwd i)) (mul_nonneg (hfwd j) (hbwd j)) hlam]

/-- Although every positive exponent $\lambda > 0$ preserves the pairwise order of individual
outcomes, comparing total subset mass across $\lambda = 1$ and $\lambda = 1 / 2$ can reverse the
preferred subset. -/
theorem aggregation_breaks_invariance :
    let pfwd : Fin 4 → ℝ := ![9 / 10, 1 / 100, 3 / 10, 3 / 10]
    let pbwd : Fin 4 → ℝ := fun _ ↦ 1
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    (∀ {lam : ℝ}, 0 < lam → ∀ i j : Fin 4,
      expFamilyWeight pfwd pbwd lam i ≤ expFamilyWeight pfwd pbwd lam j ↔
        pfwd i * pbwd i ≤ pfwd j * pbwd j) ∧
      (∑ x ∈ B, expFamilyWeight pfwd pbwd 1 x < ∑ x ∈ A, expFamilyWeight pfwd pbwd 1 x) ∧
      (∑ x ∈ A, expFamilyWeight pfwd pbwd (1 / 2) x <
        ∑ x ∈ B, expFamilyWeight pfwd pbwd (1 / 2) x) := by
  intro pfwd pbwd A B
  have hfwd : ∀ x : Fin 4, 0 < pfwd x := fun x ↦ by fin_cases x <;> norm_num [pfwd]
  have hbwd : ∀ x : Fin 4, 0 < pbwd x := fun _ ↦ zero_lt_one
  refine ⟨fun {lam} hlam i j ↦ ?_, ?_, ?_⟩
  · have hZ : 0 < ∑ y : Fin 4, (pfwd y * pbwd y) ^ lam :=
      Finset.sum_pos (fun y _ ↦ Real.rpow_pos_of_pos (mul_pos (hfwd y) (hbwd y)) lam)
        Finset.univ_nonempty
    exact expFamilyWeight_le_iff_mul_le_of_nonneg (fun x ↦ (hfwd x).le) (fun x ↦ (hbwd x).le)
      hlam hZ i j
  · simp only [A, B, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), expFamilyWeight_apply, Fin.sum_univ_four]
    norm_num [pfwd, pbwd]
  · have hZ : 0 < ∑ y : Fin 4, (pfwd y * pbwd y) ^ (1 / 2 : ℝ) :=
      Finset.sum_pos (fun y _ ↦ Real.rpow_pos_of_pos (mul_pos (hfwd y) (hbwd y)) (1 / 2))
        Finset.univ_nonempty
    simp only [A, B, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), expFamilyWeight_apply, ← add_div]
    rw [div_lt_div_iff_of_pos_right hZ]
    simp only [pfwd, pbwd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, ← Real.sqrt_eq_rpow]
    have hsqrt1 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt9 : Real.sqrt (9 / 10 : ℝ) < 19 / 20 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt3 : (21 / 40 : ℝ) < Real.sqrt (3 / 10 : ℝ) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

end AggregationAndOrdering

section CentredLogRatio

variable {X : Type*}

/-- Centred log-ratio map $\mathrm{clr}(p)(x) = \log p(x) - \frac{1}{|X|} \sum_{y \in X} \log p(y)$
on a finite outcome space $X$. -/
@[expose]
def clr [Fintype X] (p : X → ℝ) (x : X) : ℝ :=
  Real.log (p x) - (∑ y : X, Real.log (p y)) / Fintype.card X

/-- Definitional unfolding of `clr`. -/
lemma clr_def [Fintype X] (p : X → ℝ) :
    clr p = fun x ↦ Real.log (p x) - (∑ y : X, Real.log (p y)) / Fintype.card X :=
  rfl

/-- Pointwise evaluation of `clr`. -/
@[simp, grind =]
lemma clr_apply [Fintype X] (p : X → ℝ) (x : X) :
    clr p x = Real.log (p x) - (∑ y : X, Real.log (p y)) / Fintype.card X :=
  rfl

/-- On a finite nonempty outcome space, the centred log-ratio coordinates sum to zero. -/
theorem clr_sum_eq_zero [Fintype X] [Nonempty X] (p : X → ℝ) :
    ∑ x : X, clr p x = 0 := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [clr_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hcard, sub_self]

/-- Scaling a pointwise nonzero weight by a positive constant leaves `clr` unchanged. -/
theorem clr_smul_pos [Fintype X] [Nonempty X] {c : ℝ} (hc : 0 < c) {p : X → ℝ}
    (hp : ∀ x, p x ≠ 0) :
    clr (fun x ↦ c * p x) = clr p := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x
  have hlog : ∀ y : X, Real.log (c * p y) = Real.log c + Real.log (p y) :=
    fun y ↦ Real.log_mul hc.ne' (hp y)
  simp_rw [clr_apply, hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hcard]
  ring

/-- Normalization leaves `clr` unchanged on strictly positive weights. -/
theorem clr_normalizeWeight [Fintype X] [Nonempty X] {p : X → ℝ} (hp : ∀ x, 0 < p x) :
    clr (normalizeWeight p) = clr p := by
  have hZ : 0 < ∑ y : X, p y := Finset.sum_pos (fun y _ ↦ hp y) Finset.univ_nonempty
  have hnorm : normalizeWeight p = fun x ↦ (∑ y : X, p y)⁻¹ * p x := by
    ext x
    rw [normalizeWeight_apply, div_eq_inv_mul]
  rw [hnorm]
  exact clr_smul_pos (inv_pos.mpr hZ) (fun x ↦ (hp x).ne')

/-- The centred log-ratio of the uniform weight is identically zero on any finite nonempty space. -/
theorem clr_uniformWeight [Fintype X] [Nonempty X] :
    clr (uniformWeight X) = 0 := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x
  simp_rw [clr_apply, uniformWeight_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard, sub_self, Pi.zero_apply]

/-- Under strict positivity, the centred log-ratio map linearizes the equal-exponent family:
$\mathrm{clr}(W^*_\lambda[f, b])(x) = \lambda\,(\mathrm{clr}(f)(x) + \mathrm{clr}(b)(x))$. -/
theorem clr_expFamilyWeight [Fintype X] [Nonempty X] {f b : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) (lam : ℝ) (x : X) :
    clr (expFamilyWeight f b lam) x = lam * (clr f x + clr b x) := by
  have hpow : ∀ y : X, 0 < (f y * b y) ^ lam :=
    fun y ↦ Real.rpow_pos_of_pos (mul_pos (hf y) (hb y)) lam
  rw [expFamilyWeight_def, congr_fun (clr_normalizeWeight hpow) x]
  have hlog : ∀ y : X, Real.log ((f y * b y) ^ lam) =
      lam * (Real.log (f y) + Real.log (b y)) := fun y ↦ by
    rw [Real.log_rpow (mul_pos (hf y) (hb y)), Real.log_mul (hf y).ne' (hb y).ne']
  simp_rw [clr_apply, hlog, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- At $\lambda = 1$, the centred log-ratio of `dbciOperator f b` is the sum of the boundary
centred log-ratios. -/
theorem clr_dbciOperator [Fintype X] [Nonempty X] {f b : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) (x : X) :
    clr (dbciOperator f b) x = clr f x + clr b x := by
  rw [← expFamilyWeight_one, clr_expFamilyWeight hf hb 1 x, one_mul]

/-- At $\lambda = 1 / 2$, the centred log-ratio of the geometric-mean combination is the midpoint
of the boundary centred log-ratios. -/
theorem clr_geoMean [Fintype X] [Nonempty X] {f b : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) (x : X) :
    clr (expFamilyWeight f b (1 / 2)) x = (clr f x + clr b x) / 2 := by
  rw [clr_expFamilyWeight hf hb (1 / 2) x]
  ring

end CentredLogRatio

section Witnesses

/-- Joint non-vacuity witness on `Fin 3`: strictly positive, non-constant boundary probability
distributions and likelihood separating the $\lambda = 1$ (factor / DBCI) and $\lambda = 1 / 2$
(geometric-mean / external-Bayesian) readings while realizing the $\mathrm{clr}$ addition and
midpoint laws. -/
theorem exists_exponentSelection_and_clr_witness :
    ∃ (f b L : Fin 3 → ℝ),
      IsProbDist f ∧ IsProbDist b ∧ IsProbDist L ∧
        (∀ x, 0 < f x) ∧ (∀ x, 0 < b x) ∧ (∀ x, 0 < L x) ∧
        IsProbDist (dbciOperator f b) ∧ IsProbDist (expFamilyWeight f b (1 / 2)) ∧
        dbciOperator f b ≠ expFamilyWeight f b (1 / 2) ∧
        expFamilyWeight (bayesianUpdate L f) (bayesianUpdate L b) (1 / 2) =
          bayesianUpdate L (expFamilyWeight f b (1 / 2)) ∧
        expFamilyWeight (bayesianUpdate L f) b 1 =
          bayesianUpdate L (expFamilyWeight f b 1) ∧
        dbciOperator (bayesianUpdate L f) (bayesianUpdate L b) ≠
          bayesianUpdate L (dbciOperator f b) ∧
        clr (dbciOperator f b) 0 = clr f 0 + clr b 0 ∧
        clr (expFamilyWeight f b (1 / 2)) 0 = (clr f 0 + clr b 0) / 2 ∧
        ∑ x : Fin 3, clr (dbciOperator f b) x = 0 := by
  let f : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]
  let b : Fin 3 → ℝ := ![1 / 6, 2 / 3, 1 / 6]
  let L : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]
  have hf_pos : ∀ x, 0 < f x := fun x ↦ by fin_cases x <;> norm_num [f]
  have hb_pos : ∀ x, 0 < b x := fun x ↦ by fin_cases x <;> norm_num [b]
  have hL_pos : ∀ x, 0 < L x := fun x ↦ by fin_cases x <;> norm_num [L]
  have hf_prob : IsProbDist f := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hf_pos x).le, by norm_num [f]⟩
  have hb_prob : IsProbDist b := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hb_pos x).le, by norm_num [b]⟩
  have hL_prob : IsProbDist L := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hL_pos x).le, by norm_num [L]⟩
  have hZ1 : 0 < ∑ y : Fin 3, f y * b y :=
    Finset.sum_pos (fun y _ ↦ mul_pos (hf_pos y) (hb_pos y)) Finset.univ_nonempty
  have hZhalf : 0 < ∑ y : Fin 3, (f y * b y) ^ (1 / 2 : ℝ) :=
    Finset.sum_pos (fun y _ ↦ Real.rpow_pos_of_pos (mul_pos (hf_pos y) (hb_pos y)) (1 / 2))
      Finset.univ_nonempty
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hext : expFamilyWeight (bayesianUpdate L f) (bayesianUpdate L b) (1 / 2) =
      bayesianUpdate L (expFamilyWeight f b (1 / 2)) :=
    (external_bayesian_iff hcard (by norm_num : (0 : ℝ) < 1 / 2)).mpr rfl f b L
      hf_pos hb_pos hL_pos
  have hind : expFamilyWeight (bayesianUpdate L f) b 1 =
      bayesianUpdate L (expFamilyWeight f b 1) :=
    (individualwise_bayesian_iff hcard zero_lt_one).mpr rfl f b L hf_pos hb_pos hL_pos
  refine ⟨f, b, L, hf_prob, hb_prob, hL_prob, hf_pos, hb_pos, hL_pos,
    isProbDist_dbciOperator (fun x ↦ (hf_pos x).le) (fun x ↦ (hb_pos x).le) hZ1,
    isProbDist_expFamilyWeight (fun x ↦ (hf_pos x).le) (fun x ↦ (hb_pos x).le) hZhalf,
    fun hne ↦ ?_, hext, hind, fun hfail ↦ ?_,
    clr_dbciOperator hf_pos hb_pos 0, clr_geoMean hf_pos hb_pos 0,
    clr_sum_eq_zero (dbciOperator f b)⟩
  · have h0 := congr_fun hne 0
    simp only [dbciOperator_apply, expFamilyWeight_apply, Fin.sum_univ_three] at h0
    have hs1 : (2 / 3 * (1 / 6) : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
      rw [← Real.sqrt_eq_rpow, show (2 / 3 * (1 / 6) : ℝ) = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hs2 : (1 / 6 * (2 / 3) : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 6 * (2 / 3) : ℝ) = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hs3 : (1 / 6 * (1 / 6) : ℝ) ^ (1 / 2 : ℝ) = 1 / 6 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 6 * (1 / 6) : ℝ) = (1 / 6) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    simp only [f, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hs1, hs2, hs3] at h0
    norm_num at h0
  · have h0 := congr_fun hfail 0
    simp only [dbciOperator_apply, bayesianUpdate_apply, Fin.sum_univ_three] at h0
    norm_num [f, b, L] at h0

end Witnesses

end Papers.arxiv_2609_27120
