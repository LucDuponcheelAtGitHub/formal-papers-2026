module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_39637.FractionalPowerThick

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Fejér Windows, Frequency Separation, and Bad-Pair Bounds (`Q413`)

This module formalizes the periodic Fejér-kernel window machinery, trigonometric integral bounds,
hierarchical frequency and frequency-derivative lower bounds (`lem_freq`), and mean-value bad-pair
counting (`lem_bad`) from Section 11 (`sections/integers_B.tex`, lines 419–500) of Shisheng Li and
Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_39637.fejerKernel`: normalized Fejér kernel
  `K_Q(t) = ‖∑_{m < Q} exp(2 π i m t)‖^2 / Q`, with `fejerKernel_out` bounding `K_Q(t)` away from
  `ℤ` by `1 / (4 Q w^2)`.
* `Papers.arxiv_2610_39637.trig_integral_fejerKernel`: oscillatory integral estimate for products
  of shifted Fejér kernels on `[-X, X]`.
* `Papers.arxiv_2610_39637.fracPowerXi`, `Papers.arxiv_2610_39637.fracPowerDXi`: the frequency
  linear form `Ξ_s(ℓ) = ∑_{j ≤ ⌊γ⌋₊} ℓ_j c_j(s)` and its derivative in `s`.
* `Papers.arxiv_2610_39637.lem_freq`: for `γ > 0` with `γ ∉ ℤ`, `|Ξ_n(ℓ)| ≥ c₅ N^{γ - ⌊γ⌋₊}`
  uniformly for `n ∈ [N, 2 N)` and nonzero `ℓ` with `‖ℓ‖_∞ ≤ (log N)^3`.
* `Papers.arxiv_2610_39637.lem_bad`: for `γ > 0` with `γ ∉ ℤ` and `N ≥ 2`, the number of bad
  pairs `(n, n') ∈ [N, 2 N)^2` at threshold `Q = T = (log N)^3` is at most
  `C₆ (log N)^{6 ⌊γ⌋₊ + 9} N^{2 - (γ - ⌊γ⌋₊)}`.
* `Papers.arxiv_2610_39637.bad_pair_card_le`: general parameterized bad-pair counting bound for
  arbitrary integer box half-width `Q` and separation thresholds `T ≤ T₁`.

## Source correspondence

* `sections/integers_B.tex` (`\eqref{IB:eq:window}`,
  `\eqref{IB:eq:tail}`, lines 419–500).

## Formalization Notes

None.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory Real Set Topology

namespace Papers.arxiv_2610_39637

/-! ### Additive character and normalized Fejér kernel -/

/-- Standard additive character `e(t) = exp(2 π i t)` on `ℝ`. -/
noncomputable def expChar (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma expChar_def (t : ℝ) :
    expChar t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma norm_expChar (t : ℝ) : ‖expChar t‖ = 1 := by
  rw [expChar_def]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma expChar_add (a b : ℝ) : expChar (a + b) = expChar a * expChar b := by
  rw [expChar_def, expChar_def, expChar_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma expChar_zero : expChar 0 = 1 := by
  simp [expChar_def]

private lemma expChar_intCast (m : ℤ) : expChar (m : ℝ) = 1 := by
  rw [expChar_def]
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma expChar_nat_mul (m : ℕ) (t : ℝ) : expChar ((m : ℝ) * t) = expChar t ^ m := by
  rw [expChar_def, expChar_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma conj_expChar (t : ℝ) : conj (expChar t) = expChar (-t) := by
  rw [expChar_def, expChar_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma expChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    expChar (∑ i ∈ s, f i) = ∏ i ∈ s, expChar (f i) := by
  simp only [expChar_def]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma continuous_expChar : Continuous expChar := by
  have h : expChar = fun t : ℝ ↦ Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) :=
    funext expChar_def
  rw [h]
  fun_prop

/-- One-sided Dirichlet exponential sum `D_Q(t) = ∑_{m < Q} e(m t)`. -/
noncomputable def fejerDirichlet (Q : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range Q, expChar ((m : ℝ) * t)

lemma fejerDirichlet_def (Q : ℕ) (t : ℝ) :
    fejerDirichlet Q t = ∑ m ∈ Finset.range Q, expChar ((m : ℝ) * t) := by
  rfl

/-- Normalized Fejér kernel `K_Q(t) = ‖D_Q(t)‖^2 / Q`. -/
noncomputable def fejerKernel (Q : ℕ) (t : ℝ) : ℝ :=
  ‖fejerDirichlet Q t‖ ^ 2 / (Q : ℝ)

lemma fejerKernel_def (Q : ℕ) (t : ℝ) :
    fejerKernel Q t = ‖fejerDirichlet Q t‖ ^ 2 / (Q : ℝ) := by
  rfl

lemma fejerKernel_nonneg (Q : ℕ) (t : ℝ) : 0 ≤ fejerKernel Q t := by
  rw [fejerKernel_def]
  positivity

lemma continuous_fejerKernel (Q : ℕ) : Continuous (fejerKernel Q) := by
  have h : fejerKernel Q =
      fun t : ℝ ↦ ‖∑ m ∈ Finset.range Q, expChar ((m : ℝ) * t)‖ ^ 2 / (Q : ℝ) := by
    ext t
    rw [fejerKernel_def, fejerDirichlet_def]
  rw [h]
  have hc := continuous_expChar
  fun_prop

private lemma norm_fejerDirichlet_le (Q : ℕ) (t : ℝ) : ‖fejerDirichlet Q t‖ ≤ (Q : ℝ) := by
  rw [fejerDirichlet_def]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_expChar]

lemma fejerKernel_le {Q : ℕ} (hQ : 1 ≤ Q) (t : ℝ) : fejerKernel Q t ≤ (Q : ℝ) := by
  rw [fejerKernel_def]
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  rw [div_le_iff₀ hQ']
  have hle := norm_fejerDirichlet_le Q t
  nlinarith [norm_nonneg (fejerDirichlet Q t)]

@[simp]
lemma fejerKernel_one (t : ℝ) : fejerKernel 1 t = 1 := by
  simp [fejerKernel_def, fejerDirichlet_def, expChar_zero]

lemma fejerKernel_expand (Q : ℕ) (t : ℝ) :
    (fejerKernel Q t : ℂ) =
      ∑ p ∈ Finset.range Q ×ˢ Finset.range Q,
        (1 / (Q : ℂ)) * expChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) := by
  rw [fejerKernel_def, ← Finset.mul_sum, Finset.sum_product]
  push_cast
  rw [← Complex.mul_conj', fejerDirichlet_def, map_sum, Finset.sum_mul_sum, div_eq_inv_mul,
    one_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [conj_expChar, ← expChar_add]
  congr 1
  ring

private lemma norm_expChar_sub_one_ge {t w : ℝ} (h : ∀ m : ℤ, w ≤ |t - (m : ℝ)|) :
    4 * w ≤ ‖expChar t - 1‖ := by
  set v := t - (round t : ℝ) with hv
  have hvt : expChar t = expChar v := by
    have ht : t = v + (round t : ℝ) := by simp [hv]
    rw [ht, expChar_add, expChar_intCast, mul_one]
  have hv2 : |v| ≤ 1 / 2 := abs_sub_round t
  have hvw : w ≤ |v| := h (round t)
  rw [hvt, expChar_def,
    show (((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) = Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) from
      mul_comm _ _,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsin : 2 * |v| ≤ |Real.sin (2 * Real.pi * v / 2)| := by
    have he : 2 * Real.pi * v / 2 = Real.pi * v := by ring
    rw [he]
    rcases le_or_gt 0 v with h0 | h0
    · rw [abs_of_nonneg h0]
      have hmul := Real.mul_le_sin (x := Real.pi * v) (by positivity) (by
        have hv2' : v ≤ 1 / 2 := by rwa [abs_of_nonneg h0] at hv2
        nlinarith [Real.pi_pos])
      have he2 : 2 / Real.pi * (Real.pi * v) = 2 * v := by field_simp
      rw [he2] at hmul
      exact hmul.trans (le_abs_self _)
    · rw [abs_of_neg h0]
      have hmul := Real.mul_le_sin (x := Real.pi * (-v)) (by nlinarith [Real.pi_pos]) (by
        have hv2' : -v ≤ 1 / 2 := by rwa [abs_of_neg h0] at hv2
        nlinarith [Real.pi_pos])
      have he2 : 2 / Real.pi * (Real.pi * -v) = 2 * -v := by field_simp
      rw [he2, mul_neg Real.pi, Real.sin_neg] at hmul
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  rw [abs_two]
  linarith

/-- Pointwise off-peak bound on `fejerKernel`: if `t` lies at distance at least `w > 0` from `ℤ`,
then `fejerKernel Q t ≤ 1 / (4 Q w^2)`. -/
lemma fejerKernel_out {Q : ℕ} (hQ : 1 ≤ Q) {t w : ℝ} (hw0 : 0 < w)
    (h : ∀ m : ℤ, w ≤ |t - (m : ℝ)|) :
    fejerKernel Q t ≤ 1 / (4 * (Q : ℝ) * w ^ 2) := by
  have h1 : fejerDirichlet Q t * (expChar t - 1) = expChar t ^ Q - 1 := by
    rw [fejerDirichlet_def, ← geom_sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ expChar_nat_mul m t
  have h2 : ‖expChar t ^ Q - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_expChar]
    norm_num
  have h3 := norm_expChar_sub_one_ge h
  have h4 : ‖fejerDirichlet Q t‖ * (4 * w) ≤ 2 := by
    calc
      ‖fejerDirichlet Q t‖ * (4 * w)
        ≤ ‖fejerDirichlet Q t‖ * ‖expChar t - 1‖ :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖expChar t ^ Q - 1‖ := by rw [← norm_mul, h1]
      _ ≤ 2 := h2
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have h5 : ‖fejerDirichlet Q t‖ ≤ 1 / (2 * w) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [fejerKernel_def, div_le_div_iff₀ hQ' (by positivity)]
  have h6 : ‖fejerDirichlet Q t‖ ^ 2 ≤ (1 / (2 * w)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h7 : (1 / (2 * w)) ^ 2 * (4 * w ^ 2) = 1 := by
    field_simp
    ring
  calc
    ‖fejerDirichlet Q t‖ ^ 2 * (4 * (Q : ℝ) * w ^ 2)
      = ‖fejerDirichlet Q t‖ ^ 2 * (4 * w ^ 2) * (Q : ℝ) := by ring
    _ ≤ (1 / (2 * w)) ^ 2 * (4 * w ^ 2) * (Q : ℝ) := by gcongr
    _ = 1 * (Q : ℝ) := by rw [h7]

/-! ### Trigonometric integrals of Fejér products -/

private lemma integral_expChar_le {θ : ℝ} (hθ : θ ≠ 0) (X : ℝ) :
    ‖∫ x in (-X)..X, expChar (θ * x)‖ ≤ 1 / (Real.pi * |θ|) := by
  set c : ℂ := ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I with hc
  have h2piθ : 2 * Real.pi * θ ≠ 0 := mul_ne_zero (by positivity) hθ
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h2piθ) Complex.I_ne_zero
  have hcn : ‖c‖ = 2 * Real.pi * |θ| := by
    rw [hc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have he : ∀ x : ℝ, expChar (θ * x) = Complex.exp (c * (x : ℂ)) := fun x ↦ by
    rw [expChar_def, hc]
    congr 1
    push_cast
    ring
  simp_rw [he]
  set F : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ)) / c
  have hderiv : ∀ x ∈ Set.uIcc (-X) X, HasDerivAt F (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) x := h1.const_mul c
    have h3 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
        (Complex.exp (c * (x : ℂ)) * (c * 1)) x :=
      (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h2
    refine (h3.div_const c).congr_deriv ?_
    field_simp [hc0]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume (-X) X :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ))).intervalIntegrable
      (μ := volume) (-X) X
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsub : F X - F (-X) =
      (Complex.exp (c * (X : ℂ)) - Complex.exp (c * ((-X : ℝ) : ℂ))) / c := by
    dsimp only [F]
    exact (sub_div _ _ _).symm
  rw [hsub, norm_div, hcn]
  have hnorm1 : ∀ y : ℝ, ‖Complex.exp (c * (y : ℂ))‖ = 1 := fun y ↦ by
    rw [← he]
    exact norm_expChar (θ * y)
  have h2 : ‖Complex.exp (c * (X : ℂ)) - Complex.exp (c * ((-X : ℝ) : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hnorm1, hnorm1]
    norm_num
  have hθpos : 0 < |θ| := abs_pos.mpr hθ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Real.pi * |θ|)]

private def natPairDiff (q : ℕ × ℕ) : ℤ :=
  (q.1 : ℤ) - (q.2 : ℤ)

/-- Oscillatory integral bound for a product of Fejér kernels: if every nonzero integer frequency
vector `d` in the box `|d_i| < Q_i` satisfies `|∑_i d_i λ_i| ≥ T > 0`, then
`|∫_{-X}^{X} ∏_i K_{Q_i}(λ_i x - α_i) dx - 2 X| ≤ (∏_i Q_i) / (π T)`. -/
theorem trig_integral_fejerKernel {ι : Type*} [Fintype ι] (lam α : ι → ℝ)
    (Q : ι → ℕ) (hQ : ∀ i, 1 ≤ Q i) (X : ℝ) {T : ℝ} (hT : 0 < T)
    (hsep : ∀ d : ι → ℤ, (∀ i, |d i| < (Q i : ℤ)) → d ≠ 0 → T ≤ |∑ i, (d i : ℝ) * lam i|) :
    |(∫ x in (-X)..X, ∏ i, fejerKernel (Q i) (lam i * x - α i)) - 2 * X| ≤
      (∏ i, (Q i : ℝ)) / (Real.pi * T) := by
  classical
  set S : (i : ι) → Finset (ℕ × ℕ) := fun i ↦ Finset.range (Q i) ×ˢ Finset.range (Q i) with hS
  set c : ℂ := ∏ i, (1 / (Q i : ℂ)) with hc
  set θ : (ι → ℕ × ℕ) → ℝ := fun P ↦ ∑ i, (natPairDiff (P i) : ℝ) * lam i with hθ
  set φ : (ι → ℕ × ℕ) → ℝ := fun P ↦ ∑ i, (natPairDiff (P i) : ℝ) * α i with hφ
  set term : (ι → ℕ × ℕ) → ℝ → ℂ :=
    fun P x ↦ c * expChar (-φ P) * expChar (θ P * x) with hterm
  have hQpos : ∀ i, (0 : ℝ) < (Q i : ℝ) := fun i ↦ by exact_mod_cast hQ i
  have hexp : ∀ x : ℝ, ((∏ i, fejerKernel (Q i) (lam i * x - α i) : ℝ) : ℂ) =
      ∑ P ∈ Fintype.piFinset S, term P x := by
    intro x
    push_cast
    simp_rw [fejerKernel_expand]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← expChar_sum]
    change _ = c * expChar (-φ P) * expChar (θ P * x)
    rw [mul_assoc, ← expChar_add]
    congr 2
    rw [hφ, hθ, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [natPairDiff]
    ring
  have hcont : ∀ P, Continuous (term P) := fun P ↦ by
    have hc_ee := continuous_expChar
    rw [hterm]
    fun_prop
  have hint : (∫ x in (-X)..X, ((∏ i, fejerKernel (Q i) (lam i * x - α i) : ℝ) : ℂ)) =
      ∑ P ∈ Fintype.piFinset S, ∫ x in (-X)..X, term P x := by
    simp_rw [hexp]
    exact intervalIntegral.integral_finsetSum fun P _ ↦
      (hcont P).intervalIntegrable (μ := volume) (-X) X
  set δ : (ι → ℕ × ℕ) → ℂ :=
    fun P ↦ ∏ i, (if (P i).1 = (P i).2 then 1 / (Q i : ℂ) else 0) with hδ
  have hδsum : ∑ P ∈ Fintype.piFinset S, δ P = 1 := by
    simp only [hδ]
    rw [← Finset.prod_univ_sum (t := S)
      (f := fun i q ↦ if q.1 = q.2 then 1 / (Q i : ℂ) else 0)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hS, Finset.sum_product]
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    have hcongr : ∑ x ∈ Finset.range (Q i), (if x < Q i then 1 / (Q i : ℂ) else 0) =
        ∑ _x ∈ Finset.range (Q i), (1 / (Q i : ℂ)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      split_ifs
      rfl
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hQi0 : (Q i : ℂ) ≠ 0 := by exact_mod_cast (show Q i ≠ 0 by have := hQ i; omega)
    field_simp
  have hcn : ‖c‖ = ∏ i, (1 / (Q i : ℝ)) := by
    rw [hc, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hterm_bd : ∀ P ∈ Fintype.piFinset S,
      ‖(∫ x in (-X)..X, term P x) - (2 * X : ℝ) * δ P‖ ≤
        (∏ i, (1 / (Q i : ℝ))) / (Real.pi * T) := by
    intro P hP
    rw [Fintype.mem_piFinset] at hP
    by_cases hdiag : ∀ i, (P i).1 = (P i).2
    · have hd0 : ∀ i, (natPairDiff (P i) : ℝ) = 0 := fun i ↦ by simp [natPairDiff, hdiag i]
      have hθ0 : θ P = 0 := by simp [hθ, hd0]
      have hφ0 : φ P = 0 := by simp [hφ, hd0]
      have hδc : δ P = c := by
        rw [hδ, hc]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi := hdiag i
        split_ifs
        rfl
      have hfun : (fun x ↦ term P x) = fun _ ↦ c := by
        funext x
        simp [hterm, hθ0, hφ0, expChar_zero]
      rw [hfun, intervalIntegral.integral_const, hδc]
      simp only [sub_neg_eq_add, Complex.real_smul]
      rw [show (X + X : ℝ) = 2 * X by ring, sub_self, norm_zero]
      positivity
    · push Not at hdiag
      obtain ⟨i₀, hi₀⟩ := hdiag
      have hδ0 : δ P = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        split_ifs with heq
        · exact absurd heq hi₀
        · rfl
      have hdne : (fun i ↦ natPairDiff (P i)) ≠ 0 := fun h ↦ hi₀ (by
        have h0 := congrFun h i₀
        simp only [Pi.zero_apply, natPairDiff] at h0
        omega)
      have hdQ : ∀ i, |natPairDiff (P i)| < (Q i : ℤ) := fun i ↦ by
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp (hP i)).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp (hP i)).2
        simp only [natPairDiff]
        rw [abs_lt]
        constructor <;> omega
      have hθT : T ≤ |θ P| := hsep _ hdQ hdne
      have hθ0 : θ P ≠ 0 := fun h ↦ by
        rw [h, abs_zero] at hθT
        linarith
      rw [hδ0, mul_zero, sub_zero, hterm]
      simp only
      rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, hcn, norm_expChar, mul_one]
      have hb := integral_expChar_le hθ0 X
      have hp : 0 ≤ ∏ i, (1 / (Q i : ℝ)) := Finset.prod_nonneg fun i _ ↦ by positivity
      calc
        (∏ i, (1 / (Q i : ℝ))) * ‖∫ x in (-X)..X, expChar (θ P * x)‖
          ≤ (∏ i, (1 / (Q i : ℝ))) * (1 / (Real.pi * |θ P|)) :=
            mul_le_mul_of_nonneg_left hb hp
        _ ≤ (∏ i, (1 / (Q i : ℝ))) * (1 / (Real.pi * T)) := by gcongr
        _ = (∏ i, (1 / (Q i : ℝ))) / (Real.pi * T) := by ring
  have hmain :
      ‖((∫ x in (-X)..X, ∏ i, fejerKernel (Q i) (lam i * x - α i) : ℝ) : ℂ) - (2 * X : ℝ)‖ ≤
        (∏ i, (Q i : ℝ)) / (Real.pi * T) := by
    rw [← intervalIntegral.integral_ofReal, hint]
    have h2X : ((2 * X : ℝ) : ℂ) = ∑ P ∈ Fintype.piFinset S, (2 * X : ℝ) * δ P := by
      rw [← Finset.mul_sum, hδsum, mul_one]
    rw [h2X, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans ?_)
    rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul]
    have hprod : ((∏ i, (S i).card : ℕ) : ℝ) * ∏ i, (1 / (Q i : ℝ)) = ∏ i, (Q i : ℝ) := by
      push_cast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hS, Finset.card_product, Finset.card_range]
      have hQi := hQpos i
      push_cast
      field_simp
    rw [← mul_div_assoc, hprod]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmain
  exact hmain

/-! ### Hierarchical dominance, frequency linear forms, and `lem_freq` -/

/-- Hierarchical dominance for power linear combinations: if `ℓ ≠ 0` has entries `|ℓ_j| ≤ Q`, the
coefficients satisfy `b ≤ |β_j| ≤ B`, and `2 (K + 1) Q B ≤ b s` with `s ≥ 1`, then the leading
nonzero term dominates and `|∑_j ℓ_j β_j s^{e - j}| ≥ (b / 2) s^{e - K}`. -/
lemma hier_lower_bound {K : ℕ} (β : Fin (K + 1) → ℝ) {b B e s Q : ℝ} (hb0 : 0 < b)
    (hb : ∀ j, b ≤ |β j|) (hB : ∀ j, |β j| ≤ B) (hs : 1 ≤ s)
    (ℓ : Fin (K + 1) → ℤ) (hℓ : ℓ ≠ 0) (hℓQ : ∀ j, |(ℓ j : ℝ)| ≤ Q)
    (hsQ : 2 * ((K : ℝ) + 1) * Q * B ≤ b * s) :
    b / 2 * s ^ (e - (K : ℝ)) ≤ |∑ j, (ℓ j : ℝ) * β j * s ^ (e - (j : ℝ))| := by
  classical
  have hne : (Finset.univ.filter fun j ↦ ℓ j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hℓ (funext fun j ↦ by simpa using h (Finset.mem_univ j))
  set j0 := (Finset.univ.filter fun j ↦ ℓ j ≠ 0).min' hne
  have hj0 : ℓ j0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hlt : ∀ j, j < j0 → ℓ j = 0 := fun j hj ↦ by
    by_contra h
    exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (not_le.mpr hj)
  have hs0 : 0 < s := by linarith
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hℓQ j0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB j0)
  set M := s ^ (e - (j0 : ℝ)) with hM
  have hMpos : 0 < M := Real.rpow_pos_of_pos hs0 _
  have hmain : b * M ≤ |(ℓ j0 : ℝ) * β j0 * s ^ (e - (j0 : ℝ))| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have h1 : (1 : ℝ) ≤ |(ℓ j0 : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
    have hbj := hb j0
    have h2 : b ≤ |(ℓ j0 : ℝ)| * |β j0| := by nlinarith [abs_nonneg (β j0)]
    exact mul_le_mul_of_nonneg_right h2 hMpos.le
  have hother : ∀ j ∈ Finset.univ.erase j0,
      |(ℓ j : ℝ) * β j * s ^ (e - (j : ℝ))| ≤ Q * B * s ^ (e - (j0 : ℝ) - 1) := by
    intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · rw [hlt j h]
      simp only [Int.cast_zero, zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      have hexp : s ^ (e - (j : ℝ)) ≤ s ^ (e - (j0 : ℝ) - 1) := by
        refine Real.rpow_le_rpow_of_exponent_le hs ?_
        have hj' : (j0 : ℕ) + 1 ≤ (j : ℕ) := h
        have hjR : ((j0 : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hj'
        linarith
      exact mul_le_mul (mul_le_mul (hℓQ j) (hB j) (abs_nonneg _) hQ0) hexp
        (Real.rpow_pos_of_pos hs0 _).le (mul_nonneg hQ0 hB0)
  have hrest :
      |∑ j ∈ Finset.univ.erase j0, (ℓ j : ℝ) * β j * s ^ (e - (j : ℝ))| ≤ b / 2 * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hother).trans ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsM : s ^ (e - (j0 : ℝ) - 1) * s = M := by
      rw [hM, ← Real.rpow_add_one hs0.ne']
      ring_nf
    have hR : 0 ≤ s ^ (e - (j0 : ℝ) - 1) := (Real.rpow_pos_of_pos hs0 _).le
    push_cast
    have hKQB : (K : ℝ) * (Q * B) ≤ ((K : ℝ) + 1) * (Q * B) := by
      nlinarith [mul_nonneg hQ0 hB0]
    calc
      (K : ℝ) * (Q * B * s ^ (e - (j0 : ℝ) - 1))
        ≤ ((K : ℝ) + 1) * Q * B * s ^ (e - (j0 : ℝ) - 1) := by nlinarith
      _ ≤ (b * s / 2) * s ^ (e - (j0 : ℝ) - 1) := by
          gcongr
          linarith
      _ = b / 2 * M := by
          rw [← hsM]
          ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ (ℓ j : ℝ) * β j * s ^ (e - (j : ℝ))) (Finset.mem_univ j0)
  rw [← hsplit]
  have hMK : s ^ (e - (K : ℝ)) ≤ M := by
    refine Real.rpow_le_rpow_of_exponent_le hs ?_
    have hjK : ((j0 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j0.2
    linarith
  have htri := abs_sub_abs_le_abs_sub ((ℓ j0 : ℝ) * β j0 * s ^ (e - (j0 : ℝ)))
    (-∑ j ∈ Finset.univ.erase j0, (ℓ j : ℝ) * β j * s ^ (e - (j : ℝ)))
  rw [abs_neg, sub_neg_eq_add] at htri
  nlinarith

lemma genBinom_ne_zero {γ : ℝ} (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) (j : ℕ) : genBinom γ j ≠ 0 := by
  rw [genBinom_def, descPochhammer_eval_eq_prod_range]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr fun h ↦ hγZ i ?_)
    (by positivity)
  rw [h]
  norm_cast

private lemma exists_abs_bounds {K : ℕ} (β : Fin (K + 1) → ℝ) (h : ∀ j, β j ≠ 0) :
    ∃ b B : ℝ, 0 < b ∧ 0 ≤ B ∧ (∀ j, b ≤ |β j|) ∧ ∀ j, |β j| ≤ B := by
  obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image Finset.univ (fun j ↦ |β j|) Finset.univ_nonempty
  obtain ⟨j2, -, hj2⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |β j|) Finset.univ_nonempty
  exact ⟨|β j1|, |β j2|, abs_pos.mpr (h j1), abs_nonneg _,
    fun j ↦ hj1 j (Finset.mem_univ _), fun j ↦ hj2 j (Finset.mem_univ _)⟩

/-- Frequency linear form `Ξ_s(ℓ) = ∑_{j ≤ ⌊γ⌋₊} ℓ_j c_j(s)`. -/
noncomputable def fracPowerXi (γ s : ℝ) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ) : ℝ :=
  ∑ j : Fin (⌊γ⌋₊ + 1), (ℓ j : ℝ) * fracPowerCoeff γ j s

lemma fracPowerXi_def (γ s : ℝ) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ) :
    fracPowerXi γ s ℓ = ∑ j : Fin (⌊γ⌋₊ + 1), (ℓ j : ℝ) * fracPowerCoeff γ j s := by
  rfl

/-- Derivative `∂_s Ξ_s(ℓ) = ∑_{j ≤ ⌊γ⌋₊} ℓ_j binom(γ, j) (γ - j) s^{γ - 1 - j}`. -/
noncomputable def fracPowerDXi (γ s : ℝ) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ) : ℝ :=
  ∑ j : Fin (⌊γ⌋₊ + 1), (ℓ j : ℝ) * (genBinom γ j * (γ - (j : ℝ))) * s ^ (γ - 1 - (j : ℝ))

lemma fracPowerDXi_def (γ s : ℝ) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ) :
    fracPowerDXi γ s ℓ =
      ∑ j : Fin (⌊γ⌋₊ + 1),
        (ℓ j : ℝ) * (genBinom γ j * (γ - (j : ℝ))) * s ^ (γ - 1 - (j : ℝ)) := by
  rfl

lemma hasDerivAt_fracPowerXi (γ : ℝ) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ fracPowerXi γ t ℓ) (fracPowerDXi γ s ℓ) s := by
  have hfun : (fun t ↦ fracPowerXi γ t ℓ) =
      fun t ↦ ∑ j : Fin (⌊γ⌋₊ + 1), (ℓ j : ℝ) * (genBinom γ j * t ^ (γ - (j : ℝ))) := by
    ext t
    simp only [fracPowerXi_def, fracPowerCoeff_def]
  rw [hfun, fracPowerDXi_def]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
  have h := ((Real.hasDerivAt_rpow_const (p := γ - (j : ℝ)) (Or.inl hs.ne')).const_mul
    (genBinom γ j)).const_mul (ℓ j : ℝ)
  refine h.congr_deriv ?_
  rw [show γ - 1 - (j : ℝ) = γ - (j : ℝ) - 1 by ring]
  ring

/-- Parameterized uniform lower bound on `|fracPowerXi γ s ℓ|` for non-integer `γ`. -/
lemma fracPowerFreq_lower_bound {γ : ℝ} (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    ∃ b B : ℝ, 0 < b ∧ 0 ≤ B ∧
      ∀ (Q s : ℝ) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ), ℓ ≠ 0 → (∀ j, |(ℓ j : ℝ)| ≤ Q) → 1 ≤ s →
        2 * ((⌊γ⌋₊ : ℝ) + 1) * Q * B ≤ b * s →
          b / 2 * s ^ (γ - (⌊γ⌋₊ : ℝ)) ≤ |fracPowerXi γ s ℓ| := by
  obtain ⟨b, B, hb, hB0, hb1, hB1⟩ :=
    exists_abs_bounds (fun j : Fin (⌊γ⌋₊ + 1) ↦ genBinom γ j) fun j ↦ genBinom_ne_zero hγZ j
  refine ⟨b, B, hb, hB0, fun Q s ℓ hℓ hℓQ hs hsQ ↦ ?_⟩
  have h := hier_lower_bound (fun j : Fin (⌊γ⌋₊ + 1) ↦ genBinom γ j) (e := γ) hb hb1 hB1 hs ℓ
    hℓ hℓQ hsQ
  rw [fracPowerXi_def]
  simpa only [fracPowerCoeff_def, mul_assoc] using h

/-- Parameterized uniform lower bound on `|fracPowerDXi γ s ℓ|` for non-integer `γ`. -/
lemma fracPowerDFreq_lower_bound {γ : ℝ} (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    ∃ b B : ℝ, 0 < b ∧ 0 ≤ B ∧
      ∀ (Q s : ℝ) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ), ℓ ≠ 0 → (∀ j, |(ℓ j : ℝ)| ≤ Q) → 1 ≤ s →
        2 * ((⌊γ⌋₊ : ℝ) + 1) * Q * B ≤ b * s →
          b / 2 * s ^ (γ - (⌊γ⌋₊ : ℝ) - 1) ≤ |fracPowerDXi γ s ℓ| := by
  obtain ⟨b, B, hb, hB0, hb1, hB1⟩ :=
    exists_abs_bounds (fun j : Fin (⌊γ⌋₊ + 1) ↦ genBinom γ j * (γ - (j : ℝ))) fun j ↦
      mul_ne_zero (genBinom_ne_zero hγZ j)
        (sub_ne_zero.mpr fun h ↦ hγZ (j : ℕ) (by simpa using h))
  refine ⟨b, B, hb, hB0, fun Q s ℓ hℓ hℓQ hs hsQ ↦ ?_⟩
  have h := hier_lower_bound (fun j : Fin (⌊γ⌋₊ + 1) ↦ genBinom γ j * (γ - (j : ℝ)))
    (e := γ - 1) hb hb1 hB1 hs ℓ hℓ hℓQ hsQ
  rw [fracPowerDXi_def, show γ - (⌊γ⌋₊ : ℝ) - 1 = γ - 1 - (⌊γ⌋₊ : ℝ) by ring]
  exact h

private lemma log_cubed_le_rpow_half {N : ℕ} (hN : 1 ≤ N) :
    (Real.log (N : ℝ)) ^ 3 ≤ 216 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have h1 := Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) < 1 / 6)
  have h2 : (N : ℝ) ^ (1 / 6 : ℝ) / (1 / 6 : ℝ) = 6 * (N : ℝ) ^ (1 / 6 : ℝ) := by ring
  rw [h2] at h1
  have h3 : (Real.log (N : ℝ)) ^ 3 ≤ (6 * (N : ℝ) ^ (1 / 6 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlog0 h1 3
  calc
    (Real.log (N : ℝ)) ^ 3 ≤ (6 : ℝ) ^ 3 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) := by
      simpa [mul_pow] using h3
    _ = 216 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      norm_num

/-- **Frequency lower bound (`lem_freq`)**: for `γ > 0` with `γ ∉ ℤ`,
there exist `c₅ > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`, `n ∈ [N, 2 N)`, and nonzero
`ℓ ∈ ℤ^{⌊γ⌋₊ + 1}` with `‖ℓ‖_∞ ≤ (log N)^3`, `|Ξ_n(ℓ)| ≥ c₅ N^{γ - ⌊γ⌋₊}`. -/
theorem lem_freq {γ : ℝ} (hγ : 0 < γ) (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    ∃ c₅ > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n ∈ Finset.Ico N (2 * N),
      ∀ ℓ : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ ≠ 0 →
        (∀ j, |(ℓ j : ℝ)| ≤ (Real.log (N : ℝ)) ^ 3) →
          c₅ * (N : ℝ) ^ (γ - (⌊γ⌋₊ : ℝ)) ≤ |fracPowerXi γ (n : ℝ) ℓ| := by
  obtain ⟨b, B, hb, hB0, hfr⟩ := fracPowerFreq_lower_bound hγZ
  set k := ⌊γ⌋₊
  have hkγ : (k : ℝ) ≤ γ := Nat.floor_le hγ.le
  have hkne : (k : ℝ) ≠ γ := fun h ↦ hγZ k (by rw [← h]; norm_cast)
  have hς0 : 0 < γ - (k : ℝ) := sub_pos.mpr (lt_of_le_of_ne hkγ hkne)
  set M : ℝ := 2 * ((k : ℝ) + 1) * 216 * B / b
  have hM0 : 0 ≤ M := by positivity
  refine ⟨b / 2, by positivity, max 1 ⌈M ^ 2⌉₊, fun N hN n hn ℓ hℓ hℓQ ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hMN : M ^ 2 ≤ (N : ℝ) := by
    have hceil : ⌈M ^ 2⌉₊ ≤ N := le_of_max_le_right hN
    have hceilR : (⌈M ^ 2⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hceil
    exact (Nat.le_ceil (M ^ 2)).trans hceilR
  have hMhalf : M ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow : (M ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = M := by
      rw [← Real.rpow_natCast_mul hM0]
      norm_num
    calc
      M = (M ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := hpow.symm
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg M) hMN (by norm_num)
  have hNsplit : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  rw [Finset.mem_Ico] at hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hcond : 2 * ((k : ℝ) + 1) * (Real.log (N : ℝ)) ^ 3 * B ≤ b * (n : ℝ) := by
    have hlog3 := log_cubed_le_rpow_half hN1
    have hMb : 2 * ((k : ℝ) + 1) * 216 * B = M * b := by
      dsimp [M]
      field_simp
    calc
      2 * ((k : ℝ) + 1) * (Real.log (N : ℝ)) ^ 3 * B
        ≤ 2 * ((k : ℝ) + 1) * (216 * (N : ℝ) ^ (1 / 2 : ℝ)) * B := by gcongr
      _ = M * b * (N : ℝ) ^ (1 / 2 : ℝ) := by
          linear_combination (N : ℝ) ^ (1 / 2 : ℝ) * hMb
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * b * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = b * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = b * (N : ℝ) := by rw [hNsplit]
      _ ≤ b * (n : ℝ) := by gcongr
  have hxi := hfr ((Real.log (N : ℝ)) ^ 3) (n : ℝ) ℓ hℓ hℓQ (hN1R.trans hnN) hcond
  have hpow : (N : ℝ) ^ (γ - (k : ℝ)) ≤ (n : ℝ) ^ (γ - (k : ℝ)) :=
    Real.rpow_le_rpow hNpos.le hnN hς0.le
  calc
    b / 2 * (N : ℝ) ^ (γ - (k : ℝ)) ≤ b / 2 * (n : ℝ) ^ (γ - (k : ℝ)) := by gcongr
    _ ≤ |fracPowerXi γ (n : ℝ) ℓ| := hxi

/-! ### Mean-value counting and bad-pair bounds (`lem_bad`) -/

private lemma card_le_of_pairwise_gap (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → (b : ℝ) - (a : ℝ) ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
    linarith
  set m := S.min' hne
  have hsub : S ⊆ Finset.Icc m (m + ⌊D⌋₊) := by
    intro b hb
    have hmb : m ≤ b := S.min'_le b hb
    rw [Finset.mem_Icc]
    refine ⟨hmb, ?_⟩
    rcases hmb.eq_or_lt with h' | h'
    · omega
    · have hgap := h m (S.min'_mem hne) b hb h'
      have hfl : b - m ≤ ⌊D⌋₊ := Nat.le_floor (by push_cast [hmb]; linarith)
      omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hf := Nat.floor_le hD
  have hcardR : (S.card : ℝ) ≤ ((m + ⌊D⌋₊ + 1 - m : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [show m + ⌊D⌋₊ + 1 - m = ⌊D⌋₊ + 1 by omega] at hcardR
  push_cast at hcardR
  linarith

/-- Mean-value counting bound: if `|∂_s Ξ_s(ℓ)| ≥ δ > 0` on `[N, 2 N]`, then at most `2 T / δ + 1`
integers `n' ∈ [N, 2 N)` satisfy `|A + Ξ_{n'}(ℓ)| < T`. -/
lemma count_close_fracPowerXi (γ : ℝ) {N : ℕ} (hN : 1 ≤ N) (ℓ : Fin (⌊γ⌋₊ + 1) → ℤ)
    (A T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hd : ∀ s : ℝ, (N : ℝ) ≤ s → s ≤ 2 * (N : ℝ) → δ ≤ |fracPowerDXi γ s ℓ|) :
    (((Finset.Ico N (2 * N)).filter
      (fun n' : ℕ ↦ |A + fracPowerXi γ (n' : ℝ) ℓ| < T)).card : ℝ) ≤ 2 * T / δ + 1 := by
  refine card_le_of_pairwise_gap _ (by positivity) fun a ha b hb hab ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Ico] at ha hb
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha1 : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1.1
  have hb2 : (b : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hb.1.2.le
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hderiv : ∀ s ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivAt (fun t ↦ fracPowerXi γ t ℓ) (fracPowerDXi γ s ℓ) s :=
    fun s hs ↦ hasDerivAt_fracPowerXi γ ℓ (by rw [Set.mem_Icc] at hs; linarith)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ fracPowerXi γ t ℓ)
    (fracPowerDXi γ · ℓ) hab'
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩)
  have hcd := hd c (by linarith [hc.1]) (by linarith [hc.2])
  rw [hceq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (b : ℝ) - (a : ℝ)),
    le_div_iff₀ (by linarith)] at hcd
  have h2 : |fracPowerXi γ (b : ℝ) ℓ - fracPowerXi γ (a : ℝ) ℓ| < 2 * T := by
    have htri := abs_sub_le (A + fracPowerXi γ (b : ℝ) ℓ) 0 (A + fracPowerXi γ (a : ℝ) ℓ)
    rw [show A + fracPowerXi γ (b : ℝ) ℓ - (A + fracPowerXi γ (a : ℝ) ℓ) =
      fracPowerXi γ (b : ℝ) ℓ - fracPowerXi γ (a : ℝ) ℓ by ring] at htri
    simp only [sub_zero, zero_sub, abs_neg] at htri
    linarith [hb.2, ha.2]
  rw [le_div_iff₀ hδ]
  nlinarith

/-- Good-pair predicate from Section 11 (`Q = T = (log N)^3`): `(n, n')` is good if
`|Ξ_n(ℓ) + Ξ_{n'}(ℓ')| ≥ (log N)^3` for all nonzero `ℓ, ℓ'` with `‖ℓ‖_∞, ‖ℓ'‖_∞ ≤ (log N)^3`. -/
def fracPowerPaperGoodPair (γ : ℝ) (N n n' : ℕ) : Prop :=
  ∀ ℓ ℓ' : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ ≠ 0 → ℓ' ≠ 0 →
    (∀ j, |(ℓ j : ℝ)| ≤ (Real.log (N : ℝ)) ^ 3) →
    (∀ j, |(ℓ' j : ℝ)| ≤ (Real.log (N : ℝ)) ^ 3) →
      (Real.log (N : ℝ)) ^ 3 ≤ |fracPowerXi γ (n : ℝ) ℓ + fracPowerXi γ (n' : ℝ) ℓ'|

lemma fracPowerPaperGoodPair_def (γ : ℝ) (N n n' : ℕ) :
    fracPowerPaperGoodPair γ N n n' =
      (∀ ℓ ℓ' : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ ≠ 0 → ℓ' ≠ 0 →
        (∀ j, |(ℓ j : ℝ)| ≤ (Real.log (N : ℝ)) ^ 3) →
        (∀ j, |(ℓ' j : ℝ)| ≤ (Real.log (N : ℝ)) ^ 3) →
          (Real.log (N : ℝ)) ^ 3 ≤ |fracPowerXi γ (n : ℝ) ℓ + fracPowerXi γ (n' : ℝ) ℓ'|) := by
  rfl

/-- **Bad-pair counting bound (`lem_bad`)**: for `γ > 0` with `γ ∉ ℤ`,
there exists `C₆ > 0` such that for every `N ≥ 2`, the number of bad pairs
`(n, n') ∈ [N, 2 N) × [N, 2 N)` (not satisfying `fracPowerPaperGoodPair γ N n n'`) is at most
`C₆ (log N)^{6 ⌊γ⌋₊ + 9} N^{2 - (γ - ⌊γ⌋₊)}`. -/
theorem lem_bad {γ : ℝ} (hγ : 0 < γ) (hγZ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    ∃ C₆ > 0, ∀ N : ℕ, 2 ≤ N →
      ({p ∈ Set.Ico N (2 * N) ×ˢ Set.Ico N (2 * N) |
        ¬ fracPowerPaperGoodPair γ N p.1 p.2}.ncard : ℝ) ≤
          C₆ * (Real.log (N : ℝ)) ^ (6 * ⌊γ⌋₊ + 9) * (N : ℝ) ^ (2 - (γ - (⌊γ⌋₊ : ℝ))) := by
  classical
  obtain ⟨b', B', hb', hB'0, hdfr⟩ := fracPowerDFreq_lower_bound hγZ
  set k := ⌊γ⌋₊
  set ς := γ - (k : ℝ) with hς
  have hkγ : (k : ℝ) ≤ γ := Nat.floor_le hγ.le
  have hkne : (k : ℝ) ≠ γ := fun h ↦ hγZ k (by rw [← h]; norm_cast)
  have hς0 : 0 < ς := sub_pos.mpr (lt_of_le_of_ne hkγ hkne)
  have hς1 : ς < 1 := by
    rw [hς]
    linarith [Nat.lt_floor_add_one γ]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₈ : ℝ := b' / 2 * (2 : ℝ) ^ (ς - 1)
  have hc₈ : 0 < c₈ := by positivity
  set cD : ℝ := 2 / c₈ + 1 / (Real.log 2) ^ 3
  have hcD : 0 < cD := by positivity
  set cQ : ℝ := 2 + 1 / (Real.log 2) ^ 3
  have hcQ : 0 < cQ := by positivity
  set M' : ℝ := 2 * ((k : ℝ) + 1) * 216 * B' / b'
  have hM'0 : 0 ≤ M' := by positivity
  set N₀ : ℕ := max 2 ⌈M' ^ 2⌉₊
  set C_main : ℝ := cQ ^ (2 * (k + 1)) * cD
  set C_init : ℝ := (N₀ : ℝ) ^ 2 / ((Real.log 2) ^ (6 * k + 9) * (2 : ℝ) ^ (2 - ς))
  refine ⟨max C_main C_init + 1, by positivity, fun N hN2 ↦ ?_⟩
  set badFin := (Finset.Ico N (2 * N) ×ˢ Finset.Ico N (2 * N)).filter
    (fun p : ℕ × ℕ ↦ ¬ fracPowerPaperGoodPair γ N p.1 p.2)
  have hncard : {p ∈ Set.Ico N (2 * N) ×ˢ Set.Ico N (2 * N) |
      ¬ fracPowerPaperGoodPair γ N p.1 p.2}.ncard = badFin.card := by
    have hset : {p ∈ Set.Ico N (2 * N) ×ˢ Set.Ico N (2 * N) |
        ¬ fracPowerPaperGoodPair γ N p.1 p.2} = (badFin : Set (ℕ × ℕ)) := by
      ext ⟨n, n'⟩
      simp [badFin, Set.mem_prod]
    rw [hset, Set.ncard_coe_finset]
  rw [hncard]
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2R
  have hlogN_pos : 0 < Real.log (N : ℝ) := hlog2.trans_le hlogN_ge
  rcases lt_or_ge N N₀ with hlt | hge
  · have htriv : (badFin.card : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
      have hc1 : badFin.card ≤ N₀ ^ 2 := by
        calc
          badFin.card ≤ (Finset.Ico N (2 * N) ×ˢ Finset.Ico N (2 * N)).card :=
            Finset.card_filter_le _ _
          _ = N * N := by simp [Nat.card_Ico, show 2 * N - N = N by omega]
          _ ≤ N₀ * N₀ := Nat.mul_le_mul hlt.le hlt.le
          _ = N₀ ^ 2 := (sq N₀).symm
      exact_mod_cast hc1
    have hpow_log : (Real.log 2) ^ (6 * k + 9) ≤ (Real.log (N : ℝ)) ^ (6 * k + 9) :=
      pow_le_pow_left₀ hlog2.le hlogN_ge _
    have hpow_N : (2 : ℝ) ^ (2 - ς) ≤ (N : ℝ) ^ (2 - ς) :=
      Real.rpow_le_rpow (by norm_num) hN2R (by linarith)
    have hCinit : C_init ≤ max C_main C_init + 1 :=
      (le_max_right _ _).trans (by linarith)
    calc
      (badFin.card : ℝ) ≤ (N₀ : ℝ) ^ 2 := htriv
      _ = C_init * ((Real.log 2) ^ (6 * k + 9) * (2 : ℝ) ^ (2 - ς)) := by
          dsimp [C_init]
          field_simp
      _ ≤ (max C_main C_init + 1) * ((Real.log (N : ℝ)) ^ (6 * k + 9) * (N : ℝ) ^ (2 - ς)) :=
          mul_le_mul hCinit (mul_le_mul hpow_log hpow_N (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (max C_main C_init + 1) * (Real.log (N : ℝ)) ^ (6 * k + 9) * (N : ℝ) ^ (2 - ς) := by
          ring
  · set Qr : ℝ := (Real.log (N : ℝ)) ^ 3
    have hQr_ge : (Real.log 2) ^ 3 ≤ Qr := pow_le_pow_left₀ hlog2.le hlogN_ge 3
    have hQr_pos : 0 < Qr := (pow_pos hlog2 3).trans_le hQr_ge
    have h1_le_Qr : 1 ≤ Qr / (Real.log 2) ^ 3 := (one_le_div (pow_pos hlog2 3)).mpr hQr_ge
    set Qi : ℕ := ⌊Qr⌋₊
    have hQi_le : (Qi : ℝ) ≤ Qr := Nat.floor_le hQr_pos.le
    set I := Finset.Ico N (2 * N)
    set box := Fintype.piFinset
      (fun _ : Fin (k + 1) ⊕ Fin (k + 1) ↦ Finset.Icc (-(Qi : ℤ)) (Qi : ℤ))
    set δ : ℝ := c₈ * (N : ℝ) ^ (ς - 1)
    have hδ0 : 0 < δ := by positivity
    have hM'N : M' ^ 2 ≤ (N : ℝ) := by
      have hceil : ⌈M' ^ 2⌉₊ ≤ N := (le_max_right 2 _).trans hge
      have hceilR : (⌈M' ^ 2⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hceil
      exact (Nat.le_ceil (M' ^ 2)).trans hceilR
    have hM'half : M' ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hpow : (M' ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = M' := by
        rw [← Real.rpow_natCast_mul hM'0]
        norm_num
      calc
        M' = (M' ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := hpow.symm
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg M') hM'N (by norm_num)
    have hNsplit : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hd_all : ∀ ℓ' : Fin (k + 1) → ℤ, ℓ' ≠ 0 → (∀ j, |(ℓ' j : ℝ)| ≤ Qr) →
        ∀ s : ℝ, (N : ℝ) ≤ s → s ≤ 2 * (N : ℝ) → δ ≤ |fracPowerDXi γ s ℓ'| := by
      intro ℓ' hℓ' hℓ'Q s hs1 hs2
      have hlog3 := log_cubed_le_rpow_half (by omega : 1 ≤ N)
      have hMb : 2 * ((k : ℝ) + 1) * 216 * B' = M' * b' := by
        dsimp [M']
        field_simp
      have hcond : 2 * ((k : ℝ) + 1) * Qr * B' ≤ b' * s := by
        calc
          2 * ((k : ℝ) + 1) * Qr * B'
            ≤ 2 * ((k : ℝ) + 1) * (216 * (N : ℝ) ^ (1 / 2 : ℝ)) * B' := by gcongr
          _ = M' * b' * (N : ℝ) ^ (1 / 2 : ℝ) := by
              linear_combination (N : ℝ) ^ (1 / 2 : ℝ) * hMb
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * b' * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
          _ = b' * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = b' * (N : ℝ) := by rw [hNsplit]
          _ ≤ b' * s := by gcongr
      have hd1 := hdfr Qr s ℓ' hℓ' hℓ'Q (hN1R.trans hs1) hcond
      have h2N : (2 * (N : ℝ)) ^ (ς - 1) ≤ s ^ (ς - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hs2 (by linarith)
      have hmul : c₈ * (N : ℝ) ^ (ς - 1) = b' / 2 * (2 * (N : ℝ)) ^ (ς - 1) := by
        dsimp [c₈]
        rw [Real.mul_rpow (by norm_num) hNpos.le]
        ring
      calc
        δ = b' / 2 * (2 * (N : ℝ)) ^ (ς - 1) := hmul
        _ ≤ b' / 2 * s ^ (ς - 1) := by gcongr
        _ ≤ |fracPowerDXi γ s ℓ'| := hd1
    set D : ℝ := cD * Qr * (N : ℝ) ^ (1 - ς)
    have hD0 : 0 ≤ D := by positivity
    have hD_ge : 2 * Qr / δ + 1 ≤ D := by
      have hpow_inv : (N : ℝ) ^ (1 - ς) * (N : ℝ) ^ (ς - 1) = 1 := by
        rw [← Real.rpow_add hNpos]
        norm_num
      have hdiv_eq : 2 * Qr / δ = (2 / c₈) * Qr * (N : ℝ) ^ (1 - ς) := by
        rw [div_eq_iff hδ0.ne']
        dsimp [δ]
        symm
        calc
          (2 / c₈) * Qr * (N : ℝ) ^ (1 - ς) * (c₈ * (N : ℝ) ^ (ς - 1))
            = (2 / c₈ * c₈) * Qr * ((N : ℝ) ^ (1 - ς) * (N : ℝ) ^ (ς - 1)) := by ring
          _ = 2 * Qr := by
              rw [div_mul_cancel₀ 2 hc₈.ne', hpow_inv]
              ring
      have hN1s : 1 ≤ (N : ℝ) ^ (1 - ς) := Real.one_le_rpow hN1R (by linarith)
      have h1_le : 1 ≤ (1 / (Real.log 2) ^ 3) * Qr * (N : ℝ) ^ (1 - ς) := by
        have hq : 1 ≤ (1 / (Real.log 2) ^ 3) * Qr := by
          simpa [div_eq_inv_mul, one_div] using h1_le_Qr
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((1 / (Real.log 2) ^ 3) * Qr) * (N : ℝ) ^ (1 - ς) :=
            mul_le_mul hq hN1s zero_le_one (by positivity)
      rw [hdiv_eq]
      dsimp [D, cD]
      linarith
    set S : ℕ → ((Fin (k + 1) ⊕ Fin (k + 1)) → ℤ) → Finset ℕ := fun n d ↦
      I.filter (fun n' ↦ (fun j ↦ d (Sum.inr j)) ≠ 0 ∧
        (∀ j, |(d (Sum.inr j) : ℝ)| ≤ Qr) ∧
        |fracPowerXi γ (n : ℝ) (fun j ↦ d (Sum.inl j)) +
          fracPowerXi γ (n' : ℝ) (fun j ↦ d (Sum.inr j))| < Qr)
    have hsub : badFin ⊆
        I.biUnion (fun n ↦ box.biUnion (fun d ↦ (S n d).image (fun n' ↦ (n, n')))) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hbad⟩ := hp
      rw [fracPowerPaperGoodPair_def] at hbad
      push Not at hbad
      obtain ⟨ℓ, ℓ', _, hℓ'0, hℓQ, hℓ'Q, hltT⟩ := hbad
      let d : Fin (k + 1) ⊕ Fin (k + 1) → ℤ := Sum.elim ℓ ℓ'
      rw [Finset.mem_biUnion]
      refine ⟨p.1, h1, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨d, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hiQ : |(d i : ℝ)| ≤ Qr := by
          cases i with
          | inl j => exact hℓQ j
          | inr j => exact hℓ'Q j
        have hnat : (d i).natAbs ≤ Qi := by
          refine Nat.le_floor ?_
          simpa [Int.cast_abs] using hiQ
        have hcast : |(d i : ℤ)| ≤ (Qi : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hnat
        exact abs_le.mp hcast
      · rw [Finset.mem_image]
        refine ⟨p.2, Finset.mem_filter.mpr ⟨h2, hℓ'0, hℓ'Q, hltT⟩, rfl⟩
    have hS_card : ∀ n, ∀ d ∈ box, ((S n d).card : ℝ) ≤ D := by
      intro n d _
      by_cases hr : (fun j ↦ d (Sum.inr j)) ≠ 0 ∧ ∀ j, |(d (Sum.inr j) : ℝ)| ≤ Qr
      · have hc := count_close_fracPowerXi γ (by omega : 1 ≤ N) (fun j ↦ d (Sum.inr j))
          (fracPowerXi γ (n : ℝ) (fun j ↦ d (Sum.inl j))) Qr δ hQr_pos.le hδ0
          (hd_all _ hr.1 hr.2)
        refine le_trans ?_ (hc.trans hD_ge)
        exact_mod_cast Finset.card_le_card fun n' hn' ↦ by
          rw [Finset.mem_filter] at hn' ⊢
          exact ⟨hn'.1, hn'.2.2.2⟩
      · have hemp : S n d = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n' _ hmem
          exact hr ⟨hmem.1, hmem.2.1⟩
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        exact hD0
    have hbox_card : (box.card : ℝ) ≤ (cQ * Qr) ^ (2 * (k + 1)) := by
      have hcard_eq : box.card = (2 * Qi + 1) ^ (2 * (k + 1)) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, Int.card_Icc,
          show k + 1 + (k + 1) = 2 * (k + 1) by ring]
        congr 1
        omega
      have h2Qi : 2 * (Qi : ℝ) + 1 ≤ cQ * Qr := by
        have h1 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 3) * Qr := by
          simpa [div_eq_inv_mul, one_div] using h1_le_Qr
        dsimp [cQ]
        linarith
      rw [hcard_eq]
      push_cast
      exact pow_le_pow_left₀ (by positivity) h2Qi _
    have hcard_tot : (badFin.card : ℝ) ≤ ∑ n ∈ I, ∑ d ∈ box, ((S n d).card : ℝ) := by
      have hnat : badFin.card ≤ ∑ n ∈ I, ∑ d ∈ box, (S n d).card := by
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun n _ ↦ ?_
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ ↦ Finset.card_image_le)
      exact_mod_cast hnat
    have hCmain : C_main ≤ max C_main C_init + 1 :=
      (le_max_left _ _).trans (by linarith)
    have hQr_pow : Qr ^ (2 * (k + 1)) * Qr = (Real.log (N : ℝ)) ^ (6 * k + 9) := by
      rw [← pow_succ, ← pow_mul]
      congr 1
      ring
    have hN_pow : (N : ℝ) * (N : ℝ) ^ (1 - ς) = (N : ℝ) ^ (2 - ς) := by
      rw [mul_comm, ← Real.rpow_add_one hNpos.ne']
      congr 1
      ring
    calc
      (badFin.card : ℝ) ≤ ∑ n ∈ I, ∑ d ∈ box, ((S n d).card : ℝ) := hcard_tot
      _ ≤ ∑ _n ∈ I, ∑ _d ∈ box, D :=
          Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun d hd ↦ hS_card n d hd
      _ = (N : ℝ) * ((box.card : ℝ) * D) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          simp [I, Nat.card_Ico, show 2 * N - N = N by omega]
      _ ≤ (N : ℝ) * ((cQ * Qr) ^ (2 * (k + 1)) * D) := by gcongr
      _ = C_main * (Qr ^ (2 * (k + 1)) * Qr) * ((N : ℝ) * (N : ℝ) ^ (1 - ς)) := by
          dsimp [C_main, D]
          rw [mul_pow]
          ring
      _ = C_main * (Real.log (N : ℝ)) ^ (6 * k + 9) * (N : ℝ) ^ (2 - ς) := by
          rw [hQr_pow, hN_pow]
      _ ≤ (max C_main C_init + 1) * (Real.log (N : ℝ)) ^ (6 * k + 9) * (N : ℝ) ^ (2 - ς) := by
          gcongr

/-! ### Parameterized good-pair predicate and counting for Fejér moments -/

/-- Joint frequency vector `(c_0(n), ..., c_k(n), c_0(n'), ..., c_k(n'))` of a pair `(n, n')`. -/
noncomputable def fracPowerPairFreq (γ : ℝ) (n n' : ℕ) :
    Fin (⌊γ⌋₊ + 1) ⊕ Fin (⌊γ⌋₊ + 1) → ℝ :=
  Sum.elim (fun j : Fin (⌊γ⌋₊ + 1) ↦ fracPowerCoeff γ j (n : ℝ))
    (fun j : Fin (⌊γ⌋₊ + 1) ↦ fracPowerCoeff γ j (n' : ℝ))

lemma fracPowerPairFreq_def (γ : ℝ) (n n' : ℕ) :
    fracPowerPairFreq γ n n' =
      Sum.elim (fun j : Fin (⌊γ⌋₊ + 1) ↦ fracPowerCoeff γ j (n : ℝ))
        (fun j : Fin (⌊γ⌋₊ + 1) ↦ fracPowerCoeff γ j (n' : ℝ)) := by
  rfl

/-- Parameterized good-pair predicate for Fejér degree `Q` and frequency threshold `T`: every
nonzero integer vector `d` in the open box `|d_i| < Q` satisfies `|∑_i d_i λ_i| ≥ T`. -/
def fracPowerGoodPair (γ : ℝ) (Q : ℕ) (T : ℝ) (n n' : ℕ) : Prop :=
  ∀ d : Fin (⌊γ⌋₊ + 1) ⊕ Fin (⌊γ⌋₊ + 1) → ℤ, (∀ i, |d i| < (Q : ℤ)) → d ≠ 0 →
    T ≤ |∑ i, (d i : ℝ) * fracPowerPairFreq γ n n' i|

lemma fracPowerGoodPair_def (γ : ℝ) (Q : ℕ) (T : ℝ) (n n' : ℕ) :
    fracPowerGoodPair γ Q T n n' =
      (∀ d : Fin (⌊γ⌋₊ + 1) ⊕ Fin (⌊γ⌋₊ + 1) → ℤ, (∀ i, |d i| < (Q : ℤ)) → d ≠ 0 →
        T ≤ |∑ i, (d i : ℝ) * fracPowerPairFreq γ n n' i|) := by
  rfl

/-- Parameterized bad-pair counting bound: if `|Ξ_n(ℓ)| ≥ T₁ ≥ T` for nonzero `ℓ` in `(-Q, Q)`
and at most `D` integers `n' ∈ [N, 2 N)` satisfy `|A + Ξ_{n'}(ℓ')| < T` for each nonzero `ℓ'`,
then at most `N (2 Q)^{2 (⌊γ⌋₊ + 1)} D` pairs in `[N, 2 N)^2` fail `fracPowerGoodPair γ Q T`. -/
lemma bad_pair_card_le {γ : ℝ} (N Q : ℕ) {T T₁ D : ℝ}
    [DecidablePred (fun p : ℕ × ℕ ↦ ¬ fracPowerGoodPair γ Q T p.1 p.2)]
    (hD : 0 ≤ D) (hTT₁ : T ≤ T₁)
    (hfreq : ∀ n ∈ Finset.Ico N (2 * N), ∀ ℓ : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ ≠ 0 →
      (∀ j, |ℓ j| < (Q : ℤ)) → T₁ ≤ |fracPowerXi γ (n : ℝ) ℓ|)
    (hcount : ∀ ℓ' : Fin (⌊γ⌋₊ + 1) → ℤ, ℓ' ≠ 0 → (∀ j, |ℓ' j| < (Q : ℤ)) → ∀ A : ℝ,
      (((Finset.Ico N (2 * N)).filter
        (fun n' : ℕ ↦ |A + fracPowerXi γ (n' : ℝ) ℓ'| < T)).card : ℝ) ≤ D) :
    (((Finset.Ico N (2 * N) ×ˢ Finset.Ico N (2 * N)).filter
      (fun p : ℕ × ℕ ↦ ¬ fracPowerGoodPair γ Q T p.1 p.2)).card : ℝ) ≤
        (N : ℝ) * (2 * (Q : ℝ)) ^ (2 * (⌊γ⌋₊ + 1)) * D := by
  set I := Finset.Ico N (2 * N)
  set badFin := (I ×ˢ I).filter (fun p : ℕ × ℕ ↦ ¬ fracPowerGoodPair γ Q T p.1 p.2)
  classical
  set box := Fintype.piFinset
    (fun _ : Fin (⌊γ⌋₊ + 1) ⊕ Fin (⌊γ⌋₊ + 1) ↦ Finset.Ioo (-(Q : ℤ)) (Q : ℤ))
  set S : ℕ → ((Fin (⌊γ⌋₊ + 1) ⊕ Fin (⌊γ⌋₊ + 1)) → ℤ) → Finset ℕ := fun n d ↦
    I.filter (fun n' ↦ (fun j ↦ d (Sum.inr j)) ≠ 0 ∧
      |fracPowerXi γ (n : ℝ) (fun j ↦ d (Sum.inl j)) +
        fracPowerXi γ (n' : ℝ) (fun j ↦ d (Sum.inr j))| < T)
  have hsub : badFin ⊆
      I.biUnion (fun n ↦ box.biUnion (fun d ↦ (S n d).image (fun n' ↦ (n, n')))) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hbad⟩ := hp
    rw [fracPowerGoodPair_def] at hbad
    push Not at hbad
    obtain ⟨d, hdQ, hd0, hdT⟩ := hbad
    have hsplit : ∑ i, (d i : ℝ) * fracPowerPairFreq γ p.1 p.2 i =
        fracPowerXi γ (p.1 : ℝ) (fun j ↦ d (Sum.inl j)) +
          fracPowerXi γ (p.2 : ℝ) (fun j ↦ d (Sum.inr j)) := by
      rw [Fintype.sum_sum_type, fracPowerXi_def, fracPowerXi_def, fracPowerPairFreq_def]
      rfl
    rw [hsplit] at hdT
    have hr : (fun j ↦ d (Sum.inr j)) ≠ 0 := by
      intro hr0
      have hl : (fun j ↦ d (Sum.inl j)) ≠ 0 := by
        intro hl0
        apply hd0
        funext i
        cases i with
        | inl j => exact congrFun hl0 j
        | inr j => exact congrFun hr0 j
      have hXr : fracPowerXi γ (p.2 : ℝ) (fun j ↦ d (Sum.inr j)) = 0 := by
        rw [hr0, fracPowerXi_def]
        simp
      rw [hXr, add_zero] at hdT
      have hfr := hfreq p.1 h1 _ hl fun j ↦ hdQ (Sum.inl j)
      linarith
    rw [Finset.mem_biUnion]
    refine ⟨p.1, h1, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨d, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Ioo]
      exact abs_lt.mp (hdQ i)
    · rw [Finset.mem_image]
      exact ⟨p.2, Finset.mem_filter.mpr ⟨h2, hr, hdT⟩, rfl⟩
  have hS : ∀ n, ∀ d ∈ box, ((S n d).card : ℝ) ≤ D := by
    intro n d hd
    by_cases hr : (fun j ↦ d (Sum.inr j)) = 0
    · have hemp : S n d = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _ h
        exact h.1 hr
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact hD
    · have hdQ : ∀ j, |d (Sum.inr j)| < (Q : ℤ) := by
        intro j
        rw [Fintype.mem_piFinset] at hd
        exact abs_lt.mpr (Finset.mem_Ioo.mp (hd (Sum.inr j)))
      refine le_trans ?_ (hcount _ hr hdQ (fracPowerXi γ (n : ℝ) (fun j ↦ d (Sum.inl j))))
      exact_mod_cast Finset.card_le_card fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
  have hbox : (box.card : ℝ) ≤ (2 * (Q : ℝ)) ^ (2 * (⌊γ⌋₊ + 1)) := by
    have hnat : box.card ≤ (2 * Q) ^ (2 * (⌊γ⌋₊ + 1)) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Int.card_Ioo,
        show ⌊γ⌋₊ + 1 + (⌊γ⌋₊ + 1) = 2 * (⌊γ⌋₊ + 1) by ring]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hnat
  have hcard : (badFin.card : ℝ) ≤ ∑ n ∈ I, ∑ d ∈ box, ((S n d).card : ℝ) := by
    have hnat : badFin.card ≤ ∑ n ∈ I, ∑ d ∈ box, (S n d).card := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ ↦ Finset.card_image_le)
    exact_mod_cast hnat
  refine hcard.trans ?_
  calc
    ∑ n ∈ I, ∑ d ∈ box, ((S n d).card : ℝ) ≤ ∑ _n ∈ I, ∑ _d ∈ box, D :=
      Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun d hd ↦ hS n d hd
    _ = (N : ℝ) * ((box.card : ℝ) * D) := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      simp [I, Nat.card_Ico, show 2 * N - N = N by omega]
    _ ≤ (N : ℝ) * ((2 * (Q : ℝ)) ^ (2 * (⌊γ⌋₊ + 1)) * D) := by gcongr
    _ = (N : ℝ) * (2 * (Q : ℝ)) ^ (2 * (⌊γ⌋₊ + 1)) * D := by ring

end Papers.arxiv_2610_39637
