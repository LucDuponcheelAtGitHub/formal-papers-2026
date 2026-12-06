module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2609_14471.Appendix
import Papers.arxiv_2609_14471.FourierCloseness
import Papers.arxiv_2609_14471.MajorArcs
import Papers.arxiv_2609_14471.MinorArcs
import Papers.arxiv_2609_14471.ShortIntervalReduction

/-!
# Main Theorem: Conditional Power-Saving Bound for Shifted Primes (`arXiv:2609.14471`)

This module formalizes the circle-method convolution identity
`\eqref{eq:key observation with integral}`, the parameter-optimization argument (Section 2,
lines 262–317), and Theorem 1.1 of Qijun Gu and Minh Quang Nguyễn
(`arXiv:2609.14471v4`, `conditional_paper_v4.tex`) both conditionally under standard Lean axioms
(`_of_grh`) and unconditionalized via the registered Dirichlet GRH pillar
(`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`), together with a joint non-vacuity
check on the parameter scales and a shifted-prime-free set.

## Main declarations

- `Papers.arxiv_2609_14471.intervalIntegral_norm_sq_indicator_mul_fourierHat_proofF_eq_zero`:
  The key integral vanishing identity `\eqref{eq:key observation with integral}` when
  $(A - A) \cap \{p + 1 : p \text{ prime}\} = \emptyset$.
- `Papers.arxiv_2609_14471.sarkozy_shifted_primes_of_exponents_of_grh`,
  `Papers.arxiv_2609_14471.sarkozy_shifted_primes_of_exponents`:
  General power-saving theorem for arbitrary admissible scale exponents
  $T = N^w$, $Q = N^x$, $R = N^y$ and $0 < \theta < 1$.
- `Papers.arxiv_2609_14471.shifted_primes_sarkozy_bound_of_grh`,
  `Papers.arxiv_2609_14471.shifted_primes_sarkozy_bound`:
  Theorem 1.1, specializing $T = Q = N^{1/90}$ and $R = N^{1/9}$
  to obtain $|A| \le C N^{89/90 + \varepsilon}$ under standard Lean axioms assuming
  `GeneralizedRiemannHypothesis` and via Dirichlet GRH.
- `Papers.arxiv_2609_14471.mainTheorem_scales_and_witness_jointly_satisfiable`:
  Joint satisfiability witness showing non-vacuity of the scale hypotheses alongside a
  nontrivial shifted-prime-free set $A \subseteq [1, N]$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 1 (lines 121–134) and
  Section 2 (lines 260–317).

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Key circle-method integral identity -/

/-- If $A \subseteq \{1, \dots, N\}$ contains no two elements differing by $p + 1$ ($p$ prime),
then $\int_0^1 |\widehat{\mathbf{1}_A}(\alpha)|^2\,\widehat{f}(\alpha)\,d\alpha = 0$
(`\eqref{eq:key observation with integral}`). -/
theorem intervalIntegral_norm_sq_indicator_mul_fourierHat_proofF_eq_zero
    (A : Finset ℕ) (N : ℕ) (Q T : ℝ)
    (hno : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ p : ℕ, p.Prime → (a₁ : ℤ) - a₂ ≠ (p : ℤ) + 1) :
    ∫ α in (0 : ℝ)..1,
        ((‖CircleMethod.fourierSum (fun _ ↦ (1 : ℂ)) (A.image Nat.cast) α‖ ^ 2 : ℝ) : ℂ) *
          CircleMethod.trigPoly (fun n ↦ (proofF N Q T n : ℂ)) 0 N α = 0 := by
  rw [intervalIntegral_norm_sq_indicator_mul_trigPoly]
  refine Finset.sum_eq_zero fun a₁ ha₁ ↦ Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_
  split_ifs with hmem
  · have hv0 : vonMangoldtPrimeInt (((a₂ : ℤ) - a₁) - 1) = 0 := by
      have hnn : 0 ≤ (a₂ : ℤ) - a₁ - 1 := by omega
      rw [vonMangoldtPrimeInt_of_nonneg hnn, Nat.primeVonMangoldt_def]
      split_ifs with hp
      · exfalso
        have hdiff : (a₂ : ℤ) - a₁ = (((a₂ : ℤ) - a₁ - 1).natAbs : ℤ) + 1 := by
          have hcast : ((((a₂ : ℤ) - a₁ - 1).natAbs : ℕ) : ℤ) = (a₂ : ℤ) - a₁ - 1 :=
            Int.natAbs_of_nonneg hnn
          omega
        exact hno a₂ ha₂ a₁ ha₁ _ hp hdiff
      · rfl
    simp [proofF_def, hv0]
  · rfl

/-! ### Exponent optimization and circle-method integral splitting -/

private lemma tendsto_rpow_neg_atTop {a : ℝ} (ha : a < 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ a) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := (ε / 2) ^ a⁻¹
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 K)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (half_pos hε) _
  have hK_lt : K < (N : ℝ) := (le_max_right 1 K).trans_lt (hN₀.trans_le (Nat.cast_le.mpr hN))
  have h1_lt : (1 : ℝ) < (N : ℝ) := (le_max_left 1 K).trans_lt (hN₀.trans_le (Nat.cast_le.mpr hN))
  have hpow_le : (N : ℝ) ^ a ≤ K ^ a :=
    Real.rpow_le_rpow_of_nonpos hK_pos hK_lt.le ha.le
  have hKa : K ^ a = ε / 2 := by
    dsimp only [K]
    rw [← Real.rpow_mul (half_pos hε).le, inv_mul_cancel₀ ha.ne, Real.rpow_one]
  have hnn : 0 ≤ (N : ℝ) ^ a := Real.rpow_nonneg (by linarith) a
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma re_fourierSum_indicator_ge_of_abs_le {A : Finset ℕ} {N : ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) {η α : ℝ} (hη4 : η < 1 / 4)
    (hα : |α| ≤ η / (N : ℝ)) :
    (A.card : ℝ) * Real.cos (2 * Real.pi * η) ≤
      (CircleMethod.fourierSum (fun _ ↦ (1 : ℂ)) (A.image Nat.cast) α).re := by
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsum_eq : CircleMethod.fourierSum (fun _ ↦ (1 : ℂ)) (A.image Nat.cast) α =
      ∑ a ∈ A, CircleMethod.stdExp ((a : ℝ) * α) := by
    rw [CircleMethod.fourierSum_def, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    exact Finset.sum_congr rfl fun a _ ↦ by simp
  rw [hsum_eq, Complex.re_sum]
  have hterm : ∀ a ∈ A, Real.cos (2 * Real.pi * η) ≤
      (CircleMethod.stdExp ((a : ℝ) * α)).re := by
    intro a ha
    have haN := hA a ha
    have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have ha_le : (a : ℝ) ≤ N := Nat.cast_le.mpr haN.2
    have harg : (CircleMethod.stdExp ((a : ℝ) * α)).re = Real.cos (2 * Real.pi * (a : ℝ) * α) := by
      rw [CircleMethod.stdExp_def]
      have hid : (2 : ℂ) * Real.pi * Complex.I * (((a : ℝ) * α : ℝ) : ℂ) =
          (((2 * Real.pi * (a : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hid, Complex.exp_ofReal_mul_I_re]
    have habs : |2 * Real.pi * (a : ℝ) * α| ≤ 2 * Real.pi * η := by
      have h1 : |2 * Real.pi * (a : ℝ) * α| = 2 * Real.pi * (a : ℝ) * |α| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg ha_nn]
      by_cases hN0 : N = 0
      · exfalso; omega
      · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        calc |2 * Real.pi * (a : ℝ) * α|
            = 2 * Real.pi * (a : ℝ) * |α| := h1
          _ ≤ 2 * Real.pi * (N : ℝ) * (η / (N : ℝ)) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le Real.two_pi_pos.le) hα
                (abs_nonneg α) (by positivity)
          _ = 2 * Real.pi * η := by field_simp [hN_pos.ne']
    have h2pi_eta_le_pi : 2 * Real.pi * η ≤ Real.pi := by nlinarith [Real.pi_pos]
    rw [harg, ← Real.cos_abs (2 * Real.pi * (a : ℝ) * α)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h2pi_eta_le_pi habs
  calc (A.card : ℝ) * Real.cos (2 * Real.pi * η)
      = ∑ _a ∈ A, Real.cos (2 * Real.pi * η) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ A, (CircleMethod.stdExp ((a : ℝ) * α)).re := Finset.sum_le_sum hterm

private lemma norm_sq_ge_re_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  exact le_add_of_nonneg_right (sq_nonneg z.im)

private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ a) n, ← Real.rpow_mul hx]

/-- General conditional power-saving theorem for Sárközy's theorem on shifted primes
(Section 2, lines 262–314, standard Lean axioms assuming `GeneralizedRiemannHypothesis`): given
exponents $w, x, y > 0$ with $x \le y \le 1/5$ and $4x + y + 3w < 1$, and any $0 < \theta < 1$, let
$$\delta = \min\!\left(\theta x,\; \theta w,\; \frac{y}{2} - x - 3w,\;
\frac{1}{2} - x - 3w - 4y,\; 1 - (4x + y + 3w)\right).$$
If $\delta > 0$, then for every $\varepsilon > 0$ there exists $C > 0$ such that any
$A \subseteq \{1, \dots, N\}$ with $(A - A) \cap \{p + 1 : p \text{ prime}\} = \emptyset$
satisfies $|A| \le C N^{1 - \delta + \varepsilon}$. -/
theorem sarkozy_shifted_primes_of_exponents_of_grh (hGRH : GeneralizedRiemannHypothesis)
    {w x y θ ε : ℝ} (hw : 0 < w) (hx : 0 < x) (hxy : x ≤ y) (hy5 : y ≤ 1 / 5)
    (hsum1 : 4 * x + y + 3 * w < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε)
    (hδ_pos : 0 < min (θ * x) (min (θ * w) (min (y / 2 - x - 3 * w)
      (min (1 / 2 - x - 3 * w - 4 * y) (1 - (4 * x + y + 3 * w)))))) :
    let δ : ℝ := min (θ * x) (min (θ * w) (min (y / 2 - x - 3 * w)
      (min (1 / 2 - x - 3 * w - 4 * y) (1 - (4 * x + y + 3 * w)))))
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ),
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ p : ℕ, p.Prime → (a₁ : ℤ) - a₂ ≠ (p : ℤ) + 1) →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - δ + ε) := by
  intro δ
  let ε₁ : ℝ := min (ε / 2) (δ / 4)
  have hε1_pos : 0 < ε₁ := lt_min (half_pos hε) (by positivity)
  have hε1_le_eps2 : ε₁ ≤ ε / 2 := min_le_left _ _
  have hε1_le_δ4 : ε₁ ≤ δ / 4 := min_le_right _ _
  have hy_pos : 0 < y := by
    have h1 : δ ≤ y / 2 - x - 3 * w :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hδ_pos, h1, hx, hw]
  let Rfn : ℕ → ℝ := fun N ↦ (N : ℝ) ^ y
  let Qfn : ℕ → ℝ := fun N ↦ (N : ℝ) ^ x
  let Tfn : ℕ → ℝ := fun N ↦ (N : ℝ) ^ w
  have hδ_le_θx : δ ≤ θ * x := min_le_left _ _
  have hδ_le_θw : δ ≤ θ * w := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_fc1 : δ ≤ y / 2 - x - 3 * w :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_fc2 : δ ≤ 1 / 2 - x - 3 * w - 4 * y :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le_maj3 : δ ≤ 1 - (4 * x + y + 3 * w) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hQ_ev : ∀ᶠ N in Filter.atTop, 1 ≤ Qfn N ∧ Qfn N ^ 2 ≤ (N : ℝ) ∧ Qfn N ≤ 1 * Rfn N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    refine ⟨Real.one_le_rpow hN1R hx.le, ?_, ?_⟩
    · calc Qfn N ^ 2 = (N : ℝ) ^ (x * ((2 : ℕ) : ℝ)) :=
          rpow_pow_nat (by linarith only [hN1R]) x 2
        _ ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num; linarith only [hxy, hy5])
        _ = (N : ℝ) := Real.rpow_one _
    · rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hN1R hxy
  have hR_ev : ∀ᶠ N in Filter.atTop, 2 ≤ Rfn N ∧ Rfn N ^ 5 ≤ (N : ℝ) := by
    have hR_ge2 : ∀ᶠ N in Filter.atTop, 2 ≤ Rfn N := by
      have hN0 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ y⁻¹ ≤ (N : ℝ) := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 : ℝ) ^ y⁻¹)
        rw [Filter.eventually_atTop]
        exact ⟨N₀, fun N hN ↦ hN₀.le.trans (Nat.cast_le.mpr hN)⟩
      filter_upwards [hN0] with N hN
      have h2y : ((2 : ℝ) ^ y⁻¹) ^ y = 2 := by
        rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hy_pos.ne', Real.rpow_one]
      calc (2 : ℝ) = ((2 : ℝ) ^ y⁻¹) ^ y := h2y.symm
        _ ≤ (N : ℝ) ^ y := Real.rpow_le_rpow (by positivity) hN hy_pos.le
    filter_upwards [Filter.eventually_ge_atTop 1, hR_ge2] with N hN1 hR2
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    refine ⟨hR2, ?_⟩
    calc Rfn N ^ 5 = (N : ℝ) ^ (y * ((5 : ℕ) : ℝ)) :=
        rpow_pow_nat (by linarith only [hN1R]) y 5
      _ ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num; linarith only [hy5])
      _ = (N : ℝ) := Real.rpow_one _
  have hT_ev : ∀ᶠ N in Filter.atTop, 1 ≤ Tfn N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    exact Real.one_le_rpow (by exact_mod_cast hN1) hw.le
  have hTR_ev : ∀ᶠ N in Filter.atTop, 1 < Tfn N ∨ Rfn N * Qfn N ^ 2 ≤ (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    left
    exact Real.one_lt_rpow (by exact_mod_cast hN2) hw
  have hfc_pt : ∀ (N : ℕ), 2 ≤ N →
      ((Rfn N ^ (-(1 / 2 : ℝ)) + Rfn N ^ 4 / Real.sqrt N) * Qfn N * Tfn N ^ 3) ≤
        2 * (N : ℝ) ^ (-δ) := by
    intro N hN2
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hR1 : Rfn N ^ (-(1 / 2 : ℝ)) * Qfn N * Tfn N ^ 3 =
        (N : ℝ) ^ (-(y / 2 - x - 3 * w)) := by
      dsimp only [Rfn, Qfn, Tfn]
      rw [← Real.rpow_mul hN_pos.le, rpow_pow_nat hN_pos.le w 3,
        ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; push_cast; ring
    have hR2 : (Rfn N ^ 4 / Real.sqrt N) * Qfn N * Tfn N ^ 3 =
        (N : ℝ) ^ (-(1 / 2 - x - 3 * w - 4 * y)) := by
      dsimp only [Rfn, Qfn, Tfn]
      rw [Real.sqrt_eq_rpow, rpow_pow_nat hN_pos.le y 4, rpow_pow_nat hN_pos.le w 3,
        ← Real.rpow_sub hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; push_cast; ring
    have hb1 : Rfn N ^ (-(1 / 2 : ℝ)) * Qfn N * Tfn N ^ 3 ≤ (N : ℝ) ^ (-δ) := by
      rw [hR1]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hδ_le_fc1])
    have hb2 : (Rfn N ^ 4 / Real.sqrt N) * Qfn N * Tfn N ^ 3 ≤ (N : ℝ) ^ (-δ) := by
      rw [hR2]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hδ_le_fc2])
    linarith only [hb1, hb2, show (Rfn N ^ (-(1 / 2 : ℝ)) + Rfn N ^ 4 / Real.sqrt N) *
        Qfn N * Tfn N ^ 3 = Rfn N ^ (-(1 / 2 : ℝ)) * Qfn N * Tfn N ^ 3 +
        (Rfn N ^ 4 / Real.sqrt N) * Qfn N * Tfn N ^ 3 by ring]
  let C_log10 : ℝ := (1 + ((10 : ℕ) + 1 : ℝ) / ε₁) ^ 10 * (2 : ℝ) ^ ε₁
  have hlog10_pt : ∀ (N : ℕ), 1 ≤ N →
      (1 + Real.log (2 * (N : ℝ))) ^ 10 ≤ C_log10 * (N : ℝ) ^ ε₁ := by
    intro N hN1
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hbd := one_add_log_pow_le_rpow 10 hε1_pos h2N
    rw [Real.mul_rpow (by norm_num) hN_nn] at hbd
    exact hbd.trans_eq (by dsimp only [C_log10]; ring)
  have hsmall_ev : ∀ (N : ℕ), 1 ≤ N →
      (N : ℝ) ^ ε₁ * (Qfn N ^ (-θ) + Tfn N ^ (-θ) + Rfn N * Qfn N ^ 4 * Tfn N ^ 3 / (N : ℝ)) ≤
        3 * (N : ℝ) ^ (ε₁ - δ) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hQ : Qfn N ^ (-θ) ≤ (N : ℝ) ^ (-δ) := by
      dsimp only [Qfn]
      rw [← Real.rpow_mul hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hδ_le_θx])
    have hT : Tfn N ^ (-θ) ≤ (N : ℝ) ^ (-δ) := by
      dsimp only [Tfn]
      rw [← Real.rpow_mul hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hδ_le_θw])
    have hR : Rfn N * Qfn N ^ 4 * Tfn N ^ 3 / (N : ℝ) ≤ (N : ℝ) ^ (-δ) := by
      have hid : Rfn N * Qfn N ^ 4 * Tfn N ^ 3 / (N : ℝ) =
          (N : ℝ) ^ (-(1 - (4 * x + y + 3 * w))) := by
        dsimp only [Rfn, Qfn, Tfn]
        rw [rpow_pow_nat hN_pos.le x 4, rpow_pow_nat hN_pos.le w 3,
          ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
          show (N : ℝ) ^ (y + x * ((4 : ℕ) : ℝ) + w * ((3 : ℕ) : ℝ)) / (N : ℝ) =
            (N : ℝ) ^ (y + x * ((4 : ℕ) : ℝ) + w * ((3 : ℕ) : ℝ)) / (N : ℝ) ^ (1 : ℝ) by
              rw [Real.rpow_one],
          ← Real.rpow_sub hN_pos]
        congr 1; push_cast; ring
      rw [hid]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hδ_le_maj3])
    have hpow : (N : ℝ) ^ ε₁ * (3 * (N : ℝ) ^ (-δ)) = 3 * (N : ℝ) ^ (ε₁ - δ) := by
      rw [mul_left_comm, ← Real.rpow_add hN_pos, sub_eq_add_neg]
    calc (N : ℝ) ^ ε₁ *
          (Qfn N ^ (-θ) + Tfn N ^ (-θ) + Rfn N * Qfn N ^ 4 * Tfn N ^ 3 / (N : ℝ))
        ≤ (N : ℝ) ^ ε₁ * (3 * (N : ℝ) ^ (-δ)) := by
            gcongr; linarith only [hQ, hT, hR]
      _ = 3 * (N : ℝ) ^ (ε₁ - δ) := hpow
  have hsmall_tend : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ ε₁ *
        (Qfn N ^ (-θ) + Tfn N ^ (-θ) + Rfn N * Qfn N ^ 4 * Tfn N ^ 3 / (N : ℝ)))
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop
      (by linarith only [hε1_le_δ4, hδ_pos] : ε₁ - δ < 0)).const_mul 3
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      exact hsmall_ev N hN1
  have hclose_tend : Filter.Tendsto
      (fun N : ℕ ↦ (Rfn N ^ (-(1 / 2 : ℝ)) + Rfn N ^ 4 / Real.sqrt N) *
        Qfn N * Tfn N ^ 3 * (1 + Real.log (2 * (N : ℝ))) ^ 10)
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop
      (by linarith only [hε1_le_δ4, hδ_pos] : ε₁ - δ < 0)).const_mul (2 * C_log10)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hlog : 0 ≤ 1 + Real.log (2 * (N : ℝ)) :=
        add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N)))
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hfc1 := hfc_pt N hN2
      have hl10 := hlog10_pt N (by omega)
      have hprod : 2 * (N : ℝ) ^ (-δ) * (C_log10 * (N : ℝ) ^ ε₁) =
          2 * C_log10 * (N : ℝ) ^ (ε₁ - δ) := by
        rw [show 2 * (N : ℝ) ^ (-δ) * (C_log10 * (N : ℝ) ^ ε₁) =
            2 * C_log10 * ((N : ℝ) ^ ε₁ * (N : ℝ) ^ (-δ)) by ring,
          ← Real.rpow_add hN_pos, sub_eq_add_neg]
      calc (Rfn N ^ (-(1 / 2 : ℝ)) + Rfn N ^ 4 / Real.sqrt N) *
            Qfn N * Tfn N ^ 3 * (1 + Real.log (2 * (N : ℝ))) ^ 10
          ≤ (2 * (N : ℝ) ^ (-δ)) * (C_log10 * (N : ℝ) ^ ε₁) := by
              have hlog : 0 ≤ 1 + Real.log (2 * (N : ℝ)) :=
                add_nonneg zero_le_one
                  (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N)))
              exact mul_le_mul hfc1 hl10 (pow_nonneg hlog 10) (by positivity)
        _ = 2 * C_log10 * (N : ℝ) ^ (ε₁ - δ) := hprod
  obtain ⟨η, c_F, hη0, hη4, hc_F, hF_ev⟩ :=
    re_fourierHat_proofF_ge_near_zero_of_grh hGRH hθ0 hθ1 hε1_pos zero_lt_one
      Rfn Qfn Tfn hQ_ev hR_ev hT_ev hTR_ev hsmall_tend hclose_tend
  obtain ⟨C_fc, hCfc, hfc_bd⟩ := norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le_of_grh
  obtain ⟨C_min, hCmin, hmin_bd⟩ := minorArc_proofG_fejerWeight_bound_of_scale (half_pos hε1_pos)
  obtain ⟨C_maj, hCmaj, hmaj_bd⟩ :=
    re_fourierHat_proofG_fejerWeight_ge_of_mem_majorArc hθ0 hθ1 hε1_pos zero_lt_one
  let C_log11 : ℝ := (1 + ((11 : ℕ) + 1 : ℝ) / (ε₁ / 2)) ^ 11 * (2 : ℝ) ^ (ε₁ / 2)
  have hClog11_pos : 0 < C_log11 := by positivity
  let C_err : ℝ := 2 * C_fc * C_log10 + C_min * C_log11 + 3 * C_maj
  have hCerr_pos : 0 < C_err := by positivity
  let c_0 : ℝ := 2 * η * (Real.cos (2 * Real.pi * η)) ^ 2 * c_F
  have hcos_pos : 0 < Real.cos (2 * Real.pi * η) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith only [mul_pos Real.two_pi_pos hη0, Real.pi_pos]
    · calc 2 * Real.pi * η < 2 * Real.pi * (1 / 4) :=
          mul_lt_mul_of_pos_left hη4 Real.two_pi_pos
        _ = Real.pi / 2 := by ring
  have hc0_pos : 0 < c_0 := by positivity
  rw [Filter.eventually_atTop] at hQ_ev hR_ev hT_ev hTR_ev hF_ev
  rcases hQ_ev with ⟨N_Q, hNQ⟩
  rcases hR_ev with ⟨N_R, hNR⟩
  rcases hT_ev with ⟨N_T, hNT⟩
  rcases hTR_ev with ⟨N_TR, hNTR⟩
  rcases hF_ev with ⟨N_F, hNF⟩
  let N₀ : ℕ := max 2 (max N_Q (max N_R (max N_T (max N_TR N_F))))
  refine ⟨max (N₀ : ℝ) (C_err / c_0), by positivity, fun N hN1 A hA hno ↦ ?_⟩
  by_cases hN_big : N₀ ≤ N
  · have hN2 : 2 ≤ N := (le_max_left _ _).trans hN_big
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hQN := hNQ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_big)
    have hRN := hNR N (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hN_big)
    have hTN := hNT N (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN_big)
    have hTRN := hNTR N (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hN_big)
    have hFN := hNF N (le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hN_big)
    have hQ_le_N : Qfn N ≤ (N : ℝ) :=
      ((le_mul_of_one_le_right (by linarith only [hQN.1]) hQN.1).trans_eq
        (sq (Qfn N)).symm).trans hQN.2.1
    have hR_le_N : Rfn N ≤ (N : ℝ) := by
      have hR1 : 1 ≤ Rfn N := by linarith only [hRN.1]
      exact ((le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hR1 : 1 ≤ Rfn N ^ 4)).trans_eq (by ring)).trans hRN.2
    have hRQ2T3 : Rfn N * Qfn N ^ 2 * Tfn N ^ 3 ≤ (N : ℝ) := by
      have hid : Rfn N * Qfn N ^ 2 * Tfn N ^ 3 = (N : ℝ) ^ (y + 2 * x + 3 * w) := by
        dsimp only [Rfn, Qfn, Tfn]
        rw [rpow_pow_nat hN_pos.le x 2, rpow_pow_nat hN_pos.le w 3,
          ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 1; push_cast; ring
      rw [hid]
      exact (Real.rpow_le_rpow_of_exponent_le hN1R (by
        linarith only [hsum1, hx])).trans_eq (Real.rpow_one _)
    have hRQT3_le_N : Rfn N * Qfn N * Tfn N ^ 3 ≤ (N : ℝ) := by
      have hle : Rfn N * Qfn N * Tfn N ^ 3 ≤ Rfn N * Qfn N ^ 2 * Tfn N ^ 3 := by
        have hQ12 : Qfn N ≤ Qfn N ^ 2 :=
          (le_mul_of_one_le_right (by linarith only [hQN.1]) hQN.1).trans_eq (sq _).symm
        gcongr
      exact hle.trans hRQ2T3
    have hre_all : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        -(C_err * (N : ℝ) ^ (1 - δ + ε₁)) ≤
          (CircleMethod.trigPoly (fun n ↦ (proofF N (Qfn N) (Tfn N) n : ℂ)) 0 N α).re := by
      intro α hα
      have hfc1 := hfc_bd hGRH N hN2 (Rfn N) (Qfn N) (Tfn N) hRN.1 hRN.2 hQN.1 hQ_le_N hTN α
      have hfc_pow : ‖CircleMethod.trigPoly (fun n ↦ (proofF N (Qfn N) (Tfn N) n : ℂ)) 0 N α -
            CircleMethod.trigPoly
              (fun n ↦ (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α‖ ≤
            2 * C_fc * C_log10 * (N : ℝ) ^ (1 - δ + ε₁) := by
        have h1 := hfc_pt N hN2
        have h2 := hlog10_pt N hN1
        have hprod : C_fc * (N : ℝ) * (2 * (N : ℝ) ^ (-δ)) * (C_log10 * (N : ℝ) ^ ε₁) =
            2 * C_fc * C_log10 * (N : ℝ) ^ (1 - δ + ε₁) := by
          have hexp : (N : ℝ) ^ (1 - δ + ε₁) = (N : ℝ) * (N : ℝ) ^ (-δ) * (N : ℝ) ^ ε₁ := by
            rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_add hN_pos, Real.rpow_one]
          rw [hexp]; ring
        refine hfc1.trans ?_
        calc C_fc * (N : ℝ) * (Rfn N ^ (-(1 / 2 : ℝ)) + Rfn N ^ 4 / Real.sqrt N) *
              Qfn N * Tfn N ^ 3 * (1 + Real.log (2 * (N : ℝ))) ^ 10
            = C_fc * (N : ℝ) * ((Rfn N ^ (-(1 / 2 : ℝ)) + Rfn N ^ 4 / Real.sqrt N) *
                Qfn N * Tfn N ^ 3) * (1 + Real.log (2 * (N : ℝ))) ^ 10 := by ring
          _ ≤ C_fc * (N : ℝ) * (2 * (N : ℝ) ^ (-δ)) * (C_log10 * (N : ℝ) ^ ε₁) := by
              have hlog : 0 ≤ 1 + Real.log (2 * (N : ℝ)) :=
                add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N)))
              have hfc_nn : 0 ≤ (Rfn N ^ (-(1 / 2 : ℝ)) + Rfn N ^ 4 / Real.sqrt N) *
                  Qfn N * Tfn N ^ 3 := by positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
                (pow_nonneg hlog 10) (by positivity)
          _ = 2 * C_fc * C_log10 * (N : ℝ) ^ (1 - δ + ε₁) := hprod
      have hgw_ge : -((C_min * C_log11 + 3 * C_maj) * (N : ℝ) ^ (1 - δ + ε₁)) ≤
          (CircleMethod.trigPoly
            (fun n ↦ (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α).re := by
        rw [← majorArc_union_minorArcs N (Qfn N)] at hα
        rcases hα with hmaj_mem | hmin_mem
        · have hmaj := hmaj_bd N hN1 (Rfn N) (Qfn N) (Tfn N) hQN.1 hQN.2.1
            (by linarith only [hRN.1]) hR_le_N hQN.2.2 hTN hTRN α hmaj_mem
          have hsmall1 := hsmall_ev N hN1
          have hid : (N : ℝ) ^ ε₁ *
              ((N : ℝ) * Qfn N ^ (-θ) + (N : ℝ) * Tfn N ^ (-θ) +
                Rfn N * Qfn N ^ 4 * Tfn N ^ 3) ≤ 3 * (N : ℝ) ^ (1 - δ + ε₁) := by
            have hmul : (N : ℝ) *
                ((N : ℝ) ^ ε₁ * (Qfn N ^ (-θ) + Tfn N ^ (-θ) +
                  Rfn N * Qfn N ^ 4 * Tfn N ^ 3 / (N : ℝ))) ≤
                (N : ℝ) * (3 * (N : ℝ) ^ (ε₁ - δ)) :=
              mul_le_mul_of_nonneg_left hsmall1 hN_pos.le
            have hid1 : (N : ℝ) *
                ((N : ℝ) ^ ε₁ * (Qfn N ^ (-θ) + Tfn N ^ (-θ) +
                  Rfn N * Qfn N ^ 4 * Tfn N ^ 3 / (N : ℝ))) =
                (N : ℝ) ^ ε₁ * ((N : ℝ) * Qfn N ^ (-θ) + (N : ℝ) * Tfn N ^ (-θ) +
                  Rfn N * Qfn N ^ 4 * Tfn N ^ 3) := by
              field_simp [hN_pos.ne']
            have hid2 : (N : ℝ) * (3 * (N : ℝ) ^ (ε₁ - δ)) = 3 * (N : ℝ) ^ (1 - δ + ε₁) := by
              rw [show (N : ℝ) * (3 * (N : ℝ) ^ (ε₁ - δ)) =
                  3 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (ε₁ - δ)) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add hN_pos]
              congr 2; ring
            linarith only [hmul, hid1, hid2]
          have hmaj' : -(3 * C_maj * (N : ℝ) ^ (1 - δ + ε₁)) ≤
              (CircleMethod.trigPoly
                (fun n ↦ (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ))
                0 N α).re := by
            have h1 := mul_le_mul_of_nonneg_left hid hCmaj.le
            linarith only [hmaj, h1]
          have hnn : 0 ≤ C_min * C_log11 * (N : ℝ) ^ (1 - δ + ε₁) := by positivity
          linarith only [hmaj', hnn]
        · have hmin := hmin_bd N (Rfn N) (Qfn N) (Tfn N) α hN2
            (by linarith only [hRN.1]) hQN.1 hTN hQ_le_N hRQ2T3 hmin_mem
          have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
          have hlog11 : (1 + Real.log (2 * (N : ℝ))) ^ 11 ≤ C_log11 * (N : ℝ) ^ (ε₁ / 2) := by
            have hbd := one_add_log_pow_le_rpow 11 (half_pos hε1_pos) h2N
            rw [Real.mul_rpow (by norm_num) hN_pos.le] at hbd
            exact hbd.trans_eq (by dsimp only [C_log11]; ring)
          have hmax_le : (max 1 (Rfn N * Qfn N * Tfn N ^ 3)) ^ (ε₁ / 2) ≤
              (N : ℝ) ^ (ε₁ / 2) :=
            Real.rpow_le_rpow (by positivity) (max_le hN1R hRQT3_le_N) (by positivity)
          have hNQ_le : (N : ℝ) / Qfn N ≤ (N : ℝ) ^ (1 - δ) := by
            have hid : (N : ℝ) / Qfn N = (N : ℝ) ^ (1 - x) := by
              dsimp only [Qfn]
              rw [show (N : ℝ) / (N : ℝ) ^ x = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ x by
                  rw [Real.rpow_one],
                ← Real.rpow_sub hN_pos]
            rw [hid]
            have hδx : δ ≤ x := hδ_le_θx.trans (mul_le_of_le_one_left hx.le hθ1.le)
            exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hδx])
          have hmin_norm : ‖CircleMethod.trigPoly (fun n ↦
              (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α‖ ≤
              C_min * C_log11 * (N : ℝ) ^ (1 - δ + ε₁) := by
            have hprod : C_min * (N : ℝ) ^ (ε₁ / 2) * (C_log11 * (N : ℝ) ^ (ε₁ / 2)) *
                (N : ℝ) ^ (1 - δ) = C_min * C_log11 * (N : ℝ) ^ (1 - δ + ε₁) := by
              rw [show C_min * (N : ℝ) ^ (ε₁ / 2) * (C_log11 * (N : ℝ) ^ (ε₁ / 2)) *
                  (N : ℝ) ^ (1 - δ) = C_min * C_log11 *
                  ((N : ℝ) ^ (1 - δ) * ((N : ℝ) ^ (ε₁ / 2) * (N : ℝ) ^ (ε₁ / 2))) by ring,
                ← Real.rpow_add hN_pos, add_halves, ← Real.rpow_add hN_pos]
            have hlog_nn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) :=
              add_nonneg zero_le_one (Real.log_nonneg h2N)
            refine hmin.trans ?_
            refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hmax_le hCmin.le) hlog11
              (pow_nonneg hlog_nn 11) (by positivity)) hNQ_le
              (div_nonneg hN_pos.le (by positivity)) (by positivity)).trans_eq hprod
          have hre_ge : -‖CircleMethod.trigPoly (fun n ↦
              (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α‖ ≤
              (CircleMethod.trigPoly (fun n ↦
                (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α).re := by
            have h := Complex.abs_re_le_norm (CircleMethod.trigPoly (fun n ↦
              (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α)
            linarith only [(abs_le.mp h).1]
          have hnn : 0 ≤ 3 * C_maj * (N : ℝ) ^ (1 - δ + ε₁) := by positivity
          linarith only [hmin_norm, hre_ge, hnn]
      have hre_diff :
          (CircleMethod.trigPoly
            (fun n ↦ (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α).re -
            ‖CircleMethod.trigPoly (fun n ↦ (proofF N (Qfn N) (Tfn N) n : ℂ)) 0 N α -
              CircleMethod.trigPoly
                (fun n ↦ (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α‖ ≤
          (CircleMethod.trigPoly (fun n ↦ (proofF N (Qfn N) (Tfn N) n : ℂ)) 0 N α).re := by
        have h := Complex.abs_re_le_norm
          (CircleMethod.trigPoly (fun n ↦ (proofF N (Qfn N) (Tfn N) n : ℂ)) 0 N α -
            CircleMethod.trigPoly
              (fun n ↦ (proofG N (Rfn N) (Qfn N) (Tfn N) n * fejerWeight N n : ℂ)) 0 N α)
        rw [Complex.sub_re] at h
        linarith only [(abs_le.mp h).1]
      dsimp only [C_err]
      linarith only [hre_diff, hfc_pow, hgw_ge]
    let SA : ℝ → ℂ := fun α ↦ CircleMethod.fourierSum (fun _ ↦ (1 : ℂ)) (A.image Nat.cast) α
    let fHat : ℝ → ℂ :=
      fun α ↦ CircleMethod.trigPoly (fun n ↦ (proofF N (Qfn N) (Tfn N) n : ℂ)) 0 N α
    let gInt : ℝ → ℂ := fun α ↦ ((‖SA α‖ ^ 2 : ℝ) : ℂ) * fHat α
    let δ_rad : ℝ := η / (N : ℝ)
    have hδ_pos' : 0 < δ_rad := div_pos hη0 hN_pos
    have hδ_lt_quarter : δ_rad < 1 / 4 := by
      dsimp only [δ_rad]
      rw [div_lt_iff₀ hN_pos]
      exact hη4.trans_le (le_mul_of_one_le_right (by norm_num) hN1R)
    have hg_cont : Continuous gInt := by
      have hSA : Continuous SA := CircleMethod.continuous_fourierSum _ _
      have hf : Continuous fHat := CircleMethod.continuous_trigPoly _ _ _
      exact Continuous.mul (Complex.continuous_ofReal.comp (hSA.norm.pow 2)) hf
    have hg_int : ∀ a b : ℝ, IntervalIntegrable gInt MeasureTheory.volume a b :=
      fun a b ↦ hg_cont.intervalIntegrable a b
    have hg_per : Function.Periodic gInt 1 := fun α ↦ by
      dsimp only [gInt, SA, fHat]
      rw [CircleMethod.fourierSum_periodic _ _ α, CircleMethod.trigPoly_periodic _ _ _ α]
    have hkey0 : ∫ α in (0 : ℝ)..1, gInt α = 0 :=
      intervalIntegral_norm_sq_indicator_mul_fourierHat_proofF_eq_zero A N (Qfn N) (Tfn N) hno
    have hsplit : ∫ α in (0 : ℝ)..1, gInt α =
        (∫ α in -δ_rad..δ_rad, gInt α) + ∫ α in δ_rad..(1 - δ_rad), gInt α := by
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 δ_rad) (hg_int δ_rad (1 - δ_rad))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 (1 - δ_rad)) (hg_int (1 - δ_rad) 1)
      have hshift : ∫ α in (1 - δ_rad)..1, gInt α = ∫ α in -δ_rad..0, gInt α := by
        have hcomp := intervalIntegral.integral_comp_add_right gInt 1 (a := -δ_rad) (b := 0)
        simp only [zero_add] at hcomp
        have hper_eq : ∫ α in -δ_rad..0, gInt (α + 1) = ∫ α in -δ_rad..0, gInt α :=
          intervalIntegral.integral_congr fun α _ ↦ hg_per α
        rw [← hper_eq, hcomp]
        congr 1; ring
      have hadj3 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int (-δ_rad) 0) (hg_int 0 δ_rad)
      rw [← hadj2, ← hadj1, hshift]
      calc (∫ α in (0 : ℝ)..δ_rad, gInt α) + (∫ α in δ_rad..(1 - δ_rad), gInt α) +
            ∫ α in -δ_rad..0, gInt α
          = ((∫ α in -δ_rad..0, gInt α) + ∫ α in (0 : ℝ)..δ_rad, gInt α) +
              ∫ α in δ_rad..(1 - δ_rad), gInt α := by ring
        _ = (∫ α in -δ_rad..δ_rad, gInt α) + ∫ α in δ_rad..(1 - δ_rad), gInt α := by
            rw [hadj3]
    let I₀ : ℂ := ∫ α in -δ_rad..δ_rad, gInt α
    let I₁ : ℂ := ∫ α in δ_rad..(1 - δ_rad), gInt α
    have hI_sum : I₀.re + I₁.re = 0 := by
      have h0 : I₀ + I₁ = 0 := hsplit.symm.trans hkey0
      have hre := congrArg Complex.re h0
      simpa using hre
    have hI0_re_eq : I₀.re = ∫ α in -δ_rad..δ_rad, (gInt α).re := by
      simpa only [I₀, Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm (hg_int (-δ_rad) δ_rad)).symm
    have hI1_re_eq : I₁.re = ∫ α in δ_rad..(1 - δ_rad), (gInt α).re := by
      simpa only [I₁, Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm (hg_int δ_rad (1 - δ_rad))).symm
    have hg_re : ∀ α : ℝ, (gInt α).re = ‖SA α‖ ^ 2 * (fHat α).re := fun α ↦ by
      dsimp only [gInt]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hI0_lo : c_0 * (A.card : ℝ) ^ 2 ≤ I₀.re := by
      have hconst : ∫ _α in -δ_rad..δ_rad,
          ((A.card : ℝ) * Real.cos (2 * Real.pi * η)) ^ 2 * (c_F * (N : ℝ)) =
          c_0 * (A.card : ℝ) ^ 2 := by
        rw [intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul]
        dsimp only [c_0, δ_rad]
        field_simp [hN_pos.ne']
        ring
      have hmono : ∫ _α in -δ_rad..δ_rad,
            ((A.card : ℝ) * Real.cos (2 * Real.pi * η)) ^ 2 * (c_F * (N : ℝ)) ≤
          ∫ α in -δ_rad..δ_rad, (gInt α).re := by
        refine intervalIntegral.integral_mono_on (by linarith only [hδ_pos'])
          intervalIntegrable_const
          (Continuous.intervalIntegrable (Complex.continuous_re.comp hg_cont) _ _)
          fun α hα ↦ ?_
        have habs : |α| ≤ η / (N : ℝ) := abs_le.mpr hα
        have hF := hFN α habs
        have hSA_re := re_fourierSum_indicator_ge_of_abs_le hA hη4 habs
        have hSA_sq : ((A.card : ℝ) * Real.cos (2 * Real.pi * η)) ^ 2 ≤ ‖SA α‖ ^ 2 := by
          have hnn : 0 ≤ (A.card : ℝ) * Real.cos (2 * Real.pi * η) :=
            mul_nonneg (Nat.cast_nonneg _) hcos_pos.le
          exact (pow_le_pow_left₀ hnn hSA_re 2).trans (norm_sq_ge_re_sq (SA α))
        rw [hg_re]
        exact mul_le_mul hSA_sq hF (by positivity) (sq_nonneg _)
      rw [hI0_re_eq]
      exact hconst.symm.trans_le hmono
    let E_N : ℝ := C_err * (N : ℝ) ^ (1 - δ + ε₁)
    have hEN_nn : 0 ≤ E_N := by dsimp only [E_N]; positivity
    have hI1_lo : -(E_N * (A.card : ℝ)) ≤ I₁.re := by
      let hneg : ℝ → ℝ := fun α ↦ (-E_N) * ‖SA α‖ ^ 2
      have hh_cont : Continuous hneg :=
        continuous_const.mul ((CircleMethod.continuous_fourierSum _ _).norm.pow 2)
      have hh_int : ∀ a b : ℝ, IntervalIntegrable hneg MeasureTheory.volume a b :=
        fun a b ↦ hh_cont.intervalIntegrable a b
      have hmono : ∫ α in δ_rad..(1 - δ_rad), hneg α ≤
          ∫ α in δ_rad..(1 - δ_rad), (gInt α).re := by
        refine intervalIntegral.integral_mono_on (by linarith only [hδ_lt_quarter])
          (hh_int _ _)
          (Continuous.intervalIntegrable (Complex.continuous_re.comp hg_cont) _ _)
          fun α hα ↦ ?_
        have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith only [hα.1, hδ_pos'], by linarith only [hα.2, hδ_pos']⟩
        have hre := hre_all α hα_Icc
        rw [hg_re]
        dsimp only [hneg, E_N]
        rw [mul_comm (- _) _]
        exact mul_le_mul_of_nonneg_left hre (sq_nonneg _)
      have hsub_ext : ∫ α in (0 : ℝ)..1, hneg α ≤ ∫ α in δ_rad..(1 - δ_rad), hneg α := by
        have hadj1 := intervalIntegral.integral_add_adjacent_intervals
          (hh_int 0 δ_rad) (hh_int δ_rad (1 - δ_rad))
        have hadj2 := intervalIntegral.integral_add_adjacent_intervals
          (hh_int 0 (1 - δ_rad)) (hh_int (1 - δ_rad) 1)
        have hnonpos1 : ∫ α in (0 : ℝ)..δ_rad, hneg α ≤ 0 :=
          (intervalIntegral.integral_mono_on hδ_pos'.le (hh_int 0 δ_rad)
            intervalIntegrable_const fun α _ ↦
              mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hEN_nn) (sq_nonneg _)).trans_eq
            intervalIntegral.integral_zero
        have hnonpos2 : ∫ α in (1 - δ_rad)..1, hneg α ≤ 0 :=
          (intervalIntegral.integral_mono_on (by linarith only [hδ_pos'])
            (hh_int (1 - δ_rad) 1) intervalIntegrable_const fun α _ ↦
              mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hEN_nn) (sq_nonneg _)).trans_eq
            intervalIntegral.integral_zero
        rw [← hadj2, ← hadj1]
        linarith only [hnonpos1, hnonpos2]
      have hplanch : ∫ α in (0 : ℝ)..1, hneg α = -(E_N * (A.card : ℝ)) := by
        dsimp only [hneg]
        rw [intervalIntegral.integral_const_mul,
          CircleMethod.integral_norm_fourierSum_sq (fun _ ↦ (1 : ℂ)) (A.image Nat.cast)]
        simp [Finset.card_image_of_injective A Nat.cast_injective]
      rw [hI1_re_eq]
      linarith only [hmono, hsub_ext, hplanch]
    have hcard_sq : c_0 * (A.card : ℝ) ^ 2 ≤ E_N * (A.card : ℝ) := by
      linarith only [hI_sum, hI0_lo, hI1_lo]
    by_cases hA0 : A.card = 0
    · simp only [hA0, Nat.cast_zero]
      positivity
    · have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
      have hcard_le : (A.card : ℝ) ≤ (C_err / c_0) * (N : ℝ) ^ (1 - δ + ε₁) := by
        have hdiv : c_0 * (A.card : ℝ) ≤ E_N := by
          have hle_mul : (c_0 * (A.card : ℝ)) * (A.card : ℝ) ≤ E_N * (A.card : ℝ) :=
            (by ring : (c_0 * (A.card : ℝ)) * (A.card : ℝ) = c_0 * (A.card : ℝ) ^ 2) ▸ hcard_sq
          exact le_of_mul_le_mul_right hle_mul hA_pos
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0_pos]
        dsimp only [E_N] at hdiv
        linarith only [hdiv]
      have hN_pow : (N : ℝ) ^ (1 - δ + ε₁) ≤ (N : ℝ) ^ (1 - δ + ε) :=
        Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hε1_le_eps2, hε])
      have hC_le : C_err / c_0 ≤ max (N₀ : ℝ) (C_err / c_0) := le_max_right _ _
      calc (A.card : ℝ) ≤ (C_err / c_0) * (N : ℝ) ^ (1 - δ + ε₁) := hcard_le
        _ ≤ max (N₀ : ℝ) (C_err / c_0) * (N : ℝ) ^ (1 - δ + ε) :=
            mul_le_mul hC_le hN_pow (Real.rpow_nonneg hN_pos.le _) (by positivity)
  · have hN_lt : N < N₀ := lt_of_not_ge hN_big
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hcard_le_N : (A.card : ℝ) ≤ (N : ℝ) := by
      have hsub : A ⊆ Finset.Icc 1 N := fun a ha ↦ Finset.mem_Icc.mpr (hA a ha)
      have hcard : A.card ≤ N := (Finset.card_le_card hsub).trans_eq (by simp)
      exact_mod_cast hcard
    have hcard_le_N0 : (A.card : ℝ) ≤ (N₀ : ℝ) :=
      hcard_le_N.trans (Nat.cast_le.mpr hN_lt.le)
    have hpow_ge1 : 1 ≤ (N : ℝ) ^ (1 - δ + ε) := by
      refine Real.one_le_rpow hN1R ?_
      have hle : δ ≤ 1 - (4 * x + y + 3 * w) := hδ_le_maj3
      linarith only [hle, hx, hy_pos, hw, hε]
    calc (A.card : ℝ) ≤ (N₀ : ℝ) := hcard_le_N0
      _ ≤ max (N₀ : ℝ) (C_err / c_0) := le_max_left _ _
      _ ≤ max (N₀ : ℝ) (C_err / c_0) * (N : ℝ) ^ (1 - δ + ε) :=
          le_mul_of_one_le_right (by positivity) hpow_ge1

/-! ### Theorem 1.1 and joint non-vacuity -/

/-- Main conditional bound on shifted-prime-free sets (`\label{shifted primes}`,
`\ref{sec1}`, lines 121–123 and 315–317, standard Lean axioms assuming
`GeneralizedRiemannHypothesis`): for every $\varepsilon > 0$ there exists $C > 0$ such
that for every $N \ge 1$ and $A \subseteq \{1, \dots, N\}$ with
$(A - A) \cap \{p + 1 : p \text{ prime}\} = \emptyset$,
$|A| \le C N^{89/90 + \varepsilon}$. -/
theorem shifted_primes_sarkozy_bound_of_grh (hGRH : GeneralizedRiemannHypothesis) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ),
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ p : ℕ, p.Prime → (a₁ : ℤ) - a₂ ≠ (p : ℤ) + 1) →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ ((89 / 90 : ℝ) + ε) := by
  let ε₀ : ℝ := min ε (1 / 90 : ℝ)
  have hε0 : 0 < ε₀ := lt_min hε (by norm_num)
  let θ : ℝ := 1 - 45 * ε₀
  have hθ0 : 0 < θ := by
    dsimp only [θ, ε₀]
    linarith only [min_le_right ε (1 / 90 : ℝ)]
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    linarith only [hε0]
  have hδ_eq : min (θ * (1 / 90 : ℝ)) (min (θ * (1 / 90 : ℝ)) (min ((1 / 9 : ℝ) / 2 - (1 / 90) -
      3 * (1 / 90)) (min (1 / 2 - (1 / 90) - 3 * (1 / 90) - 4 * (1 / 9))
        (1 - (4 * (1 / 90) + (1 / 9) + 3 * (1 / 90)))))) = θ / 90 := by
    have h1 : θ * (1 / 90 : ℝ) = θ / 90 := by ring
    have h2 : (1 / 9 : ℝ) / 2 - 1 / 90 - 3 * (1 / 90) = 1 / 90 := by norm_num
    have h3 : (1 / 2 : ℝ) - 1 / 90 - 3 * (1 / 90) - 4 * (1 / 9) = 1 / 90 := by norm_num
    have h4 : (1 : ℝ) - (4 * (1 / 90) + 1 / 9 + 3 * (1 / 90)) = 73 / 90 := by norm_num
    have hle1 : θ / 90 ≤ 1 / 90 := by linarith only [hθ1]
    have hmin1 : min (1 / 90 : ℝ) (73 / 90) = 1 / 90 := min_eq_left (by norm_num)
    rw [h1, h2, h3, h4, hmin1, min_self, min_eq_left hle1, min_self]
  have hδ_pos : 0 < min (θ * (1 / 90 : ℝ)) (min (θ * (1 / 90 : ℝ))
      (min ((1 / 9 : ℝ) / 2 - (1 / 90) - 3 * (1 / 90))
        (min (1 / 2 - (1 / 90) - 3 * (1 / 90) - 4 * (1 / 9))
          (1 - (4 * (1 / 90) + (1 / 9) + 3 * (1 / 90)))))) := by
    rw [hδ_eq]; positivity
  obtain ⟨C, hC, hbd⟩ := sarkozy_shifted_primes_of_exponents_of_grh hGRH
    (by norm_num : (0 : ℝ) < 1 / 90) (by norm_num : (0 : ℝ) < 1 / 90)
    (by norm_num : (1 / 90 : ℝ) ≤ 1 / 9) (by norm_num : (1 / 9 : ℝ) ≤ 1 / 5)
    (by norm_num : 4 * (1 / 90 : ℝ) + 1 / 9 + 3 * (1 / 90) < 1)
    hθ0 hθ1 (half_pos hε0) hδ_pos
  refine ⟨C, hC, fun N hN A hA hno ↦ ?_⟩
  have h1 := hbd N hN A hA hno
  rw [hδ_eq] at h1
  have hexp_eq : 1 - θ / 90 + ε₀ / 2 = (89 / 90 : ℝ) + ε₀ := by
    dsimp only [θ]; ring
  rw [hexp_eq] at h1
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow_le : (N : ℝ) ^ ((89 / 90 : ℝ) + ε₀) ≤ (N : ℝ) ^ ((89 / 90 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1R (by linarith [min_le_left ε (1 / 90 : ℝ)])
  exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hC.le)

/-- Joint non-vacuity witness for the optimal scales $R = N^{1/9}$, $Q = T = N^{1/90}$ at
$N = 512$ together with the non-singleton shifted-prime-free set $A = \{1, 3\} \subseteq [1, N]$. -/
theorem mainTheorem_scales_and_witness_jointly_satisfiable :
    let N : ℕ := 512
    let R : ℝ := (N : ℝ) ^ (1 / 9 : ℝ)
    let Q : ℝ := (N : ℝ) ^ (1 / 90 : ℝ)
    let T : ℝ := (N : ℝ) ^ (1 / 90 : ℝ)
    let A : Finset ℕ := {1, 3}
    2 ≤ R ∧ R ^ 5 ≤ (N : ℝ) ∧ 1 ≤ Q ∧ Q ^ 2 ≤ (N : ℝ) ∧ Q ≤ R ∧ 1 < T ∧
      R * Q ^ 2 * T ^ 3 ≤ (N : ℝ) ∧ R * Q ^ 4 * T ^ 3 ≤ (N : ℝ) ∧
      A.card = 2 ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ p : ℕ, p.Prime → (a₁ : ℤ) - a₂ ≠ (p : ℤ) + 1) := by
  intro N R Q T A
  have hN_pos : (0 : ℝ) < N := by norm_num [N]
  have hN1 : (1 : ℝ) ≤ N := by norm_num [N]
  have hR2 : 2 ≤ R := by
    have h29 : (2 : ℝ) ^ (9 : ℝ) = (512 : ℝ) := by norm_num
    have h1 : (2 : ℝ) = (512 : ℝ) ^ (1 / 9 : ℝ) := by
      rw [← h29, ← Real.rpow_mul (by norm_num),
        show (9 : ℝ) * (1 / 9 : ℝ) = 1 by norm_num, Real.rpow_one]
    dsimp only [R, N]
    rw [show ((512 : ℕ) : ℝ) = (512 : ℝ) by norm_num, ← h1]
  have hR5 : R ^ 5 ≤ (N : ℝ) := by
    dsimp only [R]
    rw [rpow_pow_nat hN_pos.le (1 / 9 : ℝ) 5]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hN1 (by norm_num)
  have hQ2 : Q ^ 2 ≤ (N : ℝ) := by
    dsimp only [Q]
    rw [rpow_pow_nat hN_pos.le (1 / 90 : ℝ) 2]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hQR : Q ≤ R := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hT1 : 1 < T := Real.one_lt_rpow (by norm_num [N]) (by norm_num)
  have hRQ2T3 : R * Q ^ 2 * T ^ 3 ≤ (N : ℝ) := by
    dsimp only [R, Q, T]
    rw [rpow_pow_nat hN_pos.le (1 / 90 : ℝ) 2, rpow_pow_nat hN_pos.le (1 / 90 : ℝ) 3,
      ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hRQ4T3 : R * Q ^ 4 * T ^ 3 ≤ (N : ℝ) := by
    dsimp only [R, Q, T]
    rw [rpow_pow_nat hN_pos.le (1 / 90 : ℝ) 4, rpow_pow_nat hN_pos.le (1 / 90 : ℝ) 3,
      ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
  refine ⟨hR2, hR5, hQ1, hQ2, hQR, hT1, hRQ2T3, hRQ4T3, by decide, ?_, ?_⟩
  · intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  · intro a₁ ha₁ a₂ ha₂ p hp hdiff
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> omega

end Papers.arxiv_2609_14471

end
