module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.ResurgenceBell
import Mathlib.Tactic

/-!
# Large-`q` Frequency Expansion and Stepwise Implicit-Polynomial Taylor Continuation

Formalization of Sections 6.1, 6.3, and Appendix F (lines 2750–2751) of `arXiv:2606.12529v2`
under standard Lean axioms:

1. **Section 6.1 (Large-`q` `ω` inversion)**: formal series `largeQSSeries` for
   `s = √(1 - ℏ E^{4/3})`, `largeQOmegaOverQSeries` for `ω(N, q) / q = 1 + ∑ ω_ℓ q^{-4ℓ/3}`,
   and exact leading consistency `ω_1 = -ℰ_0^{4/3} / 2 = wkbLeadingOmega1 N`.
2. **Sections 6.3 & Appendix F (Implicit-polynomial Taylor recursion and stepwise seed)**:
   evaluation `evalBivarPolyPowerSeries` of `F ∈ ℂ[q][ω]` at `(C q_* + X, ω)`, linear step
   extraction `evalBivarPolyPowerSeries_linear_step`, unique formal Taylor solution
   `implicitPolyTaylorSeries` at any simple root `(q_*, ω₀)`, and the stepwise analytic
   continuation seed `evalTaylorSeed` at `q_* - ε` matching
   `∑_{ℓ=0}^M ω_ℓ(N, q_*) (-ε)^ℓ / ℓ!`.

## Source correspondence

- `article.tex` (`arXiv:2606.12529v2`): `\label{s1}`, lines 1468–1469,
  1508–1511, and 2750–2751.
-/

namespace Papers.arxiv_2606_12529

open Complex Polynomial Finset

public section

/-! ### Section 6.1: Large-`q` inversion `s = √(1 - ℏ E^{4/3})` into `ω / q` -/

/-- Formal large-`q` series for `s = √(1 - ℏ E^{4/3})` in `ℏ = X`, computed via
`PowerSeries.binomialSeries ℂ (1 / 2)` and `PowerSeries.subst`. -/
noncomputable def largeQSSeries (E : PowerSeries ℂ) : PowerSeries ℂ :=
  (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ)).subst (-(PowerSeries.X * seriesPow (4 / 3 : ℂ) E))

theorem largeQSSeries_def :
    largeQSSeries = fun E ↦
      (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ)).subst
        (-(PowerSeries.X * seriesPow (4 / 3 : ℂ) E)) := by
  rfl

theorem largeQSSeries_apply (E : PowerSeries ℂ) :
    largeQSSeries E =
      (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ)).subst
        (-(PowerSeries.X * seriesPow (4 / 3 : ℂ) E)) := by
  rfl

@[simp]
theorem constantCoeff_largeQSSeries (E : PowerSeries ℂ) :
    PowerSeries.constantCoeff (largeQSSeries E) = 1 := by
  rw [largeQSSeries_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_subst_zero_of_constantCoeff_zero (by simp),
    PowerSeries.binomialSeries_constantCoeff]

/-- Formal algebraic identity `s^2 = 1 - ℏ E^{4/3}` for `largeQSSeries E`. -/
theorem largeQSSeries_sq (E : PowerSeries ℂ) :
    largeQSSeries E ^ 2 = 1 - PowerSeries.X * seriesPow (4 / 3 : ℂ) E := by
  have hsub : PowerSeries.HasSubst (-(PowerSeries.X * seriesPow (4 / 3 : ℂ) E)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hbin : (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ)) ^ 2 = 1 + PowerSeries.X := by
    have hhalf : (1 / 2 : ℂ) + (1 / 2 : ℂ) = ((1 : ℕ) : ℂ) := by norm_num
    rw [sq, ← PowerSeries.binomialSeries_add, hhalf, PowerSeries.binomialSeries_nat, pow_one]
  rw [largeQSSeries_apply, ← PowerSeries.subst_pow hsub, hbin,
    ← PowerSeries.coe_substAlgHom hsub, map_add, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsub]
  ring

/-- First-order coefficient `[ℏ^1] s = -1 / 2` when `constantCoeff E = 1`. -/
theorem coeff_one_largeQSSeries {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    PowerSeries.coeff 1 (largeQSSeries E) = -1 / 2 := by
  rw [largeQSSeries_apply, faa_di_bruno_coeff_subst (by simp) le_rfl]
  simp [Finset.Icc_self, PowerSeries.binomialSeries_coeff, hE]
  ring

/-- Formal large-`q` series for `ω(N, q) / q = 1 + ∑_{ℓ≥1} ω_ℓ q^{-4ℓ/3}` obtained from
`s(ℏ)` by rescaling `ℏ = ℰ^{4/3} q^{-4/3}` (`\label{large q expansion of omega}`, line 1294). -/
noncomputable def largeQOmegaOverQSeries (eps : ℂ) (E : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale (eps ^ (4 / 3 : ℂ)) (largeQSSeries E)

theorem largeQOmegaOverQSeries_def :
    largeQOmegaOverQSeries = fun eps E ↦
      PowerSeries.rescale (eps ^ (4 / 3 : ℂ)) (largeQSSeries E) := by
  rfl

theorem largeQOmegaOverQSeries_apply (eps : ℂ) (E : PowerSeries ℂ) :
    largeQOmegaOverQSeries eps E = PowerSeries.rescale (eps ^ (4 / 3 : ℂ)) (largeQSSeries E) := by
  rfl

@[simp]
theorem constantCoeff_largeQOmegaOverQSeries (eps : ℂ) (E : PowerSeries ℂ) :
    PowerSeries.constantCoeff (largeQOmegaOverQSeries eps E) = 1 := by
  rw [largeQOmegaOverQSeries_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_largeQSSeries]

/-- Leading large-`q` coefficient `ω_1 = -ℰ^{4/3} / 2` (`\label{s1}`, line 1294). -/
theorem coeff_one_largeQOmegaOverQSeries (eps : ℂ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    PowerSeries.coeff 1 (largeQOmegaOverQSeries eps E) = -(eps ^ (4 / 3 : ℂ)) / 2 := by
  rw [largeQOmegaOverQSeries_apply, PowerSeries.coeff_rescale, pow_one,
    coeff_one_largeQSSeries hE]
  ring

/-- Consistency between the large-`q` inversion series and Section 4.4's `wkbLeadingOmega1 N`:
when `ℰ_0 = 2 π i (N + 1/2) / wkbNu`, `ω_1 = -ℰ_0^{4/3} / 2 = wkbLeadingOmega1 N`. -/
theorem coeff_one_largeQOmegaOverQSeries_eq_wkbLeadingOmega1 (N : ℕ) {E : PowerSeries ℂ}
    (hE : PowerSeries.constantCoeff E = 1) :
    PowerSeries.coeff 1
        (largeQOmegaOverQSeries (2 * Real.pi * Complex.I * ((N : ℂ) + 1 / 2) / wkbNu) E) =
      wkbLeadingOmega1 N := by
  rw [coeff_one_largeQOmegaOverQSeries _ hE, neg_half_cpow_leading_quantization N]

/-! ### Section 6.3 & Appendix F: Implicit polynomial Taylor recursion and stepwise seed -/

/-- Ring homomorphism substituting `q = C q_* + X` into `Polynomial ℂ` inside `PowerSeries ℂ`. -/
noncomputable def bivarPolyShift (qStar : ℂ) : Polynomial ℂ →+* PowerSeries ℂ :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C qStar + PowerSeries.X)

theorem bivarPolyShift_def :
    bivarPolyShift = fun qStar ↦
      Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C qStar + PowerSeries.X) := by
  rfl

@[simp]
theorem constantCoeff_bivarPolyShift (qStar : ℂ) (p : Polynomial ℂ) :
    PowerSeries.constantCoeff (bivarPolyShift qStar p) = p.eval qStar := by
  rw [bivarPolyShift_def]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
  | monomial n a => simp [PowerSeries.constantCoeff_C, Polynomial.eval_monomial]

/-- Evaluation `F(C q_* + X, ω)` in `PowerSeries ℂ` of a bivariate polynomial
`F : Polynomial (Polynomial ℂ)`. -/
noncomputable def evalBivarPolyPowerSeries (F : Polynomial (Polynomial ℂ)) (qStar : ℂ)
    (ω : PowerSeries ℂ) : PowerSeries ℂ :=
  Polynomial.eval₂ (bivarPolyShift qStar) ω F

theorem evalBivarPolyPowerSeries_def :
    evalBivarPolyPowerSeries = fun F qStar ω ↦ Polynomial.eval₂ (bivarPolyShift qStar) ω F := by
  rfl

theorem evalBivarPolyPowerSeries_apply (F : Polynomial (Polynomial ℂ)) (qStar : ℂ)
    (ω : PowerSeries ℂ) :
    evalBivarPolyPowerSeries F qStar ω = Polynomial.eval₂ (bivarPolyShift qStar) ω F := by
  rfl

@[simp]
theorem constantCoeff_evalBivarPolyPowerSeries (F : Polynomial (Polynomial ℂ)) (qStar : ℂ)
    (ω : PowerSeries ℂ) :
    PowerSeries.constantCoeff (evalBivarPolyPowerSeries F qStar ω) =
      Polynomial.eval₂ (Polynomial.evalRingHom qStar) (PowerSeries.constantCoeff ω) F := by
  rw [evalBivarPolyPowerSeries_apply]
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ => simp only [Polynomial.eval₂_add, map_add, h₁, h₂]
  | monomial n p =>
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, constantCoeff_bivarPolyShift,
      Polynomial.coe_evalRingHom]

private lemma X_pow_succ_dvd_eval_add (G : Polynomial (PowerSeries ℂ)) (a b : PowerSeries ℂ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hb : PowerSeries.X ^ ℓ ∣ b) :
    PowerSeries.X ^ (ℓ + 1) ∣ G.eval (a + b) - (G.eval a + G.derivative.eval a * b) := by
  have hb2 : PowerSeries.X ^ (ℓ + 1) ∣ b ^ 2 := by
    have hpow : PowerSeries.X ^ (2 * ℓ) ∣ b ^ 2 := by
      simpa [← pow_mul, mul_comm 2 ℓ] using pow_dvd_pow_of_dvd hb 2
    exact dvd_trans (pow_dvd_pow PowerSeries.X (by omega)) hpow
  induction G using Polynomial.induction_on' with
  | add G₁ G₂ h₁ h₂ =>
    have hsub : (G₁ + G₂).eval (a + b) - ((G₁ + G₂).eval a + (G₁ + G₂).derivative.eval a * b) =
        (G₁.eval (a + b) - (G₁.eval a + G₁.derivative.eval a * b)) +
          (G₂.eval (a + b) - (G₂.eval a + G₂.derivative.eval a * b)) := by
      simp only [Polynomial.eval_add, Polynomial.derivative_add]; ring
    rw [hsub]
    exact dvd_add h₁ h₂
  | monomial n c =>
    clear hℓ
    induction n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.eval_C, Polynomial.derivative_C,
        Polynomial.eval_zero, zero_mul, add_zero, sub_self, dvd_zero]
    | succ m ih =>
      have hm : Polynomial.monomial (m + 1) c = Polynomial.monomial m c * Polynomial.X := by
        rw [Polynomial.monomial_mul_X]
      rw [hm]
      have hderiv : (Polynomial.monomial m c * Polynomial.X).derivative =
          (Polynomial.monomial m c).derivative * Polynomial.X + Polynomial.monomial m c := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      have hsplit : (Polynomial.monomial m c * Polynomial.X).eval (a + b) -
          ((Polynomial.monomial m c * Polynomial.X).eval a +
            (Polynomial.monomial m c * Polynomial.X).derivative.eval a * b) =
          ((Polynomial.monomial m c).eval (a + b) -
            ((Polynomial.monomial m c).eval a + (Polynomial.monomial m c).derivative.eval a * b)) *
            (a + b) +
            (Polynomial.monomial m c).derivative.eval a * b ^ 2 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_X, hderiv, Polynomial.eval_add]
        ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hb2 _)

/-- Exact linear dependence of `[X^ℓ] F(C q_* + X, ω)` on `coeff ℓ ω` for `ℓ ≥ 1`, with leading
coefficient `(∂_ω F)(q_*, constantCoeff ω)` and remainder depending solely on `coeff j ω` for
`j < ℓ` (Section 6.3, lines 1468–1469; Appendix F, lines 2750–2751). -/
theorem evalBivarPolyPowerSeries_linear_step (F : Polynomial (Polynomial ℂ)) (qStar : ℂ)
    {ω : PowerSeries ℂ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    PowerSeries.coeff ℓ (evalBivarPolyPowerSeries F qStar ω) =
      Polynomial.eval₂ (Polynomial.evalRingHom qStar) (PowerSeries.constantCoeff ω)
          (Polynomial.derivative F) *
        PowerSeries.coeff ℓ ω +
      PowerSeries.coeff ℓ
        (evalBivarPolyPowerSeries F qStar
          ((PowerSeries.trunc ℓ ω : Polynomial ℂ) : PowerSeries ℂ)) := by
  let a : PowerSeries ℂ := (PowerSeries.trunc ℓ ω : Polynomial ℂ)
  let b : PowerSeries ℂ := ω - a
  have hω : ω = a + b := by simp [b]
  have hb_dvd : PowerSeries.X ^ ℓ ∣ b := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left_iff.mpr fun h ↦ absurd hm h, sub_self]
  obtain ⟨s, hs⟩ := hb_dvd
  have hcoeff_s : PowerSeries.constantCoeff s = PowerSeries.coeff ℓ ω := by
    have hcoeff_b : PowerSeries.coeff ℓ b = PowerSeries.coeff ℓ ω := by
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl ℓ), sub_zero]
    rw [← hcoeff_b, hs,
      show PowerSeries.coeff ℓ (PowerSeries.X ^ ℓ * s) =
          PowerSeries.coeff (0 + ℓ) (PowerSeries.X ^ ℓ * s) from by rw [zero_add],
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  let G : Polynomial (PowerSeries ℂ) := F.map (bivarPolyShift qStar)
  have hG_eval : ∀ w : PowerSeries ℂ, evalBivarPolyPowerSeries F qStar w = G.eval w := fun w ↦ by
    rw [evalBivarPolyPowerSeries_apply, Polynomial.eval_map]
  have hG_deriv : G.derivative = (Polynomial.derivative F).map (bivarPolyShift qStar) := by
    simp [G, Polynomial.derivative_map]
  have ha0 : PowerSeries.constantCoeff a = PowerSeries.constantCoeff ω := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd hℓ (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hlin : PowerSeries.coeff ℓ (G.eval (a + b)) =
      PowerSeries.coeff ℓ (G.eval a) +
        PowerSeries.constantCoeff (G.derivative.eval a) * PowerSeries.coeff ℓ ω := by
    have hdvd := X_pow_succ_dvd_eval_add G a b hℓ ⟨s, hs⟩
    obtain ⟨q, hq⟩ := hdvd
    have hcoeff0 : PowerSeries.coeff ℓ (G.eval (a + b) - (G.eval a + G.derivative.eval a * b)) =
        0 := by
      rw [hq, PowerSeries.coeff_X_pow_mul']
      simp
    rw [map_sub, map_add, sub_eq_zero] at hcoeff0
    rw [hcoeff0, hs, show G.derivative.eval a * (PowerSeries.X ^ ℓ * s) =
        PowerSeries.X ^ ℓ * (G.derivative.eval a * s) by ring]
    conv_lhs =>
      arg 2
      rw [show PowerSeries.coeff ℓ (PowerSeries.X ^ ℓ * (G.derivative.eval a * s)) =
            PowerSeries.coeff (0 + ℓ) (PowerSeries.X ^ ℓ * (G.derivative.eval a * s)) from by
          rw [zero_add],
        PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        hcoeff_s]
  have hconst_deriv : PowerSeries.constantCoeff (G.derivative.eval a) =
      Polynomial.eval₂ (Polynomial.evalRingHom qStar) (PowerSeries.constantCoeff ω)
        (Polynomial.derivative F) := by
    rw [hG_deriv, ← Polynomial.eval₂_eq_eval_map, ← evalBivarPolyPowerSeries_apply,
      constantCoeff_evalBivarPolyPowerSeries, ha0]
  conv_lhs =>
    rw [hG_eval ω, hω, hlin, hconst_deriv, ← hG_eval a]
  ring

/-- Truncated polynomials generating the unique formal Taylor series solution `ω` to
`F(C q_* + X, ω) = 0` at a simple root `(q_*, ω₀)`. -/
noncomputable def implicitPolyTaylorTrunc (F : Polynomial (Polynomial ℂ)) (qStar ω₀ : ℂ) :
    ℕ → Polynomial ℂ
  | 0 => Polynomial.C ω₀
  | n + 1 =>
      let T := implicitPolyTaylorTrunc F qStar ω₀ n
      let d0 := Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ (Polynomial.derivative F)
      T + Polynomial.C
        (-PowerSeries.coeff (n + 1) (evalBivarPolyPowerSeries F qStar (T : PowerSeries ℂ)) / d0) *
        Polynomial.X ^ (n + 1)

/-- Unique formal power series `ω` around `q_*` solving `F(C q_* + X, ω) = 0` with
`constantCoeff ω = ω₀`. -/
noncomputable def implicitPolyTaylorSeries (F : Polynomial (Polynomial ℂ)) (qStar ω₀ : ℂ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (implicitPolyTaylorTrunc F qStar ω₀ n).coeff n

theorem implicitPolyTaylorSeries_def :
    implicitPolyTaylorSeries = fun F qStar ω₀ ↦
      PowerSeries.mk fun n ↦ (implicitPolyTaylorTrunc F qStar ω₀ n).coeff n := by
  rfl

private lemma coeff_implicitPolyTaylorTrunc_of_le (F : Polynomial (Polynomial ℂ))
    (qStar ω₀ : ℂ) :
    ∀ {m n : ℕ}, m ≤ n →
      (implicitPolyTaylorTrunc F qStar ω₀ n).coeff m =
        (implicitPolyTaylorTrunc F qStar ω₀ m).coeff m
  | m, n, hmn => by
    induction n with
    | zero =>
      have : m = 0 := Nat.le_zero.mp hmn
      subst this; rfl
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
      · rw [implicitPolyTaylorTrunc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero, ih (Nat.lt_succ_iff.mp hlt)]
      · rfl

@[simp]
theorem constantCoeff_implicitPolyTaylorSeries (F : Polynomial (Polynomial ℂ)) (qStar ω₀ : ℂ) :
    PowerSeries.constantCoeff (implicitPolyTaylorSeries F qStar ω₀) = ω₀ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, implicitPolyTaylorSeries_def,
    PowerSeries.coeff_mk, implicitPolyTaylorTrunc, Polynomial.coeff_C_zero]

private lemma trunc_implicitPolyTaylorSeries (F : Polynomial (Polynomial ℂ)) (qStar ω₀ : ℂ)
    (n : ℕ) :
    PowerSeries.trunc (n + 1) (implicitPolyTaylorSeries F qStar ω₀) =
      implicitPolyTaylorTrunc F qStar ω₀ n := by
  ext m
  rw [PowerSeries.coeff_trunc]
  split_ifs with hm
  · rw [implicitPolyTaylorSeries_def, PowerSeries.coeff_mk]
    exact (coeff_implicitPolyTaylorTrunc_of_le F qStar ω₀ (by omega)).symm
  · have hdeg : (implicitPolyTaylorTrunc F qStar ω₀ n).natDegree ≤ n := by
      induction n with
      | zero => simp [implicitPolyTaylorTrunc]
      | succ k _ =>
        rw [implicitPolyTaylorTrunc]
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by omega) (Polynomial.natDegree_C_mul_X_pow_le _ _))
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Linear equation uniquely determining `[X^ℓ] ω` (`ℓ ≥ 1`) for any solution `ω` with
`constantCoeff ω = ω₀` at a simple root `(q_*, ω₀)`. -/
theorem coeff_implicit_poly_linear_recur (F : Polynomial (Polynomial ℂ)) {qStar ω₀ : ℂ}
    (hsimple :
      Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ (Polynomial.derivative F) ≠ 0)
    {ω : PowerSeries ℂ} (hω₀ : PowerSeries.constantCoeff ω = ω₀)
    (hsol : evalBivarPolyPowerSeries F qStar ω = 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ (Polynomial.derivative F) *
          PowerSeries.coeff ℓ ω +
        PowerSeries.coeff ℓ
          (evalBivarPolyPowerSeries F qStar
            ((PowerSeries.trunc ℓ ω : Polynomial ℂ) : PowerSeries ℂ)) =
      0 ∧
      PowerSeries.coeff ℓ ω =
        -PowerSeries.coeff ℓ
            (evalBivarPolyPowerSeries F qStar
              ((PowerSeries.trunc ℓ ω : Polynomial ℂ) : PowerSeries ℂ)) /
          Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ (Polynomial.derivative F) := by
  have hlin := evalBivarPolyPowerSeries_linear_step F qStar (ω := ω) hℓ
  rw [hsol, map_zero, hω₀] at hlin
  refine ⟨hlin.symm, ?_⟩
  apply eq_div_of_mul_eq hsimple
  linear_combination hlin.symm

/-- General implicit polynomial Taylor recursion theorem (Section 6.3 & Appendix F, lines
2750–2751): at any simple root `(q_*, ω₀)` of `F ∈ ℂ[q][ω]`, there exists a unique formal power
series `ω : PowerSeries ℂ` with `constantCoeff ω = ω₀` solving `F(C q_* + X, ω) = 0`. -/
theorem implicitPolyTaylorSeries_exists_unique (F : Polynomial (Polynomial ℂ)) (qStar ω₀ : ℂ)
    (hroot : Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ F = 0)
    (hsimple :
      Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ (Polynomial.derivative F) ≠ 0) :
    ∃! ω : PowerSeries ℂ,
      PowerSeries.constantCoeff ω = ω₀ ∧ evalBivarPolyPowerSeries F qStar ω = 0 := by
  have himp : evalBivarPolyPowerSeries F qStar (implicitPolyTaylorSeries F qStar ω₀) = 0 := by
    ext n
    rw [map_zero]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evalBivarPolyPowerSeries,
        constantCoeff_implicitPolyTaylorSeries, hroot]
    | succ m =>
      rw [evalBivarPolyPowerSeries_linear_step F qStar (Nat.succ_pos m),
        constantCoeff_implicitPolyTaylorSeries,
        trunc_implicitPolyTaylorSeries F qStar ω₀ m]
      have hcoeff : PowerSeries.coeff (m + 1) (implicitPolyTaylorSeries F qStar ω₀) =
          -PowerSeries.coeff (m + 1)
              (evalBivarPolyPowerSeries F qStar
                ((implicitPolyTaylorTrunc F qStar ω₀ m : Polynomial ℂ) : PowerSeries ℂ)) /
            Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ (Polynomial.derivative F) := by
        rw [implicitPolyTaylorSeries_def, PowerSeries.coeff_mk, implicitPolyTaylorTrunc,
          Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hmdeg : (implicitPolyTaylorTrunc F qStar ω₀ m).natDegree ≤ m := by
          induction m with
          | zero => simp [implicitPolyTaylorTrunc]
          | succ k _ =>
            rw [implicitPolyTaylorTrunc]
            exact le_trans (Polynomial.natDegree_add_le _ _)
              (max_le (by omega) (Polynomial.natDegree_C_mul_X_pow_le _ _))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_add]
      rw [hcoeff, mul_div_cancel₀ _ hsimple, neg_add_cancel]
  refine ⟨implicitPolyTaylorSeries F qStar ω₀,
    ⟨constantCoeff_implicitPolyTaylorSeries F qStar ω₀, himp⟩, ?_⟩
  rintro ω ⟨hω₀, hsol⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hω₀,
        constantCoeff_implicitPolyTaylorSeries]
    | succ m =>
      have h1 := (coeff_implicit_poly_linear_recur F hsimple hω₀ hsol (Nat.succ_pos m)).2
      have h2 := (coeff_implicit_poly_linear_recur F hsimple
        (constantCoeff_implicitPolyTaylorSeries F qStar ω₀) himp (Nat.succ_pos m)).2
      have htrunc : PowerSeries.trunc (m + 1) ω =
          PowerSeries.trunc (m + 1) (implicitPolyTaylorSeries F qStar ω₀) := by
        ext j
        rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
        split_ifs with hj
        · exact ih j hj
        · rfl
      rw [h1, h2, htrunc]

/-- Stepwise Taylor-series continuation seed at `q_* - ε` obtained by evaluating the order-`M`
Taylor series `ω` around `q_*` (`\label{omega series around q*}` and lines 1508–1511):
`∑_{ℓ=0}^M (PowerSeries.coeff ℓ ω) * (-ε)^ℓ`. -/
noncomputable def evalTaylorSeed (ω : PowerSeries ℂ) (M : ℕ) (eps : ℂ) : ℂ :=
  ∑ ℓ ∈ Finset.range (M + 1), PowerSeries.coeff ℓ ω * (-eps) ^ ℓ

theorem evalTaylorSeed_def :
    evalTaylorSeed = fun ω M eps ↦
      ∑ ℓ ∈ Finset.range (M + 1), PowerSeries.coeff ℓ ω * (-eps) ^ ℓ := by
  rfl

@[simp]
theorem evalTaylorSeed_apply (ω : PowerSeries ℂ) (M : ℕ) (eps : ℂ) :
    evalTaylorSeed ω M eps = ∑ ℓ ∈ Finset.range (M + 1), PowerSeries.coeff ℓ ω * (-eps) ^ ℓ := by
  rfl

/-- Polynomial evaluation of the `(M + 1)`-truncation `(PowerSeries.trunc (M + 1) ω).eval (-ε)`
equals `evalTaylorSeed ω M ε`. -/
theorem eval_trunc_neg_eq_evalTaylorSeed (ω : PowerSeries ℂ) (M : ℕ) (eps : ℂ) :
    (PowerSeries.trunc (M + 1) ω).eval (-eps) = evalTaylorSeed ω M eps := by
  rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range, evalTaylorSeed_apply]
  rfl

private lemma coeff_eq_constantCoeff_iterate_derivative_div_factorial (ω : PowerSeries ℂ) (ℓ : ℕ) :
    PowerSeries.coeff ℓ ω =
      PowerSeries.constantCoeff ((PowerSeries.derivative (R := ℂ))^[ℓ] ω) /
        (ℓ.factorial : ℂ) := by
  rw [← seriesD_eq_coeff, seriesD_def, div_eq_inv_mul]

/-- Exact Taylor-derivative conversion `PowerSeries.coeff ℓ (taylorSeriesOfDeriv d) = d ℓ / ℓ!`
for a derivative jet `d ℓ = ω_ℓ(N, q_*)`. -/
theorem coeff_taylorSeriesOfDeriv_eq_div_factorial (omegaDeriv : ℕ → ℂ) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (taylorSeriesOfDeriv omegaDeriv) = omegaDeriv ℓ / (ℓ.factorial : ℂ) := by
  rw [coeff_taylorSeriesOfDeriv, div_eq_inv_mul]

/-- Explicit derivative-divided-by-factorial formula
`evalTaylorSeed ω M ε = ∑_{ℓ=0}^M ω_ℓ (-ε)^ℓ / ℓ!` matching line 1510 of `article.tex`. -/
theorem evalTaylorSeed_eq_sum_deriv_div_factorial (ω : PowerSeries ℂ) (omegaDeriv : ℕ → ℂ)
    (hω : ∀ ℓ, PowerSeries.coeff ℓ ω = omegaDeriv ℓ / (ℓ.factorial : ℂ)) (M : ℕ) (eps : ℂ) :
    evalTaylorSeed ω M eps =
      ∑ ℓ ∈ Finset.range (M + 1), omegaDeriv ℓ * (-eps) ^ ℓ / (ℓ.factorial : ℂ) := by
  rw [evalTaylorSeed_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [hω ℓ]
  ring

/-- Specializing `evalTaylorSeed` to `taylorSeriesOfDeriv omegaDeriv` yields
`∑_{ℓ=0}^M ω_ℓ (-ε)^ℓ / ℓ!`. -/
theorem evalTaylorSeed_taylorSeriesOfDeriv (omegaDeriv : ℕ → ℂ) (M : ℕ) (eps : ℂ) :
    evalTaylorSeed (taylorSeriesOfDeriv omegaDeriv) M eps =
      ∑ ℓ ∈ Finset.range (M + 1), omegaDeriv ℓ * (-eps) ^ ℓ / (ℓ.factorial : ℂ) :=
  evalTaylorSeed_eq_sum_deriv_div_factorial (taylorSeriesOfDeriv omegaDeriv) omegaDeriv
    (coeff_taylorSeriesOfDeriv_eq_div_factorial omegaDeriv) M eps

/-- Stepwise continuation seed for the unique implicit polynomial Taylor series
`implicitPolyTaylorSeries F qStar ω₀`, matching `(PowerSeries.trunc (M + 1) ω).eval (-ε)` with
the `ℓ!`-normalized derivative sum of line 1510. -/
theorem evalTaylorSeed_implicitPolyTaylorSeries (F : Polynomial (Polynomial ℂ))
    (qStar ω₀ : ℂ) (M : ℕ) (eps : ℂ) :
    (PowerSeries.trunc (M + 1) (implicitPolyTaylorSeries F qStar ω₀)).eval (-eps) =
      ∑ ℓ ∈ Finset.range (M + 1),
        PowerSeries.constantCoeff
            ((PowerSeries.derivative (R := ℂ))^[ℓ] (implicitPolyTaylorSeries F qStar ω₀)) *
          (-eps) ^ ℓ / (ℓ.factorial : ℂ) := by
  rw [eval_trunc_neg_eq_evalTaylorSeed]
  exact evalTaylorSeed_eq_sum_deriv_div_factorial (implicitPolyTaylorSeries F qStar ω₀)
    (fun ℓ ↦ PowerSeries.constantCoeff
      ((PowerSeries.derivative (R := ℂ))^[ℓ] (implicitPolyTaylorSeries F qStar ω₀)))
    (fun ℓ ↦ coeff_eq_constantCoeff_iterate_derivative_div_factorial _ ℓ) M eps

end

end Papers.arxiv_2606_12529
