module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.SemiBaxterElimination
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

/-!
# Formal Derivations and Polynomial-Coefficient Evaluation for Semi-Baxter Elimination

Standard $\mathbb{Q}$-derivations $\frac{d}{dX}$ on `RatFunc ℚ`, $\frac{\partial}{\partial v_0}$
on `PowerSeries (RatFunc ℚ)`, Euler operator $\theta_t = t \frac{\partial}{\partial t}$,
evaluation ring homomorphism `evalAt`, and polynomial-coefficient series `semiAPolySeries` and
`semiGPolySeries` supporting the Section 5 semi-Baxter recurrence in `arXiv:2608.24476v2`.

## Main declarations

- `Papers.arxiv_2608_24476.SemiBaxter.ratFuncDeriv`,
  `Papers.arxiv_2608_24476.SemiBaxter.psDv`,
  `Papers.arxiv_2608_24476.SemiBaxter.thetaT`,
  `Papers.arxiv_2608_24476.SemiBaxter.psDvPoly`: formal derivations on `RatFunc ℚ`,
  `PowerSeries (RatFunc ℚ)`, and `PowerSeries ℚ[X]`.
- `Papers.arxiv_2608_24476.SemiBaxter.evalAt`,
  `Papers.arxiv_2608_24476.SemiBaxter.evalAt_V0`,
  `Papers.arxiv_2608_24476.SemiBaxter.psDv_evalAt`,
  `Papers.arxiv_2608_24476.SemiBaxter.thetaT_evalAt`: evaluation homomorphism from
  `PowerSeries ℚ[X]` to `PowerSeries (RatFunc ℚ)` and its chain rules.
- `Papers.arxiv_2608_24476.SemiBaxter.semiAPolySeries`,
  `Papers.arxiv_2608_24476.SemiBaxter.semiGPolySeries`,
  `Papers.arxiv_2608_24476.SemiBaxter.evalAt_V0_sub_evalAt_wSer_semiGPolySeries`:
  polynomial-coefficient generating series and eliminated kernel difference
  $G(V_0) - G(w) = P(V_0, w)$.

## Source correspondence

- Supporting formal derivations and evaluation identities for
  `v1.tex`, Section 5: D-finite
  recurrence corollary for $|I_{n,1}|$.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_24476.SemiBaxter

open Finset
open Papers.arxiv_2608_24476

section DerivationsAndEval

private noncomputable def ratFuncDerivAux (p q : Polynomial ℚ) : RatFunc ℚ :=
  RatFunc.mk (Polynomial.derivative p * q - p * Polynomial.derivative q) (q ^ 2)

private lemma ratFuncDerivAux_eq {p q a : Polynomial ℚ} (hq : q ≠ 0) (ha : a ≠ 0) :
    ratFuncDerivAux (a * p) (a * q) = ratFuncDerivAux p q := by
  simp only [ratFuncDerivAux]
  rw [RatFunc.mk_eq_mk (pow_ne_zero 2 (mul_ne_zero ha hq)) (pow_ne_zero 2 hq)]
  simp only [Polynomial.derivative_mul]
  ring

private noncomputable def ratFuncDerivFun (x : RatFunc ℚ) : RatFunc ℚ :=
  x.liftOn' ratFuncDerivAux fun {_ _ _} hq ha ↦ ratFuncDerivAux_eq hq ha

private lemma ratFuncDerivFun_mk (p q : Polynomial ℚ) :
    ratFuncDerivFun (RatFunc.mk p q) = ratFuncDerivAux p q :=
  RatFunc.liftOn'_mk p q ratFuncDerivAux (fun _ ↦ by
    simp [ratFuncDerivAux]) (fun {_ _ _} hq ha ↦ ratFuncDerivAux_eq hq ha)

private lemma ratFuncDerivFun_mul (x y : RatFunc ℚ) :
    ratFuncDerivFun (x * y) = x * ratFuncDerivFun y + y * ratFuncDerivFun x := by
  induction x using RatFunc.induction_on' with | _ p₁ q₁ hq₁
  induction y using RatFunc.induction_on' with | _ p₂ q₂ hq₂
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) q₁ ≠ 0 := by
    simpa only [map_zero] using (RatFunc.algebraMap_injective ℚ).ne hq₁
  have h2 : algebraMap ℚ[X] (RatFunc ℚ) q₂ ≠ 0 := by
    simpa only [map_zero] using (RatFunc.algebraMap_injective ℚ).ne hq₂
  have hmul : RatFunc.mk p₁ q₁ * RatFunc.mk p₂ q₂ = RatFunc.mk (p₁ * p₂) (q₁ * q₂) := by
    simp only [RatFunc.mk_eq_div, map_mul]
    ring
  rw [hmul, ratFuncDerivFun_mk, ratFuncDerivFun_mk, ratFuncDerivFun_mk]
  simp only [ratFuncDerivAux, RatFunc.mk_eq_div, map_add, map_sub, map_mul,
    map_pow, Polynomial.derivative_mul]
  field_simp
  ring

/-- Standard $\mathbb{Q}$-derivation $\frac{d}{dX}$ on `RatFunc ℚ`. -/
noncomputable def ratFuncDeriv : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) where
  toFun := ratFuncDerivFun
  map_add' x y := by
    induction x using RatFunc.induction_on' with | _ p₁ q₁ hq₁
    induction y using RatFunc.induction_on' with | _ p₂ q₂ hq₂
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) q₁ ≠ 0 := by
      simpa only [map_zero] using (RatFunc.algebraMap_injective ℚ).ne hq₁
    have h2 : algebraMap ℚ[X] (RatFunc ℚ) q₂ ≠ 0 := by
      simpa only [map_zero] using (RatFunc.algebraMap_injective ℚ).ne hq₂
    have hadd : RatFunc.mk p₁ q₁ + RatFunc.mk p₂ q₂ =
        RatFunc.mk (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) := by
      simp only [RatFunc.mk_eq_div, map_add, map_mul]
      field_simp
    rw [hadd, ratFuncDerivFun_mk, ratFuncDerivFun_mk, ratFuncDerivFun_mk]
    simp only [ratFuncDerivAux, RatFunc.mk_eq_div, map_add, map_sub, map_mul, map_pow,
      Polynomial.derivative_mul]
    field_simp
    ring
  map_smul' c x := by
    have hmk : (c : RatFunc ℚ) = RatFunc.mk (Polynomial.C c) 1 := by
      simp [RatFunc.mk_eq_div, Rat.cast_def]
    have hz : RatFunc.mk (0 : ℚ[X]) (1 ^ 2) = 0 := by simp [RatFunc.mk_eq_div]
    rw [Rat.smul_def, Rat.smul_def, ratFuncDerivFun_mul, hmk, ratFuncDerivFun_mk]
    simp only [ratFuncDerivAux, Polynomial.derivative_C, Polynomial.derivative_one, zero_mul,
      mul_zero, sub_self, hz, add_zero, ← hmk, RingHom.id_apply]
  map_one_eq_zero' := by
    have h1 : (1 : RatFunc ℚ) = RatFunc.mk 1 1 := by simp [RatFunc.mk_eq_div]
    change ratFuncDerivFun 1 = 0
    rw [h1, ratFuncDerivFun_mk]
    simp [ratFuncDerivAux]
  leibniz' x y := (ratFuncDerivFun_mul x y).trans (by simp [smul_eq_mul, add_comm])

theorem ratFuncDeriv_algebraMap (p : Polynomial ℚ) :
    ratFuncDeriv (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p) := by
  change ratFuncDerivFun (RatFunc.mk p 1) = RatFunc.mk (Polynomial.derivative p) 1
  rw [ratFuncDerivFun_mk]
  simp [ratFuncDerivAux]

@[simp]
theorem ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc ℚ) = 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]

private noncomputable def psDvFun (f : PowerSeries (RatFunc ℚ)) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun n ↦ ratFuncDeriv (PowerSeries.coeff n f)

private lemma psDvFun_leibniz (f g : PowerSeries (RatFunc ℚ)) :
    psDvFun (f * g) = f * psDvFun g + g * psDvFun f := by
  ext n
  simp only [psDvFun, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul]
  rw [map_sum]
  simp_rw [ratFuncDeriv.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.Nat.sum_antidiagonal_swap
    (f := fun p ↦ PowerSeries.coeff p.1 g * ratFuncDeriv (PowerSeries.coeff p.2 f))]
  rfl

/-- Coefficientwise $\frac{\partial}{\partial v_0}$ derivation on `PowerSeries (RatFunc ℚ)`. -/
noncomputable def psDv :
    Derivation ℚ (PowerSeries (RatFunc ℚ)) (PowerSeries (RatFunc ℚ)) where
  toFun := psDvFun
  map_add' f g := by ext n; simp [psDvFun]
  map_smul' c f := by
    ext n
    simp only [psDvFun, PowerSeries.coeff_mk, RingHom.id_apply, PowerSeries.coeff_smul,
      ratFuncDeriv.map_smul]
  map_one_eq_zero' := by
    ext n
    cases n <;> simp [psDvFun, PowerSeries.coeff_one]
  leibniz' f g := (psDvFun_leibniz f g).trans (by simp [smul_eq_mul])

@[simp]
theorem coeff_psDv (f : PowerSeries (RatFunc ℚ)) (n : ℕ) :
    PowerSeries.coeff n (psDv f) = ratFuncDeriv (PowerSeries.coeff n f) := by
  change PowerSeries.coeff n (psDvFun f) = _
  simp [psDvFun]

@[simp]
theorem psDv_C (k : RatFunc ℚ) :
    psDv (PowerSeries.C k) = PowerSeries.C (ratFuncDeriv k) := by
  ext n
  cases n <;> simp [PowerSeries.coeff_C]

@[simp]
theorem psDv_V0 : psDv V0 = 1 := by
  rw [V0_def, psDv_C, v0K_def, ratFuncDeriv_X, map_one]

@[simp]
theorem psDv_X : psDv (PowerSeries.X : PowerSeries (RatFunc ℚ)) = 0 := by
  ext n
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

/-- The Euler derivation $\theta_t = t \frac{\partial}{\partial t}$ on `PowerSeries R`. -/
noncomputable def thetaT {R : Type*} [CommRing R] [Algebra ℚ R] :
    Derivation ℚ (PowerSeries R) (PowerSeries R) where
  toFun f := PowerSeries.X * PowerSeries.derivative f
  map_add' f g := by simp [mul_add]
  map_smul' c f := by
    have hsm : PowerSeries.derivative (c • f) = c • PowerSeries.derivative f := by
      ext n
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        PowerSeries.coeff_derivative, smul_mul_assoc]
    rw [RingHom.id_apply, hsm, Algebra.smul_def, Algebra.smul_def]
    ring
  map_one_eq_zero' := by simp
  leibniz' f g := by
    change PowerSeries.X * PowerSeries.derivative (f * g) =
      f • (PowerSeries.X * PowerSeries.derivative g) +
        g • (PowerSeries.X * PowerSeries.derivative f)
    simp only [PowerSeries.derivative.leibniz, smul_eq_mul]
    ring

@[simp]
theorem coeff_thetaT {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (thetaT f) = (n : R) * PowerSeries.coeff n f := by
  cases n with
  | zero =>
    change PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.derivative f) =
      ((0 : ℕ) : R) * PowerSeries.coeff 0 f
    simp
  | succ m =>
    change PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative f) = _
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

@[simp]
theorem thetaT_C {R : Type*} [CommRing R] [Algebra ℚ R] (r : R) :
    thetaT (PowerSeries.C r) = 0 := by
  ext n
  cases n <;> simp [PowerSeries.coeff_C]

@[simp]
theorem thetaT_X {R : Type*} [CommRing R] [Algebra ℚ R] :
    thetaT (PowerSeries.X : PowerSeries R) = PowerSeries.X := by
  ext n
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

@[simp]
theorem thetaT_V0 : thetaT V0 = 0 := by
  rw [V0_def, thetaT_C]

theorem deriv_pow_succ {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (x : A) (n : ℕ) :
    D (x ^ (n + 1)) = ((n + 1 : ℕ) : A) * x ^ n * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n + 1), D.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

private lemma sum_range_antidiagonal {α : Type*} [AddCommMonoid α] (m : ℕ) (F : ℕ → ℕ → α) :
    (∑ n ∈ Finset.range (m + 1), ∑ p ∈ Finset.antidiagonal n, F p.1 p.2) =
      ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun p ↦ p.1 + p.2 ≤ m), F p.1 p.2 := by
  induction m with
  | zero =>
    have h0 : (Finset.range 1 ×ˢ Finset.range 1).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ 0) =
        {(0, 0)} := by decide
    have had0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    rw [h0, Finset.sum_singleton, Finset.range_one, Finset.sum_singleton, had0,
      Finset.sum_singleton]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpart :
        (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun p ↦ p.1 + p.2 ≤ k + 1) =
          (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 ≤ k) ∪
            Finset.antidiagonal (k + 1) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_antidiagonal]
      omega
    have hdisj : Disjoint
        ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 ≤ k))
        (Finset.antidiagonal (k + 1)) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at h1 h2
      omega
    rw [hpart, Finset.sum_union hdisj]

/-- Evaluate a polynomial-coefficient power series `PowerSeries ℚ[X]` at
`v : PowerSeries (RatFunc ℚ)`. -/
noncomputable def evalAt (v : PowerSeries (RatFunc ℚ)) :
    PowerSeries ℚ[X] →+* PowerSeries (RatFunc ℚ) where
  toFun f := sumSeries (fun n ↦ Polynomial.aeval v (PowerSeries.coeff n f))
  map_one' := by
    ext m
    simp only [coeff_sumSeries, PowerSeries.coeff_one]
    rw [Finset.sum_range_succ']
    cases m <;> simp
  map_mul' f g := by
    ext m
    let tf : PowerSeries (RatFunc ℚ) :=
      ∑ i ∈ Finset.range (m + 1), PowerSeries.X ^ i * Polynomial.aeval v (PowerSeries.coeff i f)
    let tg : PowerSeries (RatFunc ℚ) :=
      ∑ j ∈ Finset.range (m + 1), PowerSeries.X ^ j * Polynomial.aeval v (PowerSeries.coeff j g)
    have hL : PowerSeries.coeff m
        (sumSeries (fun n ↦ Polynomial.aeval v (PowerSeries.coeff n (f * g)))) =
        PowerSeries.coeff m (∑ n ∈ Finset.range (m + 1),
          PowerSeries.X ^ n * Polynomial.aeval v (PowerSeries.coeff n (f * g))) :=
      coeff_sumSeries_eq_coeff_sum _ le_rfl
    have hsplit : (∑ n ∈ Finset.range (m + 1),
          PowerSeries.X ^ n * Polynomial.aeval v (PowerSeries.coeff n (f * g))) =
        ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
          if p.1 + p.2 ≤ m then
            (PowerSeries.X ^ p.1 * Polynomial.aeval v (PowerSeries.coeff p.1 f)) *
              (PowerSeries.X ^ p.2 * Polynomial.aeval v (PowerSeries.coeff p.2 g))
          else 0 := by
      simp_rw [PowerSeries.coeff_mul, map_sum, map_mul, Finset.mul_sum]
      calc
        ∑ n ∈ Finset.range (m + 1), ∑ p ∈ Finset.antidiagonal n,
            PowerSeries.X ^ n *
              (Polynomial.aeval v (PowerSeries.coeff p.1 f) *
                Polynomial.aeval v (PowerSeries.coeff p.2 g))
          = ∑ n ∈ Finset.range (m + 1), ∑ p ∈ Finset.antidiagonal n,
              (PowerSeries.X ^ p.1 * Polynomial.aeval v (PowerSeries.coeff p.1 f)) *
                (PowerSeries.X ^ p.2 * Polynomial.aeval v (PowerSeries.coeff p.2 g)) := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← (Finset.mem_antidiagonal.mp hp), pow_add]
            ring
        _ = _ := by
            rw [sum_range_antidiagonal m
              (fun i j ↦ (PowerSeries.X ^ i * Polynomial.aeval v (PowerSeries.coeff i f)) *
                (PowerSeries.X ^ j * Polynomial.aeval v (PowerSeries.coeff j g))),
              Finset.sum_filter]
    have hcoeff_prod :
        PowerSeries.coeff m (∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
          if p.1 + p.2 ≤ m then
            (PowerSeries.X ^ p.1 * Polynomial.aeval v (PowerSeries.coeff p.1 f)) *
              (PowerSeries.X ^ p.2 * Polynomial.aeval v (PowerSeries.coeff p.2 g))
          else 0) =
        PowerSeries.coeff m (tf * tg) := by
      dsimp only [tf, tg]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_product']
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with hp
      · rfl
      · have hgt : m < p.1 + p.2 := not_le.mp hp
        have hrew :
            (PowerSeries.X ^ p.1 * Polynomial.aeval v (PowerSeries.coeff p.1 f)) *
              (PowerSeries.X ^ p.2 * Polynomial.aeval v (PowerSeries.coeff p.2 g)) =
              PowerSeries.X ^ (p.1 + p.2) *
                (Polynomial.aeval v (PowerSeries.coeff p.1 f) *
                  Polynomial.aeval v (PowerSeries.coeff p.2 g)) := by
          rw [pow_add]; ring
        rw [map_zero, hrew, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    have hR : PowerSeries.coeff m (tf * tg) =
        PowerSeries.coeff m
          (sumSeries (fun n ↦ Polynomial.aeval v (PowerSeries.coeff n f)) *
            sumSeries (fun n ↦ Polynomial.aeval v (PowerSeries.coeff n g))) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : p.1 ≤ m := by have := Finset.mem_antidiagonal.mp hp; omega
      have hp2 : p.2 ≤ m := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [coeff_sumSeries_eq_coeff_sum _ hp1, coeff_sumSeries_eq_coeff_sum _ hp2]
    exact hL.trans (by rw [hsplit, hcoeff_prod, hR])
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp [Finset.sum_add_distrib]

theorem evalAt_apply (v : PowerSeries (RatFunc ℚ)) (f : PowerSeries ℚ[X]) :
    evalAt v f = sumSeries (fun n ↦ Polynomial.aeval v (PowerSeries.coeff n f)) := by
  rfl

@[simp]
theorem evalAt_C (v : PowerSeries (RatFunc ℚ)) (p : ℚ[X]) :
    evalAt v (PowerSeries.C p) = Polynomial.aeval v p := by
  ext m
  rw [evalAt_apply, coeff_sumSeries, Finset.sum_range_succ']
  simp [PowerSeries.coeff_C]

@[simp]
theorem evalAt_X (v : PowerSeries (RatFunc ℚ)) :
    evalAt v PowerSeries.X = PowerSeries.X := by
  ext m
  rw [evalAt_apply, coeff_sumSeries]
  simp_rw [PowerSeries.coeff_X]
  rcases m with _ | _ | m
  · simp
  · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem coeff_evalAt (v : PowerSeries (RatFunc ℚ)) (f : PowerSeries ℚ[X]) (m : ℕ) :
    PowerSeries.coeff m (evalAt v f) =
      ∑ n ∈ Finset.range (m + 1),
        PowerSeries.coeff (m - n) (Polynomial.aeval v (PowerSeries.coeff n f)) :=
  coeff_sumSeries _ m

theorem evalAt_V0 (f : PowerSeries ℚ[X]) :
    evalAt V0 f = PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) f := by
  ext m
  rw [evalAt_apply, coeff_sumSeries, PowerSeries.coeff_map, V0_def]
  have haeval : ∀ p : ℚ[X],
      Polynomial.aeval (PowerSeries.C v0K) p = PowerSeries.C (algebraMap ℚ[X] (RatFunc ℚ) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        ← map_pow PowerSeries.C, v0K_def, RatFunc.algebraMap_X,
        IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) (PowerSeries (RatFunc ℚ))]
      change PowerSeries.C (algebraMap ℚ (RatFunc ℚ) a) * PowerSeries.C (RatFunc.X ^ n) =
        PowerSeries.C (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C a) * RatFunc.X ^ n)
      rw [← map_mul PowerSeries.C]
      congr 2
      exact IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) a
  simp_rw [haeval, PowerSeries.coeff_C]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, ↓reduceIte]
  rw [Finset.sum_eq_zero, zero_add]
  intro n hn
  rw [Finset.mem_range] at hn
  simp [show m - n ≠ 0 by omega]

theorem coeff_evalAt_V0 (f : PowerSeries ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (evalAt V0 f) =
      algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff n f) := by
  rw [evalAt_V0, PowerSeries.coeff_map]

/-- Coefficientwise `v`-derivative on `PowerSeries ℚ[X]`. -/
noncomputable def psDvPoly (f : PowerSeries ℚ[X]) : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n ↦ Polynomial.derivative (PowerSeries.coeff n f)

@[simp]
theorem coeff_psDvPoly (f : PowerSeries ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (psDvPoly f) = Polynomial.derivative (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk n _

theorem psDv_evalAt (v : PowerSeries (RatFunc ℚ)) (f : PowerSeries ℚ[X]) :
    psDv (evalAt v f) = evalAt v (psDvPoly f) * psDv v := by
  have h1 : psDv (evalAt v f) =
      sumSeries (fun n ↦ psDv (Polynomial.aeval v (PowerSeries.coeff n f))) := by
    ext m
    rw [evalAt_apply, coeff_psDv, coeff_sumSeries, coeff_sumSeries, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_psDv]
  rw [h1]
  have hchain : ∀ p : ℚ[X],
      psDv (Polynomial.aeval v p) = Polynomial.aeval v (Polynomial.derivative p) * psDv v := by
    intro p
    exact (Derivation.comp_aeval_eq (a := v) psDv p).trans (by simp [smul_eq_mul])
  simp_rw [hchain, sumSeries_mul_right]
  rw [evalAt_apply]
  congr 1
  refine congrArg sumSeries ?_
  funext n
  rw [coeff_psDvPoly]

theorem thetaT_evalAt (v : PowerSeries (RatFunc ℚ)) (f : PowerSeries ℚ[X]) :
    thetaT (evalAt v f) = evalAt v (thetaT f) + evalAt v (psDvPoly f) * thetaT v := by
  ext m
  simp only [map_add, coeff_thetaT]
  rw [evalAt_apply, evalAt_apply, evalAt_apply]
  have hchain : ∀ p : ℚ[X],
      thetaT (Polynomial.aeval v p) =
        Polynomial.aeval v (Polynomial.derivative p) * thetaT v := by
    intro p
    exact (Derivation.comp_aeval_eq (a := v) thetaT p).trans (by simp [smul_eq_mul])
  have hR2 :
      PowerSeries.coeff m
          (sumSeries (fun n ↦ Polynomial.aeval v (PowerSeries.coeff n (psDvPoly f))) *
            thetaT v) =
        ∑ n ∈ Finset.range (m + 1),
          PowerSeries.coeff (m - n) (thetaT (Polynomial.aeval v (PowerSeries.coeff n f))) := by
    rw [← sumSeries_mul_right]
    simp_rw [coeff_psDvPoly, ← hchain, coeff_sumSeries]
  rw [coeff_sumSeries, coeff_sumSeries, hR2]
  have hmul_sum :
      (m : RatFunc ℚ) * ∑ n ∈ Finset.range (m + 1),
          PowerSeries.coeff (m - n) (Polynomial.aeval v (PowerSeries.coeff n f)) =
        ∑ n ∈ Finset.range (m + 1),
          ((n : RatFunc ℚ) + ((m - n : ℕ) : RatFunc ℚ)) *
            PowerSeries.coeff (m - n) (Polynomial.aeval v (PowerSeries.coeff n f)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    congr 1
    exact_mod_cast (Nat.add_sub_cancel' (Nat.le_of_lt_succ hn)).symm
  rw [hmul_sum]
  simp_rw [add_mul, Finset.sum_add_distrib, coeff_thetaT]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul_n : ((n : ℚ[X]) * PowerSeries.coeff n f) = (n : ℚ) • PowerSeries.coeff n f := by
    simp [Algebra.smul_def]
  rw [hmul_n, map_smul, PowerSeries.coeff_smul, Algebra.smul_def, map_natCast]

/-- Polynomial coefficient $A_n(v) = [t^n] A(t, v)$ ($1$ for $n = 0$, $F_n(1, v)$ for
$n \ge 1$). -/
noncomputable def semiAPolyCoeff (n : ℕ) : ℚ[X] :=
  if n = 0 then 1 else semiBaxterBiv n (1 : ℚ[X]) Polynomial.X

theorem semiAPolyCoeff_def (n : ℕ) :
    semiAPolyCoeff n = if n = 0 then 1 else semiBaxterBiv n (1 : ℚ[X]) Polynomial.X := by rfl

/-- Polynomial coefficient $G_n(v) = v(v - 1) A_n(v)$. -/
noncomputable def semiGPolyCoeff (n : ℕ) : ℚ[X] :=
  Polynomial.X * (Polynomial.X - 1) * semiAPolyCoeff n

theorem semiGPolyCoeff_def (n : ℕ) :
    semiGPolyCoeff n = Polynomial.X * (Polynomial.X - 1) * semiAPolyCoeff n := by rfl

/-- Generating series $A(t, v) \in \mathbb{Q}[v]\llbracket t \rrbracket$. -/
noncomputable def semiAPolySeries : PowerSeries ℚ[X] :=
  PowerSeries.mk semiAPolyCoeff

/-- Weighted generating series $G(t, v) = v(v - 1) A(t, v)$ in
$\mathbb{Q}[v]\llbracket t \rrbracket$. -/
noncomputable def semiGPolySeries : PowerSeries ℚ[X] :=
  PowerSeries.mk semiGPolyCoeff

@[simp]
theorem coeff_semiAPolySeries (n : ℕ) :
    PowerSeries.coeff n semiAPolySeries = semiAPolyCoeff n :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_semiGPolySeries (n : ℕ) :
    PowerSeries.coeff n semiGPolySeries = semiGPolyCoeff n :=
  PowerSeries.coeff_mk n _

theorem semiGPolySeries_eq :
    semiGPolySeries = PowerSeries.C (Polynomial.X * (Polynomial.X - 1)) * semiAPolySeries := by
  ext n
  rw [coeff_semiGPolySeries, PowerSeries.coeff_C_mul, coeff_semiAPolySeries]
  rfl

/-- Agreement between `semiA v` and `evalAt v semiAPolySeries`. -/
theorem semiA_eq_evalAt (v : PowerSeries (RatFunc ℚ)) :
    semiA v = evalAt v semiAPolySeries := by
  have hbiv : ∀ n : ℕ,
      (if n = 0 then (1 : PowerSeries (RatFunc ℚ)) else semiBaxterBiv n 1 v) =
        Polynomial.aeval v (semiAPolyCoeff n) := by
    intro n
    cases n with
    | zero => simp [semiAPolyCoeff]
    | succ k =>
      simp only [semiAPolyCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        semiBaxterBiv_of_pos (by omega : 1 ≤ k + 1)]
      simp [map_sum, map_pow]
  have hsemiA : semiA v = sumSeries (fun n ↦
      if n = 0 then (1 : PowerSeries (RatFunc ℚ)) else semiBaxterBiv n 1 v) := by
    ext r
    rw [semiA_def, semiF_def, map_add, PowerSeries.coeff_one, coeff_sumSeries, coeff_sumSeries,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.sub_zero, PowerSeries.coeff_one, semiBaxterBiv_zero, map_zero,
      add_zero]
    rw [add_comm]
    refine congrArg (· + (if r = 0 then (1 : RatFunc ℚ) else 0)) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hsemiA, evalAt_apply]
  congr 1
  funext n
  rw [coeff_semiAPolySeries, hbiv n]

/-- Agreement between `semiG v` and `evalAt v semiGPolySeries`. -/
theorem semiG_eq_evalAt (v : PowerSeries (RatFunc ℚ)) :
    semiG v = evalAt v semiGPolySeries := by
  rw [semiG_def, semiGPolySeries_eq, map_mul, evalAt_C, semiA_eq_evalAt]
  simp

/-- Eliminated kernel difference evaluated on `semiGPolySeries`:
`evalAt V0 semiGPolySeries - evalAt wSer semiGPolySeries = P(V0, wSer)`. -/
theorem evalAt_V0_sub_evalAt_wSer_semiGPolySeries :
    evalAt V0 semiGPolySeries - evalAt wSer semiGPolySeries =
      (V0 - 1) * (wSer - 1) * (wSer - V0) * ((V0 - 2) * (wSer - 2) - 3) := by
  rw [← semiG_eq_evalAt V0, ← semiG_eq_evalAt wSer]
  exact semiG_V0_sub_semiG_wSer

end DerivationsAndEval

end Papers.arxiv_2608_24476.SemiBaxter
