module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_02534.Equations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Invariance and Exponential Similarity Reductions

This module formalizes the characteristic-system invariance predicate and the first two similarity
reductions in Section 4 of Manjit Singh and Radhika (`arXiv:2607.02534` (`v1`)), proving exact
bidirectional (`↔`) equivalences between the governing coupled thermoelastic PDEs (in both
divergence and expanded forms) and the reduced ordinary differential systems:

1. **Characteristic-system invariance (Eq. (73))**: `IsInvariantUnder`.
2. **Reduction 1 (Eq. (74)–(75))**: scaling-shift
   reduction under `vecX1` in the exponential constitutive class (`RedOdeX1`,
   `ansatzX1_invariant`, `solvesThermoelasticDiv_iff_redOdeX1`,
   `solvesThermoelastic_iff_redOdeX1`).
3. **Reduction 2 (Eq. (76)–(79))**:
   travelling-wave / stationary reduction under `∂_t + ε ∂_w` for general and exponential
   constitutive laws (`RedOdeTw`, `RedOdeTwExp`, `ansatzTw_invariant`,
   `solvesThermoelasticDiv_iff_redOdeTw`, `solvesThermoelastic_iff_redOdeTw`,
   `solvesThermoelasticDiv_iff_redOdeTwExp`, `solvesThermoelastic_iff_redOdeTwExp`).

## Main declarations

* `Papers.arxiv_2607_02534.IsInvariantUnder`: characteristic-system invariance predicate for a
  point-symmetry generator acting on `(z, t, u, w)`.
* `Papers.arxiv_2607_02534.RedOdeX1`, `ansatzX1_invariant`,
  `solvesThermoelasticDiv_iff_redOdeX1`, `solvesThermoelastic_iff_redOdeX1`:
  exponential scaling-shift reduction for `vecX1`.
* `Papers.arxiv_2607_02534.RedOdeTw`, `RedOdeTwExp`, `ansatzTw_invariant`,
  `solvesThermoelasticDiv_iff_redOdeTw`, `solvesThermoelastic_iff_redOdeTw`,
  `solvesThermoelastic_iff_redOdeTw_nu_zero`, `solvesThermoelasticDiv_iff_redOdeTwExp`,
  `solvesThermoelastic_iff_redOdeTwExp`, `solvesThermoelastic_iff_redOdeTwExp_nu_zero`:
  travelling-wave reduction for `∂_t + ε ∂_w` in general and exponential classes.

## Source correspondence

* `main.tex` (`arXiv:2607.02534` (`v1`), Section 4):
  - Eq. (73): `IsInvariantUnder`.
  - Eq. (74)–(75): `RedOdeX1`,
    `solvesThermoelasticDiv_iff_redOdeX1`, `solvesThermoelastic_iff_redOdeX1`.
  - Eq. (76)–(79) and
    Eq. (82)–(83): `RedOdeTw`,
    `RedOdeTwExp`, `solvesThermoelasticDiv_iff_redOdeTw`,
    `solvesThermoelasticDiv_iff_redOdeTwExp`.

## Formalization Notes

None in Section 4; the second-order time derivative `w_tt` in scaling reductions naturally assumes
that the profile `G` is differentiable in a neighborhood of the similarity coordinate `s` (as holds
on any `C^2` interval of definition).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

/-! ### 1. Characteristic-System Invariance and Calculus Helpers -/
section InvarianceAndHelpers

/-- Invariance of `(u, w)` at `(z, t)` under the point-symmetry generator `X` via the
characteristic system `ξ u_z + τ u_t = η` and `ξ w_z + τ w_t = φ`. -/
def IsInvariantUnder (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (u w : ℝ → ℝ → ℝ) (z t : ℝ) : Prop :=
  let x := ![z, t, u z t, w z t]
  X x 0 * deriv (fun z' ↦ u z' t) z + X x 1 * deriv (fun t' ↦ u z t') t = X x 2 ∧
  X x 0 * deriv (fun z' ↦ w z' t) z + X x 1 * deriv (fun t' ↦ w z t') t = X x 3

theorem isInvariantUnder_def (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (u w : ℝ → ℝ → ℝ) (z t : ℝ) :
    IsInvariantUnder X u w z t ↔
      (let x := ![z, t, u z t, w z t]
      X x 0 * deriv (fun z' ↦ u z' t) z + X x 1 * deriv (fun t' ↦ u z t') t = X x 2 ∧
      X x 0 * deriv (fun z' ↦ w z' t) z + X x 1 * deriv (fun t' ↦ w z t') t = X x 3) :=
  Iff.rfl

theorem isInvariantUnder_iff (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (u w : ℝ → ℝ → ℝ) (z t : ℝ) :
    IsInvariantUnder X u w z t ↔
      (let x := ![z, t, u z t, w z t]
      X x 0 * deriv (fun z' ↦ u z' t) z + X x 1 * deriv (fun t' ↦ u z t') t = X x 2 ∧
      X x 0 * deriv (fun z' ↦ w z' t) z + X x 1 * deriv (fun t' ↦ w z t') t = X x 3) :=
  Iff.rfl

private lemma deriv_const_add_uncond (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ c + f y) x = deriv f x :=
  deriv_const_add c

private lemma deriv_const_mul_uncond (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ c * f y) x = c * deriv f x :=
  deriv_const_mul_field c

private lemma deriv_comp_mul_const_uncond (f : ℝ → ℝ) (c x : ℝ) (_hc : c ≠ 0) :
    deriv (fun y ↦ f (y * c)) x = c * deriv f (x * c) := by
  simp_rw [mul_comm _ c]
  exact deriv_comp_mul_left c f x

private lemma hasDerivAt_sim_var {z t α : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t' : ℝ ↦ z * t' ^ (-α)) (-α * (z * t ^ (-α)) / t) t := by
  have hp := Real.hasDerivAt_rpow_const (x := t) (p := -α) (Or.inl ht.ne')
  refine (hp.const_mul z).congr_deriv ?_
  rw [Real.rpow_sub ht, Real.rpow_one]; ring

private lemma hasDerivAt_rpow_mul_comp {G : ℝ → ℝ} {z t α σ : ℝ} (ht : 0 < t)
    (hG : DifferentiableAt ℝ G (z * t ^ (-α))) :
    HasDerivAt (fun t' : ℝ ↦ t' ^ σ * G (z * t' ^ (-α)))
      (t ^ (σ - 1) * (σ * G (z * t ^ (-α)) - α * (z * t ^ (-α)) * deriv G (z * t ^ (-α)))) t := by
  have htσ := Real.hasDerivAt_rpow_const (x := t) (p := σ) (Or.inl ht.ne')
  have hGs : HasDerivAt (fun t' : ℝ ↦ G (z * t' ^ (-α)))
      (deriv G (z * t ^ (-α)) * (-α * (z * t ^ (-α)) / t)) t :=
    hG.hasDerivAt.comp t (hasDerivAt_sim_var ht)
  refine (htσ.mul hGs).congr_deriv ?_
  have hsub : t ^ σ / t = t ^ (σ - 1) := by rw [Real.rpow_sub ht, Real.rpow_one]
  calc σ * t ^ (σ - 1) * G (z * t ^ (-α)) +
        t ^ σ * (deriv G (z * t ^ (-α)) * (-α * (z * t ^ (-α)) / t))
      = t ^ (σ - 1) * (σ * G (z * t ^ (-α))) -
          (t ^ σ / t) * (α * (z * t ^ (-α)) * deriv G (z * t ^ (-α))) := by ring
    _ = _ := by rw [hsub]; ring

private lemma deriv_deriv_rpow_mul_comp {G : ℝ → ℝ} {z t α σ : ℝ} (ht : 0 < t)
    (hG_near : ∀ᶠ y in nhds (z * t ^ (-α)), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z * t ^ (-α))) :
    deriv (fun t' : ℝ ↦ deriv (fun t'' : ℝ ↦ t'' ^ σ * G (z * t'' ^ (-α))) t') t =
      t ^ (σ - 2) *
        (σ * (σ - 1) * G (z * t ^ (-α)) -
          α * (z * t ^ (-α)) * (2 * σ - α - 1) * deriv G (z * t ^ (-α)) +
          α ^ 2 * (z * t ^ (-α)) ^ 2 * deriv (deriv G) (z * t ^ (-α))) := by
  let s : ℝ := z * t ^ (-α)
  let H : ℝ → ℝ := fun y ↦ σ * G y - α * y * deriv G y
  have hcont : ContinuousAt (fun t' : ℝ ↦ z * t' ^ (-α)) t :=
    continuousAt_const.mul (Real.continuousAt_rpow_const t (-α) (Or.inl ht.ne'))
  have hev_eq :
      (fun t' : ℝ ↦ deriv (fun t'' : ℝ ↦ t'' ^ σ * G (z * t'' ^ (-α))) t') =ᶠ[nhds t]
        fun t' : ℝ ↦ t' ^ (σ - 1) * H (z * t' ^ (-α)) := by
    filter_upwards [Ioi_mem_nhds ht, hcont.eventually hG_near] with t' ht' hGt'
    exact (hasDerivAt_rpow_mul_comp ht' hGt').deriv
  have hH_has : HasDerivAt H ((σ - α) * deriv G s - α * s * deriv (deriv G) s) s := by
    have h1 := hG_near.self_of_nhds.hasDerivAt.const_mul σ
    have hlin : HasDerivAt (fun y ↦ α * y) α s := by simpa using (hasDerivAt_id s).const_mul α
    have h2 : HasDerivAt (fun y ↦ α * y * deriv G y)
        (α * deriv G s + α * s * deriv (deriv G) s) s :=
      (hlin.mul hG2.hasDerivAt).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hwt2 := hasDerivAt_rpow_mul_comp (σ := σ - 1) ht hH_has.differentiableAt
  rw [hev_eq.deriv_eq, hwt2.deriv, hH_has.deriv, show t ^ (σ - 1 - 1) = t ^ (σ - 2) by ring_nf]
  dsimp only [H, s]; ring

private lemma exp_mul_add_log {t : ℝ} (ht : 0 < t) (a b y : ℝ) :
    Real.exp (a * (b * Real.log t + y)) = t ^ (a * b) * Real.exp (a * y) := by
  rw [mul_add, Real.exp_add, Real.rpow_def_of_pos ht, mul_comm (Real.log t) (a * b), mul_assoc]

end InvarianceAndHelpers

/-! ### 2. Reduction 1: Generator `X^(1)` in the Exponential Class -/
section Reduction1

/-- Reduced ODE system for the `X^(1)` similarity reduction in the exponential constitutive class.
-/
def RedOdeX1 (C₀ K₀ E₀ ν γ ρ β p q : ℝ) (F G : ℝ → ℝ) (s : ℝ) : Prop :=
  let α := (2 * q - p) / (p + q)
  let δ := 3 / (p + q)
  let σ := 3 * p / (p + q)
  let r := (2 * q - 4 * p) / 3
  C₀ * Real.exp (p * F s) * (δ - α * s * deriv F s) =
    K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s +
      γ * (σ * G s - α * s * deriv G s) ∧
  ρ * (σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
      α ^ 2 * s ^ 2 * deriv (deriv G) s) =
    E₀ * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s + β * deriv F s

theorem redOdeX1_def (C₀ K₀ E₀ ν γ ρ β p q : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    RedOdeX1 C₀ K₀ E₀ ν γ ρ β p q F G s ↔
      (let α := (2 * q - p) / (p + q); let δ := 3 / (p + q)
      let σ := 3 * p / (p + q); let r := (2 * q - 4 * p) / 3
      C₀ * Real.exp (p * F s) * (δ - α * s * deriv F s) =
        K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s +
          γ * (σ * G s - α * s * deriv G s) ∧
      ρ * (σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
          α ^ 2 * s ^ 2 * deriv (deriv G) s) =
        E₀ * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s + β * deriv F s) := Iff.rfl

theorem redOdeX1_iff (C₀ K₀ E₀ ν γ ρ β p q : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    RedOdeX1 C₀ K₀ E₀ ν γ ρ β p q F G s ↔
      (let α := (2 * q - p) / (p + q); let δ := 3 / (p + q)
      let σ := 3 * p / (p + q); let r := (2 * q - 4 * p) / 3
      C₀ * Real.exp (p * F s) * (δ - α * s * deriv F s) =
        K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s +
          γ * (σ * G s - α * s * deriv G s) ∧
      ρ * (σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
          α ^ 2 * s ^ 2 * deriv (deriv G) s) =
        E₀ * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s + β * deriv F s) := Iff.rfl

private lemma ansatzX1_u_deriv_t {p q z t : ℝ} {F : ℝ → ℝ} (ht : 0 < t)
    (hF : DifferentiableAt ℝ F (z * t ^ (-((2 * q - p) / (p + q))))) :
    let α := (2 * q - p) / (p + q)
    let δ := 3 / (p + q)
    HasDerivAt (fun t' ↦ δ * Real.log t' + F (z * t' ^ (-α)))
      (t⁻¹ * (δ - α * (z * t ^ (-α)) * deriv F (z * t ^ (-α)))) t := by
  intro α δ
  have hlog : HasDerivAt (fun t' ↦ δ * Real.log t') (δ * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_mul δ
  have hFs : HasDerivAt (fun t' ↦ F (z * t' ^ (-α)))
      (deriv F (z * t ^ (-α)) * (-α * (z * t ^ (-α)) / t)) t :=
    hF.hasDerivAt.comp t (hasDerivAt_sim_var ht)
  exact (hlog.add hFs).congr_deriv (by ring)

/-- The `X^(1)` similarity ansatz is invariant under the symmetry generator `vecX1 p q`. -/
theorem ansatzX1_invariant (p q z t : ℝ) (F G : ℝ → ℝ) (hpq : p + q ≠ 0) (ht : 0 < t)
    (hF : DifferentiableAt ℝ F (z * t ^ (-((2 * q - p) / (p + q)))))
    (hG : DifferentiableAt ℝ G (z * t ^ (-((2 * q - p) / (p + q))))) :
    let α := (2 * q - p) / (p + q)
    let δ := 3 / (p + q)
    let σ := 3 * p / (p + q)
    IsInvariantUnder (vecX1 p q)
      (fun z' t' ↦ δ * Real.log t' + F (z' * t' ^ (-α)))
      (fun z' t' ↦ t' ^ σ * G (z' * t' ^ (-α))) z t := by
  intro α δ σ
  rw [isInvariantUnder_iff]; dsimp only [vecX1_apply]
  have hc : t ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos ht (-α)).ne'
  have huz : deriv (fun z' ↦ δ * Real.log t + F (z' * t ^ (-α))) z =
      t ^ (-α) * deriv F (z * t ^ (-α)) := by
    rw [deriv_const_add_uncond, deriv_comp_mul_const_uncond F (t ^ (-α)) z hc]
  have hut := (ansatzX1_u_deriv_t ht hF).deriv
  have hwz : deriv (fun z' ↦ t ^ σ * G (z' * t ^ (-α))) z =
      t ^ σ * (t ^ (-α) * deriv G (z * t ^ (-α))) := by
    rw [deriv_const_mul_uncond, deriv_comp_mul_const_uncond G (t ^ (-α)) z hc]
  have hwt := (hasDerivAt_rpow_mul_comp (α := α) (σ := σ) ht hG).deriv
  have hsub : t ^ (σ - 1) * t = t ^ σ := by
    rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rw [huz, hut]; dsimp only [α, δ]; field_simp [hpq, ht.ne']; ring
  · rw [hwz, hwt]
    have hmul : t ^ σ * t ^ (-α) * (2 * q - p) / 3 * z * deriv G (z * t ^ (-α)) +
          (p + q) / 3 * (t ^ (σ - 1) * t) *
            (σ * G (z * t ^ (-α)) - α * (z * t ^ (-α)) * deriv G (z * t ^ (-α))) =
        p * (t ^ σ * G (z * t ^ (-α))) := by
      rw [hsub]; dsimp only [α, σ]; field_simp [hpq]; ring
    linarith [hmul]

/-- Exact equivalence between `SolvesThermoelasticDiv` for the `X^(1)` similarity ansatz and the
reduced ODE system `RedOdeX1` on `0 < z`, `0 < t` (Eq. (74)–(75)). -/
theorem solvesThermoelasticDiv_iff_redOdeX1
    {C₀ K₀ E₀ ν γ ρ β p q : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hpq : p + q ≠ 0) (hz : 0 < z) (ht : 0 < t)
    (hF1 : DifferentiableAt ℝ F (z * t ^ (-((2 * q - p) / (p + q)))))
    (hG_near : ∀ᶠ y in nhds (z * t ^ (-((2 * q - p) / (p + q)))), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z * t ^ (-((2 * q - p) / (p + q))))) :
    let α := (2 * q - p) / (p + q); let δ := 3 / (p + q)
    let σ := 3 * p / (p + q); let r := (2 * q - 4 * p) / 3
    let u := fun z' t' ↦ δ * Real.log t' + F (z' * t' ^ (-α))
    let w := fun z' t' ↦ t' ^ σ * G (z' * t' ^ (-α))
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β u w z t ↔
      RedOdeX1 C₀ K₀ E₀ ν γ ρ β p q F G (z * t ^ (-α)) := by
  intro α δ σ r u w
  let s : ℝ := z * t ^ (-α)
  have hG1 : DifferentiableAt ℝ G s := hG_near.self_of_nhds
  rw [solvesThermoelasticDiv_iff, redOdeX1_iff]
  dsimp only
  have hc_pos : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
  have hc_ne : t ^ (-α) ≠ 0 := hc_pos.ne'
  have hs_pos : 0 < s := mul_pos hz hc_pos
  have huz : ∀ z', deriv (fun z'' ↦ u z'' t) z' = t ^ (-α) * deriv F (z' * t ^ (-α)) := by
    intro z'; dsimp only [u]
    rw [deriv_const_add_uncond, deriv_comp_mul_const_uncond F (t ^ (-α)) z' hc_ne]
  have hwz : ∀ z', deriv (fun z'' ↦ w z'' t) z' = t ^ σ * (t ^ (-α) * deriv G (z' * t ^ (-α))) := by
    intro z'; dsimp only [w]
    rw [deriv_const_mul_uncond, deriv_comp_mul_const_uncond G (t ^ (-α)) z' hc_ne]
  have hut := (ansatzX1_u_deriv_t ht hF1).deriv
  have hwt := (hasDerivAt_rpow_mul_comp (α := α) (σ := σ) ht hG1).deriv
  have hwtt := deriv_deriv_rpow_mul_comp (α := α) (σ := σ) ht hG_near hG2
  have hflux1 :
      (z ^ ν)⁻¹ *
          deriv (fun z' ↦ expConstitutive K₀ q (u z' t) * z' ^ ν *
            deriv (fun z'' ↦ u z'' t) z') z =
        t ^ (σ - 1) * (K₀ * s ^ (-ν) *
          deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s) := by
    have hev_eq :
        (fun z' ↦ expConstitutive K₀ q (u z' t) * z' ^ ν * deriv (fun z'' ↦ u z'' t) z') =ᶠ[nhds z]
          fun z' ↦ (K₀ * t ^ (q * δ) * (t ^ (-α)) ^ (1 - ν)) *
            ((z' * t ^ (-α)) ^ ν * Real.exp (q * F (z' * t ^ (-α))) *
              deriv F (z' * t ^ (-α))) := by
      filter_upwards [Ioi_mem_nhds hz] with z' hz'
      rw [huz z', expConstitutive_apply]; dsimp only [u]
      rw [exp_mul_add_log ht, Real.mul_rpow hz'.le hc_pos.le]
      have hcpow : (t ^ (-α)) ^ (1 - ν) * (t ^ (-α)) ^ ν = t ^ (-α) := by
        rw [← Real.rpow_add hc_pos, sub_add_cancel, Real.rpow_one]
      calc K₀ * (t ^ (q * δ) * Real.exp (q * F (z' * t ^ (-α)))) * z' ^ ν *
            (t ^ (-α) * deriv F (z' * t ^ (-α)))
          = K₀ * t ^ (q * δ) * ((t ^ (-α)) ^ (1 - ν) * (t ^ (-α)) ^ ν) *
              (z' ^ ν * Real.exp (q * F (z' * t ^ (-α))) * deriv F (z' * t ^ (-α))) := by
            rw [hcpow]; ring
        _ = _ := by ring
    rw [hev_eq.deriv_eq, deriv_const_mul_uncond,
      deriv_comp_mul_const_uncond (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y)
        (t ^ (-α)) z hc_ne]
    have hpow_z : z ^ ν = s ^ ν * (t ^ (-α)) ^ (-ν) := by
      have hmul : s = z * t ^ (-α) := rfl
      rw [hmul, Real.mul_rpow hz.le hc_pos.le, mul_assoc, ← Real.rpow_add hc_pos, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have hcpow2 : (t ^ (-α)) ^ (1 - ν) * t ^ (-α) * ((t ^ (-α)) ^ (-ν))⁻¹ = t ^ (-2 * α) := by
      rw [← Real.rpow_mul ht.le (-α) (1 - ν), ← Real.rpow_mul ht.le (-α) (-ν),
        ← Real.rpow_add ht, ← div_eq_mul_inv, ← Real.rpow_sub ht]; congr 1; ring
    have htexp : t ^ (q * δ) * t ^ (-2 * α) = t ^ (σ - 1) := by
      rw [← Real.rpow_add ht]; congr 1; dsimp only [α, δ, σ]; field_simp [hpq]; ring
    rw [hpow_z, mul_inv, ← Real.rpow_neg hs_pos.le ν]
    calc s ^ (-ν) * ((t ^ (-α)) ^ (-ν))⁻¹ * (K₀ * t ^ (q * δ) * (t ^ (-α)) ^ (1 - ν) *
            (t ^ (-α) * deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s))
        = (t ^ (q * δ) * ((t ^ (-α)) ^ (1 - ν) * t ^ (-α) * ((t ^ (-α)) ^ (-ν))⁻¹)) *
            (K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s) := by ring
      _ = _ := by rw [hcpow2, htexp]
  have hflux2 :
      deriv (fun z' ↦ expConstitutive E₀ r (u z' t) * deriv (fun z'' ↦ w z'' t) z') z =
        t ^ (σ - 2) * (E₀ * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s) := by
    have hev_eq :
        (fun z' ↦ expConstitutive E₀ r (u z' t) * deriv (fun z'' ↦ w z'' t) z') =ᶠ[nhds z]
          fun z' ↦ (E₀ * t ^ (r * δ) * t ^ σ * t ^ (-α)) *
            (Real.exp (r * F (z' * t ^ (-α))) * deriv G (z' * t ^ (-α))) := by
      refine Filter.Eventually.of_forall fun z' ↦ ?_
      dsimp only; rw [hwz z', expConstitutive_apply]; dsimp only [u]; rw [exp_mul_add_log ht]; ring
    rw [hev_eq.deriv_eq, deriv_const_mul_uncond,
      deriv_comp_mul_const_uncond (fun y ↦ Real.exp (r * F y) * deriv G y) (t ^ (-α)) z hc_ne]
    have htexp : t ^ (r * δ) * t ^ σ * t ^ (-α) * t ^ (-α) = t ^ (σ - 2) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; dsimp only [α, δ, σ, r]; field_simp [hpq]; ring
    calc E₀ * t ^ (r * δ) * t ^ σ * t ^ (-α) *
          (t ^ (-α) * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s)
        = (t ^ (r * δ) * t ^ σ * t ^ (-α) * t ^ (-α)) *
            (E₀ * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s) := by ring
      _ = _ := by rw [htexp]
  refine and_congr ?_ ?_
  · rw [expConstitutive_apply, hut, hwt, hflux1]
    have hlog_u : Real.exp (p * u z t) = t ^ σ * Real.exp (p * F s) := by
      dsimp only [u]; rw [exp_mul_add_log ht]
      have hpδ : p * δ = σ := by dsimp only [δ, σ]; ring
      rw [hpδ]
    have hts : t ^ σ * t⁻¹ = t ^ (σ - 1) := by rw [Real.rpow_sub ht, Real.rpow_one]; ring
    have hlhs : C₀ * Real.exp (p * u z t) * (t⁻¹ * (δ - α * s * deriv F s)) =
        t ^ (σ - 1) * (C₀ * Real.exp (p * F s) * (δ - α * s * deriv F s)) := by
      rw [hlog_u, ← hts]; ring
    have hrhs : t ^ (σ - 1) * (K₀ * s ^ (-ν) *
          deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s) +
        γ * (t ^ (σ - 1) * (σ * G s - α * s * deriv G s)) =
        t ^ (σ - 1) * (K₀ * s ^ (-ν) *
          deriv (fun y ↦ y ^ ν * Real.exp (q * F y) * deriv F y) s +
            γ * (σ * G s - α * s * deriv G s)) := by ring
    rw [hlhs, hrhs]
    exact ⟨mul_left_cancel₀ (Real.rpow_pos_of_pos ht (σ - 1)).ne', congrArg _⟩
  · rw [hwtt, hflux2, huz z]
    have hta_exp : t ^ (-α) = t ^ (σ - 2) := by
      congr 1; dsimp only [α, σ]; field_simp [hpq]; ring
    have hlhs : ρ * (t ^ (σ - 2) *
        (σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
          α ^ 2 * s ^ 2 * deriv (deriv G) s)) =
        t ^ (σ - 2) * (ρ * (σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
          α ^ 2 * s ^ 2 * deriv (deriv G) s)) := by ring
    have hrhs : t ^ (σ - 2) * (E₀ * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s) +
        β * (t ^ (-α) * deriv F s) =
        t ^ (σ - 2) *
          (E₀ * deriv (fun y ↦ Real.exp (r * F y) * deriv G y) s + β * deriv F s) := by
      rw [hta_exp]; ring
    rw [hlhs, hrhs]
    exact ⟨mul_left_cancel₀ (Real.rpow_pos_of_pos ht (σ - 2)).ne', congrArg _⟩

/-- Exact equivalence between `SolvesThermoelastic` for the `X^(1)` similarity ansatz and the
reduced ODE system `RedOdeX1` on `0 < z`, `0 < t` (Eq. (74)–(75)). -/
theorem solvesThermoelastic_iff_redOdeX1
    {C₀ K₀ E₀ ν γ ρ β p q : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hpq : p + q ≠ 0) (hz : 0 < z) (ht : 0 < t)
    (hF1 : DifferentiableAt ℝ F (z * t ^ (-((2 * q - p) / (p + q)))))
    (hF2 : DifferentiableAt ℝ (deriv F) (z * t ^ (-((2 * q - p) / (p + q)))))
    (hG_near : ∀ᶠ y in nhds (z * t ^ (-((2 * q - p) / (p + q)))), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z * t ^ (-((2 * q - p) / (p + q))))) :
    let α := (2 * q - p) / (p + q); let δ := 3 / (p + q)
    let σ := 3 * p / (p + q); let r := (2 * q - 4 * p) / 3
    let u := fun z' t' ↦ δ * Real.log t' + F (z' * t' ^ (-α))
    let w := fun z' t' ↦ t' ^ σ * G (z' * t' ^ (-α))
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β u w z t ↔
      RedOdeX1 C₀ K₀ E₀ ν γ ρ β p q F G (z * t ^ (-α)) := by
  intro α δ σ r u w
  have hc_ne : t ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos ht (-α)).ne'
  have hlin : DifferentiableAt ℝ (fun z' ↦ z' * t ^ (-α)) z := differentiableAt_id.mul_const _
  have hu_z : DifferentiableAt ℝ (fun z' ↦ u z' t) z :=
    (differentiableAt_const _).add (hF1.comp z hlin)
  have hu_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') =
        fun z' ↦ t ^ (-α) * deriv F (z' * t ^ (-α)) := by
      ext z'; dsimp only [u]
      rw [deriv_const_add_uncond, deriv_comp_mul_const_uncond F (t ^ (-α)) z' hc_ne]
    rw [heq]; exact (hF2.comp z hlin).const_mul (t ^ (-α))
  have hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') =
        fun z' ↦ t ^ σ * (t ^ (-α) * deriv G (z' * t ^ (-α))) := by
      ext z'; dsimp only [w]
      rw [deriv_const_mul_uncond, deriv_comp_mul_const_uncond G (t ^ (-α)) z' hc_ne]
    rw [heq]; exact ((hG2.comp z hlin).const_mul (t ^ (-α))).const_mul (t ^ σ)
  exact (solvesThermoelasticDiv_iff_solvesThermoelastic hz
    (differentiable_expConstitutive K₀ q _) (differentiable_expConstitutive E₀ r _)
    hu_z hu_zz hw_zz).symm.trans
    (solvesThermoelasticDiv_iff_redOdeX1 hpq hz ht hF1 hG_near hG2)

/-- Solutions `(F, G)` of `RedOdeX1` reconstruct exact solutions of `SolvesThermoelasticDiv`
on `0 < z`, `0 < t`. -/
theorem redOdeX1_implies_solvesThermoelasticDiv
    {C₀ K₀ E₀ ν γ ρ β p q : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hpq : p + q ≠ 0) (hz : 0 < z) (ht : 0 < t)
    (hF1 : DifferentiableAt ℝ F (z * t ^ (-((2 * q - p) / (p + q)))))
    (hG_near : ∀ᶠ y in nhds (z * t ^ (-((2 * q - p) / (p + q)))), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z * t ^ (-((2 * q - p) / (p + q)))))
    (hode : RedOdeX1 C₀ K₀ E₀ ν γ ρ β p q F G (z * t ^ (-((2 * q - p) / (p + q))))) :
    let α := (2 * q - p) / (p + q); let δ := 3 / (p + q)
    let σ := 3 * p / (p + q); let r := (2 * q - 4 * p) / 3
    let u := fun z' t' ↦ δ * Real.log t' + F (z' * t' ^ (-α))
    let w := fun z' t' ↦ t' ^ σ * G (z' * t' ^ (-α))
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β u w z t :=
  (solvesThermoelasticDiv_iff_redOdeX1 hpq hz ht hF1 hG_near hG2).mpr hode

/-- Solutions `(F, G)` of `RedOdeX1` reconstruct exact solutions of `SolvesThermoelastic`
on `0 < z`, `0 < t`. -/
theorem redOdeX1_implies_solvesThermoelastic
    {C₀ K₀ E₀ ν γ ρ β p q : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hpq : p + q ≠ 0) (hz : 0 < z) (ht : 0 < t)
    (hF1 : DifferentiableAt ℝ F (z * t ^ (-((2 * q - p) / (p + q)))))
    (hF2 : DifferentiableAt ℝ (deriv F) (z * t ^ (-((2 * q - p) / (p + q)))))
    (hG_near : ∀ᶠ y in nhds (z * t ^ (-((2 * q - p) / (p + q)))), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z * t ^ (-((2 * q - p) / (p + q)))))
    (hode : RedOdeX1 C₀ K₀ E₀ ν γ ρ β p q F G (z * t ^ (-((2 * q - p) / (p + q))))) :
    let α := (2 * q - p) / (p + q); let δ := 3 / (p + q)
    let σ := 3 * p / (p + q); let r := (2 * q - 4 * p) / 3
    let u := fun z' t' ↦ δ * Real.log t' + F (z' * t' ^ (-α))
    let w := fun z' t' ↦ t' ^ σ * G (z' * t' ^ (-α))
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β u w z t :=
  (solvesThermoelastic_iff_redOdeX1 hpq hz ht hF1 hF2 hG_near hG2).mpr hode

end Reduction1

/-! ### 3. Reduction 2: Generator `∂_t + ε ∂_w` (General and Exponential Classes) -/
section Reduction2

/-- Reduced ODE system for the `∂_t + ε ∂_w` reduction with general constitutive laws `(K, E)`.
-/
def RedOdeTw (K E : ℝ → ℝ) (ν γ β ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) : Prop :=
  (z ^ ν)⁻¹ * deriv (fun z' ↦ K (F z') * z' ^ ν * deriv F z') z + γ * ε = 0 ∧
  deriv (fun z' ↦ E (F z') * deriv G z') z + β * deriv F z = 0

theorem redOdeTw_def (K E : ℝ → ℝ) (ν γ β ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTw K E ν γ β ε F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K (F z') * z' ^ ν * deriv F z') z + γ * ε = 0 ∧
      deriv (fun z' ↦ E (F z') * deriv G z') z + β * deriv F z = 0) :=
  Iff.rfl

theorem redOdeTw_iff (K E : ℝ → ℝ) (ν γ β ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTw K E ν γ β ε F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K (F z') * z' ^ ν * deriv F z') z + γ * ε = 0 ∧
      deriv (fun z' ↦ E (F z') * deriv G z') z + β * deriv F z = 0) :=
  Iff.rfl

/-- Exponential constitutive specialization of `RedOdeTw`. -/
@[expose] def RedOdeTwExp (K₀ E₀ ν γ β q r ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) : Prop :=
  (z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * Real.exp (q * F z') * z' ^ ν * deriv F z') z + γ * ε = 0 ∧
  deriv (fun z' ↦ E₀ * Real.exp (r * F z') * deriv G z') z + β * deriv F z = 0

theorem redOdeTwExp_def (K₀ E₀ ν γ β q r ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwExp K₀ E₀ ν γ β q r ε F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * Real.exp (q * F z') * z' ^ ν * deriv F z') z +
          γ * ε = 0 ∧
      deriv (fun z' ↦ E₀ * Real.exp (r * F z') * deriv G z') z + β * deriv F z = 0) :=
  Iff.rfl

theorem redOdeTwExp_iff (K₀ E₀ ν γ β q r ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwExp K₀ E₀ ν γ β q r ε F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * Real.exp (q * F z') * z' ^ ν * deriv F z') z +
          γ * ε = 0 ∧
      deriv (fun z' ↦ E₀ * Real.exp (r * F z') * deriv G z') z + β * deriv F z = 0) :=
  Iff.rfl

theorem redOdeTwExp_iff_redOdeTw (K₀ E₀ ν γ β q r ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwExp K₀ E₀ ν γ β q r ε F G z ↔
      RedOdeTw (expConstitutive K₀ q) (expConstitutive E₀ r) ν γ β ε F G z := by
  simp only [redOdeTwExp_iff, redOdeTw_iff, expConstitutive_apply]

/-- The `∂_t + ε ∂_w` similarity ansatz is invariant under `vecT + ε • vecW`. -/
theorem ansatzTw_invariant (ε z t : ℝ) (F G : ℝ → ℝ) :
    IsInvariantUnder (fun x ↦ vecT x + ε • vecW x)
      (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  rw [isInvariantUnder_iff]
  dsimp only [vecT_apply, vecW_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hwt : HasDerivAt (fun t' ↦ ε * t' + G z) ε t := by
    have h1 := ((hasDerivAt_id t).const_mul ε).add (hasDerivAt_const t (G z))
    refine h1.congr_deriv ?_; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, deriv_const', hwt.deriv]
  constructor <;> ring

/-- Exact equivalence between `SolvesThermoelasticDiv` for the `∂_t + ε ∂_w` travelling-wave
ansatz and `RedOdeTw` for all `(z, t)` (Eq. (76)–(77)). -/
theorem solvesThermoelasticDiv_iff_redOdeTw
    {C K E : ℝ → ℝ} {ν γ ρ β ε z t : ℝ} {F G : ℝ → ℝ} :
    SolvesThermoelasticDiv C K E ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTw K E ν γ β ε F G z := by
  rw [solvesThermoelasticDiv_iff, redOdeTw_iff]
  have hwt : deriv (fun t' ↦ ε * t' + G z) t = ε :=
    (((hasDerivAt_id t).const_mul ε).add (hasDerivAt_const t (G z))).congr_deriv (by ring) |>.deriv
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ ε * t'' + G z) t') t = 0 := by
    have heq : (fun t' ↦ deriv (fun t'' ↦ ε * t'' + G z) t') = fun _ ↦ ε := by
      ext t'
      exact (((hasDerivAt_id t').const_mul ε).add (hasDerivAt_const t' (G z))).congr_deriv
        (by ring) |>.deriv
    rw [heq, deriv_const']
  have hwz : ∀ z', deriv (fun z'' ↦ ε * t + G z'') z' = deriv G z' :=
    fun z' ↦ deriv_const_add_uncond (ε * t) G z'
  refine and_congr ?_ ?_
  · rw [deriv_const', mul_zero, hwt, eq_comm]
  · rw [hwtt, mul_zero]; simp only [hwz, eq_comm]

/-- Exact equivalence between `SolvesThermoelastic` for the `∂_t + ε ∂_w` travelling-wave ansatz
and `RedOdeTw` on `0 < z`. -/
theorem solvesThermoelastic_iff_redOdeTw
    {C K E : ℝ → ℝ} {ν γ ρ β ε z t : ℝ} {F G : ℝ → ℝ}
    (hz : 0 < z) (hK : DifferentiableAt ℝ K (F z)) (hE : DifferentiableAt ℝ E (F z))
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z) :
    SolvesThermoelastic C K E ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTw K E ν γ β ε F G z := by
  have hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ ε * t + G z'') z') z := by
    rwa [show (fun z' ↦ deriv (fun z'' ↦ ε * t + G z'') z') = deriv G from
      funext fun z' ↦ deriv_const_add_uncond (ε * t) G z']
  exact (solvesThermoelasticDiv_iff_solvesThermoelastic hz hK hE hF1 hF2 hw_zz).symm.trans
    solvesThermoelasticDiv_iff_redOdeTw

/-- Planar (`ν = 0`) equivalence between `SolvesThermoelastic` for the `∂_t + ε ∂_w` ansatz and
`RedOdeTw` for arbitrary `z : ℝ`. -/
theorem solvesThermoelastic_iff_redOdeTw_nu_zero
    {C K E : ℝ → ℝ} {γ ρ β ε z t : ℝ} {F G : ℝ → ℝ}
    (hK : DifferentiableAt ℝ K (F z)) (hE : DifferentiableAt ℝ E (F z))
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z) :
    SolvesThermoelastic C K E 0 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTw K E 0 γ β ε F G z := by
  have hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ ε * t + G z'') z') z := by
    rwa [show (fun z' ↦ deriv (fun z'' ↦ ε * t + G z'') z') = deriv G from
      funext fun z' ↦ deriv_const_add_uncond (ε * t) G z']
  exact (solvesThermoelasticDiv_iff_solvesThermoelastic_nu_zero hK hE hF1 hF2 hw_zz).symm.trans
    solvesThermoelasticDiv_iff_redOdeTw

/-- Exponential specialization of `solvesThermoelasticDiv_iff_redOdeTw`
(Eq. (78)–(79)). -/
theorem solvesThermoelasticDiv_iff_redOdeTwExp
    {C₀ K₀ E₀ ν γ ρ β p q r ε z t : ℝ} {F G : ℝ → ℝ} :
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTwExp K₀ E₀ ν γ β q r ε F G z :=
  solvesThermoelasticDiv_iff_redOdeTw.trans (redOdeTwExp_iff_redOdeTw K₀ E₀ ν γ β q r ε F G z).symm

/-- Exponential specialization of `solvesThermoelastic_iff_redOdeTw` on `0 < z`. -/
theorem solvesThermoelastic_iff_redOdeTwExp
    {C₀ K₀ E₀ ν γ ρ β p q r ε z t : ℝ} {F G : ℝ → ℝ}
    (hz : 0 < z) (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z) :
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTwExp K₀ E₀ ν γ β q r ε F G z :=
  (solvesThermoelastic_iff_redOdeTw hz (differentiable_expConstitutive K₀ q _)
    (differentiable_expConstitutive E₀ r _) hF1 hF2 hG2).trans
    (redOdeTwExp_iff_redOdeTw K₀ E₀ ν γ β q r ε F G z).symm

/-- Planar (`ν = 0`) exponential specialization of `solvesThermoelastic_iff_redOdeTw` for
arbitrary `z : ℝ`. -/
theorem solvesThermoelastic_iff_redOdeTwExp_nu_zero
    {C₀ K₀ E₀ γ ρ β p q r ε z t : ℝ} {F G : ℝ → ℝ}
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z) :
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      0 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTwExp K₀ E₀ 0 γ β q r ε F G z :=
  (solvesThermoelastic_iff_redOdeTw_nu_zero (differentiable_expConstitutive K₀ q _)
    (differentiable_expConstitutive E₀ r _) hF1 hF2 hG2).trans
    (redOdeTwExp_iff_redOdeTw K₀ E₀ 0 γ β q r ε F G z).symm

/-- Solutions `(F, G)` of `RedOdeTw` reconstruct solutions of `SolvesThermoelasticDiv` for all
`(z, t)`. -/
theorem redOdeTw_implies_solvesThermoelasticDiv
    {C K E : ℝ → ℝ} {ν γ ρ β ε z t : ℝ} {F G : ℝ → ℝ}
    (hode : RedOdeTw K E ν γ β ε F G z) :
    SolvesThermoelasticDiv C K E ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  solvesThermoelasticDiv_iff_redOdeTw.mpr hode

/-- Solutions `(F, G)` of `RedOdeTw` reconstruct solutions of `SolvesThermoelastic` on `0 < z`. -/
theorem redOdeTw_implies_solvesThermoelastic
    {C K E : ℝ → ℝ} {ν γ ρ β ε z t : ℝ} {F G : ℝ → ℝ}
    (hz : 0 < z) (hK : DifferentiableAt ℝ K (F z)) (hE : DifferentiableAt ℝ E (F z))
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z)
    (hode : RedOdeTw K E ν γ β ε F G z) :
    SolvesThermoelastic C K E ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTw hz hK hE hF1 hF2 hG2).mpr hode

/-- Planar (`ν = 0`) version of `redOdeTw_implies_solvesThermoelastic` for arbitrary `z : ℝ`. -/
theorem redOdeTw_implies_solvesThermoelastic_nu_zero
    {C K E : ℝ → ℝ} {γ ρ β ε z t : ℝ} {F G : ℝ → ℝ}
    (hK : DifferentiableAt ℝ K (F z)) (hE : DifferentiableAt ℝ E (F z))
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z)
    (hode : RedOdeTw K E 0 γ β ε F G z) :
    SolvesThermoelastic C K E 0 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTw_nu_zero hK hE hF1 hF2 hG2).mpr hode

/-- Exponential specialization of `redOdeTw_implies_solvesThermoelasticDiv`. -/
theorem redOdeTwExp_implies_solvesThermoelasticDiv
    {C₀ K₀ E₀ ν γ ρ β p q r ε z t : ℝ} {F G : ℝ → ℝ}
    (hode : RedOdeTwExp K₀ E₀ ν γ β q r ε F G z) :
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  solvesThermoelasticDiv_iff_redOdeTwExp.mpr hode

/-- Exponential specialization of `redOdeTw_implies_solvesThermoelastic` on `0 < z`. -/
theorem redOdeTwExp_implies_solvesThermoelastic
    {C₀ K₀ E₀ ν γ ρ β p q r ε z t : ℝ} {F G : ℝ → ℝ}
    (hz : 0 < z) (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z)
    (hode : RedOdeTwExp K₀ E₀ ν γ β q r ε F G z) :
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwExp hz hF1 hF2 hG2).mpr hode

/-- Planar (`ν = 0`) exponential specialization of `redOdeTw_implies_solvesThermoelastic` for
arbitrary `z : ℝ`. -/
theorem redOdeTwExp_implies_solvesThermoelastic_nu_zero
    {C₀ K₀ E₀ γ ρ β p q r ε z t : ℝ} {F G : ℝ → ℝ}
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z)
    (hode : RedOdeTwExp K₀ E₀ 0 γ β q r ε F G z) :
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      0 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwExp_nu_zero hF1 hF2 hG2).mpr hode

end Reduction2

end Papers.arxiv_2607_02534
