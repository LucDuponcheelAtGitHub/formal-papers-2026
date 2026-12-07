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

public import Papers.arxiv_2607_02534.GroupClassificationKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Product-Domain Reduction of the Determining System

Reduces smooth solutions `V : SmoothVecField4` of `SolvesDetSystemOn` on any open connected
product domain `Ωz × ℝ × Ωu × ℝ` into the reduced coordinate functions `(ξ, τ, η, a, B)`
(`ReducedDeterminingSystem`), encoding Eq. (10),
Eq. (12), Eq. (15), Eq. (23),
Eq. (18), Eq. (17), Eq. (19), and
Eq. (20) from Section 2 of Manjit Singh and Radhika (`arXiv:2607.02534v1`),
together with the shared linearity, radial-constant, and affine-`B` reduction lemmas.

## Main declarations

* `Papers.arxiv_2607_02534.ReducedDeterminingSystem`, `reducedDeterminingSystem_def`,
  `reducedDeterminingSystem_iff`.
* `Papers.arxiv_2607_02534.exists_reducedDeterminingSystem`, `diff_deriv`, `diff_deriv2`,
  `eqOn_const_of_deriv_eq_zero`, `eqOn_affine_of_deriv_eq_const`.
* `Papers.arxiv_2607_02534.reduced_tau_linear`, `reduced_xi_radial_const`,
  `reduced_B_affine_of_eta_const_zt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open scoped ContDiff

/-! ### 1. Calculus Helpers and `ReducedDeterminingSystem` Predicate -/
section ReductionHelpers

lemma contDiff_vec4_z (t u w : ℝ) : ContDiff ℝ ⊤ (fun z' : ℝ ↦ ![z', t, u, w]) :=
  contDiff_pi.mpr fun j ↦ by fin_cases j <;> first | exact contDiff_id | exact contDiff_const
lemma contDiff_vec4_t (z u w : ℝ) : ContDiff ℝ ⊤ (fun t' : ℝ ↦ ![z, t', u, w]) :=
  contDiff_pi.mpr fun j ↦ by fin_cases j <;> first | exact contDiff_id | exact contDiff_const
lemma contDiff_vec4_u (z t w : ℝ) : ContDiff ℝ ⊤ (fun u' : ℝ ↦ ![z, t, u', w]) :=
  contDiff_pi.mpr fun j ↦ by fin_cases j <;> first | exact contDiff_id | exact contDiff_const
lemma contDiff_vec4_w (z t u : ℝ) : ContDiff ℝ ⊤ (fun w' : ℝ ↦ ![z, t, u, w']) :=
  contDiff_pi.mpr fun j ↦ by fin_cases j <;> first | exact contDiff_id | exact contDiff_const

lemma diff_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : Differentiable ℝ (deriv f) := by
  simpa using diff_iter_deriv 1 hf
lemma diff_deriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Differentiable ℝ (deriv (deriv f)) := by simpa using diff_iter_deriv 2 hf

lemma eqOn_const_of_deriv_eq_zero {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hd : ∀ x ∈ Ω, deriv f x = 0)
    {x x₀ : ℝ} (hx : x ∈ Ω) (hx₀ : x₀ ∈ Ω) : f x = f x₀ :=
  IsOpen.is_const_of_deriv_eq_zero hΩ hΩc hf.differentiableOn hd hx hx₀

lemma eqOn_affine_of_deriv_eq_const {Ω : Set ℝ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ} (hd : ∀ x ∈ Ω, deriv f x = c)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ω) : ∃ b : ℝ, ∀ x ∈ Ω, f x = c * x + b := by
  refine ⟨f x₀ - c * x₀, fun x hx ↦ ?_⟩
  have hg : Differentiable ℝ (fun y ↦ f y - c * y) := hf.sub (differentiable_id.const_mul c)
  have hgd : ∀ y ∈ Ω, deriv (fun s ↦ f s - c * s) y = 0 := fun y hy ↦ by
    have h1 := ((hf y).hasDerivAt.fun_sub ((hasDerivAt_id y).const_mul c)).congr_deriv
      (show deriv f y - c * 1 = deriv f y - c from by ring)
    change HasDerivAt (fun s ↦ f s - c * s) (deriv f y - c) y at h1
    rw [h1.deriv, hd y hy, sub_self]
  linarith [eqOn_const_of_deriv_eq_zero hΩ hΩc hg hgd hx hx₀]

/-- Reduced determining-system predicate on a product domain `Ωz × ℝ × Ωu × ℝ`:
`V` takes the reduced coordinate form `(ξ(z), τ(t), η(z, t, u), (1/2 τ'(t) + a(z)) w + B(z, t))`
(Eq. (10)) and satisfies Eq. (12),
Eq. (15), Eq. (23), Eq. (18),
Eq. (17), Eq. (19), and Eq. (20). -/
@[expose] def ReducedDeterminingSystem (Ωz Ωu : Set ℝ) (C K E : ℝ → ℝ) (ν γ ρ β : ℝ)
    (V : SmoothVecField4) (ξ τ a : ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ ξ ∧
  ContDiff ℝ ⊤ τ ∧
  ContDiff ℝ ⊤ a ∧
  (∀ z t, ContDiff ℝ ⊤ (fun u' ↦ η z t u')) ∧
  (∀ t, ContDiff ℝ ⊤ (fun z' ↦ B z' t)) ∧
  (∀ z, ContDiff ℝ ⊤ (fun t' ↦ B z t')) ∧
  (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 0 = ξ (x 0)) ∧
  (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 1 = τ (x 1)) ∧
  (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 2 = η (x 0) (x 1) (x 2)) ∧
  (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu →
    V x 3 = (1 / 2 * deriv τ (x 1) + a (x 0)) * x 3 + B (x 0) (x 1)) ∧
  (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
    η z t u * deriv C u / C u + deriv (fun u' ↦ η z t u') u = 1 / 2 * deriv τ t + a z) ∧
  (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
    K u * η z t u * deriv C u / C u + 2 * K u * deriv ξ z - deriv τ t * K u -
      η z t u * deriv K u = 0) ∧
  (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu, ∀ w,
    deriv (fun t' ↦ η z t' u) t * C u - deriv (fun z' ↦ η z' t u) z * ν * K u / z -
      (1 / 2 * deriv (deriv τ) t * w + deriv (fun t' ↦ B z t') t) * γ -
      deriv (fun z' ↦ deriv (fun z'' ↦ η z'' t u) z') z * K u = 0) ∧
  (∀ z ∈ Ωz, z ≠ 0 → ∀ t, ∀ u ∈ Ωu, K u ≠ 0 →
    deriv (deriv ξ) z - 2 * deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z -
      2 * deriv (fun z' ↦ η z' t u) z * (deriv K u / K u) +
      ν * (ξ z - z * deriv ξ z) / z ^ 2 = 0) ∧
  (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
    E u * deriv (deriv ξ) z - 2 * E u * deriv a z -
      deriv (fun z' ↦ η z' t u) z * deriv E u = 0) ∧
  (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
    2 * E u * deriv ξ z - 2 * E u * deriv τ t - η z t u * deriv E u = 0) ∧
  (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
    deriv (fun t' ↦ deriv (fun t'' ↦ B z t'') t') t * ρ -
      deriv (fun z' ↦ deriv (fun z'' ↦ B z'' t) z') z * E u -
      deriv (fun z' ↦ η z' t u) z * β = 0) ∧
  (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
    (deriv ξ z - deriv (fun u' ↦ η z t u') u - 3 / 2 * deriv τ t + a z) * β -
      deriv (fun z' ↦ B z' t) z * deriv E u = 0) ∧
  (∀ z ∈ Ωz, ∀ u ∈ Ωu, deriv a z * deriv E u = 0)

theorem reducedDeterminingSystem_def (Ωz Ωu : Set ℝ) (C K E : ℝ → ℝ) (ν γ ρ β : ℝ)
    (V : SmoothVecField4) (ξ τ a : ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ) :
    ReducedDeterminingSystem Ωz Ωu C K E ν γ ρ β V ξ τ a η B ↔
      (ContDiff ℝ ⊤ ξ ∧
      ContDiff ℝ ⊤ τ ∧
      ContDiff ℝ ⊤ a ∧
      (∀ z t, ContDiff ℝ ⊤ (fun u' ↦ η z t u')) ∧
      (∀ t, ContDiff ℝ ⊤ (fun z' ↦ B z' t)) ∧
      (∀ z, ContDiff ℝ ⊤ (fun t' ↦ B z t')) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 0 = ξ (x 0)) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 1 = τ (x 1)) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 2 = η (x 0) (x 1) (x 2)) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu →
        V x 3 = (1 / 2 * deriv τ (x 1) + a (x 0)) * x 3 + B (x 0) (x 1)) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        η z t u * deriv C u / C u + deriv (fun u' ↦ η z t u') u = 1 / 2 * deriv τ t + a z) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        K u * η z t u * deriv C u / C u + 2 * K u * deriv ξ z - deriv τ t * K u -
          η z t u * deriv K u = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu, ∀ w,
        deriv (fun t' ↦ η z t' u) t * C u - deriv (fun z' ↦ η z' t u) z * ν * K u / z -
          (1 / 2 * deriv (deriv τ) t * w + deriv (fun t' ↦ B z t') t) * γ -
          deriv (fun z' ↦ deriv (fun z'' ↦ η z'' t u) z') z * K u = 0) ∧
      (∀ z ∈ Ωz, z ≠ 0 → ∀ t, ∀ u ∈ Ωu, K u ≠ 0 →
        deriv (deriv ξ) z - 2 * deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z -
          2 * deriv (fun z' ↦ η z' t u) z * (deriv K u / K u) +
          ν * (ξ z - z * deriv ξ z) / z ^ 2 = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        E u * deriv (deriv ξ) z - 2 * E u * deriv a z -
          deriv (fun z' ↦ η z' t u) z * deriv E u = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        2 * E u * deriv ξ z - 2 * E u * deriv τ t - η z t u * deriv E u = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        deriv (fun t' ↦ deriv (fun t'' ↦ B z t'') t') t * ρ -
          deriv (fun z' ↦ deriv (fun z'' ↦ B z'' t) z') z * E u -
          deriv (fun z' ↦ η z' t u) z * β = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        (deriv ξ z - deriv (fun u' ↦ η z t u') u - 3 / 2 * deriv τ t + a z) * β -
          deriv (fun z' ↦ B z' t) z * deriv E u = 0) ∧
      (∀ z ∈ Ωz, ∀ u ∈ Ωu, deriv a z * deriv E u = 0)) := Iff.rfl

theorem reducedDeterminingSystem_iff (Ωz Ωu : Set ℝ) (C K E : ℝ → ℝ) (ν γ ρ β : ℝ)
    (V : SmoothVecField4) (ξ τ a : ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ) :
    ReducedDeterminingSystem Ωz Ωu C K E ν γ ρ β V ξ τ a η B ↔
      (ContDiff ℝ ⊤ ξ ∧
      ContDiff ℝ ⊤ τ ∧
      ContDiff ℝ ⊤ a ∧
      (∀ z t, ContDiff ℝ ⊤ (fun u' ↦ η z t u')) ∧
      (∀ t, ContDiff ℝ ⊤ (fun z' ↦ B z' t)) ∧
      (∀ z, ContDiff ℝ ⊤ (fun t' ↦ B z t')) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 0 = ξ (x 0)) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 1 = τ (x 1)) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 2 = η (x 0) (x 1) (x 2)) ∧
      (∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu →
        V x 3 = (1 / 2 * deriv τ (x 1) + a (x 0)) * x 3 + B (x 0) (x 1)) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        η z t u * deriv C u / C u + deriv (fun u' ↦ η z t u') u = 1 / 2 * deriv τ t + a z) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        K u * η z t u * deriv C u / C u + 2 * K u * deriv ξ z - deriv τ t * K u -
          η z t u * deriv K u = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu, ∀ w,
        deriv (fun t' ↦ η z t' u) t * C u - deriv (fun z' ↦ η z' t u) z * ν * K u / z -
          (1 / 2 * deriv (deriv τ) t * w + deriv (fun t' ↦ B z t') t) * γ -
          deriv (fun z' ↦ deriv (fun z'' ↦ η z'' t u) z') z * K u = 0) ∧
      (∀ z ∈ Ωz, z ≠ 0 → ∀ t, ∀ u ∈ Ωu, K u ≠ 0 →
        deriv (deriv ξ) z - 2 * deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z -
          2 * deriv (fun z' ↦ η z' t u) z * (deriv K u / K u) +
          ν * (ξ z - z * deriv ξ z) / z ^ 2 = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        E u * deriv (deriv ξ) z - 2 * E u * deriv a z -
          deriv (fun z' ↦ η z' t u) z * deriv E u = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        2 * E u * deriv ξ z - 2 * E u * deriv τ t - η z t u * deriv E u = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        deriv (fun t' ↦ deriv (fun t'' ↦ B z t'') t') t * ρ -
          deriv (fun z' ↦ deriv (fun z'' ↦ B z'' t) z') z * E u -
          deriv (fun z' ↦ η z' t u) z * β = 0) ∧
      (∀ z ∈ Ωz, ∀ t, ∀ u ∈ Ωu,
        (deriv ξ z - deriv (fun u' ↦ η z t u') u - 3 / 2 * deriv τ t + a z) * β -
          deriv (fun z' ↦ B z' t) z * deriv E u = 0) ∧
      (∀ z ∈ Ωz, ∀ u ∈ Ωu, deriv a z * deriv E u = 0)) := Iff.rfl

private lemma deriv_z_pderiv4 {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) (z t u w : ℝ) :
    deriv (fun z' ↦ G ![z', t, u, w]) z = pderiv4 0 G ![z, t, u, w] := by
  simpa [pdZ_apply] using (pd_pderiv4 hG z t u w).1
private lemma deriv_t_pderiv4 {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) (z t u w : ℝ) :
    deriv (fun t' ↦ G ![z, t', u, w]) t = pderiv4 1 G ![z, t, u, w] := by
  simpa [pdT_apply] using (pd_pderiv4 hG z t u w).2.1
private lemma deriv_u_pderiv4 {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) (z t u w : ℝ) :
    deriv (fun u' ↦ G ![z, t, u', w]) u = pderiv4 2 G ![z, t, u, w] := by
  simpa [pdU_apply] using (pd_pderiv4 hG z t u w).2.2.1
private lemma deriv_w_pderiv4 {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) (z t u w : ℝ) :
    deriv (fun w' ↦ G ![z, t, u, w']) w = pderiv4 3 G ![z, t, u, w] := by
  simpa [pdW_apply] using (pd_pderiv4 hG z t u w).2.2.2

private lemma pderiv4_eq_z {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) {Ω : Set ℝ}
    (hΩ : IsOpen Ω) {g : ℝ → ℝ} {z t u w : ℝ} (hz : z ∈ Ω)
    (heq : ∀ z' ∈ Ω, G ![z', t, u, w] = g z') : pderiv4 0 G ![z, t, u, w] = deriv g z := by
  rw [← deriv_z_pderiv4 hG]; exact (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) heq).deriv_eq
private lemma pderiv4_eq_u {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) {Ω : Set ℝ}
    (hΩ : IsOpen Ω) {g : ℝ → ℝ} {z t u w : ℝ} (hu : u ∈ Ω)
    (heq : ∀ u' ∈ Ω, G ![z, t, u', w] = g u') : pderiv4 2 G ![z, t, u, w] = deriv g u := by
  rw [← deriv_u_pderiv4 hG]; exact (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hu) heq).deriv_eq
private lemma pderiv4_eq_t {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) {g : ℝ → ℝ}
    {z t u w : ℝ} (heq : ∀ t', G ![z, t', u, w] = g t') :
    pderiv4 1 G ![z, t, u, w] = deriv g t := by
  rw [← deriv_t_pderiv4 hG, show (fun t' ↦ G ![z, t', u, w]) = g from funext heq]
private lemma pderiv4_eq_w {G : (Fin 4 → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) {g : ℝ → ℝ}
    {z t u w : ℝ} (heq : ∀ w', G ![z, t, u, w'] = g w') :
    pderiv4 3 G ![z, t, u, w] = deriv g w := by
  rw [← deriv_w_pderiv4 hG, show (fun w' ↦ G ![z, t, u, w']) = g from funext heq]

/-- Reduction of `SolvesDetSystemOn` on an open connected product domain `Ωz × ℝ × Ωu × ℝ`. -/
theorem exists_reducedDeterminingSystem {Ωz Ωu : Set ℝ} (hΩz : IsOpen Ωz)
    (hΩzc : IsPreconnected Ωz) {z₀ : ℝ} (hz₀ : z₀ ∈ Ωz) (hΩu : IsOpen Ωu)
    (hΩuc : IsPreconnected Ωu) {u₀ : ℝ} (hu₀ : u₀ ∈ Ωu) {C K E : ℝ → ℝ} {ν γ ρ β : ℝ}
    {V : SmoothVecField4}
    (hdet : SolvesDetSystemOn C K E ν γ ρ β {x : Fin 4 → ℝ | x 0 ∈ Ωz ∧ x 2 ∈ Ωu} V) :
    ∃ (ξ τ a : ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ),
      ReducedDeterminingSystem Ωz Ωu C K E ν γ ρ β V ξ τ a η B := by
  let ξ : ℝ → ℝ := fun z ↦ V ![z, 0, u₀, 0] 0
  let τ : ℝ → ℝ := fun t ↦ V ![z₀, t, u₀, 0] 1
  let η : ℝ → ℝ → ℝ → ℝ := fun z t u ↦ V ![z, t, u, 0] 2
  let a : ℝ → ℝ := fun z ↦ pderiv4 3 (fun x ↦ V x 3) ![z, 0, u₀, 0] - 1 / 2 * deriv τ 0
  let B : ℝ → ℝ → ℝ := fun z t ↦ V ![z, t, u₀, 0] 3
  have hc := contDiff_coord V
  have hξ_cd : ContDiff ℝ ⊤ ξ := (hc 0).comp (contDiff_vec4_z 0 u₀ 0)
  have hτ_cd : ContDiff ℝ ⊤ τ := (hc 1).comp (contDiff_vec4_t z₀ u₀ 0)
  have ha_cd : ContDiff ℝ ⊤ a :=
    ((contDiff_pderiv4 3 (hc 3)).comp (contDiff_vec4_z 0 u₀ 0)).sub contDiff_const
  have hη_u_cd : ∀ z t, ContDiff ℝ ⊤ (fun u' ↦ η z t u') :=
    fun z t ↦ (hc 2).comp (contDiff_vec4_u z t 0)
  have hB_z_cd : ∀ t, ContDiff ℝ ⊤ (fun z' ↦ B z' t) := fun t ↦ (hc 3).comp (contDiff_vec4_z t u₀ 0)
  have hB_t_cd : ∀ z, ContDiff ℝ ⊤ (fun t' ↦ B z t') := fun z ↦ (hc 3).comp (contDiff_vec4_t z u₀ 0)
  have hsol : ∀ {z t u w}, z ∈ Ωz → u ∈ Ωu → _ := fun {z t u w} hz hu ↦
    (solvesDeterminingEqs_pderiv4 hc (C := C) (K := K) (E := E)
      (ν := ν) (γ := γ) (ρ := ρ) (β := β) (z := z) (t := t) (u := u) (w := w)).mp
      (hdet z t u w ⟨hz, hu⟩)
  have hcd_z := fun i t u w ↦ diff_of_contDiff_top ((hc i).comp (contDiff_vec4_z t u w))
  have hcd_t := fun i z u w ↦ diff_of_contDiff_top ((hc i).comp (contDiff_vec4_t z u w))
  have hcd_u := fun i z t w ↦ diff_of_contDiff_top ((hc i).comp (contDiff_vec4_u z t w))
  have hcd_w := fun i z t u ↦ diff_of_contDiff_top ((hc i).comp (contDiff_vec4_w z t u))
  have hV0 : ∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 0 = ξ (x 0) := fun x hx0 hx2 ↦ by
    rw [show x = ![x 0, x 1, x 2, x 3] from by ext i; fin_cases i <;> rfl]
    exact (is_const_of_deriv_eq_zero (hcd_w 0 _ _ _) (fun w' ↦ by
      change deriv (fun s ↦ V ![x 0, x 1, x 2, s] 0) w' = 0
      rw [deriv_w_pderiv4 (hc 0)]; exact (hsol hx0 hx2).1.2.2) (x 3) 0).trans <|
      (is_const_of_deriv_eq_zero (hcd_t 0 _ _ _) (fun t' ↦ by
        change deriv (fun s ↦ V ![x 0, s, x 2, 0] 0) t' = 0
        rw [deriv_t_pderiv4 (hc 0)]; exact (hsol hx0 hx2).1.1) (x 1) 0).trans <|
      eqOn_const_of_deriv_eq_zero hΩu hΩuc (hcd_u 0 _ 0 0) (fun u' hu' ↦ by
        change deriv (fun s ↦ V ![x 0, 0, s, 0] 0) u' = 0
        rw [deriv_u_pderiv4 (hc 0)]; exact (hsol hx0 hu').1.2.1) hx2 hu₀
  have hV1 : ∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 1 = τ (x 1) := fun x hx0 hx2 ↦ by
    rw [show x = ![x 0, x 1, x 2, x 3] from by ext i; fin_cases i <;> rfl]
    exact (is_const_of_deriv_eq_zero (hcd_w 1 _ _ _) (fun w' ↦ by
      change deriv (fun s ↦ V ![x 0, x 1, x 2, s] 1) w' = 0
      rw [deriv_w_pderiv4 (hc 1)]; exact (hsol hx0 hx2).2.1.2.1) (x 3) 0).trans <|
      (eqOn_const_of_deriv_eq_zero hΩu hΩuc (hcd_u 1 _ _ 0) (fun u' hu' ↦ by
        change deriv (fun s ↦ V ![x 0, x 1, s, 0] 1) u' = 0
        rw [deriv_u_pderiv4 (hc 1)]; exact (hsol hx0 hu').2.1.1) hx2 hu₀).trans <|
      eqOn_const_of_deriv_eq_zero hΩz hΩzc (hcd_z 1 _ u₀ 0) (fun z' hz' ↦ by
        change deriv (fun s ↦ V ![s, x 1, u₀, 0] 1) z' = 0
        rw [deriv_z_pderiv4 (hc 1)]; exact (hsol hz' hu₀).2.1.2.2) hx0 hz₀
  have hV2 : ∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu → V x 2 = η (x 0) (x 1) (x 2) :=
    fun x hx0 hx2 ↦ by
      rw [show x = ![x 0, x 1, x 2, x 3] from by ext i; fin_cases i <;> rfl]
      exact is_const_of_deriv_eq_zero (hcd_w 2 _ _ _) (fun w' ↦ by
        change deriv (fun s ↦ V ![x 0, x 1, x 2, s] 2) w' = 0
        rw [deriv_w_pderiv4 (hc 2)]; exact (hsol hx0 hx2).2.2.1.1) (x 3) 0
  have hp1_V1 : ∀ {z t u w}, z ∈ Ωz → u ∈ Ωu →
      pderiv4 1 (fun x ↦ V x 1) ![z, t, u, w] = deriv τ t :=
    fun hz hu ↦ pderiv4_eq_t (hc 1) fun t' ↦ hV1 ![_, t', _, _] hz hu
  have hp11_V1 : ∀ {z t u w}, z ∈ Ωz → u ∈ Ωu →
      pderiv4 1 (pderiv4 1 (fun x ↦ V x 1)) ![z, t, u, w] = deriv (deriv τ) t :=
    fun hz hu ↦ pderiv4_eq_t (contDiff_pderiv4 1 (hc 1)) fun t' ↦ hp1_V1 hz hu
  have hV3 : ∀ x : Fin 4 → ℝ, x 0 ∈ Ωz → x 2 ∈ Ωu →
      V x 3 = (1 / 2 * deriv τ (x 1) + a (x 0)) * x 3 + B (x 0) (x 1) := fun x hx0 hx2 ↦ by
    rw [show x = ![x 0, x 1, x 2, x 3] from by ext i; fin_cases i <;> rfl]
    have hu := eqOn_const_of_deriv_eq_zero hΩu hΩuc (hcd_u 3 (x 0) (x 1) (x 3)) (fun u' hu' ↦ by
      change deriv (fun s ↦ V ![x 0, x 1, s, x 3] 3) u' = 0
      rw [deriv_u_pderiv4 (hc 3)]; exact (hsol hx0 hu').2.2.1.2) hx2 hu₀
    have hφw_w : ∀ w', pderiv4 3 (fun y ↦ V y 3) ![x 0, x 1, u₀, w'] =
        pderiv4 3 (fun y ↦ V y 3) ![x 0, x 1, u₀, 0] := fun w' ↦
      is_const_of_deriv_eq_zero (diff_of_contDiff_top ((contDiff_pderiv4 3 (hc 3)).comp
        (contDiff_vec4_w (x 0) (x 1) u₀))) (fun s ↦ by
          change deriv (fun r ↦ pderiv4 3 (fun y ↦ V y 3) ![x 0, x 1, u₀, r]) s = 0
          rw [deriv_w_pderiv4 (contDiff_pderiv4 3 (hc 3))]; exact (hsol hx0 hu₀).2.2.2.2.2.2.2.2.1)
        w' 0
    have hφw_t :
        pderiv4 3 (fun y ↦ V y 3) ![x 0, x 1, u₀, 0] = 1 / 2 * deriv τ (x 1) + a (x 0) := by
      have h1_cd : ContDiff ℝ ⊤ (fun s ↦ pderiv4 3 (fun y ↦ V y 3) ![x 0, s, u₀, 0]) :=
        (contDiff_pderiv4 3 (hc 3)).comp (contDiff_vec4_t (x 0) u₀ 0)
      have hc0 := is_const_of_deriv_eq_zero
        ((diff_of_contDiff_top h1_cd).sub (fun s ↦ ((diff_deriv hτ_cd).const_mul (1 / 2) s)))
        (fun t' ↦ by
          have hsub := ((diff_of_contDiff_top h1_cd t').hasDerivAt).fun_sub
            ((diff_deriv hτ_cd t').hasDerivAt.const_mul (1 / 2))
          have hde7 := (hsol hx0 hu₀ (t := t') (w := 0)).2.2.2.2.2.2.2.2.2.1
          rw [pderiv4_comm 3 1 (hc 3), hp11_V1 hx0 hu₀] at hde7
          change deriv (fun s ↦ pderiv4 3 (fun y ↦ V y 3) ![x 0, s, u₀, 0] -
            1 / 2 * deriv τ s) t' = 0
          rw [hsub.deriv, deriv_t_pderiv4 (contDiff_pderiv4 3 (hc 3))]; linarith) (x 1) 0
      dsimp only [a] at hc0 ⊢; exact eq_add_of_sub_eq' hc0
    have hcw := is_const_of_deriv_eq_zero
      ((hcd_w 3 (x 0) (x 1) u₀).sub (differentiable_id.const_mul _)) (fun w' ↦ by
        have h1 := ((diff_of_contDiff_top ((hc 3).comp (contDiff_vec4_w (x 0) (x 1) u₀)))
          w').hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 * deriv τ (x 1) + a (x 0)) * s)
            (1 / 2 * deriv τ (x 1) + a (x 0)) w' :=
          ((hasDerivAt_id w').const_mul _).congr_deriv (by ring)
        change deriv (fun s ↦ V ![x 0, x 1, u₀, s] 3 -
          (1 / 2 * deriv τ (x 1) + a (x 0)) * s) w' = 0
        have hsub : HasDerivAt
            (fun s ↦ V ![x 0, x 1, u₀, s] 3 - (1 / 2 * deriv τ (x 1) + a (x 0)) * s)
            (deriv (fun s ↦ V ![x 0, x 1, u₀, s] 3) w' - (1 / 2 * deriv τ (x 1) + a (x 0))) w' :=
          h1.fun_sub h2
        rw [hsub.deriv, deriv_w_pderiv4 (hc 3), hφw_w w', hφw_t, sub_self]) (x 3) 0
    change V ![x 0, x 1, u₀, x 3] 3 - (1 / 2 * deriv τ (x 1) + a (x 0)) * x 3 =
      V ![x 0, x 1, u₀, 0] 3 - (1 / 2 * deriv τ (x 1) + a (x 0)) * 0 at hcw
    rw [mul_zero, sub_zero] at hcw
    change V ![x 0, x 1, x 2, x 3] 3 = V ![x 0, x 1, u₀, x 3] 3 at hu
    rw [hu]; exact eq_add_of_sub_eq' hcw
  have hp0_V0 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu → pderiv4 0 (fun x ↦ V x 0) ![z, t, u, w] =
      deriv ξ z :=
    fun {z} hz {t u w} hu ↦ pderiv4_eq_z (hc 0) hΩz hz fun z' hz' ↦ hV0 ![z', _, _, _] hz' hu
  have hp00_V0 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 0 (pderiv4 0 (fun x ↦ V x 0)) ![z, t, u, w] = deriv (deriv ξ) z :=
    fun {z} hz {t u w} hu ↦
      pderiv4_eq_z (contDiff_pderiv4 0 (hc 0)) hΩz hz fun z' hz' ↦ hp0_V0 hz' hu
  have hp0_V2 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 0 (fun x ↦ V x 2) ![z, t, u, w] = deriv (fun z' ↦ η z' t u) z :=
    fun {z} hz {t u w} hu ↦ pderiv4_eq_z (hc 2) hΩz hz fun z' hz' ↦ hV2 ![z', _, _, _] hz' hu
  have hp00_V2 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 0 (pderiv4 0 (fun x ↦ V x 2)) ![z, t, u, w] =
        deriv (fun z' ↦ deriv (fun z'' ↦ η z'' t u) z') z := fun {z} hz {t u w} hu ↦
    pderiv4_eq_z (contDiff_pderiv4 0 (hc 2)) hΩz hz fun z' hz' ↦ hp0_V2 hz' hu
  have hp1_V2 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 1 (fun x ↦ V x 2) ![z, t, u, w] = deriv (fun t' ↦ η z t' u) t :=
    fun {z} hz {t u w} hu ↦ pderiv4_eq_t (hc 2) fun t' ↦ hV2 ![_, t', _, _] hz hu
  have hp2_V2 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 2 (fun x ↦ V x 2) ![z, t, u, w] = deriv (fun u' ↦ η z t u') u :=
    fun {z} hz {t u w} hu ↦ pderiv4_eq_u (hc 2) hΩu hu fun u' hu' ↦ hV2 ![_, _, u', _] hz hu'
  have hp02_V2 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 0 (pderiv4 2 (fun x ↦ V x 2)) ![z, t, u, w] =
        deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z := fun {z} hz {t u w} hu ↦
    pderiv4_eq_z (contDiff_pderiv4 2 (hc 2)) hΩz hz fun z' hz' ↦ hp2_V2 hz' hu
  have hp3_V3 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 3 (fun x ↦ V x 3) ![z, t, u, w] = 1 / 2 * deriv τ t + a z :=
    fun {z} hz {t u w} hu ↦ by
      rw [pderiv4_eq_w (hc 3) fun w' ↦ hV3 ![z, t, u, w'] hz hu]
      exact ((((hasDerivAt_id w).const_mul (1 / 2 * deriv τ t + a z)).add_const (B z t)).congr_deriv
        (by ring)).deriv
  have hp03_V3 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 0 (pderiv4 3 (fun x ↦ V x 3)) ![z, t, u, w] = deriv a z :=
    fun {z} hz {t u w} hu ↦ by
      rw [pderiv4_eq_z (contDiff_pderiv4 3 (hc 3)) hΩz hz fun z' hz' ↦ hp3_V3 hz' hu]
      exact ((diff_of_contDiff_top ha_cd z).hasDerivAt.const_add _).deriv
  have hp0_V3 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 0 (fun x ↦ V x 3) ![z, t, u, w] = deriv a z * w + deriv (fun z' ↦ B z' t) z :=
    fun {z} hz {t u w} hu ↦ by
      rw [pderiv4_eq_z (hc 3) hΩz hz fun z' hz' ↦ hV3 ![z', t, u, w] hz' hu]
      exact ((((diff_of_contDiff_top ha_cd z).hasDerivAt.const_add
        (1 / 2 * deriv τ t)).mul_const w).fun_add
        (diff_of_contDiff_top (hB_z_cd t) z).hasDerivAt).deriv
  have hp00_V3 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 0 (pderiv4 0 (fun x ↦ V x 3)) ![z, t, u, w] =
        deriv (deriv a) z * w + deriv (fun z' ↦ deriv (fun z'' ↦ B z'' t) z') z :=
    fun {z} hz {t u w} hu ↦ by
      rw [pderiv4_eq_z (contDiff_pderiv4 0 (hc 3)) hΩz hz fun z' hz' ↦ hp0_V3 hz' hu]
      exact (((diff_deriv ha_cd z).hasDerivAt.mul_const w).fun_add
        (diff_deriv (hB_z_cd t) z).hasDerivAt).deriv
  have hp1_V3 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu → pderiv4 1 (fun x ↦ V x 3) ![z, t, u, w] =
      1 / 2 * deriv (deriv τ) t * w + deriv (fun t' ↦ B z t') t := fun {z} hz {t u w} hu ↦ by
    rw [pderiv4_eq_t (hc 3) fun t' ↦ hV3 ![z, t', u, w] hz hu]
    exact ((((((diff_deriv hτ_cd t).hasDerivAt.const_mul (1 / 2)).add_const
      (a z)).mul_const w).congr_deriv (by ring)).fun_add
      (diff_of_contDiff_top (hB_t_cd z) t).hasDerivAt).deriv
  have hp11_V3 : ∀ {z}, z ∈ Ωz → ∀ {t u w}, u ∈ Ωu →
      pderiv4 1 (pderiv4 1 (fun x ↦ V x 3)) ![z, t, u, w] =
        1 / 2 * deriv (deriv (deriv τ)) t * w +
          deriv (fun t' ↦ deriv (fun t'' ↦ B z t'') t') t := fun {z} hz {t u w} hu ↦ by
    rw [pderiv4_eq_t (contDiff_pderiv4 1 (hc 3)) fun t' ↦ hp1_V3 hz hu]
    exact ((((diff_deriv2 hτ_cd t).hasDerivAt.const_mul (1 / 2)).mul_const w).congr_deriv
      (by ring)).fun_add (diff_deriv (hB_t_cd z) t).hasDerivAt |>.deriv
  refine ⟨ξ, τ, a, η, B, hξ_cd, hτ_cd, ha_cd, hη_u_cd, hB_z_cd, hB_t_cd, hV0, hV1, hV2, hV3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz t u hu
    have h1 := (hsol hz hu (t := t) (w := 0)).2.2.2.1
    rw [hV2 ![z, t, u, 0] hz hu, hp2_V2 hz hu, hp3_V3 hz hu] at h1
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1; linarith
  · intro z hz t u hu
    have h2 := (hsol hz hu (t := t) (w := 0)).2.2.2.2.1
    rw [hV2 ![z, t, u, 0] hz hu, hp0_V0 hz hu, hp1_V1 hz hu] at h2; exact h2
  · intro z hz t u hu w
    have h3 := (hsol hz hu (t := t) (w := w)).2.2.2.2.2.1
    rw [hp1_V2 hz hu, hp0_V2 hz hu, hp1_V3 hz hu, hp00_V2 hz hu] at h3; exact h3
  · intro z hz hzne t u hu hKu
    have h1 := de5_reduced_radial (hdet z t u 0 ⟨hz, hu⟩) hKu hzne
    have hpd00 : pdZ (pdZ fun z' t' u' w' ↦ V ![z', t', u', w'] 0) z t u 0 =
        deriv (deriv ξ) z := by
      rw [pdZ_pderiv4_fun (hc 0), (pd_pderiv4 (contDiff_pderiv4 0 (hc 0)) z t u 0).1]
      exact hp00_V0 hz hu
    have hpd02 : pdZ (pdU fun z' t' u' w' ↦ V ![z', t', u', w'] 2) z t u 0 =
        deriv (fun z' ↦ deriv (fun u' ↦ η z' t u') u) z := by
      rw [pdU_pderiv4_fun (hc 2), (pd_pderiv4 (contDiff_pderiv4 2 (hc 2)) z t u 0).1]
      exact hp02_V2 hz hu
    rw [hpd00, hpd02, (pd_pderiv4 (hc 0) z t u 0).1, (pd_pderiv4 (hc 2) z t u 0).1,
      hp0_V0 hz hu, hp0_V2 hz hu, hV0 ![z, t, u, 0] hz hu] at h1
    exact h1
  · intro z hz t u hu
    have h8 := (hsol hz hu (t := t) (w := 0)).2.2.2.2.2.2.2.2.2.2.1
    rw [hp00_V0 hz hu, hp03_V3 hz hu, hp0_V2 hz hu] at h8; exact h8
  · intro z hz t u hu
    have h9 := (hsol hz hu (t := t) (w := 0)).2.2.2.2.2.2.2.2.2.2.2.1
    rw [hV2 ![z, t, u, 0] hz hu, hp0_V0 hz hu, hp1_V1 hz hu] at h9; exact h9
  · intro z hz t u hu
    have h10 := (hsol hz hu (t := t) (w := 0)).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hp11_V3 hz hu, hp00_V3 hz hu, hp0_V2 hz hu] at h10
    simpa only [mul_zero, zero_add] using h10
  · intro z hz t u hu
    have h12 := (hsol hz hu (t := t) (w := 0)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hp0_V0 hz hu, hp2_V2 hz hu, hp0_V3 hz hu, hp1_V1 hz hu, hp3_V3 hz hu] at h12
    simp only [mul_zero, zero_add] at h12; linarith
  · intro z hz u hu
    have h0 := (hsol hz hu (t := 0) (w := 0)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h1 := (hsol hz hu (t := 0) (w := 1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hp0_V0 hz hu, hp2_V2 hz hu, hp0_V3 hz hu, hp1_V1 hz hu, hp3_V3 hz hu] at h0 h1
    linarith

lemma reduced_tau_linear {Ωz Ωu : Set ℝ} {C K E : ℝ → ℝ} {ν γ ρ β : ℝ}
    {V : SmoothVecField4} {ξ τ a : ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ}
    (hR : ReducedDeterminingSystem Ωz Ωu C K E ν γ ρ β V ξ τ a η B)
    {z₀ u₀ : ℝ} (hz₀ : z₀ ∈ Ωz) (hu₀ : u₀ ∈ Ωu) (hγ : γ ≠ 0) :
    ∀ t : ℝ, deriv τ t = deriv τ 0 ∧ τ t = deriv τ 0 * t + τ 0 := by
  rcases hR with ⟨_, hτ_cd, _, _, _, _, _, _, _, _, _, _, hde3, _, _, _, _, _, _⟩
  have hdd : ∀ t : ℝ, deriv (deriv τ) t = 0 := fun t ↦ by
    have h0 := hde3 z₀ hz₀ t u₀ hu₀ 0; have h1 := hde3 z₀ hz₀ t u₀ hu₀ 1
    exact (mul_eq_zero.mp (by linarith : deriv (deriv τ) t * γ = 0)).resolve_right hγ
  have hdt : ∀ t : ℝ, deriv τ t = deriv τ 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (diff_deriv hτ_cd) hdd t 0
  obtain ⟨b, hb⟩ := eqOn_affine_of_deriv_eq_const isOpen_univ isPreconnected_univ
    (diff_of_contDiff_top hτ_cd) (fun t _ ↦ hdt t) (Set.mem_univ (0 : ℝ))
  have hb0 : b = τ 0 := by simpa using (hb 0 (Set.mem_univ _)).symm
  intro t; exact ⟨hdt t, by rw [hb t (Set.mem_univ _), hb0]⟩

lemma reduced_xi_radial_const {Ωz Ωu : Set ℝ} {z₀ u₀ A ξ₀ : ℝ} (hz₀ : z₀ ∈ Ωz)
    (hz₀_ne : z₀ ≠ 0) (hu₀ : u₀ ∈ Ωu) {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {V : SmoothVecField4}
    {ξ τ a : ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ}
    (hR : ReducedDeterminingSystem Ωz Ωu C K E ν γ ρ β V ξ τ a η B) (hKu₀ : K u₀ ≠ 0)
    (hξ_aff : ∀ z ∈ Ωz, ξ z = A * z + ξ₀) (hξ_d : deriv ξ z₀ = A)
    (hξ_zz : deriv (deriv ξ) z₀ = 0)
    (hη_z : deriv (fun z' ↦ η z' 0 u₀) z₀ = 0)
    (hη_zu : deriv (fun z' ↦ deriv (fun u' ↦ η z' 0 u') u₀) z₀ = 0) :
    ν * ξ₀ = 0 := by
  have h5 := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z₀ hz₀ hz₀_ne 0 u₀ hu₀ hKu₀
  rw [hξ_zz, hη_zu, hη_z, hξ_aff z₀ hz₀, hξ_d] at h5
  have hnum := (div_eq_zero_iff.mp (by
    linarith : ν * (A * z₀ + ξ₀ - z₀ * A) / z₀ ^ 2 = 0)).resolve_right (pow_ne_zero 2 hz₀_ne)
  linear_combination hnum

lemma reduced_B_affine_of_eta_const_zt {Ωz Ωu : Set ℝ} (hΩz : IsOpen Ωz)
    (hΩzc : IsPreconnected Ωz) {z₀ u₀ : ℝ} (hz₀ : z₀ ∈ Ωz) (hu₀ : u₀ ∈ Ωu)
    {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {V : SmoothVecField4}
    {ξ τ a : ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ}
    (hR : ReducedDeterminingSystem Ωz Ωu C K E ν γ ρ β V ξ τ a η B) (hγ : γ ≠ 0)
    (hE₀ : E u₀ ≠ 0)
    (hη_t : ∀ z ∈ Ωz, ∀ t, deriv (fun t' ↦ η z t' u₀) t = 0)
    (hη_z : ∀ z ∈ Ωz, ∀ t, deriv (fun z' ↦ η z' t u₀) z = 0) :
    ∃ b₁ b₀ : ℝ, (∀ z ∈ Ωz, ∀ t, B z t = b₁ * z + b₀) ∧
      (∀ z ∈ Ωz, ∀ t, deriv (fun z' ↦ B z' t) z = b₁) := by
  rcases hR with ⟨_, _, _, _, hB_z_cd, hB_t_cd, _, _, _, _, _, _, hde3, _, _, _, hde10, _, _⟩
  have hη_zz : ∀ z ∈ Ωz, ∀ t, deriv (fun z' ↦ deriv (fun z'' ↦ η z'' t u₀) z') z = 0 :=
    fun z hz t ↦ by
      rw [(Filter.eventuallyEq_of_mem (hΩz.mem_nhds hz) fun z' hz' ↦ hη_z z' hz' t).deriv_eq,
        deriv_const']
  have hB_t_zero : ∀ z ∈ Ωz, ∀ t, deriv (fun t' ↦ B z t') t = 0 := fun z hz t ↦ by
    have hde3' := hde3 z hz t u₀ hu₀ 0
    rw [hη_t z hz t, hη_z z hz t, hη_zz z hz t] at hde3'
    simp only [zero_mul, zero_div, sub_zero, mul_zero, zero_add] at hde3'
    exact (mul_eq_zero.mp (by linarith : deriv (fun t' ↦ B z t') t * γ = 0)).resolve_right hγ
  have hB_zz : ∀ z ∈ Ωz, deriv (fun z' ↦ deriv (fun z'' ↦ B z'' 0) z') z = 0 := fun z hz ↦ by
    have h10 := hde10 z hz 0 u₀ hu₀
    have hBtt : deriv (fun t' ↦ deriv (fun t'' ↦ B z t'') t') 0 = 0 := by
      rw [show (fun t' ↦ deriv (fun t'' ↦ B z t'') t') = fun _ ↦ 0 from
        funext fun t' ↦ hB_t_zero z hz t', deriv_const']
    rw [hBtt, hη_z z hz 0] at h10; simp only [zero_mul, sub_zero] at h10
    exact (mul_eq_zero.mp (by linarith :
      deriv (fun z' ↦ deriv (fun z'' ↦ B z'' 0) z') z * E u₀ = 0)).resolve_right hE₀
  have hdz : ∀ z ∈ Ωz, deriv (fun z' ↦ B z' 0) z = deriv (fun z' ↦ B z' 0) z₀ :=
    fun z hz ↦ eqOn_const_of_deriv_eq_zero hΩz hΩzc (diff_deriv (hB_z_cd 0)) hB_zz hz hz₀
  obtain ⟨b₀, hb_aff⟩ := eqOn_affine_of_deriv_eq_const hΩz hΩzc
    (diff_of_contDiff_top (hB_z_cd 0)) hdz hz₀
  let b₁ := deriv (fun z' ↦ B z' 0) z₀
  have hB_eq : ∀ z ∈ Ωz, ∀ t, B z t = b₁ * z + b₀ := fun z hz t ↦
    (is_const_of_deriv_eq_zero (diff_of_contDiff_top (hB_t_cd z))
      (fun t' ↦ hB_t_zero z hz t') t 0).trans (hb_aff z hz)
  refine ⟨b₁, b₀, hB_eq, fun z hz t ↦ ?_⟩
  rw [(Filter.eventuallyEq_of_mem (hΩz.mem_nhds hz) fun z' hz' ↦ hB_eq z' hz' t).deriv_eq]
  exact ((hasDerivAt_id z).const_mul b₁ |>.add_const b₀ |>.congr_deriv (by ring)).deriv

end ReductionHelpers

end Papers.arxiv_2607_02534
