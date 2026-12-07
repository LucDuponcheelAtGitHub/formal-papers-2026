module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.ConservedQuantities

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bäcklund Transformations of Polynomial Conserved Quantities

Formalizes Equation (2.1) (`discPrinciple-new.tex:422`), Definition 2.6, and single-point
orthogonality propagation from Section 2.1.2 of Cho, Pember, and Rossman (`arXiv:2603.21870`):
pole cancellation (`dividedDiffPoly`, `pHatRaw`, `backlundTransformEval`,
`backlundTransform_ortho_of_poly`),
explicit smooth polynomial construction (`backlundCoeff`, `backlundPoly`, `backlundPoly_nonzero`,
`backlundPoly_top_ne_zero`), Bäcklund transformations (`IsBacklundTransformWith`,
`IsBacklundTransform`, `IsBacklundTransform.isSpecialIsothermic`), and single-point propagation
(`backlund_ortho_at_point_implies_forall`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators Topology

section BacklundTransformations

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def bilinCLM (B : LinearMap.BilinForm ℝ V) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (B u).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext w; simp
      map_smul' := fun _ _ ↦ by ext w; simp }

omit [IsManifold I 2 M] in
private theorem mdifferentiable_bilin (B : LinearMap.BilinForm ℝ V) {f g : M → V}
    (hf : MDifferentiable I 𝓘(ℝ, V) f) (hg : MDifferentiable I 𝓘(ℝ, V) g) :
    MDifferentiable I 𝓘(ℝ, ℝ) (fun x ↦ B (f x) (g x)) := fun x ↦
  ((bilinCLM B).mdifferentiableAt.comp x (hf x)).clm_apply (hg x)

private theorem mdifferentiable_bilin_div_smul {B : LinearMap.BilinForm ℝ V}
    {S SHat : SmoothIsothermicSurface B I M}
    (hno : ∀ x : M, B.NotOrthoLines (S.f x) (SHat.f x))
    {f g w : M → V} (hf : MDifferentiable I 𝓘(ℝ, V) f)
    (hg : MDifferentiable I 𝓘(ℝ, V) g) (hw : MDifferentiable I 𝓘(ℝ, V) w) (c : ℝ) :
    MDifferentiable I 𝓘(ℝ, V)
      (fun y ↦ (c * (B (f y) (g y) / B (S.lift y) (SHat.lift y))) • w y) := fun y ↦
  ((mdifferentiableAt_const (c := c)).mul ((mdifferentiable_bilin B hf hg y).div
    (mdifferentiable_bilin B S.lift_mdifferentiable SHat.lift_mdifferentiable y)
    ((B.notOrthoLines_iff_of_mem (S.lift_mem y) (S.lift_ne_zero y)
      (SHat.lift_mem y) (SHat.lift_ne_zero y)).mp (hno y)))).smul (hw y)

omit [FiniteDimensional ℝ V] in
private theorem bilin_eq_zero_iff_of_line {B : LinearMap.BilinForm ℝ V}
    {L : Projectivization ℝ V} {u v : V}
    (hu : u ∈ L.submodule) (hu0 : u ≠ 0) (hv : v ∈ L.submodule) (hv0 : v ≠ 0) (w : V) :
    B w u = 0 ↔ B w v = 0 := by
  constructor <;> intro h
  · rcases Submodule.mem_span_singleton.mp ((line_submodule_eq_span hu hu0) ▸ hv) with ⟨c, rfl⟩
    simp [h]
  · rcases Submodule.mem_span_singleton.mp ((line_submodule_eq_span hv hv0) ▸ hu) with ⟨c, rfl⟩
    simp [h]

omit [FiniteDimensional ℝ V] in
/-- Telescoping scalar identity `(t - μ) * ∑ k < n, t ^ k * μ ^ (n - 1 - k) = t ^ n - μ ^ n`. -/
theorem sub_mul_geom_sum (t μ : ℝ) (n : ℕ) :
    (t - μ) * ∑ k ∈ Finset.range n, t ^ k * μ ^ (n - 1 - k) = t ^ n - μ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one]
    have hsplit : ∑ k ∈ Finset.range n, t ^ k * μ ^ (n + 1 - 1 - k) =
        μ * ∑ k ∈ Finset.range n, t ^ k * μ ^ (n - 1 - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ']; ring
    rw [hsplit]
    calc (t - μ) * (μ * ∑ k ∈ Finset.range n, t ^ k * μ ^ (n - 1 - k)) + (t - μ) * t ^ n
        = μ * ((t - μ) * ∑ k ∈ Finset.range n, t ^ k * μ ^ (n - 1 - k)) + (t - μ) * t ^ n := by
          ring
      _ = μ * (t ^ n - μ ^ n) + (t - μ) * t ^ n := by rw [ih]
      _ = t ^ (n + 1) - μ ^ (n + 1) := by rw [pow_succ', pow_succ']; ring

/-- The divided-difference polynomial `q(t)` of degree `≤ d - 1` satisfying
`(t - μ) • q(t) = p(t) - p(μ)`. -/
def dividedDiffPoly {eta : SmoothForm I M (V →L[ℝ] V) 1} {d : ℕ}
    (p : PolynomialConservedQuantity I M eta d) (μ t : ℝ) (x : M) : V :=
  ∑ ι : Fin (d + 1), (∑ k ∈ Finset.range ι.1, t ^ k * μ ^ (ι.1 - 1 - k)) • p.coeff ι x

omit [FiniteDimensional ℝ V] in
/-- Factorization `(t - μ) • dividedDiffPoly p μ t x = p.eval t x - p.eval μ x`. -/
theorem sub_smul_dividedDiffPoly {eta : SmoothForm I M (V →L[ℝ] V) 1} {d : ℕ}
    (p : PolynomialConservedQuantity I M eta d) (μ t : ℝ) (x : M) :
    (t - μ) • dividedDiffPoly p μ t x = p.eval t x - p.eval μ x := by
  simp only [dividedDiffPoly, PolynomialConservedQuantity.eval_apply, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [← smul_assoc, smul_eq_mul, sub_mul_geom_sum, sub_smul (t ^ ι.1) (μ ^ ι.1) (p.coeff ι x)]

/-- **Equation (2.1)** (`discPrinciple-new.tex:422`): the transformed section
`pHatRaw(t) = Γ_f^{f̂}(1 - t / μ) p(t)` for `t ≠ μ`. -/
@[expose] def pHatRaw (B : LinearMap.BilinForm ℝ V)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d) (t : ℝ) (x : M) : V :=
  B.lorentzBoost (S.f x) (SHat.f x) (1 - t / μ) (p.eval t x)

omit [FiniteDimensional ℝ V] in
/-- Unfolding lemma for `pHatRaw`. -/
theorem pHatRaw_apply (B : LinearMap.BilinForm ℝ V)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d) (t : ℝ) (x : M) :
    pHatRaw B S SHat μ p t x =
      B.lorentzBoost (S.f x) (SHat.f x) (1 - t / μ) (p.eval t x) := rfl

omit [FiniteDimensional ℝ V] in
private theorem pHatRaw_eq_of_reps {B : LinearMap.BilinForm ℝ V}
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hμ : μ ≠ 0)
    (hno : ∀ x : M, B.NotOrthoLines (S.f x) (SHat.f x))
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d) {t : ℝ} (ht : t ≠ μ) {x : M}
    {u uHat : V} (hu : u ∈ (S.f x).submodule) (hu0 : u ≠ 0)
    (huHat : uHat ∈ (SHat.f x).submodule) (huHat0 : uHat ≠ 0)
    (hortho : B (p.eval μ x) uHat = 0) :
    p.eval t x - (t * (B (dividedDiffPoly p μ t x) uHat / B u uHat)) • u -
      ((t / μ) * (B (p.eval t x) u / B u uHat)) • uHat =
    pHatRaw B S SHat μ p t x := by
  have hB12 : B u uHat ≠ 0 := (B.notOrthoLines_iff_of_mem hu hu0 huHat huHat0).mp (hno x)
  have h1mt : 1 - t / μ ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm)
  have hdiff : B (p.eval t x) uHat = (t - μ) * B (dividedDiffPoly p μ t x) uHat := by
    have h1 : p.eval t x = (t - μ) • dividedDiffPoly p μ t x + p.eval μ x := by
      rw [sub_smul_dividedDiffPoly]; module
    rw [h1, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hortho, add_zero]
  have hc1 : ((1 - t / μ)⁻¹ - 1) * (B (p.eval t x) uHat / B u uHat) =
      -(t * (B (dividedDiffPoly p μ t x) uHat / B u uHat)) := by
    rw [hdiff]; field_simp [hμ, h1mt, hB12]; ring
  have hc2 : ((1 - t / μ) - 1) * (B (p.eval t x) u / B u uHat) =
      -((t / μ) * (B (p.eval t x) u / B u uHat)) := by ring
  rw [pHatRaw, B.lorentzBoost_apply_of_reps hu hu0 huHat huHat0 (1 - t / μ) (p.eval t x),
    hc1, hc2]; module

/-- For every `t ≠ μ`, `pHatRaw B S SHat μ p t` is `Γ̂(t)`-parallel whenever `f, fHat` form a
Darboux pair with parameter `μ`. -/
theorem pHatRaw_parallel {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d) (t : ℝ) (ht : t ≠ μ) :
    IsConnParallel SHat.eta t (pHatRaw B S SHat μ p t) := by
  have hlam : 1 - t / μ ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ ht ((div_eq_one_iff_eq hD.μ_ne_zero).mp heq.symm)
  let G : M → (V ≃ₗ[ℝ] V) := fun x ↦
    lorentzBoostEquiv B hB (S.null_line x) (SHat.null_line x) (hD.not_ortho x) (1 - t / μ) hlam
  have hGpeval : MDifferentiable I 𝓘(ℝ, V) (fun y ↦ G y (p.eval t y)) := by
    rw [show (fun y ↦ G y (p.eval t y)) = fun y ↦ p.eval t y +
        (((1 - t / μ)⁻¹ - 1) * (B (p.eval t y) (SHat.lift y) /
          B (S.lift y) (SHat.lift y))) • S.lift y +
        (((1 - t / μ) - 1) * (B (p.eval t y) (S.lift y) /
          B (S.lift y) (SHat.lift y))) • SHat.lift y from funext fun y ↦
      B.lorentzBoost_apply_of_reps (S.lift_mem y) (S.lift_ne_zero y)
        (SHat.lift_mem y) (SHat.lift_ne_zero y) (1 - t / μ) (p.eval t y)]
    have h1 := mdifferentiable_bilin_div_smul hD.not_ortho (p.eval_mdifferentiable t)
      SHat.lift_mdifferentiable S.lift_mdifferentiable ((1 - t / μ)⁻¹ - 1)
    have h2 := mdifferentiable_bilin_div_smul hD.not_ortho (p.eval_mdifferentiable t)
      S.lift_mdifferentiable SHat.lift_mdifferentiable ((1 - t / μ) - 1)
    exact fun y ↦ ((p.eval_mdifferentiable t y).add (h1 y)).add (h2 y)
  exact (isConnParallel_gaugeAct_iff G S.eta SHat.eta t (p.eval t)
    (hD.gauge_compat t ht (fun y ↦ G y (p.eval t y)) hGpeval)).mp (p.parallel t)

/-- Polynomial formula for `pHat(t)` after cancelling the `(1 - t / μ)⁻¹` pole when
`p(μ) ⊥ fHat`. -/
@[expose] def backlundTransformEval (B : LinearMap.BilinForm ℝ V)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d) (t : ℝ) (x : M) : V :=
  p.eval t x -
    (t * (B (dividedDiffPoly p μ t x) (SHat.f x).rep /
      B (S.f x).rep (SHat.f x).rep)) • (S.f x).rep -
    ((t / μ) * (B (p.eval t x) (S.f x).rep /
      B (S.f x).rep (SHat.f x).rep)) • (SHat.f x).rep

omit [FiniteDimensional ℝ V] in
/-- **Pole cancellation in Equation (2.1)** (`discPrinciple-new.tex:422`): if `μ ≠ 0`,
`(f(x), fHat(x)) ≠ 0`, and `p(μ)(x) ⊥ fHat(x)`, then
`backlundTransformEval B S SHat μ p t x = pHatRaw B S SHat μ p t x` for every `t ≠ μ`. -/
theorem backlundTransformEval_eq_pHatRaw {B : LinearMap.BilinForm ℝ V}
    (S SHat : SmoothIsothermicSurface B I M) {μ : ℝ} (hμ : μ ≠ 0)
    (hno : ∀ x : M, B.NotOrthoLines (S.f x) (SHat.f x))
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0)
    (t : ℝ) (ht : t ≠ μ) (x : M) :
    backlundTransformEval B S SHat μ p t x = pHatRaw B S SHat μ p t x :=
  pHatRaw_eq_of_reps hμ hno p ht (rep_mem_line (S.f x)) (S.f x).rep_ne_zero
    (rep_mem_line (SHat.f x)) (SHat.f x).rep_ne_zero (hortho x)

omit [FiniteDimensional ℝ V] in
/-- **Converse pole-cancellation criterion**: if `pHatRaw B S SHat μ p t x` agrees for all `t ≠ μ`
with a polynomial `∑ k : Fin (m + 1), t ^ k.1 • c k` in `t`, then `p(μ)(x) ⊥ fHat(x)`. -/
theorem backlundTransform_ortho_of_poly {B : LinearMap.BilinForm ℝ V}
    (S SHat : SmoothIsothermicSurface B I M) {μ : ℝ} (hμ : μ ≠ 0)
    (hno : ∀ x : M, B.NotOrthoLines (S.f x) (SHat.f x))
    {d m : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (x : M) (c : Fin (m + 1) → V)
    (hpoly : ∀ t : ℝ, t ≠ μ →
      pHatRaw B S SHat μ p t x = ∑ k : Fin (m + 1), (t ^ k.1) • c k) :
    B (p.eval μ x) (SHat.f x).rep = 0 := by
  have hrep1 := rep_mem_line (S.f x); have hrep2 := rep_mem_line (SHat.f x)
  have hB12 : B (S.f x).rep (SHat.f x).rep ≠ 0 :=
    (B.notOrthoLines_iff_of_mem hrep1 (S.f x).rep_ne_zero hrep2 (SHat.f x).rep_ne_zero).mp (hno x)
  have hcleared : ∀ t : ℝ, t ≠ μ →
      (1 - t / μ) • (∑ k : Fin (m + 1), (t ^ k.1) • c k) =
      (1 - t / μ) • p.eval t x +
        ((t / μ) * (B (p.eval t x) (SHat.f x).rep /
          B (S.f x).rep (SHat.f x).rep)) • (S.f x).rep -
        ((1 - t / μ) * (t / μ) * (B (p.eval t x) (S.f x).rep /
          B (S.f x).rep (SHat.f x).rep)) • (SHat.f x).rep := fun t ht ↦ by
    have h1mt : 1 - t / μ ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm)
    have hboost := congrArg ((1 - t / μ) • ·) (hpoly t ht)
    simp only [pHatRaw, B.lorentzBoost_apply_of_reps hrep1 (S.f x).rep_ne_zero
      hrep2 (SHat.f x).rep_ne_zero (1 - t / μ) (p.eval t x),
      smul_add, ← smul_assoc, smul_eq_mul] at hboost
    have h1 : (1 - t / μ) * (((1 - t / μ)⁻¹ - 1) *
        (B (p.eval t x) (SHat.f x).rep / B (S.f x).rep (SHat.f x).rep)) =
        (t / μ) * (B (p.eval t x) (SHat.f x).rep / B (S.f x).rep (SHat.f x).rep) := by
      field_simp [hμ, h1mt, hB12]; ring
    have h2 : (1 - t / μ) * (((1 - t / μ) - 1) *
        (B (p.eval t x) (S.f x).rep / B (S.f x).rep (SHat.f x).rep)) =
        -((1 - t / μ) * (t / μ) *
          (B (p.eval t x) (S.f x).rep / B (S.f x).rep (SHat.f x).rep)) := by ring
    rw [h1, h2] at hboost; convert hboost.symm using 1; module
  have hvec_at_mu :
      (B (p.eval μ x) (SHat.f x).rep / B (S.f x).rep (SHat.f x).rep) • (S.f x).rep = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]; intro φ
    let mkP {n : ℕ} (g : Fin (n + 1) → ℝ) : Polynomial ℝ :=
      ∑ k : Fin (n + 1), Polynomial.C (g k) * Polynomial.X ^ k.1
    have hmk {n : ℕ} (g : Fin (n + 1) → ℝ) (t : ℝ) :
        (mkP g).eval t = ∑ k : Fin (n + 1), t ^ k.1 * g k := by
      simp only [mkP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    let linF : Polynomial ℝ := Polynomial.C 1 - Polynomial.C μ⁻¹ * Polynomial.X
    let tMu : Polynomial ℝ := Polynomial.C μ⁻¹ * Polynomial.X
    let LHS : Polynomial ℝ := linF * mkP (fun k ↦ φ (c k))
    let RHS : Polynomial ℝ := linF * mkP (fun ι ↦ φ (p.coeff ι x)) +
      Polynomial.C (φ (S.f x).rep) *
        (tMu * mkP (fun ι ↦ B (p.coeff ι x) (SHat.f x).rep / B (S.f x).rep (SHat.f x).rep)) -
      Polynomial.C (φ (SHat.f x).rep) *
        (linF * (tMu * mkP (fun ι ↦ B (p.coeff ι x) (S.f x).rep / B (S.f x).rep (SHat.f x).rep)))
    have hlin (t : ℝ) : linF.eval t = 1 - t / μ := by simp [linF, div_eq_mul_inv]; ring
    have htMu (t : ℝ) : tMu.eval t = t / μ := by simp [tMu, div_eq_mul_inv]; ring
    have hB_eval (w : V) (t : ℝ) :
        ∑ ι : Fin (d + 1), t ^ ι.1 * (B (p.coeff ι x) w / B (S.f x).rep (SHat.f x).rep) =
        B (p.eval t x) w / B (S.f x).rep (SHat.f x).rep := by
      simp only [PolynomialConservedQuantity.eval_apply, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
    have hφ_eval {n : ℕ} (a : Fin (n + 1) → V) (t : ℝ) :
        ∑ k : Fin (n + 1), t ^ k.1 * φ (a k) = φ (∑ k : Fin (n + 1), (t ^ k.1) • a k) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    have hatμ := real_poly_eval_eq_at_point LHS RHS fun t ht ↦ by
      have hφ := congrArg φ (hcleared t ht)
      simp only [map_smul, map_sub, map_add, smul_eq_mul] at hφ
      simp only [LHS, RHS, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_C, hlin, htMu, hmk, hB_eval, hφ_eval,
        ← PolynomialConservedQuantity.eval_apply]; linarith
    simp only [LHS, RHS, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_C, hlin, htMu, hmk, hB_eval, hφ_eval,
      ← PolynomialConservedQuantity.eval_apply, div_self hμ] at hatμ
    simpa [map_smul, smul_eq_mul, mul_comm] using
      (by linarith : φ (S.f x).rep *
        (1 * (B (p.eval μ x) (SHat.f x).rep / B (S.f x).rep (SHat.f x).rep)) = 0)
  rcases smul_eq_zero.mp hvec_at_mu with hdiv0 | hrep0
  · exact (div_eq_zero_iff.mp hdiv0).resolve_right hB12
  · exact ((S.f x).rep_ne_zero hrep0).elim

/-- Explicit smooth polynomial coefficients `pHat^{(k)}` of the Bäcklund-transformed conserved
quantity built from the smooth sections `S.lift` and `SHat.lift`. -/
def backlundCoeff (B : LinearMap.BilinForm ℝ V)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (k : Fin (d + 1)) (x : M) : V :=
  if k.1 = 0 then
    p.coeff 0 x
  else
    p.coeff k x -
      (B (∑ ι : Fin (d + 1), if k.1 ≤ ι.1 then (μ ^ (ι.1 - k.1)) • p.coeff ι x else 0)
         (SHat.lift x) / B (S.lift x) (SHat.lift x)) • S.lift x -
      (μ⁻¹ * (B (p.coeff ⟨k.1 - 1, by omega⟩ x) (S.lift x) /
         B (S.lift x) (SHat.lift x))) • SHat.lift x

omit [FiniteDimensional ℝ V] in
/-- The constant term of `backlundCoeff` equals `p^{(0)}`. -/
@[simp]
theorem backlundCoeff_zero (B : LinearMap.BilinForm ℝ V)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d) (x : M) :
    backlundCoeff B S SHat μ p 0 x = p.coeff 0 x := by rfl

omit [FiniteDimensional ℝ V] in
/-- Evaluation of `backlundCoeff` as a degree-`d` polynomial in `t` recovers `pHatRaw` for every
`t ≠ μ` whenever `p(μ) ⊥ fHat`. -/
theorem backlundCoeff_eval_eq_pHatRaw {B : LinearMap.BilinForm ℝ V}
    (S SHat : SmoothIsothermicSurface B I M) {μ : ℝ} (hμ : μ ≠ 0)
    (hno : ∀ x : M, B.NotOrthoLines (S.f x) (SHat.f x))
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0)
    (t : ℝ) (ht : t ≠ μ) (x : M) :
    ∑ k : Fin (d + 1), (t ^ k.1) • backlundCoeff B S SHat μ p k x =
      pHatRaw B S SHat μ p t x := by
  set v := S.lift x; set vHat := SHat.lift x; set den := B v vHat
  let tailVec (k : Fin (d + 1)) : V :=
    ∑ ι : Fin (d + 1), if k.1 ≤ ι.1 then (μ ^ (ι.1 - k.1)) • p.coeff ι x else 0
  have hsplit : ∑ k : Fin (d + 1), (t ^ k.1) • backlundCoeff B S SHat μ p k x =
      p.eval t x -
        (∑ k : Fin (d + 1), if k.1 = 0 then (0 : ℝ) else t ^ k.1 * (B (tailVec k) vHat / den)) • v -
        (∑ k : Fin (d + 1), if k.1 = 0 then (0 : ℝ) else
          t ^ k.1 * (μ⁻¹ * (B (p.coeff ⟨k.1 - 1, by omega⟩ x) v / den))) • vHat := by
    simp only [PolynomialConservedQuantity.eval_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk; simp [backlundCoeff]
    · simp only [backlundCoeff, hk, ite_false, smul_sub, ← smul_assoc, smul_eq_mul]; rfl
  have hsum1_vec : (∑ k : Fin (d + 1), if k.1 = 0 then (0 : V) else (t ^ k.1) • tailVec k) =
      t • dividedDiffPoly p μ t x := by
    rw [show (∑ k : Fin (d + 1), if k.1 = 0 then (0 : V) else (t ^ k.1) • tailVec k) =
        ∑ k : Fin (d + 1), ∑ ι : Fin (d + 1),
          if k.1 ≠ 0 ∧ k.1 ≤ ι.1 then (t ^ k.1 * μ ^ (ι.1 - k.1)) • p.coeff ι x else 0 from
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : k.1 = 0
        · simp [hk]
        · simp only [tailVec, hk, ite_false, ne_eq, not_false_eq_true, true_and, Finset.smul_sum]
          exact Finset.sum_congr rfl fun ι _ ↦ by
            by_cases hle : k.1 ≤ ι.1 <;> simp [hle, smul_smul], Finset.sum_comm]
    simp only [dividedDiffPoly, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [← smul_assoc, smul_eq_mul, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k.1 - 1)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                     exact Finset.mem_range.mpr (by omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at hk₁ hk₂; exact Fin.ext (by omega))
      (fun j hj ↦ by
        have hj_lt : j < ι.1 := Finset.mem_range.mp hj
        exact ⟨⟨j + 1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by simp⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; congr 1
        have hpow : t ^ k.1 = t * t ^ (k.1 - 1) := by
          conv_lhs => rw [show k.1 = (k.1 - 1) + 1 by omega, pow_succ']
        rw [hpow, show ι.1 - k.1 = ι.1 - 1 - (k.1 - 1) by omega]; ring)
  have hsum1 :
      (∑ k : Fin (d + 1), if k.1 = 0 then (0 : ℝ) else t ^ k.1 * (B (tailVec k) vHat / den)) =
      t * (B (dividedDiffPoly p μ t x) vHat / den) := by
    rw [show (∑ k : Fin (d + 1), if k.1 = 0 then (0 : ℝ) else t ^ k.1 * (B (tailVec k) vHat / den))
        = B (∑ k : Fin (d + 1), if k.1 = 0 then (0 : V) else (t ^ k.1) • tailVec k) vHat / den by
      rw [map_sum, LinearMap.sum_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 = 0
      · simp [hk]
      · simp only [hk, ite_false, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc],
      hsum1_vec, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  have hsum2 :
      (∑ k : Fin (d + 1), if k.1 = 0 then (0 : ℝ) else
        t ^ k.1 * (μ⁻¹ * (B (p.coeff ⟨k.1 - 1, by omega⟩ x) v / den))) =
      (t / μ) * (B (p.eval t x) v / den) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ite_true, zero_add, Fin.val_succ, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel]
    have htop : B (p.coeff (Fin.last d) x) v = 0 := p.top_ortho_lift x
    have heval : B (p.eval t x) v = ∑ j : Fin d, t ^ j.1 * B (p.coeff j.castSucc x) v := by
      rw [PolynomialConservedQuantity.eval_apply, map_sum, LinearMap.sum_apply,
        Fin.sum_univ_castSucc]; simp [htop]
    rw [heval, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (⟨j.1, by omega⟩ : Fin (d + 1)) = j.castSucc from Fin.ext rfl, pow_succ']; ring
  rw [hsplit, hsum1, hsum2]
  exact pHatRaw_eq_of_reps hμ hno p ht (S.lift_mem x) (S.lift_ne_zero x)
    (SHat.lift_mem x) (SHat.lift_ne_zero x)
    ((bilin_eq_zero_iff_of_line (rep_mem_line (SHat.f x)) (SHat.f x).rep_ne_zero
      (SHat.lift_mem x) (SHat.lift_ne_zero x) (p.eval μ x)).mp (hortho x))

/-- Every coefficient section `backlundCoeff B S SHat μ p k` is manifold-differentiable. -/
theorem backlundCoeff_mdifferentiable {B : LinearMap.BilinForm ℝ V}
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ)
    (hno : ∀ x : M, B.NotOrthoLines (S.f x) (SHat.f x))
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d) (k : Fin (d + 1)) :
    MDifferentiable I 𝓘(ℝ, V) (backlundCoeff B S SHat μ p k) := by
  by_cases hk : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk
    rw [show backlundCoeff B S SHat μ p 0 = p.coeff 0 from funext (backlundCoeff_zero B S SHat μ p)]
    exact p.coeff_smooth 0
  · have htail : MDifferentiable I 𝓘(ℝ, V)
        (fun y ↦ ∑ ι : Fin (d + 1), if k.1 ≤ ι.1 then (μ ^ (ι.1 - k.1)) • p.coeff ι y else 0) :=
      fun y ↦ by
        have hsum : MDifferentiableAt I 𝓘(ℝ, V)
            (∑ ι : Fin (d + 1), fun z ↦ if k.1 ≤ ι.1 then (μ ^ (ι.1 - k.1)) • p.coeff ι z else 0)
            y := MDifferentiableAt.sum fun ι _ ↦ by
          by_cases hle : k.1 ≤ ι.1
          · simpa [hle, Pi.smul_def] using (p.coeff_smooth ι y).const_smul (μ ^ (ι.1 - k.1))
          · simpa [hle] using mdifferentiableAt_const (c := (0 : V))
        rwa [show (∑ ι : Fin (d + 1),
            fun z ↦ if k.1 ≤ ι.1 then (μ ^ (ι.1 - k.1)) • p.coeff ι z else 0) = fun z ↦
          ∑ ι : Fin (d + 1), if k.1 ≤ ι.1 then (μ ^ (ι.1 - k.1)) • p.coeff ι z else 0 from
          funext fun z ↦ by simp] at hsum
    have h1 := mdifferentiable_bilin_div_smul hno htail SHat.lift_mdifferentiable
      S.lift_mdifferentiable 1
    have h2 := mdifferentiable_bilin_div_smul hno (p.coeff_smooth ⟨k.1 - 1, by omega⟩)
      S.lift_mdifferentiable SHat.lift_mdifferentiable μ⁻¹
    rw [show backlundCoeff B S SHat μ p k = fun y ↦ p.coeff k y -
        (1 * (B (∑ ι : Fin (d + 1), if k.1 ≤ ι.1 then (μ ^ (ι.1 - k.1)) • p.coeff ι y else 0)
          (SHat.lift y) / B (S.lift y) (SHat.lift y))) • S.lift y -
        (μ⁻¹ * (B (p.coeff ⟨k.1 - 1, by omega⟩ y) (S.lift y) /
          B (S.lift y) (SHat.lift y))) • SHat.lift y from
      funext fun y ↦ by simp [backlundCoeff, hk]]
    exact fun y ↦ ((p.coeff_smooth k y).sub (h1 y)).sub (h2 y)

/-- Constructed degree-`d` polynomial conserved quantity `pHat` on `SHat` associated to a Darboux
pair `(S, SHat)` with parameter `μ` and a polynomial conserved quantity `p` on `S` satisfying
`p(μ) ⊥ fHat`. -/
def backlundPoly {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0) :
    PolynomialConservedQuantity I M SHat.eta d where
  coeff := backlundCoeff B S SHat μ p
  coeff_smooth := backlundCoeff_mdifferentiable S SHat μ hD.not_ortho p
  parallel := by
    have hc_diff := backlundCoeff_mdifferentiable S SHat μ hD.not_ortho p
    intro t x v
    let a : Fin (d + 2) → V := fun j ↦
      if h : j.1 ≤ d then mvfderiv I (backlundCoeff B S SHat μ p ⟨j.1, Nat.lt_succ_of_le h⟩) x v
      else 0
    let b : Fin (d + 2) → V := fun j ↦
      if h : 0 < j.1 then SHat.eta.1 x ![v] (backlundCoeff B S SHat μ p ⟨j.1 - 1, by omega⟩ x)
      else 0
    have hpoly_eq (s : ℝ) : assocConn SHat.eta s
        (fun y ↦ ∑ k : Fin (d + 1), (s ^ k.1) • backlundCoeff B S SHat μ p k y) x v =
        ∑ j : Fin (d + 2), (s ^ j.1) • (a j + b j) := by
      have ha_sum : ∑ j : Fin (d + 2), (s ^ j.1) • a j =
          ∑ k : Fin (d + 1), (s ^ k.1) • mvfderiv I (backlundCoeff B S SHat μ p k) x v := by
        rw [Fin.sum_univ_castSucc,
          show a (Fin.last (d + 1)) = 0 from dite_eq_right_iff.mpr fun h ↦ by simp at h,
          smul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hle : k.1 ≤ d := Nat.lt_succ_iff.mp k.isLt
        rw [show a (Fin.castSucc k) = mvfderiv I (backlundCoeff B S SHat μ p k) x v by
          simp only [a, Fin.val_castSucc, Fin.eta]
          exact dite_eq_left_iff.mpr fun h ↦ absurd hle h, Fin.val_castSucc]
      have hb_sum : ∑ j : Fin (d + 2), (s ^ j.1) • b j = s • (SHat.eta.1 x ![v]
            (∑ k : Fin (d + 1), (s ^ k.1) • backlundCoeff B S SHat μ p k x)) := by
        rw [Fin.sum_univ_succ,
          show b 0 = 0 from dite_eq_right_iff.mpr fun h ↦ by simp at h,
          smul_zero, zero_add, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpos : 0 < k.succ.1 := Nat.succ_pos k.1
        have hidx : (⟨k.succ.1 - 1, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by simp)
        rw [show b k.succ = SHat.eta.1 x ![v] (backlundCoeff B S SHat μ p k x) by
          simp only [b, dite_eq_left_iff.mpr fun h ↦ absurd hpos h, hidx],
          Fin.val_succ, pow_succ', map_smul, mul_smul]
      have hderiv : mvfderiv I (fun y ↦ ∑ k : Fin (d + 1), (s ^ k.1) •
            backlundCoeff B S SHat μ p k y) x v =
          ∑ k : Fin (d + 1), (s ^ k.1) • mvfderiv I (backlundCoeff B S SHat μ p k) x v := by
        change mvfderiv I (fun y ↦ ∑ k : Fin (d + 1), ((s ^ k.1) • backlundCoeff B S SHat μ p k) y)
            x v = _
        rw [TauCeti.mvfderiv_fun_sum fun k _ ↦ (hc_diff k x).const_smul (s ^ k.1)]
        simp only [sum_apply, TauCeti.mvfderiv_const_smul_field, smul_apply]
      rw [assocConn_apply, hderiv, ← ha_sum, ← hb_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_add]
    have hcoeff_zero : (fun j ↦ a j + b j) = fun _ ↦ (0 : V) :=
      fin_poly_eq_of_ne (fun j ↦ a j + b j) (fun _ ↦ 0) (μ := μ) fun s hs ↦ by
        rw [← hpoly_eq s, show (fun y ↦ ∑ k : Fin (d + 1), (s ^ k.1) •
            backlundCoeff B S SHat μ p k y) = pHatRaw B S SHat μ p s from funext fun y ↦
          backlundCoeff_eval_eq_pHatRaw S SHat hD.μ_ne_zero hD.not_ortho p hortho s hs y,
          pHatRaw_parallel hB hD p s hs x v]; simp
    rw [hpoly_eq t]; simp [congrFun hcoeff_zero]

/-- The `k`-th coefficient of `backlundPoly` is `backlundCoeff`. -/
theorem backlundPoly_coeff {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0) (k : Fin (d + 1)) (x : M) :
    (backlundPoly hB hD p hortho).coeff k x = backlundCoeff B S SHat μ p k x := by rfl

/-- The constant term of `backlundPoly` agrees with `p^{(0)}`. -/
@[simp]
theorem backlundPoly_coeff_zero {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0) (x : M) :
    (backlundPoly hB hD p hortho).coeff 0 x = p.coeff 0 x := by rfl

/-- For every `t ≠ μ`, `(backlundPoly hB hD p hortho).eval t x` equals
`Γ_f^{f̂}(1 - t / μ) p(t)(x)`. -/
theorem backlundPoly_eval_eq_pHatRaw {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0) (t : ℝ) (ht : t ≠ μ) (x : M) :
    (backlundPoly hB hD p hortho).eval t x =
      B.lorentzBoost (S.f x) (SHat.f x) (1 - t / μ) (p.eval t x) := by
  simp only [PolynomialConservedQuantity.eval_apply, backlundPoly_coeff]
  exact backlundCoeff_eval_eq_pHatRaw S SHat hD.μ_ne_zero hD.not_ortho p hortho t ht x

/-- Pointwise non-vanishing of `p` is preserved by `backlundPoly`. -/
theorem backlundPoly_nonzero {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0) (x : M)
    (hpnz : ∃ ι : Fin (d + 1), p.coeff ι x ≠ 0) :
    ∃ ι : Fin (d + 1), (backlundPoly hB hD p hortho).coeff ι x ≠ 0 := by
  by_contra hzero; push Not at hzero
  have hp_zero : (fun ι : Fin (d + 1) ↦ p.coeff ι x) = fun _ ↦ 0 :=
    fin_poly_eq_of_ne (fun ι ↦ p.coeff ι x) (fun _ ↦ 0) (μ := μ) fun t ht ↦ by
      have hlam : 1 - t / μ ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ ht ((div_eq_one_iff_eq hD.μ_ne_zero).mp heq.symm)
      let G := lorentzBoostEquiv B hB (S.null_line x) (SHat.null_line x) (hD.not_ortho x)
        (1 - t / μ) hlam
      have hGt : G (p.eval t x) = 0 := by
        change B.lorentzBoost (S.f x) (SHat.f x) (1 - t / μ) (p.eval t x) = 0
        rw [← backlundPoly_eval_eq_pHatRaw hB hD p hortho t ht x,
          PolynomialConservedQuantity.eval_apply]
        simp only [hzero, smul_zero, Finset.sum_const_zero]
      simpa [PolynomialConservedQuantity.eval_apply] using
        G.injective (hGt.trans (map_zero G).symm)
  rcases hpnz with ⟨ι, hι⟩; exact hι (congrFun hp_zero ι)

/-- Leading-coefficient preservation: `(backlundPoly hB hD p hortho).coeff d x ≠ 0` whenever
either `d = 0` with `p^{(0)}(x) ≠ 0`, or `p^{(d)}(x) ∉ f(x)`. -/
theorem backlundPoly_top_ne_zero {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (hortho : ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0) (x : M)
    (htop : (d = 0 ∧ p.coeff 0 x ≠ 0) ∨
      p.coeff ⟨d, Nat.lt_succ_self d⟩ x ∉ (S.f x).submodule) :
    (backlundPoly hB hD p hortho).coeff ⟨d, Nat.lt_succ_self d⟩ x ≠ 0 := by
  by_cases hd : d = 0
  · subst hd
    rw [show (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 from rfl, backlundPoly_coeff_zero]
    exact htop.elim And.right fun hn h0 ↦ hn (h0.symm ▸ (S.f x).submodule.zero_mem)
  · have hnotmem := htop.resolve_left fun h ↦ hd h.1
    intro hzero; set v := S.lift x; set vHat := SHat.lift x; set den := B v vHat
    have hden : den ≠ 0 := (B.notOrthoLines_iff_of_mem (S.lift_mem x) (S.lift_ne_zero x)
      (SHat.lift_mem x) (SHat.lift_ne_zero x)).mp (hD.not_ortho x)
    have htail : (∑ ι : Fin (d + 1), if d ≤ ι.1 then (μ ^ (ι.1 - d)) • p.coeff ι x else 0) =
        p.coeff ⟨d, Nat.lt_succ_self d⟩ x := by
      rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
      · simp
      · intro ι _ hι; simp [show ¬ d ≤ ι.1 from fun hle ↦ hι (Fin.ext (by dsimp; omega))]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hcoeff_eq : p.coeff ⟨d, Nat.lt_succ_self d⟩ x -
        (B (p.coeff ⟨d, Nat.lt_succ_self d⟩ x) vHat / den) • v -
        (μ⁻¹ * (B (p.coeff ⟨d - 1, by omega⟩ x) v / den)) • vHat = 0 := by
      rw [backlundPoly_coeff] at hzero; simpa [backlundCoeff, hd, htail] using hzero
    have hBv := congrArg (fun w ↦ B w v) hcoeff_eq
    have hvv : B v v = 0 := isNullLine_apply (S.null_line x) (S.lift_mem x)
    have hptop : B (p.coeff ⟨d, Nat.lt_succ_self d⟩ x) v = 0 := p.top_ortho_lift x
    have hvHatv : B vHat v = den := hB.eq vHat v
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hptop, hvv, hvHatv, map_zero, LinearMap.zero_apply, mul_zero,
      sub_zero, zero_sub, neg_eq_zero] at hBv
    rw [(mul_eq_zero.mp hBv).resolve_right hden, zero_smul, sub_zero] at hcoeff_eq
    exact hnotmem (sub_eq_zero.mp hcoeff_eq ▸ (S.f x).submodule.smul_mem _ (S.lift_mem x))

omit [FiniteDimensional ℝ V] in
/-- **Definition 2.6 (Witnessed Bäcklund transformation)**: `SHat` is a Bäcklund transform of
`S` with parameter `μ` witnessed by a pointwise nonzero degree-`d` polynomial conserved quantity
`p` of `S` satisfying `p(μ) ⊥ fHat`. -/
@[expose] def IsBacklundTransformWith {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ) {d : ℕ}
    (p : PolynomialConservedQuantity I M S.eta d) : Prop :=
  IsDarbouxPair hB S SHat μ ∧ (∀ x : M, ∃ ι : Fin (d + 1), p.coeff ι x ≠ 0) ∧
    (∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0)

omit [FiniteDimensional ℝ V] in
/-- **Definition 2.6 (Bäcklund transformation)**: `SHat` is a Bäcklund transform of a special
isothermic surface `S` of type `d` with parameter `μ`. -/
@[expose] def IsBacklundTransform {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S SHat : SmoothIsothermicSurface B I M) (μ : ℝ) (d : ℕ) : Prop :=
  ∃ p : PolynomialConservedQuantity I M S.eta d, IsBacklundTransformWith hB S SHat μ p

/-- Every Bäcklund transform `SHat` of a special isothermic surface of type `d` is itself a
special isothermic surface of type `d` (Definition 2.6). -/
theorem IsBacklundTransform.isSpecialIsothermic {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} {d : ℕ}
    (hBck : IsBacklundTransform hB S SHat μ d) : IsSpecialIsothermic SHat d := by
  rcases hBck with ⟨p, hD, hpnz, hortho⟩
  exact ⟨backlundPoly hB hD p hortho, fun x ↦ backlundPoly_nonzero hB hD p hortho x (hpnz x)⟩

private theorem ode_zero_of_hasDerivAt {u a : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ U) (ha : ContinuousOn a U)
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (a s * u s) s) (hu0 : u 0 = 0) : u 1 = 0 := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-(∫ τ in (0 : ℝ)..s, a τ)) * u s
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 s := fun s hs ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right
      ((ha.mono (Set.Icc_subset_Icc_right hs.2 |>.trans hIcc)).intervalIntegrable_of_Icc hs.1)
      (ha.stronglyMeasurableAtFilter hU s (hIcc hs)) (ha.continuousAt (hU.mem_nhds (hIcc hs)))
    convert hint.neg.exp.mul (hu s hs) using 1; ring
  have hF_const : F 1 = F 0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hF_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc (by norm_num) s hs)]; ext; simp)
    ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
  exact (mul_eq_zero.mp (hF_const.trans (by simp [F, hu0]))).resolve_left (Real.exp_ne_zero _)

omit [FiniteDimensional ℝ V] in
private theorem smoothForm_pullback_continuousAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : SmoothForm I M F 1) {φ : ℝ → M} {s : ℝ} (hφ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 φ s) :
    ContinuousAt (fun t : ℝ ↦ α.1 (φ t)
      ![mfderiv 𝓘(ℝ, ℝ) I φ t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))]) s := by
  have hpb := (((TauCeti.isSmoothForm_def ∞ α.1).mp α.isSmoothForm (φ s)).of_le
    (by simp : (0 : WithTop ℕ∞) ≤ ∞)).mpullback_form hφ (by norm_num)
  have hcont0 := (contDiffWithinAt_univ.mp
    (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      hpb.contMDiffWithinAt)).continuousAt
  refine ((ContinuousAlternatingMap.apply ℝ ℝ F (![(1 : ℝ)] : Fin 1 → ℝ)).continuous.continuousAt
    |>.comp hcont0).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  have h1 := TauCeti.mpullback_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (F := F) φ α.1 t
    ![(NormedSpace.fromTangentSpace t).symm (1 : ℝ)]
  exact h1.trans (by congr 1; ext i; fin_cases i; rfl)

/-- **Single-point orthogonality propagation**: on a boundaryless preconnected manifold `M`,
if `(S, SHat)` is a Darboux pair with parameter `μ` and `p` is a polynomial conserved quantity of
`S` satisfying `p(μ)(x₀) ⊥ fHat(x₀)` at a single point `x₀`, then `p(μ)(x) ⊥ fHat(x)` for every
`x : M`. -/
theorem backlund_ortho_at_point_implies_forall {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    [I.Boundaryless] [PreconnectedSpace M]
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (x₀ : M) (h₀ : B (p.eval μ x₀) (SHat.f x₀).rep = 0) :
    ∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0 := by
  let h : M → ℝ := fun x ↦ B (p.eval μ x) (SHat.lift x)
  suffices hall : ∀ x : M, h x = 0 from fun x ↦
    (bilin_eq_zero_iff_of_line (rep_mem_line (SHat.f x)) (SHat.f x).rep_ne_zero
      (SHat.lift_mem x) (SHat.lift_ne_zero x) (p.eval μ x)).mpr (hall x)
  let Z : Set M := {x : M | h x = 0}
  have hZ_closed : IsClosed Z := isClosed_eq
    (mdifferentiable_bilin B (p.eval_mdifferentiable μ) SHat.lift_mdifferentiable).continuous
    continuous_const
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]; intro x₁ hx₁
    let e := extChartAt I x₁; set y₁ : E := e x₁
    have htarget : IsOpen e.target := isOpen_extChartAt_target x₁
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp htarget y₁ (mem_extChartAt_target x₁)
    have hnbhd : e.source ∩ e ⁻¹' Metric.ball y₁ r ∈ 𝓝 x₁ :=
      Filter.inter_mem (extChartAt_source_mem_nhds x₁)
        ((continuousAt_extChartAt x₁).preimage_mem_nhds (Metric.ball_mem_nhds y₁ hr_pos))
    refine Filter.mem_of_superset hnbhd fun x ⟨hx_src, hx_ball⟩ ↦ ?_
    set y : E := e x; let γ : ℝ → E := fun s ↦ y₁ + s • (y - y₁)
    let φ : ℝ → M := fun s ↦ e.symm (γ s); let U : Set ℝ := γ ⁻¹' Metric.ball y₁ r
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage (by fun_prop : Continuous γ)
    have hIcc_U : Set.Icc (0 : ℝ) 1 ⊆ U := fun s hs ↦ by
      change dist (y₁ + s • (y - y₁)) y₁ < r
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖y - y₁‖ ≤ 1 * ‖y - y₁‖ := by gcongr; exact hs.2
        _ = ‖y - y₁‖ := one_mul _
        _ < r := by simpa [dist_eq_norm] using hx_ball
    have hφ_smooth : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ, ℝ) I 2 φ s := fun s hs ↦
      ((contMDiffOn_extChartAt_symm x₁).contMDiffAt (htarget.mem_nhds (hr_sub hs))).comp s
        (contMDiffAt_iff_contDiffAt.mpr
          (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
    have hφ_mdiff : ∀ s ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ) I φ s := fun s hs ↦
      (hφ_smooth s hs).mdifferentiableAt (by norm_num)
    let e₁ (s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s := (NormedSpace.fromTangentSpace s).symm (1 : ℝ)
    let v : ∀ s : ℝ, TangentSpace I (φ s) := fun s ↦ mfderiv 𝓘(ℝ, ℝ) I φ s (e₁ s)
    let a : ℝ → ℝ := fun s ↦ B (assocConn S.eta μ SHat.lift (φ s) (v s)) (S.lift (φ s)) /
      B (SHat.lift (φ s)) (S.lift (φ s))
    have hmvf : ∀ {g : M → V}, MDifferentiable I 𝓘(ℝ, V) g → ∀ s ∈ U,
        HasDerivAt (g ∘ φ) (mvfderiv I g (φ s) (v s)) s := fun {g} hg s hs ↦ by
      have h1 := DFunLike.congr_fun
        (mvfderiv_comp (I := I) (I' := 𝓘(ℝ, ℝ)) (f := φ) (g := g) s (hg (φ s)) (hφ_mdiff s hs))
        (e₁ s)
      rw [mvfderiv_eq_fderiv] at h1
      rw [← (by simpa [fderiv_apply_one_eq_deriv, e₁, v] using h1 :
        deriv (g ∘ φ) s = mvfderiv I g (φ s) (v s))]
      exact ((hg (φ s)).comp s (hφ_mdiff s hs)).differentiableAt.hasDerivAt
    have hden_ne : ∀ s : ℝ, B (SHat.lift (φ s)) (S.lift (φ s)) ≠ 0 := fun s ↦ by
      rw [hB.eq]
      exact (B.notOrthoLines_iff_of_mem (S.lift_mem (φ s)) (S.lift_ne_zero (φ s))
        (SHat.lift_mem (φ s)) (SHat.lift_ne_zero (φ s))).mp (hD.not_ortho (φ s))
    have ha_cont : ContinuousOn a U := fun s hs ↦ ContinuousAt.continuousWithinAt <| by
      have hφ_cont := (hφ_mdiff s hs).continuousAt
      have hSHat_c2 : ContDiffAt ℝ 2 (SHat.lift ∘ φ) s := contMDiffAt_iff_contDiffAt.mp
        (((SHat.lift_smooth (φ s)).of_le (by simp)).comp s (hφ_smooth s hs))
      have hderiv_cont : ContinuousAt (fun t ↦ deriv (SHat.lift ∘ φ) t) s := by
        simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
          (ContinuousLinearMap.apply ℝ V (1 : ℝ)).continuous.continuousAt.comp
            (hSHat_c2.continuousAt_fderiv (by norm_num))
      have hmvf_cont : ContinuousAt (fun t ↦ mvfderiv I SHat.lift (φ t) (v t)) s :=
        hderiv_cont.congr <| by
          filter_upwards [hU_open.mem_nhds hs] with t ht
          exact (hmvf SHat.lift_mdifferentiable t ht).deriv
      have heta_op := smoothForm_pullback_continuousAt S.eta (hφ_smooth s hs)
      have hSHat_cont := (SHat.lift_mdifferentiable (φ s)).continuousAt.comp hφ_cont
      have hS_cont := (S.lift_mdifferentiable (φ s)).continuousAt.comp hφ_cont
      have hconn_cont : ContinuousAt (fun t ↦ assocConn S.eta μ SHat.lift (φ t) (v t)) s :=
        hmvf_cont.add ((continuousAt_const (y := μ)).smul (heta_op.clm_apply hSHat_cont))
      exact (((bilinCLM B).continuous.continuousAt.comp hconn_cont).clm_apply hS_cont).div
        (((bilinCLM B).continuous.continuousAt.comp hSHat_cont).clm_apply hS_cont) (hden_ne s)
    have hu_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h ∘ φ) (a s * (h ∘ φ) s) s := fun s hs ↦ by
      have hbilin_d := ((bilinCLM B).hasFDerivAt.comp_hasDerivAt s
        (hmvf (p.eval_mdifferentiable μ) s (hIcc_U hs))).clm_apply
        (hmvf SHat.lift_mdifferentiable s (hIcc_U hs))
      have hpar_SHat : assocConn S.eta μ SHat.lift (φ s) (v s) = a s • SHat.lift (φ s) := by
        rcases Submodule.mem_span_singleton.mp
          ((line_submodule_eq_span (SHat.lift_mem (φ s)) (SHat.lift_ne_zero (φ s))) ▸
            hD.parallel (φ s) (v s)) with ⟨c, hc⟩
        have hBval := congrArg (fun w ↦ B w (S.lift (φ s))) hc
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hBval
        rw [← hc, show c = a s by simp only [a, ← hBval, mul_div_cancel_right₀ _ (hden_ne s)]]
      have hpar_p : mvfderiv I (p.eval μ) (φ s) (v s) =
          -(μ • S.eta.1 (φ s) ![v s] (p.eval μ (φ s))) :=
        eq_neg_of_add_eq_zero_left (p.parallel μ (φ s) (v s))
      have hval : bilinCLM B (mvfderiv I (p.eval μ) (φ s) (v s)) ((SHat.lift ∘ φ) s) +
          (bilinCLM B ∘ p.eval μ ∘ φ) s (mvfderiv I SHat.lift (φ s) (v s)) =
          a s * (h ∘ φ) s := by
        change B (mvfderiv I (p.eval μ) (φ s) (v s)) (SHat.lift (φ s)) +
          B (p.eval μ (φ s)) (mvfderiv I SHat.lift (φ s) (v s)) =
          a s * B (p.eval μ (φ s)) (SHat.lift (φ s))
        rw [hpar_p, eq_sub_of_add_eq hpar_SHat]
        simp only [map_sub, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
          smul_eq_mul]
        linear_combination -μ * S.eta_skew hB (φ s) (v s) (p.eval μ (φ s)) (SHat.lift (φ s))
      exact hval ▸ hbilin_d
    have hu0 : (h ∘ φ) 0 = 0 := by
      rw [Function.comp_apply, show φ 0 = x₁ by simp [φ, γ, y₁, e]]; exact hx₁
    have hφ1 : φ 1 = x := by
      simpa [φ, show γ 1 = e x by simp [γ, y, y₁]] using e.left_inv hx_src
    simpa [Z, Function.comp_apply, hφ1] using
      ode_zero_of_hasDerivAt hU_open hIcc_U ha_cont hu_deriv hu0
  have hZ_univ : Z = Set.univ := IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨x₀,
    (bilin_eq_zero_iff_of_line (rep_mem_line (SHat.f x₀)) (SHat.f x₀).rep_ne_zero
      (SHat.lift_mem x₀) (SHat.lift_ne_zero x₀) (p.eval μ x₀)).mp h₀⟩
  intro x; have hx : x ∈ Z := hZ_univ ▸ Set.mem_univ x; exact hx

end BacklundTransformations

end Papers.arxiv_2603_21870
