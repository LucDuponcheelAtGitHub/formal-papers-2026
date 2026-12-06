/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Shared Definitions, Scaling, Parameter Partition, and Cut-Offs (`arXiv:2609.13738` v1)

This module introduces the foundational objects from Sections 1 and 2 of:

> Wenguo Liang and Zhengce Zhang, *Gradient estimates and Liouville-type theorems for the
> semilinear elliptic equation involving the nonlinear gradient source*, `arXiv:2609.13738` (v1),
> distributed under Creative Commons Attribution 4.0 International (`CC BY 4.0`; see
> `SOURCE_LICENSE.txt`).

## Main declarations

* `Papers.arxiv_2609_13738.gradLevelSet`: the gradient level set `Ω_A = {x ∈ Ω | ‖∇u(x)‖ = A}`.
* `Papers.arxiv_2609_13738.IsWeakSolutionEq1`: `C¹` positive weak solutions of
  `-Δu = u^p + M |∇u|^q` (`N ≥ 2`, `M > 0`, `|∇u|^q ∈ L¹_loc(Ω)`, `volume Ω_0 = 0` for `q < 0`).
* `Papers.arxiv_2609_13738.IsWeakSolutionFG`: `C¹` nonnegative weak solutions of
  `-Δu = f(u) + g(∇u)` with continuous nonlinearities `f ∈ C([0, ∞))`, `g ∈ C(ℝ^N)`.
* `Papers.arxiv_2609_13738.scaleSol` and `scaleSol_isWeakSolutionEq1`: scaling
  `u_λ(x) = λ^{2/(p-1)} u(λx)`, transformed PDE, and scale invariance iff `q = 2p/(p+1)`.
* `Papers.arxiv_2609_13738.inG1`..`inG6` and `mem_region_partition`: the six parameter regions
  partitioning `ℝ²` (`N ≥ 2`).
* `Papers.arxiv_2609_13738.critM0`: the critical threshold `M_0(N, p)`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section WeakSolutions

/-- The gradient level set `Ω_A := {x ∈ Ω | ‖∇u(x)‖ = A}`. -/
@[expose]
def gradLevelSet {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (A : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) | ‖∇ u x‖ = A}

lemma mem_gradLevelSet_iff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {A : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ gradLevelSet u Ω A ↔ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧ ‖∇ u x‖ = A := by
  rfl

/-- Positive `C¹` weak solution to `-Δu = u^p + M |∇u|^q` on an open set `Ω ⊆ ℝ^N` (`N ≥ 2`,
`M > 0`), with `|∇u|^q ∈ L¹_loc(Ω)` (and `volume Ω_0 = 0` when `q < 0` so the singular term is
finite a.e.). -/
structure IsWeakSolutionEq1 (N : ℕ) (M p q : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop where
  dim_ge_two : 2 ≤ N
  M_pos : 0 < M
  contDiffOn : ContDiffOn ℝ 1 u Ω
  pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < u x
  locInt : LocallyIntegrableOn (fun x ↦ ‖∇ u x‖ ^ q) Ω volume
  null_gradZero : q < 0 → volume (gradLevelSet u Ω 0) = 0
  weak_eq : ∀ φ : 𝓓(Ω, ℝ),
    ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x, (u x ^ p + M * ‖∇ u x‖ ^ q) * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x

/-- Restriction of a weak solution of `-Δu = u^p + M |∇u|^q` to an open subset `U ≤ Ω`. -/
theorem IsWeakSolutionEq1.mono {N : ℕ} {M p q : ℝ}
    {U Ω : Opens (EuclideanSpace ℝ (Fin N))} (hU : U ≤ Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionEq1 N M p q Ω u) :
    IsWeakSolutionEq1 N M p q U u where
  dim_ge_two := hu.dim_ge_two
  M_pos := hu.M_pos
  contDiffOn := hu.contDiffOn.mono hU
  pos x hx := hu.pos x (hU hx)
  locInt := hu.locInt.mono_set hU
  null_gradZero hq := by
    have hsub : gradLevelSet u U 0 ⊆ gradLevelSet u Ω 0 := fun x hx ↦ ⟨hU hx.1, hx.2⟩
    exact measure_mono_null hsub (hu.null_gradZero hq)
  weak_eq φ := by
    let φ' : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
    exact hu.weak_eq φ'

/-- Nonnegative `C¹` weak solution to `-Δu = f(u) + g(∇u)` on `Ω ⊆ ℝ^N` (`N ≥ 2`), where
`f ∈ C([0, ∞))` and `g ∈ C(ℝ^N)`. -/
structure IsWeakSolutionFG (N : ℕ) (f : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop where
  dim_ge_two : 2 ≤ N
  f_cont : ContinuousOn f (Set.Ici 0)
  g_cont : Continuous g
  contDiffOn : ContDiffOn ℝ 1 u Ω
  nonneg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ u x
  weak_eq : ∀ φ : 𝓓(Ω, ℝ),
    ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x, (f (u x) + g (∇ u x)) * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x

/-- Restriction of a weak solution of `-Δu = f(u) + g(∇u)` to an open subset `U ≤ Ω`. -/
theorem IsWeakSolutionFG.mono {N : ℕ} {f : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {U Ω : Opens (EuclideanSpace ℝ (Fin N))} (hU : U ≤ Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionFG N f g Ω u) :
    IsWeakSolutionFG N f g U u where
  dim_ge_two := hu.dim_ge_two
  f_cont := hu.f_cont
  g_cont := hu.g_cont
  contDiffOn := hu.contDiffOn.mono hU
  nonneg x hx := hu.nonneg x (hU hx)
  weak_eq φ := by
    let φ' : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
    exact hu.weak_eq φ'

/-- Existence of a nonnegative smooth compactly supported test function `φ ∈ 𝓓(⊤, ℝ)` with
strictly positive integral (`0 < ∫ φ`), used to rule out positive constant weak solutions on
`ℝ^N`. -/
theorem exists_testFunction_nonneg_integral_pos (N : ℕ) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      (∀ x, 0 ≤ φ x) ∧ 0 < ∫ x, (φ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
    ⟨⇑b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩
  refine ⟨φ, fun x ↦ b.nonneg, ?_⟩
  have hint : Integrable (b : EuclideanSpace ℝ (Fin N) → ℝ) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  change 0 < ∫ x, (b : EuclideanSpace ℝ (Fin N) → ℝ) x
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ b.nonneg) hint]
  have hsub : ball (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ Function.support b := fun x hx ↦ by
    rw [Function.mem_support, b.one_of_mem_closedBall (ball_subset_closedBall hx)]
    exact one_ne_zero
  exact lt_of_lt_of_le (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) zero_lt_one)
    (measure_mono hsub)

/-- Weak nonexistence of positive constant solutions to `-Δu = u^p + M |∇u|^q` on `ℝ^N`. -/
theorem not_isWeakSolutionEq1_const_univ {N : ℕ} {M p q c : ℝ} (hc : 0 < c)
    (hu : IsWeakSolutionEq1 N M p q ⊤ (fun _ ↦ c)) : False := by
  obtain ⟨φ, hφ_nn, hφ_int⟩ := exists_testFunction_nonneg_integral_pos N
  have hwe := hu.weak_eq φ
  have hgrad0 : ∀ x, ∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x = 0 := fun x ↦
    gradient_const x c
  simp only [hgrad0, inner_zero_left, integral_zero, norm_zero] at hwe
  have hint1 : Integrable (fun x ↦ c ^ p * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) volume :=
    (continuous_const.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have hint2 : Integrable
      (fun x ↦ (c ^ p + M * (0 : ℝ) ^ q) * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) volume :=
    (continuous_const.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have hmono : ∫ x, c ^ p * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x ≤
      ∫ x, (c ^ p + M * (0 : ℝ) ^ q) * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
    refine integral_mono hint1 hint2 fun x ↦ ?_
    have hM0 : 0 ≤ M * (0 : ℝ) ^ q := mul_nonneg hu.M_pos.le (Real.rpow_nonneg le_rfl _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM0) (hφ_nn x)
  have hpos : 0 < ∫ x, c ^ p * (φ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
    rw [integral_const_mul]
    exact mul_pos (Real.rpow_pos_of_pos hc p) hφ_int
  linarith

end WeakSolutions

section Scaling

private lemma tsupport_gradient_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) :
    tsupport (∇ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hxf
  have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxf
  have hf0 : fderiv ℝ f =ᶠ[𝓝 x] 0 := by
    filter_upwards [h0.eventuallyEq_nhds] with y hy
    have heq : fderiv ℝ f y = fderiv ℝ (0 : E → ℝ) y := hy.fderiv_eq
    simpa [Pi.zero_def] using heq
  have hg0 : ∇ f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf0] with y hy
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y) = 0
    rw [hy]
    simp
  exact hx (by simpa using hg0.eq_of_nhds)

/-- Scaling of a function `u_λ(x) = λ^{2/(p-1)} u(λ x)` from the introduction. -/
@[expose]
def scaleSol {N : ℕ} (p lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x ↦ lam ^ (2 / (p - 1)) * u (lam • x)

lemma scaleSol_def {N : ℕ} (p lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    scaleSol p lam u x = lam ^ (2 / (p - 1)) * u (lam • x) := by rfl

private lemma hasGradientAt_comp_add_smul {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hu : ContDiffOn ℝ 1 u Ω) (a lam : ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin N)) (hy : x₀ + lam • y ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    HasGradientAt (fun z ↦ lam ^ a * u (x₀ + lam • z))
      ((lam ^ a * lam) • ∇ u (x₀ + lam • y)) y := by
  have hu_diff : DifferentiableAt ℝ u (x₀ + lam • y) :=
    (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hy)
  have hmap : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + lam • z)
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
    ((hasFDerivAt_id y).const_smul lam).const_add x₀
  have h1 := (hu_diff.hasFDerivAt.comp y hmap).const_mul (lam ^ a)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [mul_assoc])

/-- General affine change-of-variables lemma for the weak energy form of `-Δu = F`. If
`v(y) = lam^a * u(x₀ + lam • y)` on `U`, where `x₀ + lam • U ⊆ Ω` and `0 < lam`, then
`v ∈ C¹(U)` and `∫ ⟪∇v, ∇φ⟫ = ∫ (lam^{a+2} * F(x₀ + lam • y)) φ(y)` for all `φ ∈ 𝓓(U, ℝ)`. -/
theorem weak_eq_comp_add_smul {N : ℕ} {Ω U : Opens (EuclideanSpace ℝ (Fin N))}
    {u F : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (a lam : ℝ) (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hmap : ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin N))), x₀ + lam • y ∈ (Ω : Set _))
    (hwe : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x, ⟪∇ u x, ∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        ∫ x, F x * (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x) :
    ContDiffOn ℝ 1 (fun y ↦ lam ^ a * u (x₀ + lam • y)) U ∧
      (∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin N))),
        ∇ (fun z ↦ lam ^ a * u (x₀ + lam • z)) y = (lam ^ (a + 1)) • ∇ u (x₀ + lam • y)) ∧
      (∀ φ : 𝓓(U, ℝ),
        ∫ y, ⟪∇ (fun z ↦ lam ^ a * u (x₀ + lam • z)) y,
            ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) y⟫_ℝ =
          ∫ y, (lam ^ (a + 2) * F (x₀ + lam • y)) * (φ : EuclideanSpace ℝ (Fin N) → ℝ) y) := by
  have haff : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + lam • z) :=
    contDiff_const.add (contDiff_id.const_smul lam)
  have hv_c1 : ContDiffOn ℝ 1 (fun y ↦ lam ^ a * u (x₀ + lam • y)) U :=
    contDiffOn_const.mul (hu.comp haff.contDiffOn fun y hy ↦ hmap y hy)
  have hv_grad : ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin N))),
      ∇ (fun z ↦ lam ^ a * u (x₀ + lam • z)) y = (lam ^ (a + 1)) • ∇ u (x₀ + lam • y) := by
    intro y hy
    rw [(hasGradientAt_comp_add_smul hu a lam x₀ y (hmap y hy)).gradient,
      Real.rpow_add hlam, Real.rpow_one]
  refine ⟨hv_c1, hv_grad, fun φ ↦ ?_⟩
  let Ainv : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ lam⁻¹ • (x - x₀)
  have hAinv_cd : ContDiff ℝ ∞ Ainv :=
    (contDiff_id.sub contDiff_const).const_smul lam⁻¹
  let ψfun : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (φ : _ → ℝ) (Ainv x)
  have hψ_cd : ContDiff ℝ ∞ ψfun := φ.contDiff.comp hAinv_cd
  let hAinv_homeo : Homeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) :=
    { toFun := Ainv
      invFun := fun y ↦ x₀ + lam • y
      left_inv := fun x ↦ by simp [Ainv, smul_smul, mul_inv_cancel₀ hlam.ne']
      right_inv := fun y ↦ by simp [Ainv, smul_smul, inv_mul_cancel₀ hlam.ne']
      continuous_toFun := hAinv_cd.continuous
      continuous_invFun := by fun_prop }
  have hψ_comp : HasCompactSupport ψfun := φ.hasCompactSupport.comp_homeomorph hAinv_homeo
  have hψ_supp : tsupport ψfun ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    have hsupp : Function.support ψfun = hAinv_homeo.symm '' Function.support (φ : _ → ℝ) := by
      ext x
      simp only [ψfun, Function.mem_support, mem_image]
      constructor
      · intro hx
        refine ⟨Ainv x, hx, ?_⟩
        change x₀ + lam • Ainv x = x
        simp [Ainv, smul_smul, mul_inv_cancel₀ hlam.ne']
      · rintro ⟨y, hy, rfl⟩
        change (φ : _ → ℝ) (Ainv (x₀ + lam • y)) ≠ 0
        simpa [Ainv, smul_smul, inv_mul_cancel₀ hlam.ne'] using hy
    have hts : tsupport ψfun = hAinv_homeo.symm '' tsupport (φ : _ → ℝ) := by
      rw [tsupport, hsupp, hAinv_homeo.symm.isClosedEmbedding.closure_image_eq]
      rfl
    rw [hts]
    rintro _ ⟨y, hy, rfl⟩
    change x₀ + lam • y ∈ (Ω : Set _)
    exact hmap y (φ.tsupport_subset hy)
  let ψ : 𝓓(Ω, ℝ) := ⟨ψfun, hψ_cd, hψ_comp, hψ_supp⟩
  have hφ_grad : ∀ y : EuclideanSpace ℝ (Fin N),
      ∇ (φ : _ → ℝ) y = lam • ∇ (ψ : _ → ℝ) (x₀ + lam • y) := by
    intro y
    have heq : (φ : _ → ℝ) = fun z ↦ ψfun (x₀ + lam • z) := by
      ext z; simp [ψfun, Ainv, smul_smul, inv_mul_cancel₀ hlam.ne']
    have hgr := hasGradientAt_comp_add_smul (Ω := ⊤) (hψ_cd.of_le (by simp)).contDiffOn
      0 lam x₀ y trivial
    simp only [Real.rpow_zero, one_mul, ← heq] at hgr
    exact hgr.gradient
  have hlhs_congr : ∀ y : EuclideanSpace ℝ (Fin N),
      ⟪∇ (fun z ↦ lam ^ a * u (x₀ + lam • z)) y, ∇ (φ : _ → ℝ) y⟫_ℝ =
        lam ^ (a + 2) * ⟪∇ u (x₀ + lam • y), ∇ (ψ : _ → ℝ) (x₀ + lam • y)⟫_ℝ := by
    intro y
    by_cases hy : y ∈ tsupport (φ : _ → ℝ)
    · have hyU : y ∈ (U : Set _) := φ.tsupport_subset hy
      have hpow : lam ^ (a + 2) = lam ^ (a + 1) * lam := by
        rw [Real.rpow_add hlam, Real.rpow_add hlam, Real.rpow_two, Real.rpow_one]; ring
      rw [hv_grad y hyU, hφ_grad y, real_inner_smul_left, real_inner_smul_right, hpow]
      ring
    · have hy' : y ∉ tsupport (∇ (φ : _ → ℝ)) := fun h ↦ hy (tsupport_gradient_subset _ h)
      have h0 : ∇ (φ : _ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport hy'
      have h1 : ∇ (ψ : _ → ℝ) (x₀ + lam • y) = 0 := by
        have := hφ_grad y
        rw [h0, eq_comm, smul_eq_zero] at this
        exact this.resolve_left hlam.ne'
      simp [h0, h1]
  have hcov_pos : ∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
      ∫ y, g (x₀ + lam • y) =
        (lam ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)))⁻¹ * ∫ x, g x := fun g ↦ by
    have h1 := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (fun z ↦ g (x₀ + z)) lam
    have h2 : ∫ z : EuclideanSpace ℝ (Fin N), g (x₀ + z) = ∫ x, g x := by
      simpa only [add_comm] using integral_add_left_eq_self (μ := volume) g x₀
    have hpow : 0 < lam ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := pow_pos hlam _
    simpa only [h2, smul_eq_mul, abs_of_pos (inv_pos.2 hpow)] using h1
  calc ∫ y, ⟪∇ (fun z ↦ lam ^ a * u (x₀ + lam • z)) y, ∇ (φ : _ → ℝ) y⟫_ℝ
      = ∫ y, lam ^ (a + 2) * ⟪∇ u (x₀ + lam • y), ∇ (ψ : _ → ℝ) (x₀ + lam • y)⟫_ℝ :=
          integral_congr_ae (Eventually.of_forall hlhs_congr)
    _ = lam ^ (a + 2) *
          ∫ y, ⟪∇ u (x₀ + lam • y), ∇ (ψ : _ → ℝ) (x₀ + lam • y)⟫_ℝ :=
          integral_const_mul _ _
    _ = lam ^ (a + 2) *
          ((lam ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)))⁻¹ *
            ∫ x, ⟪∇ u x, ∇ (ψ : _ → ℝ) x⟫_ℝ) := by
          rw [hcov_pos (fun x ↦ ⟪∇ u x, ∇ (ψ : _ → ℝ) x⟫_ℝ)]
    _ = lam ^ (a + 2) *
          ((lam ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)))⁻¹ *
            ∫ x, F x * (ψ : _ → ℝ) x) := by
          rw [hwe ψ]
    _ = lam ^ (a + 2) * ∫ y, F (x₀ + lam • y) * (ψ : _ → ℝ) (x₀ + lam • y) := by
          rw [hcov_pos (fun x ↦ F x * (ψ : _ → ℝ) x)]
    _ = ∫ y, (lam ^ (a + 2) * F (x₀ + lam • y)) * (φ : _ → ℝ) y := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          have hψ_val : (ψ : _ → ℝ) (x₀ + lam • y) = (φ : _ → ℝ) y := by
            simp [ψ, ψfun, Ainv, smul_smul, inv_mul_cancel₀ hlam.ne']
          dsimp only
          rw [hψ_val, mul_assoc]

/-- Scaling PDE: for `p ≠ 1` and `λ > 0`, `u_λ(x) = λ^{2/(p-1)} u(λx)` solves
`-Δ u_λ = u_λ^p + M λ^{(2p - q(p+1))/(p-1)} |∇ u_λ|^q` weakly on `U` whenever `λ • U ⊆ Ω`. -/
theorem scaleSol_isWeakSolutionEq1 {N : ℕ} {M p q lam : ℝ} (hp : p ≠ 1) (hlam : 0 < lam)
    {Ω U : Opens (EuclideanSpace ℝ (Fin N))}
    (hmap : ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin N))), lam • y ∈ (Ω : Set _))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionEq1 N M p q Ω u) :
    IsWeakSolutionEq1 N (M * lam ^ ((2 * p - q * (p + 1)) / (p - 1))) p q U
      (scaleSol p lam u) := by
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.2 hp
  have hmap0 : ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin N))),
      (0 : EuclideanSpace ℝ (Fin N)) + lam • y ∈ (Ω : Set _) := by
    intro y hy; simpa only [zero_add] using hmap y hy
  have hcov := weak_eq_comp_add_smul hu.contDiffOn (2 / (p - 1)) lam hlam 0 hmap0 hu.weak_eq
  have heq_fun : (fun y ↦ lam ^ (2 / (p - 1)) * u ((0 : EuclideanSpace ℝ (Fin N)) + lam • y)) =
      scaleSol p lam u := by
    ext y; simp [scaleSol]
  have hv_c1 : ContDiffOn ℝ 1 (scaleSol p lam u) U := heq_fun ▸ hcov.1
  have hv_grad : ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin N))),
      ∇ (scaleSol p lam u) y = lam ^ ((p + 1) / (p - 1)) • ∇ u (lam • y) := by
    intro y hy
    have h1 := hcov.2.1 y hy
    simp only [zero_add] at h1
    change ∇ (fun z ↦ lam ^ (2 / (p - 1)) * u (lam • z)) y = _ at h1
    rw [show (fun z ↦ lam ^ (2 / (p - 1)) * u (lam • z)) = scaleSol p lam u from rfl] at h1
    rwa [show 2 / (p - 1) + 1 = (p + 1) / (p - 1) by field_simp; ring] at h1
  have hnorm_grad : ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin N))),
      ‖∇ (scaleSol p lam u) y‖ = lam ^ ((p + 1) / (p - 1)) * ‖∇ u (lam • y)‖ := by
    intro y hy
    rw [hv_grad y hy, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hlam _).le]
  have hloc_comp : LocallyIntegrableOn (fun y ↦ ‖∇ u (lam • y)‖ ^ q) U volume :=
    hu.locInt.comp_smul_of_mapsTo hlam.ne' hmap
  have hloc : LocallyIntegrableOn (fun y ↦ ‖∇ (scaleSol p lam u) y‖ ^ q) U volume := by
    have hcongr : EqOn (fun y ↦ (lam ^ ((p + 1) / (p - 1))) ^ q • ‖∇ u (lam • y)‖ ^ q)
        (fun y ↦ ‖∇ (scaleSol p lam u) y‖ ^ q) U := by
      intro y hy
      dsimp only
      rw [smul_eq_mul, hnorm_grad y hy,
        Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le (norm_nonneg _)]
    exact (hloc_comp.smul ((lam ^ ((p + 1) / (p - 1))) ^ q)).congr
      (ae_restrict_of_forall_mem U.isOpen.measurableSet hcongr)
  refine
    { dim_ge_two := hu.dim_ge_two
      M_pos := mul_pos hu.M_pos (Real.rpow_pos_of_pos hlam _)
      contDiffOn := hv_c1
      pos := fun y hy ↦ mul_pos (Real.rpow_pos_of_pos hlam _) (hu.pos _ (hmap y hy))
      locInt := hloc
      null_gradZero := fun hq ↦ by
        have hsub : gradLevelSet (scaleSol p lam u) U 0 ⊆
            (fun y ↦ lam • y) ⁻¹' gradLevelSet u Ω 0 := fun y hy ↦ by
          have hnz : lam ^ ((p + 1) / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
          refine ⟨hmap y hy.1, ?_⟩
          have heq := hy.2
          rw [hnorm_grad y hy.1, mul_eq_zero] at heq
          exact heq.resolve_left hnz
        have hnull : volume ((fun y : EuclideanSpace ℝ (Fin N) ↦ lam • y) ⁻¹'
            gradLevelSet u Ω 0) = 0 :=
          (Measure.quasiMeasurePreserving_smul
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) hlam.ne').preimage_null
            (hu.null_gradZero hq)
        exact measure_mono_null hsub hnull
      weak_eq := fun φ ↦ ?_ }
  have hwe := hcov.2.2 φ
  simp only [zero_add] at hwe
  change ∫ y, ⟪∇ (scaleSol p lam u) y, ∇ (φ : _ → ℝ) y⟫_ℝ = _ at hwe
  rw [hwe]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport (φ : _ → ℝ)
  · have hyU : y ∈ (U : Set _) := φ.tsupport_subset hy
    have hu_pos : 0 < u (lam • y) := hu.pos _ (hmap y hyU)
    have hlam_nn : 0 ≤ lam ^ (2 / (p - 1)) := (Real.rpow_pos_of_pos hlam _).le
    have hpow1 : lam ^ (2 / (p - 1) + 2) * u (lam • y) ^ p = scaleSol p lam u y ^ p := by
      rw [scaleSol, Real.mul_rpow hlam_nn hu_pos.le, ← Real.rpow_mul hlam.le]
      congr 2
      field_simp
      ring
    have hpow2 : lam ^ (2 / (p - 1) + 2) * (M * ‖∇ u (lam • y)‖ ^ q) =
        M * lam ^ ((2 * p - q * (p + 1)) / (p - 1)) * ‖∇ (scaleSol p lam u) y‖ ^ q := by
      calc lam ^ (2 / (p - 1) + 2) * (M * ‖∇ u (lam • y)‖ ^ q)
          = M * (lam ^ (2 / (p - 1) + 2) * ‖∇ u (lam • y)‖ ^ q) := by ring
        _ = M * ((lam ^ ((2 * p - q * (p + 1)) / (p - 1)) *
              lam ^ ((p + 1) / (p - 1) * q)) * ‖∇ u (lam • y)‖ ^ q) := by
              rw [← Real.rpow_add hlam]
              congr 3
              field_simp
              ring
        _ = M * lam ^ ((2 * p - q * (p + 1)) / (p - 1)) *
              ((lam ^ ((p + 1) / (p - 1)) * ‖∇ u (lam • y)‖) ^ q) := by
              rw [Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le (norm_nonneg _),
                ← Real.rpow_mul hlam.le]
              ring
        _ = M * lam ^ ((2 * p - q * (p + 1)) / (p - 1)) *
              ‖∇ (scaleSol p lam u) y‖ ^ q := by rw [hnorm_grad y hyU]
    dsimp only
    rw [mul_add, hpow1, hpow2]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- Scale invariance equivalence: `M * λ^{(2p - q(p+1))/(p-1)} = M` for all `λ > 0` iff
`q = 2p / (p + 1)` (when `M ≠ 0`, `p ≠ 1`, `p ≠ -1`). -/
theorem scaleSol_invariant_iff {M p q : ℝ} (hM : M ≠ 0) (hp1 : p ≠ 1) (hp_neg1 : p ≠ -1) :
    (∀ lam : ℝ, 0 < lam → M * lam ^ ((2 * p - q * (p + 1)) / (p - 1)) = M) ↔
      q = 2 * p / (p + 1) := by
  have hp1_nz : p - 1 ≠ 0 := sub_ne_zero.2 hp1
  have hp_add_nz : p + 1 ≠ 0 := fun h ↦ hp_neg1 (by linarith)
  constructor
  · intro h
    have h2 := h 2 zero_lt_two
    have hrpow : (2 : ℝ) ^ ((2 * p - q * (p + 1)) / (p - 1)) = 1 :=
      mul_left_cancel₀ hM (by simpa [mul_one] using h2)
    have hlog := congrArg Real.log hrpow
    rw [Real.log_rpow zero_lt_two, Real.log_one, mul_eq_zero] at hlog
    have hexp : (2 * p - q * (p + 1)) / (p - 1) = 0 :=
      hlog.resolve_right (Real.log_pos one_lt_two).ne'
    have hnum : 2 * p - q * (p + 1) = 0 := (div_eq_zero_iff.1 hexp).resolve_right hp1_nz
    field_simp
    linarith
  · rintro rfl lam _
    have hnum : 2 * p - 2 * p / (p + 1) * (p + 1) = 0 := by field_simp; ring
    rw [hnum, zero_div, Real.rpow_zero, mul_one]

end Scaling

section RegionsAndCriticalConstant

/-- Parameter region `G_1 = {(p, q) | p ≥ (N+3)/(N-1), q < 2p/(p+1)}`. -/
@[expose]
def inG1 (N : ℕ) (p q : ℝ) : Prop :=
  ((N : ℝ) + 3) / ((N : ℝ) - 1) ≤ p ∧ q < 2 * p / (p + 1)

/-- Parameter region `G_2 = {(p, q) | p ≥ (N+3)/(N-1), q > 2p/(p+1)}`. -/
@[expose]
def inG2 (N : ℕ) (p q : ℝ) : Prop :=
  ((N : ℝ) + 3) / ((N : ℝ) - 1) ≤ p ∧ 2 * p / (p + 1) < q

/-- Parameter region `G_3 = {(p, q) | p < (N+3)/(N-1), q < (N+1)/(N-1)}`. -/
@[expose]
def inG3 (N : ℕ) (p q : ℝ) : Prop :=
  p < ((N : ℝ) + 3) / ((N : ℝ) - 1) ∧ q < ((N : ℝ) + 1) / ((N : ℝ) - 1)

/-- Parameter region `G_4 = {(p, q) | p ≤ 0, q ≥ (N+1)/(N-1)}`. -/
@[expose]
def inG4 (N : ℕ) (p q : ℝ) : Prop :=
  p ≤ 0 ∧ ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ q

/-- Parameter region `G_5 = {(p, q) | 0 < p < (N+3)/(N-1), q ≥ (N+1)/(N-1)}`. -/
@[expose]
def inG5 (N : ℕ) (p q : ℝ) : Prop :=
  0 < p ∧ p < ((N : ℝ) + 3) / ((N : ℝ) - 1) ∧ ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ q

/-- Parameter region `G_6 = {(p, q) | p > 1, q = 2p/(p+1)}`. -/
@[expose]
def inG6 (p q : ℝ) : Prop :=
  1 < p ∧ q = 2 * p / (p + 1)

/-- Partition of the `(p, q)` plane (`ℝ × ℝ = ⋃_{i=1}^6 G_i`) for `N ≥ 2`. -/
theorem mem_region_partition {N : ℕ} (hN : 2 ≤ N) (p q : ℝ) :
    inG1 N p q ∨ inG2 N p q ∨ inG3 N p q ∨ inG4 N p q ∨ inG5 N p q ∨ inG6 p q := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcrit : (1 : ℝ) < ((N : ℝ) + 3) / ((N : ℝ) - 1) := by
    rw [lt_div_iff₀ hN1]; linarith
  rcases le_or_gt (((N : ℝ) + 3) / ((N : ℝ) - 1)) p with hp | hp
  · rcases lt_trichotomy q (2 * p / (p + 1)) with hq | hq | hq
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lt_of_lt_of_le hcrit hp, hq⟩))))
    · exact Or.inr (Or.inl ⟨hp, hq⟩)
  · rcases lt_or_ge q (((N : ℝ) + 1) / ((N : ℝ) - 1)) with hq | hq
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hq⟩))
    · rcases le_or_gt p 0 with hp0 | hp0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0, hq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0, hp, hq⟩))))

/-- Useful threshold inequality on `G_3` / `G_5`: whenever `N ≥ 2` and `p < (N+3)/(N-1)` with
`p > -1`, we have `2p/(p+1) < (N+1)/(N-1)`. -/
theorem two_mul_div_add_one_lt_of_lt_crit {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp_neg1 : -1 < p)
    (hp : p < ((N : ℝ) + 3) / ((N : ℝ) - 1)) :
    2 * p / (p + 1) < ((N : ℝ) + 1) / ((N : ℝ) - 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp1 : 0 < p + 1 := by linarith
  have hnum : p * ((N : ℝ) - 1) < (N : ℝ) + 3 := (lt_div_iff₀ hN1).1 hp
  rw [div_lt_div_iff₀ hp1 hN1]
  nlinarith

/-- Critical coefficient threshold `M_0` from Eq. (1.11) (`defi-M0`). -/
@[expose]
def critM0 (N : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (-((p - 1) / (p + 1))) * (6 * (N : ℝ)) ^ (p / (p + 1)) *
    ((N : ℝ) + 2) ^ ((p - 1) / (p + 1)) * (p - 1) ^ ((p - 1) / (p + 1)) *
    p ^ (-(p / (p + 1))) * (p + 1)

theorem critM0_pos {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 1 < p) : 0 < critM0 N p := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hN)
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp
  have hp2_pos : 0 < p + 1 := by linarith
  unfold critM0
  positivity

end RegionsAndCriticalConstant

end Papers.arxiv_2609_13738
