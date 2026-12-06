module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumic Sarkar, "Exact Contraction Rates via
   the Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction",
   arXiv:2608.07552 (2026-08-01), https://arxiv.org/abs/2608.07552. Original paper copyright (c)
   2026 Soumic Sarkar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07552.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Exact Contraction via the Berkson--Porta Representation

This module formalizes Section 3 of Soumic Sarkar, *Exact Contraction
Rates via the Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction*
(`arXiv:2608.07552`). The compiling counterexample to the unqualified finite-distance statement of
Theorem 3 without hyperbolic convexity lives in
`Papers.arxiv_2608_07552.ReductionCounterexample`.

## Main declarations

- `poincareWeight`, `localContractionRate`, `hasDerivWithinAt_poincareMetric_sq_of_generator`: the
  squared Poincaré weight `H(z) = (1 - ‖z‖ ^ 2) ^ (-2)` and the variational identity
  `∂_t F_K(z(t), δz(t))^2 = -λ_local(z(t)) F_K(z(t), δz(t))^2`.
- `IsHyperbolicallyConvex`, `isHyperbolicallyConvex_ball`,
  `isIntrinsicallyContractingOn_of_localContractionRate`,
  `hyperbolicDist_le_exp_mul_of_localContractionRate`,
  `printedKobayashiDist_le_exp_mul_of_localContractionRate`: the intrinsic-contraction reduction
  holding without convexity for the differential condition and with
  hyperbolic convexity for the finite-distance bound.
- `localContractionRate_zero_of_deriv_zero`, `rate_le_of_isIntrinsicallyContractingOn_origin`:
  optimality of the linearized rate `a` at the fixed point.
- `bpLambda`, `localContractionRate_eq_bpLambda`, `hyperbolicDist_le_exp_mul_of_bpLambda`,
  `printedKobayashiDist_le_exp_mul_of_bpLambda`,
  `not_isIntrinsicallyContractingOn_of_localContractionRate_lt`: substitution of the Berkson--Porta
  form and strict necessity of the
  pointwise inequality.

## Source correspondence

In `sn-article.tex`:

- Lines 332--334: `poincareWeight`, `poincareMetric_sq_eq_poincareWeight_mul`.
- `\label{lem:localrate}`: `localContractionRate`,
  `hasDerivWithinAt_poincareMetric_sq_of_generator`.
- `\label{thm:reduction}`: `IsHyperbolicallyConvex`,
  `isIntrinsicallyContractingOn_of_localContractionRate`,
  `hyperbolicDist_le_exp_mul_of_localContractionRate`,
  `printedKobayashiDist_le_exp_mul_of_localContractionRate`.
- `\label{rem:exactness}`: `localContractionRate_zero_of_deriv_zero`,
  `rate_le_of_isIntrinsicallyContractingOn_origin`.
- `\label{prop:bpsubstitution}` and `\label{prob:pointwise}`: `bpLambda`,
  `localContractionRate_eq_bpLambda`, `hyperbolicDist_le_exp_mul_of_bpLambda`,
  `printedKobayashiDist_le_exp_mul_of_bpLambda`.
- `\label{rem:necessity}`: `hasDerivWithinAt_poincareMetric_sq_zero_gt_of_lt`,
  `not_isIntrinsicallyContractingOn_of_localContractionRate_lt`,
  `exists_poincareMetric_sq_gt_exp_of_localContractionRate_lt`.

## Formalization Notes

In `sn-article.tex`, `\label{thm:reduction}` (lines 350--353) assumes only that `K ⊂ D` is forward
invariant under `z' = f(z)` and satisfies `λ_local(z) ≥ 2a` on `K`. Without the additional
hypothesis `IsHyperbolicallyConvex K`, intrinsic differential contraction still holds on `K`,
whereas the finite-distance bound `d_K(φ_t(x), φ_t(y)) ≤ exp (-a * t) * d_K(x, y)` fails
(`ReductionCounterexample.lean`). Adding `IsHyperbolicallyConvex K` ensures minimizing Poincaré
geodesics between points of `K` stay in `K`, restoring the global bound
(`hyperbolicDist_le_exp_mul_of_localContractionRate`).
-/

public section

namespace Papers.arxiv_2608_07552

open Complex Filter MeasureTheory Metric Set Topology

private lemma deriv_zero_eq_one_of_generator {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hφ : IsInfinitesimalGeneratorOf f φ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (φ 0) z = 1 := by
  have hev : φ 0 =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun _ hw ↦ hφ.isHolomorphicSemigroup.zero_apply hw
  rw [hev.deriv_eq, deriv_id]

/-! ### Poincaré weight and local contraction rate -/

section LocalRate

/-- The squared Poincaré conformal weight `H(z) = (1 - ‖z‖ ^ 2) ^ (-2)` on `Metric.ball 0 1`. -/
noncomputable def poincareWeight (z : ℂ) : ℝ :=
  ((1 - ‖z‖ ^ 2) ^ 2)⁻¹

/-- Definitional formula for `poincareWeight`. -/
theorem poincareWeight_def (z : ℂ) : poincareWeight z = ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ := by
  rw [poincareWeight]

/-- Pointwise evaluation formula for `poincareWeight`. -/
@[simp, grind =]
theorem poincareWeight_apply (z : ℂ) : poincareWeight z = ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ := by
  rw [poincareWeight]

/-- Squared Poincaré speed factored through `poincareWeight`:
`poincareMetric z v ^ 2 = poincareWeight z * ‖v‖ ^ 2`. -/
theorem poincareMetric_sq_eq_poincareWeight_mul (z v : ℂ) :
    poincareMetric z v ^ 2 = poincareWeight z * ‖v‖ ^ 2 := by
  rw [poincareMetric_apply, poincareWeight_apply, div_pow, div_eq_inv_mul, mul_comm]

/-- The local contraction rate `λ_local(z) := -(4 Re(conj z * f z) / (1 - |z|^2) + 2 Re(f'(z)))`
(`sn-article.tex`, eq. (4)). -/
noncomputable def localContractionRate (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  -(4 * (starRingEnd ℂ z * f z).re / (1 - ‖z‖ ^ 2) + 2 * (deriv f z).re)

/-- Definitional formula for `localContractionRate`. -/
theorem localContractionRate_def (f : ℂ → ℂ) (z : ℂ) :
    localContractionRate f z =
      -(4 * (starRingEnd ℂ z * f z).re / (1 - ‖z‖ ^ 2) + 2 * (deriv f z).re) := by
  rw [localContractionRate]

/-- Pointwise evaluation formula for `localContractionRate`. -/
@[simp, grind =]
theorem localContractionRate_apply (f : ℂ → ℂ) (z : ℂ) :
    localContractionRate f z =
      -(4 * (starRingEnd ℂ z * f z).re / (1 - ‖z‖ ^ 2) + 2 * (deriv f z).re) := by
  rw [localContractionRate]

/-- **Local contraction rate ODE**: if `-f` generates `φ` on
`Metric.ball 0 1`, then along every trajectory `z(t) = φ t z` and tangent variation
`u(t) = deriv (φ t) z * v`, `ψ(t) := poincareMetric (φ t z) (deriv (φ t) z * v) ^ 2` satisfies
`ψ'(t) = -localContractionRate f (φ t z) * ψ(t)` within `Set.Ici 0`. -/
theorem hasDerivWithinAt_poincareMetric_sq_of_generator
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} (hφ : IsInfinitesimalGeneratorOf (-f) φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (v : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ poincareMetric (φ s z) (deriv (φ s) z * v) ^ 2)
      (-localContractionRate f (φ t z) * poincareMetric (φ t z) (deriv (φ t) z * v) ^ 2)
      (Set.Ici 0) t := by
  let wt : ℂ := φ t z
  let ut : ℂ := deriv (φ t) z * v
  have hwt_ball : wt ∈ Metric.ball (0 : ℂ) 1 := hφ.isHolomorphicSemigroup.mem_ball ht hz
  have hwt_norm : ‖wt‖ < 1 := mem_ball_zero_iff.mp hwt_ball
  have hden1_pos : 0 < 1 - ‖wt‖ ^ 2 := by nlinarith [norm_nonneg wt]
  have hw : HasDerivWithinAt (fun s : ℝ ↦ φ s z) (f wt) (Set.Ici 0) t := by
    simpa [wt] using hφ.hasDerivWithinAt hz ht
  have hnw : HasDerivWithinAt (fun s : ℝ ↦ ‖φ s z‖ ^ 2)
      (2 * (starRingEnd ℂ wt * f wt).re) (Set.Ici 0) t :=
    Complex.hasDerivWithinAt_norm_sq hw
  have hden1 : HasDerivWithinAt (fun s : ℝ ↦ 1 - ‖φ s z‖ ^ 2)
      (-(2 * (starRingEnd ℂ wt * f wt).re)) (Set.Ici 0) t :=
    ((hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 : ℝ)).fun_sub hnw).congr_deriv (by ring)
  have hden2 : HasDerivWithinAt (fun s : ℝ ↦ (1 - ‖φ s z‖ ^ 2) ^ 2)
      (2 * (1 - ‖wt‖ ^ 2) * (-(2 * (starRingEnd ℂ wt * f wt).re))) (Set.Ici 0) t :=
    (hden1.fun_pow 2).congr_deriv (by norm_num [wt])
  have hu : HasDerivWithinAt (fun s : ℝ ↦ deriv (φ s) z * v)
      (deriv f wt * ut) (Set.Ici 0) t :=
    ((hasDerivWithinAt_deriv_of_generator hφ hz ht).mul_const v).congr_deriv (by dsimp [ut]; ring)
  have hnu_raw : HasDerivWithinAt (fun s : ℝ ↦ ‖deriv (φ s) z * v‖ ^ 2)
      (2 * (starRingEnd ℂ ut * (deriv f wt * ut)).re) (Set.Ici 0) t :=
    Complex.hasDerivWithinAt_norm_sq hu
  have hre_ut : (starRingEnd ℂ ut * (deriv f wt * ut)).re = ‖ut‖ ^ 2 * (deriv f wt).re := by
    have hmul : starRingEnd ℂ ut * (deriv f wt * ut) =
        ((‖ut‖ ^ 2 : ℝ) : ℂ) * deriv f wt := by
      calc starRingEnd ℂ ut * (deriv f wt * ut)
          = (starRingEnd ℂ ut * ut) * deriv f wt := by ring
        _ = ((‖ut‖ ^ 2 : ℝ) : ℂ) * deriv f wt := by rw [conj_mul']; push_cast; rfl
    rw [hmul, re_ofReal_mul]
  have hnu : HasDerivWithinAt (fun s : ℝ ↦ ‖deriv (φ s) z * v‖ ^ 2)
      (2 * (‖ut‖ ^ 2 * (deriv f wt).re)) (Set.Ici 0) t :=
    hnu_raw.congr_deriv (by rw [hre_ut])
  have hden2_ne : (1 - ‖wt‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden1_pos.ne'
  have hquot := hnu.fun_div hden2 hden2_ne
  refine (hquot.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
  · rw [poincareMetric_apply, div_pow]
  · rw [poincareMetric_apply, div_pow]
  · dsimp [wt, ut]
    rw [localContractionRate_apply, poincareMetric_apply, div_pow]
    have h1 : 1 - ‖φ t z‖ ^ 2 ≠ 0 := hden1_pos.ne'
    field_simp [h1]
    ring

end LocalRate

/-! ### Hyperbolic convexity and the reduction theorem -/

section Reduction

/-- A subset `K` of the open unit disc `Metric.ball (0 : ℂ) 1` is **hyperbolically convex** if it
lies in `Metric.ball 0 1` and contains every Poincaré-geodesic intermediate point between any two
of its elements. -/
def IsHyperbolicallyConvex (K : Set ℂ) : Prop :=
  K ⊆ Metric.ball (0 : ℂ) 1 ∧
    ∀ x ∈ K, ∀ y ∈ K, ∀ m ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist x m + TauCeti.hyperbolicDist m y = TauCeti.hyperbolicDist x y →
        m ∈ K

/-- Definitional characterization of `IsHyperbolicallyConvex`. -/
@[simp, grind =]
theorem isHyperbolicallyConvex_iff {K : Set ℂ} :
    IsHyperbolicallyConvex K ↔
      K ⊆ Metric.ball (0 : ℂ) 1 ∧
        ∀ x ∈ K, ∀ y ∈ K, ∀ m ∈ Metric.ball (0 : ℂ) 1,
          TauCeti.hyperbolicDist x m + TauCeti.hyperbolicDist m y =
            TauCeti.hyperbolicDist x y → m ∈ K := Iff.rfl

/-- The whole open unit disc `Metric.ball (0 : ℂ) 1` is hyperbolically convex. -/
theorem isHyperbolicallyConvex_ball : IsHyperbolicallyConvex (Metric.ball (0 : ℂ) 1) :=
  ⟨Set.Subset.rfl, fun _ _ _ _ _ hm _ ↦ hm⟩

private theorem isIntrinsicallyContractingOn_step
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    (hφ : IsInfinitesimalGeneratorOf (-f) φ) (hinv : ∀ z ∈ K, ∀ t ≥ 0, φ t z ∈ K)
    (hrate : ∀ z ∈ K, 2 * a ≤ localContractionRate f z)
    {z : ℂ} (hzK : z ∈ K) (hzB : z ∈ Metric.ball (0 : ℂ) 1) (v : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Real.upperRightDini (fun s ↦ poincareMetric (φ s z) (deriv (φ s) z * v)) t ≤
      ((-a * poincareMetric (φ t z) (deriv (φ t) z * v) : ℝ) : EReal) := by
  let F : ℝ → ℝ := fun s ↦ poincareMetric (φ s z) (deriv (φ s) z * v)
  let ψ : ℝ → ℝ := fun s ↦ F s ^ 2
  have hF_nonneg : ∀ s ≥ 0, 0 ≤ F s := fun s hs ↦
    poincareMetric_nonneg (hφ.isHolomorphicSemigroup.mem_ball hs hzB) _
  have hψ_deriv : ∀ s ≥ 0,
      HasDerivWithinAt ψ (-localContractionRate f (φ s z) * ψ s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_poincareMetric_sq_of_generator hφ hzB v hs
  rcases (hF_nonneg t ht).lt_or_eq with hpos | hzero
  · have hψ_ne : ψ t ≠ 0 := pow_ne_zero 2 hpos.ne'
    have hsqrt_deriv := (hψ_deriv t ht).sqrt hψ_ne
    have hsqrt_eq : ∀ s ∈ Set.Ici (0 : ℝ), Real.sqrt (ψ s) = F s := fun s hs ↦
      Real.sqrt_sq (hF_nonneg s hs)
    have hF_deriv : HasDerivWithinAt F
        ((-localContractionRate f (φ t z) * ψ t) / (2 * Real.sqrt (ψ t))) (Set.Ici t) t := by
      have hd1 := hsqrt_deriv.congr (fun s hs ↦ (hsqrt_eq s hs).symm) (hsqrt_eq t ht).symm
      exact hd1.mono (Set.Ici_subset_Ici.mpr ht)
    rw [Real.upperRightDini_eq_of_hasDerivWithinAt hF_deriv, EReal.coe_le_coe_iff]
    rw [hsqrt_eq t ht]
    have hlam : 2 * a ≤ localContractionRate f (φ t z) := hrate (φ t z) (hinv z hzK t ht)
    have hsimp : (-localContractionRate f (φ t z) * F t ^ 2) / (2 * F t) =
        -(localContractionRate f (φ t z) / 2) * F t := by
      have hFt_ne : F t ≠ 0 := hpos.ne'
      field_simp [hFt_ne]
    change (-localContractionRate f (φ t z) * F t ^ 2) / (2 * F t) ≤ -a * F t
    rw [hsimp]
    nlinarith [hpos.le]
  · have hzero' : F t = 0 := hzero.symm
    have hψ_cont : ContinuousOn ψ (Set.Ici t) := fun s hs ↦
      (hψ_deriv s (ht.trans hs)).continuousWithinAt.mono (Set.Ici_subset_Ici.mpr ht)
    have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Ici t)) := fun s hs ↦ by
      rw [interior_Ici] at hs
      have hs0 : 0 < s := lt_of_le_of_lt ht hs
      exact ((hψ_deriv s hs0.le).hasDerivAt
        (Ici_mem_nhds hs0)).differentiableAt.differentiableWithinAt
    have hψ_nonpos : ∀ s ∈ interior (Set.Ici t), deriv ψ s ≤ 0 := fun s hs ↦ by
      rw [interior_Ici] at hs
      have hs0 : 0 < s := lt_of_le_of_lt ht hs
      have hd := (hψ_deriv s hs0.le).hasDerivAt (Ici_mem_nhds hs0)
      rw [hd.deriv]
      have hlam : 0 ≤ localContractionRate f (φ s z) :=
        le_trans (by linarith) (hrate (φ s z) (hinv z hzK s hs0.le))
      have hψs_nn : 0 ≤ ψ s := sq_nonneg _
      nlinarith
    have hanti : AntitoneOn ψ (Set.Ici t) :=
      antitoneOn_of_deriv_nonpos (convex_Ici t) hψ_cont hψ_diff hψ_nonpos
    have hF_zero : ∀ s ≥ t, F s = 0 := fun s hs ↦ by
      have hle : ψ s ≤ ψ t := hanti le_rfl hs hs
      have hψt0 : ψ t = 0 := by dsimp [ψ]; rw [hzero']; norm_num
      have hsq0 : F s ^ 2 ≤ 0 := hle.trans_eq hψt0
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    have hF_const0 : HasDerivWithinAt F 0 (Set.Ici t) t :=
      (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr
        (fun s hs ↦ hF_zero s hs) (hF_zero t le_rfl)
    rw [Real.upperRightDini_eq_of_hasDerivWithinAt hF_const0]
    change (0 : EReal) ≤ ((-a * F t : ℝ) : EReal)
    rw [hzero', mul_zero, EReal.coe_zero]

/-- **Reduction theorem, differential contraction half**:
if `K ⊆ Metric.ball 0 1` is forward invariant under `φ` (where `-f` generates `φ`) and
`2 * a ≤ localContractionRate f z` for all `z ∈ K` with `0 < a`, then `φ` is intrinsically
contracting on `K` with exact rate `a` (without assuming hyperbolic convexity of `K`). -/
theorem isIntrinsicallyContractingOn_of_localContractionRate
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a : ℝ} (ha : 0 < a) (hK : K ⊆ Metric.ball 0 1)
    (hφ : IsInfinitesimalGeneratorOf (-f) φ) (hinv : ∀ z ∈ K, ∀ t ≥ 0, φ t z ∈ K)
    (hrate : ∀ z ∈ K, 2 * a ≤ localContractionRate f z) :
    IsIntrinsicallyContractingOn φ K a :=
  isIntrinsicallyContractingOn_iff.mpr
    ⟨ha, fun z hz v t ht ↦
      isIntrinsicallyContractingOn_step (z := z) (t := t) ha hφ hinv hrate hz (hK hz) v ht⟩

/-- **Reduction theorem, global finite-distance contraction (`\label{thm:reduction}`, repaired)**:
if `K` is hyperbolically convex (`IsHyperbolicallyConvex K`), forward invariant under `φ` (where
`-f` generates `φ`), and satisfies `2 * a ≤ localContractionRate f z` on `K` with `0 < a`, then
`TauCeti.hyperbolicDist (φ t x) (φ t y) ≤ Real.exp (-a * t) * TauCeti.hyperbolicDist x y` for all
`x, y ∈ K` and `t ≥ 0`. -/
theorem hyperbolicDist_le_exp_mul_of_localContractionRate
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    (hK : IsHyperbolicallyConvex K) (hφ : IsInfinitesimalGeneratorOf (-f) φ)
    (hinv : ∀ z ∈ K, ∀ t ≥ 0, φ t z ∈ K)
    (hrate : ∀ z ∈ K, 2 * a ≤ localContractionRate f z)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.hyperbolicDist (φ t x) (φ t y) ≤
      Real.exp (-a * t) * TauCeti.hyperbolicDist x y := by
  have hxB : x ∈ Metric.ball (0 : ℂ) 1 := hK.1 hx
  have hyB : y ∈ Metric.ball (0 : ℂ) 1 := hK.1 hy
  obtain ⟨r, γ, γ', hr, hγ, hderiv, hγ', hmem, h0, hr_end, hlen⟩ :=
    TauCeti.exists_hyperbolicLength_eq_hyperbolicDist
      (mem_ball_zero_iff.mp hxB) (mem_ball_zero_iff.mp hyB)
  have hmemB : ∀ s ∈ Icc 0 r, γ s ∈ Metric.ball (0 : ℂ) 1 :=
    fun s hs ↦ mem_ball_zero_iff.mpr (hmem s hs)
  have hmemK : ∀ s ∈ Icc 0 r, γ s ∈ K := fun s hs ↦ by
    have hγu : ContinuousOn γ (uIcc 0 r) := by rwa [uIcc_of_le hr]
    have hγ'u : ContinuousOn γ' (uIcc 0 r) := by rwa [uIcc_of_le hr]
    have hderivu : ∀ u ∈ uIoo 0 r, HasDerivAt γ (γ' u) u := by
      rw [uIoo_of_le hr]; exact hderiv
    have hmemu : ∀ u ∈ uIcc 0 r, ‖γ u‖ < 1 := by rwa [uIcc_of_le hr]
    have hint : IntervalIntegrable (fun u ↦ ‖deriv γ u‖ / (1 - ‖γ u‖ ^ 2)) volume 0 r :=
      TauCeti.intervalIntegrable_norm_deriv_div_one_sub_norm_sq hγu hγ'u hderivu hmemu
    have hs_u : s ∈ uIcc 0 r := by rwa [uIcc_of_le hr]
    have hadd := TauCeti.hyperbolicLength_add hs_u hint
    have hsub1 : ContinuousOn γ (uIcc 0 s) := hγu.mono (uIcc_subset_uIcc_left hs_u)
    have hsub1' : ContinuousOn γ' (uIcc 0 s) := hγ'u.mono (uIcc_subset_uIcc_left hs_u)
    have hderiv1 : ∀ u ∈ uIoo 0 s, HasDerivAt γ (γ' u) u := fun u hu ↦
      hderiv u (by rw [uIoo_of_le hs.1] at hu; exact ⟨hu.1, hu.2.trans_le hs.2⟩)
    have hmem1 : ∀ u ∈ uIcc 0 s, ‖γ u‖ < 1 := fun u hu ↦ hmemu u (uIcc_subset_uIcc_left hs_u hu)
    have hle1 : TauCeti.hyperbolicDist x (γ s) ≤ TauCeti.hyperbolicLength γ 0 s := by
      simpa [h0] using TauCeti.hyperbolicDist_le_hyperbolicLength hsub1 hderiv1 hsub1' hmem1
    have hsub2 : ContinuousOn γ (uIcc s r) := hγu.mono (uIcc_subset_uIcc_right hs_u)
    have hsub2' : ContinuousOn γ' (uIcc s r) := hγ'u.mono (uIcc_subset_uIcc_right hs_u)
    have hderiv2 : ∀ u ∈ uIoo s r, HasDerivAt γ (γ' u) u := fun u hu ↦
      hderiv u (by rw [uIoo_of_le hs.2] at hu; exact ⟨hs.1.trans_lt hu.1, hu.2⟩)
    have hmem2 : ∀ u ∈ uIcc s r, ‖γ u‖ < 1 := fun u hu ↦ hmemu u (uIcc_subset_uIcc_right hs_u hu)
    have hle2 : TauCeti.hyperbolicDist (γ s) y ≤ TauCeti.hyperbolicLength γ s r := by
      simpa [hr_end] using TauCeti.hyperbolicDist_le_hyperbolicLength hsub2 hderiv2 hsub2' hmem2
    have htri := TauCeti.hyperbolicDist_triangle hxB hyB (hmemB s hs)
    have heq : TauCeti.hyperbolicDist x (γ s) + TauCeti.hyperbolicDist (γ s) y =
        TauCeti.hyperbolicDist x y := by linarith
    exact hK.2 x hx y hy (γ s) (hmemB s hs) heq
  have hcon := isIntrinsicallyContractingOn_of_localContractionRate ha hK.1 hφ hinv hrate
  have hφt_diff := hφ.isHolomorphicSemigroup.differentiableOn ht
  have hφt_maps := hφ.isHolomorphicSemigroup.mapsTo ht
  have hcomp_deriv : ∀ s ∈ uIoo 0 r,
      HasDerivAt (φ t ∘ γ) (deriv (φ t) (γ s) * γ' s) s := by
    rw [uIoo_of_le hr]
    exact fun s hs ↦
      (hφt_diff.differentiableAt (isOpen_ball.mem_nhds
        (hmemB s (Ioo_subset_Icc_self hs)))).hasDerivAt.comp s (hderiv s hs)
  have hdist_le_len : TauCeti.hyperbolicDist (φ t x) (φ t y) ≤
      TauCeti.hyperbolicLength (φ t ∘ γ) 0 r := by
    have hcomp_cont : ContinuousOn (φ t ∘ γ) (uIcc 0 r) := by
      rw [uIcc_of_le hr]; exact hφt_diff.continuousOn.comp hγ hmemB
    have hcomp_dcont : ContinuousOn (fun s ↦ deriv (φ t) (γ s) * γ' s) (uIcc 0 r) := by
      rw [uIcc_of_le hr]
      exact ((hφt_diff.deriv isOpen_ball).continuousOn.comp hγ hmemB).mul hγ'
    have hcomp_mem : ∀ s ∈ uIcc 0 r, ‖(φ t ∘ γ) s‖ < 1 := by
      rw [uIcc_of_le hr]
      exact fun s hs ↦ mem_ball_zero_iff.mp (hφt_maps (hmemB s hs))
    simpa [h0, hr_end] using
      TauCeti.hyperbolicDist_le_hyperbolicLength hcomp_cont hcomp_deriv hcomp_dcont hcomp_mem
  have hlen_le := hyperbolicLength_comp_le_exp_mul hφ hcon hr hγ hderiv hγ' hmemB hmemK ht
  calc TauCeti.hyperbolicDist (φ t x) (φ t y)
      ≤ TauCeti.hyperbolicLength (φ t ∘ γ) 0 r := hdist_le_len
    _ ≤ Real.exp (-a * t) * TauCeti.hyperbolicLength γ 0 r := hlen_le
    _ = Real.exp (-a * t) * TauCeti.hyperbolicDist x y := by rw [hlen]

/-- Global finite-distance contraction (`\label{thm:reduction}`, repaired) for the `2 * artanh`
normalization `printedKobayashiDist`. -/
theorem printedKobayashiDist_le_exp_mul_of_localContractionRate
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    (hK : IsHyperbolicallyConvex K) (hφ : IsInfinitesimalGeneratorOf (-f) φ)
    (hinv : ∀ z ∈ K, ∀ t ≥ 0, φ t z ∈ K)
    (hrate : ∀ z ∈ K, 2 * a ≤ localContractionRate f z)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    printedKobayashiDist (φ t x) (φ t y) ≤
      Real.exp (-a * t) * printedKobayashiDist x y := by
  rw [printedKobayashiDist_def, printedKobayashiDist_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hyperbolicDist_le_exp_mul_of_localContractionRate ha hK hφ hinv hrate hx hy ht)
    zero_le_two

end Reduction

/-! ### Exactness, Berkson--Porta form,
and strict necessity -/

section ExactnessSubstitutionNecessity

/-- **Exactness at the origin**: if `f 0 = 0` and `deriv f 0 = -(a : ℂ)`,
then `localContractionRate f 0 = 2 * a`. -/
theorem localContractionRate_zero_of_deriv_zero {f : ℂ → ℂ} {a : ℝ}
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = -(a : ℂ)) :
    localContractionRate f 0 = 2 * a := by
  simp [localContractionRate_apply, hf0, hdf0]

/-- **Rate optimality at the origin**: if `0 ∈ K ⊆ Metric.ball 0 1`,
`-f` generates `φ` with `f 0 = 0` and `deriv f 0 = -(a : ℂ)`, and `φ` is intrinsically contracting
on `K` at rate `l`, then `l ≤ a`. -/
theorem rate_le_of_isIntrinsicallyContractingOn_origin
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a l : ℝ}
    (hK0 : (0 : ℂ) ∈ K) (hφ : IsInfinitesimalGeneratorOf (-f) φ)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = -(a : ℂ))
    (hcon : IsIntrinsicallyContractingOn φ K l) : l ≤ a := by
  have h0B : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfix : ∀ t ≥ 0, φ t 0 = 0 := fun t ht ↦
    hφ.apply_eq_of_map_eq_zero h0B (by simp [hf0]) ht
  have hd0 : deriv (φ 0) 0 = 1 := deriv_zero_eq_one_of_generator hφ h0B
  have hd_der : HasDerivWithinAt (fun s : ℝ ↦ deriv (φ s) 0) (-(a : ℂ)) (Set.Ici 0) 0 := by
    simpa [hfix 0 le_rfl, hdf0, hd0] using hasDerivWithinAt_deriv_of_generator hφ h0B le_rfl
  have hnsq := Complex.hasDerivWithinAt_norm_sq hd_der
  rw [hd0, map_one, one_mul, neg_re, Complex.ofReal_re] at hnsq
  have hsqrt : HasDerivWithinAt (fun s : ℝ ↦ Real.sqrt (‖deriv (φ s) 0‖ ^ 2))
      ((2 * -a) / (2 * Real.sqrt (‖deriv (φ 0) 0‖ ^ 2))) (Set.Ici 0) 0 :=
    hnsq.sqrt (by rw [hd0]; norm_num)
  have hF_deriv : HasDerivWithinAt (fun s : ℝ ↦ poincareMetric (φ s 0) (deriv (φ s) 0 * 1))
      (-a) (Set.Ici 0) 0 := by
    refine (hsqrt.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
    · rw [poincareMetric_apply, hfix s hs, norm_zero, zero_pow two_ne_zero, sub_zero, div_one,
        mul_one, Real.sqrt_sq (norm_nonneg _)]
    · rw [poincareMetric_apply, hfix 0 le_rfl, norm_zero, zero_pow two_ne_zero, sub_zero, div_one,
        mul_one, Real.sqrt_sq (norm_nonneg _)]
    · rw [hd0, norm_one, one_pow, Real.sqrt_one]; ring
  have hdini := (isIntrinsicallyContractingOn_iff.mp hcon).2 0 hK0 1 0 le_rfl
  rw [Real.upperRightDini_eq_of_hasDerivWithinAt hF_deriv, hfix 0 le_rfl, hd0, mul_one,
    poincareMetric_apply, norm_zero, norm_one, zero_pow two_ne_zero, sub_zero, div_one,
    mul_one, EReal.coe_le_coe_iff] at hdini
  linarith

/-- Explicit Berkson--Porta local contraction functional:
`Λ[p](z) := 2 * (p z).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (z * deriv p z).re`. -/
noncomputable def bpLambda (p : ℂ → ℂ) (z : ℂ) : ℝ :=
  2 * (p z).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (z * deriv p z).re

/-- Definitional formula for `bpLambda`. -/
theorem bpLambda_def (p : ℂ → ℂ) (z : ℂ) :
    bpLambda p z =
      2 * (p z).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (z * deriv p z).re := by
  rw [bpLambda]

/-- Pointwise evaluation formula for `bpLambda`. -/
@[simp, grind =]
theorem bpLambda_apply (p : ℂ → ℂ) (z : ℂ) :
    bpLambda p z =
      2 * (p z).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (z * deriv p z).re := by
  rw [bpLambda]

/-- **Berkson--Porta substitution**: if `p` is holomorphic on
`Metric.ball 0 1` and `f z = -z * p z` on `Metric.ball 0 1`, then
`localContractionRate f z = bpLambda p z` for every `z ∈ Metric.ball 0 1`. -/
theorem localContractionRate_eq_bpLambda {f p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = -z * p z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    localContractionRate f z = bpLambda p z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hev : f =ᶠ[𝓝 z] (fun w ↦ -w * p w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hf
  have hdp : HasDerivAt p (deriv p z) z :=
    (hp.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hdf : deriv f z = -p z - z * deriv p z := by
    have hd : HasDerivAt (fun w ↦ -w * p w) (-1 * p z + -z * deriv p z) z :=
      (hasDerivAt_id z).neg.mul hdp
    rw [hev.deriv_eq, hd.deriv]
    ring
  have hconj : (starRingEnd ℂ z * f z).re = -(‖z‖ ^ 2 * (p z).re) := by
    rw [hf z hz]
    have hmul : starRingEnd ℂ z * (-z * p z) = -(((‖z‖ ^ 2 : ℝ) : ℂ) * p z) := by
      calc starRingEnd ℂ z * (-z * p z)
          = -(starRingEnd ℂ z * z * p z) := by ring
        _ = -(((‖z‖ ^ 2 : ℝ) : ℂ) * p z) := by rw [conj_mul']; push_cast; rfl
    rw [hmul, neg_re, re_ofReal_mul]
  rw [localContractionRate_apply, bpLambda_apply, hconj, hdf]
  simp only [sub_re, neg_re]
  field_simp [hden]
  ring

/-- Global finite-distance contraction formulated directly in terms of `bpLambda`. -/
theorem hyperbolicDist_le_exp_mul_of_bpLambda
    {f p : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    (hK : IsHyperbolicallyConvex K) (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = -z * p z)
    (hφ : IsInfinitesimalGeneratorOf (-f) φ) (hinv : ∀ z ∈ K, ∀ t ≥ 0, φ t z ∈ K)
    (hbp : ∀ z ∈ K, 2 * a ≤ bpLambda p z)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.hyperbolicDist (φ t x) (φ t y) ≤
      Real.exp (-a * t) * TauCeti.hyperbolicDist x y :=
  hyperbolicDist_le_exp_mul_of_localContractionRate ha hK hφ hinv
    (fun z hz ↦ (localContractionRate_eq_bpLambda hp hf (hK.1 hz)).symm ▸ hbp z hz)
    hx hy ht

/-- Global finite-distance contraction formulated in terms of `bpLambda` for the `2 * artanh`
normalization `printedKobayashiDist`. -/
theorem printedKobayashiDist_le_exp_mul_of_bpLambda
    {f p : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    (hK : IsHyperbolicallyConvex K) (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = -z * p z)
    (hφ : IsInfinitesimalGeneratorOf (-f) φ) (hinv : ∀ z ∈ K, ∀ t ≥ 0, φ t z ∈ K)
    (hbp : ∀ z ∈ K, 2 * a ≤ bpLambda p z)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    printedKobayashiDist (φ t x) (φ t y) ≤
      Real.exp (-a * t) * printedKobayashiDist x y :=
  printedKobayashiDist_le_exp_mul_of_localContractionRate ha hK hφ hinv
    (fun z hz ↦ (localContractionRate_eq_bpLambda hp hf (hK.1 hz)).symm ▸ hbp z hz)
    hx hy ht

/-- **Local strict slowdown when `λ_local(z₀) < 2a`**: along any
nonzero tangent vector `v` at `z₀ ∈ Metric.ball 0 1`, `ψ(t) = poincareMetric (φ t z₀) ... ^ 2`
has initial right derivative strictly greater than `-2 * a * ψ 0`. -/
theorem hasDerivWithinAt_poincareMetric_sq_zero_gt_of_lt
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {a : ℝ}
    (hφ : IsInfinitesimalGeneratorOf (-f) φ) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hlt : localContractionRate f z₀ < 2 * a) {v : ℂ} (hv : v ≠ 0) :
    ∃ d : ℝ, HasDerivWithinAt (fun s : ℝ ↦ poincareMetric (φ s z₀) (deriv (φ s) z₀ * v) ^ 2)
      d (Set.Ici 0) 0 ∧ -2 * a * poincareMetric z₀ v ^ 2 < d := by
  have hd := hasDerivWithinAt_poincareMetric_sq_of_generator hφ hz₀ v le_rfl
  have h0 : deriv (φ 0) z₀ = 1 := deriv_zero_eq_one_of_generator hφ hz₀
  rw [hφ.isHolomorphicSemigroup.zero_apply hz₀, h0, one_mul] at hd
  have hpos : 0 < poincareMetric z₀ v ^ 2 := sq_pos_of_pos ((poincareMetric_pos_iff hz₀).mpr hv)
  refine ⟨-localContractionRate f z₀ * poincareMetric z₀ v ^ 2, hd, ?_⟩
  nlinarith

/-- **Strict necessity**: if `localContractionRate f z₀ < 2 * a` at some
`z₀ ∈ K ⊆ Metric.ball 0 1`, then `φ` is not intrinsically contracting on `K` with rate `a`. -/
theorem not_isIntrinsicallyContractingOn_of_localContractionRate_lt
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {K : Set ℂ} {a : ℝ}
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) (hφ : IsInfinitesimalGeneratorOf (-f) φ)
    {z₀ : ℂ} (hz₀K : z₀ ∈ K) (hlt : localContractionRate f z₀ < 2 * a) :
    ¬ IsIntrinsicallyContractingOn φ K a := by
  intro hcon
  have hz₀B : z₀ ∈ Metric.ball (0 : ℂ) 1 := hK hz₀K
  have h0 : deriv (φ 0) z₀ = 1 := deriv_zero_eq_one_of_generator hφ hz₀B
  have hpsi_pos : 0 < poincareMetric z₀ (1 : ℂ) ^ 2 :=
    sq_pos_of_pos ((poincareMetric_pos_iff hz₀B).mpr one_ne_zero)
  have hsq_deriv := hasDerivWithinAt_poincareMetric_sq_of_generator hφ hz₀B 1 le_rfl
  have hsqrt_deriv := hsq_deriv.sqrt (by
    rw [hφ.isHolomorphicSemigroup.zero_apply hz₀B, h0, mul_one]; exact hpsi_pos.ne')
  have hF_deriv : HasDerivWithinAt
      (fun s : ℝ ↦ poincareMetric (φ s z₀) (deriv (φ s) z₀ * 1))
      ((-localContractionRate f z₀ / 2) * poincareMetric z₀ 1) (Set.Ici 0) 0 := by
    have heq : ∀ s ∈ Set.Ici (0 : ℝ),
        Real.sqrt (poincareMetric (φ s z₀) (deriv (φ s) z₀ * 1) ^ 2) =
          poincareMetric (φ s z₀) (deriv (φ s) z₀ * 1) := fun s hs ↦
      Real.sqrt_sq (poincareMetric_nonneg (hφ.isHolomorphicSemigroup.mem_ball hs hz₀B) _)
    refine (hsqrt_deriv.congr (fun s hs ↦ (heq s hs).symm) (heq 0 le_rfl).symm).congr_deriv ?_
    rw [hφ.isHolomorphicSemigroup.zero_apply hz₀B, h0, mul_one,
      Real.sqrt_sq (poincareMetric_nonneg hz₀B _)]
    have hne : poincareMetric z₀ 1 ≠ 0 :=
      ((poincareMetric_pos_iff hz₀B).mpr one_ne_zero).ne'
    field_simp [hne]
  have hdini := (isIntrinsicallyContractingOn_iff.mp hcon).2 z₀ hz₀K 1 0 le_rfl
  rw [Real.upperRightDini_eq_of_hasDerivWithinAt hF_deriv,
    hφ.isHolomorphicSemigroup.zero_apply hz₀B, h0, mul_one, EReal.coe_le_coe_iff] at hdini
  have hpm : 0 < poincareMetric z₀ (1 : ℂ) := (poincareMetric_pos_iff hz₀B).mpr one_ne_zero
  nlinarith

/-- Finite-time violation of `exp (-2 * a * t)` squared Poincaré decay at `z₀` when
`localContractionRate f z₀ < 2 * a`. -/
theorem exists_poincareMetric_sq_gt_exp_of_localContractionRate_lt
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {a : ℝ} (hφ : IsInfinitesimalGeneratorOf (-f) φ)
    {z₀ : ℂ} (hz₀B : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hlt : localContractionRate f z₀ < 2 * a) {v : ℂ} (hv : v ≠ 0) :
    ∃ t > 0, Real.exp (-2 * a * t) * poincareMetric z₀ v ^ 2 <
      poincareMetric (φ t z₀) (deriv (φ t) z₀ * v) ^ 2 := by
  obtain ⟨d, hderiv, hd_gt⟩ :=
    hasDerivWithinAt_poincareMetric_sq_zero_gt_of_lt hφ hz₀B hlt hv
  let g : ℝ → ℝ := fun s ↦
    Real.exp (2 * a * s) * poincareMetric (φ s z₀) (deriv (φ s) z₀ * v) ^ 2
  have hg_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * a * s)) (2 * a * Real.exp (2 * a * 0)) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)).exp
  have hg_deriv : HasDerivWithinAt g (2 * a * poincareMetric z₀ v ^ 2 + d) (Set.Ici 0) 0 := by
    have h0 : deriv (φ 0) z₀ = 1 := deriv_zero_eq_one_of_generator hφ hz₀B
    have hmul := (hg_exp.hasDerivWithinAt (s := Set.Ici 0)).fun_mul hderiv
    exact hmul.congr_deriv (by
      rw [hφ.isHolomorphicSemigroup.zero_apply hz₀B, h0, one_mul, mul_zero, Real.exp_zero,
        one_mul, mul_one])
  have hdg_pos : 0 < 2 * a * poincareMetric z₀ v ^ 2 + d := by linarith
  have htend : Filter.Tendsto (slope g 0) (𝓝[>] 0)
      (𝓝 (2 * a * poincareMetric z₀ v ^ 2 + d)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ hx ↦ ⟨hx.le, hx.ne'⟩)
  have hpos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, hslope⟩ := (hpos_ev.and (htend.eventually (lt_mem_nhds hdg_pos))).exists
  rw [slope_def_field, sub_zero] at hslope
  have hgt : g 0 < g t := by
    have hmul : 0 < t * ((g t - g 0) / t) := mul_pos ht_pos hslope
    rw [mul_div_cancel₀ _ ht_pos.ne'] at hmul
    linarith
  have hg0 : g 0 = poincareMetric z₀ v ^ 2 := by
    have h0 : deriv (φ 0) z₀ = 1 := deriv_zero_eq_one_of_generator hφ hz₀B
    simp [g, hφ.isHolomorphicSemigroup.zero_apply hz₀B, h0]
  refine ⟨t, ht_pos, ?_⟩
  rw [hg0] at hgt
  dsimp [g] at hgt
  calc Real.exp (-2 * a * t) * poincareMetric z₀ v ^ 2
      < Real.exp (-2 * a * t) *
          (Real.exp (2 * a * t) * poincareMetric (φ t z₀) (deriv (φ t) z₀ * v) ^ 2) :=
        mul_lt_mul_of_pos_left hgt (Real.exp_pos _)
    _ = poincareMetric (φ t z₀) (deriv (φ t) z₀ * v) ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * a * t + 2 * a * t = 0 by ring,
          Real.exp_zero, one_mul]

end ExactnessSubstitutionNecessity

end Papers.arxiv_2608_07552
