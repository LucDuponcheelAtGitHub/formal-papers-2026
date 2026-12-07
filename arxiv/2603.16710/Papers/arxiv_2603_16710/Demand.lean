module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao, "Design of Transit Networks:
Global Optimization of Continuous Approximation Models via Geometric Programming",
arXiv:2603.16710 (v1), https://arxiv.org/abs/2603.16710v1. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Demand Distribution Generation (Appendix B)

Formalization of Appendix B of Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin,
and Xiaokuan Zhao, *Design of Transit Networks: Global Optimization of Continuous Approximation
Models via Geometric Programming* (`arXiv:2603.16710v1`).

## Main declarations

- **Monocentric and commute Gaussian demand**:
  - `GaussianDemandParams`, `monocentricDemandParams`, `commuteDemandParams`.
  - `gaussianEndpointFactor`, `rawGaussianDemandLiteral`, `rawGaussianDemand2D`.
  - `integral4`, `scaledDemand`, `integral4_const_mul`, `integral4_pos_of_continuous_pos`,
    `integral4_scaledDemand_eq`, `scaledDemand_nonneg`.
  - `rawGaussianDemandLiteral_continuous`, `rawGaussianDemandLiteral_pos`,
    `rawGaussianDemand2D_continuous`, `rawGaussianDemand2D_pos`,
    `integral4_scaledDemand_rawGaussianDemandLiteral`,
    `integral4_scaledDemand_rawGaussianDemand2D`,
    `total_scaledDemand_eq_D`, `total_scaledDemand_paper_levels_eq_D`.
- **Chessboard demand equation set and solution**:
  - `ChessboardParams`, `ChessboardRates`, `ChessboardRates.SatisfiesSystem`,
    `ChessboardRates.Nonneg`.
  - `printedChessboardSolution`, `repairedChessboardSolution`.
  - `satisfiesSystem_iff_eq_repaired`, `repairedChessboardSolution_satisfiesSystem`,
    `repairedChessboardSolution_lamHL_eq_lamLH`, `repairedChessboardSolution_nonneg`.
  - `printedChessboardSolution_satisfies_other_equations`, `printedChessboardSolution_ratio_eq`,
    `printedChessboardSolution_any_bo_al_not_satisfiesSystem`,
    `printedChessboardSolution_not_satisfiesSystem`.
  - `paperChessboardParams`, `paperChessboardParams_printed_not_satisfiesSystem`,
    `paperChessboardParams_printed_ratio`, `paperChessboardParams_repaired_satisfiesSystem`,
    `paperChessboardParams_repaired_nonneg`, `paperChessboardParams_repaired_values`.

## Source correspondence

- Eq. (18b): `rawGaussianDemandLiteral` (literal print) and
  `rawGaussianDemand2D` (two-dimensional `(x_\theta, y_\theta)` form).
- Eq. (18d): `integral4`, `scaledDemand`,
  `integral4_scaledDemand_eq`, `total_scaledDemand_eq_D`.
- Table 3: `GaussianDemandParams`,
  `monocentricDemandParams`, `commuteDemandParams`.
- Eq. (19): `ChessboardParams`, `ChessboardRates`,
  `ChessboardRates.SatisfiesSystem`, `satisfiesSystem_iff_eq_repaired`.
- Eq. (20): `printedChessboardSolution`,
  `repairedChessboardSolution`, `printedChessboardSolution_not_satisfiesSystem`,
  `paperChessboardParams_printed_not_satisfiesSystem`.

## Formalization Notes

Two statement discrepancies occur in Appendix B of `arXiv:2603.16710v1`:
1. In Eq. (18b), both squared terms in the exponent print
   `x_\theta` instead of `(x_\theta, y_\theta)`, and the column header `\bar{\beta}_{2}` in
   Table 3 stands for
   `\bar{\beta}_{o2}`.
2. In Eq. (20), the denominators carry a factor
   `(2 - \rho_{H\to H})`, which violates the last equation
   `R_H \lambda_{H\to H} / \lambda_{bo,H} = \rho_{H\to H}` of
   Eq. (19h) whenever `\rho_{H\to H} \notin \{1, 2\}`
   (including the study value `\rho_{H\to H} = 0.9`). See
   `printedChessboardSolution_not_satisfiesSystem`,
   `paperChessboardParams_printed_not_satisfiesSystem`, and `satisfiesSystem_iff_eq_repaired`.
-/

public section

namespace Papers.arxiv_2603_16710

namespace TransitNetwork.Demand

/-! ### 1. Monocentric and Commute Gaussian Demand -/

/-- Parameters defining the two-component origin and destination Gaussian demand density in a
grid city. -/
@[ext]
structure GaussianDemandParams : Type where
  /-- Background origin/destination demand baseline `\alpha_1`. -/
  alpha1 : ℝ
  /-- Exponential mixture amplitude `\alpha_2`. -/
  alpha2 : ℝ
  /-- First horizontal scaling factor `\alpha_{31}`. -/
  alpha31 : ℝ
  /-- Second horizontal scaling factor `\alpha_{32}`. -/
  alpha32 : ℝ
  /-- First vertical scaling factor `\alpha_{41}`. -/
  alpha41 : ℝ
  /-- Second vertical scaling factor `\alpha_{42}`. -/
  alpha42 : ℝ
  /-- First origin horizontal shift `\beta_{o1}`. -/
  betaO1 : ℝ
  /-- Second origin horizontal shift `\beta_{o2}`. -/
  betaO2 : ℝ
  /-- First destination horizontal shift `\beta_{d1}`. -/
  betaD1 : ℝ
  /-- Second destination horizontal shift `\beta_{d2}`. -/
  betaD2 : ℝ
  /-- First origin vertical shift `\bar{\beta}_{o1}`. -/
  betaBarO1 : ℝ
  /-- Second origin vertical shift `\bar{\beta}_{o2}`. -/
  betaBarO2 : ℝ
  /-- First destination vertical shift `\bar{\beta}_{d1}`. -/
  betaBarD1 : ℝ
  /-- Second destination vertical shift `\bar{\beta}_{d2}`. -/
  betaBarD2 : ℝ

/-- Monocentric demand parameters from the parameter table for a `10 × 10` km city, centering
both origin and destination Gaussian peaks at `(5, 5)`. -/
@[expose] noncomputable def monocentricDemandParams : GaussianDemandParams where
  alpha1 := 0.0016
  alpha2 := 0.065
  alpha31 := 0.5
  alpha32 := 0
  alpha41 := 0.5
  alpha42 := 0
  betaO1 := 2.5
  betaO2 := 0
  betaD1 := 2.5
  betaD2 := 0
  betaBarO1 := 2.5
  betaBarO2 := 0
  betaBarD1 := 2.5
  betaBarD2 := 0

@[simp] theorem monocentricDemandParams_alpha1 : monocentricDemandParams.alpha1 = 0.0016 := rfl
@[simp] theorem monocentricDemandParams_alpha2 : monocentricDemandParams.alpha2 = 0.065 := rfl
@[simp] theorem monocentricDemandParams_alpha31 : monocentricDemandParams.alpha31 = 0.5 := rfl
@[simp] theorem monocentricDemandParams_alpha32 : monocentricDemandParams.alpha32 = 0 := rfl
@[simp] theorem monocentricDemandParams_alpha41 : monocentricDemandParams.alpha41 = 0.5 := rfl
@[simp] theorem monocentricDemandParams_alpha42 : monocentricDemandParams.alpha42 = 0 := rfl
@[simp] theorem monocentricDemandParams_betaO1 : monocentricDemandParams.betaO1 = 2.5 := rfl
@[simp] theorem monocentricDemandParams_betaO2 : monocentricDemandParams.betaO2 = 0 := rfl
@[simp] theorem monocentricDemandParams_betaD1 : monocentricDemandParams.betaD1 = 2.5 := rfl
@[simp] theorem monocentricDemandParams_betaD2 : monocentricDemandParams.betaD2 = 0 := rfl
@[simp] theorem monocentricDemandParams_betaBarO1 : monocentricDemandParams.betaBarO1 = 2.5 := rfl
@[simp] theorem monocentricDemandParams_betaBarO2 : monocentricDemandParams.betaBarO2 = 0 := rfl
@[simp] theorem monocentricDemandParams_betaBarD1 : monocentricDemandParams.betaBarD1 = 2.5 := rfl
@[simp] theorem monocentricDemandParams_betaBarD2 : monocentricDemandParams.betaBarD2 = 0 := rfl

/-- Commute demand parameters from the parameter table for a `10 × 10` km city, placing the
origin peak near `(2, 8)` and the destination peak near `(8, 2)`. -/
@[expose]
noncomputable def commuteDemandParams : GaussianDemandParams where
  alpha1 := 0.00044
  alpha2 := 0.70
  alpha31 := 0.5
  alpha32 := 0
  alpha41 := 0.5
  alpha42 := 0
  betaO1 := 1.0
  betaO2 := 0
  betaD1 := 4.0
  betaD2 := 0
  betaBarO1 := 4.0
  betaBarO2 := 0
  betaBarD1 := 1.0
  betaBarD2 := 0

@[simp] theorem commuteDemandParams_alpha1 : commuteDemandParams.alpha1 = 0.00044 := rfl
@[simp] theorem commuteDemandParams_alpha2 : commuteDemandParams.alpha2 = 0.70 := rfl
@[simp] theorem commuteDemandParams_alpha31 : commuteDemandParams.alpha31 = 0.5 := rfl
@[simp] theorem commuteDemandParams_alpha32 : commuteDemandParams.alpha32 = 0 := rfl
@[simp] theorem commuteDemandParams_alpha41 : commuteDemandParams.alpha41 = 0.5 := rfl
@[simp] theorem commuteDemandParams_alpha42 : commuteDemandParams.alpha42 = 0 := rfl
@[simp] theorem commuteDemandParams_betaO1 : commuteDemandParams.betaO1 = 1.0 := rfl
@[simp] theorem commuteDemandParams_betaO2 : commuteDemandParams.betaO2 = 0 := rfl
@[simp] theorem commuteDemandParams_betaD1 : commuteDemandParams.betaD1 = 4.0 := rfl
@[simp] theorem commuteDemandParams_betaD2 : commuteDemandParams.betaD2 = 0 := rfl
@[simp] theorem commuteDemandParams_betaBarO1 : commuteDemandParams.betaBarO1 = 4.0 := rfl
@[simp] theorem commuteDemandParams_betaBarO2 : commuteDemandParams.betaBarO2 = 0 := rfl
@[simp] theorem commuteDemandParams_betaBarD1 : commuteDemandParams.betaBarD1 = 1.0 := rfl
@[simp] theorem commuteDemandParams_betaBarD2 : commuteDemandParams.betaBarD2 = 0 := rfl

/-- Single-endpoint two-component Gaussian factor at coordinates `(x, y)`. -/
@[expose]
noncomputable def gaussianEndpointFactor
    (a1 a2 a31 a32 a41 a42 b1 b2 bBar1 bBar2 x y : ℝ) : ℝ :=
  a1 + a2 * (Real.exp (-(a31 * x - b1) ^ 2 - (a41 * y - bBar1) ^ 2) +
    Real.exp (-(a32 * x - b2) ^ 2 - (a42 * y - bBar2) ^ 2))

/-- Definitional expansion of `gaussianEndpointFactor`. -/
theorem gaussianEndpointFactor_def
    (a1 a2 a31 a32 a41 a42 b1 b2 bBar1 bBar2 x y : ℝ) :
    gaussianEndpointFactor a1 a2 a31 a32 a41 a42 b1 b2 bBar1 bBar2 x y =
      a1 + a2 * (Real.exp (-(a31 * x - b1) ^ 2 - (a41 * y - bBar1) ^ 2) +
        Real.exp (-(a32 * x - b2) ^ 2 - (a42 * y - bBar2) ^ 2)) := rfl

/-- Continuity of `gaussianEndpointFactor` as a function of `(x, y)`. -/
theorem gaussianEndpointFactor_continuous
    (a1 a2 a31 a32 a41 a42 b1 b2 bBar1 bBar2 : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦
      gaussianEndpointFactor a1 a2 a31 a32 a41 a42 b1 b2 bBar1 bBar2 q.1 q.2) := by
  unfold gaussianEndpointFactor
  fun_prop

/-- Strict positivity of `gaussianEndpointFactor` whenever `0 < a1` and `0 ≤ a2`. -/
theorem gaussianEndpointFactor_pos
    {a1 a2 : ℝ} (ha1 : 0 < a1) (ha2 : 0 ≤ a2)
    (a31 a32 a41 a42 b1 b2 bBar1 bBar2 x y : ℝ) :
    0 < gaussianEndpointFactor a1 a2 a31 a32 a41 a42 b1 b2 bBar1 bBar2 x y := by
  rw [gaussianEndpointFactor_def]
  positivity

/-- Literal unnormalized Gaussian demand density `\lambda'(x_o, y_o, x_d, y_d)` as printed in
the heterogeneous demand formula, where both squared terms in each factor evaluate at `x_\theta`.
-/
@[expose]
noncomputable def rawGaussianDemandLiteral (p : GaussianDemandParams) :
    ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun xo _ xd _ ↦
    gaussianEndpointFactor p.alpha1 p.alpha2 p.alpha31 p.alpha32 p.alpha41 p.alpha42
      p.betaO1 p.betaO2 p.betaBarO1 p.betaBarO2 xo xo *
    gaussianEndpointFactor p.alpha1 p.alpha2 p.alpha31 p.alpha32 p.alpha41 p.alpha42
      p.betaD1 p.betaD2 p.betaBarD1 p.betaBarD2 xd xd

/-- Definitional expansion of `rawGaussianDemandLiteral`. -/
theorem rawGaussianDemandLiteral_def (p : GaussianDemandParams) (xo yo xd yd : ℝ) :
    rawGaussianDemandLiteral p xo yo xd yd =
      (p.alpha1 + p.alpha2 * (Real.exp (-(p.alpha31 * xo - p.betaO1) ^ 2 -
        (p.alpha41 * xo - p.betaBarO1) ^ 2) +
        Real.exp (-(p.alpha32 * xo - p.betaO2) ^ 2 -
          (p.alpha42 * xo - p.betaBarO2) ^ 2))) *
      (p.alpha1 + p.alpha2 * (Real.exp (-(p.alpha31 * xd - p.betaD1) ^ 2 -
        (p.alpha41 * xd - p.betaBarD1) ^ 2) +
        Real.exp (-(p.alpha32 * xd - p.betaD2) ^ 2 -
          (p.alpha42 * xd - p.betaBarD2) ^ 2))) := rfl

/-- Two-dimensional unnormalized Gaussian demand density `\lambda'(x_o, y_o, x_d, y_d)` using
spatial coordinates `(x_\theta, y_\theta)` for `\theta \in \{o, d\}`. -/
@[expose]
noncomputable def rawGaussianDemand2D (p : GaussianDemandParams) (xo yo xd yd : ℝ) : ℝ :=
  gaussianEndpointFactor p.alpha1 p.alpha2 p.alpha31 p.alpha32 p.alpha41 p.alpha42
    p.betaO1 p.betaO2 p.betaBarO1 p.betaBarO2 xo yo *
  gaussianEndpointFactor p.alpha1 p.alpha2 p.alpha31 p.alpha32 p.alpha41 p.alpha42
    p.betaD1 p.betaD2 p.betaBarD1 p.betaBarD2 xd yd

/-- Definitional expansion of `rawGaussianDemand2D`. -/
theorem rawGaussianDemand2D_def (p : GaussianDemandParams) (xo yo xd yd : ℝ) :
    rawGaussianDemand2D p xo yo xd yd =
      (p.alpha1 + p.alpha2 * (Real.exp (-(p.alpha31 * xo - p.betaO1) ^ 2 -
        (p.alpha41 * yo - p.betaBarO1) ^ 2) +
        Real.exp (-(p.alpha32 * xo - p.betaO2) ^ 2 -
          (p.alpha42 * yo - p.betaBarO2) ^ 2))) *
      (p.alpha1 + p.alpha2 * (Real.exp (-(p.alpha31 * xd - p.betaD1) ^ 2 -
        (p.alpha41 * yd - p.betaBarD1) ^ 2) +
        Real.exp (-(p.alpha32 * xd - p.betaD2) ^ 2 -
          (p.alpha42 * yd - p.betaBarD2) ^ 2))) := rfl

/-- Joint continuity of `rawGaussianDemandLiteral p` on `ℝ^4`. -/
theorem rawGaussianDemandLiteral_continuous (p : GaussianDemandParams) :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦
      rawGaussianDemandLiteral p q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  cases p
  unfold rawGaussianDemandLiteral gaussianEndpointFactor
  fun_prop

/-- Joint continuity of `rawGaussianDemand2D p` on `ℝ^4`. -/
theorem rawGaussianDemand2D_continuous (p : GaussianDemandParams) :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦
      rawGaussianDemand2D p q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  cases p
  unfold rawGaussianDemand2D gaussianEndpointFactor
  fun_prop

/-- Strict positivity of `rawGaussianDemandLiteral p` everywhere when `0 < p.alpha1` and
`0 ≤ p.alpha2`. -/
theorem rawGaussianDemandLiteral_pos {p : GaussianDemandParams}
    (h1 : 0 < p.alpha1) (h2 : 0 ≤ p.alpha2) (xo yo xd yd : ℝ) :
    0 < rawGaussianDemandLiteral p xo yo xd yd := by
  exact mul_pos
    (gaussianEndpointFactor_pos h1 h2 _ _ _ _ _ _ _ _ _ _)
    (gaussianEndpointFactor_pos h1 h2 _ _ _ _ _ _ _ _ _ _)

/-- Strict positivity of `rawGaussianDemand2D p` everywhere when `0 < p.alpha1` and
`0 ≤ p.alpha2`. -/
theorem rawGaussianDemand2D_pos {p : GaussianDemandParams}
    (h1 : 0 < p.alpha1) (h2 : 0 ≤ p.alpha2) (xo yo xd yd : ℝ) :
    0 < rawGaussianDemand2D p xo yo xd yd := by
  exact mul_pos
    (gaussianEndpointFactor_pos h1 h2 _ _ _ _ _ _ _ _ _ _)
    (gaussianEndpointFactor_pos h1 h2 _ _ _ _ _ _ _ _ _ _)

/-- Fourfold iterated interval integral of `f` over `[0, R]^4`. -/
@[expose]
noncomputable def integral4 (R : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ xo in (0 : ℝ)..R, ∫ yo in (0 : ℝ)..R, ∫ xd in (0 : ℝ)..R, ∫ yd in (0 : ℝ)..R,
    f xo yo xd yd

/-- Definitional expansion of `integral4`. -/
theorem integral4_def (R : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    integral4 R f =
      ∫ xo in (0 : ℝ)..R, ∫ yo in (0 : ℝ)..R, ∫ xd in (0 : ℝ)..R, ∫ yd in (0 : ℝ)..R,
        f xo yo xd yd := rfl

/-- Constant scalar multiplication pulls out of `integral4`. -/
@[simp]
theorem integral4_const_mul (R c : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    integral4 R (fun xo yo xd yd ↦ c * f xo yo xd yd) = c * integral4 R f := by
  simp only [integral4_def, intervalIntegral.integral_const_mul]

/-- Proportionally scaled demand density `\lambda(x_o, y_o, x_d, y_d)` normalized to total
demand `D` over `[0, R]^4`. -/
@[expose]
noncomputable def scaledDemand (D R : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (xo yo xd yd : ℝ) : ℝ :=
  D / integral4 R f * f xo yo xd yd

/-- Definitional expansion of `scaledDemand`. -/
theorem scaledDemand_def (D R : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (xo yo xd yd : ℝ) :
    scaledDemand D R f xo yo xd yd = D / integral4 R f * f xo yo xd yd := rfl

private lemma integral_pos_of_continuousOn_pos {R : ℝ} {g : ℝ → ℝ}
    (hR : 0 < R) (hg_cont : ContinuousOn g (Set.Icc 0 R))
    (hg_pos : ∀ x ∈ Set.Icc 0 R, 0 < g x) :
    0 < ∫ x in (0 : ℝ)..R, g x := by
  refine intervalIntegral.integral_pos hR hg_cont ?_ ⟨0, Set.left_mem_Icc.mpr hR.le, ?_⟩
  · intro x hx
    exact (hg_pos x (Set.Ioc_subset_Icc_self hx)).le
  · exact hg_pos 0 (Set.left_mem_Icc.mpr hR.le)

private lemma continuousOn_intervalIntegral_of_continuousOn
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {s : Set X} (hs : IsCompact s)
    {a b : ℝ} (hab : a ≤ b) {F : X → ℝ → ℝ}
    (hF : ContinuousOn (fun p : X × ℝ ↦ F p.1 p.2) (s ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, F x t) s := by
  obtain ⟨M, hM⟩ := (hs.prod isCompact_Icc).bddAbove_image hF.norm
  intro x₀ hx₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.eventually_iff_exists_mem.mpr ⟨s, self_mem_nhdsWithin, fun x hx ↦ ?_⟩
    have hx_cont : ContinuousOn (F x) (Set.Icc a b) := by
      refine hF.comp (f := fun t : ℝ ↦ (x, t)) (continuous_const.prodMk continuous_id).continuousOn
        ?_
      intro t ht
      exact ⟨hx, ht⟩
    have hu : ContinuousOn (F x) (Set.uIoc a b) :=
      hx_cont.mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)
    exact hu.aestronglyMeasurable measurableSet_uIoc
  · refine Filter.eventually_iff_exists_mem.mpr ⟨s, self_mem_nhdsWithin, fun x hx ↦ ?_⟩
    filter_upwards with t ht
    have ht_icc : t ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at ht
      exact Set.Ioc_subset_Icc_self ht
    exact hM ⟨(x, t), ⟨hx, ht_icc⟩, rfl⟩
  · filter_upwards with t ht
    have ht_icc : t ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at ht
      exact Set.Ioc_subset_Icc_self ht
    have ht_cont : ContinuousOn (fun x ↦ F x t) s := by
      refine hF.comp (f := fun x : X ↦ (x, t)) (continuous_id.prodMk continuous_const).continuousOn
        ?_
      intro x hx
      exact ⟨hx, ht_icc⟩
    exact ht_cont x₀ hx₀

/-- Any continuous strictly positive integrand on `[0, R]^4` with `0 < R` has strictly positive
fourfold integral `integral4 R f`. -/
theorem integral4_pos_of_continuous_pos {R : ℝ} {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : 0 < R)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 R ×ˢ Set.Icc 0 R ×ˢ Set.Icc 0 R ×ˢ Set.Icc 0 R))
    (hf_pos : ∀ x₁ ∈ Set.Icc 0 R, ∀ x₂ ∈ Set.Icc 0 R,
      ∀ x₃ ∈ Set.Icc 0 R, ∀ x₄ ∈ Set.Icc 0 R, 0 < f x₁ x₂ x₃ x₄) :
    0 < integral4 R f := by
  let f3 : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ x₃ ↦ ∫ x₄ in (0 : ℝ)..R, f x₁ x₂ x₃ x₄
  let s3 : Set (ℝ × ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc 0 R ×ˢ Set.Icc 0 R
  have hs3 : IsCompact s3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf3_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f3 q.1 q.2.1 q.2.2) s3 := by
    refine continuousOn_intervalIntegral_of_continuousOn hs3 hR.le ?_
    refine hf_cont.comp (f := fun p : (ℝ × ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2))
      (Continuous.continuousOn (by fun_prop)) ?_
    rintro ⟨⟨x₁, x₂, x₃⟩, x₄⟩ ⟨⟨hx₁, hx₂, hx₃⟩, hx₄⟩
    exact ⟨hx₁, hx₂, hx₃, hx₄⟩
  have hf3_pos : ∀ x₁ ∈ Set.Icc 0 R, ∀ x₂ ∈ Set.Icc 0 R, ∀ x₃ ∈ Set.Icc 0 R,
      0 < f3 x₁ x₂ x₃ := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃
    refine integral_pos_of_continuousOn_pos hR ?_ (hf_pos x₁ hx₁ x₂ hx₂ x₃ hx₃)
    refine hf_cont.comp (f := fun x₄ : ℝ ↦ (x₁, x₂, x₃, x₄))
      (Continuous.continuousOn (by fun_prop)) ?_
    intro x₄ hx₄
    exact ⟨hx₁, hx₂, hx₃, hx₄⟩
  let f2 : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ ∫ x₃ in (0 : ℝ)..R, f3 x₁ x₂ x₃
  let s2 : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc 0 R
  have hs2 : IsCompact s2 := isCompact_Icc.prod isCompact_Icc
  have hf2_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f2 q.1 q.2) s2 := by
    refine continuousOn_intervalIntegral_of_continuousOn hs2 hR.le ?_
    refine hf3_cont.comp (f := fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2))
      (Continuous.continuousOn (by fun_prop)) ?_
    rintro ⟨⟨x₁, x₂⟩, x₃⟩ ⟨⟨hx₁, hx₂⟩, hx₃⟩
    exact ⟨hx₁, hx₂, hx₃⟩
  have hf2_pos : ∀ x₁ ∈ Set.Icc 0 R, ∀ x₂ ∈ Set.Icc 0 R, 0 < f2 x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂
    refine integral_pos_of_continuousOn_pos hR ?_ (hf3_pos x₁ hx₁ x₂ hx₂)
    refine hf3_cont.comp (f := fun x₃ : ℝ ↦ (x₁, x₂, x₃))
      (Continuous.continuousOn (by fun_prop)) ?_
    intro x₃ hx₃
    exact ⟨hx₁, hx₂, hx₃⟩
  let f1 : ℝ → ℝ := fun x₁ ↦ ∫ x₂ in (0 : ℝ)..R, f2 x₁ x₂
  have hf1_cont : ContinuousOn f1 (Set.Icc 0 R) :=
    continuousOn_intervalIntegral_of_continuousOn isCompact_Icc hR.le hf2_cont
  have hf1_pos : ∀ x₁ ∈ Set.Icc 0 R, 0 < f1 x₁ := by
    intro x₁ hx₁
    refine integral_pos_of_continuousOn_pos hR ?_ (hf2_pos x₁ hx₁)
    refine hf2_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro x₂ hx₂
    exact ⟨hx₁, hx₂⟩
  rw [integral4_def]
  exact integral_pos_of_continuousOn_pos hR hf1_cont hf1_pos

/-- Integrating `scaledDemand D R f` over `[0, R]^4` recovers the total demand `D` whenever
`0 < R` and `f` is continuous and strictly positive on `[0, R]^4`. -/
theorem integral4_scaledDemand_eq {D R : ℝ} {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : 0 < R)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 R ×ˢ Set.Icc 0 R ×ˢ Set.Icc 0 R ×ˢ Set.Icc 0 R))
    (hf_pos : ∀ x₁ ∈ Set.Icc 0 R, ∀ x₂ ∈ Set.Icc 0 R,
      ∀ x₃ ∈ Set.Icc 0 R, ∀ x₄ ∈ Set.Icc 0 R, 0 < f x₁ x₂ x₃ x₄) :
    integral4 R (scaledDemand D R f) = D := by
  have hI_pos : 0 < integral4 R f := integral4_pos_of_continuous_pos hR hf_cont hf_pos
  change integral4 R (fun xo yo xd yd ↦ D / integral4 R f * f xo yo xd yd) = D
  rw [integral4_const_mul]
  exact div_mul_cancel₀ D hI_pos.ne'

/-- Nonnegativity of `scaledDemand D R f` on `[0, R]^4` when `0 ≤ D`, `0 < R`, and `f` is
continuous and strictly positive on `[0, R]^4`. -/
theorem scaledDemand_nonneg {D R : ℝ} {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hD : 0 ≤ D) (hR : 0 < R)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 R ×ˢ Set.Icc 0 R ×ˢ Set.Icc 0 R ×ˢ Set.Icc 0 R))
    (hf_pos : ∀ x₁ ∈ Set.Icc 0 R, ∀ x₂ ∈ Set.Icc 0 R,
      ∀ x₃ ∈ Set.Icc 0 R, ∀ x₄ ∈ Set.Icc 0 R, 0 < f x₁ x₂ x₃ x₄)
    {xo yo xd yd : ℝ} (hxo : xo ∈ Set.Icc 0 R) (hyo : yo ∈ Set.Icc 0 R)
    (hxd : xd ∈ Set.Icc 0 R) (hyd : yd ∈ Set.Icc 0 R) :
    0 ≤ scaledDemand D R f xo yo xd yd := by
  have hI_pos : 0 < integral4 R f := integral4_pos_of_continuous_pos hR hf_cont hf_pos
  have hf_val : 0 < f xo yo xd yd := hf_pos xo hxo yo hyo xd hxd yd hyd
  rw [scaledDemand_def]
  exact mul_nonneg (div_nonneg hD hI_pos.le) hf_val.le

/-- Total scaled demand equals `D` for `rawGaussianDemandLiteral` whenever `0 < R`,
`0 < p.alpha1`, and `0 ≤ p.alpha2`. -/
theorem integral4_scaledDemand_rawGaussianDemandLiteral (D R : ℝ) (hR : 0 < R)
    (p : GaussianDemandParams) (h1 : 0 < p.alpha1) (h2 : 0 ≤ p.alpha2) :
    integral4 R (scaledDemand D R (rawGaussianDemandLiteral p)) = D :=
  integral4_scaledDemand_eq hR (rawGaussianDemandLiteral_continuous p).continuousOn
    fun xo _ yo _ xd _ yd _ ↦ rawGaussianDemandLiteral_pos h1 h2 xo yo xd yd

/-- Total scaled demand equals `D` for `rawGaussianDemand2D` whenever `0 < R`,
`0 < p.alpha1`, and `0 ≤ p.alpha2`. -/
theorem integral4_scaledDemand_rawGaussianDemand2D (D R : ℝ) (hR : 0 < R)
    (p : GaussianDemandParams) (h1 : 0 < p.alpha1) (h2 : 0 ≤ p.alpha2) :
    integral4 R (scaledDemand D R (rawGaussianDemand2D p)) = D :=
  integral4_scaledDemand_eq hR (rawGaussianDemand2D_continuous p).continuousOn
    fun xo _ yo _ xd _ yd _ ↦ rawGaussianDemand2D_pos h1 h2 xo yo xd yd

/-- Specialization of total scaled demand conservation on the `10 × 10` km city (`R = 10`) to
both `rawGaussianDemandLiteral` and `rawGaussianDemand2D` at `monocentricDemandParams` and
`commuteDemandParams` for arbitrary total demand `D`. -/
theorem total_scaledDemand_eq_D (D : ℝ) :
    integral4 10 (scaledDemand D 10 (rawGaussianDemandLiteral monocentricDemandParams)) = D ∧
    integral4 10 (scaledDemand D 10 (rawGaussianDemandLiteral commuteDemandParams)) = D ∧
    integral4 10 (scaledDemand D 10 (rawGaussianDemand2D monocentricDemandParams)) = D ∧
    integral4 10 (scaledDemand D 10 (rawGaussianDemand2D commuteDemandParams)) = D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact integral4_scaledDemand_rawGaussianDemandLiteral D 10 (by norm_num)
      monocentricDemandParams (by norm_num) (by norm_num)
  · exact integral4_scaledDemand_rawGaussianDemandLiteral D 10 (by norm_num)
      commuteDemandParams (by norm_num) (by norm_num)
  · exact integral4_scaledDemand_rawGaussianDemand2D D 10 (by norm_num)
      monocentricDemandParams (by norm_num) (by norm_num)
  · exact integral4_scaledDemand_rawGaussianDemand2D D 10 (by norm_num)
      commuteDemandParams (by norm_num) (by norm_num)

/-- Verification of total scaled demand conservation at the four case-study demand levels
`D ∈ {5000, 10000, 50000, 100000}` for both demand formulations and both parameter sets. -/
theorem total_scaledDemand_paper_levels_eq_D :
    (integral4 10 (scaledDemand 5000 10 (rawGaussianDemandLiteral monocentricDemandParams)) =
      5000 ∧
    integral4 10 (scaledDemand 10000 10 (rawGaussianDemandLiteral monocentricDemandParams)) =
      10000 ∧
    integral4 10 (scaledDemand 50000 10 (rawGaussianDemandLiteral monocentricDemandParams)) =
      50000 ∧
    integral4 10 (scaledDemand 100000 10 (rawGaussianDemandLiteral monocentricDemandParams)) =
      100000) ∧
    (integral4 10 (scaledDemand 5000 10 (rawGaussianDemandLiteral commuteDemandParams)) =
      5000 ∧
    integral4 10 (scaledDemand 10000 10 (rawGaussianDemandLiteral commuteDemandParams)) =
      10000 ∧
    integral4 10 (scaledDemand 50000 10 (rawGaussianDemandLiteral commuteDemandParams)) =
      50000 ∧
    integral4 10 (scaledDemand 100000 10 (rawGaussianDemandLiteral commuteDemandParams)) =
      100000) ∧
    (integral4 10 (scaledDemand 5000 10 (rawGaussianDemand2D monocentricDemandParams)) =
      5000 ∧
    integral4 10 (scaledDemand 10000 10 (rawGaussianDemand2D monocentricDemandParams)) =
      10000 ∧
    integral4 10 (scaledDemand 50000 10 (rawGaussianDemand2D monocentricDemandParams)) =
      50000 ∧
    integral4 10 (scaledDemand 100000 10 (rawGaussianDemand2D monocentricDemandParams)) =
      100000) ∧
    (integral4 10 (scaledDemand 5000 10 (rawGaussianDemand2D commuteDemandParams)) = 5000 ∧
    integral4 10 (scaledDemand 10000 10 (rawGaussianDemand2D commuteDemandParams)) = 10000 ∧
    integral4 10 (scaledDemand 50000 10 (rawGaussianDemand2D commuteDemandParams)) = 50000 ∧
    integral4 10 (scaledDemand 100000 10 (rawGaussianDemand2D commuteDemandParams)) = 100000) :=
  ⟨⟨(total_scaledDemand_eq_D 5000).1, (total_scaledDemand_eq_D 10000).1,
    (total_scaledDemand_eq_D 50000).1, (total_scaledDemand_eq_D 100000).1⟩,
   ⟨(total_scaledDemand_eq_D 5000).2.1, (total_scaledDemand_eq_D 10000).2.1,
    (total_scaledDemand_eq_D 50000).2.1, (total_scaledDemand_eq_D 100000).2.1⟩,
   ⟨(total_scaledDemand_eq_D 5000).2.2.1, (total_scaledDemand_eq_D 10000).2.2.1,
    (total_scaledDemand_eq_D 50000).2.2.1, (total_scaledDemand_eq_D 100000).2.2.1⟩,
   ⟨(total_scaledDemand_eq_D 5000).2.2.2, (total_scaledDemand_eq_D 10000).2.2.2,
    (total_scaledDemand_eq_D 50000).2.2.2, (total_scaledDemand_eq_D 100000).2.2.2⟩⟩

/-! ### 2. Chessboard Demand Equation Set and Exact Solution -/

/-- Parameters for the two-zone (`H` high-density, `L` low-density) chessboard demand model. -/
@[ext]
structure ChessboardParams : Type where
  /-- Total passenger demand `D`. -/
  demand : ℝ
  /-- Area `R_H` of the high-density region. -/
  areaH : ℝ
  /-- Area `R_L` of the low-density region. -/
  areaL : ℝ
  /-- Proportion `\rho_H` of total demand leaving and arriving in high-density regions. -/
  rhoH : ℝ
  /-- Proportion `\rho_{H\to H}` of high-density origin demand staying in high-density regions. -/
  rhoHH : ℝ

/-- Unknown demand densities solved by the chessboard transfer equation set. -/
@[ext]
structure ChessboardRates : Type where
  /-- Origin-destination density `\lambda_{H\to H}` from high-density to high-density. -/
  lamHH : ℝ
  /-- Origin-destination density `\lambda_{H\to L}` from high-density to low-density. -/
  lamHL : ℝ
  /-- Origin-destination density `\lambda_{L\to H}` from low-density to high-density. -/
  lamLH : ℝ
  /-- Origin-destination density `\lambda_{L\to L}` from low-density to low-density. -/
  lamLL : ℝ
  /-- Departure demand density `\lambda_{bo,H}` leaving high-density regions. -/
  lamBoH : ℝ
  /-- Departure demand density `\lambda_{bo,L}` leaving low-density regions. -/
  lamBoL : ℝ
  /-- Arrival demand density `\lambda_{al,H}` arriving in high-density regions. -/
  lamAlH : ℝ
  /-- Arrival demand density `\lambda_{al,L}` arriving in low-density regions. -/
  lamAlL : ℝ

/-- The nine-equation chessboard passenger transfer system. -/
@[expose]
def ChessboardRates.SatisfiesSystem (r : ChessboardRates) (p : ChessboardParams) : Prop :=
  r.lamBoH = p.areaH * r.lamHH + p.areaL * r.lamHL ∧
  r.lamBoL = p.areaH * r.lamLH + p.areaL * r.lamLL ∧
  r.lamAlH = p.areaH * r.lamHH + p.areaL * r.lamLH ∧
  r.lamAlL = p.areaH * r.lamHL + p.areaL * r.lamLL ∧
  p.areaH * r.lamBoH + p.areaL * r.lamBoL = p.demand ∧
  p.areaH * r.lamAlH + p.areaL * r.lamAlL = p.demand ∧
  p.areaH * r.lamBoH / p.demand = p.rhoH ∧
  p.areaH * r.lamAlH / p.demand = p.rhoH ∧
  p.areaH * r.lamHH / r.lamBoH = p.rhoHH

/-- Equivalence characterization of `ChessboardRates.SatisfiesSystem`. -/
theorem ChessboardRates.satisfiesSystem_iff (r : ChessboardRates) (p : ChessboardParams) :
    r.SatisfiesSystem p ↔
      r.lamBoH = p.areaH * r.lamHH + p.areaL * r.lamHL ∧
      r.lamBoL = p.areaH * r.lamLH + p.areaL * r.lamLL ∧
      r.lamAlH = p.areaH * r.lamHH + p.areaL * r.lamLH ∧
      r.lamAlL = p.areaH * r.lamHL + p.areaL * r.lamLL ∧
      p.areaH * r.lamBoH + p.areaL * r.lamBoL = p.demand ∧
      p.areaH * r.lamAlH + p.areaL * r.lamAlL = p.demand ∧
      p.areaH * r.lamBoH / p.demand = p.rhoH ∧
      p.areaH * r.lamAlH / p.demand = p.rhoH ∧
      p.areaH * r.lamHH / r.lamBoH = p.rhoHH := by rfl

/-- Componentwise nonnegativity of a chessboard rate tuple. -/
@[expose]
def ChessboardRates.Nonneg (r : ChessboardRates) : Prop :=
  0 ≤ r.lamHH ∧ 0 ≤ r.lamHL ∧ 0 ≤ r.lamLH ∧ 0 ≤ r.lamLL ∧
  0 ≤ r.lamBoH ∧ 0 ≤ r.lamBoL ∧ 0 ≤ r.lamAlH ∧ 0 ≤ r.lamAlL

/-- Equivalence characterization of `ChessboardRates.Nonneg`. -/
theorem ChessboardRates.nonneg_iff (r : ChessboardRates) :
    r.Nonneg ↔
      0 ≤ r.lamHH ∧ 0 ≤ r.lamHL ∧ 0 ≤ r.lamLH ∧ 0 ≤ r.lamLL ∧
      0 ≤ r.lamBoH ∧ 0 ≤ r.lamBoL ∧ 0 ≤ r.lamAlH ∧ 0 ≤ r.lamAlL := by rfl

/-- The solution printed in Appendix B with `(2 - \rho_{H\to H})` factors in the denominators,
paired with the region boarding and alighting densities determined by `D, R_H, R_L, \rho_H`. -/
@[expose]
noncomputable def printedChessboardSolution (p : ChessboardParams) : ChessboardRates where
  lamHH := p.demand * p.rhoH / (p.areaH ^ 2 * (2 - p.rhoHH))
  lamHL := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL * (2 - p.rhoHH))
  lamLH := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL * (2 - p.rhoHH))
  lamLL :=
    p.demand * (2 - p.rhoHH - 3 * p.rhoH + 2 * p.rhoH * p.rhoHH) /
      (p.areaL ^ 2 * (2 - p.rhoHH))
  lamBoH := p.demand * p.rhoH / p.areaH
  lamBoL := p.demand * (1 - p.rhoH) / p.areaL
  lamAlH := p.demand * p.rhoH / p.areaH
  lamAlL := p.demand * (1 - p.rhoH) / p.areaL

/-- Definitional expansion of `printedChessboardSolution`. -/
theorem printedChessboardSolution_def (p : ChessboardParams) :
    printedChessboardSolution p =
      { lamHH := p.demand * p.rhoH / (p.areaH ^ 2 * (2 - p.rhoHH))
        lamHL := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL * (2 - p.rhoHH))
        lamLH := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL * (2 - p.rhoHH))
        lamLL :=
          p.demand * (2 - p.rhoHH - 3 * p.rhoH + 2 * p.rhoH * p.rhoHH) /
            (p.areaL ^ 2 * (2 - p.rhoHH))
        lamBoH := p.demand * p.rhoH / p.areaH
        lamBoL := p.demand * (1 - p.rhoH) / p.areaL
        lamAlH := p.demand * p.rhoH / p.areaH
        lamAlL := p.demand * (1 - p.rhoH) / p.areaL } := rfl

@[simp] theorem printedChessboardSolution_lamHH (p : ChessboardParams) :
    (printedChessboardSolution p).lamHH = p.demand * p.rhoH / (p.areaH ^ 2 * (2 - p.rhoHH)) := rfl
@[simp] theorem printedChessboardSolution_lamHL (p : ChessboardParams) :
    (printedChessboardSolution p).lamHL =
      p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL * (2 - p.rhoHH)) := rfl
@[simp] theorem printedChessboardSolution_lamLH (p : ChessboardParams) :
    (printedChessboardSolution p).lamLH =
      p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL * (2 - p.rhoHH)) := rfl
@[simp] theorem printedChessboardSolution_lamLL (p : ChessboardParams) :
    (printedChessboardSolution p).lamLL =
      p.demand * (2 - p.rhoHH - 3 * p.rhoH + 2 * p.rhoH * p.rhoHH) /
        (p.areaL ^ 2 * (2 - p.rhoHH)) := rfl
@[simp] theorem printedChessboardSolution_lamBoH (p : ChessboardParams) :
    (printedChessboardSolution p).lamBoH = p.demand * p.rhoH / p.areaH := rfl
@[simp] theorem printedChessboardSolution_lamBoL (p : ChessboardParams) :
    (printedChessboardSolution p).lamBoL = p.demand * (1 - p.rhoH) / p.areaL := rfl
@[simp] theorem printedChessboardSolution_lamAlH (p : ChessboardParams) :
    (printedChessboardSolution p).lamAlH = p.demand * p.rhoH / p.areaH := rfl
@[simp] theorem printedChessboardSolution_lamAlL (p : ChessboardParams) :
    (printedChessboardSolution p).lamAlL = p.demand * (1 - p.rhoH) / p.areaL := rfl

/-- The unique exact solution to the chessboard passenger transfer equation set. -/
@[expose]
noncomputable def repairedChessboardSolution (p : ChessboardParams) : ChessboardRates where
  lamHH := p.demand * p.rhoH * p.rhoHH / p.areaH ^ 2
  lamHL := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL)
  lamLH := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL)
  lamLL := p.demand * (1 - 2 * p.rhoH + p.rhoH * p.rhoHH) / p.areaL ^ 2
  lamBoH := p.demand * p.rhoH / p.areaH
  lamBoL := p.demand * (1 - p.rhoH) / p.areaL
  lamAlH := p.demand * p.rhoH / p.areaH
  lamAlL := p.demand * (1 - p.rhoH) / p.areaL

/-- Definitional expansion of `repairedChessboardSolution`. -/
theorem repairedChessboardSolution_def (p : ChessboardParams) :
    repairedChessboardSolution p =
      { lamHH := p.demand * p.rhoH * p.rhoHH / p.areaH ^ 2
        lamHL := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL)
        lamLH := p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL)
        lamLL := p.demand * (1 - 2 * p.rhoH + p.rhoH * p.rhoHH) / p.areaL ^ 2
        lamBoH := p.demand * p.rhoH / p.areaH
        lamBoL := p.demand * (1 - p.rhoH) / p.areaL
        lamAlH := p.demand * p.rhoH / p.areaH
        lamAlL := p.demand * (1 - p.rhoH) / p.areaL } := rfl

@[simp] theorem repairedChessboardSolution_lamHH (p : ChessboardParams) :
    (repairedChessboardSolution p).lamHH = p.demand * p.rhoH * p.rhoHH / p.areaH ^ 2 := rfl
@[simp] theorem repairedChessboardSolution_lamHL (p : ChessboardParams) :
    (repairedChessboardSolution p).lamHL =
      p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL) := rfl
@[simp] theorem repairedChessboardSolution_lamLH (p : ChessboardParams) :
    (repairedChessboardSolution p).lamLH =
      p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL) := rfl
@[simp] theorem repairedChessboardSolution_lamLL (p : ChessboardParams) :
    (repairedChessboardSolution p).lamLL =
      p.demand * (1 - 2 * p.rhoH + p.rhoH * p.rhoHH) / p.areaL ^ 2 := rfl
@[simp] theorem repairedChessboardSolution_lamBoH (p : ChessboardParams) :
    (repairedChessboardSolution p).lamBoH = p.demand * p.rhoH / p.areaH := rfl
@[simp] theorem repairedChessboardSolution_lamBoL (p : ChessboardParams) :
    (repairedChessboardSolution p).lamBoL = p.demand * (1 - p.rhoH) / p.areaL := rfl
@[simp] theorem repairedChessboardSolution_lamAlH (p : ChessboardParams) :
    (repairedChessboardSolution p).lamAlH = p.demand * p.rhoH / p.areaH := rfl
@[simp] theorem repairedChessboardSolution_lamAlL (p : ChessboardParams) :
    (repairedChessboardSolution p).lamAlL = p.demand * (1 - p.rhoH) / p.areaL := rfl

/-- Off-diagonal symmetry `\lambda_{H\to L} = \lambda_{L\to H}` of the repaired solution. -/
theorem repairedChessboardSolution_lamHL_eq_lamLH (p : ChessboardParams) :
    (repairedChessboardSolution p).lamHL = (repairedChessboardSolution p).lamLH := rfl

/-- Under `D ≠ 0`, `R_H ≠ 0`, `R_L ≠ 0`, and `\rho_H ≠ 0`, a rate tuple satisfies the chessboard
equation set if and only if it equals `repairedChessboardSolution p`. -/
theorem satisfiesSystem_iff_eq_repaired {p : ChessboardParams} (r : ChessboardRates)
    (hD : p.demand ≠ 0) (hRH : p.areaH ≠ 0) (hRL : p.areaL ≠ 0) (hρH : p.rhoH ≠ 0) :
    r.SatisfiesSystem p ↔ r = repairedChessboardSolution p := by
  constructor
  · intro h
    rcases (r.satisfiesSystem_iff p).mp h with
      ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩
    have hBoH_mul : p.areaH * r.lamBoH = p.demand * p.rhoH :=
      ((div_eq_iff hD).mp h7).trans (mul_comm _ _)
    have hAlH_mul : p.areaH * r.lamAlH = p.demand * p.rhoH :=
      ((div_eq_iff hD).mp h8).trans (mul_comm _ _)
    have hBoH : r.lamBoH = p.demand * p.rhoH / p.areaH := (eq_div_iff_mul_eq hRH).mpr (by
      linarith)
    have hAlH : r.lamAlH = p.demand * p.rhoH / p.areaH := (eq_div_iff_mul_eq hRH).mpr (by
      linarith)
    have hBoH_ne : r.lamBoH ≠ 0 := by
      rw [hBoH]
      exact div_ne_zero (mul_ne_zero hD hρH) hRH
    have hHH_mul : p.areaH * r.lamHH = p.rhoHH * r.lamBoH := (div_eq_iff hBoH_ne).mp h9
    have hHH : r.lamHH = p.demand * p.rhoH * p.rhoHH / p.areaH ^ 2 := by
      have hsq : p.areaH ^ 2 ≠ 0 := pow_ne_zero 2 hRH
      rw [eq_div_iff hsq]
      calc
        r.lamHH * p.areaH ^ 2 = p.areaH * (p.areaH * r.lamHH) := by ring
        _ = p.areaH * (p.rhoHH * r.lamBoH) := by rw [hHH_mul]
        _ = p.rhoHH * (p.areaH * r.lamBoH) := by ring
        _ = p.rhoHH * (p.demand * p.rhoH) := by rw [hBoH_mul]
        _ = p.demand * p.rhoH * p.rhoHH := by ring
    have hBoL : r.lamBoL = p.demand * (1 - p.rhoH) / p.areaL := by
      rw [eq_div_iff hRL]
      linarith
    have hAlL : r.lamAlL = p.demand * (1 - p.rhoH) / p.areaL := by
      rw [eq_div_iff hRL]
      linarith
    have hHL : r.lamHL = p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL) := by
      have hRLH : p.areaH * p.areaL ≠ 0 := mul_ne_zero hRH hRL
      rw [eq_div_iff hRLH]
      have hmul : p.areaH * (p.areaL * r.lamHL) = p.demand * p.rhoH * (1 - p.rhoHH) := by
        have hstep1 : p.areaL * r.lamHL = r.lamBoH - p.areaH * r.lamHH := by linarith
        rw [hstep1]
        calc
          p.areaH * (r.lamBoH - p.areaH * r.lamHH)
              = p.areaH * r.lamBoH - p.areaH * (p.areaH * r.lamHH) := by ring
          _ = p.demand * p.rhoH - p.areaH * (p.rhoHH * r.lamBoH) := by rw [hBoH_mul, hHH_mul]
          _ = p.demand * p.rhoH - p.rhoHH * (p.areaH * r.lamBoH) := by ring
          _ = p.demand * p.rhoH - p.rhoHH * (p.demand * p.rhoH) := by rw [hBoH_mul]
          _ = p.demand * p.rhoH * (1 - p.rhoHH) := by ring
      linarith
    have hLH : r.lamLH = p.demand * p.rhoH * (1 - p.rhoHH) / (p.areaH * p.areaL) := by
      have hRLH : p.areaH * p.areaL ≠ 0 := mul_ne_zero hRH hRL
      rw [eq_div_iff hRLH]
      have hmul : p.areaH * (p.areaL * r.lamLH) = p.demand * p.rhoH * (1 - p.rhoHH) := by
        have hstep1 : p.areaL * r.lamLH = r.lamAlH - p.areaH * r.lamHH := by linarith
        rw [hstep1]
        calc
          p.areaH * (r.lamAlH - p.areaH * r.lamHH)
              = p.areaH * r.lamAlH - p.areaH * (p.areaH * r.lamHH) := by ring
          _ = p.demand * p.rhoH - p.areaH * (p.rhoHH * r.lamBoH) := by rw [hAlH_mul, hHH_mul]
          _ = p.demand * p.rhoH - p.rhoHH * (p.areaH * r.lamBoH) := by ring
          _ = p.demand * p.rhoH - p.rhoHH * (p.demand * p.rhoH) := by rw [hBoH_mul]
          _ = p.demand * p.rhoH * (1 - p.rhoHH) := by ring
      linarith
    have hLL : r.lamLL = p.demand * (1 - 2 * p.rhoH + p.rhoH * p.rhoHH) / p.areaL ^ 2 := by
      have hsq : p.areaL ^ 2 ≠ 0 := pow_ne_zero 2 hRL
      rw [eq_div_iff hsq]
      have hLH_mul : p.areaH * (p.areaL * r.lamLH) = p.demand * p.rhoH * (1 - p.rhoHH) := by
        rw [hLH]
        field_simp
      have hBoL_mul : p.areaL * r.lamBoL = p.demand * (1 - p.rhoH) := by linarith
      calc
        r.lamLL * p.areaL ^ 2 = p.areaL * (p.areaL * r.lamLL) := by ring
        _ = p.areaL * (r.lamBoL - p.areaH * r.lamLH) := by rw [h2]; ring
        _ = p.areaL * r.lamBoL - p.areaH * (p.areaL * r.lamLH) := by ring
        _ = p.demand * (1 - p.rhoH) - p.demand * p.rhoH * (1 - p.rhoHH) := by
          rw [hBoL_mul, hLH_mul]
        _ = p.demand * (1 - 2 * p.rhoH + p.rhoH * p.rhoHH) := by ring
    ext <;> simp [hHH, hHL, hLH, hLL, hBoH, hBoL, hAlH, hAlL]
  · rintro rfl
    rw [ChessboardRates.satisfiesSystem_iff]
    have hBoH_ne : (repairedChessboardSolution p).lamBoH ≠ 0 := by
      simp only [repairedChessboardSolution_lamBoH]
      exact div_ne_zero (mul_ne_zero hD hρH) hRH
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [repairedChessboardSolution_lamHH, repairedChessboardSolution_lamHL,
        repairedChessboardSolution_lamLH, repairedChessboardSolution_lamLL,
        repairedChessboardSolution_lamBoH, repairedChessboardSolution_lamBoL,
        repairedChessboardSolution_lamAlH, repairedChessboardSolution_lamAlL] at hBoH_ne ⊢ <;>
      field_simp <;>
      ring

/-- Direct existence statement: `repairedChessboardSolution p` satisfies the chessboard system
whenever `D ≠ 0`, `R_H ≠ 0`, `R_L ≠ 0`, and `\rho_H ≠ 0`. -/
theorem repairedChessboardSolution_satisfiesSystem (p : ChessboardParams)
    (hD : p.demand ≠ 0) (hRH : p.areaH ≠ 0) (hRL : p.areaL ≠ 0) (hρH : p.rhoH ≠ 0) :
    (repairedChessboardSolution p).SatisfiesSystem p :=
  (satisfiesSystem_iff_eq_repaired (repairedChessboardSolution p) hD hRH hRL hρH).mpr rfl

/-- Componentwise nonnegativity of `repairedChessboardSolution p` under physical parameter bounds
including the compatibility condition `2 * \rho_H ≤ 1 + \rho_H * \rho_{H\to H}` ensuring
`0 ≤ \lambda_{L\to L}`. -/
theorem repairedChessboardSolution_nonneg (p : ChessboardParams)
    (hD : 0 ≤ p.demand) (hRH : 0 < p.areaH) (hRL : 0 < p.areaL)
    (hρH0 : 0 ≤ p.rhoH) (hρH1 : p.rhoH ≤ 1)
    (hρHH0 : 0 ≤ p.rhoHH) (hρHH1 : p.rhoHH ≤ 1)
    (hCompat : 2 * p.rhoH ≤ 1 + p.rhoH * p.rhoHH) :
    (repairedChessboardSolution p).Nonneg := by
  rw [ChessboardRates.nonneg_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [repairedChessboardSolution_lamHH]
    exact div_nonneg (mul_nonneg (mul_nonneg hD hρH0) hρHH0) (sq_nonneg p.areaH)
  · simp only [repairedChessboardSolution_lamHL]
    exact div_nonneg (mul_nonneg (mul_nonneg hD hρH0) (sub_nonneg.mpr hρHH1))
      (mul_nonneg hRH.le hRL.le)
  · simp only [repairedChessboardSolution_lamLH]
    exact div_nonneg (mul_nonneg (mul_nonneg hD hρH0) (sub_nonneg.mpr hρHH1))
      (mul_nonneg hRH.le hRL.le)
  · simp only [repairedChessboardSolution_lamLL]
    exact div_nonneg (mul_nonneg hD (by linarith)) (sq_nonneg p.areaL)
  · simp only [repairedChessboardSolution_lamBoH]
    exact div_nonneg (mul_nonneg hD hρH0) hRH.le
  · simp only [repairedChessboardSolution_lamBoL]
    exact div_nonneg (mul_nonneg hD (sub_nonneg.mpr hρH1)) hRL.le
  · simp only [repairedChessboardSolution_lamAlH]
    exact div_nonneg (mul_nonneg hD hρH0) hRH.le
  · simp only [repairedChessboardSolution_lamAlL]
    exact div_nonneg (mul_nonneg hD (sub_nonneg.mpr hρH1)) hRL.le

/-- The printed Appendix B formulas satisfy the first eight equations of the chessboard system
whenever `D ≠ 0`, `R_H ≠ 0`, `R_L ≠ 0`, and `\rho_{H\to H} ≠ 2`. -/
theorem printedChessboardSolution_satisfies_other_equations (p : ChessboardParams)
    (hD : p.demand ≠ 0) (hRH : p.areaH ≠ 0) (hRL : p.areaL ≠ 0) (hρHH2 : p.rhoHH ≠ 2) :
    let r := printedChessboardSolution p
    r.lamBoH = p.areaH * r.lamHH + p.areaL * r.lamHL ∧
    r.lamBoL = p.areaH * r.lamLH + p.areaL * r.lamLL ∧
    r.lamAlH = p.areaH * r.lamHH + p.areaL * r.lamLH ∧
    r.lamAlL = p.areaH * r.lamHL + p.areaL * r.lamLL ∧
    p.areaH * r.lamBoH + p.areaL * r.lamBoL = p.demand ∧
    p.areaH * r.lamAlH + p.areaL * r.lamAlL = p.demand ∧
    p.areaH * r.lamBoH / p.demand = p.rhoH ∧
    p.areaH * r.lamAlH / p.demand = p.rhoH := by
  have h2sub : 2 - p.rhoHH ≠ 0 := sub_ne_zero.mpr (Ne.symm hρHH2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [printedChessboardSolution_lamHH, printedChessboardSolution_lamHL,
      printedChessboardSolution_lamLH, printedChessboardSolution_lamLL,
      printedChessboardSolution_lamBoH, printedChessboardSolution_lamBoL,
      printedChessboardSolution_lamAlH, printedChessboardSolution_lamAlL] <;>
    field_simp <;>
    ring

/-- The printed Appendix B formulas yield the high-density internal ratio `1 / (2 - \rho_{H\to H})`
instead of `\rho_{H\to H}`. -/
theorem printedChessboardSolution_ratio_eq (p : ChessboardParams)
    (hD : p.demand ≠ 0) (hRH : p.areaH ≠ 0) (hρH : p.rhoH ≠ 0) (hρHH2 : p.rhoHH ≠ 2) :
    p.areaH * (printedChessboardSolution p).lamHH / (printedChessboardSolution p).lamBoH =
      1 / (2 - p.rhoHH) := by
  have h2sub : 2 - p.rhoHH ≠ 0 := sub_ne_zero.mpr (Ne.symm hρHH2)
  simp only [printedChessboardSolution_lamHH, printedChessboardSolution_lamBoH]
  field_simp

/-- No extension `(lamBoH, lamBoL, lamAlH, lamAlL)` of the printed `\lambda_{H\to H}` formula
can satisfy the chessboard system when `D ≠ 0`, `R_H ≠ 0`, `R_L ≠ 0`, `\rho_H ≠ 0`,
`\rho_{H\to H} ≠ 1`, and `\rho_{H\to H} ≠ 2`. -/
theorem printedChessboardSolution_any_bo_al_not_satisfiesSystem {p : ChessboardParams}
    {r : ChessboardRates} (hHH : r.lamHH = (printedChessboardSolution p).lamHH)
    (hD : p.demand ≠ 0) (hRH : p.areaH ≠ 0) (hRL : p.areaL ≠ 0)
    (hρH : p.rhoH ≠ 0) (hρHH1 : p.rhoHH ≠ 1) (hρHH2 : p.rhoHH ≠ 2) :
    ¬ r.SatisfiesSystem p := by
  intro hSat
  have hEq : r = repairedChessboardSolution p :=
    (satisfiesSystem_iff_eq_repaired r hD hRH hRL hρH).mp hSat
  have hHH_eq :
      (printedChessboardSolution p).lamHH = (repairedChessboardSolution p).lamHH := by
    rw [← hHH, hEq]
  simp only [printedChessboardSolution_lamHH, repairedChessboardSolution_lamHH] at hHH_eq
  have h2sub : 2 - p.rhoHH ≠ 0 := sub_ne_zero.mpr (Ne.symm hρHH2)
  field_simp at hHH_eq
  have hsq_zero : (p.rhoHH - 1) ^ 2 = 0 := by linarith
  exact hρHH1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- The printed solution of Appendix B fails to satisfy the chessboard equation set whenever
`D ≠ 0`, `R_H ≠ 0`, `R_L ≠ 0`, `\rho_H ≠ 0`, `\rho_{H\to H} ≠ 1`, and `\rho_{H\to H} ≠ 2`. -/
theorem printedChessboardSolution_not_satisfiesSystem (p : ChessboardParams)
    (hD : p.demand ≠ 0) (hRH : p.areaH ≠ 0) (hRL : p.areaL ≠ 0)
    (hρH : p.rhoH ≠ 0) (hρHH1 : p.rhoHH ≠ 1) (hρHH2 : p.rhoHH ≠ 2) :
    ¬ (printedChessboardSolution p).SatisfiesSystem p :=
  printedChessboardSolution_any_bo_al_not_satisfiesSystem
    (p := p) rfl hD hRH hRL hρH hρHH1 hρHH2

/-- Concrete study parameters for the chessboard demand model on the `10 × 10` km city
(`R_H + R_L = 100 = 10^2`, `D = 50000`, `\rho_H = \rho_{H\to H} = 0.9`). -/
@[expose]
noncomputable def paperChessboardParams : ChessboardParams where
  demand := 50000
  areaH := 50
  areaL := 50
  rhoH := 0.9
  rhoHH := 0.9

@[simp] theorem paperChessboardParams_demand : paperChessboardParams.demand = 50000 := rfl
@[simp] theorem paperChessboardParams_areaH : paperChessboardParams.areaH = 50 := rfl
@[simp] theorem paperChessboardParams_areaL : paperChessboardParams.areaL = 50 := rfl
@[simp] theorem paperChessboardParams_rhoH : paperChessboardParams.rhoH = 0.9 := rfl
@[simp] theorem paperChessboardParams_rhoHH : paperChessboardParams.rhoHH = 0.9 := rfl

/-- Concrete counterexample showing that the printed Appendix B chessboard formula does not
satisfy the defining equation set at the paper's parameters `paperChessboardParams`. -/
theorem paperChessboardParams_printed_not_satisfiesSystem :
    ¬ (printedChessboardSolution paperChessboardParams).SatisfiesSystem paperChessboardParams :=
  printedChessboardSolution_not_satisfiesSystem paperChessboardParams
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At `paperChessboardParams`, the printed formula yields high-density ratio `10 / 11` rather
than `\rho_{H\to H} = 9 / 10`. -/
theorem paperChessboardParams_printed_ratio :
    paperChessboardParams.areaH * (printedChessboardSolution paperChessboardParams).lamHH /
      (printedChessboardSolution paperChessboardParams).lamBoH = 10 / 11 := by
  rw [printedChessboardSolution_ratio_eq paperChessboardParams
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp only [paperChessboardParams_rhoHH]
  norm_num

/-- At `paperChessboardParams`, the repaired solution satisfies the chessboard equation set. -/
theorem paperChessboardParams_repaired_satisfiesSystem :
    (repairedChessboardSolution paperChessboardParams).SatisfiesSystem paperChessboardParams :=
  repairedChessboardSolution_satisfiesSystem paperChessboardParams
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At `paperChessboardParams`, all eight components of the repaired solution are nonnegative. -/
theorem paperChessboardParams_repaired_nonneg :
    (repairedChessboardSolution paperChessboardParams).Nonneg :=
  repairedChessboardSolution_nonneg paperChessboardParams
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Explicit rational values of `repairedChessboardSolution` at `paperChessboardParams`. -/
theorem paperChessboardParams_repaired_values :
    (repairedChessboardSolution paperChessboardParams).lamHH = 81 / 5 ∧
    (repairedChessboardSolution paperChessboardParams).lamHL = 9 / 5 ∧
    (repairedChessboardSolution paperChessboardParams).lamLH = 9 / 5 ∧
    (repairedChessboardSolution paperChessboardParams).lamLL = 1 / 5 ∧
    (repairedChessboardSolution paperChessboardParams).lamBoH = 900 ∧
    (repairedChessboardSolution paperChessboardParams).lamBoL = 100 ∧
    (repairedChessboardSolution paperChessboardParams).lamAlH = 900 ∧
    (repairedChessboardSolution paperChessboardParams).lamAlL = 100 := by
  simp only [repairedChessboardSolution_lamHH, repairedChessboardSolution_lamHL,
    repairedChessboardSolution_lamLH, repairedChessboardSolution_lamLL,
    repairedChessboardSolution_lamBoH, repairedChessboardSolution_lamBoL,
    repairedChessboardSolution_lamAlH, repairedChessboardSolution_lamAlL,
    paperChessboardParams_demand, paperChessboardParams_areaH, paperChessboardParams_areaL,
    paperChessboardParams_rhoH, paperChessboardParams_rhoHH]
  norm_num

end TransitNetwork.Demand

end Papers.arxiv_2603_16710
