module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nozomi Nakatsuyama and Masatomo Takahashi,
   "Bertrand Legendre curves in the unit tangent bundle over Euclidean plane",
   arXiv:2604.07905 (v1, Nakatsuyama-Takahashi-arXiv.tex), https://arxiv.org/abs/2604.07905.
   Original paper copyright (c) 2026 Nozomi Nakatsuyama and Masatomo Takahashi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Geometry.WaveFront.LegendreCurve
public import PaperLib.Geometry.WaveFront.LegendreCuspCriteria
public import Papers.arxiv_2604_07905.BertrandRegular
public import Papers.arxiv_2604_07905.AssociatedCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bertrand Legendre Curves, Curvature Formulas, Regular–Legendre Duality, and Special Cases

Formalizes the core theory of Bertrand Legendre curves in the unit tangent bundle
$\mathbb{R}^2 \times S^1$ over the Euclidean plane `EuclideanSpace ℝ (Fin 2)` under standard Lean
axioms:

1. **Bertrand Legendre mate predicates and fixed-angle specializations**: defines
   `AreLegendreMatesWithOn`, `AreLegendreMatesOn`, and `IsBertrandLegendreCurveOn`, together with
   fixed-angle moving-frame specializations `AreAngleLegendreMatesWithOn`,
   `IsAngleBertrandLegendreWithOn`, and `IsAngleBertrandLegendreCurveOn`, proving symmetry under
   $\lambda \mapsto -\lambda$ and non-coincidence on nontrivial convex subintervals.
2. **Uniqueness of the mate normal and differential characterization**: proves that frame
   alignment $\cos\theta\,\nu + \sin\theta\,\mu = \cos\tau\,\overline{\nu} +
   \sin\tau\,\overline{\mu}$ uniquely forces $\overline{\nu}(t) =
   \cos(\theta(t) - \tau(t))\,\nu(t) + \sin(\theta(t) - \tau(t))\,\mu(t)$ at every point
   (including singular points where $\overline{\beta}(t) = 0$), establishes both the fixed-angle
   and existential-angle characterizations via `bertrandLegendreExpr = 0` without any sign
   obstruction, and supplies a concrete direction-mismatch counterexample on `unitCircle`.
3. **Legendre curvature and cusp criteria of Bertrand Legendre mates**: computes $(\overline{\ell},
   \overline{\beta})$ (`bertrandMateL`, `bertrandMateBeta`) for any $(\mathbf{v},
   \overline{\mathbf{w}})$-mate pair $(\overline{\gamma}, \overline{\nu})$ on a nontrivial convex
   interval and derives bidirectional $3/2$-, $5/2$-, $4/3$-, and $5/3$-cusp recognition criteria
   for $\overline{\gamma}$ at interior points in terms of $(\overline{\ell}, \overline{\beta})$.
4. **Duality between Bertrand Legendre curves and Bertrand regular curves**: proves that regular
   Legendre mates descend to Bertrand regular mates with signed Frenet-angle shifts
   $\theta - \pi/2$ and $\tau - \pi/2$, proves the converse lift `(γ, regularNormal I γ)` and
   `(γBar, regularNormal I γBar)` with the repaired `+` sign in the normal-coframe expansion, and
   refutes the literal `-` sign on parallel horizontal lines.
5. **Six special cases and global cusp-frontal mates**: characterizes parallel curves $(0, 0)$
   (including sharpness of $c \neq 0$ at $\lambda = 0$), evolutes $(0, \pi/2)$, involutes
   $(\pi/2, 0)$, straight lines $(\pi/2, \pi/2)$ (proving that both base curves lie on a common
   affine line), $\theta_0$-evolutoids $(\theta_0, \pi/2)$, and $\tau_0$-involutoids
   $(\pi/2, \tau_0)$, and exhibits `(unitCircle, unitCircle)` and its cuspidal frontal
   `(circleInvolute, rot90 ∘ unitCircle)` as global Bertrand Legendre mates on `univ` with a
   $(2, 3)$-cusp at `0`.

## Main declarations

* `Papers.arxiv_2604_07905.AreLegendreMatesWithOn`, `AreLegendreMatesOn`,
  `IsBertrandLegendreCurveOn`, `AreAngleLegendreMatesWithOn`, `IsAngleBertrandLegendreWithOn`,
  `IsAngleBertrandLegendreCurveOn`.
* `Papers.arxiv_2604_07905.normal_eq_bertrandMateNormal_of_planarRot_eq`,
  `areAngleLegendreMatesWithOn_iff`, `isAngleBertrandLegendreWithOn_iff`,
  `isAngleBertrandLegendreCurveOn_iff`, `isBertrandLegendreCurveOn_iff_exists_angles`,
  `exists_isBertrandLegendreCurveOn_iff_exists_angles`,
  `bertrandLegendre_direction_mismatch_counterexample`.
* `Papers.arxiv_2604_07905.curvature_of_areAngleLegendreMatesWithOn`,
  `curvature_of_areLegendreMatesWithOn`, `bertrandMateL`, `bertrandMateBeta`,
  `isThreeTwoCusp_of_areAngleLegendreMatesWithOn_iff`,
  `isFiveTwoCusp_of_areAngleLegendreMatesWithOn_iff`,
  `isFourThreeCusp_of_areAngleLegendreMatesWithOn_iff`,
  `isFiveThreeCusp_of_areAngleLegendreMatesWithOn_iff`.
* `Papers.arxiv_2604_07905.areBertrandRegularMatesWithOn_of_areLegendreMatesWithOn`,
  `areLegendreMatesWithOn_regularNormal_of_areBertrandRegularMatesWithOn`,
  `relations_bl_br_two_sign_counterexample`.
* `Papers.arxiv_2604_07905.isAngleBertrandLegendreWithOn_zero_zero_iff`,
  `isAngleBertrandLegendreCurveOn_zero_zero`, `not_isAngleBertrandLegendreWithOn_zero_zero_zero`,
  `isAngleBertrandLegendreWithOn_zero_pi_div_two_iff`,
  `isAngleBertrandLegendreWithOn_pi_div_two_zero_iff`,
  `isAngleBertrandLegendreWithOn_pi_div_two_pi_div_two_iff`,
  `isAngleBertrandLegendreCurveOn_pi_div_two_pi_div_two_iff`, `eq_line_of_legendreL_eq_zero`,
  `exists_line_of_areAngleLegendreMatesWithOn_pi_div_two`,
  `isAngleBertrandLegendreWithOn_const_pi_div_two_iff`,
  `isAngleBertrandLegendreWithOn_pi_div_two_const_iff`,
  `areAngleLegendreMatesWithOn_unitCircle_circleInvolute`,
  `isThreeTwoCusp_circleInvolute_via_bertrandMate`.

## Source correspondence

* `arXiv:2604.07905v1` (`Nakatsuyama-Takahashi-arXiv.tex`,
  Section 4, lines 421–659):
  - `\label{Bertrand-type-Legendre}` (Definition 4.1, lines 428–433): `AreLegendreMatesWithOn`,
    `AreLegendreMatesOn`, `IsBertrandLegendreCurveOn`, `AreAngleLegendreMatesWithOn`,
    `IsAngleBertrandLegendreWithOn`, `IsAngleBertrandLegendreCurveOn`.
  - `\label{vw-Legendre}`, `\label{vw-Legendre-condition}` (Theorem 4.2, lines 442–537):
    `normal_eq_bertrandMateNormal_of_planarRot_eq`, `areAngleLegendreMatesWithOn_iff`,
    `isAngleBertrandLegendreWithOn_iff`, `isAngleBertrandLegendreCurveOn_iff`,
    `isBertrandLegendreCurveOn_iff_exists_angles`,
    `exists_isBertrandLegendreCurveOn_iff_exists_angles`.
  - `\label{curvature-Bertrand-Legendre-curve}` (Proposition 4.3, lines 551–571):
    `curvature_of_areAngleLegendreMatesWithOn`, `curvature_of_areLegendreMatesWithOn`,
    `bertrandMateL`, `bertrandMateBeta`.
  - Cusp criteria for Bertrand Legendre mates (Remark 4.4, lines 575–578):
    `isThreeTwoCusp_of_areAngleLegendreMatesWithOn_iff`,
    `isFiveTwoCusp_of_areAngleLegendreMatesWithOn_iff`,
    `isFourThreeCusp_of_areAngleLegendreMatesWithOn_iff`,
    `isFiveThreeCusp_of_areAngleLegendreMatesWithOn_iff`,
    `isThreeTwoCusp_circleInvolute_via_bertrandMate`.
  - `\label{relations-BL-BR}` (Proposition 4.5 `(1)` and `(2)`, lines 584–628):
    `areBertrandRegularMatesWithOn_of_areLegendreMatesWithOn`,
    `areLegendreMatesWithOn_regularNormal_of_areBertrandRegularMatesWithOn`,
    `relations_bl_br_two_sign_counterexample`.
  - `\label{vw-Legendre-special}` (Corollary 4.6 `(1)`–`(6)`, lines 632–657):
    `isAngleBertrandLegendreWithOn_zero_zero_iff`, `isAngleBertrandLegendreCurveOn_zero_zero`,
    `not_isAngleBertrandLegendreWithOn_zero_zero_zero`,
    `isAngleBertrandLegendreWithOn_zero_pi_div_two_iff`,
    `isAngleBertrandLegendreCurveOn_zero_pi_div_two_iff`,
    `isAngleBertrandLegendreWithOn_pi_div_two_zero_iff`,
    `isAngleBertrandLegendreCurveOn_pi_div_two_zero_iff`,
    `isAngleBertrandLegendreWithOn_pi_div_two_pi_div_two_iff`,
    `isAngleBertrandLegendreCurveOn_pi_div_two_pi_div_two_iff`, `eq_line_of_legendreL_eq_zero`,
    `exists_line_of_areAngleLegendreMatesWithOn_pi_div_two`,
    `isAngleBertrandLegendreWithOn_const_pi_div_two_iff`,
    `isAngleBertrandLegendreCurveOn_const_pi_div_two_iff`,
    `isAngleBertrandLegendreWithOn_pi_div_two_const_iff`,
    `isAngleBertrandLegendreCurveOn_pi_div_two_const_iff`.

## Formalization Notes

1. **Direction-field binding in Theorem 4.2**: In Theorem 4.2, the smooth
   unit vector fields $\mathbf{v}, \overline{\mathbf{w}} : I \to S^1$ are fixed inputs to the
   $(\mathbf{v}, \overline{\mathbf{w}})$-Bertrand Legendre predicate, while $\lambda, \theta,
   \tau$ are existentially quantified on the right-hand side without binding $\mathbf{v} =
   \overline{\mathbf{w}}$ or $\mathbf{v} = \cos\theta\,\nu + \sin\theta\,\mu$. Without those
   bindings, taking $(\gamma, \nu) = (\mathrm{unitCircle}, \mathrm{unitCircle})$, $\mathbf{v} =
   \mathrm{unitCircle}$, $\overline{\mathbf{w}} = -\mathrm{unitCircle}$, $\lambda = -1$, $\theta =
   0$, and $\tau = \pi/2$ on $\mathbb{R}$ satisfies `\label{vw-Legendre-condition}` identically
   yet fails `IsBertrandLegendreCurveOn` (`bertrandLegendre_direction_mismatch_counterexample`).
   Binding $\mathbf{v} = \overline{\mathbf{w}}$ and $\mathbf{v} = \mathrm{planarRot}\,\theta\,\nu$
   yields the exact equivalence `isBertrandLegendreCurveOn_iff_exists_angles`.
2. **Sign in Proposition 4.5(2)**: Line 603 (and line 624 of the
   proof) writes
   $\mathbf{v} = \cos(\theta - \pi/2)\,\mathbf{n} - \sin(\theta - \pi/2)\,J(\mathbf{n})$
   and $\overline{\mathbf{w}} = \cos(\tau - \pi/2)\,\overline{\mathbf{n}} -
   \sin(\tau - \pi/2)\,J(\overline{\mathbf{n}})$. Since $J(\mathbf{n}) = -\mathbf{t}$ and
   $\sin(\theta - \pi/2) = -\cos\theta$, the two minus signs cancel to give a `+` sign:
   $\cos(\theta - \pi/2)\,\mathbf{n} + \sin(\theta - \pi/2)\,J(\mathbf{n}) =
   \sin\theta\,\mathbf{n} + \cos\theta\,\mathbf{t} = \mathbf{v}$. The literal `-` formula gives
   $-\mathbf{t}$ at $\theta = 0$, refuted on parallel horizontal lines by
   `relations_bl_br_two_sign_counterexample` and repaired in
   `areLegendreMatesWithOn_regularNormal_of_areBertrandRegularMatesWithOn`.
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2604_07905

open EuclideanGeometry LegendreCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Bertrand Legendre mate predicates and fixed-angle specializations -/

/-- Two Legendre curves `(γ, ν)` and `(γBar, νBar)` on `I` are `(v, wBar)`-mates with scalar
function `lam` if `v` and `wBar` are smooth unit vector fields on `I`, `lam` is smooth on `I` with
`IsNotIdenticallyZeroOn I lam`, and `γBar t = γ t + lam t • v t` and `v t = wBar t` hold for all
`t ∈ I`. -/
@[expose] def AreLegendreMatesWithOn (I : Set ℝ) (γ ν γBar νBar v wBar : ℝ → ℝ²)
    (lam : ℝ → ℝ) : Prop :=
  IsLegendreCurveOn I γ ν ∧ IsLegendreCurveOn I γBar νBar ∧
    ContDiffOn ℝ ∞ v I ∧ ContDiffOn ℝ ∞ wBar I ∧
    (∀ t ∈ I, ‖v t‖ = 1) ∧ (∀ t ∈ I, ‖wBar t‖ = 1) ∧
    ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
    (∀ t ∈ I, γBar t = γ t + lam t • v t) ∧ ∀ t ∈ I, v t = wBar t
theorem areLegendreMatesWithOn_def (I : Set ℝ) (γ ν γBar νBar v wBar : ℝ → ℝ²) (lam : ℝ → ℝ) :
    AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam =
      (IsLegendreCurveOn I γ ν ∧ IsLegendreCurveOn I γBar νBar ∧
        ContDiffOn ℝ ∞ v I ∧ ContDiffOn ℝ ∞ wBar I ∧
        (∀ t ∈ I, ‖v t‖ = 1) ∧ (∀ t ∈ I, ‖wBar t‖ = 1) ∧
        ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ t ∈ I, γBar t = γ t + lam t • v t) ∧ ∀ t ∈ I, v t = wBar t) := rfl
@[simp, grind =] theorem areLegendreMatesWithOn_iff (I : Set ℝ) (γ ν γBar νBar v wBar : ℝ → ℝ²)
    (lam : ℝ → ℝ) :
    AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam ↔
      IsLegendreCurveOn I γ ν ∧ IsLegendreCurveOn I γBar νBar ∧
        ContDiffOn ℝ ∞ v I ∧ ContDiffOn ℝ ∞ wBar I ∧
        (∀ t ∈ I, ‖v t‖ = 1) ∧ (∀ t ∈ I, ‖wBar t‖ = 1) ∧
        ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ t ∈ I, γBar t = γ t + lam t • v t) ∧ ∀ t ∈ I, v t = wBar t := Iff.rfl

/-- First Legendre-curve component of `AreLegendreMatesWithOn`. -/
theorem AreLegendreMatesWithOn.isLegendreCurveOn_left {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam) : IsLegendreCurveOn I γ ν := h.1

/-- Second Legendre-curve component of `AreLegendreMatesWithOn`. -/
theorem AreLegendreMatesWithOn.isLegendreCurveOn_right {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam) : IsLegendreCurveOn I γBar νBar :=
  h.2.1

/-- Smoothness of the scalar distance function `lam` in `AreLegendreMatesWithOn`. -/
theorem AreLegendreMatesWithOn.contDiffOn_lam {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam) : ContDiffOn ℝ ∞ lam I :=
  h.2.2.2.2.2.2.1

/-- Dense-support property `IsNotIdenticallyZeroOn I lam` of `AreLegendreMatesWithOn`. -/
theorem AreLegendreMatesWithOn.isNotIdenticallyZeroOn {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam) : IsNotIdenticallyZeroOn I lam :=
  h.2.2.2.2.2.2.2.1

/-- Pointwise displacement relation `γBar t = γ t + lam t • v t` of `AreLegendreMatesWithOn`. -/
theorem AreLegendreMatesWithOn.curve_eq {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam) {t : ℝ} (ht : t ∈ I) :
    γBar t = γ t + lam t • v t := h.2.2.2.2.2.2.2.2.1 t ht

/-- Pointwise direction-field equality `v t = wBar t` of `AreLegendreMatesWithOn`. -/
theorem AreLegendreMatesWithOn.vec_eq {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam) {t : ℝ} (ht : t ∈ I) :
    v t = wBar t := h.2.2.2.2.2.2.2.2.2 t ht

/-- Symmetry of `AreLegendreMatesWithOn` upon negating `lam` and swapping the two Legendre curves
and their direction fields. -/
theorem AreLegendreMatesWithOn.symm {I : Set ℝ} {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam) :
    AreLegendreMatesWithOn I γBar νBar γ ν wBar v (fun t ↦ -lam t) := by
  rcases h with ⟨hγ, hγBar, hv, hw, hv1, hw1, hlam, hnz, hrel, hvw⟩
  refine ⟨hγBar, hγ, hw, hv, hw1, hv1, hlam.neg, (isNotIdenticallyZeroOn_neg I lam).mpr hnz,
    fun t ht ↦ ?_, fun t ht ↦ (hvw t ht).symm⟩
  rw [hrel t ht, ← hvw t ht, neg_smul, add_neg_cancel_right]

/-- Base curves of Bertrand Legendre mates differ at some point of every nontrivial convex
subinterval `J ⊆ I`. -/
theorem AreLegendreMatesWithOn.exists_ne_on_subinterval {I J : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam)
    (hJ : Convex ℝ J) (hJn : J.Nontrivial) (hJI : J ⊆ I) :
    ∃ t ∈ J, γBar t ≠ γ t := by
  obtain ⟨t, htJ, hlam_ne⟩ := h.isNotIdenticallyZeroOn.exists_ne_zero_of_subinterval hJ hJn hJI
  refine ⟨t, htJ, fun heq ↦ hlam_ne ?_⟩
  have hsmul : lam t • v t = 0 := by
    have hrel := h.curve_eq (hJI htJ)
    rw [heq] at hrel; simpa using hrel.symm
  have hv_ne : v t ≠ 0 := norm_ne_zero_iff.mp (by rw [h.2.2.2.2.1 t (hJI htJ)]; exact one_ne_zero)
  exact (smul_eq_zero.mp hsmul).resolve_right hv_ne

/-- Two Legendre curves `(γ, ν)` and `(γBar, νBar)` on `I` are `(v, wBar)`-mates if there exists a
smooth dense-support scalar function `lam` witnessing `AreLegendreMatesWithOn`. -/
@[expose] def AreLegendreMatesOn (I : Set ℝ) (γ ν γBar νBar v wBar : ℝ → ℝ²) : Prop :=
  ∃ lam, AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam
theorem areLegendreMatesOn_def (I : Set ℝ) (γ ν γBar νBar v wBar : ℝ → ℝ²) :
    AreLegendreMatesOn I γ ν γBar νBar v wBar =
      ∃ lam, AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam := rfl
@[simp, grind =] theorem areLegendreMatesOn_iff (I : Set ℝ) (γ ν γBar νBar v wBar : ℝ → ℝ²) :
    AreLegendreMatesOn I γ ν γBar νBar v wBar ↔
      ∃ lam, AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam := Iff.rfl

/-- Symmetry of `AreLegendreMatesOn`. -/
theorem AreLegendreMatesOn.symm {I : Set ℝ} {γ ν γBar νBar v wBar : ℝ → ℝ²}
    (h : AreLegendreMatesOn I γ ν γBar νBar v wBar) :
    AreLegendreMatesOn I γBar νBar γ ν wBar v :=
  let ⟨lam, hlam⟩ := h; ⟨fun t ↦ -lam t, hlam.symm⟩

/-- A pair `(γ, ν)` on `I` is a `(v, wBar)`-Bertrand Legendre curve if there exists a Legendre
curve `(γBar, νBar)` on `I` such that `(γ, ν)` and `(γBar, νBar)` are `(v, wBar)`-mates. -/
@[expose] def IsBertrandLegendreCurveOn (I : Set ℝ) (γ ν v wBar : ℝ → ℝ²) : Prop :=
  ∃ γBar νBar, AreLegendreMatesOn I γ ν γBar νBar v wBar
theorem isBertrandLegendreCurveOn_def (I : Set ℝ) (γ ν v wBar : ℝ → ℝ²) :
    IsBertrandLegendreCurveOn I γ ν v wBar =
      ∃ γBar νBar, AreLegendreMatesOn I γ ν γBar νBar v wBar := rfl
@[simp, grind =] theorem isBertrandLegendreCurveOn_iff (I : Set ℝ) (γ ν v wBar : ℝ → ℝ²) :
    IsBertrandLegendreCurveOn I γ ν v wBar ↔
      ∃ γBar νBar, AreLegendreMatesOn I γ ν γBar νBar v wBar := Iff.rfl

/-- Fixed-angle Bertrand Legendre mate relation on `I`, specializing `v` and `wBar` to the
Legendre moving-frame directions `planarRot (θ t) (ν t)` and `planarRot (τ t) (νBar t)`. -/
@[expose] def AreAngleLegendreMatesWithOn (I : Set ℝ) (γ ν γBar νBar : ℝ → ℝ²)
    (θ τ lam : ℝ → ℝ) : Prop :=
  AreLegendreMatesWithOn I γ ν γBar νBar (fun t ↦ planarRot (θ t) (ν t))
    (fun t ↦ planarRot (τ t) (νBar t)) lam
theorem areAngleLegendreMatesWithOn_def (I : Set ℝ) (γ ν γBar νBar : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) :
    AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam =
      AreLegendreMatesWithOn I γ ν γBar νBar (fun t ↦ planarRot (θ t) (ν t))
        (fun t ↦ planarRot (τ t) (νBar t)) lam := rfl
@[simp, grind =] theorem areAngleLegendreMatesWithOn_iff_areLegendreMatesWithOn (I : Set ℝ)
    (γ ν γBar νBar : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) :
    AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam ↔
      AreLegendreMatesWithOn I γ ν γBar νBar (fun t ↦ planarRot (θ t) (ν t))
        (fun t ↦ planarRot (τ t) (νBar t)) lam := Iff.rfl

/-- Symmetry of `AreAngleLegendreMatesWithOn` upon swapping `(γ, ν, θ)` with `(γBar, νBar, τ)` and
negating `lam`. -/
theorem AreAngleLegendreMatesWithOn.symm {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²}
    {θ τ lam : ℝ → ℝ} (h : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam) :
    AreAngleLegendreMatesWithOn I γBar νBar γ ν τ θ (fun t ↦ -lam t) :=
  AreLegendreMatesWithOn.symm h

/-- `(γ, ν)` admits a Legendre mate `(γBar, νBar)` on `I` for fixed moving-frame angle functions
`(θ, τ)` and scalar function `lam`. -/
@[expose] def IsAngleBertrandLegendreWithOn (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) : Prop :=
  ∃ γBar νBar, AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam
theorem isAngleBertrandLegendreWithOn_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) :
    IsAngleBertrandLegendreWithOn I γ ν θ τ lam =
      ∃ γBar νBar, AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam := rfl
@[simp, grind =] theorem isAngleBertrandLegendreWithOn_iff_exists_mate (I : Set ℝ) (γ ν : ℝ → ℝ²)
    (θ τ lam : ℝ → ℝ) :
    IsAngleBertrandLegendreWithOn I γ ν θ τ lam ↔
      ∃ γBar νBar, AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam := Iff.rfl

/-- `(γ, ν)` is a Bertrand Legendre curve on `I` with fixed moving-frame angle functions `(θ, τ)`
if there exist a Legendre mate `(γBar, νBar)` and a scalar function `lam` satisfying
`AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam`. -/
@[expose] def IsAngleBertrandLegendreCurveOn (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) : Prop :=
  ∃ γBar νBar lam, AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam
theorem isAngleBertrandLegendreCurveOn_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) :
    IsAngleBertrandLegendreCurveOn I γ ν θ τ =
      ∃ γBar νBar lam, AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam := rfl
@[simp, grind =] theorem isAngleBertrandLegendreCurveOn_iff_exists_mate (I : Set ℝ) (γ ν : ℝ → ℝ²)
    (θ τ : ℝ → ℝ) :
    IsAngleBertrandLegendreCurveOn I γ ν θ τ ↔
      ∃ γBar νBar lam, AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam := Iff.rfl

/-- Reindexing `IsAngleBertrandLegendreCurveOn` in terms of `IsAngleBertrandLegendreWithOn`. -/
theorem isAngleBertrandLegendreCurveOn_iff_exists_with (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) :
    IsAngleBertrandLegendreCurveOn I γ ν θ τ ↔
      ∃ lam, IsAngleBertrandLegendreWithOn I γ ν θ τ lam :=
  ⟨fun ⟨γBar, νBar, lam, h⟩ ↦ ⟨lam, γBar, νBar, h⟩,
    fun ⟨lam, γBar, νBar, h⟩ ↦ ⟨γBar, νBar, lam, h⟩⟩

/-! ### 2. Uniqueness of the mate normal and Bertrand Legendre existence characterizations -/

private lemma isLegendreCurveOn_congr {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²}
    (hγ : ∀ t ∈ I, γ₁ t = γ₂ t) (hν : ∀ t ∈ I, ν₁ t = ν₂ t) :
    IsLegendreCurveOn I γ₁ ν₁ ↔ IsLegendreCurveOn I γ₂ ν₂ := by
  have hγ' : ∀ t ∈ I, γ₂ t = γ₁ t := fun t ht ↦ (hγ t ht).symm
  have hν' : ∀ t ∈ I, ν₂ t = ν₁ t := fun t ht ↦ (hν t ht).symm
  refine ⟨fun h1 ↦ (isLegendreCurveOn_iff _ _ _).mpr
    ⟨h1.contDiffOn_curve.congr hγ', h1.contDiffOn_normal.congr hν',
      fun t ht ↦ hν t ht ▸ h1.norm_normal ht, fun t ht ↦ ?_⟩,
    fun h2 ↦ (isLegendreCurveOn_iff _ _ _).mpr
    ⟨h2.contDiffOn_curve.congr hγ, h2.contDiffOn_normal.congr hν,
      fun t ht ↦ hν' t ht ▸ h2.norm_normal ht, fun t ht ↦ ?_⟩⟩
  · rw [derivWithin_congr hγ' (hγ' t ht), ← hν t ht]
    exact h1.inner_derivWithin_normal ht
  · rw [derivWithin_congr hγ (hγ t ht), ← hν' t ht]
    exact h2.inner_derivWithin_normal ht

private lemma legendreL_congr {I : Set ℝ} {ν₁ ν₂ : ℝ → ℝ²}
    (hν : ∀ s ∈ I, ν₁ s = ν₂ s) {t : ℝ} (ht : t ∈ I) :
    legendreL I ν₁ t = legendreL I ν₂ t := by
  rw [legendreL_def, legendreL_def, derivWithin_congr hν (hν t ht),
    legendreMu_def, legendreMu_def, hν t ht]

private lemma legendreBeta_congr {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²}
    (hγ : ∀ s ∈ I, γ₁ s = γ₂ s) (hν : ∀ s ∈ I, ν₁ s = ν₂ s) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I γ₁ ν₁ t = legendreBeta I γ₂ ν₂ t := by
  rw [legendreBeta_def, legendreBeta_def, derivWithin_congr hγ (hγ t ht),
    legendreMu_def, legendreMu_def, hν t ht]

/-- **Pointwise uniqueness of the Bertrand–Legendre mate normal**: if rotating `ν t` by `θ t`
agrees with rotating `νBar t` by `τ t`, then `νBar t` must equal `bertrandMateNormal ν θ τ t`
(`= planarRot (θ t - τ t) (ν t)`). -/
theorem normal_eq_bertrandMateNormal_of_planarRot_eq {ν νBar : ℝ → ℝ²} {θ τ : ℝ → ℝ} {t : ℝ}
    (hvw : planarRot (θ t) (ν t) = planarRot (τ t) (νBar t)) :
    νBar t = bertrandMateNormal ν θ τ t :=
  (planarRot (τ t)).injective (hvw.symm.trans (planarRot_bertrandMateNormal ν θ τ t).symm)

/-- **Characterization of `AreAngleLegendreMatesWithOn`**: for a Legendre curve `(γ, ν)` and
smooth angle functions `θ, τ` on a nontrivial convex interval `I`, `(γBar, νBar)` is a `(θ, τ)`-mate
of `(γ, ν)` with `lam` if and only if `lam` is smooth with dense support on `I`, `γBar` agrees on
`I` with `bertrandMateCurve γ ν θ lam`, `νBar` agrees on `I` with `bertrandMateNormal ν θ τ`, and
`bertrandLegendreExpr I γ ν θ τ lam` vanishes on `I`. -/
theorem areAngleLegendreMatesWithOn_iff {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ t ∈ I, γBar t = bertrandMateCurve γ ν θ lam t) ∧
        (∀ t ∈ I, νBar t = bertrandMateNormal ν θ τ t) ∧
        ∀ t ∈ I, bertrandLegendreExpr I γ ν θ τ lam t = 0 := by
  refine ⟨fun hm ↦ ?_, fun ⟨hlam, hnz, hγBar, hνBar, hExpr⟩ ↦ ?_⟩
  · rcases hm with ⟨_, hBar, _, _, _, _, hlam, hnz, hrel, hvw⟩
    have hνBar : ∀ t ∈ I, νBar t = bertrandMateNormal ν θ τ t :=
      fun t ht ↦ normal_eq_bertrandMateNormal_of_planarRot_eq (hvw t ht)
    have hMateLeg : IsLegendreCurveOn I (bertrandMateCurve γ ν θ lam)
        (bertrandMateNormal ν θ τ) := (isLegendreCurveOn_congr hrel hνBar).mp hBar
    exact ⟨hlam, hnz, hrel, hνBar,
      (isLegendreCurveOn_bertrandMate hI hIn h hθ hτ hlam).mp hMateLeg⟩
  · have hMateLeg := (isLegendreCurveOn_bertrandMate hI hIn h hθ hτ hlam).mpr hExpr
    have hBar : IsLegendreCurveOn I γBar νBar :=
      (isLegendreCurveOn_congr hγBar hνBar).mpr hMateLeg
    refine ⟨h, hBar, contDiffOn_planarRot hθ h.contDiffOn_normal,
      contDiffOn_planarRot hτ hBar.contDiffOn_normal,
      fun t ht ↦ by rw [(planarRot _).norm_map, h.norm_normal ht],
      fun t ht ↦ by rw [(planarRot _).norm_map, hBar.norm_normal ht],
      hlam, hnz, hγBar, fun t ht ↦ ?_⟩
    dsimp only; rw [hνBar t ht, planarRot_bertrandMateNormal]

/-- **Fixed-angle Bertrand Legendre characterization with prescribed `lam`**: for a Legendre curve
`(γ, ν)` and smooth angle functions `θ, τ` on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreWithOn I γ ν θ τ lam` holds if and only if `lam` is smooth with dense
support on `I` and `bertrandLegendreExpr I γ ν θ τ lam` vanishes identically on `I`. -/
theorem isAngleBertrandLegendreWithOn_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    IsAngleBertrandLegendreWithOn I γ ν θ τ lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, bertrandLegendreExpr I γ ν θ τ lam t = 0 := by
  refine ⟨fun ⟨γBar, νBar, hm⟩ ↦ ?_, fun ⟨hlam, hnz, hExpr⟩ ↦ ?_⟩
  · obtain ⟨hlam, hnz, _, _, hExpr⟩ := (areAngleLegendreMatesWithOn_iff hI hIn h hθ hτ).mp hm
    exact ⟨hlam, hnz, hExpr⟩
  · exact ⟨bertrandMateCurve γ ν θ lam, bertrandMateNormal ν θ τ,
      (areAngleLegendreMatesWithOn_iff hI hIn h hθ hτ).mpr
        ⟨hlam, hnz, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hExpr⟩⟩

/-- **Fixed-angle Bertrand Legendre curve characterization**: for a Legendre curve `(γ, ν)` and
smooth angle functions `θ, τ` on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreCurveOn I γ ν θ τ` holds if and only if there exists a smooth
dense-support function `lam` on `I` such that `bertrandLegendreExpr I γ ν θ τ lam t = 0` for all
`t ∈ I`. -/
theorem isAngleBertrandLegendreCurveOn_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    IsAngleBertrandLegendreCurveOn I γ ν θ τ ↔
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, bertrandLegendreExpr I γ ν θ τ lam t = 0 := by
  rw [isAngleBertrandLegendreCurveOn_iff_exists_with]
  exact exists_congr fun lam ↦ isAngleBertrandLegendreWithOn_iff hI hIn h hθ hτ

/-- **Existential-angle Bertrand Legendre curve characterization**: for smooth unit vector fields
`v, wBar` and a Legendre curve `(γ, ν)` on a nontrivial convex interval `I`,
`IsBertrandLegendreCurveOn I γ ν v wBar` holds if and only if `v` and `wBar` agree on `I` and
there exist smooth functions `lam, θ, τ` on `I` with `IsNotIdenticallyZeroOn I lam` such that `θ`
lifts `v` along `ν` and `bertrandLegendreExpr I γ ν θ τ lam` vanishes on `I`. -/
theorem isBertrandLegendreCurveOn_iff_exists_angles {I : Set ℝ} {γ ν v wBar : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hv : ContDiffOn ℝ ∞ v I) (hwBar : ContDiffOn ℝ ∞ wBar I)
    (hv1 : ∀ t ∈ I, ‖v t‖ = 1) (hwBar1 : ∀ t ∈ I, ‖wBar t‖ = 1) :
    IsBertrandLegendreCurveOn I γ ν v wBar ↔
      (∀ t ∈ I, v t = wBar t) ∧
        ∃ lam θ τ : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
          ContDiffOn ℝ ∞ θ I ∧ ContDiffOn ℝ ∞ τ I ∧
          (∀ t ∈ I, v t = planarRot (θ t) (ν t)) ∧
          ∀ t ∈ I, bertrandLegendreExpr I γ ν θ τ lam t = 0 := by
  refine ⟨fun ⟨γBar, νBar, lam, hm⟩ ↦ ?_,
    fun ⟨hvw, lam, θ, τ, hlam, hnz, hθ, hτ, hvθ, hExpr⟩ ↦ ?_⟩
  · rcases hm with ⟨_, hBar, _, _, _, _, hlam, hnz, hrel, hvw⟩
    obtain ⟨θ, hθ, hvθ⟩ := exists_contDiffOn_planarRot_eq hI hIn h.contDiffOn_normal hv
      (fun t ht ↦ h.norm_normal ht) hv1
    obtain ⟨τ, hτ, hwτ⟩ := exists_contDiffOn_planarRot_eq hI hIn hBar.contDiffOn_normal hwBar
      (fun t ht ↦ hBar.norm_normal ht) hwBar1
    have hangle : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam :=
      ⟨h, hBar, contDiffOn_planarRot hθ h.contDiffOn_normal,
        contDiffOn_planarRot hτ hBar.contDiffOn_normal,
        fun t ht ↦ by rw [(planarRot _).norm_map, h.norm_normal ht],
        fun t ht ↦ by rw [(planarRot _).norm_map, hBar.norm_normal ht], hlam, hnz,
        fun t ht ↦ by dsimp only; rw [← hvθ t ht]; exact hrel t ht,
        fun t ht ↦ by dsimp only; rw [← hvθ t ht, ← hwτ t ht, hvw t ht]⟩
    obtain ⟨_, _, _, _, hExpr⟩ := (areAngleLegendreMatesWithOn_iff hI hIn h hθ hτ).mp hangle
    exact ⟨hvw, lam, θ, τ, hlam, hnz, hθ, hτ, hvθ, hExpr⟩
  · have hMateLeg := (isLegendreCurveOn_bertrandMate hI hIn h hθ hτ hlam).mpr hExpr
    refine ⟨bertrandMateCurve γ ν θ lam, bertrandMateNormal ν θ τ, lam,
      h, hMateLeg, hv, hwBar, hv1, hwBar1, hlam, hnz,
      fun t ht ↦ by rw [bertrandMateCurve_apply, ← hvθ t ht], hvw⟩

/-- Variant of `isBertrandLegendreCurveOn_iff_exists_angles` quantifying over `wBar`: for a smooth
unit vector field `v` and Legendre curve `(γ, ν)` on a nontrivial convex interval `I`,
`∃ wBar, IsBertrandLegendreCurveOn I γ ν v wBar` holds if and only if there exist smooth functions
`lam, θ, τ` on `I` with `IsNotIdenticallyZeroOn I lam` lifting `v` along `ν` and satisfying
`bertrandLegendreExpr I γ ν θ τ lam = 0` on `I`. -/
theorem exists_isBertrandLegendreCurveOn_iff_exists_angles {I : Set ℝ} {γ ν v : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hv : ContDiffOn ℝ ∞ v I) (hv1 : ∀ t ∈ I, ‖v t‖ = 1) :
    (∃ wBar, IsBertrandLegendreCurveOn I γ ν v wBar) ↔
      ∃ lam θ τ : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ContDiffOn ℝ ∞ θ I ∧ ContDiffOn ℝ ∞ τ I ∧
        (∀ t ∈ I, v t = planarRot (θ t) (ν t)) ∧
        ∀ t ∈ I, bertrandLegendreExpr I γ ν θ τ lam t = 0 := by
  refine ⟨fun ⟨wBar, hm⟩ ↦ ?_, fun hex ↦ ⟨v, ?_⟩⟩
  · rcases hm with ⟨γBar, νBar, lam, _, hBar, _, hwBar, _, hwBar1, hlam, hnz, hrel, hvw⟩
    exact ((isBertrandLegendreCurveOn_iff_exists_angles hI hIn h hv hwBar hv1 hwBar1).mp
      ⟨γBar, νBar, lam, h, hBar, hv, hwBar, hv1, hwBar1, hlam, hnz, hrel, hvw⟩).2
  · exact (isBertrandLegendreCurveOn_iff_exists_angles hI hIn h hv hv hv1 hv1).mpr
      ⟨fun _ _ ↦ rfl, hex⟩

/-- **Direction-mismatch counterexample**: on `univ`, `(unitCircle, unitCircle)` is a Legendre
curve, `v = unitCircle` and `wBar = -unitCircle` are smooth unit vector fields, and the smooth
functions `lam = -1`, `θ = 0`, `τ = π / 2` satisfy `IsNotIdenticallyZeroOn univ lam`,
`v t = planarRot (θ t) (unitCircle t)`, and `bertrandLegendreExpr = 0` everywhere on `univ`, yet
`(unitCircle, unitCircle)` is **not** a `(unitCircle, -unitCircle)`-Bertrand Legendre curve on
`univ` because `v` and `wBar` do not agree. -/
theorem bertrandLegendre_direction_mismatch_counterexample :
    IsLegendreCurveOn univ unitCircle unitCircle ∧
      ContDiffOn ℝ ∞ unitCircle univ ∧ ContDiffOn ℝ ∞ (-unitCircle) univ ∧
      (∀ t ∈ (univ : Set ℝ), ‖unitCircle t‖ = 1) ∧
      (∀ t ∈ (univ : Set ℝ), ‖(-unitCircle) t‖ = 1) ∧
      ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (-1 : ℝ)) univ ∧
      IsNotIdenticallyZeroOn univ (fun _ : ℝ ↦ (-1 : ℝ)) ∧
      (∀ t ∈ (univ : Set ℝ), unitCircle t = planarRot 0 (unitCircle t)) ∧
      (∀ t ∈ (univ : Set ℝ),
        bertrandLegendreExpr univ unitCircle unitCircle (fun _ ↦ 0)
          (fun _ ↦ Real.pi / 2) (fun _ ↦ -1) t = 0) ∧
      ¬ IsBertrandLegendreCurveOn univ unitCircle unitCircle unitCircle (-unitCircle) := by
  obtain ⟨hleg, hL, hβ, _⟩ := isLegendreCurveOn_unitCircle
  refine ⟨hleg, hleg.contDiffOn_normal, hleg.contDiffOn_normal.neg,
    fun t _ ↦ norm_unitCircle t, fun t _ ↦ by simp [norm_unitCircle t],
    contDiffOn_const, (isNotIdenticallyZeroOn_const univ_nonempty (-1)).mpr (by norm_num),
    fun t _ ↦ (planarRot_zero_apply (unitCircle t)).symm, fun t _ ↦ ?_, fun ⟨_, _, _, hm⟩ ↦ ?_⟩
  · rw [bertrandLegendreExpr_zero_pi_div_two unitCircle unitCircle (fun _ ↦ -1)
      uniqueDiffWithinAt_univ, hβ t, hL t]; ring
  · have h0 := congrArg (fun u : ℝ² ↦ u 0) (hm.vec_eq (mem_univ (0 : ℝ)))
    simp only [Pi.neg_apply, PiLp.neg_apply, unitCircle_apply_zero, Real.cos_zero] at h0; linarith

/-! ### 3. Legendre curvature of arbitrary Bertrand Legendre mates -/

/-- **Legendre curvature of a fixed-angle Bertrand Legendre mate**: for any Legendre curve
`(γBar, νBar)` satisfying `AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam` on a nontrivial
convex interval `I` with smooth `θ, τ`, the normal `νBar` agrees on `I` with
`bertrandMateNormal ν θ τ`, and `(legendreL I νBar, legendreBeta I γBar νBar)` is given by
$\overline{\ell} = \dot{\theta} - \dot{\tau} + \ell$ and
$\overline{\beta} = (\beta\cos\theta + \lambda(\dot{\theta} + \ell))\cos\tau +
(\beta\sin\theta + \dot{\lambda})\sin\tau$. -/
theorem curvature_of_areAngleLegendreMatesWithOn {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²}
    {θ τ lam : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    (∀ t ∈ I, νBar t = bertrandMateNormal ν θ τ t) ∧
      (∀ t ∈ I, legendreL I νBar t = derivWithin θ I t - derivWithin τ I t + legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I γBar νBar t =
        (legendreBeta I γ ν t * Real.cos (θ t) +
          lam t * (derivWithin θ I t + legendreL I ν t)) * Real.cos (τ t) +
          (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.sin (τ t) := by
  have h := hm.isLegendreCurveOn_left
  obtain ⟨hlam, _, hγBar, hνBar, _⟩ := (areAngleLegendreMatesWithOn_iff hI hIn h hθ hτ).mp hm
  refine ⟨hνBar, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [legendreL_congr hνBar ht, legendreL_bertrandMateNormal hI hIn h hθ hτ ht]
  · rw [legendreBeta_congr hγBar hνBar ht, legendreBeta_bertrandMate hI hIn h hθ hlam ht]

/-- **Legendre curvature of an arbitrary `(v, wBar)`-Bertrand Legendre mate**: when `(γ, ν)` and
`(γBar, νBar)` are `(v, wBar)`-mates with `lam` on a nontrivial convex interval `I` and `θ, τ` are
smooth angle lifts of `v` and `wBar` along `ν` and `νBar`, `νBar` equals
`bertrandMateNormal ν θ τ` on `I` and `(legendreL I νBar, legendreBeta I γBar νBar)` satisfies the
Bertrand–Legendre curvature formulas. -/
theorem curvature_of_areLegendreMatesWithOn {I : Set ℝ} {γ ν γBar νBar v wBar : ℝ → ℝ²}
    {θ τ lam : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hv : ∀ t ∈ I, v t = planarRot (θ t) (ν t))
    (hwBar : ∀ t ∈ I, wBar t = planarRot (τ t) (νBar t)) :
    (∀ t ∈ I, νBar t = bertrandMateNormal ν θ τ t) ∧
      (∀ t ∈ I, legendreL I νBar t = derivWithin θ I t - derivWithin τ I t + legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I γBar νBar t =
        (legendreBeta I γ ν t * Real.cos (θ t) +
          lam t * (derivWithin θ I t + legendreL I ν t)) * Real.cos (τ t) +
          (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.sin (τ t) := by
  have hangle : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam :=
    ⟨hm.1, hm.2.1, contDiffOn_planarRot hθ hm.1.contDiffOn_normal,
      contDiffOn_planarRot hτ hm.2.1.contDiffOn_normal,
      fun t ht ↦ by rw [(planarRot _).norm_map, hm.1.norm_normal ht],
      fun t ht ↦ by rw [(planarRot _).norm_map, hm.2.1.norm_normal ht],
      hm.contDiffOn_lam, hm.isNotIdenticallyZeroOn,
      fun t ht ↦ by dsimp only; rw [← hv t ht]; exact hm.curve_eq ht,
      fun t ht ↦ by dsimp only; rw [← hv t ht, ← hwBar t ht]; exact hm.vec_eq ht⟩
  exact curvature_of_areAngleLegendreMatesWithOn hI hIn hangle hθ hτ

/-- First Legendre curvature component $\overline{\ell}(t) = \dot{\theta}(t) - \dot{\tau}(t) +
\ell(t)$ of a $(\theta, \tau)$-Bertrand Legendre mate on `I`. -/
noncomputable def bertrandMateL (I : Set ℝ) (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin θ I t - derivWithin τ I t + legendreL I ν t

/-- Definitional equality for `bertrandMateL`. -/
theorem bertrandMateL_def (I : Set ℝ) (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) :
    bertrandMateL I ν θ τ = fun t ↦ derivWithin θ I t - derivWithin τ I t + legendreL I ν t := by
  rfl

@[simp] theorem bertrandMateL_apply (I : Set ℝ) (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) (t : ℝ) :
    bertrandMateL I ν θ τ t = derivWithin θ I t - derivWithin τ I t + legendreL I ν t := by
  rfl

/-- Second Legendre curvature component
$\overline{\beta}(t) = (\beta(t)\cos\theta(t) + \lambda(t)(\dot{\theta}(t) + \ell(t)))\cos\tau(t)
+ (\beta(t)\sin\theta(t) + \dot{\lambda}(t))\sin\tau(t)$ of a $(\theta, \tau)$-Bertrand Legendre
mate with `lam` on `I`. -/
noncomputable def bertrandMateBeta (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  (legendreBeta I γ ν t * Real.cos (θ t) + lam t * (derivWithin θ I t + legendreL I ν t)) *
      Real.cos (τ t) +
    (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.sin (τ t)

/-- Definitional equality for `bertrandMateBeta`. -/
theorem bertrandMateBeta_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) :
    bertrandMateBeta I γ ν θ τ lam = fun t ↦
      (legendreBeta I γ ν t * Real.cos (θ t) + lam t * (derivWithin θ I t + legendreL I ν t)) *
          Real.cos (τ t) +
        (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.sin (τ t) := by
  rfl

@[simp] theorem bertrandMateBeta_apply (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (t : ℝ) :
    bertrandMateBeta I γ ν θ τ lam t =
      (legendreBeta I γ ν t * Real.cos (θ t) + lam t * (derivWithin θ I t + legendreL I ν t)) *
          Real.cos (τ t) +
        (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.sin (τ t) := by
  rfl

private lemma derivWithin_congr_of_eqOn_interior {I : Set ℝ} {f g : ℝ → ℝ} {t₀ : ℝ}
    (heq : ∀ t ∈ I, f t = g t) (ht₀ : t₀ ∈ interior I) :
    f t₀ = g t₀ ∧ derivWithin f I t₀ = derivWithin g I t₀ ∧
      derivWithin (derivWithin f I) I t₀ = derivWithin (derivWithin g I) I t₀ := by
  have hfg : f =ᶠ[𝓝 t₀] g :=
    eventually_of_mem (mem_interior_iff_mem_nhds.mp ht₀) fun t ht ↦ heq t ht
  have hd1 : derivWithin f I =ᶠ[𝓝 t₀] derivWithin g I := by
    filter_upwards [isOpen_interior.mem_nhds ht₀, hfg.deriv] with t ht hdt
    have hnhds := mem_interior_iff_mem_nhds.mp ht
    rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, hdt]
  have hnhds0 := mem_interior_iff_mem_nhds.mp ht₀
  exact ⟨heq t₀ (interior_subset ht₀), hd1.eq_of_nhds,
    by rw [derivWithin_of_mem_nhds hnhds0, derivWithin_of_mem_nhds hnhds0, hd1.deriv_eq]⟩

/-- **$3/2$-cusp (`(2, 3)`-cusp) criterion for a Bertrand Legendre mate**: at an interior point
`t₀ ∈ interior I` of a nontrivial convex interval `I`, the mate curve `γBar` has a `(2, 3)`-cusp
at `t₀` if and only if $\overline{\beta}(t_0) = 0$, $\dot{\overline{\beta}}(t_0) \ne 0$, and
$\overline{\ell}(t_0) \ne 0$. -/
theorem isThreeTwoCusp_of_areAngleLegendreMatesWithOn_iff {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 2 3 γBar t₀ ↔
      bertrandMateBeta I γ ν θ τ lam t₀ = 0 ∧
        derivWithin (bertrandMateBeta I γ ν θ τ lam) I t₀ ≠ 0 ∧
        bertrandMateL I ν θ τ t₀ ≠ 0 := by
  obtain ⟨_, hL, hβ⟩ := curvature_of_areAngleLegendreMatesWithOn hI hIn hm hθ hτ
  obtain ⟨hL0, _, _⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hL t ht).trans (bertrandMateL_apply I ν θ τ t).symm) ht₀
  obtain ⟨hβ0, hβ1, _⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hβ t ht).trans (bertrandMateBeta_apply I γ ν θ τ lam t).symm) ht₀
  rw [isThreeTwoCusp_iff hm.2.1 ht₀, hβ0, hβ1, hL0]

/-- **$5/2$-cusp (`(2, 5)`-cusp) criterion for a Bertrand Legendre mate**: at an interior point
`t₀ ∈ interior I` of a nontrivial convex interval `I`, `γBar` has a `(2, 5)`-cusp at `t₀` if and
only if $\overline{\beta}(t_0) = 0$, $\overline{\ell}(t_0) = 0$,
$\dot{\overline{\beta}}(t_0) \ne 0$, and
$\ddot{\overline{\ell}}(t_0)\,\dot{\overline{\beta}}(t_0) -
\dot{\overline{\ell}}(t_0)\,\ddot{\overline{\beta}}(t_0) \ne 0$. -/
theorem isFiveTwoCusp_of_areAngleLegendreMatesWithOn_iff {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 2 5 γBar t₀ ↔
      bertrandMateBeta I γ ν θ τ lam t₀ = 0 ∧ bertrandMateL I ν θ τ t₀ = 0 ∧
        derivWithin (bertrandMateBeta I γ ν θ τ lam) I t₀ ≠ 0 ∧
        derivWithin (derivWithin (bertrandMateL I ν θ τ) I) I t₀ *
            derivWithin (bertrandMateBeta I γ ν θ τ lam) I t₀ -
          derivWithin (bertrandMateL I ν θ τ) I t₀ *
            derivWithin (derivWithin (bertrandMateBeta I γ ν θ τ lam) I) I t₀ ≠ 0 := by
  obtain ⟨_, hL, hβ⟩ := curvature_of_areAngleLegendreMatesWithOn hI hIn hm hθ hτ
  obtain ⟨hL0, hL1, hL2⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hL t ht).trans (bertrandMateL_apply I ν θ τ t).symm) ht₀
  obtain ⟨hβ0, hβ1, hβ2⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hβ t ht).trans (bertrandMateBeta_apply I γ ν θ τ lam t).symm) ht₀
  rw [isFiveTwoCusp_iff hm.2.1 ht₀, hβ0, hβ1, hβ2, hL0, hL1, hL2]

/-- **$4/3$-cusp (`(3, 4)`-cusp) criterion for a Bertrand Legendre mate**: at an interior point
`t₀ ∈ interior I` of a nontrivial convex interval `I`, `γBar` has a `(3, 4)`-cusp at `t₀` if and
only if $\overline{\beta}(t_0) = 0$, $\dot{\overline{\beta}}(t_0) = 0$,
$\ddot{\overline{\beta}}(t_0) \ne 0$, and $\overline{\ell}(t_0) \ne 0$. -/
theorem isFourThreeCusp_of_areAngleLegendreMatesWithOn_iff {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 3 4 γBar t₀ ↔
      bertrandMateBeta I γ ν θ τ lam t₀ = 0 ∧
        derivWithin (bertrandMateBeta I γ ν θ τ lam) I t₀ = 0 ∧
        derivWithin (derivWithin (bertrandMateBeta I γ ν θ τ lam) I) I t₀ ≠ 0 ∧
        bertrandMateL I ν θ τ t₀ ≠ 0 := by
  obtain ⟨_, hL, hβ⟩ := curvature_of_areAngleLegendreMatesWithOn hI hIn hm hθ hτ
  obtain ⟨hL0, _, _⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hL t ht).trans (bertrandMateL_apply I ν θ τ t).symm) ht₀
  obtain ⟨hβ0, hβ1, hβ2⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hβ t ht).trans (bertrandMateBeta_apply I γ ν θ τ lam t).symm) ht₀
  rw [isFourThreeCusp_iff hm.2.1 ht₀, hβ0, hβ1, hβ2, hL0]

/-- **$5/3$-cusp (`(3, 5)`-cusp) criterion for a Bertrand Legendre mate**: at an interior point
`t₀ ∈ interior I` of a nontrivial convex interval `I`, `γBar` has a `(3, 5)`-cusp at `t₀` if and
only if $\overline{\beta}(t_0) = 0$, $\dot{\overline{\beta}}(t_0) = 0$,
$\overline{\ell}(t_0) = 0$, $\ddot{\overline{\beta}}(t_0) \ne 0$, and
$\dot{\overline{\ell}}(t_0) \ne 0$. -/
theorem isFiveThreeCusp_of_areAngleLegendreMatesWithOn_iff {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 3 5 γBar t₀ ↔
      bertrandMateBeta I γ ν θ τ lam t₀ = 0 ∧
        derivWithin (bertrandMateBeta I γ ν θ τ lam) I t₀ = 0 ∧
        bertrandMateL I ν θ τ t₀ = 0 ∧
        derivWithin (derivWithin (bertrandMateBeta I γ ν θ τ lam) I) I t₀ ≠ 0 ∧
        derivWithin (bertrandMateL I ν θ τ) I t₀ ≠ 0 := by
  obtain ⟨_, hL, hβ⟩ := curvature_of_areAngleLegendreMatesWithOn hI hIn hm hθ hτ
  obtain ⟨hL0, hL1, _⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hL t ht).trans (bertrandMateL_apply I ν θ τ t).symm) ht₀
  obtain ⟨hβ0, hβ1, hβ2⟩ := derivWithin_congr_of_eqOn_interior
    (fun t ht ↦ (hβ t ht).trans (bertrandMateBeta_apply I γ ν θ τ lam t).symm) ht₀
  rw [isFiveThreeCusp_iff hm.2.1 ht₀, hβ0, hβ1, hβ2, hL0, hL1]

/-! ### 4. Duality between Bertrand Legendre curves and Bertrand regular curves -/

/-- **Descent from Bertrand Legendre mates to Bertrand regular mates**: if `(γ, ν)` and
`(γBar, νBar)` are `(v, wBar)`-Legendre mates with `lam` on `I` whose base curves `γ` and `γBar`
are regular plane curves on `I`, and `v`, `wBar` have frame angles `θ`, `τ` along `ν`, `νBar`,
then `γ` and `γBar` are `(v, wBar)`-Bertrand regular mates with `lam`, both `legendreBeta I γ ν`
and `legendreBeta I γBar νBar` are nowhere zero on `I`, and
$v = \mathrm{sign}(\beta)\,\mathrm{planarRot}(\theta - \pi/2)\,\mathbf{t}$ and
$\overline{w} = \mathrm{sign}(\overline{\beta})\,\mathrm{planarRot}(\tau - \pi/2)\,
\overline{\mathbf{t}}$ on `I`. -/
theorem areBertrandRegularMatesWithOn_of_areLegendreMatesWithOn {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hm : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam)
    (hγ : IsRegularPlaneCurveOn I γ) (hγBar : IsRegularPlaneCurveOn I γBar)
    (hv : ∀ t ∈ I, v t = planarRot (θ t) (ν t))
    (hwBar : ∀ t ∈ I, wBar t = planarRot (τ t) (νBar t)) :
    AreBertrandRegularMatesWithOn I γ γBar v wBar lam ∧
      (∀ t ∈ I, legendreBeta I γ ν t ≠ 0 ∧ legendreBeta I γBar νBar t ≠ 0) ∧
      (∀ t ∈ I, v t = Real.sign (legendreBeta I γ ν t) •
        planarRot (θ t - Real.pi / 2) (regularTangent I γ t)) ∧
      ∀ t ∈ I, wBar t = Real.sign (legendreBeta I γBar νBar t) •
        planarRot (τ t - Real.pi / 2) (regularTangent I γBar t) := by
  rcases hm with ⟨hleg, hlegBar, hv_s, hw_s, hv1, hw1, hlam, hnz, hrel, hvw⟩
  refine ⟨⟨hγ, hγBar, hv_s, hw_s, hv1, hw1, hlam, hnz, hrel, hvw⟩,
    fun t ht ↦ ⟨hleg.legendreBeta_ne_zero_of_isRegularPlaneCurveOn hγ ht,
      hlegBar.legendreBeta_ne_zero_of_isRegularPlaneCurveOn hγBar ht⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmu := hleg.legendreMu_eq_sign_legendreBeta_smul_regularTangent hγ ht
    have hnu := hleg.normal_eq_neg_sign_legendreBeta_smul_regularNormal hγ ht
    rw [hv t ht, planarRot_apply, ← legendreMu_def, hnu, hmu, planarRot_apply, ← regularNormal_def,
      Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hmu := hlegBar.legendreMu_eq_sign_legendreBeta_smul_regularTangent hγBar ht
    have hnu := hlegBar.normal_eq_neg_sign_legendreBeta_smul_regularNormal hγBar ht
    rw [hwBar t ht, planarRot_apply, ← legendreMu_def, hnu, hmu, planarRot_apply,
      ← regularNormal_def, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Lift from Bertrand regular mates to Bertrand Legendre mates**: if `γ` and `γBar` are
`(v, wBar)`-Bertrand regular mates with `lam` on a nontrivial convex interval `I`, and `v`, `wBar`
have Frenet angles `θ`, `τ` relative to `regularTangent I γ` and `regularTangent I γBar`, then
`(γ, regularNormal I γ)` and `(γBar, regularNormal I γBar)` are `(v, wBar)`-Legendre mates with
`lam`, with frame representations
$v(t) = \mathrm{planarRot}(\theta(t) - \pi/2)\,\mathbf{n}(t) =
\cos(\theta(t) - \pi/2)\,\mathbf{n}(t) + \sin(\theta(t) - \pi/2)\,J(\mathbf{n}(t))$ and
$\overline{w}(t) = \mathrm{planarRot}(\tau(t) - \pi/2)\,\overline{\mathbf{n}}(t)$ (with a `+` sign
on the $J(\mathbf{n})$ term). -/
theorem areLegendreMatesWithOn_regularNormal_of_areBertrandRegularMatesWithOn {I : Set ℝ}
    {γ γBar v wBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreBertrandRegularMatesWithOn I γ γBar v wBar lam)
    (hv : ∀ t ∈ I, v t = planarRot (θ t) (regularTangent I γ t))
    (hwBar : ∀ t ∈ I, wBar t = planarRot (τ t) (regularTangent I γBar t)) :
    AreLegendreMatesWithOn I γ (regularNormal I γ) γBar (regularNormal I γBar) v wBar lam ∧
      (∀ t ∈ I, v t = planarRot (θ t - Real.pi / 2) (regularNormal I γ t)) ∧
      ∀ t ∈ I, wBar t = planarRot (τ t - Real.pi / 2) (regularNormal I γBar t) := by
  rcases hm with ⟨hγ, hγBar, hv_s, hw_s, hv1, hw1, hlam, hnz, hrel, hvw⟩
  refine ⟨⟨hγ.isLegendreCurveOn_regularNormal hI hIn,
    hγBar.isLegendreCurveOn_regularNormal hI hIn,
    hv_s, hw_s, hv1, hw1, hlam, hnz, hrel, hvw⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hv t ht, regularNormal_def, ← planarRot_pi_div_two_apply (regularTangent I γ t),
      planarRot_planarRot]
    exact congrArg (fun φ ↦ planarRot φ (regularTangent I γ t)) (by ring)
  · rw [hwBar t ht, regularNormal_def, ← planarRot_pi_div_two_apply (regularTangent I γBar t),
      planarRot_planarRot]
    exact congrArg (fun φ ↦ planarRot φ (regularTangent I γBar t)) (by ring)

/-- **Counterexample to the literal `-` sign in the regular-to-Legendre normal expansion**: on
`univ`, the horizontal lines `γ t = (t, 0)` and `γBar t = (t + 1, 0)` are `(v, wBar)`-Bertrand
regular mates with `v t = wBar t = (1, 0)`, `θ = 0`, `τ = 0`, and `lam = 1`, yet at every `t : ℝ`
the literal `-` formula $\cos(0 - \pi/2)\,\mathbf{n}(t) - \sin(0 - \pi/2)\,J(\mathbf{n}(t))$
evaluates to `(-1, 0) ≠ v t`. -/
theorem relations_bl_br_two_sign_counterexample :
    let e₀ : ℝ² := WithLp.toLp 2 ![1, 0]
    let γ : ℝ → ℝ² := fun t ↦ WithLp.toLp 2 ![t, 0]
    let γBar : ℝ → ℝ² := fun t ↦ WithLp.toLp 2 ![t + 1, 0]
    AreBertrandRegularMatesWithOn univ γ γBar (fun _ ↦ e₀) (fun _ ↦ e₀) (fun _ ↦ 1) ∧
      (∀ t ∈ (univ : Set ℝ), e₀ = planarRot 0 (regularTangent univ γ t)) ∧
      (∀ t ∈ (univ : Set ℝ), e₀ = planarRot 0 (regularTangent univ γBar t)) ∧
      ∀ t : ℝ, Real.cos ((0 : ℝ) - Real.pi / 2) • regularNormal univ γ t -
        Real.sin ((0 : ℝ) - Real.pi / 2) • rot90 (regularNormal univ γ t) ≠ e₀ := by
  let e₀ : ℝ² := WithLp.toLp 2 ![1, 0]
  let γ : ℝ → ℝ² := fun t ↦ WithLp.toLp 2 ![t, 0]
  let γBar : ℝ → ℝ² := fun t ↦ WithLp.toLp 2 ![t + 1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  have hγ_eq : γ = fun t : ℝ ↦ t • e₀ := by ext t i; fin_cases i <;> simp [γ, e₀]
  have hγBar_eq : γBar = fun t : ℝ ↦ (t + 1) • e₀ := by ext t i; fin_cases i <;> simp [γBar, e₀]
  have hγ_d : ∀ t : ℝ, derivWithin γ univ t = e₀ := fun t ↦ by
    rw [derivWithin_univ, hγ_eq]; simpa using ((hasDerivAt_id t).smul_const e₀).deriv
  have hγBar_d : ∀ t : ℝ, derivWithin γBar univ t = e₀ := fun t ↦ by
    rw [derivWithin_univ, hγBar_eq]
    simpa using (((hasDerivAt_id t).add_const (1 : ℝ)).smul_const e₀).deriv
  have hγ_reg : IsRegularPlaneCurveOn univ γ := (isRegularPlaneCurveOn_iff _ _).mpr
    ⟨hγ_eq ▸ contDiffOn_id.smul contDiffOn_const,
      fun t _ ↦ norm_ne_zero_iff.mp (by rw [hγ_d t, he₀_norm]; exact one_ne_zero)⟩
  have hγBar_reg : IsRegularPlaneCurveOn univ γBar := (isRegularPlaneCurveOn_iff _ _).mpr
    ⟨hγBar_eq ▸ (contDiffOn_id.add contDiffOn_const).smul contDiffOn_const,
      fun t _ ↦ norm_ne_zero_iff.mp (by rw [hγBar_d t, he₀_norm]; exact one_ne_zero)⟩
  have htan_γ : ∀ t : ℝ, regularTangent univ γ t = e₀ := fun t ↦ by
    rw [regularTangent_of_unitSpeed (by rw [hγ_d t, he₀_norm]), hγ_d t]
  have htan_γBar : ∀ t : ℝ, regularTangent univ γBar t = e₀ := fun t ↦ by
    rw [regularTangent_of_unitSpeed (by rw [hγBar_d t, he₀_norm]), hγBar_d t]
  refine ⟨⟨hγ_reg, hγBar_reg, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ he₀_norm, fun _ _ ↦ he₀_norm, contDiffOn_const,
    (isNotIdenticallyZeroOn_const univ_nonempty 1).mpr one_ne_zero,
    fun t _ ↦ by ext i; fin_cases i <;> simp, fun _ _ ↦ rfl⟩,
    fun t _ ↦ by rw [htan_γ t, planarRot_zero_apply],
    fun t _ ↦ by rw [htan_γBar t, planarRot_zero_apply], fun t hEq ↦ ?_⟩
  have h0 := congrArg (fun u : ℝ² ↦ u 0) hEq
  rw [rot90_regularNormal, regularNormal_def, htan_γ t] at h0
  simp only [zero_sub, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two,
    zero_smul, PiLp.neg_apply] at h0
  norm_num [e₀] at h0

/-! ### 5. Six special cases of Bertrand Legendre curves and global cusp-frontal mates -/

private lemma exists_eq_const_of_derivWithin_eq_zero_on {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hf : DifferentiableOn ℝ f I)
    (hd : ∀ t ∈ I, derivWithin f I t = 0) :
    ∃ c : ℝ, ∀ t ∈ I, f t = c := by
  obtain ⟨t₀, ht₀⟩ := hIn.nonempty
  refine ⟨f t₀, fun t ht ↦ hI.is_const_of_fderivWithin_eq_zero hf (fun u hu ↦ ?_) ht ht₀⟩
  ext1; simp [fderivWithin_derivWithin, hd u hu]

/-- **Special case (1) ($(\nu, \overline{\nu})$-Bertrand Legendre curves / parallel curves)** with
prescribed `lam`: on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreWithOn I γ ν 0 0 lam` holds if and only if `lam` is equal on `I` to a
nonzero constant `c ≠ 0`. -/
theorem isAngleBertrandLegendreWithOn_zero_zero_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν 0 0 lam ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ I, lam t = c := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  rw [isAngleBertrandLegendreWithOn_iff hI hIn h h0s h0s]
  have h0eq : (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  refine ⟨fun ⟨hlam, hnz, hExpr⟩ ↦ ?_, fun ⟨c, hc_ne, hc_eq⟩ ↦ ?_⟩
  · obtain ⟨c, hc_eq⟩ := exists_eq_const_of_derivWithin_eq_zero_on hI hIn
      (hlam.differentiableOn (by simp)) fun t ht ↦ by
        simpa only [h0eq, bertrandLegendreExpr_zero_zero γ ν lam (hIu t ht)] using hExpr t ht
    have hc_ne : c ≠ 0 := (isNotIdenticallyZeroOn_const hIn.nonempty c).mp
      ((isNotIdenticallyZeroOn_congr hc_eq).mp hnz)
    exact ⟨c, hc_ne, hc_eq⟩
  · refine ⟨contDiffOn_const.congr hc_eq,
      (isNotIdenticallyZeroOn_congr hc_eq).mpr
        ((isNotIdenticallyZeroOn_const hIn.nonempty c).mpr hc_ne), fun t ht ↦ ?_⟩
    rw [h0eq, bertrandLegendreExpr_zero_zero γ ν lam (hIu t ht)]
    exact ((hasDerivWithinAt_const t I c).congr hc_eq (hc_eq t ht)).derivWithin (hIu t ht)

/-- Existence form of special case (1): every Legendre curve `(γ, ν)` on a nontrivial convex
interval `I` is unconditionally a `(0, 0)`-Bertrand Legendre curve (via parallel translation by
`c = 1` along `ν`). -/
theorem isAngleBertrandLegendreCurveOn_zero_zero {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreCurveOn I γ ν 0 0 :=
  (isAngleBertrandLegendreCurveOn_iff_exists_with I γ ν 0 0).mpr
    ⟨fun _ ↦ 1, (isAngleBertrandLegendreWithOn_zero_zero_iff hI hIn h).mpr
      ⟨1, one_ne_zero, fun _ _ ↦ rfl⟩⟩

/-- Parallel-curve form of special case (1): any `(0, 0)`-Legendre mate `(γBar, νBar)` of `(γ, ν)`
on a nontrivial convex interval `I` satisfies `γBar t = γ t + c • ν t` and `νBar t = ν t` on `I`
for a nonzero constant `c ≠ 0`. -/
theorem parallel_of_areAngleLegendreMatesWithOn_zero_zero {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²}
    {lam : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar 0 0 lam) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ t ∈ I, lam t = c) ∧
      (∀ t ∈ I, γBar t = γ t + c • ν t) ∧ ∀ t ∈ I, νBar t = ν t := by
  have h := hm.isLegendreCurveOn_left
  obtain ⟨c, hc_ne, hc_eq⟩ :=
    (isAngleBertrandLegendreWithOn_zero_zero_iff hI hIn h).mp ⟨γBar, νBar, hm⟩
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  obtain ⟨_, _, hγBar, hνBar, _⟩ := (areAngleLegendreMatesWithOn_iff hI hIn h h0s h0s).mp hm
  refine ⟨c, hc_ne, hc_eq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [bertrandMateCurve_apply, hc_eq t ht] using hγBar t ht
  · simpa [bertrandMateNormal_apply] using hνBar t ht

/-- Sharpness of `c ≠ 0` in special case (1): the constant zero function `0 : ℝ → ℝ` never
witnesses `IsAngleBertrandLegendreWithOn I γ ν 0 0 0` on a nonempty set `I`. -/
theorem not_isAngleBertrandLegendreWithOn_zero_zero_zero {I : Set ℝ} (hI : I.Nonempty)
    (γ ν : ℝ → ℝ²) : ¬ IsAngleBertrandLegendreWithOn I γ ν 0 0 0 := by
  rintro ⟨_, _, hm⟩
  exact (isNotIdenticallyZeroOn_const hI (0 : ℝ)).mp hm.isNotIdenticallyZeroOn rfl

/-- **Special case (2) ($(\nu, \overline{\mu})$-Bertrand Legendre curves / evolutes)** with
prescribed `lam`: on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreWithOn I γ ν 0 (fun _ ↦ Real.pi / 2) lam` holds if and only if `lam` is
smooth with dense support on `I` and `legendreBeta I γ ν t + lam t * legendreL I ν t = 0` for all
`t ∈ I`. -/
theorem isAngleBertrandLegendreWithOn_zero_pi_div_two_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν 0 (fun _ ↦ Real.pi / 2) lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, legendreBeta I γ ν t + lam t * legendreL I ν t = 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  have h0eq : (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  rw [isAngleBertrandLegendreWithOn_iff hI hIn h h0s contDiffOn_const]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [h0eq, bertrandLegendreExpr_zero_pi_div_two γ ν lam (hIu t ht), neg_eq_zero]

/-- Existence form of special case (2) ($(\nu, \overline{\mu})$-Bertrand Legendre curves /
evolutes). -/
theorem isAngleBertrandLegendreCurveOn_zero_pi_div_two_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreCurveOn I γ ν 0 (fun _ ↦ Real.pi / 2) ↔
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, legendreBeta I γ ν t + lam t * legendreL I ν t = 0 := by
  rw [isAngleBertrandLegendreCurveOn_iff_exists_with]
  exact exists_congr fun lam ↦ isAngleBertrandLegendreWithOn_zero_pi_div_two_iff hI hIn h

/-- **Special case (3) ($(\mu, \overline{\nu})$-Bertrand Legendre curves / involutes)** with
prescribed `lam`: on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ Real.pi / 2) 0 lam` holds if and only if `lam` is
smooth with dense support on `I` and `legendreBeta I γ ν t + derivWithin lam I t = 0` for all
`t ∈ I`. -/
theorem isAngleBertrandLegendreWithOn_pi_div_two_zero_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ Real.pi / 2) 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t = 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  have h0eq : (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  rw [isAngleBertrandLegendreWithOn_iff hI hIn h contDiffOn_const h0s]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [h0eq, bertrandLegendreExpr_pi_div_two_zero γ ν lam (hIu t ht)]

/-- Existence form of special case (3) ($(\mu, \overline{\nu})$-Bertrand Legendre curves /
involutes). -/
theorem isAngleBertrandLegendreCurveOn_pi_div_two_zero_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreCurveOn I γ ν (fun _ ↦ Real.pi / 2) 0 ↔
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t = 0 := by
  rw [isAngleBertrandLegendreCurveOn_iff_exists_with]
  exact exists_congr fun lam ↦ isAngleBertrandLegendreWithOn_pi_div_two_zero_iff hI hIn h

/-- **Special case (4) ($(\mu, \overline{\mu})$-Bertrand Legendre curves / straight lines)** with
prescribed `lam`: on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) lam` holds if and
only if `lam` is smooth with dense support on `I` and `legendreL I ν` vanishes identically on
`I`. -/
theorem isAngleBertrandLegendreWithOn_pi_div_two_pi_div_two_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    {lam : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, legendreL I ν t = 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [isAngleBertrandLegendreWithOn_iff hI hIn h contDiffOn_const contDiffOn_const]
  refine ⟨fun ⟨hlam, hnz, hExpr⟩ ↦ ⟨hlam, hnz, ?_⟩,
    fun ⟨hlam, hnz, hL⟩ ↦ ⟨hlam, hnz, fun t ht ↦ ?_⟩⟩
  · refine hnz.eq_zero_of_continuousOn_mul_eq_zero
      (h.contDiffOn_legendreL hI hIn).continuousOn fun t ht ↦ ?_
    have h0 := hExpr t ht
    rw [bertrandLegendreExpr_pi_div_two_pi_div_two γ ν lam (hIu t ht)] at h0; linarith
  · rw [bertrandLegendreExpr_pi_div_two_pi_div_two γ ν lam (hIu t ht), hL t ht, mul_zero]

/-- Existence form of special case (4): a Legendre curve `(γ, ν)` on a nontrivial convex interval
`I` is a `(π / 2, π / 2)`-Bertrand Legendre curve if and only if `legendreL I ν t = 0` for all
`t ∈ I`. -/
theorem isAngleBertrandLegendreCurveOn_pi_div_two_pi_div_two_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreCurveOn I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) ↔
      ∀ t ∈ I, legendreL I ν t = 0 := by
  rw [isAngleBertrandLegendreCurveOn_iff_exists_with]
  refine ⟨fun ⟨lam, hm⟩ ↦
    ((isAngleBertrandLegendreWithOn_pi_div_two_pi_div_two_iff hI hIn h).mp hm).2.2, fun hL ↦ ?_⟩
  exact ⟨fun _ ↦ 1, (isAngleBertrandLegendreWithOn_pi_div_two_pi_div_two_iff hI hIn h).mpr
    ⟨contDiffOn_const, (isNotIdenticallyZeroOn_const hIn.nonempty 1).mpr one_ne_zero, hL⟩⟩

/-- If a Legendre curve `(γ, ν)` on a nontrivial convex interval `I` satisfies `legendreL I ν = 0`
on `I`, then `ν` is constant on `I` and `γ` lies on the affine line through `γ t₀` in direction
`legendreMu ν t₀`. -/
theorem eq_line_of_legendreL_eq_zero {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hL : ∀ t ∈ I, legendreL I ν t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    (∀ t ∈ I, ν t = ν t₀) ∧
      ∀ t ∈ I, γ t = γ t₀ + ⟪γ t - γ t₀, legendreMu ν t₀⟫_ℝ • legendreMu ν t₀ := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have hν_const : ∀ t ∈ I, ν t = ν t₀ := fun t ht ↦
    hI.is_const_of_fderivWithin_eq_zero (h.contDiffOn_normal.differentiableOn (by simp))
      (fun u hu ↦ by
        ext1; simp [fderivWithin_derivWithin, h.derivWithin_normal hI hIn hu, hL u hu])
      ht ht₀
  refine ⟨hν_const, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ ⟪γ s - γ t₀, ν t₀⟫_ℝ
  have hg_deriv : ∀ u ∈ I, HasDerivWithinAt g 0 I u := fun u hu ↦ by
    have hd_sub : HasDerivWithinAt (fun s ↦ γ s - γ t₀)
        (legendreBeta I γ ν u • legendreMu ν u) I u :=
      (h.hasDerivWithinAt_curve hu).sub_const (γ t₀)
    refine (hd_sub.inner ℝ (hasDerivWithinAt_const u I (ν t₀))).congr_deriv ?_
    rw [← hν_const u hu, inner_zero_right, real_inner_smul_left, inner_legendreMu_self,
      mul_zero, add_zero]
  have hg_zero : g t = 0 := by
    have hc := hI.is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hg_deriv u hu).differentiableWithinAt)
      (fun u hu ↦ by
        ext1; simp [fderivWithin_derivWithin, (hg_deriv u hu).derivWithin (hIu u hu)])
      ht ht₀
    simpa [g] using hc
  have hexp := eq_inner_smul_add_rot90_of_norm_eq_one (h.norm_normal ht₀) (γ t - γ t₀)
  change γ t - γ t₀ = g t • ν t₀ + ⟪γ t - γ t₀, rot90 (ν t₀)⟫_ℝ • rot90 (ν t₀) at hexp
  rw [hg_zero, zero_smul, zero_add, ← legendreMu_def] at hexp
  exact (eq_add_of_sub_eq hexp).trans (add_comm _ _)

/-- **Common affine line for $(\mu, \overline{\mu})$-Bertrand Legendre mates**: in special case
(4) ($\theta = \pi / 2, \tau = \pi / 2$), any pair of mates `(γ, ν)` and `(γBar, νBar)` on a
nontrivial convex interval `I` has both base curves `γ` and `γBar` contained in a single affine
line `{p₀ + r • u | r : ℝ}` with `‖u‖ = 1`. -/
theorem exists_line_of_areAngleLegendreMatesWithOn_pi_div_two {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {lam : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar
      (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) lam) :
    ∃ p₀ u : ℝ², ‖u‖ = 1 ∧
      (∀ t ∈ I, γ t ∈ {p₀ + r • u | r : ℝ} ∧ γBar t ∈ {p₀ + r • u | r : ℝ}) := by
  have h := hm.isLegendreCurveOn_left
  have hL : ∀ t ∈ I, legendreL I ν t = 0 :=
    ((isAngleBertrandLegendreWithOn_pi_div_two_pi_div_two_iff hI hIn h).mp ⟨γBar, νBar, hm⟩).2.2
  obtain ⟨t₀, ht₀⟩ := hIn.nonempty
  obtain ⟨hν_const, hγ_line⟩ := eq_line_of_legendreL_eq_zero hI hIn h hL ht₀
  refine ⟨γ t₀, legendreMu ν t₀, h.norm_legendreMu ht₀, fun t ht ↦ ?_⟩
  set r₀ : ℝ := ⟪γ t - γ t₀, legendreMu ν t₀⟫_ℝ
  refine ⟨⟨r₀, (hγ_line t ht).symm⟩, ⟨r₀ + lam t, ?_⟩⟩
  rw [hm.curve_eq ht, hγ_line t ht, planarRot_pi_div_two_apply, ← legendreMu_def,
    show legendreMu ν t = legendreMu ν t₀ by rw [legendreMu_def, legendreMu_def, hν_const t ht],
    add_smul, add_assoc]

/-- **Special case (5) ($\theta_0$-evolutoids, $\theta = \theta_0$ constant, $\tau = \pi / 2$)**
with prescribed `lam`: on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ θ₀) (fun _ ↦ Real.pi / 2) lam` holds if and only if
`lam` is smooth with dense support on `I` and
`legendreBeta I γ ν t * Real.cos θ₀ + lam t * legendreL I ν t = 0` for all `t ∈ I`. -/
theorem isAngleBertrandLegendreWithOn_const_pi_div_two_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    {lam : ℝ → ℝ} (θ₀ : ℝ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ θ₀) (fun _ ↦ Real.pi / 2) lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, legendreBeta I γ ν t * Real.cos θ₀ + lam t * legendreL I ν t = 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [isAngleBertrandLegendreWithOn_iff hI hIn h contDiffOn_const contDiffOn_const]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [bertrandLegendreExpr_const_pi_div_two γ ν θ₀ lam (hIu t ht), neg_eq_zero]

/-- Bridge between special case (5) and `IsEvolutoidParamOn` / `IsLegendreEvolutoidOn`. -/
theorem isAngleBertrandLegendreWithOn_const_pi_div_two_iff_isEvolutoidParamOn {I : Set ℝ}
    {γ ν : ℝ → ℝ²} {lam : ℝ → ℝ} (θ₀ : ℝ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ θ₀) (fun _ ↦ Real.pi / 2) lam ↔
      IsEvolutoidParamOn I γ ν θ₀ lam ∧ IsNotIdenticallyZeroOn I lam := by
  rw [isAngleBertrandLegendreWithOn_const_pi_div_two_iff θ₀ hI hIn h, isEvolutoidParamOn_iff]; tauto

/-- Every `(θ₀, π / 2)`-Legendre mate `γBar` of `(γ, ν)` on a nontrivial convex interval `I` is a
`θ₀`-evolutoid (`IsLegendreEvolutoidOn I γ ν γBar θ₀`). -/
theorem isLegendreEvolutoidOn_of_areAngleLegendreMatesWithOn {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {lam : ℝ → ℝ} {θ₀ : ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ θ₀) (fun _ ↦ Real.pi / 2) lam) :
    IsLegendreEvolutoidOn I γ ν γBar θ₀ := by
  have h := hm.isLegendreCurveOn_left
  obtain ⟨hEv, _⟩ :=
    (isAngleBertrandLegendreWithOn_const_pi_div_two_iff_isEvolutoidParamOn θ₀ hI hIn h).mp
      ⟨γBar, νBar, hm⟩
  exact ⟨lam, hEv, fun t ht ↦ evolutoidCurve_eq_bertrandMateCurve γ ν θ₀ lam ▸ hm.curve_eq ht⟩

/-- Existence form of special case (5) ($\theta_0$-evolutoids). -/
theorem isAngleBertrandLegendreCurveOn_const_pi_div_two_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (θ₀ : ℝ) (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreCurveOn I γ ν (fun _ ↦ θ₀) (fun _ ↦ Real.pi / 2) ↔
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, legendreBeta I γ ν t * Real.cos θ₀ + lam t * legendreL I ν t = 0 := by
  rw [isAngleBertrandLegendreCurveOn_iff_exists_with]
  exact exists_congr fun lam ↦ isAngleBertrandLegendreWithOn_const_pi_div_two_iff θ₀ hI hIn h

/-- **Special case (6) ($\tau_0$-involutoids, $\theta = \pi / 2$, $\tau = \tau_0$ constant)** with
prescribed `lam`: on a nontrivial convex interval `I`,
`IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ τ₀) lam` holds if and only if
`lam` is smooth with dense support on `I` and
`(legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ₀ -
lam t * legendreL I ν t * Real.sin τ₀ = 0` for all `t ∈ I`. -/
theorem isAngleBertrandLegendreWithOn_pi_div_two_const_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    {lam : ℝ → ℝ} (τ₀ : ℝ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ τ₀) lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, (legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ₀ -
          lam t * legendreL I ν t * Real.sin τ₀ = 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [isAngleBertrandLegendreWithOn_iff hI hIn h contDiffOn_const contDiffOn_const]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [bertrandLegendreExpr_pi_div_two_const γ ν τ₀ lam (hIu t ht)]

/-- Bridge between special case (6) and `IsInvolutoidParamOn` / `IsLegendreInvolutoidOn`. -/
theorem isAngleBertrandLegendreWithOn_pi_div_two_const_iff_isInvolutoidParamOn {I : Set ℝ}
    {γ ν : ℝ → ℝ²} {lam : ℝ → ℝ} (τ₀ : ℝ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreWithOn I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ τ₀) lam ↔
      IsInvolutoidParamOn I γ ν τ₀ lam ∧ IsNotIdenticallyZeroOn I lam := by
  rw [isAngleBertrandLegendreWithOn_pi_div_two_const_iff τ₀ hI hIn h, isInvolutoidParamOn_iff]
  tauto

/-- Every `(π / 2, τ₀)`-Legendre mate `γBar` of `(γ, ν)` on a nontrivial convex interval `I` is a
`τ₀`-involutoid (`IsLegendreInvolutoidOn I γ ν γBar τ₀`). -/
theorem isLegendreInvolutoidOn_of_areAngleLegendreMatesWithOn {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {lam : ℝ → ℝ} {τ₀ : ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ Real.pi / 2) (fun _ ↦ τ₀) lam) :
    IsLegendreInvolutoidOn I γ ν γBar τ₀ := by
  have h := hm.isLegendreCurveOn_left
  obtain ⟨hInv, _⟩ :=
    (isAngleBertrandLegendreWithOn_pi_div_two_const_iff_isInvolutoidParamOn τ₀ hI hIn h).mp
      ⟨γBar, νBar, hm⟩
  exact ⟨lam, hInv, fun t ht ↦ involutoidCurve_eq_bertrandMateCurve γ ν lam ▸ hm.curve_eq ht⟩

/-- Existence form of special case (6) ($\tau_0$-involutoids). -/
theorem isAngleBertrandLegendreCurveOn_pi_div_two_const_iff {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (τ₀ : ℝ) (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν) :
    IsAngleBertrandLegendreCurveOn I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ τ₀) ↔
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ∀ t ∈ I, (legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ₀ -
          lam t * legendreL I ν t * Real.sin τ₀ = 0 := by
  rw [isAngleBertrandLegendreCurveOn_iff_exists_with]
  exact exists_congr fun lam ↦ isAngleBertrandLegendreWithOn_pi_div_two_const_iff τ₀ hI hIn h

/-- **Global singular-mate witness**: unlike regular Bertrand involute mates (which fail globally
on `univ` for `unitCircle` due to the cusp of `circleInvolute` at `t = 0`),
`(unitCircle, unitCircle)` and its cuspidal frontal `(circleInvolute, fun t ↦ rot90 (unitCircle t))`
form genuine global `(π / 2, 0)`-Bertrand Legendre mates on `univ` with `lam t = -t`, while
`circleInvolute` is not a regular plane curve on `univ`. -/
theorem areAngleLegendreMatesWithOn_unitCircle_circleInvolute :
    AreAngleLegendreMatesWithOn univ unitCircle unitCircle
      circleInvolute (fun t ↦ rot90 (unitCircle t))
      (fun _ ↦ Real.pi / 2) 0 (fun t ↦ -t) ∧
      ¬ IsRegularPlaneCurveOn univ circleInvolute := by
  obtain ⟨hUnit, _, hβUnit, _⟩ := isLegendreCurveOn_unitCircle
  obtain ⟨hNotReg, _, _, _, _⟩ := isLegendreCurveOn_circleInvolute_and_not_regular
  have hnz : IsNotIdenticallyZeroOn univ (fun t : ℝ ↦ -t) := by
    rw [isNotIdenticallyZeroOn_iff]; intro t _; rw [mem_closure_iff]; intro U hU htU
    by_cases ht0 : t = 0
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t htU
      refine ⟨ε / 2, hball ?_, mem_univ _, by linarith⟩
      rw [Metric.mem_ball, ht0, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
    · exact ⟨t, htU, mem_univ t, neg_ne_zero.mpr ht0⟩
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) univ := contDiffOn_const
  refine ⟨(areAngleLegendreMatesWithOn_iff convex_univ nontrivial_univ hUnit
    contDiffOn_const h0s).mpr ⟨contDiffOn_id.neg, hnz, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩,
    hNotReg⟩
  · rw [circleInvolute_def, bertrandMateCurve_apply, planarRot_pi_div_two_apply, neg_smul,
      sub_eq_add_neg]
  · simp [bertrandMateNormal_apply]
  · change bertrandLegendreExpr univ unitCircle unitCircle (fun _ ↦ Real.pi / 2) (fun _ ↦ 0)
      (fun s ↦ -s) t = 0
    have hd : deriv (fun s : ℝ ↦ -s) t = -1 := (hasDerivAt_id' t).neg.deriv
    rw [bertrandLegendreExpr_pi_div_two_zero unitCircle unitCircle (fun s ↦ -s)
      uniqueDiffWithinAt_univ, hβUnit t, derivWithin_univ, hd]; ring

/-- Direct verification via the Bertrand–Legendre mate curvature criterion
(`isThreeTwoCusp_of_areAngleLegendreMatesWithOn_iff`) that `circleInvolute` has a $(2, 3)$-cusp
($3/2$-cusp) at `0`. -/
theorem isThreeTwoCusp_circleInvolute_via_bertrandMate : IsCuspTypeAt 2 3 circleInvolute 0 := by
  obtain ⟨hm, _⟩ := areAngleLegendreMatesWithOn_unitCircle_circleInvolute
  obtain ⟨_, hLUnit, hβUnit, _⟩ := isLegendreCurveOn_unitCircle
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) univ := contDiffOn_const
  rw [isThreeTwoCusp_of_areAngleLegendreMatesWithOn_iff convex_univ nontrivial_univ hm
    contDiffOn_const h0s (by simp : (0 : ℝ) ∈ interior (univ : Set ℝ))]
  have hβ_eq : bertrandMateBeta univ unitCircle unitCircle (fun _ ↦ Real.pi / 2) 0
      (fun t ↦ -t) = fun t ↦ -t := by
    ext t; simp [bertrandMateBeta_apply, hβUnit t, hLUnit t, derivWithin_univ]
  have hd : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  refine ⟨by rw [hβ_eq]; ring, ?_, ?_⟩
  · rw [hβ_eq, derivWithin_univ, hd.deriv]; norm_num
  · simp [bertrandMateL_apply, hLUnit 0, derivWithin_univ]

end Papers.arxiv_2604_07905
