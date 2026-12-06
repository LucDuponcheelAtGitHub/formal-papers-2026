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
public import Papers.arxiv_2604_07905.BertrandRegular

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Associated Legendre Curves: Bertrand Mates, Evolutoids, and Involutoids

Develops the candidate Bertrand–Legendre mate construction and constant-angle associated curve
correspondences for smooth Legendre curves $(\gamma, \nu) : I \to \mathbb{R}^2 \times S^1$ in the
unit tangent bundle over the Euclidean plane:

1. **General Bertrand–Legendre differential relation and mate operator**: `bertrandLegendreExpr`
   and constant-angle specializations, candidate mate `(bertrandMateCurve, bertrandMateNormal)`,
   velocity decomposition in $\{\mathbf{v}, J\mathbf{v}\}$, equivalence between the Legendre
   contact condition and vanishing of `bertrandLegendreExpr`, frame alignment
   $\overline{\mathbf{w}} = \mathbf{v}$, and Legendre curvature formulas $(\overline{\ell},
   \overline{\beta})$.
2. **$\theta$-evolutoids and $\tau$-involutoids**: parameter predicates `IsEvolutoidParamOn` and
   `IsInvolutoidParamOn`, pairs `(evolutoidCurve, evolutoidNormal)` and `(involutoidCurve,
   involutoidNormal)`, existential predicates `IsLegendreEvolutoidOn` and `IsLegendreInvolutoidOn`,
   Legendre curvature formulas, inflection-point invariance, endpoint specializations at $0$ and
   $\pi / 2$, and singular-point non-invariance on the unit circle.
3. **$N[\theta]$ and $T[\tau]$ correspondences**: parameter predicates `IsNCurveParamOn` and
   `IsTCurveParamOn`, pairs `(nCurve, nCurveNormal)` and `(tCurve, tCurveNormal)` interpolating
   between evolutes and involutes, boundary identifications at $\theta \in \{0, \pi/2\}$ and
   $\tau \in \{0, -\pi/2\}$, and Legendre curvature formulas.

## Main declarations

* `Papers.arxiv_2604_07905.bertrandLegendreExpr`,
  `Papers.arxiv_2604_07905.bertrandMateCurve`,
  `Papers.arxiv_2604_07905.bertrandMateNormal`,
  `Papers.arxiv_2604_07905.derivWithin_bertrandMateCurve`,
  `Papers.arxiv_2604_07905.inner_derivWithin_bertrandMateCurve_bertrandMateNormal`,
  `Papers.arxiv_2604_07905.isLegendreCurveOn_bertrandMate`,
  `Papers.arxiv_2604_07905.curvature_bertrandMate`.
* `Papers.arxiv_2604_07905.IsEvolutoidParamOn`, `Papers.arxiv_2604_07905.evolutoidCurve`,
  `Papers.arxiv_2604_07905.evolutoidNormal`,
  `Papers.arxiv_2604_07905.IsLegendreEvolutoidOn`,
  `Papers.arxiv_2604_07905.isLegendreCurveOn_evolutoid`,
  `Papers.arxiv_2604_07905.curvature_evolutoid`.
* `Papers.arxiv_2604_07905.IsInvolutoidParamOn`, `Papers.arxiv_2604_07905.involutoidCurve`,
  `Papers.arxiv_2604_07905.involutoidNormal`,
  `Papers.arxiv_2604_07905.IsLegendreInvolutoidOn`,
  `Papers.arxiv_2604_07905.isLegendreCurveOn_involutoid`,
  `Papers.arxiv_2604_07905.curvature_involutoid`.
* `Papers.arxiv_2604_07905.isLegendreInflectionAt_evolutoidNormal_iff`,
  `Papers.arxiv_2604_07905.isLegendreInflectionAt_involutoidNormal_iff`,
  `Papers.arxiv_2604_07905.eq_zero_and_evolutoidCurve_pi_div_two_eq`,
  `Papers.arxiv_2604_07905.eq_zero_and_involutoidCurve_eq_of_pi_div_two`.
* `Papers.arxiv_2604_07905.IsNCurveParamOn`, `Papers.arxiv_2604_07905.nCurve`,
  `Papers.arxiv_2604_07905.nCurveNormal`, `Papers.arxiv_2604_07905.isLegendreCurveOn_nCurve`,
  `Papers.arxiv_2604_07905.curvature_nCurve`.
* `Papers.arxiv_2604_07905.IsTCurveParamOn`, `Papers.arxiv_2604_07905.tCurve`,
  `Papers.arxiv_2604_07905.tCurveNormal`, `Papers.arxiv_2604_07905.isLegendreCurveOn_tCurve`,
  `Papers.arxiv_2604_07905.curvature_tCurve`.

## Source correspondence

* `Nakatsuyama-Takahashi-arXiv.tex` (`arXiv:2604.07905v1`):
  - `\label{vw-Legendre-condition}` (Theorem 4.2, lines 442–537): `bertrandLegendreExpr`,
    `bertrandMateCurve`, `bertrandMateNormal`,
    `inner_derivWithin_bertrandMateCurve_bertrandMateNormal`, `isLegendreCurveOn_bertrandMate`.
  - `\label{curvature-Bertrand-Legendre-curve}` (Proposition 4.3, lines 551–571):
    `derivWithin_bertrandMateCurve`, `planarRot_bertrandMateNormal`, `legendreL_bertrandMateNormal`,
    `legendreBeta_bertrandMate`, `curvature_bertrandMate`.
  - `\label{vw-Legendre-special}` (Corollary 4.6, lines 632–657): `bertrandLegendreExpr_zero_zero`,
    `bertrandLegendreExpr_zero_pi_div_two`, `bertrandLegendreExpr_pi_div_two_zero`,
    `bertrandLegendreExpr_pi_div_two_pi_div_two`, `bertrandLegendreExpr_const_pi_div_two`,
    `bertrandLegendreExpr_pi_div_two_const`.
  - `\label{evolutoid-involutoid}` (Definition 4.7, lines 662–674): `IsEvolutoidParamOn`,
    `evolutoidCurve`, `evolutoidNormal`, `IsLegendreEvolutoidOn`, `IsInvolutoidParamOn`,
    `involutoidCurve`, `involutoidNormal`, `IsLegendreInvolutoidOn`.
  - Unlabelled Corollary and Remark on evolutoids and involutoids (Corollary 4.8 and Remark 4.9,
    Section 4, lines 682–701): `isLegendreCurveOn_evolutoid`, `curvature_evolutoid`,
    `isLegendreCurveOn_involutoid`, `curvature_involutoid`,
    `IsLegendreEvolutoidOn.isLegendreCurveOn`, `IsLegendreInvolutoidOn.isLegendreCurveOn`,
    `isLegendreInflectionAt_evolutoidNormal_iff`, `isLegendreInflectionAt_involutoidNormal_iff`,
    `eq_zero_and_evolutoidCurve_pi_div_two_eq`, `eq_zero_and_involutoidCurve_eq_of_pi_div_two`,
    `involutoidCurve_unitCircle_eq_circleInvolute`.
  - `\label{nvolute}` (Definition 4.10, lines 708–727): `IsNCurveParamOn`, `nCurve`,
    `nCurveNormal`, `isNCurveParamOn_zero_iff`, `nCurve_zero_eq_evolutoidCurve`,
    `isNCurveParamOn_pi_div_two_iff`, `nCurve_pi_div_two_eq_involutoidCurve`, `IsTCurveParamOn`,
    `tCurve`, `tCurveNormal`, `isTCurveParamOn_zero_iff`, `tCurve_zero_eq_involutoidCurve`,
    `isTCurveParamOn_pi_div_two_iff`, `tCurve_neg_pi_div_two_eq_evolutoidCurve`.
  - `\label{nvolute-curvature}` (Corollary 4.11, lines 730–739): `isLegendreCurveOn_nCurve`,
    `legendreL_nCurveNormal`, `legendreBeta_nCurve`, `curvature_nCurve`,
    `isLegendreCurveOn_tCurve`, `legendreL_tCurveNormal`, `legendreBeta_tCurve`,
    `curvature_tCurve`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2604_07905

open EuclideanGeometry LegendreCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. General Bertrand–Legendre equation and candidate mate operator -/

/-- Left-hand side of the Bertrand–Legendre mate differential equation
$(\beta(t)\sin\theta(t) + \dot{\lambda}(t))\cos\tau(t) -
(\beta(t)\cos\theta(t) + \lambda(t)(\dot{\theta}(t) + \ell(t)))\sin\tau(t)$ on `I`. -/
noncomputable def bertrandLegendreExpr (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.cos (τ t) -
    (legendreBeta I γ ν t * Real.cos (θ t) +
      lam t * (derivWithin θ I t + legendreL I ν t)) * Real.sin (τ t)

theorem bertrandLegendreExpr_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (t : ℝ) :
    bertrandLegendreExpr I γ ν θ τ lam t =
      (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.cos (τ t) -
        (legendreBeta I γ ν t * Real.cos (θ t) +
          lam t * (derivWithin θ I t + legendreL I ν t)) * Real.sin (τ t) := rfl

/-- Specialization of `bertrandLegendreExpr` when `θ` is constant at a point of unique
differentiability. -/
theorem bertrandLegendreExpr_const_left {I : Set ℝ} (γ ν : ℝ → ℝ²) (θ₀ : ℝ) (τ lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ θ₀) τ lam t =
      (legendreBeta I γ ν t * Real.sin θ₀ + derivWithin lam I t) * Real.cos (τ t) -
        (legendreBeta I γ ν t * Real.cos θ₀ + lam t * legendreL I ν t) * Real.sin (τ t) := by
  rw [bertrandLegendreExpr_def, (hasDerivWithinAt_const t I θ₀).derivWithin hIu, zero_add]

/-- Specialization of `bertrandLegendreExpr` when both `θ₀` and `τ₀` are constant at a point of
unique differentiability. -/
theorem bertrandLegendreExpr_const {I : Set ℝ} (γ ν : ℝ → ℝ²) (θ₀ τ₀ : ℝ) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ θ₀) (fun _ ↦ τ₀) lam t =
      (legendreBeta I γ ν t * Real.sin θ₀ + derivWithin lam I t) * Real.cos τ₀ -
        (legendreBeta I γ ν t * Real.cos θ₀ + lam t * legendreL I ν t) * Real.sin τ₀ :=
  bertrandLegendreExpr_const_left γ ν θ₀ (fun _ ↦ τ₀) lam hIu

/-- At constant angles `(0, 0)`, `bertrandLegendreExpr` reduces to `derivWithin lam I t`. -/
theorem bertrandLegendreExpr_zero_zero {I : Set ℝ} (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ 0) (fun _ ↦ 0) lam t = derivWithin lam I t := by
  rw [bertrandLegendreExpr_const γ ν 0 0 lam hIu]; simp

/-- At constant angles `(0, π / 2)`, `bertrandLegendreExpr` reduces to
`-(legendreBeta I γ ν t + lam t * legendreL I ν t)`. -/
theorem bertrandLegendreExpr_zero_pi_div_two {I : Set ℝ} (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) lam t =
      -(legendreBeta I γ ν t + lam t * legendreL I ν t) := by
  rw [bertrandLegendreExpr_const γ ν 0 (Real.pi / 2) lam hIu]; simp

/-- At constant angles `(π / 2, 0)`, `bertrandLegendreExpr` reduces to
`legendreBeta I γ ν t + derivWithin lam I t`. -/
theorem bertrandLegendreExpr_pi_div_two_zero {I : Set ℝ} (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) lam t =
      legendreBeta I γ ν t + derivWithin lam I t := by
  rw [bertrandLegendreExpr_const γ ν (Real.pi / 2) 0 lam hIu]; simp

/-- At constant angles `(π / 2, π / 2)`, `bertrandLegendreExpr` reduces to
`-lam t * legendreL I ν t`. -/
theorem bertrandLegendreExpr_pi_div_two_pi_div_two {I : Set ℝ} (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) lam t =
      -lam t * legendreL I ν t := by
  rw [bertrandLegendreExpr_const γ ν (Real.pi / 2) (Real.pi / 2) lam hIu]; simp

/-- At constant angles `(θ, π / 2)`, `bertrandLegendreExpr` reduces to
`-(legendreBeta I γ ν t * Real.cos θ + lam t * legendreL I ν t)`. -/
theorem bertrandLegendreExpr_const_pi_div_two {I : Set ℝ} (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ θ) (fun _ ↦ Real.pi / 2) lam t =
      -(legendreBeta I γ ν t * Real.cos θ + lam t * legendreL I ν t) := by
  rw [bertrandLegendreExpr_const γ ν θ (Real.pi / 2) lam hIu]; simp

/-- At constant angles `(π / 2, τ)`, `bertrandLegendreExpr` reduces to
`(legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ -
lam t * legendreL I ν t * Real.sin τ`. -/
theorem bertrandLegendreExpr_pi_div_two_const {I : Set ℝ} (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ Real.pi / 2) (fun _ ↦ τ) lam t =
      (legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ -
        lam t * legendreL I ν t * Real.sin τ := by
  rw [bertrandLegendreExpr_const γ ν (Real.pi / 2) τ lam hIu]; simp

/-- At constant angles `(θ, θ + π / 2)`, `bertrandLegendreExpr` reduces to
`-(legendreBeta I γ ν t + derivWithin lam I t * Real.sin θ +
lam t * legendreL I ν t * Real.cos θ)`. -/
theorem bertrandLegendreExpr_const_add_pi_div_two {I : Set ℝ} (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ θ) (fun _ ↦ θ + Real.pi / 2) lam t =
      -(legendreBeta I γ ν t + derivWithin lam I t * Real.sin θ +
        lam t * legendreL I ν t * Real.cos θ) := by
  rw [bertrandLegendreExpr_const γ ν θ (θ + Real.pi / 2) lam hIu,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination -(legendreBeta I γ ν t) * Real.sin_sq_add_cos_sq θ

/-- At constant angles `(τ + π / 2, τ)`, `bertrandLegendreExpr` reduces to
`legendreBeta I γ ν t + derivWithin lam I t * Real.cos τ -
lam t * legendreL I ν t * Real.sin τ`. -/
theorem bertrandLegendreExpr_add_pi_div_two_const {I : Set ℝ} (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ)
    {t : ℝ} (hIu : UniqueDiffWithinAt ℝ I t) :
    bertrandLegendreExpr I γ ν (fun _ ↦ τ + Real.pi / 2) (fun _ ↦ τ) lam t =
      legendreBeta I γ ν t + derivWithin lam I t * Real.cos τ -
        lam t * legendreL I ν t * Real.sin τ := by
  rw [bertrandLegendreExpr_const γ ν (τ + Real.pi / 2) τ lam hIu,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (legendreBeta I γ ν t) * Real.cos_sq_add_sin_sq τ

/-- Candidate Bertrand–Legendre mate base curve
$\overline{\gamma}(t) = \gamma(t) + \lambda(t)\,(\cos\theta(t)\,\nu(t) + \sin\theta(t)\,\mu(t))$. -/
noncomputable def bertrandMateCurve (γ ν : ℝ → ℝ²) (θ lam : ℝ → ℝ) (t : ℝ) : ℝ² :=
  γ t + lam t • planarRot (θ t) (ν t)
theorem bertrandMateCurve_def (γ ν : ℝ → ℝ²) (θ lam : ℝ → ℝ) :
    bertrandMateCurve γ ν θ lam = fun t ↦ γ t + lam t • planarRot (θ t) (ν t) := rfl
@[simp, grind =] theorem bertrandMateCurve_apply (γ ν : ℝ → ℝ²) (θ lam : ℝ → ℝ) (t : ℝ) :
    bertrandMateCurve γ ν θ lam t = γ t + lam t • planarRot (θ t) (ν t) := rfl

/-- Candidate Bertrand–Legendre mate unit normal vector field
$\overline{\nu}(t) = \cos(\theta(t) - \tau(t))\,\nu(t) + \sin(\theta(t) - \tau(t))\,\mu(t)$. -/
noncomputable def bertrandMateNormal (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) (t : ℝ) : ℝ² :=
  planarRot (θ t - τ t) (ν t)
theorem bertrandMateNormal_def (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) :
    bertrandMateNormal ν θ τ = fun t ↦ planarRot (θ t - τ t) (ν t) := rfl
@[simp, grind =] theorem bertrandMateNormal_apply (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) (t : ℝ) :
    bertrandMateNormal ν θ τ t = planarRot (θ t - τ t) (ν t) := rfl

/-- Smoothness of `bertrandMateCurve γ ν θ lam` on `I`. -/
theorem contDiffOn_bertrandMateCurve {n : WithTop ℕ∞} {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ lam : ℝ → ℝ}
    (hγ : ContDiffOn ℝ n γ I) (hν : ContDiffOn ℝ n ν I)
    (hθ : ContDiffOn ℝ n θ I) (hlam : ContDiffOn ℝ n lam I) :
    ContDiffOn ℝ n (bertrandMateCurve γ ν θ lam) I :=
  hγ.add (hlam.smul (contDiffOn_planarRot hθ hν))

/-- Smoothness of `bertrandMateNormal ν θ τ` on `I`. -/
theorem contDiffOn_bertrandMateNormal {n : WithTop ℕ∞} {I : Set ℝ} {ν : ℝ → ℝ²} {θ τ : ℝ → ℝ}
    (hν : ContDiffOn ℝ n ν I) (hθ : ContDiffOn ℝ n θ I) (hτ : ContDiffOn ℝ n τ I) :
    ContDiffOn ℝ n (bertrandMateNormal ν θ τ) I := contDiffOn_planarRot (hθ.sub hτ) hν

/-- Norm preservation `‖bertrandMateNormal ν θ τ t‖ = ‖ν t‖`. -/
theorem norm_bertrandMateNormal (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) (t : ℝ) :
    ‖bertrandMateNormal ν θ τ t‖ = ‖ν t‖ := (planarRot (θ t - τ t)).norm_map (ν t)

/-- Moving-frame alignment $\overline{\mathbf{w}}(t) = \mathbf{v}(t)$: rotating
`bertrandMateNormal ν θ τ t` through `τ t` recovers `planarRot (θ t) (ν t)`. -/
theorem planarRot_bertrandMateNormal (ν : ℝ → ℝ²) (θ τ : ℝ → ℝ) (t : ℝ) :
    planarRot (τ t) (bertrandMateNormal ν θ τ t) = planarRot (θ t) (ν t) := by
  rw [bertrandMateNormal_apply, planarRot_planarRot, sub_add_cancel]

private lemma legendreMu_eq_sin_planarRot_add_cos_rot90 (ν : ℝ → ℝ²) (θ : ℝ) (t : ℝ) :
    legendreMu ν t =
      Real.sin θ • planarRot θ (ν t) + Real.cos θ • rot90 (planarRot θ (ν t)) := by
  rw [legendreMu_def, rot90_planarRot, planarRot_apply]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -((rot90 (ν t)) i) * Real.sin_sq_add_cos_sq θ

private lemma inner_linComb_rot90 {v : ℝ²} (hv : ‖v‖ = 1) (a b c d : ℝ) :
    ⟪a • v + b • rot90 v, c • v + d • rot90 v⟫_ℝ = a * c + b * d := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_rot90, inner_rot90_self, real_inner_self_eq_norm_sq, norm_rot90, hv]; ring

/-- Velocity decomposition of `bertrandMateCurve γ ν θ lam` along `(γ, ν)` in the orthonormal
moving frame `{planarRot (θ t) (ν t), rot90 (planarRot (θ t) (ν t))}`. -/
theorem derivWithin_bertrandMateCurve {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hlam : ContDiffOn ℝ ∞ lam I) {t : ℝ} (ht : t ∈ I) :
    derivWithin (bertrandMateCurve γ ν θ lam) I t =
      (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) • planarRot (θ t) (ν t) +
        (legendreBeta I γ ν t * Real.cos (θ t) +
          lam t * (derivWithin θ I t + legendreL I ν t)) • rot90 (planarRot (θ t) (ν t)) := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn t ht
  have hd_lam : HasDerivWithinAt lam (derivWithin lam I t) I t :=
    (hlam.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hfv := (contDiffOn_planarRot hθ h.contDiffOn_normal).differentiableOn (by simp) t ht
  have hd_fv : HasDerivWithinAt (fun u ↦ planarRot (θ u) (ν u))
      ((derivWithin θ I t + legendreL I ν t) • rot90 (planarRot (θ t) (ν t))) I t :=
    h.derivWithin_planarRot hI hIn ht (hθ.differentiableOn (by simp) t ht) ▸ hfv.hasDerivWithinAt
  have hd_mate : derivWithin (bertrandMateCurve γ ν θ lam) I t =
      legendreBeta I γ ν t • legendreMu ν t +
        (lam t • ((derivWithin θ I t + legendreL I ν t) • rot90 (planarRot (θ t) (ν t))) +
          derivWithin lam I t • planarRot (θ t) (ν t)) :=
    ((h.hasDerivWithinAt_curve ht).add (hd_lam.smul hd_fv)).derivWithin hIu
  rw [hd_mate, legendreMu_eq_sin_planarRot_add_cos_rot90 ν (θ t) t]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Inner product of `derivWithin (bertrandMateCurve γ ν θ lam) I t` with
`bertrandMateNormal ν θ τ t`: it equals `bertrandLegendreExpr I γ ν θ τ lam t`. -/
theorem inner_derivWithin_bertrandMateCurve_bertrandMateNormal {I : Set ℝ} {γ ν : ℝ → ℝ²}
    {θ τ lam : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hlam : ContDiffOn ℝ ∞ lam I) {t : ℝ} (ht : t ∈ I) :
    ⟪derivWithin (bertrandMateCurve γ ν θ lam) I t, bertrandMateNormal ν θ τ t⟫_ℝ =
      bertrandLegendreExpr I γ ν θ τ lam t := by
  have hv : ‖planarRot (θ t) (ν t)‖ = 1 := by
    rw [(planarRot (θ t)).norm_map, h.norm_normal ht]
  have hnorm_eq : bertrandMateNormal ν θ τ t = Real.cos (τ t) • planarRot (θ t) (ν t) +
      (-Real.sin (τ t)) • rot90 (planarRot (θ t) (ν t)) := by
    rw [bertrandMateNormal_apply, sub_eq_add_neg, ← planarRot_planarRot, planarRot_apply,
      Real.cos_neg, Real.sin_neg]
  rw [derivWithin_bertrandMateCurve hI hIn h hθ hlam ht, hnorm_eq,
    inner_linComb_rot90 hv, bertrandLegendreExpr_def]; ring

/-- Characterization of when `(bertrandMateCurve γ ν θ lam, bertrandMateNormal ν θ τ)` is a
Legendre curve on `I`: this holds iff `bertrandLegendreExpr I γ ν θ τ lam t = 0` for all `t ∈ I`. -/
theorem isLegendreCurveOn_bertrandMate {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I) :
    IsLegendreCurveOn I (bertrandMateCurve γ ν θ lam) (bertrandMateNormal ν θ τ) ↔
      ∀ t ∈ I, bertrandLegendreExpr I γ ν θ τ lam t = 0 := by
  rw [isLegendreCurveOn_iff]
  refine ⟨fun ⟨_, _, _, horth⟩ t ht ↦ ?_, fun hEq ↦ ?_⟩
  · rw [← inner_derivWithin_bertrandMateCurve_bertrandMateNormal hI hIn h hθ hlam ht]
    exact horth t ht
  · refine ⟨contDiffOn_bertrandMateCurve h.contDiffOn_curve h.contDiffOn_normal hθ hlam,
      contDiffOn_bertrandMateNormal h.contDiffOn_normal hθ hτ,
      fun t ht ↦ by rw [norm_bertrandMateNormal, h.norm_normal ht], fun t ht ↦ ?_⟩
    rw [inner_derivWithin_bertrandMateCurve_bertrandMateNormal hI hIn h hθ hlam ht, hEq t ht]

/-- First Legendre curvature component $\overline{\ell}(t) = \dot{\theta}(t) - \dot{\tau}(t) +
\ell(t)$ of `bertrandMateNormal ν θ τ` along `(γ, ν)`. -/
theorem legendreL_bertrandMateNormal {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) {t : ℝ} (ht : t ∈ I) :
    legendreL I (bertrandMateNormal ν θ τ) t =
      derivWithin θ I t - derivWithin τ I t + legendreL I ν t := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn t ht
  have hd_θ : HasDerivWithinAt θ (derivWithin θ I t) I t :=
    (hθ.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hd_τ : HasDerivWithinAt τ (derivWithin τ I t) I t :=
    (hτ.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hd_φ : HasDerivWithinAt (fun u ↦ θ u - τ u)
      (derivWithin θ I t - derivWithin τ I t) I t := hd_θ.sub hd_τ
  rw [legendreL_def, bertrandMateNormal_def,
    h.derivWithin_planarRot hI hIn ht hd_φ.differentiableWithinAt, hd_φ.derivWithin hIu,
    legendreMu_def, real_inner_smul_left, inner_rot90_rot90, real_inner_self_eq_norm_sq,
    (planarRot _).norm_map, h.norm_normal ht]; ring

/-- Second Legendre curvature component
$\overline{\beta}(t) = (\beta(t)\cos\theta(t) + \lambda(t)(\dot{\theta}(t) + \ell(t)))\cos\tau(t) +
(\beta(t)\sin\theta(t) + \dot{\lambda}(t))\sin\tau(t)$ of `(bertrandMateCurve γ ν θ lam,
bertrandMateNormal ν θ τ)`. -/
theorem legendreBeta_bertrandMate {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hlam : ContDiffOn ℝ ∞ lam I) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I (bertrandMateCurve γ ν θ lam) (bertrandMateNormal ν θ τ) t =
      (legendreBeta I γ ν t * Real.cos (θ t) +
        lam t * (derivWithin θ I t + legendreL I ν t)) * Real.cos (τ t) +
        (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.sin (τ t) := by
  have hv : ‖planarRot (θ t) (ν t)‖ = 1 := by
    rw [(planarRot (θ t)).norm_map, h.norm_normal ht]
  have hmu_eq : legendreMu (bertrandMateNormal ν θ τ) t =
      Real.sin (τ t) • planarRot (θ t) (ν t) +
        Real.cos (τ t) • rot90 (planarRot (θ t) (ν t)) := by
    rw [legendreMu_def, bertrandMateNormal_apply, sub_eq_add_neg, ← planarRot_planarRot,
      rot90_planarRot, Real.sin_neg, Real.cos_neg, neg_neg]
  rw [legendreBeta_def, derivWithin_bertrandMateCurve hI hIn h hθ hlam ht, hmu_eq,
    inner_linComb_rot90 hv]; ring

/-- **Legendre property, frame alignment, and curvature of a Bertrand–Legendre mate**: when
`bertrandLegendreExpr I γ ν θ τ lam` vanishes on `I`, `(bertrandMateCurve γ ν θ lam,
bertrandMateNormal ν θ τ)` is a Legendre curve satisfying $\overline{\mathbf{w}} = \mathbf{v}$
with Legendre curvature $(\overline{\ell}, \overline{\beta})$. -/
theorem curvature_bertrandMate {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hEq : ∀ t ∈ I, bertrandLegendreExpr I γ ν θ τ lam t = 0) :
    IsLegendreCurveOn I (bertrandMateCurve γ ν θ lam) (bertrandMateNormal ν θ τ) ∧
      (∀ t ∈ I, planarRot (τ t) (bertrandMateNormal ν θ τ t) = planarRot (θ t) (ν t)) ∧
      (∀ t ∈ I, legendreL I (bertrandMateNormal ν θ τ) t =
        derivWithin θ I t - derivWithin τ I t + legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I (bertrandMateCurve γ ν θ lam) (bertrandMateNormal ν θ τ) t =
        (legendreBeta I γ ν t * Real.cos (θ t) +
          lam t * (derivWithin θ I t + legendreL I ν t)) * Real.cos (τ t) +
          (legendreBeta I γ ν t * Real.sin (θ t) + derivWithin lam I t) * Real.sin (τ t) :=
  ⟨(isLegendreCurveOn_bertrandMate hI hIn h hθ hτ hlam).mpr hEq,
    fun t _ ↦ planarRot_bertrandMateNormal ν θ τ t,
    fun _ ht ↦ legendreL_bertrandMateNormal hI hIn h hθ hτ ht,
    fun _ ht ↦ legendreBeta_bertrandMate hI hIn h hθ hlam ht⟩

/-! ### 2. Constant-angle rotation invariance of `legendreL` -/

private lemma derivWithin_planarRot_const (ν : ℝ → ℝ²) (α : ℝ) {I : Set ℝ} {t : ℝ}
    (hIu : UniqueDiffWithinAt ℝ I t) :
    derivWithin (fun s ↦ planarRot α (ν s)) I t = planarRot α (derivWithin ν I t) := by
  by_cases hν : DifferentiableWithinAt ℝ ν I t
  · exact ((planarRot α).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      hν.hasDerivWithinAt).derivWithin hIu
  · have hrν : ¬ DifferentiableWithinAt ℝ (fun s ↦ planarRot α (ν s)) I t := fun h ↦
      hν <| ((planarRot α).symm.toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt
        t h).congr (fun s _ ↦ ((planarRot α).symm_apply_apply (ν s)).symm)
        (((planarRot α).symm_apply_apply (ν t)).symm)
    rw [derivWithin_zero_of_not_differentiableWithinAt hν,
      derivWithin_zero_of_not_differentiableWithinAt hrν]
    exact (planarRot α).map_zero.symm

private lemma legendreL_planarRot_const (I : Set ℝ) (ν : ℝ → ℝ²) (α : ℝ) {t : ℝ}
    (hIu : UniqueDiffWithinAt ℝ I t) :
    legendreL I (fun s ↦ planarRot α (ν s)) t = legendreL I ν t := by
  rw [legendreL_def, legendreL_def, derivWithin_planarRot_const ν α hIu,
    legendreMu_def, legendreMu_def, ← planarRot_rot90]
  exact (planarRot α).inner_map_map (derivWithin ν I t) (rot90 (ν t))

/-! ### 3. $\theta$-evolutoids and $\tau$-involutoids of Legendre curves -/

/-- Parameter condition for a $\theta$-evolutoid of `(γ, ν)` on `I`: `lam` is smooth on `I` and
$\beta(t)\cos\theta + \lambda(t)\ell(t) = 0$ for all $t \in I$. -/
def IsEvolutoidParamOn (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t * Real.cos θ + lam t * legendreL I ν t = 0
theorem isEvolutoidParamOn_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    IsEvolutoidParamOn I γ ν θ lam = (ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, legendreBeta I γ ν t * Real.cos θ + lam t * legendreL I ν t = 0) := rfl
@[simp, grind =] theorem isEvolutoidParamOn_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    IsEvolutoidParamOn I γ ν θ lam ↔ ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, legendreBeta I γ ν t * Real.cos θ + lam t * legendreL I ν t = 0 := Iff.rfl

/-- Base curve $\mathcal{E}v[\theta](\gamma, \nu)(t) = \gamma(t) +
\lambda(t)(\cos\theta\,\nu(t) + \sin\theta\,\mu(t))$ of a $\theta$-evolutoid. -/
noncomputable def evolutoidCurve (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ² :=
  γ t + lam t • (Real.cos θ • ν t + Real.sin θ • legendreMu ν t)
theorem evolutoidCurve_def (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    evolutoidCurve γ ν θ lam =
      fun t ↦ γ t + lam t • (Real.cos θ • ν t + Real.sin θ • legendreMu ν t) := rfl
@[simp, grind =] theorem evolutoidCurve_apply (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    evolutoidCurve γ ν θ lam t =
      γ t + lam t • (Real.cos θ • ν t + Real.sin θ • legendreMu ν t) := rfl

/-- Identification of `evolutoidCurve γ ν θ lam` with `bertrandMateCurve γ ν (fun _ ↦ θ) lam`. -/
theorem evolutoidCurve_eq_bertrandMateCurve (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    evolutoidCurve γ ν θ lam = bertrandMateCurve γ ν (fun _ ↦ θ) lam := by
  ext t i; simp [planarRot_apply, legendreMu_def]

/-- Unit normal vector field $\nu_{\mathcal{E}v}[\theta](\gamma, \nu)(t) =
\sin\theta\,\nu(t) - \cos\theta\,\mu(t)$ of a $\theta$-evolutoid. -/
noncomputable def evolutoidNormal (ν : ℝ → ℝ²) (θ : ℝ) (t : ℝ) : ℝ² :=
  Real.sin θ • ν t - Real.cos θ • legendreMu ν t
theorem evolutoidNormal_def (ν : ℝ → ℝ²) (θ : ℝ) :
    evolutoidNormal ν θ = fun t ↦ Real.sin θ • ν t - Real.cos θ • legendreMu ν t := rfl
@[simp, grind =] theorem evolutoidNormal_apply (ν : ℝ → ℝ²) (θ : ℝ) (t : ℝ) :
    evolutoidNormal ν θ t = Real.sin θ • ν t - Real.cos θ • legendreMu ν t := rfl

/-- Identification of `evolutoidNormal ν θ` with `bertrandMateNormal ν (fun _ ↦ θ)
(fun _ ↦ Real.pi / 2)`. -/
theorem evolutoidNormal_eq_bertrandMateNormal (ν : ℝ → ℝ²) (θ : ℝ) :
    evolutoidNormal ν θ = bertrandMateNormal ν (fun _ ↦ θ) (fun _ ↦ Real.pi / 2) := by
  ext t i
  simp only [evolutoidNormal_apply, bertrandMateNormal_apply, planarRot_apply, legendreMu_def,
    Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- A plane curve `γBar` is a $\theta$-evolutoid of `(γ, ν)` on `I` if there exists `lam`
satisfying `IsEvolutoidParamOn I γ ν θ lam` with `γBar t = evolutoidCurve γ ν θ lam t` on `I`. -/
def IsLegendreEvolutoidOn (I : Set ℝ) (γ ν γBar : ℝ → ℝ²) (θ : ℝ) : Prop :=
  ∃ lam, IsEvolutoidParamOn I γ ν θ lam ∧ ∀ t ∈ I, γBar t = evolutoidCurve γ ν θ lam t
theorem isLegendreEvolutoidOn_def (I : Set ℝ) (γ ν γBar : ℝ → ℝ²) (θ : ℝ) :
    IsLegendreEvolutoidOn I γ ν γBar θ = (∃ lam, IsEvolutoidParamOn I γ ν θ lam ∧
      ∀ t ∈ I, γBar t = evolutoidCurve γ ν θ lam t) := rfl
@[simp, grind =] theorem isLegendreEvolutoidOn_iff (I : Set ℝ) (γ ν γBar : ℝ → ℝ²) (θ : ℝ) :
    IsLegendreEvolutoidOn I γ ν γBar θ ↔ ∃ lam, IsEvolutoidParamOn I γ ν θ lam ∧
      ∀ t ∈ I, γBar t = evolutoidCurve γ ν θ lam t := Iff.rfl

/-- Every $\theta$-evolutoid `(evolutoidCurve γ ν θ lam, evolutoidNormal ν θ)` of `(γ, ν)` on `I`
is a Legendre curve. -/
theorem isLegendreCurveOn_evolutoid {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsEvolutoidParamOn I γ ν θ lam) :
    IsLegendreCurveOn I (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [evolutoidCurve_eq_bertrandMateCurve, evolutoidNormal_eq_bertrandMateNormal]
  refine (isLegendreCurveOn_bertrandMate hI hIn h contDiffOn_const contDiffOn_const hlam.1).mpr
    fun t ht ↦ ?_
  rw [bertrandLegendreExpr_const_pi_div_two γ ν θ lam (hIu t ht), hlam.2 t ht, neg_zero]

/-- Any curve `γBar` satisfying `IsLegendreEvolutoidOn I γ ν γBar θ` pairs with
`evolutoidNormal ν θ` to form a Legendre curve on `I`. -/
theorem IsLegendreEvolutoidOn.isLegendreCurveOn {I : Set ℝ} {γ ν γBar : ℝ → ℝ²} {θ : ℝ}
    (hEv : IsLegendreEvolutoidOn I γ ν γBar θ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (h : IsLegendreCurveOn I γ ν) : IsLegendreCurveOn I γBar (evolutoidNormal ν θ) := by
  obtain ⟨lam, hlam, heq⟩ := hEv
  have hleg := isLegendreCurveOn_evolutoid hI hIn h hlam
  refine (isLegendreCurveOn_iff _ _ _).mpr
    ⟨hleg.contDiffOn_curve.congr heq, hleg.contDiffOn_normal,
      fun t ht ↦ hleg.norm_normal ht, fun t ht ↦ ?_⟩
  rw [derivWithin_congr heq (heq t ht)]; exact hleg.inner_derivWithin_normal ht

/-- First Legendre curvature component $\ell_{\mathcal{E}v}[\theta](t) = \ell(t)$ of
`evolutoidNormal ν θ`. -/
theorem legendreL_evolutoidNormal {I : Set ℝ} {ν : ℝ → ℝ²} {θ : ℝ} (hI : Convex ℝ I)
    (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    legendreL I (evolutoidNormal ν θ) t = legendreL I ν t := by
  rw [evolutoidNormal_eq_bertrandMateNormal, bertrandMateNormal_def]
  exact legendreL_planarRot_const I ν (θ - Real.pi / 2)
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Second Legendre curvature component
$\beta_{\mathcal{E}v}[\theta](t) = \beta(t)\sin\theta + \dot{\lambda}(t)$ of
`(evolutoidCurve γ ν θ lam, evolutoidNormal ν θ)`. -/
theorem legendreBeta_evolutoid {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : ContDiffOn ℝ ∞ lam I) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) t =
      legendreBeta I γ ν t * Real.sin θ + derivWithin lam I t := by
  rw [evolutoidCurve_eq_bertrandMateCurve, evolutoidNormal_eq_bertrandMateNormal,
    legendreBeta_bertrandMate hI hIn h contDiffOn_const hlam ht]; simp

/-- **Legendre property and curvature of a $\theta$-evolutoid**: `(evolutoidCurve γ ν θ lam,
evolutoidNormal ν θ)` is a Legendre curve on `I` with curvature
$(\ell, \beta\sin\theta + \dot{\lambda})$. -/
theorem curvature_evolutoid {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsEvolutoidParamOn I γ ν θ lam) :
    IsLegendreCurveOn I (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) ∧
      (∀ t ∈ I, legendreL I (evolutoidNormal ν θ) t = legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) t =
        legendreBeta I γ ν t * Real.sin θ + derivWithin lam I t :=
  ⟨isLegendreCurveOn_evolutoid hI hIn h hlam,
    fun _ ht ↦ legendreL_evolutoidNormal hI hIn ht,
    fun _ ht ↦ legendreBeta_evolutoid hI hIn h hlam.1 ht⟩

/-- Parameter condition for a $\tau$-involutoid of `(γ, ν)` on `I`: `lam` is smooth on `I` and
$(\beta(t) + \dot{\lambda}(t))\cos\tau - \lambda(t)\ell(t)\sin\tau = 0$ for all $t \in I$. -/
def IsInvolutoidParamOn (I : Set ℝ) (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, (legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ -
    lam t * legendreL I ν t * Real.sin τ = 0
theorem isInvolutoidParamOn_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    IsInvolutoidParamOn I γ ν τ lam = (ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, (legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ -
        lam t * legendreL I ν t * Real.sin τ = 0) := rfl
@[simp, grind =] theorem isInvolutoidParamOn_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    IsInvolutoidParamOn I γ ν τ lam ↔ ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, (legendreBeta I γ ν t + derivWithin lam I t) * Real.cos τ -
        lam t * legendreL I ν t * Real.sin τ = 0 := Iff.rfl

/-- Base curve $\mathcal{I}nv[\tau](\gamma, \nu)(t) = \gamma(t) + \lambda(t)\,\mu(t)$ of a
$\tau$-involutoid. -/
noncomputable def involutoidCurve (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) (t : ℝ) : ℝ² :=
  γ t + lam t • legendreMu ν t
theorem involutoidCurve_def (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    involutoidCurve γ ν lam = fun t ↦ γ t + lam t • legendreMu ν t := rfl
@[simp, grind =] theorem involutoidCurve_apply (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) (t : ℝ) :
    involutoidCurve γ ν lam t = γ t + lam t • legendreMu ν t := rfl

/-- Identification of `involutoidCurve γ ν lam` with
`bertrandMateCurve γ ν (fun _ ↦ Real.pi / 2) lam`. -/
theorem involutoidCurve_eq_bertrandMateCurve (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    involutoidCurve γ ν lam = bertrandMateCurve γ ν (fun _ ↦ Real.pi / 2) lam := by
  ext t i; simp [legendreMu_def]

/-- Unit normal vector field $\nu_{\mathcal{I}nv}[\tau](\gamma, \nu)(t) =
\sin\tau\,\nu(t) + \cos\tau\,\mu(t)$ of a $\tau$-involutoid. -/
noncomputable def involutoidNormal (ν : ℝ → ℝ²) (τ : ℝ) (t : ℝ) : ℝ² :=
  Real.sin τ • ν t + Real.cos τ • legendreMu ν t
theorem involutoidNormal_def (ν : ℝ → ℝ²) (τ : ℝ) :
    involutoidNormal ν τ = fun t ↦ Real.sin τ • ν t + Real.cos τ • legendreMu ν t := rfl
@[simp, grind =] theorem involutoidNormal_apply (ν : ℝ → ℝ²) (τ : ℝ) (t : ℝ) :
    involutoidNormal ν τ t = Real.sin τ • ν t + Real.cos τ • legendreMu ν t := rfl

/-- Identification of `involutoidNormal ν τ` with
`bertrandMateNormal ν (fun _ ↦ Real.pi / 2) (fun _ ↦ τ)`. -/
theorem involutoidNormal_eq_bertrandMateNormal (ν : ℝ → ℝ²) (τ : ℝ) :
    involutoidNormal ν τ = bertrandMateNormal ν (fun _ ↦ Real.pi / 2) (fun _ ↦ τ) := by
  ext t i; simp [planarRot_apply, legendreMu_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- A plane curve `γBar` is a $\tau$-involutoid of `(γ, ν)` on `I` if there exists `lam`
satisfying `IsInvolutoidParamOn I γ ν τ lam` with `γBar t = involutoidCurve γ ν lam t` on `I`. -/
def IsLegendreInvolutoidOn (I : Set ℝ) (γ ν γBar : ℝ → ℝ²) (τ : ℝ) : Prop :=
  ∃ lam, IsInvolutoidParamOn I γ ν τ lam ∧ ∀ t ∈ I, γBar t = involutoidCurve γ ν lam t
theorem isLegendreInvolutoidOn_def (I : Set ℝ) (γ ν γBar : ℝ → ℝ²) (τ : ℝ) :
    IsLegendreInvolutoidOn I γ ν γBar τ = (∃ lam, IsInvolutoidParamOn I γ ν τ lam ∧
      ∀ t ∈ I, γBar t = involutoidCurve γ ν lam t) := rfl
@[simp, grind =] theorem isLegendreInvolutoidOn_iff (I : Set ℝ) (γ ν γBar : ℝ → ℝ²) (τ : ℝ) :
    IsLegendreInvolutoidOn I γ ν γBar τ ↔ ∃ lam, IsInvolutoidParamOn I γ ν τ lam ∧
      ∀ t ∈ I, γBar t = involutoidCurve γ ν lam t := Iff.rfl

/-- Every $\tau$-involutoid `(involutoidCurve γ ν lam, involutoidNormal ν τ)` of `(γ, ν)` on `I`
is a Legendre curve. -/
theorem isLegendreCurveOn_involutoid {I : Set ℝ} {γ ν : ℝ → ℝ²} {τ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsInvolutoidParamOn I γ ν τ lam) :
    IsLegendreCurveOn I (involutoidCurve γ ν lam) (involutoidNormal ν τ) := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [involutoidCurve_eq_bertrandMateCurve, involutoidNormal_eq_bertrandMateNormal]
  refine (isLegendreCurveOn_bertrandMate hI hIn h contDiffOn_const contDiffOn_const hlam.1).mpr
    fun t ht ↦ ?_
  rw [bertrandLegendreExpr_pi_div_two_const γ ν τ lam (hIu t ht), hlam.2 t ht]

/-- Any curve `γBar` satisfying `IsLegendreInvolutoidOn I γ ν γBar τ` pairs with
`involutoidNormal ν τ` to form a Legendre curve on `I`. -/
theorem IsLegendreInvolutoidOn.isLegendreCurveOn {I : Set ℝ} {γ ν γBar : ℝ → ℝ²} {τ : ℝ}
    (hInv : IsLegendreInvolutoidOn I γ ν γBar τ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (h : IsLegendreCurveOn I γ ν) : IsLegendreCurveOn I γBar (involutoidNormal ν τ) := by
  obtain ⟨lam, hlam, heq⟩ := hInv
  have hleg := isLegendreCurveOn_involutoid hI hIn h hlam
  refine (isLegendreCurveOn_iff _ _ _).mpr
    ⟨hleg.contDiffOn_curve.congr heq, hleg.contDiffOn_normal,
      fun t ht ↦ hleg.norm_normal ht, fun t ht ↦ ?_⟩
  rw [derivWithin_congr heq (heq t ht)]; exact hleg.inner_derivWithin_normal ht

/-- First Legendre curvature component $\ell_{\mathcal{I}nv}[\tau](t) = \ell(t)$ of
`involutoidNormal ν τ`. -/
theorem legendreL_involutoidNormal {I : Set ℝ} {ν : ℝ → ℝ²} {τ : ℝ} (hI : Convex ℝ I)
    (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    legendreL I (involutoidNormal ν τ) t = legendreL I ν t := by
  rw [involutoidNormal_eq_bertrandMateNormal, bertrandMateNormal_def]
  exact legendreL_planarRot_const I ν (Real.pi / 2 - τ)
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Second Legendre curvature component
$\beta_{\mathcal{I}nv}[\tau](t) = \lambda(t)\ell(t)\cos\tau + (\beta(t) + \dot{\lambda}(t))\sin\tau$
of `(involutoidCurve γ ν lam, involutoidNormal ν τ)`. -/
theorem legendreBeta_involutoid {I : Set ℝ} {γ ν : ℝ → ℝ²} {τ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : ContDiffOn ℝ ∞ lam I) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I (involutoidCurve γ ν lam) (involutoidNormal ν τ) t =
      lam t * legendreL I ν t * Real.cos τ +
        (legendreBeta I γ ν t + derivWithin lam I t) * Real.sin τ := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn t ht
  rw [involutoidCurve_eq_bertrandMateCurve, involutoidNormal_eq_bertrandMateNormal,
    legendreBeta_bertrandMate hI hIn h contDiffOn_const hlam ht,
    (hasDerivWithinAt_const t I (Real.pi / 2)).derivWithin hIu]; simp

/-- **Legendre property and curvature of a $\tau$-involutoid**: `(involutoidCurve γ ν lam,
involutoidNormal ν τ)` is a Legendre curve on `I` with curvature
$(\ell, \lambda\ell\cos\tau + (\beta + \dot{\lambda})\sin\tau)$. -/
theorem curvature_involutoid {I : Set ℝ} {γ ν : ℝ → ℝ²} {τ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsInvolutoidParamOn I γ ν τ lam) :
    IsLegendreCurveOn I (involutoidCurve γ ν lam) (involutoidNormal ν τ) ∧
      (∀ t ∈ I, legendreL I (involutoidNormal ν τ) t = legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I (involutoidCurve γ ν lam) (involutoidNormal ν τ) t =
        lam t * legendreL I ν t * Real.cos τ +
          (legendreBeta I γ ν t + derivWithin lam I t) * Real.sin τ :=
  ⟨isLegendreCurveOn_involutoid hI hIn h hlam,
    fun _ ht ↦ legendreL_involutoidNormal hI hIn ht,
    fun _ ht ↦ legendreBeta_involutoid hI hIn h hlam.1 ht⟩

/-! ### 4. Inflection-point invariance, endpoint specializations, and singular-point witness -/

/-- Inflection points are preserved by $\theta$-evolutoid normals on any nontrivial convex set
`I`. -/
theorem isLegendreInflectionAt_evolutoidNormal_iff {I : Set ℝ} {ν : ℝ → ℝ²} {θ : ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    IsLegendreInflectionAt I (evolutoidNormal ν θ) t₀ ↔ IsLegendreInflectionAt I ν t₀ := by
  rw [isLegendreInflectionAt_iff, isLegendreInflectionAt_iff,
    legendreL_evolutoidNormal hI hIn ht₀]

/-- Inflection points are preserved by $\tau$-involutoid normals on any nontrivial convex set
`I`. -/
theorem isLegendreInflectionAt_involutoidNormal_iff {I : Set ℝ} {ν : ℝ → ℝ²} {τ : ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    IsLegendreInflectionAt I (involutoidNormal ν τ) t₀ ↔ IsLegendreInflectionAt I ν t₀ := by
  rw [isLegendreInflectionAt_iff, isLegendreInflectionAt_iff,
    legendreL_involutoidNormal hI hIn ht₀]

/-- At `θ = 0`, `IsEvolutoidParamOn` reduces to `legendreBeta I γ ν t + lam t * legendreL I ν t = 0`
on `I`. -/
theorem isEvolutoidParamOn_zero_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    IsEvolutoidParamOn I γ ν 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + lam t * legendreL I ν t = 0 := by
  simp [isEvolutoidParamOn_iff]

/-- At `θ = 0`, `evolutoidCurve γ ν 0 lam` reduces to the evolute curve `γ t + lam t • ν t`. -/
theorem evolutoidCurve_zero_apply (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) (t : ℝ) :
    evolutoidCurve γ ν 0 lam t = γ t + lam t • ν t := by simp

/-- At `θ = π / 2`, when `legendreL I ν` satisfies `IsNotIdenticallyZeroOn I`, any $\pi/2$-evolutoid
parameter `lam` vanishes identically on `I` and `evolutoidCurve γ ν (π / 2) lam` coincides with
`γ` on `I`. -/
theorem eq_zero_and_evolutoidCurve_pi_div_two_eq {I : Set ℝ} {γ ν : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hL : IsNotIdenticallyZeroOn I (legendreL I ν))
    (hlam : IsEvolutoidParamOn I γ ν (Real.pi / 2) lam) :
    ∀ t ∈ I, lam t = 0 ∧ evolutoidCurve γ ν (Real.pi / 2) lam t = γ t := by
  have hzero : ∀ t ∈ I, lam t = 0 :=
    hL.eq_zero_of_continuousOn_mul_eq_zero hlam.1.continuousOn fun t ht ↦ by
      have h := hlam.2 t ht
      simp only [Real.cos_pi_div_two, mul_zero, zero_add] at h
      rwa [mul_comm] at h
  exact fun t ht ↦ ⟨hzero t ht, by simp [hzero t ht]⟩

/-- At `τ = 0`, `IsInvolutoidParamOn` reduces to `legendreBeta I γ ν t + derivWithin lam I t = 0`
on `I`. -/
theorem isInvolutoidParamOn_zero_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    IsInvolutoidParamOn I γ ν 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t = 0 := by
  simp [isInvolutoidParamOn_iff]

/-- At `τ = 0`, `involutoidNormal ν 0` reduces to `legendreMu ν`. -/
theorem involutoidNormal_zero_apply (ν : ℝ → ℝ²) (t : ℝ) :
    involutoidNormal ν 0 t = legendreMu ν t := by simp

/-- At `τ = π / 2`, when `legendreL I ν` satisfies `IsNotIdenticallyZeroOn I`, any
$\pi/2$-involutoid parameter `lam` vanishes identically on `I` and `involutoidCurve γ ν lam`
coincides with `γ` on `I`. -/
theorem eq_zero_and_involutoidCurve_eq_of_pi_div_two {I : Set ℝ} {γ ν : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hL : IsNotIdenticallyZeroOn I (legendreL I ν))
    (hlam : IsInvolutoidParamOn I γ ν (Real.pi / 2) lam) :
    ∀ t ∈ I, lam t = 0 ∧ involutoidCurve γ ν lam t = γ t := by
  have hzero : ∀ t ∈ I, lam t = 0 :=
    hL.eq_zero_of_continuousOn_mul_eq_zero hlam.1.continuousOn fun t ht ↦ by
      have h := hlam.2 t ht
      simp only [Real.cos_pi_div_two, mul_zero, zero_sub, Real.sin_pi_div_two, mul_one,
        neg_eq_zero] at h
      rwa [mul_comm] at h
  exact fun t ht ↦ ⟨hzero t ht, by simp [hzero t ht]⟩

/-- Concrete witness on the unit circle showing that `IsInvolutoidParamOn` is inhabited and that
singular points are **not** preserved under involutoids: `unitCircle` is regular on `univ`, while
its `0`-involutoid with `lam t = -t` is `circleInvolute`, which fails to be regular on `univ`. -/
theorem involutoidCurve_unitCircle_eq_circleInvolute :
    IsInvolutoidParamOn univ unitCircle unitCircle 0 (fun t ↦ -t) ∧
      involutoidCurve unitCircle unitCircle (fun t ↦ -t) = circleInvolute ∧
      IsRegularPlaneCurveOn univ unitCircle ∧
      ¬ IsRegularPlaneCurveOn univ circleInvolute := by
  refine ⟨⟨contDiffOn_id.neg, fun t _ ↦ ?_⟩, ?_, isRegularPlaneCurveOn_unitCircle.1,
    isLegendreCurveOn_circleInvolute_and_not_regular.1⟩
  · have hd : derivWithin (fun s : ℝ ↦ -s) univ t = -1 := by
      rw [derivWithin_univ]; exact (hasDerivAt_id t).neg.deriv
    simp [isLegendreCurveOn_unitCircle.2.2.1 t, hd]
  · ext t i; simp [circleInvolute_def, legendreMu_def, neg_smul, sub_eq_add_neg]

/-! ### 5. $N[\theta]$ and $T[\tau]$ associated Legendre curves and their curvatures -/

/-- Parameter condition for the $N[\theta]$ correspondence of `(γ, ν)` on `I`: `lam` is smooth on
`I` and $\beta(t) + \dot{\lambda}(t)\sin\theta + \lambda(t)\ell(t)\cos\theta = 0$ on `I`. -/
def IsNCurveParamOn (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t * Real.sin θ +
    lam t * legendreL I ν t * Real.cos θ = 0
theorem isNCurveParamOn_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    IsNCurveParamOn I γ ν θ lam = (ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t * Real.sin θ +
        lam t * legendreL I ν t * Real.cos θ = 0) := rfl
@[simp, grind =] theorem isNCurveParamOn_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    IsNCurveParamOn I γ ν θ lam ↔ ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t * Real.sin θ +
        lam t * legendreL I ν t * Real.cos θ = 0 := Iff.rfl

/-- Base curve $N[\theta](\gamma, \nu)(t) = \gamma(t) +
\lambda(t)(\cos\theta\,\nu(t) + \sin\theta\,\mu(t))$ of the $N[\theta]$ correspondence. -/
noncomputable def nCurve (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ² :=
  γ t + lam t • (Real.cos θ • ν t + Real.sin θ • legendreMu ν t)
theorem nCurve_def (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    nCurve γ ν θ lam =
      fun t ↦ γ t + lam t • (Real.cos θ • ν t + Real.sin θ • legendreMu ν t) := rfl
@[simp, grind =] theorem nCurve_apply (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    nCurve γ ν θ lam t = γ t + lam t • (Real.cos θ • ν t + Real.sin θ • legendreMu ν t) := rfl

/-- Identification of `nCurve γ ν θ lam` with `bertrandMateCurve γ ν (fun _ ↦ θ) lam`. -/
theorem nCurve_eq_bertrandMateCurve (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    nCurve γ ν θ lam = bertrandMateCurve γ ν (fun _ ↦ θ) lam := by
  ext t i; simp [planarRot_apply, legendreMu_def]

/-- Unit normal vector field $\nu_N[\theta](\gamma, \nu)(t) = -\mu(t)$ of the $N[\theta]$
correspondence. -/
noncomputable def nCurveNormal (ν : ℝ → ℝ²) (t : ℝ) : ℝ² := -legendreMu ν t
theorem nCurveNormal_def (ν : ℝ → ℝ²) : nCurveNormal ν = fun t ↦ -legendreMu ν t := rfl
@[simp, grind =] theorem nCurveNormal_apply (ν : ℝ → ℝ²) (t : ℝ) :
    nCurveNormal ν t = -legendreMu ν t := rfl

/-- Identification of `nCurveNormal ν` with `bertrandMateNormal ν (fun _ ↦ θ)
(fun _ ↦ θ + Real.pi / 2)` for any constant `θ : ℝ`. -/
theorem nCurveNormal_eq_bertrandMateNormal (ν : ℝ → ℝ²) (θ : ℝ) :
    nCurveNormal ν = bertrandMateNormal ν (fun _ ↦ θ) (fun _ ↦ θ + Real.pi / 2) := by
  ext t i
  have hsub : θ - (θ + Real.pi / 2) = -(Real.pi / 2) := by ring
  simp [bertrandMateNormal_apply, hsub, legendreMu_def]

/-- Every $N[\theta]$ pair `(nCurve γ ν θ lam, nCurveNormal ν)` of `(γ, ν)` on `I` is a Legendre
curve. -/
theorem isLegendreCurveOn_nCurve {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsNCurveParamOn I γ ν θ lam) :
    IsLegendreCurveOn I (nCurve γ ν θ lam) (nCurveNormal ν) := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [nCurve_eq_bertrandMateCurve, nCurveNormal_eq_bertrandMateNormal ν θ]
  refine (isLegendreCurveOn_bertrandMate hI hIn h contDiffOn_const contDiffOn_const hlam.1).mpr
    fun t ht ↦ ?_
  rw [bertrandLegendreExpr_const_add_pi_div_two γ ν θ lam (hIu t ht), hlam.2 t ht, neg_zero]

/-- First Legendre curvature component $\ell_N[\theta](t) = \ell(t)$ of `nCurveNormal ν`. -/
theorem legendreL_nCurveNormal {I : Set ℝ} {ν : ℝ → ℝ²} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) : legendreL I (nCurveNormal ν) t = legendreL I ν t := by
  rw [nCurveNormal_eq_bertrandMateNormal ν 0, bertrandMateNormal_def]
  exact legendreL_planarRot_const I ν (0 - (0 + Real.pi / 2))
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Second Legendre curvature component
$\beta_N[\theta](t) = -\lambda(t)\ell(t)\sin\theta + \dot{\lambda}(t)\cos\theta$ of
`(nCurve γ ν θ lam, nCurveNormal ν)`. -/
theorem legendreBeta_nCurve {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : ContDiffOn ℝ ∞ lam I) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I (nCurve γ ν θ lam) (nCurveNormal ν) t =
      -lam t * legendreL I ν t * Real.sin θ + derivWithin lam I t * Real.cos θ := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn t ht
  rw [nCurve_eq_bertrandMateCurve, nCurveNormal_eq_bertrandMateNormal ν θ,
    legendreBeta_bertrandMate hI hIn h contDiffOn_const hlam ht,
    (hasDerivWithinAt_const t I θ).derivWithin hIu,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring

/-- **Legendre property and curvature of the $N[\theta]$ curve**: `(nCurve γ ν θ lam,
nCurveNormal ν)` is a Legendre curve on `I` with curvature
$(\ell, -\lambda\ell\sin\theta + \dot{\lambda}\cos\theta)$. -/
theorem curvature_nCurve {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsNCurveParamOn I γ ν θ lam) :
    IsLegendreCurveOn I (nCurve γ ν θ lam) (nCurveNormal ν) ∧
      (∀ t ∈ I, legendreL I (nCurveNormal ν) t = legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I (nCurve γ ν θ lam) (nCurveNormal ν) t =
        -lam t * legendreL I ν t * Real.sin θ + derivWithin lam I t * Real.cos θ :=
  ⟨isLegendreCurveOn_nCurve hI hIn h hlam,
    fun _ ht ↦ legendreL_nCurveNormal hI hIn ht,
    fun _ ht ↦ legendreBeta_nCurve hI hIn h hlam.1 ht⟩

/-- At `θ = 0`, `IsNCurveParamOn` reduces to
`legendreBeta I γ ν t + lam t * legendreL I ν t = 0`. -/
theorem isNCurveParamOn_zero_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    IsNCurveParamOn I γ ν 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + lam t * legendreL I ν t = 0 := by
  simp [isNCurveParamOn_iff]

/-- At `θ = 0`, `nCurve γ ν 0 lam` coincides with the evolute curve `evolutoidCurve γ ν 0 lam`. -/
theorem nCurve_zero_eq_evolutoidCurve (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    nCurve γ ν 0 lam = evolutoidCurve γ ν 0 lam := rfl

/-- At `θ = π / 2`, `IsNCurveParamOn` reduces to
`legendreBeta I γ ν t + derivWithin lam I t = 0`. -/
theorem isNCurveParamOn_pi_div_two_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    IsNCurveParamOn I γ ν (Real.pi / 2) lam ↔
      ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t = 0 := by
  simp [isNCurveParamOn_iff]

/-- At `θ = π / 2`, `nCurve γ ν (π / 2) lam` coincides with `involutoidCurve γ ν lam`. -/
theorem nCurve_pi_div_two_eq_involutoidCurve (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    nCurve γ ν (Real.pi / 2) lam = involutoidCurve γ ν lam := by ext t i; simp

/-- Parameter condition for the $T[\tau]$ correspondence of `(γ, ν)` on `I`: `lam` is smooth on `I`
and $\beta(t) + \dot{\lambda}(t)\cos\tau - \lambda(t)\ell(t)\sin\tau = 0$ on `I`. -/
def IsTCurveParamOn (I : Set ℝ) (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t * Real.cos τ -
    lam t * legendreL I ν t * Real.sin τ = 0
theorem isTCurveParamOn_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    IsTCurveParamOn I γ ν τ lam = (ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t * Real.cos τ -
        lam t * legendreL I ν t * Real.sin τ = 0) := rfl
@[simp, grind =] theorem isTCurveParamOn_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    IsTCurveParamOn I γ ν τ lam ↔ ContDiffOn ℝ ∞ lam I ∧
      ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t * Real.cos τ -
        lam t * legendreL I ν t * Real.sin τ = 0 := Iff.rfl

/-- Base curve $T[\tau](\gamma, \nu)(t) = \gamma(t) +
\lambda(t)(\cos\tau\,\mu(t) - \sin\tau\,\nu(t))$ of the $T[\tau]$ correspondence. -/
noncomputable def tCurve (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ² :=
  γ t + lam t • (Real.cos τ • legendreMu ν t - Real.sin τ • ν t)
theorem tCurve_def (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    tCurve γ ν τ lam =
      fun t ↦ γ t + lam t • (Real.cos τ • legendreMu ν t - Real.sin τ • ν t) := rfl
@[simp, grind =] theorem tCurve_apply (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    tCurve γ ν τ lam t = γ t + lam t • (Real.cos τ • legendreMu ν t - Real.sin τ • ν t) := rfl

/-- Identification of `tCurve γ ν τ lam` with `bertrandMateCurve γ ν (fun _ ↦ τ + Real.pi / 2)
lam`. -/
theorem tCurve_eq_bertrandMateCurve (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    tCurve γ ν τ lam = bertrandMateCurve γ ν (fun _ ↦ τ + Real.pi / 2) lam := by
  ext t i
  simp only [tCurve_apply, bertrandMateCurve_apply, planarRot_apply, legendreMu_def,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Unit normal vector field $\nu_T[\tau](\gamma, \nu)(t) = \mu(t)$ of the $T[\tau]$
correspondence. -/
noncomputable def tCurveNormal (ν : ℝ → ℝ²) (t : ℝ) : ℝ² := legendreMu ν t
theorem tCurveNormal_def (ν : ℝ → ℝ²) : tCurveNormal ν = legendreMu ν := rfl
@[simp, grind =] theorem tCurveNormal_apply (ν : ℝ → ℝ²) (t : ℝ) :
    tCurveNormal ν t = legendreMu ν t := rfl

/-- Identification of `tCurveNormal ν` with `bertrandMateNormal ν (fun _ ↦ τ + Real.pi / 2)
(fun _ ↦ τ)` for any constant `τ : ℝ`. -/
theorem tCurveNormal_eq_bertrandMateNormal (ν : ℝ → ℝ²) (τ : ℝ) :
    tCurveNormal ν = bertrandMateNormal ν (fun _ ↦ τ + Real.pi / 2) (fun _ ↦ τ) := by
  ext t i; simp [legendreMu_def]

/-- Every $T[\tau]$ pair `(tCurve γ ν τ lam, tCurveNormal ν)` of `(γ, ν)` on `I` is a Legendre
curve. -/
theorem isLegendreCurveOn_tCurve {I : Set ℝ} {γ ν : ℝ → ℝ²} {τ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsTCurveParamOn I γ ν τ lam) :
    IsLegendreCurveOn I (tCurve γ ν τ lam) (tCurveNormal ν) := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [tCurve_eq_bertrandMateCurve, tCurveNormal_eq_bertrandMateNormal ν τ]
  refine (isLegendreCurveOn_bertrandMate hI hIn h contDiffOn_const contDiffOn_const hlam.1).mpr
    fun t ht ↦ ?_
  rw [bertrandLegendreExpr_add_pi_div_two_const γ ν τ lam (hIu t ht), hlam.2 t ht]

/-- First Legendre curvature component $\ell_T[\tau](t) = \ell(t)$ of `tCurveNormal ν`. -/
theorem legendreL_tCurveNormal {I : Set ℝ} {ν : ℝ → ℝ²} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) : legendreL I (tCurveNormal ν) t = legendreL I ν t := by
  rw [tCurveNormal_eq_bertrandMateNormal ν 0, bertrandMateNormal_def]
  exact legendreL_planarRot_const I ν (0 + Real.pi / 2 - 0)
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Second Legendre curvature component
$\beta_T[\tau](t) = \lambda(t)\ell(t)\cos\tau + \dot{\lambda}(t)\sin\tau$ of `(tCurve γ ν τ lam,
tCurveNormal ν)`. -/
theorem legendreBeta_tCurve {I : Set ℝ} {γ ν : ℝ → ℝ²} {τ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : ContDiffOn ℝ ∞ lam I) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I (tCurve γ ν τ lam) (tCurveNormal ν) t =
      lam t * legendreL I ν t * Real.cos τ + derivWithin lam I t * Real.sin τ := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn t ht
  rw [tCurve_eq_bertrandMateCurve, tCurveNormal_eq_bertrandMateNormal ν τ,
    legendreBeta_bertrandMate hI hIn h contDiffOn_const hlam ht,
    (hasDerivWithinAt_const t I (τ + Real.pi / 2)).derivWithin hIu,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring

/-- **Legendre property and curvature of the $T[\tau]$ curve**: `(tCurve γ ν τ lam, tCurveNormal ν)`
is a Legendre curve on `I` with curvature $(\ell, \lambda\ell\cos\tau + \dot{\lambda}\sin\tau)$. -/
theorem curvature_tCurve {I : Set ℝ} {γ ν : ℝ → ℝ²} {τ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hlam : IsTCurveParamOn I γ ν τ lam) :
    IsLegendreCurveOn I (tCurve γ ν τ lam) (tCurveNormal ν) ∧
      (∀ t ∈ I, legendreL I (tCurveNormal ν) t = legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I (tCurve γ ν τ lam) (tCurveNormal ν) t =
        lam t * legendreL I ν t * Real.cos τ + derivWithin lam I t * Real.sin τ :=
  ⟨isLegendreCurveOn_tCurve hI hIn h hlam,
    fun _ ht ↦ legendreL_tCurveNormal hI hIn ht,
    fun _ ht ↦ legendreBeta_tCurve hI hIn h hlam.1 ht⟩

/-- At `τ = 0`, `IsTCurveParamOn` reduces to `legendreBeta I γ ν t + derivWithin lam I t = 0`. -/
theorem isTCurveParamOn_zero_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    IsTCurveParamOn I γ ν 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + derivWithin lam I t = 0 := by
  simp [isTCurveParamOn_iff]

/-- At `τ = 0`, `tCurve γ ν 0 lam` coincides with `involutoidCurve γ ν lam`. -/
theorem tCurve_zero_eq_involutoidCurve (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    tCurve γ ν 0 lam = involutoidCurve γ ν lam := by ext t i; simp

/-- At `τ = -(π / 2)`, `IsTCurveParamOn` reduces to
`legendreBeta I γ ν t + lam t * legendreL I ν t = 0`. -/
theorem isTCurveParamOn_neg_pi_div_two_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    IsTCurveParamOn I γ ν (-(Real.pi / 2)) lam ↔
      ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, legendreBeta I γ ν t + lam t * legendreL I ν t = 0 := by
  simp [isTCurveParamOn_iff]

/-- At `τ = -(π / 2)`, `tCurve γ ν (-(π / 2)) lam` coincides with `evolutoidCurve γ ν 0 lam`. -/
theorem tCurve_neg_pi_div_two_eq_evolutoidCurve (γ ν : ℝ → ℝ²) (lam : ℝ → ℝ) :
    tCurve γ ν (-(Real.pi / 2)) lam = evolutoidCurve γ ν 0 lam := by ext t i; simp

end Papers.arxiv_2604_07905
