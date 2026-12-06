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
public import Papers.arxiv_2604_07905.AssociatedCurves
public import Papers.arxiv_2604_07905.BertrandLegendre

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inverse Operations and Quotient Bijections for Bertrand Legendre Curves

Formalizes the operator calculus, composition and inverse laws, associated-curve dualities, and
quotient-space bijection for Bertrand Legendre curves in the unit tangent bundle
$\mathbb{R}^2 \times S^1$ over `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

1. **Set of Legendre curves and Bertrand Legendre operator**: defines `legendreCurveSet I`
   ($L(I, \mathbb{R}^2 \times S^1)$) and `bertrandLegendreOp θ τ lam` ($L[\theta, \tau]$), proves
   preservation of `legendreCurveSet I` under `bertrandLegendreExpr = 0`, transfers the Legendre
   curvature formulas $(\overline{\ell}, \overline{\beta})$, and establishes the exact algebraic
   composition law `bertrandLegendreOp_comp` and involutive inverse `bertrandLegendreOp_inv`.
2. **Composition of Bertrand Legendre mates**: proves vanishing-sum curve recovery
   `eq_on_of_areLegendreMatesWithOn_add_eq_zero` and dense-support transitivity
   `areLegendreMatesWithOn_trans` / `areLegendreMatesOn_trans`, together with fixed-angle
   specializations recovering equality of unit normals when the outer frame angles coincide.
3. **Inverse relation, literal-wording vacuity counterexample, and repaired composition**: proves
   symmetry and operator inversion along Bertrand Legendre mates, refutes the literal reuse of
   $(\gamma, \nu)$ as the target of the second mate relation when $\lambda + \overline{\lambda}
   \not\equiv 0$ (`not_isNotIdenticallyZeroOn_add_of_mutual_mates` and
   `inverse_relation_literal_vacuity_counterexample`), proves the repaired operator-composition
   mate theorem `areAngleLegendreMatesWithOn_bertrandLegendreOp_comp` (and its direction-field and
   three-curve forms), and exhibits a concrete non-vacuous witness on `(unitCircle, unitCircle)`.
4. **Duality of evolutoids, involutoids, $N[\theta]$, and $T[\theta]$**: establishes the four
   mutually inverse constant-angle operator pairs and their repaired non-zero-sum mate
   compositions.
5. **Domain subset $L_S[\theta, \tau]$, relaxed mate equivalence, and quotient bijection**:
   defines `bertrandDomainSet I θ τ`, the relaxed mate relation `AreRelaxedAngleMatesWithOn` /
   `AreRelaxedAngleMatesOn` (admitting $\lambda = 0$), `legendreCurveSetoid`, and
   `bertrandDomainSetoid`, proves domain saturation under `λ - λ̃`, proves unique quotient-image
   existence (`existsUnique_bertrandQuotient_image`) and parameter-independent evaluation of
   `bertrandToQuotientMap`, lifts to `bertrandQuotientMap`, proves mutual inversion and
   `bijective_bertrandQuotientMap`, bundles `bertrandQuotientEquiv`, and verifies non-vacuity and
   non-singleton equivalence classes on `(unitCircle, unitCircle)` and `circleInvolute`.

## Main declarations

* `Papers.arxiv_2604_07905.legendreCurveSet`, `bertrandLegendreOp`,
  `bertrandLegendreOp_mem_legendreCurveSet`, `curvature_bertrandLegendreOp`,
  `bertrandLegendreOp_comp`, `bertrandLegendreOp_inv`.
* `Papers.arxiv_2604_07905.eq_on_of_areLegendreMatesWithOn_add_eq_zero`,
  `areLegendreMatesWithOn_trans`, `areLegendreMatesOn_trans`,
  `eq_on_of_areAngleLegendreMatesWithOn_add_eq_zero`, `areAngleLegendreMatesWithOn_trans`.
* `Papers.arxiv_2604_07905.bertrandLegendreOp_eq_on_of_areAngleLegendreMatesWithOn`,
  `add_eq_zero_of_mutual_mates`, `not_isNotIdenticallyZeroOn_add_of_mutual_mates`,
  `inverse_relation_literal_vacuity_counterexample`,
  `areAngleLegendreMatesWithOn_bertrandLegendreOp_comp`,
  `areLegendreMatesWithOn_bertrandLegendreOp_comp`,
  `areAngleLegendreMatesWithOn_unitCircle_comp_witness`.
* `Papers.arxiv_2604_07905.evolutoid_involutoid_inverse`, `evolutoid_involutoid_mates_comp`,
  `involutoid_evolutoid_inverse`, `involutoid_evolutoid_mates_comp`,
  `nCurve_tCurve_inverse`, `nCurve_tCurve_mates_comp`,
  `tCurve_nCurve_inverse`, `tCurve_nCurve_mates_comp`.
* `Papers.arxiv_2604_07905.bertrandDomainSet`, `AreRelaxedAngleMatesWithOn`,
  `AreRelaxedAngleMatesOn`, `legendreCurveSetoid`, `bertrandDomainSetoid`,
  `mem_bertrandDomainSet_of_areRelaxedAngleMatesOn`, `bertrandLegendreOp_mem_bertrandDomainSet`,
  `existsUnique_bertrandQuotient_image`, `bertrandToQuotientMap`, `bertrandToQuotientMap_eq_mk`,
  `bertrandQuotientMap`, `bertrandQuotientMap_comp_inv`, `bijective_bertrandQuotientMap`,
  `bertrandQuotientEquiv`, `unitCircle_bertrandQuotient_nonvacuity`.

## Source correspondence

* `arXiv:2604.07905v1` (`Nakatsuyama-Takahashi-arXiv.tex`,
  Section 4, lines 745–966):
  - Set $L(I, \mathbb{R}^2 \times S^1)$ and operator $L[\mathbf{v}, \overline{\mathbf{w}}] =
    L[\theta, \tau]$ (lines 745–767): `legendreCurveSet`, `bertrandLegendreOp`,
    `bertrandLegendreOp_mem_legendreCurveSet`, `curvature_bertrandLegendreOp`.
  - `\label{relation}` (Lemma 4.12 `(1)` and `(2)`, lines 771–791):
    `eq_on_of_areLegendreMatesWithOn_add_eq_zero`, `areLegendreMatesWithOn_trans`,
    `areLegendreMatesOn_trans`, `eq_on_of_areAngleLegendreMatesWithOn_add_eq_zero`,
    `areAngleLegendreMatesWithOn_trans`.
  - `\label{inverse-relation}` (Theorem 4.13 `(1)` and `(2)`, lines 795–827):
    `bertrandLegendreOp_inv`, `bertrandLegendreOp_eq_on_of_areAngleLegendreMatesWithOn`,
    `areAngleLegendreMatesWithOn_bertrandLegendreOp_comp`,
    `areLegendreMatesWithOn_bertrandLegendreOp_comp`,
    `areAngleLegendreMatesWithOn_comp_of_mates`.
  - `\label{evolutoid-involutoid-inverse}` (Corollary 4.14 `(1)`–`(4)`, lines 831–898):
    `evolutoid_involutoid_inverse`, `evolutoid_involutoid_mates_comp`,
    `involutoid_evolutoid_inverse`, `involutoid_evolutoid_mates_comp`,
    `nCurve_tCurve_inverse`, `nCurve_tCurve_mates_comp`,
    `tCurve_nCurve_inverse`, `tCurve_nCurve_mates_comp`.
  - Subset $L_S[\theta, \tau]$, relaxed equivalence $\sim[\mathbf{u}, \overline{\mathbf{u}}]$, and
    `\label{bijective}` (Theorem 4.15 `(1)` and `(2)`, lines 901–965):
    `bertrandDomainSet`, `AreRelaxedAngleMatesWithOn`, `AreRelaxedAngleMatesOn`,
    `legendreCurveSetoid`, `bertrandDomainSetoid`,
    `mem_bertrandDomainSet_of_areRelaxedAngleMatesOn`, `existsUnique_bertrandQuotient_image`,
    `bertrandToQuotientMap`, `bertrandQuotientMap`, `bijective_bertrandQuotientMap`,
    `bertrandQuotientEquiv`.

## Formalization Notes

1. **Reused target curve in Theorem 4.13(2) and
   Corollary 4.14(1)(ii)–(4)(ii)**: Line 803 of
   `Nakatsuyama-Takahashi-arXiv.tex` (`arXiv:2604.07905v1`) states: "Suppose that
   $(\overline{\gamma}, \overline{\nu})$ and $(\gamma, \nu)$ are $(\overline{\mathbf{w}},
   \mathbf{v})$-mates with $\overline{\lambda}$. If $\lambda + \overline{\lambda} \not\equiv 0$,
   then $(\gamma, \nu)$ and $L[\tau, \theta] \circ L[\theta, \tau](\gamma, \nu)$ are
   $(\mathbf{v}, \overline{\mathbf{v}})$-mates" (repeated in lines 844, 861, 877, and 893 of
   Corollary 4.14). If the second mate relation has the *same* original curve $(\gamma, \nu)$ as
   its target, then $\overline{\gamma} = \gamma + \lambda\mathbf{v}$, $\mathbf{v} =
   \overline{\mathbf{w}}$, and $\gamma = \overline{\gamma} + \overline{\lambda}
   \overline{\mathbf{w}} = \gamma + (\lambda + \overline{\lambda})\mathbf{v}$ with
   $\|\mathbf{v}\| = 1$ force $\lambda(t) + \overline{\lambda}(t) = 0$ for every $t \in I$, making
   $\lambda + \overline{\lambda} \not\equiv 0$ impossible on any nonempty interval `I`
   (`add_eq_zero_of_mutual_mates`, `not_isNotIdenticallyZeroOn_add_of_mutual_mates`, and the
   concrete `unitCircle` counterexample `inverse_relation_literal_vacuity_counterexample`). As the
   proof on line 826 ("By Lemma 4.12 (2), we have the result") confirms, the second operator
   $L[\tau, \theta]$ is applied with parameter $\overline{\lambda}$ satisfying the
   $(\tau, \theta)$ mate differential equation on $(\overline{\gamma}, \overline{\nu})$ to produce
   a *third* Legendre curve $L[\tau, \theta]_{\overline{\lambda}}(\overline{\gamma},
   \overline{\nu})$ (repaired in `areAngleLegendreMatesWithOn_bertrandLegendreOp_comp`,
   `areAngleLegendreMatesWithOn_comp_of_mates`, and Corollary 4.14 `(ii)` variants, with
   joint satisfiability verified on `unitCircle` in
   `areAngleLegendreMatesWithOn_unitCircle_comp_witness`).
-/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2604_07905

open EuclideanGeometry LegendreCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Set of Legendre curves and Bertrand Legendre operator -/

/-- The set $L(I, \mathbb{R}^2 \times S^1)$ of smooth Legendre curves `(γ, ν)` on `I`. -/
def legendreCurveSet (I : Set ℝ) : Set ((ℝ → ℝ²) × (ℝ → ℝ²)) :=
  { p | IsLegendreCurveOn I p.1 p.2 }

theorem legendreCurveSet_def (I : Set ℝ) :
    legendreCurveSet I = { p | IsLegendreCurveOn I p.1 p.2 } := by rfl

@[simp, grind =] theorem mem_legendreCurveSet_iff (I : Set ℝ) (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    p ∈ legendreCurveSet I ↔ IsLegendreCurveOn I p.1 p.2 := by rfl

/-- The Bertrand Legendre operator $L[\theta, \tau]$ sending a pair `p = (γ, ν)` to
`(bertrandMateCurve γ ν θ lam, bertrandMateNormal ν θ τ)`. -/
noncomputable def bertrandLegendreOp (θ τ lam : ℝ → ℝ) (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    (ℝ → ℝ²) × (ℝ → ℝ²) :=
  (bertrandMateCurve p.1 p.2 θ lam, bertrandMateNormal p.2 θ τ)

theorem bertrandLegendreOp_def (θ τ lam : ℝ → ℝ) (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    bertrandLegendreOp θ τ lam p =
      (bertrandMateCurve p.1 p.2 θ lam, bertrandMateNormal p.2 θ τ) := by rfl

@[simp, grind =] theorem bertrandLegendreOp_fst (θ τ lam : ℝ → ℝ) (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    (bertrandLegendreOp θ τ lam p).1 = bertrandMateCurve p.1 p.2 θ lam := by rfl

@[simp, grind =] theorem bertrandLegendreOp_snd (θ τ lam : ℝ → ℝ) (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    (bertrandLegendreOp θ τ lam p).2 = bertrandMateNormal p.2 θ τ := by rfl

/-- Characterization of when `bertrandLegendreOp θ τ lam p` belongs to `legendreCurveSet I`. -/
theorem bertrandLegendreOp_mem_legendreCurveSet_iff {I : Set ℝ} {θ τ lam : ℝ → ℝ}
    {p : (ℝ → ℝ²) × (ℝ → ℝ²)} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hp : p ∈ legendreCurveSet I) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hlam : ContDiffOn ℝ ∞ lam I) :
    bertrandLegendreOp θ τ lam p ∈ legendreCurveSet I ↔
      ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam t = 0 := by
  exact isLegendreCurveOn_bertrandMate hI hIn hp hθ hτ hlam

/-- `bertrandLegendreOp θ τ lam` maps `legendreCurveSet I` into `legendreCurveSet I` whenever
`bertrandLegendreExpr I p.1 p.2 θ τ lam` vanishes on `I`. -/
theorem bertrandLegendreOp_mem_legendreCurveSet {I : Set ℝ} {θ τ lam : ℝ → ℝ}
    {p : (ℝ → ℝ²) × (ℝ → ℝ²)} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hp : p ∈ legendreCurveSet I) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hlam : ContDiffOn ℝ ∞ lam I) (hEq : ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam t = 0) :
    bertrandLegendreOp θ τ lam p ∈ legendreCurveSet I :=
  (bertrandLegendreOp_mem_legendreCurveSet_iff hI hIn hp hθ hτ hlam).mpr hEq

/-- Legendre membership, moving-frame alignment, and curvature formulas $(\ell[\theta, \tau],
\beta[\theta, \tau])$ for `bertrandLegendreOp θ τ lam p`. -/
theorem curvature_bertrandLegendreOp {I : Set ℝ} {θ τ lam : ℝ → ℝ} {p : (ℝ → ℝ²) × (ℝ → ℝ²)}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hp : p ∈ legendreCurveSet I)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hEq : ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam t = 0) :
    bertrandLegendreOp θ τ lam p ∈ legendreCurveSet I ∧
      (∀ t ∈ I, planarRot (τ t) ((bertrandLegendreOp θ τ lam p).2 t) =
        planarRot (θ t) (p.2 t)) ∧
      (∀ t ∈ I, legendreL I (bertrandLegendreOp θ τ lam p).2 t =
        derivWithin θ I t - derivWithin τ I t + legendreL I p.2 t) ∧
      ∀ t ∈ I,
        legendreBeta I (bertrandLegendreOp θ τ lam p).1 (bertrandLegendreOp θ τ lam p).2 t =
          (legendreBeta I p.1 p.2 t * Real.cos (θ t) +
            lam t * (derivWithin θ I t + legendreL I p.2 t)) * Real.cos (τ t) +
            (legendreBeta I p.1 p.2 t * Real.sin (θ t) + derivWithin lam I t) *
              Real.sin (τ t) := by
  exact curvature_bertrandMate hI hIn hp hθ hτ hlam hEq

/-- Algebraic composition of `bertrandLegendreOp θ τ lam` followed by `bertrandLegendreOp τ θ
lamBar`: the normal returns to `p.2` and the displacement parameters add. -/
theorem bertrandLegendreOp_comp (θ τ lam lamBar : ℝ → ℝ) (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam p) =
      (bertrandMateCurve p.1 p.2 θ (fun t ↦ lam t + lamBar t), p.2) := by
  ext t i
  · simp [bertrandMateCurve_apply, add_smul, add_assoc]
  · have hsub : θ t - τ t + (τ t - θ t) = 0 := by ring
    simp [bertrandMateNormal_apply, planarRot_planarRot, hsub]

/-- Exact involutive inversion of `bertrandLegendreOp`: applying `L[τ, θ]` with `-lam` after
`L[θ, τ]` with `lam` recovers `p` identically on `ℝ`. -/
theorem bertrandLegendreOp_inv (θ τ lam : ℝ → ℝ) (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    bertrandLegendreOp τ θ (fun t ↦ -lam t) (bertrandLegendreOp θ τ lam p) = p := by
  rw [bertrandLegendreOp_comp]
  ext t i
  · simp [bertrandMateCurve_apply]
  · rfl

private lemma isLegendreCurveOn_congr_on {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²}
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
  · rw [derivWithin_congr hγ' (hγ' t ht), ← hν t ht]; exact h1.inner_derivWithin_normal ht
  · rw [derivWithin_congr hγ (hγ t ht), ← hν' t ht]; exact h2.inner_derivWithin_normal ht

private lemma bertrandLegendreExpr_congr_curve {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²}
    {θ τ lam : ℝ → ℝ} (hγ : ∀ s ∈ I, γ₁ s = γ₂ s) (hν : ∀ s ∈ I, ν₁ s = ν₂ s)
    {t : ℝ} (ht : t ∈ I) :
    bertrandLegendreExpr I γ₁ ν₁ θ τ lam t = bertrandLegendreExpr I γ₂ ν₂ θ τ lam t := by
  have hL : legendreL I ν₁ t = legendreL I ν₂ t := by
    rw [legendreL_def, legendreL_def, derivWithin_congr hν (hν t ht),
      legendreMu_def, legendreMu_def, hν t ht]
  have hβ : legendreBeta I γ₁ ν₁ t = legendreBeta I γ₂ ν₂ t := by
    rw [legendreBeta_def, legendreBeta_def, derivWithin_congr hγ (hγ t ht),
      legendreMu_def, legendreMu_def, hν t ht]
  rw [bertrandLegendreExpr_def, bertrandLegendreExpr_def, hL, hβ]

/-! ### 2. Composition of Bertrand Legendre mates -/

/-- If `(γ₁, ν₁)` and `(γ₂, ν₂)` are `(v₁, v₂)`-mates with `lam₁`, `(γ₂, ν₂)` and `(γ₃, ν₃)` are
`(v₂, v₃)`-mates with `lam₂`, and `lam₁ t + lam₂ t = 0` for all `t ∈ I`, then `γ₁` and `γ₃` agree
on `I` and `v₁` and `v₃` agree on `I`. -/
theorem eq_on_of_areLegendreMatesWithOn_add_eq_zero {I : Set ℝ}
    {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ v₁ v₂ v₃ : ℝ → ℝ²} {lam₁ lam₂ : ℝ → ℝ}
    (h₁₂ : AreLegendreMatesWithOn I γ₁ ν₁ γ₂ ν₂ v₁ v₂ lam₁)
    (h₂₃ : AreLegendreMatesWithOn I γ₂ ν₂ γ₃ ν₃ v₂ v₃ lam₂)
    (hsum : ∀ t ∈ I, lam₁ t + lam₂ t = 0) :
    (∀ t ∈ I, γ₁ t = γ₃ t) ∧ ∀ t ∈ I, v₁ t = v₃ t := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ (h₁₂.vec_eq ht).trans (h₂₃.vec_eq ht)⟩
  have hγ₃ : γ₃ t = γ₁ t + (lam₁ t + lam₂ t) • v₁ t := by
    rw [h₂₃.curve_eq ht, h₁₂.curve_eq ht, ← h₁₂.vec_eq ht, add_smul, add_assoc]
  rw [hγ₃, hsum t ht, zero_smul, add_zero]

/-- Composition of Bertrand Legendre mates when `lam₁ + lam₂` has dense support on `I`:
`(γ₁, ν₁)` and `(γ₃, ν₃)` are `(v₁, v₃)`-mates with scalar function `fun t ↦ lam₁ t + lam₂ t`. -/
theorem areLegendreMatesWithOn_trans {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ v₁ v₂ v₃ : ℝ → ℝ²}
    {lam₁ lam₂ : ℝ → ℝ}
    (h₁₂ : AreLegendreMatesWithOn I γ₁ ν₁ γ₂ ν₂ v₁ v₂ lam₁)
    (h₂₃ : AreLegendreMatesWithOn I γ₂ ν₂ γ₃ ν₃ v₂ v₃ lam₂)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam₁ t + lam₂ t)) :
    AreLegendreMatesWithOn I γ₁ ν₁ γ₃ ν₃ v₁ v₃ (fun t ↦ lam₁ t + lam₂ t) := by
  rcases h₁₂ with ⟨hγ₁, _, hv₁, _, hv₁n, _, hlam₁, _, hrel₁₂, hvec₁₂⟩
  rcases h₂₃ with ⟨_, hγ₃, _, hv₃, _, hv₃n, hlam₂, _, hrel₂₃, hvec₂₃⟩
  refine ⟨hγ₁, hγ₃, hv₁, hv₃, hv₁n, hv₃n, hlam₁.add hlam₂, hnz, fun t ht ↦ ?_,
    fun t ht ↦ (hvec₁₂ t ht).trans (hvec₂₃ t ht)⟩
  rw [hrel₂₃ t ht, hrel₁₂ t ht, ← hvec₁₂ t ht, add_smul, add_assoc]

/-- Existential-parameter form of `areLegendreMatesWithOn_trans`. -/
theorem areLegendreMatesOn_trans {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ v₁ v₂ v₃ : ℝ → ℝ²}
    {lam₁ lam₂ : ℝ → ℝ}
    (h₁₂ : AreLegendreMatesWithOn I γ₁ ν₁ γ₂ ν₂ v₁ v₂ lam₁)
    (h₂₃ : AreLegendreMatesWithOn I γ₂ ν₂ γ₃ ν₃ v₂ v₃ lam₂)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam₁ t + lam₂ t)) :
    AreLegendreMatesOn I γ₁ ν₁ γ₃ ν₃ v₁ v₃ :=
  ⟨fun t ↦ lam₁ t + lam₂ t, areLegendreMatesWithOn_trans h₁₂ h₂₃ hnz⟩

/-- Fixed-angle vanishing-sum recovery when the outer angles coincide: both the base curves
`γ₁, γ₃` and the unit normals `ν₁, ν₃` agree on `I`. -/
theorem eq_on_of_areAngleLegendreMatesWithOn_add_eq_zero {I : Set ℝ}
    {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ : ℝ → ℝ²} {θ τ lam₁ lam₂ : ℝ → ℝ}
    (h₁₂ : AreAngleLegendreMatesWithOn I γ₁ ν₁ γ₂ ν₂ θ τ lam₁)
    (h₂₃ : AreAngleLegendreMatesWithOn I γ₂ ν₂ γ₃ ν₃ τ θ lam₂)
    (hsum : ∀ t ∈ I, lam₁ t + lam₂ t = 0) :
    (∀ t ∈ I, γ₁ t = γ₃ t) ∧ ∀ t ∈ I, ν₁ t = ν₃ t := by
  obtain ⟨hγ, hv⟩ := eq_on_of_areLegendreMatesWithOn_add_eq_zero h₁₂ h₂₃ hsum
  exact ⟨hγ, fun t ht ↦ (planarRot (θ t)).injective (hv t ht)⟩

/-- Fixed-angle composition of Bertrand Legendre mates when `lam₁ + lam₂` has dense support. -/
theorem areAngleLegendreMatesWithOn_trans {I : Set ℝ}
    {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ : ℝ → ℝ²} {θ₁ θ₂ θ₃ lam₁ lam₂ : ℝ → ℝ}
    (h₁₂ : AreAngleLegendreMatesWithOn I γ₁ ν₁ γ₂ ν₂ θ₁ θ₂ lam₁)
    (h₂₃ : AreAngleLegendreMatesWithOn I γ₂ ν₂ γ₃ ν₃ θ₂ θ₃ lam₂)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam₁ t + lam₂ t)) :
    AreAngleLegendreMatesWithOn I γ₁ ν₁ γ₃ ν₃ θ₁ θ₃ (fun t ↦ lam₁ t + lam₂ t) :=
  areLegendreMatesWithOn_trans h₁₂ h₂₃ hnz

/-! ### 3. Inverse operation, literal-wording vacuity counterexample, and repaired composition -/

/-- Symmetry and operator inversion for fixed-angle Bertrand Legendre mates: if `(γ, ν)` and
`(γBar, νBar)` are `(θ, τ)`-mates with `lam` on `I`, then `(γBar, νBar)` and `(γ, ν)` are
`(τ, θ)`-mates with `-lam`, `(γBar, νBar)` agrees on `I` with `bertrandLegendreOp θ τ lam (γ, ν)`,
`bertrandLegendreOp τ θ (-lam) (γBar, νBar)` agrees on `I` with `(γ, ν)`, and the composed
operator `L[τ, θ] ∘ L[θ, τ]` recovers `(γ, ν)` identically. -/
theorem bertrandLegendreOp_eq_on_of_areAngleLegendreMatesWithOn {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam) :
    AreAngleLegendreMatesWithOn I γBar νBar γ ν τ θ (fun t ↦ -lam t) ∧
      (∀ t ∈ I, γBar t = (bertrandLegendreOp θ τ lam (γ, ν)).1 t ∧
        νBar t = (bertrandLegendreOp θ τ lam (γ, ν)).2 t) ∧
      (∀ t ∈ I, (bertrandLegendreOp τ θ (fun s ↦ -lam s) (γBar, νBar)).1 t = γ t ∧
        (bertrandLegendreOp τ θ (fun s ↦ -lam s) (γBar, νBar)).2 t = ν t) ∧
      bertrandLegendreOp τ θ (fun s ↦ -lam s) (bertrandLegendreOp θ τ lam (γ, ν)) = (γ, ν) := by
  have hνBar : ∀ t ∈ I, νBar t = bertrandMateNormal ν θ τ t :=
    fun t ht ↦ normal_eq_bertrandMateNormal_of_planarRot_eq (hm.vec_eq ht)
  refine ⟨hm.symm, fun t ht ↦ ⟨hm.curve_eq ht, hνBar t ht⟩, fun t ht ↦ ⟨?_, ?_⟩,
    bertrandLegendreOp_inv θ τ lam (γ, ν)⟩
  · simp only [bertrandLegendreOp_fst, bertrandMateCurve_apply]
    rw [hm.curve_eq ht, ← hm.vec_eq ht, neg_smul, add_neg_cancel_right]
  · simp only [bertrandLegendreOp_snd, bertrandMateNormal_apply, hνBar t ht, planarRot_planarRot]
    have hsub : θ t - τ t + (τ t - θ t) = 0 := by ring
    rw [hsub, planarRot_zero_apply]

/-- If `(γ, ν)` and `(γBar, νBar)` are `(v, wBar)`-mates with `lam` and `(γBar, νBar)` and the
*same* `(γ, ν)` are `(wBar, v)`-mates with `lamBar`, then `lam t + lamBar t = 0` at every point
`t ∈ I`. -/
theorem add_eq_zero_of_mutual_mates {I : Set ℝ} {γ ν γBar νBar v wBar : ℝ → ℝ²}
    {lam lamBar : ℝ → ℝ}
    (h₁ : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam)
    (h₂ : AreLegendreMatesWithOn I γBar νBar γ ν wBar v lamBar) :
    ∀ t ∈ I, lam t + lamBar t = 0 := by
  intro t ht
  have hsmul : (lam t + lamBar t) • v t = 0 := by
    have hγ := h₂.curve_eq ht
    rw [h₁.curve_eq ht, ← h₁.vec_eq ht, add_assoc, ← add_smul] at hγ
    simpa using hγ.symm
  have hv_ne : v t ≠ 0 := norm_ne_zero_iff.mp (by rw [h₁.2.2.2.2.1 t ht]; exact one_ne_zero)
  exact (smul_eq_zero.mp hsmul).resolve_right hv_ne

/-- **Vacuity of the literal mutual-mate hypothesis**: on any nonempty set `I`, two Legendre
curves `(γ, ν)` and `(γBar, νBar)` cannot be `(v, wBar)`-mates with `lam` and simultaneously
`(wBar, v)`-mates back to the *same* `(γ, ν)` with `lamBar` while satisfying
`IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)`. -/
theorem not_isNotIdenticallyZeroOn_add_of_mutual_mates {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {lam lamBar : ℝ → ℝ} (hne : I.Nonempty)
    (h₁ : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam)
    (h₂ : AreLegendreMatesWithOn I γBar νBar γ ν wBar v lamBar) :
    ¬ IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t) := by
  intro hnz
  have hzero := add_eq_zero_of_mutual_mates h₁ h₂
  have hconst : IsNotIdenticallyZeroOn I (fun _ ↦ (0 : ℝ)) := hnz.congr hzero
  exact (isNotIdenticallyZeroOn_const hne 0).mp hconst rfl

/-- **Concrete `unitCircle` counterexample to the literal wording**: `(unitCircle, unitCircle)`
and its cuspidal frontal `(circleInvolute, rot90 ∘ unitCircle)` are `(π / 2, 0)`-mates on `univ`
with `lam t = -t`, yet for *every* scalar function `lamBar` making `(circleInvolute,
rot90 ∘ unitCircle)` and `(unitCircle, unitCircle)` `(0, π / 2)`-mates with `lamBar`, the sum
`-t + lamBar t` vanishes identically on `univ` and cannot satisfy `IsNotIdenticallyZeroOn`. -/
theorem inverse_relation_literal_vacuity_counterexample :
    AreAngleLegendreMatesWithOn univ unitCircle unitCircle circleInvolute
      (fun t ↦ rot90 (unitCircle t)) (fun _ ↦ Real.pi / 2) 0 (fun t ↦ -t) ∧
      ∀ lamBar : ℝ → ℝ,
        AreAngleLegendreMatesWithOn univ circleInvolute (fun t ↦ rot90 (unitCircle t))
          unitCircle unitCircle 0 (fun _ ↦ Real.pi / 2) lamBar →
        (∀ t : ℝ, -t + lamBar t = 0) ∧
          ¬ IsNotIdenticallyZeroOn univ (fun t ↦ -t + lamBar t) := by
  have hm := areAngleLegendreMatesWithOn_unitCircle_circleInvolute.1
  exact ⟨hm, fun lamBar hmBar ↦
    ⟨fun t ↦ add_eq_zero_of_mutual_mates hm hmBar t (mem_univ t),
      not_isNotIdenticallyZeroOn_add_of_mutual_mates univ_nonempty hm hmBar⟩⟩

/-- **Repaired operator-composition mate theorem**: if `(γ, ν)` and `(γBar, νBar)` are
`(θ, τ)`-mates with `lam` on a nontrivial convex interval `I` with smooth `θ, τ`, `lamBar` is a
smooth solution of `bertrandLegendreExpr I γBar νBar τ θ lamBar = 0` on `I`, and `lam + lamBar`
has dense support on `I`, then `(γ, ν)` and the composed curve
`bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))` (as well as
`bertrandLegendreOp τ θ lamBar (γBar, νBar)`) are `(θ, θ)`-mates on `I` with `lam + lamBar`. -/
theorem areAngleLegendreMatesWithOn_bertrandLegendreOp_comp {I : Set ℝ}
    {γ ν γBar νBar : ℝ → ℝ²} {θ τ lam lamBar : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hlamBar : ContDiffOn ℝ ∞ lamBar I)
    (hEqBar : ∀ t ∈ I, bertrandLegendreExpr I γBar νBar τ θ lamBar t = 0)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreAngleLegendreMatesWithOn I γ ν
      (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).1
      (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).2
      θ θ (fun t ↦ lam t + lamBar t) ∧
      AreAngleLegendreMatesWithOn I γ ν
        (bertrandLegendreOp τ θ lamBar (γBar, νBar)).1
        (bertrandLegendreOp τ θ lamBar (γBar, νBar)).2
        θ θ (fun t ↦ lam t + lamBar t) := by
  have h := hm.isLegendreCurveOn_left
  obtain ⟨hlam, _, hγBar, hνBar, hEq⟩ := (areAngleLegendreMatesWithOn_iff hI hIn h hθ hτ).mp hm
  have hp₁ : bertrandLegendreOp θ τ lam (γ, ν) ∈ legendreCurveSet I :=
    bertrandLegendreOp_mem_legendreCurveSet hI hIn h hθ hτ hlam hEq
  have hEqBar' : ∀ t ∈ I,
      bertrandLegendreExpr I (bertrandLegendreOp θ τ lam (γ, ν)).1
        (bertrandLegendreOp θ τ lam (γ, ν)).2 τ θ lamBar t = 0 := fun t ht ↦ by
    simp only [bertrandLegendreOp_fst, bertrandLegendreOp_snd]
    rw [← bertrandLegendreExpr_congr_curve hγBar hνBar ht, hEqBar t ht]
  have hp₂ : bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν)) ∈
      legendreCurveSet I :=
    bertrandLegendreOp_mem_legendreCurveSet hI hIn hp₁ hτ hθ hlamBar hEqBar'
  have hcomp := bertrandLegendreOp_comp θ τ lam lamBar (γ, ν)
  have hm₁ : AreAngleLegendreMatesWithOn I γ ν
      (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).1
      (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).2
      θ θ (fun t ↦ lam t + lamBar t) := by
    refine ⟨h, hp₂, contDiffOn_planarRot hθ h.contDiffOn_normal,
      contDiffOn_planarRot hθ hp₂.contDiffOn_normal,
      fun t ht ↦ by rw [(planarRot _).norm_map, h.norm_normal ht],
      fun t ht ↦ by rw [(planarRot _).norm_map, hp₂.norm_normal ht],
      hlam.add hlamBar, hnz, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [hcomp]; rfl
    · dsimp only; rw [hcomp]
  have hq₂ : IsLegendreCurveOn I (bertrandLegendreOp τ θ lamBar (γBar, νBar)).1
      (bertrandLegendreOp τ θ lamBar (γBar, νBar)).2 :=
    bertrandLegendreOp_mem_legendreCurveSet hI hIn hm.isLegendreCurveOn_right hτ hθ hlamBar hEqBar
  refine ⟨hm₁, h, hq₂, contDiffOn_planarRot hθ h.contDiffOn_normal,
    contDiffOn_planarRot hθ hq₂.contDiffOn_normal,
    fun t ht ↦ by rw [(planarRot _).norm_map, h.norm_normal ht],
    fun t ht ↦ by rw [(planarRot _).norm_map, hq₂.norm_normal ht],
    hlam.add hlamBar, hnz, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [bertrandLegendreOp_fst, bertrandMateCurve_apply]
    rw [hγBar t ht, hνBar t ht, bertrandMateCurve_apply, planarRot_bertrandMateNormal,
      add_smul, add_assoc]
  · dsimp only
    have hsub : θ t - τ t + (τ t - θ t) = 0 := by ring
    simp [bertrandLegendreOp_snd, hνBar t ht, bertrandMateNormal_apply, planarRot_planarRot, hsub]

/-- Direction-field version of `areAngleLegendreMatesWithOn_bertrandLegendreOp_comp`. -/
theorem areLegendreMatesWithOn_bertrandLegendreOp_comp {I : Set ℝ}
    {γ ν γBar νBar v wBar : ℝ → ℝ²} {θ τ lam lamBar : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreLegendreMatesWithOn I γ ν γBar νBar v wBar lam)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hv : ∀ t ∈ I, v t = planarRot (θ t) (ν t))
    (hwBar : ∀ t ∈ I, wBar t = planarRot (τ t) (νBar t))
    (hlamBar : ContDiffOn ℝ ∞ lamBar I)
    (hEqBar : ∀ t ∈ I, bertrandLegendreExpr I γBar νBar τ θ lamBar t = 0)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreLegendreMatesWithOn I γ ν
      (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).1
      (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).2
      v v (fun t ↦ lam t + lamBar t) := by
  have hmAngle : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam := by
    rcases hm with ⟨h₁, h₂, _, _, _, _, hlam, hlam_nz, hrel, hvw⟩
    refine ⟨h₁, h₂, contDiffOn_planarRot hθ h₁.contDiffOn_normal,
      contDiffOn_planarRot hτ h₂.contDiffOn_normal,
      fun t ht ↦ by rw [(planarRot _).norm_map, h₁.norm_normal ht],
      fun t ht ↦ by rw [(planarRot _).norm_map, h₂.norm_normal ht], hlam, hlam_nz,
      fun t ht ↦ by dsimp only; rw [← hv t ht]; exact hrel t ht,
      fun t ht ↦ by dsimp only; rw [← hv t ht, ← hwBar t ht, hvw t ht]⟩
  have hcomp := (areAngleLegendreMatesWithOn_bertrandLegendreOp_comp hI hIn hmAngle hθ hτ
    hlamBar hEqBar hnz).1
  rcases hcomp with ⟨h₁, h₂, _, _, _, _, hsum, hsum_nz, hrel, _⟩
  refine ⟨h₁, h₂, hm.2.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.1, hsum, hsum_nz,
    fun t ht ↦ ?_, fun _ _ ↦ rfl⟩
  have hrel_t := hrel t ht
  dsimp only at hrel_t
  rw [hrel_t, ← hv t ht]

/-- Three-curve corollary of `areAngleLegendreMatesWithOn_trans`: if `(γ, ν)` and `(γBar, νBar)`
are `(θ, τ)`-mates with `lam` and `(γBar, νBar)` and `(γTilde, νTilde)` are `(τ, θ)`-mates with
`lamBar` such that `IsNotIdenticallyZeroOn I (lam + lamBar)`, then `(γTilde, νTilde)` agrees on
`I` with `bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))` and is a
`(θ, θ)`-mate of `(γ, ν)` with `lam + lamBar`. -/
theorem areAngleLegendreMatesWithOn_comp_of_mates {I : Set ℝ}
    {γ ν γBar νBar γTilde νTilde : ℝ → ℝ²} {θ τ lam lamBar : ℝ → ℝ}
    (hm₁ : AreAngleLegendreMatesWithOn I γ ν γBar νBar θ τ lam)
    (hm₂ : AreAngleLegendreMatesWithOn I γBar νBar γTilde νTilde τ θ lamBar)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreAngleLegendreMatesWithOn I γ ν γTilde νTilde θ θ (fun t ↦ lam t + lamBar t) ∧
      ∀ t ∈ I,
        γTilde t = (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).1 t ∧
          νTilde t = (bertrandLegendreOp τ θ lamBar (bertrandLegendreOp θ τ lam (γ, ν))).2 t := by
  have hm₁₃ := areAngleLegendreMatesWithOn_trans hm₁ hm₂ hnz
  refine ⟨hm₁₃, fun t ht ↦ ?_⟩
  rw [bertrandLegendreOp_comp]
  exact ⟨hm₁₃.curve_eq ht, ((planarRot (θ t)).injective (hm₁₃.vec_eq ht)).symm⟩

/-- **Concrete non-vacuous witness for the repaired composition theorem**: on `univ`,
`(unitCircle, unitCircle)` has `(0, π / 2)`-mate `(0, -rot90 ∘ unitCircle)` (the evolute at the
origin) with `lam = -1`, taking `lamBar = 2` satisfies the `(π / 2, 0)` mate equation on that
evolute with `lam + lamBar = 1 ≠ 0`, and the composed curve is the concentric circle
`(2 • unitCircle, unitCircle)`, a genuine `(0, 0)`-mate of `(unitCircle, unitCircle)`. -/
theorem areAngleLegendreMatesWithOn_unitCircle_comp_witness :
    let p₁ := bertrandLegendreOp (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1)
      (unitCircle, unitCircle)
    let p₂ := bertrandLegendreOp (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun _ ↦ 2) p₁
    AreAngleLegendreMatesWithOn univ unitCircle unitCircle p₁.1 p₁.2
      (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1) ∧
      (∀ t ∈ (univ : Set ℝ),
        bertrandLegendreExpr univ p₁.1 p₁.2 (fun _ ↦ Real.pi / 2) (fun _ ↦ 0)
          (fun _ ↦ 2) t = 0) ∧
      IsNotIdenticallyZeroOn univ (fun _ : ℝ ↦ (-1 : ℝ) + 2) ∧
      p₂ = (fun t ↦ (2 : ℝ) • unitCircle t, unitCircle) ∧
      AreAngleLegendreMatesWithOn univ unitCircle unitCircle p₂.1 p₂.2
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (-1 : ℝ) + 2) := by
  dsimp only
  obtain ⟨hUnit, hLUnit, hβUnit, _⟩ := isLegendreCurveOn_unitCircle
  have hnz₁ : IsNotIdenticallyZeroOn univ (fun _ : ℝ ↦ (-1 : ℝ)) :=
    (isNotIdenticallyZeroOn_const univ_nonempty (-1)).mpr (by norm_num)
  have hEq₁ : ∀ t ∈ (univ : Set ℝ),
      bertrandLegendreExpr univ unitCircle unitCircle (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)
        (fun _ ↦ -1) t = 0 := fun t _ ↦ by
    rw [bertrandLegendreExpr_zero_pi_div_two unitCircle unitCircle (fun _ ↦ -1)
      uniqueDiffWithinAt_univ, hβUnit t, hLUnit t]; ring
  have hm₁ : AreAngleLegendreMatesWithOn univ unitCircle unitCircle
      (bertrandLegendreOp (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1)
        (unitCircle, unitCircle)).1
      (bertrandLegendreOp (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1)
        (unitCircle, unitCircle)).2
      (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1) :=
    (areAngleLegendreMatesWithOn_iff convex_univ nontrivial_univ hUnit
      contDiffOn_const contDiffOn_const).mpr
      ⟨contDiffOn_const, hnz₁, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hEq₁⟩
  have hp₁_zero : (bertrandLegendreOp (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1)
      (unitCircle, unitCircle)).1 = fun _ ↦ (0 : ℝ²) := by
    ext t i; simp [bertrandMateCurve_apply]
  have hEq₂ : ∀ t ∈ (univ : Set ℝ),
      bertrandLegendreExpr univ
        (bertrandLegendreOp (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1)
          (unitCircle, unitCircle)).1
        (bertrandLegendreOp (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1)
          (unitCircle, unitCircle)).2
        (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun _ ↦ 2) t = 0 := fun t _ ↦ by
    rw [bertrandLegendreExpr_pi_div_two_zero _ _ (fun _ ↦ 2) uniqueDiffWithinAt_univ,
      hp₁_zero, legendreBeta_def, derivWithin_univ, deriv_const, inner_zero_left,
      (hasDerivWithinAt_const t univ (2 : ℝ)).derivWithin uniqueDiffWithinAt_univ, add_zero]
  have hnz_sum : IsNotIdenticallyZeroOn univ (fun _ : ℝ ↦ (-1 : ℝ) + 2) :=
    (isNotIdenticallyZeroOn_const univ_nonempty ((-1 : ℝ) + 2)).mpr (by norm_num)
  have hp₂_eq : bertrandLegendreOp (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun _ ↦ 2)
      (bertrandLegendreOp (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -1)
        (unitCircle, unitCircle)) =
      (fun t ↦ (2 : ℝ) • unitCircle t, unitCircle) := by
    rw [bertrandLegendreOp_comp]
    ext t i
    · simp only [bertrandMateCurve_apply, planarRot_zero_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    · rfl
  exact ⟨hm₁, hEq₂, hnz_sum, hp₂_eq,
    (areAngleLegendreMatesWithOn_bertrandLegendreOp_comp convex_univ nontrivial_univ hm₁
      contDiffOn_const contDiffOn_const contDiffOn_const hEq₂ hnz_sum).1⟩

/-! ### 4. Inverse relations for evolutoids, involutoids, $N[\theta]$, and $T[\theta]$ -/

private lemma evolutoidPair_eq_bertrandLegendreOp (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    (evolutoidCurve γ ν θ lam, evolutoidNormal ν θ) =
      bertrandLegendreOp (fun _ ↦ θ) (fun _ ↦ Real.pi / 2) lam (γ, ν) :=
  Prod.ext (evolutoidCurve_eq_bertrandMateCurve γ ν θ lam)
    (evolutoidNormal_eq_bertrandMateNormal ν θ)

private lemma involutoidPair_eq_bertrandLegendreOp (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    (involutoidCurve γ ν lam, involutoidNormal ν τ) =
      bertrandLegendreOp (fun _ ↦ Real.pi / 2) (fun _ ↦ τ) lam (γ, ν) :=
  Prod.ext (involutoidCurve_eq_bertrandMateCurve γ ν lam)
    (involutoidNormal_eq_bertrandMateNormal ν τ)

private lemma nCurvePair_eq_bertrandLegendreOp (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    (nCurve γ ν θ lam, nCurveNormal ν) =
      bertrandLegendreOp (fun _ ↦ θ) (fun _ ↦ θ + Real.pi / 2) lam (γ, ν) :=
  Prod.ext (nCurve_eq_bertrandMateCurve γ ν θ lam)
    (nCurveNormal_eq_bertrandMateNormal ν θ)

private lemma tCurvePair_eq_bertrandLegendreOp (γ ν : ℝ → ℝ²) (τ : ℝ) (lam : ℝ → ℝ) :
    (tCurve γ ν τ lam, tCurveNormal ν) =
      bertrandLegendreOp (fun _ ↦ τ + Real.pi / 2) (fun _ ↦ τ) lam (γ, ν) :=
  Prod.ext (tCurve_eq_bertrandMateCurve γ ν τ lam)
    (tCurveNormal_eq_bertrandMateNormal ν τ)

private lemma bertrandLegendreExpr_neg_of_legendre {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (h : IsLegendreCurveOn I γ ν)
    (hMate : IsLegendreCurveOn I (bertrandMateCurve γ ν θ lam) (bertrandMateNormal ν θ τ))
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I) :
    ∀ t ∈ I, bertrandLegendreExpr I (bertrandMateCurve γ ν θ lam)
      (bertrandMateNormal ν θ τ) τ θ (fun s ↦ -lam s) t = 0 := by
  refine (isLegendreCurveOn_bertrandMate hI hIn hMate hτ hθ hlam.neg).mp ?_
  change IsLegendreCurveOn I
    (bertrandLegendreOp τ θ (fun s ↦ -lam s) (bertrandLegendreOp θ τ lam (γ, ν))).1
    (bertrandLegendreOp τ θ (fun s ↦ -lam s) (bertrandLegendreOp θ τ lam (γ, ν))).2
  rw [bertrandLegendreOp_inv]; exact h

private lemma constAngle_inverse_aux {I : Set ℝ} {γ ν γBar νBar G N : ℝ → ℝ²} {α β : ℝ}
    {lam : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ α) (fun _ ↦ β) lam)
    (hPair : (G, N) = bertrandLegendreOp (fun _ ↦ α) (fun _ ↦ β) lam (γ, ν)) :
    AreAngleLegendreMatesWithOn I γBar νBar γ ν (fun _ ↦ β) (fun _ ↦ α) (fun t ↦ -lam t) ∧
      (∀ t ∈ I, γBar t = G t ∧ νBar t = N t) ∧
      ContDiffOn ℝ ∞ (fun t ↦ -lam t) I ∧
      ∀ t ∈ I, bertrandLegendreExpr I G N (fun _ ↦ β) (fun _ ↦ α) (fun s ↦ -lam s) t = 0 := by
  have hG : G = bertrandMateCurve γ ν (fun _ ↦ α) lam := congrArg Prod.fst hPair
  have hN : N = bertrandMateNormal ν (fun _ ↦ α) (fun _ ↦ β) := congrArg Prod.snd hPair
  subst hG; subst hN
  obtain ⟨hsym, hEqPair, _, _⟩ := bertrandLegendreOp_eq_on_of_areAngleLegendreMatesWithOn hm
  have hMate := (isLegendreCurveOn_congr_on (fun t ht ↦ (hEqPair t ht).1)
    (fun t ht ↦ (hEqPair t ht).2)).mp hm.isLegendreCurveOn_right
  exact ⟨hsym, hEqPair, hm.contDiffOn_lam.neg,
    bertrandLegendreExpr_neg_of_legendre hI hIn hm.isLegendreCurveOn_left hMate
      contDiffOn_const contDiffOn_const hm.contDiffOn_lam⟩

private lemma constAngle_mates_comp_aux {I : Set ℝ} {γ ν γBar νBar G₁ N₁ G₂ N₂ : ℝ → ℝ²}
    {α β : ℝ} {lam lamBar : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ α) (fun _ ↦ β) lam)
    (hPair₁ : (G₁, N₁) = bertrandLegendreOp (fun _ ↦ α) (fun _ ↦ β) lam (γ, ν))
    (hPair₂ : (G₂, N₂) = bertrandLegendreOp (fun _ ↦ β) (fun _ ↦ α) lamBar (G₁, N₁))
    (hlamBar : ContDiffOn ℝ ∞ lamBar I)
    (hExprBar : ∀ t ∈ I, bertrandLegendreExpr I G₁ N₁ (fun _ ↦ β) (fun _ ↦ α) lamBar t = 0)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreAngleLegendreMatesWithOn I γ ν G₂ N₂ (fun _ ↦ α) (fun _ ↦ α)
      (fun t ↦ lam t + lamBar t) := by
  obtain ⟨_, hEq₁, _, _⟩ := constAngle_inverse_aux hI hIn hm hPair₁
  have hEqBar : ∀ t ∈ I,
      bertrandLegendreExpr I γBar νBar (fun _ ↦ β) (fun _ ↦ α) lamBar t = 0 := fun t ht ↦ by
    rw [bertrandLegendreExpr_congr_curve (fun s hs ↦ (hEq₁ s hs).1)
      (fun s hs ↦ (hEq₁ s hs).2) ht, hExprBar t ht]
  have hcomp := (areAngleLegendreMatesWithOn_bertrandLegendreOp_comp hI hIn hm
    contDiffOn_const contDiffOn_const hlamBar hEqBar hnz).1
  rwa [← hPair₁, ← hPair₂] at hcomp

/-- Exact base-curve inversion of `evolutoidCurve` followed by `involutoidCurve` with `-lam`. -/
theorem involutoidCurve_evolutoidCurve_neg (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    involutoidCurve (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) (fun t ↦ -lam t) = γ :=
  congrArg Prod.fst <| (involutoidPair_eq_bertrandLegendreOp _ _ θ _).trans <|
    (congrArg (bertrandLegendreOp _ _ _) (evolutoidPair_eq_bertrandLegendreOp γ ν θ lam)).trans
      (bertrandLegendreOp_inv _ _ lam (γ, ν))

/-- Exact normal inversion of `evolutoidNormal` followed by `involutoidNormal` at angle `θ`. -/
theorem involutoidNormal_evolutoidNormal (ν : ℝ → ℝ²) (θ : ℝ) :
    involutoidNormal (evolutoidNormal ν θ) θ = ν := by
  rw [involutoidNormal_eq_bertrandMateNormal, evolutoidNormal_eq_bertrandMateNormal]
  ext t i
  have hsub : θ - Real.pi / 2 + (Real.pi / 2 - θ) = 0 := by ring
  simp [bertrandMateNormal_apply, planarRot_planarRot, hsub]

/-- Exact base-curve inversion of `involutoidCurve` followed by `evolutoidCurve` with `-lam`. -/
theorem evolutoidCurve_involutoidCurve_neg (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    evolutoidCurve (involutoidCurve γ ν lam) (involutoidNormal ν θ) θ (fun t ↦ -lam t) = γ :=
  congrArg Prod.fst <| (evolutoidPair_eq_bertrandLegendreOp _ _ θ _).trans <|
    (congrArg (bertrandLegendreOp _ _ _) (involutoidPair_eq_bertrandLegendreOp γ ν θ lam)).trans
      (bertrandLegendreOp_inv _ _ lam (γ, ν))

/-- Exact normal inversion of `involutoidNormal` followed by `evolutoidNormal` at angle `θ`. -/
theorem evolutoidNormal_involutoidNormal (ν : ℝ → ℝ²) (θ : ℝ) :
    evolutoidNormal (involutoidNormal ν θ) θ = ν := by
  rw [evolutoidNormal_eq_bertrandMateNormal, involutoidNormal_eq_bertrandMateNormal]
  ext t i
  have hsub : Real.pi / 2 - θ + (θ - Real.pi / 2) = 0 := by ring
  simp [bertrandMateNormal_apply, planarRot_planarRot, hsub]

/-- Exact base-curve inversion of `nCurve` followed by `tCurve` with `-lam`. -/
theorem tCurve_nCurve_neg (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    tCurve (nCurve γ ν θ lam) (nCurveNormal ν) θ (fun t ↦ -lam t) = γ :=
  congrArg Prod.fst <| (tCurvePair_eq_bertrandLegendreOp _ _ θ _).trans <|
    (congrArg (bertrandLegendreOp _ _ _) (nCurvePair_eq_bertrandLegendreOp γ ν θ lam)).trans
      (bertrandLegendreOp_inv _ _ lam (γ, ν))

/-- Exact normal inversion of `nCurveNormal` followed by `tCurveNormal`. -/
theorem tCurveNormal_nCurveNormal (ν : ℝ → ℝ²) :
    tCurveNormal (nCurveNormal ν) = ν := by
  ext t i; simp [tCurveNormal_apply, nCurveNormal_apply, legendreMu_def]

/-- Exact base-curve inversion of `tCurve` followed by `nCurve` with `-lam`. -/
theorem nCurve_tCurve_neg (γ ν : ℝ → ℝ²) (θ : ℝ) (lam : ℝ → ℝ) :
    nCurve (tCurve γ ν θ lam) (tCurveNormal ν) θ (fun t ↦ -lam t) = γ :=
  congrArg Prod.fst <| (nCurvePair_eq_bertrandLegendreOp _ _ θ _).trans <|
    (congrArg (bertrandLegendreOp _ _ _) (tCurvePair_eq_bertrandLegendreOp γ ν θ lam)).trans
      (bertrandLegendreOp_inv _ _ lam (γ, ν))

/-- Exact normal inversion of `tCurveNormal` followed by `nCurveNormal`. -/
theorem nCurveNormal_tCurveNormal (ν : ℝ → ℝ²) :
    nCurveNormal (tCurveNormal ν) = ν := by
  ext t i; simp [nCurveNormal_apply, tCurveNormal_apply, legendreMu_def]

/-- **Evolutoid–involutoid inverse relation**: if `(γ, ν)` and `(γBar, νBar)` are
`(θ, π / 2)`-mates with `lam` on a nontrivial convex interval `I`, then `(γBar, νBar)` agrees on
`I` with `(evolutoidCurve γ ν θ lam, evolutoidNormal ν θ)`, `(γBar, νBar)` and `(γ, ν)` are
`(π / 2, θ)`-mates with `-lam`, `-lam` satisfies `IsInvolutoidParamOn` along the evolutoid, and
applying the `θ`-involutoid with `-lam` recovers `(γ, ν)`. -/
theorem evolutoid_involutoid_inverse {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ θ) (fun _ ↦ Real.pi / 2) lam) :
    AreAngleLegendreMatesWithOn I γBar νBar γ ν
      (fun _ ↦ Real.pi / 2) (fun _ ↦ θ) (fun t ↦ -lam t) ∧
      (∀ t ∈ I, γBar t = evolutoidCurve γ ν θ lam t ∧ νBar t = evolutoidNormal ν θ t) ∧
      IsInvolutoidParamOn I (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) θ
        (fun t ↦ -lam t) ∧
      (involutoidCurve (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) (fun t ↦ -lam t),
        involutoidNormal (evolutoidNormal ν θ) θ) = (γ, ν) := by
  obtain ⟨hsym, hEq, hsm, hExpr⟩ :=
    constAngle_inverse_aux hI hIn hm (evolutoidPair_eq_bertrandLegendreOp γ ν θ lam)
  refine ⟨hsym, hEq, ⟨hsm, fun t ht ↦ ?_⟩,
    Prod.ext (involutoidCurve_evolutoidCurve_neg γ ν θ lam)
      (involutoidNormal_evolutoidNormal ν θ)⟩
  simpa only [bertrandLegendreExpr_pi_div_two_const _ _ θ _
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)] using hExpr t ht

/-- **Repaired evolutoid–involutoid mate composition**: composing the `θ`-evolutoid (parameter
`lam`) with a `θ`-involutoid (parameter `lamBar`) when `lam + lamBar` has dense support yields a
`(θ, θ)`-mate of `(γ, ν)`. -/
theorem evolutoid_involutoid_mates_comp {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ}
    {lam lamBar : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ θ) (fun _ ↦ Real.pi / 2) lam)
    (hInv : IsInvolutoidParamOn I (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) θ lamBar)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreAngleLegendreMatesWithOn I γ ν
      (involutoidCurve (evolutoidCurve γ ν θ lam) (evolutoidNormal ν θ) lamBar)
      (involutoidNormal (evolutoidNormal ν θ) θ)
      (fun _ ↦ θ) (fun _ ↦ θ) (fun t ↦ lam t + lamBar t) :=
  constAngle_mates_comp_aux hI hIn hm (evolutoidPair_eq_bertrandLegendreOp γ ν θ lam)
    (involutoidPair_eq_bertrandLegendreOp _ _ θ lamBar) hInv.1
    (fun t ht ↦ by rw [bertrandLegendreExpr_pi_div_two_const _ _ θ lamBar
      (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)]; exact hInv.2 t ht) hnz

/-- **Involutoid–evolutoid inverse relation**: if `(γ, ν)` and `(γBar, νBar)` are
`(π / 2, θ)`-mates with `lam` on a nontrivial convex interval `I`, then `(γBar, νBar)` agrees on
`I` with `(involutoidCurve γ ν lam, involutoidNormal ν θ)`, `(γBar, νBar)` and `(γ, ν)` are
`(θ, π / 2)`-mates with `-lam`, `-lam` satisfies `IsEvolutoidParamOn` along the involutoid, and
applying the `θ`-evolutoid with `-lam` recovers `(γ, ν)`. -/
theorem involutoid_evolutoid_inverse {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ Real.pi / 2) (fun _ ↦ θ) lam) :
    AreAngleLegendreMatesWithOn I γBar νBar γ ν
      (fun _ ↦ θ) (fun _ ↦ Real.pi / 2) (fun t ↦ -lam t) ∧
      (∀ t ∈ I, γBar t = involutoidCurve γ ν lam t ∧ νBar t = involutoidNormal ν θ t) ∧
      IsEvolutoidParamOn I (involutoidCurve γ ν lam) (involutoidNormal ν θ) θ (fun t ↦ -lam t) ∧
      (evolutoidCurve (involutoidCurve γ ν lam) (involutoidNormal ν θ) θ (fun t ↦ -lam t),
        evolutoidNormal (involutoidNormal ν θ) θ) = (γ, ν) := by
  obtain ⟨hsym, hEq, hsm, hExpr⟩ :=
    constAngle_inverse_aux hI hIn hm (involutoidPair_eq_bertrandLegendreOp γ ν θ lam)
  refine ⟨hsym, hEq, ⟨hsm, fun t ht ↦ ?_⟩,
    Prod.ext (evolutoidCurve_involutoidCurve_neg γ ν θ lam)
      (evolutoidNormal_involutoidNormal ν θ)⟩
  simpa only [bertrandLegendreExpr_const_pi_div_two _ _ θ _
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht), neg_eq_zero] using hExpr t ht

/-- **Repaired involutoid–evolutoid mate composition**: composing the `θ`-involutoid (parameter
`lam`) with a `θ`-evolutoid (parameter `lamBar`) when `lam + lamBar` has dense support yields a
`(π / 2, π / 2)`-mate (`(μ, μBar)`-mate) of `(γ, ν)`. -/
theorem involutoid_evolutoid_mates_comp {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ}
    {lam lamBar : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ Real.pi / 2) (fun _ ↦ θ) lam)
    (hEv : IsEvolutoidParamOn I (involutoidCurve γ ν lam) (involutoidNormal ν θ) θ lamBar)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreAngleLegendreMatesWithOn I γ ν
      (evolutoidCurve (involutoidCurve γ ν lam) (involutoidNormal ν θ) θ lamBar)
      (evolutoidNormal (involutoidNormal ν θ) θ)
      (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) (fun t ↦ lam t + lamBar t) :=
  constAngle_mates_comp_aux hI hIn hm (involutoidPair_eq_bertrandLegendreOp γ ν θ lam)
    (evolutoidPair_eq_bertrandLegendreOp _ _ θ lamBar) hEv.1
    (fun t ht ↦ by rw [bertrandLegendreExpr_const_pi_div_two _ _ θ lamBar
      (uniqueDiffOn_of_convex_nontrivial hI hIn t ht), hEv.2 t ht, neg_zero]) hnz

/-- **$N[\theta]$–$T[\theta]$ inverse relation**: if `(γ, ν)` and `(γBar, νBar)` are
`(θ, θ + π / 2)`-mates with `lam` on a nontrivial convex interval `I`, then `(γBar, νBar)` agrees
on `I` with `(nCurve γ ν θ lam, nCurveNormal ν)`, `(γBar, νBar)` and `(γ, ν)` are
`(θ + π / 2, θ)`-mates with `-lam`, `-lam` satisfies `IsTCurveParamOn` along the $N[\theta]$
curve, and applying $T[\theta]$ with `-lam` recovers `(γ, ν)`. -/
theorem nCurve_tCurve_inverse {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ θ)
      (fun _ ↦ θ + Real.pi / 2) lam) :
    AreAngleLegendreMatesWithOn I γBar νBar γ ν
      (fun _ ↦ θ + Real.pi / 2) (fun _ ↦ θ) (fun t ↦ -lam t) ∧
      (∀ t ∈ I, γBar t = nCurve γ ν θ lam t ∧ νBar t = nCurveNormal ν t) ∧
      IsTCurveParamOn I (nCurve γ ν θ lam) (nCurveNormal ν) θ (fun t ↦ -lam t) ∧
      (tCurve (nCurve γ ν θ lam) (nCurveNormal ν) θ (fun t ↦ -lam t),
        tCurveNormal (nCurveNormal ν)) = (γ, ν) := by
  obtain ⟨hsym, hEq, hsm, hExpr⟩ :=
    constAngle_inverse_aux hI hIn hm (nCurvePair_eq_bertrandLegendreOp γ ν θ lam)
  refine ⟨hsym, hEq, ⟨hsm, fun t ht ↦ ?_⟩,
    Prod.ext (tCurve_nCurve_neg γ ν θ lam) (tCurveNormal_nCurveNormal ν)⟩
  simpa only [bertrandLegendreExpr_add_pi_div_two_const _ _ θ _
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)] using hExpr t ht

/-- **Repaired $N[\theta]$–$T[\theta]$ mate composition**: composing $N[\theta]$ (parameter `lam`)
with $T[\theta]$ (parameter `lamBar`) when `lam + lamBar` has dense support yields a `(θ, θ)`-mate
of `(γ, ν)`. -/
theorem nCurve_tCurve_mates_comp {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ}
    {lam lamBar : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ θ)
      (fun _ ↦ θ + Real.pi / 2) lam)
    (hT : IsTCurveParamOn I (nCurve γ ν θ lam) (nCurveNormal ν) θ lamBar)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreAngleLegendreMatesWithOn I γ ν
      (tCurve (nCurve γ ν θ lam) (nCurveNormal ν) θ lamBar)
      (tCurveNormal (nCurveNormal ν))
      (fun _ ↦ θ) (fun _ ↦ θ) (fun t ↦ lam t + lamBar t) :=
  constAngle_mates_comp_aux hI hIn hm (nCurvePair_eq_bertrandLegendreOp γ ν θ lam)
    (tCurvePair_eq_bertrandLegendreOp _ _ θ lamBar) hT.1
    (fun t ht ↦ by rw [bertrandLegendreExpr_add_pi_div_two_const _ _ θ lamBar
      (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)]; exact hT.2 t ht) hnz

/-- **$T[\theta]$–$N[\theta]$ inverse relation**: if `(γ, ν)` and `(γBar, νBar)` are
`(θ + π / 2, θ)`-mates with `lam` on a nontrivial convex interval `I`, then `(γBar, νBar)` agrees
on `I` with `(tCurve γ ν θ lam, tCurveNormal ν)`, `(γBar, νBar)` and `(γ, ν)` are
`(θ, θ + π / 2)`-mates with `-lam`, `-lam` satisfies `IsNCurveParamOn` along the $T[\theta]$
curve, and applying $N[\theta]$ with `-lam` recovers `(γ, ν)`. -/
theorem tCurve_nCurve_inverse {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ} {lam : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ θ + Real.pi / 2)
      (fun _ ↦ θ) lam) :
    AreAngleLegendreMatesWithOn I γBar νBar γ ν
      (fun _ ↦ θ) (fun _ ↦ θ + Real.pi / 2) (fun t ↦ -lam t) ∧
      (∀ t ∈ I, γBar t = tCurve γ ν θ lam t ∧ νBar t = tCurveNormal ν t) ∧
      IsNCurveParamOn I (tCurve γ ν θ lam) (tCurveNormal ν) θ (fun t ↦ -lam t) ∧
      (nCurve (tCurve γ ν θ lam) (tCurveNormal ν) θ (fun t ↦ -lam t),
        nCurveNormal (tCurveNormal ν)) = (γ, ν) := by
  obtain ⟨hsym, hEq, hsm, hExpr⟩ :=
    constAngle_inverse_aux hI hIn hm (tCurvePair_eq_bertrandLegendreOp γ ν θ lam)
  refine ⟨hsym, hEq, ⟨hsm, fun t ht ↦ ?_⟩,
    Prod.ext (nCurve_tCurve_neg γ ν θ lam) (nCurveNormal_tCurveNormal ν)⟩
  simpa only [bertrandLegendreExpr_const_add_pi_div_two _ _ θ _
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht), neg_eq_zero] using hExpr t ht

/-- **Repaired $T[\theta]$–$N[\theta]$ mate composition**: composing $T[\theta]$ (parameter `lam`)
with $N[\theta]$ (parameter `lamBar`) when `lam + lamBar` has dense support yields a
`(θ + π / 2, θ + π / 2)`-mate (`(J(v), J(vBar))`-mate) of `(γ, ν)`. -/
theorem tCurve_nCurve_mates_comp {I : Set ℝ} {γ ν γBar νBar : ℝ → ℝ²} {θ : ℝ}
    {lam lamBar : ℝ → ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hm : AreAngleLegendreMatesWithOn I γ ν γBar νBar (fun _ ↦ θ + Real.pi / 2)
      (fun _ ↦ θ) lam)
    (hN : IsNCurveParamOn I (tCurve γ ν θ lam) (tCurveNormal ν) θ lamBar)
    (hnz : IsNotIdenticallyZeroOn I (fun t ↦ lam t + lamBar t)) :
    AreAngleLegendreMatesWithOn I γ ν
      (nCurve (tCurve γ ν θ lam) (tCurveNormal ν) θ lamBar)
      (nCurveNormal (tCurveNormal ν))
      (fun _ ↦ θ + Real.pi / 2) (fun _ ↦ θ + Real.pi / 2) (fun t ↦ lam t + lamBar t) :=
  constAngle_mates_comp_aux hI hIn hm (tCurvePair_eq_bertrandLegendreOp γ ν θ lam)
    (nCurvePair_eq_bertrandLegendreOp _ _ θ lamBar) hN.1
    (fun t ht ↦ by rw [bertrandLegendreExpr_const_add_pi_div_two _ _ θ lamBar
      (uniqueDiffOn_of_convex_nontrivial hI hIn t ht), hN.2 t ht, neg_zero]) hnz

/-! ### 5. Domain subset $L_S[\theta, \tau]$, relaxed equivalence, and quotient bijection -/

/-- The subset $L_S[\theta, \tau] \subseteq L(I, \mathbb{R}^2 \times S^1)$ of Legendre curves on
`I` admitting at least one smooth solution `lam` of `bertrandLegendreExpr I p.1 p.2 θ τ lam = 0`
on `I`. -/
def bertrandDomainSet (I : Set ℝ) (θ τ : ℝ → ℝ) : Set ((ℝ → ℝ²) × (ℝ → ℝ²)) :=
  { p | IsLegendreCurveOn I p.1 p.2 ∧ ∃ lam : ℝ → ℝ,
      ContDiffOn ℝ ∞ lam I ∧ ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam t = 0 }

theorem bertrandDomainSet_def (I : Set ℝ) (θ τ : ℝ → ℝ) :
    bertrandDomainSet I θ τ = { p | IsLegendreCurveOn I p.1 p.2 ∧
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
        ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam t = 0 } := by rfl

@[simp, grind =] theorem mem_bertrandDomainSet_iff (I : Set ℝ) (θ τ : ℝ → ℝ)
    (p : (ℝ → ℝ²) × (ℝ → ℝ²)) :
    p ∈ bertrandDomainSet I θ τ ↔
      IsLegendreCurveOn I p.1 p.2 ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧
          ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam t = 0 := by rfl

/-- Inclusion $L_S[\theta, \tau] \subseteq L(I, \mathbb{R}^2 \times S^1)$. -/
theorem bertrandDomainSet_subset_legendreCurveSet (I : Set ℝ) (θ τ : ℝ → ℝ) :
    bertrandDomainSet I θ τ ⊆ legendreCurveSet I := fun _ hp ↦ hp.1

/-- First projection of membership in `bertrandDomainSet I θ τ`. -/
theorem bertrandDomainSet_isLegendreCurveOn {I : Set ℝ} {θ τ : ℝ → ℝ}
    (p : bertrandDomainSet I θ τ) : IsLegendreCurveOn I p.1.1 p.1.2 := p.2.1

/-- Relaxed fixed-angle mate relation on `I` with parameter `lam` (dropping
`IsNotIdenticallyZeroOn I lam`, so `lam = 0` is admitted). -/
def AreRelaxedAngleMatesWithOn (I : Set ℝ) (γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²) (α lam : ℝ → ℝ) : Prop :=
  IsLegendreCurveOn I γ₁ ν₁ ∧ IsLegendreCurveOn I γ₂ ν₂ ∧ ContDiffOn ℝ ∞ lam I ∧
    (∀ t ∈ I, γ₂ t = γ₁ t + lam t • planarRot (α t) (ν₁ t)) ∧
    ∀ t ∈ I, planarRot (α t) (ν₁ t) = planarRot (α t) (ν₂ t)

theorem areRelaxedAngleMatesWithOn_def (I : Set ℝ) (γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²) (α lam : ℝ → ℝ) :
    AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam =
      (IsLegendreCurveOn I γ₁ ν₁ ∧ IsLegendreCurveOn I γ₂ ν₂ ∧ ContDiffOn ℝ ∞ lam I ∧
        (∀ t ∈ I, γ₂ t = γ₁ t + lam t • planarRot (α t) (ν₁ t)) ∧
        ∀ t ∈ I, planarRot (α t) (ν₁ t) = planarRot (α t) (ν₂ t)) := by rfl

@[simp, grind =] theorem areRelaxedAngleMatesWithOn_iff (I : Set ℝ) (γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²)
    (α lam : ℝ → ℝ) :
    AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam ↔
      IsLegendreCurveOn I γ₁ ν₁ ∧ IsLegendreCurveOn I γ₂ ν₂ ∧ ContDiffOn ℝ ∞ lam I ∧
        (∀ t ∈ I, γ₂ t = γ₁ t + lam t • planarRot (α t) (ν₁ t)) ∧
        ∀ t ∈ I, planarRot (α t) (ν₁ t) = planarRot (α t) (ν₂ t) := by rfl

/-- Because `planarRot (α t)` is injective, frame alignment at equal angles `(α, α)` is
equivalent to pointwise equality of unit normals `ν₁ t = ν₂ t` on `I`. -/
theorem areRelaxedAngleMatesWithOn_iff_normal_eq (I : Set ℝ) (γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²)
    (α lam : ℝ → ℝ) :
    AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam ↔
      IsLegendreCurveOn I γ₁ ν₁ ∧ IsLegendreCurveOn I γ₂ ν₂ ∧ ContDiffOn ℝ ∞ lam I ∧
        (∀ t ∈ I, γ₂ t = γ₁ t + lam t • planarRot (α t) (ν₁ t)) ∧
        ∀ t ∈ I, ν₁ t = ν₂ t := by
  rw [areRelaxedAngleMatesWithOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ (planarRot (α t)).injective.eq_iff

/-- Every strict `(α, α)`-mate relation implies the relaxed `(α, α)`-mate relation. -/
theorem AreAngleLegendreMatesWithOn.areRelaxedAngleMatesWithOn {I : Set ℝ}
    {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²} {α lam : ℝ → ℝ}
    (h : AreAngleLegendreMatesWithOn I γ₁ ν₁ γ₂ ν₂ α α lam) :
    AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam :=
  ⟨h.1, h.2.1, h.contDiffOn_lam, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Existential relaxed mate relation $\sim[\mathbf{u}, \overline{\mathbf{u}}]$ on `I`. -/
def AreRelaxedAngleMatesOn (I : Set ℝ) (γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²) (α : ℝ → ℝ) : Prop :=
  ∃ lam, AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam

theorem areRelaxedAngleMatesOn_def (I : Set ℝ) (γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²) (α : ℝ → ℝ) :
    AreRelaxedAngleMatesOn I γ₁ ν₁ γ₂ ν₂ α =
      ∃ lam, AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam := by rfl

@[simp, grind =] theorem areRelaxedAngleMatesOn_iff (I : Set ℝ) (γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²)
    (α : ℝ → ℝ) :
    AreRelaxedAngleMatesOn I γ₁ ν₁ γ₂ ν₂ α ↔
      ∃ lam, AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam := by rfl

/-- Any two Legendre curves agreeing pointwise on `I` are relaxed `α`-mates with `lam = 0`. -/
theorem areRelaxedAngleMatesWithOn_zero_of_eq_on {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²}
    (α : ℝ → ℝ) (h₁ : IsLegendreCurveOn I γ₁ ν₁) (h₂ : IsLegendreCurveOn I γ₂ ν₂)
    (hγ : ∀ t ∈ I, γ₁ t = γ₂ t) (hν : ∀ t ∈ I, ν₁ t = ν₂ t) :
    AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α 0 :=
  ⟨h₁, h₂, contDiffOn_const, fun t ht ↦ by simp [hγ t ht], fun t ht ↦ by rw [hν t ht]⟩

/-- Reflexivity of `AreRelaxedAngleMatesOn` on any Legendre curve (witnessed by `lam = 0`). -/
theorem AreRelaxedAngleMatesOn.refl {I : Set ℝ} {γ ν : ℝ → ℝ²} (α : ℝ → ℝ)
    (h : IsLegendreCurveOn I γ ν) : AreRelaxedAngleMatesOn I γ ν γ ν α :=
  ⟨0, areRelaxedAngleMatesWithOn_zero_of_eq_on α h h (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

/-- Symmetry of `AreRelaxedAngleMatesWithOn` via `fun t ↦ -lam t`. -/
theorem AreRelaxedAngleMatesWithOn.symm {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²} {α lam : ℝ → ℝ}
    (h : AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam) :
    AreRelaxedAngleMatesWithOn I γ₂ ν₂ γ₁ ν₁ α (fun t ↦ -lam t) := by
  rcases h with ⟨h₁, h₂, hlam, hrel, hvec⟩
  refine ⟨h₂, h₁, hlam.neg, fun t ht ↦ ?_, fun t ht ↦ (hvec t ht).symm⟩
  rw [hrel t ht, ← hvec t ht, neg_smul, add_neg_cancel_right]

/-- Symmetry of `AreRelaxedAngleMatesOn`. -/
theorem AreRelaxedAngleMatesOn.symm {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ : ℝ → ℝ²} {α : ℝ → ℝ}
    (h : AreRelaxedAngleMatesOn I γ₁ ν₁ γ₂ ν₂ α) :
    AreRelaxedAngleMatesOn I γ₂ ν₂ γ₁ ν₁ α :=
  let ⟨lam, hlam⟩ := h; ⟨fun t ↦ -lam t, hlam.symm⟩

/-- Transitivity of `AreRelaxedAngleMatesWithOn` via `fun t ↦ lam₁ t + lam₂ t`. -/
theorem AreRelaxedAngleMatesWithOn.trans {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ : ℝ → ℝ²}
    {α lam₁ lam₂ : ℝ → ℝ}
    (h₁₂ : AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₂ ν₂ α lam₁)
    (h₂₃ : AreRelaxedAngleMatesWithOn I γ₂ ν₂ γ₃ ν₃ α lam₂) :
    AreRelaxedAngleMatesWithOn I γ₁ ν₁ γ₃ ν₃ α (fun t ↦ lam₁ t + lam₂ t) := by
  rcases h₁₂ with ⟨h₁, _, hlam₁, hrel₁₂, hvec₁₂⟩
  rcases h₂₃ with ⟨_, h₃, hlam₂, hrel₂₃, hvec₂₃⟩
  refine ⟨h₁, h₃, hlam₁.add hlam₂, fun t ht ↦ ?_, fun t ht ↦ (hvec₁₂ t ht).trans (hvec₂₃ t ht)⟩
  rw [hrel₂₃ t ht, hrel₁₂ t ht, ← hvec₁₂ t ht, add_smul, add_assoc]

/-- Transitivity of `AreRelaxedAngleMatesOn`. -/
theorem AreRelaxedAngleMatesOn.trans {I : Set ℝ} {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ : ℝ → ℝ²} {α : ℝ → ℝ}
    (h₁₂ : AreRelaxedAngleMatesOn I γ₁ ν₁ γ₂ ν₂ α)
    (h₂₃ : AreRelaxedAngleMatesOn I γ₂ ν₂ γ₃ ν₃ α) :
    AreRelaxedAngleMatesOn I γ₁ ν₁ γ₃ ν₃ α :=
  let ⟨lam₁, h₁⟩ := h₁₂; let ⟨lam₂, h₂⟩ := h₂₃; ⟨fun t ↦ lam₁ t + lam₂ t, h₁.trans h₂⟩

/-- Equivalence relation $\sim[\mathbf{u}, \overline{\mathbf{u}}]$ on the full Legendre-curve
space `legendreCurveSet I` for angle function `α`. -/
def legendreCurveSetoid (I : Set ℝ) (α : ℝ → ℝ) : Setoid (legendreCurveSet I) where
  r p q := AreRelaxedAngleMatesOn I p.1.1 p.1.2 q.1.1 q.1.2 α
  iseqv := by
    exact ⟨fun p ↦ AreRelaxedAngleMatesOn.refl α p.2,
      fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem legendreCurveSetoid_rel_iff (I : Set ℝ) (α : ℝ → ℝ) (p q : legendreCurveSet I) :
    (legendreCurveSetoid I α).r p q ↔ AreRelaxedAngleMatesOn I p.1.1 p.1.2 q.1.1 q.1.2 α := by rfl

/-- Equivalence relation $\sim[\mathbf{v}, \overline{\mathbf{v}}]$ (using first angle `θ`) on the
domain subset `bertrandDomainSet I θ τ` ($L_S[\theta, \tau]$). Note that
`bertrandDomainSetoid I τ θ` uses first angle `τ`, matching
$L_S[\tau, \theta] / \sim[\mathbf{w}, \overline{\mathbf{w}}]$. -/
instance bertrandDomainSetoid (I : Set ℝ) (θ τ : ℝ → ℝ) : Setoid (bertrandDomainSet I θ τ) where
  r p q := AreRelaxedAngleMatesOn I p.1.1 p.1.2 q.1.1 q.1.2 θ
  iseqv := by
    exact ⟨fun p ↦ AreRelaxedAngleMatesOn.refl θ p.2.1,
      fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =] theorem bertrandDomainSetoid_equiv_iff (I : Set ℝ) (θ τ : ℝ → ℝ)
    (p q : bertrandDomainSet I θ τ) :
    (p ≈ q) ↔ AreRelaxedAngleMatesOn I p.1.1 p.1.2 q.1.1 q.1.2 θ := by rfl

/-- If `p` and `q` are relaxed `θ`-mates with `lamTilde` on `I`, then `bertrandLegendreOp θ τ
(lam - lamTilde) q` agrees pointwise on `I` with `bertrandLegendreOp θ τ lam p`. -/
theorem bertrandLegendreOp_eq_on_of_areRelaxedAngleMatesWithOn {I : Set ℝ}
    {p q : (ℝ → ℝ²) × (ℝ → ℝ²)} {θ τ lam lamTilde : ℝ → ℝ}
    (hrel : AreRelaxedAngleMatesWithOn I p.1 p.2 q.1 q.2 θ lamTilde) :
    ∀ t ∈ I,
      (bertrandLegendreOp θ τ (fun s ↦ lam s - lamTilde s) q).1 t =
        (bertrandLegendreOp θ τ lam p).1 t ∧
        (bertrandLegendreOp θ τ (fun s ↦ lam s - lamTilde s) q).2 t =
          (bertrandLegendreOp θ τ lam p).2 t := by
  obtain ⟨_, _, _, hγ, hν⟩ := (areRelaxedAngleMatesWithOn_iff_normal_eq I p.1 p.2 q.1 q.2
    θ lamTilde).mp hrel
  refine fun t ht ↦ ⟨?_, ?_⟩
  · simp only [bertrandLegendreOp_fst, bertrandMateCurve_apply]
    rw [hγ t ht, ← hν t ht, sub_smul]; abel
  · simp [bertrandLegendreOp_snd, bertrandMateNormal_apply, hν t ht]

/-- **Saturation of $L_S[\theta, \tau]$ under relaxed `θ`-mate equivalence**: if `p ∈
bertrandDomainSet I θ τ` and `AreRelaxedAngleMatesOn I p.1 p.2 q.1 q.2 θ` on a nontrivial convex
interval `I` with smooth `θ, τ`, then `q ∈ bertrandDomainSet I θ τ` (witnessed by `lam -
lamTilde`). -/
theorem mem_bertrandDomainSet_of_areRelaxedAngleMatesOn {I : Set ℝ} {θ τ : ℝ → ℝ}
    {p q : (ℝ → ℝ²) × (ℝ → ℝ²)} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hp : p ∈ bertrandDomainSet I θ τ) (hrel : AreRelaxedAngleMatesOn I p.1 p.2 q.1 q.2 θ) :
    q ∈ bertrandDomainSet I θ τ := by
  obtain ⟨lam, hlam, hEq⟩ := hp.2
  obtain ⟨lamTilde, hrel'⟩ := hrel
  have hOpEq := bertrandLegendreOp_eq_on_of_areRelaxedAngleMatesWithOn (τ := τ) (lam := lam) hrel'
  have hpOp : IsLegendreCurveOn I (bertrandLegendreOp θ τ lam p).1
      (bertrandLegendreOp θ τ lam p).2 :=
    bertrandLegendreOp_mem_legendreCurveSet hI hIn hp.1 hθ hτ hlam hEq
  have hqOp : IsLegendreCurveOn I
      (bertrandLegendreOp θ τ (fun s ↦ lam s - lamTilde s) q).1
      (bertrandLegendreOp θ τ (fun s ↦ lam s - lamTilde s) q).2 :=
    (isLegendreCurveOn_congr_on (fun t ht ↦ (hOpEq t ht).1) (fun t ht ↦ (hOpEq t ht).2)).mpr hpOp
  exact ⟨hrel'.2.1, fun s ↦ lam s - lamTilde s, hlam.sub hrel'.2.2.1,
    (isLegendreCurveOn_bertrandMate hI hIn hrel'.2.1 hθ hτ (hlam.sub hrel'.2.2.1)).mp hqOp⟩

/-- For any Legendre curve `p` on `I` and smooth parameter `lam` solving
`bertrandLegendreExpr I p.1 p.2 θ τ lam = 0` on `I`, `bertrandLegendreOp θ τ lam p` belongs to the
dual domain `bertrandDomainSet I τ θ` (witnessed by `fun t ↦ -lam t`). -/
theorem bertrandLegendreOp_mem_bertrandDomainSet {I : Set ℝ} {θ τ lam : ℝ → ℝ}
    {p : (ℝ → ℝ²) × (ℝ → ℝ²)} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hp : IsLegendreCurveOn I p.1 p.2) (hlam : ContDiffOn ℝ ∞ lam I)
    (hEq : ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam t = 0) :
    bertrandLegendreOp θ τ lam p ∈ bertrandDomainSet I τ θ := by
  have hq : IsLegendreCurveOn I (bertrandLegendreOp θ τ lam p).1
      (bertrandLegendreOp θ τ lam p).2 :=
    bertrandLegendreOp_mem_legendreCurveSet hI hIn hp hθ hτ hlam hEq
  exact ⟨hq, fun t ↦ -lam t, hlam.neg,
    bertrandLegendreExpr_neg_of_legendre hI hIn hp hq hθ hτ hlam⟩

/-- Two valid parameters `lam₁, lam₂` for the same curve `p` produce relaxed `τ`-mates under
`bertrandLegendreOp θ τ`, witnessed by `fun t ↦ lam₂ t - lam₁ t`. -/
theorem areRelaxedAngleMatesWithOn_bertrandLegendreOp_sub {I : Set ℝ} {θ τ lam₁ lam₂ : ℝ → ℝ}
    {p : (ℝ → ℝ²) × (ℝ → ℝ²)} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hp : IsLegendreCurveOn I p.1 p.2)
    (hlam₁ : ContDiffOn ℝ ∞ lam₁ I)
    (hEq₁ : ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam₁ t = 0)
    (hlam₂ : ContDiffOn ℝ ∞ lam₂ I)
    (hEq₂ : ∀ t ∈ I, bertrandLegendreExpr I p.1 p.2 θ τ lam₂ t = 0) :
    AreRelaxedAngleMatesWithOn I
      (bertrandLegendreOp θ τ lam₁ p).1 (bertrandLegendreOp θ τ lam₁ p).2
      (bertrandLegendreOp θ τ lam₂ p).1 (bertrandLegendreOp θ τ lam₂ p).2
      τ (fun t ↦ lam₂ t - lam₁ t) := by
  refine ⟨bertrandLegendreOp_mem_legendreCurveSet hI hIn hp hθ hτ hlam₁ hEq₁,
    bertrandLegendreOp_mem_legendreCurveSet hI hIn hp hθ hτ hlam₂ hEq₂,
    hlam₂.sub hlam₁, fun t _ ↦ ?_, fun _ _ ↦ rfl⟩
  simp only [bertrandLegendreOp_fst, bertrandLegendreOp_snd, bertrandMateCurve_apply,
    planarRot_bertrandMateNormal, sub_smul]
  abel

/-- **Well-definedness of $[L[\theta, \tau]](\gamma, \nu)$**: for every `p : bertrandDomainSet I θ
τ`, there exists a unique class `c : Quotient (bertrandDomainSetoid I τ θ)` such that for *every*
smooth solution `lam` of `bertrandLegendreExpr I p.1.1 p.1.2 θ τ lam = 0` on `I`, the class of
`bertrandLegendreOp θ τ lam p.1` equals `c`. -/
theorem existsUnique_bertrandQuotient_image {I : Set ℝ} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (p : bertrandDomainSet I θ τ) :
    ∃! c : Quotient (bertrandDomainSetoid I τ θ),
      ∀ (lam : ℝ → ℝ) (hlam : ContDiffOn ℝ ∞ lam I)
        (hEq : ∀ t ∈ I, bertrandLegendreExpr I p.1.1 p.1.2 θ τ lam t = 0),
        (⟦⟨bertrandLegendreOp θ τ lam p.1,
          bertrandLegendreOp_mem_bertrandDomainSet hI hIn hθ hτ
            (bertrandDomainSet_isLegendreCurveOn p) hlam hEq⟩⟧ :
            Quotient (bertrandDomainSetoid I τ θ)) = c := by
  obtain ⟨lam₀, hlam₀, hEq₀⟩ := p.2.2
  refine ⟨⟦⟨bertrandLegendreOp θ τ lam₀ p.1,
    bertrandLegendreOp_mem_bertrandDomainSet hI hIn hθ hτ p.2.1 hlam₀ hEq₀⟩⟧,
    fun lam hlam hEq ↦ Quotient.sound ⟨fun t ↦ lam₀ t - lam t,
      areRelaxedAngleMatesWithOn_bertrandLegendreOp_sub hI hIn hθ hτ p.2.1 hlam hEq hlam₀ hEq₀⟩,
    fun c hc ↦ (hc lam₀ hlam₀ hEq₀).symm⟩

/-- The well-defined mapping $[L[\theta, \tau]] : L_S[\theta, \tau] \to L_S[\tau, \theta] /
\sim[\mathbf{w}, \overline{\mathbf{w}}]$. -/
noncomputable def bertrandToQuotientMap (I : Set ℝ) (θ τ : ℝ → ℝ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (p : bertrandDomainSet I θ τ) : Quotient (bertrandDomainSetoid I τ θ) :=
  (existsUnique_bertrandQuotient_image hI hIn hθ hτ p).choose

/-- Parameter-independent evaluation of `bertrandToQuotientMap`: any valid smooth solution `lam`
of `bertrandLegendreExpr = 0` computes `bertrandToQuotientMap I θ τ hI hIn hθ hτ p`. -/
theorem bertrandToQuotientMap_eq_mk {I : Set ℝ} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (p : bertrandDomainSet I θ τ) {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I)
    (hEq : ∀ t ∈ I, bertrandLegendreExpr I p.1.1 p.1.2 θ τ lam t = 0) :
    bertrandToQuotientMap I θ τ hI hIn hθ hτ p =
      ⟦⟨bertrandLegendreOp θ τ lam p.1,
        bertrandLegendreOp_mem_bertrandDomainSet hI hIn hθ hτ
          (bertrandDomainSet_isLegendreCurveOn p) hlam hEq⟩⟧ :=
  ((existsUnique_bertrandQuotient_image hI hIn hθ hτ p).choose_spec.1 lam hlam hEq).symm

/-- `bertrandToQuotientMap` respects the relaxed `θ`-mate equivalence relation on
`bertrandDomainSet I θ τ`. -/
theorem bertrandToQuotientMap_congr {I : Set ℝ} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    {p q : bertrandDomainSet I θ τ} (hpq : p ≈ q) :
    bertrandToQuotientMap I θ τ hI hIn hθ hτ p =
      bertrandToQuotientMap I θ τ hI hIn hθ hτ q := by
  obtain ⟨lam, hlam, hEq⟩ := p.2.2
  obtain ⟨lamTilde, hrel⟩ := hpq
  have hOpEq := bertrandLegendreOp_eq_on_of_areRelaxedAngleMatesWithOn (τ := τ) (lam := lam) hrel
  have hpOp := bertrandLegendreOp_mem_legendreCurveSet hI hIn p.2.1 hθ hτ hlam hEq
  have hqOp : IsLegendreCurveOn I
      (bertrandLegendreOp θ τ (fun s ↦ lam s - lamTilde s) q.1).1
      (bertrandLegendreOp θ τ (fun s ↦ lam s - lamTilde s) q.1).2 :=
    (isLegendreCurveOn_congr_on (fun t ht ↦ (hOpEq t ht).1) (fun t ht ↦ (hOpEq t ht).2)).mpr hpOp
  have hEq' : ∀ t ∈ I,
      bertrandLegendreExpr I q.1.1 q.1.2 θ τ (fun s ↦ lam s - lamTilde s) t = 0 :=
    (isLegendreCurveOn_bertrandMate hI hIn q.2.1 hθ hτ (hlam.sub hrel.2.2.1)).mp hqOp
  rw [bertrandToQuotientMap_eq_mk hI hIn hθ hτ p hlam hEq,
    bertrandToQuotientMap_eq_mk hI hIn hθ hτ q (hlam.sub hrel.2.2.1) hEq']
  exact Quotient.sound ⟨0, areRelaxedAngleMatesWithOn_zero_of_eq_on τ hpOp hqOp
    (fun t ht ↦ (hOpEq t ht).1.symm) (fun t ht ↦ (hOpEq t ht).2.symm)⟩

/-- Induced quotient map $[L[\theta, \tau]] : (L_S[\theta, \tau] / \sim[\mathbf{v},
\overline{\mathbf{v}}]) \to (L_S[\tau, \theta] / \sim[\mathbf{w}, \overline{\mathbf{w}}])$. -/
noncomputable def bertrandQuotientMap (I : Set ℝ) (θ τ : ℝ → ℝ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    Quotient (bertrandDomainSetoid I θ τ) → Quotient (bertrandDomainSetoid I τ θ) :=
  Quotient.lift (bertrandToQuotientMap I θ τ hI hIn hθ hτ)
    (fun _ _ ↦ bertrandToQuotientMap_congr hI hIn hθ hτ)

@[simp, grind =] theorem bertrandQuotientMap_mk (I : Set ℝ) (θ τ : ℝ → ℝ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (p : bertrandDomainSet I θ τ) :
    bertrandQuotientMap I θ τ hI hIn hθ hτ ⟦p⟧ =
      bertrandToQuotientMap I θ τ hI hIn hθ hτ p := by rfl

/-- Evaluation of `bertrandQuotientMap` on `⟦p⟧` using any valid smooth parameter `lam`. -/
theorem bertrandQuotientMap_mk_eq_mk {I : Set ℝ} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (p : bertrandDomainSet I θ τ) {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I)
    (hEq : ∀ t ∈ I, bertrandLegendreExpr I p.1.1 p.1.2 θ τ lam t = 0) :
    bertrandQuotientMap I θ τ hI hIn hθ hτ ⟦p⟧ =
      ⟦⟨bertrandLegendreOp θ τ lam p.1,
        bertrandLegendreOp_mem_bertrandDomainSet hI hIn hθ hτ
          (bertrandDomainSet_isLegendreCurveOn p) hlam hEq⟩⟧ :=
  bertrandToQuotientMap_eq_mk hI hIn hθ hτ p hlam hEq

/-- `bertrandQuotientMap I τ θ` is the two-sided inverse of `bertrandQuotientMap I θ τ`. -/
theorem bertrandQuotientMap_comp_inv {I : Set ℝ} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (x : Quotient (bertrandDomainSetoid I θ τ)) :
    bertrandQuotientMap I τ θ hI hIn hτ hθ (bertrandQuotientMap I θ τ hI hIn hθ hτ x) = x := by
  refine Quotient.inductionOn x fun p ↦ ?_
  obtain ⟨lam, hlam, hEq⟩ := p.2.2
  have hmem := bertrandLegendreOp_mem_bertrandDomainSet hI hIn hθ hτ
    (bertrandDomainSet_isLegendreCurveOn p) hlam hEq
  have hEqNeg := bertrandLegendreExpr_neg_of_legendre hI hIn p.2.1 hmem.1 hθ hτ hlam
  rw [bertrandQuotientMap_mk_eq_mk hI hIn hθ hτ p hlam hEq,
    bertrandQuotientMap_mk_eq_mk hI hIn hτ hθ ⟨bertrandLegendreOp θ τ lam p.1, hmem⟩ hlam.neg
      hEqNeg]
  exact congrArg Quotient.mk' (Subtype.ext (bertrandLegendreOp_inv θ τ lam p.1))

/-- **Bijectivity of the induced Bertrand Legendre quotient map**: `[L[θ, τ]]` is a bijection
between $L_S[\theta, \tau] / \sim[\mathbf{v}, \overline{\mathbf{v}}]$ and
$L_S[\tau, \theta] / \sim[\mathbf{w}, \overline{\mathbf{w}}]$. -/
theorem bijective_bertrandQuotientMap {I : Set ℝ} {θ τ : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    Function.Bijective (bertrandQuotientMap I θ τ hI hIn hθ hτ) :=
  ⟨Function.LeftInverse.injective (bertrandQuotientMap_comp_inv hI hIn hθ hτ),
    Function.LeftInverse.surjective (bertrandQuotientMap_comp_inv hI hIn hτ hθ)⟩

/-- Canonical equivalence `(L_S[θ, τ] / ~[v, vBar]) ≃ (L_S[τ, θ] / ~[w, wBar])` induced by
`bertrandQuotientMap`. -/
noncomputable def bertrandQuotientEquiv (I : Set ℝ) (θ τ : ℝ → ℝ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    Quotient (bertrandDomainSetoid I θ τ) ≃ Quotient (bertrandDomainSetoid I τ θ) where
  toFun := bertrandQuotientMap I θ τ hI hIn hθ hτ
  invFun := bertrandQuotientMap I τ θ hI hIn hτ hθ
  left_inv := bertrandQuotientMap_comp_inv hI hIn hθ hτ
  right_inv := bertrandQuotientMap_comp_inv hI hIn hτ hθ

@[simp, grind =] theorem bertrandQuotientEquiv_apply (I : Set ℝ) (θ τ : ℝ → ℝ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (x : Quotient (bertrandDomainSetoid I θ τ)) :
    bertrandQuotientEquiv I θ τ hI hIn hθ hτ x =
      bertrandQuotientMap I θ τ hI hIn hθ hτ x := by rfl

@[simp, grind =] theorem bertrandQuotientEquiv_symm_apply (I : Set ℝ) (θ τ : ℝ → ℝ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (y : Quotient (bertrandDomainSetoid I τ θ)) :
    (bertrandQuotientEquiv I θ τ hI hIn hθ hτ).symm y =
      bertrandQuotientMap I τ θ hI hIn hτ hθ y := by rfl

/-! ### 6. Concrete non-vacuity and non-singleton quotient-class witnesses -/

/-- `(unitCircle, unitCircle)` belongs to `bertrandDomainSet univ (fun _ ↦ π / 2) (fun _ ↦ 0)`. -/
theorem unitCircle_mem_bertrandDomainSet :
    (unitCircle, unitCircle) ∈
      bertrandDomainSet univ (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) := by
  obtain ⟨hUnit, _, hβUnit, _⟩ := isLegendreCurveOn_unitCircle
  refine ⟨hUnit, fun t ↦ -t, contDiffOn_id.neg, fun t _ ↦ ?_⟩
  have hd : deriv (fun s : ℝ ↦ -s) t = -1 := (hasDerivAt_id' t).neg.deriv
  rw [bertrandLegendreExpr_pi_div_two_zero unitCircle unitCircle (fun s ↦ -s)
    uniqueDiffWithinAt_univ, hβUnit t, derivWithin_univ, hd]; ring

/-- **Concrete non-vacuity and non-singleton equivalence class check**: on `univ` at angles
`(π / 2, 0)`, the involute `circleInvolute` (`c = 0`, `lam t = -t`) and the shifted involute
`fun t ↦ circleInvolute t + rot90 (unitCircle t)` (`c = 1`, `lam t = 1 - t`) are distinct curves
in `bertrandDomainSet univ (fun _ ↦ 0) (fun _ ↦ π / 2)` that lie in the *same*
`bertrandDomainSetoid` equivalence class, and `bertrandQuotientEquiv` maps
`⟦(unitCircle, unitCircle)⟧` to that common involute class. -/
theorem unitCircle_bertrandQuotient_nonvacuity :
    let q₀ : (ℝ → ℝ²) × (ℝ → ℝ²) := (circleInvolute, fun t ↦ rot90 (unitCircle t))
    let q₁ : (ℝ → ℝ²) × (ℝ → ℝ²) :=
      (fun t ↦ circleInvolute t + rot90 (unitCircle t), fun t ↦ rot90 (unitCircle t))
    q₀ ≠ q₁ ∧
      ∃ (hq₀ : q₀ ∈ bertrandDomainSet univ (fun _ ↦ 0) (fun _ ↦ Real.pi / 2))
        (hq₁ : q₁ ∈ bertrandDomainSet univ (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)),
        (⟨q₀, hq₀⟩ : bertrandDomainSet univ (fun _ ↦ 0) (fun _ ↦ Real.pi / 2)) ≈ ⟨q₁, hq₁⟩ ∧
          bertrandQuotientEquiv univ (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) convex_univ
            nontrivial_univ contDiffOn_const contDiffOn_const
            ⟦⟨(unitCircle, unitCircle), unitCircle_mem_bertrandDomainSet⟩⟧ = ⟦⟨q₀, hq₀⟩⟧ ∧
          bertrandQuotientEquiv univ (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) convex_univ
            nontrivial_univ contDiffOn_const contDiffOn_const
            ⟦⟨(unitCircle, unitCircle), unitCircle_mem_bertrandDomainSet⟩⟧ = ⟦⟨q₁, hq₁⟩⟧ := by
  dsimp only
  obtain ⟨hUnit, _, hβUnit, _⟩ := isLegendreCurveOn_unitCircle
  have hne : ((circleInvolute, fun t ↦ rot90 (unitCircle t)) : (ℝ → ℝ²) × (ℝ → ℝ²)) ≠
      (fun t ↦ circleInvolute t + rot90 (unitCircle t), fun t ↦ rot90 (unitCircle t)) := by
    intro heq
    have h0 := congrArg (fun p : (ℝ → ℝ²) × (ℝ → ℝ²) ↦ p.1 0 1) heq
    simp [circleInvolute_def] at h0
  have hEq₀ : ∀ t ∈ (univ : Set ℝ),
      bertrandLegendreExpr univ unitCircle unitCircle (fun _ ↦ Real.pi / 2) (fun _ ↦ 0)
        (fun s ↦ -s) t = 0 := fun t _ ↦ by
    have hd : deriv (fun s : ℝ ↦ -s) t = -1 := (hasDerivAt_id' t).neg.deriv
    rw [bertrandLegendreExpr_pi_div_two_zero unitCircle unitCircle (fun s ↦ -s)
      uniqueDiffWithinAt_univ, hβUnit t, derivWithin_univ, hd]; ring
  have hEq₁ : ∀ t ∈ (univ : Set ℝ),
      bertrandLegendreExpr univ unitCircle unitCircle (fun _ ↦ Real.pi / 2) (fun _ ↦ 0)
        (fun s ↦ 1 - s) t = 0 := fun t _ ↦ by
    have hd : deriv (fun s : ℝ ↦ 1 - s) t = -1 := by simp
    rw [bertrandLegendreExpr_pi_div_two_zero unitCircle unitCircle (fun s ↦ 1 - s)
      uniqueDiffWithinAt_univ, hβUnit t, derivWithin_univ, hd]; ring
  have hOp₀ : bertrandLegendreOp (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun s ↦ -s)
      (unitCircle, unitCircle) = (circleInvolute, fun t ↦ rot90 (unitCircle t)) := by
    ext t i
    · simp [bertrandMateCurve_apply, circleInvolute_def, sub_eq_add_neg, neg_smul]
    · simp [bertrandMateNormal_apply]
  have hOp₁ : bertrandLegendreOp (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun s ↦ 1 - s)
      (unitCircle, unitCircle) =
      (fun t ↦ circleInvolute t + rot90 (unitCircle t), fun t ↦ rot90 (unitCircle t)) := by
    ext t i
    · simp only [bertrandLegendreOp_fst, bertrandMateCurve_apply, planarRot_pi_div_two_apply,
        circleInvolute_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp [bertrandMateNormal_apply]
  have hq₀ : (circleInvolute, fun t ↦ rot90 (unitCircle t)) ∈
      bertrandDomainSet univ (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) :=
    hOp₀ ▸ bertrandLegendreOp_mem_bertrandDomainSet convex_univ nontrivial_univ
      contDiffOn_const contDiffOn_const hUnit contDiffOn_id.neg hEq₀
  have hq₁ : (fun t ↦ circleInvolute t + rot90 (unitCircle t), fun t ↦ rot90 (unitCircle t)) ∈
      bertrandDomainSet univ (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) :=
    hOp₁ ▸ bertrandLegendreOp_mem_bertrandDomainSet convex_univ nontrivial_univ
      contDiffOn_const contDiffOn_const hUnit (contDiffOn_const.sub contDiffOn_id) hEq₁
  let u₀ : bertrandDomainSet univ (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) :=
    ⟨(unitCircle, unitCircle), unitCircle_mem_bertrandDomainSet⟩
  have himg₀ : bertrandQuotientEquiv univ (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) convex_univ
      nontrivial_univ contDiffOn_const contDiffOn_const ⟦u₀⟧ =
      ⟦⟨(circleInvolute, fun t ↦ rot90 (unitCircle t)), hq₀⟩⟧ := by
    rw [bertrandQuotientEquiv_apply, bertrandQuotientMap_mk_eq_mk convex_univ nontrivial_univ
      contDiffOn_const contDiffOn_const u₀ contDiffOn_id.neg hEq₀]
    exact congrArg Quotient.mk' (Subtype.ext hOp₀)
  have himg₁ : bertrandQuotientEquiv univ (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) convex_univ
      nontrivial_univ contDiffOn_const contDiffOn_const ⟦u₀⟧ =
      ⟦⟨(fun t ↦ circleInvolute t + rot90 (unitCircle t), fun t ↦ rot90 (unitCircle t)),
        hq₁⟩⟧ := by
    rw [bertrandQuotientEquiv_apply, bertrandQuotientMap_mk_eq_mk convex_univ nontrivial_univ
      contDiffOn_const contDiffOn_const u₀ (contDiffOn_const.sub contDiffOn_id) hEq₁]
    exact congrArg Quotient.mk' (Subtype.ext hOp₁)
  exact ⟨hne, hq₀, hq₁, Quotient.exact (himg₀.symm.trans himg₁), himg₀, himg₁⟩

end Papers.arxiv_2604_07905
