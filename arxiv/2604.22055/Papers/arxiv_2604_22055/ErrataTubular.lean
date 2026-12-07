module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2604_22055.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples for Uniform Global Tubular Domain (`arXiv:2604.22055v1`)

Formal counterexamples for Proposition 4.1 of `arXiv:2604.22055v1`,
built under standard Lean axioms:

1. **Counterexample 1a**: `ConstraintAssumptions ξ` alone (which bounds `∇²ξ` only on `M`) does
   not imply `AmbientHessianAssumptions ξ` or any positive uniform tubular radius `τ > 0` on a
   non-compact manifold `M` (`δ(x) = (1 + x²)⁻¹/²`, smoothed pinch profile between `y = ±δ(x)`).
   For every `τ > 0`, `tubularDomain M τ` contains medial-axis points outside `Metric.unpSet M`,
   and `normalBundleInv ξ` fails injectivity on `{(q, v) | q ∈ M ∧ ‖v‖ < τ}` inside
   `tubularDomain M τ`.
2. **Counterexample 1b**: Even for the linear constraint `ξ(q) = 2 • q` on `ℝ¹` satisfying both
   `ConstraintAssumptions` and `AmbientHessianAssumptions`, `‖v‖ < 1` does not imply
   `normalBundleInv ξ (0, v) ∈ tubularDomain M 1`; the fiber norm condition in
   Proposition 4.1 must be `‖normalGrad ξ q v‖ < τ`.

## Main declarations

- `Papers.arxiv_2604_22055.ce1aDelta`, `Papers.arxiv_2604_22055.ce1aG`,
  `Papers.arxiv_2604_22055.ce1aConstraint`: Planar smoothed-pinch constraint map.
- `Papers.arxiv_2604_22055.ce1a_mem_implicitManifold_iff`: Characterization of the two smooth
  branches `y = ±δ(x)` of `implicitManifold ce1aConstraint`.
- `Papers.arxiv_2604_22055.ce1a_constraintAssumptions`: Proof that `ce1aConstraint` satisfies
  `ConstraintAssumptions`.
- `Papers.arxiv_2604_22055.ce1a_not_ambientHessianAssumptions`: Proof that `ce1aConstraint`
  violates `AmbientHessianAssumptions`.
- `Papers.arxiv_2604_22055.ce1a_counterexample_tubular`: Failure of unique nearest-point
  projection in `tubularDomain M τ` for every `τ > 0`.
- `Papers.arxiv_2604_22055.ce1a_counterexample_normalBundleInv`: Failure of injectivity of
  `normalBundleInv` on `{(q, v) | q ∈ M ∧ ‖v‖ < τ}` inside `tubularDomain M τ` for every `τ > 0`.
- `Papers.arxiv_2604_22055.ce1bConstraint`,
  `Papers.arxiv_2604_22055.ce1b_implicitManifold`,
  `Papers.arxiv_2604_22055.ce1b_constraintAssumptions`,
  `Papers.arxiv_2604_22055.ce1b_ambientHessianAssumptions`,
  `Papers.arxiv_2604_22055.ce1b_counterexample_norm_vs_image`: Linear scaling counterexample
  comparing `‖v‖ < τ` against `‖normalGrad ξ q v‖ < τ`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Proposition 4.1.

## Formalization Notes

Records compiling counterexamples 1a and 1b for Proposition 4.1 in `arXiv:2604.22055v1`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal InnerProductSpace Real

section Helpers

private lemma eucl2_sq_norm (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma eucl2_ext_inner {p q : EuclideanSpace ℝ (Fin 2)} :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  ring

private lemma eucl1_norm_sq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = v 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma eucl1_norm (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v 0| := by
  rw [← Real.sqrt_sq (norm_nonneg v), eucl1_norm_sq, Real.sqrt_sq_eq_abs]

private lemma norm_eucl_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [PiLp.norm_single]

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

@[simp]
private lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by
  simp [vec2]

@[simp]
private lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by
  simp [vec2]

private lemma norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [eucl2_sq_norm, vec2_zero, vec2_one]

private lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]

private lemma hasFDerivAt_eucl2_coord0 (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_eucl2_coord1 (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
  (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma normalGrad_fin1_apply
    {ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    {q : EuclideanSpace ℝ (Fin 2)} (hξ : DifferentiableAt ℝ ξ q)
    (v : EuclideanSpace ℝ (Fin 1)) :
    normalGrad ξ q v = v 0 • gradient (coordConstraint ξ 0) q := by
  rw [normalGrad_apply_eq_sum hξ v, Fin.sum_univ_one]

private lemma norm_fderiv_gradient_le_of_eq_on_open
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ U)
    (heq : ∀ p ∈ U, f p = g p) :
    fderiv ℝ (gradient f) q = fderiv ℝ (gradient g) q ∧
      gradient f q = gradient g q := by
  have hfg : f =ᶠ[𝓝 q] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hq, heq⟩
  have hgrad : gradient f =ᶠ[𝓝 q] gradient g := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hq, fun p hp ↦ ?_⟩
    have hp_eq : f =ᶠ[𝓝 p] g :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hp, heq⟩
    simp only [gradient, hp_eq.fderiv_eq]
  exact ⟨hgrad.fderiv_eq, hgrad.eq_of_nhds⟩

end Helpers

section Counterexample1a

/-- Smooth separation profile `δ(x) = 1 / √(1 + x²)` for Counterexample 1a. -/
noncomputable def ce1aDelta (x : ℝ) : ℝ :=
  1 / √(1 + x ^ 2)

lemma ce1aDelta_def : ce1aDelta = fun x : ℝ ↦ 1 / √(1 + x ^ 2) := by
  rfl

lemma ce1aDelta_apply (x : ℝ) : ce1aDelta x = 1 / √(1 + x ^ 2) := by
  rfl

lemma ce1aDelta_pos (x : ℝ) : 0 < ce1aDelta x := by
  rw [ce1aDelta_apply]
  positivity

lemma ce1aDelta_le_one (x : ℝ) : ce1aDelta x ≤ 1 := by
  rw [ce1aDelta_apply, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])

private lemma ce1aDelta_lt_of_gt {x τ : ℝ} (hτ : 0 < τ) (hx : 1 / τ ≤ x) :
    ce1aDelta x < τ := by
  rw [ce1aDelta_apply, one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by positivity)) hτ]
  have h1 : τ⁻¹ ^ 2 < 1 + x ^ 2 := by
    have hinv : τ⁻¹ ≤ x := by simpa [one_div] using hx
    have hsq : τ⁻¹ ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [inv_pos.mpr hτ]) hinv
    linarith
  exact Real.lt_sqrt_of_sq_lt h1

private noncomputable def ce1aDeltaDeriv (x : ℝ) : ℝ :=
  -x / ((1 + x ^ 2) * √(1 + x ^ 2))

private lemma ce1aDeltaDeriv_def :
    ce1aDeltaDeriv = fun x : ℝ ↦ -x / ((1 + x ^ 2) * √(1 + x ^ 2)) := by
  rfl

private lemma ce1aDeltaDeriv_apply (x : ℝ) :
    ce1aDeltaDeriv x = -x / ((1 + x ^ 2) * √(1 + x ^ 2)) := by
  rfl

private noncomputable def ce1aDeltaDeriv2 (x : ℝ) : ℝ :=
  (2 * x ^ 2 - 1) / ((1 + x ^ 2) ^ 2 * √(1 + x ^ 2))

private lemma ce1aDeltaDeriv2_apply (x : ℝ) :
    ce1aDeltaDeriv2 x = (2 * x ^ 2 - 1) / ((1 + x ^ 2) ^ 2 * √(1 + x ^ 2)) := by
  rfl

private lemma hasDerivAt_ce1aDelta (x : ℝ) :
    HasDerivAt ce1aDelta (ce1aDeltaDeriv x) x := by
  rw [ce1aDelta_def]
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hs : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (x / √(1 + x ^ 2)) x := by
    convert hbase.sqrt hu.ne' using 1
    field_simp
  have hinv : HasDerivAt (fun t : ℝ ↦ (√(1 + t ^ 2))⁻¹) (ce1aDeltaDeriv x) x := by
    convert hsqrt.inv hs using 1
    rw [ce1aDeltaDeriv_apply, Real.sq_sqrt hu.le]
    field_simp
  simpa [one_div] using hinv

private lemma contDiff_ce1aDelta : ContDiff ℝ (⊤ : ℕ∞) ce1aDelta := by
  rw [ce1aDelta_def]
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 + x ^ 2) := by fun_prop
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ √(1 + x ^ 2)) :=
    hbase.sqrt fun x ↦ by positivity
  exact (contDiff_const (c := (1 : ℝ))).div hsqrt
    fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma hasDerivAt_ce1aDeltaDeriv (x : ℝ) :
    HasDerivAt ce1aDeltaDeriv (ce1aDeltaDeriv2 x) x := by
  rw [ce1aDeltaDeriv_def]
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hs : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (x / √(1 + x ^ 2)) x := by
    convert hu_deriv.sqrt hu.ne' using 1
    field_simp
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * √(1 + t ^ 2))
      (3 * x * √(1 + x ^ 2)) x := by
    have hprod := hu_deriv.mul hsqrt
    convert hprod using 1
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hu.le
    field_simp
    rw [hsq]
    ring
  have hnum : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have hq := hnum.div hden (mul_ne_zero hu.ne' hs)
  convert hq using 1
  have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hu.le
  rw [ce1aDeltaDeriv2_apply]
  field_simp
  nlinarith [hsq]

private lemma abs_ce1aDeltaDeriv_le_one (x : ℝ) : |ce1aDeltaDeriv x| ≤ 1 := by
  rw [ce1aDeltaDeriv_apply, abs_div, abs_neg]
  have hu : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hs : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr hu
  have hden : 0 < (1 + x ^ 2) * √(1 + x ^ 2) := by positivity
  rw [abs_of_pos hden, div_le_one hden]
  have hx_le : |x| ≤ 1 + x ^ 2 := by
    nlinarith [abs_nonneg x, sq_abs x]
  exact hx_le.trans (le_mul_of_one_le_right (by positivity) hs)

private lemma abs_ce1aDeltaDeriv2_le_two (x : ℝ) : |ce1aDeltaDeriv2 x| ≤ 2 := by
  rw [ce1aDeltaDeriv2_apply, abs_div]
  have hu : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hs : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr hu
  have hden : 0 < (1 + x ^ 2) ^ 2 * √(1 + x ^ 2) := by positivity
  rw [abs_of_pos hden, div_le_iff₀ hden]
  have hnum : |2 * x ^ 2 - 1| ≤ 2 * (1 + x ^ 2) := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg x]
  have hmul : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 * √(1 + x ^ 2) := by
    have h1 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) hs)
  linarith

/-- Smooth pinch profile `g(t) = t (2 · smoothTransition (t + 1/2) - 1) - 1` joining
`-t - 1` for `t ≤ -1/2` to `t - 1` for `t ≥ 1/2`. -/
noncomputable def ce1aG (t : ℝ) : ℝ :=
  t * (2 * Real.smoothTransition (t + 1 / 2) - 1) - 1

lemma ce1aG_def :
    ce1aG = fun t : ℝ ↦ t * (2 * Real.smoothTransition (t + 1 / 2) - 1) - 1 := by
  rfl

lemma ce1aG_apply (t : ℝ) :
    ce1aG t = t * (2 * Real.smoothTransition (t + 1 / 2) - 1) - 1 := by
  rfl

lemma ce1aG_eq_sub_one {t : ℝ} (ht : 1 / 2 ≤ t) : ce1aG t = t - 1 := by
  rw [ce1aG_apply, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma ce1aG_eq_neg_sub_one {t : ℝ} (ht : t ≤ -(1 / 2)) : ce1aG t = -t - 1 := by
  rw [ce1aG_apply, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma ce1aG_eq_zero_iff (t : ℝ) : ce1aG t = 0 ↔ t = 1 ∨ t = -1 := by
  rcases le_or_gt (1 / 2) t with ht1 | ht1
  · rw [ce1aG_eq_sub_one ht1]
    constructor
    · intro h
      left
      linarith
    · rintro (rfl | rfl) <;> linarith
  · rcases le_or_gt t (-(1 / 2)) with ht2 | ht2
    · rw [ce1aG_eq_neg_sub_one ht2]
      constructor
      · intro h
        right
        linarith
      · rintro (rfl | rfl) <;> linarith
    · have h0 := Real.smoothTransition.nonneg (t + 1 / 2)
      have h1 := Real.smoothTransition.le_one (t + 1 / 2)
      have habs : |2 * Real.smoothTransition (t + 1 / 2) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have ht_abs : |t| < 1 / 2 := abs_lt.mpr ⟨ht2, ht1⟩
      have hmul : t * (2 * Real.smoothTransition (t + 1 / 2) - 1) < 1 / 2 := by
        calc t * (2 * Real.smoothTransition (t + 1 / 2) - 1)
          _ ≤ |t * (2 * Real.smoothTransition (t + 1 / 2) - 1)| := le_abs_self _
          _ = |t| * |2 * Real.smoothTransition (t + 1 / 2) - 1| := abs_mul _ _
          _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          _ < 1 / 2 := by linarith
      have hneg : ce1aG t < 0 := by
        rw [ce1aG_apply]
        linarith
      exact ⟨fun h ↦ (hneg.ne h).elim, by rintro (rfl | rfl) <;> linarith⟩

/-- Planar constraint `ξ(x, y) = δ(x) · g(y / δ(x))` satisfying `ConstraintAssumptions`
but violating `AmbientHessianAssumptions` and every uniform tubular radius `τ > 0`. -/
noncomputable def ce1aConstraint (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  (ce1aDelta (p 0) * ce1aG (p 1 / ce1aDelta (p 0))) • EuclideanSpace.single 0 1

lemma ce1aConstraint_def :
    ce1aConstraint = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (ce1aDelta (p 0) * ce1aG (p 1 / ce1aDelta (p 0))) •
        EuclideanSpace.single 0 1 := by
  rfl

@[simp]
lemma ce1aConstraint_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ce1aConstraint p =
      (ce1aDelta (p 0) * ce1aG (p 1 / ce1aDelta (p 0))) •
        EuclideanSpace.single 0 1 := by
  rfl

lemma ce1a_coordConstraint_apply (p : EuclideanSpace ℝ (Fin 2)) :
    coordConstraint ce1aConstraint 0 p =
      ce1aDelta (p 0) * ce1aG (p 1 / ce1aDelta (p 0)) := by
  simp [coordConstraint_apply, ce1aConstraint_apply]

theorem ce1a_mem_implicitManifold_iff (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ implicitManifold ce1aConstraint ↔
      q 1 = ce1aDelta (q 0) ∨ q 1 = -ce1aDelta (q 0) := by
  rw [mem_implicitManifold_iff]
  have hδ : ce1aDelta (q 0) ≠ 0 := (ce1aDelta_pos (q 0)).ne'
  have hcoord : ce1aConstraint q = 0 ↔ coordConstraint ce1aConstraint 0 q = 0 := by
    rw [ce1a_coordConstraint_apply, ce1aConstraint_apply, smul_eq_zero]
    simp
  rw [hcoord, ce1a_coordConstraint_apply, mul_eq_zero, or_iff_right hδ, ce1aG_eq_zero_iff]
  constructor
  · rintro (h | h)
    · left; exact (div_eq_one_iff_eq hδ).mp h
    · right; rw [div_eq_iff hδ] at h; linarith
  · rintro (h | h)
    · left; exact (div_eq_one_iff_eq hδ).mpr h
    · right; rw [h]; field_simp

private lemma contDiff_ce1aG : ContDiff ℝ (⊤ : ℕ∞) ce1aG := by
  rw [ce1aG_def]
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t + (1 / 2 : ℝ)) :=
    contDiff_id.add (contDiff_const (c := (1 / 2 : ℝ)))
  have hinner : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ (2 : ℝ) * Real.smoothTransition (t + 1 / 2) - (1 : ℝ)) :=
    ((contDiff_const (c := (2 : ℝ))).mul (hst.comp hshift)).sub
      (contDiff_const (c := (1 : ℝ)))
  exact (contDiff_id.mul hinner).sub (contDiff_const (c := (1 : ℝ)))

private lemma ce1a_contDiff : ContDiff ℝ (⊤ : ℕ∞) ce1aConstraint := by
  rw [ce1aConstraint_def]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hδ : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ ce1aDelta (p 0)) :=
    contDiff_ce1aDelta.comp hp0
  have hratio : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 / ce1aDelta (p 0)) :=
    hp1.div hδ fun p ↦ (ce1aDelta_pos (p 0)).ne'
  have hprod : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ce1aDelta (p 0) * ce1aG (p 1 / ce1aDelta (p 0))) :=
    hδ.mul (contDiff_ce1aG.comp hratio)
  exact hprod.smul (contDiff_const (c := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))

private noncomputable def ce1aBranch (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s * p 1 - ce1aDelta (p 0)

private lemma ce1aBranch_def (s : ℝ) :
    ce1aBranch s = fun p : EuclideanSpace ℝ (Fin 2) ↦ s * p 1 - ce1aDelta (p 0) := by
  rfl

private lemma ce1aBranch_apply (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ce1aBranch s p = s * p 1 - ce1aDelta (p 0) := by
  rfl

private lemma hasGradientAt_ce1aBranch (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (ce1aBranch s)
      ((-ce1aDeltaDeriv (p 0)) • EuclideanSpace.single 0 1 +
        s • EuclideanSpace.single 1 1) p := by
  rw [hasGradientAt_iff_hasFDerivAt, ce1aBranch_def]
  have hp0 := hasFDerivAt_eucl2_coord0 p
  have hp1 := hasFDerivAt_eucl2_coord1 p
  have hδ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ce1aDelta (x 0))
      ((ce1aDeltaDeriv (p 0)) • (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p := by
    refine ((hasDerivAt_ce1aDelta (p 0)).comp_hasFDerivAt p hp0).congr_fderiv ?_
    ext v
    simp
  have hfull := (hp1.const_smul s).sub hδ
  refine hfull.congr_fderiv ?_
  ext h
  simp [eucl2_ext_inner]
  ring

private lemma fderiv_gradient_ce1aBranch (s : ℝ) (q h : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient (ce1aBranch s)) q h =
      (-(ce1aDeltaDeriv2 (q 0) * h 0)) • EuclideanSpace.single 0 1 := by
  have hgrad : gradient (ce1aBranch s) = fun p ↦
      (-ce1aDeltaDeriv (p 0)) • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1 :=
    funext fun p ↦ (hasGradientAt_ce1aBranch s p).gradient
  have hp0 := hasFDerivAt_eucl2_coord0 q
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -ce1aDeltaDeriv (x 0))
      ((-ce1aDeltaDeriv2 (q 0)) • (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
    refine (((hasDerivAt_ce1aDeltaDeriv (q 0)).neg).comp_hasFDerivAt q hp0).congr_fderiv ?_
    ext v
    simp
  have htot : HasFDerivAt (gradient (ce1aBranch s))
      ((((-ce1aDeltaDeriv2 (q 0)) • (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 0 1))) q := by
    rw [hgrad]
    simpa using (hd.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (s • EuclideanSpace.single 1 1)
  rw [htot.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

private lemma norm_fderiv_gradient_ce1aBranch (s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (gradient (ce1aBranch s)) q‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  rw [fderiv_gradient_ce1aBranch, norm_smul, norm_eucl_single_one, mul_one,
    Real.norm_eq_abs, abs_neg, abs_mul]
  have h0 : |h 0| ≤ ‖h‖ := by
    rw [← Real.sqrt_sq (abs_nonneg (h 0)), Real.sqrt_le_iff]
    refine ⟨norm_nonneg h, ?_⟩
    rw [sq_abs, eucl2_sq_norm]
    linarith [sq_nonneg (h 1)]
  calc |ce1aDeltaDeriv2 (q 0)| * |h 0|
    _ ≤ 2 * |h 0| :=
      mul_le_mul_of_nonneg_right (abs_ce1aDeltaDeriv2_le_two _) (abs_nonneg _)
    _ ≤ 2 * ‖h‖ := mul_le_mul_of_nonneg_left h0 (by norm_num)

private lemma ce1a_local_branch_pos {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 1 = ce1aDelta (q 0)) :
    fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) q =
      fderiv ℝ (gradient (ce1aBranch 1)) q ∧
    gradient (coordConstraint ce1aConstraint 0) q = gradient (ce1aBranch 1) q := by
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * ce1aDelta (p 0) < p 1} :=
    isOpen_lt ((continuous_const (y := (1 / 2 : ℝ))).mul
      (contDiff_ce1aDelta.continuous.comp
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous))
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  refine norm_fderiv_gradient_le_of_eq_on_open hopen ?_ fun p hp ↦ ?_
  · change (1 / 2 : ℝ) * ce1aDelta (q 0) < q 1
    rw [hq]
    linarith [ce1aDelta_pos (q 0)]
  · change (1 / 2 : ℝ) * ce1aDelta (p 0) < p 1 at hp
    have hdiv : 1 / 2 < p 1 / ce1aDelta (p 0) :=
      (lt_div_iff₀ (ce1aDelta_pos (p 0))).mpr hp
    rw [ce1a_coordConstraint_apply, ce1aG_eq_sub_one hdiv.le, ce1aBranch_apply, one_mul]
    have hδ : ce1aDelta (p 0) ≠ 0 := (ce1aDelta_pos (p 0)).ne'
    field_simp

private lemma ce1a_local_branch_neg {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 1 = -ce1aDelta (q 0)) :
    fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) q =
      fderiv ℝ (gradient (ce1aBranch (-1))) q ∧
    gradient (coordConstraint ce1aConstraint 0) q = gradient (ce1aBranch (-1)) q := by
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 1 < -(1 / 2 : ℝ) * ce1aDelta (p 0)} :=
    isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
      ((continuous_const (y := -(1 / 2 : ℝ))).mul (contDiff_ce1aDelta.continuous.comp
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous))
  refine norm_fderiv_gradient_le_of_eq_on_open hopen ?_ fun p hp ↦ ?_
  · change q 1 < -(1 / 2 : ℝ) * ce1aDelta (q 0)
    rw [hq]
    linarith [ce1aDelta_pos (q 0)]
  · change p 1 < -(1 / 2 : ℝ) * ce1aDelta (p 0) at hp
    have hdiv : p 1 / ce1aDelta (p 0) < -(1 / 2) :=
      (div_lt_iff₀ (ce1aDelta_pos (p 0))).mpr (by linarith)
    rw [ce1a_coordConstraint_apply, ce1aG_eq_neg_sub_one hdiv.le, ce1aBranch_apply]
    have hδ : ce1aDelta (p 0) ≠ 0 := (ce1aDelta_pos (p 0)).ne'
    field_simp

private lemma ce1a_local_branch {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ implicitManifold ce1aConstraint) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) q =
        fderiv ℝ (gradient (ce1aBranch s)) q ∧
      gradient (coordConstraint ce1aConstraint 0) q = gradient (ce1aBranch s) q := by
  rw [ce1a_mem_implicitManifold_iff] at hq
  rcases hq with hq | hq
  · exact ⟨1, Or.inl rfl, ce1a_local_branch_pos hq⟩
  · exact ⟨-1, Or.inr rfl, ce1a_local_branch_neg hq⟩

theorem ce1a_constraintAssumptions : ConstraintAssumptions ce1aConstraint where
  smooth := ce1a_contDiff
  exists_gram_lower_bound := by
    refine ⟨1, one_pos, fun q hq v ↦ ?_⟩
    obtain ⟨s, hs, _, hgrad⟩ := ce1a_local_branch hq
    have hdiff : DifferentiableAt ℝ ce1aConstraint q :=
      ce1a_contDiff.differentiable (by simp) q
    rw [normalGrad_fin1_apply hdiff v, hgrad, (hasGradientAt_ce1aBranch s q).gradient]
    have hnorm : ‖(-ce1aDeltaDeriv (q 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single 1 1‖ ^ 2 = ce1aDeltaDeriv (q 0) ^ 2 + s ^ 2 := by
      rw [eucl2_sq_norm]
      simp
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm, hs2, eucl1_norm_sq, one_mul]
    nlinarith [sq_nonneg (v 0), sq_nonneg (ce1aDeltaDeriv (q 0))]
  exists_hessian_bound := by
    refine ⟨2, by norm_num, fun q hq i ↦ ?_⟩
    fin_cases i
    obtain ⟨s, _, hfderiv, _⟩ := ce1a_local_branch hq
    change ‖fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) q‖ ≤ 2
    rw [hfderiv]
    exact norm_fderiv_gradient_ce1aBranch s q

private lemma deriv_smoothTransition_half :
    deriv Real.smoothTransition (1 / 2 : ℝ) = 2 := by
  have hpos : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  have h1 : HasDerivAt expNegInvGlue (4 * expNegInvGlue (1 / 2)) (1 / 2) := by
    convert expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 / 2 : ℝ) using 1
    · ext x
      simp
    · norm_num
  have h1' : HasDerivAt expNegInvGlue (4 * expNegInvGlue (1 / 2)) ((1 : ℝ) - 1 / 2) := by
    convert h1 using 2
    norm_num
  have h2 : HasDerivAt (fun x : ℝ ↦ expNegInvGlue (1 - x))
      (-(4 * expNegInvGlue (1 / 2))) (1 / 2) := by
    have hsub : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    convert h1'.comp (1 / 2 : ℝ) hsub using 1
    · rfl
    · ring
  have hden : expNegInvGlue (1 / 2) + expNegInvGlue (1 - (1 / 2 : ℝ)) ≠ 0 :=
    (Real.smoothTransition.pos_denom (1 / 2)).ne'
  have hq := h1.div (h1.add h2) hden
  have hst : Real.smoothTransition =
      expNegInvGlue / (expNegInvGlue + fun x : ℝ ↦ expNegInvGlue (1 - x)) := rfl
  rw [hst, hq.deriv]
  simp only [Pi.add_apply]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf]
  field_simp [hpos.ne']
  ring

private lemma deriv_deriv_ce1aG_zero :
    deriv (deriv ce1aG) 0 = 8 := by
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hderiv_eq : deriv ce1aG = fun t : ℝ ↦
      (2 * Real.smoothTransition (t + 1 / 2) - 1) +
        t * (2 * deriv Real.smoothTransition (t + 1 / 2)) := by
    ext t
    have hc := (hst.differentiable (by simp) (t + 1 / 2)).hasDerivAt.comp t
      ((hasDerivAt_id t).add_const (1 / 2 : ℝ))
    have hp := (hasDerivAt_id t).mul ((hc.const_mul 2).sub_const 1)
    have hp2 : HasDerivAt ce1aG
        (1 * (2 * Real.smoothTransition (t + 1 / 2) - 1) +
          t * (2 * deriv Real.smoothTransition (t + 1 / 2))) t := by
      rw [ce1aG_def]
      convert hp.sub_const (1 : ℝ) using 1
      · rfl
      · dsimp
        ring
    simpa [one_mul] using hp2.deriv
  have hd_st : Differentiable ℝ (deriv Real.smoothTransition) :=
    (hst.of_le (by simp)).differentiable_deriv_two
  have h_st2 : DifferentiableAt ℝ
      (fun t : ℝ ↦ 2 * deriv Real.smoothTransition (t + 1 / 2)) 0 :=
    ((hd_st (0 + 1 / 2)).comp 0 (differentiableAt_id.add_const (1 / 2 : ℝ))).const_mul 2
  have hA : HasDerivAt (fun t : ℝ ↦ 2 * Real.smoothTransition (t + 1 / 2) - 1)
      (2 * deriv Real.smoothTransition (0 + 1 / 2)) 0 := by
    have hc := (hst.differentiable (by simp) (0 + 1 / 2)).hasDerivAt.comp 0
      ((hasDerivAt_id 0).add_const (1 / 2 : ℝ))
    simpa using (hc.const_mul 2).sub_const 1
  have hB : HasDerivAt (fun t : ℝ ↦ t * (2 * deriv Real.smoothTransition (t + 1 / 2)))
      (1 * (2 * deriv Real.smoothTransition (0 + 1 / 2)) + 0 * deriv (fun t : ℝ ↦
        2 * deriv Real.smoothTransition (t + 1 / 2)) 0) 0 :=
    (hasDerivAt_id 0).mul h_st2.hasDerivAt
  have hAB : HasDerivAt (deriv ce1aG)
      (2 * deriv Real.smoothTransition (0 + 1 / 2) +
        (1 * (2 * deriv Real.smoothTransition (0 + 1 / 2)) + 0 * deriv (fun t : ℝ ↦
          2 * deriv Real.smoothTransition (t + 1 / 2)) 0)) 0 := by
    rw [hderiv_eq]
    exact hA.add hB
  rw [hAB.deriv]
  norm_num [deriv_smoothTransition_half]

theorem ce1a_not_ambientHessianAssumptions :
    ¬ AmbientHessianAssumptions ce1aConstraint := by
  rintro ⟨R₀, hR₀, C₁, hC₁, hbound⟩
  let x : ℝ := max (1 / R₀ + 1) (C₁ + 1)
  let p : EuclideanSpace ℝ (Fin 2) := vec2 x 0
  have hx_R₀ : 1 / R₀ ≤ x :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hx_C₁ : C₁ + 1 ≤ x := le_max_right _ _
  have hmem_M : vec2 x (ce1aDelta x) ∈ implicitManifold ce1aConstraint := by
    rw [ce1a_mem_implicitManifold_iff]
    simp
  have hp_tube : p ∈ tubularDomain (implicitManifold ce1aConstraint) R₀ := by
    rw [mem_tubularDomain_iff]
    calc infDist p (implicitManifold ce1aConstraint)
      _ ≤ dist p (vec2 x (ce1aDelta x)) := infDist_le_dist_of_mem hmem_M
      _ = ce1aDelta x := by
        rw [dist_eq_norm, show p - vec2 x (ce1aDelta x) = vec2 0 (-ce1aDelta x) by
          ext i; fin_cases i <;> simp [p], norm_vec2, zero_pow two_ne_zero, zero_add,
          neg_sq, Real.sqrt_sq (ce1aDelta_pos x).le]
      _ < R₀ := ce1aDelta_lt_of_gt hR₀ hx_R₀
  have hC₁_bound := hbound p hp_tube 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := norm_eucl_single_one 1
  have hcoord_cd : ContDiff ℝ (⊤ : ℕ∞) (coordConstraint ce1aConstraint 0) := by
    have hc : ContDiff ℝ (⊤ : ℕ∞)
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘
          ce1aConstraint) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        ce1a_contDiff
    have hfun : coordConstraint ce1aConstraint 0 =
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘
          ce1aConstraint := by
      ext y
      simp [coordConstraint_apply]
    rw [hfun]
    exact hc
  have hgrad_diff : DifferentiableAt ℝ (gradient (coordConstraint ce1aConstraint 0)) p :=
    (hcoord_cd.gradient_right (m := 1) (by simp)).differentiable one_ne_zero p
  have hline_d1 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ coordConstraint ce1aConstraint 0 (p + s • e₁))
      ⟪gradient (coordConstraint ce1aConstraint 0) (p + t • e₁), e₁⟫_ℝ t := fun t ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ p + s • e₁) e₁ t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const e₁).const_add p
    have hg := ((hcoord_cd.differentiable (by simp) (p + t • e₁)).hasGradientAt).hasFDerivAt
    have hcomp := hg.comp_hasDerivAt t hc
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using hcomp
  have hline_eq : (fun t : ℝ ↦ coordConstraint ce1aConstraint 0 (p + t • e₁)) =
      fun t : ℝ ↦ ce1aDelta x * ce1aG (t / ce1aDelta x) := by
    ext t
    rw [ce1a_coordConstraint_apply]
    simp [p, e₁]
  have hderiv1_eq : (fun t : ℝ ↦
      ⟪gradient (coordConstraint ce1aConstraint 0) (p + t • e₁), e₁⟫_ℝ) =
      fun t : ℝ ↦ deriv ce1aG (t / ce1aDelta x) := by
    ext t
    rw [← (hline_d1 t).deriv, hline_eq]
    have hg_d : DifferentiableAt ℝ ce1aG (t / ce1aDelta x) :=
      contDiff_ce1aG.differentiable (by simp) _
    have hc : HasDerivAt (fun s : ℝ ↦ ce1aDelta x * ce1aG (s / ce1aDelta x))
        (ce1aDelta x * (deriv ce1aG (t / ce1aDelta x) * (ce1aDelta x)⁻¹)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ s / ce1aDelta x) (ce1aDelta x)⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (ce1aDelta x)⁻¹
      exact (hg_d.hasDerivAt.comp t harg).const_mul _
    rw [hc.deriv]
    have hδ := (ce1aDelta_pos x).ne'
    field_simp
  have hline_d2_lhs : HasDerivAt
      (fun t : ℝ ↦ ⟪gradient (coordConstraint ce1aConstraint 0) (p + t • e₁), e₁⟫_ℝ)
      ⟪fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p e₁, e₁⟫_ℝ 0 := by
    have hc : HasDerivAt (fun s : ℝ ↦ p + s • e₁) e₁ 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add p
    have hp0 : p + (0 : ℝ) • e₁ = p := by simp
    have hgd : HasFDerivAt (gradient (coordConstraint ce1aConstraint 0))
        (fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p) (p + (0 : ℝ) • e₁) := by
      rw [hp0]
      exact hgrad_diff.hasFDerivAt
    have hf := hgd.comp_hasDerivAt 0 hc
    change HasDerivAt
      (fun s : ℝ ↦ gradient (coordConstraint ce1aConstraint 0) (p + s • e₁))
      (fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p e₁) 0 at hf
    have hi := (innerSL ℝ e₁).hasFDerivAt.comp_hasDerivAt 0 hf
    simpa [Function.comp_def, real_inner_comm] using hi
  have hline_d2_rhs : HasDerivAt (fun t : ℝ ↦ deriv ce1aG (t / ce1aDelta x))
      (8 / ce1aDelta x) 0 := by
    have hd_diff : Differentiable ℝ (deriv ce1aG) :=
      (contDiff_ce1aG.of_le (by simp)).differentiable_deriv_two
    have harg : HasDerivAt (fun s : ℝ ↦ s / ce1aDelta x) (ce1aDelta x)⁻¹ 0 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const (ce1aDelta x)⁻¹
    have hc := (hd_diff (0 / ce1aDelta x)).hasDerivAt.comp 0 harg
    rw [zero_div, deriv_deriv_ce1aG_zero] at hc
    change HasDerivAt (fun t : ℝ ↦ deriv ce1aG (t / ce1aDelta x))
      (8 * (ce1aDelta x)⁻¹) 0 at hc
    simpa [div_eq_mul_inv] using hc
  have heq_inner : ⟪fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p e₁, e₁⟫_ℝ =
      8 / ce1aDelta x := by
    rw [← hline_d2_lhs.deriv, hderiv1_eq, hline_d2_rhs.deriv]
  have hbound_8 : 8 * √(1 + x ^ 2) ≤ C₁ := by
    calc 8 * √(1 + x ^ 2)
      _ = 8 / ce1aDelta x := by rw [ce1aDelta_apply, div_div_eq_mul_div, div_one]
      _ ≤ |⟪fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p e₁, e₁⟫_ℝ| := by
        rw [heq_inner]; exact le_abs_self _
      _ ≤ ‖fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p e₁‖ * ‖e₁‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p‖ * ‖e₁‖) * ‖e₁‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (gradient (coordConstraint ce1aConstraint 0)) p‖ := by
        rw [he₁_norm, mul_one, mul_one]
      _ ≤ C₁ := hC₁_bound
  have hx_lt_sqrt : x < √(1 + x ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

theorem ce1a_counterexample_tubular (τ : ℝ) (hτ : 0 < τ) :
    ∃ p ∈ tubularDomain (implicitManifold ce1aConstraint) τ,
      ∃ q₁ ∈ Metric.metricProjSet (implicitManifold ce1aConstraint) p,
      ∃ q₂ ∈ Metric.metricProjSet (implicitManifold ce1aConstraint) p,
        q₁ ≠ q₂ ∧ p ∉ Metric.unpSet (implicitManifold ce1aConstraint) := by
  let x : ℝ := 1 / τ + 1
  let p : EuclideanSpace ℝ (Fin 2) := vec2 x 0
  have hδ : ce1aDelta x < τ := ce1aDelta_lt_of_gt hτ (by linarith)
  have hmem_M : vec2 x (ce1aDelta x) ∈ implicitManifold ce1aConstraint := by
    rw [ce1a_mem_implicitManifold_iff]
    simp
  have hp_tube : p ∈ tubularDomain (implicitManifold ce1aConstraint) τ := by
    rw [mem_tubularDomain_iff]
    calc infDist p (implicitManifold ce1aConstraint)
      _ ≤ dist p (vec2 x (ce1aDelta x)) := infDist_le_dist_of_mem hmem_M
      _ = ce1aDelta x := by
        rw [dist_eq_norm, show p - vec2 x (ce1aDelta x) = vec2 0 (-ce1aDelta x) by
          ext i; fin_cases i <;> simp [p], norm_vec2, zero_pow two_ne_zero, zero_add,
          neg_sq, Real.sqrt_sq (ce1aDelta_pos x).le]
      _ < τ := hδ
  have hclosed : IsClosed (implicitManifold ce1aConstraint) :=
    isClosed_implicitManifold ce1a_contDiff.continuous
  obtain ⟨q₁, hq₁⟩ := Metric.metricProjSet_nonempty ⟨_, hmem_M⟩ hclosed p
  let q₂ : EuclideanSpace ℝ (Fin 2) := vec2 (q₁ 0) (-q₁ 1)
  have hq₁_M : q₁ ∈ implicitManifold ce1aConstraint := Metric.metricProjSet_subset _ _ hq₁
  have hq₁_y : q₁ 1 = ce1aDelta (q₁ 0) ∨ q₁ 1 = -ce1aDelta (q₁ 0) :=
    (ce1a_mem_implicitManifold_iff q₁).mp hq₁_M
  have hq₁_ne : q₁ 1 ≠ 0 := by
    rcases hq₁_y with h | h
    · rw [h]; exact (ce1aDelta_pos _).ne'
    · rw [h]; exact neg_ne_zero.mpr (ce1aDelta_pos _).ne'
  have hq₂_M : q₂ ∈ implicitManifold ce1aConstraint := by
    rw [ce1a_mem_implicitManifold_iff]
    simp only [q₂, vec2_zero, vec2_one]
    rcases hq₁_y with h | h
    · right; linarith
    · left; linarith
  have hdist_eq : dist p q₂ = dist p q₁ := by
    rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (p - q₂)),
      ← Real.sqrt_sq (norm_nonneg (p - q₁))]
    congr 1
    rw [eucl2_sq_norm, eucl2_sq_norm]
    simp [p, q₂]
  have hq₂ : q₂ ∈ Metric.metricProjSet (implicitManifold ce1aConstraint) p := by
    rw [Metric.mem_metricProjSet_iff] at hq₁ ⊢
    exact ⟨hq₂_M, fun r hr ↦ hdist_eq.symm ▸ hq₁.2 r hr⟩
  have hne : q₁ ≠ q₂ := by
    intro heq
    have hy : q₁ 1 = q₂ 1 := congrArg (fun z ↦ z 1) heq
    simp only [q₂, vec2_one] at hy
    exact hq₁_ne (by linarith)
  have hnot_unp : p ∉ Metric.unpSet (implicitManifold ce1aConstraint) := by
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
    rintro ⟨q₀, _, huniq⟩
    exact hne ((huniq q₁ hq₁).trans (huniq q₂ hq₂).symm)
  exact ⟨p, hp_tube, q₁, hq₁, q₂, hq₂, hne, hnot_unp⟩

theorem ce1a_counterexample_normalBundleInv (τ : ℝ) (hτ : 0 < τ) :
    ∃ q₁ ∈ implicitManifold ce1aConstraint,
      ∃ q₂ ∈ implicitManifold ce1aConstraint,
      ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 1),
        (q₁, v₁) ≠ (q₂, v₂) ∧ ‖v₁‖ < τ ∧ ‖v₂‖ < τ ∧
          normalBundleInv ce1aConstraint (q₁, v₁) =
            normalBundleInv ce1aConstraint (q₂, v₂) ∧
          normalBundleInv ce1aConstraint (q₁, v₁) ∈
            tubularDomain (implicitManifold ce1aConstraint) τ := by
  let x : ℝ := 2 / τ + 1
  have hδ : ce1aDelta x < τ / 2 := ce1aDelta_lt_of_gt (half_pos hτ) (by
    rw [one_div_div]; linarith)
  let q₁ : EuclideanSpace ℝ (Fin 2) := vec2 x (ce1aDelta x)
  let q₂ : EuclideanSpace ℝ (Fin 2) := vec2 x (-ce1aDelta x)
  let v : EuclideanSpace ℝ (Fin 1) := (-ce1aDelta x) • EuclideanSpace.single 0 1
  have hq₁_M : q₁ ∈ implicitManifold ce1aConstraint := by
    rw [ce1a_mem_implicitManifold_iff]; simp [q₁]
  have hq₂_M : q₂ ∈ implicitManifold ce1aConstraint := by
    rw [ce1a_mem_implicitManifold_iff]; simp [q₂]
  have hv_norm : ‖v‖ < τ := by
    rw [eucl1_norm]
    simp only [v, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one,
      abs_neg, abs_of_pos (ce1aDelta_pos x)]
    linarith
  have hdiff : ∀ q, DifferentiableAt ℝ ce1aConstraint q :=
    ce1a_contDiff.differentiable (by simp)
  have hgrad1 : gradient (coordConstraint ce1aConstraint 0) q₁ =
      (-ce1aDeltaDeriv x) • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
    rw [(ce1a_local_branch_pos (by simp [q₁])).2, (hasGradientAt_ce1aBranch 1 q₁).gradient]
    simp [q₁]
  have hgrad2 : gradient (coordConstraint ce1aConstraint 0) q₂ =
      (-ce1aDeltaDeriv x) • EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 := by
    rw [(ce1a_local_branch_neg (by simp [q₂])).2,
      (hasGradientAt_ce1aBranch (-1) q₂).gradient]
    simp [q₂, sub_eq_add_neg]
  have hv0 : v 0 = -ce1aDelta x := by simp [v]
  have hnb1 : normalBundleInv ce1aConstraint (q₁, v) =
      vec2 (x + ce1aDelta x * ce1aDeltaDeriv x) 0 := by
    rw [normalBundleInv_def, normalGrad_fin1_apply (hdiff q₁) v, hgrad1, hv0]
    ext i
    fin_cases i <;> simp [q₁]
  have hnb2 : normalBundleInv ce1aConstraint (q₂, v) =
      vec2 (x + ce1aDelta x * ce1aDeltaDeriv x) 0 := by
    rw [normalBundleInv_def, normalGrad_fin1_apply (hdiff q₂) v, hgrad2, hv0]
    ext i
    fin_cases i <;> simp [q₂]
  have hne : (q₁, v) ≠ (q₂, v) := by
    intro h
    have hq : q₁ 1 = q₂ 1 := congrArg (fun p ↦ p.1 1) h
    simp only [q₁, q₂, vec2_one] at hq
    linarith [ce1aDelta_pos x]
  have htube : normalBundleInv ce1aConstraint (q₁, v) ∈
      tubularDomain (implicitManifold ce1aConstraint) τ := by
    rw [mem_tubularDomain_iff, hnb1]
    have hdist : dist (vec2 (x + ce1aDelta x * ce1aDeltaDeriv x) 0) q₁ < τ := by
      rw [dist_eq_norm, show vec2 (x + ce1aDelta x * ce1aDeltaDeriv x) 0 - q₁ =
        vec2 (ce1aDelta x * ce1aDeltaDeriv x) (-ce1aDelta x) by
        ext i; fin_cases i <;> simp [q₁], norm_vec2]
      have hd2 : ce1aDeltaDeriv x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (ce1aDeltaDeriv x), abs_ce1aDeltaDeriv_le_one x]
      have hsq : (ce1aDelta x * ce1aDeltaDeriv x) ^ 2 + (-ce1aDelta x) ^ 2 ≤
          2 * ce1aDelta x ^ 2 := by
        calc (ce1aDelta x * ce1aDeltaDeriv x) ^ 2 + (-ce1aDelta x) ^ 2
          _ = ce1aDelta x ^ 2 * (ce1aDeltaDeriv x ^ 2 + 1) := by ring
          _ ≤ 2 * ce1aDelta x ^ 2 := by nlinarith [hd2, sq_nonneg (ce1aDelta x)]
      have hrt : √((ce1aDelta x * ce1aDeltaDeriv x) ^ 2 + (-ce1aDelta x) ^ 2) < τ := by
        rw [Real.sqrt_lt' hτ]
        nlinarith [hsq, hδ, ce1aDelta_pos x]
      exact hrt
    exact (infDist_le_dist_of_mem hq₁_M).trans_lt hdist
  exact ⟨q₁, hq₁_M, q₂, hq₂_M, v, v, hne, hv_norm, hv_norm, hnb1.trans hnb2.symm, htube⟩

end Counterexample1a

section Counterexample1b

/-- Linear constraint `ξ(q) = 2 • q` on `ℝ¹` satisfying both `ConstraintAssumptions` and
`AmbientHessianAssumptions`, yet violating `‖v‖ < 1 → Φ⁻¹(0, v) ∈ T₁(M)`. -/
noncomputable def ce1bConstraint (q : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (2 : ℝ) • q

lemma ce1bConstraint_def :
    ce1bConstraint = fun q : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • q := by
  rfl

@[simp]
lemma ce1bConstraint_apply (q : EuclideanSpace ℝ (Fin 1)) :
    ce1bConstraint q = (2 : ℝ) • q := by
  rfl

theorem ce1b_implicitManifold :
    implicitManifold ce1bConstraint = {(0 : EuclideanSpace ℝ (Fin 1))} := by
  ext q
  simp [mem_implicitManifold_iff, ce1bConstraint_apply]

private lemma ce1b_hasFDerivAt (q : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt ce1bConstraint
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) q := by
  rw [ce1bConstraint_def]
  exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.const_smul (2 : ℝ)

private lemma ce1b_normalGrad (q : EuclideanSpace ℝ (Fin 1)) :
    normalGrad ce1bConstraint q =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hfad : fderiv ℝ ce1bConstraint q =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (ce1b_hasFDerivAt q).fderiv
  rw [normalGrad_def, hfad, map_smul, ContinuousLinearMap.adjoint_id]

private lemma ce1b_gradient_coordConstraint :
    gradient (coordConstraint ce1bConstraint 0) =
      fun _ : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • EuclideanSpace.single 0 1 := by
  ext1 p
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfad : HasFDerivAt (coordConstraint ce1bConstraint 0)
      ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) p := by
    have hp := (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := p)
    convert hp.const_smul (2 : ℝ) using 1
    ext x
    simp [coordConstraint_apply, ce1bConstraint_apply]
  refine hfad.congr_fderiv ?_
  ext h
  simp [EuclideanSpace.inner_eq_star_dotProduct]

theorem ce1b_constraintAssumptions : ConstraintAssumptions ce1bConstraint where
  smooth := by
    rw [ce1bConstraint_def]
    exact ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).contDiff
  exists_gram_lower_bound := by
    refine ⟨4, by norm_num, fun q _ v ↦ ?_⟩
    rw [ce1b_normalGrad, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    norm_num
  exists_hessian_bound := by
    refine ⟨1, one_pos, fun q _ i ↦ ?_⟩
    fin_cases i
    change ‖fderiv ℝ (gradient (coordConstraint ce1bConstraint 0)) q‖ ≤ 1
    rw [ce1b_gradient_coordConstraint, fderiv_const_apply]
    simp

theorem ce1b_ambientHessianAssumptions : AmbientHessianAssumptions ce1bConstraint where
  exists_tube_hessian_bound := by
    refine ⟨1, one_pos, 1, one_pos, fun x _ i ↦ ?_⟩
    fin_cases i
    change ‖fderiv ℝ (gradient (coordConstraint ce1bConstraint 0)) x‖ ≤ 1
    rw [ce1b_gradient_coordConstraint, fderiv_const_apply]
    simp

theorem ce1b_counterexample_norm_vs_image :
    ∃ v : EuclideanSpace ℝ (Fin 1), ‖v‖ < 1 ∧
      normalBundleInv ce1bConstraint (0, v) ∉
        tubularDomain (implicitManifold ce1bConstraint) 1 ∧
      (3 / 2 : ℝ) ≤ infDist (normalBundleInv ce1bConstraint (0, v))
        (implicitManifold ce1bConstraint) := by
  let v : EuclideanSpace ℝ (Fin 1) := (3 / 4 : ℝ) • EuclideanSpace.single 0 1
  have hv : ‖v‖ = 3 / 4 := by
    rw [norm_smul, norm_eucl_single_one, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  have hnb : normalBundleInv ce1bConstraint (0, v) =
      (3 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [normalBundleInv_def]
    dsimp only
    rw [ce1b_normalGrad, zero_add, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    norm_num
  have hinf : infDist (normalBundleInv ce1bConstraint (0, v))
      (implicitManifold ce1bConstraint) = 3 / 2 := by
    rw [ce1b_implicitManifold, Metric.infDist_singleton, hnb, dist_zero_right, norm_smul,
      norm_eucl_single_one, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine ⟨v, by linarith, ?_, hinf.ge⟩
  rw [mem_tubularDomain_iff, hinf]
  norm_num

end Counterexample1b

end Papers.arxiv_2604_22055
