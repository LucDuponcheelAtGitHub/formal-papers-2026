module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Castorrini, Stefano Galatolo, and Matteo Tanzi, "Repulsive Mean-Field Couplings and
Self-Consistent Transfer Operators", arXiv:2609.28664 (v1), https://arxiv.org/abs/2609.28664.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Unit-Interval Contraction Calculus and Quantile Fixed Points

One-dimensional $C^1$ calculus on the compact unit interval $I = [0, 1]$, convex interpolation,
and the scalar and functional quantile fixed-point equations for self-consistent transfer
operators driven by strictly increasing contractions (`arXiv:2609.28664v1`).

Given a map $T : I \to I$ whose clamped real extension is $C^1$ on $[0, 1]$ with derivative
satisfying $0 < T'(x) \le \lambda^{-1}$ for $\lambda > 1$, we establish:
- continuity, measurability, strict monotonicity, topological embedding, image interval
  $T(I) = [T(0), T(1)]$, forward $\lambda^{-1}$-Lipschitz bounds, and inverse
  $(\min_I T')^{-1}$-Lipschitz bounds;
- contraction rates $\sigma_\varepsilon = \lambda^{-1}(1 - \varepsilon) \in (0, 1)$ and
  equilibrium Lipschitz constants
  $M_\varepsilon = \lambda^{-1}\varepsilon / (1 - \lambda^{-1}(1 - \varepsilon)) > 0$ for
  $\varepsilon \in (0, 1)$;
- existence, uniqueness, strict monotonicity, continuity, measurability, and two-sided Lipschitz
  estimates $\tau\varepsilon(v - u) \le Q^\varepsilon(v) - Q^\varepsilon(u) \le
  M_\varepsilon(v - u)$ for the quantile fixed point
  $Q^\varepsilon(u) = T((1 - \varepsilon)Q^\varepsilon(u) + \varepsilon u)$;
- existence and uniqueness of the atomic fixed point
  $a_\varepsilon = T((1 - \varepsilon)a_\varepsilon)$;
- concrete verification on the nonlinear quadratic contraction
  $T(x) = \frac{1}{3}x + \frac{1}{6}x^2$.

## Main declarations

- `Papers.arxiv_2609_28664.unitIntervalMix`, `Papers.arxiv_2609_28664.coe_unitIntervalMix`,
  `Papers.arxiv_2609_28664.continuous_unitIntervalMix`,
  `Papers.arxiv_2609_28664.monotone_unitIntervalMix_left`,
  `Papers.arxiv_2609_28664.monotone_unitIntervalMix_right`,
  `Papers.arxiv_2609_28664.strictMono_unitIntervalMix_right`:
  convex interpolation $(1 - \varepsilon)x + \varepsilon y$ clamped to $I = [0, 1]$.
- `Papers.arxiv_2609_28664.unitIntervalRealExt`, `Papers.arxiv_2609_28664.unitIntervalDeriv`,
  `Papers.arxiv_2609_28664.minDerivI`: real extension of $T : I \to I$, derivative within $[0,
  1]$, and
  minimum derivative $\tau = \inf_{x \in I} T'(x)$.
- `Papers.arxiv_2609_28664.continuous_unitIntervalDeriv`,
  `Papers.arxiv_2609_28664.continuous_of_c1_unitInterval`,
  `Papers.arxiv_2609_28664.measurable_of_c1_unitInterval`,
  `Papers.arxiv_2609_28664.hasDerivWithinAt_unitIntervalRealExt`,
  `Papers.arxiv_2609_28664.isLeast_range_unitIntervalDeriv`,
  `Papers.arxiv_2609_28664.exists_eq_minDerivI`,
  `Papers.arxiv_2609_28664.minDerivI_pos`, `Papers.arxiv_2609_28664.minDerivI_mul_le_sub`,
  `Papers.arxiv_2609_28664.sub_le_inv_lam_mul`,
  `Papers.arxiv_2609_28664.strictMono_of_deriv_pos`,
  `Papers.arxiv_2609_28664.isEmbedding_of_deriv_pos`,
  `Papers.arxiv_2609_28664.lipschitzWith_of_deriv_le`,
  `Papers.arxiv_2609_28664.dist_apply_le_inv_lam`,
  `Papers.arxiv_2609_28664.range_eq_Icc_of_deriv_pos`,
  `Papers.arxiv_2609_28664.abs_sub_le_inv_minDerivI_mul_abs_apply_sub`: $C^1$ contraction calculus
  on $I$.
- `Papers.arxiv_2609_28664.stoContractionRate`, `Papers.arxiv_2609_28664.equilibriumLipConst`:
  contraction factor
  $\sigma_\varepsilon$ and equilibrium Lipschitz constant $M_\varepsilon$.
- `Papers.arxiv_2609_28664.physicalQuantile`,
  `Papers.arxiv_2609_28664.contractingWith_apply_unitIntervalMix`,
  `Papers.arxiv_2609_28664.physicalQuantile_fixedPoint`,
  `Papers.arxiv_2609_28664.coe_physicalQuantile_eq`,
  `Papers.arxiv_2609_28664.eq_physicalQuantile_of_fixedPoint`,
  `Papers.arxiv_2609_28664.exists_unique_quantile_fixedPoint`,
  `Papers.arxiv_2609_28664.exists_unique_monotone_measurable_quantile_fixedPoint`,
  `Papers.arxiv_2609_28664.minDerivI_mul_le_physicalQuantile_sub`,
  `Papers.arxiv_2609_28664.physicalQuantile_sub_le_equilibriumLipConst_mul`,
  `Papers.arxiv_2609_28664.strictMono_physicalQuantile`,
  `Papers.arxiv_2609_28664.lipschitzWith_physicalQuantile`,
  `Papers.arxiv_2609_28664.continuous_physicalQuantile`,
  `Papers.arxiv_2609_28664.measurable_physicalQuantile`:
  quantile fixed-point operator and regularity.
- `Papers.arxiv_2609_28664.atomicFixedPoint`,
  `Papers.arxiv_2609_28664.atomicFixedPoint_fixedPoint`,
  `Papers.arxiv_2609_28664.exists_unique_atomicFixedPoint`: atomic fixed point at rank $u = 0$.
- `Papers.arxiv_2609_28664.quadContraction`,
  `Papers.arxiv_2609_28664.contDiffOn_quadContraction`,
  `Papers.arxiv_2609_28664.unitIntervalDeriv_quadContraction`,
  `Papers.arxiv_2609_28664.unitIntervalDeriv_quadContraction_pos`,
  `Papers.arxiv_2609_28664.unitIntervalDeriv_quadContraction_le`,
  `Papers.arxiv_2609_28664.minDerivI_quadContraction`,
  `Papers.arxiv_2609_28664.exists_unique_quantile_fixedPoint_quadContraction`: nonlinear quadratic
  contraction benchmark $T(x) = \frac{1}{3}x + \frac{1}{6}x^2$.

## Source correspondence

Corresponds to `selfrep8.tex` (`arXiv:2609.28664v1`):
- Section 3.1 (`\label{sec:self-rep}`, lines 260--270): $C^1$ contracting embedding setting on
  $I = [0, 1]$ and convex coupling interpolation.
- Section 3.3 (`\label{thm:main-physical}`, line 463): contraction rate
  $\sigma_\varepsilon = \lambda^{-1}(1 - \varepsilon)$.
- Section 3.4 (`\label{lem:quantile-fixed-point}`, lines 651--715): quantile fixed-point equation,
  existence, uniqueness, strict monotonicity, continuity, measurability, and lower Lipschitz bound.
- Section 3.4 (`\label{rmk:nonunique}`, lines 804--845): scalar contraction
  $H_\varepsilon(a) = T((1 - \varepsilon)a)$ and unique atomic fixed point $a_\varepsilon \in I$.
- Section 4.1 (`\label{thm:fixedpoint-approx}`, lines 1219--1279): upper Lipschitz constant
  $M_\varepsilon$ and two-sided Lipschitz estimates for $Q^\varepsilon$.
-/

public section

namespace Papers.arxiv_2609_28664

open MeasureTheory
open scoped unitInterval

/-! ### Convex interpolation on the unit interval -/

/-- Convex combination `(1 - ε) * x + ε * y` of two points `x, y ∈ I`, projected onto `I = [0, 1]`
outside `ε ∈ [0, 1]`. -/
noncomputable def unitIntervalMix (ε : ℝ) (x y : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 - ε) * (x : ℝ) + ε * (y : ℝ))

/-- Definitional unfolding of `unitIntervalMix` via `Set.projIcc`. -/
theorem unitIntervalMix_def (ε : ℝ) (x y : I) :
    unitIntervalMix ε x y = Set.projIcc 0 1 zero_le_one ((1 - ε) * (x : ℝ) + ε * (y : ℝ)) := by
  rfl

private lemma mem_Icc_mix {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : I) :
    (1 - ε) * (x : ℝ) + ε * (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  refine ⟨add_nonneg (mul_nonneg h1ε x.2.1) (mul_nonneg hε0 y.2.1), ?_⟩
  calc
    (1 - ε) * (x : ℝ) + ε * (y : ℝ) ≤ (1 - ε) * 1 + ε * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left x.2.2 h1ε) (mul_le_mul_of_nonneg_left y.2.2 hε0)
    _ = 1 := by ring

/-- For `ε ∈ [0, 1]`, the coercion of `unitIntervalMix ε x y` to `ℝ` is `(1 - ε) * x + ε * y`. -/
@[simp, grind =]
theorem coe_unitIntervalMix {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : I) :
    (unitIntervalMix ε x y : ℝ) = (1 - ε) * (x : ℝ) + ε * (y : ℝ) := by
  simpa [unitIntervalMix] using
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (mem_Icc_mix hε0 hε1 x y))

/-- Joint continuity of `unitIntervalMix ε` on `I × I`. -/
theorem continuous_unitIntervalMix (ε : ℝ) :
    Continuous (fun p : I × I ↦ unitIntervalMix ε p.1 p.2) := by
  refine continuous_projIcc.comp ?_
  fun_prop

/-- Continuity of `unitIntervalMix ε` composed with two continuous maps into `I`. -/
@[fun_prop]
theorem Continuous.unitIntervalMix {X : Type*} [TopologicalSpace X] {ε : ℝ}
    {f g : X → I} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ Papers.arxiv_2609_28664.unitIntervalMix ε (f a) (g a)) :=
  (continuous_unitIntervalMix ε).comp (hf.prodMk hg)

/-- For `ε ≤ 1`, `unitIntervalMix ε` is monotone in its first argument. -/
theorem monotone_unitIntervalMix_left {ε : ℝ} (hε1 : ε ≤ 1) (y : I) :
    Monotone (fun x : I ↦ unitIntervalMix ε x y) := by
  intro x₁ x₂ hx
  have hx' : (x₁ : ℝ) ≤ (x₂ : ℝ) := hx
  apply Set.monotone_projIcc zero_le_one
  exact add_le_add_left (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hε1)) _

/-- For `0 ≤ ε`, `unitIntervalMix ε` is monotone in its second argument. -/
theorem monotone_unitIntervalMix_right {ε : ℝ} (hε0 : 0 ≤ ε) (x : I) :
    Monotone (fun y : I ↦ unitIntervalMix ε x y) := by
  intro y₁ y₂ hy
  have hy' : (y₁ : ℝ) ≤ (y₂ : ℝ) := hy
  apply Set.monotone_projIcc zero_le_one
  exact add_le_add_right (mul_le_mul_of_nonneg_left hy' hε0) _

/-- For `0 < ε` and `ε ≤ 1`, `unitIntervalMix ε x` is strictly monotone in its second argument. -/
theorem strictMono_unitIntervalMix_right {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x : I) :
    StrictMono (fun y : I ↦ unitIntervalMix ε x y) := by
  intro y₁ y₂ hy
  rw [← Subtype.coe_lt_coe, coe_unitIntervalMix hε0.le hε1, coe_unitIntervalMix hε0.le hε1]
  have hy' : (y₁ : ℝ) < (y₂ : ℝ) := hy
  exact add_lt_add_right (mul_lt_mul_of_pos_left hy' hε0) _

/-! ### Real extension and derivative on the unit interval -/

/-- Canonical real extension of `T : I → I` to `ℝ → ℝ` obtained via `Set.IccExtend` on `[0, 1]`. -/
noncomputable def unitIntervalRealExt (T : I → I) : ℝ → ℝ :=
  Set.IccExtend zero_le_one (Subtype.val ∘ T)

/-- Definitional unfolding of `unitIntervalRealExt`. -/
theorem unitIntervalRealExt_def (T : I → I) :
    unitIntervalRealExt T = Set.IccExtend zero_le_one (Subtype.val ∘ T) := by
  rfl

/-- Evaluating `unitIntervalRealExt T` at `(x : ℝ)` recovers `(T x : ℝ)`. -/
@[simp, grind =]
theorem unitIntervalRealExt_coe (T : I → I) (x : I) :
    unitIntervalRealExt T (x : ℝ) = (T x : ℝ) := by
  simp [unitIntervalRealExt]

/-- Any real function `g : ℝ → ℝ` agreeing with `T` on `I` agrees with `unitIntervalRealExt T`
on `[0, 1]`. -/
theorem unitIntervalRealExt_eqOn {T : I → I} {g : ℝ → ℝ}
    (hg : ∀ x : I, g (x : ℝ) = (T x : ℝ)) :
    Set.EqOn (unitIntervalRealExt T) g (Set.Icc 0 1) := by
  intro t ht
  rw [hg ⟨t, ht⟩]
  exact unitIntervalRealExt_coe T ⟨t, ht⟩

/-- Derivative of `T : I → I` within `[0, 1]` at `x ∈ I`. -/
noncomputable def unitIntervalDeriv (T : I → I) (x : I) : ℝ :=
  derivWithin (unitIntervalRealExt T) (Set.Icc 0 1) (x : ℝ)

/-- Definitional unfolding of `unitIntervalDeriv`. -/
theorem unitIntervalDeriv_def (T : I → I) (x : I) :
    unitIntervalDeriv T x = derivWithin (unitIntervalRealExt T) (Set.Icc 0 1) (x : ℝ) := by
  rfl

/-- If `g : ℝ → ℝ` agrees with `T` at every point of `I`, then `unitIntervalDeriv T x` equals
`derivWithin g (Set.Icc 0 1) x`. -/
theorem unitIntervalDeriv_eq_of_eqOn {T : I → I} {g : ℝ → ℝ}
    (hg : ∀ y : I, g (y : ℝ) = (T y : ℝ)) (x : I) :
    unitIntervalDeriv T x = derivWithin g (Set.Icc 0 1) (x : ℝ) :=
  derivWithin_congr (unitIntervalRealExt_eqOn hg) (by simp [hg x])

/-- If `g : ℝ → ℝ` agrees with `T` on `I` and is differentiable at `(x : ℝ)`, then
`unitIntervalDeriv T x = deriv g x`. -/
theorem unitIntervalDeriv_eq_deriv {T : I → I} {g : ℝ → ℝ}
    (hg : ∀ y : I, g (y : ℝ) = (T y : ℝ)) {x : I} (hgx : DifferentiableAt ℝ g (x : ℝ)) :
    unitIntervalDeriv T x = deriv g (x : ℝ) := by
  rw [unitIntervalDeriv_eq_of_eqOn hg x]
  exact hgx.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one (x : ℝ) x.2)

/-- Minimum (infimum) derivative `inf_{x ∈ I} T'(x)` of `T : I → I` on the unit interval. -/
noncomputable def minDerivI (T : I → I) : ℝ :=
  sInf (Set.range (unitIntervalDeriv T))

/-- Definitional unfolding of `minDerivI`. -/
theorem minDerivI_def (T : I → I) :
    minDerivI T = sInf (Set.range (unitIntervalDeriv T)) := by
  rfl

/-! ### Calculus of $C^1$ self-maps and contractions on `I` -/

section C1Only

variable {T : I → I} (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))

include hT_c1 in
/-- If `unitIntervalRealExt T` is $C^1$ on `[0, 1]`, then `unitIntervalDeriv T` is continuous
on `I`. -/
theorem continuous_unitIntervalDeriv : Continuous (unitIntervalDeriv T) := by
  have hcont : ContinuousOn (derivWithin (unitIntervalRealExt T) (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hT_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  exact hcont.comp_continuous continuous_subtype_val (fun x ↦ x.2)

include hT_c1 in
/-- If `unitIntervalRealExt T` is $C^1$ on `[0, 1]`, then `T : I → I` is continuous. -/
theorem continuous_of_c1_unitInterval : Continuous T := by
  have hval : Continuous (fun x : I ↦ (T x : ℝ)) := by
    have hcomp := hT_c1.continuousOn.comp_continuous continuous_subtype_val (fun x : I ↦ x.2)
    simpa only [Function.comp_def, unitIntervalRealExt_coe] using hcomp
  exact hval.subtype_mk (fun x ↦ (T x).2)

include hT_c1 in
/-- If `unitIntervalRealExt T` is $C^1$ on `[0, 1]`, then `T : I → I` is Borel measurable. -/
theorem measurable_of_c1_unitInterval : Measurable T :=
  (continuous_of_c1_unitInterval hT_c1).measurable

include hT_c1 in
/-- Every point `x ∈ I` has derivative `unitIntervalDeriv T x` within `[0, 1]` for a $C^1$ map. -/
theorem hasDerivWithinAt_unitIntervalRealExt (x : I) :
    HasDerivWithinAt (unitIntervalRealExt T) (unitIntervalDeriv T x) (Set.Icc 0 1) (x : ℝ) := by
  have hdiff : DifferentiableOn ℝ (unitIntervalRealExt T) (Set.Icc 0 1) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hT_c1).1
  exact (hdiff (x : ℝ) x.2).hasDerivWithinAt

include hT_c1 in
/-- For a $C^1$ map on `I`, `minDerivI T` is the least element of the range of
`unitIntervalDeriv T`. -/
theorem isLeast_range_unitIntervalDeriv :
    IsLeast (Set.range (unitIntervalDeriv T)) (minDerivI T) := by
  have hcomp : IsCompact (Set.range (unitIntervalDeriv T)) :=
    isCompact_range (continuous_unitIntervalDeriv hT_c1)
  exact hcomp.isLeast_sInf (Set.range_nonempty _)

include hT_c1 in
/-- For a $C^1$ map on `I`, the infimum `minDerivI T` is attained at some point `x₀ ∈ I`. -/
theorem exists_eq_minDerivI : ∃ x₀ : I, unitIntervalDeriv T x₀ = minDerivI T :=
  (isLeast_range_unitIntervalDeriv hT_c1).1

include hT_c1 in
/-- Pointwise lower bound `minDerivI T ≤ unitIntervalDeriv T x` for a $C^1$ map on `I`. -/
theorem minDerivI_le (x : I) : minDerivI T ≤ unitIntervalDeriv T x :=
  (isLeast_range_unitIntervalDeriv hT_c1).2 ⟨x, rfl⟩

private lemma deriv_unitIntervalRealExt_eq_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (unitIntervalRealExt T) z =
      unitIntervalDeriv T ⟨z, Set.Ioo_subset_Icc_self hz⟩ := by
  symm
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)

include hT_c1 in
/-- Mean-value lower difference bound `minDerivI T * (y - x) ≤ T y - T x` for `x ≤ y` in `I`. -/
theorem minDerivI_mul_le_sub {x y : I} (hxy : x ≤ y) :
    minDerivI T * ((y : ℝ) - (x : ℝ)) ≤ (T y : ℝ) - (T x : ℝ) := by
  have hdiff : DifferentiableOn ℝ (unitIntervalRealExt T) (interior (Set.Icc (0 : ℝ) 1)) :=
    (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hT_c1).1).mono
      interior_subset
  have hge : ∀ z ∈ interior (Set.Icc (0 : ℝ) 1),
      minDerivI T ≤ deriv (unitIntervalRealExt T) z := by
    intro z hz
    rw [interior_Icc] at hz
    rw [deriv_unitIntervalRealExt_eq_of_mem_Ioo hz]
    exact minDerivI_le hT_c1 ⟨z, Set.Ioo_subset_Icc_self hz⟩
  have hmvt := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hT_c1.continuousOn hdiff
    hge (x : ℝ) x.2 (y : ℝ) y.2 hxy
  simpa only [unitIntervalRealExt_coe] using hmvt

end C1Only

section C1DerivLe

variable {T : I → I} {lam : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)

include hT_c1 hT_le in
/-- If `unitIntervalDeriv T x ≤ lam⁻¹` on `I`, then `minDerivI T ≤ lam⁻¹`. -/
theorem minDerivI_le_inv_lam : minDerivI T ≤ lam⁻¹ :=
  (minDerivI_le hT_c1 0).trans (hT_le 0)

include hT_c1 hT_le in
/-- Mean-value upper difference bound `T y - T x ≤ lam⁻¹ * (y - x)` for `x ≤ y` in `I`. -/
theorem sub_le_inv_lam_mul {x y : I} (hxy : x ≤ y) :
    (T y : ℝ) - (T x : ℝ) ≤ lam⁻¹ * ((y : ℝ) - (x : ℝ)) := by
  have hdiff : DifferentiableOn ℝ (unitIntervalRealExt T) (interior (Set.Icc (0 : ℝ) 1)) :=
    (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hT_c1).1).mono
      interior_subset
  have hle : ∀ z ∈ interior (Set.Icc (0 : ℝ) 1),
      deriv (unitIntervalRealExt T) z ≤ lam⁻¹ := by
    intro z hz
    rw [interior_Icc] at hz
    rw [deriv_unitIntervalRealExt_eq_of_mem_Ioo hz]
    exact hT_le ⟨z, Set.Ioo_subset_Icc_self hz⟩
  have hmvt := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hT_c1.continuousOn hdiff
    hle (x : ℝ) x.2 (y : ℝ) y.2 hxy
  simpa only [unitIntervalRealExt_coe] using hmvt

end C1DerivLe

section C1DerivPos

variable {T : I → I}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)

include hT_c1 hT_pos in
/-- If `unitIntervalDeriv T` is strictly positive on `I`, then `0 < minDerivI T`. -/
theorem minDerivI_pos : 0 < minDerivI T := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_minDerivI hT_c1
  rw [← hx₀]
  exact hT_pos x₀

include hT_c1 hT_pos in
/-- A $C^1$ self-map of `I` with strictly positive derivative is strictly monotone. -/
theorem strictMono_of_deriv_pos : StrictMono T := by
  intro x y hxy
  have hxy_pos : 0 < (y : ℝ) - (x : ℝ) := sub_pos.mpr hxy
  have hpos : 0 < minDerivI T * ((y : ℝ) - (x : ℝ)) :=
    mul_pos (minDerivI_pos hT_c1 hT_pos) hxy_pos
  have hle := minDerivI_mul_le_sub hT_c1 hxy.le
  rw [← Subtype.coe_lt_coe]
  linarith

include hT_c1 hT_pos in
/-- A $C^1$ self-map of `I` with strictly positive derivative is a topological embedding. -/
theorem isEmbedding_of_deriv_pos : Topology.IsEmbedding T :=
  ((continuous_of_c1_unitInterval hT_c1).isClosedEmbedding
    (strictMono_of_deriv_pos hT_c1 hT_pos).injective).isEmbedding

include hT_c1 hT_pos in
/-- The range of a $C^1$ self-map of `I` with strictly positive derivative is the closed interval
`[T 0, T 1]`. -/
theorem range_eq_Icc_of_deriv_pos : Set.range T = Set.Icc (T 0) (T 1) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hmono := (strictMono_of_deriv_pos hT_c1 hT_pos).monotone
    exact ⟨hmono (unitInterval.nonneg x), hmono (unitInterval.le_one x)⟩
  · intro hy
    have h0 : unitIntervalRealExt T 0 = (T 0 : ℝ) := unitIntervalRealExt_coe T 0
    have h1 : unitIntervalRealExt T 1 = (T 1 : ℝ) := unitIntervalRealExt_coe T 1
    have hy_real : (y : ℝ) ∈ Set.Icc (unitIntervalRealExt T 0) (unitIntervalRealExt T 1) := by
      rw [h0, h1]
      exact ⟨hy.1, hy.2⟩
    obtain ⟨t, ht, hty⟩ :=
      intermediate_value_Icc zero_le_one hT_c1.continuousOn hy_real
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    rw [← hty]
    exact (unitIntervalRealExt_coe T ⟨t, ht⟩).symm

include hT_c1 hT_pos in
/-- Inverse Lipschitz estimate `|x - y| ≤ (minDerivI T)⁻¹ * |T x - T y|` for a $C^1$ map on `I`
with strictly positive derivative. -/
theorem abs_sub_le_inv_minDerivI_mul_abs_apply_sub (x y : I) :
    |(x : ℝ) - (y : ℝ)| ≤ (minDerivI T)⁻¹ * |(T x : ℝ) - (T y : ℝ)| := by
  have hτ : 0 < minDerivI T := minDerivI_pos hT_c1 hT_pos
  rcases le_total x y with hxy | hyx
  · have hsub : 0 ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr hxy
    have hlow := minDerivI_mul_le_sub hT_c1 hxy
    have hTsub : 0 ≤ (T y : ℝ) - (T x : ℝ) := le_trans (mul_nonneg hτ.le hsub) hlow
    have hinv : (y : ℝ) - (x : ℝ) ≤ (minDerivI T)⁻¹ * ((T y : ℝ) - (T x : ℝ)) := by
      calc
        (y : ℝ) - (x : ℝ) = (minDerivI T)⁻¹ * (minDerivI T * ((y : ℝ) - (x : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
        _ ≤ (minDerivI T)⁻¹ * ((T y : ℝ) - (T x : ℝ)) :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hτ.le)
    rwa [abs_sub_comm (x : ℝ) (y : ℝ), abs_of_nonneg hsub,
      abs_sub_comm (T x : ℝ) (T y : ℝ), abs_of_nonneg hTsub]
  · have hsub : 0 ≤ (x : ℝ) - (y : ℝ) := sub_nonneg.mpr hyx
    have hlow := minDerivI_mul_le_sub hT_c1 hyx
    have hTsub : 0 ≤ (T x : ℝ) - (T y : ℝ) := le_trans (mul_nonneg hτ.le hsub) hlow
    have hinv : (x : ℝ) - (y : ℝ) ≤ (minDerivI T)⁻¹ * ((T x : ℝ) - (T y : ℝ)) := by
      calc
        (x : ℝ) - (y : ℝ) = (minDerivI T)⁻¹ * (minDerivI T * ((x : ℝ) - (y : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
        _ ≤ (minDerivI T)⁻¹ * ((T x : ℝ) - (T y : ℝ)) :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hτ.le)
    rwa [abs_of_nonneg hsub, abs_of_nonneg hTsub]

end C1DerivPos

section C1Lipschitz

variable {T : I → I} {lam : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)

include hT_c1 hT_pos hT_le in
/-- Metric Lipschitz bound `dist (T x) (T y) ≤ lam⁻¹ * dist x y` for a $C^1$ self-map of `I`
satisfying `0 < T' ≤ lam⁻¹`. -/
theorem dist_apply_le_inv_lam (x y : I) :
    dist (T x) (T y) ≤ lam⁻¹ * dist x y := by
  have hmono := (strictMono_of_deriv_pos hT_c1 hT_pos).monotone
  change |(T x : ℝ) - (T y : ℝ)| ≤ lam⁻¹ * |(x : ℝ) - (y : ℝ)|
  rcases le_total x y with hxy | hyx
  · have hsub : 0 ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr hxy
    have hTsub : 0 ≤ (T y : ℝ) - (T x : ℝ) := sub_nonneg.mpr (hmono hxy)
    rw [abs_sub_comm (T x : ℝ) (T y : ℝ), abs_of_nonneg hTsub,
      abs_sub_comm (x : ℝ) (y : ℝ), abs_of_nonneg hsub]
    exact sub_le_inv_lam_mul hT_c1 hT_le hxy
  · have hsub : 0 ≤ (x : ℝ) - (y : ℝ) := sub_nonneg.mpr hyx
    have hTsub : 0 ≤ (T x : ℝ) - (T y : ℝ) := sub_nonneg.mpr (hmono hyx)
    rw [abs_of_nonneg hTsub, abs_of_nonneg hsub]
    exact sub_le_inv_lam_mul hT_c1 hT_le hyx

include hT_c1 hT_pos hT_le in
/-- A $C^1$ self-map of `I` satisfying `0 < T' ≤ lam⁻¹` is `LipschitzWith (Real.toNNReal lam⁻¹)`. -/
theorem lipschitzWith_of_deriv_le : LipschitzWith (Real.toNNReal lam⁻¹) T := by
  have hlam_nonneg : 0 ≤ lam⁻¹ := (hT_pos 0).le.trans (hT_le 0)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal lam⁻¹ hlam_nonneg]
  exact dist_apply_le_inv_lam hT_c1 hT_pos hT_le x y

end C1Lipschitz

/-! ### Contraction rate, equilibrium Lipschitz constant, and quantile fixed point -/

/-- Contraction rate `σ_ε = lam⁻¹ * (1 - ε)` of the self-consistent transfer operator. -/
noncomputable def stoContractionRate (lam ε : ℝ) : ℝ :=
  lam⁻¹ * (1 - ε)

/-- Definitional unfolding of `stoContractionRate`. -/
theorem stoContractionRate_def (lam ε : ℝ) :
    stoContractionRate lam ε = lam⁻¹ * (1 - ε) := by
  rfl

/-- For `1 < lam` and `ε ∈ (0, 1)`, the contraction rate `stoContractionRate lam ε` is strictly
positive. -/
theorem stoContractionRate_pos {lam ε : ℝ} (hlam : 1 < lam) (hε : ε ∈ Set.Ioo 0 1) :
    0 < stoContractionRate lam ε :=
  mul_pos (inv_pos.mpr (zero_lt_one.trans hlam)) (sub_pos.mpr hε.2)

/-- For `1 < lam` and `ε ∈ (0, 1)`, the contraction rate `stoContractionRate lam ε` is strictly
less than `1`. -/
theorem stoContractionRate_lt_one {lam ε : ℝ} (hlam : 1 < lam) (hε : ε ∈ Set.Ioo 0 1) :
    stoContractionRate lam ε < 1 := by
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε.1
  calc
    lam⁻¹ * (1 - ε) < 1 * (1 - ε) := mul_lt_mul_of_pos_right hinv_lt h1ε_pos
    _ < 1 := by linarith

/-- For `1 < lam` and `ε ∈ (0, 1)`, `stoContractionRate lam ε ∈ (0, 1)`. -/
theorem stoContractionRate_mem_Ioo {lam ε : ℝ} (hlam : 1 < lam) (hε : ε ∈ Set.Ioo 0 1) :
    stoContractionRate lam ε ∈ Set.Ioo 0 1 :=
  ⟨stoContractionRate_pos hlam hε, stoContractionRate_lt_one hlam hε⟩

/-- Upper Lipschitz constant `M_ε = lam⁻¹ * ε / (1 - lam⁻¹ * (1 - ε))` of the physical quantile. -/
noncomputable def equilibriumLipConst (lam ε : ℝ) : ℝ :=
  lam⁻¹ * ε / (1 - lam⁻¹ * (1 - ε))

/-- Definitional unfolding of `equilibriumLipConst`. -/
theorem equilibriumLipConst_def (lam ε : ℝ) :
    equilibriumLipConst lam ε = lam⁻¹ * ε / (1 - lam⁻¹ * (1 - ε)) := by
  rfl

/-- For `1 < lam` and `ε ∈ (0, 1)`, `equilibriumLipConst lam ε` is strictly positive. -/
theorem equilibriumLipConst_pos {lam ε : ℝ} (hlam : 1 < lam) (hε : ε ∈ Set.Ioo 0 1) :
    0 < equilibriumLipConst lam ε :=
  div_pos (mul_pos (inv_pos.mpr (zero_lt_one.trans hlam)) hε.1)
    (sub_pos.mpr (stoContractionRate_lt_one hlam hε))

/-- Pointwise fixed-point value of `x ↦ T (unitIntervalMix ε x u)` on `I`, defaulting to `u`
outside the contracting regime where uniqueness may fail. -/
noncomputable def physicalQuantile (T : I → I) (ε : ℝ) (u : I) : I := by
  classical
  exact if h : ∃! x : I, x = T (unitIntervalMix ε x u) then h.choose else u

/-- Atomic fixed point `a_ε ∈ I` associated with rank `u = 0`. -/
noncomputable def atomicFixedPoint (T : I → I) (ε : ℝ) : I :=
  physicalQuantile T ε 0

/-- Definitional unfolding of `atomicFixedPoint`. -/
theorem atomicFixedPoint_def (T : I → I) (ε : ℝ) :
    atomicFixedPoint T ε = physicalQuantile T ε 0 := by
  rfl

section QuantileContraction

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hlam hT_pos hT_le hε in
/-- For each rank `u ∈ I`, the scalar map `x ↦ T (unitIntervalMix ε x u)` is a strict contraction
on the complete metric space `I` with constant `stoContractionRate lam ε < 1`. -/
theorem contractingWith_apply_unitIntervalMix (u : I) :
    ContractingWith (Real.toNNReal (stoContractionRate lam ε))
      (fun x : I ↦ T (unitIntervalMix ε x u)) := by
  have hrate_pos : 0 ≤ stoContractionRate lam ε := (stoContractionRate_pos hlam hε).le
  have hrate_lt : Real.toNNReal (stoContractionRate lam ε) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hrate_pos]
    exact stoContractionRate_lt_one hlam hε
  refine ⟨hrate_lt, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  rw [Real.coe_toNNReal _ hrate_pos]
  have hdist_mix :
      dist (unitIntervalMix ε x u) (unitIntervalMix ε y u) = (1 - ε) * dist x y := by
    change |(unitIntervalMix ε x u : ℝ) - (unitIntervalMix ε y u : ℝ)| =
      (1 - ε) * |(x : ℝ) - (y : ℝ)|
    rw [coe_unitIntervalMix hε.1.le hε.2.le, coe_unitIntervalMix hε.1.le hε.2.le]
    have hring : ((1 - ε) * (x : ℝ) + ε * (u : ℝ)) - ((1 - ε) * (y : ℝ) + ε * (u : ℝ)) =
        (1 - ε) * ((x : ℝ) - (y : ℝ)) := by ring
    rw [hring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε.2.le)]
  calc
    dist (T (unitIntervalMix ε x u)) (T (unitIntervalMix ε y u)) ≤
        lam⁻¹ * dist (unitIntervalMix ε x u) (unitIntervalMix ε y u) :=
      dist_apply_le_inv_lam hT_c1 hT_pos hT_le _ _
    _ = stoContractionRate lam ε * dist x y := by
      rw [hdist_mix, stoContractionRate_def, mul_assoc]

include hT_c1 hlam hT_pos hT_le hε in
private lemma existsUnique_fixedPoint_unitIntervalMix (u : I) :
    ∃! x : I, x = T (unitIntervalMix ε x u) := by
  have hcontr := contractingWith_apply_unitIntervalMix hT_c1 hlam hT_pos hT_le hε u
  refine ⟨hcontr.fixedPoint _, hcontr.fixedPoint_isFixedPt.eq.symm, ?_⟩
  intro y hy
  exact hcontr.fixedPoint_unique hy.symm

include hT_c1 hlam hT_pos hT_le hε in
/-- The quantile map `physicalQuantile T ε` satisfies the pointwise fixed-point equation
`Q(u) = T (unitIntervalMix ε (Q u) u)` for every `u ∈ I`. -/
theorem physicalQuantile_fixedPoint (u : I) :
    physicalQuantile T ε u = T (unitIntervalMix ε (physicalQuantile T ε u) u) := by
  have hu := existsUnique_fixedPoint_unitIntervalMix hT_c1 hlam hT_pos hT_le hε u
  have hdef : physicalQuantile T ε u = hu.choose := by
    simp only [physicalQuantile, hu, ↓reduceDIte]
  rw [hdef]
  exact hu.choose_spec.1

include hT_c1 hlam hT_pos hT_le hε in
/-- Real-valued fixed-point identity `Q(u) = T((1 - ε) * Q(u) + ε * u)` on `[0, 1]`. -/
theorem coe_physicalQuantile_eq (u : I) :
    (physicalQuantile T ε u : ℝ) =
      unitIntervalRealExt T ((1 - ε) * (physicalQuantile T ε u : ℝ) + ε * (u : ℝ)) := by
  have hfp := congrArg Subtype.val (physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε u)
  rw [← unitIntervalRealExt_coe T, coe_unitIntervalMix hε.1.le hε.2.le] at hfp
  exact hfp

include hT_c1 hlam hT_pos hT_le hε in
/-- Pointwise uniqueness: any `x ∈ I` satisfying `x = T (unitIntervalMix ε x u)` equals
`physicalQuantile T ε u`. -/
theorem eq_physicalQuantile_of_fixedPoint {u x : I}
    (hx : x = T (unitIntervalMix ε x u)) :
    x = physicalQuantile T ε u := by
  have hu := existsUnique_fixedPoint_unitIntervalMix hT_c1 hlam hT_pos hT_le hε u
  have hdef : physicalQuantile T ε u = hu.choose := by
    simp only [physicalQuantile, hu, ↓reduceDIte]
  rw [hdef]
  exact hu.choose_spec.2 x hx

include hT_c1 hlam hT_pos hT_le hε in
/-- Functional uniqueness of the quantile fixed point among all maps `Q : I → I`. -/
theorem exists_unique_quantile_fixedPoint :
    ∃! Q : I → I, ∀ u : I, Q u = T (unitIntervalMix ε (Q u) u) := by
  refine ⟨physicalQuantile T ε, physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε, ?_⟩
  intro Q hQ
  funext u
  exact eq_physicalQuantile_of_fixedPoint hT_c1 hlam hT_pos hT_le hε (hQ u)

include hT_c1 hlam hT_pos hT_le hε in
private lemma monotone_physicalQuantile_aux : Monotone (physicalQuantile T ε) := by
  intro u v huv
  set qu := physicalQuantile T ε u
  set qv := physicalQuantile T ε v
  let a := unitIntervalMix ε qu u
  let b := unitIntervalMix ε qv v
  have hqu : qu = T a := physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε u
  have hqv : qv = T b := physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε v
  rcases le_total a b with hab | hba
  · rw [hqu, hqv]
    exact (strictMono_of_deriv_pos hT_c1 hT_pos).monotone hab
  · have hup := sub_le_inv_lam_mul hT_c1 hT_le hba
    have hTa : (T a : ℝ) - (T b : ℝ) = (qu : ℝ) - (qv : ℝ) := by rw [← hqu, ← hqv]
    have hab_coe : (a : ℝ) - (b : ℝ) =
        (1 - ε) * ((qu : ℝ) - (qv : ℝ)) - ε * ((v : ℝ) - (u : ℝ)) := by
      simp only [a, b, coe_unitIntervalMix hε.1.le hε.2.le]
      ring
    rw [hTa, hab_coe] at hup
    have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr (zero_lt_one.trans hlam)
    have hvu : 0 ≤ (v : ℝ) - (u : ℝ) := sub_nonneg.mpr huv
    have hdrop : 0 ≤ lam⁻¹ * (ε * ((v : ℝ) - (u : ℝ))) :=
      mul_nonneg hlam_inv_pos.le (mul_nonneg hε.1.le hvu)
    have hprod : (1 - stoContractionRate lam ε) * ((qu : ℝ) - (qv : ℝ)) ≤ 0 := by
      rw [stoContractionRate_def]
      linarith
    have hpos : 0 < 1 - stoContractionRate lam ε :=
      sub_pos.mpr (stoContractionRate_lt_one hlam hε)
    have hle : (qu : ℝ) - (qv : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hprod hpos
    exact Subtype.coe_le_coe.mp (sub_nonpos.mp hle)

include hT_c1 hlam hT_pos hT_le hε in
/-- Lower Lipschitz bound `minDerivI T * ε * (v - u) ≤ Q(v) - Q(u)` for `u ≤ v` in `I`. -/
theorem minDerivI_mul_le_physicalQuantile_sub {u v : I} (huv : u ≤ v) :
    minDerivI T * ε * ((v : ℝ) - (u : ℝ)) ≤
      (physicalQuantile T ε v : ℝ) - (physicalQuantile T ε u : ℝ) := by
  let qu := physicalQuantile T ε u
  let qv := physicalQuantile T ε v
  have hq_le : qu ≤ qv := monotone_physicalQuantile_aux hT_c1 hlam hT_pos hT_le hε huv
  let a := unitIntervalMix ε qu u
  let b := unitIntervalMix ε qv v
  have hab : a ≤ b := by
    calc
      unitIntervalMix ε qu u ≤ unitIntervalMix ε qv u :=
        monotone_unitIntervalMix_left hε.2.le u hq_le
      _ ≤ unitIntervalMix ε qv v :=
        monotone_unitIntervalMix_right hε.1.le qv huv
  have hlow := minDerivI_mul_le_sub hT_c1 hab
  have hTa : (T b : ℝ) - (T a : ℝ) = (qv : ℝ) - (qu : ℝ) := by
    rw [← physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε v,
      ← physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε u]
  have hab_coe : (b : ℝ) - (a : ℝ) =
      (1 - ε) * ((qv : ℝ) - (qu : ℝ)) + ε * ((v : ℝ) - (u : ℝ)) := by
    simp only [a, b, coe_unitIntervalMix hε.1.le hε.2.le]
    ring
  rw [hTa, hab_coe] at hlow
  have hτ : 0 < minDerivI T := minDerivI_pos hT_c1 hT_pos
  have hextra : 0 ≤ minDerivI T * ((1 - ε) * ((qv : ℝ) - (qu : ℝ))) :=
    mul_nonneg hτ.le (mul_nonneg (sub_nonneg.mpr hε.2.le) (sub_nonneg.mpr hq_le))
  linarith

include hT_c1 hlam hT_pos hT_le hε in
/-- Upper Lipschitz bound `Q(v) - Q(u) ≤ equilibriumLipConst lam ε * (v - u)` for `u ≤ v` in `I`. -/
theorem physicalQuantile_sub_le_equilibriumLipConst_mul {u v : I} (huv : u ≤ v) :
    (physicalQuantile T ε v : ℝ) - (physicalQuantile T ε u : ℝ) ≤
      equilibriumLipConst lam ε * ((v : ℝ) - (u : ℝ)) := by
  let qu := physicalQuantile T ε u
  let qv := physicalQuantile T ε v
  have hq_le : qu ≤ qv := monotone_physicalQuantile_aux hT_c1 hlam hT_pos hT_le hε huv
  let a := unitIntervalMix ε qu u
  let b := unitIntervalMix ε qv v
  have hab : a ≤ b := by
    calc
      unitIntervalMix ε qu u ≤ unitIntervalMix ε qv u :=
        monotone_unitIntervalMix_left hε.2.le u hq_le
      _ ≤ unitIntervalMix ε qv v :=
        monotone_unitIntervalMix_right hε.1.le qv huv
  have hup := sub_le_inv_lam_mul hT_c1 hT_le hab
  have hTa : (T b : ℝ) - (T a : ℝ) = (qv : ℝ) - (qu : ℝ) := by
    rw [← physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε v,
      ← physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε u]
  have hab_coe : (b : ℝ) - (a : ℝ) =
      (1 - ε) * ((qv : ℝ) - (qu : ℝ)) + ε * ((v : ℝ) - (u : ℝ)) := by
    simp only [a, b, coe_unitIntervalMix hε.1.le hε.2.le]
    ring
  rw [hTa, hab_coe] at hup
  have hdenom : 0 < 1 - lam⁻¹ * (1 - ε) :=
    sub_pos.mpr (stoContractionRate_lt_one hlam hε)
  have hmul : ((qv : ℝ) - (qu : ℝ)) * (1 - lam⁻¹ * (1 - ε)) ≤
      lam⁻¹ * ε * ((v : ℝ) - (u : ℝ)) := by
    linarith
  rw [equilibriumLipConst_def, div_mul_eq_mul_div, le_div_iff₀ hdenom]
  exact hmul

include hT_c1 hlam hT_pos hT_le hε in
/-- The physical quantile function `physicalQuantile T ε` is strictly monotone on `I`. -/
theorem strictMono_physicalQuantile : StrictMono (physicalQuantile T ε) := by
  intro u v huv
  have hτ : 0 < minDerivI T := minDerivI_pos hT_c1 hT_pos
  have hpos : 0 < minDerivI T * ε * ((v : ℝ) - (u : ℝ)) :=
    mul_pos (mul_pos hτ hε.1) (sub_pos.mpr huv)
  have hlow := minDerivI_mul_le_physicalQuantile_sub hT_c1 hlam hT_pos hT_le hε huv.le
  rw [← Subtype.coe_lt_coe]
  linarith

include hT_c1 hlam hT_pos hT_le hε in
/-- The physical quantile function `physicalQuantile T ε` is Lipschitz continuous with constant
`equilibriumLipConst lam ε`. -/
theorem lipschitzWith_physicalQuantile :
    LipschitzWith (Real.toNNReal (equilibriumLipConst lam ε)) (physicalQuantile T ε) := by
  have hM_nonneg : 0 ≤ equilibriumLipConst lam ε := (equilibriumLipConst_pos hlam hε).le
  have hmono := (strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).monotone
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.coe_toNNReal _ hM_nonneg]
  change |(physicalQuantile T ε u : ℝ) - (physicalQuantile T ε v : ℝ)| ≤
    equilibriumLipConst lam ε * |(u : ℝ) - (v : ℝ)|
  rcases le_total u v with huv | hvu
  · have hq : 0 ≤ (physicalQuantile T ε v : ℝ) - (physicalQuantile T ε u : ℝ) :=
      sub_nonneg.mpr (hmono huv)
    have hsub : 0 ≤ (v : ℝ) - (u : ℝ) := sub_nonneg.mpr huv
    rw [abs_sub_comm (physicalQuantile T ε u : ℝ) _, abs_of_nonneg hq,
      abs_sub_comm (u : ℝ) _, abs_of_nonneg hsub]
    exact physicalQuantile_sub_le_equilibriumLipConst_mul hT_c1 hlam hT_pos hT_le hε huv
  · have hq : 0 ≤ (physicalQuantile T ε u : ℝ) - (physicalQuantile T ε v : ℝ) :=
      sub_nonneg.mpr (hmono hvu)
    have hsub : 0 ≤ (u : ℝ) - (v : ℝ) := sub_nonneg.mpr hvu
    rw [abs_of_nonneg hq, abs_of_nonneg hsub]
    exact physicalQuantile_sub_le_equilibriumLipConst_mul hT_c1 hlam hT_pos hT_le hε hvu

include hT_c1 hlam hT_pos hT_le hε in
/-- The physical quantile function `physicalQuantile T ε` is continuous on `I`. -/
theorem continuous_physicalQuantile : Continuous (physicalQuantile T ε) :=
  (lipschitzWith_physicalQuantile hT_c1 hlam hT_pos hT_le hε).continuous

include hT_c1 hlam hT_pos hT_le hε in
/-- The physical quantile function `physicalQuantile T ε` is Borel measurable on `I`. -/
theorem measurable_physicalQuantile : Measurable (physicalQuantile T ε) :=
  (continuous_physicalQuantile hT_c1 hlam hT_pos hT_le hε).measurable

include hT_c1 hlam hT_pos hT_le hε in
/-- Existence and uniqueness of a nondecreasing measurable map `Q : I → I` satisfying
`Q(u) = T((1 - ε) * Q(u) + ε * u)` for every `u ∈ I`. -/
theorem exists_unique_monotone_measurable_quantile_fixedPoint :
    ∃! Q : I → I, (Monotone Q ∧ Measurable Q) ∧
      ∀ u : I, Q u = T (unitIntervalMix ε (Q u) u) := by
  refine ⟨physicalQuantile T ε,
    ⟨⟨(strictMono_physicalQuantile hT_c1 hlam hT_pos hT_le hε).monotone,
      measurable_physicalQuantile hT_c1 hlam hT_pos hT_le hε⟩,
      physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε⟩, ?_⟩
  rintro Q ⟨_, hQ⟩
  funext u
  exact eq_physicalQuantile_of_fixedPoint hT_c1 hlam hT_pos hT_le hε (hQ u)

include hT_c1 hlam hT_pos hT_le hε in
/-- Fixed-point equation `a_ε = T (unitIntervalMix ε a_ε 0)` for the atomic fixed point. -/
theorem atomicFixedPoint_fixedPoint :
    atomicFixedPoint T ε = T (unitIntervalMix ε (atomicFixedPoint T ε) 0) :=
  physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε 0

include hT_c1 hlam hT_pos hT_le hε in
/-- Existence and uniqueness of `a ∈ I` satisfying `a = T (unitIntervalMix ε a 0)`. -/
theorem exists_unique_atomicFixedPoint :
    ∃! a : I, a = T (unitIntervalMix ε a 0) := by
  refine ⟨atomicFixedPoint T ε, atomicFixedPoint_fixedPoint hT_c1 hlam hT_pos hT_le hε, ?_⟩
  intro a ha
  exact eq_physicalQuantile_of_fixedPoint hT_c1 hlam hT_pos hT_le hε ha

end QuantileContraction

/-! ### Concrete nonlinear quadratic contraction benchmark -/

/-- Membership `(x : ℝ) / 3 + (x : ℝ) ^ 2 / 6 ∈ I` for every `x ∈ I`. -/
theorem quadContraction_mem (x : I) : (x : ℝ) / 3 + (x : ℝ) ^ 2 / 6 ∈ I := by
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  exact ⟨by positivity, by nlinarith⟩

/-- Nonlinear quadratic contraction `T(x) = x / 3 + x^2 / 6` on the unit interval `I = [0, 1]`. -/
noncomputable def quadContraction (x : I) : I :=
  ⟨(x : ℝ) / 3 + (x : ℝ) ^ 2 / 6, quadContraction_mem x⟩

/-- Definitional unfolding of `quadContraction`. -/
theorem quadContraction_def (x : I) :
    quadContraction x = ⟨(x : ℝ) / 3 + (x : ℝ) ^ 2 / 6, quadContraction_mem x⟩ := by
  rfl

/-- Real value `(quadContraction x : ℝ) = x / 3 + x^2 / 6`. -/
@[simp, grind =]
theorem coe_quadContraction (x : I) :
    (quadContraction x : ℝ) = (x : ℝ) / 3 + (x : ℝ) ^ 2 / 6 := by
  rfl

/-- The real extension of `quadContraction` is $C^1$ on `[0, 1]`. -/
theorem contDiffOn_quadContraction :
    ContDiffOn ℝ 1 (unitIntervalRealExt quadContraction) (Set.Icc 0 1) := by
  have hg : ContDiff ℝ 1 (fun t : ℝ ↦ t / 3 + t ^ 2 / 6) := by fun_prop
  exact hg.contDiffOn.congr (unitIntervalRealExt_eqOn (fun _ ↦ rfl))

/-- Derivative formula `unitIntervalDeriv quadContraction x = 1 / 3 + x / 3` on `I`. -/
@[simp, grind =]
theorem unitIntervalDeriv_quadContraction (x : I) :
    unitIntervalDeriv quadContraction x = 1 / 3 + (x : ℝ) / 3 := by
  let g : ℝ → ℝ := fun t ↦ t / 3 + t ^ 2 / 6
  have hg : HasDerivAt g (1 / 3 + (x : ℝ) / 3) (x : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 3) (1 / 3) (x : ℝ) := by
      simpa using (hasDerivAt_id (x : ℝ)).div_const 3
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 6) ((x : ℝ) / 3) (x : ℝ) := by
      refine ((hasDerivAt_pow 2 (x : ℝ)).div_const 6).congr_deriv ?_
      ring
    exact h1.add h2
  rw [unitIntervalDeriv_eq_deriv (T := quadContraction) (g := g) (fun _ ↦ rfl) hg.differentiableAt]
  exact hg.deriv

/-- Strict positivity `0 < unitIntervalDeriv quadContraction x` for every `x ∈ I`. -/
theorem unitIntervalDeriv_quadContraction_pos (x : I) :
    0 < unitIntervalDeriv quadContraction x := by
  rw [unitIntervalDeriv_quadContraction]
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  linarith

/-- Uniform contraction derivative bound `unitIntervalDeriv quadContraction x ≤ (3 / 2)⁻¹`
on `I`. -/
theorem unitIntervalDeriv_quadContraction_le (x : I) :
    unitIntervalDeriv quadContraction x ≤ (3 / 2 : ℝ)⁻¹ := by
  rw [unitIntervalDeriv_quadContraction]
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  linarith

/-- Exact minimum derivative `minDerivI quadContraction = 1 / 3`. -/
theorem minDerivI_quadContraction : minDerivI quadContraction = 1 / 3 := by
  apply le_antisymm
  · exact (minDerivI_le contDiffOn_quadContraction 0).trans_eq (by simp)
  · obtain ⟨x₀, hx₀⟩ := exists_eq_minDerivI contDiffOn_quadContraction
    rw [← hx₀, unitIntervalDeriv_quadContraction]
    have hx0 : (0 : ℝ) ≤ x₀ := x₀.2.1
    linarith

/-- Concrete instantiation of quantile fixed-point existence and uniqueness on `quadContraction`
for every coupling strength `ε ∈ (0, 1)`. -/
theorem exists_unique_quantile_fixedPoint_quadContraction {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃! Q : I → I, (Monotone Q ∧ Measurable Q) ∧
      ∀ u : I, Q u = quadContraction (unitIntervalMix ε (Q u) u) :=
  exists_unique_monotone_measurable_quantile_fixedPoint contDiffOn_quadContraction
    (by norm_num : (1 : ℝ) < 3 / 2) unitIntervalDeriv_quadContraction_pos
    unitIntervalDeriv_quadContraction_le hε

end Papers.arxiv_2609_28664
