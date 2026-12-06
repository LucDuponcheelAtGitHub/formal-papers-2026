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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bertrand Regular Plane Curves, Special Associated Curves, and Sharpness Counterexamples

Formalizes the differential-geometric theory of Bertrand regular plane curves and their classical
special cases (straight lines, involutes, evolutes, parallel curves, evolutoids, and involutoids)
for unit-speed curves in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

1. **Dense-support condition `IsNotIdenticallyZeroOn`**: models $\lambda \not\equiv 0$ on $I$ via
   density of $\{t \in I \mid \lambda(t) \neq 0\}$ in $I$, proving equivalence with subspace
   density, non-vanishing on every nontrivial convex subinterval, constant-function and negation
   characterizations, and the continuous-multiplier cancellation principle.
2. **Bertrand regular mates and moving-frame angle predicates**: defines
   `AreBertrandRegularMatesWithOn`, `AreBertrandRegularMatesOn`, `IsBertrandRegularCurveOn`, and
   their fixed-angle specializations `AreAngleRegularMatesWithOn`,
   `IsAngleBertrandRegularWithOn`, and `IsAngleBertrandRegularCurveOn`.
3. **Existence characterizations, sign law, and mate curvature**: defines `regularMateOrthoExpr`
   and `regularMateSpeedExpr`, proves the exact speed and orientation sign law when
   `regularMateSpeedExpr ≠ 0`, establishes both the fixed-angle characterization (requiring
   `0 < regularMateSpeedExpr`) and the existential-angle characterization (requiring
   `regularMateSpeedExpr ≠ 0`), and computes the signed curvature and singular-point locus of a
   general moving-frame deformation $\overline{\gamma} = \gamma + \lambda \mathbf{v}$.
4. **Six classical special cases**: derives sharp necessary and sufficient conditions for
   $(\mathbf{t}, \overline{\mathbf{t}})$-mates (lines), $(\mathbf{t}, \overline{\mathbf{n}})$-mates
   (involutes), $(\mathbf{n}, \overline{\mathbf{t}})$-mates (evolutes),
   $(\mathbf{n}, \overline{\mathbf{n}})$-mates (parallel curves), evolutoids, and involutoids.
5. **Sharpness counterexamples and positive witnesses**: constructs the negatively oriented
   logarithmic spiral `logSpiral` on $(1, 2)$, the positively oriented spiral `posLogSpiral`, the
   line and circle sign-orientation counterexamples for Corollary 3.4(1) and (4), and the global
   vs. cusp-free involute behavior of `unitCircle`.

## Main declarations

* `Papers.arxiv_2604_07905.IsNotIdenticallyZeroOn`, `isNotIdenticallyZeroOn_iff_dense_subtype`,
  `IsNotIdenticallyZeroOn.exists_ne_zero_of_subinterval`,
  `IsNotIdenticallyZeroOn.eq_zero_of_continuousOn_mul_eq_zero`.
* `Papers.arxiv_2604_07905.AreBertrandRegularMatesWithOn`, `AreBertrandRegularMatesOn`,
  `IsBertrandRegularCurveOn`, `AreAngleRegularMatesWithOn`, `IsAngleBertrandRegularWithOn`,
  `IsAngleBertrandRegularCurveOn`.
* `Papers.arxiv_2604_07905.regularMateOrthoExpr`, `regularMateSpeedExpr`,
  `isRegularPlaneCurveOn_and_planarRot_of_regularMateSpeedExpr_ne_zero`,
  `isAngleBertrandRegularWithOn_iff`, `isAngleBertrandRegularCurveOn_iff`,
  `isBertrandRegularCurveOn_iff_exists_angles`, `planarCurvature_bertrandRegularMate`,
  `derivWithin_bertrandRegularMate_eq_zero_iff`.
* `Papers.arxiv_2604_07905.isAngleBertrandRegularWithOn_zero_zero_iff`,
  `eq_line_of_planarCurvature_eq_zero`, `exists_line_of_areAngleRegularMatesWithOn_zero_zero`,
  `isAngleBertrandRegularWithOn_zero_pi_div_two_iff`,
  `isAngleBertrandRegularWithOn_pi_div_two_zero_iff`,
  `isAngleBertrandRegularWithOn_pi_div_two_pi_div_two_iff`,
  `isAngleBertrandRegularWithOn_const_zero_iff`, `isAngleBertrandRegularWithOn_zero_const_iff`.
* `Papers.arxiv_2604_07905.logSpiral`, `logSpiralCounterexample`, `posLogSpiral`,
  `isAngleBertrandRegularCurveOn_posLogSpiral`, `unitCircle_not_involute_bertrand_on_univ`,
  `zero_zero_neg_speed_counterexample`, `pi_div_two_pi_div_two_neg_speed_counterexample`,
  `bertrandRegular_direction_mismatch_counterexample`.

## Source correspondence

* `arXiv:2604.07905v1` (`Nakatsuyama-Takahashi-arXiv.tex`,
  Section 3, lines 252–418):
  - Dense-support convention $\lambda \not\equiv 0$ (lines 265–270):
    `IsNotIdenticallyZeroOn`, `isNotIdenticallyZeroOn_iff_dense_subtype`,
    `IsNotIdenticallyZeroOn.exists_ne_zero_of_subinterval`, `isNotIdenticallyZeroOn_const`,
    `AreBertrandRegularMatesWithOn.exists_ne_on_subinterval`.
  - `\label{Bertrand-regular}` (Definition 3.1): `AreBertrandRegularMatesWithOn`,
    `AreBertrandRegularMatesOn`, `IsBertrandRegularCurveOn`, `AreAngleRegularMatesWithOn`,
    `IsAngleBertrandRegularWithOn`, `IsAngleBertrandRegularCurveOn`.
  - `\label{(v,w)-Bertrand-regular}`,
    `\label{regular-condition}` (Theorem 3.2): `regularMateOrthoExpr`,
    `regularMateSpeedExpr`,
    `isRegularPlaneCurveOn_and_planarRot_of_regularMateSpeedExpr_ne_zero`,
    `isAngleBertrandRegularWithOn_iff`, `isAngleBertrandRegularCurveOn_iff`,
    `isBertrandRegularCurveOn_iff_exists_angles`,
    `exists_isBertrandRegularCurveOn_iff_exists_angles`.
  - Mate curvature and singular-point remark (Remark 3.3, lines 377–386):
    `planarCurvature_bertrandRegularMate`, `derivWithin_bertrandRegularMate_eq_zero_iff`.
  - `\label{special-cases}` (Corollary 3.4, cases (1)–(6)):
    `isAngleBertrandRegularWithOn_zero_zero_iff`, `isAngleBertrandRegularCurveOn_zero_zero_iff`,
    `eq_line_of_planarCurvature_eq_zero`,
    `exists_line_of_areAngleRegularMatesWithOn_zero_zero`,
    `isAngleBertrandRegularWithOn_zero_pi_div_two_iff`,
    `isAngleBertrandRegularCurveOn_zero_pi_div_two_iff`,
    `isAngleBertrandRegularWithOn_pi_div_two_zero_iff`,
    `isAngleBertrandRegularCurveOn_pi_div_two_zero_iff`,
    `isAngleBertrandRegularWithOn_pi_div_two_pi_div_two_iff`,
    `isAngleBertrandRegularCurveOn_pi_div_two_pi_div_two_iff`,
    `isAngleBertrandRegularWithOn_const_zero_iff`,
    `isAngleBertrandRegularWithOn_zero_const_iff`.

## Formalization Notes

1. **Orientation sign for fixed moving-frame angles**: In `\label{(v,w)-Bertrand-regular}` and
   `\label{special-cases}`, when the frame angles $(\theta, \tau)$ are fixed in advance, the
   condition `regularMateSpeedExpr ≠ 0` ensures regularity of
   $\overline{\gamma} = \gamma + \lambda\mathbf{v}$, with
   $\overline{\mathbf{w}}(s) = \mathrm{sign}(A(s))\,\mathbf{v}(s)$ where $A(s)$ denotes
   `\label{regular-condition}`. Matching $\overline{\mathbf{w}} = \mathbf{v}$ with fixed
   $(\theta, \tau)$ therefore requires strict positivity $A(s) > 0$
   (`isAngleBertrandRegularWithOn_iff`, `isAngleBertrandRegularCurveOn_iff`); in particular, in
   special case `(1)` (`zero_zero_neg_speed_counterexample`), `(3)` (`logSpiralCounterexample`), and
   `(4)` (`pi_div_two_pi_div_two_neg_speed_counterexample`), $\neq 0$ allows reversed orientation
   where $A(s) < 0$. When $(\theta, \tau)$ are existentially quantified on a nontrivial interval,
   replacing $\tau$ by $\tau + \pi$ flips the sign of $A(s)$ and recovers equivalence with
   $A(s) \neq 0$ (`isBertrandRegularCurveOn_iff_exists_angles`). In Remark 3.3, both
   $\overline{\mathbf{t}}$ and $\overline{\mathbf{n}}$ reverse when $A(s) < 0$, so
   $\overline{\kappa} = (\theta' - \tau' + \kappa)/|A|$ holds unchanged
   (`planarCurvature_bertrandRegularMate`).
2. **Non-vanishing of $\lambda$ for involute mates**: In special case `(2)` of
   `\label{special-cases}` ($\theta = 0, \tau = \pi/2$), $\lambda(s) = -s + c$ and
   $\kappa(s) \neq 0$ allow $\lambda(c) = 0$ whenever $c \in I$, producing a singular point
   $\dot{\overline{\gamma}}(c) = 0$ (`unitCircle_not_involute_bertrand_on_univ`). The exact
   condition is $-\lambda(s)\kappa(s) > 0$ on $I$
   (`isAngleBertrandRegularWithOn_zero_pi_div_two_iff`).
3. **Direction-field binding in Theorem 3.2**: In `\label{(v,w)-Bertrand-regular}`, $\mathbf{v}$
   and $\overline{\mathbf{w}}$ are given externally, while $\theta, \tau$ are quantified without
   binding $\mathbf{v} = \overline{\mathbf{w}}$ or $\mathbf{v} = \cos\theta\,\mathbf{t} +
   \sin\theta\,\mathbf{n}$ (`bertrandRegular_direction_mismatch_counterexample`); adding those
   bindings recovers exact equivalence (`isBertrandRegularCurveOn_iff_exists_angles`).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2604_07905

open EuclideanGeometry LegendreCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Dense-support predicate `IsNotIdenticallyZeroOn` -/

/-- A function `f : ℝ → ℝ` is not identically zero on `I` ($\lambda \not\equiv 0$) if its
non-vanishing locus `{t ∈ I | f t ≠ 0}` is topologically dense in `I`, i.e.
`I ⊆ closure {t ∈ I | f t ≠ 0}`. -/
def IsNotIdenticallyZeroOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  I ⊆ closure {t ∈ I | f t ≠ 0}

theorem isNotIdenticallyZeroOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsNotIdenticallyZeroOn I f = (I ⊆ closure {t ∈ I | f t ≠ 0}) := rfl

@[simp, grind =] theorem isNotIdenticallyZeroOn_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsNotIdenticallyZeroOn I f ↔ I ⊆ closure {t ∈ I | f t ≠ 0} := Iff.rfl

/-- Transfer of `IsNotIdenticallyZeroOn` across functions agreeing on `I`. -/
theorem IsNotIdenticallyZeroOn.congr {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsNotIdenticallyZeroOn I f) (heq : ∀ t ∈ I, f t = g t) :
    IsNotIdenticallyZeroOn I g := by
  have hset : {t ∈ I | f t ≠ 0} = {t ∈ I | g t ≠ 0} := Set.ext fun t ↦
    ⟨fun ⟨ht, hne⟩ ↦ ⟨ht, heq t ht ▸ hne⟩, fun ⟨ht, hne⟩ ↦ ⟨ht, (heq t ht).symm ▸ hne⟩⟩
  rwa [isNotIdenticallyZeroOn_iff, ← hset]

/-- Equivalence of `IsNotIdenticallyZeroOn` for functions agreeing pointwise on `I`. -/
theorem isNotIdenticallyZeroOn_congr {I : Set ℝ} {f g : ℝ → ℝ} (heq : ∀ t ∈ I, f t = g t) :
    IsNotIdenticallyZeroOn I f ↔ IsNotIdenticallyZeroOn I g :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr fun t ht ↦ (heq t ht).symm⟩

/-- `IsNotIdenticallyZeroOn I f` is equivalent to subspace density of `{x : I | f x ≠ 0}` in `I`. -/
theorem isNotIdenticallyZeroOn_iff_dense_subtype (I : Set ℝ) (f : ℝ → ℝ) :
    IsNotIdenticallyZeroOn I f ↔ Dense {x : I | f x ≠ 0} := by
  have himg : Subtype.val '' {x : I | f x ≠ 0} = {t ∈ I | f t ≠ 0} := Set.ext fun t ↦
    ⟨fun ⟨⟨u, hu⟩, hfu, hut⟩ ↦ hut ▸ ⟨hu, hfu⟩, fun ⟨ht, hft⟩ ↦ ⟨⟨t, ht⟩, hft, rfl⟩⟩
  rw [isNotIdenticallyZeroOn_iff, dense_iff_closure_eq, eq_univ_iff_forall]
  simp only [Subtype.forall, closure_subtype, himg]; rfl

/-- Any function nowhere vanishing on `I` satisfies `IsNotIdenticallyZeroOn I f`. -/
theorem IsNotIdenticallyZeroOn.of_forall_ne_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ I, f t ≠ 0) : IsNotIdenticallyZeroOn I f := by
  rw [isNotIdenticallyZeroOn_iff,
    show {t ∈ I | f t ≠ 0} = I from Set.ext fun t ↦ ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, hf t ht⟩⟩]
  exact subset_closure

/-- If `IsNotIdenticallyZeroOn I f`, then `f` takes a nonzero value on every nontrivial convex
subset `J ⊆ I`. -/
theorem IsNotIdenticallyZeroOn.exists_ne_zero_of_subinterval {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsNotIdenticallyZeroOn I f) (hJ : Convex ℝ J) (hJn : J.Nontrivial) (hJI : J ⊆ I) :
    ∃ t ∈ J, f t ≠ 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hJn
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hsub : Ioo x y ⊆ J := Ioo_subset_Icc_self.trans (hJ.ordConnected.out hx hy)
    have hm : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
    obtain ⟨t, ht_ioo, _, hft⟩ := mem_closure_iff.mp (hf (hJI (hsub hm))) (Ioo x y) isOpen_Ioo hm
    exact ⟨t, hsub ht_ioo, hft⟩
  · have hsub : Ioo y x ⊆ J := Ioo_subset_Icc_self.trans (hJ.ordConnected.out hy hx)
    have hm : (x + y) / 2 ∈ Ioo y x := ⟨by linarith, by linarith⟩
    obtain ⟨t, ht_ioo, _, hft⟩ := mem_closure_iff.mp (hf (hJI (hsub hm))) (Ioo y x) isOpen_Ioo hm
    exact ⟨t, hsub ht_ioo, hft⟩

/-- On a nonempty set `I`, a constant function `fun _ ↦ c` satisfies `IsNotIdenticallyZeroOn` if
and only if `c ≠ 0`. -/
theorem isNotIdenticallyZeroOn_const {I : Set ℝ} (hI : I.Nonempty) (c : ℝ) :
    IsNotIdenticallyZeroOn I (fun _ ↦ c) ↔ c ≠ 0 :=
  ⟨fun hc h0 ↦ by subst h0; obtain ⟨t, ht⟩ := hI; simpa using hc ht,
    fun hc ↦ IsNotIdenticallyZeroOn.of_forall_ne_zero fun _ _ ↦ hc⟩

/-- Dense support on `I` is invariant under negation (`-f`). -/
@[grind =] theorem isNotIdenticallyZeroOn_neg_pi (I : Set ℝ) (f : ℝ → ℝ) :
    IsNotIdenticallyZeroOn I (-f) ↔ IsNotIdenticallyZeroOn I f := by
  simp [isNotIdenticallyZeroOn_iff]

/-- Dense support on `I` is invariant under pointwise negation `fun t ↦ -f t`. -/
theorem isNotIdenticallyZeroOn_neg (I : Set ℝ) (f : ℝ → ℝ) :
    IsNotIdenticallyZeroOn I (fun t ↦ -f t) ↔ IsNotIdenticallyZeroOn I f :=
  isNotIdenticallyZeroOn_neg_pi I f

/-- **Density cancellation principle**: if `f` has dense support on `I`, `g` is continuous on `I`,
and `f t * g t = 0` for all `t ∈ I`, then `g` vanishes identically on `I`. -/
theorem IsNotIdenticallyZeroOn.eq_zero_of_continuousOn_mul_eq_zero {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsNotIdenticallyZeroOn I f) (hg : ContinuousOn g I)
    (hfg : ∀ t ∈ I, f t * g t = 0) :
    ∀ t ∈ I, g t = 0 := by
  intro t ht
  let S : Set ℝ := {u ∈ I | f u ≠ 0}
  have hne : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hf ht)
  have h1 : Tendsto g (𝓝[S] t) (𝓝 (g t)) :=
    (hg t ht).tendsto.mono_left (nhdsWithin_mono t fun u hu ↦ hu.1)
  have h2 : Tendsto g (𝓝[S] t) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr <|
      Eventually.of_forall fun u hu ↦ ((mul_eq_zero.mp (hfg u hu.1)).resolve_left hu.2).symm)
  exact tendsto_nhds_unique h1 h2

/-! ### 2. Bertrand regular plane curves and moving-frame angle mates -/

/-- Two regular plane curves `γ` and `γBar` on `I` are `(v, wBar)`-regular mates with scalar
function `lam` if `v` and `wBar` are smooth unit vector fields on `I`, `lam` is smooth on `I` with
`IsNotIdenticallyZeroOn I lam`, and `γBar t = γ t + lam t • v t` and `v t = wBar t` hold for all
`t ∈ I`. -/
def AreBertrandRegularMatesWithOn (I : Set ℝ) (γ γBar v wBar : ℝ → ℝ²) (lam : ℝ → ℝ) : Prop :=
  IsRegularPlaneCurveOn I γ ∧ IsRegularPlaneCurveOn I γBar ∧
    ContDiffOn ℝ ∞ v I ∧ ContDiffOn ℝ ∞ wBar I ∧ (∀ t ∈ I, ‖v t‖ = 1) ∧ (∀ t ∈ I, ‖wBar t‖ = 1) ∧
    ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
    (∀ t ∈ I, γBar t = γ t + lam t • v t) ∧ ∀ t ∈ I, v t = wBar t

theorem areBertrandRegularMatesWithOn_def (I : Set ℝ) (γ γBar v wBar : ℝ → ℝ²) (lam : ℝ → ℝ) :
    AreBertrandRegularMatesWithOn I γ γBar v wBar lam =
      (IsRegularPlaneCurveOn I γ ∧ IsRegularPlaneCurveOn I γBar ∧
        ContDiffOn ℝ ∞ v I ∧ ContDiffOn ℝ ∞ wBar I ∧ (∀ t ∈ I, ‖v t‖ = 1) ∧
        (∀ t ∈ I, ‖wBar t‖ = 1) ∧ ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ t ∈ I, γBar t = γ t + lam t • v t) ∧ ∀ t ∈ I, v t = wBar t) := rfl

@[simp, grind =] theorem areBertrandRegularMatesWithOn_iff (I : Set ℝ) (γ γBar v wBar : ℝ → ℝ²)
    (lam : ℝ → ℝ) :
    AreBertrandRegularMatesWithOn I γ γBar v wBar lam ↔
      IsRegularPlaneCurveOn I γ ∧ IsRegularPlaneCurveOn I γBar ∧
        ContDiffOn ℝ ∞ v I ∧ ContDiffOn ℝ ∞ wBar I ∧ (∀ t ∈ I, ‖v t‖ = 1) ∧
        (∀ t ∈ I, ‖wBar t‖ = 1) ∧ ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ t ∈ I, γBar t = γ t + lam t • v t) ∧ ∀ t ∈ I, v t = wBar t := Iff.rfl

/-- Symmetry of `AreBertrandRegularMatesWithOn` upon negating `lam` and swapping the two curves and
direction fields. -/
theorem AreBertrandRegularMatesWithOn.symm {I : Set ℝ} {γ γBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreBertrandRegularMatesWithOn I γ γBar v wBar lam) :
    AreBertrandRegularMatesWithOn I γBar γ wBar v (fun t ↦ -lam t) := by
  rcases h with ⟨hγ, hγBar, hv, hw, hv1, hw1, hlam, hnz, hrel, hvw⟩
  refine ⟨hγBar, hγ, hw, hv, hw1, hv1, hlam.neg, (isNotIdenticallyZeroOn_neg I lam).mpr hnz,
    fun t ht ↦ ?_, fun t ht ↦ (hvw t ht).symm⟩
  rw [hrel t ht, ← hvw t ht, neg_smul, add_neg_cancel_right]

/-- Bertrand regular mates differ at some point of every nontrivial convex subinterval `J ⊆ I`. -/
theorem AreBertrandRegularMatesWithOn.exists_ne_on_subinterval {I J : Set ℝ}
    {γ γBar v wBar : ℝ → ℝ²} {lam : ℝ → ℝ}
    (h : AreBertrandRegularMatesWithOn I γ γBar v wBar lam)
    (hJ : Convex ℝ J) (hJn : J.Nontrivial) (hJI : J ⊆ I) :
    ∃ t ∈ J, γBar t ≠ γ t := by
  obtain ⟨t, htJ, hlam_ne⟩ := h.2.2.2.2.2.2.2.1.exists_ne_zero_of_subinterval hJ hJn hJI
  refine ⟨t, htJ, fun heq ↦ hlam_ne ?_⟩
  have hsmul : lam t • v t = 0 := by
    have hrel := h.2.2.2.2.2.2.2.2.1 t (hJI htJ)
    rw [heq] at hrel; simpa using hrel.symm
  have hv_ne : v t ≠ 0 := norm_ne_zero_iff.mp (by rw [h.2.2.2.2.1 t (hJI htJ)]; exact one_ne_zero)
  exact (smul_eq_zero.mp hsmul).resolve_right hv_ne

/-- Two regular plane curves `γ` and `γBar` on `I` are `(v, wBar)`-regular mates if there exists a
smooth dense-support scalar function `lam` witnessing `AreBertrandRegularMatesWithOn`. -/
def AreBertrandRegularMatesOn (I : Set ℝ) (γ γBar v wBar : ℝ → ℝ²) : Prop :=
  ∃ lam, AreBertrandRegularMatesWithOn I γ γBar v wBar lam

theorem areBertrandRegularMatesOn_def (I : Set ℝ) (γ γBar v wBar : ℝ → ℝ²) :
    AreBertrandRegularMatesOn I γ γBar v wBar =
      ∃ lam, AreBertrandRegularMatesWithOn I γ γBar v wBar lam := rfl

@[simp, grind =] theorem areBertrandRegularMatesOn_iff (I : Set ℝ) (γ γBar v wBar : ℝ → ℝ²) :
    AreBertrandRegularMatesOn I γ γBar v wBar ↔
      ∃ lam, AreBertrandRegularMatesWithOn I γ γBar v wBar lam := Iff.rfl

/-- Symmetry of `AreBertrandRegularMatesOn`. -/
theorem AreBertrandRegularMatesOn.symm {I : Set ℝ} {γ γBar v wBar : ℝ → ℝ²}
    (h : AreBertrandRegularMatesOn I γ γBar v wBar) :
    AreBertrandRegularMatesOn I γBar γ wBar v :=
  let ⟨lam, hlam⟩ := h; ⟨fun t ↦ -lam t, hlam.symm⟩

/-- A curve `γ` on `I` is a `(v, wBar)`-Bertrand regular plane curve if there exists a regular
plane curve `γBar` on `I` such that `γ` and `γBar` are `(v, wBar)`-regular mates. -/
def IsBertrandRegularCurveOn (I : Set ℝ) (γ v wBar : ℝ → ℝ²) : Prop :=
  ∃ γBar, AreBertrandRegularMatesOn I γ γBar v wBar

theorem isBertrandRegularCurveOn_def (I : Set ℝ) (γ v wBar : ℝ → ℝ²) :
    IsBertrandRegularCurveOn I γ v wBar = ∃ γBar, AreBertrandRegularMatesOn I γ γBar v wBar := rfl

@[simp, grind =] theorem isBertrandRegularCurveOn_iff (I : Set ℝ) (γ v wBar : ℝ → ℝ²) :
    IsBertrandRegularCurveOn I γ v wBar ↔ ∃ γBar, AreBertrandRegularMatesOn I γ γBar v wBar :=
  Iff.rfl

/-- Fixed-angle Bertrand regular mate relation on `I`, specializing `v` and `wBar` to the Frenet
frame directions `planarRot (θ s) (regularTangent I γ s)` and
`planarRot (τ s) (regularTangent I γBar s)`. -/
def AreAngleRegularMatesWithOn (I : Set ℝ) (γ γBar : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) : Prop :=
  AreBertrandRegularMatesWithOn I γ γBar (fun s ↦ planarRot (θ s) (regularTangent I γ s))
    (fun s ↦ planarRot (τ s) (regularTangent I γBar s)) lam

theorem areAngleRegularMatesWithOn_def (I : Set ℝ) (γ γBar : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) :
    AreAngleRegularMatesWithOn I γ γBar θ τ lam =
      AreBertrandRegularMatesWithOn I γ γBar (fun s ↦ planarRot (θ s) (regularTangent I γ s))
        (fun s ↦ planarRot (τ s) (regularTangent I γBar s)) lam := rfl

@[simp, grind =] theorem areAngleRegularMatesWithOn_iff (I : Set ℝ) (γ γBar : ℝ → ℝ²)
    (θ τ lam : ℝ → ℝ) :
    AreAngleRegularMatesWithOn I γ γBar θ τ lam ↔
      AreBertrandRegularMatesWithOn I γ γBar (fun s ↦ planarRot (θ s) (regularTangent I γ s))
        (fun s ↦ planarRot (τ s) (regularTangent I γBar s)) lam := Iff.rfl

/-- `γ` admits a regular mate `γBar` on `I` for fixed frame-angle functions `(θ, τ)` and distance
function `lam`. -/
def IsAngleBertrandRegularWithOn (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) : Prop :=
  ∃ γBar, AreAngleRegularMatesWithOn I γ γBar θ τ lam

theorem isAngleBertrandRegularWithOn_def (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) :
    IsAngleBertrandRegularWithOn I γ θ τ lam =
      ∃ γBar, AreAngleRegularMatesWithOn I γ γBar θ τ lam := rfl

@[simp, grind =] theorem isAngleBertrandRegularWithOn_iff_exists_mate (I : Set ℝ) (γ : ℝ → ℝ²)
    (θ τ lam : ℝ → ℝ) :
    IsAngleBertrandRegularWithOn I γ θ τ lam ↔
      ∃ γBar, AreAngleRegularMatesWithOn I γ γBar θ τ lam := Iff.rfl

/-- `γ` is a Bertrand regular plane curve on `I` with fixed Frenet-frame angle functions `(θ, τ)`
if there exist a regular mate `γBar` and a scalar function `lam` satisfying
`AreAngleRegularMatesWithOn I γ γBar θ τ lam`. -/
def IsAngleBertrandRegularCurveOn (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ : ℝ → ℝ) : Prop :=
  ∃ γBar lam, AreAngleRegularMatesWithOn I γ γBar θ τ lam

theorem isAngleBertrandRegularCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ : ℝ → ℝ) :
    IsAngleBertrandRegularCurveOn I γ θ τ =
      ∃ γBar lam, AreAngleRegularMatesWithOn I γ γBar θ τ lam := rfl

@[simp, grind =] theorem isAngleBertrandRegularCurveOn_iff_exists_mate (I : Set ℝ) (γ : ℝ → ℝ²)
    (θ τ : ℝ → ℝ) :
    IsAngleBertrandRegularCurveOn I γ θ τ ↔
      ∃ γBar lam, AreAngleRegularMatesWithOn I γ γBar θ τ lam := Iff.rfl

/-- Reindexing `IsAngleBertrandRegularCurveOn` in terms of `IsAngleBertrandRegularWithOn`. -/
theorem isAngleBertrandRegularCurveOn_iff_exists_with (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ : ℝ → ℝ) :
    IsAngleBertrandRegularCurveOn I γ θ τ ↔ ∃ lam, IsAngleBertrandRegularWithOn I γ θ τ lam :=
  exists_comm

/-! ### 3. Scalar mate expressions, existence characterization, and mate curvature -/

/-- Normal-component scalar expression governing orthogonality of $\dot{\overline{\gamma}}$ to the
candidate mate normal:
$(\cos\theta + \lambda')\sin\tau - (\sin\theta - \lambda(\theta' + \kappa))\cos\tau$. -/
noncomputable def regularMateOrthoExpr (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Real.cos (θ s) + derivWithin lam I s) * Real.sin (τ s) -
    (Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s)) *
      Real.cos (τ s)

theorem regularMateOrthoExpr_def (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (s : ℝ) :
    regularMateOrthoExpr I γ θ τ lam s =
      (Real.cos (θ s) + derivWithin lam I s) * Real.sin (τ s) -
        (Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s)) *
          Real.cos (τ s) := rfl

/-- Tangential-speed scalar expression governing regularity and tangent orientation of
$\overline{\gamma} = \gamma + \lambda\mathbf{v}$:
$(\cos\theta + \lambda')\cos\tau + (\sin\theta - \lambda(\theta' + \kappa))\sin\tau$. -/
noncomputable def regularMateSpeedExpr (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Real.cos (θ s) + derivWithin lam I s) * Real.cos (τ s) +
    (Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s)) *
      Real.sin (τ s)

theorem regularMateSpeedExpr_def (I : Set ℝ) (γ : ℝ → ℝ²) (θ τ lam : ℝ → ℝ) (s : ℝ) :
    regularMateSpeedExpr I γ θ τ lam s =
      (Real.cos (θ s) + derivWithin lam I s) * Real.cos (τ s) +
        (Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s)) *
          Real.sin (τ s) := rfl

/-- Smoothness of `regularMateOrthoExpr` on a nontrivial convex interval `I`. -/
theorem contDiffOn_regularMateOrthoExpr {I : Set ℝ} {γ : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I) :
    ContDiffOn ℝ ∞ (regularMateOrthoExpr I γ θ τ lam) I := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have hp := (Real.contDiff_cos.comp_contDiffOn hθ).add (hlam.derivWithin hIu (by simp))
  have hq := (Real.contDiff_sin.comp_contDiffOn hθ).sub
    (hlam.mul ((hθ.derivWithin hIu (by simp)).add (hγ.contDiffOn_planarSignedCurvatureOn hI hIn)))
  exact (hp.mul (Real.contDiff_sin.comp_contDiffOn hτ)).sub
    (hq.mul (Real.contDiff_cos.comp_contDiffOn hτ))

/-- Smoothness of `regularMateSpeedExpr` on a nontrivial convex interval `I`. -/
theorem contDiffOn_regularMateSpeedExpr {I : Set ℝ} {γ : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I) :
    ContDiffOn ℝ ∞ (regularMateSpeedExpr I γ θ τ lam) I := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have hp := (Real.contDiff_cos.comp_contDiffOn hθ).add (hlam.derivWithin hIu (by simp))
  have hq := (Real.contDiff_sin.comp_contDiffOn hθ).sub
    (hlam.mul ((hθ.derivWithin hIu (by simp)).add (hγ.contDiffOn_planarSignedCurvatureOn hI hIn)))
  exact (hp.mul (Real.contDiff_cos.comp_contDiffOn hτ)).add
    (hq.mul (Real.contDiff_sin.comp_contDiffOn hτ))

private lemma coeff_of_smul_add_smul_rot90 {u w : ℝ²} (hu : ‖u‖ = 1) {a b : ℝ}
    (hw : w = a • u + b • rot90 u) : a = ⟪w, u⟫_ℝ ∧ b = ⟪w, rot90 u⟫_ℝ := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hr2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by rw [inner_rot90_rot90, hu2]
  constructor
  · rw [hw, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2, inner_rot90_self]
    ring
  · rw [hw, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_rot90, hr2]
    ring

private lemma derivWithin_bertrandDeformation_in_v {I : Set ℝ} {γ γBar : ℝ → ℝ²} {θ lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hγBar : ∀ s ∈ I, γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s))
    {s : ℝ} (hs : s ∈ I) :
    derivWithin γBar I s =
      (Real.cos (θ s) + derivWithin lam I s) • planarRot (θ s) (regularTangent I γ s) -
        (Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s)) •
          rot90 (planarRot (θ s) (regularTangent I γ s)) := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  let v : ℝ → ℝ² := fun u ↦ planarRot (θ u) (regularTangent I γ u)
  have hv_smooth : ContDiffOn ℝ ∞ v I :=
    contDiffOn_planarRot hθ (hγ.contDiffOn_regularTangent hI hIn)
  have ht_eq : derivWithin γ I s = Real.cos (θ s) • v s - Real.sin (θ s) • rot90 (v s) := by
    rw [← regularTangent_of_unitSpeed (hunit s hs)]
    have h : planarRot (-θ s) (v s) = regularTangent I γ s := by
      dsimp only [v]; rw [planarRot_planarRot, add_neg_cancel, planarRot_zero_apply]
    rw [← h, planarRot_apply, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]
  have hd_γ : HasDerivWithinAt γ (Real.cos (θ s) • v s - Real.sin (θ s) • rot90 (v s)) I s :=
    ht_eq ▸ (hγ.contDiffOn.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hd_lam : HasDerivWithinAt lam (derivWithin lam I s) I s :=
    (hlam.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hd_v : HasDerivWithinAt v
      ((derivWithin θ I s + planarSignedCurvatureOn I γ s) • rot90 (v s)) I s :=
    (hγ.derivWithin_planarRot_regularTangent_of_unitSpeed hI hIn hs (hunit s hs)
      (hθ.differentiableOn (by simp) s hs)) ▸
      (hv_smooth.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hd_bar := (hd_γ.add (hd_lam.smul hd_v)).congr (fun u hu ↦ hγBar u hu) (hγBar s hs)
  rw [hd_bar.derivWithin (hIu s hs)]
  ext i; simp only [v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma derivWithin_bertrandDeformation_in_uBar {I : Set ℝ} {γ γBar : ℝ → ℝ²}
    {θ lam : ℝ → ℝ} (τ : ℝ → ℝ) (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I)
    (hIn : I.Nontrivial) (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hγBar : ∀ s ∈ I, γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s))
    {s : ℝ} (hs : s ∈ I) :
    derivWithin γBar I s =
      regularMateSpeedExpr I γ θ τ lam s • planarRot (θ s - τ s) (regularTangent I γ s) +
      regularMateOrthoExpr I γ θ τ lam s •
        rot90 (planarRot (θ s - τ s) (regularTangent I γ s)) := by
  rw [derivWithin_bertrandDeformation_in_v hγ hI hIn hunit hθ hlam hγBar hs]
  let u : ℝ² := planarRot (θ s - τ s) (regularTangent I γ s)
  have hv_eq : planarRot (θ s) (regularTangent I γ s) = planarRot (τ s) u := by
    simp [u, planarRot_planarRot]
  rw [hv_eq, rot90_planarRot, planarRot_apply, regularMateSpeedExpr_def, regularMateOrthoExpr_def]
  ext i; simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Singular-point characterization for moving-frame deformations**: along a unit-speed regular
plane curve `γ` on a nontrivial convex set `I`, a smooth deformation
`γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s)` has a singular point at `s ∈ I`
(`derivWithin γBar I s = 0`) if and only if both `Real.cos (θ s) + derivWithin lam I s = 0` and
`Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s) = 0`. -/
theorem derivWithin_bertrandRegularMate_eq_zero_iff {I : Set ℝ} {γ γBar : ℝ → ℝ²}
    {θ lam : ℝ → ℝ} (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hγBar : ∀ s ∈ I, γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s))
    {s : ℝ} (hs : s ∈ I) :
    derivWithin γBar I s = 0 ↔
      Real.cos (θ s) + derivWithin lam I s = 0 ∧
        Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s) = 0 := by
  rw [derivWithin_bertrandDeformation_in_v hγ hI hIn hunit hθ hlam hγBar hs]
  have hv1 : ‖planarRot (θ s) (regularTangent I γ s)‖ = 1 := by
    simp [(planarRot (θ s)).norm_map, hγ.norm_regularTangent hs]
  refine ⟨fun h0 ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp, hq]⟩
  have h0' : (0 : ℝ²) = (Real.cos (θ s) + derivWithin lam I s) •
      planarRot (θ s) (regularTangent I γ s) +
      (-(Real.sin (θ s) - lam s * (derivWithin θ I s + planarSignedCurvatureOn I γ s))) •
        rot90 (planarRot (θ s) (regularTangent I γ s)) := by
    rw [neg_smul, ← sub_eq_add_neg]; exact h0.symm
  obtain ⟨hp, hnq⟩ := coeff_of_smul_add_smul_rot90 hv1 h0'
  simp only [inner_zero_left] at hp hnq
  exact ⟨hp, neg_eq_zero.mp hnq⟩

/-- **Speed and orientation sign law under `regularMateSpeedExpr ≠ 0`**: when
`regularMateOrthoExpr I γ θ τ lam s = 0` and `regularMateSpeedExpr I γ θ τ lam s ≠ 0` for all
`s ∈ I`, the curve `γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s)` is a regular
plane curve on `I` with speed `‖derivWithin γBar I s‖ = |regularMateSpeedExpr I γ θ τ lam s|`,
unit tangent `Real.sign A • planarRot (θ s - τ s) (regularTangent I γ s)`, and rotated frame vector
`planarRot (τ s) (regularTangent I γBar s) = Real.sign A • planarRot (θ s) (regularTangent I γ s)`
where `A = regularMateSpeedExpr I γ θ τ lam s`. -/
theorem isRegularPlaneCurveOn_and_planarRot_of_regularMateSpeedExpr_ne_zero
    {I : Set ℝ} {γ γBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hγBar : ∀ s ∈ I, γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s))
    (hB : ∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0)
    (hA : ∀ s ∈ I, regularMateSpeedExpr I γ θ τ lam s ≠ 0) :
    IsRegularPlaneCurveOn I γBar ∧
      (∀ s ∈ I, ‖derivWithin γBar I s‖ = |regularMateSpeedExpr I γ θ τ lam s|) ∧
      (∀ s ∈ I, regularTangent I γBar s =
        Real.sign (regularMateSpeedExpr I γ θ τ lam s) •
          planarRot (θ s - τ s) (regularTangent I γ s)) ∧
      ∀ s ∈ I, planarRot (τ s) (regularTangent I γBar s) =
        Real.sign (regularMateSpeedExpr I γ θ τ lam s) •
          planarRot (θ s) (regularTangent I γ s) := by
  have hbar_smooth : ContDiffOn ℝ ∞ γBar I :=
    (hγ.contDiffOn.add (hlam.smul
      (contDiffOn_planarRot hθ (hγ.contDiffOn_regularTangent hI hIn)))).congr hγBar
  have hd_eq : ∀ s ∈ I, derivWithin γBar I s =
      regularMateSpeedExpr I γ θ τ lam s • planarRot (θ s - τ s) (regularTangent I γ s) := by
    intro s hs
    rw [derivWithin_bertrandDeformation_in_uBar τ hγ hI hIn hunit hθ hlam hγBar hs, hB s hs,
      zero_smul, add_zero]
  have hnorm : ∀ s ∈ I, ‖derivWithin γBar I s‖ = |regularMateSpeedExpr I γ θ τ lam s| := by
    intro s hs
    rw [hd_eq s hs, norm_smul, Real.norm_eq_abs, (planarRot _).norm_map,
      hγ.norm_regularTangent hs, mul_one]
  have hreg : IsRegularPlaneCurveOn I γBar := (isRegularPlaneCurveOn_iff _ _).mpr
    ⟨hbar_smooth, fun s hs ↦ norm_ne_zero_iff.mp
      (by rw [hnorm s hs]; exact abs_ne_zero.mpr (hA s hs))⟩
  have htan : ∀ s ∈ I, regularTangent I γBar s =
      Real.sign (regularMateSpeedExpr I γ θ τ lam s) •
        planarRot (θ s - τ s) (regularTangent I γ s) := by
    intro s hs; set A := regularMateSpeedExpr I γ θ τ lam s; have hAne : A ≠ 0 := hA s hs
    rw [regularTangent_def, hnorm s hs, hd_eq s hs, smul_smul]
    have hscalar : |A|⁻¹ * A = Real.sign A := by
      rcases lt_or_gt_of_ne hAne with hneg | hpos
      · rw [abs_of_neg hneg, Real.sign_of_neg hneg]; field_simp [hneg.ne]
      · rw [abs_of_pos hpos, Real.sign_of_pos hpos]; field_simp [hpos.ne']
    rw [hscalar]
  refine ⟨hreg, hnorm, htan, fun s hs ↦ ?_⟩
  rw [htan s hs, map_smul, planarRot_planarRot, sub_add_cancel]

/-- Characterization of `AreAngleRegularMatesWithOn` along a unit-speed regular plane curve `γ`:
`γ` and `γBar` are fixed-angle `(θ, τ)`-regular mates with `lam` if and only if `lam` is smooth
with dense support on `I`, `γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s)`,
`regularMateOrthoExpr = 0`, and `0 < regularMateSpeedExpr` on `I`. -/
theorem areAngleRegularMatesWithOn_iff_ortho_and_speed_pos
    {I : Set ℝ} {γ γBar : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    AreAngleRegularMatesWithOn I γ γBar θ τ lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ s ∈ I, γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s)) ∧
        (∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0) ∧
        ∀ s ∈ I, 0 < regularMateSpeedExpr I γ θ τ lam s := by
  refine ⟨fun h ↦ ?_, fun ⟨hlam, hnz, hrel, hB, hApos⟩ ↦ ?_⟩
  · rcases h with ⟨_, hγBar, _, _, _, _, hlam, hnz, hrel, hvw⟩
    have hAB : ∀ s ∈ I, regularMateSpeedExpr I γ θ τ lam s = ‖derivWithin γBar I s‖ ∧
        regularMateOrthoExpr I γ θ τ lam s = 0 := fun s hs ↦ by
      have hu_eq : planarRot (θ s - τ s) (regularTangent I γ s) = regularTangent I γBar s :=
        (planarRot (τ s)).injective (by simpa [planarRot_planarRot] using hvw s hs)
      have hd1 := derivWithin_bertrandDeformation_in_uBar τ hγ hI hIn hunit hθ hlam hrel hs
      rw [hu_eq] at hd1
      obtain ⟨hA, hB⟩ := coeff_of_smul_add_smul_rot90 (hγBar.norm_regularTangent hs) hd1
      rw [← norm_derivWithin_smul_regularTangent I γBar s] at hA hB
      have ht2 : ⟪regularTangent I γBar s, regularTangent I γBar s⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hγBar.norm_regularTangent hs, one_pow]
      rw [real_inner_smul_left, ht2, mul_one] at hA
      rw [real_inner_smul_left, inner_self_rot90, mul_zero] at hB; exact ⟨hA, hB⟩
    exact ⟨hlam, hnz, hrel, fun s hs ↦ (hAB s hs).2,
      fun s hs ↦ (hAB s hs).1 ▸ hγBar.norm_derivWithin_pos hs⟩
  · obtain ⟨hγBar, _, _, hfw⟩ :=
      isRegularPlaneCurveOn_and_planarRot_of_regularMateSpeedExpr_ne_zero
        hγ hI hIn hunit hθ hlam hrel hB fun s hs ↦ (hApos s hs).ne'
    refine ⟨hγ, hγBar, contDiffOn_planarRot hθ (hγ.contDiffOn_regularTangent hI hIn),
      contDiffOn_planarRot hτ (hγBar.contDiffOn_regularTangent hI hIn),
      fun s hs ↦ by simp [(planarRot _).norm_map, hγ.norm_regularTangent hs],
      fun s hs ↦ by simp [(planarRot _).norm_map, hγBar.norm_regularTangent hs],
      hlam, hnz, hrel, fun s hs ↦ ?_⟩
    dsimp only; rw [hfw s hs, Real.sign_of_pos (hApos s hs), one_smul]

/-- **Fixed-angle Bertrand existence characterization with prescribed `lam`**: for a unit-speed
regular plane curve `γ` and smooth angle functions `θ, τ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularWithOn I γ θ τ lam` holds if and only if `lam` is smooth with dense support
on `I`, `regularMateOrthoExpr I γ θ τ lam s = 0`, and `0 < regularMateSpeedExpr I γ θ τ lam s` for
all `s ∈ I`. -/
theorem isAngleBertrandRegularWithOn_iff {I : Set ℝ} {γ : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    IsAngleBertrandRegularWithOn I γ θ τ lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0) ∧
        ∀ s ∈ I, 0 < regularMateSpeedExpr I γ θ τ lam s := by
  refine ⟨fun ⟨γBar, h⟩ ↦ ?_, fun ⟨hlam, hnz, hB, hA⟩ ↦ ?_⟩
  · obtain ⟨hlam, hnz, _, hB, hA⟩ :=
      (areAngleRegularMatesWithOn_iff_ortho_and_speed_pos hγ hI hIn hunit hθ hτ).mp h
    exact ⟨hlam, hnz, hB, hA⟩
  · exact ⟨fun s ↦ γ s + lam s • planarRot (θ s) (regularTangent I γ s),
      (areAngleRegularMatesWithOn_iff_ortho_and_speed_pos hγ hI hIn hunit hθ hτ).mpr
        ⟨hlam, hnz, fun _ _ ↦ rfl, hB, hA⟩⟩

/-- **Fixed-angle Bertrand regular curve characterization**: for a unit-speed regular plane curve
`γ` and smooth angle functions `θ, τ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularCurveOn I γ θ τ` holds if and only if there exists a smooth dense-support
function `lam` on `I` satisfying `regularMateOrthoExpr I γ θ τ lam s = 0` and
`0 < regularMateSpeedExpr I γ θ τ lam s` for all `s ∈ I`. -/
theorem isAngleBertrandRegularCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ²} {θ τ : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    IsAngleBertrandRegularCurveOn I γ θ τ ↔
      ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0) ∧
        ∀ s ∈ I, 0 < regularMateSpeedExpr I γ θ τ lam s := by
  rw [isAngleBertrandRegularCurveOn_iff_exists_with]
  exact exists_congr fun lam ↦ isAngleBertrandRegularWithOn_iff hγ hI hIn hunit hθ hτ

private lemma exists_tau_pos_of_speed_ne_zero {I : Set ℝ} {γ : ℝ → ℝ²} {θ τ lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hB : ∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0)
    (hAne : ∀ s ∈ I, regularMateSpeedExpr I γ θ τ lam s ≠ 0) :
    ∃ τ' : ℝ → ℝ, ContDiffOn ℝ ∞ τ' I ∧
      (∀ s ∈ I, regularMateOrthoExpr I γ θ τ' lam s = 0) ∧
      ∀ s ∈ I, 0 < regularMateSpeedExpr I γ θ τ' lam s := by
  have hA_cont := (contDiffOn_regularMateSpeedExpr hγ hI hIn hθ hτ hlam).continuousOn
  by_cases hpos : ∀ s ∈ I, 0 < regularMateSpeedExpr I γ θ τ lam s
  · exact ⟨τ, hτ, hB, hpos⟩
  · have hneg : ∀ s ∈ I, regularMateSpeedExpr I γ θ τ lam s < 0 := by
      obtain ⟨s₁, hs₁, hle₁⟩ : ∃ s₁ ∈ I, regularMateSpeedExpr I γ θ τ lam s₁ ≤ 0 := by
        push Not at hpos; exact hpos
      have hneg₁ : regularMateSpeedExpr I γ θ τ lam s₁ < 0 := lt_of_le_of_ne hle₁ (hAne s₁ hs₁)
      intro s₂ hs₂; by_contra hnot₂
      have hpos₂ : 0 < regularMateSpeedExpr I γ θ τ lam s₂ :=
        lt_of_le_of_ne (not_lt.mp hnot₂) (hAne s₂ hs₂).symm
      obtain ⟨s, hsI, hs0⟩ := hI.isPreconnected.intermediate_value hs₁ hs₂ hA_cont
        ⟨hneg₁.le, hpos₂.le⟩
      exact hAne s hsI hs0
    refine ⟨fun s ↦ τ s + Real.pi, hτ.add contDiffOn_const, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have h0 := hB s hs
      simp only [regularMateOrthoExpr_def, Real.cos_add_pi, Real.sin_add_pi] at h0 ⊢; linarith
    · have hn := hneg s hs
      simp only [regularMateSpeedExpr_def, Real.cos_add_pi, Real.sin_add_pi] at hn ⊢; linarith

/-- **Existential-angle Bertrand regular curve characterization**: for smooth unit vector fields
`v, wBar` and a unit-speed regular plane curve `γ` on a nontrivial convex interval `I`,
`IsBertrandRegularCurveOn I γ v wBar` holds if and only if `v` and `wBar` agree on `I` and there
exist smooth functions `lam, θ, τ` on `I` with `IsNotIdenticallyZeroOn I lam` such that `θ` lifts
`v` along `regularTangent I γ`, `regularMateOrthoExpr I γ θ τ lam = 0` on `I`, and
`regularMateSpeedExpr I γ θ τ lam ≠ 0` on `I`. -/
theorem isBertrandRegularCurveOn_iff_exists_angles {I : Set ℝ} {γ v wBar : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hv : ContDiffOn ℝ ∞ v I) (hwBar : ContDiffOn ℝ ∞ wBar I)
    (hv1 : ∀ s ∈ I, ‖v s‖ = 1) (hwBar1 : ∀ s ∈ I, ‖wBar s‖ = 1) :
    IsBertrandRegularCurveOn I γ v wBar ↔
      (∀ s ∈ I, v s = wBar s) ∧
        ∃ lam θ τ : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
          ContDiffOn ℝ ∞ θ I ∧ ContDiffOn ℝ ∞ τ I ∧
          (∀ s ∈ I, v s = planarRot (θ s) (regularTangent I γ s)) ∧
          (∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0) ∧
          ∀ s ∈ I, regularMateSpeedExpr I γ θ τ lam s ≠ 0 := by
  refine ⟨fun ⟨γBar, lam, h⟩ ↦ ?_, fun ⟨hvw, lam, θ, τ, hlam, hnz, hθ, hτ, hvθ, hB, hAne⟩ ↦ ?_⟩
  · rcases h with ⟨_, hγBar, _, _, _, _, hlam, hnz, hrel, hvw⟩
    obtain ⟨θ, hθ, hvθ⟩ := exists_contDiffOn_planarRot_eq hI hIn
      (hγ.contDiffOn_regularTangent hI hIn) hv (fun s hs ↦ hγ.norm_regularTangent hs) hv1
    obtain ⟨τ, hτ, hwτ⟩ := exists_contDiffOn_planarRot_eq hI hIn
      (hγBar.contDiffOn_regularTangent hI hIn) hwBar
      (fun s hs ↦ hγBar.norm_regularTangent hs) hwBar1
    have hangle : AreAngleRegularMatesWithOn I γ γBar θ τ lam :=
      ⟨hγ, hγBar, contDiffOn_planarRot hθ (hγ.contDiffOn_regularTangent hI hIn),
        contDiffOn_planarRot hτ (hγBar.contDiffOn_regularTangent hI hIn),
        fun s hs ↦ by simp [(planarRot _).norm_map, hγ.norm_regularTangent hs],
        fun s hs ↦ by simp [(planarRot _).norm_map, hγBar.norm_regularTangent hs],
        hlam, hnz, fun s hs ↦ by dsimp only; rw [← hvθ s hs]; exact hrel s hs,
        fun s hs ↦ by dsimp only; rw [← hvθ s hs, ← hwτ s hs, hvw s hs]⟩
    obtain ⟨_, _, _, hB, hApos⟩ :=
      (areAngleRegularMatesWithOn_iff_ortho_and_speed_pos hγ hI hIn hunit hθ hτ).mp hangle
    exact ⟨hvw, lam, θ, τ, hlam, hnz, hθ, hτ, hvθ, hB, fun s hs ↦ (hApos s hs).ne'⟩
  · obtain ⟨τ', hτ', hB', hpos'⟩ :=
      exists_tau_pos_of_speed_ne_zero hγ hI hIn hθ hτ hlam hB hAne
    obtain ⟨γBar, _, hγBar, _, _, _, _, _, _, hrel, _⟩ :=
      (isAngleBertrandRegularWithOn_iff hγ hI hIn hunit hθ hτ').mpr ⟨hlam, hnz, hB', hpos'⟩
    exact ⟨γBar, lam, hγ, hγBar, hv, hwBar, hv1, hwBar1, hlam, hnz,
      fun s hs ↦ by rw [hvθ s hs]; exact hrel s hs, hvw⟩

/-- Variant of `isBertrandRegularCurveOn_iff_exists_angles` quantifying over `wBar`: for a smooth
unit vector field `v` and unit-speed regular plane curve `γ` on a nontrivial convex interval `I`,
`∃ wBar, IsBertrandRegularCurveOn I γ v wBar` is equivalent to the existence of smooth functions
`lam, θ, τ` on `I` with `IsNotIdenticallyZeroOn I lam` lifting `v` and satisfying
`regularMateOrthoExpr = 0` and `regularMateSpeedExpr ≠ 0` on `I`. -/
theorem exists_isBertrandRegularCurveOn_iff_exists_angles {I : Set ℝ} {γ v : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hv : ContDiffOn ℝ ∞ v I) (hv1 : ∀ s ∈ I, ‖v s‖ = 1) :
    (∃ wBar, IsBertrandRegularCurveOn I γ v wBar) ↔
      ∃ lam θ τ : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        ContDiffOn ℝ ∞ θ I ∧ ContDiffOn ℝ ∞ τ I ∧
        (∀ s ∈ I, v s = planarRot (θ s) (regularTangent I γ s)) ∧
        (∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0) ∧
        ∀ s ∈ I, regularMateSpeedExpr I γ θ τ lam s ≠ 0 := by
  refine ⟨fun ⟨wBar, h⟩ ↦ ?_, fun h ↦ ⟨v, ?_⟩⟩
  · rcases h with ⟨γBar, lam, _, hγBar, _, hwBar, _, hwBar1, hlam, hnz, hrel, hvw⟩
    exact ((isBertrandRegularCurveOn_iff_exists_angles hγ hI hIn hunit hv hwBar hv1 hwBar1).mp
      ⟨γBar, lam, hγ, hγBar, hv, hwBar, hv1, hwBar1, hlam, hnz, hrel, hvw⟩).2
  · exact (isBertrandRegularCurveOn_iff_exists_angles hγ hI hIn hunit hv hv hv1 hv1).mpr
      ⟨fun _ _ ↦ rfl, h⟩

/-- **Signed curvature of a Bertrand regular mate**: when `γBar` is given on a nontrivial convex
interval `I` by `γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s)` along a unit-speed
regular curve `γ`, with `regularMateOrthoExpr I γ θ τ lam = 0` and
`regularMateSpeedExpr I γ θ τ lam ≠ 0` on `I`, the signed planar curvature of `γBar` at every
`s ∈ I` is `(derivWithin θ I s - derivWithin τ I s + planarSignedCurvatureOn I γ s) /
|regularMateSpeedExpr I γ θ τ lam s|`. -/
theorem planarCurvature_bertrandRegularMate {I : Set ℝ} {γ γBar : ℝ → ℝ²}
    {θ τ lam : ℝ → ℝ} (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hθ : ContDiffOn ℝ ∞ θ I) (hτ : ContDiffOn ℝ ∞ τ I) (hlam : ContDiffOn ℝ ∞ lam I)
    (hγBar : ∀ s ∈ I, γBar s = γ s + lam s • planarRot (θ s) (regularTangent I γ s))
    (hB : ∀ s ∈ I, regularMateOrthoExpr I γ θ τ lam s = 0)
    (hA : ∀ s ∈ I, regularMateSpeedExpr I γ θ τ lam s ≠ 0) {s : ℝ} (hs : s ∈ I) :
    planarSignedCurvatureOn I γBar s =
      (derivWithin θ I s - derivWithin τ I s + planarSignedCurvatureOn I γ s) /
        |regularMateSpeedExpr I γ θ τ lam s| := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  obtain ⟨hγBar_reg, hnorm, htan, _⟩ :=
    isRegularPlaneCurveOn_and_planarRot_of_regularMateSpeedExpr_ne_zero
      hγ hI hIn hunit hθ hlam hγBar hB hA
  set A := regularMateSpeedExpr I γ θ τ lam s
  have hAne : A ≠ 0 := hA s hs
  set ε := Real.sign A
  have hA_cont : ContinuousWithinAt (regularMateSpeedExpr I γ θ τ lam) I s :=
    (contDiffOn_regularMateSpeedExpr hγ hI hIn hθ hτ hlam).continuousOn s hs
  have hsign_ev : ∀ᶠ u in 𝓝[I] s, Real.sign (regularMateSpeedExpr I γ θ τ lam u) = ε := by
    rcases lt_or_gt_of_ne hAne with hneg | hpos
    · filter_upwards [hA_cont.eventually (gt_mem_nhds hneg)] with u hu
      rw [Real.sign_of_neg hu]; simp [ε, Real.sign_of_neg hneg]
    · filter_upwards [hA_cont.eventually (lt_mem_nhds hpos)] with u hu
      rw [Real.sign_of_pos hu]; simp [ε, Real.sign_of_pos hpos]
  let uVec : ℝ → ℝ² := fun u ↦ planarRot (θ u - τ u) (regularTangent I γ u)
  have htan_ev : regularTangent I γBar =ᶠ[𝓝[I] s] fun u ↦ ε • uVec u := by
    filter_upwards [self_mem_nhdsWithin, hsign_ev] with u huI husign; rw [htan u huI, husign]
  have hd_lhs : derivWithin (regularTangent I γBar) I s =
      (|A| * planarSignedCurvatureOn I γBar s * ε) • rot90 (uVec s) := by
    rw [hγBar_reg.derivWithin_regularTangent hI hIn hs, hnorm s hs, regularNormal_def, htan s hs,
      rot90_smul, smul_smul]
  have hd_sub : HasDerivWithinAt (fun u ↦ θ u - τ u) (derivWithin θ I s - derivWithin τ I s) I s :=
    (hθ.differentiableOn (by simp) s hs).hasDerivWithinAt.sub
      (hτ.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hd_uVec : HasDerivWithinAt uVec
      ((derivWithin θ I s - derivWithin τ I s + planarSignedCurvatureOn I γ s) •
        rot90 (uVec s)) I s := by
    have hd_fv := hγ.derivWithin_planarRot_regularTangent_of_unitSpeed hI hIn hs (hunit s hs)
      hd_sub.differentiableWithinAt
    rw [hd_sub.derivWithin (hIu s hs)] at hd_fv
    have hu_smooth := contDiffOn_planarRot (hθ.sub hτ) (hγ.contDiffOn_regularTangent hI hIn)
    exact hd_fv ▸ (hu_smooth.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hd_rhs : derivWithin (fun u ↦ ε • uVec u) I s =
      (ε * (derivWithin θ I s - derivWithin τ I s + planarSignedCurvatureOn I γ s)) •
        rot90 (uVec s) :=
    ((hd_uVec.const_smul ε).derivWithin (hIu s hs)).trans (smul_smul _ _ _)
  have hd_eq := (htan_ev.derivWithin_eq (htan s hs))
  rw [hd_lhs, hd_rhs] at hd_eq
  have hu1 : ‖uVec s‖ = 1 := by simp [uVec, (planarRot _).norm_map, hγ.norm_regularTangent hs]
  have hr2 : ⟪rot90 (uVec s), rot90 (uVec s)⟫_ℝ = 1 := by
    rw [inner_rot90_rot90, real_inner_self_eq_norm_sq, hu1, one_pow]
  have hip := congrArg (fun w ↦ ⟪w, rot90 (uVec s)⟫_ℝ) hd_eq
  rw [real_inner_smul_left, real_inner_smul_left, hr2, mul_one, mul_one] at hip
  have hε_ne : ε ≠ 0 := by rcases Real.sign_apply_eq_of_ne_zero A hAne with h1 | h1 <;> simp [ε, h1]
  have hcancel : |A| * planarSignedCurvatureOn I γBar s =
      derivWithin θ I s - derivWithin τ I s + planarSignedCurvatureOn I γ s :=
    mul_right_cancel₀ hε_ne (by linarith)
  exact eq_div_of_mul_eq (abs_ne_zero.mpr hAne) (by linarith)

/-! ### 4. Six classical special cases: lines, involutes, evolutes, parallels, evolutoids, and
involutoids -/

private lemma derivWithin_const_on {I : Set ℝ} (hIu : UniqueDiffOn ℝ I) (c : ℝ) {s : ℝ}
    (hs : s ∈ I) : derivWithin (fun _ ↦ c) I s = 0 :=
  (hasDerivWithinAt_const s I c).derivWithin (hIu s hs)

private lemma derivWithin_zero_on {I : Set ℝ} (hIu : UniqueDiffOn ℝ I) {s : ℝ} (hs : s ∈ I) :
    derivWithin (0 : ℝ → ℝ) I s = 0 := derivWithin_const_on hIu 0 hs

private lemma exists_eq_const_of_derivWithin_eq_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hf : DifferentiableOn ℝ f I)
    (hd : ∀ s ∈ I, derivWithin f I s = 0) : ∃ c : ℝ, ∀ s ∈ I, f s = c := by
  obtain ⟨s₀, hs₀⟩ := hIn.nonempty
  refine ⟨f s₀, fun s hs ↦ hI.is_const_of_fderivWithin_eq_zero hf (fun u hu ↦ ?_) hs hs₀⟩
  ext1; simp [fderivWithin_derivWithin, hd u hu]

/-- **Special case (1) ($(\mathbf{t}, \overline{\mathbf{t}})$-Bertrand mates / straight lines)**
with prescribed `lam`: for unit-speed `γ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularWithOn I γ 0 0 lam` holds iff `lam` is smooth with dense support on `I`,
`planarSignedCurvatureOn I γ` vanishes on `I`, and `0 < 1 + derivWithin lam I s` on `I`. -/
theorem isAngleBertrandRegularWithOn_zero_zero_iff {I : Set ℝ} {γ : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularWithOn I γ 0 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ s ∈ I, planarSignedCurvatureOn I γ s = 0) ∧
        ∀ s ∈ I, 0 < 1 + derivWithin lam I s := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  rw [isAngleBertrandRegularWithOn_iff hγ hI hIn hunit h0s h0s]
  refine ⟨fun ⟨hlam, hnz, hB, hA⟩ ↦ ⟨hlam, hnz, ?_, fun s hs ↦ ?_⟩,
    fun ⟨hlam, hnz, hκ, hA⟩ ↦ ⟨hlam, hnz, fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
  · refine hnz.eq_zero_of_continuousOn_mul_eq_zero
      (hγ.contDiffOn_planarSignedCurvatureOn hI hIn).continuousOn fun s hs ↦ ?_
    have hb := hB s hs
    simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
      Real.sin_zero, zero_add, mul_zero, mul_one, zero_sub, neg_neg] at hb
    exact hb
  · simpa [regularMateSpeedExpr_def, derivWithin_zero_on hIu hs] using hA s hs
  · simp [regularMateOrthoExpr_def, derivWithin_zero_on hIu hs, hκ s hs]
  · simpa [regularMateSpeedExpr_def, derivWithin_zero_on hIu hs] using hA s hs

/-- Existence form of special case (1): a unit-speed regular plane curve `γ` on a nontrivial
convex interval `I` is a $(\mathbf{t}, \overline{\mathbf{t}})$-Bertrand regular curve if and only
if its planar curvature vanishes identically on `I`. -/
theorem isAngleBertrandRegularCurveOn_zero_zero_iff {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularCurveOn I γ 0 0 ↔ ∀ s ∈ I, planarSignedCurvatureOn I γ s = 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [isAngleBertrandRegularCurveOn_iff_exists_with]
  refine ⟨fun ⟨lam, h⟩ ↦
    ((isAngleBertrandRegularWithOn_zero_zero_iff hγ hI hIn hunit).mp h).2.2.1, fun hκ ↦ ?_⟩
  refine ⟨fun _ ↦ 1, (isAngleBertrandRegularWithOn_zero_zero_iff hγ hI hIn hunit).mpr
    ⟨contDiffOn_const, (isNotIdenticallyZeroOn_const hIn.nonempty 1).mpr one_ne_zero, hκ,
      fun s hs ↦ ?_⟩⟩
  rw [derivWithin_const_on hIu 1 hs]; norm_num

/-- If a unit-speed regular plane curve `γ` on a nontrivial convex interval `I` has zero planar
curvature everywhere on `I`, then `γ` lies on an affine line: for any base point `s₀ ∈ I`,
`γ s = γ s₀ + (s - s₀) • regularTangent I γ s₀` for all `s ∈ I`. -/
theorem eq_line_of_planarCurvature_eq_zero {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1)
    (hκ : ∀ s ∈ I, planarSignedCurvatureOn I γ s = 0) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∀ s ∈ I, γ s = γ s₀ + (s - s₀) • regularTangent I γ s₀ := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have ht_const : ∀ s ∈ I, regularTangent I γ s = regularTangent I γ s₀ := fun s hs ↦
    hI.is_const_of_fderivWithin_eq_zero
      ((hγ.contDiffOn_regularTangent hI hIn).differentiableOn (by simp))
      (fun r hr ↦ by
        ext1; simp [fderivWithin_derivWithin, hγ.derivWithin_regularTangent hI hIn hr, hκ r hr])
      hs hs₀
  set u := regularTangent I γ s₀
  have hdiff : DifferentiableOn ℝ (fun s ↦ γ s - (s - s₀) • u) I :=
    (hγ.contDiffOn.differentiableOn (by simp)).sub
      ((differentiableOn_id.sub (differentiableOn_const s₀)).smul (differentiableOn_const u))
  have hc : ∀ s ∈ I, γ s - (s - s₀) • u = γ s₀ - (s₀ - s₀) • u := fun s hs ↦
    hI.is_const_of_fderivWithin_eq_zero hdiff (fun r hr ↦ by
      have hd1 : HasDerivWithinAt γ (regularTangent I γ r) I r := by
        simpa [regularTangent_of_unitSpeed (hunit r hr)] using
          (hγ.contDiffOn.differentiableOn (by simp) r hr).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun x ↦ (x - s₀) • u) u I r := by
        simpa using ((hasDerivWithinAt_id r I).sub_const s₀).smul_const u
      have hd : derivWithin (fun x ↦ γ x - (x - s₀) • u) I r = 0 := by
        simpa [ht_const r hr] using (hd1.fun_sub hd2).derivWithin (hIu r hr)
      ext1; simp [fderivWithin_derivWithin, hd]) hs hs₀
  intro s hs; have h := hc s hs
  simp only [sub_self, zero_smul, sub_zero] at h; exact eq_add_of_sub_eq h

/-- In special case (1) ($\theta = 0, \tau = 0$), any pair of unit-speed `(0, 0)`-regular mates
`γ` and `γBar` on a nontrivial convex interval `I` lies on the same affine line
`{p₀ + r • u | r : ℝ}` with `‖u‖ = 1`. -/
theorem exists_line_of_areAngleRegularMatesWithOn_zero_zero {I : Set ℝ} {γ γBar : ℝ → ℝ²}
    {lam : ℝ → ℝ} (h : AreAngleRegularMatesWithOn I γ γBar 0 0 lam)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    ∃ p₀ u : ℝ², ‖u‖ = 1 ∧
      (∀ s ∈ I, γ s ∈ {p₀ + r • u | r : ℝ} ∧ γBar s ∈ {p₀ + r • u | r : ℝ}) := by
  have hγ := h.1
  have hwith : IsAngleBertrandRegularWithOn I γ 0 0 lam := ⟨γBar, h⟩
  have hκ := ((isAngleBertrandRegularWithOn_zero_zero_iff hγ hI hIn hunit).mp hwith).2.2.1
  obtain ⟨s₀, hs₀⟩ := hIn.nonempty
  have hline := eq_line_of_planarCurvature_eq_zero hγ hI hIn hunit hκ hs₀
  have ht_const : ∀ s ∈ I, regularTangent I γ s = regularTangent I γ s₀ := fun s hs ↦
    hI.is_const_of_fderivWithin_eq_zero
      ((hγ.contDiffOn_regularTangent hI hIn).differentiableOn (by simp))
      (fun r hr ↦ by
        ext1; simp [fderivWithin_derivWithin, hγ.derivWithin_regularTangent hI hIn hr, hκ r hr])
      hs hs₀
  refine ⟨γ s₀, regularTangent I γ s₀, hγ.norm_regularTangent hs₀, fun s hs ↦ ?_⟩
  refine ⟨⟨s - s₀, (hline s hs).symm⟩, ⟨s - s₀ + lam s, ?_⟩⟩
  rw [h.2.2.2.2.2.2.2.2.1 s hs, hline s hs]
  dsimp only [Pi.zero_apply]; rw [planarRot_zero_apply, ht_const s hs, add_smul, add_assoc]

/-- **Special case (2) ($(\mathbf{t}, \overline{\mathbf{n}})$-Bertrand mates / involutes)** with
prescribed `lam`: for unit-speed `γ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularWithOn I γ 0 (fun _ ↦ Real.pi / 2) lam` holds iff there exists `c : ℝ` with
`lam s = -s + c` on `I` and `0 < -lam s * planarSignedCurvatureOn I γ s` on `I`. -/
theorem isAngleBertrandRegularWithOn_zero_pi_div_two_iff {I : Set ℝ} {γ : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularWithOn I γ 0 (fun _ ↦ Real.pi / 2) lam ↔
      (∃ c : ℝ, ∀ s ∈ I, lam s = -s + c) ∧
        ∀ s ∈ I, 0 < -lam s * planarSignedCurvatureOn I γ s := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  rw [isAngleBertrandRegularWithOn_iff hγ hI hIn hunit h0s contDiffOn_const]
  refine ⟨fun ⟨hlam, _, hB, hA⟩ ↦ ⟨?_, fun s hs ↦ ?_⟩, fun ⟨⟨c, hc⟩, hpos⟩ ↦ ?_⟩
  · have hdiff : DifferentiableOn ℝ (fun s ↦ lam s + s) I :=
      (hlam.differentiableOn (by simp)).add differentiableOn_id
    obtain ⟨c, hc⟩ := exists_eq_const_of_derivWithin_eq_zero hI hIn hdiff fun s hs ↦ by
      have hb := hB s hs
      simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
        Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, sub_zero] at hb
      change derivWithin (lam + id) I s = 0
      rw [((hlam.differentiableOn (by simp) s hs).hasDerivWithinAt.add
        (hasDerivWithinAt_id s I)).derivWithin (hIu s hs)]; linarith
    exact ⟨c, fun s hs ↦ by linarith [hc s hs]⟩
  · have ha := hA s hs
    simp only [regularMateSpeedExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
      Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_add, mul_zero, mul_one,
      zero_sub] at ha
    linarith
  · have hlam_smooth : ContDiffOn ℝ ∞ lam I := (contDiffOn_id.neg.add contDiffOn_const).congr hc
    have hlam_nz : IsNotIdenticallyZeroOn I lam :=
      IsNotIdenticallyZeroOn.of_forall_ne_zero fun s hs h0 ↦ by
        have hp := hpos s hs; rw [h0] at hp; norm_num at hp
    have hd_lam : ∀ s ∈ I, derivWithin lam I s = -1 := fun s hs ↦
      ((((hasDerivWithinAt_id s I).neg.add_const c).congr hc (hc s hs)).congr_deriv
        (by ring)).derivWithin (hIu s hs)
    refine ⟨hlam_smooth, hlam_nz, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · simp [regularMateOrthoExpr_def, derivWithin_zero_on hIu hs, hd_lam s hs]
    · simp only [regularMateSpeedExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
        Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_add, mul_zero, mul_one,
        zero_sub]
      linarith [hpos s hs]

/-- Existence form of special case (2): a unit-speed regular plane curve `γ` on a nontrivial
convex interval `I` is a $(\mathbf{t}, \overline{\mathbf{n}})$-Bertrand regular curve if and only
if there exists `c : ℝ` such that `0 < (s - c) * planarSignedCurvatureOn I γ s` for all
`s ∈ I`. -/
theorem isAngleBertrandRegularCurveOn_zero_pi_div_two_iff {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularCurveOn I γ 0 (fun _ ↦ Real.pi / 2) ↔
      ∃ c : ℝ, ∀ s ∈ I, 0 < (s - c) * planarSignedCurvatureOn I γ s := by
  rw [isAngleBertrandRegularCurveOn_iff_exists_with]
  refine ⟨fun ⟨lam, h⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨⟨c, hlam⟩, hpos⟩ :=
      (isAngleBertrandRegularWithOn_zero_pi_div_two_iff hγ hI hIn hunit).mp h
    exact ⟨c, fun s hs ↦ by have hp := hpos s hs; rw [hlam s hs] at hp; linarith⟩
  · exact ⟨fun s ↦ -s + c, (isAngleBertrandRegularWithOn_zero_pi_div_two_iff hγ hI hIn hunit).mpr
      ⟨⟨c, fun _ _ ↦ rfl⟩, fun s hs ↦ by linarith [hc s hs]⟩⟩

/-- **Special case (3) ($(\mathbf{n}, \overline{\mathbf{t}})$-Bertrand mates / evolutes)** with
prescribed `lam`: for unit-speed `γ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularWithOn I γ (fun _ ↦ Real.pi / 2) 0 lam` holds iff `lam` is smooth with
dense support on `I`, `1 - planarSignedCurvatureOn I γ s * lam s = 0`, and
`derivWithin (planarSignedCurvatureOn I γ) I s < 0` on `I`. -/
theorem isAngleBertrandRegularWithOn_pi_div_two_zero_iff {I : Set ℝ} {γ : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularWithOn I γ (fun _ ↦ Real.pi / 2) 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ s ∈ I, 1 - planarSignedCurvatureOn I γ s * lam s = 0) ∧
        ∀ s ∈ I, derivWithin (planarSignedCurvatureOn I γ) I s < 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  rw [isAngleBertrandRegularWithOn_iff hγ hI hIn hunit contDiffOn_const h0s]
  have hprod_deriv : ∀ (hlam : ContDiffOn ℝ ∞ lam I)
      (hrel : ∀ s ∈ I, 1 - planarSignedCurvatureOn I γ s * lam s = 0) {s : ℝ}, s ∈ I →
      derivWithin (planarSignedCurvatureOn I γ) I s =
        -(planarSignedCurvatureOn I γ s) ^ 2 * derivWithin lam I s := by
    intro hlam hrel s hs
    have hκ_d :=
      (hγ.contDiffOn_planarSignedCurvatureOn hI hIn).differentiableOn (by simp) s hs
    have hd_mul := hκ_d.hasDerivWithinAt.mul (hlam.differentiableOn (by simp) s hs).hasDerivWithinAt
    have hd_const : HasDerivWithinAt (fun u ↦ planarSignedCurvatureOn I γ u * lam u) 0 I s :=
      (hasDerivWithinAt_const s I (1 : ℝ)).congr
        (fun u hu ↦ by linarith [hrel u hu]) (by linarith [hrel s hs])
    have h0 := (hd_mul.derivWithin (hIu s hs)).symm.trans (hd_const.derivWithin (hIu s hs))
    have h1 : planarSignedCurvatureOn I γ s * lam s = 1 := by linarith [hrel s hs]
    linear_combination
      planarSignedCurvatureOn I γ s * h0 - derivWithin (planarSignedCurvatureOn I γ) I s * h1
  refine ⟨fun ⟨hlam, hnz, hB, hA⟩ ↦ ?_, fun ⟨hlam, hnz, hrel, hκ'⟩ ↦ ?_⟩
  · have hrel : ∀ s ∈ I, 1 - planarSignedCurvatureOn I γ s * lam s = 0 := fun s hs ↦ by
      have hb := hB s hs
      simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_const_on hIu (Real.pi / 2) hs,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_add, mul_zero,
        mul_one, zero_sub] at hb
      linarith
    refine ⟨hlam, hnz, hrel, fun s hs ↦ ?_⟩
    have ha : 0 < derivWithin lam I s := by
      simpa [regularMateSpeedExpr_def, derivWithin_const_on hIu (Real.pi / 2) hs] using hA s hs
    have hκ_ne : planarSignedCurvatureOn I γ s ≠ 0 := fun h0 ↦ by
      have hr := hrel s hs; rw [h0] at hr; norm_num at hr
    rw [hprod_deriv hlam hrel hs]; nlinarith [sq_pos_of_ne_zero hκ_ne]
  · refine ⟨hlam, hnz, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_const_on hIu (Real.pi / 2) hs,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_add, mul_zero,
        mul_one, zero_sub]
      linarith [hrel s hs]
    · simp only [regularMateSpeedExpr_def, Pi.zero_apply, derivWithin_const_on hIu (Real.pi / 2) hs,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_add, mul_zero,
        mul_one, add_zero]
      have hκ_ne : planarSignedCurvatureOn I γ s ≠ 0 := fun h0 ↦ by
        have hr := hrel s hs; rw [h0] at hr; norm_num at hr
      have hd := hκ' s hs
      rw [hprod_deriv hlam hrel hs] at hd
      by_contra hle; nlinarith [not_lt.mp hle, sq_pos_of_ne_zero hκ_ne]

/-- Existence form of special case (3): a unit-speed regular plane curve `γ` on a nontrivial
convex interval `I` is an $(\mathbf{n}, \overline{\mathbf{t}})$-Bertrand regular curve if and only
if `planarSignedCurvatureOn I γ s ≠ 0` and `derivWithin (planarSignedCurvatureOn I γ) I s < 0`
for all `s ∈ I`. -/
theorem isAngleBertrandRegularCurveOn_pi_div_two_zero_iff {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularCurveOn I γ (fun _ ↦ Real.pi / 2) 0 ↔
      (∀ s ∈ I, planarSignedCurvatureOn I γ s ≠ 0) ∧
        ∀ s ∈ I, derivWithin (planarSignedCurvatureOn I γ) I s < 0 := by
  rw [isAngleBertrandRegularCurveOn_iff_exists_with]
  refine ⟨fun ⟨lam, h⟩ ↦ ?_, fun ⟨hκ_ne, hκ'⟩ ↦ ?_⟩
  · obtain ⟨_, _, hrel, hκ'⟩ :=
      (isAngleBertrandRegularWithOn_pi_div_two_zero_iff hγ hI hIn hunit).mp h
    exact ⟨fun s hs h0 ↦ by have hr := hrel s hs; rw [h0] at hr; norm_num at hr, hκ'⟩
  · exact ⟨fun s ↦ (planarSignedCurvatureOn I γ s)⁻¹,
      (isAngleBertrandRegularWithOn_pi_div_two_zero_iff hγ hI hIn hunit).mpr
        ⟨(hγ.contDiffOn_planarSignedCurvatureOn hI hIn).inv hκ_ne,
          IsNotIdenticallyZeroOn.of_forall_ne_zero fun s hs ↦ inv_ne_zero (hκ_ne s hs),
          fun s hs ↦ by rw [mul_inv_cancel₀ (hκ_ne s hs), sub_self], hκ'⟩⟩

/-- **Special case (4) ($(\mathbf{n}, \overline{\mathbf{n}})$-Bertrand mates / parallel curves)**
with prescribed `lam`: for unit-speed `γ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularWithOn I γ (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) lam` holds iff
there exists `c ≠ 0` with `lam s = c` and `0 < 1 - c * planarSignedCurvatureOn I γ s` on `I`. -/
theorem isAngleBertrandRegularWithOn_pi_div_two_pi_div_two_iff {I : Set ℝ} {γ : ℝ → ℝ²}
    {lam : ℝ → ℝ} (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularWithOn I γ (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) lam ↔
      ∃ c : ℝ, c ≠ 0 ∧ (∀ s ∈ I, lam s = c) ∧
        ∀ s ∈ I, 0 < 1 - c * planarSignedCurvatureOn I γ s := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  rw [isAngleBertrandRegularWithOn_iff hγ hI hIn hunit contDiffOn_const contDiffOn_const]
  refine ⟨fun ⟨hlam, hnz, hB, hA⟩ ↦ ?_, fun ⟨c, hc_ne, hlam_eq, hpos⟩ ↦ ?_⟩
  · obtain ⟨c, hc_eq⟩ := exists_eq_const_of_derivWithin_eq_zero hI hIn
      (hlam.differentiableOn (by simp)) fun s hs ↦ by
        simpa [regularMateOrthoExpr_def, derivWithin_const_on hIu (Real.pi / 2) hs] using hB s hs
    have hc_ne : c ≠ 0 := (isNotIdenticallyZeroOn_const hIn.nonempty c).mp
      ((isNotIdenticallyZeroOn_congr hc_eq).mp hnz)
    refine ⟨c, hc_ne, hc_eq, fun s hs ↦ ?_⟩
    have ha := hA s hs
    simp only [regularMateSpeedExpr_def, derivWithin_const_on hIu (Real.pi / 2) hs,
      Real.cos_pi_div_two, Real.sin_pi_div_two, zero_add, mul_zero, mul_one] at ha
    rwa [hc_eq s hs] at ha
  · refine ⟨contDiffOn_const.congr hlam_eq,
      (isNotIdenticallyZeroOn_congr hlam_eq).mpr
        ((isNotIdenticallyZeroOn_const hIn.nonempty c).mpr hc_ne),
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hd_lam : derivWithin lam I s = 0 :=
        ((hasDerivWithinAt_const s I c).congr hlam_eq (hlam_eq s hs)).derivWithin (hIu s hs)
      simp [regularMateOrthoExpr_def, derivWithin_const_on hIu (Real.pi / 2) hs, hd_lam]
    · simp only [regularMateSpeedExpr_def, derivWithin_const_on hIu (Real.pi / 2) hs,
        Real.cos_pi_div_two, Real.sin_pi_div_two, zero_add, mul_zero, mul_one]
      rw [hlam_eq s hs]; exact hpos s hs

/-- Existence form of special case (4): a unit-speed regular plane curve `γ` on a nontrivial
convex interval `I` is an $(\mathbf{n}, \overline{\mathbf{n}})$-Bertrand regular curve if and only
if there exists `c : ℝ` with `c ≠ 0` and `0 < 1 - c * planarSignedCurvatureOn I γ s` for all
`s ∈ I`. -/
theorem isAngleBertrandRegularCurveOn_pi_div_two_pi_div_two_iff {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularCurveOn I γ (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ s ∈ I, 0 < 1 - c * planarSignedCurvatureOn I γ s := by
  rw [isAngleBertrandRegularCurveOn_iff_exists_with]
  refine ⟨fun ⟨lam, h⟩ ↦ ?_, fun ⟨c, hc_ne, hpos⟩ ↦ ?_⟩
  · obtain ⟨c, hc_ne, _, hpos⟩ :=
      (isAngleBertrandRegularWithOn_pi_div_two_pi_div_two_iff hγ hI hIn hunit).mp h
    exact ⟨c, hc_ne, hpos⟩
  · exact ⟨fun _ ↦ c,
      (isAngleBertrandRegularWithOn_pi_div_two_pi_div_two_iff hγ hI hIn hunit).mpr
        ⟨c, hc_ne, fun _ _ ↦ rfl, hpos⟩⟩

/-- **Special case (5) (evolutoids, $\theta = \theta_0$ constant, $\tau = 0$)** with prescribed
`lam`: for unit-speed `γ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularWithOn I γ (fun _ ↦ θ₀) 0 lam` holds iff `lam` is smooth with dense support
on `I`, `Real.sin θ₀ - lam s * planarSignedCurvatureOn I γ s = 0`, and
`0 < Real.cos θ₀ + derivWithin lam I s` on `I`. -/
theorem isAngleBertrandRegularWithOn_const_zero_iff {I : Set ℝ} {γ : ℝ → ℝ²} {lam : ℝ → ℝ}
    (θ₀ : ℝ) (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularWithOn I γ (fun _ ↦ θ₀) 0 lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ s ∈ I, Real.sin θ₀ - lam s * planarSignedCurvatureOn I γ s = 0) ∧
        ∀ s ∈ I, 0 < Real.cos θ₀ + derivWithin lam I s := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  rw [isAngleBertrandRegularWithOn_iff hγ hI hIn hunit contDiffOn_const h0s]
  refine ⟨fun ⟨hlam, hnz, hB, hA⟩ ↦ ⟨hlam, hnz, fun s hs ↦ ?_, fun s hs ↦ ?_⟩,
    fun ⟨hlam, hnz, hB, hA⟩ ↦ ⟨hlam, hnz, fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
  · have hb := hB s hs
    simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_const_on hIu θ₀ hs,
      Real.cos_zero, Real.sin_zero, zero_add, mul_zero, mul_one, zero_sub, neg_eq_zero] at hb
    exact hb
  · simpa [regularMateSpeedExpr_def, derivWithin_const_on hIu θ₀ hs] using hA s hs
  · simp [regularMateOrthoExpr_def, derivWithin_const_on hIu θ₀ hs, hB s hs]
  · simpa [regularMateSpeedExpr_def, derivWithin_const_on hIu θ₀ hs] using hA s hs

/-- **Special case (6) (involutoids, $\theta = 0$, $\tau = \tau_0$ constant)** with prescribed
`lam`: for unit-speed `γ` on a nontrivial convex interval `I`,
`IsAngleBertrandRegularWithOn I γ 0 (fun _ ↦ τ₀) lam` holds iff `lam` is smooth with dense support
on `I`, `(1 + lam') * sin τ₀ + lam * κ * cos τ₀ = 0`, and
`0 < (1 + lam') * cos τ₀ - lam * κ * sin τ₀` on `I`. -/
theorem isAngleBertrandRegularWithOn_zero_const_iff {I : Set ℝ} {γ : ℝ → ℝ²} {lam : ℝ → ℝ}
    (τ₀ : ℝ) (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hunit : ∀ s ∈ I, ‖derivWithin γ I s‖ = 1) :
    IsAngleBertrandRegularWithOn I γ 0 (fun _ ↦ τ₀) lam ↔
      ContDiffOn ℝ ∞ lam I ∧ IsNotIdenticallyZeroOn I lam ∧
        (∀ s ∈ I, (1 + derivWithin lam I s) * Real.sin τ₀ +
          lam s * planarSignedCurvatureOn I γ s * Real.cos τ₀ = 0) ∧
        ∀ s ∈ I, 0 < (1 + derivWithin lam I s) * Real.cos τ₀ -
          lam s * planarSignedCurvatureOn I γ s * Real.sin τ₀ := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) I := contDiffOn_const
  rw [isAngleBertrandRegularWithOn_iff hγ hI hIn hunit h0s contDiffOn_const]
  refine ⟨fun ⟨hlam, hnz, hB, hA⟩ ↦ ⟨hlam, hnz, fun s hs ↦ ?_, fun s hs ↦ ?_⟩,
    fun ⟨hlam, hnz, hB, hA⟩ ↦ ⟨hlam, hnz, fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
  · have hb := hB s hs
    simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
      Real.sin_zero, zero_add, zero_sub] at hb
    linarith
  · have ha := hA s hs
    simp only [regularMateSpeedExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
      Real.sin_zero, zero_add, zero_sub] at ha
    linarith
  · simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
      Real.sin_zero, zero_add, zero_sub]
    linarith [hB s hs]
  · simp only [regularMateSpeedExpr_def, Pi.zero_apply, derivWithin_zero_on hIu hs, Real.cos_zero,
      Real.sin_zero, zero_add, zero_sub]
    linarith [hA s hs]

/-! ### 5. Sharpness counterexamples and positive intended-domain witnesses -/

private lemma hasDerivAt_toLp_two {f₀ f₁ : ℝ → ℝ} {d₀ d₁ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u]) (WithLp.toLp 2 ![d₀, d₁]) s := by
  have h := (h₀.smul_const (WithLp.toLp 2 ![1, 0] : ℝ²)).add
    (h₁.smul_const (WithLp.toLp 2 ![0, 1] : ℝ²))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_ <;>
    · ext i; fin_cases i <;> simp

private noncomputable def spiralBySign (ε s : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(1 / Real.sqrt 2) * s * Real.cos (Real.log s),
    ε * (1 / Real.sqrt 2) * s * Real.sin (Real.log s)]

private noncomputable def spiralVelBySign (ε s : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(1 / Real.sqrt 2) * (Real.cos (Real.log s) - Real.sin (Real.log s)),
    ε * (1 / Real.sqrt 2) * (Real.sin (Real.log s) + Real.cos (Real.log s))]

private lemma convex_Ioo_one_two : Convex ℝ (Ioo (1 : ℝ) 2) := convex_Ioo 1 2
private lemma nontrivial_Ioo_one_two : (Ioo (1 : ℝ) 2).Nontrivial :=
  ⟨6 / 5, ⟨by norm_num, by norm_num⟩, 8 / 5, ⟨by norm_num, by norm_num⟩, by norm_num⟩

private lemma spiralBySign_properties {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsRegularPlaneCurveOn (Ioo 1 2) (spiralBySign ε) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, ‖derivWithin (spiralBySign ε) (Ioo 1 2) s‖ = 1) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, planarSignedCurvatureOn (Ioo 1 2) (spiralBySign ε) s = ε * s⁻¹) ∧
      ∀ s ∈ Ioo (1 : ℝ) 2,
        derivWithin (planarSignedCurvatureOn (Ioo 1 2) (spiralBySign ε)) (Ioo 1 2) s =
          -ε * (s ^ 2)⁻¹ := by
  have hIu := uniqueDiffOn_of_convex_nontrivial convex_Ioo_one_two nontrivial_Ioo_one_two
  have h0_ne : ∀ s ∈ Ioo (1 : ℝ) 2, s ≠ 0 := fun s hs ↦ by linarith [hs.1]
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioo 1 2) := Real.contDiffOn_log.mono fun s hs ↦ h0_ne s hs
  have hsmooth : ContDiffOn ℝ ∞ (spiralBySign ε) (Ioo 1 2) := by
    rw [contDiffOn_euclidean]; intro i; fin_cases i
    · exact (contDiffOn_const.mul contDiffOn_id).mul (Real.contDiff_cos.comp_contDiffOn hlog)
    · exact (contDiffOn_const.mul contDiffOn_id).mul (Real.contDiff_sin.comp_contDiffOn hlog)
  have hd_within : ∀ s ∈ Ioo (1 : ℝ) 2,
      derivWithin (spiralBySign ε) (Ioo 1 2) s = spiralVelBySign ε s := fun s hs ↦ by
    have hs_ne : s ≠ 0 := h0_ne s hs
    have hd_c : HasDerivAt (fun u ↦ Real.cos (Real.log u)) (-Real.sin (Real.log s) * s⁻¹) s :=
      (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs_ne)
    have hd_s : HasDerivAt (fun u ↦ Real.sin (Real.log u)) (Real.cos (Real.log s) * s⁻¹) s :=
      (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs_ne)
    have hd0 : HasDerivAt (fun u ↦ (1 / Real.sqrt 2) * u * Real.cos (Real.log u))
        ((1 / Real.sqrt 2) * (Real.cos (Real.log s) - Real.sin (Real.log s))) s :=
      (((hasDerivAt_id s).const_mul (1 / Real.sqrt 2)).mul hd_c).congr_deriv
        (by rw [id_eq]; field_simp [hs_ne]; ring)
    have hd1 : HasDerivAt (fun u ↦ ε * (1 / Real.sqrt 2) * u * Real.sin (Real.log u))
        (ε * (1 / Real.sqrt 2) * (Real.sin (Real.log s) + Real.cos (Real.log s))) s :=
      (((hasDerivAt_id s).const_mul (ε * (1 / Real.sqrt 2))).mul hd_s).congr_deriv
        (by rw [id_eq]; field_simp [hs_ne])
    rw [derivWithin_of_isOpen isOpen_Ioo hs]; exact (hasDerivAt_toLp_two hd0 hd1).deriv
  have hnorm : ∀ s ∈ Ioo (1 : ℝ) 2, ‖spiralVelBySign ε s‖ = 1 := fun s _ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hinv2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hcs := Real.cos_sq_add_sin_sq (Real.log s)
    simp only [spiralVelBySign, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, WithLp.ofLp_toLp]
    linear_combination (1 / 2) * ((Real.sin (Real.log s) + Real.cos (Real.log s)) ^ 2 * hε +
      2 * hcs) + ((Real.cos (Real.log s) - Real.sin (Real.log s)) ^ 2 +
        ε ^ 2 * (Real.sin (Real.log s) + Real.cos (Real.log s)) ^ 2) * hinv2
  have hnorm_dw : ∀ s ∈ Ioo (1 : ℝ) 2, ‖derivWithin (spiralBySign ε) (Ioo 1 2) s‖ = 1 :=
    fun s hs ↦ by rw [hd_within s hs, hnorm s hs]
  have hcurv : ∀ s ∈ Ioo (1 : ℝ) 2,
      planarSignedCurvatureOn (Ioo 1 2) (spiralBySign ε) s = ε * s⁻¹ := fun s hs ↦ by
    have hs_ne : s ≠ 0 := h0_ne s hs
    have hd_c : HasDerivAt (fun u ↦ Real.cos (Real.log u)) (-Real.sin (Real.log s) * s⁻¹) s :=
      (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs_ne)
    have hd_s : HasDerivAt (fun u ↦ Real.sin (Real.log u)) (Real.cos (Real.log s) * s⁻¹) s :=
      (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs_ne)
    have hdd : HasDerivAt (spiralVelBySign ε) ((ε * s⁻¹) • rot90 (spiralVelBySign ε s)) s := by
      refine (hasDerivAt_toLp_two ((hd_c.sub hd_s).const_mul (1 / Real.sqrt 2))
        ((hd_s.add hd_c).const_mul (ε * (1 / Real.sqrt 2)))).congr_deriv ?_
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply,
          rot90_apply_zero, spiralVelBySign, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_eq_mul]
        linear_combination (s⁻¹ * (1 / Real.sqrt 2) *
          (Real.sin (Real.log s) + Real.cos (Real.log s))) * hε
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          PiLp.smul_apply, rot90_apply_one, spiralVelBySign, Matrix.cons_val_zero, smul_eq_mul]
        ring
    rw [planarSignedCurvatureOn_of_unitSpeed (hnorm_dw s hs), hd_within s hs]
    have hdd_eq := ((hdd.hasDerivWithinAt).congr hd_within (hd_within s hs)).derivWithin (hIu s hs)
    rw [hdd_eq, planarCross_smul_right, planarCross_self_rot90, hnorm s hs]; ring
  have hd_curv : ∀ s ∈ Ioo (1 : ℝ) 2,
      derivWithin (planarSignedCurvatureOn (Ioo 1 2) (spiralBySign ε)) (Ioo 1 2) s =
        -ε * (s ^ 2)⁻¹ := fun s hs ↦
    (((((hasDerivAt_inv (h0_ne s hs)).const_mul ε).hasDerivWithinAt).congr
      hcurv (hcurv s hs)).congr_deriv (by ring)).derivWithin (hIu s hs)
  exact ⟨(isRegularPlaneCurveOn_iff _ _).mpr
    ⟨hsmooth, fun s hs ↦ norm_ne_zero_iff.mp (by rw [hnorm_dw s hs]; exact one_ne_zero)⟩,
    hnorm_dw, hcurv, hd_curv⟩

/-- Negatively oriented unit-speed logarithmic spiral
$s \mapsto \frac{1}{\sqrt{2}}(s\cos(\log s), -s\sin(\log s))$ on $(1, 2)$, whose signed curvature
is $\kappa(s) = -s^{-1}$ with strictly positive derivative $\kappa'(s) = s^{-2} > 0$. -/
noncomputable def logSpiral (s : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(1 / Real.sqrt 2) * s * Real.cos (Real.log s),
    -(1 / Real.sqrt 2) * s * Real.sin (Real.log s)]

theorem logSpiral_def (s : ℝ) :
    logSpiral s = WithLp.toLp 2 ![(1 / Real.sqrt 2) * s * Real.cos (Real.log s),
      -(1 / Real.sqrt 2) * s * Real.sin (Real.log s)] := rfl

@[simp, grind =] theorem logSpiral_apply_zero (s : ℝ) :
    logSpiral s 0 = (1 / Real.sqrt 2) * s * Real.cos (Real.log s) := rfl

@[simp, grind =] theorem logSpiral_apply_one (s : ℝ) :
    logSpiral s 1 = -(1 / Real.sqrt 2) * s * Real.sin (Real.log s) := rfl

/-- **Logarithmic spiral counterexample for fixed-angle sign positivity**: on $I = (1, 2)$,
`logSpiral` is a unit-speed regular plane curve with $\kappa(s) = -s^{-1}$ and
$\kappa'(s) = s^{-2} \neq 0$; setting $\lambda(s) = -s$, $\theta = \pi / 2$, and $\tau = 0$
satisfies $1 - \kappa(s)\lambda(s) = 0$, `regularMateOrthoExpr = 0`, and
`regularMateSpeedExpr = -1 ≠ 0` everywhere on $(1, 2)$, yet `logSpiral` is **not** an
$(\mathbf{n}, \overline{\mathbf{t}})$-Bertrand regular curve on $(1, 2)$. -/
theorem logSpiralCounterexample :
    IsRegularPlaneCurveOn (Ioo 1 2) logSpiral ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, ‖derivWithin logSpiral (Ioo 1 2) s‖ = 1) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, planarSignedCurvatureOn (Ioo 1 2) logSpiral s = -s⁻¹) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2,
        derivWithin (planarSignedCurvatureOn (Ioo 1 2) logSpiral) (Ioo 1 2) s = (s ^ 2)⁻¹ ∧
          derivWithin (planarSignedCurvatureOn (Ioo 1 2) logSpiral) (Ioo 1 2) s ≠ 0) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, 1 - planarSignedCurvatureOn (Ioo 1 2) logSpiral s * (-s) = 0) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2,
        regularMateOrthoExpr (Ioo 1 2) logSpiral (fun _ ↦ Real.pi / 2) 0 (fun u ↦ -u) s = 0) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2,
        regularMateSpeedExpr (Ioo 1 2) logSpiral (fun _ ↦ Real.pi / 2) 0 (fun u ↦ -u) s = -1) ∧
      ¬ IsAngleBertrandRegularCurveOn (Ioo 1 2) logSpiral (fun _ ↦ Real.pi / 2) 0 := by
  have hIu := uniqueDiffOn_of_convex_nontrivial convex_Ioo_one_two nontrivial_Ioo_one_two
  have heq : logSpiral = spiralBySign (-1) := by
    ext s i; fin_cases i <;> simp [logSpiral_def, spiralBySign]
  obtain ⟨hreg, hunit, hcurv, hd_curv⟩ := spiralBySign_properties (ε := -1) (by norm_num)
  rw [← heq] at hreg hunit hcurv hd_curv
  have hcurv' : ∀ s ∈ Ioo (1 : ℝ) 2, planarSignedCurvatureOn (Ioo 1 2) logSpiral s = -s⁻¹ :=
    fun s hs ↦ by simpa using hcurv s hs
  have hd_curv' : ∀ s ∈ Ioo (1 : ℝ) 2,
      derivWithin (planarSignedCurvatureOn (Ioo 1 2) logSpiral) (Ioo 1 2) s = (s ^ 2)⁻¹ :=
    fun s hs ↦ by simpa using hd_curv s hs
  have hd_neg_id : ∀ s ∈ Ioo (1 : ℝ) 2, derivWithin (fun u : ℝ ↦ -u) (Ioo 1 2) s = -1 :=
    fun s hs ↦ ((hasDerivAt_id s).neg.hasDerivWithinAt).derivWithin (hIu s hs)
  refine ⟨hreg, hunit, hcurv', fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_,
    fun hbert ↦ ?_⟩
  · have hs_pos : 0 < s := by linarith [hs.1]
    exact ⟨hd_curv' s hs, by rw [hd_curv' s hs]; exact inv_ne_zero (pow_ne_zero 2 hs_pos.ne')⟩
  · have hs_ne : s ≠ 0 := by linarith [hs.1]
    rw [hcurv' s hs]; field_simp [hs_ne]; ring
  · have hs_ne : s ≠ 0 := by linarith [hs.1]
    simp only [regularMateOrthoExpr_def, Pi.zero_apply, derivWithin_const_on hIu (Real.pi / 2) hs,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, hcurv' s hs]
    field_simp [hs_ne]; ring
  · simp [regularMateSpeedExpr_def, derivWithin_const_on hIu (Real.pi / 2) hs, hd_neg_id s hs]
  · obtain ⟨_, hκ_neg⟩ := (isAngleBertrandRegularCurveOn_pi_div_two_zero_iff
      hreg convex_Ioo_one_two nontrivial_Ioo_one_two hunit).mp hbert
    have h32 : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hlt := hκ_neg (3 / 2) h32; rw [hd_curv' (3 / 2) h32] at hlt; norm_num at hlt

/-- Positively oriented unit-speed logarithmic spiral
$s \mapsto \frac{1}{\sqrt{2}}(s\cos(\log s), s\sin(\log s))$ on $(1, 2)$, whose signed curvature
is $\kappa(s) = s^{-1}$ with strictly negative derivative $\kappa'(s) = -s^{-2} < 0$. -/
noncomputable def posLogSpiral (s : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(1 / Real.sqrt 2) * s * Real.cos (Real.log s),
    (1 / Real.sqrt 2) * s * Real.sin (Real.log s)]

theorem posLogSpiral_def (s : ℝ) :
    posLogSpiral s = WithLp.toLp 2 ![(1 / Real.sqrt 2) * s * Real.cos (Real.log s),
      (1 / Real.sqrt 2) * s * Real.sin (Real.log s)] := rfl

@[simp, grind =] theorem posLogSpiral_apply_zero (s : ℝ) :
    posLogSpiral s 0 = (1 / Real.sqrt 2) * s * Real.cos (Real.log s) := rfl

@[simp, grind =] theorem posLogSpiral_apply_one (s : ℝ) :
    posLogSpiral s 1 = (1 / Real.sqrt 2) * s * Real.sin (Real.log s) := rfl

/-- **Positive intended-domain evolute witness**: on $I = (1, 2)$, `posLogSpiral` is a unit-speed
regular plane curve with $\kappa(s) = s^{-1}$ and $\kappa'(s) = -s^{-2} < 0$, and IS an
$(\mathbf{n}, \overline{\mathbf{t}})$-Bertrand regular curve with distance function
$\lambda(s) = s$. -/
theorem isAngleBertrandRegularCurveOn_posLogSpiral :
    IsRegularPlaneCurveOn (Ioo 1 2) posLogSpiral ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, ‖derivWithin posLogSpiral (Ioo 1 2) s‖ = 1) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2, planarSignedCurvatureOn (Ioo 1 2) posLogSpiral s = s⁻¹) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2,
        derivWithin (planarSignedCurvatureOn (Ioo 1 2) posLogSpiral) (Ioo 1 2) s = -(s ^ 2)⁻¹) ∧
      IsAngleBertrandRegularWithOn (Ioo 1 2) posLogSpiral (fun _ ↦ Real.pi / 2) 0 id ∧
      IsAngleBertrandRegularCurveOn (Ioo 1 2) posLogSpiral (fun _ ↦ Real.pi / 2) 0 := by
  have heq : posLogSpiral = spiralBySign 1 := by
    ext s i; fin_cases i <;> simp [posLogSpiral_def, spiralBySign]
  obtain ⟨hreg, hunit, hcurv, hd_curv⟩ := spiralBySign_properties (ε := 1) (by norm_num)
  rw [← heq] at hreg hunit hcurv hd_curv
  have hcurv' : ∀ s ∈ Ioo (1 : ℝ) 2, planarSignedCurvatureOn (Ioo 1 2) posLogSpiral s = s⁻¹ :=
    fun s hs ↦ by simpa using hcurv s hs
  have hd_curv' : ∀ s ∈ Ioo (1 : ℝ) 2,
      derivWithin (planarSignedCurvatureOn (Ioo 1 2) posLogSpiral) (Ioo 1 2) s = -(s ^ 2)⁻¹ :=
    fun s hs ↦ by simpa using hd_curv s hs
  have hwith : IsAngleBertrandRegularWithOn (Ioo 1 2) posLogSpiral
      (fun _ ↦ Real.pi / 2) 0 id := by
    refine (isAngleBertrandRegularWithOn_pi_div_two_zero_iff
      hreg convex_Ioo_one_two nontrivial_Ioo_one_two hunit).mpr
      ⟨contDiffOn_id, IsNotIdenticallyZeroOn.of_forall_ne_zero fun s hs ↦
          by change s ≠ 0; linarith [hs.1], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [hcurv' s hs, id_eq, inv_mul_cancel₀ (by linarith [hs.1]), sub_self]
    · rw [hd_curv' s hs]; exact neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos (by linarith [hs.1])))
  exact ⟨hreg, hunit, hcurv', hd_curv', hwith,
    (isAngleBertrandRegularCurveOn_iff_exists_with _ _ _ _).mpr ⟨id, hwith⟩⟩

/-- **Unit-circle involute cusp obstruction on `Set.univ`**: although `unitCircle` is unit-speed
regular on `univ` with nowhere-vanishing curvature `planarSignedCurvatureOn univ unitCircle s = 1`,
it is **not** a $(\mathbf{t}, \overline{\mathbf{n}})$-Bertrand regular curve on `univ` because
every involute distance $\lambda(s) = -s + c$ vanishes at $s = c \in \mathbb{R}$. -/
theorem unitCircle_not_involute_bertrand_on_univ :
    (∀ s : ℝ, planarSignedCurvatureOn univ unitCircle s = 1) ∧
      ¬ IsAngleBertrandRegularCurveOn univ unitCircle 0 (fun _ ↦ Real.pi / 2) := by
  obtain ⟨hreg, hunit, hcurv⟩ := isRegularPlaneCurveOn_unitCircle
  refine ⟨hcurv, fun hbert ↦ ?_⟩
  obtain ⟨c, hc⟩ := (isAngleBertrandRegularCurveOn_zero_pi_div_two_iff
    hreg convex_univ nontrivial_univ fun s _ ↦ hunit s).mp hbert
  have hcc := hc c (mem_univ c); simp at hcc

/-- Restricting `unitCircle` to the cusp-free open interval `Ioo 0 1` yields a valid
$(\mathbf{t}, \overline{\mathbf{n}})$-Bertrand regular curve with $\lambda(s) = -s$. -/
theorem isAngleBertrandRegularCurveOn_unitCircle_Ioo :
    IsAngleBertrandRegularWithOn (Ioo 0 1) unitCircle 0 (fun _ ↦ Real.pi / 2) (fun s ↦ -s) ∧
      IsAngleBertrandRegularCurveOn (Ioo 0 1) unitCircle 0 (fun _ ↦ Real.pi / 2) := by
  obtain ⟨hreg_u, hunit_u, hcurv_u⟩ := isRegularPlaneCurveOn_unitCircle
  have hnt : (Ioo (0 : ℝ) 1).Nontrivial :=
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, 3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hunit : ∀ s ∈ Ioo (0 : ℝ) 1, ‖derivWithin unitCircle (Ioo 0 1) s‖ = 1 := fun s hs ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioo hs, ← derivWithin_univ]; exact hunit_u s
  have hreg : IsRegularPlaneCurveOn (Ioo 0 1) unitCircle := (isRegularPlaneCurveOn_iff _ _).mpr
    ⟨hreg_u.contDiffOn.mono (subset_univ _),
      fun s hs ↦ norm_ne_zero_iff.mp (by rw [hunit s hs]; exact one_ne_zero)⟩
  have hwith : IsAngleBertrandRegularWithOn (Ioo 0 1) unitCircle 0
      (fun _ ↦ Real.pi / 2) (fun s ↦ -s) :=
    (isAngleBertrandRegularWithOn_zero_pi_div_two_iff hreg (convex_Ioo 0 1) hnt hunit).mpr
      ⟨⟨0, fun s _ ↦ by ring⟩, fun s hs ↦ by
        rw [planarSignedCurvatureOn_of_isOpen isOpen_Ioo unitCircle hs,
          ← planarSignedCurvatureOn_univ, hcurv_u s]; linarith [hs.1]⟩
  exact ⟨hwith, (isAngleBertrandRegularCurveOn_iff_exists_with _ _ _ _).mpr ⟨fun s ↦ -s, hwith⟩⟩

/-- **Corollary 3.4(1) speed-positivity counterexample**: on `univ`, the unit-speed line
`γ(s) = (s, 0)` has `κ = 0`, and `λ(s) = -2s` satisfies `1 + λ'(s) = -1 ≠ 0`, yet
`¬ IsAngleBertrandRegularWithOn univ γ 0 0 (fun s ↦ -2 * s)`. -/
theorem zero_zero_neg_speed_counterexample :
    let γ : ℝ → ℝ² := fun s ↦ WithLp.toLp 2 ![s, 0]
    IsRegularPlaneCurveOn univ γ ∧ (∀ s : ℝ, ‖derivWithin γ univ s‖ = 1) ∧
      (∀ s : ℝ, planarSignedCurvatureOn univ γ s = 0) ∧
      (∀ s : ℝ, 1 + derivWithin (fun u ↦ -2 * u) univ s = -1) ∧
      ¬ IsAngleBertrandRegularWithOn univ γ 0 0 (fun s ↦ -2 * s) := by
  intro γ
  have hsm : ContDiff ℝ ∞ γ := by
    rw [contDiff_euclidean]; intro i; fin_cases i; exacts [contDiff_id, contDiff_const]
  have hd : ∀ s : ℝ, derivWithin γ univ s = WithLp.toLp 2 ![1, 0] := fun s ↦ by
    rw [derivWithin_univ]
    exact (hasDerivAt_toLp_two (hasDerivAt_id s) (hasDerivAt_const s (0 : ℝ))).deriv
  have hn1 : ‖(WithLp.toLp 2 ![1, 0] : ℝ²)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp
  have hunit : ∀ s : ℝ, ‖derivWithin γ univ s‖ = 1 := fun s ↦ by rw [hd s, hn1]
  have hreg : IsRegularPlaneCurveOn univ γ := (isRegularPlaneCurveOn_iff _ _).mpr
    ⟨hsm.contDiffOn, fun s _ ↦ norm_ne_zero_iff.mp (by rw [hunit s]; exact one_ne_zero)⟩
  have hκ : ∀ s : ℝ, planarSignedCurvatureOn univ γ s = 0 := fun s ↦ by
    rw [planarSignedCurvatureOn_of_unitSpeed (hunit s),
      show derivWithin (derivWithin γ univ) univ s = 0 from by
        rw [show derivWithin γ univ = fun _ ↦ WithLp.toLp 2 ![1, 0] from funext hd,
          derivWithin_univ, deriv_const'], planarCross_zero_right]
  have hderiv : ∀ s : ℝ, derivWithin (fun u : ℝ ↦ -2 * u) univ s = -2 := fun s ↦ by
    rw [derivWithin_univ]; exact (((hasDerivAt_id s).const_mul (-2)).congr_deriv (by ring)).deriv
  refine ⟨hreg, hunit, hκ, fun s ↦ by rw [hderiv s]; ring, fun hw ↦ ?_⟩
  have hpos := ((isAngleBertrandRegularWithOn_zero_zero_iff hreg convex_univ nontrivial_univ
    fun s _ ↦ hunit s).mp hw).2.2.2 0 (mem_univ 0)
  rw [hderiv 0] at hpos; norm_num at hpos

/-- **Corollary 3.4(4) speed-positivity counterexample**: on `univ`, `unitCircle` has `κ = 1`,
and constant `λ = 2 ≠ 0` satisfies `1 - 2 * κ(s) = -1 ≠ 0`, yet
`¬ IsAngleBertrandRegularWithOn univ unitCircle (fun _ ↦ π / 2) (fun _ ↦ π / 2) (fun _ ↦ 2)`. -/
theorem pi_div_two_pi_div_two_neg_speed_counterexample :
    IsRegularPlaneCurveOn univ unitCircle ∧
      (∀ s : ℝ, planarSignedCurvatureOn univ unitCircle s = 1) ∧
      (∀ s : ℝ, 1 - 2 * planarSignedCurvatureOn univ unitCircle s = -1) ∧
      ¬ IsAngleBertrandRegularWithOn univ unitCircle (fun _ ↦ Real.pi / 2)
        (fun _ ↦ Real.pi / 2) (fun _ ↦ 2) := by
  obtain ⟨hreg, hunit, hcurv⟩ := isRegularPlaneCurveOn_unitCircle
  refine ⟨hreg, hcurv, fun s ↦ by rw [hcurv s]; norm_num, fun hw ↦ ?_⟩
  obtain ⟨c, _, hc, hpos⟩ := (isAngleBertrandRegularWithOn_pi_div_two_pi_div_two_iff
    hreg convex_univ nontrivial_univ fun s _ ↦ hunit s).mp hw
  have h0 := hpos 0 (mem_univ 0); rw [← hc 0 (mem_univ 0), hcurv 0] at h0; norm_num at h0

/-- **Direction-mismatch counterexample for Bertrand regular curves**: on `univ`, `unitCircle`
with `v = regularNormal univ unitCircle`, `wBar = -v`, `lam = -2`, and `θ = τ = π / 2` satisfies
all unlinked differential conditions of Theorem 3.2, yet
`¬ IsBertrandRegularCurveOn univ unitCircle v (-v)`. -/
theorem bertrandRegular_direction_mismatch_counterexample :
    IsRegularPlaneCurveOn univ unitCircle ∧
      (∀ s ∈ (univ : Set ℝ), ‖derivWithin unitCircle univ s‖ = 1) ∧
      ContDiffOn ℝ ∞ (regularNormal univ unitCircle) univ ∧
      ContDiffOn ℝ ∞ (-regularNormal univ unitCircle) univ ∧
      (∀ s ∈ (univ : Set ℝ), ‖regularNormal univ unitCircle s‖ = 1) ∧
      (∀ s ∈ (univ : Set ℝ), ‖(-regularNormal univ unitCircle) s‖ = 1) ∧
      ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (-2 : ℝ)) univ ∧
      IsNotIdenticallyZeroOn univ (fun _ : ℝ ↦ (-2 : ℝ)) ∧
      (∀ s ∈ (univ : Set ℝ), regularNormal univ unitCircle s =
        planarRot (Real.pi / 2) (regularTangent univ unitCircle s)) ∧
      (∀ s ∈ (univ : Set ℝ), regularMateOrthoExpr univ unitCircle
        (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) (fun _ ↦ -2) s = 0) ∧
      (∀ s ∈ (univ : Set ℝ), regularMateSpeedExpr univ unitCircle
        (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2) (fun _ ↦ -2) s ≠ 0) ∧
      ¬ IsBertrandRegularCurveOn univ unitCircle (regularNormal univ unitCircle)
          (-regularNormal univ unitCircle) := by
  obtain ⟨hreg, hunit, hcurv⟩ := isRegularPlaneCurveOn_unitCircle
  have hn_s := hreg.contDiffOn_regularNormal convex_univ nontrivial_univ
  refine ⟨hreg, fun s _ ↦ hunit s, hn_s, hn_s.neg, fun s hs ↦ hreg.norm_regularNormal hs,
    fun s hs ↦ by rw [Pi.neg_apply, norm_neg]; exact hreg.norm_regularNormal hs,
    contDiffOn_const, (isNotIdenticallyZeroOn_const univ_nonempty (-2)).mpr (by norm_num),
    fun s _ ↦ by rw [regularNormal_def, planarRot_pi_div_two_apply], fun s _ ↦ ?_, fun s _ ↦ ?_,
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, hvw⟩ ↦ ?_⟩
  · simp [regularMateOrthoExpr_def, hcurv s, derivWithin_univ]
  · simp [regularMateSpeedExpr_def, hcurv s, derivWithin_univ]; norm_num
  · have h1 := hreg.norm_regularNormal (mem_univ (0 : ℝ))
    have h2 : (2 : ℝ) • regularNormal univ unitCircle 0 = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hvw 0 (mem_univ 0))
    have hn := congrArg (‖·‖) h2
    rw [norm_smul, Real.norm_ofNat, h1, mul_one, norm_zero] at hn; norm_num at hn

end Papers.arxiv_2604_07905
