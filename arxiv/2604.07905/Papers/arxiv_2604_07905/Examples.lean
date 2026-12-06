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
public import Papers.arxiv_2604_07905.BertrandLegendre

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Examples of Bertrand Legendre Curves: Circles and the Astroid

Formalizes the two worked benchmark examples of Bertrand Legendre curves and their associated
curves (evolutes, involutes, $\theta$-evolutoids, $\tau$-involutoids, $N[\theta]$ curves, and
$T[\tau]$ curves) on the half-open interval $[0, 2\pi)$ in `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms:

1. **Circle of positive radius $r > 0$ on $[0, 2\pi)$**: defines `circleCurve r` paired with
   `unitCircle`, verifies regularity, the Legendre property, coframe $(-\sin t, \cos t)$, and
   curvature $(\ell(t), \beta(t)) = (1, r)$, and derives the evolute $(0, 0)$, the involute
   family, the $\theta$-evolutoid, all three $\tau$-involutoid regimes ($\cos\tau = 0$,
   $\sin\tau = 0$, and $\cos\tau\sin\tau \neq 0$), and the general and specialized ODE solutions
   and closed-form coordinate formulas for $N[\theta]$ and $T[\tau]$, together with their evolute
   and involute identifications.
2. **Astroid on $[0, 2\pi)$**: defines the cuspidal frontal `(astroidCurve, astroidNormal)` with
   $\gamma(t) = (\cos^3 t, \sin^3 t)$ and $\nu(t) = (\sin t, \cos t)$, verifies non-regularity on
   $[0, 2\pi)$, $(2, 3)$-cusp ($3/2$-cusp) singularities at every vertex $t = k\pi/2$ ($k \in
   \mathbb{Z}$), the Legendre property, coframe $(-\cos t, \sin t)$, and curvature
   $(\ell(t), \beta(t)) = (-1, 3\cos t\sin t)$, and derives the evolute, the involute family, the
   $\theta$-evolutoid, both $\tau$-involutoid regimes ($\cos\tau = 0$ and $\cos\tau \neq 0$), and
   the general and specialized ODE solutions and closed-form coordinate formulas for $N[\theta]$
   and $T[\tau]$, including the repaired $e^{-(\tan\tau) t}$ formula for $T[\tau]$ when
   $\cos\tau \neq 0$ and a concrete counterexample refuting the printed $e^{-\tan\tau}$ exponent.

## Main declarations

* `Papers.arxiv_2604_07905.circleCurve`, `isLegendreCurveOn_circleCurve`, `circle_evolute`,
  `circle_involute`, `circle_evolutoid`, `circle_evolutoid_isAngleBertrandLegendreWithOn`,
  `circle_involutoid_of_cos_eq_zero`, `circle_involutoid_of_sin_eq_zero`,
  `circle_involutoid_of_cos_mul_sin_ne_zero`, `circle_nCurve_general`, `circle_nCurve_zero`,
  `circle_nCurve_pi_div_two`, `circle_nCurve_of_sin_mul_cos_ne_zero`, `circle_tCurve_general`,
  `circle_tCurve_zero`, `circle_tCurve_neg_pi_div_two`, `circle_nCurve_tCurve_evolute_involute`,
  `circle_tCurve_of_sin_mul_cos_ne_zero`.
* `Papers.arxiv_2604_07905.astroidCurve`, `astroidNormal`, `isLegendreCurveOn_astroidCurve`,
  `isThreeTwoCusp_astroidCurve`, `astroid_evolute`, `astroid_involute`, `astroid_evolutoid`,
  `astroid_involutoid_of_cos_eq_zero`, `astroid_involutoid_of_cos_ne_zero`,
  `astroid_nCurve_general`, `astroid_nCurve_zero`, `astroid_nCurve_pi_div_two`,
  `astroid_nCurve_of_sin_ne_zero`, `astroid_tCurve_general`, `astroid_tCurve_zero`,
  `astroid_tCurve_neg_pi_div_two`, `astroid_nCurve_tCurve_evolute_involute`,
  `astroid_tCurve_of_cos_ne_zero`, `astroid_tCurve_printed_exponent_counterexample`.

## Source correspondence

* `arXiv:2604.07905v1` (`Nakatsuyama-Takahashi-arXiv.tex`,
  Section 4, lines 968–1148):
  - Example 4.16 (circle of radius $r > 0$ on $[0, 2\pi)$, lines 970–1055):
    `circleCurve`, `isLegendreCurveOn_circleCurve`, `circle_evolute`, `circle_involute`,
    `circle_evolutoid`, `circle_evolutoid_isAngleBertrandLegendreWithOn`,
    `circle_involutoid_of_cos_eq_zero`, `circle_involutoid_of_sin_eq_zero`,
    `circle_involutoid_of_cos_mul_sin_ne_zero`, `circle_nCurve_general`, `circle_nCurve_zero`,
    `circle_nCurve_pi_div_two`, `circle_nCurve_of_sin_mul_cos_ne_zero`, `circle_tCurve_general`,
    `circle_tCurve_zero`, `circle_tCurve_neg_pi_div_two`, `circle_nCurve_tCurve_evolute_involute`,
    `circle_tCurve_of_sin_mul_cos_ne_zero`.
  - Example 4.17 (astroid on $[0, 2\pi)$, lines 1059–1147):
    `astroidCurve`, `astroidNormal`, `isLegendreCurveOn_astroidCurve`,
    `isThreeTwoCusp_astroidCurve`, `astroid_evolute`, `astroid_involute`, `astroid_evolutoid`,
    `astroid_involutoid_of_cos_eq_zero`, `astroid_involutoid_of_cos_ne_zero`,
    `astroid_nCurve_general`, `astroid_nCurve_zero`, `astroid_nCurve_pi_div_two`,
    `astroid_nCurve_of_sin_ne_zero`, `astroid_tCurve_general`, `astroid_tCurve_zero`,
    `astroid_tCurve_neg_pi_div_two`, `astroid_nCurve_tCurve_evolute_involute`,
    `astroid_tCurve_of_cos_ne_zero`, `astroid_tCurve_printed_exponent_counterexample`.

## Formalization Notes

1. **Omitted parameter $t$ in the exponential term of $T[\tau](\gamma, \nu)(t)$ in Example 4.17**:
   In line 1139 of `Nakatsuyama-Takahashi-arXiv.tex` (`arXiv:2604.07905v1`), for
   $\cos\tau \neq 0$, the parameter function is solved as
   $\lambda(t) = -\frac{3(\sin 2t\sin\tau - 2\cos 2t\cos\tau)}{2(\sin^2\tau + 4\cos^2\tau)} +
   c e^{-(\tan\tau) t}$. When substituting $\lambda(t)$ into
   $T[\tau](\gamma, \nu)(t) = (\cos^3 t - \lambda(t)\cos(t - \tau),
   \sin^3 t + \lambda(t)\sin(t - \tau))$ in lines 1143–1144, the factor $t$ in the exponent was
   omitted, printing $c e^{-\tan\tau}$ in both coordinates instead of $c e^{-(\tan\tau) t}$. At
   $c = 1$, $\tau = \pi / 4$ ($\cos(\pi / 4) \neq 0$), and $t = 0 \in [0, 2\pi)$, the true curve
   $T[\pi / 4](\gamma, \nu)(0)$ involves $e^0 = 1$ whereas the printed expression involves
   $e^{-1} \neq 1$; this discrepancy is refuted in
   `astroid_tCurve_printed_exponent_counterexample` and repaired in
   `astroid_tCurve_of_cos_ne_zero`.
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2604_07905

open EuclideanGeometry LegendreCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Private coordinate, calculus, linear ODE, and dense-support helpers on `[0, 2π)` -/

private lemma ext_coords {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

@[simp] private lemma toLp_two_zero (x y : ℝ) : (WithLp.toLp 2 ![x, y] : ℝ²) 0 = x := rfl
@[simp] private lemma toLp_two_one (x y : ℝ) : (WithLp.toLp 2 ![x, y] : ℝ²) 1 = y := rfl

private lemma convex_Ico_two_pi : Convex ℝ (Ico (0 : ℝ) (2 * Real.pi)) :=
  convex_Ico 0 (2 * Real.pi)

private lemma nontrivial_Ico_two_pi : (Ico (0 : ℝ) (2 * Real.pi)).Nontrivial :=
  ⟨0, ⟨le_rfl, by positivity⟩, Real.pi,
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, Real.pi_ne_zero.symm⟩

private lemma uniqueDiffOn_Ico_two_pi : UniqueDiffOn ℝ (Ico (0 : ℝ) (2 * Real.pi)) :=
  uniqueDiffOn_of_convex_nontrivial convex_Ico_two_pi nontrivial_Ico_two_pi

private lemma derivWithin_Ico_two_pi_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hf : HasDerivAt f f' t) :
    derivWithin f (Ico 0 (2 * Real.pi)) t = f' :=
  hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico_two_pi t ht)

/-- General solution of $\dot{\lambda}(t) - k\,\lambda(t) = \dot{\lambda}_p(t) - k\,\lambda_p(t)$
on $[0, 2\pi)$ given a globally smooth particular solution `lamP`. -/
private lemma linear_ode_Ico_two_pi_iff {lam lamP lamP' : ℝ → ℝ} (k : ℝ)
    (hP_smooth : ContDiff ℝ ∞ lamP) (hP_deriv : ∀ t : ℝ, HasDerivAt lamP (lamP' t) t) :
    (ContDiffOn ℝ ∞ lam (Ico 0 (2 * Real.pi)) ∧
      ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        derivWithin lam (Ico 0 (2 * Real.pi)) t - k * lam t = lamP' t - k * lamP t) ↔
      ∃ c : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = lamP t + c * Real.exp (k * t) := by
  set I : Set ℝ := Ico 0 (2 * Real.pi)
  refine ⟨fun ⟨hlam, hode⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let F : ℝ → ℝ := fun t ↦ (lam t - lamP t) * Real.exp (-k * t)
    have hF_deriv : ∀ t ∈ I, HasDerivWithinAt F 0 I t := fun t ht ↦ by
      have hd_sub : HasDerivWithinAt (fun s ↦ lam s - lamP s)
          (derivWithin lam I t - lamP' t) I t :=
        (hlam.differentiableOn (by simp) t ht).hasDerivWithinAt.sub
          (hP_deriv t).hasDerivWithinAt
      have hd_exp : HasDerivWithinAt (fun s ↦ Real.exp (-k * s)) (-k * Real.exp (-k * t)) I t :=
        (((hasDerivAt_id' t).const_mul (-k)).exp.congr_deriv (by ring)).hasDerivWithinAt
      refine (hd_sub.mul hd_exp).congr_deriv ?_
      linear_combination Real.exp (-k * t) * hode t ht
    have ht0 : (0 : ℝ) ∈ I := ⟨le_rfl, by positivity⟩
    refine ⟨F 0, fun t ht ↦ ?_⟩
    have hconst : F t = F 0 :=
      convex_Ico_two_pi.is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hF_deriv u hu).differentiableWithinAt)
        (fun u hu ↦ by
          ext1; rw [fderivWithin_derivWithin,
            (hF_deriv u hu).derivWithin (uniqueDiffOn_Ico_two_pi u hu)]; simp)
        ht ht0
    have hexp : Real.exp (-k * t) * Real.exp (k * t) = 1 := by rw [← Real.exp_add]; simp
    calc
      lam t = (lam t - lamP t) * (Real.exp (-k * t) * Real.exp (k * t)) + lamP t := by
        rw [hexp]; ring
      _ = F 0 * Real.exp (k * t) + lamP t := by rw [← mul_assoc, ← hconst]
      _ = lamP t + F 0 * Real.exp (k * t) := add_comm _ _
  · let g : ℝ → ℝ := fun t ↦ lamP t + c * Real.exp (k * t)
    have hg_smooth : ContDiff ℝ ∞ g :=
      hP_smooth.add (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (lamP' t + c * (k * Real.exp (k * t))) t := fun t ↦
      (hP_deriv t).add ((((hasDerivAt_id' t).const_mul k).exp.congr_deriv (by ring)).const_mul c)
    refine ⟨hg_smooth.contDiffOn.congr hc, fun t ht ↦ ?_⟩
    rw [derivWithin_congr hc (hc t ht), derivWithin_Ico_two_pi_of_hasDerivAt ht (hg_deriv t),
      hc t ht]
    ring

private lemma isNotIdenticallyZeroOn_Ico_of_not_eventuallyZero {f : ℝ → ℝ}
    (h : ∀ m : ℝ, f =ᶠ[𝓝 m] (fun _ ↦ (0 : ℝ)) → False) :
    IsNotIdenticallyZeroOn (Ico 0 (2 * Real.pi)) f := by
  rw [isNotIdenticallyZeroOn_iff]; intro t ht; rw [mem_closure_iff]; intro U hU htU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t htU
  let b : ℝ := min (2 * Real.pi) (t + ε)
  have htb : t < b := lt_min ht.2 (by linarith)
  let m : ℝ := (t + b) / 2
  have hm_ioo : m ∈ Ioo t b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  by_contra hnot
  refine h m (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm_ioo) fun s hs ↦ ?_)
  by_contra hfs
  refine hnot ⟨s, ?_, ⟨by linarith [ht.1, hs.1], lt_of_lt_of_le hs.2 (min_le_left _ _)⟩, hfs⟩
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
  linarith [hs.2, min_le_right (2 * Real.pi) (t + ε)]

private lemma deriv_eq_zero_of_eventuallyZero {f : ℝ → ℝ} {f' m : ℝ} (hd : HasDerivAt f f' m)
    (heq : f =ᶠ[𝓝 m] (fun _ ↦ (0 : ℝ))) : f' = 0 :=
  hd.unique ((hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq heq)

private lemma isNotIdenticallyZeroOn_Ico_linear {r : ℝ} (hr : 0 < r) (c : ℝ) :
    IsNotIdenticallyZeroOn (Ico 0 (2 * Real.pi)) (fun t ↦ -r * t + c) :=
  isNotIdenticallyZeroOn_Ico_of_not_eventuallyZero fun m heq ↦ hr.ne' <| neg_eq_zero.mp <|
    deriv_eq_zero_of_eventuallyZero
      ((((hasDerivAt_id' m).const_mul (-r)).add_const c).congr_deriv (by ring)) heq

private lemma isNotIdenticallyZeroOn_Ico_const_add_exp {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0)
    (c : ℝ) :
    IsNotIdenticallyZeroOn (Ico 0 (2 * Real.pi)) (fun t ↦ a + c * Real.exp (k * t)) :=
  isNotIdenticallyZeroOn_Ico_of_not_eventuallyZero fun m heq ↦ by
    have hk_id : HasDerivAt (fun s ↦ k * s) k m :=
      ((hasDerivAt_id' m).const_mul k).congr_deriv (mul_one k)
    have hd : HasDerivAt (fun s ↦ a + c * Real.exp (k * s)) (c * (k * Real.exp (k * m))) m :=
      ((hasDerivAt_const m a).add
        ((hk_id.exp.congr_deriv (mul_comm _ _)).const_mul c)).congr_deriv (zero_add _)
    have hc0 : c = 0 := (mul_eq_zero.mp (deriv_eq_zero_of_eventuallyZero hd heq)).resolve_right
      (mul_ne_zero hk (Real.exp_pos _).ne')
    have hm0 : a + c * Real.exp (k * m) = 0 := heq.self_of_nhds
    rw [hc0, zero_mul, add_zero] at hm0; exact ha hm0

private lemma isNotIdenticallyZeroOn_Ico_three_cos_mul_sin :
    IsNotIdenticallyZeroOn (Ico 0 (2 * Real.pi)) (fun t ↦ 3 * Real.cos t * Real.sin t) :=
  isNotIdenticallyZeroOn_Ico_of_not_eventuallyZero fun m heq ↦ by
    have hs0 : Real.sin (2 * m) = 0 := by
      have hm0 : 3 * Real.cos m * Real.sin m = 0 := heq.self_of_nhds
      rw [Real.sin_two_mul]; linarith
    have hd : HasDerivAt (fun s ↦ 3 * Real.cos s * Real.sin s) (3 * Real.cos (2 * m)) m := by
      have h1 := ((Real.hasDerivAt_cos m).const_mul 3).mul (Real.hasDerivAt_sin m)
      refine h1.congr_deriv ?_; rw [Real.cos_two_mul']; ring
    have hc0 : Real.cos (2 * m) = 0 := by linarith [deriv_eq_zero_of_eventuallyZero hd heq]
    have hsq := Real.sin_sq_add_cos_sq (2 * m)
    rw [hs0, hc0] at hsq; norm_num at hsq

private lemma hasDerivAt_three_cos_two_mul_div_four (t : ℝ) :
    HasDerivAt (fun s ↦ 3 * Real.cos (2 * s) / 4) (-3 * Real.cos t * Real.sin t) t := by
  have hc : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))
  refine ((hc.const_mul 3).div_const 4).congr_deriv ?_
  rw [Real.sin_two_mul]; ring

private lemma isNotIdenticallyZeroOn_Ico_astroid_involute (c : ℝ) :
    IsNotIdenticallyZeroOn (Ico 0 (2 * Real.pi)) (fun t ↦ 3 * Real.cos (2 * t) / 4 + c) :=
  isNotIdenticallyZeroOn_Ico_of_not_eventuallyZero fun m heq ↦ by
    have hd_ev : (fun s ↦ -3 * Real.cos s * Real.sin s) =ᶠ[𝓝 m] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [heq.deriv] with s hs
      have hd := ((hasDerivAt_three_cos_two_mul_div_four s).add_const c).deriv
      have hz : deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := deriv_const s (0 : ℝ)
      linarith
    have hs0 : Real.sin (2 * m) = 0 := by
      have hm0 : -3 * Real.cos m * Real.sin m = 0 := hd_ev.self_of_nhds
      rw [Real.sin_two_mul]; linarith
    have hd2 : HasDerivAt (fun s ↦ -3 * Real.cos s * Real.sin s) (-3 * Real.cos (2 * m)) m := by
      have h1 := ((Real.hasDerivAt_cos m).const_mul (-3)).mul (Real.hasDerivAt_sin m)
      refine h1.congr_deriv ?_; rw [Real.cos_two_mul']; ring
    have hc0 : Real.cos (2 * m) = 0 := by linarith [deriv_eq_zero_of_eventuallyZero hd2 hd_ev]
    have hsq := Real.sin_sq_add_cos_sq (2 * m)
    rw [hs0, hc0] at hsq; norm_num at hsq

/-! ### 2. Circle of positive radius `r > 0` on `[0, 2π)` -/

/-- Counterclockwise parametrization $\gamma(t) = (r\cos t, r\sin t)$ of the circle of radius `r`
centered at the origin in `ℝ²`. -/
noncomputable def circleCurve (r : ℝ) (t : ℝ) : ℝ² :=
  WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]

theorem circleCurve_def (r : ℝ) (t : ℝ) :
    circleCurve r t = WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t] := by rfl

@[simp, grind =] theorem circleCurve_apply_zero (r : ℝ) (t : ℝ) :
    circleCurve r t 0 = r * Real.cos t := by rfl

@[simp, grind =] theorem circleCurve_apply_one (r : ℝ) (t : ℝ) :
    circleCurve r t 1 = r * Real.sin t := by rfl

/-- Identification of `circleCurve r t` with the radial scaling `r • unitCircle t`. -/
theorem circleCurve_eq_smul_unitCircle (r : ℝ) (t : ℝ) :
    circleCurve r t = r • unitCircle t :=
  ext_coords (by simp) (by simp)

private lemma contDiff_circleCurve (r : ℝ) : ContDiff ℝ ∞ (circleCurve r) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin

private lemma hasDerivAt_circleCurve (r : ℝ) (t : ℝ) :
    HasDerivAt (circleCurve r) (r • rot90 (unitCircle t)) t := by
  have h := (((Real.hasDerivAt_cos t).const_mul r).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (((Real.hasDerivAt_sin t).const_mul r).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · exact ext_coords (by simp) (by simp)
  · exact ext_coords (by simp) (by simp)

private lemma isLegendreCurveOn_circleCurve_any (r : ℝ) :
    IsLegendreCurveOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle ∧
      (∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        legendreL (Ico 0 (2 * Real.pi)) unitCircle t = 1) ∧
      ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        legendreBeta (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle t = r := by
  have h1_eq : circleCurve 1 = unitCircle :=
    funext fun s ↦ (circleCurve_eq_smul_unitCircle 1 s).trans (one_smul _ _)
  have hd_γ : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      derivWithin (circleCurve r) (Ico 0 (2 * Real.pi)) t = r • rot90 (unitCircle t) :=
    fun t ht ↦ derivWithin_Ico_two_pi_of_hasDerivAt ht (hasDerivAt_circleCurve r t)
  have hd_ν : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      derivWithin unitCircle (Ico 0 (2 * Real.pi)) t = rot90 (unitCircle t) := fun t ht ↦ by
    have h1 := hasDerivAt_circleCurve 1 t
    rw [h1_eq, one_smul] at h1
    exact derivWithin_Ico_two_pi_of_hasDerivAt ht h1
  refine ⟨(isLegendreCurveOn_iff _ _ _).mpr
    ⟨(contDiff_circleCurve r).contDiffOn, h1_eq ▸ (contDiff_circleCurve 1).contDiffOn,
      fun t _ ↦ norm_unitCircle t, fun t ht ↦ ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hd_γ t ht, real_inner_smul_left, inner_rot90_self, mul_zero]
  · rw [legendreL_def, hd_ν t ht, legendreMu_def, inner_rot90_rot90,
      real_inner_self_eq_norm_sq, norm_unitCircle, one_pow]
  · rw [legendreBeta_def, hd_γ t ht, legendreMu_def, real_inner_smul_left, inner_rot90_rot90,
      real_inner_self_eq_norm_sq, norm_unitCircle, one_pow, mul_one]

/-- For $r > 0$, `(circleCurve r, unitCircle)` on `[0, 2π)` is both a regular plane curve and a
Legendre curve with coframe $\mu(t) = (-\sin t, \cos t)$ and curvature $(\ell(t), \beta(t)) =
(1, r)$. -/
theorem isLegendreCurveOn_circleCurve {r : ℝ} (hr : 0 < r) :
    IsRegularPlaneCurveOn (Ico 0 (2 * Real.pi)) (circleCurve r) ∧
      IsLegendreCurveOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle ∧
      (∀ t : ℝ, legendreMu unitCircle t = WithLp.toLp 2 ![-Real.sin t, Real.cos t]) ∧
      (∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        legendreL (Ico 0 (2 * Real.pi)) unitCircle t = 1) ∧
      ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        legendreBeta (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle t = r := by
  obtain ⟨hleg, hL, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  refine ⟨(isRegularPlaneCurveOn_iff _ _).mpr ⟨(contDiff_circleCurve r).contDiffOn, fun t ht ↦ ?_⟩,
    hleg, fun _ ↦ ext_coords (by simp) (by simp), hL, hβ⟩
  exact mt (hleg.derivWithin_eq_zero_iff_legendreBeta_eq_zero ht).mp
    (by rw [hβ t ht]; exact hr.ne')

/-- **Evolute of the radius-$r$ circle on `[0, 2π)`**: taking $\theta = 0$, $\tau = \pi / 2$, and
$\lambda(t) = -r$ satisfies $\beta(t) + \lambda(t)\ell(t) = 0$ and yields the
`(0, π / 2)`-Legendre mate $((0, 0), (\sin t, -\cos t))$. -/
theorem circle_evolute {r : ℝ} (hr : 0 < r) :
    (∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle t +
        (-r) * legendreL (Ico 0 (2 * Real.pi)) unitCircle t = 0) ∧
      (∀ t : ℝ, bertrandMateCurve (circleCurve r) unitCircle 0 (fun _ ↦ -r) t =
        WithLp.toLp 2 ![0, 0]) ∧
      (∀ t : ℝ, bertrandMateNormal unitCircle 0 (fun _ ↦ Real.pi / 2) t =
        -legendreMu unitCircle t ∧
        -legendreMu unitCircle t = WithLp.toLp 2 ![Real.sin t, -Real.cos t]) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
        (fun _ ↦ WithLp.toLp 2 ![0, 0])
        (fun t ↦ WithLp.toLp 2 ![Real.sin t, -Real.cos t])
        0 (fun _ ↦ Real.pi / 2) (fun _ ↦ -r) := by
  obtain ⟨hleg, hL, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  have hode : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle t +
        (-r) * legendreL (Ico 0 (2 * Real.pi)) unitCircle t = 0 :=
    fun t ht ↦ by rw [hβ t ht, hL t ht]; ring
  have hγBar : ∀ t : ℝ, bertrandMateCurve (circleCurve r) unitCircle 0 (fun _ ↦ -r) t =
      WithLp.toLp 2 ![0, 0] := fun _ ↦ ext_coords (by simp) (by simp)
  have hνBar : ∀ t : ℝ, bertrandMateNormal unitCircle 0 (fun _ ↦ Real.pi / 2) t =
      -legendreMu unitCircle t ∧
      -legendreMu unitCircle t = WithLp.toLp 2 ![Real.sin t, -Real.cos t] := fun _ ↦
    ⟨ext_coords (by simp [legendreMu_def]) (by simp [legendreMu_def]),
      ext_coords (by simp) (by simp)⟩
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) (Ico 0 (2 * Real.pi)) := contDiffOn_const
  refine ⟨hode, hγBar, hνBar,
    (areAngleLegendreMatesWithOn_iff convex_Ico_two_pi nontrivial_Ico_two_pi hleg
      h0s contDiffOn_const).mpr ⟨contDiffOn_const,
      (isNotIdenticallyZeroOn_const nontrivial_Ico_two_pi.nonempty (-r)).mpr
        (neg_ne_zero.mpr hr.ne'),
      fun t _ ↦ (hγBar t).symm, fun t _ ↦ ((hνBar t).1.trans (hνBar t).2).symm, fun t ht ↦ ?_⟩⟩
  change bertrandLegendreExpr (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
    (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun _ ↦ -r) t = 0
  rw [bertrandLegendreExpr_zero_pi_div_two (circleCurve r) unitCircle (fun _ ↦ -r)
    (uniqueDiffOn_Ico_two_pi t ht), hode t ht, neg_zero]

/-- **Involute of the radius-$r$ circle on `[0, 2π)`**: taking $\theta = \pi / 2$, $\tau = 0$, and
$\lambda(t) = -r t + c$ satisfies $\beta(t) + \dot{\lambda}(t) = 0$ and yields the
`(π / 2, 0)`-Legendre mate with coordinates
$(r(\cos t + t\sin t) - c\sin t,\, r(\sin t - t\cos t) + c\cos t)$ and normal
$(-\sin t, \cos t)$. -/
theorem circle_involute {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle t +
        derivWithin (fun s ↦ -r * s + c) (Ico 0 (2 * Real.pi)) t = 0) ∧
      (∀ t : ℝ, bertrandMateCurve (circleCurve r) unitCircle (fun _ ↦ Real.pi / 2)
        (fun s ↦ -r * s + c) t =
        WithLp.toLp 2 ![r * (Real.cos t + t * Real.sin t) - c * Real.sin t,
          r * (Real.sin t - t * Real.cos t) + c * Real.cos t]) ∧
      (∀ t : ℝ, bertrandMateNormal unitCircle (fun _ ↦ Real.pi / 2) 0 t =
        legendreMu unitCircle t ∧
        legendreMu unitCircle t = WithLp.toLp 2 ![-Real.sin t, Real.cos t]) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
        (fun t ↦ WithLp.toLp 2 ![r * (Real.cos t + t * Real.sin t) - c * Real.sin t,
          r * (Real.sin t - t * Real.cos t) + c * Real.cos t])
        (fun t ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t])
        (fun _ ↦ Real.pi / 2) 0 (fun t ↦ -r * t + c) := by
  obtain ⟨hleg, _, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  have hode : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle t +
        derivWithin (fun s ↦ -r * s + c) (Ico 0 (2 * Real.pi)) t = 0 := fun t ht ↦ by
    have hd : HasDerivAt (fun s ↦ -r * s + c) (-r) t :=
      (((hasDerivAt_id' t).const_mul (-r)).add_const c).congr_deriv (by ring)
    rw [hβ t ht, derivWithin_Ico_two_pi_of_hasDerivAt ht hd]; ring
  have hγBar : ∀ t : ℝ, bertrandMateCurve (circleCurve r) unitCircle (fun _ ↦ Real.pi / 2)
      (fun s ↦ -r * s + c) t =
      WithLp.toLp 2 ![r * (Real.cos t + t * Real.sin t) - c * Real.sin t,
        r * (Real.sin t - t * Real.cos t) + c * Real.cos t] :=
    fun _ ↦ ext_coords (by simp; ring) (by simp; ring)
  have hνBar : ∀ t : ℝ, bertrandMateNormal unitCircle (fun _ ↦ Real.pi / 2) 0 t =
      legendreMu unitCircle t ∧
      legendreMu unitCircle t = WithLp.toLp 2 ![-Real.sin t, Real.cos t] := fun _ ↦
    ⟨ext_coords (by simp [legendreMu_def]) (by simp [legendreMu_def]),
      ext_coords (by simp) (by simp)⟩
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) (Ico 0 (2 * Real.pi)) := contDiffOn_const
  have hlam_s : ContDiffOn ℝ ∞ (fun s ↦ -r * s + c) (Ico 0 (2 * Real.pi)) :=
    (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  refine ⟨hode, hγBar, hνBar,
    (areAngleLegendreMatesWithOn_iff convex_Ico_two_pi nontrivial_Ico_two_pi hleg
      contDiffOn_const h0s).mpr ⟨hlam_s, isNotIdenticallyZeroOn_Ico_linear hr c,
      fun t _ ↦ (hγBar t).symm, fun t _ ↦ ((hνBar t).1.trans (hνBar t).2).symm, fun t ht ↦ ?_⟩⟩
  change bertrandLegendreExpr (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
    (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun s ↦ -r * s + c) t = 0
  rw [bertrandLegendreExpr_pi_div_two_zero (circleCurve r) unitCircle (fun s ↦ -r * s + c)
    (uniqueDiffOn_Ico_two_pi t ht), hode t ht]

/-- **$\theta$-evolutoid of the radius-$r$ circle on `[0, 2π)`**: the unique $\theta$-evolutoid
parameter is $\lambda(t) = -r\cos\theta$, with evolutoid curve
$r(\cos t - \cos\theta\cos(t + \theta),\, \sin t - \cos\theta\sin(t + \theta))$. -/
theorem circle_evolutoid (r θ : ℝ) :
    IsEvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle θ
      (fun _ ↦ -r * Real.cos θ) ∧
      (∀ lam : ℝ → ℝ, IsEvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle θ lam ↔
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = -r * Real.cos θ) ∧
      ∀ t : ℝ, evolutoidCurve (circleCurve r) unitCircle θ (fun _ ↦ -r * Real.cos θ) t =
        r • WithLp.toLp 2 ![Real.cos t - Real.cos θ * Real.cos (t + θ),
          Real.sin t - Real.cos θ * Real.sin (t + θ)] := by
  obtain ⟨_, hL, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  have hparam : IsEvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle θ
      (fun _ ↦ -r * Real.cos θ) :=
    ⟨contDiffOn_const, fun t ht ↦ by rw [hβ t ht, hL t ht]; ring⟩
  refine ⟨hparam, fun lam ↦ ⟨fun ⟨_, hode⟩ t ht ↦ ?_, fun heq ↦ ?_⟩, fun t ↦ ?_⟩
  · have h := hode t ht; rw [hβ t ht, hL t ht] at h; linarith
  · exact ⟨contDiffOn_const.congr heq, fun t ht ↦ by rw [hβ t ht, hL t ht, heq t ht]; ring⟩
  · exact ext_coords (by simp [Real.cos_add]; ring) (by simp [Real.sin_add]; ring)

/-- When $r > 0$ and $\cos\theta \neq 0$, $\lambda(t) = -r\cos\theta$ makes
`(circleCurve r, unitCircle)` a `(θ, π / 2)`-Bertrand Legendre curve on `[0, 2π)`. -/
theorem circle_evolutoid_isAngleBertrandLegendreWithOn {r θ : ℝ} (hr : 0 < r)
    (hθ : Real.cos θ ≠ 0) :
    IsAngleBertrandLegendreWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
      (fun _ ↦ θ) (fun _ ↦ Real.pi / 2) (fun _ ↦ -r * Real.cos θ) := by
  obtain ⟨hleg, _, _⟩ := isLegendreCurveOn_circleCurve_any r
  rw [isAngleBertrandLegendreWithOn_const_pi_div_two_iff_isEvolutoidParamOn θ
    convex_Ico_two_pi nontrivial_Ico_two_pi hleg]
  exact ⟨(circle_evolutoid r θ).1,
    (isNotIdenticallyZeroOn_const nontrivial_Ico_two_pi.nonempty (-r * Real.cos θ)).mpr
      (mul_ne_zero (neg_ne_zero.mpr hr.ne') hθ)⟩

/-- **$\tau$-involutoid of the radius-$r$ circle when $\cos\tau = 0$**: the unique parameter on
`[0, 2π)` is $\lambda(t) = 0$, recovering `(r cos t, r sin t)`. -/
theorem circle_involutoid_of_cos_eq_zero (r : ℝ) {τ : ℝ} (hτ : Real.cos τ = 0) :
    IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ (fun _ ↦ 0) ∧
      (∀ lam : ℝ → ℝ, IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ lam ↔
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = 0) ∧
      ∀ t : ℝ, involutoidCurve (circleCurve r) unitCircle (fun _ ↦ 0) t =
        WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t] := by
  obtain ⟨_, hL, _⟩ := isLegendreCurveOn_circleCurve_any r
  have hsin_ne : Real.sin τ ≠ 0 := fun hs ↦ by
    have hsq := Real.sin_sq_add_cos_sq τ; rw [hs, hτ] at hsq; norm_num at hsq
  have hparam : IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ
      (fun _ ↦ 0) := ⟨contDiffOn_const, fun _ _ ↦ by simp [hτ]⟩
  refine ⟨hparam, fun lam ↦ ⟨fun ⟨_, hode⟩ t ht ↦ ?_, fun heq ↦ ?_⟩,
    fun t ↦ by simp [circleCurve_def]⟩
  · have h := hode t ht
    rw [hτ, hL t ht, mul_zero, zero_sub, mul_one, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hsin_ne
  · exact ⟨contDiffOn_const.congr heq, fun t ht ↦ by simp [hτ, heq t ht]⟩

/-- **$\tau$-involutoid of the radius-$r$ circle when $\sin\tau = 0$**: the parameter functions on
`[0, 2π)` are $\lambda(t) = -r t + c$, yielding
$(r(\cos t + t\sin t) - c\sin t,\, r(\sin t - t\cos t) + c\cos t)$ and a Bertrand Legendre mate
whenever $r > 0$. -/
theorem circle_involutoid_of_sin_eq_zero (r c : ℝ) {τ : ℝ} (hτ : Real.sin τ = 0) :
    IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ
      (fun t ↦ -r * t + c) ∧
      (∀ lam : ℝ → ℝ, IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = -r * t + c₀) ∧
      (∀ t : ℝ, involutoidCurve (circleCurve r) unitCircle (fun s ↦ -r * s + c) t =
        WithLp.toLp 2 ![r * (Real.cos t + t * Real.sin t) - c * Real.sin t,
          r * (Real.sin t - t * Real.cos t) + c * Real.cos t]) ∧
      (0 < r → IsAngleBertrandLegendreWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
        (fun _ ↦ Real.pi / 2) (fun _ ↦ τ) (fun t ↦ -r * t + c)) := by
  obtain ⟨hleg, _, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  have hcos_ne : Real.cos τ ≠ 0 := fun hc ↦ by
    have hsq := Real.sin_sq_add_cos_sq τ; rw [hτ, hc] at hsq; norm_num at hsq
  have hiff : ∀ lam : ℝ → ℝ,
      IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = -r * t + c₀ := fun lam ↦ by
    have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) (lamP := fun t ↦ -r * t)
      (lamP' := fun _ ↦ -r) 0 (contDiff_const.mul contDiff_id)
      (fun t ↦ ((hasDerivAt_id' t).const_mul (-r)).congr_deriv (by ring))
    simp only [zero_mul, sub_zero, Real.exp_zero, mul_one] at hode_iff
    rw [isInvolutoidParamOn_iff, ← hode_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
    rw [hβ t ht, hτ, mul_zero, sub_zero, mul_eq_zero]
    exact ⟨fun h ↦ by linarith [h.resolve_right hcos_ne], fun h ↦ Or.inl (by linarith)⟩
  have hparam := (hiff _).mpr ⟨c, fun _ _ ↦ rfl⟩
  refine ⟨hparam, hiff, fun _ ↦ ext_coords (by simp; ring) (by simp; ring), fun hr ↦ ?_⟩
  rw [isAngleBertrandLegendreWithOn_pi_div_two_const_iff_isInvolutoidParamOn τ
    convex_Ico_two_pi nontrivial_Ico_two_pi hleg]
  exact ⟨hparam, isNotIdenticallyZeroOn_Ico_linear hr c⟩

/-- **$\tau$-involutoid of the radius-$r$ circle when $\cos\tau\sin\tau \neq 0$**: the parameter
functions on `[0, 2π)` are $\lambda(t) = r\cos\tau / \sin\tau + c e^{(\tan\tau) t}$, yielding the
explicit involutoid coordinates and a Bertrand Legendre mate whenever $r > 0$. -/
theorem circle_involutoid_of_cos_mul_sin_ne_zero (r c : ℝ) {τ : ℝ}
    (hτ : Real.cos τ * Real.sin τ ≠ 0) :
    IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ
      (fun t ↦ r * Real.cos τ / Real.sin τ + c * Real.exp (Real.tan τ * t)) ∧
      (∀ lam : ℝ → ℝ, IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
          lam t = r * Real.cos τ / Real.sin τ + c₀ * Real.exp (Real.tan τ * t)) ∧
      (∀ t : ℝ, involutoidCurve (circleCurve r) unitCircle
        (fun s ↦ r * Real.cos τ / Real.sin τ + c * Real.exp (Real.tan τ * s)) t =
        (1 / Real.sin τ) • WithLp.toLp 2
          ![r * Real.sin τ * Real.cos t - r * Real.cos τ * Real.sin t -
              c * Real.sin τ * Real.exp (Real.tan τ * t) * Real.sin t,
            r * Real.sin τ * Real.sin t + r * Real.cos τ * Real.cos t +
              c * Real.sin τ * Real.exp (Real.tan τ * t) * Real.cos t]) ∧
      (0 < r → IsAngleBertrandLegendreWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
        (fun _ ↦ Real.pi / 2) (fun _ ↦ τ)
        (fun t ↦ r * Real.cos τ / Real.sin τ + c * Real.exp (Real.tan τ * t))) := by
  obtain ⟨hleg, hL, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  have hcos : Real.cos τ ≠ 0 := left_ne_zero_of_mul hτ
  have hsin : Real.sin τ ≠ 0 := right_ne_zero_of_mul hτ
  have htan : Real.tan τ ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
  have hiff : ∀ lam : ℝ → ℝ,
      IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
          lam t = r * Real.cos τ / Real.sin τ + c₀ * Real.exp (Real.tan τ * t) := fun lam ↦ by
    have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam)
      (lamP := fun _ ↦ r * Real.cos τ / Real.sin τ) (lamP' := fun _ ↦ 0) (Real.tan τ)
      contDiff_const (fun t ↦ hasDerivAt_const t _)
    rw [isInvolutoidParamOn_iff, ← hode_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
    rw [hβ t ht, hL t ht, Real.tan_eq_sin_div_cos]
    constructor <;> intro h
    · apply mul_right_cancel₀ hcos; field_simp [hcos, hsin] at h ⊢; linarith
    · field_simp [hcos, hsin] at h ⊢; linarith
  have hparam := (hiff _).mpr ⟨c, fun _ _ ↦ rfl⟩
  refine ⟨hparam, hiff, fun _ ↦ ext_coords (by simp; field_simp [hsin]; ring)
    (by simp; field_simp [hsin]; ring), fun hr ↦ ?_⟩
  rw [isAngleBertrandLegendreWithOn_pi_div_two_const_iff_isInvolutoidParamOn τ
    convex_Ico_two_pi nontrivial_Ico_two_pi hleg]
  exact ⟨hparam, isNotIdenticallyZeroOn_Ico_const_add_exp
    (div_ne_zero (mul_ne_zero hr.ne' hcos) hsin) htan c⟩

/-- **General $N[\theta]$ formula and ODE for the radius-$r$ circle on `[0, 2π)`**:
$N[\theta](\gamma, \nu)(t) = (r\cos t + \lambda(t)\cos(\theta + t),\,
r\sin t + \lambda(t)\sin(\theta + t))$ with ODE
$r + \dot{\lambda}(t)\sin\theta + \lambda(t)\cos\theta = 0$. -/
theorem circle_nCurve_general (r θ : ℝ) (lam : ℝ → ℝ) :
    (∀ t : ℝ, nCurve (circleCurve r) unitCircle θ lam t =
      WithLp.toLp 2 ![r * Real.cos t + lam t * Real.cos (θ + t),
        r * Real.sin t + lam t * Real.sin (θ + t)]) ∧
      (IsNCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle θ lam ↔
        ContDiffOn ℝ ∞ lam (Ico 0 (2 * Real.pi)) ∧
          ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
            r + derivWithin lam (Ico 0 (2 * Real.pi)) t * Real.sin θ +
              lam t * Real.cos θ = 0) := by
  obtain ⟨_, hL, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  refine ⟨fun _ ↦ ext_coords (by simp [Real.cos_add]; ring) (by simp [Real.sin_add]; ring), ?_⟩
  rw [isNCurveParamOn_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ by rw [hβ t ht, hL t ht, mul_one]

/-- **$N[0]$ of the radius-$r$ circle on `[0, 2π)`**: $\lambda(t) = -r$ and
$N[0](\gamma, \nu)(t) = (0, 0)$. -/
theorem circle_nCurve_zero (r : ℝ) :
    (∀ lam : ℝ → ℝ, IsNCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle 0 lam ↔
      ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = -r) ∧
      ∀ t : ℝ, nCurve (circleCurve r) unitCircle 0 (fun _ ↦ -r) t = WithLp.toLp 2 ![0, 0] := by
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · rw [(circle_nCurve_general r 0 lam).2]
    simp only [Real.sin_zero, mul_zero, add_zero, Real.cos_zero, mul_one]
    exact ⟨fun ⟨_, h⟩ t ht ↦ by linarith [h t ht],
      fun heq ↦ ⟨contDiffOn_const.congr heq, fun t ht ↦ by rw [heq t ht]; ring⟩⟩
  · rw [(circle_nCurve_general r 0 (fun _ ↦ -r)).1 t]
    exact ext_coords (by simp) (by simp)

/-- **$N[\pi / 2]$ of the radius-$r$ circle on `[0, 2π)`**: $\lambda(t) = -r t + c$ and
$N[\pi / 2](\gamma, \nu)(t) =
(r(\cos t + t\sin t) - c\sin t,\, r(\sin t - t\cos t) + c\cos t)$. -/
theorem circle_nCurve_pi_div_two (r c : ℝ) :
    (∀ lam : ℝ → ℝ,
      IsNCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle (Real.pi / 2) lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = -r * t + c₀) ∧
      ∀ t : ℝ, nCurve (circleCurve r) unitCircle (Real.pi / 2) (fun s ↦ -r * s + c) t =
        WithLp.toLp 2 ![r * (Real.cos t + t * Real.sin t) - c * Real.sin t,
          r * (Real.sin t - t * Real.cos t) + c * Real.cos t] := by
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) (lamP := fun t ↦ -r * t)
      (lamP' := fun _ ↦ -r) 0 (contDiff_const.mul contDiff_id)
      (fun t ↦ ((hasDerivAt_id' t).const_mul (-r)).congr_deriv (by ring))
    simp only [zero_mul, sub_zero, Real.exp_zero, mul_one] at hode_iff
    rw [(circle_nCurve_general r (Real.pi / 2) lam).2, ← hode_iff]
    simp only [Real.sin_pi_div_two, mul_one, Real.cos_pi_div_two, mul_zero, add_zero]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [(circle_nCurve_general r (Real.pi / 2) (fun s ↦ -r * s + c)).1 t,
      add_comm (Real.pi / 2) t, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ext_coords (by simp; ring) (by simp; ring)

/-- **$N[\theta]$ of the radius-$r$ circle when $\sin\theta\cos\theta \neq 0$**:
$\lambda(t) = -r / \cos\theta + c e^{(-\cos\theta / \sin\theta) t}$ and explicit coordinates on
`[0, 2π)`. -/
theorem circle_nCurve_of_sin_mul_cos_ne_zero (r c : ℝ) {θ : ℝ}
    (hθ : Real.sin θ * Real.cos θ ≠ 0) :
    (∀ lam : ℝ → ℝ, IsNCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle θ lam ↔
      ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        lam t = -r / Real.cos θ + c₀ * Real.exp (-Real.cos θ / Real.sin θ * t)) ∧
      ∀ t : ℝ, nCurve (circleCurve r) unitCircle θ
        (fun s ↦ -r / Real.cos θ + c * Real.exp (-Real.cos θ / Real.sin θ * s)) t =
        WithLp.toLp 2
          ![r * Real.cos t - r * Real.cos (θ + t) / Real.cos θ +
              c * Real.exp (-Real.cos θ / Real.sin θ * t) * Real.cos (θ + t),
            r * Real.sin t - r * Real.sin (θ + t) / Real.cos θ +
              c * Real.exp (-Real.cos θ / Real.sin θ * t) * Real.sin (θ + t)] := by
  have hsin : Real.sin θ ≠ 0 := left_ne_zero_of_mul hθ
  have hcos : Real.cos θ ≠ 0 := right_ne_zero_of_mul hθ
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam)
      (lamP := fun _ ↦ -r / Real.cos θ) (lamP' := fun _ ↦ 0) (-Real.cos θ / Real.sin θ)
      contDiff_const (fun t ↦ hasDerivAt_const t _)
    rw [(circle_nCurve_general r θ lam).2, ← hode_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
    constructor <;> intro h <;> (field_simp [hsin, hcos] at h ⊢; linarith)
  · rw [(circle_nCurve_general r θ _).1 t]
    exact ext_coords (by simp; ring) (by simp; ring)

/-- **General $T[\tau]$ formula and ODE for the radius-$r$ circle on `[0, 2π)`**:
$T[\tau](\gamma, \nu)(t) = (r\cos t - \lambda(t)\sin(\tau + t),\,
r\sin t + \lambda(t)\cos(\tau + t))$ with ODE
$r + \dot{\lambda}(t)\cos\tau - \lambda(t)\sin\tau = 0$. -/
theorem circle_tCurve_general (r τ : ℝ) (lam : ℝ → ℝ) :
    (∀ t : ℝ, tCurve (circleCurve r) unitCircle τ lam t =
      WithLp.toLp 2 ![r * Real.cos t - lam t * Real.sin (τ + t),
        r * Real.sin t + lam t * Real.cos (τ + t)]) ∧
      (IsTCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ lam ↔
        ContDiffOn ℝ ∞ lam (Ico 0 (2 * Real.pi)) ∧
          ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
            r + derivWithin lam (Ico 0 (2 * Real.pi)) t * Real.cos τ -
              lam t * Real.sin τ = 0) := by
  obtain ⟨_, hL, hβ⟩ := isLegendreCurveOn_circleCurve_any r
  refine ⟨fun _ ↦ ext_coords (by simp [Real.sin_add]; ring) (by simp [Real.cos_add]), ?_⟩
  rw [isTCurveParamOn_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ by rw [hβ t ht, hL t ht, mul_one]

/-- **$T[0]$ of the radius-$r$ circle on `[0, 2π)`**: $\lambda(t) = -r t + c$ and
$T[0](\gamma, \nu)(t) =
(r(\cos t + t\sin t) - c\sin t,\, r(\sin t - t\cos t) + c\cos t)$. -/
theorem circle_tCurve_zero (r c : ℝ) :
    (∀ lam : ℝ → ℝ, IsTCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle 0 lam ↔
      ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = -r * t + c₀) ∧
      ∀ t : ℝ, tCurve (circleCurve r) unitCircle 0 (fun s ↦ -r * s + c) t =
        WithLp.toLp 2 ![r * (Real.cos t + t * Real.sin t) - c * Real.sin t,
          r * (Real.sin t - t * Real.cos t) + c * Real.cos t] := by
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) (lamP := fun t ↦ -r * t)
      (lamP' := fun _ ↦ -r) 0 (contDiff_const.mul contDiff_id)
      (fun t ↦ ((hasDerivAt_id' t).const_mul (-r)).congr_deriv (by ring))
    simp only [zero_mul, sub_zero, Real.exp_zero, mul_one] at hode_iff
    rw [(circle_tCurve_general r 0 lam).2, ← hode_iff]
    simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [(circle_tCurve_general r 0 (fun s ↦ -r * s + c)).1 t]
    exact ext_coords (by simp; ring) (by simp; ring)

/-- **$T[-\pi / 2]$ of the radius-$r$ circle on `[0, 2π)`**: $\lambda(t) = -r$ and
$T[-\pi / 2](\gamma, \nu)(t) = (0, 0)$. -/
theorem circle_tCurve_neg_pi_div_two (r : ℝ) :
    (∀ lam : ℝ → ℝ,
      IsTCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle (-(Real.pi / 2)) lam ↔
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = -r) ∧
      ∀ t : ℝ, tCurve (circleCurve r) unitCircle (-(Real.pi / 2)) (fun _ ↦ -r) t =
        WithLp.toLp 2 ![0, 0] := by
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · rw [(circle_tCurve_general r (-(Real.pi / 2)) lam).2]
    simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero, Real.sin_neg,
      Real.sin_pi_div_two, mul_neg, mul_one, sub_neg_eq_add]
    exact ⟨fun ⟨_, h⟩ t ht ↦ by linarith [h t ht],
      fun heq ↦ ⟨contDiffOn_const.congr heq, fun t ht ↦ by rw [heq t ht]; ring⟩⟩
  · rw [(circle_tCurve_general r (-(Real.pi / 2)) (fun _ ↦ -r)).1 t]
    have hsub : -(Real.pi / 2) + t = t - Real.pi / 2 := by ring
    rw [hsub, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact ext_coords (by simp) (by simp)

/-- **Evolute and involute identifications for $N$ and $T$ of the radius-$r$ circle**: for
$r > 0$, $N[0](\gamma, \nu)$ and $T[-\pi / 2](\gamma, \nu)$ are evolutes (`(0, π / 2)`-Legendre
mates) of `(circleCurve r, unitCircle)`, while $N[\pi / 2](\gamma, \nu)$ and $T[0](\gamma, \nu)$
are involutes (`(π / 2, 0)`-Legendre mates) of `(circleCurve r, unitCircle)`. -/
theorem circle_nCurve_tCurve_evolute_involute {r : ℝ} (hr : 0 < r) (c : ℝ) :
    AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
      (nCurve (circleCurve r) unitCircle 0 (fun _ ↦ -r)) (nCurveNormal unitCircle)
      0 (fun _ ↦ Real.pi / 2) (fun _ ↦ -r) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
        (tCurve (circleCurve r) unitCircle (-(Real.pi / 2)) (fun _ ↦ -r))
        (-tCurveNormal unitCircle) 0 (fun _ ↦ Real.pi / 2) (fun _ ↦ -r) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
        (nCurve (circleCurve r) unitCircle (Real.pi / 2) (fun s ↦ -r * s + c))
        (-nCurveNormal unitCircle) (fun _ ↦ Real.pi / 2) 0 (fun s ↦ -r * s + c) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle
        (tCurve (circleCurve r) unitCircle 0 (fun s ↦ -r * s + c))
        (tCurveNormal unitCircle) (fun _ ↦ Real.pi / 2) 0 (fun s ↦ -r * s + c) := by
  obtain ⟨_, _, hEvNorm, hEvMate⟩ := circle_evolute hr
  obtain ⟨_, _, hInvNorm, hInvMate⟩ := circle_involute hr c
  have hn0 := funext (circle_nCurve_zero r).2
  have ht_neg := funext (circle_tCurve_neg_pi_div_two r).2
  have hn_pi2 := funext (circle_nCurve_pi_div_two r c).2
  have ht0 := funext (circle_tCurve_zero r c).2
  have hnn_neg : -nCurveNormal unitCircle = fun t ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t] :=
    funext fun _ ↦ ext_coords (by simp) (by simp)
  have hnn : nCurveNormal unitCircle = fun t ↦ WithLp.toLp 2 ![Real.sin t, -Real.cos t] :=
    funext fun t ↦ (hEvNorm t).2
  have htn_neg : -tCurveNormal unitCircle = fun t ↦ WithLp.toLp 2 ![Real.sin t, -Real.cos t] :=
    funext fun t ↦ (hEvNorm t).2
  have htn : tCurveNormal unitCircle = fun t ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t] :=
    funext fun t ↦ (hInvNorm t).2
  rw [hn0, ht_neg, hn_pi2, ht0, hnn_neg, hnn, htn_neg, htn]
  exact ⟨hEvMate, hEvMate, hInvMate, hInvMate⟩

/-- **$T[\tau]$ of the radius-$r$ circle when $\sin\tau\cos\tau \neq 0$**:
$\lambda(t) = r / \sin\tau + c e^{(\sin\tau / \cos\tau) t}$ and explicit coordinates on
`[0, 2π)`. -/
theorem circle_tCurve_of_sin_mul_cos_ne_zero (r c : ℝ) {τ : ℝ}
    (hτ : Real.sin τ * Real.cos τ ≠ 0) :
    (∀ lam : ℝ → ℝ, IsTCurveParamOn (Ico 0 (2 * Real.pi)) (circleCurve r) unitCircle τ lam ↔
      ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        lam t = r / Real.sin τ + c₀ * Real.exp (Real.sin τ / Real.cos τ * t)) ∧
      ∀ t : ℝ, tCurve (circleCurve r) unitCircle τ
        (fun s ↦ r / Real.sin τ + c * Real.exp (Real.sin τ / Real.cos τ * s)) t =
        WithLp.toLp 2
          ![r * Real.cos t - r * Real.sin (τ + t) / Real.sin τ -
              c * Real.exp (Real.sin τ / Real.cos τ * t) * Real.sin (τ + t),
            r * Real.sin t + r * Real.cos (τ + t) / Real.sin τ +
              c * Real.exp (Real.sin τ / Real.cos τ * t) * Real.cos (τ + t)] := by
  have hsin : Real.sin τ ≠ 0 := left_ne_zero_of_mul hτ
  have hcos : Real.cos τ ≠ 0 := right_ne_zero_of_mul hτ
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam)
      (lamP := fun _ ↦ r / Real.sin τ) (lamP' := fun _ ↦ 0) (Real.sin τ / Real.cos τ)
      contDiff_const (fun t ↦ hasDerivAt_const t _)
    rw [(circle_tCurve_general r τ lam).2, ← hode_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
    constructor <;> intro h <;> (field_simp [hsin, hcos] at h ⊢; linarith)
  · rw [(circle_tCurve_general r τ _).1 t]
    exact ext_coords (by simp; ring) (by simp; ring)

/-! ### 3. Astroid on `[0, 2π)` and its associated curves -/

/-- Standard parametrization $\gamma(t) = (\cos^3 t, \sin^3 t)$ of the planar astroid in `ℝ²`. -/
noncomputable def astroidCurve (t : ℝ) : ℝ² :=
  WithLp.toLp 2 ![Real.cos t ^ 3, Real.sin t ^ 3]

theorem astroidCurve_def (t : ℝ) :
    astroidCurve t = WithLp.toLp 2 ![Real.cos t ^ 3, Real.sin t ^ 3] := by rfl

@[simp, grind =] theorem astroidCurve_apply_zero (t : ℝ) :
    astroidCurve t 0 = Real.cos t ^ 3 := by rfl

@[simp, grind =] theorem astroidCurve_apply_one (t : ℝ) :
    astroidCurve t 1 = Real.sin t ^ 3 := by rfl

/-- Unit normal vector field $\nu(t) = (\sin t, \cos t)$ making `(astroidCurve, astroidNormal)` a
Legendre curve. -/
noncomputable def astroidNormal (t : ℝ) : ℝ² :=
  WithLp.toLp 2 ![Real.sin t, Real.cos t]

theorem astroidNormal_def (t : ℝ) :
    astroidNormal t = WithLp.toLp 2 ![Real.sin t, Real.cos t] := by rfl

@[simp, grind =] theorem astroidNormal_apply_zero (t : ℝ) :
    astroidNormal t 0 = Real.sin t := by rfl

@[simp, grind =] theorem astroidNormal_apply_one (t : ℝ) :
    astroidNormal t 1 = Real.cos t := by rfl

private lemma contDiff_astroidCurve : ContDiff ℝ ∞ astroidCurve := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact Real.contDiff_cos.pow 3
  · exact Real.contDiff_sin.pow 3

private lemma contDiff_astroidNormal : ContDiff ℝ ∞ astroidNormal := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos

private lemma norm_astroidNormal (t : ℝ) : ‖astroidNormal t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [Real.sin_sq_add_cos_sq]

private lemma hasDerivAt_astroidCurve (t : ℝ) :
    HasDerivAt astroidCurve ((3 * Real.cos t * Real.sin t) • legendreMu astroidNormal t) t := by
  have hc : HasDerivAt (fun s ↦ Real.cos s ^ 3) (3 * Real.cos t ^ 2 * (-Real.sin t)) t :=
    ((Real.hasDerivAt_cos t).pow 3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hs : HasDerivAt (fun s ↦ Real.sin s ^ 3) (3 * Real.sin t ^ 2 * Real.cos t) t :=
    ((Real.hasDerivAt_sin t).pow 3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h := (hc.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hs.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · exact ext_coords (by simp) (by simp)
  · exact ext_coords (by simp; ring) (by simp; ring)

private lemma hasDerivAt_astroidNormal (t : ℝ) :
    HasDerivAt astroidNormal ((-1 : ℝ) • legendreMu astroidNormal t) t := by
  have h := ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · exact ext_coords (by simp) (by simp)
  · exact ext_coords (by simp) (by simp)

/-- `(astroidCurve, astroidNormal)` on `[0, 2π)` is a non-regular smooth Legendre curve (cuspidal
planar frontal) with coframe $\mu(t) = (-\cos t, \sin t)$ and Legendre curvature
$(\ell(t), \beta(t)) = (-1, 3\cos t\sin t)$. -/
theorem isLegendreCurveOn_astroidCurve :
    IsLegendreCurveOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal ∧
      ¬ IsRegularPlaneCurveOn (Ico 0 (2 * Real.pi)) astroidCurve ∧
      (∀ t : ℝ, legendreMu astroidNormal t = WithLp.toLp 2 ![-Real.cos t, Real.sin t]) ∧
      (∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        legendreL (Ico 0 (2 * Real.pi)) astroidNormal t = -1) ∧
      ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
        legendreBeta (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal t =
          3 * Real.cos t * Real.sin t := by
  have hd_γ : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      derivWithin astroidCurve (Ico 0 (2 * Real.pi)) t =
        (3 * Real.cos t * Real.sin t) • legendreMu astroidNormal t :=
    fun t ht ↦ derivWithin_Ico_two_pi_of_hasDerivAt ht (hasDerivAt_astroidCurve t)
  have hd_ν : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      derivWithin astroidNormal (Ico 0 (2 * Real.pi)) t =
        (-1 : ℝ) • legendreMu astroidNormal t :=
    fun t ht ↦ derivWithin_Ico_two_pi_of_hasDerivAt ht (hasDerivAt_astroidNormal t)
  have hleg : IsLegendreCurveOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal :=
    (isLegendreCurveOn_iff _ _ _).mpr
      ⟨contDiff_astroidCurve.contDiffOn, contDiff_astroidNormal.contDiffOn,
        fun t _ ↦ norm_astroidNormal t,
        fun t ht ↦ by rw [hd_γ t ht, real_inner_smul_left, inner_legendreMu_self, mul_zero]⟩
  have hβ : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal t =
        3 * Real.cos t * Real.sin t := fun t ht ↦ by
    rw [legendreBeta_def, hd_γ t ht, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_legendreMu, norm_astroidNormal, one_pow, mul_one]
  refine ⟨hleg, fun hreg ↦ ?_, fun _ ↦ ext_coords (by simp) (by simp), fun t ht ↦ ?_, hβ⟩
  · have ht0 : (0 : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    exact hleg.legendreBeta_ne_zero_of_isRegularPlaneCurveOn hreg ht0 (by simp [hβ 0 ht0])
  · rw [legendreL_def, hd_ν t ht, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_legendreMu, norm_astroidNormal, one_pow, mul_one]

/-- **Evolute of the astroid on `[0, 2π)`**: taking $\theta = 0$, $\tau = \pi / 2$, and
$\lambda(t) = 3\cos t\sin t$ satisfies $\beta(t) + \lambda(t)\ell(t) = 0$ and yields the
`(0, π / 2)`-Legendre mate with coordinates
$(\cos^3 t + 3\cos t\sin^2 t,\, \sin^3 t + 3\cos^2 t\sin t)$ and normal $(\cos t, -\sin t)$. -/
theorem astroid_evolute :
    (∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal t +
        (3 * Real.cos t * Real.sin t) *
          legendreL (Ico 0 (2 * Real.pi)) astroidNormal t = 0) ∧
      (∀ t : ℝ, bertrandMateCurve astroidCurve astroidNormal 0
        (fun s ↦ 3 * Real.cos s * Real.sin s) t =
        WithLp.toLp 2 ![Real.cos t ^ 3 + 3 * Real.cos t * Real.sin t ^ 2,
          Real.sin t ^ 3 + 3 * Real.cos t ^ 2 * Real.sin t]) ∧
      (∀ t : ℝ, bertrandMateNormal astroidNormal 0 (fun _ ↦ Real.pi / 2) t =
        -legendreMu astroidNormal t ∧
        -legendreMu astroidNormal t = WithLp.toLp 2 ![Real.cos t, -Real.sin t]) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
        (fun t ↦ WithLp.toLp 2 ![Real.cos t ^ 3 + 3 * Real.cos t * Real.sin t ^ 2,
          Real.sin t ^ 3 + 3 * Real.cos t ^ 2 * Real.sin t])
        (fun t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t])
        0 (fun _ ↦ Real.pi / 2) (fun t ↦ 3 * Real.cos t * Real.sin t) := by
  obtain ⟨hleg, _, _, hL, hβ⟩ := isLegendreCurveOn_astroidCurve
  have hode : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal t +
        (3 * Real.cos t * Real.sin t) * legendreL (Ico 0 (2 * Real.pi)) astroidNormal t = 0 :=
    fun t ht ↦ by rw [hβ t ht, hL t ht]; ring
  have hγBar : ∀ t : ℝ, bertrandMateCurve astroidCurve astroidNormal 0
      (fun s ↦ 3 * Real.cos s * Real.sin s) t =
      WithLp.toLp 2 ![Real.cos t ^ 3 + 3 * Real.cos t * Real.sin t ^ 2,
        Real.sin t ^ 3 + 3 * Real.cos t ^ 2 * Real.sin t] :=
    fun _ ↦ ext_coords (by simp; ring) (by simp; ring)
  have hνBar : ∀ t : ℝ, bertrandMateNormal astroidNormal 0 (fun _ ↦ Real.pi / 2) t =
      -legendreMu astroidNormal t ∧
      -legendreMu astroidNormal t = WithLp.toLp 2 ![Real.cos t, -Real.sin t] := fun _ ↦
    ⟨ext_coords (by simp [legendreMu_def]) (by simp [legendreMu_def]),
      ext_coords (by simp) (by simp)⟩
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) (Ico 0 (2 * Real.pi)) := contDiffOn_const
  have hlam_s : ContDiffOn ℝ ∞ (fun t ↦ 3 * Real.cos t * Real.sin t) (Ico 0 (2 * Real.pi)) :=
    ((contDiff_const.mul Real.contDiff_cos).mul Real.contDiff_sin).contDiffOn
  refine ⟨hode, hγBar, hνBar,
    (areAngleLegendreMatesWithOn_iff convex_Ico_two_pi nontrivial_Ico_two_pi hleg
      h0s contDiffOn_const).mpr ⟨hlam_s, isNotIdenticallyZeroOn_Ico_three_cos_mul_sin,
      fun t _ ↦ (hγBar t).symm, fun t _ ↦ ((hνBar t).1.trans (hνBar t).2).symm, fun t ht ↦ ?_⟩⟩
  change bertrandLegendreExpr (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
    (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) (fun s ↦ 3 * Real.cos s * Real.sin s) t = 0
  rw [bertrandLegendreExpr_zero_pi_div_two astroidCurve astroidNormal
    (fun s ↦ 3 * Real.cos s * Real.sin s) (uniqueDiffOn_Ico_two_pi t ht), hode t ht, neg_zero]

/-- **Involute of the astroid on `[0, 2π)`**: taking $\theta = \pi / 2$, $\tau = 0$, and
$\lambda(t) = (3\cos 2t) / 4 + c$ satisfies $\beta(t) + \dot{\lambda}(t) = 0$ and yields the
`(π / 2, 0)`-Legendre mate with coordinates
$(-\cos^3 t / 2 + 3\cos t / 4 - c\cos t,\, -\sin^3 t / 2 + 3\sin t / 4 + c\sin t)$ and normal
$(-\cos t, \sin t)$. -/
theorem astroid_involute (c : ℝ) :
    (∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal t +
        derivWithin (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) (Ico 0 (2 * Real.pi)) t = 0) ∧
      (∀ t : ℝ, bertrandMateCurve astroidCurve astroidNormal (fun _ ↦ Real.pi / 2)
        (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) t =
        WithLp.toLp 2 ![-(Real.cos t ^ 3 / 2) + 3 * Real.cos t / 4 - c * Real.cos t,
          -(Real.sin t ^ 3 / 2) + 3 * Real.sin t / 4 + c * Real.sin t]) ∧
      (∀ t : ℝ, bertrandMateNormal astroidNormal (fun _ ↦ Real.pi / 2) 0 t =
        legendreMu astroidNormal t ∧
        legendreMu astroidNormal t = WithLp.toLp 2 ![-Real.cos t, Real.sin t]) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
        (fun t ↦ WithLp.toLp 2 ![-(Real.cos t ^ 3 / 2) + 3 * Real.cos t / 4 - c * Real.cos t,
          -(Real.sin t ^ 3 / 2) + 3 * Real.sin t / 4 + c * Real.sin t])
        (fun t ↦ WithLp.toLp 2 ![-Real.cos t, Real.sin t])
        (fun _ ↦ Real.pi / 2) 0 (fun t ↦ 3 * Real.cos (2 * t) / 4 + c) := by
  obtain ⟨hleg, _, _, _, hβ⟩ := isLegendreCurveOn_astroidCurve
  have hode : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      legendreBeta (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal t +
        derivWithin (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) (Ico 0 (2 * Real.pi)) t = 0 :=
    fun t ht ↦ by
      have hd := (hasDerivAt_three_cos_two_mul_div_four t).add_const c
      rw [hβ t ht, derivWithin_Ico_two_pi_of_hasDerivAt ht hd]; ring
  have hγBar : ∀ t : ℝ, bertrandMateCurve astroidCurve astroidNormal (fun _ ↦ Real.pi / 2)
      (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) t =
      WithLp.toLp 2 ![-(Real.cos t ^ 3 / 2) + 3 * Real.cos t / 4 - c * Real.cos t,
        -(Real.sin t ^ 3 / 2) + 3 * Real.sin t / 4 + c * Real.sin t] := fun t ↦ by
    refine ext_coords (by simp [Real.cos_two_mul]; ring) ?_
    simp [Real.cos_two_mul']
    linear_combination (3 / 4) * Real.sin t * Real.cos_sq_add_sin_sq t
  have hνBar : ∀ t : ℝ, bertrandMateNormal astroidNormal (fun _ ↦ Real.pi / 2) 0 t =
      legendreMu astroidNormal t ∧
      legendreMu astroidNormal t = WithLp.toLp 2 ![-Real.cos t, Real.sin t] := fun _ ↦
    ⟨ext_coords (by simp [legendreMu_def]) (by simp [legendreMu_def]),
      ext_coords (by simp) (by simp)⟩
  have h0s : ContDiffOn ℝ ∞ (0 : ℝ → ℝ) (Ico 0 (2 * Real.pi)) := contDiffOn_const
  have hlam_s : ContDiffOn ℝ ∞ (fun t ↦ 3 * Real.cos (2 * t) / 4 + c) (Ico 0 (2 * Real.pi)) :=
    (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const
      4).add contDiff_const).contDiffOn
  refine ⟨hode, hγBar, hνBar,
    (areAngleLegendreMatesWithOn_iff convex_Ico_two_pi nontrivial_Ico_two_pi hleg
      contDiffOn_const h0s).mpr ⟨hlam_s, isNotIdenticallyZeroOn_Ico_astroid_involute c,
      fun t _ ↦ (hγBar t).symm, fun t _ ↦ ((hνBar t).1.trans (hνBar t).2).symm, fun t ht ↦ ?_⟩⟩
  change bertrandLegendreExpr (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
    (fun _ ↦ Real.pi / 2) (fun _ ↦ 0) (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) t = 0
  rw [bertrandLegendreExpr_pi_div_two_zero astroidCurve astroidNormal
    (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) (uniqueDiffOn_Ico_two_pi t ht), hode t ht]

/-- **$\theta$-evolutoid of the astroid on `[0, 2π)`**: the unique $\theta$-evolutoid parameter is
$\lambda(t) = 3\cos t\sin t\cos\theta$, with evolutoid curve
$(\cos^3 t + 3\cos t\sin t\cos\theta\sin(t - \theta),\,
\sin^3 t + 3\cos t\sin t\cos\theta\cos(t - \theta))$. -/
theorem astroid_evolutoid (θ : ℝ) :
    IsEvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal θ
      (fun t ↦ 3 * Real.cos t * Real.sin t * Real.cos θ) ∧
      (∀ lam : ℝ → ℝ, IsEvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal θ lam ↔
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = 3 * Real.cos t * Real.sin t * Real.cos θ) ∧
      (∀ t : ℝ, evolutoidCurve astroidCurve astroidNormal θ
        (fun s ↦ 3 * Real.cos s * Real.sin s * Real.cos θ) t =
        WithLp.toLp 2
          ![Real.cos t ^ 3 + 3 * Real.cos t * Real.sin t * Real.cos θ * Real.sin (t - θ),
            Real.sin t ^ 3 + 3 * Real.cos t * Real.sin t * Real.cos θ * Real.cos (t - θ)]) ∧
      (Real.cos θ ≠ 0 → IsAngleBertrandLegendreWithOn (Ico 0 (2 * Real.pi)) astroidCurve
        astroidNormal (fun _ ↦ θ) (fun _ ↦ Real.pi / 2)
        (fun t ↦ 3 * Real.cos t * Real.sin t * Real.cos θ)) := by
  obtain ⟨hleg, _, _, hL, hβ⟩ := isLegendreCurveOn_astroidCurve
  have hlam_s : ContDiff ℝ ∞ (fun t ↦ 3 * Real.cos t * Real.sin t * Real.cos θ) :=
    ((contDiff_const.mul Real.contDiff_cos).mul Real.contDiff_sin).mul contDiff_const
  have hparam : IsEvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal θ
      (fun t ↦ 3 * Real.cos t * Real.sin t * Real.cos θ) :=
    ⟨hlam_s.contDiffOn, fun t ht ↦ by rw [hβ t ht, hL t ht]; ring⟩
  refine ⟨hparam, fun lam ↦ ⟨fun ⟨_, hode⟩ t ht ↦ ?_, fun heq ↦ ?_⟩,
    fun _ ↦ ext_coords (by simp [Real.sin_sub]; ring) (by simp [Real.cos_sub]; ring), fun hθ ↦ ?_⟩
  · have h := hode t ht; rw [hβ t ht, hL t ht] at h; linarith
  · exact ⟨hlam_s.contDiffOn.congr heq, fun t ht ↦ by rw [hβ t ht, hL t ht, heq t ht]; ring⟩
  · rw [isAngleBertrandLegendreWithOn_const_pi_div_two_iff_isEvolutoidParamOn θ
      convex_Ico_two_pi nontrivial_Ico_two_pi hleg]
    refine ⟨hparam, ?_⟩
    rw [isNotIdenticallyZeroOn_iff]
    have hset : {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
        3 * Real.cos t * Real.sin t * Real.cos θ ≠ 0} =
        {t ∈ Ico (0 : ℝ) (2 * Real.pi) | 3 * Real.cos t * Real.sin t ≠ 0} :=
      Set.ext fun t ↦ ⟨fun ⟨ht, hne⟩ ↦ ⟨ht, left_ne_zero_of_mul hne⟩,
        fun ⟨ht, hne⟩ ↦ ⟨ht, mul_ne_zero hne hθ⟩⟩
    rw [hset]; exact isNotIdenticallyZeroOn_Ico_three_cos_mul_sin

/-- **$\tau$-involutoid of the astroid when $\cos\tau = 0$**: the unique parameter on `[0, 2π)` is
$\lambda(t) = 0$, recovering $(\cos^3 t, \sin^3 t)$. -/
theorem astroid_involutoid_of_cos_eq_zero {τ : ℝ} (hτ : Real.cos τ = 0) :
    IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ (fun _ ↦ 0) ∧
      (∀ lam : ℝ → ℝ, IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ lam ↔
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = 0) ∧
      ∀ t : ℝ, involutoidCurve astroidCurve astroidNormal (fun _ ↦ 0) t =
        WithLp.toLp 2 ![Real.cos t ^ 3, Real.sin t ^ 3] := by
  obtain ⟨_, _, _, hL, _⟩ := isLegendreCurveOn_astroidCurve
  have hsin_ne : Real.sin τ ≠ 0 := fun hs ↦ by
    have hsq := Real.sin_sq_add_cos_sq τ; rw [hs, hτ] at hsq; norm_num at hsq
  have hparam : IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ
      (fun _ ↦ 0) := ⟨contDiffOn_const, fun _ _ ↦ by simp [hτ]⟩
  refine ⟨hparam, fun lam ↦ ⟨fun ⟨_, hode⟩ t ht ↦ ?_, fun heq ↦ ?_⟩,
    fun _ ↦ by simp [astroidCurve_def]⟩
  · have h := hode t ht; rw [hτ, hL t ht] at h
    have hm : lam t * Real.sin τ = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_right hsin_ne
  · exact ⟨contDiffOn_const.congr heq, fun t ht ↦ by simp [hτ, heq t ht]⟩

private lemma hasDerivAt_astroid_tau_particular (a τ : ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ -(a * (Real.sin (2 * s) * Real.sin τ - 2 * Real.cos (2 * s) * Real.cos τ) /
        (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))))
      (-(a * (2 * Real.cos (2 * t) * Real.sin τ + 4 * Real.sin (2 * t) * Real.cos τ) /
        (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)))) t := by
  have hs : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))
  have hc : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))
  have hnum := (hs.mul_const (Real.sin τ)).sub ((hc.const_mul 2).mul_const (Real.cos τ))
  refine (((hnum.const_mul a).div_const
    (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))).neg).congr_deriv ?_
  ring

private lemma contDiff_astroid_tau_particular (a τ : ℝ) :
    ContDiff ℝ ∞ (fun s ↦
      -(a * (Real.sin (2 * s) * Real.sin τ - 2 * Real.cos (2 * s) * Real.cos τ) /
        (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)))) := by
  have hs : ContDiff ℝ ∞ (fun s ↦ Real.sin (2 * s)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hc : ContDiff ℝ ∞ (fun s ↦ Real.cos (2 * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  exact ((contDiff_const.mul ((hs.mul contDiff_const).sub
    ((contDiff_const.mul hc).mul contDiff_const))).div_const _).neg

/-- **$\tau$-involutoid of the astroid when $\cos\tau \neq 0$**: the denominator
$\sin^2\tau + 4\cos^2\tau$ is strictly positive, the parameter functions on `[0, 2π)` are
$\lambda(t) = -\frac{3\cos\tau(\sin 2t\sin\tau - 2\cos 2t\cos\tau)}{2(\sin^2\tau + 4\cos^2\tau)} +
c e^{-(\tan\tau) t}$, and `involutoidCurve` has the closed-form coordinates in terms of $\tau$ and
$c$. -/
theorem astroid_involutoid_of_cos_ne_zero (c : ℝ) {τ : ℝ} (hτ : Real.cos τ ≠ 0) :
    0 < Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2 ∧
      IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ
        (fun t ↦ -(3 * Real.cos τ *
            (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
          (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) + c * Real.exp (-Real.tan τ * t)) ∧
      (∀ lam : ℝ → ℝ, IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
          lam t = -(3 * Real.cos τ *
              (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
            (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) + c₀ * Real.exp (-Real.tan τ * t)) ∧
      ∀ t : ℝ, involutoidCurve astroidCurve astroidNormal
        (fun s ↦ -(3 * Real.cos τ *
            (Real.sin (2 * s) * Real.sin τ - 2 * Real.cos (2 * s) * Real.cos τ) /
          (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) + c * Real.exp (-Real.tan τ * s)) t =
        WithLp.toLp 2
          ![Real.cos t ^ 3 + 3 * Real.cos t * Real.cos τ *
              (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
                (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)) -
              c * Real.exp (-Real.tan τ * t) * Real.cos t,
            Real.sin t ^ 3 - 3 * Real.sin t * Real.cos τ *
              (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
                (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)) +
              c * Real.exp (-Real.tan τ * t) * Real.sin t] := by
  obtain ⟨_, _, _, hL, hβ⟩ := isLegendreCurveOn_astroidCurve
  have hden_pos : 0 < Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2 := by
    have := sq_pos_of_ne_zero hτ; positivity
  have hiff : ∀ lam : ℝ → ℝ,
      IsInvolutoidParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
          lam t = -(3 * Real.cos τ *
              (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
            (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) + c₀ * Real.exp (-Real.tan τ * t) :=
    fun lam ↦ by
      have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) (-Real.tan τ)
        (contDiff_astroid_tau_particular (3 * Real.cos τ) τ)
        (hasDerivAt_astroid_tau_particular (3 * Real.cos τ) τ)
      rw [isInvolutoidParamOn_iff, ← hode_iff]
      refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
      have hP_rhs : -(3 * Real.cos τ * (2 * Real.cos (2 * t) * Real.sin τ +
          4 * Real.sin (2 * t) * Real.cos τ) / (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) -
          -Real.tan τ * -(3 * Real.cos τ * (Real.sin (2 * t) * Real.sin τ -
          2 * Real.cos (2 * t) * Real.cos τ) / (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) =
          -3 * Real.cos t * Real.sin t := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
        field_simp [hτ, hden_pos.ne']; ring
      rw [hP_rhs, hβ t ht, hL t ht, Real.tan_eq_sin_div_cos]
      constructor <;> intro h <;> (field_simp [hτ] at h ⊢; linarith)
  refine ⟨hden_pos, (hiff _).mpr ⟨c, fun _ _ ↦ rfl⟩, hiff,
    fun _ ↦ ext_coords (by simp; ring) (by simp; ring)⟩

/-- **General $N[\theta]$ formula and ODE for the astroid on `[0, 2π)`**:
$N[\theta](\gamma, \nu)(t) = (\cos^3 t + \lambda(t)\sin(t - \theta),\,
\sin^3 t + \lambda(t)\cos(t - \theta))$ with ODE
$3\cos t\sin t + \dot{\lambda}(t)\sin\theta - \lambda(t)\cos\theta = 0$. -/
theorem astroid_nCurve_general (θ : ℝ) (lam : ℝ → ℝ) :
    (∀ t : ℝ, nCurve astroidCurve astroidNormal θ lam t =
      WithLp.toLp 2 ![Real.cos t ^ 3 + lam t * Real.sin (t - θ),
        Real.sin t ^ 3 + lam t * Real.cos (t - θ)]) ∧
      (IsNCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal θ lam ↔
        ContDiffOn ℝ ∞ lam (Ico 0 (2 * Real.pi)) ∧
          ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
            3 * Real.cos t * Real.sin t +
              derivWithin lam (Ico 0 (2 * Real.pi)) t * Real.sin θ -
              lam t * Real.cos θ = 0) := by
  obtain ⟨_, _, _, hL, hβ⟩ := isLegendreCurveOn_astroidCurve
  refine ⟨fun _ ↦ ext_coords (by simp [Real.sin_sub]; ring) (by simp [Real.cos_sub]; ring), ?_⟩
  rw [isNCurveParamOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [hβ t ht, hL t ht]; ring_nf

/-- **$N[0]$ of the astroid on `[0, 2π)`**: $\lambda(t) = 3\cos t\sin t$ and
$N[0](\gamma, \nu)(t) = (\cos^3 t + 3\cos t\sin^2 t,\, \sin^3 t + 3\cos^2 t\sin t)$. -/
theorem astroid_nCurve_zero :
    (∀ lam : ℝ → ℝ, IsNCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal 0 lam ↔
      ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = 3 * Real.cos t * Real.sin t) ∧
      ∀ t : ℝ, nCurve astroidCurve astroidNormal 0 (fun s ↦ 3 * Real.cos s * Real.sin s) t =
        WithLp.toLp 2 ![Real.cos t ^ 3 + 3 * Real.cos t * Real.sin t ^ 2,
          Real.sin t ^ 3 + 3 * Real.cos t ^ 2 * Real.sin t] := by
  have hlam_s : ContDiff ℝ ∞ (fun t ↦ 3 * Real.cos t * Real.sin t) :=
    (contDiff_const.mul Real.contDiff_cos).mul Real.contDiff_sin
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · rw [(astroid_nCurve_general 0 lam).2]
    simp only [Real.sin_zero, mul_zero, add_zero, Real.cos_zero, mul_one]
    exact ⟨fun ⟨_, h⟩ t ht ↦ by linarith [h t ht],
      fun heq ↦ ⟨hlam_s.contDiffOn.congr heq, fun t ht ↦ by rw [heq t ht]; ring⟩⟩
  · rw [(astroid_nCurve_general 0 (fun s ↦ 3 * Real.cos s * Real.sin s)).1 t]
    exact ext_coords (by simp; ring) (by simp; ring)

/-- **$N[\pi / 2]$ of the astroid on `[0, 2π)`**: $\lambda(t) = (3\cos 2t) / 4 + c$ and
$N[\pi / 2](\gamma, \nu)(t) =
(-\cos^3 t / 2 + 3\cos t / 4 - c\cos t,\, -\sin^3 t / 2 + 3\sin t / 4 + c\sin t)$. -/
theorem astroid_nCurve_pi_div_two (c : ℝ) :
    (∀ lam : ℝ → ℝ,
      IsNCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal (Real.pi / 2) lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = 3 * Real.cos (2 * t) / 4 + c₀) ∧
      ∀ t : ℝ, nCurve astroidCurve astroidNormal (Real.pi / 2)
        (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) t =
        WithLp.toLp 2 ![-(Real.cos t ^ 3 / 2) + 3 * Real.cos t / 4 - c * Real.cos t,
          -(Real.sin t ^ 3 / 2) + 3 * Real.sin t / 4 + c * Real.sin t] := by
  have hP_s : ContDiff ℝ ∞ (fun t ↦ 3 * Real.cos (2 * t) / 4) :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 4
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) 0 hP_s
      hasDerivAt_three_cos_two_mul_div_four
    simp only [zero_mul, sub_zero, Real.exp_zero, mul_one] at hode_iff
    rw [(astroid_nCurve_general (Real.pi / 2) lam).2, ← hode_iff]
    simp only [Real.sin_pi_div_two, mul_one, Real.cos_pi_div_two, mul_zero, sub_zero]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [(astroid_nCurve_general (Real.pi / 2) (fun s ↦ 3 * Real.cos (2 * s) / 4 + c)).1 t,
      Real.sin_sub, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine ext_coords (by simp [Real.cos_two_mul]; ring) ?_
    simp [Real.cos_two_mul']
    linear_combination (3 / 4) * Real.sin t * Real.cos_sq_add_sin_sq t

private lemma hasDerivAt_astroid_theta_particular (θ : ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ 3 * (Real.cos θ * Real.sin (2 * s) + 2 * Real.sin θ * Real.cos (2 * s)) /
        (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2)))
      (3 * (2 * Real.cos θ * Real.cos (2 * t) - 4 * Real.sin θ * Real.sin (2 * t)) /
        (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2))) t := by
  have hs : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))
  have hc : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))
  have hnum := (hs.const_mul (Real.cos θ)).add (hc.const_mul (2 * Real.sin θ))
  refine ((hnum.const_mul 3).div_const
    (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2))).congr_deriv ?_
  ring

/-- **$N[\theta]$ of the astroid when $\sin\theta \neq 0$**: the denominator
$4\sin^2\theta + \cos^2\theta$ is strictly positive, the parameter functions on `[0, 2π)` are
$\lambda(t) = \frac{3(\cos\theta\sin 2t + 2\sin\theta\cos 2t)}{2(4\sin^2\theta + \cos^2\theta)} +
c e^{(\cos\theta / \sin\theta) t}$, and $N[\theta](\gamma, \nu)(t)$ has the explicit coordinate
expansion. -/
theorem astroid_nCurve_of_sin_ne_zero (c : ℝ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    0 < 4 * Real.sin θ ^ 2 + Real.cos θ ^ 2 ∧
      (∀ lam : ℝ → ℝ, IsNCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal θ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
          lam t = 3 * (Real.cos θ * Real.sin (2 * t) + 2 * Real.sin θ * Real.cos (2 * t)) /
              (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2)) +
            c₀ * Real.exp (Real.cos θ / Real.sin θ * t)) ∧
      ∀ t : ℝ, nCurve astroidCurve astroidNormal θ
        (fun s ↦ 3 * (Real.cos θ * Real.sin (2 * s) + 2 * Real.sin θ * Real.cos (2 * s)) /
            (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2)) +
          c * Real.exp (Real.cos θ / Real.sin θ * s)) t =
        WithLp.toLp 2
          ![Real.cos t ^ 3 +
              3 * (Real.cos θ * Real.sin (2 * t) + 2 * Real.sin θ * Real.cos (2 * t)) /
                  (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2)) * Real.sin (t - θ) +
              c * Real.exp (Real.cos θ / Real.sin θ * t) * Real.sin (t - θ),
            Real.sin t ^ 3 +
              3 * (Real.cos θ * Real.sin (2 * t) + 2 * Real.sin θ * Real.cos (2 * t)) /
                  (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2)) * Real.cos (t - θ) +
              c * Real.exp (Real.cos θ / Real.sin θ * t) * Real.cos (t - θ)] := by
  have hden_pos : 0 < 4 * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by
    have := sq_pos_of_ne_zero hθ; positivity
  have hP_smooth : ContDiff ℝ ∞
      (fun s ↦ 3 * (Real.cos θ * Real.sin (2 * s) + 2 * Real.sin θ * Real.cos (2 * s)) /
        (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2))) := by
    have hs : ContDiff ℝ ∞ (fun s ↦ Real.sin (2 * s)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hc : ContDiff ℝ ∞ (fun s ↦ Real.cos (2 * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul ((contDiff_const.mul hs).add (contDiff_const.mul hc))).div_const _
  refine ⟨hden_pos, fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) (Real.cos θ / Real.sin θ) hP_smooth
      (hasDerivAt_astroid_theta_particular θ)
    rw [(astroid_nCurve_general θ lam).2, ← hode_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
    have hP_rhs : 3 * (2 * Real.cos θ * Real.cos (2 * t) - 4 * Real.sin θ * Real.sin (2 * t)) /
        (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2)) - (Real.cos θ / Real.sin θ) *
        (3 * (Real.cos θ * Real.sin (2 * t) + 2 * Real.sin θ * Real.cos (2 * t)) /
        (2 * (4 * Real.sin θ ^ 2 + Real.cos θ ^ 2))) =
        -3 * Real.cos t * Real.sin t / Real.sin θ := by
      rw [Real.sin_two_mul]; field_simp [hθ, hden_pos.ne']; ring
    rw [hP_rhs]
    constructor <;> intro h <;> (field_simp [hθ] at h ⊢; linarith)
  · rw [(astroid_nCurve_general θ _).1 t]
    exact ext_coords (by simp; ring) (by simp; ring)

/-- **General $T[\tau]$ formula and ODE for the astroid on `[0, 2π)`**:
$T[\tau](\gamma, \nu)(t) = (\cos^3 t - \lambda(t)\cos(t - \tau),\,
\sin^3 t + \lambda(t)\sin(t - \tau))$ with ODE
$3\cos t\sin t + \dot{\lambda}(t)\cos\tau + \lambda(t)\sin\tau = 0$. -/
theorem astroid_tCurve_general (τ : ℝ) (lam : ℝ → ℝ) :
    (∀ t : ℝ, tCurve astroidCurve astroidNormal τ lam t =
      WithLp.toLp 2 ![Real.cos t ^ 3 - lam t * Real.cos (t - τ),
        Real.sin t ^ 3 + lam t * Real.sin (t - τ)]) ∧
      (IsTCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ lam ↔
        ContDiffOn ℝ ∞ lam (Ico 0 (2 * Real.pi)) ∧
          ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
            3 * Real.cos t * Real.sin t +
              derivWithin lam (Ico 0 (2 * Real.pi)) t * Real.cos τ +
              lam t * Real.sin τ = 0) := by
  obtain ⟨_, _, _, hL, hβ⟩ := isLegendreCurveOn_astroidCurve
  refine ⟨fun t ↦ ext_coords (by simp [Real.cos_sub]; ring) ?_, ?_⟩
  · rw [tCurve_apply, Real.sin_sub]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, astroidCurve_apply_one,
      legendreMu_apply_one, astroidNormal_apply_zero, astroidNormal_apply_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring
  · rw [isTCurveParamOn_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
    rw [hβ t ht, hL t ht]; ring_nf

/-- **$T[0]$ of the astroid on `[0, 2π)`**: $\lambda(t) = (3\cos 2t) / 4 + c$ and
$T[0](\gamma, \nu)(t) =
(-\cos^3 t / 2 + 3\cos t / 4 - c\cos t,\, -\sin^3 t / 2 + 3\sin t / 4 + c\sin t)$. -/
theorem astroid_tCurve_zero (c : ℝ) :
    (∀ lam : ℝ → ℝ, IsTCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal 0 lam ↔
      ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = 3 * Real.cos (2 * t) / 4 + c₀) ∧
      ∀ t : ℝ, tCurve astroidCurve astroidNormal 0
        (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) t =
        WithLp.toLp 2 ![-(Real.cos t ^ 3 / 2) + 3 * Real.cos t / 4 - c * Real.cos t,
          -(Real.sin t ^ 3 / 2) + 3 * Real.sin t / 4 + c * Real.sin t] := by
  have hP_s : ContDiff ℝ ∞ (fun t ↦ 3 * Real.cos (2 * t) / 4) :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 4
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) 0 hP_s
      hasDerivAt_three_cos_two_mul_div_four
    simp only [zero_mul, sub_zero, Real.exp_zero, mul_one] at hode_iff
    rw [(astroid_tCurve_general 0 lam).2, ← hode_iff]
    simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [(astroid_tCurve_general 0 (fun s ↦ 3 * Real.cos (2 * s) / 4 + c)).1 t, sub_zero]
    refine ext_coords (by simp [Real.cos_two_mul]; ring) ?_
    simp [Real.cos_two_mul']
    linear_combination (3 / 4) * Real.sin t * Real.cos_sq_add_sin_sq t

/-- **$T[-\pi / 2]$ of the astroid on `[0, 2π)`**: $\lambda(t) = 3\cos t\sin t$ and
$T[-\pi / 2](\gamma, \nu)(t) = (\cos^3 t + 3\cos t\sin^2 t,\, \sin^3 t + 3\cos^2 t\sin t)$. -/
theorem astroid_tCurve_neg_pi_div_two :
    (∀ lam : ℝ → ℝ,
      IsTCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal (-(Real.pi / 2)) lam ↔
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), lam t = 3 * Real.cos t * Real.sin t) ∧
      ∀ t : ℝ, tCurve astroidCurve astroidNormal (-(Real.pi / 2))
        (fun s ↦ 3 * Real.cos s * Real.sin s) t =
        WithLp.toLp 2 ![Real.cos t ^ 3 + 3 * Real.cos t * Real.sin t ^ 2,
          Real.sin t ^ 3 + 3 * Real.cos t ^ 2 * Real.sin t] := by
  have hlam_s : ContDiff ℝ ∞ (fun t ↦ 3 * Real.cos t * Real.sin t) :=
    (contDiff_const.mul Real.contDiff_cos).mul Real.contDiff_sin
  refine ⟨fun lam ↦ ?_, fun t ↦ ?_⟩
  · rw [(astroid_tCurve_general (-(Real.pi / 2)) lam).2]
    simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero, Real.sin_neg,
      Real.sin_pi_div_two, mul_neg, mul_one]
    exact ⟨fun ⟨_, h⟩ t ht ↦ by linarith [h t ht],
      fun heq ↦ ⟨hlam_s.contDiffOn.congr heq, fun t ht ↦ by rw [heq t ht]; ring⟩⟩
  · rw [(astroid_tCurve_general (-(Real.pi / 2)) (fun s ↦ 3 * Real.cos s * Real.sin s)).1 t,
      sub_neg_eq_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ext_coords (by simp; ring) (by simp; ring)

/-- **Evolute and involute identifications for $N$ and $T$ of the astroid**: on `[0, 2π)`,
$N[0](\gamma, \nu)$ and $T[-\pi / 2](\gamma, \nu)$ are evolutes (`(0, π / 2)`-Legendre mates) of
`(astroidCurve, astroidNormal)`, while $N[\pi / 2](\gamma, \nu)$ and $T[0](\gamma, \nu)$ are
involutes (`(π / 2, 0)`-Legendre mates) of `(astroidCurve, astroidNormal)`. -/
theorem astroid_nCurve_tCurve_evolute_involute (c : ℝ) :
    AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
      (nCurve astroidCurve astroidNormal 0 (fun s ↦ 3 * Real.cos s * Real.sin s))
      (nCurveNormal astroidNormal) 0 (fun _ ↦ Real.pi / 2)
      (fun s ↦ 3 * Real.cos s * Real.sin s) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
        (tCurve astroidCurve astroidNormal (-(Real.pi / 2))
          (fun s ↦ 3 * Real.cos s * Real.sin s))
        (-tCurveNormal astroidNormal) 0 (fun _ ↦ Real.pi / 2)
        (fun s ↦ 3 * Real.cos s * Real.sin s) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
        (nCurve astroidCurve astroidNormal (Real.pi / 2)
          (fun s ↦ 3 * Real.cos (2 * s) / 4 + c))
        (-nCurveNormal astroidNormal) (fun _ ↦ Real.pi / 2) 0
        (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) ∧
      AreAngleLegendreMatesWithOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal
        (tCurve astroidCurve astroidNormal 0 (fun s ↦ 3 * Real.cos (2 * s) / 4 + c))
        (tCurveNormal astroidNormal) (fun _ ↦ Real.pi / 2) 0
        (fun s ↦ 3 * Real.cos (2 * s) / 4 + c) := by
  obtain ⟨_, _, hEvNorm, hEvMate⟩ := astroid_evolute
  obtain ⟨_, _, hInvNorm, hInvMate⟩ := astroid_involute c
  have hn0 := funext astroid_nCurve_zero.2
  have ht_neg := funext astroid_tCurve_neg_pi_div_two.2
  have hn_pi2 := funext (astroid_nCurve_pi_div_two c).2
  have ht0 := funext (astroid_tCurve_zero c).2
  have hnn_neg : -nCurveNormal astroidNormal =
      fun t ↦ WithLp.toLp 2 ![-Real.cos t, Real.sin t] :=
    funext fun _ ↦ ext_coords (by simp) (by simp)
  have hnn : nCurveNormal astroidNormal = fun t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t] :=
    funext fun t ↦ (hEvNorm t).2
  have htn_neg : -tCurveNormal astroidNormal =
      fun t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t] := funext fun t ↦ (hEvNorm t).2
  have htn : tCurveNormal astroidNormal =
      fun t ↦ WithLp.toLp 2 ![-Real.cos t, Real.sin t] := funext fun t ↦ (hInvNorm t).2
  rw [hn0, ht_neg, hn_pi2, ht0, hnn_neg, hnn, htn_neg, htn]
  exact ⟨hEvMate, hEvMate, hInvMate, hInvMate⟩

/-- **$T[\tau]$ of the astroid when $\cos\tau \neq 0$ (repaired exponential factor)**: the
denominator $\sin^2\tau + 4\cos^2\tau$ is strictly positive, the parameter functions on `[0, 2π)`
are $\lambda(t) = -\frac{3(\sin 2t\sin\tau - 2\cos 2t\cos\tau)}{2(\sin^2\tau + 4\cos^2\tau)} +
c e^{-(\tan\tau) t}$, and $T[\tau](\gamma, \nu)(t)$ has the explicit coordinate expansion with
exponential factor $e^{-(\tan\tau) t}$. -/
theorem astroid_tCurve_of_cos_ne_zero (c : ℝ) {τ : ℝ} (hτ : Real.cos τ ≠ 0) :
    0 < Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2 ∧
      (∀ lam : ℝ → ℝ, IsTCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ lam ↔
        ∃ c₀ : ℝ, ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
          lam t = -(3 * (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
              (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) +
            c₀ * Real.exp (-Real.tan τ * t)) ∧
      ∀ t : ℝ, tCurve astroidCurve astroidNormal τ
        (fun s ↦ -(3 * (Real.sin (2 * s) * Real.sin τ - 2 * Real.cos (2 * s) * Real.cos τ) /
            (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) +
          c * Real.exp (-Real.tan τ * s)) t =
        WithLp.toLp 2
          ![Real.cos t ^ 3 +
              3 * (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
                  (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)) * Real.cos (t - τ) -
              c * Real.exp (-Real.tan τ * t) * Real.cos (t - τ),
            Real.sin t ^ 3 -
              3 * (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
                  (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)) * Real.sin (t - τ) +
              c * Real.exp (-Real.tan τ * t) * Real.sin (t - τ)] := by
  have hden_pos : 0 < Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2 := by
    have := sq_pos_of_ne_zero hτ; positivity
  refine ⟨hden_pos, fun lam ↦ ?_, fun t ↦ ?_⟩
  · have hode_iff := linear_ode_Ico_two_pi_iff (lam := lam) (-Real.tan τ)
      (contDiff_astroid_tau_particular 3 τ) (hasDerivAt_astroid_tau_particular 3 τ)
    rw [(astroid_tCurve_general τ lam).2, ← hode_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
    have hP_rhs : -(3 * (2 * Real.cos (2 * t) * Real.sin τ + 4 * Real.sin (2 * t) * Real.cos τ) /
        (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) - -Real.tan τ *
        -(3 * (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
        (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) =
        -3 * Real.cos t * Real.sin t / Real.cos τ := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
      field_simp [hτ, hden_pos.ne']; ring
    rw [hP_rhs, Real.tan_eq_sin_div_cos]
    constructor <;> intro h <;> (field_simp [hτ] at h ⊢; linarith)
  · rw [(astroid_tCurve_general τ _).1 t]
    exact ext_coords (by simp; ring) (by simp; ring)

/-- **Counterexample to the printed $e^{-\tan\tau}$ exponent in $T[\tau]$ of the astroid**: at
$c = 1$, $\tau = \pi / 4$ ($\cos(\pi / 4) \neq 0$), and $t = 0 \in [0, 2\pi)$, the parameter
$\lambda(t) = -\frac{3(\sin 2t\sin\tau - 2\cos 2t\cos\tau)}{2(\sin^2\tau + 4\cos^2\tau)} +
e^{-(\tan\tau) t}$ satisfies `IsTCurveParamOn`, yet `tCurve` at $t = 0$ disagrees with the literal
expression in which $e^{-(\tan\tau) t}$ is replaced by $e^{-\tan\tau}$. -/
theorem astroid_tCurve_printed_exponent_counterexample :
    let τ : ℝ := Real.pi / 4
    let c : ℝ := 1
    let t : ℝ := 0
    let lam : ℝ → ℝ := fun s ↦
      -(3 * (Real.sin (2 * s) * Real.sin τ - 2 * Real.cos (2 * s) * Real.cos τ) /
          (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2))) +
        c * Real.exp (-Real.tan τ * s)
    Real.cos τ ≠ 0 ∧ t ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      IsTCurveParamOn (Ico 0 (2 * Real.pi)) astroidCurve astroidNormal τ lam ∧
      tCurve astroidCurve astroidNormal τ lam t ≠
        WithLp.toLp 2
          ![Real.cos t ^ 3 +
              3 * (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
                  (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)) * Real.cos (t - τ) -
              c * Real.exp (-Real.tan τ) * Real.cos (t - τ),
            Real.sin t ^ 3 -
              3 * (Real.sin (2 * t) * Real.sin τ - 2 * Real.cos (2 * t) * Real.cos τ) /
                  (2 * (Real.sin τ ^ 2 + 4 * Real.cos τ ^ 2)) * Real.sin (t - τ) +
              c * Real.exp (-Real.tan τ) * Real.sin (t - τ)] := by
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hcos_ne : Real.cos (Real.pi / 4) ≠ 0 := hcos_pos.ne'
  have ht_mem : (0 : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  obtain ⟨_, hiff, hcurve⟩ := astroid_tCurve_of_cos_ne_zero 1 hcos_ne
  refine ⟨hcos_ne, ht_mem, (hiff _).mpr ⟨1, fun _ _ ↦ rfl⟩, fun hEq ↦ ?_⟩
  have h0 := congrArg (fun v : ℝ² ↦ v 0) ((hcurve 0).symm.trans hEq)
  simp only [Matrix.cons_val_zero, zero_sub, Real.cos_neg, mul_zero, Real.exp_zero, one_mul] at h0
  have hdiff : (1 - Real.exp (-Real.tan (Real.pi / 4))) * Real.cos (Real.pi / 4) = 0 := by
    linarith
  have hexp_eq : Real.exp (-Real.tan (Real.pi / 4)) = Real.exp 0 := by
    rw [Real.exp_zero]; linarith [(mul_eq_zero.mp hdiff).resolve_right hcos_ne]
  have htan_zero : -Real.tan (Real.pi / 4) = 0 := Real.exp_injective hexp_eq
  rw [Real.tan_pi_div_four] at htan_zero
  norm_num at htan_zero

/-- Every vertex $t_0 = k\pi / 2$ ($k \in \mathbb{Z}$) of the planar astroid `astroidCurve`
(including $0, \pi / 2, \pi, 3\pi / 2 \in [0, 2\pi)$) is a $(2, 3)$-cusp ($3/2$-cusp). -/
theorem isThreeTwoCusp_astroidCurve (k : ℤ) :
    IsCuspTypeAt 2 3 astroidCurve ((k : ℝ) * (Real.pi / 2)) := by
  let t₀ : ℝ := (k : ℝ) * (Real.pi / 2)
  have hd_γ : ∀ t : ℝ, derivWithin astroidCurve univ t =
      (3 * Real.cos t * Real.sin t) • legendreMu astroidNormal t :=
    fun t ↦ by rw [derivWithin_univ, (hasDerivAt_astroidCurve t).deriv]
  have hd_ν : ∀ t : ℝ, derivWithin astroidNormal univ t = (-1 : ℝ) • legendreMu astroidNormal t :=
    fun t ↦ by rw [derivWithin_univ, (hasDerivAt_astroidNormal t).deriv]
  have hleg : IsLegendreCurveOn univ astroidCurve astroidNormal :=
    (isLegendreCurveOn_iff _ _ _).mpr
      ⟨contDiff_astroidCurve.contDiffOn, contDiff_astroidNormal.contDiffOn,
        fun t _ ↦ norm_astroidNormal t,
        fun t _ ↦ by rw [hd_γ t, real_inner_smul_left, inner_legendreMu_self, mul_zero]⟩
  have hβ : legendreBeta univ astroidCurve astroidNormal =
      fun t ↦ (3 / 2 : ℝ) * Real.sin (2 * t) := by
    ext t; rw [legendreBeta_def, hd_γ t, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_legendreMu, norm_astroidNormal, one_pow, mul_one, Real.sin_two_mul]; ring
  have hL : legendreL univ astroidNormal t₀ = -1 := by
    rw [legendreL_def, hd_ν t₀, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_legendreMu, norm_astroidNormal, one_pow, mul_one]
  rw [isThreeTwoCusp_iff hleg (by simp : t₀ ∈ interior (univ : Set ℝ)), hβ, hL]
  have h2t₀ : 2 * t₀ = (k : ℝ) * Real.pi := by dsimp [t₀]; ring
  have hdβ : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.sin (2 * t))
      (3 * Real.cos ((k : ℝ) * Real.pi)) t₀ := by
    have h_lin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 t₀ := by
      simpa using (hasDerivAt_id' t₀).const_mul (2 : ℝ)
    exact (((Real.hasDerivAt_sin (2 * t₀)).comp t₀ h_lin).const_mul
      (3 / 2 : ℝ)).congr_deriv (by rw [h2t₀]; ring)
  refine ⟨by dsimp only; rw [h2t₀, Real.sin_int_mul_pi, mul_zero], ?_, by norm_num⟩
  rw [derivWithin_univ, hdβ.deriv]
  have hcos_sq : Real.cos ((k : ℝ) * Real.pi) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi] at h; linarith
  exact mul_ne_zero (by norm_num) fun hc ↦ by simp [hc] at hcos_sq

end Papers.arxiv_2604_07905
