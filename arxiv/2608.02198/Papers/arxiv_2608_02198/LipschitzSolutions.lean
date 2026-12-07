/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Interior Lipschitz Estimates for Viscosity Solutions (`arXiv:2608.02198`)

A priori interior Lipschitz estimates via the Ishii–Lions variable-doubling method for viscosity
solutions of $-F(D^2 u) + b |Du|^p + \gamma u = f(x)$ on $B_2(0)$, with constants depending only
on $\gamma \|u\|_\infty, p, a, b, \|f\|_\infty$, and the Lipschitz constant of $f$, together with
the ordered-eigenvalue specialization and ball rescaling corollary.

## Main declarations

* `blowUpCutoffConst`, `blowUpCutoff`, `exists_blowUpCutoff`: radial $C^2$ blow-up cutoff on
  $B_1(0)$ with $g \equiv 1$ on $B_{1/2}(0)$, $g \ge 1$, $g(x) \to +\infty$ as $|x| \to 1^-$,
  $|Dg| \le C g^p$, and $\|D^2 g\| \le C g^{2p - 1}$ for dimension-independent $C = C(p) > 0$.
* `lipschitzEstConst`, `solution_lipschitz_estimate_general`: interior Lipschitz estimate on
  $B_{1/2}(0)$ for solutions of `generalOp F b p γ f` on $B_2(0)$ with `IsAdmissibleOperator a F`.
* `solution_lipschitz_estimate`: specialization to `scaledEigOp i a b p γ f`.
* `localLipschitzEstConst`, `solution_local_equiLipschitz_ball`: rescaled interior
  equi-Lipschitz estimate on $B_{r/2}(x_0)$ for solutions of `eigOp i p γ f` on $B_{2r}(x_0)$.

## Source correspondence & formalization notes

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`),
Section 2.3 (Eqs. (2.17)–(2.21), and Section 1 Eqs. (1.7)–(1.9)).
In the concluding formula for $L_0$ in the proof of Proposition 2.7,
the exponents $1/p$ and $1/(p-1)$ on the middle two terms are transposed relative to Eqs. (2.32)
and (2.34) earlier in the same proof; `lipschitzEstConst` uses the proved exponents.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient InnerProductSpace

/-! ### Section 1: Explicit Radial $C^2$ Blow-Up Cutoff on $B_1(0)$ -/

section BlowUpCutoff

/-- Dimension-independent constant $C(p) > 0$ for the gradient and Hessian bounds of the explicit
radial $C^2$ blow-up cutoff on $B_1(0)$. -/
def blowUpCutoffConst (p : ℝ) : ℝ :=
  let q := 1 / (p - 1)
  (18 + 40 * q + 16 * q * (q + 1)) * max (4 ^ q) (64 ^ (2 * p - 1))

/-- Unfolding equality for `blowUpCutoffConst`. -/
theorem blowUpCutoffConst_def (p : ℝ) :
    blowUpCutoffConst p =
      let q := 1 / (p - 1)
      (18 + 40 * q + 16 * q * (q + 1)) * max (4 ^ q) (64 ^ (2 * p - 1)) := by
  rw [blowUpCutoffConst]

/-- Positivity of `blowUpCutoffConst p` for $p > 1$. -/
theorem blowUpCutoffConst_pos {p : ℝ} (hp : 1 < p) : 0 < blowUpCutoffConst p := by
  rw [blowUpCutoffConst_def]; have : 0 < 1 / (p - 1) := by positivity
  exact mul_pos (by positivity)
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _))

private def cutoffPoly (q r : ℝ) : ℝ := (r - 1 / 2) ^ 3 * (1 - r) ^ (-q)
private def cutoffPolyDeriv (q r : ℝ) : ℝ :=
  3 * (r - 1 / 2) ^ 2 * (1 - r) ^ (-q) + q * (r - 1 / 2) ^ 3 * (1 - r) ^ (-q - 1)
private def cutoffPolyDeriv2 (q r : ℝ) : ℝ :=
  6 * (r - 1 / 2) * (1 - r) ^ (-q) + 6 * q * (r - 1 / 2) ^ 2 * (1 - r) ^ (-q - 1) +
    q * (q + 1) * (r - 1 / 2) ^ 3 * (1 - r) ^ (-q - 2)
private def cutoffProfile (p r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 1 else 1 + cutoffPoly (1 / (p - 1)) r
private def cutoffProfileDeriv (p r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 0 else cutoffPolyDeriv (1 / (p - 1)) r
private def cutoffProfileDeriv2 (p r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 0 else cutoffPolyDeriv2 (1 / (p - 1)) r

private lemma hasDerivAt_one_sub_rpow {c r : ℝ} (hr : r < 1) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ c) (-c * (1 - r) ^ (c - 1)) r := by
  convert ((by simpa using (hasDerivAt_id' r).const_sub (1 : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r).rpow_const (Or.inl (sub_pos.mpr hr).ne') (p := c))
    using 1; ring
private lemma hasDerivAt_cutoffPoly {q r : ℝ} (hr : r < 1) :
    HasDerivAt (cutoffPoly q) (cutoffPolyDeriv q r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3) (3 * (r - 1 / 2) ^ 2) r := by
    convert ((hasDerivAt_id' r).sub_const (1 / 2 : ℝ)).fun_pow 3 using 1; norm_num
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (-q)) (q * (1 - r) ^ (-q - 1)) r := by
    convert hasDerivAt_one_sub_rpow (c := -q) hr using 1; ring
  change HasDerivAt (fun s ↦ (s - 1 / 2) ^ 3 * (1 - s) ^ (-q)) _ r
  convert h1.fun_mul h2 using 1; unfold cutoffPolyDeriv; ring
private lemma hasDerivAt_cutoffPolyDeriv {q r : ℝ} (hr : r < 1) :
    HasDerivAt (cutoffPolyDeriv q) (cutoffPolyDeriv2 q r) r := by
  have hd := (hasDerivAt_id' r).sub_const (1 / 2 : ℝ)
  have h1a : HasDerivAt (fun s : ℝ ↦ 3 * (s - 1 / 2) ^ 2) (6 * (r - 1 / 2)) r := by
    convert (hd.fun_pow 2).const_mul (3 : ℝ) using 1; ring
  have h1b : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (-q)) (q * (1 - r) ^ (-q - 1)) r := by
    convert hasDerivAt_one_sub_rpow (c := -q) hr using 1; ring
  have h2a : HasDerivAt (fun s : ℝ ↦ q * (s - 1 / 2) ^ 3) (3 * q * (r - 1 / 2) ^ 2) r := by
    convert (hd.fun_pow 3).const_mul q using 1; ring
  have h2b : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (-q - 1)) ((q + 1) * (1 - r) ^ (-q - 2)) r := by
    convert hasDerivAt_one_sub_rpow (c := -q - 1) hr using 1; ring_nf
  change HasDerivAt (fun s ↦ 3 * (s - 1 / 2) ^ 2 * (1 - s) ^ (-q) +
    q * (s - 1 / 2) ^ 3 * (1 - s) ^ (-q - 1)) _ r
  convert (h1a.fun_mul h1b).fun_add (h2a.fun_mul h2b) using 1; unfold cutoffPolyDeriv2; ring
private lemma hasDerivAt_piecewise_half {c : ℝ} {g g' : ℝ → ℝ} {r : ℝ}
    (hg : HasDerivAt g (g' r) r) (hg0 : g (1 / 2) = c) (hg'0 : g' (1 / 2) = 0) :
    HasDerivAt (fun s ↦ if s ≤ 1 / 2 then c else g s) (if r ≤ 1 / 2 then 0 else g' r) r := by
  rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]; exact (hasDerivAt_const r c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hs ↦ ite_eq_left (le_of_lt hs))
  · rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun s ↦ if s ≤ 1 / 2 then c else g s) 0 (Iic (1 / 2)) (1 / 2) :=
      (hasDerivWithinAt_const (1 / 2 : ℝ) (Iic (1 / 2)) c).congr
        (fun _ hs ↦ ite_eq_left (Set.mem_Iic.mp hs)) (ite_eq_left le_rfl)
    have hr' : HasDerivWithinAt (fun s ↦ if s ≤ 1 / 2 then c else g s) 0 (Ici (1 / 2)) (1 / 2) :=
      (hg'0 ▸ hg).hasDerivWithinAt.congr (fun _ hs ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hgt
        · rw [ite_eq_left le_rfl, hg0]
        · exact ite_eq_right (not_le.mpr hgt)) (by rw [ite_eq_left le_rfl, hg0])
    have hu := hl.union hr'; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [ite_eq_right (not_le.mpr hgt)]; exact hg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hs ↦ ite_eq_right (not_le.mpr hs))
private lemma hasDerivAt_cutoffProfile {p r : ℝ} (hr : r < 1) :
    HasDerivAt (cutoffProfile p) (cutoffProfileDeriv p r) r :=
  hasDerivAt_piecewise_half (c := 1) (g := fun s ↦ 1 + cutoffPoly (1 / (p - 1)) s)
    (g' := cutoffPolyDeriv (1 / (p - 1))) ((hasDerivAt_cutoffPoly hr).const_add 1)
    (by unfold cutoffPoly; ring) (by unfold cutoffPolyDeriv; ring)
private lemma hasDerivAt_cutoffProfileDeriv {p r : ℝ} (hr : r < 1) :
    HasDerivAt (cutoffProfileDeriv p) (cutoffProfileDeriv2 p r) r :=
  hasDerivAt_piecewise_half (c := 0) (g := cutoffPolyDeriv (1 / (p - 1)))
    (g' := cutoffPolyDeriv2 (1 / (p - 1))) (hasDerivAt_cutoffPolyDeriv hr)
    (by unfold cutoffPolyDeriv; ring) (by unfold cutoffPolyDeriv2; ring)
private lemma deriv_deriv_cutoffProfile {p r : ℝ} (hr : r < 1) :
    deriv (deriv (cutoffProfile p)) r = cutoffProfileDeriv2 p r := by
  have hev : deriv (cutoffProfile p) =ᶠ[𝓝 r] cutoffProfileDeriv p :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hr)
      fun _ hs ↦ (hasDerivAt_cutoffProfile hs).deriv
  rw [hev.deriv_eq, (hasDerivAt_cutoffProfileDeriv hr).deriv]
private lemma continuousOn_cutoffProfileDeriv2 (p : ℝ) :
    ContinuousOn (cutoffProfileDeriv2 p) (Iio 1) := fun r hr ↦ by
  have hpoly : ContinuousAt (cutoffPolyDeriv2 (1 / (p - 1))) r := by
    have hrp : ∀ c : ℝ, ContinuousAt (fun s : ℝ ↦ (1 - s) ^ c) r := fun c ↦
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr hr).ne')
    have hd : ContinuousAt (fun s : ℝ ↦ s - 1 / 2) r := continuousAt_id.sub continuousAt_const
    exact (((continuousAt_const.mul hd).mul (hrp _)).add
      ((continuousAt_const.mul (hd.pow 2)).mul (hrp _))).add
      ((continuousAt_const.mul (hd.pow 3)).mul (hrp _))
  have hzero : cutoffPolyDeriv2 (1 / (p - 1)) (1 / 2) = 0 := by unfold cutoffPolyDeriv2; ring
  rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
  · exact ((continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hlt)
      fun _ hs ↦ by rw [cutoffProfileDeriv2, ite_eq_left (le_of_lt hs)])).continuousWithinAt
  · have hl : ContinuousWithinAt (cutoffProfileDeriv2 p) (Iic (1 / 2)) (1 / 2) :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun _ hs ↦ by rw [cutoffProfileDeriv2, ite_eq_left (Set.mem_Iic.mp hs)])
        (by rw [cutoffProfileDeriv2, ite_eq_left le_rfl])
    have hr' : ContinuousWithinAt (cutoffProfileDeriv2 p) (Ici (1 / 2)) (1 / 2) :=
      hpoly.continuousWithinAt.congr (fun _ hs ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hgt
        · rw [cutoffProfileDeriv2, ite_eq_left le_rfl, hzero]
        · rw [cutoffProfileDeriv2, ite_eq_right (not_le.mpr hgt)])
        (by rw [cutoffProfileDeriv2, ite_eq_left le_rfl, hzero])
    have hu := hl.union hr'; rw [Iic_union_Ici, continuousWithinAt_univ] at hu
    exact hu.continuousWithinAt
  · exact (hpoly.congr (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hs ↦ by
      rw [cutoffProfileDeriv2, ite_eq_right (not_le.mpr hs)])).continuousWithinAt
private lemma contDiffOn_cutoffProfile (p : ℝ) : ContDiffOn ℝ 2 (cutoffProfile p) (Iio 1) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Iio.uniqueDiffOn]
  refine ⟨fun _ hr ↦ (hasDerivAt_cutoffProfile hr).differentiableAt.differentiableWithinAt,
    by simp, ContDiffOn.congr ?_ fun _ hr ↦ by
      rw [derivWithin_of_isOpen isOpen_Iio hr, (hasDerivAt_cutoffProfile hr).deriv]⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Iio.uniqueDiffOn]
  exact ⟨fun _ hr ↦ (hasDerivAt_cutoffProfileDeriv hr).differentiableAt.differentiableWithinAt,
    by simp, (contDiffOn_zero.mpr (continuousOn_cutoffProfileDeriv2 p)).congr fun _ hr ↦ by
      rw [derivWithin_of_isOpen isOpen_Iio hr, (hasDerivAt_cutoffProfileDeriv hr).deriv]⟩
private lemma one_le_cutoffProfile {p r : ℝ} (hr : r < 1) : 1 ≤ cutoffProfile p r := by
  by_cases h : r ≤ 1 / 2
  · rw [cutoffProfile, ite_eq_left h]
  · rw [cutoffProfile, ite_eq_right h, cutoffPoly]
    linarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ r - 1 / 2) 3)
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 - r) (-(1 / (p - 1))))]

private lemma cutoffProfile_deriv_bounds {p r : ℝ} (hp : 1 < p) (hr1 : 1 / 2 < r) (hr2 : r < 1) :
    0 ≤ cutoffProfileDeriv p r ∧ 0 ≤ cutoffProfileDeriv2 p r ∧
      cutoffProfileDeriv p r ≤ blowUpCutoffConst p * (cutoffProfile p r) ^ p ∧
      2 * (cutoffProfileDeriv p r / r) + cutoffProfileDeriv2 p r ≤
        blowUpCutoffConst p * (cutoffProfile p r) ^ (2 * p - 1) := by
  set q : ℝ := 1 / (p - 1); set t : ℝ := r - 1 / 2; set s : ℝ := 1 - r
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 < q := by positivity
  have ht0 : 0 < t := sub_pos.mpr hr1; have hs0 : 0 < s := sub_pos.mpr hr2
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hG1 := one_le_cutoffProfile (p := p) hr2; have hnr := not_le.mpr hr1
  have hG_eq : cutoffProfile p r = 1 + t ^ 3 * s ^ (-q) := by
    rw [cutoffProfile, ite_eq_right hnr, cutoffPoly]
  have hD1_eq : cutoffProfileDeriv p r = 3 * t ^ 2 * s ^ (-q) + q * t ^ 3 * s ^ (-q - 1) := by
    rw [cutoffProfileDeriv, ite_eq_right hnr, cutoffPolyDeriv]
  have hD2_eq : cutoffProfileDeriv2 p r = 6 * t * s ^ (-q) + 6 * q * t ^ 2 * s ^ (-q - 1) +
      q * (q + 1) * t ^ 3 * s ^ (-q - 2) := by
    rw [cutoffProfileDeriv2, ite_eq_right hnr, cutoffPolyDeriv2]
  have hs0_nn := Real.rpow_nonneg hs0.le (-q); have hs1_nn := Real.rpow_nonneg hs0.le (-q - 1)
  have hs2_nn := Real.rpow_nonneg hs0.le (-q - 2)
  have hD1_nn : 0 ≤ cutoffProfileDeriv p r := by rw [hD1_eq]; positivity
  have hD2_nn : 0 ≤ cutoffProfileDeriv2 p r := by rw [hD2_eq]; positivity
  have hD1_ub : cutoffProfileDeriv p r ≤ 3 * s ^ (-q) + q * s ^ (-q - 1) := by
    rw [hD1_eq]; nlinarith [mul_le_of_le_one_left hs0_nn (by nlinarith : t ^ 2 ≤ 1),
      mul_le_of_le_one_left hs1_nn (by nlinarith : t ^ 3 ≤ 1)]
  have hD2_ub : cutoffProfileDeriv2 p r ≤
      6 * s ^ (-q) + 6 * q * s ^ (-q - 1) + q * (q + 1) * s ^ (-q - 2) := by
    rw [hD2_eq]; nlinarith [mul_le_of_le_one_left hs0_nn ht1,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs1_nn (by nlinarith : t ^ 2 ≤ 1)) hq.le,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs2_nn (by nlinarith : t ^ 3 ≤ 1))
        (by positivity : 0 ≤ q * (q + 1))]
  have hdiv_le : 2 * (cutoffProfileDeriv p r / r) ≤ 4 * cutoffProfileDeriv p r := by
    have hinv : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [show 2 * (cutoffProfileDeriv p r / r) = (2 * r⁻¹) * cutoffProfileDeriv p r by ring]
  set A : ℝ := 18 + 40 * q + 16 * q * (q + 1); have hA_pos : 0 < A := by positivity
  refine ⟨hD1_nn, hD2_nn, ?_⟩
  by_cases hmid : r ≤ 3 / 4
  · have hinv : s⁻¹ ≤ 4 := by rw [inv_le_comm₀ hs0 (by norm_num)]; dsimp [s]; linarith
    have hsq0 : s ^ (-q) ≤ (4 : ℝ) ^ q := by
      rw [Real.rpow_neg hs0.le, ← Real.inv_rpow hs0.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hs0.le) hinv hq.le
    have hsq1 : s ^ (-q - 1) ≤ 4 * (4 : ℝ) ^ q := by
      rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_neg_one]
      exact (mul_le_mul hsq0 hinv (inv_nonneg.mpr hs0.le) (by positivity)).trans_eq (mul_comm _ _)
    have hsq2 : s ^ (-q - 2) ≤ 16 * (4 : ℝ) ^ q := by
      rw [show -q - 2 = (-q - 1) + (-1 : ℝ) by ring, Real.rpow_add hs0, Real.rpow_neg_one]
      exact (mul_le_mul hsq1 hinv (inv_nonneg.mpr hs0.le) (by positivity)).trans_eq (by ring)
    have hsum : 4 * cutoffProfileDeriv p r + cutoffProfileDeriv2 p r ≤ blowUpCutoffConst p :=
      (by have := mul_le_mul_of_nonneg_left hsq1 hq.le
          have := mul_le_mul_of_nonneg_left hsq2 (by positivity : 0 ≤ q * (q + 1))
          dsimp [A]; linarith : _ ≤ A * (4 : ℝ) ^ q).trans (by
        rw [blowUpCutoffConst_def]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hA_pos.le)
    exact ⟨((by linarith : cutoffProfileDeriv p r ≤ _).trans hsum).trans
        (le_mul_of_one_le_right (blowUpCutoffConst_pos hp).le (Real.one_le_rpow hG1 hp0.le)),
      ((by linarith : 2 * (cutoffProfileDeriv p r / r) + cutoffProfileDeriv2 p r ≤ _).trans
        hsum).trans (le_mul_of_one_le_right (blowUpCutoffConst_pos hp).le
          (Real.one_le_rpow hG1 (by linarith)))⟩
  · push Not at hmid
    have hG_lb : (64 : ℝ)⁻¹ * s ^ (-q) ≤ cutoffProfile p r := by
      rw [hG_eq]; linarith [mul_le_mul_of_nonneg_right
        ((by norm_num : (64 : ℝ)⁻¹ = (1 / 4 : ℝ) ^ 3) ▸
          pow_le_pow_left₀ (by norm_num) (by dsimp [t]; linarith : (1 / 4 : ℝ) ≤ t) 3) hs0_nn]
    have hpow_bd : ∀ {k : ℝ}, 0 < k →
        s ^ (-q * k) ≤ (64 : ℝ) ^ k * (cutoffProfile p r) ^ k := fun {k} hk ↦ by
      have h1 := Real.rpow_le_rpow (mul_nonneg (by norm_num) hs0_nn) hG_lb hk.le
      rw [Real.mul_rpow (by norm_num) hs0_nn, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_mul hs0.le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 64) k)
      rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 64), add_neg_cancel,
        Real.rpow_zero, one_mul] at hmul
    have hsq1_le : s ^ (-q - 1) ≤ (64 : ℝ) ^ p * (cutoffProfile p r) ^ p := by
      rw [show -q - 1 = -q * p by dsimp [q]; field_simp [hp1.ne']; ring]; exact hpow_bd hp0
    have hsq2_le : s ^ (-q - 2) ≤ (64 : ℝ) ^ (2 * p - 1) * (cutoffProfile p r) ^ (2 * p - 1) := by
      rw [show -q - 2 = -q * (2 * p - 1) by dsimp [q]; field_simp [hp1.ne']; ring]
      exact hpow_bd (by linarith)
    have hsq0_1 := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith : -q - 1 ≤ -q)
    have hsq1_2 := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith : -q - 2 ≤ -q - 1)
    have hC_ge : A * (64 : ℝ) ^ (2 * p - 1) ≤ blowUpCutoffConst p := by
      rw [blowUpCutoffConst_def]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hA_pos.le
    have hD1_le : cutoffProfileDeriv p r ≤ A * s ^ (-q - 1) := by
      dsimp [A]; linarith [mul_nonneg (by positivity : 0 ≤ q * (q + 1)) hs1_nn,
        mul_nonneg hq.le hs1_nn]
    have hsum : 4 * cutoffProfileDeriv p r + cutoffProfileDeriv2 p r ≤ A * s ^ (-q - 2) := by
      dsimp [A]; linarith [hsq0_1.trans hsq1_2, mul_le_mul_of_nonneg_left hsq1_2 hq.le,
        mul_nonneg (by positivity : 0 ≤ q * (q + 1)) hs2_nn, mul_nonneg hq.le hs2_nn]
    have hA1 : A * (64 : ℝ) ^ p ≤ blowUpCutoffConst p :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        hA_pos.le).trans hC_ge
    exact ⟨(hD1_le.trans ((mul_le_mul_of_nonneg_left hsq1_le hA_pos.le).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_right hA1 (Real.rpow_nonneg (by linarith) _)),
      (((by linarith : 2 * (cutoffProfileDeriv p r / r) + cutoffProfileDeriv2 p r ≤ _).trans
        hsum).trans ((mul_le_mul_of_nonneg_left hsq2_le hA_pos.le).trans_eq (by ring))).trans
          (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (by linarith) _))⟩

/-- Explicit radial $C^2$ blow-up cutoff function
$g(x) = 1 + (\|x\| - 1/2)_+^3 (1 - \|x\|)^{-1/(p-1)}$ on $B_1(0) \subseteq \mathbb{R}^N$. -/
def blowUpCutoff {N : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ := cutoffProfile p ‖x‖

/-- Unfolding equality for `blowUpCutoff`. -/
theorem blowUpCutoff_def {N : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    blowUpCutoff p x = if ‖x‖ ≤ 1 / 2 then 1 else
      1 + (‖x‖ - 1 / 2) ^ 3 * (1 - ‖x‖) ^ (-(1 / (p - 1))) := by
  rw [blowUpCutoff, cutoffProfile, cutoffPoly]

private lemma blowUpCutoff_ev_zero {N : ℕ} (p : ℝ) :
    blowUpCutoff (N := N) p =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin N))] fun _ ↦ (1 : ℝ) :=
  Filter.eventually_of_mem (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) fun y hy ↦ by
    rw [blowUpCutoff, cutoffProfile, ite_eq_left (by simpa [mem_ball] using hy : ‖y‖ < 1 / 2).le]

/-- Existence and explicit verification of the $C^2$ radial blow-up cutoff function on $B_1(0)$
with dimension-independent constant `blowUpCutoffConst p`. -/
theorem exists_blowUpCutoff {N : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 g (ball 0 1) ∧ (∀ x ∈ ball 0 (1 / 2), g x = 1) ∧
      (∀ x ∈ ball 0 1, 1 ≤ g x) ∧
      (∀ M : ℝ, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ ball 0 1, ρ ≤ ‖x‖ → M ≤ g x) ∧
      (∀ x ∈ ball 0 1, ‖∇ g x‖ ≤ blowUpCutoffConst p * (g x) ^ p) ∧
      (∀ x ∈ ball 0 1,
        ‖TauCeti.hessianOperator g x‖ ≤ blowUpCutoffConst p * (g x) ^ (2 * p - 1)) := by
  have hrad : blowUpCutoff (N := N) p = fun z ↦ cutoffProfile p ‖z - 0‖ :=
    funext fun z ↦ by simp [blowUpCutoff]
  have hCpos := blowUpCutoffConst_pos hp
  refine ⟨blowUpCutoff p, fun x hx ↦ ?_, fun x hx ↦ by
      rw [blowUpCutoff, cutoffProfile,
        ite_eq_left (by simpa [mem_ball] using hx : ‖x‖ < 1 / 2).le],
    fun x hx ↦ one_le_cutoffProfile (by simpa [mem_ball] using hx), fun M ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0
      exact (contDiffAt_const.congr_of_eventuallyEq (blowUpCutoff_ev_zero p)).contDiffWithinAt
    · rw [hrad]; exact (Viscosity.contDiffAt_radial hx0 ((contDiffOn_cutoffProfile p).contDiffAt
        (isOpen_Iio.mem_nhds (by simpa [mem_ball] using hx)))).contDiffWithinAt
  · set K : ℝ := max 1 M; have hp1 : 0 < p - 1 := by linarith
    have h64K : 0 < 64 * K := by have : (1 : ℝ) ≤ K := le_max_left _ _; positivity
    set δ : ℝ := (64 * K) ^ (-(p - 1)); have hδ_pos : 0 < δ := Real.rpow_pos_of_pos h64K _
    refine ⟨max (3 / 4) (1 - δ),
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩,
      fun x hx hρx ↦ ?_⟩
    have hxn : ‖x‖ < 1 := by simpa [mem_ball] using hx
    have hr34 : 3 / 4 ≤ ‖x‖ := le_trans (le_max_left _ _) hρx
    have hs_pos : 0 < 1 - ‖x‖ := by linarith
    have hpow_le : (1 - ‖x‖) ^ (1 / (p - 1)) ≤ (64 * K)⁻¹ := by
      have h := Real.rpow_le_rpow hs_pos.le
        (by linarith [le_trans (le_max_right _ _) hρx] : 1 - ‖x‖ ≤ δ)
        (by positivity : 0 ≤ 1 / (p - 1))
      rwa [show δ ^ (1 / (p - 1)) = (64 * K)⁻¹ by
        dsimp [δ]; rw [← Real.rpow_mul h64K.le,
          show -(p - 1) * (1 / (p - 1)) = -1 by field_simp [hp1.ne'], Real.rpow_neg_one]] at h
    have hpow_ge : 64 * K ≤ (1 - ‖x‖) ^ (-(1 / (p - 1))) := by
      rw [Real.rpow_neg hs_pos.le]
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos hs_pos _) h64K).mp hpow_le
    rw [blowUpCutoff, cutoffProfile, ite_eq_right (not_le.mpr (by linarith : 1 / 2 < ‖x‖)),
      cutoffPoly]
    have hprod : K ≤ (‖x‖ - 1 / 2) ^ 3 * (1 - ‖x‖) ^ (-(1 / (p - 1))) :=
      (show K = (1 / 64 : ℝ) * (64 * K) by ring) ▸ mul_le_mul
        ((by norm_num : (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ 3) ▸
          pow_le_pow_left₀ (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ ‖x‖ - 1 / 2) 3)
        hpow_ge h64K.le (pow_nonneg (by linarith) 3)
    linarith [le_max_right (1 : ℝ) M]
  · have hxn : ‖x‖ < 1 := by simpa [mem_ball] using hx
    have hG1 : 1 ≤ blowUpCutoff p x := one_le_cutoffProfile hxn
    by_cases hx0 : x = 0
    · subst hx0; rw [gradient, (blowUpCutoff_ev_zero p).fderiv_eq, fderiv_const_apply, map_zero,
        norm_zero]; exact mul_nonneg hCpos.le (Real.rpow_nonneg (by linarith) _)
    · conv_lhs => rw [hrad]
      rw [Viscosity.norm_gradient_radial hx0
        (hasDerivAt_cutoffProfile (by simpa using hxn)).differentiableAt,
        (hasDerivAt_cutoffProfile (by simpa using hxn)).deriv, sub_zero]
      by_cases hle : ‖x‖ ≤ 1 / 2
      · rw [cutoffProfileDeriv, ite_eq_left hle, abs_zero]
        exact mul_nonneg hCpos.le (Real.rpow_nonneg (by linarith) _)
      · obtain ⟨hd1_nn, _, hd1_le, _⟩ := cutoffProfile_deriv_bounds hp (not_le.mp hle) hxn
        rwa [abs_of_nonneg hd1_nn]
  · have hxn : ‖x‖ < 1 := by simpa [mem_ball] using hx
    have hG1 : 1 ≤ blowUpCutoff p x := one_le_cutoffProfile hxn
    by_cases hx0 : x = 0
    · subst hx0
      have hgrad : ∇ (blowUpCutoff (N := N) p) =ᶠ[𝓝 0] fun _ ↦ 0 :=
        (blowUpCutoff_ev_zero p).eventuallyEq_nhds.mono fun y hy ↦ by
          rw [gradient, hy.fderiv_eq, fderiv_const_apply, map_zero]
      rw [← TauCeti.fderiv_gradient, hgrad.fderiv_eq, fderiv_const_apply, norm_zero]
      exact mul_nonneg hCpos.le (Real.rpow_nonneg (by linarith) _)
    · conv_lhs => rw [hrad]
      rw [Viscosity.hessianOperator_radial hx0 ((contDiffOn_cutoffProfile p).contDiffAt
        (isOpen_Iio.mem_nhds (by simpa using hxn))), sub_zero,
        (hasDerivAt_cutoffProfile hxn).deriv, deriv_deriv_cutoffProfile hxn]
      by_cases hle : ‖x‖ ≤ 1 / 2
      · rw [cutoffProfileDeriv, cutoffProfileDeriv2, ite_eq_left hle, ite_eq_left hle]
        simp only [zero_div, sub_zero, zero_smul, add_zero, norm_zero]
        exact mul_nonneg hCpos.le (Real.rpow_nonneg (by linarith) _)
      · obtain ⟨hd1_nn, hd2_nn, _, hhess_le⟩ := cutoffProfile_deriv_bounds hp (not_le.mp hle) hxn
        have hrpos : 0 < ‖x‖ := by linarith [not_le.mp hle]
        have hrank : ‖TauCeti.PDE.symmRankOne (‖x‖⁻¹ • x)‖ = 1 := by
          rw [TauCeti.PDE.norm_symmRankOne, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hrpos, inv_mul_cancel₀ hrpos.ne', one_pow]
        refine ((norm_add_le _ _).trans ?_).trans hhess_le
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hrank, mul_one,
          abs_of_nonneg (div_nonneg hd1_nn hrpos.le)]
        have h1 := mul_le_of_le_one_right (div_nonneg hd1_nn hrpos.le)
          (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)))
        have h2 : |cutoffProfileDeriv2 p ‖x‖ - cutoffProfileDeriv p ‖x‖ / ‖x‖| ≤
            cutoffProfileDeriv2 p ‖x‖ + cutoffProfileDeriv p ‖x‖ / ‖x‖ :=
          abs_le.mpr ⟨by linarith [div_nonneg hd1_nn hrpos.le],
            by linarith [div_nonneg hd1_nn hrpos.le]⟩
        linarith

end BlowUpCutoff

/-! ### Section 2: Calculus and Semijet Lemmas for the Ishii–Lions Method -/

section IshiiLionsHelpers

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private lemma abs_rpow_sub_rpow_le {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ p - y ^ p| ≤ p * (max x y) ^ (p - 1) * |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · have h := this hy hx (le_of_not_ge hle); rwa [abs_sub_comm, abs_sub_comm y x, max_comm] at h
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hlt
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)).continuousOn
      (fun t ht ↦ by
        simpa using (hasDerivAt_id' t).rpow_const (Or.inl (lt_of_le_of_lt hx ht.1).ne') (p := p))
    have hsub : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) := by
      have hne : y - x ≠ 0 := (sub_pos.mpr hlt).ne'; field_simp [hne] at hslope; linarith
    have hc_le := Real.rpow_le_rpow (lt_of_le_of_lt hx hc.1).le hc.2.le (by linarith : 0 ≤ p - 1)
    have hnn : 0 ≤ y ^ p - x ^ p := by
      rw [hsub]; exact mul_nonneg (mul_nonneg (by linarith)
        (Real.rpow_nonneg (lt_of_le_of_lt hx hc.1).le _)) (sub_pos.mpr hlt).le
    rw [max_eq_right hle, abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt),
      abs_of_nonneg hnn, hsub]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by linarith))
      (sub_pos.mpr hlt).le

private lemma hasFDerivAt_gradient_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {z₀ : E} (hφ : ContDiffAt ℝ 2 φ z₀) :
    HasFDerivAt (∇ φ) (TauCeti.hessianOperator φ z₀) z₀ := by
  have hgrad_cd : ContDiffAt ℝ 1 (∇ φ) z₀ :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.contDiff
      |>.contDiffAt.comp z₀ (hφ.fderiv_right (m := 1) (by norm_num))
  rw [← TauCeti.fderiv_gradient]; exact (hgrad_cd.differentiableAt one_ne_zero).hasFDerivAt

private lemma inner_hessianOperator_self_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {z₀ w : E} (hφ : ContDiffAt ℝ 2 φ z₀) :
    ⟪TauCeti.hessianOperator φ z₀ w, w⟫_ℝ = deriv (deriv (fun t : ℝ ↦ φ (z₀ + t • w))) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z₀ + s • w) w t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add z₀
  have hev_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ (z₀ + t • w) :=
    (((by fun_prop : Continuous fun t : ℝ ↦ z₀ + t • w).tendsto 0).trans_eq (by simp))
      ((hφ.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hderiv_ev : deriv (fun t : ℝ ↦ φ (z₀ + t • w)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ ⟪∇ φ (z₀ + t • w), w⟫_ℝ := hev_diff.mono fun t ht ↦ by
    change deriv (φ ∘ fun s ↦ z₀ + s • w) t = _
    rw [(ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv]
    exact (InnerProductSpace.toDual_symm_apply).symm
  have hcomp : HasDerivAt (fun t : ℝ ↦ ∇ φ (z₀ + t • w)) (TauCeti.hessianOperator φ z₀ w) 0 :=
    show HasDerivAt ((∇ φ) ∘ fun s ↦ z₀ + s • w) _ 0 from
      (by simpa using hasFDerivAt_gradient_of_contDiffAt hφ :
        HasFDerivAt (∇ φ) _ (z₀ + (0 : ℝ) • w)).comp_hasDerivAt 0 (hline 0)
  rw [hderiv_ev.deriv_eq, (by simpa using hcomp.inner ℝ (hasDerivAt_const (0 : ℝ) w) :
    HasDerivAt (fun t : ℝ ↦ ⟪∇ φ (z₀ + t • w), w⟫_ℝ)
      ⟪TauCeti.hessianOperator φ z₀ w, w⟫_ℝ 0).deriv]

private lemma norm_line_derivs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : u ≠ 0) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ ‖u + t • v‖) 0 ∧
      deriv (fun t : ℝ ↦ ‖u + t • v‖) 0 = ⟪u, v⟫_ℝ / ‖u‖ ∧
      deriv (deriv (fun t : ℝ ↦ ‖u + t • v‖)) 0 ≤ ‖v‖ ^ 2 / ‖u‖ := by
  let P : ℝ → ℝ := fun t ↦ ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2
  have hnorm_eq : (fun t : ℝ ↦ ‖u + t • v‖) = fun t ↦ Real.sqrt (P t) := funext fun t ↦ by
    rw [← show ‖u + t • v‖ ^ 2 = P t by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [P]; ring, Real.sqrt_sq (norm_nonneg _)]
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (2 * ⟪u, v⟫_ℝ + 2 * t * ‖v‖ ^ 2) t := fun t ↦ by
    convert ((((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const ⟪u, v⟫_ℝ).const_add
      (‖u‖ ^ 2)).fun_add (((hasDerivAt_id' t).fun_pow 2).mul_const (‖v‖ ^ 2)) using 1; ring
  have hP_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < P t :=
    (show Continuous P by dsimp [P]; fun_prop).continuousAt.eventually
      (Ioi_mem_nhds (by dsimp [P]; simp [norm_pos_iff.mpr hu]))
  have hsqrt_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s ↦ Real.sqrt (P s)) ((⟪u, v⟫_ℝ + t * ‖v‖ ^ 2) / Real.sqrt (P t)) t :=
    hP_pos_ev.mono fun t ht ↦
      (show 1 / (2 * Real.sqrt (P t)) * (2 * ⟪u, v⟫_ℝ + 2 * t * ‖v‖ ^ 2) =
          (⟪u, v⟫_ℝ + t * ‖v‖ ^ 2) / Real.sqrt (P t) by field_simp [(Real.sqrt_pos.mpr ht).ne']) ▸
        (Real.hasDerivAt_sqrt ht.ne').comp t (hP_deriv t)
  have hderiv_ev : deriv (fun t : ℝ ↦ ‖u + t • v‖) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (⟪u, v⟫_ℝ + t * ‖v‖ ^ 2) / Real.sqrt (P t) := by
    rw [hnorm_eq]; exact hsqrt_deriv.mono fun _ ht ↦ ht.deriv
  have hsqrt0 : Real.sqrt (P 0) = ‖u‖ := by dsimp [P]; simp [Real.sqrt_sq (norm_nonneg u)]
  have hd_num : HasDerivAt (fun t : ℝ ↦ ⟪u, v⟫_ℝ + t * ‖v‖ ^ 2) (‖v‖ ^ 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add ⟪u, v⟫_ℝ
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.sqrt (P t)) (⟪u, v⟫_ℝ / ‖u‖) 0 := by
    simpa [hsqrt0] using hsqrt_deriv.self_of_nhds
  refine ⟨(contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).norm ℝ (by simpa using hu),
    by simpa [hsqrt0] using hderiv_ev.self_of_nhds, ?_⟩
  rw [hderiv_ev.deriv_eq,
    (hd_num.fun_div hd_den (by rw [hsqrt0]; exact norm_ne_zero_iff.mpr hu)).deriv, hsqrt0]
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  linarith [show (‖v‖ ^ 2 * ‖u‖ - (⟪u, v⟫_ℝ + 0 * ‖v‖ ^ 2) * (⟪u, v⟫_ℝ / ‖u‖)) / ‖u‖ ^ 2 =
      ‖v‖ ^ 2 / ‖u‖ - ⟪u, v⟫_ℝ ^ 2 / ‖u‖ ^ 3 by field_simp [hnu.ne']; ring,
    show (0 : ℝ) ≤ ⟪u, v⟫_ℝ ^ 2 / ‖u‖ ^ 3 by positivity]

private lemma deriv_deriv_mul_add {f₁ f₂ f₃ : ℝ → ℝ} {c : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ 0) (hf₂ : ContDiffAt ℝ 2 f₂ 0) (hf₃ : ContDiffAt ℝ 2 f₃ 0) :
    deriv (deriv (fun t ↦ c * (f₁ t * f₂ t) + f₃ t)) 0 =
      c * (deriv (deriv f₁) 0 * f₂ 0 + 2 * deriv f₁ 0 * deriv f₂ 0 +
        f₁ 0 * deriv (deriv f₂) 0) + deriv (deriv f₃) 0 := by
  have hderiv_ev : deriv (fun t ↦ c * (f₁ t * f₂ t) + f₃ t) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ c * (deriv f₁ t * f₂ t + f₁ t * deriv f₂ t) + deriv f₃ t :=
    ((hf₁.eventually (by norm_num)).and
      ((hf₂.eventually (by norm_num)).and (hf₃.eventually (by norm_num)))).mono
        fun _ ⟨h1, h2, h3⟩ ↦
          ((((h1.differentiableAt (by norm_num)).hasDerivAt.fun_mul
            (h2.differentiableAt (by norm_num)).hasDerivAt).const_mul c).fun_add
              (h3.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hdd : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ 2 f 0 → DifferentiableAt ℝ (deriv f) 0 := fun {f} hf ↦ by
    rw [show deriv f = fun s ↦ fderiv ℝ f s 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd1 := (hdd hf₁).hasDerivAt.fun_mul (hf₂.differentiableAt (by norm_num)).hasDerivAt
  have hd2 := (hf₁.differentiableAt (by norm_num)).hasDerivAt.fun_mul (hdd hf₂).hasDerivAt
  rw [hderiv_ev.deriv_eq, (((hd1.fun_add hd2).const_mul c).fun_add (hdd hf₃).hasDerivAt).deriv]
  ring

private lemma generalOp_symm_bridge {N : ℕ} {F : (Euc N →L[ℝ] Euc N) → ℝ}
    {a b p γ Λ : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hF : IsAdmissibleOperator a F) {f u : Euc N → ℝ}
    (hf_lip : ∀ x ∈ closedBall 0 2, ∀ y ∈ closedBall 0 2, |f x - f y| ≤ Λ * ‖x - y‖)
    (hu_sol : Viscosity.IsSolutionOn (ball 0 2) (generalOp F b p γ f) u) :
    let F' := fun X : Euc N →L[ℝ] Euc N ↦ F (Viscosity.symmPart X)
    ContinuousOn (fun q : Euc N × ℝ × Euc N × (Euc N →L[ℝ] Euc N) ↦
        generalOp F' b p γ f q.1 q.2.1 q.2.2.1 q.2.2.2) (ball 0 2 ×ˢ Set.univ) ∧
      Viscosity.IsSubsolutionOn (ball 0 2) (generalOp F' b p γ f) u ∧
      Viscosity.IsSupersolutionOn (ball 0 2) (generalOp F' b p γ f) u := by
  intro F'; obtain ⟨_, _, hF_lip⟩ := (isAdmissibleOperator_iff a F).mp hF
  have hF'_cont : Continuous F' :=
    (LipschitzWith.of_dist_le_mul (K := ⟨a, ha⟩) fun X Y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      have h1 := hF_lip (Viscosity.symmPart X) (Viscosity.symmPart Y)
        (Viscosity.isSymmetric_symmPart X) (Viscosity.isSymmetric_symmPart Y)
      rw [← Viscosity.symmPart_sub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Viscosity.norm_symmPart_le _) ha)).continuous
  have hf_cont : ContinuousOn f (ball 0 2) := fun x hx ↦
    Metric.continuousWithinAt_iff.mpr fun ε hε ↦ by
      have hpos : 0 < max Λ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨ε / max Λ 1, by positivity, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
      calc |f y - f x| ≤ Λ * ‖y - x‖ :=
            hf_lip y (ball_subset_closedBall hy) x (ball_subset_closedBall hx)
        _ ≤ max Λ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ < max Λ 1 * (ε / max Λ 1) := mul_lt_mul_of_pos_left hdist hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
  have hpow : Continuous (fun v : Euc N ↦ ‖v‖ ^ p) :=
    Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hp.le
  have h1 : Continuous (fun q : Euc N × ℝ × Euc N × (Euc N →L[ℝ] Euc N) ↦
      -F' q.2.2.2 + b * ‖q.2.2.1‖ ^ p + γ * q.2.1) :=
    ((hF'_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).neg.add
      (continuous_const.mul
        (hpow.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))
  have hf_comp : ContinuousOn
      (fun q : Euc N × ℝ × Euc N × (Euc N →L[ℝ] Euc N) ↦ f q.1) (ball 0 2 ×ˢ Set.univ) :=
    hf_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1
  refine ⟨(h1.continuousOn.sub hf_comp).congr fun _ _ ↦ by simp [generalOp_apply],
    fun x hx φ hφ ht ↦ by
      simpa [generalOp_apply, F',
        Viscosity.symmPart_eq_self hφ.isSelfAdjoint_hessianOperator.isSymmetric] using
          hu_sol.1 x hx φ hφ ht,
    fun x hx φ hφ ht ↦ by
      simpa [generalOp_apply, F',
        Viscosity.symmPart_eq_self hφ.isSelfAdjoint_hessianOperator.isSymmetric] using
          hu_sol.2 x hx φ hφ ht⟩

private lemma exists_pos_doubling_pair {N : ℕ} {u : Euc N → ℝ} {L α : ℝ} (hα : 0 < α)
    {x y : Euc N} (hx : x ∈ ball 0 (1 / 2)) (hy : y ∈ ball 0 (1 / 2))
    (hgt : L * ‖x - y‖ < u x - u y) : ∃ xbar ∈ ball 0 (1 / 2), ∃ ybar ∈ ball 0 (1 / 2),
      0 < u xbar - u ybar - L * ‖xbar - ybar‖ - (α / 2) * ‖xbar - ybar‖ ^ 2 := by
  set c : ℝ := u x - u y - L * ‖x - y‖; have hc : 0 < c := sub_pos.mpr hgt
  have hxy_lt : ‖x - y‖ < 1 := by linarith [norm_sub_le x y,
    (by simpa [mem_ball] using hx : ‖x‖ < 1 / 2), (by simpa [mem_ball] using hy : ‖y‖ < 1 / 2)]
  obtain ⟨n, hn⟩ := exists_nat_gt (α / (2 * c))
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    rw [this, Nat.cast_zero] at hn; linarith [div_pos hα (mul_pos two_pos hc)]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let z : ℕ → Euc N := fun k ↦ y + ((k : ℝ) / n) • (x - y)
  have hz_mem : ∀ k ≤ n, z k ∈ ball 0 (1 / 2) := fun k hk ↦ by
    have hk1 : (k : ℝ) / n ≤ 1 := (div_le_one hnr).mpr (Nat.cast_le.mpr hk)
    rw [show z k = (1 - (k : ℝ) / n) • y + ((k : ℝ) / n) • x by
      dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact convex_ball (0 : Euc N) (1 / 2) hy hx (by linarith) (by positivity) (by ring)
  have hdiff : ∀ k : ℕ, z (k + 1) - z k = ((n : ℝ)⁻¹) • (x - y) := fun k ↦ by
    dsimp [z]; rw [add_sub_add_left_eq_sub, ← sub_smul, Nat.cast_add, Nat.cast_one, add_div,
      add_sub_cancel_left, one_div]
  have hsum : ∑ k ∈ Finset.range n, (u (z (k + 1)) - u (z k) - L * ‖z (k + 1) - z k‖) = c := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ u (z k)),
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hdiff k, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnr],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show z 0 = y by simp [z], show z n = x by simp [z, div_self hnr.ne']]
    dsimp [c]; field_simp [hnr.ne']
  have hex : ∃ k ∈ Finset.range n, c / n ≤ u (z (k + 1)) - u (z k) - L * ‖z (k + 1) - z k‖ := by
    by_contra hnot; push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn_pos.ne') hnot
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ c hnr.ne', hsum] at hlt
    exact lt_irrefl c hlt
  obtain ⟨k, hk_mem, hk_ge⟩ := hex; have hk_lt : k < n := Finset.mem_range.mp hk_mem
  refine ⟨z (k + 1), hz_mem (k + 1) hk_lt, z k, hz_mem k hk_lt.le, ?_⟩
  have hnorm_k : ‖z (k + 1) - z k‖ ≤ (n : ℝ)⁻¹ := by
    rw [hdiff k, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnr]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hnr.le) hxy_lt.le
  have hquad : (α / 2) * ‖z (k + 1) - z k‖ ^ 2 ≤ α / (2 * (n : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_k 2)
      (by positivity)).trans_eq (by rw [inv_pow]; ring)
  have hlt_c : α / (2 * (n : ℝ) ^ 2) < c / n := by
    rw [div_lt_div_iff₀ (by positivity) hnr]; nlinarith [(div_lt_iff₀ (mul_pos two_pos hc)).mp hn]
  linarith

private lemma exists_doubling_maximizer {N : ℕ} {u g : Euc N → ℝ} {L : ℝ} (hL : 1 ≤ L)
    (hu_cont : ContinuousOn u (closedBall 0 2)) (hg_cont : ContinuousOn g (ball 0 1))
    (hg_half : ∀ x ∈ ball 0 (1 / 2), g x = 1) (hg_ge : ∀ x ∈ ball 0 1, 1 ≤ g x)
    (hg_blow : ∀ M : ℝ, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ ball 0 1, ρ ≤ ‖x‖ → M ≤ g x)
    {x y : Euc N} (hx : x ∈ ball 0 (1 / 2)) (hy : y ∈ ball 0 (1 / 2))
    (hgt : L * ‖x - y‖ < u x - u y) :
    ∃ (α : ℝ) (xHat yHat : Euc N), 1 ≤ α ∧ xHat ∈ ball 0 2 ∧ yHat ∈ ball 0 1 ∧ xHat ≠ yHat ∧
      ‖xHat - yHat‖ ≤ 1 ∧ u yHat < u xHat ∧ ∀ x' ∈ closedBall 0 2, ∀ y' ∈ ball 0 1,
        u x' - u y' - (L * g y' * ‖x' - y'‖ + (α / 2) * ‖x' - y'‖ ^ 2) ≤
          u xHat - u yHat - (L * g yHat * ‖xHat - yHat‖ + (α / 2) * ‖xHat - yHat‖ ^ 2) := by
  have hK2 : IsCompact (closedBall (0 : Euc N) 2) := isCompact_closedBall 0 2
  obtain ⟨zMax, _, hzMax⟩ := hK2.exists_isMaxOn ⟨0, mem_closedBall_self (by norm_num)⟩ hu_cont.abs
  set Mu : ℝ := |u zMax|; have hMu_nn : 0 ≤ Mu := abs_nonneg _
  have hu_diff_le : ∀ z₁ ∈ closedBall 0 2, ∀ z₂ ∈ closedBall 0 2, u z₁ - u z₂ ≤ 2 * Mu :=
    fun z₁ hz₁ z₂ hz₂ ↦ by linarith [(abs_le.mp (hzMax hz₁)).2, (abs_le.mp (hzMax hz₂)).1]
  set α : ℝ := max 1 (4 * Mu + 1); have hα1 : 1 ≤ α := le_max_left _ _
  obtain ⟨xbar, hxbar, ybar, hybar, hδ0⟩ :=
    exists_pos_doubling_pair (by linarith : 0 < α) hx hy hgt
  let Φ : Euc N → Euc N → ℝ := fun a b ↦ L * g b * ‖a - b‖ + (α / 2) * ‖a - b‖ ^ 2
  let ψ : Euc N × Euc N → ℝ := fun w ↦ u w.1 - u w.2 - Φ w.1 w.2
  have hδ0' : 0 < ψ (xbar, ybar) := by dsimp [ψ, Φ]; rw [hg_half ybar hybar, mul_one]; linarith
  set δ₀ : ℝ := ψ (xbar, ybar)
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (hK2.uniformContinuousOn_of_continuous hu_cont) (δ₀ / 2) (half_pos hδ0')
  obtain ⟨ρ₀, hρ₀_mem, hρ₀⟩ := hg_blow (2 * Mu / (L * η) + 1)
  set ρ : ℝ := max (1 / 2) ρ₀; have hρ_lt : ρ < 1 := max_lt (by norm_num) hρ₀_mem.2
  let K : Set (Euc N × Euc N) := closedBall 0 2 ×ˢ closedBall 0 ρ
  have hbar_K : (xbar, ybar) ∈ K :=
    ⟨ball_subset_closedBall (ball_subset_ball (by norm_num) hxbar),
      mem_closedBall.mpr ((mem_ball.mp hybar).le.trans (le_max_left _ _))⟩
  have hψ_cont : ContinuousOn ψ K := by
    have hnorm : Continuous (fun w : Euc N × Euc N ↦ ‖w.1 - w.2‖) := by fun_prop
    have hu1 : ContinuousOn (fun w : Euc N × Euc N ↦ u w.1) K :=
      hu_cont.comp continuous_fst.continuousOn fun _ hw ↦ hw.1
    have hu2 : ContinuousOn (fun w : Euc N × Euc N ↦ u w.2) K :=
      hu_cont.comp continuous_snd.continuousOn fun _ hw ↦
        closedBall_subset_closedBall (by linarith) hw.2
    have hg2 : ContinuousOn (fun w : Euc N × Euc N ↦ g w.2) K :=
      hg_cont.comp continuous_snd.continuousOn fun _ hw ↦ closedBall_subset_ball hρ_lt hw.2
    exact (hu1.sub hu2).sub (((continuousOn_const.mul hg2).mul hnorm.continuousOn).add
      (continuousOn_const.mul (hnorm.pow 2).continuousOn))
  obtain ⟨⟨xHat, yHat⟩, hHatK, hHat_max⟩ :=
    (hK2.prod (isCompact_closedBall 0 ρ)).exists_isMaxOn ⟨(xbar, ybar), hbar_K⟩ hψ_cont
  have hHat_pos : δ₀ ≤ ψ (xHat, yHat) := hHat_max hbar_K
  have hHat_gt0 : 0 < ψ (xHat, yHat) := lt_of_lt_of_le hδ0' hHat_pos
  have hyHat_ball : yHat ∈ ball 0 1 := closedBall_subset_ball hρ_lt hHatK.2
  have hΦ_nn : ∀ a b, b ∈ ball 0 1 → 0 ≤ Φ a b := fun a b hb ↦
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith [hg_ge b hb])) (norm_nonneg _))
      (by positivity)
  have hglobal : ∀ x' ∈ closedBall 0 2, ∀ y' ∈ ball 0 1, ψ (x', y') ≤ ψ (xHat, yHat) := by
    intro x' hx' y' hy'
    by_cases hy'ρ : y' ∈ closedBall 0 ρ
    · exact hHat_max ⟨hx', hy'ρ⟩
    · have hnorm_y' : ρ₀ ≤ ‖y'‖ :=
        (le_max_right _ _).trans (by simpa [mem_closedBall, not_le] using hy'ρ : ρ < ‖y'‖).le
      have hy'2 : y' ∈ closedBall 0 2 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num) hy')
      by_cases hclose : ‖x' - y'‖ < η
      · have hdu : |u x' - u y'| < δ₀ / 2 := by
          simpa [Real.dist_eq, dist_eq_norm] using hη x' hx' y' hy'2 (by simpa [dist_eq_norm])
        have : ψ (x', y') < δ₀ := by dsimp [ψ]; linarith [(abs_lt.mp hdu).2, hΦ_nn x' y' hy']
        exact this.le.trans hHat_pos
      · push Not at hclose; have hLη : 0 < L * η := by positivity
        have h1 : 2 * Mu + L * η ≤ L * g y' * ‖x' - y'‖ :=
          (show 2 * Mu + L * η = L * (2 * Mu / (L * η) + 1) * η by field_simp [hLη.ne']) ▸
            mul_le_mul (mul_le_mul_of_nonneg_left (hρ₀ y' hy' hnorm_y') (by linarith)) hclose
              hη_pos.le (mul_nonneg (by linarith) (by linarith [hg_ge y' hy']))
        have hneg : ψ (x', y') < 0 := by
          dsimp [ψ, Φ]
          linarith [hu_diff_le x' hx' y' hy'2, show 0 ≤ (α / 2) * ‖x' - y'‖ ^ 2 by positivity]
        exact hneg.le.trans hHat_gt0.le
  have hne : xHat ≠ yHat := fun heq ↦ by
    subst heq; linarith [show ψ (xHat, xHat) = 0 by simp [ψ, Φ]]
  have hu_gt : u yHat < u xHat := by dsimp [ψ] at hHat_gt0; linarith [hΦ_nn xHat yHat hyHat_ball]
  have hdist_le : ‖xHat - yHat‖ ≤ 1 := by
    have h2Mu := hu_diff_le xHat hHatK.1 yHat
      (ball_subset_closedBall (ball_subset_ball (by norm_num) hyHat_ball))
    have h1 : 0 ≤ L * g yHat * ‖xHat - yHat‖ :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith [hg_ge yHat hyHat_ball])) (norm_nonneg _)
    have hsq : (α / 2) * ‖xHat - yHat‖ ^ 2 < 2 * Mu := by dsimp [ψ, Φ] at hHat_gt0; linarith
    have hsq1 : ‖xHat - yHat‖ ^ 2 < 1 := by nlinarith [le_max_right (1 : ℝ) (4 * Mu + 1)]
    nlinarith [norm_nonneg (xHat - yHat)]
  have hxHat_ball : xHat ∈ ball 0 2 := by
    rw [mem_ball, dist_zero_right]
    linarith [(by simpa [mem_ball] using hyHat_ball : ‖yHat‖ < 1),
      show ‖xHat‖ ≤ ‖xHat - yHat‖ + ‖yHat‖ by
        simpa [sub_add_cancel] using norm_add_le (xHat - yHat) yHat]
  exact ⟨α, xHat, yHat, hα1, hxHat_ball, hyHat_ball, hne, hdist_le, hu_gt, hglobal⟩

private lemma doubling_test_grad_and_hess {N : ℕ} {g : Euc N → ℝ} {L α C p : ℝ} (hL : 0 ≤ L)
    (hg_c2 : ContDiffOn ℝ 2 g (ball 0 1)) (hg_grad : ∀ y ∈ ball 0 1, ‖∇ g y‖ ≤ C * (g y) ^ p)
    (hg_hess : ∀ y ∈ ball 0 1, ‖TauCeti.hessianOperator g y‖ ≤ C * (g y) ^ (2 * p - 1))
    {xHat yHat : Euc N} (hyHat : yHat ∈ ball 0 1) (hg_nn : 0 ≤ g yHat) (hne : xHat ≠ yHat) :
    let E2 := WithLp 2 (Euc N × Euc N)
    let φ : E2 → ℝ := fun z ↦ L * g (WithLp.ofLp z).2 * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ +
        (α / 2) * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2
    let z₀ : E2 := WithLp.toLp 2 (xHat, yHat)
    let rHat := ‖xHat - yHat‖; let ρHat := L * g yHat + α * rHat; let e := rHat⁻¹ • (xHat - yHat)
    ContDiffAt ℝ 2 φ z₀ ∧
      ∇ φ z₀ = WithLp.toLp 2 (ρHat • e, -(ρHat • e) + (L * rHat) • ∇ g yHat) ∧
      ∀ s : ℝ, 1 < s → ∀ ξ : Euc N,
        ⟪TauCeti.hessianOperator φ z₀ (WithLp.toLp 2 (s • ξ, ξ)), WithLp.toLp 2 (s • ξ, ξ)⟫_ℝ ≤
          ((s - 1) ^ 2 * (ρHat / rHat) + 2 * (s - 1) * L * C * (g yHat) ^ p +
            L * C * (g yHat) ^ (2 * p - 1) * rHat) * ‖ξ‖ ^ 2 := by
  intro E2 φ z₀ rHat ρHat e
  let π₁ : E2 →L[ℝ] Euc N := (ContinuousLinearMap.fst ℝ (Euc N) (Euc N)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) (Euc N)).toContinuousLinearMap
  let π₂ : E2 →L[ℝ] Euc N := (ContinuousLinearMap.snd ℝ (Euc N) (Euc N)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) (Euc N)).toContinuousLinearMap
  let D : E2 →L[ℝ] Euc N := π₁ - π₂
  have hπ₂_apply : ∀ z : E2, π₂ z = (WithLp.ofLp z).2 := fun _ ↦ rfl
  have hD_apply : ∀ z : E2, D z = (WithLp.ofLp z).1 - (WithLp.ofLp z).2 := fun _ ↦ rfl
  have hne_sub : xHat - yHat ≠ 0 := sub_ne_zero.mpr hne
  have hrHat_pos : 0 < rHat := norm_pos_iff.mpr hne_sub
  have hg_at : ContDiffAt ℝ 2 g yHat := hg_c2.contDiffAt (isOpen_ball.mem_nhds hyHat)
  have hφ_eq : φ = fun z ↦ L * g (π₂ z) * ‖D z‖ + (α / 2) * ⟪D z, D z⟫_ℝ := funext fun z ↦ by
    change L * g (WithLp.ofLp z).2 * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ +
      (α / 2) * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2 = _
    rw [hπ₂_apply, hD_apply, real_inner_self_eq_norm_sq]
  have hφ_cd : ContDiffAt ℝ 2 φ z₀ := by
    rw [hφ_eq]; exact ((contDiffAt_const.mul (hg_at.comp z₀ π₂.contDiff.contDiffAt)).mul
      (D.contDiff.contDiffAt.norm ℝ hne_sub)).add
      (contDiffAt_const.mul (D.contDiff.contDiffAt.inner ℝ D.contDiff.contDiffAt))
  have hgrad : ∇ φ z₀ = WithLp.toLp 2 (ρHat • e, -(ρHat • e) + (L * rHat) • ∇ g yHat) := by
    have hg_fd : HasFDerivAt (fun z : E2 ↦ g (π₂ z)) ((innerSL ℝ (∇ g yHat)).comp π₂) z₀ :=
      (hasGradientAt_iff_hasFDerivAt.mp
        (hg_at.differentiableAt (by norm_num)).hasGradientAt : HasFDerivAt g _ (π₂ z₀)).comp z₀
        π₂.hasFDerivAt
    have hnorm_fd : HasFDerivAt (fun z : E2 ↦ ‖D z‖) ((innerSL ℝ e).comp D) z₀ :=
      ((TauCeti.hasFDerivAt_norm_of_ne hne_sub).comp z₀ D.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
            real_inner_smul_left, smul_eq_mul, e]; rfl)
    have hsq_fd : HasFDerivAt (fun z : E2 ↦ (α / 2) * ⟪D z, D z⟫_ℝ)
        ((α * rHat) • ((innerSL ℝ e).comp D)) z₀ :=
      ((D.hasFDerivAt.inner ℝ D.hasFDerivAt).const_mul (α / 2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
            ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_eq_mul, e,
            real_inner_smul_left]
          rw [show D z₀ = xHat - yHat from rfl, real_inner_comm (D w) (xHat - yHat)]
          field_simp [hrHat_pos.ne']; ring)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [hφ_eq]; refine (((hg_fd.const_mul L).mul hnorm_fd).add hsq_fd).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, hD_apply, hπ₂_apply]
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_sub_right,
        inner_add_left, inner_neg_left]
      dsimp [z₀, ρHat, rHat, e]; simp only [real_inner_smul_left]; ring :
      HasFDerivAt φ (InnerProductSpace.toDual ℝ E2
        (WithLp.toLp 2 (ρHat • e, -(ρHat • e) + (L * rHat) • ∇ g yHat))) z₀)).gradient
  refine ⟨hφ_cd, hgrad, fun s hs ξ ↦ ?_⟩
  let w : E2 := WithLp.toLp 2 (s • ξ, ξ); rw [inner_hessianOperator_self_eq_deriv_deriv hφ_cd]
  let f₁ : ℝ → ℝ := fun t ↦ g (yHat + t • ξ)
  let f₂ : ℝ → ℝ := fun t ↦ ‖(xHat - yHat) + t • ((s - 1) • ξ)‖
  let f₃ : ℝ → ℝ := fun t ↦ (α / 2) * ‖(xHat - yHat) + t • ((s - 1) • ξ)‖ ^ 2
  rw [show (fun t : ℝ ↦ φ (z₀ + t • w)) = fun t ↦ L * (f₁ t * f₂ t) + f₃ t from funext fun t ↦ by
    have h1 : (WithLp.ofLp (z₀ + t • w)).1 - (WithLp.ofLp (z₀ + t • w)).2 =
        (xHat - yHat) + t • ((s - 1) • ξ) := by
      change (xHat + t • (s • ξ)) - (yHat + t • ξ) = _
      rw [smul_smul, sub_smul, one_smul, smul_sub, smul_smul]; abel
    change L * g (WithLp.ofLp (z₀ + t • w)).2 *
        ‖(WithLp.ofLp (z₀ + t • w)).1 - (WithLp.ofLp (z₀ + t • w)).2‖ +
        (α / 2) * ‖(WithLp.ofLp (z₀ + t • w)).1 - (WithLp.ofLp (z₀ + t • w)).2‖ ^ 2 =
      L * (f₁ t * f₂ t) + f₃ t
    rw [h1, mul_assoc]; rfl]
  have hf₁_cd : ContDiffAt ℝ 2 f₁ 0 :=
    (show ContDiffAt ℝ 2 g (yHat + (0 : ℝ) • ξ) by simpa using hg_at).comp 0
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  obtain ⟨hf₂_cd, hf₂_d1, hf₂_d2⟩ := norm_line_derivs (v := (s - 1) • ξ) hne_sub
  have hf₃_eq : f₃ = fun t ↦ (α / 2) * (rHat ^ 2 + 2 * t * ⟪xHat - yHat, (s - 1) • ξ⟫_ℝ +
      t ^ 2 * ‖(s - 1) • ξ‖ ^ 2) := funext fun t ↦ by
    dsimp [f₃, rHat]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hf₃_cd : ContDiffAt ℝ 2 f₃ 0 := by rw [hf₃_eq]; fun_prop
  have hf₃_d2 : deriv (deriv f₃) 0 = α * (s - 1) ^ 2 * ‖ξ‖ ^ 2 := by
    have hd1 : ∀ t : ℝ, HasDerivAt f₃
        (α * ⟪xHat - yHat, (s - 1) • ξ⟫_ℝ + α * t * ‖(s - 1) • ξ‖ ^ 2) t := fun t ↦ by
      rw [hf₃_eq]
      convert (((((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const
        ⟪xHat - yHat, (s - 1) • ξ⟫_ℝ).const_add (rHat ^ 2)).fun_add
        (((hasDerivAt_id' t).fun_pow 2).mul_const (‖(s - 1) • ξ‖ ^ 2))).const_mul (α / 2) using 1
      ring
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ α * ⟪xHat - yHat, (s - 1) • ξ⟫_ℝ + α * t * ‖(s - 1) • ξ‖ ^ 2)
        (α * ‖(s - 1) • ξ‖ ^ 2) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).const_mul α).mul_const (‖(s - 1) • ξ‖ ^ 2)).const_add
        (α * ⟪xHat - yHat, (s - 1) • ξ⟫_ℝ) using 1; ring
    rw [show deriv f₃ = fun t ↦ α * ⟪xHat - yHat, (s - 1) • ξ⟫_ℝ + α * t * ‖(s - 1) • ξ‖ ^ 2 from
      funext fun t ↦ (hd1 t).deriv, hd2.deriv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hf₁_d1 : deriv f₁ 0 = ⟪∇ g yHat, ξ⟫_ℝ := by
    have hfd : HasDerivAt f₁ (fderiv ℝ g yHat ξ) 0 :=
      (by simpa using (hg_at.differentiableAt (by norm_num)).hasFDerivAt :
        HasFDerivAt g _ (yHat + (0 : ℝ) • ξ)).comp_hasDerivAt 0
        (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ξ).const_add yHat)
    rw [hfd.deriv]; exact (InnerProductSpace.toDual_symm_apply).symm
  rw [deriv_deriv_mul_add hf₁_cd hf₂_cd hf₃_cd, hf₁_d1,
    (inner_hessianOperator_self_eq_deriv_deriv hg_at).symm, hf₂_d1, hf₃_d2]
  simp only [f₁, zero_smul, add_zero]
  have hterm1 : ⟪TauCeti.hessianOperator g yHat ξ, ξ⟫_ℝ ≤ C * (g yHat) ^ (2 * p - 1) * ‖ξ‖ ^ 2 :=
    ((real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      ((TauCeti.hessianOperator g yHat).le_opNorm ξ) (norm_nonneg ξ)).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (hg_hess yHat hyHat) (sq_nonneg _))
  have hterm2 : ⟪∇ g yHat, ξ⟫_ℝ * (⟪xHat - yHat, (s - 1) • ξ⟫_ℝ / rHat) ≤
      (s - 1) * (C * (g yHat) ^ p) * ‖ξ‖ ^ 2 := by
    have hs1 : 0 < s - 1 := by linarith
    have h1 := (abs_real_inner_le_norm (∇ g yHat) ξ).trans
      (mul_le_mul_of_nonneg_right (hg_grad yHat hyHat) (norm_nonneg ξ))
    have h2 : |⟪xHat - yHat, (s - 1) • ξ⟫_ℝ / rHat| ≤ (s - 1) * ‖ξ‖ := by
      rw [real_inner_smul_right, abs_div, abs_mul, abs_of_pos hrHat_pos, abs_of_pos hs1]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_real_inner_le_norm _ _) hs1.le) hrHat_pos.le).trans_eq
          (by dsimp [rHat]; field_simp [hrHat_pos.ne'])
    exact (((le_abs_self _).trans_eq (abs_mul _ _)).trans
      (mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1))).trans_eq (by ring)
  have hcomb : L * (g yHat * deriv (deriv f₂) 0) + α * (s - 1) ^ 2 * ‖ξ‖ ^ 2 ≤
      (s - 1) ^ 2 * (ρHat / rHat) * ‖ξ‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hf₂_d2.trans_eq (by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]) :
        deriv (deriv f₂) 0 ≤ (s - 1) ^ 2 * ‖ξ‖ ^ 2 / rHat) hg_nn) hL
    linarith [show L * (g yHat * ((s - 1) ^ 2 * ‖ξ‖ ^ 2 / rHat)) + α * (s - 1) ^ 2 * ‖ξ‖ ^ 2 =
      (s - 1) ^ 2 * (ρHat / rHat) * ‖ξ‖ ^ 2 by dsimp [ρHat]; field_simp [hrHat_pos.ne']]
  have ht1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm1 hrHat_pos.le) hL
  have ht2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm2 two_pos.le) hL
  dsimp [rHat] at ht1 ht2 hcomb ⊢; linarith

end IshiiLionsHelpers

/-! ### Section 3: Interior Lipschitz Estimates on $B_{1/2}(0)$ -/

section InteriorLipschitz

/-- Explicit interior Lipschitz constant on $B_{1/2}(0)$ depending only on
$(M_\gamma, p, a, b, \Lambda_0, \Lambda)$ with the sharp Ishii–Lions exponents. -/
def lipschitzEstConst (Mγ p a b Λ₀ Λ : ℝ) : ℝ :=
  let C := blowUpCutoffConst p
  max (max 1 ((2 * (Λ₀ + Mγ) / b) ^ (1 / p)))
    (max ((2 * C * a / b) ^ (1 / (p - 1)))
      ((5 * a * (b * C + a * C + Λ + 2 ^ p * b * p * C) / b ^ 2) ^ (1 / (p - 1))))

/-- Unfolding equality for `lipschitzEstConst`. -/
theorem lipschitzEstConst_def (Mγ p a b Λ₀ Λ : ℝ) :
    lipschitzEstConst Mγ p a b Λ₀ Λ =
      let C := blowUpCutoffConst p
      max (max 1 ((2 * (Λ₀ + Mγ) / b) ^ (1 / p)))
        (max ((2 * C * a / b) ^ (1 / (p - 1)))
          ((5 * a * (b * C + a * C + Λ + 2 ^ p * b * p * C) / b ^ 2) ^ (1 / (p - 1)))) := by
  rw [lipschitzEstConst]

/-- `lipschitzEstConst` is always at least $1$, hence strictly positive. -/
theorem one_le_lipschitzEstConst (Mγ p a b Λ₀ Λ : ℝ) :
    1 ≤ lipschitzEstConst Mγ p a b Λ₀ Λ := by
  rw [lipschitzEstConst_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)

/-- Positivity of `lipschitzEstConst`. -/
theorem lipschitzEstConst_pos (Mγ p a b Λ₀ Λ : ℝ) : 0 < lipschitzEstConst Mγ p a b Λ₀ Λ :=
  lt_of_lt_of_le zero_lt_one (one_le_lipschitzEstConst Mγ p a b Λ₀ Λ)

private lemma lipschitz_alg_contradiction
    {a b p Λ C L rHat gHat ρHat : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 < p) (hΛ : 0 ≤ Λ)
    (hC : 0 < C) (hL1 : 1 ≤ L) (hrHat_pos : 0 < rHat) (hgHat_ge : 1 ≤ gHat)
    (hLgHat_le : L * gHat ≤ ρHat) (hρ_bound : ρHat ^ p * rHat ≤ (2 * a / b) * ρHat)
    (hL_cond2 : 2 * C * a / b ≤ L ^ (p - 1))
    (hL_cond3 : 5 * a * (b * C + a * C + Λ + 2 ^ p * b * p * C) / b ^ 2 ≤ L ^ (p - 1))
    (heq10 :
      -a * (((b / (2 * a)) * ρHat ^ (p - 1)) ^ 2 * ρHat +
          2 * ((b / (2 * a)) * ρHat ^ (p - 1)) * L * C * gHat ^ p +
          L * C * gHat ^ (2 * p - 1)) +
        ((b / (2 * a)) * ρHat ^ (p - 1)) * b * ρHat ^ p - Λ -
        2 * b * p * (ρHat + L * C * gHat ^ p * rHat) ^ (p - 1) * (L * C * gHat ^ p) ≤ 0) :
    False := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hg_nn : 0 ≤ gHat := by linarith
  have hL_le_ρHat : L ≤ ρHat := le_trans (le_mul_of_one_le_right hL_pos.le hgHat_ge) hLgHat_le
  have hρHat_pos : 0 < ρHat := lt_of_lt_of_le hL_pos hL_le_ρHat
  have hLg_pow : L * gHat ^ p ≤ L ^ (1 - p) * ρHat ^ p :=
    (show L * gHat ^ p = L ^ (1 - p) * (L ^ p * gHat ^ p) by
      rw [← mul_assoc, ← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]) ▸
      mul_le_mul_of_nonneg_left ((Real.mul_rpow hL_pos.le hg_nn (z := p)) ▸
        Real.rpow_le_rpow (by positivity) hLgHat_le hp0.le) (Real.rpow_nonneg hL_pos.le _)
  have hLCg_le : L * C * gHat ^ p * rHat ≤ ρHat := by
    have hL1p_inv : L ^ (1 - p) * (2 * C * a / b) ≤ 1 := by
      rw [show (1 - p : ℝ) = -(p - 1) by ring, Real.rpow_neg hL_pos.le,
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos hL_pos _), mul_one]; exact hL_cond2
    calc L * C * gHat ^ p * rHat = C * (L * gHat ^ p) * rHat := by ring
      _ ≤ L ^ (1 - p) * C * (ρHat ^ p * rHat) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLg_pow hC.le)
          hrHat_pos.le).trans_eq (by ring)
      _ ≤ (L ^ (1 - p) * (2 * C * a / b)) * ρHat :=
        (mul_le_mul_of_nonneg_left hρ_bound (by positivity)).trans_eq (by ring)
      _ ≤ ρHat := (mul_le_mul_of_nonneg_right hL1p_inv hρHat_pos.le).trans_eq (one_mul _)
  have hρ_p1_p : ρHat ^ (p - 1) * ρHat ^ p = ρHat ^ (2 * p - 1) := by
    rw [← Real.rpow_add hρHat_pos]; congr 1; ring
  have hρ_p1_sq : (ρHat ^ (p - 1)) ^ 2 * ρHat = ρHat ^ (2 * p - 1) := by
    rw [sq, ← Real.rpow_add hρHat_pos, ← Real.rpow_add_one hρHat_pos.ne']; congr 1; ring
  have hham_bd :
      2 * b * p * (ρHat + L * C * gHat ^ p * rHat) ^ (p - 1) * (L * C * gHat ^ p) ≤
        2 ^ p * b * p * L ^ (1 - p) * C * ρHat ^ (2 * p - 1) := by
    have hbase := (Real.rpow_le_rpow (by positivity) (by linarith : ρHat + L * C * gHat ^ p * rHat
      ≤ 2 * ρHat) hp1.le).trans_eq (Real.mul_rpow (by norm_num) hρHat_pos.le)
    have h2p : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hbase (by positivity))
      ((show L * C * gHat ^ p = C * (L * gHat ^ p) by ring) ▸
        mul_le_mul_of_nonneg_left hLg_pow hC.le) (by positivity) (by positivity)).trans_eq
      (by rw [← h2p, ← hρ_p1_p]; ring)
  set σ : ℝ := b / (2 * a); set β : ℝ := σ * ρHat ^ (p - 1)
  have hquad :
      β * b * ρHat ^ p - a * (β ^ 2 * ρHat) = (b ^ 2 / (4 * a)) * ρHat ^ (2 * p - 1) := by
    rw [show β * b * ρHat ^ p = σ * b * ρHat ^ (2 * p - 1) by rw [← hρ_p1_p]; dsimp [β]; ring,
      show a * (β ^ 2 * ρHat) = a * σ ^ 2 * ρHat ^ (2 * p - 1) by
        rw [← hρ_p1_sq]; dsimp [β]; ring]
    dsimp [σ]; field_simp [ha.ne']; ring
  have hterm_bC : a * (2 * β * L * C * gHat ^ p) ≤ b * C * L ^ (1 - p) * ρHat ^ (2 * p - 1) :=
    ((show a * (2 * β * L * C * gHat ^ p) = b * C * ρHat ^ (p - 1) * (L * gHat ^ p) by
        rw [← show 2 * a * σ = b by dsimp [σ]; field_simp [ha.ne']]; dsimp [β]; ring) ▸
      mul_le_mul_of_nonneg_left hLg_pow (by positivity)).trans_eq (by rw [← hρ_p1_p]; ring)
  have hterm_aC :
      a * (L * C * gHat ^ (2 * p - 1)) ≤ a * C * L ^ (1 - p) * ρHat ^ (2 * p - 1) := by
    have hLg_2p : L * gHat ^ (2 * p - 1) ≤ L ^ (2 * (1 - p)) * ρHat ^ (2 * p - 1) :=
      (show L * gHat ^ (2 * p - 1) = L ^ (2 * (1 - p)) * (L ^ (2 * p - 1) * gHat ^ (2 * p - 1)) by
        rw [← mul_assoc, ← Real.rpow_add hL_pos, show 2 * (1 - p) + (2 * p - 1) = 1 by ring,
          Real.rpow_one]) ▸
        mul_le_mul_of_nonneg_left ((Real.mul_rpow hL_pos.le hg_nn (z := 2 * p - 1)) ▸
          Real.rpow_le_rpow (by positivity) hLgHat_le (by linarith : 0 ≤ 2 * p - 1))
          (Real.rpow_nonneg hL_pos.le _)
    exact ((show a * (L * C * gHat ^ (2 * p - 1)) = a * C * (L * gHat ^ (2 * p - 1)) by ring) ▸
      mul_le_mul_of_nonneg_left (hLg_2p.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : 2 * (1 - p) ≤ 1 - p))
        (Real.rpow_nonneg hρHat_pos.le _))) (by positivity)).trans_eq (by ring)
  have hterm_Λ : Λ ≤ Λ * L ^ (1 - p) * ρHat ^ (2 * p - 1) := by
    have hprod : 1 ≤ L ^ (1 - p) * ρHat ^ (2 * p - 1) := by
      have hmul := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : p - 1 ≤ 2 * p - 1)).trans
          (Real.rpow_le_rpow hL_pos.le hL_le_ρHat (by linarith)))
        (Real.rpow_nonneg hL_pos.le (1 - p))
      rwa [← Real.rpow_add hL_pos, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero] at hmul
    exact (mul_le_mul_of_nonneg_left hprod hΛ).trans_eq' (mul_one Λ) |>.trans_eq
      (mul_assoc Λ _ _).symm
  have hL3_inv : L ^ (1 - p) * (b * C + a * C + Λ + 2 ^ p * b * p * C) ≤ b ^ 2 / (5 * a) := by
    rw [show (1 - p : ℝ) = -(p - 1) by ring, Real.rpow_neg hL_pos.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hL_cond3 (by positivity : 0 ≤ b ^ 2 / (5 * a))
    linarith [show b ^ 2 / (5 * a) * (5 * a * (b * C + a * C + Λ + 2 ^ p * b * p * C) / b ^ 2) =
      b * C + a * C + Λ + 2 ^ p * b * p * C by field_simp [ha.ne', hb.ne']]
  have hpos_bracket : 0 < b ^ 2 / (4 * a) -
      L ^ (1 - p) * (b * C + a * C + Λ + 2 ^ p * b * p * C) := by
    linarith [show 0 < b ^ 2 / (20 * a) by positivity,
      show b ^ 2 / (4 * a) - b ^ 2 / (5 * a) = b ^ 2 / (20 * a) by field_simp [ha.ne']; ring]
  linarith [mul_pos (Real.rpow_pos_of_pos hρHat_pos (2 * p - 1)) hpos_bracket]

private lemma admissible_id_le {N : ℕ} {F : (Euc N →L[ℝ] Euc N) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hF : IsAdmissibleOperator a F) : F (ContinuousLinearMap.id ℝ (Euc N)) ≤ a := by
  obtain ⟨hF_hom, _, hF_lip⟩ := (isAdmissibleOperator_iff a F).mp hF
  have hF0 : F 0 = 0 := by
    have h := hF_hom (0 : ℝ) le_rfl (0 : Euc N →L[ℝ] Euc N) (fun _ _ ↦ by simp)
    simpa only [zero_smul ℝ (0 : Euc N →L[ℝ] Euc N), zero_mul] using h
  have h := hF_lip (ContinuousLinearMap.id ℝ (Euc N)) 0 (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
  rw [hF0, sub_zero, sub_zero] at h
  exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right ha ContinuousLinearMap.norm_id_le))

private lemma radial_subsolution_rho_bound {N : ℕ} {F : (Euc N →L[ℝ] Euc N) → ℝ}
    {a b p γ Λ₀ Mγ L α : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 < p) (hL : 0 < L)
    (hF : IsAdmissibleOperator a F) {f u : Euc N → ℝ}
    (hu_sub : Viscosity.IsSubsolutionOn (ball 0 2) (generalOp F b p γ f) u)
    {xHat yHat : Euc N} (hxHat : xHat ∈ ball 0 2) (hne : xHat ≠ yHat) {gHat : ℝ}
    (hgHat_ge : 1 ≤ gHat) (hα : 0 ≤ α) (hγux : -Mγ ≤ γ * u xHat) (hfx : f xHat ≤ Λ₀)
    (hL_cond1 : 2 * (Λ₀ + Mγ) ≤ b * L ^ p)
    (hmax_x : ∀ x ∈ ball 0 2,
      u x - (L * gHat * ‖x - yHat‖ + (α / 2) * ‖x - yHat‖ ^ 2) ≤
        u xHat - (L * gHat * ‖xHat - yHat‖ + (α / 2) * ‖xHat - yHat‖ ^ 2)) :
    (L * gHat + α * ‖xHat - yHat‖) ^ p * ‖xHat - yHat‖ ≤
      (2 * a / b) * (L * gHat + α * ‖xHat - yHat‖) := by
  obtain ⟨hF_hom, hF_mono, _⟩ := (isAdmissibleOperator_iff a F).mp hF
  set rHat : ℝ := ‖xHat - yHat‖; set ρHat : ℝ := L * gHat + α * rHat
  have hrHat_pos : 0 < rHat := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hL_le_ρHat : L ≤ ρHat := by
    have := le_mul_of_one_le_right hL.le hgHat_ge; dsimp [ρHat]; nlinarith
  have hρHat_pos : 0 < ρHat := lt_of_lt_of_le hL hL_le_ρHat
  let U : ℝ → ℝ := fun r ↦ L * gHat * r + (α / 2) * r ^ 2 +
    (u xHat - (L * gHat * rHat + (α / 2) * rHat ^ 2))
  let ψx : Euc N → ℝ := fun x ↦ U ‖x - yHat‖
  have hU_cd : ContDiff ℝ 2 U := by dsimp [U]; fun_prop
  have hU_d1 : ∀ r : ℝ, HasDerivAt U (L * gHat + α * r) r := fun r ↦ by
    convert ((((hasDerivAt_id' r).const_mul (L * gHat)).fun_add
      (((hasDerivAt_id' r).fun_pow 2).const_mul (α / 2))).add_const
        (u xHat - (L * gHat * rHat + (α / 2) * rHat ^ 2))) using 1; ring
  have hU_d2 : deriv (deriv U) rHat = α := by
    rw [show deriv U = fun r ↦ L * gHat + α * r from funext fun r ↦ (hU_d1 r).deriv]
    exact (by simpa using ((hasDerivAt_id' rHat).const_mul α).const_add (L * gHat) :
      HasDerivAt (fun r : ℝ ↦ L * gHat + α * r) α rHat).deriv
  have hψx_cd : ContDiffAt ℝ 2 ψx xHat := Viscosity.contDiffAt_radial hne hU_cd.contDiffAt
  have hsub := hu_sub xHat hxHat ψx hψx_cd (TauCeti.PDE.touchesFromAboveOn_iff.mpr
    ⟨hxHat, by dsimp [ψx, U, rHat]; ring, eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hm := hmax_x x hx; dsimp [ψx, U, rHat] at hm ⊢; linarith⟩)
  rw [generalOp_apply, Viscosity.norm_gradient_radial hne (hU_d1 rHat).differentiableAt,
    (hU_d1 rHat).deriv, abs_of_pos hρHat_pos] at hsub
  have hF_le : F (TauCeti.hessianOperator ψx xHat) ≤ a * (ρHat / rHat) :=
    (hF_mono _ ((ρHat / rHat) • ContinuousLinearMap.id ℝ (Euc N))
      hψx_cd.isSelfAdjoint_hessianOperator.isSymmetric
      (fun v w ↦ by simp only [ContinuousLinearMap.coe_coe, smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right])
      fun v ↦ by
        rw [Viscosity.hessianOperator_radial hne hU_cd.contDiffAt, (hU_d1 rHat).deriv, hU_d2]
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
          real_inner_smul_left, TauCeti.PDE.inner_symmRankOne_self]
        have hcoef : α - ρHat / rHat ≤ 0 :=
          (show α - ρHat / rHat = -(L * gHat / rHat) by
            dsimp [ρHat]; field_simp [hrHat_pos.ne']; ring) ▸ neg_nonpos.mpr (by positivity)
        have hprod :=
          mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg (rHat⁻¹ * ⟪xHat - yHat, v⟫_ℝ))
        dsimp [ρHat, rHat] at hcoef hprod ⊢; linarith).trans <| by
        rw [hF_hom (ρHat / rHat) (by positivity) _ (fun _ _ ↦ rfl)]
        exact (mul_le_mul_of_nonneg_left (admissible_id_le ha.le hF) (by positivity)).trans_eq
          (mul_comm _ _)
  have heq3 : b * ρHat ^ p * rHat ≤ a * ρHat + (Λ₀ + Mγ) * rHat := by
    have h2 := mul_le_mul_of_nonneg_right
      (by linarith : b * ρHat ^ p ≤ a * (ρHat / rHat) + (Λ₀ + Mγ)) hrHat_pos.le
    rwa [add_mul, mul_assoc a, div_mul_cancel₀ _ hrHat_pos.ne'] at h2
  have hhalf : (Λ₀ + Mγ) * rHat ≤ (1 / 2) * b * ρHat ^ p * rHat := by
    have : b * L ^ p ≤ b * ρHat ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hL_le_ρHat (by linarith)) hb.le
    exact (mul_le_mul_of_nonneg_right (by linarith : Λ₀ + Mγ ≤ (1 / 2) * b * ρHat ^ p)
      hrHat_pos.le).trans_eq (by ring)
  rw [show (2 * a / b) * ρHat = (a * ρHat) / ((1 / 2) * b) by field_simp [hb.ne'],
    le_div_iff₀ (by positivity)]; linarith

private lemma crandallIshii_step_ineq {N : ℕ} {F : (Euc N →L[ℝ] Euc N) → ℝ}
    {a b p γ s K : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (hs_pos : 0 < s) (hK_nn : 0 ≤ K)
    (hF : IsAdmissibleOperator a F) {f u : Euc N → ℝ} {xHat yHat p₁ p₂ : Euc N}
    (hxHat : xHat ∈ ball 0 2) (hyHat : yHat ∈ ball 0 1) (hu_gt : u yHat < u xHat)
    (hsub_cl : ∀ x ∈ ball 0 2, ∀ q X, (q, X) ∈ TauCeti.PDE.closedUpperSemijet (ball 0 2) u x →
      generalOp (fun Z ↦ F (Viscosity.symmPart Z)) b p γ f x (u x) q X ≤ 0)
    (hsup_cl : ∀ x ∈ ball 0 1, ∀ q X, (q, X) ∈ TauCeti.PDE.closedLowerSemijet (ball 0 1) u x →
      0 ≤ generalOp (fun Z ↦ F (Viscosity.symmPart Z)) b p γ f x (u x) q X)
    (hu_cont : ContinuousOn u (closedBall 0 2)) {φ : WithLp 2 (Euc N × Euc N) → ℝ}
    (hφ_cd : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (xHat, yHat)))
    (hφ_grad : ∇ φ (WithLp.toLp 2 (xHat, yHat)) = WithLp.toLp 2 (p₁, p₂))
    (hφ_hess : ∀ ξ : Euc N, ⟪TauCeti.hessianOperator φ (WithLp.toLp 2 (xHat, yHat))
      (WithLp.toLp 2 (s • ξ, ξ)), WithLp.toLp 2 (s • ξ, ξ)⟫_ℝ ≤ K * ‖ξ‖ ^ 2)
    (hmax_loc : IsLocalMaxOn
      (fun z : WithLp 2 (Euc N × Euc N) ↦ u (WithLp.ofLp z).1 + (-u) (WithLp.ofLp z).2 - φ z)
      {z | (WithLp.ofLp z).1 ∈ ball 0 2 ∧ (WithLp.ofLp z).2 ∈ ball 0 1}
      (WithLp.toLp 2 (xHat, yHat))) :
    -a * K + s ^ 2 * (b * ‖p₁‖ ^ p - f xHat) - (b * ‖-p₂‖ ^ p - f yHat) +
      (s ^ 2 - 1) * (γ * u yHat) ≤ 0 := by
  let z₀ : WithLp 2 (Euc N × Euc N) := WithLp.toLp 2 (xHat, yHat)
  obtain ⟨hF_hom, hF_mono, hF_lip⟩ := (isAdmissibleOperator_iff a F).mp hF
  have hstep : ∀ κ : ℝ, 0 < κ →
      -a * (K + κ * ‖TauCeti.hessianOperator φ z₀‖ ^ 2 * (s ^ 2 + 1)) +
        s ^ 2 * (b * ‖p₁‖ ^ p - f xHat) - (b * ‖-p₂‖ ^ p - f yHat) +
        (s ^ 2 - 1) * (γ * u yHat) ≤ 0 := fun κ hκ ↦ by
    obtain ⟨X, Y, hX_sym, hY_sym, hX_cl, hY_cl, _, hhi⟩ := Viscosity.crandallIshii_two_usc
      isOpen_ball isOpen_ball hxHat hyHat
      (hu_cont.mono ball_subset_closedBall).upperSemicontinuousOn
      ((hu_cont.mono ((ball_subset_ball (by norm_num)).trans
        ball_subset_closedBall)).neg).upperSemicontinuousOn
      hφ_cd hmax_loc hκ
    rw [hφ_grad] at hX_cl hY_cl
    have hnegY_sym : (-Y).IsSymmetric := fun v w ↦ by
      simp only [ContinuousLinearMap.coe_coe, neg_apply, inner_neg_left, inner_neg_right]
      exact congrArg Neg.neg (hY_sym v w)
    have hsubX := hsub_cl xHat hxHat p₁ X hX_cl
    have hsupY := hsup_cl yHat hyHat (-p₂) (-Y)
      (TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mpr
        (by simpa using hY_cl))
    simp only [generalOp_apply, Viscosity.symmPart_eq_self hX_sym,
      Viscosity.symmPart_eq_self hnegY_sym] at hsubX hsupY
    set δκ : ℝ := κ * ‖TauCeti.hessianOperator φ z₀‖ ^ 2 * (s ^ 2 + 1)
    have hmat_le : ∀ ξ : Euc N, ⟪(s ^ 2 • X) ξ, ξ⟫_ℝ ≤
        ⟪(-Y + (K + δκ) • ContinuousLinearMap.id ℝ (Euc N)) ξ, ξ⟫_ℝ := fun ξ ↦ by
      have h1 := hhi (s • ξ) ξ; have h2 := hφ_hess ξ
      have hnorm_in : ‖WithLp.toLp 2 (s • ξ, ξ)‖ ^ 2 = (s ^ 2 + 1) * ‖ξ‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖s • ξ‖ ^ 2 + ‖ξ‖ ^ 2 = (s ^ 2 + 1) * ‖ξ‖ ^ 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow]; ring
      have h3 : ‖TauCeti.hessianOperator φ z₀ (WithLp.toLp 2 (s • ξ, ξ))‖ ^ 2 ≤
          ‖TauCeti.hessianOperator φ z₀‖ ^ 2 * ((s ^ 2 + 1) * ‖ξ‖ ^ 2) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          ((TauCeti.hessianOperator φ z₀).le_opNorm (WithLp.toLp 2 (s • ξ, ξ))) 2
        rwa [mul_pow, hnorm_in] at hsq
      rw [show ⟪X (s • ξ), s • ξ⟫_ℝ = ⟪(s ^ 2 • X) ξ, ξ⟫_ℝ by
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_apply]; ring] at h1
      rw [show ⟪(-Y + (K + δκ) • ContinuousLinearMap.id ℝ (Euc N)) ξ, ξ⟫_ℝ =
          -⟪Y ξ, ξ⟫_ℝ + (K + δκ) * ‖ξ‖ ^ 2 by
        simp only [add_apply, neg_apply, smul_apply, inner_add_left, inner_neg_left,
          real_inner_smul_left]
        change -⟪Y ξ, ξ⟫_ℝ + (K + δκ) * ⟪ξ, ξ⟫_ℝ = _; rw [real_inner_self_eq_norm_sq]]
      linarith [(mul_le_mul_of_nonneg_left h3 hκ.le).trans_eq (by dsimp [δκ]; ring :
        κ * (‖TauCeti.hessianOperator φ z₀‖ ^ 2 * ((s ^ 2 + 1) * ‖ξ‖ ^ 2)) = δκ * ‖ξ‖ ^ 2)]
    have hsym_s2X : (s ^ 2 • X).IsSymmetric := fun v w ↦ by
      simp only [ContinuousLinearMap.coe_coe, smul_apply, real_inner_smul_left,
        real_inner_smul_right]; exact congrArg (s ^ 2 * ·) (hX_sym v w)
    have hsym_rhs : (-Y + (K + δκ) • ContinuousLinearMap.id ℝ (Euc N)).IsSymmetric := fun v w ↦ by
      simp only [ContinuousLinearMap.coe_coe, add_apply, neg_apply, smul_apply, inner_add_left,
        inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [show ⟪Y v, w⟫_ℝ = ⟪v, Y w⟫_ℝ from hY_sym v w]; rfl
    have hF_diff : F (s ^ 2 • X) - F (-Y) ≤ a * (K + δκ) := by
      have hlipF := hF_lip (-Y + (K + δκ) • ContinuousLinearMap.id ℝ (Euc N)) (-Y)
        hsym_rhs hnegY_sym
      rw [add_sub_cancel_left] at hlipF
      have hnorm_id : ‖(K + δκ) • ContinuousLinearMap.id ℝ (Euc N)‖ ≤ K + δκ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      linarith [hF_mono _ _ hsym_s2X hsym_rhs hmat_le,
        (le_abs_self _).trans (hlipF.trans (mul_le_mul_of_nonneg_left hnorm_id ha.le))]
    have hFs2 := hF_hom (s ^ 2) (sq_nonneg s) X hX_sym
    have hs2_sub := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hsubX
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_gt.le hγ) (sq_nonneg s)]
  by_contra hR; push Not at hR
  set R := -a * K + s ^ 2 * (b * ‖p₁‖ ^ p - f xHat) - (b * ‖-p₂‖ ^ p - f yHat) +
    (s ^ 2 - 1) * (γ * u yHat)
  set Mκ := a * ‖TauCeti.hessianOperator φ z₀‖ ^ 2 * (s ^ 2 + 1)
  have h1 := hstep (R / (2 * (Mκ + 1))) (by positivity)
  have hle : (R / (2 * (Mκ + 1))) * Mκ ≤ R / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : Mκ ≤ Mκ + 1)
      (by positivity : 0 ≤ R / (2 * (Mκ + 1)))).trans_eq
        (by field_simp [show Mκ + 1 ≠ 0 by positivity])
  linarith [half_lt_self hR, show a * (R / (2 * (Mκ + 1)) * ‖TauCeti.hessianOperator φ z₀‖ ^ 2 *
    (s ^ 2 + 1)) = (R / (2 * (Mκ + 1))) * Mκ by dsimp [Mκ]; ring]

/-- Interior Lipschitz estimate on $B_{1/2}(0)$ for continuous viscosity solutions of
$-F(D^2 u) + b |Du|^p + \gamma u = f(x)$ in $B_2(0)$ with any admissible operator $F$ satisfying
`IsAdmissibleOperator a F`. -/
theorem solution_lipschitz_estimate_general {N : ℕ}
    {F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ}
    {a b p γ Λ₀ Λ Mγ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 < p) (hγ : 0 ≤ γ)
    (hΛ₀ : 0 ≤ Λ₀) (hΛ : 0 ≤ Λ) (hMγ : 0 ≤ Mγ) (hF : IsAdmissibleOperator a F)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_bdd : ∀ x ∈ closedBall 0 2, |f x| ≤ Λ₀)
    (hf_lip : ∀ x ∈ closedBall 0 2, ∀ y ∈ closedBall 0 2, |f x - f y| ≤ Λ * ‖x - y‖)
    (hu_cont : ContinuousOn u (closedBall 0 2))
    (hu_bdd : ∀ x ∈ closedBall 0 2, γ * |u x| ≤ Mγ)
    (hu_sol : Viscosity.IsSolutionOn (ball 0 2) (generalOp F b p γ f) u) :
    ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
      |u x - u y| ≤ lipschitzEstConst Mγ p a b Λ₀ Λ * ‖x - y‖ := by
  set L : ℝ := lipschitzEstConst Mγ p a b Λ₀ Λ
  suffices hmono : ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2), u x - u y ≤ L * ‖x - y‖ by
    intro x hx y hy; have h2 := hmono y hy x hx; rw [norm_sub_rev] at h2
    exact abs_le.mpr ⟨by linarith, hmono x hx y hy⟩
  intro x₀ hx₀ y₀ hy₀; by_contra hnot; push Not at hnot
  set C : ℝ := blowUpCutoffConst p; have hC : 0 < C := blowUpCutoffConst_pos hp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hL1 := one_le_lipschitzEstConst Mγ p a b Λ₀ Λ
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hrpow_lift : ∀ {c k : ℝ}, 0 ≤ c → 0 < k → c ^ (1 / k) ≤ L → c ≤ L ^ k :=
    fun {c k} hc hk hle ↦ by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hc _) hle hk.le
      rwa [← Real.rpow_mul hc, one_div_mul_cancel hk.ne', Real.rpow_one] at h
  have hL_cond1 : 2 * (Λ₀ + Mγ) ≤ b * L ^ p :=
    ((div_le_iff₀ hb).mp (hrpow_lift (by positivity) hp0
      ((le_max_right _ _).trans (le_max_left _ _)))).trans_eq (mul_comm _ _)
  have hL_cond2 : 2 * C * a / b ≤ L ^ (p - 1) :=
    hrpow_lift (by positivity) hp1 ((le_max_left _ _).trans (le_max_right _ _))
  have hL_cond3 : 5 * a * (b * C + a * C + Λ + 2 ^ p * b * p * C) / b ^ 2 ≤ L ^ (p - 1) :=
    hrpow_lift (by positivity) hp1 ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨g, hg_c2, hg_half, hg_ge, hg_blow, hg_grad, hg_hess⟩ := exists_blowUpCutoff (N := N) hp
  obtain ⟨α, xHat, yHat, hα1, hxHat, hyHat, hne, _, hu_gt, hmax⟩ :=
    exists_doubling_maximizer hL1 hu_cont hg_c2.continuousOn hg_half hg_ge hg_blow hx₀ hy₀ hnot
  set rHat : ℝ := ‖xHat - yHat‖; set gHat : ℝ := g yHat; set ρHat : ℝ := L * gHat + α * rHat
  have hrHat_pos : 0 < rHat := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgHat_ge := hg_ge yHat hyHat
  have hLgHat_le : L * gHat ≤ ρHat := by dsimp [ρHat]; nlinarith
  have hL_le_ρHat := (le_mul_of_one_le_right hL_pos.le hgHat_ge).trans hLgHat_le
  have hρHat_pos : 0 < ρHat := lt_of_lt_of_le hL_pos hL_le_ρHat
  have hxHat_cl := ball_subset_closedBall hxHat
  have hyHat_cl : yHat ∈ closedBall 0 2 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num) hyHat)
  have hγux : -Mγ ≤ γ * u xHat :=
    (abs_le.mp (by rw [abs_mul, abs_of_nonneg hγ]; exact hu_bdd xHat hxHat_cl)).1
  have hγuy : -Mγ ≤ γ * u yHat :=
    (abs_le.mp (by rw [abs_mul, abs_of_nonneg hγ]; exact hu_bdd yHat hyHat_cl)).1
  have hfx : f xHat ≤ Λ₀ := (abs_le.mp (hf_bdd xHat hxHat_cl)).2
  have hρ_bound : ρHat ^ p * rHat ≤ (2 * a / b) * ρHat :=
    radial_subsolution_rho_bound ha hb hp hL_pos hF hu_sol.1 hxHat hne hgHat_ge (by linarith)
      hγux hfx hL_cond1 fun x hx ↦ by
        have hm := hmax x (ball_subset_closedBall hx) yHat hyHat; linarith
  obtain ⟨hF'_cont, hu_sub', hu_sup'⟩ := generalOp_symm_bridge ha.le hp0 hF hf_lip hu_sol
  have hsub_cl := (Viscosity.isSubsolutionOn_iff_closedUpperSemijet hF'_cont).mp hu_sub'
  have hsup_cl := (Viscosity.isSupersolutionOn_iff_closedLowerSemijet
    (hF'_cont.mono (Set.prod_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) subset_rfl))).mp
    (hu_sup'.mono isOpen_ball (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)))
  let E2 := WithLp 2 (Euc N × Euc N)
  let φ : E2 → ℝ := fun z ↦
    L * g (WithLp.ofLp z).2 * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ +
      (α / 2) * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2
  obtain ⟨hφ_cd, hφ_grad, hφ_hess⟩ := doubling_test_grad_and_hess (L := L) (α := α) (C := C)
    (p := p) hL_pos.le hg_c2 hg_grad hg_hess hyHat (by linarith) hne
  have hmax_loc : IsLocalMaxOn
      (fun z : E2 ↦ u (WithLp.ofLp z).1 + (-u) (WithLp.ofLp z).2 - φ z)
      {z : E2 | (WithLp.ofLp z).1 ∈ ball 0 2 ∧ (WithLp.ofLp z).2 ∈ ball 0 1}
      (WithLp.toLp 2 (xHat, yHat)) :=
    eventually_nhdsWithin_of_forall fun z hz ↦ by
      simpa only [Pi.neg_apply, ← sub_eq_add_neg] using
        hmax (WithLp.ofLp z).1 (ball_subset_closedBall hz.1) (WithLp.ofLp z).2 hz.2
  set e : Euc N := rHat⁻¹ • (xHat - yHat)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrHat_pos, inv_mul_cancel₀ hrHat_pos.ne']
  set p₁ : Euc N := ρHat • e; set p₂ : Euc N := -(ρHat • e) + (L * rHat) • ∇ g yHat
  have hp₁_norm : ‖p₁‖ = ρHat := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρHat_pos, he_norm, mul_one]
  have hp12_norm : ‖p₁ + p₂‖ ≤ L * C * gHat ^ p * rHat := by
    rw [show p₁ + p₂ = (L * rHat) • ∇ g yHat by dsimp [p₁, p₂]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hL_pos hrHat_pos)]
    exact (mul_le_mul_of_nonneg_left (hg_grad yHat hyHat) (by positivity)).trans_eq (by ring)
  have hp₂_norm : ‖-p₂‖ ≤ ρHat + L * C * gHat ^ p * rHat := by
    rw [norm_neg, show p₂ = (p₁ + p₂) - p₁ by abel]; linarith [norm_sub_le (p₁ + p₂) p₁, hp₁_norm]
  set β : ℝ := (b / (2 * a)) * ρHat ^ (p - 1); set s : ℝ := 1 + β * rHat
  have hβ_pos : 0 < β := mul_pos (by positivity) (Real.rpow_pos_of_pos hρHat_pos _)
  have hs_gt : 1 < s := by linarith [mul_pos hβ_pos hrHat_pos]
  set K : ℝ := (s - 1) ^ 2 * (ρHat / rHat) + 2 * (s - 1) * L * C * gHat ^ p +
    L * C * gHat ^ (2 * p - 1) * rHat
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ s - 1 := by linarith
    have : 0 ≤ gHat ^ p := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ gHat ^ (2 * p - 1) := Real.rpow_nonneg (by linarith) _; positivity
  have hlim := crandallIshii_step_ineq ha hγ (by linarith : 0 < s) hK_nn hF hxHat hyHat hu_gt
    hsub_cl hsup_cl hu_cont hφ_cd hφ_grad (hφ_hess s hs_gt) hmax_loc
  set Q : ℝ := 2 * b * p * (ρHat + L * C * gHat ^ p * rHat) ^ (p - 1) * (L * C * gHat ^ p)
  have hpow_diff : -(Q * rHat) ≤ b * ‖p₁‖ ^ p - b * ‖-p₂‖ ^ p := by
    have hmax_le : max ‖p₁‖ ‖-p₂‖ ≤ ρHat + L * C * gHat ^ p * rHat := by
      rw [hp₁_norm]; exact max_le
        (by linarith [show 0 ≤ L * C * gHat ^ p * rHat by positivity]) hp₂_norm
    have hpow_le := Real.rpow_le_rpow (le_trans (norm_nonneg p₁) (le_max_left _ _)) hmax_le hp1.le
    refine (abs_le.mp (by
      rw [← mul_sub, abs_mul, abs_of_pos hb]
      set R₀ := b * p * (ρHat + L * C * gHat ^ p * rHat) ^ (p - 1) * (L * C * gHat ^ p * rHat)
      have hbd : b * |‖p₁‖ ^ p - ‖-p₂‖ ^ p| ≤ R₀ :=
        ((mul_le_mul_of_nonneg_left (abs_rpow_sub_rpow_le hp (norm_nonneg _) (norm_nonneg _))
          hb.le).trans (mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hpow_le hp0.le) ((abs_norm_sub_norm_le p₁ (-p₂)).trans
              (by simpa [sub_neg_eq_add] using hp12_norm))
            (abs_nonneg _) (by positivity)) hb.le)).trans_eq (by dsimp [R₀]; ring)
      linarith [show Q * rHat = 2 * R₀ by dsimp [Q, R₀]; ring, show 0 ≤ R₀ by positivity] :
      |b * ‖p₁‖ ^ p - b * ‖-p₂‖ ^ p| ≤ Q * rHat)).1
  have hcoerc : β * rHat * (b * ρHat ^ p) ≤
      (s ^ 2 - 1) * (b * ‖p₁‖ ^ p - f xHat + γ * u yHat) := by
    have hlow : (b / 2) * ρHat ^ p ≤ b * ρHat ^ p - Λ₀ + γ * u yHat := by
      linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_pos.le hL_le_ρHat hp0.le) hb.le]
    have h1 : β * rHat * (b * ρHat ^ p) ≤
        β * (2 + β * rHat) * rHat * (b * ρHat ^ p - Λ₀ + γ * u yHat) :=
      (show β * rHat * (b * ρHat ^ p) = (β * 2 * rHat) * ((b / 2) * ρHat ^ p) by ring) ▸
        mul_le_mul (by nlinarith) hlow (by positivity) (by positivity)
    rw [show s ^ 2 - 1 = β * (2 + β * rHat) * rHat by dsimp [s]; ring, hp₁_norm]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hK_eq : K =
      (β ^ 2 * ρHat + 2 * β * L * C * gHat ^ p + L * C * gHat ^ (2 * p - 1)) * rHat := by
    dsimp [K, s]; field_simp [hrHat_pos.ne']; ring
  have hf_diff : -(Λ * rHat) ≤ f yHat - f xHat := by
    linarith [(abs_le.mp (hf_lip xHat hxHat_cl yHat hyHat_cl)).2]
  exact lipschitz_alg_contradiction ha hb hp hΛ hC hL1 hrHat_pos hgHat_ge hLgHat_le hρ_bound
    hL_cond2 hL_cond3 (nonpos_of_mul_nonpos_left (by
      have hsum : -a * K + β * rHat * (b * ρHat ^ p) + (-(Q * rHat)) + (-(Λ * rHat)) ≤ 0 := by
        linarith
      rw [hK_eq] at hsum; linarith) hrHat_pos)

/-- Interior Lipschitz estimate on $B_{1/2}(0)$ for continuous viscosity solutions of the scaled
ordered-eigenvalue equation $-a \lambda_i(D^2 u) + b |Du|^p + \gamma u = f(x)$ in $B_2(0)$. -/
theorem solution_lipschitz_estimate {N : ℕ} (i : Fin N)
    {a b p γ Λ₀ Λ Mγ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 < p) (hγ : 0 ≤ γ)
    (hΛ₀ : 0 ≤ Λ₀) (hΛ : 0 ≤ Λ) (hMγ : 0 ≤ Mγ)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_bdd : ∀ x ∈ closedBall 0 2, |f x| ≤ Λ₀)
    (hf_lip : ∀ x ∈ closedBall 0 2, ∀ y ∈ closedBall 0 2, |f x - f y| ≤ Λ * ‖x - y‖)
    (hu_cont : ContinuousOn u (closedBall 0 2))
    (hu_bdd : ∀ x ∈ closedBall 0 2, γ * |u x| ≤ Mγ)
    (hu_sol : Viscosity.IsSolutionOn (ball 0 2) (scaledEigOp i a b p γ f) u) :
    ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
      |u x - u y| ≤ lipschitzEstConst Mγ p a b Λ₀ Λ * ‖x - y‖ :=
  solution_lipschitz_estimate_general ha hb hp hγ hΛ₀ hΛ hMγ
    (isAdmissibleOperator_scaled_eigVal ha.le i) hf_bdd hf_lip hu_cont hu_bdd
    (hu_sol.congr (fun _ _ _ _ _ ↦ by simp [scaledEigOp_apply, generalOp_apply]) fun _ _ ↦ rfl)

end InteriorLipschitz

/-! ### Section 4: Rescaled Interior Equi-Lipschitz Estimate on Arbitrary Balls -/

section RescalingCorollary

private lemma isSubsolutionOn_comp_affine {N : ℕ} {Ω : Set (Euc N)}
    {F : Euc N → ℝ → Euc N → (Euc N →L[ℝ] Euc N) → ℝ} {u : Euc N → ℝ}
    (x₀ : Euc N) {r : ℝ} (hr : 0 < r) (h : Viscosity.IsSubsolutionOn Ω F u) :
    Viscosity.IsSubsolutionOn ((fun z ↦ x₀ + r • z) ⁻¹' Ω)
      (fun z v q X ↦ F (x₀ + r • z) v (r⁻¹ • q) ((r ^ (-2 : ℝ)) • X))
      (fun z ↦ u (x₀ + r • z)) := by
  intro z hz φ hφ ht; rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  let T : Euc N → Euc N := fun y ↦ r⁻¹ • (y - x₀); let x : Euc N := x₀ + r • z
  have hTx : T x = z := by
    dsimp [T, x]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hST : ∀ y : Euc N, x₀ + r • T y = y := fun y ↦ by
    dsimp [T]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hT_cd : ContDiff ℝ 2 T := by dsimp [T]; fun_prop
  have hT_fd : ∀ y : Euc N, HasFDerivAt T (r⁻¹ • ContinuousLinearMap.id ℝ (Euc N)) y := fun y ↦
    ((hasFDerivAt_id y).sub_const x₀).const_smul r⁻¹
  have hT_lim : Tendsto T (𝓝[Ω] x) (𝓝[(fun w ↦ x₀ + r • w) ⁻¹' Ω] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hTx ▸ hT_cd.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy ↦ by change x₀ + r • T y ∈ Ω; rwa [hST])
  have hres := h x hz (φ ∘ T) ((hTx.symm ▸ hφ).comp x hT_cd.contDiffAt)
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hz, by simpa [Function.comp_apply, hTx] using ht.2.1,
      (hT_lim.eventually ht.2.2).mono fun y hy ↦ by simpa [Function.comp_apply, hST] using hy⟩)
  have hgrad_at : ∀ y : Euc N, DifferentiableAt ℝ φ (T y) → ∇ (φ ∘ T) y = r⁻¹ • ∇ φ (T y) :=
    fun y hy ↦ (hasGradientAt_iff_hasFDerivAt.mpr
      (((hasGradientAt_iff_hasFDerivAt.mp hy.hasGradientAt).comp y (hT_fd y)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
            InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
            real_inner_smul_right]))).gradient
  have hgrad_x : ∇ (φ ∘ T) x = r⁻¹ • ∇ φ z := by
    rw [hgrad_at x (by rw [hTx]; exact hφ.differentiableAt (by norm_num)), hTx]
  have hhess_x : TauCeti.hessianOperator (φ ∘ T) x =
      (r ^ (-2 : ℝ)) • TauCeti.hessianOperator φ z := by
    rw [← TauCeti.fderiv_gradient]
    have hev_grad : ∇ (φ ∘ T) =ᶠ[𝓝 x] fun y ↦ r⁻¹ • ∇ φ (T y) :=
      ((hTx ▸ hT_cd.continuous.continuousAt.tendsto).eventually
        ((hφ.eventually (by norm_num)).mono fun _ hw ↦ hw.differentiableAt (by norm_num))).mono
        hgrad_at
    rw [((((by rw [hTx]; exact hasFDerivAt_gradient_of_contDiffAt hφ :
      HasFDerivAt (∇ φ) (TauCeti.hessianOperator φ z) (T x)).comp x (hT_fd x)).const_smul
        r⁻¹).congr_of_eventuallyEq hev_grad).fderiv]
    ext v; have hpow : r⁻¹ * r⁻¹ = r ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast,
        sq, mul_inv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_smul, hpow]
  rwa [hgrad_x, hhess_x] at hres

private lemma isSupersolutionOn_comp_affine {N : ℕ} {Ω : Set (Euc N)}
    {F : Euc N → ℝ → Euc N → (Euc N →L[ℝ] Euc N) → ℝ} {u : Euc N → ℝ}
    (x₀ : Euc N) {r : ℝ} (hr : 0 < r) (h : Viscosity.IsSupersolutionOn Ω F u) :
    Viscosity.IsSupersolutionOn ((fun z ↦ x₀ + r • z) ⁻¹' Ω)
      (fun z v q X ↦ F (x₀ + r • z) v (r⁻¹ • q) ((r ^ (-2 : ℝ)) • X))
      (fun z ↦ u (x₀ + r • z)) := by
  rw [Viscosity.isSupersolutionOn_iff_isSubsolutionOn_neg] at h ⊢
  exact (isSubsolutionOn_comp_affine x₀ hr h).congr (fun _ _ _ _ _ ↦ by simp only [smul_neg])
    fun _ _ ↦ rfl

/-- Uniform interior Lipschitz constant on $B_{r/2}(x_0)$ obtained by rescaling
`lipschitzEstConst` from $B_2(0)$ to $B_{2r}(x_0)$. -/
def localLipschitzEstConst (r Mγ p Λ₀ Λ : ℝ) : ℝ :=
  r⁻¹ * lipschitzEstConst Mγ p (r ^ (-2 : ℝ)) (r ^ (-p)) Λ₀ (Λ * r)

/-- Unfolding equality for `localLipschitzEstConst`. -/
theorem localLipschitzEstConst_def (r Mγ p Λ₀ Λ : ℝ) :
    localLipschitzEstConst r Mγ p Λ₀ Λ =
      r⁻¹ * lipschitzEstConst Mγ p (r ^ (-2 : ℝ)) (r ^ (-p)) Λ₀ (Λ * r) := by
  rw [localLipschitzEstConst]

/-- Positivity of `localLipschitzEstConst` for $r > 0$. -/
theorem localLipschitzEstConst_pos {r : ℝ} (hr : 0 < r) (Mγ p Λ₀ Λ : ℝ) :
    0 < localLipschitzEstConst r Mγ p Λ₀ Λ := by
  rw [localLipschitzEstConst_def]
  exact mul_pos (inv_pos.mpr hr) (lipschitzEstConst_pos Mγ p (r ^ (-2 : ℝ)) (r ^ (-p)) Λ₀ (Λ * r))

/-- Rescaled interior equi-Lipschitz estimate on $B_{r/2}(x_0)$ for continuous viscosity solutions
of $-\lambda_i(D^2 u) + |Du|^p + \gamma u = f(x)$ on $B_{2r}(x_0)$, with Lipschitz constant
depending only on $(r, M_\gamma, p, \Lambda_0, \Lambda)$. -/
theorem solution_local_equiLipschitz_ball {N : ℕ} (i : Fin N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r p γ Λ₀ Λ Mγ : ℝ}
    (hr : 0 < r) (hp : 1 < p) (hγ : 0 ≤ γ) (hΛ₀ : 0 ≤ Λ₀) (hΛ : 0 ≤ Λ) (hMγ : 0 ≤ Mγ)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_bdd : ∀ x ∈ closedBall x₀ (2 * r), |f x| ≤ Λ₀)
    (hf_lip : ∀ x ∈ closedBall x₀ (2 * r), ∀ y ∈ closedBall x₀ (2 * r), |f x - f y| ≤ Λ * ‖x - y‖)
    (hu_cont : ContinuousOn u (closedBall x₀ (2 * r)))
    (hu_bdd : ∀ x ∈ closedBall x₀ (2 * r), γ * |u x| ≤ Mγ)
    (hu_sol : Viscosity.IsSolutionOn (ball x₀ (2 * r)) (eigOp i p γ f) u) :
    ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
      |u x - u y| ≤ localLipschitzEstConst r Mγ p Λ₀ Λ * ‖x - y‖ := by
  let S : Euc N → Euc N := fun z ↦ x₀ + r • z
  have hS_cl : ∀ z ∈ closedBall 0 2, S z ∈ closedBall x₀ (2 * r) := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rw [show S z - x₀ = r • z by dsimp [S]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [sub_zero] at hz; nlinarith
  have hpre : S ⁻¹' ball x₀ (2 * r) = ball 0 2 := by
    ext z; simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero]
    rw [show S z - x₀ = r • z by dsimp [S]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hcongr : ∀ z ∈ ball 0 2, ∀ v q X,
      eigOp i p γ f (S z) v (r⁻¹ • q) ((r ^ (-2 : ℝ)) • X) =
        scaledEigOp i (r ^ (-2 : ℝ)) (r ^ (-p)) p γ (fun w ↦ f (S w)) z v q X :=
    fun _ _ _ q _ ↦ by
      simp only [eigOp_apply, scaledEigOp_apply, eigVal_def]
      rw [Viscosity.orderedEig_smul_nonneg _ i (Real.rpow_nonneg hr.le _), norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg q), Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le]
  have hest := solution_lipschitz_estimate i (Real.rpow_pos_of_pos hr (-2 : ℝ))
    (Real.rpow_pos_of_pos hr (-p)) hp hγ hΛ₀ (mul_nonneg hΛ hr.le) hMγ
    (fun z hz ↦ hf_bdd (S z) (hS_cl z hz))
    (fun z₁ hz₁ z₂ hz₂ ↦ by
      have h := hf_lip (S z₁) (hS_cl z₁ hz₁) (S z₂) (hS_cl z₂ hz₂)
      rw [show S z₁ - S z₂ = r • (z₁ - z₂) by dsimp [S]; rw [smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h; linarith)
    (hu_cont.comp (by fun_prop : Continuous S).continuousOn hS_cl)
    (fun z hz ↦ hu_bdd (S z) (hS_cl z hz))
    ⟨(hpre ▸ isSubsolutionOn_comp_affine x₀ hr hu_sol.1).congr hcongr fun _ _ ↦ rfl,
      (hpre ▸ isSupersolutionOn_comp_affine x₀ hr hu_sol.2).congr hcongr fun _ _ ↦ rfl⟩
  intro x hx y hy; set z₁ := r⁻¹ • (x - x₀); set z₂ := r⁻¹ • (y - x₀)
  have hz_mem : ∀ w ∈ ball x₀ (r / 2), r⁻¹ • (w - x₀) ∈ ball 0 (1 / 2) := fun w hw ↦ by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_eq_norm] using hw : ‖w - x₀‖ < r / 2)
      (inv_pos.mpr hr)).trans_eq (by field_simp [hr.ne'])
  have hSinv : ∀ w, S (r⁻¹ • (w - x₀)) = w := fun w ↦ by
    dsimp [S]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have h := hest z₁ (hz_mem x hx) z₂ (hz_mem y hy); simp only [Function.comp_apply] at h
  rw [hSinv x, hSinv y, show ‖z₁ - z₂‖ = r⁻¹ * ‖x - y‖ by
    rw [show z₁ - z₂ = r⁻¹ • (x - y) by dsimp [z₁, z₂]; rw [← smul_sub]; congr 1; abel,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]] at h
  rw [localLipschitzEstConst_def]; linarith

end RescalingCorollary

end Papers.arxiv_2608_02198
