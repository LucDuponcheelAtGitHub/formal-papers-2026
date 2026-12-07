module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, "Generalised hyperbolic
   polynomials: combinatorial interpretation and real-rootedness", arXiv:2610.37931,
   https://arxiv.org/abs/2610.37931. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37931.CombinatorialInterp
public import Papers.arxiv_2610_37931.TreeBijections
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalised Hyperbolic Differential System, Maclaurin Expansions, and Special Cases

This module formalizes the analytic and differential-equation results of Sections 1, 1.2, and 2.1 of
Bishal Deb, *Generalised hyperbolic polynomials: combinatorial interpretation and real-rootedness*
(`arXiv:2610.37931v1`):

* The $(p, q)$-hyperbolic ODE system `\eqref{eq.pqODE}`, its conservation law
  `\eqref{eq.firstcurve}` $b q \, x(t)^p - a p \, y(t)^q = b q \, x_0^p - a p \, y_0^q$, the
  generalised Lamé curve `\eqref{eq.curve}` $x(t)^p / c - y(t)^q / d = 1$, and its rescaling
  parameterisation in terms of $(\cosh_{p, q}, \sinh_{p, q})$.
* Uniqueness of solutions $(\cosh_{p, q}, \sinh_{p, q})$ on open intervals containing `0` via
  Picard–Lindelöf / Gronwall uniqueness, equality $(\cosh_{2, 2}, \sinh_{2, 2}) = (\cosh, \sinh)$,
  and higher-derivative identities `\eqref{eq.higher.derivative}` expressing
  $\frac{d^n}{dt^n}\cosh_{p, q}(t)$ and $\frac{d^n}{dt^n}\sinh_{p, q}(t)$ via
  $X_n^{\langle p, q \rangle}$ and $X_n^{\langle q, p \rangle}$.
* Convergent Maclaurin expansions `\eqref{eq.maclaurin}` and combinatorial exponential generating
  function expansions for $\cosh_{p, q}$ and $\sinh_{p, q}$
  near $t = 0$.
* Special-case identities from Section 2.1: the $p = q$ multifactorial formula
  $X_n^{\langle p, p \rangle}(1, 1) = |\mathcal{T}_n^{\langle p - 1, p - 1 \rangle}| =
  \prod_{j = 0}^{n - 1} (1 + (p - 2) j)$, derivative shifts for $p = 2$ and $q = 2$, and the
  Kuba–Panholzer first-order differential equation $(F'(t))^2 = 2\Phi(F(t))$ for
  $F(t) = \cosh_{k + 1, 2}(t) - 1$.

## Main declarations

* `Papers.arxiv_2610_37931.GenHyperbolic.IsPQHyperbolicSol`,
  `GenHyperbolic.pqHyperbolicSol_conservation`, `GenHyperbolic.pqHyperbolicSol_lame_curve`.
* `Papers.arxiv_2610_37931.GenHyperbolic.IsGenHyperbolicPair`,
  `GenHyperbolic.isGenHyperbolicPair_unique_of_isOpen`,
  `GenHyperbolic.isGenHyperbolicPair_cosh_sinh`,
  `GenHyperbolic.iteratedDeriv_genHyperbolicPair_fst`,
  `GenHyperbolic.iteratedDeriv_genHyperbolicPair_snd`.
* `Papers.arxiv_2610_37931.GenHyperbolic.coshPQSeries`, `GenHyperbolic.sinhPQSeries`,
  `GenHyperbolic.isGenHyperbolicPair_series`,
  `GenHyperbolic.coshPQSeries_eq_tsum_evenFullTree`,
  `GenHyperbolic.sinhPQSeries_eq_tsum_oddFullTree`.
* `Papers.arxiv_2610_37931.GenHyperbolic.eval_one_one_genHypPoly_diag_eq_prod`,
  `GenHyperbolic.card_arityParityTree_diag_eq_prod`,
  `GenHyperbolic.kubaPanholzerPhi`,
  `GenHyperbolic.isGenHyperbolicPair_kubaPanholzer_ode`.
-/

@[expose] public section

namespace Papers.arxiv_2610_37931

namespace GenHyperbolic

/-! ### Conservation law and generalised Lamé curve for the $(p, q)$-hyperbolic system -/

/-- A pair of real functions `(x, y)` solves the $(p, q)$-hyperbolic system `\eqref{eq.pqODE}`
with parameters `(a, b)` on an open set `I ⊆ ℝ` when $x'(t) = a \, y(t)^{q - 1}$ and
$y'(t) = b \, x(t)^{p - 1}$ for all `t ∈ I`. -/
def IsPQHyperbolicSol (p q : ℕ) (a b : ℝ) (I : Set ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (a * (y t) ^ (q - 1)) t ∧ HasDerivAt y (b * (x t) ^ (p - 1)) t

private lemma convex_isConst_of_hasDerivAt_zero {I : Set ℝ} (hI : Convex ℝ I) (hopen : IsOpen I)
    {g : ℝ → ℝ} (hg : ∀ t ∈ I, HasDerivAt g 0 t) {t : ℝ} (ht : t ∈ I) (ht0 : (0 : ℝ) ∈ I) :
    g t = g 0 := by
  refine hI.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht ht0
  have hfd : HasFDerivWithinAt g (0 : ℝ →L[ℝ] ℝ) I s := by
    simpa [hasDerivAt_iff_hasFDerivAt] using (hg s hs).hasFDerivAt.hasFDerivWithinAt
  exact hfd.fderivWithin (hopen.uniqueDiffOn s hs)

/-- Conservation law `\eqref{eq.firstcurve}`: any solution `(x, y)` of the $(p, q)$-hyperbolic
system on a convex open interval `I` containing `0` satisfies
$b q \, x(t)^p - a p \, y(t)^q = b q \, x(0)^p - a p \, y(0)^q$. -/
theorem pqHyperbolicSol_conservation {p q : ℕ} {a b : ℝ}
    {I : Set ℝ} (hI : Convex ℝ I) (hopen : IsOpen I) (ht0 : (0 : ℝ) ∈ I)
    {x y : ℝ → ℝ} (hsol : IsPQHyperbolicSol p q a b I x y) {t : ℝ} (ht : t ∈ I) :
    b * (q : ℝ) * (x t) ^ p - a * (p : ℝ) * (y t) ^ q =
      b * (q : ℝ) * (x 0) ^ p - a * (p : ℝ) * (y 0) ^ q := by
  let g : ℝ → ℝ := fun s ↦ b * (q : ℝ) * (x s) ^ p - a * (p : ℝ) * (y s) ^ q
  change g t = g 0
  refine convex_isConst_of_hasDerivAt_zero hI hopen (fun s hs ↦ ?_) ht ht0
  obtain ⟨hx, hy⟩ := hsol s hs
  have hxp : HasDerivAt (fun u ↦ (x u) ^ p) ((p : ℝ) * (x s) ^ (p - 1) * (a * (y s) ^ (q - 1))) s :=
    hx.pow p
  have hyq : HasDerivAt (fun u ↦ (y u) ^ q) ((q : ℝ) * (y s) ^ (q - 1) * (b * (x s) ^ (p - 1))) s :=
    hy.pow q
  have hcomb : HasDerivAt g
      (b * (q : ℝ) * ((p : ℝ) * (x s) ^ (p - 1) * (a * (y s) ^ (q - 1))) -
        a * (p : ℝ) * ((q : ℝ) * (y s) ^ (q - 1) * (b * (x s) ^ (p - 1)))) s :=
    (hxp.const_mul (b * (q : ℝ))).sub (hyq.const_mul (a * (p : ℝ)))
  convert hcomb using 1
  ring

/-- Generalised Lamé curve `\eqref{eq.curve}`: when $c = x(0)^p - \frac{a p}{b q} y(0)^q \ne 0$
and $d = \frac{b q}{a p} x(0)^p - y(0)^q \ne 0$, any solution of the $(p, q)$-hyperbolic system
lies on $x(t)^p / c - y(t)^q / d = 1$. -/
theorem pqHyperbolicSol_lame_curve {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a b c d x0 y0 : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (_hd : d ≠ 0)
    (hc_eq : c = x0 ^ p - (a * (p : ℝ)) / (b * (q : ℝ)) * y0 ^ q)
    (hd_eq : d = (b * (q : ℝ)) / (a * (p : ℝ)) * x0 ^ p - y0 ^ q)
    {I : Set ℝ} (hI : Convex ℝ I) (hopen : IsOpen I) (ht0 : (0 : ℝ) ∈ I)
    {x y : ℝ → ℝ} (hsol : IsPQHyperbolicSol p q a b I x y)
    (hx0 : x 0 = x0) (hy0 : y 0 = y0) {t : ℝ} (ht : t ∈ I) :
    (x t) ^ p / c - (y t) ^ q / d = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcons := pqHyperbolicSol_conservation hI hopen ht0 hsol ht
  rw [hx0, hy0] at hcons
  have hc' : b * (q : ℝ) * x0 ^ p - a * (p : ℝ) * y0 ^ q ≠ 0 := by
    intro hzero
    apply hc
    rw [hc_eq]
    field_simp [hb, hq0]
    linarith
  have h1 : (x t) ^ p / c =
      (b * (q : ℝ) * (x t) ^ p) / (b * (q : ℝ) * x0 ^ p - a * (p : ℝ) * y0 ^ q) := by
    rw [hc_eq]
    field_simp [hb, hq0]
  have h2 : (y t) ^ q / d =
      (a * (p : ℝ) * (y t) ^ q) / (b * (q : ℝ) * x0 ^ p - a * (p : ℝ) * y0 ^ q) := by
    rw [hd_eq]
    field_simp [ha, hp0]
  rw [h1, h2, ← sub_div, hcons, div_self hc']

/-! ### The canonical pair $(\cosh_{p, q}, \sinh_{p, q})$, uniqueness, and higher derivatives -/

/-- Definition (Section 1.2): a pair `(C, S)` is a $(p, q)$-hyperbolic function pair on `I` when
$C(0) = 1$, $S(0) = 0$, $C'(t) = S(t)^{q - 1}$, and $S'(t) = C(t)^{p - 1}$ for all `t ∈ I`. -/
def IsGenHyperbolicPair (p q : ℕ) (I : Set ℝ) (C S : ℝ → ℝ) : Prop :=
  C 0 = 1 ∧ S 0 = 0 ∧ IsPQHyperbolicSol p q 1 1 I C S

/-- Fundamental identity $\cosh_{p, q}(t)^p - \frac{p}{q}\sinh_{p, q}(t)^q = 1$. -/
theorem genHyperbolicPair_curve {p q : ℕ} (_hp : 1 ≤ p) (hq : 1 ≤ q)
    {I : Set ℝ} (hI : Convex ℝ I) (hopen : IsOpen I) (ht0 : (0 : ℝ) ∈ I)
    {C S : ℝ → ℝ} (hpair : IsGenHyperbolicPair p q I C S) {t : ℝ} (ht : t ∈ I) :
    (C t) ^ p - ((p : ℝ) / (q : ℝ)) * (S t) ^ q = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcons := pqHyperbolicSol_conservation hI hopen ht0 hpair.2.2 ht
  rw [hpair.1, hpair.2.1] at hcons
  simp only [one_mul, one_pow, zero_pow (by omega : q ≠ 0), mul_zero, sub_zero] at hcons
  field_simp at hcons ⊢
  linarith

/-- Rescaling parameterisation (Section 1.2): for $c, d > 0$, setting
$x(t) = c^{1/p} \cosh_{p, q}(t)$ and $y(t) = (p d / q)^{1/q} \sinh_{p, q}(t)$ parameterises the
generalised Lamé curve $x(t)^p / c - y(t)^q / d = 1$. -/
theorem genHyperbolicPair_rescaled_curve {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {I : Set ℝ} (hI : Convex ℝ I) (hopen : IsOpen I) (ht0 : (0 : ℝ) ∈ I)
    {C S : ℝ → ℝ} (hpair : IsGenHyperbolicPair p q I C S) {t : ℝ} (ht : t ∈ I) :
    (c ^ ((1 : ℝ) / (p : ℝ)) * C t) ^ p / c -
      (((p : ℝ) * d / (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) * S t) ^ q / d = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcp : (c ^ ((1 : ℝ) / (p : ℝ))) ^ p = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, one_div_mul_cancel hp0, Real.rpow_one]
  have hdy_nonneg : 0 ≤ (p : ℝ) * d / (q : ℝ) := by positivity
  have hdq : (((p : ℝ) * d / (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ))) ^ q = (p : ℝ) * d / (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdy_nonneg, one_div_mul_cancel hq0, Real.rpow_one]
  rw [mul_pow, hcp, mul_pow, hdq]
  have hcurve := genHyperbolicPair_curve hp hq hI hopen ht0 hpair ht
  field_simp [hc.ne', hd.ne', hq0] at hcurve ⊢
  linarith

/-- For $p = q = 2$, $(\cosh, \sinh)$ is a global $(2, 2)$-hyperbolic pair on `ℝ`. -/
theorem isGenHyperbolicPair_cosh_sinh :
    IsGenHyperbolicPair 2 2 Set.univ Real.cosh Real.sinh := by
  refine ⟨Real.cosh_zero, Real.sinh_zero, fun t _ ↦ ?_⟩
  simp only [Nat.reduceSub, pow_one, one_mul]
  exact ⟨Real.hasDerivAt_cosh t, Real.hasDerivAt_sinh t⟩

private lemma pow_lipschitzOn_closedBall (k : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∀ x ∈ Metric.closedBall (0 : ℝ) M, ∀ y ∈ Metric.closedBall (0 : ℝ) M,
      ‖x ^ k - y ^ k‖ ≤ ((k : ℝ) * M ^ (k - 1)) * ‖x - y‖ := by
  intro x hx y hy
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hsplit]
    have h1 : |x ^ k| ≤ M ^ k := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx k
    have h2 : |x ^ k - y ^ k| ≤ ((k : ℝ) * M ^ (k - 1)) * |x - y| := ih
    have h3 : |y| * (((k : ℝ) * M ^ (k - 1)) * |x - y|) ≤
        M * (((k : ℝ) * M ^ (k - 1)) * |x - y|) := by
      gcongr
    have h4 : (k : ℝ) * (M * M ^ (k - 1)) ≤ (k : ℝ) * M ^ k := by
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]
        rw [← pow_succ']
    calc
      |(x - y) * x ^ k + y * (x ^ k - y ^ k)|
          ≤ |(x - y) * x ^ k| + |y * (x ^ k - y ^ k)| := abs_add_le _ _
      _ = |x - y| * |x ^ k| + |y| * |x ^ k - y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ |x - y| * M ^ k + M * (((k : ℝ) * M ^ (k - 1)) * |x - y|) := by
          gcongr
      _ = (M ^ k + (k : ℝ) * (M * M ^ (k - 1))) * |x - y| := by ring
      _ ≤ (M ^ k + (k : ℝ) * M ^ k) * |x - y| := by gcongr
      _ = (↑(k + 1) * M ^ k) * |x - y| := by push_cast; ring

/-- Uniqueness of solutions `(C, S)` to the $(p, q)$-hyperbolic system on any open interval
`(a, b)` containing `0`. -/
theorem isGenHyperbolicPair_unique_of_mem_Ioo {p q : ℕ}
    {a b : ℝ} (hab : (0 : ℝ) ∈ Set.Ioo a b)
    {C₁ S₁ C₂ S₂ : ℝ → ℝ}
    (h1 : IsGenHyperbolicPair p q (Set.Ioo a b) C₁ S₁)
    (h2 : IsGenHyperbolicPair p q (Set.Ioo a b) C₂ S₂) :
    Set.EqOn C₁ C₂ (Set.Ioo a b) ∧ Set.EqOn S₁ S₂ (Set.Ioo a b) := by
  suffices hpair : Set.EqOn (fun t ↦ (C₁ t, S₁ t)) (fun t ↦ (C₂ t, S₂ t)) (Set.Ioo a b) from
    ⟨fun t ht ↦ congrArg Prod.fst (hpair ht), fun t ht ↦ congrArg Prod.snd (hpair ht)⟩
  intro t' ht'
  let α : ℝ := (a + min 0 t') / 2
  let β : ℝ := (max 0 t' + b) / 2
  have hα_gt : a < α := by
    have : a < min 0 t' := lt_min hab.1 ht'.1
    dsimp only [α]; linarith
  have hα_lt0 : α < 0 := by
    have : min 0 t' ≤ 0 := min_le_left 0 t'
    have : a < min 0 t' := lt_min hab.1 ht'.1
    dsimp only [α]; linarith
  have hα_ltt : α < t' := by
    have : min 0 t' ≤ t' := min_le_right 0 t'
    have : a < min 0 t' := lt_min hab.1 ht'.1
    dsimp only [α]; linarith
  have hβ_lt : β < b := by
    have : max 0 t' < b := max_lt hab.2 ht'.2
    dsimp only [β]; linarith
  have hβ_gt0 : 0 < β := by
    have : 0 ≤ max 0 t' := le_max_left 0 t'
    have : max 0 t' < b := max_lt hab.2 ht'.2
    dsimp only [β]; linarith
  have hβ_gtt : t' < β := by
    have : t' ≤ max 0 t' := le_max_right 0 t'
    have : max 0 t' < b := max_lt hab.2 ht'.2
    dsimp only [β]; linarith
  have hsub : Set.Icc α β ⊆ Set.Ioo a b := fun s hs ↦
    ⟨lt_of_lt_of_le hα_gt hs.1, lt_of_le_of_lt hs.2 hβ_lt⟩
  have hIoo_sub : Set.Ioo α β ⊆ Set.Ioo a b := Set.Ioo_subset_Icc_self.trans hsub
  have hcont₁ : ContinuousOn (fun t ↦ (C₁ t, S₁ t)) (Set.Icc α β) :=
    (HasDerivAt.continuousOn fun t ht ↦ (h1.2.2 t (hsub ht)).1).prodMk
      (HasDerivAt.continuousOn fun t ht ↦ (h1.2.2 t (hsub ht)).2)
  have hcont₂ : ContinuousOn (fun t ↦ (C₂ t, S₂ t)) (Set.Icc α β) :=
    (HasDerivAt.continuousOn fun t ht ↦ (h2.2.2 t (hsub ht)).1).prodMk
      (HasDerivAt.continuousOn fun t ht ↦ (h2.2.2 t (hsub ht)).2)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
  let M : ℝ := max 1 (max M₁ M₂)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_nonneg : 0 ≤ M := by linarith
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ u ↦ (u.2 ^ (q - 1), u.1 ^ (p - 1))
  let L : ℝ := max (((q - 1 : ℕ) : ℝ) * M ^ (q - 2)) (((p - 1 : ℕ) : ℝ) * M ^ (p - 2))
  have hL_nonneg : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  let K : NNReal := ⟨L, hL_nonneg⟩
  have hv_lip : ∀ t ∈ Set.Ioo α β, LipschitzOnWith K (v t) (Metric.closedBall (0 : ℝ × ℝ) M) := by
    intro _ _
    refine LipschitzOnWith.of_dist_le_mul fun u hu w hw ↦ ?_
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, sup_le_iff] at hu hw
    rw [dist_eq_norm, Prod.norm_def, sup_le_iff]
    constructor
    · have hq_lip := pow_lipschitzOn_closedBall (q - 1) M hM1 u.2
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2) w.2
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2)
      have hLq : ((q - 1 : ℕ) : ℝ) * M ^ (q - 2) ≤ (K : ℝ) :=
        le_max_left (((q - 1 : ℕ) : ℝ) * M ^ (q - 2)) (((p - 1 : ℕ) : ℝ) * M ^ (p - 2))
      calc
        ‖u.2 ^ (q - 1) - w.2 ^ (q - 1)‖
            ≤ (((q - 1 : ℕ) : ℝ) * M ^ (q - 1 - 1)) * ‖u.2 - w.2‖ := hq_lip
        _ ≤ (K : ℝ) * ‖u.2 - w.2‖ := by
          rw [Nat.sub_sub]
          exact mul_le_mul_of_nonneg_right hLq (norm_nonneg _)
        _ ≤ (K : ℝ) * dist u w := by
          rw [dist_eq_norm, Prod.norm_def]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hL_nonneg
    · have hp_lip := pow_lipschitzOn_closedBall (p - 1) M hM1 u.1
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1) w.1
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hw.1)
      have hLp : ((p - 1 : ℕ) : ℝ) * M ^ (p - 2) ≤ (K : ℝ) :=
        le_max_right (((q - 1 : ℕ) : ℝ) * M ^ (q - 2)) (((p - 1 : ℕ) : ℝ) * M ^ (p - 2))
      calc
        ‖u.1 ^ (p - 1) - w.1 ^ (p - 1)‖
            ≤ (((p - 1 : ℕ) : ℝ) * M ^ (p - 1 - 1)) * ‖u.1 - w.1‖ := hp_lip
        _ ≤ (K : ℝ) * ‖u.1 - w.1‖ := by
          rw [Nat.sub_sub]
          exact mul_le_mul_of_nonneg_right hLp (norm_nonneg _)
        _ ≤ (K : ℝ) * dist u w := by
          rw [dist_eq_norm, Prod.norm_def]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) hL_nonneg
  have hsol1 : ∀ t ∈ Set.Ioo α β,
      HasDerivAt (fun s ↦ (C₁ s, S₁ s)) (v t (C₁ t, S₁ t)) t ∧
        (C₁ t, S₁ t) ∈ Metric.closedBall (0 : ℝ × ℝ) M := by
    intro t ht
    refine ⟨hasDerivAt_iff_hasFDerivAt.mpr ?_, ?_⟩
    · convert (h1.2.2 t (hIoo_sub ht)).1.hasFDerivAt.prodMk
        (h1.2.2 t (hIoo_sub ht)).2.hasFDerivAt using 1
      refine ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp [v]
    · simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hM₁ t (Set.Ioo_subset_Icc_self ht))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  have hsol2 : ∀ t ∈ Set.Ioo α β,
      HasDerivAt (fun s ↦ (C₂ s, S₂ s)) (v t (C₂ t, S₂ t)) t ∧
        (C₂ t, S₂ t) ∈ Metric.closedBall (0 : ℝ × ℝ) M := by
    intro t ht
    refine ⟨hasDerivAt_iff_hasFDerivAt.mpr ?_, ?_⟩
    · convert (h2.2.2 t (hIoo_sub ht)).1.hasFDerivAt.prodMk
        (h2.2.2 t (hIoo_sub ht)).2.hasFDerivAt using 1
      refine ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp [v]
    · simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hM₂ t (Set.Ioo_subset_Icc_self ht))
        (le_trans (le_max_right _ _) (le_max_right _ _))
  have heq0 : (C₁ 0, S₁ 0) = (C₂ 0, S₂ 0) := by
    simp [h1.1, h1.2.1, h2.1, h2.2.1]
  exact ODE_solution_unique_of_mem_Ioo hv_lip ⟨hα_lt0, hβ_gt0⟩ hsol1 hsol2 heq0
    ⟨hα_ltt, hβ_gtt⟩

/-! ### Higher derivatives of $(\cosh_{p, q}, \sinh_{p, q})$ -/

/-- Differentiating any polynomial $P(C(t), S(t))$ along a $(p, q)$-hyperbolic pair applies
$\Delta^{\langle p, q \rangle}$ to $P$. -/
theorem hasDerivAt_aeval_genHyperbolicPair {p q : ℕ} {I : Set ℝ} {C S : ℝ → ℝ}
    (hsol : IsPQHyperbolicSol p q 1 1 I C S) (P : MvPolynomial (Fin 2) ℝ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ MvPolynomial.aeval ![C s, S s] P)
      (MvPolynomial.aeval ![C t, S t] (deltaOp ℝ p q P)) t := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add]
    exact ih₁.add ih₂
  | monomial e r =>
    have haeval : ∀ s, MvPolynomial.aeval ![C s, S s] (MvPolynomial.monomial e r) =
        r * (C s ^ (e 0) * S s ^ (e 1)) := by
      intro s
      rw [MvPolynomial.aeval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fin.prod_univ_two]
      simp
    simp_rw [haeval]
    obtain ⟨hC, hS⟩ := hsol t ht
    have hprod : HasDerivAt (fun s ↦ r * (C s ^ (e 0) * S s ^ (e 1)))
        (r * (((e 0 : ℝ) * C t ^ (e 0 - 1) * (1 * S t ^ (q - 1))) * S t ^ (e 1) +
          C t ^ (e 0) * ((e 1 : ℝ) * S t ^ (e 1 - 1) * (1 * C t ^ (p - 1))))) t :=
      ((hC.pow (e 0)).mul (hS.pow (e 1))).const_mul r
    convert hprod using 1
    rw [deltaOp_monomial, map_add, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      map_mul, map_mul, map_natCast, map_natCast,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [pow_add, pow_add]
    change r * (e 1 : ℝ) * (C t ^ e 0 * C t ^ (p - 1) * S t ^ (e 1 - 1)) +
        r * (e 0 : ℝ) * (C t ^ (e 0 - 1) * (S t ^ e 1 * S t ^ (q - 1))) = _
    ring

/-- Proposition (`\eqref{eq.higher.derivative}`a): for all $n \in \mathbb{N}$ and $t \in I$,
$\frac{d^n}{dt^n} \cosh_{p, q}(t) =
X_n^{\langle p, q \rangle}(\cosh_{p, q}(t), \sinh_{p, q}(t))$. -/
theorem iteratedDeriv_genHyperbolicPair_fst {p q : ℕ} {I : Set ℝ} (hopen : IsOpen I)
    {C S : ℝ → ℝ} (hsol : IsPQHyperbolicSol p q 1 1 I C S) (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv n C t = MvPolynomial.aeval ![C t, S t] (genHypPoly ℝ p q n) := by
  induction n generalizing t with
  | zero =>
    simp [iteratedDeriv_zero, genHypPoly_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : Set.EqOn (iteratedDeriv n C)
        (fun s ↦ MvPolynomial.aeval ![C s, S s] (genHypPoly ℝ p q n)) I :=
      fun s hs ↦ ih hs
    have hd : HasDerivAt (iteratedDeriv n C)
        (MvPolynomial.aeval ![C t, S t] (deltaOp ℝ p q (genHypPoly ℝ p q n))) t :=
      (hasDerivAt_aeval_genHyperbolicPair hsol (genHypPoly ℝ p q n) ht).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hopen.mem_nhds ht, heq⟩)
    rw [hd.deriv, genHypPoly_succ]

/-- Proposition (`\eqref{eq.higher.derivative}`b): for all $n \in \mathbb{N}$ and $t \in I$,
$\frac{d^n}{dt^n} \sinh_{p, q}(t) = X_n^{\langle q, p \rangle}(\sinh_{p, q}(t),
\cosh_{p, q}(t))$. -/
theorem iteratedDeriv_genHyperbolicPair_snd {p q : ℕ} {I : Set ℝ} (hopen : IsOpen I)
    {C S : ℝ → ℝ} (hsol : IsPQHyperbolicSol p q 1 1 I C S) (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv n S t = MvPolynomial.aeval ![S t, C t] (genHypPoly ℝ q p n) := by
  have hswap : IsPQHyperbolicSol q p 1 1 I S C :=
    fun s hs ↦ ⟨(hsol s hs).2, (hsol s hs).1⟩
  exact iteratedDeriv_genHyperbolicPair_fst hopen hswap n ht

/-! ### Maclaurin power series and combinatorial exponential generating functions -/

private lemma deltaOp_support_deg_le {p q D : ℕ} {f : MvPolynomial (Fin 2) ℝ}
    (hf : ∀ s ∈ f.support, s 0 + s 1 ≤ D) :
    ∀ s ∈ (deltaOp ℝ p q f).support, s 0 + s 1 ≤ D - 1 + max p q := by
  have h0 : ∀ s ∈ (∑ x ∈ f.support, deltaOp ℝ p q (MvPolynomial.monomial x (f.coeff x))).support,
      s 0 + s 1 ≤ D - 1 + max p q := by
    have hsub : ∀ s ∈ f.support, s 0 + s 1 ≤ D := hf
    generalize f.support = S at hsub ⊢
    induction S using Finset.induction_on with
    | empty => simp
    | insert c S hcS ih =>
      rw [Finset.sum_insert hcS]
      intro s hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hnow | hrest
      · have hc_deg := hsub c (Finset.mem_insert_self c S)
        have hp_le : p ≤ max p q := le_max_left p q
        have hq_le : q ≤ max p q := le_max_right p q
        rw [deltaOp_monomial] at hnow
        rcases Finset.mem_union.mp (MvPolynomial.support_add hnow) with h1 | h2
        · have h1' := MvPolynomial.support_monomial_subset h1
          rw [Finset.mem_singleton] at h1'
          have hc1 : 1 ≤ c 1 := Nat.one_le_iff_ne_zero.mpr (by
            intro hc1_zero
            simp [hc1_zero] at h1)
          subst h1'
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, add_zero]
          omega
        · have h2' := MvPolynomial.support_monomial_subset h2
          rw [Finset.mem_singleton] at h2'
          have hc0 : 1 ≤ c 0 := Nat.one_le_iff_ne_zero.mpr (by
            intro hc0_zero
            simp [hc0_zero] at h2)
          subst h2'
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, add_zero]
          omega
      · exact ih (fun x hx ↦ hsub x (Finset.mem_insert_of_mem hx)) s hrest
  simpa only [← map_sum, ← f.as_sum] using h0

private lemma genHypPoly_support_deg_le {p q : ℕ} (hM : 2 ≤ max p q) (n : ℕ) :
    ∀ s ∈ (genHypPoly ℝ p q n).support, s 0 + s 1 ≤ 1 + (max p q - 1) * n := by
  induction n with
  | zero =>
    intro s hs
    rw [genHypPoly_zero] at hs
    have hs_eq : s = Finsupp.single (0 : Fin 2) 1 := by
      simpa [MvPolynomial.support_X] using hs
    subst hs_eq
    simp
  | succ n ih =>
    intro s hs
    rw [genHypPoly_succ] at hs
    have h1 : s 0 + s 1 ≤ 1 + (max p q - 1) * n - 1 + max p q :=
      deltaOp_support_deg_le (p := p) (q := q) ih s hs
    have hmul : (max p q - 1) * (n + 1) = (max p q - 1) * n + (max p q - 1) := by ring
    omega

private lemma aeval_one_one_deltaOp_le_of_deg_le (p q D : ℕ) {f : MvPolynomial (Fin 2) ℝ}
    (hnonneg : ∀ s, 0 ≤ f.coeff s) (hdeg : ∀ s ∈ f.support, s 0 + s 1 ≤ D) :
    MvPolynomial.aeval ![(1 : ℝ), 1] (deltaOp ℝ p q f) ≤
      (D : ℝ) * MvPolynomial.aeval ![(1 : ℝ), 1] f := by
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hw : s 0 + s 1 ≤ D := hdeg s hs
  rw [deltaOp_monomial, map_add, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    MvPolynomial.aeval_monomial, map_mul, map_mul, map_natCast, map_natCast,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one]
  have hcast : ((s 1 : ℝ) + (s 0 : ℝ)) ≤ (D : ℝ) := by exact_mod_cast (by omega : s 1 + s 0 ≤ D)
  calc
    f.coeff s * (s 1 : ℝ) + f.coeff s * (s 0 : ℝ) = f.coeff s * ((s 1 : ℝ) + (s 0 : ℝ)) := by ring
    _ ≤ f.coeff s * (D : ℝ) := mul_le_mul_of_nonneg_left hcast (hnonneg s)
    _ = (D : ℝ) * f.coeff s := mul_comm _ _

private lemma aeval_genHypPoly_eq_natCast (v : Fin 2 → ℕ) (p q n : ℕ) :
    MvPolynomial.aeval (fun i ↦ (v i : ℝ)) (genHypPoly ℝ p q n) =
      ((MvPolynomial.aeval v (genHypPoly ℕ p q n) : ℕ) : ℝ) := by
  rw [genHypPoly_eq_map_nat ℝ]
  induction (genHypPoly ℕ p q n) using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, Nat.cast_add]
  | monomial s c =>
    rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
      Fin.prod_univ_two, Fin.prod_univ_two]
    change (c : ℝ) * ((v 0 : ℝ) ^ (s 0) * (v 1 : ℝ) ^ (s 1)) =
      ((c * ((v 0) ^ (s 0) * (v 1) ^ (s 1)) : ℕ) : ℝ)
    push_cast
    rfl

private lemma aeval_le_aeval_of_nonneg (f : MvPolynomial (Fin 2) ℕ) {u v : Fin 2 → ℕ}
    (huv : ∀ i, u i ≤ v i) :
    MvPolynomial.aeval u f ≤ MvPolynomial.aeval v f := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add]
    exact Nat.add_le_add ih₁ ih₂
  | monomial s c =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
      Fin.prod_univ_two, Fin.prod_univ_two]
    change c * (u 0 ^ s 0 * u 1 ^ s 1) ≤ c * (v 0 ^ s 0 * v 1 ^ s 1)
    exact Nat.mul_le_mul_left c (Nat.mul_le_mul
      (Nat.pow_le_pow_left (huv 0) _) (Nat.pow_le_pow_left (huv 1) _))

/-- Factorial growth upper bound $X_n^{\langle p, q \rangle}(1, 1) \le (M - 1)^n \, n!$ for
$M = \max(p, q) \ge 2$. -/
theorem eval_one_one_genHypPoly_le_pow_factorial {p q : ℕ} (hM : 2 ≤ max p q) (n : ℕ) :
    MvPolynomial.aeval ![(1 : ℝ), 1] (genHypPoly ℝ p q n) ≤
      (((max p q - 1 : ℕ) : ℝ) ^ n) * (n.factorial : ℝ) := by
  induction n with
  | zero => simp [genHypPoly_zero]
  | succ n ih =>
    rw [genHypPoly_succ, Nat.factorial_succ, pow_succ']
    have hstep := aeval_one_one_deltaOp_le_of_deg_le p q (1 + (max p q - 1) * n)
      (fun s ↦ genHypPoly_coeff_nonneg p q n s) (genHypPoly_support_deg_le hM n)
    have hbound : ((1 + (max p q - 1) * n : ℕ) : ℝ) ≤
        ((max p q - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 + (max p q - 1) * n ≤ (max p q - 1) * (n + 1) by
        have h1 : (max p q - 1) * (n + 1) = (max p q - 1) * n + (max p q - 1) := by ring
        omega)
    have hnonneg_val : 0 ≤ MvPolynomial.aeval ![(1 : ℝ), 1] (genHypPoly ℝ p q n) := by
      have hv : ![(1 : ℝ), 1] = fun i ↦ ((![1, 1] : Fin 2 → ℕ) i : ℝ) := by
        ext i; fin_cases i <;> simp
      rw [hv, aeval_genHypPoly_eq_natCast]
      exact Nat.cast_nonneg _
    calc
      MvPolynomial.aeval ![(1 : ℝ), 1] (deltaOp ℝ p q (genHypPoly ℝ p q n))
          ≤ ((1 + (max p q - 1) * n : ℕ) : ℝ) *
              MvPolynomial.aeval ![(1 : ℝ), 1] (genHypPoly ℝ p q n) := hstep
      _ ≤ (((max p q - 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
            ((((max p q - 1 : ℕ) : ℝ) ^ n) * (n.factorial : ℝ)) := by
          gcongr
      _ = ((max p q - 1 : ℕ) : ℝ) * (((max p q - 1 : ℕ) : ℝ) ^ n) *
            (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by ring
      _ = ((max p q - 1 : ℕ) : ℝ) * (((max p q - 1 : ℕ) : ℝ) ^ n) *
            (((n + 1) * n.factorial : ℕ) : ℝ) := by rw [Nat.cast_mul]

private lemma eval_one_zero_le_eval_one_one (p q n : ℕ) :
    0 ≤ MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q n) ∧
      MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q n) ≤
        MvPolynomial.aeval ![(1 : ℝ), 1] (genHypPoly ℝ p q n) := by
  have hv10 : ![(1 : ℝ), 0] = fun i ↦ ((![1, 0] : Fin 2 → ℕ) i : ℝ) := by
    ext i; fin_cases i <;> simp
  have hv11 : ![(1 : ℝ), 1] = fun i ↦ ((![1, 1] : Fin 2 → ℕ) i : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv10, hv11, aeval_genHypPoly_eq_natCast, aeval_genHypPoly_eq_natCast]
  refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩
  exact aeval_le_aeval_of_nonneg (genHypPoly ℕ p q n) (fun i ↦ by fin_cases i <;> simp)

private lemma eval_zero_one_le_eval_one_one (p q n : ℕ) :
    0 ≤ MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p n) ∧
      MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p n) ≤
        MvPolynomial.aeval ![(1 : ℝ), 1] (genHypPoly ℝ q p n) := by
  have hv01 : ![(0 : ℝ), 1] = fun i ↦ ((![0, 1] : Fin 2 → ℕ) i : ℝ) := by
    ext i; fin_cases i <;> simp
  have hv11 : ![(1 : ℝ), 1] = fun i ↦ ((![1, 1] : Fin 2 → ℕ) i : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv01, hv11, aeval_genHypPoly_eq_natCast, aeval_genHypPoly_eq_natCast]
  refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩
  exact aeval_le_aeval_of_nonneg (genHypPoly ℕ q p n) (fun i ↦ by fin_cases i <;> simp)

/-- Maclaurin series expansion `\eqref{eq.maclaurin}` for $\cosh_{p, q}(t)$. -/
noncomputable def coshPQSeries (p q : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q n) * t ^ n / (n.factorial : ℝ)

/-- Maclaurin series expansion `\eqref{eq.maclaurin}` for $\sinh_{p, q}(t)$. -/
noncomputable def sinhPQSeries (p q : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p n) * t ^ n / (n.factorial : ℝ)

/-- Positive radius of convergence $R_{p, q} = 1 / \max(p, q)$ on which the Maclaurin series of
$\cosh_{p, q}$ and $\sinh_{p, q}$ converge absolutely and solve the $(p, q)$-hyperbolic system. -/
noncomputable def genHypRadius (p q : ℕ) : ℝ :=
  1 / ((max p q : ℕ) : ℝ)

theorem genHypRadius_pos {p q : ℕ} (hM : 2 ≤ max p q) : 0 < genHypRadius p q := by
  unfold genHypRadius
  have : (0 : ℝ) < ((max p q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

private lemma summable_pow_mul_nat_of_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ρ ^ n) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hn0]
  · refine summable_of_ratio_test_tendsto_lt_one hρ1 ?_ ?_
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      positivity
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * ρ)
          Filter.atTop (nhds (1 * ρ)) := by
        refine Filter.Tendsto.mul ?_ tendsto_const_nhds
        have hrew : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
            fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := by
          ext n
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hn1' : (n : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          rw [div_eq_iff hn1]
          push_cast
          rw [add_mul, one_mul, div_mul_cancel₀ _ hn1']
          ring
        rw [hrew]
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [one_mul] at hlim
      refine hlim.congr fun n ↦ ?_
      have hnonneg1 : 0 ≤ ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 1) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)
      have hnonneg2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * ρ ^ n :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)
      have hρn : ρ ^ n ≠ 0 := pow_ne_zero n hρ_pos.ne'
      have h1 : (((n + 2 : ℕ) : ℝ) * (ρ ^ n * ρ)) / (((n + 1 : ℕ) : ℝ) * ρ ^ n) =
          (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * ρ := by
        rw [← mul_assoc, mul_div_right_comm, mul_div_mul_right _ _ hρn]
      rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2, pow_succ ρ n, h1]

/-- Summability of the Maclaurin series for $\cosh_{p, q}(t)$ on
`Metric.ball 0 (genHypRadius p q)`. -/
theorem summable_coshPQSeries {p q : ℕ} (hM : 2 ≤ max p q) {t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) (genHypRadius p q)) :
    Summable (fun n : ℕ ↦
      MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q n) * t ^ n / (n.factorial : ℝ)) := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  let K : ℝ := ((max p q - 1 : ℕ) : ℝ)
  let M : ℝ := ((max p q : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hρ_nonneg : 0 ≤ K * |t| := by positivity
  have hρ_lt : K * |t| < 1 := by
    have hK_lt : K < M := Nat.cast_lt.mpr (by omega)
    calc
      K * |t| ≤ K * (1 / M) := mul_le_mul_of_nonneg_left ht.le (by positivity)
      _ = K / M := by ring
      _ < 1 := (div_lt_one hM_pos).mpr hK_lt
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (K * |t|) ^ n)
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfac, mul_pow]
  have hb := le_trans (eval_one_zero_le_eval_one_one p q n).2
    (eval_one_one_genHypPoly_le_pow_factorial hM n)
  rw [abs_of_nonneg (eval_one_zero_le_eval_one_one p q n).1]
  calc
    MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q n) * |t| ^ n
        ≤ (K ^ n * (n.factorial : ℝ)) * |t| ^ n :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg t) n)
    _ = (K ^ n * |t| ^ n) * (n.factorial : ℝ) := by ring

/-- Summability of the Maclaurin series for $\sinh_{p, q}(t)$ on
`Metric.ball 0 (genHypRadius p q)`. -/
theorem summable_sinhPQSeries {p q : ℕ} (hM : 2 ≤ max p q) {t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) (genHypRadius p q)) :
    Summable (fun n : ℕ ↦
      MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p n) * t ^ n / (n.factorial : ℝ)) := by
  have hM' : 2 ≤ max q p := by simpa [max_comm] using hM
  have ht' : t ∈ Metric.ball (0 : ℝ) (genHypRadius q p) := by
    simpa [genHypRadius, max_comm] using ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht'
  let K : ℝ := ((max q p - 1 : ℕ) : ℝ)
  let M : ℝ := ((max q p : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hρ_nonneg : 0 ≤ K * |t| := by positivity
  have hρ_lt : K * |t| < 1 := by
    have hK_lt : K < M := Nat.cast_lt.mpr (by omega)
    calc
      K * |t| ≤ K * (1 / M) := mul_le_mul_of_nonneg_left ht'.le (by positivity)
      _ = K / M := by ring
      _ < 1 := (div_lt_one hM_pos).mpr hK_lt
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (K * |t|) ^ n)
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfac, mul_pow]
  have hb := le_trans (eval_zero_one_le_eval_one_one p q n).2
    (eval_one_one_genHypPoly_le_pow_factorial hM' n)
  rw [abs_of_nonneg (eval_zero_one_le_eval_one_one p q n).1]
  calc
    MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p n) * |t| ^ n
        ≤ (K ^ n * (n.factorial : ℝ)) * |t| ^ n :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg t) n)
    _ = (K ^ n * |t| ^ n) * (n.factorial : ℝ) := by ring

private lemma hasDerivAt_egf_tsum {a : ℕ → ℝ} {K r0 : ℝ} (hK : 0 ≤ K) (hr0 : 0 < r0)
    (hKr : K * r0 < 1) (ha : ∀ n, |a n| ≤ K ^ n * (n.factorial : ℝ))
    {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) r0) :
    HasDerivAt (fun z ↦ ∑' n : ℕ, a n * z ^ n / (n.factorial : ℝ))
      (∑' n : ℕ, a (n + 1) * t ^ n / (n.factorial : ℝ)) t := by
  let g : ℕ → ℝ → ℝ := fun n z ↦ a n * z ^ n / (n.factorial : ℝ)
  let g' : ℕ → ℝ → ℝ := fun n z ↦
    if n = 0 then 0 else a n * z ^ (n - 1) / ((n - 1).factorial : ℝ)
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else K ^ n * ((n : ℝ) * r0 ^ (n - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hu_eq : (fun n ↦ u (n + 1)) = fun n ↦ K * (((n + 1 : ℕ) : ℝ) * (K * r0) ^ n) := by
      ext n
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        pow_succ', mul_pow]
      ring
    rw [hu_eq]
    exact (summable_pow_mul_nat_of_lt_one (by positivity) hKr).mul_left K
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℝ) r0 → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    rcases n with _ | n
    · simp only [g, g', ↓reduceIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact hasDerivAt_const y (a 0)
    · simp only [g, g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y :=
        hasDerivAt_pow (n + 1) y
      have hmul := (hp.const_mul (a (n + 1))).div_const (((n + 1).factorial : ℝ))
      convert hmul using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hfac]
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℝ) r0 → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rcases n with _ | n
    · simp [g', u]
    · simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [div_le_iff₀ hfac]
      calc
        |a (n + 1)| * |y| ^ n
            ≤ (K ^ (n + 1) * ((n + 1).factorial : ℝ)) * r0 ^ n := by
          gcongr
          exact ha (n + 1)
        _ = (K ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * r0 ^ n)) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
  have hg0 : Summable fun n ↦ g n 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [g, hn]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r0).isPreconnected hg hg' (Metric.mem_ball_self hr0) hg0 ht
  have hsum_g' : Summable (fun n ↦ g' n t) := .of_norm_bounded hu fun n ↦ hg' n t ht
  have heq_tsum : (∑' n : ℕ, g' n t) = ∑' n : ℕ, a (n + 1) * t ^ n / (n.factorial : ℝ) := by
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
      zero_add]
  rwa [heq_tsum] at hd

private lemma tsum_powerSeries_pow (F : PowerSeries ℝ) (t : ℝ)
    (hsum : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n F * t ^ n‖)) (m : ℕ) :
    (∑' n : ℕ, PowerSeries.coeff n F * t ^ n) ^ m =
      ∑' n : ℕ, PowerSeries.coeff n (F ^ m) * t ^ n ∧
      Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (F ^ m) * t ^ n‖) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero, pow_zero, tsum_eq_single 0]
      · simp
      · intro n hn; simp [PowerSeries.coeff_one, hn]
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [pow_zero, PowerSeries.coeff_one, hn]
  | succ m ih =>
    rcases ih with ⟨ih_eq, ih_sum⟩
    have hmul := tsum_mul_tsum_of_summable_norm ih_sum hsum
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦
        ‖PowerSeries.coeff p.1 (F ^ m) * t ^ p.1‖ * ‖PowerSeries.coeff p.2 F * t ^ p.2‖) :=
      ih_sum.mul_of_nonneg hsum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    let eAnti : (n : ℕ) × Finset.antidiagonal n ≃ ℕ × ℕ :=
      { toFun := fun q ↦ q.2.1
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
          have hn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
          subst hn
          rfl
        right_inv := fun _ ↦ rfl }
    have hanti_sum : Summable (fun n : ℕ ↦ ∑ i ∈ Finset.antidiagonal n,
        ‖PowerSeries.coeff i.1 (F ^ m) * t ^ i.1‖ * ‖PowerSeries.coeff i.2 F * t ^ i.2‖) := by
      have hsig : Summable (fun q : (n : ℕ) × Finset.antidiagonal n ↦
          ‖PowerSeries.coeff q.2.1.1 (F ^ m) * t ^ q.2.1.1‖ *
            ‖PowerSeries.coeff q.2.1.2 F * t ^ q.2.1.2‖) :=
        eAnti.summable_iff.mpr hprod_sum
      refine (hsig.sigma).congr fun b ↦ ?_
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.antidiagonal b)
        (fun p : ℕ × ℕ ↦
          ‖PowerSeries.coeff p.1 (F ^ m) * t ^ p.1‖ * ‖PowerSeries.coeff p.2 F * t ^ p.2‖)
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (F ^ (m + 1)) * t ^ n‖) := by
      have hbound : ∀ n : ℕ, ‖PowerSeries.coeff n (F ^ (m + 1)) * t ^ n‖ ≤
          ∑ i ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff i.1 (F ^ m) * t ^ i.1‖ * ‖PowerSeries.coeff i.2 F * t ^ i.2‖ := by
        intro n
        rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul, Real.norm_eq_abs]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [Finset.mem_antidiagonal] at hi
        rw [← hi, pow_add, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
        refine le_of_eq (congrArg abs ?_)
        ring
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hanti_sum
    refine ⟨?_, hnorm_sum⟩
    rw [pow_succ, ih_eq, hmul, ← eAnti.tsum_eq,
      Summable.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    · refine tsum_congr fun n ↦ ?_
      change ∑' c : Finset.antidiagonal n,
          PowerSeries.coeff c.1.1 (F ^ m) * t ^ c.1.1 *
            (PowerSeries.coeff c.1.2 F * t ^ c.1.2) = _
      rw [Finset.tsum_subtype (Finset.antidiagonal n)
        (fun p ↦ PowerSeries.coeff p.1 (F ^ m) * t ^ p.1 * (PowerSeries.coeff p.2 F * t ^ p.2)),
        pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_antidiagonal] at hi
      rw [← hi, pow_add]
      ring
    · refine (eAnti.summable_iff
        (f := fun p : ℕ × ℕ ↦
          PowerSeries.coeff p.1 (F ^ m) * t ^ p.1 *
            (PowerSeries.coeff p.2 F * t ^ p.2))).mpr ?_
      exact Summable.of_norm (by simpa [norm_mul] using hprod_sum)

/-- The convergent Maclaurin series pair `(coshPQSeries p q, sinhPQSeries p q)` solves the
$(p, q)$-hyperbolic system on `Metric.ball 0 (genHypRadius p q)`
(Theorem `\eqref{eq.maclaurin}`). -/
theorem isGenHyperbolicPair_series {p q : ℕ} (hM : 2 ≤ max p q) :
    IsGenHyperbolicPair p q (Metric.ball (0 : ℝ) (genHypRadius p q))
      (coshPQSeries p q) (sinhPQSeries p q) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · unfold coshPQSeries
    rw [tsum_eq_single 0]
    · simp [genHypPoly_zero]
    · intro n hn; simp [hn]
  · unfold sinhPQSeries
    rw [tsum_eq_single 0]
    · simp [genHypPoly_zero]
    · intro n hn; simp [hn]
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hR_pos : 0 < genHypRadius p q := genHypRadius_pos hM
    have ht_nonneg : 0 ≤ |t| := abs_nonneg t
    let r0 : ℝ := (|t| + genHypRadius p q) / 2
    have hr0_pos : 0 < r0 := by dsimp only [r0]; linarith
    have hr0_lt : r0 < genHypRadius p q := by dsimp only [r0]; linarith
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r0 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      dsimp only [r0]; linarith
    let K : ℝ := ((max p q - 1 : ℕ) : ℝ)
    let M : ℝ := ((max p q : ℕ) : ℝ)
    have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
    have hKr : K * r0 < 1 := by
      have hK_lt : K < M := Nat.cast_lt.mpr (by omega)
      calc
        K * r0 ≤ K * (1 / M) := mul_le_mul_of_nonneg_left hr0_lt.le (by positivity)
        _ = K / M := by ring
        _ < 1 := (div_lt_one hM_pos).mpr hK_lt
    have hM' : 2 ≤ max q p := by simpa [max_comm] using hM
    have hdC := hasDerivAt_egf_tsum (by positivity) hr0_pos hKr
      (fun n ↦ by
        rw [abs_of_nonneg (eval_one_zero_le_eval_one_one p q n).1]
        exact le_trans (eval_one_zero_le_eval_one_one p q n).2
          (eval_one_one_genHypPoly_le_pow_factorial hM n)) ht_ball
    have hdS := hasDerivAt_egf_tsum (by positivity) hr0_pos hKr
      (fun n ↦ by
        rw [abs_of_nonneg (eval_zero_one_le_eval_one_one p q n).1]
        simpa [K, max_comm] using le_trans (eval_zero_one_le_eval_one_one p q n).2
          (eval_one_one_genHypPoly_le_pow_factorial hM' n)) ht_ball
    let ev10 : MvPolynomial (Fin 2) ℝ →+* ℝ := (MvPolynomial.aeval ![(1 : ℝ), 0]).toRingHom
    let C_fps : PowerSeries ℝ := PowerSeries.map ev10 (genHypEGF ℝ p q)
    let S_fps : PowerSeries ℝ := PowerSeries.map ev10 (genHypYEGF ℝ p q)
    have hC_coeff : ∀ n : ℕ, PowerSeries.coeff n C_fps =
        MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q n) / (n.factorial : ℝ) := by
      intro n
      simp [C_fps, ev10, PowerSeries.coeff_map, coeff_genHypEGF, div_eq_inv_mul]
    have hS_coeff : ∀ n : ℕ, PowerSeries.coeff n S_fps =
        MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p n) / (n.factorial : ℝ) := by
      intro n
      rw [PowerSeries.coeff_map, coeff_genHypYEGF]
      change MvPolynomial.aeval ![(1 : ℝ), 0]
        ((algebraMap ℚ ℝ) (n.factorial : ℚ)⁻¹ • genHypPolyY ℝ p q n) = _
      rw [map_smul, smul_eq_mul, map_inv₀, map_natCast, div_eq_inv_mul]
      congr 1
      rw [genHypPolyY_eq_rename_swap, MvPolynomial.aeval_rename]
      congr 1; ext i; fin_cases i <;> simp
    have hC_sum_norm : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n C_fps * t ^ n‖) := by
      have ht_R : t ∈ Metric.ball (0 : ℝ) (genHypRadius p q) := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact ht
      simpa [hC_coeff, div_mul_eq_mul_div] using (summable_coshPQSeries hM ht_R).norm
    have hS_sum_norm : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n S_fps * t ^ n‖) := by
      have ht_R : t ∈ Metric.ball (0 : ℝ) (genHypRadius p q) := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact ht
      simpa [hS_coeff, div_mul_eq_mul_div] using (summable_sinhPQSeries hM ht_R).norm
    have hC_eq : coshPQSeries p q t = ∑' n : ℕ, PowerSeries.coeff n C_fps * t ^ n := by
      unfold coshPQSeries; exact tsum_congr fun n ↦ by rw [hC_coeff]; ring
    have hS_eq : sinhPQSeries p q t = ∑' n : ℕ, PowerSeries.coeff n S_fps * t ^ n := by
      unfold sinhPQSeries; exact tsum_congr fun n ↦ by rw [hS_coeff]; ring
    refine ⟨?_, ?_⟩
    · rw [one_mul]
      change HasDerivAt
        (fun z ↦ ∑' n : ℕ,
          MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q n) * z ^ n / (n.factorial : ℝ))
        ((sinhPQSeries p q t) ^ (q - 1)) t
      convert hdC using 1
      rw [hS_eq, (tsum_powerSeries_pow S_fps t hS_sum_norm (q - 1)).1]
      refine tsum_congr fun n ↦ ?_
      have hode1 := congrArg (fun F ↦ ev10 (PowerSeries.coeff n F))
        (derivative_genHypEGF (R := ℝ) p q)
      rw [PowerSeries.coeff_derivative, map_mul] at hode1
      simp only [ev10, map_add, map_natCast, map_one] at hode1
      have hpow_map : ev10 (PowerSeries.coeff n (genHypYEGF ℝ p q ^ (q - 1))) =
          PowerSeries.coeff n (S_fps ^ (q - 1)) := by
        have h1 := congrArg (PowerSeries.coeff n)
          ((PowerSeries.map ev10).map_pow (genHypYEGF ℝ p q) (q - 1))
        rw [PowerSeries.coeff_map] at h1
        exact h1
      rw [← hpow_map, ← hode1, coeff_genHypEGF]
      change (MvPolynomial.aeval ![(1 : ℝ), 0])
        ((algebraMap ℚ ℝ) ((n + 1).factorial : ℚ)⁻¹ • genHypPoly ℝ p q (n + 1)) *
          ((n : ℝ) + 1) * t ^ n = _
      rw [map_smul, smul_eq_mul, map_inv₀, map_natCast,
        Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hn1, hfac]
    · rw [one_mul]
      change HasDerivAt
        (fun z ↦ ∑' n : ℕ,
          MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p n) * z ^ n / (n.factorial : ℝ))
        ((coshPQSeries p q t) ^ (p - 1)) t
      convert hdS using 1
      rw [hC_eq, (tsum_powerSeries_pow C_fps t hC_sum_norm (p - 1)).1]
      refine tsum_congr fun n ↦ ?_
      have hode2 := congrArg (fun F ↦ ev10 (PowerSeries.coeff n F))
        (derivative_genHypYEGF (R := ℝ) p q)
      rw [PowerSeries.coeff_derivative, map_mul] at hode2
      simp only [ev10, map_add, map_natCast, map_one] at hode2
      have hpow_map : ev10 (PowerSeries.coeff n (genHypEGF ℝ p q ^ (p - 1))) =
          PowerSeries.coeff n (C_fps ^ (p - 1)) := by
        have h1 := congrArg (PowerSeries.coeff n)
          ((PowerSeries.map ev10).map_pow (genHypEGF ℝ p q) (p - 1))
        rw [PowerSeries.coeff_map] at h1
        exact h1
      rw [← hpow_map, ← hode2]
      have hswap : ev10 (PowerSeries.coeff (n + 1) (genHypYEGF ℝ p q)) =
          MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p (n + 1)) /
            ((n + 1).factorial : ℝ) := by
        have h1 := hS_coeff (n + 1)
        dsimp only [S_fps] at h1
        rw [PowerSeries.coeff_map] at h1
        exact h1
      rw [hswap, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hn1, hfac]

/-- Theorem `\label{thm.cosh.sinh.combinter}`(a): for $2 \le p$ and $2 \le q$, the Maclaurin
expansion of $\cosh_{p, q}(t)$ is the exponential generating function of
$(p - 1, q - 1)$-arity-parity trees in which every vertex at an even height has $q - 1$ children:
$\cosh_{p, q}(t) = 1 + \sum_{n = 1}^{\infty} |\mathcal{C}_{q n}^{\langle p - 1, q - 1 \rangle}|
\frac{t^{q n}}{(q n)!}$. -/
theorem coshPQSeries_eq_tsum_evenFullTree {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) (genHypRadius p q)) :
    coshPQSeries p q t = 1 +
      ∑' n : ℕ, (Fintype.card (EvenFullTree (p - 1) (q - 1) (q * (n + 1))) : ℝ) *
        t ^ (q * (n + 1)) / ((q * (n + 1)).factorial : ℝ) := by
  have hM : 2 ≤ max p q := le_trans hp (le_max_left p q)
  have hsum := summable_coshPQSeries hM ht
  unfold coshPQSeries
  rw [hsum.tsum_eq_zero_add]
  congr 1
  · simp [genHypPoly_zero]
  · let f : ℕ → ℝ := fun m ↦
      MvPolynomial.aeval ![(1 : ℝ), 0] (genHypPoly ℝ p q (m + 1)) * t ^ (m + 1) /
        ((m + 1).factorial : ℝ)
    have hsupp : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ q * (n + 1) - 1) → f m = 0 := by
      intro m hm
      have hndvd : ¬ q ∣ (m + 1) := by
        rintro ⟨k, hk⟩
        rcases k with _ | k
        · omega
        · refine hm ⟨k, ?_⟩
          dsimp only
          omega
      have hev := eval_one_zero_genHypPoly_of_not_dvd (R := ℝ) p (by omega : 1 ≤ q)
        (by omega : 1 ≤ m + 1) hndvd
      simp only [f, hev, zero_mul, zero_div]
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range (fun n : ℕ ↦ q * (n + 1) - 1))
      (fun m hm ↦ by by_contra h; exact hm (hsupp m h))]
    let e : ℕ ≃ Set.range (fun n : ℕ ↦ q * (n + 1) - 1) :=
      Equiv.ofInjective (fun n : ℕ ↦ q * (n + 1) - 1) fun n₁ n₂ h ↦ by
        dsimp only at h
        have h1 : 1 ≤ q * (n₁ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n₁)
        have h2 : 1 ≤ q * (n₂ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n₂)
        have : q * (n₁ + 1) = q * (n₂ + 1) := by omega
        exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this)
    rw [← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hidx : (e n : ℕ) + 1 = q * (n + 1) := by
      change (q * (n + 1) - 1) + 1 = q * (n + 1)
      have : 1 ≤ q * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
      omega
    have hev := eval_one_zero_genHypPoly (R := ℝ) (p - 1) (q - 1)
      (by have := Nat.mul_pos (by omega : 0 < q) (Nat.succ_pos n); omega : 1 ≤ q * (n + 1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel (by omega : 1 ≤ q)] at hev
    simp only [hidx, hev]

/-- Theorem `\label{thm.cosh.sinh.combinter}`(b): for $2 \le p$ and $2 \le q$, the Maclaurin
expansion of $\sinh_{p, q}(t)$ is the exponential generating function of
$(q - 1, p - 1)$-arity-parity trees in which every vertex at an odd height has $q - 1$ children:
$\sinh_{p, q}(t) = \sum_{n = 0}^{\infty} |\mathcal{S}_{q n + 1}^{\langle q - 1, p - 1 \rangle}|
\frac{t^{q n + 1}}{(q n + 1)!}$. -/
theorem sinhPQSeries_eq_tsum_oddFullTree {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) (genHypRadius p q)) :
    sinhPQSeries p q t =
      ∑' n : ℕ, (Fintype.card (OddFullTree (q - 1) (p - 1) (q * n + 1)) : ℝ) *
        t ^ (q * n + 1) / ((q * n + 1).factorial : ℝ) := by
  have hM : 2 ≤ max p q := le_trans hp (le_max_left p q)
  have hsum := summable_sinhPQSeries hM ht
  unfold sinhPQSeries
  let f : ℕ → ℝ := fun m ↦
    MvPolynomial.aeval ![(0 : ℝ), 1] (genHypPoly ℝ q p m) * t ^ m / (m.factorial : ℝ)
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ q * n + 1) → f m = 0 := by
    intro m hm
    have hmod : ¬ m ≡ 1 [MOD q] := by
      intro h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
      have hdiv : q * (m / q) + 1 = m := by
        have := Nat.div_add_mod m q
        omega
      refine hm ⟨m / q, ?_⟩
      dsimp only
      exact hdiv
    have hev := eval_zero_one_genHypPoly_of_not_mod (R := ℝ) (by omega : 1 ≤ q) p m hmod
    simp only [f, hev, zero_mul, zero_div]
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range (fun n : ℕ ↦ q * n + 1))
    (fun m hm ↦ by by_contra h; exact hm (hsupp m h))]
  let e : ℕ ≃ Set.range (fun n : ℕ ↦ q * n + 1) :=
    Equiv.ofInjective (fun n : ℕ ↦ q * n + 1) fun n₁ n₂ h ↦ by
      dsimp only at h
      have : q * n₁ = q * n₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hidx : (e n : ℕ) = q * n + 1 := rfl
  have hev := eval_zero_one_genHypPoly (R := ℝ) (q - 1) (p - 1) (q * n + 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel (by omega : 1 ≤ p)] at hev
  simp only [hidx, hev]

/-! ### Section 2.1: Special cases ($p = q$ multifactorials, $p = 2$/$q = 2$, and
Kuba–Panholzer ODE) -/

/-- Homogeneity of the diagonal $(p, p)$-hyperbolic polynomials:
$X_n^{\langle p, p \rangle}(x, y)$ is homogeneous of total degree $1 + (p - 2) n$ for $2 \le p$. -/
theorem isHomogeneous_genHypPoly_diag {R : Type*} [CommSemiring R] {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (genHypPoly R p p n).IsHomogeneous (1 + (p - 2) * n) := by
  induction n with
  | zero =>
    rw [genHypPoly_zero, Nat.mul_zero, Nat.add_zero]
    exact MvPolynomial.isHomogeneous_X R (0 : Fin 2)
  | succ n ih =>
    rw [genHypPoly_succ, (genHypPoly R p p n).as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum (genHypPoly R p p n).support _
      (1 + (p - 2) * (n + 1)) fun s hs ↦ ?_
    have hw : s 0 + s 1 = 1 + (p - 2) * n := by
      have h1 := ih (MvPolynomial.mem_support_iff.mp hs)
      have hsplit : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      rw [hsplit, map_add, Finsupp.weight_single, Finsupp.weight_single] at h1
      simpa using h1
    have hmul : (p - 2) * (n + 1) = (p - 2) * n + (p - 2) := by ring
    rw [deltaOp_monomial]
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · intro x hx
      rcases Nat.eq_zero_or_pos (s 1) with hs1 | hs1
      · simp [hs1] at hx
      · rw [MvPolynomial.coeff_monomial] at hx
        split_ifs at hx with hxs
        · subst hxs
          have hsplit : s - Finsupp.single 1 1 + Finsupp.single 0 (p - 1) =
              Finsupp.single 0 (s 0 + (p - 1)) + Finsupp.single 1 (s 1 - 1) := by
            ext i; fin_cases i <;> simp
          rw [hsplit, map_add, Finsupp.weight_single, Finsupp.weight_single]
          simp only [smul_eq_mul, Pi.one_apply, mul_one]
          omega
        · exact absurd rfl hx
    · intro x hx
      rcases Nat.eq_zero_or_pos (s 0) with hs0 | hs0
      · simp [hs0] at hx
      · rw [MvPolynomial.coeff_monomial] at hx
        split_ifs at hx with hxs
        · subst hxs
          have hsplit : s - Finsupp.single 0 1 + Finsupp.single 1 (p - 1) =
              Finsupp.single 0 (s 0 - 1) + Finsupp.single 1 (s 1 + (p - 1)) := by
            ext i; fin_cases i <;> simp
          rw [hsplit, map_add, Finsupp.weight_single, Finsupp.weight_single]
          simp only [smul_eq_mul, Pi.one_apply, mul_one]
          omega
        · exact absurd rfl hx

/-- Euler relation at $(1, 1)$ for $\Delta^{\langle p, p \rangle}$ on homogeneous bivariate
polynomials: $(\Delta^{\langle p, p \rangle} f)(1, 1) = d \cdot f(1, 1)$ when $\deg f = d$. -/
theorem aeval_one_one_deltaOp_diag_of_isHomogeneous {R : Type*} [CommSemiring R] (p : ℕ) {d : ℕ}
    {f : MvPolynomial (Fin 2) R} (hf : f.IsHomogeneous d) :
    MvPolynomial.aeval ![(1 : R), 1] (deltaOp R p p f) =
      (d : R) * MvPolynomial.aeval ![(1 : R), 1] f := by
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hw : s 0 + s 1 = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hs)
    have hsplit : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    rw [hsplit, map_add, Finsupp.weight_single, Finsupp.weight_single] at h1
    simpa using h1
  rw [deltaOp_monomial, map_add, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    MvPolynomial.aeval_monomial, map_mul, map_mul, map_natCast, map_natCast,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one]
  rw [← hw, Nat.cast_add]
  ring

/-- Proposition (Section 2.1): for $2 \le p$ and all $n \in \mathbb{N}$,
$X_n^{\langle p, p \rangle}(1, 1) = \prod_{j = 0}^{n - 1} (1 + (p - 2) j)$. -/
theorem eval_one_one_genHypPoly_diag_eq_prod {R : Type*} [CommSemiring R] {p : ℕ} (hp : 2 ≤ p)
    (n : ℕ) :
    MvPolynomial.aeval ![(1 : R), 1] (genHypPoly R p p n) =
      ∏ j ∈ Finset.range n, ((1 + (p - 2) * j : ℕ) : R) := by
  induction n with
  | zero => simp [genHypPoly_zero]
  | succ n ih =>
    rw [genHypPoly_succ, Finset.prod_range_succ, mul_comm,
      aeval_one_one_deltaOp_diag_of_isHomogeneous p (isHomogeneous_genHypPoly_diag hp n), ih]

/-- Proposition (Section 2.1): for $2 \le p$ and all $n \ge 1$, the evaluation
$X_n^{\langle p, p \rangle}(1, 1)$ agrees with the tree count
$|\mathcal{T}_n^{\langle p - 1, p - 1 \rangle}|$. -/
theorem eval_one_one_genHypPoly_diag_eq_card_arityParityTree {R : Type*} [CommSemiring R]
    {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    MvPolynomial.aeval ![(1 : R), 1] (genHypPoly R p p n) =
      (Fintype.card (ArityParityTree (p - 1) (p - 1) n) : R) := by
  rw [eval_one_one_genHypPoly_diag_eq_prod hp n, card_arityParityTree_diag hp hn, Nat.cast_prod]

/-- Derivative shift for $q = 2$ (Section 2.1): $(\cosh_{p, 2})' = \sinh_{p, 2}$. -/
theorem isGenHyperbolicPair_deriv_q_two {p : ℕ} {I : Set ℝ} {C S : ℝ → ℝ}
    (hpair : IsGenHyperbolicPair p 2 I C S) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt C (S t) t := by
  simpa using (hpair.2.2 t ht).1

/-- Derivative shift for $p = 2$ (Section 2.1): $(\sinh_{2, q})' = \cosh_{2, q}$. -/
theorem isGenHyperbolicPair_deriv_p_two {q : ℕ} {I : Set ℝ} {C S : ℝ → ℝ}
    (hpair : IsGenHyperbolicPair 2 q I C S) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt S (C t) t := by
  simpa using (hpair.2.2 t ht).2

/-- The Kuba–Panholzer polynomial
$\Phi_k(s) = \sum_{j = 0}^k \frac{1}{j + 1} \binom{k}{j} s^{j + 1}$. -/
noncomputable def kubaPanholzerPhi (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (1 / ((j : ℝ) + 1)) * (Nat.choose k j : ℝ) * s ^ (j + 1)

@[simp]
theorem kubaPanholzerPhi_zero (k : ℕ) : kubaPanholzerPhi k 0 = 0 := by
  simp [kubaPanholzerPhi]

theorem hasDerivAt_kubaPanholzerPhi (k : ℕ) (s : ℝ) :
    HasDerivAt (kubaPanholzerPhi k) ((s + 1) ^ k) s := by
  have hsum : HasDerivAt (kubaPanholzerPhi k)
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * s ^ j) s := by
    unfold kubaPanholzerPhi
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * s ^ j) s :=
      hasDerivAt_pow (j + 1) s
    have hmul := hp.const_mul ((1 / ((j : ℝ) + 1)) * (Nat.choose k j : ℝ))
    convert hmul using 1
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hj]
  convert hsum using 1
  rw [add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one]
  ring

/-- Proposition (Section 2.1, Kuba–Panholzer differential equation): for
$F(t) = \cosh_{k + 1, 2}(t) - 1$ on any convex open interval `I` containing `0`, $F(0) = 0$ and
$(F'(t))^2 = 2 \Phi_k(F(t))$. -/
theorem isGenHyperbolicPair_kubaPanholzer_ode (k : ℕ)
    {I : Set ℝ} (hI : Convex ℝ I) (hopen : IsOpen I) (ht0 : (0 : ℝ) ∈ I)
    {C S : ℝ → ℝ} (hpair : IsGenHyperbolicPair (k + 1) 2 I C S) {t : ℝ} (ht : t ∈ I) :
    (deriv (fun u ↦ C u - 1) t) ^ 2 = 2 * kubaPanholzerPhi k (C t - 1) := by
  let F : ℝ → ℝ := fun u ↦ C u - 1
  let g : ℝ → ℝ := fun u ↦ (S u) ^ 2 - 2 * kubaPanholzerPhi k (F u)
  have hF_deriv : ∀ u ∈ I, HasDerivAt F (S u) u := fun u hu ↦
    (isGenHyperbolicPair_deriv_q_two hpair hu).sub_const 1
  have hderivF : deriv F t = S t := (hF_deriv t ht).deriv
  rw [hderivF]
  have hg_const : g t = g 0 := by
    refine convex_isConst_of_hasDerivAt_zero hI hopen (fun u hu ↦ ?_) ht ht0
    have hS : HasDerivAt S ((C u) ^ k) u := by
      simpa using (hpair.2.2 u hu).2
    have hS2 : HasDerivAt (fun w ↦ (S w) ^ 2) (2 * S u * (C u) ^ k) u := by
      convert hS.pow 2 using 1
      ring
    have hPhiF : HasDerivAt (fun w ↦ kubaPanholzerPhi k (F w))
        (((F u + 1) ^ k) * S u) u :=
      (hasDerivAt_kubaPanholzerPhi k (F u)).comp u (hF_deriv u hu)
    have hF1 : F u + 1 = C u := by simp [F]
    rw [hF1] at hPhiF
    have hg_u : HasDerivAt g (2 * S u * (C u) ^ k - 2 * ((C u) ^ k * S u)) u :=
      hS2.sub (hPhiF.const_mul 2)
    convert hg_u using 1
    ring
  have hg0 : g 0 = 0 := by
    simp [g, F, hpair.1, hpair.2.1]
  linarith

end GenHyperbolic

end Papers.arxiv_2610_37931
