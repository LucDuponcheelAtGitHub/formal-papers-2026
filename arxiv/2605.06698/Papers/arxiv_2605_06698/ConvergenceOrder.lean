module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A fixed point iteration
   method for the arctangent with any odd order of convergence based on sine and cosine",
   arXiv:2605.06698 (v2), https://arxiv.org/abs/2605.06698v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06698.FixedPointMap
public import Papers.arxiv_2605_06698.HigherDerivatives
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Local Convergence and Exact Order of Convergence $2P + 1$

Formalization of Section 1 Theorem (c), Section 2.3, and Section 2.4 of Alois Schiessl,
*"A fixed point iteration method for the arctangent with any odd order of convergence based on
sine and cosine"* (`arXiv:2605.06698v2`).

For $t > 0$ and $P \ge 1$, the fixed-point operator $T_{t,P}$ satisfies $T_{t,P}(\arctan t) =
\arctan t$ (`fixedPointMap_arctan`), $T_{t,P}'(\arctan t) = 0$ (`deriv_fixedPointMap_arctan`),
$T_{t,P}^{(k)}(\arctan t) = 0$ for $1 \le k \le 2P$ (`iteratedDeriv_fixedPointMap_arctan_zero`),
and $T_{t,P}^{(2P+1)}(\arctan t) = (-1)^P (2P)! \ne 0$
(`iteratedDeriv_fixedPointMap_arctan_succ`). By continuity of $T_{t,P}'$ and $T_{t,P}^{(2P+1)}$ at
$\arctan t$, there exists a closed ball $U_\delta = \{x \in \mathbb{R} : |x - \arctan t| \le
\delta\} \subset (0, \pi/2)$ on which $T_{t,P}$ is a self-map with $|T_{t,P}'(x)| \le 1/2$ and
$|T_{t,P}^{(2P+1)}(\xi)| \ge (2P)!/2 > 0$. Applying the $C^1$ Banach fixed-point theorem on closed
intervals and Taylor's theorem with Lagrange remainder at $\arctan t$ proves that for every
$x_0 \in U_\delta$, $x_n \to \arctan t$, and whenever $x_0 \ne \arctan t$,
$$\lim_{n \to \infty} \frac{x_{n+1} - \arctan t}{(x_n - \arctan t)^{2P+1}} =
  \frac{(-1)^P}{2P + 1} \ne 0,$$
establishing exact order of convergence $2P + 1$ with asymptotic error constant $(-1)^P/(2P + 1)$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_06698.contractingWith_restrict_Icc`,
  `Papers.arxiv_2605_06698.banach_fixedPoint_interval`: Section 2.3 Banach fixed-point theorem
  for differentiable self-maps on closed intervals $[a, b] \subseteq \mathbb{R}$ with
  $|F'| \le L < 1$.
- `Papers.arxiv_2605_06698.exists_contraction_radius`: existence of a neighborhood radius
  $\delta > 0$ such that $U_\delta = \overline{B}(\arctan t, \delta) \subseteq (0, \pi/2)$ is
  $T_{t,P}$-invariant with $|T_{t,P}'| \le 1/2$ and $|T_{t,P}^{(2P+1)}| \ge (2P)!/2$.
- `Papers.arxiv_2605_06698.taylor_remainder_fixedPointMap`: Section 2.4 simplified Taylor
  expansion $T_{t,P}(x) - \arctan t = T_{t,P}^{(2P+1)}(\xi)\,(x - \arctan t)^{2P+1}/(2P+1)!$.
- `Papers.arxiv_2605_06698.tendsto_fixedPointSeq`: convergence $x_n \to \arctan t$ for every
  $x_0 \in U_\delta$.
- `Papers.arxiv_2605_06698.fixedPointSeq_ne_arctan_of_ne`: nonvanishing of $x_n - \arctan t$ for
  all $n \in \mathbb{N}$ when $x_0 \in U_\delta \setminus \{\arctan t\}$.
- `Papers.arxiv_2605_06698.tendsto_asymptotic_error_ratio`,
  `Papers.arxiv_2605_06698.asymptotic_error_const_ne_zero`,
  `Papers.arxiv_2605_06698.tendsto_error_ratio_lt_order_zero`,
  `Papers.arxiv_2605_06698.tendsto_abs_error_ratio_gt_order_atTop`,
  `Papers.arxiv_2605_06698.theorem_c_convergence_order`: Section 1 Theorem (c) and Section 2.4
  exact order of convergence $2P + 1$ with nonzero asymptotic error constant $(-1)^P/(2P + 1)$.

## Source correspondence

- Section 1, Theorem (c) (`fixedpoint_arctan.tex`, lines 111–116 / 1004–1009): local convergence
  of $x_{n+1} = T(x_n)$ to $\arctan(t)$ with order of convergence exactly $2P + 1$.
- Section 2.3 (`fixedpoint_arctan.tex`, lines 423–451 / 1308–1335): Banach fixed-point theorem
  for differentiable self-maps on closed subsets of $\mathbb{R}$ and construction of $U_\delta$.
- Section 2.4 (`fixedpoint_arctan.tex`, lines 452–539 / 1336–1426): Taylor expansion of $T(x)$
  around $\arctan(t)$ with Lagrange remainder and limit of the error ratio.

## Formalization Notes

None in this module beyond the $k = 0$ index bound of Theorem (b) recalled at lines 469 and 1355
(see `HigherDerivatives.lean` and `README.md#formalization-notes`).

## Formalization notes

- Section 2.3 (`fixedpoint_arctan.tex`, lines 429–435 / 1313–1320) states Banach's fixed-point
  theorem for a closed subset $U \subseteq \mathbb{R}$ and applies it to the closed interval
  $U_\delta = [\arctan t - \delta, \arctan t + \delta]$; `banach_fixedPoint_interval` makes
  the tacit nonempty closed-interval hypothesis `[a, b]` (`a ≤ b`) explicit for the Mean Value
  Theorem.
- Section 2.4 (`fixedpoint_arctan.tex`, lines 499, 507, 513, and German line 1319) contains minor
  typographical slips in intermediate display text (`(x_n + \arctan t)^{2P+1}` at line 499,
  `x_{n+1} - \arctan t` in prose at line 507, `T^{(P+1)}` at line 513, and `L = |F'(x)|` at
  line 1319) and tacitly assumes $x_0 \ne \arctan t$ when dividing by $(x_n - \arctan t)^{2P+1}$.
-/

public section

namespace Papers.arxiv_2605_06698

open Filter Metric Set Topology

/-! ### Section 2.3: $C^1$ Banach fixed-point theorem on closed intervals -/

/-- A differentiable self-map $F$ on a closed interval $[a, b] \subseteq \mathbb{R}$ satisfying
$|F'(x)| \le L$ with $0 \le L < 1$ restricts to a contraction with Lipschitz constant $L$. -/
theorem contractingWith_restrict_Icc {a b : ℝ} {F : ℝ → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hmaps : Set.MapsTo F (Set.Icc a b) (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x)
    (hbound : ∀ x ∈ Set.Icc a b, |deriv F x| ≤ L) :
    ContractingWith ⟨L, hL0⟩ (hmaps.restrict F (Set.Icc a b) (Set.Icc a b)) := by
  refine ⟨Subtype.mk_lt_mk.2 hL1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hdiff z hz).hasDerivAt.hasDerivWithinAt)
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using hbound z hz)
    y.2 x.2
  exact hmv

/-- **Banach fixed-point theorem for differentiable self-maps on closed intervals** (Section 2.3):
if $a \le b$, $F([a, b]) \subseteq [a, b]$, $F$ is differentiable on $[a, b]$, and
$|F'(x)| \le L < 1$ for all $x \in [a, b]$, then $F|_{[a,b]}$ is `ContractingWith L`, $F$ admits
a unique fixed point $x^* \in [a, b]$, and $F^{[n]}(x_0) \to x^*$ for every $x_0 \in [a, b]$. -/
theorem banach_fixedPoint_interval {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hmaps : Set.MapsTo F (Set.Icc a b) (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x)
    (hbound : ∀ x ∈ Set.Icc a b, |deriv F x| ≤ L) :
    ContractingWith ⟨L, hL0⟩ (hmaps.restrict F (Set.Icc a b) (Set.Icc a b)) ∧
      ∃ x_star ∈ Set.Icc a b,
        Function.IsFixedPt F x_star ∧
        (∀ y ∈ Set.Icc a b, Function.IsFixedPt F y → y = x_star) ∧
        (∀ x₀ ∈ Set.Icc a b,
          Filter.Tendsto (fun n ↦ F^[n] x₀) Filter.atTop (nhds x_star)) := by
  have hcontr := contractingWith_restrict_Icc hL0 hL1 hmaps hdiff hbound
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab
  obtain ⟨x_star, hx_mem, hx_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' isClosed_Icc.isComplete hmaps ha_mem (edist_ne_top a (F a))
  have huniq : ∀ y ∈ Set.Icc a b, Function.IsFixedPt F y → y = x_star := by
    intro y hy_mem hy_fix
    have hy_pt : Function.IsFixedPt (hmaps.restrict F (Set.Icc a b) (Set.Icc a b))
        ⟨y, hy_mem⟩ := Subtype.ext hy_fix
    have hx_pt : Function.IsFixedPt (hmaps.restrict F (Set.Icc a b) (Set.Icc a b))
        ⟨x_star, hx_mem⟩ := Subtype.ext hx_fix
    have hsub_eq :=
      (hcontr.eq_or_edist_eq_top_of_fixedPoints hy_pt hx_pt).resolve_right (edist_ne_top _ _)
    exact congrArg Subtype.val hsub_eq
  refine ⟨hcontr, x_star, hx_mem, hx_fix, huniq, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨y₀, hy₀_mem, hy₀_fix, hy₀_tendsto, _⟩ :=
    hcontr.exists_fixedPoint' isClosed_Icc.isComplete hmaps hx₀ (edist_ne_top x₀ (F x₀))
  rwa [huniq y₀ hy₀_mem hy₀_fix] at hy₀_tendsto

/-! ### Local contraction neighborhood $U_\delta = \overline{B}(\arctan t, \delta)$ -/

private lemma denom_arctan_pos {t : ℝ} :
    0 < Real.cos (Real.arctan t) + t * Real.sin (Real.arctan t) :=
  denom_pos_of_mem_Ioo t (Real.arctan t)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- **Existence of the contraction neighborhood $U_\delta$** (Section 2.3): for every $t > 0$ and
$P \ge 1$, there exists $\delta > 0$ such that $U_\delta = \overline{B}(\arctan t, \delta)$ lies
inside $(0, \pi/2)$, is forward-invariant under $T_{t,P}$, and satisfies $|T_{t,P}'(x)| \le 1/2$
and $|T_{t,P}^{(2P+1)}(\xi)| \ge (2P)!/2$ for all $x, \xi \in U_\delta$. -/
theorem exists_contraction_radius {t : ℝ} (ht : 0 < t) {P : ℕ} (hP : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (Real.arctan t) δ ⊆ Set.Ioo 0 (Real.pi / 2) ∧
      Set.MapsTo (fixedPointMap t P)
        (Metric.closedBall (Real.arctan t) δ) (Metric.closedBall (Real.arctan t) δ) ∧
      (∀ x ∈ Metric.closedBall (Real.arctan t) δ, |deriv (fixedPointMap t P) x| ≤ 1 / 2) ∧
      (∀ ξ ∈ Metric.closedBall (Real.arctan t) δ,
        ((2 * P).factorial : ℝ) / 2 ≤ |iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ|) := by
  set a := Real.arctan t
  have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 ht, Real.arctan_lt_pi_div_two t⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds ha_Ioo)
  have hden : Real.cos a + t * Real.sin a ≠ 0 := denom_arctan_pos.ne'
  have hcont_deriv : ContinuousAt (deriv (fixedPointMap t P)) a := by
    have hcd : ContDiffAt ℝ (0 : WithTop ℕ∞) (iteratedDeriv 1 (fixedPointMap t P)) a :=
      contDiffAt_iteratedDeriv_fixedPointMap hden P 1
    simpa [iteratedDeriv_one] using hcd.continuousAt
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.continuousAt_iff.1 hcont_deriv (1 / 2) (by norm_num)
  have hcont_higher : ContinuousAt (iteratedDeriv (2 * P + 1) (fixedPointMap t P)) a := by
    have hcd : ContDiffAt ℝ (0 : WithTop ℕ∞) (iteratedDeriv (2 * P + 1) (fixedPointMap t P)) a :=
      contDiffAt_iteratedDeriv_fixedPointMap hden P (2 * P + 1)
    exact hcd.continuousAt
  set c : ℝ := ((2 * P).factorial : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.2 (Nat.factorial_pos (2 * P))
  obtain ⟨δ₃, hδ₃, hball₃⟩ :=
    Metric.continuousAt_iff.1 hcont_higher (c / 2) (by positivity)
  refine ⟨min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)), by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply hball₁
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [min_le_left (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2))]
  · have hsub :
        Metric.closedBall a (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2))) ⊆
          Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      intro x hx
      apply hball₁
      rw [Metric.mem_closedBall] at hx ⊢
      linarith [min_le_left (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2))]
    have hbound :
        ∀ x ∈ Metric.closedBall a (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2))),
          |deriv (fixedPointMap t P) x| ≤ 1 / 2 := by
      intro x hx
      rw [Metric.mem_closedBall] at hx
      have hx₂ : dist x a < δ₂ := by
        have hle := le_trans (min_le_right (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
          (min_le_left (δ₂ / 2) (δ₃ / 2))
        linarith
      have hdist := hball₂ hx₂
      rw [deriv_fixedPointMap_arctan t hP, Real.dist_eq, sub_zero] at hdist
      exact le_of_lt hdist
    intro x hx
    have ha_ball : a ∈ Metric.closedBall a (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2))) :=
      Metric.mem_closedBall_self (by positivity)
    have hdiff :
        ∀ z ∈ Metric.closedBall a (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2))),
          DifferentiableAt ℝ (fixedPointMap t P) z := by
      intro z hz
      have hz_Ioo := Icc_subset_Ioo_arctan ht (Set.Ioo_subset_Icc_self (hsub hz))
      exact ((contDiffOn_fixedPointMap_Ioo t P (n := 1)).differentiableOn one_ne_zero z
        hz_Ioo).differentiableAt (isOpen_Ioo.mem_nhds hz_Ioo)
    have hconv_ball :
        Convex ℝ (Metric.closedBall a (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))) :=
      convex_closedBall a (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
    have hmv := hconv_ball.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hdiff z hz).hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hbound z hz)
      ha_ball hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
    rw [Real.norm_eq_abs, Real.norm_eq_abs, fixedPointMap_arctan] at hmv
    dsimp [a] at hx hmv ⊢
    have hrad_pos : 0 < min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)) := by positivity
    linarith
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    have hx₂ : dist x a < δ₂ := by
      have hle := le_trans (min_le_right (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
        (min_le_left (δ₂ / 2) (δ₃ / 2))
      linarith
    have hdist := hball₂ hx₂
    rw [deriv_fixedPointMap_arctan t hP, Real.dist_eq, sub_zero] at hdist
    exact le_of_lt hdist
  · intro ξ hξ
    rw [Metric.mem_closedBall] at hξ
    have hξ₃ : dist ξ a < δ₃ := by
      have hle := le_trans (min_le_right (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
        (min_le_right (δ₂ / 2) (δ₃ / 2))
      linarith
    have hdist := hball₃ hξ₃
    rw [Real.dist_eq, iteratedDeriv_fixedPointMap_arctan_succ t hP] at hdist
    have habs_a : |(-1 : ℝ) ^ P * c| = c := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hc_pos]
    have hrev := abs_sub_abs_le_abs_sub ((-1 : ℝ) ^ P * c)
      (iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ)
    rw [habs_a, abs_sub_comm] at hrev
    linarith

/-! ### Section 2.4: Taylor expansion around $\arctan(t)$ and order of convergence $2P + 1$ -/

/-- **Taylor expansion of $T_{t,P}$ around $\arctan(t)$** (Section 2.4): for $t > 0$, $P \ge 1$,
and $x \in U_\delta \setminus \{\arctan t\}$ with $U_\delta \subseteq (0, \pi/2)$, all Taylor
terms of degrees $1 \le k \le 2P$ vanish while the degree-$0$ term equals $\arctan(t)$, leaving
$$T_{t,P}(x) - \arctan t = T_{t,P}^{(2P+1)}(\xi)\,\frac{(x - \arctan t)^{2P+1}}{(2P + 1)!}$$
for some $\xi$ strictly between $\arctan(t)$ and $x$. -/
theorem taylor_remainder_fixedPointMap {t δ x : ℝ} (ht : 0 < t) {P : ℕ} (hP : 1 ≤ P)
    (hsub : Metric.closedBall (Real.arctan t) δ ⊆ Set.Ioo 0 (Real.pi / 2))
    (hx : x ∈ Metric.closedBall (Real.arctan t) δ) (hx_ne : x ≠ Real.arctan t) :
    ∃ ξ ∈ Set.uIoo (Real.arctan t) x,
      fixedPointMap t P x - Real.arctan t =
        iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ *
          ((x - Real.arctan t) ^ (2 * P + 1) / ((2 * P + 1).factorial : ℝ)) := by
  set a := Real.arctan t
  have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 ht, Real.arctan_lt_pi_div_two t⟩
  have huIcc_sub : Set.uIcc a x ⊆ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    have hx_Ioo := hsub hx
    intro y hy
    rcases le_total a x with hle | hle
    · rw [Set.uIcc, Set.mem_Icc, min_eq_left hle, max_eq_right hle] at hy
      exact ⟨by linarith [ha_Ioo.1, hy.1], by linarith [hx_Ioo.2, hy.2]⟩
    · rw [Set.uIcc, Set.mem_Icc, min_eq_right hle, max_eq_left hle] at hy
      exact ⟨by linarith [hx_Ioo.1, hy.1], by linarith [ha_Ioo.2, hy.2]⟩
  have hcd_Ioo :
      ContDiffOn ℝ (((2 * P + 1 : ℕ) : WithTop ℕ∞)) (fixedPointMap t P)
        (Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
    (contDiffOn_fixedPointMap_Icc ht P).mono Set.Ioo_subset_Icc_self
  have hcd_uIcc :
      ContDiffOn ℝ (((2 * P + 1 : ℕ) : WithTop ℕ∞)) (fixedPointMap t P) (Set.uIcc a x) :=
    hcd_Ioo.mono huIcc_sub
  obtain ⟨ξ, hξ_mem, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hx_ne.symm hcd_uIcc
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx_ne.symm
  have htaylor : taylorWithinEval (fixedPointMap t P) (2 * P) (Set.uIcc a x) a x = a := by
    rw [taylor_within_apply, Finset.sum_range_succ']
    have hrest :
        ∑ k ∈ Finset.range (2 * P),
          ((((k + 1).factorial : ℝ)⁻¹ * (x - a) ^ (k + 1)) •
            iteratedDerivWithin (k + 1) (fixedPointMap t P) (Set.uIcc a x) a) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < 2 * P := Finset.mem_range.1 hk
      have ha_big := Icc_subset_Ioo_arctan ht (Set.Ioo_subset_Icc_self ha_Ioo)
      have hcd_at :
          ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fixedPointMap t P) a :=
        (contDiffOn_fixedPointMap_Ioo t P).contDiffAt (isOpen_Ioo.mem_nhds ha_big)
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hcd_at Set.left_mem_uIcc,
        iteratedDeriv_fixedPointMap_arctan_zero t hP (by omega) (by omega), smul_zero]
    rw [hrest, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      one_smul, iteratedDerivWithin_zero, fixedPointMap_arctan]
  rw [htaylor, mul_div_assoc] at hrem
  exact ⟨ξ, hξ_mem, hrem⟩

/-- Forward invariance of $U_\delta = \overline{B}(\arctan t, \delta)$ along the iteration
sequence $x_n = T_{t,P}^{[n]}(x_0)$. -/
theorem fixedPointSeq_mem_closedBall {t δ : ℝ} {P : ℕ}
    (hmaps : Set.MapsTo (fixedPointMap t P)
      (Metric.closedBall (Real.arctan t) δ) (Metric.closedBall (Real.arctan t) δ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall (Real.arctan t) δ) (n : ℕ) :
    fixedPointSeq t P x₀ n ∈ Metric.closedBall (Real.arctan t) δ := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [fixedPointSeq_succ]
    exact hmaps ih

/-- **Local convergence of the iteration sequence** (Section 2.3 and Theorem (c)): for every
$t > 0$, $P \ge 1$, contraction radius $\delta > 0$, and initial value $x_0 \in U_\delta$,
$$x_n \to \arctan(t) \quad \text{as } n \to \infty.$$ -/
theorem tendsto_fixedPointSeq {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {P : ℕ}
    (hsub : Metric.closedBall (Real.arctan t) δ ⊆ Set.Ioo 0 (Real.pi / 2))
    (hmaps : Set.MapsTo (fixedPointMap t P)
      (Metric.closedBall (Real.arctan t) δ) (Metric.closedBall (Real.arctan t) δ))
    (hbound : ∀ x ∈ Metric.closedBall (Real.arctan t) δ,
      |deriv (fixedPointMap t P) x| ≤ 1 / 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall (Real.arctan t) δ) :
    Filter.Tendsto (fixedPointSeq t P x₀) Filter.atTop (nhds (Real.arctan t)) := by
  set a := Real.arctan t
  have hab : a - δ ≤ a + δ := by linarith
  have hmaps_Icc : Set.MapsTo (fixedPointMap t P) (Set.Icc (a - δ) (a + δ))
      (Set.Icc (a - δ) (a + δ)) := by
    simpa [Real.closedBall_eq_Icc] using hmaps
  have hdiff_Icc : ∀ x ∈ Set.Icc (a - δ) (a + δ), DifferentiableAt ℝ (fixedPointMap t P) x := by
    intro x hx
    rw [← Real.closedBall_eq_Icc] at hx
    have hx_Ioo := Icc_subset_Ioo_arctan ht (Set.Ioo_subset_Icc_self (hsub hx))
    exact ((contDiffOn_fixedPointMap_Ioo t P (n := 1)).differentiableOn one_ne_zero x
      hx_Ioo).differentiableAt (isOpen_Ioo.mem_nhds hx_Ioo)
  have hbound_Icc : ∀ x ∈ Set.Icc (a - δ) (a + δ), |deriv (fixedPointMap t P) x| ≤ 1 / 2 := by
    intro x hx
    rw [← Real.closedBall_eq_Icc] at hx
    exact hbound x hx
  obtain ⟨_, x_star, hx_mem, _, huniq, htendsto⟩ :=
    banach_fixedPoint_interval hab (by norm_num) (by norm_num) hmaps_Icc hdiff_Icc hbound_Icc
  have ha_mem : a ∈ Set.Icc (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  have hstar_eq : x_star = a := (huniq a ha_mem (fixedPointMap_arctan t P)).symm
  have hx₀_Icc : x₀ ∈ Set.Icc (a - δ) (a + δ) := by
    rwa [← Real.closedBall_eq_Icc]
  have hlim := htendsto x₀ hx₀_Icc
  rw [fixedPointSeq_def, ← hstar_eq]
  exact hlim

/-- If $x_0 \in U_\delta \setminus \{\arctan t\}$ and $|T_{t,P}^{(2P+1)}| \ge (2P)!/2 > 0$ on
$U_\delta$, then no iterate $x_n$ hits $\arctan(t)$ in finitely many steps. -/
theorem fixedPointSeq_ne_arctan_of_ne {t δ : ℝ} (ht : 0 < t) {P : ℕ} (hP : 1 ≤ P)
    (hsub : Metric.closedBall (Real.arctan t) δ ⊆ Set.Ioo 0 (Real.pi / 2))
    (hmaps : Set.MapsTo (fixedPointMap t P)
      (Metric.closedBall (Real.arctan t) δ) (Metric.closedBall (Real.arctan t) δ))
    (hlower : ∀ ξ ∈ Metric.closedBall (Real.arctan t) δ,
      ((2 * P).factorial : ℝ) / 2 ≤ |iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ|)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall (Real.arctan t) δ) (hx₀_ne : x₀ ≠ Real.arctan t) :
    ∀ n : ℕ, fixedPointSeq t P x₀ n ≠ Real.arctan t := by
  intro n
  induction n with
  | zero => simpa using hx₀_ne
  | succ n ih =>
    have hxn_mem := fixedPointSeq_mem_closedBall hmaps hx₀ n
    obtain ⟨ξ, hξ_mem, hrem⟩ :=
      taylor_remainder_fixedPointMap ht hP hsub hxn_mem ih
    have hξ_ball : ξ ∈ Metric.closedBall (Real.arctan t) δ := by
      rw [Real.closedBall_eq_Icc, Set.mem_Icc] at hxn_mem ⊢
      rcases le_total (Real.arctan t) (fixedPointSeq t P x₀ n) with hle | hle
      · rw [Set.uIoo, Set.mem_Ioo, min_eq_left hle, max_eq_right hle] at hξ_mem
        exact ⟨by linarith [hxn_mem.1, hξ_mem.1], by linarith [hxn_mem.2, hξ_mem.2]⟩
      · rw [Set.uIoo, Set.mem_Ioo, min_eq_right hle, max_eq_left hle] at hξ_mem
        exact ⟨by linarith [hxn_mem.1, hξ_mem.1], by linarith [hxn_mem.2, hξ_mem.2]⟩
    have hderiv_ne : iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ ≠ 0 := by
      have hpos : (0 : ℝ) < ((2 * P).factorial : ℝ) / 2 := by
        have := Nat.cast_pos (α := ℝ).2 (Nat.factorial_pos (2 * P))
        linarith
      have hle := hlower ξ hξ_ball
      intro hzero
      rw [hzero, abs_zero] at hle
      linarith
    have hdiff_ne : fixedPointSeq t P x₀ n - Real.arctan t ≠ 0 := sub_ne_zero.2 ih
    have hfac_ne : (((2 * P + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hprod_ne :
        iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ *
          ((fixedPointSeq t P x₀ n - Real.arctan t) ^ (2 * P + 1) /
            ((2 * P + 1).factorial : ℝ)) ≠ 0 :=
      mul_ne_zero hderiv_ne (div_ne_zero (pow_ne_zero _ hdiff_ne) hfac_ne)
    rw [fixedPointSeq_succ]
    exact sub_ne_zero.1 (hrem ▸ hprod_ne)

/-- Nonvanishing of the asymptotic error constant $(-1)^P / (2P + 1)$. -/
theorem asymptotic_error_const_ne_zero (P : ℕ) :
    (-1 : ℝ) ^ P / (2 * P + 1 : ℝ) ≠ 0 :=
  div_ne_zero (pow_ne_zero P (by norm_num)) (by positivity)

/-- **Exact order of convergence $2P + 1$ and asymptotic error constant** (Section 1 Theorem (c)
and Section 2.4): for every $t > 0$, $P \ge 1$, and $x_0 \in U_\delta \setminus \{\arctan t\}$,
$$\lim_{n \to \infty} \frac{x_{n+1} - \arctan t}{(x_n - \arctan t)^{2P+1}} =
  \frac{(-1)^P}{2P + 1}.$$ -/
theorem tendsto_asymptotic_error_ratio {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {P : ℕ} (hP : 1 ≤ P)
    (hsub : Metric.closedBall (Real.arctan t) δ ⊆ Set.Ioo 0 (Real.pi / 2))
    (hmaps : Set.MapsTo (fixedPointMap t P)
      (Metric.closedBall (Real.arctan t) δ) (Metric.closedBall (Real.arctan t) δ))
    (hbound : ∀ x ∈ Metric.closedBall (Real.arctan t) δ,
      |deriv (fixedPointMap t P) x| ≤ 1 / 2)
    (hlower : ∀ ξ ∈ Metric.closedBall (Real.arctan t) δ,
      ((2 * P).factorial : ℝ) / 2 ≤ |iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ|)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall (Real.arctan t) δ) (hx₀_ne : x₀ ≠ Real.arctan t) :
    Filter.Tendsto
      (fun n ↦ (fixedPointSeq t P x₀ (n + 1) - Real.arctan t) /
        (fixedPointSeq t P x₀ n - Real.arctan t) ^ (2 * P + 1))
      Filter.atTop (nhds ((-1 : ℝ) ^ P / (2 * P + 1 : ℝ))) := by
  set a := Real.arctan t
  have hne_all := fixedPointSeq_ne_arctan_of_ne ht hP hsub hmaps hlower hx₀ hx₀_ne
  have hex : ∀ n : ℕ, ∃ ξ ∈ Set.uIoo a (fixedPointSeq t P x₀ n),
      fixedPointMap t P (fixedPointSeq t P x₀ n) - a =
        iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ *
          ((fixedPointSeq t P x₀ n - a) ^ (2 * P + 1) / ((2 * P + 1).factorial : ℝ)) :=
    fun n ↦ taylor_remainder_fixedPointMap ht hP hsub
      (fixedPointSeq_mem_closedBall hmaps hx₀ n) (hne_all n)
  choose ξ hξ_mem hrem using hex
  have hratio_eq :
      (fun n ↦ (fixedPointSeq t P x₀ (n + 1) - a) /
        (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1)) =
      fun n ↦ iteratedDeriv (2 * P + 1) (fixedPointMap t P) (ξ n) /
        ((2 * P + 1).factorial : ℝ) := by
    ext n
    have hpow_ne : (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1) ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.2 (hne_all n))
    rw [fixedPointSeq_succ, hrem n]
    field_simp [hpow_ne]
  rw [hratio_eq]
  have hseq_tendsto : Filter.Tendsto (fixedPointSeq t P x₀) Filter.atTop (nhds a) :=
    tendsto_fixedPointSeq ht hδ hsub hmaps hbound hx₀
  have hξ_tendsto : Filter.Tendsto ξ Filter.atTop (nhds a) := by
    rw [tendsto_iff_dist_tendsto_zero] at hseq_tendsto ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hseq_tendsto
    have hmem := hξ_mem n
    rcases le_total a (fixedPointSeq t P x₀ n) with hle | hle
    · have h1 : a < ξ n := by simpa [Set.uIoo, min_eq_left hle] using hmem.1
      have h2 : ξ n < fixedPointSeq t P x₀ n := by
        simpa [Set.uIoo, max_eq_right hle] using hmem.2
      simp only [Real.dist_eq, abs_of_pos (sub_pos.2 h1),
        abs_of_pos (sub_pos.2 (lt_trans h1 h2))]
      linarith
    · have h1 : fixedPointSeq t P x₀ n < ξ n := by
        simpa [Set.uIoo, min_eq_right hle] using hmem.1
      have h2 : ξ n < a := by simpa [Set.uIoo, max_eq_left hle] using hmem.2
      simp only [Real.dist_eq, abs_of_neg (sub_neg.2 h2),
        abs_of_neg (sub_neg.2 (lt_trans h1 h2))]
      linarith
  have hcont_higher : ContinuousAt (iteratedDeriv (2 * P + 1) (fixedPointMap t P)) a := by
    have hcd : ContDiffAt ℝ (0 : WithTop ℕ∞) (iteratedDeriv (2 * P + 1) (fixedPointMap t P)) a :=
      contDiffAt_iteratedDeriv_fixedPointMap denom_arctan_pos.ne' P (2 * P + 1)
    exact hcd.continuousAt
  have hlim_num :
      Filter.Tendsto (fun n ↦ iteratedDeriv (2 * P + 1) (fixedPointMap t P) (ξ n))
        Filter.atTop (nhds (iteratedDeriv (2 * P + 1) (fixedPointMap t P) a)) :=
    hcont_higher.tendsto.comp hξ_tendsto
  have hlim_div := hlim_num.div_const (((2 * P + 1).factorial : ℕ) : ℝ)
  have hconst_eq :
      iteratedDeriv (2 * P + 1) (fixedPointMap t P) a / (((2 * P + 1).factorial : ℕ) : ℝ) =
        (-1 : ℝ) ^ P / (2 * P + 1 : ℝ) := by
    rw [iteratedDeriv_fixedPointMap_arctan_succ t hP, Nat.factorial_succ]
    have hfac_ne : (((2 * P).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hfac_ne]
  rwa [hconst_eq] at hlim_div

/-- For any exponent $q < 2P + 1$, the lower-order error ratio tends to $0$. -/
theorem tendsto_error_ratio_lt_order_zero {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {P : ℕ}
    (hP : 1 ≤ P) (hsub : Metric.closedBall (Real.arctan t) δ ⊆ Set.Ioo 0 (Real.pi / 2))
    (hmaps : Set.MapsTo (fixedPointMap t P)
      (Metric.closedBall (Real.arctan t) δ) (Metric.closedBall (Real.arctan t) δ))
    (hbound : ∀ x ∈ Metric.closedBall (Real.arctan t) δ,
      |deriv (fixedPointMap t P) x| ≤ 1 / 2)
    (hlower : ∀ ξ ∈ Metric.closedBall (Real.arctan t) δ,
      ((2 * P).factorial : ℝ) / 2 ≤ |iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ|)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall (Real.arctan t) δ) (hx₀_ne : x₀ ≠ Real.arctan t)
    {q : ℕ} (hq : q < 2 * P + 1) :
    Filter.Tendsto
      (fun n ↦ (fixedPointSeq t P x₀ (n + 1) - Real.arctan t) /
        (fixedPointSeq t P x₀ n - Real.arctan t) ^ q)
      Filter.atTop (nhds 0) := by
  set a := Real.arctan t
  have hne_all := fixedPointSeq_ne_arctan_of_ne ht hP hsub hmaps hlower hx₀ hx₀_ne
  have hlim_ratio :=
    tendsto_asymptotic_error_ratio ht hδ hP hsub hmaps hbound hlower hx₀ hx₀_ne
  have hseq := tendsto_fixedPointSeq ht hδ hsub hmaps hbound hx₀
  have hdiff_zero :
      Filter.Tendsto (fun n ↦ fixedPointSeq t P x₀ n - a) Filter.atTop (nhds 0) := by
    simpa [a, sub_self] using hseq.sub_const a
  have hpow_zero :
      Filter.Tendsto (fun n ↦ (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1 - q))
        Filter.atTop (nhds 0) := by
    simpa [zero_pow (by omega : 2 * P + 1 - q ≠ 0)] using hdiff_zero.pow (2 * P + 1 - q)
  have hprod_eq :
      (fun n ↦ (fixedPointSeq t P x₀ (n + 1) - a) / (fixedPointSeq t P x₀ n - a) ^ q) =
        fun n ↦ ((fixedPointSeq t P x₀ (n + 1) - a) /
          (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1)) *
            (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1 - q) := by
    ext n
    have hdiff_ne : fixedPointSeq t P x₀ n - a ≠ 0 := sub_ne_zero.2 (hne_all n)
    have hexp : q + (2 * P + 1 - q) = 2 * P + 1 := by omega
    have hpow :
        (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1) =
          (fixedPointSeq t P x₀ n - a) ^ q *
            (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1 - q) := by
      rw [← pow_add, hexp]
    have hp1 : (fixedPointSeq t P x₀ n - a) ^ q ≠ 0 := pow_ne_zero _ hdiff_ne
    have hp2 : (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1 - q) ≠ 0 := pow_ne_zero _ hdiff_ne
    rw [hpow]
    field_simp [hp1, hp2]
  rw [hprod_eq]
  simpa using hlim_ratio.mul hpow_zero

/-- For any exponent $q > 2P + 1$, the higher-order absolute error ratio diverges to $+\infty$,
confirming that the order of convergence is not strictly larger than $2P + 1$. -/
theorem tendsto_abs_error_ratio_gt_order_atTop {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {P : ℕ}
    (hP : 1 ≤ P) (hsub : Metric.closedBall (Real.arctan t) δ ⊆ Set.Ioo 0 (Real.pi / 2))
    (hmaps : Set.MapsTo (fixedPointMap t P)
      (Metric.closedBall (Real.arctan t) δ) (Metric.closedBall (Real.arctan t) δ))
    (hbound : ∀ x ∈ Metric.closedBall (Real.arctan t) δ,
      |deriv (fixedPointMap t P) x| ≤ 1 / 2)
    (hlower : ∀ ξ ∈ Metric.closedBall (Real.arctan t) δ,
      ((2 * P).factorial : ℝ) / 2 ≤ |iteratedDeriv (2 * P + 1) (fixedPointMap t P) ξ|)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall (Real.arctan t) δ) (hx₀_ne : x₀ ≠ Real.arctan t)
    {q : ℕ} (hq : 2 * P + 1 < q) :
    Filter.Tendsto
      (fun n ↦ |(fixedPointSeq t P x₀ (n + 1) - Real.arctan t) /
        (fixedPointSeq t P x₀ n - Real.arctan t) ^ q|)
      Filter.atTop Filter.atTop := by
  set a := Real.arctan t
  have hne_all := fixedPointSeq_ne_arctan_of_ne ht hP hsub hmaps hlower hx₀ hx₀_ne
  have hlim_ratio :=
    (tendsto_asymptotic_error_ratio ht hδ hP hsub hmaps hbound hlower hx₀ hx₀_ne).abs
  have hconst_pos : 0 < |(-1 : ℝ) ^ P / (2 * P + 1 : ℝ)| :=
    abs_pos.2 (asymptotic_error_const_ne_zero P)
  have hseq := tendsto_fixedPointSeq ht hδ hsub hmaps hbound hx₀
  have habs_diff_zero :
      Filter.Tendsto (fun n ↦ |fixedPointSeq t P x₀ n - a|) Filter.atTop (nhds 0) := by
    simpa [a, sub_self, abs_zero] using (hseq.sub_const a).abs
  have hpow_gt :
      Filter.Tendsto (fun n ↦ |fixedPointSeq t P x₀ n - a| ^ (q - (2 * P + 1)))
        Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · simpa [zero_pow (by omega : q - (2 * P + 1) ≠ 0)] using
        habs_diff_zero.pow (q - (2 * P + 1))
    · exact pow_pos (abs_pos.2 (sub_ne_zero.2 (hne_all n))) _
  have hinv_atTop :
      Filter.Tendsto (fun n ↦ (|fixedPointSeq t P x₀ n - a| ^ (q - (2 * P + 1)))⁻¹)
        Filter.atTop Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_gt
  have hprod_eq :
      (fun n ↦ |(fixedPointSeq t P x₀ (n + 1) - a) / (fixedPointSeq t P x₀ n - a) ^ q|) =
        fun n ↦ |(fixedPointSeq t P x₀ (n + 1) - a) /
          (fixedPointSeq t P x₀ n - a) ^ (2 * P + 1)| *
            (|fixedPointSeq t P x₀ n - a| ^ (q - (2 * P + 1)))⁻¹ := by
    ext n
    have hdiff_ne : fixedPointSeq t P x₀ n - a ≠ 0 := sub_ne_zero.2 (hne_all n)
    have hexp : 2 * P + 1 + (q - (2 * P + 1)) = q := by omega
    have hpow :
        |fixedPointSeq t P x₀ n - a| ^ q =
          |fixedPointSeq t P x₀ n - a| ^ (2 * P + 1) *
            |fixedPointSeq t P x₀ n - a| ^ (q - (2 * P + 1)) := by
      rw [← pow_add, hexp]
    have hp1 : |fixedPointSeq t P x₀ n - a| ^ (2 * P + 1) ≠ 0 :=
      pow_ne_zero _ (abs_ne_zero.2 hdiff_ne)
    have hp2 : |fixedPointSeq t P x₀ n - a| ^ (q - (2 * P + 1)) ≠ 0 :=
      pow_ne_zero _ (abs_ne_zero.2 hdiff_ne)
    rw [abs_div, abs_div, abs_pow, abs_pow, hpow]
    field_simp [hp1, hp2]
  rw [hprod_eq]
  exact hlim_ratio.pos_mul_atTop hconst_pos hinv_atTop

/-- **Main Theorem (c)** (Section 1, lines 111–116): for every $t > 0$ and $P \ge 1$, there exists
a neighborhood radius $\delta > 0$ around $\arctan(t)$ with $\overline{B}(\arctan t, \delta)
\subseteq [0, \pi/2]$ such that for every initial value $x_0 \in \overline{B}(\arctan t, \delta)$,
all iterates stay in $[0, \pi/2]$, $x_n \to \arctan(t)$, and for every $x_0 \ne \arctan(t)$ in
this neighborhood, the order of convergence is exactly $2P + 1$ with nonzero asymptotic error
constant $(-1)^P / (2P + 1)$. -/
theorem theorem_c_convergence_order {t : ℝ} (ht : 0 < t) {P : ℕ} (hP : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (Real.arctan t) δ ⊆ Set.Icc 0 (Real.pi / 2) ∧
      ∀ x₀ ∈ Metric.closedBall (Real.arctan t) δ,
        (∀ n : ℕ, fixedPointSeq t P x₀ n ∈ Set.Icc 0 (Real.pi / 2)) ∧
        Filter.Tendsto (fixedPointSeq t P x₀) Filter.atTop (nhds (Real.arctan t)) ∧
        (x₀ ≠ Real.arctan t →
          (∀ n : ℕ, fixedPointSeq t P x₀ n ≠ Real.arctan t) ∧
          Filter.Tendsto
            (fun n ↦ (fixedPointSeq t P x₀ (n + 1) - Real.arctan t) /
              (fixedPointSeq t P x₀ n - Real.arctan t) ^ (2 * P + 1))
            Filter.atTop (nhds ((-1 : ℝ) ^ P / (2 * P + 1 : ℝ))) ∧
          (-1 : ℝ) ^ P / (2 * P + 1 : ℝ) ≠ 0 ∧
          (∀ q < 2 * P + 1,
            Filter.Tendsto
              (fun n ↦ (fixedPointSeq t P x₀ (n + 1) - Real.arctan t) /
                (fixedPointSeq t P x₀ n - Real.arctan t) ^ q)
              Filter.atTop (nhds 0)) ∧
          (∀ q, 2 * P + 1 < q →
            Filter.Tendsto
              (fun n ↦ |(fixedPointSeq t P x₀ (n + 1) - Real.arctan t) /
                (fixedPointSeq t P x₀ n - Real.arctan t) ^ q|)
              Filter.atTop Filter.atTop)) := by
  obtain ⟨δ, hδ, hsub, hmaps, hbound, hlower⟩ := exists_contraction_radius ht hP
  refine ⟨δ, hδ, hsub.trans Set.Ioo_subset_Icc_self, fun x₀ hx₀ ↦ ?_⟩
  refine ⟨fun n ↦ Set.Ioo_subset_Icc_self (hsub (fixedPointSeq_mem_closedBall hmaps hx₀ n)),
    tendsto_fixedPointSeq ht hδ hsub hmaps hbound hx₀, fun hx₀_ne ↦ ?_⟩
  exact ⟨fixedPointSeq_ne_arctan_of_ne ht hP hsub hmaps hlower hx₀ hx₀_ne,
    tendsto_asymptotic_error_ratio ht hδ hP hsub hmaps hbound hlower hx₀ hx₀_ne,
    asymptotic_error_const_ne_zero P,
    fun q hq ↦ tendsto_error_ratio_lt_order_zero ht hδ hP hsub hmaps hbound hlower hx₀ hx₀_ne hq,
    fun q hq ↦ tendsto_abs_error_ratio_gt_order_atTop ht hδ hP hsub hmaps hbound hlower hx₀ hx₀_ne
      hq⟩

end Papers.arxiv_2605_06698
