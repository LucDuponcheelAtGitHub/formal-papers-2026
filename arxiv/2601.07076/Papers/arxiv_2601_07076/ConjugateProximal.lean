module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, "Primal-Dual
   algorithms for Abstract convex functions with respect to quadratic functions",
   arXiv:2601.07076, https://arxiv.org/abs/2601.07076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07076.Preliminaries

import PaperLib.Analysis.Variational.InfimalConvolution

/-!
# Proximal Point Algorithms on the Quadratic Elementary Class

Formalization of Appendix A of Bednarczuk and Tran, *Primal-Dual algorithms for Abstract convex
functions with respect to quadratic functions* (`arXiv:2601.07076v1`, lines 1323–1474), studying
proximal algorithms on `WithLp 2 (ℝ × X)` for `h : WithLp 2 (ℝ × X) → EReal` via
`primalSubdifferential`.

## Main declarations

* `Papers.arxiv_2601_07076.IsConjProxSeq`, `Papers.arxiv_2601_07076.isConjProxSeq_def`,
  `Papers.arxiv_2601_07076.isConjProxSeq_iff`,
  `Papers.arxiv_2601_07076.IsConjProxSeq.apply_succ_ne_bot`,
  `Papers.arxiv_2601_07076.IsConjProxSeq.apply_succ_ne_top`,
  `Papers.arxiv_2601_07076.IsConjProxSeq.apply_ne_bot`,
  `Papers.arxiv_2601_07076.IsConjProxSeq.isProper`: Algorithm 4 predicate and
  finiteness/properness properties.
* `Papers.arxiv_2601_07076.conjProxSeq_step_ineq`,
  `Papers.arxiv_2601_07076.conjProxSeq_step_self_ineq`,
  `Papers.arxiv_2601_07076.antitone_conjProxSeq_apply`: one-step descent and monotonicity of
  `n ↦ h (φ n)`.
* `Papers.arxiv_2601_07076.conjProxSeq_bounded`,
  `Papers.arxiv_2601_07076.conjProxSeq_bounded_of_le`,
  `Papers.arxiv_2601_07076.tendsto_conjProxSeq_u_sub_zero`,
  `Papers.arxiv_2601_07076.conjProxSeq_isMinOn_of_subseq`,
  `Papers.arxiv_2601_07076.conjProxSeq_subseq_tendsto_isMinOn`,
  `Papers.arxiv_2601_07076.exists_conjProxSeq_unbounded_of_no_lower_bound`: boundedness, step
  regularity, subsequence convergence, and the unbounded counterexample without a lower bound.
* `Papers.arxiv_2601_07076.IsConjProxMonotoneSeq`,
  `Papers.arxiv_2601_07076.isConjProxMonotoneSeq_def`,
  `Papers.arxiv_2601_07076.isConjProxMonotoneSeq_iff`,
  `Papers.arxiv_2601_07076.IsConjProxMonotoneSeq.isConjProxSeq`,
  `Papers.arxiv_2601_07076.IsConjProxMonotoneSeq.monotone_fst`,
  `Papers.arxiv_2601_07076.antitone_conjProxMonotoneSeq_apply`,
  `Papers.arxiv_2601_07076.tendsto_conjProxMonotoneSeq_u_sub_zero`,
  `Papers.arxiv_2601_07076.conjProxMonotoneSeq_step_ineq_of_le`,
  `Papers.arxiv_2601_07076.conjProxMonotoneSeq_bounded_of_bddAbove`,
  `Papers.arxiv_2601_07076.conjProxMonotoneSeq_subseq_tendsto_isMinOn`,
  `Papers.arxiv_2601_07076.exists_conjProxMonotoneSeq_subseq_tendsto_isMinOn`,
  `Papers.arxiv_2601_07076.exists_conjProxMonotoneSeq_unbounded_and_ineq_false`: Algorithm 5
  predicate, parameter monotonicity, unconditional descent/regularity, repaired step bound
  (`a_{n+1} ≤ a`), boundedness and convergence under `BddAbove`, and counterexample.
* `Papers.arxiv_2601_07076.exists_nontrivial_conjProxMonotoneSeq_quadConjugate_sq`: non-vacuity
  witness on `ℝ`.

## Source correspondence

Read against `main_v2.tex` (`\label{appendix: conjugate prox}`,
1323–1474): `\label{alg: lsc prox conjugate}` (`IsConjProxSeq`),
`\label{prop: lsc prox conj 1st estimation}` (`conjProxSeq_step_ineq`,
`conjProxSeq_step_self_ineq`, `antitone_conjProxSeq_apply`), `\label{thm: prox conj convergence}`
(`exists_conjProxSeq_unbounded_of_no_lower_bound`, `conjProxSeq_bounded`,
`conjProxSeq_bounded_of_le`, `tendsto_conjProxSeq_u_sub_zero`, `conjProxSeq_isMinOn_of_subseq`,
`conjProxSeq_subseq_tendsto_isMinOn`), `\label{alg: lsc prox conjugate v1}` and line 1435
(`IsConjProxMonotoneSeq`, `IsConjProxMonotoneSeq.monotone_fst`), and unlabelled Theorem A.3
(1438–1449: `exists_conjProxMonotoneSeq_unbounded_and_ineq_false`,
`antitone_conjProxMonotoneSeq_apply`, `tendsto_conjProxMonotoneSeq_u_sub_zero`,
`conjProxMonotoneSeq_step_ineq_of_le`, `conjProxMonotoneSeq_bounded_of_bddAbove`,
`conjProxMonotoneSeq_subseq_tendsto_isMinOn`,
`exists_conjProxMonotoneSeq_subseq_tendsto_isMinOn`).

## Formalization Notes

1. **Theorem A.2** (`\label{thm: prox conj convergence}`, 1377–1411): `γ + 2 * a* ≥ 2 * a_n`
   bounds `(a_n)` only above, allowing `φ_n` to diverge (`a_n = -n / 2`,
   `exists_conjProxSeq_unbounded_of_no_lower_bound`). Line 1390 deduces
   `‖u* - u_{n+1}‖^2 ≤ ‖u* - u_n‖^2` from `γ + 2 * a* ≥ 2 * a_n`, whereas line 1388 needs
   `2 * a* ≤ γ + 2 * a_{n+1}` (`conjProxSeq_bounded_of_le`); under `2 * a_n ≤ γ + 2 * a*`, adding
   a lower bound on `(a_n)` and `∃ c > 0, ∀ n, c ≤ 1 - (a_n - a_{n+1}) / γ` yields boundedness
   (`conjProxSeq_bounded`). Line 1383 prints `(a_n - a_{n+1}) γ` for `(a_n - a_{n+1}) / γ` (1408)
   and states the limit in `X` instead of `WithLp 2 (ℝ × X)`.
2. **Theorem A.3** (1438–1449): Line 1439 cites Algorithm 4 instead of Algorithm 5. Both (1442–1445)
   for `a < a_{n+1}` and boundedness fail (`h = quadConjugate 0`, `φ_n = (n, 0)`, `ψ = 0`,
   `exists_conjProxMonotoneSeq_unbounded_and_ineq_false`), as `‖u_n - u_{n+1}‖^2 ≤ a_{n+1} - a_n`
   gives no upper bound on `(a_n)` and line 1460 needs `a_{n+1} ≤ a`
   (`conjProxMonotoneSeq_step_ineq_of_le`). Line 1466 and `a_n - a_{n+1} → 0` (1472) can fail
   without an upper bound on `(a_n)`, while descent, `u_n - u_{n+1} → 0`, and limit optimality hold
   unconditionally for lsc `h` bounded below; boundedness holds under `BddAbove (range (a_n))`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2601_07076

/-! ### Private arithmetic, `EReal`, and boundedness helpers -/

section Helpers

private lemma inner_sub_eq_half_norm_sq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (u v w : X) :
    ⟪u - w, v - w⟫_ℝ = (‖u - w‖ ^ 2 - ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2) / 2 := by
  have hnorm : ‖u - v‖ ^ 2 = ‖u - w‖ ^ 2 - 2 * ⟪u - w, v - w⟫_ℝ + ‖v - w‖ ^ 2 := by
    rw [show u - v = (u - w) - (v - w) by abel, norm_sub_sq_real]
  linarith

private lemma coe_le_sub_of_add_coe_le {a b : EReal} {r s : ℝ}
    (ha : a = (s : EReal)) (h : a + (r : EReal) ≤ b) : (r : EReal) ≤ b - a := by
  rw [ha] at h ⊢; induction b with
  | bot => rw [← EReal.coe_add, le_bot_iff] at h; exact absurd h (EReal.coe_ne_bot _)
  | coe t => rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
             rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  | top => simp

private lemma le_of_zero_le_sub_coe {a b : EReal} {s : ℝ}
    (hb : b = (s : EReal)) (h : (0 : EReal) ≤ a - b) : b ≤ a := by
  rw [hb] at h ⊢; induction a with
  | bot => simp at h
  | coe t => rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
             exact EReal.coe_le_coe_iff.2 (by linarith)
  | top => exact le_top

private lemma toReal_sub_toReal_ge_of_coe_le_sub {a b : EReal} {r : ℝ} (ha_top : a ≠ ⊤)
    (ha_bot : a ≠ ⊥) (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥) (h : (r : EReal) ≤ a - b) :
    r ≤ a.toReal - b.toReal := by
  rwa [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at h

private lemma exists_between_coe_lt {r : ℝ} {x : EReal} (hx : (r : EReal) < x) :
    ∃ r' : ℝ, r < r' ∧ (r' : EReal) < x := by
  induction x with
  | bot => exact absurd hx (not_lt_of_ge bot_le)
  | coe s => rw [EReal.coe_lt_coe_iff] at hx
             exact ⟨(r + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  | top => exact ⟨r + 1, by linarith, EReal.coe_lt_top _⟩

private lemma isBounded_range_of_bounds {X : Type*} [NormedAddCommGroup X]
    (φ : ℕ → WithLp 2 (ℝ × X)) (uStar : X) {lo hi cu : ℝ}
    (ha_lo : ∀ n : ℕ, lo ≤ (WithLp.ofLp (φ n)).1) (ha_hi : ∀ n : ℕ, (WithLp.ofLp (φ n)).1 ≤ hi)
    (hu_sq : ∀ n : ℕ, ‖uStar - (WithLp.ofLp (φ n)).2‖ ^ 2 ≤ cu) :
    Bornology.IsBounded (Set.range φ) := by
  refine isBounded_iff_forall_norm_le.2 ⟨max |lo| |hi| + (‖uStar‖ + Real.sqrt cu), ?_⟩
  rintro _ ⟨n, rfl⟩
  have ha_abs : |(WithLp.ofLp (φ n)).1| ≤ max |lo| |hi| := abs_le.2
    ⟨by linarith [ha_lo n, neg_le_abs lo, le_max_left |lo| |hi|],
      by linarith [ha_hi n, le_abs_self hi, le_max_right |lo| |hi|]⟩
  have hu_norm : ‖(WithLp.ofLp (φ n)).2‖ ≤ ‖uStar‖ + Real.sqrt cu := by
    have htri := norm_sub_le uStar (uStar - (WithLp.ofLp (φ n)).2)
    rw [sub_sub_cancel] at htri; linarith [Real.le_sqrt_of_sq_le (hu_sq n)]
  have hca_nn : 0 ≤ max |lo| |hi| := (abs_nonneg _).trans ha_abs
  have hcu_nn : 0 ≤ ‖uStar‖ + Real.sqrt cu := (norm_nonneg _).trans hu_norm
  have hsq : ‖φ n‖ ^ 2 ≤ (max |lo| |hi| + (‖uStar‖ + Real.sqrt cu)) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (ha_abs : |(φ n).fst| ≤ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hu_norm : ‖(φ n).snd‖ ≤ _) 2)).trans
      (by nlinarith [mul_nonneg hca_nn hcu_nn])
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg hca_nn hcu_nn)).2

private lemma exists_subseq_tendsto_of_isBounded {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {φ : ℕ → WithLp 2 (ℝ × X)}
    (hbd : Bornology.IsBounded (Set.range φ)) :
    ∃ (φ_bar : WithLp 2 (ℝ × X)) (ns : ℕ → ℕ),
      StrictMono ns ∧ Tendsto (φ ∘ ns) atTop (𝓝 φ_bar) := by
  have hfd : FiniteDimensional ℝ (WithLp 2 (ℝ × X)) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × X)).symm.finiteDimensional
  have hps : ProperSpace (WithLp 2 (ℝ × X)) := FiniteDimensional.proper ℝ _
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbd
  obtain ⟨φ_bar, _, ns, hns, htend⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (ℝ × X)) C).tendsto_subseq
      fun n ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hC (φ n) (mem_range_self n)
  exact ⟨φ_bar, ns, hns, htend⟩

private lemma not_isBounded_range_toLp_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ Bornology.IsBounded (Set.range fun n : ℕ ↦ WithLp.toLp 2 ((n : ℝ) * c, (0 : ℝ))) := by
  intro hbd; obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbd
  let N : ℕ := Nat.floor (max C 0 / |c|) + 1
  have hlt : max C 0 / |c| < (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max C 0 / |c|)
  have hNC : C < (N : ℝ) * |c| :=
    (le_max_left C 0).trans_lt ((div_lt_iff₀ (abs_pos.2 hc)).1 hlt)
  have hnormN : ‖WithLp.toLp 2 ((N : ℝ) * c, (0 : ℝ))‖ = (N : ℝ) * |c| := by
    have hsq : ‖WithLp.toLp 2 ((N : ℝ) * c, (0 : ℝ))‖ ^ 2 = ((N : ℝ) * |c|) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
      change ((N : ℝ) * c) ^ 2 + 0 ^ 2 = _; ring_nf; rw [sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((N : ℝ) * c, (0 : ℝ))),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (abs_nonneg c)]
  linarith [hC (WithLp.toLp 2 ((N : ℝ) * c, (0 : ℝ))) (mem_range_self N)]

end Helpers

/-! ### Algorithm 4: Proximal sequences on `WithLp 2 (ℝ × X)` -/

section Algorithm4

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A sequence `φ : ℕ → WithLp 2 (ℝ × X)` generated by Algorithm 4 with stepsize `γ` for `h`
satisfies `γ⁻¹ • (u_n - u_{n+1}) ∈ primalSubdifferential h (φ (n + 1))` for all `n : ℕ`. -/
def IsConjProxSeq (h : WithLp 2 (ℝ × X) → EReal) (γ : ℝ) (φ : ℕ → WithLp 2 (ℝ × X)) : Prop :=
  ∀ n : ℕ, (γ⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2)) ∈
    primalSubdifferential h (φ (n + 1))

/-- Defining condition of `Papers.arxiv_2601_07076.IsConjProxSeq`. -/
theorem isConjProxSeq_def (h : WithLp 2 (ℝ × X) → EReal) (γ : ℝ) (φ : ℕ → WithLp 2 (ℝ × X)) :
    IsConjProxSeq h γ φ ↔ ∀ n : ℕ,
      (γ⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2)) ∈
        primalSubdifferential h (φ (n + 1)) := Iff.rfl

/-- `simp`-normal characterization of `Papers.arxiv_2601_07076.IsConjProxSeq`. -/
@[simp, grind =]
theorem isConjProxSeq_iff {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} {φ : ℕ → WithLp 2 (ℝ × X)} :
    IsConjProxSeq h γ φ ↔ ∀ n : ℕ,
      (γ⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2)) ∈
        primalSubdifferential h (φ (n + 1)) := Iff.rfl

/-- Along an `IsConjProxSeq`, `h (φ (n + 1))` never takes `⊥`. -/
theorem IsConjProxSeq.apply_succ_ne_bot {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) (n : ℕ) : h (φ (n + 1)) ≠ ⊥ := (hφ n).1

/-- Along an `IsConjProxSeq`, `h (φ (n + 1))` never takes `⊤`. -/
theorem IsConjProxSeq.apply_succ_ne_top {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) (n : ℕ) : h (φ (n + 1)) ≠ ⊤ := (hφ n).2.1

/-- Whenever `IsConjProxSeq h γ φ` holds, `h` never takes the value `⊥`. -/
theorem IsConjProxSeq.apply_ne_bot {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) (ψ : WithLp 2 (ℝ × X)) : h ψ ≠ ⊥ := by
  intro hbot; have hle := (hφ 0).2.2 ψ; rw [hbot, le_bot_iff, EReal.add_eq_bot_iff] at hle
  exact hle.elim (hφ.apply_succ_ne_bot 0) (EReal.coe_ne_bot _)

/-- Every function admitting an `IsConjProxSeq` is automatically proper. -/
theorem IsConjProxSeq.isProper {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) : TauCeti.IsProper h :=
  TauCeti.isProper_iff.2 ⟨hφ.apply_ne_bot, ⟨φ 1, hφ.apply_succ_ne_top 0⟩⟩

end Algorithm4

/-! ### Proposition A.1: Stepwise estimation and descent -/

section PropositionA1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **One-step proximal inequality** for Algorithm 4: for any `ψ : WithLp 2 (ℝ × X)` and `n : ℕ`,
`h ψ - h (φ (n + 1))` bounds from above the inner-product descent and residual curvature terms. -/
theorem conjProxSeq_step_ineq {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) (n : ℕ) (ψ : WithLp 2 (ℝ × X)) :
    (((2 * γ)⁻¹ * (‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 -
          ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ n)).2‖ ^ 2) +
        (1 - 2 * ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) *
          (‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 / (2 * γ)) : ℝ) : EReal) ≤
      h ψ - h (φ (n + 1)) := by
  set u₀ := (WithLp.ofLp (φ n)).2; set u₁ := (WithLp.ofLp (φ (n + 1))).2
  set a₁ := (WithLp.ofLp (φ (n + 1))).1; set a := (WithLp.ofLp ψ).1; set u := (WithLp.ofLp ψ).2
  set x := γ⁻¹ • (u₀ - u₁)
  have hsub := (mem_primalSubdifferential_iff.1 (hφ n)).2.2 ψ
  have hid : quadEval ψ x - quadEval (φ (n + 1)) x =
      (2 * γ)⁻¹ * (‖u - u₁‖ ^ 2 - ‖u - u₀‖ ^ 2) +
        (1 - 2 * (a - a₁) / γ) * (‖u₀ - u₁‖ ^ 2 / (2 * γ)) := by
    have hnorm_x : ‖x‖ ^ 2 = γ⁻¹ ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
      simp only [x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hinner : ⟪u - u₁, x⟫_ℝ = γ⁻¹ * ((‖u - u₁‖ ^ 2 - ‖u - u₀‖ ^ 2 + ‖u₀ - u₁‖ ^ 2) / 2) := by
      simp only [x, real_inner_smul_right]; rw [inner_sub_eq_half_norm_sq u u₀ u₁]
    simp only [quadEval_apply]; change -a * ‖x‖ ^ 2 + ⟪u, x⟫_ℝ - (-a₁ * ‖x‖ ^ 2 + ⟪u₁, x⟫_ℝ) = _
    rw [show -a * ‖x‖ ^ 2 + ⟪u, x⟫_ℝ - (-a₁ * ‖x‖ ^ 2 + ⟪u₁, x⟫_ℝ) =
      -(a - a₁) * ‖x‖ ^ 2 + ⟪u - u₁, x⟫_ℝ by rw [inner_sub_left]; ring, hnorm_x, hinner]
    field_simp [hγ.ne']; ring
  change h (φ (n + 1)) + ((quadEval ψ x - quadEval (φ (n + 1)) x : ℝ) : EReal) ≤ h ψ at hsub
  rw [hid] at hsub; exact coe_le_sub_of_add_coe_le
    (EReal.coe_toReal (hφ.apply_succ_ne_top n) (hφ.apply_succ_ne_bot n)).symm hsub

/-- Specializing `conjProxSeq_step_ineq` to `ψ = φ n` gives the step-descent inequality. -/
theorem conjProxSeq_step_self_ineq {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) (n : ℕ) :
    (((1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) *
        (‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 / γ) : ℝ) : EReal) ≤
      h (φ n) - h (φ (n + 1)) := by
  have hstep := conjProxSeq_step_ineq hγ hφ n (φ n)
  rw [show (2 * γ)⁻¹ * (‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 -
        ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ n)).2‖ ^ 2) +
      (1 - 2 * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) *
        (‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 / (2 * γ)) =
      (1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) *
        (‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 / γ) by
    rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]; field_simp [hγ.ne']; ring] at hstep
  exact hstep

/-- **Proposition A.1 (monotonicity)**: if `a_n - a_{n+1} ≤ γ` for all `n : ℕ`, then `n ↦ h (φ n)`
is antitone (non-increasing). -/
theorem antitone_conjProxSeq_apply {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ)
    (ha : ∀ n : ℕ, (WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1 ≤ γ) :
    Antitone (fun n : ℕ ↦ h (φ n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hc : 0 ≤ 1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ := by
    rw [sub_nonneg, div_le_one hγ]; exact ha n
  have hle := (EReal.coe_le_coe_iff.2 (mul_nonneg hc (div_nonneg (sq_nonneg _) hγ.le))).trans
    (conjProxSeq_step_self_ineq hγ hφ n)
  rw [EReal.coe_zero] at hle; exact le_of_zero_le_sub_coe
    (EReal.coe_toReal (hφ.apply_succ_ne_top n) (hφ.apply_succ_ne_bot n)).symm hle

end PropositionA1

/-! ### Theorem A.2: Boundedness, subsequence convergence, and sharpness counterexample -/

section TheoremA2

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma sum_conjProxSeq_norm_sq_sub_le {h : WithLp 2 (ℝ × X) → EReal} {B : ℝ}
    (hB : ∀ ψ, (B : EReal) ≤ h ψ) {γ : ℝ} (hγ : 0 < γ) {φ : ℕ → WithLp 2 (ℝ × X)}
    (hφ : IsConjProxSeq h γ φ) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ n : ℕ, c ≤ 1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 ≤
      (γ / c) * ((h (φ 1)).toReal - B) := by
  let y : ℕ → ℝ := fun k ↦ (h (φ (k + 1))).toReal
  have hstep_sum : ∀ k : ℕ, (c / γ) * ‖(WithLp.ofLp (φ (k + 1))).2 -
      (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 ≤ y k - y (k + 1) := fun k ↦ by
    have hineq := toReal_sub_toReal_ge_of_coe_le_sub (hφ.apply_succ_ne_top k)
      (hφ.apply_succ_ne_bot k) (hφ.apply_succ_ne_top (k + 1)) (hφ.apply_succ_ne_bot (k + 1))
      (conjProxSeq_step_self_ineq hγ hφ (k + 1))
    have hmul : (c / γ) * ‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 ≤
        (1 - ((WithLp.ofLp (φ (k + 1))).1 - (WithLp.ofLp (φ (k + 2))).1) / γ) *
          (‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 / γ) := by
      rw [show (c / γ) * ‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 =
        c * (‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 / γ) by ring]
      exact mul_le_mul_of_nonneg_right (hc (k + 1)) (div_nonneg (sq_nonneg _) hγ.le)
    exact hmul.trans hineq
  have hyN : B ≤ y N := by
    have hBN := hB (φ (N + 1))
    rwa [← EReal.coe_toReal (hφ.apply_succ_ne_top N) (hφ.apply_succ_ne_bot N),
      EReal.coe_le_coe_iff] at hBN
  have hscaled : ∑ k ∈ Finset.range N, (c / γ) * ‖(WithLp.ofLp (φ (k + 1))).2 -
      (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 ≤ y 0 - B := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep_sum k
    rw [Finset.sum_range_sub' y N] at h1; linarith
  have hmul := mul_le_mul_of_nonneg_left hscaled (div_nonneg hγ.le hc_pos.le)
  rw [Finset.mul_sum] at hmul
  exact hmul.trans_eq' (Finset.sum_congr rfl fun k _ ↦ by field_simp [hc_pos.ne', hγ.ne'])

private lemma isMinOn_apply_sub_le {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) {φ_star : WithLp 2 (ℝ × X)}
    (hmin : IsMinOn h Set.univ φ_star) :
    h φ_star ≠ ⊤ ∧ h φ_star ≠ ⊥ ∧
      ∀ n : ℕ, (h φ_star).toReal - (h (φ (n + 1))).toReal ≤ 0 := by
  have htop : h φ_star ≠ ⊤ :=
    ne_top_of_le_ne_top (hφ.apply_succ_ne_top 0) (isMinOn_univ_iff.1 hmin (φ 1))
  have hbot : h φ_star ≠ ⊥ := hφ.apply_ne_bot φ_star
  refine ⟨htop, hbot, fun n ↦ ?_⟩
  have hle := isMinOn_univ_iff.1 hmin (φ (n + 1))
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal (hφ.apply_succ_ne_top n)
    (hφ.apply_succ_ne_bot n), EReal.coe_le_coe_iff] at hle; linarith

private lemma norm_sub_succ_sq_le_of_curv {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ) {φ_star : WithLp 2 (ℝ × X)}
    (hmin_top : h φ_star ≠ ⊤) (hmin_bot : h φ_star ≠ ⊥)
    {n : ℕ} (hdiff_le : (h φ_star).toReal - (h (φ (n + 1))).toReal ≤ 0)
    (hcurv : 2 * (WithLp.ofLp φ_star).1 ≤ γ + 2 * (WithLp.ofLp (φ (n + 1))).1) :
    ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
      ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ n)).2‖ ^ 2 := by
  have hineq := toReal_sub_toReal_ge_of_coe_le_sub hmin_top hmin_bot
    (hφ.apply_succ_ne_top n) (hφ.apply_succ_ne_bot n) (conjProxSeq_step_ineq hγ hφ n φ_star)
  set a₁ := (WithLp.ofLp (φ (n + 1))).1; set aStar := (WithLp.ofLp φ_star).1
  have hc_nn : 0 ≤ 1 - 2 * (aStar - a₁) / γ := by
    rw [show 1 - 2 * (aStar - a₁) / γ = (γ + 2 * a₁ - 2 * aStar) / γ by field_simp [hγ.ne']; ring]
    exact div_nonneg (by linarith) hγ.le
  have hrem_nn := mul_nonneg hc_nn (div_nonneg
    (sq_nonneg ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖) (by positivity : 0 ≤ 2 * γ))
  linarith [nonpos_of_mul_nonpos_right
    (by linarith : (2 * γ)⁻¹ * (‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 -
      ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ n)).2‖ ^ 2) ≤ 0) (by positivity : 0 < (2 * γ)⁻¹)]

/-- **Boundedness under corrected curvature sign (Theorem A.2)**: if `φ_star` minimizes `h`,
`2 * a* ≤ γ + 2 * a_n` for all `n`, and `(a_n)` is bounded above, then `(φ_n)` is bounded. -/
theorem conjProxSeq_bounded_of_le {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ)
    {φ_star : WithLp 2 (ℝ × X)} (hmin : IsMinOn h Set.univ φ_star)
    (hle_curv : ∀ n : ℕ, 2 * (WithLp.ofLp φ_star).1 ≤ γ + 2 * (WithLp.ofLp (φ n)).1)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ (WithLp.ofLp (φ n)).1)) :
    Bornology.IsBounded (Set.range φ) := by
  obtain ⟨hmin_top, hmin_bot, hdiff_le⟩ := isMinOn_apply_sub_le hφ hmin
  have hu_sq : ∀ n : ℕ, ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ n)).2‖ ^ 2 ≤
      ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (norm_sub_succ_sq_le_of_curv hγ hφ hmin_top hmin_bot
        (hdiff_le k) (hle_curv (k + 1))).trans ih
  obtain ⟨M, hM⟩ := hbdd
  exact isBounded_range_of_bounds φ (WithLp.ofLp φ_star).2 (lo := (WithLp.ofLp φ_star).1 - γ / 2)
    (hi := M) (fun n ↦ by linarith [hle_curv n]) (fun n ↦ hM (mem_range_self n)) hu_sq

/-- **Repaired boundedness (Theorem A.2)**: if `φ_star` minimizes `h`, `2 * a_n ≤ γ + 2 * a*`,
`(a_n)` is bounded below by `m : ℝ`, and `1 - (a_n - a_{n+1}) / γ` stays uniformly bounded above
`0`, then `(φ_n)` is bounded. -/
theorem conjProxSeq_bounded {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ)
    {φ_star : WithLp 2 (ℝ × X)} (hmin : IsMinOn h Set.univ φ_star)
    (hupper : ∀ n : ℕ, 2 * (WithLp.ofLp (φ n)).1 ≤ γ + 2 * (WithLp.ofLp φ_star).1)
    (hlower : ∃ m : ℝ, ∀ n : ℕ, m ≤ (WithLp.ofLp (φ n)).1)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ 1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) :
    Bornology.IsBounded (Set.range φ) := by
  obtain ⟨m, hm⟩ := hlower; obtain ⟨c, hc_pos, hc⟩ := hc
  obtain ⟨hmin_top, hmin_bot, hdiff_le⟩ := isMinOn_apply_sub_le hφ hmin
  have hB : ∀ ψ, ((h φ_star).toReal : EReal) ≤ h ψ := fun ψ ↦ by
    rw [EReal.coe_toReal hmin_top hmin_bot]; exact isMinOn_univ_iff.1 hmin ψ
  let K : ℝ := max 0 (2 * ((WithLp.ofLp φ_star).1 - m) / γ - 1)
  have hK_nn : 0 ≤ K := le_max_left 0 _
  have hstep_sq : ∀ k : ℕ,
      ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 -
        ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2 ≤
      K * ‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 := fun k ↦ by
    have hineq := toReal_sub_toReal_ge_of_coe_le_sub hmin_top hmin_bot
      (hφ.apply_succ_ne_top (k + 1)) (hφ.apply_succ_ne_bot (k + 1))
      (conjProxSeq_step_ineq hγ hφ (k + 1) φ_star)
    have hneg_le : -(1 - 2 * ((WithLp.ofLp φ_star).1 - (WithLp.ofLp (φ (k + 2))).1) / γ) ≤ K :=
      le_trans (by linarith [div_le_div_of_nonneg_right (by linarith [hm (k + 2)] :
        2 * ((WithLp.ofLp φ_star).1 - (WithLp.ofLp (φ (k + 2))).1) ≤
          2 * ((WithLp.ofLp φ_star).1 - m)) hγ.le]) (le_max_right 0 _)
    have hrem := mul_le_mul_of_nonneg_right hneg_le (div_nonneg
      (sq_nonneg ‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖)
      (by positivity : 0 ≤ 2 * γ))
    have h2γ := mul_le_mul_of_nonneg_left (by linarith [hdiff_le (k + 1)] :
      (2 * γ)⁻¹ * (‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 -
        ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2) ≤
      K * (‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 / (2 * γ)))
      (by positivity : 0 ≤ 2 * γ)
    have hne : γ ≠ 0 := hγ.ne'
    calc ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 -
          ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2
        = 2 * γ * ((2 * γ)⁻¹ * (‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 -
            ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2)) := by field_simp [hne]
      _ ≤ 2 * γ * (K * (‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 /
            (2 * γ))) := h2γ
      _ = K * ‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖ ^ 2 := by field_simp [hne]
  have hu_sq : ∀ n : ℕ, ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ n)).2‖ ^ 2 ≤
      max (‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2) (‖(WithLp.ofLp φ_star).2 -
        (WithLp.ofLp (φ 1)).2‖ ^ 2 + K * ((γ / c) * ((h (φ 1)).toReal - (h φ_star).toReal))) := by
    intro n; rcases n with _ | m'
    · exact le_max_left _ _
    · have hsum_u := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m') ↦ hstep_sq k
      rw [Finset.sum_range_sub (fun k ↦ ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2)
        m', ← Finset.mul_sum] at hsum_u
      have hsum_step := mul_le_mul_of_nonneg_left
        (sum_conjProxSeq_norm_sq_sub_le hB hγ hφ hc_pos hc m') hK_nn
      exact (by linarith : ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (m' + 1))).2‖ ^ 2 ≤ _).trans
        (le_max_right _ _)
  exact isBounded_range_of_bounds φ (WithLp.ofLp φ_star).2 (lo := m)
    (hi := (γ + 2 * (WithLp.ofLp φ_star).1) / 2) hm (fun n ↦ by linarith [hupper n]) hu_sq

/-- **Asymptotic step regularity**: if `h` is bounded below and `1 - (a_n - a_{n+1}) / γ` stays
uniformly bounded above `0`, then `u_n - u_{n+1} → 0`. -/
theorem tendsto_conjProxSeq_u_sub_zero {h : WithLp 2 (ℝ × X) → EReal}
    (hbdd : ∃ B : ℝ, ∀ ψ, (B : EReal) ≤ h ψ) {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ 1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) :
    Tendsto (fun n : ℕ ↦ (WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hbdd; obtain ⟨c, hc_pos, hc⟩ := hc
  have hsumm := summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sum_conjProxSeq_norm_sq_sub_le hB hγ hφ hc_pos hc)
  have hsqrt : Tendsto (fun k : ℕ ↦
      ‖(WithLp.ofLp (φ (k + 1))).2 - (WithLp.ofLp (φ (k + 2))).2‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsumm.tendsto_atTop_zero
  exact tendsto_zero_iff_norm_tendsto_zero.2 ((tendsto_add_atTop_iff_nat 1).1 hsqrt)

/-- **Minimality of subsequence limits**: whenever `h` is lower semicontinuous, `φ` is an
`IsConjProxSeq` with `u_n - u_{n+1} → 0`, and a subsequence `φ ∘ ns` converges to `φ_bar`, the
limit `φ_bar` is a global minimizer of `h`. -/
theorem conjProxSeq_isMinOn_of_subseq {h : WithLp 2 (ℝ × X) → EReal}
    (hlsc : LowerSemicontinuous h) {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ)
    (hu : Tendsto (fun n : ℕ ↦ (WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2)
      atTop (𝓝 0))
    {ns : ℕ → ℕ} (hns : StrictMono ns) {φ_bar : WithLp 2 (ℝ × X)}
    (htend : Tendsto (φ ∘ ns) atTop (𝓝 φ_bar)) :
    IsMinOn h Set.univ φ_bar := by
  rw [isMinOn_univ_iff]; intro ψ
  rcases eq_or_ne (h ψ) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hbot : h ψ ≠ ⊥ := hφ.apply_ne_bot ψ
  let m : ℕ → ℕ := fun k ↦ ns (k + 1) - 1
  have hm_succ : ∀ k : ℕ, m k + 1 = ns (k + 1) := fun k ↦
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k) (hns.id_le (k + 1))))
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_sub_one_of_lt (hns.id_le (k + 1))) tendsto_id
  have hφ_succ : Tendsto (fun k ↦ φ (m k + 1)) atTop (𝓝 φ_bar) := by
    have heq : (fun k ↦ φ (m k + 1)) = fun k ↦ (φ ∘ ns) (k + 1) := funext fun k ↦ by
      simp only [Function.comp_apply, hm_succ k]
    rw [heq]; exact htend.comp (tendsto_add_atTop_nat 1)
  have ha_lim : Tendsto (fun k ↦ (WithLp.ofLp (φ (m k + 1))).1) atTop (𝓝 (WithLp.ofLp φ_bar).1) :=
    ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).continuous).tendsto
      φ_bar).comp hφ_succ
  have hu₁_lim : Tendsto (fun k ↦ (WithLp.ofLp (φ (m k + 1))).2) atTop (𝓝 (WithLp.ofLp φ_bar).2) :=
    ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).continuous).tendsto
      φ_bar).comp hφ_succ
  have hu_diff_lim : Tendsto (fun k ↦ (WithLp.ofLp (φ (m k))).2 - (WithLp.ofLp (φ (m k + 1))).2)
      atTop (𝓝 0) := hu.comp hm_top
  have hu₀_lim : Tendsto (fun k ↦ (WithLp.ofLp (φ (m k))).2) atTop (𝓝 (WithLp.ofLp φ_bar).2) := by
    simpa only [sub_add_cancel, zero_add] using hu_diff_lim.add hu₁_lim
  set a := (WithLp.ofLp ψ).1; set u := (WithLp.ofLp ψ).2
  let rhs : ℕ → ℝ := fun k ↦
    (2 * γ)⁻¹ * (‖u - (WithLp.ofLp (φ (m k + 1))).2‖ ^ 2 - ‖u - (WithLp.ofLp (φ (m k))).2‖ ^ 2) +
      (1 - 2 * (a - (WithLp.ofLp (φ (m k + 1))).1) / γ) *
        (‖(WithLp.ofLp (φ (m k))).2 - (WithLp.ofLp (φ (m k + 1))).2‖ ^ 2 / (2 * γ))
  have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
    have hnorm₁ := ((tendsto_const_nhds (x := u)).sub hu₁_lim).norm.pow 2
    have hnorm₀ := ((tendsto_const_nhds (x := u)).sub hu₀_lim).norm.pow 2
    have ht1 : Tendsto (fun k ↦ (2 * γ)⁻¹ * (‖u - (WithLp.ofLp (φ (m k + 1))).2‖ ^ 2 -
        ‖u - (WithLp.ofLp (φ (m k))).2‖ ^ 2)) atTop (𝓝 0) := by
      simpa [sub_self, mul_zero] using (tendsto_const_nhds (x := (2 * γ)⁻¹)).mul (hnorm₁.sub hnorm₀)
    have ht2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := a)).sub ha_lim)).div_const γ)).mul
      (by simpa using (hu_diff_lim.norm.pow 2).div_const (2 * γ) :
        Tendsto (fun k ↦ ‖(WithLp.ofLp (φ (m k))).2 - (WithLp.ofLp (φ (m k + 1))).2‖ ^ 2 / (2 * γ))
          atTop (𝓝 0))
    rw [mul_zero] at ht2; simpa only [add_zero] using ht1.add ht2
  refine le_of_forall_lt fun y hy ↦ ?_
  induction y using EReal.rec with
  | bot => exact bot_lt_iff_ne_bot.2 hbot
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    obtain ⟨r', hr', hr'_lt⟩ := exists_between_coe_lt hy
    obtain ⟨k, hk_lsc, hk_rhs⟩ := ((hφ_succ.eventually (hlsc φ_bar (r' : EReal) hr'_lt)).and
      (hrhs_lim.eventually (Ioi_mem_nhds (sub_neg.2 hr')))).exists
    have hk_add : h (φ (m k + 1)) + (rhs k : EReal) ≤ h ψ := by
      rw [← EReal.coe_toReal (hφ.apply_succ_ne_top (m k)) (hφ.apply_succ_ne_bot (m k)),
        ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [toReal_sub_toReal_ge_of_coe_le_sub htop hbot (hφ.apply_succ_ne_top (m k))
        (hφ.apply_succ_ne_bot (m k)) (conjProxSeq_step_ineq hγ hφ (m k) ψ)]
    exact (by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith :
      (r : EReal) < (r' : EReal) + (rhs k : EReal)).trans_le
      ((add_le_add hk_lsc.le le_rfl).trans hk_add)

/-- **Repaired Theorem A.2**: in finite dimension, if `h` is lsc and bounded below, `φ_star`
minimizes `h`, `2 * a_n ≤ γ + 2 * a*`, `(a_n)` is bounded below, and `1 - (a_n - a_{n+1}) / γ`
is uniformly bounded above `0`, then `(φ_n)` admits a subsequence converging to a minimizer of
`h`. -/
theorem conjProxSeq_subseq_tendsto_isMinOn [FiniteDimensional ℝ X]
    {h : WithLp 2 (ℝ × X) → EReal} (hlsc : LowerSemicontinuous h)
    (hbdd : ∃ B : ℝ, ∀ ψ, (B : EReal) ≤ h ψ) {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxSeq h γ φ)
    {φ_star : WithLp 2 (ℝ × X)} (hmin : IsMinOn h Set.univ φ_star)
    (hupper : ∀ n : ℕ, 2 * (WithLp.ofLp (φ n)).1 ≤ γ + 2 * (WithLp.ofLp φ_star).1)
    (hlower : ∃ m : ℝ, ∀ n : ℕ, m ≤ (WithLp.ofLp (φ n)).1)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ 1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) :
    ∃ (φ_bar : WithLp 2 (ℝ × X)) (ns : ℕ → ℕ),
      StrictMono ns ∧ Tendsto (φ ∘ ns) atTop (𝓝 φ_bar) ∧ IsMinOn h Set.univ φ_bar := by
  obtain ⟨φ_bar, ns, hns, htend⟩ :=
    exists_subseq_tendsto_of_isBounded (conjProxSeq_bounded hγ hφ hmin hupper hlower hc)
  exact ⟨φ_bar, ns, hns, htend, conjProxSeq_isMinOn_of_subseq hlsc hγ hφ
    (tendsto_conjProxSeq_u_sub_zero hbdd hγ hφ hc) hns htend⟩

/-- **Counterexample to un-repaired Theorem A.2**: on `X = ℝ` with
`h = quadConjugate (TauCeti.erealIndicator {0}) ≡ 0`, `γ = 1`, `φ* = 0`, `a_n = -n / 2`, and
`u_n = 0`, every hypothesis of the un-repaired theorem (including both
`1 - (a_n - a_{n+1}) / γ ≥ 1/2` and `1 - (a_n - a_{n+1}) * γ ≥ 1/2`) holds, yet `(φ_n)` is
unbounded. -/
theorem exists_conjProxSeq_unbounded_of_no_lower_bound :
    ∃ (h : WithLp 2 (ℝ × ℝ) → EReal) (γ : ℝ) (φ : ℕ → WithLp 2 (ℝ × ℝ))
      (φ_star : WithLp 2 (ℝ × ℝ)),
      (∃ g : ℝ → EReal, TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
        Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} ∧ h = quadConjugate g) ∧
      TauCeti.IsProper h ∧ LowerSemicontinuous h ∧ (∃ B : ℝ, ∀ ψ, (B : EReal) ≤ h ψ) ∧
      0 < γ ∧ IsConjProxSeq h γ φ ∧ IsMinOn h Set.univ φ_star ∧
      (∀ n : ℕ, 2 * (WithLp.ofLp (φ n)).1 ≤ γ + 2 * (WithLp.ofLp φ_star).1) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        c ≤ 1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / γ) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        c ≤ 1 - ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) * γ) ∧
      ¬ Bornology.IsBounded (Set.range φ) := by
  let g : ℝ → EReal := TauCeti.erealIndicator ({0} : Set ℝ)
  let h : WithLp 2 (ℝ × ℝ) → EReal := quadConjugate g
  let φ : ℕ → WithLp 2 (ℝ × ℝ) := fun n ↦ WithLp.toLp 2 ((-(n : ℝ) / 2 : ℝ), (0 : ℝ))
  have hh_zero : h = (0 : WithLp 2 (ℝ × ℝ) → EReal) := by
    ext ψ; refine le_antisymm (quadConjugate_le fun x ↦ ?_) ?_
    · by_cases hx : x = 0
      · subst hx; dsimp only [g]
        rw [quadEval_apply_zero, TauCeti.erealIndicator_of_mem (mem_singleton 0), sub_zero]; rfl
      · dsimp only [g]
        rw [TauCeti.erealIndicator_of_notMem (by simpa using hx), EReal.sub_top]; exact bot_le
    · have hle := sub_le_quadConjugate g (0 : ℝ) ψ; dsimp only [g] at hle
      rwa [quadEval_apply_zero, TauCeti.erealIndicator_of_mem (mem_singleton 0), sub_zero] at hle
  refine ⟨h, 1, φ, 0, ⟨g, TauCeti.isProper_erealIndicator_iff.2 (singleton_nonempty 0),
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton,
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0), rfl⟩,
    by rw [hh_zero]; exact TauCeti.isProper_coe (fun _ : WithLp 2 (ℝ × ℝ) ↦ (0 : ℝ)),
    lowerSemicontinuous_quadConjugate g, ⟨0, fun ψ ↦ by simp [hh_zero]⟩, one_pos, fun n ↦ ?_,
    fun ψ _ ↦ by simp [hh_zero], fun n ↦ by
      simp only [φ, WithLp.ofLp_zero, Prod.fst_zero]; linarith [Nat.cast_nonneg (α := ℝ) n],
    ⟨1 / 2, by norm_num, fun n ↦ by simp only [φ, Nat.cast_add, Nat.cast_one]; linarith⟩,
    ⟨1 / 2, by norm_num, fun n ↦ by simp only [φ, Nat.cast_add, Nat.cast_one]; linarith⟩,
    by simpa [φ, div_eq_mul_inv] using not_isBounded_range_toLp_zero (c := -1 / 2) (by norm_num)⟩
  rw [hh_zero, mem_primalSubdifferential_iff]; refine ⟨by simp, by simp, fun ψ ↦ ?_⟩; simp [φ]

end TheoremA2

/-! ### Algorithm 5: Monotone-parameter proximal sequences -/

section Algorithm5

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A sequence `φ : ℕ → WithLp 2 (ℝ × X)` generated by Algorithm 5 with stepsize `γ` for `h`
satisfies `IsConjProxSeq h γ φ` and `‖u_n - u_{n+1}‖ ^ 2 ≤ a_{n+1} - a_n` for all `n : ℕ`. -/
def IsConjProxMonotoneSeq (h : WithLp 2 (ℝ × X) → EReal) (γ : ℝ)
    (φ : ℕ → WithLp 2 (ℝ × X)) : Prop :=
  IsConjProxSeq h γ φ ∧
    ∀ n : ℕ, ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
      (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1

/-- Defining condition of `Papers.arxiv_2601_07076.IsConjProxMonotoneSeq`. -/
theorem isConjProxMonotoneSeq_def (h : WithLp 2 (ℝ × X) → EReal) (γ : ℝ)
    (φ : ℕ → WithLp 2 (ℝ × X)) :
    IsConjProxMonotoneSeq h γ φ ↔ IsConjProxSeq h γ φ ∧
      ∀ n : ℕ, ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
        (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1 := Iff.rfl

/-- `simp`-normal characterization of `Papers.arxiv_2601_07076.IsConjProxMonotoneSeq`. -/
@[simp, grind =]
theorem isConjProxMonotoneSeq_iff {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} :
    IsConjProxMonotoneSeq h γ φ ↔ IsConjProxSeq h γ φ ∧
      ∀ n : ℕ, ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
        (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1 := Iff.rfl

/-- Every `IsConjProxMonotoneSeq` is an `IsConjProxSeq`. -/
theorem IsConjProxMonotoneSeq.isConjProxSeq {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ) : IsConjProxSeq h γ φ := hφ.1

/-- Along an `IsConjProxMonotoneSeq`, `n ↦ (WithLp.ofLp (φ n)).1` is monotone non-decreasing. -/
theorem IsConjProxMonotoneSeq.monotone_fst {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ) :
    Monotone (fun n : ℕ ↦ (WithLp.ofLp (φ n)).1) :=
  monotone_nat_of_le_succ fun n ↦ by
    linarith [sq_nonneg ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖, hφ.2 n]

end Algorithm5

/-! ### Theorem A.3: Unconditional descent, repaired step bound, and counterexample -/

section TheoremA3

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Unconditional objective descent for Algorithm 5**: for any `γ > 0` and
`IsConjProxMonotoneSeq h γ φ`, the objective sequence `n ↦ h (φ n)` is antitone. -/
theorem antitone_conjProxMonotoneSeq_apply {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ) :
    Antitone (fun n : ℕ ↦ h (φ n)) :=
  antitone_conjProxSeq_apply hγ hφ.isConjProxSeq fun n ↦ by
    linarith [hφ.monotone_fst (Nat.le_succ n), hγ]

/-- **Unconditional step-difference convergence for Algorithm 5**: if `h` is bounded below and
`0 < γ`, then `u_n - u_{n+1} → 0` for every `IsConjProxMonotoneSeq h γ φ`. -/
theorem tendsto_conjProxMonotoneSeq_u_sub_zero {h : WithLp 2 (ℝ × X) → EReal}
    (hbdd : ∃ B : ℝ, ∀ ψ, (B : EReal) ≤ h ψ) {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ) :
    Tendsto (fun n : ℕ ↦ (WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2) atTop (𝓝 0) :=
  tendsto_conjProxSeq_u_sub_zero hbdd hγ hφ.isConjProxSeq ⟨1, one_pos, fun n ↦ by
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hφ.monotone_fst (Nat.le_succ n)))
      hγ.le]⟩

/-- **Repaired step inequality for Algorithm 5**: whenever `(WithLp.ofLp (φ (n + 1))).1 ≤
(WithLp.ofLp ψ).1`, `h ψ - h (φ (n + 1))` satisfies the quadratic-plus-distance lower bound. -/
theorem conjProxMonotoneSeq_step_ineq_of_le {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ) {n : ℕ}
    {ψ : WithLp 2 (ℝ × X)} (ha : (WithLp.ofLp (φ (n + 1))).1 ≤ (WithLp.ofLp ψ).1) :
    (((2 * γ ^ 2)⁻¹ * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2 -
          ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ n)).1) ^ 2) +
        (2 * γ)⁻¹ * (‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 -
          ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ n)).2‖ ^ 2) +
        (2 * γ)⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 *
          (‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 / γ + 1) : ℝ) : EReal) ≤
      h ψ - h (φ (n + 1)) := by
  set a := (WithLp.ofLp ψ).1; set u := (WithLp.ofLp ψ).2
  set a₀ := (WithLp.ofLp (φ n)).1; set a₁ := (WithLp.ofLp (φ (n + 1))).1
  set u₀ := (WithLp.ofLp (φ n)).2; set u₁ := (WithLp.ofLp (φ (n + 1))).2
  set d := ‖u₀ - u₁‖ ^ 2
  have hsq_le : (a - a₁ + d) ^ 2 ≤ (a - a₀) ^ 2 :=
    sq_le_sq' (by linarith [sub_nonneg.2 ha, sq_nonneg (‖u₀ - u₁‖), hφ.2 n]) (by linarith [hφ.2 n])
  have hid : (2 * γ)⁻¹ * (‖u - u₁‖ ^ 2 - ‖u - u₀‖ ^ 2) + (1 - 2 * (a - a₁) / γ) * (d / (2 * γ)) =
      (2 * γ ^ 2)⁻¹ * (d ^ 2 + (a - a₁) ^ 2 - (a - a₁ + d) ^ 2) +
        (2 * γ)⁻¹ * (‖u - u₁‖ ^ 2 - ‖u - u₀‖ ^ 2 + d) := by field_simp [hγ.ne']; ring
  have hrhs_le : (2 * γ ^ 2)⁻¹ * ((a - a₁) ^ 2 - (a - a₀) ^ 2) +
        (2 * γ)⁻¹ * (‖u - u₁‖ ^ 2 - ‖u - u₀‖ ^ 2) + (2 * γ)⁻¹ * d * (d / γ + 1) ≤
      (2 * γ)⁻¹ * (‖u - u₁‖ ^ 2 - ‖u - u₀‖ ^ 2) + (1 - 2 * (a - a₁) / γ) * (d / (2 * γ)) := by
    rw [hid, show (2 * γ)⁻¹ * d * (d / γ + 1) = (2 * γ ^ 2)⁻¹ * d ^ 2 + (2 * γ)⁻¹ * d by
      field_simp [hγ.ne']]
    linarith [mul_le_mul_of_nonneg_left (show d ^ 2 + (a - a₁) ^ 2 - (a - a₀) ^ 2 ≤
      d ^ 2 + (a - a₁) ^ 2 - (a - a₁ + d) ^ 2 by linarith) (by positivity : 0 ≤ (2 * γ ^ 2)⁻¹)]
  exact (EReal.coe_le_coe_iff.2 hrhs_le).trans (conjProxSeq_step_ineq hγ hφ.isConjProxSeq n ψ)

/-- **Repaired boundedness (Theorem A.3)**: if `φ_star` minimizes `h` and the non-decreasing
first-coordinate sequence `(a_n)` is bounded above, then `(φ_n)` is bounded. -/
theorem conjProxMonotoneSeq_bounded_of_bddAbove {h : WithLp 2 (ℝ × X) → EReal} {γ : ℝ}
    (hγ : 0 < γ) {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ)
    {φ_star : WithLp 2 (ℝ × X)} (hmin : IsMinOn h Set.univ φ_star)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ (WithLp.ofLp (φ n)).1)) :
    Bornology.IsBounded (Set.range φ) := by
  obtain ⟨hmin_top, hmin_bot, hdiff_le⟩ := isMinOn_apply_sub_le hφ.isConjProxSeq hmin
  let E : ℕ → ℝ := fun n ↦ ((WithLp.ofLp φ_star).1 - (WithLp.ofLp (φ n)).1) ^ 2 / γ +
      ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ n)).2‖ ^ 2
  have hlyap : ∀ n : ℕ, ((WithLp.ofLp (φ n)).1 ≤ (WithLp.ofLp φ_star).1 → E n ≤ E 0) ∧
        ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ n)).2‖ ^ 2 ≤ E 0 := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ le_rfl, ?_⟩; simp only [E]
      linarith [div_nonneg (sq_nonneg ((WithLp.ofLp φ_star).1 - (WithLp.ofLp (φ 0)).1)) hγ.le]
    | succ k ih =>
      by_cases hk : (WithLp.ofLp (φ (k + 1))).1 ≤ (WithLp.ofLp φ_star).1
      · have hEk := ih.1 ((hφ.monotone_fst (Nat.le_succ k)).trans hk)
        have hineq := toReal_sub_toReal_ge_of_coe_le_sub hmin_top hmin_bot
          (hφ.isConjProxSeq.apply_succ_ne_top k) (hφ.isConjProxSeq.apply_succ_ne_bot k)
          (conjProxMonotoneSeq_step_ineq_of_le hγ hφ hk)
        have hrem_nn : 0 ≤ (2 * γ)⁻¹ * ‖(WithLp.ofLp (φ k)).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2 *
            (‖(WithLp.ofLp (φ k)).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2 / γ + 1) := by positivity
        have hid : (2 * γ)⁻¹ * (E (k + 1) - E k) =
            (2 * γ ^ 2)⁻¹ * (((WithLp.ofLp φ_star).1 - (WithLp.ofLp (φ (k + 1))).1) ^ 2 -
              ((WithLp.ofLp φ_star).1 - (WithLp.ofLp (φ k)).1) ^ 2) +
            (2 * γ)⁻¹ * (‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2 -
              ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ k)).2‖ ^ 2) := by
          simp only [E]; field_simp [hγ.ne']; ring
        have hE_succ : E (k + 1) ≤ E k := by
          linarith [nonpos_of_mul_nonpos_right (by rw [hid]; linarith [hdiff_le k])
            (by positivity : 0 < (2 * γ)⁻¹)]
        exact ⟨fun _ ↦ hE_succ.trans hEk, (by simp only [E]; linarith [div_nonneg (sq_nonneg
          ((WithLp.ofLp φ_star).1 - (WithLp.ofLp (φ (k + 1))).1)) hγ.le] :
          ‖(WithLp.ofLp φ_star).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2 ≤ E (k + 1)).trans
          (hE_succ.trans hEk)⟩
      · push Not at hk
        exact ⟨fun hc ↦ absurd hc (not_le_of_gt hk), (norm_sub_succ_sq_le_of_curv hγ
          hφ.isConjProxSeq hmin_top hmin_bot (hdiff_le k) (by linarith [hγ])).trans ih.2⟩
  obtain ⟨M, hM⟩ := hbdd
  exact isBounded_range_of_bounds φ (WithLp.ofLp φ_star).2 (lo := (WithLp.ofLp (φ 0)).1) (hi := M)
    (fun n ↦ hφ.monotone_fst (Nat.zero_le n)) (fun n ↦ hM (mem_range_self n)) (fun n ↦ (hlyap n).2)

/-- **Subsequence-limit optimality for Algorithm 5**: if `h` is lower semicontinuous and bounded
below, then every convergent subsequence limit of an `IsConjProxMonotoneSeq` is a global minimizer
of `h`. -/
theorem conjProxMonotoneSeq_subseq_tendsto_isMinOn {h : WithLp 2 (ℝ × X) → EReal}
    (hlsc : LowerSemicontinuous h) (hbdd : ∃ B : ℝ, ∀ ψ, (B : EReal) ≤ h ψ)
    {γ : ℝ} (hγ : 0 < γ) {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ)
    {ns : ℕ → ℕ} (hns : StrictMono ns) {φ_bar : WithLp 2 (ℝ × X)}
    (htend : Tendsto (φ ∘ ns) atTop (𝓝 φ_bar)) : IsMinOn h Set.univ φ_bar :=
  conjProxSeq_isMinOn_of_subseq hlsc hγ hφ.isConjProxSeq
    (tendsto_conjProxMonotoneSeq_u_sub_zero hbdd hγ hφ) hns htend

/-- **Existence of a convergent subsequence to a minimizer for Algorithm 5**: in finite dimension,
when `h` is lsc, bounded below, and has a minimizer `φ_star`, and `(a_n)` is bounded above, every
`IsConjProxMonotoneSeq` has a subsequence converging to a minimizer of `h`. -/
theorem exists_conjProxMonotoneSeq_subseq_tendsto_isMinOn [FiniteDimensional ℝ X]
    {h : WithLp 2 (ℝ × X) → EReal} (hlsc : LowerSemicontinuous h)
    (hbdd_below : ∃ B : ℝ, ∀ ψ, (B : EReal) ≤ h ψ) {γ : ℝ} (hγ : 0 < γ)
    {φ : ℕ → WithLp 2 (ℝ × X)} (hφ : IsConjProxMonotoneSeq h γ φ)
    {φ_star : WithLp 2 (ℝ × X)} (hmin : IsMinOn h Set.univ φ_star)
    (hbdd_above : BddAbove (Set.range fun n : ℕ ↦ (WithLp.ofLp (φ n)).1)) :
    ∃ (φ_bar : WithLp 2 (ℝ × X)) (ns : ℕ → ℕ),
      StrictMono ns ∧ Tendsto (φ ∘ ns) atTop (𝓝 φ_bar) ∧ IsMinOn h Set.univ φ_bar := by
  obtain ⟨φ_bar, ns, hns, htend⟩ := exists_subseq_tendsto_of_isBounded
    (conjProxMonotoneSeq_bounded_of_bddAbove hγ hφ hmin hbdd_above)
  exact ⟨φ_bar, ns, hns, htend, conjProxMonotoneSeq_subseq_tendsto_isMinOn
    hlsc hbdd_below hγ hφ hns htend⟩

/-- **Counterexample to un-repaired Theorem A.3**: on `X = ℝ` with `h = quadConjugate 0`, `γ = 1`,
`φ n = (n, 0)`, and `φ_star = 0`, `h` is proper, lsc, and bounded below by `0`, `φ` satisfies
`IsConjProxMonotoneSeq h 1 φ`, and `0` minimizes `h`, yet `(φ_n)` is unbounded and the
unrestricted step inequality fails at `n = 0`, `ψ = 0`. -/
theorem exists_conjProxMonotoneSeq_unbounded_and_ineq_false :
    ∃ (h : WithLp 2 (ℝ × ℝ) → EReal) (γ : ℝ) (φ : ℕ → WithLp 2 (ℝ × ℝ))
      (φ_star : WithLp 2 (ℝ × ℝ)) (ψ : WithLp 2 (ℝ × ℝ)),
      (∃ g : ℝ → EReal, TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
        Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} ∧ h = quadConjugate g) ∧
      TauCeti.IsProper h ∧ LowerSemicontinuous h ∧ (∃ B : ℝ, ∀ χ, (B : EReal) ≤ h χ) ∧
      0 < γ ∧ IsConjProxMonotoneSeq h γ φ ∧ IsMinOn h Set.univ φ_star ∧
      ¬ Bornology.IsBounded (Set.range φ) ∧
      h ψ - h (φ 1) <
        (((2 * γ ^ 2)⁻¹ * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ 1)).1) ^ 2 -
            ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ 0)).1) ^ 2) +
          (2 * γ)⁻¹ * (‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ 1)).2‖ ^ 2 -
            ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2) +
          (2 * γ)⁻¹ * ‖(WithLp.ofLp (φ 0)).2 - (WithLp.ofLp (φ 1)).2‖ ^ 2 *
            (‖(WithLp.ofLp (φ 0)).2 - (WithLp.ofLp (φ 1)).2‖ ^ 2 / γ + 1) : ℝ) : EReal) := by
  let g : ℝ → EReal := 0
  let h : WithLp 2 (ℝ × ℝ) → EReal := quadConjugate g
  let φ : ℕ → WithLp 2 (ℝ × ℝ) := fun n ↦ WithLp.toLp 2 ((n : ℝ), (0 : ℝ))
  have hg_zero : g = (fun x : ℝ ↦ (((0 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by ext x; simp [g]
  have hh_nonneg : ∀ χ : WithLp 2 (ℝ × ℝ), (0 : EReal) ≤ h χ := fun χ ↦ by
    have hle := sub_le_quadConjugate g (0 : ℝ) χ; rw [quadEval_apply_zero] at hle
    simpa [g, h] using hle
  have hh_at_zero_snd : ∀ a : ℝ, 0 ≤ a → h (WithLp.toLp 2 (a, (0 : ℝ))) = 0 := fun a ha ↦ by
    dsimp only [h]; rw [hg_zero]; rcases lt_or_eq_of_le ha with ha_pos | rfl
    · simpa using (quadConjugate_mul_norm_sq (X := ℝ) 0
        (WithLp.toLp 2 (a, (0 : ℝ)))).1 (by simpa using ha_pos)
    · exact (quadConjugate_mul_norm_sq (X := ℝ) 0
        (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))).2.1 ⟨by simp, by simp⟩
  refine ⟨h, 1, φ, 0, 0, ⟨g, TauCeti.isProper_coe (fun _ : ℝ ↦ (0 : ℝ)),
    continuous_const.lowerSemicontinuous, (by
      rw [show g = TauCeti.erealIndicator univ from TauCeti.erealIndicator_univ.symm]
      exact TauCeti.convex_epigraph_erealIndicator_iff.2 convex_univ), rfl⟩,
    TauCeti.isProper_iff.2 ⟨fun χ ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (hh_nonneg χ),
      ⟨0, by simpa using (hh_at_zero_snd 0 le_rfl).symm ▸ EReal.coe_ne_top 0⟩⟩,
    lowerSemicontinuous_quadConjugate g, ⟨0, hh_nonneg⟩, one_pos, ?_, ?_,
    by simpa [φ] using not_isBounded_range_toLp_zero (c := 1) one_ne_zero, ?_⟩
  · refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [mem_primalSubdifferential_iff]
      have hh_succ : h (φ (n + 1)) = 0 := hh_at_zero_snd ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
      refine ⟨by rw [hh_succ]; exact EReal.coe_ne_bot 0,
        by rw [hh_succ]; exact EReal.coe_ne_top 0, fun χ ↦ ?_⟩
      simp only [φ, sub_self, smul_zero, quadEval_apply_zero, zero_add, hh_succ]; exact hh_nonneg χ
    · simp only [φ, sub_self, norm_zero, zero_pow two_ne_zero, Nat.cast_add, Nat.cast_one]; norm_num
  · rw [isMinOn_univ_iff]; intro χ
    simpa [show h (0 : WithLp 2 (ℝ × ℝ)) = 0 from hh_at_zero_snd 0 le_rfl] using hh_nonneg χ
  · have h0 : h (0 : WithLp 2 (ℝ × ℝ)) = 0 := hh_at_zero_snd 0 le_rfl
    have h1 : h (φ 1) = 0 := by simpa [φ] using hh_at_zero_snd 1 zero_le_one
    rw [h0, h1, sub_zero]; simp only [φ, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
      Nat.cast_one, Nat.cast_zero, one_pow, mul_one]; norm_num [← EReal.coe_zero]

end TheoremA3

/-! ### Non-vacuity witness: nontrivial `IsConjProxMonotoneSeq` on `quadConjugate (· ^ 2)` -/

section Witness

private noncomputable def witnessU : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let a₁ : ℝ := 1 - (3 / 4 : ℝ) ^ (n + 1)
    (2 * (a₁ + 1)) / (2 * (a₁ + 1) + 1) * witnessU n

private lemma witnessU_bounds (n : ℕ) :
    0 < witnessU n ∧ witnessU n ≤ (4 / 5 : ℝ) ^ n := by
  induction n with
  | zero => simp [witnessU]
  | succ k ih =>
    set a₁ : ℝ := 1 - (3 / 4 : ℝ) ^ (k + 1); set t : ℝ := 2 * (a₁ + 1)
    have ha_nn : 0 ≤ a₁ := by
      linarith [(pow_le_one₀ (by norm_num) (by norm_num) : (3 / 4 : ℝ) ^ (k + 1) ≤ 1)]
    have ha_lt : a₁ < 1 := by linarith [(by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ (k + 1))]
    have hr_le : t / (t + 1) ≤ 4 / 5 := by
      rw [div_le_iff₀ (by dsimp [t]; linarith)]; dsimp [t]; linarith
    change 0 < t / (t + 1) * witnessU k ∧ t / (t + 1) * witnessU k ≤ (4 / 5 : ℝ) ^ (k + 1)
    exact ⟨mul_pos (div_pos (by dsimp [t]; linarith) (by dsimp [t]; linarith)) ih.1,
      (mul_le_mul hr_le ih.2 ih.1.le (by norm_num)).trans_eq (by ring)⟩

/-- **Non-vacuity witness**: for `h = quadConjugate (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal))` and
`γ = 1`, there exists a strictly varying `IsConjProxMonotoneSeq h 1 φ` whose first coordinates are
bounded above and which converges to a global minimizer `(1, 0)` of `h`. -/
theorem exists_nontrivial_conjProxMonotoneSeq_quadConjugate_sq :
    let h : WithLp 2 (ℝ × ℝ) → EReal := quadConjugate (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal))
    ∃ φ : ℕ → WithLp 2 (ℝ × ℝ),
      TauCeti.IsProper h ∧ LowerSemicontinuous h ∧ (∃ B : ℝ, ∀ ψ, (B : EReal) ≤ h ψ) ∧
        IsConjProxMonotoneSeq h 1 φ ∧
        BddAbove (Set.range fun n : ℕ ↦ (WithLp.ofLp (φ n)).1) ∧
        (∀ n : ℕ, φ n ≠ φ (n + 1)) ∧
        Tendsto φ atTop (𝓝 (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))) ∧
        IsMinOn h Set.univ (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) := by
  dsimp only
  let f : ℝ → EReal := fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)
  let h : WithLp 2 (ℝ × ℝ) → EReal := quadConjugate f
  have hf_eq : f = fun x : ℝ ↦ (((1 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [f, Real.norm_eq_abs, sq_abs]
  have hformula : ∀ {a u : ℝ}, -1 < a →
      h (WithLp.toLp 2 (a, u)) = ((u ^ 2 / (4 * (a + 1)) : ℝ) : EReal) := fun {a u} ha ↦ by
    have hc := (quadConjugate_mul_norm_sq (X := ℝ) 1 (WithLp.toLp 2 (a, u))).1 (by simpa using ha)
    dsimp only [h]; rw [hf_eq]; simpa [Real.norm_eq_abs, sq_abs] using hc
  have hh_nonneg : ∀ ψ : WithLp 2 (ℝ × ℝ), (0 : EReal) ≤ h ψ := fun ψ ↦ by
    have hle := sub_le_quadConjugate f (0 : ℝ) ψ; rw [quadEval_apply_zero] at hle
    simpa [f, h] using hle
  have hh_min : IsMinOn h Set.univ (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) := fun ψ _ ↦ by
    rw [hformula (by norm_num), zero_pow two_ne_zero, zero_div, EReal.coe_zero]; exact hh_nonneg ψ
  have hh_prop : TauCeti.IsProper h := TauCeti.isProper_iff.2
    ⟨fun ψ ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (hh_nonneg ψ),
      ⟨WithLp.toLp 2 (1, 0), by rw [hformula (by norm_num)]; exact EReal.coe_ne_top _⟩⟩
  let a : ℕ → ℝ := fun n ↦ 1 - (3 / 4 : ℝ) ^ n
  let φ : ℕ → WithLp 2 (ℝ × ℝ) := fun n ↦ WithLp.toLp 2 (a n, witnessU n)
  have ha_bounds : ∀ n : ℕ, 0 ≤ a n ∧ a n < 1 := fun n ↦
    ⟨by linarith [(pow_le_one₀ (by norm_num) (by norm_num) : (3 / 4 : ℝ) ^ n ≤ 1)],
      by linarith [(by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ n)]⟩
  have hseq : IsConjProxMonotoneSeq h 1 φ := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [mem_primalSubdifferential_iff]
      have ha_ne : a (n + 1) + 1 ≠ 0 := by linarith [(ha_bounds (n + 1)).1]
      have hh_succ : h (φ (n + 1)) = ((witnessU (n + 1) ^ 2 / (4 * (a (n + 1) + 1)) : ℝ) : EReal) :=
        hformula (by linarith [(ha_bounds (n + 1)).1])
      refine ⟨by rw [hh_succ]; exact EReal.coe_ne_bot _,
        by rw [hh_succ]; exact EReal.coe_ne_top _, fun ψ ↦ ?_⟩
      set b := (WithLp.ofLp ψ).1; set v := (WithLp.ofLp ψ).2
      set x : ℝ := witnessU n - witnessU (n + 1)
      have hx_rel : witnessU (n + 1) = 2 * (a (n + 1) + 1) * x := by
        set t : ℝ := 2 * (a (n + 1) + 1)
        have ht1_ne : t + 1 ≠ 0 := by dsimp [t]; linarith [(ha_bounds (n + 1)).1]
        change t / (t + 1) * witnessU n = t * (witnessU n - t / (t + 1) * witnessU n)
        field_simp [ht1_ne]; ring
      rw [show (1 : ℝ)⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2) = x by simp [φ, x],
        show ψ = WithLp.toLp 2 (b, v) from rfl]
      rcases lt_trichotomy (-1 : ℝ) b with hb_gt | hb_eq | hb_lt
      · rw [hh_succ, hformula hb_gt, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hdiff : v ^ 2 / (4 * (b + 1)) - (witnessU (n + 1) ^ 2 / (4 * (a (n + 1) + 1)) +
              (quadEval (WithLp.toLp 2 (b, v)) x - quadEval (φ (n + 1)) x)) =
            (v - 2 * (b + 1) * x) ^ 2 / (4 * (b + 1)) := by
          simp only [quadEval_toLp, φ, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
          rw [hx_rel]; field_simp [ha_ne, (by linarith : b + 1 ≠ 0)]; ring
        linarith [div_nonneg (sq_nonneg (v - 2 * (b + 1) * x)) (by linarith : 0 ≤ 4 * (b + 1))]
      · rw [← hb_eq]; by_cases hv : v = 0
        · rw [hv, show h (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ))) = 0 by
            dsimp only [h]; rw [hf_eq]
            exact (quadConjugate_mul_norm_sq (X := ℝ) 1 _).2.1 ⟨by simp, by simp⟩,
            hh_succ, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          simp only [quadEval_toLp, φ, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
          rw [hx_rel]; linarith [show (2 * (a (n + 1) + 1) * x) ^ 2 / (4 * (a (n + 1) + 1)) +
            (-(-1) * x ^ 2 + x * 0 - (-a (n + 1) * x ^ 2 + x * (2 * (a (n + 1) + 1) * x))) = 0 by
              field_simp [ha_ne]; ring]
        · dsimp only [h]; rw [hf_eq, (quadConjugate_mul_norm_sq (X := ℝ) 1
            (WithLp.toLp 2 ((-1 : ℝ), v))).2.2.1 ⟨by simp, by simpa using hv⟩]; exact le_top
      · dsimp only [h]; rw [hf_eq, (quadConjugate_mul_norm_sq (X := ℝ) 1
          (WithLp.toLp 2 (b, v))).2.2.2 (by simpa using hb_lt)]; exact le_top
    · have hun := witnessU_bounds n; set t : ℝ := 2 * (a (n + 1) + 1)
      have ht_ge : (3 : ℝ) ≤ t + 1 := by dsimp [t]; linarith [(ha_bounds (n + 1)).1]
      have hdiff_eq : witnessU n - witnessU (n + 1) = witnessU n / (t + 1) := by
        change witnessU n - t / (t + 1) * witnessU n = witnessU n / (t + 1)
        field_simp [(by linarith : t + 1 ≠ 0)]; ring
      have hdiff_le : witnessU n - witnessU (n + 1) ≤ (1 / 3 : ℝ) * (4 / 5 : ℝ) ^ n := by
        rw [hdiff_eq]; exact (div_le_div_of_nonneg_left hun.1.le (by norm_num) ht_ge).trans
          (by linarith [hun.2])
      have hsq : ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
          (1 / 9 : ℝ) * (16 / 25 : ℝ) ^ n := by
        simp only [φ, Real.norm_eq_abs, sq_abs]
        calc (witnessU n - witnessU (n + 1)) ^ 2
            ≤ ((1 / 3 : ℝ) * (4 / 5 : ℝ) ^ n) ^ 2 :=
              sq_le_sq' (by linarith [div_pos hun.1 (by linarith : 0 < t + 1), hdiff_eq]) hdiff_le
          _ = (1 / 9 : ℝ) * (16 / 25 : ℝ) ^ n := by
              rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
      have hpow_le := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16 / 25)
        (by norm_num : (16 / 25 : ℝ) ≤ 3 / 4) n
      rw [show (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1 =
        (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n by simp only [φ, a]; ring]
      nlinarith [(by positivity : 0 ≤ (16 / 25 : ℝ) ^ n)]
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num))
  have hu_lim : Tendsto witnessU atTop (𝓝 0) := squeeze_zero (fun n ↦ (witnessU_bounds n).1.le)
    (fun n ↦ (witnessU_bounds n).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num))
  refine ⟨φ, hh_prop, lowerSemicontinuous_quadConjugate f, ⟨0, hh_nonneg⟩, hseq,
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (ha_bounds n).2.le⟩, fun n hne ↦ ?_,
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto (1, 0)).comp
      (ha_lim.prodMk_nhds hu_lim), hh_min⟩
  have ha_lt : (WithLp.ofLp (φ n)).1 < (WithLp.ofLp (φ (n + 1))).1 := by
    simp only [φ, a]; linarith [(by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ n),
      show (3 / 4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ n by ring]
  exact ha_lt.ne (congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp z).1) hne)

end Witness

end Papers.arxiv_2601_07076

end
