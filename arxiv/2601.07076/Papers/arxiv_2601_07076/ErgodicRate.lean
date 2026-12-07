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

public import Papers.arxiv_2601_07076.LagrangianPrimalDual
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Weak Convexity Jensen Inequality and Ergodic Primal-Dual Rate

Formalization of Section 3 (lines 753–805) of Bednarczuk and Tran, *Primal-Dual algorithms for
Abstract convex functions with respect to quadratic functions* (`arXiv:2601.07076v1`), covering
generalized Jensen's inequality for `ρ`-weakly convex functions (Proposition 3.6) and the ergodic
Lagrangian primal-dual gap estimate for Algorithm 1 (Theorem 3.7).

## Main declarations

* `Papers.arxiv_2601_07076.IsWeaklyConvex`, `Papers.arxiv_2601_07076.isWeaklyConvex_def`,
  `Papers.arxiv_2601_07076.isWeaklyConvex_iff`,
  `Papers.arxiv_2601_07076.isWeaklyConvex_zero_iff_convex_epigraph`: `ρ`-weak convexity via
  convexity of the real epigraph of `x ↦ f x + (ρ / 2) * ‖x‖ ^ 2`.
* `Papers.arxiv_2601_07076.sum_mul_norm_sq_sub_norm_sum_sq`,
  `Papers.arxiv_2601_07076.isWeaklyConvex_jensen_toReal`,
  `Papers.arxiv_2601_07076.isWeaklyConvex_jensen_ordered_toReal`: generalized Jensen's
  inequality for `ρ`-weakly convex functions (Proposition 3.6).
* `Papers.arxiv_2601_07076.alg1Op_ergodic_lagrangian_gap_le_of_bound`,
  `Papers.arxiv_2601_07076.alg1Op_ergodic_lagrangian_gap_le`,
  `Papers.arxiv_2601_07076.alg1Op_ergodic_lagrangian_gap_paper_bound_le`,
  `Papers.arxiv_2601_07076.alg1Op_ergodic_lagrangian_gap_paper_bound_le_of_ne_zero`: ergodic
  Lagrangian primal-dual gap bounds for Algorithm 1 with `ρ`-weakly convex `f` (Theorem 3.7).
* `Papers.arxiv_2601_07076.exists_alg1OpSeq_swapped_ergodic_gap_false`,
  `Papers.arxiv_2601_07076.exists_alg1OpSeq_weaklyConvex_ergodic_witness`: counterexample to the
  swapped-order gap in line 770 and non-vacuity witness on a nonconvex `2`-weakly convex objective.

## Source correspondence

Read against `main_v2.tex` (`\label{sec: pd alg lsc prox}`,
lines 753–805):
* Line 753: `IsWeaklyConvex`, `isWeaklyConvex_zero_iff_convex_epigraph`.
* `\label{prop: jensen wc}` (754–761): `isWeaklyConvex_jensen_toReal`,
  `isWeaklyConvex_jensen_ordered_toReal`.
* Unlabelled Theorem / `\label{eq: ergodic rate wc Lagrange}` (766–773):
  `alg1Op_ergodic_lagrangian_gap_le_of_bound`, `alg1Op_ergodic_lagrangian_gap_le`,
  `alg1Op_ergodic_lagrangian_gap_paper_bound_le`,
  `alg1Op_ergodic_lagrangian_gap_paper_bound_le_of_ne_zero`.

## Formalization Notes

1. **Swapped Lagrangian difference in display `\label{eq: ergodic rate wc Lagrange}` (line 770)**:
   Line 770 prints `\mathcal{L}(x, \bar{y}_N) - \mathcal{L}(\bar{x}_N, y)` on the left-hand side,
   whereas line 792 proves the primal-dual gap
   `\mathcal{L}(\bar{x}_N, y) - \mathcal{L}(x, \bar{y}_N)`.
   On `f(x) = x^2`, `g(y) = y^2`, `L = id`, `\sigma = \tau = 1/2`, starting at `(0, 0)`, the
   swapped expression grows like `x^2` while the right-hand side is `(1 / (N + 1)) x^2`
   (`exists_alg1OpSeq_swapped_ergodic_gap_false`).
2. **Ergodic index shift (line 772 vs. line 786)** and **nonnegativity of `ρ` (lines 795–797)**:
   The sum `\sum_{n=0}^N (\mathcal{L}(x_{n+1}, y) - \mathcal{L}(x, y_{n+1}))` averages iterates
   `x_1, \dots, x_{N+1}` and `y_1, \dots, y_{N+1}`, and bounding pairwise distances via
   `\rho \sum \|x_{i+1} - x_{j+1}\|^2 \le 2\rho \sum (\|x_{i+1} - x^*\|^2 + \|x_{j+1} - x^*\|^2)`
   uses `0 ≤ ρ`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_07076

open Filter Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-! ### Weak convexity and generalized Jensen's inequality (Proposition 3.6) -/

section WeakConvexity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A function `f : X → EReal` is `ρ`-weakly convex if the shifted function
`x ↦ f x + (ρ / 2) * ‖x‖ ^ 2` has convex real epigraph. -/
def IsWeaklyConvex (ρ : ℝ) (f : X → EReal) : Prop :=
  Convex ℝ {p : X × ℝ | f p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)}

/-- Defining characterization of `Papers.arxiv_2601_07076.IsWeaklyConvex`. -/
theorem isWeaklyConvex_def (ρ : ℝ) (f : X → EReal) : IsWeaklyConvex ρ f ↔
    Convex ℝ {p : X × ℝ | f p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} :=
  Iff.rfl

/-- `simp`-normal characterization of `Papers.arxiv_2601_07076.IsWeaklyConvex`. -/
@[simp, grind =]
theorem isWeaklyConvex_iff {ρ : ℝ} {f : X → EReal} : IsWeaklyConvex ρ f ↔
    Convex ℝ {p : X × ℝ | f p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} :=
  Iff.rfl

/-- `0`-weak convexity coincides with ordinary epigraph convexity. -/
theorem isWeaklyConvex_zero_iff_convex_epigraph {f : X → EReal} :
    IsWeaklyConvex 0 f ↔ Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  simp [IsWeaklyConvex]

private lemma jensen_epigraph_toReal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ x : E, h x ≠ ⊥) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → E)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hx_top : ∀ i ∈ s, h (x i) ≠ ⊤) :
    h (∑ i ∈ s, w i • x i) ≠ ⊤ ∧
      (h (∑ i ∈ s, w i • x i)).toReal ≤ ∑ i ∈ s, w i * (h (x i)).toReal := by
  have hmem : ∀ i ∈ s, (x i, (h (x i)).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} :=
    fun i hi ↦ by simp [EReal.coe_toReal (hx_top i hi) (hbot (x i))]
  have hsum_mem := hconv.sum_mem hw_nn hw_sum hmem
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.fst_sum, Prod.snd_sum, smul_eq_mul] at hsum_mem
  have htop : h (∑ i ∈ s, w i • x i) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsum_mem
  refine ⟨htop, ?_⟩
  rwa [← EReal.coe_toReal htop (hbot _), EReal.coe_le_coe_iff] at hsum_mem

/-- Exact Hilbert-space variance identity for affine weights summing to `1`:
`∑ i ∈ s, w i * ‖x i‖ ^ 2 - ‖∑ i ∈ s, w i • x i‖ ^ 2` equals
`(1 / 2) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2`. -/
theorem sum_mul_norm_sq_sub_norm_sum_sq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (hw_sum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * ‖x i‖ ^ 2 - ‖∑ i ∈ s, w i • x i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2 := by
  have hnorm_sum : ‖∑ i ∈ s, w i • x i‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x i, x j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hdouble : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2 =
      2 * (∑ i ∈ s, w i * ‖x i‖ ^ 2 - ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x i, x j⟫_ℝ) := by
    have hexp : ∀ i j : ι, w i * w j * ‖x i - x j‖ ^ 2 =
        w j * (w i * ‖x i‖ ^ 2) + w i * (w j * ‖x j‖ ^ 2) - 2 * (w i * w j * ⟪x i, x j⟫_ℝ) := by
      intro i j; rw [norm_sub_sq_real]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := s) (t := s) (f := fun i j ↦ w j * (w i * ‖x i‖ ^ 2))]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hw_sum, one_mul]
    ring
  rw [hnorm_sum, hdouble]; ring

private lemma half_double_sum_eq_filter_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (g : ι → ι → ℝ) (hsymm : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0) :
    (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, g i j =
      ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 < p.2), g p.1 p.2 := by
  have hprod : ∑ i ∈ s, ∑ j ∈ s, g i j = ∑ p ∈ s ×ˢ s, g p.1 p.2 :=
    (Finset.sum_product s s (fun p : ι × ι ↦ g p.1 p.2)).symm
  have hsplit : ∑ p ∈ s ×ˢ s, g p.1 p.2 =
      ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 < p.2), g p.1 p.2 +
      ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ ¬ p.1 < p.2), g p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not (s ×ˢ s) (fun p : ι × ι ↦ p.1 < p.2) _).symm
  have hsplit2 : ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ ¬ p.1 < p.2), g p.1 p.2 =
      ∑ p ∈ ((s ×ˢ s).filter (fun p : ι × ι ↦ ¬ p.1 < p.2)).filter (fun p : ι × ι ↦ p.2 < p.1),
        g p.1 p.2 +
      ∑ p ∈ ((s ×ˢ s).filter (fun p : ι × ι ↦ ¬ p.1 < p.2)).filter (fun p : ι × ι ↦ ¬ p.2 < p.1),
        g p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not _ (fun p : ι × ι ↦ p.2 < p.1) _).symm
  have hdiag_sum :
      ∑ p ∈ ((s ×ˢ s).filter (fun p : ι × ι ↦ ¬ p.1 < p.2)).filter (fun p : ι × ι ↦ ¬ p.2 < p.1),
        g p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, not_lt] at hp
    have heq : p.1 = p.2 := le_antisymm hp.2 hp.1.2
    rw [heq, hdiag]
  have hswap :
      ∑ p ∈ ((s ×ˢ s).filter (fun p : ι × ι ↦ ¬ p.1 < p.2)).filter (fun p : ι × ι ↦ p.2 < p.1),
        g p.1 p.2 =
      ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 < p.2), g p.1 p.2 := by
    refine Finset.sum_nbij (fun p : ι × ι ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.2⟩
    · intro p _ q _ hpq; exact Prod.ext (Prod.mk.inj hpq).2 (Prod.mk.inj hpq).1
    · intro q hq
      obtain ⟨hq_prod, hq_lt⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq_prod
      exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hq2, hq1⟩, not_lt.2 hq_lt.le⟩, hq_lt⟩, rfl⟩
    · intro p _; exact hsymm p.1 p.2
  rw [hprod, hsplit, hsplit2, hdiag_sum, hswap]; ring

/-- **Proposition 3.6 (symmetric double-sum form)**: generalized Jensen's inequality for a
`ρ`-weakly convex functional `f : X → EReal` with `∀ z, f z ≠ ⊥` on finite convex combinations. -/
theorem isWeaklyConvex_jensen_toReal {ρ : ℝ} {f : X → EReal} (hwc : IsWeaklyConvex ρ f)
    (hbot : ∀ z : X, f z ≠ ⊥) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hx_top : ∀ i ∈ s, f (x i) ≠ ⊤) :
    f (∑ i ∈ s, w i • x i) ≠ ⊤ ∧
      (f (∑ i ∈ s, w i • x i)).toReal ≤
        ∑ i ∈ s, w i * (f (x i)).toReal +
          (ρ / 4) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2 := by
  let h : X → EReal := fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hh_bot : ∀ z : X, h z ≠ ⊥ := fun z hb ↦
    (EReal.add_eq_bot_iff.1 hb).elim (hbot z) (EReal.coe_ne_bot _)
  have hh_top : ∀ i ∈ s, h (x i) ≠ ⊤ := fun i hi ↦ by
    dsimp only [h]; rw [← EReal.coe_toReal (hx_top i hi) (hbot (x i)), ← EReal.coe_add]
    exact EReal.coe_ne_top _
  obtain ⟨hsum_top, hsum_le⟩ := jensen_epigraph_toReal (h := h) hwc hh_bot s w x hw_nn hw_sum hh_top
  have hf_top : f (∑ i ∈ s, w i • x i) ≠ ⊤ := fun ht ↦ by
    dsimp only [h] at hsum_top; rw [ht, EReal.top_add_coe] at hsum_top; exact hsum_top rfl
  have hh_toReal (z : X) (hz : f z ≠ ⊤) :
      (h z).toReal = (f z).toReal + ρ / 2 * ‖z‖ ^ 2 := by
    dsimp only [h]; conv_lhs => rw [← EReal.coe_toReal hz (hbot z)]
    rw [← EReal.coe_add, EReal.toReal_coe]
  rw [hh_toReal _ hf_top] at hsum_le
  have hrhs_eq : ∑ i ∈ s, w i * (h (x i)).toReal =
      ∑ i ∈ s, w i * (f (x i)).toReal + ρ / 2 * ∑ i ∈ s, w i * ‖x i‖ ^ 2 := by
    calc ∑ i ∈ s, w i * (h (x i)).toReal
        = ∑ i ∈ s, (w i * (f (x i)).toReal + ρ / 2 * (w i * ‖x i‖ ^ 2)) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hh_toReal _ (hx_top i hi)]; ring
      _ = ∑ i ∈ s, w i * (f (x i)).toReal + ρ / 2 * ∑ i ∈ s, w i * ‖x i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrhs_eq] at hsum_le
  have hvar := sum_mul_norm_sq_sub_norm_sum_sq s w x hw_sum
  refine ⟨hf_top, ?_⟩
  linarith [show (ρ / 2) * (∑ i ∈ s, w i * ‖x i‖ ^ 2 - ‖∑ i ∈ s, w i • x i‖ ^ 2) =
    (ρ / 4) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2 by rw [hvar]; ring]

/-- **Proposition 3.6 (ordered upper-triangular form)**: generalized Jensen's inequality with
pairwise sum indexed by `{p ∈ s ×ˢ s | p.1 < p.2}`. -/
theorem isWeaklyConvex_jensen_ordered_toReal {ρ : ℝ} {f : X → EReal} (hwc : IsWeaklyConvex ρ f)
    (hbot : ∀ z : X, f z ≠ ⊥) {ι : Type*} [LinearOrder ι] (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hx_top : ∀ i ∈ s, f (x i) ≠ ⊤) :
    f (∑ i ∈ s, w i • x i) ≠ ⊤ ∧
      (f (∑ i ∈ s, w i • x i)).toReal ≤
        ∑ i ∈ s, w i * (f (x i)).toReal +
          (ρ / 2) * ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 < p.2),
            w p.1 * w p.2 * ‖x p.1 - x p.2‖ ^ 2 := by
  obtain ⟨hf_top, hle⟩ := isWeaklyConvex_jensen_toReal hwc hbot s w x hw_nn hw_sum hx_top
  refine ⟨hf_top, ?_⟩
  have htri := half_double_sum_eq_filter_lt s (fun i j ↦ w i * w j * ‖x i - x j‖ ^ 2)
    (fun i j ↦ by rw [norm_sub_rev]; ring) (fun i ↦ by simp)
  have hscale : (ρ / 4) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2 =
      (ρ / 2) * ∑ p ∈ (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 < p.2),
        w p.1 * w p.2 * ‖x p.1 - x p.2‖ ^ 2 := by
    rw [← htri]; ring
  linarith

end WeakConvexity

/-! ### Ergodic convergence rate for Algorithm 1 with weakly convex `f` (Theorem 3.7) -/

section ErgodicRate

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma isProper_fenchelConjugate_of_lsc_convex {g : Y → EReal} (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}) (hg_lsc : LowerSemicontinuous g) :
    TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g) := by
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  refine TauCeti.isProper_iff.2 ⟨fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hx₀ y, ?_⟩
  by_contra hall; push Not at hall
  have hbiconj := congrFun
    (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg.ne_bot) x₀
  rw [TauCeti.fenchelConjugate_apply] at hbiconj
  simp only [hall, EReal.sub_top, iSup_const] at hbiconj
  exact hg.ne_bot x₀ hbiconj.symm

/-- **Theorem 3.7 (raw pairwise-distance ergodic bound)**: for `ρ`-weakly convex `f`, proper
lower semicontinuous convex `g`, and `IsAlg1OpSeq`, the ergodic primal-dual gap at
`xAvg = ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), x (n + 1)` and
`yAvg = ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), y (n + 1)` satisfies the `O(1 / (N + 1))`
bound plus the weak-convexity pairwise iterate dispersion term. -/
theorem alg1Op_ergodic_lagrangian_gap_le_of_bound {ρ : ℝ} {f : X → EReal} {g : Y → EReal}
    {L : X →L[ℝ] Y} {τ σ : ℝ} {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ}
    (hwc : IsWeaklyConvex ρ f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}) (hg_lsc : LowerSemicontinuous g)
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : τ * σ * ‖L‖ ^ 2 < 1)
    (ha_step : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) {u : X} {v : Y} (hu : f u ≠ ⊤)
    (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤) (N : ℕ) :
    let xAvg : X := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), x (n + 1)
    let yAvg : Y := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), y (n + 1)
    f xAvg ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) g yAvg ≠ ⊤ ∧
      (lagrangian f g L xAvg v).toReal - (lagrangian f g L u yAvg).toReal ≤
        ((N + 1 : ℝ))⁻¹ * ((2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2) +
          (ρ / (2 * ((N + 1 : ℝ)) ^ 2)) *
            ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p : ℕ × ℕ ↦ p.1 < p.2), ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 := by
  intro xAvg yAvg
  have hf := halg.isProper_primal
  have hgStar := isProper_fenchelConjugate_of_lsc_convex hg hg_conv hg_lsc
  have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let s : Finset ℕ := Finset.range (N + 1)
  let w : ℕ → ℝ := fun _ ↦ ((N + 1 : ℝ))⁻¹
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ inv_nonneg.2 hN1.le
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp [s, w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN1.ne']
  have hx_top : ∀ i ∈ s, f (x (i + 1)) ≠ ⊤ := fun i _ htop ↦
    (mem_quadSubdifferential_iff.1 (halg.2.2.2.2 i)).2.1 (by simp [htop])
  have hy_top : ∀ i ∈ s, TauCeti.fenchelConjugate (innerₗ Y) g (y (i + 1)) ≠ ⊤ := fun i _ ↦
    TauCeti.ne_top_of_mem_subdifferential (innerₗ Y)
      (isAlg1Seq_dual_mem_subdifferential hgStar hτ (halg.toIsAlg1Seq hσ) i)
  obtain ⟨hxAvg_top, hxAvg_le⟩ :=
    isWeaklyConvex_jensen_ordered_toReal hwc hf.ne_bot s w (fun i ↦ x (i + 1)) hw_nn hw_sum hx_top
  obtain ⟨hyAvg_top, hyAvg_le⟩ :=
    jensen_epigraph_toReal (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) g) hgStar.ne_bot
      s w (fun i ↦ y (i + 1)) hw_nn hw_sum hy_top
  have hxAvg_eq : ∑ i ∈ s, w i • x (i + 1) = xAvg := by
    simp only [xAvg, s, w, ← Finset.smul_sum]
  have hyAvg_eq : ∑ i ∈ s, w i • y (i + 1) = yAvg := by
    simp only [yAvg, s, w, ← Finset.smul_sum]
  rw [hxAvg_eq] at hxAvg_top hxAvg_le
  rw [hyAvg_eq] at hyAvg_top hyAvg_le
  refine ⟨hxAvg_top, hyAvg_top, ?_⟩
  have hlag1 : (lagrangian f g L xAvg v).toReal =
      (f xAvg).toReal + ⟪L xAvg, v⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ Y) g v).toReal := by
    simp only [lagrangian_apply]
    conv_lhs => rw [← EReal.coe_toReal hxAvg_top (hf.ne_bot xAvg),
      ← EReal.coe_toReal hv (hgStar.ne_bot v), ← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe]
  have hlag2 : (lagrangian f g L u yAvg).toReal =
      (f u).toReal + ⟪L u, yAvg⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ Y) g yAvg).toReal := by
    simp only [lagrangian_apply]
    conv_lhs => rw [← EReal.coe_toReal hu (hf.ne_bot u),
      ← EReal.coe_toReal hyAvg_top (hgStar.ne_bot yAvg), ← EReal.coe_add, ← EReal.coe_sub,
      EReal.toReal_coe]
  have hL_xAvg : ⟪L xAvg, v⟫_ℝ = ∑ i ∈ s, w i * ⟪L (x (i + 1)), v⟫_ℝ := by
    simp only [xAvg, s, w, map_smul, map_sum, sum_inner, real_inner_smul_left, Finset.mul_sum]
  have hL_yAvg : ⟪L u, yAvg⟫_ℝ = ∑ i ∈ s, w i * ⟪L u, y (i + 1)⟫_ℝ := by
    simp only [yAvg, s, w, inner_sum, real_inner_smul_right, Finset.mul_sum]
  have hsum_lag : ∑ i ∈ s, w i * ((lagrangian f g L (x (i + 1)) v).toReal -
      (lagrangian f g L u (y (i + 1))).toReal) ≤
      ((N + 1 : ℝ))⁻¹ * ((2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2) := by
    have htele := alg1Op_lagrangian_sum_toReal_le hg hτ hσ hL ha_step halg hu hv N
    have hnonneg_tail : 0 ≤ (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + a (N + 1)) * ‖u - x (N + 1)‖ ^ 2 := by
      have hc1 : 0 ≤ (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) :=
        div_nonneg (sub_nonneg.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one
          (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith)).le) (by positivity)
      have hc2 : 0 ≤ (2 * σ)⁻¹ + a (N + 1) := by
        have h0 : 0 ≤ Real.sqrt (σ * τ) * ‖L‖ := by positivity
        rw [show (2 * σ)⁻¹ + a (N + 1) = (1 + 2 * σ * a (N + 1)) / (2 * σ) by field_simp [hσ.ne']]
        exact div_nonneg (by linarith [ha_step (N + 1)]) (by positivity)
      exact add_nonneg (mul_nonneg hc1 (sq_nonneg _)) (mul_nonneg hc2 (sq_nonneg _))
    have hsum_neg : ∑ n ∈ s, ((lagrangian f g L (x (n + 1)) v).toReal -
        (lagrangian f g L u (y (n + 1))).toReal) ≤
        (2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2 := by
      have h1 : -∑ n ∈ s, ((lagrangian f g L u (y (n + 1))).toReal -
          (lagrangian f g L (x (n + 1)) v).toReal) =
          ∑ n ∈ s, ((lagrangian f g L (x (n + 1)) v).toReal -
            (lagrangian f g L u (y (n + 1))).toReal) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      linarith
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum_neg (inv_nonneg.2 hN1.le)
  have hterm_eq : ∑ i ∈ s, w i * ((lagrangian f g L (x (i + 1)) v).toReal -
      (lagrangian f g L u (y (i + 1))).toReal) =
      (∑ i ∈ s, w i * (f (x (i + 1))).toReal + ⟪L xAvg, v⟫_ℝ -
        (TauCeti.fenchelConjugate (innerₗ Y) g v).toReal) -
      ((f u).toReal + ⟪L u, yAvg⟫_ℝ -
        ∑ i ∈ s, w i * (TauCeti.fenchelConjugate (innerₗ Y) g (y (i + 1))).toReal) := by
    rw [hL_xAvg, hL_yAvg]
    have h1 : ∀ i ∈ s, (lagrangian f g L (x (i + 1)) v).toReal =
        (f (x (i + 1))).toReal + ⟪L (x (i + 1)), v⟫_ℝ -
          (TauCeti.fenchelConjugate (innerₗ Y) g v).toReal := fun i hi ↦ by
      simp only [lagrangian_apply]
      conv_lhs => rw [← EReal.coe_toReal (hx_top i hi) (hf.ne_bot _),
        ← EReal.coe_toReal hv (hgStar.ne_bot v), ← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe]
    have h2 : ∀ i ∈ s, (lagrangian f g L u (y (i + 1))).toReal =
        (f u).toReal + ⟪L u, y (i + 1)⟫_ℝ -
          (TauCeti.fenchelConjugate (innerₗ Y) g (y (i + 1))).toReal := fun i hi ↦ by
      simp only [lagrangian_apply]
      conv_lhs => rw [← EReal.coe_toReal hu (hf.ne_bot u),
        ← EReal.coe_toReal (hy_top i hi) (hgStar.ne_bot _), ← EReal.coe_add, ← EReal.coe_sub,
        EReal.toReal_coe]
    have hsum_const (c : ℝ) : ∑ i ∈ s, w i * c = c := by rw [← Finset.sum_mul, hw_sum, one_mul]
    calc ∑ i ∈ s, w i * ((lagrangian f g L (x (i + 1)) v).toReal -
          (lagrangian f g L u (y (i + 1))).toReal)
        = ∑ i ∈ s, w i * (((f (x (i + 1))).toReal + ⟪L (x (i + 1)), v⟫_ℝ -
            (TauCeti.fenchelConjugate (innerₗ Y) g v).toReal) -
          ((f u).toReal + ⟪L u, y (i + 1)⟫_ℝ -
            (TauCeti.fenchelConjugate (innerₗ Y) g (y (i + 1))).toReal)) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi, h2 i hi]
      _ = (∑ i ∈ s, w i * (f (x (i + 1))).toReal + ∑ i ∈ s, w i * ⟪L (x (i + 1)), v⟫_ℝ -
            ∑ i ∈ s, w i * (TauCeti.fenchelConjugate (innerₗ Y) g v).toReal) -
          (∑ i ∈ s, w i * (f u).toReal + ∑ i ∈ s, w i * ⟪L u, y (i + 1)⟫_ℝ -
            ∑ i ∈ s, w i * (TauCeti.fenchelConjugate (innerₗ Y) g (y (i + 1))).toReal) := by
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by rw [hsum_const, hsum_const]
  have hquad_coeff : (ρ / 2) * ∑ p ∈ (s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      w p.1 * w p.2 * ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 =
      (ρ / (2 * ((N + 1 : ℝ)) ^ 2)) *
        ∑ p ∈ (s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 := by
    have hw_prod : ∀ p : ℕ × ℕ, w p.1 * w p.2 * ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 =
        (((N + 1 : ℝ)) ^ 2)⁻¹ * ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 := fun p ↦ by
      dsimp only [w]; rw [← sq, inv_pow]
    simp_rw [hw_prod, ← Finset.mul_sum]; field_simp [hN1.ne']
  rw [hlag1, hlag2]
  linarith [hxAvg_le, hyAvg_le, hsum_lag, hterm_eq, hquad_coeff]

private lemma card_range_lt_filter (m : ℕ) :
    ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card =
      m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hdecomp :
        (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2) =
        (Finset.range k ×ˢ Finset.range k).filter (fun p : ℕ × ℕ ↦ p.1 < p.2) ∪
          (Finset.range k).image (fun i ↦ (i, k)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | rfl
        · exact Or.inl ⟨⟨by omega, hjk⟩, hij⟩
        · exact Or.inr ⟨i, hij, rfl, rfl⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hij⟩
        · exact ⟨⟨by omega, Nat.lt_succ_self k⟩, hi'⟩
    have hdisj : Disjoint ((Finset.range k ×ˢ Finset.range k).filter (fun p : ℕ × ℕ ↦ p.1 < p.2))
        ((Finset.range k).image (fun i ↦ (i, k))) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Prod.mk.injEq] at h2
      obtain ⟨_, _, _, rfl⟩ := h2; omega
    rw [hdecomp, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range,
      Nat.add_sub_cancel]
    have hquad : (k + 1) * k = k * (k - 1) + k * 2 := by
      cases k with | zero => simp | succ n => simp; ring
    rw [hquad, Nat.add_mul_div_right _ _ (by norm_num)]

/-- **Theorem 3.7 (ergodic rate under saddle-point existence and uniform positivity)**: when
`0 ≤ ρ`, a saddle point `(xStar, yStar)` exists, the step-size condition
`Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n` holds, and `1 + 2 * σ * a n` is uniformly bounded below
by `δ > 0`, the primal iterates stay uniformly bounded around `xStar` and there exists `C ≥ 0`
(independent of `u`, `v`, `N`) such that the ergodic primal-dual gap is bounded by
`(N + 1)⁻¹ * [...] + ρ * N / (N + 1) * C ^ 2` (and hence also by the paper's
`2 * ρ * N / (N + 1) * C ^ 2`). -/
theorem alg1Op_ergodic_lagrangian_gap_le {ρ : ℝ} (hρ : 0 ≤ ρ) {f : X → EReal} {g : Y → EReal}
    {L : X →L[ℝ] Y} {τ σ : ℝ} {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ}
    {xStar : X} {yStar : Y} (hwc : IsWeaklyConvex ρ f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}) (hg_lsc : LowerSemicontinuous g)
    (hsad : IsLagrangianSaddle f g L xStar yStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hL : τ * σ * ‖L‖ ^ 2 < 1)
    (ha_step : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n)
    (ha_pos : ∃ δ > 0, ∀ n : ℕ, δ ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : X} {v : Y}, f u ≠ ⊤ → TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤ →
        ∀ N : ℕ,
          let xAvg : X := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), x (n + 1)
          let yAvg : Y := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), y (n + 1)
          (lagrangian f g L xAvg v).toReal - (lagrangian f g L u yAvg).toReal ≤
            ((N + 1 : ℝ))⁻¹ *
              ((2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2) +
              (ρ * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := ha_pos
  have hf := halg.isProper_primal
  have hgStar := isProper_fenchelConjugate_of_lsc_convex hg hg_conv hg_lsc
  have hL_le_one : Real.sqrt (σ * τ) * ‖L‖ ≤ 1 :=
    (lt_of_pow_lt_pow_left₀ 2 zero_le_one
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith)).le
  have hcoeff_lb : ∀ n : ℕ, δ / (2 * σ) ≤ (2 * σ)⁻¹ + a n := fun n ↦ by
    rw [show (2 * σ)⁻¹ + a n = (1 + 2 * σ * a n) / (2 * σ) by field_simp [hσ.ne']]
    exact div_le_div_of_nonneg_right (hδ n) (by positivity)
  let C₀ : ℝ := (2 * τ)⁻¹ * ‖yStar - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖xStar - x 0‖ ^ 2
  let C : ℝ := Real.sqrt (C₀ / (δ / (2 * σ)))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hx_bound : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ C := fun k ↦ by
    have htele := alg1Op_lagrangian_sum_toReal_le hg hτ hσ hL ha_step halg hsad.1 hsad.2.1 k
    have hsum_nonpos : ∑ n ∈ Finset.range (k + 1),
        ((lagrangian f g L xStar (y (n + 1))).toReal -
          (lagrangian f g L (x (n + 1)) yStar).toReal) ≤ 0 := by
      refine Finset.sum_nonpos fun n _ ↦ ?_
      have hx_top : f (x (n + 1)) ≠ ⊤ := fun htop ↦
        (mem_quadSubdifferential_iff.1 (halg.2.2.2.2 n)).2.1 (by simp [htop])
      have hy_top : TauCeti.fenchelConjugate (innerₗ Y) g (y (n + 1)) ≠ ⊤ :=
        TauCeti.ne_top_of_mem_subdifferential (innerₗ Y)
          (isAlg1Seq_dual_mem_subdifferential hgStar hτ (halg.toIsAlg1Seq hσ) n)
      have h1 : lagrangian f g L xStar (y (n + 1)) =
          (((f xStar).toReal + ⟪L xStar, y (n + 1)⟫_ℝ -
            (TauCeti.fenchelConjugate (innerₗ Y) g (y (n + 1))).toReal : ℝ) : EReal) := by
        simp only [lagrangian_apply]
        conv_lhs => rw [← EReal.coe_toReal hsad.1 (hf.ne_bot xStar),
          ← EReal.coe_toReal hy_top (hgStar.ne_bot _), ← EReal.coe_add, ← EReal.coe_sub]
      have h2 : lagrangian f g L (x (n + 1)) yStar =
          (((f (x (n + 1))).toReal + ⟪L (x (n + 1)), yStar⟫_ℝ -
            (TauCeti.fenchelConjugate (innerₗ Y) g yStar).toReal : ℝ) : EReal) := by
        simp only [lagrangian_apply]
        conv_lhs => rw [← EReal.coe_toReal hx_top (hf.ne_bot _),
          ← EReal.coe_toReal hsad.2.1 (hgStar.ne_bot yStar), ← EReal.coe_add, ← EReal.coe_sub]
      have hle : lagrangian f g L xStar (y (n + 1)) ≤ lagrangian f g L (x (n + 1)) yStar :=
        (hsad.2.2 (x (n + 1)) (y (n + 1))).1.trans (hsad.2.2 (x (n + 1)) (y (n + 1))).2
      rw [h1, h2, EReal.coe_le_coe_iff] at hle
      rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe]
      linarith
    have hy_term_nn : 0 ≤ (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖yStar - y (k + 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hL_le_one) (by positivity)) (sq_nonneg _)
    have hquad_le : ((2 * σ)⁻¹ + a (k + 1)) * ‖xStar - x (k + 1)‖ ^ 2 ≤ C₀ := by
      dsimp only [C₀]; linarith
    have hdelta_le : (δ / (2 * σ)) * ‖x (k + 1) - xStar‖ ^ 2 ≤ C₀ := by
      rw [norm_sub_rev]
      exact (mul_le_mul_of_nonneg_right (hcoeff_lb (k + 1)) (sq_nonneg _)).trans hquad_le
    have hsq_le : ‖x (k + 1) - xStar‖ ^ 2 ≤ C₀ / (δ / (2 * σ)) :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    exact Real.le_sqrt_of_sq_le hsq_le
  refine ⟨C, hC_nn, fun {u v} hu hv N ↦ ?_⟩
  have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  obtain ⟨_, _, hraw⟩ := alg1Op_ergodic_lagrangian_gap_le_of_bound hwc hg hg_conv hg_lsc
    hτ hσ hL ha_step halg hu hv N
  let P : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  have hpair : ∀ p ∈ P, ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 ≤ 4 * C ^ 2 := fun p _ ↦ by
    have htri : ‖x (p.1 + 1) - x (p.2 + 1)‖ ≤ 2 * C := by
      have hdist : ‖x (p.1 + 1) - x (p.2 + 1)‖ ≤
          ‖x (p.1 + 1) - xStar‖ + ‖x (p.2 + 1) - xStar‖ := by
        simpa [sub_sub_sub_cancel_right] using
          norm_sub_le (x (p.1 + 1) - xStar) (x (p.2 + 1) - xStar)
      linarith [hx_bound p.1, hx_bound p.2]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hsum_le : ∑ p ∈ P, ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 ≤ (P.card : ℝ) * (4 * C ^ 2) :=
    (Finset.sum_le_sum hpair).trans_eq (by simp [nsmul_eq_mul])
  have hcard : (P.card : ℝ) = (N : ℝ) * (N + 1 : ℝ) / 2 := by
    have hc : P.card = (N + 1) * N / 2 := by simpa [P] using card_range_lt_filter (N + 1)
    have hdiv : 2 ∣ (N + 1) * N := (Nat.even_mul_pred_self (N + 1)).two_dvd
    rw [hc, Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    norm_num; ring
  have hcoeff_nn : 0 ≤ ρ / (2 * ((N + 1 : ℝ)) ^ 2) := div_nonneg hρ (by positivity)
  have hbound : (ρ / (2 * ((N + 1 : ℝ)) ^ 2)) * ∑ p ∈ P, ‖x (p.1 + 1) - x (p.2 + 1)‖ ^ 2 ≤
      (ρ * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hsum_le hcoeff_nn).trans_eq ?_
    rw [hcard]; field_simp [hN1.ne']; ring
  exact hraw.trans (add_le_add le_rfl hbound)

/-- **Theorem 3.7 (paper's `2 * ρ * N / (N + 1) * C ^ 2` bound)**: immediate consequence of
`alg1Op_ergodic_lagrangian_gap_le` since `0 ≤ ρ * N / (N + 1) * C ^ 2`. -/
theorem alg1Op_ergodic_lagrangian_gap_paper_bound_le {ρ : ℝ} (hρ : 0 ≤ ρ) {f : X → EReal}
    {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ} {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X}
    {a : ℕ → ℝ} {xStar : X} {yStar : Y} (hwc : IsWeaklyConvex ρ f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}) (hg_lsc : LowerSemicontinuous g)
    (hsad : IsLagrangianSaddle f g L xStar yStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hL : τ * σ * ‖L‖ ^ 2 < 1)
    (ha_step : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n)
    (ha_pos : ∃ δ > 0, ∀ n : ℕ, δ ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : X} {v : Y}, f u ≠ ⊤ → TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤ →
        ∀ N : ℕ,
          let xAvg : X := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), x (n + 1)
          let yAvg : Y := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), y (n + 1)
          (lagrangian f g L xAvg v).toReal - (lagrangian f g L u yAvg).toReal ≤
            ((N + 1 : ℝ))⁻¹ *
              ((2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2) +
              (2 * ρ * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 := by
  obtain ⟨C, hC, hgap⟩ := alg1Op_ergodic_lagrangian_gap_le hρ hwc hg hg_conv hg_lsc hsad hτ hσ
    hL ha_step ha_pos halg
  refine ⟨C, hC, fun {u v} hu hv N ↦ ?_⟩
  have h := hgap hu hv N
  have hnn : 0 ≤ (ρ * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 := by positivity
  linarith [show (2 * ρ * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 =
    2 * ((ρ * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2) by ring]

/-- **Theorem 3.7 (nonzero-operator corollary)**: when `L ≠ 0`, the step-size inequality
`Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n` automatically bounds `1 + 2 * σ * a n` uniformly away
from `0`, so the ergodic primal-dual gap holds without any extra positivity hypothesis on `a`. -/
theorem alg1Op_ergodic_lagrangian_gap_paper_bound_le_of_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ)
    {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ} {x : ℕ → X} {y : ℕ → Y}
    {xBar : ℕ → X} {a : ℕ → ℝ} {xStar : X} {yStar : Y} (hwc : IsWeaklyConvex ρ f)
    (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}) (hg_lsc : LowerSemicontinuous g)
    (hsad : IsLagrangianSaddle f g L xStar yStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hL_ne : L ≠ 0) (hL : τ * σ * ‖L‖ ^ 2 < 1)
    (ha_step : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : X} {v : Y}, f u ≠ ⊤ → TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤ →
        ∀ N : ℕ,
          (lagrangian f g L
            (((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), x (n + 1)) v).toReal -
          (lagrangian f g L u
            (((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), y (n + 1))).toReal ≤
            ((N + 1 : ℝ))⁻¹ *
              ((2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2) +
              (2 * ρ * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 := by
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.2 hL_ne
  exact alg1Op_ergodic_lagrangian_gap_paper_bound_le hρ hwc hg hg_conv hg_lsc hsad hτ hσ hL
    ha_step ⟨Real.sqrt (σ * τ) * ‖L‖, by positivity, ha_step⟩ halg

end ErgodicRate

/-! ### Erratum counterexample and weakly convex non-vacuity witness -/

section CounterexampleAndWitness

private lemma fenchelConjugate_sq_real' (w : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) w =
      ((w ^ 2 / 4 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun y ↦ by
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (y - w / 2)]) ?_
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (w / 2) w
  rwa [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
    show w * (w / 2) - (w / 2) ^ 2 = w ^ 2 / 4 by ring] at h

private lemma convex_epigraph_sq_real' :
    Convex ℝ {p : ℝ × ℝ | ((p.1 ^ 2 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  nlinarith [sq_nonneg (p₁.1 - p₂.1), mul_nonneg ha hb,
    show a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 = a * b * (p₁.1 - p₂.1) ^ 2 by
      rw [show a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
        (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - (a * p₁.1 + b * p₂.1) ^ 2 by rw [hab, one_mul]]
      ring]

/-- **Counterexample to the swapped ergodic gap in Theorem 3.7**: on `X = Y = ℝ` with
`f(x) = x^2`, `g(y) = y^2`, `L = id`, `τ = σ = 1 / 2`, and the stationary trajectory
`(x_n, y_n) = (0, 0)`, all standing and local hypotheses of Theorem 3.7 hold with `ρ = 0`, yet at
`(u, v) = (2, 0)` for every `C : ℝ` and every `N > 1`, the swapped gap equals `4` while the
right-hand side equals `4 / (N + 1) < 4`. -/
theorem exists_alg1OpSeq_swapped_ergodic_gap_false :
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ ((y ^ 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    let x : ℕ → ℝ := fun _ ↦ 0
    let y : ℕ → ℝ := fun _ ↦ 0
    let xBar : ℕ → ℝ := fun _ ↦ 0
    let a : ℕ → ℝ := fun _ ↦ 0
    IsWeaklyConvex 0 f ∧ LowerSemicontinuous f ∧ TauCeti.IsProper g ∧
      Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous g ∧
      IsLagrangianSaddle f g L 0 0 ∧ 0 < τ ∧ 0 < σ ∧ τ * σ * ‖L‖ ^ 2 < 1 ∧
      (∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n) ∧
      IsAlg1OpSeq f g L τ σ x y xBar a ∧
      ∀ (C : ℝ) (N : ℕ), 1 < N →
        let xAvg : ℝ := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), x (n + 1)
        let yAvg : ℝ := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), y (n + 1)
        ((N + 1 : ℝ))⁻¹ * ((2 * τ)⁻¹ * ‖(0 : ℝ) - y 0‖ ^ 2 +
          ((2 * σ)⁻¹ + a 0) * ‖(2 : ℝ) - x 0‖ ^ 2) +
          (2 * (0 : ℝ) * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 <
        (lagrangian f g L 2 yAvg).toReal - (lagrangian f g L xAvg 0).toReal := by
  intro f g L τ σ x y xBar a
  have hL_norm : ‖L‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℝ)
  have hlsc_sq : LowerSemicontinuous (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  refine ⟨isWeaklyConvex_zero_iff_convex_epigraph.2 convex_epigraph_sq_real', hlsc_sq,
    TauCeti.isProper_coe _, convex_epigraph_sq_real', hlsc_sq, ?_,
    by norm_num [τ], by norm_num [σ], by simp only [L, hL_norm]; norm_num [τ, σ], ?_, ?_, ?_⟩
  · refine ⟨EReal.coe_ne_top _, by rw [fenchelConjugate_sq_real']; exact EReal.coe_ne_top _,
      fun u v ↦ ?_⟩
    simp only [lagrangian_apply, f, g, L, ContinuousLinearMap.id_apply, RCLike.inner_apply,
      conj_trivial, fenchelConjugate_sq_real']
    exact ⟨EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg v]),
      EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg u])⟩
  · refine ⟨1 / 2, by norm_num, fun _ ↦ ?_⟩
    have hsqrt : Real.sqrt (σ * τ) = 1 / 2 := by
      dsimp only [σ, τ]
      rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hsqrt, hL_norm]
    norm_num [σ, a]
  · refine ⟨rfl, fun _ ↦ by simp [xBar, x], fun _ ↦ isMinOn_univ_iff.2 fun z ↦ ?_,
      fun _ ↦ by norm_num [σ, a],
      fun _ ↦ mem_quadSubdifferential_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · simp only [g, y, xBar, L, ContinuousLinearMap.id_apply, smul_zero, sub_zero,
        fenchelConjugate_sq_real', zero_pow two_ne_zero, zero_div, Real.norm_eq_abs, sq_abs,
        mul_zero, EReal.coe_zero, add_zero, ← EReal.coe_add]
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      positivity
    · simp only [f, x, y, a, L, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        RCLike.inner_apply, conj_trivial, smul_zero, add_zero, sub_self, quadEval_zero,
        EReal.coe_zero]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg z]
  · intro C N hN
    dsimp only
    simp only [lagrangian_apply, f, g, L, x, y, a, τ, σ, Finset.sum_const_zero, smul_zero,
      ContinuousLinearMap.id_apply, inner_zero_right, EReal.coe_zero, add_zero,
      fenchelConjugate_sq_real', zero_pow two_ne_zero, zero_div, sub_zero,
      sub_self, norm_zero, mul_zero, zero_mul, Real.norm_eq_abs, sq_abs]
    have hN1 : (1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast (show 1 < N + 1 by omega)
    norm_num
    exact inv_lt_one_of_one_lt₀ hN1

/-- **Non-vacuity witness for Theorem 3.7 on a nonconvex `2`-weakly convex objective**: on
`X = Y = ℝ` with `f(x) = x^4 - x^2` (`2`-weakly convex, nonconvex), `g(y) = y^2`, `L = 0`,
`τ = σ = 1 / 4`, and `x n = 1 / √2`, `y n = 0`, `a n = 1`, all hypotheses of Theorem 3.7 hold
jointly with `ρ = 2 > 0`, and `alg1Op_ergodic_lagrangian_gap_paper_bound_le` yields a uniform
constant `C ≥ 0` bounding the ergodic primal-dual gap for all `u`, `v`, and `N`. -/
theorem exists_alg1OpSeq_weaklyConvex_ergodic_witness :
    let f : ℝ → EReal := fun x ↦ ((x ^ 4 - x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ ((y ^ 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := 0
    let τ : ℝ := 1 / 4
    let σ : ℝ := 1 / 4
    let xStar : ℝ := (Real.sqrt 2)⁻¹
    let x : ℕ → ℝ := fun _ ↦ xStar
    let y : ℕ → ℝ := fun _ ↦ 0
    let xBar : ℕ → ℝ := fun _ ↦ xStar
    let a : ℕ → ℝ := fun _ ↦ 1
    IsWeaklyConvex 2 f ∧ ¬ Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous g ∧ IsLagrangianSaddle f g L xStar 0 ∧
      0 < τ ∧ 0 < σ ∧ τ * σ * ‖L‖ ^ 2 < 1 ∧
      (∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n) ∧
      (∃ δ > 0, ∀ n : ℕ, δ ≤ 1 + 2 * σ * a n) ∧
      IsAlg1OpSeq f g L τ σ x y xBar a ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (u v : ℝ) (N : ℕ),
          let xAvg : ℝ := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), x (n + 1)
          let yAvg : ℝ := ((N + 1 : ℝ))⁻¹ • ∑ n ∈ Finset.range (N + 1), y (n + 1)
          (lagrangian f g L xAvg v).toReal - (lagrangian f g L u yAvg).toReal ≤
            ((N + 1 : ℝ))⁻¹ * ((2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2) +
              (2 * (2 : ℝ) * (N : ℝ) / (N + 1 : ℝ)) * C ^ 2 := by
  intro f g L τ σ xStar x y xBar a
  have hsq2 : xStar ^ 2 = 1 / 2 := by
    dsimp only [xStar]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hf_min : ∀ z : ℝ, -1 / 4 ≤ z ^ 4 - z ^ 2 := fun z ↦ by
    nlinarith [sq_nonneg (z ^ 2 - 1 / 2)]
  have hwc : IsWeaklyConvex 2 f := by
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht12
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, f, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs] at hp₁ hp₂ ⊢
    have hpow4 : (t₁ * p₁.1 + t₂ * p₂.1) ^ 4 ≤ t₁ * p₁.1 ^ 4 + t₂ * p₂.1 ^ 4 := by
      have hid : (t₁ + t₂) ^ 3 * (t₁ * p₁.1 ^ 4 + t₂ * p₂.1 ^ 4) -
          (t₁ * p₁.1 + t₂ * p₂.1) ^ 4 =
          t₁ * t₂ * (p₁.1 - p₂.1) ^ 2 *
            ((t₁ ^ 2 + 3 * t₁ * t₂ + t₂ ^ 2) * (p₁.1 + p₂.1) ^ 2 +
              2 * t₁ ^ 2 * p₁.1 ^ 2 + 2 * t₂ ^ 2 * p₂.1 ^ 2) := by ring
      rw [ht12, one_pow, one_mul] at hid
      have hquad_nn : 0 ≤ (t₁ ^ 2 + 3 * t₁ * t₂ + t₂ ^ 2) * (p₁.1 + p₂.1) ^ 2 +
          2 * t₁ ^ 2 * p₁.1 ^ 2 + 2 * t₂ ^ 2 * p₂.1 ^ 2 := by positivity
      linarith [mul_nonneg (mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (p₁.1 - p₂.1))) hquad_nn]
    have h1' : p₁.1 ^ 4 ≤ p₁.2 := by linarith
    have h2' : p₂.1 ^ 4 ≤ p₂.2 := by linarith
    have hbound : t₁ * p₁.1 ^ 4 + t₂ * p₂.1 ^ 4 ≤ t₁ * p₁.2 + t₂ * p₂.2 :=
      add_le_add (mul_le_mul_of_nonneg_left h1' ht₁) (mul_le_mul_of_nonneg_left h2' ht₂)
    linarith
  have hnot_conv : ¬ Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := fun hc ↦ by
    have hmid := hc (x := (xStar, (-1 / 4 : ℝ))) (by
        simp only [mem_ofPred_eq, f, EReal.coe_le_coe_iff]; linarith [show xStar ^ 4 = 1 / 4 by
          rw [show xStar ^ 4 = (xStar ^ 2) ^ 2 by ring, hsq2]; norm_num, hsq2])
      (y := (-xStar, (-1 / 4 : ℝ))) (by
        simp only [mem_ofPred_eq, f, EReal.coe_le_coe_iff, even_two.neg_pow,
          (by decide : Even 4).neg_pow]; linarith [show xStar ^ 4 = 1 / 4 by
          rw [show xStar ^ 4 = (xStar ^ 2) ^ 2 by ring, hsq2]; norm_num, hsq2])
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, f,
      EReal.coe_le_coe_iff] at hmid
    norm_num at hmid
  have hsad : IsLagrangianSaddle f g L xStar 0 := by
    refine ⟨EReal.coe_ne_top _, by rw [fenchelConjugate_sq_real']; exact EReal.coe_ne_top _,
      fun u v ↦ ?_⟩
    simp only [lagrangian_apply, f, g, L, zero_apply, inner_zero_left, EReal.coe_zero, add_zero,
      fenchelConjugate_sq_real', zero_pow two_ne_zero, zero_div, sub_zero]
    have hxStar_val : xStar ^ 4 - xStar ^ 2 = -1 / 4 := by
      rw [show xStar ^ 4 = (xStar ^ 2) ^ 2 by ring, hsq2]; norm_num
    exact ⟨by rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith [sq_nonneg v],
      EReal.coe_le_coe_iff.2 (by linarith [hf_min u])⟩
  have ha_step : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n :=
    fun _ ↦ by norm_num [L, σ, a]
  have ha_pos : ∃ δ > 0, ∀ n : ℕ, δ ≤ 1 + 2 * σ * a n :=
    ⟨1, by norm_num, fun _ ↦ by norm_num [σ, a]⟩
  have halg : IsAlg1OpSeq f g L τ σ x y xBar a := by
    refine ⟨rfl, fun _ ↦ by simp [xBar, x]; ring, fun _ ↦ isMinOn_univ_iff.2 fun z ↦ ?_,
      fun _ ↦ by norm_num [σ, a],
      fun _ ↦ mem_quadSubdifferential_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · simp only [g, y, xBar, L, zero_apply, smul_zero, sub_zero, fenchelConjugate_sq_real',
        zero_pow two_ne_zero, zero_div, Real.norm_eq_abs, sq_abs, mul_zero, EReal.coe_zero,
        add_zero, ← EReal.coe_add]
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      positivity
    · simp only [f, x, y, a, L, map_zero, inner_zero_left, EReal.coe_zero, add_zero, sub_self,
        quadEval_zero]
      have hxStar_val : xStar ^ 4 - xStar ^ 2 = -1 / 4 := by
        rw [show xStar ^ 4 = (xStar ^ 2) ^ 2 by ring, hsq2]; norm_num
      exact EReal.coe_le_coe_iff.2 (by linarith [hf_min z])
  obtain ⟨C, hC, hgap⟩ := alg1Op_ergodic_lagrangian_gap_paper_bound_le (by norm_num) hwc
    (TauCeti.isProper_coe _) convex_epigraph_sq_real'
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous hsad
    (by norm_num [τ]) (by norm_num [σ]) (by norm_num [L]) ha_step ha_pos halg
  exact ⟨hwc, hnot_conv, TauCeti.isProper_coe _, convex_epigraph_sq_real',
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous, hsad,
    by norm_num [τ], by norm_num [σ], by norm_num [L], ha_step, ha_pos, halg, C, hC,
    fun u v N ↦
      hgap (EReal.coe_ne_top _) (by rw [fenchelConjugate_sq_real']; exact EReal.coe_ne_top _) N⟩

end CounterexampleAndWitness

end Papers.arxiv_2601_07076

end
