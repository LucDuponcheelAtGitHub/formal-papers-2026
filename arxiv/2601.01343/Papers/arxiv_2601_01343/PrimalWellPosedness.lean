module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2601_01343.ProblemAndConvexity

import PaperLib.Analysis.Sobolev.WkpReflexive

/-!
# Strong Convexity, Coercivity, Primal Well-Posedness, and Euler–Lagrange Stability

Establishes strong convexity, norm coercivity, unique minimization on both `clampedSet` and
`feasibleSet`, weak Euler–Lagrange equivalence, Lipschitz stability, and quadratic growth for
`VariationalBaseline` in `arXiv:2601.01343v3`:

- Strong and strict convexity on `clampedSet P.hab P.bc` (`strongConvexOn_clampedQuadratic`,
  `strictConvexOn_primalObj_clampedSet`).
- Norm coercivity on `clampedSet` and `feasibleSet` (`isNormCoerciveOn_clampedQuadratic_clampedSet`,
  `isNormCoerciveOn_primalObj_feasibleSet`).
- Existence and uniqueness of `clampedQuadraticMin ℓ` for every `ℓ ∈ L²(a, b)`, its weak
  Euler–Lagrange characterization `isMinOn_clampedQuadratic_iff_euler`, and `L²`/`H²` Lipschitz
  stability with exact constant `(2 * α₀)⁻¹ * ((b - a) / π) ^ 4`.
- Existence, uniqueness, and quadratic growth of the primal minimizer `primalMinimizer` on
  `P.feasibleSet`.

## Main declarations

* `Papers.arxiv_2601_01343.VariationalBaseline.clampedQuadraticMin`: unique minimizer of the
  unconstrained clamped quadratic subproblem.
* `Papers.arxiv_2601_01343.VariationalBaseline.isMinOn_clampedQuadratic_iff_euler`,
  `Papers.arxiv_2601_01343.VariationalBaseline.eq_clampedQuadraticMin_of_euler`: weak
  Euler–Lagrange characterization.
* `Papers.arxiv_2601_01343.VariationalBaseline.norm_h2ValL_clampedQuadraticMin_sub_le`,
  `Papers.arxiv_2601_01343.VariationalBaseline.norm_clampedQuadraticMin_sub_le`: Lipschitz
  stability.
* `Papers.arxiv_2601_01343.VariationalBaseline.existsUnique_primalMinimizer`,
  `Papers.arxiv_2601_01343.VariationalBaseline.primalMinimizer`,
  `Papers.arxiv_2601_01343.VariationalBaseline.quadratic_growth_primalObj_feasibleSet`: primal
  well-posedness and quadratic growth.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Section 2.3 (lines 228–253): well-posedness of iterations and primal problem `(\ref{std})`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

namespace VariationalBaseline

section WellPosedness

variable {a b : ℝ} (P : VariationalBaseline a b)

/-- Strong convexity of `P.clampedQuadratic ℓ` on `clampedSet P.hab P.bc` with parameter
`2 * P.α₀ * wirtingerCoercivityConst a b > 0`. -/
theorem strongConvexOn_clampedQuadratic_clampedSet (ℓ : L2Interval a b) :
    StrongConvexOn (clampedSet P.hab P.bc) (2 * P.α₀ * wirtingerCoercivityConst a b)
      (P.clampedQuadratic ℓ) := by
  refine ⟨convex_clampedSet P.hab P.bc, fun g₁ hg₁ g₂ hg₂ s t hs ht hst ↦ ?_⟩
  have ht_eq : t = 1 - s := by linarith
  subst ht_eq
  have hid := P.clampedQuadratic_convex_comb ℓ g₁ g₂ s
  have hw0 : h2ClampedTraceL P.hab (g₁ - g₂) = ((0, 0), (0, 0)) := by
    rw [mem_clampedSet_iff] at hg₁ hg₂
    rw [map_sub, hg₁, hg₂, sub_self]
    rfl
  have hcoerc := wirtinger_mul_norm_sq_le_h2D2L_sq P.hab hw0
  have hlo := (P.curvatureBilin_bounds (g₁ - g₂)).1
  have hstep : P.α₀ * wirtingerCoercivityConst a b * ‖g₁ - g₂‖ ^ 2 ≤
      P.curvatureBilin (g₁ - g₂) (g₁ - g₂) := by
    have h := mul_le_mul_of_nonneg_left hcoerc P.hα₀.le
    linarith
  have hmul : s * (1 - s) * (P.α₀ * wirtingerCoercivityConst a b * ‖g₁ - g₂‖ ^ 2) ≤
      s * (1 - s) * P.curvatureBilin (g₁ - g₂) (g₁ - g₂) :=
    mul_le_mul_of_nonneg_left hstep (mul_nonneg hs ht)
  simp only [smul_eq_mul]
  linarith

/-- Strong convexity of `P.primalObj` on `clampedSet P.hab P.bc`. -/
theorem strongConvexOn_primalObj_clampedSet :
    StrongConvexOn (clampedSet P.hab P.bc) (2 * P.α₀ * wirtingerCoercivityConst a b)
      P.primalObj :=
  P.strongConvexOn_clampedQuadratic_clampedSet P.β

/-- Strict convexity of `P.clampedQuadratic ℓ` on `clampedSet P.hab P.bc`. -/
theorem strictConvexOn_clampedQuadratic_clampedSet (ℓ : L2Interval a b) :
    StrictConvexOn ℝ (clampedSet P.hab P.bc) (P.clampedQuadratic ℓ) := by
  have hτ : 0 < 2 * P.α₀ * wirtingerCoercivityConst a b :=
    mul_pos (mul_pos two_pos P.hα₀) (wirtingerCoercivityConst_pos a b)
  exact (P.strongConvexOn_clampedQuadratic_clampedSet ℓ).strictConvexOn hτ

/-- Strict convexity of `P.primalObj` on `clampedSet P.hab P.bc`. -/
theorem strictConvexOn_primalObj_clampedSet :
    StrictConvexOn ℝ (clampedSet P.hab P.bc) P.primalObj :=
  P.strictConvexOn_clampedQuadratic_clampedSet P.β

/-- Lower quadratic bound for `P.clampedQuadratic ℓ` on `clampedSet P.hab P.bc`. -/
theorem norm_coercivity_lower_bound_clampedQuadratic (ℓ : L2Interval a b) :
    ∃ A B : ℝ, 0 < A ∧ ∀ g ∈ clampedSet P.hab P.bc,
      A * ‖g‖ ^ 2 - B ≤ P.clampedQuadratic ℓ g := by
  set τ : ℝ := P.α₀ * wirtingerCoercivityConst a b
  have hτ : 0 < τ := mul_pos P.hα₀ (wirtingerCoercivityConst_pos a b)
  set L : ℝ := ‖ℓ‖ * ‖h2ValL a b‖
  set C_lin : ℝ := P.curvatureBilin P.g0 P.g0 + (τ / 2) * ‖P.g0‖ ^ 2 + 2 * L ^ 2 / τ
  refine ⟨τ / 8, C_lin, by positivity, fun g hg ↦ ?_⟩
  rw [mem_clampedSet_iff] at hg
  have hw0 : h2ClampedTraceL P.hab (g - P.g0) = ((0, 0), (0, 0)) := by
    rw [map_sub, hg, P.g0_trace, sub_self]
    rfl
  have hcoerc := wirtinger_mul_norm_sq_le_h2D2L_sq P.hab hw0
  have hlo := (P.curvatureBilin_bounds (g - P.g0)).1
  have hdiff_curv : τ * ‖g - P.g0‖ ^ 2 ≤ P.curvatureBilin (g - P.g0) (g - P.g0) := by
    have hmul := mul_le_mul_of_nonneg_left hcoerc P.hα₀.le
    have hassoc :
        P.α₀ * (wirtingerCoercivityConst a b * ‖g - P.g0‖ ^ 2) = τ * ‖g - P.g0‖ ^ 2 := by
      dsimp only [τ]
      ring
    linarith
  have htri : ‖g‖ ≤ ‖g - P.g0‖ + ‖P.g0‖ := by
    simpa [sub_add_cancel] using norm_add_le (g - P.g0) P.g0
  have hsq_g : ‖g‖ ^ 2 ≤ 2 * ‖g - P.g0‖ ^ 2 + 2 * ‖P.g0‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg g) htri 2
    nlinarith [sq_nonneg (‖g - P.g0‖ - ‖P.g0‖)]
  have hcurv_gg : P.curvatureBilin (g - P.g0) (g - P.g0) ≤
      2 * P.curvatureBilin g g + 2 * P.curvatureBilin P.g0 P.g0 := by
    have hexp :
        P.curvatureBilin (g - P.g0) (g - P.g0) + P.curvatureBilin (g + P.g0) (g + P.g0) =
          2 * P.curvatureBilin g g + 2 * P.curvatureBilin P.g0 P.g0 := by
      simp only [P.curvatureBilin_sub_left, P.curvatureBilin_sub_right,
        P.curvatureBilin_add_left, P.curvatureBilin_add_right, P.curvatureBilin_symm P.g0 g]
      ring
    linarith [P.curvatureBilin_nonneg (g + P.g0)]
  have hbilin_g : (τ / 4) * ‖g‖ ^ 2 - (P.curvatureBilin P.g0 P.g0 + (τ / 2) * ‖P.g0‖ ^ 2) ≤
      P.curvatureBilin g g := by
    nlinarith
  have hlin_bd : ⟪ℓ, h2ValL a b g⟫ ≤ L * ‖g‖ := by
    calc ⟪ℓ, h2ValL a b g⟫ ≤ |⟪ℓ, h2ValL a b g⟫| := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖h2ValL a b g‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ℓ‖ * (‖h2ValL a b‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left ((h2ValL a b).le_opNorm g) (norm_nonneg _)
      _ = L * ‖g‖ := by ring
  have hyoung : L * ‖g‖ ≤ (τ / 8) * ‖g‖ ^ 2 + 2 * L ^ 2 / τ := by
    have hsq_nonneg : 0 ≤ (τ / 8) * (‖g‖ - 4 * L / τ) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hid : (τ / 8) * (‖g‖ - 4 * L / τ) ^ 2 =
        (τ / 8) * ‖g‖ ^ 2 - L * ‖g‖ + 2 * L ^ 2 / τ := by
      field_simp [hτ.ne']
      ring
    linarith
  rw [clampedQuadratic_def]
  dsimp only [C_lin]
  linarith

/-- Norm coercivity of `P.clampedQuadratic ℓ` on `clampedSet P.hab P.bc`. -/
theorem isNormCoerciveOn_clampedQuadratic_clampedSet (ℓ : L2Interval a b) :
    TauCeti.IsNormCoerciveOn (fun g ↦ (P.clampedQuadratic ℓ g : EReal))
      (clampedSet P.hab P.bc) := by
  obtain ⟨A, B, hA, hbd⟩ := P.norm_coercivity_lower_bound_clampedQuadratic ℓ
  refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (β := B) hA (by norm_num : (1 : ℝ) ≤ 2)
    fun g hg ↦ ?_
  rw [EReal.coe_le_coe_iff]
  simpa only [Real.rpow_two] using hbd g hg

/-- Norm coercivity of `P.primalObj` on `P.feasibleSet`. -/
theorem isNormCoerciveOn_primalObj_feasibleSet :
    TauCeti.IsNormCoerciveOn (fun g ↦ (P.primalObj g : EReal)) P.feasibleSet := by
  rw [TauCeti.isNormCoerciveOn_iff]
  intro t
  have hsub := TauCeti.isNormCoerciveOn_iff.mp
    (P.isNormCoerciveOn_clampedQuadratic_clampedSet P.β) t
  exact hsub.subset fun g hg ↦ ⟨hg.1.1, hg.2⟩

private lemma h2Interval_surjective_inclusionInDoubleDual :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (H2Interval a b)) :=
  TauCeti.Wkp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num) 2

/-- Existence and uniqueness of the minimizer of `P.clampedQuadratic ℓ` on `clampedSet P.hab P.bc`
via Tonelli's direct method on the reflexive Sobolev space `H²(a, b)`. -/
theorem existsUnique_clampedQuadratic_minimizer (ℓ : L2Interval a b) :
    ∃! g : H2Interval a b, g ∈ clampedSet P.hab P.bc ∧
      IsMinOn (P.clampedQuadratic ℓ) (clampedSet P.hab P.bc) g :=
  TauCeti.existsUnique_isMinOn_of_strictConvexOn
    h2Interval_surjective_inclusionInDoubleDual
    ⟨P.g0, P.g0_trace⟩
    (isClosed_clampedSet P.hab P.bc)
    (P.strictConvexOn_clampedQuadratic_clampedSet ℓ)
    ((P.continuous_clampedQuadratic ℓ).lowerSemicontinuous.lowerSemicontinuousOn
      (clampedSet P.hab P.bc))
    (Or.inr (P.isNormCoerciveOn_clampedQuadratic_clampedSet ℓ))

/-- Canonical unique minimizer `g(ℓ) ∈ clampedSet P.hab P.bc` of `P.clampedQuadratic ℓ`. -/
def clampedQuadraticMin (ℓ : L2Interval a b) : H2Interval a b :=
  (P.existsUnique_clampedQuadratic_minimizer ℓ).choose

/-- `P.clampedQuadraticMin ℓ` satisfies the clamped boundary conditions `P.bc`. -/
theorem clampedQuadraticMin_mem_clampedSet (ℓ : L2Interval a b) :
    P.clampedQuadraticMin ℓ ∈ clampedSet P.hab P.bc :=
  (P.existsUnique_clampedQuadratic_minimizer ℓ).choose_spec.1.1

/-- `P.clampedQuadraticMin ℓ` minimizes `P.clampedQuadratic ℓ` over `clampedSet P.hab P.bc`. -/
theorem isMinOn_clampedQuadraticMin (ℓ : L2Interval a b) :
    IsMinOn (P.clampedQuadratic ℓ) (clampedSet P.hab P.bc) (P.clampedQuadraticMin ℓ) :=
  (P.existsUnique_clampedQuadratic_minimizer ℓ).choose_spec.1.2

/-- Exact quadratic expansion along a zero-trace perturbation `v ∈ H²₀(a, b)`. -/
theorem clampedQuadratic_add_smul_sub (ℓ : L2Interval a b) (g v : H2Interval a b) (t : ℝ) :
    P.clampedQuadratic ℓ (g + t • v) - P.clampedQuadratic ℓ g =
      t * (2 * P.curvatureBilin g v - ⟪ℓ, h2ValL a b v⟫) + t ^ 2 * P.curvatureBilin v v := by
  simp only [clampedQuadratic_def]
  have hcurv : P.curvatureBilin (g + t • v) (g + t • v) =
      P.curvatureBilin g g + 2 * t * P.curvatureBilin g v + t ^ 2 * P.curvatureBilin v v := by
    simp only [P.curvatureBilin_add_left, P.curvatureBilin_add_right,
      P.curvatureBilin_smul_left, P.curvatureBilin_smul_right, P.curvatureBilin_symm v g]
    ring
  have hlin : ⟪ℓ, h2ValL a b (g + t • v)⟫ = ⟪ℓ, h2ValL a b g⟫ + t * ⟪ℓ, h2ValL a b v⟫ := by
    rw [map_add, map_smul, inner_add_right, real_inner_smul_right]
  rw [hcurv, hlin]
  ring

/-- Weak Euler–Lagrange equation characterizing `IsMinOn (P.clampedQuadratic ℓ)` on
`clampedSet P.hab P.bc`. -/
theorem isMinOn_clampedQuadratic_iff_euler (ℓ : L2Interval a b) {g : H2Interval a b}
    (hg : g ∈ clampedSet P.hab P.bc) :
    IsMinOn (P.clampedQuadratic ℓ) (clampedSet P.hab P.bc) g ↔
      ∀ v ∈ clampedSet P.hab ((0, 0), (0, 0)),
        2 * P.curvatureBilin g v = ⟪ℓ, h2ValL a b v⟫ := by
  rw [mem_clampedSet_iff] at hg
  rw [isMinOn_iff]
  refine ⟨fun hmin v hv ↦ ?_, fun heuler h hh ↦ ?_⟩
  · rw [mem_clampedSet_iff] at hv
    set r : ℝ := 2 * P.curvatureBilin g v - ⟪ℓ, h2ValL a b v⟫
    set q : ℝ := P.curvatureBilin v v
    have hq : 0 ≤ q := P.curvatureBilin_nonneg v
    set s : ℝ := (2 * (q + 1))⁻¹
    have hs : 0 < s := by positivity
    have hs1 : 0 < 1 - s * q := by
      have hsq : s * q = q / (2 * (q + 1)) := by rw [inv_mul_eq_div]
      have hlt : q / (2 * (q + 1)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      linarith
    set t : ℝ := -s * r
    have hmem : g + t • v ∈ clampedSet P.hab P.bc := by
      rw [mem_clampedSet_iff, map_add, map_smul, hg, hv]
      ext <;> simp
    have hge : 0 ≤ P.clampedQuadratic ℓ (g + t • v) - P.clampedQuadratic ℓ g :=
      sub_nonneg.2 (hmin _ hmem)
    rw [P.clampedQuadratic_add_smul_sub ℓ g v t] at hge
    have hid : t * r + t ^ 2 * q = -(s * (1 - s * q)) * r ^ 2 := by
      dsimp only [t]
      ring
    rw [hid] at hge
    have hprod : 0 < s * (1 - s * q) := mul_pos hs hs1
    have hr2 : r ^ 2 ≤ 0 := by nlinarith
    have hr0 : r = 0 := sq_eq_zero_iff.1 (le_antisymm hr2 (sq_nonneg r))
    exact sub_eq_zero.1 hr0
  · rw [mem_clampedSet_iff] at hh
    set v : H2Interval a b := h - g
    have hv : v ∈ clampedSet P.hab ((0, 0), (0, 0)) := by
      rw [mem_clampedSet_iff, map_sub, hh, hg, sub_self]
      rfl
    have hh_eq : h = g + (1 : ℝ) • v := by simp [v]
    have hdiff : P.clampedQuadratic ℓ h - P.clampedQuadratic ℓ g =
        P.curvatureBilin (h - g) (h - g) := by
      conv_lhs => rw [hh_eq]
      rw [P.clampedQuadratic_add_smul_sub, one_mul, one_pow, one_mul, heuler v hv, sub_self,
        zero_add]
    have hnn : 0 ≤ P.curvatureBilin (h - g) (h - g) := P.curvatureBilin_nonneg _
    linarith

/-- Uniqueness criterion: any `g ∈ clampedSet P.hab P.bc` solving the weak Euler–Lagrange equation
equals `P.clampedQuadraticMin ℓ`. -/
theorem eq_clampedQuadraticMin_of_euler (ℓ : L2Interval a b) {g : H2Interval a b}
    (hg : g ∈ clampedSet P.hab P.bc)
    (heuler : ∀ v ∈ clampedSet P.hab ((0, 0), (0, 0)),
      2 * P.curvatureBilin g v = ⟪ℓ, h2ValL a b v⟫) :
    g = P.clampedQuadraticMin ℓ := by
  have hmin : IsMinOn (P.clampedQuadratic ℓ) (clampedSet P.hab P.bc) g :=
    (P.isMinOn_clampedQuadratic_iff_euler ℓ hg).2 heuler
  exact (P.existsUnique_clampedQuadratic_minimizer ℓ).unique
    ⟨hg, hmin⟩ ⟨P.clampedQuadraticMin_mem_clampedSet ℓ, P.isMinOn_clampedQuadraticMin ℓ⟩

private lemma clampedQuadraticMin_sub_mem_zero (ℓ₁ ℓ₂ : L2Interval a b) :
    P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂ ∈ clampedSet P.hab ((0, 0), (0, 0)) := by
  have h1 := mem_clampedSet_iff _ _ |>.mp (P.clampedQuadraticMin_mem_clampedSet ℓ₁)
  have h2 := mem_clampedSet_iff _ _ |>.mp (P.clampedQuadraticMin_mem_clampedSet ℓ₂)
  rw [mem_clampedSet_iff, map_sub, h1, h2, sub_self]
  rfl

/-- Exact quadratic identity for `P.clampedQuadratic ℓ` above its minimum on `clampedSet`. -/
theorem clampedQuadratic_sub_min_eq (ℓ : L2Interval a b) {h : H2Interval a b}
    (hh : h ∈ clampedSet P.hab P.bc) :
    P.clampedQuadratic ℓ h - P.clampedQuadratic ℓ (P.clampedQuadraticMin ℓ) =
      P.curvatureBilin (h - P.clampedQuadraticMin ℓ) (h - P.clampedQuadraticMin ℓ) := by
  set g := P.clampedQuadraticMin ℓ
  set v := h - g
  have hh' := mem_clampedSet_iff _ _ |>.mp hh
  have hg' := mem_clampedSet_iff _ _ |>.mp (P.clampedQuadraticMin_mem_clampedSet ℓ)
  have hv : v ∈ clampedSet P.hab ((0, 0), (0, 0)) := by
    rw [mem_clampedSet_iff, map_sub, hh', hg', sub_self]
    rfl
  have heuler := (P.isMinOn_clampedQuadratic_iff_euler ℓ
    (P.clampedQuadraticMin_mem_clampedSet ℓ)).1 (P.isMinOn_clampedQuadraticMin ℓ) v hv
  have hh_eq : h = g + (1 : ℝ) • v := by simp [v]
  conv_lhs => rw [hh_eq]
  rw [P.clampedQuadratic_add_smul_sub, one_mul, one_pow, one_mul, heuler, sub_self, zero_add]

/-- Exact bilinear variation identity between two clamped quadratic minimizers
`g₁ = clampedQuadraticMin ℓ₁` and `g₂ = clampedQuadraticMin ℓ₂`. -/
theorem two_mul_curvatureBilin_clampedQuadraticMin_sub (ℓ₁ ℓ₂ : L2Interval a b) :
    2 * P.curvatureBilin (P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂)
        (P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂) =
      ⟪ℓ₁ - ℓ₂, h2ValL a b (P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂)⟫ := by
  have hv := P.clampedQuadraticMin_sub_mem_zero ℓ₁ ℓ₂
  have h1 := (P.isMinOn_clampedQuadratic_iff_euler ℓ₁
    (P.clampedQuadraticMin_mem_clampedSet ℓ₁)).1 (P.isMinOn_clampedQuadraticMin ℓ₁) _ hv
  have h2 := (P.isMinOn_clampedQuadratic_iff_euler ℓ₂
    (P.clampedQuadraticMin_mem_clampedSet ℓ₂)).1 (P.isMinOn_clampedQuadraticMin ℓ₂) _ hv
  rw [P.curvatureBilin_sub_left, P.curvatureBilin_sub_right, P.curvatureBilin_sub_right,
    P.curvatureBilin_symm (P.clampedQuadraticMin ℓ₂) (P.clampedQuadraticMin ℓ₁),
    inner_sub_left]
  rw [P.curvatureBilin_sub_right] at h1 h2
  rw [P.curvatureBilin_symm (P.clampedQuadraticMin ℓ₂) (P.clampedQuadraticMin ℓ₁)] at h2
  linarith

/-- Quantitative Lipschitz stability of `(clampedQuadraticMin ℓ)''` in `ℓ ∈ L²(a, b)`. -/
theorem norm_h2D2L_clampedQuadraticMin_sub_le (ℓ₁ ℓ₂ : L2Interval a b) :
    ‖h2D2L a b (P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂)‖ ≤
      (2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 2 * ‖ℓ₁ - ℓ₂‖ := by
  set d := P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂
  have hd0 := mem_clampedSet_iff _ _ |>.mp (P.clampedQuadraticMin_sub_mem_zero ℓ₁ ℓ₂)
  have hwirt := norm_h2ValL_le_wirtinger P.hab hd0
  have hid := P.two_mul_curvatureBilin_clampedQuadraticMin_sub ℓ₁ ℓ₂
  have hlo := (P.curvatureBilin_bounds d).1
  have hcs : ⟪ℓ₁ - ℓ₂, h2ValL a b d⟫ ≤ ‖ℓ₁ - ℓ₂‖ * ‖h2ValL a b d‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hrhs : ‖ℓ₁ - ℓ₂‖ * ‖h2ValL a b d‖ ≤
      ‖ℓ₁ - ℓ₂‖ * (((b - a) / Real.pi) ^ 2 * ‖h2D2L a b d‖) :=
    mul_le_mul_of_nonneg_left hwirt (norm_nonneg _)
  have hsq_le : 2 * P.α₀ * ‖h2D2L a b d‖ ^ 2 ≤
      ‖ℓ₁ - ℓ₂‖ * ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b d‖ := by
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (h2D2L a b d)) with hd_zero | hd_pos
  · rw [← hd_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (by linarith [P.hα₀])) (sq_nonneg _))
      (norm_nonneg _)
  · have hmul : (2 * P.α₀ * ‖h2D2L a b d‖) * ‖h2D2L a b d‖ ≤
        (‖ℓ₁ - ℓ₂‖ * ((b - a) / Real.pi) ^ 2) * ‖h2D2L a b d‖ := by
      linarith
    have hdiv := le_of_mul_le_mul_right hmul hd_pos
    have h2α : 0 < 2 * P.α₀ := mul_pos two_pos P.hα₀
    calc ‖h2D2L a b d‖ ≤ (2 * P.α₀)⁻¹ * (‖ℓ₁ - ℓ₂‖ * ((b - a) / Real.pi) ^ 2) :=
          le_inv_mul_iff₀ h2α |>.2 (by linarith)
      _ = (2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 2 * ‖ℓ₁ - ℓ₂‖ := by ring

/-- Quantitative `L²` Lipschitz stability of `h2ValL (clampedQuadraticMin ℓ)` with exact constant
`(2 * P.α₀)⁻¹ * ((b - a) / π) ^ 4`. -/
theorem norm_h2ValL_clampedQuadraticMin_sub_le (ℓ₁ ℓ₂ : L2Interval a b) :
    ‖h2ValL a b (P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂)‖ ≤
      (2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4 * ‖ℓ₁ - ℓ₂‖ := by
  set d := P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂
  have hd0 := mem_clampedSet_iff _ _ |>.mp (P.clampedQuadraticMin_sub_mem_zero ℓ₁ ℓ₂)
  have hwirt := norm_h2ValL_le_wirtinger P.hab hd0
  have hd2 := P.norm_h2D2L_clampedQuadraticMin_sub_le ℓ₁ ℓ₂
  calc ‖h2ValL a b d‖ ≤ ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b d‖ := hwirt
    _ ≤ ((b - a) / Real.pi) ^ 2 * ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 2 * ‖ℓ₁ - ℓ₂‖) :=
        mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
    _ = (2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4 * ‖ℓ₁ - ℓ₂‖ := by ring

/-- Full `H²(a, b)` Lipschitz continuity of `ℓ ↦ clampedQuadraticMin ℓ`. -/
theorem norm_clampedQuadraticMin_sub_le (ℓ₁ ℓ₂ : L2Interval a b) :
    ‖P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂‖ ≤
      (Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * (2 * P.α₀)⁻¹ *
        ((b - a) / Real.pi) ^ 2) * ‖ℓ₁ - ℓ₂‖ := by
  set d := P.clampedQuadraticMin ℓ₁ - P.clampedQuadraticMin ℓ₂
  have hd0 := mem_clampedSet_iff _ _ |>.mp (P.clampedQuadraticMin_sub_mem_zero ℓ₁ ℓ₂)
  have hnorm_sq := norm_sq_le_wirtinger_mul_h2D2L_sq P.hab hd0
  have hc_pos : 0 < (wirtingerCoercivityConst a b)⁻¹ :=
    inv_pos.2 (wirtingerCoercivityConst_pos a b)
  have hsqrt : ‖d‖ ≤ Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * ‖h2D2L a b d‖ := by
    have h1 := Real.sqrt_le_sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg d), Real.sqrt_mul hc_pos.le,
      Real.sqrt_sq (norm_nonneg (h2D2L a b d))] at h1
    exact h1
  calc ‖d‖ ≤ Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * ‖h2D2L a b d‖ := hsqrt
    _ ≤ Real.sqrt (wirtingerCoercivityConst a b)⁻¹ *
          ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 2 * ‖ℓ₁ - ℓ₂‖) :=
        mul_le_mul_of_nonneg_left (P.norm_h2D2L_clampedQuadraticMin_sub_le ℓ₁ ℓ₂)
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * (2 * P.α₀)⁻¹ *
          ((b - a) / Real.pi) ^ 2) * ‖ℓ₁ - ℓ₂‖ := by ring

/-- Existence and uniqueness of the primal minimizer `g* ∈ P.feasibleSet` for `(\ref{std})`
under standard Lean axioms. -/
theorem existsUnique_primalMinimizer :
    ∃! g : H2Interval a b, g ∈ P.feasibleSet ∧ IsMinOn P.primalObj P.feasibleSet g := by
  have hsub : P.feasibleSet ⊆ clampedSet P.hab P.bc := Set.inter_subset_left
  have hstrict : StrictConvexOn ℝ P.feasibleSet P.primalObj :=
    P.strictConvexOn_primalObj_clampedSet.subset hsub P.convex_feasibleSet
  exact TauCeti.existsUnique_isMinOn_of_strictConvexOn
    h2Interval_surjective_inclusionInDoubleDual
    P.nonempty_feasibleSet
    P.isClosed_feasibleSet
    hstrict
    (P.continuous_primalObj.lowerSemicontinuous.lowerSemicontinuousOn P.feasibleSet)
    (Or.inr P.isNormCoerciveOn_primalObj_feasibleSet)

/-- Unique primal minimizer `g* ∈ P.feasibleSet` of problem `(\ref{std})`. -/
def primalMinimizer : H2Interval a b :=
  P.existsUnique_primalMinimizer.choose

/-- Feasibility of `P.primalMinimizer`. -/
theorem primalMinimizer_mem_feasibleSet : P.primalMinimizer ∈ P.feasibleSet :=
  P.existsUnique_primalMinimizer.choose_spec.1.1

/-- Optimality of `P.primalMinimizer` on `P.feasibleSet`. -/
theorem isMinOn_primalMinimizer : IsMinOn P.primalObj P.feasibleSet P.primalMinimizer :=
  P.existsUnique_primalMinimizer.choose_spec.1.2

/-- Quadratic growth of `P.primalObj` above `P.primalMinimizer` on `P.feasibleSet`. -/
theorem quadratic_growth_primalObj_feasibleSet :
    ∀ g ∈ P.feasibleSet,
      (P.α₀ * wirtingerCoercivityConst a b / 2) * ‖g - P.primalMinimizer‖ ^ 2 ≤
        P.primalObj g - P.primalObj P.primalMinimizer := by
  have hstrong : StrongConvexOn P.feasibleSet (2 * P.α₀ * wirtingerCoercivityConst a b)
      P.primalObj :=
    ⟨P.convex_feasibleSet, fun x hx y hy s t hs ht hst ↦
      P.strongConvexOn_primalObj_clampedSet.2 hx.1 hy.1 hs ht hst⟩
  have hmid : ∀ x ∈ P.feasibleSet, ∀ y ∈ P.feasibleSet,
      P.primalObj ((1 / 2 : ℝ) • (x + y)) ≤
        (1 / 2 : ℝ) * P.primalObj x + (1 / 2 : ℝ) * P.primalObj y -
          (2 * P.α₀ * wirtingerCoercivityConst a b / 8) * ‖x - y‖ ^ 2 := by
    intro x hx y hy
    have h2 := hstrong.2 hx hy (by positivity) (by positivity)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [smul_add]
    simp only [smul_eq_mul] at h2 ⊢
    linarith
  have hquad := TauCeti.quadratic_growth_of_midpoint_strong_convex P.convex_feasibleSet hmid
    P.primalMinimizer_mem_feasibleSet P.isMinOn_primalMinimizer
  intro g hg
  have := hquad g hg
  linarith

end WellPosedness

end VariationalBaseline

end Papers.arxiv_2601_01343
