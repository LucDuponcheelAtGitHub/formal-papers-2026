module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Complement Submodular
   Information Measures for Balanced and Robust Data Selection", arXiv:2605.24779 (v1),
   https://arxiv.org/abs/2605.24779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Constrained
public import PaperLib.Optimization.SubmodularityRatio.Curvature
public import Papers.arxiv_2605_24779.Framework

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate Monotonicity and Greedy Approximation Guarantees for CSI Objectives

Formalization of Section 5 and Appendix A.2--A.4 of Rishabh Iyer,
*Complement Submodular Information Measures for Balanced and Robust Data Selection*
(`arXiv:2605.24779v1`):

1. **$\epsilon$-Approximate Monotonicity (Section 5.2 Definition 1)**:
   `IsApproxMonotone g k ε` requiring $g(e \mid A) \ge -\epsilon$ for all $|A| < k$ and
   $e \notin A$.
2. **Curvature Bounds on Approximate Monotonicity (Appendix A.2 Proposition & Section 5.2
   Theorem 1)**:
   $g(A) = I_f(A; V \setminus A)$ is $\epsilon$-approximately monotone with
   $\epsilon = \kappa_k(f) \max_{e \in V} f(\{e\})$ (and with $\kappa_f \max_{e \in V} f(\{e\})$
   for all cardinalities).
3. **Greedy Shift Invariance and Approximation Guarantee (Section 5.2 Theorem 2 &
   Appendix A.4)**:
   Invariance of greedy trajectories under the modular shift $h(A) = g(A) + \epsilon |A|$,
   the exact shift-adjusted bound
   $g(A_g) \ge (1 - e^{-1}) g(A^\star) + (1 - e^{-1})\epsilon |A^\star| - \epsilon |A_g|$,
   the cardinality-tight bound
   $g(A_g) \ge (1 - e^{-1}) g(A^\star) - \frac{k\epsilon}{e}$ when $|A^\star| = k$,
   the general $|A^\star| \le k$ bound with $-k\epsilon$, the combined curvature guarantees
   (including the horizon-`k` theorem when $\kappa_k(f) = 0$), and explicit counterexample
   witnesses for the horizon-`k` and $|A^\star| \le k$ discrepancies.

## Main declarations

* `Papers.arxiv_2605_24779.IsApproxMonotone`: $\epsilon$-approximate monotonicity under
  cardinality constraint $k$ (Definition 1).
* `Papers.arxiv_2605_24779.appendixA_prop_csi_approxMonotone_totalCurvature`: approximate
  monotonicity via total curvature $\kappa_f$ (Appendix A.2).
* `Papers.arxiv_2605_24779.thm1_csi_approxMonotone_restrictedCurvature`,
  `Papers.arxiv_2605_24779.thm1_csi_approxMonotone_of_ge`: Theorem 1 via restricted
  curvature $\kappa_k(f)$.
* `Papers.arxiv_2605_24779.shiftedObjective`,
  `Papers.arxiv_2605_24779.isGreedyFamilyRun_shiftedObjective_iff`: greedy shift invariance.
* `Papers.arxiv_2605_24779.thm2_greedy_approx_shift_adjusted`,
  `Papers.arxiv_2605_24779.thm2_greedy_approx_of_card_eq`,
  `Papers.arxiv_2605_24779.thm2_greedy_approx_general`: Theorem 2 greedy approximation
  guarantees.
* `Papers.arxiv_2605_24779.thm_combined_curvature_greedy_bound`,
  `Papers.arxiv_2605_24779.thm_combined_curvature_greedy_bound_general`,
  `Papers.arxiv_2605_24779.thm_combined_curvature_greedy_bound_of_restrictedCurvature_eq_zero`:
  combined curvature-based greedy approximation bounds (Section 5.2).
* `Papers.arxiv_2605_24779.exists_csi_approxMonotone_card_horizon_counterexample`,
  `Papers.arxiv_2605_24779.exists_submodular_card_le_neg_k_eps_div_e_counterexample`:
  compiling counterexamples for the Section 5.2 / Appendix A.4 discrepancies.
* `Papers.arxiv_2605_24779.exists_nontrivial_csi_greedy_guarantee_witness`,
  `Papers.arxiv_2605_24779.exists_nontrivial_csi_greedy_guarantee_witness_fin_three`:
  non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2605_24779

/-! ### Definition 1: Approximate monotonicity (Section 5.2) -/

section ApproxMonotone

variable {E : Type*} [DecidableEq E]

/-- **Definition 1 (Section 5.2)**: a set function `g : Finset E → ℝ` is
`ε`-approximately monotone under cardinality constraint `k` if for all `A` with `A.card < k`
and all `e ∉ A`, $g(e \mid A) \ge -\epsilon$. -/
@[expose] def IsApproxMonotone (g : Finset E → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ (A : Finset E) (e : E), A.card < k → e ∉ A → -ε ≤ marginalReturn g e A

/-- Definitional expansion of `IsApproxMonotone`. -/
theorem isApproxMonotone_def (g : Finset E → ℝ) (k : ℕ) (ε : ℝ) :
    IsApproxMonotone g k ε =
      (∀ (A : Finset E) (e : E), A.card < k → e ∉ A → -ε ≤ marginalReturn g e A) := rfl

/-- Monotonicity of `IsApproxMonotone` in the slack parameter `ε`. -/
theorem IsApproxMonotone.mono_eps {g : Finset E → ℝ} {k : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsApproxMonotone g k ε₁) (hε : ε₁ ≤ ε₂) :
    IsApproxMonotone g k ε₂ := by
  intro A e hAk he
  linarith [h A e hAk he]

/-- Antitonicity of `IsApproxMonotone` in the cardinality bound `k`. -/
theorem IsApproxMonotone.mono_card {g : Finset E → ℝ} {k₁ k₂ : ℕ} {ε : ℝ}
    (h : IsApproxMonotone g k₂ ε) (hk : k₁ ≤ k₂) :
    IsApproxMonotone g k₁ ε := by
  intro A e hAk he
  exact h A e (lt_of_lt_of_le hAk hk) he

end ApproxMonotone

/-! ### Curvature bounds on approximate monotonicity (Appendix A.2 & Theorem 1) -/

section CurvatureBounds

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Pointwise marginal-return lower bound in terms of total curvature $\kappa_f$
(Appendix A.2): $g(e \mid A) \ge -\kappa_f f(\{e\})$ for all $e \notin A$. -/
theorem csi_marginalReturn_ge_neg_totalCurvature_mul {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {A : Finset E} {e : E} (he : e ∉ A) :
    -Optimization.totalCurvature f * f {e} ≤ marginalReturn (csi f) e A := by
  have h1 : (1 - Optimization.totalCurvature f) * f {e} ≤ marginalReturn f e A :=
    Optimization.one_sub_totalCurvature_mul_le_marginalReturn hf he
  have h2 : marginalReturn f e (Finset.univ \ insert e A) ≤ f {e} := by
    calc
      marginalReturn f e (Finset.univ \ insert e A)
          ≤ marginalReturn f e ∅ := hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
      _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
  rw [csi_marginalReturn f he]
  linarith

/-- **Proposition (Appendix A.2)**: for any normalized monotone submodular function `f` with
total curvature $\kappa_f$, the CSI objective $g(A) = I_f(A; V \setminus A)$ is
$\epsilon$-approximately monotone for every cardinality bound `k` with
$\epsilon = \kappa_f \max_{e \in V} f(\{e\})$. -/
theorem appendixA_prop_csi_approxMonotone_totalCurvature {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (k : ℕ) :
    IsApproxMonotone (csi f) k (Optimization.totalCurvature f * Optimization.maxSingleton f) := by
  intro A e _ he
  have hcurv : 0 ≤ Optimization.totalCurvature f := Optimization.totalCurvature_nonneg hf
  have hmax : f {e} ≤ Optimization.maxSingleton f := Optimization.le_maxSingleton f e
  have hmul : Optimization.totalCurvature f * f {e} ≤
      Optimization.totalCurvature f * Optimization.maxSingleton f :=
    mul_le_mul_of_nonneg_left hmax hcurv
  linarith [csi_marginalReturn_ge_neg_totalCurvature_mul hf (A := A) he]

/-- Pointwise marginal-return lower bound in terms of restricted curvature $\kappa_k(f)$
(Appendix A.3): $g(e \mid A) \ge -\kappa_k(f) f(\{e\})$ for $|A| < k$ and $e \notin A$. -/
theorem csi_marginalReturn_ge_neg_restrictedCurvature_mul {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {k : ℕ} {A : Finset E} (hAk : A.card < k) {e : E} (he : e ∉ A) :
    -Optimization.restrictedCurvature f k * f {e} ≤ marginalReturn (csi f) e A := by
  have h1 : (1 - Optimization.restrictedCurvature f k) * f {e} ≤ marginalReturn f e A :=
    Optimization.one_sub_restrictedCurvature_mul_le_marginalReturn hf hAk he
  have h2 : marginalReturn f e (Finset.univ \ insert e A) ≤ f {e} := by
    calc
      marginalReturn f e (Finset.univ \ insert e A)
          ≤ marginalReturn f e ∅ := hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
      _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
  rw [csi_marginalReturn f he]
  linarith

/-- **Theorem 1 (Section 5.2 & Appendix A.3)**: let `f` be normalized, monotone, and
submodular with restricted curvature $\kappa_k(f)$. Then $g(A) = I_f(A; V \setminus A)$ is
$\epsilon$-approximately monotone under cardinality constraint `k` with
$\epsilon = \kappa_k(f) \max_{e \in V} f(\{e\})$. -/
theorem thm1_csi_approxMonotone_restrictedCurvature {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (k : ℕ) :
    IsApproxMonotone (csi f) k
      (Optimization.restrictedCurvature f k * Optimization.maxSingleton f) := by
  intro A e hAk he
  have hcurv : 0 ≤ Optimization.restrictedCurvature f k :=
    Optimization.restrictedCurvature_nonneg hf k
  have hmax : f {e} ≤ Optimization.maxSingleton f := Optimization.le_maxSingleton f e
  have hmul : Optimization.restrictedCurvature f k * f {e} ≤
      Optimization.restrictedCurvature f k * Optimization.maxSingleton f :=
    mul_le_mul_of_nonneg_left hmax hcurv
  linarith [csi_marginalReturn_ge_neg_restrictedCurvature_mul hf hAk he]

/-- Corollary of Theorem 1 for any threshold
$\epsilon \ge \kappa_k(f) \max_{e \in V} f(\{e\})$. -/
theorem thm1_csi_approxMonotone_of_ge {f : Finset E → ℝ} (hf : IsPolymatroidFn f) (k : ℕ)
    {ε : ℝ} (hε : Optimization.restrictedCurvature f k * Optimization.maxSingleton f ≤ ε) :
    IsApproxMonotone (csi f) k ε :=
  (thm1_csi_approxMonotone_restrictedCurvature hf k).mono_eps hε

end CurvatureBounds

/-! ### Shifted objective and greedy shift invariance (Section 5.2 & Appendix A.4) -/

section ShiftedObjectiveDefs

variable {E : Type*}

/-- Shifted objective $h(A) = g(A) + \epsilon |A|$ used in the proof of Theorem 2
(Appendix A.4). -/
@[expose] def shiftedObjective (g : Finset E → ℝ) (ε : ℝ) (A : Finset E) : ℝ :=
  g A + ε * (A.card : ℝ)

/-- Definitional expansion of `shiftedObjective`. -/
theorem shiftedObjective_def (g : Finset E → ℝ) (ε : ℝ) (A : Finset E) :
    shiftedObjective g ε A = g A + ε * (A.card : ℝ) := rfl

/-- Normalization of `shiftedObjective` at `∅` whenever `g ∅ = 0`. -/
@[simp]
theorem shiftedObjective_empty {g : Finset E → ℝ} (hg0 : g ∅ = 0) (ε : ℝ) :
    shiftedObjective g ε ∅ = 0 := by
  simp [shiftedObjective_def, hg0]

end ShiftedObjectiveDefs

section ShiftedGreedy

variable {E : Type*} [DecidableEq E]

/-- Marginal return of `shiftedObjective g ε` shifts `marginalReturn g` by `+ε`. -/
theorem shiftedObjective_marginalReturn (g : Finset E → ℝ) (ε : ℝ) {A : Finset E} {e : E}
    (he : e ∉ A) :
    marginalReturn (shiftedObjective g ε) e A = marginalReturn g e A + ε := by
  rw [marginalReturn_def, shiftedObjective_def, shiftedObjective_def, marginalReturn_def,
    Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
  ring

/-- Submodularity of `shiftedObjective g ε` whenever `g` is submodular. -/
theorem shiftedObjective_isSubmodular {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g) (ε : ℝ) :
    TauCeti.IsSubmodular (shiftedObjective g ε) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hsub := hg.apply A B
  have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  rw [shiftedObjective_def, shiftedObjective_def, shiftedObjective_def, shiftedObjective_def]
  have hmul : ε * ((A ∪ B).card : ℝ) + ε * ((A ∩ B).card : ℝ) =
      ε * (A.card : ℝ) + ε * (B.card : ℝ) := by
    linarith [show ε * (((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ)) =
      ε * ((A.card : ℝ) + (B.card : ℝ)) by rw [hcard]]
  linarith

/-- Monotonicity of `shiftedObjective g ε` over sets of cardinality at most `m` whenever
`IsApproxMonotone g m ε`. -/
theorem shiftedObjective_isMonotoneOver {g : Finset E → ℝ} {m : ℕ} {ε : ℝ}
    (happrox : IsApproxMonotone g m ε) :
    IsMonotoneOver (shiftedObjective g ε) {S : Finset E | S.card ≤ m} := by
  intro A B hAm hBm hAB
  have hdiff : ∀ D : Finset E, Disjoint A D → (A ∪ D).card ≤ m →
      shiftedObjective g ε A ≤ shiftedObjective g ε (A ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert x D' hxD ih =>
      intro hdisj hcard
      rw [Finset.disjoint_insert_right] at hdisj
      have hx_not : x ∉ A ∪ D' := by simp [hdisj.1, hxD]
      have hcard_lt : (A ∪ D').card < m := by
        have hins : (insert x (A ∪ D')).card = (A ∪ D').card + 1 :=
          Finset.card_insert_of_notMem hx_not
        rw [← Finset.union_insert] at hins
        omega
      have hstep : 0 ≤ marginalReturn (shiftedObjective g ε) x (A ∪ D') := by
        rw [shiftedObjective_marginalReturn g ε hx_not]
        linarith [happrox (A ∪ D') x hcard_lt hx_not]
      have hsub_le : (A ∪ D').card ≤ m := Nat.le_of_lt hcard_lt
      rw [Finset.union_insert]
      have hadd := add_marginalReturn (shiftedObjective g ε) x (A ∪ D')
      linarith [ih hdisj.2 hsub_le]
  simpa only [Finset.union_sdiff_of_subset hAB] using
    hdiff (B \ A) Finset.disjoint_sdiff (by simpa [Finset.union_sdiff_of_subset hAB] using hBm)

/-- **Greedy Shift Invariance (Appendix A.4)**: for any candidate pool `U`, feasible family
`ℱ`, and constant shift `ε`, a trajectory `(seq, out)` is a valid greedy run for
$h(A) = g(A) + \epsilon |A|$ if and only if it is a valid greedy run for `g`. -/
theorem isGreedyFamilyRun_shiftedObjective_iff (g : Finset E → ℝ) (ε : ℝ) (U : Finset E)
    (ℱ : Set (Finset E)) (seq : ℕ → Finset E) (out : Finset E) :
    IsGreedyFamilyRun (shiftedObjective g ε) U ℱ seq out ↔
      IsGreedyFamilyRun g U ℱ seq out := by
  have hstep : ∀ S S' : Finset E,
      IsGreedyFamilyStep (shiftedObjective g ε) U ℱ S S' ↔ IsGreedyFamilyStep g U ℱ S S' := by
    intro S S'
    simp only [isGreedyFamilyStep_iff]
    refine or_congr Iff.rfl (exists_congr fun m ↦ ?_)
    refine ⟨fun ⟨hm, heq, hmax⟩ ↦ ⟨hm, heq, fun y hy ↦ ?_⟩,
      fun ⟨hm, heq, hmax⟩ ↦ ⟨hm, heq, fun y hy ↦ ?_⟩⟩
    · have hmS : m ∉ S := (mem_greedyCandidates_iff.mp hm).2.1
      have hyS : y ∉ S := (mem_greedyCandidates_iff.mp hy).2.1
      have h := hmax y hy
      rw [shiftedObjective_marginalReturn g ε hyS, shiftedObjective_marginalReturn g ε hmS] at h
      linarith
    · have hmS : m ∉ S := (mem_greedyCandidates_iff.mp hm).2.1
      have hyS : y ∉ S := (mem_greedyCandidates_iff.mp hy).2.1
      rw [shiftedObjective_marginalReturn g ε hyS, shiftedObjective_marginalReturn g ε hmS]
      linarith [hmax y hy]
  simp only [isGreedyFamilyRun_iff, hstep]

end ShiftedGreedy

/-! ### Theorem 2 & Combined Curvature Greedy Guarantee (Section 5.2 & Appendix A.4) -/

section GreedyGuarantees

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Theorem 2 (Exact Shift-Adjusted Form, Section 5.2 & Appendix A.4)**: for any normalized
submodular function `g` that is `ε`-approximately monotone up to cardinality `2 * k`, any
cardinality-`k` greedy output `out` and any feasible set `A_star` (`A_star.card ≤ k`) satisfy
$$g(A_g) \ge \left(1 - \frac{1}{e}\right) g(A^\star) +
\left(1 - \frac{1}{e}\right)\epsilon |A^\star| - \epsilon |A_g|.$$ -/
theorem thm2_greedy_approx_shift_adjusted {g : Finset E → ℝ} {k : ℕ} {ε : ℝ}
    (hg0 : g ∅ = 0) (hg_sub : TauCeti.IsSubmodular g)
    (happrox : IsApproxMonotone g (2 * k) ε)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun g Finset.univ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card ≤ k) :
    (1 - Real.exp (-1)) * g A_star +
        (1 - Real.exp (-1)) * ε * (A_star.card : ℝ) - ε * (out.card : ℝ) ≤ g out := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hout_card : out.card ≤ 0 := by
      rw [hrun.card_eq_min]
      exact min_le_left 0 (Finset.univ : Finset E).card
    have hout0 : out = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hout_card)
    have hA0 : A_star = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA_star)
    simp [hout0, hA0, hg0]
  · have hrun_h : IsGreedyFamilyRun (shiftedObjective g ε) Finset.univ
        {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out :=
      (isGreedyFamilyRun_shiftedObjective_iff g ε Finset.univ _ seq out).mpr hrun
    have hmono_h : IsMonotoneOver (shiftedObjective g ε)
        {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ 2 * k} :=
      (shiftedObjective_isMonotoneOver happrox).mono fun _ hS ↦ hS.2
    have hsub_h : IsSubmodularOver (shiftedObjective g ε)
        {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ 2 * k} :=
      (shiftedObjective_isSubmodular hg_sub ε).isSubmodularOver _
    have hT : A_star ∈ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} :=
      ⟨Finset.subset_univ A_star, hA_star⟩
    have hbound := (hrun_h.approx_of_isSubmodularOver hk hmono_h hsub_h hT).2
    rw [shiftedObjective_empty hg0 ε, sub_zero, sub_zero,
      shiftedObjective_def, shiftedObjective_def] at hbound
    linarith [show (1 - Real.exp (-1)) * (g A_star + ε * (A_star.card : ℝ)) =
      (1 - Real.exp (-1)) * g A_star + (1 - Real.exp (-1)) * ε * (A_star.card : ℝ) by ring]

/-- **Theorem 2 (Section 5.2 Eq. at line 73--79)**: when $|A^\star| = k$ and $\epsilon \ge 0$,
$$g(A_g) \ge \left(1 - \frac{1}{e}\right) g(A^\star) - \frac{k\epsilon}{e}.$$ -/
theorem thm2_greedy_approx_of_card_eq {g : Finset E → ℝ} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hg0 : g ∅ = 0) (hg_sub : TauCeti.IsSubmodular g)
    (happrox : IsApproxMonotone g (2 * k) ε)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun g Finset.univ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card = k) :
    (1 - 1 / Real.exp 1) * g A_star - (k : ℝ) * ε / Real.exp 1 ≤ g out := by
  have hbase := thm2_greedy_approx_shift_adjusted hg0 hg_sub happrox hrun hA_star.le
  have hout_card : out.card ≤ k := by
    rw [hrun.card_eq_min]
    exact min_le_left k (Finset.univ : Finset E).card
  have hout_le : ε * (out.card : ℝ) ≤ ε * (k : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hout_card) hε
  have hexp_eq : Real.exp (-1) = 1 / Real.exp 1 := by
    rw [Real.exp_neg, inv_eq_one_div]
  rw [hA_star, hexp_eq] at hbase
  have hdiv : (k : ℝ) * ε / Real.exp 1 = (k : ℝ) * ε * (1 / Real.exp 1) := by ring
  rw [hdiv]
  linarith

/-- **Theorem 2 (Unconditional Cardinality-`≤ k` Form)**: for arbitrary $A^\star$ with
$|A^\star| \le k$ and $\epsilon \ge 0$,
$$g(A_g) \ge \left(1 - \frac{1}{e}\right) g(A^\star) - k\epsilon.$$ -/
theorem thm2_greedy_approx_general {g : Finset E → ℝ} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hg0 : g ∅ = 0) (hg_sub : TauCeti.IsSubmodular g)
    (happrox : IsApproxMonotone g (2 * k) ε)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun g Finset.univ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card ≤ k) :
    (1 - 1 / Real.exp 1) * g A_star - (k : ℝ) * ε ≤ g out := by
  have hbase := thm2_greedy_approx_shift_adjusted hg0 hg_sub happrox hrun hA_star
  have hout_card : out.card ≤ k := by
    rw [hrun.card_eq_min]
    exact min_le_left k (Finset.univ : Finset E).card
  have hout_le : ε * (out.card : ℝ) ≤ ε * (k : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hout_card) hε
  have hexp_pos : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hstar_nonneg : 0 ≤ (1 - Real.exp (-1)) * ε * (A_star.card : ℝ) :=
    mul_nonneg (mul_nonneg hexp_pos hε) (Nat.cast_nonneg _)
  have hexp_eq : Real.exp (-1) = 1 / Real.exp 1 := by
    rw [Real.exp_neg, inv_eq_one_div]
  rw [hexp_eq] at hbase hstar_nonneg
  linarith

/-- **Combined Curvature Greedy Guarantee (Section 5.2 display equation)**: for any normalized
monotone submodular function `f` with restricted curvature $\kappa_{2k}(f)$, any greedy run
`out` under cardinality constraint `k` and any $|A^\star| = k$ satisfy
$$I_f(A_g; V \setminus A_g) \ge \left(1 - \frac{1}{e}\right) I_f(A^\star; V \setminus A^\star) -
\frac{k}{e}\kappa_{2k}(f)\max_{e \in V} f(\{e\}).$$ -/
theorem thm_combined_curvature_greedy_bound {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {k : ℕ} {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun (csi f) Finset.univ
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card = k) :
    (1 - 1 / Real.exp 1) * csi f A_star -
        (k : ℝ) * (Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f) /
          Real.exp 1 ≤
      csi f out := by
  have hε : 0 ≤ Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f :=
    mul_nonneg (Optimization.restrictedCurvature_nonneg hf (2 * k))
      (Optimization.maxSingleton_nonneg hf)
  exact thm2_greedy_approx_of_card_eq hε (csi_empty hf.map_empty)
    (csi_isSubmodular hf.submodular)
    (thm1_csi_approxMonotone_restrictedCurvature hf (2 * k)) hrun hA_star

/-- General cardinality-`≤ k` combined curvature greedy guarantee (using restricted
curvature $\kappa_{2k}(f)$). -/
theorem thm_combined_curvature_greedy_bound_general {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {k : ℕ} {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun (csi f) Finset.univ
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card ≤ k) :
    (1 - 1 / Real.exp 1) * csi f A_star -
        (k : ℝ) * (Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f) ≤
      csi f out := by
  have hε : 0 ≤ Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f :=
    mul_nonneg (Optimization.restrictedCurvature_nonneg hf (2 * k))
      (Optimization.maxSingleton_nonneg hf)
  exact thm2_greedy_approx_general hε (csi_empty hf.map_empty)
    (csi_isSubmodular hf.submodular)
    (thm1_csi_approxMonotone_restrictedCurvature hf (2 * k)) hrun hA_star

private lemma polymatroid_eq_sum_singleton_of_restrictedCurvature_zero {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {k : ℕ} (hk : Optimization.restrictedCurvature f k = 0)
    {S : Finset E} (hSk : S.card ≤ k) :
    f S = ∑ e ∈ S, f {e} := by
  induction S using Finset.induction_on with
  | empty => simp [hf.map_empty]
  | @insert e S' heS ih =>
    rw [Finset.card_insert_of_notMem heS] at hSk
    have hS'k : S'.card < k := by omega
    have ih' := ih (Nat.le_of_lt hS'k)
    have hge : f {e} ≤ marginalReturn f e S' := by
      have h1 := Optimization.one_sub_restrictedCurvature_mul_le_marginalReturn hf hS'k heS
      rw [hk, sub_zero, one_mul] at h1
      exact h1
    have hle : marginalReturn f e S' ≤ f {e} := by
      calc
        marginalReturn f e S' ≤ marginalReturn f e ∅ :=
          hf.marginalReturn_le_of_subset (Finset.empty_subset S') e
        _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
    have hmr : marginalReturn f e S' = f {e} := le_antisymm hle hge
    rw [marginalReturn_def] at hmr
    rw [Finset.sum_insert heS, ← ih']
    linarith

/-- **Horizon-`k` Combined Curvature Bound for `κ_k(f) = 0`**: when `f` has zero restricted
curvature at horizon `k` (`Optimization.restrictedCurvature f k = 0`), the `(1 - 1 / e)` greedy
guarantee holds for `csi f` at exact horizon `k` and arbitrary `A_star.card ≤ k`. -/
theorem thm_combined_curvature_greedy_bound_of_restrictedCurvature_eq_zero
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f) {k : ℕ}
    (hk0 : Optimization.restrictedCurvature f k = 0)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun (csi f) Finset.univ
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card ≤ k) :
    (1 - 1 / Real.exp 1) * csi f A_star ≤ csi f out := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hout_card : out.card ≤ 0 := by
      rw [hrun.card_eq_min]
      exact min_le_left 0 (Finset.univ : Finset E).card
    have hout0 : out = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hout_card)
    have hA0 : A_star = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA_star)
    simp [hout0, hA0, csi_empty hf.map_empty]
  · let ℱ : Set (Finset E) := {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k}
    let h : Finset E → ℝ := fun S ↦ (∑ e ∈ S, f {e}) + f (Finset.univ \ S) - f Finset.univ
    have hh0 : h ∅ = 0 := by simp [h]
    have hh_eq : ∀ S : Finset E, S.card ≤ k → h S = csi f S := by
      intro S hS
      rw [csi_eq_sub_univ]
      simp only [h, polymatroid_eq_sum_singleton_of_restrictedCurvature_zero hf hk0 hS]
    have hh_mono : Monotone h := by
      have hstep : ∀ A : Finset E, ∀ e : E, e ∉ A → h A ≤ h (insert e A) := by
        intro A e heA
        have hins : insert e (Finset.univ \ insert e A) = Finset.univ \ A := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
          constructor
          · rintro (rfl | ⟨_, hxA⟩)
            · exact heA
            · exact hxA
          · intro hxA
            by_cases hxe : x = e
            · exact Or.inl hxe
            · exact Or.inr ⟨hxe, hxA⟩
        have hmr : marginalReturn f e (Finset.univ \ insert e A) ≤ f {e} := by
          calc
            marginalReturn f e (Finset.univ \ insert e A)
                ≤ marginalReturn f e ∅ := hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
            _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
        rw [marginalReturn_def, hins] at hmr
        dsimp only [h]
        rw [Finset.sum_insert heA]
        linarith
      intro A B hAB
      have hdiff : ∀ D : Finset E, Disjoint A D → h A ≤ h (A ∪ D) := by
        intro D
        induction D using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert x D' hxD ih =>
          intro hdisj
          rw [Finset.disjoint_insert_right] at hdisj
          have hx_not : x ∉ A ∪ D' := by simp [hdisj.1, hxD]
          rw [Finset.union_insert]
          exact (ih hdisj.2).trans (hstep (A ∪ D') x hx_not)
      simpa only [Finset.union_sdiff_of_subset hAB] using hdiff (B \ A) Finset.disjoint_sdiff
    have hh_sub : TauCeti.IsSubmodular h := by
      rw [TauCeti.isSubmodular_def]
      intro A B
      have h2 := hf.submodular.apply (Finset.univ \ A) (Finset.univ \ B)
      have hunion_compl : (Finset.univ \ A) ⊔ (Finset.univ \ B) = Finset.univ \ (A ⊓ B) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
        tauto
      have hinter_compl : (Finset.univ \ A) ⊓ (Finset.univ \ B) = Finset.univ \ (A ⊔ B) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      rw [hunion_compl, hinter_compl] at h2
      have hsum : (∑ e ∈ A ∪ B, f {e}) + ∑ e ∈ A ∩ B, f {e} =
          (∑ e ∈ A, f {e}) + ∑ e ∈ B, f {e} := Finset.sum_union_inter
      dsimp only [h]
      linarith
    have hrun_h : IsGreedyFamilyRun h Finset.univ ℱ seq out := by
      refine ⟨hrun.1, fun i ↦ ?_, hrun.2.2⟩
      have hstep := hrun.2.1 i
      rw [isGreedyFamilyStep_iff] at hstep ⊢
      rcases hstep with ⟨hcand, hseq⟩ | ⟨m, hm, hseq, hmax⟩
      · exact Or.inl ⟨hcand, hseq⟩
      · refine Or.inr ⟨m, hm, hseq, fun y hy ↦ ?_⟩
        have hm_ins : (insert m (seq i)).card ≤ k := (mem_greedyCandidates_iff.mp hm).2.2.2
        have hy_ins : (insert y (seq i)).card ≤ k := (mem_greedyCandidates_iff.mp hy).2.2.2
        have hS_le : (seq i).card ≤ k := by
          have hmS : m ∉ seq i := (mem_greedyCandidates_iff.mp hm).2.1
          rw [Finset.card_insert_of_notMem hmS] at hm_ins
          omega
        have hle := hmax y hy
        rw [marginalReturn_def, marginalReturn_def,
          ← hh_eq (insert y (seq i)) hy_ins, ← hh_eq (insert m (seq i)) hm_ins,
          ← hh_eq (seq i) hS_le] at hle
        rw [marginalReturn_def, marginalReturn_def]
        exact hle
    have hmono_over : IsMonotoneOver h {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ 2 * k} :=
      fun _ _ _ _ hAB ↦ hh_mono hAB
    have hsub_over : IsSubmodularOver h {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ 2 * k} :=
      hh_sub.isSubmodularOver _
    have hT : A_star ∈ ℱ := ⟨Finset.subset_univ A_star, hA_star⟩
    have hbound := (hrun_h.approx_of_isSubmodularOver hk hmono_over hsub_over hT).2
    have hout_card : out.card ≤ k := by
      rw [hrun.card_eq_min]
      exact min_le_left k (Finset.univ : Finset E).card
    rw [hh0, sub_zero, sub_zero, hh_eq out hout_card, hh_eq A_star hA_star,
      Real.exp_neg, inv_eq_one_div] at hbound
    exact hbound

end GreedyGuarantees

/-! ### Counterexamples for Section 5.2 / Appendix A.4 discrepancies -/

section Counterexamples

private noncomputable def edgeCov (u v : Fin 8) (S : Finset (Fin 8)) : ℝ :=
  if u ∈ S ∨ v ∈ S then 1 else 0

private lemma isPolymatroidFn_edgeCov (u v : Fin 8) : IsPolymatroidFn (edgeCov u v) := by
  refine ⟨by simp [edgeCov], ?_, ?_⟩
  · intro A B hAB
    dsimp only [edgeCov]
    split_ifs with hA hB hB
    · exact le_rfl
    · exfalso
      rcases hA with hu | hv
      · exact hB (Or.inl (hAB hu))
      · exact hB (Or.inr (hAB hv))
    · exact zero_le_one
    · exact le_rfl
  · rw [TauCeti.isSubmodular_def]
    intro A B
    dsimp only [edgeCov]
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
      simp [huA, hvA, huB, hvB]

private noncomputable def counterexamplePoly (S : Finset (Fin 8)) : ℝ :=
  5 * edgeCov 0 1 S + 5 * edgeCov 0 2 S +
    ∑ i ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)), (edgeCov 1 i S + edgeCov 2 i S)

private lemma isPolymatroidFn_counterexamplePoly : IsPolymatroidFn counterexamplePoly := by
  have h1 : IsPolymatroidFn (fun S ↦ (5 : ℝ) * edgeCov 0 1 S) := by
    simpa [smul_eq_mul] using (isPolymatroidFn_edgeCov 0 1).smul (c := (5 : ℝ)) (by norm_num)
  have h2 : IsPolymatroidFn (fun S ↦ (5 : ℝ) * edgeCov 0 2 S) := by
    simpa [smul_eq_mul] using (isPolymatroidFn_edgeCov 0 2).smul (c := (5 : ℝ)) (by norm_num)
  have hsum : IsPolymatroidFn (fun S : Finset (Fin 8) ↦
      ∑ i ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)), (edgeCov 1 i S + edgeCov 2 i S)) := by
    have hterm : ∀ i : Fin 8, IsPolymatroidFn (fun S ↦ edgeCov 1 i S + edgeCov 2 i S) :=
      fun i ↦ (isPolymatroidFn_edgeCov 1 i).add (isPolymatroidFn_edgeCov 2 i)
    refine ⟨by simp [edgeCov], ?_, ?_⟩
    · intro A B hAB
      exact Finset.sum_le_sum fun i _ ↦ (hterm i).monotone hAB
    · rw [TauCeti.isSubmodular_def]
      intro A B
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hterm i).submodular.apply A B
  exact (h1.add h2).add hsum

private def cut2Nat (u v : Fin 8) (S : Finset (Fin 8)) : ℕ :=
  if (u ∈ S ↔ v ∉ S) then 1 else 0

private def cutNat (S : Finset (Fin 8)) : ℕ :=
  5 * cut2Nat 0 1 S + 5 * cut2Nat 0 2 S +
    ∑ i ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)), (cut2Nat 1 i S + cut2Nat 2 i S)

private lemma csi_edgeCov_eq (u v : Fin 8) (S : Finset (Fin 8)) :
    csi (edgeCov u v) S = (cut2Nat u v S : ℝ) := by
  rw [csi_eq_sub_univ]
  dsimp only [edgeCov, cut2Nat]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

private lemma csi_counterexamplePoly_eq (S : Finset (Fin 8)) :
    csi counterexamplePoly S = (cutNat S : ℝ) := by
  rw [csi_eq_sub_univ]
  dsimp only [counterexamplePoly, cutNat]
  have expand : ∀ u v : Fin 8,
      edgeCov u v S + edgeCov u v (Finset.univ \ S) - edgeCov u v Finset.univ =
        (cut2Nat u v S : ℝ) := by
    intro u v
    rw [← csi_eq_sub_univ, csi_edgeCov_eq]
  have h1s : (∑ i ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)),
      (edgeCov 1 i S + edgeCov 2 i S)) +
      (∑ i ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)),
        (edgeCov 1 i (Finset.univ \ S) + edgeCov 2 i (Finset.univ \ S))) -
      (∑ i ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)),
        (edgeCov 1 i Finset.univ + edgeCov 2 i Finset.univ)) =
      ∑ i ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)),
        ((cut2Nat 1 i S : ℝ) + (cut2Nat 2 i S : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e1 := expand 1 i
    have e2 := expand 2 i
    linarith
  have e01 := expand 0 1
  have e02 := expand 0 2
  push_cast
  linarith

private lemma five_halves_lt_exp_one : (5 : ℝ) / 2 < Real.exp 1 := by
  have h4 : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg zero_le_one 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h4
  norm_num [Nat.factorial] at h4
  linarith

/-- **Counterexample (Section 5.2 Theorem 2 horizon `k` vs `2 * k`)**: there exist a
normalized monotone submodular function `f : Finset (Fin 8) → ℝ` (`IsPolymatroidFn f`), a
greedy trajectory `(seq, out)` under cardinality budget `k = 2`, and an optimal set
`A_star ∈ argmax_{|S| ≤ 2} csi f S` with `A_star.card = 2` such that `csi f` is
`0`-approximately monotone up to cardinality `k = 2`, yet `csi f out = 12 < (1 - 1 / e) * 20`
(refuting the literal horizon-`k` statement of Theorem 2). -/
theorem exists_csi_approxMonotone_card_horizon_counterexample :
    ∃ (f : Finset (Fin 8) → ℝ) (seq : ℕ → Finset (Fin 8))
      (out A_star : Finset (Fin 8)),
      IsPolymatroidFn f ∧
      IsApproxMonotone (csi f) 2 0 ∧
      IsGreedyFamilyRun (csi f) Finset.univ
        {S : Finset (Fin 8) | S ⊆ Finset.univ ∧ S.card ≤ 2} seq out ∧
      A_star.card = 2 ∧
      (∀ S : Finset (Fin 8), S.card ≤ 2 → csi f S ≤ csi f A_star) ∧
      csi f out < (1 - 1 / Real.exp 1) * csi f A_star - (2 : ℝ) * 0 / Real.exp 1 := by
  let f := counterexamplePoly
  let ℱ : Set (Finset (Fin 8)) := {S : Finset (Fin 8) | S ⊆ Finset.univ ∧ S.card ≤ 2}
  let seq : ℕ → Finset (Fin 8) := fun i ↦
    if i = 0 then ∅ else if i = 1 then {(0 : Fin 8)} else {(0 : Fin 8), 3}
  let out : Finset (Fin 8) := {(0 : Fin 8), 3}
  let A_star : Finset (Fin 8) := {(1 : Fin 8), 2}
  have hpoly : IsPolymatroidFn f := isPolymatroidFn_counterexamplePoly
  have happrox : IsApproxMonotone (csi f) 2 0 := by
    intro A e hA he
    rw [marginalReturn_def, csi_counterexamplePoly_eq, csi_counterexamplePoly_eq, neg_zero,
      sub_nonneg]
    have hnat : cutNat A ≤ cutNat (insert e A) := by
      have hcard : A.card = 0 ∨ A.card = 1 := by omega
      rcases hcard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        have h0' : ∀ x : Fin 8, cutNat ∅ ≤ cutNat (insert x ∅) := by decide
        exact h0' e
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have hne : e ≠ a := by simpa using he
        have h1' : ∀ a x : Fin 8, x ≠ a → cutNat {a} ≤ cutNat (insert x {a}) := by decide
        exact h1' a e hne
    exact_mod_cast hnat
  have hrun : IsGreedyFamilyRun (csi f) Finset.univ ℱ seq out := by
    refine ⟨rfl, fun i ↦ ?_, 2, ?_, rfl⟩
    · rcases i with _ | _ | i
      · rw [isGreedyFamilyStep_iff]
        refine Or.inr ⟨0, mem_greedyCandidates_iff.mpr
          ⟨Finset.mem_univ 0, by decide, Finset.subset_univ _, by decide⟩, rfl, fun y _ ↦ ?_⟩
        have hseq0 : seq 0 = ∅ := rfl
        rw [hseq0, marginalReturn_def, marginalReturn_def, csi_counterexamplePoly_eq,
          csi_counterexamplePoly_eq, csi_counterexamplePoly_eq]
        have hnat : ∀ y : Fin 8, cutNat (insert y ∅) ≤ cutNat (insert 0 ∅) := by decide
        have hy := hnat y
        have hcast : (cutNat (insert y ∅) : ℝ) ≤ (cutNat (insert 0 ∅) : ℝ) := by exact_mod_cast hy
        linarith
      · rw [isGreedyFamilyStep_iff]
        have hseq1 : seq 1 = {(0 : Fin 8)} := rfl
        have hseq2 : seq 2 = {(0 : Fin 8), 3} := rfl
        rw [hseq1, hseq2]
        refine Or.inr ⟨3, mem_greedyCandidates_iff.mpr
          ⟨Finset.mem_univ 3, by decide, Finset.subset_univ _, by decide⟩,
          by decide, fun y hy ↦ ?_⟩
        have hy0 : y ∉ ({0} : Finset (Fin 8)) := (mem_greedyCandidates_iff.mp hy).2.1
        rw [marginalReturn_def, marginalReturn_def, csi_counterexamplePoly_eq,
          csi_counterexamplePoly_eq, csi_counterexamplePoly_eq]
        have hnat : ∀ y : Fin 8, y ∉ ({0} : Finset (Fin 8)) →
            cutNat (insert y {0}) ≤ cutNat (insert 3 {0}) := by decide
        have hy' : (cutNat (insert y {0}) : ℝ) ≤ (cutNat (insert 3 {0}) : ℝ) := by
          exact_mod_cast hnat y hy0
        linarith
      · rw [isGreedyFamilyStep_iff]
        refine Or.inl ⟨?_, rfl⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hmem := mem_greedyCandidates_iff.mp hy
        have hcard2 : (seq (i + 1 + 1)).card = 2 := by simp [seq]
        have hcard3 : (insert y (seq (i + 1 + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem hmem.2.1, hcard2]
        have hle : (insert y (seq (i + 1 + 1))).card ≤ 2 := hmem.2.2.2
        omega
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hmem := mem_greedyCandidates_iff.mp hy
      have hcard2 : (seq 2).card = 2 := by simp [seq]
      have hcard3 : (insert y (seq 2)).card = 3 := by
        rw [Finset.card_insert_of_notMem hmem.2.1, hcard2]
      have hle : (insert y (seq 2)).card ≤ 2 := hmem.2.2.2
      omega
  have hAcard : A_star.card = 2 := by decide
  have hmax : ∀ S : Finset (Fin 8), S.card ≤ 2 → csi f S ≤ csi f A_star := by
    intro S hS
    rw [csi_counterexamplePoly_eq, csi_counterexamplePoly_eq]
    have hnat : cutNat S ≤ cutNat {1, 2} := by
      have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hcard with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0]
        decide
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have h1' : ∀ a : Fin 8, cutNat {a} ≤ cutNat {1, 2} := by decide
        exact h1' a
      · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
        have h2' : ∀ a b : Fin 8, cutNat {a, b} ≤ cutNat {1, 2} := by decide
        exact h2' a b
    exact_mod_cast hnat
  have hout_val : csi f out = 12 := by
    rw [csi_counterexamplePoly_eq]
    have hnat : cutNat {(0 : Fin 8), 3} = 12 := by decide
    exact_mod_cast hnat
  have hA_val : csi f A_star = 20 := by
    rw [csi_counterexamplePoly_eq]
    have hnat : cutNat {(1 : Fin 8), 2} = 20 := by decide
    exact_mod_cast hnat
  refine ⟨f, seq, out, A_star, hpoly, happrox, hrun, hAcard, hmax, ?_⟩
  rw [hout_val, hA_val]
  simp only [mul_zero, zero_div, sub_zero]
  have hexp := five_halves_lt_exp_one
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : 1 / Real.exp 1 < 2 / 5 := by
    rw [div_lt_div_iff₀ hexp_pos (by norm_num)]
    linarith
  nlinarith

/-- **Counterexample (Appendix A.4 `|A*| ≤ k` vs `|A*| = k` for `-k * ε / e`)**:
for a normalized modular (hence submodular) function `g : Finset (Fin 2) → ℝ` satisfying
`IsApproxMonotone g (2 * 1) 1`, the maximizer `A_star = ∅` over `|S| ≤ 1` achieves `g A_star = 0`
while the greedy output has `g out = -1 < -1 / e`, showing that the `-k * ε / e` simplification
in `thm2_greedy_approx_of_card_eq` requires `A_star.card = k` rather than `A_star.card ≤ k`. -/
theorem exists_submodular_card_le_neg_k_eps_div_e_counterexample :
    ∃ (g : Finset (Fin 2) → ℝ) (A_star : Finset (Fin 2)),
      g ∅ = 0 ∧
      TauCeti.IsSubmodular g ∧
      IsApproxMonotone g (2 * 1) 1 ∧
      A_star.card ≤ 1 ∧
      (∀ S : Finset (Fin 2), S.card ≤ 1 → g S ≤ g A_star) ∧
      g (greedyFamilyOut g Finset.univ
        {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}) <
        (1 - 1 / Real.exp 1) * g A_star - (1 : ℝ) * 1 / Real.exp 1 := by
  let g : Finset (Fin 2) → ℝ := fun S ↦ -(S.card : ℝ)
  have hg0 : g ∅ = 0 := by simp [g]
  have hsub : TauCeti.IsSubmodular g := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A B
    dsimp only [g]
    linarith
  have happrox : IsApproxMonotone g (2 * 1) 1 := by
    intro A e _ he
    rw [marginalReturn_def]
    dsimp only [g]
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    linarith
  have hmax : ∀ S : Finset (Fin 2), S.card ≤ 1 → g S ≤ g ∅ := by
    intro S _
    dsimp only [g]
    simp
  have hrun := greedyFamilyOut_isGreedyFamilyRun g Finset.univ
    {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}
  have hout_card : (greedyFamilyOut g Finset.univ
      {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}).card = 1 := by
    rw [hrun.card_eq_min]
    have huniv : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
    rw [huniv]
    decide
  have hout_val : g (greedyFamilyOut g Finset.univ
      {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}) = -1 := by
    dsimp only [g]
    rw [hout_card]
    norm_num
  refine ⟨g, ∅, hg0, hsub, happrox, by decide, hmax, ?_⟩
  rw [hout_val, hg0]
  have hexp : (1 : ℝ) < Real.exp 1 := by linarith [five_halves_lt_exp_one]
  have hinv : 1 / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr hexp
  linarith

end Counterexamples

/-! ### Non-vacuity witnesses on nontrivial intended-domain CSI instances -/

section Witnesses

/-- **Non-vacuity witness**: there exists a normalized monotone submodular function
`f : Finset (Fin 2) → ℝ` with nontrivial curvature `κ_f = 1 / 2`, a cardinality budget `k = 1`,
an optimal set `A_star = {0}` with `csi f A_star = 1 / 2 > 0`, and a canonical greedy output
`out = greedyFamilyOut (csi f) Finset.univ {S | S ⊆ Finset.univ ∧ S.card ≤ 1}` satisfying
every hypothesis and conclusion of `thm_combined_curvature_greedy_bound`. -/
theorem exists_nontrivial_csi_greedy_guarantee_witness :
    ∃ (f : Finset (Fin 2) → ℝ) (A_star : Finset (Fin 2)),
      IsPolymatroidFn f ∧
      Optimization.totalCurvature f = 1 / 2 ∧
      A_star.card = 1 ∧
      0 < csi f A_star ∧
      (1 - 1 / Real.exp 1) * csi f A_star -
          (1 : ℝ) * (Optimization.restrictedCurvature f 2 * Optimization.maxSingleton f) /
            Real.exp 1 ≤
        csi f (greedyFamilyOut (csi f) Finset.univ
          {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}) := by
  obtain ⟨f, hf, hcurv⟩ := Optimization.exists_nontrivial_polymatroid_curvature_eq_half
  let A_star : Finset (Fin 2) := {(0 : Fin 2)}
  have hcard : A_star.card = 1 := by decide
  have hcsi_nonneg : 0 ≤ csi f A_star := csi_nonneg hf.map_empty hf.submodular A_star
  have hcsi_pos : 0 < csi f A_star := by
    refine lt_of_le_of_ne hcsi_nonneg ?_
    intro hzero
    have hcomp0 : (Finset.univ \ {(0 : Fin 2)} : Finset (Fin 2)) = ({1} : Finset (Fin 2)) := by
      decide
    have hcomp1 : (Finset.univ \ {(1 : Fin 2)} : Finset (Fin 2)) = ({0} : Finset (Fin 2)) := by
      decide
    have hins0 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
    have hins1 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
    have hsum_eq : f {(0 : Fin 2)} + f ({1} : Finset (Fin 2)) = f Finset.univ := by
      have h1 := hzero.symm
      rw [csi_eq_sub_univ] at h1
      dsimp only [A_star] at h1
      rw [hcomp0] at h1
      linarith
    have htot0 : Optimization.totalCurvature f = 0 := by
      rw [Optimization.totalCurvature_def]
      split_ifs with hact
      · rw [sub_eq_zero]
        apply le_antisymm
        · rw [Finset.le_inf'_iff]
          intro e he
          have he_pos : 0 < f {e} := (Finset.mem_filter.mp he).2
          fin_cases e
          · simp only [Fin.zero_eta, Fin.isValue] at he_pos ⊢
            rw [hcomp0, marginalReturn_def, hins0, ← hsum_eq]
            have hnum : f {(0 : Fin 2)} + f ({1} : Finset (Fin 2)) -
                f ({1} : Finset (Fin 2)) = f {(0 : Fin 2)} := by ring
            rw [hnum, div_self he_pos.ne']
          · simp only [Fin.mk_one, Fin.isValue] at he_pos ⊢
            rw [hcomp1, marginalReturn_def, hins1, ← hsum_eq]
            have hnum : f {(0 : Fin 2)} + f ({1} : Finset (Fin 2)) -
                f {(0 : Fin 2)} = f ({1} : Finset (Fin 2)) := by ring
            rw [hnum, div_self he_pos.ne']
        · have ⟨e, he⟩ := hact
          have he_pos : 0 < f {e} := (Finset.mem_filter.mp he).2
          calc
            (Finset.univ.filter (fun x : Fin 2 ↦ 0 < f {x})).inf' hact
                (fun x ↦ marginalReturn f x (Finset.univ \ {x}) / f {x})
                ≤ marginalReturn f e (Finset.univ \ {e}) / f {e} :=
              Finset.inf'_le _ he
            _ ≤ 1 := by
              rw [div_le_one he_pos]
              calc
                marginalReturn f e (Finset.univ \ {e})
                    ≤ marginalReturn f e ∅ :=
                  hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
                _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
      · rfl
    linarith
  have hbound := thm_combined_curvature_greedy_bound hf (k := 1)
    (greedyFamilyOut_isGreedyFamilyRun (csi f) Finset.univ
      {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}) hcard
  exact ⟨f, A_star, hf, hcurv, hcard, hcsi_pos, by simpa using hbound⟩

/-- **Non-vacuity witness on `Fin 3` (`k = 2`)**: there exists a normalized monotone submodular
function `f : Finset (Fin 3) → ℝ` with `0 < Optimization.restrictedCurvature f 4`, `k = 2`,
`A_star = {0, 1}` (`A_star.card = 2`, `csi f A_star = 1 > 0`), satisfying every hypothesis and
conclusion of `thm_combined_curvature_greedy_bound`. -/
theorem exists_nontrivial_csi_greedy_guarantee_witness_fin_three :
    ∃ (f : Finset (Fin 3) → ℝ) (A_star : Finset (Fin 3)),
      IsPolymatroidFn f ∧
      0 < Optimization.restrictedCurvature f 4 ∧
      A_star.card = 2 ∧
      0 < csi f A_star ∧
      (1 - 1 / Real.exp 1) * csi f A_star -
          (2 : ℝ) * (Optimization.restrictedCurvature f 4 * Optimization.maxSingleton f) /
            Real.exp 1 ≤
        csi f (greedyFamilyOut (csi f) Finset.univ
          {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}) := by
  let f : Finset (Fin 3) → ℝ := fun S ↦
    if S.card = 0 then 0 else if S.card = 1 then 1 else 3 / 2
  have hf : IsPolymatroidFn f := by
    refine ⟨by simp [f], ?_, ?_⟩
    · intro A B hAB
      have hcard := Finset.card_le_card hAB
      dsimp only [f]
      split_ifs <;> first | (norm_num; done) | omega
    · rw [TauCeti.isSubmodular_def]
      intro A B
      have hcard_eq : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
        Finset.card_union_add_card_inter A B
      have hleA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have hleB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have hA3 : A.card ≤ 3 := (Finset.card_le_univ A).trans_eq (by decide)
      have hB3 : B.card ≤ 3 := (Finset.card_le_univ B).trans_eq (by decide)
      dsimp only [f]
      split_ifs <;> first | (norm_num; done) | omega
  have hcurv : 0 < Optimization.restrictedCurvature f 4 := by
    have hge : 1 - marginalReturn f 2 ({0, 1} : Finset (Fin 3)) / f {2} ≤
        Optimization.restrictedCurvature f 4 := by
      have hcard_lt : ({0, 1} : Finset (Fin 3)).card < 4 := by decide
      have hnot : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
      have hpos : 0 < f {2} := by simp [f]
      let p : Finset (Fin 3) × Fin 3 := ({0, 1}, 2)
      let S := ((Finset.univ : Finset (Finset (Fin 3))) ×ˢ (Finset.univ : Finset (Fin 3))).filter
        (fun q ↦ q.1.card < 4 ∧ q.2 ∉ q.1 ∧ 0 < f {q.2})
      have hpS : p ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hcard_lt, hnot, hpos⟩
      have hne : S.Nonempty := ⟨p, hpS⟩
      rw [Optimization.restrictedCurvature_def]
      split_ifs with hne'
      · exact sub_le_sub_left (Finset.inf'_le (fun q ↦ marginalReturn f q.2 q.1 / f {q.2}) hpS) 1
      · exact False.elim (hne' hne)
    have hmr : marginalReturn f 2 ({0, 1} : Finset (Fin 3)) = 0 := by
      rw [marginalReturn_def]
      have hc1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have hc2 : (insert (2 : Fin 3) ({0, 1} : Finset (Fin 3))).card = 3 := by decide
      dsimp only [f]
      rw [hc1, hc2]
      norm_num
    have hf2 : f {2} = 1 := by simp [f]
    rw [hmr, hf2, zero_div, sub_zero] at hge
    linarith
  let A_star : Finset (Fin 3) := {(0 : Fin 3), 1}
  have hcard : A_star.card = 2 := by decide
  have hcsi_pos : 0 < csi f A_star := by
    rw [csi_eq_sub_univ]
    have hcA : A_star.card = 2 := by decide
    have hcAc : (Finset.univ \ A_star).card = 1 := by decide
    have hcV : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    dsimp only [f]
    rw [hcA, hcAc, hcV]
    norm_num
  have hbound := thm_combined_curvature_greedy_bound hf (k := 2)
    (greedyFamilyOut_isGreedyFamilyRun (csi f) Finset.univ
      {S : Finset (Fin 3) | S ⊆ Finset.univ ∧ S.card ≤ 2}) hcard
  exact ⟨f, A_star, hf, hcurv, hcard, hcsi_pos, by simpa using hbound⟩

end Witnesses

end Papers.arxiv_2605_24779
