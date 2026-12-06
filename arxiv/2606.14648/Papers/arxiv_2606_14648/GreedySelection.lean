module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Chumpitaz-Flores, My Duong, Juan S.
   Borrero, Kaixun Hua, "Which Directions Matter? Sparse Design for Affine Robust Optimization",
   arXiv:2606.14648 (v1), https://arxiv.org/abs/2606.14648v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14648.Formulation
public import Papers.arxiv_2606_14648.Certificates
public import PaperLib.Optimization.SubmodularityRatio.Greedy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy Selection Algorithm, Guarantees, and Inexact Analysis (`arXiv:2606.14648v1`)

Lean 4 formalization under standard Lean axioms of Sections 4.1–4.3, Appendices C.5 and C.8, and
Appendix E of Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero,
and Kaixun Hua, *Which Directions Matter? Sparse Design for Affine Robust Optimization*
(`arXiv:2606.14648v1`, <https://arxiv.org/abs/2606.14648v1>).

## Main declarations

- **Support coverage submodularity**: `Papers.arxiv_2606_14648.isSubmodular_dirSupport`,
  `Papers.arxiv_2606_14648.isSubmodular_supportCoverage`,
  `Papers.arxiv_2606_14648.isPolymatroidFn_supportCoverage`.
- **Greedy coverage & value-gap bound**: `Papers.arxiv_2606_14648.greedyCoverageSet`,
  `Papers.arxiv_2606_14648.greedyCoverageSet_zero`,
  `Papers.arxiv_2606_14648.card_greedyCoverageSet_le`,
  `Papers.arxiv_2606_14648.supportCoverage_greedyCoverageSet_poly_ge`,
  `Papers.arxiv_2606_14648.supportCoverage_greedyCoverageSet_ge`,
  `Papers.arxiv_2606_14648.optValGap_greedyCoverageSet_le`.
- **Adaptive greedy & worst-case baseline**: `Papers.arxiv_2606_14648.AdaptiveGreedyState`,
  `Papers.arxiv_2606_14648.canonicalRobustMinimizer`,
  `Papers.arxiv_2606_14648.adaptiveGreedyStep`, `Papers.arxiv_2606_14648.adaptiveGreedyState`,
  `Papers.arxiv_2606_14648.adaptiveGreedyRun`, `Papers.arxiv_2606_14648.card_adaptiveGreedy_le`,
  `Papers.arxiv_2606_14648.optVal_eq_of_adaptiveGreedy_stopped`,
  `Papers.arxiv_2606_14648.literalPostInsertStopped`,
  `Papers.arxiv_2606_14648.postInsert_stopping_counterexample`,
  `Papers.arxiv_2606_14648.maxAlignDeficit`, `Papers.arxiv_2606_14648.greedyMaxGapStep`,
  `Papers.arxiv_2606_14648.exists_mem_greedyMaxGapStep`,
  `Papers.arxiv_2606_14648.greedyMaxGapSet`, `Papers.arxiv_2606_14648.card_greedyMaxGapSet_le`.
- **Inexact greedy, stopping rule & witness**: `Papers.arxiv_2606_14648.IsInexactGreedySeq`,
  `Papers.arxiv_2606_14648.card_le_of_isInexactGreedySeq`,
  `Papers.arxiv_2606_14648.inexact_greedy_poly_bound`,
  `Papers.arxiv_2606_14648.inexact_greedy_exp_bound`,
  `Papers.arxiv_2606_14648.supportCoverage_inexact_greedy_poly_bound`,
  `Papers.arxiv_2606_14648.supportCoverage_inexact_greedy_exp_bound`,
  `Papers.arxiv_2606_14648.inexactGreedy_of_additive_oracle_error`,
  `Papers.arxiv_2606_14648.optValGap_le_tau_of_stopping_rule`,
  `Papers.arxiv_2606_14648.exists_fin_two_greedy_witness`.

## Source correspondence

`arXiv:2606.14648v1`: Section 4.1 (`content/1_Method.tex`, `\eqref{eq:F}`, Proposition
`\ref{prop:submod}`) & Appendix C.5 (`content/0_appendix_theo_1.tex`);
Section 4.2 (`\label{sec:alg}`, Algorithm `\ref{alg:greedy}`, Remark `\ref{rmk:greedy-maxgap}`);
Section 4.3 (Theorem `\ref{thm:greedy}`, Remark `\ref{rmk:selection-vs-cert}`) & Appendix C.8;
Appendix E (`content/0_appendix_theo_2.tex`, Assumption `\ref{asp:inexact}`,
Theorem `\ref{thm:greedy-inexact}`, Remark `\ref{rmk:oracle-to-rhoeps}`, and certified stopping
rule).

## Formalization Notes

- **Post-insertion stopping check in `arXiv:2606.14648v1`, Algorithm `\ref{alg:greedy}`
  (`content/1_Method.tex`, lines 471–472)**: Line 8 updates $S \gets S \cup \{i_t\}$ before line 9
  tests $\Delta_S(s_t) = 0$ and zero marginal gains in $F$, where $s_t = q(x_t)$ comes from a
  minimizer $x_t \in \mathrm{Argmin}_{x \in X} \Phi_S(x)$ of the *pre-insertion* subset $S$
  (contrast line 88). Testing `literalPostInsertStopped` on $S' = S \cup \{i_t\}$ without
  re-solving triggers at $t = 1$ on the convex compact interval $X = [-1, 1]$
  (`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`) with $b(x) = x / 2$,
  $q(x) = (1 - x, 1 + x)$, $d_0 = (1, 0)$, $d_1 = (0, 1)$, $r = 1$: at $S = \emptyset$, $x_0 = -1$
  minimizes $\Phi_\emptyset$ on $X$ (value $-1 / 2$) giving $s_0 = (2, 0)$, greedy marginal gain
  on $\{s_0\}$ uniquely selects $i_0 = 0$ ($S' = \{0\}$), and $\Delta_{\{0\}}(s_0) = 0$ with zero
  remaining marginal gains on $\{s_0\}$, yet
  $\inf_{x \in X} \Phi_{\{0\}}(x) = 1 / 2 < 1 = \inf_{x \in X} \Phi_{[2]}(x)$
  (`Papers.arxiv_2606_14648.postInsert_stopping_counterexample`). Testing the stopping rule on
  $S_t$ before insertion (`Papers.arxiv_2606_14648.adaptiveGreedyStep`) restores exact equality
  (`Papers.arxiv_2606_14648.optVal_eq_of_adaptiveGreedy_stopped`).
-/

public section
noncomputable section

open Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2606_14648

/-! ### Support Coverage Submodularity -/

section SupportCoverage

private lemma dirSupport_insert {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (j : Fin N) (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) :
    dirSupport d (insert j S) s = max (dirSupport d S s) ⟪d j, s⟫_ℝ := by
  refine le_antisymm ?_ (max_le (dirSupport_mono d (Finset.subset_insert j S) s)
    (inner_le_dirSupport d s (Finset.mem_insert_self j S)))
  rw [dirSupport_le_iff]
  refine ⟨le_trans (dirSupport_nonneg d S s) (le_max_left _ _), fun i hi ↦ ?_⟩
  rcases Finset.mem_insert.mp hi with rfl | hiS
  · exact le_max_right _ _
  · exact (inner_le_dirSupport d s hiS).trans (le_max_left _ _)
private lemma dirSupport_singleton {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (j : Fin N) (s : EuclideanSpace ℝ (Fin p)) : dirSupport d {j} s = max 0 ⟪d j, s⟫_ℝ := by
  rw [← Finset.insert_empty, dirSupport_insert, dirSupport_empty]
private lemma dirSupport_fin2_univ {p : ℕ} (d : Fin 2 → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin p)) :
    dirSupport d Finset.univ s = max (max 0 ⟪d 0, s⟫_ℝ) ⟪d 1, s⟫_ℝ := by
  rw [(by decide : (Finset.univ : Finset (Fin 2)) = insert 1 {0}),
    dirSupport_insert, dirSupport_singleton]
private lemma supportCoverage_singleton_dirs {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) :
    supportCoverage d {s} S = dirSupport d S s := by simp [supportCoverage_def]

/-- For each fixed direction `s`, `S ↦ dirSupport d S s` is submodular. -/
lemma isSubmodular_dirSupport {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin p)) : TauCeti.IsSubmodular (fun S ↦ dirSupport d S s) := by
  rw [isSubmodular_iff_marginalReturn_antitone]; intro A B hAB j _
  simp only [marginalReturn_def, dirSupport_insert]
  have hmono : dirSupport d A s ≤ dirSupport d B s := dirSupport_mono d hAB s
  rw [sub_le_iff_le_add, max_le_iff]
  exact ⟨by linarith [le_max_left (dirSupport d A s) ⟪d j, s⟫_ℝ],
    by linarith [le_max_right (dirSupport d A s) ⟪d j, s⟫_ℝ]⟩

/-- Submodularity of the support coverage objective `supportCoverage d T`. -/
theorem isSubmodular_supportCoverage {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : TauCeti.IsSubmodular (supportCoverage d T) := by
  rw [isSubmodular_iff_marginalReturn_antitone]; intro A B hAB j hj
  simp only [marginalReturn_def, supportCoverage_def, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg T.card))
  simpa only [marginalReturn_def] using
    (isSubmodular_dirSupport d s).marginalReturn_le_of_subset hAB hj

/-- `supportCoverage d T` is a polymatroid rank function (normalized, monotone, submodular). -/
lemma isPolymatroidFn_supportCoverage {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : IsPolymatroidFn (supportCoverage d T) :=
  ⟨supportCoverage_empty d T, monotone_supportCoverage d T, isSubmodular_supportCoverage d T⟩

end SupportCoverage

/-! ### Greedy Selection, `(1 - 1 / e)` Guarantee, and Surrogate Value-Gap Bound -/

section GreedySelection

/-- `B`-step greedy coverage subset maximizing marginal gains of `supportCoverage d T`. -/
def greedyCoverageSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (B : ℕ) : Finset (Fin N) :=
  greedyPoolSet (fun i S ↦ supportCoverage d T (insert i S)) Finset.univ B
lemma greedyCoverageSet_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (B : ℕ) : greedyCoverageSet d T B =
      greedyPoolSet (fun i S ↦ supportCoverage d T (insert i S)) Finset.univ B := by rfl
@[simp] lemma greedyCoverageSet_zero {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : greedyCoverageSet d T 0 = ∅ := by
  rw [greedyCoverageSet_def, greedyPoolSet_zero]

/-- Cardinality feasibility of `greedyCoverageSet d T B`: `(greedyCoverageSet d T B).card ≤ B`. -/
theorem card_greedyCoverageSet_le {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (B : ℕ) : (greedyCoverageSet d T B).card ≤ B := by
  rw [greedyCoverageSet_def]; exact card_greedyPoolSet_le _ Finset.univ B

/-- Polynomial greedy guarantee `(1 - (1 - 1 / B) ^ B)` for `supportCoverage d T` when `1 ≤ B`. -/
theorem supportCoverage_greedyCoverageSet_poly_ge {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (T : Finset (EuclideanSpace ℝ (Fin p)))
    {B : ℕ} (hB : 1 ≤ B) {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * supportCoverage d T SStar ≤
      supportCoverage d T (greedyCoverageSet d T B) := by
  have h := (greedy_approx_of_submodularityRatio (supportCoverage_empty d T)
    (monotone_supportCoverage d T) Finset.univ hB (Finset.subset_univ SStar) hSStar).1
  rwa [(monotone_supportCoverage d T).submodularityRatio_eq_one_of_isSubmodular
    (isSubmodular_supportCoverage d T) _ hB, ← greedyCoverageSet_def] at h

/-- Classical `(1 - exp (-1))` greedy approximation guarantee for `supportCoverage d T` across
all budgets `B : ℕ` (both `B = 0` and `B ≥ 1`) and all `SStar` with `SStar.card ≤ B`. -/
theorem supportCoverage_greedyCoverageSet_ge {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (T : Finset (EuclideanSpace ℝ (Fin p)))
    (B : ℕ) {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) :
    (1 - Real.exp (-1)) * supportCoverage d T SStar ≤
      supportCoverage d T (greedyCoverageSet d T B) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hSStar)]
  · have h := (greedy_approx_of_submodularityRatio (supportCoverage_empty d T)
      (monotone_supportCoverage d T) Finset.univ hB (Finset.subset_univ SStar) hSStar).2
    rwa [(monotone_supportCoverage d T).submodularityRatio_eq_one_of_isSubmodular
      (isSubmodular_supportCoverage d T) _ hB, ← greedyCoverageSet_def] at h

/-- End-to-end greedy value-gap bound combining `supportCoverage_greedyCoverageSet_ge` with the
surrogate-to-value-gap certificate under an `eps`-net `T` of `prob.q '' prob.X`. -/
theorem optValGap_greedyCoverageSet_le {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ)
    (hnet : IsENet prob.d eps (prob.q '' prob.X) T) {eta : ℝ} (heta : 0 ≤ eta)
    (B : ℕ) {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) :
    optValGap prob (greedyCoverageSet prob.d T B) ≤
      prob.r * ((T.card : ℝ) / localOccupancy prob.d T eta *
        (supportCoverage prob.d T Finset.univ -
          (1 - Real.exp (-1)) * supportCoverage prob.d T SStar) + 2 * eta + 2 * eps) := by
  have hcov := supportCoverage_greedyCoverageSet_ge prob.d T B hSStar
  have hocc : 0 ≤ (T.card : ℝ) / localOccupancy prob.d T eta :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (show supportCoverage prob.d T Finset.univ -
      supportCoverage prob.d T (greedyCoverageSet prob.d T B) ≤ supportCoverage prob.d T Finset.univ
      - (1 - Real.exp (-1)) * supportCoverage prob.d T SStar by linarith) hocc
  exact (optValGap_le_surrogateGap_add prob (greedyCoverageSet prob.d T B) T eps hnet heta).trans
    (mul_le_mul_of_nonneg_left (by linarith) prob.r_nonneg)

end GreedySelection

/-! ### Oracle-Assisted Adaptive Greedy Loop and Worst-Case Gap Baseline -/

section AdaptiveGreedy

/-- State of the oracle-assisted adaptive greedy procedure, recording the selected subset `S`,
revealed direction set `T`, and early-stopping flag `stopped`. -/
@[ext] structure AdaptiveGreedyState (p N : ℕ) where
  /-- Current selected dictionary subset `S`. -/ S : Finset (Fin N)
  /-- Current accumulated set of revealed directions `T`. -/ T : Finset (EuclideanSpace ℝ (Fin p))
  /-- Certifiable early-stopping indicator. -/ stopped : Bool

/-- Canonical subproblem minimizer selector on `prob.X` for a subset `S`. -/
def canonicalRobustMinimizer {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) : EuclideanSpace ℝ (Fin n) :=
  Classical.choose (exists_isMinOn_robustObj prob S)
lemma canonicalRobustMinimizer_mem {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) : canonicalRobustMinimizer prob S ∈ prob.X :=
  (Classical.choose_spec (exists_isMinOn_robustObj prob S)).1
lemma canonicalRobustMinimizer_isMinOn {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) : IsMinOn (robustObj prob S) prob.X (canonicalRobustMinimizer prob S) :=
  (Classical.choose_spec (exists_isMinOn_robustObj prob S)).2

/-- Single iteration of the oracle-assisted adaptive greedy loop: given a minimizer selector
`solve`, if `st.stopped` is `true` the state is unchanged; otherwise `s_t = prob.q (solve st.S)`
is inserted into `st.T` to form `T'`, stopping early when `alignDeficit prob.d st.S s_t = 0` and
no atom strictly improves `supportCoverage prob.d T'`, and otherwise inserting a greedy atom. -/
def adaptiveGreedyStep {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n))
    (st : AdaptiveGreedyState p N) : AdaptiveGreedyState p N := by
  classical
  exact if st.stopped then st
  else
    let s_t := prob.q (solve st.S)
    let T' := insert s_t st.T
    if alignDeficit prob.d st.S s_t = 0 ∧
        ∀ i : Fin N, supportCoverage prob.d T' (insert i st.S) ≤ supportCoverage prob.d T' st.S
    then ⟨st.S, T', true⟩
    else ⟨greedyPoolStep (fun i S ↦ supportCoverage prob.d T' (insert i S))
      (Finset.univ \ st.S) st.S, T', false⟩

private lemma card_adaptiveGreedyStep_le {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) (st : AdaptiveGreedyState p N) :
    (adaptiveGreedyStep prob solve st).S.card ≤ st.S.card + 1 := by
  classical dsimp only [adaptiveGreedyStep]; split_ifs
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact card_greedyPoolStep_le _ _ _

/-- Trajectory of states `t ↦ adaptiveGreedyState prob solve t` starting from `(∅, ∅, false)`. -/
def adaptiveGreedyState {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) : ℕ → AdaptiveGreedyState p N
  | 0 => ⟨∅, ∅, false⟩
  | t + 1 => adaptiveGreedyStep prob solve (adaptiveGreedyState prob solve t)
@[simp] lemma adaptiveGreedyState_zero {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) :
    adaptiveGreedyState prob solve 0 = ⟨∅, ∅, false⟩ := by rfl
lemma adaptiveGreedyState_succ {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    adaptiveGreedyState prob solve (t + 1) =
      adaptiveGreedyStep prob solve (adaptiveGreedyState prob solve t) := by rfl

/-- Output state after running at most `B` steps of the oracle-assisted adaptive greedy loop. -/
@[expose] def adaptiveGreedyRun {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) (B : ℕ) : AdaptiveGreedyState p N :=
  adaptiveGreedyState prob solve B
lemma adaptiveGreedyRun_def {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) (B : ℕ) :
    adaptiveGreedyRun prob solve B = adaptiveGreedyState prob solve B := by rfl

/-- Every run of `adaptiveGreedyRun` up to budget `B` selects at most `B` dictionary atoms. -/
theorem card_adaptiveGreedy_le {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) (B : ℕ) :
    (adaptiveGreedyRun prob solve B).S.card ≤ B := by
  rw [adaptiveGreedyRun_def]; induction B with
  | zero => simp
  | succ t ih =>
    rw [adaptiveGreedyState_succ]
    exact (card_adaptiveGreedyStep_le prob solve _).trans (Nat.add_le_add_right ih 1)

/-- Certifiable optimal-value equality upon early stopping: if `solve` returns a minimizer on
`prob.X` for every subset `S` and `adaptiveGreedyRun prob solve B` stops early (`stopped = true`),
then the restricted and full-dictionary optimal robust values coincide. -/
theorem optVal_eq_of_adaptiveGreedy_stopped {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (solve : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) (hmem : ∀ S, solve S ∈ prob.X)
    (hmin : ∀ S, IsMinOn (robustObj prob S) prob.X (solve S))
    (B : ℕ) (hstop : (adaptiveGreedyRun prob solve B).stopped = true) :
    sInf (robustObj prob Finset.univ '' prob.X) =
      sInf (robustObj prob (adaptiveGreedyRun prob solve B).S '' prob.X) := by
  rw [adaptiveGreedyRun_def] at hstop ⊢; induction B with
  | zero => simp at hstop
  | succ t ih =>
    rw [adaptiveGreedyState_succ] at hstop ⊢; set st := adaptiveGreedyState prob solve t
    by_cases hprev : st.stopped = true
    · rw [(by classical simp [adaptiveGreedyStep, hprev] : adaptiveGreedyStep prob solve st = st)]
      exact ih hprev
    · have hnot : st.stopped = false := Bool.eq_false_iff.mpr hprev
      classical
      have hcond : alignDeficit prob.d st.S (prob.q (solve st.S)) = 0 ∧
          ∀ i : Fin N, supportCoverage prob.d (insert (prob.q (solve st.S)) st.T) (insert i st.S) ≤
            supportCoverage prob.d (insert (prob.q (solve st.S)) st.T) st.S := by
        by_contra hc; simp [adaptiveGreedyStep, hnot, hc] at hstop
      rw [(by simp [adaptiveGreedyStep, hnot, hcond] : (adaptiveGreedyStep prob solve st).S = st.S)]
      exact optVal_eq_of_alignDeficit_eq_zero prob st.S (hmem st.S) (hmin st.S) hcond.1

/-- Literal post-insertion stopping predicate: after inserting `i_t` into `S` to form
`S' = insert i_t S`, testing `alignDeficit d S' s_t = 0` at pre-insertion direction `s_t` and
zero marginal gains in `supportCoverage d (insert s_t T)` at `S'`. -/
@[expose] def literalPostInsertStopped {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) (i_t : Fin N)
    (s_t : EuclideanSpace ℝ (Fin p)) : Prop :=
  alignDeficit d (insert i_t S) s_t = 0 ∧
    ∀ i ∉ insert i_t S, supportCoverage d (insert s_t T) (insert i (insert i_t S)) -
      supportCoverage d (insert s_t T) (insert i_t S) = 0
lemma literalPostInsertStopped_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) (i_t : Fin N)
    (s_t : EuclideanSpace ℝ (Fin p)) : literalPostInsertStopped d T S i_t s_t =
      (alignDeficit d (insert i_t S) s_t = 0 ∧
        ∀ i ∉ insert i_t S, supportCoverage d (insert s_t T) (insert i (insert i_t S)) -
          supportCoverage d (insert s_t T) (insert i_t S) = 0) := by rfl
@[simp, grind =] lemma literalPostInsertStopped_iff {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) (i_t : Fin N)
    (s_t : EuclideanSpace ℝ (Fin p)) : literalPostInsertStopped d T S i_t s_t ↔
      alignDeficit d (insert i_t S) s_t = 0 ∧
        ∀ i ∉ insert i_t S, supportCoverage d (insert s_t T) (insert i (insert i_t S)) -
          supportCoverage d (insert s_t T) (insert i_t S) = 0 := Iff.rfl

private lemma isLeast_image_of_isMinOn_greedy {α : Type*} {X : Set α} {f : α → ℝ} {x : α}
    (hx : x ∈ X) (hmin : IsMinOn f X x) : IsLeast (f '' X) (f x) :=
  ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

/-- Convex-domain counterexample showing that testing `literalPostInsertStopped` on `S' = {0}` at
pre-insertion direction `s₀ = prob.q x₀` on the convex compact interval
`prob.X = Metric.closedBall 0 1` (`[-1, 1]`) fails to certify value equality (`1 / 2 < 1`). -/
theorem postInsert_stopping_counterexample :
    ∃ (prob : AffineRobustProblem 1 2 2) (x₀ : EuclideanSpace ℝ (Fin 1)),
      prob.X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧ Convex ℝ prob.X ∧
        x₀ ∈ prob.X ∧ IsMinOn (robustObj prob ∅) prob.X x₀ ∧
        greedyPoolStep (fun i S ↦ supportCoverage prob.d {prob.q x₀} (insert i S))
          (Finset.univ \ ∅) ∅ = {0} ∧ literalPostInsertStopped prob.d ∅ ∅ 0 (prob.q x₀) ∧
        sInf (robustObj prob {0} '' prob.X) = 1 / 2 ∧
        sInf (robustObj prob Finset.univ '' prob.X) = 1 ∧
        sInf (robustObj prob {0} '' prob.X) < sInf (robustObj prob Finset.univ '' prob.X) := by
  let d : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1]]
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hmem_X (y : EuclideanSpace ℝ (Fin 1)) : y ∈ X ↔ -1 ≤ y 0 ∧ y 0 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 = y 0 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hnorm : ‖y‖ ≤ 1 ↔ y 0 ^ 2 ≤ 1 := ⟨fun h ↦ hsq ▸ pow_le_one₀ (norm_nonneg y) h,
      fun h ↦ (sq_le_sq₀ (norm_nonneg y) zero_le_one).mp (by simpa [hsq] using h)⟩
    rw [hnorm, sq_le_one_iff_abs_le_one, abs_le]
  let prob : AffineRobustProblem 1 2 2 :=
    { X := X, nonempty_X := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      isCompact_X := isCompact_closedBall 0 1, b := fun x ↦ x 0 / 2
      continuousOn_b := ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).div_const 2).continuousOn
      q := fun x ↦ (1 - x 0) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 + x 0) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
      continuousOn_q := Continuous.continuousOn (by
        have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
          PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
        exact ((continuous_const.sub h0).smul continuous_const).add
          ((continuous_const.add h0).smul continuous_const))
      d := d, r := 1, r_pos := zero_lt_one }
  have hin0 (s : EuclideanSpace ℝ (Fin 2)) : ⟪d 0, s⟫_ℝ = s 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [d, dotProduct, Fin.sum_univ_two]
  have hin1 (s : EuclideanSpace ℝ (Fin 2)) : ⟪d 1, s⟫_ℝ = s 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [d, dotProduct, Fin.sum_univ_two]
  have hds0 (s) : dirSupport d {0} s = max 0 (s 0) := by rw [dirSupport_singleton, hin0]
  have hds1 (s) : dirSupport d {1} s = max 0 (s 1) := by rw [dirSupport_singleton, hin1]
  have hdsU (s) : dirSupport d Finset.univ s = max (max 0 (s 0)) (s 1) := by
    rw [dirSupport_fin2_univ, hin0, hin1]
  let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[-1]
  let x₁ : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let xMid : EuclideanSpace ℝ (Fin 1) := 0
  have hx₀_min : IsMinOn (robustObj prob ∅) prob.X x₀ := fun y hy ↦ by
    change x₀ 0 / 2 + 1 * dirSupport d ∅ (prob.q x₀) ≤ y 0 / 2 + 1 * dirSupport d ∅ (prob.q y)
    simp only [dirSupport_empty, mul_zero, add_zero]; norm_num [x₀]; linarith [((hmem_X y).mp hy).1]
  have hq0 (y : EuclideanSpace ℝ (Fin 1)) : (prob.q y) 0 = 1 - y 0 := by simp [prob]
  have hq1 (y : EuclideanSpace ℝ (Fin 1)) : (prob.q y) 1 = 1 + y 0 := by simp [prob]
  have hs₀_0 : (prob.q x₀) 0 = 2 := by rw [hq0]; norm_num [x₀]
  have hs₀_1 : (prob.q x₀) 1 = 0 := by rw [hq1]; norm_num [x₀]
  have hcov0 : supportCoverage prob.d {prob.q x₀} {0} = 2 := by
    rw [supportCoverage_singleton_dirs, hds0, hs₀_0]; norm_num
  have hcov1 : supportCoverage prob.d {prob.q x₀} {1} = 0 := by
    rw [supportCoverage_singleton_dirs, hds1, hs₀_1]; norm_num
  have hcovU : supportCoverage prob.d {prob.q x₀} Finset.univ = 2 := by
    rw [supportCoverage_singleton_dirs, hdsU, hs₀_0, hs₀_1]; norm_num
  have hgreedy : greedyPoolStep (fun i S ↦ supportCoverage prob.d {prob.q x₀} (insert i S))
      (Finset.univ \ ∅) ∅ = {0} := by
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep
      (score := fun i S ↦ supportCoverage prob.d {prob.q x₀} (insert i S))
      (D := Finset.univ \ ∅) (S := ∅) ⟨0, by simp⟩
    fin_cases m
    · simpa using hm_eq
    · have h01 := hm_max 0 (by simp)
      simp only [Finset.insert_empty, Fin.mk_one] at h01; linarith [hcov0, hcov1]
  have hstop : literalPostInsertStopped prob.d ∅ ∅ 0 (prob.q x₀) := by
    refine ⟨?_, fun i hi ↦ ?_⟩
    · change alignDeficit d (insert 0 ∅) (prob.q x₀) = 0
      rw [Finset.insert_empty, alignDeficit_def, hdsU, hds0, hs₀_0, hs₀_1]; norm_num
    · simp only [Finset.insert_empty] at hi ⊢
      fin_cases i
      · exact absurd (Finset.mem_singleton_self 0) hi
      · simp only [Fin.mk_one, (by decide : ({1, 0} : Finset (Fin 2)) = Finset.univ), hcovU,
          hcov0, sub_self]
  have hx₁_val : robustObj prob {0} x₁ = 1 / 2 := by
    change x₁ 0 / 2 + 1 * dirSupport d {0} (prob.q x₁) = 1 / 2; rw [hds0, hq0]; norm_num [x₁]
  have hx₁_min : IsMinOn (robustObj prob {0}) prob.X x₁ := fun y hy ↦ by
    change robustObj prob {0} x₁ ≤ y 0 / 2 + 1 * dirSupport d {0} (prob.q y)
    rw [hx₁_val, hds0, hq0]; linarith [((hmem_X y).mp hy).2, le_max_right 0 (1 - y 0)]
  have hS0_inf : sInf (robustObj prob {0} '' prob.X) = 1 / 2 :=
    (hx₁_val ▸ isLeast_image_of_isMinOn_greedy
      ((hmem_X x₁).mpr (by norm_num [x₁])) hx₁_min).csInf_eq
  have hxMid_val : robustObj prob Finset.univ xMid = 1 := by
    change xMid 0 / 2 + 1 * dirSupport d Finset.univ (prob.q xMid) = 1
    rw [hdsU, hq0, hq1]; norm_num [xMid]
  have hxMid_min : IsMinOn (robustObj prob Finset.univ) prob.X xMid := fun y _ ↦ by
    change robustObj prob Finset.univ xMid ≤ y 0 / 2 + 1 * dirSupport d Finset.univ (prob.q y)
    rw [hxMid_val, hdsU, hq0, hq1]
    linarith [(le_max_right 0 (1 - y 0)).trans (le_max_left _ (1 + y 0)),
      le_max_right (max 0 (1 - y 0)) (1 + y 0)]
  have hU_inf : sInf (robustObj prob Finset.univ '' prob.X) = 1 :=
    (hxMid_val ▸ isLeast_image_of_isMinOn_greedy ((hmem_X xMid).mpr (by simp [xMid]))
      hxMid_min).csInf_eq
  exact ⟨prob, x₀, rfl, convex_closedBall 0 1, (hmem_X x₀).mpr (by norm_num [x₀]), hx₀_min,
    hgreedy, hstop, hS0_inf, hU_inf, by linarith⟩

/-- Worst-case directional alignment deficit `max_{s ∈ T} Δ_S(s)` over a finite direction set
`T` (defaulting to `0` when `T = ∅`). -/
def maxAlignDeficit {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) : ℝ :=
  if hT : T.Nonempty then T.sup' hT (alignDeficit d S) else 0
lemma maxAlignDeficit_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) :
    maxAlignDeficit d T S = if hT : T.Nonempty then T.sup' hT (alignDeficit d S) else 0 := by rfl

/-- Single greedy selection step of the worst-case baseline, inserting `i ∈ Finset.univ \ S`
minimizing `max_{s ∈ T} Δ_{S ∪ {i}}(s)` when `Finset.univ \ S` is nonempty. -/
def greedyMaxGapStep {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact if h : (Finset.univ \ S).Nonempty then
    insert (Classical.choose (Finset.exists_min_image (Finset.univ \ S)
      (fun i ↦ maxAlignDeficit d T (insert i S)) h)) S
  else S

/-- When `T` and `Finset.univ \ S` are nonempty, `greedyMaxGapStep d T S` inserts an element
`m ∈ Finset.univ \ S` minimizing `T.sup' hTne (alignDeficit d (insert m S))`. -/
theorem exists_mem_greedyMaxGapStep {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {T : Finset (EuclideanSpace ℝ (Fin p))} (hTne : T.Nonempty)
    {S : Finset (Fin N)} (hS : (Finset.univ \ S).Nonempty) :
    ∃ m ∈ Finset.univ \ S, greedyMaxGapStep d T S = insert m S ∧ ∀ y ∈ Finset.univ \ S,
      T.sup' hTne (alignDeficit d (insert m S)) ≤ T.sup' hTne (alignDeficit d (insert y S)) := by
  classical
  have hmin := Finset.exists_min_image (Finset.univ \ S)
    (fun i ↦ maxAlignDeficit d T (insert i S)) hS
  exact ⟨Classical.choose hmin, (Classical.choose_spec hmin).1, by simp [greedyMaxGapStep, hS],
    fun y hy ↦ by simpa [maxAlignDeficit, hTne] using (Classical.choose_spec hmin).2 y hy⟩

/-- `B`-step worst-case greedy baseline subset, iterating `greedyMaxGapStep` from `∅`. -/
def greedyMaxGapSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : ℕ → Finset (Fin N)
  | 0 => ∅
  | B + 1 => greedyMaxGapStep d T (greedyMaxGapSet d T B)
@[simp] lemma greedyMaxGapSet_zero {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : greedyMaxGapSet d T 0 = ∅ := by rfl
lemma greedyMaxGapSet_succ {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (B : ℕ) :
    greedyMaxGapSet d T (B + 1) = greedyMaxGapStep d T (greedyMaxGapSet d T B) := by rfl

/-- Cardinality feasibility of `greedyMaxGapSet d T B`: `(greedyMaxGapSet d T B).card ≤ B`. -/
theorem card_greedyMaxGapSet_le {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (B : ℕ) : (greedyMaxGapSet d T B).card ≤ B := by
  induction B with
  | zero => simp
  | succ t ih =>
    rw [greedyMaxGapSet_succ]
    refine (?_ : _ ≤ (greedyMaxGapSet d T t).card + 1).trans (Nat.add_le_add_right ih 1)
    classical rw [greedyMaxGapStep]; split_ifs
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _

end AdaptiveGreedy

/-! ### Inexact Greedy Selection and Certified Stopping Rule -/

section InexactGreedy

/-- Per-iteration inexact greedy selection condition: starting from `S 0 = ∅` with
multiplicative suboptimality `rho ∈ [0, 1)` and nonnegative additive error `eps t` for `t < B`,
each iteration increases cardinality by at most `1` and satisfies
`(1 - rho) * (f (insert i (S t)) - f (S t)) - eps t ≤ f (S (t + 1)) - f (S t)`
for all `t < B` and `i : Fin N`. -/
@[expose] def IsInexactGreedySeq {N : ℕ} (f : Finset (Fin N) → ℝ) (S : ℕ → Finset (Fin N))
    (rho : ℝ) (eps : ℕ → ℝ) (B : ℕ) : Prop :=
  S 0 = ∅ ∧ 0 ≤ rho ∧ rho < 1 ∧ (∀ t < B, 0 ≤ eps t) ∧
    (∀ t < B, (S (t + 1)).card ≤ (S t).card + 1) ∧ ∀ t < B, ∀ i : Fin N,
      (1 - rho) * (f (insert i (S t)) - f (S t)) - eps t ≤ f (S (t + 1)) - f (S t)
lemma isInexactGreedySeq_def {N : ℕ} (f : Finset (Fin N) → ℝ) (S : ℕ → Finset (Fin N))
    (rho : ℝ) (eps : ℕ → ℝ) (B : ℕ) : IsInexactGreedySeq f S rho eps B =
      (S 0 = ∅ ∧ 0 ≤ rho ∧ rho < 1 ∧ (∀ t < B, 0 ≤ eps t) ∧
        (∀ t < B, (S (t + 1)).card ≤ (S t).card + 1) ∧ ∀ t < B, ∀ i : Fin N,
          (1 - rho) * (f (insert i (S t)) - f (S t)) - eps t ≤ f (S (t + 1)) - f (S t)) := by rfl
@[simp, grind =] lemma isInexactGreedySeq_iff {N : ℕ} {f : Finset (Fin N) → ℝ}
    {S : ℕ → Finset (Fin N)} {rho : ℝ} {eps : ℕ → ℝ} {B : ℕ} :
    IsInexactGreedySeq f S rho eps B ↔ S 0 = ∅ ∧ 0 ≤ rho ∧ rho < 1 ∧ (∀ t < B, 0 ≤ eps t) ∧
      (∀ t < B, (S (t + 1)).card ≤ (S t).card + 1) ∧ ∀ t < B, ∀ i : Fin N,
        (1 - rho) * (f (insert i (S t)) - f (S t)) - eps t ≤ f (S (t + 1)) - f (S t) := Iff.rfl

/-- Any sequence satisfying `IsInexactGreedySeq` obeys `(S t).card ≤ t` for all `t ≤ B`. -/
lemma card_le_of_isInexactGreedySeq {N : ℕ} {f : Finset (Fin N) → ℝ}
    {S : ℕ → Finset (Fin N)} {rho : ℝ} {eps : ℕ → ℝ} {B : ℕ}
    (hinexact : IsInexactGreedySeq f S rho eps B) {t : ℕ} (ht : t ≤ B) : (S t).card ≤ t := by
  induction t with
  | zero => simp [hinexact.1]
  | succ k ih =>
    have hk : k < B := Nat.lt_of_succ_le ht
    exact (hinexact.2.2.2.2.1 k hk).trans (Nat.add_le_add_right (ih hk.le) 1)

private lemma inexact_greedy_recurrence {G : ℕ → ℝ} {a : ℝ} {eps : ℕ → ℝ} {B : ℕ}
    (ha : 0 ≤ a) (hrec : ∀ t < B, G (t + 1) ≤ a * G t + eps t) :
    ∀ m ≤ B, G m ≤ a ^ m * G 0 + ∑ t ∈ Finset.range m, a ^ (m - 1 - t) * eps t := by
  intro m hm; induction m with
  | zero => simp
  | succ k ih =>
    have hk : k < B := Nat.lt_of_succ_le hm
    have hmul := mul_le_mul_of_nonneg_left (ih hk.le) ha
    have hsum : a * ∑ t ∈ Finset.range k, a ^ (k - 1 - t) * eps t =
        ∑ t ∈ Finset.range k, a ^ ((k + 1) - 1 - t) * eps t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := Finset.mem_range.mp ht
      rw [← mul_assoc, mul_comm a (a ^ (k - 1 - t)), ← pow_succ,
        (by omega : k - 1 - t + 1 = (k + 1) - 1 - t)]
    rw [Finset.sum_range_succ, (by omega : (k + 1) - 1 - k = 0), pow_zero, one_mul]
    have hpow : a * (a ^ k * G 0) = a ^ (k + 1) * G 0 := by rw [pow_succ']; ring
    linarith [hrec k hk]

private lemma inexact_greedy_step_defect {N : ℕ} {f : Finset (Fin N) → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    {S : ℕ → Finset (Fin N)} {rho : ℝ} {eps : ℕ → ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hinexact : IsInexactGreedySeq f S rho eps B)
    {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) {t : ℕ} (ht : t < B) :
    f SStar - f (S (t + 1)) ≤ (1 - (1 - rho) / B) * (f SStar - f (S t)) + eps t := by
  rcases hinexact with ⟨_, hrho0, hrho1, heps, _, hstep⟩
  have h1rho : 0 ≤ 1 - rho := sub_nonneg.mpr hrho1.le
  let R := SStar \ S t
  have hcon_ge : f SStar - f (S t) ≤ contractSetFn f (S t) R := by
    rw [contractSetFn_def]; refine sub_le_sub_right (hf_mono fun x hx ↦ ?_) _
    by_cases hxt : x ∈ S t <;> simp [R, hx, hxt]
  have hcon_sum : contractSetFn f (S t) R ≤ ∑ i ∈ R, (f (insert i (S t)) - f (S t)) :=
    (submodular_le_sum_singleton (contractSetFn_empty_right f (S t)) (hf_sub.contractSetFn (S t))
      R).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [contractSetFn_def, Finset.singleton_union])
  have hmul_sum : (1 - rho) * (f SStar - f (S t)) ≤
      (R.card : ℝ) * ((f (S (t + 1)) - f (S t)) + eps t) := by
    refine (mul_le_mul_of_nonneg_left (hcon_ge.trans hcon_sum) h1rho).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ (by linarith [hstep t ht i] :
      (1 - rho) * (f (insert i (S t)) - f (S t)) ≤ (f (S (t + 1)) - f (S t)) + eps t)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hgain_nonneg : 0 ≤ (f (S (t + 1)) - f (S t)) + eps t := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Subsingleton.elim (S (t + 1)) (S t), sub_self, zero_add]; exact heps t ht
    · let i₀ : Fin N := ⟨0, hN⟩
      linarith [hstep t ht i₀,
        mul_nonneg h1rho (sub_nonneg.mpr (hf_mono (Finset.subset_insert i₀ (S t))))]
  have hcard_le : (R.card : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hSStar
  have hdiv : ((1 - rho) / B) * (f SStar - f (S t)) ≤ (f (S (t + 1)) - f (S t)) + eps t := by
    rw [div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.mpr hB)]
    exact hmul_sum.trans (mul_le_mul_of_nonneg_right hcard_le hgain_nonneg)
  linarith

/-- Polynomial inexact greedy approximation guarantee: for a monotone submodular function `f`
with `f ∅ = 0` and an inexact greedy sequence `S` with parameters `(rho, eps)` over `B ≥ 1`
steps, `f (S B)` is at least
`(1 - (1 - (1 - rho) / B) ^ B) * f SStar - ∑ t ∈ range B, (1 - (1 - rho) / B) ^ (B - 1 - t) * eps t`
for every `SStar` with `SStar.card ≤ B`. -/
theorem inexact_greedy_poly_bound {N : ℕ} {f : Finset (Fin N) → ℝ}
    (hf0 : f ∅ = 0) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    {S : ℕ → Finset (Fin N)} {rho : ℝ} {eps : ℕ → ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hinexact : IsInexactGreedySeq f S rho eps B)
    {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) :
    (1 - (1 - (1 - rho) / B) ^ B) * f SStar -
        ∑ t ∈ Finset.range B, (1 - (1 - rho) / B) ^ (B - 1 - t) * eps t ≤ f (S B) := by
  have h1rho_le : 1 - rho ≤ B := by linarith [hinexact.2.1, show (1 : ℝ) ≤ B by exact_mod_cast hB]
  have ha_nonneg : 0 ≤ 1 - (1 - rho) / B :=
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hB)).mpr h1rho_le)
  have hrec := inexact_greedy_recurrence (G := fun t ↦ f SStar - f (S t)) ha_nonneg
    (fun t ht ↦ inexact_greedy_step_defect hf_mono hf_sub hB hinexact hSStar ht) B le_rfl
  rw [hinexact.1, hf0, sub_zero] at hrec; linarith

/-- Exponential inexact greedy approximation guarantee: for a monotone submodular function `f`
with `f ∅ = 0` and an inexact greedy sequence `S` with parameters `(rho, eps)` over `B ≥ 1`
steps, `f (S B)` is at least `(1 - Real.exp (-(1 - rho))) *
f SStar - ∑ t ∈ range B, Real.exp (-((1 - rho) / B) * (B - 1 - t)) * eps t` for every `SStar`
with `SStar.card ≤ B`. -/
theorem inexact_greedy_exp_bound {N : ℕ} {f : Finset (Fin N) → ℝ}
    (hf0 : f ∅ = 0) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    {S : ℕ → Finset (Fin N)} {rho : ℝ} {eps : ℕ → ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hinexact : IsInexactGreedySeq f S rho eps B)
    {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) :
    (1 - Real.exp (-(1 - rho))) * f SStar -
        ∑ t ∈ Finset.range B, Real.exp (-((1 - rho) / B) * (B - 1 - t)) * eps t ≤ f (S B) := by
  have hpoly := inexact_greedy_poly_bound hf0 hf_mono hf_sub hB hinexact hSStar
  have h1rho_le : 1 - rho ≤ B := by linarith [hinexact.2.1, show (1 : ℝ) ≤ B by exact_mod_cast hB]
  have ha_nonneg : 0 ≤ 1 - (1 - rho) / B :=
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hB)).mpr h1rho_le)
  have hmain_le : (1 - Real.exp (-(1 - rho))) * f SStar ≤
      (1 - (1 - (1 - rho) / B) ^ B) * f SStar :=
    mul_le_mul_of_nonneg_right (by linarith [Real.one_sub_div_pow_le_exp_neg h1rho_le])
      (hf0 ▸ hf_mono (Finset.empty_subset SStar))
  have hsum_le : ∑ t ∈ Finset.range B, (1 - (1 - rho) / B) ^ (B - 1 - t) * eps t ≤
      ∑ t ∈ Finset.range B, Real.exp (-((1 - rho) / B) * (B - 1 - t)) * eps t := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htB : t < B := Finset.mem_range.mp ht
    have hbase : 1 - (1 - rho) / B ≤ Real.exp (-((1 - rho) / B)) := by
      linarith [Real.add_one_le_exp (-((1 - rho) / B))]
    have hcast : ((B - 1 - t : ℕ) : ℝ) = (B : ℝ) - 1 - (t : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ha_nonneg hbase _).trans_eq
      (by rw [← Real.exp_nat_mul, hcast, mul_comm])) (hinexact.2.2.2.1 t htB)
  linarith

/-- Specialization of the polynomial inexact greedy bound to `supportCoverage d T`. -/
theorem supportCoverage_inexact_greedy_poly_bound {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (T : Finset (EuclideanSpace ℝ (Fin p)))
    {S : ℕ → Finset (Fin N)} {rho : ℝ} {eps : ℕ → ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hinexact : IsInexactGreedySeq (supportCoverage d T) S rho eps B)
    {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) :
    (1 - (1 - (1 - rho) / B) ^ B) * supportCoverage d T SStar -
        ∑ t ∈ Finset.range B, (1 - (1 - rho) / B) ^ (B - 1 - t) * eps t ≤
      supportCoverage d T (S B) :=
  inexact_greedy_poly_bound (supportCoverage_empty d T) (monotone_supportCoverage d T)
    (isSubmodular_supportCoverage d T) hB hinexact hSStar

/-- Specialization of the exponential inexact greedy bound to `supportCoverage d T`. -/
theorem supportCoverage_inexact_greedy_exp_bound {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (T : Finset (EuclideanSpace ℝ (Fin p)))
    {S : ℕ → Finset (Fin N)} {rho : ℝ} {eps : ℕ → ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hinexact : IsInexactGreedySeq (supportCoverage d T) S rho eps B)
    {SStar : Finset (Fin N)} (hSStar : SStar.card ≤ B) :
    (1 - Real.exp (-(1 - rho))) * supportCoverage d T SStar -
        ∑ t ∈ Finset.range B, Real.exp (-((1 - rho) / B) * (B - 1 - t)) * eps t ≤
      supportCoverage d T (S B) :=
  inexact_greedy_exp_bound (supportCoverage_empty d T) (monotone_supportCoverage d T)
    (isSubmodular_supportCoverage d T) hB hinexact hSStar

/-- Mapping uniform additive oracle evaluation errors to inexact greedy parameters: if at each
step `t < B` an approximate evaluator `fHat t` satisfies `|fHat t A - f A| ≤ δ t` for all `A`,
and `S (t + 1) = insert i_t (S t)` maximizes the approximate marginal gain
`fHat t (insert i (S t)) - fHat t (S t)`, then `IsInexactGreedySeq f S 0 (fun t ↦ 2 * δ t) B`. -/
theorem inexactGreedy_of_additive_oracle_error {N : ℕ}
    (f : Finset (Fin N) → ℝ) (fHat : ℕ → Finset (Fin N) → ℝ)
    (S : ℕ → Finset (Fin N)) (δ : ℕ → ℝ) (B : ℕ) (h0 : S 0 = ∅)
    (herr : ∀ t < B, ∀ A : Finset (Fin N), |fHat t A - f A| ≤ δ t)
    (hstep : ∀ t < B, ∃ i_t : Fin N, S (t + 1) = insert i_t (S t) ∧
      ∀ i : Fin N, fHat t (insert i (S t)) - fHat t (S t) ≤ fHat t (S (t + 1)) - fHat t (S t)) :
    IsInexactGreedySeq f S 0 (fun t ↦ 2 * δ t) B := by
  refine ⟨h0, le_rfl, zero_lt_one, fun t ht ↦ mul_nonneg zero_le_two
    ((abs_nonneg _).trans (herr t ht ∅)), ?_, ?_⟩
  · intro t ht; obtain ⟨i_t, hSt, _⟩ := hstep t ht; rw [hSt]; exact Finset.card_insert_le i_t (S t)
  · intro t ht i; obtain ⟨i_t, hSt, hmax⟩ := hstep t ht
    have hmax_i := hmax i; rw [hSt] at hmax_i ⊢
    linarith [(abs_sub_le_iff.mp (herr t ht (insert i (S t)))).2,
      (abs_sub_le_iff.mp (herr t ht (insert i_t (S t)))).1]

/-- Certified stopping rule: if `T` is an `eps`-net of `prob.q '' prob.X`, the worst-case
empirical alignment deficit on `T` is at most `tau / (2 * prob.r)`, and the net granularity
satisfies `eps ≤ tau / (4 * prob.r)`, then the optimal value gap satisfies
`optValGap prob S ≤ tau`. -/
theorem optValGap_le_tau_of_stopping_rule {n p N : ℕ}
    (prob : AffineRobustProblem n p N) (S : Finset (Fin N))
    (T : Finset (EuclideanSpace ℝ (Fin p))) {eps tau : ℝ}
    (hnet : IsENet prob.d eps (prob.q '' prob.X) T)
    (hgap : T.sup' (hnet.nonempty_of_nonempty (prob.nonempty_X.image prob.q))
      (alignDeficit prob.d S) ≤ tau / (2 * prob.r))
    (heps : eps ≤ tau / (4 * prob.r)) : optValGap prob S ≤ tau := by
  have hr : 0 < prob.r := prob.r_pos
  have hmul := mul_le_mul_of_nonneg_left (show
      T.sup' (hnet.nonempty_of_nonempty (prob.nonempty_X.image prob.q)) (alignDeficit prob.d S) +
        2 * eps ≤ tau / (2 * prob.r) + 2 * (tau / (4 * prob.r)) by linarith) hr.le
  have hid : prob.r * (tau / (2 * prob.r) + 2 * (tau / (4 * prob.r))) = tau := by field_simp; ring
  exact (enet_bridge_optGap prob S T eps hnet).trans (hmul.trans_eq hid)

end InexactGreedy

/-! ### Concrete Non-Vacuity Witness on `witnessProb` -/

section Witness

private lemma inner_witnessDict_greedy (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪witnessDict i, x⟫_ℝ = if i = 0 then 3 * x 0 else -3 * x 0 := by
  fin_cases i
  · change ⟪WithLp.toLp 2 ![3, 0], x⟫_ℝ = _
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  · change ⟪WithLp.toLp 2 ![-3, 0], x⟫_ℝ = _
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma dirSupport_witnessDict_greedy_singleton (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    dirSupport witnessDict {i} x = max 0 (if i = 0 then 3 * x 0 else -3 * x 0) := by
  rw [dirSupport_singleton, inner_witnessDict_greedy]

private lemma dirSupport_witnessDict_greedy_univ (x : EuclideanSpace ℝ (Fin 2)) :
    dirSupport witnessDict Finset.univ x = max (max 0 (3 * x 0)) (-3 * x 0) := by
  rw [dirSupport_fin2_univ, inner_witnessDict_greedy, inner_witnessDict_greedy]; simp

private lemma mem_witnessProb_X_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ witnessProb.X ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact ⟨fun hx ↦ hsq ▸ pow_le_one₀ (norm_nonneg x) hx,
    fun hx ↦ (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa [hsq] using hx)⟩

/-- Nontrivial 2D unit-disk witness exercising `greedyCoverageSet`,
`optValGap_greedyCoverageSet_le`, `adaptiveGreedyRun`, and `optVal_eq_of_adaptiveGreedy_stopped`
on `witnessProb`: budget-`1` greedy coverage uniquely selects `{1}` with `IsENet` value-gap bound,
while the adaptive greedy loop selects `{1}` at step `1` (`stopped = false`) and triggers
certifiable early stopping at step `2` (`stopped = true`), certifying optimal value equality. -/
theorem exists_fin_two_greedy_witness :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin 2)))
      (solve : Finset (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsENet witnessProb.d (9 / 5) (witnessProb.q '' witnessProb.X) T ∧
        greedyCoverageSet witnessProb.d T 1 = {1} ∧
        optValGap witnessProb (greedyCoverageSet witnessProb.d T 1) ≤
          witnessProb.r * ((T.card : ℝ) / localOccupancy witnessProb.d T 0 *
            (supportCoverage witnessProb.d T Finset.univ -
              (1 - Real.exp (-1)) * supportCoverage witnessProb.d T {1}) + 2 * (9 / 5)) ∧
        (∀ S, solve S ∈ witnessProb.X ∧ IsMinOn (robustObj witnessProb S) witnessProb.X (solve S)) ∧
        (adaptiveGreedyRun witnessProb solve 1).S = {1} ∧
        (adaptiveGreedyRun witnessProb solve 1).stopped = false ∧
        (adaptiveGreedyRun witnessProb solve 2).S = {1} ∧
        (adaptiveGreedyRun witnessProb solve 2).stopped = true ∧
        sInf (robustObj witnessProb Finset.univ '' witnessProb.X) = sInf
          (robustObj witnessProb (adaptiveGreedyRun witnessProb solve 2).S '' witnessProb.X) := by
  let tNeg : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 5, 0]
  let tPos : EuclideanSpace ℝ (Fin 2) := !₂[2 / 5, 0]
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := {tNeg, tPos}
  have htNe : tNeg ≠ tPos := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [tNeg, tPos] at h0
  have hd_pm (s s' : EuclideanSpace ℝ (Fin 2)) :
      dictPseudometric witnessDict s s' = 3 * |s 0 - s' 0| := by
    refine le_antisymm ((dictPseudometric_le_iff _ _ _ _).mpr ⟨by positivity, fun i ↦ ?_⟩) ?_
    · fin_cases i <;> (rw [inner_witnessDict_greedy]; simp [abs_mul])
    · simpa [inner_witnessDict_greedy, abs_mul] using
        abs_inner_sub_le_dictPseudometric witnessDict s s' 0
  have hnet : IsENet witnessProb.d (9 / 5) (witnessProb.q '' witnessProb.X) T := by
    rw [isENet_image_iff]; intro x hx
    have hx_sq := (mem_witnessProb_X_iff x).mp hx
    obtain ⟨hx_lo, hx_hi⟩ :=
      abs_le.mp ((sq_le_one_iff_abs_le_one (x 0)).mp (by nlinarith [sq_nonneg (x 1)]))
    rcases le_total (x 0) 0 with hx0 | hx0
    · refine ⟨tNeg, Finset.mem_insert_self tNeg _, ?_⟩
      change dictPseudometric witnessDict x tNeg ≤ 9 / 5; rw [hd_pm]
      linarith [(abs_le.mpr ⟨by norm_num [tNeg]; linarith, by norm_num [tNeg]; linarith⟩ :
        |x 0 - tNeg 0| ≤ 3 / 5)]
    · refine ⟨tPos, Finset.mem_insert_of_mem (Finset.mem_singleton_self tPos), ?_⟩
      change dictPseudometric witnessDict x tPos ≤ 9 / 5; rw [hd_pm]
      linarith [(abs_le.mpr ⟨by norm_num [tPos]; linarith, by norm_num [tPos]; linarith⟩ :
        |x 0 - tPos 0| ≤ 3 / 5)]
  have hcov_T0 : supportCoverage witnessProb.d T {0} = 3 / 5 := by
    change (T.card : ℝ)⁻¹ * ∑ s ∈ T, dirSupport witnessDict {0} s = 3 / 5
    rw [Finset.card_pair htNe, Finset.sum_pair htNe, dirSupport_witnessDict_greedy_singleton,
      dirSupport_witnessDict_greedy_singleton]; norm_num [tNeg, tPos]
  have hcov_T1 : supportCoverage witnessProb.d T {1} = 9 / 10 := by
    change (T.card : ℝ)⁻¹ * ∑ s ∈ T, dirSupport witnessDict {1} s = 9 / 10
    rw [Finset.card_pair htNe, Finset.sum_pair htNe, dirSupport_witnessDict_greedy_singleton,
      dirSupport_witnessDict_greedy_singleton]; norm_num [tNeg, tPos]
  have hgreedy_T : greedyCoverageSet witnessProb.d T 1 = {1} := by
    rw [greedyCoverageSet_def, greedyPoolSet_def, greedyPoolSeq_succ, greedyPoolSeq_zero]
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep
      (score := fun i S ↦ supportCoverage witnessProb.d T (insert i S))
      (D := Finset.univ) (S := ∅) ⟨0, Finset.mem_univ 0⟩
    fin_cases m
    · have h10 := hm_max 1 (Finset.mem_univ 1)
      simp only [Finset.insert_empty, Fin.zero_eta] at h10; linarith [hcov_T0, hcov_T1]
    · simpa using hm_eq
  have hgap_bound : optValGap witnessProb (greedyCoverageSet witnessProb.d T 1) ≤
      witnessProb.r * ((T.card : ℝ) / localOccupancy witnessProb.d T 0 *
        (supportCoverage witnessProb.d T Finset.univ -
          (1 - Real.exp (-1)) * supportCoverage witnessProb.d T {1}) + 2 * (9 / 5)) := by
    simpa using optValGap_greedyCoverageSet_le witnessProb T (9 / 5) hnet
      (eta := 0) le_rfl 1 (SStar := {1}) (by simp)
  let xEmpty : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 5, -4 / 5]
  let xOne : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  let solve : Finset (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun S ↦
    if S = ∅ then xEmpty else if S = {1} then xOne else canonicalRobustMinimizer witnessProb S
  have hb_eq (y : EuclideanSpace ℝ (Fin 2)) : witnessProb.b y = 3 * y 0 + 4 * y 1 := by
    change ⟪WithLp.toLp 2 ![3, 4], y⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hsolve (S) : solve S ∈ witnessProb.X ∧
      IsMinOn (robustObj witnessProb S) witnessProb.X (solve S) := by
    by_cases hS0 : S = ∅
    · subst hS0; simp only [solve, ↓reduceIte]
      refine ⟨(mem_witnessProb_X_iff xEmpty).mpr (by norm_num [xEmpty]), fun y hy ↦ ?_⟩
      change witnessProb.b xEmpty + 1 * dirSupport witnessDict ∅ xEmpty ≤
        witnessProb.b y + 1 * dirSupport witnessDict ∅ y
      rw [hb_eq, hb_eq, dirSupport_empty, dirSupport_empty]
      have hy_sq := (mem_witnessProb_X_iff y).mp hy; norm_num [xEmpty]
      linarith [show -5 ≤ 3 * y 0 + 4 * y 1 by nlinarith [sq_nonneg (4 * y 0 - 3 * y 1)]]
    · by_cases hS1 : S = {1}
      · subst hS1; simp only [solve, hS0, ↓reduceIte]
        refine ⟨(mem_witnessProb_X_iff xOne).mpr (by norm_num [xOne]), fun y hy ↦ ?_⟩
        change witnessProb.b xOne + 1 * dirSupport witnessDict {1} xOne ≤
          witnessProb.b y + 1 * dirSupport witnessDict {1} y
        rw [hb_eq, hb_eq, dirSupport_witnessDict_greedy_singleton,
          dirSupport_witnessDict_greedy_singleton]
        have hy_sq := (mem_witnessProb_X_iff y).mp hy
        simp only [(by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]; norm_num [xOne]
        linarith [show -4 ≤ 4 * y 1 by nlinarith [sq_nonneg (y 0)], le_max_right 0 (-(3 * y 0))]
      · simp only [solve, hS0, hS1, ↓reduceIte]
        exact ⟨canonicalRobustMinimizer_mem witnessProb S,
          canonicalRobustMinimizer_isMinOn witnessProb S⟩
  have hst1 : adaptiveGreedyState witnessProb solve 1 = ⟨{1}, {xEmpty}, false⟩ := by
    rw [adaptiveGreedyState_succ, adaptiveGreedyState_zero]
    have hdef_ne : alignDeficit witnessProb.d ∅ (witnessProb.q (solve ∅)) ≠ 0 := by
      simp only [solve, ↓reduceIte]; change alignDeficit witnessDict ∅ xEmpty ≠ 0
      rw [alignDeficit_def, dirSupport_witnessDict_greedy_univ, dirSupport_empty]; norm_num [xEmpty]
    have hstep1 : greedyPoolStep
        (fun i S ↦ supportCoverage witnessProb.d {xEmpty} (insert i S))
        (Finset.univ \ ∅) ∅ = {1} := by
      obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep
        (score := fun i S ↦ supportCoverage witnessProb.d {xEmpty} (insert i S))
        (D := Finset.univ \ ∅) (S := ∅) ⟨0, by simp⟩
      have hc0 : supportCoverage witnessProb.d {xEmpty} {0} = 0 := by
        rw [supportCoverage_singleton_dirs]; change dirSupport witnessDict {0} xEmpty = 0
        rw [dirSupport_witnessDict_greedy_singleton]; norm_num [xEmpty]
      have hc1 : supportCoverage witnessProb.d {xEmpty} {1} = 9 / 5 := by
        rw [supportCoverage_singleton_dirs]; change dirSupport witnessDict {1} xEmpty = 9 / 5
        rw [dirSupport_witnessDict_greedy_singleton]; norm_num [xEmpty]
      fin_cases m
      · have h10 := hm_max 1 (by simp)
        simp only [Finset.insert_empty, Fin.zero_eta] at h10; linarith [hc0, hc1]
      · simpa using hm_eq
    classical
    have hcond_false : ¬ (alignDeficit witnessProb.d ∅ (witnessProb.q (solve ∅)) = 0 ∧
        ∀ i : Fin 2, supportCoverage witnessProb.d (insert (witnessProb.q (solve ∅)) ∅)
          (insert i ∅) ≤ supportCoverage witnessProb.d (insert (witnessProb.q (solve ∅)) ∅) ∅) :=
      fun h ↦ hdef_ne h.1
    have hq_emp : witnessProb.q (solve ∅) = xEmpty := by change solve ∅ = xEmpty; simp [solve]
    simp only [adaptiveGreedyStep, Bool.false_eq_true, ↓reduceIte, hcond_false]
    rw [hq_emp, Finset.insert_empty, hstep1]
  have hst2 : adaptiveGreedyState witnessProb solve 2 = ⟨{1}, insert xOne {xEmpty}, true⟩ := by
    rw [adaptiveGreedyState_succ, hst1]
    have hq_one : witnessProb.q (solve {1}) = xOne := by
      change solve {1} = xOne; simp [solve, Finset.singleton_ne_empty (1 : Fin 2)]
    have hcond_true : alignDeficit witnessProb.d {1} xOne = 0 ∧
        ∀ i : Fin 2, supportCoverage witnessProb.d (insert xOne {xEmpty}) (insert i {1}) ≤
          supportCoverage witnessProb.d (insert xOne {xEmpty}) {1} := by
      refine ⟨?_, fun i ↦ (monotone_supportCoverage witnessProb.d _
        (Finset.subset_univ _)).trans_eq ?_⟩
      · change alignDeficit witnessDict {1} xOne = 0
        rw [alignDeficit_def, dirSupport_witnessDict_greedy_univ,
          dirSupport_witnessDict_greedy_singleton]; norm_num [xOne]
      · rw [supportCoverage_def, supportCoverage_def]; congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        change dirSupport witnessDict Finset.univ s = dirSupport witnessDict {1} s
        rw [dirSupport_witnessDict_greedy_univ, dirSupport_witnessDict_greedy_singleton]
        rcases Finset.mem_insert.mp hs with rfl | hs
        · norm_num [xOne]
        · rw [Finset.mem_singleton.mp hs]; norm_num [xEmpty]
    classical
    simp only [adaptiveGreedyStep, Bool.false_eq_true, ↓reduceIte]; rw [hq_one]; simp [hcond_true]
  have hrun2_stop : (adaptiveGreedyRun witnessProb solve 2).stopped = true := by
    rw [adaptiveGreedyRun_def, hst2]
  exact ⟨T, solve, hnet, hgreedy_T, hgap_bound, hsolve,
    by rw [adaptiveGreedyRun_def, hst1], by rw [adaptiveGreedyRun_def, hst1],
    by rw [adaptiveGreedyRun_def, hst2], hrun2_stop,
    optVal_eq_of_adaptiveGreedy_stopped witnessProb solve (fun S ↦ (hsolve S).1)
      (fun S ↦ (hsolve S).2) 2 hrun2_stop⟩

end Witness

end Papers.arxiv_2606_14648
