module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37489.Convergence

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Sequences

/-!
# Piecewise-Linear Approximation Uniform Convergence and Stationary Consistency

Formalization of Section 5.2 (`sec: alg_PWL`, `thm:pwl_stationary_consistency`) and Appendix
EC.2.4 (`lem:uniform_convergence_PWL`) from Abtahi, Rahimian, and Khademi, *A Two-Stage Stochastic
Facility Location Problem with Endogenous Demand Learning* (`arXiv:2609.37489v1`).

## Main declarations

- `Papers.arxiv_2609_37489.continuous_pwlInterp`, `pwlInterp_eq_on_Icc`,
  `normalLoss_le_pwlInterp`, `abs_pwlInterp_normalLoss_sub_le`
- `Papers.arxiv_2609_37489.continuousOn_pwlObj_n`, `abstractObj_le_pwlObj`
- `Papers.arxiv_2609_37489.exists_Icc_covering_pwlArgs`, `pwlObj_abs_sub_abstractObj_le`,
  `pwlObj_uniform_convergence_forall`, `pwlObj_uniform_convergence`
- `Papers.arxiv_2609_37489.isClosed_blockStationarySet_abstractObj`,
  `isCompact_blockStationarySet_abstractObj`, `nonempty_blockStationarySet_abstractObj`
- `Papers.arxiv_2609_37489.pwl_stationary_subseq_and_supDist`,
  `thm_pwl_stationary_consistency`, `pwl_consistency_benchmark_witness`

## Source correspondence

- `eq: pwl`: `continuousOn_pwlObj_n`, `abstractObj_le_pwlObj`.
- `lem:uniform_convergence_PWL`: `exists_Icc_covering_pwlArgs`, `pwlObj_abs_sub_abstractObj_le`,
  `pwlObj_uniform_convergence_forall`, `pwlObj_uniform_convergence`.
- `thm:pwl_stationary_consistency`: `isClosed_blockStationarySet_abstractObj`,
  `isCompact_blockStationarySet_abstractObj`, `nonempty_blockStationarySet_abstractObj`,
  `pwl_stationary_subseq_and_supDist`, `thm_pwl_stationary_consistency`.

## Formalization Notes

None in `lem:uniform_convergence_PWL` or `thm:pwl_stationary_consistency`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### Piecewise-Linear Interpolation API -/

private lemma pwlInterp_bp (bp : ℕ → ℝ) (M : ℕ) (f : ℝ → ℝ)
    (hbp : ∀ t < M, bp t < bp (t + 1)) : pwlInterp bp M f (bp M) = f (bp M) := by
  cases M with
  | zero => rw [pwlInterp_zero]
  | succ t =>
    have hlt := hbp t (Nat.lt_succ_self t)
    rw [pwlInterp_succ]; split_ifs with h
    · exact absurd hlt (not_lt.2 h)
    · field_simp [(sub_pos.2 hlt).ne']; ring

/-- Continuity of `pwlInterp bp M f` on `ℝ` when `bp 0 < bp 1 < ... < bp M`. -/
theorem continuous_pwlInterp (bp : ℕ → ℝ) (M : ℕ) (f : ℝ → ℝ)
    (hbp : ∀ t < M, bp t < bp (t + 1)) : Continuous (pwlInterp bp M f) := by
  induction M with
  | zero =>
    rw [show pwlInterp bp 0 f = fun _ ↦ f (bp 0) from funext (pwlInterp_zero bp f)]
    exact continuous_const
  | succ t ih =>
    have hbp_t : ∀ s < t, bp s < bp (s + 1) := fun s hs ↦ hbp s (hs.trans (Nat.lt_succ_self t))
    rw [show pwlInterp bp (t + 1) f = fun z ↦ if z ≤ bp t then pwlInterp bp t f z else
        ((bp (t + 1) - z) * f (bp t) + (z - bp t) * f (bp (t + 1))) / (bp (t + 1) - bp t)
      from funext (pwlInterp_succ bp t f)]
    refine Continuous.if_le (ih hbp_t) (by fun_prop) continuous_id continuous_const fun z hz ↦ ?_
    subst hz; rw [pwlInterp_bp bp t f hbp_t]
    field_simp [(sub_pos.2 (hbp t (Nat.lt_succ_self t))).ne']; ring

/-- On `[bp 0, bp M]` (`1 ≤ M`), `pwlInterp bp M f z` equals the affine interpolation on some
subinterval `[bp s, bp (s + 1)]` with `s < M`. -/
theorem pwlInterp_eq_on_Icc (bp : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (f : ℝ → ℝ)
    (hbp : ∀ t < M, bp t < bp (t + 1)) {z : ℝ} (hz : z ∈ Set.Icc (bp 0) (bp M)) :
    ∃ s < M, z ∈ Set.Icc (bp s) (bp (s + 1)) ∧ pwlInterp bp M f z =
      ((bp (s + 1) - z) * f (bp s) + (z - bp s) * f (bp (s + 1))) / (bp (s + 1) - bp s) := by
  induction M with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0; refine ⟨0, Nat.zero_lt_one, hz, ?_⟩
      rw [pwlInterp_succ]; split_ifs with hle
      · obtain rfl : z = bp 0 := le_antisymm hle hz.1
        rw [pwlInterp_zero]; field_simp [(sub_pos.2 (hbp 0 Nat.zero_lt_one)).ne']; ring
      · rfl
    · have hbp_t : ∀ s < t, bp s < bp (s + 1) := fun s hs ↦ hbp s (hs.trans (Nat.lt_succ_self t))
      by_cases hle : z ≤ bp t
      · obtain ⟨s, hs, hzs, heq⟩ := ih (Nat.one_le_iff_ne_zero.2 ht0) hbp_t ⟨hz.1, hle⟩
        refine ⟨s, hs.trans (Nat.lt_succ_self t), hzs, ?_⟩
        rw [pwlInterp_succ, ite_eq_left_iff.2 fun h ↦ absurd hle h]; exact heq
      · refine ⟨t, Nat.lt_succ_self t, ⟨(not_le.1 hle).le, hz.2⟩, ?_⟩
        rw [pwlInterp_succ, ite_eq_right_iff.2 fun h ↦ absurd h hle]

private lemma pwlInterp_eq_convex_combo (bp : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (f : ℝ → ℝ)
    (hbp : ∀ t < M, bp t < bp (t + 1)) {z : ℝ} (hz : z ∈ Set.Icc (bp 0) (bp M)) :
    ∃ s < M, ∃ u v : ℝ, z ∈ Set.Icc (bp s) (bp (s + 1)) ∧ 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
      u * bp s + v * bp (s + 1) = z ∧ pwlInterp bp M f z = u * f (bp s) + v * f (bp (s + 1)) := by
  obtain ⟨s, hs, hzs, heq⟩ := pwlInterp_eq_on_Icc bp hM f hbp hz
  have hden : 0 < bp (s + 1) - bp s := sub_pos.2 (hbp s hs)
  refine ⟨s, hs, (bp (s + 1) - z) / (bp (s + 1) - bp s), (z - bp s) / (bp (s + 1) - bp s), hzs,
    div_nonneg (sub_nonneg.2 hzs.2) hden.le, div_nonneg (sub_nonneg.2 hzs.1) hden.le,
    ?_, ?_, ?_⟩ <;> [skip; skip; rw [heq]] <;> field_simp [hden.ne'] <;> ring

/-- Convexity of `normalLoss` gives `normalLoss z ≤ pwlInterp bp M normalLoss z` on
`[bp 0, bp M]`. -/
theorem normalLoss_le_pwlInterp (bp : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M)
    (hbp : ∀ t < M, bp t < bp (t + 1)) {z : ℝ} (hz : z ∈ Set.Icc (bp 0) (bp M)) :
    normalLoss z ≤ pwlInterp bp M normalLoss z := by
  obtain ⟨s, _, u, v, _, hu, hv, huv, hcomb, heq⟩ :=
    pwlInterp_eq_convex_combo bp hM normalLoss hbp hz
  have hconv := convexOn_normalLoss.2 (Set.mem_univ (bp s)) (Set.mem_univ (bp (s + 1))) hu hv huv
  simp only [smul_eq_mul] at hconv; rwa [hcomb, ← heq] at hconv

/-- Since `normalLoss` is `1`-Lipschitz and convex, the piecewise-linear interpolation error on
`[bp 0, bp M]` is bounded by the maximum breakpoint spacing `κ`. -/
theorem abs_pwlInterp_normalLoss_sub_le (bp : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M)
    (hbp : ∀ t < M, bp t < bp (t + 1)) {z κ : ℝ} (hz : z ∈ Set.Icc (bp 0) (bp M))
    (hκ : ∀ t < M, bp (t + 1) - bp t ≤ κ) :
    |pwlInterp bp M normalLoss z - normalLoss z| ≤ κ := by
  obtain ⟨s, hs, u, v, hzs, hu, hv, huv, _, heq⟩ :=
    pwlInterp_eq_convex_combo bp hM normalLoss hbp hz
  have hlow : normalLoss z ≤ pwlInterp bp M normalLoss z := normalLoss_le_pwlInterp bp hM hbp hz
  have hmono : normalLoss (bp s) ≤ normalLoss (bp (s + 1)) := monotone_normalLoss (hbp s hs).le
  have hup : pwlInterp bp M normalLoss z ≤ normalLoss (bp (s + 1)) := by
    calc pwlInterp bp M normalLoss z = u * normalLoss (bp s) + v * normalLoss (bp (s + 1)) := heq
      _ ≤ u * normalLoss (bp (s + 1)) + v * normalLoss (bp (s + 1)) := by gcongr
      _ = normalLoss (bp (s + 1)) := by rw [← add_mul, huv, one_mul]
  have hLip : |normalLoss (bp (s + 1)) - normalLoss z| ≤ |bp (s + 1) - z| := by
    simpa [Real.dist_eq] using lipschitzWith_normalLoss.dist_le_mul (bp (s + 1)) z
  have hle : normalLoss (bp (s + 1)) - normalLoss z ≤ κ := (le_abs_self _).trans (hLip.trans
    ((abs_of_nonneg (sub_nonneg.2 hzs.2)).trans_le
      ((sub_le_sub_left hzs.1 (bp (s + 1))).trans (hκ s hs))))
  rw [abs_of_nonneg (sub_nonneg.2 hlow)]; linarith

/-! ### Continuity and Overestimation of `pwlObj` -/

private lemma continuousOn_sum_fin {ι E : Type*} [TopologicalSpace E] (s : Finset ι)
    {f : ι → E → ℝ} {S : Set E} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun x _ ↦ by simp [Finset.sum_insert ha]

/-- Continuity of the PWLA objective `pwlObj ... bp M x` on `learningBox k b` under
`IsLearningStdDev` and strictly increasing breakpoints. -/
theorem continuousOn_pwlObj_n {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (bp : ℕ → ℝ) (M : ℕ)
    (hbp : ∀ t < M, bp t < bp (t + 1)) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) (x : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (pwlObj e d r h q g σ bp M x) (learningBox k b) := by
  rw [show pwlObj e d r h q g σ bp M x = fun n ↦ e + (∑ j : Fin k, d j * n j) + inner ℝ r x +
      ∑ j : Fin k, h j (n j) (σ j) *
        ∑ i : Fin m, q j i * pwlInterp bp M normalLoss (g j i x / h j (n j) (σ j))
    from funext (pwlObj_def e d r h q g σ bp M x)]
  refine ((continuousOn_const.add (continuousOn_sum_fin Finset.univ fun j _ ↦
    continuousOn_const.mul (EuclideanSpace.proj j).continuous.continuousOn)).add
    continuousOn_const).add (continuousOn_sum_fin Finset.univ fun j _ ↦ ?_)
  have hh_cont : ContinuousOn (fun n : EuclideanSpace ℝ (Fin k) ↦ h j (n j) (σ j))
      (learningBox k b) := ((hh j).2.2.2.1 (σ j) (hσ j)).continuousOn.comp
    (EuclideanSpace.proj j).continuous.continuousOn fun n hn ↦ (mem_learningBox_iff.1 hn j).1
  refine hh_cont.mul (continuousOn_sum_fin Finset.univ fun i _ ↦ continuousOn_const.mul ?_)
  exact (continuous_pwlInterp bp M normalLoss hbp).continuousOn.comp
    (continuousOn_const.div hh_cont fun n hn ↦
      ((hh j).1 (σ j) (hσ j) (n j) (mem_learningBox_iff.1 hn j).1).ne') (Set.mapsTo_univ _ _)

/-- Global overestimation `F(x, n) ≤ S_M(x, n)` when `q ≥ 0` and all standardized arguments
`g j i x / h j (n j) (σ j)` lie in `[bp 0, bp M]`. -/
theorem abstractObj_le_pwlObj {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (bp : ℕ → ℝ) {M : ℕ}
    (hM : 1 ≤ M) (hbp : ∀ t < M, bp t < bp (t + 1)) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) (hq : ∀ j i, 0 ≤ q j i) {x : EuclideanSpace ℝ (Fin m)}
    {n : EuclideanSpace ℝ (Fin k)} (hn : n ∈ learningBox k b)
    (hcover : ∀ j i, g j i x / h j (n j) (σ j) ∈ Set.Icc (bp 0) (bp M)) :
    abstractObj e d r h q g σ x n ≤ pwlObj e d r h q g σ bp M x n := by
  rw [abstractObj_def, abstractNonlinearObj_def, pwlObj_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abstractNonlinearTerm_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (normalLoss_le_pwlInterp bp hM hbp (hcover j i)) (hq j i))
    ((hh j).1 (σ j) (hσ j) (n j) (mem_learningBox_iff.1 hn j).1).le

/-! ### Uniform Convergence (`lem:uniform_convergence_PWL`) -/

/-- Boundedness of `{g j i x / h j (n j) (σ j) | x ∈ X, n ∈ learningBox k b, j, i}` when
`X` is finite and `0 ≤ b`, guaranteeing the existence of covering breakpoint intervals. -/
theorem exists_Icc_covering_pwlArgs {m k : ℕ} (b : ℝ) (hb : 0 ≤ b)
    {h : Fin k → ℝ → ℝ → ℝ} (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (X : Set (EuclideanSpace ℝ (Fin m))) (hX_fin : X.Finite) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) :
    ∃ uL uU : ℝ, uL < uU ∧
      ∀ x ∈ X, ∀ n ∈ learningBox k b, ∀ j i, g j i x / h j (n j) (σ j) ∈ Set.Icc uL uU := by
  let term : EuclideanSpace ℝ (Fin m) → Fin k → Fin m → ℝ := fun x j i ↦ |g j i x| / h j b (σ j)
  let B : ℝ := 1 + ∑ x ∈ hX_fin.toFinset, ∑ j : Fin k, ∑ i : Fin m, term x j i
  have hterm_nn : ∀ x j i, 0 ≤ term x j i := fun x j i ↦
    div_nonneg (abs_nonneg _) ((hh j).1 (σ j) (hσ j) b hb).le
  have hB_ge : 1 ≤ B := by
    have hs : 0 ≤ ∑ x ∈ hX_fin.toFinset, ∑ j : Fin k, ∑ i : Fin m, term x j i :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun i _ ↦ hterm_nn x j i
    linarith
  refine ⟨-B, B, by linarith, fun x hx n hn j i ↦ ?_⟩
  have hnj : n j ∈ Set.Icc 0 b := mem_learningBox_iff.1 hn j
  have hdiv : |g j i x / h j (n j) (σ j)| ≤ term x j i := by
    rw [abs_div, abs_of_pos ((hh j).1 (σ j) (hσ j) (n j) hnj.1)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ((hh j).1 (σ j) (hσ j) b hb)
      ((hh j).2.2.1 (σ j) (hσ j) (mem_Ici.2 hnj.1) (mem_Ici.2 hb) hnj.2)
  have h3 : term x j i ≤ ∑ x' ∈ hX_fin.toFinset, ∑ j' : Fin k, ∑ i' : Fin m, term x' j' i' :=
    (Finset.single_le_sum (fun i' _ ↦ hterm_nn x j i') (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ hterm_nn x j' i')
          (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun j' _ ↦
          Finset.sum_nonneg fun i' _ ↦ hterm_nn x' j' i') (hX_fin.mem_toFinset.2 hx)))
  exact abs_le.1 (hdiv.trans (by dsimp [B]; linarith))

/-- Explicit uniform error bound
`|S_M(x, n) - F(x, n)| ≤ (∑ j, ∑ i, |q j i| * h j 0 (σ j)) * κ`. -/
theorem pwlObj_abs_sub_abstractObj_le {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (bp : ℕ → ℝ) {M : ℕ}
    (hM : 1 ≤ M) (hbp : ∀ t < M, bp t < bp (t + 1)) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) {x : EuclideanSpace ℝ (Fin m)} {n : EuclideanSpace ℝ (Fin k)}
    (hn : n ∈ learningBox k b)
    (hcover : ∀ j i, g j i x / h j (n j) (σ j) ∈ Set.Icc (bp 0) (bp M))
    {κ : ℝ} (hκ : ∀ t < M, bp (t + 1) - bp t ≤ κ) :
    |pwlObj e d r h q g σ bp M x n - abstractObj e d r h q g σ x n| ≤
      (∑ j : Fin k, ∑ i : Fin m, |q j i| * h j 0 (σ j)) * κ := by
  have hdiff : pwlObj e d r h q g σ bp M x n - abstractObj e d r h q g σ x n =
      ∑ j : Fin k, h j (n j) (σ j) * ∑ i : Fin m, q j i *
        (pwlInterp bp M normalLoss (g j i x / h j (n j) (σ j)) -
          normalLoss (g j i x / h j (n j) (σ j))) := by
    rw [pwlObj_def, abstractObj_def, abstractNonlinearObj_def]
    simp_rw [abstractNonlinearTerm_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hnj : 0 ≤ n j := (mem_learningBox_iff.1 hn j).1
  have hh_pos : 0 < h j (n j) (σ j) := (hh j).1 (σ j) (hσ j) (n j) hnj
  have hh_le : h j (n j) (σ j) ≤ h j 0 (σ j) :=
    (hh j).2.2.1 (σ j) (hσ j) (mem_Ici.2 le_rfl) (mem_Ici.2 hnj) hnj
  have hκ_nn : 0 ≤ κ := (sub_pos.2 (hbp 0 hM)).le.trans (hκ 0 hM)
  rw [abs_mul, abs_of_pos hh_pos]
  calc h j (n j) (σ j) * |∑ i : Fin m, q j i *
          (pwlInterp bp M normalLoss (g j i x / h j (n j) (σ j)) -
            normalLoss (g j i x / h j (n j) (σ j)))|
      ≤ h j (n j) (σ j) * ∑ i : Fin m, |q j i| * κ := mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left
              (abs_pwlInterp_normalLoss_sub_le bp hM hbp (hcover j i) hκ) (abs_nonneg _)))
          hh_pos.le
    _ ≤ h j 0 (σ j) * ∑ i : Fin m, |q j i| * κ := mul_le_mul_of_nonneg_right hh_le
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) hκ_nn)
    _ = (∑ i : Fin m, |q j i| * h j 0 (σ j)) * κ := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Lemma 13 (`lem:uniform_convergence_PWL`, quantified form)**: `pwlObj` satisfies the
explicit uniform bound `C * κ M` for all `M ≥ M₀` and converges uniformly to `abstractObj` on
`X × learningBox k b` as `κ M → 0`. -/
theorem pwlObj_uniform_convergence_forall {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) (bp : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (M₀ : ℕ)
    (hbp_mono : ∀ M ≥ M₀, 1 ≤ M ∧ ∀ t < M, bp M t < bp M (t + 1))
    (hbp_cover : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b, ∀ j i,
      g j i x / h j (n j) (σ j) ∈ Set.Icc (bp M 0) (bp M M))
    (hκ_bound : ∀ M ≥ M₀, ∀ t < M, bp M (t + 1) - bp M t ≤ κ M)
    (hκ_lim : Tendsto κ atTop (𝓝 0)) :
    (∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |pwlObj e d r h q g σ (bp M) M x n - abstractObj e d r h q g σ x n| ≤
        (∑ j : Fin k, ∑ i : Fin m, |q j i| * h j 0 (σ j)) * κ M) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |pwlObj e d r h q g σ (bp M) M x n - abstractObj e d r h q g σ x n| < ε) := by
  let C : ℝ := ∑ j : Fin k, ∑ i : Fin m, |q j i| * h j 0 (σ j)
  have hbd : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |pwlObj e d r h q g σ (bp M) M x n - abstractObj e d r h q g σ x n| ≤ C * κ M :=
    fun M hM x hx n hn ↦ pwlObj_abs_sub_abstractObj_le e b d r q g (bp M) (hbp_mono M hM).1
      (hbp_mono M hM).2 hh hσ hn (hbp_cover M hM x hx n hn) (hκ_bound M hM)
  refine ⟨hbd, fun ε hε ↦ ?_⟩
  have hCκ : Tendsto (fun M ↦ C * κ M) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hκ_lim
  filter_upwards [eventually_ge_atTop M₀, hCκ.eventually (Iio_mem_nhds hε)] with M hM hlt
  exact fun x hx n hn ↦ (hbd M hM x hx n hn).trans_lt hlt

/-- **Lemma 13 (`lem:uniform_convergence_PWL`, `sSup` form)**: on a nonempty feasible set
`X ×ˢ learningBox k b`, `sup_{(x, n)} |S_M(x, n) - F(x, n)| → 0` as `M → ∞`. -/
theorem pwlObj_uniform_convergence {m k : ℕ} (e b : ℝ) (hb : 0 ≤ b) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_ne : X.Nonempty) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) (bp : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (M₀ : ℕ)
    (hbp_mono : ∀ M ≥ M₀, 1 ≤ M ∧ ∀ t < M, bp M t < bp M (t + 1))
    (hbp_cover : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b, ∀ j i,
      g j i x / h j (n j) (σ j) ∈ Set.Icc (bp M 0) (bp M M))
    (hκ_bound : ∀ M ≥ M₀, ∀ t < M, bp M (t + 1) - bp M t ≤ κ M)
    (hκ_lim : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun M ↦ sSup ((fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        |pwlObj e d r h q g σ (bp M) M p.1 p.2 - abstractObj e d r h q g σ p.1 p.2|) ''
      (X ×ˢ learningBox k b))) atTop (𝓝 0) := by
  obtain ⟨p₀, hp₀⟩ := hX_ne.prod (nonempty_learningBox hb)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((pwlObj_uniform_convergence_forall e b d r q g hh hσ
    bp κ M₀ hbp_mono hbp_cover hκ_bound hκ_lim).2 (ε / 2) (half_pos hε))
  refine ⟨max M₀ M₁, fun M hM ↦ ?_⟩
  have hle_pt : ∀ y ∈ (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
      |pwlObj e d r h q g σ (bp M) M p.1 p.2 - abstractObj e d r h q g σ p.1 p.2|) ''
      (X ×ˢ learningBox k b), y ≤ ε / 2 := fun _ ⟨p, hp, hy⟩ ↦
    hy ▸ (hM₁ M ((le_max_right _ _).trans hM) p.1 hp.1 p.2 hp.2).le
  have hnonneg : 0 ≤ sSup ((fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
      |pwlObj e d r h q g σ (bp M) M p.1 p.2 - abstractObj e d r h q g σ p.1 p.2|) ''
      (X ×ˢ learningBox k b)) := (abs_nonneg _).trans (le_csSup ⟨ε / 2, hle_pt⟩ ⟨p₀, hp₀, rfl⟩)
  have hle : sSup ((fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
      |pwlObj e d r h q g σ (bp M) M p.1 p.2 - abstractObj e d r h q g σ p.1 p.2|) ''
      (X ×ˢ learningBox k b)) ≤ ε / 2 := Real.sSup_le hle_pt (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

/-! ### Closedness, Compactness, and Nonemptiness of `blockStationarySet` -/

private lemma eventually_eq_of_finite_tendsto {E : Type*} [MetricSpace E]
    {X : Set E} (hX_fin : X.Finite) {x : ℕ → E} {xBar : E}
    (hx_mem : ∀ t, x t ∈ X) (hlim : Tendsto x atTop (𝓝 xBar)) :
    ∀ᶠ t in atTop, x t = xBar := by
  classical
  let S' := hX_fin.toFinset.erase xBar
  by_cases hS' : S'.Nonempty
  · obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim (S'.inf' hS' (dist · xBar))
      ((Finset.lt_inf'_iff hS').2 fun z hz ↦ dist_pos.2 (Finset.ne_of_mem_erase hz))
    exact eventually_atTop.2 ⟨T, fun t ht ↦ by_contra fun hne ↦ (hT t ht).not_ge
      (Finset.inf'_le (f := fun z ↦ dist z xBar)
        (Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 (hx_mem t)⟩))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS'
    exact Filter.Eventually.of_forall fun t ↦ by_contra fun hne ↦ by
      have hzS : x t ∈ S' := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 (hx_mem t)⟩
      simp [hS'] at hzS

private lemma tendsto_abstractObj_along {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) (w : EuclideanSpace ℝ (Fin m))
    {nBar : EuclideanSpace ℝ (Fin k)} {u : ℕ → EuclideanSpace ℝ (Fin k)}
    (hu_mem : ∀ t, u t ∈ learningBox k b) (hnBar : nBar ∈ learningBox k b)
    (hlim : Tendsto u atTop (𝓝 nBar)) :
    Tendsto (fun t ↦ abstractObj e d r h q g σ w (u t)) atTop
      (𝓝 (abstractObj e d r h q g σ w nBar)) :=
  (continuousOn_abstractObj_n e b d r q g hh hσ w nBar hnBar).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall hu_mem))

private lemma mem_limitingSubdiff_abstractObj_of_tendsto {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    {xBar : EuclideanSpace ℝ (Fin m)} {nBar : EuclideanSpace ℝ (Fin k)}
    {u : ℕ → EuclideanSpace ℝ (Fin k)} (hu_mem : ∀ t, u t ∈ learningBox k b)
    (hnBar : nBar ∈ learningBox k b) (hlim : Tendsto u atTop (𝓝 nBar))
    (hcrit : ∀ t, (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (abstractObj e d r h q g σ xBar n : EReal) +
        VariationalAnalysis.charIndicator (learningBox k b) n) (u t)) :
    (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (abstractObj e d r h q g σ xBar n : EReal) +
        VariationalAnalysis.charIndicator (learningBox k b) n) nBar := by
  let φ : EuclideanSpace ℝ (Fin k) → EReal := fun n ↦
    (abstractObj e d r h q g σ xBar n : EReal) +
      VariationalAnalysis.charIndicator (learningBox k b) n
  have hval : Tendsto (fun t ↦ (φ (u t)).toReal) atTop (𝓝 (φ nBar).toReal) := by
    refine ((tendsto_abstractObj_along e b d r q g hh hσ xBar hu_mem hnBar hlim).congr
      fun t ↦ ?_).trans ?_ <;> dsimp only [φ]
    · rw [VariationalAnalysis.charIndicator_of_mem (hu_mem t), add_zero, EReal.toReal_coe]
    · rw [VariationalAnalysis.charIndicator_of_mem hnBar, add_zero, EReal.toReal_coe]
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto
    (by simp [VariationalAnalysis.charIndicator_of_mem hnBar])
    (by simp [VariationalAnalysis.charIndicator_of_mem hnBar]) hcrit hlim hval tendsto_const_nhds

/-- Closedness of the blockwise stationary set `blockStationarySet (abstractObj ...) X N`. -/
theorem isClosed_blockStationarySet_abstractObj {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) :
    IsClosed (blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)) := by
  rw [← isSeqClosed_iff_isClosed]; intro p pBar hp hlim
  have hp_mem : ∀ t, p t ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b) := hp
  simp only [mem_blockStationarySet_iff] at hp_mem ⊢
  have hx_lim : Tendsto (fun t ↦ (p t).1) atTop (𝓝 pBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hn_lim : Tendsto (fun t ↦ (p t).2) atTop (𝓝 pBar.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hnBar : pBar.2 ∈ learningBox k b := (isClosed_learningBox k b).mem_of_tendsto hn_lim
    (Filter.Eventually.of_forall fun t ↦ (hp_mem t).2.1)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (eventually_eq_of_finite_tendsto hX_fin (fun t ↦ (hp_mem t).1) hx_lim)
  refine ⟨hX_fin.isClosed.mem_of_tendsto hx_lim (Filter.Eventually.of_forall fun t ↦ (hp_mem t).1),
    hnBar, ?_, fun z hz ↦ ?_⟩
  · refine mem_limitingSubdiff_abstractObj_of_tendsto e b d r q g hh hσ
      (fun t ↦ (hp_mem (t + T₀)).2.1) hnBar (hn_lim.comp (tendsto_add_atTop_nat T₀)) fun t ↦ ?_
    have hstat := (hp_mem (t + T₀)).2.2.1; rwa [hT₀ (t + T₀) (Nat.le_add_left T₀ t)] at hstat
  · have hu : ∀ w, Tendsto (fun t ↦ abstractObj e d r h q g σ w (p (t + T₀)).2) atTop
        (𝓝 (abstractObj e d r h q g σ w pBar.2)) := fun w ↦ tendsto_abstractObj_along e b d r q g
      hh hσ w (fun t ↦ (hp_mem (t + T₀)).2.1) hnBar (hn_lim.comp (tendsto_add_atTop_nat T₀))
    refine le_of_tendsto_of_tendsto (hu pBar.1) (hu z) (Filter.Eventually.of_forall fun t ↦ ?_)
    have hmin := (hp_mem (t + T₀)).2.2.2 z hz; rwa [hT₀ (t + T₀) (Nat.le_add_left T₀ t)] at hmin

/-- Compactness of `blockStationarySet (abstractObj ...) X (learningBox k b)` when `X` is finite.
-/
theorem isCompact_blockStationarySet_abstractObj {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) :
    IsCompact (blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)) :=
  (hX_fin.isCompact.prod (isCompact_learningBox k b)).of_isClosed_subset
    (isClosed_blockStationarySet_abstractObj e b d r q g hX_fin hh hσ)
    fun _ hp ↦ ⟨(mem_blockStationarySet_iff.1 hp).1, (mem_blockStationarySet_iff.1 hp).2.1⟩

/-- Existence of a blockwise stationary point `(xStar, nStar) ∈ blockStationarySet F X N` when
`X` is nonempty and finite and `0 ≤ b`. -/
theorem nonempty_blockStationarySet_abstractObj {m k : ℕ} (e b : ℝ) (hb : 0 ≤ b)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} {X : Set (EuclideanSpace ℝ (Fin m))} (hX_ne : X.Nonempty)
    (hX_fin : X.Finite) (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) :
    (blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)).Nonempty := by
  let F := abstractObj e d r h q g σ; let N := learningBox k b
  choose nMin hnMin_mem hnMin_min using fun x ↦ (isCompact_learningBox k b).exists_isMinOn
    (nonempty_learningBox hb) (continuousOn_abstractObj_n e b d r q g hh hσ x)
  obtain ⟨xStar, hxStar_fin, hxStar_min⟩ := Finset.exists_min_image hX_fin.toFinset
    (fun x ↦ F x (nMin x)) (let ⟨x₀, hx₀⟩ := hX_ne; ⟨x₀, hX_fin.mem_toFinset.2 hx₀⟩)
  have hnStar : nMin xStar ∈ N := hnMin_mem xStar
  have hcrit : (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (F xStar n : EReal) + VariationalAnalysis.charIndicator N n) (nMin xStar) := by
    refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp [VariationalAnalysis.charIndicator_of_mem hnStar])
      (by simp [VariationalAnalysis.charIndicator_of_mem hnStar]) (Filter.Eventually.of_forall
      fun n ↦ ?_)
    by_cases hn : n ∈ N
    · simp only [VariationalAnalysis.charIndicator_of_mem hnStar,
        VariationalAnalysis.charIndicator_of_mem hn, add_zero, EReal.coe_le_coe_iff]
      exact hnMin_min xStar hn
    · simp [VariationalAnalysis.charIndicator_of_notMem hn]
  exact ⟨(xStar, nMin xStar), mem_blockStationarySet_iff.2 ⟨hX_fin.mem_toFinset.1 hxStar_fin,
    hnStar, hcrit, fun z hz ↦ (hxStar_min z (hX_fin.mem_toFinset.2 hz)).trans
      (hnMin_min z hnStar)⟩⟩

/-! ### PWLA Stationary Consistency (`thm:pwl_stationary_consistency`) -/

private lemma pwl_stationary_subseq_along {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) (bp : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (M₀ : ℕ)
    (hbp_mono : ∀ M ≥ M₀, 1 ≤ M ∧ ∀ t < M, bp M t < bp M (t + 1))
    (hbp_cover : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b, ∀ j i,
      g j i x / h j (n j) (σ j) ∈ Set.Icc (bp M 0) (bp M M))
    (hκ_bound : ∀ M ≥ M₀, ∀ t < M, bp M (t + 1) - bp M t ≤ κ M)
    (hκ_lim : Tendsto κ atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)} {N₁ : ℕ}
    (hp : ∀ t ≥ N₁, p t ∈ pwlBlockStationarySet (abstractObj e d r h q g σ)
      (pwlObj e d r h q g σ (bp (φ t)) (φ t)) X (learningBox k b)) :
    ∃ pBar ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar) := by
  let F := abstractObj e d r h q g σ; let N := learningBox k b
  let S_M := fun M ↦ pwlBlockStationarySet F (pwlObj e d r h q g σ (bp M) M) X N
  obtain ⟨pBar, hpBar_box, ψ₀, hψ₀, hlim⟩ :=
    (hX_fin.isCompact.prod (isCompact_learningBox k b)).tendsto_subseq fun t ↦
      ⟨(mem_pwlBlockStationarySet_iff.1 (hp (t + N₁) (Nat.le_add_left N₁ t))).1,
        (mem_pwlBlockStationarySet_iff.1 (hp (t + N₁) (Nat.le_add_left N₁ t))).2.1⟩
  let ψ : ℕ → ℕ := fun t ↦ ψ₀ t + N₁
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hψ₀ hab) N₁
  have hmem_ψ : ∀ t, p (ψ t) ∈ S_M (φ (ψ t)) := fun t ↦ hp (ψ t) (Nat.le_add_left N₁ (ψ₀ t))
  have hx_lim : Tendsto (fun t ↦ (p (ψ t)).1) atTop (𝓝 pBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hn_lim : Tendsto (fun t ↦ (p (ψ t)).2) atTop (𝓝 pBar.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_eq_of_finite_tendsto hX_fin
    (fun t ↦ (mem_pwlBlockStationarySet_iff.1 (hmem_ψ t)).1) hx_lim)
  have hcrit : (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (F pBar.1 n : EReal) + VariationalAnalysis.charIndicator N n) pBar.2 := by
    refine mem_limitingSubdiff_abstractObj_of_tendsto e b d r q g hh hσ
      (fun t ↦ (mem_pwlBlockStationarySet_iff.1 (hmem_ψ (t + T₀))).2.1) hpBar_box.2
      (hn_lim.comp (tendsto_add_atTop_nat T₀)) fun t ↦ ?_
    have hc := (mem_pwlBlockStationarySet_iff.1 (hmem_ψ (t + T₀))).2.2.1
    rwa [hT₀ (t + T₀) (Nat.le_add_left T₀ t)] at hc
  have hmin : ∀ z ∈ X, F pBar.1 pBar.2 ≤ F z pBar.2 := fun z hz ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hφ.comp hψ.tendsto_atTop).eventually
      ((pwlObj_uniform_convergence_forall e b d r q g hh hσ bp κ M₀
        hbp_mono hbp_cover hκ_bound hκ_lim).2 (ε / 2) (half_pos hε)))
    have hineq : ∀ t ≥ max T₀ T₁, F pBar.1 (p (ψ t)).2 ≤ F z (p (ψ t)).2 + ε := fun t ht ↦ by
      have hn_mem : (p (ψ t)).2 ∈ N := (mem_pwlBlockStationarySet_iff.1 (hmem_ψ t)).2.1
      have hS_min := (mem_pwlBlockStationarySet_iff.1 (hmem_ψ t)).2.2.2 z hz
      rw [hT₀ t ((le_max_left _ _).trans ht)] at hS_min
      have h1 := (abs_lt.1 (hT₁ t ((le_max_right _ _).trans ht)
        pBar.1 hpBar_box.1 (p (ψ t)).2 hn_mem)).1
      have h2 := (abs_lt.1 (hT₁ t ((le_max_right _ _).trans ht) z hz (p (ψ t)).2 hn_mem)).2
      dsimp only [Function.comp_apply] at h1 h2; linarith
    exact le_of_tendsto_of_tendsto (tendsto_abstractObj_along e b d r q g hh hσ pBar.1
        (fun t ↦ (mem_pwlBlockStationarySet_iff.1 (hmem_ψ t)).2.1) hpBar_box.2 hn_lim)
      ((tendsto_abstractObj_along e b d r q g hh hσ z
        (fun t ↦ (mem_pwlBlockStationarySet_iff.1 (hmem_ψ t)).2.1) hpBar_box.2 hn_lim).add
        (tendsto_const_nhds (x := ε))) (eventually_atTop.2 ⟨max T₀ T₁, hineq⟩)
  exact ⟨pBar, mem_blockStationarySet_iff.2 ⟨hpBar_box.1, hpBar_box.2, hcrit, hmin⟩, ψ, hψ, hlim⟩

/-- **Theorem 6 (`thm:pwl_stationary_consistency`, first half)**: every sequence `(x_M, n_M)`
eventually in `S_M M` (or along a strictly increasing subsequence `φ`) admits a subsequence
converging to a stationary point in `S`, and `sup_{p ∈ S_M M} dist(p, S) → 0` as `M → ∞`. -/
theorem pwl_stationary_subseq_and_supDist {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) (bp : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (M₀ : ℕ)
    (hbp_mono : ∀ M ≥ M₀, 1 ≤ M ∧ ∀ t < M, bp M t < bp M (t + 1))
    (hbp_cover : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b, ∀ j i,
      g j i x / h j (n j) (σ j) ∈ Set.Icc (bp M 0) (bp M M))
    (hκ_bound : ∀ M ≥ M₀, ∀ t < M, bp M (t + 1) - bp M t ≤ κ M)
    (hκ_lim : Tendsto κ atTop (𝓝 0)) :
    let S := blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)
    let S_M := fun M ↦ pwlBlockStationarySet (abstractObj e d r h q g σ)
      (pwlObj e d r h q g σ (bp M) M) X (learningBox k b)
    (∀ (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (M₁ : ℕ),
      (∀ M ≥ M₁, p M ∈ S_M M) →
      ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
    (∀ (φ : ℕ → ℕ) (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (N₁ : ℕ),
      StrictMono φ → (∀ t ≥ N₁, p t ∈ S_M (φ t)) →
      ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ p ∈ S_M M, Metric.infDist p S < ε) ∧
    Tendsto (fun M ↦ sSup ((fun p ↦ Metric.infDist p S) '' S_M M)) atTop (𝓝 0) := by
  intro S S_M
  have hsub_φ : ∀ (φ : ℕ → ℕ) (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))
      (N₁ : ℕ), StrictMono φ → (∀ t ≥ N₁, p t ∈ S_M (φ t)) →
      ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar) :=
    fun φ p N₁ hφ hp ↦ pwl_stationary_subseq_along e b d r q g hX_fin hh hσ bp κ M₀
      hbp_mono hbp_cover hκ_bound hκ_lim hφ.tendsto_atTop hp
  have hinf_ev : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ p ∈ S_M M, Metric.infDist p S < ε := by
    intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ, hφ_mem⟩ := Filter.extraction_of_frequently_atTop (hnot.mono fun M hM ↦ by
      push Not at hM; exact hM)
    choose p hp_mem hp_dist using hφ_mem
    obtain ⟨pBar, hpBar, ψ, _, hlim⟩ := hsub_φ φ p 0 hφ (fun t _ ↦ hp_mem t)
    obtain ⟨t, ht⟩ := eventually_atTop.1
      ((tendsto_iff_dist_tendsto_zero.1 hlim).eventually (Iio_mem_nhds hε))
    linarith [hp_dist (ψ t), ht t le_rfl, Metric.infDist_le_dist_of_mem (x := p (ψ t)) hpBar]
  refine ⟨fun p M₁ hp ↦ pwl_stationary_subseq_along e b d r q g hX_fin hh hσ bp κ M₀
      hbp_mono hbp_cover hκ_bound hκ_lim tendsto_id hp, hsub_φ, hinf_ev, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hinf_ev (ε / 2) (half_pos hε))
  refine ⟨M₁, fun M hM ↦ ?_⟩
  have hnn : 0 ≤ sSup ((fun p ↦ Metric.infDist p S) '' S_M M) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Metric.infDist_nonneg
  have hle : sSup ((fun p ↦ Metric.infDist p S) '' S_M M) ≤ ε / 2 :=
    Real.sSup_le (fun _ ⟨p, hp, hy⟩ ↦ hy ▸ (hM₁ M hM p hp).le) (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

private lemma uniform_strict_argmin_gap_of_finite {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    (huniq : ∀ p ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b),
      ∀ z ∈ X, z ≠ p.1 → abstractObj e d r h q g σ p.1 p.2 < abstractObj e d r h q g σ z p.2) :
    ∃ γ₀ > (0 : ℝ),
      ∀ p ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b),
        ∀ z ∈ X, z ≠ p.1 →
          abstractObj e d r h q g σ p.1 p.2 + γ₀ ≤ abstractObj e d r h q g σ z p.2 := by
  classical
  let F := abstractObj e d r h q g σ; let S := blockStationarySet F X (learningBox k b)
  have hS_closed := isClosed_blockStationarySet_abstractObj e b d r q g hX_fin hh hσ
  have hS_comp := isCompact_blockStationarySet_abstractObj e b d r q g hX_fin hh hσ
  have hpair : ∀ xz : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
      ∃ γ > (0 : ℝ), xz.1 ∈ X → xz.2 ∈ X → xz.2 ≠ xz.1 →
        ∀ p ∈ S, p.1 = xz.1 → F p.1 p.2 + γ ≤ F xz.2 p.2 := fun ⟨x, z⟩ ↦ by
    let Kx : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) := S ∩ {p | p.1 = x}
    by_cases hKx : Kx.Nonempty
    · have hdiff_cont : ContinuousOn (fun p : _ × _ ↦ F z p.2 - F x p.2) Kx :=
        ((continuousOn_abstractObj_n e b d r q g hh hσ z).sub
          (continuousOn_abstractObj_n e b d r q g hh hσ x)).comp
          continuous_snd.continuousOn fun p hp ↦ (mem_blockStationarySet_iff.1 hp.1).2.1
      obtain ⟨p₀, hp₀, hp₀_min⟩ := (hS_comp.of_isClosed_subset
        (hS_closed.inter (isClosed_singleton.preimage continuous_fst))
        inter_subset_left).exists_isMinOn hKx hdiff_cont
      by_cases hcond : x ∈ X ∧ z ∈ X ∧ z ≠ x
      · have hlt : F x p₀.2 < F z p₀.2 := by
          have h1 := huniq p₀ hp₀.1 z hcond.2.1 (by rw [hp₀.2]; exact hcond.2.2)
          rwa [hp₀.2] at h1
        refine ⟨F z p₀.2 - F x p₀.2, sub_pos.2 hlt, fun _ _ _ p hp hpx ↦ ?_⟩
        have hmin : F z p₀.2 - F x p₀.2 ≤ F z p.2 - F x p.2 := hp₀_min ⟨hp, hpx⟩
        dsimp only at *; rw [hpx]; linarith
      · exact ⟨1, zero_lt_one, fun hx hz hne ↦ False.elim (hcond ⟨hx, hz, hne⟩)⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ p hp hpx ↦ False.elim (hKx ⟨p, hp, hpx⟩)⟩
  choose γ hγ_pos hγ_le using hpair
  let P := hX_fin.toFinset ×ˢ hX_fin.toFinset
  by_cases hP : P.Nonempty
  · refine ⟨P.inf' hP γ, (Finset.lt_inf'_iff hP).2 fun xz _ ↦ hγ_pos xz, fun p hp z hz hne ↦ ?_⟩
    have hp_mem : p.1 ∈ X := (mem_blockStationarySet_iff.1 hp).1
    have hle : P.inf' hP γ ≤ γ (p.1, z) := Finset.inf'_le γ
      (Finset.mem_product.2 ⟨hX_fin.mem_toFinset.2 hp_mem, hX_fin.mem_toFinset.2 hz⟩)
    linarith [hγ_le (p.1, z) hp_mem hz hne p hp rfl]
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    refine ⟨1, zero_lt_one, fun p hp z hz _ ↦ ?_⟩
    have hxz : (p.1, z) ∈ P := Finset.mem_product.2
      ⟨hX_fin.mem_toFinset.2 (mem_blockStationarySet_iff.1 hp).1, hX_fin.mem_toFinset.2 hz⟩
    simp [hP] at hxz

/-- **Theorem 6 (`thm:pwl_stationary_consistency`)**: under uniform convergence of `S_M` to `F`
and strict `x`-argmin uniqueness on `S`, `S` is nonempty, every sequence in `S_M M` admits a
subsequence converging to `S`, `S ⊆ S_M M` eventually, and `d_H(S_M M, S) → 0` as `M → ∞`. -/
theorem thm_pwl_stationary_consistency {m k : ℕ} (e b : ℝ) (hb : 0 ≤ b) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_ne : X.Nonempty) (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) (bp : ℕ → ℕ → ℝ) (κ : ℕ → ℝ)
    (M₀ : ℕ) (hbp_mono : ∀ M ≥ M₀, 1 ≤ M ∧ ∀ t < M, bp M t < bp M (t + 1))
    (hbp_cover : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b, ∀ j i,
      g j i x / h j (n j) (σ j) ∈ Set.Icc (bp M 0) (bp M M))
    (hκ_bound : ∀ M ≥ M₀, ∀ t < M, bp M (t + 1) - bp M t ≤ κ M)
    (hκ_lim : Tendsto κ atTop (𝓝 0))
    (huniq : ∀ p ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b),
      ∀ z ∈ X, z ≠ p.1 → abstractObj e d r h q g σ p.1 p.2 < abstractObj e d r h q g σ z p.2) :
    let S := blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)
    let S_M := fun M ↦ pwlBlockStationarySet (abstractObj e d r h q g σ)
      (pwlObj e d r h q g σ (bp M) M) X (learningBox k b)
    S.Nonempty ∧
    (∀ (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (M₁ : ℕ),
      (∀ M ≥ M₁, p M ∈ S_M M) →
      ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
    Tendsto (fun M ↦ sSup ((fun p ↦ Metric.infDist p S) '' S_M M)) atTop (𝓝 0) ∧
    (∀ᶠ M in atTop, S ⊆ S_M M ∧ (S_M M).Nonempty) ∧
    Tendsto (fun M ↦ Metric.hausdorffDist (S_M M) S) atTop (𝓝 0) := by
  intro S S_M
  have hS_ne := nonempty_blockStationarySet_abstractObj e b hb d r q g hX_ne hX_fin hh hσ
  obtain ⟨hsub, _, hinf_ev, hsup⟩ := pwl_stationary_subseq_and_supDist e b d r q g hX_fin
    hh hσ bp κ M₀ hbp_mono hbp_cover hκ_bound hκ_lim
  obtain ⟨γ₀, hγ₀_pos, hγ₀_gap⟩ :=
    uniform_strict_argmin_gap_of_finite e b d r q g hX_fin hh hσ huniq
  have hsub_ev : ∀ᶠ M in atTop, S ⊆ S_M M := by
    have hunif := (pwlObj_uniform_convergence_forall e b d r q g hh hσ bp κ M₀
      hbp_mono hbp_cover hκ_bound hκ_lim).2 (γ₀ / 2) (half_pos hγ₀_pos)
    filter_upwards [hunif] with M hM p hp
    have hp_mem := mem_blockStationarySet_iff.1 hp
    refine mem_pwlBlockStationarySet_iff.2 ⟨hp_mem.1, hp_mem.2.1, hp_mem.2.2.1, fun z hz ↦ ?_⟩
    by_cases hzx : z = p.1
    · subst hzx; exact le_rfl
    · have hgap := hγ₀_gap p hp z hz hzx
      have h1 := (abs_lt.1 (hM p.1 hp_mem.1 p.2 hp_mem.2.1)).2
      have h2 := (abs_lt.1 (hM z hz p.2 hp_mem.2.1)).1
      linarith
  refine ⟨hS_ne, hsub, hsup, hsub_ev.mono fun M hsubM ↦ ⟨hsubM, hS_ne.mono hsubM⟩, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hinf_ev (ε / 2) (half_pos hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 hsub_ev
  refine ⟨max M₁ M₂, fun M hM ↦ ?_⟩
  have hhd_le : Metric.hausdorffDist (S_M M) S ≤ ε / 2 :=
    Metric.hausdorffDist_le_of_infDist (half_pos hε).le
      (fun p hp ↦ (hM₁ M ((le_max_left _ _).trans hM) p hp).le)
      (fun p hp ↦ by
        rw [Metric.infDist_zero_of_mem (hM₂ M ((le_max_right _ _).trans hM) hp)]
        exact (half_pos hε).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]; linarith

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness for `thm_pwl_stationary_consistency` on
`benchmarkStdDev 1` and the non-singleton feasible set `X = facilitySet 1 1` with `g _ _ x = x 0`,
verifying `hbp_mono`, `hbp_cover`, `hκ_bound`, `hκ_lim`, and `huniq` simultaneously. -/
theorem pwl_consistency_benchmark_witness :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := facilitySet 1 1
    let N : Set (EuclideanSpace ℝ (Fin 1)) := learningBox 1 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
    let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ x ↦ x 0
    let σ₀ : Fin 1 → ℝ := fun _ ↦ 1
    let bp : ℕ → ℕ → ℝ := fun M t ↦ -1 + 3 * (t : ℝ) / (M : ℝ)
    let S := blockStationarySet (abstractObj 0 d r h q g σ₀) X N
    let S_M := fun M ↦ pwlBlockStationarySet (abstractObj 0 d r h q g σ₀)
      (pwlObj 0 d r h q g σ₀ (bp M) M) X N
    X.Nonempty ∧ X.Finite ∧ (∃ x₀ ∈ X, ∃ x₁ ∈ X, x₀ ≠ x₁) ∧ S.Nonempty ∧
      (∀ᶠ M in atTop, S ⊆ S_M M ∧ (S_M M).Nonempty) ∧
      Tendsto (fun M ↦ Metric.hausdorffDist (S_M M) S) atTop (𝓝 0) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := facilitySet 1 1
  let N : Set (EuclideanSpace ℝ (Fin 1)) := learningBox 1 1
  let d : Fin 1 → ℝ := fun _ ↦ 1
  let r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
  let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ x ↦ x 0
  let σ₀ : Fin 1 → ℝ := fun _ ↦ 1
  let bp : ℕ → ℕ → ℝ := fun M t ↦ -1 + 3 * (t : ℝ) / (M : ℝ)
  let κ : ℕ → ℝ := fun M ↦ 3 / (M : ℝ)
  have hh : ∀ j, IsLearningStdDev (h j) := fun _ ↦ isLearningStdDev_benchmarkStdDev one_pos
  have hbp_mono : ∀ M ≥ 1, 1 ≤ M ∧ ∀ t < M, bp M t < bp M (t + 1) := fun M hM ↦ ⟨hM, fun t _ ↦ by
    have hstep := div_lt_div_of_pos_right (show 3 * (t : ℝ) < 3 * ((t : ℝ) + 1) by linarith)
      (Nat.cast_pos.2 hM)
    dsimp [bp]; push_cast; linarith⟩
  have hbp_cover : ∀ M ≥ 1, ∀ x ∈ X, ∀ n ∈ N, ∀ j i,
      g j i x / h j (n j) (σ₀ j) ∈ Set.Icc (bp M 0) (bp M M) := fun M hM x hx n hn j i ↦ by
    have hbp0 : bp M 0 = -1 := by simp [bp]
    have hbpM : bp M M = 2 := by
      dsimp [bp]; rw [mul_div_cancel_right₀ _ (Nat.cast_pos.2 hM).ne']; norm_num
    rw [hbp0, hbpM]
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := by
      rcases (mem_facilitySet_iff.1 hx).1 0 with h0 | h1 <;> constructor <;> linarith
    have hn0 := mem_learningBox_iff.1 hn 0
    have hr_ge : 1 ≤ Real.sqrt (1 + 1 * n 0) := Real.one_le_sqrt.2 (by linarith [hn0.1])
    have hr_le : Real.sqrt (1 + 1 * n 0) ≤ 2 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hn0.2]⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hval : g 0 i x / h 0 (n 0) (σ₀ 0) = x 0 * Real.sqrt (1 + 1 * n 0) := by
      dsimp [g, h, σ₀]; rw [benchmarkStdDev_def]; field_simp
    rw [hval]; exact ⟨by nlinarith [hx0.1, hr_ge], by nlinarith [hx0.2, hr_le]⟩
  have hκ_bound : ∀ M ≥ 1, ∀ t < M, bp M (t + 1) - bp M t ≤ κ M := fun M _ t _ ↦ by
    dsimp [bp, κ]; push_cast; ring_nf; rfl
  have hκ_lim : Tendsto κ atTop (𝓝 0) := by
    simpa [κ] using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hF_gap : ∀ z n : EuclideanSpace ℝ (Fin 1), z ∈ X → n ∈ N → z ≠ 0 →
      abstractObj 0 d r h q g σ₀ 0 n < abstractObj 0 d r h q g σ₀ z n := by
    intro z n hzX hn hzne
    have hz1 : z 0 = 1 := (mem_facilitySet_iff.1 hzX).1 0 |>.resolve_left fun h0 ↦
      hzne (by ext j; rw [Subsingleton.elim j 0]; exact h0)
    have hh_pos : 0 < h 0 (n 0) (σ₀ 0) :=
      (hh 0).1 (σ₀ 0) one_pos (n 0) (mem_learningBox_iff.1 hn 0).1
    have hloss := strictMono_normalLoss (div_lt_div_of_pos_right zero_lt_one hh_pos)
    have hr0 : r 0 = 1 := rfl
    simp_rw [abstractObj_def, abstractNonlinearObj_def, abstractNonlinearTerm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, g, σ₀, one_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.zero_apply, hz1, mul_one, hr0]
    nlinarith [hh_pos, hloss]
  have huniq : ∀ p ∈ blockStationarySet (abstractObj 0 d r h q g σ₀) X N, ∀ z ∈ X, z ≠ p.1 →
      abstractObj 0 d r h q g σ₀ p.1 p.2 < abstractObj 0 d r h q g σ₀ z p.2 := by
    intro p hp z hz hzne
    have hp_mem := mem_blockStationarySet_iff.1 hp
    have hp0 : p.1 = 0 := by_contra fun hne ↦ by
      linarith [hF_gap p.1 p.2 hp_mem.1 hp_mem.2.1 hne, hp_mem.2.2.2 0 (zero_mem_facilitySet 1 1)]
    rw [hp0] at hzne ⊢; exact hF_gap z p.2 hz hp_mem.2.1 hzne
  have hthm := thm_pwl_stationary_consistency 0 1 zero_le_one d r q g
    (nonempty_facilitySet 1 1) (finite_facilitySet 1 1) hh (fun _ ↦ one_pos)
    bp κ 1 hbp_mono hbp_cover hκ_bound hκ_lim huniq
  have hr_mem : r ∈ X := mem_facilitySet_iff.2 ⟨fun _ ↦ Or.inr rfl, by simp [r]⟩
  have hne0 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ r := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq; simp [r] at h0
  exact ⟨nonempty_facilitySet 1 1, finite_facilitySet 1 1,
    ⟨0, zero_mem_facilitySet 1 1, r, hr_mem, hne0⟩, hthm.1, hthm.2.2.2.1, hthm.2.2.2.2⟩

end Papers.arxiv_2609_37489
