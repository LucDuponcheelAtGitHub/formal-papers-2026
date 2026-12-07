module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.ComputationCurves
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort

/-!
# Interval Selection, Inner Bisection, and Approximate G-Evaluator

This module formalizes the dual upper-bound monotonicity (`varyingDualBound_mono_assortment`),
top-`K` item selection (`selectTopK`), 1D quasiconvex segment derivative bisection
(`minimizeGOnInterval`), and interval-based approximate `G`-evaluation (`evalApproxG`, Algorithm 4)
from Lu, Han, Zhong, Zhou, and Blanchet, *Robust Assortment Optimization from Observational Data*
(`arXiv:2602.10696v3`), proved under standard Lean axioms.

## Source correspondence

* `tex/appendix/computation.tex`: Appendix A.3 (`alg: computation new 2`, `thm: computation new`).

## Formalization Notes

* `varyingDualBound_mono_assortment` establishes that `B(S, v)` is monotonically nondecreasing in
  `S`, so `B([N], v)` (`varyingDualBound_le_univ`)—not `B(∅, v)`—upper-bounds `B(S, v)` across
  all assortments `S`.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators
open Filter Topology

section DualBoundMonotonicity

variable {N : ℕ}

/-- Monotonicity of the dual upper bound `B(S, v)` with respect to set inclusion: `S ⊆ T` implies
`B(S, v) ≤ B(T, v)`. Thus `B([N], v)` is the sharp uniform upper bound over all assortments. -/
theorem varyingDualBound_mono_assortment {rMax : ℝ} (hrMax : 0 ≤ rMax) {v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1) {S T : Finset (Fin N)} (hST : S ⊆ T) :
    varyingDualBound rMax v vTotVal ρ₀ S ≤ varyingDualBound rMax v vTotVal ρ₀ T := by
  have ha0 : 0 < aDagger vTotVal ρ₀ := aDagger_pos hvTot hρ₀
  have hS1 : 1 ≤ totalAttr v S := one_le_totalAttr hv S
  have hST_le : totalAttr v S ≤ totalAttr v T := totalAttr_mono hv hST
  have hdenS : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith
  have hdenT : 0 < totalAttr v T - aDagger vTotVal ρ₀ := by linarith
  have hlogT_pos : 0 < Real.log (totalAttr v T / (totalAttr v T - aDagger vTotVal ρ₀)) :=
    Real.log_pos ((one_lt_div hdenT).mpr (by linarith))
  have hratio_le : totalAttr v T / (totalAttr v T - aDagger vTotVal ρ₀) ≤
      totalAttr v S / (totalAttr v S - aDagger vTotVal ρ₀) := by
    rw [div_le_div_iff₀ hdenT hdenS]; nlinarith
  have hlog_le := Real.log_le_log (div_pos (by linarith) hdenT) hratio_le
  rw [varyingDualBound_def, varyingDualBound_def]
  exact div_le_div_of_nonneg_left hrMax hlogT_pos hlog_le

/-- Uniform upper bound `B(S, v) ≤ B([N], v)` across every assortment `S ⊆ [N]`. -/
theorem varyingDualBound_le_univ {rMax : ℝ} (hrMax : 0 ≤ rMax) {v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) :
    varyingDualBound rMax v vTotVal ρ₀ S ≤
      varyingDualBound rMax v vTotVal ρ₀ Finset.univ :=
  varyingDualBound_mono_assortment hrMax hv hvTot hρ₀ ha (Finset.subset_univ S)

end DualBoundMonotonicity

section IntervalSelectionAndBisection

private def sortRel {N : ℕ} (f : Fin N → ℝ) (i j : Fin N) : Prop :=
  f i < f j ∨ (f i = f j ∧ i ≤ j)

private lemma sortRel_trans {N : ℕ} (f : Fin N → ℝ) : IsTrans (Fin N) (sortRel f) where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

private lemma sortRel_antisymm {N : ℕ} (f : Fin N → ℝ) : Std.Antisymm (sortRel f) where
  antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩ <;>
      first | exact absurd (lt_trans h1 h2) (lt_irrefl _) | exact absurd h1 (by linarith) |
        exact absurd h2 (by linarith) | exact le_antisymm l1 l2

private lemma sortRel_total {N : ℕ} (f : Fin N → ℝ) : Std.Total (sortRel f) where
  total a b := by
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)

private noncomputable def sortList {N : ℕ} (f : Fin N → ℝ) (A : Finset (Fin N)) :
    List (Fin N) :=
  @Finset.sort _ A (sortRel f) (Classical.decRel _) (sortRel_trans f) (sortRel_antisymm f)
    (sortRel_total f)

private lemma mem_sortList {N : ℕ} (f : Fin N → ℝ) (A : Finset (Fin N)) (i : Fin N) :
    i ∈ sortList f A ↔ i ∈ A :=
  @Finset.mem_sort _ A (sortRel f) (Classical.decRel _) (sortRel_trans f)
    (sortRel_antisymm f) (sortRel_total f) i

/-- Select up to `K` elements of `A` with the smallest values of `f` (breaking ties by index). -/
noncomputable def selectTopK {N : ℕ} (f : Fin N → ℝ) (A : Finset (Fin N)) (K : ℕ) :
    Finset (Fin N) := by
  classical
  exact ((sortList f A).take K).toFinset

lemma selectTopK_subset {N : ℕ} (f : Fin N → ℝ) (A : Finset (Fin N)) (K : ℕ) :
    selectTopK f A K ⊆ A := by
  classical
  intro i hi; rw [selectTopK, List.mem_toFinset] at hi
  exact (mem_sortList f A i).mp (List.mem_of_mem_take hi)

lemma selectTopK_card_le {N : ℕ} (f : Fin N → ℝ) (A : Finset (Fin N)) (K : ℕ) :
    (selectTopK f A K).card ≤ K := by
  classical
  rw [selectTopK]
  exact le_trans (List.toFinset_card_le _) (by rw [List.length_take]; exact min_le_left _ _)

lemma selectTopK_card_eq {N : ℕ} (f : Fin N → ℝ) (A : Finset (Fin N)) (K : ℕ) :
    (selectTopK f A K).card = min K A.card := by
  classical
  have hnd : ((sortList f A).take K).Nodup := (@Finset.sort_nodup _ A (sortRel f)
    (Classical.decRel _) (sortRel_trans f) (sortRel_antisymm f) (sortRel_total f)).take
  have hlen : (sortList f A).length = A.card := @Finset.length_sort _ A (sortRel f)
    (Classical.decRel _) (sortRel_trans f) (sortRel_antisymm f) (sortRel_total f)
  rw [selectTopK, List.toFinset_card_of_nodup hnd, List.length_take, hlen]

lemma selectTopK_sorted {N : ℕ} (f : Fin N → ℝ) (A : Finset (Fin N)) (K : ℕ) :
    ∀ i ∈ selectTopK f A K, ∀ j ∈ A, j ∉ selectTopK f A K → f i ≤ f j := by
  classical
  intro i hi j hj hj_not; let L := sortList f A
  have hp : (L.take K ++ L.drop K).Pairwise (sortRel f) := by
    rw [List.take_append_drop]
    exact @Finset.pairwise_sort _ A (sortRel f) (Classical.decRel _) (sortRel_trans f)
      (sortRel_antisymm f) (sortRel_total f)
  have hi_take : i ∈ L.take K := by rwa [selectTopK, List.mem_toFinset] at hi
  have hj_mem : j ∈ L.take K ++ L.drop K := by
    rw [List.take_append_drop]; exact (mem_sortList f A j).mpr hj
  have hj_drop : j ∈ L.drop K := by
    rcases List.mem_append.mp hj_mem with h1 | h2
    · exact absurd (List.mem_toFinset.mpr h1) hj_not
    · exact h2
  rcases (List.pairwise_append.mp hp).2.2 i hi_take j hj_drop with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private lemma sum_eq_inter_add_sdiff {N : ℕ} (A B : Finset (Fin N)) (g : Fin N → ℝ) :
    ∑ i ∈ A, g i = ∑ i ∈ A ∩ B, g i + ∑ i ∈ A \ B, g i := by
  classical
  have hs : A \ (A ∩ B) = A \ B := by ext x; simp
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)), add_comm, hs]

/-- Any `S ⊆ A` of size `min K |A|` whose items have `g`-values no larger than those outside `S`
minimizes `∑_{i ∈ T} g i` over all `T ⊆ A` with `|T| ≤ K` whenever `g ≤ 0` on `A`. -/
theorem sum_le_of_topK {N : ℕ} {g : Fin N → ℝ} {A S T : Finset (Fin N)} {K : ℕ}
    (hS_sub : S ⊆ A) (hS_card : S.card = min K A.card) (hT_sub : T ⊆ A) (hT_card : T.card ≤ K)
    (hnonpos : ∀ i ∈ A, g i ≤ 0) (htop : ∀ i ∈ S, ∀ j ∈ A, j ∉ S → g i ≤ g j) :
    ∑ i ∈ S, g i ≤ ∑ i ∈ T, g i := by
  classical
  have hT_le_S : T.card ≤ S.card := hS_card ▸ le_min hT_card (Finset.card_le_card hT_sub)
  have hdiff_card : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T; rw [Finset.inter_comm] at h2; omega
  have hdiff_le : ∑ i ∈ S \ T, g i ≤ ∑ j ∈ T \ S, g j := by
    by_cases hne : (T \ S).Nonempty
    · obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image (T \ S) g hne
      have hj₀_mem := Finset.mem_sdiff.mp hj₀
      have hS_diff : ∑ i ∈ S \ T, g i ≤ ((S \ T).card : ℝ) * g j₀ :=
        (Finset.sum_le_sum fun i hi ↦
          htop i (Finset.mem_sdiff.mp hi).1 j₀ (hT_sub hj₀_mem.1) hj₀_mem.2).trans_eq (by simp)
      have hT_diff : ((T \ S).card : ℝ) * g j₀ ≤ ∑ j ∈ T \ S, g j :=
        (by simp : ((T \ S).card : ℝ) * g j₀ = ∑ _j ∈ T \ S, g j₀).trans_le
          (Finset.sum_le_sum fun j hj ↦ hj₀_min j hj)
      exact le_trans hS_diff (le_trans (mul_le_mul_of_nonpos_right
        (Nat.cast_le.mpr hdiff_card) (hnonpos j₀ (hT_sub hj₀_mem.1))) hT_diff)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonpos fun i hi ↦ hnonpos i (hS_sub (Finset.mem_sdiff.mp hi).1)
  have hsplitS := sum_eq_inter_add_sdiff S T g; have hsplitT := sum_eq_inter_add_sdiff T S g
  rw [Finset.inter_comm] at hsplitT; linarith

/-- Partition `(lo, hi]` at a sorted list of interior breakpoints into adjacent pairs. -/
def subintervals (lo : ℝ) : List ℝ → ℝ → List (ℝ × ℝ)
  | [], hi => [(lo, hi)]
  | p :: ps, hi => (lo, p) :: subintervals p ps hi

lemma subintervals_length (lo : ℝ) (ps : List ℝ) (hi : ℝ) :
    (subintervals lo ps hi).length = ps.length + 1 := by
  induction ps generalizing lo with
  | nil => rfl
  | cons p ps ih => simp [subintervals, ih]

private lemma pairwise_lt_of_le_nodup :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: xs, hp, hnd => by
    rw [List.pairwise_cons] at hp ⊢; rw [List.nodup_cons] at hnd
    exact ⟨fun y hy ↦ lt_of_le_of_ne (hp.1 y hy) fun heq ↦ hnd.1 (heq ▸ hy),
      pairwise_lt_of_le_nodup hp.2 hnd.2⟩

lemma mem_subintervals_bounds :
    ∀ (ps : List ℝ) (lo hi : ℝ), lo < hi → ps.Pairwise (· < ·) →
      (∀ p ∈ ps, lo < p ∧ p < hi) →
      ∀ seg ∈ subintervals lo ps hi,
        seg.1 < seg.2 ∧ lo ≤ seg.1 ∧ seg.2 ≤ hi ∧ ∀ p ∈ ps, ¬(seg.1 < p ∧ p < seg.2)
  | [], lo, hi, hlohi, _, _, seg, hmem => by
    simp only [subintervals, List.mem_singleton] at hmem; subst hmem
    exact ⟨hlohi, le_rfl, le_rfl, fun _ hp ↦ by simp at hp⟩
  | p :: ps, lo, hi, _, hpair, hbounds, seg, hmem => by
    rw [List.pairwise_cons] at hpair; have hp := hbounds p List.mem_cons_self
    have hps_bounds : ∀ q ∈ ps, p < q ∧ q < hi := fun q hq ↦
      ⟨hpair.1 q hq, (hbounds q (List.mem_cons_of_mem p hq)).2⟩
    simp only [subintervals, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tail
    · refine ⟨hp.1, le_rfl, hp.2.le, fun q hq hbetween ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq_tail
      · exact lt_irrefl _ hbetween.2
      · exact absurd (lt_trans hbetween.2 (hpair.1 q hq_tail)) (lt_irrefl _)
    · obtain ⟨h1, h2, h3, h4⟩ :=
        mem_subintervals_bounds ps p hi hp.2 hpair.2 hps_bounds seg hmem_tail
      refine ⟨h1, le_trans hp.1.le h2, h3, fun q hq hbetween ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq_tail
      · exact absurd (lt_of_le_of_lt h2 hbetween.1) (lt_irrefl _)
      · exact h4 q hq_tail hbetween

lemma exists_mem_subintervals :
    ∀ (ps : List ℝ) (lo hi x : ℝ), x ∈ Set.Ioc lo hi →
      ∃ seg ∈ subintervals lo ps hi, x ∈ Set.Ioc seg.1 seg.2
  | [], lo, hi, _, hx => ⟨(lo, hi), by simp [subintervals], hx⟩
  | p :: ps, lo, hi, x, hx => by
    by_cases hxp : x ≤ p
    · exact ⟨(lo, p), by simp [subintervals], hx.1, hxp⟩
    · obtain ⟨seg, hmem, hseg⟩ := exists_mem_subintervals ps p hi x ⟨lt_of_not_ge hxp, hx.2⟩
      exact ⟨seg, List.mem_cons_of_mem _ hmem, hseg⟩

/-- Uniform bound on `|∂_λ g_S(t, λ)|` for `λ ≥ t / (2 (vTot v + 1))`. -/
noncomputable def gDerivBound (vTotVal rMax t : ℝ) : ℝ :=
  (t + vTotVal * (rMax + t)) * Real.exp (2 * (vTotVal + 1)) /
    (t / (2 * (vTotVal + 1))) ^ 2

lemma gDerivBound_def (vTotVal rMax t : ℝ) :
    gDerivBound vTotVal rMax t =
      (t + vTotVal * (rMax + t)) * Real.exp (2 * (vTotVal + 1)) /
        (t / (2 * (vTotVal + 1))) ^ 2 := by rfl

lemma gDerivBound_pos {vTotVal rMax t : ℝ} (hv : 0 ≤ vTotVal) (hr : 0 ≤ rMax) (ht : 0 < t) :
    0 < gDerivBound vTotVal rMax t := by
  rw [gDerivBound_def]
  exact div_pos (mul_pos (by nlinarith) (Real.exp_pos _)) (sq_pos_of_pos (div_pos ht (by linarith)))

lemma gDerivBound_anti {vTotVal rMax t₁ t₂ : ℝ} (hv : 0 ≤ vTotVal) (hr : 0 ≤ rMax)
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
    gDerivBound vTotVal rMax t₂ ≤ gDerivBound vTotVal rMax t₁ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht; have hv1 : 0 < 2 * (vTotVal + 1) := by linarith
  have hid : ∀ t : ℝ, 0 < t → gDerivBound vTotVal rMax t =
      (2 * (vTotVal + 1)) ^ 2 * Real.exp (2 * (vTotVal + 1)) *
        ((1 + vTotVal) / t + vTotVal * rMax / t ^ 2) := fun t ht_pos ↦ by
    rw [gDerivBound_def]; field_simp [ht_pos.ne', hv1.ne']; ring
  rw [hid t₂ ht₂, hid t₁ ht₁]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_left (by linarith) ht₁ ht)
    (div_le_div_of_nonneg_left (mul_nonneg hv hr) (sq_pos_of_pos ht₁) (by nlinarith)))
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

lemma div_pow_two_ceil_le {d e : ℝ} (he : 0 < e) :
    d / (2 : ℝ) ^ Nat.ceil (Real.log (d / e) / Real.log 2) ≤ e := by
  rcases le_or_gt d e with hle | hlt
  · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (Real.log (d / e) / Real.log 2) :=
      one_le_pow₀ (by norm_num)
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : Real.log (d / e) ≤
        Real.log ((2 : ℝ) ^ Nat.ceil (Real.log (d / e) / Real.log 2)) := by
      rw [Real.log_pow]; exact (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
    have hexp := (Real.log_le_log_iff (lt_trans zero_lt_one ((one_lt_div he).mpr hlt))
      (by positivity)).mp hmul
    rw [div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ he).mp hexp]

/-- Number of bisection steps on `[a, hi]` required to reach interval width `≤ epsG'`. -/
noncomputable def bisectNumSteps (a hi epsG' : ℝ) : ℕ :=
  if hi - a ≤ epsG' then 0 else Nat.ceil (Real.log ((hi - a) / epsG') / Real.log 2)

lemma bisectNumSteps_def (a hi epsG' : ℝ) :
    bisectNumSteps a hi epsG' =
      if hi - a ≤ epsG' then 0 else Nat.ceil (Real.log ((hi - a) / epsG') / Real.log 2) := by rfl

lemma bisectNumSteps_le {a hi b epsG' : ℝ} (ha : 0 ≤ a) (hle : hi ≤ b) (heps : 0 < epsG') :
    (bisectNumSteps a hi epsG' : ℝ) ≤ Real.log (max 1 (b / epsG')) / Real.log 2 + 1 := by
  rw [bisectNumSteps_def]; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs_nn : 0 ≤ Real.log (max 1 (b / epsG')) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le
  split_ifs with hdiff
  · linarith
  · push Not at hdiff
    have hnum_gt1 : 1 < (hi - a) / epsG' := (one_lt_div heps).mpr (by linarith)
    have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.log_pos hnum_gt1).le hlog2.le)
    have hdiv : (hi - a) / epsG' ≤ b / epsG' := div_le_div_of_nonneg_right (by linarith) heps.le
    have hlog_mono := Real.log_le_log (lt_trans zero_lt_one hnum_gt1)
      (le_trans hdiv (le_max_right (1 : ℝ) _))
    linarith [div_le_div_of_nonneg_right hlog_mono hlog2.le]

lemma bisectNumSteps_le_of_le {a hi b epsG' : ℝ} (ha : 0 ≤ a) (hle : hi ≤ b)
    (heps : 0 < epsG') (hb : epsG' ≤ b) :
    (bisectNumSteps a hi epsG' : ℝ) ≤ Real.log (b / epsG') / Real.log 2 + 1 := by
  have h := bisectNumSteps_le ha hle heps; rwa [max_eq_right ((one_le_div heps).mpr hb)] at h

private noncomputable def bisectDerivStep (m : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (p.1 + p.2) / 2; if m mid ≤ 0 then (mid, p.2) else (p.1, mid)

private noncomputable def bisectDerivLoop (m : ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | k + 1, p => bisectDerivLoop m k (bisectDerivStep m p)

private lemma bisectDerivLoop_invariant (m : ℝ → ℝ) (a b : ℝ) :
    ∀ n : ℕ, ∀ l u : ℝ,
      a ≤ l → l < u → u ≤ b → (l = a ∨ m l ≤ 0) → (u = b ∨ 0 ≤ m u) →
      let res := bisectDerivLoop m n (l, u)
      a ≤ res.1 ∧ res.1 < res.2 ∧ res.2 ≤ b ∧ res.2 - res.1 = (u - l) / 2 ^ n ∧
        (res.1 = a ∨ m res.1 ≤ 0) ∧ (res.2 = b ∨ 0 ≤ m res.2) := by
  intro n; induction n with
  | zero => intro l u hal hlu hub hl hu; exact ⟨hal, hlu, hub, by simp [bisectDerivLoop], hl, hu⟩
  | succ n ih =>
    intro l u hal hlu hub hl hu; simp only [bisectDerivLoop, bisectDerivStep]
    split_ifs with hm
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih ((l + u) / 2) u (by linarith) (by linarith) hub (Or.inr hm) hu
      exact ⟨h1, h2, h3, by rw [h4, pow_succ]; ring, h5, h6⟩
    · push Not at hm
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih l ((l + u) / 2) hal (by linarith) (by linarith) hl (Or.inr hm.le)
      exact ⟨h1, h2, h3, by rw [h4, pow_succ]; ring, h5, h6⟩

/-- Minimize `gAssortmentShift v r c t · S` over `Set.Ioc lo hi` via derivative bisection.
Returns `(lam_hat, val_hat)`. -/
noncomputable def minimizeGOnInterval {N : ℕ} (v r : Fin N → ℝ) (c t : ℝ)
    (S : Finset (Fin N)) (lo hi epsG' : ℝ) : ℝ × ℝ :=
  let a₀ := t / (2 * (vTot v + 1))
  if hi ≤ a₀ then (hi, gAssortmentShift v r c t hi S)
  else
    let a := max lo a₀; let k := bisectNumSteps a hi epsG'
    let res := bisectDerivLoop (fun l ↦ gDerivNumer v r t l S) k (a, hi)
    (res.2, gAssortmentShift v r c t res.2 S)

/-- Number of `gAssortmentShift` and `gDerivNumer` evaluations performed by
`minimizeGOnInterval`. -/
noncomputable def minimizeGOnIntervalEvals {N : ℕ} (v : Fin N → ℝ) (t lo hi epsG' : ℝ) : ℕ :=
  let a₀ := t / (2 * (vTot v + 1))
  if hi ≤ a₀ then 1 else bisectNumSteps (max lo a₀) hi epsG' + 1

lemma minimizeGOnIntervalEvals_le {N : ℕ} (v : Fin N → ℝ) {t lo hi b epsG' : ℝ}
    (hlo : 0 ≤ lo) (hle : hi ≤ b) (heps : 0 < epsG') :
    (minimizeGOnIntervalEvals v t lo hi epsG' : ℝ) ≤
      Real.log (max 1 (b / epsG')) / Real.log 2 + 2 := by
  rw [minimizeGOnIntervalEvals]; split_ifs
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrhs : 0 ≤ Real.log (max 1 (b / epsG')) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le
    push_cast; linarith
  · have hlo' : 0 ≤ max lo (t / (2 * (vTot v + 1))) := le_trans hlo (le_max_left _ _)
    have hstep := bisectNumSteps_le hlo' hle heps; push_cast; linarith

lemma minimizeGOnInterval_mem_Ioc {N : ℕ} {v r : Fin N → ℝ} (c : ℝ) (S : Finset (Fin N))
    {t lo hi epsG' : ℝ} (hlohi : lo < hi) :
    (minimizeGOnInterval v r c t S lo hi epsG').1 ∈ Set.Ioc lo hi ∧
      (minimizeGOnInterval v r c t S lo hi epsG').2 =
        gAssortmentShift v r c t (minimizeGOnInterval v r c t S lo hi epsG').1 S := by
  rw [minimizeGOnInterval]; dsimp only; split_ifs with ha₀
  · exact ⟨⟨hlohi, le_rfl⟩, rfl⟩
  · push Not at ha₀; let a := max lo (t / (2 * (vTot v + 1)))
    have hinv := bisectDerivLoop_invariant (fun l ↦ gDerivNumer v r t l S) a hi
      (bisectNumSteps a hi epsG') a hi le_rfl (max_lt hlohi ha₀) le_rfl (Or.inl rfl) (Or.inl rfl)
    exact ⟨⟨lt_of_le_of_lt (le_trans (le_max_left _ _) hinv.1) hinv.2.1, hinv.2.2.1⟩, rfl⟩

lemma minimizeGOnInterval_le {N : ℕ} {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (c : ℝ) (S : Finset (Fin N))
    {t lo hi epsG' : ℝ} (ht : 0 < t) (hlo : 0 ≤ lo) (hlohi : lo < hi) (heps : 0 < epsG') :
    ∀ lam ∈ Set.Ioc lo hi,
      (minimizeGOnInterval v r c t S lo hi epsG').2 ≤
        gAssortmentShift v r c t lam S + gDerivBound (vTot v) rMax t * epsG' := by
  intro lam hlam; let a₀ := t / (2 * (vTot v + 1))
  have ha₀_pos : 0 < a₀ := div_pos ht (by linarith [vTot_nonneg hv])
  have hgB_nn : 0 ≤ gDerivBound (vTot v) rMax t :=
    (gDerivBound_pos (vTot_nonneg hv) hrMax ht).le
  rw [minimizeGOnInterval]; dsimp only; split_ifs with ha₀
  · have hanti := strictAntiOn_gAssortmentShift_smallLam hv hr c ht S
    rcases eq_or_lt_of_le hlam.2 with rfl | hlt
    · linarith [mul_nonneg hgB_nn heps.le]
    · exact le_trans (hanti ⟨lt_of_le_of_lt hlo hlam.1, le_trans hlam.2 ha₀⟩
        ⟨lt_of_le_of_lt hlo hlohi, ha₀⟩ hlt).le (by linarith [mul_nonneg hgB_nn heps.le])
  · push Not at ha₀; let a := max lo a₀
    have ha_lt_hi : a < hi := max_lt hlohi ha₀
    have ha_pos : 0 < a := lt_of_lt_of_le ha₀_pos (le_max_right _ _)
    let k := bisectNumSteps a hi epsG'
    let res := bisectDerivLoop (fun l ↦ gDerivNumer v r t l S) k (a, hi)
    have hinv := bisectDerivLoop_invariant (fun l ↦ gDerivNumer v r t l S) a hi k a hi
      le_rfl ha_lt_hi le_rfl (Or.inl rfl) (Or.inl rfl)
    dsimp only at hinv
    have hcont_Icc : ∀ {p q : ℝ}, a ≤ p → ContinuousOn (fun l ↦ gAssortmentShift v r c t l S)
        (Set.Icc p q) := fun hp l hl ↦
      (continuousAt_gAssortmentShift v r c t (by linarith [ha_pos, hp, hl.1]) S).continuousWithinAt
    have hdiff_Ioo : ∀ {p q : ℝ}, a ≤ p →
        DifferentiableOn ℝ (fun l ↦ gAssortmentShift v r c t l S) (Set.Ioo p q) := fun hp l hl ↦
      (hasDerivAt_gAssortmentShift v r c t S
        (by linarith [ha_pos, hp, hl.1])).differentiableAt.differentiableWithinAt
    obtain ⟨x₀, hx₀_icc, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨res.1, le_rfl, hinv.2.1.le⟩ (hcont_Icc hinv.1)
    have hx₀_global : ∀ x ∈ Set.Icc a hi,
        gAssortmentShift v r c t x₀ S ≤ gAssortmentShift v r c t x S := by
      intro x hx; have hm_mono := monotoneOn_gDerivNumer (r := r) hv t S
      rcases le_or_gt x res.1 with hx_left | hx_left
      · rcases eq_or_lt_of_le hinv.1 with ha_eq | ha_lt
        · rw [le_antisymm hx_left (ha_eq ▸ hx.1)]; exact hx₀_min ⟨le_rfl, hinv.2.1.le⟩
        · have hm_res1 := hinv.2.2.2.2.1.resolve_left ha_lt.ne'
          have hanti : AntitoneOn (fun l ↦ gAssortmentShift v r c t l S) (Set.Icc a res.1) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc a res.1) (hcont_Icc le_rfl)
              (by rw [interior_Icc]; exact hdiff_Ioo le_rfl) fun z hz ↦ ?_
            rw [interior_Icc] at hz; have hz_pos : 0 < z := lt_of_lt_of_le ha_pos hz.1.le
            rw [(hasDerivAt_gAssortmentShift v r c t S hz_pos.ne').deriv]
            exact div_nonpos_of_nonpos_of_nonneg
              (le_trans (hm_mono hz_pos (lt_of_lt_of_le ha_pos hinv.1) hz.2.le) hm_res1)
              (sq_nonneg z)
          exact le_trans (hx₀_min ⟨le_rfl, hinv.2.1.le⟩)
            (hanti ⟨hx.1, hx_left⟩ ⟨hinv.1, le_rfl⟩ hx_left)
      · rcases le_or_gt x res.2 with hx_right | hx_right
        · exact hx₀_min ⟨hx_left.le, hx_right⟩
        · rcases eq_or_lt_of_le hinv.2.2.1 with hb_eq | hb_lt
          · rw [hb_eq] at hx_right; exact absurd hx_right (not_lt.mpr hx.2)
          · have hm_res2 := hinv.2.2.2.2.2.resolve_left hb_lt.ne
            have hres2_pos : 0 < res.2 := lt_of_lt_of_le ha_pos (le_trans hinv.1 hinv.2.1.le)
            have hmono : MonotoneOn (fun l ↦ gAssortmentShift v r c t l S) (Set.Icc res.2 hi) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc res.2 hi)
                (hcont_Icc (le_trans hinv.1 hinv.2.1.le))
                (by rw [interior_Icc]; exact hdiff_Ioo (le_trans hinv.1 hinv.2.1.le)) fun z hz ↦ ?_
              rw [interior_Icc] at hz; have hz_pos : 0 < z := lt_trans hres2_pos hz.1
              rw [(hasDerivAt_gAssortmentShift v r c t S hz_pos.ne').deriv]
              exact div_nonneg (le_trans hm_res2 (hm_mono hres2_pos hz_pos hz.1.le)) (sq_nonneg z)
            exact le_trans (hx₀_min ⟨hinv.2.1.le, le_rfl⟩)
              (hmono ⟨le_rfl, hinv.2.2.1⟩ ⟨hx_right.le, hx.2⟩ hx_right.le)
    have hlam_ge : gAssortmentShift v r c t x₀ S ≤ gAssortmentShift v r c t lam S := by
      rcases le_or_gt a lam with halam | halam
      · exact hx₀_global lam ⟨halam, hlam.2⟩
      · have hanti := strictAntiOn_gAssortmentShift_smallLam hv hr c ht S
        have ha_eq : a = a₀ :=
          max_eq_right ((lt_max_iff.mp (lt_trans hlam.1 halam)).resolve_left (lt_irrefl _)).le
        have hx_a₀ := hx₀_global a ⟨le_rfl, ha_lt_hi.le⟩; rw [ha_eq] at hx_a₀
        exact le_trans hx_a₀ (hanti ⟨lt_of_le_of_lt hlo hlam.1,
          show lam ≤ t / (2 * (vTot v + 1)) from (ha_eq ▸ halam).le⟩
          ⟨ha₀_pos, le_rfl⟩ (ha_eq ▸ halam)).le
    have hwidth : res.2 - res.1 ≤ epsG' := by
      rw [hinv.2.2.2.1]; dsimp only [k]; rw [bisectNumSteps_def]
      split_ifs with hdiff
      · simpa using hdiff
      · exact div_pow_two_ceil_le heps
    have hdiff_val : gAssortmentShift v r c t res.2 S - gAssortmentShift v r c t x₀ S ≤
        gDerivBound (vTot v) rMax t * epsG' := by
      rcases eq_or_lt_of_le hx₀_icc.2 with h_eq | hlt
      · rw [h_eq, sub_self]; exact mul_nonneg hgB_nn heps.le
      · have hx₀_pos : 0 < x₀ := lt_of_lt_of_le ha_pos (le_trans hinv.1 hx₀_icc.1)
        obtain ⟨xi, hxi, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt
          (fun l hl ↦ (continuousAt_gAssortmentShift v r c t
            (by linarith [hx₀_pos, hl.1]) S).continuousWithinAt)
          (fun l hl ↦ hasDerivAt_gAssortmentShift v r c t S (by linarith [hx₀_pos, hl.1]))
        have hbound := abs_deriv_gAssortmentShift_le hv hr hrMax hrm ht.le ha₀_pos
          (le_trans (le_max_right _ _) (le_trans hinv.1 (le_trans hx₀_icc.1 hxi.1.le))) S
        have hta : t / a₀ = 2 * (vTot v + 1) := by
          dsimp only [a₀]; have hvt : (2 * (vTot v + 1)) ≠ 0 := by linarith [vTot_nonneg hv]
          field_simp [ht.ne', hvt]
        rw [hta] at hbound
        have hle_gb : |gDerivNumer v r t xi S / xi ^ 2| ≤ gDerivBound (vTot v) rMax t := by
          simpa only [gDerivBound_def, a₀] using hbound
        have hdx : 0 ≤ res.2 - x₀ := sub_nonneg.mpr hlt.le
        rw [show gAssortmentShift v r c t res.2 S - gAssortmentShift v r c t x₀ S =
            (gDerivNumer v r t xi S / xi ^ 2) * (res.2 - x₀) by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]]
        exact le_trans (le_abs_self _) (by
          rw [abs_mul, abs_of_nonneg hdx]
          exact mul_le_mul hle_gb (by linarith [hx₀_icc.1]) hdx hgB_nn)
    linarith

end IntervalSelectionAndBisection

section ApproxGEvaluator

variable {N : ℕ}

/-- Finite set of pairwise and zero-crossing points on `(0, BMax)` among curves in `𝒩(t)`. -/
noncomputable def crossingFinset (v r : Fin N → ℝ) (c t BMax : ℝ) : Finset ℝ := by
  classical
  exact if h : 0 < c ∧ c ≤ 1 ∧ ∀ i, 0 ≤ v i then
    let A := aboveRevSet r t
    let hA_v : ∀ i ∈ A, 0 ≤ v i := fun i _ ↦ h.2.2 i
    let hA_r : ∀ i ∈ A, t ≤ r i := fun _ hi ↦ mem_aboveRevSet.mp hi
    (((pairCrossingPoints_finite h.1 h.2.1 hA_v hA_r).1.inter_of_left (Set.Ioo 0 BMax)).union
      ((zeroCrossingPoints_finite_and_ncard_le (c := c) hA_v hA_r).1.inter_of_left
        (Set.Ioo 0 BMax))).toFinset
  else ∅

lemma mem_crossingFinset {v r : Fin N → ℝ} {c t BMax x : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hv : ∀ i, 0 ≤ v i) :
    x ∈ crossingFinset v r c t BMax ↔
      x ∈ Set.Ioo 0 BMax ∧
        (x ∈ pairCrossingPoints v r c t (aboveRevSet r t) ∨
          x ∈ zeroCrossingPoints v r c t (aboveRevSet r t)) := by
  classical
  rw [crossingFinset]; split_ifs with hcond
  · rw [Set.Finite.mem_toFinset]; simp only [Set.mem_union, Set.mem_inter_iff]; tauto
  · exact absurd ⟨hc0, hc1, hv⟩ hcond

lemma crossingFinset_card_le {v r : Fin N → ℝ} {c t BMax : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hv : ∀ i, 0 ≤ v i) :
    (crossingFinset v r c t BMax).card ≤ N * (N - 1) / 2 + N := by
  classical
  rw [crossingFinset]; split_ifs with hcond
  · let A := aboveRevSet r t
    have hP := pairCrossingPoints_finite (r := r) (t := t) (A := A) hc0 hc1
      (fun i _ ↦ hv i) (fun _ hi ↦ mem_aboveRevSet.mp hi)
    have hZ := zeroCrossingPoints_finite_and_ncard_le (r := r) (c := c) (t := t) (A := A)
      (fun i _ ↦ hv i) (fun _ hi ↦ mem_aboveRevSet.mp hi)
    rw [← Set.ncard_eq_toFinset_card _ ((hP.1.inter_of_left _).union (hZ.1.inter_of_left _))]
    have hcard : A.card ≤ N := by simpa using Finset.card_le_univ A
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add
      (le_trans (Set.ncard_le_ncard Set.inter_subset_left hP.1)
        (le_trans hP.2
          (Nat.div_le_div_right (Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1)))))
      (le_trans (Set.ncard_le_ncard Set.inter_subset_left hZ.1) (le_trans hZ.2 hcard)))
  · exact absurd ⟨hc0, hc1, hv⟩ hcond

lemma crossingFinset_card_le_one {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (t BMax : ℝ) :
    (crossingFinset v r 1 t BMax).card ≤ N * (N - 1) / 2 := by
  classical
  rw [crossingFinset]; split_ifs with hcond
  · let A := aboveRevSet r t
    have hA_v : ∀ i ∈ A, 0 ≤ v i := fun i _ ↦ hv i
    have hA_r : ∀ i ∈ A, t ≤ r i := fun _ hi ↦ mem_aboveRevSet.mp hi
    have hP := pairCrossingPoints_finite zero_lt_one le_rfl hA_v hA_r
    have hZ0 := zeroCrossingPoints_eq_empty_of_one hA_v hA_r
    have hZ_empty : zeroCrossingPoints v r 1 t A ∩ Set.Ioo 0 BMax = ∅ := by
      rw [hZ0, Set.empty_inter]
    rw [← Set.ncard_eq_toFinset_card _ ((hP.1.inter_of_left _).union
      (hZ_empty.symm ▸ Set.finite_empty)), hZ_empty, Set.union_empty]
    have hcard : A.card ≤ N := by simpa using Finset.card_le_univ A
    exact le_trans (Set.ncard_le_ncard Set.inter_subset_left hP.1)
      (le_trans hP.2 (Nat.div_le_div_right (Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1))))
  · exact absurd ⟨zero_lt_one, le_rfl, hv⟩ hcond

/-- Subintervals `(λ_{ℓ-1}, λ_ℓ]` searched by Algorithm 4 (`alg: computation new 2`). -/
noncomputable def evalApproxGIntervals (v r : Fin N → ℝ) (c t BMax : ℝ) : List (ℝ × ℝ) :=
  subintervals 0 ((crossingFinset v r c t BMax).sort) BMax

private lemma evalApproxGIntervals_mem_lo {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {c t BMax : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hBMax : 0 < BMax) {seg : ℝ × ℝ}
    (hseg : seg ∈ evalApproxGIntervals v r c t BMax) :
    0 ≤ seg.1 := by
  rw [evalApproxGIntervals] at hseg
  exact (mem_subintervals_bounds ((crossingFinset v r c t BMax).sort) 0 BMax hBMax
    (pairwise_lt_of_le_nodup (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _))
    (fun p hp ↦ ((mem_crossingFinset hc0 hc1 hv).mp ((Finset.mem_sort _).mp hp)).1)
    seg hseg).2.1

private noncomputable def evalInterval (v r : Fin N → ℝ) (c t : ℝ) (B : Finset (Fin N) → ℝ)
    (K : ℕ) (epsG' : ℝ) (seg : ℝ × ℝ) : Option (ℝ × Finset (Fin N) × ℝ) := by
  classical
  let mid := (seg.1 + seg.2) / 2
  let S := selectTopK (gCurveShift v r c t mid)
    ((aboveRevSet r t).filter fun i ↦ gCurveShift v r c t mid i ≤ 0) K
  let upper := min seg.2 (B S)
  exact if seg.1 < upper then
    let res := minimizeGOnInterval v r c t S seg.1 upper epsG'; some (res.2, S, res.1)
  else none

private noncomputable def evalIntervalEvals (v r : Fin N → ℝ) (c t : ℝ) (B : Finset (Fin N) → ℝ)
    (K : ℕ) (epsG' : ℝ) (seg : ℝ × ℝ) : ℕ := by
  classical
  let mid := (seg.1 + seg.2) / 2
  let S := selectTopK (gCurveShift v r c t mid)
    ((aboveRevSet r t).filter fun i ↦ gCurveShift v r c t mid i ≤ 0) K
  let upper := min seg.2 (B S)
  exact if seg.1 < upper then minimizeGOnIntervalEvals v t seg.1 upper epsG' else 0

private noncomputable def pickBetter {α β : Type*} :
    Option (ℝ × α × β) → Option (ℝ × α × β) → Option (ℝ × α × β)
  | none, y => y
  | x, none => x
  | some x, some y => if x.1 ≤ y.1 then some x else some y

private lemma foldl_pickBetter_mem {γ : Type*} (f : γ → Option (ℝ × Finset (Fin N) × ℝ)) :
    ∀ (l : List γ) (acc : Option (ℝ × Finset (Fin N) × ℝ)) (best : ℝ × Finset (Fin N) × ℝ),
      l.foldl (fun a x ↦ pickBetter a (f x)) acc = some best →
      acc = some best ∨ ∃ x ∈ l, f x = some best
  | [], acc, best, h => Or.inl h
  | x :: xs, acc, best, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_pickBetter_mem f xs (pickBetter acc (f x)) best h with hacc | ⟨y, hy, hfy⟩
    · cases hfx : f x with
      | none =>
        rw [hfx, show pickBetter acc none = acc by cases acc <;> rfl] at hacc; exact Or.inl hacc
      | some v =>
        rw [hfx] at hacc; cases acc with
        | none =>
          simp only [pickBetter] at hacc; exact Or.inr ⟨x, List.mem_cons_self, hfx.trans hacc⟩
        | some a =>
          simp only [pickBetter] at hacc; split_ifs at hacc
          · exact Or.inl (congrArg some (Option.some.inj hacc))
          · exact Or.inr ⟨x, List.mem_cons_self, hfx.trans hacc⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private lemma foldl_pickBetter_le {γ : Type*} (f : γ → Option (ℝ × Finset (Fin N) × ℝ)) :
    ∀ (l : List γ) (acc : Option (ℝ × Finset (Fin N) × ℝ)),
      (∀ a, acc = some a → ∃ best,
        l.foldl (fun s x ↦ pickBetter s (f x)) acc = some best ∧ best.1 ≤ a.1) ∧
      (∀ x ∈ l, ∀ v, f x = some v → ∃ best,
        l.foldl (fun s x ↦ pickBetter s (f x)) acc = some best ∧ best.1 ≤ v.1)
  | [], acc => ⟨fun a ha ↦ ⟨a, ha, le_rfl⟩, fun x hx ↦ by simp at hx⟩
  | x :: xs, acc => by
    have ih := foldl_pickBetter_le f xs (pickBetter acc (f x))
    refine ⟨fun a ha ↦ ?_, fun y hy v hfv ↦ ?_⟩
    · have hpa : ∃ a', pickBetter acc (f x) = some a' ∧ a'.1 ≤ a.1 := by
        rw [ha]; cases f x with
        | none => exact ⟨a, rfl, le_rfl⟩
        | some v =>
          simp only [pickBetter]; split_ifs with hle
          · exact ⟨a, rfl, le_rfl⟩
          · exact ⟨v, rfl, le_of_not_ge hle⟩
      obtain ⟨a', ha', ha'_le⟩ := hpa; obtain ⟨best, hbest, hbest_le⟩ := ih.1 a' ha'
      exact ⟨best, hbest, le_trans hbest_le ha'_le⟩
    · rcases List.mem_cons.mp hy with rfl | hy_xs
      · have hpv : ∃ a', pickBetter acc (f y) = some a' ∧ a'.1 ≤ v.1 := by
          rw [hfv]; cases acc with
          | none => exact ⟨v, rfl, le_rfl⟩
          | some a =>
            simp only [pickBetter]; split_ifs with hle
            · exact ⟨a, rfl, hle⟩
            · exact ⟨v, rfl, le_rfl⟩
        obtain ⟨a', ha', ha'_le⟩ := hpv; obtain ⟨best, hbest, hbest_le⟩ := ih.1 a' ha'
        exact ⟨best, hbest, le_trans hbest_le ha'_le⟩
      · exact ih.2 y hy_xs v hfv

/-- Algorithm 4 (`alg: computation new 2`): approximately evaluates `G(t)` by partitioning
`(0, BMax]` across curve intersections and bisecting each unimodal subinterval. Returns
`(val_hat, S_hat, lam_hat)`. -/
noncomputable def evalApproxG (v r : Fin N → ℝ) (c t BMax : ℝ) (B : Finset (Fin N) → ℝ)
    (K : ℕ) (epsG' : ℝ) : ℝ × Finset (Fin N) × ℝ :=
  let segs := evalApproxGIntervals v r c t BMax
  match segs.foldl (fun acc seg ↦ pickBetter acc (evalInterval v r c t B K epsG' seg)) none with
  | some res => res
  | none => (gAssortmentShift v r c t (B ∅) ∅, ∅, B ∅)

/-- Number of subintervals processed by `evalApproxG`. -/
noncomputable def evalApproxGNumIntervals (v r : Fin N → ℝ) (c t BMax : ℝ) : ℕ :=
  (evalApproxGIntervals v r c t BMax).length

/-- Total number of `gAssortmentShift` and `gDerivNumer` evaluations performed by one call to
`evalApproxG`. -/
noncomputable def evalApproxGSumEvals (v r : Fin N → ℝ) (c t BMax : ℝ) (B : Finset (Fin N) → ℝ)
    (K : ℕ) (epsG' : ℝ) : ℕ :=
  ((evalApproxGIntervals v r c t BMax).map (evalIntervalEvals v r c t B K epsG')).sum

lemma evalApproxGNumIntervals_le_one {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (t BMax : ℝ) :
    evalApproxGNumIntervals v r 1 t BMax ≤ N * (N - 1) / 2 + 1 := by
  rw [evalApproxGNumIntervals, evalApproxGIntervals, subintervals_length, Finset.length_sort]
  exact Nat.add_le_add_right (crossingFinset_card_le_one hv t BMax) 1

lemma evalApproxGNumIntervals_le {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (t BMax : ℝ) :
    evalApproxGNumIntervals v r c t BMax ≤ N * (N - 1) / 2 + N + 1 := by
  rw [evalApproxGNumIntervals, evalApproxGIntervals, subintervals_length, Finset.length_sort]
  exact Nat.add_le_add_right (crossingFinset_card_le hc0 hc1 hv) 1

lemma evalApproxGSumEvals_le {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {c t BMax : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S) (hB_max : ∀ S, B S ≤ BMax)
    (K : ℕ) {epsG' : ℝ} (heps : 0 < epsG') :
    (evalApproxGSumEvals v r c t BMax B K epsG' : ℝ) ≤
      (evalApproxGNumIntervals v r c t BMax : ℝ) *
        (Real.log (max 1 (BMax / epsG')) / Real.log 2 + 2) := by
  classical
  rw [evalApproxGSumEvals, evalApproxGNumIntervals]
  let bound : ℝ := Real.log (max 1 (BMax / epsG')) / Real.log 2 + 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound_nn : 0 ≤ bound := add_nonneg
    (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le) (by norm_num)
  have hBMax : 0 < BMax := lt_of_lt_of_le (hB_pos ∅) (hB_max ∅)
  have hsum_le : ∀ (l : List (ℝ × ℝ)),
      (∀ x ∈ l, (evalIntervalEvals v r c t B K epsG' x : ℝ) ≤ bound) →
      ((l.map (evalIntervalEvals v r c t B K epsG')).sum : ℝ) ≤ (l.length : ℝ) * bound := by
    intro l hl; induction l with
    | nil => simp
    | cons seg segs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hl seg List.mem_cons_self, ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)]
  refine hsum_le (evalApproxGIntervals v r c t BMax) fun seg hseg ↦ ?_
  have hseg_lo := evalApproxGIntervals_mem_lo hv hc0 hc1 hBMax hseg
  rw [evalIntervalEvals]; split_ifs
  · exact minimizeGOnIntervalEvals_le v hseg_lo (le_trans (min_le_right _ _) (hB_max _)) heps
  · simpa using hbound_nn

lemma evalApproxG_feasible {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {c t BMax : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hBMax : 0 < BMax) {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S)
    (K : ℕ) {epsG' : ℝ} :
    let res := evalApproxG v r c t BMax B K epsG'
    res.2.1 ⊆ aboveRevSet r t ∧ res.2.1.card ≤ K ∧ res.2.2 ∈ Set.Ioc 0 (B res.2.1) ∧
      res.1 = gAssortmentShift v r c t res.2.2 res.2.1 := by
  classical
  dsimp only [evalApproxG]; let segs := evalApproxGIntervals v r c t BMax
  cases hfold : segs.foldl (fun acc seg ↦ pickBetter acc (evalInterval v r c t B K epsG' seg))
      none with
  | none => exact ⟨Finset.empty_subset _, Nat.zero_le K, ⟨hB_pos ∅, le_rfl⟩, rfl⟩
  | some best =>
    rcases foldl_pickBetter_mem (evalInterval v r c t B K epsG') segs none best hfold with
      hnone | ⟨seg, hseg_mem, heval⟩
    · simp at hnone
    · have hseg_lo := evalApproxGIntervals_mem_lo hv hc0 hc1 hBMax hseg_mem
      rw [evalInterval] at heval; dsimp only at heval
      split_ifs at heval with hlt
      simp only [Option.some.injEq] at heval; subst heval
      let mid := (seg.1 + seg.2) / 2
      let S := selectTopK (gCurveShift v r c t mid)
        ((aboveRevSet r t).filter fun i ↦ gCurveShift v r c t mid i ≤ 0) K
      have hm := minimizeGOnInterval_mem_Ioc (v := v) (r := r) c S (t := t) (epsG' := epsG') hlt
      exact ⟨Finset.Subset.trans (selectTopK_subset _ _ _) (Finset.filter_subset _ _),
        selectTopK_card_le _ _ _,
        ⟨lt_of_le_of_lt hseg_lo hm.1.1, le_trans hm.1.2 (min_le_right _ _)⟩, hm.2⟩

private lemma nonneg_on_Ioo_of_no_zero {f : ℝ → ℝ} {lo hi mid : ℝ}
    (hcont : ∀ p ∈ Set.Ioo lo hi, ContinuousAt f p)
    (hno0 : ∀ p ∈ Set.Ioo lo hi, f p = 0 → False)
    (hmid : mid ∈ Set.Ioo lo hi) (hf_mid : 0 ≤ f mid) :
    ∀ lam ∈ Set.Ioo lo hi, 0 ≤ f lam := by
  intro lam hlam; by_contra hlt; push Not at hlt
  rcases le_or_gt lam mid with hlm | hlm
  · obtain ⟨p, hp_icc, hp_eq⟩ := isPreconnected_Icc.intermediate_value
      (Set.left_mem_Icc.mpr hlm) (Set.right_mem_Icc.mpr hlm)
      (fun z hz ↦ (hcont z ⟨lt_of_lt_of_le hlam.1 hz.1,
        lt_of_le_of_lt hz.2 hmid.2⟩).continuousWithinAt) ⟨hlt.le, hf_mid⟩
    exact hno0 p ⟨lt_of_lt_of_le hlam.1 hp_icc.1, lt_of_le_of_lt hp_icc.2 hmid.2⟩ hp_eq
  · obtain ⟨p, hp_icc, hp_eq⟩ := isPreconnected_Icc.intermediate_value
      (Set.left_mem_Icc.mpr hlm.le) (Set.right_mem_Icc.mpr hlm.le)
      (fun z hz ↦ (hcont z ⟨lt_of_lt_of_le hmid.1 hz.1,
        lt_of_le_of_lt hz.2 hlam.2⟩).continuousWithinAt.neg)
      (⟨neg_nonpos.mpr hf_mid, neg_nonneg.mpr hlt.le⟩ : (0 : ℝ) ∈ Set.Icc (-f mid) (-f lam))
    exact hno0 p ⟨lt_of_lt_of_le hmid.1 hp_icc.1, lt_of_le_of_lt hp_icc.2 hlam.2⟩
      (neg_eq_zero.mp hp_eq)

private lemma gAssortmentShift_le_of_forall_Ioo {v r : Fin N → ℝ} (c t lo hi : ℝ)
    (hlo : 0 ≤ lo) (S₁ S₂ : Finset (Fin N))
    (hle : ∀ l ∈ Set.Ioo lo hi, gAssortmentShift v r c t l S₁ ≤ gAssortmentShift v r c t l S₂)
    {lam : ℝ} (hlam : lam ∈ Set.Ioc lo hi) :
    gAssortmentShift v r c t lam S₁ ≤ gAssortmentShift v r c t lam S₂ := by
  let seq : ℕ → ℝ := fun n ↦ lam - (lam - lo) / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo lo hi := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_lt : (lam - lo) / ((n : ℝ) + 2) < lam - lo :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [sub_pos.mpr hlam.1])
    have hdiv_pos : 0 < (lam - lo) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlam.1) (by linarith)
    exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith [hlam.2]⟩
  have htend : Tendsto seq atTop (𝓝 lam) := by
    simpa [seq] using (tendsto_const_nhds (x := lam)).sub
      ((tendsto_const_nhds (x := lam - lo)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  exact le_of_tendsto_of_tendsto
    ((continuousAt_gAssortmentShift v r c t (lt_of_le_of_lt hlo hlam.1).ne' S₁).tendsto.comp htend)
    ((continuousAt_gAssortmentShift v r c t (lt_of_le_of_lt hlo hlam.1).ne' S₂).tendsto.comp htend)
    (Eventually.of_forall fun n ↦ hle (seq n) (hseq_mem n))

/-- Correctness guarantee for `evalApproxG` (`alg: computation new 2`): if the optimal high-revenue
pair `(S', λ)` satisfies `gAssortmentShift ≤ target` and the target implies `λ ≤ B S'`, then
`evalApproxG` attains within `gDerivBound * epsG'` of `gMinAboveRev`. -/
theorem evalApproxG_spec {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) {c t target BMax : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (ht : 0 < t) (hBMax_pos : 0 < BMax)
    {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S) (hB_max : ∀ S, B S ≤ BMax)
    (hB_target : ∀ S' l, 0 < l → l ≤ BMax → gAssortmentShift v r c t l S' ≤ target → l ≤ B S')
    {K : ℕ} {epsG' : ℝ} (heps : 0 < epsG')
    (hle_target : gMinAboveRev v r c B K t ≤ target) :
    (evalApproxG v r c t BMax B K epsG').1 ≤
      gMinAboveRev v r c B K t + gDerivBound (vTot v) rMax t * epsG' := by
  classical
  rw [gMinAboveRev_def] at hle_target ⊢
  obtain ⟨S_star, hS_sub, hS_card, lam_star, hlam_star, hstar_eq⟩ :=
    exists_gAssortmentShift_eq_gMinOver (P := fun t S ↦ S ⊆ aboveRevSet r t) hv hr c hB_pos K ht
      (Finset.empty_subset _)
  rw [← hstar_eq] at hle_target ⊢
  have hlam_ioc : lam_star ∈ Set.Ioc 0 BMax := ⟨hlam_star.1, le_trans hlam_star.2 (hB_max S_star)⟩
  let segs := evalApproxGIntervals v r c t BMax
  obtain ⟨seg, hseg_mem, hlam_seg⟩ :=
    exists_mem_subintervals ((crossingFinset v r c t BMax).sort) 0 BMax lam_star hlam_ioc
  have hseg_b := mem_subintervals_bounds ((crossingFinset v r c t BMax).sort) 0 BMax hBMax_pos
    (pairwise_lt_of_le_nodup (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _))
    (fun p hp ↦ ((mem_crossingFinset hc0 hc1 hv).mp ((Finset.mem_sort _).mp hp)).1)
    seg hseg_mem
  have hdisj_pair : ∀ p ∈ pairCrossingPoints v r c t (aboveRevSet r t),
      ¬(seg.1 < p ∧ p < seg.2) := fun p hp hb ↦ hseg_b.2.2.2 p
    ((Finset.mem_sort _).mpr ((mem_crossingFinset hc0 hc1 hv).mpr
      ⟨⟨lt_of_le_of_lt hseg_b.2.1 hb.1, lt_of_lt_of_le hb.2 hseg_b.2.2.1⟩, Or.inl hp⟩)) hb
  have hdisj_zero : ∀ p ∈ zeroCrossingPoints v r c t (aboveRevSet r t),
      ¬(seg.1 < p ∧ p < seg.2) := fun p hp hb ↦ hseg_b.2.2.2 p
    ((Finset.mem_sort _).mpr ((mem_crossingFinset hc0 hc1 hv).mpr
      ⟨⟨lt_of_le_of_lt hseg_b.2.1 hb.1, lt_of_lt_of_le hb.2 hseg_b.2.2.1⟩, Or.inr hp⟩)) hb
  let mid := (seg.1 + seg.2) / 2
  have hmid_ioo : mid ∈ Set.Ioo seg.1 seg.2 :=
    ⟨by dsimp only [mid]; linarith [hseg_b.1], by dsimp only [mid]; linarith [hseg_b.1]⟩
  let A := aboveRevSet r t; let A_neg := A.filter fun i ↦ gCurveShift v r c t mid i ≤ 0
  let S_seg := selectTopK (gCurveShift v r c t mid) A_neg K
  have hIoo_le : ∀ l ∈ Set.Ioo seg.1 seg.2,
      gAssortmentShift v r c t l S_seg ≤ gAssortmentShift v r c t l S_star := by
    intro l hl
    have hcont_i : ∀ i p, p ∈ Set.Ioo seg.1 seg.2 →
        ContinuousAt (fun z ↦ gCurveShift v r c t z i) p := fun i p hp ↦
      continuousAt_gCurveShift v r c t (lt_of_le_of_lt hseg_b.2.1 hp.1).ne' i
    have hdrop : gAssortmentShift v r c t l (S_star ∩ A_neg) ≤
        gAssortmentShift v r c t l S_star := by
      rw [gAssortmentShift_def, gAssortmentShift_def, add_le_add_iff_left]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i hiS hi_not ↦ ?_
      have hiA : i ∈ A := hS_sub hiS
      have hgt : 0 < gCurveShift v r c t mid i := by
        by_contra hle; push Not at hle
        exact hi_not (Finset.mem_inter.mpr ⟨hiS, Finset.mem_filter.mpr ⟨hiA, hle⟩⟩)
      exact nonneg_on_Ioo_of_no_zero (hcont_i i)
        (fun p hp hp0 ↦ hdisj_zero p (mem_zeroCrossingPoints.mpr
          ⟨lt_of_le_of_lt hseg_b.2.1 hp.1, i, hiA, hp0, mid,
            lt_of_le_of_lt hseg_b.2.1 hmid_ioo.1, hgt.ne'⟩) ⟨hp.1, hp.2⟩)
        hmid_ioo hgt.le l hl
    have htop_sum : ∑ i ∈ S_seg, gCurveShift v r c t l i ≤
        ∑ i ∈ S_star ∩ A_neg, gCurveShift v r c t l i := by
      refine sum_le_of_topK (selectTopK_subset _ _ _) (selectTopK_card_eq _ _ _)
        Finset.inter_subset_right (le_trans (Finset.card_le_card Finset.inter_subset_left) hS_card)
        (fun i hi ↦ ?_) (fun i hiS j hjA hj_not ↦ ?_)
      · by_contra hgt; push Not at hgt
        have hnonneg : 0 ≤ -gCurveShift v r c t mid i := by linarith [(Finset.mem_filter.mp hi).2]
        have hle0 := nonneg_on_Ioo_of_no_zero (fun p hp ↦ (hcont_i i p hp).neg)
          (fun p hp hp0 ↦ hdisj_zero p (mem_zeroCrossingPoints.mpr
            ⟨lt_of_le_of_lt hseg_b.2.1 hp.1, i, (Finset.mem_filter.mp hi).1,
              neg_eq_zero.mp hp0, l, lt_of_le_of_lt hseg_b.2.1 hl.1, hgt.ne'⟩) ⟨hp.1, hp.2⟩)
          hmid_ioo hnonneg l hl
        rw [Pi.neg_apply] at hle0; linarith
      · have hij_mid := selectTopK_sorted _ _ _ i hiS j hjA hj_not
        by_cases hij : i = j
        · subst hij; exact le_rfl
        · by_contra hgt; push Not at hgt
          have hnonneg : 0 ≤ gCurveShift v r c t mid j - gCurveShift v r c t mid i := by linarith
          have h0 := nonneg_on_Ioo_of_no_zero (fun p hp ↦ (hcont_i j p hp).sub (hcont_i i p hp))
            (fun p hp hp0 ↦ hdisj_pair p (mem_pairCrossingPoints.mpr
              ⟨lt_of_le_of_lt hseg_b.2.1 hp.1, i,
                (Finset.mem_filter.mp (selectTopK_subset _ _ _ hiS)).1,
                j, (Finset.mem_filter.mp hjA).1, hij, (sub_eq_zero.mp hp0).symm,
                l, lt_of_le_of_lt hseg_b.2.1 hl.1, sub_ne_zero.mp (by linarith)⟩)
              ⟨hp.1, hp.2⟩)
            hmid_ioo hnonneg l hl
          rw [Pi.sub_apply] at h0; linarith
    have hswap :
        gAssortmentShift v r c t l S_seg ≤ gAssortmentShift v r c t l (S_star ∩ A_neg) := by
      rw [gAssortmentShift_def, gAssortmentShift_def, add_le_add_iff_left]; exact htop_sum
    exact le_trans hswap hdrop
  have hlam_le := gAssortmentShift_le_of_forall_Ioo c t seg.1 seg.2 hseg_b.2.1 S_seg S_star
    hIoo_le hlam_seg
  have hlam_B : lam_star ≤ B S_seg :=
    hB_target S_seg lam_star hlam_ioc.1 hlam_ioc.2 (le_trans hlam_le hle_target)
  have hupper : seg.1 < min seg.2 (B S_seg) :=
    lt_min (lt_of_lt_of_le hlam_seg.1 hlam_seg.2) (lt_of_lt_of_le hlam_seg.1 hlam_B)
  let res := minimizeGOnInterval v r c t S_seg seg.1 (min seg.2 (B S_seg)) epsG'
  have heval_seg : evalInterval v r c t B K epsG' seg = some (res.2, S_seg, res.1) := by
    rw [evalInterval]; dsimp only; split_ifs with hlt'
    · rfl
    · exact absurd hupper hlt'
  obtain ⟨best, hfold, hbest_le⟩ :=
    (foldl_pickBetter_le (evalInterval v r c t B K epsG') segs none).2 seg
      (by simpa [segs, evalApproxGIntervals] using hseg_mem) (res.2, S_seg, res.1) heval_seg
  have heval_val : (evalApproxG v r c t BMax B K epsG').1 = best.1 := by
    dsimp only [evalApproxG]; rw [show evalApproxGIntervals v r c t BMax = segs from rfl, hfold]
  rw [heval_val]
  exact le_trans hbest_le (le_trans (minimizeGOnInterval_le hv hr hrMax hrm c S_seg ht hseg_b.2.1
    hupper heps lam_star ⟨hlam_seg.1, le_min hlam_seg.2 hlam_B⟩) (by linarith))

end ApproxGEvaluator

end Papers.arxiv_2602_10696
