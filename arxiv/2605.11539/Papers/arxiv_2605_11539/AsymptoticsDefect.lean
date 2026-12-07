module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11539.LargeDegreeSymmetry
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Limiting Defect Sets and Large-Cluster Upper Bounds

This module formalizes the first part of Section 4.4 of Angel, Ray, and Spinka
(`arXiv:2605.11539v1`) under standard Lean axioms: the limiting defect sets $S_\infty^\pm$ and
$S_\infty$, the root defect component $K_\infty$, almost-sure structural properties of the
limiting game value $V_\infty$, and upper bounds on $\Pr(|K_\infty| \ge 3)$.

## Main declarations

* `Papers.arxiv_2605_11539.limitPosDefectSet`, `limitNegDefectSet`, `limitDefectSet`,
  `limitDefectRootComp`, `limitDefectProb`: limiting defect sets $S_\infty^\pm, S_\infty$, root
  component $K_\infty$, and $p = \Pr(V_\infty \ne 0)$.
* `Papers.arxiv_2605_11539.GoodLimit`, `ae_goodLimit`: full-measure event on which $V_\infty$
  satisfies the min-max recursion, parity relation, and finite defect cluster property.
* `Papers.arxiv_2605_11539.prob_limitDefectRootComp_ncard_gt_le`,
  `prob_limitDefectRootComp_ncard_eq_three_le`, `prob_limitDefectRootComp_ncard_eq_four_le`,
  `prob_limitDefectRootComp_ncard_ge_three_isBigO`: upper bounds for $|K_\infty| \ge 3$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology Asymptotics
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 1. Limiting Defect Sets $S_\infty^\pm$, Root Component $K_\infty$, and Tail Bounds -/

/-- The positive limiting defect set $S_\infty^+(\omega) = \{v : V_\infty(v) > 0\}$. -/
def limitPosDefectSet {d : ℕ} (ω : CookieSpace d) : Set (TreeVertex d) :=
  {v : TreeVertex d | 0 < limitGameValueAt ω v}

/-- The negative limiting defect set $S_\infty^-(\omega) = \{v : V_\infty(v) < -1\}$. -/
def limitNegDefectSet {d : ℕ} (ω : CookieSpace d) : Set (TreeVertex d) :=
  {v : TreeVertex d | limitGameValueAt ω v < -1}

/-- The total limiting defect set $S_\infty = S_\infty^+ \cup S_\infty^-$. -/
def limitDefectSet {d : ℕ} (ω : CookieSpace d) : Set (TreeVertex d) :=
  limitPosDefectSet ω ∪ limitNegDefectSet ω

/-- The connected component $K_\infty(\omega)$ of the root in $S_\infty(\omega)$. -/
def limitDefectRootComp {d : ℕ} (ω : CookieSpace d) : Set (TreeVertex d) :=
  rootConnectedComp (limitDefectSet ω)

/-- The root defect probability $p(d) = \Pr(V_\infty \ne 0)$. -/
noncomputable def limitDefectProb (d : ℕ) : ℝ :=
  (cookieMeasure d).real {ω | limitGameValue ω ≠ 0}

theorem limitPosDefectSet_def {d : ℕ} (ω : CookieSpace d) :
    limitPosDefectSet ω = {v : TreeVertex d | 0 < limitGameValueAt ω v} := by rfl
theorem limitNegDefectSet_def {d : ℕ} (ω : CookieSpace d) :
    limitNegDefectSet ω = {v : TreeVertex d | limitGameValueAt ω v < -1} := by rfl
theorem limitDefectSet_def {d : ℕ} (ω : CookieSpace d) :
    limitDefectSet ω = limitPosDefectSet ω ∪ limitNegDefectSet ω := by rfl
theorem limitDefectRootComp_def {d : ℕ} (ω : CookieSpace d) :
    limitDefectRootComp ω = rootConnectedComp (limitDefectSet ω) := by rfl
theorem limitDefectProb_def (d : ℕ) :
    limitDefectProb d = (cookieMeasure d).real {ω | limitGameValue ω ≠ 0} := by rfl

@[simp, grind =]
theorem mem_limitPosDefectSet_iff {d : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ limitPosDefectSet ω ↔ 0 < limitGameValueAt ω v := by rfl

@[simp, grind =]
theorem mem_limitNegDefectSet_iff {d : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ limitNegDefectSet ω ↔ limitGameValueAt ω v < -1 := by rfl

@[simp, grind =]
theorem mem_limitDefectSet_iff {d : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ limitDefectSet ω ↔ 0 < limitGameValueAt ω v ∨ limitGameValueAt ω v < -1 := by rfl

@[simp, grind =]
theorem mem_limitDefectRootComp_iff {d : ℕ} {ω : CookieSpace d} {v : TreeVertex d} :
    v ∈ limitDefectRootComp ω ↔ ∀ u : TreeVertex d, u <+: v → u ∈ limitDefectSet ω := by
  simp only [limitDefectRootComp_def, rootConnectedComp_def, Set.mem_ofPred_eq]

/-- Almost-everywhere monotonicity of the real-valued cookie measure. -/
theorem measureReal_mono_ae {d : ℕ} {s t : Set (CookieSpace d)}
    (h : ∀ᵐ ω ∂(cookieMeasure d), ω ∈ s → ω ∈ t) :
    (cookieMeasure d).real s ≤ (cookieMeasure d).real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- Almost-everywhere congruence of the real-valued cookie measure. -/
theorem measureReal_congr_ae {d : ℕ} {s t : Set (CookieSpace d)}
    (h : s =ᵐ[cookieMeasure d] t) : (cookieMeasure d).real s = (cookieMeasure d).real t := by
  rw [measureReal_def, measure_congr h, ← measureReal_def]

/-- The root belongs to $K_\infty(\omega)$ if and only if it belongs to $S_\infty(\omega)$. -/
theorem treeRoot_mem_limitDefectRootComp_iff {d : ℕ} {ω : CookieSpace d} :
    treeRoot d ∈ limitDefectRootComp ω ↔ treeRoot d ∈ limitDefectSet ω := by
  rw [limitDefectRootComp_def, rootConnectedComp_def]
  exact ⟨fun h ↦ h _ List.prefix_rfl, fun h u hu ↦
    (by rw [treeRoot_def] at hu ⊢; exact List.prefix_nil.mp hu : u = treeRoot d) ▸ h⟩

/-- Full-measure regularity event on `CookieSpace d`: all edge cookies are $\pm 1$, every vertex
value stabilizes in finite horizon, and the defect root component is contained in a finite ball. -/
def GoodLimit {d : ℕ} (ω : CookieSpace d) : Prop :=
  (∀ v : TreeVertex d, IsCookieVal (edgeCookie ω v)) ∧
  (∀ v : TreeVertex d, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → gameValueAt n ω v = gameValueAt N ω v) ∧
  (∃ N : ℕ, 1 ≤ N ∧ defectRootComp ω ⊆ (treeBall d (2 * N - 2) : Set (TreeVertex d)))

/-- `GoodLimit` holds almost surely for every $d \ge 15$. -/
theorem ae_goodLimit {d : ℕ} (hd : 15 ≤ d) : ∀ᵐ ω ∂(cookieMeasure d), GoodLimit ω := by
  filter_upwards [ae_forall_isCookieVal_edgeCookie d,
    ae_all_iff.mpr fun v ↦ ae_eventually_eq_gameValueAt_of_fifteen_le hd v,
    ae_exists_defectRootComp_subset_ball hd] with ω h1 h2 h3 using ⟨h1, h2, h3⟩

private lemma goodLimit_exists_eq_gameValueAt {d : ℕ} {ω : CookieSpace d} (hω : GoodLimit ω)
    (v : TreeVertex d) : ∃ N : ℕ, v.length ≤ 2 * N ∧ limitGameValueAt ω v = gameValueAt N ω v :=
  let ⟨N₀, hN₀⟩ := hω.2.1 v
  ⟨max N₀ v.length, by omega, limitGameValueAt_eq_of_eventually_eq
    (eventually_atTop.mpr ⟨max N₀ v.length, fun n hn ↦ by
      rw [hN₀ n (by omega), hN₀ (max N₀ v.length) (by omega)]⟩)⟩

/-- On `GoodLimit`, $V_\infty(v)$ is even if and only if $v$ has even height. -/
theorem goodLimit_even_iff {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω)
    (v : TreeVertex d) : Even (limitGameValueAt ω v) ↔ IsEvenVertex v := by
  obtain ⟨N, hNlen, hNeq⟩ := goodLimit_exists_eq_gameValueAt hω v
  rw [hNeq, even_gameValueAt_iff hd N hω.1 hNlen, isEvenVertex_iff, vertexHeight_def]

private lemma goodLimit_minmax {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω)
    (v : TreeVertex d) :
    limitGameValueAt ω v =
      if IsEvenVertex v then
        (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          (fun i ↦ childCookie ω v i + limitGameValueAt ω (treeChild v i))
      else
        (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          (fun i ↦ childCookie ω v i + limitGameValueAt ω (treeChild v i)) := by
  obtain ⟨Nv, hNv⟩ := hω.2.1 v
  choose fn hfn using fun i : Fin d ↦ hω.2.1 (treeChild v i)
  let M : ℕ := max Nv (max ((Finset.univ : Finset (Fin d)).sup fn) v.length) + 1
  rw [limitGameValueAt_eq_of_eventually_eq (c := gameValueAt M ω v) (eventually_atTop.mpr
    ⟨M, fun n hn ↦ by rw [hNv n (by omega), hNv M (by omega)]⟩)]
  simp_rw [fun i ↦ limitGameValueAt_eq_of_eventually_eq (c := gameValueAt M ω (treeChild v i))
      (eventually_atTop.mpr ⟨M, fun n hn ↦ by
        have hfi : fn i ≤ M := (Finset.le_sup (Finset.mem_univ i)).trans (by dsimp [M]; omega)
        rw [hfn i n (hfi.trans hn), hfn i M hfi]⟩), gameValueAt_def]
  split_ifs with he
  · exact horizonGameValue_even_eq_sup hd (fun _ ↦ 0) ω (by omega) he
  · exact horizonGameValue_odd_eq_inf hd (fun _ ↦ 0) ω (by omega) (not_isEvenVertex_iff.mp he)

/-- On `GoodLimit`, $V_\infty(v)$ equals the maximum over children at even vertices $v$. -/
theorem goodLimit_minmax_even {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω)
    {v : TreeVertex d} (he : IsEvenVertex v) :
    limitGameValueAt ω v = (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun i ↦ childCookie ω v i + limitGameValueAt ω (treeChild v i)) := by
  rw [goodLimit_minmax hd hω v, ite_eq_left_iff.mpr fun h ↦ (h he).elim]

/-- On `GoodLimit`, $V_\infty(v)$ equals the minimum over children at odd vertices $v$. -/
theorem goodLimit_minmax_odd {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω)
    {v : TreeVertex d} (ho : IsOddVertex v) :
    limitGameValueAt ω v = (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun i ↦ childCookie ω v i + limitGameValueAt ω (treeChild v i)) := by
  rw [goodLimit_minmax hd hω v, ite_eq_right_iff.mpr fun h ↦ (not_isEvenVertex_iff.mpr ho h).elim]

/-- On `GoodLimit`, every child edge cookie takes value $1$ or $-1$. -/
theorem goodLimit_childCookie_bounds {d : ℕ} {ω : CookieSpace d} (hω : GoodLimit ω)
    (v : TreeVertex d) (i : Fin d) : childCookie ω v i = 1 ∨ childCookie ω v i = -1 :=
  edgeCookie_treeChild_eq_childCookie ω v i ▸ (isCookieVal_def _).mp (hω.1 (treeChild v i))

/-- Step bounds from an even vertex $v$ to its children on `GoodLimit`. -/
theorem goodLimit_even_steps {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω)
    {v : TreeVertex d} (he : IsEvenVertex v) :
    (∃ i : Fin d, limitGameValueAt ω v - 1 ≤ limitGameValueAt ω (treeChild v i)) ∧
    (∀ i : Fin d, limitGameValueAt ω (treeChild v i) ≤ limitGameValueAt ω v + 1) := by
  have hmm := goodLimit_minmax_even hd hω he
  refine ⟨by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun j : Fin d ↦ childCookie ω v j + limitGameValueAt ω (treeChild v j))
    exact ⟨i, by rcases goodLimit_childCookie_bounds hω v i with _ | _ <;> omega⟩, fun i ↦ by
    have hle : childCookie ω v i + limitGameValueAt ω (treeChild v i) ≤ limitGameValueAt ω v := by
      rw [hmm]; exact Finset.le_sup' (fun j ↦ childCookie ω v j +
        limitGameValueAt ω (treeChild v j)) (Finset.mem_univ i)
    rcases goodLimit_childCookie_bounds hω v i with _ | _ <;> omega⟩

/-- Step bounds from an odd vertex $v$ to its children on `GoodLimit`. -/
theorem goodLimit_odd_steps {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d} (hω : GoodLimit ω)
    {v : TreeVertex d} (ho : IsOddVertex v) :
    (∃ i : Fin d, limitGameValueAt ω (treeChild v i) ≤ limitGameValueAt ω v + 1) ∧
    (∀ i : Fin d, limitGameValueAt ω v - 1 ≤ limitGameValueAt ω (treeChild v i)) := by
  have hmm := goodLimit_minmax_odd hd hω ho
  refine ⟨by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun j : Fin d ↦ childCookie ω v j + limitGameValueAt ω (treeChild v j))
    exact ⟨i, by rcases goodLimit_childCookie_bounds hω v i with _ | _ <;> omega⟩, fun i ↦ by
    have hle : limitGameValueAt ω v ≤ childCookie ω v i + limitGameValueAt ω (treeChild v i) := by
      rw [hmm]; exact Finset.inf'_le _ (Finset.mem_univ i)
    rcases goodLimit_childCookie_bounds hω v i with _ | _ <;> omega⟩

/-- On `GoodLimit`, an even non-defect vertex has limiting game value $0$. -/
theorem goodLimit_val_eq_zero_of_not_defect {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {v : TreeVertex d} (he : IsEvenVertex v) (hnot : v ∉ limitDefectSet ω) :
    limitGameValueAt ω v = 0 := by
  rw [mem_limitDefectSet_iff, not_or, not_lt, not_lt] at hnot
  obtain ⟨r, hr⟩ := (goodLimit_even_iff hd hω v).mpr he; omega

/-- On `GoodLimit`, an odd non-defect vertex has limiting game value $-1$. -/
theorem goodLimit_val_eq_neg_one_of_not_defect {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {v : TreeVertex d} (ho : IsOddVertex v) (hnot : v ∉ limitDefectSet ω) :
    limitGameValueAt ω v = -1 := by
  rw [mem_limitDefectSet_iff, not_or, not_lt, not_lt] at hnot
  obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp
    (mt (goodLimit_even_iff hd hω v).mp (not_isEvenVertex_iff.mpr ho)); omega

private lemma goodLimit_subset_defectRootComp {d : ℕ} {ω : CookieSpace d} (hω : GoodLimit ω) :
    limitDefectRootComp ω ⊆ defectRootComp ω := by
  rw [limitDefectRootComp_def, defectRootComp_def, rootConnectedComp_def, rootConnectedComp_def]
  intro _ hv u huv
  let ⟨N, hNlen, hNeq⟩ := goodLimit_exists_eq_gameValueAt hω u
  exact mem_totalDefectSet_iff.mpr ⟨N, (mem_limitDefectSet_iff.mp (hv u huv)).elim
    (fun h ↦ Or.inl (mem_posDefectSet_iff.mpr ⟨hNlen, hNeq ▸ h⟩))
    (fun h ↦ Or.inr (mem_negDefectSet_iff.mpr ⟨hNlen, hNeq ▸ h⟩))⟩

/-- On `GoodLimit`, the limiting root defect component $K_\infty(\omega)$ is finite. -/
theorem goodLimit_finite_limitDefectRootComp {d : ℕ} {ω : CookieSpace d} (hω : GoodLimit ω) :
    (limitDefectRootComp ω).Finite :=
  let ⟨N, _, hsub⟩ := hω.2.2
  ((treeBall d (2 * N - 2)).finite_toSet.subset hsub).subset (goodLimit_subset_defectRootComp hω)

/-- Uniform cluster-size tail bound on $K_\infty$ for $d \ge 15$: letting
$r = (3ed) 2^{-(d-1)/2} < 1$, $\Pr(|K_\infty| > k) \le \frac{r^{k+1}}{1 - r}$. -/
theorem prob_limitDefectRootComp_ncard_gt_le {d : ℕ} (hd : 15 ≤ d) (k : ℕ) :
    (cookieMeasure d).real {ω | k < (limitDefectRootComp ω).ncard} ≤
      (((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ (k + 1)) /
        (1 - (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) := by
  have hle_union : (cookieMeasure d).real {ω | k < (limitDefectRootComp ω).ncard} ≤
      (cookieMeasure d).real (⋃ M : ℕ, {ω | k < (finiteDefectRootComp M ω).card}) :=
    measureReal_mono_ae <| by
      filter_upwards [ae_goodLimit hd] with ω hω hk
      have hfin : (defectRootComp ω).Finite :=
        let ⟨N, _, hsub⟩ := hω.2.2; (treeBall d (2 * N - 2)).finite_toSet.subset hsub
      choose fn hfn using fun v : hfin.toFinset ↦
        mem_defectRootComp_iff_exists_finiteDefectRootComp.mp (hfin.mem_toFinset.mp v.2)
      let M := hfin.toFinset.attach.sup fn
      have hM : limitDefectRootComp ω ⊆ (finiteDefectRootComp M ω : Set (TreeVertex d)) :=
        fun v hv ↦ Finset.mem_coe.mpr (finiteDefectRootComp_mono (Finset.le_sup (f := fn)
          (Finset.mem_attach _ ⟨v, hfin.mem_toFinset.mpr
            (goodLimit_subset_defectRootComp hω hv)⟩)) ω (hfn _))
      exact Set.mem_iUnion.mpr ⟨M, lt_of_lt_of_le hk (by
        simpa only [Set.ncard_coe_finset] using
          Set.ncard_le_ncard hM (finiteDefectRootComp M ω).finite_toSet)⟩
  exact hle_union.trans (le_of_tendsto
    ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := cookieMeasure d) fun _ _ hM _ hω ↦
        lt_of_lt_of_le hω (Finset.card_le_card (finiteDefectRootComp_mono hM _))))
    (Eventually.of_forall fun M ↦ prob_finiteDefectRootComp_card_gt_le hd M k))

/-! ### 2. Boundary Rules for $V_\infty$ and Upper Bounds for $|K_\infty| \ge 3$ -/

private lemma prefix_treeChild_iff' {d : ℕ} {u v : TreeVertex d} {i : Fin d} :
    u <+: treeChild v i ↔ u <+: v ∨ u = treeChild v i := by
  rw [treeChild_def]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_,
    fun h ↦ h.elim (·.trans (List.prefix_append v [i])) (· ▸ List.prefix_rfl)⟩
  cases t with
  | nil => exact Or.inr (by simpa using ht)
  | cons _ _ =>
    have hlen : u.length ≤ v.length := by have := congrArg List.length ht; simp at this; omega
    have htake := congrArg (List.take u.length) ht
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    exact Or.inl (htake ▸ List.take_prefix u.length v)

/-- If $v \in K_\infty(\omega)$ and its child `treeChild v i` lies in $S_\infty(\omega)$, then
`treeChild v i` also lies in $K_\infty(\omega)$. -/
theorem treeChild_mem_limitDefectRootComp {d : ℕ} {ω : CookieSpace d} {v : TreeVertex d}
    {i : Fin d} (hv : v ∈ limitDefectRootComp ω) (hc : treeChild v i ∈ limitDefectSet ω) :
    treeChild v i ∈ limitDefectRootComp ω :=
  mem_limitDefectRootComp_iff.mpr fun u hu ↦
    (prefix_treeChild_iff'.mp hu).elim (mem_limitDefectRootComp_iff.mp hv u) (· ▸ hc)

/-- On `GoodLimit`, an even vertex in $S_\infty^+$ has at least one child in $S_\infty^+$. -/
theorem goodLimit_boundary_pos_even {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {v : TreeVertex d} (hv : v ∈ limitPosDefectSet ω) (he : IsEvenVertex v) :
    ∃ i : Fin d, treeChild v i ∈ limitPosDefectSet ω := by
  obtain ⟨r, hr⟩ := (goodLimit_even_iff hd hω v).mpr he
  obtain ⟨i, hi⟩ := (goodLimit_even_steps hd hω he).1
  have : 0 < limitGameValueAt ω v := hv
  exact ⟨i, by rw [mem_limitPosDefectSet_iff]; omega⟩

/-- On `GoodLimit`, an odd vertex in $S_\infty^-$ has at least one child in $S_\infty^-$. -/
theorem goodLimit_boundary_neg_odd {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {v : TreeVertex d} (hv : v ∈ limitNegDefectSet ω) (ho : IsOddVertex v) :
    ∃ i : Fin d, treeChild v i ∈ limitNegDefectSet ω := by
  obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp
    (mt (goodLimit_even_iff hd hω v).mp (not_isEvenVertex_iff.mpr ho))
  obtain ⟨i, hi⟩ := (goodLimit_odd_steps hd hω ho).1
  have : limitGameValueAt ω v < -1 := hv
  exact ⟨i, by rw [mem_limitNegDefectSet_iff]; omega⟩

/-- On `GoodLimit`, any child outside $S_\infty^+$ of an odd vertex in $S_\infty^+$ has value $0$
and incoming edge cookie $1$. -/
theorem goodLimit_boundary_pos_odd {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {v : TreeVertex d} (hv : v ∈ limitPosDefectSet ω) (ho : IsOddVertex v)
    (i : Fin d) (hu : treeChild v i ∉ limitPosDefectSet ω) :
    limitGameValueAt ω (treeChild v i) = 0 ∧ childCookie ω v i = 1 := by
  have : 0 < limitGameValueAt ω v := hv
  have hle : limitGameValueAt ω v ≤ childCookie ω v i + limitGameValueAt ω (treeChild v i) := by
    rw [goodLimit_minmax_odd hd hω ho]; exact Finset.inf'_le _ (Finset.mem_univ i)
  rw [mem_limitPosDefectSet_iff, not_lt] at hu
  rcases goodLimit_childCookie_bounds hω v i with _ | _ <;> omega

/-- On `GoodLimit`, any child outside $S_\infty^-$ of an even vertex in $S_\infty^-$ has value $-1$
and incoming edge cookie $-1$. -/
theorem goodLimit_boundary_neg_even {d : ℕ} (hd : 1 ≤ d) {ω : CookieSpace d}
    (hω : GoodLimit ω) {v : TreeVertex d} (hv : v ∈ limitNegDefectSet ω) (he : IsEvenVertex v)
    (i : Fin d) (hu : treeChild v i ∉ limitNegDefectSet ω) :
    limitGameValueAt ω (treeChild v i) = -1 ∧ childCookie ω v i = -1 := by
  obtain ⟨r, hr⟩ := (goodLimit_even_iff hd hω v).mpr he
  have : limitGameValueAt ω v < -1 := hv
  have hle : childCookie ω v i + limitGameValueAt ω (treeChild v i) ≤ limitGameValueAt ω v := by
    rw [goodLimit_minmax_even hd hω he]
    exact Finset.le_sup' (fun j ↦ childCookie ω v j + limitGameValueAt ω (treeChild v j))
      (Finset.mem_univ i)
  rw [mem_limitNegDefectSet_iff, not_lt] at hu
  rcases goodLimit_childCookie_bounds hω v i with _ | _ <;> omega

private lemma connected_induce_of_prefix_closed' {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A) (hpref : ∀ v ∈ A, ∀ u : TreeVertex d, u <+: v → u ∈ A) :
    ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected := by
  let G := (dAryTreeGraph d).induce (A : Set (TreeVertex d))
  have hreach : ∀ (k : ℕ) (v : TreeVertex d) (hv : v ∈ A),
      v.length = k → G.Reachable ⟨treeRoot d, hroot⟩ ⟨v, hv⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro v hv hlen
      cases (by rw [treeRoot_def]; exact List.eq_nil_of_length_eq_zero hlen : v = treeRoot d)
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro v hv hlen
      have hne : v ≠ treeRoot d := fun h ↦ by rw [h, treeRoot_def] at hlen; simp at hlen
      obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne
      have hp_mem : treeParent v ∈ A :=
        hpref v hv (treeParent v) ⟨[i], by simpa [treeChild_def] using hi.symm⟩
      exact (ih _ hp_mem (by
        have := vertexHeight_treeParent hne
        rw [vertexHeight_def, vertexHeight_def] at this; omega)).trans
        (show G.Adj ⟨treeParent v, hp_mem⟩ ⟨v, hv⟩ from dAryTreeGraph_adj_treeParent hne).reachable
  have : Nonempty (A : Set (TreeVertex d)) := ⟨⟨treeRoot d, hroot⟩⟩
  exact ⟨fun u v ↦ (hreach u.1.length u.1 u.2 rfl).symm.trans (hreach v.1.length v.1 v.2 rfl)⟩

private lemma card_rootedConnectedFinsets_one_le (d : ℕ) :
    (rootedConnectedFinsets d 1).card ≤ 1 := by
  classical
  refine (Finset.card_le_card (s := rootedConnectedFinsets d 1) (t := {{treeRoot d}}) fun A hA ↦
    ?_).trans (by simp)
  obtain ⟨hroot, hcard, _⟩ := mem_rootedConnectedFinsets_iff.mp hA
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  exact Finset.mem_singleton.mpr (by rw [Finset.mem_singleton.mp hroot])

private lemma card_rootedConnectedFinsets_succ_le (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (rootedConnectedFinsets d (k + 1)).card ≤ k * d * (rootedConnectedFinsets d k).card := by
  classical
  let T : Finset (Finset (TreeVertex d)) := (rootedConnectedFinsets d k).biUnion fun A' ↦
    A'.biUnion fun v ↦ (treeChildren v).image fun w ↦ insert w A'
  have hsub : rootedConnectedFinsets d (k + 1) ⊆ T := fun A hA ↦ by
    obtain ⟨hroot, hcard, hconn⟩ := mem_rootedConnectedFinsets_iff.mp hA
    obtain ⟨w, hwA, hwmax⟩ := Finset.exists_max_image A vertexHeight ⟨treeRoot d, hroot⟩
    have hw_ne : w ≠ treeRoot d := fun hwr ↦ by
      have := Finset.card_le_card (show A ⊆ {treeRoot d} from fun v hv ↦ Finset.mem_singleton.mpr
        (eq_treeRoot_iff_vertexHeight_eq_zero.mpr (Nat.eq_zero_of_le_zero
          (by simpa [hwr, vertexHeight_treeRoot] using hwmax v hv))))
      simp at this; omega
    have hroot' : treeRoot d ∈ A.erase w := Finset.mem_erase.mpr ⟨Ne.symm hw_ne, hroot⟩
    have hpref' : ∀ v ∈ A.erase w, ∀ u : TreeVertex d, u <+: v → u ∈ A.erase w := fun v hv u huv ↦
      Finset.mem_erase.mpr ⟨fun huw ↦ by
        subst huw; have hvA := Finset.mem_of_mem_erase hv
        have hle2 : v.length ≤ u.length := by simpa [vertexHeight_def] using hwmax v hvA
        exact (Finset.mem_erase.mp hv).1 (huv.eq_of_length (le_antisymm huv.length_le hle2)).symm,
        prefix_mem_of_connected_of_treeRoot_mem hroot hconn (Finset.mem_of_mem_erase hv) huv⟩
    obtain ⟨i, hi⟩ := exists_treeChild_treeParent hw_ne
    exact Finset.mem_biUnion.mpr ⟨A.erase w, mem_rootedConnectedFinsets_iff.mpr
        ⟨hroot', by rw [Finset.card_erase_of_mem hwA, hcard, Nat.add_sub_cancel],
          connected_induce_of_prefix_closed' hroot' hpref'⟩,
      Finset.mem_biUnion.mpr ⟨treeParent w, Finset.mem_erase.mpr ⟨fun h ↦ by
          have hlen := vertexHeight_treeParent hw_ne; rw [h] at hlen
          have := Nat.pos_of_ne_zero (mt eq_treeRoot_iff_vertexHeight_eq_zero.mpr hw_ne); omega,
        treeParent_mem_of_connected_of_treeRoot_mem hroot hconn hwA⟩,
      Finset.mem_image.mpr ⟨w, mem_treeChildren_iff.mpr ⟨i, hi⟩, Finset.insert_erase hwA⟩⟩⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum (g := fun _ ↦ k * d) fun A' hA' ↦ Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq
        (by simp [card_treeChildren, (mem_rootedConnectedFinsets_iff.mp hA').2.1])).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- At most $2 d^2$ rooted connected subtrees of size $3$ exist in the $d$-ary tree. -/
theorem card_rootedConnectedFinsets_three (d : ℕ) :
    (rootedConnectedFinsets d 3).card ≤ 2 * d ^ 2 := by
  have := card_rootedConnectedFinsets_one_le d
  have := card_rootedConnectedFinsets_succ_le d (k := 1) (by omega)
  have := card_rootedConnectedFinsets_succ_le d (k := 2) (by omega); nlinarith

/-- At most $6 d^3$ rooted connected subtrees of size $4$ exist in the $d$-ary tree. -/
theorem card_rootedConnectedFinsets_four (d : ℕ) :
    (rootedConnectedFinsets d 4).card ≤ 6 * d ^ 3 := by
  have := card_rootedConnectedFinsets_three d
  have := card_rootedConnectedFinsets_succ_le d (k := 3) (by omega); nlinarith

private lemma prob_limitDefectRootComp_eq_le_of_three_le {d : ℕ} (hd : 15 ≤ d)
    {A : Finset (TreeVertex d)} (hA3 : 3 ≤ A.card) :
    (cookieMeasure d).real {ω | limitDefectRootComp ω = (A : Set (TreeVertex d))} ≤
      (2 : ℝ) ^ A.card * (1 / 2 : ℝ) ^ (2 * d - 2) := by
  classical
  have hd1 : 1 ≤ d := by omega
  let Eevt : Finset (TreeVertex d) → Set (CookieSpace d) := fun Apos ↦
    {ω | limitDefectRootComp ω = (A : Set (TreeVertex d)) ∧
      (A : Set (TreeVertex d)) ∩ limitPosDefectSet ω = (Apos : Set (TreeVertex d))}
  have hterm : ∀ Apos ∈ A.powerset,
      (cookieMeasure d).real (Eevt Apos) ≤ (1 / 2 : ℝ) ^ (2 * d - 2) := fun Apos hApos_mem ↦ by
    have hApos_sub : Apos ⊆ A := Finset.mem_powerset.mp hApos_mem
    let Aneg : Finset (TreeVertex d) := A \ Apos
    have hneg_eq : ∀ {ω}, ω ∈ Eevt Apos →
        (A : Set (TreeVertex d)) ∩ limitNegDefectSet ω = (Aneg : Set (TreeVertex d)) := fun hω ↦ by
      ext v
      simp only [Set.mem_inter_iff, Finset.mem_coe, mem_limitNegDefectSet_iff, Aneg,
        Finset.mem_sdiff]
      exact ⟨fun ⟨hvA, hneg⟩ ↦ ⟨hvA, fun hvpos ↦ by
          have : 0 < limitGameValueAt _ v := (hω.2.symm ▸ Finset.mem_coe.mpr hvpos).2; omega⟩,
        fun ⟨hvA, hvnot⟩ ↦ ⟨hvA, by
          have hvK : v ∈ limitDefectRootComp _ := hω.1.symm ▸ Finset.mem_coe.mpr hvA
          rw [limitDefectRootComp_def, rootConnectedComp_def] at hvK
          exact (mem_limitDefectSet_iff.mp (hvK v List.prefix_rfl)).elim (fun hpos ↦
            (hvnot (Finset.mem_coe.mp (hω.2 ▸ ⟨Finset.mem_coe.mpr hvA, hpos⟩))).elim) id⟩⟩
    have hch : ∀ {ω}, ω ∈ Eevt Apos → ∀ {v : TreeVertex d}, v ∈ A →
        ∀ {i : Fin d}, treeChild v i ∈ limitDefectSet ω → treeChild v i ∈ A :=
      fun {_} hω {_} hv {_} hc ↦ Finset.mem_coe.mp (hω.1 ▸
        treeChild_mem_limitDefectRootComp (hω.1.symm ▸ Finset.mem_coe.mpr hv) hc)
    by_cases hne : (Eevt Apos ∩ {ω | GoodLimit ω}).Nonempty
    · obtain ⟨ω₀, hω₀_evt, hω₀_good⟩ := hne
      have hpos_ev : ∀ v ∈ Apos, IsEvenVertex v → (treeChildren v ∩ Apos).Nonempty := by
        intro v hv he
        obtain ⟨i, hi⟩ := goodLimit_boundary_pos_even hd1 hω₀_good
          (hω₀_evt.2.symm ▸ Finset.mem_coe.mpr hv).2 he
        exact ⟨treeChild v i, Finset.mem_inter.mpr ⟨mem_treeChildren_iff.mpr ⟨i, rfl⟩,
          Finset.mem_coe.mp (hω₀_evt.2 ▸ ⟨Finset.mem_coe.mpr
            (hch hω₀_evt (hApos_sub hv) (Or.inl hi)), hi⟩)⟩⟩
      have hneg_odd : ∀ v ∈ Aneg, IsOddVertex v → (treeChildren v ∩ Aneg).Nonempty := by
        intro v hv ho
        obtain ⟨i, hi⟩ := goodLimit_boundary_neg_odd hd1 hω₀_good
          ((hneg_eq hω₀_evt).symm ▸ Finset.mem_coe.mpr hv).2 ho
        exact ⟨treeChild v i, Finset.mem_inter.mpr ⟨mem_treeChildren_iff.mpr ⟨i, rfl⟩,
          Finset.mem_coe.mp (hneg_eq hω₀_evt ▸ ⟨Finset.mem_coe.mpr
            (hch hω₀_evt (Finset.sdiff_subset hv) (Or.inr hi)), hi⟩)⟩⟩
      let E₁ : Finset (TreeVertex d) := (childBoundary Apos).filter IsEvenVertex
      let E₂ : Finset (TreeVertex d) := (childBoundary Aneg).filter IsOddVertex
      have hne_r : ∀ {S : Finset (TreeVertex d)} {u}, u ∈ childBoundary S → u ≠ treeRoot d :=
        fun hu ↦ let ⟨_, v, _, huc⟩ := mem_childBoundary_iff.mp hu
          let ⟨i, hi⟩ := mem_treeChildren_iff.mp huc; hi ▸ treeChild_ne_treeRoot v i
      have hprob_le : (cookieMeasure d).real (Eevt Apos) ≤ (1 / 2 : ℝ) ^ (E₁.card + E₂.card) := by
        rw [← cookie_event_prob_eq E₁ E₂ (fun _ hu ↦ hne_r (Finset.mem_filter.mp hu).1)
          (fun _ hu ↦ hne_r (Finset.mem_filter.mp hu).1)
          (Finset.disjoint_left.mpr fun _ hu1 hu2 ↦
            not_isOddVertex_iff.mpr (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2)]
        refine measureReal_mono_ae ?_
        filter_upwards [ae_goodLimit hd] with ω hω_good hω_evt
        refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · obtain ⟨hu_not, v, hv_pos, huc⟩ := mem_childBoundary_iff.mp (Finset.mem_filter.mp hu).1
          obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp huc; rw [edgeCookie_treeChild_eq_childCookie]
          exact (goodLimit_boundary_pos_odd hd1 hω_good
            (hω_evt.2.symm ▸ Finset.mem_coe.mpr hv_pos).2
            (isEvenVertex_treeChild_iff.mp (Finset.mem_filter.mp hu).2) i fun hpos ↦
              hu_not (Finset.mem_coe.mp (hω_evt.2 ▸ ⟨Finset.mem_coe.mpr
                (hch hω_evt (hApos_sub hv_pos) (Or.inl hpos)), hpos⟩))).2
        · obtain ⟨hu_not, v, hv_neg, huc⟩ := mem_childBoundary_iff.mp (Finset.mem_filter.mp hu).1
          obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp huc; rw [edgeCookie_treeChild_eq_childCookie]
          exact (goodLimit_boundary_neg_even hd1 hω_good
            ((hneg_eq hω_evt).symm ▸ Finset.mem_coe.mpr hv_neg).2
            (isOddVertex_treeChild_iff.mp (Finset.mem_filter.mp hu).2) i fun hneg ↦
              hu_not (Finset.mem_coe.mp (hneg_eq hω_evt ▸ ⟨Finset.mem_coe.mpr
                (hch hω_evt (Finset.sdiff_subset hv_neg) (Or.inr hneg)), hneg⟩))).2
      have hiso1 := card_childBoundary_even_ge hpos_ev
      have hiso2 := card_childBoundary_odd_ge hd1 hneg_odd
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ d by exact_mod_cast (show 2 ≤ d by omega)]
      have hpos_2 : Apos.card ≤ 2 * (Apos.filter IsOddVertex).card := by
        exact_mod_cast (show (Apos.card : ℝ) ≤ 2 * ((Apos.filter IsOddVertex).card : ℝ) by
          nlinarith [hiso1.2])
      have hneg_2 : Aneg.card ≤ 2 * (Aneg.filter IsEvenVertex).card := by
        exact_mod_cast (show (Aneg.card : ℝ) ≤ 2 * ((Aneg.filter IsEvenVertex).card : ℝ) by
          nlinarith [hiso2.2])
      have hsum_A : Apos.card + Aneg.card = A.card := by
        rw [Finset.card_sdiff_of_subset hApos_sub]; have := Finset.card_le_card hApos_sub; omega
      have hE_ge : 2 * d - 2 ≤ E₁.card + E₂.card := by
        have hoe_r : (2 : ℝ) ≤ ((Apos.filter IsOddVertex).card : ℝ) +
            ((Aneg.filter IsEvenVertex).card : ℝ) := by exact_mod_cast (show 2 ≤ _ by omega)
        exact_mod_cast (show ((2 * d - 2 : ℕ) : ℝ) ≤ ((E₁.card + E₂.card : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * d), Nat.cast_add]; push_cast
          nlinarith [hiso1.1, hiso2.1])
      exact hprob_le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hE_ge)
    · rw [measureReal_def, measure_mono_null (fun ω hω ↦ show ¬GoodLimit ω from
        fun hg ↦ hne ⟨ω, hω, hg⟩) (ae_iff.mp (ae_goodLimit hd)), ENNReal.toReal_zero]; positivity
  exact (measureReal_mono (s₂ := ⋃ Apos ∈ A.powerset, Eevt Apos) (fun ω hω ↦
      Set.mem_biUnion (Finset.mem_powerset.mpr
        (Finset.filter_subset (fun v ↦ 0 < limitGameValueAt ω v) A)) ⟨hω, by ext v; simp⟩)
      (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]; push_cast; rfl)

private lemma prob_limitDefectRootComp_ncard_eq_le_of_three_le {d k : ℕ} (hd : 15 ≤ d)
    (hk : 3 ≤ k) :
    (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = k} ≤
      ((rootedConnectedFinsets d k).card : ℝ) * (2 : ℝ) ^ k *
        (4 * (2 : ℝ) ^ (-(2 * d : ℤ))) := by
  have hpow : (1 / 2 : ℝ) ^ (2 * d - 2) = 4 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by
    rw [one_div, inv_pow, zpow_neg, show (2 * (d : ℤ)) = ((2 * d : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, show (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (2 * d - 2) * 4 by
        conv_lhs => rw [show 2 * d = (2 * d - 2) + 2 by omega, pow_add]; norm_num, mul_inv]; ring
  rw [← hpow]
  refine (measureReal_mono_ae (t := ⋃ A ∈ rootedConnectedFinsets d k,
      {ω | limitDefectRootComp ω = (A : Set (TreeVertex d))}) ?_).trans <|
    (measureReal_biUnion_finset_le _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * d - 2)) fun A hA ↦ by
      have hc := (mem_rootedConnectedFinsets_iff.mp hA).2.1
      rw [← hc]; exact prob_limitDefectRootComp_eq_le_of_three_le hd (hc ▸ hk)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])
  filter_upwards [ae_goodLimit hd] with ω hω hk_eq
  have hfin := goodLimit_finite_limitDefectRootComp hω
  let A : Finset (TreeVertex d) := hfin.toFinset
  have hA_coe : (A : Set (TreeVertex d)) = limitDefectRootComp ω := hfin.coe_toFinset
  have hA_card : A.card = k := by
    have : (limitDefectRootComp ω).ncard = A.card := by rw [← hA_coe, Set.ncard_coe_finset]
    omega
  have hA_pref : ∀ v ∈ A, ∀ u : TreeVertex d, u <+: v → u ∈ A := fun v hv u huv ↦ by
    rw [← Finset.mem_coe, hA_coe, mem_limitDefectRootComp_iff] at hv ⊢
    exact fun w hwu ↦ hv w (hwu.trans huv)
  have hroot : treeRoot d ∈ A :=
    let ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    hA_pref v hv (treeRoot d) (by simp [treeRoot_def])
  exact Set.mem_biUnion (mem_rootedConnectedFinsets_iff.mpr
    ⟨hroot, hA_card, connected_induce_of_prefix_closed' hroot hA_pref⟩) hA_coe.symm

/-- Upper bound for $|K_\infty| = 3$: $\Pr(|K_\infty| = 3) \le 64 d^2 2^{-2d}$ for $d \ge 15$. -/
theorem prob_limitDefectRootComp_ncard_eq_three_le {d : ℕ} (hd : 15 ≤ d) :
    (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 3} ≤
      64 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by
  have h2 : ((rootedConnectedFinsets d 3).card : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    exact_mod_cast card_rootedConnectedFinsets_three d
  exact (prob_limitDefectRootComp_ncard_eq_le_of_three_le hd (k := 3) (by omega)).trans <|
    (by gcongr : _ ≤ (2 * (d : ℝ) ^ 2) * (2 : ℝ) ^ 3 *
      (4 * (2 : ℝ) ^ (-(2 * d : ℤ)))).trans_eq (by ring)

/-- Upper bound for $|K_\infty| = 4$: $\Pr(|K_\infty| = 4) \le 384 d^3 2^{-2d}$ for $d \ge 15$. -/
theorem prob_limitDefectRootComp_ncard_eq_four_le {d : ℕ} (hd : 15 ≤ d) :
    (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 4} ≤
      384 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by
  have h2 : ((rootedConnectedFinsets d 4).card : ℝ) ≤ 6 * (d : ℝ) ^ 3 := by
    exact_mod_cast card_rootedConnectedFinsets_four d
  exact (prob_limitDefectRootComp_ncard_eq_le_of_three_le hd (k := 4) (by omega)).trans <|
    (by gcongr : _ ≤ (6 * (d : ℝ) ^ 3) * (2 : ℝ) ^ 4 *
      (4 * (2 : ℝ) ^ (-(2 * d : ℤ)))).trans_eq (by ring)

/-- Quantitative bounds on the cluster-expansion ratio $r = (3ed) 2^{-(d-1)/2}$ and on $d^2 \le 2^d$
for all $d \ge 120$. -/
theorem ratio_and_pow_bounds {d : ℕ} (hd : 120 ≤ d) :
    ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) ≤
        (2 : ℝ) ^ (-(2 : ℝ) * (d : ℝ) / 5)) ∧
    ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) < 1 / 2) ∧
    ((d : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ d) := by
  have hpow10 : ∀ m : ℕ, 120 ≤ m → (3 * Real.exp 1 * (m : ℝ)) ^ (10 : ℕ) * 32 ≤ (2 : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have he28 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      push_cast; exact (by gcongr : _ ≤ (3 * 2.8 * 120 : ℝ) ^ (10 : ℕ) * 32).trans (by norm_num)
    | succ m hm ih =>
      have hm_r : (120 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : 3 * Real.exp 1 * ((m + 1 : ℕ) : ℝ) ≤
          (121 / 120 : ℝ) * (3 * Real.exp 1 * (m : ℝ)) := by push_cast; nlinarith [Real.exp_pos 1]
      calc _ ≤ ((121 / 120 : ℝ) * (3 * Real.exp 1 * (m : ℝ))) ^ (10 : ℕ) * 32 := by gcongr
        _ = (121 / 120 : ℝ) ^ (10 : ℕ) * ((3 * Real.exp 1 * (m : ℝ)) ^ (10 : ℕ) * 32) := by ring
        _ ≤ 2 * (2 : ℝ) ^ m := mul_le_mul (by norm_num) ih (by positivity) (by norm_num)
        _ = (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
  have hratio : (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) ≤
      (2 : ℝ) ^ (-(2 : ℝ) * (d : ℝ) / 5) := by
    have h10 : ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ (10 : ℕ) ≤
        ((2 : ℝ) ^ (-(2 : ℝ) * (d : ℝ) / 5)) ^ (10 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (-((d : ℝ) - 1) / 2) * (10 : ℕ) = 5 + (-(d : ℝ) + -(4 * (d : ℝ))) by push_cast; ring,
        show (-(2 : ℝ) * (d : ℝ) / 5) * (10 : ℕ) = -(4 * (d : ℝ)) by push_cast; ring,
        Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast 2 d]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hmul := mul_le_mul_of_nonneg_right (hpow10 d hd) (inv_nonneg.mpr hpos2.le)
      rw [mul_inv_cancel₀ hpos2.ne'] at hmul
      exact (by ring : _ = ((3 * Real.exp 1 * (d : ℝ)) ^ (10 : ℕ) * 32 * ((2 : ℝ) ^ d)⁻¹) *
        (2 : ℝ) ^ (-(4 * (d : ℝ)))).trans_le <|
        (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (one_mul _)
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge h10 (pow_lt_pow_left₀ hlt (by positivity) (by norm_num))
  have hd120 : (120 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨hratio, hratio.trans_lt <| (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show -(2 : ℝ) * (d : ℝ) / 5 ≤ -2 by linarith)).trans_lt (by norm_num), ?_⟩
  have hle10 : (d : ℝ) ^ (10 : ℕ) ≤ (3 * Real.exp 1 * (d : ℝ)) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [Real.one_le_exp zero_le_one]) 10
  exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans <|
    (by nlinarith [show 0 ≤ (d : ℝ) ^ (10 : ℕ) by positivity] :
      (d : ℝ) ^ (10 : ℕ) ≤ (3 * Real.exp 1 * (d : ℝ)) ^ (10 : ℕ) * 32).trans (hpow10 d hd)

/-- Explicit upper bound $\Pr(|K_\infty| \ge 3) \le 450 d^3 2^{-2d}$ for all $d \ge 120$. -/
theorem prob_limitDefectRootComp_ncard_ge_three_le {d : ℕ} (hd : 120 ≤ d) :
    (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard} ≤
      450 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by
  have hd15 : 15 ≤ d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hle_sum : (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard} ≤
      (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 3} +
      (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 4} +
      (cookieMeasure d).real {ω | 4 < (limitDefectRootComp ω).ncard} :=
    (measureReal_mono (s₁ := {ω | 3 ≤ (limitDefectRootComp ω).ncard})
      (s₂ := ({ω | (limitDefectRootComp ω).ncard = 3} ∪
        {ω | (limitDefectRootComp ω).ncard = 4}) ∪ {ω | 4 < (limitDefectRootComp ω).ncard})
      (fun ω (hω : 3 ≤ (limitDefectRootComp ω).ncard) ↦ by
        rcases eq_or_ne (limitDefectRootComp ω).ncard 3 with h3 | h3
        · exact Or.inl (Or.inl h3)
        · rcases eq_or_ne (limitDefectRootComp ω).ncard 4 with h4 | h4
          · exact Or.inl (Or.inr h4)
          · exact Or.inr (show 4 < (limitDefectRootComp ω).ncard by omega))
      (measure_ne_top _ _)).trans <|
      (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
  have h3' : (cookieMeasure d).real {ω | (limitDefectRootComp ω).ncard = 3} ≤
      64 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) :=
    (prob_limitDefectRootComp_ncard_eq_three_le hd15).trans <| by
      have : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
      gcongr
  have h4 := prob_limitDefectRootComp_ncard_eq_four_le hd15
  have h5 : (cookieMeasure d).real {ω | 4 < (limitDefectRootComp ω).ncard} ≤
      2 * (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ)) := by
    let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
    have hr_half : r < 1 / 2 := (ratio_and_pow_bounds hd).2.1
    have hr5 : r ^ 5 ≤ (2 : ℝ) ^ (-(2 * d : ℤ)) :=
      (pow_le_pow_left₀ (by positivity) (ratio_and_pow_bounds hd).1 5).trans_eq <| by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_intCast]; congr 1; push_cast; ring
    have h1 := prob_limitDefectRootComp_ncard_gt_le hd15 4
    have h2 : r ^ 5 / (1 - r) ≤ 2 * r ^ 5 :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith [show 0 ≤ r ^ 5 by dsimp [r]; positivity])
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * d : ℤ)) by positivity]
  linarith

/-- Asymptotic upper bound $\Pr(|K_\infty| \ge 3) = O(d^3 2^{-2d})$ as $d \to \infty$. -/
theorem prob_limitDefectRootComp_ncard_ge_three_isBigO :
    (fun d : ℕ ↦ (cookieMeasure d).real {ω | 3 ≤ (limitDefectRootComp ω).ncard}) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ 3 * (2 : ℝ) ^ (-(2 * d : ℤ))) := by
  refine IsBigO.of_bound 450 (eventually_atTop.mpr ⟨120, fun d hd ↦ ?_⟩)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  simpa [mul_assoc] using prob_limitDefectRootComp_ncard_ge_three_le hd

end Papers.arxiv_2605_11539
