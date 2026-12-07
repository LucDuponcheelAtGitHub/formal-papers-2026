module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2609_26162.RandomMarkedGraph

import Papers.arxiv_2609_26162.MstLightSubgraph
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Relations

/-!
# Greedy Minimum-Weight Path Exploration and Conditional Domination (`arXiv:2609.26162`, Sec. 9)

Provides the deterministic greedy minimum-weight path construction (`greedyState`, `stepWeight`,
`pathWtSum`), binomial unexplored-degree tail estimates (`prob_goodPrefix_compl_le`), conditional
order-statistic stochastic domination (`prob_pathWtSum_gt_le_sum_minLaw`), and truncated
one-sided Hoeffding concentration (`prob_sum_minLaw_gt_le`) used in `MstStrong.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Greedy Minimum-Weight Path Exploration and Locality -/

section GreedyPath

private def argminFin {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (f : Fin n → ℝ) : Fin n :=
  (S.filter fun u ↦ f u ≤ S.inf' hS f).min' <|
    let ⟨u, huS, huf⟩ := S.exists_mem_eq_inf' hS f; ⟨u, Finset.mem_filter.mpr ⟨huS, huf.ge⟩⟩

private lemma argminFin_mem {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (f : Fin n → ℝ) :
    argminFin S hS f ∈ S := (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma apply_argminFin {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (f : Fin n → ℝ) :
    f (argminFin S hS f) = S.inf' hS f := by
  let M := S.filter fun u ↦ f u ≤ S.inf' hS f
  have hM : M.Nonempty := let ⟨u, hu, hf⟩ := S.exists_mem_eq_inf' hS f
    ⟨u, Finset.mem_filter.mpr ⟨hu, hf.ge⟩⟩
  have hm := Finset.mem_filter.mp (Finset.min'_mem M hM)
  exact le_antisymm hm.2 (Finset.inf'_le f hm.1)

private lemma argminFin_eq_iff {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (f : Fin n → ℝ)
    (u₀ : Fin n) : argminFin S hS f = u₀ ↔
      u₀ ∈ S ∧ (∀ u ∈ S, f u₀ ≤ f u) ∧ ∀ u ∈ S, u < u₀ → f u₀ < f u := by
  let M := S.filter fun u ↦ f u ≤ S.inf' hS f
  have hM : M.Nonempty := let ⟨u, hu, hf⟩ := S.exists_mem_eq_inf' hS f
    ⟨u, Finset.mem_filter.mpr ⟨hu, hf.ge⟩⟩
  change M.min' hM = u₀ ↔ _
  refine ⟨fun heq ↦ ?_, fun ⟨hu₀S, hle, hlt⟩ ↦ ?_⟩
  · subst heq; have hm := Finset.mem_filter.mp (Finset.min'_mem M hM)
    refine ⟨hm.1, fun u hu ↦ hm.2.trans (Finset.inf'_le f hu), fun u hu hlt_u ↦ ?_⟩; by_contra hnot
    exact (Finset.min'_le M u (Finset.mem_filter.mpr ⟨hu, (le_of_not_gt hnot).trans hm.2⟩)).not_gt
      hlt_u
  · have hmin_le := Finset.min'_le M u₀ (Finset.mem_filter.mpr ⟨hu₀S, Finset.le_inf' hS f hle⟩)
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem M hM); by_contra hne
    exact (hlt _ hmin_mem.1 (lt_of_le_of_ne hmin_le hne)).not_ge
      (hmin_mem.2.trans (Finset.inf'_le f hu₀S))

private lemma measurableSet_argminFin_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (S : Finset (Fin n)) (hS : S.Nonempty) {g : Fin n → Ω → ℝ} (hg : ∀ u, Measurable (g u))
    (u₀ : Fin n) : MeasurableSet {ω : Ω | argminFin S hS (fun u ↦ g u ω) = u₀} := by
  by_cases hu₀ : u₀ ∈ S
  · have heq : {ω : Ω | argminFin S hS (fun u ↦ g u ω) = u₀} =
        (⋂ u ∈ S, {ω | g u₀ ω ≤ g u ω}) ∩ ⋂ u ∈ S.filter (· < u₀), {ω | g u₀ ω < g u ω} := by
      ext ω; simp only [argminFin_eq_iff, hu₀, true_and, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u ⟨hu, hlt⟩ ↦ h2 u hu hlt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun u hu hlt ↦ h2 u ⟨hu, hlt⟩⟩⟩
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun u _ ↦ measurableSet_le (hg u₀) (hg u)).inter
      (Finset.measurableSet_biInter _ fun u _ ↦ measurableSet_lt (hg u₀) (hg u))
  · have hemp : {ω : Ω | argminFin S hS (fun u ↦ g u ω) = u₀} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
        hu₀ ((argminFin_eq_iff S hS (fun u ↦ g u ω) u₀).mp hω).1
    rw [hemp]; exact MeasurableSet.empty

private def candNeighbors {n : ℕ} (b : Edge n → Bool) (st : Fin n × Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ \ insert st.1 st.2).filter fun u ↦
    if h : st.1 = u then false else b (mkEdge st.1 u h)

private def edgeWtFrom {n : ℕ} (w : Edge n → ℝ) (v u : Fin n) : ℝ :=
  if h : v = u then 0 else w (mkEdge v u h)

private def stepWtOf {n : ℕ} (b : Edge n → Bool) (w : Edge n → ℝ)
    (st : Fin n × Finset (Fin n)) : ℝ :=
  let N := candNeighbors b st; if hN : N.Nonempty then N.inf' hN (edgeWtFrom w st.1) else 0

private def greedyNext {n : ℕ} (b : Edge n → Bool) (w : Edge n → ℝ)
    (st : Fin n × Finset (Fin n)) : Fin n × Finset (Fin n) :=
  let V' := insert st.1 st.2; let U := Finset.univ \ V'; let N := candNeighbors b st
  (if hN : N.Nonempty then argminFin N hN (edgeWtFrom w st.1)
    else if hU : U.Nonempty then U.min' hU else st.1, V')

/-- Current vertex and visited-vertex history `(v_t, V_t)` after `t` greedy-path steps. -/
def greedyState {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool) (w : Edge n → ℝ) :
    ℕ → Fin n × Finset (Fin n)
  | 0 => (⟨0, hn⟩, ∅)
  | t + 1 => greedyNext b w (greedyState hn b w t)

/-- Unexplored neighbor set of the greedy-path head at step `t`. -/
def neighborSet {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool) (w : Edge n → ℝ) (t : ℕ) :
    Finset (Fin n) := candNeighbors b (greedyState hn b w t)

/-- Minimum weight among unexplored incident edges of the greedy-path head at step `t`. -/
def stepWeight {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool) (w : Edge n → ℝ) (t : ℕ) : ℝ :=
  stepWtOf b w (greedyState hn b w t)

private lemma greedyState_snd_subset {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool) (w : Edge n → ℝ)
    {s t : ℕ} (hst : s ≤ t) : (greedyState hn b w s).2 ⊆ (greedyState hn b w t).2 := by
  induction hst with
  | refl => exact Finset.Subset.refl _
  | @step _ _ ih => exact ih.trans (Finset.subset_insert _ _)

private lemma mem_greedyState_snd_of_lt {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool) (w : Edge n → ℝ)
    {s t : ℕ} (hst : s < t) : (greedyState hn b w s).1 ∈ (greedyState hn b w t).2 :=
  greedyState_snd_subset hn b w (Nat.succ_le_of_lt hst) (Finset.mem_insert_self _ _)

/-- At every step `t < n`, the current greedy vertex has not been visited and the visited history
has cardinality `t`. -/
theorem greedyState_inv {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool) (w : Edge n → ℝ)
    {t : ℕ} (ht : t < n) :
    (greedyState hn b w t).1 ∉ (greedyState hn b w t).2 ∧ (greedyState hn b w t).2.card = t := by
  induction t with
  | zero => exact ⟨Finset.notMem_empty _, Finset.card_empty⟩
  | succ m ih =>
    obtain ⟨hnot, hcard⟩ := ih (by omega); let st := greedyState hn b w m
    have hV'_card : (insert st.1 st.2).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hcard]
    have hU_ne : (Finset.univ \ insert st.1 st.2).Nonempty := Finset.card_pos.mp <| by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hV'_card]; omega
    refine ⟨?_, hV'_card⟩; change (greedyNext b w st).1 ∉ insert st.1 st.2; dsimp [greedyNext]
    split_ifs with hN
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (argminFin_mem _ hN _)).1).2
    · exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hU_ne)).2

/-- For `k < n`, the first `k + 1` vertices visited by the greedy path are pairwise distinct. -/
theorem greedyState_injective {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool) (w : Edge n → ℝ)
    {k : ℕ} (hk : k < n) :
    Function.Injective (fun i : Fin (k + 1) ↦ (greedyState hn b w i.1).1) := by
  intro i j hij; dsimp only at hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hm := mem_greedyState_snd_of_lt hn b w hlt
    rw [hij] at hm; exact absurd hm (greedyState_inv hn b w (by omega : j.1 < n)).1
  · exact Fin.ext heq
  · have hm := mem_greedyState_snd_of_lt hn b w hgt
    rw [← hij] at hm; exact absurd hm (greedyState_inv hn b w (by omega : i.1 < n)).1

/-- Whenever the unexplored neighbor set at step `t` is nonempty, the greedy transition uses a
present edge whose weight equals `stepWeight hn b w t`. -/
theorem greedyState_step_of_nonempty {n : ℕ} (hn : 1 ≤ n) (b : Edge n → Bool)
    (w : Edge n → ℝ) {t : ℕ} (hN : (neighborSet hn b w t).Nonempty) :
    ∃ hne : (greedyState hn b w t).1 ≠ (greedyState hn b w (t + 1)).1,
      b (mkEdge (greedyState hn b w t).1 (greedyState hn b w (t + 1)).1 hne) = true ∧
        w (mkEdge (greedyState hn b w t).1 (greedyState hn b w (t + 1)).1 hne) =
          stepWeight hn b w t := by
  let st := greedyState hn b w t; have hN' : (candNeighbors b st).Nonempty := hN
  have hnext : (greedyState hn b w (t + 1)).1 =
      argminFin (candNeighbors b st) hN' (edgeWtFrom w st.1) := by
    change (greedyNext b w st).1 = _; dsimp [greedyNext]; rw [dite_eq_left hN']
  obtain ⟨hU, hb_cond⟩ := Finset.mem_filter.mp
    (hnext ▸ argminFin_mem (candNeighbors b st) hN' (edgeWtFrom w st.1))
  have hne : st.1 ≠ (greedyState hn b w (t + 1)).1 := fun heq ↦
    (Finset.mem_sdiff.mp hU).2 (heq ▸ Finset.mem_insert_self _ _)
  rw [dite_eq_right hne] at hb_cond; refine ⟨hne, hb_cond, ?_⟩
  have hwt := apply_argminFin (candNeighbors b st) hN' (edgeWtFrom w st.1)
  rw [← hnext, edgeWtFrom, dite_eq_right hne] at hwt
  change w (mkEdge st.1 (greedyState hn b w (t + 1)).1 hne) = stepWtOf b w st
  dsimp [stepWtOf]; rwa [dite_eq_left hN']

private def pastEdges {n : ℕ} (V : Finset (Fin n)) : Set (Edge n) := {e | ∃ u ∈ V, u ∈ e.1}

private lemma candNeighbors_congr {n : ℕ} {b b' : Edge n → Bool}
    {st : Fin n × Finset (Fin n)} {V : Finset (Fin n)} (hv : st.1 ∈ V)
    (hb : ∀ e ∈ pastEdges V, b' e = b e) : candNeighbors b' st = candNeighbors b st :=
  Finset.filter_congr fun u _ ↦ by
    by_cases h : st.1 = u
    · simp [h]
    · simp only [h, ↓reduceDIte]; rw [hb (mkEdge st.1 u h) ⟨st.1, hv, Sym2.mem_mk_left _ _⟩]

private lemma stepWtOf_congr {n : ℕ} {b b' : Edge n → Bool} {w w' : Edge n → ℝ}
    {st : Fin n × Finset (Fin n)} {V : Finset (Fin n)} (hv : st.1 ∈ V)
    (hb : ∀ e ∈ pastEdges V, b' e = b e) (hw : ∀ e ∈ pastEdges V, w' e = w e) :
    stepWtOf b' w' st = stepWtOf b w st := by
  have hN := candNeighbors_congr hv hb; dsimp only [stepWtOf]; simp only [hN]
  split_ifs with hne
  · refine Finset.inf'_congr hne rfl fun u _ ↦ ?_
    by_cases h : st.1 = u
    · simp [edgeWtFrom, h]
    · simp only [edgeWtFrom, h, ↓reduceDIte]
      exact hw (mkEdge st.1 u h) ⟨st.1, hv, Sym2.mem_mk_left _ _⟩
  · rfl

private lemma greedyNext_congr {n : ℕ} {b b' : Edge n → Bool} {w w' : Edge n → ℝ}
    {st : Fin n × Finset (Fin n)} {V : Finset (Fin n)} (hv : st.1 ∈ V)
    (hb : ∀ e ∈ pastEdges V, b' e = b e) (hw : ∀ e ∈ pastEdges V, w' e = w e) :
    greedyNext b' w' st = greedyNext b w st := by
  have hN := candNeighbors_congr hv hb
  have hfn : edgeWtFrom w' st.1 = edgeWtFrom w st.1 := by
    ext u; by_cases h : st.1 = u
    · simp [edgeWtFrom, h]
    · simp only [edgeWtFrom, h, ↓reduceDIte]
      exact hw (mkEdge st.1 u h) ⟨st.1, hv, Sym2.mem_mk_left _ _⟩
  dsimp only [greedyNext]; simp only [hN, hfn]

private lemma greedyState_congr_of_subset {n : ℕ} (hn : 1 ≤ n)
    {b b' : Edge n → Bool} {w w' : Edge n → ℝ} {V : Finset (Fin n)}
    (hb : ∀ e ∈ pastEdges V, b' e = b e) (hw : ∀ e ∈ pastEdges V, w' e = w e)
    {t : ℕ} (hsub : (greedyState hn b w t).2 ⊆ V) :
    (∀ s ≤ t, greedyState hn b' w' s = greedyState hn b w s) ∧
      ∀ s < t, neighborSet hn b' w' s = neighborSet hn b w s ∧
        stepWeight hn b' w' s = stepWeight hn b w s := by
  have hst_eq : ∀ s ≤ t, greedyState hn b' w' s = greedyState hn b w s := fun s hst ↦ by
    induction s with
    | zero => rfl
    | succ m ih =>
      change greedyNext b' w' (greedyState hn b' w' m) = greedyNext b w (greedyState hn b w m)
      rw [ih (by omega),
        greedyNext_congr (hsub (mem_greedyState_snd_of_lt hn b w (by omega))) hb hw]
  refine ⟨hst_eq, fun s hst ↦ ?_⟩
  have hv_s : (greedyState hn b w s).1 ∈ V := hsub (mem_greedyState_snd_of_lt hn b w hst)
  exact ⟨by dsimp [neighborSet]; rw [hst_eq s hst.le]; exact candNeighbors_congr hv_s hb,
    by dsimp [stepWeight]; rw [hst_eq s hst.le]; exact stepWtOf_congr hv_s hb hw⟩

private lemma greedyState_eq_iff_of_agree_past {n : ℕ} (hn : 1 ≤ n)
    {b b' : Edge n → Bool} {w w' : Edge n → ℝ} {st : Fin n × Finset (Fin n)} {t : ℕ}
    (hb : ∀ e ∈ pastEdges st.2, b' e = b e) (hw : ∀ e ∈ pastEdges st.2, w' e = w e) :
    greedyState hn b' w' t = st ↔ greedyState hn b w t = st :=
  ⟨fun h' ↦ ((greedyState_congr_of_subset hn (fun e he ↦ (hb e he).symm)
      (fun e he ↦ (hw e he).symm) (by rw [h'])).1 t le_rfl).trans h',
    fun h ↦ ((greedyState_congr_of_subset hn hb hw (by rw [h])).1 t le_rfl).trans h⟩

private lemma measurable_of_finite_partition {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace β] {s : Ω → α} (hs : ∀ a, MeasurableSet {ω | s ω = a})
    {g : α → Ω → β} (hg : ∀ a, Measurable (g a)) : Measurable (fun ω ↦ g (s ω) ω) := by
  let _ : Fintype α := Fintype.ofFinite α; intro t ht
  rw [show (fun ω ↦ g (s ω) ω) ⁻¹' t =
      ⋃ a ∈ (Finset.univ : Finset α), {ω | s ω = a} ∩ g a ⁻¹' t by ext ω; simp]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ (hs a).inter (hg a ht)

private lemma measurableSet_candNeighbors_eq (n : ℕ) (st : Fin n × Finset (Fin n))
    (N : Finset (Fin n)) :
    MeasurableSet {bw : (Edge n → Bool) × (Edge n → ℝ) | candNeighbors bw.1 st = N} :=
  (MeasurableSet.of_discrete (s := {b : Edge n → Bool | candNeighbors b st = N})).preimage
    (measurable_fst (α := Edge n → Bool) (β := Edge n → ℝ))

private lemma measurable_edgeWtFrom {n : ℕ} (v u : Fin n) :
    Measurable (fun bw : (Edge n → Bool) × (Edge n → ℝ) ↦ edgeWtFrom bw.2 v u) := by
  by_cases h : v = u
  · simp [edgeWtFrom, h]
  · simp only [edgeWtFrom, h, ↓reduceDIte]
    exact (measurable_pi_apply (mkEdge v u h)).comp measurable_snd

private lemma measurable_stepWtOf (n : ℕ) (st : Fin n × Finset (Fin n)) :
    Measurable (fun bw : (Edge n → Bool) × (Edge n → ℝ) ↦ stepWtOf bw.1 bw.2 st) := by
  refine measurable_of_finite_partition
    (s := fun bw : (Edge n → Bool) × (Edge n → ℝ) ↦ candNeighbors bw.1 st)
    (g := fun N bw ↦ if h : N.Nonempty then N.inf' h (edgeWtFrom bw.2 st.1) else 0)
    (measurableSet_candNeighbors_eq n st) fun N ↦ ?_
  by_cases hN : N.Nonempty
  · simp only [hN, ↓reduceDIte]; let _ : Nonempty {x : Fin n // x ∈ N} := hN.to_subtype
    have heq : ∀ bw : (Edge n → Bool) × (Edge n → ℝ),
        N.inf' hN (edgeWtFrom bw.2 st.1) =
          ⨅ u : {x : Fin n // x ∈ N}, edgeWtFrom bw.2 st.1 u.1 := fun bw ↦ by
      rw [← Finset.inf'_univ_eq_ciInf]
      exact le_antisymm (Finset.le_inf' _ _ fun u _ ↦ Finset.inf'_le _ u.2)
        (Finset.le_inf' _ _ fun u hu ↦ Finset.inf'_le
          (fun x : {x // x ∈ N} ↦ edgeWtFrom bw.2 st.1 x.1) (Finset.mem_univ ⟨u, hu⟩))
    simp_rw [heq]
    exact Measurable.iInf fun u : {x : Fin n // x ∈ N} ↦ measurable_edgeWtFrom st.1 u.1
  · simp [hN]

private lemma measurableSet_greedyNext_eq (n : ℕ) (st st' : Fin n × Finset (Fin n)) :
    MeasurableSet {bw : (Edge n → Bool) × (Edge n → ℝ) | greedyNext bw.1 bw.2 st = st'} := by
  let v_def : Fin n := if hU : (Finset.univ \ insert st.1 st.2).Nonempty then
      (Finset.univ \ insert st.1 st.2).min' hU else st.1
  rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) | greedyNext bw.1 bw.2 st = st'} =
      ⋃ N ∈ (Finset.univ : Finset (Finset (Fin n))),
        {bw | candNeighbors bw.1 st = N} ∩
          {bw | (if hN : N.Nonempty then argminFin N hN (edgeWtFrom bw.2 st.1)
            else v_def, insert st.1 st.2) = st'} by ext bw; simp [greedyNext, v_def]]
  refine Finset.measurableSet_biUnion _ fun N _ ↦ (measurableSet_candNeighbors_eq n st N).inter ?_
  by_cases h2 : insert st.1 st.2 = st'.2
  · by_cases hN : N.Nonempty
    · rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) |
          (if hN' : N.Nonempty then argminFin N hN' (edgeWtFrom bw.2 st.1)
            else v_def, insert st.1 st.2) = st'} =
          {bw | argminFin N hN (edgeWtFrom bw.2 st.1) = st'.1} by
        ext bw; simp [Prod.ext_iff, h2, hN]]
      exact measurableSet_argminFin_eq N hN (measurable_edgeWtFrom st.1) st'.1
    · rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) |
          (if hN' : N.Nonempty then argminFin N hN' (edgeWtFrom bw.2 st.1)
            else v_def, insert st.1 st.2) = st'} =
          if v_def = st'.1 then Set.univ else ∅ by
        ext bw; by_cases hv : v_def = st'.1 <;> simp [Prod.ext_iff, h2, hN, hv]]
      split_ifs <;> simp
  · rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) |
        (if hN' : N.Nonempty then argminFin N hN' (edgeWtFrom bw.2 st.1)
          else v_def, insert st.1 st.2) = st'} = ∅ by ext bw; simp [Prod.ext_iff, h2]]
    exact MeasurableSet.empty

private lemma measurableSet_greedyState_eq {n : ℕ} (hn : 1 ≤ n) (t : ℕ)
    (st : Fin n × Finset (Fin n)) :
    MeasurableSet {bw : (Edge n → Bool) × (Edge n → ℝ) | greedyState hn bw.1 bw.2 t = st} := by
  induction t generalizing st with
  | zero => by_cases h : ((⟨0, hn⟩ : Fin n), (∅ : Finset (Fin n))) = st <;> simp [greedyState, h]
  | succ m ih =>
    rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) | greedyState hn bw.1 bw.2 (m + 1) = st} =
        ⋃ st₀ ∈ (Finset.univ : Finset (Fin n × Finset (Fin n))),
          {bw | greedyState hn bw.1 bw.2 m = st₀} ∩ {bw | greedyNext bw.1 bw.2 st₀ = st} by
      ext bw; simp [greedyState]]
    exact Finset.measurableSet_biUnion _ fun st₀ _ ↦
      (ih st₀).inter (measurableSet_greedyNext_eq n st₀ st)

private lemma measurableSet_neighborSet_eq {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (N : Finset (Fin n)) :
    MeasurableSet {bw : (Edge n → Bool) × (Edge n → ℝ) | neighborSet hn bw.1 bw.2 t = N} := by
  rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) | neighborSet hn bw.1 bw.2 t = N} =
      ⋃ st ∈ (Finset.univ : Finset (Fin n × Finset (Fin n))),
        {bw | greedyState hn bw.1 bw.2 t = st} ∩ {bw | candNeighbors bw.1 st = N} by
    ext bw; simp [neighborSet]]
  exact Finset.measurableSet_biUnion _ fun st _ ↦
    (measurableSet_greedyState_eq hn t st).inter (measurableSet_candNeighbors_eq n st N)

private lemma measurable_stepWeight {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    Measurable (fun bw : (Edge n → Bool) × (Edge n → ℝ) ↦ stepWeight hn bw.1 bw.2 t) :=
  measurable_of_finite_partition (measurableSet_greedyState_eq hn t) (measurable_stepWtOf n)

end GreedyPath

/-! ### 2. Binomial Exploration Tails, Order-Statistic Domination, and Truncated Hoeffding -/

section DominationAndHoeffding

/-- Product law of homogeneous Bernoulli(`p`) edge states and i.i.d. `μW` edge weights. -/
def bwMeasure (n : ℕ) (p : ℝ) (μW : Measure ℝ) :
    Measure ((Edge n → Bool) × (Edge n → ℝ)) :=
  (Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p).prod (Measure.pi fun _ : Edge n ↦ μW)

/-- Definitional unfolding of `bwMeasure`. -/
theorem bwMeasure_def (n : ℕ) (p : ℝ) (μW : Measure ℝ) :
    bwMeasure n p μW =
      (Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p).prod
        (Measure.pi fun _ : Edge n ↦ μW) := by
  rfl

/-- `bwMeasure n p μW` is a probability measure whenever `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_bwMeasure (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] : IsProbabilityMeasure (bwMeasure n p μW) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp
  dsimp [bwMeasure]; infer_instance

/-- Projection onto `(edgeState, edgeWeight)` preserves probability from `graphMeasure` to
`bwMeasure`. -/
theorem measurePreserving_projBW {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (fun ω : GraphConfig n S ↦ (edgeState ω, edgeWeight ω))
      (graphMeasure μX μW (fun _ ↦ p)) (bwMeasure n p μW) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp
  exact (MeasurePreserving.prod (MeasurePreserving.id _) measurePreserving_snd).comp
    (measurePreserving_splitConfig μX μW fun _ ↦ hp)

/-- Step-`s` unexplored-degree threshold `⌊(n - 1 - s) * p / 2⌋` along the greedy path. -/
@[expose] def mStep (n : ℕ) (p : ℝ) (s : ℕ) : ℕ :=
  Nat.floor (((n - 1 - s : ℕ) : ℝ) * p / 2)

/-- Definitional unfolding of `mStep`. -/
theorem mStep_def (n : ℕ) (p : ℝ) (s : ℕ) :
    mStep n p s = Nat.floor (((n - 1 - s : ℕ) : ℝ) * p / 2) := rfl

/-- Good unexplored-degree event at step `s` along the greedy path. -/
def goodDegAt {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (bw : (Edge n → Bool) × (Edge n → ℝ))
    (s : ℕ) : Prop := mStep n p s ≤ (neighborSet hn bw.1 bw.2 s).card

/-- Event that all greedy steps `s < t` have at least `mStep n p s` unexplored neighbors. -/
def goodPrefix {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (t : ℕ) :
    Set ((Edge n → Bool) × (Edge n → ℝ)) := {bw | ∀ s < t, goodDegAt hn p bw s}

/-- Definitional membership characterization for `goodPrefix`. -/
theorem mem_goodPrefix_iff {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (t : ℕ)
    {bw : (Edge n → Bool) × (Edge n → ℝ)} :
    bw ∈ goodPrefix hn p t ↔ ∀ s < t, mStep n p s ≤ (neighborSet hn bw.1 bw.2 s).card := Iff.rfl

/-- Total edge-weight sum along the first `t` steps of the greedy path. -/
@[expose] def pathWtSum {n : ℕ} (hn : 1 ≤ n) (bw : (Edge n → Bool) × (Edge n → ℝ)) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, stepWeight hn bw.1 bw.2 s

/-- Definitional unfolding of `pathWtSum`. -/
theorem pathWtSum_def {n : ℕ} (hn : 1 ≤ n) (bw : (Edge n → Bool) × (Edge n → ℝ)) (t : ℕ) :
    pathWtSum hn bw t = ∑ s ∈ Finset.range t, stepWeight hn bw.1 bw.2 s := rfl

private lemma measurableSet_goodDegAt {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (s : ℕ) :
    MeasurableSet {bw : (Edge n → Bool) × (Edge n → ℝ) | goodDegAt hn p bw s} := by
  rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) | goodDegAt hn p bw s} =
      ⋃ N ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun N ↦ mStep n p s ≤ N.card),
        {bw | neighborSet hn bw.1 bw.2 s = N} by ext bw; simp [goodDegAt]]
  exact Finset.measurableSet_biUnion _ fun N _ ↦ measurableSet_neighborSet_eq hn s N

/-- `goodPrefix hn p t` is measurable. -/
theorem measurableSet_goodPrefix {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (t : ℕ) :
    MeasurableSet (goodPrefix hn p t) := by
  rw [show goodPrefix hn p t = ⋂ s ∈ Finset.range t, {bw | goodDegAt hn p bw s} by
    ext bw; simp [goodPrefix]]
  exact Finset.measurableSet_biInter _ fun s _ ↦ measurableSet_goodDegAt hn p s

/-- `pathWtSum hn · t` is measurable. -/
theorem measurable_pathWtSum {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    Measurable (fun bw : (Edge n → Bool) × (Edge n → ℝ) ↦ pathWtSum hn bw t) :=
  Finset.measurable_sum (Finset.range t) fun s _ ↦ measurable_stepWeight hn s

private lemma measureReal_biUnion_finset_disjoint {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Set Ω}
    (hd : (s : Set ι).PairwiseDisjoint f) (hm : ∀ i ∈ s, MeasurableSet (f i)) :
    μ.real (⋃ i ∈ s, f i) = ∑ i ∈ s, μ.real (f i) := by
  rw [measureReal_def, measure_biUnion_finset hd hm,
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (f i)]; rfl

private def starEmb {n : ℕ} (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) :
    {u : Fin n // u ∈ S} ↪ Edge n where
  toFun u := mkEdge v u.1 (fun heq ↦ hv (heq ▸ u.2))
  inj' _ u₂ heq := ((mkEdge_eq_iff _ _).mp heq).elim (fun ⟨_, h⟩ ↦ Subtype.ext h)
    fun ⟨h, _⟩ ↦ absurd (h ▸ u₂.2) hv

private lemma starEmb_notMem_pastEdges {n : ℕ} {v : Fin n} {V S : Finset (Fin n)}
    (hvV : v ∉ V) (hSV : Disjoint S (insert v V)) {e : Edge n} (he_past : e ∈ pastEdges V) :
    e ∉ Finset.univ.map (starEmb v S (fun h ↦ Finset.disjoint_left.mp hSV h
      (Finset.mem_insert_self v V))) := by
  intro he_star; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp he_star; obtain ⟨x, hxV, hxe⟩ := he_past
  rcases Sym2.mem_iff.mp (show x ∈ s(v, u.1) from hxe) with rfl | rfl
  · exact hvV hxV
  · exact Finset.disjoint_left.mp hSV u.2 (Finset.mem_insert_of_mem hxV)

private lemma prob_not_goodDegAt_inter_goodPrefix_le {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {t : ℕ} (ht : t < n) :
    (bwMeasure n p μW).real ({bw | ¬ goodDegAt hn p bw t} ∩ goodPrefix hn p t) ≤
      Real.exp (-((n - 1 - t : ℕ) : ℝ) * p / 8) := by
  classical
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hpIcc
  have := isProbabilityMeasure_bwMeasure n hpIcc μW
  let P := bwMeasure n p μW; let q_exp := Real.exp (-((n - 1 - t : ℕ) : ℝ) * p / 8)
  let Valid : Finset (Fin n × Finset (Fin n)) :=
    Finset.univ.filter fun st ↦ st.1 ∉ st.2 ∧ st.2.card = t
  let H_ev : Fin n × Finset (Fin n) → Set ((Edge n → Bool) × (Edge n → ℝ)) :=
    fun st ↦ {bw | greedyState hn bw.1 bw.2 t = st} ∩ goodPrefix hn p t
  let B_ev : Fin n × Finset (Fin n) → Set ((Edge n → Bool) × (Edge n → ℝ)) :=
    fun st ↦ H_ev st ∩ {bw | ¬ goodDegAt hn p bw t}
  have hH_meas : ∀ st, MeasurableSet (H_ev st) := fun st ↦
    (measurableSet_greedyState_eq hn t st).inter (measurableSet_goodPrefix hn p t)
  have hB_meas : ∀ st, MeasurableSet (B_ev st) := fun st ↦
    (hH_meas st).inter (measurableSet_goodDegAt hn p t).compl
  have hH_union : goodPrefix hn p t = ⋃ st ∈ Valid, H_ev st := by
    ext bw; simp only [Valid, H_ev, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hg ↦ ⟨greedyState hn bw.1 bw.2 t, greedyState_inv hn bw.1 bw.2 ht, rfl, hg⟩,
      fun ⟨_, _, _, hg⟩ ↦ hg⟩
  have hB_union : {bw | ¬ goodDegAt hn p bw t} ∩ goodPrefix hn p t = ⋃ st ∈ Valid, B_ev st := by
    ext bw; simp only [B_ev, H_ev, Valid, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hnot, hg⟩ ↦
      ⟨greedyState hn bw.1 bw.2 t, greedyState_inv hn bw.1 bw.2 ht, ⟨rfl, hg⟩, hnot⟩,
      fun ⟨_, _, ⟨_, hg⟩, hnot⟩ ↦ ⟨hnot, hg⟩⟩
  have hH_disj : (Valid : Set (Fin n × Finset (Fin n))).PairwiseDisjoint H_ev :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hB_disj : (Valid : Set (Fin n × Finset (Fin n))).PairwiseDisjoint B_ev :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.1.symm.trans h2.1.1)
  have hslice_st : ∀ st ∈ Valid, P.real (B_ev st) ≤ q_exp * P.real (H_ev st) := by
    rintro ⟨v, V⟩ hst; obtain ⟨_, hvV, hV_card⟩ := Finset.mem_filter.mp hst
    let U : Finset (Fin n) := Finset.univ \ insert v V
    have hvU : v ∉ U := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v V)
    let emb := starEmb v U hvU; let Star : Finset (Edge n) := Finset.univ.map emb
    let pS : Edge n → Prop := fun e ↦ decide (e ∈ Star) = true
    have hpS_iff : ∀ e : Edge n, pS e ↔ e ∈ Star := fun _ ↦ decide_eq_true_iff
    have hStar_card : Fintype.card {e : Edge n // pS e} = n - 1 - t := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hpS_iff), Fintype.card_coe, Finset.card_map,
        Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin, Finset.card_insert_of_notMem hvV, hV_card]; omega
    let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
    let πBs : Measure ({e : Edge n // pS e} → Bool) := Measure.pi fun _ ↦ bernoulliBoolMeasure p
    let πBr : Measure ({e : Edge n // ¬ pS e} → Bool) := Measure.pi fun _ ↦ bernoulliBoolMeasure p
    let eqvB := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge n ↦ Bool) pS
    let φ : ((Edge n → Bool) × (Edge n → ℝ)) ≃ᵐ
        ({e : Edge n // pS e} → Bool) × (({e : Edge n // ¬ pS e} → Bool) × (Edge n → ℝ)) :=
      (eqvB.prodCongr (MeasurableEquiv.refl (Edge n → ℝ))).trans MeasurableEquiv.prodAssoc
    have hmp_φ : MeasurePreserving φ P (πBs.prod (πBr.prod πW)) := by
      dsimp only [P, bwMeasure, πBs, πBr, πW]
      convert (measurePreserving_prodAssoc πBs πBr πW).comp
        ((measurePreserving_piEquivPiSubtypeProd (fun _ : Edge n ↦ bernoulliBoolMeasure p) pS).prod
          (MeasurePreserving.id πW)) using 1
      ext ⟨_, _⟩ <;> rfl
    let bs₀ : {e : Edge n // pS e} → Bool := fun _ ↦ false
    have hagree : ∀ bs br, ∀ e ∈ pastEdges V, eqvB.symm (bs, br) e = eqvB.symm (bs₀, br) e := by
      intro bs br e he
      have heS : ¬ pS e := mt (hpS_iff e).mp (starEmb_notMem_pastEdges hvV Finset.sdiff_disjoint he)
      simp [eqvB, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, heS]
    let RestGood : Set (({e : Edge n // ¬ pS e} → Bool) × (Edge n → ℝ)) :=
      φ.symm ∘ Prod.mk bs₀ ⁻¹' H_ev (v, V)
    have hH_iff : ∀ bs rw, φ.symm (bs, rw) ∈ H_ev (v, V) ↔ rw ∈ RestGood := by
      intro bs ⟨br, w⟩
      have hφ : ∀ bs', φ.symm (bs', (br, w)) = (eqvB.symm (bs', br), w) := fun _ ↦ rfl
      simp only [RestGood, Set.mem_preimage, Function.comp_apply, hφ, H_ev, Set.mem_inter_iff,
        Set.mem_ofPred_eq, goodPrefix, goodDegAt]
      have hst_iff := greedyState_eq_iff_of_agree_past hn (st := (v, V)) (t := t) (hagree bs br)
        (w := w) (fun _ _ ↦ rfl)
      refine ⟨fun ⟨h2, h1⟩ ↦ ⟨hst_iff.mp h2, fun s hs ↦ ?_⟩,
        fun ⟨h2, h1⟩ ↦ ⟨hst_iff.mpr h2, fun s hs ↦ ?_⟩⟩
      · have hc := (greedyState_congr_of_subset hn (hagree bs br) (fun _ _ ↦ rfl)
          (by rw [hst_iff.mp h2])).2
        rw [← (hc s hs).1]; exact h1 s hs
      · have hc := (greedyState_congr_of_subset hn (hagree bs br) (fun _ _ ↦ rfl)
          (by rw [h2])).2
        rw [(hc s hs).1]; exact h1 s hs
    have hcard_eq : ∀ bs br, ((candNeighbors (eqvB.symm (bs, br)) (v, V)).card : ℝ) =
        ∑ e : {e : Edge n // pS e}, if bs e = true then (1 : ℝ) else 0 := by
      intro bs br; dsimp only [candNeighbors]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      let bij : {u : Fin n // u ∈ U} ≃ {e : Edge n // pS e} :=
        ⟨fun u ↦ ⟨emb u, (hpS_iff _).mpr (Finset.mem_map_of_mem emb (Finset.mem_univ u))⟩,
          fun e ↦ (Finset.mem_map.mp ((hpS_iff _).mp e.2)).choose,
          fun u ↦ emb.injective (Finset.mem_map.mp
            (Finset.mem_map_of_mem emb (Finset.mem_univ u))).choose_spec.2,
          fun e ↦ Subtype.ext (Finset.mem_map.mp ((hpS_iff _).mp e.2)).choose_spec.2⟩
      rw [← Finset.sum_coe_sort U, ← Equiv.sum_comp bij.symm]
      refine Fintype.sum_congr _ _ fun e ↦ ?_
      obtain ⟨u, rfl⟩ : ∃ u, bij u = e := ⟨bij.symm e, bij.apply_symm_apply e⟩
      have hne : v ≠ u.1 := fun h ↦ hvU (h ▸ u.2)
      have hmem : pS (emb u) := (hpS_iff _).mpr (Finset.mem_map_of_mem emb (Finset.mem_univ u))
      have heval : eqvB.symm (bs, br) (mkEdge v u.1 hne) = bs ⟨emb u, hmem⟩ := by
        change eqvB.symm (bs, br) (emb u) = bs ⟨emb u, hmem⟩
        simp [eqvB, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hmem]
      simp [bij, hne, heval]
    let Z : {e : Edge n // pS e} → ({e : Edge n // pS e} → Bool) → ℝ :=
      fun e bs ↦ if bs e = true then 1 else 0
    let BadStar : Set ({e : Edge n // pS e} → Bool) := {bs | ∑ e, Z e bs < (mStep n p t : ℝ)}
    have hpre_H : φ.symm ⁻¹' H_ev (v, V) = Set.univ ×ˢ RestGood := by ext ⟨bs, rw⟩; simp [hH_iff]
    have hpre_B : φ.symm ⁻¹' B_ev (v, V) = BadStar ×ˢ RestGood := by
      ext ⟨bs, ⟨br, w⟩⟩; simp only [Set.mem_preimage, Set.mem_prod, B_ev, Set.mem_inter_iff,
        hH_iff, Set.mem_ofPred_eq, goodDegAt, neighborSet, not_le, BadStar, Z]
      rw [and_comm (a := (br, w) ∈ RestGood)]; refine and_congr_left fun hrest ↦ ?_
      have hst_eq : greedyState hn (eqvB.symm (bs, br)) w t = (v, V) :=
        ((hH_iff bs (br, w)).mpr hrest).1
      rw [show (φ.symm (bs, (br, w))).1 = eqvB.symm (bs, br) from rfl,
        show (φ.symm (bs, (br, w))).2 = w from rfl, hst_eq, ← Nat.cast_lt (α := ℝ), hcard_eq bs br]
    have hPH : P.real (H_ev (v, V)) = (πBr.prod πW).real RestGood := by
      rw [measureReal_def, ← hmp_φ.symm.measure_preimage (hH_meas (v, V)).nullMeasurableSet,
        hpre_H, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    have hPB : P.real (B_ev (v, V)) = πBs.real BadStar * (πBr.prod πW).real RestGood := by
      rw [measureReal_def, ← hmp_φ.symm.measure_preimage (hB_meas (v, V)).nullMeasurableSet,
        hpre_B, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hBad_le : πBs.real BadStar ≤ q_exp := by
      have hind : iIndepFun Z πBs := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
        (fun _ b ↦ if b = true then (1 : ℝ) else 0) fun _ ↦ Measurable.of_discrete
      have hZ_int : ∀ e, ∫ bs, Z e bs ∂πBs = p := fun e ↦ by
        rw [show Z e = ((fun bs : {e // pS e} → Bool ↦ bs e) ⁻¹' {true}).indicator 1 by
            ext bs; dsimp [Z]; by_cases h : bs e = true <;> simp [h],
          integral_indicator_one ((measurableSet_singleton true).preimage (measurable_pi_apply e)),
          measureReal_def, ← Measure.map_apply (measurable_pi_apply e)
            (measurableSet_singleton true),
          (measurePreserving_eval (fun _ : {e // pS e} ↦ bernoulliBoolMeasure p) e).map_eq,
          bernoulliBoolMeasure_singleton_true, ENNReal.toReal_ofReal hpIcc.1]
      have hsum_int : ∑ e, ∫ bs, Z e bs ∂πBs = ((n - 1 - t : ℕ) : ℝ) * p := by
        rw [Finset.sum_congr rfl fun e _ ↦ hZ_int e, Finset.sum_const, Finset.card_univ,
          hStar_card, nsmul_eq_mul]
      have hm_le : (mStep n p t : ℝ) ≤ (1 - 1 / 2) * ∑ e, ∫ bs, Z e bs ∂πBs := by
        rw [hsum_int]; dsimp [mStep]
        linarith [Nat.floor_le
          (div_nonneg (mul_nonneg (Nat.cast_nonneg (n - 1 - t)) hp.1.le) zero_le_two)]
      have hZ_m : ∀ e, Measurable (Z e) := fun e ↦
        (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
          (measurable_pi_apply e)
      exact (measureReal_mono (fun _ hbs ↦ (le_of_lt hbs).trans hm_le) (measure_ne_top _ _)).trans
        ((hind.measureReal_sum_le_one_sub_mul_le_exp (fun e _ ↦ (hZ_m e).aemeasurable)
          (fun _ _ ↦ ae_of_all _ fun _ ↦ by dsimp [Z]; split_ifs <;> norm_num)
          (by norm_num)).trans_eq (by rw [hsum_int]; congr 1; ring))
    rw [hPB, hPH]; exact mul_le_mul_of_nonneg_right hBad_le measureReal_nonneg
  rw [hB_union, measureReal_biUnion_finset_disjoint hB_disj fun st _ ↦ hB_meas st]
  calc ∑ st ∈ Valid, P.real (B_ev st)
      ≤ ∑ st ∈ Valid, q_exp * P.real (H_ev st) := Finset.sum_le_sum hslice_st
    _ = q_exp * P.real (goodPrefix hn p t) := by
        rw [← Finset.mul_sum, hH_union,
          measureReal_biUnion_finset_disjoint hH_disj fun st _ ↦ hH_meas st]
    _ ≤ q_exp := mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one

/-- Union bound on the failure probability of `goodPrefix hn p k`. -/
theorem prob_goodPrefix_compl_le {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (μW : Measure ℝ) [IsProbabilityMeasure μW] :
    ∀ {k : ℕ}, k ≤ n →
      (bwMeasure n p μW).real (goodPrefix hn p k)ᶜ ≤
        ∑ t ∈ Finset.range k, Real.exp (-((n - 1 - t : ℕ) : ℝ) * p / 8)
  | 0, _ => by rw [show (goodPrefix (n := n) hn p 0)ᶜ = ∅ by ext bw; simp [goodPrefix]]; simp
  | m + 1, hmk => by
      have := isProbabilityMeasure_bwMeasure n (Set.Ioo_subset_Icc_self hp) μW
      have hsub : (goodPrefix hn p (m + 1))ᶜ ⊆
          (goodPrefix hn p m)ᶜ ∪ ({bw | ¬ goodDegAt hn p bw m} ∩ goodPrefix hn p m) :=
        fun bw hbw ↦ by
          by_cases hm : bw ∈ goodPrefix hn p m
          · exact Or.inr ⟨fun hg ↦ hbw fun s hs ↦
              (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (hm s) (fun h ↦ h ▸ hg), hm⟩
          · exact Or.inl hm
      rw [Finset.sum_range_succ]
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add
          (prob_goodPrefix_compl_le hn hp μW (by omega))
          (prob_not_goodDegAt_inter_goodPrefix_le hn hp μW (by omega))))

/-- Law of the minimum of `l` i.i.d. draws from `μW` (`Measure.dirac 0` when `l = 0`). -/
def minLaw (μW : Measure ℝ) (l : ℕ) : Measure ℝ :=
  if hl : 1 ≤ l then
    have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    Measure.map (fun y : Fin l → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty y)
      (Measure.pi fun _ : Fin l ↦ μW)
  else Measure.dirac 0

/-- Simplification of `minLaw μW l` when `1 ≤ l`. -/
theorem minLaw_of_one_le (μW : Measure ℝ) {l : ℕ} (hl : 1 ≤ l) [Nonempty (Fin l)] :
    minLaw μW l = Measure.map (fun y : Fin l → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty y)
      (Measure.pi fun _ : Fin l ↦ μW) := by simp [minLaw, hl]

/-- `minLaw μW l` is a probability measure for every `l : ℕ`. -/
theorem isProbabilityMeasure_minLaw (μW : Measure ℝ) [IsProbabilityMeasure μW] (l : ℕ) :
    IsProbabilityMeasure (minLaw μW l) := by
  by_cases hl : 1 ≤ l
  · let _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩; rw [minLaw_of_one_le μW hl]
    have hf : Measurable (fun y : Fin l → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty y) := by
      simp_rw [Finset.inf'_univ_eq_ciInf]; exact Measurable.iInf fun i ↦ measurable_pi_apply i
    exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  · simp only [minLaw, hl, ↓reduceDIte]; infer_instance

/-- Upper tail of `minLaw μW l` for `1 ≤ l`. -/
theorem minLaw_real_Ioi (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {l : ℕ} (hl : 1 ≤ l) (x : ℝ) :
    (minLaw μW l).real (Set.Ioi x) = (1 - ProbabilityTheory.cdf μW x) ^ l := by
  let _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let fmin : (Fin l → ℝ) → ℝ := fun y ↦ Finset.univ.inf' Finset.univ_nonempty y
  have hf : Measurable fmin := by
    simp_rw [fmin, Finset.inf'_univ_eq_ciInf]; exact Measurable.iInf fun i ↦ measurable_pi_apply i
  rw [minLaw_of_one_le μW hl, measureReal_def, Measure.map_apply hf measurableSet_Ioi,
    ← measureReal_def, show fmin ⁻¹' Set.Ioi x =
      {y : Fin l → ℝ | x < Finset.univ.inf' Finset.univ_nonempty fun i ↦ id (y i)} from rfl,
    TauCeti.Probability.measureReal_setOf_lt_min_iid (iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin l ↦ μW) i).hasLaw) x, Fintype.card_fin]

private lemma ae_nonneg_minLaw (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Set.Iic 0) = 0) (l : ℕ) : ∀ᵐ x ∂(minLaw μW l), 0 ≤ x := by
  by_cases hl : 1 ≤ l
  · let _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    let fmin : (Fin l → ℝ) → ℝ := fun y ↦ Finset.univ.inf' Finset.univ_nonempty y
    have hf : Measurable fmin := by
      simp_rw [fmin, Finset.inf'_univ_eq_ciInf]; exact Measurable.iInf fun i ↦ measurable_pi_apply i
    have hpi_nn : ∀ᵐ y ∂(Measure.pi fun _ : Fin l ↦ μW), ∀ i : Fin l, 0 ≤ y i := by
      rw [ae_all_iff]; intro i; rw [ae_iff, show {y : Fin l → ℝ | ¬ 0 ≤ y i} =
          (fun y : Fin l → ℝ ↦ y i) ⁻¹' Set.Iio 0 by ext; simp,
        ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio,
        (measurePreserving_eval (fun _ : Fin l ↦ μW) i).map_eq]
      exact measure_mono_null Set.Iio_subset_Iic_self hW_pos
    rw [minLaw_of_one_le μW hl, ae_iff, show {a : ℝ | ¬ 0 ≤ a} = (Set.Ici 0)ᶜ from rfl,
      Measure.map_apply hf measurableSet_Ici.compl]
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hpi_nn)
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ici, not_le, fmin,
      Finset.inf'_lt_iff] at hy
    obtain ⟨i, _, hi⟩ := hy; exact fun h ↦ hi.not_ge (h i)
  · simp [minLaw, hl]

private lemma prob_pathWtSum_succ_gt_le {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {t : ℕ} (ht : t < n) (hm_pos : 1 ≤ mStep n p t) (x : ℝ) :
    (bwMeasure n p μW).real {bw | x < pathWtSum hn bw (t + 1)} ≤
      ((bwMeasure n p μW).prod (minLaw μW (mStep n p t))).real
        {q | x < pathWtSum hn q.1 t + q.2} +
        (bwMeasure n p μW).real (goodPrefix hn p (t + 1))ᶜ := by
  classical
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hpIcc
  have := isProbabilityMeasure_bwMeasure n hpIcc μW
  have := isProbabilityMeasure_minLaw μW (mStep n p t)
  let P := bwMeasure n p μW; let νZ := minLaw μW (mStep n p t)
  have hsub_top : {bw | x < pathWtSum hn bw (t + 1)} ⊆
      ({bw | x < pathWtSum hn bw (t + 1)} ∩ goodPrefix hn p (t + 1)) ∪
        (goodPrefix hn p (t + 1))ᶜ := fun bw hbw ↦
    if hg : bw ∈ goodPrefix hn p (t + 1) then Or.inl ⟨hbw, hg⟩ else Or.inr hg
  suffices hmain : P.real ({bw | x < pathWtSum hn bw (t + 1)} ∩ goodPrefix hn p (t + 1)) ≤
      (P.prod νZ).real {q | x < pathWtSum hn q.1 t + q.2} by
    exact (measureReal_mono hsub_top (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add hmain le_rfl))
  let Slices : Finset ((Fin n × Finset (Fin n)) × Finset (Fin n)) :=
    Finset.univ.filter fun sn ↦
      sn.1.1 ∉ sn.1.2 ∧ sn.1.2.card = t ∧ sn.2 ⊆ Finset.univ \ insert sn.1.1 sn.1.2 ∧
        mStep n p t ≤ sn.2.card
  let S_ev : (Fin n × Finset (Fin n)) × Finset (Fin n) → Set ((Edge n → Bool) × (Edge n → ℝ)) :=
    fun sn ↦ {bw | greedyState hn bw.1 bw.2 t = sn.1} ∩ goodPrefix hn p t ∩
      {bw | neighborSet hn bw.1 bw.2 t = sn.2}
  let L_ev : (Fin n × Finset (Fin n)) × Finset (Fin n) → Set ((Edge n → Bool) × (Edge n → ℝ)) :=
    fun sn ↦ {bw | x < pathWtSum hn bw (t + 1)} ∩ S_ev sn
  have hS_meas : ∀ sn, MeasurableSet (S_ev sn) := fun sn ↦
    ((measurableSet_greedyState_eq hn t sn.1).inter (measurableSet_goodPrefix hn p t)).inter
      (measurableSet_neighborSet_eq hn t sn.2)
  have hL_meas : ∀ sn, MeasurableSet (L_ev sn) := fun sn ↦
    (measurableSet_lt measurable_const (measurable_pathWtSum hn (t + 1))).inter (hS_meas sn)
  have hS_disj : (Slices : Set _).PairwiseDisjoint S_ev := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Prod.ext (h1.1.1.symm.trans h2.1.1)
      (h1.2.symm.trans h2.2))
  have hL_disj : (Slices : Set _).PairwiseDisjoint L_ev := fun _ h1 _ h2 hne ↦
    Set.disjoint_left.mpr fun _ hb1 hb2 ↦ Set.disjoint_left.mp (hS_disj h1 h2 hne) hb1.2 hb2.2
  have hL_union : {bw | x < pathWtSum hn bw (t + 1)} ∩ goodPrefix hn p (t + 1) =
      ⋃ sn ∈ Slices, L_ev sn := by
    ext bw; simp only [Slices, L_ev, S_ev, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hg1⟩ ↦ ?_, fun ⟨sn, hsn, hx, ⟨_, hg⟩, hN⟩ ↦ ⟨hx, ?_⟩⟩
    · exact ⟨(greedyState hn bw.1 bw.2 t, neighborSet hn bw.1 bw.2 t),
        ⟨(greedyState_inv hn bw.1 bw.2 ht).1, (greedyState_inv hn bw.1 bw.2 ht).2,
          Finset.filter_subset _ _, hg1 t (Nat.lt_succ_self t)⟩,
        hx, ⟨rfl, fun s hs ↦ hg1 s (Nat.lt_succ_of_lt hs)⟩, rfl⟩
    · intro s hs; rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact hg s hlt
      · subst heq; change mStep n p s ≤ (neighborSet hn bw.1 bw.2 s).card; rw [hN]; exact hsn.2.2.2
  let R_ev : (Fin n × Finset (Fin n)) × Finset (Fin n) →
      Set (((Edge n → Bool) × (Edge n → ℝ)) × ℝ) :=
    fun sn ↦ {q | q.1 ∈ S_ev sn ∧ x < pathWtSum hn q.1 t + q.2}
  have hR_meas : ∀ sn, MeasurableSet (R_ev sn) := fun sn ↦
    ((hS_meas sn).preimage measurable_fst).inter
      (measurableSet_lt measurable_const (((measurable_pathWtSum hn t).comp measurable_fst).add
        measurable_snd))
  have hR_disj : (Slices : Set _).PairwiseDisjoint R_ev := fun _ h1 _ h2 hne ↦
    Set.disjoint_left.mpr fun _ hq1 hq2 ↦ Set.disjoint_left.mp (hS_disj h1 h2 hne) hq1.1 hq2.1
  have hslice_le : ∀ sn ∈ Slices, P.real (L_ev sn) ≤ (P.prod νZ).real (R_ev sn) := by
    rintro ⟨⟨v, V⟩, N⟩ hsn; obtain ⟨_, hvV, _, hNU, hmN⟩ := Finset.mem_filter.mp hsn
    have hmN' : mStep n p t ≤ N.card := hmN
    have hNV_disj : Disjoint N (insert v V) := Disjoint.mono_left hNU Finset.sdiff_disjoint
    have hvN : v ∉ N := fun h ↦ Finset.disjoint_left.mp hNV_disj h (Finset.mem_insert_self v V)
    let emb := starEmb v N hvN; let Act : Finset (Edge n) := Finset.univ.map emb
    let pA : Edge n → Prop := fun e ↦ decide (e ∈ Act) = true
    have hpA_iff : ∀ e : Edge n, pA e ↔ e ∈ Act := fun _ ↦ decide_eq_true_iff
    have hAct_card : Fintype.card {e : Edge n // pA e} = N.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hpA_iff), Fintype.card_coe, Finset.card_map,
        Finset.card_univ, Fintype.card_coe]
    have : Nonempty {e : Edge n // pA e} :=
      Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {e : Edge n // pA e})
    let πB : Measure (Edge n → Bool) := Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p
    let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
    let πWa : Measure ({e : Edge n // pA e} → ℝ) := Measure.pi fun _ ↦ μW
    let πWr : Measure ({e : Edge n // ¬ pA e} → ℝ) := Measure.pi fun _ ↦ μW
    let eqvW := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge n ↦ ℝ) pA
    let ψ : ((Edge n → Bool) × (Edge n → ℝ)) ≃ᵐ
        ({e : Edge n // pA e} → ℝ) × ((Edge n → Bool) × ({e : Edge n // ¬ pA e} → ℝ)) :=
      ((MeasurableEquiv.prodComm.trans (eqvW.prodCongr (MeasurableEquiv.refl _))).trans
        MeasurableEquiv.prodAssoc).trans
          ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)
    have hmp_ψ : MeasurePreserving ψ P (πWa.prod (πB.prod πWr)) := by
      dsimp only [P, bwMeasure, πB, πW, πWa, πWr]
      convert ((MeasurePreserving.id πWa).prod
          (Measure.measurePreserving_swap (μ := πWr) (ν := πB))).comp
        ((measurePreserving_prodAssoc πWa πWr πB).comp
          (((measurePreserving_piEquivPiSubtypeProd (fun _ : Edge n ↦ μW) pA).prod
            (MeasurePreserving.id πB)).comp (Measure.measurePreserving_swap (μ := πB) (ν := πW))))
        using 1
      ext ⟨_, _⟩ <;> rfl
    let wa₀ : {e : Edge n // pA e} → ℝ := fun _ ↦ 0
    have hagree_w : ∀ wa wr, ∀ e ∈ pastEdges V, eqvW.symm (wa, wr) e = eqvW.symm (wa₀, wr) e := by
      intro wa wr e he
      have heA : ¬ pA e := mt (hpA_iff e).mp (starEmb_notMem_pastEdges hvV hNV_disj he)
      simp [eqvW, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, heA]
    let RestSlice : Set ((Edge n → Bool) × ({e : Edge n // ¬ pA e} → ℝ)) :=
      ψ.symm ∘ Prod.mk wa₀ ⁻¹' S_ev ((v, V), N)
    have hψ_symm : ∀ wa b wr, ψ.symm (wa, (b, wr)) = (b, eqvW.symm (wa, wr)) := fun _ _ _ ↦ rfl
    have hS_iff : ∀ wa r, ψ.symm (wa, r) ∈ S_ev ((v, V), N) ↔ r ∈ RestSlice := by
      intro wa ⟨b, wr⟩
      simp only [RestSlice, Set.mem_preimage, Function.comp_apply, hψ_symm, S_ev,
        Set.mem_inter_iff, Set.mem_ofPred_eq, goodPrefix, goodDegAt]
      have hst_iff := greedyState_eq_iff_of_agree_past hn (st := (v, V)) (t := t) (b := b)
        (fun _ _ ↦ rfl) (hagree_w wa wr)
      refine ⟨fun ⟨⟨hst, hg⟩, hN_eq⟩ ↦ ?_, fun ⟨⟨hst₀, hg₀⟩, hN₀⟩ ↦ ?_⟩
      · have hst₀ := hst_iff.mp hst
        have hc := (greedyState_congr_of_subset hn (fun _ _ ↦ rfl) (hagree_w wa wr)
          (by rw [hst₀])).2
        refine ⟨⟨hst₀, fun s hs ↦ by rw [← (hc s hs).1]; exact hg s hs⟩, ?_⟩
        dsimp only [neighborSet] at hN_eq ⊢; rw [hst₀]; rwa [hst] at hN_eq
      · have hst := hst_iff.mpr hst₀
        have hc := (greedyState_congr_of_subset hn (fun _ _ ↦ rfl) (hagree_w wa wr)
          (by rw [hst₀])).2
        refine ⟨⟨hst, fun s hs ↦ by rw [(hc s hs).1]; exact hg₀ s hs⟩, ?_⟩
        dsimp only [neighborSet] at hN₀ ⊢; rw [hst]; rwa [hst₀] at hN₀
    have hsum_eq : ∀ wa r, r ∈ RestSlice →
        pathWtSum hn (ψ.symm (wa, r)) t = pathWtSum hn (ψ.symm (wa₀, r)) t := by
      intro wa ⟨b, wr⟩ hr; have hst₀ : greedyState hn b (eqvW.symm (wa₀, wr)) t = (v, V) := hr.1.1
      have hc := (greedyState_congr_of_subset hn (fun _ _ ↦ rfl) (hagree_w wa wr) (by rw [hst₀])).2
      exact Finset.sum_congr rfl fun s hs ↦ (hc s (Finset.mem_range.mp hs)).2
    have hstep_eq : ∀ wa r, r ∈ RestSlice →
        stepWeight hn (ψ.symm (wa, r)).1 (ψ.symm (wa, r)).2 t =
          Finset.univ.inf' Finset.univ_nonempty wa := by
      intro wa ⟨b, wr⟩ hr; have hmem_S := (hS_iff wa (b, wr)).mpr hr
      have hst : greedyState hn b (eqvW.symm (wa, wr)) t = (v, V) := hmem_S.1.1
      have hN_eq : candNeighbors b (v, V) = N := by
        have h : neighborSet hn b (eqvW.symm (wa, wr)) t = N := hmem_S.2
        dsimp [neighborSet] at h; rwa [hst] at h
      have hN_ne : N.Nonempty := Finset.card_pos.mp (by omega)
      change stepWtOf b (eqvW.symm (wa, wr)) (greedyState hn b (eqvW.symm (wa, wr)) t) = _
      rw [hst]; dsimp [stepWtOf]; simp only [hN_eq, hN_ne, ↓reduceDIte]; apply le_antisymm
      · refine Finset.le_inf' Finset.univ_nonempty _ fun ⟨e, he⟩ _ ↦ ?_
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ((hpA_iff e).mp he)
        have hvu : v ≠ u.1 := fun h ↦ hvN (h ▸ u.2)
        have heval : edgeWtFrom (eqvW.symm (wa, wr)) v u.1 = wa ⟨emb u, he⟩ := by
          simp only [edgeWtFrom, hvu, ↓reduceDIte]
          change eqvW.symm (wa, wr) (emb u) = wa ⟨emb u, he⟩
          simp [eqvW, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [← heval]; exact Finset.inf'_le _ u.2
      · refine Finset.le_inf' hN_ne _ fun u hu ↦ ?_
        have hvu : v ≠ u := fun h ↦ hvN (h ▸ hu); let u' : {x : Fin n // x ∈ N} := ⟨u, hu⟩
        have he : pA (emb u') := (hpA_iff _).mpr (Finset.mem_map_of_mem emb (Finset.mem_univ u'))
        have heval : edgeWtFrom (eqvW.symm (wa, wr)) v u = wa ⟨emb u', he⟩ := by
          simp only [edgeWtFrom, hvu, ↓reduceDIte]
          change eqvW.symm (wa, wr) (emb u') = wa ⟨emb u', he⟩
          simp [eqvW, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [heval]; exact Finset.inf'_le _ (Finset.mem_univ _)
    have hLHS_eq : P (L_ev ((v, V), N)) = ∫⁻ r,
        πWa {wa | ψ.symm (wa, r) ∈ L_ev ((v, V), N)} ∂(πB.prod πWr) := by
      rw [← hmp_ψ.symm.measure_preimage (hL_meas ((v, V), N)).nullMeasurableSet,
        Measure.prod_apply_symm ((hL_meas ((v, V), N)).preimage ψ.symm.measurable)]; rfl
    let ψZ := (ψ.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc
    have hmp_ψZ : MeasurePreserving ψZ (P.prod νZ) (πWa.prod ((πB.prod πWr).prod νZ)) := by
      convert (measurePreserving_prodAssoc πWa (πB.prod πWr) νZ).comp
        (hmp_ψ.prod (MeasurePreserving.id νZ)) using 1
      ext ⟨_, _⟩ <;> rfl
    let RZ_rest : Set (((Edge n → Bool) × ({e : Edge n // ¬ pA e} → ℝ)) × ℝ) :=
      {rz | (ψ.symm (wa₀, rz.1), rz.2) ∈ R_ev ((v, V), N)}
    have hRZ_meas : MeasurableSet RZ_rest := (hR_meas ((v, V), N)).preimage
      ((ψ.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have hpre_RZ : ψZ.symm ⁻¹' R_ev ((v, V), N) = Set.univ ×ˢ RZ_rest := by
      have hψZ_symm : ∀ wa r z, ψZ.symm (wa, (r, z)) = (ψ.symm (wa, r), z) := fun _ _ _ ↦ rfl
      ext ⟨wa, r, z⟩; simp only [Set.mem_preimage, hψZ_symm, Set.mem_prod, Set.mem_univ, true_and,
        RZ_rest, R_ev, Set.mem_ofPred_eq, hS_iff]
      exact and_congr_right fun hr ↦ by rw [hsum_eq wa r hr]
    have hRHS_eq : (P.prod νZ) (R_ev ((v, V), N)) = ∫⁻ r,
        νZ {z | (ψ.symm (wa₀, r), z) ∈ R_ev ((v, V), N)} ∂(πB.prod πWr) := by
      rw [← hmp_ψZ.symm.measure_preimage (hR_meas ((v, V), N)).nullMeasurableSet, hpre_RZ,
        Measure.prod_prod, measure_univ, one_mul, Measure.prod_apply hRZ_meas]; rfl
    suffices hle_enn : P (L_ev ((v, V), N)) ≤ (P.prod νZ) (R_ev ((v, V), N)) by
      rw [measureReal_def, measureReal_def]; exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    rw [hLHS_eq, hRHS_eq]; refine lintegral_mono fun r ↦ ?_
    by_cases hr : r ∈ RestSlice
    · let y₀ := pathWtSum hn (ψ.symm (wa₀, r)) t
      have hset_wa : {wa : {e : Edge n // pA e} → ℝ | ψ.symm (wa, r) ∈ L_ev ((v, V), N)} =
          {wa | x - y₀ < Finset.univ.inf' Finset.univ_nonempty fun e ↦ id (wa e)} := by
        ext wa; simp only [L_ev, Set.mem_inter_iff, Set.mem_ofPred_eq, hS_iff, hr, and_true,
          pathWtSum, Finset.sum_range_succ]
        change x < pathWtSum hn (ψ.symm (wa, r)) t +
            stepWeight hn (ψ.symm (wa, r)).1 (ψ.symm (wa, r)).2 t ↔
            x - y₀ < Finset.univ.inf' Finset.univ_nonempty wa
        rw [hsum_eq wa r hr, hstep_eq wa r hr]; exact sub_lt_iff_lt_add'.symm
      have hset_z : {z : ℝ | (ψ.symm (wa₀, r), z) ∈ R_ev ((v, V), N)} = Set.Ioi (x - y₀) := by
        ext z; simp only [R_ev, Set.mem_ofPred_eq, hS_iff, hr, true_and, Set.mem_Ioi]
        exact sub_lt_iff_lt_add'.symm
      rw [hset_wa, hset_z]
      have hpow_le : πWa.real
          {wa | x - y₀ < Finset.univ.inf' Finset.univ_nonempty fun e ↦ id (wa e)} ≤
          νZ.real (Set.Ioi (x - y₀)) := by
        rw [TauCeti.Probability.measureReal_setOf_lt_min_iid
            (iIndepFun_pi fun _ ↦ aemeasurable_id)
            (fun e ↦ (measurePreserving_eval (fun _ : {e // pA e} ↦ μW) e).hasLaw) (x - y₀),
          hAct_card, minLaw_real_Ioi μW hm_pos (x - y₀)]
        exact pow_le_pow_of_le_one (sub_nonneg.mpr (cdf_le_one μW _))
          (sub_le_self 1 (cdf_nonneg μW _)) hmN'
      have h1 := ENNReal.ofReal_le_ofReal hpow_le
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
    · rw [show {wa : {e : Edge n // pA e} → ℝ | ψ.symm (wa, r) ∈ L_ev ((v, V), N)} = ∅ by
        ext wa; simp [L_ev, hS_iff, hr]]; simp
  rw [hL_union, measureReal_biUnion_finset_disjoint hL_disj fun sn _ ↦ hL_meas sn]
  refine (Finset.sum_le_sum hslice_le).trans ?_
  rw [← measureReal_biUnion_finset_disjoint hR_disj fun sn _ ↦ hR_meas sn]
  exact measureReal_mono (fun q hq ↦ let ⟨_, _, h⟩ := Set.mem_iUnion₂.mp hq; h.2)
    (measure_ne_top _ _)

/-- Inductive stochastic domination of the greedy-path weight sum `pathWtSum hn bw k` by the sum
of independent order statistics `minLaw μW (mStep n p i.1)`. -/
theorem prob_pathWtSum_gt_le_sum_minLaw {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (μW : Measure ℝ) [IsProbabilityMeasure μW] :
    ∀ {k : ℕ}, k ≤ n → (∀ i : Fin k, 1 ≤ mStep n p i.1) → ∀ x : ℝ,
      (bwMeasure n p μW).real {bw | x < pathWtSum hn bw k} ≤
        (Measure.pi fun i : Fin k ↦ minLaw μW (mStep n p i.1)).real
          {z : Fin k → ℝ | x < ∑ i : Fin k, z i} +
          ∑ t ∈ Finset.range k, (bwMeasure n p μW).real (goodPrefix hn p (t + 1))ᶜ
  | 0, _, _, x => by
      have := isProbabilityMeasure_bwMeasure n (Set.Ioo_subset_Icc_self hp) μW
      have : ∀ i : Fin 0, IsProbabilityMeasure (minLaw μW (mStep n p i.1)) := fun i ↦ i.elim0
      by_cases hx : x < 0
      · rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) | x < pathWtSum hn bw 0} = Set.univ by
            ext bw; simp [pathWtSum, hx],
          show {z : Fin 0 → ℝ | x < ∑ i : Fin 0, z i} = Set.univ by ext z; simp [hx]]; simp
      · rw [show {bw : (Edge n → Bool) × (Edge n → ℝ) | x < pathWtSum hn bw 0} = ∅ by
            ext bw; simp [pathWtSum, hx]]; simp
  | j + 1, hjk, hm, x => by
      have := isProbabilityMeasure_bwMeasure n (Set.Ioo_subset_Icc_self hp) μW
      have hinst_succ : ∀ i : Fin (j + 1), IsProbabilityMeasure (minLaw μW (mStep n p i.1)) :=
        fun i ↦ isProbabilityMeasure_minLaw μW (mStep n p i.1)
      have hinst_j : ∀ i : Fin j, IsProbabilityMeasure (minLaw μW (mStep n p i.1)) :=
        fun i ↦ isProbabilityMeasure_minLaw μW (mStep n p i.1)
      have hinst_last : IsProbabilityMeasure (minLaw μW (mStep n p j)) :=
        isProbabilityMeasure_minLaw μW (mStep n p j)
      let P := bwMeasure n p μW; let ν_last := minLaw μW (mStep n p j)
      let π_j := Measure.pi fun i : Fin j ↦ minLaw μW (mStep n p i.1)
      let π_succ := Measure.pi fun i : Fin (j + 1) ↦ minLaw μW (mStep n p i.1)
      let err_j := ∑ t ∈ Finset.range j, P.real (goodPrefix hn p (t + 1))ᶜ
      have herr_nn : 0 ≤ err_j := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      have hstep := prob_pathWtSum_succ_gt_le hn hp μW (by omega : j < n) (hm (Fin.last j)) x
      have hprod_le : (P.prod ν_last).real {q | x < pathWtSum hn q.1 j + q.2} ≤
          π_succ.real {z : Fin (j + 1) → ℝ | x < ∑ i : Fin (j + 1), z i} + err_j := by
        have hm_set1 : MeasurableSet {q : ((Edge n → Bool) × (Edge n → ℝ)) × ℝ |
            x < pathWtSum hn q.1 j + q.2} := measurableSet_lt measurable_const
          (((measurable_pathWtSum hn j).comp measurable_fst).add measurable_snd)
        have hm_set2 : MeasurableSet {q : ℝ × (Fin j → ℝ) | x < (∑ i : Fin j, q.2 i) + q.1} :=
          measurableSet_lt measurable_const
            (((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).comp
              measurable_snd).add measurable_fst)
        have hslice_z : ∀ z_last : ℝ, P {bw | x < pathWtSum hn bw j + z_last} ≤
            π_j {z : Fin j → ℝ | x < (∑ i : Fin j, z i) + z_last} + ENNReal.ofReal err_j := by
          intro z_last
          have ih := prob_pathWtSum_gt_le_sum_minLaw hn hp μW (by omega : j ≤ n)
            (fun i ↦ hm i.castSucc) (x - z_last)
          rw [show {bw | x < pathWtSum hn bw j + z_last} = {bw | x - z_last < pathWtSum hn bw j} by
              ext bw; simp only [Set.mem_ofPred_eq]; exact sub_lt_iff_lt_add.symm,
            show {z : Fin j → ℝ | x < (∑ i : Fin j, z i) + z_last} =
              {z | x - z_last < ∑ i : Fin j, z i} by
              ext z; simp only [Set.mem_ofPred_eq]; exact sub_lt_iff_lt_add.symm]
          have hof := ENNReal.ofReal_le_ofReal ih
          rwa [ENNReal.ofReal_add measureReal_nonneg herr_nn,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
        have hmp_succ : MeasurePreserving
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ ℝ) (Fin.last j))
            π_succ (ν_last.prod π_j) := by
          simpa only [Fin.val_last, Fin.succAbove_last, Fin.val_castSucc] using
            measurePreserving_piFinSuccAbove
              (fun i : Fin (j + 1) ↦ minLaw μW (mStep n p i.1)) (Fin.last j)
        have heq_succ : π_succ {z : Fin (j + 1) → ℝ | x < ∑ i : Fin (j + 1), z i} =
            (ν_last.prod π_j) {q : ℝ × (Fin j → ℝ) | x < (∑ i : Fin j, q.2 i) + q.1} := by
          rw [← hmp_succ.measure_preimage hm_set2.nullMeasurableSet]; congr 1; ext z
          have hrem : (Fin.last j).removeNth z = fun i : Fin j ↦ z i.castSucc := by
            ext i; simp [Fin.removeNth, Fin.succAbove_last]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.insertNthEquiv_symm_apply, Fin.sum_univ_castSucc, hrem]
        have hlin : (P.prod ν_last) {q | x < pathWtSum hn q.1 j + q.2} ≤
            π_succ {z : Fin (j + 1) → ℝ | x < ∑ i : Fin (j + 1), z i} + ENNReal.ofReal err_j := by
          rw [Measure.prod_apply_symm hm_set1, heq_succ, Measure.prod_apply hm_set2]
          exact (lintegral_mono hslice_z).trans_eq <| by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]; rfl
        have hfin : π_succ {z : Fin (j + 1) → ℝ | x < ∑ i : Fin (j + 1), z i} +
            ENNReal.ofReal err_j ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
        rw [measureReal_def]; refine (ENNReal.toReal_mono hfin hlin).trans_eq ?_
        rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal herr_nn, ← measureReal_def]
      rw [Finset.sum_range_succ]; linarith

/-- One-sided truncated Hoeffding upper-tail bound for sums of independent order statistics. -/
theorem prob_sum_minLaw_gt_le {k : ℕ} (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Set.Iic 0) = 0) {m : Fin k → ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hA_pos : ∀ i, 0 < (minLaw μW (m i)).real {x | x ≤ 2 * s i}) {M_mean ε : ℝ} (hε : 0 ≤ ε)
    (hmean_le : ∑ i : Fin k, (∫ x in {x | x ≤ 2 * s i}, x ∂(minLaw μW (m i))) /
      (minLaw μW (m i)).real {x | x ≤ 2 * s i} ≤ M_mean) :
    (Measure.pi fun i : Fin k ↦ minLaw μW (m i)).real
        {z : Fin k → ℝ | M_mean + ε < ∑ i : Fin k, z i} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ i : Fin k, (s i) ^ 2)) +
        ∑ i : Fin k, (minLaw μW (m i)).real {x | 2 * s i < x} := by
  classical
  have := fun i : Fin k ↦ isProbabilityMeasure_minLaw μW (m i)
  let μ : Fin k → Measure ℝ := fun i ↦ minLaw μW (m i)
  let A : Fin k → Set ℝ := fun i ↦ Set.Iic (2 * s i)
  have hμA_ne0 : ∀ i, μ i (A i) ≠ 0 := fun i h0 ↦ (hA_pos i).ne'
    (by rw [measureReal_def, show (minLaw μW (m i)) {x | x ≤ 2 * s i} = μ i (A i) from rfl, h0,
      ENNReal.toReal_zero])
  let ν : Fin k → Measure ℝ := fun i ↦ (μ i (A i))⁻¹ • (μ i).restrict (A i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hμA_ne0 i) (measure_ne_top _ _)⟩
  let π := Measure.pi μ; let π_A := Measure.pi ν
  have : IsFiniteMeasure ((∏ i : Fin k, (μ i (A i))⁻¹) • π.restrict (Set.univ.pi A)) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ ↦
          (ENNReal.inv_ne_top.mpr (hμA_ne0 i)).lt_top) (measure_lt_top _ _)⟩
  have hbox_eq : ((∏ i : Fin k, (μ i (A i))⁻¹) • π.restrict (Set.univ.pi A)) = π_A := by
    refine Measure.ext_pi fun E hE ↦ ?_
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hE),
      ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [ν, Measure.restrict_apply (hE i)]
  have hprod_ge1 : (1 : ℝ≥0∞) ≤ ∏ i : Fin k, (μ i (A i))⁻¹ := by
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod (s := (Finset.univ : Finset (Fin k)))
        fun i _ ↦ ENNReal.one_le_inv.mpr (prob_le_one (μ := μ i))
  let B : Set (Fin k → ℝ) := {z | M_mean + ε < ∑ i : Fin k, z i}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  have hinter_le : π.real (B ∩ Set.univ.pi A) ≤ π_A.real B := by
    rw [measureReal_def, measureReal_def]; refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [← Measure.restrict_apply hB_meas, ← hbox_eq, smul_apply, smul_eq_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod_ge1 zero_le
  have hcompl_le : π.real (Set.univ.pi A)ᶜ ≤ ∑ i : Fin k, (μ i).real {x | 2 * s i < x} := by
    refine (measureReal_mono (s₂ := ⋃ i ∈ (Finset.univ : Finset (Fin k)),
        (fun z : Fin k → ℝ ↦ z i) ⁻¹' {x | 2 * s i < x}) (fun z hz ↦ ?_)
        (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_))
    · simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz; exact Set.mem_biUnion (Finset.mem_univ i) (lt_of_not_ge hi)
    · dsimp only [π]
      rw [measureReal_def, show {x : ℝ | 2 * s i < x} = Set.Ioi (2 * s i) from rfl,
        ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioi,
        (measurePreserving_eval μ i).map_eq, ← measureReal_def]
  let X : Fin k → (Fin k → ℝ) → ℝ := fun i z ↦ z i - ∫ w, w i ∂π_A
  have hX_indep : iIndepFun X π_A := (iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id).comp
    (fun i x ↦ x - ∫ w, w i ∂π_A) fun _ ↦ measurable_id.sub_const _
  let c : Fin k → ℝ≥0 := fun i ↦ (‖(2 * s i : ℝ) - 0‖₊ / 2) ^ 2
  have hc_eq : ∀ i, (c i : ℝ) = (s i) ^ 2 := fun i ↦ by
    dsimp [c]; rw [sub_zero, abs_of_nonneg (mul_nonneg zero_le_two (hs i))]; ring
  have hX_sub : ∀ i ∈ (Finset.univ : Finset (Fin k)), HasSubgaussianMGF (X i) (c i) π_A := by
    intro i _
    have hρ : ((μ i).restrict (A i)) {x : ℝ | ¬ x ∈ Set.Icc 0 (2 * s i)} = 0 :=
      ae_iff.mp ((ae_restrict_of_ae (ae_nonneg_minLaw μW hW_pos _)).and
        (ae_restrict_mem measurableSet_Iic))
    have hν_Icc : ∀ᵐ x ∂(ν i), x ∈ Set.Icc (0 : ℝ) (2 * s i) := by
      rw [ae_iff, smul_apply, hρ, smul_zero]
    have hZ_Icc : ∀ᵐ z ∂π_A, z i ∈ Set.Icc (0 : ℝ) (2 * s i) := by
      rw [ae_iff, show {z : Fin k → ℝ | ¬ z i ∈ Set.Icc 0 (2 * s i)} =
          (fun z : Fin k → ℝ ↦ z i) ⁻¹' (Set.Icc 0 (2 * s i))ᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl,
        (measurePreserving_eval ν i).map_eq]
      exact ae_iff.mp hν_Icc
    exact hasSubgaussianMGF_of_mem_Icc (measurable_pi_apply i).aemeasurable hZ_Icc
  have hsum_mean_le : ∑ i : Fin k, ∫ z, z i ∂π_A ≤ M_mean := by
    have heval : ∀ i, ∫ z, z i ∂π_A = (∫ x in A i, x ∂(μ i)) / (μ i).real (A i) := fun i ↦ by
      have hmap : ∫ y, y ∂(Measure.map (Function.eval i) π_A) = ∫ z, z i ∂π_A :=
        integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
      rw [← hmap, (measurePreserving_eval ν i).map_eq]; dsimp only [ν]
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def, div_eq_inv_mul]
    simp_rw [heval]; exact hmean_le
  have hB_sub : B ⊆ {z : Fin k → ℝ | ε ≤ ∑ i ∈ Finset.univ, X i z} := fun z hz ↦ by
    simp only [B, Set.mem_ofPred_eq, X, Finset.sum_sub_distrib] at hz ⊢; linarith
  have hproxy : ((∑ i : Fin k, c i : ℝ≥0) : ℝ) = ∑ i : Fin k, (s i) ^ 2 := by
    rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ hc_eq i
  have hhoeff : π_A.real {z : Fin k → ℝ | ε ≤ ∑ i ∈ Finset.univ, X i z} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ i : Fin k, (s i) ^ 2)) := by
    simpa only [hproxy] using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hX_sub hε
  have hπA_le : π_A.real B ≤ Real.exp (-ε ^ 2 / (2 * ∑ i : Fin k, (s i) ^ 2)) :=
    (measureReal_mono hB_sub (measure_ne_top _ _)).trans hhoeff
  have hB_split : B ⊆ (B ∩ Set.univ.pi A) ∪ (Set.univ.pi A)ᶜ := fun z hz ↦
    if h : z ∈ Set.univ.pi A then Or.inl ⟨hz, h⟩ else Or.inr h
  have hm1 : π.real B ≤ π.real (B ∩ Set.univ.pi A) + π.real (Set.univ.pi A)ᶜ :=
    (measureReal_mono hB_split (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact hm1.trans (add_le_add (hinter_le.trans hπA_le) hcompl_le)

end DominationAndHoeffding

end Papers.arxiv_2609_26162

end
