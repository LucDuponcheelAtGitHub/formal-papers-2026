module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.GodsilPathTree

/-!
# Blocked Path Extensions and Root-Defect Estimates

Formalization of blocked path extensions $\mathcal{B}_v$ and the root-defect cavity upper bound
from Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number of spanning
forests of regular graphs* (`arXiv:2610.05722`), Section 2.

## Main declarations

- **Blocked sequences**: `Papers.«arxiv-2610.05722».BlockedSeq`,
  `Papers.«arxiv-2610.05722».instDecidableEqBlockedSeq`,
  `Papers.«arxiv-2610.05722».instFintypeBlockedSeq`,
  `Papers.«arxiv-2610.05722».BlockedSeq.toSeq`,
  `Papers.«arxiv-2610.05722».BlockedSeq.toSeq_def`,
  `Papers.«arxiv-2610.05722».BlockedSeq.length`,
  `Papers.«arxiv-2610.05722».BlockedSeq.length_def`,
  `Papers.«arxiv-2610.05722».BlockedSeq.three_le_length`,
  `Papers.«arxiv-2610.05722».blockedSeqs`,
  `Papers.«arxiv-2610.05722».blockedSeqs_def`,
  `Papers.«arxiv-2610.05722».mem_blockedSeqs`.
- **Root-defect estimate**:
  `Papers.«arxiv-2610.05722».cavityG_sub_cavityRootG_bounds`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`), Section 2:
- lines 950–959 (`\label{eq:blocked-definition}`): `Papers.«arxiv-2610.05722».BlockedSeq`,
  `Papers.«arxiv-2610.05722».blockedSeqs`;
- lines 961–997 (`\label{lem:root-defect}`, `\label{eq:root-defect}`):
  `Papers.«arxiv-2610.05722».cavityG_sub_cavityRootG_bounds`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

/-! ### 1. Blocked Sequences `\mathcal{B}_v` and Root-Defect Estimates -/

section BlockedSequences

/-- A blocked sequence `\beta = (v_0, \dots, v_{\ell - 1}, v_\ell)` in `\mathcal{B}_v`:
a path tree vertex `(v_0, \dots, v_{\ell - 1})` together with a previously visited neighbor
`v_\ell = v_j` (`0 ≤ j ≤ \ell - 3`) of `v_{\ell - 1}`, excluding immediate return to the parent. -/
@[ext]
structure BlockedSeq {V : Type*} (G : SimpleGraph V) (v : V) where
  /-- Underlying path tree vertex `(v_0, ..., v_{\ell - 1})`. -/
  toPath : PathTreeVertex G v
  /-- Repeated vertex `v_\ell = v_j` with `0 ≤ j ≤ \ell - 3`. -/
  target : V
  /-- `target` belongs to `(v_0, ..., v_{\ell - 3})`, i.e., `toPath.revSeq.drop 2`. -/
  target_mem_drop : target ∈ toPath.revSeq.drop 2
  /-- `target` is adjacent to `v_{\ell - 1} = toPath.head`. -/
  adj_head_target : G.Adj toPath.head target

instance instDecidableEqBlockedSeq {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) :
    DecidableEq (BlockedSeq G v) :=
  fun a b ↦ decidable_of_iff (a.toPath = b.toPath ∧ a.target = b.target)
    ⟨fun ⟨h1, h2⟩ ↦ BlockedSeq.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

noncomputable instance instFintypeBlockedSeq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) : Fintype (BlockedSeq G v) :=
  Fintype.ofInjective (fun β : BlockedSeq G v ↦ (β.toPath, β.target))
    fun _ _ h ↦ BlockedSeq.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

namespace BlockedSeq

/-- The forward sequence `(v_0, ..., v_{\ell - 1}, v_\ell)` associated to `\beta`. -/
def toSeq {V : Type*} {G : SimpleGraph V} {v : V} (β : BlockedSeq G v) : List V :=
  β.toPath.toSeq ++ [β.target]

lemma toSeq_def {V : Type*} {G : SimpleGraph V} {v : V} (β : BlockedSeq G v) :
    β.toSeq = β.toPath.toSeq ++ [β.target] := by rfl

/-- The length `\ell(\beta) = \ell` (the number of distinct vertices `(v_0, ..., v_{\ell - 1})`). -/
def length {V : Type*} {G : SimpleGraph V} {v : V} (β : BlockedSeq G v) : ℕ := β.toPath.length

lemma length_def {V : Type*} {G : SimpleGraph V} {v : V} (β : BlockedSeq G v) :
    β.length = β.toPath.length := by rfl

lemma three_le_length {V : Type*} {G : SimpleGraph V} {v : V} (β : BlockedSeq G v) :
    3 ≤ β.length := by
  rw [length_def, PathTreeVertex.length_def]; by_contra hlt
  have hdrop : β.toPath.revSeq.drop 2 = [] := List.drop_eq_nil_iff.mpr (by omega)
  have hm := β.target_mem_drop; rw [hdrop] at hm; simp at hm

end BlockedSeq

/-- The finite set `\mathcal{B}_v` of all blocked sequences rooted at `v` in `G`. -/
noncomputable def blockedSeqs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset (BlockedSeq G v) := Finset.univ

theorem blockedSeqs_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    blockedSeqs G v = Finset.univ := by rfl

@[simp] theorem mem_blockedSeqs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (β : BlockedSeq G v) : β ∈ blockedSeqs G v := Finset.mem_univ β

private noncomputable def blockedAt {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (ω : PathTreeVertex G v) : Finset (BlockedSeq G v) :=
  @Finset.filter _ (fun β : BlockedSeq G v ↦ β.toPath = ω) (Classical.decPred _) (blockedSeqs G v)

private noncomputable def subtreeBlocked {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (ω : PathTreeVertex G v) : Finset (BlockedSeq G v) :=
  @Finset.filter _ (fun β : BlockedSeq G v ↦ ω.revSeq <:+ β.toPath.revSeq)
    (Classical.decPred _) (blockedSeqs G v)

private lemma mem_blockedAt_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {ω : PathTreeVertex G v} {β : BlockedSeq G v} : β ∈ blockedAt G v ω ↔ β.toPath = ω := by
  classical simp [blockedAt]

private lemma mem_subtreeBlocked_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {ω : PathTreeVertex G v} {β : BlockedSeq G v} :
    β ∈ subtreeBlocked G v ω ↔ ω.revSeq <:+ β.toPath.revSeq := by
  classical simp [subtreeBlocked]

private lemma isSuffix_eq_of_length_eq {α : Type*} {l₁ l₂ L : List α}
    (h₁ : l₁ <:+ L) (h₂ : l₂ <:+ L) (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  rcases List.reverse_prefix.mpr h₁ with ⟨t₁, ht₁⟩
  rcases List.reverse_prefix.mpr h₂ with ⟨t₂, ht₂⟩
  have heq : (l₁.reverse ++ t₁).take l₁.reverse.length =
      (l₂.reverse ++ t₂).take l₂.reverse.length := by
    rw [ht₁, ht₂, List.length_reverse, List.length_reverse, hlen]
  rw [List.take_left, List.take_left] at heq; exact List.reverse_injective heq

private lemma subtreeBlocked_eq_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (ω : PathTreeVertex G v) :
    subtreeBlocked G v ω =
      blockedAt G v ω ∪ (pathTreeChildren G v ω).biUnion (subtreeBlocked G v) := by
  ext β; rw [Finset.mem_union, Finset.mem_biUnion, mem_subtreeBlocked_iff, mem_blockedAt_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ List.suffix_rfl)
    fun ⟨ω', hω', hs⟩ ↦ ?_⟩
  · by_cases hp_nil : p = []
    · subst hp_nil; exact Or.inl (PathTreeVertex.ext (by simpa using hp.symm))
    · have hp' := List.dropLast_append_getLast hp_nil; let u := p.getLast hp_nil
      have hsuf : u :: ω.revSeq <:+ β.toPath.revSeq := ⟨p.dropLast, by
        rw [← List.singleton_append, ← List.append_assoc, hp', hp]⟩
      have hu_not := (List.nodup_cons.mp (β.toPath.nodup.sublist hsuf.sublist)).1
      have hu_adj : G.Adj u ω.head := by
        rw [PathTreeVertex.head_def]
        exact (β.toPath.isChain.suffix hsuf).rel_head? (List.head?_eq_some_head ω.ne_nil)
      exact Or.inr ⟨ω.child hu_not hu_adj, child_mem_pathTreeChildren ω hu_not hu_adj,
        mem_subtreeBlocked_iff.mpr (by rw [PathTreeVertex.revSeq_child]; exact hsuf)⟩
  · obtain ⟨u, hu⟩ := mem_pathTreeChildren_iff.mp hω'
    have hs' := mem_subtreeBlocked_iff.mp hs; rw [hu] at hs'
    exact (List.suffix_cons u ω.revSeq).trans hs'

private lemma disjoint_blockedAt_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (ω : PathTreeVertex G v) :
    Disjoint (blockedAt G v ω) ((pathTreeChildren G v ω).biUnion (subtreeBlocked G v)) := by
  rw [Finset.disjoint_left]; intro β h1 h2; rw [mem_blockedAt_iff] at h1
  obtain ⟨ω', hω', hsub⟩ := Finset.mem_biUnion.mp h2
  have hlen1 := length_eq_succ_of_mem_pathTreeChildren hω'
  have hlen2 := (mem_subtreeBlocked_iff.mp hsub).length_le
  rw [h1] at hlen2; rw [PathTreeVertex.length_def, PathTreeVertex.length_def] at hlen1; omega

private lemma pairwiseDisjoint_subtreeBlocked {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (ω : PathTreeVertex G v) :
    (pathTreeChildren G v ω : Set (PathTreeVertex G v)).PairwiseDisjoint (subtreeBlocked G v) := by
  intro ω₁ h₁ ω₂ h₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro β hb₁ hb₂
  have hlen₁ := length_eq_succ_of_mem_pathTreeChildren h₁
  have hlen₂ := length_eq_succ_of_mem_pathTreeChildren h₂
  exact hne (PathTreeVertex.ext (isSuffix_eq_of_length_eq (mem_subtreeBlocked_iff.mp hb₁)
    (mem_subtreeBlocked_iff.mp hb₂) (by
      rw [← PathTreeVertex.length_def, ← PathTreeVertex.length_def, hlen₁, hlen₂])))

private lemma subtreeBlocked_root_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    subtreeBlocked G v (PathTreeVertex.root G v) = blockedSeqs G v := by
  ext β; simp only [mem_subtreeBlocked_iff, mem_blockedSeqs, iff_true, PathTreeVertex.revSeq_root]
  exact ⟨β.toPath.revSeq.dropLast, (revSeq_eq_dropLast_append_v β.toPath).symm⟩

private lemma blockedAt_root_eq_empty {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    blockedAt G v (PathTreeVertex.root G v) = ∅ := by
  ext β; simp only [mem_blockedAt_iff, Finset.notMem_empty, iff_false]; intro h
  have h3 := β.three_le_length; rw [BlockedSeq.length_def, h, PathTreeVertex.length_root] at h3
  omega

private lemma card_blockedAt_add_children_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {ω : PathTreeVertex G v} (hne : ω ≠ PathTreeVertex.root G v) :
    (blockedAt G v ω).card + (pathTreeChildren G v ω).card = r - 1 := by
  classical
  let s_drop := (G.neighborFinset ω.head).filter (· ∈ ω.revSeq.drop 2)
  let s_out := (G.neighborFinset ω.head).filter (· ∉ ω.revSeq)
  have hcard_b : (blockedAt G v ω).card = s_drop.card := by
    refine Finset.card_bij (fun β _ ↦ β.target) (fun β hβ ↦ ?_)
      (fun β₁ h₁ β₂ h₂ heq ↦ BlockedSeq.ext
        ((mem_blockedAt_iff.mp h₁).trans (mem_blockedAt_iff.mp h₂).symm) heq) (fun u hu ↦ ?_)
    · obtain rfl := mem_blockedAt_iff.mp hβ
      exact Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr β.adj_head_target, β.target_mem_drop⟩
    · obtain ⟨ha, hd⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨ω, u, hd, (G.mem_neighborFinset _ _).mp ha⟩, mem_blockedAt_iff.mpr rfl, rfl⟩
  let phead := (ω.parent hne).head
  have hp_mem := (G.mem_neighborFinset _ _).mpr (ω.adj_head_parent_head hne)
  have hsplit_rev : ω.revSeq = ω.head :: phead :: ω.revSeq.drop 2 := by
    have h1 : ω.revSeq = ω.head :: (ω.parent hne).revSeq := by
      rw [PathTreeVertex.head_def, PathTreeVertex.revSeq_parent]
      exact (List.cons_head_tail ω.ne_nil).symm
    have h2 : (ω.parent hne).revSeq = phead :: (ω.parent hne).revSeq.tail := by
      dsimp only [phead]; rw [PathTreeVertex.head_def]
      exact (List.cons_head_tail (ω.parent hne).ne_nil).symm
    rw [h1, h2, PathTreeVertex.revSeq_parent]
    cases ω.revSeq <;> rfl
  have hp_not_drop : phead ∉ ω.revSeq.drop 2 := by
    have hnd := ω.nodup; rw [hsplit_rev, List.nodup_cons, List.nodup_cons] at hnd; exact hnd.2.1
  have hpart : G.neighborFinset ω.head = insert phead (s_drop ∪ s_out) := by
    ext u; simp only [Finset.mem_insert, Finset.mem_union, s_drop, s_out, Finset.mem_filter]
    refine ⟨fun hu ↦ ?_,
      fun h ↦ h.elim (fun heq ↦ heq ▸ hp_mem) (fun h' ↦ h'.elim And.left And.left)⟩
    by_cases hmem : u ∈ ω.revSeq
    · have hne_h := ((G.mem_neighborFinset ω.head u).mp hu).ne.symm
      rw [hsplit_rev, List.mem_cons, List.mem_cons] at hmem
      exact hmem.elim (fun h ↦ absurd h hne_h)
        (fun h ↦ h.elim Or.inl fun hd ↦ Or.inr (Or.inl ⟨hu, hd⟩))
    · exact Or.inr (Or.inr ⟨hu, hmem⟩)
  have hdisj_p : phead ∉ s_drop ∪ s_out := by
    simp only [Finset.mem_union, s_drop, s_out, Finset.mem_filter, not_or, not_and]
    exact ⟨fun _ ↦ hp_not_drop, fun _ hn ↦ hn (by rw [hsplit_rev]; simp)⟩
  have hdisj_so : Disjoint s_drop s_out := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (List.mem_of_mem_drop (Finset.mem_filter.mp h1).2)
  have hdeg : (G.neighborFinset ω.head).card = r := by
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]
  rw [hpart, Finset.card_insert_of_notMem hdisj_p, Finset.card_union_of_disjoint hdisj_so] at hdeg
  have hcard_c : (pathTreeChildren G v ω).card = s_out.card := by
    convert card_pathTreeChildren_eq_card_filter G v ω
  omega

private lemma sub_eq_mul_mul_inv_sub {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a - b = a * b * (b⁻¹ - a⁻¹) := by field_simp

private lemma cavityH_sub_cavityPathH_le_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {r : ℕ},
      3 ≤ r → G.IsRegularOfDegree r → ∀ {x : ℝ}, spectralDomainConst r < x →
        ∀ (ω : PathTreeVertex G v), ω ≠ PathTreeVertex.root G v →
          Fintype.card V - ω.length = m →
          cavityH r x - cavityPathH G v x ω ≤
            cavityH r x *
              ∑ β ∈ subtreeBlocked G v ω, (cavityQ r x) ^ (β.length - ω.length + 1) := by
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro V _ G _ v r hr hreg x hx ω hne hm; classical
    have hh_pos := cavityH_pos hr hx; have hq_pos := cavityQ_pos hr hx
    obtain ⟨hω_pos, hω_le⟩ := cavityPathH_pos_le G hr hreg hx hne
    have hden_std : (cavityH r x)⁻¹ = x - 2 * ((r : ℝ) - 1) * cavityH r x := by
      conv_lhs => rw [cavityH_eq_inv hr hx, one_div, inv_inv]
    have hden_ω : (cavityPathH G v x ω)⁻¹ =
        x - 2 * ∑ ω' ∈ pathTreeChildren G v ω, cavityPathH G v x ω' := by
      rw [cavityPathH_eq, one_div, inv_inv]
    have hcast : ((blockedAt G v ω).card : ℝ) + ((pathTreeChildren G v ω).card : ℝ) =
        (r : ℝ) - 1 := by
      have hn : ((blockedAt G v ω).card : ℝ) + ((pathTreeChildren G v ω).card : ℝ) =
          ((r - 1 : ℕ) : ℝ) := by exact_mod_cast card_blockedAt_add_children_eq G hreg hne
      rwa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hn
    have hdiff_id : cavityH r x - cavityPathH G v x ω =
        2 * cavityH r x * cavityPathH G v x ω *
          (∑ ω' ∈ pathTreeChildren G v ω, (cavityH r x - cavityPathH G v x ω') +
            ((blockedAt G v ω).card : ℝ) * cavityH r x) := by
      have hsub : (cavityPathH G v x ω)⁻¹ - (cavityH r x)⁻¹ =
          2 * (∑ ω' ∈ pathTreeChildren G v ω, (cavityH r x - cavityPathH G v x ω') +
            ((blockedAt G v ω).card : ℝ) * cavityH r x) := by
        rw [hden_ω, hden_std, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        linear_combination -2 * cavityH r x * hcast
      rw [sub_eq_mul_mul_inv_sub hh_pos.ne' hω_pos.ne', hsub]; ring
    have hstep1 : cavityH r x - cavityPathH G v x ω ≤
        cavityQ r x * (∑ ω' ∈ pathTreeChildren G v ω, (cavityH r x - cavityPathH G v x ω') +
          ((blockedAt G v ω).card : ℝ) * cavityH r x) := by
      have h2h : 2 * cavityH r x * cavityPathH G v x ω ≤ cavityQ r x := by
        have hq : 2 * cavityH r x * cavityH r x = cavityQ r x := by
          rw [cavityH_def, cavityQ_def]; ring
        exact (mul_le_mul_of_nonneg_left hω_le (by positivity)).trans_eq hq
      have hnn : 0 ≤ ∑ ω' ∈ pathTreeChildren G v ω, (cavityH r x - cavityPathH G v x ω') +
          ((blockedAt G v ω).card : ℝ) * cavityH r x := add_nonneg (Finset.sum_nonneg fun ω' hω' ↦
        sub_nonneg.mpr (cavityPathH_pos_le G hr hreg hx (ne_root_of_mem_pathTreeChildren hω')).2)
        (by positivity)
      exact hdiff_id ▸ mul_le_mul_of_nonneg_right h2h hnn
    have hih_sum :
        cavityQ r x * ∑ ω' ∈ pathTreeChildren G v ω, (cavityH r x - cavityPathH G v x ω') ≤
          cavityH r x * ∑ ω' ∈ pathTreeChildren G v ω,
            ∑ β ∈ subtreeBlocked G v ω', (cavityQ r x) ^ (β.length - ω.length + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun ω' hω' ↦ ?_
      have hlen := length_eq_succ_of_mem_pathTreeChildren hω'
      have hle : ω'.length ≤ Fintype.card V := by
        rw [PathTreeVertex.length_def]; exact ω'.nodup.length_le_card
      have hih := mul_le_mul_of_nonneg_left
        (ih _ (by omega) G hr hreg hx ω' (ne_root_of_mem_pathTreeChildren hω') rfl) hq_pos.le
      rw [mul_left_comm, Finset.mul_sum] at hih
      refine hih.trans_eq (congrArg _ <| Finset.sum_congr rfl fun β hβ ↦ ?_)
      have hle_β : ω'.length ≤ β.length := by
        rw [BlockedSeq.length_def, PathTreeVertex.length_def, PathTreeVertex.length_def]
        exact (mem_subtreeBlocked_iff.mp hβ).length_le
      rw [← pow_succ', show (β.length - ω'.length + 1) + 1 = β.length - ω.length + 1 by omega]
    have hblk_sum : cavityQ r x * (((blockedAt G v ω).card : ℝ) * cavityH r x) =
        cavityH r x * ∑ β ∈ blockedAt G v ω, (cavityQ r x) ^ (β.length - ω.length + 1) := by
      have hc : ∑ β ∈ blockedAt G v ω, (cavityQ r x) ^ (β.length - ω.length + 1) =
          ∑ _β ∈ blockedAt G v ω, cavityQ r x := Finset.sum_congr rfl fun β hβ ↦ by
        have hlen_β : β.length = ω.length := by rw [BlockedSeq.length_def, mem_blockedAt_iff.mp hβ]
        rw [hlen_β, Nat.sub_self, zero_add, pow_one]
      rw [hc, Finset.sum_const, nsmul_eq_mul]; ring
    calc cavityH r x - cavityPathH G v x ω
        ≤ cavityH r x * (∑ β ∈ blockedAt G v ω, (cavityQ r x) ^ (β.length - ω.length + 1) +
            ∑ ω' ∈ pathTreeChildren G v ω,
              ∑ β ∈ subtreeBlocked G v ω', (cavityQ r x) ^ (β.length - ω.length + 1)) := by
          linarith [hstep1, hih_sum, hblk_sum]
      _ = cavityH r x * ∑ β ∈ subtreeBlocked G v ω, (cavityQ r x) ^ (β.length - ω.length + 1) := by
          rw [subtreeBlocked_eq_union, Finset.sum_union (disjoint_blockedAt_biUnion G v ω),
            Finset.sum_biUnion (pairwiseDisjoint_subtreeBlocked G v ω)]

/-- Root-defect cavity estimate: for an `r`-regular graph `G` (`3 ≤ r`) and
`x > 2√(2(r - 1))`, `0 ≤ g - g_v ≤ y * g^2 * ∑_{β ∈ \mathcal{B}_v} q^{\ell(\beta)}`. -/
theorem cavityG_sub_cavityRootG_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r) {x : ℝ}
    (hx : spectralDomainConst r < x) :
    0 ≤ cavityG r x - cavityRootG G v x ∧
      cavityG r x - cavityRootG G v x ≤
        cavityY r x * (cavityG r x) ^ 2 * ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ β.length := by
  classical
  obtain ⟨hgv_pos, hgv_le⟩ := cavityRootG_pos_le G v hr hreg hx
  have hg_pos := cavityG_pos hr hx; have hq_pos := cavityQ_pos hr hx
  refine ⟨sub_nonneg.mpr hgv_le, ?_⟩
  have hden_std : (cavityG r x)⁻¹ = x - 2 * (r : ℝ) * cavityH r x := by
    conv_lhs => rw [cavityG_eq_inv hr hx, one_div, inv_inv]
  have hden_v_eq : (cavityRootG G v x)⁻¹ =
      x - 2 * ∑ ω₁ ∈ pathTreeChildren G v (PathTreeVertex.root G v), cavityPathH G v x ω₁ := by
    rw [cavityRootG_eq, one_div, inv_inv]
  have hroot_id : cavityG r x - cavityRootG G v x =
      2 * cavityG r x * cavityRootG G v x *
        ∑ ω₁ ∈ pathTreeChildren G v (PathTreeVertex.root G v),
          (cavityH r x - cavityPathH G v x ω₁) := by
    have hcard : ((pathTreeChildren G v (PathTreeVertex.root G v)).card : ℝ) = r := by
      rw [card_pathTreeChildren_root, hreg.degree_eq v]
    rw [sub_eq_mul_mul_inv_sub hg_pos.ne' hgv_pos.ne', hden_v_eq, hden_std,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hsum_root : ∑ ω₁ ∈ pathTreeChildren G v (PathTreeVertex.root G v),
        (cavityH r x - cavityPathH G v x ω₁) ≤
      cavityH r x * ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ (β.length - 1) := by
    have hpart : blockedSeqs G v =
        (pathTreeChildren G v (PathTreeVertex.root G v)).biUnion (subtreeBlocked G v) := by
      rw [← subtreeBlocked_root_eq, subtreeBlocked_eq_union, blockedAt_root_eq_empty,
        Finset.empty_union]
    calc ∑ ω₁ ∈ pathTreeChildren G v (PathTreeVertex.root G v),
            (cavityH r x - cavityPathH G v x ω₁)
        ≤ ∑ ω₁ ∈ pathTreeChildren G v (PathTreeVertex.root G v),
            cavityH r x *
              ∑ β ∈ subtreeBlocked G v ω₁, (cavityQ r x) ^ (β.length - ω₁.length + 1) :=
          Finset.sum_le_sum fun ω₁ hω₁ ↦ cavityH_sub_cavityPathH_le_aux _ G hr hreg hx ω₁
            (ne_root_of_mem_pathTreeChildren hω₁) rfl
      _ = cavityH r x * ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ (β.length - 1) := by
          rw [hpart, Finset.sum_biUnion (pairwiseDisjoint_subtreeBlocked G v _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω₁ hω₁ ↦ (congrArg _ <| Finset.sum_congr rfl fun β _ ↦ ?_)
          have hlen₁ : ω₁.length = 2 := by
            rw [length_eq_succ_of_mem_pathTreeChildren hω₁, PathTreeVertex.length_root]
          have := β.three_le_length; rw [hlen₁, show β.length - 2 + 1 = β.length - 1 by omega]
  have hsum_nn : 0 ≤ ∑ ω₁ ∈ pathTreeChildren G v (PathTreeVertex.root G v),
      (cavityH r x - cavityPathH G v x ω₁) := Finset.sum_nonneg fun ω₁ hω₁ ↦
    sub_nonneg.mpr (cavityPathH_pos_le G hr hreg hx (ne_root_of_mem_pathTreeChildren hω₁)).2
  have h2g : 2 * cavityG r x * cavityRootG G v x ≤ 2 * (cavityG r x) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgv_le (by positivity : 0 ≤ 2 * cavityG r x); linarith
  have hq_shift : cavityQ r x * ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ (β.length - 1) =
      ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ β.length := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    have := β.three_le_length; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  calc cavityG r x - cavityRootG G v x
      ≤ 2 * (cavityG r x) ^ 2 *
          (cavityH r x * ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ (β.length - 1)) :=
        (hroot_id ▸ mul_le_mul_of_nonneg_right h2g hsum_nn).trans
          (mul_le_mul_of_nonneg_left hsum_root (by positivity))
    _ = cavityY r x * (cavityG r x) ^ 2 * ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ β.length := by
        rw [← hq_shift, ← two_mul_cavityH_div_cavityQ hr hx]; field_simp [hq_pos.ne']

end BlockedSequences

end Papers.arxiv_2610_05722
