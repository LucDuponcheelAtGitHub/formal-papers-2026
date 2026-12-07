module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29597.EventMergeSweep

/-!
# Exactness of Value-Axis Event Merge Composition Under Hypothesis `(H)`

Proofs of Theorem 3.2 (`theorem:merge`): under domain hypothesis `(H)` (`MeetsDomainHyp f g`),
the value-axis event merge `composeChain βf βg` returns `[]` if and only if `f.comp g = emptyPFun`,
and otherwise returns a valid breakpoint chain representing `f.comp g` with at most
`βf.length + βg.length` breakpoints in at most `βf.length + βg.length` sweep events, together with
its jump-free continuous specialization, for Florian Rascoussier, Romain Billot, Lina Fahed, and
Christine Solnon, *KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing
Problem with Time Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- `composeChain_eq_nil_iff_dom_comp_eq_empty`, `composeChain_eq_nil_iff`,
  `composeChain_eq_nil_iff_domUpper_lt`: exact empty-composition characterizations under `(H)`.
- `selectedFun_composeChain`, `representsChain_composeChain`: `composeChain βf βg` selects
  `(selectedFun βf).comp (selectedFun βg)` for any representing breakpoint chains under `(H)`.
- `exact_composition_of_representsChain`: combined exactness, emptiness, breakpoint-count, and
  event-count theorem (Theorem 3.2).
- `representsChain_and_hasNoVerticalRun_composeChain`: jump-free continuous specialization under
  `(H)`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `theorem:merge` (`subsec:taxonomy`, proof in `app:taxonomy-proofs`):
    `composeChain_eq_nil_iff_dom_comp_eq_empty`, `selectedFun_composeChain`,
    `representsChain_composeChain`, `composeChain_eq_nil_iff`,
    `composeChain_eq_nil_iff_domUpper_lt`, `exact_composition_of_representsChain`.
  - `prop:continuous` (part (i), `app:taxonomy-proofs`):
    `representsChain_and_hasNoVerticalRun_composeChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29597

/-! ### 3. Exactness of `composeChain` Under Domain Hypothesis `(H)` -/

private lemma linearInterp_ordinateInterp {p q : ℝ × ℝ} (hfst : p.1 ≠ q.1) (hsnd : p.2 ≠ q.2)
    (v : ℝ) : linearInterp p q (ordinateInterp p q v) = v := by
  rw [linearInterp_def, ordinateInterp_def]
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.2 hfst.symm
  have h2 : q.2 - p.2 ≠ 0 := sub_ne_zero.2 hsnd.symm
  field_simp; ring

private lemma ordinateInterp_linearInterp {p q : ℝ × ℝ} (hfst : p.1 ≠ q.1) (hsnd : p.2 ≠ q.2)
    (t : ℝ) : ordinateInterp p q (linearInterp p q t) = t := by
  rw [ordinateInterp_def, linearInterp_def]
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.2 hfst.symm
  have h2 : q.2 - p.2 ≠ 0 := sub_ne_zero.2 hsnd.symm
  field_simp; ring

private lemma linearInterp_mono {p q : ℝ × ℝ} (hfst : p.1 < q.1) (hsnd : p.2 ≤ q.2)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) : linearInterp p q t₁ ≤ linearInterp p q t₂ := by
  rw [linearInterp_def, linearInterp_def]
  have hpos : 0 < q.1 - p.1 := sub_pos.2 hfst
  have : (t₁ - p.1) / (q.1 - p.1) ≤ (t₂ - p.1) / (q.1 - p.1) :=
    div_le_div_of_nonneg_right (sub_le_sub_right ht _) hpos.le
  nlinarith [sub_nonneg.2 hsnd]

private lemma linearInterp_strictMono {p q : ℝ × ℝ} (hfst : p.1 < q.1) (hsnd : p.2 < q.2)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) : linearInterp p q t₁ < linearInterp p q t₂ := by
  rw [linearInterp_def, linearInterp_def]
  have hpos : 0 < q.1 - p.1 := sub_pos.2 hfst
  have : (t₁ - p.1) / (q.1 - p.1) < (t₂ - p.1) / (q.1 - p.1) :=
    div_lt_div_of_pos_right (sub_lt_sub_right ht _) hpos
  nlinarith [sub_pos.2 hsnd]

private lemma ordinateInterp_strictMono {p q : ℝ × ℝ} (hfst : p.1 < q.1) (hsnd : p.2 < q.2)
    {v₁ v₂ : ℝ} (hv : v₁ < v₂) : ordinateInterp p q v₁ < ordinateInterp p q v₂ := by
  rw [ordinateInterp_def, ordinateInterp_def]
  have hpos : 0 < q.2 - p.2 := sub_pos.2 hsnd
  have : (v₁ - p.2) / (q.2 - p.2) < (v₂ - p.2) / (q.2 - p.2) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hv _) hpos
  nlinarith [sub_pos.2 hfst]

private lemma ordinateInterp_self_right {p q : ℝ × ℝ} (hsnd : p.2 ≠ q.2) :
    ordinateInterp p q q.2 = q.1 := by
  rw [ordinateInterp_def, div_self (sub_ne_zero.2 hsnd.symm), one_mul, add_sub_cancel]

private lemma linearInterp_comp_linearInterp (pf qf pg qg : ℝ × ℝ) {t₀ t₁ : ℝ} (hne : t₀ ≠ t₁)
    (t : ℝ) :
    linearInterp pf qf (linearInterp pg qg t) =
      linearInterp (t₀, linearInterp pf qf (linearInterp pg qg t₀))
        (t₁, linearInterp pf qf (linearInterp pg qg t₁)) t := by
  simp only [linearInterp_def]
  have hdt : t₁ - t₀ ≠ 0 := sub_ne_zero.2 hne.symm
  field_simp; ring

private lemma list_split_pair {α : Type*} (l : List α) {k : ℕ} (hk : k + 1 < l.length) :
    l = l.take k ++ (l[k]'(Nat.lt_of_succ_lt hk)) :: (l[k + 1]'hk) :: l.drop (k + 2) := by
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hk),
    List.drop_eq_getElem_cons hk]

private lemma evalTotal_selectedFun_Ioc {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {k : ℕ} (hk : k + 1 < β.length) (hlt : (β[k]'(Nat.lt_of_succ_lt hk)).1 < (β[k + 1]'hk).1)
    {t : ℝ} (ht : t ∈ Set.Ioc (β[k]'(Nat.lt_of_succ_lt hk)).1 (β[k + 1]'hk).1) :
    evalTotal (selectedFun β) t =
      linearInterp (β[k]'(Nat.lt_of_succ_lt hk)) (β[k + 1]'hk) t := by
  have hsplit := list_split_pair β hk
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hsplit' : β = (β.take k ++ [β[k]'(Nat.lt_of_succ_lt hk)]) ++
        (β[k + 1]'hk) :: β.drop (k + 2) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsplit
    rw [evalTotal_selectedFun_at_first hβ hsplit' ?_, linearInterp_self_right hlt.ne]
    intro r hr
    rcases List.mem_append.1 hr with htake | hsing
    · obtain ⟨m, hm_take, hr_eq⟩ := List.getElem_of_mem htake
      have hm_lt : m < k := by simp only [List.length_take] at hm_take; omega
      have hmr : β[m]'(by omega) = r := by simpa [List.getElem_take] using hr_eq
      rw [← hmr]
      exact (pairwise_getElem_le_of_chain hβ (by omega) (Nat.lt_of_succ_lt hk) hm_lt.le).1.trans_lt
        hlt
    · rw [List.mem_singleton.1 hsing]; exact hlt
  · exact evalTotal_selectedFun_between hβ hsplit ⟨ht.1, ht_lt⟩


private lemma exists_piece_of_gt_head {β : List (ℝ × ℝ)} (hne : β ≠ [])
    {t : ℝ} (ht : t ∈ Set.Ioc (β.head hne).1 (β.getLast hne).1) :
    ∃ (k : ℕ) (hk : k + 1 < β.length),
      (β[k]'(Nat.lt_of_succ_lt hk)).1 < t ∧ t ≤ (β[k + 1]'hk).1 := by
  obtain ⟨k, hk, hP, hnP⟩ := exists_enclosing_piece_of_prop (P := fun p ↦ p.1 < t)
    hne ht.1 (not_lt.2 ht.2)
  exact ⟨k, hk, hP, not_lt.1 hnP⟩

private lemma piece_index_eq_of_fst {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {k₁ k₂ : ℕ} (hk₁ : k₁ + 1 < β.length) (hk₂ : k₂ + 1 < β.length) {t : ℝ}
    (h1 : (β[k₁]'(Nat.lt_of_succ_lt hk₁)).1 ≤ t ∧ t < (β[k₁ + 1]'hk₁).1)
    (h2 : (β[k₂]'(Nat.lt_of_succ_lt hk₂)).1 < t ∧ t < (β[k₂ + 1]'hk₂).1) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(pairwise_getElem_le_of_chain hβ hk₁ (Nat.lt_of_succ_lt hk₂) hlt).1]
  · linarith [(pairwise_getElem_le_of_chain hβ hk₂ (Nat.lt_of_succ_lt hk₁)
      (Nat.succ_le_of_lt hgt)).1]

private lemma piece_index_eq_of_snd {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {k₁ k₂ : ℕ} (hk₁ : k₁ + 1 < β.length) (hk₂ : k₂ + 1 < β.length) {v : ℝ}
    (h1 : (β[k₁]'(Nat.lt_of_succ_lt hk₁)).2 < v ∧ v < (β[k₁ + 1]'hk₁).2)
    (h2 : (β[k₂]'(Nat.lt_of_succ_lt hk₂)).2 ≤ v ∧ v ≤ (β[k₂ + 1]'hk₂).2) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(pairwise_getElem_le_of_chain hβ hk₁ (Nat.lt_of_succ_lt hk₂) hlt).2]
  · have h2le : k₂ + 1 ≤ k₁ := Nat.succ_le_of_lt hgt
    have hle := (pairwise_getElem_le_of_chain hβ hk₂ (Nat.lt_of_succ_lt hk₁) h2le).2
    linarith


private lemma monotoneOn_selectedFun {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    MonotoneOn (evalTotal (selectedFun β)) (selectedFun β).Dom := by
  rcases eq_or_ne β [] with rfl | hne
  · simp [MonotoneOn]
  rw [dom_selectedFun_of_ne_nil hne]
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  obtain ⟨k₂, hk₂, hk₂_lt, hk₂_le⟩ := exists_piece_of_gt_head hne ⟨ht₁.1.trans_lt hlt, ht₂.2⟩
  have h_k₂_ord := (pairwise_getElem_le_of_chain hβ (Nat.lt_of_succ_lt hk₂) hk₂ (Nat.le_succ _)).2
  have hv₂ := evalTotal_selectedFun_Ioc hβ hk₂ (hk₂_lt.trans_le hk₂_le) ⟨hk₂_lt, hk₂_le⟩
  have hv₂_ge : (β[k₂]'(Nat.lt_of_succ_lt hk₂)).2 ≤ evalTotal (selectedFun β) t₂ := by
    rw [hv₂, ← linearInterp_self_left (β[k₂]'(Nat.lt_of_succ_lt hk₂)) (β[k₂ + 1]'hk₂)]
    exact linearInterp_mono (hk₂_lt.trans_le hk₂_le) h_k₂_ord hk₂_lt.le
  rcases eq_or_lt_of_le ht₁.1 with h1_eq | h1_gt
  · rw [← h1_eq, evalTotal_selectedFun_head hβ hne, List.head_eq_getElem_zero hne]
    exact (pairwise_getElem_le_of_chain hβ _ _ (Nat.zero_le k₂)).2.trans hv₂_ge
  · obtain ⟨k₁, hk₁, hk₁_lt, hk₁_le⟩ := exists_piece_of_gt_head hne ⟨h1_gt, ht₁.2⟩
    have h_k₁_ord := (pairwise_getElem_le_of_chain hβ (Nat.lt_of_succ_lt hk₁) hk₁ (Nat.le_succ _)).2
    have hv₁ := evalTotal_selectedFun_Ioc hβ hk₁ (hk₁_lt.trans_le hk₁_le) ⟨hk₁_lt, hk₁_le⟩
    have hk₁_le_k₂ : k₁ ≤ k₂ := not_lt.1 fun hk₂₁ ↦ by
      linarith [(pairwise_getElem_le_of_chain hβ hk₂ (Nat.lt_of_succ_lt hk₁) hk₂₁).1]
    rcases eq_or_lt_of_le hk₁_le_k₂ with rfl | hk_lt_k
    · rw [hv₁, hv₂]; exact linearInterp_mono (hk₁_lt.trans_le hk₁_le) h_k₁_ord hlt.le
    · have hv₁_le : evalTotal (selectedFun β) t₁ ≤ (β[k₁ + 1]'hk₁).2 := by
        rw [hv₁, ← linearInterp_self_right (hk₁_lt.trans_le hk₁_le).ne]
        exact linearInterp_mono (hk₁_lt.trans_le hk₁_le) h_k₁_ord hk₁_le
      exact hv₁_le.trans
        ((pairwise_getElem_le_of_chain hβ hk₁ (Nat.lt_of_succ_lt hk₂) hk_lt_k).2.trans hv₂_ge)

private lemma selectedFun_eq_of_chain_conditions {β : List (ℝ × ℝ)} {h : ℝ →. ℝ} {a u : ℝ}
    (hβ : IsBreakpointChain β) (hne : β ≠ []) (hdom : h.Dom = Set.Icc a u)
    (hpts_dom : ∀ pt ∈ β, pt.1 ∈ Set.Icc a u)
    (ha_mem : ∃ yₐ, (a, yₐ) ∈ β) (hu_mem : ∃ yᵤ, (u, yᵤ) ∈ β)
    (hmin_ord : ∀ t, (∃ y, (t, y) ∈ β) →
      (t, evalTotal h t) ∈ β ∧ ∀ y, (t, y) ∈ β → evalTotal h t ≤ y)
    (hgap : ∀ p q : ℝ × ℝ, p ∈ β → q ∈ β → p.1 < q.1 →
      (∀ y, (p.1, y) ∈ β → y ≤ p.2) → q.2 = evalTotal h q.1 →
      (∀ r ∈ β, ¬ (p.1 < r.1 ∧ r.1 < q.1)) →
      ∀ t ∈ Set.Ioo p.1 q.1, evalTotal h t = linearInterp p q t) :
    selectedFun β = h := by
  obtain ⟨yₐ, hyₐ⟩ := ha_mem; obtain ⟨yᵤ, hyᵤ⟩ := hu_mem
  have hhead : (β.head hne).1 = a := le_antisymm (hβ.fst_mem_Icc hne hyₐ).1
    (hpts_dom _ (List.head_mem hne)).1
  have hlast : (β.getLast hne).1 = u := le_antisymm (hpts_dom _ (List.getLast_mem hne)).2
    (hβ.fst_mem_Icc hne hyᵤ).2
  have hdom_sel : (selectedFun β).Dom = Set.Icc a u := by
    rw [dom_selectedFun_of_ne_nil hne, hhead, hlast]
  have hat_abs : ∀ t, (∃ y, (t, y) ∈ β) → evalTotal (selectedFun β) t = evalTotal h t := by
    intro t ⟨y, hty⟩
    obtain ⟨m, hm, hmfst, hmeval, _, hm_first⟩ := exists_first_idx_at_abscissa hβ hty
    obtain ⟨hmem_h, hle_all⟩ := hmin_ord t ⟨y, hty⟩
    obtain ⟨n, hn, hn_eq⟩ := List.getElem_of_mem hmem_h
    have hm_in_t : (t, (β[m]'hm).2) ∈ β := by
      have : (t, (β[m]'hm).2) = β[m]'hm := Prod.ext hmfst.symm rfl
      rw [this]; exact List.getElem_mem hm
    have hnf : (β[n]'hn).1 = t := congrArg Prod.fst hn_eq
    have hle₁ := (pairwise_getElem_le_of_chain hβ hm hn (hm_first n hn hnf)).2
    rw [hmeval]
    exact le_antisymm (hle₁.trans (congrArg Prod.snd hn_eq).le) (hle_all _ hm_in_t)
  refine ext_dom_evalTotal.2 ⟨hdom_sel.trans hdom.symm, fun t ht ↦ ?_⟩
  rw [hdom_sel] at ht
  by_cases hex : ∃ y, (t, y) ∈ β
  · exact hat_abs t hex
  · have hta := lt_of_le_of_ne ht.1 fun heq ↦ hex ⟨yₐ, heq ▸ hyₐ⟩
    have htu := lt_of_le_of_ne ht.2 fun heq ↦ hex ⟨yᵤ, heq.symm ▸ hyᵤ⟩
    obtain ⟨k, hk, hk_lt, hk_le⟩ := exists_piece_of_gt_head hne ⟨hhead ▸ hta, hlast ▸ htu.le⟩
    have hk_gt := lt_of_le_of_ne hk_le fun heq ↦ hex ⟨(β[k + 1]'hk).2, by simp [heq]⟩
    set p := β[k]'(Nat.lt_of_succ_lt hk); set q := β[k + 1]'hk
    rw [evalTotal_selectedFun_between hβ (list_split_pair β hk) ⟨hk_lt, hk_gt⟩]
    symm
    refine hgap p q (List.getElem_mem _) (List.getElem_mem _) (hk_lt.trans hk_gt)
      (fun y hy ↦ ?_) ?_ (fun r hr ⟨hr₁, hr₂⟩ ↦ ?_) t ⟨hk_lt, hk_gt⟩
    · obtain ⟨m, hm, hpt⟩ := List.getElem_of_mem hy
      have hp1 : (β[m]'hm).1 = (p.1, y).1 := congrArg Prod.fst hpt
      have hmk : m ≤ k := not_lt.1 fun hgt ↦ by
        linarith [(pairwise_getElem_le_of_chain hβ hk hm hgt).1]
      have hy_eq : (β[m]'hm).2 = y := congrArg Prod.snd hpt
      rw [← hy_eq]
      exact (pairwise_getElem_le_of_chain hβ hm (Nat.lt_of_succ_lt hk) hmk).2
    · have h0 := evalTotal_selectedFun_Ioc hβ hk (hk_lt.trans hk_gt) ⟨hk_lt.trans hk_gt, le_rfl⟩
      rw [linearInterp_self_right (hk_lt.trans hk_gt).ne] at h0
      exact h0.symm.trans (hat_abs q.1 ⟨q.2, List.getElem_mem hk⟩)
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
      rcases le_or_gt m k with hmk | hgt
      · linarith [(pairwise_getElem_le_of_chain hβ hm (Nat.lt_of_succ_lt hk) hmk).1]
      · linarith [(pairwise_getElem_le_of_chain hβ hk hm hgt).1]


private lemma eventStepSpec_ys_props {βf βg : List (ℝ × ℝ)} (hβf : IsBreakpointChain βf)
    {lo hi : ℝ} {e : MergeEvent} (he : EventStepSpec βf βg lo hi e) :
    e.ys.head he.2.2.1 = evalTotal (selectedFun βf) e.ev ∧
      (∀ y ∈ e.ys, evalTotal (selectedFun βf) e.ev ≤ y ∧ y ≤ e.ys.getLast he.2.2.1) ∧
      (∀ (kf : ℕ) (hkf : kf + 1 < βf.length),
        (βf[kf]'(Nat.lt_of_succ_lt hkf)).1 ≤ e.ev → e.ev < (βf[kf + 1]'hkf).1 →
        e.ys.getLast he.2.2.1 =
          linearInterp (βf[kf]'(Nat.lt_of_succ_lt hkf)) (βf[kf + 1]'hkf) e.ev) := by
  obtain ⟨_, _, hys_ne, _, hf_b, _⟩ := he
  rcases hf_b with ⟨_, k, hk, hlt₁, hlt₂, hys⟩ | ⟨i, i', hi', hilt, heq_iff, hys⟩
  · have heval := evalTotal_selectedFun_between hβf (list_split_pair βf hk) ⟨hlt₁, hlt₂⟩
    refine ⟨by simp [hys, heval], fun y hy ↦ by
      rw [hys, List.mem_singleton] at hy; subst hy; simp [hys, heval],
      fun kf hkf hle_kf hlt_kf ↦ ?_⟩
    have hk_eq := piece_index_eq_of_fst hβf hkf hk ⟨hle_kf, hlt_kf⟩ ⟨hlt₁, hlt₂⟩
    subst hk_eq; simp [hys]
  · have hi_lt : i < βf.length := lt_of_lt_of_le hilt hi'
    have hhead : e.ys.head hys_ne = (βf[i]'hi_lt).2 := by
      rw [List.head_eq_getElem_zero hys_ne]; simp [hys]
    have hlast : e.ys.getLast hys_ne = (βf[i' - 1]'(by omega)).2 := by
      rw [List.getLast_eq_getElem]; simp only [hys, List.length_ofFn, List.getElem_ofFn]
      congr 1; congr 1; omega
    have heval : evalTotal (selectedFun βf) e.ev = (βf[i]'hi_lt).2 := by
      have hfst_i : (βf[i]'hi_lt).1 = e.ev := (heq_iff i hi_lt).2 ⟨le_rfl, hilt⟩
      have hsplit : βf = βf.take i ++ (βf[i]'hi_lt) :: βf.drop (i + 1) := by
        conv_lhs => rw [← List.take_append_drop i βf, List.drop_eq_getElem_cons hi_lt]
      rw [← hfst_i]
      refine evalTotal_selectedFun_at_first hβf hsplit fun r hr ↦ ?_
      obtain ⟨m, hm_take, hr_eq⟩ := List.getElem_of_mem hr
      have hmi : m < i := by simp only [List.length_take] at hm_take; omega
      have hmr : (βf[m]'(by omega)) = r := by simpa [List.getElem_take] using hr_eq
      rw [← hmr]
      exact lt_of_le_of_ne (pairwise_getElem_le_of_chain hβf (by omega) hi_lt hmi.le).1
        fun heq_m ↦ by have := (heq_iff m (by omega)).1 (heq_m.trans hfst_i); omega
    refine ⟨hhead.trans heval.symm, fun y hy ↦ ?_, fun kf hkf hle_kf hlt_kf ↦ ?_⟩
    · rw [hys, List.mem_ofFn] at hy; obtain ⟨r, rfl⟩ := hy; rw [heval, hlast]
      exact ⟨(pairwise_getElem_le_of_chain hβf hi_lt (by omega) (by omega)).2,
        (pairwise_getElem_le_of_chain hβf (by omega) (by omega) (by omega)).2⟩
    · have hfst_last : (βf[i' - 1]'(by omega)).1 = e.ev :=
        (heq_iff (i' - 1) (by omega)).2 ⟨by omega, by omega⟩
      have hfst_i : (βf[i]'hi_lt).1 = e.ev := (heq_iff i hi_lt).2 ⟨le_rfl, hilt⟩
      have hkf_ge : i ≤ kf := not_lt.1 fun hlt_i ↦ by
        have hle1 := (pairwise_getElem_le_of_chain hβf hkf hi_lt hlt_i).1
        linarith
      have hkf_le : kf ≤ i' - 1 := not_lt.1 fun hlt_last ↦ by
        have hlt_kf' : i' - 1 + 1 ≤ kf := hlt_last
        have heq_m := (heq_iff (i' - 1) (by omega)).2 ⟨by omega, by omega⟩
        have hle1 := (pairwise_getElem_le_of_chain hβf (by omega) (Nat.lt_of_succ_lt hkf)
          (by omega : i' - 1 ≤ kf)).1
        have hkf_eq_ev : (βf[kf]'(Nat.lt_of_succ_lt hkf)).1 = e.ev :=
          le_antisymm hle_kf (heq_m ▸ hle1)
        have := (heq_iff kf (Nat.lt_of_succ_lt hkf)).1 hkf_eq_ev
        omega
      have hkf_eq : kf = i' - 1 := le_antisymm hkf_le (not_lt.1 fun hlt_last ↦ by
        have h1 := (heq_iff (kf + 1) hkf).2 ⟨by omega, by omega⟩
        linarith)
      subst hkf_eq
      rw [hlast, linearInterp_def, hfst_last]; ring

private lemma eventStepSpec_ts_props {βf βg : List (ℝ × ℝ)} (hβg : IsBreakpointChain βg)
    (hg_ne : βg ≠ []) {lo hi : ℝ} {e : MergeEvent} (he : EventStepSpec βf βg lo hi e)
    {t : ℝ} (ht : t ∈ e.ts) :
    t ∈ Set.Icc (βg.head hg_ne).1 (βg.getLast hg_ne).1 ∧ evalTotal (selectedFun βg) t ≤ e.ev ∧
      ((∃ q ∈ βg, q.1 = t) ∨ ∃ (k : ℕ) (hk : k + 1 < βg.length),
        (βg[k]'(Nat.lt_of_succ_lt hk)).1 < t ∧ t < (βg[k + 1]'hk).1 ∧
        (βg[k]'(Nat.lt_of_succ_lt hk)).2 < e.ev ∧ e.ev < (βg[k + 1]'hk).2 ∧
        t = ordinateInterp (βg[k]'(Nat.lt_of_succ_lt hk)) (βg[k + 1]'hk) e.ev ∧
        evalTotal (selectedFun βg) t = e.ev) := by
  obtain ⟨_, _, _, _, _, hg_b⟩ := he
  rcases hg_b with ⟨_, k, hk, hlt₁, hlt₂, hts⟩ | ⟨j, _, hj', _, heq_iff, hts⟩
  · rw [hts, List.mem_singleton] at ht; subst ht
    set p := βg[k]'(Nat.lt_of_succ_lt hk); set q := βg[k + 1]'hk
    rcases eq_or_lt_of_le (pairwise_getElem_le_of_chain hβg (Nat.lt_of_succ_lt hk) hk
        (Nat.le_succ _)).1 with hfst_eq | hfst_lt
    · have hord : ordinateInterp p q e.ev = p.1 := by rw [ordinateInterp_def, hfst_eq]; ring
      rw [hord]
      obtain ⟨_, _, _, hmeval, hm_le, _⟩ :=
        exists_first_idx_at_abscissa hβg (List.getElem_mem (Nat.lt_of_succ_lt hk))
      exact ⟨hβg.fst_mem_Icc hg_ne (List.getElem_mem (Nat.lt_of_succ_lt hk)),
        hmeval ▸ hm_le.trans hlt₁.le, Or.inl ⟨p, List.getElem_mem (Nat.lt_of_succ_lt hk), rfl⟩⟩
    · have ht_gt : p.1 < ordinateInterp p q e.ev := by
        have h0 := ordinateInterp_strictMono hfst_lt (hlt₁.trans hlt₂) hlt₁
        rwa [ordinateInterp_self_left] at h0
      have ht_lt : ordinateInterp p q e.ev < q.1 := by
        have h0 := ordinateInterp_strictMono hfst_lt (hlt₁.trans hlt₂) hlt₂
        rwa [ordinateInterp_self_right (hlt₁.trans hlt₂).ne] at h0
      have heval : evalTotal (selectedFun βg) (ordinateInterp p q e.ev) = e.ev := by
        rw [evalTotal_selectedFun_between hβg (list_split_pair βg hk) ⟨ht_gt, ht_lt⟩,
          linearInterp_ordinateInterp hfst_lt.ne (hlt₁.trans hlt₂).ne]
      have hp_dom := hβg.fst_mem_Icc hg_ne (List.getElem_mem (Nat.lt_of_succ_lt hk))
      have hq_dom := hβg.fst_mem_Icc hg_ne (List.getElem_mem hk)
      exact ⟨⟨hp_dom.1.trans ht_gt.le, ht_lt.le.trans hq_dom.2⟩, heval.le,
        Or.inr ⟨k, hk, ht_gt, ht_lt, hlt₁, hlt₂, rfl, heval⟩⟩
  · rw [hts, List.mem_ofFn] at ht; obtain ⟨r, rfl⟩ := ht
    have hn : j + r.val < βg.length := by omega
    have hsnd : (βg[j + r.val]'hn).2 = e.ev := (heq_iff (j + r.val) hn).2 ⟨by omega, by omega⟩
    obtain ⟨_, _, _, hmeval, hm_le, _⟩ := exists_first_idx_at_abscissa hβg (List.getElem_mem hn)
    exact ⟨hβg.fst_mem_Icc hg_ne (List.getElem_mem hn),
      hmeval ▸ hm_le.trans hsnd.le, Or.inl ⟨βg[j + r.val]'hn, List.getElem_mem hn, rfl⟩⟩

private lemma lo_eq_and_empty_iff_of_meetsDomainHyp {βf βg : List (ℝ × ℝ)}
    (hβf : IsBreakpointChain βf) (hf_ne : βf ≠ [])
    (hβg : IsBreakpointChain βg) (hg_ne : βg ≠ [])
    (hH : MeetsDomainHyp (selectedFun βf) (selectedFun βg)) :
    let f := selectedFun βf; let g := selectedFun βg
    let lo := max (βf.head hf_ne).1 (βg.head hg_ne).2
    let hi := min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2
    lo = (βg.head hg_ne).2 ∧ (βg.head hg_ne).2 = evalTotal g (βg.head hg_ne).1 ∧
      (hi < lo ↔ (βf.getLast hf_ne).1 < evalTotal g (βg.head hg_ne).1) ∧
      (hi < lo ↔ (f.comp g).Dom = ∅) := by
  set f := selectedFun βf; set g := selectedFun βg
  have hdf := dom_selectedFun_of_ne_nil hf_ne; have hdg := dom_selectedFun_of_ne_nil hg_ne
  have haf_le_uf := (hβf.fst_mem_Icc hf_ne (List.head_mem hf_ne)).2
  have hag_le_ug := (hβg.fst_mem_Icc hg_ne (List.head_mem hg_ne)).2
  have hH' := hH ⟨_, hdf ▸ Set.left_mem_Icc.2 haf_le_uf⟩ ⟨_, hdg ▸ Set.left_mem_Icc.2 hag_le_ug⟩
  rw [domLower_of_dom_eq_Icc haf_le_uf hdf, domLower_of_dom_eq_Icc hag_le_ug hdg] at hH'
  have hg0 : evalTotal g (βg.head hg_ne).1 = (βg.head hg_ne).2 :=
    evalTotal_selectedFun_head hβg hg_ne
  have hlo : max (βf.head hf_ne).1 (βg.head hg_ne).2 = (βg.head hg_ne).2 :=
    max_eq_right (hg0 ▸ hH')
  have hhead_le_last_g : (βg.head hg_ne).2 ≤ (βg.getLast hg_ne).2 := by
    rw [List.head_eq_getElem_zero hg_ne, List.getLast_eq_getElem hg_ne]
    exact (pairwise_getElem_le_of_chain hβg _ _ (Nat.zero_le _)).2
  have hlt_iff : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 <
      max (βf.head hf_ne).1 (βg.head hg_ne).2 ↔
      (βf.getLast hf_ne).1 < evalTotal g (βg.head hg_ne).1 := by
    rw [hlo, hg0, min_lt_iff]
    exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h' (not_lt_of_ge hhead_le_last_g), Or.inl⟩
  refine ⟨hlo, hg0.symm, hlt_iff, hlt_iff.trans ⟨fun hgt ↦ ?_, fun hempty ↦ ?_⟩⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro t ht; rw [dom_comp_eq, hdg, hdf] at ht
    linarith [monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug)
      (hdg ▸ ht.1) ht.1.1, ht.2.2]
  · by_contra hle; push Not at hle
    have hmem : (βg.head hg_ne).1 ∈ (f.comp g).Dom := by
      rw [dom_comp_eq, hdg, hdf]; exact ⟨Set.left_mem_Icc.2 hag_le_ug, hH', hle⟩
    rw [hempty] at hmem; exact hmem


private lemma emit_at_g_idx {βf βg : List (ℝ × ℝ)}
    (hβf : IsBreakpointChain βf) (hf_ne : βf ≠ [])
    (hβg : IsBreakpointChain βg) (hg_ne : βg ≠ [])
    (hle : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤
      min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2)
    (n : ℕ) (hn : n < βg.length)
    (hv : (βg[n]'hn).2 ∈ Set.Icc (max (βf.head hf_ne).1 (βg.head hg_ne).2)
      (min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2)) :
    ∃ e ∈ composeEvents βf βg, e.ev = (βg[n]'hn).2 ∧
      ((βg[n]'hn).1, evalTotal (selectedFun βf) (βg[n]'hn).2) ∈ composeChain βf βg := by
  obtain ⟨hspec, _, hhit⟩ := composeEvents_spec hf_ne hg_ne
    (hβf.pairwise_le.imp fun h ↦ h.1) (hβg.pairwise_le.imp fun h ↦ h.2) hle
  obtain ⟨e, he, hev⟩ := hhit (βg[n]'hn).2 hv (Or.inr ⟨βg[n]'hn, List.getElem_mem hn, rfl⟩)
  obtain ⟨_, _, hys_ne, hts_ne, _, hg_b⟩ := hspec e he
  rcases hg_b with ⟨hno_ev, _, _, _, _, _⟩ | ⟨j₀, _, _, _, heq_iff, hts⟩
  · exact absurd hev.symm (hno_ev _ (List.getElem_mem hn))
  · obtain ⟨hjn, _⟩ := (heq_iff n hn).1 hev.symm
    have ht_mem : (βg[n]'hn).1 ∈ e.ts := by
      rw [hts, List.mem_ofFn]; refine ⟨⟨n - j₀, by omega⟩, ?_⟩; dsimp only; congr 1; congr 1; omega
    have hhead_y := (eventStepSpec_ys_props hβf (hspec e he)).1
    refine ⟨e, he, hev, ?_⟩
    rw [← hev, ← hhead_y]
    exact (mem_composeChain_iff_exists_event βf βg _).2
      ⟨e, he, mem_rawPoints_head hys_ne hts_ne ht_mem⟩

private lemma composeEvents_eq_of_ev_eq {βf βg : List (ℝ × ℝ)}
    (hf_ne : βf ≠ []) (hg_ne : βg ≠ [])
    (hβf : IsBreakpointChain βf) (hβg : IsBreakpointChain βg)
    (hle : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤
      min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2)
    {e₁ e₂ : MergeEvent} (he₁ : e₁ ∈ composeEvents βf βg) (he₂ : e₂ ∈ composeEvents βf βg)
    (hev : e₁.ev = e₂.ev) : e₁ = e₂ := by
  by_contra hne
  have hpw := List.pairwise_iff_getElem.1 (composeEvents_spec hf_ne hg_ne
    (hβf.pairwise_le.imp fun h ↦ h.1) (hβg.pairwise_le.imp fun h ↦ h.2) hle).2.1
  obtain ⟨i₁, hi₁, h1⟩ := List.getElem_of_mem he₁
  obtain ⟨i₂, hi₂, h2⟩ := List.getElem_of_mem he₂
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by rw [← h1, ← h2]; congr 1)
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · have := hpw i₁ i₂ hi₁ hi₂ hlt; rw [h1, h2] at this; linarith
  · have := hpw i₂ i₁ hi₂ hi₁ hgt; rw [h1, h2] at this; linarith

/-- Pure-chain empty characterization under `(H)`: `composeChain βf βg = []` if and only if the
pointwise composition `(selectedFun βf).comp (selectedFun βg)` has empty domain. -/
theorem composeChain_eq_nil_iff_dom_comp_eq_empty {βf βg : List (ℝ × ℝ)}
    (hβf : IsBreakpointChain βf) (hβg : IsBreakpointChain βg)
    (hH : MeetsDomainHyp (selectedFun βf) (selectedFun βg)) :
    composeChain βf βg = [] ↔ ((selectedFun βf).comp (selectedFun βg)).Dom = ∅ := by
  classical
  rcases eq_or_ne βf [] with rfl | hf_ne; · simp
  rcases eq_or_ne βg [] with rfl | hg_ne; · simp
  obtain ⟨hlo, _, _, hlt_iff_dom⟩ := lo_eq_and_empty_iff_of_meetsDomainHyp hβf hf_ne hβg hg_ne hH
  by_cases hlt : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 <
      max (βf.head hf_ne).1 (βg.head hg_ne).2
  · have hnil : composeChain βf βg = [] := by
      rw [composeChain_eq_foldl_composeEvents, composeEvents_eq_nil_of_lt hf_ne hg_ne hlt]; rfl
    exact ⟨fun _ ↦ hlt_iff_dom.1 hlt, fun _ ↦ hnil⟩
  · have hdom_ne : ((selectedFun βf).comp (selectedFun βg)).Dom ≠ ∅ :=
      fun he ↦ hlt (hlt_iff_dom.2 he)
    have h0 := List.length_pos_of_ne_nil hg_ne
    have h0_eq : βg[0]'h0 = βg.head hg_ne := (List.head_eq_getElem_zero hg_ne).symm
    have hv0_lo : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤ (βg[0]'h0).2 := by
      rw [h0_eq, hlo]
    have hv0_hi : (βg[0]'h0).2 ≤ min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 := by
      rw [h0_eq, ← hlo]; exact not_lt.1 hlt
    obtain ⟨_, _, _, hmem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne (not_lt.1 hlt) 0 h0 ⟨hv0_lo, hv0_hi⟩
    have hne_out : composeChain βf βg ≠ [] := fun hnil ↦ by simp [hnil] at hmem
    exact ⟨fun hnil ↦ absurd hnil hne_out, fun he ↦ absurd he hdom_ne⟩

private lemma exists_dom_comp_Icc_and_endpoints {βf βg : List (ℝ × ℝ)}
    (hβf : IsBreakpointChain βf) (hf_ne : βf ≠ [])
    (hβg : IsBreakpointChain βg) (hg_ne : βg ≠ [])
    (hH : MeetsDomainHyp (selectedFun βf) (selectedFun βg))
    (hle : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤
      min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2) :
    ∃ u_h : ℝ, ((selectedFun βf).comp (selectedFun βg)).Dom = Set.Icc (βg.head hg_ne).1 u_h ∧
      (∃ yₐ, ((βg.head hg_ne).1, yₐ) ∈ composeChain βf βg) ∧
      (∃ yᵤ, (u_h, yᵤ) ∈ composeChain βf βg) := by
  set f := selectedFun βf; set g := selectedFun βg
  set u_f := (βf.getLast hf_ne).1; set a_g := (βg.head hg_ne).1; set u_g := (βg.getLast hg_ne).1
  set lo := max (βf.head hf_ne).1 (βg.head hg_ne).2
  set hi := min u_f (βg.getLast hg_ne).2
  obtain ⟨hlo, hg0, _, _⟩ := lo_eq_and_empty_iff_of_meetsDomainHyp hβf hf_ne hβg hg_ne hH
  have hdf := dom_selectedFun_of_ne_nil hf_ne; have hdg := dom_selectedFun_of_ne_nil hg_ne
  have hag_le_ug := (hβg.fst_mem_Icc hg_ne (List.head_mem hg_ne)).2
  have haf_le_g : ∀ t ∈ Set.Icc a_g u_g, (βf.head hf_ne).1 ≤ evalTotal g t := fun t ht ↦
    (by have := le_max_left (βf.head hf_ne).1 (βg.head hg_ne).2; linarith :
      (βf.head hf_ne).1 ≤ evalTotal g a_g).trans
      (monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug) (hdg ▸ ht) ht.1)
  have hdom_char : (f.comp g).Dom = { t ∈ Set.Icc a_g u_g | evalTotal g t ≤ u_f } := by
    ext t; rw [dom_comp_eq, Set.mem_sep_iff, Set.mem_sep_iff, hdg, hdf]
    exact ⟨fun ⟨ht, _, h2⟩ ↦ ⟨ht, h2⟩, fun ⟨ht, h2⟩ ↦ ⟨ht, haf_le_g t ht, h2⟩⟩
  have ha_mem : ∃ yₐ, (a_g, yₐ) ∈ composeChain βf βg := by
    have h0_pos := List.length_pos_of_ne_nil hg_ne
    have h0_eq : βg[0]'h0_pos = βg.head hg_ne := (List.head_eq_getElem_zero hg_ne).symm
    have hv0_lo : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤ (βg[0]'h0_pos).2 := by
      rw [h0_eq, hlo]
    have hv0_hi : (βg[0]'h0_pos).2 ≤ min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 := by
      rw [h0_eq, ← hlo]; exact hle
    obtain ⟨_, _, _, hmem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne hle 0 h0_pos ⟨hv0_lo, hv0_hi⟩
    rw [h0_eq] at hmem; exact ⟨_, hmem⟩
  by_cases hug_le : evalTotal g u_g ≤ u_f
  · refine ⟨u_g, ?_, ha_mem, ?_⟩
    · rw [hdom_char]; ext t; simp only [Set.mem_sep_iff]
      exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, (monotoneOn_selectedFun hβg (hdg ▸ ht)
        (hdg ▸ Set.right_mem_Icc.2 hag_le_ug) ht.2).trans hug_le⟩⟩
    · obtain ⟨m, hm, hmfst, hmeval, hm_le, _⟩ :=
        exists_first_idx_at_abscissa hβg (List.getLast_mem hg_ne)
      have hv_lo : lo ≤ (βg[m]'hm).2 := by
        rw [← hmeval]; change lo ≤ evalTotal g u_g
        rw [show lo = evalTotal g a_g from hlo.trans hg0]
        exact monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug)
          (hdg ▸ Set.right_mem_Icc.2 hag_le_ug) hag_le_ug
      obtain ⟨_, _, _, hmem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne hle m hm
        ⟨hv_lo, le_min (hmeval ▸ hug_le) hm_le⟩
      rw [hmfst] at hmem; exact ⟨_, hmem⟩
  · push Not at hug_le
    have hga_le : evalTotal g a_g ≤ u_f := by linarith [min_le_left u_f (βg.getLast hg_ne).2]
    obtain ⟨m1, hk, hpg_le, hqg_gt_not⟩ := exists_enclosing_piece_of_prop
      (P := fun p ↦ evalTotal g p.1 ≤ u_f) hg_ne hga_le (not_le.2 hug_le)
    set pg := βg[m1]'(Nat.lt_of_succ_lt hk); set qg := βg[m1 + 1]'hk
    have hqg_gt : u_f < evalTotal g qg.1 := not_le.1 hqg_gt_not
    have hpq_lt : pg.1 < qg.1 := lt_of_le_of_ne
      (pairwise_getElem_le_of_chain hβg (Nat.lt_of_succ_lt hk) hk (Nat.le_succ _)).1
      fun heq ↦ by linarith [congrArg (evalTotal g) heq]
    have hqg_snd : evalTotal g qg.1 = qg.2 := by
      have h0 := evalTotal_selectedFun_Ioc hβg hk hpq_lt ⟨hpq_lt, le_rfl⟩
      rwa [linearInterp_self_right hpq_lt.ne] at h0
    have hhi_eq : hi = u_f := min_eq_left <| by
      have := (pairwise_getElem_le_of_chain hβg hk (by omega)
        (show m1 + 1 ≤ βg.length - 1 by omega)).2
      rw [← List.getLast_eq_getElem hg_ne] at this; linarith
    have hpg_dom := hβg.fst_mem_Icc hg_ne (List.getElem_mem (Nat.lt_of_succ_lt hk))
    have hqg_dom := hβg.fst_mem_Icc hg_ne (List.getElem_mem hk)
    by_cases hpg2_gt : u_f < pg.2
    · refine ⟨pg.1, ?_, ha_mem, ?_⟩
      · rw [hdom_char]; ext t; simp only [Set.mem_Icc]
        refine ⟨fun ⟨ht, htu⟩ ↦ ⟨ht.1, not_lt.1 fun hgt ↦ ?_⟩, fun ⟨hta, htp⟩ ↦
          ⟨⟨hta, htp.trans hpg_dom.2⟩, (monotoneOn_selectedFun hβg
            (hdg ▸ ⟨hta, htp.trans hpg_dom.2⟩) (hdg ▸ hpg_dom) htp).trans hpg_le⟩⟩
        rcases le_or_gt t qg.1 with htq | htq
        · have hv := evalTotal_selectedFun_Ioc hβg hk hpq_lt ⟨hgt, htq⟩
          have hge : pg.2 ≤ linearInterp pg qg t := by
            rw [← linearInterp_self_left pg qg]
            exact linearInterp_mono hpq_lt
              (pairwise_getElem_le_of_chain hβg _ _ (Nat.le_succ _)).2 hgt.le
          linarith
        · linarith [monotoneOn_selectedFun hβg (hdg ▸ hqg_dom) (hdg ▸ ht) htq.le]
      · obtain ⟨n₀, hn₀, hn₀_fst, hn₀_eval, _, _⟩ :=
          exists_first_idx_at_abscissa hβg (List.getElem_mem (Nat.lt_of_succ_lt hk))
        have hv_lo : lo ≤ (βg[n₀]'hn₀).2 := by
          rw [← hn₀_eval]; change lo ≤ evalTotal g pg.1
          rw [show lo = evalTotal g a_g from hlo.trans hg0]
          exact monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug)
            (hdg ▸ hpg_dom) hpg_dom.1
        have hv_hi : (βg[n₀]'hn₀).2 ≤ min u_f (βg.getLast hg_ne).2 := by
          change (βg[n₀]'hn₀).2 ≤ hi
          rw [hhi_eq, ← hn₀_eval]; exact hpg_le
        obtain ⟨_, _, _, hmem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne hle n₀ hn₀ ⟨hv_lo, hv_hi⟩
        rw [hn₀_fst] at hmem; exact ⟨_, hmem⟩
    · push Not at hpg2_gt
      have hpq_snd_lt : pg.2 < qg.2 := by linarith
      set u_h := ordinateInterp pg qg u_f
      have huh_ge : pg.1 ≤ u_h := by
        rcases eq_or_lt_of_le hpg2_gt with heq | hlt
        · simp [u_h, ← heq]
        · have h0 := ordinateInterp_strictMono hpq_lt hpq_snd_lt hlt
          rw [ordinateInterp_self_left] at h0; exact h0.le
      have huh_lt : u_h < qg.1 := by
        have h0 := ordinateInterp_strictMono hpq_lt hpq_snd_lt (hqg_snd ▸ hqg_gt)
        rwa [ordinateInterp_self_right hpq_snd_lt.ne] at h0
      refine ⟨u_h, ?_, ha_mem, ?_⟩
      · rw [hdom_char]; ext t; simp only [Set.mem_Icc]
        constructor
        · rintro ⟨ht, htu⟩; refine ⟨ht.1, not_lt.1 fun hgt ↦ ?_⟩
          rcases le_or_gt t qg.1 with htq | htq
          · have hv := evalTotal_selectedFun_Ioc hβg hk hpq_lt ⟨huh_ge.trans_lt hgt, htq⟩
            have h0 := linearInterp_strictMono hpq_lt hpq_snd_lt hgt
            rw [linearInterp_ordinateInterp hpq_lt.ne hpq_snd_lt.ne u_f] at h0; linarith
          · linarith [monotoneOn_selectedFun hβg (hdg ▸ hqg_dom) (hdg ▸ ht) htq.le]
        · rintro ⟨hta, htuh⟩
          have ht_dom : t ∈ Set.Icc a_g u_g := ⟨hta, (htuh.trans huh_lt.le).trans hqg_dom.2⟩
          refine ⟨ht_dom, ?_⟩
          rcases le_or_gt t pg.1 with htp | htp
          · exact (monotoneOn_selectedFun hβg (hdg ▸ ht_dom) (hdg ▸ hpg_dom) htp).trans hpg_le
          · rw [evalTotal_selectedFun_Ioc hβg hk hpq_lt ⟨htp, htuh.trans huh_lt.le⟩,
              ← linearInterp_ordinateInterp hpq_lt.ne hpq_snd_lt.ne u_f]
            exact linearInterp_mono hpq_lt hpq_snd_lt.le htuh
      · rcases eq_or_lt_of_le hpg2_gt with heq_uf | hlt_uf
        · have huh_eq : u_h = pg.1 := by simp [u_h, ← heq_uf]
          have hv_lo : lo ≤ pg.2 := by
            rw [heq_uf]; have : evalTotal g a_g = lo := (hlo.trans hg0).symm; linarith
          have hv_hi : pg.2 ≤ min u_f (βg.getLast hg_ne).2 := by
            change pg.2 ≤ hi; rw [hhi_eq]; exact heq_uf.le
          obtain ⟨_, _, _, hmem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne hle m1
            (Nat.lt_of_succ_lt hk) ⟨hv_lo, hv_hi⟩
          exact ⟨_, by rwa [huh_eq]⟩
        · obtain ⟨hspec, _, hhit⟩ := composeEvents_spec hf_ne hg_ne
            (hβf.pairwise_le.imp fun h ↦ h.1) (hβg.pairwise_le.imp fun h ↦ h.2) hle
          obtain ⟨e, he, hev⟩ := hhit u_f
            ⟨hga_le.trans' (le_of_eq (hlo.trans hg0)), hhi_eq.symm.le⟩
            (Or.inl ⟨βf.getLast hf_ne, List.getLast_mem hf_ne, rfl⟩)
          obtain ⟨_, _, hys_ne, hts_ne, _, hg_b⟩ := hspec e he
          rcases hg_b with ⟨_, k', hk', hlt₁, hlt₂, hts⟩ | ⟨j₀, _, hj₁, hjlt, heq_iff, _⟩
          · have hk'_eq := piece_index_eq_of_snd hβg hk' hk ⟨hev ▸ hlt₁, hev ▸ hlt₂⟩
              ⟨hlt_uf.le, by linarith⟩
            subst hk'_eq
            have ht_mem : u_h ∈ e.ts := by simp [hts, u_h, hev]; rfl
            exact ⟨e.ys.head hys_ne, (mem_composeChain_iff_exists_event βf βg _).2
              ⟨e, he, mem_rawPoints_head hys_ne hts_ne ht_mem⟩⟩
          · have hj₀_lt : j₀ < βg.length := lt_of_lt_of_le hjlt hj₁
            have hsnd_j₀ := ((heq_iff j₀ hj₀_lt).2 ⟨le_rfl, hjlt⟩).trans hev
            rcases le_or_gt j₀ m1 with hjm | hjm
            · linarith [(pairwise_getElem_le_of_chain hβg hj₀_lt (Nat.lt_of_succ_lt hk) hjm).2]
            · linarith [(pairwise_getElem_le_of_chain hβg hk hj₀_lt hjm).2]

/-- Pure-chain exact merge theorem under `(H)`: for any two breakpoint chains `βf` and `βg` whose
selected functions satisfy `MeetsDomainHyp`, `selectedFun (composeChain βf βg)` equals the
pointwise composition `(selectedFun βf).comp (selectedFun βg)`. -/
theorem selectedFun_composeChain {βf βg : List (ℝ × ℝ)}
    (hβf : IsBreakpointChain βf) (hβg : IsBreakpointChain βg)
    (hH : MeetsDomainHyp (selectedFun βf) (selectedFun βg)) :
    selectedFun (composeChain βf βg) = (selectedFun βf).comp (selectedFun βg) := by
  classical
  by_cases hnil : composeChain βf βg = []
  · rw [hnil, selectedFun_nil, eq_emptyPFun_iff_dom_eq_empty.2
      ((composeChain_eq_nil_iff_dom_comp_eq_empty hβf hβg hH).1 hnil)]
  have hf_ne : βf ≠ [] := fun h ↦ hnil (by simp [h])
  have hg_ne : βg ≠ [] := fun h ↦ hnil (by simp [h])
  set f := selectedFun βf; set g := selectedFun βg; set h := f.comp g
  set lo := max (βf.head hf_ne).1 (βg.head hg_ne).2
  set hi := min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2
  have hle : lo ≤ hi := not_lt.1 fun hlt ↦ hnil (by
    rw [composeChain_eq_foldl_composeEvents, composeEvents_eq_nil_of_lt hf_ne hg_ne hlt]; rfl)
  obtain ⟨hlo, hg0, _, _⟩ := lo_eq_and_empty_iff_of_meetsDomainHyp hβf hf_ne hβg hg_ne hH
  obtain ⟨hspec, _, hhit⟩ := composeEvents_spec hf_ne hg_ne
    (hβf.pairwise_le.imp fun hp ↦ hp.1) (hβg.pairwise_le.imp fun hp ↦ hp.2) hle
  obtain ⟨u_h, hdom_h, ha_mem, hu_mem⟩ :=
    exists_dom_comp_Icc_and_endpoints hβf hf_ne hβg hg_ne hH hle
  have hdf := dom_selectedFun_of_ne_nil hf_ne; have hdg := dom_selectedFun_of_ne_nil hg_ne
  have hag_le_ug := (hβg.fst_mem_Icc hg_ne (List.head_mem hg_ne)).2
  have haf_le_g : ∀ t ∈ Set.Icc (βg.head hg_ne).1 (βg.getLast hg_ne).1,
      (βf.head hf_ne).1 ≤ evalTotal g t := fun t ht ↦
    (by have := le_max_left (βf.head hf_ne).1 (βg.head hg_ne).2; linarith :
      (βf.head hf_ne).1 ≤ evalTotal g (βg.head hg_ne).1).trans
      (monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug) (hdg ▸ ht) ht.1)
  have hpts_dom : ∀ pt ∈ composeChain βf βg, pt.1 ∈ Set.Icc (βg.head hg_ne).1 u_h := by
    intro pt hpt
    obtain ⟨e, he, hraw⟩ := (mem_composeChain_iff_exists_event βf βg pt).1 hpt
    obtain ⟨ht_Icc, hgt_le, _⟩ := eventStepSpec_ts_props hβg hg_ne (hspec e he)
      (mem_rawPoints_coords hraw).1
    have hmem_h : pt.1 ∈ h.Dom := by
      rw [dom_comp_eq, hdg, hdf]
      exact ⟨ht_Icc, haf_le_g pt.1 ht_Icc, hgt_le.trans ((hspec e he).2.1.trans (min_le_left _ _))⟩
    rwa [hdom_h] at hmem_h
  refine selectedFun_eq_of_chain_conditions (isBreakpointChain_composeChain hβf hβg) hnil
    hdom_h hpts_dom ha_mem hu_mem ?_ ?_
  · intro t ⟨y₀, hty₀⟩
    have ht_dom_h : t ∈ h.Dom := hdom_h ▸ hpts_dom (t, y₀) hty₀
    have heval_h := evalTotal_comp ht_dom_h
    obtain ⟨e₀, he₀, hraw₀⟩ := (mem_composeChain_iff_exists_event βf βg (t, y₀)).1 hty₀
    obtain ⟨ht_ts₀, _⟩ := mem_rawPoints_coords hraw₀
    obtain ⟨ht_Icc, _, hts_cases⟩ := eventStepSpec_ts_props hβg hg_ne (hspec e₀ he₀) ht_ts₀
    refine ⟨?_, fun y hty ↦ ?_⟩
    · rcases hts_cases with ⟨q_pt, hq_pt, rfl⟩ | ⟨_, _, _, _, _, _, rfl, heval_eq⟩
      · obtain ⟨m, hm, hmfst, hmeval, hm_le, _⟩ := exists_first_idx_at_abscissa hβg hq_pt
        have hv_lo : lo ≤ (βg[m]'hm).2 := by
          rw [← hmeval]; change lo ≤ evalTotal g q_pt.1
          rw [show lo = evalTotal g (βg.head hg_ne).1 from hlo.trans hg0]
          exact monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug)
            (hdg ▸ ht_Icc) ht_Icc.1
        have hv_uf : evalTotal g q_pt.1 ≤ (βf.getLast hf_ne).1 := by
          have := ht_dom_h; rw [dom_comp_eq, hdf] at this; exact this.2.2
        have hv_hi : (βg[m]'hm).2 ≤ hi := le_min (hmeval ▸ hv_uf) ((pairwise_getElem_le_of_chain hβg
          hm (by have := List.length_pos_of_ne_nil hg_ne; omega) (by omega)).2.trans_eq
          (congrArg Prod.snd (List.getLast_eq_getElem hg_ne).symm))
        obtain ⟨_, _, _, hmem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne hle m hm ⟨hv_lo, hv_hi⟩
        rwa [heval_h, hmeval, ← hmfst]
      · obtain ⟨_, _, hys_ne, hts_ne, _, _⟩ := hspec e₀ he₀
        rw [heval_h, heval_eq, ← (eventStepSpec_ys_props hβf (hspec e₀ he₀)).1]
        exact (mem_composeChain_iff_exists_event βf βg _).2
          ⟨e₀, he₀, mem_rawPoints_head hys_ne hts_ne ht_ts₀⟩
    · obtain ⟨e, he, hraw⟩ := (mem_composeChain_iff_exists_event βf βg (t, y)).1 hty
      obtain ⟨ht_ts, hy_ys⟩ := mem_rawPoints_coords hraw
      obtain ⟨_, hgt_le, _⟩ := eventStepSpec_ts_props hβg hg_ne (hspec e he) ht_ts
      have h_ev_dom : e.ev ∈ f.Dom := by
        rw [hdf]; exact ⟨(haf_le_g t ht_Icc).trans hgt_le, (hspec e he).2.1.trans (min_le_left _ _)⟩
      have h_gt_dom : evalTotal g t ∈ f.Dom := by
        have := ht_dom_h; rw [dom_comp_eq] at this; exact this.2
      rw [heval_h]
      exact (monotoneOn_selectedFun hβf h_gt_dom h_ev_dom hgt_le).trans
        ((eventStepSpec_ys_props hβf (hspec e he)).2.1 y hy_ys).1
  · intro p q hp_mem hq_mem hpq_lt hp_max hq_val hno_between t ht_oo
    have hp_dom := hpts_dom p hp_mem; have hq_dom := hpts_dom q hq_mem
    have huh_le_ug : u_h ≤ (βg.getLast hg_ne).1 := by
      have hu_in : u_h ∈ h.Dom :=
        hdom_h ▸ Set.right_mem_Icc.2 (hp_dom.1.trans (hpq_lt.le.trans hq_dom.2))
      rw [dom_comp_eq, hdg] at hu_in; exact hu_in.1.2
    have hno_g_abs : ∀ r ∈ βg, ¬ (p.1 < r.1 ∧ r.1 < q.1) := by
      rintro r hr ⟨hr₁, hr₂⟩
      obtain ⟨m, hm, hmfst, hmeval, _, _⟩ := exists_first_idx_at_abscissa hβg hr
      have hr_Icc := hβg.fst_mem_Icc hg_ne hr
      have hv_lo : lo ≤ (βg[m]'hm).2 := by
        rw [← hmeval]; change lo ≤ evalTotal g r.1
        rw [show lo = evalTotal g (βg.head hg_ne).1 from hlo.trans hg0]
        exact monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug)
          (hdg ▸ hr_Icc) hr_Icc.1
      have hq_in_h : q.1 ∈ h.Dom := hdom_h ▸ hq_dom
      rw [dom_comp_eq, hdg, hdf] at hq_in_h
      have hv_uf : (βg[m]'hm).2 ≤ (βf.getLast hf_ne).1 := by
        rw [← hmeval]
        exact (monotoneOn_selectedFun hβg (hdg ▸ hr_Icc) (hdg ▸ hq_in_h.1) hr₂.le).trans
          hq_in_h.2.2
      have hv_hi : (βg[m]'hm).2 ≤ hi := le_min hv_uf ((pairwise_getElem_le_of_chain hβg hm
        (by have := List.length_pos_of_ne_nil hg_ne; omega) (by omega)).2.trans_eq
        (congrArg Prod.snd (List.getLast_eq_getElem hg_ne).symm))
      obtain ⟨_, _, _, hmem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne hle m hm ⟨hv_lo, hv_hi⟩
      exact hno_between (r.1, evalTotal f (βg[m]'hm).2) (hmfst ▸ hmem) ⟨hr₁, hr₂⟩
    obtain ⟨mg1, hkg, hpg_le_p1, hp1_lt_qg_not⟩ := exists_enclosing_piece_of_prop
      (P := fun r ↦ r.1 ≤ p.1) hg_ne hp_dom.1
      (not_le.2 (hpq_lt.trans_le (hq_dom.2.trans huh_le_ug)))
    set pg := βg[mg1]'(Nat.lt_of_succ_lt hkg); set qg := βg[mg1 + 1]'hkg
    have hp1_lt_qg := not_le.1 hp1_lt_qg_not
    have hq1_le_qg : q.1 ≤ qg.1 := not_lt.1 fun hlt_q ↦
      hno_g_abs qg (List.getElem_mem hkg) ⟨hp1_lt_qg, hlt_q⟩
    have hpqg_ord :=
      (pairwise_getElem_le_of_chain hβg (Nat.lt_of_succ_lt hkg) hkg (Nat.le_succ _)).2
    have hg_on_Ioc : ∀ s ∈ Set.Ioc pg.1 qg.1, evalTotal g s = linearInterp pg qg s :=
      fun s hs ↦ evalTotal_selectedFun_Ioc hβg hkg (hpg_le_p1.trans_lt hp1_lt_qg) hs
    set w := linearInterp pg qg p.1; set w₁ := linearInterp pg qg q.1
    have hw₁_eq : evalTotal g q.1 = w₁ := hg_on_Ioc q.1 ⟨hpg_le_p1.trans_lt hpq_lt, hq1_le_qg⟩
    have hq_in_h : q.1 ∈ h.Dom := hdom_h ▸ hq_dom
    have ht_in_h : t ∈ h.Dom := hdom_h ▸ ⟨hp_dom.1.trans ht_oo.1.le, ht_oo.2.le.trans hq_dom.2⟩
    have hw₁_uf : w₁ ≤ (βf.getLast hf_ne).1 := by
      rw [← hw₁_eq]; rw [dom_comp_eq, hdf] at hq_in_h; exact hq_in_h.2.2
    have hw_lo : lo ≤ w := by
      have hp_Icc : p.1 ∈ Set.Icc (βg.head hg_ne).1 (βg.getLast hg_ne).1 :=
        ⟨hp_dom.1, (hpq_lt.le.trans hq_dom.2).trans huh_le_ug⟩
      have hgp_le_w : evalTotal g p.1 ≤ w := by
        rcases eq_or_lt_of_le hpg_le_p1 with heq | hlt
        · rw [← heq]
          obtain ⟨_, _, _, hn₀_eval, hn₀_le, _⟩ :=
            exists_first_idx_at_abscissa hβg (List.getElem_mem (Nat.lt_of_succ_lt hkg))
          rw [show w = pg.2 by simp [w, ← heq], hn₀_eval]; exact hn₀_le
        · rw [hg_on_Ioc p.1 ⟨hlt, hp1_lt_qg.le⟩]
      change lo ≤ w; rw [show lo = evalTotal g (βg.head hg_ne).1 from hlo.trans hg0]
      exact (monotoneOn_selectedFun hβg (hdg ▸ Set.left_mem_Icc.2 hag_le_ug)
        (hdg ▸ hp_Icc) hp_Icc.1).trans hgp_le_w
    have hw₁_hi : w₁ ≤ hi := le_min hw₁_uf <| by
      have hw₁_le : w₁ ≤ qg.2 := by
        rw [← linearInterp_self_right (hpg_le_p1.trans_lt hp1_lt_qg).ne]
        exact linearInterp_mono (hpg_le_p1.trans_lt hp1_lt_qg) hpqg_ord hq1_le_qg
      exact hw₁_le.trans ((pairwise_getElem_le_of_chain hβg hkg (by omega) (by omega)).2.trans_eq
        (congrArg Prod.snd (List.getLast_eq_getElem hg_ne).symm))
    have hno_ev_gt_w : ∀ e ∈ composeEvents βf βg, w < e.ev → p.1 ∉ e.ts := by
      intro e he hw_lt hp1_ts
      obtain ⟨_, _, _, _, _, hg_b⟩ := hspec e he
      have hpg2_le_w : pg.2 ≤ w := by
        rw [← linearInterp_self_left pg qg]
        exact linearInterp_mono (hpg_le_p1.trans_lt hp1_lt_qg) hpqg_ord hpg_le_p1
      rcases hg_b with ⟨_, k', hk', hlt₁, hlt₂, hts⟩ | ⟨j₀, j₁, hj₁, _, heq_iff, hts⟩
      · rw [hts, List.mem_singleton] at hp1_ts
        rcases lt_or_ge k' mg1 with hk'_lt | hk'_ge
        · linarith [(pairwise_getElem_le_of_chain hβg hk' (Nat.lt_of_succ_lt hkg) hk'_lt).2]
        · rcases eq_or_lt_of_le hk'_ge with hk'_eq | hk'_gt
          · subst hk'_eq
            have hev_eq_w : w = e.ev := by
              change linearInterp pg qg p.1 = e.ev
              rw [hp1_ts, linearInterp_ordinateInterp (hpg_le_p1.trans_lt hp1_lt_qg).ne
                (hlt₁.trans hlt₂).ne]
            linarith
          · have hge_qg1 :=
              (pairwise_getElem_le_of_chain hβg hkg (Nat.lt_of_succ_lt hk') hk'_gt).1
            have hpq'_le :=
              pairwise_getElem_le_of_chain hβg (Nat.lt_of_succ_lt hk') hk' (Nat.le_succ _)
            have hord_ge : (βg[k']'(Nat.lt_of_succ_lt hk')).1 ≤
                ordinateInterp (βg[k']'(Nat.lt_of_succ_lt hk')) (βg[k' + 1]'hk') e.ev := by
              rw [ordinateInterp_def]
              have hnn : 0 ≤ (e.ev - (βg[k']'(Nat.lt_of_succ_lt hk')).2) /
                  ((βg[k' + 1]'hk').2 - (βg[k']'(Nat.lt_of_succ_lt hk')).2) *
                  ((βg[k' + 1]'hk').1 - (βg[k']'(Nat.lt_of_succ_lt hk')).1) :=
                mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith [hpq'_le.1])
              linarith
            linarith [hp1_ts]
      · rw [hts, List.mem_ofFn] at hp1_ts; obtain ⟨r, hr_eq⟩ := hp1_ts
        have hn : j₀ + r.val < βg.length := by omega
        have hsnd : (βg[j₀ + r.val]'hn).2 = e.ev := (heq_iff (j₀ + r.val) hn).2 ⟨by omega, by omega⟩
        rcases le_or_gt (j₀ + r.val) mg1 with hnm | hnm
        · linarith [(pairwise_getElem_le_of_chain hβg hn (Nat.lt_of_succ_lt hkg) hnm).2]
        · have := (pairwise_getElem_le_of_chain hβg hkg hn hnm).1; linarith
    rcases eq_or_lt_of_le hpqg_ord with hpq_snd_eq | hpq_snd_lt
    · have hw_eq : w = pg.2 := by dsimp only [w]; rw [linearInterp_def, hpq_snd_eq]; ring
      have hw₁_eq_pg2 : w₁ = pg.2 := by dsimp only [w₁]; rw [linearInterp_def, hpq_snd_eq]; ring
      obtain ⟨ep, hep, hraw_p⟩ := (mem_composeChain_iff_exists_event βf βg p).1 hp_mem
      obtain ⟨hp1_ts, _⟩ := mem_rawPoints_coords hraw_p
      have hpg_eq_p1 : pg.1 = p.1 := le_antisymm hpg_le_p1 (not_lt.1 fun hlt_pg ↦ by
        obtain ⟨_, _, hp_cases⟩ := eventStepSpec_ts_props hβg hg_ne (hspec ep hep) hp1_ts
        rcases hp_cases with ⟨r, hr, _⟩ | ⟨k', hk', hk'_lt, hk'_gt, _, _, _, _⟩
        · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hr
          rcases le_or_gt n mg1 with hnm | hnm
          · linarith [(pairwise_getElem_le_of_chain hβg hn (Nat.lt_of_succ_lt hkg) hnm).1]
          · linarith [(pairwise_getElem_le_of_chain hβg hkg hn hnm).1]
        · have := piece_index_eq_of_fst hβg hkg hk' ⟨hpg_le_p1, hp1_lt_qg⟩ ⟨hk'_lt, hk'_gt⟩
          subst this; linarith)
      obtain ⟨ew, hew, hew_ev, hbot_mem⟩ := emit_at_g_idx hβf hf_ne hβg hg_ne hle mg1
        (Nat.lt_of_succ_lt hkg) ⟨hw_eq ▸ hw_lo, hw₁_eq_pg2 ▸ hw₁_hi⟩
      have hp2_eq : p.2 = evalTotal f pg.2 := by
        refine le_antisymm ?_ (hp_max _ (by rw [← hpg_eq_p1]; exact hbot_mem))
        have hep_le : ep.ev ≤ pg.2 := not_lt.1 fun hgt ↦ hno_ev_gt_w ep hep (hw_eq ▸ hgt) hp1_ts
        rcases eq_or_lt_of_le hep_le with hep_eq | hep_lt
        · obtain ⟨_, _, hys_ne, hts_ne, _, hg_b⟩ := hspec ew hew
          have he_eq := composeEvents_eq_of_ev_eq hf_ne hg_ne hβf hβg hle hep hew
            (hep_eq.trans hew_ev.symm)
          subst he_eq
          have hlast_ge : qg.1 ≤ ep.ts.getLast hts_ne := by
            rcases hg_b with ⟨hno_ev, _, _, _, _, _⟩ | ⟨j₀, j₁, hj₁, _, heq_iff, hts⟩
            · exact absurd hew_ev.symm (hno_ev _ (List.getElem_mem (Nat.lt_of_succ_lt hkg)))
            · obtain ⟨_, _⟩ := (heq_iff (mg1 + 1) hkg).1 (hpq_snd_eq.symm.trans hew_ev.symm)
              rw [List.getLast_eq_getElem]; simp only [hts, List.length_ofFn, List.getElem_ofFn]
              exact (pairwise_getElem_le_of_chain hβg hkg (by omega) (by omega)).1
          rcases mem_rawPoints_cases hys_ne hts_ne hraw_p with ⟨_, _, hp_eq⟩ | ⟨_, _, hp_eq⟩
          · have hy_eq : p.2 = ep.ys.head hys_ne := (congrArg Prod.snd hp_eq).symm
            rw [hy_eq, (eventStepSpec_ys_props hβf (hspec ep hep)).1, hew_ev]
          · have hx_eq : ep.ts.getLast hts_ne = p.1 := congrArg Prod.fst hp_eq; linarith
        · obtain ⟨hg_f_ep, _⟩ := eventStepSpec_graphs (hspec ep hep)
          obtain ⟨hg_f_ew, _⟩ := eventStepSpec_graphs (hspec ew hew)
          have hev_lt : ep.ev < ew.ev := hew_ev ▸ hep_lt
          have hle_head := inCompletedGraph_snd_le_of_fst_lt hβf
            (p₁ := (ep.ev, p.2)) (p₂ := (ew.ev, ew.ys.head (hspec ew hew).2.2.1))
            (hg_f_ep _ (mem_rawPoints_coords hraw_p).2)
            (hg_f_ew _ (List.head_mem _)) hev_lt
          dsimp only at hle_head
          rwa [(eventStepSpec_ys_props hβf (hspec ew hew)).1, hew_ev] at hle_head
      have hq2_eq : q.2 = evalTotal f pg.2 := by
        rw [hq_val, evalTotal_comp hq_in_h, hw₁_eq, hw₁_eq_pg2]
      have ht_val : evalTotal h t = evalTotal f pg.2 := by
        rw [evalTotal_comp ht_in_h, hg_on_Ioc t ⟨hpg_le_p1.trans_lt ht_oo.1,
          ht_oo.2.le.trans hq1_le_qg⟩, linearInterp_def, hpq_snd_eq]
        simp [pg, qg]
      rw [ht_val, linearInterp_def, hp2_eq, hq2_eq]; ring
    · have hw_lt_w₁ := linearInterp_strictMono (hpg_le_p1.trans_lt hp1_lt_qg) hpq_snd_lt hpq_lt
      have hno_f_abs : ∀ rf ∈ βf, ¬ (w < rf.1 ∧ rf.1 < w₁) := by
        rintro rf hrf ⟨hrf₁, hrf₂⟩
        obtain ⟨ev_f, hev_f, hev_eq⟩ := hhit rf.1 ⟨hw_lo.trans hrf₁.le, hrf₂.le.trans hw₁_hi⟩
          (Or.inl ⟨rf, hrf, rfl⟩)
        obtain ⟨_, _, hys_ne, hts_ne, _, hg_b⟩ := hspec ev_f hev_f
        have hpg2_lt_rf : pg.2 < rf.1 := by
          have : pg.2 ≤ w := by
            rw [← linearInterp_self_left pg qg]
            exact linearInterp_mono (hpg_le_p1.trans_lt hp1_lt_qg) hpq_snd_lt.le hpg_le_p1
          linarith
        have hrf_lt_qg2 : rf.1 < qg.2 := by
          have : w₁ ≤ qg.2 := by
            rw [← linearInterp_self_right (hpg_le_p1.trans_lt hp1_lt_qg).ne]
            exact linearInterp_mono (hpg_le_p1.trans_lt hp1_lt_qg) hpq_snd_lt.le hq1_le_qg
          linarith
        rcases hg_b with ⟨_, k', hk', hlt₁, hlt₂, hts⟩ | ⟨j₀, _, hj₁, hjlt, heq_iff, _⟩
        · have hk'_eq := piece_index_eq_of_snd hβg hk' hkg ⟨hlt₁, hlt₂⟩
            ⟨hev_eq.symm ▸ hpg2_lt_rf.le, hev_eq.symm ▸ hrf_lt_qg2.le⟩
          subst hk'_eq; set x := ordinateInterp pg qg rf.1
          have hx_gt : p.1 < x := by
            rw [(ordinateInterp_linearInterp (hpg_le_p1.trans_lt hp1_lt_qg).ne
              hpq_snd_lt.ne p.1).symm]
            exact ordinateInterp_strictMono (hpg_le_p1.trans_lt hp1_lt_qg) hpq_snd_lt hrf₁
          have hx_lt : x < q.1 := by
            rw [(ordinateInterp_linearInterp (hpg_le_p1.trans_lt hp1_lt_qg).ne
              hpq_snd_lt.ne q.1).symm]
            exact ordinateInterp_strictMono (hpg_le_p1.trans_lt hp1_lt_qg) hpq_snd_lt hrf₂
          exact hno_between (x, ev_f.ys.head hys_ne) ((mem_composeChain_iff_exists_event βf βg _).2
            ⟨ev_f, hev_f, mem_rawPoints_head hys_ne hts_ne (by simp [hts, x, hev_eq]; rfl)⟩)
            ⟨hx_gt, hx_lt⟩
        · have hj₀_lt : j₀ < βg.length := lt_of_lt_of_le hjlt hj₁
          have hsnd_j₀ := ((heq_iff j₀ hj₀_lt).2 ⟨le_rfl, hjlt⟩).trans hev_eq
          rcases le_or_gt j₀ mg1 with hjm | hjm
          · linarith [(pairwise_getElem_le_of_chain hβg hj₀_lt (Nat.lt_of_succ_lt hkg) hjm).2]
          · linarith [(pairwise_getElem_le_of_chain hβg hkg hj₀_lt hjm).2]
      obtain ⟨mf1, hkf, hpf_le_w, hw_lt_qf_not⟩ := exists_enclosing_piece_of_prop
        (P := fun rf ↦ rf.1 ≤ w) hf_ne
        ((le_max_left (βf.head hf_ne).1 (βg.head hg_ne).2).trans hw_lo)
        (not_le.2 (hw_lt_w₁.trans_le hw₁_uf))
      set pf := βf[mf1]'(Nat.lt_of_succ_lt hkf); set qf := βf[mf1 + 1]'hkf
      have hw_lt_qf := not_le.1 hw_lt_qf_not
      have hw₁_le_qf : w₁ ≤ qf.1 := not_lt.1 fun hlt_q ↦
        hno_f_abs qf (List.getElem_mem hkf) ⟨hw_lt_qf, hlt_q⟩
      have hf_on_Ioc : ∀ v ∈ Set.Ioc pf.1 qf.1, evalTotal f v = linearInterp pf qf v :=
        fun v hv ↦ evalTotal_selectedFun_Ioc hβf hkf (hpf_le_w.trans_lt hw_lt_qf) hv
      have hw_event : ∃ ew, ∃ hew : ew ∈ composeEvents βf βg, ew.ev = w ∧
          ew.ts.getLast (hspec ew hew).2.2.2.1 = p.1 := by
        rcases eq_or_lt_of_le hpg_le_p1 with hpg_eq | hpg_lt
        · have hw_pg2 : w = pg.2 := by simp [w, ← hpg_eq]
          obtain ⟨ew, hew, hew_ev⟩ := hhit w ⟨hw_lo, hw_lt_w₁.le.trans hw₁_hi⟩
            (Or.inr ⟨pg, List.getElem_mem (Nat.lt_of_succ_lt hkg), hw_pg2.symm⟩)
          refine ⟨ew, hew, hew_ev, ?_⟩
          obtain ⟨_, _, _, _, _, hg_b⟩ := hspec ew hew
          rcases hg_b with ⟨hno_ev, _, _, _, _, _⟩ | ⟨j₀, j₁, _, _, heq_iff, hts⟩
          · exact absurd (hw_pg2.symm.trans hew_ev.symm)
              (hno_ev _ (List.getElem_mem (Nat.lt_of_succ_lt hkg)))
          · have hm_in := (heq_iff mg1 (Nat.lt_of_succ_lt hkg)).1 (hw_pg2.symm.trans hew_ev.symm)
            have hm_last : j₁ - 1 = mg1 := by
              by_contra hne_last; have hgt_m : mg1 < j₁ - 1 := by omega
              have hsnd_last := (heq_iff (j₁ - 1) (by omega)).2 ⟨by omega, by omega⟩
              linarith [(pairwise_getElem_le_of_chain hβg hkg (by omega) hgt_m).2]
            rw [List.getLast_eq_getElem]; simp only [hts, List.length_ofFn, List.getElem_ofFn]
            have hidx_eq : j₀ + (j₁ - j₀ - 1) = mg1 := by omega
            simpa only [hidx_eq] using hpg_eq
        · obtain ⟨ep, hep, hraw_p⟩ := (mem_composeChain_iff_exists_event βf βg p).1 hp_mem
          obtain ⟨_, _, hp_cases⟩ := eventStepSpec_ts_props hβg hg_ne (hspec ep hep)
            (mem_rawPoints_coords hraw_p).1
          rcases hp_cases with ⟨r, hr, _⟩ | ⟨k', hk', hk'_lt, hk'_gt, hlt₁, hlt₂, hp1_ord, _⟩
          · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hr
            rcases le_or_gt n mg1 with hnm | hnm
            · linarith [(pairwise_getElem_le_of_chain hβg hn (Nat.lt_of_succ_lt hkg) hnm).1]
            · linarith [(pairwise_getElem_le_of_chain hβg hkg hn hnm).1]
          · have hk'_eq :=
              piece_index_eq_of_fst hβg hkg hk' ⟨hpg_lt.le, hp1_lt_qg⟩ ⟨hk'_lt, hk'_gt⟩
            subst hk'_eq
            have hep_ev : ep.ev = w := by
              change ep.ev = linearInterp pg qg p.1
              rw [hp1_ord, linearInterp_ordinateInterp (hpg_le_p1.trans_lt hp1_lt_qg).ne
                hpq_snd_lt.ne]
            refine ⟨ep, hep, hep_ev, ?_⟩
            obtain ⟨_, _, _, _, _, hg_b⟩ := hspec ep hep
            rcases hg_b with ⟨_, k'', hk'', hlt₁'', hlt₂'', hts⟩ | ⟨j₀, _, hj₁, hjlt, heq_iff, _⟩
            · have hk''_eq := piece_index_eq_of_snd hβg hk'' hkg ⟨hlt₁'', hlt₂''⟩
                ⟨hlt₁.le, hlt₂.le⟩
              subst hk''_eq
              rw [List.getLast_eq_getElem]
              simp only [hts, List.length_singleton, Nat.sub_self, List.getElem_singleton]
              exact hp1_ord.symm
            · have hj₀_lt : j₀ < βg.length := lt_of_lt_of_le hjlt hj₁
              have hsnd_j₀ := (heq_iff j₀ hj₀_lt).2 ⟨le_rfl, hjlt⟩
              rcases le_or_gt j₀ mg1 with hjm | hjm
              · exact absurd hsnd_j₀ (ne_of_lt (lt_of_le_of_lt
                  (pairwise_getElem_le_of_chain hβg hj₀_lt (Nat.lt_of_succ_lt hkg) hjm).2 hlt₁))
              · exact absurd hsnd_j₀ (ne_of_gt (lt_of_lt_of_le hlt₂
                  (pairwise_getElem_le_of_chain hβg hkg hj₀_lt hjm).2))
      obtain ⟨ew, hew, hew_ev, hts_last⟩ := hw_event
      have hys_ne_ew := (hspec ew hew).2.2.1; have hts_ne_ew := (hspec ew hew).2.2.2.1
      have hys_last_ew : ew.ys.getLast hys_ne_ew = linearInterp pf qf w := by
        have hlast_prop := (eventStepSpec_ys_props hβf (hspec ew hew)).2.2 mf1 hkf
          (hew_ev ▸ hpf_le_w) (hew_ev ▸ hw_lt_qf)
        simpa only [hew_ev] using hlast_prop
      have hp2_eq : p.2 = linearInterp pf qf w := by
        have hmem_top : (p.1, linearInterp pf qf w) ∈ composeChain βf βg := by
          rw [← hts_last, ← hys_last_ew]
          exact (mem_composeChain_iff_exists_event βf βg _).2
            ⟨ew, hew, mem_rawPoints_getLast hys_ne_ew hts_ne_ew⟩
        refine le_antisymm ?_ (hp_max _ hmem_top)
        obtain ⟨ep, hep, hraw_p⟩ := (mem_composeChain_iff_exists_event βf βg p).1 hp_mem
        obtain ⟨hp1_ts, hy_ep⟩ := mem_rawPoints_coords hraw_p
        have hep_le : ep.ev ≤ w := not_lt.1 fun hgt ↦ hno_ev_gt_w ep hep hgt hp1_ts
        rcases eq_or_lt_of_le hep_le with hep_eq | hep_lt
        · have he_eq := composeEvents_eq_of_ev_eq hf_ne hg_ne hβf hβg hle hep hew
            (hep_eq.trans hew_ev.symm)
          subst he_eq
          exact ((eventStepSpec_ys_props hβf (hspec ep hep)).2.1 p.2 hy_ep).2.trans_eq hys_last_ew
        · obtain ⟨hg_f_ep, _⟩ := eventStepSpec_graphs (hspec ep hep)
          obtain ⟨hg_f_ew, _⟩ := eventStepSpec_graphs (hspec ew hew)
          have hle_last := inCompletedGraph_snd_le_of_fst_lt hβf
            (p₁ := (ep.ev, p.2)) (p₂ := (ew.ev, ew.ys.getLast hys_ne_ew))
            (hg_f_ep _ hy_ep) (hg_f_ew _ (List.getLast_mem hys_ne_ew)) (hew_ev ▸ hep_lt)
          dsimp only at hle_last
          exact hle_last.trans_eq hys_last_ew
      have hq2_eq : q.2 = linearInterp pf qf w₁ := by
        rw [hq_val, evalTotal_comp hq_in_h, hw₁_eq,
          hf_on_Ioc w₁ ⟨hpf_le_w.trans_lt hw_lt_w₁, hw₁_le_qf⟩]
      have ht_g : evalTotal g t = linearInterp pg qg t :=
        hg_on_Ioc t ⟨hpg_le_p1.trans_lt ht_oo.1, ht_oo.2.le.trans hq1_le_qg⟩
      have ht_g_Ioc : linearInterp pg qg t ∈ Set.Ioc pf.1 qf.1 :=
        ⟨hpf_le_w.trans_lt
            (linearInterp_strictMono (hpg_le_p1.trans_lt hp1_lt_qg) hpq_snd_lt ht_oo.1),
          (linearInterp_strictMono (hpg_le_p1.trans_lt hp1_lt_qg) hpq_snd_lt ht_oo.2).le.trans
            hw₁_le_qf⟩
      rw [evalTotal_comp ht_in_h, ht_g, hf_on_Ioc _ ht_g_Ioc,
        linearInterp_comp_linearInterp pf qf pg qg hpq_lt.ne t]
      rw [show (p.1, linearInterp pf qf (linearInterp pg qg p.1)) = p from Prod.ext rfl hp2_eq.symm,
        show (q.1, linearInterp pf qf (linearInterp pg qg q.1)) = q from Prod.ext rfl hq2_eq.symm]

/-- Function-level exact composition theorem under `(H)`: if `f` and `g` satisfy `MeetsDomainHyp`
and are represented by breakpoint chains `βf` and `βg`, then `composeChain βf βg` is a breakpoint
chain representing `f.comp g`. -/
theorem representsChain_composeChain {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hH : MeetsDomainHyp f g) (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g) :
    RepresentsChain (composeChain βf βg) (f.comp g) := by
  obtain ⟨hf_ch, rfl⟩ := representsChain_iff.1 hβf
  obtain ⟨hg_ch, rfl⟩ := representsChain_iff.1 hβg
  exact ⟨isBreakpointChain_composeChain hf_ch hg_ch, selectedFun_composeChain hf_ch hg_ch hH⟩

/-- Function-level empty characterization under `(H)`: `composeChain βf βg = []` if and only if
`f.comp g = emptyPFun`. -/
theorem composeChain_eq_nil_iff {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hH : MeetsDomainHyp f g) (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g) :
    composeChain βf βg = [] ↔ f.comp g = emptyPFun := by
  obtain ⟨hf_ch, rfl⟩ := representsChain_iff.1 hβf
  obtain ⟨hg_ch, rfl⟩ := representsChain_iff.1 hβg
  rw [eq_emptyPFun_iff_dom_eq_empty]
  exact composeChain_eq_nil_iff_dom_comp_eq_empty hf_ch hg_ch hH

/-- Explicit endpoint empty-domain test under `(H)` for non-empty `f` and `g`:
`composeChain βf βg = []` if and only if `domUpper f < evalTotal g (domLower g)`. -/
theorem composeChain_eq_nil_iff_domUpper_lt {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hf_ne : f.Dom.Nonempty) (hg_ne : g.Dom.Nonempty)
    (hH : MeetsDomainHyp f g) (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g) :
    composeChain βf βg = [] ↔ domUpper f < evalTotal g (domLower g) := by
  obtain ⟨hf_ch, rfl⟩ := representsChain_iff.1 hβf
  obtain ⟨hg_ch, rfl⟩ := representsChain_iff.1 hβg
  have hβf_ne : βf ≠ [] := fun h ↦ by simp [h] at hf_ne
  have hβg_ne : βg ≠ [] := fun h ↦ by simp [h] at hg_ne
  have haf := (hf_ch.fst_mem_Icc hβf_ne (List.head_mem hβf_ne)).2
  have hag := (hg_ch.fst_mem_Icc hβg_ne (List.head_mem hβg_ne)).2
  rw [composeChain_eq_nil_iff_dom_comp_eq_empty hf_ch hg_ch hH,
    domUpper_of_dom_eq_Icc haf (dom_selectedFun_of_ne_nil hβf_ne),
    domLower_of_dom_eq_Icc hag (dom_selectedFun_of_ne_nil hβg_ne)]
  obtain ⟨_, _, hlt_iff_val, hlt_iff_dom⟩ :=
    lo_eq_and_empty_iff_of_meetsDomainHyp hf_ch hβf_ne hg_ch hβg_ne hH
  exact hlt_iff_dom.symm.trans hlt_iff_val

/-- Complete exact composition specification under `(H)`: `composeChain βf βg` returns `[]` iff
`f.comp g = emptyPFun`, represents `f.comp g`, has at most `βf.length + βg.length` breakpoints,
and executes at most `βf.length + βg.length` value-axis sweep events. -/
theorem exact_composition_of_representsChain {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hH : MeetsDomainHyp f g) (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g) :
    (composeChain βf βg = [] ↔ f.comp g = emptyPFun) ∧
      RepresentsChain (composeChain βf βg) (f.comp g) ∧
      (composeChain βf βg).length ≤ βf.length + βg.length ∧
      composeEventCount βf βg ≤ βf.length + βg.length :=
  ⟨composeChain_eq_nil_iff hH hβf hβg, representsChain_composeChain hH hβf hβg,
    length_composeChain_le βf βg, composeEventCount_le βf βg⟩

/-- Continuous jump-free specialization under `(H)`: when `βf` and `βg` represent `f` and `g`
without vertical runs, `composeChain βf βg` represents `f.comp g`, carries no vertical run, and
every sweep event gathers a single outer ordinate (`ys.tail = []`). -/
theorem representsChain_and_hasNoVerticalRun_composeChain {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hH : MeetsDomainHyp f g) (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g)
    (hnvf : HasNoVerticalRun βf) (hnvg : HasNoVerticalRun βg) :
    RepresentsChain (composeChain βf βg) (f.comp g) ∧
      HasNoVerticalRun (composeChain βf βg) ∧
      ∀ e ∈ composeEvents βf βg, e.ys.length = 1 ∧ e.ys.tail = [] :=
  ⟨representsChain_composeChain hH hβf hβg,
    hasNoVerticalRun_composeChain hnvf (representsChain_iff.1 hβg).1 hnvg,
    fun _ he ↦ length_ys_eq_one_of_mem_composeEvents hnvf (representsChain_iff.1 hβg).1 he⟩


end Papers.arxiv_2609_29597
