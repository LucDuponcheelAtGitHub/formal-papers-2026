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

public import Papers.arxiv_2609_29597.CanonicalChains
public import Papers.arxiv_2609_29597.DurationMin

/-!
# Breakpoint-Chain Normalization, Exactness Neutrality, and Canonical Normal Form

Flat/vertical deduplication (`dedupFlatVertical`), trailing-vertical removal
(`dropTrailingVertical`), collinear-breakpoint removal (`dropRedundantCollinear`), full canonical
normalization (`normalizeChain`), exactness neutrality of flat/vertical deduplication for minimum
duration and optimal dispatch time, and uniqueness of the canonical normal form under standard Lean
axioms for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon, *KAYROS: An
Anytime and Exact Solver for the Time-Dependent Vehicle Routing Problem with Time Windows -
Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- **Flat/vertical deduplication and duration neutrality**:
  `dedupFlatVertical`, `isBreakpointChain_dedupFlatVertical`, `selectedFun_dedupFlatVertical`,
  `min_sub_lt_interior_of_flat_or_vertical`, `chainMinDuration_dedupFlatVertical`,
  `chainDispatchTime_dedupFlatVertical`.
- **Trailing-vertical and collinear reduction**:
  `dropTrailingVertical`, `isBreakpointChain_dropTrailingVertical`,
  `selectedFun_dropTrailingVertical`, `dropRedundantCollinear`,
  `isBreakpointChain_dropRedundantCollinear`, `selectedFun_dropRedundantCollinear`.
- **Canonical normal form**:
  `normalizeChain`, `isBreakpointChain_normalizeChain`, `selectedFun_normalizeChain`,
  `normalizeChain_eq_canonicalChain`, `normalizeChain_canonicalChain`,
  `selectedFun_eq_iff_normalizeChain_eq`, `representsChain_iff_normalizeChain_eq_canonicalChain`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `lemma:chains` (`app:taxonomy-proofs`): `dropTrailingVertical`, `dropRedundantCollinear`,
    `normalizeChain`, `isBreakpointChain_normalizeChain`, `selectedFun_normalizeChain`,
    `normalizeChain_eq_canonicalChain`, `normalizeChain_canonicalChain`,
    `selectedFun_eq_iff_normalizeChain_eq`,
    `representsChain_iff_normalizeChain_eq_canonicalChain`.
  - `app:taxonomy-exactness`, `subsec:composition`: `dedupFlatVertical`,
    `isBreakpointChain_dedupFlatVertical`, `selectedFun_dedupFlatVertical`,
    `min_sub_lt_interior_of_flat_or_vertical`, `chainMinDuration_dedupFlatVertical`,
    `chainDispatchTime_dedupFlatVertical`.

## Formalization Notes

None.
-/

public section

open Filter Set

namespace Papers.arxiv_2609_29597

/-! ### 1. Private List, Affine, and Sublist Reduction Helpers -/

private lemma affine_unique_of_two_pts {c₁ d₁ c₂ d₂ x₁ x₂ : ℝ} (hne : x₁ ≠ x₂)
    (h₁ : c₁ * x₁ + d₁ = c₂ * x₁ + d₂) (h₂ : c₁ * x₂ + d₁ = c₂ * x₂ + d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hsub : (c₁ - c₂) * (x₁ - x₂) = 0 := by linarith
  rcases mul_eq_zero.1 hsub with hc | hx
  · have hc' : c₁ = c₂ := sub_eq_zero.1 hc
    exact ⟨hc', by subst hc'; linarith⟩
  · exact False.elim (hne (sub_eq_zero.1 hx))

private lemma linearInterp_eq_affine (p q : ℝ × ℝ) :
    ∃ c d : ℝ, ∀ t : ℝ, linearInterp p q t = c * t + d := by
  refine ⟨(q.2 - p.2) / (q.1 - p.1), p.2 - p.1 * ((q.2 - p.2) / (q.1 - p.1)), fun t ↦ ?_⟩
  rw [linearInterp_def]
  ring

private lemma linearInterp_eq_of_affine {p q : ℝ × ℝ} {c d : ℝ} (hne : p.1 ≠ q.1)
    (hp : p.2 = c * p.1 + d) (hq : q.2 = c * q.1 + d) (t : ℝ) :
    linearInterp p q t = c * t + d := by
  obtain ⟨c', d', hcd'⟩ := linearInterp_eq_affine p q
  have h₁ : c' * p.1 + d' = c * p.1 + d := by rw [← hcd', linearInterp_self_left, hp]
  have h₂ : c' * q.1 + d' = c * q.1 + d := by rw [← hcd', linearInterp_self_right hne, hq]
  obtain ⟨rfl, rfl⟩ := affine_unique_of_two_pts hne h₁ h₂
  exact hcd' t

private lemma linearInterp_endpoints_of_agree_on_Ioo {p q : ℝ × ℝ} {a b c d : ℝ}
    (hpq : p.1 ≠ q.1) (hab : a < b)
    (hagree : ∀ t ∈ Set.Ioo a b, linearInterp p q t = c * t + d) :
    p.2 = c * p.1 + d ∧ q.2 = c * q.1 + d := by
  obtain ⟨c', d', hcd'⟩ := linearInterp_eq_affine p q
  let x₁ := (2 * a + b) / 3
  let x₂ := (a + 2 * b) / 3
  have hx₁ : x₁ ∈ Set.Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Set.Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hne : x₁ ≠ x₂ := by dsimp [x₁, x₂]; linarith
  obtain ⟨rfl, rfl⟩ := affine_unique_of_two_pts hne
    ((hcd' x₁).symm.trans (hagree x₁ hx₁)) ((hcd' x₂).symm.trans (hagree x₂ hx₂))
  exact ⟨by rw [← linearInterp_self_left p q, hcd' p.1],
    by rw [← linearInterp_self_right hpq, hcd' q.1]⟩

private lemma isBreakpointChain_of_sublist {γ β : List (ℝ × ℝ)}
    (hsub : List.Sublist γ β) (hβ : IsBreakpointChain β) : IsBreakpointChain γ := by
  have : IsTrans (ℝ × ℝ) fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q :=
    ⟨fun p q r hpq hqr ↦
      ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1, fun hpr ↦ by
        subst hpr
        exact hpq.2.2 (Prod.ext (le_antisymm hpq.1 hqr.1) (le_antisymm hpq.2.1 hqr.2.1))⟩⟩
  exact isBreakpointChain_iff.2 (List.isChain_iff_pairwise.2 (hβ.pairwise.sublist hsub))

private lemma filter_split_by_fst {xs : List (ℝ × ℝ)}
    (hpw : xs.Pairwise fun a b ↦ a.1 ≤ b.1) (x : ℝ) :
    xs = xs.filter (fun a ↦ decide (a.1 < x)) ++
      xs.filter (fun a ↦ decide (a.1 = x)) ++
      xs.filter (fun a ↦ decide (x < a.1)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.1 hpw
    rcases lt_trichotomy a.1 x with hlt | rfl | hgt
    · simp only [List.filter_cons, decide_eq_true hlt, decide_eq_false hlt.ne,
        decide_eq_false (not_lt_of_gt hlt), ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact congrArg (a :: ·) (ih has)
    · have hlt_nil : as.filter (fun b ↦ decide (b.1 < a.1)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb ↦ by simp [ha b hb]
      have ih' := ih has; rw [hlt_nil, List.nil_append] at ih'
      simp only [List.filter_cons, lt_irrefl, decide_false, decide_true, ↓reduceIte,
        Bool.false_eq_true, hlt_nil, List.nil_append, List.cons_append]
      exact congrArg (a :: ·) ih'
    · have hlt_nil : as.filter (fun b ↦ decide (b.1 < x)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb ↦ by simp [(lt_of_lt_of_le hgt (ha b hb)).le]
      have heq_nil : as.filter (fun b ↦ decide (b.1 = x)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb ↦ by simp [ne_of_gt (lt_of_lt_of_le hgt (ha b hb))]
      have ih' := ih has; rw [hlt_nil, heq_nil, List.nil_append, List.nil_append] at ih'
      simp only [List.filter_cons, decide_eq_false (not_lt_of_gt hgt),
        decide_eq_false (ne_of_gt hgt), decide_eq_true hgt, ↓reduceIte, Bool.false_eq_true,
        hlt_nil, heq_nil, List.nil_append]
      exact congrArg (a :: ·) ih'

private lemma nodup_append_cons_inj {α : Type*} {l₁ r₁ l₂ r₂ : List α} {a : α}
    (hnd : (l₁ ++ a :: r₁).Nodup) (heq : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    rcases l₂ with _ | ⟨b, bs⟩
    · simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.2⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq; rw [List.nil_append, List.nodup_cons] at hnd
      exact False.elim (hnd.1 (htail ▸ List.mem_append_right _ List.mem_cons_self))
  | cons x xs ih =>
    rcases l₂ with _ | ⟨y, ys⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq; rw [List.cons_append, List.nodup_cons] at hnd
      exact False.elim (hnd.1 (List.mem_append_right _ List.mem_cons_self))
    · simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq; rw [List.cons_append, List.nodup_cons] at hnd
      obtain ⟨rfl, rfl⟩ := ih hnd.2 htail; exact ⟨rfl, rfl⟩

private lemma eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℝ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    rcases l₂ with _ | ⟨y, _⟩
    · rfl
    · exact False.elim (List.not_mem_nil ((hmem y).2 List.mem_cons_self))
  | cons x xs ih =>
    rcases l₂ with _ | ⟨y, ys⟩
    · exact False.elim (List.not_mem_nil ((hmem x).1 List.mem_cons_self))
    · obtain ⟨hx_lt, hxs_pw⟩ := List.pairwise_cons.1 h₁
      obtain ⟨hy_lt, hys_pw⟩ := List.pairwise_cons.1 h₂
      have hxy : x = y := by
        rcases List.mem_cons.1 ((hmem x).1 List.mem_cons_self) with hxy | hx_ys
        · exact hxy
        · rcases List.mem_cons.1 ((hmem y).2 List.mem_cons_self) with hyx | hy_xs
          · exact hyx.symm
          · exact False.elim ((hx_lt y hy_xs).not_gt (hy_lt x hx_ys))
      subst hxy
      refine congrArg (x :: ·) (ih hxs_pw hys_pw fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
      · exact (List.mem_cons.1 ((hmem z).1 (List.mem_cons_of_mem x hz))).resolve_left
          (hx_lt z hz).ne'
      · exact (List.mem_cons.1 ((hmem z).2 (List.mem_cons_of_mem x hz))).resolve_left
          (hy_lt z hz).ne'

private noncomputable def dropCondStep (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (p : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [p]
  | [q] => [p, q]
  | q :: r :: rest =>
    if @Decidable.decide (cond p q r) (Classical.propDecidable _) then
      dropCondStep cond p (r :: rest)
    else p :: q :: r :: rest

private noncomputable def dropCond (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop) :
    List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: xs => dropCondStep cond p (dropCond cond xs)

private lemma dropCondStep_sublist (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (p : ℝ × ℝ) (xs : List (ℝ × ℝ)) : List.Sublist (dropCondStep cond p xs) (p :: xs) := by
  classical
  match xs with
  | [] | [_] => simp [dropCondStep]
  | q :: r :: rest =>
    rw [dropCondStep]; split_ifs
    · exact (dropCondStep_sublist cond p (r :: rest)).trans
        (List.Sublist.cons_cons p (List.Sublist.cons q (List.Sublist.refl _)))
    · exact List.Sublist.refl _

private lemma dropCond_sublist (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (β : List (ℝ × ℝ)) : List.Sublist (dropCond cond β) β := by
  induction β with
  | nil => simp [dropCond]
  | cons p xs ih =>
    exact (dropCondStep_sublist cond p (dropCond cond xs)).trans (List.Sublist.cons_cons p ih)

private lemma dropCondStep_head_ne_nil (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (p : ℝ × ℝ) (xs : List (ℝ × ℝ)) :
    ∃ hne : dropCondStep cond p xs ≠ [], (dropCondStep cond p xs).head hne = p := by
  classical
  match xs with
  | [] | [_] => exact ⟨List.cons_ne_nil _ _, rfl⟩
  | q :: r :: rest =>
    rw [dropCondStep]; split_ifs
    · exact dropCondStep_head_ne_nil cond p (r :: rest)
    · exact ⟨List.cons_ne_nil _ _, rfl⟩

private def NoConsecutiveTriple (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (xs : List (ℝ × ℝ)) : Prop :=
  ∀ l₁ p q r l₂, xs = l₁ ++ p :: q :: r :: l₂ → ¬ cond p q r

private lemma dropCondStep_noConsecutiveTriple (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (p : ℝ × ℝ) {xs : List (ℝ × ℝ)} (hxs : NoConsecutiveTriple cond xs) :
    NoConsecutiveTriple cond (dropCondStep cond p xs) := by
  classical
  match xs with
  | [] | [_] =>
    intro l₁ a b c l₂ h; have hlen := congrArg List.length h; simp [dropCondStep] at hlen; omega
  | q :: r :: rest =>
    rw [dropCondStep]; split_ifs with hc
    · exact dropCondStep_noConsecutiveTriple cond p fun l₁ a b c l₂ h ↦
        hxs (q :: l₁) a b c l₂ (by simp [h])
    · intro l₁ a b c l₂ h
      rcases l₁ with _ | ⟨x, l₁'⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl, _⟩ := h; exact fun hcond ↦ hc (decide_eq_true hcond)
      · simp only [List.cons_append, List.cons.injEq] at h; exact hxs l₁' a b c l₂ h.2

private lemma dropCond_noConsecutiveTriple (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (β : List (ℝ × ℝ)) : NoConsecutiveTriple cond (dropCond cond β) := by
  induction β with
  | nil => intro l₁ _ _ _ l₂ h; simp [dropCond] at h
  | cons p xs ih => exact dropCondStep_noConsecutiveTriple cond p ih

private lemma evalTotal_selectedFun_cons_of_head_le {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (hβ : IsBreakpointChain (p :: L)) (hneL : L ≠ []) {t : ℝ}
    (ht : p.1 < t) (ht_tail : (L.head hneL).1 ≤ t) (ht_dom : t ∈ (selectedFun L).Dom) :
    evalTotal (selectedFun (p :: L)) t = evalTotal (selectedFun L) t := by
  have hL : IsBreakpointChain L :=
    isBreakpointChain_of_sublist (List.Sublist.cons p (List.Sublist.refl _)) hβ
  have hsp := filter_split_by_fst (hL.pairwise_le.imp fun h ↦ h.1) t
  set A := L.filter (fun a ↦ decide (a.1 < t))
  set M := L.filter (fun a ↦ decide (a.1 = t))
  set B := L.filter (fun a ↦ decide (t < a.1))
  have hA_lt : ∀ a ∈ A, a.1 < t := fun a ha ↦ of_decide_eq_true (List.mem_filter.1 ha).2
  by_cases hM : M = []
  · have hAB : L = A ++ B := by simpa [hM] using hsp
    have hA_ne : A ≠ [] := fun hnil ↦ by
      have hlt' : (L.head hneL).1 < t := lt_of_le_of_ne ht_tail fun heq ↦ by
        simpa [heq] using List.filter_eq_nil_iff.1 hM _ (List.head_mem hneL)
      simpa [hlt'] using List.filter_eq_nil_iff.1 hnil _ (List.head_mem hneL)
    have hB_ne : B ≠ [] := fun hnil ↦ by
      rw [dom_selectedFun_of_ne_nil hneL] at ht_dom
      have hgt' : t < (L.getLast hneL).1 := lt_of_le_of_ne ht_dom.2 fun heq ↦ by
        simpa [heq.symm] using List.filter_eq_nil_iff.1 hM _ (List.getLast_mem hneL)
      simpa [hgt'] using List.filter_eq_nil_iff.1 hnil _ (List.getLast_mem hneL)
    set u := A.getLast hA_ne; set v := B.head hB_ne
    have hu_lt : u.1 < t := hA_lt u (List.getLast_mem hA_ne)
    have hv_gt : t < v.1 := of_decide_eq_true (List.mem_filter.1 (List.head_mem hB_ne)).2
    have hL_sp : L = A.dropLast ++ u :: v :: B.tail := by
      rw [hAB, ← List.dropLast_append_getLast hA_ne, ← List.cons_head_tail hB_ne]
      simp [u, v, List.append_assoc]
    have hpL_sp : p :: L = (p :: A.dropLast) ++ u :: v :: B.tail := by rw [hL_sp]; rfl
    rw [evalTotal_selectedFun_between hβ hpL_sp ⟨hu_lt, hv_gt⟩,
      evalTotal_selectedFun_between hL hL_sp ⟨hu_lt, hv_gt⟩]
  · let s := M.head hM
    have hsx : s.1 = t := of_decide_eq_true (List.mem_filter.1 (List.head_mem hM)).2
    have hL_sp : L = A ++ s :: (M.tail ++ B) := by
      conv_lhs => rw [hsp, List.append_assoc, ← List.cons_head_tail hM, List.cons_append]
    have hpL_sp : p :: L = (p :: A) ++ s :: (M.tail ++ B) := by rw [hL_sp]; rfl
    have h1 := evalTotal_selectedFun_at_first hβ hpL_sp fun a ha ↦ by
      rcases List.mem_cons.1 ha with rfl | haA <;> [exact hsx ▸ ht; exact hsx ▸ hA_lt a haA]
    have h2 := evalTotal_selectedFun_at_first hL hL_sp (hsx.symm ▸ hA_lt)
    rw [hsx] at h1 h2; rw [h1, h2]

private lemma selectedFun_prepend_eq_of_tail {p : ℝ × ℝ} {L₁ L₂ : List (ℝ × ℝ)}
    (h₁ : IsBreakpointChain (p :: L₁)) (h₂ : IsBreakpointChain (p :: L₂))
    (hs : selectedFun L₁ = selectedFun L₂) (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ [])
    (hhead : L₁.head hne₁ = L₂.head hne₂) :
    selectedFun (p :: L₁) = selectedFun (p :: L₂) := by
  have h₁_tail : IsBreakpointChain L₁ :=
    isBreakpointChain_of_sublist (List.Sublist.cons p (List.Sublist.refl _)) h₁
  have h₂_tail : IsBreakpointChain L₂ :=
    isBreakpointChain_of_sublist (List.Sublist.cons p (List.Sublist.refl _)) h₂
  have hlast_eq : (L₁.getLast hne₁).1 = (L₂.getLast hne₂).1 := by
    have hdom := congrArg PFun.Dom hs
    rw [dom_selectedFun_of_ne_nil hne₁, dom_selectedFun_of_ne_nil hne₂] at hdom
    exact le_antisymm (hdom ▸ h₁_tail.fst_mem_Icc hne₁ (List.getLast_mem hne₁)).2
      (hdom.symm ▸ h₂_tail.fst_mem_Icc hne₂ (List.getLast_mem hne₂)).2
  have hdom : (selectedFun (p :: L₁)).Dom = (selectedFun (p :: L₂)).Dom := by
    rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _),
      dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)]
    simp [List.getLast_cons hne₁, List.getLast_cons hne₂, hlast_eq]
  refine ext_dom_evalTotal.2 ⟨hdom, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc p.1 (L₁.getLast hne₁).1 := by
    rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)] at ht
    simpa [List.getLast_cons hne₁] using ht
  rcases eq_or_lt_of_le ht_Icc.1 with rfl | hpt
  · exact (evalTotal_selectedFun_head h₁ (List.cons_ne_nil _ _)).trans
      (evalTotal_selectedFun_head h₂ (List.cons_ne_nil _ _)).symm
  · by_cases htl : t < (L₁.head hne₁).1
    · have hsp₁ : p :: L₁ = [] ++ p :: L₁.head hne₁ :: L₁.tail := by simp [List.cons_head_tail hne₁]
      have hsp₂ : p :: L₂ = [] ++ p :: L₂.head hne₂ :: L₂.tail := by simp [List.cons_head_tail hne₂]
      rw [evalTotal_selectedFun_between h₁ hsp₁ ⟨hpt, htl⟩,
        evalTotal_selectedFun_between h₂ hsp₂ ⟨hpt, hhead ▸ htl⟩, hhead]
    · have hge : (L₁.head hne₁).1 ≤ t := not_lt.1 htl
      have ht_dom₁ : t ∈ (selectedFun L₁).Dom :=
        (dom_selectedFun_of_ne_nil hne₁).symm ▸ ⟨hge, ht_Icc.2⟩
      have ht_dom₂ : t ∈ (selectedFun L₂).Dom :=
        (dom_selectedFun_of_ne_nil hne₂).symm ▸ ⟨hhead ▸ hge, hlast_eq ▸ ht_Icc.2⟩
      rw [evalTotal_selectedFun_cons_of_head_le h₁ hne₁ hpt hge ht_dom₁,
        evalTotal_selectedFun_cons_of_head_le h₂ hne₂ hpt (hhead ▸ hge) ht_dom₂, hs]

private lemma selectedFun_cons_cons_of_redundant {p q r : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hβ : IsBreakpointChain (p :: q :: r :: rest))
    (hred : (p.1 = q.1 ∧ q.1 = r.1) ∨ (p.1 < q.1 ∧ q.1 < r.1 ∧ linearInterp p r q.1 = q.2)) :
    selectedFun (p :: r :: rest) = selectedFun (p :: q :: r :: rest) := by
  have hqr_chain : IsBreakpointChain (q :: r :: rest) :=
    isBreakpointChain_of_sublist (List.Sublist.cons p (List.Sublist.refl _)) hβ
  have hβ' : IsBreakpointChain (p :: r :: rest) :=
    isBreakpointChain_of_sublist
      (List.Sublist.cons_cons p (List.Sublist.cons q (List.Sublist.refl _))) hβ
  have hdom : (selectedFun (p :: r :: rest)).Dom = (selectedFun (p :: q :: r :: rest)).Dom := by
    rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _),
      dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)]
    simp [List.getLast_cons (List.cons_ne_nil _ _)]
  refine ext_dom_evalTotal.2 ⟨hdom, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc p.1 ((r :: rest).getLast (List.cons_ne_nil _ _)).1 := by
    rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)] at ht
    simpa [List.getLast_cons (List.cons_ne_nil _ _)] using ht
  rcases eq_or_lt_of_le ht_Icc.1 with rfl | hpt
  · exact (evalTotal_selectedFun_head hβ' (List.cons_ne_nil _ _)).trans
      (evalTotal_selectedFun_head hβ (List.cons_ne_nil _ _)).symm
  · rcases hred with ⟨hpq1, hqr1⟩ | ⟨hpq1, hqr1, hlin⟩
    · have hrt : r.1 < t := hpq1.trans hqr1 ▸ hpt
      have hqt : q.1 < t := hpq1 ▸ hpt
      have ht_dom_r : t ∈ (selectedFun (r :: rest)).Dom :=
        (dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)).symm ▸ ⟨hrt.le, ht_Icc.2⟩
      have ht_dom_qr : t ∈ (selectedFun (q :: r :: rest)).Dom := by
        rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)]
        simp [List.getLast_cons (List.cons_ne_nil _ _), hqt.le, ht_Icc.2]
      rw [evalTotal_selectedFun_cons_of_head_le hβ' (List.cons_ne_nil _ _) hpt hrt.le ht_dom_r,
        evalTotal_selectedFun_cons_of_head_le hβ (List.cons_ne_nil _ _) hpt hqt.le ht_dom_qr,
        evalTotal_selectedFun_cons_of_head_le hqr_chain (List.cons_ne_nil _ _) hqt hrt.le ht_dom_r]
    · rcases lt_trichotomy t q.1 with htq | rfl | hqt
      · rw [evalTotal_selectedFun_between hβ' (β₁ := []) (β₂ := rest) rfl ⟨hpt, htq.trans hqr1⟩,
          evalTotal_selectedFun_between hβ (β₁ := []) (β₂ := r :: rest) rfl ⟨hpt, htq⟩]
        obtain ⟨c, d, hcd⟩ := linearInterp_eq_affine p r
        rw [hcd t, linearInterp_eq_of_affine hpq1.ne
          (by rw [← hcd p.1, linearInterp_self_left]) (by rw [← hlin, hcd q.1]) t]
      · rw [evalTotal_selectedFun_between hβ' (β₁ := []) (β₂ := rest) rfl ⟨hpq1, hqr1⟩,
          evalTotal_selectedFun_at_first hβ (β₁ := [p]) (β₂ := r :: rest) rfl
            (fun a ha ↦ by simp only [List.mem_singleton.1 ha, hpq1]), hlin]
      · rcases lt_or_ge t r.1 with htr | hrt
        · rw [evalTotal_selectedFun_between hβ' (β₁ := []) (β₂ := rest) rfl ⟨hpq1.trans hqt, htr⟩,
            evalTotal_selectedFun_between hβ (β₁ := [p]) (β₂ := rest) rfl ⟨hqt, htr⟩]
          obtain ⟨c, d, hcd⟩ := linearInterp_eq_affine p r
          rw [hcd t, linearInterp_eq_of_affine hqr1.ne (by rw [← hlin, hcd q.1])
            (by rw [← hcd r.1, linearInterp_self_right (hpq1.trans hqr1).ne]) t]
        · have ht_dom_r : t ∈ (selectedFun (r :: rest)).Dom :=
            (dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)).symm ▸ ⟨hrt, ht_Icc.2⟩
          have ht_dom_qr : t ∈ (selectedFun (q :: r :: rest)).Dom := by
            rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)]
            simp [List.getLast_cons (List.cons_ne_nil _ _), hqr1.le.trans hrt, ht_Icc.2]
          rw [evalTotal_selectedFun_cons_of_head_le hβ' (List.cons_ne_nil _ _) hpt hrt ht_dom_r,
            evalTotal_selectedFun_cons_of_head_le hβ (List.cons_ne_nil _ _) hpt
              (hqr1.le.trans hrt) ht_dom_qr,
            evalTotal_selectedFun_cons_of_head_le hqr_chain (List.cons_ne_nil _ _) hqt hrt ht_dom_r]

private lemma dropCondStep_selectedFun_eq (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (hcond : ∀ p q r : ℝ × ℝ, p.1 ≤ q.1 → p.2 ≤ q.2 → p ≠ q → q.1 ≤ r.1 → q.2 ≤ r.2 → q ≠ r →
      cond p q r → (p.1 = q.1 ∧ q.1 = r.1) ∨ (p.1 < q.1 ∧ q.1 < r.1 ∧ linearInterp p r q.1 = q.2))
    (p : ℝ × ℝ) {xs : List (ℝ × ℝ)} (hchain : IsBreakpointChain (p :: xs)) :
    selectedFun (dropCondStep cond p xs) = selectedFun (p :: xs) := by
  classical
  match xs with
  | [] | [_] => simp [dropCondStep]
  | q :: r :: rest =>
    have hpw := List.pairwise_cons.1 hchain.pairwise
    have hpq := hpw.1 q List.mem_cons_self
    have hqr := (List.pairwise_cons.1 hpw.2).1 r List.mem_cons_self
    have hpr_chain : IsBreakpointChain (p :: r :: rest) :=
      isBreakpointChain_of_sublist
        (List.Sublist.cons_cons p (List.Sublist.cons q (List.Sublist.refl _))) hchain
    rw [dropCondStep]; split_ifs with hc
    · rw [dropCondStep_selectedFun_eq cond hcond p hpr_chain]
      exact selectedFun_cons_cons_of_redundant hchain
        (hcond p q r hpq.1 hpq.2.1 hpq.2.2 hqr.1 hqr.2.1 hqr.2.2 (of_decide_eq_true hc))
    · rfl

private lemma dropCond_selectedFun_eq (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (hcond : ∀ p q r : ℝ × ℝ, p.1 ≤ q.1 → p.2 ≤ q.2 → p ≠ q → q.1 ≤ r.1 → q.2 ≤ r.2 → q ≠ r →
      cond p q r → (p.1 = q.1 ∧ q.1 = r.1) ∨ (p.1 < q.1 ∧ q.1 < r.1 ∧ linearInterp p r q.1 = q.2))
    {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    selectedFun (dropCond cond β) = selectedFun β := by
  induction β with
  | nil => simp [dropCond]
  | cons p xs ih =>
    rcases xs with _ | ⟨q, tail⟩
    · simp [dropCond, dropCondStep]
    · have hqt_chain : IsBreakpointChain (q :: tail) :=
        isBreakpointChain_of_sublist (List.Sublist.cons p (List.Sublist.refl _)) hβ
      have hcons_chain : IsBreakpointChain (p :: dropCond cond (q :: tail)) :=
        isBreakpointChain_of_sublist
          (List.Sublist.cons_cons p (dropCond_sublist cond (q :: tail))) hβ
      obtain ⟨hne', hhead⟩ := dropCondStep_head_ne_nil cond q (dropCond cond tail)
      rw [dropCond, dropCondStep_selectedFun_eq cond hcond p hcons_chain]
      exact selectedFun_prepend_eq_of_tail hcons_chain hβ (ih hqt_chain)
        hne' (List.cons_ne_nil _ _) hhead

/-! ### 2. Flat/Vertical Deduplication and Duration Neutrality -/

/-- Recursively removes interior breakpoints of horizontal plateaus (`p.2 = q.2 ∧ q.2 = r.2`) and
vertical runs (`p.1 = q.1 ∧ q.1 = r.1`) from a breakpoint list. -/
noncomputable def dedupFlatVertical (β : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  dropCond (fun p q r ↦ (p.1 = q.1 ∧ q.1 = r.1) ∨ (p.2 = q.2 ∧ q.2 = r.2)) β

@[simp, grind =]
theorem dedupFlatVertical_nil : dedupFlatVertical [] = [] := by rfl

@[simp, grind =]
theorem dedupFlatVertical_singleton (p : ℝ × ℝ) : dedupFlatVertical [p] = [p] := by rfl

@[simp, grind =]
theorem dedupFlatVertical_pair (p q : ℝ × ℝ) : dedupFlatVertical [p, q] = [p, q] := by rfl

/-- `dedupFlatVertical` preserves `IsBreakpointChain`. -/
theorem isBreakpointChain_dedupFlatVertical {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    IsBreakpointChain (dedupFlatVertical β) :=
  isBreakpointChain_of_sublist (dropCond_sublist _ β) hβ

/-- `dedupFlatVertical` preserves the selected partial function `selectedFun β`. -/
theorem selectedFun_dedupFlatVertical {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    selectedFun (dedupFlatVertical β) = selectedFun β := by
  refine dropCond_selectedFun_eq _ (fun p q r hpq1 _ hpqne hqr1 _ hqrne h ↦ ?_) hβ
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · refine Or.inr ⟨lt_of_le_of_ne hpq1 fun h1' ↦ hpqne (Prod.ext h1' h1),
      lt_of_le_of_ne hqr1 fun h2' ↦ hqrne (Prod.ext h2' h2), ?_⟩
    rw [linearInterp_def, h1, h2, sub_self, mul_zero, add_zero]

/-- On any horizontal plateau (`p.2 = q.2 = r.2`) or vertical run (`p.1 = q.1 = r.1`) inside a
breakpoint chain, the breakpoint duration `y - x` at the interior point `q` is strictly larger than
`min (p.2 - p.1) (r.2 - r.1)`, so the minimum duration is never attained at `q`. -/
theorem min_sub_lt_interior_of_flat_or_vertical {β l₁ l₂ : List (ℝ × ℝ)} {p q r : ℝ × ℝ}
    (hβ : IsBreakpointChain β) (hsplit : β = l₁ ++ p :: q :: r :: l₂)
    (hrun : (p.1 = q.1 ∧ q.1 = r.1) ∨ (p.2 = q.2 ∧ q.2 = r.2)) :
    min (p.2 - p.1) (r.2 - r.1) < q.2 - q.1 := by
  have hpqr := hsplit ▸ hβ.pairwise
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hpqr
  have hpq := hpqr.2.1.1 q List.mem_cons_self
  have hqr := hpqr.2.1.2.1 r List.mem_cons_self
  rcases hrun with ⟨hx1, _⟩ | ⟨_, hy2⟩
  · have hy_lt : p.2 < q.2 := lt_of_le_of_ne hpq.2.1 fun hy ↦ hpq.2.2 (Prod.ext hx1 hy)
    exact (min_le_left _ _).trans_lt (by linarith)
  · have hx_lt : q.1 < r.1 := lt_of_le_of_ne hqr.1 fun hx ↦ hqr.2.2 (Prod.ext hx hy2)
    exact (min_le_right _ _).trans_lt (by linarith)

/-- Flat/vertical deduplication is exactness-neutral for `chainMinDuration` on any breakpoint
chain. -/
theorem chainMinDuration_dedupFlatVertical {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    chainMinDuration (dedupFlatVertical β) = chainMinDuration β :=
  chainMinDuration_eq_of_selectedFun_eq (isBreakpointChain_dedupFlatVertical hβ) hβ
    (selectedFun_dedupFlatVertical hβ)

/-- Flat/vertical deduplication is exactness-neutral for `chainDispatchTime` on any breakpoint
chain. -/
theorem chainDispatchTime_dedupFlatVertical {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    chainDispatchTime (dedupFlatVertical β) = chainDispatchTime β :=
  chainDispatchTime_eq_of_selectedFun_eq (isBreakpointChain_dedupFlatVertical hβ) hβ
    (selectedFun_dedupFlatVertical hβ)

/-! ### 3. Trailing-Vertical Removal, Collinear Reduction, and Full Normalization -/

/-- Drops a redundant trailing vertical run from the right endpoint of a breakpoint list. -/
noncomputable def dropTrailingVertical : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: rest =>
    match dropTrailingVertical (q :: rest) with
    | [r] => if p.1 = r.1 then [p] else [p, r]
    | res => p :: res

@[simp, grind =]
theorem dropTrailingVertical_nil : dropTrailingVertical [] = [] := by rfl

@[simp, grind =]
theorem dropTrailingVertical_singleton (p : ℝ × ℝ) : dropTrailingVertical [p] = [p] := by rfl

theorem dropTrailingVertical_pair (p q : ℝ × ℝ) :
    dropTrailingVertical [p, q] = if p.1 = q.1 then [p] else [p, q] := by rfl

/-- Recursively removes interior collinear breakpoints (`p.1 < q.1 < r.1` with
`linearInterp p r q.1 = q.2`) from a breakpoint list. -/
noncomputable def dropRedundantCollinear (β : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  dropCond (fun p q r ↦ p.1 < q.1 ∧ q.1 < r.1 ∧ linearInterp p r q.1 = q.2) β

@[simp, grind =]
theorem dropRedundantCollinear_nil : dropRedundantCollinear [] = [] := by rfl

@[simp, grind =]
theorem dropRedundantCollinear_singleton (p : ℝ × ℝ) : dropRedundantCollinear [p] = [p] := by rfl

@[simp, grind =]
theorem dropRedundantCollinear_pair (p q : ℝ × ℝ) :
    dropRedundantCollinear [p, q] = [p, q] := by rfl

/-- Full canonical normalization of a breakpoint list `β`: removes flat and vertical interior
breakpoints, drops any trailing vertical run, and removes redundant sloped collinear points. -/
noncomputable def normalizeChain (β : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  dropRedundantCollinear (dropTrailingVertical (dedupFlatVertical β))

theorem normalizeChain_def :
    normalizeChain = fun β ↦
      dropRedundantCollinear (dropTrailingVertical (dedupFlatVertical β)) := by rfl

theorem normalizeChain_eq (β : List (ℝ × ℝ)) :
    normalizeChain β = dropRedundantCollinear (dropTrailingVertical (dedupFlatVertical β)) := by
  rfl

@[simp, grind =]
theorem normalizeChain_nil : normalizeChain [] = [] := by rfl

@[simp, grind =]
theorem normalizeChain_singleton (p : ℝ × ℝ) : normalizeChain [p] = [p] := by rfl

theorem normalizeChain_pair (p q : ℝ × ℝ) :
    normalizeChain [p, q] = if p.1 = q.1 then [p] else [p, q] := by
  rw [normalizeChain_eq, dedupFlatVertical_pair, dropTrailingVertical_pair]
  split_ifs <;> simp

private lemma dropTrailingVertical_sublist (β : List (ℝ × ℝ)) :
    List.Sublist (dropTrailingVertical β) β := by
  induction β with
  | nil => simp
  | cons p rest ih =>
    rcases rest with _ | ⟨q, tail⟩
    · simp
    · rw [dropTrailingVertical]
      rcases hmatch : dropTrailingVertical (q :: tail) with _ | ⟨r, _ | ⟨s, ss⟩⟩
      · exact List.Sublist.cons_cons p (hmatch ▸ ih)
      · rw [hmatch] at ih; dsimp only; split_ifs
        · exact List.Sublist.cons_cons p (List.nil_sublist _)
        · exact List.Sublist.cons_cons p ih
      · rw [hmatch] at ih; exact List.Sublist.cons_cons p ih

private lemma dropTrailingVertical_head_ne_nil (p : ℝ × ℝ) (xs : List (ℝ × ℝ)) :
    ∃ hne : dropTrailingVertical (p :: xs) ≠ [],
      (dropTrailingVertical (p :: xs)).head hne = p := by
  induction xs generalizing p with
  | nil => exact ⟨List.cons_ne_nil _ _, rfl⟩
  | cons q rest ih =>
    rw [dropTrailingVertical]; obtain ⟨hne_t, _⟩ := ih q
    rcases hmatch : dropTrailingVertical (q :: rest) with _ | ⟨r, _ | ⟨s, ss⟩⟩
    · exact False.elim (hne_t hmatch)
    · dsimp only; split_ifs <;> exact ⟨List.cons_ne_nil _ _, rfl⟩
    · exact ⟨List.cons_ne_nil _ _, rfl⟩

private lemma dropTrailingVertical_last_fst (xs : List (ℝ × ℝ)) (hne : xs ≠ []) :
    ∃ hne' : dropTrailingVertical xs ≠ [],
      ((dropTrailingVertical xs).getLast hne').1 = (xs.getLast hne).1 := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons p rest ih =>
    rcases rest with _ | ⟨q, tail⟩
    · exact ⟨List.cons_ne_nil _ _, rfl⟩
    · rw [dropTrailingVertical]; obtain ⟨hne_t, hl⟩ := ih (List.cons_ne_nil _ _)
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      rcases hmatch : dropTrailingVertical (q :: tail) with _ | ⟨r, _ | ⟨s, ss⟩⟩
      · exact False.elim (hne_t hmatch)
      · have hl' : r.1 = ((q :: tail).getLast (List.cons_ne_nil _ _)).1 := by
          simpa only [hmatch, List.getLast_singleton] using hl
        dsimp only; split_ifs with hp_eq
        · exact ⟨List.cons_ne_nil _ _, by simp [hp_eq, hl']⟩
        · exact ⟨List.cons_ne_nil _ _, by simp [hl']⟩
      · have hl' : ((r :: s :: ss).getLast (List.cons_ne_nil _ _)).1 =
            ((q :: tail).getLast (List.cons_ne_nil _ _)).1 := by simpa only [hmatch] using hl
        exact ⟨List.cons_ne_nil _ _, by rw [List.getLast_cons (List.cons_ne_nil _ _), ← hl']⟩

/-- `dropTrailingVertical` preserves `IsBreakpointChain`. -/
theorem isBreakpointChain_dropTrailingVertical {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    IsBreakpointChain (dropTrailingVertical β) :=
  isBreakpointChain_of_sublist (dropTrailingVertical_sublist β) hβ

/-- `dropTrailingVertical` preserves `selectedFun β` on any breakpoint chain. -/
theorem selectedFun_dropTrailingVertical {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    selectedFun (dropTrailingVertical β) = selectedFun β := by
  induction β with
  | nil => simp
  | cons p rest ih =>
    rcases rest with _ | ⟨q, tail⟩
    · simp
    · have hpw := List.pairwise_cons.1 hβ.pairwise
      have hqt_chain : IsBreakpointChain (q :: tail) :=
        isBreakpointChain_of_sublist (List.Sublist.cons p (List.Sublist.refl _)) hβ
      have ih_eq := ih hqt_chain
      obtain ⟨hne_t, hhead_t⟩ := dropTrailingVertical_head_ne_nil q tail
      have hdtv_chain := isBreakpointChain_dropTrailingVertical hqt_chain
      rw [dropTrailingVertical]
      rcases hmatch : dropTrailingVertical (q :: tail) with _ | ⟨r, _ | ⟨s, ss⟩⟩
      · exact False.elim (hne_t hmatch)
      · have hreq : r = q := by simpa only [hmatch, List.head_cons] using hhead_t
        subst hreq; rw [hmatch] at ih_eq; dsimp only; split_ifs with hp_eq
        · obtain ⟨_, hl⟩ := dropTrailingVertical_last_fst (r :: tail) (List.cons_ne_nil _ _)
          have hlast_eq : r.1 = ((r :: tail).getLast (List.cons_ne_nil _ _)).1 := by
            simpa [hmatch] using hl
          have hdom_eq : (selectedFun [p]).Dom = (selectedFun (p :: r :: tail)).Dom := by
            rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _),
              dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)]
            simp [List.getLast_cons (List.cons_ne_nil _ _), ← hlast_eq, ← hp_eq]
          refine ext_dom_evalTotal.2 ⟨hdom_eq, fun t ht ↦ ?_⟩
          rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)] at ht
          have htp : t = p.1 := le_antisymm ht.2 ht.1; subst htp
          exact (evalTotal_selectedFun_head (isBreakpointChain_singleton p)
            (List.cons_ne_nil _ _)).trans
            (evalTotal_selectedFun_head hβ (List.cons_ne_nil _ _)).symm
        · exact selectedFun_prepend_eq_of_tail
            (isBreakpointChain_iff.2 (List.isChain_pair.2 (hpw.1 r List.mem_cons_self)))
            hβ ih_eq (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl
      · have hreq : r = q := by simpa only [hmatch, List.head_cons] using hhead_t
        subst hreq; rw [hmatch] at hdtv_chain ih_eq
        have hcons_chain : IsBreakpointChain (p :: r :: s :: ss) :=
          isBreakpointChain_iff.2 (List.isChain_cons_cons.2
            ⟨hpw.1 r List.mem_cons_self, isBreakpointChain_iff.1 hdtv_chain⟩)
        exact selectedFun_prepend_eq_of_tail hcons_chain hβ ih_eq
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl

/-- `dropRedundantCollinear` preserves `IsBreakpointChain`. -/
theorem isBreakpointChain_dropRedundantCollinear {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    IsBreakpointChain (dropRedundantCollinear β) :=
  isBreakpointChain_of_sublist (dropCond_sublist _ β) hβ

/-- `dropRedundantCollinear` preserves `selectedFun β` on any breakpoint chain. -/
theorem selectedFun_dropRedundantCollinear {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    selectedFun (dropRedundantCollinear β) = selectedFun β :=
  dropCond_selectedFun_eq _ (fun _ _ _ _ _ _ _ _ _ h ↦ Or.inr h) hβ

/-- `normalizeChain` preserves `IsBreakpointChain`. -/
theorem isBreakpointChain_normalizeChain {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    IsBreakpointChain (normalizeChain β) :=
  isBreakpointChain_dropRedundantCollinear
    (isBreakpointChain_dropTrailingVertical (isBreakpointChain_dedupFlatVertical hβ))

/-- `normalizeChain` preserves `selectedFun β` on any breakpoint chain. -/
theorem selectedFun_normalizeChain {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    selectedFun (normalizeChain β) = selectedFun β := by
  rw [normalizeChain_eq,
    selectedFun_dropRedundantCollinear
      (isBreakpointChain_dropTrailingVertical (isBreakpointChain_dedupFlatVertical hβ)),
    selectedFun_dropTrailingVertical (isBreakpointChain_dedupFlatVertical hβ),
    selectedFun_dedupFlatVertical hβ]

/-! ### 4. Reduced-Chain Characterization and Canonical Normal Form -/

private def HasNoTrailingVertical (xs : List (ℝ × ℝ)) : Prop :=
  ∀ l p q, xs = l ++ [p, q] → p.1 < q.1

private def IsReducedChain (γ : List (ℝ × ℝ)) : Prop :=
  IsBreakpointChain γ ∧
    (∀ x : ℝ, (γ.filter fun p ↦ decide (p.1 = x)).length ≤ 2) ∧
    HasNoTrailingVertical γ ∧
    NoConsecutiveTriple (fun p q r ↦ p.1 < q.1 ∧ q.1 < r.1 ∧ linearInterp p r q.1 = q.2) γ

private lemma hasNoTrailingVertical_dropTrailingVertical {β : List (ℝ × ℝ)}
    (hβ : IsBreakpointChain β) : HasNoTrailingVertical (dropTrailingVertical β) := by
  induction β with
  | nil => intro l p q h; have := congrArg List.length h; simp at this
  | cons p rest ih =>
    rcases rest with _ | ⟨q, tail⟩
    · intro l a b h; have := congrArg List.length h; simp at this
    · have hpw := List.pairwise_cons.1 hβ.pairwise
      have ih' := ih (isBreakpointChain_of_sublist (List.Sublist.cons p (List.Sublist.refl _)) hβ)
      obtain ⟨hne_t, hhead_t⟩ := dropTrailingVertical_head_ne_nil q tail
      rw [dropTrailingVertical]
      rcases hmatch : dropTrailingVertical (q :: tail) with _ | ⟨r, _ | ⟨s, ss⟩⟩
      · exact False.elim (hne_t hmatch)
      · have hreq : r = q := by simpa only [hmatch, List.head_cons] using hhead_t
        subst hreq; dsimp only; split_ifs with hp_eq
        · intro l a b h; have := congrArg List.length h; simp at this
        · intro l a b h
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
          subst hl; simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, _⟩ := h; exact lt_of_le_of_ne (hpw.1 r List.mem_cons_self).1 hp_eq
      · rw [hmatch] at ih'
        intro l a b h
        rcases l with _ | ⟨x, l'⟩
        · have hlen := congrArg List.length h; simp at hlen
        · simp only [List.cons_append, List.cons.injEq] at h; exact ih' l' a b h.2

private lemma dropCondStep_length_ge_two (cond : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (p : ℝ × ℝ) {xs : List (ℝ × ℝ)} (hne : xs ≠ []) :
    2 ≤ (dropCondStep cond p xs).length := by
  classical
  match xs with
  | [] => exact False.elim (hne rfl)
  | [q] => simp [dropCondStep]
  | q :: r :: rest =>
    rw [dropCondStep]; split_ifs
    · exact dropCondStep_length_ge_two cond p (List.cons_ne_nil _ _)
    · simp

private lemma dropCondStep_collinear_hasNoTrailingVertical (p : ℝ × ℝ) {xs : List (ℝ × ℝ)}
    (hxs : HasNoTrailingVertical xs) (hpair : ∀ q, xs = [q] → p.1 < q.1) :
    HasNoTrailingVertical (dropCondStep
      (fun a b c ↦ a.1 < b.1 ∧ b.1 < c.1 ∧ linearInterp a c b.1 = b.2) p xs) := by
  classical
  match xs with
  | [] => intro l a b h; have := congrArg List.length h; simp [dropCondStep] at this
  | [q] =>
    intro l a b h; have hlen := congrArg List.length h
    simp only [dropCondStep, List.length_append, List.length_cons, List.length_nil] at hlen
    have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl; simp only [dropCondStep, List.nil_append, List.cons.injEq] at h
    exact h.1 ▸ hpair b (congrArg (· :: []) h.2.1)
  | q :: r :: rest =>
    rw [dropCondStep]; split_ifs with hc
    · have hcond := @of_decide_eq_true _ (Classical.propDecidable _) hc
      refine dropCondStep_collinear_hasNoTrailingVertical p
        (fun l a b h ↦ hxs (q :: l) a b (by simp [h])) fun x hx ↦ ?_
      simp only [List.cons.injEq] at hx; exact hx.1 ▸ hcond.1.trans hcond.2.1
    · intro l a b h
      rcases l with _ | ⟨x, l'⟩
      · have hlen := congrArg List.length h; simp at hlen
      · simp only [List.cons_append, List.cons.injEq] at h; exact hxs l' a b h.2

private lemma dropRedundantCollinear_hasNoTrailingVertical {β : List (ℝ × ℝ)}
    (hntv : HasNoTrailingVertical β) :
    HasNoTrailingVertical (dropRedundantCollinear β) := by
  induction β with
  | nil => exact hntv
  | cons p xs ih =>
    rcases xs with _ | ⟨q, _ | ⟨r, rest⟩⟩
    · intro l a b h; have := congrArg List.length h
      simp [dropRedundantCollinear, dropCond, dropCondStep] at this
    · exact hntv
    · refine dropCondStep_collinear_hasNoTrailingVertical p
        (ih fun l a b h ↦ hntv (p :: l) a b (by simp [h])) fun x hx ↦ ?_
      obtain ⟨hne_r, _⟩ := dropCondStep_head_ne_nil
        (fun a b c ↦ a.1 < b.1 ∧ b.1 < c.1 ∧ linearInterp a c b.1 = b.2) r
        (dropCond (fun a b c ↦ a.1 < b.1 ∧ b.1 < c.1 ∧ linearInterp a c b.1 = b.2) rest)
      have hge2 := dropCondStep_length_ge_two
        (fun a b c ↦ a.1 < b.1 ∧ b.1 < c.1 ∧ linearInterp a c b.1 = b.2) q hne_r
      have hlen := congrArg List.length hx
      dsimp only [dropCond] at hlen; rw [List.length_singleton] at hlen; omega

private lemma isReducedChain_normalizeChain {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    IsReducedChain (normalizeChain β) := by
  have h1_chain := isBreakpointChain_dedupFlatVertical hβ
  have h1_notriple : NoConsecutiveTriple
      (fun p q r ↦ (p.1 = q.1 ∧ q.1 = r.1) ∨ (p.2 = q.2 ∧ q.2 = r.2)) (dedupFlatVertical β) :=
    dropCond_noConsecutiveTriple _ β
  have h1_le2 : ∀ x : ℝ, ((dedupFlatVertical β).filter fun p ↦ decide (p.1 = x)).length ≤ 2 := by
    intro x; by_contra hgt
    have hge3 : 3 ≤ ((dedupFlatVertical β).filter fun p ↦ decide (p.1 = x)).length := by omega
    have hsp := filter_split_by_fst (h1_chain.pairwise_le.imp fun h ↦ h.1) x
    rcases hfilt : (dedupFlatVertical β).filter (fun p ↦ decide (p.1 = x)) with
      _ | ⟨p, _ | ⟨q, _ | ⟨r, tail⟩⟩⟩
    · simp [hfilt] at hge3
    · simp [hfilt] at hge3
    · simp [hfilt] at hge3
    · rw [hfilt, List.append_assoc] at hsp
      have hp : p.1 = x := of_decide_eq_true
        (List.mem_filter.1 (hfilt ▸ List.mem_cons_self : p ∈ _)).2
      have hq : q.1 = x := of_decide_eq_true
        (List.mem_filter.1 (hfilt ▸ List.mem_cons_of_mem p List.mem_cons_self : q ∈ _)).2
      have hr : r.1 = x := of_decide_eq_true (List.mem_filter.1
        (hfilt ▸ List.mem_cons_of_mem p (List.mem_cons_of_mem q List.mem_cons_self) : r ∈ _)).2
      have hsp' : dedupFlatVertical β =
          (dedupFlatVertical β).filter (fun a ↦ decide (a.1 < x)) ++
            p :: q :: r :: (tail ++ (dedupFlatVertical β).filter (fun a ↦ decide (x < a.1))) := by
        simpa [List.cons_append] using hsp
      exact h1_notriple _ p q r _ hsp' (Or.inl ⟨hp.trans hq.symm, hq.trans hr.symm⟩)
  have hsub_norm : List.Sublist (normalizeChain β) (dedupFlatVertical β) := by
    rw [normalizeChain_eq]
    exact (dropCond_sublist _ _).trans (dropTrailingVertical_sublist _)
  refine ⟨isBreakpointChain_normalizeChain hβ, fun x ↦ ?_, ?_, ?_⟩
  · exact (hsub_norm.filter _).length_le.trans (h1_le2 x)
  · rw [normalizeChain_eq]
    exact dropRedundantCollinear_hasNoTrailingVertical
      (hasNoTrailingVertical_dropTrailingVertical h1_chain)
  · rw [normalizeChain_eq]; exact dropCond_noConsecutiveTriple _ _

private lemma fst_eq_of_mem_filter_eq {xs : List (ℝ × ℝ)} {p : ℝ × ℝ} {x : ℝ}
    (h : p ∈ xs.filter fun a ↦ decide (a.1 = x)) : p.1 = x :=
  of_decide_eq_true (List.mem_filter.1 h).2

private lemma flatMap_filter_fst_eq {γ : List (ℝ × ℝ)} (hpw : γ.Pairwise fun a b ↦ a.1 ≤ b.1) :
    ∀ {xs : List ℝ}, xs.Pairwise (· < ·) → (∀ p ∈ γ, p.1 ∈ xs) →
      γ = xs.flatMap (fun x ↦ γ.filter fun p ↦ decide (p.1 = x)) := by
  intro xs hxs_pw hcov
  induction xs generalizing γ with
  | nil =>
    rcases γ with _ | ⟨p, _⟩
    · rfl
    · exact False.elim (List.not_mem_nil (hcov p List.mem_cons_self))
  | cons x rest ih =>
    obtain ⟨hx_lt, hrest_pw⟩ := List.pairwise_cons.1 hxs_pw
    have hsp := filter_split_by_fst hpw x
    have hlt_nil : γ.filter (fun p ↦ decide (p.1 < x)) = [] :=
      List.filter_eq_nil_iff.2 fun p hp ↦ by
        rcases List.mem_cons.1 (hcov p hp) with hpx | hprest <;>
          [simp [hpx]; simp [(hx_lt p.1 hprest).le]]
    rw [hlt_nil, List.nil_append] at hsp
    set R := γ.filter (fun p ↦ decide (x < p.1))
    have hR_eq := ih (hpw.sublist List.filter_sublist) hrest_pw fun p hp ↦ by
      obtain ⟨hp_mem, hp_gt⟩ := List.mem_filter.1 hp
      exact (List.mem_cons.1 (hcov p hp_mem)).resolve_left (ne_of_gt (of_decide_eq_true hp_gt))
    have hfilter_R : ∀ y ∈ rest,
        (R.filter fun p ↦ decide (p.1 = y)) = (γ.filter fun p ↦ decide (p.1 = y)) := fun y hy ↦ by
      rw [List.filter_filter]
      refine List.filter_congr fun p _ ↦ ?_
      by_cases hpy : p.1 = y <;> simp [hpy, hx_lt y hy]
    rw [List.flatMap_cons, ← List.flatMap_congr hfilter_R, ← hR_eq]; exact hsp

private noncomputable def canonPts (h : ℝ →. ℝ) (t : ℝ) : List (ℝ × ℝ) :=
  @ite (List (ℝ × ℝ)) (evalTotal h t < rightLim h t ∧ t < domUpper h)
    (Classical.propDecidable _) [(t, evalTotal h t), (t, rightLim h t)] [(t, evalTotal h t)]

private lemma canonPts_of_jump {h : ℝ →. ℝ} {t : ℝ}
    (hj : evalTotal h t < rightLim h t ∧ t < domUpper h) :
    canonPts h t = [(t, evalTotal h t), (t, rightLim h t)] := by classical simp [canonPts, hj]

private lemma canonPts_of_not_jump {h : ℝ →. ℝ} {t : ℝ}
    (hnj : ¬ (evalTotal h t < rightLim h t ∧ t < domUpper h)) :
    canonPts h t = [(t, evalTotal h t)] := by classical simp [canonPts, hnj]

private lemma eq_canonicalChain_of_isReducedChain {γ : List (ℝ × ℝ)} (hred : IsReducedChain γ) :
    γ = canonicalChain (selectedFun γ) := by
  classical
  by_cases hne : γ = []
  · subst hne; rw [selectedFun_nil, canonicalChain_emptyPFun]
  · obtain ⟨hγ, hle2, hntv, hnocoll⟩ := hred
    set h := selectedFun γ
    have hh : IsNDLCF h := isNDLCF_selectedFun hγ
    have hdom : h.Dom = Set.Icc (γ.head hne).1 (γ.getLast hne).1 := dom_selectedFun_of_ne_nil hne
    have hau : (γ.head hne).1 ≤ (γ.getLast hne).1 := (hγ.fst_mem_Icc hne (List.head_mem hne)).2
    have hdom_ne : h.Dom.Nonempty := ⟨(γ.head hne).1, hdom ▸ Set.left_mem_Icc.2 hau⟩
    have ha_eq : domLower h = (γ.head hne).1 := domLower_of_dom_eq_Icc hau hdom
    have hu_eq : domUpper h = (γ.getLast hne).1 := domUpper_of_dom_eq_Icc hau hdom
    obtain ⟨N, s, hs, hrange, hcells⟩ := exists_abscissa_subdivision hγ hne
    have hnodup_γ : γ.Nodup := hγ.pairwise.imp fun h ↦ h.2.2
    have hrange_cut : Set.range s = cutAbscissae h := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; rw [cutAbscissae_def]
        by_cases hi0 : i = 0
        · subst hi0; exact Or.inl (Set.mem_insert_iff.2
            (Or.inl (hs.isIntervalSubdivision.apply_zero.trans ha_eq.symm)))
        · by_cases hiN : i = Fin.last N
          · subst hiN; exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.2
              (hs.isIntervalSubdivision.apply_last.trans hu_eq.symm)))
          · right
            have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
            have hi_lt : i.val < N := Nat.lt_of_le_of_ne (Fin.le_last i) fun hN ↦ hiN (Fin.ext hN)
            have hx_Ioo : s i ∈ Set.Ioo (domLower h) (domUpper h) := by
              rw [ha_eq, hu_eq, ← hs.isIntervalSubdivision.apply_zero,
                ← hs.isIntervalSubdivision.apply_last]
              exact ⟨hs.strictMono (Fin.lt_def.2 hi_pos), hs.strictMono (Fin.lt_def.2 hi_lt)⟩
            refine ⟨hx_Ioo, fun hloc ↦ ?_⟩
            obtain ⟨δ, hδ, c, d, hcd⟩ := isLocallyAffineAt_iff.1 hloc
            let k₁ : Fin N := ⟨i.val - 1, by omega⟩; let k₂ : Fin N := ⟨i.val, hi_lt⟩
            have hk₁_succ : k₁.succ = i := Fin.ext (by dsimp [k₁]; omega)
            have hk₂_cast : k₂.castSucc = i := Fin.ext rfl
            obtain ⟨β₁₁, β₁₂, p₁, q₁, hsp₁, hp₁_eq, hq₁_eq, _, _, _, hIoc₁, _, _⟩ := hcells k₁
            obtain ⟨β₂₁, β₂₂, p₂, q₂, hsp₂, hp₂_eq, hq₂_eq, _, _, _, hIoc₂, _, _⟩ := hcells k₂
            rw [hk₁_succ] at hq₁_eq hIoc₁; rw [hk₂_cast] at hp₂_eq hIoc₂
            have hlt₁ : s k₁.castSucc < s i := hk₁_succ ▸ hs.apply_castSucc_lt_succ k₁
            have hlt₂ : s i < s k₂.succ := hk₂_cast ▸ hs.apply_castSucc_lt_succ k₂
            obtain ⟨hp₁_aff, hq₁_aff⟩ := linearInterp_endpoints_of_agree_on_Ioo
              (hp₁_eq ▸ hq₁_eq ▸ hlt₁.ne) (max_lt hlt₁ (sub_lt_self (s i) hδ))
              fun t ht ↦ (hIoc₁ t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.le⟩).symm.trans
                (hcd t ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans (lt_add_of_pos_right _ hδ)⟩)
            obtain ⟨hp₂_aff, hq₂_aff⟩ := linearInterp_endpoints_of_agree_on_Ioo
              (hp₂_eq ▸ hq₂_eq ▸ hlt₂.ne) (lt_min hlt₂ (lt_add_of_pos_right (s i) hδ))
              fun t ht ↦ (hIoc₂ t ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩).symm.trans
                (hcd t ⟨(sub_lt_self _ hδ).trans ht.1, ht.2.trans_le (min_le_right _ _)⟩)
            have hq₁_eq_p₂ : q₁ = p₂ := Prod.ext (hq₁_eq.trans hp₂_eq.symm)
              ((hq₁_eq ▸ hq₁_aff).trans (hp₂_eq ▸ hp₂_aff).symm)
            subst hq₁_eq_p₂
            have h1 : γ = (β₁₁ ++ [p₁]) ++ q₁ :: β₁₂ := by simp [hsp₁]
            obtain ⟨_, htail_eq⟩ := nodup_append_cons_inj (h1 ▸ hnodup_γ) (h1.symm.trans hsp₂)
            have hlin : linearInterp p₁ q₂ q₁.1 = q₁.2 := by
              rw [linearInterp_eq_of_affine (hp₁_eq ▸ hq₂_eq ▸ (hlt₁.trans hlt₂).ne)
                hp₁_aff hq₂_aff, hq₁_aff]
            exact hnocoll β₁₁ p₁ q₁ q₂ β₂₂ (by rw [hsp₁, htail_eq])
              ⟨hp₁_eq ▸ hq₁_eq ▸ hlt₁, hq₁_eq ▸ hq₂_eq ▸ hlt₂, hlin⟩
      · intro hx; rw [cutAbscissae_def] at hx
        rcases hx with (rfl | rfl) | ⟨hx_Ioo, hnot_aff⟩
        · exact ⟨0, hs.isIntervalSubdivision.apply_zero.trans ha_eq.symm⟩
        · exact ⟨Fin.last N, hs.isIntervalSubdivision.apply_last.trans hu_eq.symm⟩
        · rw [ha_eq, hu_eq] at hx_Ioo
          obtain ⟨k, hk, _⟩ :=
            hs.isIntervalSubdivision.existsUnique_mem_Ioc (Set.Ioo_subset_Ioc_self hx_Ioo)
          rcases eq_or_lt_of_le hk.2 with rfl | hlt_hi
          · exact ⟨k.succ, rfl⟩
          · exfalso; apply hnot_aff
            obtain ⟨_, _, p, q, _, _, _, _, _, _, hIoc, _, _⟩ := hcells k
            obtain ⟨c, d, hcd⟩ := linearInterp_eq_affine p q
            refine isLocallyAffineAt_iff.2 ⟨min (x - s k.castSucc) (s k.succ - x),
              lt_min (sub_pos.2 hk.1) (sub_pos.2 hlt_hi), c, d, fun z hz ↦ (hIoc z ⟨?_, ?_⟩).trans
                (hcd z)⟩
            · linarith [min_le_left (x - s k.castSucc) (s k.succ - x), hz.1]
            · linarith [min_le_right (x - s k.castSucc) (s k.succ - x), hz.2]
    let C := (hh.isLCPWL.finite_cutAbscissae hdom_ne).toFinset
    let ts := C.sort (· ≤ ·)
    have hcanon : canonicalChain h = ts.flatMap (canonPts h) := by
      rw [canonicalChain_def, dite_eq_left_of_eq_true (eq_true ⟨hh, hdom_ne⟩)]; rfl
    have hts_eq_ofFn : ts = List.ofFn s :=
      eq_of_pairwise_lt_of_mem_iff
        ((C.pairwise_sort (· ≤ ·)).imp₂ (fun _ _ hle hne' ↦ lt_of_le_of_ne hle hne')
          (C.sort_nodup (· ≤ ·)))
        (List.pairwise_ofFn.2 fun i j hij ↦ hs.strictMono hij) fun x ↦ by
        rw [Finset.mem_sort, Set.Finite.mem_toFinset, ← hrange_cut, List.mem_ofFn]; rfl
    have hγ_flat : γ = (List.ofFn s).flatMap (fun x ↦ γ.filter fun p ↦ decide (p.1 = x)) :=
      flatMap_filter_fst_eq (hγ.pairwise_le.imp fun h ↦ h.1)
        (List.pairwise_ofFn.2 fun i j hij ↦ hs.strictMono hij) fun p hp ↦ by
        rw [List.mem_ofFn]; change p.1 ∈ Set.range s; rw [hrange]; exact ⟨p, hp, rfl⟩
    rw [hcanon, hts_eq_ofFn, hγ_flat]
    refine List.flatMap_congr fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have hsp := filter_split_by_fst (hγ.pairwise_le.imp fun h ↦ h.1) (s i)
    set L := γ.filter (fun a ↦ decide (a.1 < s i))
    set M := γ.filter (fun a ↦ decide (a.1 = s i))
    set R := γ.filter (fun a ↦ decide (s i < a.1))
    have hM_ne : M ≠ [] := fun hnil ↦ by
      have hex : s i ∈ { z : ℝ | ∃ p ∈ γ, p.1 = z } := by rw [← hrange]; exact ⟨i, rfl⟩
      obtain ⟨p, hp, hpx⟩ := hex
      simpa [hpx] using List.filter_eq_nil_iff.1 hnil p hp
    have hM_le2 : M.length ≤ 2 := hle2 (s i)
    have hL_lt : ∀ a ∈ L, a.1 < s i := fun a ha ↦ of_decide_eq_true (List.mem_filter.1 ha).2
    by_cases hiN : i = Fin.last N
    · subst hiN
      have hsi_up : s (Fin.last N) = domUpper h :=
        hs.isIntervalSubdivision.apply_last.trans hu_eq.symm
      have hR_nil : R = [] := List.filter_eq_nil_iff.2 fun a ha ↦ by
        simp [hs.isIntervalSubdivision.apply_last.symm ▸ (hγ.fst_mem_Icc hne ha).2]
      rcases hM : M with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
      · exact False.elim (hM_ne hM)
      · have hp_fst : p.1 = s (Fin.last N) := fst_eq_of_mem_filter_eq (hM ▸ List.mem_cons_self)
        have hγ_sp : γ = L ++ p :: [] := by simpa [hM, hR_nil] using hsp
        have hp_snd : evalTotal h p.1 = p.2 :=
          evalTotal_selectedFun_at_first hγ hγ_sp (hp_fst.symm ▸ hL_lt)
        rw [canonPts_of_not_jump fun hbad ↦ (hsi_up ▸ hbad.2).ne rfl]
        exact congrArg (· :: []) (Prod.ext hp_fst (hp_fst ▸ hp_snd.symm))
      · exfalso
        have hp_fst : p.1 = s (Fin.last N) := fst_eq_of_mem_filter_eq (hM ▸ List.mem_cons_self)
        have hq_fst : q.1 = s (Fin.last N) :=
          fst_eq_of_mem_filter_eq (hM ▸ List.mem_cons_of_mem p List.mem_cons_self)
        exact (hntv L p q (by simpa [hM, hR_nil] using hsp)).ne (hp_fst.trans hq_fst.symm)
      · simp [hM] at hM_le2
    · have hi_lt : i.val < N := Nat.lt_of_le_of_ne (Fin.le_last i) fun hN ↦ hiN (Fin.ext hN)
      have hsi_lt_up : s i < domUpper h := by
        rw [hu_eq, ← hs.isIntervalSubdivision.apply_last]
        exact hs.strictMono (Fin.lt_def.2 hi_lt)
      have hR_ne : R ≠ [] := fun hnil ↦ by
        simpa [hu_eq ▸ hsi_lt_up] using List.filter_eq_nil_iff.1 hnil _ (List.getLast_mem hne)
      have hR_head_gt : s i < (R.head hR_ne).1 :=
        of_decide_eq_true (List.mem_filter.1 (List.head_mem hR_ne)).2
      have hR_cons : R.head hR_ne :: R.tail = R := List.cons_head_tail hR_ne
      rcases hM : M with _ | ⟨p₁, _ | ⟨p₂, _ | _⟩⟩
      · exact False.elim (hM_ne hM)
      · have hp₁_fst : p₁.1 = s i := fst_eq_of_mem_filter_eq (hM ▸ List.mem_cons_self)
        have hγ_sp : γ = L ++ p₁ :: R.head hR_ne :: R.tail := by rw [hR_cons]; simpa [hM] using hsp
        have hp₁_val : evalTotal h p₁.1 = p₁.2 :=
          evalTotal_selectedFun_at_first hγ hγ_sp (hp₁_fst.symm ▸ hL_lt)
        have hp₁_rlim : rightLim h p₁.1 = p₁.2 :=
          rightLim_selectedFun_at_last hγ hγ_sp (hp₁_fst ▸ hR_head_gt)
        rw [canonPts_of_not_jump fun hbad ↦ by
          rw [← hp₁_fst, hp₁_val, hp₁_rlim] at hbad; exact lt_irrefl _ hbad.1]
        exact congrArg (· :: []) (Prod.ext hp₁_fst (hp₁_fst ▸ hp₁_val.symm))
      · have hp₁_fst : p₁.1 = s i := fst_eq_of_mem_filter_eq (hM ▸ List.mem_cons_self)
        have hp₂_fst : p₂.1 = s i :=
          fst_eq_of_mem_filter_eq (hM ▸ List.mem_cons_of_mem p₁ List.mem_cons_self)
        have hγ_sp1 : γ = L ++ p₁ :: (p₂ :: R) := by simpa [hM, List.append_assoc] using hsp
        have hγ_sp2 : γ = (L ++ [p₁]) ++ p₂ :: R.head hR_ne :: R.tail := by
          rw [hR_cons]; simpa [List.append_assoc] using hγ_sp1
        have hp₁_val : evalTotal h p₁.1 = p₁.2 :=
          evalTotal_selectedFun_at_first hγ hγ_sp1 (hp₁_fst.symm ▸ hL_lt)
        have hp₂_rlim : rightLim h p₂.1 = p₂.2 :=
          rightLim_selectedFun_at_last hγ hγ_sp2 (hp₂_fst ▸ hR_head_gt)
        have hp₁₂_lt : p₁.2 < p₂.2 := hγ.snd_lt_of_fst_eq hγ_sp1 (hp₁_fst.trans hp₂_fst.symm)
        rw [canonPts_of_jump ⟨by rwa [← hp₁_fst, hp₁_val, hp₁_fst, ← hp₂_fst, hp₂_rlim],
          hsi_lt_up⟩]
        exact congrArg₂ (· :: · :: []) (Prod.ext hp₁_fst (hp₁_fst ▸ hp₁_val.symm))
          (Prod.ext hp₂_fst (hp₂_fst ▸ hp₂_rlim.symm))
      · simp [hM] at hM_le2

/-- Canonical normal form theorem: normalizing any breakpoint chain `β` yields the exact canonical
chain of its selected partial function `selectedFun β`. -/
theorem normalizeChain_eq_canonicalChain {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    normalizeChain β = canonicalChain (selectedFun β) := by
  rw [← selectedFun_normalizeChain hβ]
  exact eq_canonicalChain_of_isReducedChain (isReducedChain_normalizeChain hβ)

/-- Canonical chains are already in canonical normal form: `normalizeChain (canonicalChain h) =
canonicalChain h` for every `IsNDLCF` partial function `h`. -/
@[simp]
theorem normalizeChain_canonicalChain {h : ℝ →. ℝ} (hh : IsNDLCF h) :
    normalizeChain (canonicalChain h) = canonicalChain h := by
  obtain ⟨hch, hsel⟩ := representsChain_iff.1 (representsChain_canonicalChain hh)
  rw [normalizeChain_eq_canonicalChain hch, hsel]

/-- Two breakpoint chains select the same partial function if and only if their canonical normal
forms `normalizeChain β₁` and `normalizeChain β₂` are equal. -/
theorem selectedFun_eq_iff_normalizeChain_eq {β₁ β₂ : List (ℝ × ℝ)}
    (h₁ : IsBreakpointChain β₁) (h₂ : IsBreakpointChain β₂) :
    selectedFun β₁ = selectedFun β₂ ↔ normalizeChain β₁ = normalizeChain β₂ := by
  constructor
  · intro heq
    rw [normalizeChain_eq_canonicalChain h₁, normalizeChain_eq_canonicalChain h₂, heq]
  · intro hnorm
    rw [← selectedFun_normalizeChain h₁, ← selectedFun_normalizeChain h₂, hnorm]

/-- A breakpoint chain `β` represents an `IsNDLCF` partial function `h` if and only if
`normalizeChain β = canonicalChain h`. -/
theorem representsChain_iff_normalizeChain_eq_canonicalChain {h : ℝ →. ℝ} {β : List (ℝ × ℝ)}
    (hh : IsNDLCF h) (hβ : IsBreakpointChain β) :
    RepresentsChain β h ↔ normalizeChain β = canonicalChain h := by
  rw [representsChain_iff, and_iff_right hβ]
  refine ⟨fun hsel ↦ hsel ▸ normalizeChain_eq_canonicalChain hβ, fun hnorm ↦ ?_⟩
  rw [← selectedFun_normalizeChain hβ, hnorm,
    (representsChain_iff.1 (representsChain_canonicalChain hh)).2]

end Papers.arxiv_2609_29597
