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

public import Papers.arxiv_2609_29597.EventMergeDefs

/-!
# Completed Polygonal Graph, Sweep Invariant, Chain Validity, and Jump-Free Sweep

Completed polygonal graph monotonicity, value-axis sweep structural specification
(`composeEvents_spec`), unconditional breakpoint-chain validity (`isBreakpointChain_composeChain`),
and jump-free continuous sweep specialization (`length_ys_eq_one_of_mem_composeEvents`,
`hasNoVerticalRun_composeChain`) for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine
Solnon, *KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing Problem with
Time Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- `InCompletedGraph`, `AxisSliceSpec`, `EventStepSpec`, `composeEvents_spec`: completed polygonal
  graph and complete structural invariant of the value-axis sweep.
- `isBreakpointChain_composeChain`: `composeChain βf βg` is unconditionally a valid breakpoint
  chain for any breakpoint chains `βf` and `βg`.
- `length_ys_eq_one_of_mem_composeEvents`, `hasNoVerticalRun_composeChain`: jump-free continuous
  sweep specialization.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `theorem:merge` (`app:taxonomy-proofs`): `InCompletedGraph`, `EventStepSpec`,
    `composeEvents_spec`, `isBreakpointChain_composeChain`.
  - `prop:continuous` (part (i), sweep properties, `app:taxonomy-proofs`):
    `length_ys_eq_one_of_mem_composeEvents`, `hasNoVerticalRun_composeChain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_29597

/-! ### 2. Completed Polygonal Graph, Sweep Invariant, Chain Validity, and Jump-Free Sweep -/

/-- Completed polygonal graph of a breakpoint chain `β`, including affine pieces and vertical
connectors. -/
def InCompletedGraph (β : List (ℝ × ℝ)) (pt : ℝ × ℝ) : Prop :=
  ∃ (i j : ℕ) (hi : i < β.length) (hj : j < β.length) (θ : ℝ),
    i ≤ j ∧ j ≤ i + 1 ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧
      pt.1 = (β[i]'hi).1 + θ * ((β[j]'hj).1 - (β[i]'hi).1) ∧
      pt.2 = (β[i]'hi).2 + θ * ((β[j]'hj).2 - (β[i]'hi).2)

private lemma inCompletedGraph_getElem {β : List (ℝ × ℝ)} {k : ℕ} (hk : k < β.length) :
    InCompletedGraph β (β[k]'hk) :=
  ⟨k, k, hk, hk, 0, le_rfl, Nat.le_succ k, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩

private lemma inCompletedGraph_swap {β : List (ℝ × ℝ)} {pt : ℝ × ℝ}
    (h : InCompletedGraph β pt) : InCompletedGraph (β.map Prod.swap) pt.swap := by
  obtain ⟨i, j, hi, hj, θ, hij, hji, hθ, hx, hy⟩ := h
  refine ⟨i, j, by simp [hi], by simp [hj], θ, hij, hji, hθ, ?_, ?_⟩ <;> simp [hx, hy]

private lemma isBreakpointChain_map_swap {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    IsBreakpointChain (β.map Prod.swap) := by
  rw [isBreakpointChain_def, List.isChain_map]
  exact (isBreakpointChain_iff.1 hβ).imp fun _ _ h ↦
    ⟨h.2.1, h.1, fun hs ↦ h.2.2 (Prod.swap_inj.1 hs)⟩

private lemma inCompletedGraph_linearInterp {β : List (ℝ × ℝ)} {k : ℕ} (hk : k + 1 < β.length)
    {ev : ℝ} (hev : (β[k]'(Nat.lt_of_succ_lt hk)).1 < ev ∧ ev < (β[k + 1]'hk).1) :
    InCompletedGraph β (ev, linearInterp (β[k]'(Nat.lt_of_succ_lt hk)) (β[k + 1]'hk) ev) := by
  set p := β[k]'(Nat.lt_of_succ_lt hk); set q := β[k + 1]'hk
  have hpos : 0 < q.1 - p.1 := by linarith [hev.1, hev.2]
  refine ⟨k, k + 1, Nat.lt_of_succ_lt hk, hk, (ev - p.1) / (q.1 - p.1), Nat.le_succ k, le_rfl,
    ⟨div_nonneg (by linarith [hev.1]) hpos.le, (div_le_one hpos).2 (by linarith [hev.2])⟩,
    ?_, linearInterp_def p q ev⟩
  change ev = p.1 + (ev - p.1) / (q.1 - p.1) * (q.1 - p.1)
  rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

private lemma inCompletedGraph_ordinateInterp {β : List (ℝ × ℝ)} {k : ℕ} (hk : k + 1 < β.length)
    {ev : ℝ} (hev : (β[k]'(Nat.lt_of_succ_lt hk)).2 < ev ∧ ev < (β[k + 1]'hk).2) :
    InCompletedGraph β (ordinateInterp (β[k]'(Nat.lt_of_succ_lt hk)) (β[k + 1]'hk) ev, ev) := by
  have hk_swap : k + 1 < (β.map Prod.swap).length := by simp [hk]
  have h1 := inCompletedGraph_swap (inCompletedGraph_linearInterp hk_swap (ev := ev)
    (by simpa using hev))
  rw [show (β.map Prod.swap).map Prod.swap = β by simp [List.map_map]] at h1
  have heq : linearInterp ((β.map Prod.swap)[k]'(Nat.lt_of_succ_lt hk_swap))
      ((β.map Prod.swap)[k + 1]'hk_swap) ev =
      ordinateInterp (β[k]'(Nat.lt_of_succ_lt hk)) (β[k + 1]'hk) ev := by
    simp [linearInterp_def, ordinateInterp_def]
  change InCompletedGraph β (linearInterp ((β.map Prod.swap)[k]'(Nat.lt_of_succ_lt hk_swap))
      ((β.map Prod.swap)[k + 1]'hk_swap) ev, ev) at h1
  rwa [heq] at h1


/-- Strict abscissa ordering on the completed polygonal graph of a chain implies ordinate
ordering. -/
theorem inCompletedGraph_snd_le_of_fst_lt {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : InCompletedGraph β p₁) (hp₂ : InCompletedGraph β p₂)
    (hlt : p₁.1 < p₂.1) : p₁.2 ≤ p₂.2 := by
  obtain ⟨i₁, j₁, hi₁, hj₁, θ₁, hij₁, hji₁, hθ₁, hx₁, hy₁⟩ := hp₁
  obtain ⟨i₂, j₂, hi₂, hj₂, θ₂, hij₂, hji₂, hθ₂, hx₂, hy₂⟩ := hp₂
  have h1 := pairwise_getElem_le_of_chain hβ hi₁ hj₁ hij₁
  have h2 := pairwise_getElem_le_of_chain hβ hi₂ hj₂ hij₂
  by_cases hle : j₁ ≤ i₂
  · have hm := pairwise_getElem_le_of_chain hβ hj₁ hi₂ hle
    have hy₁_ub : p₁.2 ≤ (β[j₁]'hj₁).2 := by rw [hy₁]; nlinarith [hθ₁.1, hθ₁.2, h1.2]
    have hy₂_lb : (β[i₂]'hi₂).2 ≤ p₂.2 := by rw [hy₂]; nlinarith [hθ₂.1, hθ₂.2, h2.2]
    linarith [hm.2]
  · by_cases hle' : j₂ ≤ i₁
    · have hm := pairwise_getElem_le_of_chain hβ hj₂ hi₁ hle'
      have hx₂_ub : p₂.1 ≤ (β[j₂]'hj₂).1 := by rw [hx₂]; nlinarith [hθ₂.1, hθ₂.2, h2.1]
      have hx₁_lb : (β[i₁]'hi₁).1 ≤ p₁.1 := by rw [hx₁]; nlinarith [hθ₁.1, hθ₁.2, h1.1]
      linarith [hm.1]
    · have hi_eq : i₁ = i₂ := by omega
      have hj_eq : j₁ = j₂ := by omega
      subst hi_eq; subst hj_eq
      have hθ_lt : θ₁ < θ₂ := by nlinarith [hx₁, hx₂, hlt, h1.1]
      rw [hy₁, hy₂]; nlinarith [h1.2, hθ_lt]

private lemma inCompletedGraph_fst_le_of_snd_lt {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : InCompletedGraph β p₁) (hp₂ : InCompletedGraph β p₂)
    (hlt : p₁.2 < p₂.2) : p₁.1 ≤ p₂.1 :=
  inCompletedGraph_snd_le_of_fst_lt (isBreakpointChain_map_swap hβ)
    (inCompletedGraph_swap hp₁) (inCompletedGraph_swap hp₂) hlt

private lemma inCompletedGraph_snd_eq_of_fst_eq {β : List (ℝ × ℝ)} (hnv : HasNoVerticalRun β)
    {t y₁ y₂ : ℝ} (hp₁ : InCompletedGraph β (t, y₁)) (hp₂ : InCompletedGraph β (t, y₂)) :
    y₁ = y₂ := by
  have hpw := List.pairwise_iff_getElem.1 (hasNoVerticalRun_iff.1 hnv)
  have hfst_le : ∀ {a b : ℕ} (ha : a < β.length) (hb : b < β.length), a ≤ b →
      (β[a]'ha).1 ≤ (β[b]'hb).1 := fun ha hb hab ↦
    eq_or_lt_of_le hab |>.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hpw _ _ ha hb hlt).le
  obtain ⟨i₁, j₁, hi₁, hj₁, θ₁, hij₁, hji₁, hθ₁, hx₁, hy₁⟩ := hp₁
  obtain ⟨i₂, j₂, hi₂, hj₂, θ₂, hij₂, hji₂, hθ₂, hx₂, hy₂⟩ := hp₂
  dsimp only at hx₁ hy₁ hx₂ hy₂
  have hx₁_b : (β[i₁]'hi₁).1 ≤ t ∧ t ≤ (β[j₁]'hj₁).1 := by
    have := hfst_le hi₁ hj₁ hij₁; exact ⟨by nlinarith [hθ₁.1, hθ₁.2], by nlinarith [hθ₁.1, hθ₁.2]⟩
  have hx₂_b : (β[i₂]'hi₂).1 ≤ t ∧ t ≤ (β[j₂]'hj₂).1 := by
    have := hfst_le hi₂ hj₂ hij₂; exact ⟨by nlinarith [hθ₂.1, hθ₂.2], by nlinarith [hθ₂.1, hθ₂.2]⟩
  have hend : ∀ {a b : ℕ} (ha : a < β.length) (hb : b < β.length) {θ y : ℝ},
      a ≤ b → t = (β[a]'ha).1 + θ * ((β[b]'hb).1 - (β[a]'ha).1) →
      y = (β[a]'ha).2 + θ * ((β[b]'hb).2 - (β[a]'ha).2) →
      ((t = (β[b]'hb).1 → y = (β[b]'hb).2) ∧ (t = (β[a]'ha).1 → y = (β[a]'ha).2)) := by
    intro a b ha hb θ y hab hxt hyt
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨fun _ ↦ by simp [hyt], fun _ ↦ by simp [hyt]⟩
    · have hlt_x := hpw a b ha hb hlt
      refine ⟨fun htb ↦ ?_, fun hta ↦ ?_⟩
      · have h1 : θ = 1 := by nlinarith
        rw [hyt, h1]; ring
      · have h0 : θ = 0 := by nlinarith
        rw [hyt, h0]; ring
  by_cases hle : j₁ ≤ i₂
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · have ht_eq := le_antisymm hx₁_b.2 hx₂_b.1
      rw [(hend hi₁ hj₁ hij₁ hx₁ hy₁).1 ht_eq, (hend hi₂ hj₂ hij₂ hx₂ hy₂).2 ht_eq]
    · linarith [hpw j₁ i₂ hj₁ hi₂ hlt, hx₁_b.2, hx₂_b.1]
  · by_cases hle' : j₂ ≤ i₁
    · rcases eq_or_lt_of_le hle' with rfl | hlt
      · have ht_eq := le_antisymm hx₂_b.2 hx₁_b.1
        rw [(hend hi₁ hj₁ hij₁ hx₁ hy₁).2 ht_eq, (hend hi₂ hj₂ hij₂ hx₂ hy₂).1 ht_eq]
      · linarith [hpw j₂ i₁ hj₂ hi₁ hlt, hx₂_b.2, hx₁_b.1]
    · have hi_eq : i₁ = i₂ := by omega
      have hj_eq : j₁ = j₂ := by omega
      subst hi_eq; subst hj_eq
      have hθ_eq : θ₁ = θ₂ := by nlinarith [hx₁, hx₂, hpw i₁ j₁ hi₁ hj₁ (by omega)]
      rw [hy₁, hy₂, hθ_eq]

private def SweepInv (βf βg : List (ℝ × ℝ)) (lo : ℝ) (prev : Option ℝ) (i j : ℕ) : Prop :=
  i ≤ βf.length ∧ j ≤ βg.length ∧
    match prev with
    | none =>
      (∀ m (hm : m < βf.length), m < i → (βf[m]'hm).1 < lo) ∧
      (∀ m (hm : m < βf.length), i ≤ m → lo ≤ (βf[m]'hm).1) ∧
      (∀ n (hn : n < βg.length), n < j → (βg[n]'hn).2 < lo) ∧
      (∀ n (hn : n < βg.length), j ≤ n → lo ≤ (βg[n]'hn).2)
    | some ev₀ =>
      lo ≤ ev₀ ∧
      (∀ m (hm : m < βf.length), m < i → (βf[m]'hm).1 ≤ ev₀) ∧
      (∀ m (hm : m < βf.length), i ≤ m → ev₀ < (βf[m]'hm).1) ∧
      (∀ n (hn : n < βg.length), n < j → (βg[n]'hn).2 ≤ ev₀) ∧
      (∀ n (hn : n < βg.length), j ≤ n → ev₀ < (βg[n]'hn).2)

private lemma sweepInv_init {βf βg : List (ℝ × ℝ)}
    (hf_mono : βf.Pairwise fun p q ↦ p.1 ≤ q.1) (hg_mono : βg.Pairwise fun p q ↦ p.2 ≤ q.2)
    (lo : ℝ) :
    SweepInv βf βg lo none (advanceWhile (fun p ↦ p.1 < lo) βf 0)
      (advanceWhile (fun p ↦ p.2 < lo) βg 0) := by
  set i₀ := advanceWhile (fun p ↦ p.1 < lo) βf 0
  set j₀ := advanceWhile (fun p ↦ p.2 < lo) βg 0
  refine ⟨advanceWhile_le_length (Nat.zero_le _), advanceWhile_le_length (Nat.zero_le _),
    fun m _ hmi ↦ (prop_of_lt_advanceWhile (Nat.zero_le m) hmi).2, ?_,
    fun n _ hnj ↦ (prop_of_lt_advanceWhile (Nat.zero_le n) hnj).2, ?_⟩
  · intro m hm him
    have hi₀_lt : i₀ < βf.length := lt_of_le_of_lt him hm
    have hge : lo ≤ (βf[i₀]'hi₀_lt).1 := not_lt.1 (not_prop_advanceWhile hi₀_lt)
    exact eq_or_lt_of_le him |>.elim (fun h ↦ h ▸ hge) fun hlt ↦
      hge.trans (List.pairwise_iff_getElem.1 hf_mono i₀ m hi₀_lt hm hlt)
  · intro n hn hjn
    have hj₀_lt : j₀ < βg.length := lt_of_le_of_lt hjn hn
    have hge : lo ≤ (βg[j₀]'hj₀_lt).2 := not_lt.1 (not_prop_advanceWhile hj₀_lt)
    exact eq_or_lt_of_le hjn |>.elim (fun h ↦ h ▸ hge) fun hlt ↦
      hge.trans (List.pairwise_iff_getElem.1 hg_mono j₀ n hj₀_lt hn hlt)

private lemma map_take_drop_eq_ofFn {α β : Type*} (f : α → β) (l : List α) (i i' : ℕ)
    (hi' : i' ≤ l.length) :
    ((l.drop i).take (i' - i)).map f =
      List.ofFn (fun k : Fin (i' - i) ↦ f (l[i + k.val]'(by omega))) := by
  have _ := hi'; apply List.ext_getElem <;> simp; omega

/-- Specification of an extracted or interpolated coordinate slice at sweep value `ev`. -/
def AxisSliceSpec (proj valProj : ℝ × ℝ → ℝ) (interp : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ)
    (β : List (ℝ × ℝ)) (ev : ℝ) (out : List ℝ) : Prop :=
  (∀ p ∈ β, proj p ≠ ev) ∧
      (∃ (k : ℕ) (hk : k + 1 < β.length),
        proj (β[k]'(Nat.lt_of_succ_lt hk)) < ev ∧ ev < proj (β[k + 1]'hk) ∧
        out = [interp (β[k]'(Nat.lt_of_succ_lt hk)) (β[k + 1]'hk) ev]) ∨
    ∃ (k₀ k₁ : ℕ) (hk₁ : k₁ ≤ β.length), k₀ < k₁ ∧
      (∀ m (hm : m < β.length), proj (β[m]'hm) = ev ↔ k₀ ≤ m ∧ m < k₁) ∧
      out = List.ofFn (fun r : Fin (k₁ - k₀) ↦ valProj (β[k₀ + r.val]'(by omega)))

private lemma extractAxisSlice_spec (proj valProj : ℝ × ℝ → ℝ)
    (interp : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ) {β : List (ℝ × ℝ)} (hne : β ≠ [])
    (hmono : β.Pairwise fun p q ↦ proj p ≤ proj q) {ev : ℝ}
    (hhead : proj (β.head hne) ≤ ev) (hlast : ev ≤ proj (β.getLast hne))
    {k : ℕ} (hk_len : k ≤ β.length)
    (hlt_ev : ∀ m (hm : m < β.length), m < k → proj (β[m]'hm) < ev)
    (hge_ev : ∀ m (hm : m < β.length), k ≤ m → ev ≤ proj (β[m]'hm)) :
    let k' := advanceWhile (fun p ↦ proj p = ev) β k
    let out := extractAxisSlice valProj interp β ev k k'
    k' ≤ β.length ∧ (∀ m (hm : m < β.length), m < k' → proj (β[m]'hm) ≤ ev) ∧
      (∀ m (hm : m < β.length), k' ≤ m → ev < proj (β[m]'hm)) ∧
      out ≠ [] ∧ AxisSliceSpec proj valProj interp β ev out := by
  set k' := advanceWhile (fun p ↦ proj p = ev) β k
  have hk'_len := advanceWhile_le_length hk_len (P := fun p ↦ proj p = ev)
  have hk_le_k' := le_advanceWhile (fun p ↦ proj p = ev) β k
  have heq_iff : ∀ m (hm : m < β.length), proj (β[m]'hm) = ev ↔ k ≤ m ∧ m < k' := fun m hm ↦ by
    refine ⟨fun heq ↦ ⟨not_lt.1 fun hlt ↦ (hlt_ev m hm hlt).ne heq, not_le.1 fun hk'm ↦ ?_⟩,
      fun ⟨hkm, hmk'⟩ ↦ (prop_of_lt_advanceWhile hkm hmk').2⟩
    have hk'_lt := lt_of_le_of_lt hk'm hm
    have hne : proj (β[k']'hk'_lt) ≠ ev := not_prop_advanceWhile hk'_lt
    have hgt := lt_of_le_of_ne (hge_ev k' hk'_lt hk_le_k') hne.symm
    exact (eq_or_lt_of_le hk'm |>.elim (fun h ↦ h ▸ hgt) fun hlt ↦
      hgt.trans_le (List.pairwise_iff_getElem.1 hmono k' m hk'_lt hm hlt)).ne' heq
  have hle_next : ∀ m (hm : m < β.length), m < k' → proj (β[m]'hm) ≤ ev := fun m hm hmk' ↦
    (lt_or_ge m k).elim (fun h ↦ (hlt_ev m hm h).le) fun h ↦ ((heq_iff m hm).2 ⟨h, hmk'⟩).le
  have hgt_next : ∀ m (hm : m < β.length), k' ≤ m → ev < proj (β[m]'hm) := fun m hm hk'm ↦
    lt_of_le_of_ne (hge_ev m hm (hk_le_k'.trans hk'm)) fun heq ↦
      not_lt_of_ge hk'm ((heq_iff m hm).1 heq.symm).2
  have hbranch : AxisSliceSpec proj valProj interp β ev
      (extractAxisSlice valProj interp β ev k k') := by
    rcases eq_or_lt_of_le hk_le_k' with hk_eq | hk_lt
    · left
      have hno_ev : ∀ p ∈ β, proj p ≠ ev := fun p hp heq ↦ by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp; have := (heq_iff m hm).1 heq; omega
      have hpos := List.length_pos_of_ne_nil hne
      have h0_lt := lt_of_le_of_ne (by rwa [← List.head_eq_getElem_zero hne])
        (hno_ev _ (List.getElem_mem hpos))
      have hlast_gt := lt_of_le_of_ne (by rwa [← List.getLast_eq_getElem hne])
        (hno_ev _ (List.getElem_mem (Nat.sub_lt hpos zero_lt_one))).symm
      have hk_pos : 0 < k := not_le.1 fun _ ↦ by linarith [hge_ev 0 hpos (by omega)]
      have hk_lt_len : k < β.length := not_le.1 fun _ ↦ by
        linarith [hlt_ev (β.length - 1) (by omega) (by omega)]
      have hidx : (k - 1) + 1 < β.length := by omega
      have hout : extractAxisSlice valProj interp β ev k k' =
          [interp (β[k - 1]'(Nat.lt_of_succ_lt hidx)) (β[(k - 1) + 1]'hidx) ev] := by
        rw [extractAxisSlice_def]; dsimp only
        have hraw : ((β.drop k).take (k' - k)).map valProj = [] := by
          have : k' - k = 0 := by omega
          simp [this]
        have hk'b : 0 < k' ∧ k' < β.length := by omega
        have heq_m1 : k' - 1 = k - 1 := by omega
        have heq_p1 : k' = (k - 1) + 1 := by omega
        simp only [hraw, ↓reduceIte, hk'b]
        have he1 : β[k' - 1]'(by omega) = β[k - 1]'(Nat.lt_of_succ_lt hidx) := by simp [heq_m1]
        have he2 : β[k']'hk'b.2 = β[(k - 1) + 1]'hidx := by simp [heq_p1]
        exact congrArg (fun x ↦ [x]) (congrArg₂ (fun a b ↦ interp a b ev) he1 he2)
      refine ⟨hno_ev, k - 1, hidx, hlt_ev (k - 1) (Nat.lt_of_succ_lt hidx) (by omega), ?_, hout⟩
      have hsub : (k - 1) + 1 = k := by omega
      simpa only [hsub] using
        lt_of_le_of_ne (hge_ev k hk_lt_len le_rfl) (hno_ev _ (List.getElem_mem hk_lt_len)).symm
    · right
      have hout : extractAxisSlice valProj interp β ev k k' =
          List.ofFn (fun r : Fin (k' - k) ↦ valProj (β[k + r.val]'(by omega))) := by
        rw [extractAxisSlice_def]; dsimp only
        rw [map_take_drop_eq_ofFn _ _ _ _ hk'_len]
        have hsub_ne : k' - k ≠ 0 := by omega
        have hne_fn : (List.ofFn (fun r : Fin (k' - k) ↦
            valProj (β[k + r.val]'(by omega)))) ≠ [] := by simp [hsub_ne]
        rw [ite_eq_right (fun h ↦ absurd h hne_fn)]
      exact ⟨k, k', hk'_len, hk_lt, heq_iff, hout⟩
  refine ⟨hk'_len, hle_next, hgt_next, ?_, hbranch⟩
  rcases hbranch with ⟨_, _, _, _, _, hout⟩ | ⟨_, _, _, hlt, _, hout⟩
  · simp [hout]
  · simp [hout, Nat.sub_ne_zero_of_lt hlt]

/-- Structural invariant satisfied by every `MergeEvent` emitted during the value-axis sweep. -/
def EventStepSpec (βf βg : List (ℝ × ℝ)) (lo hi : ℝ) (e : MergeEvent) : Prop :=
  lo ≤ e.ev ∧ e.ev ≤ hi ∧ e.ys ≠ [] ∧ e.ts ≠ [] ∧
    AxisSliceSpec Prod.fst Prod.snd linearInterp βf e.ev e.ys ∧
    AxisSliceSpec Prod.snd Prod.fst ordinateInterp βg e.ev e.ts

private lemma nextMergeStep_inv_and_props {βf βg : List (ℝ × ℝ)}
    (hf_ne : βf ≠ []) (hg_ne : βg ≠ [])
    (hf_mono : βf.Pairwise fun p q ↦ p.1 ≤ q.1) (hg_mono : βg.Pairwise fun p q ↦ p.2 ≤ q.2)
    {lo hi : ℝ} (hlo_f : (βf.head hf_ne).1 ≤ lo) (hlo_g : (βg.head hg_ne).2 ≤ lo)
    (hhi_f : hi ≤ (βf.getLast hf_ne).1) (hhi_g : hi ≤ (βg.getLast hg_ne).2)
    {prev : Option ℝ} {i j : ℕ} (hinv : SweepInv βf βg lo prev i j)
    (hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi)) :
    let step := nextMergeStep βf βg hi i j
    (∀ ev₀, prev = some ev₀ → ev₀ < step.1.ev) ∧
      SweepInv βf βg lo (some step.1.ev) step.2.1 step.2.2 ∧
      EventStepSpec βf βg lo hi step.1 := by
  obtain ⟨hev_hi, hev_le_fi, hev_le_gj, hhit⟩ := chooseEventVal_spec hguard
  set ev := chooseEventVal βf βg hi i j
  obtain ⟨hi_len, hj_len, hprev⟩ := hinv
  have hf_ge_ev : ∀ m (hm : m < βf.length), i ≤ m → ev ≤ (βf[m]'hm).1 := fun m hm him ↦
    have hfi := lt_of_le_of_lt him hm
    (hev_le_fi hfi).trans (eq_or_lt_of_le him |>.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      List.pairwise_iff_getElem.1 hf_mono i m hfi hm hlt)
  have hg_ge_ev : ∀ n (hn : n < βg.length), j ≤ n → ev ≤ (βg[n]'hn).2 := fun n hn hjn ↦
    have hgj := lt_of_le_of_lt hjn hn
    (hev_le_gj hgj).trans (eq_or_lt_of_le hjn |>.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      List.pairwise_iff_getElem.1 hg_mono j n hgj hn hlt)
  have hprev_props : lo ≤ ev ∧ (∀ ev₀, prev = some ev₀ → ev₀ < ev) ∧
      (∀ m (hm : m < βf.length), m < i → (βf[m]'hm).1 < ev) ∧
      (∀ n (hn : n < βg.length), n < j → (βg[n]'hn).2 < ev) := by
    cases prev with
    | none =>
      obtain ⟨hf_lt, hf_ge, hg_lt, hg_ge⟩ := hprev
      have hlo_ev : lo ≤ ev := hhit.elim (fun ⟨hfi, heq⟩ ↦ heq ▸ hf_ge i hfi le_rfl)
        fun ⟨hgj, heq⟩ ↦ heq ▸ hg_ge j hgj le_rfl
      exact ⟨hlo_ev, by simp, fun m hm hmi ↦ (hf_lt m hm hmi).trans_le hlo_ev,
        fun n hn hnj ↦ (hg_lt n hn hnj).trans_le hlo_ev⟩
    | some ev₀ =>
      obtain ⟨hlo₀, hf_le, hf_gt, hg_le, hg_gt⟩ := hprev
      have hev₀_lt : ev₀ < ev := hhit.elim (fun ⟨hfi, heq⟩ ↦ heq ▸ hf_gt i hfi le_rfl)
        fun ⟨hgj, heq⟩ ↦ heq ▸ hg_gt j hgj le_rfl
      exact ⟨hlo₀.trans hev₀_lt.le, fun _ h ↦ Option.some.inj h ▸ hev₀_lt,
        fun m hm hmi ↦ (hf_le m hm hmi).trans_lt hev₀_lt,
        fun n hn hnj ↦ (hg_le n hn hnj).trans_lt hev₀_lt⟩
  obtain ⟨hlo_ev, hprev_lt, hf_lt_ev, hg_lt_ev⟩ := hprev_props
  obtain ⟨hi'_len, hf_le', hf_gt', hys_ne, hf_b⟩ := extractAxisSlice_spec Prod.fst Prod.snd
    linearInterp hf_ne hf_mono (hlo_f.trans hlo_ev) (hev_hi.trans hhi_f) hi_len hf_lt_ev hf_ge_ev
  obtain ⟨hj'_len, hg_le', hg_gt', hts_ne, hg_b⟩ := extractAxisSlice_spec Prod.snd Prod.fst
    ordinateInterp hg_ne hg_mono (hlo_g.trans hlo_ev) (hev_hi.trans hhi_g) hj_len hg_lt_ev hg_ge_ev
  exact ⟨hprev_lt, ⟨hi'_len, hj'_len, hlo_ev, hf_le', hf_gt', hg_le', hg_gt'⟩,
    hlo_ev, hev_hi, hys_ne, hts_ne, hf_b, hg_b⟩

private lemma composeRun_spec {βf βg : List (ℝ × ℝ)}
    (hf_ne : βf ≠ []) (hg_ne : βg ≠ [])
    (hf_mono : βf.Pairwise fun p q ↦ p.1 ≤ q.1) (hg_mono : βg.Pairwise fun p q ↦ p.2 ≤ q.2)
    {lo hi : ℝ} (hlo_f : (βf.head hf_ne).1 ≤ lo) (hlo_g : (βg.head hg_ne).2 ≤ lo)
    (hhi_f : hi ≤ (βf.getLast hf_ne).1) (hhi_g : hi ≤ (βg.getLast hg_ne).2)
    {prev : Option ℝ} {i j : ℕ} (hinv : SweepInv βf βg lo prev i j) :
    let es := (composeRun βf βg hi i j).1
    (∀ e ∈ es, EventStepSpec βf βg lo hi e) ∧
      (∀ ev₀, prev = some ev₀ → ∀ e ∈ es, ev₀ < e.ev) ∧
      es.Pairwise (fun e₁ e₂ ↦ e₁.ev < e₂.ev) ∧
      (∀ v, v ≤ hi →
        ((∃ (m : ℕ) (hm : m < βf.length), i ≤ m ∧ (βf[m]'hm).1 = v) ∨
          (∃ (n : ℕ) (hn : n < βg.length), j ≤ n ∧ (βg[n]'hn).2 = v)) →
        ∃ e ∈ es, e.ev = v) := by
  dsimp only
  by_cases hguard : (∃ hf : i < βf.length, (βf[i]'hf).1 ≤ hi) ∨
      (∃ hg : j < βg.length, (βg[j]'hg).2 ≤ hi)
  · rw [composeRun_step hguard]
    have _ := nextMergeStep_measure_lt hguard
    obtain ⟨hprev_lt, hinv', he_spec⟩ := nextMergeStep_inv_and_props hf_ne hg_ne hf_mono hg_mono
      hlo_f hlo_g hhi_f hhi_g hinv hguard
    set step := nextMergeStep βf βg hi i j
    obtain ⟨ih_spec, ih_gt, ih_pw, ih_hit⟩ := composeRun_spec hf_ne hg_ne hf_mono hg_mono
      hlo_f hlo_g hhi_f hhi_g hinv'
    refine ⟨fun e he ↦ (List.mem_cons.1 he).elim (· ▸ he_spec) (ih_spec e),
      fun ev₀ hprev_eq e he ↦ (List.mem_cons.1 he).elim (· ▸ hprev_lt ev₀ hprev_eq)
        fun he' ↦ (hprev_lt ev₀ hprev_eq).trans (ih_gt step.1.ev rfl e he'),
      List.pairwise_cons.2 ⟨ih_gt step.1.ev rfl, ih_pw⟩, fun v hv_hi hcoord ↦ ?_⟩
    by_cases heq : v = step.1.ev
    · exact ⟨step.1, List.mem_cons_self, heq.symm⟩
    · refine (ih_hit v hv_hi ?_).imp fun e ⟨he, hev⟩ ↦ ⟨List.mem_cons_of_mem _ he, hev⟩
      rcases hcoord with ⟨m, hm, him, hmv⟩ | ⟨n, hn, hjn, hnv⟩
      · refine Or.inl ⟨m, hm, not_lt.1 fun hmi' ↦ heq (hmv.symm.trans (le_antisymm
          (hinv'.2.2.2.1 m hm hmi') ?_)), hmv⟩
        have hfi := lt_of_le_of_lt him hm
        exact (chooseEventVal_spec hguard).2.1 hfi |>.trans (eq_or_lt_of_le him |>.elim
          (fun h ↦ h ▸ le_rfl) fun hlt ↦ List.pairwise_iff_getElem.1 hf_mono i m hfi hm hlt)
      · refine Or.inr ⟨n, hn, not_lt.1 fun hnj' ↦ heq (hnv.symm.trans (le_antisymm
          (hinv'.2.2.2.2.2.1 n hn hnj') ?_)), hnv⟩
        have hgj := lt_of_le_of_lt hjn hn
        exact (chooseEventVal_spec hguard).2.2.1 hgj |>.trans (eq_or_lt_of_le hjn |>.elim
          (fun h ↦ h ▸ le_rfl) fun hlt ↦ List.pairwise_iff_getElem.1 hg_mono j n hgj hn hlt)
  · rw [composeRun_stop hguard]
    refine ⟨by simp, by simp, List.Pairwise.nil, fun v hv_hi hcoord ↦ ?_⟩
    push Not at hguard
    rcases hcoord with ⟨m, hm, him, hmv⟩ | ⟨n, hn, hjn, hnv⟩
    · have hfi := lt_of_le_of_lt him hm
      have hgt := hguard.1 hfi
      have hfd : (βf[i]'hfi).1 ≤ v := by
        rw [← hmv]
        exact eq_or_lt_of_le him |>.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
          List.pairwise_iff_getElem.1 hf_mono i m hfi hm hlt
      linarith
    · have hgj := lt_of_le_of_lt hjn hn
      have hgt := hguard.2 hgj
      have hgd : (βg[j]'hgj).2 ≤ v := by
        rw [← hnv]
        exact eq_or_lt_of_le hjn |>.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
          List.pairwise_iff_getElem.1 hg_mono j n hgj hn hlt
      linarith
termination_by (βf.length - i) + (βg.length - j)

/-- Complete structural specification of the value-axis event list `composeEvents βf βg`. -/
theorem composeEvents_spec {βf βg : List (ℝ × ℝ)}
    (hf_ne : βf ≠ []) (hg_ne : βg ≠ [])
    (hf_mono : βf.Pairwise fun p q ↦ p.1 ≤ q.1) (hg_mono : βg.Pairwise fun p q ↦ p.2 ≤ q.2)
    (hle : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤
      min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2) :
    let lo := max (βf.head hf_ne).1 (βg.head hg_ne).2
    let hi := min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2
    let es := composeEvents βf βg
    (∀ e ∈ es, EventStepSpec βf βg lo hi e) ∧ es.Pairwise (fun e₁ e₂ ↦ e₁.ev < e₂.ev) ∧
      (∀ v ∈ Set.Icc lo hi,
        ((∃ p ∈ βf, p.1 = v) ∨ (∃ q ∈ βg, q.2 = v)) → ∃ e ∈ es, e.ev = v) := by
  classical
  set lo := max (βf.head hf_ne).1 (βg.head hg_ne).2
  set hi := min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2
  have hes : composeEvents βf βg = (composeRun βf βg hi
      (advanceWhile (fun p ↦ p.1 < lo) βf 0) (advanceWhile (fun p ↦ p.2 < lo) βg 0)).1 :=
    composeEvents_eq_composeRun_of_le hf_ne hg_ne hle
  rw [hes]
  have hinit := sweepInv_init hf_mono hg_mono lo
  obtain ⟨hspec, _, hpw, hhit⟩ := composeRun_spec hf_ne hg_ne hf_mono hg_mono
    (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) (min_le_right _ _) hinit
  refine ⟨hspec, hpw, fun v hv hcoord ↦ hhit v hv.2 ?_⟩
  rcases hcoord with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
    exact Or.inl ⟨m, hm, not_lt.1 fun hlt ↦ (hinit.2.2.1 m hm hlt).not_ge hv.1, rfl⟩
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hq
    exact Or.inr ⟨n, hn, not_lt.1 fun hlt ↦ (hinit.2.2.2.2.1 n hn hlt).not_ge hv.1, rfl⟩

/-- Every ordinate in `e.ys` and abscissa in `e.ts` lies on the completed graph of `βf` and `βg`. -/
theorem eventStepSpec_graphs {βf βg : List (ℝ × ℝ)} {lo hi : ℝ} {e : MergeEvent}
    (he : EventStepSpec βf βg lo hi e) :
    (∀ y ∈ e.ys, InCompletedGraph βf (e.ev, y)) ∧
      (∀ t ∈ e.ts, InCompletedGraph βg (t, e.ev)) := by
  obtain ⟨_, _, _, _, hf_b, hg_b⟩ := he
  refine ⟨fun y hy ↦ ?_, fun t ht ↦ ?_⟩
  · rcases hf_b with ⟨_, k, hk, hlt₁, hlt₂, hys⟩ | ⟨i, _, hi', _, heq_iff, hys⟩
    · rw [hys, List.mem_singleton] at hy; subst hy
      exact inCompletedGraph_linearInterp hk ⟨hlt₁, hlt₂⟩
    · rw [hys, List.mem_ofFn] at hy; obtain ⟨k, rfl⟩ := hy
      have hm : i + k.val < βf.length := by omega
      have hpt : (e.ev, (βf[i + k.val]'hm).2) = βf[i + k.val]'hm :=
        Prod.ext ((heq_iff (i + k.val) hm).2 ⟨by omega, by omega⟩).symm rfl
      rw [hpt]; exact inCompletedGraph_getElem hm
  · rcases hg_b with ⟨_, k, hk, hlt₁, hlt₂, hts⟩ | ⟨j, _, hj', _, heq_iff, hts⟩
    · rw [hts, List.mem_singleton] at ht; subst ht
      exact inCompletedGraph_ordinateInterp hk ⟨hlt₁, hlt₂⟩
    · rw [hts, List.mem_ofFn] at ht; obtain ⟨k, rfl⟩ := ht
      have hn : j + k.val < βg.length := by omega
      have hpt : ((βg[j + k.val]'hn).1, e.ev) = βg[j + k.val]'hn :=
        Prod.ext rfl ((heq_iff (j + k.val) hn).2 ⟨by omega, by omega⟩).symm
      rw [hpt]; exact inCompletedGraph_getElem hn

/-- Every point in `e.rawPoints` pairs an abscissa from `e.ts` with an ordinate from `e.ys`. -/
theorem mem_rawPoints_coords {e : MergeEvent} {pt : ℝ × ℝ} (hpt : pt ∈ e.rawPoints) :
    pt.1 ∈ e.ts ∧ pt.2 ∈ e.ys := by
  rw [MergeEvent.rawPoints_def] at hpt
  split_ifs at hpt with hne
  · rcases List.mem_append.1 hpt with hbot | hright
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hbot; exact ⟨ht, List.head_mem hne.1⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hright
      exact ⟨List.getLast_mem hne.2, List.mem_of_mem_tail hy⟩
  · simp at hpt

private lemma pairwise_le_rawPoints {e : MergeEvent}
    (hys_pw : e.ys.Pairwise (· ≤ ·)) (hts_pw : e.ts.Pairwise (· ≤ ·)) :
    e.rawPoints.Pairwise (fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2) := by
  rw [MergeEvent.rawPoints_def]
  split_ifs with hne
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_map.2 (hts_pw.imp fun h ↦ ⟨h, le_rfl⟩),
      List.pairwise_map.2 (hys_pw.tail.imp fun h ↦ ⟨le_rfl, h⟩), fun p hp q hq ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    refine ⟨?_, ?_⟩
    · have hlast := (List.dropLast_append_getLast hne.2).symm ▸ hts_pw
      rw [List.pairwise_append] at hlast
      rcases List.mem_append.1 ((List.dropLast_append_getLast hne.2).symm ▸ ht) with hd | hs
      · exact hlast.2.2 t hd _ (List.mem_singleton_self _)
      · rw [List.mem_singleton.1 hs]
    · have hcons := (List.cons_head_tail hne.1).symm ▸ hys_pw
      rw [List.pairwise_cons] at hcons; exact hcons.1 y hy
  · exact List.Pairwise.nil

private lemma isBreakpointChain_foldl_emitPoint {pts acc : List (ℝ × ℝ)}
    (hacc : IsBreakpointChain acc)
    (hpw : pts.Pairwise fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2)
    (hbnd : ∀ p ∈ pts, ∀ h : acc ≠ [], (acc.getLast h).1 ≤ p.1 ∧ (acc.getLast h).2 ≤ p.2) :
    IsBreakpointChain (pts.foldl emitPoint acc) := by
  induction pts generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    rw [List.pairwise_cons] at hpw
    exact ih (hacc.emitPoint (hbnd p List.mem_cons_self)) hpw.2 fun q hq _ ↦ by
      rw [getLast_emitPoint]; exact hpw.1 q hq

private lemma foldl_emitPoint_eq_append_of_pairwise_lt {pts acc : List (ℝ × ℝ)}
    (hpw : pts.Pairwise fun p q ↦ p.1 < q.1)
    (hbnd : ∀ p ∈ pts, ∀ h : acc ≠ [], (acc.getLast h).1 < p.1) :
    pts.foldl emitPoint acc = acc ++ pts := by
  induction pts generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rw [List.pairwise_cons] at hpw
    have hp_eq : emitPoint acc p = acc ++ [p] :=
      eq_or_ne acc [] |>.elim (fun h ↦ by simp [h]) fun hne ↦
        emitPoint_of_getLast_ne hne fun heq ↦
          (hbnd p List.mem_cons_self hne).ne (congrArg Prod.fst heq)
    simp only [List.foldl_cons, hp_eq]
    rw [ih hpw.2 fun q hq _ ↦ by
      simp only [ne_eq, List.cons_ne_self, not_false_eq_true, List.getLast_append_of_ne_nil,
        List.getLast_singleton]
      exact hpw.1 q hq]
    simp

/-- For any two breakpoint chains `βf` and `βg` (even without `(H)`), `composeChain βf βg` is a
valid breakpoint chain. -/
theorem isBreakpointChain_composeChain {βf βg : List (ℝ × ℝ)}
    (hβf : IsBreakpointChain βf) (hβg : IsBreakpointChain βg) :
    IsBreakpointChain (composeChain βf βg) := by
  classical
  rcases eq_or_ne βf [] with rfl | hf_ne; · simp
  rcases eq_or_ne βg [] with rfl | hg_ne; · simp
  by_cases hlt : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 <
      max (βf.head hf_ne).1 (βg.head hg_ne).2
  · have hempty : composeChain βf βg = [] := composeChain_eq_nil_of_lt hf_ne hg_ne hlt
    rw [hempty]; exact isBreakpointChain_nil
  · rw [composeChain_eq_foldl_composeEvents, foldl_emit_eq_foldl_flatMap]
    obtain ⟨hspec, hpw_ev, _⟩ := composeEvents_spec hf_ne hg_ne
      (hβf.pairwise_le.imp fun h ↦ h.1) (hβg.pairwise_le.imp fun h ↦ h.2) (not_lt.1 hlt)
    refine isBreakpointChain_foldl_emitPoint isBreakpointChain_nil ?_ (by simp)
    rw [List.pairwise_flatMap]
    refine ⟨fun e he ↦ ?_, hpw_ev.imp_of_mem fun {e₁ e₂} he₁ he₂ hev_lt p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    · obtain ⟨_, _, _, _, hf_b, hg_b⟩ := hspec e he
      refine pairwise_le_rawPoints ?_ ?_
      · rcases hf_b with ⟨_, _, _, _, _, hys⟩ | ⟨i, _, _, _, _, hys⟩
        · rw [hys]; exact List.pairwise_singleton _ _
        · rw [hys, List.pairwise_ofFn]; intro a b hab
          exact (List.pairwise_iff_getElem.1 hβf.pairwise_le (i + a.val) (i + b.val)
            (by omega) (by omega) (by rw [Fin.lt_def] at hab; omega)).2
      · rcases hg_b with ⟨_, _, _, _, _, hts⟩ | ⟨j, _, _, _, _, hts⟩
        · rw [hts]; exact List.pairwise_singleton _ _
        · rw [hts, List.pairwise_ofFn]; intro a b hab
          exact (List.pairwise_iff_getElem.1 hβg.pairwise_le (j + a.val) (j + b.val)
            (by omega) (by omega) (by rw [Fin.lt_def] at hab; omega)).1
    · obtain ⟨hg_f₁, hg_g₁⟩ := eventStepSpec_graphs (hspec e₁ he₁)
      obtain ⟨hg_f₂, hg_g₂⟩ := eventStepSpec_graphs (hspec e₂ he₂)
      obtain ⟨ht₁, hy₁⟩ := mem_rawPoints_coords hp₁
      obtain ⟨ht₂, hy₂⟩ := mem_rawPoints_coords hp₂
      exact ⟨inCompletedGraph_fst_le_of_snd_lt hβg (p₁ := (p₁.1, e₁.ev)) (p₂ := (p₂.1, e₂.ev))
          (hg_g₁ _ ht₁) (hg_g₂ _ ht₂) hev_lt,
        inCompletedGraph_snd_le_of_fst_lt hβf (p₁ := (e₁.ev, p₁.2)) (p₂ := (e₂.ev, p₂.2))
          (hg_f₁ _ hy₁) (hg_f₂ _ hy₂) hev_lt⟩

/-- When `βf` carries no vertical run and `βg` is a breakpoint chain, every event `e` of
`composeEvents βf βg` gathers a single outer ordinate (`e.ys.length = 1` and `e.ys.tail = []`), so
the right-edge loop of `MergeEvent.emit` never emits any points. -/
theorem length_ys_eq_one_of_mem_composeEvents {βf βg : List (ℝ × ℝ)}
    (hnvf : HasNoVerticalRun βf) (hβg : IsBreakpointChain βg)
    {e : MergeEvent} (he : e ∈ composeEvents βf βg) :
    e.ys.length = 1 ∧ e.ys.tail = [] := by
  classical
  rcases eq_or_ne βf [] with rfl | hf_ne; · simp at he
  rcases eq_or_ne βg [] with rfl | hg_ne; · simp at he
  by_cases hlt : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 <
      max (βf.head hf_ne).1 (βg.head hg_ne).2
  · have : composeEvents βf βg = [] := composeEvents_eq_nil_of_lt hf_ne hg_ne hlt
    simp [this] at he
  · obtain ⟨hspec, _, _⟩ := composeEvents_spec hf_ne hg_ne
      ((hasNoVerticalRun_iff.1 hnvf).imp le_of_lt) (hβg.pairwise_le.imp fun h ↦ h.2)
      (not_lt.1 hlt)
    obtain ⟨_, _, _, _, hf_b, _⟩ := hspec e he
    have hlen : e.ys.length = 1 := by
      rcases hf_b with ⟨_, _, _, _, _, hys⟩ | ⟨i, i', hi', hilt, heq_iff, hys⟩
      · simp [hys]
      · have hdiff : i' - i = 1 := by
          by_contra hne1
          have hm₀ : i < βf.length := by omega
          have hm₁ : i + 1 < βf.length := by omega
          have heq₀ := (heq_iff i hm₀).2 ⟨le_rfl, hilt⟩
          have heq₁ := (heq_iff (i + 1) hm₁).2 ⟨by omega, by omega⟩
          linarith [List.pairwise_iff_getElem.1 (hasNoVerticalRun_iff.1 hnvf)
            i (i + 1) hm₀ hm₁ (Nat.lt_succ_self i)]
        simp [hys, hdiff]
    exact ⟨hlen, List.eq_nil_of_length_eq_zero (by simp [hlen])⟩

/-- If neither `βf` nor `βg` carries a vertical run (with `IsBreakpointChain βg`), then the output
`composeChain βf βg` carries no vertical run. -/
theorem hasNoVerticalRun_composeChain {βf βg : List (ℝ × ℝ)}
    (hnvf : HasNoVerticalRun βf) (hβg : IsBreakpointChain βg) (hnvg : HasNoVerticalRun βg) :
    HasNoVerticalRun (composeChain βf βg) := by
  classical
  rcases eq_or_ne βf [] with rfl | hf_ne; · simp
  rcases eq_or_ne βg [] with rfl | hg_ne; · simp
  by_cases hlt : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 <
      max (βf.head hf_ne).1 (βg.head hg_ne).2
  · have : composeChain βf βg = [] := composeChain_eq_nil_of_lt hf_ne hg_ne hlt
    rw [this]; exact hasNoVerticalRun_nil
  · obtain ⟨hspec, hpw_ev, _⟩ := composeEvents_spec hf_ne hg_ne
      ((hasNoVerticalRun_iff.1 hnvf).imp le_of_lt) (hβg.pairwise_le.imp fun h ↦ h.2)
      (not_lt.1 hlt)
    have hpw_pts : ((composeEvents βf βg).flatMap MergeEvent.rawPoints).Pairwise
        (fun p q ↦ p.1 < q.1) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun e he ↦ ?_, ?_⟩
      · have htail := (length_ys_eq_one_of_mem_composeEvents hnvf hβg he).2
        obtain ⟨_, _, hys_ne, hts_ne, _, hg_b⟩ := hspec e he
        have hraw : e.rawPoints = e.ts.map (fun t ↦ (t, e.ys.head hys_ne)) := by
          rw [MergeEvent.rawPoints_def]
          have hne : e.ys ≠ [] ∧ e.ts ≠ [] := ⟨hys_ne, hts_ne⟩
          simp [hne, htail]
        rw [hraw, List.pairwise_map]
        rcases hg_b with ⟨_, _, _, _, _, hts⟩ | ⟨j, _, _, _, _, hts⟩
        · rw [hts]; exact List.pairwise_singleton _ _
        · rw [hts, List.pairwise_ofFn]; intro a b hab
          exact List.pairwise_iff_getElem.1 (hasNoVerticalRun_iff.1 hnvg) (j + a.val) (j + b.val)
            (by omega) (by omega) (by rw [Fin.lt_def] at hab; omega)
      · refine hpw_ev.imp_of_mem fun {e₁ e₂} he₁ he₂ hev_lt p₁ hp₁ p₂ hp₂ ↦ ?_
        obtain ⟨_, hg_g₁⟩ := eventStepSpec_graphs (hspec e₁ he₁)
        obtain ⟨_, hg_g₂⟩ := eventStepSpec_graphs (hspec e₂ he₂)
        exact lt_of_le_of_ne
          (inCompletedGraph_fst_le_of_snd_lt hβg (p₁ := (p₁.1, e₁.ev)) (p₂ := (p₂.1, e₂.ev))
            (hg_g₁ _ (mem_rawPoints_coords hp₁).1) (hg_g₂ _ (mem_rawPoints_coords hp₂).1) hev_lt)
          fun hfst ↦ hev_lt.ne (inCompletedGraph_snd_eq_of_fst_eq hnvg
            (hg_g₁ _ (mem_rawPoints_coords hp₁).1)
            (hfst ▸ hg_g₂ _ (mem_rawPoints_coords hp₂).1))
    rw [composeChain_eq_foldl_composeEvents, foldl_emit_eq_foldl_flatMap,
      foldl_emitPoint_eq_append_of_pairwise_lt hpw_pts (by simp), List.nil_append,
      hasNoVerticalRun_iff]
    exact hpw_pts

end Papers.arxiv_2609_29597
