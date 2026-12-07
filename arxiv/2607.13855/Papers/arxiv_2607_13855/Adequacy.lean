module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim T. Waddington, Alexander V.
   Gheorghiu, David J. Pym, "Inferentialist Game Semantics (Extended Abstract)",
   arXiv:2607.13855, https://arxiv.org/abs/2607.13855. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13855.GameSoundness

/-!
# Completeness and Adequacy of the Game Interpretation

Formalization of completeness of the game interpretation with respect to atomic derivability in
the translated base (Theorem 15) and the resulting adequacy characterization (Corollary 16),
following Section 5 of Waddington, Gheorghiu, and Pym (*Inferentialist Game Semantics*,
`arXiv:2607.13855v2`).

All results are proved under standard Lean axioms over an arbitrary universe-polymorphic atom
carrier `At : Type u`.

## Main declarations

- **Completeness for the game interpretation (Theorem 15)**:
  `baseDerivable_toBase_of_hasWinningStrategy`.
- **Adequacy and stalling counterexample (Corollary 16)**:
  `baseDerivable_iff_hasWinningStrategy_toArena`,
  `hasWinningStrategy_iff_baseDerivable_toBase`,
  `exists_literal_stalling_not_baseDerivable`.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`):
  - Theorem 15 (`\label{thm:strategy-derivability}`, lines 893–991):
    `baseDerivable_toBase_of_hasWinningStrategy`.
  - Corollary 16 (`\label{cor:adequacy}`, lines 995–1008):
    `baseDerivable_iff_hasWinningStrategy_toArena`,
    `hasWinningStrategy_iff_baseDerivable_toBase`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Auxiliary Play Invariants -/

private lemma isPlay_ptr_question_spec {At : Type u} {A : AtomicArena At} {r : At}
    {init : List At} {body : List (Step At)} (h : IsPlay A r init body) :
    ∀ (i : ℕ) (hi : i < body.length) (k : ℕ), (body[i]).ptr = some k →
      ∃ (hk : k < i), (body[k]).move.kind = .question ∧
        (body[i]).move.player = (body[k]).move.player.other ∧
        ∃ u, (body[k]).move.datum = .node u := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | @snoc b s _ hstep ih =>
      intro i hi k hptr
      by_cases hlt : i < b.length
      · rw [List.getElem_append_left hlt] at hptr
        rcases ih i hlt k hptr with ⟨hk, hkq, hkp, u, hku⟩
        have hkb : k < b.length := lt_trans hk hlt
        refine ⟨hk, ?_, ?_, u, ?_⟩
        · rwa [List.getElem_append_left hkb]
        · rwa [List.getElem_append_left hlt, List.getElem_append_left hkb]
        · rwa [List.getElem_append_left hkb]
      · have heq : i = b.length := by simp at hi; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at hptr
        rcases isLegalStep_iff.mp hstep with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hptr
        cases mk with
        | question =>
            rcases hbody with ⟨hk, u, _, hkq, hku, _, _, _, _, hp, _⟩
            refine ⟨hk, ?_, ?_, u, ?_⟩
            · rwa [List.getElem_append_left hk]
            · simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_singleton, List.getElem_append_left hk]
              exact hp
            · rwa [List.getElem_append_left hk]
        | answer =>
            rcases hbody with ⟨hk, u, hkq, hku, _, _, hp, _, _⟩
            refine ⟨hk, ?_, ?_, u, ?_⟩
            · rwa [List.getElem_append_left hk]
            · simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_singleton, List.getElem_append_left hk]
              exact hp
            · rwa [List.getElem_append_left hk]

private lemma isPlay_oQuestion_ptr_some {At : Type u} {A : AtomicArena At} {r : At}
    {init : List At} {body : List (Step At)} (h : IsPlay A r init body) :
    ∀ (j : ℕ) (hj : j < body.length),
      (body[j]).move.player = .O → (body[j]).move.kind = .question →
      ∃ k, (body[j]).ptr = some k := by
  induction h with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | @snoc b s _ hstep ih =>
      intro j hj hjO hjq
      by_cases hlt : j < b.length
      · rw [List.getElem_append_left hlt] at hjO hjq ⊢
        exact ih j hlt hjO hjq
      · have heq : j = b.length := by simp at hj; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at hjO hjq ⊢
        rcases isLegalStep_iff.mp hstep with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hjq
        cases ptr with
        | none =>
            have hp : p = .P := hbody.2.1
            rw [hp] at hjO
            cases hjO
        | some k => exact ⟨k, rfl⟩

private lemma isPlay_question_datum_node {At : Type u} {A : AtomicArena At} {r : At}
    {init : List At} {body : List (Step At)} (h : IsPlay A r init body) :
    ∀ (k : ℕ) (hk : k < body.length),
      (body[k]).move.kind = .question → ∃ u, (body[k]).move.datum = .node u := by
  induction h with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | @snoc b s _ hstep ih =>
      intro k hk hkq
      by_cases hlt : k < b.length
      · rw [List.getElem_append_left hlt] at hkq ⊢
        exact ih k hlt hkq
      · have heq : k = b.length := by simp at hk; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at hkq ⊢
        rcases isLegalStep_iff.mp hstep with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hkq
        cases ptr with
        | none => rcases hbody with ⟨_, _, v, hv, _⟩; exact ⟨v, hv⟩
        | some _ => rcases hbody with ⟨_, _, v, _, _, _, hv, _⟩; exact ⟨v, hv⟩

private lemma not_isAnsweredAt_snoc_iff {At : Type u} {body : List (Step At)} {s : Step At}
    {k : ℕ} :
    ¬ IsAnsweredAt (body ++ [s]) k ↔
      ¬ IsAnsweredAt body k ∧ ¬ (s.move.kind = .answer ∧ s.ptr = some k) := by
  simp only [isAnsweredAt_iff, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun ⟨t, ht, htk, htp⟩ ↦ h ⟨t, Or.inl ht, htk, htp⟩,
      fun ⟨hsk, hsp⟩ ↦ h ⟨s, Or.inr rfl, hsk, hsp⟩⟩
  · rintro ⟨hb, hs⟩ ⟨t, ht | rfl, htk, htp⟩
    · exact hb ⟨t, ht, htk, htp⟩
    · exact hs ⟨htk, htp⟩

private lemma isPlay_parent_unanswered {At : Type u} {A : AtomicArena At} {r : At}
    {init : List At} {body : List (Step At)} (h : IsPlay A r init body) :
    ∀ (j : ℕ) (hj : j < body.length) (k : ℕ),
      (body[j]).move.kind = .question → (body[j]).ptr = some k →
      ¬ IsAnsweredAt body j → ¬ IsAnsweredAt body k := by
  induction h with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | @snoc b s _ hstep ih =>
      intro j hj k hjq hjp hjna
      rw [not_isAnsweredAt_snoc_iff] at hjna ⊢
      by_cases hlt : j < b.length
      · rw [List.getElem_append_left hlt] at hjq hjp
        refine ⟨ih j hlt k hjq hjp hjna.1, ?_⟩
        rintro ⟨hsk, hsp⟩
        rcases isLegalStep_iff.mp hstep with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hsk; cases hsp
        rcases hbody with ⟨_, _, _, _, _, _, _, hwb, _⟩
        exact hjna.1 (hwb j hlt hjq hjp)
      · have heq : j = b.length := by simp at hj; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at hjq hjp
        rcases isLegalStep_iff.mp hstep with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hjq; cases hjp
        rcases hbody with ⟨_, _, _, _, _, hna, _⟩
        exact ⟨hna, fun ⟨h, _⟩ ↦ by cases h⟩

private lemma hasOAnswerLabel_mono_append {At : Type u} {init : List At}
    {body suff : List (Step At)} {a : At} (h : HasOAnswerLabel init body a) :
    HasOAnswerLabel init (body ++ suff) a := by
  rcases hasOAnswerLabel_iff.mp h with ha | ⟨t, ht, hO, ha, hl⟩
  · exact hasOAnswerLabel_iff.mpr (Or.inl ha)
  · exact hasOAnswerLabel_iff.mpr (Or.inr ⟨t, List.mem_append_left suff ht, hO, ha, hl⟩)

private lemma isPlay_pAnswer_hasOAnswerLabel {At : Type u} {A : AtomicArena At} {r : At}
    {init : List At} {body : List (Step At)} (h : IsPlay A r init body) :
    ∀ (j : ℕ) (hj : j < body.length) (w : ArenaNode At),
      (body[j]).move.player = .O → (body[j]).move.kind = .question →
      (body[j]).move.datum = .node w → IsAnsweredAt body j →
      HasOAnswerLabel init body w.label := by
  induction h with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | @snoc b s hb hstep ih =>
      intro j hj w hjO hjq hjw hans
      rcases isAnsweredAt_iff.mp hans with ⟨t, ht, htk, htp⟩
      have hlt : j < b.length := by
        rcases List.mem_append.mp ht with htb | hts
        · rcases List.mem_iff_getElem.mp htb with ⟨m, hm, rfl⟩
          exact lt_trans (hb.ptr_lt m hm j htp) hm
        · cases List.mem_singleton.mp hts
          exact hstep.ptr_lt htp
      rw [List.getElem_append_left hlt] at hjO hjq hjw
      rcases List.mem_append.mp ht with htb | hts
      · exact hasOAnswerLabel_mono_append
          (ih j hlt w hjO hjq hjw (isAnsweredAt_iff.mpr ⟨t, htb, htk, htp⟩))
      · cases List.mem_singleton.mp hts
        rcases isLegalStep_iff.mp hstep with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases htk; cases htp
        rcases hbody with ⟨_, u, _, hbu, _, _, hp, _, hlab⟩
        have huw : u = w := MoveDatum.node.inj (hbu.symm.trans hjw)
        subst huw
        have hpP : p = .P := by simpa [hjO, Player.other_O] using hp
        exact hasOAnswerLabel_mono_append (hlab hpP)

private lemma not_isAnsweredAt_length {At : Type u} {A : AtomicArena At} {r : At}
    {init : List At} {body : List (Step At)} {s : Step At}
    (hb : IsPlay A r init body) (hsq : s.move.kind = .question) :
    ¬ IsAnsweredAt (body ++ [s]) body.length := by
  rw [not_isAnsweredAt_snoc_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h, _⟩ ↦ by rw [hsq] at h; cases h⟩
  rcases isAnsweredAt_iff.mp h with ⟨t, ht, _, htp⟩
  rcases List.mem_iff_getElem.mp ht with ⟨m, hm, rfl⟩
  have := hb.ptr_lt m hm body.length htp
  omega

/-! ### Completeness for the Game Interpretation (Theorem 15) -/

private structure CounterInv {At : Type u} (A : AtomicArena At) (P : Finset At) (r : At)
    (body : List (Step At)) (Bcur : Base At) : Prop where
  baseSub : toBase A ⊆ Bcur
  noInitAns : ¬ HasInitialAnswer body
  oAnsDeriv : ∀ s ∈ body, s.move.player = .O → s.move.kind = .answer →
    BaseDerivable Bcur (↑P) s.move.label
  pQInBase : ∀ s ∈ body, s.move.player = .P → s.move.kind = .question →
    ∀ v, s.move.datum = .node v → toBaseTree v.subtree ∈ Bcur
  oQPremSub : ∀ s ∈ body, s.move.player = .O → s.move.kind = .question →
    ∀ w, s.move.datum = .node w → (↑(toBaseTree w.subtree).premisses : Base At) ⊆ Bcur
  atMostOneUnansChild : ∀ (k j₁ j₂ : ℕ) (hk : k < body.length) (hj₁ : j₁ < body.length)
    (hj₂ : j₂ < body.length),
    (body[k]).move.player = .P → (body[k]).move.kind = .question →
    (body[j₁]).move.kind = .question → (body[j₁]).ptr = some k → ¬ IsAnsweredAt body j₁ →
    (body[j₂]).move.kind = .question → (body[j₂]).ptr = some k → ¬ IsAnsweredAt body j₂ →
    j₁ = j₂
  oddReady : Odd body.length →
    ∃ (k : ℕ) (hk : k < body.length),
      (body[k]).move.player = .P ∧ (body[k]).move.kind = .question ∧ ¬ IsAnsweredAt body k ∧
      ∀ (j : ℕ) (hj : j < body.length),
        (body[j]).move.kind = .question → (body[j]).ptr = some k → IsAnsweredAt body j
  unansO : (¬ BaseDerivable Bcur (↑P) r) ∨
    ∃ (j : ℕ) (hj : j < body.length),
      (body[j]).move.player = .O ∧ (body[j]).move.kind = .question ∧
      ¬ IsAnsweredAt body j ∧ ¬ BaseDerivable Bcur (↑P) (body[j]).move.label

private lemma CounterInv.baseDerivable_of_hasOAnswerLabel {At : Type u} {A : AtomicArena At}
    {P : Finset At} {r : At} {init : List At} {body : List (Step At)} {Bcur : Base At}
    (hinit : ∀ a, a ∈ init ↔ a ∈ P) (inv : CounterInv A P r body Bcur) {a : At}
    (h : HasOAnswerLabel init body a) : BaseDerivable Bcur (↑P) a := by
  rcases hasOAnswerLabel_iff.mp h with ha | ⟨t, ht, hO, ha, rfl⟩
  · exact BaseDerivable.ref (Finset.mem_coe.mpr ((hinit a).mp ha))
  · exact inv.oAnsDeriv t ht hO ha

private lemma CounterInv.nil {At : Type u} {A : AtomicArena At} {P : Finset At} {r : At}
    (hnd : ¬ BaseDerivable (toBase A) (↑P) r) : CounterInv A P r [] (toBase A) where
  baseSub := Set.Subset.rfl
  noInitAns := not_hasInitialAnswer_nil
  oAnsDeriv _ hs := absurd hs List.not_mem_nil
  pQInBase _ hs := absurd hs List.not_mem_nil
  oQPremSub _ hs := absurd hs List.not_mem_nil
  atMostOneUnansChild _ _ _ hk := absurd hk (Nat.not_lt_zero _)
  oddReady ho := absurd (⟨0, rfl⟩ : Even 0) (Nat.not_even_iff_odd.mpr ho)
  unansO := Or.inl hnd

private lemma CounterInv.step_even {At : Type u} {A : AtomicArena At} {P : Finset At} {r : At}
    {init : List At} {body : List (Step At)} {Bcur : Base At} {s : Step At}
    (hinit : ∀ a, a ∈ init ↔ a ∈ P) (hplay : IsPlay A r init body)
    (inv : CounterInv A P r body Bcur) (heven : Even body.length)
    (hleg : IsLegalStep A r init body s) : CounterInv A P r (body ++ [s]) Bcur := by
  have hsP : s.move.player = .P := hleg.player_of_even heven
  rcases isLegalStep_iff.mp hleg with ⟨_, hbody⟩
  rcases s with ⟨⟨p, mk, d⟩, ptr⟩
  dsimp only at hsP
  cases hsP
  cases mk with
  | answer =>
      cases ptr with
      | none =>
          exfalso
          rcases hbody with ⟨_, _, _, hall, hr⟩
          rcases inv.unansO with hnr | ⟨j, hj, _, hjq, hjna, _⟩
          · rcases hr with hr_init | hr_root
            · exact hnr (BaseDerivable.ref (Finset.mem_coe.mpr ((hinit r).mp hr_init)))
            · rcases hasRootOAnswer_iff.mp hr_root with ⟨t, ht, hO, ha, v, hdv, _, hvl⟩
              have htl : t.move.label = r := by
                rcases t with ⟨⟨_, _, dt⟩, _⟩
                dsimp only at hdv
                cases hdv
                simpa [Move.label_node] using hvl
              exact hnr (htl ▸ inv.oAnsDeriv t ht hO ha)
          · exact hjna (hall j hj hjq)
      | some j =>
          rcases hbody with ⟨hj, u, hjq, hju, hjna, hdu, hp, _, hlab⟩
          have hjO : (body[j]).move.player = .O := by
            cases hbp : (body[j]).move.player with
            | P =>
                rw [hbp, Player.other_P] at hp
                cases hp
            | O => rfl
          have hu_der : BaseDerivable Bcur (↑P) u.label :=
            inv.baseDerivable_of_hasOAnswerLabel hinit (hlab rfl)
          have hjl : (body[j]).move.label = u.label := by
            cases htm : (body[j]).move with
            | mk pl ki dt =>
                simp only [htm] at hju
                cases hju
                exact Move.label_node pl ki u
          refine ⟨inv.baseSub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hasInitialAnswer_append_singleton]
            rintro (h | h)
            · exact inv.noInitAns h
            · cases (isInitialAnswerStep_iff.mp h).2.2
          · intro t ht hO ha
            rcases List.mem_append.mp ht with htb | hts
            · exact inv.oAnsDeriv t htb hO ha
            · cases List.mem_singleton.mp hts; cases hO
          · intro t ht hP hq v hv
            rcases List.mem_append.mp ht with htb | hts
            · exact inv.pQInBase t htb hP hq v hv
            · cases List.mem_singleton.mp hts; cases hq
          · intro t ht hO hq w hw
            rcases List.mem_append.mp ht with htb | hts
            · exact inv.oQPremSub t htb hO hq w hw
            · cases List.mem_singleton.mp hts; cases hO
          · intro k j₁ j₂ hk hj₁ hj₂ hkP hkq hj₁q hj₁p hj₁na hj₂q hj₂p hj₂na
            have hk_lt : k < body.length := by
              by_contra hge
              have heq : k = body.length := by simp at hk; omega
              subst heq; simp at hkq
            have hj₁_lt : j₁ < body.length := by
              by_contra hge
              have heq : j₁ = body.length := by simp at hj₁; omega
              subst heq; simp at hj₁q
            have hj₂_lt : j₂ < body.length := by
              by_contra hge
              have heq : j₂ = body.length := by simp at hj₂; omega
              subst heq; simp at hj₂q
            rw [List.getElem_append_left hk_lt] at hkP hkq
            rw [List.getElem_append_left hj₁_lt] at hj₁q hj₁p
            rw [List.getElem_append_left hj₂_lt] at hj₂q hj₂p
            exact inv.atMostOneUnansChild k j₁ j₂ hk_lt hj₁_lt hj₂_lt hkP hkq hj₁q hj₁p
              (not_isAnsweredAt_snoc_iff.mp hj₁na).1 hj₂q hj₂p
              (not_isAnsweredAt_snoc_iff.mp hj₂na).1
          · intro _
            rcases isPlay_oQuestion_ptr_some hplay j hj hjO hjq with ⟨k, hjk⟩
            rcases isPlay_ptr_question_spec hplay j hj k hjk with ⟨hkj, hkq, hjp, _⟩
            have hk_lt : k < body.length := lt_trans hkj hj
            have hkP : (body[k]).move.player = .P := by
              rw [hjO] at hjp
              cases hbp : (body[k]).move.player with
              | P => rfl
              | O => rw [hbp, Player.other_O] at hjp; cases hjp
            have hkna : ¬ IsAnsweredAt body k :=
              isPlay_parent_unanswered hplay j hj k hjq hjk hjna
            refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
            · simp
              omega
            · rw [List.getElem_append_left hk_lt]
              exact hkP
            · rw [List.getElem_append_left hk_lt]
              exact hkq
            · rw [not_isAnsweredAt_snoc_iff]
              exact ⟨hkna, fun ⟨_, hsp⟩ ↦ by
                have := Option.some.inj hsp; omega⟩
            · intro j' hj' hj'q hj'p
              have hj'_lt : j' < body.length := by
                by_contra hge
                have heq : j' = body.length := by simp at hj'; omega
                subst heq; simp at hj'q
              rw [List.getElem_append_left hj'_lt] at hj'q hj'p
              by_cases hjeq : j' = j
              · subst hjeq
                exact isAnsweredAt_iff.mpr ⟨_, List.mem_append_right body
                  (List.mem_singleton_self _), rfl, rfl⟩
              · by_contra hna'
                have hna_b : ¬ IsAnsweredAt body j' := (not_isAnsweredAt_snoc_iff.mp hna').1
                exact hjeq (inv.atMostOneUnansChild k j' j hk_lt hj'_lt hj hkP hkq hj'q hj'p
                  hna_b hjq hjk hjna)
          · rcases inv.unansO with hnr | ⟨m, hm, hmO, hmq, hmna, hmnd⟩
            · exact Or.inl hnr
            · have hmj : m ≠ j := by
                intro heq
                subst heq
                exact hmnd (hjl.symm ▸ hu_der)
              refine Or.inr ⟨m, by simp; omega,
                by rw [List.getElem_append_left hm]; exact hmO,
                by rw [List.getElem_append_left hm]; exact hmq, ?_,
                by rw [List.getElem_append_left hm]; exact hmnd⟩
              rw [not_isAnsweredAt_snoc_iff]
              exact ⟨hmna, fun ⟨_, hsp⟩ ↦ hmj (Option.some.inj hsp).symm⟩
  | question =>
      have hs_in_base : ∀ v, d = .node v → toBaseTree v.subtree ∈ Bcur := by
        intro v hv
        cases ptr with
        | none =>
            rcases hbody with ⟨_, _, w, hw, hwA, hwr⟩
            cases hw.symm.trans hv
            have hsub : v.subtree = v.root := by
              conv_lhs => rw [ArenaNode.eq_mkRoot_of_isRoot hwr, ArenaNode.subtree_mkRoot]
            rw [hsub]
            exact inv.baseSub (mem_toBase_iff.mpr ⟨v.root, ArenaNode.inArena_iff.mp hwA, rfl⟩)
        | some j =>
            rcases hbody with ⟨hj, w, v', hjq, hjw, _, hv', _, hch, hp, _⟩
            cases hv'.symm.trans hv
            have hjO : (body[j]).move.player = .O := by
              cases hbp : (body[j]).move.player with
              | P => rw [hbp, Player.other_P] at hp; cases hp
              | O => rfl
            have hprem : toBaseTree v.subtree ∈ (toBaseTree w.subtree).premisses :=
              mem_premisses_toBaseTree_iff.mpr ⟨v.subtree, hch.subtree_mem_children, rfl⟩
            exact inv.oQPremSub (body[j]) (List.getElem_mem hj) hjO hjq w hjw
              (Finset.mem_coe.mpr hprem)
      have hs_not_child_P : ∀ (k : ℕ) (hk : k < body.length),
          (body[k]).move.player = .P → ptr ≠ some k := by
        intro k hk hkP hpk
        cases ptr with
        | none => cases hpk
        | some j =>
            have hjk : j = k := Option.some.inj hpk
            subst hjk
            rcases hbody with ⟨_, _, _, _, _, _, _, _, _, hp, _⟩
            rw [hkP, Player.other_P] at hp; cases hp
      have hs_ptr_ne_len : ptr ≠ some body.length := by
        intro hpl
        cases ptr with
        | none => cases hpl
        | some j =>
            have hjeq : j = body.length := Option.some.inj hpl
            subst hjeq
            rcases hbody with ⟨hj, _⟩; exact Nat.lt_irrefl _ hj
      refine ⟨inv.baseSub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hasInitialAnswer_append_singleton]
        rintro (h | h)
        · exact inv.noInitAns h
        · cases (isInitialAnswerStep_iff.mp h).2.1
      · intro t ht hO ha
        rcases List.mem_append.mp ht with htb | hts
        · exact inv.oAnsDeriv t htb hO ha
        · cases List.mem_singleton.mp hts; cases hO
      · intro t ht hP hq v hv
        rcases List.mem_append.mp ht with htb | hts
        · exact inv.pQInBase t htb hP hq v hv
        · cases List.mem_singleton.mp hts; exact hs_in_base v hv
      · intro t ht hO hq w hw
        rcases List.mem_append.mp ht with htb | hts
        · exact inv.oQPremSub t htb hO hq w hw
        · cases List.mem_singleton.mp hts; cases hO
      · intro k j₁ j₂ hk hj₁ hj₂ hkP hkq hj₁q hj₁p hj₁na hj₂q hj₂p hj₂na
        have hj₁_lt : j₁ < body.length := by
          by_contra hge
          have heq : j₁ = body.length := by simp at hj₁; omega
          subst heq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at hj₁p
          by_cases hkl : k < body.length
          · rw [List.getElem_append_left hkl] at hkP
            exact hs_not_child_P k hkl hkP hj₁p
          · have hkeq : k = body.length := by simp at hk; omega
            subst hkeq; exact hs_ptr_ne_len hj₁p
        have hj₂_lt : j₂ < body.length := by
          by_contra hge
          have heq : j₂ = body.length := by simp at hj₂; omega
          subst heq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at hj₂p
          by_cases hkl : k < body.length
          · rw [List.getElem_append_left hkl] at hkP
            exact hs_not_child_P k hkl hkP hj₂p
          · have hkeq : k = body.length := by simp at hk; omega
            subst hkeq; exact hs_ptr_ne_len hj₂p
        rw [List.getElem_append_left hj₁_lt] at hj₁q hj₁p
        rw [List.getElem_append_left hj₂_lt] at hj₂q hj₂p
        have hk_lt : k < body.length := lt_trans (hplay.ptr_lt j₁ hj₁_lt k hj₁p) hj₁_lt
        rw [List.getElem_append_left hk_lt] at hkP hkq
        exact inv.atMostOneUnansChild k j₁ j₂ hk_lt hj₁_lt hj₂_lt hkP hkq hj₁q hj₁p
          (not_isAnsweredAt_snoc_iff.mp hj₁na).1 hj₂q hj₂p
          (not_isAnsweredAt_snoc_iff.mp hj₂na).1
      · intro _
        refine ⟨body.length, by simp, by simp, by simp,
          not_isAnsweredAt_length hplay rfl, ?_⟩
        intro j hj _ hjp
        by_cases hlt : j < body.length
        · rw [List.getElem_append_left hlt] at hjp
          have := hplay.ptr_lt j hlt body.length hjp
          omega
        · have heq : j = body.length := by simp at hj; omega
          subst heq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at hjp
          exact absurd hjp hs_ptr_ne_len
      · rcases inv.unansO with hnr | ⟨m, hm, hmO, hmq, hmna, hmnd⟩
        · exact Or.inl hnr
        · refine Or.inr ⟨m, by simp; omega,
            by rw [List.getElem_append_left hm]; exact hmO,
            by rw [List.getElem_append_left hm]; exact hmq, ?_,
            by rw [List.getElem_append_left hm]; exact hmnd⟩
          rw [not_isAnsweredAt_snoc_iff]
          exact ⟨hmna, fun ⟨h, _⟩ ↦ by cases h⟩

private lemma CounterInv.step_odd {At : Type u} {A : AtomicArena At} {P : Finset At} {r : At}
    {init : List At} {body : List (Step At)} {Bcur : Base At}
    (hinit : ∀ a, a ∈ init ↔ a ∈ P) (hplay : IsPlay A r init body)
    (inv : CounterInv A P r body Bcur) (hodd : Odd body.length) :
    ∃ (s : Step At) (Bcur' : Base At),
      IsLegalStep A r init body s ∧ CounterInv A P r (body ++ [s]) Bcur' := by
  have hnotEven : ¬ Even body.length := Nat.not_even_iff_odd.mpr hodd
  have heven' : Even (body.length + 1) := Odd.add_one hodd
  rcases inv.oddReady hodd with ⟨k, hk, hkP, hkq, hkna, hwall⟩
  rcases isPlay_question_datum_node hplay k hk hkq with ⟨u, hku⟩
  have hρ : toBaseTree u.subtree ∈ Bcur :=
    inv.pQInBase (body[k]) (List.getElem_mem hk) hkP hkq u hku
  by_cases hder : BaseDerivable Bcur (↑P) u.label
  · let s : Step At := ⟨⟨.O, .answer, .node u⟩, some k⟩
    have hleg : IsLegalStep A r init body s :=
      isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEven, fun _ ↦ rfl⟩,
        ⟨hk, u, hkq, hku, hkna, rfl, by rw [hkP, Player.other_P], hwall, fun h ↦ by cases h⟩⟩
    refine ⟨s, Bcur, hleg, ⟨inv.baseSub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hasInitialAnswer_append_singleton]
      rintro (h | h)
      · exact inv.noInitAns h
      · cases (isInitialAnswerStep_iff.mp h).1
    · intro t ht hO ha
      rcases List.mem_append.mp ht with htb | hts
      · exact inv.oAnsDeriv t htb hO ha
      · cases List.mem_singleton.mp hts
        simpa [s, Move.label_node] using hder
    · intro t ht hP hq v hv
      rcases List.mem_append.mp ht with htb | hts
      · exact inv.pQInBase t htb hP hq v hv
      · cases List.mem_singleton.mp hts; cases hP
    · intro t ht hO hq w hw
      rcases List.mem_append.mp ht with htb | hts
      · exact inv.oQPremSub t htb hO hq w hw
      · cases List.mem_singleton.mp hts; cases hq
    · intro k' j₁ j₂ hk' hj₁ hj₂ hk'P hk'q hj₁q hj₁p hj₁na hj₂q hj₂p hj₂na
      have hk'_lt : k' < body.length := by
        by_contra hge
        have heq : k' = body.length := by simp at hk'; omega
        subst heq; simp [s] at hk'q
      have hj₁_lt : j₁ < body.length := by
        by_contra hge
        have heq : j₁ = body.length := by simp at hj₁; omega
        subst heq; simp [s] at hj₁q
      have hj₂_lt : j₂ < body.length := by
        by_contra hge
        have heq : j₂ = body.length := by simp at hj₂; omega
        subst heq; simp [s] at hj₂q
      rw [List.getElem_append_left hk'_lt] at hk'P hk'q
      rw [List.getElem_append_left hj₁_lt] at hj₁q hj₁p
      rw [List.getElem_append_left hj₂_lt] at hj₂q hj₂p
      exact inv.atMostOneUnansChild k' j₁ j₂ hk'_lt hj₁_lt hj₂_lt hk'P hk'q hj₁q hj₁p
        (not_isAnsweredAt_snoc_iff.mp hj₁na).1 hj₂q hj₂p
        (not_isAnsweredAt_snoc_iff.mp hj₂na).1
    · intro ho'
      simp only [List.length_append, List.length_singleton] at ho'
      exact absurd heven' (Nat.not_even_iff_odd.mpr ho')
    · rcases inv.unansO with hnr | ⟨m, hm, hmO, hmq, hmna, hmnd⟩
      · exact Or.inl hnr
      · have hmk : m ≠ k := by
          intro heq
          subst heq
          rw [hkP] at hmO
          cases hmO
        refine Or.inr ⟨m, by simp; omega,
          by rw [List.getElem_append_left hm]; exact hmO,
          by rw [List.getElem_append_left hm]; exact hmq, ?_,
          by rw [List.getElem_append_left hm]; exact hmnd⟩
        rw [not_isAnsweredAt_snoc_iff]
        exact ⟨hmna, fun ⟨_, hsp⟩ ↦ hmk (Option.some.inj hsp).symm⟩
  · have hprem_ex : ∃ π ∈ (toBaseTree u.subtree).premisses,
        ¬ BaseDerivable (Bcur ∪ (↑π.premisses : Base At)) (↑P) π.conclusion := by
      by_contra hall
      push Not at hall
      have hconc : (toBaseTree u.subtree).conclusion = u.label := by
        rw [conclusion_toBaseTree, ArenaNode.label_eq]
      exact hder (hconc ▸ BaseDerivable.app (toBaseTree u.subtree) hρ hall)
    rcases hprem_ex with ⟨π, hπ, hπnd⟩
    rcases mem_premisses_toBaseTree_iff.mp hπ with ⟨U, hU, hUeq⟩
    have hU' : U ∈ u.subtree.children := hU
    let w : ArenaNode At := u.mkChild U hU'
    have hw_ch : u.IsChild w := ArenaNode.isChild_mkChild u U hU'
    have huA : u.inArena A := hplay.node_inArena (body[k]) (List.getElem_mem hk) u hku
    have hwA : w.inArena A := hw_ch.inArena_iff.mpr huA
    have hw_sub : toBaseTree w.subtree = π := by
      simpa [w] using hUeq
    have hw_lab : w.label = π.conclusion := by
      rw [← hUeq, conclusion_toBaseTree]; simp [w]
    let Bcur' : Base At := Bcur ∪ (↑π.premisses : Base At)
    have hBsub : Bcur ⊆ Bcur' := Set.subset_union_left
    let s : Step At := ⟨⟨.O, .question, .node w⟩, some k⟩
    have hndup : ∀ t ∈ body,
        ¬ (t.move.kind = .question ∧ t.ptr = some k ∧ t.move.datum = .node w) := by
      rintro t ht ⟨htq, htp, htd⟩
      rcases List.mem_iff_getElem.mp ht with ⟨j, hj, rfl⟩
      rcases isPlay_ptr_question_spec hplay j hj k htp with ⟨_, _, hjp, _⟩
      have hjO : (body[j]).move.player = .O := by rw [hjp, hkP, Player.other_P]
      have hjans : IsAnsweredAt body j := hwall j hj htq htp
      have holab : HasOAnswerLabel init body w.label :=
        isPlay_pAnswer_hasOAnswerLabel hplay j hj w hjO htq htd hjans
      have hwder : BaseDerivable Bcur (↑P) w.label :=
        inv.baseDerivable_of_hasOAnswerLabel hinit holab
      exact hπnd (hw_lab ▸ hwder.mono hBsub Set.Subset.rfl)
    have hleg : IsLegalStep A r init body s :=
      isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEven, fun _ ↦ rfl⟩,
        ⟨hk, u, w, hkq, hku, hkna, rfl, hwA, hw_ch, by rw [hkP, Player.other_P],
          fun _ ↦ hndup⟩⟩
    refine ⟨s, Bcur', hleg, ⟨inv.baseSub.trans hBsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hasInitialAnswer_append_singleton]
      rintro (h | h)
      · exact inv.noInitAns h
      · cases (isInitialAnswerStep_iff.mp h).1
    · intro t ht hO ha
      rcases List.mem_append.mp ht with htb | hts
      · exact (inv.oAnsDeriv t htb hO ha).mono hBsub Set.Subset.rfl
      · cases List.mem_singleton.mp hts; cases ha
    · intro t ht hP hq v hv
      rcases List.mem_append.mp ht with htb | hts
      · exact hBsub (inv.pQInBase t htb hP hq v hv)
      · cases List.mem_singleton.mp hts; cases hP
    · intro t ht hO hq w' hw'
      rcases List.mem_append.mp ht with htb | hts
      · exact (inv.oQPremSub t htb hO hq w' hw').trans hBsub
      · cases List.mem_singleton.mp hts
        cases MoveDatum.node.inj hw'
        rw [hw_sub]
        exact Set.subset_union_right
    · intro k' j₁ j₂ hk' hj₁ hj₂ hk'P hk'q hj₁q hj₁p hj₁na hj₂q hj₂p hj₂na
      have hk'_lt : k' < body.length := by
        by_contra hge
        have heq : k' = body.length := by simp at hk'; omega
        subst heq; simp [s] at hk'P
      rw [List.getElem_append_left hk'_lt] at hk'P hk'q
      by_cases h1 : j₁ < body.length
      · rw [List.getElem_append_left h1] at hj₁q hj₁p
        by_cases h2 : j₂ < body.length
        · rw [List.getElem_append_left h2] at hj₂q hj₂p
          exact inv.atMostOneUnansChild k' j₁ j₂ hk'_lt h1 h2 hk'P hk'q hj₁q hj₁p
            (not_isAnsweredAt_snoc_iff.mp hj₁na).1 hj₂q hj₂p
            (not_isAnsweredAt_snoc_iff.mp hj₂na).1
        · have h2eq : j₂ = body.length := by simp at hj₂; omega
          subst h2eq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at hj₂p
          have hk'k : k = k' := Option.some.inj hj₂p
          subst hk'k
          exact absurd (hwall j₁ h1 hj₁q hj₁p).mono_append hj₁na
      · have h1eq : j₁ = body.length := by simp at hj₁; omega
        subst h1eq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at hj₁p
        have hk'k : k = k' := Option.some.inj hj₁p
        subst hk'k
        by_cases h2 : j₂ < body.length
        · rw [List.getElem_append_left h2] at hj₂q hj₂p
          exact absurd (hwall j₂ h2 hj₂q hj₂p).mono_append hj₂na
        · have h2eq : j₂ = body.length := by simp at hj₂; omega
          exact h2eq.symm
    · intro ho'
      simp only [List.length_append, List.length_singleton] at ho'
      exact absurd heven' (Nat.not_even_iff_odd.mpr ho')
    · refine Or.inr ⟨body.length, by simp, by simp [s], by simp [s],
        not_isAnsweredAt_length hplay rfl, ?_⟩
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
        s, Move.label_node, hw_lab]
      exact hπnd

/-- Completeness for the game interpretation (Theorem 15): if Proponent has a winning strategy for
atom `r` from assumptions `P` in arena `A`, then `r` is derivable from `P` in the translated base
`toBase A`. -/
theorem baseDerivable_toBase_of_hasWinningStrategy {At : Type u} {A : AtomicArena At}
    {P : Finset At} {r : At} (h : HasWinningStrategy A P r) :
    BaseDerivable (toBase A) (↑P) r := by
  by_contra hnd
  let init : List At := P.toList
  have hinit : ∀ a, a ∈ init ↔ a ∈ P := fun _ ↦ Finset.mem_toList
  rcases (hasWinningStrategy_iff_exists_for_list hinit).mp h with ⟨σ, hσ⟩
  have hfalse : ∀ body, Acc (fun b' b ↦ IsSigmaStep A r init σ b b') body →
      SigmaReachable A r init σ body → ∀ Bcur, CounterInv A P r body Bcur → False := by
    intro body hacc
    induction hacc with
    | intro body _ ih =>
        intro hreach Bcur inv
        rcases Nat.even_or_odd body.length with heven | hodd
        · cases hσb : σ body with
          | none =>
              have hmax : IsMaximalSigmaPlay A r init σ body := by
                rw [isMaximalSigmaPlay_iff]
                rintro ⟨_, hstep⟩
                rcases isSigmaStep_iff.mp hstep with ⟨s, _, _, hσs⟩
                have := hσs heven
                rw [hσb] at this
                cases this
              exact inv.noInitAns (hσ.maximalWins body hreach hmax)
          | some s =>
              have hleg : IsLegalStep A r init body s := hσ.coherence body hreach heven s hσb
              have hstep : IsSigmaStep A r init σ body (body ++ [s]) :=
                isSigmaStep_iff.mpr ⟨s, rfl, hleg, fun _ ↦ hσb⟩
              exact ih (body ++ [s]) hstep (hreach.step hstep) Bcur
                (inv.step_even hinit hreach.isPlay heven hleg)
        · rcases inv.step_odd hinit hreach.isPlay hodd with ⟨s, Bcur', hleg, inv'⟩
          have hstep : IsSigmaStep A r init σ body (body ++ [s]) :=
            isSigmaStep_iff.mpr ⟨s, rfl, hleg, fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hodd)⟩
          exact ih (body ++ [s]) hstep (hreach.step hstep) Bcur' inv'
  exact hfalse [] hσ.wellFounded (SigmaReachable.nil A r init σ) (toBase A) (CounterInv.nil hnd)

/-! ### Adequacy (Corollary 16) and Strengthened Counterexample -/

/-- Adequacy for bases (Corollary 16, first equivalence): atomic derivability `S ⊢_B p` in a base
`B` coincides with the existence of a winning strategy `S ▶_{toArena B} p` in the translated
arena `toArena B`. -/
theorem baseDerivable_iff_hasWinningStrategy_toArena {At : Type u} {B : Base At} {S : Finset At}
    {p : At} : BaseDerivable B (↑S) p ↔ HasWinningStrategy (toArena B) S p :=
  ⟨hasWinningStrategy_toArena_of_baseDerivable, fun h ↦ by
    simpa [toBase_toArena] using baseDerivable_toBase_of_hasWinningStrategy h⟩

/-- Adequacy for arenas (Corollary 16, second equivalence): the existence of a winning strategy
`S ▶_A p` in an arena `A` coincides with atomic derivability `S ⊢_{toBase A} p` in the translated
base `toBase A`. -/
theorem hasWinningStrategy_iff_baseDerivable_toBase {At : Type u} {A : AtomicArena At}
    {S : Finset At} {p : At} : HasWinningStrategy A S p ↔ BaseDerivable (toBase A) (↑S) p :=
  ⟨baseDerivable_toBase_of_hasWinningStrategy, fun h ↦ by
    simpa [toArena_toBase] using hasWinningStrategy_toArena_of_baseDerivable h⟩

/-- Strengthened stalling counterexample: on the single-rule arena `A = { false ⇒ true }`,
Proponent has a stalling strategy satisfying the literal finite-maximal-only winning condition of
Definitions 9–10 for `true` from `∅`, even though `true` is not derivable from `∅` in
`toBase A`. -/
theorem exists_literal_stalling_not_baseDerivable :
    ∃ (A : AtomicArena Bool),
      (∃ σ : Strategy Bool, σ.IsLiteralWinning A true []) ∧
      ¬ BaseDerivable (toBase A) ∅ true := by
  rcases exists_literal_stalling_counterexample with ⟨A, hlit, hnowin⟩
  refine ⟨A, hlit, fun hder ↦ hnowin ?_⟩
  exact hasWinningStrategy_iff_baseDerivable_toBase.mpr (by simpa using hder)

end Papers.arxiv_2607_13855

end
