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

public import Papers.arxiv_2607_13855.Translation

import Mathlib.Data.Finset.Card
import Papers.arxiv_2607_13855.GameSoundnessSim

/-!
# Soundness for the Game Interpretation

Formalization of soundness of the game interpretation with respect to atomic derivability in a
base (Theorem 14), following Section 5 of Waddington, Gheorghiu, and
Pym (*Inferentialist Game Semantics*, `arXiv:2607.13855v2`).

All results are proved under standard Lean axioms over an arbitrary universe-polymorphic atom
carrier `At : Type u`.

## Main declarations

- **Soundness for the game interpretation (Theorem 14)**:
  `hasWinningStrategy_toArena_of_baseDerivable`.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`):
  - Theorem 14 (`\label{thm:game-soundness}`, lines 765–892):
    `hasWinningStrategy_toArena_of_baseDerivable`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Proponent Step Preservation and Soundness (Theorem 14) -/

private lemma not_hasInitialAnswer_of_even {At : Type u} {A : AtomicArena At}
    {r : At} {init : List At} {body : List (Step At)}
    (hplay : IsPlay A r init body) (heven : Even body.length) :
    ¬ HasInitialAnswer body := by
  induction hplay with
  | nil => exact not_hasInitialAnswer_nil
  | @snoc b s hb hstep _ =>
      intro hi
      rcases hasInitialAnswer_append_singleton.mp hi with hib | hs
      · exact IsLegalStep.not_of_hasInitialAnswer hb hib s hstep
      · have hodd_b : Odd b.length := by
          simp only [List.length_append, List.length_singleton] at heven
          rcases heven with ⟨m, hm⟩
          exact ⟨m - 1, by omega⟩
        have hO : s.move.player = .O := hstep.player_of_odd hodd_b
        have hP : s.move.player = .P := (isInitialAnswerStep_iff.mp hs).1
        rw [hP] at hO
        cases hO

private lemma winning_some_of_even {At : Type u} {A₀ : AtomicArena At} {r₀ : At}
    {init : List At} {τ : Strategy At} (hτ : τ.IsWinningForInit A₀ r₀ init)
    {b : List (Step At)} (hreach : SigmaReachable A₀ r₀ init τ b)
    (heven : Even b.length) (hna : ¬ HasInitialAnswer b) :
    ∃ ss, τ b = some ss := by
  cases h : τ b with
  | some ss => exact ⟨ss, rfl⟩
  | none =>
      exfalso
      refine hna (hτ.maximalWins b hreach ?_)
      rw [isMaximalSigmaPlay_iff]
      rintro ⟨_, hsig⟩
      rcases isSigmaStep_iff.mp hsig with ⟨s, _, _, hσs⟩
      have hs := hσs heven
      rw [h] at hs
      cases hs

private lemma SimInv.not_isAnsweredAt_zero_of_no_concede {At : Type u} {A : AtomicArena At}
    {Ψ : AtomicTree At} {init : List At} {σU : AtomicTree At → Strategy At}
    {body : List (Step At)} (inv : SimInv A Ψ init σU body)
    (hnoConc : ∀ i, tagAt body i ≠ some .concede) :
    ¬ IsAnsweredAt body 0 := by
  intro hans
  rcases isAnsweredAt_iff.mp hans with ⟨s, hs, hkind, hptr⟩
  rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
  rcases SimInv.tagAt_some hi with ⟨ti, hti⟩
  have hinfo := inv.tags i hi ti hti
  cases ti with
  | rootQ =>
      have hi0 : i = 0 := hinfo
      have h0 := (inv.head (by omega)).1
      simp only [hi0] at hptr
      rw [h0] at hptr
      cases hptr
  | concede => exact hnoConc i hti
  | finalAns =>
      rw [hinfo.2] at hptr
      cases hptr
  | challenge V =>
      rcases hinfo with ⟨_, _, hb, _⟩
      rw [hb] at hkind
      cases hkind
  | sub V pos reloc ss =>
      rcases hinfo with ⟨_, c, _, hchal, _, _, _, hbr⟩
      have hcpos : 0 < c := (inv.tags c (tagAt_lt hchal) _ hchal).1
      rcases subMatch_iff.mp hbr with ⟨_, _, hb⟩ | ⟨hnot, _, hk', _, _, _, hsome⟩
      · rw [hb] at hptr
        have := Option.some.inj hptr
        omega
      · cases hsp : ss.ptr with
        | none => exact hnot ⟨hk'.symm.trans hkind, hsp⟩
        | some q =>
            rcases hsome q hsp with ⟨k, _, ssk, htk, hpk⟩
            have hkc : k = 0 := Option.some.inj (hpk.symm.trans hptr)
            rcases inv.tags k (tagAt_lt htk) _ htk with ⟨_, c', _, hchal', _⟩
            have := (inv.tags c' (tagAt_lt hchal') _ hchal').1
            omega

private lemma SimInv.isAnsweredAt_of_ptr_chal {At : Type u} {A : AtomicArena At}
    {Ψ : AtomicTree At} {init : List At} {σU : AtomicTree At → Strategy At}
    {body : List (Step At)} (inv : SimInv A Ψ init σU body) {U : AtomicTree At} {c j : ℕ}
    (hchal : tagAt body c = some (.challenge U)) (hj : j < body.length)
    (hjq : (body[j]).move.kind = .question) (hjp : (body[j]).ptr = some c)
    (hall_sub : ∀ (p : ℕ) (hp : p < (subProj U (tagList body)).length),
      ((subProj U (tagList body))[p]).move.kind = .question →
      IsAnsweredAt (subProj U (tagList body)) p) :
    IsAnsweredAt body j := by
  have hcpos : 0 < c := (inv.tags c (tagAt_lt hchal) _ hchal).1
  rcases SimInv.tagAt_some hj with ⟨tj, htj⟩
  have hinfo := inv.tags j hj tj htj
  cases tj with
  | rootQ =>
      have hj0 : j = 0 := hinfo
      have h0 := (inv.head (by omega)).1
      simp only [hj0] at hjp
      rw [h0] at hjp
      cases hjp
  | concede =>
      rw [hinfo.2] at hjq
      cases hjq
  | finalAns =>
      rw [hinfo.2] at hjq
      cases hjq
  | challenge V =>
      rcases hinfo with ⟨_, _, hbj, _⟩
      rw [hbj] at hjp
      have := Option.some.inj hjp
      omega
  | sub V pos reloc ssj =>
      rcases hinfo with ⟨_, c', _, hchal', hpos, hssj, _, hbr⟩
      rcases subMatch_iff.mp hbr with ⟨_, _, hbj⟩ | ⟨_, _, hkj, _, _, hnone, hsome⟩
      · rw [hbj] at hjq
        cases hjq
      · cases hsp : ssj.ptr with
        | none =>
            rcases hnone hsp with ⟨_, hpn⟩ | ⟨_, hpc⟩
            · rw [hpn] at hjp
              cases hjp
            · have hcc' : c' = c := Option.some.inj (hpc.symm.trans hjp)
              subst hcc'
              have hVU : V = U := SimTag.challenge.inj (Option.some.inj (hchal'.symm.trans hchal))
              subst hVU
              exact (inv.isAnsweredAt_sub_iff htj).mpr
                (hall_sub pos hpos (hssj.symm ▸ hkj.symm.trans hjq))
        | some q =>
            rcases hsome q hsp with ⟨k, _, _, htk, hpk⟩
            have hkc : k = c := Option.some.inj (hpk.symm.trans hjp)
            subst hkc
            rw [hchal] at htk
            cases htk

private lemma SimInv.sub_question_of_ptr {At : Type u} {A : AtomicArena At}
    {Ψ : AtomicTree At} {init : List At} {σU : AtomicTree At → Strategy At}
    {body : List (Step At)} (inv : SimInv A Ψ init σU body) {U : AtomicTree At}
    {k p j : ℕ} {reloc : Bool} {ssk : Step At}
    (htk : tagAt body k = some (.sub U p reloc ssk)) (hj : j < body.length)
    (hjq : (body[j]).move.kind = .question) (hjp : (body[j]).ptr = some k) :
    ∃ (pos' : ℕ) (_ : pos' < (subProj U (tagList body)).length) (ssj : Step At)
      (c' : ℕ) (hU' : U ∈ Ψ.children),
      tagAt body j = some (.sub U pos' reloc ssj) ∧
      (subProj U (tagList body))[pos'] = ssj ∧
      ssj.move.kind = .question ∧ ssj.ptr = some p ∧
      SubMatch A Ψ U hU' body c' j reloc body[j] ssj := by
  have hk := tagAt_lt htk
  have hkpos : 0 < k := by
    rcases inv.tags k hk _ htk with ⟨_, c, _, hchal, _⟩
    have := (inv.tags c (tagAt_lt hchal) _ hchal).1
    omega
  rcases SimInv.tagAt_some hj with ⟨tj, htj⟩
  have hinfo := inv.tags j hj tj htj
  cases tj with
  | rootQ =>
      have hj0 : j = 0 := hinfo
      have h0 := (inv.head (by omega)).1
      simp only [hj0] at hjp
      rw [h0] at hjp
      cases hjp
  | concede =>
      rw [hinfo.2] at hjq
      cases hjq
  | finalAns =>
      rw [hinfo.2] at hjq
      cases hjq
  | challenge V =>
      rcases hinfo with ⟨_, _, hbj, _⟩
      rw [hbj] at hjp
      have := Option.some.inj hjp
      omega
  | sub V pos' reloc' ssj =>
      rcases hinfo with ⟨hV', c', _, hchal', hpos', hssj, _, hbr⟩
      rcases subMatch_iff.mp hbr with ⟨_, _, hbj⟩ | ⟨_, _, hkj, _, _, hnone, hsome⟩
      · rw [hbj] at hjq
        cases hjq
      · cases hsp : ssj.ptr with
        | none =>
            rcases hnone hsp with ⟨_, hpn⟩ | ⟨_, hpc⟩
            · rw [hpn] at hjp
              cases hjp
            · have hkc' : c' = k := Option.some.inj (hpc.symm.trans hjp)
              subst hkc'
              rw [htk] at hchal'
              cases hchal'
        | some q =>
            rcases hsome q hsp with ⟨k', _, _, htk', hpk'⟩
            have hkk' : k' = k := Option.some.inj (hpk'.symm.trans hjp)
            subst hkk'
            rw [htk] at htk'
            cases htk'
            exact ⟨pos', hpos', ssj, c', hV', htj, hssj, hkj.symm.trans hjq, hsp, hbr⟩

private lemma SimInv.isAnsweredAt_of_ptr_sub {At : Type u} {A : AtomicArena At}
    {Ψ : AtomicTree At} {init : List At} {σU : AtomicTree At → Strategy At}
    {body : List (Step At)} (inv : SimInv A Ψ init σU body) {U : AtomicTree At}
    {k p j : ℕ} {reloc : Bool} {ssk : Step At}
    (htk : tagAt body k = some (.sub U p reloc ssk)) (hj : j < body.length)
    (hjq : (body[j]).move.kind = .question) (hjp : (body[j]).ptr = some k)
    (hwb_sub : ∀ (q : ℕ) (hq : q < (subProj U (tagList body)).length),
      ((subProj U (tagList body))[q]).move.kind = .question →
      ((subProj U (tagList body))[q]).ptr = some p →
      IsAnsweredAt (subProj U (tagList body)) q) :
    IsAnsweredAt body j := by
  rcases inv.sub_question_of_ptr htk hj hjq hjp with
    ⟨pos', hpos', ssj, _, _, htj, hssj, hssjq, hsp, _⟩
  exact (inv.isAnsweredAt_sub_iff htj).mpr
    (hwb_sub pos' hpos' (hssj.symm ▸ hssjq) (hssj.symm ▸ hsp))

private lemma SimInv.step_even {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    (hΨ : Ψ ∈ A) {init : List At} {σU : AtomicTree At → Strategy At}
    (hwin : ∀ U ∈ Ψ.children,
      (σU U).IsWinningForInit (A ∪ (↑U.children : AtomicArena At)) U.label init)
    {body : List (Step At)} (inv : SimInv A Ψ init σU body) (heven : Even body.length) :
    ∃ s : Step At,
      appStrategy Ψ σU body = some s ∧
      IsLegalStep A Ψ.label init body s ∧
      SimInv A Ψ init σU (body ++ [s]) ∧
      ((body = [] ∧ stepTag (tagList body) s = .rootQ) ∨
       (stepTag (tagList body) s = .finalAns ∧ HasInitialAnswer (body ++ [s])) ∨
       (∃ (U : AtomicTree At) (_ : U ∈ Ψ.children) (c : ℕ) (reloc : Bool) (ss : Step At),
         tagAt body c = some (.challenge U) ∧
         stepTag (tagList body) s = .sub U (subProj U (tagList body)).length reloc ss ∧
         IsSigmaStep (A ∪ (↑U.children : AtomicArena At)) U.label init (σU U)
           (subProj U (tagList body)) (subProj U (tagList body) ++ [ss]))) := by
  classical
  have hna : ¬ HasInitialAnswer body := not_hasInitialAnswer_of_even inv.play heven
  have hnotOdd : ¬ Odd body.length := Nat.not_odd_iff_even.mpr heven
  have hroot_inA : (ArenaNode.mkRoot Ψ).inArena A :=
    ArenaNode.inArena_iff.mpr (by rw [ArenaNode.root_mkRoot]; exact hΨ)
  by_cases hnil : body = []
  · subst hnil
    let s₀ : Step At := ⟨⟨.P, .question, .node (ArenaNode.mkRoot Ψ)⟩, none⟩
    have hleg₀ : IsLegalStep A Ψ.label init [] s₀ :=
      isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
        ⟨not_hasInitialAnswer_nil, rfl, ArenaNode.mkRoot Ψ, rfl,
          hroot_inA, ArenaNode.isRoot_mkRoot Ψ⟩⟩
    have hst₀ : stepTag (tagList ([] : List (Step At))) s₀ = .rootQ := by
      rw [tagList_nil, stepTag_nil]
    have hinv₀ : SimInv A Ψ init σU [s₀] := by
      refine inv.extend s₀ hleg₀ (fun _ ↦ ⟨rfl, hst₀⟩) (by rw [hst₀]; rfl)
        (fun _ h ↦ by rw [hst₀] at h; cases h) (fun _ _ ↦ ⟨?_, ?_⟩)
        (fun _ he _ ↦ by
          simp only [List.nil_append, List.length_singleton] at he
          exact absurd he (by decide))
      · intro i hi
        rcases tagAt_snoc_cases hi with ⟨hlt, _⟩ | ⟨_, hst⟩
        · exact absurd hlt (Nat.not_lt_zero _)
        · rw [hst₀] at hst
          cases hst
      · intro U c hchal
        rcases tagAt_snoc_cases hchal with ⟨hlt, _⟩ | ⟨_, hst⟩
        · exact absurd hlt (Nat.not_lt_zero _)
        · rw [hst₀] at hst
          cases hst
    exact ⟨s₀, appStrategy_nil Ψ σU, hleg₀, hinv₀, Or.inl ⟨rfl, hst₀⟩⟩
  · have hne : 0 < body.length := List.length_pos_of_ne_nil hnil
    have hnotnil := tagList_ne_nil_of_pos hne
    have hevenTag : Even (tagList body).length := by rwa [tagList_length]
    rcases inv.evenState hna heven hne with ⟨ht_conc, hall_ans⟩ |
      ⟨U, hlastU, hnoConc, hevenU, hnaU, hothOdd⟩
    · let s_fin : Step At := ⟨⟨.P, .answer, .atom Ψ.label⟩, none⟩
      have happ : appStrategy Ψ σU body = some s_fin :=
        appStrategy_concede Ψ σU hnil (getLast?_tagList_of_tagAt hne ht_conc)
      have hconc_idx : body.length - 1 < body.length := by omega
      have hconc_eq : body[body.length - 1] =
          ⟨⟨.O, .answer, .node (ArenaNode.mkRoot Ψ)⟩, some 0⟩ :=
        (inv.tags (body.length - 1) hconc_idx _ ht_conc).2
      have hans0 : IsAnsweredAt body 0 :=
        isAnsweredAt_iff.mpr ⟨body[body.length - 1], List.getElem_mem hconc_idx,
          by rw [hconc_eq], by rw [hconc_eq]⟩
      have hrootO : HasRootOAnswer body Ψ.label :=
        hasRootOAnswer_iff.mpr ⟨body[body.length - 1], List.getElem_mem hconc_idx,
          by rw [hconc_eq], by rw [hconc_eq], ArenaNode.mkRoot Ψ,
          by rw [hconc_eq], ArenaNode.isRoot_mkRoot Ψ, ArenaNode.label_mkRoot Ψ⟩
      have hallQ : ∀ (k : ℕ) (hk : k < body.length),
          (body[k]).move.kind = .question → IsAnsweredAt body k := by
        intro k hk hkq
        rcases SimInv.tagAt_some hk with ⟨tk, htk⟩
        have hinfo := inv.tags k hk tk htk
        cases tk with
        | rootQ =>
            have hk0 : k = 0 := hinfo
            subst hk0
            exact hans0
        | concede =>
            rw [hinfo.2] at hkq
            cases hkq
        | finalAns =>
            rw [hinfo.2] at hkq
            cases hkq
        | challenge V =>
            exact (inv.isAnsweredAt_chal_iff htk).mpr (hall_ans V k htk)
        | sub V pos reloc ssk =>
            rcases hinfo with ⟨_, c, _, hchal, hpos, hssk, _, hbr⟩
            rcases subMatch_iff.mp hbr with ⟨_, _, hbk⟩ | ⟨_, _, hkj, _⟩
            · rw [hbk] at hkq
              cases hkq
            · have hallV := all_questions_answered_of_hasInitialAnswer
                (inv.subReach V c hchal).isPlay (hall_ans V c hchal)
              exact (inv.isAnsweredAt_sub_iff htk).mpr
                (hallV pos hpos (hssk.symm ▸ hkj.symm.trans hkq))
      have hleg_fin : IsLegalStep A Ψ.label init body s_fin :=
        isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
          ⟨rfl, rfl, hna, hallQ, Or.inr hrootO⟩⟩
      have hst_fin : stepTag (tagList body) s_fin = .finalAns :=
        stepTag_even_finalAns hnotnil hevenTag .P (.atom Ψ.label)
      have hia_fin : HasInitialAnswer (body ++ [s_fin]) :=
        hasInitialAnswer_append_singleton.mpr
          (Or.inr (isInitialAnswerStep_iff.mpr ⟨rfl, rfl, rfl⟩))
      have hinv_fin : SimInv A Ψ init σU (body ++ [s_fin]) :=
        inv.extend s_fin hleg_fin (fun h ↦ by omega) (by rw [hst_fin]; exact ⟨hne, rfl⟩)
          (fun h ↦ absurd hia_fin h) (fun h _ ↦ absurd hia_fin h)
          (fun h _ _ ↦ absurd hia_fin h)
      exact ⟨s_fin, happ, hleg_fin, hinv_fin, Or.inr (Or.inl ⟨hst_fin, hia_fin⟩)⟩
    · have hchal_ex : ∃ (hU : U ∈ Ψ.children) (c : ℕ),
          c < body.length ∧ tagAt body c = some (.challenge U) ∧
          ∀ ss, σU U (subProj U (tagList body)) = some ss →
            appStrategy Ψ σU body = some (liftPStep Ψ U hU (tagList body) c ss) := by
        rcases hlastU with hlast_chal | ⟨pos0, reloc0, ss0, hlast_sub⟩
        · have hc_lt : body.length - 1 < body.length := by omega
          rcases inv.tags (body.length - 1) hc_lt _ hlast_chal with ⟨_, hU, _, _⟩
          refine ⟨hU, body.length - 1, hc_lt, hlast_chal, fun ss hss ↦ ?_⟩
          have h1 := appStrategy_challenge Ψ σU hnil hU
            (getLast?_tagList_of_tagAt hne hlast_chal) hss
          rwa [tagList_length] at h1
        · have hl_lt : body.length - 1 < body.length := by omega
          rcases inv.tags (body.length - 1) hl_lt _ hlast_sub with ⟨hU, c, hc, hchal, _⟩
          refine ⟨hU, c, by omega, hchal, fun ss hss ↦ ?_⟩
          exact appStrategy_sub Ψ σU hnil hU
            (getLast?_tagList_of_tagAt hne hlast_sub) (inv.chalIdx_eq hchal) hss
      rcases hchal_ex with ⟨hU, c, hc, hchal, happ_eq⟩
      have hreachU := inv.subReach U c hchal
      rcases winning_some_of_even (hwin U hU) hreachU hevenU hnaU with ⟨ss, hss⟩
      have hleg_ss : IsLegalStep (A ∪ (↑U.children : AtomicArena At)) U.label init
          (subProj U (tagList body)) ss :=
        (hwin U hU).coherence _ hreachU hevenU ss hss
      have hsig_ss : IsSigmaStep (A ∪ (↑U.children : AtomicArena At)) U.label init (σU U)
          (subProj U (tagList body)) (subProj U (tagList body) ++ [ss]) :=
        isSigmaStep_iff.mpr ⟨ss, rfl, hleg_ss, fun _ ↦ hss⟩
      have hssP : ss.move.player = .P := hleg_ss.player_of_even hevenU
      have hna_c : ¬ IsAnsweredAt body c :=
        fun h ↦ hnaU ((inv.isAnsweredAt_chal_iff hchal).mp h)
      have hbc_eq : body[c] = ⟨⟨.O, .question, .node (mkChalNode Ψ U hU)⟩, some 0⟩ :=
        (inv.tags c hc _ hchal).2.2.1
      have hget_c : (tagList body)[c]? = some (body[c], .challenge U) :=
        tagAt_eq_some_getElem hchal
      let s := liftPStep Ψ U hU (tagList body) c ss
      have hstep_detail :
          ∃ reloc : Bool,
            stepTag (tagList body) s = .sub U (subProj U (tagList body)).length reloc ss ∧
            IsLegalStep A Ψ.label init body s ∧
            SubMatch A Ψ U hU body c body.length reloc s ss ∧
            ¬ IsInitialAnswerStep s := by
        rcases isLegalStep_iff.mp hleg_ss with ⟨_, hss_body⟩
        rcases ss with ⟨⟨pl_s, mk_s, dat_s⟩, ptr_s⟩
        dsimp only at hssP
        subst hssP
        cases mk_s with
        | answer =>
            cases ptr_s with
            | none =>
                rcases hss_body with ⟨_, hdat, _, hall_sub, hroot_sub⟩
                dsimp only at hdat
                subst hdat
                have hs_def : s = ⟨⟨.P, .answer, .node (mkChalNode Ψ U hU)⟩, some c⟩ :=
                  liftPStep_ans_none Ψ U hU (tagList body) c .P (.atom U.label)
                have hst : stepTag (tagList body) s =
                    .sub U (subProj U (tagList body)).length false
                      ⟨⟨.P, .answer, .atom U.label⟩, none⟩ := by
                  rw [hs_def]
                  exact stepTag_even_ans_chal hnotnil hevenTag hget_c .P
                    (.node (mkChalNode Ψ U hU))
                have holab : HasOAnswerLabel init body (mkChalNode Ψ U hU).label := by
                  rw [mkChalNode_label]
                  rcases hroot_sub with hinitU | hrootO
                  · exact hasOAnswerLabel_iff.mpr (Or.inl hinitU)
                  · rcases hasRootOAnswer_iff.mp hrootO with ⟨t, ht, htO, hta, v, htv, _, hvl⟩
                    have htl : t.move.label = U.label := by
                      rcases t with ⟨⟨pl_t, ki_t, dt⟩, _⟩
                      dsimp only at htv
                      subst htv
                      exact (Move.label_node pl_t ki_t v).trans hvl
                    exact inv.hasOAnswerLabel_of_proj
                      (hasOAnswerLabel_iff.mpr (Or.inr ⟨t, ht, htO, hta, htl⟩))
                have hleg_s : IsLegalStep A Ψ.label init body s := by
                  rw [hs_def]
                  refine isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
                    ⟨hc, mkChalNode Ψ U hU, by rw [hbc_eq], by rw [hbc_eq], hna_c, rfl,
                      by rw [hbc_eq]; exact Player.other_O.symm,
                      fun j hj hjq hjp ↦ inv.isAnsweredAt_of_ptr_chal hchal hj hjq hjp hall_sub,
                      fun _ ↦ holab⟩⟩
                exact ⟨false, hst, hleg_s, subMatch_iff.mpr (Or.inl ⟨rfl, rfl, hs_def⟩),
                  fun h ↦ by rw [hs_def] at h; cases (isInitialAnswerStep_iff.mp h).2.2⟩
            | some p =>
                rcases hss_body with ⟨hp, u_sim, hsub_q, hsub_u, hna_p, hdat, hpl_p, hwb_sub,
                  hlab_sub⟩
                dsimp only at hdat
                subst hdat
                rcases inv.surj U p hp with ⟨k, reloc, ssk, htk⟩
                have hk := tagAt_lt htk
                have hamb := inv.ambIdx_eq htk
                have hget_k := tagAt_eq_some_getElem htk
                have hna_k : ¬ IsAnsweredAt body k :=
                  fun h ↦ hna_p ((inv.isAnsweredAt_sub_iff htk).mp h)
                rcases inv.tags k hk _ htk with ⟨_, _, _, _, _, hssk, _, hbr_k⟩
                rcases subMatch_iff.mp hbr_k with ⟨hbad, _, _⟩ | ⟨_, hkp, hkq, hnr_k, hr_k, _, _⟩
                · rw [hssk, hbad] at hsub_q
                  cases hsub_q
                · have hbkO : (body[k]).move.player = .O := by
                    cases hpl : (subProj U (tagList body))[p].move.player with
                    | O => exact hkp.trans (hssk ▸ hpl)
                    | P =>
                        rw [hpl, Player.other_P] at hpl_p
                        cases hpl_p
                  have hs_def : s = ⟨⟨.P, .answer, (body[k]).move.datum⟩, some k⟩ :=
                    liftPStep_ans_some Ψ U hU (tagList body) c p k _ _ hamb hget_k .P
                      (.node u_sim)
                  cases reloc with
                  | false =>
                      have hdu : (body[k]).move.datum = .node u_sim :=
                        (hnr_k rfl).1.trans (hssk ▸ hsub_u)
                      have hst : stepTag (tagList body) s =
                          .sub U (subProj U (tagList body)).length false
                            ⟨⟨.P, .answer, .node u_sim⟩, some p⟩ := by
                        rw [hs_def, hdu]
                        exact stepTag_even_ans_sub hnotnil hevenTag hget_k .P u_sim
                      have hleg_s : IsLegalStep A Ψ.label init body s := by
                        rw [hs_def, hdu]
                        refine isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
                          ⟨hk, u_sim, hkq.trans (hssk ▸ hsub_q), hdu, hna_k, rfl,
                            by rw [hbkO]; exact Player.other_O.symm,
                            fun j hj hjq hjp ↦
                              inv.isAnsweredAt_of_ptr_sub htk hj hjq hjp hwb_sub,
                            fun _ ↦ inv.hasOAnswerLabel_of_proj (hlab_sub rfl)⟩⟩
                      refine ⟨false, hst, hleg_s, subMatch_iff.mpr (Or.inr
                        ⟨(fun h ↦ by cases h.2),
                          by rw [hs_def], by rw [hs_def],
                          fun _ ↦ ⟨by rw [hs_def, hdu], fun v hv ↦ ?_⟩,
                          (fun h ↦ by cases h), (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, hs_def ▸ rfl⟩⟩),
                        fun h ↦ by rw [hs_def] at h; cases (isInitialAnswerStep_iff.mp h).2.2⟩
                      cases MoveDatum.node.inj hv
                      exact (hnr_k rfl).2 u_sim (hssk ▸ hsub_u)
                  | true =>
                      rcases hr_k rfl with ⟨u', hu', hdu', hdw'⟩
                      have hu_eq : u_sim = u' :=
                        MoveDatum.node.inj ((hssk ▸ hsub_u).symm.trans hdu')
                      subst hu_eq
                      have hst : stepTag (tagList body) s =
                          .sub U (subProj U (tagList body)).length true
                            ⟨⟨.P, .answer, .node u_sim⟩, some p⟩ := by
                        rw [hs_def, hdw']
                        simpa [unrelocNode_relocNode] using
                          stepTag_even_ans_sub hnotnil hevenTag hget_k .P
                            (relocNode Ψ U hU u_sim hu')
                      have hleg_s : IsLegalStep A Ψ.label init body s := by
                        rw [hs_def, hdw']
                        refine isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
                          ⟨hk, relocNode Ψ U hU u_sim hu', hkq.trans (hssk ▸ hsub_q), hdw',
                            hna_k, rfl, by rw [hbkO]; exact Player.other_O.symm,
                            fun j hj hjq hjp ↦
                              inv.isAnsweredAt_of_ptr_sub htk hj hjq hjp hwb_sub,
                            fun _ ↦ by
                              rw [relocNode_label]
                              exact inv.hasOAnswerLabel_of_proj (hlab_sub rfl)⟩⟩
                      exact ⟨true, hst, hleg_s, subMatch_iff.mpr (Or.inr
                        ⟨(fun h ↦ by cases h.2),
                          by rw [hs_def], by rw [hs_def], (fun h ↦ by cases h),
                          fun _ ↦ ⟨u_sim, hu', rfl, by rw [hs_def, hdw']⟩,
                          (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, hs_def ▸ rfl⟩⟩),
                        fun h ↦ by rw [hs_def] at h; cases (isInitialAnswerStep_iff.mp h).2.2⟩
        | question =>
            cases ptr_s with
            | none =>
                rcases hss_body with ⟨_, _, v, hdat, hv_in, hv_root⟩
                dsimp only at hdat
                subst hdat
                by_cases hv : v.root ∈ U.children
                · have hs_def :
                      s = ⟨⟨.P, .question, .node (relocNode Ψ U hU v hv)⟩, some c⟩ :=
                    liftPStep_q_none_reloc Ψ U hU (tagList body) c .P v hv
                  have hst : stepTag (tagList body) s =
                      .sub U (subProj U (tagList body)).length true
                        ⟨⟨.P, .question, .node v⟩, none⟩ := by
                    rw [hs_def]
                    simpa [unrelocNode_relocNode] using
                      stepTag_even_q_chal hnotnil hevenTag hget_c .P (relocNode Ψ U hU v hv)
                  have hrel_inA : (relocNode Ψ U hU v hv).inArena A :=
                    ArenaNode.inArena_iff.mpr (by rw [relocNode_root]; exact hΨ)
                  have hleg_s : IsLegalStep A Ψ.label init body s := by
                    rw [hs_def]
                    exact isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
                      ⟨hc, mkChalNode Ψ U hU, relocNode Ψ U hU v hv,
                        by rw [hbc_eq], by rw [hbc_eq], hna_c, rfl, hrel_inA,
                        isChild_relocNode_of_isRoot Ψ U hU hv hv_root,
                        by rw [hbc_eq]; exact Player.other_O.symm, fun h ↦ by cases h⟩⟩
                  exact ⟨true, hst, hleg_s, subMatch_iff.mpr (Or.inr
                    ⟨(fun h ↦ by cases h.1),
                      by rw [hs_def], by rw [hs_def], (fun h ↦ by cases h),
                      fun _ ↦ ⟨v, hv, rfl, by rw [hs_def]⟩,
                      fun _ ↦ Or.inr ⟨rfl, by rw [hs_def]⟩, (fun _ hq ↦ by cases hq)⟩),
                    fun h ↦ by rw [hs_def] at h; cases (isInitialAnswerStep_iff.mp h).2.1⟩
                · have hvA : v.inArena A := by
                    rcases ArenaNode.inArena_iff.mp hv_in with hA | hUc
                    · exact ArenaNode.inArena_iff.mpr hA
                    · exact absurd (Finset.mem_coe.mp hUc) hv
                  have hs_def : s = ⟨⟨.P, .question, .node v⟩, none⟩ :=
                    liftPStep_q_none_keep Ψ U hU (tagList body) c .P v hv
                  have hst : stepTag (tagList body) s =
                      .sub U (subProj U (tagList body)).length false
                        ⟨⟨.P, .question, .node v⟩, none⟩ := by
                    rw [hs_def]
                    rcases hlastU with hlast_chal | ⟨pos0, reloc0, ss0, hlast_sub⟩
                    · exact stepTag_even_q_none_chal hnotnil hevenTag
                        (getLast?_tagList_of_tagAt hne hlast_chal) .P (.node v)
                    · exact stepTag_even_q_none_sub hnotnil hevenTag
                        (getLast?_tagList_of_tagAt hne hlast_sub) .P (.node v)
                  have hleg_s : IsLegalStep A Ψ.label init body s := by
                    rw [hs_def]
                    exact isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
                      ⟨hna, rfl, v, rfl, hvA, hv_root⟩⟩
                  refine ⟨false, hst, hleg_s, subMatch_iff.mpr (Or.inr
                    ⟨(fun h ↦ by cases h.1),
                      by rw [hs_def], by rw [hs_def],
                      fun _ ↦ ⟨by rw [hs_def], fun w hw ↦ ?_⟩,
                      (fun h ↦ by cases h), fun _ ↦ Or.inl ⟨rfl, by rw [hs_def]⟩,
                      (fun _ hq ↦ by cases hq)⟩),
                    fun h ↦ by rw [hs_def] at h; cases (isInitialAnswerStep_iff.mp h).2.1⟩
                  cases MoveDatum.node.inj hw
                  exact hvA
            | some p =>
                rcases hss_body with ⟨hp, u_sim, v, hsub_q, hsub_u, hna_p, hdat, _, hch_uv, hpl_p,
                  _⟩
                dsimp only at hdat
                subst hdat
                rcases inv.surj U p hp with ⟨k, reloc, ssk, htk⟩
                have hk := tagAt_lt htk
                have hamb := inv.ambIdx_eq htk
                have hget_k := tagAt_eq_some_getElem htk
                have hna_k : ¬ IsAnsweredAt body k :=
                  fun h ↦ hna_p ((inv.isAnsweredAt_sub_iff htk).mp h)
                rcases inv.tags k hk _ htk with ⟨_, _, _, _, _, hssk, _, hbr_k⟩
                rcases subMatch_iff.mp hbr_k with ⟨hbad, _, _⟩ | ⟨_, hkp, hkq, hnr_k, hr_k, _, _⟩
                · rw [hssk, hbad] at hsub_q
                  cases hsub_q
                · have hbkO : (body[k]).move.player = .O := by
                    cases hpl : (subProj U (tagList body))[p].move.player with
                    | O => exact hkp.trans (hssk ▸ hpl)
                    | P =>
                        rw [hpl, Player.other_P] at hpl_p
                        cases hpl_p
                  cases reloc with
                  | false =>
                      have hdu : (body[k]).move.datum = .node u_sim :=
                        (hnr_k rfl).1.trans (hssk ▸ hsub_u)
                      have huA : u_sim.inArena A := (hnr_k rfl).2 u_sim (hssk ▸ hsub_u)
                      have hvA : v.inArena A := hch_uv.inArena_iff.mpr huA
                      have hs_def : s = ⟨⟨.P, .question, .node v⟩, some k⟩ :=
                        liftPStep_q_some_false Ψ U hU (tagList body) c p k _ _ hamb hget_k .P v
                      have hst : stepTag (tagList body) s =
                          .sub U (subProj U (tagList body)).length false
                            ⟨⟨.P, .question, .node v⟩, some p⟩ := by
                        rw [hs_def]
                        exact stepTag_even_q_sub hnotnil hevenTag hget_k .P v
                      have hleg_s : IsLegalStep A Ψ.label init body s := by
                        rw [hs_def]
                        exact isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
                          ⟨hk, u_sim, v, hkq.trans (hssk ▸ hsub_q), hdu, hna_k, rfl, hvA,
                            hch_uv, by rw [hbkO]; exact Player.other_O.symm,
                            fun h ↦ by cases h⟩⟩
                      refine ⟨false, hst, hleg_s, subMatch_iff.mpr (Or.inr
                        ⟨(fun h ↦ by cases h.1),
                          by rw [hs_def], by rw [hs_def],
                          fun _ ↦ ⟨by rw [hs_def], fun w hw ↦ ?_⟩,
                          (fun h ↦ by cases h), (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, hs_def ▸ rfl⟩⟩),
                        fun h ↦ by rw [hs_def] at h; cases (isInitialAnswerStep_iff.mp h).2.1⟩
                      cases MoveDatum.node.inj hw
                      exact hvA
                  | true =>
                      rcases hr_k rfl with ⟨u', hu', hdu', hdw'⟩
                      have hu_eq : u_sim = u' :=
                        MoveDatum.node.inj ((hssk ▸ hsub_u).symm.trans hdu')
                      subst hu_eq
                      have hv_uc : v.root ∈ U.children := by
                        rcases ArenaNode.isChild_iff.mp hch_uv with ⟨_, hr_eq, _⟩
                        exact hr_eq ▸ hu'
                      have hs_def :
                          s = ⟨⟨.P, .question, .node (relocNode Ψ U hU v hv_uc)⟩, some k⟩ :=
                        liftPStep_q_some_true Ψ U hU (tagList body) c p k _ _ hamb hget_k .P v
                          hv_uc
                      have hst : stepTag (tagList body) s =
                          .sub U (subProj U (tagList body)).length true
                            ⟨⟨.P, .question, .node v⟩, some p⟩ := by
                        rw [hs_def]
                        simpa [unrelocNode_relocNode] using
                          stepTag_even_q_sub hnotnil hevenTag hget_k .P (relocNode Ψ U hU v hv_uc)
                      have hrel_inA : (relocNode Ψ U hU v hv_uc).inArena A :=
                        ArenaNode.inArena_iff.mpr (by rw [relocNode_root]; exact hΨ)
                      have hleg_s : IsLegalStep A Ψ.label init body s := by
                        rw [hs_def]
                        exact isLegalStep_iff.mpr ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnotOdd⟩,
                          ⟨hk, relocNode Ψ U hU u_sim hu', relocNode Ψ U hU v hv_uc,
                            hkq.trans (hssk ▸ hsub_q), hdw', hna_k, rfl, hrel_inA,
                            isChild_relocNode_of_isChild Ψ U hU hu' hch_uv,
                            by rw [hbkO]; exact Player.other_O.symm, fun h ↦ by cases h⟩⟩
                      exact ⟨true, hst, hleg_s, subMatch_iff.mpr (Or.inr
                        ⟨(fun h ↦ by cases h.1),
                          by rw [hs_def], by rw [hs_def], (fun h ↦ by cases h),
                          fun _ ↦ ⟨v, hv_uc, rfl, by rw [hs_def]⟩, (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, hs_def ▸ rfl⟩⟩),
                        fun h ↦ by rw [hs_def] at h; cases (isInitialAnswerStep_iff.mp h).2.1⟩
      rcases hstep_detail with ⟨reloc, hst, hleg_s, hmatch, hnot_ia⟩
      have hodd' : Odd (body ++ [s]).length := by
        simp only [List.length_append, List.length_singleton]
        exact Even.add_one heven
      have hinv' : SimInv A Ψ init σU (body ++ [s]) := by
        refine inv.extend s hleg_s (fun h ↦ by omega)
          (by rw [hst]; exact ⟨rfl, hU, c, hc, hchal, hsig_ss, hmatch⟩)
          (fun _ h ↦ by rw [hst] at h; cases h)
          (fun _ _ ↦ ⟨?_, ?_⟩)
          (fun _ he' _ ↦ absurd he' (Nat.not_even_iff_odd.mpr hodd'))
        · intro i hi
          rcases tagAt_snoc_cases hi with ⟨_, hi_b⟩ | ⟨_, hst_eq⟩
          · exact hnoConc i hi_b
          · rw [hst] at hst_eq
            cases hst_eq
        · intro V c' hchal'
          rcases tagAt_snoc_cases hchal' with ⟨_, hchal_b⟩ | ⟨_, hst_eq⟩
          · rw [tagList_snoc, hst]
            by_cases hVU : U = V
            · subst hVU
              rw [subProj_snoc_sub_eq, List.length_append, List.length_singleton]
              exact Even.add_one hevenU
            · rw [subProj_snoc_sub_ne hVU]
              exact hothOdd V c' hchal_b (Ne.symm hVU)
          · rw [hst] at hst_eq
            cases hst_eq
      exact ⟨s, happ_eq ss hss, hleg_s, hinv',
        Or.inr (Or.inr ⟨U, hU, c, reloc, ss, hchal, hst, hsig_ss⟩)⟩

private lemma acc_of_reflTransGen {α : Type u} {step : α → α → Prop} {x₀ x : α}
    (hacc : Acc (fun b' b ↦ step b b') x₀) (hr : Relation.ReflTransGen step x₀ x) :
    Acc (fun b' b ↦ step b b') x := by
  induction hr with
  | refl => exact hacc
  | tail _ hxy ih => exact ih.inv hxy

private lemma SimInv.exists_oStep {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    (hΨ : Ψ ∈ A) {init : List At} {σU : AtomicTree At → Strategy At}
    (hwin : ∀ U ∈ Ψ.children,
      (σU U).IsWinningForInit (A ∪ (↑U.children : AtomicArena At)) U.label init)
    {body : List (Step At)} (inv : SimInv A Ψ init σU body)
    (hna : ¬ HasInitialAnswer body) (hodd : Odd body.length) :
    ∃ s : Step At, IsLegalStep A Ψ.label init body s := by
  classical
  have hnotEven : ¬ Even body.length := Nat.not_even_iff_odd.mpr hodd
  have hne : 0 < body.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  have h0 := (inv.head hne).1
  rcases inv.oddState hna hodd with ⟨hnoConc, hallOdd⟩
  by_cases hallAns : ∀ U c, tagAt body c = some (.challenge U) →
      HasInitialAnswer (subProj U (tagList body))
  · refine ⟨⟨⟨.O, .answer, .node (ArenaNode.mkRoot Ψ)⟩, some 0⟩,
      isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEven, fun _ ↦ rfl⟩,
        ⟨hne, ArenaNode.mkRoot Ψ, by rw [h0], by rw [h0],
          inv.not_isAnsweredAt_zero_of_no_concede hnoConc, rfl,
          by rw [h0]; exact Player.other_P.symm, ?_,
          fun h ↦ by cases h⟩⟩⟩
    intro j hj hjq hjp
    rcases SimInv.tagAt_some hj with ⟨tj, htj⟩
    have hinfo := inv.tags j hj tj htj
    cases tj with
    | rootQ =>
        have hj0 : j = 0 := hinfo
        simp only [hj0] at hjp
        rw [h0] at hjp
        cases hjp
    | concede => exact absurd htj (hnoConc j)
    | finalAns =>
        rw [hinfo.2] at hjq
        cases hjq
    | challenge V => exact (inv.isAnsweredAt_chal_iff htj).mpr (hallAns V j htj)
    | sub V pos reloc ss =>
        rcases hinfo with ⟨_, c, _, hchal, _, _, _, hbr⟩
        have hcpos : 0 < c := (inv.tags c (tagAt_lt hchal) _ hchal).1
        rcases subMatch_iff.mp hbr with ⟨_, _, hbj⟩ | ⟨_, _, _, _, _, hnone, hsome⟩
        · rw [hbj] at hjq
          cases hjq
        · cases hsp : ss.ptr with
          | none =>
              rcases hnone hsp with ⟨_, hpn⟩ | ⟨_, hpc⟩
              · rw [hpn] at hjp
                cases hjp
              · have := Option.some.inj (hpc.symm.trans hjp)
                omega
          | some q =>
              rcases hsome q hsp with ⟨k, _, _, htk, hpk⟩
              have hkc : k = 0 := Option.some.inj (hpk.symm.trans hjp)
              rcases inv.tags k (tagAt_lt htk) _ htk with ⟨_, c', _, hchal', _⟩
              have := (inv.tags c' (tagAt_lt hchal') _ hchal').1
              omega
  · push Not at hallAns
    rcases hallAns with ⟨U, c, hchal, hnaU⟩
    have hU : U ∈ Ψ.children := (inv.tags c (tagAt_lt hchal) _ hchal).2.1
    have hreachU := inv.subReach U c hchal
    have hoddU := hallOdd U c hchal
    have hnotMaxU : ¬ IsMaximalSigmaPlay (A ∪ (↑U.children : AtomicArena At)) U.label init
        (σU U) (subProj U (tagList body)) :=
      fun hmaxU ↦ hnaU ((hwin U hU).maximalWins _ hreachU hmaxU)
    rw [isMaximalSigmaPlay_iff] at hnotMaxU
    push Not at hnotMaxU
    rcases hnotMaxU with ⟨_, hsigU⟩
    rcases isSigmaStep_iff.mp hsigU with ⟨ss, _, hleg_ss, _⟩
    have hssO : ss.move.player = .O := hleg_ss.player_of_odd hoddU
    rcases isLegalStep_iff.mp hleg_ss with ⟨_, hss_body⟩
    rcases ss with ⟨⟨pl_s, mk_s, dat_s⟩, ptr_s⟩
    dsimp only at hssO
    subst hssO
    cases ptr_s with
    | none =>
        cases mk_s with
        | question => cases hss_body.2.1
        | answer => cases hss_body.1
    | some p =>
        have hp : p < (subProj U (tagList body)).length := by
          cases mk_s with
          | question => exact hss_body.1
          | answer => exact hss_body.1
        rcases inv.surj U p hp with ⟨k, reloc, ssk, htk⟩
        have hk := tagAt_lt htk
        rcases inv.tags k hk _ htk with ⟨_, _, _, _, _, hssk, _, hbr_k⟩
        cases mk_s with
        | answer =>
            rcases hss_body with ⟨_, u_sim, hsub_q, hsub_u, hna_p, _, hpl_p, hwb_sub, _⟩
            have hna_k : ¬ IsAnsweredAt body k :=
              fun h ↦ hna_p ((inv.isAnsweredAt_sub_iff htk).mp h)
            rcases subMatch_iff.mp hbr_k with ⟨hbad, _, _⟩ | ⟨_, hkp, hkq, hnr_k, hr_k, _, _⟩
            · rw [hssk, hbad] at hsub_q
              cases hsub_q
            · have hbkP : (body[k]).move.player = .P := by
                cases hpl : (subProj U (tagList body))[p].move.player with
                | P => exact hkp.trans (hssk ▸ hpl)
                | O =>
                    rw [hpl, Player.other_O] at hpl_p
                    cases hpl_p
              cases reloc with
              | false =>
                  have hdu : (body[k]).move.datum = .node u_sim :=
                    (hnr_k rfl).1.trans (hssk ▸ hsub_u)
                  exact ⟨⟨⟨.O, .answer, .node u_sim⟩, some k⟩,
                    isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEven, fun _ ↦ rfl⟩,
                      ⟨hk, u_sim, hkq.trans (hssk ▸ hsub_q), hdu, hna_k, rfl,
                        by rw [hbkP]; exact Player.other_P.symm,
                        fun j hj hjq hjp ↦ inv.isAnsweredAt_of_ptr_sub htk hj hjq hjp hwb_sub,
                        fun h ↦ by cases h⟩⟩⟩
              | true =>
                  rcases hr_k rfl with ⟨u', hu', hdu', hdw'⟩
                  have hu_eq : u_sim = u' :=
                    MoveDatum.node.inj ((hssk ▸ hsub_u).symm.trans hdu')
                  subst hu_eq
                  exact ⟨⟨⟨.O, .answer, .node (relocNode Ψ U hU u_sim hu')⟩, some k⟩,
                    isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEven, fun _ ↦ rfl⟩,
                      ⟨hk, relocNode Ψ U hU u_sim hu', hkq.trans (hssk ▸ hsub_q), hdw',
                        hna_k, rfl, by rw [hbkP]; exact Player.other_P.symm,
                        fun j hj hjq hjp ↦ inv.isAnsweredAt_of_ptr_sub htk hj hjq hjp hwb_sub,
                        fun h ↦ by cases h⟩⟩⟩
        | question =>
            rcases hss_body with ⟨_, u_sim, v_sim, hsub_q, hsub_u, hna_p, _, _, hch_uv,
              hpl_p, hnd_sub⟩
            have hna_k : ¬ IsAnsweredAt body k :=
              fun h ↦ hna_p ((inv.isAnsweredAt_sub_iff htk).mp h)
            rcases subMatch_iff.mp hbr_k with ⟨hbad, _, _⟩ | ⟨_, hkp, hkq, hnr_k, hr_k, _, _⟩
            · rw [hssk, hbad] at hsub_q
              cases hsub_q
            · have hbkP : (body[k]).move.player = .P := by
                cases hpl : (subProj U (tagList body))[p].move.player with
                | P => exact hkp.trans (hssk ▸ hpl)
                | O =>
                    rw [hpl, Player.other_O] at hpl_p
                    cases hpl_p
              cases reloc with
              | false =>
                  have hdu : (body[k]).move.datum = .node u_sim :=
                    (hnr_k rfl).1.trans (hssk ▸ hsub_u)
                  have hvA : v_sim.inArena A :=
                    hch_uv.inArena_iff.mpr ((hnr_k rfl).2 u_sim (hssk ▸ hsub_u))
                  refine ⟨⟨⟨.O, .question, .node v_sim⟩, some k⟩,
                    isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEven, fun _ ↦ rfl⟩,
                      ⟨hk, u_sim, v_sim, hkq.trans (hssk ▸ hsub_q), hdu, hna_k, rfl, hvA,
                        hch_uv, by rw [hbkP]; exact Player.other_P.symm,
                        fun _ t ht ⟨htq, htp, htd⟩ ↦ ?_⟩⟩⟩
                  rcases List.mem_iff_getElem.mp ht with ⟨m, hm, rfl⟩
                  rcases inv.sub_question_of_ptr htk hm htq htp with
                    ⟨pos', hpos', ssm, _, _, _, hssm, hssmq, hsp, hbm⟩
                  rcases subMatch_iff.mp hbm with ⟨_, _, hbad⟩ | ⟨_, _, _, hnm, _, _, _⟩
                  · rw [hbad] at htq
                    cases htq
                  · exact hnd_sub rfl _ (List.getElem_mem hpos')
                      ⟨hssm ▸ hssmq, hssm ▸ hsp, hssm ▸ (hnm rfl).1.symm.trans htd⟩
              | true =>
                  rcases hr_k rfl with ⟨u', hu', hdu', hdw'⟩
                  have hu_eq : u_sim = u' :=
                    MoveDatum.node.inj ((hssk ▸ hsub_u).symm.trans hdu')
                  subst hu_eq
                  have hv_uc : v_sim.root ∈ U.children := by
                    rcases ArenaNode.isChild_iff.mp hch_uv with ⟨_, hr_eq, _⟩
                    exact hr_eq ▸ hu'
                  have hrel_inA : (relocNode Ψ U hU v_sim hv_uc).inArena A :=
                    ArenaNode.inArena_iff.mpr (by rw [relocNode_root]; exact hΨ)
                  refine ⟨⟨⟨.O, .question, .node (relocNode Ψ U hU v_sim hv_uc)⟩, some k⟩,
                    isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEven, fun _ ↦ rfl⟩,
                      ⟨hk, relocNode Ψ U hU u_sim hu', relocNode Ψ U hU v_sim hv_uc,
                        hkq.trans (hssk ▸ hsub_q), hdw', hna_k, rfl, hrel_inA,
                        isChild_relocNode_of_isChild Ψ U hU hu' hch_uv,
                        by rw [hbkP]; exact Player.other_P.symm,
                        fun _ t ht ⟨htq, htp, htd⟩ ↦ ?_⟩⟩⟩
                  rcases List.mem_iff_getElem.mp ht with ⟨m, hm, rfl⟩
                  rcases inv.sub_question_of_ptr htk hm htq htp with
                    ⟨pos', hpos', ssm, _, _, _, hssm, hssmq, hsp, hbm⟩
                  rcases subMatch_iff.mp hbm with ⟨_, _, hbad⟩ | ⟨_, _, _, _, hrm, _, _⟩
                  · rw [hbad] at htq
                    cases htq
                  · rcases hrm rfl with ⟨v', hv', hdv', hdw_m⟩
                    have hv_eq : v' = v_sim :=
                      relocNode_injective Ψ U hU hv' hv_uc
                        (MoveDatum.node.inj (hdw_m.symm.trans htd))
                    subst hv_eq
                    exact hnd_sub rfl _ (List.getElem_mem hpos')
                      ⟨hssm ▸ hssmq, hssm ▸ hsp, hssm ▸ hdv'⟩

private lemma SimInv.step_odd {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) (hna : ¬ HasInitialAnswer body) (hodd : Odd body.length)
    {s : Step At} (hleg : IsLegalStep A Ψ.label init body s) :
    SimInv A Ψ init σU (body ++ [s]) ∧
      ((stepTag (tagList body) s = .concede) ∨
       (∃ U ∈ Ψ.children, stepTag (tagList body) s = .challenge U ∧
         ∀ j, tagAt body j ≠ some (.challenge U)) ∨
       (∃ (U : AtomicTree At) (_ : U ∈ Ψ.children) (c : ℕ) (reloc : Bool) (ss : Step At),
         tagAt body c = some (.challenge U) ∧
         stepTag (tagList body) s = .sub U (subProj U (tagList body)).length reloc ss ∧
         IsSigmaStep (A ∪ (↑U.children : AtomicArena At)) U.label init (σU U)
           (subProj U (tagList body)) (subProj U (tagList body) ++ [ss]))) := by
  classical
  have hO : s.move.player = .O := hleg.player_of_odd hodd
  have hne : 0 < body.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  have heven' : Even (body ++ [s]).length := by
    simp only [List.length_append, List.length_singleton]
    exact Odd.add_one hodd
  rcases inv.oddState hna hodd with ⟨hnoConc, hallOdd⟩
  rcases isLegalStep_iff.mp hleg with ⟨_, hbody⟩
  rcases s with ⟨⟨pl, mk, dat⟩, ptr⟩
  dsimp only at hO
  subst hO
  cases ptr with
  | none =>
      cases mk with
      | question =>
          rcases hbody with ⟨_, h1, _⟩
          cases h1
      | answer =>
          rcases hbody with ⟨h1, _⟩
          cases h1
  | some k =>
      have hk : k < body.length := by
        cases mk with
        | question => exact hbody.1
        | answer => exact hbody.1
      have hqP : (body[k]).move.kind = .question ∧ (body[k]).move.player = .P := by
        cases mk with
        | question =>
            rcases hbody with ⟨_, _, _, hq, _, _, _, _, _, hp, _⟩
            refine ⟨hq, ?_⟩
            cases hp' : (body[k]).move.player with
            | P => rfl
            | O => rw [hp', Player.other_O] at hp; cases hp
        | answer =>
            rcases hbody with ⟨_, _, hq, _, _, _, hp, _⟩
            refine ⟨hq, ?_⟩
            cases hp' : (body[k]).move.player with
            | P => rfl
            | O => rw [hp', Player.other_O] at hp; cases hp
      rcases SimInv.tagAt_some hk with ⟨tk, htk⟩
      have htk_info := inv.tags k hk tk htk
      cases tk with
      | concede => rw [htk_info.2] at hqP; cases hqP.1
      | finalAns => rw [htk_info.2] at hqP; cases hqP.1
      | challenge V =>
          rcases htk_info with ⟨_, _, hbk, _⟩
          rw [hbk] at hqP
          cases hqP.2
      | rootQ =>
          have hk0 : k = 0 := htk_info
          subst hk0
          have h0 := (inv.head hne).1
          cases mk with
          | answer =>
              rcases hbody with ⟨_, u, _, hu, _, hd, _, hwb, _⟩
              rw [h0] at hu
              have hu_eq := MoveDatum.node.inj hu.symm
              subst hu_eq
              subst hd
              have hst : stepTag (tagList body) ⟨⟨.O, .answer, .node (ArenaNode.mkRoot Ψ)⟩,
                  some 0⟩ = .concede := stepTag_odd_concede hodd (.node (ArenaNode.mkRoot Ψ))
              refine ⟨inv.extend _ hleg (fun h ↦ by omega) (by rw [hst]; exact ⟨hne, rfl⟩)
                (fun _ h ↦ by rw [hst] at h; cases h)
                (fun _ ho ↦ absurd heven' (Nat.not_even_iff_odd.mpr ho))
                (fun _ _ _ ↦ Or.inl ⟨?_, ?_⟩), Or.inl hst⟩
              · simp [tagAt_snoc_self, hst]
              · intro U c hchal
                have hc := tagAt_lt hchal
                have hclt : c < body.length := by
                  by_contra hge
                  have hceq : c = body.length := by simp at hc; omega
                  subst hceq
                  rw [tagAt_snoc_self, hst] at hchal
                  cases hchal
                rw [tagAt_snoc_of_lt body _ hclt] at hchal
                rw [tagList_snoc, hst, subProj_snoc_concede]
                rcases inv.tags c hclt _ hchal with ⟨_, _, hbc, _⟩
                exact (inv.isAnsweredAt_chal_iff hchal).mp
                  (hwb c hclt (by rw [hbc]) (by rw [hbc]))
          | question =>
              rcases hbody with ⟨_, u, v, _, hu, _, hd, _, hch, _, hnd⟩
              rw [h0] at hu
              have hu_eq := MoveDatum.node.inj hu.symm
              subst hu_eq
              subst hd
              rcases ArenaNode.isChild_iff_exists_mkChild.mp hch with ⟨U, hU', rfl⟩
              have hU : U ∈ Ψ.children := by simpa using hU'
              have hv_eq : (ArenaNode.mkRoot Ψ).mkChild U hU' = mkChalNode Ψ U hU :=
                mkChild_mkRoot_eq_mkChalNode Ψ U hU hU'
              rw [hv_eq] at hnd hleg heven' ⊢
              have hst : stepTag (tagList body) ⟨⟨.O, .question, .node (mkChalNode Ψ U hU)⟩,
                  some 0⟩ = .challenge U := by
                simpa [mkChalNode_subtree] using stepTag_odd_challenge hodd (mkChalNode Ψ U hU)
              have hno : ∀ j, tagAt body j ≠ some (.challenge U) := fun j htj ↦ by
                have hj := tagAt_lt htj
                rcases inv.tags j hj _ htj with ⟨_, _, hbj, _⟩
                exact hnd rfl (body[j]) (List.getElem_mem hj)
                  ⟨by rw [hbj], by rw [hbj], by rw [hbj]⟩
              have hnilU := inv.proj_eq_nil_of_no_chal hno
              refine ⟨inv.extend _ hleg (fun h ↦ by omega) (by rw [hst]; exact ⟨hne, hU, rfl, hno⟩)
                (fun _ h ↦ by rw [hst] at h; cases h)
                (fun _ ho ↦ absurd heven' (Nat.not_even_iff_odd.mpr ho))
                (fun _ _ _ ↦ Or.inr ⟨U, Or.inl (by simp [tagAt_snoc_self, hst]), ?_, ?_, ?_, ?_⟩),
                Or.inr (Or.inl ⟨U, hU, hst, hno⟩)⟩
              · intro i hi
                have hilt := tagAt_lt hi
                by_cases h : i < body.length
                · rw [tagAt_snoc_of_lt body _ h] at hi
                  exact hnoConc i hi
                · have hieq : i = body.length := by simp at hilt; omega
                  subst hieq
                  rw [tagAt_snoc_self, hst] at hi
                  cases hi
              · rw [tagList_snoc, hst, subProj_snoc_challenge, hnilU]
                exact ⟨0, rfl⟩
              · rw [tagList_snoc, hst, subProj_snoc_challenge, hnilU]
                exact not_hasInitialAnswer_nil
              · intro V c hchal hVU
                rw [tagList_snoc, hst, subProj_snoc_challenge]
                have hc := tagAt_lt hchal
                by_cases hclt : c < body.length
                · rw [tagAt_snoc_of_lt body _ hclt] at hchal
                  exact hallOdd V c hchal
                · have hceq : c = body.length := by simp at hc; omega
                  subst hceq
                  rw [tagAt_snoc_self, hst] at hchal
                  exact absurd (SimTag.challenge.inj (Option.some.inj hchal)).symm hVU
      | sub U pos reloc ssk =>
          rcases htk_info with ⟨hU, c, hc, hchal, hpos, hssk, hu_k, hbr⟩
          have hkpos : 0 < k := by omega
          rcases subMatch_iff.mp hbr with ⟨_, _, hbk⟩ | ⟨_, hkp, hkq, hnr, hr, _, _⟩
          · rw [hbk] at hqP
            cases hqP.1
          · have hoddU : Odd (subProj U (tagList body)).length := hallOdd U c hchal
            have hnotEvenU : ¬ Even (subProj U (tagList body)).length :=
              Nat.not_even_iff_odd.mpr hoddU
            have hna_pos : ¬ IsAnsweredAt (subProj U (tagList body)) pos := by
              rw [← inv.isAnsweredAt_sub_iff htk]
              cases mk with
              | question => rcases hbody with ⟨_, _, _, _, _, h, _⟩; exact h
              | answer => rcases hbody with ⟨_, _, _, _, h, _⟩; exact h
            have hsim : ∃ ss : Step At,
                stepTag (tagList body) ⟨⟨.O, mk, dat⟩, some k⟩ =
                  .sub U (subProj U (tagList body)).length reloc ss ∧
                IsLegalStep (A ∪ (↑U.children : AtomicArena At)) U.label init
                  (subProj U (tagList body)) ss ∧
                SubMatch A Ψ U hU body c body.length reloc ⟨⟨.O, mk, dat⟩, some k⟩ ss ∧
                ss.move.player = .O := by
              cases mk with
              | answer =>
                  rcases hbody with ⟨_, u_amb, hbkq, hbku, _, hdat, _, hwb, _⟩
                  subst hdat
                  have hwb_sim : ∀ (j : ℕ) (hj : j < (subProj U (tagList body)).length),
                      ((subProj U (tagList body))[j]).move.kind = .question →
                      ((subProj U (tagList body))[j]).ptr = some pos →
                      IsAnsweredAt (subProj U (tagList body)) j := by
                    intro j hj hjq hjp
                    rcases inv.surj U j hj with ⟨m, rm, ssm, htm⟩
                    have hm := tagAt_lt htm
                    rcases inv.tags m hm _ htm with ⟨_, _, _, _, _, hssm, _, hbm⟩
                    rcases subMatch_iff.mp hbm with ⟨hss_eq, _, _⟩ |
                      ⟨_, _, hkm, _, _, _, hptrs_m⟩
                    · rw [hssm, hss_eq] at hjq
                      cases hjq
                    · rcases hptrs_m pos (hssm ▸ hjp) with ⟨k', _, ssk', htk', hpk'⟩
                      have hkk' : k' = k := hu_k k' rm ssk' htk'
                      subst hkk'
                      exact (inv.isAnsweredAt_sub_iff htm).mp
                        (hwb m hm (hkm.trans (hssm ▸ hjq)) hpk')
                  cases reloc with
                  | false =>
                      have hdu : ssk.move.datum = .node u_amb := (hnr rfl).1.symm.trans hbku
                      refine ⟨⟨⟨.O, .answer, .node u_amb⟩, some pos⟩,
                        stepTag_odd_sub hodd hkpos htk .answer u_amb,
                        isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEvenU, fun _ ↦ rfl⟩,
                          ⟨hpos, u_amb, by rw [hssk, ← hkq, hbkq], by rw [hssk, hdu], hna_pos,
                            rfl, by rw [hssk, ← hkp, hqP.2, Player.other_P], hwb_sim,
                            (fun h ↦ by cases h)⟩⟩,
                        subMatch_iff.mpr (Or.inr ⟨(fun h ↦ by cases h.2), rfl, rfl,
                          fun _ ↦ ⟨rfl, fun v hv ↦ by
                            cases MoveDatum.node.inj hv
                            exact (hnr rfl).2 u_amb hdu⟩,
                          (fun h ↦ by cases h), (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, rfl⟩⟩), rfl⟩
                  | true =>
                      rcases hr rfl with ⟨u_sim, hu_sim, hdu_sim, hdw_sim⟩
                      have hu_eq := MoveDatum.node.inj (hbku.symm.trans hdw_sim)
                      subst hu_eq
                      refine ⟨⟨⟨.O, .answer, .node u_sim⟩, some pos⟩, by
                          simpa [unrelocNode_relocNode] using
                            stepTag_odd_sub hodd hkpos htk .answer (relocNode Ψ U hU u_sim hu_sim),
                        isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEvenU, fun _ ↦ rfl⟩,
                          ⟨hpos, u_sim, by rw [hssk, ← hkq, hbkq], by rw [hssk, hdu_sim], hna_pos,
                            rfl, by rw [hssk, ← hkp, hqP.2, Player.other_P], hwb_sim,
                            (fun h ↦ by cases h)⟩⟩,
                        subMatch_iff.mpr (Or.inr ⟨(fun h ↦ by cases h.2), rfl, rfl,
                          (fun h ↦ by cases h),
                          fun _ ↦ ⟨u_sim, hu_sim, rfl, rfl⟩, (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, rfl⟩⟩), rfl⟩
              | question =>
                  rcases hbody with ⟨_, u_amb, v_amb, hbkq, hbku, _, hdat, hvA, hch, _, hnd⟩
                  subst hdat
                  cases reloc with
                  | false =>
                      have hdu : ssk.move.datum = .node u_amb := (hnr rfl).1.symm.trans hbku
                      have hnd_sim : ∀ t ∈ subProj U (tagList body),
                          ¬ (t.move.kind = .question ∧ t.ptr = some pos ∧
                            t.move.datum = .node v_amb) := by
                        rintro t ht_mem ⟨htq, htp, htd⟩
                        rcases List.mem_iff_getElem.mp ht_mem with ⟨j, hj, rfl⟩
                        rcases inv.surj U j hj with ⟨m, rm, ssm, htm⟩
                        have hm := tagAt_lt htm
                        rcases inv.tags m hm _ htm with ⟨_, _, _, _, _, hssm, _, hbm⟩
                        rcases subMatch_iff.mp hbm with ⟨hss_eq, _, _⟩ |
                          ⟨_, _, hkm, hnm, _, _, hptrs_m⟩
                        · rw [hssm, hss_eq] at htq
                          cases htq
                        · rcases hptrs_m pos (hssm ▸ htp) with ⟨k', _, ssk', htk', hpk'⟩
                          have hkk' := hu_k k' rm ssk' htk'
                          subst hkk'
                          rw [htk] at htk'
                          have hrm : rm = false := by
                            cases htk'
                            rfl
                          exact hnd rfl (body[m]) (List.getElem_mem hm)
                            ⟨hkm.trans (hssm ▸ htq), hpk', (hnm hrm).1.trans (hssm ▸ htd)⟩
                      refine ⟨⟨⟨.O, .question, .node v_amb⟩, some pos⟩,
                        stepTag_odd_sub hodd hkpos htk .question v_amb,
                        isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEvenU, fun _ ↦ rfl⟩,
                          ⟨hpos, u_amb, v_amb, by rw [hssk, ← hkq, hbkq], by rw [hssk, hdu],
                            hna_pos, rfl,
                            ArenaNode.inArena_iff.mpr (Or.inl (ArenaNode.inArena_iff.mp hvA)),
                            hch, by rw [hssk, ← hkp, hqP.2, Player.other_P], fun _ ↦ hnd_sim⟩⟩,
                        subMatch_iff.mpr (Or.inr ⟨(fun h ↦ by cases h.2), rfl, rfl,
                          fun _ ↦ ⟨rfl, fun v hv ↦ by
                            cases MoveDatum.node.inj hv
                            exact hvA⟩,
                          (fun h ↦ by cases h), (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, rfl⟩⟩), rfl⟩
                  | true =>
                      rcases hr rfl with ⟨u_sim, hu_sim, hdu_sim, hdw_sim⟩
                      have hu_eq := MoveDatum.node.inj (hbku.symm.trans hdw_sim)
                      subst hu_eq
                      rcases unrelocNode_isChild_of_relocNode_isChild Ψ U hU hu_sim hch with
                        ⟨hch_sim, hv_sim, hv_reloc⟩
                      have hnd_sim : ∀ t ∈ subProj U (tagList body),
                          ¬ (t.move.kind = .question ∧ t.ptr = some pos ∧
                            t.move.datum = .node (unrelocNode v_amb)) := by
                        rintro t ht_mem ⟨htq, htp, htd⟩
                        rcases List.mem_iff_getElem.mp ht_mem with ⟨j, hj, rfl⟩
                        rcases inv.surj U j hj with ⟨m, rm, ssm, htm⟩
                        have hm := tagAt_lt htm
                        rcases inv.tags m hm _ htm with ⟨_, _, _, _, _, hssm, _, hbm⟩
                        rcases subMatch_iff.mp hbm with ⟨hss_eq, _, _⟩ |
                          ⟨_, _, hkm, _, hrm', _, hptrs_m⟩
                        · rw [hssm, hss_eq] at htq
                          cases htq
                        · rcases hptrs_m pos (hssm ▸ htp) with ⟨k', _, ssk', htk', hpk'⟩
                          have hkk' := hu_k k' rm ssk' htk'
                          subst hkk'
                          rw [htk] at htk'
                          have hrm : rm = true := by
                            cases htk'
                            rfl
                          rcases hrm' hrm with ⟨v', hv', hdv', hdw'⟩
                          have hv_eq' := MoveDatum.node.inj (hdv'.symm.trans (hssm ▸ htd))
                          subst hv_eq'
                          exact hnd rfl (body[m]) (List.getElem_mem hm)
                            ⟨hkm.trans (hssm ▸ htq), hpk', by rw [hdw', hv_reloc]⟩
                      refine ⟨⟨⟨.O, .question, .node (unrelocNode v_amb)⟩, some pos⟩,
                        stepTag_odd_sub hodd hkpos htk .question v_amb,
                        isLegalStep_iff.mpr ⟨⟨fun he ↦ absurd he hnotEvenU, fun _ ↦ rfl⟩,
                          ⟨hpos, u_sim, unrelocNode v_amb, by rw [hssk, ← hkq, hbkq],
                            by rw [hssk, hdu_sim], hna_pos, rfl,
                            ArenaNode.inArena_iff.mpr (Or.inr (Finset.mem_coe.mpr hv_sim)),
                            hch_sim, by rw [hssk, ← hkp, hqP.2, Player.other_P],
                            fun _ ↦ hnd_sim⟩⟩,
                        subMatch_iff.mpr (Or.inr ⟨(fun h ↦ by cases h.2), rfl, rfl,
                          (fun h ↦ by cases h),
                          fun _ ↦ ⟨unrelocNode v_amb, hv_sim, rfl, by rw [hv_reloc]⟩,
                          (fun h ↦ by cases h),
                          fun q hq ↦ ⟨k, hk, ssk, Option.some.inj hq ▸ htk, rfl⟩⟩), rfl⟩
            rcases hsim with ⟨ss, hst, hleg_sim, hmatch, hsp⟩
            have hsig : IsSigmaStep (A ∪ (↑U.children : AtomicArena At)) U.label init (σU U)
                (subProj U (tagList body)) (subProj U (tagList body) ++ [ss]) :=
              isSigmaStep_iff.mpr ⟨ss, rfl, hleg_sim, fun he ↦ absurd he hnotEvenU⟩
            have hnaU' : ¬ HasInitialAnswer (subProj U (tagList body) ++ [ss]) := by
              rw [hasInitialAnswer_append_singleton]
              rintro (h | h)
              · exact IsLegalStep.not_of_hasInitialAnswer (inv.subReach U c hchal).isPlay
                  h ss hleg_sim
              · have hbad := (isInitialAnswerStep_iff.mp h).1
                rw [hsp] at hbad
                cases hbad
            refine ⟨inv.extend _ hleg (fun h ↦ by omega)
              (by rw [hst]; exact ⟨rfl, hU, c, hc.trans hk, hchal, hsig, hmatch⟩)
              (fun _ h ↦ by rw [hst] at h; cases h)
              (fun _ ho ↦ absurd heven' (Nat.not_even_iff_odd.mpr ho))
              (fun _ _ _ ↦ Or.inr ⟨U, Or.inr ⟨(subProj U (tagList body)).length, reloc, ss,
                by simp [tagAt_snoc_self, hst]⟩, ?_, ?_, ?_, ?_⟩),
              Or.inr (Or.inr ⟨U, hU, c, reloc, ss, hchal, hst, hsig⟩)⟩
            · intro i hi
              have hilt := tagAt_lt hi
              by_cases h : i < body.length
              · rw [tagAt_snoc_of_lt body _ h] at hi
                exact hnoConc i hi
              · have hieq : i = body.length := by simp at hilt; omega
                subst hieq
                rw [tagAt_snoc_self, hst] at hi
                cases hi
            · rw [tagList_snoc, hst, subProj_snoc_sub_eq, List.length_append,
                List.length_singleton]
              exact Odd.add_one hoddU
            · rw [tagList_snoc, hst, subProj_snoc_sub_eq]
              exact hnaU'
            · intro V c' hchal' hVU
              rw [tagList_snoc, hst, subProj_snoc_sub_ne hVU.symm]
              have hc' := tagAt_lt hchal'
              have hc'lt : c' < body.length := by
                by_contra hge
                have hceq : c' = body.length := by simp at hc'; omega
                subst hceq
                rw [tagAt_snoc_self, hst] at hchal'
                cases hchal'
              rw [tagAt_snoc_of_lt body _ hc'lt] at hchal'
              exact hallOdd V c' hchal'

private lemma hasWinningStrategy_of_tree {At : Type u} {A : AtomicArena At}
    {Ψ : AtomicTree At} (hΨ : Ψ ∈ A) {S : Finset At}
    (ih : ∀ U ∈ Ψ.children,
      HasWinningStrategy (A ∪ (↑U.children : AtomicArena At)) S U.label) :
    HasWinningStrategy A S Ψ.label := by
  classical
  rw [hasWinningStrategy_iff]
  intro init hinit
  let σU : AtomicTree At → Strategy At := fun U ↦
    if hU : U ∈ Ψ.children then
      Classical.choose ((hasWinningStrategy_iff.mp (ih U hU)) init hinit)
    else fun _ ↦ none
  have hwin : ∀ U ∈ Ψ.children,
      (σU U).IsWinningForInit (A ∪ (↑U.children : AtomicArena At)) U.label init := by
    intro U hU
    simp only [σU, hU, ↓reduceDIte]
    exact Classical.choose_spec ((hasWinningStrategy_iff.mp (ih U hU)) init hinit)
  let σ : Strategy At := appStrategy Ψ σU
  have hreach_inv : ∀ body, SigmaReachable A Ψ.label init σ body → SimInv A Ψ init σU body := by
    intro body hr
    rw [sigmaReachable_iff] at hr
    induction hr with
    | refl => exact SimInv.nil A Ψ init σU
    | @tail b b' _ hstep ihb =>
        rcases isSigmaStep_iff.mp hstep with ⟨s, rfl, hleg, hσs⟩
        rcases Nat.even_or_odd b.length with he | ho
        · rcases ihb.step_even hΨ hwin he with ⟨s', hs', _, hinv', _⟩
          have hs_eq : s' = s := Option.some.inj (hs'.symm.trans (hσs he))
          subst hs_eq
          exact hinv'
        · have hnab : ¬ HasInitialAnswer b :=
            fun hi ↦ IsLegalStep.not_of_hasInitialAnswer ihb.play hi s hleg
          exact (ihb.step_odd hnab ho hleg).1
  let unchalCard : List (Step At) → ℕ := fun body ↦
    (Ψ.children.filter fun U ↦ ∀ j, tagAt body j ≠ some (.challenge U)).card
  have hunchal_sub : ∀ (body : List (Step At)) (s : Step At) {U pos reloc ss},
      stepTag (tagList body) s = .sub U pos reloc ss →
      unchalCard (body ++ [s]) = unchalCard body := by
    intro body s U pos reloc ss hst
    dsimp only [unchalCard]
    congr 1
    ext V
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hV, hno⟩ ↦ ⟨hV, fun j hj ↦ ?_⟩, fun ⟨hV, hno⟩ ↦ ⟨hV, fun j hj ↦ ?_⟩⟩
    · have hj_lt := tagAt_lt hj
      exact hno j (by rwa [tagAt_snoc_of_lt body s hj_lt])
    · rcases tagAt_snoc_cases hj with ⟨_, hj_b⟩ | ⟨_, hst_eq⟩
      · exact hno j hj_b
      · rw [hst] at hst_eq
        cases hst_eq
  have hunchal_chal : ∀ (body : List (Step At)) (s : Step At) {U : AtomicTree At},
      U ∈ Ψ.children → stepTag (tagList body) s = .challenge U →
      (∀ j, tagAt body j ≠ some (.challenge U)) →
      unchalCard (body ++ [s]) < unchalCard body := by
    intro body s U hU hst hnoU
    dsimp only [unchalCard]
    refine Finset.card_lt_card ⟨fun V hV ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter] at hV ⊢
      refine ⟨hV.1, fun j hj ↦ ?_⟩
      have hj_lt := tagAt_lt hj
      exact hV.2 j (by rwa [tagAt_snoc_of_lt body s hj_lt])
    · have hmemU : U ∈ Ψ.children.filter (fun V ↦ ∀ j, tagAt body j ≠ some (.challenge V)) :=
        Finset.mem_filter.mpr ⟨hU, hnoU⟩
      have hmemU' := Finset.mem_filter.mp (hsub hmemU)
      exact hmemU'.2 body.length (by rw [tagAt_snoc_self, hst])
  let rSub : ∀ U : AtomicTree At, List (Step At) → List (Step At) → Prop := fun U b' b ↦
    IsSigmaStep (A ∪ (↑U.children : AtomicArena At)) U.label init (σU U) b b'
  have hprod_acc : ∀ body, SimInv A Ψ init σU body →
      Acc (fun g f ↦ ∃ U ∈ Ψ.children, rSub U (g U) (f U) ∧
        ∀ V ∈ Ψ.children, V ≠ U → g V = f V) (fun U ↦ subProj U (tagList body)) := by
    intro body inv
    refine acc_pi_finset Ψ.children _ fun U hU ↦ ?_
    by_cases hex : ∃ c, tagAt body c = some (.challenge U)
    · rcases hex with ⟨c, hchal⟩
      exact acc_of_reflTransGen (hwin U hU).wellFounded
        (sigmaReachable_iff.mp (inv.subReach U c hchal))
    · push Not at hex
      rw [inv.proj_eq_nil_of_no_chal hex]
      exact (hwin U hU).wellFounded
  have hacc_after_fin : ∀ body, IsPlay A Ψ.label init body → HasInitialAnswer body →
      Acc (fun b' b ↦ IsSigmaStep A Ψ.label init σ b b') body := by
    intro body hplay hi
    refine Acc.intro body fun b' hstep ↦ ?_
    rcases isSigmaStep_iff.mp hstep with ⟨s, _, hleg, _⟩
    exact absurd hleg (IsLegalStep.not_of_hasInitialAnswer hplay hi s)
  have hacc_concede : ∀ body, SimInv A Ψ init σU body → Even body.length → 0 < body.length →
      tagAt body (body.length - 1) = some .concede →
      Acc (fun b' b ↦ IsSigmaStep A Ψ.label init σ b b') body := by
    intro body inv he hne hconc
    refine Acc.intro body fun b' hstep ↦ ?_
    rcases isSigmaStep_iff.mp hstep with ⟨s, rfl, _, hσs⟩
    rcases inv.step_even hΨ hwin he with ⟨s', hs', _, hinv', hkind⟩
    have hs_eq : s' = s := Option.some.inj (hs'.symm.trans (hσs he))
    subst hs_eq
    rcases hkind with ⟨rfl, _⟩ | ⟨_, hia⟩ | ⟨U, _, _, _, _, _, hst_sub, _⟩
    · exact absurd hne (Nat.not_lt_zero _)
    · exact hacc_after_fin (body ++ [s']) hinv'.play hia
    · have happ_conc : σ body = some ⟨⟨.P, .answer, .atom Ψ.label⟩, none⟩ :=
        appStrategy_concede Ψ σU (List.ne_nil_of_length_pos hne)
          (getLast?_tagList_of_tagAt hne hconc)
      have hs_fin : s' = ⟨⟨.P, .answer, .atom Ψ.label⟩, none⟩ :=
        Option.some.inj (hs'.symm.trans happ_conc)
      subst hs_fin
      have hnotnil := tagList_ne_nil_of_pos hne
      have hevenTag : Even (tagList body).length := by rwa [tagList_length]
      have hst_f := stepTag_even_finalAns hnotnil hevenTag .P (.atom Ψ.label)
      rw [hst_f] at hst_sub
      cases hst_sub
  have hacc_pos : ∀ n : ℕ, ∀ f : AtomicTree At → List (Step At),
      Acc (fun g f ↦ ∃ U ∈ Ψ.children, rSub U (g U) (f U) ∧
        ∀ V ∈ Ψ.children, V ≠ U → g V = f V) f →
      ∀ body, 0 < body.length → SimInv A Ψ init σU body →
        unchalCard body = n → (fun U ↦ subProj U (tagList body)) = f →
        Acc (fun b' b ↦ IsSigmaStep A Ψ.label init σ b b') body := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
        intro f hf
        induction hf with
        | intro f _ ihf =>
            intro body hne inv hcard hfeq
            by_cases hia : HasInitialAnswer body
            · exact hacc_after_fin body inv.play hia
            · refine Acc.intro body fun b' hstep ↦ ?_
              rcases isSigmaStep_iff.mp hstep with ⟨s, rfl, hleg, hσs⟩
              have hne' : 0 < (body ++ [s]).length := by simp
              rcases Nat.even_or_odd body.length with he | ho
              · rcases inv.step_even hΨ hwin he with ⟨s', hs', _, hinv', hkind⟩
                have hs_eq : s' = s := Option.some.inj (hs'.symm.trans (hσs he))
                subst hs_eq
                rcases hkind with ⟨rfl, _⟩ | ⟨_, hia'⟩ |
                  ⟨U, hU, _, reloc, ss, _, hst_sub, hsig_ss⟩
                · exact absurd hne (Nat.not_lt_zero _)
                · exact hacc_after_fin _ hinv'.play hia'
                · refine ihf (fun V ↦ subProj V (tagList (body ++ [s']))) ?_
                    (body ++ [s']) hne' hinv'
                    ((hunchal_sub body s' hst_sub).trans hcard) rfl
                  rw [← hfeq]
                  refine ⟨U, hU, ?_, fun V _ hVU ↦ ?_⟩
                  · rw [tagList_snoc, hst_sub, subProj_snoc_sub_eq]
                    exact hsig_ss
                  · rw [tagList_snoc, hst_sub, subProj_snoc_sub_ne hVU.symm]
              · rcases inv.step_odd hia ho hleg with ⟨hinv', hkind⟩
                rcases hkind with hst_conc | ⟨U, hU, hst_chal, hnoU⟩ |
                  ⟨U, hU, _, reloc, ss, _, hst_sub, hsig_ss⟩
                · have he' : Even (body ++ [s]).length := by
                    simp only [List.length_append, List.length_singleton]
                    exact Odd.add_one ho
                  refine hacc_concede (body ++ [s]) hinv' he' hne' ?_
                  simp [tagAt_snoc_self, hst_conc]
                · have hlt := hcard ▸ hunchal_chal body s hU hst_chal hnoU
                  exact ihn (unchalCard (body ++ [s])) hlt _ (hprod_acc _ hinv')
                    (body ++ [s]) hne' hinv' rfl rfl
                · refine ihf (fun V ↦ subProj V (tagList (body ++ [s]))) ?_
                    (body ++ [s]) hne' hinv'
                    ((hunchal_sub body s hst_sub).trans hcard) rfl
                  rw [← hfeq]
                  refine ⟨U, hU, ?_, fun V _ hVU ↦ ?_⟩
                  · rw [tagList_snoc, hst_sub, subProj_snoc_sub_eq]
                    exact hsig_ss
                  · rw [tagList_snoc, hst_sub, subProj_snoc_sub_ne hVU.symm]
  have hwf : Acc (fun b' b ↦ IsSigmaStep A Ψ.label init σ b b') [] := by
    refine Acc.intro [] fun b' hstep ↦ ?_
    rcases isSigmaStep_iff.mp hstep with ⟨s, rfl, _, hσs⟩
    rcases (SimInv.nil A Ψ init σU).step_even hΨ hwin ⟨0, rfl⟩ with ⟨s', hs', _, hinv', _⟩
    have hs_eq : s' = s := Option.some.inj (hs'.symm.trans (hσs ⟨0, rfl⟩))
    subst hs_eq
    exact hacc_pos (unchalCard [s']) _ (hprod_acc [s'] hinv') [s'] (by simp) hinv' rfl rfl
  refine ⟨σ, ?_, ?_, hwf, ?_⟩
  · intro body hreach he s hs
    rcases (hreach_inv body hreach).step_even hΨ hwin he with ⟨s', hs', hleg', _, _⟩
    have hs_eq : s' = s := Option.some.inj (hs'.symm.trans hs)
    exact hs_eq ▸ hleg'
  · intro body hreach he _ _
    rcases (hreach_inv body hreach).step_even hΨ hwin he with ⟨s', hs', _, _, _⟩
    exact Option.isSome_iff_exists.mpr ⟨s', hs'⟩
  · intro body hreach hmax
    by_contra hna
    have inv := hreach_inv body hreach
    rw [isMaximalSigmaPlay_iff] at hmax
    rcases Nat.even_or_odd body.length with he | ho
    · rcases inv.step_even hΨ hwin he with ⟨s', hs', hleg', _, _⟩
      exact hmax ⟨body ++ [s'], isSigmaStep_iff.mpr ⟨s', rfl, hleg', fun _ ↦ hs'⟩⟩
    · rcases inv.exists_oStep hΨ hwin hna ho with ⟨s', hleg'⟩
      exact hmax ⟨body ++ [s'], isSigmaStep_iff.mpr ⟨s', rfl, hleg',
        fun he ↦ absurd he (Nat.not_even_iff_odd.mpr ho)⟩⟩

/-- Soundness for the game interpretation (Theorem 14): if atom `p` is derivable from assumptions
`S` in base `B`, then Proponent has a winning strategy for `p` from `S` in `toArena B`. -/
theorem hasWinningStrategy_toArena_of_baseDerivable {At : Type u} {B : Base At}
    {S : Finset At} {p : At} (h : BaseDerivable B (↑S) p) :
    HasWinningStrategy (toArena B) S p := by
  have hgen : ∀ ⦃B₀ : Base At⦄ ⦃S₀ : Set At⦄ ⦃q : At⦄,
      BaseDerivable B₀ S₀ q → S₀ = ↑S → HasWinningStrategy (toArena B₀) S q := by
    intro B₀ S₀ q hder
    induction hder with
    | ref hq =>
        intro hS
        subst hS
        exact hasWinningStrategy_of_mem (Finset.mem_coe.mp hq)
    | @app B₁ S₁ ρ hρ _ ih =>
        intro hS
        subst hS
        have hΨ : toArenaRule ρ ∈ toArena B₁ := mem_toArena_iff.mpr ⟨ρ, hρ, rfl⟩
        have hwin := hasWinningStrategy_of_tree hΨ (S := S) fun U hU ↦ by
          rcases mem_children_toArenaRule_iff.mp hU with ⟨π, hπ, rfl⟩
          have hsub := ih π hπ rfl
          rwa [toArena_union, toArena_coe_premisses, ← label_toArenaRule] at hsub
        rwa [label_toArenaRule] at hwin
  exact hgen h rfl

end Papers.arxiv_2607_13855

end
