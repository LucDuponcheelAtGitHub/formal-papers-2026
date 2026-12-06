module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kopystiański, Jan Otop, "Learning
   Tree Automata with Term Rewriting", arXiv:2605.07710, https://arxiv.org/abs/2605.07710.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07710.Synthesis

/-!
# Unary Signature `SigUnary` and Synchronizing-Word Bridge (Section 7)

This module formalizes the unary DFTA / synchronizing-word bridge (`main.tex:1061-1098`):

Over `SigUnary = {#/0, a/1, b/1, c/1}` (`arities = [0, 1, 1, 1]`), every non-ground term has the
form `wordToEncTerm w (.var x)` for a word `w` over `{a, b, c}`. For any minimal unary DFTA `A`
admitting a synchronizing word,
`A.optSyncLen hA hU ≤ A.minNonGroundGroundRuleSize hA ≤ 2 * A.optSyncLen hA hU + 2`
(`main.tex:1094-1095`).

## Main definitions

- `Papers.arxiv_2605_07710.EncDFTA.IsUnary`
- `Papers.arxiv_2605_07710.wordToEncTerm`
- `Papers.arxiv_2605_07710.EncDFTA.unaryStep`
- `Papers.arxiv_2605_07710.EncDFTA.evalUnaryWord`
- `Papers.arxiv_2605_07710.EncDFTA.IsSyncWord`
- `Papers.arxiv_2605_07710.EncDFTA.HasSyncWord`
- `Papers.arxiv_2605_07710.EncDFTA.optSyncLen`

## Main results

- `Papers.arxiv_2605_07710.unary_nonGround_eq_wordToEncTerm`
- `Papers.arxiv_2605_07710.unary_optSyncLen_le_minRuleSize_le` (`main.tex:1084-1095`)
-/

namespace Papers.arxiv_2605_07710

public section

/-- A DFTA is over the unary signature `\Sigma_u = \{\#/0, a/1, b/1, c/1\}` (`main.tex:1062`). -/
def EncDFTA.IsUnary (A : EncDFTA) : Prop :=
  A.arities = [0, 1, 1, 1]

theorem EncDFTA.isUnary_iff (A : EncDFTA) : A.IsUnary ↔ A.arities = [0, 1, 1, 1] := Iff.rfl

/-- Build an `EncTerm` by wrapping `base` bottom-to-top with unary symbols from `w` (`0 ↦ a = 1`,
`1 ↦ b = 2`, `2 ↦ c = 3`). -/
@[expose] def wordToEncTerm (w : List (Fin 3)) (base : EncTerm) : EncTerm :=
  w.foldl (fun acc x ↦ .app (x.val + 1) [acc]) base

theorem wordToEncTerm_nil (base : EncTerm) : wordToEncTerm [] base = base := rfl

theorem wordToEncTerm_append (w₁ w₂ : List (Fin 3)) (base : EncTerm) :
    wordToEncTerm (w₁ ++ w₂) base = wordToEncTerm w₂ (wordToEncTerm w₁ base) := by
  simp [wordToEncTerm, List.foldl_append]

theorem wordToEncTerm_size (w : List (Fin 3)) (base : EncTerm) :
    (wordToEncTerm w base).size = w.length + base.size := by
  induction w generalizing base with
  | nil => simp [wordToEncTerm]
  | cons x w ih =>
    simp only [wordToEncTerm, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, EncTerm.size_app]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

theorem wordToEncTerm_varList (w : List (Fin 3)) (base : EncTerm) :
    (wordToEncTerm w base).varList = base.varList := by
  induction w generalizing base with
  | nil => rfl
  | cons x w ih =>
    simp only [wordToEncTerm, List.foldl_cons] at ih ⊢
    rw [ih, EncTerm.varList_app]
    simp

theorem wordToEncTerm_wellFormed {A : EncDFTA} (hU : A.IsUnary) (w : List (Fin 3))
    {base : EncTerm} (hb : base.WellFormed A) : (wordToEncTerm w base).WellFormed A := by
  have har : A.arities = [0, 1, 1, 1] := hU
  induction w generalizing base with
  | nil => exact hb
  | cons x w ih =>
    apply ih
    rw [EncTerm.wellFormed_app_iff]
    refine ⟨by rw [har]; have := x.isLt; simp; omega, ?_, fun a ha ↦ ?_⟩
    · rw [har]; fin_cases x <;> rfl
    · rw [List.mem_singleton.1 ha]; exact hb

/-- Single-letter unary transition `δ(x + 1, [q])` in a unary DFTA `A`. -/
def EncDFTA.unaryStep (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (x : Fin 3) (q : Fin A.accept.length) : Fin A.accept.length :=
  have hlt : x.val + 1 < A.arities.length := by rw [hU]; have := x.isLt; simp; omega
  (A.toDFTA hA.accept_pos).delta ⟨x.val + 1, hlt⟩ fun _ ↦ q

/-- Evaluate a unary word `w` from state `q` in a unary DFTA `A`. -/
def EncDFTA.evalUnaryWord (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (w : List (Fin 3)) (q : Fin A.accept.length) : Fin A.accept.length :=
  w.foldl (fun s x ↦ A.unaryStep hA hU x s) q

theorem EncDFTA.evalUnaryWord_nil (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (q : Fin A.accept.length) : A.evalUnaryWord hA hU [] q = q := by
  simp [evalUnaryWord]

theorem EncDFTA.evalUnaryWord_cons (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (x : Fin 3) (w : List (Fin 3)) (q : Fin A.accept.length) :
    A.evalUnaryWord hA hU (x :: w) q = A.evalUnaryWord hA hU w (A.unaryStep hA hU x q) := by
  simp [evalUnaryWord]

theorem EncDFTA.evalUnaryWord_append (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (w₁ w₂ : List (Fin 3)) (q : Fin A.accept.length) :
    A.evalUnaryWord hA hU (w₁ ++ w₂) q =
      A.evalUnaryWord hA hU w₂ (A.evalUnaryWord hA hU w₁ q) := by
  simp [evalUnaryWord, List.foldl_append]

theorem EncDFTA.unaryStep_val (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (x : Fin 3) (q : Fin A.accept.length) :
    (A.unaryStep hA hU x q).val = A.lookupDelta (x.val + 1) [q.val] := by
  have har_eq : A.arities = [0, 1, 1, 1] := hU
  unfold unaryStep
  rw [EncDFTA.toDFTA_delta_val hA]
  congr 1
  have har : A.toSignature.arity ⟨x.val + 1, by rw [har_eq]; have := x.isLt; simp; omega⟩ = 1 := by
    fin_cases x <;> simp [har_eq]
  apply List.ext_getElem
  · simpa using har
  · intro i _ hi₂
    have hi0 : i = 0 := by simp at hi₂; omega
    subst hi0; simp

theorem EncDFTA.evalTerm_wordToEncTerm (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (w : List (Fin 3)) (base : EncTerm) (hb : base.WellFormed A)
    (ρ : ℕ → Fin A.accept.length) :
    (A.toDFTA hA.accept_pos).evalTerm
        ((wordToEncTerm w base).toTerm A (wordToEncTerm_wellFormed hU w hb)) ρ =
      A.evalUnaryWord hA hU w ((A.toDFTA hA.accept_pos).evalTerm (base.toTerm A hb) ρ) := by
  have har_eq : A.arities = [0, 1, 1, 1] := hU
  induction w generalizing base hb with
  | nil => rfl
  | cons x w ih =>
    have hstep_wf : (EncTerm.app (x.val + 1) [base]).WellFormed A := by
      rw [EncTerm.wellFormed_app_iff]
      refine ⟨by rw [har_eq]; have := x.isLt; simp; omega, ?_, fun a ha ↦ ?_⟩
      · rw [har_eq]; fin_cases x <;> rfl
      · rw [List.mem_singleton.1 ha]; exact hb
    have hstep_eq : (A.toDFTA hA.accept_pos).evalTerm
        ((EncTerm.app (x.val + 1) [base]).toTerm A hstep_wf) ρ =
        A.unaryStep hA hU x ((A.toDFTA hA.accept_pos).evalTerm (base.toTerm A hb) ρ) := by
      apply Fin.ext
      rw [EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val hA, unaryStep_val]
      congr 1
      have har :
          A.toSignature.arity ⟨x.val + 1, by rw [har_eq]; have := x.isLt; simp; omega⟩ = 1 := by
        fin_cases x <;> simp [har_eq]
      apply List.ext_getElem
      · simpa using har
      · intro i _ hi₂
        have hi0 : i = 0 := by simp at hi₂; omega
        subst hi0; simp
    have hrec := ih (.app (x.val + 1) [base]) hstep_wf
    rw [hstep_eq] at hrec
    exact hrec

theorem encTerm_isGround_iff_varList_eq_nil (A : EncDFTA) (t : EncTerm) (ht : t.WellFormed A) :
    t.IsGround ↔ t.varList = [] := by
  rw [← EncTerm.isGround_toTerm_iff A t ht, Term.isGround_iff, EncTerm.varList_toTerm]

theorem encTerm_size_pos (t : EncTerm) : 1 ≤ t.size := by
  cases t with
  | var x => rw [EncTerm.size_var]
  | app f args => rw [EncTerm.size_app]; omega

/-- Every non-ground well-formed `EncTerm` over `SigUnary` is `wordToEncTerm w (.var x)`. -/
theorem unary_nonGround_eq_wordToEncTerm {A : EncDFTA} (hU : A.IsUnary)
    {t : EncTerm} (ht : t.WellFormed A) (hng : ¬ t.IsGround) :
    ∃ (w : List (Fin 3)) (x : ℕ), t = wordToEncTerm w (.var x) := by
  have har_eq : A.arities = [0, 1, 1, 1] := hU
  induction t using EncTerm.rec
      (motive_2 := fun args ↦ ∀ a ∈ args, a.WellFormed A → ¬ a.IsGround →
        ∃ (w : List (Fin 3)) (x : ℕ), a = wordToEncTerm w (.var x)) with
  | var x => exact ⟨[], x, rfl⟩
  | app f args ih =>
    rcases (EncTerm.wellFormed_app_iff A f args).1 ht with ⟨hf, hlen, hargs⟩
    have hf4 : f < 4 := by rw [har_eq] at hf; simpa using hf
    interval_cases f
    · have hlen0 : args.length = 0 := by simpa [har_eq] using hlen
      have hnil : args = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hnil
      exfalso; apply hng
      rw [EncTerm.isGround_iff, EncTerm.varList_app]; rfl
    · have hlen1 : args.length = 1 := by simpa [har_eq] using hlen
      rcases args with _ | ⟨a, _ | _⟩ <;> simp at hlen1
      have ha_ng : ¬ a.IsGround := by
        intro hg; apply hng
        rw [EncTerm.isGround_iff] at hg ⊢
        simpa [EncTerm.varList_app] using hg
      obtain ⟨w, x, rfl⟩ := ih a (by simp) (hargs a (by simp)) ha_ng
      exact ⟨w ++ [⟨0, by decide⟩], x, by rw [wordToEncTerm_append]; rfl⟩
    · have hlen1 : args.length = 1 := by simpa [har_eq] using hlen
      rcases args with _ | ⟨a, _ | _⟩ <;> simp at hlen1
      have ha_ng : ¬ a.IsGround := by
        intro hg; apply hng
        rw [EncTerm.isGround_iff] at hg ⊢
        simpa [EncTerm.varList_app] using hg
      obtain ⟨w, x, rfl⟩ := ih a (by simp) (hargs a (by simp)) ha_ng
      exact ⟨w ++ [⟨1, by decide⟩], x, by rw [wordToEncTerm_append]; rfl⟩
    · have hlen1 : args.length = 1 := by simpa [har_eq] using hlen
      rcases args with _ | ⟨a, _ | _⟩ <;> simp at hlen1
      have ha_ng : ¬ a.IsGround := by
        intro hg; apply hng
        rw [EncTerm.isGround_iff] at hg ⊢
        simpa [EncTerm.varList_app] using hg
      obtain ⟨w, x, rfl⟩ := ih a (by simp) (hargs a (by simp)) ha_ng
      exact ⟨w ++ [⟨2, by decide⟩], x, by rw [wordToEncTerm_append]; rfl⟩
  | nil => rename_i _ h _ _; cases h
  | cons a l iha ihl =>
    rename_i b hb hbwf hbng
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact iha hbwf hbng
    · exact ihl b hb' hbwf hbng

/-- A unary word `w` is a synchronizing word for `A` if `evalUnaryWord w` is a constant function
on all states of `A` (`main.tex:1071`). -/
def EncDFTA.IsSyncWord (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (w : List (Fin 3)) : Prop :=
  ∃ q₀ : Fin A.accept.length, ∀ q : Fin A.accept.length, A.evalUnaryWord hA hU w q = q₀

theorem EncDFTA.isSyncWord_iff (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary)
    (w : List (Fin 3)) :
    A.IsSyncWord hA hU w ↔
      ∃ q₀ : Fin A.accept.length, ∀ q : Fin A.accept.length, A.evalUnaryWord hA hU w q = q₀ :=
  Iff.rfl

/-- Existence of a synchronizing word for a unary DFTA `A`. -/
def EncDFTA.HasSyncWord (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary) : Prop :=
  ∃ w : List (Fin 3), A.IsSyncWord hA hU w

theorem EncDFTA.hasSyncWord_iff (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary) :
    A.HasSyncWord hA hU ↔ ∃ w : List (Fin 3), A.IsSyncWord hA hU w :=
  Iff.rfl

/-- Length of the shortest synchronizing word for a unary DFTA `A` (`main.tex:1094-1095`). -/
noncomputable def EncDFTA.optSyncLen (A : EncDFTA) (hA : A.WellFormed) (hU : A.IsUnary) : ℕ :=
  sInf { k : ℕ | ∃ w : List (Fin 3), A.IsSyncWord hA hU w ∧ w.length = k }

/-- **Unary synchronization bridge (`main.tex:1084-1095`)**: For any minimal unary DFTA `A`
admitting a synchronizing word,
`optSyncLen A ≤ minNonGroundGroundRuleSize A ≤ 2 * optSyncLen A + 2`. -/
theorem unary_optSyncLen_le_minRuleSize_le {A : EncDFTA} (hA : A.WellFormed) (hU : A.IsUnary)
    (hMin : (A.toDFTA hA.accept_pos).IsMinimal (A.toDFTA hA.accept_pos).lang)
    (hsync : A.HasSyncWord hA hU) :
    A.HasConsistentNonGroundGroundRule hA ∧
    A.optSyncLen hA hU ≤ A.minNonGroundGroundRuleSize hA ∧
    A.minNonGroundGroundRuleSize hA ≤ 2 * A.optSyncLen hA hU + 2 := by
  have har_eq : A.arities = [0, 1, 1, 1] := hU
  have hconst_wf : (EncTerm.app 0 []).WellFormed A := by
    rw [EncTerm.wellFormed_app_iff]
    exact ⟨by rw [har_eq]; decide, by rw [har_eq]; rfl, by simp⟩
  have hvar_wf : (EncTerm.var 0).WellFormed A := EncTerm.wellFormed_var A 0
  have hrule_of_sync : ∀ w : List (Fin 3), A.IsSyncWord hA hU w →
      A.IsConsistentNonGroundGroundRule hA
        ⟨wordToEncTerm w (.var 0), wordToEncTerm w (.app 0 [])⟩ := by
    rintro w ⟨q₀, hq₀⟩
    have hl := wordToEncTerm_wellFormed hU w hvar_wf
    have hr := wordToEncTerm_wellFormed hU w hconst_wf
    rw [EncDFTA.isConsistentNonGroundGroundRule_iff]
    refine ⟨hl, hr, ?_, ?_, ?_⟩
    · intro hg
      have hnil := (encTerm_isGround_iff_varList_eq_nil A _ hl).1 hg
      rw [wordToEncTerm_varList, EncTerm.varList_var] at hnil
      cases hnil
    · rw [encTerm_isGround_iff_varList_eq_nil A _ hr, wordToEncTerm_varList, EncTerm.varList_app]
      rfl
    · rw [consistent_iff_evalTerm_eq hMin]
      intro rwRule hmem
      rw [Set.mem_singleton_iff] at hmem; subst hmem
      funext ρ
      rw [A.evalTerm_wordToEncTerm hA hU w (.var 0) hvar_wf ρ,
          A.evalTerm_wordToEncTerm hA hU w (.app 0 []) hconst_wf ρ,
          hq₀ _, hq₀ _]
  rcases hsync with ⟨w₀, hw₀⟩
  have hex : A.HasConsistentNonGroundGroundRule hA :=
    (A.hasConsistentNonGroundGroundRule_iff hA).2
      ⟨⟨wordToEncTerm w₀ (.var 0), wordToEncTerm w₀ (.app 0 [])⟩, hrule_of_sync w₀ hw₀⟩
  have hne_sync : ({ k : ℕ | ∃ w : List (Fin 3), A.IsSyncWord hA hU w ∧ w.length = k }).Nonempty :=
    ⟨w₀.length, w₀, hw₀, rfl⟩
  obtain ⟨wOpt, hwOpt, hlenOpt⟩ := Nat.sInf_mem hne_sync
  have hub : A.minNonGroundGroundRuleSize hA ≤ 2 * A.optSyncLen hA hU + 2 := by
    have hle := A.minNonGroundGroundRuleSize_le hA (hrule_of_sync wOpt hwOpt)
    rw [wordToEncTerm_size, wordToEncTerm_size, EncTerm.size_var] at hle
    have hc_sz : (EncTerm.app 0 []).size = 1 := by simp [EncTerm.size_app]
    rw [hc_sz] at hle
    unfold EncDFTA.optSyncLen
    rw [← hlenOpt]; omega
  have hlb : A.optSyncLen hA hU ≤ A.minNonGroundGroundRuleSize hA := by
    apply A.le_minNonGroundGroundRuleSize hA hex
    rintro ⟨l, r⟩ hrule
    rcases (A.isConsistentNonGroundGroundRule_iff hA _).1 hrule with ⟨hl, hr, hng, hgnd, hcons⟩
    obtain ⟨w, x, rfl⟩ := unary_nonGround_eq_wordToEncTerm hU hl hng
    have hvarx_wf : (EncTerm.var x).WellFormed A := EncTerm.wellFormed_var A x
    have heq := (consistent_iff_evalTerm_eq hMin _).1 hcons
      ⟨(wordToEncTerm w (.var x)).toTerm A hl, r.toTerm A hr⟩ (Set.mem_singleton _)
    have hr_const : ∀ ρ₁ ρ₂ : ℕ → Fin A.accept.length,
        (A.toDFTA hA.accept_pos).evalTerm (r.toTerm A hr) ρ₁ =
        (A.toDFTA hA.accept_pos).evalTerm (r.toTerm A hr) ρ₂ := by
      intro ρ₁ ρ₂
      obtain ⟨t, ht⟩ := (Term.isGround_iff_exists_tree _).1
        ((EncTerm.isGround_toTerm_iff A r hr).2 hgnd)
      rw [← ht, DFTA.evalTerm_ofTree, DFTA.evalTerm_ofTree]
    let q₀ := (A.toDFTA hA.accept_pos).evalTerm (r.toTerm A hr) (fun _ ↦ ⟨0, hA.accept_pos⟩)
    have hsync_w : A.IsSyncWord hA hU w := by
      refine ⟨q₀, fun q ↦ ?_⟩
      have hq := congr_fun heq (fun _ ↦ q)
      rw [A.evalTerm_wordToEncTerm hA hU w (.var x) hvarx_wf (fun _ ↦ q),
          EncTerm.toTerm_var, DFTA.evalTerm_var] at hq
      exact hq.trans (hr_const _ _)
    have hopt_le : A.optSyncLen hA hU ≤ w.length := Nat.sInf_le ⟨w, hsync_w, rfl⟩
    have hlsz : (wordToEncTerm w (.var x)).size = w.length + 1 := by
      rw [wordToEncTerm_size, EncTerm.size_var]
    have hrsz : 1 ≤ r.size := encTerm_size_pos r
    dsimp only; omega
  exact ⟨hex, hlb, hub⟩

end

end Papers.arxiv_2605_07710
