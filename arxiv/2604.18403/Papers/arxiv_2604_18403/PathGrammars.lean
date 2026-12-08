module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.Prerequisites.Logic.Modal.PathConditions

/-!
# Path Grammars (`S4`, `S5`, `S(G)`) and Reachability Collapse

Formalization of Section 2.2 (`body-grammar-prelims2.tex`) of `arXiv:2604.18403v1`:
the semi-Thue path grammars `s4` and `s5`, generalized-path-condition grammars
`SetRel.PathGrammar.ofGpcSet` over `SetRel.PathWord`, exact language characterizations of `s4`
and `s5`, and `lem:S4-with-S(G)-is-S4-or-S5` (converse closure of `S(G)` and the dichotomy
`L_{S4 ∪ S(G)}(X) ∈ {L_{S4}(X), L_{S5}(X)}`).

## Main declarations

- `Papers.arxiv_2604_18403.s4`, `Papers.arxiv_2604_18403.s5`: semi-Thue systems for directed
  and undirected reachability.
- `Papers.arxiv_2604_18403.mem_s4_lang_iff`, `Papers.arxiv_2604_18403.s5_lang_eq_univ`:
  characterizations `L_{S4}(X) = {Xⁿ | n ∈ ℕ}` and `L_{S5}(X) = Σ*`.
- `Papers.arxiv_2604_18403.mem_ofGpcSet_lang_converse_iff`: `lem:S4-with-S(G)-is-S4-or-S5` (1).
- `Papers.arxiv_2604_18403.s4_union_ofGpcSet_lang_eq`: `lem:S4-with-S(G)-is-S4-or-S5` (2).

## Source correspondence

- `body-grammar-prelims2.tex:5-37` (`def:grammar`, `def:semi-thue-deriv-lang`): uses
  `SetRel.PathLetter`, `SetRel.PathWord`, `SetRel.PathGrammar`, `SetRel.PathGrammar.ofGpcSet`,
  `SetRel.PathGrammar.Derives`, `SetRel.PathGrammar.lang` from
  `PaperLib.Logic.Modal.PathConditions`, plus `s4` and `s5`.
- `body-grammar-prelims2.tex:39-50`:
  `mem_ofGpcSet_lang_converse_iff`, `s4_union_ofGpcSet_lang_eq`.

## Formalization Notes

None in Section 2.2.
-/

namespace Papers.arxiv_2604_18403

public section

/-- The `Σ`-system `S4 := {R → ε, R̄ → ε, R → R·R, R̄ → R̄·R̄}` encoding directed reachability
(`body-grammar-prelims2.tex:23`). -/
def s4 : SetRel.PathGrammar :=
  {⟨.fwd, []⟩, ⟨.bwd, []⟩, ⟨.fwd, [.fwd, .fwd]⟩, ⟨.bwd, [.bwd, .bwd]⟩}

/-- The `Σ`-system `S5 := {R → ε, R̄ → ε, R → R̄·R, R̄ → R̄·R}` encoding undirected reachability
(`body-grammar-prelims2.tex:25`). -/
def s5 : SetRel.PathGrammar :=
  {⟨.fwd, []⟩, ⟨.bwd, []⟩, ⟨.fwd, [.bwd, .fwd]⟩, ⟨.bwd, [.bwd, .fwd]⟩}

/-- Membership characterization for `s4`. -/
@[simp] theorem mem_s4_iff {r : SetRel.PathRule} :
    r ∈ s4 ↔
      r = ⟨.fwd, []⟩ ∨ r = ⟨.bwd, []⟩ ∨ r = ⟨.fwd, [.fwd, .fwd]⟩ ∨ r = ⟨.bwd, [.bwd, .bwd]⟩ :=
  Iff.rfl

/-- Membership characterization for `s5`. -/
@[simp] theorem mem_s5_iff {r : SetRel.PathRule} :
    r ∈ s5 ↔
      r = ⟨.fwd, []⟩ ∨ r = ⟨.bwd, []⟩ ∨ r = ⟨.fwd, [.bwd, .fwd]⟩ ∨ r = ⟨.bwd, [.bwd, .fwd]⟩ :=
  Iff.rfl

/-- `s4` is symmetric under `PathRule.converse`. -/
theorem s4_isSymm : s4.IsSymm := by
  intro r hr
  rcases mem_s4_iff.mp hr with rfl | rfl | rfl | rfl <;>
    simp [SetRel.PathRule.converse_def, SetRel.PathWord.converse_def]

/-- In `s4`, every singleton `[q]` derives `List.replicate n q` for every `n : ℕ`. -/
theorem derives_s4_replicate (q : SetRel.PathLetter) (n : ℕ) :
    s4.Derives [q] (List.replicate n q) := by
  induction n with
  | zero =>
    refine Relation.ReflTransGen.single ?_
    cases q
    · exact SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, []⟩) (by simp)
    · exact SetRel.PathGrammar.step_of_mem (r := ⟨.bwd, []⟩) (by simp)
  | succ n ih =>
    cases n with
    | zero => exact Relation.ReflTransGen.refl
    | succ m =>
      have hdup : s4.Step [q] [q, q] := by
        cases q
        · exact SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.fwd, .fwd]⟩) (by simp)
        · exact SetRel.PathGrammar.step_of_mem (r := ⟨.bwd, [.bwd, .bwd]⟩) (by simp)
      have hrep : [q, q] = [q] ++ [q] := rfl
      refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single hdup) ?_
      rw [hrep, List.replicate_succ]
      exact SetRel.PathGrammar.Derives.append Relation.ReflTransGen.refl ih

private theorem s4_derives_all_eq {S : SetRel.PathGrammar} (q : SetRel.PathLetter)
    (hS : ∀ r ∈ S, ∀ z ∈ r.rhs, z = r.lhs) {α β : SetRel.PathWord} (h : S.Derives α β)
    (hα : ∀ z ∈ α, z = q) : ∀ z ∈ β, z = q := by
  induction h with
  | refl => exact hα
  | @tail γ δ _ hstep ih =>
    obtain ⟨ρ, τ, r, hr, rfl, rfl⟩ := SetRel.PathGrammar.step_iff.mp hstep
    have hrhs := hS r hr
    have hlhs : r.lhs = q := ih r.lhs (by simp)
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact ih z (by simp [hz])
    · exact hlhs ▸ hrhs z hz
    · exact ih z (by simp [hz])

/-- Characterization of the language `s4.lang [q]`: strings consisting solely of `q`. -/
theorem mem_s4_lang_iff {q : SetRel.PathLetter} {s : SetRel.PathWord} :
    s ∈ s4.lang [q] ↔ ∀ z ∈ s, z = q := by
  rw [SetRel.PathGrammar.mem_lang_iff]
  constructor
  · intro h
    refine s4_derives_all_eq q (fun r hr z hz ↦ ?_) h (fun z hz ↦ by simpa using hz)
    rcases mem_s4_iff.mp hr with rfl | rfl | rfl | rfl <;> simp_all
  · intro h
    have hrep : s = List.replicate s.length q := List.eq_replicate_iff.mpr ⟨rfl, h⟩
    rw [hrep]
    exact derives_s4_replicate q s.length

/-- Equivalent characterization of `s4.lang [q]` as `{qⁿ | n ∈ ℕ}`. -/
theorem mem_s4_lang_iff_exists_replicate {q : SetRel.PathLetter} {s : SetRel.PathWord} :
    s ∈ s4.lang [q] ↔ ∃ n : ℕ, s = List.replicate n q := by
  rw [mem_s4_lang_iff]
  exact ⟨fun h ↦ ⟨s.length, List.eq_replicate_iff.mpr ⟨rfl, h⟩⟩,
    fun ⟨n, hn⟩ z hz ↦ by subst hn; exact List.eq_of_mem_replicate hz⟩

/-- Every string over `{.fwd, .bwd}` is derivable from `[q]` in `s5` (`s5.lang [q] = Σ*`). -/
theorem s5_lang_eq_univ (q : SetRel.PathLetter) : s5.lang [q] = Set.univ := by
  ext s
  simp only [Set.mem_univ, iff_true, SetRel.PathGrammar.mem_lang_iff]
  have hf_emp : s5.Derives [.fwd] [] :=
    Relation.ReflTransGen.single (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, []⟩) (by simp))
  have hb_emp : s5.Derives [.bwd] [] :=
    Relation.ReflTransGen.single (SetRel.PathGrammar.step_of_mem (r := ⟨.bwd, []⟩) (by simp))
  have hf_bf : s5.Derives [.fwd] [.bwd, .fwd] :=
    Relation.ReflTransGen.single
      (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.bwd, .fwd]⟩) (by simp))
  have hb_bf : s5.Derives [.bwd] [.bwd, .fwd] :=
    Relation.ReflTransGen.single
      (SetRel.PathGrammar.step_of_mem (r := ⟨.bwd, [.bwd, .fwd]⟩) (by simp))
  have hf_b : s5.Derives [.fwd] [.bwd] := by
    refine Relation.ReflTransGen.trans hf_bf ?_
    simpa using SetRel.PathGrammar.Derives.append
      (Relation.ReflTransGen.refl (a := [.bwd])) hf_emp
  have hb_f : s5.Derives [.bwd] [.fwd] := by
    refine Relation.ReflTransGen.trans hb_bf ?_
    simpa using SetRel.PathGrammar.Derives.append
      hb_emp (Relation.ReflTransGen.refl (a := [.fwd]))
  have hf_ff : s5.Derives [.fwd] [.fwd, .fwd] := by
    refine Relation.ReflTransGen.trans hf_bf ?_
    simpa using SetRel.PathGrammar.Derives.append
      hb_f (Relation.ReflTransGen.refl (a := [.fwd]))
  have hq_f : s5.Derives [q] [.fwd] := by
    cases q
    · exact Relation.ReflTransGen.refl
    · exact hb_f
  refine Relation.ReflTransGen.trans hq_f ?_
  induction s with
  | nil => exact hf_emp
  | cons z rest ih =>
    have hfz : s5.Derives [.fwd] [z] := by
      cases z
      · exact Relation.ReflTransGen.refl
      · exact hf_b
    exact Relation.ReflTransGen.trans hf_ff (SetRel.PathGrammar.Derives.append hfz ih)

private theorem derives_empty_of_s4_subset {S : SetRel.PathGrammar} (h : s4 ⊆ S) :
    ∀ α : SetRel.PathWord, S.Derives α [] := by
  intro α
  induction α with
  | nil => exact Relation.ReflTransGen.refl
  | cons z rest ih =>
    have hz : S.Derives [z] [] := by
      cases z
      · exact Relation.ReflTransGen.single
          (SetRel.PathGrammar.Step.mono h (SetRel.PathGrammar.step_of_mem
            (r := ⟨.fwd, []⟩) (by simp)))
      · exact Relation.ReflTransGen.single
          (SetRel.PathGrammar.Step.mono h (SetRel.PathGrammar.step_of_mem
            (r := ⟨.bwd, []⟩) (by simp)))
    exact SetRel.PathGrammar.Derives.append hz ih

/-- Lemma 2.5(1) (`lem:S4-with-S(G)-is-S4-or-S5`): for any set of path conditions `G`, a string
belongs to `L_{S(G)}(X)` iff its converse belongs to `L_{S(G)}(X̄)`. -/
theorem mem_ofGpcSet_lang_converse_iff (G : Set SetRel.PathWord) (q : SetRel.PathLetter)
    (s : SetRel.PathWord) :
    s ∈ (SetRel.PathGrammar.ofGpcSet G).lang [q] ↔
      s.converse ∈ (SetRel.PathGrammar.ofGpcSet G).lang [q.inv] := by
  have hsym := SetRel.PathGrammar.isSymm_ofGpcSet G
  simp only [SetRel.PathGrammar.mem_lang_iff]
  constructor
  · intro hs
    simpa [SetRel.PathWord.converse_singleton] using SetRel.PathGrammar.Derives.converse hsym hs
  · intro hs
    have h2 := SetRel.PathGrammar.Derives.converse hsym hs
    simpa [SetRel.PathWord.converse_singleton, SetRel.PathWord.converse_converse,
      SetRel.PathLetter.inv_inv] using h2

/-- Lemma 2.5(2) (`lem:S4-with-S(G)-is-S4-or-S5`): for any set of generalized path conditions `G`
and letter `q`, `L_{S4 ∪ S(G)}(q)` equals either `L_{S4}(q)` or `L_{S5}(q)`. -/
theorem s4_union_ofGpcSet_lang_eq (G : Set SetRel.PathWord) (q : SetRel.PathLetter) :
    (s4 ∪ SetRel.PathGrammar.ofGpcSet G).lang [q] = s4.lang [q] ∨
      (s4 ∪ SetRel.PathGrammar.ofGpcSet G).lang [q] = s5.lang [q] := by
  let S := s4 ∪ SetRel.PathGrammar.ofGpcSet G
  have hs4 : s4 ⊆ S := Set.subset_union_left
  have hG : SetRel.PathGrammar.ofGpcSet G ⊆ S := Set.subset_union_right
  by_cases hflip : ∃ r ∈ SetRel.PathGrammar.ofGpcSet G, r.lhs.inv ∈ r.rhs
  · right
    rw [s5_lang_eq_univ q]
    ext s
    simp only [Set.mem_univ, iff_true, SetRel.PathGrammar.mem_lang_iff]
    obtain ⟨r, hr, hinv⟩ := hflip
    obtain ⟨μ, ν, hμν⟩ := List.append_of_mem hinv
    have hstep1 : S.Derives [r.lhs] [r.lhs.inv] := by
      refine Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (SetRel.PathGrammar.Step.mono hG
          (SetRel.PathGrammar.step_of_mem hr))) ?_
      rw [hμν]
      have hμ := derives_empty_of_s4_subset hs4 μ
      have hν := derives_empty_of_s4_subset hs4 ν
      simpa using SetRel.PathGrammar.Derives.append
        (SetRel.PathGrammar.Derives.append hμ (Relation.ReflTransGen.refl (a := [r.lhs.inv]))) hν
    have hstep2 : S.Derives [r.lhs.inv] [r.lhs] := by
      obtain ⟨μ', ν', hμν'⟩ := List.append_of_mem
        (show r.lhs ∈ r.rhs.converse by
          rw [hμν, SetRel.PathWord.converse_append, ← List.singleton_append,
            SetRel.PathWord.converse_append, SetRel.PathWord.converse_singleton,
            SetRel.PathLetter.inv_inv]
          simp)
      have hrconv : r.converse ∈ SetRel.PathGrammar.ofGpcSet G :=
        SetRel.PathGrammar.isSymm_ofGpcSet G r hr
      refine Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (SetRel.PathGrammar.Step.mono hG
          (SetRel.PathGrammar.step_of_mem hrconv))) ?_
      rw [SetRel.PathRule.converse_rhs, hμν']
      have hμ' := derives_empty_of_s4_subset hs4 μ'
      have hν' := derives_empty_of_s4_subset hs4 ν'
      simpa using SetRel.PathGrammar.Derives.append
        (SetRel.PathGrammar.Derives.append hμ' (Relation.ReflTransGen.refl (a := [r.lhs]))) hν'
    have hboth : ∀ a : SetRel.PathLetter, S.Derives [a] [a.inv] := by
      intro a
      cases a <;> cases hrl : r.lhs <;> simp_all
    have hs5sub : s5.Derives [q] s := by
      simp [← SetRel.PathGrammar.mem_lang_iff, s5_lang_eq_univ]
    have hstep_sim : ∀ {α β : SetRel.PathWord}, s5.Step α β → S.Derives α β := by
      intro α β hst
      obtain ⟨ρ, τ, p, hp, rfl, rfl⟩ := SetRel.PathGrammar.step_iff.mp hst
      refine SetRel.PathGrammar.Derives.append
        (SetRel.PathGrammar.Derives.append Relation.ReflTransGen.refl ?_)
        Relation.ReflTransGen.refl
      rcases mem_s5_iff.mp hp with rfl | rfl | rfl | rfl
      · exact derives_empty_of_s4_subset hs4 [.fwd]
      · exact derives_empty_of_s4_subset hs4 [.bwd]
      · have hd1 : S.Derives [.fwd] [.fwd, .fwd] :=
          Relation.ReflTransGen.single (SetRel.PathGrammar.Step.mono hs4
            (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.fwd, .fwd]⟩) (by simp)))
        refine Relation.ReflTransGen.trans hd1 ?_
        simpa using SetRel.PathGrammar.Derives.append (hboth .fwd) Relation.ReflTransGen.refl
      · have hd1 : S.Derives [.bwd] [.bwd, .bwd] :=
          Relation.ReflTransGen.single (SetRel.PathGrammar.Step.mono hs4
            (SetRel.PathGrammar.step_of_mem (r := ⟨.bwd, [.bwd, .bwd]⟩) (by simp)))
        refine Relation.ReflTransGen.trans hd1 ?_
        simpa using SetRel.PathGrammar.Derives.append
          (Relation.ReflTransGen.refl (a := [.bwd])) (hboth .bwd)
    induction hs5sub with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact Relation.ReflTransGen.trans ih (hstep_sim hst)
  · left
    apply Set.Subset.antisymm _ (SetRel.PathGrammar.lang_mono hs4 [q])
    intro s hs
    rw [mem_s4_lang_iff]
    refine s4_derives_all_eq q (fun r hr z hz ↦ ?_) (SetRel.PathGrammar.mem_lang_iff.mp hs)
      (fun z hz ↦ by simpa using hz)
    rcases hr with hrs4 | hrG
    · rcases mem_s4_iff.mp hrs4 with rfl | rfl | rfl | rfl <;> simp_all
    · by_contra hne
      have hinv : z = r.lhs.inv := by
        cases hrl : r.lhs <;> cases hz' : z <;> simp_all
      exact hflip ⟨r, hrG, hinv ▸ hz⟩

end

end Papers.arxiv_2604_18403
