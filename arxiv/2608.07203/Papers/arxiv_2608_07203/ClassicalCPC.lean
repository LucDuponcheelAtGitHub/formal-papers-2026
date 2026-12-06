module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.HilbertCompleteness

/-!
# Finite Classical Propositional Hilbert Calculus and Tautology Bridge

This module provides a generic finite Hilbert axiomatization `ClassicalAxiom` / `CPCProof` for
classical propositional logic over primitive `top`, `bot`, `neg`, `and`, and `or` (with material
implication `or (neg φ) ψ`), together with completeness for propositional tautologies derived from
`PropForm.hilbertProves_iff_semanticEntails`.

## Main declarations

- `ClassicalAxiom`: finite 13-scheme Hilbert axiomatization of classical propositional logic.
- `CPCProof`: syntactic Hilbert provability from `ClassicalAxiom` and modus ponens.
- `CPCProof.embedPropForm`: structural translation from `PropForm F` into `F`.
- `CPCProof.of_propFormTaut`, `CPCProof.of_propForm_equiv`: completeness bridges importing
  `PropForm.hilbertProves_iff_semanticEntails`.

## Source correspondence

- `main_archive_version.tex` (Section 2, axiomatisation of classical propositional
  logic underlying BBI, S4, HyS4, HyBBI, and BiBBI.b).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07203

universe u

/-- Finite Hilbert axiom schemes for classical propositional logic over primitive `top`, `bot`,
`neg`, `and`, and `or`, taking material implication to be `or (neg φ) ψ`. -/
inductive ClassicalAxiom {F : Type u} (top bot : F) (neg : F → F) (and or : F → F → F) :
    F → Prop
  | k (φ ψ : F) : ClassicalAxiom top bot neg and or (or (neg φ) (or (neg ψ) φ))
  | s (φ ψ χ : F) :
      ClassicalAxiom top bot neg and or
        (or (neg (or (neg φ) (or (neg ψ) χ))) (or (neg (or (neg φ) ψ)) (or (neg φ) χ)))
  | dne (φ : F) : ClassicalAxiom top bot neg and or (or (neg (neg (neg φ))) φ)
  | top_intro : ClassicalAxiom top bot neg and or top
  | bot_elim (φ : F) : ClassicalAxiom top bot neg and or (or (neg bot) φ)
  | and_intro (φ ψ : F) :
      ClassicalAxiom top bot neg and or (or (neg φ) (or (neg ψ) (and φ ψ)))
  | and_left (φ ψ : F) : ClassicalAxiom top bot neg and or (or (neg (and φ ψ)) φ)
  | and_right (φ ψ : F) : ClassicalAxiom top bot neg and or (or (neg (and φ ψ)) ψ)
  | or_left (φ ψ : F) : ClassicalAxiom top bot neg and or (or (neg φ) (or φ ψ))
  | or_right (φ ψ : F) : ClassicalAxiom top bot neg and or (or (neg ψ) (or φ ψ))
  | or_elim (φ ψ χ : F) :
      ClassicalAxiom top bot neg and or
        (or (neg (or (neg φ) χ)) (or (neg (or (neg ψ) χ)) (or (neg (or φ ψ)) χ)))
  | neg_imp (φ : F) : ClassicalAxiom top bot neg and or (or (neg (neg φ)) (or (neg φ) bot))
  | imp_neg (φ : F) : ClassicalAxiom top bot neg and or (or (neg (or (neg φ) bot)) (neg φ))

/-- Hilbert derivability using only `ClassicalAxiom` and modus ponens. -/
inductive CPCProof {F : Type u} (top bot : F) (neg : F → F) (and or : F → F → F) : F → Prop
  | ax {φ : F} : ClassicalAxiom top bot neg and or φ → CPCProof top bot neg and or φ
  | mp {φ ψ : F} :
      CPCProof top bot neg and or (or (neg φ) ψ) →
        CPCProof top bot neg and or φ → CPCProof top bot neg and or ψ

private inductive CPCAssump {F : Type u} (top bot : F) (neg : F → F) (and or : F → F → F)
    (Γ : Set F) : F → Prop
  | mem {φ : F} : φ ∈ Γ → CPCAssump top bot neg and or Γ φ
  | ax {φ : F} : ClassicalAxiom top bot neg and or φ → CPCAssump top bot neg and or Γ φ
  | mp {φ ψ : F} :
      CPCAssump top bot neg and or Γ (or (neg φ) ψ) →
        CPCAssump top bot neg and or Γ φ → CPCAssump top bot neg and or Γ ψ

namespace CPCProof

variable {F : Type u} {top bot : F} {neg : F → F} {and or : F → F → F}

private lemma assump_of_proof {Γ : Set F} {φ : F} (h : CPCProof top bot neg and or φ) :
    CPCAssump top bot neg and or Γ φ := by
  induction h with
  | ax ha => exact .ax ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

private lemma proof_of_assump_empty {φ : F} (h : CPCAssump top bot neg and or ∅ φ) :
    CPCProof top bot neg and or φ := by
  induction h with
  | mem hm => exact False.elim hm
  | ax ha => exact .ax ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

private lemma assump_mono {Γ Δ : Set F} (hsub : Γ ⊆ Δ) {φ : F}
    (h : CPCAssump top bot neg and or Γ φ) : CPCAssump top bot neg and or Δ φ := by
  induction h with
  | mem hm => exact .mem (hsub hm)
  | ax ha => exact .ax ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

private lemma assump_id (Γ : Set F) (φ : F) :
    CPCAssump top bot neg and or Γ (or (neg φ) φ) :=
  .mp (.mp (.ax (.s φ (or (neg φ) φ) φ)) (.ax (.k φ (or (neg φ) φ)))) (.ax (.k φ φ))

private lemma deduction {Γ : Set F} {φ ψ : F}
    (h : CPCAssump top bot neg and or (insert φ Γ) ψ) :
    CPCAssump top bot neg and or Γ (or (neg φ) ψ) := by
  classical
  induction h with
  | mem hm =>
    rcases Set.mem_insert_iff.mp hm with rfl | hΓ
    · exact assump_id Γ _
    · exact .mp (.ax (.k _ φ)) (.mem hΓ)
  | ax ha => exact .mp (.ax (.k _ φ)) (.ax ha)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.ax (.s φ _ _)) ih1) ih2

private lemma assump_dne_imp {Γ : Set F} (φ : F) :
    CPCAssump top bot neg and or Γ (or (neg (or (neg (or (neg φ) bot)) bot)) φ) := by
  apply deduction
  have h1 : CPCAssump top bot neg and or
      (insert (or (neg (or (neg φ) bot)) bot) Γ) (or (neg (neg φ)) bot) := by
    apply deduction
    have h2 : CPCAssump top bot neg and or
        (insert (neg φ) (insert (or (neg (or (neg φ) bot)) bot) Γ)) (or (neg φ) bot) :=
      .mp (.ax (.neg_imp φ)) (.mem (Set.mem_insert _ _))
    exact .mp (.mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h2
  have hnn : CPCAssump top bot neg and or
      (insert (or (neg (or (neg φ) bot)) bot) Γ) (neg (neg φ)) :=
    .mp (.ax (.imp_neg (neg φ))) h1
  exact .mp (.ax (.dne φ)) hnn

private lemma dne_imp (φ : F) :
    CPCProof top bot neg and or (or (neg (or (neg (or (neg φ) bot)) bot)) φ) :=
  proof_of_assump_empty (assump_dne_imp φ)

/-- Translation from `PropForm F` into `F` interpreting `.bot` as `bot` and `.imp` as
`or (neg ·) ·`. -/
@[expose, nolint defsWithUnderscore]
def embedPropForm (bot : F) (neg : F → F) (or : F → F → F) : PropForm F → F
  | .var a => a
  | .bot => bot
  | .imp a b => or (neg (embedPropForm bot neg or a)) (embedPropForm bot neg or b)

/-- Definitional expansion of `CPCProof.embedPropForm`. -/
lemma embedPropForm_def (bot : F) (neg : F → F) (or : F → F → F) (p : PropForm F) :
    embedPropForm bot neg or p = match p with
      | .var a => a
      | .bot => bot
      | .imp a b => or (neg (embedPropForm bot neg or a)) (embedPropForm bot neg or b) := by
  cases p <;> rfl

/-- Atomic variable evaluation for `embedPropForm`. -/
@[simp] lemma embedPropForm_var (bot : F) (neg : F → F) (or : F → F → F) (a : F) :
    embedPropForm bot neg or (.var a) = a := rfl

/-- Falsum evaluation for `embedPropForm`. -/
@[simp] lemma embedPropForm_bot (bot : F) (neg : F → F) (or : F → F → F) :
    embedPropForm bot neg or .bot = bot := rfl

/-- Implication evaluation for `embedPropForm`. -/
@[simp] lemma embedPropForm_imp (bot : F) (neg : F → F) (or : F → F → F) (a b : PropForm F) :
    embedPropForm bot neg or (a.imp b) =
      or (neg (embedPropForm bot neg or a)) (embedPropForm bot neg or b) := rfl

/-- Every `HilbertDeriv ∅ p` embeds into `CPCProof`. -/
theorem of_hilbertDeriv {p : PropForm F} (d : HilbertDeriv ∅ p) :
    CPCProof top bot neg and or (embedPropForm bot neg or p) := by
  induction d with
  | ax h => exact False.elim h
  | k _ _ => exact .ax (.k _ _)
  | s _ _ _ => exact .ax (.s _ _ _)
  | dne a => exact dne_imp (embedPropForm bot neg or a)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Every classical propositional tautology in `PropForm F` embeds into `CPCProof`. -/
theorem of_propFormTaut {p : PropForm F} (hp : PropForm.SemanticEntails ∅ p) :
    CPCProof top bot neg and or (embedPropForm bot neg or p) := by
  have hprov : PropForm.HilbertProves ∅ p :=
    (PropForm.hilbertProves_iff_semanticEntails ∅ p).mpr hp
  rcases hprov with ⟨d⟩
  exact of_hilbertDeriv d

private lemma assump_iff_intro {Γ : Set F} {a b : F}
    (h1 : CPCAssump top bot neg and or (insert a Γ) b)
    (h2 : CPCAssump top bot neg and or (insert b Γ) a) :
    CPCAssump top bot neg and or Γ (and (or (neg a) b) (or (neg b) a)) :=
  .mp (.mp (.ax (.and_intro _ _)) (deduction h1)) (deduction h2)

/-- Biconditional reflexivity in `CPCProof`. -/
theorem iff_refl (a : F) : CPCProof top bot neg and or (and (or (neg a) a) (or (neg a) a)) :=
  proof_of_assump_empty (.mp (.mp (.ax (.and_intro _ _)) (assump_id ∅ a)) (assump_id ∅ a))

/-- Biconditional transitivity in `CPCProof`. -/
theorem iff_trans {a b c : F}
    (h1 : CPCProof top bot neg and or (and (or (neg a) b) (or (neg b) a)))
    (h2 : CPCProof top bot neg and or (and (or (neg b) c) (or (neg c) b))) :
    CPCProof top bot neg and or (and (or (neg a) c) (or (neg c) a)) := by
  apply proof_of_assump_empty
  have h1' : CPCAssump top bot neg and or ∅ (and (or (neg a) b) (or (neg b) a)) :=
    assump_of_proof h1
  have h2' : CPCAssump top bot neg and or ∅ (and (or (neg b) c) (or (neg c) b)) :=
    assump_of_proof h2
  have h1a : CPCAssump top bot neg and or ∅ (or (neg a) b) := .mp (.ax (.and_left _ _)) h1'
  have h1b : CPCAssump top bot neg and or ∅ (or (neg b) a) := .mp (.ax (.and_right _ _)) h1'
  have h2a : CPCAssump top bot neg and or ∅ (or (neg b) c) := .mp (.ax (.and_left _ _)) h2'
  have h2b : CPCAssump top bot neg and or ∅ (or (neg c) b) := .mp (.ax (.and_right _ _)) h2'
  apply assump_iff_intro
  · exact .mp (assump_mono (Set.empty_subset _) h2a)
      (.mp (assump_mono (Set.empty_subset _) h1a) (.mem (Set.mem_insert a ∅)))
  · exact .mp (assump_mono (Set.empty_subset _) h1b)
      (.mp (assump_mono (Set.empty_subset _) h2b) (.mem (Set.mem_insert c ∅)))

/-- Biconditional modus ponens in `CPCProof`. -/
theorem iff_mp {a b : F}
    (h : CPCProof top bot neg and or (and (or (neg a) b) (or (neg b) a)))
    (ha : CPCProof top bot neg and or a) : CPCProof top bot neg and or b :=
  .mp (.mp (.ax (.and_left _ _)) h) ha

/-- Biconditional reverse modus ponens in `CPCProof`. -/
theorem iff_mpr {a b : F}
    (h : CPCProof top bot neg and or (and (or (neg a) b) (or (neg b) a)))
    (hb : CPCProof top bot neg and or b) : CPCProof top bot neg and or a :=
  .mp (.mp (.ax (.and_right _ _)) h) hb

/-- Biconditional congruence for `neg` in `CPCProof`. -/
theorem neg_cong {a b : F}
    (h : CPCProof top bot neg and or (and (or (neg a) b) (or (neg b) a))) :
    CPCProof top bot neg and or (and (or (neg (neg a)) (neg b)) (or (neg (neg b)) (neg a))) := by
  apply proof_of_assump_empty
  have h' : CPCAssump top bot neg and or ∅ (and (or (neg a) b) (or (neg b) a)) :=
    assump_of_proof h
  have ha : CPCAssump top bot neg and or ∅ (or (neg a) b) := .mp (.ax (.and_left _ _)) h'
  have hb : CPCAssump top bot neg and or ∅ (or (neg b) a) := .mp (.ax (.and_right _ _)) h'
  apply assump_iff_intro
  · apply CPCAssump.mp (.ax (.imp_neg b))
    apply deduction
    have hna : CPCAssump top bot neg and or
        (insert b (insert (neg a) ∅)) (or (neg a) bot) :=
      .mp (.ax (.neg_imp a)) (.mem (Set.mem_insert_of_mem b (Set.mem_insert (neg a) ∅)))
    have ha_val : CPCAssump top bot neg and or (insert b (insert (neg a) ∅)) a :=
      .mp (assump_mono (Set.empty_subset _) hb) (.mem (Set.mem_insert b (insert (neg a) ∅)))
    exact .mp hna ha_val
  · apply CPCAssump.mp (.ax (.imp_neg a))
    apply deduction
    have hnb : CPCAssump top bot neg and or
        (insert a (insert (neg b) ∅)) (or (neg b) bot) :=
      .mp (.ax (.neg_imp b)) (.mem (Set.mem_insert_of_mem a (Set.mem_insert (neg b) ∅)))
    have hb_val : CPCAssump top bot neg and or (insert a (insert (neg b) ∅)) b :=
      .mp (assump_mono (Set.empty_subset _) ha) (.mem (Set.mem_insert a (insert (neg b) ∅)))
    exact .mp hnb hb_val

/-- Biconditional congruence for `and` in `CPCProof`. -/
theorem and_cong {a₁ a₂ b₁ b₂ : F}
    (h1 : CPCProof top bot neg and or (and (or (neg a₁) a₂) (or (neg a₂) a₁)))
    (h2 : CPCProof top bot neg and or (and (or (neg b₁) b₂) (or (neg b₂) b₁))) :
    CPCProof top bot neg and or
      (and (or (neg (and a₁ b₁)) (and a₂ b₂)) (or (neg (and a₂ b₂)) (and a₁ b₁))) := by
  apply proof_of_assump_empty
  have h1' : CPCAssump top bot neg and or ∅ (and (or (neg a₁) a₂) (or (neg a₂) a₁)) :=
    assump_of_proof h1
  have h2' : CPCAssump top bot neg and or ∅ (and (or (neg b₁) b₂) (or (neg b₂) b₁)) :=
    assump_of_proof h2
  have h1a : CPCAssump top bot neg and or ∅ (or (neg a₁) a₂) := .mp (.ax (.and_left _ _)) h1'
  have h1b : CPCAssump top bot neg and or ∅ (or (neg a₂) a₁) := .mp (.ax (.and_right _ _)) h1'
  have h2a : CPCAssump top bot neg and or ∅ (or (neg b₁) b₂) := .mp (.ax (.and_left _ _)) h2'
  have h2b : CPCAssump top bot neg and or ∅ (or (neg b₂) b₁) := .mp (.ax (.and_right _ _)) h2'
  apply assump_iff_intro
  · have hm : CPCAssump top bot neg and or (insert (and a₁ b₁) ∅) (and a₁ b₁) :=
      .mem (Set.mem_insert (and a₁ b₁) ∅)
    exact .mp (.mp (.ax (.and_intro a₂ b₂))
      (.mp (assump_mono (Set.empty_subset _) h1a) (.mp (.ax (.and_left a₁ b₁)) hm)))
      (.mp (assump_mono (Set.empty_subset _) h2a) (.mp (.ax (.and_right a₁ b₁)) hm))
  · have hm : CPCAssump top bot neg and or (insert (and a₂ b₂) ∅) (and a₂ b₂) :=
      .mem (Set.mem_insert (and a₂ b₂) ∅)
    exact .mp (.mp (.ax (.and_intro a₁ b₁))
      (.mp (assump_mono (Set.empty_subset _) h1b) (.mp (.ax (.and_left a₂ b₂)) hm)))
      (.mp (assump_mono (Set.empty_subset _) h2b) (.mp (.ax (.and_right a₂ b₂)) hm))

/-- Biconditional congruence for `or` in `CPCProof`. -/
theorem or_cong {a₁ a₂ b₁ b₂ : F}
    (h1 : CPCProof top bot neg and or (and (or (neg a₁) a₂) (or (neg a₂) a₁)))
    (h2 : CPCProof top bot neg and or (and (or (neg b₁) b₂) (or (neg b₂) b₁))) :
    CPCProof top bot neg and or
      (and (or (neg (or a₁ b₁)) (or a₂ b₂)) (or (neg (or a₂ b₂)) (or a₁ b₁))) := by
  apply proof_of_assump_empty
  have h1' : CPCAssump top bot neg and or ∅ (and (or (neg a₁) a₂) (or (neg a₂) a₁)) :=
    assump_of_proof h1
  have h2' : CPCAssump top bot neg and or ∅ (and (or (neg b₁) b₂) (or (neg b₂) b₁)) :=
    assump_of_proof h2
  have h1a : CPCAssump top bot neg and or ∅ (or (neg a₁) a₂) := .mp (.ax (.and_left _ _)) h1'
  have h1b : CPCAssump top bot neg and or ∅ (or (neg a₂) a₁) := .mp (.ax (.and_right _ _)) h1'
  have h2a : CPCAssump top bot neg and or ∅ (or (neg b₁) b₂) := .mp (.ax (.and_left _ _)) h2'
  have h2b : CPCAssump top bot neg and or ∅ (or (neg b₂) b₁) := .mp (.ax (.and_right _ _)) h2'
  apply assump_iff_intro
  · have fa : CPCAssump top bot neg and or (insert (or a₁ b₁) ∅) (or (neg a₁) (or a₂ b₂)) := by
      apply deduction
      exact .mp (.ax (.or_left a₂ b₂))
        (.mp (assump_mono (Set.empty_subset _) h1a) (.mem (Set.mem_insert _ _)))
    have fb : CPCAssump top bot neg and or (insert (or a₁ b₁) ∅) (or (neg b₁) (or a₂ b₂)) := by
      apply deduction
      exact .mp (.ax (.or_right a₂ b₂))
        (.mp (assump_mono (Set.empty_subset _) h2a) (.mem (Set.mem_insert _ _)))
    exact .mp (.mp (.mp (.ax (.or_elim a₁ b₁ (or a₂ b₂))) fa) fb)
      (.mem (Set.mem_insert (or a₁ b₁) ∅))
  · have fa : CPCAssump top bot neg and or (insert (or a₂ b₂) ∅) (or (neg a₂) (or a₁ b₁)) := by
      apply deduction
      exact .mp (.ax (.or_left a₁ b₁))
        (.mp (assump_mono (Set.empty_subset _) h1b) (.mem (Set.mem_insert _ _)))
    have fb : CPCAssump top bot neg and or (insert (or a₂ b₂) ∅) (or (neg b₂) (or a₁ b₁)) := by
      apply deduction
      exact .mp (.ax (.or_right a₁ b₁))
        (.mp (assump_mono (Set.empty_subset _) h2b) (.mem (Set.mem_insert _ _)))
    exact .mp (.mp (.mp (.ax (.or_elim a₂ b₂ (or a₁ b₁))) fa) fb)
      (.mem (Set.mem_insert (or a₂ b₂) ∅))

/-- Biconditional between `neg a` and `embedPropForm (.neg (.var a))`. -/
theorem neg_equiv_propForm (a : F) :
    CPCProof top bot neg and or
      (and (or (neg (neg a)) (embedPropForm bot neg or (.neg (.var a))))
        (or (neg (embedPropForm bot neg or (.neg (.var a)))) (neg a))) :=
  .mp (.mp (.ax (.and_intro _ _)) (.ax (.neg_imp a))) (.ax (.imp_neg a))

/-- Biconditional between `top` and `embedPropForm .top`. -/
theorem top_equiv_propForm :
    CPCProof top bot neg and or
      (and (or (neg top) (embedPropForm bot neg or .top))
        (or (neg (embedPropForm bot neg or .top)) top)) := by
  apply proof_of_assump_empty
  refine assump_iff_intro ?_ (.ax .top_intro)
  exact deduction (.mem (Set.mem_insert _ _))

/-- Biconditional between `and a b` and `embedPropForm ((.var a).and (.var b))`. -/
theorem and_equiv_propForm (a b : F) :
    CPCProof top bot neg and or
      (and (or (neg (and a b)) (embedPropForm bot neg or ((PropForm.var a).and (.var b))))
        (or (neg (embedPropForm bot neg or ((PropForm.var a).and (.var b)))) (and a b))) := by
  apply proof_of_assump_empty
  let P := or (neg a) (or (neg b) bot)
  let Q := or (neg P) bot
  change CPCAssump top bot neg and or ∅ (and (or (neg (and a b)) Q) (or (neg Q) (and a b)))
  apply assump_iff_intro
  · apply deduction
    have hab : CPCAssump top bot neg and or (insert P (insert (and a b) ∅)) (and a b) :=
      .mem (Set.mem_insert_of_mem P (Set.mem_insert (and a b) ∅))
    have ha : CPCAssump top bot neg and or (insert P (insert (and a b) ∅)) a :=
      .mp (.ax (.and_left a b)) hab
    have hb : CPCAssump top bot neg and or (insert P (insert (and a b) ∅)) b :=
      .mp (.ax (.and_right a b)) hab
    have hnb : CPCAssump top bot neg and or (insert P (insert (and a b) ∅)) (or (neg b) bot) :=
      .mp (.mem (Set.mem_insert P (insert (and a b) ∅))) ha
    exact .mp hnb hb
  · have ha : CPCAssump top bot neg and or (insert Q ∅) a := by
      apply CPCAssump.mp (assump_dne_imp a)
      apply deduction
      have h_inner : CPCAssump top bot neg and or
          (insert (or (neg a) bot) (insert Q ∅)) P := by
        apply deduction
        have ha' : CPCAssump top bot neg and or
            (insert a (insert (or (neg a) bot) (insert Q ∅))) a :=
          .mem (Set.mem_insert a (insert (or (neg a) bot) (insert Q ∅)))
        have hxb : CPCAssump top bot neg and or
            (insert a (insert (or (neg a) bot) (insert Q ∅))) (or (neg a) bot) :=
          .mem (Set.mem_insert_of_mem a (Set.mem_insert (or (neg a) bot) (insert Q ∅)))
        exact .mp (.ax (.bot_elim (or (neg b) bot))) (.mp hxb ha')
      exact .mp (.mem (Set.mem_insert_of_mem (or (neg a) bot) (Set.mem_insert Q ∅))) h_inner
    have hb : CPCAssump top bot neg and or (insert Q ∅) b := by
      apply CPCAssump.mp (assump_dne_imp b)
      apply deduction
      have h_inner : CPCAssump top bot neg and or
          (insert (or (neg b) bot) (insert Q ∅)) P :=
        .mp (.ax (.k (or (neg b) bot) a))
          (.mem (Set.mem_insert (or (neg b) bot) (insert Q ∅)))
      exact .mp (.mem (Set.mem_insert_of_mem (or (neg b) bot) (Set.mem_insert Q ∅))) h_inner
    exact .mp (.mp (.ax (.and_intro a b)) ha) hb

/-- Biconditional between `or a b` and `embedPropForm ((.var a).or (.var b))`. -/
theorem or_equiv_propForm (a b : F) :
    CPCProof top bot neg and or
      (and (or (neg (or a b)) (embedPropForm bot neg or ((PropForm.var a).or (.var b))))
        (or (neg (embedPropForm bot neg or ((PropForm.var a).or (.var b)))) (or a b))) := by
  apply proof_of_assump_empty
  let R := or (neg (or (neg a) bot)) b
  change CPCAssump top bot neg and or ∅ (and (or (neg (or a b)) R) (or (neg R) (or a b)))
  apply assump_iff_intro
  · apply deduction
    have h_a : CPCAssump top bot neg and or
        (insert (or (neg a) bot) (insert (or a b) ∅)) (or (neg a) b) := by
      apply deduction
      have ha' : CPCAssump top bot neg and or
          (insert a (insert (or (neg a) bot) (insert (or a b) ∅))) a :=
        .mem (Set.mem_insert a (insert (or (neg a) bot) (insert (or a b) ∅)))
      have hnab : CPCAssump top bot neg and or
          (insert a (insert (or (neg a) bot) (insert (or a b) ∅))) (or (neg a) bot) :=
        .mem (Set.mem_insert_of_mem a (Set.mem_insert (or (neg a) bot) (insert (or a b) ∅)))
      exact .mp (.ax (.bot_elim b)) (.mp hnab ha')
    have h_b : CPCAssump top bot neg and or
        (insert (or (neg a) bot) (insert (or a b) ∅)) (or (neg b) b) :=
      assump_id _ b
    exact .mp (.mp (.mp (.ax (.or_elim a b b)) h_a) h_b)
      (.mem (Set.mem_insert_of_mem (or (neg a) bot) (Set.mem_insert (or a b) ∅)))
  · have h_lem : CPCAssump top bot neg and or (insert R ∅) (or a (or (neg a) bot)) := by
      let S := or a (or (neg a) bot)
      have h_bot : CPCAssump top bot neg and or (insert (or (neg S) bot) (insert R ∅)) bot := by
        have ha : CPCAssump top bot neg and or
            (insert (or (neg S) bot) (insert R ∅)) (or (neg a) bot) := by
          apply deduction
          have h1 : CPCAssump top bot neg and or
              (insert a (insert (or (neg S) bot) (insert R ∅))) S :=
            .mp (.ax (.or_left a (or (neg a) bot)))
              (.mem (Set.mem_insert a (insert (or (neg S) bot) (insert R ∅))))
          have hns : CPCAssump top bot neg and or
              (insert a (insert (or (neg S) bot) (insert R ∅))) (or (neg S) bot) :=
            .mem (Set.mem_insert_of_mem a (Set.mem_insert (or (neg S) bot) (insert R ∅)))
          exact .mp hns h1
        have hs : CPCAssump top bot neg and or (insert (or (neg S) bot) (insert R ∅)) S :=
          .mp (.ax (.or_right a (or (neg a) bot))) ha
        exact .mp (.mem (Set.mem_insert (or (neg S) bot) (insert R ∅))) hs
      exact .mp (assump_dne_imp S) (deduction h_bot)
    have h_a : CPCAssump top bot neg and or (insert R ∅) (or (neg a) (or a b)) :=
      .ax (.or_left a b)
    have h_na : CPCAssump top bot neg and or
        (insert R ∅) (or (neg (or (neg a) bot)) (or a b)) := by
      apply deduction
      exact .mp (.ax (.or_right a b))
        (.mp (.mem (Set.mem_insert_of_mem (or (neg a) bot) (Set.mem_insert R ∅)))
          (.mem (Set.mem_insert (or (neg a) bot) (insert R ∅))))
    exact .mp (.mp (.mp (.ax (.or_elim a (or (neg a) bot) (or a b))) h_a) h_na) h_lem

/-- Any formula `φ : F` paired with an equivalent `PropForm F` image `p` is provable in
`CPCProof` whenever `p` is a tautology. -/
theorem of_propForm_equiv {φ : F} {p : PropForm F}
    (heq : CPCProof top bot neg and or
      (and (or (neg φ) (embedPropForm bot neg or p))
        (or (neg (embedPropForm bot neg or p)) φ)))
    (hp : PropForm.SemanticEntails ∅ p) :
    CPCProof top bot neg and or φ :=
  iff_mpr heq (of_propFormTaut hp)

end CPCProof

end Papers.arxiv_2608_07203
