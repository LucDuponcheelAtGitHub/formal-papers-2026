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

public import Papers.arxiv_2608_07203.HybridS4MCS
public import Papers.arxiv_2608_07203.GeneralisedEmbedding

/-!
# Henkin Completeness for Hybrid S4 and Faithfulness of `hyToBBI`

This module constructs the canonical Henkin-Lindenbaum tower and model for base axiomatic Hybrid
S4 (`HyS4Derives`) over arbitrary propositional variable types `K : Type u` and infinite nominal
types `N : Type v` (`[Infinite N]`), establishes semantic completeness `hyS4Derives_complete`, and
deduces faithfulness of `hyToBBI : HyModalFormula K N → HyBBIFormula K N`
(`HyBBIDerives (hyToBBI φ) → HyS4Derives φ`) by adjoining a fresh strict bottom unit via
`ResourceFrame.ofStrictRootedPreorder`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `hyS4Derives_complete`: semantic completeness of `HyS4Derives` with respect to
  reflexive-transitive hybrid Kripke frames.
- `satisfies_strictRootedRel_some`: invariance of hybrid modal satisfaction under adjoining a
  strict bottom root.
- `hyToBBI_faithful`, `hyS4Derives_iff_hyBBIDerives`: faithfulness and full equivalence
  `HyS4Derives φ ↔ HyBBIDerives (hyToBBI φ)` for base `HyS4Derives` and `HyBBIDerives`.

## Source correspondence

- `main_archive_version.tex` (Section 6.1, Theorem 6.1, L865–875, and Appendix A.2):
  completeness of $\mathbf{S4}_{\mathcal{H}(@)}$ and faithfulness of $t(-)$ into
  $\mathbf{HyBBI}$.

## Formalization Notes

None (see `HybridTranslations` for the Appendix Lemma A.10 cancellation counterexamples and
`HybridEmbedding` for the Theorem 6.1 counterexamples).
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section HenkinWitnessTower

private def HenkinStage (K : Type u) (N : Type v) : ℕ → Type (max u v)
  | 0 => N ⊕ PUnit.{u + 1}
  | n + 1 => HenkinStage K N n ⊕ (HenkinStage K N n × HyModalFormula K (HenkinStage K N n))

private def initInl {K : Type u} {N : Type v} (x : N) : HenkinStage K N 0 :=
  Sum.inl x

private def initCollapse {K : Type u} {N : Type v} (d : N) : HenkinStage K N 0 → N :=
  Sum.elim id (fun _ ↦ d)

@[simp] private lemma initCollapse_comp_initInl {K : Type u} {N : Type v} (d : N) :
    initCollapse (K := K) d ∘ initInl = id :=
  rfl

private def stageInl {K : Type u} {N : Type v} {n : ℕ} (x : HenkinStage K N n) :
    HenkinStage K N (n + 1) :=
  Sum.inl x

private def stageInr {K : Type u} {N : Type v} {n : ℕ}
    (p : HenkinStage K N n × HyModalFormula K (HenkinStage K N n)) :
    HenkinStage K N (n + 1) :=
  Sum.inr p

private def stageCollapse {K : Type u} {N : Type v} {n : ℕ} (c₀ : HenkinStage K N n) :
    HenkinStage K N (n + 1) → HenkinStage K N n :=
  Sum.elim id (fun _ ↦ c₀)

@[simp] private lemma stageCollapse_stageInl {K : Type u} {N : Type v} {n : ℕ}
    (c₀ x : HenkinStage K N n) :
    stageCollapse c₀ (stageInl x) = x :=
  rfl

@[simp] private lemma stageCollapse_comp_stageInl {K : Type u} {N : Type v} {n : ℕ}
    (c₀ : HenkinStage K N n) :
    stageCollapse c₀ ∘ stageInl = id :=
  rfl

private lemma henkinStage_infinite {K : Type u} {N : Type v} [Infinite N] (n : ℕ) :
    Infinite (HenkinStage K N n) := by
  induction n with
  | zero => exact Infinite.of_injective (initInl (K := K)) fun _ _ h ↦ Sum.inl.inj h
  | succ n ih =>
    let _ := ih
    exact Infinite.of_injective (stageInl (K := K) (N := N) (n := n)) fun _ _ h ↦ Sum.inl.inj h

private lemma stageInl_ne_stageInr {K : Type u} {N : Type v} {n : ℕ} (x : HenkinStage K N n)
    (p : HenkinStage K N n × HyModalFormula K (HenkinStage K N n)) :
    stageInl x ≠ stageInr p := by
  intro h
  cases h

private lemma stageInr_inj {K : Type u} {N : Type v} {n : ℕ}
    {p q : HenkinStage K N n × HyModalFormula K (HenkinStage K N n)}
    (h : stageInr p = stageInr q) : p = q :=
  Sum.inr.inj h

private def embedStage {K : Type u} {N : Type v} {m : ℕ} :
    ∀ {n : ℕ}, m ≤ n → HenkinStage K N m → HenkinStage K N n
  | 0, h, x => (Nat.le_zero.mp h) ▸ x
  | n + 1, h, x =>
    if heq : m = n + 1 then heq ▸ x
    else stageInl (embedStage (Nat.lt_succ_iff.mp (lt_of_le_of_ne h heq)) x)

private lemma embedStage_self {K : Type u} {N : Type v} {m : ℕ} (h : m ≤ m)
    (x : HenkinStage K N m) :
    embedStage h x = x := by
  cases m with
  | zero => rfl
  | succ m => simp [embedStage]

private lemma embedStage_succ {K : Type u} {N : Type v} {m n : ℕ} (h : m ≤ n)
    (x : HenkinStage K N m) :
    embedStage (Nat.le_succ_of_le h) x = stageInl (embedStage h x) := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp only [embedStage, hne, ↓reduceDIte]

private lemma embedStage_trans {K : Type u} {N : Type v} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (x : HenkinStage K N a) :
    embedStage hbc (embedStage hab x) = embedStage (hab.trans hbc) x := by
  induction c generalizing b with
  | zero =>
    obtain rfl := Nat.le_zero.mp hbc
    obtain rfl := Nat.le_zero.mp hab
    simp [embedStage_self]
  | succ c ih =>
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · simp [embedStage_self]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      rw [embedStage_succ hbc', embedStage_succ (hab.trans hbc'), ih hab hbc']

private lemma hyS4_at_neg_iff {K : Type u} {N : Type v} (w : N) (α : HyModalFormula K N) :
    HyS4Derives ((HyModalFormula.at w α.neg).iff (HyModalFormula.at w α).neg) := by
  have step : HyS4Derives
      (((HyModalFormula.at w α).iff (HyModalFormula.at w α.neg).neg).imp
        ((HyModalFormula.at w α.neg).iff (HyModalFormula.at w α).neg)) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
        HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_at]
      cases v (HyModalFormula.at w α) <;> cases v (HyModalFormula.at w α.neg) <;> rfl
  exact .mp step (.axAtNeg w α)

private lemma hyS4_at_bot_imp {K : Type u} {N : Type v} (i : N) :
    HyS4Derives ((HyModalFormula.at i (.bot : HyModalFormula K N)).imp .bot) := by
  have hNeg := HyS4ExtDerives.axAtNeg (Ax := (∅ : Set (HyModalFormula K N))) i .top
  have h1 : HyS4Derives
      ((HyModalFormula.at i (.bot : HyModalFormula K N)).imp
        (HyModalFormula.at i (HyModalFormula.top : HyModalFormula K N).neg)) :=
    HyS4ExtDerives.at_imp i (HyS4ExtDerives.of_propTaut fun _ ↦ by simp)
  have hTop : HyS4Derives (HyModalFormula.at i (.top : HyModalFormula K N)) :=
    .genAt i (.cpc .top_intro)
  have step : HyS4Derives
      (((HyModalFormula.at i (.top : HyModalFormula K N)).iff
          (HyModalFormula.at i (HyModalFormula.top : HyModalFormula K N).neg).neg).imp
        ((HyModalFormula.at i (.top : HyModalFormula K N)).imp
          (((HyModalFormula.at i (.bot : HyModalFormula K N)).imp
              (HyModalFormula.at i (HyModalFormula.top : HyModalFormula K N).neg)).imp
            ((HyModalFormula.at i (.bot : HyModalFormula K N)).imp .bot)))) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
        HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_at]
      cases v (HyModalFormula.at i (.top : HyModalFormula K N)) <;>
        cases v (HyModalFormula.at i (HyModalFormula.top : HyModalFormula K N).neg) <;>
        cases v (HyModalFormula.at i (.bot : HyModalFormula K N)) <;> rfl
  exact .mp (.mp (.mp step hNeg) hTop) h1

private lemma hyS4_at_imp_imp_at {K : Type u} {N : Type v} (w : N) (α β : HyModalFormula K N) :
    HyS4Derives (((HyModalFormula.at w α).imp (HyModalFormula.at w β)).imp
      (HyModalFormula.at w (α.imp β))) := by
  have hAtNeg : HyS4Derives ((HyModalFormula.at w α).neg.imp (HyModalFormula.at w α.neg)) :=
    HyS4ExtDerives.iff_right (hyS4_at_neg_iff w α)
  have h1 : HyS4Derives ((HyModalFormula.at w α).neg.imp (HyModalFormula.at w (α.imp β))) :=
    HyS4ExtDerives.imp_trans hAtNeg
      (HyS4ExtDerives.at_imp w (HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg]
        cases (HyS4ExtDerives.toPropForm α).eval v <;>
          cases (HyS4ExtDerives.toPropForm β).eval v <;> rfl))
  have h2 : HyS4Derives ((HyModalFormula.at w β).imp (HyModalFormula.at w (α.imp β))) :=
    HyS4ExtDerives.at_imp w (HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp]
      cases (HyS4ExtDerives.toPropForm α).eval v <;>
        cases (HyS4ExtDerives.toPropForm β).eval v <;> rfl)
  have step : HyS4Derives
      (((HyModalFormula.at w α).neg.imp (HyModalFormula.at w (α.imp β))).imp
        (((HyModalFormula.at w β).imp (HyModalFormula.at w (α.imp β))).imp
          (((HyModalFormula.at w α).imp (HyModalFormula.at w β)).imp
            (HyModalFormula.at w (α.imp β))))) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
        HyS4ExtDerives.eval_toPropForm_at]
      cases v (HyModalFormula.at w α) <;> cases v (HyModalFormula.at w β) <;>
        cases v (HyModalFormula.at w (α.imp β)) <;> rfl
  exact .mp (.mp step h1) h2

private lemma hyS4_at_conj_to_at {K : Type u} {N : Type v} {c : N} {A B : HyModalFormula K N}
    (h : HyS4Derives ((A.and B).imp .bot)) :
    HyS4Derives (((HyModalFormula.at c A).and (HyModalFormula.at c B)).imp .bot) := by
  have hAt : HyS4Derives (HyModalFormula.at c ((A.and B).imp .bot)) := .genAt c h
  have hImp := HyS4ExtDerives.mp (.axAtK c (A.and B) .bot) hAt
  have hAnd := HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_and_intro c A B) hImp
  exact HyS4ExtDerives.imp_trans hAnd (hyS4_at_bot_imp c)

private lemma hyS4_at_box_dia_nom_imp {K : Type u} {N : Type v} (i j : N)
    (α : HyModalFormula K N) :
    HyS4Derives
      (((HyModalFormula.at i α.box).and (HyModalFormula.at i (.dia (.nom j)))).imp
        (HyModalFormula.at j α)) := by
  have hAgree : HyS4Derives ((HyModalFormula.nom j).imp (α.imp (HyModalFormula.at j α))) := by
    have step : HyS4Derives
        (((HyModalFormula.nom j).imp (α.iff (HyModalFormula.at j α))).imp
          ((HyModalFormula.nom j).imp (α.imp (HyModalFormula.at j α)))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
          HyS4ExtDerives.eval_toPropForm_nom, HyS4ExtDerives.eval_toPropForm_at]
        cases v (HyModalFormula.nom j) <;> cases (HyS4ExtDerives.toPropForm α).eval v <;>
          cases v (HyModalFormula.at j α) <;> rfl
    exact .mp step (.axNomAgree j α)
  have h1 : HyS4Derives
      (α.imp ((HyModalFormula.at j α).neg.imp (HyModalFormula.nom j).neg)) := by
    have step : HyS4Derives
        (((HyModalFormula.nom j).imp (α.imp (HyModalFormula.at j α))).imp
          (α.imp ((HyModalFormula.at j α).neg.imp (HyModalFormula.nom j).neg))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
          HyS4ExtDerives.eval_toPropForm_nom, HyS4ExtDerives.eval_toPropForm_at]
        cases v (HyModalFormula.nom j) <;> cases (HyS4ExtDerives.toPropForm α).eval v <;>
          cases v (HyModalFormula.at j α) <;> rfl
    exact .mp step hAgree
  have h2 : HyS4Derives
      (α.box.imp ((HyModalFormula.at j α).neg.box.imp (HyModalFormula.nom j).neg.box)) :=
    HyS4ExtDerives.imp_trans (HyS4ExtDerives.box_imp h1)
      (.axK (HyModalFormula.at j α).neg (HyModalFormula.nom j).neg)
  have hDia : HyS4Derives
      (α.box.imp ((HyModalFormula.nom j).dia.imp (HyModalFormula.at j α).dia)) := by
    have step : HyS4Derives
        ((α.box.imp ((HyModalFormula.at j α).neg.box.imp (HyModalFormula.nom j).neg.box)).imp
          ((((HyModalFormula.nom j).dia).imp (HyModalFormula.nom j).neg.box.neg).imp
            (((HyModalFormula.at j α).neg.box.neg.imp (HyModalFormula.at j α).dia).imp
              (α.box.imp ((HyModalFormula.nom j).dia.imp (HyModalFormula.at j α).dia))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
          HyS4ExtDerives.eval_toPropForm_box, HyS4ExtDerives.eval_toPropForm_dia]
        cases v α.box <;> cases v (HyModalFormula.at j α).neg.box <;>
          cases v (HyModalFormula.nom j).neg.box <;> cases v (HyModalFormula.nom j).dia <;>
          cases v (HyModalFormula.at j α).dia <;> rfl
    exact .mp (.mp (.mp step h2) (.axDia_mp (.nom j))) (.axDia_mpr (HyModalFormula.at j α))
  have hAt : HyS4Derives ((HyModalFormula.at i α.box).imp
      ((HyModalFormula.at i (.dia (.nom j))).imp
        (HyModalFormula.at i (HyModalFormula.at j α).dia))) :=
    HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_imp i hDia)
      (.axAtK i (.dia (.nom j)) (HyModalFormula.at j α).dia)
  have hStep : HyS4Derives
      ((HyModalFormula.at i (HyModalFormula.at j α).dia).imp (HyModalFormula.at j α)) :=
    HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_imp i (.axDiaAt j α))
      (HyS4ExtDerives.iff_left (.axAtIdemp i j α))
  have step : HyS4Derives
      ((((HyModalFormula.at i α.box).and (HyModalFormula.at i (.dia (.nom j)))).imp
          (HyModalFormula.at i (HyModalFormula.at j α).dia)).imp
        (((HyModalFormula.at i (HyModalFormula.at j α).dia).imp (HyModalFormula.at j α)).imp
          (((HyModalFormula.at i α.box).and (HyModalFormula.at i (.dia (.nom j)))).imp
            (HyModalFormula.at j α)))) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
        HyS4ExtDerives.eval_toPropForm_at]
      cases v (HyModalFormula.at i α.box) <;>
        cases v (HyModalFormula.at i (.dia (.nom j))) <;>
        cases v (HyModalFormula.at i (HyModalFormula.at j α).dia) <;>
        cases v (HyModalFormula.at j α) <;> rfl
  exact .mp (.mp step (HyS4ExtDerives.uncurry hAt)) hStep

private def IsRigid {K : Type u} {N : Type v} : HyModalFormula K N → Prop
  | .top | .bot | .at _ _ => True
  | .neg φ => IsRigid φ
  | .and φ ψ | .or φ ψ => IsRigid φ ∧ IsRigid ψ
  | _ => False

private lemma isRigid_iff_at {K : Type u} {N : Type v} (w : N) {B : HyModalFormula K N}
    (hB : IsRigid B) : HyS4Derives (B.iff (.at w B)) := by
  induction B with
  | var _ | nom _ | box _ | dia _ => exact False.elim hB
  | top =>
    have hT : HyS4Derives (HyModalFormula.at w (.top : HyModalFormula K N)) :=
      .genAt w (.cpc .top_intro)
    have step : HyS4Derives
        ((HyModalFormula.at w (.top : HyModalFormula K N)).imp
          ((HyModalFormula.top : HyModalFormula K N).iff (HyModalFormula.at w .top))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
          HyS4ExtDerives.eval_toPropForm_top, HyS4ExtDerives.eval_toPropForm_at]
        cases v (HyModalFormula.at w .top) <;> rfl
    exact .mp step hT
  | bot => exact HyS4ExtDerives.iff_intro (.cpc (.bot_elim _)) (hyS4_at_bot_imp w)
  | neg φ ih =>
    exact HyS4ExtDerives.iff_trans (HyS4ExtDerives.neg_iff_cong (ih hB))
      (HyS4ExtDerives.iff_symm (hyS4_at_neg_iff w φ))
  | and φ ψ ih1 ih2 =>
    have h1 := ih1 hB.1
    have h2 := ih2 hB.2
    have hFw : HyS4Derives ((φ.and ψ).imp (.at w (φ.and ψ))) := by
      have step : HyS4Derives
          (((φ.iff (.at w φ)).and (ψ.iff (.at w ψ))).imp
            ((((HyModalFormula.at w φ).and (.at w ψ)).imp (.at w (φ.and ψ))).imp
              ((φ.and ψ).imp (.at w (φ.and ψ))))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
            HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_at]
          cases (HyS4ExtDerives.toPropForm φ).eval v <;>
            cases (HyS4ExtDerives.toPropForm ψ).eval v <;>
            cases v (HyModalFormula.at w φ) <;> cases v (HyModalFormula.at w ψ) <;>
            cases v (HyModalFormula.at w (φ.and ψ)) <;> rfl
      exact .mp (.mp step (.mp (.mp (.cpc (.and_intro _ _)) h1) h2))
        (HyS4ExtDerives.at_and_intro w φ ψ)
    have hBw : HyS4Derives ((HyModalFormula.at w (φ.and ψ)).imp (φ.and ψ)) :=
      HyS4ExtDerives.imp_and
        (HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_imp w (.cpc (.and_left φ ψ)))
          (HyS4ExtDerives.iff_right h1))
        (HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_imp w (.cpc (.and_right φ ψ)))
          (HyS4ExtDerives.iff_right h2))
    exact HyS4ExtDerives.iff_intro hFw hBw
  | or φ ψ ih1 ih2 =>
    have h1 := ih1 hB.1
    have h2 := ih2 hB.2
    have hFw : HyS4Derives ((φ.or ψ).imp (.at w (φ.or ψ))) := by
      have hL := HyS4ExtDerives.imp_trans (HyS4ExtDerives.iff_left h1)
        (HyS4ExtDerives.at_imp w (.cpc (.or_left φ ψ)))
      have hR := HyS4ExtDerives.imp_trans (HyS4ExtDerives.iff_left h2)
        (HyS4ExtDerives.at_imp w (.cpc (.or_right φ ψ)))
      have step : HyS4Derives
          ((φ.imp (HyModalFormula.at w (φ.or ψ))).imp ((ψ.imp (HyModalFormula.at w (φ.or ψ))).imp
            ((φ.or ψ).imp (HyModalFormula.at w (φ.or ψ))))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_or,
            HyS4ExtDerives.eval_toPropForm_at]
          cases (HyS4ExtDerives.toPropForm φ).eval v <;>
            cases (HyS4ExtDerives.toPropForm ψ).eval v <;>
            cases v (HyModalFormula.at w (φ.or ψ)) <;> rfl
      exact .mp (.mp step hL) hR
    have hBw : HyS4Derives ((HyModalFormula.at w (φ.or ψ)).imp (φ.or ψ)) := by
      have hImpNeg : HyS4Derives
          ((HyModalFormula.at w (φ.or ψ)).imp (.at w (φ.neg.and ψ.neg).neg)) :=
        HyS4ExtDerives.at_imp w (HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_or,
            HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_and]
          cases (HyS4ExtDerives.toPropForm φ).eval v <;>
            cases (HyS4ExtDerives.toPropForm ψ).eval v <;> rfl)
      have hFlip := HyS4ExtDerives.iff_left (hyS4_at_neg_iff w (φ.neg.and ψ.neg))
      have hInto : HyS4Derives
          ((φ.neg.and ψ.neg).imp (HyModalFormula.at w (φ.neg.and ψ.neg))) :=
        HyS4ExtDerives.imp_trans
          (HyS4ExtDerives.imp_and
            (HyS4ExtDerives.imp_trans (.cpc (.and_left φ.neg ψ.neg))
              (HyS4ExtDerives.imp_trans (HyS4ExtDerives.iff_left (HyS4ExtDerives.neg_iff_cong h1))
                (HyS4ExtDerives.iff_right (hyS4_at_neg_iff w φ))))
            (HyS4ExtDerives.imp_trans (.cpc (.and_right φ.neg ψ.neg))
              (HyS4ExtDerives.imp_trans (HyS4ExtDerives.iff_left (HyS4ExtDerives.neg_iff_cong h2))
                (HyS4ExtDerives.iff_right (hyS4_at_neg_iff w ψ)))))
          (HyS4ExtDerives.at_and_intro w φ.neg ψ.neg)
      have step : HyS4Derives
          (((φ.neg.and ψ.neg).imp (HyModalFormula.at w (φ.neg.and ψ.neg))).imp
            ((HyModalFormula.at w (φ.neg.and ψ.neg)).neg.imp (φ.neg.and ψ.neg).neg)) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
            HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_at]
          cases (HyS4ExtDerives.toPropForm φ).eval v <;>
            cases (HyS4ExtDerives.toPropForm ψ).eval v <;>
            cases v (HyModalFormula.at w (φ.neg.and ψ.neg)) <;> rfl
      have hAtNeg := HyS4ExtDerives.imp_trans hImpNeg
        (HyS4ExtDerives.imp_trans hFlip (.mp step hInto))
      exact HyS4ExtDerives.imp_trans hAtNeg (HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
          HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_or]
        cases (HyS4ExtDerives.toPropForm φ).eval v <;>
          cases (HyS4ExtDerives.toPropForm ψ).eval v <;> rfl)
    exact HyS4ExtDerives.iff_intro hFw hBw
  | «at» j φ => exact HyS4ExtDerives.iff_symm (.axAtIdemp w j φ)

private lemma hyS4_witness_peel {K : Type u} {N : Type v} {i w : N}
    {B α : HyModalFormula K N} (hne : w ≠ i) (hB_rig : IsRigid B)
    (hB_nom : ¬ B.OccursNom w) (hα_nom : ¬ α.OccursNom w)
    (h : HyS4Derives
      ((B.and ((HyModalFormula.at i (.dia (.nom w))).and (.at w α))).imp .bot)) :
    HyS4Derives ((B.and (.at i α.dia)).imp .bot) := by
  have hRigW := isRigid_iff_at w hB_rig
  have hAtNegW : HyS4Derives ((HyModalFormula.at w B).neg.imp (.at w B.neg)) :=
    HyS4ExtDerives.iff_right (hyS4_at_neg_iff w B)
  have hImp1 : HyS4Derives
      ((HyModalFormula.at i (.dia (.nom w))).imp
        ((HyModalFormula.at w α).imp (HyModalFormula.at w B.neg))) := by
    have step : HyS4Derives
        ((B.iff (HyModalFormula.at w B)).imp
          (((HyModalFormula.at w B).neg.imp (HyModalFormula.at w B.neg)).imp
            (((B.and ((HyModalFormula.at i (.dia (.nom w))).and
                (HyModalFormula.at w α))).imp .bot).imp
              ((HyModalFormula.at i (.dia (.nom w))).imp
                ((HyModalFormula.at w α).imp (HyModalFormula.at w B.neg)))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
          HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_neg,
          HyS4ExtDerives.eval_toPropForm_bot, HyS4ExtDerives.eval_toPropForm_at]
        cases (HyS4ExtDerives.toPropForm B).eval v <;> cases v (HyModalFormula.at w B) <;>
          cases v (HyModalFormula.at w B.neg) <;>
          cases v (HyModalFormula.at i (.dia (.nom w))) <;>
          cases v (HyModalFormula.at w α) <;> rfl
    exact .mp (.mp (.mp step hRigW) hAtNegW) h
  have hImp2 : HyS4Derives
      ((HyModalFormula.at i (.dia (.nom w))).imp (.at w (α.imp B.neg))) :=
    HyS4ExtDerives.imp_trans hImp1 (hyS4_at_imp_imp_at w α B.neg)
  have hBox : HyS4Derives (.at i (α.imp B.neg).box) :=
    .boundedGen hne (by simp [hα_nom, hB_nom]) hImp2
  have hK : HyS4Derives ((α.imp B.neg).box.imp (α.dia.imp B.neg.dia)) := by
    have hContra : HyS4Derives ((α.imp B.neg).imp (B.neg.neg.imp α.neg)) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg]
        cases (HyS4ExtDerives.toPropForm α).eval v <;>
          cases (HyS4ExtDerives.toPropForm B).eval v <;> rfl
    have hBox2 := HyS4ExtDerives.imp_trans (HyS4ExtDerives.box_imp hContra)
      (.axK B.neg.neg α.neg)
    have step : HyS4Derives
        (((α.imp B.neg).box.imp (B.neg.neg.box.imp α.neg.box)).imp
          ((α.dia.imp α.neg.box.neg).imp
            ((B.neg.neg.box.neg.imp B.neg.dia).imp
              ((α.imp B.neg).box.imp (α.dia.imp B.neg.dia))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
          HyS4ExtDerives.eval_toPropForm_box, HyS4ExtDerives.eval_toPropForm_dia]
        cases v (α.imp B.neg).box <;> cases v B.neg.neg.box <;>
          cases v α.neg.box <;> cases v α.dia <;> cases v B.neg.dia <;> rfl
    exact .mp (.mp (.mp step hBox2) (.axDia_mp α)) (.axDia_mpr B.neg)
  have hAtDia : HyS4Derives ((HyModalFormula.at i α.dia).imp (.at i B.neg.dia)) :=
    .mp (.axAtK i α.dia B.neg.dia) (.mp (HyS4ExtDerives.at_imp i hK) hBox)
  have hRigI := isRigid_iff_at i hB_rig
  have hDiaBneg : HyS4Derives (B.neg.dia.imp (.at i B.neg)) :=
    HyS4ExtDerives.imp_trans
      (HyS4ExtDerives.dia_imp (HyS4ExtDerives.iff_left (HyS4ExtDerives.neg_iff_cong hRigI)))
      (HyS4ExtDerives.imp_trans
        (HyS4ExtDerives.dia_imp (HyS4ExtDerives.iff_right (hyS4_at_neg_iff i B)))
        (.axDiaAt i B.neg))
  have hAtNegI := HyS4ExtDerives.axAtNeg (Ax := (∅ : Set (HyModalFormula K N))) i B
  have step : HyS4Derives
      ((B.iff (.at i B)).imp
        ((((HyModalFormula.at i B).iff (HyModalFormula.at i B.neg).neg).imp
          (((HyModalFormula.at i (.at i B.neg)).imp (.at i B.neg)).imp
            (((HyModalFormula.at i α.dia).imp (.at i B.neg.dia)).imp
              (((HyModalFormula.at i B.neg.dia).imp (.at i B.neg)).imp
                ((B.and (.at i α.dia)).imp .bot))))))) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
        HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_neg,
        HyS4ExtDerives.eval_toPropForm_bot, HyS4ExtDerives.eval_toPropForm_at]
      cases (HyS4ExtDerives.toPropForm B).eval v <;> cases v (HyModalFormula.at i B) <;>
        cases v (HyModalFormula.at i B.neg) <;>
        cases v (HyModalFormula.at i (.at i B.neg)) <;>
        cases v (HyModalFormula.at i α.dia) <;>
        cases v (HyModalFormula.at i B.neg.dia) <;> rfl
  exact .mp (.mp (.mp (.mp (.mp step hRigI) hAtNegI)
    (HyS4ExtDerives.iff_left (.axAtIdemp i i B.neg))) hAtDia)
    (HyS4ExtDerives.imp_trans (HyS4ExtDerives.at_imp i hDiaBneg)
      (HyS4ExtDerives.iff_left (.axAtIdemp i i B.neg)))

private def witnessConj {K : Type u} {N : Type v} {n : ℕ} :
    List (HenkinStage K N n × HyModalFormula K (HenkinStage K N n)) →
      HyModalFormula K (HenkinStage K N (n + 1))
  | [] => .top
  | p :: tl =>
    ((HyModalFormula.at (stageInl p.1) (.dia (.nom (stageInr p)))).and
      (.at (stageInr p) (p.2.mapNom stageInl))).and (witnessConj tl)

private lemma isRigid_witnessConj {K : Type u} {N : Type v} {n : ℕ}
    (F : List (HenkinStage K N n × HyModalFormula K (HenkinStage K N n))) :
    IsRigid (witnessConj F) := by
  induction F with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨trivial, trivial⟩, ih⟩

private lemma occursNom_witnessConj {K : Type u} {N : Type v} {n : ℕ}
    {F : List (HenkinStage K N n × HyModalFormula K (HenkinStage K N n))}
    {p : HenkinStage K N n × HyModalFormula K (HenkinStage K N n)}
    (h : (witnessConj F).OccursNom (stageInr p)) : p ∈ F := by
  induction F with
  | nil => exact False.elim h
  | cons q tl ih =>
    simp only [witnessConj, HyModalFormula.occursNom_and, HyModalFormula.occursNom_at,
      HyModalFormula.occursNom_dia, HyModalFormula.occursNom_nom] at h
    rcases h with ((h1 | h2) | (h3 | h4)) | htl
    · exact absurd h1 (stageInl_ne_stageInr q.1 p).symm
    · rw [stageInr_inj h2.symm]; exact List.mem_cons_self
    · rw [stageInr_inj h3.symm]; exact List.mem_cons_self
    · rw [HyModalFormula.occursNom_mapNom] at h4
      obtain ⟨x, _, hEq⟩ := h4
      exact absurd hEq (stageInl_ne_stageInr x p)
    · exact List.mem_cons_of_mem q (ih htl)

private lemma witnessConj_imp_mem {K : Type u} {N : Type v} {n : ℕ}
    {F : List (HenkinStage K N n × HyModalFormula K (HenkinStage K N n))}
    {p : HenkinStage K N n × HyModalFormula K (HenkinStage K N n)} (hp : p ∈ F) :
    HyS4Derives ((witnessConj F).imp
      ((HyModalFormula.at (stageInl p.1) (.dia (.nom (stageInr p)))).and
        (.at (stageInr p) (p.2.mapNom stageInl)))) := by
  induction F with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · exact .cpc (.and_left _ _)
    · exact HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) (ih htl)

private lemma witnessConj_imp_of_subset {K : Type u} {N : Type v} {n : ℕ}
    {F₁ F₂ : List (HenkinStage K N n × HyModalFormula K (HenkinStage K N n))}
    (hsub : ∀ p ∈ F₁, p ∈ F₂) :
    HyS4Derives ((witnessConj F₂).imp (witnessConj F₁)) := by
  induction F₁ with
  | nil => exact HyS4ExtDerives.of_propTaut fun _ ↦ by simp [witnessConj]
  | cons p tl ih =>
    exact HyS4ExtDerives.imp_and (witnessConj_imp_mem (hsub p List.mem_cons_self))
      (ih fun q hq ↦ hsub q (List.mem_cons_of_mem p hq))

private lemma witnessConj_peel_induction {K : Type u} {N : Type v} [Infinite N] {n : ℕ}
    {Δ : Set (HyModalFormula K (HenkinStage K N n))} (hΔ : HyS4Derives.IsMCS Δ)
    {c₀ : HenkinStage K N n} (hc₀ : HyModalFormula.nom c₀ ∈ Δ)
    (F : List (HenkinStage K N n × HyModalFormula K (HenkinStage K N n)))
    (hF_nodup : F.Nodup)
    (hF_mem : ∀ p ∈ F, HyModalFormula.at p.1 p.2.dia ∈ Δ)
    (C : HyModalFormula K (HenkinStage K N n)) (hC : C ∈ Δ)
    (hbot : HyS4Derives (((HyModalFormula.at (stageInl c₀) (C.mapNom stageInl)).and
      (witnessConj F)).imp .bot)) : False := by
  induction F generalizing C with
  | nil =>
    have hSimp : HyS4Derives
        ((HyModalFormula.at (stageInl c₀) (C.mapNom stageInl)).imp .bot) :=
      HyS4ExtDerives.imp_trans
        (HyS4ExtDerives.imp_and (HyS4ExtDerives.id _)
          (HyS4ExtDerives.of_propTaut fun _ ↦ by simp [witnessConj])) hbot
    let _ := henkinStage_infinite (K := K) (N := N) n
    have hElim := HyS4Derives.mapNom_elim hSimp (stageCollapse c₀)
    have hCeq : (C.mapNom stageInl).mapNom (stageCollapse c₀) = C := by
      rw [← HyModalFormula.mapNom_comp, stageCollapse_comp_stageInl, HyModalFormula.mapNom_id]
    have hFinal : HyS4Derives ((HyModalFormula.at c₀ C).imp .bot) := by
      simpa [stageCollapse_stageInl, hCeq] using hElim
    have hAgree : HyS4Derives ((HyModalFormula.nom c₀).imp (C.imp (HyModalFormula.at c₀ C))) := by
      have step : HyS4Derives
          (((HyModalFormula.nom c₀).imp (C.iff (HyModalFormula.at c₀ C))).imp
            ((HyModalFormula.nom c₀).imp (C.imp (HyModalFormula.at c₀ C)))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
            HyS4ExtDerives.eval_toPropForm_nom, HyS4ExtDerives.eval_toPropForm_at]
          cases v (HyModalFormula.nom c₀) <;> cases (HyS4ExtDerives.toPropForm C).eval v <;>
            cases v (HyModalFormula.at c₀ C) <;> rfl
      exact .mp step (.axNomAgree c₀ C)
    have hAtC : HyModalFormula.at c₀ C ∈ Δ :=
      hΔ.mp_derives (HyS4ExtDerives.uncurry hAgree) ((hΔ.and_mem_iff _ _).mpr ⟨hc₀, hC⟩)
    exact hΔ.1 ⟨[HyModalFormula.at c₀ C], by simp [hAtC],
      HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) hFinal⟩
  | cons p tl ih =>
    rcases p with ⟨i, α⟩
    rw [List.nodup_cons] at hF_nodup
    let B : HyModalFormula K (HenkinStage K N (n + 1)) :=
      (HyModalFormula.at (stageInl c₀) (C.mapNom stageInl)).and (witnessConj tl)
    have hB_rig : IsRigid B := ⟨trivial, isRigid_witnessConj tl⟩
    have hB_nom : ¬ B.OccursNom (stageInr (i, α)) := by
      simp only [B, HyModalFormula.occursNom_and, HyModalFormula.occursNom_at,
        HyModalFormula.occursNom_mapNom, not_or]
      refine ⟨⟨(stageInl_ne_stageInr c₀ (i, α)).symm,
          fun ⟨x, _, hEq⟩ ↦ stageInl_ne_stageInr x (i, α) hEq⟩,
        fun hocc ↦ hF_nodup.1 (occursNom_witnessConj hocc)⟩
    have hα_nom : ¬ (α.mapNom stageInl).OccursNom (stageInr (i, α)) := by
      rw [HyModalFormula.occursNom_mapNom]
      rintro ⟨x, _, hEq⟩
      exact stageInl_ne_stageInr x (i, α) hEq
    have hReassoc : HyS4Derives
        ((B.and ((HyModalFormula.at (stageInl i) (.dia (.nom (stageInr (i, α))))).and
          (.at (stageInr (i, α)) (α.mapNom stageInl)))).imp .bot) := by
      have step : HyS4Derives
          (((((HyModalFormula.at (stageInl c₀) (C.mapNom stageInl)).and
              (((HyModalFormula.at (stageInl i) (.dia (.nom (stageInr (i, α))))).and
                (.at (stageInr (i, α)) (α.mapNom stageInl))).and (witnessConj tl)))).imp .bot).imp
            ((B.and ((HyModalFormula.at (stageInl i) (.dia (.nom (stageInr (i, α))))).and
              (.at (stageInr (i, α)) (α.mapNom stageInl)))).imp .bot)) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [B, HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
            HyS4ExtDerives.eval_toPropForm_bot, HyS4ExtDerives.eval_toPropForm_at]
          cases v (HyModalFormula.at (stageInl c₀) (C.mapNom stageInl)) <;>
            cases (HyS4ExtDerives.toPropForm (witnessConj tl)).eval v <;>
            cases v (HyModalFormula.at (stageInl i) (.dia (.nom (stageInr (i, α))))) <;>
            cases v (HyModalFormula.at (stageInr (i, α)) (α.mapNom stageInl)) <;> rfl
      exact .mp step hbot
    have hPeel := hyS4_witness_peel (stageInl_ne_stageInr i (i, α)).symm hB_rig hB_nom hα_nom
      hReassoc
    let C' : HyModalFormula K (HenkinStage K N n) := C.and (.at i α.dia)
    have hC' : C' ∈ Δ := (hΔ.and_mem_iff _ _).mpr ⟨hC, hF_mem (i, α) List.mem_cons_self⟩
    have hC'_to_B : HyS4Derives
        (((HyModalFormula.at (stageInl c₀) (C'.mapNom stageInl)).and (witnessConj tl)).imp
          (B.and (.at (stageInl i) (α.mapNom stageInl).dia))) := by
      have hL : HyS4Derives
          (((HyModalFormula.at (stageInl c₀) (C'.mapNom stageInl)).and (witnessConj tl)).imp
            (HyModalFormula.at (stageInl c₀) (C.mapNom stageInl))) :=
        HyS4ExtDerives.imp_trans (.cpc (.and_left _ _))
          (HyS4ExtDerives.at_imp (stageInl c₀) (.cpc (.and_left _ _)))
      have hM : HyS4Derives
          (((HyModalFormula.at (stageInl c₀) (C'.mapNom stageInl)).and (witnessConj tl)).imp
            (witnessConj tl)) := .cpc (.and_right _ _)
      have hR : HyS4Derives
          (((HyModalFormula.at (stageInl c₀) (C'.mapNom stageInl)).and (witnessConj tl)).imp
            (HyModalFormula.at (stageInl i) (α.mapNom stageInl).dia)) :=
        HyS4ExtDerives.imp_trans (.cpc (.and_left _ _))
          (HyS4ExtDerives.imp_trans
            (HyS4ExtDerives.at_imp (stageInl c₀) (.cpc (.and_right _ _)))
            (HyS4ExtDerives.iff_left
              (.axAtIdemp (stageInl c₀) (stageInl i) (α.mapNom stageInl).dia)))
      exact HyS4ExtDerives.imp_and (HyS4ExtDerives.imp_and hL hM) hR
    exact ih hF_nodup.2 (fun q hq ↦ hF_mem q (List.mem_cons_of_mem _ hq)) C' hC'
      (HyS4ExtDerives.imp_trans hC'_to_B hPeel)

private def WitnessSet {K : Type u} {N : Type v} (n : ℕ)
    (Δn : Set (HyModalFormula K (HenkinStage K N n))) :
    Set (HyModalFormula K (HenkinStage K N (n + 1))) :=
  (HyModalFormula.mapNom stageInl '' Δn) ∪
    ⋃ (p : {p : HenkinStage K N n × HyModalFormula K (HenkinStage K N n) //
        HyModalFormula.at p.1 p.2.dia ∈ Δn}),
      { HyModalFormula.at (stageInl p.1.1) (.dia (.nom (stageInr p.1))),
        HyModalFormula.at (stageInr p.1) (p.1.2.mapNom stageInl) }

private lemma list_mem_witnessSet_split {K : Type u} {N : Type v} {n : ℕ}
    {Δn : Set (HyModalFormula K (HenkinStage K N n))}
    (l : List (HyModalFormula K (HenkinStage K N (n + 1))))
    (hl : ∀ ψ ∈ l, ψ ∈ WitnessSet n Δn) :
    ∃ (lΔ : List (HyModalFormula K (HenkinStage K N n)))
      (F : List (HenkinStage K N n × HyModalFormula K (HenkinStage K N n))),
      (∀ δ ∈ lΔ, δ ∈ Δn) ∧
      (∀ p ∈ F, HyModalFormula.at p.1 p.2.dia ∈ Δn) ∧
      HyS4Derives ((((HyModalFormula.conjList lΔ).mapNom stageInl).and (witnessConj F)).imp
        (HyModalFormula.conjList l)) := by
  classical
  induction l with
  | nil =>
    exact ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h),
      HyS4ExtDerives.of_propTaut fun _ ↦ by simp⟩
  | cons ψ tl ih =>
    obtain ⟨lΔ, F, hlΔ, hF, hder⟩ := ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)
    rcases hl ψ List.mem_cons_self with ⟨δ, hδ, rfl⟩ | hW
    · refine ⟨δ :: lΔ, F,
        fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun h ↦ h ▸ hδ) (hlΔ γ), hF, ?_⟩
      have step : HyS4Derives
          (((((HyModalFormula.conjList lΔ).mapNom stageInl).and (witnessConj F)).imp
              (HyModalFormula.conjList tl)).imp
            ((((HyModalFormula.conjList (δ :: lΔ)).mapNom stageInl).and (witnessConj F)).imp
              (HyModalFormula.conjList (δ.mapNom stageInl :: tl)))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyModalFormula.conjList_cons, HyModalFormula.mapNom_and,
            HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and]
          cases (HyS4ExtDerives.toPropForm (δ.mapNom stageInl)).eval v <;>
            cases (HyS4ExtDerives.toPropForm ((HyModalFormula.conjList lΔ).mapNom stageInl)).eval
              v <;>
            cases (HyS4ExtDerives.toPropForm (witnessConj F)).eval v <;>
            cases (HyS4ExtDerives.toPropForm (HyModalFormula.conjList tl)).eval v <;> rfl
      exact .mp step hder
    · simp only [Set.mem_iUnion] at hW
      obtain ⟨⟨p, hpΔ⟩, hpEq⟩ := hW
      refine ⟨lΔ, p :: F, hlΔ,
        fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hpΔ) (hF q), ?_⟩
      have hψ : HyS4Derives
          ((((HyModalFormula.at (stageInl p.1) (.dia (.nom (stageInr p)))).and
              (.at (stageInr p) (p.2.mapNom stageInl)))).imp ψ) := by
        rcases hpEq with rfl | rfl
        · exact .cpc (.and_left _ _)
        · exact .cpc (.and_right _ _)
      have hHead : HyS4Derives
          ((((HyModalFormula.conjList lΔ).mapNom stageInl).and (witnessConj (p :: F))).imp ψ) :=
        HyS4ExtDerives.imp_trans
          (HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) (.cpc (.and_left _ _))) hψ
      have hTail : HyS4Derives
          ((((HyModalFormula.conjList lΔ).mapNom stageInl).and (witnessConj (p :: F))).imp
            (HyModalFormula.conjList tl)) :=
        HyS4ExtDerives.imp_trans
          (HyS4ExtDerives.imp_and (.cpc (.and_left _ _))
            (HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) (.cpc (.and_right _ _)))) hder
      exact HyS4ExtDerives.imp_and hHead hTail

private lemma consistent_witnessSet {K : Type u} {N : Type v} [Infinite N] {n : ℕ}
    {Δn : Set (HyModalFormula K (HenkinStage K N n))} (hΔ : HyS4Derives.IsMCS Δn)
    {c₀ : HenkinStage K N n} (hc₀ : HyModalFormula.nom c₀ ∈ Δn) :
    HyS4Derives.Consistent (WitnessSet n Δn) := by
  classical
  rintro ⟨l, hl, hbot⟩
  obtain ⟨lΔ, F, hlΔ, hF, hder⟩ := list_mem_witnessSet_split l hl
  have h1 : HyS4Derives
      ((((HyModalFormula.conjList lΔ).mapNom stageInl).and (witnessConj F.dedup)).imp .bot) := by
    have hsub := witnessConj_imp_of_subset (F₁ := F) (F₂ := F.dedup)
      fun p hp ↦ List.mem_dedup.mpr hp
    exact HyS4ExtDerives.imp_trans
      (HyS4ExtDerives.imp_and (.cpc (.and_left _ _))
        (HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) hsub))
      (HyS4ExtDerives.imp_trans hder hbot)
  have hAt := hyS4_at_conj_to_at (c := stageInl c₀) h1
  have hRig := HyS4ExtDerives.iff_left
    (isRigid_iff_at (stageInl c₀) (isRigid_witnessConj F.dedup))
  have hPrem : HyS4Derives
      (((HyModalFormula.at (stageInl c₀) ((HyModalFormula.conjList lΔ).mapNom stageInl)).and
        (witnessConj F.dedup)).imp .bot) :=
    HyS4ExtDerives.imp_trans
      (HyS4ExtDerives.imp_and (.cpc (.and_left _ _))
        (HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) hRig)) hAt
  have hC : HyModalFormula.conjList lΔ ∈ Δn := by
    clear hder hbot h1 hAt hPrem
    induction lΔ with
    | nil => exact hΔ.top_mem
    | cons ψ tl ih =>
      rw [HyModalFormula.conjList_cons]
      exact (hΔ.and_mem_iff _ _).mpr
        ⟨hlΔ ψ List.mem_cons_self, ih fun χ hχ ↦ hlΔ χ (List.mem_cons_of_mem ψ hχ)⟩
  exact witnessConj_peel_induction hΔ hc₀ F.dedup (List.nodup_dedup F)
    (fun p hp ↦ hF p (List.mem_dedup.mp hp)) _ hC hPrem

private structure HenkinState (K : Type u) (N : Type v) (n : ℕ) where
  set : Set (HyModalFormula K (HenkinStage K N n))
  mcs : HyS4Derives.IsMCS set
  hc0 : HyModalFormula.nom (embedStage (Nat.zero_le n) (Sum.inr PUnit.unit)) ∈ set

private noncomputable def henkinInit {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) :
    { s : HenkinState K N 0 //
        (HyModalFormula.at (Sum.inr PUnit.unit) (φ.mapNom (initInl (K := K)))).neg ∈ s.set } := by
  let c₀ : HenkinStage K N 0 := Sum.inr PUnit.unit
  let ψ : HyModalFormula K (HenkinStage K N 0) := φ.mapNom (initInl (K := K))
  let Γ₀ : Set (HyModalFormula K (HenkinStage K N 0)) :=
    { .nom c₀, (HyModalFormula.at c₀ ψ).neg }
  have hcon : HyS4Derives.Consistent Γ₀ := by
    rintro ⟨l, hl, hbot⟩
    have hImpL : HyS4Derives
        (((HyModalFormula.nom c₀).and (HyModalFormula.at c₀ ψ).neg).imp
          (HyModalFormula.conjList l)) := by
      clear hbot
      induction l with
      | nil => exact HyS4ExtDerives.of_propTaut fun _ ↦ by simp
      | cons χ tl ih =>
        have hχ : HyS4Derives
            (((HyModalFormula.nom c₀).and (HyModalFormula.at c₀ ψ).neg).imp χ) := by
          rcases hl χ List.mem_cons_self with rfl | rfl
          · exact .cpc (.and_left _ _)
          · exact .cpc (.and_right _ _)
        exact HyS4ExtDerives.imp_and hχ (ih fun γ hγ ↦ hl γ (List.mem_cons_of_mem χ hγ))
    have hAtBot := hyS4_at_conj_to_at (c := c₀) (HyS4ExtDerives.imp_trans hImpL hbot)
    have hSelf : HyS4Derives (K := K) (HyModalFormula.at c₀ (.nom c₀)) := .axAtSelf c₀
    have hRig := isRigid_iff_at c₀ (B := (HyModalFormula.at c₀ ψ).neg) trivial
    have hAtψ : HyS4Derives (HyModalFormula.at c₀ ψ) := by
      have step : HyS4Derives
          ((HyModalFormula.at c₀ (.nom c₀)).imp
            (((HyModalFormula.at c₀ ψ).neg.iff
                (HyModalFormula.at c₀ (HyModalFormula.at c₀ ψ).neg)).imp
              ((((HyModalFormula.at c₀ (.nom c₀)).and
                  (HyModalFormula.at c₀ (HyModalFormula.at c₀ ψ).neg)).imp .bot).imp
                (HyModalFormula.at c₀ ψ)))) :=
        HyS4ExtDerives.of_propTaut fun v ↦ by
          simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
            HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_neg,
            HyS4ExtDerives.eval_toPropForm_bot, HyS4ExtDerives.eval_toPropForm_at]
          cases v (HyModalFormula.at c₀ (.nom c₀)) <;> cases v (HyModalFormula.at c₀ ψ) <;>
            cases v (HyModalFormula.at c₀ (HyModalFormula.at c₀ ψ).neg) <;> rfl
      exact .mp (.mp (.mp step hSelf) hRig) hAtBot
    have hc₀_not : ¬ ψ.OccursNom c₀ := by
      rw [HyModalFormula.occursNom_mapNom]
      rintro ⟨_, _, hEq⟩
      simp [initInl, c₀] at hEq
    have hψ : HyS4Derives ψ := .name hc₀_not hAtψ
    have hφ : HyS4Derives φ := by
      have helim := HyS4Derives.mapNom_elim hψ (initCollapse (K := K) (Classical.arbitrary N))
      have heq : ψ.mapNom (initCollapse (K := K) (Classical.arbitrary N)) = φ := by
        dsimp only [ψ]
        rw [← HyModalFormula.mapNom_comp, initCollapse_comp_initInl, HyModalFormula.mapNom_id]
      rwa [heq] at helim
    exact hnot hφ
  let M := Classical.choose (HyS4Derives.lindenbaum hcon)
  have hM := Classical.choose_spec (HyS4Derives.lindenbaum hcon)
  have hc0_init : HyModalFormula.nom (embedStage (Nat.zero_le 0) (Sum.inr PUnit.unit)) ∈ M := by
    have hmem : HyModalFormula.nom c₀ ∈ M := hM.1 (Set.mem_insert _ _)
    have hEq := embedStage_self (K := K) (N := N) (Nat.zero_le 0) c₀
    exact hEq ▸ hmem
  exact ⟨⟨M, hM.2, hc0_init⟩, hM.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

private noncomputable def henkinStep {K : Type u} {N : Type v} [Infinite N] {n : ℕ}
    (s : HenkinState K N n) :
    { s' : HenkinState K N (n + 1) // WitnessSet n s.set ⊆ s'.set } := by
  have hcon := consistent_witnessSet s.mcs s.hc0
  let M := Classical.choose (HyS4Derives.lindenbaum hcon)
  have hM := Classical.choose_spec (HyS4Derives.lindenbaum hcon)
  have hc0' : HyModalFormula.nom (embedStage (Nat.zero_le (n + 1)) (Sum.inr PUnit.unit)) ∈ M := by
    have hsub : HyModalFormula.mapNom stageInl
        (HyModalFormula.nom (embedStage (Nat.zero_le n) (Sum.inr PUnit.unit))) ∈ M :=
      hM.1 (Or.inl ⟨_, s.hc0, rfl⟩)
    have hEq := embedStage_succ (K := K) (N := N) (Nat.zero_le n) (Sum.inr PUnit.unit)
    rwa [HyModalFormula.mapNom_nom, ← hEq] at hsub
  exact ⟨⟨M, hM.2, hc0'⟩, hM.1⟩

private noncomputable def henkinSeq {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) (n : ℕ) : HenkinState K N n :=
  Nat.rec (henkinInit hnot).1 (fun _ s ↦ (henkinStep s).1) n

private lemma henkinSeq_succ_subset {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) (n : ℕ) :
    WitnessSet n (henkinSeq hnot n).set ⊆ (henkinSeq hnot (n + 1)).set :=
  (henkinStep (henkinSeq hnot n)).2

private lemma henkinSeq_mapNom_inl_mem_iff {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) (n : ℕ)
    (ψ : HyModalFormula K (HenkinStage K N n)) :
    ψ.mapNom stageInl ∈ (henkinSeq hnot (n + 1)).set ↔ ψ ∈ (henkinSeq hnot n).set := by
  refine ⟨fun h ↦ ?_, fun h ↦ henkinSeq_succ_subset hnot n (Or.inl ⟨ψ, h, rfl⟩)⟩
  by_contra hnotMem
  have hneg : ψ.neg ∈ (henkinSeq hnot n).set :=
    ((henkinSeq hnot n).mcs.neg_mem_iff ψ).mpr hnotMem
  have hneg' : (ψ.mapNom stageInl).neg ∈ (henkinSeq hnot (n + 1)).set :=
    henkinSeq_succ_subset hnot n (Or.inl ⟨ψ.neg, hneg, rfl⟩)
  exact (((henkinSeq hnot (n + 1)).mcs.neg_mem_iff (ψ.mapNom stageInl)).mp hneg') h

private lemma henkinSeq_embed_mem_iff {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) {m n : ℕ} (h : m ≤ n)
    (ψ : HyModalFormula K (HenkinStage K N m)) :
    ψ.mapNom (embedStage h) ∈ (henkinSeq hnot n).set ↔ ψ ∈ (henkinSeq hnot m).set := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp h
    rw [show embedStage h = id from funext (embedStage_self h), HyModalFormula.mapNom_id]
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [show embedStage h = id from funext (embedStage_self h), HyModalFormula.mapNom_id]
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      have heq : ψ.mapNom (embedStage h) = (ψ.mapNom (embedStage hmn)).mapNom stageInl := by
        rw [← HyModalFormula.mapNom_comp]
        congr 1
        funext x
        exact embedStage_succ hmn x
      rw [heq, henkinSeq_mapNom_inl_mem_iff, ih hmn]

end HenkinWitnessTower

section CanonicalHenkinModel

private abbrev HenkinNom (K : Type u) (N : Type v) : Type (max u v) :=
  Σ n : ℕ, HenkinStage K N n

private def NomEquiv {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ)
    (p q : HenkinNom K N) : Prop :=
  HyModalFormula.at (embedStage (le_max_left p.1 q.1) p.2)
    (.nom (embedStage (le_max_right p.1 q.1) q.2)) ∈ (henkinSeq hnot (max p.1 q.1)).set

private lemma nomEquiv_iff_of_le {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ)
    {p q : HenkinNom K N} {k : ℕ} (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    NomEquiv hnot p q ↔
      HyModalFormula.at (embedStage hp p.2) (.nom (embedStage hq q.2)) ∈
        (henkinSeq hnot k).set := by
  have hm : max p.1 q.1 ≤ k := max_le hp hq
  rw [NomEquiv, ← henkinSeq_embed_mem_iff hnot hm]
  simp only [HyModalFormula.mapNom_at, HyModalFormula.mapNom_nom, embedStage_trans]

private lemma nomEquiv_refl {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) (p : HenkinNom K N) :
    NomEquiv hnot p p := by
  rw [nomEquiv_iff_of_le hnot (le_refl p.1) (le_refl p.1)]
  exact (henkinSeq hnot p.1).mcs.mem_of_derives (.axAtSelf _)

private lemma nomEquiv_symm {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) {p q : HenkinNom K N}
    (h : NomEquiv hnot p q) : NomEquiv hnot q p := by
  rw [nomEquiv_iff_of_le hnot (le_max_left p.1 q.1) (le_max_right p.1 q.1)] at h
  rw [nomEquiv_iff_of_le hnot (le_max_right p.1 q.1) (le_max_left p.1 q.1)]
  exact (henkinSeq hnot (max p.1 q.1)).mcs.mp_derives (HyS4ExtDerives.at_symm _ _) h

private lemma nomEquiv_trans {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) {p q r : HenkinNom K N}
    (hpq : NomEquiv hnot p q) (hqr : NomEquiv hnot q r) : NomEquiv hnot p r := by
  let k := max (max p.1 q.1) r.1
  have hp : p.1 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hq : q.1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr : r.1 ≤ k := le_max_right _ _
  rw [nomEquiv_iff_of_le hnot hp hq] at hpq
  rw [nomEquiv_iff_of_le hnot hq hr] at hqr
  rw [nomEquiv_iff_of_le hnot hp hr]
  exact (henkinSeq hnot k).mcs.mp_derives (HyS4ExtDerives.at_trans _ _ _)
    (((henkinSeq hnot k).mcs.and_mem_iff _ _).mpr ⟨hpq, hqr⟩)

private def nomSetoid {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) : Setoid (HenkinNom K N) where
  r := NomEquiv hnot
  iseqv := ⟨nomEquiv_refl hnot, nomEquiv_symm hnot, nomEquiv_trans hnot⟩

private abbrev HenkinWorld {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) : Type (max u v) :=
  Quotient (nomSetoid hnot)

private lemma canonRel_mem_iff_of_le {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ)
    {p q : HenkinNom K N} {k : ℕ} (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    HyModalFormula.at (embedStage (le_max_left p.1 q.1) p.2)
        (.dia (.nom (embedStage (le_max_right p.1 q.1) q.2))) ∈ (henkinSeq hnot (max p.1 q.1)).set ↔
      HyModalFormula.at (embedStage hp p.2) (.dia (.nom (embedStage hq q.2))) ∈
        (henkinSeq hnot k).set := by
  have hm : max p.1 q.1 ≤ k := max_le hp hq
  rw [← henkinSeq_embed_mem_iff hnot hm]
  simp only [HyModalFormula.mapNom_at, HyModalFormula.mapNom_dia, HyModalFormula.mapNom_nom,
    embedStage_trans]

private def henkinRel {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) :
    SetRel (HenkinWorld hnot) (HenkinWorld hnot) :=
  { pair | Quotient.lift₂ (fun p q ↦
      HyModalFormula.at (embedStage (le_max_left p.1 q.1) p.2)
        (.dia (.nom (embedStage (le_max_right p.1 q.1) q.2))) ∈
          (henkinSeq hnot (max p.1 q.1)).set)
    (fun p₁ q₁ p₂ q₂ hp hq ↦ by
      let k := max (max p₁.1 q₁.1) (max p₂.1 q₂.1)
      have hp₁ : p₁.1 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
      have hq₁ : q₁.1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
      have hp₂ : p₂.1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
      have hq₂ : q₂.1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
      rw [canonRel_mem_iff_of_le hnot hp₁ hq₁, canonRel_mem_iff_of_le hnot hp₂ hq₂]
      have hp' := (nomEquiv_iff_of_le hnot hp₁ hp₂).mp hp
      have hq' := (nomEquiv_iff_of_le hnot hq₁ hq₂).mp hq
      have hM := (henkinSeq hnot k).mcs
      refine propext ⟨fun hrel ↦ ?_, fun hrel ↦ ?_⟩
      · have h1 := hM.mp_derives (HyS4ExtDerives.at_trans _ _ _)
          ((hM.and_mem_iff _ _).mpr ⟨hM.mp_derives (HyS4ExtDerives.at_symm _ _) hp', hrel⟩)
        exact hM.mp_derives (hyS4_at_dia_of_at_nom_dia _ _ _)
          ((hM.and_mem_iff _ _).mpr ⟨hq', h1⟩)
      · have h1 := hM.mp_derives (HyS4ExtDerives.at_trans _ _ _)
          ((hM.and_mem_iff _ _).mpr ⟨hp', hrel⟩)
        exact hM.mp_derives (hyS4_at_dia_of_at_nom_dia _ _ _)
          ((hM.and_mem_iff _ _).mpr ⟨hM.mp_derives (HyS4ExtDerives.at_symm _ _) hq', h1⟩))
    pair.1 pair.2 }

private lemma henkinRel_isRefl {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) : (henkinRel hnot).IsRefl where
  refl x := by
    rcases Quotient.exists_rep x with ⟨p, rfl⟩
    change HyModalFormula.at (embedStage (le_max_left p.1 p.1) p.2)
      (.dia (.nom (embedStage (le_max_right p.1 p.1) p.2))) ∈ (henkinSeq hnot (max p.1 p.1)).set
    rw [canonRel_mem_iff_of_le hnot (le_refl p.1) (le_refl p.1)]
    exact (henkinSeq hnot p.1).mcs.mem_of_derives (.axReflNom _)

private lemma henkinRel_isTrans {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) : (henkinRel hnot).IsTrans where
  trans x y z hxy hyz := by
    rcases Quotient.exists_rep x with ⟨p, rfl⟩
    rcases Quotient.exists_rep y with ⟨q, rfl⟩
    rcases Quotient.exists_rep z with ⟨r, rfl⟩
    let k := max (max p.1 q.1) r.1
    have hp : p.1 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
    have hq : q.1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    have hr : r.1 ≤ k := le_max_right _ _
    change HyModalFormula.at (embedStage (le_max_left p.1 q.1) p.2)
      (.dia (.nom (embedStage (le_max_right p.1 q.1) q.2))) ∈ (henkinSeq hnot (max p.1 q.1)).set
      at hxy
    change HyModalFormula.at (embedStage (le_max_left q.1 r.1) q.2)
      (.dia (.nom (embedStage (le_max_right q.1 r.1) r.2))) ∈ (henkinSeq hnot (max q.1 r.1)).set
      at hyz
    change HyModalFormula.at (embedStage (le_max_left p.1 r.1) p.2)
      (.dia (.nom (embedStage (le_max_right p.1 r.1) r.2))) ∈ (henkinSeq hnot (max p.1 r.1)).set
    rw [canonRel_mem_iff_of_le hnot hp hq] at hxy
    rw [canonRel_mem_iff_of_le hnot hq hr] at hyz
    rw [canonRel_mem_iff_of_le hnot hp hr]
    exact (henkinSeq hnot k).mcs.mp_derives (.axTransNom _ _ _)
      (((henkinSeq hnot k).mcs.and_mem_iff _ _).mpr ⟨hxy, hyz⟩)

private def henkinVal {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) (v : K) : Set (HenkinWorld hnot) :=
  { x | Quotient.lift (fun p : HenkinNom K N ↦
      HyModalFormula.at p.2 (.var v) ∈ (henkinSeq hnot p.1).set)
    (fun p q hpq ↦ by
      let k := max p.1 q.1
      have hp : p.1 ≤ k := le_max_left p.1 q.1
      have hq : q.1 ≤ k := le_max_right p.1 q.1
      have hp_iff : HyModalFormula.at p.2 (.var v) ∈ (henkinSeq hnot p.1).set ↔
          HyModalFormula.at (embedStage hp p.2) (.var v) ∈ (henkinSeq hnot k).set := by
        simpa using (henkinSeq_embed_mem_iff hnot hp (HyModalFormula.at p.2 (.var v))).symm
      have hq_iff : HyModalFormula.at q.2 (.var v) ∈ (henkinSeq hnot q.1).set ↔
          HyModalFormula.at (embedStage hq q.2) (.var v) ∈ (henkinSeq hnot k).set := by
        simpa using (henkinSeq_embed_mem_iff hnot hq (HyModalFormula.at q.2 (.var v))).symm
      rw [hp_iff, hq_iff]
      have hM := (henkinSeq hnot k).mcs
      exact propext ⟨fun h ↦ hM.mp_derives (HyS4ExtDerives.at_trans _ _ _)
          ((hM.and_mem_iff _ _).mpr ⟨hM.mp_derives (HyS4ExtDerives.at_symm _ _) hpq, h⟩),
        fun h ↦ hM.mp_derives (HyS4ExtDerives.at_trans _ _ _)
          ((hM.and_mem_iff _ _).mpr ⟨hpq, h⟩)⟩) x }

private lemma quotient_mk_embed {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) {m k : ℕ} (h : m ≤ k)
    (x : HenkinStage K N m) :
    (⟦⟨k, embedStage h x⟩⟧ : HenkinWorld hnot) = ⟦⟨m, x⟩⟧ :=
  Quotient.sound (by
    change NomEquiv hnot ⟨k, embedStage h x⟩ ⟨m, x⟩
    rw [nomEquiv_iff_of_le hnot (le_refl k) h, embedStage_self]
    exact (henkinSeq hnot k).mcs.mem_of_derives (.axAtSelf _))

private def HyModalFormula.formulaSize {K : Type u} {N : Type v} : HyModalFormula K N → ℕ
  | .var _ | .nom _ | .top | .bot => 1
  | .and φ ψ | .or φ ψ => φ.formulaSize + ψ.formulaSize + 1
  | .neg φ | .box φ | .dia φ | .at _ φ => φ.formulaSize + 1

@[simp] private lemma formulaSize_mapNom {K : Type u} {N₁ : Type v} {N₂ : Type w}
    (g : N₁ → N₂) (φ : HyModalFormula K N₁) :
    (φ.mapNom g).formulaSize = φ.formulaSize := by
  induction φ with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [HyModalFormula.formulaSize, ih1, ih2]
  | neg _ ih | box _ ih | dia _ ih | «at» _ _ ih => simp [HyModalFormula.formulaSize, ih]


private lemma hyS4_at_or_iff {K : Type u} {N : Type v} (i : N)
    (φ ψ : HyModalFormula K N) :
    HyS4Derives
      ((HyModalFormula.at i (φ.or ψ)).iff
        ((HyModalFormula.at i φ).or (HyModalFormula.at i ψ))) := by
  have hFw : HyS4Derives
      ((HyModalFormula.at i (φ.or ψ)).imp
        ((HyModalFormula.at i φ).or (HyModalFormula.at i ψ))) := by
    have hImpNeg : HyS4Derives
        ((HyModalFormula.at i (φ.or ψ)).imp (HyModalFormula.at i (φ.neg.and ψ.neg).neg)) :=
      HyS4ExtDerives.at_imp i (HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_or,
          HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_and]
        cases (HyS4ExtDerives.toPropForm φ).eval v <;>
          cases (HyS4ExtDerives.toPropForm ψ).eval v <;> rfl)
    have hFlip := HyS4ExtDerives.iff_left (hyS4_at_neg_iff i (φ.neg.and ψ.neg))
    have hNegConj : HyS4Derives
        (((HyModalFormula.at i φ).neg.and (HyModalFormula.at i ψ).neg).imp
          (HyModalFormula.at i (φ.neg.and ψ.neg))) :=
      HyS4ExtDerives.imp_trans
        (HyS4ExtDerives.imp_and
          (HyS4ExtDerives.imp_trans (.cpc (.and_left _ _))
            (HyS4ExtDerives.iff_right (hyS4_at_neg_iff i φ)))
          (HyS4ExtDerives.imp_trans (.cpc (.and_right _ _))
            (HyS4ExtDerives.iff_right (hyS4_at_neg_iff i ψ))))
        (HyS4ExtDerives.at_and_intro i φ.neg ψ.neg)
    have step : HyS4Derives
        ((((HyModalFormula.at i φ).neg.and (HyModalFormula.at i ψ).neg).imp
            (HyModalFormula.at i (φ.neg.and ψ.neg))).imp
          (((HyModalFormula.at i (φ.neg.and ψ.neg)).neg).imp
            ((HyModalFormula.at i φ).or (HyModalFormula.at i ψ)))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
          HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_or,
          HyS4ExtDerives.eval_toPropForm_at]
        cases v (HyModalFormula.at i φ) <;> cases v (HyModalFormula.at i ψ) <;>
          cases v (HyModalFormula.at i (φ.neg.and ψ.neg)) <;> rfl
    exact HyS4ExtDerives.imp_trans hImpNeg
      (HyS4ExtDerives.imp_trans hFlip (.mp step hNegConj))
  have hBw : HyS4Derives
      (((HyModalFormula.at i φ).or (HyModalFormula.at i ψ)).imp
        (HyModalFormula.at i (φ.or ψ))) := by
    have hL := HyS4ExtDerives.at_imp (Ax := (∅ : Set (HyModalFormula K N))) i (.cpc (.or_left φ ψ))
    have hR := HyS4ExtDerives.at_imp (Ax := (∅ : Set (HyModalFormula K N))) i (.cpc (.or_right φ ψ))
    have step : HyS4Derives
        (((HyModalFormula.at i φ).imp (HyModalFormula.at i (φ.or ψ))).imp
          (((HyModalFormula.at i ψ).imp (HyModalFormula.at i (φ.or ψ))).imp
            (((HyModalFormula.at i φ).or (HyModalFormula.at i ψ)).imp
              (HyModalFormula.at i (φ.or ψ))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_or,
          HyS4ExtDerives.eval_toPropForm_at]
        cases v (HyModalFormula.at i φ) <;> cases v (HyModalFormula.at i ψ) <;>
          cases v (HyModalFormula.at i (φ.or ψ)) <;> rfl
    exact .mp (.mp step hL) hR
  exact HyS4ExtDerives.iff_intro hFw hBw

private lemma hyS4_not_box_imp_dia_neg {K : Type u} {N : Type v} (ψ : HyModalFormula K N) :
    HyS4Derives (ψ.box.neg.imp ψ.neg.dia) := by
  have h1 : HyS4Derives (ψ.box.iff ψ.neg.neg.box) :=
    HyS4ExtDerives.box_iff_cong (HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_iff, HyS4ExtDerives.eval_toPropForm_neg]
      cases (HyS4ExtDerives.toPropForm ψ).eval v <;> rfl)
  have h2 : HyS4Derives (ψ.neg.neg.box.neg.imp ψ.neg.dia) := .axDia_mpr ψ.neg
  have step : HyS4Derives
      ((ψ.box.iff ψ.neg.neg.box).imp
        ((ψ.neg.neg.box.neg.imp ψ.neg.dia).imp (ψ.box.neg.imp ψ.neg.dia))) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
        HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_box,
        HyS4ExtDerives.eval_toPropForm_dia]
      cases v ψ.box <;> cases v ψ.neg.neg.box <;> cases v ψ.neg.dia <;> rfl
  exact .mp (.mp step h1) h2

private lemma henkin_truth_lemma_box {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) {s m : ℕ}
    (ψ' : HyModalFormula K (HenkinStage K N m)) (hsize : ψ'.formulaSize ≤ s)
    (i : HenkinStage K N m)
    (ih : ∀ {k : ℕ} (χ : HyModalFormula K (HenkinStage K N k)),
      χ.formulaSize ≤ s → ∀ (j : HenkinStage K N k),
        χ.Satisfies (henkinRel hnot) (henkinVal hnot) (fun x ↦ ⟦⟨k, x⟩⟧) ⟦⟨k, j⟩⟧ ↔
          HyModalFormula.at j χ ∈ (henkinSeq hnot k).set) :
    ψ'.box.Satisfies (henkinRel hnot) (henkinVal hnot) (fun x ↦ ⟦⟨m, x⟩⟧) ⟦⟨m, i⟩⟧ ↔
      HyModalFormula.at i ψ'.box ∈ (henkinSeq hnot m).set := by
  simp only [HyModalFormula.satisfies_box]
  refine ⟨fun hbox ↦ ?_, fun hBox y hrel ↦ ?_⟩
  · by_contra hnotBox
    have hM := (henkinSeq hnot m).mcs
    have hAtBoxNeg : (HyModalFormula.at i ψ'.box).neg ∈ (henkinSeq hnot m).set :=
      (hM.neg_mem_iff _).mpr hnotBox
    have hAtNegBox : HyModalFormula.at i ψ'.box.neg ∈ (henkinSeq hnot m).set :=
      hM.mp_derives (HyS4ExtDerives.iff_right (hyS4_at_neg_iff i ψ'.box)) hAtBoxNeg
    have hDia : HyModalFormula.at i ψ'.neg.dia ∈ (henkinSeq hnot m).set :=
      hM.mp_derives (HyS4ExtDerives.at_imp i (hyS4_not_box_imp_dia_neg ψ')) hAtNegBox
    let p : HenkinStage K N m × HyModalFormula K (HenkinStage K N m) := (i, ψ'.neg)
    have hw1 : HyModalFormula.at (stageInl i) (.dia (.nom (stageInr p))) ∈
        (henkinSeq hnot (m + 1)).set :=
      henkinSeq_succ_subset hnot m (Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hDia⟩, Or.inl rfl⟩))
    have hw2 : HyModalFormula.at (stageInr p) (ψ'.neg.mapNom stageInl) ∈
        (henkinSeq hnot (m + 1)).set :=
      henkinSeq_succ_subset hnot m (Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hDia⟩, Or.inr rfl⟩))
    have hrel : (⟦⟨m, i⟩⟧, ⟦⟨m + 1, stageInr p⟩⟧) ∈ henkinRel hnot := by
      change HyModalFormula.at (embedStage (le_max_left m (m + 1)) i)
        (.dia (.nom (embedStage (le_max_right m (m + 1)) (stageInr p)))) ∈
          (henkinSeq hnot (max m (m + 1))).set
      rw [canonRel_mem_iff_of_le hnot (p := ⟨m, i⟩) (q := ⟨m + 1, stageInr p⟩)
        (Nat.le_succ m) (le_refl (m + 1))]
      dsimp only
      simpa [embedStage_succ (le_refl m), embedStage_self] using hw1
    have hsat := hbox ⟦⟨m + 1, stageInr p⟩⟧ hrel
    have hρ : (fun x : HenkinStage K N m ↦ (⟦⟨m + 1, stageInl x⟩⟧ : HenkinWorld hnot)) =
        fun x ↦ ⟦⟨m, x⟩⟧ := by
      funext x
      have hq := quotient_mk_embed hnot (Nat.le_succ m) x
      simpa [embedStage_succ (le_refl m), embedStage_self] using hq
    have hsat' : (ψ'.mapNom stageInl).Satisfies (henkinRel hnot) (henkinVal hnot)
        (fun x ↦ ⟦⟨m + 1, x⟩⟧) ⟦⟨m + 1, stageInr p⟩⟧ := by
      rw [HyModalFormula.satisfies_mapNom]
      simpa [Function.comp_def, hρ] using hsat
    have hMem := (ih (ψ'.mapNom stageInl) (by simpa using hsize) (stageInr p)).mp hsat'
    have hM' := (henkinSeq hnot (m + 1)).mcs
    have hNegMem := hM'.mp_derives
      (HyS4ExtDerives.iff_left (hyS4_at_neg_iff (stageInr p) (ψ'.mapNom stageInl))) hw2
    exact ((hM'.neg_mem_iff _).mp hNegMem) hMem
  · rcases Quotient.exists_rep y with ⟨⟨n, j⟩, rfl⟩
    let k := max m n
    have hm : m ≤ k := le_max_left m n
    have hn : n ≤ k := le_max_right m n
    change HyModalFormula.at (embedStage (le_max_left m n) i)
      (.dia (.nom (embedStage (le_max_right m n) j))) ∈ (henkinSeq hnot (max m n)).set at hrel
    rw [canonRel_mem_iff_of_le hnot (p := ⟨m, i⟩) (q := ⟨n, j⟩) hm hn] at hrel
    dsimp only at hrel
    have hBoxK : HyModalFormula.at (embedStage hm i) (ψ'.mapNom (embedStage hm)).box ∈
        (henkinSeq hnot k).set := by
      simpa using (henkinSeq_embed_mem_iff hnot hm (HyModalFormula.at i ψ'.box)).mpr hBox
    have hAtJ : HyModalFormula.at (embedStage hn j) (ψ'.mapNom (embedStage hm)) ∈
        (henkinSeq hnot k).set :=
      (henkinSeq hnot k).mcs.mp_derives (hyS4_at_box_dia_nom_imp _ _ _)
        (((henkinSeq hnot k).mcs.and_mem_iff _ _).mpr ⟨hBoxK, hrel⟩)
    have hSatK :=
      (ih (ψ'.mapNom (embedStage hm)) (by simpa using hsize) (embedStage hn j)).mpr hAtJ
    have hρ : (fun x : HenkinStage K N m ↦ (⟦⟨k, embedStage hm x⟩⟧ : HenkinWorld hnot)) =
        fun x ↦ ⟦⟨m, x⟩⟧ := by
      funext x
      exact quotient_mk_embed hnot hm x
    rw [HyModalFormula.satisfies_mapNom, quotient_mk_embed hnot hn j] at hSatK
    simpa [Function.comp_def, hρ] using hSatK

private lemma henkin_truth_lemma_dia {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) {s m : ℕ}
    (ψ' : HyModalFormula K (HenkinStage K N m)) (hsize : ψ'.formulaSize ≤ s)
    (i : HenkinStage K N m)
    (ih : ∀ {k : ℕ} (χ : HyModalFormula K (HenkinStage K N k)),
      χ.formulaSize ≤ s → ∀ (j : HenkinStage K N k),
        χ.Satisfies (henkinRel hnot) (henkinVal hnot) (fun x ↦ ⟦⟨k, x⟩⟧) ⟦⟨k, j⟩⟧ ↔
          HyModalFormula.at j χ ∈ (henkinSeq hnot k).set) :
    ψ'.dia.Satisfies (henkinRel hnot) (henkinVal hnot) (fun x ↦ ⟦⟨m, x⟩⟧) ⟦⟨m, i⟩⟧ ↔
      HyModalFormula.at i ψ'.dia ∈ (henkinSeq hnot m).set := by
  simp only [HyModalFormula.satisfies_dia]
  refine ⟨?_, fun hDia ↦ ?_⟩
  · rintro ⟨y, hrel, hsat⟩
    rcases Quotient.exists_rep y with ⟨⟨n, j⟩, rfl⟩
    let k := max m n
    have hm : m ≤ k := le_max_left m n
    have hn : n ≤ k := le_max_right m n
    change HyModalFormula.at (embedStage (le_max_left m n) i)
      (.dia (.nom (embedStage (le_max_right m n) j))) ∈ (henkinSeq hnot (max m n)).set at hrel
    rw [canonRel_mem_iff_of_le hnot (p := ⟨m, i⟩) (q := ⟨n, j⟩) hm hn] at hrel
    dsimp only at hrel
    have hρ : (fun x : HenkinStage K N m ↦ (⟦⟨k, embedStage hm x⟩⟧ : HenkinWorld hnot)) =
        fun x ↦ ⟦⟨m, x⟩⟧ := by
      funext x
      exact quotient_mk_embed hnot hm x
    have hSatK : (ψ'.mapNom (embedStage hm)).Satisfies (henkinRel hnot) (henkinVal hnot)
        (fun x ↦ ⟦⟨k, x⟩⟧) ⟦⟨k, embedStage hn j⟩⟧ := by
      rw [HyModalFormula.satisfies_mapNom, quotient_mk_embed hnot hn j]
      simpa [Function.comp_def, hρ] using hsat
    have hAtJ :=
      (ih (ψ'.mapNom (embedStage hm)) (by simpa using hsize) (embedStage hn j)).mp hSatK
    have hAtDiaK : HyModalFormula.at (embedStage hm i) (ψ'.mapNom (embedStage hm)).dia ∈
        (henkinSeq hnot k).set :=
      (henkinSeq hnot k).mcs.mp_derives (hyS4_at_dia_of_at_nom_dia _ _ _)
        (((henkinSeq hnot k).mcs.and_mem_iff _ _).mpr ⟨hAtJ, hrel⟩)
    exact (henkinSeq_embed_mem_iff hnot hm (HyModalFormula.at i ψ'.dia)).mp hAtDiaK
  · let p : HenkinStage K N m × HyModalFormula K (HenkinStage K N m) := (i, ψ')
    have hw1 : HyModalFormula.at (stageInl i) (.dia (.nom (stageInr p))) ∈
        (henkinSeq hnot (m + 1)).set :=
      henkinSeq_succ_subset hnot m (Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hDia⟩, Or.inl rfl⟩))
    have hw2 : HyModalFormula.at (stageInr p) (ψ'.mapNom stageInl) ∈
        (henkinSeq hnot (m + 1)).set :=
      henkinSeq_succ_subset hnot m (Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hDia⟩, Or.inr rfl⟩))
    have hrel : (⟦⟨m, i⟩⟧, ⟦⟨m + 1, stageInr p⟩⟧) ∈ henkinRel hnot := by
      change HyModalFormula.at (embedStage (le_max_left m (m + 1)) i)
        (.dia (.nom (embedStage (le_max_right m (m + 1)) (stageInr p)))) ∈
          (henkinSeq hnot (max m (m + 1))).set
      rw [canonRel_mem_iff_of_le hnot (p := ⟨m, i⟩) (q := ⟨m + 1, stageInr p⟩)
        (Nat.le_succ m) (le_refl (m + 1))]
      dsimp only
      simpa [embedStage_succ (le_refl m), embedStage_self] using hw1
    have hSat := (ih (ψ'.mapNom stageInl) (by simpa using hsize) (stageInr p)).mpr hw2
    have hρ : (fun x : HenkinStage K N m ↦ (⟦⟨m + 1, stageInl x⟩⟧ : HenkinWorld hnot)) =
        fun x ↦ ⟦⟨m, x⟩⟧ := by
      funext x
      have hq := quotient_mk_embed hnot (Nat.le_succ m) x
      simpa [embedStage_succ (le_refl m), embedStage_self] using hq
    rw [HyModalFormula.satisfies_mapNom] at hSat
    refine ⟨⟦⟨m + 1, stageInr p⟩⟧, hrel, ?_⟩
    simpa [Function.comp_def, hρ] using hSat

private lemma henkin_truth_lemma_aux {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ) :
    ∀ (s : ℕ) {m : ℕ} (ψ : HyModalFormula K (HenkinStage K N m)),
      ψ.formulaSize ≤ s → ∀ (i : HenkinStage K N m),
        ψ.Satisfies (henkinRel hnot) (henkinVal hnot) (fun x ↦ ⟦⟨m, x⟩⟧) ⟦⟨m, i⟩⟧ ↔
          HyModalFormula.at i ψ ∈ (henkinSeq hnot m).set := by
  intro s
  induction s with
  | zero =>
    intro m ψ hs
    cases ψ <;> simp [HyModalFormula.formulaSize] at hs
  | succ s ih =>
    intro m ψ hs i
    cases ψ with
    | var v => rfl
    | nom j =>
      simp only [HyModalFormula.satisfies_nom, Quotient.eq]
      change NomEquiv hnot ⟨m, j⟩ ⟨m, i⟩ ↔ _
      rw [nomEquiv_iff_of_le hnot (le_refl m) (le_refl m)]
      simp only [embedStage_self]
      exact ⟨fun h ↦ (henkinSeq hnot m).mcs.mp_derives (HyS4ExtDerives.at_symm _ _) h,
        fun h ↦ (henkinSeq hnot m).mcs.mp_derives (HyS4ExtDerives.at_symm _ _) h⟩
    | top =>
      simp only [HyModalFormula.satisfies_top, true_iff]
      exact (henkinSeq hnot m).mcs.mem_of_derives (.genAt i (.cpc .top_intro))
    | bot =>
      simp only [HyModalFormula.satisfies_bot, false_iff]
      exact fun hbot ↦ (henkinSeq hnot m).mcs.bot_not_mem
        ((henkinSeq hnot m).mcs.mp_derives (hyS4_at_bot_imp i) hbot)
    | and ψ₁ ψ₂ =>
      simp only [HyModalFormula.formulaSize] at hs
      have hM := (henkinSeq hnot m).mcs
      have ih1 := ih ψ₁ (by omega) i
      have ih2 := ih ψ₂ (by omega) i
      simp only [HyModalFormula.satisfies_and, ih1, ih2, ← hM.and_mem_iff]
      exact ⟨fun h ↦ hM.mp_derives (HyS4ExtDerives.at_and_intro i ψ₁ ψ₂) h,
        fun h ↦ hM.mp_derives (HyS4ExtDerives.imp_and
          (HyS4ExtDerives.at_imp i (.cpc (.and_left ψ₁ ψ₂)))
          (HyS4ExtDerives.at_imp i (.cpc (.and_right ψ₁ ψ₂)))) h⟩
    | or ψ₁ ψ₂ =>
      simp only [HyModalFormula.formulaSize] at hs
      have hM := (henkinSeq hnot m).mcs
      have ih1 := ih ψ₁ (by omega) i
      have ih2 := ih ψ₂ (by omega) i
      simp only [HyModalFormula.satisfies_or, ih1, ih2, ← hM.or_mem_iff]
      exact ⟨fun h ↦ hM.mp_derives (HyS4ExtDerives.iff_right (hyS4_at_or_iff i ψ₁ ψ₂)) h,
        fun h ↦ hM.mp_derives (HyS4ExtDerives.iff_left (hyS4_at_or_iff i ψ₁ ψ₂)) h⟩
    | neg ψ' =>
      simp only [HyModalFormula.formulaSize] at hs
      have hM := (henkinSeq hnot m).mcs
      have ih' := ih ψ' (by omega) i
      simp only [HyModalFormula.satisfies_neg, ih', ← hM.neg_mem_iff]
      exact ⟨fun h ↦ hM.mp_derives (HyS4ExtDerives.iff_right (hyS4_at_neg_iff i ψ')) h,
        fun h ↦ hM.mp_derives (HyS4ExtDerives.iff_left (hyS4_at_neg_iff i ψ')) h⟩
    | «at» j ψ' =>
      simp only [HyModalFormula.formulaSize] at hs
      have hM := (henkinSeq hnot m).mcs
      have ih' := ih ψ' (by omega) j
      simp only [HyModalFormula.satisfies_at, ih']
      exact ⟨fun h ↦ hM.mp_derives (HyS4ExtDerives.iff_right (.axAtIdemp i j ψ')) h,
        fun h ↦ hM.mp_derives (HyS4ExtDerives.iff_left (.axAtIdemp i j ψ')) h⟩
    | box ψ' =>
      simp only [HyModalFormula.formulaSize] at hs
      exact henkin_truth_lemma_box hnot ψ' (by omega) i ih
    | dia ψ' =>
      simp only [HyModalFormula.formulaSize] at hs
      exact henkin_truth_lemma_dia hnot ψ' (by omega) i ih

private lemma henkin_truth_lemma {K : Type u} {N : Type v} [Infinite N]
    {φ : HyModalFormula K N} (hnot : ¬ HyS4Derives φ)
    {m : ℕ} (ψ : HyModalFormula K (HenkinStage K N m)) (i : HenkinStage K N m) :
    ψ.Satisfies (henkinRel hnot) (henkinVal hnot) (fun x ↦ ⟦⟨m, x⟩⟧) ⟦⟨m, i⟩⟧ ↔
      HyModalFormula.at i ψ ∈ (henkinSeq hnot m).set :=
  henkin_truth_lemma_aux hnot ψ.formulaSize ψ le_rfl i

end CanonicalHenkinModel

section CompletenessAndFaithfulness

/-- Semantic completeness of base `HyS4Derives` over arbitrary variable type `K : Type u` and
infinite nominal type `N : Type v` with respect to reflexive-transitive hybrid Kripke frames. -/
theorem hyS4Derives_complete {K : Type u} {N : Type v} [Infinite N] {φ : HyModalFormula K N}
    (hvalid : ∀ (W : Type (max u v)) (R : SetRel W W) [R.IsRefl] [R.IsTrans],
      φ.ValidOnFrame R) : HyS4Derives φ := by
  by_contra hnot
  let _ : (henkinRel hnot).IsRefl := henkinRel_isRefl hnot
  let _ : (henkinRel hnot).IsTrans := henkinRel_isTrans hnot
  let ρ₀ : N → HenkinWorld hnot := fun x ↦ ⟦⟨0, initInl x⟩⟧
  let w₀ : HenkinStage K N 0 := Sum.inr PUnit.unit
  have hsat : φ.Satisfies (henkinRel hnot) (henkinVal hnot) ρ₀ ⟦⟨0, w₀⟩⟧ :=
    hvalid (HenkinWorld hnot) (henkinRel hnot) (henkinVal hnot) ρ₀ ⟦⟨0, w₀⟩⟧
  have hmap : (φ.mapNom initInl).Satisfies (henkinRel hnot) (henkinVal hnot)
      (fun x ↦ ⟦⟨0, x⟩⟧) ⟦⟨0, w₀⟩⟧ := by
    rw [HyModalFormula.satisfies_mapNom]
    exact hsat
  have hmem : HyModalFormula.at w₀ (φ.mapNom initInl) ∈ (henkinSeq hnot 0).set :=
    (henkin_truth_lemma hnot (φ.mapNom initInl) w₀).mp hmap
  have hneg : (HyModalFormula.at w₀ (φ.mapNom initInl)).neg ∈ (henkinSeq hnot 0).set :=
    (henkinInit hnot).2
  exact ((henkinSeq hnot 0).mcs.neg_mem_iff _).mp hneg hmem

/-- Adjoining a fresh strict bottom node preserves hybrid modal satisfaction at all worlds
`some w` for every `HyModalFormula K N`. -/
theorem satisfies_strictRootedRel_some {K : Type u} {N : Type v} {W : Type w}
    (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) (φ : HyModalFormula K N) :
    φ.Satisfies (strictRootedRel R) (fun k ↦ some '' V k) (some ∘ ρ) (some w) ↔
      φ.Satisfies R V ρ w := by
  induction φ generalizing w with
  | var k =>
    simp only [HyModalFormula.satisfies_var, Set.mem_image, Option.some.injEq, exists_eq_right]
  | nom i => simp only [HyModalFormula.satisfies_nom, Function.comp_apply, Option.some.injEq]
  | top | bot => rfl
  | and _ _ ih1 ih2 => simp [ih1 w, ih2 w]
  | or _ _ ih1 ih2 => simp [ih1 w, ih2 w]
  | neg _ ih => simp [ih w]
  | box φ ih =>
    simp only [HyModalFormula.satisfies_box]
    constructor
    · intro h v hv
      exact (ih v).mp (h (some v) hv)
    · intro h x hx
      cases x with
      | none => exact False.elim hx
      | some v => exact (ih v).mpr (h v hx)
  | dia φ ih =>
    simp only [HyModalFormula.satisfies_dia]
    constructor
    · rintro ⟨x, hx, hsat⟩
      cases x with
      | none => exact False.elim hx
      | some v => exact ⟨v, hx, (ih v).mp hsat⟩
    · rintro ⟨v, hv, hsat⟩
      exact ⟨some v, hv, (ih v).mpr hsat⟩
  | «at» i _ ih =>
    simp only [HyModalFormula.satisfies_at, Function.comp_apply]
    exact ih (ρ i)

/-- Faithfulness of `hyToBBI` from `HyBBIDerives` back into `HyS4Derives` under `[Infinite N]`,
proved via `hyS4Derives_complete` and `ResourceFrame.ofStrictRootedPreorder`. -/
theorem hyToBBI_faithful {K : Type u} {N : Type v} [Infinite N] {φ : HyModalFormula K N}
    (h : HyBBIDerives (hyToBBI φ)) : HyS4Derives φ := by
  refine hyS4Derives_complete fun W R _ _ V ρ w ↦ ?_
  let F : ResourceFrame (Option W) := ResourceFrame.ofStrictRootedPreorder R
  have hfor := HyBBIExtDerives.validOnFrame F h (fun k ↦ some '' V k) (some ∘ ρ) (some w)
  rw [forces_hyToBBI_iff_satisfies_inducedS4Rel, inducedS4Rel_ofStrictRootedPreorder,
    satisfies_strictRootedRel_some] at hfor
  exact hfor

/-- Full base equivalence between `HyS4Derives` and `HyBBIDerives` along `hyToBBI` under
`[Infinite N]`. -/
theorem hyS4Derives_iff_hyBBIDerives {K : Type u} {N : Type v} [Infinite N]
    (φ : HyModalFormula K N) :
    HyS4Derives φ ↔ HyBBIDerives (hyToBBI φ) :=
  ⟨hyToBBI_sound, hyToBBI_faithful⟩

end CompletenessAndFaithfulness

end Papers.arxiv_2608_07203
