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

public import Papers.arxiv_2608_07203.Defs
public import Papers.arxiv_2608_07203.Embedding
public import Papers.arxiv_2608_07203.S4Completeness
public import Papers.arxiv_2608_07203.BBICompleteness

/-!
# Derivability Under Multiset Assumptions: HS4 and HBBI

This module formalizes the multiset-assumption Hilbert calculi `HS4` and `HBBI` from Section 4
and Appendix A.1 of Daniele Sansoni and Ranald Clouston, "Embedding Modal Logics into Logics of
Bunched Implications" (`arXiv:2608.07203v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Finite multisets of assumptions are represented by lists up to permutation (`List.Perm`), matching
`ModalFormula.conjList` and `BBIFormula.conjList` while respecting unordered multiset union (`++`)
and permutation invariance.

## Main declarations

- `HS4Derives`: Hilbert system `HS4` for `S4` under finite multisets of assumptions, with
  necessitation restricted to empty-premise derivations.
- `lemma_HS4_a`, `hs4_detachment`, `hs4_deduction`, `lemma_HS4_b`,
  `hs4Derives_iff_s4Derives_conjList`, `hs4_complete`: structural properties, reduction to
  `S4Derives` via finite conjunctions, and Kripke completeness of `HS4`.
- `HBBIRawDerives`: verbatim transcription of the source `HBBI` rules with unrestricted premise
  contexts in the magic-wand rules, together with refutations `hbbiRawDerives_box_var_of_var`,
  `not_hbbiRawDerives_completes_b1`, `not_hbbiRawDerives_deduction`, and `not_hs4_iff_hbbiRaw`.
- `HBBIDerives`: repaired `HBBI` calculus restricting the magic-wand inference rules to empty
  premise contexts uniformly with separating-conjunction monotonicity.
- `lemma_HBBI_a`, `HBBI_Completeness_b1`, `deduction_theorem_hbbi`, `detachment_hbbi`,
  `HBBI_Completeness_b2`, `hbbiDerives_iff_bbiDerives_conjList`, `hbbi_complete`: structural
  theorems and relational resource-frame completeness for repaired `HBBI`.
- `hs4_iff_hbbi`: soundness and faithfulness of the Gödel-style translation `toBBI` under
  multiset assumptions (`HS4Derives Γ α ↔ HBBIDerives (Γ.map toBBI) (toBBI α)`).

## Source correspondence

- `main_archive_version.tex` (Section 4, L449–505; Appendix A.1, L1027–1037): `HS4Derives`,
  `lemma_HS4_a`, `lemma_HS4_b`, `hs4_complete`.
- `main_archive_version.tex` (Section 4, L535–587, L662–735; Appendix A.1, L1051–1132,
  L1170–1194): `HBBIRawDerives`, `HBBIDerives`, `lemma_HBBI_a`, `HBBI_Completeness_b1`,
  `deduction_theorem_hbbi`, `detachment_hbbi`, `HBBI_Completeness_b2`, `hbbi_complete`.
- `main_archive_version.tex` (Section 4, L740–752): `hs4_iff_hbbi`.

## Formalization Notes

In the printed definition of `HBBI` (`main_archive_version.tex`, L569–578), rules 5 and 6 allow
an arbitrary multiset $\Gamma$ of assumptions in the premise of the $\mathrel{-\mkern-6mu*}$
adjunction rules (unlike rule 4 at L561–564, which restricts its premises to empty context), and
the Appendix proof of Lemma 4.10 (`L1123`, mislabeled "Proof of Lemma 4.3" at `L1104`) invokes
the invalid object-level equivalence $\vdash_{\mathbf{BBI}} ((\alpha_1 * \alpha_2) \to \alpha_3)
\leftrightarrow (\alpha_1 \to (\alpha_2 \mathrel{-\mkern-6mu*} \alpha_3))$. Under those
unrestricted rules (`HBBIRawDerives`), a single propositional assumption $p_0$ derives
$\top \mathrel{-\mkern-6mu*} p_0 = t(\Box p_0)$ (`hbbiRawDerives_box_var_of_var`), falsifying
Lemma 4.10 (`not_hbbiRawDerives_completes_b1`), Theorem 4.11(a) (`not_hbbiRawDerives_deduction`),
and Theorem 4.15 (`not_hs4_iff_hbbiRaw`). Restricting rules 5 and 6 to empty-context premises
(`HBBIDerives`, uniform with rule 4) restores all stated lemmas and theorems unconditionally.
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

private lemma exists_perm_cons_of_mem {X : Type u} {a : X} {l : List X} (h : a ∈ l) :
    ∃ l' : List X, l.Perm (a :: l') := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons b tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨tl, List.Perm.refl _⟩
    · obtain ⟨l', hl'⟩ := ih htl
      exact ⟨b :: l', (hl'.cons b).trans (List.Perm.swap b a l').symm⟩

section HS4System

/-- Axiomatic modal system `HS4` for reasoning under finite multisets of assumptions (modeled by
lists modulo `List.Perm`), where necessitation applies only to assumption-free derivations. -/
inductive HS4Derives {K : Type u} : List (ModalFormula K) → ModalFormula K → Prop
  /-- Assumption rule: any formula belonging to $\Gamma$ is derivable from $\Gamma$. -/
  | mem {Γ : List (ModalFormula K)} {α : ModalFormula K} :
      α ∈ Γ → HS4Derives Γ α
  /-- Classical propositional axiom schema in context $\Gamma$. -/
  | cpc {Γ : List (ModalFormula K)} {α : ModalFormula K} :
      ClassicalAxiom .top .bot .neg .and .or α → HS4Derives Γ α
  /-- Modal distribution axiom $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$. -/
  | axK (Γ : List (ModalFormula K)) (φ ψ : ModalFormula K) :
      HS4Derives Γ ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Modal reflexivity axiom $\Box\varphi \to \varphi$. -/
  | axT (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4Derives Γ (φ.box.imp φ)
  /-- Modal transitivity axiom $\Box\varphi \to \Box\Box\varphi$. -/
  | ax4 (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4Derives Γ (φ.box.imp φ.box.box)
  /-- Forward diamond-box duality axiom $\Diamond\varphi \to \neg\Box\neg\varphi$. -/
  | axDia_mp (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4Derives Γ (φ.dia.imp φ.neg.box.neg)
  /-- Converse diamond-box duality axiom $\neg\Box\neg\varphi \to \Diamond\varphi$. -/
  | axDia_mpr (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4Derives Γ (φ.neg.box.neg.imp φ.dia)
  /-- Context-combining modus ponens from $\Gamma \vdash \alpha$ and
  $\Delta \vdash \alpha \to \beta$ to $\Gamma, \Delta \vdash \beta$. -/
  | mp {Γ Δ : List (ModalFormula K)} {α β : ModalFormula K} :
      HS4Derives Γ α → HS4Derives Δ (α.imp β) → HS4Derives (Γ ++ Δ) β
  /-- Necessitation rule restricted to empty-assumption derivations $\vdash \alpha$. -/
  | nec {Γ : List (ModalFormula K)} {α : ModalFormula K} :
      HS4Derives [] α → HS4Derives Γ α.box
  /-- Multiset permutation invariance on assumption lists. -/
  | perm {Γ₁ Γ₂ : List (ModalFormula K)} {α : ModalFormula K} :
      Γ₁.Perm Γ₂ → HS4Derives Γ₁ α → HS4Derives Γ₂ α

/-- `HS4Derives` is invariant under list permutations representing the same multiset. -/
theorem HS4Derives.perm_iff {K : Type u} {Γ₁ Γ₂ : List (ModalFormula K)} (hp : Γ₁.Perm Γ₂)
    {α : ModalFormula K} : HS4Derives Γ₁ α ↔ HS4Derives Γ₂ α :=
  ⟨.perm hp, .perm hp.symm⟩

/-- Every theorem of standard `S4` is derivable in `HS4` from the empty multiset of
assumptions. -/
theorem lemma_HS4_a {K : Type u} {α : ModalFormula K} (h : S4Derives α) :
    HS4Derives [] α := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact False.elim hm
  | axK φ ψ => exact .axK [] φ ψ
  | axT φ => exact .axT [] φ
  | ax4 φ => exact .ax4 [] φ
  | axDia_mp φ => exact .axDia_mp [] φ
  | axDia_mpr φ => exact .axDia_mpr [] φ
  | mp _ _ ih1 ih2 => exact .mp ih2 ih1
  | nec _ ih => exact .nec ih

/-- Weakening of standard `S4` theorems to arbitrary assumption contexts in `HS4`. -/
theorem HS4Derives.of_s4Derives {K : Type u} (Γ : List (ModalFormula K)) {α : ModalFormula K}
    (h : S4Derives α) : HS4Derives Γ α := by
  have htop_imp : S4Derives ((ModalFormula.top : ModalFormula K).imp α) :=
    .mp (.cpc (.k α .top)) h
  have hder : HS4Derives (Γ ++ []) α :=
    .mp (.cpc .top_intro) (lemma_HS4_a htop_imp)
  rwa [List.append_nil] at hder

/-- Detachment for material implication in `HS4`: if $\Gamma \vdash_{\mathbf{HS4}} \alpha \to
\beta$, then $\alpha, \Gamma \vdash_{\mathbf{HS4}} \beta$. -/
theorem hs4_detachment {K : Type u} {Γ : List (ModalFormula K)} {α β : ModalFormula K}
    (h : HS4Derives Γ (α.imp β)) : HS4Derives (α :: Γ) β :=
  .mp (.mem (Γ := [α]) List.mem_cons_self) h

/-- Every assumption context $\Gamma$ derives its finite conjunction $\bigwedge \Gamma$ in
`HS4`. -/
theorem hs4Derives_conjList {K : Type u} (Γ : List (ModalFormula K)) :
    HS4Derives Γ (ModalFormula.conjList Γ) := by
  induction Γ with
  | nil => exact .cpc .top_intro
  | cons γ tl ih =>
    have hpair : S4Derives
        ((ModalFormula.conjList tl).imp (γ.imp (ModalFormula.conjList (γ :: tl)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, ModalDerives.eval_toPropForm_imp,
          ModalDerives.eval_toPropForm_and]
        cases (ModalDerives.toPropForm γ).eval v <;>
          cases (ModalDerives.toPropForm (ModalFormula.conjList tl)).eval v <;> rfl)
    have hstep : HS4Derives (tl ++ []) (γ.imp (ModalFormula.conjList (γ :: tl))) :=
      .mp ih (lemma_HS4_a hpair)
    rw [List.append_nil] at hstep
    exact .mp (.mem (Γ := [γ]) List.mem_cons_self) hstep

/-- Soundness of `HS4` derivations into standard `S4` via finite conjunctions: if
$\Gamma \vdash_{\mathbf{HS4}} \alpha$, then $\vdash_{\mathbf{S4}} \bigwedge \Gamma \to \alpha$. -/
theorem s4Derives_conjList_imp_of_hs4Derives {K : Type u} {Γ : List (ModalFormula K)}
    {α : ModalFormula K} (h : HS4Derives Γ α) :
    S4Derives ((ModalFormula.conjList Γ).imp α) := by
  induction h with
  | mem hm => exact ModalDerives.conjList_imp_mem hm
  | cpc hc => exact .mp (.cpc (.k _ _)) (.cpc hc)
  | axK Γ φ ψ => exact .mp (.cpc (.k _ _)) (.axK φ ψ)
  | axT Γ φ => exact .mp (.cpc (.k _ _)) (.axT φ)
  | ax4 Γ φ => exact .mp (.cpc (.k _ _)) (.ax4 φ)
  | axDia_mp Γ φ => exact .mp (.cpc (.k _ _)) (.axDia_mp φ)
  | axDia_mpr Γ φ => exact .mp (.cpc (.k _ _)) (.axDia_mpr φ)
  | @mp Γ Δ φ ψ _ _ ih1 ih2 =>
    have hL : S4Derives ((ModalFormula.conjList (Γ ++ Δ)).imp φ) :=
      .mp (.mp (.cpc (.s _ _ _)) (.mp (.cpc (.k _ _)) ih1))
        (ModalDerives.conjList_imp_conjList_of_subset
          (fun _ hx ↦ List.mem_append_left Δ hx))
    have hR : S4Derives ((ModalFormula.conjList (Γ ++ Δ)).imp (φ.imp ψ)) :=
      .mp (.mp (.cpc (.s _ _ _))
        (.mp (.cpc (.k _ _)) ih2))
        (ModalDerives.conjList_imp_conjList_of_subset
          (fun _ hx ↦ List.mem_append_right Γ hx))
    exact .mp (.mp (.cpc (.s _ _ _)) hR) hL
  | nec _ ih =>
    have hα : S4Derives _ := .mp ih (.cpc .top_intro)
    exact .mp (.cpc (.k _ _)) (.nec hα)
  | perm hp _ ih =>
    exact .mp (.mp (.cpc (.s _ _ _)) (.mp (.cpc (.k _ _)) ih))
      (ModalDerives.conjList_imp_conjList_of_subset (fun _ hx ↦ hp.subset hx))

/-- Converse bridge from standard `S4` to `HS4`: if $\vdash_{\mathbf{S4}} \bigwedge \Gamma \to
\alpha$, then $\Gamma \vdash_{\mathbf{HS4}} \alpha$. -/
theorem hs4Derives_of_s4Derives_conjList_imp {K : Type u} {Γ : List (ModalFormula K)}
    {α : ModalFormula K} (h : S4Derives ((ModalFormula.conjList Γ).imp α)) :
    HS4Derives Γ α := by
  have hder : HS4Derives (Γ ++ []) α :=
    .mp (hs4Derives_conjList Γ) (lemma_HS4_a h)
  rwa [List.append_nil] at hder

/-- Equivalence between `HS4` derivability under assumptions $\Gamma$ and `S4` provability of
$\bigwedge \Gamma \to \alpha$. -/
theorem lemma_HS4_b {K : Type u} {Γ : List (ModalFormula K)} {α : ModalFormula K} :
    HS4Derives Γ α ↔ S4Derives ((ModalFormula.conjList Γ).imp α) :=
  ⟨s4Derives_conjList_imp_of_hs4Derives, hs4Derives_of_s4Derives_conjList_imp⟩

/-- Named alias for `lemma_HS4_b`. -/
theorem hs4Derives_iff_s4Derives_conjList {K : Type u} (Γ : List (ModalFormula K))
    (α : ModalFormula K) :
    HS4Derives Γ α ↔ S4Derives ((ModalFormula.conjList Γ).imp α) :=
  lemma_HS4_b

/-- Equivalence between `HS4` derivability from $\Gamma$ and from the singleton assumption
$[\bigwedge \Gamma]$. -/
theorem hs4Derives_iff_singleton_conjList {K : Type u} (Γ : List (ModalFormula K))
    (α : ModalFormula K) :
    HS4Derives Γ α ↔ HS4Derives [ModalFormula.conjList Γ] α := by
  rw [lemma_HS4_b, lemma_HS4_b]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have step : S4Derives
        (((ModalFormula.conjList Γ).imp α).imp
          ((ModalFormula.conjList [ModalFormula.conjList Γ]).imp α)) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil,
          ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
          ModalDerives.eval_toPropForm_top]
        cases (ModalDerives.toPropForm (ModalFormula.conjList Γ)).eval v <;>
          cases (ModalDerives.toPropForm α).eval v <;> rfl)
    exact .mp step h
  · have step : S4Derives
        (((ModalFormula.conjList [ModalFormula.conjList Γ]).imp α).imp
          ((ModalFormula.conjList Γ).imp α)) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil,
          ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
          ModalDerives.eval_toPropForm_top]
        cases (ModalDerives.toPropForm (ModalFormula.conjList Γ)).eval v <;>
          cases (ModalDerives.toPropForm α).eval v <;> rfl)
    exact .mp step h

/-- Deduction theorem for material implication in `HS4`: if $\alpha, \Gamma \vdash_{\mathbf{HS4}}
\beta$, then $\Gamma \vdash_{\mathbf{HS4}} \alpha \to \beta$. -/
theorem hs4_deduction {K : Type u} {Γ : List (ModalFormula K)} {α β : ModalFormula K}
    (h : HS4Derives (α :: Γ) β) : HS4Derives Γ (α.imp β) := by
  rw [lemma_HS4_b] at h ⊢
  have step : S4Derives
      (((ModalFormula.conjList (α :: Γ)).imp β).imp
        ((ModalFormula.conjList Γ).imp (α.imp β))) :=
    ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalFormula.conjList_cons, ModalDerives.eval_toPropForm_imp,
        ModalDerives.eval_toPropForm_and]
      cases (ModalDerives.toPropForm α).eval v <;>
        cases (ModalDerives.toPropForm (ModalFormula.conjList Γ)).eval v <;>
        cases (ModalDerives.toPropForm β).eval v <;> rfl)
  exact .mp step h

/-- Local Kripke soundness of `HS4Derives` over arbitrary reflexive-transitive Kripke models. -/
theorem HS4Derives.satisfies {K : Type u} {W : Type w} {R : SetRel W W} [R.IsRefl] [R.IsTrans]
    {V : K → Set W} {w : W} {Γ : List (ModalFormula K)} {α : ModalFormula K}
    (h : HS4Derives Γ α) (hΓ : ∀ γ ∈ Γ, γ.Satisfies R V w) : α.Satisfies R V w := by
  have hmod := S4Derives.validInModel R V (lemma_HS4_b.mp h) w
  rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_conjList] at hmod
  exact hmod hΓ

/-- Soundness and completeness of `HS4Derives` with respect to local semantic entailment over all
reflexive-transitive Kripke frames. -/
theorem hs4_complete {K : Type u} (Γ : List (ModalFormula K)) (α : ModalFormula K) :
    (∀ (W : Type u) (R : SetRel W W) [R.IsRefl] [R.IsTrans] (V : K → Set W) (w : W),
        (∀ γ ∈ Γ, γ.Satisfies R V w) → α.Satisfies R V w) ↔
      HS4Derives Γ α :=
  (s4_semEntails_list_iff Γ α).trans lemma_HS4_b.symm

end HS4System

section HBBIRawAndCounterexamples

/-- Verbatim transcription of the printed `HBBI` multiset-assumption calculus with unrestricted
premise contexts $\Gamma$ in the magic-wand rules `wand1` and `wand2`. -/
inductive HBBIRawDerives {K : Type u} : List (BBIFormula K) → BBIFormula K → Prop
  /-- Assumption rule: $\alpha \in \Gamma \implies \Gamma \vdash \alpha$. -/
  | mem {Γ : List (BBIFormula K)} {α : BBIFormula K} :
      α ∈ Γ → HBBIRawDerives Γ α
  /-- Classical propositional axiom schema in context $\Gamma$. -/
  | cpc {Γ : List (BBIFormula K)} {α : BBIFormula K} :
      ClassicalAxiom .top .bot .neg .and .or α → HBBIRawDerives Γ α
  /-- Left unit introduction axiom $\varphi \to (I * \varphi)$. -/
  | b1 (Γ : List (BBIFormula K)) (φ : BBIFormula K) :
      HBBIRawDerives Γ (φ.imp (.sepConj .unitI φ))
  /-- Left unit elimination axiom $(I * \varphi) \to \varphi$. -/
  | b2 (Γ : List (BBIFormula K)) (φ : BBIFormula K) :
      HBBIRawDerives Γ ((BBIFormula.sepConj .unitI φ).imp φ)
  /-- Commutativity axiom $(\varphi * \psi) \to (\psi * \varphi)$. -/
  | b3 (Γ : List (BBIFormula K)) (φ ψ : BBIFormula K) :
      HBBIRawDerives Γ ((φ.sepConj ψ).imp (ψ.sepConj φ))
  /-- Associativity axiom $(\varphi * (\psi * \chi)) \to ((\varphi * \psi) * \chi)$. -/
  | b4 (Γ : List (BBIFormula K)) (φ ψ χ : BBIFormula K) :
      HBBIRawDerives Γ ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  /-- Context-combining modus ponens from $\Gamma \vdash \alpha$ and
  $\Delta \vdash \alpha \to \beta$ to $\Gamma; \Delta \vdash \beta$. -/
  | mp {Γ Δ : List (BBIFormula K)} {α β : BBIFormula K} :
      HBBIRawDerives Γ α → HBBIRawDerives Δ (α.imp β) → HBBIRawDerives (Γ ++ Δ) β
  /-- Separating-conjunction monotonicity from empty-context premises $\vdash \alpha \to \gamma$
  and $\vdash \beta \to \delta$. -/
  | sep_mono {Γ : List (BBIFormula K)} {α β γ δ : BBIFormula K} :
      HBBIRawDerives [] (α.imp γ) → HBBIRawDerives [] (β.imp δ) →
        HBBIRawDerives Γ ((α.sepConj β).imp (γ.sepConj δ))
  /-- Unrestricted magic-wand elimination rule retaining non-empty context $\Gamma$. -/
  | wand1 {Γ : List (BBIFormula K)} {α β γ : BBIFormula K} :
      HBBIRawDerives Γ (α.imp (β.magicWand γ)) → HBBIRawDerives Γ ((α.sepConj β).imp γ)
  /-- Unrestricted magic-wand introduction rule retaining non-empty context $\Gamma$. -/
  | wand2 {Γ : List (BBIFormula K)} {α β γ : BBIFormula K} :
      HBBIRawDerives Γ ((α.sepConj β).imp γ) → HBBIRawDerives Γ (α.imp (β.magicWand γ))
  /-- Multiset permutation invariance on assumption lists. -/
  | perm {Γ₁ Γ₂ : List (BBIFormula K)} {α : BBIFormula K} :
      Γ₁.Perm Γ₂ → HBBIRawDerives Γ₁ α → HBBIRawDerives Γ₂ α

private lemma bbiDerives_of_hbbiRawDerives_eq_nil {K : Type u} {Γ : List (BBIFormula K)}
    {α : BBIFormula K} (h : HBBIRawDerives Γ α) (hΓ : Γ = []) : BBIDerives α := by
  induction h with
  | mem hm => subst hΓ; exact False.elim (List.not_mem_nil hm)
  | cpc hc => exact .cpc hc
  | b1 _ φ => exact .b1 φ
  | b2 _ φ => exact .b2 φ
  | b3 _ φ ψ => exact .b3 φ ψ
  | b4 _ φ ψ χ => exact .b4 φ ψ χ
  | mp _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hΓ
    exact .mp (ih2 h2) (ih1 h1)
  | sep_mono _ _ ih1 ih2 => exact .sep_mono (ih1 rfl) (ih2 rfl)
  | wand1 _ ih => exact .wand1 (ih hΓ)
  | wand2 _ ih => exact .wand2 (ih hΓ)
  | perm hp _ ih =>
    subst hΓ
    exact ih hp.symm.nil_eq.symm

/-- On the empty assumption context `[]`, `HBBIRawDerives` implies standard `BBIDerives`. -/
theorem bbiDerives_of_hbbiRawDerives_nil {K : Type u} {α : BBIFormula K}
    (h : HBBIRawDerives [] α) : BBIDerives α :=
  bbiDerives_of_hbbiRawDerives_eq_nil h rfl

/-- Under unrestricted `wand2` in `HBBIRawDerives`, a single atomic assumption `p_k` derives
`toBBI (ModalFormula.var k).box = ⊤ -* p_k` for every variable `k : K`. -/
theorem hbbiRawDerives_box_var_of_var_gen {K : Type u} (k : K) :
    HBBIRawDerives [BBIFormula.var k] (toBBI (ModalFormula.var k).box) := by
  let p : BBIFormula K := .var k
  have hp : HBBIRawDerives [p] p := .mem List.mem_cons_self
  have hk : HBBIRawDerives [] (p.imp ((BBIFormula.sepConj .top .top).imp p)) :=
    .cpc (.k p (.sepConj .top .top))
  have h1 : HBBIRawDerives ([p] ++ []) ((BBIFormula.sepConj .top .top).imp p) := .mp hp hk
  rw [List.append_nil] at h1
  have h2 : HBBIRawDerives [p] (BBIFormula.top.imp (.magicWand .top p)) := .wand2 h1
  exact .mp (.cpc .top_intro : HBBIRawDerives [] .top) h2

/-- Concrete `ℕ`-indexed derivation `[p_0] ⊢_{HBBIRaw} t(□ p_0)` using unrestricted `wand2`. -/
theorem hbbiRawDerives_box_var_of_var :
    HBBIRawDerives [BBIFormula.var 0] (toBBI (ModalFormula.var 0).box) :=
  hbbiRawDerives_box_var_of_var_gen 0

/-- The modal formula `p_0 → □ p_0` is not derivable in `S4`. -/
theorem not_s4Derives_var_imp_box_var :
    ¬ S4Derives ((ModalFormula.var 0).imp (ModalFormula.var 0).box) := by
  intro h
  let R : SetRel Bool Bool := Set.univ
  have : R.IsRefl := ⟨fun _ ↦ Set.mem_univ _⟩
  have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  let V : ℕ → Set Bool := fun _ ↦ {false}
  have hval := S4Derives.validInModel R V h false
  rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_var, ModalFormula.satisfies_box] at hval
  exact Bool.noConfusion (hval rfl true (Set.mem_univ _))

/-- `BBI` does not prove `(p_0 ∧ ⊤) → t(□ p_0)`. -/
theorem not_bbiDerives_conjList_var_imp_box_var :
    ¬ BBIDerives ((BBIFormula.conjList [BBIFormula.var 0]).imp
        (toBBI (ModalFormula.var 0).box)) := by
  intro h
  have h1 : BBIDerives ((BBIFormula.var 0).imp (BBIFormula.conjList [BBIFormula.var 0])) :=
    BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIFormula.conjList_cons, BBIFormula.conjList_nil,
        BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_and,
        BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm (BBIFormula.var 0)).eval v <;> rfl)
  have h2 : BBIDerives (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) := by
    simp only [toBBI_imp, toBBI_var]
    exact BBIExtDerives.imp_trans h1 h
  exact not_s4Derives_var_imp_box_var (toBBI_faithful h2)

/-- Counterexample showing that `HBBIRawDerives Γ α` does not imply
`BBIDerives ((BBIFormula.conjList Γ).imp α)`. -/
theorem not_hbbiRawDerives_completes_b1 :
    ∃ (Γ : List (BBIFormula ℕ)) (α : BBIFormula ℕ),
      HBBIRawDerives Γ α ∧ ¬ BBIDerives ((BBIFormula.conjList Γ).imp α) :=
  ⟨[BBIFormula.var 0], toBBI (ModalFormula.var 0).box,
    hbbiRawDerives_box_var_of_var, not_bbiDerives_conjList_var_imp_box_var⟩

/-- Counterexample showing that the deduction theorem fails for `HBBIRawDerives`. -/
theorem not_hbbiRawDerives_deduction :
    ∃ (α β : BBIFormula ℕ) (Γ : List (BBIFormula ℕ)),
      HBBIRawDerives (α :: Γ) β ∧ ¬ HBBIRawDerives Γ (α.imp β) := by
  refine ⟨BBIFormula.var 0, toBBI (ModalFormula.var 0).box, [],
    hbbiRawDerives_box_var_of_var, fun h ↦ ?_⟩
  have hbbi : BBIDerives (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) := by
    simpa only [toBBI_imp, toBBI_var] using bbiDerives_of_hbbiRawDerives_nil h
  exact not_s4Derives_var_imp_box_var (toBBI_faithful hbbi)

/-- Counterexample showing that faithfulness under assumptions fails for `HBBIRawDerives`. -/
theorem not_hs4_iff_hbbiRaw :
    ∃ (Γ : List (ModalFormula ℕ)) (α : ModalFormula ℕ),
      HBBIRawDerives (Γ.map toBBI) (toBBI α) ∧ ¬ HS4Derives Γ α := by
  refine ⟨[ModalFormula.var 0], (ModalFormula.var 0).box,
    hbbiRawDerives_box_var_of_var, fun h ↦ ?_⟩
  have hs4 := lemma_HS4_b.mp h
  have h1 : S4Derives ((ModalFormula.var 0).imp (ModalFormula.conjList [ModalFormula.var 0])) :=
    ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil,
        ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
        ModalDerives.eval_toPropForm_top]
      cases (ModalDerives.toPropForm (ModalFormula.var 0)).eval v <;> rfl)
  exact not_s4Derives_var_imp_box_var (.mp (.mp (.cpc (.s _ _ _)) (.mp (.cpc (.k _ _)) hs4)) h1)

/-- Refutation of the object-level biconditional `((⊤ * ⊤) → p_0) ↔ (⊤ → (⊤ -* p_0))` in `BBI`. -/
theorem not_bbiDerives_sep_imp_iff_imp_wand :
    ¬ BBIDerives ((((BBIFormula.top : BBIFormula ℕ).sepConj .top).imp (.var 0)).iff
        (BBIFormula.top.imp (.magicWand .top (.var 0)))) := by
  intro h
  have hleft : BBIDerives
      ((((BBIFormula.top : BBIFormula ℕ).sepConj .top).imp (.var 0)).imp
        (BBIFormula.top.imp (.magicWand .top (.var 0)))) :=
    BBIExtDerives.iff_left h
  have hp : BBIDerives
      ((BBIFormula.var 0).imp (((BBIFormula.top : BBIFormula ℕ).sepConj .top).imp (.var 0))) :=
    .cpc (.k (BBIFormula.var 0) (BBIFormula.sepConj .top .top))
  have hchain : BBIDerives
      ((BBIFormula.var 0).imp (BBIFormula.top.imp (.magicWand .top (.var 0)))) :=
    BBIExtDerives.imp_trans hp hleft
  have hstep : BBIDerives
      (((BBIFormula.var 0).imp (BBIFormula.top.imp (.magicWand .top (.var 0)))).imp
        ((BBIFormula.var 0).imp (.magicWand .top (.var 0)))) :=
    BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIExtDerives.eval_toPropForm_imp, BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm (BBIFormula.var 0)).eval v <;>
        cases (BBIExtDerives.toPropForm (.magicWand .top (BBIFormula.var 0))).eval v <;> rfl)
  have hbbi : BBIDerives (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) := by
    simpa only [toBBI_imp, toBBI_var, toBBI_box] using BBIExtDerives.mp hstep hchain
  exact not_s4Derives_var_imp_box_var (toBBI_faithful hbbi)

end HBBIRawAndCounterexamples

section HBBIRepairedSystem

/-- Repaired axiomatic system `HBBI` for `BBI` under finite multisets of assumptions, restricting
the magic-wand adjunction rules `wand1` and `wand2` to empty-assumption premises uniformly with
`sep_mono`. -/
inductive HBBIDerives {K : Type u} : List (BBIFormula K) → BBIFormula K → Prop
  /-- Assumption rule: $\alpha \in \Gamma \implies \Gamma \vdash_{\mathbf{HBBI}} \alpha$. -/
  | mem {Γ : List (BBIFormula K)} {α : BBIFormula K} :
      α ∈ Γ → HBBIDerives Γ α
  /-- Classical propositional axiom schema in context $\Gamma$. -/
  | cpc {Γ : List (BBIFormula K)} {α : BBIFormula K} :
      ClassicalAxiom .top .bot .neg .and .or α → HBBIDerives Γ α
  /-- Left unit introduction axiom $\varphi \to (I * \varphi)$. -/
  | b1 (Γ : List (BBIFormula K)) (φ : BBIFormula K) :
      HBBIDerives Γ (φ.imp (.sepConj .unitI φ))
  /-- Left unit elimination axiom $(I * \varphi) \to \varphi$. -/
  | b2 (Γ : List (BBIFormula K)) (φ : BBIFormula K) :
      HBBIDerives Γ ((BBIFormula.sepConj .unitI φ).imp φ)
  /-- Commutativity axiom $(\varphi * \psi) \to (\psi * \varphi)$. -/
  | b3 (Γ : List (BBIFormula K)) (φ ψ : BBIFormula K) :
      HBBIDerives Γ ((φ.sepConj ψ).imp (ψ.sepConj φ))
  /-- Associativity axiom $(\varphi * (\psi * \chi)) \to ((\varphi * \psi) * \chi)$. -/
  | b4 (Γ : List (BBIFormula K)) (φ ψ χ : BBIFormula K) :
      HBBIDerives Γ ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  /-- Context-combining modus ponens from $\Gamma \vdash \alpha$ and
  $\Delta \vdash \alpha \to \beta$ to $\Gamma; \Delta \vdash \beta$. -/
  | mp {Γ Δ : List (BBIFormula K)} {α β : BBIFormula K} :
      HBBIDerives Γ α → HBBIDerives Δ (α.imp β) → HBBIDerives (Γ ++ Δ) β
  /-- Separating-conjunction monotonicity from empty-context premises $\vdash \alpha \to \gamma$
  and $\vdash \beta \to \delta$. -/
  | sep_mono {Γ : List (BBIFormula K)} {α β γ δ : BBIFormula K} :
      HBBIDerives [] (α.imp γ) → HBBIDerives [] (β.imp δ) →
        HBBIDerives Γ ((α.sepConj β).imp (γ.sepConj δ))
  /-- Magic-wand elimination rule from an empty-context premise
  $\vdash \alpha \to (\beta \mathrel{-\mkern-6mu*} \gamma)$. -/
  | wand1 {Γ : List (BBIFormula K)} {α β γ : BBIFormula K} :
      HBBIDerives [] (α.imp (β.magicWand γ)) → HBBIDerives Γ ((α.sepConj β).imp γ)
  /-- Magic-wand introduction rule from an empty-context premise
  $\vdash (\alpha * \beta) \to \gamma$. -/
  | wand2 {Γ : List (BBIFormula K)} {α β γ : BBIFormula K} :
      HBBIDerives [] ((α.sepConj β).imp γ) → HBBIDerives Γ (α.imp (β.magicWand γ))
  /-- Multiset permutation invariance on assumption lists. -/
  | perm {Γ₁ Γ₂ : List (BBIFormula K)} {α : BBIFormula K} :
      Γ₁.Perm Γ₂ → HBBIDerives Γ₁ α → HBBIDerives Γ₂ α

/-- `HBBIDerives` is invariant under list permutations representing the same multiset. -/
theorem HBBIDerives.perm_iff {K : Type u} {Γ₁ Γ₂ : List (BBIFormula K)} (hp : Γ₁.Perm Γ₂)
    {α : BBIFormula K} : HBBIDerives Γ₁ α ↔ HBBIDerives Γ₂ α :=
  ⟨.perm hp, .perm hp.symm⟩

/-- Repaired `HBBIDerives` embeds as a subsystem of `HBBIRawDerives`. -/
theorem HBBIDerives.toRaw {K : Type u} {Γ : List (BBIFormula K)} {α : BBIFormula K}
    (h : HBBIDerives Γ α) : HBBIRawDerives Γ α := by
  induction h with
  | mem hm => exact .mem hm
  | cpc hc => exact .cpc hc
  | b1 Γ φ => exact .b1 Γ φ
  | b2 Γ φ => exact .b2 Γ φ
  | b3 Γ φ ψ => exact .b3 Γ φ ψ
  | b4 Γ φ ψ χ => exact .b4 Γ φ ψ χ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2
  | @wand1 Γ α β γ _ ih =>
    have h0 : HBBIRawDerives [] ((α.sepConj β).imp γ) := .wand1 ih
    have h1 : HBBIRawDerives (Γ ++ []) ((α.sepConj β).imp γ) :=
      .mp (.cpc .top_intro) (.mp h0 (.cpc (.k _ BBIFormula.top)))
    rwa [List.append_nil] at h1
  | @wand2 Γ α β γ _ ih =>
    have h0 : HBBIRawDerives [] (α.imp (β.magicWand γ)) := .wand2 ih
    have h1 : HBBIRawDerives (Γ ++ []) (α.imp (β.magicWand γ)) :=
      .mp (.cpc .top_intro) (.mp h0 (.cpc (.k _ BBIFormula.top)))
    rwa [List.append_nil] at h1
  | perm hp _ ih => exact .perm hp ih

/-- Every theorem of standard `BBI` is derivable in `HBBI` from the empty multiset of
assumptions. -/
theorem lemma_HBBI_a {K : Type u} {α : BBIFormula K} (h : BBIDerives α) :
    HBBIDerives [] α := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact False.elim hm
  | b1 φ => exact .b1 [] φ
  | b2 φ => exact .b2 [] φ
  | b3 φ ψ => exact .b3 [] φ ψ
  | b4 φ ψ χ => exact .b4 [] φ ψ χ
  | mp _ _ ih1 ih2 => exact .mp ih2 ih1
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2

/-- Weakening of standard `BBI` theorems to arbitrary assumption contexts in `HBBI`. -/
theorem HBBIDerives.of_bbiDerives {K : Type u} (Γ : List (BBIFormula K)) {α : BBIFormula K}
    (h : BBIDerives α) : HBBIDerives Γ α := by
  have htop_imp : BBIDerives ((BBIFormula.top : BBIFormula K).imp α) :=
    .mp (.cpc (.k α .top)) h
  have hder : HBBIDerives (Γ ++ []) α :=
    .mp (.cpc .top_intro) (lemma_HBBI_a htop_imp)
  rwa [List.append_nil] at hder

private lemma bbiDerives_conjList_imp_mem {K : Type u} {l : List (BBIFormula K)}
    {ψ : BBIFormula K} (h : ψ ∈ l) : BBIDerives ((BBIFormula.conjList l).imp ψ) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons χ tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIFormula.conjList_cons, BBIExtDerives.eval_toPropForm_imp,
          BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm ψ).eval v <;>
          cases (BBIExtDerives.toPropForm (BBIFormula.conjList tl)).eval v <;> rfl)
    · have step : BBIDerives
          (((BBIFormula.conjList tl).imp ψ).imp
            ((BBIFormula.conjList (χ :: tl)).imp ψ)) :=
        BBIExtDerives.of_propTaut (fun v ↦ by
          simp only [BBIFormula.conjList_cons, BBIExtDerives.eval_toPropForm_imp,
            BBIExtDerives.eval_toPropForm_and]
          cases (BBIExtDerives.toPropForm χ).eval v <;>
            cases (BBIExtDerives.toPropForm (BBIFormula.conjList tl)).eval v <;>
            cases (BBIExtDerives.toPropForm ψ).eval v <;> rfl)
      exact .mp step (ih htl)

private lemma bbiDerives_conjList_imp_of_subset {K : Type u} {l₁ l₂ : List (BBIFormula K)}
    (hsub : ∀ ψ ∈ l₁, ψ ∈ l₂) :
    BBIDerives ((BBIFormula.conjList l₂).imp (BBIFormula.conjList l₁)) := by
  induction l₁ with
  | nil =>
    exact BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIFormula.conjList_nil, BBIExtDerives.eval_toPropForm_imp,
        BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm (BBIFormula.conjList l₂)).eval v <;> rfl)
  | cons ψ tl ih =>
    have hψ : BBIDerives ((BBIFormula.conjList l₂).imp ψ) :=
      bbiDerives_conjList_imp_mem (hsub ψ List.mem_cons_self)
    have htl : BBIDerives ((BBIFormula.conjList l₂).imp (BBIFormula.conjList tl)) :=
      ih (fun χ hχ ↦ hsub χ (List.mem_cons_of_mem ψ hχ))
    have step : BBIDerives
        (((BBIFormula.conjList l₂).imp ψ).imp
          (((BBIFormula.conjList l₂).imp (BBIFormula.conjList tl)).imp
            ((BBIFormula.conjList l₂).imp (BBIFormula.conjList (ψ :: tl))))) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIFormula.conjList_cons, BBIExtDerives.eval_toPropForm_imp,
          BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm (BBIFormula.conjList l₂)).eval v <;>
          cases (BBIExtDerives.toPropForm ψ).eval v <;>
          cases (BBIExtDerives.toPropForm (BBIFormula.conjList tl)).eval v <;> rfl)
    exact .mp (.mp step hψ) htl

/-- Formula-translation soundness from `HBBI` into standard `BBI`: if
$\Gamma \vdash_{\mathbf{HBBI}} \alpha$, then
$\vdash_{\mathbf{BBI}} \bigwedge \Gamma \to \alpha$. -/
theorem HBBI_Completeness_b1 {K : Type u} {Γ : List (BBIFormula K)} {α : BBIFormula K}
    (h : HBBIDerives Γ α) : BBIDerives ((BBIFormula.conjList Γ).imp α) := by
  induction h with
  | mem hm => exact bbiDerives_conjList_imp_mem hm
  | cpc hc => exact .mp (.cpc (.k _ _)) (.cpc hc)
  | b1 Γ φ => exact .mp (.cpc (.k _ _)) (.b1 φ)
  | b2 Γ φ => exact .mp (.cpc (.k _ _)) (.b2 φ)
  | b3 Γ φ ψ => exact .mp (.cpc (.k _ _)) (.b3 φ ψ)
  | b4 Γ φ ψ χ => exact .mp (.cpc (.k _ _)) (.b4 φ ψ χ)
  | @mp Γ Δ φ ψ _ _ ih1 ih2 =>
    have hL : BBIDerives ((BBIFormula.conjList (Γ ++ Δ)).imp φ) :=
      BBIExtDerives.imp_trans
        (bbiDerives_conjList_imp_of_subset (fun _ hx ↦ List.mem_append_left Δ hx)) ih1
    have hR : BBIDerives ((BBIFormula.conjList (Γ ++ Δ)).imp (φ.imp ψ)) :=
      BBIExtDerives.imp_trans
        (bbiDerives_conjList_imp_of_subset (fun _ hx ↦ List.mem_append_right Γ hx)) ih2
    exact .mp (.mp (.cpc (.s _ _ _)) hR) hL
  | sep_mono _ _ ih1 ih2 =>
    have h1 : BBIDerives _ := .mp ih1 (.cpc .top_intro)
    have h2 : BBIDerives _ := .mp ih2 (.cpc .top_intro)
    exact .mp (.cpc (.k _ _)) (.sep_mono h1 h2)
  | wand1 _ ih =>
    have h0 : BBIDerives _ := .mp ih (.cpc .top_intro)
    exact .mp (.cpc (.k _ _)) (.wand1 h0)
  | wand2 _ ih =>
    have h0 : BBIDerives _ := .mp ih (.cpc .top_intro)
    exact .mp (.cpc (.k _ _)) (.wand2 h0)
  | perm hp _ ih =>
    exact BBIExtDerives.imp_trans
      (bbiDerives_conjList_imp_of_subset (fun _ hx ↦ hp.subset hx)) ih

private lemma hbbi_weaken_imp {K : Type u} {Γ : List (BBIFormula K)} {α β : BBIFormula K}
    (h : HBBIDerives Γ β) : HBBIDerives Γ (α.imp β) := by
  have h1 : HBBIDerives (Γ ++ []) (α.imp β) := .mp h (.cpc (.k β α))
  rwa [List.append_nil] at h1

private lemma deduction_theorem_hbbi_perm {K : Type u} {Γ₀ : List (BBIFormula K)}
    {α β : BBIFormula K} (h : HBBIDerives Γ₀ β) :
    ∀ Γ : List (BBIFormula K), Γ₀.Perm (α :: Γ) → HBBIDerives Γ (α.imp β) := by
  induction h with
  | @mem Γ₀ β hm =>
    intro Γ hperm
    rcases List.mem_cons.mp (hperm.subset hm) with rfl | hΓ
    · exact HBBIDerives.of_bbiDerives Γ (BBIExtDerives.id_imp β)
    · exact hbbi_weaken_imp (.mem hΓ)
  | cpc hc =>
    intro Γ _
    exact hbbi_weaken_imp (.cpc hc)
  | b1 _ φ =>
    intro Γ _
    exact hbbi_weaken_imp (.b1 Γ φ)
  | b2 _ φ =>
    intro Γ _
    exact hbbi_weaken_imp (.b2 Γ φ)
  | b3 _ φ ψ =>
    intro Γ _
    exact hbbi_weaken_imp (.b3 Γ φ ψ)
  | b4 _ φ ψ χ =>
    intro Γ _
    exact hbbi_weaken_imp (.b4 Γ φ ψ χ)
  | @mp Δ₁ Δ₂ γ δ h₁ h₂ ih₁ ih₂ =>
    intro Γ hperm
    have hmem : α ∈ Δ₁ ++ Δ₂ := hperm.symm.subset List.mem_cons_self
    rcases List.mem_append.mp hmem with hα₁ | hα₂
    · obtain ⟨Δ₁', hΔ₁⟩ := exists_perm_cons_of_mem hα₁
      have hcomb : (α :: (Δ₁' ++ Δ₂)).Perm (α :: Γ) := by
        simpa [List.cons_append] using (hΔ₁.append_right Δ₂).symm.trans hperm
      have hΓperm : (Δ₁' ++ Δ₂).Perm Γ := hcomb.cons_inv
      have hd₁ : HBBIDerives Δ₁' (α.imp γ) := ih₁ Δ₁' hΔ₁
      have hcomp : BBIDerives ((γ.imp δ).imp ((α.imp γ).imp (α.imp δ))) :=
        BBIExtDerives.of_propTaut (fun v ↦ by
          simp only [BBIExtDerives.eval_toPropForm_imp]
          cases (BBIExtDerives.toPropForm α).eval v <;>
            cases (BBIExtDerives.toPropForm γ).eval v <;>
            cases (BBIExtDerives.toPropForm δ).eval v <;> rfl)
      have hstep₁ : HBBIDerives (Δ₂ ++ []) ((α.imp γ).imp (α.imp δ)) :=
        .mp h₂ (lemma_HBBI_a hcomp)
      rw [List.append_nil] at hstep₁
      exact .perm hΓperm (.mp hd₁ hstep₁)
    · obtain ⟨Δ₂', hΔ₂⟩ := exists_perm_cons_of_mem hα₂
      have hcomb : (α :: (Δ₁ ++ Δ₂')).Perm (α :: Γ) := by
        have hswap : (Δ₁ ++ α :: Δ₂').Perm (α :: (Δ₁ ++ Δ₂')) :=
          List.perm_middle
        exact hswap.symm.trans ((hΔ₂.append_left Δ₁).symm.trans hperm)
      have hΓperm : (Δ₁ ++ Δ₂').Perm Γ := hcomb.cons_inv
      have hd₂ : HBBIDerives Δ₂' (α.imp (γ.imp δ)) := ih₂ Δ₂' hΔ₂
      have hflip : BBIDerives ((α.imp (γ.imp δ)).imp (γ.imp (α.imp δ))) :=
        BBIExtDerives.of_propTaut (fun v ↦ by
          simp only [BBIExtDerives.eval_toPropForm_imp]
          cases (BBIExtDerives.toPropForm α).eval v <;>
            cases (BBIExtDerives.toPropForm γ).eval v <;>
            cases (BBIExtDerives.toPropForm δ).eval v <;> rfl)
      have hstep₂ : HBBIDerives (Δ₂' ++ []) (γ.imp (α.imp δ)) :=
        .mp hd₂ (lemma_HBBI_a hflip)
      rw [List.append_nil] at hstep₂
      exact .perm hΓperm (.mp h₁ hstep₂)
  | sep_mono h₁ h₂ =>
    intro Γ _
    exact hbbi_weaken_imp (.sep_mono h₁ h₂)
  | wand1 h₀ =>
    intro Γ _
    exact hbbi_weaken_imp (.wand1 h₀)
  | wand2 h₀ =>
    intro Γ _
    exact hbbi_weaken_imp (.wand2 h₀)
  | perm hp _ ih =>
    intro Γ hperm
    exact ih Γ (hp.trans hperm)

/-- Deduction theorem for material implication in repaired `HBBI`: if
$\alpha; \Gamma \vdash_{\mathbf{HBBI}} \beta$, then
$\Gamma \vdash_{\mathbf{HBBI}} \alpha \to \beta$, proved by structural induction on the `HBBI`
derivation. -/
theorem deduction_theorem_hbbi {K : Type u} {Γ : List (BBIFormula K)} {α β : BBIFormula K}
    (h : HBBIDerives (α :: Γ) β) : HBBIDerives Γ (α.imp β) :=
  deduction_theorem_hbbi_perm h Γ (List.Perm.refl _)

/-- Detachment theorem for material implication in `HBBI`: if
$\Gamma \vdash_{\mathbf{HBBI}} \alpha \to \beta$, then $\alpha; \Gamma \vdash_{\mathbf{HBBI}}
\beta$. -/
theorem detachment_hbbi {K : Type u} {Γ : List (BBIFormula K)} {α β : BBIFormula K}
    (h : HBBIDerives Γ (α.imp β)) : HBBIDerives (α :: Γ) β :=
  .mp (.mem (Γ := [α]) List.mem_cons_self) h

/-- Biconditional deduction-detachment equivalence for material implication in `HBBI`. -/
theorem hbbi_deduction_iff {K : Type u} {Γ : List (BBIFormula K)} {α β : BBIFormula K} :
    HBBIDerives (α :: Γ) β ↔ HBBIDerives Γ (α.imp β) :=
  ⟨deduction_theorem_hbbi, detachment_hbbi⟩

/-- Every assumption context $\Gamma$ derives its finite conjunction $\bigwedge \Gamma$ in
`HBBI`. -/
theorem hbbiDerives_conjList {K : Type u} (Γ : List (BBIFormula K)) :
    HBBIDerives Γ (BBIFormula.conjList Γ) := by
  induction Γ with
  | nil => exact .cpc .top_intro
  | cons γ tl ih =>
    have hpair : BBIDerives
        ((BBIFormula.conjList tl).imp (γ.imp (BBIFormula.conjList (γ :: tl)))) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIFormula.conjList_cons, BBIExtDerives.eval_toPropForm_imp,
          BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm γ).eval v <;>
          cases (BBIExtDerives.toPropForm (BBIFormula.conjList tl)).eval v <;> rfl)
    have hstep : HBBIDerives (tl ++ []) (γ.imp (BBIFormula.conjList (γ :: tl))) :=
      .mp ih (lemma_HBBI_a hpair)
    rw [List.append_nil] at hstep
    exact .mp (.mem (Γ := [γ]) List.mem_cons_self) hstep

/-- Equivalence between `HBBI` derivability from a multiset $\Gamma$ and from the singleton
context $[\bigwedge \Gamma]$. -/
theorem hbbiDerives_iff_singleton_conjList {K : Type u} (Γ : List (BBIFormula K))
    (α : BBIFormula K) :
    HBBIDerives Γ α ↔ HBBIDerives [BBIFormula.conjList Γ] α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact detachment_hbbi (lemma_HBBI_a (HBBI_Completeness_b1 h))
  · have himp : HBBIDerives [] ((BBIFormula.conjList Γ).imp α) :=
      deduction_theorem_hbbi h
    have hder : HBBIDerives (Γ ++ []) α :=
      .mp (hbbiDerives_conjList Γ) himp
    rwa [List.append_nil] at hder

/-- Converse formula-translation bridge from standard `BBI` into `HBBI`: if
$\vdash_{\mathbf{BBI}} \bigwedge \Gamma \to \alpha$, then
$\Gamma \vdash_{\mathbf{HBBI}} \alpha$. -/
theorem HBBI_Completeness_b2 {K : Type u} {Γ : List (BBIFormula K)} {α : BBIFormula K}
    (h : BBIDerives ((BBIFormula.conjList Γ).imp α)) : HBBIDerives Γ α :=
  (hbbiDerives_iff_singleton_conjList Γ α).mpr (detachment_hbbi (lemma_HBBI_a h))

/-- Named alias for `HBBI_Completeness_b2`. -/
theorem hbbi_of_bbi_conjList_imp {K : Type u} {Γ : List (BBIFormula K)} {α : BBIFormula K}
    (h : BBIDerives ((BBIFormula.conjList Γ).imp α)) : HBBIDerives Γ α :=
  HBBI_Completeness_b2 h

/-- Equivalence between `HBBI` derivability under assumptions $\Gamma$ and `BBI` provability of
$\bigwedge \Gamma \to \alpha$. -/
theorem hbbiDerives_iff_bbiDerives_conjList {K : Type u} (Γ : List (BBIFormula K))
    (α : BBIFormula K) :
    HBBIDerives Γ α ↔ BBIDerives ((BBIFormula.conjList Γ).imp α) :=
  ⟨HBBI_Completeness_b1, HBBI_Completeness_b2⟩

/-- Local resource-model soundness of `HBBIDerives` over arbitrary relational resource frames. -/
theorem HBBIDerives.forces {K : Type u} {M : Type w} {F : ResourceFrame M} {v : K → Set M}
    {r : M} {Γ : List (BBIFormula K)} {α : BBIFormula K} (h : HBBIDerives Γ α)
    (hΓ : ∀ γ ∈ Γ, γ.Forces F v r) : α.Forces F v r := by
  have hval := (BBIDerives.validInModel (F := F) (v := v) (HBBI_Completeness_b1 h)) r
  rw [BBIFormula.forces_imp, BBIFormula.forces_conjList] at hval
  exact hval hΓ

/-- Soundness and completeness of `HBBIDerives` with respect to local semantic entailment over
relational resource frames. -/
theorem hbbi_complete {K : Type u} (Γ : List (BBIFormula K)) (α : BBIFormula K) :
    (∀ (M : Type u) (F : ResourceFrame M) (v : K → Set M) (r : M),
        (∀ γ ∈ Γ, γ.Forces F v r) → α.Forces F v r) ↔
      HBBIDerives Γ α :=
  (bbi_semEntails_list_iff Γ α).trans (hbbiDerives_iff_bbiDerives_conjList Γ α).symm

/-- Stability of the Gödel-style embedding `toBBI` under finite multisets of assumptions:
$\Gamma \vdash_{\mathbf{HS4}} \alpha$ iff $t(\Gamma) \vdash_{\mathbf{HBBI}} t(\alpha)$. -/
theorem hs4_iff_hbbi {K : Type u} (Γ : List (ModalFormula K)) (α : ModalFormula K) :
    HS4Derives Γ α ↔ HBBIDerives (Γ.map toBBI) (toBBI α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs4 : S4Derives ((ModalFormula.conjList Γ).imp α) := lemma_HS4_b.mp h
    have hbbi0 : BBIDerives (toBBI ((ModalFormula.conjList Γ).imp α)) := toBBI_sound hs4
    rw [toBBI_imp, toBBI_conjList] at hbbi0
    have hhbbi0 : HBBIDerives [] ((BBIFormula.conjList (Γ.map toBBI)).imp (toBBI α)) :=
      lemma_HBBI_a hbbi0
    have hhbbi1 : HBBIDerives [BBIFormula.conjList (Γ.map toBBI)] (toBBI α) :=
      detachment_hbbi hhbbi0
    exact (hbbiDerives_iff_singleton_conjList (Γ.map toBBI) (toBBI α)).mpr hhbbi1
  · have hbbi0 : BBIDerives ((BBIFormula.conjList (Γ.map toBBI)).imp (toBBI α)) :=
      HBBI_Completeness_b1 h
    rw [← toBBI_conjList, ← toBBI_imp] at hbbi0
    have hs4 : S4Derives ((ModalFormula.conjList Γ).imp α) := toBBI_faithful hbbi0
    have hhs40 : HS4Derives [] ((ModalFormula.conjList Γ).imp α) := lemma_HS4_a hs4
    have hhs41 : HS4Derives [ModalFormula.conjList Γ] α := hs4_detachment hhs40
    exact (hs4Derives_iff_singleton_conjList Γ α).mpr hhs41

/-- In repaired `HBBI`, the atomic assumption `[p_0]` does not derive `t(□ p_0)`, separating
`HBBIDerives` from `HBBIRawDerives`. -/
theorem not_hbbiDerives_box_var_of_var :
    ¬ HBBIDerives [BBIFormula.var 0] (toBBI (ModalFormula.var 0).box) :=
  fun h ↦ not_bbiDerives_conjList_var_imp_box_var (HBBI_Completeness_b1 h)

/-- Non-trivial modal assumption reasoning in `HS4`: `[□ p_k] ⊢_{HS4} p_k`. -/
theorem hs4Derives_var_of_box_var {K : Type u} (k : K) :
    HS4Derives [(ModalFormula.var k).box] (ModalFormula.var k) := by
  have h : HS4Derives ([(ModalFormula.var k).box] ++ []) (ModalFormula.var k) :=
    .mp (.mem (Γ := [(ModalFormula.var k).box]) List.mem_cons_self) (.axT [] (.var k))
  rwa [List.append_nil] at h

/-- Non-trivial bunched assumption reasoning in repaired `HBBI`: `[t(□ p_k)] ⊢_{HBBI} p_k`. -/
theorem hbbiDerives_var_of_box_var {K : Type u} (k : K) :
    HBBIDerives [toBBI (ModalFormula.var k).box] (BBIFormula.var k) :=
  (hs4_iff_hbbi [(ModalFormula.var k).box] (.var k)).mp (hs4Derives_var_of_box_var k)

end HBBIRepairedSystem

end Papers.arxiv_2608_07203
