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

public import Papers.arxiv_2608_07203.HybridCompleteness

/-!
# Hybrid Embedding Theorem, Conservativity Criterion, and Failure Modes

This module formalizes Section 6.1 (Theorem 6.1, `main_archive_version.tex` L865–875) of
Daniele Sansoni and Ranald Clouston, "Embedding Modal Logics into Logics of Bunched Implications"
(`arXiv:2608.07203v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hyS4ExtDerives_insert_iff_of_derives`: cut-elimination for extra axioms derivable in
  `HyS4ExtDerives Ax`.
- `hy_embedding_sound`, `hy_embedding_sound_of_hyS4`: valid forward soundness direction of the
  hybrid generalised embedding under `HyS4ExtDerives Ax (hyToModal β)` and
  `HyS4Derives (hyToModal β)` when `N` is infinite.
- `hy_embedding_iff_of_conservative`, `hy_embedding_iff_of_validOnStrictRootedPreorder`: exact
  conservativity characterization for the hybrid embedding and unconditional equivalence for base
  extensions valid on strict rooted preorder resource frames `ResourceFrame.ofStrictRootedPreorder`.
- `not_hy_embedding_literal_precond`, `not_hy_embedding_nonconservative`,
  `not_hyBBIExt_faithful_pure`: compiling counterexamples analyzing the three distinct failure
  modes of the unrestricted biconditional in Theorem 6.1.

## Source correspondence

- `main_archive_version.tex` (Section 6.1, Theorem 6.1, L865–875):
  `hy_embedding_sound`, `hy_embedding_iff_of_conservative`,
  `hy_embedding_iff_of_validOnStrictRootedPreorder`, and the discrepancy counterexamples below.

## Formalization Notes

Theorem 6.1 (`main_archive_version.tex` L865–875) states that if
$\vdash_{\mathbf{S4}_{\mathcal{H}(@)} + \alpha} [\beta]'$, then
$\vdash_{\mathbf{S4}_{\mathcal{H}(@)} + Ax + [\beta]'} \alpha \iff
\vdash_{\mathbf{HyBBI} + t(Ax) + \beta} t(\alpha)$. There are three distinct issues in the
unrestricted claim:
1. Under the literal side condition $\vdash_{\mathbf{S4}_{\mathcal{H}(@)} + \alpha} [\beta]'$,
   taking $\alpha = \bot$ and $\beta = @_0(p_0 * \neg p_0)$ satisfies the precondition and derives
   $\alpha$ from $[\beta]'$, while $\nvdash_{\mathbf{HyBBI} + \beta} t(\alpha)$ as shown on a
   3-element non-deterministic resource frame (`not_hy_embedding_literal_precond`).
2. Even when $\vdash_{\mathbf{S4}_{\mathcal{H}(@)}} [\beta]'$ and $Ax = \varnothing$, taking
   $\beta = (p_0 * \top) \to p_0$ and $\alpha = p_0 \to \Box p_0$ gives
   $\vdash_{\mathbf{HyBBI} + \beta} t(\alpha)$ whereas
   $\nvdash_{\mathbf{S4}_{\mathcal{H}(@)} + [\beta]'} \alpha$ (`not_hy_embedding_nonconservative`).
3. Unlike non-hybrid `S4`, even when $\beta = \top$ and $Ax$ is a pure nominal axiom (weak
   connectedness from nominal `0`), `HyBBI + t(Ax)` derives `t(φ)` for an incomparable cospan
   formula `φ` refuted on a 3-world cospan frame (`not_hyBBIExt_faithful_pure`), because every
   `ResourceFrame` forces a common unit below connected resources.
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section HybridEmbeddingGeneral

/-- Adjoining an axiom `ψ` already derivable in `HyS4ExtDerives Ax` does not change derivability
in `HyS4ExtDerives`. -/
theorem hyS4ExtDerives_insert_iff_of_derives {K : Type u} {N : Type v}
    {Ax : Set (HyModalFormula K N)} {ψ φ : HyModalFormula K N}
    (hψ : HyS4ExtDerives Ax ψ) :
    HyS4ExtDerives (insert ψ Ax) φ ↔ HyS4ExtDerives Ax φ := by
  refine ⟨fun h ↦ ?_, HyS4ExtDerives.mono (Set.subset_insert ψ Ax)⟩
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm =>
    rcases Set.mem_insert_iff.mp hm with rfl | hAx
    · exact hψ
    · exact .ax_mem hAx
  | axK a b => exact .axK a b
  | axDia_mp a => exact .axDia_mp a
  | axDia_mpr a => exact .axDia_mpr a
  | axAtK i a b => exact .axAtK i a b
  | axAtNeg i a => exact .axAtNeg i a
  | axAtSelf i => exact .axAtSelf i
  | axAtIdemp i j a => exact .axAtIdemp i j a
  | axNomAgree i a => exact .axNomAgree i a
  | axDiaAt i a => exact .axDiaAt i a
  | axReflNom i => exact .axReflNom i
  | axTransNom i j k => exact .axTransNom i j k
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | subst σ _ ih => exact .subst σ ih
  | nec _ ih => exact .nec ih
  | genAt i _ ih => exact .genAt i ih
  | name hn _ ih => exact .name hn ih
  | boundedGen hne hn _ ih => exact .boundedGen hne hn ih

/-- Valid forward soundness direction of the hybrid generalised embedding under `[Infinite N]`: if
`HyS4ExtDerives Ax (hyToModal β)`, then every theorem of `HyS4ExtDerives (insert (hyToModal β) Ax)`
maps under `hyToBBI` into `HyBBIExtDerives (insert β (hyToBBI '' Ax))`. -/
theorem hy_embedding_sound {K : Type u} {N : Type v} [Infinite N]
    {Ax : Set (HyModalFormula K N)} {β : HyBBIFormula K N} {α : HyModalFormula K N}
    (hβ : HyS4ExtDerives Ax (hyToModal β))
    (h : HyS4ExtDerives (insert (hyToModal β) Ax) α) :
    HyBBIExtDerives (insert β (hyToBBI '' Ax)) (hyToBBI α) :=
  HyBBIExtDerives.mono (Set.subset_insert β _)
    (hyToBBI_sound_ext ((hyS4ExtDerives_insert_iff_of_derives hβ).mp h))

/-- Specialization of `hy_embedding_sound` under the base condition `HyS4Derives (hyToModal β)`. -/
theorem hy_embedding_sound_of_hyS4 {K : Type u} {N : Type v} [Infinite N]
    (Ax : Set (HyModalFormula K N)) {β : HyBBIFormula K N} {α : HyModalFormula K N}
    (hβ : HyS4Derives (hyToModal β))
    (h : HyS4ExtDerives (insert (hyToModal β) Ax) α) :
    HyBBIExtDerives (insert β (hyToBBI '' Ax)) (hyToBBI α) :=
  hy_embedding_sound (HyS4ExtDerives.mono (Set.empty_subset Ax) hβ) h

/-- Exact conservativity characterization of the hybrid generalised embedding: under
`HyS4ExtDerives Ax (hyToModal β)`, the biconditional holds for all hybrid modal formulas `α` iff
every `HyBBIExtDerives (insert β (hyToBBI '' Ax))`-provable translated formula `hyToBBI ψ` is
already derivable in `HyS4ExtDerives Ax`. -/
theorem hy_embedding_iff_of_conservative {K : Type u} {N : Type v} [Infinite N]
    {Ax : Set (HyModalFormula K N)} {β : HyBBIFormula K N}
    (hβ : HyS4ExtDerives Ax (hyToModal β)) :
    (∀ α : HyModalFormula K N,
      HyS4ExtDerives (insert (hyToModal β) Ax) α ↔
        HyBBIExtDerives (insert β (hyToBBI '' Ax)) (hyToBBI α)) ↔
      (∀ ψ : HyModalFormula K N,
        HyBBIExtDerives (insert β (hyToBBI '' Ax)) (hyToBBI ψ) → HyS4ExtDerives Ax ψ) := by
  refine ⟨fun hiff ψ hder ↦ ?_, fun hcons α ↦ ⟨hy_embedding_sound hβ, fun hder ↦ ?_⟩⟩
  · exact (hyS4ExtDerives_insert_iff_of_derives hβ).mp ((hiff ψ).mpr hder)
  · exact HyS4ExtDerives.mono (Set.subset_insert _ _) (hcons α hder)

/-- For `Ax = ∅`, full hybrid embedding equivalence
`HyS4ExtDerives {hyToModal β} α ↔ HyBBIExtDerives {β} (hyToBBI α)` holds unconditionally whenever
`HyS4Derives (hyToModal β)` and `β` is valid on `ResourceFrame.ofStrictRootedPreorder R` for
every reflexive-transitive frame `(W, R)`. -/
theorem hy_embedding_iff_of_validOnStrictRootedPreorder {K : Type u} {N : Type v} [Infinite N]
    {β : HyBBIFormula K N} (hβ : HyS4Derives (hyToModal β))
    (hvalid : ∀ (W : Type (max u v)) (R : SetRel W W) [R.IsRefl] [R.IsTrans],
      β.ValidOnFrame (ResourceFrame.ofStrictRootedPreorder R))
    (α : HyModalFormula K N) :
    HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula K N)) α ↔
      HyBBIExtDerives ({β} : Set (HyBBIFormula K N)) (hyToBBI α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := hy_embedding_sound_of_hyS4 ∅ hβ (by simpa using h)
    simpa using h'
  · have hs4 : HyS4Derives α := by
      refine hyS4Derives_complete fun W R _ _ V ρ w ↦ ?_
      let F : ResourceFrame (Option W) := ResourceFrame.ofStrictRootedPreorder R
      have hAx : ∀ γ ∈ ({β} : Set (HyBBIFormula K N)),
          ∀ ρ' : N → Option W, γ.ValidInModel F (fun k ↦ some '' V k) ρ' := by
        rintro γ rfl ρ'
        exact hvalid W R (fun k ↦ some '' V k) ρ'
      have hfor := HyBBIExtDerives.validInModel F (fun k ↦ some '' V k) hAx h (some ∘ ρ) (some w)
      rw [forces_hyToBBI_iff_satisfies_inducedS4Rel, inducedS4Rel_ofStrictRootedPreorder,
        satisfies_strictRootedRel_some] at hfor
      exact hfor
    exact HyS4ExtDerives.mono (Set.empty_subset _) hs4

end HybridEmbeddingGeneral

section HybridEmbeddingCounterexamples

/-- Counterexample 1 to the hybrid generalised embedding: under the precondition
`HyS4ExtDerives {α} (hyToModal β)`, taking $\alpha = \bot$ and $\beta = @_0 (p_0 * \neg p_0)$
satisfies `HyS4ExtDerives {α} (hyToModal β)` and `HyS4ExtDerives {hyToModal β} α`, while
`¬ HyBBIExtDerives {β} (hyToBBI α)` by refutation on `threeElemNonDetFrame`. -/
theorem not_hy_embedding_literal_precond :
    HyS4ExtDerives ({HyModalFormula.bot} : Set (HyModalFormula ℕ ℕ))
        (hyToModal (HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg))) ∧
      HyS4ExtDerives
        ({hyToModal (HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg))} :
          Set (HyModalFormula ℕ ℕ)) .bot ∧
      ¬ HyBBIExtDerives
        ({HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg)} :
          Set (HyBBIFormula ℕ ℕ)) (hyToBBI .bot) := by
  let β : HyBBIFormula ℕ ℕ :=
    HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg)
  have hpre : HyS4ExtDerives ({HyModalFormula.bot} : Set (HyModalFormula ℕ ℕ)) (hyToModal β) :=
    .mp (.cpc (.bot_elim _)) (.ax_mem rfl)
  have hs4 : HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula ℕ ℕ)) .bot := by
    have hmem : HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula ℕ ℕ))
        (.at 0 ((HyModalFormula.var 0).and (HyModalFormula.var 0).neg)) :=
      .ax_mem rfl
    have hbotAt : HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula ℕ ℕ))
        ((HyModalFormula.at 0 ((HyModalFormula.var 0).and (HyModalFormula.var 0).neg)).imp
          (.at 0 .bot)) :=
      HyS4ExtDerives.at_imp 0 (HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
          HyS4ExtDerives.eval_toPropForm_neg, HyS4ExtDerives.eval_toPropForm_var,
          HyS4ExtDerives.eval_toPropForm_bot]
        cases v (HyModalFormula.var 0) <;> rfl)
    exact .name (by simp) (.mp hbotAt hmem)
  have hnot : ¬ HyBBIExtDerives ({β} : Set (HyBBIFormula ℕ ℕ)) (hyToBBI .bot) := by
    intro hder
    let v : ℕ → Set (Option Bool) := fun _ ↦ {some true}
    have hAx : ∀ γ ∈ ({β} : Set (HyBBIFormula ℕ ℕ)),
        ∀ ρ : ℕ → Option Bool, γ.ValidInModel threeElemNonDetFrame v ρ := by
      rintro γ rfl ρ r
      simp only [β, HyBBIFormula.forces_at, HyBBIFormula.forces_sepConj,
        HyBBIFormula.forces_var, HyBBIFormula.forces_neg]
      exact ⟨some true, some false,
        Or.inr (Or.inr ⟨Option.some_ne_none true, Option.some_ne_none false⟩),
        Set.mem_singleton (some true), fun hmem ↦ Bool.noConfusion (Option.some.inj hmem)⟩
    exact HyBBIExtDerives.validInModel threeElemNonDetFrame v hAx hder (fun _ ↦ none) none
  exact ⟨hpre, hs4, hnot⟩

/-- Counterexample 2 to the hybrid generalised embedding: even when
`HyS4Derives (hyToModal β)` and `Ax = ∅`, taking $\beta = (p_0 * \top) \to p_0$ and
$\alpha = p_0 \to \Box p_0$ yields `HyBBIExtDerives {β} (hyToBBI α)` while
`¬ HyS4ExtDerives {hyToModal β} α`. -/
theorem not_hy_embedding_nonconservative :
    HyS4Derives (hyToModal (((HyBBIFormula.var (N := ℕ) 0).sepConj .top).imp (.var 0))) ∧
      HyBBIExtDerives ({((HyBBIFormula.var (N := ℕ) 0).sepConj .top).imp (.var 0)} :
          Set (HyBBIFormula ℕ ℕ))
        (hyToBBI ((HyModalFormula.var 0).imp (HyModalFormula.var 0).box)) ∧
      ¬ HyS4ExtDerives
        ({hyToModal (((HyBBIFormula.var (N := ℕ) 0).sepConj .top).imp (.var 0))} :
          Set (HyModalFormula ℕ ℕ))
        ((HyModalFormula.var 0).imp (HyModalFormula.var 0).box) := by
  let α : HyModalFormula ℕ ℕ := (HyModalFormula.var 0).imp (HyModalFormula.var 0).box
  let β : HyBBIFormula ℕ ℕ := ((HyBBIFormula.var 0).sepConj .top).imp (.var 0)
  have hβ : HyS4Derives (hyToModal β) := by
    simp only [β, hyToModal_imp, hyToModal_sepConj, hyToModal_var, hyToModal_top]
    exact HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
        HyS4ExtDerives.eval_toPropForm_top, HyS4ExtDerives.eval_toPropForm_var]
      cases v (HyModalFormula.var 0) <;> rfl
  have hbbi : HyBBIExtDerives ({β} : Set (HyBBIFormula ℕ ℕ)) (hyToBBI α) :=
    .wand2 (.ax_mem rfl)
  have hnot : ¬ HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula ℕ ℕ)) α := by
    intro hder
    have hs4 : HyS4Derives α := (hyS4ExtDerives_insert_iff_of_derives hβ).mp (by simpa using hder)
    let R : SetRel Bool Bool := Set.univ
    have : R.IsRefl := ⟨fun _ ↦ trivial⟩
    have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ trivial⟩
    have hval := HyS4ExtDerives.validOnFrame R hs4 (fun _ ↦ {false}) (fun _ ↦ false) false
    simp only [α, HyModalFormula.satisfies_imp, HyModalFormula.satisfies_var,
      HyModalFormula.satisfies_box] at hval
    exact Bool.noConfusion (hval rfl true trivial)
  exact ⟨hβ, hbbi, hnot⟩

private theorem hyBBI_at_sepConj_nom_imp_at_septraction {K : Type u} {N : Type v}
    {Ax : Set (HyBBIFormula K N)} (c k k' : N) :
    HyBBIExtDerives Ax
      ((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).imp
        (.at k ((HyBBIFormula.nom k').septraction (.nom c)))) := by
  let W : HyBBIFormula K N := (HyBBIFormula.nom k').magicWand (HyBBIFormula.nom c).neg
  have hWand : HyBBIExtDerives Ax ((W.sepConj (.nom k')).imp (HyBBIFormula.nom c).neg) :=
    .wand1 (HyBBIExtDerives.id W)
  have hAtWand : HyBBIExtDerives Ax
      ((HyBBIFormula.at c (W.sepConj (.nom k'))).imp (.at c (HyBBIFormula.nom c).neg)) :=
    HyBBIExtDerives.at_imp c hWand
  have hNegC : HyBBIExtDerives Ax ((HyBBIFormula.at c (HyBBIFormula.nom c).neg).imp .bot) := by
    have hSelf : HyBBIExtDerives Ax (.at c (.nom c)) := .axAtSelf c
    have hNeg := HyBBIExtDerives.axAtNeg (Ax := Ax) c (.nom c)
    have step : HyBBIExtDerives Ax
        (((HyBBIFormula.at c (.nom c)).iff (HyBBIFormula.at c (HyBBIFormula.nom c).neg).neg).imp
          ((HyBBIFormula.at c (.nom c)).imp
            ((HyBBIFormula.at c (HyBBIFormula.nom c).neg).imp .bot))) :=
      HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
          HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_at,
          HyBBIExtDerives.eval_toPropForm_bot]
        cases v (HyBBIFormula.at c (.nom c)) <;>
          cases v (HyBBIFormula.at c (HyBBIFormula.nom c).neg) <;> rfl
    exact .mp (.mp step hNeg) hSelf
  have hPaste : HyBBIExtDerives Ax
      (((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).and (.at k W)).imp
        (.at c (W.sepConj (.nom k')))) := by
    have hSelfK' : HyBBIExtDerives Ax (.at k' (.nom k')) := .axAtSelf k'
    have hAnd : HyBBIExtDerives Ax
        (((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).and (.at k W)).imp
          ((((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).and (.at k W)).and
            (HyBBIFormula.at k' (.nom k'))))) :=
      HyBBIExtDerives.imp_and (HyBBIExtDerives.id _)
        (.mp (.cpc (.k (HyBBIFormula.at k' (.nom k')) _)) hSelfK')
    exact HyBBIExtDerives.imp_trans hAnd (.axPasteSep c k k' W (.nom k'))
  have hBot : HyBBIExtDerives Ax
      (((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).and (.at k W)).imp .bot) :=
    HyBBIExtDerives.imp_trans hPaste (HyBBIExtDerives.imp_trans hAtWand hNegC)
  have hToNot : HyBBIExtDerives Ax
      ((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).imp
        (HyBBIFormula.at k W).neg) := by
    have step : HyBBIExtDerives Ax
        ((((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).and (.at k W)).imp .bot).imp
          ((HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))).imp
            (HyBBIFormula.at k W).neg)) :=
      HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_and,
          HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_bot,
          HyBBIExtDerives.eval_toPropForm_at]
        cases v (HyBBIFormula.at c ((HyBBIFormula.nom k).sepConj (.nom k'))) <;>
          cases v (HyBBIFormula.at k W) <;> rfl
    exact .mp step hBot
  have hAtNeg : HyBBIExtDerives Ax ((HyBBIFormula.at k W).neg.imp (.at k W.neg)) := by
    have hNeg := HyBBIExtDerives.axAtNeg (Ax := Ax) k W
    have step : HyBBIExtDerives Ax
        (((HyBBIFormula.at k W).iff (HyBBIFormula.at k W.neg).neg).imp
          ((HyBBIFormula.at k W).neg.imp (.at k W.neg))) :=
      HyBBIExtDerives.of_propTaut fun v ↦ by
        simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_iff,
          HyBBIExtDerives.eval_toPropForm_neg, HyBBIExtDerives.eval_toPropForm_at]
        cases v (HyBBIFormula.at k W) <;> cases v (HyBBIFormula.at k W.neg) <;> rfl
    exact .mp step hNeg
  exact HyBBIExtDerives.imp_trans hToNot hAtNeg

private theorem hyBBI_at_and_intro {K : Type u} {N : Type v} {Ax : Set (HyBBIFormula K N)}
    (i : N) (A B : HyBBIFormula K N) :
    HyBBIExtDerives Ax (((HyBBIFormula.at i A).and (.at i B)).imp (.at i (A.and B))) := by
  have h0 : HyBBIExtDerives Ax (A.imp (B.imp (A.and B))) :=
    HyBBIExtDerives.of_propTaut fun v ↦ by
      simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_and]
      cases (HyBBIExtDerives.toPropForm A).eval v <;>
        cases (HyBBIExtDerives.toPropForm B).eval v <;> rfl
  exact HyBBIExtDerives.uncurry
    (HyBBIExtDerives.imp_trans (HyBBIExtDerives.at_imp i h0) (.axAtK i B (A.and B)))

private theorem hyBBI_unit_push_septraction {K : Type u} {N : Type v}
    {Ax : Set (HyBBIFormula K N)} (k c : N) :
    HyBBIExtDerives Ax
      (((((HyBBIFormula.unitI.and (.nom k)).sepConj .top).and
          (HyBBIFormula.septraction .top (.nom c)))).imp
        (HyBBIFormula.septraction .top
          (((HyBBIFormula.unitI.and (.nom k)).sepConj .top).and (.nom c)))) :=
  HyBBIExtDerives.of_bbiValid
    (φ := ((((BBIFormula.unitI.and (.var (.nom k))).sepConj .top).and
        (BBIFormula.septraction .top (.var (.nom c))))).imp
      (BBIFormula.septraction .top
        (((BBIFormula.unitI.and (.var (.nom k))).sepConj .top).and (.var (.nom c)))))
    fun _ F v r ↦ by
      simp only [BBIFormula.forces_imp, BBIFormula.forces_and, BBIFormula.forces_sepConj,
        BBIFormula.forces_unitI, BBIFormula.forces_top, BBIFormula.forces_septraction,
        BBIFormula.forces_var]
      rintro ⟨⟨a, _, _, ⟨rfl, hk⟩, _⟩, r₁, r₂, hrel, _, hc⟩
      exact ⟨r₁, r₂, hrel, trivial, ⟨F.e, r₂, (F.identity r₂ r₂).mpr rfl, ⟨rfl, hk⟩, trivial⟩, hc⟩

private theorem hyBBI_unit_merge {K : Type u} {N : Type v} {Ax : Set (HyBBIFormula K N)}
    (k₁ k₂ : N) :
    HyBBIExtDerives Ax
      (((((HyBBIFormula.unitI.and (.nom k₁)).sepConj .top).and
          ((HyBBIFormula.unitI.and (.nom k₂)).sepConj .top))).imp
        ((HyBBIFormula.unitI.and ((HyBBIFormula.nom k₁).and (.nom k₂))).sepConj .top)) :=
  HyBBIExtDerives.of_bbiValid
    (φ := ((((BBIFormula.unitI.and (.var (.nom k₁))).sepConj .top).and
        ((BBIFormula.unitI.and (.var (.nom k₂))).sepConj .top))).imp
      ((BBIFormula.unitI.and ((BBIFormula.var (.nom k₁)).and (.var (.nom k₂)))).sepConj .top))
    fun _ F v r ↦ by
      simp only [BBIFormula.forces_imp, BBIFormula.forces_and, BBIFormula.forces_sepConj,
        BBIFormula.forces_unitI, BBIFormula.forces_top, BBIFormula.forces_var]
      rintro ⟨⟨_, _, _, ⟨rfl, hk₁⟩, _⟩, _, _, _, ⟨rfl, hk₂⟩, _⟩
      exact ⟨F.e, r, (F.identity r r).mpr rfl, ⟨rfl, hk₁, hk₂⟩, trivial⟩

private theorem hyBBI_at_unit_split_to_at_septraction {Ax : Set (HyBBIFormula ℕ ℕ)}
    (i e w : ℕ) :
    HyBBIExtDerives Ax
      ((((HyBBIFormula.at i ((HyBBIFormula.nom e).sepConj (.nom w))).and (.at e .unitI)).and
          (.at w (.nom i))).imp
        ((HyBBIFormula.at i ((HyBBIFormula.unitI.and (.nom e)).sepConj .top)).and
          (.at e (HyBBIFormula.septraction .top (.nom i))))) := by
  let P : HyBBIFormula ℕ ℕ :=
    ((HyBBIFormula.at i ((HyBBIFormula.nom e).sepConj (.nom w))).and (.at e .unitI)).and
      (.at w (.nom i))
  have hSplit : HyBBIExtDerives Ax
      (P.imp (.at i ((HyBBIFormula.unitI.and (.nom e)).sepConj .top))) := by
    have hIntro : HyBBIExtDerives Ax
        (((HyBBIFormula.at e .unitI).and (.at e (.nom e))).imp
          (.at e (HyBBIFormula.unitI.and (.nom e)))) := by
      have h0 : HyBBIExtDerives Ax
          ((HyBBIFormula.unitI : HyBBIFormula ℕ ℕ).imp
            ((HyBBIFormula.nom e).imp (HyBBIFormula.unitI.and (.nom e)))) :=
        HyBBIExtDerives.of_propTaut fun v ↦ by
          simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_unitI,
            HyBBIExtDerives.eval_toPropForm_nom, HyBBIExtDerives.eval_toPropForm_and]
          cases v .unitI <;> cases v (.nom e) <;> rfl
      exact HyBBIExtDerives.uncurry
        (HyBBIExtDerives.imp_trans (HyBBIExtDerives.at_imp e h0)
          (.axAtK e (.nom e) (HyBBIFormula.unitI.and (.nom e))))
    have hE : HyBBIExtDerives Ax (P.imp (.at e (HyBBIFormula.unitI.and (.nom e)))) :=
      HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.imp_and
          (HyBBIExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_right _ _)))
          (.mp (.cpc (.k (.at e (.nom e)) P)) (.axAtSelf e)))
        hIntro
    have hTop : HyBBIExtDerives Ax (P.imp (.at w .top)) :=
      .mp (.cpc (.k (.at w .top) P)) (.genAt w HyBBIExtDerives.top_intro)
    have hPair : HyBBIExtDerives Ax
        (P.imp ((HyBBIFormula.at i ((HyBBIFormula.nom e).sepConj (.nom w))).and
          (.at e (HyBBIFormula.unitI.and (.nom e))))) :=
      HyBBIExtDerives.imp_and
        (HyBBIExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_left _ _))) hE
    exact HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and hPair hTop)
      (.axPasteSep i e w (HyBBIFormula.unitI.and (.nom e)) .top)
  have hSept : HyBBIExtDerives Ax
      (P.imp (.at e (HyBBIFormula.septraction .top (.nom i)))) := by
    have h1 : HyBBIExtDerives Ax (P.imp (.at e ((HyBBIFormula.nom w).septraction (.nom i)))) :=
      HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_left _ _)))
        (hyBBI_at_sepConj_nom_imp_at_septraction i e w)
    have h2 : HyBBIExtDerives Ax (P.imp (.at w .top)) :=
      .mp (.cpc (.k (.at w .top) P)) (.genAt w HyBBIExtDerives.top_intro)
    have h3 : HyBBIExtDerives Ax (P.imp (.at i (.nom i))) :=
      .mp (.cpc (.k (.at i (.nom i)) P)) (.axAtSelf i)
    exact HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and (HyBBIExtDerives.imp_and h1 h2) h3)
      (.axPasteSept e w i .top (.nom i))
  exact HyBBIExtDerives.imp_and hSplit hSept

private theorem hyBBI_unit_push_at_two {Ax : Set (HyBBIFormula ℕ ℕ)} (i k a b : ℕ)
    (hab : a ≠ b) (hka : a ≠ k) (hkb : b ≠ k) (hai : a ≠ i) (hbi : b ≠ i)
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) :
    HyBBIExtDerives Ax
      ((HyBBIFormula.at i
          (HyBBIFormula.septraction .top
            (((HyBBIFormula.unitI.and (.nom k)).sepConj .top).and (.nom 2)))).imp
        (.at 2 ((HyBBIFormula.unitI.and (.nom k)).sepConj .top))) := by
  let U : HyBBIFormula ℕ ℕ := (HyBBIFormula.unitI.and (.nom k)).sepConj .top
  have hPrem' : HyBBIExtDerives Ax
      ((((HyBBIFormula.at i ((HyBBIFormula.nom a).septraction (.nom b))).and (.at a .top)).and
          (.at b (U.and (.nom 2)))).imp (.at 2 U)) := by
    let Q := ((HyBBIFormula.at i ((HyBBIFormula.nom a).septraction (.nom b))).and
      (.at a .top)).and (.at b (U.and (.nom 2)))
    have hB : HyBBIExtDerives Ax (Q.imp (.at b (U.and (.nom 2)))) := .cpc (.and_right _ _)
    have hB2 : HyBBIExtDerives Ax (Q.imp (.at b (.nom 2))) :=
      HyBBIExtDerives.imp_trans hB (HyBBIExtDerives.at_imp b (.cpc (.and_right _ _)))
    have hBU : HyBBIExtDerives Ax (Q.imp (.at b U)) :=
      HyBBIExtDerives.imp_trans hB (HyBBIExtDerives.at_imp b (.cpc (.and_left _ _)))
    have h2B : HyBBIExtDerives Ax (Q.imp (.at 2 (.nom b))) :=
      HyBBIExtDerives.imp_trans hB2 (.axAtSymm b 2)
    exact HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and h2B hBU) (.axAtTrans 2 b U)
  exact .sr2 hab (by simp) (by simp [hka, ha2]) (by simp [hka, ha2]) hai
    (by simp) (by simp [hkb, hb2]) (by simp [hkb, hb2]) hbi hPrem'

private lemma not_hyBBIExt_faithful_pure_modal :
    ¬ HyS4ExtDerives
      ({((HyModalFormula.at 0 (.dia (.nom 1))).and (.at 0 (.dia (.nom 2)))).imp
          ((HyModalFormula.at 1 (.dia (.nom 2))).or (.at 2 (.dia (.nom 1))))} :
        Set (HyModalFormula ℕ ℕ))
      (((HyModalFormula.at 0 (.dia (.nom 2))).and (.at 1 (.dia (.nom 2)))).imp
        ((HyModalFormula.at 0 (.dia (.nom 1))).or (.at 1 (.dia (.nom 0))))) := by
  intro hder
  let axWeakConn : HyModalFormula ℕ ℕ :=
    ((HyModalFormula.at 0 (.dia (.nom 1))).and (.at 0 (.dia (.nom 2)))).imp
      ((HyModalFormula.at 1 (.dia (.nom 2))).or (.at 2 (.dia (.nom 1))))
  let R : SetRel (Fin 3) (Fin 3) := {p | p.1 = p.2 ∨ p.2 = 2}
  have : R.IsRefl := ⟨fun _ ↦ Or.inl rfl⟩
  have : R.IsTrans := ⟨by
    rintro a b c (hab | hb2) (hbc | hc2)
    · have hEq : a = b := hab
      exact hEq ▸ Or.inl hbc
    · exact Or.inr hc2
    · have hEq : b = c := hbc
      exact Or.inr (hEq ▸ hb2)
    · exact Or.inr hc2⟩
  have hAx : ∀ α ∈ ({axWeakConn} : Set (HyModalFormula ℕ ℕ)),
      ∀ ρ : ℕ → Fin 3, α.ValidInModel R (fun _ ↦ ∅) ρ := by
    rintro α rfl ρ _
    simp only [axWeakConn, HyModalFormula.satisfies_imp, HyModalFormula.satisfies_and,
      HyModalFormula.satisfies_or, HyModalFormula.satisfies_at, HyModalFormula.satisfies_dia,
      HyModalFormula.satisfies_nom]
    rintro ⟨⟨_, h01, rfl⟩, ⟨_, h02, rfl⟩⟩
    rcases h01 with hEq01 | h1is2 <;> rcases h02 with hEq02 | h2is2
    · exact Or.inl ⟨ρ 2, Or.inl (hEq01.symm.trans hEq02), rfl⟩
    · exact Or.inl ⟨ρ 2, Or.inr h2is2, rfl⟩
    · exact Or.inr ⟨ρ 1, Or.inr h1is2, rfl⟩
    · exact Or.inl ⟨ρ 2, Or.inl (h1is2.trans h2is2.symm), rfl⟩
  let ρ0 : ℕ → Fin 3 := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 2
  have hval := HyS4ExtDerives.validInModel R (fun _ ↦ ∅) hAx hder ρ0 0
  simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_and,
    HyModalFormula.satisfies_or, HyModalFormula.satisfies_at, HyModalFormula.satisfies_dia,
    HyModalFormula.satisfies_nom] at hval
  rcases hval ⟨⟨2, Or.inr rfl, rfl⟩, ⟨2, Or.inr rfl, rfl⟩⟩ with
      ⟨_, hrel, heq⟩ | ⟨_, hrel, heq⟩
  · simp [R, ρ0, ← heq] at hrel
  · simp [R, ρ0, ← heq] at hrel

/-- Counterexample 3 to the hybrid generalised embedding: even with $\beta = \top$ and a pure
nominal axiom `Ax` expressing weak connectedness from nominal `0`,
`HyBBIExtDerives (hyToBBI '' Ax) (hyToBBI φ)` holds for the incomparable cospan formula `φ`
refuted on a 3-world cospan frame in `HyS4ExtDerives`. -/
theorem not_hyBBIExt_faithful_pure :
    HyBBIExtDerives
        (hyToBBI ''
          ({((HyModalFormula.at 0 (.dia (.nom 1))).and (.at 0 (.dia (.nom 2)))).imp
              ((HyModalFormula.at 1 (.dia (.nom 2))).or (.at 2 (.dia (.nom 1))))} :
            Set (HyModalFormula ℕ ℕ)))
        (hyToBBI
          (((HyModalFormula.at 0 (.dia (.nom 2))).and (.at 1 (.dia (.nom 2)))).imp
            ((HyModalFormula.at 0 (.dia (.nom 1))).or (.at 1 (.dia (.nom 0)))))) ∧
      ¬ HyS4ExtDerives
        ({((HyModalFormula.at 0 (.dia (.nom 1))).and (.at 0 (.dia (.nom 2)))).imp
            ((HyModalFormula.at 1 (.dia (.nom 2))).or (.at 2 (.dia (.nom 1))))} :
          Set (HyModalFormula ℕ ℕ))
        (((HyModalFormula.at 0 (.dia (.nom 2))).and (.at 1 (.dia (.nom 2)))).imp
          ((HyModalFormula.at 0 (.dia (.nom 1))).or (.at 1 (.dia (.nom 0))))) := by
  let axWeakConn : HyModalFormula ℕ ℕ :=
    ((HyModalFormula.at 0 (.dia (.nom 1))).and (.at 0 (.dia (.nom 2)))).imp
      ((HyModalFormula.at 1 (.dia (.nom 2))).or (.at 2 (.dia (.nom 1))))
  let AxBBI : Set (HyBBIFormula ℕ ℕ) := hyToBBI '' {axWeakConn}
  let concl : HyBBIFormula ℕ ℕ :=
    (HyBBIFormula.at 0 (HyBBIFormula.septraction .top (.nom 1))).or
      (.at 1 (HyBBIFormula.septraction .top (.nom 0)))
  let H : HyBBIFormula ℕ ℕ :=
    (HyBBIFormula.at 0 (HyBBIFormula.septraction .top (.nom 2))).and
      (.at 1 (HyBBIFormula.septraction .top (.nom 2)))
  let U3 : HyBBIFormula ℕ ℕ := (HyBBIFormula.unitI.and (.nom 3)).sepConj .top
  let U5 : HyBBIFormula ℕ ℕ := (HyBBIFormula.unitI.and (.nom 5)).sepConj .top
  let U35 : HyBBIFormula ℕ ℕ :=
    (HyBBIFormula.unitI.and ((HyBBIFormula.nom 3).and (.nom 5))).sepConj .top
  have hAt35 : HyBBIExtDerives AxBBI ((HyBBIFormula.at 2 U35).imp (.at 3 (.nom 5))) := by
    let Q : HyBBIFormula ℕ ℕ :=
      ((HyBBIFormula.at 2 ((HyBBIFormula.nom 11).sepConj (.nom 12))).and
          (.at 11 (HyBBIFormula.unitI.and ((HyBBIFormula.nom 3).and (.nom 5))))).and
        (.at 12 .top)
    have h11 : HyBBIExtDerives AxBBI (Q.imp (.at 11 ((HyBBIFormula.nom 3).and (.nom 5)))) :=
      HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_right _ _)))
        (HyBBIExtDerives.at_imp 11 (.cpc (.and_right _ _)))
    have h11_3 : HyBBIExtDerives AxBBI (Q.imp (.at 11 (.nom 3))) :=
      HyBBIExtDerives.imp_trans h11 (HyBBIExtDerives.at_imp 11 (.cpc (.and_left _ _)))
    have h11_5 : HyBBIExtDerives AxBBI (Q.imp (.at 11 (.nom 5))) :=
      HyBBIExtDerives.imp_trans h11 (HyBBIExtDerives.at_imp 11 (.cpc (.and_right _ _)))
    have hPrem : HyBBIExtDerives AxBBI (Q.imp (.at 3 (.nom 5))) :=
      HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.imp_and (HyBBIExtDerives.imp_trans h11_3 (.axAtSymm 11 3)) h11_5)
        (.axAtTrans 3 11 (.nom 5))
    exact .sr1 (by decide) (by simp) (by simp) (by simp) (by decide)
      (by simp) (by simp) (by simp) (by decide) hPrem
  have hPush0 : HyBBIExtDerives AxBBI
      ((HyBBIFormula.at 0 (HyBBIFormula.septraction .top (U3.and (.nom 2)))).imp (.at 2 U3)) :=
    hyBBI_unit_push_at_two 0 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hPush1 : HyBBIExtDerives AxBBI
      ((HyBBIFormula.at 1 (HyBBIFormula.septraction .top (U5.and (.nom 2)))).imp (.at 2 U5)) :=
    hyBBI_unit_push_at_two 1 5 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hSubAx : HyBBIExtDerives AxBBI
      ((((HyBBIFormula.at 3 (HyBBIFormula.septraction .top (.nom 0))).and
          (.at 3 (HyBBIFormula.septraction .top (.nom 1))))).imp concl) := by
    let σ : ℕ → ℕ := fun n ↦ if n = 0 then 3 else if n = 1 then 0 else if n = 2 then 1 else n
    have hBase : HyBBIExtDerives AxBBI (hyToBBI axWeakConn) :=
      .ax_mem (Set.mem_image_of_mem _ rfl)
    simpa [axWeakConn, σ, concl] using HyBBIExtDerives.subst σ hBase
  let P1 : HyBBIFormula ℕ ℕ :=
    ((HyBBIFormula.at 0 ((HyBBIFormula.nom 3).sepConj (.nom 4))).and (.at 3 .unitI)).and
      (.at 4 (.nom 0))
  let P2 : HyBBIFormula ℕ ℕ :=
    ((HyBBIFormula.at 1 ((HyBBIFormula.nom 5).sepConj (.nom 6))).and (.at 5 .unitI)).and
      (.at 6 (.nom 1))
  have hInside : HyBBIExtDerives AxBBI ((P1.and (P2.and H)).imp concl) := by
    let C := P1.and (P2.and H)
    have h1 := HyBBIExtDerives.imp_trans (.cpc (.and_left P1 (P2.and H)))
      (hyBBI_at_unit_split_to_at_septraction (Ax := AxBBI) 0 3 4)
    have h2 := HyBBIExtDerives.imp_trans
      (HyBBIExtDerives.imp_trans (.cpc (.and_right P1 (P2.and H))) (.cpc (.and_left P2 H)))
      (hyBBI_at_unit_split_to_at_septraction (Ax := AxBBI) 1 5 6)
    have hU3 : HyBBIExtDerives AxBBI (C.imp (.at 0 U3)) :=
      HyBBIExtDerives.imp_trans h1 (.cpc (.and_left _ _))
    have h30 : HyBBIExtDerives AxBBI (C.imp (.at 3 (HyBBIFormula.septraction .top (.nom 0)))) :=
      HyBBIExtDerives.imp_trans h1 (.cpc (.and_right _ _))
    have hU5 : HyBBIExtDerives AxBBI (C.imp (.at 1 U5)) :=
      HyBBIExtDerives.imp_trans h2 (.cpc (.and_left _ _))
    have h51 : HyBBIExtDerives AxBBI (C.imp (.at 5 (HyBBIFormula.septraction .top (.nom 1)))) :=
      HyBBIExtDerives.imp_trans h2 (.cpc (.and_right _ _))
    have hH0 : HyBBIExtDerives AxBBI (C.imp (.at 0 (HyBBIFormula.septraction .top (.nom 2)))) :=
      HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.imp_trans (.cpc (.and_right P1 (P2.and H))) (.cpc (.and_right P2 H)))
        (.cpc (.and_left _ _))
    have hH1 : HyBBIExtDerives AxBBI (C.imp (.at 1 (HyBBIFormula.septraction .top (.nom 2)))) :=
      HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.imp_trans (.cpc (.and_right P1 (P2.and H))) (.cpc (.and_right P2 H)))
        (.cpc (.and_right _ _))
    have h0Push := HyBBIExtDerives.imp_trans
      (HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and hU3 hH0)
        (hyBBI_at_and_intro 0 U3 (HyBBIFormula.septraction .top (.nom 2))))
      (HyBBIExtDerives.at_imp 0 (hyBBI_unit_push_septraction 3 2))
    have h1Push := HyBBIExtDerives.imp_trans
      (HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and hU5 hH1)
        (hyBBI_at_and_intro 1 U5 (HyBBIFormula.septraction .top (.nom 2))))
      (HyBBIExtDerives.at_imp 1 (hyBBI_unit_push_septraction 5 2))
    have h2U3 := HyBBIExtDerives.imp_trans h0Push hPush0
    have h2U5 := HyBBIExtDerives.imp_trans h1Push hPush1
    have h2U35 : HyBBIExtDerives AxBBI (C.imp (.at 2 U35)) :=
      HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and h2U3 h2U5)
          (hyBBI_at_and_intro 2 U3 U5))
        (HyBBIExtDerives.at_imp 2 (hyBBI_unit_merge 3 5))
    have h3eq5 : HyBBIExtDerives AxBBI (C.imp (.at 3 (.nom 5))) :=
      HyBBIExtDerives.imp_trans h2U35 hAt35
    have h31 : HyBBIExtDerives AxBBI (C.imp (.at 3 (HyBBIFormula.septraction .top (.nom 1)))) :=
      HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and h3eq5 h51)
        (.axAtTrans 3 5 (HyBBIFormula.septraction .top (.nom 1)))
    exact HyBBIExtDerives.imp_trans (HyBBIExtDerives.imp_and h30 h31) hSubAx
  have hDischargeP2 : HyBBIExtDerives AxBBI ((P1.and H).imp concl) := by
    have hP2Imp : HyBBIExtDerives AxBBI (P2.imp ((P1.and H).imp concl)) :=
      HyBBIExtDerives.curry (HyBBIExtDerives.imp_trans
        (HyBBIExtDerives.of_propTaut fun v ↦ by
          simp only [HyBBIExtDerives.eval_toPropForm_imp, HyBBIExtDerives.eval_toPropForm_and]
          cases (HyBBIExtDerives.toPropForm P1).eval v <;>
            cases (HyBBIExtDerives.toPropForm P2).eval v <;>
            cases (HyBBIExtDerives.toPropForm H).eval v <;> rfl) hInside)
    have hSR2 := HyBBIExtDerives.sr1 (i := 1) (k := 5) (k' := 6) (by decide)
      (by simp) (by simp) (by simp [P1, H, concl]) (by decide)
      (by simp) (by simp) (by simp [P1, H, concl]) (by decide) hP2Imp
    have hSplit1 : HyBBIExtDerives AxBBI (.at 1 (HyBBIFormula.unitI.sepConj (.nom 1))) :=
      .mp (HyBBIExtDerives.at_imp 1 (.b1 (.nom 1))) (.axAtSelf 1)
    exact .mp hSR2 hSplit1
  have hDischargeP1 : HyBBIExtDerives AxBBI (H.imp concl) := by
    have hP1Imp : HyBBIExtDerives AxBBI (P1.imp (H.imp concl)) :=
      HyBBIExtDerives.curry hDischargeP2
    have hSR1 := HyBBIExtDerives.sr1 (i := 0) (k := 3) (k' := 4) (by decide)
      (by simp) (by simp) (by simp [H, concl]) (by decide)
      (by simp) (by simp) (by simp [H, concl]) (by decide) hP1Imp
    have hSplit0 : HyBBIExtDerives AxBBI (.at 0 (HyBBIFormula.unitI.sepConj (.nom 0))) :=
      .mp (HyBBIExtDerives.at_imp 0 (.b1 (.nom 0))) (.axAtSelf 0)
    exact .mp hSR1 hSplit0
  exact ⟨hDischargeP1, not_hyBBIExt_faithful_pure_modal⟩

end HybridEmbeddingCounterexamples

end Papers.arxiv_2608_07203
