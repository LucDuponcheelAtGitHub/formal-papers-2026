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
public import Papers.arxiv_2608_07203.HS4AndHBBI

/-!
# Generalised Embedding and Frame Correspondences for BBI Extensions

This module formalizes Section 5 of Daniele Sansoni and Ranald Clouston,
"Embedding Modal Logics into Logics of Bunched Implications" (`arXiv:2608.07203v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `HS4ExtDerives`, `HBBIExtDerives`, `hs4ExtDerives_iff_modalDerives_conjList`,
  `hbbiExtDerives_iff_bbiExtDerives_conjList`: multiset-assumption Hilbert calculi for arbitrary
  axiomatic extensions of `S4` and `BBI`, together with their finite-conjunction reductions.
- `generalised_embedding_sound`, `generalised_embedding_sound_of_s4`,
  `generalised_embedding_iff_of_conservative`: Proposition 5.1 forward soundness under
  `ModalDerives Ax (toModal β)` / `S4Derives (toModal β)` and the exact `t`-conservativity
  characterization of full equivalence.
- `bbiIndivUnit`, `bbiDiv`, `bbiTot`, `bbiStarElim`, `obs_5_2_bbiIndivUnit`, `obs_5_2_bbiDiv`,
  `obs_5_2_bbiTot`, `obs_5_2_bbiStarElim`: Observation 5.2 reverse-translation `S4`-provability
  for `BBI.iu`, `BBI.d`, `BBI.Tot`, and `*-elimination`, together with unconditional
  `t`-conservativity and full generalised-embedding equivalence for `BBI.iu` and `BBI.d` via
  `ResourceFrame.ofStrictRootedPreorder`.
- `not_generalised_embedding_literal_precond`, `not_generalised_embedding_starElim`,
  `not_generalised_embedding_imp_wand`, `not_generalised_embedding_bbiTot`: compiling
  counterexamples to the literal precondition $\vdash_{\mathbf{S4} + \alpha} [\beta]'$ and to
  unrestricted faithfulness under $\vdash_{\mathbf{S4}} [\beta]'$ in Proposition 5.1.
- `validOnFrame_iff_validOnInducedS4Rel`, `inducedS4Rel_mem_class_iff`: Theorem 5.3 and
  Corollary 5.1 transferring modal frame validity and frame
  correspondences from $\mathcal{U}(\mathcal{F})$ to $\mathcal{F}$.
- `s42Axiom`, `s43Axiom`, `s5Axiom`, `ResourceFrame.IsConfluent`, `ResourceFrame.IsLinear`,
  `ResourceFrame.IsWeaklyConnected`, `ResourceFrame.IsTransitive`, `ResourceFrame.IsSymmetric`,
  `ResourceFrame.IsSourceSymmetricRaw`: Table 1 modal schemas,
  `BBI` frame conditions, frame correspondence theorems, and quantifier-placement counterexamples.

## Source correspondence

- `main_archive_version.tex` (Section 5, Proposition 5.1, L762–763):
  `generalised_embedding_sound`, `generalised_embedding_iff_of_conservative`.
- `main_archive_version.tex` (Section 5, Observation 5.2, L768–781): `obs_5_2_bbiIndivUnit`,
  `obs_5_2_bbiDiv`, `obs_5_2_bbiTot`, `obs_5_2_bbiStarElim`.
- `main_archive_version.tex` (Section 5, Theorem 5.3 & Corollary 5.1, L785–808):
  `validOnFrame_iff_validOnInducedS4Rel`, `inducedS4Rel_mem_class_iff`.
- `main_archive_version.tex` (Section 5, Table 1, L810–852):
  `isConfluent_iff_validOnFrame_toBBI_s4_2`, `isLinear_iff_isWeaklyConnected`,
  `isLinear_iff_validOnFrame_toBBI_s4_3`, `isSymmetric_iff_validOnFrame_toBBI_s5`.

## Formalization Notes

1. Proposition 5.1 (`main_archive_version.tex` L762) states the side condition on $\beta$ as
   $\vdash_{\mathbf{S4} + \alpha} [\beta]'$; at $\alpha = \bot$ and $\beta = p_0 * \neg p_0$,
   $\vdash_{\mathbf{S4} + \bot} [\beta]'$ and $\vdash_{\mathbf{S4} + [\beta]'} \bot$ hold while
   $\nvdash_{\mathbf{BBI} + \beta} t(\bot)$ (`not_generalised_embedding_literal_precond`). Even
   under $\vdash_{\mathbf{S4}} [\beta]'$, forward soundness (`generalised_embedding_sound_of_s4`)
   holds unconditionally, whereas converse faithfulness fails for non-`t`-conservative axioms
   such as the Observation 5.2 `*-elimination` instance $\beta = (p_0 * \top) \to p_0$ at
   $\alpha = p_0 \to \Box p_0$ (`not_generalised_embedding_starElim`) and the Observation 5.2
   `BBI.Tot` instance $\beta = \mathrm{bbiTot}\ t(\Box p_0)\ t(\Box \neg p_0)$ at
   $\alpha = \Diamond\Box p_0 \to \Box\Diamond p_0$ (`not_generalised_embedding_bbiTot`), and
   holds iff $\beta$ is `t`-conservative over $\mathbf{BBI} + t(Ax)$
   (`generalised_embedding_iff_of_conservative`), which holds in particular for `BBI.iu` and
   `BBI.d` (`iu_d_tConservative`). Observation 5.2 (L774) also omits `[-]'` on subformulas inside
   the displayed expansion of `[BBI.Tot]'`.
2. In Table 1 (`main_archive_version.tex` L840), the printed `Symmetry` formula
   $\forall a, b.\; \exists m', m''.\; (a, m' \triangleright b) \Leftrightarrow
   (b, m'' \triangleright a)$ places $\exists m', m''$ outside the biconditional and therefore
   holds trivially on every `ResourceFrame` via $m' = m'' = e$ (`isSourceSymmetricRaw_always`),
   failing to characterize $t(\alpha \to \Box\Diamond\alpha)$
   (`exists_isSourceSymmetricRaw_not_s5`);
   distributing the existential quantifiers inside each side (`ResourceFrame.IsSymmetric`) gives
   the exact frame correspondence (`isSymmetric_iff_validOnFrame_toBBI_s5`). For `S4.3` (L831),
   weak connectedness and linearity coincide on every `ResourceFrame` because the unit $e$ is a
   minimum element of $\mathcal{U}(\mathcal{F})$ (`isLinear_iff_isWeaklyConnected`), though they
   differ on general preorders without a bottom element
   (`not_isWeaklyConnected_iff_isLinear_general_preorder`).
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

section ExtendedAssumptionCalculi

/-- Multiset-assumption Hilbert system extending `HS4` with an axiom set `Ax`
($\Gamma \vdash_{\mathbf{S4} + Ax} \alpha$), restricting necessitation to empty-assumption
derivations. -/
inductive HS4ExtDerives {K : Type u} (Ax : Set (ModalFormula K)) :
    List (ModalFormula K) → ModalFormula K → Prop
  /-- Assumption rule: $\alpha \in \Gamma \implies \Gamma \vdash \alpha$. -/
  | mem {Γ : List (ModalFormula K)} {α : ModalFormula K} :
      α ∈ Γ → HS4ExtDerives Ax Γ α
  /-- Extra axiom schema membership: $\alpha \in Ax \implies \Gamma \vdash \alpha$. -/
  | ax_mem {Γ : List (ModalFormula K)} {α : ModalFormula K} :
      α ∈ Ax → HS4ExtDerives Ax Γ α
  /-- Classical propositional axiom schema in context $\Gamma$. -/
  | cpc {Γ : List (ModalFormula K)} {α : ModalFormula K} :
      ClassicalAxiom .top .bot .neg .and .or α → HS4ExtDerives Ax Γ α
  /-- Modal distribution axiom $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$. -/
  | axK (Γ : List (ModalFormula K)) (φ ψ : ModalFormula K) :
      HS4ExtDerives Ax Γ ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Modal reflexivity axiom $\Box\varphi \to \varphi$. -/
  | axT (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4ExtDerives Ax Γ (φ.box.imp φ)
  /-- Modal transitivity axiom $\Box\varphi \to \Box\Box\varphi$. -/
  | ax4 (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4ExtDerives Ax Γ (φ.box.imp φ.box.box)
  /-- Forward diamond-box duality axiom $\Diamond\varphi \to \neg\Box\neg\varphi$. -/
  | axDia_mp (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4ExtDerives Ax Γ (φ.dia.imp φ.neg.box.neg)
  /-- Converse diamond-box duality axiom $\neg\Box\neg\varphi \to \Diamond\varphi$. -/
  | axDia_mpr (Γ : List (ModalFormula K)) (φ : ModalFormula K) :
      HS4ExtDerives Ax Γ (φ.neg.box.neg.imp φ.dia)
  /-- Context-combining modus ponens. -/
  | mp {Γ Δ : List (ModalFormula K)} {α β : ModalFormula K} :
      HS4ExtDerives Ax Γ α → HS4ExtDerives Ax Δ (α.imp β) →
        HS4ExtDerives Ax (Γ ++ Δ) β
  /-- Necessitation rule restricted to empty-assumption derivations $\vdash \alpha$. -/
  | nec {Γ : List (ModalFormula K)} {α : ModalFormula K} :
      HS4ExtDerives Ax [] α → HS4ExtDerives Ax Γ α.box
  /-- Multiset permutation invariance on assumption lists. -/
  | perm {Γ₁ Γ₂ : List (ModalFormula K)} {α : ModalFormula K} :
      Γ₁.Perm Γ₂ → HS4ExtDerives Ax Γ₁ α → HS4ExtDerives Ax Γ₂ α

/-- Every `ModalDerives Ax` theorem is derivable in `HS4ExtDerives Ax []`. -/
theorem HS4ExtDerives.of_modalDerives_nil {K : Type u} {Ax : Set (ModalFormula K)}
    {α : ModalFormula K} (h : ModalDerives Ax α) : HS4ExtDerives Ax [] α := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact .ax_mem hm
  | axK φ ψ => exact .axK [] φ ψ
  | axT φ => exact .axT [] φ
  | ax4 φ => exact .ax4 [] φ
  | axDia_mp φ => exact .axDia_mp [] φ
  | axDia_mpr φ => exact .axDia_mpr [] φ
  | mp _ _ ih1 ih2 => exact .mp ih2 ih1
  | nec _ ih => exact .nec ih

/-- Every assumption context $\Gamma$ derives its finite conjunction in `HS4ExtDerives Ax`. -/
theorem hs4ExtDerives_conjList {K : Type u} (Ax : Set (ModalFormula K))
    (Γ : List (ModalFormula K)) : HS4ExtDerives Ax Γ (ModalFormula.conjList Γ) := by
  induction Γ with
  | nil => exact .cpc .top_intro
  | cons γ tl ih =>
    have hpair : ModalDerives Ax
        ((ModalFormula.conjList tl).imp (γ.imp (ModalFormula.conjList (γ :: tl)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, ModalDerives.eval_toPropForm_imp,
          ModalDerives.eval_toPropForm_and]
        cases (ModalDerives.toPropForm γ).eval v <;>
          cases (ModalDerives.toPropForm (ModalFormula.conjList tl)).eval v <;> rfl)
    have hstep : HS4ExtDerives Ax (tl ++ []) (γ.imp (ModalFormula.conjList (γ :: tl))) :=
      .mp ih (.of_modalDerives_nil hpair)
    rw [List.append_nil] at hstep
    exact .mp (.mem (Γ := [γ]) List.mem_cons_self) hstep

/-- Equivalence between `HS4ExtDerives Ax Γ α` and `ModalDerives Ax ((conjList Γ).imp α)`. -/
theorem hs4ExtDerives_iff_modalDerives_conjList {K : Type u} (Ax : Set (ModalFormula K))
    (Γ : List (ModalFormula K)) (α : ModalFormula K) :
    HS4ExtDerives Ax Γ α ↔ ModalDerives Ax ((ModalFormula.conjList Γ).imp α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | mem hm => exact ModalDerives.conjList_imp_mem hm
    | ax_mem hm => exact .mp (.cpc (.k _ _)) (.ax_mem hm)
    | cpc hc => exact .mp (.cpc (.k _ _)) (.cpc hc)
    | axK Γ φ ψ => exact .mp (.cpc (.k _ _)) (.axK φ ψ)
    | axT Γ φ => exact .mp (.cpc (.k _ _)) (.axT φ)
    | ax4 Γ φ => exact .mp (.cpc (.k _ _)) (.ax4 φ)
    | axDia_mp Γ φ => exact .mp (.cpc (.k _ _)) (.axDia_mp φ)
    | axDia_mpr Γ φ => exact .mp (.cpc (.k _ _)) (.axDia_mpr φ)
    | @mp Γ₁ Δ₁ φ ψ _ _ ih1 ih2 =>
      have hL : ModalDerives Ax ((ModalFormula.conjList (Γ₁ ++ Δ₁)).imp φ) :=
        ModalDerives.imp_trans
          (ModalDerives.conjList_imp_conjList_of_subset
            (fun _ hx ↦ List.mem_append_left Δ₁ hx)) ih1
      have hR : ModalDerives Ax ((ModalFormula.conjList (Γ₁ ++ Δ₁)).imp (φ.imp ψ)) :=
        ModalDerives.imp_trans
          (ModalDerives.conjList_imp_conjList_of_subset
            (fun _ hx ↦ List.mem_append_right Γ₁ hx)) ih2
      exact .mp (.mp (.cpc (.s _ _ _)) hR) hL
    | nec _ ih =>
      exact .mp (.cpc (.k _ _)) (.nec (.mp ih (.cpc .top_intro)))
    | perm hp _ ih =>
      exact ModalDerives.imp_trans
        (ModalDerives.conjList_imp_conjList_of_subset (fun _ hx ↦ hp.subset hx)) ih
  · have hder : HS4ExtDerives Ax (Γ ++ []) α :=
      .mp (hs4ExtDerives_conjList Ax Γ) (.of_modalDerives_nil h)
    rwa [List.append_nil] at hder

/-- Empty-premise `HS4ExtDerives Ax [] α` coincides with `ModalDerives Ax α`. -/
@[simp] theorem hs4ExtDerives_nil_iff {K : Type u} (Ax : Set (ModalFormula K))
    (α : ModalFormula K) : HS4ExtDerives Ax [] α ↔ ModalDerives Ax α := by
  rw [hs4ExtDerives_iff_modalDerives_conjList]
  exact ⟨fun h ↦ .mp h (.cpc .top_intro), fun h ↦ .mp (.cpc (.k α .top)) h⟩

/-- Base-`S4` compatibility: `HS4ExtDerives ∅ Γ α ↔ HS4Derives Γ α`. -/
@[simp] theorem hs4ExtDerives_empty_iff {K : Type u} (Γ : List (ModalFormula K))
    (α : ModalFormula K) : HS4ExtDerives ∅ Γ α ↔ HS4Derives Γ α :=
  (hs4ExtDerives_iff_modalDerives_conjList ∅ Γ α).trans
    (hs4Derives_iff_s4Derives_conjList Γ α).symm

/-- Multiset-assumption Hilbert system extending repaired `HBBI` with an axiom set `Ax`
($\Gamma \vdash_{\mathbf{BBI} + Ax} \alpha$), restricting `sep_mono`, `wand1`, and `wand2` to
empty-assumption premises. -/
inductive HBBIExtDerives {K : Type u} (Ax : Set (BBIFormula K)) :
    List (BBIFormula K) → BBIFormula K → Prop
  /-- Assumption rule: $\alpha \in \Gamma \implies \Gamma \vdash \alpha$. -/
  | mem {Γ : List (BBIFormula K)} {α : BBIFormula K} :
      α ∈ Γ → HBBIExtDerives Ax Γ α
  /-- Extra axiom schema membership: $\alpha \in Ax \implies \Gamma \vdash \alpha$. -/
  | ax_mem {Γ : List (BBIFormula K)} {α : BBIFormula K} :
      α ∈ Ax → HBBIExtDerives Ax Γ α
  /-- Classical propositional axiom schema in context $\Gamma$. -/
  | cpc {Γ : List (BBIFormula K)} {α : BBIFormula K} :
      ClassicalAxiom .top .bot .neg .and .or α → HBBIExtDerives Ax Γ α
  /-- Left unit introduction axiom $\varphi \to (I * \varphi)$. -/
  | b1 (Γ : List (BBIFormula K)) (φ : BBIFormula K) :
      HBBIExtDerives Ax Γ (φ.imp (.sepConj .unitI φ))
  /-- Left unit elimination axiom $(I * \varphi) \to \varphi$. -/
  | b2 (Γ : List (BBIFormula K)) (φ : BBIFormula K) :
      HBBIExtDerives Ax Γ ((BBIFormula.sepConj .unitI φ).imp φ)
  /-- Commutativity axiom $(\varphi * \psi) \to (\psi * \varphi)$. -/
  | b3 (Γ : List (BBIFormula K)) (φ ψ : BBIFormula K) :
      HBBIExtDerives Ax Γ ((φ.sepConj ψ).imp (ψ.sepConj φ))
  /-- Associativity axiom $(\varphi * (\psi * \chi)) \to ((\varphi * \psi) * \chi)$. -/
  | b4 (Γ : List (BBIFormula K)) (φ ψ χ : BBIFormula K) :
      HBBIExtDerives Ax Γ ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  /-- Context-combining modus ponens. -/
  | mp {Γ Δ : List (BBIFormula K)} {α β : BBIFormula K} :
      HBBIExtDerives Ax Γ α → HBBIExtDerives Ax Δ (α.imp β) →
        HBBIExtDerives Ax (Γ ++ Δ) β
  /-- Separating-conjunction monotonicity from empty-context premises. -/
  | sep_mono {Γ : List (BBIFormula K)} {α β γ δ : BBIFormula K} :
      HBBIExtDerives Ax [] (α.imp γ) → HBBIExtDerives Ax [] (β.imp δ) →
        HBBIExtDerives Ax Γ ((α.sepConj β).imp (γ.sepConj δ))
  /-- Magic-wand elimination rule from an empty-context premise. -/
  | wand1 {Γ : List (BBIFormula K)} {α β γ : BBIFormula K} :
      HBBIExtDerives Ax [] (α.imp (β.magicWand γ)) →
        HBBIExtDerives Ax Γ ((α.sepConj β).imp γ)
  /-- Magic-wand introduction rule from an empty-context premise. -/
  | wand2 {Γ : List (BBIFormula K)} {α β γ : BBIFormula K} :
      HBBIExtDerives Ax [] ((α.sepConj β).imp γ) →
        HBBIExtDerives Ax Γ (α.imp (β.magicWand γ))
  /-- Multiset permutation invariance on assumption lists. -/
  | perm {Γ₁ Γ₂ : List (BBIFormula K)} {α : BBIFormula K} :
      Γ₁.Perm Γ₂ → HBBIExtDerives Ax Γ₁ α → HBBIExtDerives Ax Γ₂ α

/-- Every `BBIExtDerives Ax` theorem is derivable in `HBBIExtDerives Ax []`. -/
theorem HBBIExtDerives.of_bbiExtDerives_nil {K : Type u} {Ax : Set (BBIFormula K)}
    {α : BBIFormula K} (h : BBIExtDerives Ax α) : HBBIExtDerives Ax [] α := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact .ax_mem hm
  | b1 φ => exact .b1 [] φ
  | b2 φ => exact .b2 [] φ
  | b3 φ ψ => exact .b3 [] φ ψ
  | b4 φ ψ χ => exact .b4 [] φ ψ χ
  | mp _ _ ih1 ih2 => exact .mp ih2 ih1
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2

/-- Every assumption context $\Gamma$ derives its finite conjunction in `HBBIExtDerives Ax`. -/
theorem hbbiExtDerives_conjList {K : Type u} (Ax : Set (BBIFormula K))
    (Γ : List (BBIFormula K)) : HBBIExtDerives Ax Γ (BBIFormula.conjList Γ) := by
  induction Γ with
  | nil => exact .cpc .top_intro
  | cons γ tl ih =>
    have hpair : BBIExtDerives Ax
        ((BBIFormula.conjList tl).imp (γ.imp (BBIFormula.conjList (γ :: tl)))) :=
      BBIExtDerives.of_propTaut (fun v ↦ by
        simp only [BBIFormula.conjList_cons, BBIExtDerives.eval_toPropForm_imp,
          BBIExtDerives.eval_toPropForm_and]
        cases (BBIExtDerives.toPropForm γ).eval v <;>
          cases (BBIExtDerives.toPropForm (BBIFormula.conjList tl)).eval v <;> rfl)
    have hstep : HBBIExtDerives Ax (tl ++ []) (γ.imp (BBIFormula.conjList (γ :: tl))) :=
      .mp ih (.of_bbiExtDerives_nil hpair)
    rw [List.append_nil] at hstep
    exact .mp (.mem (Γ := [γ]) List.mem_cons_self) hstep

private lemma bbiExtDerives_conjList_imp_mem {K : Type u} {Ax : Set (BBIFormula K)}
    {l : List (BBIFormula K)} {ψ : BBIFormula K} (h : ψ ∈ l) :
    BBIExtDerives Ax ((BBIFormula.conjList l).imp ψ) :=
  BBIExtDerives.mono (Set.empty_subset Ax)
    ((hbbiDerives_iff_bbiDerives_conjList l ψ).mp (.mem h))

private lemma bbiExtDerives_conjList_imp_of_subset {K : Type u} {Ax : Set (BBIFormula K)}
    {l₁ l₂ : List (BBIFormula K)} (hsub : ∀ ψ ∈ l₁, ψ ∈ l₂) :
    BBIExtDerives Ax ((BBIFormula.conjList l₂).imp (BBIFormula.conjList l₁)) := by
  induction l₁ with
  | nil =>
    exact BBIExtDerives.of_propTaut (fun v ↦ by
      simp only [BBIFormula.conjList_nil, BBIExtDerives.eval_toPropForm_imp,
        BBIExtDerives.eval_toPropForm_top]
      cases (BBIExtDerives.toPropForm (BBIFormula.conjList l₂)).eval v <;> rfl)
  | cons ψ tl ih =>
    have hψ : BBIExtDerives Ax ((BBIFormula.conjList l₂).imp ψ) :=
      bbiExtDerives_conjList_imp_mem (hsub ψ List.mem_cons_self)
    have htl : BBIExtDerives Ax ((BBIFormula.conjList l₂).imp (BBIFormula.conjList tl)) :=
      ih (fun χ hχ ↦ hsub χ (List.mem_cons_of_mem ψ hχ))
    have step : BBIExtDerives Ax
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

/-- Equivalence between `HBBIExtDerives Ax Γ α` and `BBIExtDerives Ax ((conjList Γ).imp α)`. -/
theorem hbbiExtDerives_iff_bbiExtDerives_conjList {K : Type u} (Ax : Set (BBIFormula K))
    (Γ : List (BBIFormula K)) (α : BBIFormula K) :
    HBBIExtDerives Ax Γ α ↔ BBIExtDerives Ax ((BBIFormula.conjList Γ).imp α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | mem hm => exact bbiExtDerives_conjList_imp_mem hm
    | ax_mem hm => exact .mp (.cpc (.k _ _)) (.ax_mem hm)
    | cpc hc => exact .mp (.cpc (.k _ _)) (.cpc hc)
    | b1 Γ φ => exact .mp (.cpc (.k _ _)) (.b1 φ)
    | b2 Γ φ => exact .mp (.cpc (.k _ _)) (.b2 φ)
    | b3 Γ φ ψ => exact .mp (.cpc (.k _ _)) (.b3 φ ψ)
    | b4 Γ φ ψ χ => exact .mp (.cpc (.k _ _)) (.b4 φ ψ χ)
    | @mp Γ₁ Δ₁ φ ψ _ _ ih1 ih2 =>
      have hL : BBIExtDerives Ax ((BBIFormula.conjList (Γ₁ ++ Δ₁)).imp φ) :=
        BBIExtDerives.imp_trans
          (bbiExtDerives_conjList_imp_of_subset
            (fun _ hx ↦ List.mem_append_left Δ₁ hx)) ih1
      have hR : BBIExtDerives Ax ((BBIFormula.conjList (Γ₁ ++ Δ₁)).imp (φ.imp ψ)) :=
        BBIExtDerives.imp_trans
          (bbiExtDerives_conjList_imp_of_subset
            (fun _ hx ↦ List.mem_append_right Γ₁ hx)) ih2
      exact .mp (.mp (.cpc (.s _ _ _)) hR) hL
    | sep_mono _ _ ih1 ih2 =>
      exact .mp (.cpc (.k _ _))
        (.sep_mono (.mp ih1 (.cpc .top_intro)) (.mp ih2 (.cpc .top_intro)))
    | wand1 _ ih =>
      exact .mp (.cpc (.k _ _)) (.wand1 (.mp ih (.cpc .top_intro)))
    | wand2 _ ih =>
      exact .mp (.cpc (.k _ _)) (.wand2 (.mp ih (.cpc .top_intro)))
    | perm hp _ ih =>
      exact BBIExtDerives.imp_trans
        (bbiExtDerives_conjList_imp_of_subset (fun _ hx ↦ hp.subset hx)) ih
  · have hder : HBBIExtDerives Ax (Γ ++ []) α :=
      .mp (hbbiExtDerives_conjList Ax Γ) (.of_bbiExtDerives_nil h)
    rwa [List.append_nil] at hder

/-- Empty-premise `HBBIExtDerives Ax [] α` coincides with `BBIExtDerives Ax α`. -/
@[simp] theorem hbbiExtDerives_nil_iff {K : Type u} (Ax : Set (BBIFormula K))
    (α : BBIFormula K) : HBBIExtDerives Ax [] α ↔ BBIExtDerives Ax α := by
  rw [hbbiExtDerives_iff_bbiExtDerives_conjList]
  exact ⟨fun h ↦ .mp h (.cpc .top_intro), fun h ↦ .mp (.cpc (.k α .top)) h⟩

/-- Base-`BBI` compatibility: `HBBIExtDerives ∅ Γ α ↔ HBBIDerives Γ α`. -/
@[simp] theorem hbbiExtDerives_empty_iff {K : Type u} (Γ : List (BBIFormula K))
    (α : BBIFormula K) : HBBIExtDerives ∅ Γ α ↔ HBBIDerives Γ α :=
  (hbbiExtDerives_iff_bbiExtDerives_conjList ∅ Γ α).trans
    (hbbiDerives_iff_bbiDerives_conjList Γ α).symm

/-- Unconditional generalised embedding under multiset assumptions for arbitrary modal axiom
extensions `Ax` of `S4`: $\Gamma \vdash_{\mathbf{S4} + Ax} \alpha$ iff
$t(\Gamma) \vdash_{\mathbf{BBI} + t(Ax)} t(\alpha)$. -/
theorem hs4Ext_iff_hbbiExt {K : Type u} (Ax : Set (ModalFormula K))
    (Γ : List (ModalFormula K)) (α : ModalFormula K) :
    HS4ExtDerives Ax Γ α ↔ HBBIExtDerives (toBBI '' Ax) (Γ.map toBBI) (toBBI α) := by
  rw [hs4ExtDerives_iff_modalDerives_conjList, hbbiExtDerives_iff_bbiExtDerives_conjList,
    ← toBBI_conjList, ← toBBI_imp]
  exact toBBI_iff_ext

end ExtendedAssumptionCalculi

section GeneralisedEmbeddingAndObservation52

/-- Forward soundness of the generalised embedding (closed-formula form): if
`ModalDerives Ax (toModal β)`, then `ModalDerives (insert (toModal β) Ax) α` implies
`BBIExtDerives (insert β (toBBI '' Ax)) (toBBI α)`. -/
theorem generalised_embedding_closed_sound {K : Type u} {Ax : Set (ModalFormula K)}
    {β : BBIFormula K} {α : ModalFormula K} (hβ : ModalDerives Ax (toModal β))
    (h : ModalDerives (insert (toModal β) Ax) α) :
    BBIExtDerives (insert β (toBBI '' Ax)) (toBBI α) :=
  BBIExtDerives.mono (Set.subset_insert β _)
    (toBBI_sound_ext ((ModalDerives.insert_iff_of_derives hβ α).mp h))

/-- Forward soundness of the generalised embedding (multiset-assumption form): if
`ModalDerives Ax (toModal β)`, then `HS4ExtDerives (insert (toModal β) Ax) Γ α` implies
`HBBIExtDerives (insert β (toBBI '' Ax)) (Γ.map toBBI) (toBBI α)`. -/
theorem generalised_embedding_sound {K : Type u} {Ax : Set (ModalFormula K)}
    {β : BBIFormula K} {Γ : List (ModalFormula K)} {α : ModalFormula K}
    (hβ : ModalDerives Ax (toModal β))
    (h : HS4ExtDerives (insert (toModal β) Ax) Γ α) :
    HBBIExtDerives (insert β (toBBI '' Ax)) (Γ.map toBBI) (toBBI α) := by
  rw [hs4ExtDerives_iff_modalDerives_conjList] at h
  rw [hbbiExtDerives_iff_bbiExtDerives_conjList, ← toBBI_conjList, ← toBBI_imp]
  exact generalised_embedding_closed_sound hβ h

/-- Specialization of `generalised_embedding_sound` under the base `S4` side condition
`S4Derives (toModal β)`. -/
theorem generalised_embedding_sound_of_s4 {K : Type u} (Ax : Set (ModalFormula K))
    {β : BBIFormula K} {Γ : List (ModalFormula K)} {α : ModalFormula K}
    (hβ : S4Derives (toModal β))
    (h : HS4ExtDerives (insert (toModal β) Ax) Γ α) :
    HBBIExtDerives (insert β (toBBI '' Ax)) (Γ.map toBBI) (toBBI α) :=
  generalised_embedding_sound (ModalDerives.mono (Set.empty_subset Ax) hβ) h

/-- Exact `t`-conservativity characterization of the generalised embedding: under
`ModalDerives Ax (toModal β)`, the generalised embedding biconditional holds for all assumption
lists $\Gamma$ and modal formulas $\alpha$ if and only if $\beta$ is conservative for translated
modal formulas over $\mathbf{BBI} + t(Ax)$. -/
theorem generalised_embedding_iff_of_conservative {K : Type u} {Ax : Set (ModalFormula K)}
    {β : BBIFormula K} (hβ : ModalDerives Ax (toModal β)) :
    (∀ (Γ : List (ModalFormula K)) (α : ModalFormula K),
      HS4ExtDerives (insert (toModal β) Ax) Γ α ↔
        HBBIExtDerives (insert β (toBBI '' Ax)) (Γ.map toBBI) (toBBI α)) ↔
      (∀ ψ : ModalFormula K,
        BBIExtDerives (insert β (toBBI '' Ax)) (toBBI ψ) →
          BBIExtDerives (toBBI '' Ax) (toBBI ψ)) := by
  refine ⟨fun hiff ψ hder ↦ ?_, fun hcons Γ α ↦ ⟨generalised_embedding_sound hβ, fun h ↦ ?_⟩⟩
  · have hhs4 : HS4ExtDerives (insert (toModal β) Ax) [] ψ :=
      (hiff [] ψ).mpr ((hbbiExtDerives_nil_iff _ _).mpr hder)
    have hmod : ModalDerives Ax ψ :=
      (ModalDerives.insert_iff_of_derives hβ ψ).mp ((hs4ExtDerives_nil_iff _ _).mp hhs4)
    exact toBBI_sound_ext hmod
  · rw [hbbiExtDerives_iff_bbiExtDerives_conjList, ← toBBI_conjList, ← toBBI_imp] at h
    have hmod : ModalDerives Ax ((ModalFormula.conjList Γ).imp α) :=
      toBBI_faithful_ext (hcons _ h)
    rw [hs4ExtDerives_iff_modalDerives_conjList]
    exact ModalDerives.mono (Set.subset_insert _ _) hmod

/-- Indivisible-unit schema `BBI.iu`: $(I \land (\varphi * \psi)) \to \varphi$. -/
@[expose, nolint defsWithUnderscore]
def bbiIndivUnit {K : Type u} (φ ψ : BBIFormula K) : BBIFormula K :=
  (BBIFormula.unitI.and (φ.sepConj ψ)).imp φ

/-- Definitional expansion of `bbiIndivUnit`. -/
lemma bbiIndivUnit_def {K : Type u} (φ ψ : BBIFormula K) :
    bbiIndivUnit φ ψ = (BBIFormula.unitI.and (φ.sepConj ψ)).imp φ := rfl

/-- Divisibility axiom `BBI.d`: $\neg I \to (\neg I * \neg I)$. -/
@[expose, nolint defsWithUnderscore]
def bbiDiv {K : Type u} : BBIFormula K :=
  BBIFormula.unitI.neg.imp (BBIFormula.unitI.neg.sepConj BBIFormula.unitI.neg)

/-- Definitional expansion of `bbiDiv`. -/
lemma bbiDiv_def {K : Type u} :
    (bbiDiv : BBIFormula K) =
      BBIFormula.unitI.neg.imp (BBIFormula.unitI.neg.sepConj BBIFormula.unitI.neg) := rfl

/-- Totality schema `BBI.Tot`:
$(I \land ((\varphi * \psi) \mathrel{-\mkern-6mu*} \bot)) \to
((\varphi \mathrel{-\mkern-6mu*} \bot) \lor (\psi \mathrel{-\mkern-6mu*} \bot))$. -/
@[expose, nolint defsWithUnderscore]
def bbiTot {K : Type u} (φ ψ : BBIFormula K) : BBIFormula K :=
  (BBIFormula.unitI.and ((φ.sepConj ψ).magicWand .bot)).imp
    ((φ.magicWand .bot).or (ψ.magicWand .bot))

/-- Definitional expansion of `bbiTot`. -/
lemma bbiTot_def {K : Type u} (φ ψ : BBIFormula K) :
    bbiTot φ ψ =
      (BBIFormula.unitI.and ((φ.sepConj ψ).magicWand .bot)).imp
        ((φ.magicWand .bot).or (ψ.magicWand .bot)) := rfl

/-- Separating-conjunction elimination schema: $(\varphi * \psi) \to \varphi$. -/
@[expose, nolint defsWithUnderscore]
def bbiStarElim {K : Type u} (φ ψ : BBIFormula K) : BBIFormula K :=
  (φ.sepConj ψ).imp φ

/-- Definitional expansion of `bbiStarElim`. -/
lemma bbiStarElim_def {K : Type u} (φ ψ : BBIFormula K) :
    bbiStarElim φ ψ = (φ.sepConj ψ).imp φ := rfl

/-- Reverse translation of `bbiIndivUnit φ ψ` is derivable in `S4`. -/
theorem obs_5_2_bbiIndivUnit {K : Type u} (φ ψ : BBIFormula K) :
    S4Derives (toModal (bbiIndivUnit φ ψ)) :=
  ModalDerives.of_propTaut (fun v ↦ by
    simp only [bbiIndivUnit_def, toModal_imp, toModal_and, toModal_unitI, toModal_sepConj,
      ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
      ModalDerives.eval_toPropForm_top]
    cases (ModalDerives.toPropForm (toModal φ)).eval v <;>
      cases (ModalDerives.toPropForm (toModal ψ)).eval v <;> rfl)

/-- Reverse translation of `bbiDiv` is derivable in `S4`. -/
theorem obs_5_2_bbiDiv {K : Type u} : S4Derives (toModal (bbiDiv : BBIFormula K)) :=
  ModalDerives.of_propTaut (fun _ ↦ by
    simp [bbiDiv_def, toModal_imp, toModal_neg, toModal_unitI, toModal_sepConj])

/-- Reverse translation of `bbiTot φ ψ` is derivable in `S4`. -/
theorem obs_5_2_bbiTot {K : Type u} (φ ψ : BBIFormula K) :
    S4Derives (toModal (bbiTot φ ψ)) :=
  ModalDerives.of_propTaut (fun v ↦ by
    simp only [bbiTot_def, toModal_imp, toModal_and, toModal_unitI, toModal_magicWand,
      toModal_sepConj, toModal_bot, toModal_or, ModalDerives.eval_toPropForm_imp,
      ModalDerives.eval_toPropForm_and, ModalDerives.eval_toPropForm_top,
      ModalDerives.eval_toPropForm_or, ModalDerives.eval_toPropForm_bot,
      ModalDerives.eval_toPropForm_box]
    cases (ModalDerives.toPropForm (toModal φ)).eval v <;>
      cases (ModalDerives.toPropForm (toModal ψ)).eval v <;>
      cases v (ModalFormula.bot : ModalFormula K).box <;> rfl)

/-- Reverse translation of `bbiStarElim φ ψ` is derivable in `S4`. -/
theorem obs_5_2_bbiStarElim {K : Type u} (φ ψ : BBIFormula K) :
    S4Derives (toModal (bbiStarElim φ ψ)) :=
  ModalDerives.of_propTaut (fun v ↦ by
    simp only [bbiStarElim_def, toModal_imp, toModal_sepConj, ModalDerives.eval_toPropForm_imp,
      ModalDerives.eval_toPropForm_and]
    cases (ModalDerives.toPropForm (toModal φ)).eval v <;>
      cases (ModalDerives.toPropForm (toModal ψ)).eval v <;> rfl)

/-- Strict rooted preorder relation on `Option W` adjoining a fresh strict bottom element `none`
below a rooted preorder `(W, R, r₀)`. -/
@[expose, nolint defsWithUnderscore]
def strictRootedRel {W : Type w} (R : SetRel W W) : SetRel (Option W) (Option W) :=
  {p | match p.1, p.2 with
    | none, _ => True
    | some _, none => False
    | some u, some v => (u, v) ∈ R}

private lemma instIsReflStrictRootedRel {W : Type w} (R : SetRel W W) [R.IsRefl] :
    (strictRootedRel R).IsRefl where
  refl x := by
    cases x with
    | none => trivial
    | some u => exact R.refl u

private lemma instIsTransStrictRootedRel {W : Type w} (R : SetRel W W) [R.IsTrans] :
    (strictRootedRel R).IsTrans where
  trans x y z hxy hyz := by
    cases x with
    | none => trivial
    | some u =>
      cases y with
      | none => exact False.elim hxy
      | some v =>
        cases z with
        | none => exact False.elim hyz
        | some t => exact R.trans hxy hyz

/-- Resource frame on `Option W` adjoining a fresh indivisible unit `none` strictly below a
rooted preorder `(W, R, r₀)` while preserving modal satisfaction via the bounded morphism
`Option.elim · r₀ id`. -/
@[expose, nolint defsWithUnderscore]
def ResourceFrame.ofStrictRootedPreorder {W : Type w} (R : SetRel W W)
    [R.IsRefl] [R.IsTrans] :
    ResourceFrame (Option W) where
  e := none
  relSet a b :=
    { c | (a = none ∧ b = c) ∨ (b = none ∧ a = c) ∨
      (a ≠ none ∧ b ≠ none ∧ (a, c) ∈ strictRootedRel R ∧ (b, c) ∈ strictRootedRel R) }
  identity_mem r₁ r₂ := by
    refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
    rintro (⟨_, h⟩ | ⟨h1, h2⟩ | ⟨hne, _⟩)
    · exact h
    · exact h1.trans h2
    · exact False.elim (hne rfl)
  commutativity_mem r₁ r₂ r₃ := by
    refine ⟨?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h4, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h4, h3⟩)
  associativity_mem r₁ r₂ r₃ r₄ := by
    let _ : (strictRootedRel R).IsRefl := instIsReflStrictRootedRel R
    let _ : (strictRootedRel R).IsTrans := instIsTransStrictRootedRel R
    rintro ⟨r', h23, h1⟩
    by_cases hr₁ : r₁ = none
    · rcases h1 with ⟨_, h1b⟩ | ⟨h1a, h1b⟩ | ⟨hne, _⟩
      · exact ⟨r₂, Or.inl ⟨hr₁, rfl⟩, h1b ▸ h23⟩
      · exact ⟨r₂, Or.inl ⟨hr₁, rfl⟩, (h1a.trans (hr₁.symm.trans h1b)) ▸ h23⟩
      · exact False.elim (hne hr₁)
    · by_cases hr₂ : r₂ = none
      · rcases h23 with ⟨_, h2b⟩ | ⟨h2a, h2b⟩ | ⟨hne, _⟩
        · exact ⟨r₁, Or.inr (Or.inl ⟨hr₂, rfl⟩), h2b.symm ▸ h1⟩
        · exact ⟨r₁, Or.inr (Or.inl ⟨hr₂, rfl⟩), (h2a.trans (hr₂.symm.trans h2b)).symm ▸ h1⟩
        · exact False.elim (hne hr₂)
      · by_cases hr₃ : r₃ = none
        · rcases h23 with ⟨h, _⟩ | ⟨_, h2b⟩ | ⟨_, hne, _⟩
          · exact False.elim (hr₂ h)
          · exact ⟨r₄, h2b.symm ▸ h1, Or.inr (Or.inl ⟨hr₃, rfl⟩)⟩
          · exact False.elim (hne hr₃)
        · rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h2r', h3r'⟩
          · exact False.elim (hr₂ h)
          · exact False.elim (hr₃ h)
          · have h1r4 : (r₁, r₄) ∈ strictRootedRel R := by
              rcases h1 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, _, h14, _⟩
              · exact False.elim (hr₁ h)
              · exact (strictRootedRel R).refl r₁
              · exact h14
            have h2r4 : (r₂, r₄) ∈ strictRootedRel R := by
              rcases h1 with ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, hr'4⟩
              · exact False.elim (hr₁ h)
              · cases r₂ with
                | none => exact False.elim (hr₂ rfl)
                | some _ => exact False.elim h2r'
              · exact (strictRootedRel R).trans h2r' hr'4
            have h3r4 : (r₃, r₄) ∈ strictRootedRel R := by
              rcases h1 with ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, hr'4⟩
              · exact False.elim (hr₁ h)
              · cases r₃ with
                | none => exact False.elim (hr₃ rfl)
                | some _ => exact False.elim h3r'
              · exact (strictRootedRel R).trans h3r' hr'4
            have hr₄ : r₄ ≠ none := by
              rintro rfl
              cases r₁ with
              | none => exact hr₁ rfl
              | some _ => exact h1r4
            exact ⟨r₄, Or.inr (Or.inr ⟨hr₁, hr₂, h1r4, h2r4⟩),
              Or.inr (Or.inr ⟨hr₄, hr₃, (strictRootedRel R).refl r₄, h3r4⟩)⟩

@[simp] lemma ResourceFrame.ofStrictRootedPreorder_e {W : Type w} (R : SetRel W W)
    [R.IsRefl] [R.IsTrans] :
    (ResourceFrame.ofStrictRootedPreorder R).e = none := rfl

@[simp] lemma ResourceFrame.ofStrictRootedPreorder_rel {W : Type w} (R : SetRel W W)
    [R.IsRefl] [R.IsTrans] (a b c : Option W) :
    (ResourceFrame.ofStrictRootedPreorder R).rel a b c ↔
      (a = none ∧ b = c) ∨ (b = none ∧ a = c) ∨
        (a ≠ none ∧ b ≠ none ∧ (a, c) ∈ strictRootedRel R ∧ (b, c) ∈ strictRootedRel R) :=
  Iff.rfl

/-- The induced `S4` relation of `ResourceFrame.ofStrictRootedPreorder R` is `strictRootedRel R`. -/
@[simp] theorem inducedS4Rel_ofStrictRootedPreorder {W : Type w} (R : SetRel W W)
    [R.IsRefl] [R.IsTrans] :
    (ResourceFrame.ofStrictRootedPreorder R).inducedS4Rel = strictRootedRel R := by
  let _ : (strictRootedRel R).IsRefl := instIsReflStrictRootedRel R
  ext ⟨a, b⟩
  simp only [ResourceFrame.mem_inducedS4Rel_iff, ResourceFrame.ofStrictRootedPreorder]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨c, ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, _, _, hab⟩⟩
    · exact (strictRootedRel R).refl a
    · trivial
    · exact hab
  · cases a with
    | none => exact ⟨b, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | some u =>
      cases b with
      | none => exact False.elim hab
      | some v =>
        exact ⟨some v, Or.inr (Or.inr ⟨Option.some_ne_none v, Option.some_ne_none u,
          R.refl v, hab⟩)⟩

/-- Projection `Option.elim · r₀ id` is a frame bounded morphism from `strictRootedRel R` onto
any rooted preorder `(W, R, r₀)`. -/
theorem isFrameBoundedMorphism_strictRootedRel {W : Type w} (R : SetRel W W) [R.IsRefl]
    (r₀ : W) (hroot : ∀ w : W, (r₀, w) ∈ R) :
    (strictRootedRel R).IsFrameBoundedMorphism R (fun x : Option W ↦ x.elim r₀ id) := by
  refine ⟨fun x y hxy ↦ ?_, fun x u hxu ↦ ⟨some u, ?_, rfl⟩⟩
  · cases x with
    | none =>
      cases y with
      | none => exact R.refl r₀
      | some v => exact hroot v
    | some u =>
      cases y with
      | none => exact False.elim hxy
      | some v => exact hxy
  · cases x with
    | none => trivial
    | some w => exact hxu

/-- Every instance of `bbiIndivUnit` holds on `ResourceFrame.ofStrictRootedPreorder R`. -/
theorem validOnFrame_bbiIndivUnit_ofStrictRootedPreorder {K : Type u} {W : Type w}
    (R : SetRel W W) [R.IsRefl] [R.IsTrans] (φ ψ : BBIFormula K) :
    (bbiIndivUnit φ ψ).ValidOnFrame (ResourceFrame.ofStrictRootedPreorder R) := by
  intro v r
  simp only [bbiIndivUnit_def, BBIFormula.forces_imp, BBIFormula.forces_and,
    BBIFormula.forces_unitI, BBIFormula.forces_sepConj, ResourceFrame.ofStrictRootedPreorder]
  rintro ⟨rfl, r₁, r₂, hrel, hφ, _⟩
  rcases hrel with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨hne₁, _, h₁, _⟩
  · exact hφ
  · exact hφ
  · cases r₁ with
    | none => exact False.elim (hne₁ rfl)
    | some _ => exact False.elim h₁

/-- `bbiDiv` holds on `ResourceFrame.ofStrictRootedPreorder R`. -/
theorem validOnFrame_bbiDiv_ofStrictRootedPreorder {K : Type u} {W : Type w}
    (R : SetRel W W) [R.IsRefl] [R.IsTrans] :
    (bbiDiv : BBIFormula K).ValidOnFrame (ResourceFrame.ofStrictRootedPreorder R) := by
  intro v r
  simp only [bbiDiv_def, BBIFormula.forces_imp, BBIFormula.forces_neg, BBIFormula.forces_unitI,
    BBIFormula.forces_sepConj, ResourceFrame.ofStrictRootedPreorder]
  intro hne
  cases r with
  | none => exact False.elim (hne rfl)
  | some w =>
    exact ⟨some w, some w, Or.inr (Or.inr ⟨Option.some_ne_none w, Option.some_ne_none w,
      R.refl w, R.refl w⟩), hne, hne⟩

/-- All instances of `BBI.iu` and `BBI.d` together are `t`-conservative over `BBI + t(Ax)` for
every modal axiom set `Ax`. -/
theorem iu_d_tConservative {K : Type u} (Ax : Set (ModalFormula K))
    {Extra : Set (BBIFormula K)}
    (hExtra : ∀ γ ∈ Extra, (∃ φ ψ : BBIFormula K, γ = bbiIndivUnit φ ψ) ∨ γ = bbiDiv)
    {ψ : ModalFormula K}
    (h : BBIExtDerives (Extra ∪ (toBBI '' Ax)) (toBBI ψ)) :
    BBIExtDerives (toBBI '' Ax) (toBBI ψ) := by
  rw [← toBBI_iff_ext]
  apply modal_canon_complete Ax
  intro w₀
  let R := ModalDerives.canonicalRel Ax
  let V := ModalDerives.canonicalVal Ax
  let U : Set (ModalDerives.CanonicalWorld Ax) := {w | (w₀, w) ∈ R}
  have hU : R.IsUpwardClosed U := fun _ _ hw hvw ↦ R.trans hw hvw
  let R₀ := R.induce U
  have : R₀.IsRefl := ⟨fun u ↦ R.refl u.1⟩
  have : R₀.IsTrans := ⟨fun _ _ _ h1 h2 ↦ R.trans h1 h2⟩
  let r₀ : U := ⟨w₀, R.refl w₀⟩
  have hroot : ∀ u : U, (r₀, u) ∈ R₀ := fun u ↦ u.2
  let V₀ := SetRel.restrictVal U V
  let f : Option U → U := fun x ↦ x.elim r₀ id
  let V' : K → Set (Option U) := fun k ↦ f ⁻¹' V₀ k
  have hbm : (strictRootedRel R₀).IsBoundedMorphism V' R₀ V₀ f :=
    (isFrameBoundedMorphism_strictRootedRel R₀ r₀ hroot).isBoundedMorphism_preimage V₀
  let F : ResourceFrame (Option U) := ResourceFrame.ofStrictRootedPreorder R₀
  have hAx_F : ∀ γ ∈ Extra ∪ (toBBI '' Ax), γ.ValidInModel F V' := by
    rintro γ (hE | ⟨α, hα, rfl⟩) x
    · rcases hExtra γ hE with ⟨φ, χ, rfl⟩ | rfl
      · exact validOnFrame_bbiIndivUnit_ofStrictRootedPreorder R₀ φ χ V' x
      · exact validOnFrame_bbiDiv_ofStrictRootedPreorder R₀ V' x
    · rw [forces_toBBI_iff, inducedS4Rel_ofStrictRootedPreorder, hbm.satisfies_iff x α,
        hU.satisfies_induce_iff V (f x) α]
      exact ModalDerives.canonicalModel_validInModel_ax Ax α hα (f x).1
  have hψ_none : (toBBI ψ).Forces F V' none := BBIExtDerives.validInModel hAx_F h none
  rw [forces_toBBI_iff, inducedS4Rel_ofStrictRootedPreorder, hbm.satisfies_iff none ψ] at hψ_none
  exact (hU.satisfies_induce_iff V r₀ ψ).mp hψ_none

/-- Full generalised-embedding equivalence holds unconditionally when `β` is any instance of
`BBI.iu`. -/
theorem generalised_embedding_iff_bbiIndivUnit {K : Type u} (Ax : Set (ModalFormula K))
    (φ₁ φ₂ : BBIFormula K) (Γ : List (ModalFormula K)) (α : ModalFormula K) :
    HS4ExtDerives (insert (toModal (bbiIndivUnit φ₁ φ₂)) Ax) Γ α ↔
      HBBIExtDerives (insert (bbiIndivUnit φ₁ φ₂) (toBBI '' Ax))
        (Γ.map toBBI) (toBBI α) := by
  have hβ : ModalDerives Ax (toModal (bbiIndivUnit φ₁ φ₂)) :=
    ModalDerives.mono (Set.empty_subset Ax) (obs_5_2_bbiIndivUnit φ₁ φ₂)
  refine (generalised_embedding_iff_of_conservative hβ).mpr (fun ψ hder ↦ ?_) Γ α
  refine iu_d_tConservative Ax (Extra := {bbiIndivUnit φ₁ φ₂}) ?_ ?_
  · rintro γ rfl
    exact Or.inl ⟨φ₁, φ₂, rfl⟩
  · rwa [Set.singleton_union]

/-- Full generalised-embedding equivalence holds unconditionally when `β` is `bbiDiv` (`BBI.d`). -/
theorem generalised_embedding_iff_bbiDiv {K : Type u} (Ax : Set (ModalFormula K))
    (Γ : List (ModalFormula K)) (α : ModalFormula K) :
    HS4ExtDerives (insert (toModal bbiDiv) Ax) Γ α ↔
      HBBIExtDerives (insert bbiDiv (toBBI '' Ax)) (Γ.map toBBI) (toBBI α) := by
  have hβ : ModalDerives Ax (toModal bbiDiv) :=
    ModalDerives.mono (Set.empty_subset Ax) obs_5_2_bbiDiv
  refine (generalised_embedding_iff_of_conservative hβ).mpr (fun ψ hder ↦ ?_) Γ α
  refine iu_d_tConservative Ax (Extra := {bbiDiv}) ?_ ?_
  · rintro γ rfl
    exact Or.inr rfl
  · rwa [Set.singleton_union]

/-- Three-element non-deterministic resource frame on `Option Bool` with unit `none`, where
`p₀ * ¬p₀` holds at every state (witnessing extra-axiom soundness counterexamples). -/
@[expose, nolint defsWithUnderscore]
def threeElemNonDetFrame : ResourceFrame (Option Bool) where
  e := none
  relSet a b := { c | (a = none ∧ b = c) ∨ (b = none ∧ a = c) ∨ (a ≠ none ∧ b ≠ none) }
  identity_mem r₁ r₂ := by
    refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
    rintro (⟨_, h⟩ | ⟨h1, h2⟩ | ⟨hne, _⟩)
    · exact h
    · exact h1.trans h2
    · exact False.elim (hne rfl)
  commutativity_mem r₁ r₂ r₃ := by
    refine ⟨?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  associativity_mem r₁ r₂ r₃ r₄ := by
    rintro ⟨r', h23, h1⟩
    by_cases hr₁ : r₁ = none
    · rcases h1 with ⟨_, h1b⟩ | ⟨h1a, h1b⟩ | ⟨hne, _⟩
      · exact ⟨r₂, Or.inl ⟨hr₁, rfl⟩, h1b ▸ h23⟩
      · exact ⟨r₂, Or.inl ⟨hr₁, rfl⟩, (h1a.trans (hr₁.symm.trans h1b)) ▸ h23⟩
      · exact False.elim (hne hr₁)
    · by_cases hr₂ : r₂ = none
      · rcases h23 with ⟨_, h2b⟩ | ⟨h2a, h2b⟩ | ⟨hne, _⟩
        · exact ⟨r₁, Or.inr (Or.inl ⟨hr₂, rfl⟩), h2b.symm ▸ h1⟩
        · exact ⟨r₁, Or.inr (Or.inl ⟨hr₂, rfl⟩), (h2a.trans (hr₂.symm.trans h2b)).symm ▸ h1⟩
        · exact False.elim (hne hr₂)
      · by_cases hr₃ : r₃ = none
        · rcases h23 with ⟨h, _⟩ | ⟨_, h2b⟩ | ⟨_, hne⟩
          · exact False.elim (hr₂ h)
          · exact ⟨r₄, h2b.symm ▸ h1, Or.inr (Or.inl ⟨hr₃, rfl⟩)⟩
          · exact False.elim (hne hr₃)
        · exact ⟨some true, Or.inr (Or.inr ⟨hr₁, hr₂⟩),
            Or.inr (Or.inr ⟨Option.some_ne_none true, hr₃⟩)⟩

/-- Unit element of `threeElemNonDetFrame`. -/
@[simp] lemma threeElemNonDetFrame_e : threeElemNonDetFrame.e = none := rfl

/-- Ternary resource relation of `threeElemNonDetFrame`. -/
@[simp] lemma threeElemNonDetFrame_rel (a b c : Option Bool) :
    threeElemNonDetFrame.rel a b c ↔
      (a = none ∧ b = c) ∨ (b = none ∧ a = c) ∨ (a ≠ none ∧ b ≠ none) := Iff.rfl

/-- Counterexample 1 to the generalised embedding: under the precondition
$\vdash_{\mathbf{S4} + \alpha} [\beta]'$, taking $\alpha = \bot$ and $\beta = p_0 * \neg p_0$
satisfies `ModalDerives {α} (toModal β)` and `HS4ExtDerives {toModal β} [] α`, while
`¬ HBBIExtDerives {β} [] (toBBI α)` and `¬ BBIExtDerives {β} (toBBI α)`. -/
theorem not_generalised_embedding_literal_precond :
    let α : ModalFormula ℕ := .bot
    let β : BBIFormula ℕ := (BBIFormula.var 0).sepConj (BBIFormula.var 0).neg
    ModalDerives {α} (toModal β) ∧
      HS4ExtDerives {toModal β} [] α ∧
      ¬ HBBIExtDerives {β} [] (toBBI α) ∧
      ¬ BBIExtDerives {β} (toBBI α) := by
  intro α β
  have hpre : ModalDerives {α} (toModal β) :=
    .mp (.cpc (.bot_elim _)) (.ax_mem rfl)
  have hmod : ModalDerives {toModal β} α := by
    have step : ModalDerives {toModal β} ((toModal β).imp .bot) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [β, toModal_sepConj, toModal_var, toModal_neg, ModalDerives.eval_toPropForm_imp,
          ModalDerives.eval_toPropForm_and, ModalDerives.eval_toPropForm_neg,
          ModalDerives.eval_toPropForm_var, ModalDerives.eval_toPropForm_bot]
        cases v (ModalFormula.var 0) <;> rfl)
    exact .mp step (.ax_mem rfl)
  have hnot_bbi : ¬ BBIExtDerives {β} (toBBI α) := by
    intro hder
    let v : ℕ → Set (Option Bool) := fun _ ↦ {some true}
    have hAx : ∀ γ ∈ ({β} : Set (BBIFormula ℕ)), γ.ValidInModel threeElemNonDetFrame v := by
      rintro γ rfl r
      exact ⟨some true, some false,
        Or.inr (Or.inr ⟨Option.some_ne_none true, Option.some_ne_none false⟩), rfl,
        fun hEq ↦ Bool.noConfusion (Option.some.inj hEq)⟩
    exact BBIExtDerives.validInModel hAx hder none
  exact ⟨hpre, (hs4ExtDerives_nil_iff _ _).mpr hmod,
    fun h ↦ hnot_bbi ((hbbiExtDerives_nil_iff _ _).mp h), hnot_bbi⟩

/-- Counterexample 2a to the generalised embedding: even under `S4Derives (toModal β)`, the
`*-elimination` instance $\beta = (p_0 * \top) \to p_0$ satisfies
`HBBIExtDerives {β} [] (toBBI α)` at $\alpha = p_0 \to \Box p_0$ while
`¬ HS4ExtDerives {toModal β} [] α`. -/
theorem not_generalised_embedding_starElim :
    S4Derives (toModal (bbiStarElim (BBIFormula.var 0) .top)) ∧
      HBBIExtDerives {bbiStarElim (BBIFormula.var 0) .top} []
        (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) ∧
      BBIExtDerives {bbiStarElim (BBIFormula.var 0) .top}
        (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) ∧
      ¬ HS4ExtDerives {toModal (bbiStarElim (BBIFormula.var 0) .top)} []
        ((ModalFormula.var 0).imp (ModalFormula.var 0).box) ∧
      ¬ ModalDerives {toModal (bbiStarElim (BBIFormula.var 0) .top)}
        ((ModalFormula.var 0).imp (ModalFormula.var 0).box) := by
  let α : ModalFormula ℕ := (ModalFormula.var 0).imp (ModalFormula.var 0).box
  let β : BBIFormula ℕ := bbiStarElim (BBIFormula.var 0) .top
  have hs4 : S4Derives (toModal β) := obs_5_2_bbiStarElim (BBIFormula.var 0) .top
  have hbbi : BBIExtDerives {β} (toBBI α) := .wand2 (.ax_mem rfl)
  have hnot_mod : ¬ ModalDerives {toModal β} α := fun h ↦
    not_s4Derives_var_imp_box_var ((ModalDerives.insert_iff_of_derives hs4 α).mp
      (by simpa using h))
  exact ⟨hs4, (hbbiExtDerives_nil_iff _ _).mpr hbbi, hbbi,
    fun h ↦ hnot_mod ((hs4ExtDerives_nil_iff _ _).mp h), hnot_mod⟩

/-- Counterexample 2b to the generalised embedding: under `S4Derives (toModal β)`,
$\beta = p_0 \to (\top \mathrel{-\mkern-6mu*} p_0)$ satisfies `HBBIExtDerives {β} [] (toBBI α)`
at $\alpha = p_0 \to \Box p_0$ while `¬ HS4ExtDerives {toModal β} [] α`. -/
theorem not_generalised_embedding_imp_wand :
    S4Derives (toModal ((BBIFormula.var 0).imp (.magicWand .top (BBIFormula.var 0)))) ∧
      HBBIExtDerives {(BBIFormula.var 0).imp (.magicWand .top (BBIFormula.var 0))} []
        (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) ∧
      BBIExtDerives {(BBIFormula.var 0).imp (.magicWand .top (BBIFormula.var 0))}
        (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) ∧
      ¬ HS4ExtDerives {toModal ((BBIFormula.var 0).imp (.magicWand .top (BBIFormula.var 0)))} []
        ((ModalFormula.var 0).imp (ModalFormula.var 0).box) ∧
      ¬ ModalDerives {toModal ((BBIFormula.var 0).imp (.magicWand .top (BBIFormula.var 0)))}
        ((ModalFormula.var 0).imp (ModalFormula.var 0).box) := by
  let α : ModalFormula ℕ := (ModalFormula.var 0).imp (ModalFormula.var 0).box
  let β : BBIFormula ℕ := (BBIFormula.var 0).imp (.magicWand .top (BBIFormula.var 0))
  have hs4 : S4Derives (toModal β) :=
    ModalDerives.of_propTaut (fun v ↦ by
      simp only [β, toModal_imp, toModal_var, toModal_magicWand, toModal_top,
        ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_var,
        ModalDerives.eval_toPropForm_top, ModalDerives.eval_toPropForm_or,
        ModalDerives.eval_toPropForm_box]
      cases v (ModalFormula.var 0) <;> cases v (ModalFormula.var 0).box <;> rfl)
  have hbbi : BBIExtDerives {β} (toBBI α) := .ax_mem rfl
  have hnot_mod : ¬ ModalDerives {toModal β} α := fun h ↦
    not_s4Derives_var_imp_box_var ((ModalDerives.insert_iff_of_derives hs4 α).mp
      (by simpa using h))
  exact ⟨hs4, (hbbiExtDerives_nil_iff _ _).mpr hbbi, hbbi,
    fun h ↦ hnot_mod ((hs4ExtDerives_nil_iff _ _).mp h), hnot_mod⟩

/-- Refutation of the `S4.2` axiom $\Diamond\Box p_0 \to \Box\Diamond p_0$ in `S4Derives` on a
3-world branching reflexive-transitive Kripke frame. -/
theorem not_s4Derives_s4_2_var :
    ¬ S4Derives ((ModalFormula.var 0).box.dia.imp (ModalFormula.var 0).dia.box) := by
  intro h
  let R : SetRel (Fin 3) (Fin 3) := {p | p.1 = 0 ∨ p.1 = p.2}
  have : R.IsRefl := ⟨fun _ ↦ Or.inr rfl⟩
  have : R.IsTrans := ⟨by
    rintro a b c (ha0 | hab') hbc
    · exact Or.inl ha0
    · have hab'' : a = b := hab'
      exact hab'' ▸ hbc⟩
  let V : ℕ → Set (Fin 3) := fun _ ↦ {1}
  have hval := S4Derives.validInModel R V h 0
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_dia,
    ModalFormula.satisfies_box, ModalFormula.satisfies_var] at hval
  obtain ⟨d, h2d, hd1⟩ := hval ⟨1, Or.inl rfl, fun v h1v ↦ by
      rcases h1v with h10 | h1v'
      · exact absurd (show (1 : Fin 3) = 0 from h10) (by decide)
      · exact h1v'.symm⟩
    2 (Or.inl rfl)
  rcases h2d with h20 | h2d'
  · exact absurd (show (2 : Fin 3) = 0 from h20) (by decide)
  · exact absurd (show (2 : Fin 3) = 1 from h2d'.trans hd1) (by decide)

/-- Counterexample 2c to the generalised embedding (`BBI.Tot`): even though
`S4Derives (toModal β)` holds for every instance of `bbiTot`, taking
$\beta = \mathrm{bbiTot}\ t(\Box p_0)\ t(\Box \neg p_0)$ and
$\alpha = \Diamond\Box p_0 \to \Box\Diamond p_0$ yields `BBIExtDerives {β} (toBBI α)` and
`HBBIExtDerives {β} [] (toBBI α)`, whereas `¬ ModalDerives {toModal β} α` and
`¬ HS4ExtDerives {toModal β} [] α`. -/
theorem not_generalised_embedding_bbiTot :
    S4Derives (toModal
        (bbiTot (toBBI (ModalFormula.var 0).box) (toBBI (ModalFormula.var 0).neg.box))) ∧
      HBBIExtDerives
        {bbiTot (toBBI (ModalFormula.var 0).box) (toBBI (ModalFormula.var 0).neg.box)} []
        (toBBI ((ModalFormula.var 0).box.dia.imp (ModalFormula.var 0).dia.box)) ∧
      BBIExtDerives
        {bbiTot (toBBI (ModalFormula.var 0).box) (toBBI (ModalFormula.var 0).neg.box)}
        (toBBI ((ModalFormula.var 0).box.dia.imp (ModalFormula.var 0).dia.box)) ∧
      ¬ HS4ExtDerives {(toModal
          (bbiTot (toBBI (ModalFormula.var 0).box) (toBBI (ModalFormula.var 0).neg.box)))} []
        ((ModalFormula.var 0).box.dia.imp (ModalFormula.var 0).dia.box) ∧
      ¬ ModalDerives {(toModal
          (bbiTot (toBBI (ModalFormula.var 0).box) (toBBI (ModalFormula.var 0).neg.box)))}
        ((ModalFormula.var 0).box.dia.imp (ModalFormula.var 0).dia.box) := by
  let α : ModalFormula ℕ := (ModalFormula.var 0).box.dia.imp (ModalFormula.var 0).dia.box
  let β : BBIFormula ℕ :=
    bbiTot (toBBI (ModalFormula.var 0).box) (toBBI (ModalFormula.var 0).neg.box)
  have hs4 : S4Derives (toModal β) := obs_5_2_bbiTot _ _
  have hbbi : BBIExtDerives {β} (toBBI α) := by
    refine BBIExtDerives.complete_of_validInModel (Ax := {β}) (fun M F v hAx r ↦ ?_)
    have hAx_e := hAx β rfl F.e
    simp only [β, bbiTot_def, BBIFormula.forces_imp, BBIFormula.forces_and,
      BBIFormula.forces_unitI, BBIFormula.forces_magicWand, BBIFormula.forces_bot] at hAx_e
    have hdisj : (∀ r₁ : M, ¬ (toBBI (ModalFormula.var 0).box).Forces F v r₁) ∨
        (∀ r₁ : M, ¬ (toBBI (ModalFormula.var 0).neg.box).Forces F v r₁) := by
      have hdisj0 := hAx_e ⟨by trivial, fun r₁ r₂ _ hsep ↦ by
        rcases hsep with ⟨a, b, hab, ha, hb⟩
        simp only [toBBI_box, BBIFormula.forces_magicWand, BBIFormula.forces_top,
          toBBI_neg, BBIFormula.forces_neg] at ha hb
        exact hb a r₁ ((F.commutativity a b r₁).mp hab) trivial
          (ha b r₁ hab trivial)⟩
      rcases hdisj0 with hL | hR
      · exact Or.inl fun r₁ hr₁ ↦ hL r₁ r₁ ((F.identity r₁ r₁).mpr rfl) hr₁
      · exact Or.inr fun r₁ hr₁ ↦ hR r₁ r₁ ((F.identity r₁ r₁).mpr rfl) hr₁
    rw [forces_toBBI_iff]
    simp only [α, ModalFormula.satisfies_imp, ModalFormula.satisfies_dia,
      ModalFormula.satisfies_box]
    rintro ⟨w₁, _, hw₁⟩ w₂ _
    rcases hdisj with hL | hR
    · refine False.elim (hL w₁ ?_)
      rw [forces_toBBI_iff]
      exact hw₁
    · have hnot : ¬ (ModalFormula.var 0).neg.box.Satisfies F.inducedS4Rel v w₂ := by
        intro hw₂
        exact hR w₂ ((forces_toBBI_iff F v w₂ _).mpr hw₂)
      simp only [ModalFormula.satisfies_box, ModalFormula.satisfies_neg] at hnot
      push Not at hnot
      exact hnot
  have hnot_mod : ¬ ModalDerives {toModal β} α := fun h ↦
    not_s4Derives_s4_2_var ((ModalDerives.insert_iff_of_derives hs4 α).mp (by simpa using h))
  exact ⟨hs4, (hbbiExtDerives_nil_iff _ _).mpr hbbi, hbbi,
    fun h ↦ hnot_mod ((hs4ExtDerives_nil_iff _ _).mp h), hnot_mod⟩

end GeneralisedEmbeddingAndObservation52

section InducedFrameSemantics

/-- Model-level bridge: a modal formula $\varphi$ is valid in the induced `S4` model
$(\mathcal{U}(\mathcal{F}), V)$ if and only if $t(\varphi)$ is valid in $(\mathcal{F}, V)$. -/
theorem validInModel_iff_validInInducedS4Rel {K : Type u} {M : Type w}
    (F : ResourceFrame M) (V : K → Set M) (φ : ModalFormula K) :
    φ.ValidInModel F.inducedS4Rel V ↔ (toBBI φ).ValidInModel F V := by
  simp only [ModalFormula.validInModel_iff, BBIFormula.validInModel_iff, forces_toBBI_iff]

/-- Induced frame validity bridge: for every `ResourceFrame` $\mathcal{F}$ and modal formula
$\varphi$, $\varphi$ holds on the induced `S4` frame $\mathcal{U}(\mathcal{F})$ if and only if
$t(\varphi)$ holds on $\mathcal{F}$. -/
theorem validOnFrame_iff_validOnInducedS4Rel {K : Type u} {M : Type w}
    (F : ResourceFrame M) (φ : ModalFormula K) :
    φ.ValidOnFrame F.inducedS4Rel ↔ (toBBI φ).ValidOnFrame F := by
  simp only [ModalFormula.validOnFrame_iff, BBIFormula.validOnFrame_iff, forces_toBBI_iff]

/-- Frame-class transfer: for any class `K_cls` of `S4` frames characterized by frame validity of
a modal formula $\varphi$, a `ResourceFrame` $\mathcal{F}$ has $\mathcal{U}(\mathcal{F}) \in
K\_cls$ if and only if $\mathcal{F} \models t(\varphi)$. -/
theorem inducedS4Rel_mem_class_iff {K : Type u} {M : Type w}
    (K_cls : ∀ {W : Type w}, SetRel W W → Prop) (φ : ModalFormula K)
    (hchar : ∀ {W : Type w} (R : SetRel W W) [R.IsRefl] [R.IsTrans],
      K_cls R ↔ φ.ValidOnFrame R)
    (F : ResourceFrame M) :
    K_cls F.inducedS4Rel ↔ (toBBI φ).ValidOnFrame F :=
  (hchar F.inducedS4Rel).trans (validOnFrame_iff_validOnInducedS4Rel F φ)

end InducedFrameSemantics

section Table1FrameCorrespondences

/-- `S4.2` modal axiom schema $\Diamond\Box\alpha \to \Box\Diamond\alpha$. -/
@[expose, nolint defsWithUnderscore]
def s42Axiom {K : Type u} (α : ModalFormula K) : ModalFormula K :=
  α.box.dia.imp α.dia.box

/-- Definitional expansion of `s42Axiom`. -/
lemma s42Axiom_def {K : Type u} (α : ModalFormula K) :
    s42Axiom α = α.box.dia.imp α.dia.box := rfl

/-- `S4.3` modal axiom schema $\Box(\Box\alpha \to \beta) \lor \Box(\Box\beta \to \alpha)$. -/
@[expose, nolint defsWithUnderscore]
def s43Axiom {K : Type u} (α β : ModalFormula K) : ModalFormula K :=
  ((α.box.imp β).box).or ((β.box.imp α).box)

/-- Definitional expansion of `s43Axiom`. -/
lemma s43Axiom_def {K : Type u} (α β : ModalFormula K) :
    s43Axiom α β = ((α.box.imp β).box).or ((β.box.imp α).box) := rfl

/-- `S5` modal axiom schema $\alpha \to \Box\Diamond\alpha$ (axiom `B` over `S4`). -/
@[expose, nolint defsWithUnderscore]
def s5Axiom {K : Type u} (α : ModalFormula K) : ModalFormula K :=
  α.imp α.dia.box

/-- Definitional expansion of `s5Axiom`. -/
lemma s5Axiom_def {K : Type u} (α : ModalFormula K) :
    s5Axiom α = α.imp α.dia.box := rfl

/-- Confluence (Church–Rosser / directedness above common predecessors) of a binary relation `R`. -/
@[expose, nolint defsWithUnderscore]
def IsConfluentRel {W : Type w} (R : SetRel W W) : Prop :=
  ∀ a b c : W, (a, b) ∈ R → (a, c) ∈ R → ∃ d : W, (b, d) ∈ R ∧ (c, d) ∈ R

/-- Definitional expansion of `IsConfluentRel`. -/
lemma isConfluentRel_def {W : Type w} (R : SetRel W W) :
    IsConfluentRel R =
      (∀ a b c : W, (a, b) ∈ R → (a, c) ∈ R → ∃ d : W, (b, d) ∈ R ∧ (c, d) ∈ R) := rfl

/-- Weak connectedness (piecewise linearity above every point) of a binary relation `R`. -/
@[expose, nolint defsWithUnderscore]
def IsWeaklyConnectedRel {W : Type w} (R : SetRel W W) : Prop :=
  ∀ a b c : W, (a, b) ∈ R → (a, c) ∈ R → (b, c) ∈ R ∨ (c, b) ∈ R

/-- Definitional expansion of `IsWeaklyConnectedRel`. -/
lemma isWeaklyConnectedRel_def {W : Type w} (R : SetRel W W) :
    IsWeaklyConnectedRel R =
      (∀ a b c : W, (a, b) ∈ R → (a, c) ∈ R → (b, c) ∈ R ∨ (c, b) ∈ R) := rfl

/-- Total comparability (linearity) of a binary relation `R`. -/
@[expose, nolint defsWithUnderscore]
def IsLinearRel {W : Type w} (R : SetRel W W) : Prop :=
  ∀ a b : W, (a, b) ∈ R ∨ (b, a) ∈ R

/-- Definitional expansion of `IsLinearRel`. -/
lemma isLinearRel_def {W : Type w} (R : SetRel W W) :
    IsLinearRel R = (∀ a b : W, (a, b) ∈ R ∨ (b, a) ∈ R) := rfl

/-- Modal `S4.2` correspondence: `IsConfluentRel R` holds iff every instance of `s42Axiom`
is valid on `R` (for any inhabited variable type `K`). -/
theorem isConfluentRel_iff_forall_validOnFrame_s4_2 {K : Type u} [Nonempty K] {W : Type w}
    (R : SetRel W W) :
    IsConfluentRel R ↔ ∀ α : ModalFormula K, (s42Axiom α).ValidOnFrame R := by
  refine ⟨fun hconf α V a ↦ ?_, fun hval a b c hab hac ↦ ?_⟩
  · simp only [s42Axiom_def, ModalFormula.satisfies_imp, ModalFormula.satisfies_dia,
      ModalFormula.satisfies_box]
    rintro ⟨b, hab, hbox⟩ c hac
    obtain ⟨d, hbd, hcd⟩ := hconf a b c hab hac
    exact ⟨d, hcd, hbox d hbd⟩
  · let k : K := Classical.arbitrary K
    let V : K → Set W := fun _ ↦ {x | (b, x) ∈ R}
    have ha := hval (.var k) V a
    simp only [s42Axiom_def, ModalFormula.satisfies_imp, ModalFormula.satisfies_dia,
      ModalFormula.satisfies_box, ModalFormula.satisfies_var, V, Set.mem_ofPred_eq] at ha
    obtain ⟨d, hcd, hbd⟩ := ha ⟨b, hab, fun _ hbx ↦ hbx⟩ c hac
    exact ⟨d, hbd, hcd⟩

/-- Modal `S4.3` correspondence: `IsWeaklyConnectedRel R` holds iff every instance of
`s43Axiom` is valid on `R` (when `K` has at least two variables). -/
theorem isWeaklyConnectedRel_iff_forall_validOnFrame_s4_3 {K : Type u} [Nontrivial K]
    {W : Type w} (R : SetRel W W) :
    IsWeaklyConnectedRel R ↔ ∀ α β : ModalFormula K, (s43Axiom α β).ValidOnFrame R := by
  refine ⟨fun hwc α β V a ↦ ?_, fun hval a b c hab hac ↦ ?_⟩
  · simp only [s43Axiom_def, ModalFormula.satisfies_or, ModalFormula.satisfies_box,
      ModalFormula.satisfies_imp]
    by_contra hnot
    rw [not_or] at hnot
    push Not at hnot
    obtain ⟨⟨b, hab, hboxα, hnβ⟩, ⟨c, hac, hboxβ, hnα⟩⟩ := hnot
    rcases hwc a b c hab hac with hbc | hcb
    · exact hnα (hboxα c hbc)
    · exact hnβ (hboxβ b hcb)
  · classical
    obtain ⟨k₁, k₂, hne⟩ := exists_pair_ne K
    let V : K → Set W := fun k ↦ if k = k₁ then {x | (b, x) ∈ R} else {x | (c, x) ∈ R}
    have ha := hval (.var k₁) (.var k₂) V a
    simp only [s43Axiom_def, ModalFormula.satisfies_or, ModalFormula.satisfies_box,
      ModalFormula.satisfies_imp, ModalFormula.satisfies_var, V, ite_true,
      ite_eq_right_iff.mpr (fun h : k₂ = k₁ ↦ False.elim (hne h.symm)), Set.mem_ofPred_eq] at ha
    rcases ha with hL | hR
    · exact Or.inr (hL b hab (fun _ hbx ↦ hbx))
    · exact Or.inl (hR c hac (fun _ hcx ↦ hcx))

namespace ResourceFrame

/-- Helper rewriting `∃ m', F.rel a m' b` to membership `(a, b) ∈ F.inducedS4Rel`. -/
@[simp] theorem exists_rel_right_iff_mem_inducedS4Rel {M : Type w} (F : ResourceFrame M)
    (a b : M) : (∃ m' : M, F.rel a m' b) ↔ (a, b) ∈ F.inducedS4Rel := by
  simp only [mem_inducedS4Rel_iff]
  exact ⟨fun ⟨m', h⟩ ↦ ⟨m', (F.commutativity a m' b).mp h⟩,
    fun ⟨m', h⟩ ↦ ⟨m', (F.commutativity m' a b).mp h⟩⟩

/-- The distinguished unit `F.e` is a bottom element of `F.inducedS4Rel` in every
`ResourceFrame`. -/
theorem unit_mem_inducedS4Rel {M : Type w} (F : ResourceFrame M) (b : M) :
    (F.e, b) ∈ F.inducedS4Rel :=
  ⟨b, (F.identity_right b b).mpr rfl⟩

/-- Confluence condition on a `ResourceFrame`: any two extensions of `a` admit a common
extension. -/
@[expose, nolint defsWithUnderscore]
def IsConfluent {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ a b c : M, (∃ m' m'' : M, F.rel a m' b ∧ F.rel a m'' c) →
    ∃ d k' k'' : M, F.rel b k' d ∧ F.rel c k'' d

/-- Definitional expansion of `ResourceFrame.IsConfluent`. -/
lemma isConfluent_def {M : Type w} (F : ResourceFrame M) :
    F.IsConfluent =
      (∀ a b c : M, (∃ m' m'' : M, F.rel a m' b ∧ F.rel a m'' c) →
        ∃ d k' k'' : M, F.rel b k' d ∧ F.rel c k'' d) := rfl

/-- Linearity condition on a `ResourceFrame`: every pair of resources is ordered by extension. -/
@[expose, nolint defsWithUnderscore]
def IsLinear {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ a b : M, (∃ m' : M, F.rel a m' b) ∨ (∃ m' : M, F.rel b m' a)

/-- Definitional expansion of `ResourceFrame.IsLinear`. -/
lemma isLinear_def {M : Type w} (F : ResourceFrame M) :
    F.IsLinear = (∀ a b : M, (∃ m' : M, F.rel a m' b) ∨ (∃ m' : M, F.rel b m' a)) := rfl

/-- Equivalence between `ResourceFrame.IsLinear` and the single-existential phrasing
$\forall a, b.\; \exists m'.\; (a, m' \triangleright b) \lor (b, m' \triangleright a)$. -/
theorem isLinear_iff_exists_or {M : Type w} (F : ResourceFrame M) :
    F.IsLinear ↔ ∀ a b : M, ∃ m' : M, F.rel a m' b ∨ F.rel b m' a :=
  ⟨fun h a b ↦ (h a b).elim (fun ⟨m', hm⟩ ↦ ⟨m', Or.inl hm⟩)
    (fun ⟨m', hm⟩ ↦ ⟨m', Or.inr hm⟩),
    fun h a b ↦ let ⟨m', hm⟩ := h a b; hm.elim (fun h1 ↦ Or.inl ⟨m', h1⟩)
      (fun h2 ↦ Or.inr ⟨m', h2⟩)⟩

/-- Weak connectedness on a `ResourceFrame`. -/
@[expose, nolint defsWithUnderscore]
def IsWeaklyConnected {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ a b c : M, (∃ m' : M, F.rel a m' b) → (∃ m'' : M, F.rel a m'' c) →
    (∃ k' : M, F.rel b k' c) ∨ (∃ k'' : M, F.rel c k'' b)

/-- Definitional expansion of `ResourceFrame.IsWeaklyConnected`. -/
lemma isWeaklyConnected_def {M : Type w} (F : ResourceFrame M) :
    F.IsWeaklyConnected =
      (∀ a b c : M, (∃ m' : M, F.rel a m' b) → (∃ m'' : M, F.rel a m'' c) →
        (∃ k' : M, F.rel b k' c) ∨ (∃ k'' : M, F.rel c k'' b)) := rfl

/-- Transitivity condition on a `ResourceFrame` for its extension preorder. -/
@[expose, nolint defsWithUnderscore]
def IsTransitive {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ a b c : M, (∃ m' m'' : M, F.rel a m' b ∧ F.rel b m'' c) → ∃ m''' : M, F.rel a m''' c

/-- Definitional expansion of `ResourceFrame.IsTransitive`. -/
lemma isTransitive_def {M : Type w} (F : ResourceFrame M) :
    F.IsTransitive =
      (∀ a b c : M, (∃ m' m'' : M, F.rel a m' b ∧ F.rel b m'' c) →
        ∃ m''' : M, F.rel a m''' c) := rfl

/-- Repaired symmetry condition on a `ResourceFrame` with existential quantifiers distributed
inside each side of the biconditional. -/
@[expose, nolint defsWithUnderscore]
def IsSymmetric {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ a b : M, (∃ m' : M, F.rel a m' b) ↔ (∃ m'' : M, F.rel b m'' a)

/-- Definitional expansion of `ResourceFrame.IsSymmetric`. -/
lemma isSymmetric_def {M : Type w} (F : ResourceFrame M) :
    F.IsSymmetric =
      (∀ a b : M, (∃ m' : M, F.rel a m' b) ↔ (∃ m'' : M, F.rel b m'' a)) := rfl

/-- Prenex symmetry formula $\forall a, b.\; \exists m', m''.\; (a, m' \triangleright b)
\Leftrightarrow (b, m'' \triangleright a)$. -/
@[expose, nolint defsWithUnderscore]
def IsSourceSymmetricRaw {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ a b : M, ∃ m' m'' : M, (F.rel a m' b ↔ F.rel b m'' a)

/-- Definitional expansion of `ResourceFrame.IsSourceSymmetricRaw`. -/
lemma isSourceSymmetricRaw_def {M : Type w} (F : ResourceFrame M) :
    F.IsSourceSymmetricRaw = (∀ a b : M, ∃ m' m'' : M, (F.rel a m' b ↔ F.rel b m'' a)) := rfl

/-- `F.IsConfluent` coincides with `IsConfluentRel F.inducedS4Rel`. -/
@[simp] theorem isConfluent_iff_inducedS4Rel {M : Type w} (F : ResourceFrame M) :
    F.IsConfluent ↔ IsConfluentRel F.inducedS4Rel := by
  simp only [isConfluent_def, isConfluentRel_def, ← exists_rel_right_iff_mem_inducedS4Rel]
  exact ⟨fun h a b c ⟨m', hm'⟩ ⟨m'', hm''⟩ ↦
      let ⟨d, k', k'', hbd, hcd⟩ := h a b c ⟨m', m'', hm', hm''⟩
      ⟨d, ⟨k', hbd⟩, ⟨k'', hcd⟩⟩,
    fun h a b c ⟨m', m'', hm', hm''⟩ ↦
      let ⟨d, ⟨k', hbd⟩, ⟨k'', hcd⟩⟩ := h a b c ⟨m', hm'⟩ ⟨m'', hm''⟩
      ⟨d, k', k'', hbd, hcd⟩⟩

/-- `F.IsWeaklyConnected` coincides with `IsWeaklyConnectedRel F.inducedS4Rel`. -/
@[simp] theorem isWeaklyConnected_iff_inducedS4Rel {M : Type w} (F : ResourceFrame M) :
    F.IsWeaklyConnected ↔ IsWeaklyConnectedRel F.inducedS4Rel := by
  simp only [isWeaklyConnected_def, isWeaklyConnectedRel_def,
    exists_rel_right_iff_mem_inducedS4Rel]

/-- `F.IsLinear` coincides with `IsLinearRel F.inducedS4Rel`. -/
@[simp] theorem isLinear_iff_inducedS4Rel {M : Type w} (F : ResourceFrame M) :
    F.IsLinear ↔ IsLinearRel F.inducedS4Rel := by
  simp only [isLinear_def, isLinearRel_def, exists_rel_right_iff_mem_inducedS4Rel]

/-- `F.IsSymmetric` coincides with `F.inducedS4Rel.IsSymm`. -/
@[simp] theorem isSymmetric_iff_inducedS4Rel {M : Type w} (F : ResourceFrame M) :
    F.IsSymmetric ↔ F.inducedS4Rel.IsSymm := by
  simp only [isSymmetric_def, exists_rel_right_iff_mem_inducedS4Rel]
  exact ⟨fun h ↦ ⟨fun a b hab ↦ (h a b).mp hab⟩,
    fun h a b ↦ ⟨fun hab ↦ h.symm a b hab, fun hba ↦ h.symm b a hba⟩⟩

end ResourceFrame

/-- `S4.2` frame correspondence: a `ResourceFrame` `F` is confluent if and only if
`toBBI (s42Axiom α)` is valid on `F` for every modal formula `α` (over any inhabited `K`,
including `PUnit` and `ℕ`). -/
theorem isConfluent_iff_validOnFrame_toBBI_s4_2 {K : Type u} [Nonempty K] {M : Type w}
    (F : ResourceFrame M) :
    F.IsConfluent ↔ ∀ α : ModalFormula K, (toBBI (s42Axiom α)).ValidOnFrame F := by
  rw [ResourceFrame.isConfluent_iff_inducedS4Rel,
    isConfluentRel_iff_forall_validOnFrame_s4_2 (K := K) F.inducedS4Rel]
  exact forall_congr' fun α ↦ validOnFrame_iff_validOnInducedS4Rel F (s42Axiom α)

/-- On every `ResourceFrame`, linearity and weak connectedness are equivalent because the unit
`F.e` lies below every resource in `F.inducedS4Rel`. -/
theorem isLinear_iff_isWeaklyConnected {M : Type w} (F : ResourceFrame M) :
    F.IsLinear ↔ F.IsWeaklyConnected := by
  rw [ResourceFrame.isLinear_iff_inducedS4Rel, ResourceFrame.isWeaklyConnected_iff_inducedS4Rel]
  refine ⟨fun hlin _ b c _ _ ↦ hlin b c, fun hwc a b ↦ ?_⟩
  exact hwc F.e a b (F.unit_mem_inducedS4Rel a) (F.unit_mem_inducedS4Rel b)

/-- `S4.3` frame correspondence: a `ResourceFrame` `F` is linear if and only if
`toBBI (s43Axiom α β)` is valid on `F` for all modal formulas `α, β` (over any `K` with at
least two variables). -/
theorem isLinear_iff_validOnFrame_toBBI_s4_3 {K : Type u} [Nontrivial K] {M : Type w}
    (F : ResourceFrame M) :
    F.IsLinear ↔ ∀ α β : ModalFormula K, (toBBI (s43Axiom α β)).ValidOnFrame F := by
  rw [isLinear_iff_isWeaklyConnected, ResourceFrame.isWeaklyConnected_iff_inducedS4Rel,
    isWeaklyConnectedRel_iff_forall_validOnFrame_s4_3 (K := K) F.inducedS4Rel]
  exact forall₂_congr fun α β ↦ validOnFrame_iff_validOnInducedS4Rel F (s43Axiom α β)

/-- On a general 3-element reflexive-transitive preorder without a bottom element (`Fin 3` with
discrete equality), `IsWeaklyConnectedRel` (and hence `s43Axiom`) holds whereas `IsLinearRel`
fails, showing that the linearity characterization relies essentially on the unit `F.e` of a
`ResourceFrame`. -/
theorem not_isWeaklyConnected_iff_isLinear_general_preorder :
    ∃ R : SetRel (Fin 3) (Fin 3), R.IsRefl ∧ R.IsTrans ∧
      IsWeaklyConnectedRel R ∧
      (∀ α β : ModalFormula ℕ, (s43Axiom α β).ValidOnFrame R) ∧
      ¬ IsLinearRel R := by
  let R : SetRel (Fin 3) (Fin 3) := {p | p.1 = p.2}
  have hRefl : R.IsRefl := ⟨fun _ ↦ rfl⟩
  have hTrans : R.IsTrans := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  have hWC : IsWeaklyConnectedRel R := fun _ _ _ hab hac ↦ Or.inl (hab.symm.trans hac)
  have hS43 : ∀ α β : ModalFormula ℕ, (s43Axiom α β).ValidOnFrame R :=
    (isWeaklyConnectedRel_iff_forall_validOnFrame_s4_3 R).mp hWC
  have hNotLin : ¬ IsLinearRel R := by
    intro hlin
    rcases hlin 0 1 with h01 | h10
    · exact absurd (show (0 : Fin 3) = 1 from h01) (by decide)
    · exact absurd (show (1 : Fin 3) = 0 from h10) (by decide)
  exact ⟨R, hRefl, hTrans, hWC, hS43, hNotLin⟩

/-- `ResourceFrame.IsTransitive` holds unconditionally on every `ResourceFrame` by associativity of
`F.rel`. -/
theorem isTransitive_always {M : Type w} (F : ResourceFrame M) : F.IsTransitive := by
  rintro a b c ⟨m', m'', hab, hbc⟩
  exact (F.exists_rel_right_iff_mem_inducedS4Rel a c).mpr
    (F.inducedS4Rel.trans
      ((F.exists_rel_right_iff_mem_inducedS4Rel a b).mp ⟨m', hab⟩)
      ((F.exists_rel_right_iff_mem_inducedS4Rel b c).mp ⟨m'', hbc⟩))

/-- `S5` frame correspondence (repaired): a `ResourceFrame` `F` satisfies `F.IsSymmetric` if and
only if `toBBI (s5Axiom α)` is valid on `F` for every modal formula `α` (over any inhabited `K`,
including `PUnit` and `ℕ`). -/
theorem isSymmetric_iff_validOnFrame_toBBI_s5 {K : Type u} [Nonempty K] {M : Type w}
    (F : ResourceFrame M) :
    F.IsSymmetric ↔ ∀ α : ModalFormula K, (toBBI (s5Axiom α)).ValidOnFrame F := by
  let k : K := Classical.arbitrary K
  rw [ResourceFrame.isSymmetric_iff_inducedS4Rel, SetRel.isSymm_iff_forall_validOnFrame_axiomB k]
  exact forall_congr' fun α ↦ validOnFrame_iff_validOnInducedS4Rel F (s5Axiom α)

/-- The prenex symmetry formula `F.IsSourceSymmetricRaw` ($\forall a, b.\; \exists m', m''.\;
(a, m' \triangleright b) \iff (b, m'' \triangleright a)$) holds trivially on every
`ResourceFrame` by choosing $m' = m'' = F.e$. -/
theorem isSourceSymmetricRaw_always {M : Type w} (F : ResourceFrame M) :
    F.IsSourceSymmetricRaw := fun a b ↦
  ⟨F.e, F.e, by rw [F.identity_right, F.identity_right, eq_comm]⟩

/-- Counterexample showing that there exists a `ResourceFrame` (the additive monoid
$(\mathbb{N}, +, 0)$) satisfying `IsSourceSymmetricRaw` and `IsTransitive` on which
`toBBI (s5Axiom (ModalFormula.var 0))` is not frame-valid. -/
theorem exists_isSourceSymmetricRaw_not_s5 :
    ∃ F : ResourceFrame ℕ,
      F.IsSourceSymmetricRaw ∧ F.IsTransitive ∧
      ¬ (toBBI (s5Axiom (ModalFormula.var 0))).ValidOnFrame F := by
  let F : ResourceFrame ℕ := {
    e := 0
    relSet a b := { c | a + b = c }
    identity_mem _ _ := by simp [eq_comm]
    commutativity_mem a b c := by simp [Nat.add_comm]
    associativity_mem a b c d := fun ⟨r', h23, h1⟩ ↦ by
      dsimp at h23 h1
      exact ⟨a + b, rfl, by dsimp; omega⟩
  }
  refine ⟨F, isSourceSymmetricRaw_always F, isTransitive_always F, fun hval ↦ ?_⟩
  have hsymm : F.IsSymmetric := by
    have h0 := (validOnFrame_iff_validOnInducedS4Rel F (s5Axiom (ModalFormula.var 0))).mpr hval
    exact (ResourceFrame.isSymmetric_iff_inducedS4Rel F).mpr
      ((SetRel.isSymm_iff_validOnFrame_axiomB_var (R := F.inducedS4Rel) 0).mpr h0)
  obtain ⟨m'', hm''⟩ := (hsymm 0 1).mp ⟨1, Nat.zero_add 1⟩
  have h1 : 1 + m'' = 0 := hm''
  omega

end Table1FrameCorrespondences

end Papers.arxiv_2608_07203
