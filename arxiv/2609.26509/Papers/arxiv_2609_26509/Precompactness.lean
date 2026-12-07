module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar A. Valenzuela Nuncio, "Compactness via
   Consistency Properties", arXiv:2609.26509v2, https://arxiv.org/abs/2609.26509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.AbstractLogic.InfinitaryQuantifier
import Papers.arxiv_2609_26509.ModelExistence

/-!
# Precompactness of Infinitary Fragments and $\mathcal{L}_{\kappa^+\kappa}$

Formalizes abstract precompactness `Papers.«arxiv-2609.26509».IsPrecompact` on top of
`AbstractLogic.infQuant`, `AbstractLogic.infFragment`, `AbstractLogic.diagTheory`, and
`BoundedFormulaInf.toInfQuant` from `PaperLib.ModelTheory.AbstractLogic.InfinitaryQuantifier`,
proves precompactness of $\mathcal{L}_{\kappa^+\omega}$ relative to
$\mathcal{L}_{\kappa^+\kappa}$ for all `2 ≤ κ` (Example 2, Precompactness), establishes a bridge to
`InfConsistencyProperty.ofModel` and `InfConsistencyProperty.exists_model_of_mem`, and constructs
an explicit infinite witness over `Language.empty` on `ℕ` at `κ = ℵ₀`.

## Main declarations

- `Papers.«arxiv-2609.26509».IsPrecompact`, `isPrecompact_def`, `isPrecompact_iff`:
  `ℒ₁-(κ, lam)`-precompactness of an abstract logic `ℒ₀`.
- `Papers.«arxiv-2609.26509».nonempty_of_modelsTheory_diagTheory_infQuant`,
  `Papers.«arxiv-2609.26509».infFragment_modelsTheory_of_diag_infQuant`,
  `Papers.«arxiv-2609.26509».isPrecompact_infFragment_infQuant`,
  `Papers.«arxiv-2609.26509».isPrecompact_infFragment_infQuant_self`: precompactness of
  $\mathcal{L}_{\kappa^+\omega}$ with respect to $\mathcal{L}_{\kappa^+\kappa}$ for all `2 ≤ κ`.
- `Papers.«arxiv-2609.26509».exists_model_of_precomp_via_consistency`: consistency-property /
  `TermModel` bridge via `InfConsistencyProperty.ofModel` and `exists_model_of_mem`.
- `Papers.«arxiv-2609.26509».nat_precomp_witness`: concrete non-vacuous witness on `ℕ` over
  `Language.empty` at `κ = ℵ₀`.

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`), Section 2.
- Definition 3 (Abstract precompactness): `IsPrecompact`.
- Example 2 (Precompactness): `isPrecompact_infFragment_infQuant`,
  `isPrecompact_infFragment_infQuant_self`, `exists_model_of_precomp_via_consistency`,
  `nat_precomp_witness`.
- See `README.md#formalization-notes` for formalization notes on the direct proof and the `2 ≤ κ`
  hypothesis.
-/

public section

universe u v w uι uγ uκ uμ uν uC s₀ s₁

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Abstract Precompactness -/

section Precompactness

/-- An abstract logic `ℒ₀` is `ℒ₁-(κ, lam)`-precompact if every `ℒ₀`-theory `Δ` of cardinality
`lam` is satisfiable whenever there is an `L`-structure `M` such that every `< κ`-sized subtheory
`X ⊆ Δ` is jointly satisfiable with `ℒ₁.diagTheory M` in a nonempty `L[[M]]`-structure `N`. -/
def IsPrecompact (ℒ₀ : AbstractLogic.{u, v, w, s₀}) (ℒ₁ : AbstractLogic.{max u w, v, w, s₁})
    (κ lam : Cardinal.{uκ}) : Prop :=
  ∀ {L : Language.{u, v}} (Δ : ℒ₀.Theory L),
    Cardinal.lift.{uκ, s₀} #Δ = Cardinal.lift.{s₀, uκ} lam →
    (∃ (M : Type w) (_ : L.Structure M), ∀ X : ℒ₀.Theory L, X ⊆ Δ →
      Cardinal.lift.{uκ, s₀} #X < Cardinal.lift.{s₀, uκ} κ →
      ∃ (N : Type w) (S : L[[M]].Structure N), Nonempty N ∧
        @AbstractLogic.ModelsTheory ℒ₁ (L[[M]]) N S (ℒ₁.diagTheory M) ∧
        @AbstractLogic.ModelsTheory ℒ₀ L N
          (@LHom.reduct L (L[[M]]) (L.lhomWithConstants M) N S) X) →
    ℒ₀.IsSatisfiable Δ

/-- Definitional unfolding of `IsPrecompact`. -/
theorem isPrecompact_def (ℒ₀ : AbstractLogic.{u, v, w, s₀})
    (ℒ₁ : AbstractLogic.{max u w, v, w, s₁}) (κ lam : Cardinal.{uκ}) :
    IsPrecompact ℒ₀ ℒ₁ κ lam =
      ∀ {L : Language.{u, v}} (Δ : ℒ₀.Theory L),
        Cardinal.lift.{uκ, s₀} #Δ = Cardinal.lift.{s₀, uκ} lam →
        (∃ (M : Type w) (_ : L.Structure M), ∀ X : ℒ₀.Theory L, X ⊆ Δ →
          Cardinal.lift.{uκ, s₀} #X < Cardinal.lift.{s₀, uκ} κ →
          ∃ (N : Type w) (S : L[[M]].Structure N), Nonempty N ∧
            @AbstractLogic.ModelsTheory ℒ₁ (L[[M]]) N S (ℒ₁.diagTheory M) ∧
            @AbstractLogic.ModelsTheory ℒ₀ L N
              (@LHom.reduct L (L[[M]]) (L.lhomWithConstants M) N S) X) →
        ℒ₀.IsSatisfiable Δ :=
  Eq.symm rfl

/-- Characterization of `IsPrecompact`. -/
theorem isPrecompact_iff (ℒ₀ : AbstractLogic.{u, v, w, s₀})
    (ℒ₁ : AbstractLogic.{max u w, v, w, s₁}) (κ lam : Cardinal.{uκ}) :
    IsPrecompact ℒ₀ ℒ₁ κ lam ↔
      ∀ {L : Language.{u, v}} (Δ : ℒ₀.Theory L),
        Cardinal.lift.{uκ, s₀} #Δ = Cardinal.lift.{s₀, uκ} lam →
        (∃ (M : Type w) (_ : L.Structure M), ∀ X : ℒ₀.Theory L, X ⊆ Δ →
          Cardinal.lift.{uκ, s₀} #X < Cardinal.lift.{s₀, uκ} κ →
          ∃ (N : Type w) (S : L[[M]].Structure N), Nonempty N ∧
            @AbstractLogic.ModelsTheory ℒ₁ (L[[M]]) N S (ℒ₁.diagTheory M) ∧
            @AbstractLogic.ModelsTheory ℒ₀ L N
              (@LHom.reduct L (L[[M]]) (L.lhomWithConstants M) N S) X) →
        ℒ₀.IsSatisfiable Δ :=
  Iff.rfl

end Precompactness

/-! ### Precompactness of $\mathcal{L}_{\kappa^+\omega}$ via $\mathcal{L}_{\kappa^+\kappa}$ -/

section PrecompactnessTheorems

/-- If a nonempty `L[[M]]`-structure `N` models `diagTheory (infQuant ι γ μ ν) M` with `1 < ν`
and `Nonempty γ`, then `M` itself is nonempty. -/
theorem nonempty_of_modelsTheory_diagTheory_infQuant {ι : Type uι} {γ : Type uγ}
    {μ : Cardinal.{uμ}} {ν : Cardinal.{uν}} (hν : (1 : Cardinal.{uν}) < ν)
    [hγ : Nonempty γ] {L : Language.{u, v}} {M N : Type w} [L.Structure M]
    [S : L[[M]].Structure N] [Nonempty N]
    (hdiag : @AbstractLogic.ModelsTheory
      (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uμ, uν} ι γ μ ν)
      (L[[M]]) N S
      ((AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uμ, uν} ι γ μ ν).diagTheory M)) :
    Nonempty M := by
  by_contra hm
  rw [not_nonempty_iff] at hm
  obtain ⟨g₀⟩ := hγ
  have hS : Cardinal.lift.{uν, uγ} #({g₀} : Set γ) < Cardinal.lift.{uγ, uν} ν := by
    rw [Cardinal.mk_singleton, Cardinal.lift_one]
    simpa only [Cardinal.lift_one] using Cardinal.lift_lt.{uν, uγ}.mpr hν
  let θ : (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uμ, uν} ι γ μ ν).Sentence (L[[M]]) :=
    ⟨.all {g₀} .falsum, InfQuantFormula.IsInfQuantFormula.all .falsum hS⟩
  have hθM : θ ∈
      (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uμ, uν} ι γ μ ν).diagTheory M := by
    rw [AbstractLogic.mem_diagTheory_iff, AbstractLogic.infQuant_realize,
      InfQuantFormula.realize_all]
    intro x
    rw [InfQuantFormula.realize_falsum]
    exact hm.false (x ⟨g₀, Set.mem_singleton g₀⟩)
  have hθN := @AbstractLogic.ModelsTheory.realize_of_mem
    (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uμ, uν} ι γ μ ν) (L[[M]]) N S _ hdiag θ hθM
  rw [AbstractLogic.infQuant_realize, InfQuantFormula.realize_all] at hθN
  exact InfQuantFormula.realize_falsum.mp (hθN (fun _ ↦ Classical.arbitrary N))

/-- If `1 < κ`, `Nonempty γ`, and every `< κ`-sized subtheory `X ⊆ Δ` of an
$\mathcal{L}_{\kappa^+\omega}$-theory `Δ` is jointly satisfiable with
`diagTheory (infQuant ι γ (Order.succ κ) κ) M` in a nonempty structure `N`, then `M` itself
models `Δ`. -/
theorem infFragment_modelsTheory_of_diag_infQuant {ι : Type uι} {γ : Type uγ}
    {κ : Cardinal.{uκ}} (hκ : (1 : Cardinal.{uκ}) < κ) [hγ : Nonempty γ]
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (Δ : (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).Theory L)
    (hpre : ∀ X : (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).Theory L,
      X ⊆ Δ →
      Cardinal.lift.{uκ, max u v uι} #X < Cardinal.lift.{max u v uι, uκ} κ →
      ∃ (N : Type w) (S : L[[M]].Structure N), Nonempty N ∧
        @AbstractLogic.ModelsTheory
          (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ} ι γ (Order.succ κ) κ)
          (L[[M]]) N S
          ((AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ}
            ι γ (Order.succ κ) κ).diagTheory M) ∧
        @AbstractLogic.ModelsTheory
          (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι)
          L N (@LHom.reduct L (L[[M]]) (L.lhomWithConstants M) N S) X) :
    (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).ModelsTheory M Δ := by
  obtain ⟨g₀⟩ := hγ
  rw [AbstractLogic.modelsTheory_iff]
  intro φ hφ
  have hsingle :
      Cardinal.lift.{uκ, max u v uι}
          #({φ} : (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).Theory L) <
        Cardinal.lift.{max u v uι, uκ} κ := by
    rw [Cardinal.mk_singleton, Cardinal.lift_one]
    have hlt : Cardinal.lift.{max u v uι, uκ} (1 : Cardinal.{uκ}) <
        Cardinal.lift.{max u v uι, uκ} κ :=
      Cardinal.lift_lt.mpr hκ
    simpa only [Cardinal.lift_one] using hlt
  obtain ⟨N, S, _, hdiag, hX⟩ := hpre {φ} (Set.singleton_subset_iff.mpr hφ) hsingle
  have hφN : @SentenceInf.Realize L ι φ.1 N
      (@LHom.reduct L (L[[M]]) (L.lhomWithConstants M) N S) := by
    have hmem := (@AbstractLogic.ModelsTheory.realize_of_mem
      (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι) L N
      (@LHom.reduct L (L[[M]]) (L.lhomWithConstants M) N S) {φ} hX φ (Set.mem_singleton φ))
    rwa [AbstractLogic.infFragment_realize] at hmem
  have hφN' : @SentenceInf.Realize (L[[M]]) ι
      ((L.lhomWithConstants M).onBoundedFormulaInf φ.1) N S := by
    let : L[[M]].Structure N := S
    let : L.Structure N := (L.lhomWithConstants M).reduct N
    have : (L.lhomWithConstants M).IsExpansionOn N :=
      LHom.isExpansionOn_reduct (L.lhomWithConstants M) N
    exact (LHom.realize_sentenceInf_onBoundedFormulaInf (L.lhomWithConstants M) φ.1).mpr hφN
  rw [AbstractLogic.infFragment_realize]
  by_contra hnotM
  let ψM : (L[[M]]).SentenceInf ι := (L.lhomWithConstants M).onBoundedFormulaInf φ.1.not
  have hψM_inf : IsInfFormula (Order.succ κ) ψM :=
    φ.2.not.onBoundedFormulaInf (L.lhomWithConstants M)
  let σ₀ : Empty ⊕ Fin 0 → PEmpty.{uγ + 1} := Sum.elim Empty.elim finZeroElim
  let θ : (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ}
      ι γ (Order.succ κ) κ).Sentence (L[[M]]) :=
    ⟨ψM.toInfQuant g₀ σ₀, isInfQuantFormula_toInfQuant g₀ hκ σ₀ hψM_inf⟩
  have hθM : θ ∈
      (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ}
        ι γ (Order.succ κ) κ).diagTheory M := by
    rw [AbstractLogic.mem_diagTheory_iff, AbstractLogic.infQuant_realize]
    let : (constantsOn M).Structure M := constantsOn.structure id
    let : L[[M]].Structure M := @withConstantsStructure L M _ M (constantsOn.structure id)
    rw [realize_toInfQuant,
      Subsingleton.elim (PEmpty.elim ∘ σ₀ ∘ Sum.inl) Empty.elim,
      Subsingleton.elim (PEmpty.elim ∘ σ₀ ∘ Sum.inr) default,
      ← FormulaInf.realize_def, ← SentenceInf.realize_def]
    have hrel : SentenceInf.Realize ψM M ↔ SentenceInf.Realize φ.1.not M :=
      LHom.realize_sentenceInf_onBoundedFormulaInf (L.lhomWithConstants M) φ.1.not
    rw [hrel, SentenceInf.realize_not]
    exact hnotM
  have hθN := @AbstractLogic.ModelsTheory.realize_of_mem
    (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ} ι γ (Order.succ κ) κ)
    (L[[M]]) N S _ hdiag θ hθM
  rw [AbstractLogic.infQuant_realize] at hθN
  let : L[[M]].Structure N := S
  rw [realize_toInfQuant] at hθN
  have hψN : SentenceInf.Realize ψM N := by
    rw [SentenceInf.realize_def, FormulaInf.realize_def]
    simpa only [Subsingleton.elim (PEmpty.elim ∘ σ₀ ∘ Sum.inl) Empty.elim,
      Subsingleton.elim (PEmpty.elim ∘ σ₀ ∘ Sum.inr) default] using hθN
  change SentenceInf.Realize ((L.lhomWithConstants M).onBoundedFormulaInf φ.1.not) N at hψN
  rw [LHom.onBoundedFormulaInf_not, SentenceInf.realize_not] at hψN
  exact hψN hφN'

/-- General `(κ, lam)` precompactness: $\mathcal{L}_{\kappa^+\omega}$ is
$\mathcal{L}_{\kappa^+\kappa}$-`(κ, lam)`-precompact for every cardinal `κ ≥ 2`, every cardinal
`lam`, every nonempty quantifier pool `γ`, and every branching carrier `ι`. -/
theorem isPrecompact_infFragment_infQuant {ι : Type uι} {γ : Type uγ}
    {κ : Cardinal.{uκ}} (hκ : (2 : Cardinal.{uκ}) ≤ κ) (lam : Cardinal.{uκ})
    [hγ : Nonempty γ] :
    IsPrecompact (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι)
      (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ} ι γ (Order.succ κ) κ)
      κ lam := by
  have hκ1 : (1 : Cardinal.{uκ}) < κ := Cardinal.two_le_iff_one_lt.mp hκ
  intro L Δ _ ⟨M, S_M, hpre⟩
  let : L.Structure M := S_M
  have hempty :
      Cardinal.lift.{uκ, max u v uι}
          #(∅ : (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).Theory L) <
        Cardinal.lift.{max u v uι, uκ} κ := by
    rw [Cardinal.mk_eq_zero, Cardinal.lift_zero]
    simpa only [Cardinal.lift_zero] using Cardinal.lift_lt.mpr (zero_lt_one.trans hκ1)
  obtain ⟨N, S_N, hneN, hdiag, _⟩ := hpre ∅ (Set.empty_subset Δ) hempty
  have hneM : Nonempty M :=
    @nonempty_of_modelsTheory_diagTheory_infQuant ι γ (Order.succ κ) κ hκ1 hγ L M N S_M S_N hneN
      hdiag
  exact ⟨M, S_M, hneM, infFragment_modelsTheory_of_diag_infQuant hκ1 Δ hpre⟩

/-- Self `(κ, κ)` precompactness: $\mathcal{L}_{\kappa^+\omega}$ is
$\mathcal{L}_{\kappa^+\kappa}$-`(κ, κ)`-precompact for every cardinal `κ ≥ 2`, every nonempty
quantifier pool `γ`, and every branching carrier `ι`. -/
theorem isPrecompact_infFragment_infQuant_self {ι : Type uι} {γ : Type uγ}
    {κ : Cardinal.{uκ}} (hκ : (2 : Cardinal.{uκ}) ≤ κ) [hγ : Nonempty γ] :
    IsPrecompact (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι)
      (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ} ι γ (Order.succ κ) κ) κ κ :=
  isPrecompact_infFragment_infQuant hκ κ

/-- Consistency-property bridge: under `hμ : μ.IsRegular`,
`hκμ : lift (Order.succ κ) ≤ lift μ`, `1 < κ`, `Nonempty γ`, and a surjection `e : C → M`,
any `< μ`-sized $\mathcal{L}_{\kappa^+\omega}$-theory `Δ` satisfying the precompactness
hypothesis relative to `M` yields a `TermModel` via `InfConsistencyProperty.ofModel` and
`InfConsistencyProperty.exists_model_of_mem` whose `L`-reduct models `Δ`. -/
theorem exists_model_of_precomp_via_consistency {ι : Type uι} {γ : Type uγ}
    {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} (Order.succ κ) ≤ Cardinal.lift.{uκ, uμ} μ)
    (hκ : (1 : Cardinal.{uκ}) < κ) [hγ : Nonempty γ]
    {L : Language.{u, v}} {C : Type uC} {M : Type w} [L.Structure M]
    (e : C → M) (he : Function.Surjective e)
    (Δ : (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).Theory L)
    (hΔ_lt : Cardinal.lift.{uμ, max u v uι} #Δ < Cardinal.lift.{max u v uι, uμ} μ)
    (hpre : ∀ X : (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).Theory L,
      X ⊆ Δ →
      Cardinal.lift.{uκ, max u v uι} #X < Cardinal.lift.{max u v uι, uκ} κ →
      ∃ (N : Type w) (S : L[[M]].Structure N), Nonempty N ∧
        @AbstractLogic.ModelsTheory
          (AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ} ι γ (Order.succ κ) κ)
          (L[[M]]) N S
          ((AbstractLogic.infQuant.{max u w, v, w, uι, uγ, uκ, uκ}
            ι γ (Order.succ κ) κ).diagTheory M) ∧
        @AbstractLogic.ModelsTheory
          (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι)
          L N (@LHom.reduct L (L[[M]]) (L.lhomWithConstants M) N S) X) :
    ∃ (M' : Type uC) (S' : L[[C]].Structure M'), Nonempty M' ∧
      TheoryInf.Model ((L.lhomWithConstants C).onBoundedFormulaInf '' (Subtype.val ''
        (Δ : Set {φ : L.SentenceInf ι //
          IsInfFormula (Order.succ κ) φ}))) M' ∧
      @AbstractLogic.ModelsTheory
        (AbstractLogic.infFragment.{u, v, uC, uκ, uι} (Order.succ κ) ι)
        L M' (@LHom.reduct L (L[[C]]) (L.lhomWithConstants C) M' S') Δ := by
  have hempty :
      Cardinal.lift.{uκ, max u v uι}
          #(∅ : (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι).Theory L) <
        Cardinal.lift.{max u v uι, uκ} κ := by
    rw [Cardinal.mk_eq_zero, Cardinal.lift_zero]
    simpa only [Cardinal.lift_zero] using Cardinal.lift_lt.mpr (zero_lt_one.trans hκ)
  obtain ⟨N, S_N, hneN, hdiag, _⟩ := hpre ∅ (Set.empty_subset Δ) hempty
  have hneM : Nonempty M :=
    @nonempty_of_modelsTheory_diagTheory_infQuant ι γ (Order.succ κ) κ hκ hγ L M N _ S_N hneN
      hdiag
  have hMΔ := infFragment_modelsTheory_of_diag_infQuant hκ Δ hpre
  let : (constantsOn C).Structure M := constantsOn.structure e
  let : L[[C]].Structure M := @withConstantsStructure L M _ C (constantsOn.structure e)
  have hsurj : Function.Surjective fun c : C ↦ (L.con c : M) := he
  let P := InfConsistencyProperty.ofModel (ι := ι) (κ := Order.succ κ) M hsurj hμ hκμ
  let Δ₀ : Set {φ : L.SentenceInf ι // IsInfFormula (Order.succ κ) φ} := Δ
  let σ : L[[C]].TheoryInf ι := (L.lhomWithConstants C).onBoundedFormulaInf '' (Subtype.val '' Δ₀)
  have hσ_inf : ∀ φ ∈ σ, IsInfFormula (Order.succ κ) φ := by
    rintro φ ⟨_, ⟨ψ, _, rfl⟩, rfl⟩
    exact ψ.2.onBoundedFormulaInf (L.lhomWithConstants C)
  have hσ_card : Cardinal.lift.{uμ, max u uC v uι} #σ <
      Cardinal.lift.{max u uC v uι, uμ} μ := by
    let f : Δ → L[[C]].SentenceInf ι := fun ψ ↦ (L.lhomWithConstants C).onBoundedFormulaInf ψ.1.1
    have hsub : σ ⊆ Set.range f := by
      rintro φ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      exact ⟨⟨ψ, hψ⟩, rfl⟩
    have h1 := (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hsub)).trans
      (Cardinal.mk_range_le_lift (f := f))
    have h2 := Cardinal.lift_le.{uμ, max u uC v uι}.mpr h1
    have h3 := Cardinal.lift_lt.{max u v uι uμ, max u uC v uι}.mpr hΔ_lt
    simp only [Cardinal.lift_lift] at h2 h3
    rw [← Cardinal.lift_lt.{max u uC v uι uμ, max u v uι}]
    simpa only [Cardinal.lift_lift] using h2.trans_lt h3
  have hσ_model : σ.Model M := by
    rw [TheoryInf.model_iff]
    rintro φ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    have : (L.lhomWithConstants C).IsExpansionOn M := L.withConstants_expansion C
    rw [LHom.realize_sentenceInf_onBoundedFormulaInf]
    exact (AbstractLogic.infFragment_realize M ψ).mp (@AbstractLogic.ModelsTheory.realize_of_mem
      (AbstractLogic.infFragment.{u, v, w, uκ, uι} (Order.succ κ) ι) L M _ Δ hMΔ ψ hψ)
  have hσ_mem : σ ∈ P := by
    rw [InfConsistencyProperty.mem_ofModel_iff]
    exact ⟨hσ_inf, hσ_card, hσ_model⟩
  obtain ⟨M', S', hne', hM'⟩ := P.exists_model_of_mem hμ hκμ hσ_mem
  refine ⟨M', S', hne', hM', ?_⟩
  let : L[[C]].Structure M' := S'
  let : L.Structure M' := (L.lhomWithConstants C).reduct M'
  have : (L.lhomWithConstants C).IsExpansionOn M' :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants C) M'
  rw [@AbstractLogic.modelsTheory_iff
    (AbstractLogic.infFragment.{u, v, uC, uκ, uι} (Order.succ κ) ι) L M' _ Δ]
  intro ψ hψ
  rw [AbstractLogic.infFragment_realize,
    ← LHom.realize_sentenceInf_onBoundedFormulaInf (L.lhomWithConstants C)]
  exact hM'.realize_of_mem ⟨ψ.1, ⟨ψ, hψ, rfl⟩, rfl⟩

end PrecompactnessTheorems

/-! ### Non-Degenerate Infinite Witness over `ℕ` and `Language.empty` -/

section NatWitness

private def distinctTupleInf (n : ℕ) : Language.empty.BoundedFormulaInf ℕ Empty (n + 1) :=
  BoundedFormulaInf.iInf fun k : ℕ ↦
    if h : k < (n + 1) * (n + 1) then
      let i : Fin (n + 1) := ⟨k / (n + 1), Nat.div_lt_of_lt_mul h⟩
      let j : Fin (n + 1) := ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩
      if i = j then keislerTop
      else (BoundedFormulaInf.equal (Term.var (Sum.inr i)) (Term.var (Sum.inr j))).not
    else keislerTop

private lemma isInfFormula_distinctTupleInf (n : ℕ) :
    IsInfFormula (Order.succ (ℵ₀ : Cardinal.{0})) (distinctTupleInf n).exs := by
  refine IsInfFormula.exs ?_
  rw [distinctTupleInf]
  refine isInfFormula_iInf_iff.mpr ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k < (n + 1) * (n + 1)
    · simp only [hk, ↓reduceDIte]
      by_cases hij : (⟨k / (n + 1), Nat.div_lt_of_lt_mul hk⟩ : Fin (n + 1)) =
          ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩
      · simp only [hij, ↓reduceIte]
        exact isInfFormula_keislerTop
      · simp only [hij, ↓reduceIte]
        exact (isInfFormula_equal _ _).not
    · simp only [hk, ↓reduceDIte]
      exact isInfFormula_keislerTop
  · refine lt_of_le_of_lt ((Cardinal.lift_le (b := (ℵ₀ : Cardinal.{0}))).mpr ?_) ?_
    · exact Cardinal.mk_range_le.trans_eq Cardinal.mk_nat
    · simpa only [Cardinal.lift_id] using Order.lt_succ (ℵ₀ : Cardinal.{0})

private lemma realize_exs_distinctTupleInf_nat (n : ℕ) :
    let : Language.empty.Structure ℕ := @Language.emptyStructure ℕ
    SentenceInf.Realize (distinctTupleInf n).exs ℕ := by
  let : Language.empty.Structure ℕ := @Language.emptyStructure ℕ
  rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_exs]
  refine ⟨Fin.val, ?_⟩
  rw [distinctTupleInf, realize_iInf]
  intro k
  by_cases hk : k < (n + 1) * (n + 1)
  · simp only [hk, ↓reduceDIte]
    by_cases hij : (⟨k / (n + 1), Nat.div_lt_of_lt_mul hk⟩ : Fin (n + 1)) =
        ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩
    · simp only [hij, ↓reduceIte]
      exact realize_keislerTop.mpr trivial
    · simp only [hij, ↓reduceIte, realize_not, realize_equal, Term.realize_var, Sum.elim_inr]
      exact fun h ↦ hij (Fin.ext h)
  · simp only [hk, ↓reduceDIte]
    exact realize_keislerTop.mpr trivial

private lemma infinite_of_realize_all_distinctTupleInf {M : Type w}
    [Language.empty.Structure M]
    (h : ∀ n : ℕ, SentenceInf.Realize (distinctTupleInf n).exs M) : Infinite M := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have := Fintype.ofFinite M
  have hreal := h (Fintype.card M)
  rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_exs] at hreal
  obtain ⟨xs, hxs⟩ := hreal
  rw [distinctTupleInf, realize_iInf] at hxs
  have hinj : Function.Injective xs := by
    intro i j hij
    by_contra hne
    have hk1 : (Fintype.card M + 1) * i.val + j.val <
        (Fintype.card M + 1) * i.val + (Fintype.card M + 1) :=
      Nat.add_lt_add_left j.isLt _
    have hk2 : (Fintype.card M + 1) * i.val + (Fintype.card M + 1) ≤
        (Fintype.card M + 1) * (Fintype.card M + 1) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt i.isLt)
    have hk : (Fintype.card M + 1) * i.val + j.val <
        (Fintype.card M + 1) * (Fintype.card M + 1) :=
      lt_of_lt_of_le hk1 hk2
    have hterm := hxs ((Fintype.card M + 1) * i.val + j.val)
    dsimp [distinctTupleInf] at hterm
    have hi_eq : ((Fintype.card M + 1) * i.val + j.val) / (Fintype.card M + 1) = i.val := by
      rw [Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt j.isLt, add_zero]
    have hj_eq : ((Fintype.card M + 1) * i.val + j.val) % (Fintype.card M + 1) = j.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hidx : (⟨((Fintype.card M + 1) * i.val + j.val) / (Fintype.card M + 1),
        Nat.div_lt_of_lt_mul hk⟩ : Fin (Fintype.card M + 1)) ≠
        ⟨((Fintype.card M + 1) * i.val + j.val) % (Fintype.card M + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
      intro heq
      apply hne
      apply Fin.ext
      have hval := congrArg Fin.val heq
      simpa only [hi_eq, hj_eq] using hval
    simp only [hk, ↓reduceDIte, hidx, ↓reduceIte, realize_not, realize_equal,
      Term.realize_var, Sum.elim_inr] at hterm
    have hval_i : (⟨((Fintype.card M + 1) * i.val + j.val) / (Fintype.card M + 1),
        Nat.div_lt_of_lt_mul hk⟩ : Fin (Fintype.card M + 1)) = i := Fin.ext hi_eq
    have hval_j : (⟨((Fintype.card M + 1) * i.val + j.val) % (Fintype.card M + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (Fintype.card M + 1)) = j := Fin.ext hj_eq
    rw [hval_i, hval_j] at hterm
    exact hterm hij
  have hle := Fintype.card_le_of_injective xs hinj
  rw [Fintype.card_fin] at hle
  omega

private def outerExDepth {L : Language.{u, v}} {ι : Type uι} {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormulaInf ι α k → ℕ
  | _, .imp (.all (.imp φ .falsum)) .falsum => outerExDepth φ + 1
  | _, _ => 0

private lemma outerExDepth_exs {L : Language.{u, v}} {ι : Type uι} {α : Type*} :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf ι α n), outerExDepth φ.exs = outerExDepth φ + n
  | 0, φ => by rw [exs_zero, add_zero]
  | n + 1, φ => by
    rw [exs_succ, outerExDepth_exs φ.ex]
    change outerExDepth ((φ.imp .falsum).all.imp .falsum) + n = outerExDepth φ + (n + 1)
    rw [outerExDepth]
    omega

private lemma exs_distinctTupleInf_injective :
    Function.Injective (fun n ↦ (distinctTupleInf n).exs) := by
  intro m n h
  have hdepth := congrArg outerExDepth h
  rw [outerExDepth_exs, outerExDepth_exs] at hdepth
  have hm0 : outerExDepth (distinctTupleInf m) = 0 := rfl
  have hn0 : outerExDepth (distinctTupleInf n) = 0 := rfl
  rw [hm0, hn0] at hdepth
  omega

/-- Concrete non-vacuous witness over `Language.empty` on `ℕ` at `κ = ℵ₀`:
`infFragment (Order.succ ℵ₀) ℕ` is `infQuant ℕ PUnit (Order.succ ℵ₀) ℵ₀-(ℵ₀, ℵ₀)`-precompact,
an explicit theory `Δ` of cardinality `ℵ₀` satisfies the precompactness hypothesis in `ℕ`, `Δ` is
satisfiable, and `exists_model_of_precomp_via_consistency` yields an infinite `TermModel`. -/
theorem nat_precomp_witness :
    IsPrecompact (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ)
      (AbstractLogic.infQuant.{0, 0, 0, 0, 0, 0, 0} ℕ PUnit (Order.succ ℵ₀) ℵ₀)
      (ℵ₀ : Cardinal.{0}) (ℵ₀ : Cardinal.{0}) ∧
    ∃ Δ : (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ).Theory Language.empty,
      #Δ = (ℵ₀ : Cardinal.{0}) ∧
      (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ).IsSatisfiable Δ ∧
      ∃ (M' : Type 0) (S' : Language.empty[[ℕ]].Structure M'),
        Nonempty M' ∧
        Infinite M' ∧
        @AbstractLogic.ModelsTheory
          (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ)
          Language.empty M'
          (@LHom.reduct Language.empty (Language.empty[[ℕ]])
            (Language.empty.lhomWithConstants ℕ) M' S') Δ := by
  have h2 : (2 : Cardinal.{0}) ≤ ℵ₀ := Cardinal.natCast_le_aleph0
  have hprecomp :
      IsPrecompact (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ)
        (AbstractLogic.infQuant.{0, 0, 0, 0, 0, 0, 0} ℕ PUnit (Order.succ ℵ₀) ℵ₀)
        (ℵ₀ : Cardinal.{0}) (ℵ₀ : Cardinal.{0}) :=
    isPrecompact_infFragment_infQuant_self h2
  let mkSent : ℕ → (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ).Sentence
      Language.empty :=
    fun n ↦ ⟨(distinctTupleInf n).exs, isInfFormula_distinctTupleInf n⟩
  have hmkSent_inj : Function.Injective mkSent := fun m n h ↦
    exs_distinctTupleInf_injective (congrArg Subtype.val h)
  let Δ : (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ).Theory Language.empty :=
    Set.range mkSent
  have hΔ_card : #Δ = (ℵ₀ : Cardinal.{0}) := by
    have hcr := Cardinal.mk_range_eq_of_injective hmkSent_inj
    simpa only [Cardinal.lift_id, Cardinal.mk_nat] using hcr
  have hΔ_lt :
      Cardinal.lift.{0, 0} #Δ < Cardinal.lift.{0, 0} (Order.succ (ℵ₀ : Cardinal.{0})) := by
    simpa only [Cardinal.lift_id, hΔ_card] using Order.lt_succ (ℵ₀ : Cardinal.{0})
  let : Language.empty.Structure ℕ := @Language.emptyStructure ℕ
  let : (constantsOn ℕ).Structure ℕ := constantsOn.structure id
  let S_N : Language.empty[[ℕ]].Structure ℕ :=
    @withConstantsStructure Language.empty ℕ _ ℕ (constantsOn.structure id)
  have hpre : ∀ X : (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ).Theory
      Language.empty, X ⊆ Δ →
      Cardinal.lift.{0, 0} #X < Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) →
      ∃ (N : Type 0) (S : Language.empty[[ℕ]].Structure N), Nonempty N ∧
        @AbstractLogic.ModelsTheory
          (AbstractLogic.infQuant.{0, 0, 0, 0, 0, 0, 0} ℕ PUnit (Order.succ ℵ₀) ℵ₀)
          (Language.empty[[ℕ]]) N S
          ((AbstractLogic.infQuant.{0, 0, 0, 0, 0, 0, 0}
            ℕ PUnit (Order.succ ℵ₀) ℵ₀).diagTheory ℕ) ∧
        @AbstractLogic.ModelsTheory
          (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ)
          Language.empty N
          (@LHom.reduct Language.empty (Language.empty[[ℕ]])
            (Language.empty.lhomWithConstants ℕ) N S) X := by
    intro X hX _
    refine ⟨ℕ, S_N, inferInstance, AbstractLogic.modelsTheory_diagTheory_self _ ℕ, ?_⟩
    rw [AbstractLogic.modelsTheory_iff]
    intro φ hφX
    obtain ⟨n, rfl⟩ := hX hφX
    rw [AbstractLogic.infFragment_realize]
    exact realize_exs_distinctTupleInf_nat n
  have hsat : (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ).IsSatisfiable Δ :=
    hprecomp Δ (by rw [hΔ_card]) ⟨ℕ, inferInstance, hpre⟩
  obtain ⟨M', S', hne', _, hM'Δ⟩ := exists_model_of_precomp_via_consistency
    (Cardinal.isRegular_succ le_rfl) le_rfl Cardinal.one_lt_aleph0 (id : ℕ → ℕ)
    Function.surjective_id Δ hΔ_lt hpre
  have hinfM' : @Infinite M' := by
    let : Language.empty.Structure M' :=
      (@LHom.reduct Language.empty (Language.empty[[ℕ]])
        (Language.empty.lhomWithConstants ℕ) M' S')
    refine infinite_of_realize_all_distinctTupleInf (M := M') fun n ↦ ?_
    have hmem := @AbstractLogic.ModelsTheory.realize_of_mem
      (AbstractLogic.infFragment.{0, 0, 0, 0, 0} (Order.succ ℵ₀) ℕ)
      Language.empty M' _ Δ hM'Δ (mkSent n) ⟨n, rfl⟩
    rwa [AbstractLogic.infFragment_realize] at hmem
  exact ⟨hprecomp, Δ, hΔ_card, hsat, M', S', hne', hinfM', hM'Δ⟩

end NatWitness

end Papers.arxiv_2609_26509
