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

public import Papers.arxiv_2609_26509.CompactnessLift
public import Papers.arxiv_2609_26509.ModelExistence
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Sharp Converses, Global Characterization, and Intended-Domain Witness

Establishes the sharp converse directions of Theorem 4 (Compactness) of `arXiv:2609.26509v2`,
combines them with Theorem 4 into a global three-way characterization for regular cardinals `κ`,
and constructs an unconditional joint intended-domain witness at `(κ, lam, μ) = (ℵ₀, ℵ₁, ℵ₂)`.

## Main declarations

- `Papers.«arxiv-2609.26509».compactness_of_smallSubsets_equivalence`: converse from `(2) → (1)`
  over `smallSatFamily L ι κ (Order.succ lam) C` to `(κ, lam)`-compactness.
- `Papers.«arxiv-2609.26509».compactness_of_isLambdaStronglyCompact`: standalone fixed-`lam`
  `(κ, lam)`-compactness theorem combining `smallSubsets_consistencyProperty_iff` and
  `compactness_of_smallSubsets_equivalence`.
- `Papers.«arxiv-2609.26509».isLambdaStronglyCompact_of_compactness`: converse from compactness at
  scale `#{ℱ : Set (Set (FineSubsets κ lam)) | #ℱ < κ}` to `Cardinal.IsLambdaStronglyCompact`.
- `Papers.«arxiv-2609.26509».stronglyCompact_iff_compactness_iff_consistency_equiv`: global
  three-way equivalence for regular `κ`.
- `Papers.«arxiv-2609.26509».aleph0_aleph1_aleph2_compactness_witness`: unconditional witness on
  `InfConsistencyProperty.ofSatisfiable` at `(ℵ₀, ℵ₁, Order.succ ℵ₁)`.

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`),
  Section 2, Theorem 4 (Compactness). See `README.md#formalization-notes` for formalization notes.
-/

public section

universe u v uι uκ uC w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Sharp Converses and Global Three-Way Characterization -/

section SharpConverses

/-- Sharp converse from the `(2) → (1)` consistency-property implication over
`smallSatFamily L ι κ (Order.succ lam) C` to `(κ, lam)`-compactness for
$\mathcal{L}_{\kappa\omega}$ theories of cardinality at most `lam`. -/
theorem compactness_of_smallSubsets_equivalence {L : Language.{u, v}} {ι : Type uι}
    {κ lam : Cardinal.{uκ}} {C : Type uC}
    (hκ : κ.IsRegular) (hκlam : κ ≤ lam)
    (hC : Cardinal.lift.{uC, uκ} (Order.succ lam) ≤ Cardinal.lift.{uκ, uC} #C)
    (h21 :
      let sets : Set (L[[C]].TheoryInf ι) :=
        smallSatFamily.{u, v, uι, uκ, uC, uκ, w} L ι κ (Order.succ lam) C
      (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ) →
        ∃ P : InfConsistencyProperty L ι κ C (Order.succ lam), P.sets = sets) :
    ∀ Δ : L.TheoryInf ι,
      (∀ φ ∈ Δ, IsInfFormula κ φ) →
      Cardinal.lift.{uκ, max u v uι} #Δ ≤ Cardinal.lift.{max u v uι, uκ} lam →
      (∀ s ⊆ Δ, Cardinal.lift.{uκ, max u v uι} #s < Cardinal.lift.{max u v uι, uκ} κ →
        s.IsSatisfiableIn.{u, v, uι, w}) →
      Δ.IsSatisfiableIn.{u, v, uι, uC} := by
  classical
  have hκ_succ : κ ≤ Order.succ lam := hκlam.trans (Order.lt_succ lam).le
  have hC_κ : Cardinal.lift.{uC, uκ} κ ≤ Cardinal.lift.{uκ, uC} #C :=
    (Cardinal.lift_le.mpr hκ_succ).trans hC
  let Q : InfConsistencyProperty L ι κ C κ :=
    InfConsistencyProperty.ofSatisfiable.{u, v, uι, uκ, uC, uκ, w} hκ le_rfl hC_κ
  have hQ : Q.sets = smallSubsetsSet
      (smallSatFamily.{u, v, uι, uκ, uC, uκ, w} L ι κ (Order.succ lam) C) κ :=
    InfConsistencyProperty.ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily_succ
      hκ hκlam hC_κ
  obtain ⟨P, hP⟩ := h21 ⟨Q, hQ⟩
  intro Δ hΔ_inf hΔ_card hΔ_sat
  let σ : L[[C]].TheoryInf ι := (L.lhomWithConstants C).onBoundedFormulaInf '' Δ
  have hσ_inf : ∀ ψ ∈ σ, IsInfFormula κ ψ := by
    rintro ψ ⟨φ, hφ, rfl⟩
    exact (hΔ_inf φ hφ).onBoundedFormulaInf _
  have hσ_card : HasCardinalLT σ (Order.succ lam) := by
    have hΔ_lt : HasCardinalLT Δ (Order.succ lam) :=
      hΔ_card.trans_lt (Cardinal.lift_lt.mpr (Order.lt_succ lam))
    exact hΔ_lt.of_surjective (fun φ ↦ ⟨_, φ.1, φ.2, rfl⟩)
      fun ⟨_, φ, hφ, rfl⟩ ↦ ⟨⟨φ, hφ⟩, rfl⟩
  have hσ_sat : ∀ s ⊆ σ, HasCardinalLT s κ → s.IsSatisfiableIn.{max u uC, v, uι, w} := by
    intro s hsσ hs_card
    have hex : ∀ ψ : s, ∃ φ ∈ Δ, (L.lhomWithConstants C).onBoundedFormulaInf φ = ψ.1 :=
      fun ψ ↦ hsσ ψ.2
    let s₀ : L.TheoryInf ι := Set.range fun ψ : s ↦ Classical.choose (hex ψ)
    have hs₀_sub : s₀ ⊆ Δ := fun _ ⟨ψ, hψ⟩ ↦ hψ ▸ (Classical.choose_spec (hex ψ)).1
    have hs₀_lt : HasCardinalLT s₀ κ :=
      hs_card.of_surjective (fun ψ ↦ ⟨Classical.choose (hex ψ), ψ, rfl⟩)
        (by rintro ⟨_, ψ, rfl⟩; exact ⟨ψ, rfl⟩)
    obtain ⟨M, _, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp (hΔ_sat s₀ hs₀_sub hs₀_lt)
    let : (constantsOn C).Structure M := constantsOn.structure fun _ ↦ Classical.arbitrary M
    refine (TheoryInf.isSatisfiableIn_iff).mpr
      ⟨M, inferInstance, hneM, (TheoryInf.model_iff).mpr fun ψ hψ ↦ ?_⟩
    have hreal := (LHom.realize_sentenceInf_onBoundedFormulaInf (L.lhomWithConstants C)
      (Classical.choose (hex ⟨ψ, hψ⟩))).mpr (hM.realize_of_mem ⟨⟨ψ, hψ⟩, rfl⟩)
    rwa [(Classical.choose_spec (hex ⟨ψ, hψ⟩)).2] at hreal
  have hσ_mem : σ ∈ P.sets := by
    rw [hP, mem_smallSatFamily_iff]
    exact ⟨hσ_inf, hσ_card, hσ_sat⟩
  have hμ : (Order.succ lam).IsRegular := Cardinal.isRegular_succ (hκ.aleph0_le.trans hκlam)
  exact (TheoryInf.isSatisfiableIn_iff).mpr
    (P.exists_reduct_model_of_mem hμ (Cardinal.lift_le.mpr hκ_succ) subset_rfl hσ_mem)

/-- Standalone fixed-`lam` `(κ, lam)`-compactness for $\mathcal{L}_{\kappa\omega}$ theories of
cardinality at most `lam`, combining `InfConsistencyProperty.smallSubsets_consistencyProperty_iff`
and `compactness_of_smallSubsets_equivalence`. -/
theorem compactness_of_isLambdaStronglyCompact {L : Language.{u, v}} {ι : Type uι}
    {κ lam : Cardinal.{uκ}} (hκ : κ.IsRegular)
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam) :
    ∀ Δ : L.TheoryInf ι,
      (∀ φ ∈ Δ, IsInfFormula κ φ) →
      Cardinal.lift.{uκ, max u v uι} #Δ ≤ Cardinal.lift.{max u v uι, uκ} lam →
      (∀ s ⊆ Δ, Cardinal.lift.{uκ, max u v uι} #s < Cardinal.lift.{max u v uι, uκ} κ →
        s.IsSatisfiableIn.{u, v, uι, w}) →
      Δ.IsSatisfiableIn.{u, v, uι, uκ} := by
  let C := (Order.succ lam).ord.ToType
  have hC : Cardinal.lift.{uκ, uκ} (Order.succ lam) ≤ Cardinal.lift.{uκ, uκ} #C :=
    Cardinal.lift_le.mpr (by rw [Cardinal.mk_ord_toType])
  let sets := smallSatFamily.{u, v, uι, uκ, uκ, uκ, w} L ι κ (Order.succ lam) C
  have hiff := InfConsistencyProperty.smallSubsets_consistencyProperty_iff hκ hsc hC sets
    (fun _ h ↦ (mem_smallSatFamily_iff.mp h).1)
    (fun _ h ↦ (mem_smallSatFamily_iff.mp h).2.1)
    isSmallSaturated_smallSatFamily
    isConstPermInvariant_smallSatFamily
  exact compactness_of_smallSubsets_equivalence hκ hsc.le hC hiff.mpr

private abbrev fineSubsetsLang (κ lam : Cardinal.{uκ}) : Language.{uκ, uκ} where
  Functions
    | 0 => PUnit.{uκ + 1}
    | _ + 1 => PEmpty.{uκ + 1}
  Relations
    | 1 => Set (FineSubsets κ lam)
    | _ => PEmpty.{uκ + 1}

private theorem fineSubsetsEmptyFam_nonempty {κ lam : Cardinal.{uκ}} (hκ_pos : 0 < κ)
    (ℱ : {ℱ : Set (Set (FineSubsets κ lam)) // #ℱ < κ ∧ ⋂₀ ℱ = ∅}) : ℱ.1.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hx₀ : (⟨∅, by rw [Cardinal.mk_eq_zero]; exact hκ_pos⟩ : FineSubsets κ lam) ∈ ⋂₀ ℱ.1 := by
    simp [hemp]
  rw [ℱ.2.2] at hx₀
  exact hx₀

private noncomputable def fineSubsetsEmptyFamSurj {κ lam : Cardinal.{uκ}}
    (hκ_pos : 0 < κ)
    (ℱ : {ℱ : Set (Set (FineSubsets κ lam)) // #ℱ < κ ∧ ⋂₀ ℱ = ∅}) :
    κ.ord.ToType → Set (FineSubsets κ lam) := by
  classical
  let : Nonempty ℱ.1 := (fineSubsetsEmptyFam_nonempty hκ_pos ℱ).to_subtype
  have hemb : Nonempty (ℱ.1 ↪ κ.ord.ToType) := Cardinal.lift_mk_le'.mp
    (Cardinal.lift_le.mpr (by rw [Cardinal.mk_ord_toType]; exact ℱ.2.1.le))
  exact fun i ↦
    if h : ∃ a : ℱ.1, hemb.some a = i then (Classical.choose h).1 else (Classical.arbitrary ℱ.1).1

private theorem fineSubsetsEmptyFamSurj_mem {κ lam : Cardinal.{uκ}} (hκ_pos : 0 < κ)
    (ℱ : {ℱ : Set (Set (FineSubsets κ lam)) // #ℱ < κ ∧ ⋂₀ ℱ = ∅}) (i : κ.ord.ToType) :
    fineSubsetsEmptyFamSurj hκ_pos ℱ i ∈ ℱ.1 := by
  classical
  let : Nonempty ℱ.1 := (fineSubsetsEmptyFam_nonempty hκ_pos ℱ).to_subtype
  dsimp [fineSubsetsEmptyFamSurj]
  split_ifs with h
  · exact (Classical.choose h).2
  · exact (Classical.arbitrary ℱ.1).2

private theorem fineSubsetsEmptyFamSurj_surj {κ lam : Cardinal.{uκ}} (hκ_pos : 0 < κ)
    (ℱ : {ℱ : Set (Set (FineSubsets κ lam)) // #ℱ < κ ∧ ⋂₀ ℱ = ∅})
    (A : Set (FineSubsets κ lam)) (hA : A ∈ ℱ.1) :
    ∃ i : κ.ord.ToType, fineSubsetsEmptyFamSurj hκ_pos ℱ i = A := by
  classical
  let : Nonempty ℱ.1 := (fineSubsetsEmptyFam_nonempty hκ_pos ℱ).to_subtype
  have hemb : Nonempty (ℱ.1 ↪ κ.ord.ToType) := Cardinal.lift_mk_le'.mp
    (Cardinal.lift_le.mpr (by rw [Cardinal.mk_ord_toType]; exact ℱ.2.1.le))
  refine ⟨hemb.some ⟨A, hA⟩, ?_⟩
  have hex : ∃ a : ℱ.1, hemb.some a = hemb.some ⟨A, hA⟩ := ⟨⟨A, hA⟩, rfl⟩
  simp only [fineSubsetsEmptyFamSurj, hex, dite_true]
  exact congrArg Subtype.val (hemb.some.injective (Classical.choose_spec hex))

private theorem fineSubsetsTheory_isSatisfiable {κ lam : Cardinal.{uκ}}
    (hκ_pos : 0 < κ) (hℵ₀ : (ℵ₀ : Cardinal.{uκ}) ≤ κ) [Nontrivial κ.ord.ToType]
    (s : (fineSubsetsLang κ lam).TheoryInf κ.ord.ToType) (hs_lt : #s < κ)
    (hsΔ : s ⊆
      (Set.range fun A : Set (FineSubsets κ lam) ↦
        keislerSup (BoundedFormulaInf.rel (l := 1) A (fun _ ↦ Term.func (l := 0) PUnit.unit
          Fin.elim0))
          (BoundedFormulaInf.rel (l := 1) (Aᶜ : Set (FineSubsets κ lam))
            (fun _ ↦ Term.func (l := 0) PUnit.unit Fin.elim0))) ∪
      (Set.range fun A : Set (FineSubsets κ lam) ↦
        (keislerInf (BoundedFormulaInf.rel (l := 1) A (fun _ ↦ Term.func (l := 0) PUnit.unit
          Fin.elim0))
          (BoundedFormulaInf.rel (l := 1) (Aᶜ : Set (FineSubsets κ lam))
            (fun _ ↦ Term.func (l := 0) PUnit.unit Fin.elim0))).not) ∪
      (Set.range fun a : lam.ord.ToType ↦
        BoundedFormulaInf.rel (l := 1) {x : FineSubsets κ lam | a ∈ x.1}
          (fun _ ↦ Term.func (l := 0) PUnit.unit Fin.elim0)) ∪
      (Set.range fun ℱ : {ℱ : Set (Set (FineSubsets κ lam)) // #ℱ < κ ∧ ⋂₀ ℱ = ∅} ↦
        (BoundedFormulaInf.iInf fun i ↦
          BoundedFormulaInf.rel (l := 1) (fineSubsetsEmptyFamSurj hκ_pos ℱ i)
            (fun _ ↦ Term.var (Sum.inr 0))).not.all)) :
    s.IsSatisfiable := by
  let cTerm : (fineSubsetsLang κ lam).Term (Empty ⊕ Fin 0) :=
    Term.func (l := 0) PUnit.unit Fin.elim0
  let predC : Set (FineSubsets κ lam) → (fineSubsetsLang κ lam).SentenceInf κ.ord.ToType :=
    fun A ↦ BoundedFormulaInf.rel (l := 1) A (fun _ ↦ cTerm)
  have hpredC_inj : Function.Injective predC := fun _ _ h ↦
    eq_of_heq (BoundedFormulaInf.rel.inj h).2.1
  let A_s : Set lam.ord.ToType := {a : lam.ord.ToType | predC {x | a ∈ x.1} ∈ s}
  have hAs_lt : #A_s < κ := by
    have hinj : Function.Injective (fun a : A_s ↦ (⟨predC {x | a.1 ∈ x.1}, a.2⟩ : s)) :=
      fun _ _ h ↦ Subtype.ext (Cardinal.fineSubsets_principalCone_injective
        (Cardinal.one_lt_aleph0.trans_le hℵ₀) (hpredC_inj (congrArg Subtype.val h)))
    exact (Cardinal.mk_le_of_injective hinj).trans_lt hs_lt
  let x₀ : FineSubsets κ lam := ⟨A_s, hAs_lt⟩
  let S_x₀ : (fineSubsetsLang κ lam).Structure (FineSubsets κ lam) :=
    { funMap := fun {n} ↦ match n with
        | 0 => fun _ _ ↦ x₀
        | _ + 1 => fun f _ ↦ f.elim
      RelMap := fun {n} ↦ match n with
        | 1 => fun (A : Set (FineSubsets κ lam)) xs ↦ xs 0 ∈ A
        | 0 => fun R _ ↦ R.elim
        | _ + 2 => fun R _ ↦ R.elim }
  refine (TheoryInf.isSatisfiableIn_iff).mpr
    ⟨FineSubsets κ lam, S_x₀, ⟨x₀⟩, (TheoryInf.model_iff).mpr fun φ hφ ↦ ?_⟩
  rcases hsΔ hφ with (((⟨A, rfl⟩ | ⟨A, rfl⟩) | ⟨a, rfl⟩) | ⟨ℱ, rfl⟩)
  · rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_keislerSup,
      realize_rel, realize_rel]
    exact em (x₀ ∈ A)
  · rw [SentenceInf.realize_not, SentenceInf.realize_def, FormulaInf.realize_def,
      realize_keislerInf, realize_rel, realize_rel]
    exact fun ⟨hA, hAc⟩ ↦ hAc hA
  · rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_rel]
    exact hφ
  · rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all]
    intro y
    rw [realize_not, realize_iInf, not_forall]
    have hy : y ∉ ⋂₀ ℱ.1 := by rw [ℱ.2.2]; exact Set.notMem_empty y
    simp only [Set.mem_sInter, not_forall] at hy
    obtain ⟨A, hA, hyA⟩ := hy
    obtain ⟨i, hi⟩ := fineSubsetsEmptyFamSurj_surj hκ_pos ℱ A hA
    refine ⟨i, ?_⟩
    rw [realize_rel]
    change ¬ (y ∈ fineSubsetsEmptyFamSurj hκ_pos ℱ i)
    rwa [hi]

/-- Converse from `L_{κω}` compactness at scale
`#{ℱ : Set (Set (FineSubsets κ lam)) | #ℱ < κ}` to `Cardinal.IsLambdaStronglyCompact κ lam`. -/
theorem isLambdaStronglyCompact_of_compactness {κ lam : Cardinal.{uκ}}
    (hℵ₀ : (ℵ₀ : Cardinal.{uκ}) ≤ κ) (hκlam : κ ≤ lam)
    (hcomp : ∀ (L : Language.{uκ, uκ}) (Δ : L.TheoryInf κ.ord.ToType),
      (∀ φ ∈ Δ, IsInfFormula κ φ) →
      #Δ ≤ #{ℱ : Set (Set (FineSubsets κ lam)) | #ℱ < κ} →
      (∀ s ⊆ Δ, #s < κ → s.IsSatisfiable) →
      Δ.IsSatisfiable) :
    Cardinal.IsLambdaStronglyCompact κ lam := by
  classical
  have hκ_pos : 0 < κ := Cardinal.aleph0_pos.trans_le hℵ₀
  have h2κ : (2 : Cardinal.{uκ}) < κ := lt_of_lt_of_le (by norm_num) hℵ₀
  have : Nontrivial κ.ord.ToType := Cardinal.one_lt_iff_nontrivial.mp
    (by rw [Cardinal.mk_ord_toType]; exact lt_trans (by norm_num) h2κ)
  let cTerm : (fineSubsetsLang κ lam).Term (Empty ⊕ Fin 0) :=
    Term.func (l := 0) PUnit.unit Fin.elim0
  let predC : Set (FineSubsets κ lam) → (fineSubsetsLang κ lam).SentenceInf κ.ord.ToType :=
    fun A ↦ BoundedFormulaInf.rel (l := 1) A (fun _ ↦ cTerm)
  let predX : Set (FineSubsets κ lam) →
      (fineSubsetsLang κ lam).BoundedFormulaInf κ.ord.ToType Empty 1 :=
    fun A ↦ BoundedFormulaInf.rel (l := 1) A (fun _ ↦ Term.var (Sum.inr 0))
  let S_κ : Set (Set (Set (FineSubsets κ lam))) := {ℱ | #ℱ < κ}
  have hsing_lt : ∀ {α : Type uκ} (a : α), #({a} : Set α) < κ := fun a ↦ by
    rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hℵ₀
  have hlam_le_S : lam ≤ #S_κ := by
    have hinj1 : Function.Injective (fun a : lam.ord.ToType ↦
        (⟨{{x : FineSubsets κ lam | a ∈ x.1}}, hsing_lt _⟩ : S_κ)) := fun _ _ h ↦
      Cardinal.fineSubsets_principalCone_injective (Cardinal.one_lt_aleph0.trans_le hℵ₀)
        (Set.singleton_injective (congrArg Subtype.val h))
    simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_le_of_injective hinj1
  have hPow_le_S : #(Set (FineSubsets κ lam)) ≤ #S_κ :=
    Cardinal.mk_le_of_injective (f := fun A : Set (FineSubsets κ lam) ↦ (⟨{A}, hsing_lt A⟩ : S_κ))
      fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)
  have hS_inf : (ℵ₀ : Cardinal.{uκ}) ≤ #S_κ := (hℵ₀.trans hκlam).trans hlam_le_S
  let famEmpty := {ℱ : Set (Set (FineSubsets κ lam)) // #ℱ < κ ∧ ⋂₀ ℱ = ∅}
  let conj_ℱ : famEmpty → (fineSubsetsLang κ lam).SentenceInf κ.ord.ToType := fun ℱ ↦
    (BoundedFormulaInf.iInf fun i ↦ predX (fineSubsetsEmptyFamSurj hκ_pos ℱ i)).not.all
  let Δ₁ : (fineSubsetsLang κ lam).TheoryInf κ.ord.ToType :=
    Set.range fun A : Set (FineSubsets κ lam) ↦ keislerSup (predC A) (predC Aᶜ)
  let Δ₂ : (fineSubsetsLang κ lam).TheoryInf κ.ord.ToType :=
    Set.range fun A : Set (FineSubsets κ lam) ↦ (keislerInf (predC A) (predC Aᶜ)).not
  let Δ₃ : (fineSubsetsLang κ lam).TheoryInf κ.ord.ToType :=
    Set.range fun a : lam.ord.ToType ↦ predC {x : FineSubsets κ lam | a ∈ x.1}
  let Δ₄ : (fineSubsetsLang κ lam).TheoryInf κ.ord.ToType := Set.range conj_ℱ
  let Δ : (fineSubsetsLang κ lam).TheoryInf κ.ord.ToType := Δ₁ ∪ Δ₂ ∪ Δ₃ ∪ Δ₄
  have hΔ_inf : ∀ φ ∈ Δ, IsInfFormula κ φ := by
    rintro φ (((⟨A, rfl⟩ | ⟨A, rfl⟩) | ⟨a, rfl⟩) | ⟨ℱ, rfl⟩)
    · exact isInfFormula_keislerSup h2κ (isInfFormula_rel _ _) (isInfFormula_rel _ _)
    · exact (isInfFormula_keislerInf h2κ (isInfFormula_rel _ _) (isInfFormula_rel _ _)).not
    · exact isInfFormula_rel _ _
    · refine isInfFormula_all_iff.mpr (isInfFormula_not_iff.mpr (isInfFormula_iInf_iff.mpr ?_))
      refine ⟨fun _ ↦ isInfFormula_rel _ _, ?_⟩
      have hsub : Set.range (fun i ↦ predX (fineSubsetsEmptyFamSurj hκ_pos ℱ i)) ⊆
          predX '' ℱ.1 := by
        rintro _ ⟨i, rfl⟩
        exact ⟨fineSubsetsEmptyFamSurj hκ_pos ℱ i, fineSubsetsEmptyFamSurj_mem hκ_pos ℱ i, rfl⟩
      have hlt : #(Set.range (fun i ↦ predX (fineSubsetsEmptyFamSurj hκ_pos ℱ i))) < κ :=
        ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le).trans_lt ℱ.2.1
      simpa only [Cardinal.lift_id] using hlt
  have hΔ_card : #Δ ≤ #S_κ := by
    have h1 : #Δ₁ ≤ #S_κ := Cardinal.mk_range_le.trans hPow_le_S
    have h2 : #Δ₂ ≤ #S_κ := Cardinal.mk_range_le.trans hPow_le_S
    have h3 : #Δ₃ ≤ #S_κ :=
      Cardinal.mk_range_le.trans (by simpa only [Cardinal.mk_ord_toType] using hlam_le_S)
    have h4 : #Δ₄ ≤ #S_κ := Cardinal.mk_range_le.trans (Cardinal.mk_le_of_injective
      (f := fun ℱ : famEmpty ↦ (⟨ℱ.1, ℱ.2.1⟩ : S_κ))
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : S_κ ↦ z.1) h))
    have h12 : #(Δ₁ ∪ Δ₂ : _) ≤ #S_κ := (Cardinal.mk_union_le Δ₁ Δ₂).trans
      ((add_le_add h1 h2).trans_eq (Cardinal.add_eq_left hS_inf le_rfl))
    have h123 : #(Δ₁ ∪ Δ₂ ∪ Δ₃ : _) ≤ #S_κ := (Cardinal.mk_union_le (Δ₁ ∪ Δ₂) Δ₃).trans
      ((add_le_add h12 h3).trans_eq (Cardinal.add_eq_left hS_inf le_rfl))
    exact (Cardinal.mk_union_le (Δ₁ ∪ Δ₂ ∪ Δ₃) Δ₄).trans
      ((add_le_add h123 h4).trans_eq (Cardinal.add_eq_left hS_inf le_rfl))
  have hΔ_sat : ∀ s ⊆ Δ, #s < κ → s.IsSatisfiable := fun s hsΔ hs_lt ↦
    fineSubsetsTheory_isSatisfiable hκ_pos hℵ₀ s hs_lt hsΔ
  obtain ⟨M, S_M, hneM, hM⟩ :=
    (TheoryInf.isSatisfiableIn_iff).mp (hcomp (fineSubsetsLang κ lam) Δ hΔ_inf hΔ_card hΔ_sat)
  let cM : M := @Structure.funMap (fineSubsetsLang κ lam) M S_M 0 PUnit.unit Fin.elim0
  let U_sets : Set (Set (FineSubsets κ lam)) :=
    {A : Set (FineSubsets κ lam) |
      @Structure.RelMap (fineSubsetsLang κ lam) M S_M 1 A (fun _ ↦ cM)}
  have hrelC : ∀ B : Set (FineSubsets κ lam),
      BoundedFormulaInf.Realize (predC B) Empty.elim (default : Fin 0 → M) ↔ B ∈ U_sets := by
    intro B
    dsimp only [predC, cTerm]
    rw [realize_rel]
    simp only [Term.realize_func]
    rw [Subsingleton.elim (fun i : Fin 0 ↦
      Term.realize (Sum.elim Empty.elim default) (Fin.elim0 i)) Fin.elim0]
    rfl
  have hcompl_iff : ∀ A : Set (FineSubsets κ lam), Aᶜ ∉ U_sets ↔ A ∈ U_sets := by
    intro A
    have h1 := hM.realize_of_mem (Or.inl (Or.inl (Or.inl ⟨A, rfl⟩)))
    have h2 := hM.realize_of_mem (Or.inl (Or.inl (Or.inr ⟨A, rfl⟩)))
    rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_keislerSup] at h1
    rw [SentenceInf.realize_not, SentenceInf.realize_def, FormulaInf.realize_def,
      realize_keislerInf] at h2
    rw [hrelC, hrelC] at h1 h2
    exact ⟨fun hnot ↦ h1.resolve_right hnot, fun hA hAc ↦ h2 ⟨hA, hAc⟩⟩
  have hne_inter : ∀ ℱ : Set (Set (FineSubsets κ lam)),
      #ℱ < κ → ℱ ⊆ U_sets → (⋂₀ ℱ).Nonempty := by
    intro ℱ hℱ_lt hℱ_sub
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h4 := hM.realize_of_mem (Or.inr ⟨⟨ℱ, hℱ_lt, hemp⟩, rfl⟩)
    rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_all] at h4
    have h4c := h4 cM
    rw [realize_not, realize_iInf, not_forall] at h4c
    obtain ⟨i, hi⟩ := h4c
    dsimp only [predX] at hi
    rw [realize_rel] at hi
    exact hi (hℱ_sub (fineSubsetsEmptyFamSurj_mem hκ_pos ⟨ℱ, hℱ_lt, hemp⟩ i))
  have hsInter_mem : ∀ ℱ : Set (Set (FineSubsets κ lam)),
      #ℱ < κ → ℱ ⊆ U_sets → ⋂₀ ℱ ∈ U_sets := by
    intro ℱ hℱ_lt hℱ_sub
    by_contra hnot
    have hc : (⋂₀ ℱ)ᶜ ∈ U_sets := (hcompl_iff (⋂₀ ℱ)ᶜ).mp (by rw [compl_compl]; exact hnot)
    let ℱ' := insert (⋂₀ ℱ)ᶜ ℱ
    have hℱ'_lt : #ℱ' < κ := (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt hℵ₀ hℱ_lt (Cardinal.one_lt_aleph0.trans_le hℵ₀))
    obtain ⟨x, hx⟩ := hne_inter ℱ' hℱ'_lt (Set.insert_subset_iff.mpr ⟨hc, hℱ_sub⟩)
    rw [Set.mem_sInter] at hx
    exact hx _ (Set.mem_insert _ _) fun A hA ↦ hx A (Set.mem_insert_of_mem _ hA)
  have hmono : ∀ A B : Set (FineSubsets κ lam), A ∈ U_sets → A ⊆ B → B ∈ U_sets := by
    intro A B hA hAB
    by_contra hB
    have hBc : Bᶜ ∈ U_sets := (hcompl_iff Bᶜ).mp (by rw [compl_compl]; exact hB)
    have hpair_lt : #({A, Bᶜ} : Set (Set (FineSubsets κ lam))) < κ :=
      (Cardinal.mk_insert_le.trans (by norm_num)).trans_lt h2κ
    obtain ⟨x, hx⟩ := hne_inter {A, Bᶜ} hpair_lt
      (Set.insert_subset_iff.mpr ⟨hA, Set.singleton_subset_iff.mpr hBc⟩)
    rw [Set.mem_sInter] at hx
    exact hx Bᶜ (Set.mem_insert_of_mem _ rfl) (hAB (hx A (Set.mem_insert _ _)))
  let F : Filter (FineSubsets κ lam) := Filter.ofCardinalInter U_sets h2κ hsInter_mem hmono
  let U : Ultrafilter (FineSubsets κ lam) := Ultrafilter.ofComplNotMemIff F hcompl_iff
  refine (isLambdaStronglyCompact_iff κ lam).mpr
    ⟨hℵ₀, hκlam, U, Filter.cardinalInter_ofCardinalInter U_sets h2κ hsInter_mem hmono, ?_⟩
  intro a
  have ha := hM.realize_of_mem (Or.inl (Or.inr ⟨a, rfl⟩))
  rw [SentenceInf.realize_def, FormulaInf.realize_def] at ha
  exact (hrelC _).mp ha

/-- Global three-way characterization for a regular cardinal `κ`: `κ` is `lam`-strongly compact
for all `lam ≥ κ` iff $\mathcal{L}_{\kappa\omega}$ satisfies `(κ, lam)`-compactness for all
`lam ≥ κ` iff the Theorem 4 `(1) ↔ (2)` consistency-property equivalence holds for all `lam ≥ κ`
and `|C| ≥ Order.succ lam`. -/
theorem stronglyCompact_iff_compactness_iff_consistency_equiv {κ : Cardinal.{uκ}}
    (hκ : κ.IsRegular) :
    ((∀ lam : Cardinal.{uκ}, κ ≤ lam → Cardinal.IsLambdaStronglyCompact κ lam) ↔
      (∀ lam : Cardinal.{uκ}, κ ≤ lam →
        ∀ {L : Language.{uκ, uκ}} {ι : Type uκ} (Δ : L.TheoryInf ι),
          (∀ φ ∈ Δ, IsInfFormula κ φ) →
          #Δ ≤ lam →
          (∀ s ⊆ Δ, #s < κ → s.IsSatisfiable) →
          Δ.IsSatisfiable)) ∧
    ((∀ lam : Cardinal.{uκ}, κ ≤ lam →
        ∀ {L : Language.{uκ, uκ}} {ι : Type uκ} (Δ : L.TheoryInf ι),
          (∀ φ ∈ Δ, IsInfFormula κ φ) →
          #Δ ≤ lam →
          (∀ s ⊆ Δ, #s < κ → s.IsSatisfiable) →
          Δ.IsSatisfiable) ↔
      (∀ lam : Cardinal.{uκ}, κ ≤ lam →
        ∀ {L : Language.{uκ, uκ}} {ι : Type uκ} {C : Type uκ},
          Order.succ lam ≤ #C →
          ∀ sets : Set (L[[C]].TheoryInf ι),
            (∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ) →
            (∀ σ ∈ sets, #σ < Order.succ lam) →
            IsSmallSaturated κ (Order.succ lam) sets →
            IsConstPermInvariant sets →
            ((∃ P : InfConsistencyProperty L ι κ C (Order.succ lam), P.sets = sets) ↔
              (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ)))) := by
  have hC_to_B :
      (∀ lam : Cardinal.{uκ}, κ ≤ lam →
        ∀ {L : Language.{uκ, uκ}} {ι : Type uκ} {C : Type uκ},
          Order.succ lam ≤ #C →
          ∀ sets : Set (L[[C]].TheoryInf ι),
            (∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ) →
            (∀ σ ∈ sets, #σ < Order.succ lam) →
            IsSmallSaturated κ (Order.succ lam) sets →
            IsConstPermInvariant sets →
            ((∃ P : InfConsistencyProperty L ι κ C (Order.succ lam), P.sets = sets) ↔
              (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ))) →
      (∀ lam : Cardinal.{uκ}, κ ≤ lam →
        ∀ {L : Language.{uκ, uκ}} {ι : Type uκ} (Δ : L.TheoryInf ι),
          (∀ φ ∈ Δ, IsInfFormula κ φ) →
          #Δ ≤ lam →
          (∀ s ⊆ Δ, #s < κ → s.IsSatisfiable) →
          Δ.IsSatisfiable) := by
    intro hC_equiv lam hκlam L ι Δ hΔ_inf hΔ_card hΔ_sat
    let C := (Order.succ lam).ord.ToType
    have hC_card : Order.succ lam ≤ #C := by rw [Cardinal.mk_ord_toType]
    let sets := smallSatFamily.{uκ, uκ, uκ, uκ, uκ, uκ, uκ} L ι κ (Order.succ lam) C
    have hiff := hC_equiv lam hκlam hC_card sets
      (fun _ h ↦ (mem_smallSatFamily_iff.mp h).1)
      (fun _ h ↦ Cardinal.lift_lt.mp (mem_smallSatFamily_iff.mp h).2.1)
      isSmallSaturated_smallSatFamily
      isConstPermInvariant_smallSatFamily
    refine compactness_of_smallSubsets_equivalence.{uκ, uκ, uκ, uκ, uκ, uκ} hκ hκlam
      (Cardinal.lift_le.mpr hC_card) hiff.mpr Δ hΔ_inf ?_ ?_
    · simpa only [Cardinal.lift_id] using hΔ_card
    · intro s hs hs_lt
      exact hΔ_sat s hs (by simpa only [Cardinal.lift_id] using hs_lt)
  have hA_to_C :
      (∀ lam : Cardinal.{uκ}, κ ≤ lam → Cardinal.IsLambdaStronglyCompact κ lam) →
      (∀ lam : Cardinal.{uκ}, κ ≤ lam →
        ∀ {L : Language.{uκ, uκ}} {ι : Type uκ} {C : Type uκ},
          Order.succ lam ≤ #C →
          ∀ sets : Set (L[[C]].TheoryInf ι),
            (∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ) →
            (∀ σ ∈ sets, #σ < Order.succ lam) →
            IsSmallSaturated κ (Order.succ lam) sets →
            IsConstPermInvariant sets →
            ((∃ P : InfConsistencyProperty L ι κ C (Order.succ lam), P.sets = sets) ↔
              (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ))) :=
    fun hA lam hκlam _ _ _ hC sets hinf hcard hsat hinv ↦
      InfConsistencyProperty.smallSubsets_consistencyProperty_iff hκ (hA lam hκlam)
        (Cardinal.lift_le.mpr hC) sets hinf
        (fun σ hσ ↦ by simpa only [Cardinal.lift_id] using hcard σ hσ) hsat hinv
  have hB_to_A :
      (∀ lam : Cardinal.{uκ}, κ ≤ lam →
        ∀ {L : Language.{uκ, uκ}} {ι : Type uκ} (Δ : L.TheoryInf ι),
          (∀ φ ∈ Δ, IsInfFormula κ φ) →
          #Δ ≤ lam →
          (∀ s ⊆ Δ, #s < κ → s.IsSatisfiable) →
          Δ.IsSatisfiable) →
      (∀ lam : Cardinal.{uκ}, κ ≤ lam → Cardinal.IsLambdaStronglyCompact κ lam) := by
    intro hB lam hκlam
    let S_κ : Set (Set (Set (FineSubsets κ lam))) := {ℱ | #ℱ < κ}
    have hκ_le_S : κ ≤ #S_κ := by
      have hinj : Function.Injective (fun a : lam.ord.ToType ↦
          (⟨{{x : FineSubsets κ lam | a ∈ x.1}}, by
            change #({{x : FineSubsets κ lam | a ∈ x.1}} : Set _) < κ
            rw [Cardinal.mk_singleton]
            exact Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le⟩ : S_κ)) := fun _ _ h ↦
        Cardinal.fineSubsets_principalCone_injective
          (Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le)
          (Set.singleton_injective (congrArg Subtype.val h))
      have hmk := Cardinal.mk_le_of_injective hinj
      rw [Cardinal.mk_ord_toType] at hmk
      exact hκlam.trans hmk
    exact isLambdaStronglyCompact_of_compactness hκ.aleph0_le hκlam
      fun L Δ hinf hcard hsat ↦ hB (#S_κ) hκ_le_S Δ hinf hcard hsat
  exact ⟨⟨fun hA ↦ hC_to_B (hA_to_C hA), hB_to_A⟩, ⟨fun hB ↦ hA_to_C (hB_to_A hB), hC_to_B⟩⟩

end SharpConverses

/-! ### Concrete Unconditional Joint Intended-Domain Inhabitation -/

section Witness

/-- Concrete unconditional joint intended-domain inhabitation at `κ = ℵ₀`, `lam = ℵ₁`,
`μ = Order.succ ℵ₁` (`= ℵ₂`): over an uncountable signature `L` with `ℵ₁` unary relation symbols
and constant set `C` of cardinality `ℵ₂`, `InfConsistencyProperty.ofSatisfiable` satisfies all
Theorem 4 hypotheses simultaneously (`κ.IsRegular`, `IsLambdaStronglyCompact ℵ₀ ℵ₁`,
`Order.succ ℵ₁ ≤ #C`, `IsTheorySubsetClosed`, `IsSmallSaturated ℵ₀ (Order.succ ℵ₁)`,
`IsConstPermInvariant`), exhibits the `(1) ↔ (2)` equivalence
`InfConsistencyProperty.smallSubsets_consistencyProperty_iff`, and contains a concrete `ℵ₁`-sized
theory realized in an uncountable structure on `C`. -/
theorem aleph0_aleph1_aleph2_compactness_witness :
    let L : Language.{0, 0} :=
      { Functions := fun _ ↦ Empty
        Relations := fun
          | 1 => (ℵ₁ : Cardinal.{0}).ord.ToType
          | _ => Empty }
    let κ : Cardinal.{0} := ℵ₀
    let lam : Cardinal.{0} := ℵ₁
    let μ : Cardinal.{0} := Order.succ lam
    let C := μ.ord.ToType
    let hμ : μ.IsRegular := Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)
    let hκμ : Cardinal.lift.{0, 0} κ ≤ Cardinal.lift.{0, 0} μ :=
      Cardinal.lift_le.mpr (Cardinal.aleph0_lt_aleph_one.le.trans (Order.lt_succ lam).le)
    let hC : Cardinal.lift.{0, 0} μ ≤ Cardinal.lift.{0, 0} #C :=
      Cardinal.lift_le.mpr (Cardinal.mk_ord_toType μ).ge
    let P := InfConsistencyProperty.ofSatisfiable.{0, 0, 0, 0, 0, 0, 0}
      (L := L) (ι := ℕ) hμ hκμ hC
    κ.IsRegular ∧
      Cardinal.IsLambdaStronglyCompact κ lam ∧
      Cardinal.lift.{0, 0} (Order.succ lam) ≤ Cardinal.lift.{0, 0} #C ∧
      (∀ σ ∈ P.sets, ∀ φ ∈ σ, IsInfFormula κ φ) ∧
      (∀ σ ∈ P.sets, Cardinal.lift.{0, 0} #σ < Cardinal.lift.{0, 0} (Order.succ lam)) ∧
      IsTheorySubsetClosed P.sets ∧
      IsSmallSaturated κ (Order.succ lam) P.sets ∧
      IsConstPermInvariant P.sets ∧
      ((∃ P' : InfConsistencyProperty L ℕ κ C (Order.succ lam), P'.sets = P.sets) ↔
        (∃ Q : InfConsistencyProperty L ℕ κ C κ, Q.sets = smallSubsetsSet P.sets κ)) ∧
      ∃ σ ∈ P.sets, #σ = ℵ₁ := by
  classical
  let L : Language.{0, 0} :=
    { Functions := fun _ ↦ Empty
      Relations := fun
        | 1 => (ℵ₁ : Cardinal.{0}).ord.ToType
        | _ => Empty }
  let κ : Cardinal.{0} := ℵ₀
  let lam : Cardinal.{0} := ℵ₁
  let μ : Cardinal.{0} := Order.succ lam
  let C := μ.ord.ToType
  have hκ : κ.IsRegular := Cardinal.isRegular_aleph0
  have hsc : Cardinal.IsLambdaStronglyCompact κ lam :=
    Cardinal.isLambdaStronglyCompact_aleph0 Cardinal.aleph0_lt_aleph_one.le
  have hμ : μ.IsRegular := Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)
  have hκμ : Cardinal.lift.{0, 0} κ ≤ Cardinal.lift.{0, 0} μ :=
    Cardinal.lift_le.mpr (Cardinal.aleph0_lt_aleph_one.le.trans (Order.lt_succ lam).le)
  have hC : Cardinal.lift.{0, 0} μ ≤ Cardinal.lift.{0, 0} #C :=
    Cardinal.lift_le.mpr (Cardinal.mk_ord_toType μ).ge
  let P := InfConsistencyProperty.ofSatisfiable.{0, 0, 0, 0, 0, 0, 0}
    (L := L) (ι := ℕ) hμ hκμ hC
  have hinf : ∀ σ ∈ P.sets, ∀ φ ∈ σ, IsInfFormula κ φ := fun σ hσ ↦ P.isInf σ hσ
  have hcard : ∀ σ ∈ P.sets,
      Cardinal.lift.{0, 0} #σ < Cardinal.lift.{0, 0} (Order.succ lam) :=
    fun σ hσ ↦ P.card_lt σ hσ
  have hclosed : IsTheorySubsetClosed P.sets :=
    InfConsistencyProperty.isSubsetClosed_ofSatisfiable hμ hκμ hC
  have hinv : IsConstPermInvariant P.sets :=
    InfConsistencyProperty.isConstPermInvariant_ofSatisfiable hμ hκμ hC
  have hsat : IsSmallSaturated κ μ P.sets := by
    rw [isSmallSaturated_iff]
    intro τ hτ_inf hτ_card hτ_sub
    have hC_κ : Cardinal.lift.{0, 0} κ ≤ Cardinal.lift.{0, 0} #C := hκμ.trans hC
    let Q₀ := InfConsistencyProperty.ofSatisfiable.{0, 0, 0, 0, 0, 0, 0}
      (L := L) (ι := ℕ) hκ le_rfl hC_κ
    have hQ₀ : Q₀.sets =
        smallSubsetsSet (smallSatFamily.{0, 0, 0, 0, 0, 0, 0} L ℕ κ (Order.succ lam) C) κ :=
      InfConsistencyProperty.ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily_succ
        hκ Cardinal.aleph0_lt_aleph_one.le hC_κ
    let P₀ := InfConsistencyProperty.ofSmallSubsets hκ hsc hC
      isSmallSaturated_smallSatFamily isConstPermInvariant_smallSatFamily Q₀ hQ₀
    have hτ_mem₀ : τ ∈ P₀ := by
      rw [InfConsistencyProperty.mem_ofSmallSubsets_iff]
      refine ⟨mem_smallSatFamily_iff.mpr ⟨hτ_inf, hτ_card, fun s hs hs_lt ↦ ?_⟩,
        hτ_inf, hτ_card⟩
      obtain ⟨ρ, hρ, hsρ, _⟩ := mem_smallSubsetsSet_iff.mp (hτ_sub s hs hs_lt)
      exact (InfConsistencyProperty.mem_ofSatisfiable_iff.mp hρ).2.2.mono hsρ
    obtain ⟨M, S_M, hneM, hM⟩ := P₀.exists_model_of_mem hμ hκμ hτ_mem₀
    rw [InfConsistencyProperty.mem_sets, InfConsistencyProperty.mem_ofSatisfiable_iff]
    exact ⟨hτ_inf, hτ_card, (TheoryInf.isSatisfiableIn_iff).mpr ⟨M, S_M, hneM, hM⟩⟩
  have hequiv := InfConsistencyProperty.smallSubsets_consistencyProperty_iff
    hκ hsc hC P.sets hinf hcard hsat hinv
  have hle_C : Cardinal.lift.{0, 0} #lam.ord.ToType ≤ Cardinal.lift.{0, 0} #C := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
    exact Cardinal.lift_le.mpr (Order.lt_succ lam).le
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle_C
  let mkEx : lam.ord.ToType → L[[C]].SentenceInf ℕ := fun a ↦
    (BoundedFormulaInf.rel (l := 1) (ι := ℕ) (α := Empty)
      (Sum.inl a : L[[C]].Relations 1) (fun _ : Fin 1 ↦ Term.var (Sum.inr (0 : Fin 1)))).ex
  let σ : L[[C]].TheoryInf ℕ := Set.range mkEx
  have hσ_inf : ∀ φ ∈ σ, IsInfFormula κ φ := by
    rintro _ ⟨a, rfl⟩
    exact isInfFormula_ex_iff.mpr (isInfFormula_rel _ _)
  have hσ_card_eq : #σ = ℵ₁ := by
    have hinj : Function.Injective mkEx := fun _ _ h ↦ by
      have hex := (BoundedFormulaInf.imp.inj
        (BoundedFormulaInf.all.inj (BoundedFormulaInf.imp.inj h).1)).1
      exact Sum.inl_injective
        (eq_of_heq (α := L[[C]].Relations 1) (BoundedFormulaInf.rel.inj hex).2.1)
    simpa only [Cardinal.lift_id, Cardinal.mk_ord_toType] using
      Cardinal.mk_range_eq_of_injective hinj
  have hσ_card : Cardinal.lift.{0, 0} #σ < Cardinal.lift.{0, 0} μ := by
    simpa only [Cardinal.lift_id, hσ_card_eq] using Order.lt_succ lam
  have hσ_sat : σ.IsSatisfiable := by
    let S_L : L.Structure C :=
      { funMap := fun f _ ↦ f.elim
        RelMap := fun {n} ↦ match n with
          | 1 => fun a xs ↦ xs 0 = e a
          | 0 => fun R _ ↦ R.elim
          | _ + 2 => fun R _ ↦ R.elim }
    let : L[[C]].Structure C := @withConstantsStructure L C S_L C (constantsOn.structure id)
    have hneC : Nonempty C := nonempty_of_lift_le hμ hC
    refine (TheoryInf.isSatisfiableIn_iff).mpr
      ⟨C, inferInstance, hneC, (TheoryInf.model_iff).mpr ?_⟩
    rintro _ ⟨a, rfl⟩
    rw [SentenceInf.realize_def, FormulaInf.realize_def, realize_ex]
    refine ⟨e a, ?_⟩
    change e a = e a
    rfl
  have hσ_mem : σ ∈ P.sets := by
    rw [InfConsistencyProperty.mem_sets, InfConsistencyProperty.mem_ofSatisfiable_iff]
    exact ⟨hσ_inf, hσ_card, hσ_sat⟩
  exact ⟨hκ, hsc, hC, hinf, hcard, hclosed, hsat, hinv, hequiv, σ, hσ_mem, hσ_card_eq⟩

end Witness

end Papers.arxiv_2609_26509
