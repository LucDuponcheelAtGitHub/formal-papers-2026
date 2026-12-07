module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36313.TypeOmUniqueness
public import Papers.arxiv_2609_36313.PreorderIterates
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Finite.Lattice

/-!
# Bounded Chains, Iterated Preorder Stabilization, and `<`-Definability

This module formalizes the second half of Section 3.2 (`minimal2.tex`, lines 365–406) of Grzegorz
Jagiella, *On canonicity of almost linear minimal orders* (`arXiv:2609.36313v2`), under standard
Lean axioms.

## Main declarations

- `exists_uniform_bound_chains_incompSet`, `exists_uniform_bound_finset_chains_incompSet`,
  `exists_bound_chains_incompSet`: uniform `R`-independent bound on `R`-chains in `incompSet P a`.
- `exists_stabilizes_preorderIter_of_interpretsOmega`,
  `stabilizes_preorderIter_iff_interpretsOmega_of_isTypeOm_or_isTypemO`,
  `stabilizes_preorderIter_iff_interpretsOmega`: finite-step stabilization iff `InterpretsOmega`.
- `reflClosureRel`, `normalization_relStrictPart_preorderIter_of_isTypeOm`,
  `normalization_relStrictPart_preorderIter_interpretsOmega`: recovery of the `<`-definable
  normalized order interpreting `(ℕ, <)` from iterates of `reflClosureRel (<)`.
- `definable_in_lt_of_orderInterprets`,
  `definable_strictOrder_of_orderInterprets_of_isTypeOm_or_isTypemO`,
  `definable_strictOrder_of_orderInterprets`: `<`-definability of strict orders interpreting a
  linear order (Corollary 3.13, `minimal2.tex`, lines 395–398).
- `OrderInterprets.infinite_quotient_relIncomp`, `eventually_equivClass_subset_incompSet`,
  `coarsest_equivalence_relIncomp_of_orderInterprets_nat`: `RelIncomp R` as coarsest definable
  equivalence relation with infinitely many classes (`minimal2.tex`, lines 400–406).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

/-! ### 1. Internal Helpers -/

section Helpers
universe u v w

private lemma definableRel₂_mem_left {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    DefinableRel₂ (Set.univ : Set M) L (fun x _ ↦ x ∈ S) := by
  simpa [definableRel₂_iff_definable, Set.Definable₁] using hS.preimage_comp fun _ : Fin 1 ↦ 0
private lemma definableRel₂_mem_right {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    DefinableRel₂ (Set.univ : Set M) L (fun _ y ↦ y ∈ S) := by
  simpa [definableRel₂_iff_definable, Set.Definable₁] using hS.preimage_comp fun _ : Fin 1 ↦ 1
private lemma definableRel₂_forall_fin4 {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {S : Set (Fin 4 → M)} (hS : A.Definable L S) :
    DefinableRel₂ A L (fun a b ↦ ∀ x y : M, ![a, b, x, y] ∈ S) := by
  rw [definableRel₂_iff_definable]
  let idx : Fin 4 → Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
  refine (congr_arg (Set.Definable A L) (Set.ext fun v ↦ ?_)).mpr
    ((hS.preimage_comp idx).forall_of_finite)
  simp only [mem_ofPred_eq, mem_preimage]
  have hcomp : ∀ u : Fin 2 → M, Sum.elim v u ∘ idx = ![v 0, v 1, u 0, u 1] := fun u ↦ by
    ext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  exact ⟨fun h u ↦ (hcomp u).symm ▸ h (u 0) (u 1), fun h x y ↦ hcomp ![x, y] ▸ h ![x, y]⟩
private lemma isStrictOrder_flip {M : Type w} (R : M → M → Prop) [IsStrictOrder M R] :
    IsStrictOrder M (_root_.flip R) where
  irrefl a ha := irrefl_of R a ha
  trans _ _ _ h₁ h₂ := _root_.trans (r := R) h₂ h₁
private lemma finite_exists_maximal {M : Type w} {R : M → M → Prop} [IsStrictOrder M R]
    {S : Set M} (hS : S.Finite) (hne : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, ¬ R m y := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert a t _ _ ih =>
    rcases Set.eq_empty_or_nonempty t with rfl | htne
    · exact ⟨a, mem_insert a ∅, fun y hy hay ↦
        (mem_insert_iff.mp hy).elim (fun h ↦ irrefl_of R a (h ▸ hay)) (notMem_empty y)⟩
    · obtain ⟨m, hm, hmmax⟩ := ih htne
      exact if hma : R m a then ⟨a, mem_insert a t, fun y hy hay ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ irrefl_of R a (h ▸ hay)) fun hyt ↦ hmmax y hyt (_root_.trans hma hay)⟩
        else ⟨m, mem_insert_of_mem a hm, fun y hy hmy ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ hma (h ▸ hmy)) fun hyt ↦ hmmax y hyt hmy⟩
private lemma exists_eq_succ_of_antitone_finite {α : Type w} {U : ℕ → Set α}
    (h0 : (U 0).Finite) (hanti : ∀ i : ℕ, U (i + 1) ⊆ U i) :
    ∃ i ≤ (U 0).ncard, U (i + 1) = U i := by
  have hfin : ∀ i : ℕ, (U i).Finite := fun i ↦
    h0.subset (Nat.rec Subset.rfl (fun k ih ↦ (hanti k).trans ih) i)
  by_contra hnot; push Not at hnot
  have hlt : ∀ i ≤ (U 0).ncard, (U (i + 1)).ncard < (U i).ncard := fun i hi ↦
    Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hanti i, hnot i hi⟩) (hfin i)
  have hbound : ∀ k ≤ (U 0).ncard + 1, (U k).ncard + k ≤ (U 0).ncard := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih => have := ih (by omega); have := hlt k (by omega); omega
  have := hbound ((U 0).ncard + 1) le_rfl; omega
private lemma preorderIter_add {M : Type w} (P : M → M → Prop) (m : ℕ) :
    ∀ j : ℕ, preorderIter P (m + j) = preorderIter (preorderIter P m) j
  | 0 => rfl
  | j + 1 => congr_arg preorderPlus (preorderIter_add P m j)
private lemma incompSet_preorderPlus_subset {M : Type w} {P : M → M → Prop} [IsPreorder M P]
    (x : M) : incompSet (preorderPlus P) x ⊆ incompSet P x := fun _ hy ↦
  relIncomp_iff.mpr ⟨mt le_preorderPlus (relIncomp_iff.mp hy).1,
    mt le_preorderPlus (relIncomp_iff.mp hy).2⟩
private lemma exists_infinite_chain_of_isTypeOm {M : Type w} [Infinite M] {R : M → M → Prop}
    [IsStrictOrder M R] (hOm : IsTypeOm R) : ∃ C : Set M, C.Infinite ∧ IsChain R C := by
  obtain ⟨f, -, -, hlt⟩ :=
    exists_strict_ascending_chain_in_lowerPart (R := R) (Set.infinite_of_finite_compl hOm)
  have hinj : Function.Injective f := fun i j hij ↦
    (lt_trichotomy i j).elim (fun h ↦ (irrefl_of R (f j) (hij ▸ hlt i j h)).elim)
      fun h ↦ h.elim id fun hgt ↦ (irrefl_of R (f j) (hij ▸ hlt j i hgt)).elim
  refine ⟨Set.range f, Set.infinite_range_of_injective hinj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact (lt_trichotomy i j).elim (fun h ↦ Or.inl (hlt i j h)) fun h ↦
    h.elim (fun heq ↦ (hne (congr_arg f heq)).elim) fun hgt ↦ Or.inr (hlt j i hgt)
private lemma definableRel₂_trans_strictOrder {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {T S : M → M → Prop} (hT : DefinableRel₂ (Set.univ : Set M) L T)
    (hS : @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder
      (strictOrderStructureOfRel T) S) : DefinableRel₂ (Set.univ : Set M) L S :=
  let _ : Language.strictOrder.Structure M := strictOrderStructureOfRel T
  DimOneInterprets.definable_preimage (L := L) (L' := Language.strictOrder)
    Function.surjective_id (definableRel₂_eq Set.univ) (fun f ↦ Empty.elim f)
    (fun r ↦ by cases r; exact hT) hS
end Helpers

/-! ### 2. Uniform Bound on Chains in Incomparable Sets -/

section BoundedChains
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Suppose `(M, L)` is a minimal structure and `P` is an `M`-definable preorder on `M` whose
strict part has an infinite chain. Then there exists `B : ℕ` depending only on `M` and `P` such
that for every strict order `R` interpreting `(ℕ, <)`, for cofinitely many `a : M` every `R`-chain
`C ⊆ incompSet P a` is finite and satisfies `C.ncard ≤ B`. -/
theorem exists_uniform_bound_chains_incompSet (hmin : L.IsMinimal M) {P : M → M → Prop}
    [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) :
    ∃ B : ℕ, ∀ {R : M → M → Prop}, OrderInterprets L M R ℕ →
      {a : M | ∀ C ⊆ incompSet P a, IsChain R C → C.Finite ∧ C.ncard ≤ B}ᶜ.Finite := by
  classical
  by_cases hint : InterpretsOmega L M
  · obtain ⟨R₀, hR₀⟩ := hint
    let _ : IsStrictOrder M R₀ := hR₀.isStrictOrder
    let F : Set M := incompPart (RelStrictPart P)
    have hF : F.Finite := finite_incompPart_of_infinite_chain hmin hP.relStrictPart hchain
    let Q : M → M → Prop := fun x y ↦ x ∈ F ∨ (y ∉ F ∧ P x y)
    have hQ_def : DefinableRel₂ (Set.univ : Set M) L Q :=
      (definableRel₂_mem_left (definable₁_of_finite hF)).or
        ((definableRel₂_mem_right (definable₁_of_finite hF)).not.and hP)
    have hIncP_fin : ∀ {x : M}, x ∉ F → (incompSet P x).Finite := fun {x} hxF ↦
      ((hmin.2 _ (hP.relStrictPart.incompSet (mem_univ x))).resolve_right hxF).subset
        fun _ hy ↦ relIncomp_relStrictPart_iff.mpr (Or.inl hy)
    have hIncQ_sub : ∀ {x : M}, x ∉ F → incompSet Q x ⊆ incompSet P x := fun {x} hxF y hy ↦
      let ⟨hnyx, hnxy⟩ := relIncomp_iff.mp hy
      relIncomp_iff.mpr ⟨fun hPyx ↦ hnyx (Or.inr ⟨hxF, hPyx⟩),
        fun hPxy ↦ hnxy (Or.inr ⟨fun hyF ↦ hnyx (Or.inl hyF), hPxy⟩)⟩
    have hIncP_sub_Q : ∀ {x : M}, x ∉ F → incompSet P x ⊆ incompSet Q x ∪ F :=
      fun {x} hxF y hy ↦ if hyF : y ∈ F then Or.inr hyF else
        let ⟨hnyx, hnxy⟩ := relIncomp_iff.mp hy
        Or.inl (relIncomp_iff.mpr
          ⟨fun h ↦ h.elim hyF fun h₂ ↦ hnyx h₂.2, fun h ↦ h.elim hxF fun h₂ ↦ hnxy h₂.2⟩)
    have hIncQ_fin : ∀ x : M, (incompSet Q x).Finite := fun x ↦
      if hxF : x ∈ F then Set.finite_empty.subset fun _ hy ↦ (relIncomp_iff.mp hy).2 (Or.inl hxF)
      else (hIncP_fin hxF).subset (hIncQ_sub hxF)
    let π : M → ℕ := hR₀.levelMap
    let candSet : ℕ → Set ℕ := fun n ↦ insert n (π '' ⋃ x ∈ hR₀.levelSet n, incompSet Q x)
    have hcand_fin : ∀ n : ℕ, (candSet n).Finite := fun n ↦
      (((hR₀.finite_levelSet hmin n).biUnion fun x _ ↦ hIncQ_fin x).image π).insert n
    let f : ℕ → ℕ := fun n ↦
      (hcand_fin n).toFinset.max' ⟨n, (hcand_fin n).mem_toFinset.mpr (mem_insert n _)⟩
    have hf_le : ∀ n : ℕ, n ≤ f n := fun n ↦
      Finset.le_max' _ n ((hcand_fin n).mem_toFinset.mpr (mem_insert n _))
    have hf_bound : ∀ x y : M, y ∈ incompSet Q x → π y ≤ f (π x) := fun x y hy ↦
      Finset.le_max' _ (π y) ((hcand_fin (π x)).mem_toFinset.mpr
        (mem_insert_of_mem _ ⟨y, mem_biUnion rfl hy, rfl⟩))
    have hf_mem : ∀ n : ℕ, f n ∈ candSet n := fun n ↦
      (hcand_fin n).mem_toFinset.mp (Finset.max'_mem _ _)
    have hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y) :=
      (funext₂ fun _ _ ↦ propext hR₀.levelMap_eq_iff) ▸ hR₀.definableRel₂.relIncomp
    have hlt_π : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x < π y) :=
      (funext₂ fun _ _ ↦ propext hR₀.levelMap_lt_iff) ▸ hR₀.definableRel₂
    have hle_π : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x ≤ π y) :=
      (show (fun x y : M ↦ π x ≤ π y) = fun x y ↦ ¬ π y < π x by ext; omega) ▸ hlt_π.swap.not
    have hgraph_def : DefinableRel₂ (Set.univ : Set M) L (fun a b ↦ f (π a) = π b) := by
      have hS₁ : (Set.univ : Set M).Definable L
          {w : Fin 4 → M | ¬ (π (w 2) = π (w 0) ∧ RelIncomp Q (w 3) (w 2) ∧ π (w 3) = π (w 1))} :=
        ((hker.preimage_comp ![2, 0]).inter
          ((hQ_def.relIncomp.preimage_comp ![3, 2]).inter (hker.preimage_comp ![3, 1]))).compl
      have hS₂ : (Set.univ : Set M).Definable L
          {w : Fin 4 → M | ¬ (π (w 2) = π (w 0) ∧ RelIncomp Q (w 3) (w 2) ∧ π (w 1) < π (w 3))} :=
        ((hker.preimage_comp ![2, 0]).inter
          ((hQ_def.relIncomp.preimage_comp ![3, 2]).inter (hlt_π.preimage_comp ![1, 3]))).compl
      convert (hker.or (definableRel₂_forall_fin4 hS₁).not).and
        (hle_π.and (definableRel₂_forall_fin4 hS₂)) using 1
      ext a b
      simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        not_forall, not_not]
      constructor
      · intro hfab
        refine ⟨?_, hfab ▸ hf_le (π a), fun x y ⟨hxa, hyx, hlt⟩ ↦ ?_⟩
        · rcases hf_mem (π a) with heq | ⟨y, hy, hyf⟩
          · exact Or.inl (heq.symm.trans hfab)
          · obtain ⟨x, hxa, hyx⟩ := mem_iUnion₂.mp hy
            exact Or.inr ⟨x, y, hxa, hyx, hyf.trans hfab⟩
        · have := hxa ▸ hf_bound x y hyx; omega
      · rintro ⟨hc, hab, hno⟩
        have hble : π b ≤ f (π a) := hc.elim (fun heq ↦ heq ▸ hf_le (π a))
          fun ⟨x, y, hxa, hyx, hyb⟩ ↦ hyb ▸ hxa ▸ hf_bound x y hyx
        have hfle : f (π a) ≤ π b := by
          rcases hf_mem (π a) with heq | ⟨y, hy, hyf⟩
          · omega
          · obtain ⟨x, hxa, hyx⟩ := mem_iUnion₂.mp hy
            by_contra hgt; exact hno x y ⟨hxa, hyx, by omega⟩
        omega
    have hminN : @Language.IsMinimal natOrderFunLang ℕ (natOrderFunStructure f) :=
      @isMinimal_of_dimOneInterprets L M _ natOrderFunLang ℕ (natOrderFunStructure f) hmin
        inferInstance
        (dimOneInterprets_natOrderFun_of_surjective hR₀.surjective_levelMap hker hlt_π hgraph_def)
    obtain ⟨k, n₀, hk⟩ := (isMinimal_natOrderFun_iff_eventually_add_const hf_le).mp hminN
    let D : Set M := ⋃ m ∈ Finset.range n₀, hR₀.levelSet m
    have hD_fin : D.Finite :=
      (Finset.finite_toSet (Finset.range n₀)).biUnion fun m _ ↦ hR₀.finite_levelSet hmin m
    have hmem_D : ∀ y : M, y ∈ D ↔ π y < n₀ := fun y ↦ by simp [D, π, Finset.mem_range]
    let E₀ : Set M := F ∪ D ∪ ⋃ y ∈ D, incompSet Q y
    have hE₀_fin : E₀.Finite := (hF.union hD_fin).union (hD_fin.biUnion fun y _ ↦ hIncQ_fin y)
    have hQ_chain_bound : ∀ {x : M}, x ∉ E₀ →
        ∀ K ⊆ incompSet Q x, IsChain R₀ K → K.ncard ≤ 2 * k + 1 := by
      intro x hxE₀ K hKsub hKchain
      have hπx : n₀ ≤ π x := Nat.le_of_not_lt (mt (hmem_D x).mpr fun h ↦ hxE₀ (Or.inl (Or.inr h)))
      have hK_fin : K.Finite := (hIncQ_fin x).subset hKsub
      have hlev_bounds : ∀ y ∈ K, π x ≤ π y + k ∧ π y ≤ π x + k := fun y hyK ↦ by
        have hyQ : y ∈ incompSet Q x := hKsub hyK
        have hπy : n₀ ≤ π y := Nat.le_of_not_lt (mt (hmem_D y).mpr fun hyD ↦
          hxE₀ (Or.inr (mem_biUnion hyD (relIncomp_symm hyQ))))
        exact ⟨hk (π y) hπy ▸ hf_bound y x (relIncomp_symm hyQ), hk (π x) hπx ▸ hf_bound x y hyQ⟩
      let g : M → ℕ := fun y ↦ π y - (π x - k)
      have hginj : Set.InjOn g K := fun u hu w hw huw ↦ by
        by_contra hne
        have : π u ≠ π w :=
          (hKchain hu hw hne).elim (fun h ↦ Nat.ne_of_lt (hR₀.levelMap_lt_iff.mpr h))
            (fun h ↦ Nat.ne_of_gt (hR₀.levelMap_lt_iff.mpr h))
        have := hlev_bounds u hu; have := hlev_bounds w hw; dsimp only [g] at huw; omega
      have hg_sub : hK_fin.toFinset.image g ⊆ Finset.range (2 * k + 1) := fun m hm ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
        have := hlev_bounds y (hK_fin.mem_toFinset.mp hy)
        exact Finset.mem_range.mpr (by dsimp only [g]; omega)
      calc K.ncard
          = hK_fin.toFinset.card := by simpa using Set.ncard_coe_finset hK_fin.toFinset
        _ = (hK_fin.toFinset.image g).card :=
            (Finset.card_image_of_injOn (by simpa using hginj)).symm
        _ ≤ (Finset.range (2 * k + 1)).card := Finset.card_le_card hg_sub
        _ = 2 * k + 1 := Finset.card_range _
    refine ⟨2 * k + 1 + F.ncard, fun {R} hR ↦ ?_⟩
    obtain ⟨C₀, hC₀, hagree⟩ := almostEqual_of_orderInterprets_nat hmin hR₀ hR
    refine ((hE₀_fin.union hC₀).union (hC₀.biUnion fun z _ ↦ hIncQ_fin z)).subset fun a ha ↦ ?_
    by_contra haBad; refine ha fun C hCsub hCchain ↦ ?_
    have haE₀ : a ∉ E₀ := fun h ↦ haBad (Or.inl (Or.inl h))
    have haF : a ∉ F := fun h ↦ haE₀ (Or.inl (Or.inl h))
    have hC_fin : C.Finite := (hIncP_fin haF).subset hCsub
    have hQC₀ : incompSet Q a ⊆ C₀ := fun y hy ↦
      Classical.byContradiction fun hyC₀ ↦ haBad (Or.inr (mem_biUnion hyC₀ (relIncomp_symm hy)))
    let K : Set M := C ∩ incompSet Q a
    have hK_le : K.ncard ≤ 2 * k + 1 := hQ_chain_bound haE₀ K Set.inter_subset_right
      fun u hu w hw hne ↦ (hCchain hu.1 hw.1 hne).imp
        (fun h ↦ (hagree u (hQC₀ hu.2) w (hQC₀ hw.2)).mpr h)
        (fun h ↦ (hagree w (hQC₀ hw.2) u (hQC₀ hu.2)).mpr h)
    have hC_sub_KF : C ⊆ K ∪ F := fun y hy ↦
      (hIncP_sub_Q haF (hCsub hy)).elim (fun hyQ ↦ Or.inl ⟨hy, hyQ⟩) Or.inr
    exact ⟨hC_fin, (Set.ncard_le_ncard hC_sub_KF ((hC_fin.subset Set.inter_subset_left).union hF)
      |>.trans (Set.ncard_union_le K F)).trans (Nat.add_le_add_right hK_le F.ncard)⟩
  · exact ⟨0, fun {R} hR ↦ (hint ⟨R, hR⟩).elim⟩

/-- `Finset` formulation of `exists_uniform_bound_chains_incompSet`: there exists `B : ℕ`
depending only on `M` and `P` such that for every `R` interpreting `(ℕ, <)`, for cofinitely many
`a : M`, every finite `R`-chain `C : Finset M` in `incompSet P a` has `C.card ≤ B`. -/
theorem exists_uniform_bound_finset_chains_incompSet (hmin : L.IsMinimal M) {P : M → M → Prop}
    [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) :
    ∃ B : ℕ, ∀ {R : M → M → Prop}, OrderInterprets L M R ℕ →
      {a : M | ∀ C : Finset M, (C : Set M) ⊆ incompSet P a →
        IsChain R (C : Set M) → C.card ≤ B}ᶜ.Finite := by
  obtain ⟨B, hB⟩ := exists_uniform_bound_chains_incompSet hmin hP hchain
  exact ⟨B, fun hR ↦ (hB hR).subset fun a ha h ↦ ha fun C hCsub hCchain ↦
    Set.ncard_coe_finset C ▸ (h (C : Set M) hCsub hCchain).2⟩

/-- Single-order projection of `exists_uniform_bound_chains_incompSet`: if `R` interprets `(ℕ, <)`
and `P` is an `M`-definable preorder with infinite chains on a minimal structure `M`, then there
exists `B : ℕ` bounding the size of `R`-chains in `incompSet P a` for cofinitely many `a : M`. -/
theorem exists_bound_chains_incompSet (hmin : L.IsMinimal M) {R P : M → M → Prop}
    (hR : OrderInterprets L M R ℕ) [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) :
    ∃ B : ℕ, {a : M | ∀ C ⊆ incompSet P a, IsChain R C → C.Finite ∧ C.ncard ≤ B}ᶜ.Finite :=
  let ⟨B, hB⟩ := exists_uniform_bound_chains_incompSet hmin hP hchain; ⟨B, hB hR⟩
end BoundedChains

/-! ### 3. Stabilization Characterization of Interpreting `(ℕ, <)` -/

section StabilizationCharacterization
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma chain_bound_step_of_cofinite_ext {R' S : M → M → Prop} [IsStrictOrder M R']
    [IsPreorder M S] (hfinS : ∀ z : M, (incompSet S z).Finite) {C : Set M} (hCc : Cᶜ.Finite)
    (hext : ∀ a ∈ C, ∀ b ∈ C, RelStrictPart S a b → R' a b) :
    ∃ C' : Set M, C'ᶜ.Finite ∧ ∀ x ∈ C', ∀ m : ℕ,
      (∀ L₀ ⊆ incompSet S x, IsChain R' L₀ → L₀.ncard ≤ m + 1) →
      ∀ K ⊆ incompSet (preorderPlus S) x, IsChain R' K → K.ncard ≤ m := by
  classical
  let C' : Set M := C \ ⋃ z ∈ Cᶜ, incompSet S z
  have hC'c : C'ᶜ.Finite := by
    have heq : C'ᶜ = Cᶜ ∪ ⋃ z ∈ Cᶜ, incompSet S z := by ext x; simp [C']; tauto
    exact heq ▸ hCc.union (hCc.biUnion fun z _ ↦ hfinS z)
  refine ⟨C', hC'c, fun x hxC' m hbd K hKsub hKchain ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty K with rfl | hKne
  · simp
  · have hInc_sub_C : incompSet S x ⊆ C := fun y hy ↦
      Classical.byContradiction fun hyC ↦ hxC'.2 (mem_biUnion hyC (relIncomp_symm hy))
    have hKS : K ⊆ incompSet S x := hKsub.trans (incompSet_preorderPlus_subset x)
    have hKfin : K.Finite := (hfinS x).subset hKS
    obtain ⟨w, hwK, hwmax⟩ := finite_exists_maximal (R := R') hKfin hKne
    have hw_not_max : ∃ z ∈ incompSet S x, R' w z := by
      by_contra hno; push Not at hno
      have hw_Smax : incompMax S x w := ⟨relIncomp_symm (hKS hwK), fun ⟨z, hxz, hwz⟩ ↦
        hno z (relIncomp_symm hxz) (hext w (hInc_sub_C (hKS hwK)) z
          (hInc_sub_C (relIncomp_symm hxz)) hwz)⟩
      exact (relIncomp_iff.mp (hKsub hwK)).2 (preorderPlus_iff_or_incompMax.mpr (Or.inr hw_Smax))
    obtain ⟨z, hzS, hwz⟩ := hw_not_max
    have hz_notK : z ∉ K := fun hzK ↦ hwmax z hzK hwz
    have hyz_all : ∀ y ∈ K, R' y z := fun y hyK ↦
      if hyw : y = w then hyw ▸ hwz
      else _root_.trans ((hKchain hyK hwK hyw).resolve_right (hwmax y hyK)) hwz
    have hins_chain : IsChain R' (insert z K) := fun u hu v hv hne ↦ by
      rcases mem_insert_iff.mp hu with rfl | huK <;> rcases mem_insert_iff.mp hv with rfl | hvK
      exacts [(hne rfl).elim, Or.inr (hyz_all v hvK), Or.inl (hyz_all u huK), hKchain huK hvK hne]
    have hcard := hbd (insert z K) (Set.insert_subset hzS hKS) hins_chain
    rw [Set.ncard_insert_of_notMem hz_notK hKfin] at hcard; omega

private lemma chain_bound_step_preorderPlus (hmin : L.IsMinimal M) {R S : M → M → Prop}
    (hR : OrderInterprets L M R ℕ) [IsPreorder M S] (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hchainS : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart S) C)
    (hfinS : ∀ z : M, (incompSet S z).Finite) :
    ∃ C' : Set M, C'ᶜ.Finite ∧ ∀ x ∈ C', ∀ m : ℕ,
      (∀ L₀ ⊆ incompSet S x, IsChain R L₀ → L₀.ncard ≤ m + 1) →
      ∀ K ⊆ incompSet (preorderPlus S) x, IsChain R K → K.ncard ≤ m := by
  let _ : IsStrictOrder M R := hR.isStrictOrder
  rcases type_fixed_of_isTypeOm hmin hR.definableRel₂ hS.relStrictPart hchainS
    (hR.isTypeOm hmin) with hOmS | hmOS
  · obtain ⟨C, hCc, hext⟩ := omega_extends_cofinite hmin hS.relStrictPart hOmS hR
    exact chain_bound_step_of_cofinite_ext hfinS hCc hext
  · let _ : IsStrictOrder M (_root_.flip (RelStrictPart S)) :=
      isStrictOrder_flip (RelStrictPart S)
    let _ : IsStrictOrder M (_root_.flip R) := isStrictOrder_flip R
    obtain ⟨C, hCc, hext⟩ :=
      omega_extends_cofinite hmin hS.relStrictPart.swap (isTypeOm_flip_iff.mpr hmOS) hR
    obtain ⟨C', hC'c, hstep⟩ := chain_bound_step_of_cofinite_ext (R' := _root_.flip R) hfinS hCc
      fun a ha b hb hab ↦ hext b hb a ha hab
    exact ⟨C', hC'c, fun x hx m hbd K hK hKc ↦
      hstep x hx m (fun L₀ hL₀ hLc ↦ hbd L₀ hL₀ hLc.symm) K hK hKc.symm⟩

/-- If a minimal structure `(M, L)` interprets `(ℕ, <)`, then for every `M`-definable preorder `P`
whose strict part has an infinite chain, `preorderIter P` stabilizes after finitely many steps. -/
theorem exists_stabilizes_preorderIter_of_interpretsOmega (hmin : L.IsMinimal M)
    {P : M → M → Prop} [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C)
    (hint : InterpretsOmega L M) :
    ∃ i : ℕ, preorderIter P (i + 1) = preorderIter P i := by
  classical
  obtain ⟨R, hR⟩ := hint
  let I : ℕ → Set M := fun i ↦ incompPart (RelStrictPart (preorderIter P i))
  have hI0 : (I 0).Finite := finite_incompPart_of_infinite_chain hmin hP.relStrictPart hchain
  rcases hchain with ⟨C₀, hC₀inf, hC₀⟩
  have hchain_i : ∀ i : ℕ,
      ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart (preorderIter P i)) C :=
    fun i ↦ ⟨C₀, hC₀inf, isChain_relStrictPart_preorderIter hC₀ i⟩
  have hI_anti : ∀ i : ℕ, I (i + 1) ⊆ I i := fun _ ↦ incompPart_preorderPlus_subset
  obtain ⟨t, -, hIt_eq⟩ := exists_eq_succ_of_antitone_finite hI0 hI_anti
  have hIt_empty : I t = ∅ := by
    by_contra hne
    have hIt_fin : (I t).Finite :=
      hI0.subset (Nat.rec Subset.rfl (fun k ih ↦ (hI_anti k).trans ih) t)
    obtain ⟨b, hb, hbmax⟩ := finite_exists_maximal (R := RelStrictPart (preorderIter P t)) hIt_fin
      (Set.nonempty_iff_ne_empty.mpr hne)
    have hnot : b ∉ I (t + 1) := notMem_incompPart_preorderPlus_of_maximal_incompPart hmin
      (definableRel₂_preorderIter hP t) (hchain_i t) hb hbmax
    exact hnot (hIt_eq.symm ▸ hb)
  have hI_empty_ge : ∀ d : ℕ, I (t + d) = ∅ := fun d ↦
    Nat.rec hIt_empty (fun k ih ↦ Set.subset_empty_iff.mp (ih ▸ hI_anti (t + k))) d
  have hfin_ge : ∀ d : ℕ, ∀ z : M, (incompSet (preorderIter P (t + d)) z).Finite := fun d z ↦ by
    have hz_notI : z ∉ I (t + d) := by simp [hI_empty_ge d]
    exact ((hmin.2 _ ((definableRel₂_preorderIter hP (t + d)).relStrictPart.incompSet
      (mem_univ z))).resolve_right hz_notI).subset fun _ hy ↦
        relIncomp_relStrictPart_iff.mpr (Or.inl hy)
  obtain ⟨B, hB_cfin⟩ :=
    exists_bound_chains_incompSet hmin hR (definableRel₂_preorderIter hP t) (hchain_i t)
  have hdrop : ∀ d ≤ B, {x : M | ∀ K ⊆ incompSet (preorderIter P (t + d)) x,
      IsChain R K → K.ncard ≤ B - d}ᶜ.Finite := by
    intro d hd; induction d with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero]
      exact hB_cfin.subset fun x hx h ↦ hx fun K hK hKc ↦ (h K hK hKc).2
    | succ d ih =>
      obtain ⟨C', hC'c, hstep⟩ := chain_bound_step_preorderPlus hmin hR
        (definableRel₂_preorderIter hP (t + d)) (hchain_i (t + d)) (hfin_ge d)
      refine ((ih (by omega)).union hC'c).subset fun x hx ↦ ?_
      by_contra hnot_mem
      rw [mem_union, mem_compl_iff, mem_compl_iff, not_or, not_not, not_not] at hnot_mem
      refine hx fun K hK hKc ↦ ?_
      have heq_sub : B - d = (B - (d + 1)) + 1 := by omega
      exact hstep x hnot_mem.2 (B - (d + 1)) (heq_sub ▸ hnot_mem.1) K hK hKc
  let F_rem : Set M := {x : M | (incompSet (preorderIter P (t + B)) x).Nonempty}
  have hFrem_fin : F_rem.Finite := (hdrop B le_rfl).subset fun x ⟨y, hy⟩ hx0 ↦ by
    have hsc : IsChain R ({y} : Set M) := fun _ hu _ hv hne ↦
      (hne ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm)).elim
    have h1 := hx0 {y} (Set.singleton_subset_iff.mpr hy) hsc
    rw [Set.ncard_singleton] at h1; omega
  let Q₀ : M → M → Prop := preorderIter P (t + B)
  let U : ℕ → Set (M × M) := fun j ↦ {p : M × M | RelIncomp (preorderIter Q₀ j) p.1 p.2}
  have hU0_fin : (U 0).Finite :=
    (hFrem_fin.prod hFrem_fin).subset fun p hp ↦ ⟨⟨p.2, relIncomp_symm hp⟩, ⟨p.1, hp⟩⟩
  obtain ⟨j, -, hUj_eq⟩ := exists_eq_succ_of_antitone_finite hU0_fin
    fun _ p hp ↦ incompSet_preorderPlus_subset p.2 hp
  refine ⟨t + B + j, ?_⟩
  rw [show t + B + j + 1 = (t + B) + (j + 1) by omega, preorderIter_add P (t + B) (j + 1),
    preorderIter_add P (t + B) j]
  ext x y
  refine ⟨fun hplus ↦ (preorderPlus_iff_or_incompMax.mp hplus).elim id fun hmax ↦ ?_,
    le_preorderPlus⟩
  have hmem : (x, y) ∈ U j := hmax.1
  rw [← hUj_eq] at hmem
  exact ((relIncomp_iff.mp hmem).1 hplus).elim

/-- On a minimal structure equipped with an `M`-definable strict partial order `lt₀` of
`Type(ω)` or `Type(ω*)`, for any `M`-definable preorder `P` whose strict part has an infinite
chain, `preorderIter P` stabilizes iff `M` interprets `(ℕ, <)`. -/
theorem stabilizes_preorderIter_iff_interpretsOmega_of_isTypeOm_or_isTypemO
    (hmin : L.IsMinimal M) {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀) (htype : IsTypeOm lt₀ ∨ IsTypemO lt₀)
    {P : M → M → Prop} [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) :
    (∃ i : ℕ, preorderIter P (i + 1) = preorderIter P i) ↔ InterpretsOmega L M := by
  refine ⟨fun ⟨i, hstab⟩ ↦ ?_, exists_stabilizes_preorderIter_of_interpretsOmega hmin hP hchain⟩
  obtain ⟨C₀, hC₀inf, hC₀⟩ := hchain
  have hchain_i : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart (preorderIter P i)) C :=
    ⟨C₀, hC₀inf, isChain_relStrictPart_preorderIter hC₀ i⟩
  exact (interpretsOmega_iff_exists_linear_preorder_of_isTypeOm_or_isTypemO hmin hlt₀ htype).mpr
    ⟨preorderIter P i, definableRel₂_preorderIter hP i, inferInstance,
      total_of_eq_preorderPlus hmin (definableRel₂_preorderIter hP i) hchain_i hstab.symm,
      hchain_i⟩

/-- Suppose `(M, <, ...)` is a minimal `StrictOrderedStructure` whose ambient strict order `<` has
`Type(ω)`, and let `P` be an `M`-definable preorder with infinite chains. Then `preorderIter P`
stabilizes after finitely many steps if and only if `M` interprets `(ℕ, <)`. -/
theorem stabilizes_preorderIter_iff_interpretsOmega [Language.IsStrictOrdered L] [LT M]
    [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)] (hmin : L.IsMinimal M)
    (hOm : IsTypeOm ((· < ·) : M → M → Prop)) {P : M → M → Prop} [IsPreorder M P]
    (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) :
    (∃ i : ℕ, preorderIter P (i + 1) = preorderIter P i) ↔ InterpretsOmega L M :=
  stabilizes_preorderIter_iff_interpretsOmega_of_isTypeOm_or_isTypemO hmin
    (definableRel₂_lt Set.univ) (Or.inl hOm) hP hchain
end StabilizationCharacterization

/-! ### 4. Canonical Recovery and `<`-Definability of Interpreted Linear Orders -/

section CanonicalRecoveryAndDefinability
universe u v w w'

/-- The reflexive closure `fun x y ↦ R x y ∨ x = y` of a binary relation `R`. -/
@[expose]
def reflClosureRel {M : Type w} (R : M → M → Prop) (x y : M) : Prop := R x y ∨ x = y
/-- Definitional unfolding of `reflClosureRel`. -/
theorem reflClosureRel_def {M : Type w} (R : M → M → Prop) (x y : M) :
    reflClosureRel R x y = (R x y ∨ x = y) := rfl
/-- Propositional unfolding of `reflClosureRel`. -/
@[simp, grind =] theorem reflClosureRel_iff {M : Type w} {R : M → M → Prop} {x y : M} :
    reflClosureRel R x y ↔ R x y ∨ x = y := Iff.rfl

/-- When `R` is a strict partial order, `reflClosureRel R` is a preorder on `M`. -/
instance isPreorder_reflClosureRel {M : Type w} (R : M → M → Prop) [IsStrictOrder M R] :
    IsPreorder M (reflClosureRel R) where
  refl _ := Or.inr rfl
  trans _ _ _ hxy hyz := by
    rcases hxy with h₁ | rfl <;> rcases hyz with h₂ | rfl
    exacts [Or.inl (_root_.trans h₁ h₂), Or.inl h₁, Or.inl h₂, Or.inr rfl]

/-- For a strict partial order `R`, the strict part of `reflClosureRel R` is `R`. -/
@[simp] theorem relStrictPart_reflClosureRel {M : Type w} (R : M → M → Prop) [IsStrictOrder M R] :
    RelStrictPart (reflClosureRel R) = R := by
  ext x y; simp only [relStrictPart_iff, reflClosureRel_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim id fun heq ↦ (h₂ (Or.inr heq.symm)).elim,
    fun h ↦ ⟨Or.inl h, fun h' ↦ h'.elim (asymm h) fun heq ↦ irrefl_of R x (heq ▸ h)⟩⟩

/-- If `R` is `A`-definable in `L`, then `reflClosureRel R` is `A`-definable in `L`. -/
theorem definableRel₂_reflClosureRel {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R) :
    DefinableRel₂ A L (reflClosureRel R) := hR.or (definableRel₂_eq A)

private lemma equivalence_relIncomp_normalization_of_isTypeOm {M : Type w} {R : M → M → Prop}
    (hOm : IsTypeOm R) (heq : Equivalence (RelIncomp R)) :
    Equivalence (RelIncomp (normalization R)) := by
  classical
  have hiff : ∀ x y : M, RelIncomp (normalization R) x y ↔
      (x ∉ lowerPart R ∧ y ∉ lowerPart R) ∨
        (x ∈ lowerPart R ∧ y ∈ lowerPart R ∧ RelIncomp R x y) := fun x y ↦ by
    rw [relIncomp_iff, normalization_of_isTypeOm hOm]
    by_cases hx : x ∈ lowerPart R <;> by_cases hy : y ∈ lowerPart R <;>
      simp [hx, hy, relIncomp_iff]
  refine ⟨fun x ↦ (hiff x x).mpr
      (if hx : x ∈ lowerPart R then Or.inr ⟨hx, hx, heq.refl x⟩ else Or.inl ⟨hx, hx⟩),
    fun {x y} h ↦ (hiff y x).mpr (((hiff x y).mp h).imp (fun h₁ ↦ ⟨h₁.2, h₁.1⟩)
      (fun h₂ ↦ ⟨h₂.2.1, h₂.1, heq.symm h₂.2.2⟩)),
    fun {x y z} hxy hyz ↦ (hiff x z).mpr ?_⟩
  rcases (hiff x y).mp hxy with ⟨hx, hy⟩ | ⟨hx, hy, h₁⟩ <;>
    rcases (hiff y z).mp hyz with ⟨hy', hz⟩ | ⟨hy', hz, h₂⟩
  exacts [Or.inl ⟨hx, hz⟩, (hy hy').elim, (hy' hy).elim, Or.inr ⟨hx, hz, heq.trans h₁ h₂⟩]

/-- If `(M, L)` is a minimal structure with an `M`-definable strict order `lt₀` of `Type(ω)` and
`M` interprets `(ℕ, <)`, then iterating `preorderPlus` from `reflClosureRel lt₀` stabilizes at
some step `i`, and `normalization (RelStrictPart (preorderIter (reflClosureRel lt₀) i))` is an
`lt₀`-definable strict order interpreting `(ℕ, <)` and almost equal to every order interpreting
`(ℕ, <)`. -/
theorem normalization_relStrictPart_preorderIter_of_isTypeOm {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hmin : L.IsMinimal M) {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀) (hOm : IsTypeOm lt₀)
    (hint : InterpretsOmega L M) :
    ∃ i : ℕ,
      let R_i := RelStrictPart (preorderIter (reflClosureRel lt₀) i)
      preorderIter (reflClosureRel lt₀) (i + 1) = preorderIter (reflClosureRel lt₀) i ∧
      IsTypeOm R_i ∧ OrderInterprets L M (normalization R_i) ℕ ∧
      @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder (strictOrderStructureOfRel lt₀)
        (normalization R_i) ∧
      ∀ {R : M → M → Prop}, OrderInterprets L M R ℕ → AlmostEqual R (normalization R_i) := by
  have : Infinite M := hmin.1
  let P₀ : M → M → Prop := reflClosureRel lt₀
  have hchain₀ : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P₀) C :=
    (relStrictPart_reflClosureRel lt₀).symm ▸ exists_infinite_chain_of_isTypeOm hOm
  obtain ⟨i, hstab⟩ := exists_stabilizes_preorderIter_of_interpretsOmega hmin
    (definableRel₂_reflClosureRel hlt₀) hchain₀ hint
  let P_i : M → M → Prop := preorderIter P₀ i
  let R_i : M → M → Prop := RelStrictPart P_i
  obtain ⟨C₀, hC₀inf, hC₀⟩ := hchain₀
  have hPi_def : DefinableRel₂ (Set.univ : Set M) L P_i :=
    definableRel₂_preorderIter (definableRel₂_reflClosureRel hlt₀) i
  have htot : Std.Total P_i := total_of_eq_preorderPlus hmin hPi_def
    ⟨C₀, hC₀inf, isChain_relStrictPart_preorderIter hC₀ i⟩ hstab.symm
  have heq_Ri : Equivalence (RelIncomp R_i) := equivalence_relIncomp_relStrictPart_of_total P_i
  have hext : ∀ a x : M, lt₀ a x → R_i a x := fun a x hax ↦
    relStrictPart_preorderIter_mono (Nat.zero_le i)
      ((relStrictPart_reflClosureRel lt₀).symm ▸ hax)
  have hOm_Ri : IsTypeOm R_i :=
    hOm.subset fun a haRi ha_lt₀ ↦ haRi (ha_lt₀.subset fun x hxRi hax ↦ hxRi (hext a x hax))
  let S : M → M → Prop := normalization R_i
  have heq_S : Equivalence (RelIncomp S) :=
    equivalence_relIncomp_normalization_of_isTypeOm hOm_Ri heq_Ri
  have hOm_S : IsTypeOm S :=
    (almostEqual_normalization hmin hPi_def.relStrictPart).isTypeOm_iff.mp hOm_Ri
  have heq_plus : S = strictPlus S := by
    ext x y
    refine ⟨le_strictPlus, fun hplus ↦ Classical.byContradiction fun hnSxy ↦ ?_⟩
    have hinc : RelIncomp S x y :=
      relIncomp_iff.mpr ⟨hnSxy, fun hSyx ↦ asymm hplus (le_strictPlus hSyx)⟩
    exact (ssubset_iff_subset_ne.mp hplus).2
      (Set.ext fun z ↦ rel_congr_of_equivalence_relIncomp heq_S hinc (heq_S.refl z)).symm
  have hS_int : OrderInterprets L M S ℕ := orderInterprets_nat_of_isNormalized_eq_strictPlus hmin
    (definableRel₂_normalization hPi_def.relStrictPart) hOm_S
    (isNormalized_normalization hmin hPi_def.relStrictPart) heq_plus
  let _ : Language.strictOrder.Structure M := strictOrderStructureOfRel lt₀
  have hlt₀_self := definableRel₂_self_strictOrderStructureOfRel lt₀ Set.univ
  have hS_lt₀ : @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder
      (strictOrderStructureOfRel lt₀) S :=
    definableRel₂_normalization
      ((definableRel₂_preorderIter (definableRel₂_reflClosureRel hlt₀_self) i).relStrictPart)
  exact ⟨i, hstab, hOm_Ri, hS_int, hS_lt₀,
    fun hR ↦ almostEqual_of_orderInterprets_nat hmin hR hS_int⟩

/-- Ambient-`<` specialization of `normalization_relStrictPart_preorderIter_of_isTypeOm`. -/
theorem normalization_relStrictPart_preorderIter_interpretsOmega {L : Language.{u, v}}
    {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M] [L.StrictOrderedStructure M]
    [IsStrictOrder M (· < ·)] (hmin : L.IsMinimal M)
    (hOm : IsTypeOm ((· < ·) : M → M → Prop)) (hint : InterpretsOmega L M) :
    ∃ i : ℕ,
      let R_i := RelStrictPart (preorderIter (reflClosureRel ((· < ·) : M → M → Prop)) i)
      preorderIter (reflClosureRel ((· < ·) : M → M → Prop)) (i + 1) =
        preorderIter (reflClosureRel ((· < ·) : M → M → Prop)) i ∧
      IsTypeOm R_i ∧ OrderInterprets L M (normalization R_i) ℕ ∧
      @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M)
        (normalization R_i) ∧
      ∀ {R : M → M → Prop}, OrderInterprets L M R ℕ → AlmostEqual R (normalization R_i) :=
  normalization_relStrictPart_preorderIter_of_isTypeOm hmin (definableRel₂_lt Set.univ) hOm hint

private lemma definable_empty_of_orderInterprets_finite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hmin : L.IsMinimal M) {A : Type w'} [LinearOrder A] [Finite A]
    {R : M → M → Prop} (hR : OrderInterprets L M R A) :
    @DefinableRel₂ M (Set.univ : Set M) Language.empty emptyStructure R := by
  classical
  cases nonempty_fintype A
  let _ : Language.empty.Structure M := emptyStructure
  obtain ⟨hR_def, _, π, hsurj, hπ⟩ := orderInterprets_iff_exists_surjective.mp hR
  choose rep hrep using hsurj
  have hfiber_eq : ∀ a : A, {x : M | π x = a} = incompSet R (rep a) := fun a ↦ Set.ext fun x ↦ by
    simp only [mem_ofPred_eq, mem_incompSet_iff, relIncomp_iff, hπ, hrep]
    exact ⟨fun h ↦ ⟨h ▸ lt_irrefl a, h ▸ lt_irrefl a⟩,
      fun ⟨h₁, h₂⟩ ↦ le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)⟩
  have hfiber_empty : ∀ a : A,
      @Set.Definable₁ M (Set.univ : Set M) Language.empty emptyStructure {x : M | π x = a} :=
    fun a ↦ (hmin.2 _ (hfiber_eq a ▸ hR_def.incompSet (mem_univ (rep a)))).elim
      (@definable₁_of_finite M Language.empty emptyStructure _)
      (@definable₁_of_compl_finite M Language.empty emptyStructure _)
  let pairs : Finset (A × A) := Finset.univ.filter fun p : A × A ↦ p.1 < p.2
  have hunion := Set.definable_biUnion_finset (fun p : A × A ↦
    (@definableRel₂_mem_left Language.empty M emptyStructure _ (hfiber_empty p.1)).and
      (@definableRel₂_mem_right Language.empty M emptyStructure _ (hfiber_empty p.2))) pairs
  rw [definableRel₂_iff_definable]
  refine (congr_arg (Set.Definable Set.univ Language.empty) (Set.ext fun v ↦ ?_)).mpr hunion
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop, pairs, Finset.mem_filter, Finset.mem_univ,
    true_and, hπ]
  exact ⟨fun h ↦ ⟨(π (v 0), π (v 1)), h, rfl, rfl⟩, fun ⟨⟨_, _⟩, hab, h₀, h₁⟩ ↦ h₀ ▸ h₁ ▸ hab⟩

private lemma definable_in_lt_of_orderInterprets_isTypeOm {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hmin : L.IsMinimal M) {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀) (hOm : IsTypeOm lt₀)
    {A : Type w'} [LinearOrder A] {R : M → M → Prop} (hR : OrderInterprets L M R A) :
    @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder
      (strictOrderStructureOfRel lt₀) R := by
  classical
  have : Infinite M := hmin.1
  by_cases hinfA : Infinite A
  · let instStrA : Language.strictOrder.Structure A := strictOrderStructure A
    obtain ⟨_, _, π, hsurj, hπ⟩ := orderInterprets_iff_exists_surjective.mp hR
    have hminA : @Language.IsMinimal Language.strictOrder A instStrA :=
      @isMinimal_of_dimOneInterprets L M _ Language.strictOrder A instStrA hmin hinfA
        ((dimOneInterprets_strictOrder_iff A).mpr ⟨R, hR⟩)
    obtain ⟨R', hR'₁, hR'₂, hcases⟩ := infinite_minimal_linearOrder_interdefinable hminA
    have hker_π : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y) := by
      have heq : (fun x y : M ↦ π x = π y) = RelIncomp R := by
        ext x y; simp only [relIncomp_iff, hπ]
        exact ⟨fun h ↦ ⟨h ▸ lt_irrefl _, h ▸ lt_irrefl _⟩,
          fun ⟨h₁, h₂⟩ ↦ le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)⟩
      exact heq ▸ hR.definableRel₂.relIncomp
    have hrel_π : ∀ {m : ℕ} (r : Language.strictOrder.Relations m),
        (Set.univ : Set M).Definable L
          {x : Fin m → M | @Structure.RelMap Language.strictOrder A instStrA m r (π ∘ x)} := by
      intro m r; cases r
      have heq : {x : Fin 2 → M | π (x 0) < π (x 1)} = {x : Fin 2 → M | R (x 0) (x 1)} :=
        Set.ext fun x ↦ (hπ (x 0) (x 1)).symm
      exact heq ▸ hR.definableRel₂
    let T : M → M → Prop := fun x y ↦ R' (π x) (π y)
    have hT_def : DefinableRel₂ (Set.univ : Set M) L T :=
      DimOneInterprets.definable_preimage hsurj hker_π (fun f ↦ Empty.elim f) hrel_π hR'₁
    rcases hcases with h₁ | h₂
    · obtain ⟨e⟩ := h₁
      have hT_so : IsStrictOrder M T :=
        { irrefl := fun x hx ↦ Nat.lt_irrefl (e (π x)) (e.map_rel_iff.mpr hx)
          trans := fun _ _ _ ha hb ↦
            e.map_rel_iff.mp (lt_trans (e.map_rel_iff.mpr ha) (e.map_rel_iff.mpr hb)) }
      have hT_int : OrderInterprets L M T ℕ := orderInterprets_iff_exists_surjective.mpr
        ⟨hT_def, hT_so, e ∘ π, e.surjective.comp hsurj, fun _ _ ↦ e.map_rel_iff.symm⟩
      obtain ⟨i, -, -, hS_int, hS_lt₀, hae_fn⟩ :=
        normalization_relStrictPart_preorderIter_of_isTypeOm hmin hlt₀ hOm ⟨T, hT_int⟩
      have hT_lt₀ := @definableRel₂_trans_strictOrder Language.strictOrder M
        (strictOrderStructureOfRel lt₀) _ T hS_lt₀
        (definableRel₂_strictOrder_of_almostEqual hmin hS_int.definableRel₂ hT_def
          (hae_fn hT_int).symm)
      let instT : Language.strictOrder.Structure M := strictOrderStructureOfRel T
      let instR' : Language.strictOrder.Structure A := strictOrderStructureOfRel R'
      have hT_self := definableRel₂_self_strictOrderStructureOfRel T Set.univ
      have hker_T : @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder instT
          (fun x y ↦ π x = π y) := by
        let _ := instT
        have heq_ker : (fun x y : M ↦ π x = π y) = RelIncomp T := by
          ext x y
          rw [relIncomp_iff, show T x y ↔ e (π x) < e (π y) from e.map_rel_iff.symm,
            show T y x ↔ e (π y) < e (π x) from e.map_rel_iff.symm, ← e.injective.eq_iff]; omega
        exact heq_ker ▸ hT_self.relIncomp
      have hR_in_T : @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder instT R :=
        (congr_arg (Set.Definable Set.univ Language.strictOrder)
          (Set.ext fun v ↦ hπ (v 0) (v 1))).mpr
          (@DimOneInterprets.definable_preimage Language.strictOrder M instT
            Language.strictOrder A instR' π hsurj hker_T (fun f ↦ Empty.elim f)
            (fun r ↦ by cases r; exact hT_self) 2 _ hR'₂)
      exact @definableRel₂_trans_strictOrder Language.strictOrder M
        (strictOrderStructureOfRel lt₀) T R hT_lt₀ hR_in_T
    · exfalso
      obtain ⟨e⟩ := h₂
      let _ : IsStrictOrder M T :=
        { irrefl := fun x hx ↦ lt_irrefl (e (π x)) (e.map_rel_iff.mpr hx)
          trans := fun _ _ _ ha hb ↦
            e.map_rel_iff.mp (lt_trans (e.map_rel_iff.mpr ha) (e.map_rel_iff.mpr hb)) }
      have hT_int : OrderInterprets L M T (ℕ ⊕ₗ ℕᵒᵈ) := orderInterprets_iff_exists_surjective.mpr
        ⟨hT_def, inferInstance, e ∘ π, e.surjective.comp hsurj, fun _ _ ↦ e.map_rel_iff.symm⟩
      exact not_isTypeOm_and_isTypeOmO hmin ⟨hOm,
        type_fixed_of_isTypeOmO hmin hT_def hlt₀ (exists_infinite_chain_of_isTypeOm hOm)
          (hT_int.isTypeOmO hmin)⟩
  · have : Finite A := not_infinite_iff_finite.mp hinfA
    exact @definable_of_definable_empty Language.strictOrder M (strictOrderStructureOfRel lt₀)
      _ _ _ (definable_empty_of_orderInterprets_finite hmin hR)

/-- On a minimal structure `(M, L)` equipped with an `M`-definable strict partial order `lt₀` of
`Type(ω)` or `Type(ω*)`, any `L`-definable strict order `R` interpreting a linear order `A` is
definable with parameters in `(M, lt₀)`. -/
theorem definable_in_lt_of_orderInterprets {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hmin : L.IsMinimal M) {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀) (htype : IsTypeOm lt₀ ∨ IsTypemO lt₀)
    {A : Type w'} [LinearOrder A] {R : M → M → Prop} (hR : OrderInterprets L M R A) :
    @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder
      (strictOrderStructureOfRel lt₀) R := by
  rcases htype with hOm | hmO
  · exact definable_in_lt_of_orderInterprets_isTypeOm hmin hlt₀ hOm hR
  · let _ : IsStrictOrder M (_root_.flip lt₀) := isStrictOrder_flip lt₀
    let _ : Language.strictOrder.Structure M := strictOrderStructureOfRel lt₀
    exact @definableRel₂_trans_strictOrder Language.strictOrder M (strictOrderStructureOfRel lt₀)
      (_root_.flip lt₀) R (definableRel₂_self_strictOrderStructureOfRel lt₀ Set.univ).swap
      (definable_in_lt_of_orderInterprets_isTypeOm hmin hlt₀.swap (isTypeOm_flip_iff.mpr hmO) hR)

/-- If `(M, <, ...)` is a minimal `StrictOrderedStructure` whose ambient strict order `<` has
`Type(ω)` or `Type(ω*)` and `R` is an `L`-definable strict order interpreting a linear order `A`,
then `R` is `<`-definable (`strictOrderStructure M`). -/
theorem definable_strictOrder_of_orderInterprets_of_isTypeOm_or_isTypemO {L : Language.{u, v}}
    {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M] [L.StrictOrderedStructure M]
    [IsStrictOrder M (· < ·)] (hmin : L.IsMinimal M)
    (htype : IsTypeOm ((· < ·) : M → M → Prop) ∨ IsTypemO ((· < ·) : M → M → Prop))
    {A : Type w'} [LinearOrder A] {R : M → M → Prop} (hR : OrderInterprets L M R A) :
    @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M) R :=
  definable_in_lt_of_orderInterprets hmin (definableRel₂_lt Set.univ) htype hR

/-- If `(M, <, ...)` is a minimal `StrictOrderedStructure` whose ambient strict order `<` has
`Type(ω)` and `R` is an `L`-definable strict order interpreting a linear order `A`, then `R` is
`<`-definable (`strictOrderStructure M`). -/
theorem definable_strictOrder_of_orderInterprets {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Language.IsStrictOrdered L] [LT M] [L.StrictOrderedStructure M]
    [IsStrictOrder M (· < ·)] (hmin : L.IsMinimal M)
    (hOm : IsTypeOm ((· < ·) : M → M → Prop))
    {A : Type w'} [LinearOrder A] {R : M → M → Prop} (hR : OrderInterprets L M R A) :
    @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M) R :=
  definable_strictOrder_of_orderInterprets_of_isTypeOm_or_isTypemO hmin (Or.inl hOm) hR
end CanonicalRecoveryAndDefinability

/-! ### 5. Coarsest Definable Equivalence Relation Up to Almost Equality -/

section CoarsestEquivalence
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- When `OrderInterprets L M R ℕ`, `RelIncomp R` has infinitely many equivalence classes. -/
theorem OrderInterprets.infinite_quotient_relIncomp {R : M → M → Prop}
    (hR : OrderInterprets L M R ℕ) :
    Infinite (Quotient (relIncompSetoid R hR.equivalence_relIncomp)) :=
  let ⟨iso⟩ := hR.2.choose_spec.choose_spec; Infinite.of_injective iso.symm iso.symm.injective
/-- Suppose `(M, L)` is minimal, `R` interprets `(ℕ, <)`, and `E` is an `M`-definable equivalence
relation on `M` with infinitely many classes. Then for cofinitely many `a : M`, the `E`-class of
`a` is contained in `incompSet R a`. -/
theorem eventually_equivClass_subset_incompSet (hmin : L.IsMinimal M) {R : M → M → Prop}
    (hR : OrderInterprets L M R ℕ) {E : Setoid M}
    (hE : DefinableRel₂ (Set.univ : Set M) L E.r) [Infinite (Quotient E)] :
    {a : M | {x : M | E.r x a} ⊆ incompSet R a}ᶜ.Finite := by
  let _ : IsStrictOrder M R := hR.isStrictOrder
  refine (finite_classes_and_eventually_isAntichain_of_infinite_quotient hmin hE
    hR.definableRel₂).2.subset fun a ha hanti ↦ ha fun x hxa ↦ ?_
  by_cases hne : x = a
  · exact hne ▸ self_mem_incompSet R a
  · exact relIncomp_iff.mpr ⟨hanti hxa (E.refl a) hne, hanti (E.refl a) hxa (Ne.symm hne)⟩

/-- Up to almost equality, `RelIncomp R` is the coarsest `M`-definable equivalence relation on a
minimal structure `M` with infinitely many classes whenever `R` interprets `(ℕ, <)`: `RelIncomp R`
is itself `M`-definable with infinitely many classes, and every `M`-definable equivalence relation
`E` with infinitely many classes refines `RelIncomp R` on a cofinite subset of `M` (hence is
almost equal to `RelIncomp R` whenever `RelIncomp R` also refines `E` on a cofinite subset). -/
theorem coarsest_equivalence_relIncomp_of_orderInterprets_nat (hmin : L.IsMinimal M)
    {R : M → M → Prop} (hR : OrderInterprets L M R ℕ) :
    DefinableRel₂ (Set.univ : Set M) L (RelIncomp R) ∧
      Infinite (Quotient (relIncompSetoid R hR.equivalence_relIncomp)) ∧
      ∀ (E : Setoid M), DefinableRel₂ (Set.univ : Set M) L E.r → Infinite (Quotient E) →
        {a : M | {x : M | E.r x a} ⊆ incompSet R a}ᶜ.Finite ∧
          (∃ C : Set M, Cᶜ.Finite ∧ ∀ x ∈ C, ∀ y ∈ C, E.r x y → RelIncomp R x y) ∧
          ((∃ C₁ : Set M, C₁ᶜ.Finite ∧ ∀ x ∈ C₁, ∀ y ∈ C₁, RelIncomp R x y → E.r x y) →
            AlmostEqual E.r (RelIncomp R)) := by
  refine ⟨hR.definableRel₂.relIncomp, hR.infinite_quotient_relIncomp, fun E hE hinf ↦ ?_⟩
  have hcfin := @eventually_equivClass_subset_incompSet L M _ hmin R hR E hE hinf
  refine ⟨hcfin, ⟨{a : M | {x : M | E.r x a} ⊆ incompSet R a}, hcfin,
      fun x _ y hy hxy ↦ hy hxy⟩, fun ⟨C₁, hC₁, href⟩ ↦ ?_⟩
  refine ⟨{a : M | {x : M | E.r x a} ⊆ incompSet R a} ∩ C₁, ?_,
    fun x hx y hy ↦ ⟨fun hxy ↦ hy.1 hxy, href x hx.2 y hy.2⟩⟩
  rw [compl_inter]; exact hcfin.union hC₁
end CoarsestEquivalence

end Papers.arxiv_2609_36313
