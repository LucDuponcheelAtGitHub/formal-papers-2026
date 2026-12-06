module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.FreeExtension
public import Papers.arxiv_2607_18852.LayerPosetZero

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Free Hilbert Algebras With and Without Zero (`arXiv:2607.18852v1`)

Formalization of the main free-algebra representation theorems for Hilbert algebras without and
with zero from Kowalski and Słomczyńska, *A generic construction of free algebras in varieties of
Hilbert algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `freeHiRepCarrier`, `freeHi_image_carrier`, `freeHiRepSubalgebra`, `thm_free_hilbert_alg`,
  `thm_free_hilbert_alg_apply`: representation of `FreeHi V n` (`V ⊆ varHi`, `n ≥ 1`) as the
  subalgebra `⋃ i : Fin n, 𝒫(S(x_i))` of `AcAlg (CmPoset hilbertLanguage (FreeHi V n))`
  (`thm:free-Hilbert-alg`).
- `freeHo_zero_equiv_twoHo`, `twoHoBooleanAlgebra`, `twoHoOrderIsoBool`,
  `twoHo_termEquiv_booleanAlgebra`, `freeHoZeroBooleanAlgebra`, `thm_free_hi0_alg_zero`:
  isomorphism `FreeHo V₀ 0 ≃ TwoHo` and explicit term-equivalence with the two-element Boolean
  algebra for nontrivial `V₀ ⊆ varHo`.
- `acHilbertZeroStr`, `depthLayer_one_eq_isMax`, `cmMapSSet_ho_zero`, `thm_transit_ho`,
  `freeHoRepCarrier`, `freeHo_image_carrier`, `freeHoRepSubalgebra`, `thm_free_hi0_alg`,
  `thm_free_hi0_alg_apply`:
  representation of `FreeHo V₀ n` (`V₀ ⊆ varHo`, `n ≥ 1`) as the subalgebra
  `(⋃ i : Fin n, 𝒫(S(x_i))) ∪ 𝒫(P_1(n))` of `AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))`
  (`thm:free-Hi0-alg`).
- `thm_baby_version`: specialization to `varHi` and `varHo` together with `|P_1(n)| = 2^n - 1`
  and `|P_1(n)| = 2^n` (`thm:baby-version`).

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`): Section 1 (`thm:baby-version`), Section 6.1 (`thm:free-Hilbert-alg`), and
Section 7 (`thm:free-Hi0-alg`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice)

/-! ### 1. Varieties of Hilbert Algebras (`thm:free-Hilbert-alg`) -/

section FreeHilbertAlg

private noncomputable def freeHiEmbedding (F : Type w) (sF : hilbertLanguage.Structure F)
    (instF : HilbertAlgebra F) (hsF : @hilbertStructure F instF = sF) :
    let _ := sF
    let _ := acHilbertStr (CmPoset hilbertLanguage F)
    @Embedding hilbertLanguage F (AcAlg (CmPoset hilbertLanguage F)) sF
      (acHilbertStr (CmPoset hilbertLanguage F)) :=
  let _ := sF
  let _ := acHilbertStr (CmPoset hilbertLanguage F)
  let f : F → AcAlg (CmPoset hilbertLanguage F) := fun a ↦
    ⟨⟨@cmMapSSet hilbertLanguage hilbertOneTerm F sF a,
      @cmPoset_isAntichain_cmMapSSet hilbertLanguage hilbertOneTerm F sF a⟩⟩
  have hspec : ∀ {s : hilbertLanguage.Structure F}, @hilbertStructure F instF = s →
      Function.Injective (fun a : F ↦
        (⟨⟨@cmMapSSet hilbertLanguage hilbertOneTerm F s a,
          @cmPoset_isAntichain_cmMapSSet hilbertLanguage hilbertOneTerm F s a⟩⟩ :
          AcAlg (@CmPoset hilbertLanguage F s))) ∧
      (∀ {m} (fn : hilbertLanguage.Functions m) (xs : Fin m → F),
        (⟨⟨@cmMapSSet hilbertLanguage hilbertOneTerm F s (@Structure.funMap _ _ s m fn xs),
          @cmPoset_isAntichain_cmMapSSet hilbertLanguage hilbertOneTerm F s _⟩⟩ :
          AcAlg (@CmPoset hilbertLanguage F s)) =
        @Structure.funMap _ _ (@acHilbertStr (@CmPoset hilbertLanguage F s) inferInstance) m fn
          fun i ↦ ⟨⟨@cmMapSSet hilbertLanguage hilbertOneTerm F s (xs i),
            @cmPoset_isAntichain_cmMapSSet hilbertLanguage hilbertOneTerm F s (xs i)⟩⟩) := by
    rintro s rfl
    let _ := hilbertStructure F
    let _ := acHilbertStr (CmPoset hilbertLanguage F)
    let g : F → AcAlg (CmPoset hilbertLanguage F) := fun a ↦
      ⟨⟨cmMapSSet hilbertLanguage hilbertOneTerm a,
        cmPoset_isAntichain_cmMapSSet hilbertOneTerm a⟩⟩
    have hg : ∀ a : F, g a = cmMapS F a := fun a ↦
      SetLike.coe_injective (coe_cmMapS a).symm
    refine ⟨fun a b hab ↦ cmMapS_injective F ((hg a).symm.trans (hab.trans (hg b))),
      fun {m} fn xs ↦ ?_⟩
    cases fn with
    | one =>
      change g ⊤ = ⊤
      rw [hg, cmMapS_top]
    | imp =>
      change g (xs 0 ⇨ xs 1) = g (xs 0) ⇨ g (xs 1)
      rw [hg, hg, hg, cmMapS_himp]
  ⟨⟨f, (hspec hsF).1⟩, fun {_} fn xs ↦ (hspec hsF).2 fn xs, fun r _ ↦ isEmptyElim r⟩

/-- Underlying carrier `⋃ i : Fin n, {C | (C : Set _) ⊆ S(x_i)}` in
`AcAlg (CmPoset hilbertLanguage (FreeHi V n))`. -/
def freeHiRepCarrier (V : Set (Bundled.{w} hilbertLanguage.Structure)) (n : ℕ) :
    Set (AcAlg (CmPoset hilbertLanguage (FreeHi V n))) :=
  ⋃ i : Fin n, {C : AcAlg (CmPoset hilbertLanguage (FreeHi V n)) |
    (C : Set _) ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) _
      (FreeAlgebra.iot V _ (ULift.up i))}

theorem freeHiRepCarrier_def (V : Set (Bundled.{w} hilbertLanguage.Structure)) (n : ℕ) :
    freeHiRepCarrier V n =
      ⋃ i : Fin n, {C : AcAlg (CmPoset hilbertLanguage (FreeHi V n)) |
        (C : Set _) ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) _
          (FreeAlgebra.iot V _ (ULift.up i))} := by
  rfl

@[simp] theorem mem_freeHiRepCarrier_iff {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    {C : AcAlg (CmPoset hilbertLanguage (FreeHi V n))} :
    C ∈ freeHiRepCarrier V n ↔
      ∃ i : Fin n, (C : Set _) ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) _
        (FreeAlgebra.iot V _ (ULift.up i)) := by
  simp only [freeHiRepCarrier_def, Set.mem_iUnion, Set.mem_ofPred_eq]

/-- For any equational variety `V ⊆ varHi` and `1 ≤ n`, the image of `FreeHi V n` under the
antichain representation map `a ↦ S(a)` equals `freeHiRepCarrier V n`. -/
theorem freeHi_image_carrier {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) :
    Set.range (fun x : FreeHi V n ↦
      (⟨⟨@cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) _ x,
        cmPoset_isAntichain_cmMapSSet hilbertOneTerm x⟩⟩ :
        AcAlg (CmPoset hilbertLanguage (FreeHi V n)))) = freeHiRepCarrier V n := by
  obtain ⟨instF, hsF⟩ := exists_hilbertStr (FreeAlgebra.instStructureFreeAlgebra V _)
    (mem_varHi_iff.mp (freeAlgebra_mem_varHi hV hVsub n))
  let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
  have _ : Finite (FreeHi V n) := finite_freeAlgebra_hi hV hVsub n
  let e := freeHiEmbedding (FreeHi V n) _ instF hsF
  change Set.range e = freeHiRepCarrier V n
  ext C; constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ Substructure.closure hilbertLanguage (Set.range (FreeAlgebra.iot V _)) :=
      (FreeAlgebra.closure_range_iot V _).symm ▸ Substructure.mem_top x
    refine Substructure.closure_induction (p := fun y ↦ e y ∈ freeHiRepCarrier V n) hx ?_ ?_
    · rintro _ ⟨⟨i⟩, rfl⟩
      exact mem_freeHiRepCarrier_iff.mpr ⟨i, Set.Subset.rfl⟩
    · intro m fn xs hxs; cases fn with
      | one =>
        change e (Structure.funMap (L := hilbertLanguage) HilbertOp.one xs) ∈ freeHiRepCarrier V n
        rw [mem_freeHiRepCarrier_iff]
        refine ⟨⟨0, hn⟩, fun μ hμ ↦ ?_⟩
        rw [e.map_fun HilbertOp.one xs] at hμ
        change μ ∈ ((⊤ : AcAlg (CmPoset hilbertLanguage (FreeHi V n))) : Set _) at hμ
        rw [AcAlg.coe_top] at hμ; exact hμ.elim
      | imp =>
        change e (Structure.funMap (L := hilbertLanguage) HilbertOp.imp xs) ∈ freeHiRepCarrier V n
        obtain ⟨i, hi⟩ := mem_freeHiRepCarrier_iff.mp (hxs 1)
        refine mem_freeHiRepCarrier_iff.mpr ⟨i, fun μ hμ ↦ hi ?_⟩
        rw [e.map_fun HilbertOp.imp xs] at hμ
        change μ ∈ e (xs 0) ⇨ e (xs 1) at hμ
        exact ((AcAlg.mem_himp_iff).mp hμ).1
  · intro hC
    obtain ⟨i, hi⟩ := mem_freeHiRepCarrier_iff.mp hC
    have htrans : ∀ {s : hilbertLanguage.Structure (FreeHi V n)},
        @hilbertStructure (FreeHi V n) instF = s →
        ∀ (a : FreeHi V n) (L : Set (@CmPoset hilbertLanguage (FreeHi V n) s)),
          L ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) s a →
          ∃ b : FreeHi V n, @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) s b = L := by
      rintro s rfl a L hL
      obtain ⟨b, hb⟩ := thm_transit_hi a (L := L) hL
      exact ⟨b, (coe_cmMapS b).symm.trans hb⟩
    obtain ⟨b, hb⟩ := htrans hsF (FreeAlgebra.iot V _ (ULift.up i)) C hi
    exact ⟨b, SetLike.coe_injective hb⟩

/-- The subalgebra `(⋃ i : Fin n, 𝒫(S(x_i)); →, ∅)` of
`AcAlg (CmPoset hilbertLanguage (FreeHi V n))` representing `FreeHi V n`. -/
noncomputable def freeHiRepSubalgebra {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    @Language.Substructure hilbertLanguage (AcAlg (CmPoset hilbertLanguage (FreeHi V n))) _ :=
  let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
  { carrier := freeHiRepCarrier V n
    fun_mem := fun {m} fn xs hxs ↦ by
      obtain ⟨instF, hsF⟩ := exists_hilbertStr (FreeAlgebra.instStructureFreeAlgebra V _)
        (mem_varHi_iff.mp (freeAlgebra_mem_varHi hV hVsub n))
      have himg := freeHi_image_carrier hV hVsub hn
      let e := freeHiEmbedding (FreeHi V n) _ instF hsF
      have hxs' : ∀ i : Fin m, xs i ∈ Set.range e := fun i ↦ himg ▸ hxs i
      choose ys hys using hxs'
      have hfun : Structure.funMap (L := hilbertLanguage) fn xs =
          e (Structure.funMap (L := hilbertLanguage) fn ys) := by
        rw [e.map_fun]; exact congrArg (Structure.funMap fn) (funext fun i ↦ (hys i).symm)
      rw [hfun]; exact himg ▸ Set.mem_range_self _ }

@[simp] theorem coe_freeHiRepSubalgebra {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    (freeHiRepSubalgebra hV hVsub hn : Set (AcAlg (CmPoset hilbertLanguage (FreeHi V n)))) =
      freeHiRepCarrier V n := by
  rfl

@[simp] theorem mem_freeHiRepSubalgebra_iff {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n)
    {C : AcAlg (CmPoset hilbertLanguage (FreeHi V n))} :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    C ∈ freeHiRepSubalgebra hV hVsub hn ↔
      ∃ i : Fin n, (C : Set _) ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) _
        (FreeAlgebra.iot V _ (ULift.up i)) := by
  exact mem_freeHiRepCarrier_iff

theorem coe_image_freeHiRepSubalgebra_eq_powerset
    {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    SetLike.coe ''
        (freeHiRepSubalgebra hV hVsub hn : Set (AcAlg (CmPoset hilbertLanguage (FreeHi V n)))) =
      ⋃ i : Fin n, Set.powerset (@cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) _
        (FreeAlgebra.iot V _ (ULift.up i))) := by
  ext L; constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨i, hi⟩ := (mem_freeHiRepSubalgebra_iff hV hVsub hn).mp hC
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro hL
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
    let C : AcAlg (CmPoset hilbertLanguage (FreeHi V n)) :=
      ⟨⟨L, (cmPoset_isAntichain_cmMapSSet _ _).subset hi⟩⟩
    exact ⟨C, (mem_freeHiRepSubalgebra_iff hV hVsub hn).mpr ⟨i, hi⟩, rfl⟩

theorem freeHiRepSubalgebra_funMap_one {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n)
    (xs : Fin 0 → ↥(freeHiRepSubalgebra hV hVsub hn)) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    (Structure.funMap (L := hilbertLanguage) HilbertOp.one xs :
      ↥(freeHiRepSubalgebra hV hVsub hn)).1 = ⊤ := by
  rfl

theorem freeHiRepSubalgebra_funMap_imp {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n)
    (xs : Fin 2 → ↥(freeHiRepSubalgebra hV hVsub hn)) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    (Structure.funMap (L := hilbertLanguage) HilbertOp.imp xs :
      ↥(freeHiRepSubalgebra hV hVsub hn)).1 =
      (xs 0).1 ⇨ (xs 1).1 := by
  rfl

/-- **Theorem `thm:free-Hilbert-alg`**: for every equational variety `V ⊆ varHi` and `n ≥ 1`,
`FreeHi V n` is isomorphic to the subalgebra `freeHiRepSubalgebra hV hVsub hn` of
`AcAlg (CmPoset hilbertLanguage (FreeHi V n))`, whose universe is `⋃ i : Fin n, 𝒫(S(x_i))`. -/
noncomputable def thm_free_hilbert_alg {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    FreeHi V n ≃[hilbertLanguage] freeHiRepSubalgebra hV hVsub hn :=
  let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
  let instF := @hilbertAlgebraOfStructure (FreeHi V n) _
    (mem_varHi_iff.mp (freeAlgebra_mem_varHi hV hVsub n))
  let hsF := @hilbertStructure_hilbertAlgebraOfStructure (FreeHi V n) _
    (mem_varHi_iff.mp (freeAlgebra_mem_varHi hV hVsub n))
  let e := freeHiEmbedding (FreeHi V n) _ instF hsF
  let himg := freeHi_image_carrier hV hVsub hn
  let ec := e.codRestrict (freeHiRepSubalgebra hV hVsub hn) fun x ↦
    show e x ∈ freeHiRepCarrier V n from himg ▸ Set.mem_range_self x
  Language.Equiv.ofBijective ec.toHom
    ⟨ec.injective, fun ⟨C, hC⟩ ↦ by
      obtain ⟨x, hx⟩ := himg.symm ▸ show C ∈ freeHiRepCarrier V n from hC
      exact ⟨x, Subtype.ext hx⟩⟩

theorem thm_free_hilbert_alg_apply {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) (x : FreeHi V n) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi V n))
    ((thm_free_hilbert_alg hV hVsub hn x).1 : Set (CmPoset hilbertLanguage (FreeHi V n))) =
      @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) _ x := by
  rfl

end FreeHilbertAlg

/-! ### 2. Zero-Generated Case and Boolean Term-Equivalence (`thm:free-Hi0-alg`, `n = 0`) -/

section FreeHoZero

/-- For any nontrivial variety `V₀ ⊆ varHo`, `FreeHo V₀ 0` is isomorphic to `TwoHo`. -/
noncomputable def freeHo_zero_equiv_twoHo {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w})
    (hnt : ∃ A ∈ V₀, Nontrivial A) :
    FreeHo V₀ 0 ≃[hilbertZeroLanguage] TwoHo.{w} := by
  let hTwo := nontrivial_var_contains_two_ho hV₀ hV₀sub hnt
  let φ : FreeHo V₀ 0 →[hilbertZeroLanguage] TwoHo.{w} :=
    FreeAlgebra.liftOfMem hTwo fun u ↦ u.down.elim0
  let z₀ : FreeHo V₀ 0 := Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default
  let o₀ : FreeHo V₀ 0 := Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default
  have hZ := mem_varHo_iff.mp (freeAlgebra_mem_varHo hV₀ hV₀sub 0)
  let S : hilbertZeroLanguage.Substructure (FreeHo V₀ 0) :=
    { carrier := {z₀, o₀}
      fun_mem := fun {m} fn xs hxs ↦ by
        cases fn with
        | one =>
          exact Or.inr (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one)
            (Subsingleton.elim xs default))
        | zero =>
          exact Or.inl (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero)
            (Subsingleton.elim xs default))
        | imp =>
          rcases hxs 0 with h0 | h0 <;> rcases hxs 1 with h1 | h1 <;>
            have hxs' : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
          · rw [hxs', h0, h1]; exact Or.inr (hZ.zero_imp z₀)
          · rw [hxs', h0, h1]; exact Or.inr (hZ.zero_imp o₀)
          · rw [hxs', h0, h1]; exact Or.inl (by simpa [o₀] using hZ.one_imp z₀)
          · rw [hxs', h0, h1]; exact Or.inr (by simpa [o₀] using hZ.one_imp o₀) }
  have hS : S = ⊤ := eq_top_iff.mpr <| (FreeAlgebra.closure_range_iot V₀ _).symm.trans_le <|
    Substructure.closure_le.mpr fun _ ⟨u, _⟩ ↦ u.down.elim0
  have hall (x : FreeHo V₀ 0) : x = z₀ ∨ x = o₀ := show x ∈ S from hS ▸ Substructure.mem_top x
  have hφz : φ z₀ = TwoHi.zero := φ.map_fun HilbertZeroOp.zero default
  have hφo : φ o₀ = TwoHi.one := φ.map_fun HilbertZeroOp.one default
  refine Language.Equiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    exacts [rfl, absurd (hφz.symm.trans (hxy.trans hφo)) TwoHi.zero_ne_one,
      absurd (hφo.symm.trans (hxy.trans hφz)) TwoHi.zero_ne_one.symm, rfl]
  · rcases TwoHi.eq_zero_or_one y with rfl | rfl
    exacts [⟨z₀, hφz⟩, ⟨o₀, hφo⟩]

/-- Canonical `BooleanAlgebra` structure on `TwoHo.{w}` transferred from `Bool` while preserving
`TwoHi.instTop`, `TwoHi.instBot`, and `TwoHi.instHImp`. -/
@[expose, instance_reducible]
def twoHoBooleanAlgebra : BooleanAlgebra TwoHo.{w} :=
  let _ : LE TwoHo.{w} := ⟨fun x y ↦ x.toBool.down ≤ y.toBool.down⟩
  let _ : LT TwoHo.{w} := ⟨fun x y ↦ x.toBool.down < y.toBool.down⟩
  let _ : Max TwoHo.{w} := ⟨fun x y ↦ ⟨ULift.up (x.toBool.down || y.toBool.down)⟩⟩
  let _ : Min TwoHo.{w} := ⟨fun x y ↦ ⟨ULift.up (x.toBool.down && y.toBool.down)⟩⟩
  let _ : Compl TwoHo.{w} := ⟨fun x ↦ ⟨ULift.up (!x.toBool.down)⟩⟩
  let _ : SDiff TwoHo.{w} := ⟨fun x y ↦ ⟨ULift.up (x.toBool.down && !y.toBool.down)⟩⟩
  Function.Injective.booleanAlgebra (fun x : TwoHo.{w} ↦ x.toBool.down)
    (fun _ _ h ↦ TwoHi.ext (ULift.ext h)) Iff.rfl Iff.rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl)
    (fun x y ↦ by rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;> rfl)
    (fun x y ↦ by rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;> rfl)

/-- Order isomorphism `TwoHo.{w} ≃o Bool` witnessing that `TwoHo` with `twoHoBooleanAlgebra` is
the two-element Boolean algebra. -/
def twoHoOrderIsoBool :
    let _ := twoHoBooleanAlgebra.{w}
    TwoHo.{w} ≃o Bool where
  toFun x := x.toBool.down
  invFun b := ⟨ULift.up b⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rintro ⟨⟨_ | _⟩⟩ ⟨⟨_ | _⟩⟩ <;> rfl

/-- Explicit term-equivalence between `TwoHo` (over `hilbertZeroLanguage`) and the two-element
Boolean algebra (`twoHoBooleanAlgebra`): every Boolean operation is realized by a
`hilbertZeroLanguage` term and `0, 1, →` are realized by Boolean operations. -/
theorem twoHo_termEquiv_booleanAlgebra :
    let _ := twoHoBooleanAlgebra.{w}
    ((hilbertZeroOneTerm : hilbertZeroLanguage.Term (Fin 0)).realize Fin.elim0 =
        (⊤ : TwoHo.{w})) ∧
    ((hilbertZeroTerm : hilbertZeroLanguage.Term (Fin 0)).realize Fin.elim0 =
        (⊥ : TwoHo.{w})) ∧
    (∀ x : TwoHo.{w},
      (hilbertZeroImpTerm (Term.var 0) hilbertZeroTerm).realize ![x] = xᶜ) ∧
    (∀ x y : TwoHo.{w},
      (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0)
        (hilbertZeroImpTerm (Term.var 1) hilbertZeroTerm)) hilbertZeroTerm).realize ![x, y] =
        x ⊓ y) ∧
    (∀ x y : TwoHo.{w},
      (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0) (Term.var 1))
        (Term.var 1)).realize ![x, y] = x ⊔ y) ∧
    (∀ x y : TwoHo.{w},
      (hilbertZeroImpTerm (Term.var 0) (Term.var 1)).realize ![x, y] = x ⇨ y) ∧
    (∀ x y : TwoHo.{w},
      (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0) (Term.var 1))
        hilbertZeroTerm).realize ![x, y] = x \ y) ∧
    (∀ v : Fin 0 → TwoHo.{w},
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one v = (⊤ : TwoHo.{w})) ∧
    (∀ v : Fin 0 → TwoHo.{w},
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero v = (⊥ : TwoHo.{w})) ∧
    (∀ x y : TwoHo.{w},
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y] = xᶜ ⊔ y) := by
  let _ := twoHoBooleanAlgebra.{w}
  have hone : ∀ {α : Type} (v : α → TwoHo.{w}),
      (hilbertZeroOneTerm : hilbertZeroLanguage.Term α).realize v = (⊤ : TwoHo.{w}) := by
    intro α v; rw [hilbertZeroOneTerm_def]; rfl
  have hzero : ∀ {α : Type} (v : α → TwoHo.{w}),
      (hilbertZeroTerm : hilbertZeroLanguage.Term α).realize v = (⊥ : TwoHo.{w}) := by
    intro α v; rw [hilbertZeroTerm_def]; rfl
  have himp : ∀ {α : Type} (t₁ t₂ : hilbertZeroLanguage.Term α) (v : α → TwoHo.{w}),
      (hilbertZeroImpTerm t₁ t₂).realize v = t₁.realize v ⇨ t₂.realize v := by
    intro α t₁ t₂ v; rw [hilbertZeroImpTerm_def]; rfl
  refine ⟨hone Fin.elim0, hzero Fin.elim0, ?_, ?_, ?_, ?_, ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  · intro x; rw [himp, hzero]; rcases x with ⟨⟨_ | _⟩⟩ <;> rfl
  · intro x y; rw [himp, himp, himp, hzero]
    rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;> rfl
  · intro x y; rw [himp, himp]
    rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;> rfl
  · intro x y; rw [himp]
    rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;> rfl
  · intro x y; rw [himp, himp, hzero]
    rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;> rfl
  · intro x y; rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;> rfl

/-- Canonical `BooleanAlgebra` structure on `FreeHo V₀ 0` for nontrivial `V₀ ⊆ varHo`, induced
along `freeHo_zero_equiv_twoHo` while preserving `one`, `zero`, and `imp` definitionally. -/
@[instance_reducible]
noncomputable def freeHoZeroBooleanAlgebra {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w})
    (hnt : ∃ A ∈ V₀, Nontrivial A) : BooleanAlgebra (FreeHo V₀ 0) :=
  let _ := twoHoBooleanAlgebra.{w}
  let e := freeHo_zero_equiv_twoHo hV₀ hV₀sub hnt
  let _ : LE (FreeHo V₀ 0) := ⟨fun x y ↦ e x ≤ e y⟩
  let _ : LT (FreeHo V₀ 0) := ⟨fun x y ↦ e x < e y⟩
  let _ : Max (FreeHo V₀ 0) := ⟨fun x y ↦ e.symm (e x ⊔ e y)⟩
  let _ : Min (FreeHo V₀ 0) := ⟨fun x y ↦ e.symm (e x ⊓ e y)⟩
  let _ : Compl (FreeHo V₀ 0) := ⟨fun x ↦ e.symm (e x)ᶜ⟩
  let _ : SDiff (FreeHo V₀ 0) := ⟨fun x y ↦ e.symm (e x \ e y)⟩
  let _ : Top (FreeHo V₀ 0) :=
    ⟨Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default⟩
  let _ : Bot (FreeHo V₀ 0) :=
    ⟨Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default⟩
  let _ : HImp (FreeHo V₀ 0) :=
    ⟨fun x y ↦ Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y]⟩
  Function.Injective.booleanAlgebra e e.injective Iff.rfl Iff.rfl
    (fun _ _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)
    ((e.map_fun HilbertZeroOp.one default).trans
      (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one)
        (Subsingleton.elim _ (default : Fin 0 → TwoHo.{w}))))
    ((e.map_fun HilbertZeroOp.zero default).trans
      (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero)
        (Subsingleton.elim _ (default : Fin 0 → TwoHo.{w}))))
    (fun _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)
    (fun x y ↦ by
      have h := e.map_fun (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![x, y]
      have harg : (⇑e ∘ ![x, y]) = ![e x, e y] := funext fun i ↦ by fin_cases i <;> rfl
      rw [harg] at h; exact h)

/-- **Theorem `thm:free-Hi0-alg` (`n = 0` case)**: for every nontrivial equational variety
`V₀ ⊆ varHo`, `FreeHo V₀ 0` is isomorphic to `TwoHo` and term-equivalent (via explicit
`hilbertZeroLanguage` and Boolean terms) to the two-element Boolean algebra `Bool`. -/
theorem thm_free_hi0_alg_zero {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w})
    (hnt : ∃ A ∈ V₀, Nontrivial A) :
    let _ := freeHoZeroBooleanAlgebra hV₀ hV₀sub hnt
    Nonempty (FreeHo V₀ 0 ≃[hilbertZeroLanguage] TwoHo.{w}) ∧
    Nonempty (FreeHo V₀ 0 ≃o Bool) ∧
    ((hilbertZeroOneTerm : hilbertZeroLanguage.Term (Fin 0)).realize Fin.elim0 =
        (⊤ : FreeHo V₀ 0)) ∧
    ((hilbertZeroTerm : hilbertZeroLanguage.Term (Fin 0)).realize Fin.elim0 =
        (⊥ : FreeHo V₀ 0)) ∧
    (∀ x : FreeHo V₀ 0,
      (hilbertZeroImpTerm (Term.var 0) hilbertZeroTerm).realize ![x] = xᶜ) ∧
    (∀ x y : FreeHo V₀ 0,
      (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0)
        (hilbertZeroImpTerm (Term.var 1) hilbertZeroTerm)) hilbertZeroTerm).realize ![x, y] =
        x ⊓ y) ∧
    (∀ x y : FreeHo V₀ 0,
      (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0) (Term.var 1))
        (Term.var 1)).realize ![x, y] = x ⊔ y) ∧
    (∀ x y : FreeHo V₀ 0,
      (hilbertZeroImpTerm (Term.var 0) (Term.var 1)).realize ![x, y] = x ⇨ y) ∧
    (∀ x y : FreeHo V₀ 0,
      (hilbertZeroImpTerm (hilbertZeroImpTerm (Term.var 0) (Term.var 1))
        hilbertZeroTerm).realize ![x, y] = x \ y) ∧
    (∀ v : Fin 0 → FreeHo V₀ 0,
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one v = (⊤ : FreeHo V₀ 0)) ∧
    (∀ v : Fin 0 → FreeHo V₀ 0,
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero v = (⊥ : FreeHo V₀ 0)) ∧
    (∀ x y : FreeHo V₀ 0,
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y] = xᶜ ⊔ y) := by
  let _ := twoHoBooleanAlgebra.{w}
  let _ := freeHoZeroBooleanAlgebra hV₀ hV₀sub hnt
  let e := freeHo_zero_equiv_twoHo hV₀ hV₀sub hnt
  have hba := twoHo_termEquiv_booleanAlgebra.{w}
  let eOrder : FreeHo V₀ 0 ≃o TwoHo.{w} :=
    { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  refine ⟨⟨e⟩, ⟨eOrder.trans twoHoOrderIsoBool⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply e.injective
    rw [← HomClass.realize_term e,
      Subsingleton.elim (⇑e ∘ Fin.elim0) Fin.elim0, hba.1]
    exact ((e.map_fun HilbertZeroOp.one default).trans
      (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one)
        (Subsingleton.elim _ (default : Fin 0 → TwoHo.{w})))).symm
  · apply e.injective
    rw [← HomClass.realize_term e,
      Subsingleton.elim (⇑e ∘ Fin.elim0) Fin.elim0, hba.2.1]
    exact ((e.map_fun HilbertZeroOp.zero default).trans
      (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero)
        (Subsingleton.elim _ (default : Fin 0 → TwoHo.{w})))).symm
  · intro x; apply e.injective
    rw [← HomClass.realize_term e,
      show (⇑e ∘ ![x]) = ![e x] from funext fun i ↦ by fin_cases i; rfl]
    exact (hba.2.2.1 (e x)).trans (e.apply_symm_apply _).symm
  · intro x y; apply e.injective
    rw [← HomClass.realize_term e,
      show (⇑e ∘ ![x, y]) = ![e x, e y] from funext fun i ↦ by fin_cases i <;> rfl]
    exact (hba.2.2.2.1 (e x) (e y)).trans (e.apply_symm_apply _).symm
  · intro x y; apply e.injective
    rw [← HomClass.realize_term e,
      show (⇑e ∘ ![x, y]) = ![e x, e y] from funext fun i ↦ by fin_cases i <;> rfl]
    exact (hba.2.2.2.2.1 (e x) (e y)).trans (e.apply_symm_apply _).symm
  · intro x y; apply e.injective
    rw [← HomClass.realize_term e,
      show (⇑e ∘ ![x, y]) = ![e x, e y] from funext fun i ↦ by fin_cases i <;> rfl]
    refine (hba.2.2.2.2.2.1 (e x) (e y)).trans ?_
    have h := e.map_fun (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![x, y]
    have harg : (⇑e ∘ ![x, y]) = ![e x, e y] := funext fun i ↦ by fin_cases i <;> rfl
    rw [harg] at h; exact h.symm
  · intro x y; apply e.injective
    rw [← HomClass.realize_term e,
      show (⇑e ∘ ![x, y]) = ![e x, e y] from funext fun i ↦ by fin_cases i <;> rfl]
    exact (hba.2.2.2.2.2.2.1 (e x) (e y)).trans (e.apply_symm_apply _).symm
  · intro v
    exact congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one)
      (Subsingleton.elim v default)
  · intro v
    exact congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero)
      (Subsingleton.elim v default)
  · intro x y; apply e.injective
    have h := e.map_fun (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![x, y]
    have harg : (⇑e ∘ ![x, y]) = ![e x, e y] := funext fun i ↦ by fin_cases i <;> rfl
    rw [harg] at h
    have hsup : e (xᶜ ⊔ y) = (e x)ᶜ ⊔ e y := by
      change e (e.symm (e (e.symm (e x)ᶜ) ⊔ e y)) = _
      rw [e.apply_symm_apply, e.apply_symm_apply]
    exact h.trans ((hba.2.2.2.2.2.2.2.2.2 (e x) (e y)).trans hsup.symm)

end FreeHoZero

/-! ### 3. Varieties of Hilbert Algebras With Zero (`thm:free-Hi0-alg`, `n ≥ 1`) -/

section FreeHiZeroAlg

private lemma structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

private lemma hilbertZeroStructure_eq {A : Type w} (s : hilbertZeroLanguage.Structure A)
    (hZ : @IsHilbertZeroStructure A s) :
    @hilbertZeroStructure A (@hilbertZeroAlgebraOfStructure A s hZ)
      (@hilbertZeroBotOfStructure A s) = s :=
  @structure_ext _ A _ _ s fun {n} f _ ↦ match n, f with
    | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
    | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Canonical `hilbertZeroLanguage.Structure` on `AcAlg P` induced by `acBot P`. -/
@[expose, instance_reducible]
noncomputable def acHilbertZeroStr (P : Type w) [PartialOrder P] :
    hilbertZeroLanguage.Structure (AcAlg P) :=
  @hilbertZeroStructure (AcAlg P) Order.BrouwerianSemilattice.toHilbertAlgebra (acBot P)

theorem posetPointDepth_eq_one_iff_isMax {P : Type*} [PartialOrder P] [Fintype P] {μ : P} :
    Order.posetPointDepth μ = 1 ↔ IsMax μ := by
  refine ⟨fun h ν hμν ↦ by_contra fun hnot ↦ ?_, fun hmax ↦ le_antisymm ?_
    (Order.one_le_posetPointDepth μ)⟩
  · have := Order.posetPointDepth_strict_anti (lt_of_le_not_ge hμν hnot)
    have := Order.one_le_posetPointDepth ν; omega
  · rw [Order.posetPointDepth_def]
    refine csSup_le (Order.posetPointDepth_set_nonempty μ) fun m ⟨_, f, hf⟩ ↦ ?_
    by_contra hm
    have hm2 : 2 ≤ m := by omega
    have hlt : μ < f ⟨1, hm2⟩ := lt_of_le_of_lt (hf.1 ⟨0, by omega⟩)
      (hf.2 (show (⟨0, by omega⟩ : Fin m) < ⟨1, hm2⟩ from Nat.zero_lt_one))
    exact hlt.not_ge (hmax hlt.le)

theorem depthLayer_one_eq_isMax {P : Type*} [PartialOrder P] [Fintype P] :
    Order.depthLayer P 1 = {μ : P | IsMax μ} :=
  Set.ext fun _ ↦ (Order.mem_depthLayer_iff).trans posetPointDepth_eq_one_iff_isMax

private lemma cmMapSSet_ho_zero_core (F : Type w) (sF : hilbertZeroLanguage.Structure F)
    (instF : HilbertAlgebra F) (botF : Bot F)
    (hsF : @hilbertZeroStructure F instF botF = sF) (hz : ∀ x : F, (⊥ : F) ⇨ x = ⊤) :
    @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F sF
      (@Structure.funMap hilbertZeroLanguage F sF 0 HilbertZeroOp.zero default) =
      {μ : @CmPoset hilbertZeroLanguage F sF | IsMax μ} := by
  subst hsF
  let _ := hilbertZeroStructure F
  have hbot : @Structure.funMap hilbertZeroLanguage F (hilbertZeroStructure F) 0
      HilbertZeroOp.zero default = (⊥ : F) := rfl
  rw [hbot]; ext μ
  rw [← mem_cmMapS_ho_iff (A := F), cmMapS_ho_bot_eq hz, mem_acBot_iff]
  rfl

/-- In `FreeHo V₀ n` (`V₀ ⊆ varHo`), `S(0) = {μ | IsMax μ} = P_1(n)`. -/
theorem cmMapSSet_ho_zero {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (n : ℕ) :
    @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) _
      (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) =
      {μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n) | IsMax μ} := by
  have hZ := mem_varHo_iff.mp (freeAlgebra_mem_varHo hV₀ hV₀sub n)
  obtain ⟨instF, botF, hsF⟩ := exists_hilbertZeroStr
    (FreeAlgebra.instStructureFreeAlgebra V₀ _) hZ
  exact cmMapSSet_ho_zero_core (FreeHo V₀ n) _ instF botF hsF fun x ↦ by
    have hz := hZ.zero_imp x
    rw [← hsF] at hz; exact hz

private def localHoConToHi (A : Type w) [HilbertAlgebra A] [Bot A] :
    @Congruence hilbertZeroLanguage A (hilbertZeroStructure A) ≃o
      @Congruence hilbertLanguage A (hilbertStructure A) :=
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  { toFun := fun c ↦ ⟨c.toSetoid, fun {n} f {_ _} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertZeroOp.one) h
      | 2, .imp => c.fun_equiv (f := HilbertZeroOp.imp) h⟩
    invFun := fun c ↦ ⟨c.toSetoid, fun {n} f {x y} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertOp.one) h
      | 0, .zero => Subsingleton.elim x y ▸ c.refl _
      | 2, .imp => c.fun_equiv (f := HilbertOp.imp) h⟩
    left_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    map_rel_iff' := Iff.rfl }

private def localHoCmToHi (A : Type w) [HilbertAlgebra A] [Bot A] :
    @CmPoset hilbertZeroLanguage A (hilbertZeroStructure A) ≃o
      @CmPoset hilbertLanguage A (hilbertStructure A) :=
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let e := localHoConToHi A
  { toFun := fun μ ↦ ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩
    invFun := fun ν ↦ ⟨e.symm ν.1, e.symm.isCompletelyMeetIrred_iff.mpr ν.2⟩
    left_inv := fun μ ↦ Subtype.ext (e.symm_apply_apply μ.1)
    right_inv := fun ν ↦ Subtype.ext (e.apply_symm_apply ν.1)
    map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := a.1) (b := b.1) }

private lemma localHoConToHi_principal (A : Type w) [HilbertAlgebra A] [Bot A] (a : A) :
    let _ := hilbertZeroStructure A; let _ := hilbertStructure A
    localHoConToHi A (@Congruence.principal hilbertZeroLanguage A (hilbertZeroStructure A)
      (oneVal hilbertZeroOneTerm A) a) =
      @Congruence.principal hilbertLanguage A (hilbertStructure A)
        (oneVal hilbertOneTerm A) a := by
  dsimp only
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  have hone_ho : oneVal hilbertZeroOneTerm A = (⊤ : A) :=
    (oneVal_def _ _).trans (realize_hilbertZeroOneTerm _)
  have hone_hi : oneVal hilbertOneTerm A = (⊤ : A) :=
    (oneVal_def _ _).trans (realize_hilbertOneTerm _)
  rw [hone_ho, hone_hi]
  have h1 : ∀ c : hilbertZeroLanguage.Congruence A,
      (Congruence.principal (L := hilbertZeroLanguage) (⊤ : A) a ≤ c ↔
        Congruence.principal (L := hilbertLanguage) (⊤ : A) a ≤ localHoConToHi A c) := fun c ↦ by
    rw [Congruence.principal_le_iff, Congruence.principal_le_iff]; rfl
  refine le_antisymm ?_ ?_
  · rw [← (localHoConToHi A).symm.map_rel_iff, (localHoConToHi A).symm_apply_apply]
    exact (h1 ((localHoConToHi A).symm
      (Congruence.principal (L := hilbertLanguage) (⊤ : A) a))).mpr
      (by rw [(localHoConToHi A).apply_symm_apply])
  · exact (h1 _).mp le_rfl

private lemma mem_cmMapS_ho_iff_mem_cmMapS {A : Type w} [HilbertAlgebra A] [Bot A] (a : A)
    (μ : @CmPoset hilbertZeroLanguage A (hilbertZeroStructure A)) :
    μ ∈ cmMapS_ho A a ↔ localHoCmToHi A μ ∈ cmMapS A a := by
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let e := localHoConToHi A
  have he_cov : e (cmCover μ.1) = cmCover (e μ.1) := by
    rw [cmCover_def, cmCover_def, map_sInf]; congr 1; ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hd, hdc⟩ ↦ hdc ▸ e.lt_iff_lt.mpr hd,
      fun hc ↦ ⟨e.symm c, e.lt_iff_lt.mp (by simpa), e.apply_symm_apply c⟩⟩
  rw [mem_cmMapS_ho_iff, mem_cmMapSSet_iff, mem_cmMapS_iff, mem_cmMapSSet_iff]
  change μ.1 ⊔ Congruence.principal (oneVal hilbertZeroOneTerm A) a = cmCover μ.1 ↔
    e μ.1 ⊔ Congruence.principal (oneVal hilbertOneTerm A) a = cmCover (e μ.1)
  rw [← e.apply_eq_iff_eq, map_sup, localHoConToHi_principal, he_cov]

/-- **Theorem `thm:transit` (Hilbert algebra with zero case)**: for any finite Hilbert algebra
with zero `A` and `a : A`, every subset `L ⊆ S(a)` lies in the image of `cmMapS_ho A`. -/
theorem thm_transit_ho (A : Type w) [HilbertAlgebra A] [Bot A] [Finite A] (a : A)
    {L : Set (@CmPoset hilbertZeroLanguage A (hilbertZeroStructure A))}
    (hL : L ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) a) :
    ∃ b : A, (cmMapS_ho A b : Set _) = L := by
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let Φ := localHoCmToHi A
  let L' : Set (CmPoset hilbertLanguage A) := Φ '' L
  have hL' : L' ⊆ cmMapSSet hilbertLanguage hilbertOneTerm a := by
    rintro ν ⟨μ, hμ, rfl⟩
    exact (mem_cmMapS_iff).mp ((mem_cmMapS_ho_iff_mem_cmMapS a μ).mp ((mem_cmMapS_ho_iff).mpr
      (hL hμ)))
  obtain ⟨b, hb⟩ := thm_transit_hi a hL'
  refine ⟨b, Set.ext fun μ ↦ ?_⟩
  change μ ∈ cmMapS_ho A b ↔ μ ∈ L
  rw [mem_cmMapS_ho_iff_mem_cmMapS b μ, ← SetLike.mem_coe, hb]
  exact ⟨fun ⟨μ', hμ', hμ⟩ ↦ Φ.injective hμ ▸ hμ', fun hμ ↦ ⟨μ, hμ, rfl⟩⟩

private noncomputable def freeHoEmbedding (F : Type w) (sF : hilbertZeroLanguage.Structure F)
    (instF : HilbertAlgebra F) (botF : Bot F)
    (hsF : @hilbertZeroStructure F instF botF = sF) (hz : ∀ x : F, (⊥ : F) ⇨ x = ⊤) :
    let _ := sF
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage F)
    @Embedding hilbertZeroLanguage F (AcAlg (CmPoset hilbertZeroLanguage F)) sF
      (acHilbertZeroStr (CmPoset hilbertZeroLanguage F)) :=
  let _ := sF
  let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage F)
  let f : F → AcAlg (CmPoset hilbertZeroLanguage F) := fun a ↦
    ⟨⟨@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F sF a,
      @cmPoset_isAntichain_cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F sF a⟩⟩
  have hspec : ∀ {s : hilbertZeroLanguage.Structure F},
      @hilbertZeroStructure F instF botF = s →
      Function.Injective (fun a : F ↦
        (⟨⟨@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F s a,
          @cmPoset_isAntichain_cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F s a⟩⟩ :
          AcAlg (@CmPoset hilbertZeroLanguage F s))) ∧
      (∀ {m} (fn : hilbertZeroLanguage.Functions m) (xs : Fin m → F),
        (⟨⟨@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F s
            (@Structure.funMap _ _ s m fn xs),
          @cmPoset_isAntichain_cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F s _⟩⟩ :
          AcAlg (@CmPoset hilbertZeroLanguage F s)) =
        @Structure.funMap _ _ (@acHilbertZeroStr (@CmPoset hilbertZeroLanguage F s) inferInstance)
          m fn fun i ↦
            ⟨⟨@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F s (xs i),
              @cmPoset_isAntichain_cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm F s (xs i)⟩⟩)
      := by
    rintro s rfl
    let _ := hilbertZeroStructure F
    let _ := freeExtensionBoStr F
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage F)
    have heq : @brouwerianZeroHilbertReductStr (freeExtensionBo F) (freeExtensionBoStr F) =
        acHilbertZeroStr (CmPoset hilbertZeroLanguage F) :=
      @brouwerianZeroHilbertReductStr_eq_hilbertZeroStructure (freeExtensionBo F) _ (acBot _)
    let g : F → AcAlg (CmPoset hilbertZeroLanguage F) := fun a ↦
      ⟨⟨cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm a,
        cmPoset_isAntichain_cmMapSSet hilbertZeroOneTerm a⟩⟩
    have hg : ∀ a : F, g a = cmMapSEmbedding_ho F hz a := fun a ↦
      SetLike.coe_injective (by
        rw [cmMapSEmbedding_ho_apply]
        exact Set.ext fun _ ↦ (mem_cmMapS_ho_iff).symm)
    refine ⟨fun a b hab ↦ (cmMapSEmbedding_ho F hz).injective
        ((hg a).symm.trans (hab.trans (hg b))), fun {m} fn xs ↦ ?_⟩
    have hmap := (cmMapSEmbedding_ho F hz).map_fun fn xs
    have hmap_eq : ∀ (fn' : hilbertZeroLanguage.Functions m)
        (ys : Fin m → AcAlg (CmPoset hilbertZeroLanguage F)),
        @Structure.funMap _ _ (brouwerianZeroHilbertReductStr (freeExtensionBo F)) m fn' ys =
        @Structure.funMap _ _ (acHilbertZeroStr (CmPoset hilbertZeroLanguage F)) m fn' ys := by
      rw [heq]; intro _ _; rfl
    exact (hg _).trans (hmap.trans ((hmap_eq fn _).trans
      (congrArg (Structure.funMap fn) (funext fun i ↦ (hg (xs i)).symm))))
  ⟨⟨f, (hspec hsF).1⟩, fun {_} fn xs ↦ (hspec hsF).2 fn xs, fun r _ ↦ isEmptyElim r⟩

/-- Underlying carrier `(⋃ i : Fin n, {C | (C : Set _) ⊆ S(x_i)}) ∪ {C | (C : Set _) ⊆ P_1(n)}`
in `AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))`. -/
noncomputable def freeHoRepCarrier {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (n : ℕ) :
    Set (AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))) :=
  let _ := finite_freeAlgebra_ho hV₀ hV₀sub n
  let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo V₀ n)
  (⋃ i : Fin n, {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) |
    (C : Set _) ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) _
      (FreeAlgebra.iot V₀ _ (ULift.up i))}) ∪
  {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) |
    (C : Set _) ⊆ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1}

theorem freeHoRepCarrier_def {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (n : ℕ) :
    let _ := finite_freeAlgebra_ho hV₀ hV₀sub n
    let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo V₀ n)
    freeHoRepCarrier hV₀ hV₀sub n =
      (⋃ i : Fin n, {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) |
        (C : Set _) ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) _
          (FreeAlgebra.iot V₀ _ (ULift.up i))}) ∪
      {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) |
        (C : Set _) ⊆ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1} := by
  rfl

@[simp] theorem mem_freeHoRepCarrier_iff {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (n : ℕ)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))]
    {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))} :
    C ∈ freeHoRepCarrier hV₀ hV₀sub n ↔
      (∃ i : Fin n, (C : Set _) ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
        (FreeHo V₀ n) _ (FreeAlgebra.iot V₀ _ (ULift.up i))) ∨
      (C : Set _) ⊆ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1 := by
  rw [freeHoRepCarrier_def hV₀ hV₀sub n]
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, depthLayer_one_eq_isMax]

/-- For any variety `V₀ ⊆ varHo` and `1 ≤ n`, the image of `FreeHo V₀ n` under `a ↦ S(a)`
equals `freeHoRepCarrier hV₀ hV₀sub n`. -/
theorem freeHo_image_carrier {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n) :
    Set.range (fun x : FreeHo V₀ n ↦
      (⟨⟨@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) _ x,
        cmPoset_isAntichain_cmMapSSet hilbertZeroOneTerm x⟩⟩ :
        AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)))) =
      freeHoRepCarrier hV₀ hV₀sub n := by
  have hZ := mem_varHo_iff.mp (freeAlgebra_mem_varHo hV₀ hV₀sub n)
  let instF := @hilbertZeroAlgebraOfStructure (FreeHo V₀ n) _ hZ
  let botF := @hilbertZeroBotOfStructure (FreeHo V₀ n) _
  have hsF : @hilbertZeroStructure (FreeHo V₀ n) instF botF =
      FreeAlgebra.instStructureFreeAlgebra V₀ _ :=
    hilbertZeroStructure_eq _ hZ
  have hz : ∀ x : FreeHo V₀ n, @HImp.himp _ instF.toHImp (@Bot.bot _ botF) x =
      @Top.top _ instF.toTop := fun x ↦ hZ.zero_imp x
  let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
  have _ : Finite (FreeHo V₀ n) := finite_freeAlgebra_ho hV₀ hV₀sub n
  let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo V₀ n)
  let e := freeHoEmbedding (FreeHo V₀ n) _ instF botF hsF hz
  have hzero_bot : @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) _
      (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) =
      Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1 := by
    rw [depthLayer_one_eq_isMax]
    exact cmMapSSet_ho_zero hV₀ hV₀sub n
  change Set.range e = freeHoRepCarrier hV₀ hV₀sub n
  ext C; constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ Substructure.closure hilbertZeroLanguage (Set.range (FreeAlgebra.iot V₀ _)) :=
      (FreeAlgebra.closure_range_iot V₀ _).symm ▸ Substructure.mem_top x
    refine Substructure.closure_induction
      (p := fun y ↦ e y ∈ freeHoRepCarrier hV₀ hV₀sub n) hx ?_ ?_
    · rintro _ ⟨⟨i⟩, rfl⟩
      exact (mem_freeHoRepCarrier_iff hV₀ hV₀sub n).mpr (Or.inl ⟨i, Set.Subset.rfl⟩)
    · intro m fn xs hxs; cases fn with
      | one =>
        change e (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one xs) ∈
          freeHoRepCarrier hV₀ hV₀sub n
        refine (mem_freeHoRepCarrier_iff hV₀ hV₀sub n).mpr (Or.inl ⟨⟨0, hn⟩, fun μ hμ ↦ ?_⟩)
        rw [e.map_fun HilbertZeroOp.one xs] at hμ
        change μ ∈ ((⊤ : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))) : Set _) at hμ
        rw [AcAlg.coe_top] at hμ; exact hμ.elim
      | zero =>
        change e (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero xs) ∈
          freeHoRepCarrier hV₀ hV₀sub n
        refine (mem_freeHoRepCarrier_iff hV₀ hV₀sub n).mpr (Or.inr fun μ hμ ↦ ?_)
        rw [← hzero_bot]; exact hμ
      | imp =>
        change e (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp xs) ∈
          freeHoRepCarrier hV₀ hV₀sub n
        have hsub : (e (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp xs) :
            Set (CmPoset hilbertZeroLanguage (FreeHo V₀ n))) ⊆ (e (xs 1) : Set _) :=
          fun μ hμ ↦ by
            rw [e.map_fun HilbertZeroOp.imp xs] at hμ
            change μ ∈ e (xs 0) ⇨ e (xs 1) at hμ
            exact ((AcAlg.mem_himp_iff).mp hμ).1
        rcases (mem_freeHoRepCarrier_iff hV₀ hV₀sub n).mp (hxs 1) with ⟨i, hi⟩ | hP1
        · exact (mem_freeHoRepCarrier_iff hV₀ hV₀sub n).mpr (Or.inl ⟨i, hsub.trans hi⟩)
        · exact (mem_freeHoRepCarrier_iff hV₀ hV₀sub n).mpr (Or.inr (hsub.trans hP1))
  · intro hC
    have htrans : ∀ {s : hilbertZeroLanguage.Structure (FreeHo V₀ n)},
        @hilbertZeroStructure (FreeHo V₀ n) instF botF = s →
        ∀ (a : FreeHo V₀ n) (L : Set (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s)),
          L ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) s a →
          ∃ b : FreeHo V₀ n,
            @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) s b = L := by
      rintro s rfl a L hL
      obtain ⟨b, hb⟩ := thm_transit_ho (FreeHo V₀ n) a (L := L) hL
      exact ⟨b, (Set.ext fun _ ↦ (mem_cmMapS_ho_iff).symm).trans hb⟩
    rcases (mem_freeHoRepCarrier_iff hV₀ hV₀sub n).mp hC with ⟨i, hi⟩ | hP1
    · obtain ⟨b, hb⟩ := htrans hsF (FreeAlgebra.iot V₀ _ (ULift.up i)) C hi
      exact ⟨b, SetLike.coe_injective hb⟩
    · obtain ⟨b, hb⟩ := htrans hsF
        (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) C
        (hzero_bot.symm ▸ hP1)
      exact ⟨b, SetLike.coe_injective hb⟩

/-- The subalgebra `(⋃ i : Fin n, 𝒫(S(x_i))) ∪ 𝒫(P_1(n))` of
`AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))` representing `FreeHo V₀ n`. -/
noncomputable def freeHoRepSubalgebra {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    @Language.Substructure hilbertZeroLanguage
      (AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))) _ :=
  let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
  { carrier := freeHoRepCarrier hV₀ hV₀sub n
    fun_mem := fun {m} fn xs hxs ↦ by
      have hZ := mem_varHo_iff.mp (freeAlgebra_mem_varHo hV₀ hV₀sub n)
      obtain ⟨instF, botF, hsF⟩ := exists_hilbertZeroStr
        (FreeAlgebra.instStructureFreeAlgebra V₀ _) hZ
      have hz : ∀ x : FreeHo V₀ n, @HImp.himp _ instF.toHImp (@Bot.bot _ botF) x =
          @Top.top _ instF.toTop := fun x ↦ by
        have h := hZ.zero_imp x; rw [← hsF] at h; exact h
      have himg := freeHo_image_carrier hV₀ hV₀sub hn
      let e := freeHoEmbedding (FreeHo V₀ n) _ instF botF hsF hz
      have hxs' : ∀ i : Fin m, xs i ∈ Set.range e := fun i ↦ himg ▸ hxs i
      choose ys hys using hxs'
      have hfun : Structure.funMap (L := hilbertZeroLanguage) fn xs =
          e (Structure.funMap (L := hilbertZeroLanguage) fn ys) := by
        rw [e.map_fun]; exact congrArg (Structure.funMap fn) (funext fun i ↦ (hys i).symm)
      rw [hfun]; exact himg ▸ Set.mem_range_self _ }

@[simp] theorem coe_freeHoRepSubalgebra {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    (freeHoRepSubalgebra hV₀ hV₀sub hn :
      Set (AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)))) =
      freeHoRepCarrier hV₀ hV₀sub n := by
  rfl

@[simp] theorem mem_freeHoRepSubalgebra_iff {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))]
    {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))} :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    C ∈ freeHoRepSubalgebra hV₀ hV₀sub hn ↔
      (∃ i : Fin n, (C : Set _) ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
        (FreeHo V₀ n) _ (FreeAlgebra.iot V₀ _ (ULift.up i))) ∨
      (C : Set _) ⊆ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1 := by
  exact mem_freeHoRepCarrier_iff hV₀ hV₀sub n

theorem coe_image_freeHoRepSubalgebra_eq_powerset
    {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))] :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    SetLike.coe '' (freeHoRepSubalgebra hV₀ hV₀sub hn :
        Set (AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)))) =
      (⋃ i : Fin n, Set.powerset (@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
        (FreeHo V₀ n) _ (FreeAlgebra.iot V₀ _ (ULift.up i)))) ∪
      Set.powerset (Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1) := by
  ext L; constructor
  · rintro ⟨C, hC, rfl⟩
    rcases (mem_freeHoRepSubalgebra_iff hV₀ hV₀sub hn).mp hC with ⟨i, hi⟩ | hP1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    · exact Or.inr hP1
  · rintro (hL | hP1)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
      let C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) :=
        ⟨⟨L, (cmPoset_isAntichain_cmMapSSet _ _).subset hi⟩⟩
      exact ⟨C, (mem_freeHoRepSubalgebra_iff hV₀ hV₀sub hn).mpr (Or.inl ⟨i, hi⟩), rfl⟩
    · let C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) :=
        ⟨⟨L, (Order.isAntichain_depthLayer _ 1).subset hP1⟩⟩
      exact ⟨C, (mem_freeHoRepSubalgebra_iff hV₀ hV₀sub hn).mpr (Or.inr hP1), rfl⟩

theorem freeHoRepSubalgebra_funMap_one
    {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n)
    (xs : Fin 0 → ↥(freeHoRepSubalgebra hV₀ hV₀sub hn)) :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one xs :
      ↥(freeHoRepSubalgebra hV₀ hV₀sub hn)).1 = ⊤ := by
  rfl

theorem freeHoRepSubalgebra_funMap_zero
    {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n)
    (xs : Fin 0 → ↥(freeHoRepSubalgebra hV₀ hV₀sub hn)) :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero xs :
      ↥(freeHoRepSubalgebra hV₀ hV₀sub hn)).1 =
      (acBot (CmPoset hilbertZeroLanguage (FreeHo V₀ n))).bot := by
  rfl

theorem freeHoRepSubalgebra_funMap_imp
    {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n)
    (xs : Fin 2 → ↥(freeHoRepSubalgebra hV₀ hV₀sub hn)) :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp xs :
      ↥(freeHoRepSubalgebra hV₀ hV₀sub hn)).1 =
      (xs 0).1 ⇨ (xs 1).1 := by
  rfl

/-- **Theorem `thm:free-Hi0-alg` (`n ≥ 1` case)**: for every equational variety `V₀ ⊆ varHo` and
`n ≥ 1`, `FreeHo V₀ n` is isomorphic to the subalgebra `freeHoRepSubalgebra hV₀ hV₀sub hn` of
`AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))`, whose universe is
`(⋃ i : Fin n, 𝒫(S(x_i))) ∪ 𝒫(P_1(n))`. -/
noncomputable def thm_free_hi0_alg {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    FreeHo V₀ n ≃[hilbertZeroLanguage] freeHoRepSubalgebra hV₀ hV₀sub hn :=
  let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
  let hZ := mem_varHo_iff.mp (freeAlgebra_mem_varHo hV₀ hV₀sub n)
  let instF := @hilbertZeroAlgebraOfStructure (FreeHo V₀ n) _ hZ
  let botF := @hilbertZeroBotOfStructure (FreeHo V₀ n) _
  let hsF : @hilbertZeroStructure (FreeHo V₀ n) instF botF =
      FreeAlgebra.instStructureFreeAlgebra V₀ _ :=
    hilbertZeroStructure_eq _ hZ
  let hz : ∀ x : FreeHo V₀ n, @HImp.himp _ instF.toHImp (@Bot.bot _ botF) x =
      @Top.top _ instF.toTop := fun x ↦ hZ.zero_imp x
  let e := freeHoEmbedding (FreeHo V₀ n) _ instF botF hsF hz
  let himg := freeHo_image_carrier hV₀ hV₀sub hn
  let ec := e.codRestrict (freeHoRepSubalgebra hV₀ hV₀sub hn) fun x ↦
    show e x ∈ freeHoRepCarrier hV₀ hV₀sub n from himg ▸ Set.mem_range_self x
  Language.Equiv.ofBijective ec.toHom
    ⟨ec.injective, fun ⟨C, hC⟩ ↦ by
      obtain ⟨x, hx⟩ := himg.symm ▸ show C ∈ freeHoRepCarrier hV₀ hV₀sub n from hC
      exact ⟨x, Subtype.ext hx⟩⟩

theorem thm_free_hi0_alg_apply {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) {n : ℕ} (hn : 1 ≤ n)
    (x : FreeHo V₀ n) :
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    ((thm_free_hi0_alg hV₀ hV₀sub hn x).1 : Set (CmPoset hilbertZeroLanguage (FreeHo V₀ n))) =
      @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) _ x := by
  rfl

end FreeHiZeroAlg

/-! ### 4. Baby Version for `varHi` and `varHo` (`thm:baby-version`) -/

section BabyVersion

/-- **Theorem `thm:baby-version`**: specialization of `thm_free_hilbert_alg` and
`thm_free_hi0_alg` to `varHi` and `varHo` for `n ≥ 1`, including the powerset descriptions of both
subalgebras, `S(0) = P_1(n)`, and the layer cardinalities `|P_1(n)| = 2 ^ n - 1` and
`|P_1(n)| = 2 ^ n`. -/
theorem thm_baby_version {n : ℕ} (hn : 1 ≤ n) :
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi varHi.{w} n))
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))
    let _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl n
    let _ := finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl n
    let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi varHi.{w} n)
    let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo varHo.{w} n)
    Nonempty (FreeHi varHi.{w} n ≃[hilbertLanguage]
        freeHiRepSubalgebra isEquationalVariety_varHi.{w} Set.Subset.rfl hn) ∧
    (SetLike.coe '' (freeHiRepSubalgebra isEquationalVariety_varHi.{w} Set.Subset.rfl hn :
        Set (AcAlg (CmPoset hilbertLanguage (FreeHi varHi.{w} n)))) =
      ⋃ i : Fin n, Set.powerset (@cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeHi varHi.{w} n) _ (FreeAlgebra.iot varHi.{w} _ (ULift.up i)))) ∧
    ((⊤ : AcAlg (CmPoset hilbertLanguage (FreeHi varHi.{w} n))) :
      Set (CmPoset hilbertLanguage (FreeHi varHi.{w} n))) = ∅ ∧
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) 1) = 2 ^ n - 1 ∧
    Nonempty (FreeHo varHo.{w} n ≃[hilbertZeroLanguage]
        freeHoRepSubalgebra isEquationalVariety_varHo.{w} Set.Subset.rfl hn) ∧
    (SetLike.coe '' (freeHoRepSubalgebra isEquationalVariety_varHo.{w} Set.Subset.rfl hn :
        Set (AcAlg (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)))) =
      (⋃ i : Fin n, Set.powerset (@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
        (FreeHo varHo.{w} n) _ (FreeAlgebra.iot varHo.{w} _ (ULift.up i)))) ∪
      Set.powerset (@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo varHo.{w} n) _
        (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default))) ∧
    @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo varHo.{w} n) _
      (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) =
      Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) 1 ∧
    ((⊤ : AcAlg (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))) :
      Set (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))) = ∅ ∧
    ((acBot (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))).bot :
      Set (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))) =
      Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) 1 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) 1) = 2 ^ n := by
  let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi varHi.{w} n))
  let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))
  have _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl n
  have _ := finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl n
  let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi varHi.{w} n)
  let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo varHo.{w} n)
  have hntHi : ∃ A ∈ varHi.{w}, Nontrivial A :=
    ⟨Bundled.of TwoHi.{w},
      (@mem_varHi_iff (Bundled.of TwoHi.{w})).mpr
        (instIsHilbertStructureOfHilbertStructure TwoHi.{w}),
      TwoHi.instNontrivial⟩
  have hntHo : ∃ A ∈ varHo.{w}, Nontrivial A :=
    ⟨Bundled.of TwoHo.{w},
      (@mem_varHo_iff (Bundled.of TwoHo.{w})).mpr TwoHi.instIsHilbertZeroStructure,
      TwoHi.instNontrivial⟩
  have hS0 : @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo varHo.{w} n) _
      (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) =
      Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) 1 := by
    rw [depthLayer_one_eq_isMax]
    exact cmMapSSet_ho_zero isEquationalVariety_varHo.{w} Set.Subset.rfl n
  have hHiIso : Nonempty (FreeHi varHi.{w} n ≃[hilbertLanguage]
      freeHiRepSubalgebra isEquationalVariety_varHi.{w} Set.Subset.rfl hn) :=
    ⟨thm_free_hilbert_alg isEquationalVariety_varHi.{w} Set.Subset.rfl hn⟩
  have hHoIso : Nonempty (FreeHo varHo.{w} n ≃[hilbertZeroLanguage]
      freeHoRepSubalgebra isEquationalVariety_varHo.{w} Set.Subset.rfl hn) :=
    ⟨thm_free_hi0_alg isEquationalVariety_varHo.{w} Set.Subset.rfl hn⟩
  refine ⟨hHiIso,
    coe_image_freeHiRepSubalgebra_eq_powerset isEquationalVariety_varHi.{w} Set.Subset.rfl hn,
    AcAlg.coe_top, (lem_P1_hi isEquationalVariety_varHi.{w} Set.Subset.rfl hntHi n).2, hHoIso,
    (coe_image_freeHoRepSubalgebra_eq_powerset isEquationalVariety_varHo.{w}
      Set.Subset.rfl hn).trans (by rw [hS0]),
    hS0, AcAlg.coe_top, ?_,
    (lem_P1_ho isEquationalVariety_varHo.{w} Set.Subset.rfl hntHo n).2⟩
  rw [depthLayer_one_eq_isMax]
  exact Set.ext fun _ ↦ mem_acBot_iff

end BabyVersion

end Papers.arxiv_2607_18852
