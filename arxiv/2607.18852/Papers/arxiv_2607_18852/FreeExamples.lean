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
public import Papers.arxiv_2607_18852.LayerPosetZero
public import Papers.arxiv_2607_18852.FreeHilbertAlgebras
public import Papers.arxiv_2607_18852.FreeBrouwerianAndBounds
public import Papers.arxiv_2607_18852.AppendixAlgorithms

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum

/-!
# Downset Removal and Upset-Counting Bridges (`arXiv:2607.18852v1`, Sections 8 and 11)

Formalizes the Section 11 appendix downset-removal characterization together with the
representation-set and bitmask upset-counting bridges for Section 8 examples from Kowalski and
Słomczyńska, *A generic construction of free algebras in varieties of Hilbert algebras and
Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and `PaperLib`
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `AlgPosetHiRemoved`, `algPosetHo_orderIso_removeDownset`,
  `cmPoset_freeHo_orderIso_removeDownset`, `cmPoset_freeBo_orderIso_removeDownset`: Section 11
  downset removal characterization
  `Cm(F_Ho(n)) ≃o Cm(F_Hi(n + 1)) \ ↓{(L, i) | x_{n+1} ∈ L}` (and `Bo(n)` vs `Br(n + 1)`).
- `freeHiEquivRepFinsets`, `freeBr_card_eq_upsets`, `countUpsetsMask`,
  `card_upsets_eq_countUpsetsMask`, `algPosetHiList`: representation-set and bitmask upset
  counting bridges evaluated in `FreeExamplesEval.lean`.

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`): Section 7/11 downset removal and Section 8 enumerative bridges.
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice)

/-! ### 1. Section 11 Downset-Removal Characterization (`sec:append`) -/

section DownsetRemoval

/-- Complement of the downset `↓{(L, i) : x_n ∈ L}` in `AlgPosetHi (n + 1)`: nodes `p` such that
every `q ≥ p` omits `Fin.last n` from its label. -/
@[expose] def AlgPosetHiRemoved (n : ℕ) : Type :=
  {p : AlgPosetHi (n + 1) // ∀ q : AlgPosetHi (n + 1), p ≤ q → Fin.last n ∉ q.label}

namespace AlgPosetHiRemoved
instance instPartialOrder (n : ℕ) : PartialOrder (AlgPosetHiRemoved n) := Subtype.partialOrder _
instance instDecidableEq (n : ℕ) : DecidableEq (AlgPosetHiRemoved n) := Subtype.instDecidableEq
instance instDecidableLE (n : ℕ) : DecidableLE (AlgPosetHiRemoved n) := Subtype.decidableLE
instance instDecidableLT (n : ℕ) : DecidableLT (AlgPosetHiRemoved n) := Subtype.decidableLT
instance instFintype (n : ℕ) : Fintype (AlgPosetHiRemoved n) := Subtype.fintype _
end AlgPosetHiRemoved

theorem AlgPosetHiRemoved.def_eq (n : ℕ) :
    AlgPosetHiRemoved n =
      {p : AlgPosetHi (n + 1) // ∀ q : AlgPosetHi (n + 1), p ≤ q → Fin.last n ∉ q.label} := rfl

theorem mem_algPosetHiRemoved_iff {n : ℕ} (p : AlgPosetHi (n + 1)) :
    (∀ q : AlgPosetHi (n + 1), p ≤ q → Fin.last n ∉ q.label) ↔
      p ∉ (lowerClosure ({q : AlgPosetHi (n + 1) | Fin.last n ∈ q.label} :
        Set (AlgPosetHi (n + 1))) : Set (AlgPosetHi (n + 1))) := by
  rw [SetLike.mem_coe, mem_lowerClosure]
  simp only [Set.mem_ofPred_eq, not_exists, not_and]
  exact ⟨fun h q hq hpq ↦ h q hpq hq, fun h q hpq hq ↦ h q hq hpq⟩

private def liftLabel (n : ℕ) (L : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  L.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩

private def unliftLabel (n : ℕ) (L' : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ L')

private lemma notMem_liftLabel_last (n : ℕ) (L : Finset (Fin n)) :
    Fin.last n ∉ liftLabel n L := by
  simp only [liftLabel, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  exact fun i _ h ↦ Fin.castSucc_ne_last i h

private lemma liftLabel_injective (n : ℕ) : Function.Injective (liftLabel n) :=
  Finset.map_injective _

private lemma unliftLabel_liftLabel (n : ℕ) (L : Finset (Fin n)) :
    unliftLabel n (liftLabel n L) = L := by
  ext i
  simp [unliftLabel, liftLabel]

private lemma liftLabel_unliftLabel (n : ℕ) {L' : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ L') : liftLabel n (unliftLabel n L') = L' := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · exact iff_of_false (notMem_liftLabel_last n _) h
  · simp [liftLabel, unliftLabel]

private def rawLift (n : ℕ) : {m : ℕ} → RawAlgPrev n m → RawAlgPrev (n + 1) m
  | 0, x => Empty.elim x
  | 1, L => liftLabel n L
  | _ + 2, .inl x => .inl (rawLift n x)
  | _ + 2, .inr (L, G) => .inr (liftLabel n L, G.image (rawLift n))

private def rawUnlift (n : ℕ) : {m : ℕ} → RawAlgPrev (n + 1) m → RawAlgPrev n m
  | 0, x => Empty.elim x
  | 1, L' => unliftLabel n L'
  | _ + 2, .inl x' => .inl (rawUnlift n x')
  | _ + 2, .inr (L', G') => .inr (unliftLabel n L', G'.image (rawUnlift n))

private lemma rawLift_injective (n : ℕ) : ∀ {m : ℕ}, Function.Injective (rawLift n (m := m))
  | 0, x, _, _ => x.elim
  | 1, _, _, h => liftLabel_injective n h
  | _ + 2, .inl x, .inl y, h => congrArg Sum.inl (rawLift_injective n (Sum.inl.inj h))
  | _ + 2, .inl _, .inr _, h => by cases h
  | _ + 2, .inr _, .inl _, h => by cases h
  | _ + 2, .inr (L₁, G₁), .inr (L₂, G₂), h => by
    obtain ⟨hL, hG⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (Prod.ext (liftLabel_injective n hL)
      (Finset.image_injective (rawLift_injective n) hG))

private lemma rawUnlift_rawLift (n : ℕ) :
    ∀ {m : ℕ} (x : RawAlgPrev n m), rawUnlift n (rawLift n x) = x
  | 0, x => x.elim
  | 1, L => unliftLabel_liftLabel n L
  | _ + 2, .inl x => congrArg Sum.inl (rawUnlift_rawLift n x)
  | _ + 2, .inr (L, G) => by
    simp only [rawLift, rawUnlift, unliftLabel_liftLabel, Finset.image_image]
    congr 2
    ext z
    simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨w, hw, hweq⟩ ↦ (rawUnlift_rawLift n w ▸ hweq) ▸ hw,
      fun hz ↦ ⟨z, hz, rawUnlift_rawLift n z⟩⟩

private lemma rawPrevDepth_rawLift (n : ℕ) :
    ∀ {m : ℕ} (x : RawAlgPrev n m), rawPrevDepth (rawLift n x) = rawPrevDepth x
  | 0, x => x.elim
  | 1, _ => rfl
  | _ + 2, .inl x => rawPrevDepth_rawLift n x
  | _ + 2, .inr _ => rfl

private lemma rawPrevLabel_rawLift (n : ℕ) :
    ∀ {m : ℕ} (x : RawAlgPrev n m), rawPrevLabel (rawLift n x) = liftLabel n (rawPrevLabel x)
  | 0, x => x.elim
  | 1, _ => rfl
  | _ + 2, .inl x => rawPrevLabel_rawLift n x
  | _ + 2, .inr _ => rfl

private lemma rawPrevAbove_rawLift (n : ℕ) :
    ∀ {m : ℕ} (x : RawAlgPrev n m), rawPrevAbove (rawLift n x) = (rawPrevAbove x).image (rawLift n)
  | 0, x => x.elim
  | 1, _ => by simp [rawLift, rawPrevAbove]
  | _ + 2, .inl x => by
    simp only [rawLift, rawPrevAbove, rawPrevAbove_rawLift n x]
    ext y
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨.inl w, ⟨w, hw, rfl⟩, h⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨rawLift n w, ⟨w, hw, rfl⟩, h⟩⟩
  | _ + 2, .inr (L, G) => by
    simp only [rawLift, rawPrevAbove]
    ext y
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨.inl w, ⟨w, hw, rfl⟩, h⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨rawLift n w, ⟨w, hw, rfl⟩, h⟩⟩

private lemma rawPrevLe_rawLift_iff (n : ℕ) {m : ℕ} (x y : RawAlgPrev n m) :
    rawPrevLe (rawLift n x) (rawLift n y) ↔ rawPrevLe x y := by
  simp only [rawPrevLe_def, rawPrevAbove_rawLift, Finset.mem_image,
    (rawLift_injective n).eq_iff]
  exact or_congr Iff.rfl ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩

private lemma rawPrevInterLabel_image_rawLift (n : ℕ) {m : ℕ}
    {G : Finset (RawAlgPrev n m)} (hG : G.Nonempty) :
    rawPrevInterLabel (G.image (rawLift n)) = liftLabel n (rawPrevInterLabel G) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · refine iff_of_false (fun hmem ↦ ?_) (notMem_liftLabel_last n _)
    obtain ⟨q₀, hq₀⟩ := hG
    have h1 := (mem_rawPrevInterLabel_iff _ _).mp hmem (rawLift n q₀)
      (Finset.mem_image_of_mem _ hq₀)
    rw [rawPrevLabel_rawLift] at h1
    exact notMem_liftLabel_last n _ h1
  · simp only [mem_rawPrevInterLabel_iff, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, rawPrevLabel_rawLift, liftLabel, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right]

private lemma validRawPrev_rawLift_iff (n : ℕ) :
    ∀ {m : ℕ} (x : RawAlgPrev n m),
      ValidRawPrev false (n + 1) m (rawLift n x) ↔ ValidRawPrev true n m x
  | 0, x => x.elim
  | 1, L => by
    simp only [rawLift, ValidRawPrev, Bool.false_eq_true, false_or, true_or, iff_true]
    intro huniv
    exact notMem_liftLabel_last n L (huniv ▸ Finset.mem_univ _)
  | _ + 2, .inl x => validRawPrev_rawLift_iff n x
  | d + 2, .inr (L, G) => by
    simp only [rawLift, ValidRawPrev, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine and_congr (forall₂_congr fun q _ ↦ validRawPrev_rawLift_iff n q)
      (and_congr ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩ ?_)
    · have hsub := h q hq
      rwa [rawPrevAbove_rawLift, Finset.image_subset_image_iff (rawLift_injective n)] at hsub
    · rw [rawPrevAbove_rawLift, Finset.image_subset_image_iff (rawLift_injective n)]
      exact h q hq
    · have hdep_iff : (∃ q, (∃ a ∈ G, rawLift n a = q) ∧ rawPrevDepth q = d) ↔
          ∃ q ∈ G, rawPrevDepth q = d := by
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hda⟩
          exact ⟨a, ha, (rawPrevDepth_rawLift n a).symm.trans hda⟩
        · rintro ⟨a, ha, hda⟩
          exact ⟨rawLift n a, ⟨a, ha, rfl⟩, (rawPrevDepth_rawLift n a).trans hda⟩
      have hinter_iff : (∃ q ∈ G, rawPrevDepth q = d) →
          ((liftLabel n L ⊆ rawPrevInterLabel (G.image (rawLift n)) ∧
            liftLabel n L ≠ rawPrevInterLabel (G.image (rawLift n))) ↔
           (L ⊆ rawPrevInterLabel G ∧ L ≠ rawPrevInterLabel G)) := by
        rintro ⟨q₀, hq₀, _⟩
        rw [rawPrevInterLabel_image_rawLift n ⟨q₀, hq₀⟩]
        exact and_congr
          ⟨fun h i hi ↦ by simpa [liftLabel] using h (Finset.mem_map_of_mem _ hi),
           Finset.map_subset_map.mpr⟩
          (liftLabel_injective n).ne_iff
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hd' : ∃ q ∈ G, rawPrevDepth q = d := hdep_iff.mp h.1
        exact ⟨hd', (hinter_iff hd').mp h.2⟩
      · exact ⟨hdep_iff.mpr h.1, (hinter_iff h.1).mpr h.2⟩

private lemma not_last_mem_of_rawPrevLe_rawLift (n : ℕ) {m : ℕ} (x : RawAlgPrev n m)
    (z : RawAlgPrev (n + 1) m) (h : rawPrevLe (rawLift n x) z) :
    Fin.last n ∉ rawPrevLabel z := by
  rcases h with rfl | hz
  · rw [rawPrevLabel_rawLift]; exact notMem_liftLabel_last n _
  · rw [rawPrevAbove_rawLift] at hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    rw [rawPrevLabel_rawLift]; exact notMem_liftLabel_last n _

private lemma rawLift_rawUnlift_of_removed (n : ℕ) :
    ∀ {m : ℕ} (y : RawAlgPrev (n + 1) m),
      ValidRawPrev false (n + 1) m y →
      (∀ z : RawAlgPrev (n + 1) m, rawPrevLe y z → Fin.last n ∉ rawPrevLabel z) →
      rawLift n (rawUnlift n y) = y
  | 0, y, _, _ => y.elim
  | 1, L', _, hrem => liftLabel_unliftLabel n (hrem L' (Or.inl rfl))
  | _ + 2, .inl y', hyv, hrem => congrArg Sum.inl <|
    rawLift_rawUnlift_of_removed n y' hyv fun z' hz' ↦
      hrem (.inl z') (hz'.elim (fun h ↦ Or.inl (congrArg Sum.inl h))
        (fun h ↦ Or.inr (Finset.mem_map.mpr ⟨z', h, rfl⟩)))
  | d + 2, .inr (L', G'), hyv, hrem => by
    have hL : liftLabel n (unliftLabel n L') = L' :=
      liftLabel_unliftLabel n (hrem (.inr (L', G')) (Or.inl rfl))
    simp only [rawUnlift, rawLift, Finset.image_image]
    rw [hL]
    congr 2
    ext q'
    simp only [Finset.mem_image, Function.comp_apply]
    refine ⟨fun ⟨w', hw', hweq⟩ ↦ ?_, fun hq' ↦ ⟨q', hq', ?_⟩⟩
    · have hw_rem : ∀ z' : RawAlgPrev (n + 1) (d + 1),
          rawPrevLe w' z' → Fin.last n ∉ rawPrevLabel z' := fun z' hz' ↦ by
        rcases hz' with rfl | hz''
        · exact hrem (.inl w') (Or.inr (Finset.mem_map.mpr ⟨w', hw', rfl⟩))
        · exact hrem (.inl z') (Or.inr (Finset.mem_map.mpr ⟨z', hyv.2.1 w' hw' hz'', rfl⟩))
      have hrew := rawLift_rawUnlift_of_removed n w' (hyv.1 w' hw') hw_rem
      change rawLift n (rawUnlift n w') = q' at hweq
      rw [hrew] at hweq
      exact hweq ▸ hw'
    · refine rawLift_rawUnlift_of_removed n q' (hyv.1 q' hq') fun z' hz' ↦ ?_
      rcases hz' with rfl | hz''
      · exact hrem (.inl q') (Or.inr (Finset.mem_map.mpr ⟨q', hq', rfl⟩))
      · exact hrem (.inl z') (Or.inr (Finset.mem_map.mpr ⟨z', hyv.2.1 q' hq' hz'', rfl⟩))

/-- **Section 11 downset-removal isomorphism (algorithmic poset)**:
`AlgPosetHo n ≃o AlgPosetHiRemoved n`. -/
def algPosetHo_orderIso_removeDownset (n : ℕ) : AlgPosetHo n ≃o AlgPosetHiRemoved n where
  toFun p := ⟨⟨rawLift n p.1, (validRawPrev_rawLift_iff n p.1).mpr p.2⟩,
    fun q hpq ↦ not_last_mem_of_rawPrevLe_rawLift n p.1 q.1 hpq⟩
  invFun r := ⟨rawUnlift n r.1.1, (validRawPrev_rawLift_iff n (rawUnlift n r.1.1)).mp
    ((rawLift_rawUnlift_of_removed n r.1.1 r.1.2 fun z hz ↦
      r.2 ⟨z, hz.elim (fun h ↦ h ▸ r.1.2)
        (fun h ↦ validRawPrev_of_mem_rawPrevAbove r.1.2 h)⟩ hz).symm ▸ r.1.2)⟩
  left_inv p := Subtype.ext (rawUnlift_rawLift n p.1)
  right_inv r := Subtype.ext (Subtype.ext (rawLift_rawUnlift_of_removed n r.1.1 r.1.2 fun z hz ↦
    r.2 ⟨z, hz.elim (fun h ↦ h ▸ r.1.2)
      (fun h ↦ validRawPrev_of_mem_rawPrevAbove r.1.2 h)⟩ hz))
  map_rel_iff' {p q} := rawPrevLe_rawLift_iff n p.1 q.1

theorem algPosetHo_orderIso_removeDownset_layer (n : ℕ) (p : AlgPosetHo n) :
    (algPosetHo_orderIso_removeDownset n p).1.layer = p.layer :=
  congrArg (· + 1) (rawPrevDepth_rawLift n p.1)

theorem algPosetHo_orderIso_removeDownset_label (n : ℕ) (p : AlgPosetHo n) :
    (algPosetHo_orderIso_removeDownset n p).1.label =
      p.label.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ :=
  rawPrevLabel_rawLift n p.1

/-- **Section 11 downset-removal isomorphism (`Ho(n)` vs `Hi(n + 1)`)**:
`Cm(F_Ho(n))` is order-isomorphic to `Cm(F_Hi(n + 1)) \ ↓{ν | x_n ∈ freeOneSetHi ν}`. -/
noncomputable def cmPoset_freeHo_orderIso_removeDownset (n : ℕ) :
    CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n) ≃o
      {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)) //
        ∀ ν : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)),
          μ ≤ ν → Fin.last n ∉ freeOneSetHi ν.1} :=
  let eHo := algPosetHoOrderIsoCm.{w} n
  let eHi := algPosetHiOrderIsoCm.{w} (n + 1)
  let eRem := algPosetHo_orderIso_removeDownset n
  let eSub : AlgPosetHiRemoved n ≃o
      {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)) //
        ∀ ν : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)),
          μ ≤ ν → Fin.last n ∉ freeOneSetHi ν.1} :=
    { toFun := fun r ↦ ⟨eHi r.1, fun ν hle hlast ↦ by
        have hq := r.2 (eHi.symm ν) (OrderIso.le_symm_apply eHi |>.mpr hle)
        have hlab := algPosetHiOrderIsoCm_label.{w} (n + 1) (eHi.symm ν)
        rw [eHi.apply_symm_apply] at hlab
        exact hq (Finset.mem_coe.mp (hlab ▸ hlast))⟩
      invFun := fun s ↦ ⟨eHi.symm s.1, fun q hle hq ↦ by
        have hν := s.2 (eHi q) (OrderIso.symm_apply_le eHi |>.mp hle)
        have hlab := algPosetHiOrderIsoCm_label.{w} (n + 1) q
        exact hν (hlab ▸ Finset.mem_coe.mpr hq)⟩
      left_inv := fun r ↦ Subtype.ext (eHi.symm_apply_apply r.1)
      right_inv := fun s ↦ Subtype.ext (eHi.apply_symm_apply s.1)
      map_rel_iff' {r₁ r₂} := eHi.le_iff_le }
  eHo.symm.trans (eRem.trans eSub)

theorem cmPoset_freeHo_orderIso_removeDownset_posetPointDepth (n : ℕ)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))]
    [Fintype (CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)))]
    (μ : CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) :
    Order.posetPointDepth (cmPoset_freeHo_orderIso_removeDownset.{w} n μ).1 =
      Order.posetPointDepth μ := by
  let p := (algPosetHoOrderIsoCm.{w} n).symm μ
  have hμ : μ = algPosetHoOrderIsoCm.{w} n p :=
    ((algPosetHoOrderIsoCm.{w} n).apply_symm_apply μ).symm
  have hval : (cmPoset_freeHo_orderIso_removeDownset.{w} n μ).1 =
      algPosetHiOrderIsoCm.{w} (n + 1) (algPosetHo_orderIso_removeDownset n p).1 := rfl
  rw [hval, algPosetHiOrderIsoCm_depth, algPosetHo_orderIso_removeDownset_layer]
  conv_rhs => rw [hμ]
  exact (algPosetHoOrderIsoCm_depth.{w} n p).symm

theorem cmPoset_freeHo_orderIso_removeDownset_freeOneSet (n : ℕ)
    (μ : CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) :
    freeOneSetHi (cmPoset_freeHo_orderIso_removeDownset.{w} n μ).1.1 =
      Fin.castSucc '' freeOneSetHo μ.1 := by
  let p := (algPosetHoOrderIsoCm.{w} n).symm μ
  have hμ : μ = algPosetHoOrderIsoCm.{w} n p :=
    ((algPosetHoOrderIsoCm.{w} n).apply_symm_apply μ).symm
  have hval : (cmPoset_freeHo_orderIso_removeDownset.{w} n μ).1 =
      algPosetHiOrderIsoCm.{w} (n + 1) (algPosetHo_orderIso_removeDownset n p).1 := rfl
  rw [hval, algPosetHiOrderIsoCm_label, algPosetHo_orderIso_removeDownset_label]
  conv_rhs => rw [hμ, algPosetHoOrderIsoCm_label]
  ext j
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]

/-- **Right-to-left upset interlacing (`Ho(n)` into `Hi(n + 1)`)**: `Cm(F_Ho(n))` embeds as the
upset `{μ | ∀ ν, μ ≤ ν → Fin.last n ∉ freeOneSetHi ν.1}` in `Cm(F_Hi(n + 1))`. -/
theorem cmPoset_varHo_embed_upset_varHi (n : ℕ) :
    ∃ e : CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n) ↪o
      CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)),
      Set.range e = {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)) |
        ∀ ν, μ ≤ ν → Fin.last n ∉ freeOneSetHi ν.1} ∧
      (∀ x y, e x ≤ y → ∃ z, e z = y) := by
  let iso := cmPoset_freeHo_orderIso_removeDownset.{w} n
  let e : CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n) ↪o
      CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)) :=
    { toFun := fun μ ↦ (iso μ).1
      inj' := fun μ₁ μ₂ h ↦ iso.injective (Subtype.ext h)
      map_rel_iff' := iso.map_rel_iff' }
  have hrange : Set.range e = {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)) |
      ∀ ν, μ ≤ ν → Fin.last n ∉ freeOneSetHi ν.1} := by
    ext μ
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (iso x).2, fun hμ ↦ ⟨iso.symm ⟨μ, hμ⟩, ?_⟩⟩
    exact congrArg Subtype.val (iso.apply_symm_apply ⟨μ, hμ⟩)
  refine ⟨e, hrange, fun x y hxy ↦ ?_⟩
  change y ∈ Set.range e
  rw [hrange]
  have hx : e x ∈ Set.range e := ⟨x, rfl⟩
  rw [hrange] at hx
  exact fun ν hν ↦ hx ν (hxy.trans hν)

/-- Generator set `{i : Fin n | c 1 x_i}` for a congruence `c` on `FreeBr W n`. -/
def freeOneSetBr {W : Set (Bundled.{w} brouwerianLanguage.Structure)} {n : ℕ}
    (c : brouwerianLanguage.Congruence (FreeBr W n)) : Set (Fin n) :=
  {i : Fin n | c (oneVal brouwerianOneTerm (FreeBr W n))
    (FreeAlgebra.iot W (ULift.{w} (Fin n)) (ULift.up i))}

@[simp] theorem mem_freeOneSetBr_iff {W : Set (Bundled.{w} brouwerianLanguage.Structure)} {n : ℕ}
    {c : brouwerianLanguage.Congruence (FreeBr W n)} {i : Fin n} :
    i ∈ freeOneSetBr c ↔
      c (oneVal brouwerianOneTerm (FreeBr W n))
        (FreeAlgebra.iot W (ULift.{w} (Fin n)) (ULift.up i)) := Iff.rfl

private lemma oneVal_hi_loc (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)

private lemma brouwerian_congr_top_inf_iff {B : Type w} [BrouwerianSemilattice B]
    (β : @Congruence brouwerianLanguage B (brouwerianStructure B)) (x y : B) :
    β ⊤ (x ⊓ y) ↔ β ⊤ x ∧ β ⊤ y := by
  let _ := brouwerianStructure B
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · have h1 := β.fun_equiv (f := BrouwerianOp.imp) (x := ![x ⊓ y, x]) (y := ![⊤, x])
      fun i ↦ by fin_cases i; exacts [β.symm h, β.refl x]
    change β ((x ⊓ y) ⇨ x) (⊤ ⇨ x) at h1
    rw [(BrouwerianSemilattice.himp_eq_top_iff _ _).mpr inf_le_left,
      BrouwerianSemilattice.top_himp] at h1
    exact h1
  · have h1 := β.fun_equiv (f := BrouwerianOp.imp) (x := ![x ⊓ y, y]) (y := ![⊤, y])
      fun i ↦ by fin_cases i; exacts [β.symm h, β.refl y]
    change β ((x ⊓ y) ⇨ y) (⊤ ⇨ y) at h1
    rw [(BrouwerianSemilattice.himp_eq_top_iff _ _).mpr inf_le_right,
      BrouwerianSemilattice.top_himp] at h1
    exact h1
  · have h1 := β.fun_equiv (f := BrouwerianOp.inf) (x := ![⊤, ⊤]) (y := ![x, y])
      fun i ↦ by fin_cases i; exacts [hx, hy]
    change β (⊤ ⊓ ⊤) (x ⊓ y) at h1
    rwa [top_inf_eq] at h1

private lemma brouwerian_congr_top_finset_inf_iff {B : Type w} [BrouwerianSemilattice B]
    (β : @Congruence brouwerianLanguage B (brouwerianStructure B)) {ι : Type*}
    (s : Finset ι) (f : ι → B) :
    β ⊤ (s.inf f) ↔ ∀ i ∈ s, β ⊤ (f i) := by
  classical
  let _ := brouwerianStructure B
  induction s using Finset.induction_on with
  | empty => simp [β.refl ⊤]
  | @insert a s ha ih =>
    rw [Finset.inf_insert, brouwerian_congr_top_inf_iff]
    have hins : (∀ i ∈ insert a s, β ⊤ (f i)) ↔ β ⊤ (f a) ∧ ∀ i ∈ s, β ⊤ (f i) :=
      Finset.forall_mem_insert a s (fun i ↦ β ⊤ (f i))
    exact (and_congr Iff.rfl ih).trans hins.symm

private lemma exists_cm_ge_mem_cmMapS_hi {A : Type w} [HilbertAlgebra A]
    {c₀ : @Congruence hilbertLanguage A (hilbertStructure A)} {a : A}
    (hnot : ¬ c₀ (@oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A)) a) :
    ∃ ν : @CmPoset hilbertLanguage A (hilbertStructure A), c₀ ≤ ν.1 ∧ ν ∈ cmMapS A a := by
  let _ := hilbertStructure A
  obtain ⟨ν, hν⟩ := Congruence.exists_maximal_ge_not_rel (c₀ := c₀) hnot
  refine ⟨⟨ν, Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hν⟩, hν.prop.1, ?_⟩
  rw [mem_cmMapS_iff, mem_cmMapSSet_iff]
  exact le_antisymm (sup_le (lt_cmCover ⟨ν, _⟩).le (le_sup_right.trans
      (Congruence.sup_principal_le_of_maximal_not_rel
        (Congruence.maximal_not_rel_of_maximal_ge_not_rel hν) (lt_cmCover ⟨ν, _⟩))))
    (cmCover_le_of_lt (Congruence.lt_sup_principal_of_not_rel hν.prop.2))

private lemma exists_le_cmMapS_iff {A : Type w} [HilbertAlgebra A] (a : A)
    (μ : @CmPoset hilbertLanguage A (hilbertStructure A)) :
    (∃ ν ∈ cmMapS A a, μ ≤ ν) ↔
      ¬ μ.1 (@oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A)) a := by
  let _ := hilbertStructure A
  refine ⟨fun ⟨ν, hν, hμν⟩ hrel ↦ ?_, fun hnot ↦ ?_⟩
  · have hνrel : ν.1 (oneVal hilbertOneTerm A) a := hμν hrel
    have hcov : ν.1 ⊔ Congruence.principal (L := hilbertLanguage) (oneVal hilbertOneTerm A) a =
        ν.1 := sup_eq_left.mpr (Congruence.principal_le_iff.mpr hνrel)
    rw [mem_cmMapS_iff, mem_cmMapSSet_iff, hcov] at hν
    exact (lt_cmCover ν).ne hν
  · obtain ⟨ν, hμν, hνa⟩ := exists_cm_ge_mem_cmMapS_hi (c₀ := μ.1) hnot
    exact ⟨ν, hνa, hμν⟩

private lemma exists_le_acAlg_inf_iff {P : Type w} [PartialOrder P]
    (B C : AcAlg P) (μ : P) :
    (∃ m ∈ B ⊓ C, μ ≤ m) ↔ (∃ b ∈ B, μ ≤ b) ∨ (∃ c ∈ C, μ ≤ c) := by
  simp only [AcAlg.mem_inf_iff]
  refine ⟨fun ⟨m, hm, hμm⟩ ↦ hm.prop.elim (fun h ↦ Or.inl ⟨m, h, hμm⟩)
    (fun h ↦ Or.inr ⟨m, h, hμm⟩), ?_⟩
  rintro (⟨b, hb, hμb⟩ | ⟨c, hc, hμc⟩)
  · obtain ⟨m, hbm, hm⟩ := Order.Antichain.exists_le_maximal_union (A := B.toAntichain)
      (B := C.toAntichain) (Or.inl hb)
    exact ⟨m, hm, hμb.trans hbm⟩
  · obtain ⟨m, hcm, hm⟩ := Order.Antichain.exists_le_maximal_union (A := B.toAntichain)
      (B := C.toAntichain) (Or.inr hc)
    exact ⟨m, hm, hμc.trans hcm⟩

private lemma exists_le_acAlg_himp_iff {P : Type w} [PartialOrder P]
    {S : Set P} (hS : ∀ ⦃x y : P⦄, x ∈ S → x ≤ y → y ∈ S)
    (C B : AcAlg P) {μ : P} (hμ : μ ∈ S) :
    (∃ b ∈ C ⇨ B, μ ≤ b) ↔
      ∃ b ∈ S, μ ≤ b ∧ (∃ b' ∈ B, b ≤ b') ∧ ¬ (∃ c ∈ C, b ≤ c) := by
  simp only [AcAlg.mem_himp_iff, not_exists, not_and]
  refine ⟨fun ⟨b, ⟨hbB, hbC⟩, hμb⟩ ↦ ⟨b, hS hμ hμb, hμb, ⟨b, hbB, le_rfl⟩, hbC⟩, ?_⟩
  rintro ⟨b, _, hμb, ⟨b', hb'B, hbb'⟩, hbC⟩
  exact ⟨b', ⟨hb'B, fun c hc hb'c ↦ hbC c hc (hbb'.trans hb'c)⟩, hμb.trans hbb'⟩

private noncomputable def freeExtensionCongrIso (A : Type w) [HilbertAlgebra A] [Finite A] :
    @Congruence brouwerianLanguage (freeExtensionBr A) (acBrouwerianStr _) ≃o
      @Congruence hilbertLanguage A (hilbertStructure A) := by
  classical
  let _ := hilbertStructure A
  let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  let _ := acHilbertStr (CmPoset hilbertLanguage A)
  let res : @Congruence brouwerianLanguage (freeExtensionBr A) (acBrouwerianStr _) →
      @Congruence hilbertLanguage A (hilbertStructure A) := fun β ↦
    ⟨⟨fun a₁ a₂ ↦ β (cmMapS A a₁) (cmMapS A a₂),
      ⟨fun _ ↦ β.refl _, fun h ↦ β.symm h, fun h₁ h₂ ↦ β.trans h₁ h₂⟩⟩,
      fun {m} fn {x y} hxy ↦ match m, fn with
        | 0, .one => β.refl _
        | 2, .imp => by
          change β (cmMapS A (x 0 ⇨ x 1)) (cmMapS A (y 0 ⇨ y 1))
          rw [cmMapS_himp, cmMapS_himp]
          exact β.fun_equiv (f := BrouwerianOp.imp) (x := ![cmMapS A (x 0), cmMapS A (x 1)])
            (y := ![cmMapS A (y 0), cmMapS A (y 1)]) fun i ↦ by fin_cases i <;> exact hxy _⟩
  have hrel (β₁ β₂ : @Congruence brouwerianLanguage (freeExtensionBr A) (acBrouwerianStr _)) :
      res β₁ ≤ res β₂ ↔ β₁ ≤ β₂ := by
    refine ⟨fun h ↦ ?_, fun h a₁ a₂ ha ↦ h ha⟩
    let _ : HilbertAlgebra (freeExtensionBr A) := BrouwerianSemilattice.toHilbertAlgebra
    let _ := hilbertStructure (freeExtensionBr A)
    let toHi (β : @Congruence brouwerianLanguage (freeExtensionBr A) (acBrouwerianStr _)) :
        @Congruence hilbertLanguage (freeExtensionBr A) (hilbertStructure (freeExtensionBr A)) :=
      ⟨β.toSetoid, fun {m} fn {x y} hxy ↦ match m, fn with
        | 0, .one => β.fun_equiv (f := BrouwerianOp.one) hxy
        | 2, .imp => β.fun_equiv (f := BrouwerianOp.imp) hxy⟩
    have hreg := (isOneRegularOn_iff_le.mp (isOneRegularOn_hilbertAlgebra (freeExtensionBr A)))
      (toHi β₁) (toHi β₂)
    refine hreg fun K h1K ↦ ?_
    have hone_eq : @oneVal hilbertLanguage hilbertOneTerm (freeExtensionBr A)
        (hilbertStructure (freeExtensionBr A)) = (⊤ : freeExtensionBr A) :=
      (oneVal_def _ _).trans (realize_hilbertOneTerm _)
    rw [hone_eq] at h1K ⊢
    change β₁ ⊤ K at h1K
    change β₂ ⊤ K
    have _ : Finite (CmPoset hilbertLanguage A) := cmPoset_finite_of_finite hilbertLanguage A
    let S := (K : Set (CmPoset hilbertLanguage A)).toFinite.toFinset
    have hKeq : K = S.inf AcAlg.singleton := (AcAlg.eq_finset_inf_singleton K).symm
    rw [hKeq, brouwerian_congr_top_finset_inf_iff] at h1K ⊢
    intro ν hν
    obtain ⟨c, _, hc⟩ := (thm_repres_singleton A ▸ (⟨ν, rfl⟩ : _ ∈ {C : AcAlg _ | ∃ μ,
      C = AcAlg.singleton μ}) : AcAlg.singleton ν ∈ cmMapS A '' irrElements A)
    rw [← hc]
    have h1c : β₁ (cmMapS A ⊤) (cmMapS A c) := by rw [cmMapS_top, hc]; exact h1K ν hν
    have h2c : β₂ (cmMapS A ⊤) (cmMapS A c) := h h1c
    rwa [cmMapS_top] at h2c
  have hsurj : Function.Surjective res := fun α ↦ by
    let Sα : Set (CmPoset hilbertLanguage A) := {μ | α ≤ μ.1}
    have hSα : ∀ ⦃x y : CmPoset hilbertLanguage A⦄, x ∈ Sα → x ≤ y → y ∈ Sα :=
      fun x y hx hxy ↦ le_trans (show α ≤ x.1 from hx) hxy
    let β : @Congruence brouwerianLanguage (freeExtensionBr A) (acBrouwerianStr _) :=
      ⟨⟨fun K₁ K₂ ↦ ∀ μ ∈ Sα, (∃ ν ∈ K₁, μ ≤ ν) ↔ (∃ ν ∈ K₂, μ ≤ ν),
        ⟨fun _ _ _ ↦ Iff.rfl, fun h μ hμ ↦ (h μ hμ).symm,
          fun h₁ h₂ μ hμ ↦ (h₁ μ hμ).trans (h₂ μ hμ)⟩⟩,
        fun {m} fn {x y} hxy μ hμ ↦ match m, fn with
          | 0, .one => Iff.rfl
          | 2, .inf => by
            change (∃ m ∈ x 0 ⊓ x 1, μ ≤ m) ↔ (∃ m ∈ y 0 ⊓ y 1, μ ≤ m)
            rw [exists_le_acAlg_inf_iff, exists_le_acAlg_inf_iff]
            exact or_congr (hxy 0 μ hμ) (hxy 1 μ hμ)
          | 2, .imp => by
            change (∃ b ∈ x 0 ⇨ x 1, μ ≤ b) ↔ (∃ b ∈ y 0 ⇨ y 1, μ ≤ b)
            rw [exists_le_acAlg_himp_iff hSα _ _ hμ, exists_le_acAlg_himp_iff hSα _ _ hμ]
            refine exists_congr fun b ↦ ⟨?_, ?_⟩
            · rintro ⟨hbS, hμb, hb1, hb0⟩
              exact ⟨hbS, hμb, (hxy 1 b hbS).mp hb1, mt (hxy 0 b hbS).mpr hb0⟩
            · rintro ⟨hbS, hμb, hb1, hb0⟩
              exact ⟨hbS, hμb, (hxy 1 b hbS).mpr hb1, mt (hxy 0 b hbS).mp hb0⟩⟩
    have htop_not : ∀ μ : CmPoset hilbertLanguage A, ¬ ∃ ν ∈ (⊤ : AcAlg _), μ ≤ ν :=
      fun _ ⟨ν, hν, _⟩ ↦ by rw [← SetLike.mem_coe, AcAlg.coe_top] at hν; exact hν
    have hregA := isOneRegularOn_iff_le.mp (isOneRegularOn_hilbertAlgebra A)
    refine ⟨β, le_antisymm (hregA (res β) α ?_) (hregA α (res β) ?_)⟩
    · intro a ha
      change β (cmMapS A (oneVal hilbertOneTerm A)) (cmMapS A a) at ha
      rw [oneVal_hi_loc A, cmMapS_top] at ha
      rw [oneVal_hi_loc A]
      exact by_contra fun hnot ↦ by
        have hnot' : ¬ α (@oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A)) a := by
          rwa [oneVal_hi_loc A]
        obtain ⟨μ, hαμ, hμa⟩ := exists_cm_ge_mem_cmMapS_hi (c₀ := α) hnot'
        exact htop_not μ ((ha μ hαμ).mpr ⟨μ, hμa, le_rfl⟩)
    · intro a ha μ hαμ
      have ha' : α ⊤ a := by rwa [oneVal_hi_loc A] at ha
      change (∃ ν ∈ cmMapS A (oneVal hilbertOneTerm A), μ ≤ ν) ↔ (∃ ν ∈ cmMapS A a, μ ≤ ν)
      rw [oneVal_hi_loc A, cmMapS_top, exists_le_cmMapS_iff, oneVal_hi_loc A]
      exact ⟨fun hm ↦ absurd hm (htop_not μ), fun hnot ↦ absurd (hαμ ha') hnot⟩
  let eqv := Equiv.ofBijective res
    ⟨fun β₁ β₂ h ↦ le_antisymm ((hrel β₁ β₂).mp h.le) ((hrel β₂ β₁).mp h.ge), hsurj⟩
  exact ⟨eqv, fun {β₁ β₂} ↦ hrel β₁ β₂⟩

private noncomputable def cmPosetOfEquivLocal {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : CmPoset L M ≃o CmPoset L N where
  toFun μ := ⟨e.congruenceOrderIso μ.1, e.congruenceOrderIso.isCompletelyMeetIrred_iff.mpr μ.2⟩
  invFun ν := ⟨e.congruenceOrderIso.symm ν.1,
    e.congruenceOrderIso.symm.isCompletelyMeetIrred_iff.mpr ν.2⟩
  left_inv μ := Subtype.ext (e.congruenceOrderIso.symm_apply_apply μ.1)
  right_inv ν := Subtype.ext (e.congruenceOrderIso.apply_symm_apply ν.1)
  map_rel_iff' {_ _} := e.congruenceOrderIso.le_iff_le

private def cmPosetFreeCastLocal {L : Language.{0, 0}}
    {V₁ V₂ : Set (Bundled.{w} L.Structure)} (h : V₁ = V₂) (n : ℕ) :
    CmPoset L (FreeAlgebra V₁ (ULift.{w} (Fin n))) ≃o
      CmPoset L (FreeAlgebra V₂ (ULift.{w} (Fin n))) := by subst h; exact OrderIso.refl _

private lemma cmPoset_freeBr_orderIso_freeHi_aux
    (V : Set (Bundled.{w} hilbertLanguage.Structure))
    (W : Set (Bundled.{w} brouwerianLanguage.Structure)) (n : ℕ)
    (hVfin : Finite (FreeHi V n))
    (instA : HilbertAlgebra (FreeHi V n))
    {sA : hilbertLanguage.Structure (FreeHi V n)}
    (hsA : @hilbertStructure _ instA = sA)
    (e₁ : @Language.Equiv brouwerianLanguage
      (AcAlg (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instA)))
      (FreeBr W n)
      (acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instA)))
      inferInstance)
    (he₁ : ∀ u, e₁ (@cmMapS (FreeHi V n) instA (FreeAlgebra.iot V _ u)) =
      FreeAlgebra.iot W _ u) :
    ∃ e : CmPoset brouwerianLanguage (FreeBr W n) ≃o
        @CmPoset hilbertLanguage (FreeHi V n) sA,
      ∀ (μ : CmPoset brouwerianLanguage (FreeBr W n)) (i : Fin n),
        μ.1 (oneVal brouwerianOneTerm (FreeBr W n))
          (FreeAlgebra.iot W (ULift.{w} (Fin n)) (ULift.up i)) ↔
        (e μ).1 (@oneVal hilbertLanguage hilbertOneTerm (FreeHi V n) sA)
          (FreeAlgebra.iot V (ULift.{w} (Fin n)) (ULift.up i)) := by
  subst hsA
  let A := FreeHi V n
  let _ := hilbertStructure A
  let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  have _ : Finite A := hVfin
  let eCon := freeExtensionCongrIso A
  let eCm₁ : CmPoset brouwerianLanguage (freeExtensionBr A) ≃o CmPoset hilbertLanguage A :=
    { toFun := fun ν ↦ ⟨eCon ν.1, eCon.isCompletelyMeetIrred_iff.mpr ν.2⟩
      invFun := fun μ ↦ ⟨eCon.symm μ.1, eCon.symm.isCompletelyMeetIrred_iff.mpr μ.2⟩
      left_inv := fun ν ↦ Subtype.ext (eCon.symm_apply_apply ν.1)
      right_inv := fun μ ↦ Subtype.ext (eCon.apply_symm_apply μ.1)
      map_rel_iff' {_ _} := eCon.le_iff_le }
  let eCm₂ : CmPoset brouwerianLanguage (freeExtensionBr A) ≃o
      CmPoset brouwerianLanguage (FreeBr W n) :=
    cmPosetOfEquivLocal e₁
  refine ⟨eCm₂.symm.trans eCm₁, fun μ i ↦ ?_⟩
  let ν := eCm₂.symm μ
  have hν_eq : eCm₂ ν = μ := eCm₂.apply_symm_apply μ
  have h1 : μ.1 (oneVal brouwerianOneTerm (FreeBr W n))
      (FreeAlgebra.iot W (ULift.{w} (Fin n)) (ULift.up i)) ↔
      ν.1 (oneVal brouwerianOneTerm (freeExtensionBr A))
        (cmMapS A (FreeAlgebra.iot V (ULift.{w} (Fin n)) (ULift.up i))) := by
    rw [← hν_eq]
    change (e₁.congruenceOrderIso ν.1) _ _ ↔ _
    rw [Equiv.congruenceOrderIso_apply_rel,
      ← HomClass.map_oneVal e₁.symm brouwerianOneTerm, ← he₁ (ULift.up i),
      e₁.symm_apply_apply]
  rw [h1]
  have hone_br : oneVal brouwerianOneTerm (freeExtensionBr A) = (⊤ : freeExtensionBr A) :=
    (oneVal_def _ _).trans (realize_brouwerianOneTerm _)
  rw [hone_br, ← cmMapS_top A, ← oneVal_hi_loc A]
  rfl

/-- Order isomorphism `Cm(F_Br(n)) ≃o Cm(F_Hi(n))` preserving the generator predicates
`freeOneSetBr` and `freeOneSetHi`. -/
theorem cmPoset_freeBr_orderIso_freeHi (n : ℕ) :
    Nonempty {e : CmPoset brouwerianLanguage (FreeBr varBr.{w} n) ≃o
        CmPoset hilbertLanguage (FreeHi varHi.{w} n) //
      ∀ μ, freeOneSetBr μ.1 = freeOneSetHi (e μ).1} := by
  let Wtop : SubvarietyClass varBr.{w} := ⟨varBr.{w}, isEquationalVariety_varBr, Set.Subset.rfl⟩
  let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi Wtop : Set _)
  let W' : Set (Bundled.{w} brouwerianLanguage.Structure) := Wtop
  have hmemV : IsHilbertStructure (FreeHi V n) :=
    mem_varHi_iff.mp (freeAlgebra_mem_varHi (V := V) (subvarietyEmbedBrHi Wtop).isVariety
      (subvarietyEmbedBrHi Wtop).subset n)
  let instFHi : HilbertAlgebra (FreeHi V n) :=
    @hilbertAlgebraOfStructure (FreeHi V n) inferInstance hmemV
  have hsFHi : @hilbertStructure (FreeHi V n) instFHi =
      (inferInstance : hilbertLanguage.Structure (FreeHi V n)) :=
    @hilbertStructure_hilbertAlgebraOfStructure (FreeHi V n) inferInstance hmemV
  have hVfin : Finite (FreeHi V n) :=
    finite_freeAlgebra_hi (V := V) (subvarietyEmbedBrHi Wtop).isVariety
      (subvarietyEmbedBrHi Wtop).subset n
  have hex : ∃ e : @Language.Equiv brouwerianLanguage (freeExtensionBr (FreeHi V n)) (FreeBr W' n)
      (acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instFHi)))
      inferInstance,
      ∀ u, e (@cmMapS (FreeHi V n) instFHi (FreeAlgebra.iot V _ u)) = FreeAlgebra.iot W' _ u := by
    have hFBr_W : Bundled.of (c := brouwerianLanguage.Structure) (FreeBr W' n) ∈ W' :=
      freeAlgebra_mem_of_variety Wtop.isVariety n
    have hFBr_V : Bundled.of (c := hilbertLanguage.Structure)
        (brouwerianToHilbert (Bundled.of (FreeBr W' n))) ∈ V :=
      (brouwerianToHilbert_mem_subvarietyEmbedBrHi_iff (Wtop.subset hFBr_W)).mpr hFBr_W
    let φ : FreeHi V n →[hilbertLanguage] brouwerianToHilbert (Bundled.of (FreeBr W' n)) :=
      FreeAlgebra.liftOfMem (K := V) (B := brouwerianToHilbert (Bundled.of (FreeBr W' n))) hFBr_V
        (FreeAlgebra.iot W' _)
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      induction x using FreeAlgebra.induction_on with | h t₁
      induction y using FreeAlgebra.induction_on with | h t₂
      have heq_br : equationalCongruence W' (ULift.{w} (Fin n))
          (reductHilbertTerm t₁) (reductHilbertTerm t₂) := by
        rw [← FreeAlgebra.quotMk_eq_iff, ← FreeAlgebra.realize_iot, ← FreeAlgebra.realize_iot]
        have h1 := FreeAlgebra.liftOfMem_quotMk (K := V)
          (B := brouwerianToHilbert (Bundled.of (FreeBr W' n))) hFBr_V (FreeAlgebra.iot W' _) t₁
        have h2 := FreeAlgebra.liftOfMem_quotMk (K := V)
          (B := brouwerianToHilbert (Bundled.of (FreeBr W' n))) hFBr_V (FreeAlgebra.iot W' _) t₂
        change (φ : FreeHi V n → FreeBr W' n) (FreeAlgebra.quotMk V _ t₁) =
          @Term.realize hilbertLanguage (FreeBr W' n) (brouwerianHilbertReductStr _) _ _ t₁ at h1
        change (φ : FreeHi V n → FreeBr W' n) (FreeAlgebra.quotMk V _ t₂) =
          @Term.realize hilbertLanguage (FreeBr W' n) (brouwerianHilbertReductStr _) _ _ t₂ at h2
        rw [h1, h2, realize_reductHilbertTerm, realize_reductHilbertTerm] at hxy
        exact hxy
      rw [FreeAlgebra.quotMk_eq_iff, equationalCongruence_rel]
      intro A hAV
      have hV_eq : V = classS (brouwerianToHilbert '' W') := lem_f_charact Wtop
      rw [hV_eq] at hAV
      rcases hAV with ⟨_, ⟨B, hBW, rfl⟩, ⟨emb⟩⟩
      let _ := B.str
      refine emb.satisfiesEquation (satisfiesEquation_iff.mpr fun v ↦ ?_)
      change @Term.realize hilbertLanguage B (brouwerianHilbertReductStr B) _ v t₁ =
        @Term.realize hilbertLanguage B (brouwerianHilbertReductStr B) _ v t₂
      rw [realize_reductHilbertTerm (B := (B : Type w)) t₁ v,
        realize_reductHilbertTerm (B := (B : Type w)) t₂ v]
      exact satisfiesEquation_iff.mp ((equationalCongruence_rel.mp heq_br) B hBW) v
    let _ := instFHi
    let _ := @hilbertStructure (FreeHi V n) instFHi
    let _ := acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instFHi))
    have _ : Finite (FreeHi V n) := hVfin
    let φEmb : @Embedding hilbertLanguage (FreeHi V n)
        (brouwerianToHilbert (Bundled.of (FreeBr W' n)))
        (@hilbertStructure _ instFHi) (brouwerianToHilbert (Bundled.of (FreeBr W' n))).str :=
      { toFun := φ
        inj' := hφ_inj
        map_fun' := fun {m} fn xs ↦ by
          have hfn := @Hom.map_fun hilbertLanguage (FreeHi V n)
            (brouwerianToHilbert (Bundled.of (FreeBr W' n)))
            (FreeAlgebra.instStructureFreeAlgebra V (ULift.{w} (Fin n)))
            (brouwerianToHilbert (Bundled.of (FreeBr W' n))).str φ m fn xs
          have hcongr : @Structure.funMap hilbertLanguage (FreeHi V n) (@hilbertStructure _ instFHi)
              m fn xs = @Structure.funMap hilbertLanguage (FreeHi V n)
              (FreeAlgebra.instStructureFreeAlgebra V (ULift.{w} (Fin n))) m fn xs := by
            rw [hsFHi]
          exact (congrArg φ hcongr).trans hfn
        map_rel' := fun r _ ↦ isEmptyElim r }
    obtain ⟨ψ, hψ_comp, _⟩ := (lem_min_ext.{w, w} (FreeHi V n)).2.2 (Bundled.of (FreeBr W' n))
      (Wtop.subset hFBr_W) φEmb
    have hgen : ∀ u, ψ (@cmMapS (FreeHi V n) instFHi (FreeAlgebra.iot V _ u)) =
        FreeAlgebra.iot W' _ u := fun u ↦ by
      rw [hψ_comp]
      change (φ : FreeHi V n → FreeBr W' n) (FreeAlgebra.iot V _ u) = _
      exact FreeAlgebra.liftOfMem_iot hFBr_V _ u
    have hψ_surj : Function.Surjective ψ := fun x ↦ by
      have hle : Substructure.closure brouwerianLanguage (Set.range (FreeAlgebra.iot W' _)) ≤
          (ψ.toHom.range : brouwerianLanguage.Substructure (FreeBr W' n)) :=
        Substructure.closure_le.mpr fun _ ⟨u, hu⟩ ↦
          ⟨@cmMapS (FreeHi V n) instFHi (FreeAlgebra.iot V _ u), hu ▸ hgen u⟩
      exact (FreeAlgebra.closure_range_iot W' _ ▸ hle) (Substructure.mem_top x)
    exact ⟨Language.Equiv.ofBijective ψ.toHom ⟨ψ.injective, hψ_surj⟩, hgen⟩
  obtain ⟨e₁, he₁⟩ := hex
  obtain ⟨e₂, he₂⟩ := cmPoset_freeBr_orderIso_freeHi_aux V W' n hVfin instFHi hsFHi e₁ he₁
  have hcast_rel : ∀ {V' : Set (Bundled.{w} hilbertLanguage.Structure)} (hVeq : V = V')
      (μ : CmPoset hilbertLanguage (FreeHi V n)) (i : Fin n),
      μ.1 (oneVal hilbertOneTerm (FreeHi V n)) (FreeAlgebra.iot V _ (ULift.up i)) ↔
      (cmPosetFreeCastLocal hVeq n μ).1 (oneVal hilbertOneTerm (FreeHi V' n))
        (FreeAlgebra.iot V' _ (ULift.up i)) := by
    intro V' hVeq; subst hVeq; intro _ _; rfl
  refine ⟨⟨e₂.trans (cmPosetFreeCastLocal subvarietyEmbedBrHi_top.{w} n), fun μ ↦ ?_⟩⟩
  ext i
  rw [mem_freeOneSetBr_iff, mem_freeOneSetHi_iff]
  exact (he₂ μ i).trans (hcast_rel subvarietyEmbedBrHi_top.{w} (e₂ μ) i)

/-- **Section 11 downset-removal isomorphism (`Bo(n)` vs `Br(n + 1)`)**:
`Cm(F_Bo(n))` is order-isomorphic to `Cm(F_Br(n + 1)) \ ↓{ν | x_n ∈ freeOneSetBr ν}`. -/
theorem cmPoset_freeBo_orderIso_removeDownset (n : ℕ) :
    Nonempty (CmPoset brouwerianZeroLanguage (FreeBo varBo.{w} n) ≃o
      {μ : CmPoset brouwerianLanguage (FreeBr varBr.{w} (n + 1)) //
        ∀ ν : CmPoset brouwerianLanguage (FreeBr varBr.{w} (n + 1)),
          μ ≤ ν → Fin.last n ∉ freeOneSetBr ν.1}) := by
  obtain ⟨eBo⟩ := algPosetHo_nonempty_orderIso_cmBo.{w} n
  obtain ⟨eBr, heBr⟩ := cmPoset_freeBr_orderIso_freeHi.{w} (n + 1)
  let eHo := algPosetHoOrderIsoCm.{w} n
  let eRem := cmPoset_freeHo_orderIso_removeDownset.{w} n
  let eSub : {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)) //
        ∀ ν : CmPoset hilbertLanguage (FreeHi varHi.{w} (n + 1)),
          μ ≤ ν → Fin.last n ∉ freeOneSetHi ν.1} ≃o
      {μ : CmPoset brouwerianLanguage (FreeBr varBr.{w} (n + 1)) //
        ∀ ν : CmPoset brouwerianLanguage (FreeBr varBr.{w} (n + 1)),
          μ ≤ ν → Fin.last n ∉ freeOneSetBr ν.1} :=
    { toFun := fun s ↦ ⟨eBr.symm s.1, fun ν hle hlast ↦ by
        have hle' : s.1 ≤ eBr ν := by
          have h := eBr.le_iff_le.mpr hle
          rwa [eBr.apply_symm_apply] at h
        exact s.2 (eBr ν) hle' (heBr ν ▸ hlast)⟩
      invFun := fun r ↦ ⟨eBr r.1, fun ν hle hlast ↦ by
        have hle' : r.1 ≤ eBr.symm ν := by
          have h := eBr.symm.le_iff_le.mpr hle
          rwa [eBr.symm_apply_apply] at h
        have heq := heBr (eBr.symm ν)
        rw [eBr.apply_symm_apply] at heq
        exact r.2 (eBr.symm ν) hle' (heq.symm ▸ hlast)⟩
      left_inv := fun s ↦ Subtype.ext (eBr.apply_symm_apply s.1)
      right_inv := fun r ↦ Subtype.ext (eBr.symm_apply_apply r.1)
      map_rel_iff' {s₁ s₂} := eBr.symm.le_iff_le }
  exact ⟨eBo.symm.trans (eHo.trans (eRem.trans eSub))⟩

end DownsetRemoval

/-! ### 2. Cardinality and Upset-Counting Bridges for `FreeHi` and `FreeBr` -/

section CountingBridges

private lemma natCard_subtype_algPosetHi (n : ℕ)
    (P : CmPoset hilbertLanguage (FreeHi varHi.{w} n) → Prop)
    (Q : AlgPosetHi n → Prop) [DecidablePred Q]
    (hPQ : ∀ p : AlgPosetHi n, P (algPosetHiOrderIsoCm.{w} n p) ↔ Q p) :
    Nat.card {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} n) // P μ} =
      (Finset.univ.filter Q).card := by
  classical
  have _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl n
  have _ := cmPoset_finite_of_finite hilbertLanguage (FreeHi varHi.{w} n)
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi varHi.{w} n))
  let e := algPosetHiOrderIsoCm.{w} n
  have hinv : ∀ μ : CmPoset hilbertLanguage (FreeHi varHi.{w} n), P μ → Q (e.symm μ) := by
    intro μ hμ
    refine (hPQ (e.symm μ)).mp ?_
    have happly : e (e.symm μ) = μ := e.apply_symm_apply μ
    rwa [happly]
  have heqv : {p : AlgPosetHi n // Q p} ≃
      {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} n) // P μ} :=
    { toFun := fun p ↦ ⟨e p.1, (hPQ p.1).mpr p.2⟩
      invFun := fun μ ↦ ⟨e.symm μ.1, hinv μ.1 μ.2⟩
      left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.1)
      right_inv := fun μ ↦ Subtype.ext (e.apply_symm_apply μ.1) }
  let _ : Fintype {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} n) // P μ} :=
    Fintype.ofEquiv _ heqv
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr heqv, Fintype.card_subtype]

lemma natCard_depthLayer_cmPoset_freeHi (n k : ℕ)
    [Fintype (CmPoset hilbertLanguage (FreeHi varHi.{w} n))] :
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) k) =
      (Finset.univ.filter (fun p : AlgPosetHi n ↦ p.layer = k)).card :=
  natCard_subtype_algPosetHi.{w} n (· ∈ Order.depthLayer _ k) (fun p ↦ p.layer = k) fun p ↦ by
    rw [Order.mem_depthLayer_iff, algPosetHiOrderIsoCm_depth]

lemma natCard_depthLayer_cmPoset_freeHo (n k : ℕ)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))] :
    Nat.card (Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) k) =
      (Finset.univ.filter (fun p : AlgPosetHo n ↦ p.layer = k)).card := by
  let e := algPosetHoOrderIsoCm.{w} n
  have heqv : {p : AlgPosetHo n // p.layer = k} ≃
      ↥(Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) k) :=
    { toFun := fun p ↦ ⟨e p.1, Order.mem_depthLayer_iff.mpr
        ((algPosetHoOrderIsoCm_depth.{w} n p.1).trans p.2)⟩
      invFun := fun μ ↦ ⟨e.symm μ.1, by
        have hd := algPosetHoOrderIsoCm_depth.{w} n (e.symm μ.1)
        rw [e.apply_symm_apply] at hd
        exact hd.symm.trans (Order.mem_depthLayer_iff.mp μ.2)⟩
      left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.1)
      right_inv := fun μ ↦ Subtype.ext (e.apply_symm_apply μ.1) }
  let _ : Fintype ↥(Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) k) :=
    Fintype.ofEquiv _ heqv
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr heqv, Fintype.card_subtype]

lemma natCard_cmMapSSet_freeHi (n : ℕ) (i : Fin n) :
    Nat.card (cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin n)) (ULift.up i))) =
      (algSHiFinset i).card := by
  rw [natCard_subtype_algPosetHi.{w} n _ (fun p ↦ p ∈ algSHiFinset i) fun p ↦ by
    rw [← mem_algSHi_iff_mem_cmMapSSet.{w} i p, ← coe_algSHiFinset i]
    exact Finset.mem_coe]
  congr 1; ext p; simp

lemma natCard_cmMapSSet_inter2_freeHi (n : ℕ) (i j : Fin n) :
    Nat.card ((cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin n)) (ULift.up i)) ∩
        cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin n)) (ULift.up j))) : Set _) =
      (algSHiFinset i ∩ algSHiFinset j).card := by
  rw [natCard_subtype_algPosetHi.{w} n _ (fun p ↦ p ∈ algSHiFinset i ∩ algSHiFinset j) fun p ↦ by
    simp only [Set.mem_inter_iff, Finset.mem_inter, ← mem_algSHi_iff_mem_cmMapSSet.{w},
      ← coe_algSHiFinset]
    exact and_congr Finset.mem_coe Finset.mem_coe]
  congr 1; ext p; simp

lemma natCard_cmMapSSet_inter3_freeHi (n : ℕ) (i j k : Fin n) :
    Nat.card ((cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin n)) (ULift.up i)) ∩
        cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin n)) (ULift.up j)) ∩
        cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin n)) (ULift.up k))) : Set _) =
      (algSHiFinset i ∩ algSHiFinset j ∩ algSHiFinset k).card := by
  rw [natCard_subtype_algPosetHi.{w} n _
    (fun p ↦ p ∈ algSHiFinset i ∩ algSHiFinset j ∩ algSHiFinset k) fun p ↦ by
      simp only [Set.mem_inter_iff, Finset.mem_inter, ← mem_algSHi_iff_mem_cmMapSSet.{w},
        ← coe_algSHiFinset]
      exact and_congr (and_congr Finset.mem_coe Finset.mem_coe) Finset.mem_coe]
  congr 1; ext p; simp

/-- Subsets of `algSHiFinset i` representing elements of `FreeHi varHi n`. -/
@[expose] def hiRepFinsets (n : ℕ) : Finset (Finset (AlgPosetHi n)) :=
  Finset.univ.biUnion (fun i : Fin n ↦ (algSHiFinset i).powerset)

private lemma mem_hiRepFinsets_iff {n : ℕ} (U : Finset (AlgPosetHi n)) :
    U ∈ hiRepFinsets n ↔ ∃ i : Fin n, U ⊆ algSHiFinset i := by
  simp [hiRepFinsets]

/-- Explicit bijection between `FreeHi varHi n` (`1 ≤ n`) and subsets of `AlgPosetHi n`
contained in some `algSHiFinset i`. -/
noncomputable def freeHiEquivRepFinsets {n : ℕ} (hn : 1 ≤ n) :
    FreeHi varHi.{w} n ≃ {U : Finset (AlgPosetHi n) // U ∈ hiRepFinsets n} := by
  classical
  let eAlg := thm_free_hilbert_alg isEquationalVariety_varHi.{w} Set.Subset.rfl hn
  let ePos := algPosetHiOrderIsoCm.{w} n
  have _ : Finite (FreeHi varHi.{w} n) :=
    finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl n
  have _ : Finite (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) :=
    cmPoset_finite_of_finite hilbertLanguage (FreeHi varHi.{w} n)
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi varHi.{w} n))
  let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi varHi.{w} n))
  let toU (C : ↥(freeHiRepSubalgebra isEquationalVariety_varHi.{w} Set.Subset.rfl hn)) :
      {U : Finset (AlgPosetHi n) // U ∈ hiRepFinsets n} :=
    ⟨Finset.univ.filter (fun p : AlgPosetHi n ↦ ePos p ∈ C.1), by
      obtain ⟨i, hi⟩ := (mem_freeHiRepSubalgebra_iff isEquationalVariety_varHi.{w}
        Set.Subset.rfl hn).mp C.2
      rw [mem_hiRepFinsets_iff]
      refine ⟨i, fun p hp ↦ ?_⟩
      have hp' : ePos p ∈ C.1 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_coe.mp (coe_algSHiFinset i ▸
        (mem_algSHi_iff_mem_cmMapSSet.{w} i p).mpr (hi hp'))⟩
  let ofU (U : {U : Finset (AlgPosetHi n) // U ∈ hiRepFinsets n}) :
      ↥(freeHiRepSubalgebra isEquationalVariety_varHi.{w} Set.Subset.rfl hn) :=
    let i := ((mem_hiRepFinsets_iff U.1).mp U.2).choose
    have hi : U.1 ⊆ algSHiFinset i := ((mem_hiRepFinsets_iff U.1).mp U.2).choose_spec
    have hanti : IsAntichain (· ≤ ·) (ePos '' (U.1 : Set (AlgPosetHi n))) := by
      refine (cmPoset_isAntichain_cmMapSSet hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} _ (ULift.up i))).subset ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (mem_algSHi_iff_mem_cmMapSSet.{w} i p).mp
        (coe_algSHiFinset i ▸ Finset.mem_coe.mpr (hi hp))
    ⟨⟨⟨ePos '' (U.1 : Set (AlgPosetHi n)), hanti⟩⟩,
      (mem_freeHiRepSubalgebra_iff isEquationalVariety_varHi.{w} Set.Subset.rfl hn).mpr
        ⟨i, by
          rintro _ ⟨p, hp, rfl⟩
          exact (mem_algSHi_iff_mem_cmMapSSet.{w} i p).mp
            (coe_algSHiFinset i ▸ Finset.mem_coe.mpr (hi hp))⟩⟩
  refine eAlg.toEquiv.trans ⟨toU, ofU, fun C ↦ Subtype.ext (SetLike.ext fun μ ↦ ?_),
    fun U ↦ Subtype.ext (Finset.ext fun p ↦ ?_)⟩
  · change μ ∈ ePos '' ((Finset.univ.filter (fun p : AlgPosetHi n ↦ ePos p ∈ C.1) :
      Finset (AlgPosetHi n)) : Set (AlgPosetHi n)) ↔ μ ∈ C.1
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp, fun hμ ↦ ⟨ePos.symm μ, by simpa using hμ,
      ePos.apply_symm_apply μ⟩⟩
  · have hmem : p ∈ (toU (ofU U)).1 ↔ ePos p ∈ ePos '' (U.1 : Set (AlgPosetHi n)) :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))
    rw [hmem]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ ePos.injective hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

theorem freeBr_card_eq_upsets {n : ℕ} (hn : 1 ≤ n) [Fintype (FreeBr varBr.{w} n)] :
    Fintype.card (FreeBr varBr.{w} n) =
      Fintype.card {U : Finset (AlgPosetHi n) //
        ∀ x ∈ U, ∀ y : AlgPosetHi n, x ≤ y → y ∈ U} := by
  classical
  let Wtop : SubvarietyClass varBr.{w} := ⟨varBr.{w}, isEquationalVariety_varBr, Set.Subset.rfl⟩
  let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi Wtop : Set _)
  let _ := acBrouwerianStr (CmPoset hilbertLanguage (FreeHi V n))
  obtain ⟨⟨eBr⟩, _⟩ := thm_free_br_semi Wtop hn
  let eCast := cmPosetFreeCastLocal (L := hilbertLanguage) subvarietyEmbedBrHi_top.{w} n
  let ePos := (algPosetHiOrderIsoCm.{w} n).symm
  let eIso := eCast.trans ePos
  let eAc : AcAlg (CmPoset hilbertLanguage (FreeHi V n)) ≃o AcAlg (AlgPosetHi n) :=
    { toFun := fun C ↦ ⟨Order.Antichain.mapOrderIso eIso C.toAntichain⟩
      invFun := fun D ↦ ⟨(Order.Antichain.mapOrderIso eIso).symm D.toAntichain⟩
      left_inv := fun C ↦ AcAlg.ext ((Order.Antichain.mapOrderIso eIso).symm_apply_apply _)
      right_inv := fun D ↦ AcAlg.ext ((Order.Antichain.mapOrderIso eIso).apply_symm_apply _)
      map_rel_iff' {C₁ C₂} := by
        rw [AcAlg.le_iff_antichain, AcAlg.le_iff_antichain]
        exact (Order.Antichain.mapOrderIso eIso).le_iff_le }
  let eUp := (acToUpperSetIso (AlgPosetHi n)).toEquiv.trans OrderDual.ofDual
  let eFin : UpperSet (AlgPosetHi n) ≃
      {U : Finset (AlgPosetHi n) // ∀ x ∈ U, ∀ y : AlgPosetHi n, x ≤ y → y ∈ U} :=
    { toFun := fun U ↦ ⟨(U : Set (AlgPosetHi n)).toFinite.toFinset, fun x hx y hxy ↦
        (Set.Finite.mem_toFinset _).mpr (U.upper hxy ((Set.Finite.mem_toFinset _).mp hx))⟩
      invFun := fun U ↦ ⟨(U.1 : Set (AlgPosetHi n)), fun x y hxy hx ↦
        Finset.mem_coe.mpr (U.2 x (Finset.mem_coe.mp hx) y hxy)⟩
      left_inv := fun U ↦ UpperSet.ext (Set.ext fun x ↦ Set.Finite.mem_toFinset _)
      right_inv := fun U ↦ Subtype.ext (Finset.ext fun x ↦ Set.Finite.mem_toFinset _) }
  exact Fintype.card_congr ((eBr.toEquiv.trans eAc.toEquiv).trans (eUp.trans eFin))

lemma label_ne_empty_of_lt {n : ℕ} {p q : AlgPosetHi n} (h : p < q) :
    q.label ≠ ∅ := by
  have hp : 2 ≤ p.layer := by
    have hq1 : 1 ≤ q.layer := q.layer_pos
    have hlt : q.layer < p.layer := AlgPosetCore.layer_strict_anti h
    omega
  obtain ⟨_, _, hsub, hne⟩ := AlgPosetCore.desc_layer_ge_two hp
  intro hq
  apply hne
  apply Set.Subset.antisymm hsub
  intro i hi
  have hiq : i ∈ (q.label : Set (Fin n)) := Set.mem_iInter₂.mp hi q h
  rw [hq] at hiq
  exact (Finset.notMem_empty i hiq).elim

private def coreFinsetOf {P : Type*} [Fintype P] (isCore : P → Bool) : Finset P :=
  Finset.univ.filter (fun x ↦ isCore x = true)

private def leafFinsetOf {P : Type*} [Fintype P] (isCore : P → Bool) : Finset P :=
  Finset.univ.filter (fun x ↦ isCore x = false)

private def coreUpsetsOf {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] (isCore : P → Bool) : Finset (Finset P) :=
  (coreFinsetOf isCore).powerset.filter
    (fun C ↦ ∀ x ∈ C, ∀ y ∈ coreFinsetOf isCore, x ≤ y → y ∈ C)

private def allowedLeavesOf {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· < ·) : P → P → Prop)] (isCore : P → Bool) (C : Finset P) : Finset P :=
  (leafFinsetOf isCore).filter (fun x ↦ ∀ y ∈ coreFinsetOf isCore, x < y → y ∈ C)

private lemma card_upsets_eq_sum_pow {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] [DecidableRel ((· < ·) : P → P → Prop)]
    (isCore : P → Bool)
    (hup : ∀ ⦃x y : P⦄, isCore x = true → x ≤ y → isCore y = true)
    (hleaf : ∀ ⦃x y : P⦄, isCore x = false → isCore y = false → x ≤ y → x = y) :
    Fintype.card {U : Finset P // ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U} =
      ∑ C ∈ coreUpsetsOf isCore, 2 ^ (allowedLeavesOf isCore C).card := by
  let cf := coreFinsetOf isCore
  let lf := leafFinsetOf isCore
  have hdisj : Disjoint cf lf := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    rw [h1] at h2; cases h2
  have hunion : cf ∪ lf = Finset.univ := by
    ext x
    simp only [cf, lf, coreFinsetOf, leafFinsetOf, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    cases isCore x <;> simp
  let heqv : {U : Finset P // ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U} ≃
      Σ C : {C : Finset P // C ∈ coreUpsetsOf isCore},
        {L : Finset P // L ⊆ allowedLeavesOf isCore C.1} :=
    { toFun := fun U ↦
        ⟨⟨U.1 ∩ cf, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          fun x hx y hy hxy ↦ Finset.mem_inter.mpr
            ⟨U.2 x (Finset.mem_inter.mp hx).1 y hxy, hy⟩⟩⟩,
         ⟨U.1 ∩ lf, fun x hx ↦ by
          obtain ⟨hxU, hxlf⟩ := Finset.mem_inter.mp hx
          refine Finset.mem_filter.mpr ⟨hxlf, fun y hy (hxy : x < y) ↦ Finset.mem_inter.mpr
            ⟨U.2 x hxU y (le_of_lt hxy), hy⟩⟩⟩⟩
      invFun := fun ⟨C, L⟩ ↦
        ⟨C.1 ∪ L.1, fun x hx y hxy ↦ by
          have hCsub : C.1 ⊆ cf := Finset.mem_powerset.mp (Finset.mem_filter.mp C.2).1
          have hCup := (Finset.mem_filter.mp C.2).2
          rcases Finset.mem_union.mp hx with hxC | hxL
          · have hycf : y ∈ cf := Finset.mem_filter.mpr
              ⟨Finset.mem_univ y, hup (Finset.mem_filter.mp (hCsub hxC)).2 hxy⟩
            exact Finset.mem_union_left _ (hCup x hxC y hycf hxy)
          · have hxmem : x ∈ allowedLeavesOf isCore C.1 := L.2 hxL
            dsimp only [allowedLeavesOf, lf] at hxmem
            have hxall := Finset.mem_filter.mp hxmem
            rcases eq_or_lt_of_le hxy with rfl | hlt
            · exact Finset.mem_union_right _ hxL
            · have hycore : isCore y = true := by
                cases hy : isCore y with
                | true => rfl
                | false =>
                  exact absurd (hleaf (Finset.mem_filter.mp hxall.1).2 hy hxy) hlt.ne
              have hycf : y ∈ cf := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hycore⟩
              exact Finset.mem_union_left _ (hxall.2 y hycf hlt)⟩
      left_inv := fun U ↦ Subtype.ext (by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        have hx : x ∈ cf ∨ x ∈ lf := Finset.mem_union.mp (hunion ▸ Finset.mem_univ x)
        tauto)
      right_inv := fun ⟨C, L⟩ ↦ by
        have hCsub : C.1 ⊆ cf := Finset.mem_powerset.mp (Finset.mem_filter.mp C.2).1
        have hLsub : L.1 ⊆ lf := L.2.trans (Finset.filter_subset _ lf)
        have h1 : (C.1 ∪ L.1) ∩ cf = C.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxcf⟩ ↦ hx.elim id (fun hxL ↦
            False.elim (Finset.disjoint_left.mp hdisj hxcf (hLsub hxL))),
            fun hxC ↦ ⟨Or.inl hxC, hCsub hxC⟩⟩
        have h2 : (C.1 ∪ L.1) ∩ lf = L.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxlf⟩ ↦ hx.elim (fun hxC ↦
            False.elim (Finset.disjoint_left.mp hdisj (hCsub hxC) hxlf)) id,
            fun hxL ↦ ⟨Or.inr hxL, hLsub hxL⟩⟩
        rcases C with ⟨C, hC⟩
        rcases L with ⟨L, hL⟩
        simp only at h1 h2
        have mk_eq : ∀ {C₁ C₂ : Finset P} (hC₁ : C₁ ∈ coreUpsetsOf isCore)
            (hC₂ : C₂ ∈ coreUpsetsOf isCore) {L₁ L₂ : Finset P}
            (hL₁ : L₁ ⊆ allowedLeavesOf isCore C₁) (hL₂ : L₂ ⊆ allowedLeavesOf isCore C₂),
            C₁ = C₂ → L₁ = L₂ →
            (⟨⟨C₁, hC₁⟩, ⟨L₁, hL₁⟩⟩ : Σ C : {C : Finset P // C ∈ coreUpsetsOf isCore},
              {L : Finset P // L ⊆ allowedLeavesOf isCore C.1}) = ⟨⟨C₂, hC₂⟩, ⟨L₂, hL₂⟩⟩ := by
          rintro C₁ C₂ hC₁ hC₂ L₁ L₂ hL₁ hL₂ rfl rfl
          rfl
        exact mk_eq _ hC _ hL h1 h2 }
  rw [Fintype.card_congr heqv, Fintype.card_sigma]
  have hsub_card (S : Finset P) : Fintype.card {L : Finset P // L ⊆ S} = 2 ^ S.card := by
    have heq : {L : Finset P // L ⊆ S} ≃ ↥S.powerset :=
      ⟨fun L ↦ ⟨L.1, Finset.mem_powerset.mpr L.2⟩,
       fun L ↦ ⟨L.1, Finset.mem_powerset.mp L.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powerset]
  simp_rw [hsub_card]
  exact Finset.sum_coe_sort (coreUpsetsOf isCore) fun C ↦ 2 ^ (allowedLeavesOf isCore C).card

/-- Little-endian binary mask of a Boolean list. -/
@[expose] def toMask : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * toMask bs

private lemma toMask_lt (bs : List Bool) : toMask bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [toMask]
  | cons b bs ih => cases b <;> simp [toMask, Nat.pow_succ] <;> omega

private lemma testBit_toMask_lt (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
    (toMask bs).testBit i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [toMask, Nat.testBit_zero]
    | succ j =>
      have hj : j < bs.length := Nat.lt_of_succ_lt_succ hi
      have hdiv : toMask (b :: bs) / 2 = toMask bs := by
        cases b <;> simp [toMask] ; omega
      rw [Nat.testBit_succ, hdiv, ih j hj]
      rfl

private lemma testBit_eq_false_of_lt_two_pow {n k i : ℕ} (hn : n < 2 ^ k) (hki : k ≤ i) :
    n.testBit i = false := by
  induction k generalizing n i with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp
  | succ k ih =>
    cases i with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ]
      exact ih (by rw [Nat.pow_succ] at hn; omega) (by omega)

private lemma land_eq_self_iff_testBit {m u : ℕ} :
    m &&& u = u ↔ ∀ i : ℕ, u.testBit i = true → m.testBit i = true := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ Nat.eq_of_testBit_eq fun i ↦ ?_⟩
  · have h1 : (m &&& u).testBit i = u.testBit i := congrArg (·.testBit i) h
    rw [Nat.testBit_and, hi, Bool.and_true] at h1
    exact h1
  · rw [Nat.testBit_and]
    cases hu : u.testBit i with
    | false => simp
    | true => simp [h i hu]

private def maskFinset {P : Type*} [DecidableEq P] : List P → ℕ → Finset P
  | [], _ => ∅
  | x :: xs, m =>
    let rest := maskFinset xs (m / 2)
    if m % 2 = 1 then insert x rest else rest

private lemma maskFinset_subset {P : Type*} [DecidableEq P] (xs : List P) (m : ℕ) :
    maskFinset xs m ⊆ xs.toFinset := by
  induction xs generalizing m with
  | nil => simp [maskFinset]
  | cons x xs ih =>
    simp only [maskFinset, List.toFinset_cons]
    split_ifs
    · exact Finset.insert_subset_insert x (ih (m / 2))
    · exact (ih (m / 2)).trans (Finset.subset_insert x xs.toFinset)

private lemma mem_maskFinset_iff_testBit {P : Type*} [DecidableEq P]
    {xs : List P} (hnd : xs.Nodup) (m i : ℕ) (hi : i < xs.length) :
    xs[i] ∈ maskFinset xs m ↔ m.testBit i = true := by
  induction xs generalizing m i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hx_not : x ∉ maskFinset xs (m / 2) := fun hm ↦
      hx (List.mem_toFinset.mp (maskFinset_subset xs (m / 2) hm))
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, maskFinset, Nat.testBit_zero, decide_eq_true_eq]
      split_ifs with hmod <;> simp [hx_not, hmod]
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      have hne : xs[j] ≠ x := fun heq ↦ hx (heq ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, maskFinset, Nat.testBit_succ]
      split_ifs
      · simp [hne, ih hxs (m / 2) j hj]
      · exact ih hxs (m / 2) j hj

private def finsetToMask {P : Type*} [DecidableEq P] (xs : List P) (C : Finset P) : ℕ :=
  toMask (xs.map (fun x ↦ decide (x ∈ C)))

private lemma finsetToMask_lt {P : Type*} [DecidableEq P] (xs : List P) (C : Finset P) :
    finsetToMask xs C < 2 ^ xs.length := by
  simpa [finsetToMask] using toMask_lt (xs.map (fun x ↦ decide (x ∈ C)))

private lemma maskFinset_finsetToMask {P : Type*} [DecidableEq P]
    {xs : List P} (hnd : xs.Nodup) {C : Finset P} (hC : C ⊆ xs.toFinset) :
    maskFinset xs (finsetToMask xs C) = C := by
  induction xs generalizing C with
  | nil =>
    simp only [List.toFinset_nil, Finset.subset_empty] at hC
    subst hC; rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hdiv : finsetToMask (x :: xs) C / 2 = finsetToMask xs (C.erase x) := by
      have hmap : xs.map (fun y ↦ decide (y ∈ C)) = xs.map (fun y ↦ decide (y ∈ C.erase x)) := by
        refine List.map_congr_left fun y hy ↦ ?_
        have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
        simp [Finset.mem_erase, hyx]
      simp only [finsetToMask, List.map_cons, toMask, hmap]
      split_ifs <;> omega
    have hsub : C.erase x ⊆ xs.toFinset := by
      intro y hy
      have hyC := hC (Finset.mem_of_mem_erase hy)
      have hyC' : y = x ∨ y ∈ xs := by
        simpa [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] using hyC
      exact List.mem_toFinset.mpr (hyC'.resolve_left (Finset.ne_of_mem_erase hy))
    have hmod : finsetToMask (x :: xs) C % 2 = 1 ↔ x ∈ C := by
      simp only [finsetToMask, List.map_cons, toMask]
      split_ifs with h <;> simp_all
    simp only [maskFinset, hdiv, ih hxs hsub]
    split_ifs with hm
    · exact Finset.insert_erase (hmod.mp hm)
    · exact Finset.erase_eq_of_notMem (mt hmod.mpr hm)

private lemma finsetToMask_maskFinset {P : Type*} [DecidableEq P]
    {xs : List P} (hnd : xs.Nodup) {m : ℕ} (hm : m < 2 ^ xs.length) :
    finsetToMask xs (maskFinset xs m) = m := by
  induction xs generalizing m with
  | nil =>
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hx_not : x ∉ maskFinset xs (m / 2) := fun h ↦
      hx (List.mem_toFinset.mp (maskFinset_subset xs (m / 2) h))
    have hmap : xs.map (fun y ↦ decide (y ∈ maskFinset (x :: xs) m)) =
        xs.map (fun y ↦ decide (y ∈ maskFinset xs (m / 2))) := by
      refine List.map_congr_left fun y hy ↦ ?_
      have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
      simp only [maskFinset]
      split_ifs <;> simp [Finset.mem_insert, hyx]
    have hxmem : x ∈ maskFinset (x :: xs) m ↔ m % 2 = 1 := by
      simp only [maskFinset]
      split_ifs with h <;> simp [hx_not, h]
    have hm' : m / 2 < 2 ^ xs.length := by
      simp only [List.length_cons, Nat.pow_succ] at hm; omega
    have hrec := ih hxs hm'
    simp only [finsetToMask, List.map_cons, toMask, hmap] at hrec ⊢
    rw [hrec]
    split_ifs with hdec
    · have h1 := hxmem.mp (of_decide_eq_true hdec); omega
    · have h0 : ¬ m % 2 = 1 := fun h1 ↦ hdec (decide_eq_true (hxmem.mpr h1)); omega

/-- Bitmask encoding a Boolean predicate along an ordered list `xs`. -/
@[expose] def relMask {P : Type*} (xs : List P) (p : P → Bool) : ℕ :=
  toMask (xs.map p)

private lemma land_relMask_iff {P : Type*} [DecidableEq P]
    {xs : List P} (hnd : xs.Nodup) (m : ℕ) (p : P → Bool) :
    m &&& relMask xs p = relMask xs p ↔ ∀ y ∈ xs, p y = true → y ∈ maskFinset xs m := by
  rw [land_eq_self_iff_testBit]
  refine ⟨fun h y hy hpy ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [mem_maskFinset_iff_testBit hnd m i hi]
    apply h i
    have hlt : i < (xs.map p).length := by simpa using hi
    rw [relMask, testBit_toMask_lt _ i hlt]
    simpa using hpy
  · by_cases hilt : i < xs.length
    · have hlt : i < (xs.map p).length := by simpa using hilt
      rw [relMask, testBit_toMask_lt _ i hlt] at hi
      simp only [List.getElem_map] at hi
      rw [← mem_maskFinset_iff_testBit hnd m i hilt]
      exact h xs[i] (List.getElem_mem hilt) hi
    · have hge : (xs.map p).length ≤ i := by simpa using Nat.le_of_not_lt hilt
      have hfalse := testBit_eq_false_of_lt_two_pow (toMask_lt (xs.map p)) hge
      change (relMask xs p).testBit i = false at hfalse
      rw [hfalse] at hi
      cases hi

/-- Check whether bitmask `m` is upward-closed with respect to `coreMasks`. -/
@[expose] def checkUpsetAux (m : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, u :: us => (!m.testBit i || (m &&& u == u)) && checkUpsetAux m (i + 1) us

private lemma checkUpsetAux_eq_true_iff (m : ℕ) :
    ∀ (i : ℕ) (us : List ℕ),
      checkUpsetAux m i us = true ↔
        ∀ (j : ℕ) (hj : j < us.length), m.testBit (i + j) = true → m &&& us[j] = us[j]
  | _, [] => by simp [checkUpsetAux]
  | i, u :: us => by
    simp only [checkUpsetAux, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, checkUpsetAux_eq_true_iff m (i + 1) us]
    refine ⟨fun ⟨h0, hrest⟩ j hj hbit ↦ ?_, fun hall ↦ ⟨?_, fun j hj hbit ↦ ?_⟩⟩
    · cases j with
      | zero =>
        simp only [Nat.add_zero] at hbit
        exact h0.resolve_left (by simp [hbit])
      | succ j' =>
        have hj' : j' < us.length := Nat.lt_of_succ_lt_succ hj
        have hbit' : m.testBit (i + 1 + j') = true := by
          have heq : i + 1 + j' = i + (j' + 1) := by omega
          exact heq ▸ hbit
        exact hrest j' hj' hbit'
    · by_cases hbi : m.testBit i = true
      · exact Or.inr (hall 0 (Nat.zero_lt_succ _) (by simpa using hbi))
      · exact Or.inl (Bool.eq_false_iff.mpr hbi)
    · have hbit' : m.testBit (i + (j + 1)) = true := by
        have heq : i + (j + 1) = i + 1 + j := by omega
        exact heq ▸ hbit
      exact hall (j + 1) (Nat.succ_lt_succ hj) hbit'

/-- Recursive bitmask tree counter summing valid upset completions over core/leaf masks. -/
@[expose] def sumUpsetsTree (coreMasks leafMasks : List ℕ) : ℕ → ℕ → ℕ
  | 0, m => if checkUpsetAux m 0 coreMasks then
      2 ^ (leafMasks.filter (fun u ↦ m &&& u == u)).length else 0
  | k + 1, m => sumUpsetsTree coreMasks leafMasks k m + sumUpsetsTree coreMasks leafMasks k (m +
    2 ^ k)

/-- Bitmask branch-and-bound counter for the number of upsets in a finite core/leaf poset. -/
@[expose] def countUpsetsMask (coreMasks leafMasks : List ℕ) (k : ℕ) : ℕ :=
  sumUpsetsTree coreMasks leafMasks k 0

@[simp] theorem countUpsetsMask_def (coreMasks leafMasks : List ℕ) (k : ℕ) :
    countUpsetsMask coreMasks leafMasks k = sumUpsetsTree coreMasks leafMasks k 0 := rfl

private lemma sumUpsetsTree_eq_sum (coreMasks leafMasks : List ℕ) :
    ∀ (k m : ℕ), sumUpsetsTree coreMasks leafMasks k m =
      ∑ i ∈ Finset.range (2 ^ k),
        if checkUpsetAux (m + i) 0 coreMasks = true then
          2 ^ (leafMasks.filter (fun u ↦ (m + i) &&& u == u)).length
        else 0
  | 0, m => by simp [sumUpsetsTree]
  | k + 1, m => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [sumUpsetsTree, sumUpsetsTree_eq_sum coreMasks leafMasks k m,
      sumUpsetsTree_eq_sum coreMasks leafMasks k (m + 2 ^ k), hpow, Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd : m + 2 ^ k + i = m + (2 ^ k + i) := by omega
    rw [hadd]

lemma card_upsets_eq_countUpsetsMask {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    [DecidableRel ((· < ·) : P → P → Prop)]
    (isCore : P → Bool)
    (hup : ∀ ⦃x y : P⦄, isCore x = true → x ≤ y → isCore y = true)
    (hleaf : ∀ ⦃x y : P⦄, isCore x = false → isCore y = false → x ≤ y → x = y)
    (coreList leafList : List P)
    (hcore_nd : coreList.Nodup) (hcore_mem : ∀ x : P, x ∈ coreList ↔ isCore x = true)
    (hleaf_nd : leafList.Nodup) (hleaf_mem : ∀ x : P, x ∈ leafList ↔ isCore x = false) :
    Fintype.card {U : Finset P // ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U} =
      countUpsetsMask
        (coreList.map (fun x ↦ relMask coreList (fun y ↦ decide (x ≤ y))))
        (leafList.map (fun z ↦ relMask coreList (fun y ↦ decide (z < y))))
        coreList.length := by
  rw [card_upsets_eq_sum_pow isCore hup hleaf]
  let cf := coreFinsetOf isCore
  let lf := leafFinsetOf isCore
  have hcf_eq : cf = coreList.toFinset := by ext x; simp [cf, coreFinsetOf, hcore_mem]
  have hlf_eq : lf = leafList.toFinset := by ext x; simp [lf, leafFinsetOf, hleaf_mem]
  let coreMasks := coreList.map (fun x ↦ relMask coreList (fun y ↦ decide (x ≤ y)))
  let leafMasks := leafList.map (fun z ↦ relMask coreList (fun y ↦ decide (z < y)))
  have hpow_eq : ∑ C ∈ coreUpsetsOf isCore, 2 ^ (allowedLeavesOf isCore C).card =
      ∑ C ∈ cf.powerset,
        if ∀ x ∈ C, ∀ y ∈ cf, x ≤ y → y ∈ C then 2 ^ (allowedLeavesOf isCore C).card else 0 := by
    simp [coreUpsetsOf, cf, Finset.sum_filter]
  rw [hpow_eq, countUpsetsMask, sumUpsetsTree_eq_sum]
  simp only [Nat.zero_add]
  symm
  refine Finset.sum_nbij (fun m ↦ maskFinset coreList m)
    (fun m _ ↦ Finset.mem_powerset.mpr (hcf_eq ▸ maskFinset_subset coreList m))
    (fun m₁ hm₁ m₂ hm₂ (heq : maskFinset coreList m₁ = maskFinset coreList m₂) ↦ by
      rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
      rw [← finsetToMask_maskFinset hcore_nd hm₁, ← finsetToMask_maskFinset hcore_nd hm₂, heq])
    (fun C hC ↦ ⟨finsetToMask coreList C,
      Finset.mem_coe.mpr (Finset.mem_range.mpr (finsetToMask_lt coreList C)),
      maskFinset_finsetToMask hcore_nd (hcf_eq ▸ Finset.mem_powerset.mp hC)⟩)
    (fun m _ ↦ ?_)
  have hcond : checkUpsetAux m 0 coreMasks = true ↔
      ∀ x ∈ maskFinset coreList m, ∀ y ∈ cf, x ≤ y → y ∈ maskFinset coreList m := by
    rw [checkUpsetAux_eq_true_iff]
    simp only [Nat.zero_add, coreMasks, List.length_map, List.getElem_map]
    refine ⟨fun hall x hx y hy hxy ↦ ?_, fun hall j hj hbit ↦ ?_⟩
    · have hxsub : x ∈ cf := hcf_eq ▸ maskFinset_subset coreList m hx
      have hxcore : x ∈ coreList := (hcore_mem x).mpr (Finset.mem_filter.mp hxsub).2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxcore
      have hbit : m.testBit j = true := (mem_maskFinset_iff_testBit hcore_nd m j hj).mp hx
      have hland := (land_relMask_iff hcore_nd m (fun y ↦ decide (coreList[j] ≤ y))).mp
        (hall j hj hbit) y ((hcore_mem y).mpr (Finset.mem_filter.mp hy).2)
      exact hland (decide_eq_true hxy)
    · have hx : coreList[j] ∈ maskFinset coreList m :=
        (mem_maskFinset_iff_testBit hcore_nd m j hj).mpr hbit
      rw [land_relMask_iff hcore_nd]
      intro y hy hle
      exact hall coreList[j] hx y (hcf_eq ▸ List.mem_toFinset.mpr hy) (of_decide_eq_true hle)
  have hleaf_card : (allowedLeavesOf isCore (maskFinset coreList m)).card =
      (leafMasks.filter (fun u ↦ m &&& u == u)).length := by
    have hfilt : allowedLeavesOf isCore (maskFinset coreList m) =
        (leafList.filter (fun z ↦
          m &&& relMask coreList (fun y ↦ decide (z < y)) ==
            relMask coreList (fun y ↦ decide (z < y)))).toFinset := by
      ext z
      rw [allowedLeavesOf, Finset.mem_filter, List.mem_toFinset, List.mem_filter]
      have hz_iff : z ∈ lf ↔ z ∈ leafList := by rw [hlf_eq, List.mem_toFinset]
      refine and_congr hz_iff ?_
      rw [beq_iff_eq, land_relMask_iff hcore_nd]
      refine ⟨fun hall y hy hlt ↦ hall y (Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, (hcore_mem y).mp hy⟩) (of_decide_eq_true hlt),
        fun hall y hy hlt ↦ hall y ((hcore_mem y).mpr (Finset.mem_filter.mp hy).2)
          (decide_eq_true hlt)⟩
    rw [hfilt, List.toFinset_card_of_nodup (hleaf_nd.filter _)]
    simp only [leafMasks, List.filter_map, List.length_map]
    rfl
  split_ifs with h1 h2 h2
  · exact congrArg (2 ^ ·) hleaf_card.symm
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · rfl

/-- Explicit list enumeration of all elements of `AlgPosetHi n`. -/
@[expose] def algPosetHiList (n : ℕ) : List (AlgPosetHi n) :=
  (validPrevList false n n).attach.map fun x ↦
    ⟨x.1, (mem_validPrevList_iff false n n x.1).mp x.2⟩

lemma algPosetHiList_nodup (n : ℕ) : (algPosetHiList n).Nodup :=
  (validPrevList_nodup false n n).attach.map fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

lemma mem_algPosetHiList (n : ℕ) (p : AlgPosetHi n) : p ∈ algPosetHiList n :=
  List.mem_map.mpr ⟨⟨p.1, (mem_validPrevList_iff false n n p.1).mpr p.2⟩,
    List.mem_attach _ _, rfl⟩

end CountingBridges

end Papers.arxiv_2607_18852
