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
public import Papers.arxiv_2607_18852.SubtractiveOrderable
public import Papers.arxiv_2607_18852.MastingAndPure
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.BoundedHeightAndWidth
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.FreeHilbertAlgebras
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import Papers.arxiv_2607_18852.WidthOnePoset

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Card


/-!
# Width-One Free Spectra for Hilbert Algebras (`arXiv:2607.18852v1`, Section 8.2.1)

Formalization of `lem:width1-S`, `thm:width1-spectrum`, and `ex:width1-values` from Section 8.2.1
of Kowalski and Słomczyńska, *A generic construction of free algebras in varieties of Hilbert
algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lem_width1_S_finset`, `lem_width1_S`: intersection cardinalities `|⋂ S(x_{i_t})|` for
  `r < n` (`4 a(n - r) - 1`) and `r = n` (`1`) (`lem:width1-S`).
- `thm_width1_spectrum`: closed alternating binomial formula for `|F_{Hb_1}(n)|` over `ℤ` and `ℚ`
  (`thm:width1-spectrum`).
- `orderedBell_five`, `orderedBell_six`, `ex_width1_values_six`, `ex_width1_values`: exact
  poset and free-algebra counts for `n = 1..4`, tight bounds for `n = 5`, and the `n = 6` bound
  `10^651 < |F_{Hb_1}(6)| < 10^652` refuting the paper's `> 10^652` (`ex:width1-values`).

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`), Section 8.2.1 (`lem:width1-S`, `thm:width1-spectrum`, `ex:width1-values`).
See `Papers/arxiv-2607.18852/README.md` (`## Formalization Notes`) for `n = 6` in
`ex:width1-values`.
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra)

/-! ### 2. Intersection of Generator Sets `S(x_i)` (`lem:width1-S`) -/

section WidthOneS

private lemma mem_cmMapSSet_iot_iff {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    {μ : CmPoset hilbertLanguage (FreeHi V n)} {i : Fin n} :
    μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot V (ULift.{w} (Fin n)) (ULift.up i)) ↔
      i ∉ freeOneSetHi μ.1 ∧
        ∀ ν : CmPoset hilbertLanguage (FreeHi V n), μ < ν → i ∈ freeOneSetHi ν.1 := by
  rw [mem_cmMapSSet_iff]
  let x : FreeHi V n := FreeAlgebra.iot V (ULift.{w} (Fin n)) (ULift.up i)
  refine ⟨fun heq ↦ ⟨fun hi ↦ (lt_cmCover μ).ne <| by
      rwa [sup_of_le_left (Congruence.principal_le_iff.mpr (mem_freeOneSetHi_iff.mp hi))] at heq,
    fun ν hμν ↦ mem_freeOneSetHi_iff.mpr <| Congruence.principal_le_iff.mp <|
      ((le_sup_right : Congruence.principal (oneVal hilbertOneTerm _) x ≤ _).trans_eq heq).trans
        (cmCover_le_of_lt hμν)⟩, fun ⟨hnot, hall⟩ ↦ ?_⟩
  have hlt : μ.1 < μ.1 ⊔ Congruence.principal (oneVal hilbertOneTerm _) x :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hnot (mem_freeOneSetHi_iff.mpr
      ((heq ▸ le_sup_right) (Congruence.self_principal _ _)))
  refine le_antisymm (sup_le (lt_cmCover μ).le ?_) (cmCover_le_of_lt hlt)
  rw [cmCover_eq_sInf_cmPoset μ]
  exact le_iInf fun ν ↦ Congruence.principal_le_iff.mpr (mem_freeOneSetHi_iff.mp (hall ν.1 ν.2))

private def chainMin {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) : Finset ι :=
  if h : S.Nonempty then S.inf' h id else ∅

private lemma chainMin_eq_inf' {ι : Type*} [DecidableEq ι] {S : Finset (Finset ι)}
    (h : S.Nonempty) : chainMin S = S.inf' h id := by rw [chainMin]; split_ifs; rfl

private lemma chainMin_singleton {ι : Type*} [DecidableEq ι] (L : Finset ι) :
    chainMin {L} = L := by
  rw [chainMin_eq_inf' (Finset.singleton_nonempty L), Finset.inf'_singleton, id_eq]

private lemma validChainsIn_min_mem {ι : Type*} [DecidableEq ι] {Y : Finset ι}
    {S : Finset (Finset ι)} (hS : S ∈ validChainsIn Y) :
    chainMin S ∈ S ∧ ∀ M ∈ S, chainMin S ⊆ M := by
  obtain ⟨_, hSne, hchain, _⟩ := mem_validChainsIn.mp hS
  obtain ⟨L₀, hL₀, hmin⟩ := S.exists_minimal hSne
  have hinf : S.inf' hSne id = L₀ := le_antisymm (Finset.inf'_le id hL₀)
    (Finset.le_inf' hSne id fun M hM ↦ by
      by_cases heq : L₀ = M; · exact heq.le
      rcases hchain hL₀ hM heq with hlt | hgt
      exacts [hlt.le, absurd hgt.le fun h ↦ heq (le_antisymm (hmin hM h) h)])
  rw [chainMin_eq_inf' hSne]; exact ⟨hinf ▸ hL₀, fun M hM ↦ Finset.inf'_le id hM⟩

private lemma chainMin_insert {ι : Type*} [DecidableEq ι] {L : Finset ι}
    {S : Finset (Finset ι)} (hSne : S.Nonempty) (hL : L ⊆ chainMin S) :
    chainMin (insert L S) = L := by
  rw [chainMin_eq_inf' (Finset.insert_nonempty L S)]
  refine le_antisymm (Finset.inf'_le id (Finset.mem_insert_self L S))
    (Finset.le_inf' _ id fun M hM ↦ ?_)
  rcases Finset.mem_insert.mp hM with rfl | hMS; · exact le_rfl
  rw [chainMin_eq_inf' hSne] at hL; exact hL.trans (Finset.inf'_le id hMS)

private lemma validChainsIn_erase_min {ι : Type*} [DecidableEq ι] {Y : Finset ι}
    {S : Finset (Finset ι)} (hS : S ∈ validChainsIn Y) (h2 : 2 ≤ S.card) :
    S.erase (chainMin S) ∈ validChainsIn Y := by
  obtain ⟨hsub, _, hchain, hneY⟩ := mem_validChainsIn.mp hS
  have hne : (S.erase (chainMin S)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (validChainsIn_min_mem hS).1]; omega
  exact mem_validChainsIn.mpr ⟨(Finset.erase_subset _ _).trans hsub, hne,
    hchain.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)),
    fun M hM ↦ hneY M (Finset.mem_of_mem_erase hM)⟩

private noncomputable def matchChains {n : ℕ} (T : Finset (Fin n)) :
    Finset (Finset (Finset (Fin n))) :=
  (validChainsIn (Finset.univ : Finset (Fin n))).filter fun S ↦
    chainMin S ⊆ Tᶜ ∧ ∀ M ∈ S, M ≠ chainMin S → T ⊆ M

private lemma chainOfCm_min {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) :
    chainMin (chainOfCm μ) = oneFinset μ.1 := by
  have hmem : oneFinset μ.1 ∈ chainOfCm μ := (mem_chainOfCm n).mpr ⟨μ, le_rfl, rfl⟩
  rw [chainMin_eq_inf' ⟨_, hmem⟩]
  refine le_antisymm (Finset.inf'_le id hmem) (Finset.le_inf' _ id fun M hM ↦ ?_)
  obtain ⟨ν, hle, rfl⟩ := (mem_chainOfCm n).mp hM
  rcases eq_or_lt_of_le hle with rfl | hlt; exacts [le_rfl, (oneFinset_lt_of_lt hlt).le]

private lemma chainOfCm_mem_matchChains_iff {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    (T : Finset (Fin n)) (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) :
    chainOfCm μ ∈ matchChains T ↔
      ∀ i ∈ T, μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i)) := by
  rw [matchChains, Finset.mem_filter, and_iff_right (chainOfCm_mem_validChainsIn μ), chainOfCm_min]
  simp only [mem_cmMapSSet_iot_iff]
  refine ⟨fun ⟨hsub, hall⟩ i hiT ↦ ⟨fun hm ↦ Finset.mem_compl.mp (hsub (mem_oneFinset.mpr hm))
    hiT, fun ν hμν ↦ mem_oneFinset.mp (hall _ ((mem_chainOfCm n).mpr ⟨ν, hμν.le, rfl⟩)
      (oneFinset_lt_of_lt hμν).ne' hiT)⟩, fun hall ↦ ⟨fun i hi ↦ Finset.mem_compl.mpr fun hiT ↦
    (hall i hiT).1 (mem_oneFinset.mp hi), fun M hM hne i hiT ↦ ?_⟩⟩
  obtain ⟨ν, hle, rfl⟩ := (mem_chainOfCm n).mp hM
  rcases eq_or_lt_of_le hle with rfl | hlt
  exacts [absurd rfl hne, mem_oneFinset.mpr ((hall i hiT).2 ν hlt)]

private lemma card_matchChains_univ {n : ℕ} (hn : 1 ≤ n) :
    (matchChains (Finset.univ : Finset (Fin n))).card = 1 := by
  suffices h : matchChains (Finset.univ : Finset (Fin n)) = {({∅} : Finset (Finset (Fin n)))} by
    rw [h, Finset.card_singleton]
  ext S; simp only [matchChains, Finset.mem_filter, Finset.mem_singleton, Finset.compl_univ]
  refine ⟨fun ⟨hSv, hinf0, hall⟩ ↦ ?_, fun hS ↦ ?_⟩
  · have h0 : chainMin S = ∅ := Finset.subset_empty.mp hinf0
    ext M; rw [Finset.mem_singleton]
    exact ⟨fun hMS ↦ by_contra fun hM0 ↦ (mem_validChainsIn.mp hSv).2.2.2 M hMS
        (Finset.eq_univ_iff_forall.mpr fun i ↦ hall M hMS (h0 ▸ hM0) (Finset.mem_univ i)),
      fun hM ↦ hM ▸ h0 ▸ (validChainsIn_min_mem hSv).1⟩
  · rw [hS]; have h0ne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h ↦
      Finset.notMem_empty (⟨0, hn⟩ : Fin n) (h ▸ Finset.mem_univ _)
    refine ⟨mem_validChainsIn.mpr ⟨fun L hL ↦ (Finset.mem_singleton.mp hL).symm ▸
      Finset.mem_powerset.mpr (Finset.empty_subset _), ⟨∅, Finset.mem_singleton_self _⟩,
      by simp, fun L hL ↦ (Finset.mem_singleton.mp hL).symm ▸ h0ne⟩, by rw [chainMin_singleton],
      fun M hM hne ↦ absurd (Finset.mem_singleton.mp hM) (by simpa [chainMin_singleton] using hne)⟩

private lemma card_validChainsIn_card_one {ι : Type*} [DecidableEq ι] {Y : Finset ι} :
    ((validChainsIn Y).filter fun C ↦ C.card = 1).card = 2 ^ Y.card - 1 := by
  have hbij : ((validChainsIn Y).filter fun C ↦ C.card = 1).card = (Y.powerset.erase Y).card :=
    Finset.card_bij (fun C _ ↦ chainMin C)
      (fun _ hC ↦ let hCv := (Finset.mem_filter.mp hC).1; let hm := (validChainsIn_min_mem hCv).1
        Finset.mem_erase.mpr
          ⟨(mem_validChainsIn.mp hCv).2.2.2 _ hm, (mem_validChainsIn.mp hCv).1 hm⟩)
      (fun _ hC₁ _ hC₂ heq ↦ by
        obtain ⟨_, hx₁⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hC₁).2
        obtain ⟨_, hx₂⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hC₂).2
        rw [hx₁, chainMin_singleton] at heq; rw [hx₂, chainMin_singleton] at heq
        rw [hx₁, hx₂, heq])
      (fun L hL ↦ let ⟨hLne, hLsub⟩ := Finset.mem_erase.mp hL
        ⟨{L}, Finset.mem_filter.mpr ⟨mem_validChainsIn.mpr ⟨fun K hK ↦
          (Finset.mem_singleton.mp hK).symm ▸ hLsub, ⟨L, Finset.mem_singleton_self L⟩, by simp,
          fun K hK ↦ (Finset.mem_singleton.mp hK).symm ▸ hLne⟩, Finset.card_singleton L⟩,
          chainMin_singleton L⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_powerset.mpr le_rfl), Finset.card_powerset]

private lemma inter_compl_union_self {n : ℕ} {T K : Finset (Fin n)} (hK : K ⊆ Tᶜ) :
    (K ∪ T) ∩ Tᶜ = K := by
  ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
  exact ⟨fun ⟨h, hni⟩ ↦ h.resolve_right hni, fun hi ↦ ⟨Or.inl hi, Finset.mem_compl.mp (hK hi)⟩⟩

private lemma inter_compl_union_of_subset {n : ℕ} {T M : Finset (Fin n)} (hTM : T ⊆ M) :
    M ∩ Tᶜ ∪ T = M := by
  ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
  exact ⟨fun h ↦ h.elim And.left fun hi ↦ hTM hi,
    fun hi ↦ by by_cases hiT : i ∈ T; exacts [Or.inr hiT, Or.inl ⟨hi, hiT⟩]⟩

private lemma matchChains_erase_inter {n : ℕ} {T : Finset (Fin n)} {S : Finset (Finset (Fin n))}
    (hS : S ∈ matchChains T) (h2 : 2 ≤ S.card) :
    let S' := S.erase (chainMin S); let C := S'.image (· ∩ Tᶜ)
    C ∈ validChainsIn Tᶜ ∧ C.image (· ∪ T) = S' ∧ chainMin C = chainMin S' ∩ Tᶜ := by
  obtain ⟨hSv, _, hall⟩ := Finset.mem_filter.mp hS
  have hS'v := validChainsIn_erase_min hSv h2
  obtain ⟨_, hS'ne, hS'chain, hS'neUniv⟩ := mem_validChainsIn.mp hS'v
  let S' := S.erase (chainMin S); let C := S'.image (· ∩ Tᶜ)
  have hT_sub : ∀ M ∈ S', T ⊆ M := fun M hM ↦
    hall M (Finset.mem_of_mem_erase hM) (Finset.ne_of_mem_erase hM)
  have hlt_inter : ∀ {M₁ M₂ : Finset (Fin n)}, T ⊆ M₁ → T ⊆ M₂ → M₁ < M₂ → M₁ ∩ Tᶜ < M₂ ∩ Tᶜ :=
    fun h1 h2 hlt ↦ Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_inter_right hlt.le, fun heq ↦ hlt.ne <| by
        rw [← inter_compl_union_of_subset h1, ← inter_compl_union_of_subset h2, heq]⟩
  have hCv : C ∈ validChainsIn Tᶜ := mem_validChainsIn.mpr
    ⟨fun K hK ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp hK; h ▸ Finset.mem_powerset.mpr
      Finset.inter_subset_right, hS'ne.image _,
     fun K₁ hK₁ K₂ hK₂ hne ↦ by
      obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp hK₁
      obtain ⟨M₂, hM₂, rfl⟩ := Finset.mem_image.mp hK₂
      rcases hS'chain hM₁ hM₂ (fun h ↦ hne (congrArg (· ∩ Tᶜ) h)) with hlt | hgt
      exacts [Or.inl (hlt_inter (hT_sub M₁ hM₁) (hT_sub M₂ hM₂) hlt),
        Or.inr (hlt_inter (hT_sub M₂ hM₂) (hT_sub M₁ hM₁) hgt)],
     fun K hK heq ↦ let ⟨M, hM, hKM⟩ := Finset.mem_image.mp hK; hS'neUniv M hM <| by
      rw [← inter_compl_union_of_subset (hT_sub M hM), hKM, heq]; ext i; simp⟩
  have himg : C.image (· ∪ T) = S' := by
    rw [Finset.image_image]; ext M; simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨M', hM', heq⟩ ↦ heq ▸ (inter_compl_union_of_subset (hT_sub M' hM')).symm ▸ hM',
      fun hM ↦ ⟨M, hM, inter_compl_union_of_subset (hT_sub M hM)⟩⟩
  have hmin_eq : chainMin C = chainMin S' ∩ Tᶜ := by
    obtain ⟨hS'min, hS'le⟩ := validChainsIn_min_mem hS'v; rw [chainMin_eq_inf' (hS'ne.image _)]
    refine le_antisymm (Finset.inf'_le id (Finset.mem_image_of_mem _ hS'min))
      (Finset.le_inf' _ id fun K hK ↦ ?_)
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hK
    exact Finset.inter_subset_inter_right (hS'le M hM)
  exact ⟨hCv, himg, hmin_eq⟩

private lemma insert_union_mem_matchChains {n : ℕ} {T L : Finset (Fin n)} (hT : T.Nonempty)
    {C' : Finset (Finset (Fin n))} (hLY : L ⊆ Tᶜ) (hC' : C' ∈ validChainsIn Tᶜ)
    (hLC' : L ⊆ chainMin C') :
    let S := insert L (C'.image (· ∪ T))
    S ∈ matchChains T ∧ 2 ≤ S.card ∧ chainMin S = L ∧ S.erase (chainMin S) = C'.image (· ∪ T) ∧
      chainMin (S.erase (chainMin S)) ∩ Tᶜ = chainMin C' ∧
      (S.erase (chainMin S)).image (· ∩ Tᶜ) = C' := by
  obtain ⟨hC'sub, hC'ne, hC'chain, hC'neY⟩ := mem_validChainsIn.mp hC'
  obtain ⟨hminC', hleC'⟩ := validChainsIn_min_mem hC'; let S := insert L (C'.image (· ∪ T))
  have hlt_min : ∀ {K : Finset (Fin n)}, L ⊆ K → L < K ∪ T := fun hLK ↦
    Finset.ssubset_iff_subset_ne.mpr ⟨hLK.trans Finset.subset_union_left, fun heq ↦
      let ⟨t, ht⟩ := hT; Finset.mem_compl.mp (hLY (heq ▸ Finset.mem_union_right _ ht)) ht⟩
  have hnotL : L ∉ C'.image (· ∪ T) := fun hmem ↦ let ⟨K, hKC', hK⟩ := Finset.mem_image.mp hmem
    (hlt_min (hLC'.trans (hleC' K hKC'))).ne hK.symm
  have hSmin : chainMin S = L := by
    rw [chainMin_eq_inf' (Finset.insert_nonempty L _)]
    refine le_antisymm (Finset.inf'_le id (Finset.mem_insert_self _ _))
      (Finset.le_inf' _ id fun M hM ↦ ?_)
    rcases Finset.mem_insert.mp hM with rfl | hM'; · exact le_rfl
    obtain ⟨K, hKC', rfl⟩ := Finset.mem_image.mp hM'
    exact (hLC'.trans (hleC' K hKC')).trans Finset.subset_union_left
  have hSerase : S.erase (chainMin S) = C'.image (· ∪ T) := by rw [hSmin, Finset.erase_insert hnotL]
  have hlt_u {A B : Finset (Fin n)} (hA : A ⊆ Tᶜ) (hB : B ⊆ Tᶜ) (hlt : A < B) :
      A ∪ T < B ∪ T := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.union_subset_union_left hlt.le, fun heq ↦ hlt.ne <| by
      rw [← inter_compl_union_self hA, ← inter_compl_union_self hB, heq]⟩
  have hSm : S ∈ matchChains T := by
    refine Finset.mem_filter.mpr ⟨mem_validChainsIn.mpr ⟨fun M _ ↦
      Finset.mem_powerset.mpr (Finset.subset_univ M), ⟨L, Finset.mem_insert_self _ _⟩, ?_, ?_⟩,
      hSmin ▸ hLY, fun M hM hne ↦ ?_⟩
    · rw [Finset.coe_insert]; refine IsChain.insert (fun M₁ hM₁ M₂ hM₂ hne ↦ ?_) fun M hM _ ↦ ?_
      · obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₁)
        obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₂)
        rcases hC'chain hK₁ hK₂ (fun h ↦ hne (congrArg (· ∪ T) h)) with hlt | hgt
        exacts [Or.inl (hlt_u (Finset.mem_powerset.mp (hC'sub hK₁)) (Finset.mem_powerset.mp
            (hC'sub hK₂)) hlt), Or.inr (hlt_u (Finset.mem_powerset.mp (hC'sub hK₂))
            (Finset.mem_powerset.mp (hC'sub hK₁)) hgt)]
      · obtain ⟨K, hKC', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM)
        exact Or.inl (hlt_min (hLC'.trans (hleC' K hKC')))
    · intro M hM huniv; rcases Finset.mem_insert.mp hM with rfl | hM'
      · obtain ⟨t, ht⟩ := hT; exact Finset.mem_compl.mp (hLY (huniv ▸ Finset.mem_univ t)) ht
      · obtain ⟨K, hKC', rfl⟩ := Finset.mem_image.mp hM'
        exact hC'neY K hKC' (le_antisymm (Finset.mem_powerset.mp (hC'sub hKC')) fun i hiY ↦
          (Finset.mem_union.mp (huniv ▸ Finset.mem_univ i)).resolve_right (Finset.mem_compl.mp hiY))
    · rcases Finset.mem_insert.mp hM with rfl | hM'; · exact absurd hSmin.symm hne
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hM'; exact Finset.subset_union_right
  have h2 : 2 ≤ S.card := by
    rw [Finset.card_insert_of_notMem hnotL]; exact Nat.succ_le_succ (hC'ne.image _).card_pos
  have hS'min : chainMin (S.erase (chainMin S)) ∩ Tᶜ = chainMin C' := by
    have heq : (C'.image (· ∪ T)).inf' (hC'ne.image _) id = chainMin C' ∪ T :=
      le_antisymm (Finset.inf'_le id (Finset.mem_image_of_mem _ hminC'))
        (Finset.le_inf' _ id fun M hM ↦ let ⟨K, hKC', hKM⟩ := Finset.mem_image.mp hM
          hKM ▸ Finset.union_subset_union_left (hleC' K hKC'))
    rw [hSerase, chainMin_eq_inf' (hC'ne.image _), heq]
    exact inter_compl_union_self (Finset.mem_powerset.mp (hC'sub hminC'))
  have himg_back : (S.erase (chainMin S)).image (· ∩ Tᶜ) = C' := by
    rw [hSerase, Finset.image_image]; ext K; simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨K', hK', heq⟩ ↦
        heq ▸ (inter_compl_union_self (Finset.mem_powerset.mp (hC'sub hK'))).symm ▸ hK',
      fun hK ↦ ⟨K, hK, inter_compl_union_self (Finset.mem_powerset.mp (hC'sub hK))⟩⟩
  exact ⟨hSm, h2, hSmin, hSerase, hS'min, himg_back⟩

private lemma card_matchChains_ne_univ {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    (hTne : T ≠ Finset.univ) :
    (matchChains T).card = 4 * Nat.orderedBell (n - T.card) - 1 := by
  let Y : Finset (Fin n) := Tᶜ
  have hY : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hY0 ↦ hTne <| Finset.ext fun i ↦
    by_contra fun hi ↦ Finset.notMem_empty i (hY0 ▸ Finset.mem_compl.mpr (by simpa using hi))
  have hYcard : Y.card = n - T.card := by rw [Finset.card_compl, Fintype.card_fin]
  let P₁ := (matchChains T).filter fun S ↦ S.card = 1
  let P₂₃ := (matchChains T).filter fun S ↦ ¬ S.card = 1
  let P₂ := P₂₃.filter fun S ↦ chainMin S = chainMin (S.erase (chainMin S)) ∩ Y
  let P₃ := P₂₃.filter fun S ↦ ¬ chainMin S = chainMin (S.erase (chainMin S)) ∩ Y
  have hP₁ : P₁.card = 2 ^ Y.card := by
    rw [← Finset.card_powerset (s := Y)]
    refine Finset.card_bij (fun S _ ↦ chainMin S)
      (fun _ hS ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1)
      (fun _ hS₁ _ hS₂ heq ↦ by
        obtain ⟨_, hx₁⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2
        obtain ⟨_, hx₂⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2
        rw [hx₁, chainMin_singleton] at heq; rw [hx₂, chainMin_singleton] at heq
        exact hx₁.trans (heq ▸ hx₂.symm))
      (fun L hL ↦ by
        have hLY := Finset.mem_powerset.mp hL
        have hLne : L ≠ Finset.univ := fun heq ↦
          let ⟨t, ht⟩ := hT; Finset.mem_compl.mp (hLY (heq ▸ Finset.mem_univ t)) ht
        exact ⟨{L}, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_validChainsIn.mpr
          ⟨fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _),
            ⟨L, Finset.mem_singleton_self L⟩, by simp, fun K hK ↦
            (Finset.mem_singleton.mp hK).symm ▸ hLne⟩, by rw [chainMin_singleton]; exact hLY,
          fun M hM hne ↦ absurd (Finset.mem_singleton.mp hM)
            (by simpa [chainMin_singleton] using hne)⟩, Finset.card_singleton L⟩,
          chainMin_singleton L⟩)
  have hP₂ : P₂.card = (validChainsIn Y).card := by
    refine Finset.card_bij (fun S _ ↦ (S.erase (chainMin S)).image (· ∩ Y)) (fun S hS ↦ ?_)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun C hC ↦ ?_)
    · obtain ⟨hSm, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hS).1
      have h2 : 2 ≤ S.card := by
        have := (mem_validChainsIn.mp (Finset.mem_filter.mp hSm).1).2.1.card_pos; omega
      exact (matchChains_erase_inter hSm h2).1
    · have hrecon {S : Finset (Finset (Fin n))} (hS : S ∈ P₂) :
          insert (chainMin ((S.erase (chainMin S)).image (· ∩ Y)))
            (((S.erase (chainMin S)).image (· ∩ Y)).image (· ∪ T)) = S := by
        obtain ⟨hSP₂₃, heq_min⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSm, _⟩ := Finset.mem_filter.mp hSP₂₃; have hSv := (Finset.mem_filter.mp hSm).1
        have h2 : 2 ≤ S.card := by have := (mem_validChainsIn.mp hSv).2.1.card_pos; omega
        obtain ⟨_, himg, hminC⟩ := matchChains_erase_inter hSm h2
        rw [hminC, ← heq_min, himg, Finset.insert_erase (validChainsIn_min_mem hSv).1]
      rw [← hrecon hS₁, ← hrecon hS₂, heq]
    · obtain ⟨hCsub, _, _⟩ := mem_validChainsIn.mp hC
      obtain ⟨hSm, h2, hmin, _, hmin_eq, himg⟩ := insert_union_mem_matchChains hT
        (Finset.mem_powerset.mp (hCsub (validChainsIn_min_mem hC).1)) hC le_rfl
      exact ⟨insert (chainMin C) (C.image (· ∪ T)), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hSm, by omega⟩, hmin.trans hmin_eq.symm⟩, himg⟩
  have hP₃ : P₃.card = ((validChainsIn Y).filter fun C ↦ 2 ≤ C.card).card := by
    have hP3_aux {S : Finset (Finset (Fin n))} (hS : S ∈ P₃) :
        let D := insert (chainMin S) ((S.erase (chainMin S)).image (· ∩ Y))
        D ∈ (validChainsIn Y).filter (fun C ↦ 2 ≤ C.card) ∧
          insert (chainMin D) ((D.erase (chainMin D)).image (· ∪ T)) = S := by
      dsimp only; set C := (S.erase (chainMin S)).image (· ∩ Y)
      obtain ⟨hSP₂₃, hne_min⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSm, _⟩ := Finset.mem_filter.mp hSP₂₃
      obtain ⟨hSv, hminY, _⟩ := Finset.mem_filter.mp hSm
      have h2 : 2 ≤ S.card := by have := (mem_validChainsIn.mp hSv).2.1.card_pos; omega
      obtain ⟨hCv, himg, hminC⟩ := matchChains_erase_inter hSm h2
      obtain ⟨hCsub, hCne, hCchain, hCneY⟩ := mem_validChainsIn.mp hCv
      have hle_min : chainMin S ⊆ chainMin C := hminC ▸ Finset.subset_inter ((validChainsIn_min_mem
        hSv).2 _ (Finset.mem_of_mem_erase (validChainsIn_min_mem (validChainsIn_erase_min hSv
        h2)).1)) hminY
      have hlt_min : chainMin S < chainMin C :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hle_min, fun heq ↦ hne_min (heq.trans hminC)⟩
      have hnot_min : chainMin S ∉ C :=
        fun hmem ↦ hlt_min.not_ge ((validChainsIn_min_mem hCv).2 _ hmem)
      refine ⟨Finset.mem_filter.mpr ⟨mem_validChainsIn.mpr ⟨fun K hK ↦
        (Finset.mem_insert.mp hK).elim (· ▸ Finset.mem_powerset.mpr hminY) (fun h ↦ hCsub h),
        ⟨chainMin S, Finset.mem_insert_self _ _⟩, by
          rw [Finset.coe_insert]; exact hCchain.insert fun K hK _ ↦
            Or.inl (lt_of_lt_of_le hlt_min ((validChainsIn_min_mem hCv).2 K hK)),
        fun K hK ↦ (Finset.mem_insert.mp hK).elim (fun h huniv ↦ hlt_min.not_ge
          (h ▸ huniv ▸ Finset.mem_powerset.mp (hCsub (validChainsIn_min_mem hCv).1)))
          (hCneY K)⟩,
        by rw [Finset.card_insert_of_notMem hnot_min]; exact Nat.succ_le_succ hCne.card_pos⟩, by
        rw [chainMin_insert hCne hle_min, Finset.erase_insert hnot_min, himg,
          Finset.insert_erase (validChainsIn_min_mem hSv).1]⟩
    refine Finset.card_bij (fun S _ ↦ insert (chainMin S) ((S.erase (chainMin S)).image (· ∩ Y)))
      (fun S hS ↦ (hP3_aux hS).1)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by rw [← (hP3_aux hS₁).2, ← (hP3_aux hS₂).2, heq]) (fun D hD ↦ ?_)
    obtain ⟨hDv, hD2⟩ := Finset.mem_filter.mp hD; obtain ⟨hDsub, _⟩ := mem_validChainsIn.mp hDv
    obtain ⟨hminD, hleD⟩ := validChainsIn_min_mem hDv
    have hC'v := validChainsIn_erase_min hDv hD2; have hminC' := (validChainsIn_min_mem hC'v).1
    obtain ⟨hSm, h2, hmin, _, hmin_eq, himg⟩ := insert_union_mem_matchChains hT
      (Finset.mem_powerset.mp (hDsub hminD)) hC'v (hleD _ (Finset.mem_of_mem_erase hminC'))
    exact ⟨insert (chainMin D) ((D.erase (chainMin D)).image (· ∪ T)), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hSm, by omega⟩, by
        rw [show Y = Tᶜ from rfl, hmin_eq, hmin]; exact (Finset.mem_erase.mp hminC').1.symm⟩,
      by rw [show Y = Tᶜ from rfl, himg, hmin, Finset.insert_erase hminD]⟩
  have hsplit1 : (matchChains T).card = P₁.card + P₂₃.card :=
    (Finset.card_filter_add_card_filter_not (s := matchChains T) (p := fun S ↦ S.card = 1)).symm
  have hsplit2 : P₂₃.card = P₂.card + P₃.card := (Finset.card_filter_add_card_filter_not
    (s := P₂₃) (p := fun S ↦ chainMin S = chainMin (S.erase (chainMin S)) ∩ Y)).symm
  have hsplit_C : ((validChainsIn Y).filter fun C ↦ C.card = 1).card +
      ((validChainsIn Y).filter fun C ↦ 2 ≤ C.card).card = (validChainsIn Y).card := by
    rw [show (validChainsIn Y).filter (fun C ↦ 2 ≤ C.card) =
        (validChainsIn Y).filter (fun C ↦ ¬ C.card = 1) by
      ext C; simp only [Finset.mem_filter, and_congr_right_iff]
      intro hCv; have := (mem_validChainsIn.mp hCv).2.1.card_pos; omega]
    exact Finset.card_filter_add_card_filter_not _
  have hVC := card_validChainsIn hY; have hC1 := card_validChainsIn_card_one (Y := Y)
  have hbell_pos := Nat.orderedBell_pos Y.card; have hpow : 1 ≤ 2 ^ Y.card := Nat.one_le_two_pow
  rw [hsplit1, hsplit2, hP₁, hP₂, hP₃, ← hYcard]; omega

private lemma card_s_finset_aux {n : ℕ} (hn : 1 ≤ n)
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    {T : Finset (Fin n)} (hT : T.Nonempty)
    [DecidablePred fun μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
      ∀ i ∈ T, μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i))] :
    (Finset.univ.filter fun μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
      ∀ i ∈ T, μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i))).card =
      if T.card = n then 1 else 4 * Nat.orderedBell (n - T.card) - 1 := by
  have hbij : (Finset.univ.filter fun μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
      ∀ i ∈ T, μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i))).card =
      (matchChains T).card := Finset.card_bij (fun μ _ ↦ chainOfCm μ)
    (fun μ hμ ↦ (chainOfCm_mem_matchChains_iff T μ).mpr (Finset.mem_filter.mp hμ).2)
    (fun _ _ _ _ h ↦ chainOfCm_injective n h) fun S hS ↦ by
      obtain ⟨μ, hμ⟩ := chainOfCm_surjective (Finset.mem_filter.mp hS).1
      exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ,
        (chainOfCm_mem_matchChains_iff T μ).mp (hμ ▸ hS)⟩, hμ⟩
  rw [hbij]; by_cases hTu : T = Finset.univ
  · have hTc : T.card = n := by rw [hTu, Finset.card_univ, Fintype.card_fin]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hTc h, hTu, card_matchChains_univ hn]
  · have hTc : T.card ≠ n := fun h ↦
      hTu (Finset.eq_univ_of_card T (h.trans (Fintype.card_fin n).symm))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTc, card_matchChains_ne_univ hT hTu]

/-- **Finset-indexed intersection size (`lem:width1-S`)**: for `n ≥ 1` and nonempty
`T : Finset (Fin n)`, `|⋂ i ∈ T, S(x_i)| = 1` if `T.card = n`, and `4 a(n - T.card) - 1`
otherwise. -/
theorem lem_width1_S_finset {n : ℕ} (hn : 1 ≤ n) {T : Finset (Fin n)} (hT : T.Nonempty) :
    Nat.card (↥(⋂ i ∈ (T : Set (Fin n)),
      cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i)))) =
      if T.card = n then 1 else 4 * Nat.orderedBell (n - T.card) - 1 := by
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) n
  have _ : Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) :=
    fintypeCmPoset (L := hilbertLanguage) (M := FreeHi (varHbk.{w} 1) n)
  let _ := Classical.decPred fun μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
    ∀ i ∈ T, μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i))
  let S_fin := Finset.univ.filter fun μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
    ∀ i ∈ T, μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i))
  have heq : ↥(⋂ i ∈ (T : Set (Fin n)), cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i))) ≃
      {μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) // μ ∈ S_fin} :=
    Equiv.subtypeEquivRight fun μ ↦ by simp [S_fin, Set.mem_iInter]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]; exact card_s_finset_aux hn hT

/-- **Lemma `lem:width1-S`**: for `n ≥ 2` and `1 ≤ r ≤ n`, the intersection of `r` distinct
generator sets `S(x_{i_1}) ∩ ... ∩ S(x_{i_r})` in `CmPoset _ (FreeHi (varHbk 1) n)` has size
`4 a(n - r) - 1` if `r < n`, and `1` if `r = n` (stated both over `Finset (Fin n)` and over
injective maps `Fin r ↪ Fin n`). -/
theorem lem_width1_S {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (∀ T : Finset (Fin n), T.card = r →
      Nat.card (↥(⋂ i ∈ (T : Set (Fin n)),
        cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i)))) =
        if r < n then 4 * Nat.orderedBell (n - r) - 1 else 1) ∧
    (∀ f : Fin r ↪ Fin n,
      Nat.card (↥(⋂ j : Fin r,
        cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up (f j))))) =
        if r < n then 4 * Nat.orderedBell (n - r) - 1 else 1) := by
  have h1 : ∀ T : Finset (Fin n), T.card = r →
      Nat.card (↥(⋂ i ∈ (T : Set (Fin n)),
        cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i)))) =
        if r < n then 4 * Nat.orderedBell (n - r) - 1 else 1 := fun T hTc ↦ by
    have hT : T.Nonempty := Finset.card_pos.mp (hTc ▸ hr1)
    have hres := lem_width1_S_finset.{w} (by omega : 1 ≤ n) hT
    rw [hTc] at hres; split_ifs at hres ⊢ <;> omega
  refine ⟨h1, fun f ↦ ?_⟩
  let T : Finset (Fin n) := Finset.univ.image f
  have hTc : T.card = r := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hset : (⋂ j : Fin r, cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up (f j)))) =
      ⋂ i ∈ (T : Set (Fin n)), cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i)) := by
    ext μ; simp only [Set.mem_iInter, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, T]
  rw [hset]; exact h1 T hTc

end WidthOneS

/-! ### 3. Closed Formula for the Width-One Free Spectrum (`thm:width1-spectrum`) -/

section WidthOneSpectrumFormula

private noncomputable def genSFinset {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))] (i : Fin n) :
    Finset (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) := by
  classical exact (@cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi (varHbk.{w} 1) n) _
    (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i))).toFinset

private lemma mem_genSFinset {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))] {i : Fin n}
    {μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)} :
    μ ∈ genSFinset i ↔ μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n)) (ULift.up i)) := by
  classical simp [genSFinset]

private lemma sum_powerset_neg_one_int {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := hs
  have hdisj : Disjoint (s.erase a).powerset ((s.erase a).powerset.image (insert a)) :=
    Finset.disjoint_left.mpr fun t ht h ↦ let ⟨u, _, hu⟩ := Finset.mem_image.mp h
      Finset.notMem_erase a s (Finset.mem_powerset.mp ht (hu ▸ Finset.mem_insert_self a u))
  rw [← Finset.insert_erase ha, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have h := congrArg (·.erase a) heq
      rwa [Finset.erase_insert fun h ↦ Finset.notMem_erase a s (Finset.mem_powerset.mp ht₁ h),
        Finset.erase_insert fun h ↦ Finset.notMem_erase a s (Finset.mem_powerset.mp ht₂ h)] at h,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hnot : a ∉ t := fun h ↦ Finset.notMem_erase a s (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem hnot, pow_succ]; ring

private lemma card_biUnion_int {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) :
    ((s.biUnion f).card : ℤ) = ∑ t ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (t.card - 1) * (((s.biUnion f).filter fun x ↦ ∀ i ∈ t, x ∈ f i).card : ℤ) := by
  classical
  let U := s.biUnion f
  have hrhs : ∀ t ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (t.card - 1) * ((U.filter fun x ↦ ∀ i ∈ t, x ∈ f i).card : ℤ) =
        ∑ x ∈ U, if ∀ i ∈ t, x ∈ f i then (-1 : ℤ) ^ (t.card - 1) else 0 := fun t _ ↦ by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
  suffices h1 : ∀ x ∈ U, (∑ t ∈ s.powerset.filter Finset.Nonempty,
      if ∀ i ∈ t, x ∈ f i then (-1 : ℤ) ^ (t.card - 1) else 0) = 1 by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  intro x hx
  let tx := s.filter fun i ↦ x ∈ f i
  have htx : tx.Nonempty :=
    let ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx; ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  have hsplit : ∑ t ∈ s.powerset.filter Finset.Nonempty,
        (if ∀ i ∈ t, x ∈ f i then (-1 : ℤ) ^ (t.card - 1) else 0) =
      ∑ t ∈ tx.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (t.card - 1) := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr (by
      ext t; simp only [Finset.mem_filter, Finset.mem_powerset, tx]
      exact ⟨fun ⟨⟨hs, hn⟩, hf⟩ ↦ ⟨fun {i} hi ↦ Finset.mem_filter.mpr ⟨hs hi, hf _ hi⟩, hn⟩,
        fun ⟨h, hn⟩ ↦ ⟨⟨fun {i} hi ↦ (Finset.mem_filter.mp (h hi)).1, hn⟩,
          fun _ hi ↦ (Finset.mem_filter.mp (h hi)).2⟩⟩) fun _ _ ↦ rfl
  have hz := sum_powerset_neg_one_int htx
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset tx), Finset.card_empty, pow_zero] at hz
  have hneg : ∑ t ∈ tx.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (t.card - 1) =
      - ∑ t ∈ tx.powerset.erase ∅, (-1 : ℤ) ^ t.card := by
    rw [show tx.powerset.erase ∅ = tx.powerset.filter Finset.Nonempty by
        ext t; simp [Finset.nonempty_iff_ne_empty, and_comm], ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hpos : 1 ≤ t.card := (Finset.mem_filter.mp ht).2.card_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hk, Nat.add_sub_cancel, pow_succ, mul_neg, mul_one, neg_neg]
  rw [hsplit, hneg]; omega

/-- **Theorem `thm:width1-spectrum`**: closed alternating binomial formula for the free spectrum
`|FreeHi (varHbk 1) n|` (`n ≥ 1`), stated in both `ℤ` and `ℚ`. -/
theorem thm_width1_spectrum {n : ℕ} (hn : 1 ≤ n) [Fintype (FreeHi (varHbk.{w} 1) n)] :
    (2 * (Fintype.card (FreeHi (varHbk.{w} 1) n) : ℤ) =
      (-1 : ℤ) ^ (n - 1) * (4 + ∑ m ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ m * (n.choose m : ℤ) * (16 : ℤ) ^ Nat.orderedBell m)) ∧
    ((Fintype.card (FreeHi (varHbk.{w} 1) n) : ℚ) =
      (-1 : ℚ) ^ (n - 1) * (2 + (1 / 2 : ℚ) * ∑ m ∈ Finset.Icc 1 (n - 1),
        (-1 : ℚ) ^ m * (n.choose m : ℚ) * (16 : ℚ) ^ Nat.orderedBell m)) := by
  let hV := isEquationalVariety_varHbk.{w} 1; let hVsub := varHbk_subset_varHi.{w} 1
  have _ := finite_freeAlgebra_hi hV hVsub n
  have _ : Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) :=
    fintypeCmPoset (L := hilbertLanguage) (M := FreeHi (varHbk.{w} 1) n)
  let _ := Classical.decEq (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))
  let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))
  let e := thm_free_hilbert_alg hV hVsub hn
  let U : Finset (Finset (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))) :=
    Finset.univ.biUnion fun i : Fin n ↦ (genSFinset i).powerset
  have hcard_free : Fintype.card (FreeHi (varHbk.{w} 1) n) = U.card := by
    let acFin (C : AcAlg (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))) :
        Finset (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) := by
      classical exact (C : Set _).toFinset
    have hmem {C : AcAlg (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))} {μ} :
        μ ∈ acFin C ↔ μ ∈ C := by classical simp [acFin]
    let e2 : ↥(freeHiRepSubalgebra hV hVsub hn) ≃
        {K : Finset (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) // K ∈ U} :=
      { toFun := fun C ↦ ⟨acFin C.1, by
          obtain ⟨i, hi⟩ := (mem_freeHiRepSubalgebra_iff hV hVsub hn).mp C.2
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_powerset.mpr fun _ hμ ↦
            mem_genSFinset.mpr (hi (hmem.mp hμ))⟩⟩
        invFun := fun K ↦
          have hKsub : (K.1 : Set _) ⊆ cmMapSSet hilbertLanguage hilbertOneTerm
              (FreeAlgebra.iot (varHbk.{w} 1) (ULift.{w} (Fin n))
                (ULift.up (Finset.mem_biUnion.mp K.2).choose)) := fun _ hμ ↦
            mem_genSFinset.mp
              (Finset.mem_powerset.mp (Finset.mem_biUnion.mp K.2).choose_spec.2 hμ)
          ⟨⟨⟨(K.1 : Set _), (cmPoset_isAntichain_cmMapSSet _ _).subset hKsub⟩⟩,
            (mem_freeHiRepSubalgebra_iff hV hVsub hn).mpr ⟨_, hKsub⟩⟩
        left_inv := fun _ ↦ Subtype.ext (SetLike.coe_injective (Set.ext fun _ ↦ hmem))
        right_inv := fun _ ↦ Subtype.ext (Finset.ext fun _ ↦ hmem) }
    rw [← Nat.card_eq_fintype_card (α := FreeHi (varHbk.{w} 1) n),
      Nat.card_congr (e.toEquiv.trans e2), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hie := card_biUnion_int (Finset.univ : Finset (Fin n)) fun i ↦ (genSFinset i).powerset
  have hpow_filt : ∀ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
      ((U.filter fun K ↦ ∀ i ∈ T, K ∈ (genSFinset i).powerset).card : ℤ) =
        2 ^ (if T.card = n then 1 else 4 * Nat.orderedBell (n - T.card) - 1) := fun T hT ↦ by
    have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2
    let ST := Finset.univ.filter fun μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
      ∀ i ∈ T, μ ∈ genSFinset i
    have hfeq : (U.filter fun K ↦ ∀ i ∈ T, K ∈ (genSFinset i).powerset) = ST.powerset := by
      ext K; simp only [Finset.mem_filter, Finset.mem_powerset, U, Finset.mem_biUnion,
        Finset.mem_univ, true_and, ST]
      exact ⟨fun ⟨_, hall⟩ {μ} hμ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
          hall i hi hμ⟩,
        fun hK ↦ ⟨⟨hTne.choose, fun {μ} hμ ↦ (Finset.mem_filter.mp (hK hμ)).2 _ hTne.choose_spec⟩,
          fun i hi {μ} hμ ↦ (Finset.mem_filter.mp (hK hμ)).2 i hi⟩⟩
    have hST : ST.card = if T.card = n then 1 else 4 * Nat.orderedBell (n - T.card) - 1 := by
      have hnat := lem_width1_S_finset.{w} hn hTne
      classical rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
      rw [← hnat]; congr 1; ext μ; simp [ST, mem_genSFinset]
    rw [hfeq, Finset.card_powerset, hST]; exact_mod_cast rfl
  let R := Finset.univ.filter fun T : Finset (Fin n) ↦ T.Nonempty ∧ T ≠ Finset.univ
  have hU_eq : (2 * (U.card : ℤ)) = (-1 : ℤ) ^ (n - 1) * 4 +
      ∑ T ∈ R, (-1 : ℤ) ^ (T.card - 1) * (16 : ℤ) ^ Nat.orderedBell (n - T.card) := by
    have h1 : (2 * (U.card : ℤ)) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
          (-1 : ℤ) ^ (T.card - 1) *
            (2 * (2 : ℤ) ^ (if T.card = n then 1 else 4 * Nat.orderedBell (n - T.card) - 1)) := by
      rw [show U = Finset.univ.biUnion fun i : Fin n ↦ (genSFinset i).powerset from rfl, hie,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [mul_left_comm]; congr 2; simpa [U] using hpow_filt T hT
    have huniv : (Finset.univ : Finset (Fin n)) ∈
        (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ huniv, Finset.card_univ, Fintype.card_fin,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      show ((Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty).erase Finset.univ =
        R from by ext T; simp [R]; tauto] at h1
    have hterm : ∀ T ∈ R, (-1 : ℤ) ^ (T.card - 1) *
          (2 * (2 : ℤ) ^ (if T.card = n then 1 else 4 * Nat.orderedBell (n - T.card) - 1)) =
        (-1 : ℤ) ^ (T.card - 1) * (16 : ℤ) ^ Nat.orderedBell (n - T.card) := fun T hT ↦ by
      have hTc : T.card ≠ n := fun h ↦ (Finset.mem_filter.mp hT).2.2
        (Finset.eq_univ_of_card T (h.trans (Fintype.card_fin n).symm))
      have hbell := Nat.orderedBell_pos (n - T.card)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTc, ← pow_succ',
        show 4 * Nat.orderedBell (n - T.card) - 1 + 1 = 4 * Nat.orderedBell (n - T.card) by omega,
        pow_mul, show (2 : ℤ) ^ 4 = 16 by norm_num]
    rw [Finset.sum_congr rfl hterm] at h1; rw [h1]; ring
  have hfib : ∑ T ∈ R, (-1 : ℤ) ^ (T.card - 1) * (16 : ℤ) ^ Nat.orderedBell (n - T.card) =
      ∑ r ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (r - 1) * (n.choose r : ℤ) * (16 : ℤ) ^ Nat.orderedBell (n - r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := R) (t := Finset.Icc 1 (n - 1))
      (g := Finset.card) fun T hT ↦ by
        obtain ⟨hTne, hTnu⟩ := (Finset.mem_filter.mp hT).2
        have hlt : T.card < n := (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hTnu)).trans_eq
          (by rw [Finset.card_univ, Fintype.card_fin])
        exact Finset.mem_Icc.mpr ⟨hTne.card_pos, by omega⟩]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hfilt : R.filter (fun T ↦ T.card = r) = Finset.univ.powersetCard r := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, R]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.card_pos.mp (h ▸ (Finset.mem_Icc.mp hr).1),
        fun hu ↦ by rw [hu, Finset.card_univ, Fintype.card_fin] at h
                    have := (Finset.mem_Icc.mp hr).2; omega⟩, h⟩⟩
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2], Finset.sum_const,
      hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hreindex : (∑ r ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (r - 1) * (n.choose r : ℤ) * (16 : ℤ) ^ Nat.orderedBell (n - r)) =
      ∑ m ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (n - 1) * ((-1 : ℤ) ^ m * (n.choose m : ℤ) * (16 : ℤ) ^ Nat.orderedBell m) :=
    Finset.sum_nbij' (fun r ↦ n - r) (fun m ↦ n - m)
      (fun _ hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun _ hr ↦ by simp only [Finset.mem_Icc] at hr; omega)
      (fun _ hm ↦ by simp only [Finset.mem_Icc] at hm; omega) fun r hr ↦ by
      simp only [Finset.mem_Icc] at hr
      have hpow : (-1 : ℤ) ^ (r - 1) = (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - r) := by
        rw [show (-1 : ℤ) ^ (n - 1) = (-1 : ℤ) ^ (r - 1) * (-1 : ℤ) ^ (n - r) by
          rw [← pow_add, show r - 1 + (n - r) = n - 1 by omega], mul_assoc, ← mul_pow]; norm_num
      rw [Nat.choose_symm (by omega : r ≤ n), hpow]; ring
  have hz : 2 * (Fintype.card (FreeHi (varHbk.{w} 1) n) : ℤ) =
      (-1 : ℤ) ^ (n - 1) * (4 + ∑ m ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ m * (n.choose m : ℤ) * (16 : ℤ) ^ Nat.orderedBell m) := by
    rw [hcard_free, hU_eq, hfib, hreindex, ← Finset.mul_sum]; ring
  have hq : (2 : ℚ) * (Fintype.card (FreeHi (varHbk.{w} 1) n) : ℚ) =
      (-1 : ℚ) ^ (n - 1) * (4 + ∑ m ∈ Finset.Icc 1 (n - 1),
        (-1 : ℚ) ^ m * (n.choose m : ℚ) * (16 : ℚ) ^ Nat.orderedBell m) := by exact_mod_cast hz
  exact ⟨hz, by linarith⟩

end WidthOneSpectrumFormula

/-! ### 4. Small Values `n = 1..6` and `n = 6` Erratum Refutation (`ex:width1-values`) -/

section WidthOneExamples

/-- Exact ordered Bell value `a(5) = 541`. -/
theorem orderedBell_five : Nat.orderedBell 5 = 541 := by
  rw [Nat.orderedBell_succ 4]; simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.orderedBell_zero, Nat.orderedBell_one, Nat.orderedBell_two,
    Nat.orderedBell_three, Nat.orderedBell_four]; decide

/-- Exact ordered Bell value `a(6) = 4683`. -/
theorem orderedBell_six : Nat.orderedBell 6 = 4683 := by
  rw [Nat.orderedBell_succ 5]; simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.orderedBell_zero, Nat.orderedBell_one, Nat.orderedBell_two,
    Nat.orderedBell_three, Nat.orderedBell_four, orderedBell_five]; decide

private lemma sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.Icc 1 (k + 1), f m = (∑ m ∈ Finset.Icc 1 k, f m) + f (k + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

private lemma int_pow_16 (k : ℕ) : (16 : ℤ) ^ k = ((16 ^ k : ℕ) : ℤ) :=
  (Nat.cast_pow 16 k).symm

private lemma two_pow_300_bounds : 2 * 10 ^ 90 < 2 ^ 300 ∧ 2 ^ 300 < 204 * 10 ^ 88 := by
  have h100 : 12676 * 10 ^ 26 < 2 ^ 100 ∧ 2 ^ 100 < 12677 * 10 ^ 26 :=
    ⟨by norm_num, by norm_num⟩
  have h300 : (2 ^ 100) ^ 3 = 2 ^ 300 := by rw [← pow_mul]
  refine ⟨((by rw [show (90 : ℕ) = 12 + 78 by decide, pow_add, ← mul_assoc]; gcongr; norm_num :
      2 * 10 ^ 90 < 12676 ^ 3 * 10 ^ (26 * 3)).trans_eq (by rw [mul_pow, ← pow_mul])).trans
      (h300 ▸ Nat.pow_lt_pow_left h100.1 (by omega)),
    (h300 ▸ Nat.pow_lt_pow_left h100.2 (by omega)).trans <|
      (by rw [mul_pow, ← pow_mul] : (12677 * 10 ^ 26) ^ 3 = 12677 ^ 3 * 10 ^ (26 * 3)).trans_lt
        (by rw [show (88 : ℕ) = 10 + 78 by decide, pow_add, ← mul_assoc]; gcongr; norm_num)⟩

/-- **Formalization note (`n = 6` in `ex:width1-values`)**:
`10^651 < |FreeHi (varHbk 1) 6| < 10^652`, refuting the paper's stated `> 10^{652}`. -/
theorem ex_width1_values_six :
    10 ^ 651 < Nat.card (FreeHi (varHbk.{w} 1) 6) ∧
      Nat.card (FreeHi (varHbk.{w} 1) 6) < 10 ^ 652 := by
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) 6
  let _ := Fintype.ofFinite (FreeHi (varHbk.{w} 1) 6)
  rw [Nat.card_eq_fintype_card]
  have hspec := (thm_width1_spectrum.{w} (n := 6) (by omega)).1
  rw [show (6 : ℕ) - 1 = 5 by omega, sum_Icc_one_succ 4, sum_Icc_one_succ 3, sum_Icc_one_succ 2,
    sum_Icc_one_succ 1, Finset.Icc_self, Finset.sum_singleton, Nat.orderedBell_one,
    Nat.orderedBell_two, Nat.orderedBell_three, Nat.orderedBell_four, orderedBell_five] at hspec
  set c := Fintype.card (FreeHi (varHbk.{w} 1) 6)
  set p13 : ℕ := 16 ^ 13; set p75 : ℕ := 16 ^ 75; set p541 : ℕ := 16 ^ 541
  have hch : Nat.choose 6 1 = 6 ∧ Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧
      Nat.choose 6 4 = 15 ∧ Nat.choose 6 5 = 6 := by decide
  have h6eq : (2 * c : ℤ) = 6 * (p541 : ℤ) - 15 * (p75 : ℤ) + 20 * (p13 : ℤ) - 61348 := by
    rw [hspec, hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2,
      int_pow_16 13, int_pow_16 75, int_pow_16 541]
    have hs (a b d : ℤ) : (-1 : ℤ) ^ 5 * (4 + (((((-1 : ℤ) ^ 1 * ↑(6 : ℕ) * 16 ^ 1 +
        (-1 : ℤ) ^ 2 * ↑(15 : ℕ) * 16 ^ 3) + (-1 : ℤ) ^ 3 * ↑(20 : ℕ) * a) +
        (-1 : ℤ) ^ 4 * ↑(15 : ℕ) * b) + (-1 : ℤ) ^ 5 * ↑(6 : ℕ) * d)) =
        6 * d - 15 * b + 20 * a - 61348 := by norm_num; ring
    exact hs (p13 : ℤ) (p75 : ℤ) (p541 : ℤ)
  have hp13_lt : 20 * p13 < 15 * p75 :=
    ((by gcongr; norm_num : 20 * p13 < 16 ^ 2 * 16 ^ 13).trans_eq (pow_add 16 2 13).symm).trans_le
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_left p75 (by omega)))
  have hp75_lt : 15 * p75 + 61348 < p541 := by
    have h61348 : 61348 < p75 :=
      (by norm_num : 61348 < 16 ^ 5).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have h16p : 16 * p75 = 16 ^ 76 := (pow_succ' 16 75).symm
    have h76 : (16 : ℕ) ^ 76 < 16 ^ 541 := by gcongr <;> decide
    omega
  have hc_lo : 5 * p541 < 2 * c := by omega
  have hc_hi : 2 * c < 6 * p541 := by omega
  have hp541_eq : p541 = 2 ^ 2164 := by
    change 16 ^ 541 = 2 ^ 2164; rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have hlo_pow : 10 ^ 651 < 2 ^ 2163 := by
    have h100 : 126 * 10 ^ 28 < 2 ^ 100 := by norm_num
    have h126 : 10 ^ 21 < 126 ^ 10 := by norm_num
    have h63 : 9 * 10 ^ 18 < 2 ^ 63 := by norm_num
    have h1000 : 10 ^ 301 < 2 ^ 1000 :=
      (by rw [show (301 : ℕ) = 21 + 280 by decide, pow_add, mul_pow, ← pow_mul]; gcongr :
        10 ^ 301 < (126 * 10 ^ 28) ^ 10).trans
        ((Nat.pow_lt_pow_left h100 (by omega)).trans_eq (by rw [← pow_mul]))
    have h2000 : 10 ^ 602 < 2 ^ 2000 :=
      (by rw [show (602 : ℕ) = 301 * 2 by decide, pow_mul] : 10 ^ 602 = (10 ^ 301) ^ 2).trans_lt
        ((Nat.pow_lt_pow_left h1000 (by omega)).trans_eq (by rw [← pow_mul]))
    have h163 : 10 ^ 49 < 2 ^ 163 :=
      (by norm_num : 10 ^ 49 < (126 * 10 ^ 28) * (9 * 10 ^ 18)).trans
        ((Nat.mul_lt_mul_of_lt_of_lt h100 h63).trans_eq (by rw [← pow_add]))
    exact (by rw [show (651 : ℕ) = 602 + 49 by decide, pow_add]; gcongr :
      10 ^ 651 < 2 ^ 2000 * 2 ^ 163).trans_eq (by rw [← pow_add])
  have hhi_pow : 3 * 2 ^ 2164 < 10 ^ 652 := by
    have h2100 : 2 ^ 2100 < 204 ^ 7 * 10 ^ 616 := by
      rw [show (2100 : ℕ) = 300 * 7 by decide, pow_mul,
        show (616 : ℕ) = 88 * 7 by decide, pow_mul, ← mul_pow]
      exact Nat.pow_lt_pow_left two_pow_300_bounds.2 (by omega)
    have h64 : 3 * 2 ^ 64 < 555 * 10 ^ 17 := by norm_num
    have hcoeff : 204 ^ 7 * 555 < 10 ^ 19 := by norm_num
    have npow_add (a m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := pow_add a m n
    have nmul_reassoc (a b c d : ℕ) : (a * b) * (c * d) = (a * c) * (b * d) := by ring
    calc 3 * 2 ^ 2164 = 2 ^ 2100 * (3 * 2 ^ 64) := by
          rw [show (2164 : ℕ) = 2100 + 64 by decide, npow_add]; exact Nat.mul_left_comm _ _ _
      _ < (204 ^ 7 * 10 ^ 616) * (555 * 10 ^ 17) := by gcongr
      _ = (204 ^ 7 * 555) * 10 ^ 633 := by
          rw [nmul_reassoc, show (633 : ℕ) = 616 + 17 by decide, npow_add]
      _ < 10 ^ 19 * 10 ^ 633 := by gcongr
      _ = 10 ^ 652 := by rw [← npow_add]
  have hlo : 2 * 10 ^ 651 < 2 * c :=
    ((by omega : 2 * 10 ^ 651 < 10 * 10 ^ 651).trans (by gcongr :
      10 * 10 ^ 651 < 10 * 2 ^ 2163)).trans
      (by rw [hp541_eq, show (2164 : ℕ) = 2163 + 1 by decide, pow_succ] at hc_lo; omega)
  have hhi : 2 * c < 2 * 10 ^ 652 := calc
    2 * c < 6 * p541 := hc_hi
    _ = 2 * (3 * 2 ^ 2164) := by rw [hp541_eq, show (6 : ℕ) = 2 * 3 by decide, mul_assoc]
    _ < 2 * 10 ^ 652 := by gcongr
  exact ⟨by omega, by omega⟩

/-- Explicit refutation of the `> 10^{652}` bound printed for `n = 6` in `ex:width1-values`. -/
theorem not_card_freeHi_varHbk_one_six_gt :
    ¬ (10 ^ 652 < Nat.card (FreeHi (varHbk.{w} 1) 6)) :=
  Nat.not_lt.mpr ex_width1_values_six.{w}.2.le

/-- **Example `ex:width1-values`**: poset sizes (`1, 5, 25, 149, 1081, 9365`) and free-algebra
sizes (`2, 14, 6122, 9007199254728734 < 2^53`, `5 * 10^90 < · < 51 * 10^89`, and
`10^651 < · < 10^652`) for `n = 1..6`. -/
theorem ex_width1_values :
    Nat.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 1)) = 1 ∧
    Nat.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 2)) = 5 ∧
    Nat.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 3)) = 25 ∧
    Nat.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 4)) = 149 ∧
    Nat.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 5)) = 1081 ∧
    Nat.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 6)) = 9365 ∧
    Nat.card (FreeHi (varHbk.{w} 1) 1) = 2 ∧
    Nat.card (FreeHi (varHbk.{w} 1) 2) = 14 ∧
    Nat.card (FreeHi (varHbk.{w} 1) 3) = 6122 ∧
    Nat.card (FreeHi (varHbk.{w} 1) 4) = 9007199254728734 ∧
    Nat.card (FreeHi (varHbk.{w} 1) 4) < 2 ^ 53 ∧
    (5 * 10 ^ 90 < Nat.card (FreeHi (varHbk.{w} 1) 5) ∧
      Nat.card (FreeHi (varHbk.{w} 1) 5) < 51 * 10 ^ 89) ∧
    (10 ^ 651 < Nat.card (FreeHi (varHbk.{w} 1) 6) ∧
      Nat.card (FreeHi (varHbk.{w} 1) 6) < 10 ^ 652) := by
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) 1
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) 2
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) 3
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) 4
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) 5
  have _ := finite_freeAlgebra_hi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) 6
  have _ := cmPoset_finite_of_finite hilbertLanguage (FreeHi (varHbk.{w} 1) 1)
  have _ := cmPoset_finite_of_finite hilbertLanguage (FreeHi (varHbk.{w} 1) 2)
  have _ := cmPoset_finite_of_finite hilbertLanguage (FreeHi (varHbk.{w} 1) 3)
  have _ := cmPoset_finite_of_finite hilbertLanguage (FreeHi (varHbk.{w} 1) 4)
  have _ := cmPoset_finite_of_finite hilbertLanguage (FreeHi (varHbk.{w} 1) 5)
  have _ := cmPoset_finite_of_finite hilbertLanguage (FreeHi (varHbk.{w} 1) 6)
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 1))
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 2))
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 3))
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 4))
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 5))
  let _ := Fintype.ofFinite (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) 6))
  let _ := Fintype.ofFinite (FreeHi (varHbk.{w} 1) 1)
  let _ := Fintype.ofFinite (FreeHi (varHbk.{w} 1) 2)
  let _ := Fintype.ofFinite (FreeHi (varHbk.{w} 1) 3)
  let _ := Fintype.ofFinite (FreeHi (varHbk.{w} 1) 4)
  let _ := Fintype.ofFinite (FreeHi (varHbk.{w} 1) 5)
  let _ := Fintype.ofFinite (FreeHi (varHbk.{w} 1) 6)
  have hf1 : Fintype.card (FreeHi (varHbk.{w} 1) 1) = 2 := by
    have h := (thm_width1_spectrum.{w} (n := 1) (by omega)).1
    rw [show (1 : ℕ) - 1 = 0 by omega, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty] at h
    norm_num at h; omega
  have hf2 : Fintype.card (FreeHi (varHbk.{w} 1) 2) = 14 := by
    have h := (thm_width1_spectrum.{w} (n := 2) (by omega)).1
    rw [show (2 : ℕ) - 1 = 1 by omega, Finset.Icc_self, Finset.sum_singleton,
      Nat.orderedBell_one] at h; norm_num at h; omega
  have hf3 : Fintype.card (FreeHi (varHbk.{w} 1) 3) = 6122 := by
    have h := (thm_width1_spectrum.{w} (n := 3) (by omega)).1
    have hch : Nat.choose 3 1 = 3 ∧ Nat.choose 3 2 = 3 := by decide
    rw [show (3 : ℕ) - 1 = 2 by omega, sum_Icc_one_succ 1, Finset.Icc_self, Finset.sum_singleton,
      Nat.orderedBell_one, Nat.orderedBell_two, hch.1, hch.2] at h; norm_num at h; omega
  have hf4 : Fintype.card (FreeHi (varHbk.{w} 1) 4) = 9007199254728734 := by
    have h := (thm_width1_spectrum.{w} (n := 4) (by omega)).1
    have hch : Nat.choose 4 1 = 4 ∧ Nat.choose 4 2 = 6 ∧ Nat.choose 4 3 = 4 := by decide
    rw [show (4 : ℕ) - 1 = 3 by omega, sum_Icc_one_succ 2, sum_Icc_one_succ 1, Finset.Icc_self,
      Finset.sum_singleton, Nat.orderedBell_one, Nat.orderedBell_two, Nat.orderedBell_three,
      hch.1, hch.2.1, hch.2.2] at h; norm_num at h; omega
  have hf5 : 5 * 10 ^ 90 < Fintype.card (FreeHi (varHbk.{w} 1) 5) ∧
      Fintype.card (FreeHi (varHbk.{w} 1) 5) < 51 * 10 ^ 89 := by
    have h := (thm_width1_spectrum.{w} (n := 5) (by omega)).1
    rw [show (5 : ℕ) - 1 = 4 by omega, sum_Icc_one_succ 3, sum_Icc_one_succ 2, sum_Icc_one_succ 1,
      Finset.Icc_self, Finset.sum_singleton, Nat.orderedBell_one, Nat.orderedBell_two,
      Nat.orderedBell_three, Nat.orderedBell_four] at h
    set c5 := Fintype.card (FreeHi (varHbk.{w} 1) 5)
    set p13 : ℕ := 16 ^ 13; set p75 : ℕ := 16 ^ 75
    have hch : Nat.choose 5 1 = 5 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 ∧
        Nat.choose 5 4 = 5 := by decide
    have h5eq : (2 * c5 : ℤ) = 5 * (p75 : ℤ) - 10 * (p13 : ℤ) + 40884 := by
      rw [h, hch.1, hch.2.1, hch.2.2.1, hch.2.2.2, int_pow_16 13, int_pow_16 75]
      have hs (a b : ℤ) : (-1 : ℤ) ^ 4 * (4 + (((((-1 : ℤ) ^ 1 * ↑(5 : ℕ) * 16 ^ 1 +
          (-1 : ℤ) ^ 2 * ↑(10 : ℕ) * 16 ^ 3) + (-1 : ℤ) ^ 3 * ↑(10 : ℕ) * a) +
          (-1 : ℤ) ^ 4 * ↑(5 : ℕ) * b))) = 5 * b - 10 * a + 40884 := by norm_num; ring
      exact hs (p13 : ℤ) (p75 : ℤ)
    have hp13_val : 10 * p13 = 45035996273704960 := by norm_num [p13]
    have hp75_2 : p75 = 2 ^ 300 := by
      change 16 ^ 75 = 2 ^ 300; rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    have h10 := hp75_2 ▸ Nat.mul_lt_mul_of_pos_left two_pow_300_bounds.1 (by omega : 0 < 5)
    have h5hi : 5 * p75 < 102 * 10 ^ 89 := by
      rw [hp75_2, show 102 * 10 ^ 89 = 5 * (204 * 10 ^ 88) by ring]
      exact Nat.mul_lt_mul_of_pos_left two_pow_300_bounds.2 (by omega)
    have hsmall : 40884 < 10 * p13 ∧ 10 * p13 < 10 ^ 18 := by rw [hp13_val]; norm_num
    omega
  simp only [Nat.card_eq_fintype_card]
  exact ⟨by rw [(eq_w1_poset.{w} (n := 1) (by omega)).1, Nat.orderedBell_one],
    by rw [(eq_w1_poset.{w} (n := 2) (by omega)).1, Nat.orderedBell_two],
    by rw [(eq_w1_poset.{w} (n := 3) (by omega)).1, Nat.orderedBell_three],
    by rw [(eq_w1_poset.{w} (n := 4) (by omega)).1, Nat.orderedBell_four],
    by rw [(eq_w1_poset.{w} (n := 5) (by omega)).1, orderedBell_five],
    by rw [(eq_w1_poset.{w} (n := 6) (by omega)).1, orderedBell_six],
    hf1, hf2, hf3, hf4, by rw [hf4]; norm_num, hf5,
    by simpa only [Nat.card_eq_fintype_card] using ex_width1_values_six.{w}⟩

end WidthOneExamples

end Papers.arxiv_2607_18852
