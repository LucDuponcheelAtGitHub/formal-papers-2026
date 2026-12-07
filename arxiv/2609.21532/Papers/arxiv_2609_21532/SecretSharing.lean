module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Order5
public import Papers.arxiv_2609_21532.Defs

/-!
# $\Theta$-Orbit Secret Sharing Schemes Based on Autoparatopisms

Formalization of the $\Theta$-critical-set secret sharing protocol and order-`5` illustrative
schemes from Section 4 of `arXiv:2609.21532v1` (*Critical sets of Latin squares based on
autoparatopisms*), proved under standard Lean axioms inside `namespace Papers.arxiv_2609_21532`:

- Coalition partial Latin squares `coalitionPartial`, authorized key recovery `CanRecoverKey`,
  and $\Theta$-orbit propagation across candidate completions in `fixedLatinSquares Θ`.
- Minimal authorized coalitions induced by bijective share assignments of a $\Theta$-critical set
  (`canRecoverKey_iff_eq_univ_of_thetaCriticalSet`), participant indispensability
  (`IsIndispensableIn`), and orbit-substitute replacement (`canRecoverKey_replace_same_orbit`).
- Complete verification of the three-participant scheme on `LatinSquare.order5Rep 0` (`ex41Theta`,
  `ex41Entries`), proving `partialOfTripleSet ex41Entries ∈ thetaCriticalSets ex41Theta
  (LatinSquare.order5Rep 0)` of size `3`.
- Complete verification of the bank safe scheme on `LatinSquare.order5Rep 1` (`ex42Theta`,
  `ex42Share`, `ex42AltSquare`), proving the size-`3` $\Theta$-critical set of main shares, the
  director's indispensability even against all four employees colluding, and the substitutability
  of the first and second employees by the third and fourth employees.

## Main declarations

- `Papers.arxiv_2609_21532.coalitionPartial`, `Papers.arxiv_2609_21532.CanRecoverKey`,
  `Papers.arxiv_2609_21532.IsIndispensableIn`.
- `Papers.arxiv_2609_21532.partialExtends_coalitionPartial_iff_iUnion_entryOrbit_subset`,
  `Papers.arxiv_2609_21532.canRecoverKey_iff_eq_univ_of_thetaCriticalSet`,
  `Papers.arxiv_2609_21532.canRecoverKey_replace_same_orbit`,
  `Papers.arxiv_2609_21532.not_isIndispensableIn_of_same_orbit_mem`.
- `Papers.arxiv_2609_21532.ex41Theta`, `Papers.arxiv_2609_21532.ex41Entries`,
  `Papers.arxiv_2609_21532.order5Rep_zero_mem_fixedLatinSquares_ex41Theta`,
  `Papers.arxiv_2609_21532.ex41Partial_mem_thetaCriticalSets`,
  `Papers.arxiv_2609_21532.filledCellCount_ex41Partial`.
- `Papers.arxiv_2609_21532.ex42Theta`, `Papers.arxiv_2609_21532.ex42AltSquare`,
  `Papers.arxiv_2609_21532.ex42Share`,
  `Papers.arxiv_2609_21532.ex42MainPartial_mem_thetaCriticalSets`,
  `Papers.arxiv_2609_21532.not_canRecoverKey_ex42_all_employees`,
  `Papers.arxiv_2609_21532.canRecoverKey_ex42_director_and_substitutes`,
  `Papers.arxiv_2609_21532.isIndispensableIn_ex42_director`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`, Section 4, lines 612--730):
- $\Theta$-orbit secret sharing protocol, minimal critical-set coalitions, orbit propagation, and
  same-orbit substitutes (lines 614--615, 647--650, 728): `coalitionPartial`, `CanRecoverKey`,
  `partialExtends_coalitionPartial_iff_iUnion_entryOrbit_subset`,
  `canRecoverKey_iff_orbitClosure`, `canRecoverKey_iff_eq_univ_of_thetaCriticalSet`,
  `IsIndispensableIn`, `canRecoverKey_replace_same_orbit`,
  `not_isIndispensableIn_of_same_orbit_mem`.
- Example 4.1 (lines 616--645): `ex41Theta`,
  `ex41Entries`, `order5Rep_zero_mem_fixedLatinSquares_ex41Theta`,
  `ex41Partial_mem_thetaCriticalSets`, `filledCellCount_ex41Partial`.
- Bank director and four employees example (lines 651--724): `ex42Theta`, `ex42AltSquare`,
  `ex42Share`, `order5Rep_one_mem_fixedLatinSquares_ex42Theta`,
  `ex42AltSquare_mem_fixedLatinSquares`, `ex42MainPartial_mem_thetaCriticalSets`,
  `filledCellCount_ex42MainPartial`, `not_canRecoverKey_ex42_all_employees`,
  `entryOrbit_ex42Share_three`, `entryOrbit_ex42Share_four`,
  `canRecoverKey_ex42_director_and_substitutes`, `isIndispensableIn_ex42_director`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### $\Theta$-orbit secret sharing protocol, minimal coalitions, and orbit substitutes -/

private lemma isPartialOrthogonalArray3_tripleSet {α : Type*} (L : LatinSquare α) :
    IsPartialOrthogonalArray3 L.tripleSet := by
  rw [← partialTripleSet_some L, ← isPartialLatinSquare_iff_isPartialOrthogonalArray3]
  exact L.isLatinRectangle.isPartialLatinSquare_some

private lemma isPartialOrthogonalArray3_mono {α : Type*} {S₁ S₂ : Set (Fin 3 → α)}
    (hsub : S₁ ⊆ S₂) (hS₂ : IsPartialOrthogonalArray3 S₂) :
    IsPartialOrthogonalArray3 S₁ := by
  rw [isPartialOrthogonalArray3_iff] at hS₂ ⊢
  exact fun i j hij e₁ he₁ e₂ he₂ ↦ hS₂ i j hij e₁ (hsub he₁) e₂ (hsub he₂)

private lemma entryOrbit_eq_iff_mem {α : Type*} [Finite α] {Θ : Paratopism α}
    {e₁ e₂ : Fin 3 → α} :
    entryOrbit Θ e₁ = entryOrbit Θ e₂ ↔ e₁ ∈ entryOrbit Θ e₂ := by
  refine ⟨fun h ↦ h ▸ self_mem_entryOrbit Θ e₁, fun he₁ ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_entryOrbit_iff_exists_nat.mp he₁
  have hrev : Θ ^ ((orderOf Θ - 1) * k) • e₁ = e₂ := by
    rw [← hk, ← mul_smul, ← pow_add]
    have hadd : (orderOf Θ - 1) * k + k = orderOf Θ * k := by
      calc
        (orderOf Θ - 1) * k + k = (orderOf Θ - 1 + 1) * k := (Nat.succ_mul _ _).symm
        _ = orderOf Θ * k := by rw [Nat.sub_add_cancel (orderOf_pos Θ)]
    rw [hadd, pow_mul, pow_orderOf_eq_one, one_pow, one_smul]
  ext x
  rw [mem_entryOrbit_iff_exists_nat, mem_entryOrbit_iff_exists_nat]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + k, by rw [pow_add, mul_smul, hk, hm]⟩,
    fun ⟨m, hm⟩ ↦ ⟨m + (orderOf Θ - 1) * k, by rw [pow_add, mul_smul, hrev, hm]⟩⟩

/-- Acting on an entry `e` by `Θ` preserves its finite-carrier $\Theta$-orbit `entryOrbit Θ`. -/
theorem entryOrbit_smul_eq {α : Type*} [Finite α] (Θ : Paratopism α) (e : Fin 3 → α) :
    entryOrbit Θ (Θ • e) = entryOrbit Θ e :=
  entryOrbit_eq_iff_mem.mpr (mem_entryOrbit_iff_exists_nat.mpr ⟨1, by simp⟩)

/-- Partial table reconstructed by a coalition `C : Set ι` pooling its assigned entry shares
`share '' C`. -/
noncomputable def coalitionPartial {ι α : Type*} (share : ι → Fin 3 → α) (C : Set ι) :
    α → α → Option α :=
  partialOfTripleSet (share '' C)

lemma coalitionPartial_def {ι α : Type*} (share : ι → Fin 3 → α) (C : Set ι) :
    coalitionPartial share C = partialOfTripleSet (share '' C) := by rfl

/-- When `share '' C ⊆ L.tripleSet`, the entry triple set of `coalitionPartial share C` equals
`share '' C`. -/
theorem partialTripleSet_coalitionPartial {ι α : Type*} {L : LatinSquare α}
    {share : ι → Fin 3 → α} {C : Set ι} (hC : share '' C ⊆ L.tripleSet) :
    partialTripleSet (coalitionPartial share C) = share '' C := by
  rw [coalitionPartial_def]
  exact (isPartialOrthogonalArray3_mono hC
    (isPartialOrthogonalArray3_tripleSet L)).partialTripleSet_partialOfTripleSet

/-- Any coalition whose shares come from a Latin square `L` forms a valid partial Latin square. -/
theorem isPartialLatinSquare_coalitionPartial {ι α : Type*} {L : LatinSquare α}
    {share : ι → Fin 3 → α} {C : Set ι} (hC : share '' C ⊆ L.tripleSet) :
    IsPartialLatinSquare (coalitionPartial share C) := by
  rw [coalitionPartial_def]
  exact (isPartialOrthogonalArray3_mono hC
    (isPartialOrthogonalArray3_tripleSet L)).isPartialLatinSquare_partialOfTripleSet

/-- For a valid coalition `share '' C ⊆ L.tripleSet`, a Latin square `L'` extends
`coalitionPartial share C` iff `share '' C ⊆ L'.tripleSet`. -/
theorem partialExtends_coalitionPartial_iff {ι α : Type*} {L : LatinSquare α}
    {share : ι → Fin 3 → α} {C : Set ι} (hC : share '' C ⊆ L.tripleSet) (L' : LatinSquare α) :
    PartialExtends (coalitionPartial share C) L' ↔ share '' C ⊆ L'.tripleSet := by
  rw [partialExtends_iff_partialTripleSet_subset, partialTripleSet_coalitionPartial hC]

/-- A candidate square `L' ∈ fixedLatinSquares Θ` extends `coalitionPartial share C` iff `L'`
contains the entire $\Theta$-orbit `entryOrbit Θ (share i)` of every participant `i ∈ C`. -/
theorem partialExtends_coalitionPartial_iff_iUnion_entryOrbit_subset {ι α : Type*}
    {Θ : Paratopism α} {L L' : LatinSquare α} {share : ι → Fin 3 → α} {C : Set ι}
    (hC : share '' C ⊆ L.tripleSet) (hL' : L' ∈ fixedLatinSquares Θ) :
    PartialExtends (coalitionPartial share C) L' ↔
      (⋃ i ∈ C, entryOrbit Θ (share i)) ⊆ L'.tripleSet := by
  rw [partialExtends_coalitionPartial_iff hC]
  refine ⟨fun hsub ↦ Set.iUnion₂_subset fun i hi ↦
    entryOrbit_subset_tripleSet hL' (hsub ⟨i, hi, rfl⟩), fun hsub {x} ⟨i, hi, hEq⟩ ↦ ?_⟩
  exact hEq ▸ hsub (Set.mem_biUnion hi (self_mem_entryOrbit Θ (share i)))

/-- Authorized key recovery: coalition `C` uniquely recovers the secret Latin square `L` using the
public autoparatopism `Θ`. -/
def CanRecoverKey {ι α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (share : ι → Fin 3 → α) (C : Set ι) : Prop :=
  IsUniquelyThetaCompletableTo Θ (coalitionPartial share C) L

lemma canRecoverKey_def {ι α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (share : ι → Fin 3 → α) (C : Set ι) :
    CanRecoverKey Θ L share C = IsUniquelyThetaCompletableTo Θ (coalitionPartial share C) L := by
  rfl

@[simp, grind =]
lemma canRecoverKey_iff {ι α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {share : ι → Fin 3 → α} {C : Set ι} :
    CanRecoverKey Θ L share C ↔ IsUniquelyThetaCompletableTo Θ (coalitionPartial share C) L := by
  rfl

/-- Uniqueness characterization of `CanRecoverKey` when `L ∈ fixedLatinSquares Θ` and
`share '' C ⊆ L.tripleSet`. -/
theorem canRecoverKey_iff_unique_of_subset {ι α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) {share : ι → Fin 3 → α} {C : Set ι}
    (hC : share '' C ⊆ L.tripleSet) :
    CanRecoverKey Θ L share C ↔
      ∀ L' : LatinSquare α, L' ∈ fixedLatinSquares Θ → share '' C ⊆ L'.tripleSet → L' = L := by
  rw [canRecoverKey_iff, isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff]
  have hPL : IsPartialLatinSquare (coalitionPartial share C) :=
    isPartialLatinSquare_coalitionPartial hC
  have hExtL : PartialExtends (coalitionPartial share C) L :=
    (partialExtends_coalitionPartial_iff hC L).mpr hC
  refine ⟨fun ⟨_, huniq⟩ L' hL' hsub ↦
    huniq L' hL' ((partialExtends_coalitionPartial_iff hC L').mpr hsub),
    fun huniq ↦ ⟨⟨hPL, hL, hExtL⟩, fun L' hL' hExt' ↦
      huniq L' hL' ((partialExtends_coalitionPartial_iff hC L').mp hExt')⟩⟩

/-- Orbit-propagation characterization of `CanRecoverKey`: knowing `Θ`, a valid coalition `C`
recovers `L` iff `L` is the unique square in `fixedLatinSquares Θ` containing
`⋃ i ∈ C, entryOrbit Θ (share i)`. -/
theorem canRecoverKey_iff_iUnion_entryOrbit {ι α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) {share : ι → Fin 3 → α} {C : Set ι}
    (hC : share '' C ⊆ L.tripleSet) :
    CanRecoverKey Θ L share C ↔
      ∀ L' : LatinSquare α, L' ∈ fixedLatinSquares Θ →
        (⋃ i ∈ C, entryOrbit Θ (share i)) ⊆ L'.tripleSet → L' = L := by
  rw [canRecoverKey_iff_unique_of_subset hL hC]
  refine forall₂_congr fun L' hL' ↦ ?_
  rw [← partialExtends_coalitionPartial_iff hC L',
    partialExtends_coalitionPartial_iff_iUnion_entryOrbit_subset hC hL']

/-- `CanRecoverKey` is equivalent to unique $\Theta$-completability of the $\Theta$-orbit closure
`partialOfTripleSet (⋃ i ∈ C, entryOrbit Θ (share i))`. -/
theorem canRecoverKey_iff_orbitClosure {ι α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) {share : ι → Fin 3 → α} {C : Set ι}
    (hC : share '' C ⊆ L.tripleSet) :
    CanRecoverKey Θ L share C ↔
      IsUniquelyThetaCompletableTo Θ
        (partialOfTripleSet (⋃ i ∈ C, entryOrbit Θ (share i))) L := by
  have hOrbSub : (⋃ i ∈ C, entryOrbit Θ (share i)) ⊆ L.tripleSet :=
    Set.iUnion₂_subset fun i hi ↦ entryOrbit_subset_tripleSet hL (hC ⟨i, hi, rfl⟩)
  have hOA : IsPartialOrthogonalArray3 (⋃ i ∈ C, entryOrbit Θ (share i)) :=
    isPartialOrthogonalArray3_mono hOrbSub (isPartialOrthogonalArray3_tripleSet L)
  rw [canRecoverKey_iff_iUnion_entryOrbit hL hC, isUniquelyThetaCompletableTo_iff,
    isThetaCompletableTo_iff]
  have hExtL : PartialExtends (partialOfTripleSet (⋃ i ∈ C, entryOrbit Θ (share i))) L := by
    rw [partialExtends_iff_partialTripleSet_subset, hOA.partialTripleSet_partialOfTripleSet]
    exact hOrbSub
  refine ⟨fun huniq ↦ ⟨⟨hOA.isPartialLatinSquare_partialOfTripleSet, hL, hExtL⟩,
    fun L' hL' hExt' ↦ huniq L' hL' ?_⟩, fun ⟨_, huniq⟩ L' hL' hSub' ↦ huniq L' hL' ?_⟩
  · rwa [partialExtends_iff_partialTripleSet_subset,
      hOA.partialTripleSet_partialOfTripleSet] at hExt'
  · rwa [partialExtends_iff_partialTripleSet_subset, hOA.partialTripleSet_partialOfTripleSet]

/-- Enlarging an authorized coalition within valid shares of `L` preserves `CanRecoverKey`. -/
theorem CanRecoverKey.mono {ι α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {share : ι → Fin 3 → α} {C₁ C₂ : Set ι} (hsub : C₁ ⊆ C₂) (hC₂ : share '' C₂ ⊆ L.tripleSet)
    (h₁ : CanRecoverKey Θ L share C₁) :
    CanRecoverKey Θ L share C₂ := by
  have hL : L ∈ fixedLatinSquares Θ :=
    (isThetaCompletableTo_iff.mp (isUniquelyThetaCompletableTo_iff.mp
      (canRecoverKey_iff.mp h₁)).1).2.1
  have hC₁ : share '' C₁ ⊆ L.tripleSet := (Set.image_mono hsub).trans hC₂
  rw [canRecoverKey_iff_unique_of_subset hL hC₂]
  rw [canRecoverKey_iff_unique_of_subset hL hC₁] at h₁
  exact fun L' hL' hSub₂ ↦ h₁ L' hL' ((Set.image_mono hsub).trans hSub₂)

/-- When `share` bijects the participant type `ι` onto the entry set of a $\Theta$-critical set
`P ∈ thetaCriticalSets Θ L`, a coalition `C` recovers the key `L` iff `C = Set.univ`. -/
theorem canRecoverKey_iff_eq_univ_of_thetaCriticalSet {ι α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L)
    {share : ι → Fin 3 → α} (hinj : Function.Injective share)
    (hrange : Set.range share = partialTripleSet P) {C : Set ι} :
    CanRecoverKey Θ L share C ↔ C = Set.univ := by
  have hCrit := isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)
  have hU := isUniquelyThetaCompletableTo_iff.mp hCrit.1
  have hComp := isThetaCompletableTo_iff.mp hU.1
  refine ⟨fun hRec ↦ ?_, ?_⟩
  · by_contra hne
    have hPsub : partialTripleSet P ⊆ L.tripleSet :=
      partialExtends_iff_partialTripleSet_subset.mp hComp.2.2
    have hCsubP : share '' C ⊆ partialTripleSet P :=
      (Set.image_subset_range share C).trans hrange.le
    have hCoalSet : partialTripleSet (coalitionPartial share C) = share '' C :=
      partialTripleSet_coalitionPartial (hCsubP.trans hPsub)
    have hRef : PartialRefines (coalitionPartial share C) P :=
      partialRefines_iff_partialTripleSet_subset.mpr (hCoalSet.le.trans hCsubP)
    have hneP : coalitionPartial share C ≠ P := fun hEq ↦ hne <| by
      have himg : share '' C = share '' Set.univ := by
        rw [← hCoalSet, hEq, ← hrange, Set.image_univ]
      exact (Set.image_eq_image hinj).mp himg
    exact hCrit.2 (coalitionPartial share C) hRef hneP
      (isUniquelyThetaCompletable_iff.mpr ⟨L, canRecoverKey_iff.mp hRec⟩)
  · rintro rfl
    rw [canRecoverKey_iff, coalitionPartial_def, Set.image_univ, hrange,
      partialOfTripleSet_partialTripleSet]
    exact hCrit.1

theorem canRecoverKey_univ_of_thetaCriticalSet {ι α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L)
    {share : ι → Fin 3 → α} (hrange : Set.range share = partialTripleSet P) :
    CanRecoverKey Θ L share Set.univ := by
  rw [canRecoverKey_iff, coalitionPartial_def, Set.image_univ, hrange,
    partialOfTripleSet_partialTripleSet]
  exact (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1

theorem not_canRecoverKey_of_ne_univ_of_thetaCriticalSet {ι α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L)
    {share : ι → Fin 3 → α} (hinj : Function.Injective share)
    (hrange : Set.range share = partialTripleSet P) {C : Set ι} (hne : C ≠ Set.univ) :
    ¬ CanRecoverKey Θ L share C :=
  mt (canRecoverKey_iff_eq_univ_of_thetaCriticalSet hP hinj hrange).mp hne

/-- Participant `i` is indispensable within coalition `C` when `i ∈ C`, `C` recovers the key `L`,
and removing `i` destroys key recovery. -/
def IsIndispensableIn {ι α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (share : ι → Fin 3 → α) (C : Set ι) (i : ι) : Prop :=
  i ∈ C ∧ CanRecoverKey Θ L share C ∧ ¬ CanRecoverKey Θ L share (C \ {i})

lemma isIndispensableIn_def {ι α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (share : ι → Fin 3 → α) (C : Set ι) (i : ι) :
    IsIndispensableIn Θ L share C i =
      (i ∈ C ∧ CanRecoverKey Θ L share C ∧ ¬ CanRecoverKey Θ L share (C \ {i})) := by rfl

@[simp, grind =]
lemma isIndispensableIn_iff {ι α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {share : ι → Fin 3 → α} {C : Set ι} {i : ι} :
    IsIndispensableIn Θ L share C i ↔
      i ∈ C ∧ CanRecoverKey Θ L share C ∧ ¬ CanRecoverKey Θ L share (C \ {i}) := by rfl

/-- In a non-redundant scheme where `share` bijects `ι` onto a $\Theta$-critical set `P`, every
participant is indispensable in `Set.univ`. -/
theorem isIndispensableIn_univ_of_thetaCriticalSet {ι α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L)
    {share : ι → Fin 3 → α} (hinj : Function.Injective share)
    (hrange : Set.range share = partialTripleSet P) (i : ι) :
    IsIndispensableIn Θ L share Set.univ i := by
  rw [isIndispensableIn_iff]
  refine ⟨Set.mem_univ i, canRecoverKey_univ_of_thetaCriticalSet hP hrange, ?_⟩
  refine not_canRecoverKey_of_ne_univ_of_thetaCriticalSet hP hinj hrange fun hEq ↦ ?_
  have hi : i ∈ (Set.univ \ {i} : Set ι) := by rw [hEq]; exact Set.mem_univ i
  exact hi.2 rfl

/-- Orbit-substitute replacement theorem: if `share i'` has the same $\Theta$-orbit as `share i`,
then replacing participant `i ∈ C` by `i'` preserves `CanRecoverKey`. -/
theorem canRecoverKey_replace_same_orbit {ι α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) {share : ι → Fin 3 → α} {C : Set ι}
    (hC : share '' C ⊆ L.tripleSet) {i i' : ι} (hi : i ∈ C)
    (horb : entryOrbit Θ (share i') = entryOrbit Θ (share i)) :
    CanRecoverKey Θ L share ((C \ {i}) ∪ {i'}) ↔ CanRecoverKey Θ L share C := by
  have hi'L : share i' ∈ L.tripleSet := by
    have hmem : share i' ∈ entryOrbit Θ (share i) := horb ▸ self_mem_entryOrbit Θ (share i')
    exact entryOrbit_subset_tripleSet hL (hC ⟨i, hi, rfl⟩) hmem
  have hC' : share '' ((C \ {i}) ∪ {i'}) ⊆ L.tripleSet := by
    rintro _ ⟨j, hj | rfl, rfl⟩
    · exact hC ⟨j, hj.1, rfl⟩
    · exact hi'L
  have hUnionEq :
      (⋃ j ∈ (C \ {i}) ∪ {i'}, entryOrbit Θ (share j)) = ⋃ j ∈ C, entryOrbit Θ (share j) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, (⟨hjC, _⟩ | rfl), hx⟩
      · exact ⟨j, hjC, hx⟩
      · exact ⟨i, hi, horb ▸ hx⟩
    · rintro ⟨j, hjC, hx⟩
      by_cases hji : j = i
      · subst hji
        exact ⟨i', Or.inr rfl, horb.symm ▸ hx⟩
      · exact ⟨j, Or.inl ⟨hjC, hji⟩, hx⟩
  rw [canRecoverKey_iff_iUnion_entryOrbit hL hC', canRecoverKey_iff_iUnion_entryOrbit hL hC,
    hUnionEq]

/-- Any participant `i ∈ C` accompanied in `C` by a distinct substitute `i' ∈ C` from the same
$\Theta$-orbit is not indispensable in `C`. -/
theorem not_isIndispensableIn_of_same_orbit_mem {ι α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {share : ι → Fin 3 → α} {C : Set ι}
    (hC : share '' C ⊆ L.tripleSet) {i i' : ι} (hi : i ∈ C) (hi' : i' ∈ C) (hne : i' ≠ i)
    (horb : entryOrbit Θ (share i') = entryOrbit Θ (share i)) :
    ¬ IsIndispensableIn Θ L share C i := by
  rw [isIndispensableIn_iff]
  rintro ⟨_, hRec, hNot⟩
  have hSubEq : (C \ {i}) ∪ {i'} = C \ {i} :=
    Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr ⟨hi', hne⟩)
  rw [← hSubEq] at hNot
  exact hNot ((canRecoverKey_replace_same_orbit hL hC hi horb).mpr hRec)

/-! ### Reusable order-`5` isotopism and three-entry critical-set infrastructure -/

/-- A bundled Latin square `L` has the isotopism `Paratopism.ofPair 1 f` as an autoparatopism iff
`f 2 (L r c) = L (f 0 r) (f 1 c)` for all `r, c`. -/
theorem mem_fixedLatinSquares_ofPair_one_iff {α : Type*} {f : Fin 3 → Equiv.Perm α}
    {L : LatinSquare α} :
    L ∈ fixedLatinSquares (Paratopism.ofPair 1 f) ↔
      ∀ r c : α, f 2 (L r c) = L (f 0 r) (f 1 c) := by
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_tripleSet]
  constructor
  · intro hEq r c
    have hm : Paratopism.ofPair 1 f • ![r, c, L r c] ∈ L.tripleSet := by
      rw [← hEq]
      exact ⟨![r, c, L r c], LatinSquare.mem_tripleSet_iff.mpr rfl, rfl⟩
    rw [LatinSquare.mem_tripleSet_iff, Paratopism.ofPair_smul_triple_apply,
      Paratopism.ofPair_smul_triple_apply, Paratopism.ofPair_smul_triple_apply] at hm
    exact hm.symm
  · intro h
    ext e
    simp only [Set.mem_image, LatinSquare.mem_tripleSet_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Paratopism.ofPair_smul_triple_apply, Equiv.Perm.one_apply]
      rw [← ht, h]
    · intro he
      let r := (f 0).symm (e 0)
      let c := (f 1).symm (e 1)
      refine ⟨![r, c, L r c], rfl, finThree_ext ?_ ?_ ?_⟩
      · simp [r]
      · simp [c]
      · rw [Paratopism.ofPair_smul_triple_apply]
        change (f 2) (L r c) = e 2
        rw [h r c]
        simp [r, c, he]

private lemma row_forced_of_other_cols (L : LatinSquare (Fin 5)) (r : Fin 5) {c : Fin 5}
    (s : Fin 5) (h : ∀ c' : Fin 5, c' ≠ c → L r c' ≠ s) : L r c = s := by
  obtain ⟨c', hc'⟩ := L.row_surjective r s
  by_cases hEq : c' = c
  · exact hEq ▸ hc'
  · exact absurd hc' (h c' hEq)

private lemma col_forced_of_other_rows (L : LatinSquare (Fin 5)) {r : Fin 5} (c s : Fin 5)
    (h : ∀ r' : Fin 5, r' ≠ r → L r' c ≠ s) : L r c = s := by
  obtain ⟨r', hr'⟩ := L.col_surjective c s
  by_cases hEq : r' = r
  · exact hEq ▸ hr'
  · exact absurd hr' (h r' hEq)

private lemma filledCellCount_partialOfTripleSet_three {α : Type*} [Fintype α]
    {L : LatinSquare α} {e₁ e₂ e₃ : Fin 3 → α}
    (he₁ : e₁ ∈ L.tripleSet) (he₂ : e₂ ∈ L.tripleSet) (he₃ : e₃ ∈ L.tripleSet)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    LatinSquare.filledCellCount (partialOfTripleSet {e₁, e₂, e₃}) = 3 := by
  have hsub : ({e₁, e₂, e₃} : Set (Fin 3 → α)) ⊆ L.tripleSet := by
    rintro e (rfl | rfl | rfl) <;> assumption
  have hOA := isPartialOrthogonalArray3_mono hsub (isPartialOrthogonalArray3_tripleSet L)
  rw [filledCellCount_eq_ncard_partialTripleSet, hOA.partialTripleSet_partialOfTripleSet,
    Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]

private lemma isThetaCriticalSet_partialOfTripleSet_three {α : Type*}
    {Θ : Paratopism α} {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ)
    {e₁ e₂ e₃ : Fin 3 → α}
    (he₁ : e₁ ∈ L.tripleSet) (he₂ : e₂ ∈ L.tripleSet) (he₃ : e₃ ∈ L.tripleSet)
    (huniq : ∀ L' ∈ fixedLatinSquares Θ,
      e₁ ∈ L'.tripleSet → e₂ ∈ L'.tripleSet → e₃ ∈ L'.tripleSet → L' = L)
    (hAlt₁ : ∃ L₁ ∈ fixedLatinSquares Θ, L₁ ≠ L ∧ e₂ ∈ L₁.tripleSet ∧ e₃ ∈ L₁.tripleSet)
    (hAlt₂ : ∃ L₂ ∈ fixedLatinSquares Θ, L₂ ≠ L ∧ e₁ ∈ L₂.tripleSet ∧ e₃ ∈ L₂.tripleSet)
    (hAlt₃ : ∃ L₃ ∈ fixedLatinSquares Θ, L₃ ≠ L ∧ e₁ ∈ L₃.tripleSet ∧ e₂ ∈ L₃.tripleSet) :
    partialOfTripleSet {e₁, e₂, e₃} ∈ thetaCriticalSets Θ L := by
  classical
  have hsub : ({e₁, e₂, e₃} : Set (Fin 3 → α)) ⊆ L.tripleSet := by
    rintro e (rfl | rfl | rfl) <;> assumption
  have hOA := isPartialOrthogonalArray3_mono hsub (isPartialOrthogonalArray3_tripleSet L)
  have hPTS : partialTripleSet (partialOfTripleSet {e₁, e₂, e₃}) = {e₁, e₂, e₃} :=
    hOA.partialTripleSet_partialOfTripleSet
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff_eraseCell]
  refine ⟨isUniquelyThetaCompletableTo_iff.mpr
    ⟨isThetaCompletableTo_iff.mpr ⟨hOA.isPartialLatinSquare_partialOfTripleSet, hL,
      partialExtends_iff_partialTripleSet_subset.mpr (hPTS.le.trans hsub)⟩,
      fun L' hL' hExt' ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · have hsub' : ({e₁, e₂, e₃} : Set (Fin 3 → α)) ⊆ L'.tripleSet :=
      hPTS ▸ partialExtends_iff_partialTripleSet_subset.mp hExt'
    exact huniq L' hL' (hsub' (Or.inl rfl)) (hsub' (Or.inr (Or.inl rfl)))
      (hsub' (Or.inr (Or.inr rfl)))
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
    have hm : ![r, c, s] ∈ ({e₁, e₂, e₃} : Set (Fin 3 → α)) := by
      rw [← hPTS, mem_partialTripleSet_iff]
      exact hs
    have hEraseExt : ∀ {L' : LatinSquare α} {a : Fin 3 → α},
        (∀ x ∈ ({e₁, e₂, e₃} : Set (Fin 3 → α)), x = a ∨ x ∈ L'.tripleSet) →
        ![r, c, s] = a → PartialExtends (LatinSquare.eraseCell
          (partialOfTripleSet {e₁, e₂, e₃}) r c) L' := by
      intro L' a hrem ha u v w huv
      rw [LatinSquare.eraseCell_apply] at huv
      split_ifs at huv with hrcEq
      have huw : ![u, v, w] ∈ ({e₁, e₂, e₃} : Set (Fin 3 → α)) := by
        rw [← hPTS, mem_partialTripleSet_iff]
        exact huv
      rcases hrem ![u, v, w] huw with hEqA | hMem
      · exfalso
        have hEqRC : ![u, v, w] = ![r, c, s] := hEqA.trans ha.symm
        exact hrcEq ⟨congrFun hEqRC 0, congrFun hEqRC 1⟩
      · exact LatinSquare.mem_tripleSet_iff.mp hMem
    rcases hm with h1 | h2 | h3
    · obtain ⟨L₁, hL₁, hne₁, h12', h13'⟩ := hAlt₁
      refine ⟨L₁, hL₁, hne₁, hEraseExt ?_ h1⟩
      rintro x (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr h12', Or.inr h13']
    · obtain ⟨L₂, hL₂, hne₂, h21', h23'⟩ := hAlt₂
      refine ⟨L₂, hL₂, hne₂, hEraseExt ?_ h2⟩
      rintro x (rfl | rfl | rfl)
      exacts [Or.inr h21', Or.inl rfl, Or.inr h23']
    · obtain ⟨L₃, hL₃, hne₃, h31', h32'⟩ := hAlt₃
      refine ⟨L₃, hL₃, hne₃, hEraseExt ?_ h3⟩
      rintro x (rfl | rfl | rfl)
      exacts [Or.inr h31', Or.inr h32', Or.inl rfl]

/-! ### Three-participant critical-set scheme on `LatinSquare.order5Rep 0` -/

/-- Row permutation $(1\;2\;4\;3)$ on `Fin 5` (`0`-indexed version of $(2\;3\;5\;4)$). -/
def ex41RowPerm : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3

/-- Column and symbol permutation $(0\;1\;3\;2)$ on `Fin 5` (`0`-indexed version of
$(1\;2\;4\;3)$). -/
def ex41ColSymPerm : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2

/-- Autoparatopism $\Theta = (\mathrm{Id}_3; ((2354), (1243), (1243)))$ on `Fin 5`. -/
def ex41Theta : Paratopism (Fin 5) :=
  Paratopism.ofPair 1 ![ex41RowPerm, ex41ColSymPerm, ex41ColSymPerm]

lemma ex41Theta_def :
    ex41Theta = Paratopism.ofPair 1 ![ex41RowPerm, ex41ColSymPerm, ex41ColSymPerm] := by rfl

/-- Three-entry share set `{(1, 1, 2), (1, 3, 4), (1, 4, 0)}` (`0`-indexed version of
`{(2, 2, 3), (2, 4, 5), (2, 5, 1)}`). -/
def ex41Entries : Set (Fin 3 → Fin 5) :=
  {![1, 1, 2], ![1, 3, 4], ![1, 4, 0]}

lemma ex41Entries_def : ex41Entries = {![1, 1, 2], ![1, 3, 4], ![1, 4, 0]} := by rfl

/-- `LatinSquare.order5Rep 0` has `ex41Theta` as an autoparatopism. -/
theorem order5Rep_zero_mem_fixedLatinSquares_ex41Theta :
    LatinSquare.order5Rep 0 ∈ fixedLatinSquares ex41Theta := by
  rw [ex41Theta_def, mem_fixedLatinSquares_ofPair_one_iff]
  decide

private def ex41AltTable1 : Fin 5 → Fin 5 → Fin 5
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![2, 3, 1, 4, 0]
  | 2 => ![3, 0, 4, 2, 1]
  | 3 => ![1, 4, 3, 0, 2]
  | 4 => ![4, 2, 0, 1, 3]

private def ex41AltSquare1 : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (L := ex41AltTable1) ⟨by decide, by decide⟩

private def ex41AltTable2 : Fin 5 → Fin 5 → Fin 5
  | 0 => ![2, 0, 3, 1, 4]
  | 1 => ![1, 2, 4, 3, 0]
  | 2 => ![4, 3, 2, 0, 1]
  | 3 => ![3, 1, 0, 4, 2]
  | 4 => ![0, 4, 1, 2, 3]

private def ex41AltSquare2 : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (L := ex41AltTable2) ⟨by decide, by decide⟩

private def ex41AltTable3 : Fin 5 → Fin 5 → Fin 5
  | 0 => ![1, 3, 0, 2, 4]
  | 1 => ![0, 2, 3, 4, 1]
  | 2 => ![2, 1, 4, 0, 3]
  | 3 => ![3, 4, 2, 1, 0]
  | 4 => ![4, 0, 1, 3, 2]

private def ex41AltSquare3 : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (L := ex41AltTable3) ⟨by decide, by decide⟩

private lemma ex41_unique_completion {L' : LatinSquare (Fin 5)}
    (hL' : L' ∈ fixedLatinSquares ex41Theta)
    (h1 : ![1, 1, 2] ∈ L'.tripleSet) (h2 : ![1, 3, 4] ∈ L'.tripleSet)
    (h3 : ![1, 4, 0] ∈ L'.tripleSet) :
    L' = LatinSquare.order5Rep 0 := by
  have hstep : ∀ r c : Fin 5, L' (ex41RowPerm r) (ex41ColSymPerm c) = ex41ColSymPerm (L' r c) := by
    intro r c
    exact ((mem_fixedLatinSquares_ofPair_one_iff.mp (ex41Theta_def ▸ hL')) r c).symm
  have step_of : ∀ (r c s r' c' s' : Fin 5),
      ex41RowPerm r = r' → ex41ColSymPerm c = c' → ex41ColSymPerm s = s' →
      L' r c = s → L' r' c' = s' := by
    intro r c s r' c' s' hr hc hs hrc
    rw [← hr, ← hc, hstep, hrc, hs]
  have e11 : L' 1 1 = 2 := LatinSquare.mem_tripleSet_iff.mp h1
  have e23 : L' 2 3 = 0 := step_of 1 1 2 2 3 0 (by decide) (by decide) (by decide) e11
  have e42 : L' 4 2 = 1 := step_of 2 3 0 4 2 1 (by decide) (by decide) (by decide) e23
  have e30 : L' 3 0 = 3 := step_of 4 2 1 3 0 3 (by decide) (by decide) (by decide) e42
  have e13 : L' 1 3 = 4 := LatinSquare.mem_tripleSet_iff.mp h2
  have e22 : L' 2 2 = 4 := step_of 1 3 4 2 2 4 (by decide) (by decide) (by decide) e13
  have e40 : L' 4 0 = 4 := step_of 2 2 4 4 0 4 (by decide) (by decide) (by decide) e22
  have e31 : L' 3 1 = 4 := step_of 4 0 4 3 1 4 (by decide) (by decide) (by decide) e40
  have e14 : L' 1 4 = 0 := LatinSquare.mem_tripleSet_iff.mp h3
  have e24 : L' 2 4 = 1 := step_of 1 4 0 2 4 1 (by decide) (by decide) (by decide) e14
  have e44 : L' 4 4 = 3 := step_of 2 4 1 4 4 3 (by decide) (by decide) (by decide) e24
  have e34 : L' 3 4 = 2 := step_of 4 4 3 3 4 2 (by decide) (by decide) (by decide) e44
  have e10_ne3 : L' 1 0 ≠ 3 := fun hEq ↦
    absurd (L'.col_injective 0 (hEq.trans e30.symm)) (by decide)
  have e12 : L' 1 2 = 3 := row_forced_of_other_cols L' 1 3 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact e10_ne3
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e11]; decide
    | 2 => exact absurd rfl hne
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e13]; decide
    | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e14]; decide
    | _ + 5 => omega
  have e10 : L' 1 0 = 1 := row_forced_of_other_cols L' 1 1 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact absurd rfl hne
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e11]; decide
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e12]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e13]; decide
    | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e14]; decide
    | _ + 5 => omega
  have e21 : L' 2 1 = 3 := step_of 1 0 1 2 1 3 (by decide) (by decide) (by decide) e10
  have e43 : L' 4 3 = 2 := step_of 2 1 3 4 3 2 (by decide) (by decide) (by decide) e21
  have e32 : L' 3 2 = 0 := step_of 4 3 2 3 2 0 (by decide) (by decide) (by decide) e43
  have e20 : L' 2 0 = 2 := step_of 1 2 3 2 0 2 (by decide) (by decide) (by decide) e12
  have e41 : L' 4 1 = 0 := step_of 2 0 2 4 1 0 (by decide) (by decide) (by decide) e20
  have e33 : L' 3 3 = 1 := step_of 4 1 0 3 3 1 (by decide) (by decide) (by decide) e41
  have e00 : L' 0 0 = 0 := col_forced_of_other_rows L' 0 0 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact absurd rfl hne
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e10]; decide
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e20]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e30]; decide
    | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e40]; decide
    | _ + 5 => omega
  have e01 : L' 0 1 = 1 := step_of 0 0 0 0 1 1 (by decide) (by decide) (by decide) e00
  have e03 : L' 0 3 = 3 := step_of 0 1 1 0 3 3 (by decide) (by decide) (by decide) e01
  have e02 : L' 0 2 = 2 := step_of 0 3 3 0 2 2 (by decide) (by decide) (by decide) e03
  have e04 : L' 0 4 = 4 := row_forced_of_other_cols L' 0 4 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => rw [show (⟨0, hv⟩ : Fin 5) = 0 from rfl, e00]; decide
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e01]; decide
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e02]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e03]; decide
    | 4 => exact absurd rfl hne
    | _ + 5 => omega
  refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
  match r, c with
  | 0, 0 => exact e00 | 0, 1 => exact e01 | 0, 2 => exact e02 | 0, 3 => exact e03
  | 0, 4 => exact e04
  | 1, 0 => exact e10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
  | 1, 4 => exact e14
  | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
  | 2, 4 => exact e24
  | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
  | 3, 4 => exact e34
  | 4, 0 => exact e40 | 4, 1 => exact e41 | 4, 2 => exact e42 | 4, 3 => exact e43
  | 4, 4 => exact e44
  | _ + 5, _ | _, _ + 5 => omega

/-- `partialOfTripleSet ex41Entries` is an `ex41Theta`-critical set of `LatinSquare.order5Rep 0`. -/
theorem ex41Partial_mem_thetaCriticalSets :
    partialOfTripleSet ex41Entries ∈
      thetaCriticalSets ex41Theta (LatinSquare.order5Rep 0) := by
  rw [ex41Entries_def]
  refine isThetaCriticalSet_partialOfTripleSet_three
    order5Rep_zero_mem_fixedLatinSquares_ex41Theta
    (by simp [LatinSquare.mem_tripleSet_iff])
    (by simp [LatinSquare.mem_tripleSet_iff])
    (by simp [LatinSquare.mem_tripleSet_iff])
    (fun L' hL' h1 h2 h3 ↦ ex41_unique_completion hL' h1 h2 h3) ?_ ?_ ?_
  · refine ⟨ex41AltSquare1, ?_, ?_, ?_, ?_⟩
    · rw [ex41Theta_def, mem_fixedLatinSquares_ofPair_one_iff]; decide
    · intro hEq; have := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 1) 1
      exact absurd this (by decide)
    · rw [LatinSquare.mem_tripleSet_iff]; decide
    · rw [LatinSquare.mem_tripleSet_iff]; decide
  · refine ⟨ex41AltSquare2, ?_, ?_, ?_, ?_⟩
    · rw [ex41Theta_def, mem_fixedLatinSquares_ofPair_one_iff]; decide
    · intro hEq; have := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 1) 3
      exact absurd this (by decide)
    · rw [LatinSquare.mem_tripleSet_iff]; decide
    · rw [LatinSquare.mem_tripleSet_iff]; decide
  · refine ⟨ex41AltSquare3, ?_, ?_, ?_, ?_⟩
    · rw [ex41Theta_def, mem_fixedLatinSquares_ofPair_one_iff]; decide
    · intro hEq; have := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 1) 4
      exact absurd this (by decide)
    · rw [LatinSquare.mem_tripleSet_iff]; decide
    · rw [LatinSquare.mem_tripleSet_iff]; decide

/-- The critical set `partialOfTripleSet ex41Entries` has size `3`. -/
theorem filledCellCount_ex41Partial :
    LatinSquare.filledCellCount (partialOfTripleSet ex41Entries) = 3 := by
  rw [ex41Entries_def]
  exact filledCellCount_partialOfTripleSet_three (L := LatinSquare.order5Rep 0)
    (by simp [LatinSquare.mem_tripleSet_iff])
    (by simp [LatinSquare.mem_tripleSet_iff])
    (by simp [LatinSquare.mem_tripleSet_iff])
    (fun h ↦ absurd (congrFun h 1) (by decide))
    (fun h ↦ absurd (congrFun h 1) (by decide))
    (fun h ↦ absurd (congrFun h 1) (by decide))

/-! ### Bank director and four employees scheme on `LatinSquare.order5Rep 1` -/

/-- Autoparatopism $\Theta = (1^3; ((13)(45), (25)(34), (13)(45)))$ on `Fin 5`. -/
def ex42Theta : Paratopism (Fin 5) :=
  Paratopism.ofPair 1
    ![Equiv.swap 0 2 * Equiv.swap 3 4,
      Equiv.swap 1 4 * Equiv.swap 2 3,
      Equiv.swap 0 2 * Equiv.swap 3 4]

lemma ex42Theta_def :
    ex42Theta = Paratopism.ofPair 1
      ![Equiv.swap 0 2 * Equiv.swap 3 4,
        Equiv.swap 1 4 * Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 3 4] := by rfl

/-- Raw table of the alternative order-`5` Latin square agreeing with `LatinSquare.order5Rep 1`
on all four employee shares while differing at the director's share. -/
def ex42AltTable : Fin 5 → Fin 5 → Fin 5
  | 0 => ![3, 0, 2, 1, 4]
  | 1 => ![1, 2, 4, 3, 0]
  | 2 => ![4, 3, 1, 0, 2]
  | 3 => ![0, 4, 3, 2, 1]
  | 4 => ![2, 1, 0, 4, 3]

/-- Bundled alternative order-`5` Latin square witnessing the director's indispensability. -/
def ex42AltSquare : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (L := ex42AltTable) ⟨by decide, by decide⟩

@[simp]
lemma ex42AltSquare_apply (r c : Fin 5) : ex42AltSquare r c = ex42AltTable r c := by rfl

/-- Share assignment for the five bank participants (`0` = director, `1, 2` = main employees,
`3, 4` = substitute employees). -/
def ex42Share : Fin 5 → Fin 3 → Fin 5
  | 0 => ![0, 3, 3]
  | 1 => ![3, 1, 4]
  | 2 => ![3, 3, 2]
  | 3 => ![4, 4, 3]
  | 4 => ![4, 2, 0]

@[simp] lemma ex42Share_zero : ex42Share 0 = ![0, 3, 3] := by rfl
@[simp] lemma ex42Share_one : ex42Share 1 = ![3, 1, 4] := by rfl
@[simp] lemma ex42Share_two : ex42Share 2 = ![3, 3, 2] := by rfl
@[simp] lemma ex42Share_three : ex42Share 3 = ![4, 4, 3] := by rfl
@[simp] lemma ex42Share_four : ex42Share 4 = ![4, 2, 0] := by rfl

/-- `LatinSquare.order5Rep 1` has `ex42Theta` as an autoparatopism. -/
theorem order5Rep_one_mem_fixedLatinSquares_ex42Theta :
    LatinSquare.order5Rep 1 ∈ fixedLatinSquares ex42Theta := by
  rw [ex42Theta_def, mem_fixedLatinSquares_ofPair_one_iff]
  decide

/-- `ex42AltSquare` also has `ex42Theta` as an autoparatopism. -/
theorem ex42AltSquare_mem_fixedLatinSquares :
    ex42AltSquare ∈ fixedLatinSquares ex42Theta := by
  rw [ex42Theta_def, mem_fixedLatinSquares_ofPair_one_iff]
  decide

/-- `ex42AltSquare` is distinct from the secret key `LatinSquare.order5Rep 1`. -/
theorem ex42AltSquare_ne_order5Rep_one :
    ex42AltSquare ≠ LatinSquare.order5Rep 1 := by
  intro hEq
  have h03 := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 0) 3
  exact absurd h03 (by decide)

/-- Every participant's assigned share in `ex42Share` belongs to
`(LatinSquare.order5Rep 1).tripleSet`. -/
theorem ex42Share_mem_tripleSet (i : Fin 5) :
    ex42Share i ∈ (LatinSquare.order5Rep 1).tripleSet := by
  fin_cases i <;> (rw [LatinSquare.mem_tripleSet_iff]; decide)

private def ex42WitnessTable2 : Fin 5 → Fin 5 → Fin 5
  | 0 => ![0, 2, 1, 3, 4]
  | 1 => ![1, 4, 2, 0, 3]
  | 2 => ![2, 3, 4, 1, 0]
  | 3 => ![4, 0, 3, 2, 1]
  | 4 => ![3, 1, 0, 4, 2]

private def ex42WitnessSquare2 : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (L := ex42WitnessTable2) ⟨by decide, by decide⟩

private def ex42WitnessTable3 : Fin 5 → Fin 5 → Fin 5
  | 0 => ![2, 1, 0, 3, 4]
  | 1 => ![1, 2, 3, 4, 0]
  | 2 => ![0, 3, 4, 2, 1]
  | 3 => ![3, 4, 1, 0, 2]
  | 4 => ![4, 0, 2, 1, 3]

private def ex42WitnessSquare3 : LatinSquare (Fin 5) :=
  LatinSquare.ofIsLatinRectangle (L := ex42WitnessTable3) ⟨by decide, by decide⟩

private lemma ex42_unique_completion {L' : LatinSquare (Fin 5)}
    (hL' : L' ∈ fixedLatinSquares ex42Theta)
    (h1 : ![0, 3, 3] ∈ L'.tripleSet) (h2 : ![3, 1, 4] ∈ L'.tripleSet)
    (h3 : ![3, 3, 2] ∈ L'.tripleSet) :
    L' = LatinSquare.order5Rep 1 := by
  let fR : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 3 4
  let fC : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
  have hstep : ∀ r c : Fin 5, L' (fR r) (fC c) = fR (L' r c) := fun r c ↦
    ((mem_fixedLatinSquares_ofPair_one_iff.mp (ex42Theta_def ▸ hL')) r c).symm
  have step_of : ∀ (r c s r' c' s' : Fin 5),
      fR r = r' → fC c = c' → fR s = s' → L' r c = s → L' r' c' = s' := by
    intro r c s r' c' s' hr hc hs hrc
    rw [← hr, ← hc, hstep, hrc, hs]
  have e10 : L' 1 0 = 1 := by
    have hfix : fR (L' 1 0) = L' 1 0 := (hstep 1 0).symm
    have hcases : ∀ y : Fin 5,
        ((Equiv.swap (0 : Fin 5) 2 * Equiv.swap 3 4 : Equiv.Perm (Fin 5)) y = y) → y = 1 := by
      decide
    exact hcases (L' 1 0) hfix
  have e03 : L' 0 3 = 3 := LatinSquare.mem_tripleSet_iff.mp h1
  have e22 : L' 2 2 = 4 := step_of 0 3 3 2 2 4 (by decide) (by decide) (by decide) e03
  have e31 : L' 3 1 = 4 := LatinSquare.mem_tripleSet_iff.mp h2
  have e44 : L' 4 4 = 3 := step_of 3 1 4 4 4 3 (by decide) (by decide) (by decide) e31
  have e33 : L' 3 3 = 2 := LatinSquare.mem_tripleSet_iff.mp h3
  have e42 : L' 4 2 = 0 := step_of 3 3 2 4 2 0 (by decide) (by decide) (by decide) e33
  have e34_ne1 : L' 3 4 ≠ 1 := by
    intro he34
    have e41 : L' 4 1 = 1 := step_of 3 4 1 4 1 1 (by decide) (by decide) (by decide) he34
    have e02 : L' 0 2 = 1 := row_forced_of_other_cols L' 0 1 fun ⟨v, hv⟩ hne ↦ by
      match v with
      | 0 => exact fun h ↦ absurd (L'.col_injective 0 (h.trans e10.symm)) (by decide)
      | 1 => exact fun h ↦ absurd (L'.col_injective 1 (h.trans e41.symm)) (by decide)
      | 2 => exact absurd rfl hne
      | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e03]; decide
      | 4 => exact fun h ↦ absurd (L'.col_injective 4 (h.trans he34.symm)) (by decide)
      | _ + 5 => omega
    have e23 : L' 2 3 = 1 := step_of 0 2 1 2 3 1 (by decide) (by decide) (by decide) e02
    have e32 : L' 3 2 = 3 := row_forced_of_other_cols L' 3 3 fun ⟨v, hv⟩ hne ↦ by
      have ne0 : L' 3 2 ≠ 0 := fun h ↦ absurd (L'.col_injective 2 (h.trans e42.symm)) (by decide)
      match v with
      | 0 =>
        intro h30
        have h30' : L' 3 0 = 3 := h30
        have : L' 3 2 = 0 := row_forced_of_other_cols L' 3 0 fun ⟨w, hw⟩ hne' ↦ by
          match w with
          | 0 => rw [show (⟨0, hw⟩ : Fin 5) = 0 from rfl, h30']; decide
          | 1 => rw [show (⟨1, hw⟩ : Fin 5) = 1 from rfl, e31]; decide
          | 2 => exact absurd rfl hne'
          | 3 => rw [show (⟨3, hw⟩ : Fin 5) = 3 from rfl, e33]; decide
          | 4 => rw [show (⟨4, hw⟩ : Fin 5) = 4 from rfl, he34]; decide
          | _ + 5 => omega
        exact ne0 this
      | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e31]; decide
      | 2 => exact absurd rfl hne
      | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e33]; decide
      | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, he34]; decide
      | _ + 5 => omega
    have e43 : L' 4 3 = 4 := step_of 3 2 3 4 3 4 (by decide) (by decide) (by decide) e32
    have e13 : L' 1 3 = 0 := col_forced_of_other_rows L' 3 0 fun ⟨v, hv⟩ hne ↦ by
      match v with
      | 0 => rw [show (⟨0, hv⟩ : Fin 5) = 0 from rfl, e03]; decide
      | 1 => exact absurd rfl hne
      | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e23]; decide
      | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e33]; decide
      | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e43]; decide
      | _ + 5 => omega
    have e12 : L' 1 2 = 2 := step_of 1 3 0 1 2 2 (by decide) (by decide) (by decide) e13
    have e11 : L' 1 1 = 3 := row_forced_of_other_cols L' 1 3 fun ⟨v, hv⟩ hne ↦ by
      match v with
      | 0 => rw [show (⟨0, hv⟩ : Fin 5) = 0 from rfl, e10]; decide
      | 1 => exact absurd rfl hne
      | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e12]; decide
      | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e13]; decide
      | 4 => exact fun h14 ↦
        absurd (L'.col_injective 4 (h14.trans e44.symm)) (by decide)
      | _ + 5 => omega
    have e14 : L' 1 4 = 4 := step_of 1 1 3 1 4 4 (by decide) (by decide) (by decide) e11
    rcases h01 : L' 0 1 with ⟨v, hv⟩
    match v with
    | 0 =>
      have h01' : L' 0 1 = 0 := h01
      have e24 : L' 2 4 = 2 := step_of 0 1 0 2 4 2 (by decide) (by decide) (by decide) h01'
      have e21 : L' 2 1 = 2 := col_forced_of_other_rows L' 1 2 fun ⟨w, hw⟩ hne ↦ by
        match w with
        | 0 => rw [show (⟨0, hw⟩ : Fin 5) = 0 from rfl, h01']; decide
        | 1 => rw [show (⟨1, hw⟩ : Fin 5) = 1 from rfl, e11]; decide
        | 2 => exact absurd rfl hne
        | 3 => rw [show (⟨3, hw⟩ : Fin 5) = 3 from rfl, e31]; decide
        | 4 => rw [show (⟨4, hw⟩ : Fin 5) = 4 from rfl, e41]; decide
        | _ + 5 => omega
      exact absurd (L'.row_injective 2 (e21.trans e24.symm)) (by decide)
    | 2 =>
      have h01' : L' 0 1 = 2 := h01
      have e24 : L' 2 4 = 0 := step_of 0 1 2 2 4 0 (by decide) (by decide) (by decide) h01'
      have e21 : L' 2 1 = 0 := col_forced_of_other_rows L' 1 0 fun ⟨w, hw⟩ hne ↦ by
        match w with
        | 0 => rw [show (⟨0, hw⟩ : Fin 5) = 0 from rfl, h01']; decide
        | 1 => rw [show (⟨1, hw⟩ : Fin 5) = 1 from rfl, e11]; decide
        | 2 => exact absurd rfl hne
        | 3 => rw [show (⟨3, hw⟩ : Fin 5) = 3 from rfl, e31]; decide
        | 4 => rw [show (⟨4, hw⟩ : Fin 5) = 4 from rfl, e41]; decide
        | _ + 5 => omega
      exact absurd (L'.row_injective 2 (e21.trans e24.symm)) (by decide)
    | 1 => exact absurd (L'.col_injective 1 (h01.trans e41.symm)) (by decide)
    | 3 => exact absurd (L'.col_injective 1 (h01.trans e11.symm)) (by decide)
    | 4 => exact absurd (L'.col_injective 1 (h01.trans e31.symm)) (by decide)
    | _ + 5 => omega
  have e32 : L' 3 2 = 1 := row_forced_of_other_cols L' 3 1 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact fun h ↦ absurd (L'.col_injective 0 (h.trans e10.symm)) (by decide)
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e31]; decide
    | 2 => exact absurd rfl hne
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e33]; decide
    | 4 => exact e34_ne1
    | _ + 5 => omega
  have e43 : L' 4 3 = 1 := step_of 3 2 1 4 3 1 (by decide) (by decide) (by decide) e32
  have e30 : L' 3 0 = 3 := row_forced_of_other_cols L' 3 3 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact absurd rfl hne
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e31]; decide
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e32]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e33]; decide
    | 4 => exact fun h34 ↦ absurd (L'.col_injective 4 (h34.trans e44.symm)) (by decide)
    | _ + 5 => omega
  have e34 : L' 3 4 = 0 := row_forced_of_other_cols L' 3 0 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => rw [show (⟨0, hv⟩ : Fin 5) = 0 from rfl, e30]; decide
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e31]; decide
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e32]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e33]; decide
    | 4 => exact absurd rfl hne
    | _ + 5 => omega
  have e40 : L' 4 0 = 4 := step_of 3 0 3 4 0 4 (by decide) (by decide) (by decide) e30
  have e41 : L' 4 1 = 2 := step_of 3 4 0 4 1 2 (by decide) (by decide) (by decide) e34
  have e12 : L' 1 2 = 3 := col_forced_of_other_rows L' 2 3 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact fun h02 ↦ absurd (L'.row_injective 0 (h02.trans e03.symm)) (by decide)
    | 1 => exact absurd rfl hne
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e22]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e32]; decide
    | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e42]; decide
    | _ + 5 => omega
  have e02 : L' 0 2 = 2 := col_forced_of_other_rows L' 2 2 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact absurd rfl hne
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e12]; decide
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e22]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e32]; decide
    | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e42]; decide
    | _ + 5 => omega
  have e23 : L' 2 3 = 0 := step_of 0 2 2 2 3 0 (by decide) (by decide) (by decide) e02
  have e13 : L' 1 3 = 4 := step_of 1 2 3 1 3 4 (by decide) (by decide) (by decide) e12
  have e14 : L' 1 4 = 2 := row_forced_of_other_cols L' 1 2 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => rw [show (⟨0, hv⟩ : Fin 5) = 0 from rfl, e10]; decide
    | 1 => exact fun h11 ↦ absurd (L'.col_injective 1 (h11.trans e41.symm)) (by decide)
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e12]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e13]; decide
    | 4 => exact absurd rfl hne
    | _ + 5 => omega
  have e11 : L' 1 1 = 0 := step_of 1 4 2 1 1 0 (by decide) (by decide) (by decide) e14
  have e20 : L' 2 0 = 2 := col_forced_of_other_rows L' 0 2 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => exact fun h00 ↦ absurd (L'.row_injective 0 (h00.trans e02.symm)) (by decide)
    | 1 => rw [show (⟨1, hv⟩ : Fin 5) = 1 from rfl, e10]; decide
    | 2 => exact absurd rfl hne
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e30]; decide
    | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e40]; decide
    | _ + 5 => omega
  have e00 : L' 0 0 = 0 := step_of 2 0 2 0 0 0 (by decide) (by decide) (by decide) e20
  have e04 : L' 0 4 = 4 := row_forced_of_other_cols L' 0 4 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => rw [show (⟨0, hv⟩ : Fin 5) = 0 from rfl, e00]; decide
    | 1 => exact fun h01 ↦ absurd (L'.col_injective 1 (h01.trans e31.symm)) (by decide)
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e02]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e03]; decide
    | 4 => exact absurd rfl hne
    | _ + 5 => omega
  have e01 : L' 0 1 = 1 := row_forced_of_other_cols L' 0 1 fun ⟨v, hv⟩ hne ↦ by
    match v with
    | 0 => rw [show (⟨0, hv⟩ : Fin 5) = 0 from rfl, e00]; decide
    | 1 => exact absurd rfl hne
    | 2 => rw [show (⟨2, hv⟩ : Fin 5) = 2 from rfl, e02]; decide
    | 3 => rw [show (⟨3, hv⟩ : Fin 5) = 3 from rfl, e03]; decide
    | 4 => rw [show (⟨4, hv⟩ : Fin 5) = 4 from rfl, e04]; decide
    | _ + 5 => omega
  have e24 : L' 2 4 = 1 := step_of 0 1 1 2 4 1 (by decide) (by decide) (by decide) e01
  have e21 : L' 2 1 = 3 := step_of 0 4 4 2 1 3 (by decide) (by decide) (by decide) e04
  refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
  match r, c with
  | 0, 0 => exact e00 | 0, 1 => exact e01 | 0, 2 => exact e02 | 0, 3 => exact e03
  | 0, 4 => exact e04
  | 1, 0 => exact e10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
  | 1, 4 => exact e14
  | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
  | 2, 4 => exact e24
  | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
  | 3, 4 => exact e34
  | 4, 0 => exact e40 | 4, 1 => exact e41 | 4, 2 => exact e42 | 4, 3 => exact e43
  | 4, 4 => exact e44
  | _ + 5, _ | _, _ + 5 => omega

/-- The three main shares `{![0, 3, 3], ![3, 1, 4], ![3, 3, 2]}` form an `ex42Theta`-critical set
of `LatinSquare.order5Rep 1`. -/
theorem ex42MainPartial_mem_thetaCriticalSets :
    partialOfTripleSet {![0, 3, 3], ![3, 1, 4], ![3, 3, 2]} ∈
      thetaCriticalSets ex42Theta (LatinSquare.order5Rep 1) := by
  refine isThetaCriticalSet_partialOfTripleSet_three
    order5Rep_one_mem_fixedLatinSquares_ex42Theta
    (by rw [LatinSquare.mem_tripleSet_iff]; decide)
    (by rw [LatinSquare.mem_tripleSet_iff]; decide)
    (by rw [LatinSquare.mem_tripleSet_iff]; decide)
    (fun L' hL' h1 h2 h3 ↦ ex42_unique_completion hL' h1 h2 h3) ?_ ?_ ?_
  · exact ⟨ex42AltSquare, ex42AltSquare_mem_fixedLatinSquares, ex42AltSquare_ne_order5Rep_one,
      by rw [LatinSquare.mem_tripleSet_iff]; decide,
      by rw [LatinSquare.mem_tripleSet_iff]; decide⟩
  · refine ⟨ex42WitnessSquare2, ?_, ?_, ?_, ?_⟩
    · rw [ex42Theta_def, mem_fixedLatinSquares_ofPair_one_iff]; decide
    · intro hEq; have := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 3) 1
      exact absurd this (by decide)
    · rw [LatinSquare.mem_tripleSet_iff]; decide
    · rw [LatinSquare.mem_tripleSet_iff]; decide
  · refine ⟨ex42WitnessSquare3, ?_, ?_, ?_, ?_⟩
    · rw [ex42Theta_def, mem_fixedLatinSquares_ofPair_one_iff]; decide
    · intro hEq; have := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 3) 3
      exact absurd this (by decide)
    · rw [LatinSquare.mem_tripleSet_iff]; decide
    · rw [LatinSquare.mem_tripleSet_iff]; decide

/-- The critical set of main shares `{![0, 3, 3], ![3, 1, 4], ![3, 3, 2]}` has size `3`. -/
theorem filledCellCount_ex42MainPartial :
    LatinSquare.filledCellCount
      (partialOfTripleSet ({![0, 3, 3], ![3, 1, 4], ![3, 3, 2]} : Set (Fin 3 → Fin 5))) = 3 :=
  filledCellCount_partialOfTripleSet_three (L := LatinSquare.order5Rep 1)
    (by rw [LatinSquare.mem_tripleSet_iff]; decide)
    (by rw [LatinSquare.mem_tripleSet_iff]; decide)
    (by rw [LatinSquare.mem_tripleSet_iff]; decide)
    (fun h ↦ absurd (congrFun h 0) (by decide))
    (fun h ↦ absurd (congrFun h 0) (by decide))
    (fun h ↦ absurd (congrFun h 1) (by decide))

/-- `ex42AltSquare` agrees with `LatinSquare.order5Rep 1` on all four employee shares
`{1, 2, 3, 4}`. -/
theorem ex42AltSquare_extends_all_employees :
    PartialExtends (coalitionPartial ex42Share {1, 2, 3, 4}) ex42AltSquare := by
  have hC : ex42Share '' ({1, 2, 3, 4} : Set (Fin 5)) ⊆
      (LatinSquare.order5Rep 1).tripleSet := by
    rintro _ ⟨i, _, rfl⟩
    exact ex42Share_mem_tripleSet i
  rw [partialExtends_coalitionPartial_iff hC]
  rintro _ ⟨i, hi, rfl⟩
  rcases hi with rfl | rfl | rfl | rfl <;>
    (rw [LatinSquare.mem_tripleSet_iff]; decide)

/-- Indispensability of the bank director (`0`): even when all four employees `{1, 2, 3, 4}`
pool their shares, they cannot uniquely recover `LatinSquare.order5Rep 1`. -/
theorem not_canRecoverKey_ex42_all_employees :
    ¬ CanRecoverKey ex42Theta (LatinSquare.order5Rep 1) ex42Share {1, 2, 3, 4} := by
  intro hRec
  have hU := isUniquelyThetaCompletableTo_iff.mp (canRecoverKey_iff.mp hRec)
  exact ex42AltSquare_ne_order5Rep_one
    (hU.2 ex42AltSquare ex42AltSquare_mem_fixedLatinSquares ex42AltSquare_extends_all_employees)

/-- No coalition omitting the director (`0 ∉ C`) can recover `LatinSquare.order5Rep 1`. -/
theorem not_canRecoverKey_ex42_of_zero_notMem {C : Set (Fin 5)} (h0 : (0 : Fin 5) ∉ C) :
    ¬ CanRecoverKey ex42Theta (LatinSquare.order5Rep 1) ex42Share C := by
  intro hRec
  have hsub : C ⊆ ({1, 2, 3, 4} : Set (Fin 5)) := by
    rintro ⟨v, hv⟩ hmem
    match v with
    | 0 => exact absurd hmem h0
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr (Or.inl rfl)
    | 3 => exact Or.inr (Or.inr (Or.inl rfl))
    | 4 => exact Or.inr (Or.inr (Or.inr rfl))
    | _ + 5 => omega
  have hAllSub : ex42Share '' ({1, 2, 3, 4} : Set (Fin 5)) ⊆
      (LatinSquare.order5Rep 1).tripleSet := by
    rintro _ ⟨i, _, rfl⟩
    exact ex42Share_mem_tripleSet i
  exact not_canRecoverKey_ex42_all_employees (hRec.mono hsub hAllSub)

/-- Employee `3`'s share is the `ex42Theta`-image of employee `1`'s share, so both span the same
`ex42Theta`-orbit. -/
theorem ex42Theta_smul_share_one : ex42Theta • ex42Share 1 = ex42Share 3 := by
  refine finThree_ext ?_ ?_ ?_ <;>
    (rw [ex42Theta_def, Paratopism.ofPair_smul_triple_apply]; decide)

theorem entryOrbit_ex42Share_three :
    entryOrbit ex42Theta (ex42Share 3) = entryOrbit ex42Theta (ex42Share 1) := by
  rw [← ex42Theta_smul_share_one, entryOrbit_smul_eq]

/-- Employee `4`'s share is the `ex42Theta`-image of employee `2`'s share, so both span the same
`ex42Theta`-orbit. -/
theorem ex42Theta_smul_share_two : ex42Theta • ex42Share 2 = ex42Share 4 := by
  refine finThree_ext ?_ ?_ ?_ <;>
    (rw [ex42Theta_def, Paratopism.ofPair_smul_triple_apply]; decide)

theorem entryOrbit_ex42Share_four :
    entryOrbit ex42Theta (ex42Share 4) = entryOrbit ex42Theta (ex42Share 2) := by
  rw [← ex42Theta_smul_share_two, entryOrbit_smul_eq]

private lemma canRecoverKey_ex42_main :
    CanRecoverKey ex42Theta (LatinSquare.order5Rep 1) ex42Share {0, 1, 2} := by
  have himg : ex42Share '' ({0, 1, 2} : Set (Fin 5)) =
      {![0, 3, 3], ![3, 1, 4], ![3, 3, 2]} := by
    ext e
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, Or.inl rfl, rfl⟩, ⟨1, Or.inr (Or.inl rfl), rfl⟩,
        ⟨2, Or.inr (Or.inr rfl), rfl⟩]
  rw [canRecoverKey_iff, coalitionPartial_def, himg]
  exact (isThetaCriticalSet_iff.mp
    (mem_thetaCriticalSets_iff.mp ex42MainPartial_mem_thetaCriticalSets)).1

/-- Substitutability of employees `1` and `2` by employees `3` and `4`: the director `0` together
with either employee from `{1, 3}` and either employee from `{2, 4}` recovers
`LatinSquare.order5Rep 1`. -/
theorem canRecoverKey_ex42_director_and_substitutes {eA eB : Fin 5}
    (heA : eA ∈ ({1, 3} : Set (Fin 5))) (heB : eB ∈ ({2, 4} : Set (Fin 5))) :
    CanRecoverKey ex42Theta (LatinSquare.order5Rep 1) ex42Share {0, eA, eB} := by
  have hSub : ∀ C : Set (Fin 5), ex42Share '' C ⊆ (LatinSquare.order5Rep 1).tripleSet :=
    fun C _ ⟨i, _, hEq⟩ ↦ hEq ▸ ex42Share_mem_tripleSet i
  have h032 : CanRecoverKey ex42Theta (LatinSquare.order5Rep 1) ex42Share {0, 3, 2} := by
    have hset : (({0, 1, 2} : Set (Fin 5)) \ {1}) ∪ {3} = {0, 3, 2} := by
      ext x; fin_cases x <;> decide
    rw [← hset]
    exact (canRecoverKey_replace_same_orbit order5Rep_one_mem_fixedLatinSquares_ex42Theta
      (hSub _) (by simp) entryOrbit_ex42Share_three).mpr canRecoverKey_ex42_main
  rcases heA with rfl | rfl <;> rcases heB with rfl | rfl
  · exact canRecoverKey_ex42_main
  · have hset : (({0, 1, 2} : Set (Fin 5)) \ {2}) ∪ {4} = {0, 1, 4} := by
      ext x; fin_cases x <;> decide
    rw [← hset]
    exact (canRecoverKey_replace_same_orbit order5Rep_one_mem_fixedLatinSquares_ex42Theta
      (hSub _) (by simp) entryOrbit_ex42Share_four).mpr canRecoverKey_ex42_main
  · exact h032
  · have hset : (({0, 3, 2} : Set (Fin 5)) \ {2}) ∪ {4} = {0, 3, 4} := by
      ext x; fin_cases x <;> decide
    rw [← hset]
    exact (canRecoverKey_replace_same_orbit order5Rep_one_mem_fixedLatinSquares_ex42Theta
      (hSub _) (by simp) entryOrbit_ex42Share_four).mpr h032

/-- The bank director (`0`) is indispensable in every authorized three-person coalition
`{0, eA, eB}` (`eA ∈ {1, 3}`, `eB ∈ {2, 4}`). -/
theorem isIndispensableIn_ex42_director {eA eB : Fin 5}
    (heA : eA ∈ ({1, 3} : Set (Fin 5))) (heB : eB ∈ ({2, 4} : Set (Fin 5))) :
    IsIndispensableIn ex42Theta (LatinSquare.order5Rep 1) ex42Share {0, eA, eB} 0 :=
  isIndispensableIn_iff.mpr ⟨by simp,
    canRecoverKey_ex42_director_and_substitutes heA heB,
    not_canRecoverKey_ex42_of_zero_notMem (by simp)⟩

/-- In the full five-person bank protocol `Set.univ`, the director `0` is indispensable while none
of the four employees `{1, 2, 3, 4}` is indispensable. -/
theorem isIndispensableIn_ex42_univ_iff (i : Fin 5) :
    IsIndispensableIn ex42Theta (LatinSquare.order5Rep 1) ex42Share Set.univ i ↔ i = 0 := by
  have hSub : ex42Share '' (Set.univ : Set (Fin 5)) ⊆ (LatinSquare.order5Rep 1).tripleSet :=
    fun _ ⟨j, _, hEq⟩ ↦ hEq ▸ ex42Share_mem_tripleSet j
  constructor
  · intro hInd
    fin_cases i
    · rfl
    · exact absurd hInd (not_isIndispensableIn_of_same_orbit_mem
        order5Rep_one_mem_fixedLatinSquares_ex42Theta hSub (Set.mem_univ _) (Set.mem_univ 3)
        (by decide) entryOrbit_ex42Share_three)
    · exact absurd hInd (not_isIndispensableIn_of_same_orbit_mem
        order5Rep_one_mem_fixedLatinSquares_ex42Theta hSub (Set.mem_univ _) (Set.mem_univ 4)
        (by decide) entryOrbit_ex42Share_four)
    · exact absurd hInd (not_isIndispensableIn_of_same_orbit_mem
        order5Rep_one_mem_fixedLatinSquares_ex42Theta hSub (Set.mem_univ _) (Set.mem_univ 1)
        (by decide) entryOrbit_ex42Share_three.symm)
    · exact absurd hInd (not_isIndispensableIn_of_same_orbit_mem
        order5Rep_one_mem_fixedLatinSquares_ex42Theta hSub (Set.mem_univ _) (Set.mem_univ 2)
        (by decide) entryOrbit_ex42Share_four.symm)
  · rintro rfl
    have hUnivRec : CanRecoverKey ex42Theta (LatinSquare.order5Rep 1) ex42Share Set.univ :=
      canRecoverKey_ex42_main.mono (Set.subset_univ _) hSub
    exact isIndispensableIn_iff.mpr ⟨Set.mem_univ 0, hUnivRec,
      not_canRecoverKey_ex42_of_zero_notMem (by simp)⟩

end Papers.arxiv_2609_21532
