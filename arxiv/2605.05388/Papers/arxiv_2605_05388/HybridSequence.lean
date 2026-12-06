module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistribIndep

import Mathlib.Probability.Independence.Integration

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Hybrid Coordinates, Exchangeable Pairs, and Independent Pair Processes

Foundational sequence and symmetry infrastructure for
Jnaneshwar Baslingker and Bálint Virág, *The Efron-Stein inequality for identically distributed
pairs* (`arXiv:2605.05388`, `Efron-Stein.tex`).

## Main declarations

* **Hybrid coordinate and interpolation sequence**:
  - `Papers.arxiv_2605_05388.hybridCoord`,
    `Papers.arxiv_2605_05388.hybridCoord_def`,
    `Papers.arxiv_2605_05388.hybridCoord_apply`,
    `Papers.arxiv_2605_05388.hybridCoord_zero`,
    `Papers.arxiv_2605_05388.hybridCoord_last`,
    `Papers.arxiv_2605_05388.hybridCoord_of_lt`,
    `Papers.arxiv_2605_05388.hybridCoord_of_le`,
    `Papers.arxiv_2605_05388.hybridCoord_castSucc_eq_update`,
    `Papers.arxiv_2605_05388.hybridCoord_succ_eq_update`,
    `Papers.arxiv_2605_05388.measurable_hybridCoord`,
    `Papers.arxiv_2605_05388.aemeasurable_hybridCoord`.
  - `Papers.arxiv_2605_05388.hybridInterp`,
    `Papers.arxiv_2605_05388.hybridInterp_def`,
    `Papers.arxiv_2605_05388.hybridInterp_apply`,
    `Papers.arxiv_2605_05388.hybridInterp_zero`,
    `Papers.arxiv_2605_05388.hybridInterp_last`,
    `Papers.arxiv_2605_05388.measurable_hybridInterp`,
    `Papers.arxiv_2605_05388.aemeasurable_hybridInterp`.
* **Exchangeable pairs and independent coordinate pairs**:
  - `Papers.arxiv_2605_05388.IsExchangeablePair`,
    `Papers.arxiv_2605_05388.isExchangeablePair_def`,
    `Papers.arxiv_2605_05388.isExchangeablePair_iff`,
    `Papers.arxiv_2605_05388.IsExchangeablePair.symm`,
    `Papers.arxiv_2605_05388.IsExchangeablePair.identDistrib`,
    `Papers.arxiv_2605_05388.IsExchangeablePair.identDistrib_pair`,
    `Papers.arxiv_2605_05388.IsExchangeablePair.map_eq`,
    `Papers.arxiv_2605_05388.IsExchangeablePair.aemeasurable_fst`,
    `Papers.arxiv_2605_05388.IsExchangeablePair.aemeasurable_snd`,
    `Papers.arxiv_2605_05388.IsExchangeablePair.comp`,
    `Papers.arxiv_2605_05388.isExchangeablePair_self`,
    `Papers.arxiv_2605_05388.isExchangeablePair_of_indepFun_of_identDistrib`.
  - `Papers.arxiv_2605_05388.iIndepFun_pairs_of_sumElim`,
    `Papers.arxiv_2605_05388.iIndepFun_pairs_of_sumElim₀`,
    `Papers.arxiv_2605_05388.iIndepFun_pairs_of_indepFun`,
    `Papers.arxiv_2605_05388.iIndepFun_pairs_of_indepFun₀`,
    `Papers.arxiv_2605_05388.iIndepFun.map_pair_eq_pi`.

## Source correspondence

* `Efron-Stein.tex`:
  - Hybrid interpolation sequence $Z_i = f(X_1,\ldots,X_i,Y_{i+1},\ldots,Y_n)$
    (lines 41, 49, 106, 160): `Papers.arxiv_2605_05388.hybridCoord`,
    `Papers.arxiv_2605_05388.hybridInterp`.
  - Exchangeable pairs $(X_i, Y_i) \stackrel{d}{=} (Y_i, X_i)$ and independent pairs
    (lines 30, 40--53, 90): `Papers.arxiv_2605_05388.IsExchangeablePair`,
    `Papers.arxiv_2605_05388.iIndepFun_pairs_of_sumElim`,
    `Papers.arxiv_2605_05388.iIndepFun_pairs_of_indepFun`,
    `Papers.arxiv_2605_05388.iIndepFun.map_pair_eq_pi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory ProbabilityTheory

/-! ### 1. Hybrid Coordinate & Interpolation Sequence -/

section HybridSequence

/-- The `i`-th hybrid coordinate vector between `X` and `Y`, taking `X j ω` for `j < i` and
`Y j ω` for `i ≤ j`. -/
@[expose, nolint defsWithUnderscore]
def hybridCoord {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) (i : Fin (n + 1)) (ω : Ω) (j : Fin n) : α j :=
  if (j : ℕ) < (i : ℕ) then X j ω else Y j ω

/-- Definitional expansion of `hybridCoord`. -/
theorem hybridCoord_def {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) (i : Fin (n + 1)) (ω : Ω) :
    hybridCoord X Y i ω = fun j : Fin n ↦ if (j : ℕ) < (i : ℕ) then X j ω else Y j ω :=
  rfl

/-- Pointwise evaluation of `hybridCoord`. -/
@[simp, grind =]
theorem hybridCoord_apply {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) (i : Fin (n + 1)) (ω : Ω) (j : Fin n) :
    hybridCoord X Y i ω j = if (j : ℕ) < (i : ℕ) then X j ω else Y j ω :=
  rfl

/-- At stage `0`, the hybrid coordinate vector agrees with `Y` at every coordinate. -/
@[simp]
theorem hybridCoord_zero {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) (ω : Ω) :
    hybridCoord X Y 0 ω = fun j ↦ Y j ω := by
  ext j
  simp

/-- At stage `Fin.last n`, the hybrid coordinate vector agrees with `X` at every coordinate. -/
@[simp]
theorem hybridCoord_last {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) (ω : Ω) :
    hybridCoord X Y (Fin.last n) ω = fun j ↦ X j ω := by
  ext j
  simp

/-- Below the threshold `i`, `hybridCoord X Y i ω j` equals `X j ω`. -/
theorem hybridCoord_of_lt {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) {i : Fin (n + 1)} (ω : Ω) {j : Fin n}
    (hj : (j : ℕ) < (i : ℕ)) :
    hybridCoord X Y i ω j = X j ω := by
  simp [hj]

/-- At or above the threshold `i`, `hybridCoord X Y i ω j` equals `Y j ω`. -/
theorem hybridCoord_of_le {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) {i : Fin (n + 1)} (ω : Ω) {j : Fin n}
    (hj : (i : ℕ) ≤ (j : ℕ)) :
    hybridCoord X Y i ω j = Y j ω := by
  simp [Nat.not_lt.mpr hj]

/-- Advancing backward from `i.succ` to `i.castSucc` updates coordinate `i` to `Y i ω`. -/
theorem hybridCoord_castSucc_eq_update {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) (i : Fin n) (ω : Ω) :
    hybridCoord X Y i.castSucc ω =
      Function.update (hybridCoord X Y i.succ ω) i (Y i ω) := by
  ext j
  by_cases hij : j = i
  · subst hij
    simp
  · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hij
    rw [Function.update_of_ne hij, hybridCoord_apply, hybridCoord_apply,
      Fin.val_castSucc, Fin.val_succ]
    simp only [show ((j : ℕ) < (i : ℕ) + 1) ↔ (j : ℕ) < (i : ℕ) by omega]

/-- Advancing forward from `i.castSucc` to `i.succ` updates coordinate `i` to `X i ω`. -/
theorem hybridCoord_succ_eq_update {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (X Y : ∀ i, Ω → α i) (i : Fin n) (ω : Ω) :
    hybridCoord X Y i.succ ω =
      Function.update (hybridCoord X Y i.castSucc ω) i (X i ω) := by
  ext j
  by_cases hij : j = i
  · subst hij
    simp
  · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hij
    rw [Function.update_of_ne hij, hybridCoord_apply, hybridCoord_apply,
      Fin.val_castSucc, Fin.val_succ]
    simp only [show ((j : ℕ) < (i : ℕ) + 1) ↔ (j : ℕ) < (i : ℕ) by omega]

/-- The `i`-th hybrid interpolation `Z_i = f(X_1, ..., X_i, Y_{i+1}, ..., Y_n)` between `X` and
`Y` along `f`. -/
@[expose, nolint defsWithUnderscore]
def hybridInterp {n : ℕ} {Ω : Type*} {α : Fin n → Type*} {β : Type*}
    (f : (∀ j, α j) → β) (X Y : ∀ i, Ω → α i) (i : Fin (n + 1)) (ω : Ω) : β :=
  f (hybridCoord X Y i ω)

/-- Definitional expansion of `hybridInterp`. -/
theorem hybridInterp_def {n : ℕ} {Ω : Type*} {α : Fin n → Type*} {β : Type*}
    (f : (∀ j, α j) → β) (X Y : ∀ i, Ω → α i) (i : Fin (n + 1)) :
    hybridInterp f X Y i = fun ω ↦ f (hybridCoord X Y i ω) :=
  rfl

/-- Pointwise evaluation of `hybridInterp`. -/
@[simp, grind =]
theorem hybridInterp_apply {n : ℕ} {Ω : Type*} {α : Fin n → Type*} {β : Type*}
    (f : (∀ j, α j) → β) (X Y : ∀ i, Ω → α i) (i : Fin (n + 1)) (ω : Ω) :
    hybridInterp f X Y i ω = f (hybridCoord X Y i ω) :=
  rfl

/-- At stage `0`, `hybridInterp f X Y 0` evaluates `f` on `Y`. -/
@[simp]
theorem hybridInterp_zero {n : ℕ} {Ω : Type*} {α : Fin n → Type*} {β : Type*}
    (f : (∀ j, α j) → β) (X Y : ∀ i, Ω → α i) :
    hybridInterp f X Y 0 = fun ω ↦ f (fun j ↦ Y j ω) := by
  ext ω
  simp

/-- At stage `Fin.last n`, `hybridInterp f X Y (Fin.last n)` evaluates `f` on `X`. -/
@[simp]
theorem hybridInterp_last {n : ℕ} {Ω : Type*} {α : Fin n → Type*} {β : Type*}
    (f : (∀ j, α j) → β) (X Y : ∀ i, Ω → α i) :
    hybridInterp f X Y (Fin.last n) = fun ω ↦ f (fun j ↦ X j ω) := by
  ext ω
  simp

/-- Measurability of the hybrid coordinate map `hybridCoord X Y i`. -/
theorem measurable_hybridCoord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ j, MeasurableSpace (α j)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (i : Fin (n + 1)) : Measurable (hybridCoord X Y i) := by
  rw [measurable_pi_iff]
  intro j
  simp only [hybridCoord_apply]
  split_ifs
  · exact hX j
  · exact hY j

/-- Almost-everywhere measurability of the hybrid coordinate map `hybridCoord X Y i`. -/
theorem aemeasurable_hybridCoord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ j, MeasurableSpace (α j)] {P : Measure Ω}
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (i : Fin (n + 1)) : AEMeasurable (hybridCoord X Y i) P := by
  rw [aemeasurable_pi_iff]
  intro j
  simp only [hybridCoord_apply]
  split_ifs
  · exact hX j
  · exact hY j

/-- Measurability of the hybrid interpolation `hybridInterp f X Y i`. -/
theorem measurable_hybridInterp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ j, MeasurableSpace (α j)]
    {β : Type*} [MeasurableSpace β]
    {f : (∀ j, α j) → β} (hf : Measurable f)
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (i : Fin (n + 1)) : Measurable (hybridInterp f X Y i) :=
  hf.comp (measurable_hybridCoord hX hY i)

/-- Almost-everywhere measurability of the hybrid interpolation `hybridInterp f X Y i`. -/
theorem aemeasurable_hybridInterp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ j, MeasurableSpace (α j)]
    {β : Type*} [MeasurableSpace β] {P : Measure Ω}
    {f : (∀ j, α j) → β} (hf : Measurable f)
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (i : Fin (n + 1)) : AEMeasurable (hybridInterp f X Y i) P :=
  hf.comp_aemeasurable (aemeasurable_hybridCoord hX hY i)

end HybridSequence

/-! ### 2. Exchangeable Pairs & Independent Coordinate Pairs -/

section ExchangeablePairs

/-- A pair `(X, Y)` of random variables on `(Ω, P)` is an **exchangeable pair** if `(X, Y)` and
`(Y, X)` have the same joint distribution under `P`. -/
@[expose, nolint defsWithUnderscore]
def IsExchangeablePair {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X Y : Ω → α) (P : Measure Ω) : Prop :=
  IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (Y ω, X ω)) P P

/-- Definitional expansion of `IsExchangeablePair`. -/
theorem isExchangeablePair_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X Y : Ω → α) (P : Measure Ω) :
    IsExchangeablePair X Y P =
      IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (Y ω, X ω)) P P :=
  rfl

/-- Logical characterization of `IsExchangeablePair`. -/
@[simp, grind =]
theorem isExchangeablePair_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X Y : Ω → α} {P : Measure Ω} :
    IsExchangeablePair X Y P ↔
      IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (Y ω, X ω)) P P :=
  Iff.rfl

/-- Exchangeability of a pair is symmetric. -/
@[symm]
theorem IsExchangeablePair.symm {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X Y : Ω → α} {P : Measure Ω} (h : IsExchangeablePair X Y P) :
    IsExchangeablePair Y X P :=
  IdentDistrib.symm h

/-- Underlying `IdentDistrib` of the swapped pairs `(X, Y)` and `(Y, X)`. -/
theorem IsExchangeablePair.identDistrib_pair {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X Y : Ω → α} {P : Measure Ω} (h : IsExchangeablePair X Y P) :
    IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (Y ω, X ω)) P P :=
  h

/-- The components `X` and `Y` of an exchangeable pair are identically distributed. -/
theorem IsExchangeablePair.identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X Y : Ω → α} {P : Measure Ω} (h : IsExchangeablePair X Y P) :
    IdentDistrib X Y P P :=
  IdentDistrib.comp h measurable_fst

/-- The pushforward law of `(X, Y)` equals the pushforward law of `(Y, X)` for an exchangeable
pair. -/
theorem IsExchangeablePair.map_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X Y : Ω → α} {P : Measure Ω} (h : IsExchangeablePair X Y P) :
    P.map (fun ω ↦ (X ω, Y ω)) = P.map (fun ω ↦ (Y ω, X ω)) :=
  h.identDistrib_pair.map_eq

/-- The first coordinate of an exchangeable pair is almost-everywhere measurable. -/
theorem IsExchangeablePair.aemeasurable_fst {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X Y : Ω → α} {P : Measure Ω} (h : IsExchangeablePair X Y P) :
    AEMeasurable X P :=
  h.identDistrib.aemeasurable_fst

/-- The second coordinate of an exchangeable pair is almost-everywhere measurable. -/
theorem IsExchangeablePair.aemeasurable_snd {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X Y : Ω → α} {P : Measure Ω} (h : IsExchangeablePair X Y P) :
    AEMeasurable Y P :=
  h.identDistrib.aemeasurable_snd

/-- Postcomposition by a measurable map preserves exchangeability of a pair. -/
theorem IsExchangeablePair.comp {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X Y : Ω → α} {P : Measure Ω} (h : IsExchangeablePair X Y P)
    {g : α → β} (hg : Measurable g) :
    IsExchangeablePair (g ∘ X) (g ∘ Y) P :=
  h.identDistrib_pair.comp (hg.prodMap hg)

/-- Any almost-everywhere measurable random variable forms an exchangeable pair with itself. -/
theorem isExchangeablePair_self {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Ω → α} {P : Measure Ω} (hX : AEMeasurable X P) :
    IsExchangeablePair X X P :=
  IdentDistrib.refl (hX.prodMk hX)

/-- Independent and identically distributed random variables on a finite measure space form an
exchangeable pair. -/
theorem isExchangeablePair_of_indepFun_of_identDistrib {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → α}
    (hind : X ⟂ᵢ[P] Y) (hident : IdentDistrib X Y P P) :
    IsExchangeablePair X Y P :=
  hident.prodMk hident.symm hind hind.symm

end ExchangeablePairs

section IndependentPairs

/-- If `Sum.elim X Y` is mutually independent and each coordinate is measurable, then the paired
process `i ↦ (X i, Y i)` is mutually independent. -/
theorem iIndepFun_pairs_of_sumElim {ι Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X Y : ι → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (Sum.elim X Y) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  classical
  let π (i : ι) : Set (Set Ω) :=
    Set.preimage (fun ω ↦ (X i ω, Y i ω)) ''
      Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set α | MeasurableSet t}
  have hpi (i : ι) : IsPiSystem (π i) := isPiSystem_prod.comap _
  have hgen (i : ι) :
      MeasurableSpace.comap (fun ω ↦ (X i ω, Y i ω)) inferInstance =
        MeasurableSpace.generateFrom (π i) := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have hle (i : ι) :
      MeasurableSpace.comap (fun ω ↦ (X i ω, Y i ω)) inferInstance ≤
        (inferInstance : MeasurableSpace Ω) :=
    ((hX i).prodMk (hY i)).comap_le
  refine iIndepSets.iIndep hle π hpi hgen ?_
  intro S f hf
  have hex : ∀ i, ∃ A B : Set α, MeasurableSet A ∧ MeasurableSet B ∧
      (i ∈ S → X i ⁻¹' A ∩ Y i ⁻¹' B = f i) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨_, ⟨A, hA, B, hB, rfl⟩, hpre⟩ := hf i hi
      refine ⟨A, B, hA, hB, fun _ ↦ ?_⟩
      rwa [Set.mk_preimage_prod] at hpre
    · exact ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, fun h ↦ absurd h hi⟩
  choose A B hA hB hAB using hex
  let T : Finset (ι ⊕ ι) := S.image Sum.inl ∪ S.image Sum.inr
  let sets : ι ⊕ ι → Set α :=
    Sum.elim (fun i ↦ if i ∈ S then A i else Set.univ)
      (fun i ↦ if i ∈ S then B i else Set.univ)
  have hsets : ∀ k ∈ T, MeasurableSet (sets k) := by
    rintro (i | i) _
    · by_cases hi : i ∈ S <;> simp [sets, hi, hA i]
    · by_cases hi : i ∈ S <;> simp [sets, hi, hB i]
  have hinter : ⋂ i ∈ S, f i = ⋂ k ∈ T, (Sum.elim X Y k) ⁻¹' sets k := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, T, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hω k hk
      rcases hk with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · have hmem : ω ∈ X i ⁻¹' A i ∩ Y i ⁻¹' B i := by rw [hAB i hi]; exact hω i hi
        simp only [sets, hi, ↓reduceIte, Sum.elim_inl]
        exact hmem.1
      · have hmem : ω ∈ X i ⁻¹' A i ∩ Y i ⁻¹' B i := by rw [hAB i hi]; exact hω i hi
        simp only [sets, hi, ↓reduceIte, Sum.elim_inr]
        exact hmem.2
    · intro hω i hi
      rw [← hAB i hi]
      exact ⟨by simpa [sets, hi] using hω (Sum.inl i) (Or.inl ⟨i, hi, rfl⟩),
        by simpa [sets, hi] using hω (Sum.inr i) (Or.inr ⟨i, hi, rfl⟩)⟩
  have hdisj : Disjoint (S.image Sum.inl) (S.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hpair_meas : ∀ i ∈ S, P (f i) = P (X i ⁻¹' A i) * P (Y i ⁻¹' B i) := by
    intro i hi
    rw [← hAB i hi]
    exact (hind.indepFun Sum.inl_ne_inr).measure_inter_preimage_eq_mul (A i) (B i) (hA i) (hB i)
  simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
  rw [hinter, hind.measure_inter_preimage_eq_mul T hsets]
  rw [Finset.prod_union hdisj, Finset.prod_image (fun i _ j _ h ↦ Sum.inl.inj h),
    Finset.prod_image (fun i _ j _ h ↦ Sum.inr.inj h)]
  simp only [sets, Sum.elim_inl, Sum.elim_inr]
  have hprod_l : ∏ i ∈ S, P (X i ⁻¹' (if i ∈ S then A i else Set.univ)) =
      ∏ i ∈ S, P (X i ⁻¹' A i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  have hprod_r : ∏ i ∈ S, P (Y i ⁻¹' (if i ∈ S then B i else Set.univ)) =
      ∏ i ∈ S, P (Y i ⁻¹' B i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  rw [hprod_l, hprod_r, ← Finset.prod_mul_distrib]
  exact (Finset.prod_congr rfl hpair_meas).symm

/-- Almost-everywhere measurable version of `iIndepFun_pairs_of_sumElim`. -/
theorem iIndepFun_pairs_of_sumElim₀ {ι Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X Y : ι → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun (Sum.elim X Y) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  let X' : ι → Ω → α := fun i ↦ (hX i).mk (X i)
  let Y' : ι → Ω → α := fun i ↦ (hY i).mk (Y i)
  have hind' : iIndepFun (Sum.elim X' Y') P := by
    refine hind.congr ?_
    rintro (i | i)
    · exact (hX i).ae_eq_mk
    · exact (hY i).ae_eq_mk
  have hpairs' := iIndepFun_pairs_of_sumElim (fun i ↦ (hX i).measurable_mk)
    (fun i ↦ (hY i).measurable_mk) hind'
  refine hpairs'.congr fun i ↦ ?_
  filter_upwards [(hX i).ae_eq_mk, (hY i).ae_eq_mk] with ω hωX hωY
  exact Prod.ext hωX.symm hωY.symm

/-- Almost-everywhere measurable version of `iIndepFun_pairs_of_indepFun`: if two families `X`
and `Y` are each mutually independent and the entire vectors `ω ↦ (fun i ↦ X i ω)` and
`ω ↦ (fun i ↦ Y i ω)` are independent, then the coordinate pairs `i ↦ (X i, Y i)` are mutually
independent. -/
theorem iIndepFun_pairs_of_indepFun₀ {ι Ω : Type*} [MeasurableSpace Ω]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {X : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  classical
  let X' : ∀ i, Ω → α i := fun i ↦ (hX i).mk (X i)
  let Y' : ∀ i, Ω → β i := fun i ↦ (hY i).mk (Y i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX i).measurable_mk
  have hY'_meas : ∀ i, Measurable (Y' i) := fun i ↦ (hY i).measurable_mk
  have hX'_ind : iIndepFun X' P := hX_ind.congr fun i ↦ (hX i).ae_eq_mk
  have hY'_ind : iIndepFun Y' P := hY_ind.congr fun i ↦ (hY i).ae_eq_mk
  let π (i : ι) : Set (Set Ω) :=
    Set.preimage (fun ω ↦ (X' i ω, Y' i ω)) ''
      Set.image2 (· ×ˢ ·) {s : Set (α i) | MeasurableSet s} {t : Set (β i) | MeasurableSet t}
  have hpi (i : ι) : IsPiSystem (π i) := isPiSystem_prod.comap _
  have hgen (i : ι) :
      MeasurableSpace.comap (fun ω ↦ (X' i ω, Y' i ω)) inferInstance =
        MeasurableSpace.generateFrom (π i) := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have hle (i : ι) :
      MeasurableSpace.comap (fun ω ↦ (X' i ω, Y' i ω)) inferInstance ≤
        (inferInstance : MeasurableSpace Ω) :=
    ((hX'_meas i).prodMk (hY'_meas i)).comap_le
  have hpairs' : iIndepFun (fun i ω ↦ (X' i ω, Y' i ω)) P := by
    refine iIndepSets.iIndep hle π hpi hgen ?_
    intro S f hf
    have hex : ∀ i, ∃ (A : Set (α i)) (B : Set (β i)), MeasurableSet A ∧ MeasurableSet B ∧
        (i ∈ S → X' i ⁻¹' A ∩ Y' i ⁻¹' B = f i) := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨_, ⟨A, hA, B, hB, rfl⟩, hpre⟩ := hf i hi
        refine ⟨A, B, hA, hB, fun _ ↦ ?_⟩
        rwa [Set.mk_preimage_prod] at hpre
      · exact ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, fun h ↦ absurd h hi⟩
    choose A B hA hB hAB using hex
    let SA : Set (∀ i, α i) := Set.pi (S : Set ι) fun i ↦ A i
    let SB : Set (∀ i, β i) := Set.pi (S : Set ι) fun i ↦ B i
    have hSA : MeasurableSet SA := MeasurableSet.pi S.countable_toSet fun i _ ↦ hA i
    have hSB : MeasurableSet SB := MeasurableSet.pi S.countable_toSet fun i _ ↦ hB i
    have hpre_eq : ⋂ i ∈ S, f i =
        ((fun ω i ↦ X' i ω) ⁻¹' SA) ∩ ((fun ω i ↦ Y' i ω) ⁻¹' SB) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        SA, SB]
      constructor
      · intro hω
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have hmem : ω ∈ X' i ⁻¹' A i ∩ Y' i ⁻¹' B i := by rw [hAB i hi]; exact hω i hi
          exact hmem.1
        · have hmem : ω ∈ X' i ⁻¹' A i ∩ Y' i ⁻¹' B i := by rw [hAB i hi]; exact hω i hi
          exact hmem.2
      · rintro ⟨hωA, hωB⟩ i hi
        rw [← hAB i hi]
        exact ⟨hωA i hi, hωB i hi⟩
    have hpreA : (fun ω i ↦ X' i ω) ⁻¹' SA = ⋂ i ∈ S, X' i ⁻¹' A i := by
      ext ω
      simp [SA]
    have hpreB : (fun ω i ↦ Y' i ω) ⁻¹' SB = ⋂ i ∈ S, Y' i ⁻¹' B i := by
      ext ω
      simp [SB]
    have hSA_ae : ((fun ω i ↦ X' i ω) ⁻¹' SA : Set Ω) =ᵐ[P] ((fun ω i ↦ X i ω) ⁻¹' SA) := by
      filter_upwards [(ae_ball_iff S.countable_toSet).mpr fun i _ ↦ (hX i).ae_eq_mk] with
        ω hω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, SA]
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have hEq : X' i ω = X i ω := (hω i hi).symm
        rw [← hEq]
        exact h i hi
      · have hEq : X' i ω = X i ω := (hω i hi).symm
        rw [hEq]
        exact h i hi
    have hSB_ae : ((fun ω i ↦ Y' i ω) ⁻¹' SB : Set Ω) =ᵐ[P] ((fun ω i ↦ Y i ω) ⁻¹' SB) := by
      filter_upwards [(ae_ball_iff S.countable_toSet).mpr fun i _ ↦ (hY i).ae_eq_mk] with
        ω hω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, SB]
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · have hEq : Y' i ω = Y i ω := (hω i hi).symm
        rw [← hEq]
        exact h i hi
      · have hEq : Y' i ω = Y i ω := (hω i hi).symm
        rw [hEq]
        exact h i hi
    have hpair_meas : ∀ i ∈ S, P (f i) = P (X' i ⁻¹' A i) * P (Y' i ⁻¹' B i) := by
      intro i hi
      rw [← hAB i hi]
      have hind_i : IndepFun (X' i) (Y' i) P :=
        (hXY.comp (measurable_pi_apply i) (measurable_pi_apply i)).congr
          (hX i).ae_eq_mk (hY i).ae_eq_mk
      exact hind_i.measure_inter_preimage_eq_mul (A i) (B i) (hA i) (hB i)
    simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    rw [hpre_eq, measure_congr (hSA_ae.inter hSB_ae),
      hXY.measure_inter_preimage_eq_mul SA SB hSA hSB,
      ← measure_congr hSA_ae, ← measure_congr hSB_ae, hpreA, hpreB,
      hX'_ind.measure_inter_preimage_eq_mul S (fun i _ ↦ hA i),
      hY'_ind.measure_inter_preimage_eq_mul S (fun i _ ↦ hB i),
      ← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl hpair_meas).symm
  refine hpairs'.congr fun i ↦ ?_
  filter_upwards [(hX i).ae_eq_mk, (hY i).ae_eq_mk] with ω hωX hωY
  exact Prod.ext hωX.symm hωY.symm

/-- If two families `X` and `Y` are each mutually independent and the entire vectors
`ω ↦ (fun i ↦ X i ω)` and `ω ↦ (fun i ↦ Y i ω)` are independent, then the coordinate pairs
`i ↦ (X i, Y i)` are mutually independent. -/
theorem iIndepFun_pairs_of_indepFun {ι Ω : Type*} [MeasurableSpace Ω]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {X : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
  iIndepFun_pairs_of_indepFun₀ (fun i ↦ (hX i).aemeasurable) (fun i ↦ (hY i).aemeasurable)
    hX_ind hY_ind hXY

/-- For a finite family of mutually independent pairs `(X i, Y i)`, the joint pushforward law
factors as the product measure `Measure.pi` of the pair marginals. -/
theorem iIndepFun.map_pair_eq_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {X : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) :
    P.map (fun ω i ↦ (X i ω, Y i ω)) = Measure.pi (fun i ↦ P.map (fun ω ↦ (X i ω, Y i ω))) :=
  hind.map_fun_eq_pi_map fun i ↦ (hX i).prodMk (hY i)

end IndependentPairs

end Papers.arxiv_2605_05388
