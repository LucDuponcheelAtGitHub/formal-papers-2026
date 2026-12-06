module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh,
   "Furtherness in finite topological spaces", arXiv:2603.18580,
   https://arxiv.org/abs/2603.18580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18580.Furtherness
public import Mathlib.Topology.Specialization
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Furtherness Preorder, Homotopy, and Product Formulas

This module formalizes Subsections 2.1 and 2.2 (lines 410–555) of
Akhilesh Badra and Hemant Kumar Singh, *"Furtherness in finite topological spaces"*,
`arXiv:2603.18580`.

On a finite topological space $X$, the relation $x \le y \iff \Psi(y, x) = 0$ coincides with the
specialization preorder $x \rightsquigarrow y$ (`Specialization.toEquiv x ≤`
`Specialization.toEquiv y` corresponds to $\Psi(x, y) = 0$, i.e. $y \rightsquigarrow x$). This
characterizes continuous maps, homotopic maps, contractibility, the $T_0$ separation quotient
$X / {\sim}$, beat points, minimal finite spaces, furtherness-preserving maps, and closed-form
formulas for furtherness on binary and arbitrary finite products.

## Main declarations

- `Papers.arxiv_2603_18580.specializes_iff_furthernessNat_eq_zero`,
  `Papers.arxiv_2603_18580.specializes_iff_furtherness_eq_zero`,
  `Papers.arxiv_2603_18580.specialization_toEquiv_le_iff_furthernessNat_eq_zero`,
  `Papers.arxiv_2603_18580.specialization_toEquiv_le_iff_furtherness_eq_zero`: characterization
  of the specialization preorder via vanishing furtherness.
- `Papers.arxiv_2603_18580.continuous_iff_furtherness_eq_zero`,
  `Papers.arxiv_2603_18580.homotopic_of_furtherness_eq_zero`,
  `Papers.arxiv_2603_18580.contractibleSpace_of_exists_furtherness_eq_zero`: furtherness
  criteria for continuity, homotopy, and contractibility.
- `Papers.arxiv_2603_18580.inseparable_iff_furtherness_eq_zero`,
  `Papers.arxiv_2603_18580.t0Space_separationQuotient`,
  `Papers.arxiv_2603_18580.separationQuotientHomotopyEquiv`,
  `Papers.arxiv_2603_18580.separationQuotient_homotopyEquiv`,
  `Papers.arxiv_2603_18580.furthernessNat_separationQuotient`,
  `Papers.arxiv_2603_18580.furtherness_separationQuotient`,
  `Papers.arxiv_2603_18580.furthernessNat_eq_ncard_sdiff_separationQuotient`: properties of
  the separation quotient $X / {\sim}$, its homotopy equivalence with $X$, preservation of
  furtherness, and minimal open set cardinality formula.
- `Papers.arxiv_2603_18580.IsDownBeatPoint`,
  `Papers.arxiv_2603_18580.IsUpBeatPoint`,
  `Papers.arxiv_2603_18580.IsMinimalFiniteSpace`,
  `Papers.arxiv_2603_18580.isDownBeatPoint_iff_furtherness`,
  `Papers.arxiv_2603_18580.isUpBeatPoint_iff_furtherness`,
  `Papers.arxiv_2603_18580.continuousMap_eq_id_of_isMinimalFiniteSpace`: beat points,
  minimal finite spaces, repaired furtherness characterizations, and the rigidity proposition
  for minimal finite spaces.
- `Papers.arxiv_2603_18580.IsFurthernessPreserving`,
  `Papers.arxiv_2603_18580.IsFurthernessPreserving.continuous`,
  `Papers.arxiv_2603_18580.isFurthernessPreserving_of_indiscrete`,
  `Papers.arxiv_2603_18580.isFurthernessPreserving_of_discrete_injective`,
  `Papers.arxiv_2603_18580.Homeomorph.isFurthernessPreserving`: furtherness-preserving maps.
- `Papers.arxiv_2603_18580.furthernessNat_prod_of_t0`,
  `Papers.arxiv_2603_18580.furtherness_prod_of_t0`,
  `Papers.arxiv_2603_18580.Sierpinski`,
  `Papers.arxiv_2603_18580.furthernessNat_sierpinski_prod`,
  `Papers.arxiv_2603_18580.separationQuotientProdHomeomorph`,
  `Papers.arxiv_2603_18580.furthernessNat_prod`,
  `Papers.arxiv_2603_18580.furtherness_prod`,
  `Papers.arxiv_2603_18580.separationQuotientPiHomeomorph`,
  `Papers.arxiv_2603_18580.furthernessNat_pi`,
  `Papers.arxiv_2603_18580.furtherness_pi`: furtherness formulas on binary and finite indexed
  product spaces and the Sierpiński product benchmark.

## Source correspondence

- `Paper_2.2.tex` (`arXiv:2603.18580`, Section 2, Subsections
  2.1–2.2, lines 410–555):
  - Subsection 2.1 preorder (lines 410–433): `specializes_iff_furthernessNat_eq_zero`,
    `specialization_toEquiv_le_iff_furthernessNat_eq_zero`, `furthernessNat_eq_zero_refl`,
    `furthernessNat_eq_zero_trans`, `furthernessNat_eq_zero_antisymm`.
  - Proposition 2.18 (line 436): `continuous_iff_furtherness_eq_zero`.
  - Proposition 2.19 (line 446): `homotopic_of_furtherness_eq_zero`.
  - Proposition 2.20 (line 450): `contractibleSpace_of_exists_furtherness_eq_zero`.
  - Proposition 2.21 (line 454): `inseparable_iff_furtherness_eq_zero`,
    `t0Space_separationQuotient`, `separationQuotientHomotopyEquiv`,
    `separationQuotient_homotopyEquiv`.
  - Theorem 2.22 (line 463): `furthernessNat_separationQuotient`,
    `furtherness_separationQuotient`.
  - Corollary 2.23 (line 474): `furthernessNat_eq_ncard_sdiff_separationQuotient`,
    `furtherness_eq_ncard_sdiff_separationQuotient`.
  - Remark 2.24 (lines 484–489): `IsDownBeatPoint`, `IsUpBeatPoint`, `IsMinimalFiniteSpace`,
    `isDownBeatPoint_iff_furtherness`, `isUpBeatPoint_iff_furtherness`.
  - Proposition 2.25 (line 492): `continuousMap_eq_id_of_isMinimalFiniteSpace`.
  - Subsection 2.2 definition & permanence (lines 504–508): `IsFurthernessPreserving`,
    `IsFurthernessPreserving.continuous`, `isFurthernessPreserving_of_indiscrete`,
    `isFurthernessPreserving_of_discrete_injective`, `Homeomorph.isFurthernessPreserving`.
  - Theorem 2.27 (line 514): `furthernessNat_prod_of_t0`, `furtherness_prod_of_t0`.
  - Example 2.28 (line 522): `Sierpinski`, `Sierpinski.furthernessNat_zero_one`,
    `furthernessNat_sierpinski_prod`.
  - Product separation quotient homeomorphism (line 529): `separationQuotientProdHomeomorph`.
  - Theorem 2.29 (line 537): `furthernessNat_prod`, `furtherness_prod`.
  - Indexed product homeomorphism & Corollary 2.30 (lines 549–554):
    `separationQuotientPiHomeomorph`, `furthernessNat_pi`, `furtherness_pi`.

## Formalization Notes

- Remark 2.24 (`Paper_2.2.tex`, lines 484–489) omits the
  distinctness conditions $y \ne x$ and $z \notin \{x, y\}$ when characterizing down and up beat
  points via furtherness: taking $z = x$ makes $\Psi(x, z) = 0$ and $\Psi(z, y) = 0$ hold
  whenever $\Psi(x, y) = 0$, so the literal condition holds for no point of any finite space
  (falsifying the rigidity proposition on `Sierpinski`, witnessed by
  `not_exists_literal_downBeat_sierpinski`), and even with $z \notin \{x, y\}$ inserted,
  allowing $y = x$ makes every point of discrete `Bool` satisfy the condition
  (`existsUnique_literal_downBeat_bool`). Requiring $y \ne x$ and $z \ne x \land z \ne y$ repairs
  Remark 2.24 in `isDownBeatPoint_iff_furtherness` and `isUpBeatPoint_iff_furtherness`.
-/

public section

open Set Filter Topology
open scoped ContinuousMap

namespace Papers.arxiv_2603_18580

/-! ### Furtherness Preorder Characterization -/

section PreorderCharacterization

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- In a finite topological space, `x ⤳ y` holds if and only if `furthernessNat y x = 0`. -/
theorem specializes_iff_furthernessNat_eq_zero {x y : X} :
    x ⤳ y ↔ furthernessNat y x = 0 := by
  rw [← mem_nhdsKer_singleton, mem_nhdsKer_singleton_iff_furthernessNat_eq_zero]

/-- In a finite topological space, `x ⤳ y` holds if and only if `furtherness y x = 0`. -/
theorem specializes_iff_furtherness_eq_zero {x y : X} :
    x ⤳ y ↔ furtherness y x = 0 := by
  rw [specializes_iff_furthernessNat_eq_zero, furtherness_eq_zero_iff]

/-- In `Specialization X`, `Specialization.toEquiv x ≤ Specialization.toEquiv y` holds if and
only if `furthernessNat x y = 0` (i.e., `y ⤳ x`). -/
theorem specialization_toEquiv_le_iff_furthernessNat_eq_zero {x y : X} :
    Specialization.toEquiv x ≤ Specialization.toEquiv y ↔ furthernessNat x y = 0 := by
  rw [Specialization.toEquiv_le_toEquiv, specializes_iff_furthernessNat_eq_zero]

/-- In `Specialization X`, `Specialization.toEquiv x ≤ Specialization.toEquiv y` holds if and
only if `furtherness x y = 0`. -/
theorem specialization_toEquiv_le_iff_furtherness_eq_zero {x y : X} :
    Specialization.toEquiv x ≤ Specialization.toEquiv y ↔ furtherness x y = 0 := by
  rw [specialization_toEquiv_le_iff_furthernessNat_eq_zero, furtherness_eq_zero_iff]

/-- Reflexivity of the furtherness preorder: `furthernessNat x x = 0`. -/
theorem furthernessNat_eq_zero_refl (x : X) : furthernessNat x x = 0 :=
  furthernessNat_self x

/-- Transitivity of the furtherness preorder: `furthernessNat y x = 0` and
`furthernessNat z y = 0` imply `furthernessNat z x = 0`. -/
theorem furthernessNat_eq_zero_trans {x y z : X} (hxy : furthernessNat y x = 0)
    (hyz : furthernessNat z y = 0) : furthernessNat z x = 0 :=
  specializes_iff_furthernessNat_eq_zero.mp
    ((specializes_iff_furthernessNat_eq_zero.mpr hxy).trans
      (specializes_iff_furthernessNat_eq_zero.mpr hyz))

/-- Antisymmetry of the furtherness preorder on finite $T_0$ spaces. -/
theorem furthernessNat_eq_zero_antisymm [T0Space X] {x y : X}
    (hxy : furthernessNat y x = 0) (hyx : furthernessNat x y = 0) : x = y :=
  eq_of_furthernessNat_eq_zero hyx hxy

end PreorderCharacterization

/-! ### Continuity, Homotopy, and Contractibility -/

section ContinuityAndHomotopy

/-- A map between finite topological spaces is continuous iff it preserves zero `furthernessNat`.
-/
theorem continuous_iff_furthernessNat_eq_zero {X Y : Type*} [TopologicalSpace X] [Finite X]
    [TopologicalSpace Y] [Finite Y] (f : X → Y) :
    Continuous f ↔ ∀ x y : X, furthernessNat x y = 0 → furthernessNat (f x) (f y) = 0 := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf ↦ continuous_def.mpr fun U hU ↦ ?_⟩
  · rw [← specializes_iff_furthernessNat_eq_zero] at hxy ⊢
    exact hxy.map hf
  · rw [isOpen_iff_forall_specializes]
    intro x y hxy hy
    have hfx : f x ⤳ f y :=
      specializes_iff_furthernessNat_eq_zero.mpr
        (hf y x (specializes_iff_furthernessNat_eq_zero.mp hxy))
    exact hfx.mem_open hU hy

/-- A map between finite topological spaces is continuous iff it preserves zero `furtherness`. -/
theorem continuous_iff_furtherness_eq_zero {X Y : Type*} [TopologicalSpace X] [Finite X]
    [TopologicalSpace Y] [Finite Y] (f : X → Y) :
    Continuous f ↔ ∀ x y : X, furtherness x y = 0 → furtherness (f x) (f y) = 0 := by
  simp only [furtherness_eq_zero_iff]
  exact continuous_iff_furthernessNat_eq_zero f

/-- Two continuous maps into a finite space with `furthernessNat (f x) (g x) = 0` for all `x` are
homotopic. -/
theorem homotopic_of_furthernessNat_eq_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite Y] (f g : C(X, Y)) (h : ∀ x : X, furthernessNat (f x) (g x) = 0) :
    f.Homotopic g := by
  classical
  let s : Set (unitInterval × X) := Prod.fst ⁻¹' ({(0 : unitInterval)}ᶜ)
  have hs : IsOpen s := isOpen_compl_singleton.preimage continuous_fst
  have hspec : ∀ p : unitInterval × X, g p.2 ⤳ f p.2 := fun p ↦
    specializes_iff_furthernessNat_eq_zero.mpr (h p.2)
  have hcont : Continuous (s.piecewise (fun p : unitInterval × X ↦ g p.2)
      (fun p : unitInterval × X ↦ f p.2)) :=
    hs.continuous_piecewise_of_specializes
      (g.continuous.comp continuous_snd) (f.continuous.comp continuous_snd) hspec
  refine ⟨⟨⟨s.piecewise (fun p : unitInterval × X ↦ g p.2) (fun p : unitInterval × X ↦ f p.2),
    hcont⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · dsimp only
    exact Set.piecewise_eq_of_notMem s _ _ (by simp [s])
  · dsimp only
    exact Set.piecewise_eq_of_mem s _ _ (by simp [s])

/-- Two continuous maps into a finite space with `furtherness (f x) (g x) = 0` for all `x` are
homotopic. -/
theorem homotopic_of_furtherness_eq_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite Y] (f g : C(X, Y)) (h : ∀ x : X, furtherness (f x) (g x) = 0) :
    f.Homotopic g :=
  homotopic_of_furthernessNat_eq_zero f g fun x ↦ furtherness_eq_zero_iff.mp (h x)

/-- A finite topological space admitting a point `x` with `furthernessNat x y = 0` for all `y` or
`furthernessNat y x = 0` for all `y` is contractible. -/
theorem contractibleSpace_of_exists_furthernessNat_eq_zero {X : Type*} [TopologicalSpace X]
    [Finite X] (h : ∃ x : X, (∀ y : X, furthernessNat x y = 0) ∨
      (∀ y : X, furthernessNat y x = 0)) :
    ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x, hx | hx⟩ := h
  · refine ⟨x, (homotopic_of_furthernessNat_eq_zero (ContinuousMap.const X x)
      (ContinuousMap.id X) hx).symm⟩
  · exact ⟨x, homotopic_of_furthernessNat_eq_zero (ContinuousMap.id X)
      (ContinuousMap.const X x) hx⟩

/-- A finite topological space admitting a point `x` with `furtherness x y = 0` for all `y` or
`furtherness y x = 0` for all `y` is contractible. -/
theorem contractibleSpace_of_exists_furtherness_eq_zero {X : Type*} [TopologicalSpace X] [Finite X]
    (h : ∃ x : X, (∀ y : X, furtherness x y = 0) ∨ (∀ y : X, furtherness y x = 0)) :
    ContractibleSpace X := by
  simp only [furtherness_eq_zero_iff] at h
  exact contractibleSpace_of_exists_furthernessNat_eq_zero h

end ContinuityAndHomotopy

/-! ### Separation Quotient, Homotopy Equivalence, and Quotient Furtherness -/

section SeparationQuotientTheory

/-- Two points in a finite topological space are inseparable iff their mutual `furthernessNat`
vanishes. -/
theorem inseparable_iff_furthernessNat_eq_zero {X : Type*} [TopologicalSpace X] [Finite X]
    {x y : X} : Inseparable x y ↔ furthernessNat x y = 0 ∧ furthernessNat y x = 0 := by
  rw [inseparable_iff_specializes_and, specializes_iff_furthernessNat_eq_zero,
    specializes_iff_furthernessNat_eq_zero, and_comm]

/-- Two points in a finite topological space are inseparable iff their mutual `furtherness`
vanishes. -/
theorem inseparable_iff_furtherness_eq_zero {X : Type*} [TopologicalSpace X] [Finite X]
    {x y : X} : Inseparable x y ↔ furtherness x y = 0 ∧ furtherness y x = 0 := by
  simp only [furtherness_eq_zero_iff]
  exact inseparable_iff_furthernessNat_eq_zero

/-- The separation quotient `SeparationQuotient X` of any topological space is $T_0$. -/
theorem t0Space_separationQuotient (X : Type*) [TopologicalSpace X] :
    T0Space (SeparationQuotient X) :=
  SeparationQuotient.instT0Space

/-- Any chosen section `Quotient.out : SeparationQuotient X → X` is continuous. -/
theorem continuous_separationQuotient_out (X : Type*) [TopologicalSpace X] :
    Continuous (Quotient.out : SeparationQuotient X → X) := by
  rw [SeparationQuotient.isInducing_mk.continuous_iff]
  have hcomp : SeparationQuotient.mk ∘ (Quotient.out : SeparationQuotient X → X) = id := by
    ext q
    exact Quotient.out_eq' q
  rw [hcomp]
  exact continuous_id

/-- The canonical homotopy equivalence between a topological space `X` and its separation
quotient `SeparationQuotient X` whose forward map is `SeparationQuotient.mk`. -/
@[expose] noncomputable def separationQuotientHomotopyEquiv (X : Type*) [TopologicalSpace X] :
    X ≃ₕ SeparationQuotient X where
  toFun := ⟨SeparationQuotient.mk, SeparationQuotient.continuous_mk⟩
  invFun := ⟨Quotient.out, continuous_separationQuotient_out X⟩
  left_inv := by
    classical
    let f : C(X, X) := ContinuousMap.comp
      ⟨Quotient.out, continuous_separationQuotient_out X⟩
      ⟨SeparationQuotient.mk, SeparationQuotient.continuous_mk⟩
    let s : Set (unitInterval × X) := Prod.fst ⁻¹' ({(0 : unitInterval)}ᶜ)
    have hs : IsOpen s := isOpen_compl_singleton.preimage continuous_fst
    have hspec : ∀ p : unitInterval × X, p.2 ⤳ f p.2 := fun p ↦ by
      have hinsep : Inseparable (Quotient.out (SeparationQuotient.mk p.2)) p.2 :=
        SeparationQuotient.mk_eq_mk.mp (Quotient.out_eq' (SeparationQuotient.mk p.2))
      exact hinsep.symm.specializes
    have hcont : Continuous (s.piecewise (fun p : unitInterval × X ↦ p.2)
        (fun p : unitInterval × X ↦ f p.2)) :=
      hs.continuous_piecewise_of_specializes continuous_snd (f.continuous.comp continuous_snd)
        hspec
    refine ⟨⟨⟨s.piecewise (fun p : unitInterval × X ↦ p.2) (fun p : unitInterval × X ↦ f p.2),
      hcont⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
    · dsimp only
      exact Set.piecewise_eq_of_notMem s _ _ (by simp [s])
    · dsimp only
      exact Set.piecewise_eq_of_mem s _ _ (by simp [s])
  right_inv := by
    have hEq : (⟨SeparationQuotient.mk, SeparationQuotient.continuous_mk⟩ :
        C(X, SeparationQuotient X)).comp ⟨Quotient.out, continuous_separationQuotient_out X⟩ =
        ContinuousMap.id (SeparationQuotient X) := by
      ext q
      exact Quotient.out_eq' q
    rw [hEq]

/-- Applying `separationQuotientHomotopyEquiv X` agrees with `SeparationQuotient.mk`. -/
@[simp]
theorem coe_separationQuotientHomotopyEquiv (X : Type*) [TopologicalSpace X] :
    (separationQuotientHomotopyEquiv X : X → SeparationQuotient X) = SeparationQuotient.mk :=
  rfl

/-- The forward continuous map of `separationQuotientHomotopyEquiv X` is
`SeparationQuotient.mk`. -/
@[simp]
theorem separationQuotientHomotopyEquiv_toFun (X : Type*) [TopologicalSpace X] :
    (separationQuotientHomotopyEquiv X).toFun =
      ⟨SeparationQuotient.mk, SeparationQuotient.continuous_mk⟩ :=
  rfl

/-- The quotient map `SeparationQuotient.mk : X → SeparationQuotient X` is a homotopy
equivalence. -/
theorem separationQuotient_homotopyEquiv (X : Type*) [TopologicalSpace X] :
    ∃ e : X ≃ₕ SeparationQuotient X,
      e.toFun = ⟨SeparationQuotient.mk, SeparationQuotient.continuous_mk⟩ :=
  ⟨separationQuotientHomotopyEquiv X, rfl⟩

private lemma nhdsKer_singleton_preimage_mk {X : Type*} [TopologicalSpace X] (x : X) :
    SeparationQuotient.mk ⁻¹' nhdsKer {SeparationQuotient.mk x} = nhdsKer {x} := by
  ext y
  simp only [Set.mem_preimage, mem_nhdsKer_singleton]
  exact SeparationQuotient.isInducing_mk.specializes_iff

private lemma nhdsKer_singleton_image_mk {X : Type*} [TopologicalSpace X] (x : X) :
    SeparationQuotient.mk '' nhdsKer {x} = nhdsKer {SeparationQuotient.mk x} := by
  rw [← nhdsKer_singleton_preimage_mk x]
  exact SeparationQuotient.surjective_mk.image_preimage _

private def NestedOpenSeq.mapSeparationQuotient {X : Type*} [TopologicalSpace X] {x : X}
    (seq : NestedOpenSeq X x) :
    NestedOpenSeq (SeparationQuotient X) (SeparationQuotient.mk x) where
  len := seq.len
  sets j := SeparationQuotient.mk '' seq.sets j
  isOpen j := SeparationQuotient.isOpenMap_mk _ (seq.isOpen j)
  zero_eq := by rw [seq.zero_eq, nhdsKer_singleton_image_mk]
  last_eq := by rw [seq.last_eq, Set.image_univ, SeparationQuotient.range_mk]
  ssubset j := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.image_mono (seq.ssubset j).subset, fun hEq ↦ ?_⟩
    have hpre := congrArg (SeparationQuotient.mk ⁻¹' ·) hEq
    rw [SeparationQuotient.preimage_image_mk_open (seq.isOpen j.castSucc),
      SeparationQuotient.preimage_image_mk_open (seq.isOpen j.succ)] at hpre
    exact (seq.ssubset j).ne hpre
  isCover j V hV h1 h2 := by
    have hV_pre : IsOpen (SeparationQuotient.mk ⁻¹' V) :=
      hV.preimage SeparationQuotient.continuous_mk
    have h1' : seq.sets j.castSucc ⊆ SeparationQuotient.mk ⁻¹' V := by
      rw [← SeparationQuotient.preimage_image_mk_open (seq.isOpen j.castSucc)]
      exact Set.preimage_mono h1
    have h2' : SeparationQuotient.mk ⁻¹' V ⊆ seq.sets j.succ := by
      rw [← SeparationQuotient.preimage_image_mk_open (seq.isOpen j.succ)]
      exact Set.preimage_mono h2
    rcases seq.isCover j _ hV_pre h1' h2' with hEq | hEq
    · left
      have him := congrArg (SeparationQuotient.mk '' ·) hEq
      rwa [SeparationQuotient.surjective_mk.image_preimage] at him
    · right
      have him := congrArg (SeparationQuotient.mk '' ·) hEq
      rwa [SeparationQuotient.surjective_mk.image_preimage] at him

private def NestedOpenSeq.comapSeparationQuotient {X : Type*} [TopologicalSpace X] {x : X}
    (seq : NestedOpenSeq (SeparationQuotient X) (SeparationQuotient.mk x)) :
    NestedOpenSeq X x where
  len := seq.len
  sets j := SeparationQuotient.mk ⁻¹' seq.sets j
  isOpen j := (seq.isOpen j).preimage SeparationQuotient.continuous_mk
  zero_eq := by rw [seq.zero_eq, nhdsKer_singleton_preimage_mk]
  last_eq := by rw [seq.last_eq, Set.preimage_univ]
  ssubset j := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.preimage_mono (seq.ssubset j).subset, fun hEq ↦ ?_⟩
    have him := congrArg (SeparationQuotient.mk '' ·) hEq
    rw [SeparationQuotient.surjective_mk.image_preimage,
      SeparationQuotient.surjective_mk.image_preimage] at him
    exact (seq.ssubset j).ne him
  isCover j W hW h1 h2 := by
    have hW_im : IsOpen (SeparationQuotient.mk '' W) := SeparationQuotient.isOpenMap_mk W hW
    have h1' : seq.sets j.castSucc ⊆ SeparationQuotient.mk '' W := by
      rw [← SeparationQuotient.surjective_mk.image_preimage (seq.sets j.castSucc)]
      exact Set.image_mono h1
    have h2' : SeparationQuotient.mk '' W ⊆ seq.sets j.succ := by
      rw [← SeparationQuotient.surjective_mk.image_preimage (seq.sets j.succ)]
      exact Set.image_mono h2
    rcases seq.isCover j _ hW_im h1' h2' with hEq | hEq
    · left
      have hpre := congrArg (SeparationQuotient.mk ⁻¹' ·) hEq
      rwa [SeparationQuotient.preimage_image_mk_open hW] at hpre
    · right
      have hpre := congrArg (SeparationQuotient.mk ⁻¹' ·) hEq
      rwa [SeparationQuotient.preimage_image_mk_open hW] at hpre

/-- Passing to the separation quotient preserves `furthernessNat`:
`furthernessNat (SeparationQuotient.mk x) (SeparationQuotient.mk y) = furthernessNat x y`. -/
theorem furthernessNat_separationQuotient {X : Type*} [TopologicalSpace X] (x y : X) :
    furthernessNat (SeparationQuotient.mk x) (SeparationQuotient.mk y) = furthernessNat x y := by
  simp only [furthernessNat_def]
  congr 1
  ext k
  constructor
  · rintro ⟨seq, hk, hy⟩
    exact ⟨seq.comapSeparationQuotient, hk, hy⟩
  · rintro ⟨seq, hk, hy⟩
    refine ⟨seq.mapSeparationQuotient, hk, ?_⟩
    exact Set.mem_image_of_mem _ hy

/-- Passing to the separation quotient preserves `furtherness`:
`furtherness (SeparationQuotient.mk x) (SeparationQuotient.mk y) = furtherness x y`. -/
theorem furtherness_separationQuotient {X : Type*} [TopologicalSpace X] (x y : X) :
    furtherness (SeparationQuotient.mk x) (SeparationQuotient.mk y) = furtherness x y := by
  simp only [furtherness_def, furthernessNat_separationQuotient]

/-- In any finite topological space, `furthernessNat x y` equals the cardinality of
`nhdsKer {SeparationQuotient.mk y} \ nhdsKer {SeparationQuotient.mk x}` in `SeparationQuotient X`.
-/
theorem furthernessNat_eq_ncard_sdiff_separationQuotient {X : Type*} [TopologicalSpace X]
    [Finite X] (x y : X) :
    furthernessNat x y =
      (nhdsKer {SeparationQuotient.mk y} \ nhdsKer {SeparationQuotient.mk x}).ncard := by
  have : Finite (SeparationQuotient X) :=
    Finite.of_surjective _ SeparationQuotient.surjective_mk
  rw [← furthernessNat_separationQuotient x y]
  exact furthernessNat_eq_ncard_sdiff_of_t0 (SeparationQuotient.mk x) (SeparationQuotient.mk y)

/-- In any finite topological space, `furtherness x y` equals the real cardinality of
`nhdsKer {SeparationQuotient.mk y} \ nhdsKer {SeparationQuotient.mk x}` in `SeparationQuotient X`.
-/
theorem furtherness_eq_ncard_sdiff_separationQuotient {X : Type*} [TopologicalSpace X]
    [Finite X] (x y : X) :
    furtherness x y =
      ((nhdsKer {SeparationQuotient.mk y} \ nhdsKer {SeparationQuotient.mk x}).ncard : ℝ) := by
  rw [furtherness_def, furthernessNat_eq_ncard_sdiff_separationQuotient]

end SeparationQuotientTheory

/-! ### Beat Points and Minimal Finite Spaces -/

section BeatPointsAndMinimal

/-- A point `x` in a topological space `X` is a down beat point if `{y : X | y ≠ x ∧ y ⤳ x}`
has a maximum with respect to the specialization order. -/
@[expose] def IsDownBeatPoint {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ m : X, (m ≠ x ∧ m ⤳ x) ∧ ∀ y : X, y ≠ x → y ⤳ x → y ⤳ m

/-- Definitional unfolding of `IsDownBeatPoint`. -/
lemma isDownBeatPoint_def {X : Type*} [TopologicalSpace X] (x : X) :
    IsDownBeatPoint x = ∃ m : X, (m ≠ x ∧ m ⤳ x) ∧ ∀ y : X, y ≠ x → y ⤳ x → y ⤳ m :=
  rfl

/-- Characterization of `IsDownBeatPoint`. -/
lemma isDownBeatPoint_iff {X : Type*} [TopologicalSpace X] {x : X} :
    IsDownBeatPoint x ↔ ∃ m : X, (m ≠ x ∧ m ⤳ x) ∧ ∀ y : X, y ≠ x → y ⤳ x → y ⤳ m :=
  Iff.rfl

/-- A point `x` in a topological space `X` is an up beat point if `{y : X | y ≠ x ∧ x ⤳ y}`
has a minimum with respect to the specialization order. -/
@[expose] def IsUpBeatPoint {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ m : X, (m ≠ x ∧ x ⤳ m) ∧ ∀ y : X, y ≠ x → x ⤳ y → m ⤳ y

/-- Definitional unfolding of `IsUpBeatPoint`. -/
lemma isUpBeatPoint_def {X : Type*} [TopologicalSpace X] (x : X) :
    IsUpBeatPoint x = ∃ m : X, (m ≠ x ∧ x ⤳ m) ∧ ∀ y : X, y ≠ x → x ⤳ y → m ⤳ y :=
  rfl

/-- Characterization of `IsUpBeatPoint`. -/
lemma isUpBeatPoint_iff {X : Type*} [TopologicalSpace X] {x : X} :
    IsUpBeatPoint x ↔ ∃ m : X, (m ≠ x ∧ x ⤳ m) ∧ ∀ y : X, y ≠ x → x ⤳ y → m ⤳ y :=
  Iff.rfl

/-- A topological space `X` is a minimal finite space if it is finite, $T_0$, and has neither down
beat points nor up beat points. -/
@[expose] def IsMinimalFiniteSpace (X : Type*) [TopologicalSpace X] : Prop :=
  Finite X ∧ T0Space X ∧ ∀ x : X, ¬ IsDownBeatPoint x ∧ ¬ IsUpBeatPoint x

/-- Definitional unfolding of `IsMinimalFiniteSpace`. -/
lemma isMinimalFiniteSpace_def (X : Type*) [TopologicalSpace X] :
    IsMinimalFiniteSpace X =
      (Finite X ∧ T0Space X ∧ ∀ x : X, ¬ IsDownBeatPoint x ∧ ¬ IsUpBeatPoint x) :=
  rfl

/-- Characterization of `IsMinimalFiniteSpace`. -/
lemma isMinimalFiniteSpace_iff (X : Type*) [TopologicalSpace X] :
    IsMinimalFiniteSpace X ↔
      Finite X ∧ T0Space X ∧ ∀ x : X, ¬ IsDownBeatPoint x ∧ ¬ IsUpBeatPoint x :=
  Iff.rfl

/-- A minimal finite space is finite. -/
lemma IsMinimalFiniteSpace.finite {X : Type*} [TopologicalSpace X]
    (hX : IsMinimalFiniteSpace X) : Finite X :=
  hX.1

/-- A minimal finite space is $T_0$. -/
lemma IsMinimalFiniteSpace.t0Space {X : Type*} [TopologicalSpace X]
    (hX : IsMinimalFiniteSpace X) : T0Space X :=
  hX.2.1

/-- No point of a minimal finite space is a down beat point. -/
lemma IsMinimalFiniteSpace.not_isDownBeatPoint {X : Type*} [TopologicalSpace X]
    (hX : IsMinimalFiniteSpace X) (x : X) : ¬ IsDownBeatPoint x :=
  (hX.2.2 x).1

/-- No point of a minimal finite space is an up beat point. -/
lemma IsMinimalFiniteSpace.not_isUpBeatPoint {X : Type*} [TopologicalSpace X]
    (hX : IsMinimalFiniteSpace X) (x : X) : ¬ IsUpBeatPoint x :=
  (hX.2.2 x).2

/-- In a finite $T_0$ space, `x` is a down beat point iff `nhdsKer {x} \ {x} = nhdsKer {m}` for
some `m ≠ x`. -/
theorem isDownBeatPoint_iff_nhdsKer_sdiff {X : Type*} [TopologicalSpace X] [T0Space X]
    {x : X} : IsDownBeatPoint x ↔ ∃ m : X, m ≠ x ∧ nhdsKer {x} \ {x} = nhdsKer {m} := by
  constructor
  · rintro ⟨m, ⟨hmx, hms⟩, hm⟩
    refine ⟨m, hmx, Set.ext fun y ↦ ?_⟩
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_nhdsKer_singleton]
    refine ⟨fun ⟨hyx, hne⟩ ↦ hm y hne hyx, fun hym ↦ ⟨hym.trans hms, fun heq ↦ ?_⟩⟩
    rw [heq] at hym
    exact hmx (hms.antisymm hym).eq
  · rintro ⟨m, hmx, hEq⟩
    have hm_mem : m ∈ nhdsKer {x} \ {x} := hEq.symm ▸ subset_nhdsKer (Set.mem_singleton m)
    rw [Set.mem_sdiff, mem_nhdsKer_singleton] at hm_mem
    refine ⟨m, ⟨hmx, hm_mem.1⟩, fun y hyx hys ↦ ?_⟩
    have hy_mem : y ∈ nhdsKer {m} := hEq ▸ ⟨mem_nhdsKer_singleton.mpr hys, hyx⟩
    exact mem_nhdsKer_singleton.mp hy_mem

/-- Characterization of down beat points in a finite $T_0$ space via `furtherness`: `x` is a down
beat point iff there is a unique `y ≠ x` with `furtherness x y = 0` and no `z ∉ {x, y}`
satisfying `furtherness x z = 0` and `furtherness z y = 0`. -/
theorem isDownBeatPoint_iff_furtherness {X : Type*} [TopologicalSpace X] [Finite X] [T0Space X]
    (x : X) :
    IsDownBeatPoint x ↔
      ∃! y : X, y ≠ x ∧ furtherness x y = 0 ∧
        ¬ ∃ z : X, z ≠ x ∧ z ≠ y ∧ furtherness x z = 0 ∧ furtherness z y = 0 := by
  simp only [furtherness_eq_zero_iff, ← specializes_iff_furthernessNat_eq_zero]
  constructor
  · rintro ⟨m, ⟨hmx, hms⟩, hm⟩
    refine ⟨m, ⟨hmx, hms, ?_⟩, fun y ⟨hyx, hys, hnoz⟩ ↦ ?_⟩
    · rintro ⟨z, hzx, hzm, hzs, hmz⟩
      exact hzm ((hm z hzx hzs).antisymm hmz).eq
    · by_contra hym
      exact hnoz ⟨m, hmx, Ne.symm hym, hms, hm y hyx hys⟩
  · rintro ⟨m, ⟨hmx, hms, _⟩, hm_uniq⟩
    refine ⟨m, ⟨hmx, hms⟩, fun w hwx hws ↦ ?_⟩
    let A : Set X := {u : X | u ≠ x ∧ u ⤳ x ∧ w ⤳ u}
    have hA_ne : A.Nonempty := ⟨w, hwx, hws, specializes_rfl⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      Set.Finite.exists_minimalFor Specialization.toEquiv A (Set.toFinite A) hA_ne
    obtain ⟨hu₀x, hu₀s, hwu₀⟩ := hu₀_mem
    have hu₀_cond :
        u₀ ≠ x ∧ u₀ ⤳ x ∧ ¬ ∃ z : X, z ≠ x ∧ z ≠ u₀ ∧ z ⤳ x ∧ u₀ ⤳ z := by
      refine ⟨hu₀x, hu₀s, ?_⟩
      rintro ⟨z, hzx, hzu₀, hzs, hu₀z⟩
      have hzA : z ∈ A := ⟨hzx, hzs, hwu₀.trans hu₀z⟩
      have hle : Specialization.toEquiv z ≤ Specialization.toEquiv u₀ :=
        Specialization.toEquiv_le_toEquiv.mpr hu₀z
      have hge := hu₀_min hzA hle
      rw [Specialization.toEquiv_le_toEquiv] at hge
      exact hzu₀ (hge.antisymm hu₀z).eq
    have heq : u₀ = m := hm_uniq u₀ hu₀_cond
    rwa [← heq]

/-- Characterization of up beat points in a finite $T_0$ space via `furtherness`: `x` is an up
beat point iff there is a unique `y ≠ x` with `furtherness y x = 0` and no `z ∉ {x, y}`
satisfying `furtherness y z = 0` and `furtherness z x = 0`. -/
theorem isUpBeatPoint_iff_furtherness {X : Type*} [TopologicalSpace X] [Finite X] [T0Space X]
    (x : X) :
    IsUpBeatPoint x ↔
      ∃! y : X, y ≠ x ∧ furtherness y x = 0 ∧
        ¬ ∃ z : X, z ≠ x ∧ z ≠ y ∧ furtherness y z = 0 ∧ furtherness z x = 0 := by
  simp only [furtherness_eq_zero_iff, ← specializes_iff_furthernessNat_eq_zero]
  constructor
  · rintro ⟨m, ⟨hmx, hsm⟩, hm⟩
    refine ⟨m, ⟨hmx, hsm, ?_⟩, fun y ⟨hyx, hsy, hnoz⟩ ↦ ?_⟩
    · rintro ⟨z, hzx, hzm, hzm', hsz⟩
      exact hzm (hzm'.antisymm (hm z hzx hsz)).eq
    · by_contra hym
      exact hnoz ⟨m, hmx, Ne.symm hym, hm y hyx hsy, hsm⟩
  · rintro ⟨m, ⟨hmx, hsm, _⟩, hm_uniq⟩
    refine ⟨m, ⟨hmx, hsm⟩, fun w hwx hsw ↦ ?_⟩
    let A : Set X := {u : X | u ≠ x ∧ x ⤳ u ∧ u ⤳ w}
    have hA_ne : A.Nonempty := ⟨w, hwx, hsw, specializes_rfl⟩
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
      Set.Finite.exists_maximalFor Specialization.toEquiv A (Set.toFinite A) hA_ne
    obtain ⟨hu₀x, hxu₀, hu₀w⟩ := hu₀_mem
    have hu₀_cond :
        u₀ ≠ x ∧ x ⤳ u₀ ∧ ¬ ∃ z : X, z ≠ x ∧ z ≠ u₀ ∧ z ⤳ u₀ ∧ x ⤳ z := by
      refine ⟨hu₀x, hxu₀, ?_⟩
      rintro ⟨z, hzx, hzu₀, hzu₀', hxz⟩
      have hzA : z ∈ A := ⟨hzx, hxz, hzu₀'.trans hu₀w⟩
      have hle : Specialization.toEquiv u₀ ≤ Specialization.toEquiv z :=
        Specialization.toEquiv_le_toEquiv.mpr hzu₀'
      have hge := hu₀_max hzA hle
      rw [Specialization.toEquiv_le_toEquiv] at hge
      exact hzu₀ (hzu₀'.antisymm hge).eq
    have heq : u₀ = m := hm_uniq u₀ hu₀_cond
    rwa [← heq]

/-- Any continuous self-map `f : C(X, X)` on a minimal finite space satisfying
`furtherness (f x) x = 0` for all `x` equals the identity map. -/
theorem continuousMap_eq_id_of_isMinimalFiniteSpace {X : Type*} [TopologicalSpace X]
    (hX : IsMinimalFiniteSpace X) (f : C(X, X)) (hf : ∀ x : X, furtherness (f x) x = 0) :
    f = ContinuousMap.id X := by
  have : Finite X := hX.finite
  have : T0Space X := hX.t0Space
  have hspec : ∀ x : X, x ⤳ f x := fun x ↦
    specializes_iff_furtherness_eq_zero.mpr (hf x)
  by_contra hne
  let S : Set X := {x : X | f x ≠ x}
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    apply hne
    ext x
    by_contra hfx
    have hx : x ∈ S := hfx
    rw [hEmp] at hx
    exact hx
  obtain ⟨x, hxS, hx_min⟩ :=
    Set.Finite.exists_minimalFor Specialization.toEquiv S (Set.toFinite S) hS_ne
  have hfx_ne : f x ≠ x := hxS
  have hfix : ∀ y : X, y ≠ x → x ⤳ y → f y = y := by
    intro y hyx hxy
    by_contra hyS
    have hle : Specialization.toEquiv y ≤ Specialization.toEquiv x :=
      Specialization.toEquiv_le_toEquiv.mpr hxy
    have hge := hx_min hyS hle
    rw [Specialization.toEquiv_le_toEquiv] at hge
    exact hyx (hge.antisymm hxy).eq
  have hup : IsUpBeatPoint x := by
    refine ⟨f x, ⟨hfx_ne, hspec x⟩, fun y hyx hxy ↦ ?_⟩
    rw [← hfix y hyx hxy]
    exact hxy.map f.continuous
  exact hX.not_isUpBeatPoint x hup

/-- Every finite discrete topological space is a minimal finite space. -/
theorem isMinimalFiniteSpace_of_discrete_finite (X : Type*) [TopologicalSpace X] [Finite X]
    [DiscreteTopology X] : IsMinimalFiniteSpace X := by
  refine ⟨‹Finite X›, inferInstance, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨m, ⟨hmx, hms⟩, _⟩
    exact hmx hms.eq
  · rintro ⟨m, ⟨hmx, hsm⟩, _⟩
    exact hmx hsm.eq.symm

/-- `Bool` with its discrete topology is a nontrivial minimal finite space. -/
theorem isMinimalFiniteSpace_bool : IsMinimalFiniteSpace Bool :=
  isMinimalFiniteSpace_of_discrete_finite Bool

/-- No finite space possessing an up or down beat point is a minimal finite space. -/
theorem not_isMinimalFiniteSpace_of_exists_beatPoint {X : Type*} [TopologicalSpace X]
    (h : ∃ x : X, IsDownBeatPoint x ∨ IsUpBeatPoint x) : ¬ IsMinimalFiniteSpace X := by
  intro hX
  obtain ⟨x, hx | hx⟩ := h
  · exact hX.not_isDownBeatPoint x hx
  · exact hX.not_isUpBeatPoint x hx

@[instance_reducible]
private def crownTop : TopologicalSpace (Fin 4) where
  IsOpen s := ((2 : Fin 4) ∈ s → 0 ∈ s ∧ 1 ∈ s) ∧ ((3 : Fin 4) ∈ s → 0 ∈ s ∧ 1 ∈ s)
  isOpen_univ := ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun ⟨h2s, h2t⟩ ↦ ⟨⟨(hs.1 h2s).1, (ht.1 h2t).1⟩, ⟨(hs.1 h2s).2, (ht.1 h2t).2⟩⟩,
     fun ⟨h3s, h3t⟩ ↦ ⟨⟨(hs.2 h3s).1, (ht.2 h3t).1⟩, ⟨(hs.2 h3s).2, (ht.2 h3t).2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨s, hs, h2s⟩ ↦ ⟨⟨s, hs, ((hS s hs).1 h2s).1⟩, ⟨s, hs, ((hS s hs).1 h2s).2⟩⟩,
     fun ⟨s, hs, h3s⟩ ↦ ⟨⟨s, hs, ((hS s hs).2 h3s).1⟩, ⟨s, hs, ((hS s hs).2 h3s).2⟩⟩⟩

/-- There exists a non-discrete minimal finite space (the four-point crown on `Fin 4` with
`0, 1 < 2, 3`). -/
theorem exists_nonDiscrete_isMinimalFiniteSpace :
    ∃ t : TopologicalSpace (Fin 4),
      @IsMinimalFiniteSpace (Fin 4) t ∧ ¬ @DiscreteTopology (Fin 4) t := by
  let _ : TopologicalSpace (Fin 4) := crownTop
  have hopen0 : IsOpen ({0} : Set (Fin 4)) :=
    ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  have hopen1 : IsOpen ({1} : Set (Fin 4)) :=
    ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  have hopen012 : IsOpen ({0, 1, 2} : Set (Fin 4)) :=
    ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  have hopen013 : IsOpen ({0, 1, 3} : Set (Fin 4)) :=
    ⟨fun h ↦ by simp at h, fun _ ↦ by simp⟩
  have hspec : ∀ x y : Fin 4, x ⤳ y ↔ x = y ∨ ((x = 0 ∨ x = 1) ∧ (y = 2 ∨ y = 3)) := by
    intro x y
    rw [specializes_iff_furthernessNat_eq_zero, ← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero,
      mem_nhdsKer]
    constructor
    · intro h
      have hsub : ∀ {s : Set (Fin 4)}, y ∈ s → ({y} : Set (Fin 4)) ⊆ s :=
        fun hy ↦ Set.singleton_subset_iff.mpr hy
      fin_cases y
      · have hx : x ∈ ({0} : Set (Fin 4)) := h {0} hopen0 (hsub rfl)
        simp only [Set.mem_singleton_iff] at hx
        exact Or.inl hx
      · have hx : x ∈ ({1} : Set (Fin 4)) := h {1} hopen1 (hsub rfl)
        simp only [Set.mem_singleton_iff] at hx
        exact Or.inl hx
      · have hx : x ∈ ({0, 1, 2} : Set (Fin 4)) := h {0, 1, 2} hopen012 (hsub (by simp))
        rcases hx with rfl | rfl | rfl
        · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
        · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
        · exact Or.inl rfl
      · have hx : x ∈ ({0, 1, 3} : Set (Fin 4)) := h {0, 1, 3} hopen013 (hsub (by simp))
        rcases hx with rfl | rfl | rfl
        · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
        · exact Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨hx, hy⟩) U hU hyU
      · exact hyU rfl
      · have hy' : y ∈ U := hyU rfl
        rcases hy with rfl | rfl
        · rcases hx with rfl | rfl
          · exact (hU.1 hy').1
          · exact (hU.1 hy').2
        · rcases hx with rfl | rfl
          · exact (hU.2 hy').1
          · exact (hU.2 hy').2
  have ht0 : T0Space (Fin 4) := by
    rw [t0Space_iff_inseparable]
    intro x y hxy
    have h1 := (hspec x y).mp hxy.specializes
    have h2 := (hspec y x).mp hxy.symm.specializes
    fin_cases x <;> fin_cases y <;> simp at h1 h2 ⊢
  refine ⟨crownTop, ⟨inferInstance, ht0, fun x ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨m, ⟨hmx, hm_spec⟩, hmax⟩
    have hm' := (hspec m x).mp hm_spec
    fin_cases x <;> fin_cases m <;> simp at hmx hm'
    · have := (hspec 1 0).mp (hmax 1 (by decide) ((hspec 1 2).mpr (by simp))); simp at this
    · have := (hspec 0 1).mp (hmax 0 (by decide) ((hspec 0 2).mpr (by simp))); simp at this
    · have := (hspec 1 0).mp (hmax 1 (by decide) ((hspec 1 3).mpr (by simp))); simp at this
    · have := (hspec 0 1).mp (hmax 0 (by decide) ((hspec 0 3).mpr (by simp))); simp at this
  · rintro ⟨m, ⟨hmx, hm_spec⟩, hmin⟩
    have hm' := (hspec x m).mp hm_spec
    fin_cases x <;> fin_cases m <;> simp at hmx hm'
    · have := (hspec 2 3).mp (hmin 3 (by decide) ((hspec 0 3).mpr (by simp))); simp at this
    · have := (hspec 3 2).mp (hmin 2 (by decide) ((hspec 0 2).mpr (by simp))); simp at this
    · have := (hspec 2 3).mp (hmin 3 (by decide) ((hspec 1 3).mpr (by simp))); simp at this
    · have := (hspec 3 2).mp (hmin 2 (by decide) ((hspec 1 2).mpr (by simp))); simp at this
  · intro hdisc
    have h2 : IsOpen ({2} : Set (Fin 4)) := isOpen_discrete {2}
    have : (0 : Fin 4) ∈ ({2} : Set (Fin 4)) := (h2.1 rfl).1
    simp at this

end BeatPointsAndMinimal

/-! ### Furtherness-Preserving Maps and Product Formulas -/

section FurthernessPreservingAndProducts

/-- A map `f : X → Y` between topological spaces is furtherness preserving if
`furtherness a b = furtherness (f a) (f b)` for all `a, b : X`. -/
@[expose] def IsFurthernessPreserving {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ a b : X, furtherness a b = furtherness (f a) (f b)

/-- Definitional unfolding of `IsFurthernessPreserving`. -/
lemma isFurthernessPreserving_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    IsFurthernessPreserving f = ∀ a b : X, furtherness a b = furtherness (f a) (f b) :=
  rfl

/-- Characterization of `IsFurthernessPreserving`. -/
lemma isFurthernessPreserving_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsFurthernessPreserving f ↔ ∀ a b : X, furtherness a b = furtherness (f a) (f b) :=
  Iff.rfl

/-- Characterization of `IsFurthernessPreserving` in terms of `furthernessNat`. -/
lemma isFurthernessPreserving_iff_furthernessNat {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} :
    IsFurthernessPreserving f ↔ ∀ a b : X, furthernessNat a b = furthernessNat (f a) (f b) := by
  simp only [isFurthernessPreserving_iff, furtherness_def, Nat.cast_inj]

/-- Every furtherness-preserving map between finite spaces is continuous. -/
theorem IsFurthernessPreserving.continuous {X Y : Type*} [TopologicalSpace X] [Finite X]
    [TopologicalSpace Y] [Finite Y] {f : X → Y} (hf : IsFurthernessPreserving f) :
    Continuous f := by
  rw [continuous_iff_furtherness_eq_zero]
  intro x y hxy
  rw [← hf x y, hxy]

/-- Any map between finite indiscrete spaces preserves furtherness. -/
theorem isFurthernessPreserving_of_indiscrete {X Y : Type*} [TopologicalSpace X] [Finite X]
    [IndiscreteTopology X] [TopologicalSpace Y] [Finite Y] [IndiscreteTopology Y]
    (f : X → Y) : IsFurthernessPreserving f := by
  intro a b
  rw [furtherness_eq_zero_of_indiscrete, furtherness_eq_zero_of_indiscrete]

/-- Any injective map between finite discrete spaces preserves furtherness. -/
theorem isFurthernessPreserving_of_discrete_injective {X Y : Type*} [TopologicalSpace X]
    [Finite X] [DiscreteTopology X] [TopologicalSpace Y] [Finite Y] [DiscreteTopology Y]
    {f : X → Y} (hf : Function.Injective f) : IsFurthernessPreserving f := by
  intro a b
  rcases eq_or_ne a b with rfl | hab
  · simp [furtherness_self]
  · rw [furtherness_eq_one_of_discrete hab, furtherness_eq_one_of_discrete (hf.ne hab)]

private lemma nhdsKer_singleton_image_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e '' nhdsKer {x} = nhdsKer {e x} := by
  ext y
  rw [e.image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_nhdsKer_singleton]
  have hspec : e (e.symm y) ⤳ e x ↔ e.symm y ⤳ x := e.isInducing.specializes_iff
  simpa using hspec.symm

private def NestedOpenSeq.mapHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} (seq : NestedOpenSeq X x) : NestedOpenSeq Y (e x) where
  len := seq.len
  sets j := e '' seq.sets j
  isOpen j := e.isOpenMap _ (seq.isOpen j)
  zero_eq := by rw [seq.zero_eq, nhdsKer_singleton_image_homeomorph]
  last_eq := by rw [seq.last_eq, Set.image_univ, e.surjective.range_eq]
  ssubset j := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.image_mono (seq.ssubset j).subset, fun hEq ↦ ?_⟩
    exact (seq.ssubset j).ne (e.injective.image_injective hEq)
  isCover j V hV h1 h2 := by
    have hV_pre : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
    have h1' : seq.sets j.castSucc ⊆ e ⁻¹' V := by
      rw [← e.preimage_image (seq.sets j.castSucc)]
      exact Set.preimage_mono h1
    have h2' : e ⁻¹' V ⊆ seq.sets j.succ := by
      rw [← e.preimage_image (seq.sets j.succ)]
      exact Set.preimage_mono h2
    rcases seq.isCover j _ hV_pre h1' h2' with hEq | hEq
    · left
      have him := congrArg (e '' ·) hEq
      rwa [e.surjective.image_preimage] at him
    · right
      have him := congrArg (e '' ·) hEq
      rwa [e.surjective.image_preimage] at him

private lemma exists_nestedOpenSeq_congr {X : Type*} [TopologicalSpace X] {x₁ x₂ y : X}
    (hx : x₁ = x₂) {k : ℕ}
    (h : ∃ (seq : NestedOpenSeq X x₁) (hk : k < seq.len + 1), y ∈ seq.sets ⟨k, hk⟩) :
    ∃ (seq : NestedOpenSeq X x₂) (hk : k < seq.len + 1), y ∈ seq.sets ⟨k, hk⟩ := by
  subst hx
  exact h

/-- Every homeomorphism preserves `furthernessNat`. -/
theorem Homeomorph.furthernessNat_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a b : X) : furthernessNat (e a) (e b) = furthernessNat a b := by
  simp only [furthernessNat_def]
  congr 1
  ext k
  constructor
  · rintro ⟨seq, hk, hb⟩
    refine exists_nestedOpenSeq_congr (e.symm_apply_apply a) ⟨seq.mapHomeomorph e.symm, hk, ?_⟩
    rw [← e.symm_apply_apply b]
    exact Set.mem_image_of_mem e.symm hb
  · rintro ⟨seq, hk, hb⟩
    exact ⟨seq.mapHomeomorph e, hk, Set.mem_image_of_mem e hb⟩

/-- Every homeomorphism preserves `furtherness`. -/
theorem Homeomorph.furtherness_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a b : X) : furtherness (e a) (e b) = furtherness a b := by
  simp only [furtherness_def, Homeomorph.furthernessNat_map e]

/-- Every homeomorphism is furtherness preserving. -/
theorem Homeomorph.isFurthernessPreserving {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsFurthernessPreserving e := fun a b ↦
  (Homeomorph.furtherness_map e a b).symm

private lemma prod_sdiff_prod_eq_union {α β : Type*} (A C : Set α) (B D : Set β) :
    (C ×ˢ D) \ (A ×ˢ B) = ((C \ A) ×ˢ D) ∪ (C ×ˢ (D \ B)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_union]
  tauto

private lemma prod_sdiff_inter_prod_sdiff {α β : Type*} (A C : Set α) (B D : Set β) :
    ((C \ A) ×ˢ D) ∩ (C ×ˢ (D \ B)) = (C \ A) ×ˢ (D \ B) := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_sdiff]
  tauto

private lemma furthernessNat_prod_add_of_t0 {X Y : Type*} [TopologicalSpace X] [Finite X]
    [T0Space X] [TopologicalSpace Y] [Finite Y] [T0Space Y] (a c : X) (b d : Y) :
    furthernessNat ((a, b) : X × Y) (c, d) + furthernessNat a c * furthernessNat b d =
      furthernessNat a c * (nhdsKer {d}).ncard +
        furthernessNat b d * (nhdsKer {c}).ncard := by
  rw [furthernessNat_eq_ncard_sdiff_of_t0, furthernessNat_eq_ncard_sdiff_of_t0,
    furthernessNat_eq_ncard_sdiff_of_t0]
  rw [nhdsKer_pair c d, nhdsKer_pair a b, prod_sdiff_prod_eq_union]
  have hcard := Set.ncard_union_add_ncard_inter
    ((nhdsKer {c} \ nhdsKer {a}) ×ˢ nhdsKer {d})
    (nhdsKer {c} ×ˢ (nhdsKer {d} \ nhdsKer {b}))
    (Set.toFinite _) (Set.toFinite _)
  rw [prod_sdiff_inter_prod_sdiff] at hcard
  simp only [Set.ncard_prod] at hcard
  rw [mul_comm (nhdsKer {c}).ncard (nhdsKer {d} \ nhdsKer {b}).ncard] at hcard
  exact hcard

private lemma furthernessNat_mul_le_of_t0 {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite Y] [T0Space Y] (a c : X) (b d : Y) :
    furthernessNat a c * furthernessNat b d ≤ furthernessNat a c * (nhdsKer {d}).ncard := by
  apply Nat.mul_le_mul_left
  rw [furthernessNat_eq_ncard_sdiff_of_t0]
  exact Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)

/-- Product formula for `furthernessNat` on finite $T_0$ spaces:
`furthernessNat (a, b) (c, d) =
  furthernessNat a c * (nhdsKer {d}).ncard + furthernessNat b d * (nhdsKer {c}).ncard -
    furthernessNat a c * furthernessNat b d`. -/
theorem furthernessNat_prod_of_t0 {X Y : Type*} [TopologicalSpace X] [Finite X] [T0Space X]
    [TopologicalSpace Y] [Finite Y] [T0Space Y] (a c : X) (b d : Y) :
    furthernessNat ((a, b) : X × Y) (c, d) =
      furthernessNat a c * (nhdsKer {d}).ncard +
        furthernessNat b d * (nhdsKer {c}).ncard -
        furthernessNat a c * furthernessNat b d :=
  Nat.eq_sub_of_add_eq (furthernessNat_prod_add_of_t0 a c b d)

/-- Product formula for `furtherness` on finite $T_0$ spaces:
`furtherness (a, b) (c, d) =
  furtherness a c * (nhdsKer {d}).ncard + furtherness b d * (nhdsKer {c}).ncard -
    furtherness a c * furtherness b d`. -/
theorem furtherness_prod_of_t0 {X Y : Type*} [TopologicalSpace X] [Finite X] [T0Space X]
    [TopologicalSpace Y] [Finite Y] [T0Space Y] (a c : X) (b d : Y) :
    furtherness ((a, b) : X × Y) (c, d) =
      furtherness a c * (nhdsKer {d}).ncard +
        furtherness b d * (nhdsKer {c}).ncard -
        furtherness a c * furtherness b d := by
  simp only [furtherness_def]
  have hadd : ((furthernessNat ((a, b) : X × Y) (c, d) +
      furthernessNat a c * furthernessNat b d : ℕ) : ℝ) =
      ((furthernessNat a c * (nhdsKer {d}).ncard +
        furthernessNat b d * (nhdsKer {c}).ncard : ℕ) : ℝ) := by
    exact_mod_cast furthernessNat_prod_add_of_t0 a c b d
  push_cast at hadd
  linarith

/-! #### Sierpiński Space Example and Remark Counterexamples -/

/-- Two-point Sierpiński space on `Fin 2`, where `0` is the open point and `1` is the closed
point (`IsOpen s ↔ (1 ∈ s → 0 ∈ s)`). -/
@[expose] def Sierpinski : Type := Fin 2

namespace Sierpinski

/-- Numeric literals on `Sierpinski` inherited from `Fin 2`. -/
instance instOfNat (n : ℕ) : OfNat Sierpinski n :=
  inferInstanceAs (OfNat (Fin 2) n)

/-- Decidable equality on `Sierpinski`. -/
instance instDecidableEq : DecidableEq Sierpinski :=
  inferInstanceAs (DecidableEq (Fin 2))

/-- Fintype instance on `Sierpinski`. -/
instance instFintype : Fintype Sierpinski :=
  inferInstanceAs (Fintype (Fin 2))

/-- Sierpiński topology on `Sierpinski`: open sets are `∅`, `{0}`, and `Set.univ`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace Sierpinski where
  IsOpen s := (1 : Sierpinski) ∈ s → (0 : Sierpinski) ∈ s
  isOpen_univ _ := trivial
  isOpen_inter _ _ hs ht := fun ⟨h1s, h1t⟩ ↦ ⟨hs h1s, ht h1t⟩
  isOpen_sUnion _ hS := fun ⟨s, hs, h1s⟩ ↦ ⟨s, hs, hS s hs h1s⟩

/-- Distinctness of the two points `0` and `1` of `Sierpinski`. -/
theorem zero_ne_one : (0 : Sierpinski) ≠ 1 := by decide

/-- Exhaustion lemma for elements of `Sierpinski`. -/
theorem eq_zero_or_eq_one (x : Sierpinski) : x = 0 ∨ x = 1 := by
  rcases (x : Fin 2) with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 := by omega
  rcases hv' with rfl | rfl
  · left; rfl
  · right; rfl

/-- Openness characterization on `Sierpinski`. -/
theorem isOpen_iff {s : Set Sierpinski} :
    IsOpen s ↔ ((1 : Sierpinski) ∈ s → (0 : Sierpinski) ∈ s) :=
  Iff.rfl

/-- `{0}` is open in `Sierpinski`. -/
theorem isOpen_singleton_zero : IsOpen ({0} : Set Sierpinski) := by
  rw [isOpen_iff]
  intro h1
  exact absurd h1 zero_ne_one.symm

/-- `Sierpinski` is a $T_0$ space. -/
instance instT0Space : T0Space Sierpinski := by
  refine (t0Space_iff_exists_isOpen_xor_mem Sierpinski).mpr fun x y hxy ↦ ?_
  rcases eq_zero_or_eq_one x with rfl | rfl <;> rcases eq_zero_or_eq_one y with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨{0}, isOpen_singleton_zero, Or.inl ⟨rfl, zero_ne_one.symm⟩⟩
  · exact ⟨{0}, isOpen_singleton_zero, Or.inr ⟨rfl, zero_ne_one.symm⟩⟩
  · exact absurd rfl hxy

/-- Homeomorphism between `Sierpinski` and Mathlib's `Prop` (`sierpinskiSpace`). -/
noncomputable def homeomorphProp : Sierpinski ≃ₜ Prop where
  toFun x := x = 0
  invFun p := by classical exact if p then 0 else 1
  left_inv x := by
    classical
    rcases eq_zero_or_eq_one x with rfl | rfl
    · simp
    · simp [zero_ne_one.symm]
  right_inv p := by
    classical
    by_cases hp : p
    · simp [hp]
    · simp [hp, zero_ne_one.symm]
  continuous_toFun := by
    rw [continuous_Prop]
    have hEq : {x : Sierpinski | x = 0} = {0} := by ext x; simp
    rw [hEq]
    exact isOpen_singleton_zero
  continuous_invFun := by
    classical
    rw [continuous_def]
    intro s hs
    have h01 : (1 : Sierpinski) ∈ s → (0 : Sierpinski) ∈ s := hs
    rw [isOpen_iff_mem_nhds]
    intro p hp
    by_cases hp' : p
    · rw [eq_true hp'] at hp ⊢
      simp only [Set.mem_preimage, ↓reduceIte] at hp
      rw [nhds_true, Filter.mem_pure]
      simpa using hp
    · rw [eq_false hp'] at hp ⊢
      simp only [Set.mem_preimage, ↓reduceIte] at hp
      rw [nhds_false, Filter.mem_top]
      ext q
      simp only [Set.mem_univ, Set.mem_preimage, iff_true]
      by_cases hq : q
      · rw [eq_true hq]; simpa using h01 hp
      · rw [eq_false hq]; simpa using hp

/-- The minimal open neighborhood of `0` in `Sierpinski` is `{0}`. -/
theorem nhdsKer_zero : nhdsKer ({0} : Set Sierpinski) = {0} :=
  isOpen_singleton_zero.nhdsKer_eq

/-- The minimal open neighborhood of `1` in `Sierpinski` is `Set.univ`. -/
theorem nhdsKer_one : nhdsKer ({1} : Set Sierpinski) = Set.univ := by
  refine Subset.antisymm (Set.subset_univ _) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h1U⟩ ↦ ?_
  have h1 : (1 : Sierpinski) ∈ U := h1U (Set.mem_singleton 1)
  have h0 : (0 : Sierpinski) ∈ U := hUo h1
  intro x _
  rcases eq_zero_or_eq_one x with rfl | rfl <;> assumption

/-- `furthernessNat 0 1 = 1` in `Sierpinski`. -/
theorem furthernessNat_zero_one : furthernessNat (0 : Sierpinski) 1 = 1 := by
  rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_one, nhdsKer_zero]
  have hcard := Set.ncard_sdiff_singleton_of_mem (a := (0 : Sierpinski)) (s := Set.univ) trivial
  rw [hcard, Set.ncard_univ, Nat.card_eq_fintype_card]
  have h2 : Fintype.card Sierpinski = 2 := Fintype.card_fin 2
  rw [h2]

/-- `furthernessNat 1 0 = 0` in `Sierpinski`. -/
theorem furthernessNat_one_zero : furthernessNat (1 : Sierpinski) 0 = 0 := by
  rw [← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, nhdsKer_one]
  trivial

/-- `1` is a down beat point of `Sierpinski`. -/
theorem isDownBeatPoint_one : IsDownBeatPoint (1 : Sierpinski) := by
  refine ⟨0, ⟨zero_ne_one, specializes_iff_furthernessNat_eq_zero.mpr furthernessNat_one_zero⟩,
    fun y hy1 _ ↦ ?_⟩
  rcases eq_zero_or_eq_one y with rfl | rfl
  · exact specializes_rfl
  · exact absurd rfl hy1

/-- `0` is an up beat point of `Sierpinski`. -/
theorem isUpBeatPoint_zero : IsUpBeatPoint (0 : Sierpinski) := by
  refine ⟨1, ⟨zero_ne_one.symm, specializes_iff_furthernessNat_eq_zero.mpr furthernessNat_one_zero⟩,
    fun y hy0 _ ↦ ?_⟩
  rcases eq_zero_or_eq_one y with rfl | rfl
  · exact absurd rfl hy0
  · exact specializes_rfl

/-- `Sierpinski` is not a minimal finite space. -/
theorem not_isMinimalFiniteSpace : ¬ IsMinimalFiniteSpace Sierpinski :=
  not_isMinimalFiniteSpace_of_exists_beatPoint ⟨0, Or.inr isUpBeatPoint_zero⟩

end Sierpinski

/-- In the product `Sierpinski × Sierpinski`, `furthernessNat (0, 0) (1, 1) = 3`. -/
theorem furthernessNat_sierpinski_prod :
    furthernessNat ((0, 0) : Sierpinski × Sierpinski) (1, 1) = 3 := by
  rw [furthernessNat_prod_of_t0, Sierpinski.furthernessNat_zero_one, Sierpinski.nhdsKer_one,
    Set.ncard_univ, Nat.card_eq_fintype_card]
  have h2 : Fintype.card Sierpinski = 2 := Fintype.card_fin 2
  rw [h2]

/-- Counterexample showing why distinctness constraints are required in the furtherness beat-point
condition: without `z ≠ x ∧ z ≠ y`, taking `z = x` makes the literal condition false for every
point of `Sierpinski`, even though `1` is a down beat point and `const 1` is a non-identity
continuous self-map with `furtherness (f x) x = 0` for all `x`. -/
theorem not_exists_literal_downBeat_sierpinski :
    (∀ x : Sierpinski,
      ¬ ∃ y : Sierpinski, furtherness x y = 0 ∧
        ¬ ∃ z : Sierpinski, furtherness x z = 0 ∧ furtherness z y = 0) ∧
    (∃ f : C(Sierpinski, Sierpinski),
      (∀ x : Sierpinski, furtherness (f x) x = 0) ∧ f ≠ ContinuousMap.id Sierpinski) := by
  refine ⟨fun x ⟨y, hxy, hnoz⟩ ↦ hnoz ⟨x, furtherness_self x, hxy⟩,
    ⟨ContinuousMap.const Sierpinski 1, fun x ↦ ?_, fun hEq ↦ ?_⟩⟩
  · rcases Sierpinski.eq_zero_or_eq_one x with rfl | rfl
    · simp [furtherness_def, Sierpinski.furthernessNat_one_zero]
    · simp [furtherness_self]
  · have h0 := DFunLike.congr_fun hEq 0
    exact Sierpinski.zero_ne_one.symm h0

/-- Counterexample showing why `y ≠ x` is also required: even with `z ≠ x ∧ z ≠ y`, allowing
`y = x` makes every point of the minimal finite space `Bool` uniquely satisfy the condition. -/
theorem existsUnique_literal_downBeat_bool (x : Bool) :
    ∃! y : Bool, furtherness x y = 0 ∧
      ¬ ∃ z : Bool, z ≠ x ∧ z ≠ y ∧ furtherness x z = 0 ∧ furtherness z y = 0 := by
  refine ⟨x, ⟨furtherness_self x, ?_⟩, fun y ⟨hxy, _⟩ ↦ ?_⟩
  · rintro ⟨z, hzx, _, hxz, _⟩
    rw [furtherness_eq_zero_iff, ← specializes_iff_furthernessNat_eq_zero] at hxz
    exact hzx hxz.eq
  · rw [furtherness_eq_zero_iff, ← specializes_iff_furthernessNat_eq_zero] at hxy
    exact hxy.eq

/-! #### Separation Quotient of Products and General Product Formulas -/

/-- Canonical homeomorphism
`SeparationQuotient (X × Y) ≃ₜ SeparationQuotient X × SeparationQuotient Y`. -/
@[expose] def separationQuotientProdHomeomorph (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] :
    SeparationQuotient (X × Y) ≃ₜ SeparationQuotient X × SeparationQuotient Y where
  toFun := SeparationQuotient.lift
    (Prod.map SeparationQuotient.mk SeparationQuotient.mk) fun a b hab ↦ by
      rcases inseparable_prod.mp hab with ⟨h1, h2⟩
      exact Prod.ext (SeparationQuotient.mk_eq_mk.mpr h1) (SeparationQuotient.mk_eq_mk.mpr h2)
  invFun := Function.uncurry <| SeparationQuotient.lift₂
    (fun x y ↦ SeparationQuotient.mk (x, y)) fun a b c d hac hbd ↦
      SeparationQuotient.mk_eq_mk.mpr (inseparable_prod.mpr ⟨hac, hbd⟩)
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h p => rfl
  right_inv p := by
    rcases p with ⟨qx, qy⟩
    induction qx using Quotient.inductionOn' with
    | h x =>
      induction qy using Quotient.inductionOn' with
      | h y => rfl
  continuous_toFun :=
    SeparationQuotient.continuous_lift
      (SeparationQuotient.continuous_mk.prodMap SeparationQuotient.continuous_mk)
  continuous_invFun :=
    SeparationQuotient.continuous_lift₂.mpr SeparationQuotient.continuous_mk

/-- Action of `separationQuotientProdHomeomorph` on `SeparationQuotient.mk (x, y)`. -/
@[simp]
theorem separationQuotientProdHomeomorph_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    separationQuotientProdHomeomorph X Y (SeparationQuotient.mk (x, y)) =
      (SeparationQuotient.mk x, SeparationQuotient.mk y) :=
  rfl

/-- Action of `(separationQuotientProdHomeomorph X Y).symm` on
`(SeparationQuotient.mk x, SeparationQuotient.mk y)`. -/
@[simp]
theorem separationQuotientProdHomeomorph_symm_mk {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (x : X) (y : Y) :
    (separationQuotientProdHomeomorph X Y).symm
        (SeparationQuotient.mk x, SeparationQuotient.mk y) =
      SeparationQuotient.mk (x, y) :=
  rfl

private lemma furthernessNat_prod_eq_quotient {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (a c : X) (b d : Y) :
    furthernessNat ((a, b) : X × Y) (c, d) =
      furthernessNat (SeparationQuotient.mk a, SeparationQuotient.mk b)
        (SeparationQuotient.mk c, SeparationQuotient.mk d) := by
  rw [← furthernessNat_separationQuotient (a, b) (c, d)]
  exact (Homeomorph.furthernessNat_map (separationQuotientProdHomeomorph X Y)
    (SeparationQuotient.mk (a, b)) (SeparationQuotient.mk (c, d))).symm

/-- Product formula for `furthernessNat` on arbitrary finite topological spaces `X` and `Y`. -/
theorem furthernessNat_prod {X Y : Type*} [TopologicalSpace X] [Finite X] [TopologicalSpace Y]
    [Finite Y] (a c : X) (b d : Y) :
    furthernessNat ((a, b) : X × Y) (c, d) =
      furthernessNat a c * (nhdsKer {SeparationQuotient.mk d}).ncard +
        furthernessNat b d * (nhdsKer {SeparationQuotient.mk c}).ncard -
        furthernessNat a c * furthernessNat b d := by
  have : Finite (SeparationQuotient X) :=
    Finite.of_surjective _ SeparationQuotient.surjective_mk
  have : Finite (SeparationQuotient Y) :=
    Finite.of_surjective _ SeparationQuotient.surjective_mk
  rw [furthernessNat_prod_eq_quotient, furthernessNat_prod_of_t0,
    furthernessNat_separationQuotient, furthernessNat_separationQuotient]

/-- Product formula for `furtherness` on arbitrary finite topological spaces `X` and `Y`. -/
theorem furtherness_prod {X Y : Type*} [TopologicalSpace X] [Finite X] [TopologicalSpace Y]
    [Finite Y] (a c : X) (b d : Y) :
    furtherness ((a, b) : X × Y) (c, d) =
      furtherness a c * (nhdsKer {SeparationQuotient.mk d}).ncard +
        furtherness b d * (nhdsKer {SeparationQuotient.mk c}).ncard -
        furtherness a c * furtherness b d := by
  have : Finite (SeparationQuotient X) :=
    Finite.of_surjective _ SeparationQuotient.surjective_mk
  have : Finite (SeparationQuotient Y) :=
    Finite.of_surjective _ SeparationQuotient.surjective_mk
  rw [furtherness_def, furthernessNat_prod]
  have hmul :
      furthernessNat a c * furthernessNat b d ≤
        furthernessNat a c * (nhdsKer {SeparationQuotient.mk d}).ncard := by
    rw [← furthernessNat_separationQuotient a c, ← furthernessNat_separationQuotient b d]
    exact furthernessNat_mul_le_of_t0 (SeparationQuotient.mk a) (SeparationQuotient.mk c)
      (SeparationQuotient.mk b) (SeparationQuotient.mk d)
  have hle :
      furthernessNat a c * furthernessNat b d ≤
        furthernessNat a c * (nhdsKer {SeparationQuotient.mk d}).ncard +
          furthernessNat b d * (nhdsKer {SeparationQuotient.mk c}).ncard :=
    hmul.trans (Nat.le_add_right _ _)
  rw [Nat.cast_sub hle]
  simp only [furtherness_def, Nat.cast_add, Nat.cast_mul]

/-- Canonical homeomorphism
`SeparationQuotient (∀ i, X i) ≃ₜ ∀ i, SeparationQuotient (X i)` for any family of spaces. -/
@[expose] noncomputable def separationQuotientPiHomeomorph {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] :
    SeparationQuotient (∀ i, X i) ≃ₜ ∀ i, SeparationQuotient (X i) where
  toFun := SeparationQuotient.lift (fun f i ↦ SeparationQuotient.mk (f i)) fun _ _ hfg ↦
    funext fun i ↦ SeparationQuotient.mk_eq_mk.mpr (inseparable_pi.mp hfg i)
  invFun g := SeparationQuotient.mk fun i ↦ Quotient.out (g i)
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h f =>
      apply SeparationQuotient.mk_eq_mk.mpr
      rw [inseparable_pi]
      intro i
      exact SeparationQuotient.mk_eq_mk.mp (Quotient.out_eq' (SeparationQuotient.mk (f i)))
  right_inv g := by
    ext i
    exact Quotient.out_eq' (g i)
  continuous_toFun :=
    SeparationQuotient.continuous_lift
      (continuous_pi fun i ↦ SeparationQuotient.continuous_mk.comp (continuous_apply i))
  continuous_invFun :=
    SeparationQuotient.continuous_mk.comp
      (continuous_pi fun i ↦ (continuous_separationQuotient_out (X i)).comp (continuous_apply i))

/-- Action of `separationQuotientPiHomeomorph` on `SeparationQuotient.mk f`. -/
@[simp]
theorem separationQuotientPiHomeomorph_mk {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i) :
    separationQuotientPiHomeomorph X (SeparationQuotient.mk f) =
      fun i ↦ SeparationQuotient.mk (f i) :=
  rfl

/-- Action of `(separationQuotientPiHomeomorph X).symm` on `fun i ↦ SeparationQuotient.mk (f i)`.
-/
@[simp]
theorem separationQuotientPiHomeomorph_symm_mk {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i) :
    (separationQuotientPiHomeomorph X).symm (fun i ↦ SeparationQuotient.mk (f i)) =
      SeparationQuotient.mk f := by
  rw [← separationQuotientPiHomeomorph_mk X f]
  exact (separationQuotientPiHomeomorph X).symm_apply_apply _

/-- Indexed finite product formula for `furthernessNat`: in `∀ i : ι, X i`, `furthernessNat a b`
equals both `|(nhdsKer {mk b}) \ (nhdsKer {mk a})|` and the cardinality of the coordinatewise
product difference `{f | ∀ i, f i ∈ nhdsKer {mk (b i)}} \ {f | ∀ i, f i ∈ nhdsKer {mk (a i)}}`.
-/
theorem furthernessNat_pi {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, Finite (X i)] (a b : ∀ i, X i) :
    furthernessNat a b =
        (nhdsKer {SeparationQuotient.mk b} \ nhdsKer {SeparationQuotient.mk a}).ncard ∧
      furthernessNat a b =
        ({f : ∀ i, SeparationQuotient (X i) | ∀ i, f i ∈ nhdsKer {SeparationQuotient.mk (b i)}} \
          {f : ∀ i, SeparationQuotient (X i) |
            ∀ i, f i ∈ nhdsKer {SeparationQuotient.mk (a i)}}).ncard := by
  have : ∀ i, Finite (SeparationQuotient (X i)) := fun i ↦
    Finite.of_surjective _ SeparationQuotient.surjective_mk
  refine ⟨furthernessNat_eq_ncard_sdiff_separationQuotient a b, ?_⟩
  rw [← furthernessNat_separationQuotient a b,
    ← Homeomorph.furthernessNat_map (separationQuotientPiHomeomorph X)
      (SeparationQuotient.mk a) (SeparationQuotient.mk b),
    separationQuotientPiHomeomorph_mk, separationQuotientPiHomeomorph_mk,
    furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_singleton_pi, nhdsKer_singleton_pi]
  congr 2 <;> ext f <;> simp

/-- Indexed finite product formula for `furtherness` in `ℝ`. -/
theorem furtherness_pi {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, Finite (X i)] (a b : ∀ i, X i) :
    furtherness a b =
      (({f : ∀ i, SeparationQuotient (X i) | ∀ i, f i ∈ nhdsKer {SeparationQuotient.mk (b i)}} \
        {f : ∀ i, SeparationQuotient (X i) |
          ∀ i, f i ∈ nhdsKer {SeparationQuotient.mk (a i)}}).ncard : ℝ) := by
  rw [furtherness_def, (furthernessNat_pi a b).2]

end FurthernessPreservingAndProducts

end Papers.arxiv_2603_18580
