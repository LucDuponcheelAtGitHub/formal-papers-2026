module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Nikandish,
   "Annihilating-Ideal Graphs and Orthogonality Graphs over F_2", arXiv:2609.22769 (v2),
   https://arxiv.org/abs/2609.22769. Original paper copyright (c) 2026 R. Nikandish,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.UnitaryCayley
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.RingTheory.Ideal.Annihilating
public import Mathlib.RingTheory.Ideal.Maps

import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Prod

/-!
# Annihilating-Ideal Graphs, Weakly Perfect Graphs, and Weighted Chromatic Lower Bounds

This module formalizes the general graph-theoretic and ideal-theoretic foundations of
R. Nikandish, *Annihilating-Ideal Graphs and Orthogonality Graphs over $\mathbb{F}_2$*
(`arXiv:2609.22769v2`), covering the Behboodi–Rakeei annihilating-ideal graph of a commutative
ring (recalled from `PaperLib.RingTheory.Ideal.Annihilating` via
`CommRing.annihilatingIdealGraph` and `RingEquiv.annihilatingIdealGraphIso`), weakly perfect simple
graphs ($\chi(G) = \omega_{\mathrm{ext}}(G)$ using `G.ecliqueNum` in `ℕ∞`), reduced-ring
benchmarks for finite and infinite products of fields, universal-vertex deletion formulas for
chromatic and extended clique numbers, and the fractional-weight independent-set lower bound on
chromatic numbers (all declarations in `namespace Papers.arxiv_2609_22769`, proved under standard
Lean axioms):

1. **Annihilating-ideal graphs (`annihilatingIdealGraph`)**:
   - The simple graph $\mathbb{AG}(R)$ on `CommRing.annihilatingNonzeroProperIdeals R`
     (`{I : Ideal R | I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.annihilator ≠ ⊥}`) with adjacency
     `I ≠ J ∧ (I : Ideal R) * (J : Ideal R) = ⊥`, recalled as an `abbrev` for
     `CommRing.annihilatingIdealGraph R`, together with ring-equivalence functoriality
     `ringEquivAnnihilatingIdealGraphIso` (recalling `RingEquiv.annihilatingIdealGraphIso`) and
     emptiness over integral domains `isEmpty_annihilatingIdeal_of_isDomain`.
2. **Weakly perfect graphs (`IsWeaklyPerfect`)**:
   - Equality `G.chromaticNumber = G.ecliqueNum` in `ℕ∞` (coinciding with
     `G.chromaticNumber = G.cliqueNum` on finite vertex types via
     `isWeaklyPerfect_iff_eq_cliqueNum`), invariance under graph isomorphism
     (`isWeaklyPerfect_iff_of_iso`), implication from Berge perfection
     `isWeaklyPerfect_of_isPerfect` on finite vertex types, general lower bound
     `ecliqueNum_le_chromaticNumber`, unrestricted edgeless and complete base cases
     (`isWeaklyPerfect_bot`, `isWeaklyPerfect_top`, `isWeaklyPerfect_top_nat`), and reduced-ring
     product benchmarks (`ecliqueNum_annihilatingIdealGraph_prod_field`,
     `isWeaklyPerfect_annihilatingIdealGraph_prod_field`,
     `isWeaklyPerfect_annihilatingIdealGraph_pi_field`, and
     `isWeaklyPerfect_annihilatingIdealGraph_nat_arrow_zmod2`).
3. **Universal-vertex deletion formulas (`isUniversal_isoJoin`)**:
   - Decomposition isomorphism `G ≃g (⊤ : SimpleGraph Unit).join (G.induce {v : V | v ≠ u})` at any
     universal vertex `u`, yielding exact chromatic, extended clique, and finite clique formulas
     `isUniversal_chromaticNumber_eq_induce_ne_add_one`,
     `isUniversal_ecliqueNum_eq_induce_ne_add_one`, `isUniversal_cliqueNum_eq_induce_ne_add_one`,
     and unrestricted weak-perfection descent `isUniversal_isWeaklyPerfect_iff_induce_ne`.
4. **Fractional-weight chromatic lower bound**:
   - `not_colorable_of_indep_weight_le` and `le_chromaticNumber_of_indep_weight_le`, bounding
     $\chi(G) \ge k + 1$ whenever a vertex weight $w : V \to \mathbb{N}$ assigns total weight
     $> k M$ while every independent set has weight $\le M$.

## Main declarations

* `annihilatingIdealGraph`, `annihilatingIdealGraph_def`, `annihilatingIdealGraph_adj`,
  `ringEquivAnnihilatingIdealGraphIso`, `isEmpty_annihilatingIdeal_of_isDomain`
* `IsWeaklyPerfect`, `isWeaklyPerfect_def`, `isWeaklyPerfect_iff`,
  `isWeaklyPerfect_iff_eq_cliqueNum`, `isWeaklyPerfect_iff_of_iso`,
  `isWeaklyPerfect_of_isPerfect`, `ecliqueNum_le_chromaticNumber`, `isWeaklyPerfect_bot`,
  `isWeaklyPerfect_top`, `isWeaklyPerfect_top_nat`, `not_isWeaklyPerfect_cycleGraph_five`
* `ecliqueNum_annihilatingIdealGraph_prod_field`, `cliqueNum_annihilatingIdealGraph_prod_field`,
  `chromaticNumber_annihilatingIdealGraph_prod_field`,
  `isWeaklyPerfect_annihilatingIdealGraph_prod_field`,
  `isWeaklyPerfect_annihilatingIdealGraph_pi_field`,
  `isWeaklyPerfect_annihilatingIdealGraph_nat_arrow_zmod2`
* `isUniversal_isoJoin`, `isUniversal_chromaticNumber_eq_induce_ne_add_one`,
  `isUniversal_ecliqueNum_eq_induce_ne_add_one`, `isUniversal_cliqueNum_eq_induce_ne_add_one`,
  `isUniversal_isWeaklyPerfect_iff_induce_ne`
* `not_colorable_of_indep_weight_le`, `le_chromaticNumber_of_indep_weight_le`

## Source correspondence

* Section 1 (annihilating-ideal graph $\mathbb{AG}(R)$, weakly perfect graphs, and reduced-ring
  product cases): `annihilatingIdealGraph`, `ringEquivAnnihilatingIdealGraphIso`,
  `isEmpty_annihilatingIdeal_of_isDomain`, `IsWeaklyPerfect`, `isWeaklyPerfect_iff_eq_cliqueNum`,
  `ecliqueNum_le_chromaticNumber`, `isWeaklyPerfect_bot`, `isWeaklyPerfect_top`,
  `isWeaklyPerfect_top_nat`, `not_isWeaklyPerfect_cycleGraph_five`,
  `ecliqueNum_annihilatingIdealGraph_prod_field`, `cliqueNum_annihilatingIdealGraph_prod_field`,
  `chromaticNumber_annihilatingIdealGraph_prod_field`,
  `isWeaklyPerfect_annihilatingIdealGraph_prod_field`,
  `isWeaklyPerfect_annihilatingIdealGraph_pi_field`,
  `isWeaklyPerfect_annihilatingIdealGraph_nat_arrow_zmod2`.
* Section 2,  and  (universal-vertex deletion formulas):
  `isUniversal_isoJoin`, `isUniversal_chromaticNumber_eq_induce_ne_add_one`,
  `isUniversal_ecliqueNum_eq_induce_ne_add_one`, `isUniversal_cliqueNum_eq_induce_ne_add_one`,
  `isUniversal_isWeaklyPerfect_iff_induce_ne`.
* Section 3 (weighted independent-set chromatic lower bound):
  `not_colorable_of_indep_weight_le`, `le_chromaticNumber_of_indep_weight_le`.
-/

public section

namespace Papers.arxiv_2609_22769

open SimpleGraph

/-! ### 1. Annihilating-Ideal Graphs -/

section AnnihilatingIdealGraph

/-- The *annihilating-ideal graph* $\mathbb{AG}(R)$ of a commutative ring `R`: recall of
`CommRing.annihilatingIdealGraph R`, whose vertices are nonzero proper ideals `I : Ideal R` with
nonzero annihilator (`CommRing.annihilatingNonzeroProperIdeals R`), and in which two distinct
vertices `I` and `J` are adjacent if and only if `(I : Ideal R) * (J : Ideal R) = ⊥`. -/
abbrev annihilatingIdealGraph (R : Type*) [CommRing R] :
    SimpleGraph (CommRing.annihilatingNonzeroProperIdeals R) :=
  CommRing.annihilatingIdealGraph R

/-- Definitional characterization of adjacency in `annihilatingIdealGraph`. -/
theorem annihilatingIdealGraph_def (R : Type*) [CommRing R]
    (I J : CommRing.annihilatingNonzeroProperIdeals R) :
    (annihilatingIdealGraph R).Adj I J = (I ≠ J ∧ (I : Ideal R) * (J : Ideal R) = ⊥) := rfl

/-- Adjacency characterization in `annihilatingIdealGraph`. -/
theorem annihilatingIdealGraph_adj {R : Type*} [CommRing R]
    {I J : CommRing.annihilatingNonzeroProperIdeals R} :
    (annihilatingIdealGraph R).Adj I J ↔ I ≠ J ∧ (I : Ideal R) * (J : Ideal R) = ⊥ :=
  CommRing.annihilatingIdealGraph_adj I J

/-- Adjacency in `annihilatingIdealGraph R` expressed in terms of underlying ideals. -/
theorem annihilatingIdealGraph_adj_iff_val_ne {R : Type*} [CommRing R]
    {I J : CommRing.annihilatingNonzeroProperIdeals R} :
    (annihilatingIdealGraph R).Adj I J ↔
      (I : Ideal R) ≠ (J : Ideal R) ∧ (I : Ideal R) * (J : Ideal R) = ⊥ := by
  rw [CommRing.annihilatingIdealGraph_adj, ne_eq, Subtype.ext_iff]

/-- Over an integral domain `R`, no nonzero ideal has a nonzero annihilator, so the vertex type of
`annihilatingIdealGraph R` is empty. -/
theorem isEmpty_annihilatingIdeal_of_isDomain (R : Type*) [CommRing R] [IsDomain R] :
    IsEmpty (CommRing.annihilatingNonzeroProperIdeals R) :=
  Set.isEmpty_coe_sort.mpr (CommRing.annihilatingNonzeroProperIdeals_eq_empty_of_isDomain R)

end AnnihilatingIdealGraph

section AnnihilatingIdealGraphIso

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Mapping an ideal along a ring equivalence preserves membership in
`CommRing.annihilatingNonzeroProperIdeals`. -/
theorem ringEquiv_map_ne_bot_and_annihilator_ne_bot (e : R ≃+* S) {I : Ideal R}
    (hI : I ∈ CommRing.annihilatingNonzeroProperIdeals R) :
    I.map e.toRingHom ∈ CommRing.annihilatingNonzeroProperIdeals S :=
  (e.annihilatingNonzeroProperIdealsEquiv ⟨I, hI⟩).2

/-- A ring equivalence `e : R ≃+* S` induces a graph isomorphism between the annihilating-ideal
graphs of `R` and `S` (recall of `RingEquiv.annihilatingIdealGraphIso e`). -/
abbrev ringEquivAnnihilatingIdealGraphIso (e : R ≃+* S) :
    annihilatingIdealGraph R ≃g annihilatingIdealGraph S :=
  RingEquiv.annihilatingIdealGraphIso e

/-- Evaluation of `ringEquivAnnihilatingIdealGraphIso` on an annihilating ideal. -/
theorem ringEquivAnnihilatingIdealGraphIso_apply (e : R ≃+* S)
    (I : CommRing.annihilatingNonzeroProperIdeals R) :
    ringEquivAnnihilatingIdealGraphIso e I =
      ⟨(I : Ideal R).map e.toRingHom, ringEquiv_map_ne_bot_and_annihilator_ne_bot e I.2⟩ := rfl

@[simp]
theorem coe_ringEquivAnnihilatingIdealGraphIso_apply (e : R ≃+* S)
    (I : CommRing.annihilatingNonzeroProperIdeals R) :
    (ringEquivAnnihilatingIdealGraphIso e I : Ideal S) = (I : Ideal R).map e.toRingHom := rfl

@[simp]
theorem ringEquivAnnihilatingIdealGraphIso_symm (e : R ≃+* S) :
    (ringEquivAnnihilatingIdealGraphIso e).symm = ringEquivAnnihilatingIdealGraphIso e.symm := by
  refine RelIso.ext fun J ↦ Subtype.ext <| Ideal.ext fun r ↦ ?_
  change r ∈ (J : Ideal S).comap e.toRingHom ↔ r ∈ (J : Ideal S).map e.symm.toRingHom
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
  refine ⟨fun hr ↦ ⟨e r, hr, e.symm_apply_apply r⟩, fun ⟨s, hs, hsr⟩ ↦ ?_⟩
  rw [← hsr]
  change e (e.symm s) ∈ (J : Ideal S)
  rwa [e.apply_symm_apply]

/-- Inverse evaluation of `ringEquivAnnihilatingIdealGraphIso` on an annihilating ideal. -/
theorem ringEquivAnnihilatingIdealGraphIso_symm_apply (e : R ≃+* S)
    (J : CommRing.annihilatingNonzeroProperIdeals S) :
    (ringEquivAnnihilatingIdealGraphIso e).symm J =
      ⟨(J : Ideal S).map e.symm.toRingHom,
        ringEquiv_map_ne_bot_and_annihilator_ne_bot e.symm J.2⟩ := by
  rw [ringEquivAnnihilatingIdealGraphIso_symm]
  rfl

@[simp]
theorem ringEquivAnnihilatingIdealGraphIso_refl :
    ringEquivAnnihilatingIdealGraphIso (RingEquiv.refl R) = SimpleGraph.Iso.refl :=
  RelIso.ext fun I ↦ Subtype.ext (Ideal.map_id (I : Ideal R))

/-- `ringEquivAnnihilatingIdealGraphIso` respects composition of ring equivalences. -/
theorem ringEquivAnnihilatingIdealGraphIso_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    ringEquivAnnihilatingIdealGraphIso (e₁.trans e₂) =
      (ringEquivAnnihilatingIdealGraphIso e₁).trans (ringEquivAnnihilatingIdealGraphIso e₂) :=
  RelIso.ext fun I ↦ Subtype.ext <| Ideal.ext fun z ↦ by
    change z ∈ (I : Ideal R).map (e₁.trans e₂).toRingHom ↔
      z ∈ ((I : Ideal R).map e₁.toRingHom).map e₂.toRingHom
    rw [Ideal.mem_map_iff_of_surjective (e₁.trans e₂).toRingHom (e₁.trans e₂).surjective,
      Ideal.mem_map_iff_of_surjective e₂.toRingHom e₂.surjective]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e₁ x, Ideal.mem_map_of_mem e₁.toRingHom hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective e₁.toRingHom e₁.surjective).mp hy
      exact ⟨x, hx, rfl⟩

end AnnihilatingIdealGraphIso

/-! ### 2. Weakly Perfect Graphs and Reduced Product-of-Fields Benchmark -/

section WeaklyPerfect

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is *weakly perfect* if its chromatic number equals its extended clique
number in `ℕ∞`: `G.chromaticNumber = G.ecliqueNum`. On finite vertex types this coincides with
`G.chromaticNumber = G.cliqueNum` (see `isWeaklyPerfect_iff_eq_cliqueNum`). -/
@[expose]
def IsWeaklyPerfect (G : SimpleGraph V) : Prop :=
  G.chromaticNumber = G.ecliqueNum

/-- Definitional expansion of `IsWeaklyPerfect`. -/
theorem isWeaklyPerfect_def (G : SimpleGraph V) :
    IsWeaklyPerfect G = (G.chromaticNumber = G.ecliqueNum) := rfl

@[simp, grind =]
theorem isWeaklyPerfect_iff :
    IsWeaklyPerfect G ↔ G.chromaticNumber = G.ecliqueNum := Iff.rfl

/-- On a finite vertex type, weak perfection is equivalent to `G.chromaticNumber = G.cliqueNum`. -/
theorem isWeaklyPerfect_iff_eq_cliqueNum [Finite V] :
    IsWeaklyPerfect G ↔ G.chromaticNumber = G.cliqueNum := by
  rw [isWeaklyPerfect_iff, G.ecliqueNum_eq_natCast_cliqueNum]

/-- Weak perfection is invariant under graph isomorphism. -/
theorem isWeaklyPerfect_iff_of_iso (e : G ≃g H) :
    IsWeaklyPerfect G ↔ IsWeaklyPerfect H := by
  rw [isWeaklyPerfect_iff, isWeaklyPerfect_iff, chromaticNumber_congr e, e.ecliqueNum_eq]

/-- Every Berge-perfect simple graph on a finite vertex type is weakly perfect. -/
theorem isWeaklyPerfect_of_isPerfect [Finite V] (h : G.IsPerfect) : IsWeaklyPerfect G := by
  have hU := h (Set.toFinite (Set.univ : Set V))
  rw [chromaticNumber_congr G.induceUnivIso, cliqueNum_congr G.induceUnivIso] at hU
  exact isWeaklyPerfect_iff_eq_cliqueNum.mpr hU

/-- For any simple graph `G`, its extended clique number is at most its chromatic number in
`ℕ∞`. -/
theorem ecliqueNum_le_chromaticNumber (G : SimpleGraph V) : G.ecliqueNum ≤ G.chromaticNumber :=
  ecliqueNum_le_iff.mpr fun _ hs ↦ hs.card_le_chromaticNumber

/-- Every edgeless simple graph `⊥` is weakly perfect. -/
theorem isWeaklyPerfect_bot (V : Type*) : IsWeaklyPerfect (⊥ : SimpleGraph V) := by
  by_cases hV : IsEmpty V
  · rw [isWeaklyPerfect_iff, chromaticNumber_eq_zero_of_isEmpty, ecliqueNum_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rw [isWeaklyPerfect_iff, chromaticNumber_bot, ecliqueNum_bot]

/-- Every complete simple graph `⊤` (on any finite or infinite vertex type) is weakly perfect. -/
theorem isWeaklyPerfect_top (V : Type*) : IsWeaklyPerfect (⊤ : SimpleGraph V) := by
  rw [isWeaklyPerfect_iff, chromaticNumber_top_eq_enat_card, ecliqueNum_top]

/-- The complete graph on `ℕ` is weakly perfect (`⊤ = ⊤` in `ℕ∞`). -/
theorem isWeaklyPerfect_top_nat : IsWeaklyPerfect (⊤ : SimpleGraph ℕ) :=
  isWeaklyPerfect_top ℕ

/-- The `5`-cycle `cycleGraph 5` is not weakly perfect (`chromaticNumber = 3 ≠ 2 = ecliqueNum`). -/
theorem not_isWeaklyPerfect_cycleGraph_five : ¬ IsWeaklyPerfect (cycleGraph 5) := by
  rw [isWeaklyPerfect_iff_eq_cliqueNum, chromaticNumber_cycleGraph_five, cliqueNum_cycleGraph_five]
  decide

end WeaklyPerfect

section ProdFieldBenchmark

private lemma prod_mul_prod_bot_top {R S : Type*} [CommSemiring R] [CommSemiring S] :
    Ideal.prod (⊤ : Ideal R) (⊥ : Ideal S) * Ideal.prod (⊥ : Ideal R) (⊤ : Ideal S) = ⊥ := by
  rw [eq_bot_iff]
  refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
  rcases x with ⟨r₁, s₁⟩
  rcases y with ⟨r₂, s₂⟩
  have hx2 : s₁ = 0 := (Submodule.mem_bot S).mp hx.2
  have hy1 : r₂ = 0 := (Submodule.mem_bot R).mp hy.1
  rw [Submodule.mem_bot (R × S)]
  ext <;> simp [hx2, hy1]

private lemma prod_field_mem_annihilatingIdeals_iff {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (I : Ideal (F₁ × F₂)) :
    I ∈ CommRing.annihilatingNonzeroProperIdeals (F₁ × F₂) ↔
      I = Ideal.prod ⊤ ⊥ ∨ I = Ideal.prod ⊥ ⊤ := by
  rw [CommRing.mem_annihilatingNonzeroProperIdeals_iff]
  constructor
  · rintro ⟨hI_ne_bot, _, hann_ne_bot⟩
    have hEq := Ideal.ideal_prod_eq I
    set I₁ : Ideal F₁ := Ideal.map (RingHom.fst F₁ F₂) I
    set I₂ : Ideal F₂ := Ideal.map (RingHom.snd F₁ F₂) I
    rcases Ideal.eq_bot_or_top I₁ with h1 | h1 <;> rcases Ideal.eq_bot_or_top I₂ with h2 | h2
    · exfalso
      apply hI_ne_bot
      rw [hEq, h1, h2, Ideal.prod_bot_bot]
    · right
      rw [hEq, h1, h2]
    · left
      rw [hEq, h1, h2]
    · exfalso
      apply hann_ne_bot
      have htop : I = ⊤ := by rw [hEq, h1, h2, Ideal.prod_top_top]
      rw [htop, Submodule.eq_bot_iff]
      intro r hr
      have hmul := Submodule.mem_annihilator.mp hr 1 Submodule.mem_top
      simpa using hmul
  · rintro (rfl | rfl)
    · refine ⟨by simp, by simp [Ideal.prod_eq_top_iff], fun hbot ↦ ?_⟩
      let J : Ideal (F₁ × F₂) := Ideal.prod ⊤ ⊥
      have hmem : ((0, 1) : F₁ × F₂) ∈ J.annihilator := by
        rw [Submodule.mem_annihilator]
        rintro ⟨a, b⟩ hab
        rw [Ideal.mem_prod, Ideal.mem_bot] at hab
        ext <;> simp [hab.2]
      rw [hbot, Ideal.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.snd hmem)
    · refine ⟨by simp, by simp [Ideal.prod_eq_top_iff], fun hbot ↦ ?_⟩
      let J : Ideal (F₁ × F₂) := Ideal.prod ⊥ ⊤
      have hmem : ((1, 0) : F₁ × F₂) ∈ J.annihilator := by
        rw [Submodule.mem_annihilator]
        rintro ⟨a, b⟩ hab
        rw [Ideal.mem_prod, Ideal.mem_bot] at hab
        ext <;> simp [hab.1]
      rw [hbot, Ideal.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.fst hmem)

private noncomputable def annihilatingIdealGraphProdFieldIso (F₁ F₂ : Type*) [Field F₁] [Field F₂] :
    annihilatingIdealGraph (F₁ × F₂) ≃g (⊤ : SimpleGraph Bool) where
  toFun I := by
    classical
    exact decide ((I : Ideal (F₁ × F₂)) = Ideal.prod ⊤ ⊥)
  invFun
    | true => ⟨Ideal.prod ⊤ ⊥, (prod_field_mem_annihilatingIdeals_iff _).mpr (.inl rfl)⟩
    | false => ⟨Ideal.prod ⊥ ⊤, (prod_field_mem_annihilatingIdeals_iff _).mpr (.inr rfl)⟩
  left_inv I := by
    classical
    apply Subtype.ext
    rcases (prod_field_mem_annihilatingIdeals_iff I.1).mp I.2 with h | h
    · simp [h]
    · have hne : (Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂)) ≠ Ideal.prod ⊤ ⊥ := by simp
      simp [h, hne]
  right_inv b := by
    classical
    cases b
    · have hne : (Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂)) ≠ Ideal.prod ⊤ ⊥ := by simp
      simp [hne]
    · simp
  map_rel_iff' {I J} := by
    classical
    rcases (prod_field_mem_annihilatingIdeals_iff I.1).mp I.2 with hI | hI <;>
      rcases (prod_field_mem_annihilatingIdeals_iff J.1).mp J.2 with hJ | hJ
    · have hIJ : I = J := Subtype.ext (hI.trans hJ.symm)
      simp [hIJ]
    · have hne_prod : (Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂)) ≠ Ideal.prod ⊤ ⊥ := by simp
      have hIJ : I ≠ J := fun h ↦
        hne_prod.symm ((hI.symm.trans (congrArg Subtype.val h)).trans hJ)
      simp [hI, hJ, hne_prod, hIJ, prod_mul_prod_bot_top]
    · have hne_prod : (Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂)) ≠ Ideal.prod ⊤ ⊥ := by simp
      have hIJ : I ≠ J := fun h ↦
        hne_prod ((hI.symm.trans (congrArg Subtype.val h)).trans hJ)
      have hmul :
          Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂) * Ideal.prod (⊤ : Ideal F₁) (⊥ : Ideal F₂) =
            ⊥ := by
        rw [mul_comm, prod_mul_prod_bot_top]
      simp [hI, hJ, hne_prod, hIJ, hmul]
    · have hIJ : I = J := Subtype.ext (hI.trans hJ.symm)
      simp [hIJ]

/-- For any two fields `F₁` and `F₂`, the extended clique number of
`annihilatingIdealGraph (F₁ × F₂)` equals `2`. -/
@[simp]
theorem ecliqueNum_annihilatingIdealGraph_prod_field (F₁ F₂ : Type*) [Field F₁] [Field F₂] :
    (annihilatingIdealGraph (F₁ × F₂)).ecliqueNum = 2 := by
  rw [(annihilatingIdealGraphProdFieldIso F₁ F₂).ecliqueNum_eq, ecliqueNum_top,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_two]

/-- For any two fields `F₁` and `F₂`, the clique number of
`annihilatingIdealGraph (F₁ × F₂)` equals `2`. -/
@[simp]
theorem cliqueNum_annihilatingIdealGraph_prod_field (F₁ F₂ : Type*) [Field F₁] [Field F₂] :
    (annihilatingIdealGraph (F₁ × F₂)).cliqueNum = 2 := by
  rw [cliqueNum_congr (annihilatingIdealGraphProdFieldIso F₁ F₂), cliqueNum_top,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For any two fields `F₁` and `F₂`, the chromatic number of
`annihilatingIdealGraph (F₁ × F₂)` equals `2`. -/
@[simp]
theorem chromaticNumber_annihilatingIdealGraph_prod_field (F₁ F₂ : Type*) [Field F₁] [Field F₂] :
    (annihilatingIdealGraph (F₁ × F₂)).chromaticNumber = 2 := by
  rw [chromaticNumber_congr (annihilatingIdealGraphProdFieldIso F₁ F₂), chromaticNumber_top,
    Fintype.card_bool, Nat.cast_two]

/-- For any two fields `F₁` and `F₂`, the annihilating-ideal graph of the reduced product ring
`F₁ × F₂` has exactly two vertices `(F₁ × {0})` and `({0} × F₂)` joined by a single edge, and is
therefore weakly perfect (with extended clique number, clique number, and chromatic number all
equal to `2`). -/
theorem isWeaklyPerfect_annihilatingIdealGraph_prod_field (F₁ F₂ : Type*) [Field F₁] [Field F₂] :
    IsWeaklyPerfect (annihilatingIdealGraph (F₁ × F₂)) :=
  (isWeaklyPerfect_iff_of_iso (annihilatingIdealGraphProdFieldIso F₁ F₂)).mpr
    (isWeaklyPerfect_top Bool)

/-- For any infinite index type `ι` and family of fields `F`, the annihilating-ideal graph of the
product ring `∀ i, F i` contains an embedded complete graph `(⊤ : SimpleGraph ι)` via the minimal
ideals `Ideal.span {Pi.single i 1}`, hence satisfies `ecliqueNum = chromaticNumber = ⊤` and is
weakly perfect. -/
theorem isWeaklyPerfect_annihilatingIdealGraph_pi_field {ι : Type*} [Infinite ι]
    (F : ι → Type*) [∀ i, Field (F i)] :
    IsWeaklyPerfect (annihilatingIdealGraph (∀ i, F i)) := by
  classical
  let I : ι → Ideal (∀ j, F j) := fun i ↦ Ideal.span {Pi.single i (1 : F i)}
  have hI_ne_bot : ∀ i : ι, I i ≠ ⊥ := fun i hbot ↦ by
    have h0 : Pi.single i (1 : F i) = 0 := Ideal.span_singleton_eq_bot.mp hbot
    exact one_ne_zero (α := F i) (by simpa using congrFun h0 i)
  have hI_ne_top : ∀ i : ι, I i ≠ ⊤ := fun i htop ↦ by
    obtain ⟨j, hji⟩ := exists_ne i
    have hmem : (1 : ∀ k, F k) ∈ I i := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    have hval := congrFun ha j
    simp [Pi.single_eq_of_ne hji] at hval
  have hI_ann_ne_bot : ∀ i : ι, (I i).annihilator ≠ ⊥ := fun i hann ↦ by
    obtain ⟨j, hji⟩ := exists_ne i
    have hmem : Pi.single j (1 : F j) ∈ (I i).annihilator := by
      rw [Submodule.mem_annihilator]
      intro y hy
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      rw [smul_eq_mul]
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp [Pi.single_eq_of_ne hji]
      · simp [Pi.single_eq_of_ne hkj]
    rw [hann, Submodule.mem_bot] at hmem
    exact one_ne_zero (α := F j) (by simpa using congrFun hmem j)
  have hmul_eq_bot : ∀ {i j : ι}, i ≠ j → I i * I j = ⊥ := fun {i j} hij ↦ by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot]
    funext k
    by_cases hki : k = i
    · subst hki
      simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne hki]
  have hI_inj : Function.Injective I := fun i j hij ↦ by
    by_contra hne
    have hmem : Pi.single i (1 : F i) ∈ I j := hij ▸ Ideal.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    have hval := congrFun ha i
    simp [Pi.single_eq_of_ne hne] at hval
  let emb : (⊤ : SimpleGraph ι) ↪g annihilatingIdealGraph (∀ i, F i) :=
    { toFun := fun i ↦ ⟨I i, hI_ne_bot i, hI_ne_top i, hI_ann_ne_bot i⟩
      inj' := fun _ _ h ↦ hI_inj (congrArg Subtype.val h)
      map_rel_iff' := fun {i j} ↦ by
        change (annihilatingIdealGraph (∀ k, F k)).Adj ⟨I i, _⟩ ⟨I j, _⟩ ↔
          (⊤ : SimpleGraph ι).Adj i j
        rw [annihilatingIdealGraph_adj_iff_val_ne, top_adj]
        refine ⟨fun ⟨hne, _⟩ heq ↦ hne (congrArg I heq), fun hij ↦ ?_⟩
        exact ⟨fun heq ↦ hij (hI_inj heq), hmul_eq_bot hij⟩ }
  have hecl : (annihilatingIdealGraph (∀ i, F i)).ecliqueNum = ⊤ := by
    refine eq_top_iff.mpr ?_
    calc
      (⊤ : ℕ∞) = (⊤ : SimpleGraph ι).ecliqueNum := by
        rw [ecliqueNum_top, ENat.card_eq_top_of_infinite]
      _ ≤ (annihilatingIdealGraph (∀ i, F i)).ecliqueNum := emb.ecliqueNum_le
  have hchr : (annihilatingIdealGraph (∀ i, F i)).chromaticNumber = ⊤ :=
    eq_top_iff.mpr (hecl ▸ ecliqueNum_le_chromaticNumber _)
  rw [isWeaklyPerfect_iff, hchr, hecl]

/-- Concrete infinite-dimensional Boolean-ring benchmark: `annihilatingIdealGraph (ℕ → ZMod 2)`
is weakly perfect (`ecliqueNum = chromaticNumber = ⊤`). -/
theorem isWeaklyPerfect_annihilatingIdealGraph_nat_arrow_zmod2 :
    IsWeaklyPerfect (annihilatingIdealGraph (ℕ → ZMod 2)) :=
  isWeaklyPerfect_annihilatingIdealGraph_pi_field (fun _ : ℕ ↦ ZMod 2)

end ProdFieldBenchmark

/-! ### 3. Universal-Vertex Deletion Formulas -/

section UniversalVertex

variable {V : Type*} {G : SimpleGraph V} {u : V}

/-- Decomposing a simple graph `G` at a universal vertex `u` yields a canonical graph isomorphism
`G ≃g (⊤ : SimpleGraph Unit).join (G.induce {v : V | v ≠ u})`. -/
@[expose]
noncomputable def isUniversal_isoJoin (hu : G.IsUniversal u) :
    G ≃g (⊤ : SimpleGraph Unit).join (G.induce {v : V | v ≠ u}) where
  toEquiv := by
    classical
    exact
      { toFun := fun v ↦ if h : v = u then .inl () else .inr ⟨v, h⟩
        invFun := fun
          | .inl () => u
          | .inr v => v.1
        left_inv := fun v ↦ by by_cases h : v = u <;> simp [h]
        right_inv := fun
          | .inl () => by simp
          | .inr ⟨v, hv⟩ => by
            have hvu : v ≠ u := hv
            simp [hvu] }
  map_rel_iff' {x y} := by
    classical
    change ((⊤ : SimpleGraph Unit).join (G.induce {v : V | v ≠ u})).Adj
        (if hx : x = u then .inl () else .inr ⟨x, hx⟩)
        (if hy : y = u then .inl () else .inr ⟨y, hy⟩) ↔ G.Adj x y
    by_cases hx : x = u <;> by_cases hy : y = u
    · subst hx hy; simp
    · subst hx; simp [hy, hu (Ne.symm hy)]
    · subst hy; simp [hx, (hu (Ne.symm hx)).symm]
    · simp [hx, hy]

@[simp]
theorem isUniversal_isoJoin_symm_apply_inl (hu : G.IsUniversal u) (x : Unit) :
    (isUniversal_isoJoin hu).symm (.inl x) = u := by
  cases x
  rfl

@[simp]
theorem isUniversal_isoJoin_symm_apply_inr (hu : G.IsUniversal u) (v : {v : V | v ≠ u}) :
    (isUniversal_isoJoin hu).symm (.inr v) = v.1 := rfl

@[simp]
theorem isUniversal_isoJoin_apply_self (hu : G.IsUniversal u) :
    isUniversal_isoJoin hu u = .inl () := by
  apply (isUniversal_isoJoin hu).symm.injective
  simp

@[simp]
theorem isUniversal_isoJoin_apply_of_ne (hu : G.IsUniversal u) {v : V} (hv : v ≠ u) :
    isUniversal_isoJoin hu v = .inr ⟨v, hv⟩ := by
  apply (isUniversal_isoJoin hu).symm.injective
  simp

private lemma ecliqueNum_join {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.join G₂).ecliqueNum = G₁.ecliqueNum + G₂.ecliqueNum := by
  classical
  apply le_antisymm
  · refine ecliqueNum_le_iff.mpr fun s hs ↦ ?_
    have hL : G₁.IsClique (s.toLeft : Set V₁) := fun a ha b hb hne ↦
      join_adj_inl.mp (hs (Finset.mem_toLeft.mp ha) (Finset.mem_toLeft.mp hb)
        (Sum.inl_injective.ne hne))
    have hR : G₂.IsClique (s.toRight : Set V₂) := fun a ha b hb hne ↦
      join_adj_inr.mp (hs (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb)
        (Sum.inr_injective.ne hne))
    calc
      (s.card : ℕ∞) = (s.toLeft.card : ℕ∞) + (s.toRight.card : ℕ∞) := by
        rw [← Nat.cast_add, Finset.card_toLeft_add_card_toRight]
      _ ≤ G₁.ecliqueNum + G₂.ecliqueNum :=
        add_le_add hL.card_le_ecliqueNum hR.card_le_ecliqueNum
  · by_cases h1 : G₁.ecliqueNum = ⊤
    · have htop : (G₁.join G₂).ecliqueNum = ⊤ :=
        eq_top_iff.mpr (h1 ▸ (Embedding.joinInl (G := G₁) (H := G₂)).ecliqueNum_le)
      simp [h1, htop]
    · by_cases h2 : G₂.ecliqueNum = ⊤
      · have htop : (G₁.join G₂).ecliqueNum = ⊤ :=
          eq_top_iff.mpr (h2 ▸ (Embedding.joinInr (G := G₁) (H := G₂)).ecliqueNum_le)
        simp [h2, htop]
      · obtain ⟨s, hs⟩ := natCast_le_ecliqueNum_iff.mp (ENat.natCast_toNat h1).le
        obtain ⟨t, ht⟩ := natCast_le_ecliqueNum_iff.mp (ENat.natCast_toNat h2).le
        have hcl : (G₁.join G₂).IsClique ((s.disjSum t : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) := by
          rintro (a₁ | b₁) h₁ (a₂ | b₂) h₂ hne
          · exact join_adj_inl.mpr (hs.isClique (Finset.inl_mem_disjSum.mp h₁)
              (Finset.inl_mem_disjSum.mp h₂) (Sum.inl_injective.ne_iff.mp hne))
          · exact join_adj_inl_inr a₁ b₂
          · exact join_adj_inr_inl b₁ a₂
          · exact join_adj_inr.mpr (ht.isClique (Finset.inr_mem_disjSum.mp h₁)
              (Finset.inr_mem_disjSum.mp h₂) (Sum.inr_injective.ne_iff.mp hne))
        have hle := hcl.card_le_ecliqueNum
        rwa [Finset.card_disjSum, hs.card_eq, ht.card_eq, Nat.cast_add,
          ENat.natCast_toNat h1, ENat.natCast_toNat h2] at hle

/-- Deleting a universal vertex `u` reduces the chromatic number by `1` in `ℕ∞`:
`G.chromaticNumber = (G.induce {v : V | v ≠ u}).chromaticNumber + 1`. -/
theorem isUniversal_chromaticNumber_eq_induce_ne_add_one (hu : G.IsUniversal u) :
    G.chromaticNumber = (G.induce {v : V | v ≠ u}).chromaticNumber + 1 := by
  rw [chromaticNumber_congr (isUniversal_isoJoin hu), chromaticNumber_join, chromaticNumber_top,
    Fintype.card_unit, Nat.cast_one, add_comm]

/-- Deleting a universal vertex `u` reduces the extended clique number by `1` in `ℕ∞`:
`G.ecliqueNum = (G.induce {v : V | v ≠ u}).ecliqueNum + 1`. -/
theorem isUniversal_ecliqueNum_eq_induce_ne_add_one (hu : G.IsUniversal u) :
    G.ecliqueNum = (G.induce {v : V | v ≠ u}).ecliqueNum + 1 := by
  rw [(isUniversal_isoJoin hu).ecliqueNum_eq, ecliqueNum_join, ecliqueNum_top,
    ENat.card_eq_coe_fintype_card, Fintype.card_unit, Nat.cast_one, add_comm]

/-- On a finite vertex type, deleting a universal vertex `u` reduces the clique number by `1`:
`G.cliqueNum = (G.induce {v : V | v ≠ u}).cliqueNum + 1`. -/
theorem isUniversal_cliqueNum_eq_induce_ne_add_one [Finite V] (hu : G.IsUniversal u) :
    G.cliqueNum = (G.induce {v : V | v ≠ u}).cliqueNum + 1 := by
  rw [cliqueNum_congr (isUniversal_isoJoin hu), cliqueNum_join, cliqueNum_top,
    Nat.card_unique, add_comm]

/-- A simple graph with a universal vertex `u` is weakly perfect if and only if the induced
subgraph on `{v : V | v ≠ u}` is weakly perfect. -/
theorem isUniversal_isWeaklyPerfect_iff_induce_ne (hu : G.IsUniversal u) :
    IsWeaklyPerfect G ↔ IsWeaklyPerfect (G.induce {v : V | v ≠ u}) := by
  rw [isWeaklyPerfect_iff, isWeaklyPerfect_iff,
    isUniversal_chromaticNumber_eq_induce_ne_add_one hu,
    isUniversal_ecliqueNum_eq_induce_ne_add_one hu]
  exact (ENat.add_left_injective_of_ne_top (by simp)).eq_iff

end UniversalVertex

/-! ### 4. Fractional-Weight Chromatic Lower Bound -/

section WeightedChromaticBound

/-- If `w : V → ℕ` assigns weight at most `M` to every independent set of `G` while the total
vertex weight strictly exceeds `k * M`, then `G` is not `k`-colorable. -/
theorem not_colorable_of_indep_weight_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (w : V → ℕ) {k M : ℕ}
    (hind : ∀ S : Finset V, G.IsIndepSet (S : Set V) → ∑ v ∈ S, w v ≤ M)
    (htot : k * M < ∑ v : V, w v) : ¬ G.Colorable k := by
  classical
  rintro ⟨c⟩
  have hpart :
      ∑ v : V, w v = ∑ i : Fin k, ∑ v ∈ Finset.univ.filter (fun v ↦ c v = i), w v := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w
  have hle :
      ∑ i : Fin k, ∑ v ∈ Finset.univ.filter (fun v ↦ c v = i), w v ≤ k * M := by
    calc
      ∑ i : Fin k, ∑ v ∈ Finset.univ.filter (fun v ↦ c v = i), w v
          ≤ ∑ _i : Fin k, M := by
            refine Finset.sum_le_sum fun i _ ↦ hind _ ?_
            intro u hu v hv _
            have hu' : c u = i := by simpa using hu
            have hv' : c v = i := by simpa using hv
            exact c.not_adj_of_mem_colorClass hu' hv'
      _ = k * M := by simp
  omega

/-- Fractional-weight chromatic lower bound: if `w : V → ℕ` assigns weight at most `M` to every
independent set of `G` while `k * M < ∑ v, w v`, then `k + 1 ≤ G.chromaticNumber`. -/
theorem le_chromaticNumber_of_indep_weight_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (w : V → ℕ) {k M : ℕ}
    (hind : ∀ S : Finset V, G.IsIndepSet (S : Set V) → ∑ v ∈ S, w v ≤ M)
    (htot : k * M < ∑ v : V, w v) : ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  rw [le_chromaticNumber_iff_colorable]
  intro m hm
  refine Nat.cast_le.mpr ?_
  by_contra! hlt
  exact not_colorable_of_indep_weight_le w hind htot (hm.mono (Nat.le_of_lt_succ hlt))

end WeightedChromaticBound

end Papers.arxiv_2609_22769
