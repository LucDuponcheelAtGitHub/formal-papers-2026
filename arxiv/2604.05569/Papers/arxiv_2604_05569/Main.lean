module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaan Kristjan Kaasik, "A note on attaining diameter two properties in Lipschitz-free spaces",
arXiv:2604.05569 (v1), https://arxiv.org/abs/2604.05569v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.Normed.DiameterTwo.Basic
public import PaperLib.Analysis.LipschitzFree.Basic
public import PaperLib.Analysis.LipschitzFree.Duality
public import PaperLib.Analysis.LipschitzFree.LipZero
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Analysis.Normed.DiameterTwo.Bourgain
import PaperLib.Analysis.Normed.DiameterTwo.Daugavet
import PaperLib.Analysis.LipschitzFree.CompactMap
import PaperLib.Analysis.LipschitzFree.Length
import PaperLib.Analysis.LipschitzFree.PropertyZ
import Papers.arxiv_2604_05569.PathDecomposition
import TauCeti.Topology.Path.Variation

/-!
# Equivalence of Diameter-Two and Attaining Diameter-Two Properties in Lipschitz-Free Spaces

This module assembles the main results of Jaan Kristjan Kaasik,
*A note on attaining diameter two properties in Lipschitz-free spaces* (`arXiv:2604.05569v1`):

1. **Main 8-way equivalence (`Papers.arxiv_2604_05569.lipschitzFree_diameterTwo_tfae`)**: for
   every nontrivial complete metric space `M` and basepoint `p₀ : M`, the following eight assertions
   are equivalent:
   `(1)` `TauCeti.IsLengthSpace M`;
   `(2)` `NormedSpace.HasDaugavetProperty (LipschitzFree M p₀)`;
   `(3)` `NormedSpace.HasSD2P (LipschitzFree M p₀)`;
   `(4)` `NormedSpace.HasD2P (LipschitzFree M p₀)`;
   `(5)` `NormedSpace.HasLD2P (LipschitzFree M p₀)`;
   `(6)` `NormedSpace.HasASD2P (LipschitzFree M p₀)`;
   `(7)` `NormedSpace.HasAD2P (LipschitzFree M p₀)`;
   `(8)` `NormedSpace.HasALD2P (LipschitzFree M p₀)`.
2. **Unconditional equivalence of the slice-based assertions
   (`Papers.arxiv_2604_05569.lipschitzFree_sliceDiameterTwo_tfae`)**: on any complete metric space
   `M` (without requiring `[Nontrivial M]`), assertions `(1)`, `(2)`, `(3)`, `(5)`, `(6)`, and
   `(8)` remain equivalent, whereas on a subsingleton space `M` the weakly-open-set properties
   `HasD2P` and `HasAD2P` fail (`Papers.arxiv_2604_05569.lipschitzFree_subsingleton_contrast`)
   because `B_{ℱ(M)} = {0}` has diameter `0`.
3. **Pairwise characterizations**: direct bidirectional `↔` lemmas characterizing each of the
   seven Banach-space properties of `LipschitzFree M p₀` in terms of `TauCeti.IsLengthSpace M`,
   plus equivalence between each diameter-two property and its attaining counterpart on complete
   metric spaces (`Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasSD2P`,
   `Papers.arxiv_2604_05569.hasAD2P_lipschitzFree_iff_hasD2P`,
   `Papers.arxiv_2604_05569.hasALD2P_lipschitzFree_iff_hasLD2P`,
   `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasDaugavetProperty`).
4. **Separable non-existence of the perfect Daugavet property**: specialization confirming that
   for every nontrivial separable metric space `M`, `LipschitzFree M p₀` fails both `HasADLD2P` and
   `HasPerfectDaugavetProperty` via the dense-molecule series `μ = ∑ 2⁻ⁿ m_{pₙ, p₀}` with unique
   norming functional `d(·, p₀)` (`Papers.arxiv_2604_05569.separable_lipschitzFree_obstruction`).
5. **Intended-domain non-vacuity witnesses**: simultaneous satisfaction of all hypotheses and
   all conclusions—including the `8`-way equivalence, square-point existence in convex combinations
   of slices, and failure of `HasADLD2P` / `HasPerfectDaugavetProperty`—on the Euclidean plane
   `EuclideanSpace ℝ (Fin 2)` and on the infinite-dimensional separable Hilbert space
   `lp (fun _ : ℕ ↦ ℝ) 2`, as well as simultaneous failure of all eight assertions on `ℤ`.

## Main declarations

* `Papers.arxiv_2604_05569.lipschitzFree_diameterTwo_tfae`: the 8-way `List.TFAE` equivalence of
  Theorem 1.1 (`main.tex:107-119`) for nontrivial complete metric spaces.
* `Papers.arxiv_2604_05569.lipschitzFree_sliceDiameterTwo_tfae`: 6-way `List.TFAE` equivalence
  without `[Nontrivial M]`.
* `Papers.arxiv_2604_05569.hasDaugavetProperty_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasSD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasLD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasAD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasALD2P_lipschitzFree_iff_isLengthSpace`: pairwise equivalences with
  `TauCeti.IsLengthSpace M`.
* `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasSD2P`,
  `Papers.arxiv_2604_05569.hasAD2P_lipschitzFree_iff_hasD2P`,
  `Papers.arxiv_2604_05569.hasALD2P_lipschitzFree_iff_hasLD2P`,
  `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasDaugavetProperty`: coincidence of
  diameter-two properties with their attaining counterparts in Lipschitz-free spaces over complete
  metric spaces.
* `Papers.arxiv_2604_05569.lipschitzFree_subsingleton_contrast`: subsingleton behavior separating
  slice-based properties from weakly-open-set properties.
* `Papers.arxiv_2604_05569.separable_lipschitzFree_obstruction`: explicit norm-one element with
  unique norming functional `LipZeroMap.distSubSMul (o := p₀) p₀ 1` ruling out `HasADLD2P` and
  `HasPerfectDaugavetProperty` on nontrivial separable metric spaces.
* `Papers.arxiv_2604_05569.intendedDomain_euclideanPlane_witness`,
  `Papers.arxiv_2604_05569.intendedDomain_hilbertSeq_witness`,
  `Papers.arxiv_2604_05569.intendedDomain_integers_counterwitness`: concrete intended-domain
  witnesses.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2604.05569v1`).
* Abstract & Theorem 1.1 (lines 58–60 and 107–123):
  `Papers.arxiv_2604_05569.lipschitzFree_diameterTwo_tfae`,
  `Papers.arxiv_2604_05569.lipschitzFree_sliceDiameterTwo_tfae`,
  `Papers.arxiv_2604_05569.hasDaugavetProperty_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasSD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasLD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasAD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasALD2P_lipschitzFree_iff_isLengthSpace`,
  `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasSD2P`,
  `Papers.arxiv_2604_05569.hasAD2P_lipschitzFree_iff_hasD2P`,
  `Papers.arxiv_2604_05569.hasALD2P_lipschitzFree_iff_hasLD2P`,
  `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasDaugavetProperty`.
* Section 1 separable perfect-Daugavet / `ADLD2P` obstruction (lines 124–129):
  `Papers.arxiv_2604_05569.separable_lipschitzFree_obstruction` (combining
  `LipschitzFree.exists_unique_norming_of_separableSpace`,
  `NormedSpace.not_hasADLD2P_lipschitzFree_of_separableSpace`, and
  `NormedSpace.not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace`).

## Formalization Notes

In Section 1, `[Nontrivial M]` is made explicit in `lipschitzFree_diameterTwo_tfae` (Theorem 1.1,
`main.tex:107-119`), `hasD2P_lipschitzFree_iff_isLengthSpace`,
`hasAD2P_lipschitzFree_iff_isLengthSpace`, and `separable_lipschitzFree_obstruction` (`main.tex`
lines `124-129`), because on a one-point metric space `LipschitzFree M p₀ = {0}` fails `HasD2P`
and `HasAD2P` (`lipschitzFree_subsingleton_contrast`) while vacuously satisfying the
slice-quantified and perfect-Daugavet properties. See `README.md#formalization-notes` and
`Papers.arxiv_2604_05569.ErrataWitnesses` for the two Section 2 path-ordering and ball-covering
discrepancies repaired in `Papers.arxiv_2604_05569.PathDecomposition`.
-/

public section

open Metric NormedSpace PaperLib.NormedSpace Set TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_2604_05569

section MainEquivalence

/-- **Main Equivalence (`arXiv:2604.05569`)**: for every nontrivial complete metric space
`M` and basepoint `p₀ : M`, the following eight assertions are equivalent:
1. `M` is a length space (`TauCeti.IsLengthSpace M`);
2. `LipschitzFree M p₀` has the Daugavet property (`HasDaugavetProperty`);
3. `LipschitzFree M p₀` has the strong diameter-two property (`HasSD2P`);
4. `LipschitzFree M p₀` has the diameter-two property (`HasD2P`);
5. `LipschitzFree M p₀` has the local diameter-two property (`HasLD2P`);
6. `LipschitzFree M p₀` has the attaining strong diameter-two property (`HasASD2P`);
7. `LipschitzFree M p₀` has the attaining diameter-two property (`HasAD2P`);
8. `LipschitzFree M p₀` has the attaining local diameter-two property (`HasALD2P`). -/
theorem lipschitzFree_diameterTwo_tfae {M : Type*} [MetricSpace M] [CompleteSpace M]
    [Nontrivial M] (p₀ : M) :
    List.TFAE
      [TauCeti.IsLengthSpace M,
       HasDaugavetProperty (LipschitzFree M p₀),
       HasSD2P (LipschitzFree M p₀),
       HasD2P (LipschitzFree M p₀),
       HasLD2P (LipschitzFree M p₀),
       HasASD2P (LipschitzFree M p₀),
       HasAD2P (LipschitzFree M p₀),
       HasALD2P (LipschitzFree M p₀)] := by
  have hNontrivF : Nontrivial (LipschitzFree M p₀) :=
    (LipschitzFree.nontrivial_lipschitzFree_iff p₀).mpr ‹_›
  tfae_have 1 → 2 := fun h ↦ @TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree M _ h p₀
  tfae_have 2 → 3 := HasDaugavetProperty.hasSD2P
  tfae_have 3 → 4 := fun h ↦ @HasSD2P.hasD2P _ _ _ hNontrivF h
  tfae_have 4 → 5 := HasD2P.hasLD2P
  tfae_have 5 → 1 := TauCeti.isLengthSpace_of_hasLD2P_lipschitzFree p₀
  tfae_have 1 → 6 := fun h ↦ @hasASD2P_lipschitzFree M _ h p₀
  tfae_have 6 → 7 := fun h ↦ @HasASD2P.hasAD2P _ _ _ hNontrivF h
  tfae_have 7 → 8 := HasAD2P.hasALD2P
  tfae_have 8 → 5 := HasALD2P.hasLD2P
  tfae_finish

/-- On any complete metric space `M` (including subsingleton spaces), `TauCeti.IsLengthSpace M` is
equivalent to each of the five slice-quantified Banach-space properties `HasDaugavetProperty`,
`HasSD2P`, `HasLD2P`, `HasASD2P`, and `HasALD2P` of `LipschitzFree M p₀`. -/
theorem lipschitzFree_sliceDiameterTwo_tfae {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    List.TFAE
      [TauCeti.IsLengthSpace M,
       HasDaugavetProperty (LipschitzFree M p₀),
       HasSD2P (LipschitzFree M p₀),
       HasLD2P (LipschitzFree M p₀),
       HasASD2P (LipschitzFree M p₀),
       HasALD2P (LipschitzFree M p₀)] := by
  tfae_have 1 → 2 := fun h ↦ @TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree M _ h p₀
  tfae_have 2 → 3 := HasDaugavetProperty.hasSD2P
  tfae_have 3 → 4 := HasSD2P.hasLD2P
  tfae_have 4 → 1 := TauCeti.isLengthSpace_of_hasLD2P_lipschitzFree p₀
  tfae_have 1 → 5 := fun h ↦ @hasASD2P_lipschitzFree M _ h p₀
  tfae_have 5 → 6 := HasASD2P.hasALD2P
  tfae_have 6 → 4 := HasALD2P.hasLD2P
  tfae_finish

/-- For a complete metric space `M`, `LipschitzFree M p₀` has the Daugavet property if and only if
`M` is a length space. -/
theorem hasDaugavetProperty_lipschitzFree_iff_isLengthSpace {M : Type*} [MetricSpace M]
    [CompleteSpace M] (p₀ : M) :
    HasDaugavetProperty (LipschitzFree M p₀) ↔ TauCeti.IsLengthSpace M :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 2 1

/-- For a complete metric space `M`, `LipschitzFree M p₀` has `HasSD2P` if and only if `M` is a
length space. -/
theorem hasSD2P_lipschitzFree_iff_isLengthSpace {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    HasSD2P (LipschitzFree M p₀) ↔ TauCeti.IsLengthSpace M :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 3 1

/-- For a nontrivial complete metric space `M`, `LipschitzFree M p₀` has `HasD2P` if and only if
`M` is a length space. -/
theorem hasD2P_lipschitzFree_iff_isLengthSpace {M : Type*} [MetricSpace M] [CompleteSpace M]
    [Nontrivial M] (p₀ : M) :
    HasD2P (LipschitzFree M p₀) ↔ TauCeti.IsLengthSpace M :=
  (lipschitzFree_diameterTwo_tfae p₀).out 4 1

/-- For a complete metric space `M`, `LipschitzFree M p₀` has `HasLD2P` if and only if `M` is a
length space. -/
theorem hasLD2P_lipschitzFree_iff_isLengthSpace {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    HasLD2P (LipschitzFree M p₀) ↔ TauCeti.IsLengthSpace M :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 4 1

/-- For a complete metric space `M`, `LipschitzFree M p₀` has `HasASD2P` if and only if `M` is a
length space. -/
theorem hasASD2P_lipschitzFree_iff_isLengthSpace {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    HasASD2P (LipschitzFree M p₀) ↔ TauCeti.IsLengthSpace M :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 5 1

/-- For a nontrivial complete metric space `M`, `LipschitzFree M p₀` has `HasAD2P` if and only if
`M` is a length space. -/
theorem hasAD2P_lipschitzFree_iff_isLengthSpace {M : Type*} [MetricSpace M] [CompleteSpace M]
    [Nontrivial M] (p₀ : M) :
    HasAD2P (LipschitzFree M p₀) ↔ TauCeti.IsLengthSpace M :=
  (lipschitzFree_diameterTwo_tfae p₀).out 7 1

/-- For a complete metric space `M`, `LipschitzFree M p₀` has `HasALD2P` if and only if `M` is a
length space. -/
theorem hasALD2P_lipschitzFree_iff_isLengthSpace {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    HasALD2P (LipschitzFree M p₀) ↔ TauCeti.IsLengthSpace M :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 6 1

/-- In Lipschitz-free spaces over complete metric spaces, `HasASD2P` coincides with `HasSD2P`. -/
theorem hasASD2P_lipschitzFree_iff_hasSD2P {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    HasASD2P (LipschitzFree M p₀) ↔ HasSD2P (LipschitzFree M p₀) :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 5 3

/-- In Lipschitz-free spaces over complete metric spaces, `HasAD2P` coincides with `HasD2P` (even
without a `[Nontrivial M]` hypothesis, since both fail on subsingletons). -/
theorem hasAD2P_lipschitzFree_iff_hasD2P {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    HasAD2P (LipschitzFree M p₀) ↔ HasD2P (LipschitzFree M p₀) := by
  by_cases hM : Nontrivial M
  · exact (lipschitzFree_diameterTwo_tfae p₀).out 7 4
  · rw [not_nontrivial_iff_subsingleton] at hM
    have hSub : Subsingleton (LipschitzFree M p₀) := by
      rw [← not_nontrivial_iff_subsingleton, LipschitzFree.nontrivial_lipschitzFree_iff,
        not_nontrivial_iff_subsingleton]
      exact hM
    exact ⟨HasAD2P.hasD2P, fun hD ↦ False.elim (@not_hasD2P_of_subsingleton _ _ _ hSub hD)⟩

/-- In Lipschitz-free spaces over complete metric spaces, `HasALD2P` coincides with `HasLD2P`. -/
theorem hasALD2P_lipschitzFree_iff_hasLD2P {M : Type*} [MetricSpace M] [CompleteSpace M]
    (p₀ : M) :
    HasALD2P (LipschitzFree M p₀) ↔ HasLD2P (LipschitzFree M p₀) :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 6 4

/-- Partial positive answer to Ciaci--Langemets--Lissitsin Question 6.10 for Lipschitz-free spaces
over complete metric spaces: `LipschitzFree M p₀` has `HasASD2P` if and only if it has the
Daugavet property. -/
theorem hasASD2P_lipschitzFree_iff_hasDaugavetProperty {M : Type*} [MetricSpace M]
    [CompleteSpace M] (p₀ : M) :
    HasASD2P (LipschitzFree M p₀) ↔ HasDaugavetProperty (LipschitzFree M p₀) :=
  (lipschitzFree_sliceDiameterTwo_tfae p₀).out 5 2

/-- Subsingleton contrast: when `M` is a subsingleton metric space, `M` is a length space and
`LipschitzFree M p₀` satisfies `HasDaugavetProperty`, `HasSD2P`, `HasLD2P`, `HasASD2P`, and
`HasALD2P` (as the dual unit sphere is empty), whereas `HasD2P` and `HasAD2P` fail because the
closed unit ball `{0}` is a nonempty weakly open subset of diameter `0 ≠ 2`. -/
theorem lipschitzFree_subsingleton_contrast {M : Type*} [MetricSpace M] [Subsingleton M]
    (p₀ : M) :
    TauCeti.IsLengthSpace M ∧
    HasDaugavetProperty (LipschitzFree M p₀) ∧
    HasSD2P (LipschitzFree M p₀) ∧
    HasLD2P (LipschitzFree M p₀) ∧
    HasASD2P (LipschitzFree M p₀) ∧
    HasALD2P (LipschitzFree M p₀) ∧
    ¬ HasD2P (LipschitzFree M p₀) ∧
    ¬ HasAD2P (LipschitzFree M p₀) := by
  have hLen : TauCeti.IsLengthSpace M := by
    refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc ↦ ?_
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    rw [edist_self] at hc
    refine ⟨fun _ ↦ x, (TauCeti.isGeodesicSegment_const x).isCurveJoining, ?_⟩
    simpa [(TauCeti.isGeodesicSegment_const x).eVariationOn_eq] using hc
  have hSub : Subsingleton (LipschitzFree M p₀) := by
    rw [← not_nontrivial_iff_subsingleton, LipschitzFree.nontrivial_lipschitzFree_iff,
      not_nontrivial_iff_subsingleton]
    infer_instance
  have hASD : HasASD2P (LipschitzFree M p₀) := @hasASD2P_of_subsingleton _ _ _ hSub
  have hDaug : HasDaugavetProperty (LipschitzFree M p₀) :=
    @TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree M _ hLen p₀
  have hNotD2P : ¬ HasD2P (LipschitzFree M p₀) := @not_hasD2P_of_subsingleton _ _ _ hSub
  exact ⟨hLen, hDaug, hASD.hasSD2P, hASD.hasALD2P.hasLD2P, hASD, hASD.hasALD2P,
    hNotD2P, fun hAD ↦ hNotD2P hAD.hasD2P⟩

end MainEquivalence

section SeparableObstruction

/-- For every nontrivial separable metric space `M` and basepoint `p₀ : M`, there exists a
norm-one vector `μ` in `LipschitzFree M p₀` whose unique norming functional on the unit sphere of
`LipZeroMap M p₀ ℝ` is `LipZeroMap.distSubSMul (o := p₀) p₀ 1`, and consequently
`LipschitzFree M p₀` satisfies neither `HasADLD2P` nor `HasPerfectDaugavetProperty`. -/
theorem separable_lipschitzFree_obstruction {M : Type*} [MetricSpace M] [SeparableSpace M]
    [Nontrivial M] (p₀ : M) :
    (∃ μ ∈ Metric.sphere (0 : LipschitzFree M p₀) 1,
      ((μ : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ))
          (LipZeroMap.distSubSMul (o := p₀) p₀ (1 : ℝ)) = 1 ∧
        ∀ f ∈ Metric.sphere (0 : LipZeroMap M p₀ ℝ) 1,
          ((μ : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) f = 1 →
            f = LipZeroMap.distSubSMul (o := p₀) p₀ (1 : ℝ)) ∧
    ¬ HasADLD2P (LipschitzFree M p₀) ∧
    ¬ HasPerfectDaugavetProperty (LipschitzFree M p₀) :=
  ⟨LipschitzFree.exists_unique_norming_of_separableSpace p₀,
   not_hasADLD2P_lipschitzFree_of_separableSpace p₀,
   not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace p₀⟩

end SeparableObstruction

section IntendedDomainWitnesses

/-- Concrete intended-domain witness on the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:
`EuclideanSpace ℝ (Fin 2)` is a nontrivial complete separable length space whose Lipschitz-free
space simultaneously satisfies `HasDaugavetProperty`, `HasSD2P`, `HasD2P`, `HasLD2P`, `HasASD2P`,
`HasAD2P`, and `HasALD2P`, contains a square point in every convex combination of slices, and
fails both `HasADLD2P` and `HasPerfectDaugavetProperty`. -/
theorem intendedDomain_euclideanPlane_witness :
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧
    SeparableSpace (EuclideanSpace ℝ (Fin 2)) ∧
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 2)) ∧
    HasDaugavetProperty (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    HasSD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    HasD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    HasLD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    HasASD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    HasAD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    HasALD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    (∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ f : Fin n → StrongDual ℝ (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀),
        (∀ i,
          f i ∈ Metric.sphere (0 : StrongDual ℝ (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀)) 1) →
        ∀ α : Fin n → ℝ, (∀ i, 0 < α i) →
          ∃ x ∈ convexCombSlices n w f α, IsSquarePoint x) ∧
    ¬ HasADLD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) ∧
    ¬ HasPerfectDaugavetProperty (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) := by
  intro p₀
  have hLen : TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hASD : HasASD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) :=
    hasASD2P_lipschitzFree p₀
  have hNontrivF : Nontrivial (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) :=
    (LipschitzFree.nontrivial_lipschitzFree_iff p₀).mpr inferInstance
  have hAD2P : HasAD2P (LipschitzFree (EuclideanSpace ℝ (Fin 2)) p₀) :=
    @HasASD2P.hasAD2P _ _ _ hNontrivF hASD
  exact ⟨inferInstance, inferInstance, inferInstance, hLen,
    TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree p₀,
    hASD.hasSD2P, hAD2P.hasD2P, hASD.hasALD2P.hasLD2P,
    hASD, hAD2P, hASD.hasALD2P,
    fun _ hn _ hw₀ hw₁ _ hf _ hα ↦
      exists_isSquarePoint_convexCombSlices_lipschitzFree p₀ hn hw₀ hw₁ hf hα,
    not_hasADLD2P_lipschitzFree_of_separableSpace p₀,
    not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace p₀⟩

/-- Concrete infinite-dimensional intended-domain witness on the real sequence Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`: it is an infinite-dimensional complete separable length space whose
Lipschitz-free space satisfies `HasDaugavetProperty`, `HasASD2P`, `HasAD2P`, and `HasALD2P`, while
failing `HasADLD2P` and `HasPerfectDaugavetProperty`. -/
theorem intendedDomain_hilbertSeq_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let p₀ : H := 0
    CompleteSpace H ∧
    SeparableSpace H ∧
    Nontrivial H ∧
    TauCeti.IsLengthSpace H ∧
    HasDaugavetProperty (LipschitzFree H p₀) ∧
    HasASD2P (LipschitzFree H p₀) ∧
    HasAD2P (LipschitzFree H p₀) ∧
    HasALD2P (LipschitzFree H p₀) ∧
    ¬ HasADLD2P (LipschitzFree H p₀) ∧
    ¬ HasPerfectDaugavetProperty (LipschitzFree H p₀) := by
  intro H p₀
  have hSep : SeparableSpace H := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hNontrivH : Nontrivial H := by
    refine ⟨⟨lp.single 2 (0 : ℕ) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have hnorm := congrArg norm h
    rw [lp.norm_single (by simp : 0 < (2 : ℝ≥0∞)), norm_one, norm_zero] at hnorm
    exact one_ne_zero hnorm
  have hASD : HasASD2P (LipschitzFree H p₀) :=
    hasASD2P_lipschitzFree p₀
  have hNontrivF : Nontrivial (LipschitzFree H p₀) :=
    (LipschitzFree.nontrivial_lipschitzFree_iff p₀).mpr hNontrivH
  have hAD2P : HasAD2P (LipschitzFree H p₀) := @HasASD2P.hasAD2P _ _ _ hNontrivF hASD
  exact ⟨inferInstance, hSep, hNontrivH, inferInstance,
    TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree p₀,
    hASD, hAD2P, hASD.hasALD2P,
    @not_hasADLD2P_lipschitzFree_of_separableSpace H _ hSep hNontrivH p₀,
    @not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace H _ hSep hNontrivH p₀⟩

/-- Concrete non-length complete metric witness on `ℤ`: `ℤ` is a nontrivial complete metric space
that is not a length space, and `LipschitzFree ℤ (0 : ℤ)` simultaneously fails
`HasDaugavetProperty`, `HasSD2P`, `HasD2P`, `HasLD2P`, `HasASD2P`, `HasAD2P`, and `HasALD2P`. -/
theorem intendedDomain_integers_counterwitness :
    CompleteSpace ℤ ∧
    Nontrivial ℤ ∧
    ¬ TauCeti.IsLengthSpace ℤ ∧
    ¬ HasDaugavetProperty (LipschitzFree ℤ (0 : ℤ)) ∧
    ¬ HasSD2P (LipschitzFree ℤ (0 : ℤ)) ∧
    ¬ HasD2P (LipschitzFree ℤ (0 : ℤ)) ∧
    ¬ HasLD2P (LipschitzFree ℤ (0 : ℤ)) ∧
    ¬ HasASD2P (LipschitzFree ℤ (0 : ℤ)) ∧
    ¬ HasAD2P (LipschitzFree ℤ (0 : ℤ)) ∧
    ¬ HasALD2P (LipschitzFree ℤ (0 : ℤ)) := by
  have hNotLD2P : ¬ HasLD2P (LipschitzFree ℤ (0 : ℤ)) := not_hasLD2P_lipschitzFree_int
  have hNotLen : ¬ TauCeti.IsLengthSpace ℤ :=
    fun h ↦ hNotLD2P ((hasLD2P_lipschitzFree_iff_isLengthSpace (0 : ℤ)).mpr h)
  exact ⟨inferInstance, inferInstance, hNotLen,
    fun h ↦ hNotLD2P h.hasLD2P,
    fun h ↦ hNotLD2P h.hasLD2P,
    fun h ↦ hNotLD2P h.hasLD2P,
    hNotLD2P,
    fun h ↦ hNotLD2P h.hasALD2P.hasLD2P,
    fun h ↦ hNotLD2P h.hasALD2P.hasLD2P,
    fun h ↦ hNotLD2P h.hasLD2P⟩

end IntendedDomainWitnesses

end Papers.arxiv_2604_05569
