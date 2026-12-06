module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Jablonowski, "Squarefree Matrix
   Formulas for the CWR Invariant of Alternating Knots and Links", arXiv:2608.06372,
   https://arxiv.org/abs/2608.06372. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PDCode.Benchmarks
public import PaperLib.KnotTheory.PDCode.TaitGraph.Benchmarks
public import PaperLib.KnotTheory.PDCode.TaitGraph.Invariance
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Defs
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.PDCode.TaitGraph.Trace

/-!
# The $CWR$ Link Invariant and Low-Order Matrix Formulas

This module formalizes Section 2 of Michał Jabłonowski, *Squarefree Matrix Formulas for the CWR
Invariant of Alternating Knots and Links* (`arXiv:2608.06372`,
`p19_grmat_17d.tex`, lines 344–703):

1. **Reduced alternating non-split link diagrams and link carrier**: defines
   `IsReducedAlternatingLinkDiagram` on `TauCeti.OrientedPDCode n`, the diagram subtype
   `AlternatingLinkDiagram`, its Reidemeister equivalence setoid `alternatingLinkSetoid`, the
   quotient carrier `AlternatingLink`, the presentation predicate `AlternatingLink.Presents`, and
   concrete alternating links (`unknotLink`, `trefoilLink`, `mirrorTrefoilLink`,
   `hopfAlternatingLink`, `figureEightAlternatingLink`), proving chirality separation
   `trefoilLink ≠ mirrorTrefoilLink`.
2. **Link-level $CWR$, $WRP$, crossing number, writhe, mirror, and reversal invariants**: lifts
   `cbLink`, `cwLink`, `cwr`, `cwrRat`, `wrp`, `crossingNumber`, `writhe`, `mirrorLink`,
   `reverseLink`, and the trailing-zero-trimmed finite sequence `cwrTrimmed` to `AlternatingLink`.
   Well-definedness of `crossingNumber` is proved unconditionally under standard Lean axioms via
   Kauffman–Murasugi–Thistlethwaite crossing-minimality; well-definedness of `cbLink`, `cwLink`,
   `cwr`, `wrp`, `writhe`, and `cwrTrimmed` invokes the published Reidemeister invariance
   megatheorem `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv`.
3. **Structural formulas, differential evaluations, and low-order trace identities**: establishes
   diagram-pair and orientation-reversal invariance, partial-derivative recovery of
   `crossingNumber` and `writhe` from $CB_2$ and $CW_2$, the $WRP$-from-$CWR$ summation formula,
   the mirror-image variable/color swap law, and both integral ($\mathbb{Z}[w, r]$) and rational
   ($\mathbb{Q}[w, r]$) trace formulas for $CWR_2$ and $CWR_3$, together with explicit evaluations
   on the right-handed trefoil.

## Main declarations

* `Papers.arxiv_2608_06372.IsReducedAlternatingLinkDiagram`,
  `Papers.arxiv_2608_06372.AlternatingLinkDiagram`,
  `Papers.arxiv_2608_06372.alternatingLinkSetoid`,
  `Papers.arxiv_2608_06372.AlternatingLink`,
  `Papers.arxiv_2608_06372.AlternatingLink.ofDiagram`,
  `Papers.arxiv_2608_06372.AlternatingLink.Presents`.
* `Papers.arxiv_2608_06372.unknotLink`, `Papers.arxiv_2608_06372.trefoilLink`,
  `Papers.arxiv_2608_06372.mirrorTrefoilLink`,
  `Papers.arxiv_2608_06372.hopfAlternatingLink`,
  `Papers.arxiv_2608_06372.figureEightAlternatingLink`,
  `Papers.arxiv_2608_06372.trefoilLink_ne_mirrorTrefoilLink`.
* `Papers.arxiv_2608_06372.cbLink`, `Papers.arxiv_2608_06372.cwLink`,
  `Papers.arxiv_2608_06372.cwr`, `Papers.arxiv_2608_06372.polyIntToRat`,
  `Papers.arxiv_2608_06372.cbLinkRat`, `Papers.arxiv_2608_06372.cwLinkRat`,
  `Papers.arxiv_2608_06372.cwrRat`, `Papers.arxiv_2608_06372.wrp`,
  `Papers.arxiv_2608_06372.crossingNumber`, `Papers.arxiv_2608_06372.writhe`,
  `Papers.arxiv_2608_06372.mirrorLink`, `Papers.arxiv_2608_06372.reverseLink`,
  `Papers.arxiv_2608_06372.cwrTrimmed`.
* `Papers.arxiv_2608_06372.cwrPair_eq_of_presents`,
  `Papers.arxiv_2608_06372.eval_pderiv_add_cbLink_two`,
  `Papers.arxiv_2608_06372.eval_pderiv_sub_cbLink_two`,
  `Papers.arxiv_2608_06372.wrp_eq_sum_of_crossingNumber_add_two_le`,
  `Papers.arxiv_2608_06372.cwr_mirrorLink`,
  `Papers.arxiv_2608_06372.two_mul_cwr_two_eq_trace_of_presents`,
  `Papers.arxiv_2608_06372.six_mul_cwr_three_eq_trace_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_two_eq_half_trace_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_three_eq_sixth_trace_of_presents`.

## Source correspondence

Corresponds to `p19_grmat_17d.tex` (`arXiv:2608.06372`),
Section 2 (`\label{sec:cwr-background}`, lines 344–703):
* Definitions (lines 349–460): `IsReducedAlternatingLinkDiagram`, `AlternatingLink`, `cbLink`,
  `cwLink`, `cwr`, `cwrTrimmed`.
* Theorem 2.4 (`\label{thm:cwr-invariance}`, lines 466–477):
  `cwrPair_eq_of_isReducedAlternatingLinkDiagram`, `cwrPair_eq_of_presents`,
  `cwr_eq_cwrPair_of_presents`, `cwr_reverseLink`, `cwrTrimmed_reverseLink`.
* Remark 2.6 (`\label{rem:cr-writhe}`, lines 511–529): `eval_pderiv_add_cbLink_two`,
  `eval_pderiv_sub_cbLink_two`, `eval_pderiv_add_cwLink_two`, `eval_pderiv_sub_cwLink_two`.
* Equation (2.1) (`\label{eq:wrp-cwr}`, lines 569–589): `wrp_eq_sum_of_crossingNumber_add_two_le`,
  `wrp_eq_sum_faceCount_of_presents`, `cwrTrimmed_trefoilLink`, `wrp_trefoilLink`.
* Equation (2.2) (`\label{eq:mirror-cwr}`, lines 618–629): `cbLink_mirrorLink`, `cwLink_mirrorLink`,
  `cwr_mirrorLink`, `wrp_mirrorLink`.
* Proposition 2.10 (`\label{prop:cwr23}`, lines 676–694): `two_mul_cwr_two_eq_trace_of_presents`,
  `six_mul_cwr_three_eq_trace_of_presents`, `cwrRat_two_eq_half_trace_of_presents`,
  `cwrRat_three_eq_sixth_trace_of_presents`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open TauCeti KnotTheory

/-! ### 1. Reduced Alternating Non-Split Link Diagrams and the `AlternatingLink` Carrier -/

/-- An oriented diagram code `D : TauCeti.OrientedPDCode n` is a reduced alternating non-split link
diagram when it is planar, alternating, reduced (no nugatory crossings), non-split, and has at least
one link component. -/
def IsReducedAlternatingLinkDiagram {n : ℕ} (D : OrientedPDCode n) : Prop :=
  D.toPDCode.IsPlanar ∧ D.toPDCode.IsAlternating ∧ D.toPDCode.IsReduced ∧
    D.toPDCode.IsNonSplitDiagram ∧ 0 < D.componentCount

/-- Definitional unfolding of `IsReducedAlternatingLinkDiagram`. -/
theorem isReducedAlternatingLinkDiagram_def {n : ℕ} (D : OrientedPDCode n) :
    IsReducedAlternatingLinkDiagram D =
      (D.toPDCode.IsPlanar ∧ D.toPDCode.IsAlternating ∧ D.toPDCode.IsReduced ∧
        D.toPDCode.IsNonSplitDiagram ∧ 0 < D.componentCount) := by
  rfl

/-- Logical characterization of `IsReducedAlternatingLinkDiagram`. -/
@[simp, grind =]
theorem isReducedAlternatingLinkDiagram_iff {n : ℕ} {D : OrientedPDCode n} :
    IsReducedAlternatingLinkDiagram D ↔
      D.toPDCode.IsPlanar ∧ D.toPDCode.IsAlternating ∧ D.toPDCode.IsReduced ∧
        D.toPDCode.IsNonSplitDiagram ∧ 0 < D.componentCount := by
  rfl

/-- Planarity projection from `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.isPlanar {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : D.toPDCode.IsPlanar :=
  hD.1

/-- Alternating projection from `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.isAlternating {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : D.toPDCode.IsAlternating :=
  hD.2.1

/-- Reducedness projection from `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.isReduced {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : D.toPDCode.IsReduced :=
  hD.2.2.1

/-- Non-splitness projection from `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.isNonSplitDiagram {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : D.toPDCode.IsNonSplitDiagram :=
  hD.2.2.2.1

/-- Positive component-count projection from `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.componentCount_pos {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : 0 < D.componentCount :=
  hD.2.2.2.2

/-- Any reduced alternating non-split diagram with `n` crossings has at most `n + 2` faces. -/
theorem IsReducedAlternatingLinkDiagram.faceCount_le {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : D.toPDCode.faceCount ≤ n + 2 := by
  have hle := D.toPDCode.faceCount_le
  have hmono := hD.isNonSplitDiagram.card_monodromyOrbit_le_one
  omega

/-- Mirror reflection preserves `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.mirror {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : IsReducedAlternatingLinkDiagram D.mirror := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [D.mirror_toPDCode, PDCode.isPlanar_mirror]; exact hD.isPlanar
  · rw [D.mirror_toPDCode, PDCode.isAlternating_mirror_iff]; exact hD.isAlternating
  · rw [D.mirror_toPDCode, PDCode.isReduced_mirror_iff]; exact hD.isReduced
  · rw [D.mirror_toPDCode, PDCode.isNonSplitDiagram_mirror_iff]; exact hD.isNonSplitDiagram
  · rw [D.mirror_toPDCode, PDCode.componentCount_mirror]; exact hD.componentCount_pos

/-- Mirror reflection preserves and reflects `IsReducedAlternatingLinkDiagram`. -/
theorem isReducedAlternatingLinkDiagram_mirror_iff {n : ℕ} (D : OrientedPDCode n) :
    IsReducedAlternatingLinkDiagram D.mirror ↔ IsReducedAlternatingLinkDiagram D :=
  ⟨fun h ↦ by simpa using h.mirror, IsReducedAlternatingLinkDiagram.mirror⟩

/-- Global orientation reversal preserves `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.reverse {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) : IsReducedAlternatingLinkDiagram D.reverse := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [D.reverse_toPDCode]; exact hD.isPlanar
  · rw [D.reverse_toPDCode]; exact hD.isAlternating
  · rw [D.reverse_toPDCode]; exact hD.isReduced
  · rw [D.reverse_toPDCode]; exact hD.isNonSplitDiagram
  · rw [D.reverse_toPDCode]; exact hD.componentCount_pos

/-- Global orientation reversal preserves and reflects `IsReducedAlternatingLinkDiagram`. -/
theorem isReducedAlternatingLinkDiagram_reverse_iff {n : ℕ} (D : OrientedPDCode n) :
    IsReducedAlternatingLinkDiagram D.reverse ↔ IsReducedAlternatingLinkDiagram D :=
  ⟨fun h ↦ by simpa using h.reverse, IsReducedAlternatingLinkDiagram.reverse⟩

/-- Relabelling half-edges and crossings preserves `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.relabel {n m : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : IsReducedAlternatingLinkDiagram (D.relabel half cross) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [D.relabel_toPDCode, PDCode.isPlanar_relabel]; exact hD.isPlanar
  · rw [D.relabel_toPDCode, PDCode.isAlternating_relabel_iff]; exact hD.isAlternating
  · rw [D.relabel_toPDCode, PDCode.isReduced_relabel_iff]; exact hD.isReduced
  · rw [D.relabel_toPDCode, PDCode.isNonSplitDiagram_relabel_iff]; exact hD.isNonSplitDiagram
  · rw [D.relabel_toPDCode, PDCode.componentCount_relabel]; exact hD.componentCount_pos

/-- Relabelling half-edges and crossings preserves and reflects
`IsReducedAlternatingLinkDiagram`. -/
theorem isReducedAlternatingLinkDiagram_relabel_iff {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    IsReducedAlternatingLinkDiagram (D.relabel half cross) ↔ IsReducedAlternatingLinkDiagram D := by
  simp only [isReducedAlternatingLinkDiagram_iff, D.relabel_toPDCode, PDCode.isPlanar_relabel,
    PDCode.isAlternating_relabel_iff, PDCode.isReduced_relabel_iff,
    PDCode.isNonSplitDiagram_relabel_iff, PDCode.componentCount_relabel]

/-- Rotating the starting slot at a crossing preserves `IsReducedAlternatingLinkDiagram`. -/
theorem IsReducedAlternatingLinkDiagram.rotateCrossing {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) (j : Fin n) :
    IsReducedAlternatingLinkDiagram (D.rotateCrossing j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [D.toPDCode_rotateCrossing, PDCode.isPlanar_rotateCrossing]; exact hD.isPlanar
  · rw [D.toPDCode_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff]; exact hD.isAlternating
  · rw [D.toPDCode_rotateCrossing, PDCode.isReduced_rotateCrossing_iff]; exact hD.isReduced
  · rw [D.toPDCode_rotateCrossing, PDCode.isNonSplitDiagram_rotateCrossing_iff]
    exact hD.isNonSplitDiagram
  · rw [D.toPDCode_rotateCrossing, PDCode.componentCount_rotateCrossing]
    exact hD.componentCount_pos

/-- Rotating the starting slot at a crossing preserves and reflects
`IsReducedAlternatingLinkDiagram`. -/
theorem isReducedAlternatingLinkDiagram_rotateCrossing_iff {n : ℕ} (D : OrientedPDCode n)
    (j : Fin n) :
    IsReducedAlternatingLinkDiagram (D.rotateCrossing j) ↔ IsReducedAlternatingLinkDiagram D := by
  simp only [isReducedAlternatingLinkDiagram_iff, D.toPDCode_rotateCrossing,
    PDCode.isPlanar_rotateCrossing, PDCode.isAlternating_rotateCrossing_iff,
    PDCode.isReduced_rotateCrossing_iff, PDCode.isNonSplitDiagram_rotateCrossing_iff,
    PDCode.componentCount_rotateCrossing]

/-- The crossing-free unknot diagram `OrientedPDCode.unknot o` is a reduced alternating non-split
link diagram. -/
theorem isReducedAlternatingLinkDiagram_unknot (o : Bool) :
    IsReducedAlternatingLinkDiagram (OrientedPDCode.unknot o) := by
  rcases OrientedPDCode.isPlanarKnot_iff.mp (isPlanarKnot_unknot o) with ⟨hPlan, hc⟩
  exact ⟨hPlan, PDCode.isAlternating_of_zero _, PDCode.isReduced_of_zero _,
    PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc), by omega⟩

/-- The standard `3`-crossing right-handed trefoil diagram `rightHandedTrefoilPDCode` is a reduced
alternating non-split link diagram. -/
theorem isReducedAlternatingLinkDiagram_rightHandedTrefoil :
    IsReducedAlternatingLinkDiagram rightHandedTrefoilPDCode := by
  rcases OrientedPDCode.isPlanarKnot_iff.mp isPlanarKnot_rightHandedTrefoilPDCode with ⟨hPlan, hc⟩
  exact ⟨hPlan, PDCode.isAlternating_rightHandedTrefoilPDCode,
    PDCode.isReduced_rightHandedTrefoilPDCode,
    PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc), by omega⟩

/-- The `3`-crossing left-handed trefoil diagram `rightHandedTrefoilPDCode.mirror` is a reduced
alternating non-split link diagram. -/
theorem isReducedAlternatingLinkDiagram_mirror_rightHandedTrefoil :
    IsReducedAlternatingLinkDiagram rightHandedTrefoilPDCode.mirror :=
  isReducedAlternatingLinkDiagram_rightHandedTrefoil.mirror

/-- The `2`-crossing `2`-component Hopf link diagram `OrientedPDCode.hopfLinkPDCode` is a reduced
alternating non-split link diagram. -/
theorem isReducedAlternatingLinkDiagram_hopfLink :
    IsReducedAlternatingLinkDiagram OrientedPDCode.hopfLinkPDCode := by
  have hConn : OrientedPDCode.hopfLinkPDCode.toPDCode.IsNonSplitDiagram := by
    rw [PDCode.isNonSplitDiagram_iff]
    have hfp := (PDCode.isPlanar_iff_faceCount_eq _).mp OrientedPDCode.isPlanar_hopfLinkPDCode
    rw [OrientedPDCode.faceCount_hopfLinkPDCode] at hfp
    have hc0 : OrientedPDCode.hopfLinkPDCode.toPDCode.crossinglessComponentCount = 0 :=
      OrientedPDCode.crossinglessComponentCount_hopfLinkPDCode
    omega
  refine ⟨OrientedPDCode.isPlanar_hopfLinkPDCode, OrientedPDCode.isAlternating_hopfLinkPDCode,
    OrientedPDCode.isReduced_hopfLinkPDCode, hConn, ?_⟩
  rw [OrientedPDCode.componentCount_hopfLinkPDCode]
  decide

/-- The `4`-crossing figure-eight knot diagram `OrientedPDCode.figureEightPDCode` is a reduced
alternating non-split link diagram. -/
theorem isReducedAlternatingLinkDiagram_figureEight :
    IsReducedAlternatingLinkDiagram OrientedPDCode.figureEightPDCode := by
  have hc : OrientedPDCode.figureEightPDCode.toPDCode.componentCount = 1 :=
    OrientedPDCode.componentCount_figureEightPDCode
  exact ⟨OrientedPDCode.isPlanar_figureEightPDCode, OrientedPDCode.isAlternating_figureEightPDCode,
    OrientedPDCode.isReduced_figureEightPDCode,
    PDCode.IsNonSplitDiagram.of_componentCount_le_one (le_of_eq hc), by omega⟩

/-- Subtype of oriented diagram codes across all crossing counts satisfying
`IsReducedAlternatingLinkDiagram`. -/
abbrev AlternatingLinkDiagram : Type :=
  {d : Σ n, OrientedPDCode n // IsReducedAlternatingLinkDiagram d.2}

/-- Definitional unfolding of `AlternatingLinkDiagram`. -/
theorem alternatingLinkDiagram_def :
    AlternatingLinkDiagram =
      {d : Σ n, OrientedPDCode n // IsReducedAlternatingLinkDiagram d.2} := by
  rfl

/-- Reidemeister equivalence setoid on `AlternatingLinkDiagram`. -/
@[expose]
def alternatingLinkSetoid : Setoid AlternatingLinkDiagram where
  r d₁ d₂ := d₁.1.2.ReidemeisterEquiv d₂.1.2
  iseqv :=
    { refl := fun d ↦ OrientedPDCode.ReidemeisterEquiv.refl d.1.2
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Equivalence relation characterization for `alternatingLinkSetoid`. -/
@[simp, grind =]
theorem alternatingLinkSetoid_rel (d₁ d₂ : AlternatingLinkDiagram) :
    alternatingLinkSetoid.r d₁ d₂ ↔ d₁.1.2.ReidemeisterEquiv d₂.1.2 := by
  rfl

/-- Oriented non-split alternating links as Reidemeister equivalence classes of reduced alternating
non-split planar link diagrams. -/
@[expose]
def AlternatingLink : Type :=
  Quotient alternatingLinkSetoid

/-- Definitional unfolding of `AlternatingLink`. -/
theorem alternatingLink_def : AlternatingLink = Quotient alternatingLinkSetoid := by
  rfl

/-- Constructs the `AlternatingLink` represented by a reduced alternating non-split diagram `D`. -/
def AlternatingLink.ofDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) : AlternatingLink :=
  Quotient.mk alternatingLinkSetoid ⟨⟨n, D⟩, hD⟩

/-- Definitional unfolding of `AlternatingLink.ofDiagram`. -/
theorem AlternatingLink.ofDiagram_def {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) :
    AlternatingLink.ofDiagram D hD = Quotient.mk alternatingLinkSetoid ⟨⟨n, D⟩, hD⟩ := by
  rfl

/-- Two reduced alternating non-split link diagrams determine the same `AlternatingLink` if and
only if they are Reidemeister equivalent. -/
@[simp]
theorem AlternatingLink.ofDiagram_eq_iff {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} {hD₁ : IsReducedAlternatingLinkDiagram D₁}
    {hD₂ : IsReducedAlternatingLinkDiagram D₂} :
    AlternatingLink.ofDiagram D₁ hD₁ = AlternatingLink.ofDiagram D₂ hD₂ ↔
      D₁.ReidemeisterEquiv D₂ := by
  exact Quotient.eq

/-- Quotient induction principle for `AlternatingLink`. -/
theorem AlternatingLink.ind {motive : AlternatingLink → Prop}
    (ofDiagram : ∀ {n : ℕ} (D : OrientedPDCode n) (hD : IsReducedAlternatingLinkDiagram D),
      motive (AlternatingLink.ofDiagram D hD))
    (L : AlternatingLink) : motive L :=
  Quotient.ind (fun d ↦ ofDiagram d.1.2 d.2) L

/-- Predicate stating that `D` is a reduced alternating non-split diagram representing the oriented
link `L`. -/
def AlternatingLink.Presents {n : ℕ} (D : OrientedPDCode n) (L : AlternatingLink) : Prop :=
  ∃ hD : IsReducedAlternatingLinkDiagram D, AlternatingLink.ofDiagram D hD = L

/-- Definitional unfolding of `AlternatingLink.Presents`. -/
theorem AlternatingLink.presents_def {n : ℕ} (D : OrientedPDCode n) (L : AlternatingLink) :
    AlternatingLink.Presents D L =
      (∃ hD : IsReducedAlternatingLinkDiagram D, AlternatingLink.ofDiagram D hD = L) := by
  rfl

/-- Logical characterization of `AlternatingLink.Presents`. -/
@[simp, grind =]
theorem AlternatingLink.presents_iff {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink} :
    AlternatingLink.Presents D L ↔
      ∃ hD : IsReducedAlternatingLinkDiagram D, AlternatingLink.ofDiagram D hD = L := by
  rfl

/-- Every diagram presenting `L` satisfies `IsReducedAlternatingLinkDiagram`. -/
theorem AlternatingLink.Presents.isReducedAlternatingLinkDiagram {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (h : AlternatingLink.Presents D L) :
    IsReducedAlternatingLinkDiagram D :=
  h.choose

/-- Reconstructing `L` from a presenting diagram `D`. -/
theorem AlternatingLink.Presents.ofDiagram_eq {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (h : AlternatingLink.Presents D L) :
    AlternatingLink.ofDiagram D h.isReducedAlternatingLinkDiagram = L :=
  h.choose_spec

/-- Every reduced alternating non-split diagram presents `AlternatingLink.ofDiagram D hD`. -/
theorem AlternatingLink.presents_ofDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) :
    AlternatingLink.Presents D (AlternatingLink.ofDiagram D hD) :=
  ⟨hD, rfl⟩

/-- Every `AlternatingLink` admits a presenting reduced alternating non-split diagram. -/
theorem AlternatingLink.exists_presents (L : AlternatingLink) :
    ∃ (n : ℕ) (D : OrientedPDCode n), AlternatingLink.Presents D L := by
  induction L using AlternatingLink.ind with
  | @ofDiagram n D hD => exact ⟨n, D, hD, rfl⟩

/-- Any two reduced alternating non-split diagrams presenting the same `AlternatingLink` are
Reidemeister equivalent. -/
theorem AlternatingLink.reidemeisterEquiv_of_presents {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} {L : AlternatingLink}
    (h₁ : AlternatingLink.Presents D₁ L) (h₂ : AlternatingLink.Presents D₂ L) :
    D₁.ReidemeisterEquiv D₂ := by
  rcases h₁ with ⟨hD₁, rfl⟩
  rcases h₂ with ⟨hD₂, heq⟩
  exact AlternatingLink.ofDiagram_eq_iff.mp heq.symm

/-- Transporting `AlternatingLink.Presents` across Reidemeister equivalence to another reduced
alternating non-split diagram. -/
theorem AlternatingLink.presents_of_reidemeisterEquiv {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} {L : AlternatingLink} (h₁ : AlternatingLink.Presents D₁ L)
    (hD₂ : IsReducedAlternatingLinkDiagram D₂) (hEq : D₁.ReidemeisterEquiv D₂) :
    AlternatingLink.Presents D₂ L := by
  rcases h₁ with ⟨hD₁, rfl⟩
  exact ⟨hD₂, AlternatingLink.ofDiagram_eq_iff.mpr hEq.symm⟩

/-- The oriented unknot in `AlternatingLink` with orientation `o`. -/
def unknotLink (o : Bool) : AlternatingLink :=
  AlternatingLink.ofDiagram (OrientedPDCode.unknot o) (isReducedAlternatingLinkDiagram_unknot o)

/-- Definitional unfolding of `unknotLink`. -/
theorem unknotLink_def (o : Bool) :
    unknotLink o =
      AlternatingLink.ofDiagram (OrientedPDCode.unknot o)
        (isReducedAlternatingLinkDiagram_unknot o) := by
  rfl

/-- The oriented right-handed trefoil knot $K3a1$ in `AlternatingLink`. -/
def trefoilLink : AlternatingLink :=
  AlternatingLink.ofDiagram rightHandedTrefoilPDCode
    isReducedAlternatingLinkDiagram_rightHandedTrefoil

/-- Definitional unfolding of `trefoilLink`. -/
theorem trefoilLink_def :
    trefoilLink =
      AlternatingLink.ofDiagram rightHandedTrefoilPDCode
        isReducedAlternatingLinkDiagram_rightHandedTrefoil := by
  rfl

/-- The oriented left-handed (mirror) trefoil knot in `AlternatingLink`. -/
def mirrorTrefoilLink : AlternatingLink :=
  AlternatingLink.ofDiagram rightHandedTrefoilPDCode.mirror
    isReducedAlternatingLinkDiagram_mirror_rightHandedTrefoil

/-- Definitional unfolding of `mirrorTrefoilLink`. -/
theorem mirrorTrefoilLink_def :
    mirrorTrefoilLink =
      AlternatingLink.ofDiagram rightHandedTrefoilPDCode.mirror
        isReducedAlternatingLinkDiagram_mirror_rightHandedTrefoil := by
  rfl

/-- The oriented `2`-component Hopf link in `AlternatingLink`. -/
def hopfAlternatingLink : AlternatingLink :=
  AlternatingLink.ofDiagram OrientedPDCode.hopfLinkPDCode
    isReducedAlternatingLinkDiagram_hopfLink

/-- Definitional unfolding of `hopfAlternatingLink`. -/
theorem hopfAlternatingLink_def :
    hopfAlternatingLink =
      AlternatingLink.ofDiagram OrientedPDCode.hopfLinkPDCode
        isReducedAlternatingLinkDiagram_hopfLink := by
  rfl

/-- The oriented figure-eight knot $4_1$ in `AlternatingLink`. -/
def figureEightAlternatingLink : AlternatingLink :=
  AlternatingLink.ofDiagram OrientedPDCode.figureEightPDCode
    isReducedAlternatingLinkDiagram_figureEight

/-- Definitional unfolding of `figureEightAlternatingLink`. -/
theorem figureEightAlternatingLink_def :
    figureEightAlternatingLink =
      AlternatingLink.ofDiagram OrientedPDCode.figureEightPDCode
        isReducedAlternatingLinkDiagram_figureEight := by
  rfl

/-- `rightHandedTrefoilPDCode` presents `trefoilLink`. -/
theorem presents_rightHandedTrefoil :
    AlternatingLink.Presents rightHandedTrefoilPDCode trefoilLink := by
  rw [trefoilLink_def]
  exact ⟨isReducedAlternatingLinkDiagram_rightHandedTrefoil, rfl⟩

/-- `rightHandedTrefoilPDCode.mirror` presents `mirrorTrefoilLink`. -/
theorem presents_mirror_rightHandedTrefoil :
    AlternatingLink.Presents rightHandedTrefoilPDCode.mirror mirrorTrefoilLink := by
  rw [mirrorTrefoilLink_def]
  exact ⟨isReducedAlternatingLinkDiagram_mirror_rightHandedTrefoil, rfl⟩

/-- `OrientedPDCode.hopfLinkPDCode` presents `hopfAlternatingLink`. -/
theorem presents_hopfLink :
    AlternatingLink.Presents OrientedPDCode.hopfLinkPDCode hopfAlternatingLink := by
  rw [hopfAlternatingLink_def]
  exact ⟨isReducedAlternatingLinkDiagram_hopfLink, rfl⟩

/-- `OrientedPDCode.figureEightPDCode` presents `figureEightAlternatingLink`. -/
theorem presents_figureEight :
    AlternatingLink.Presents OrientedPDCode.figureEightPDCode figureEightAlternatingLink := by
  rw [figureEightAlternatingLink_def]
  exact ⟨isReducedAlternatingLinkDiagram_figureEight, rfl⟩

/-- Chirality of the trefoil in `AlternatingLink` (proved under standard Lean axioms):
`trefoilLink ≠ mirrorTrefoilLink`. -/
theorem trefoilLink_ne_mirrorTrefoilLink : trefoilLink ≠ mirrorTrefoilLink := by
  rw [trefoilLink_def, mirrorTrefoilLink_def, Ne, AlternatingLink.ofDiagram_eq_iff]
  exact OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror

/-! ### 2. Link-Level $CWR$, $WRP$, Crossing Number, Writhe, Mirror, and Trimmed Sequence -/

private lemma crossing_eq_zero_of_zero {n₂ : ℕ} {D₁ : OrientedPDCode 0} {D₂ : OrientedPDCode n₂}
    (hD₁ : IsReducedAlternatingLinkDiagram D₁) (hD₂ : IsReducedAlternatingLinkDiagram D₂)
    (hEq : D₁.ReidemeisterEquiv D₂) : n₂ = 0 := by
  by_contra hn₂
  have hsp₁ : D₁.toPDCode.kauffmanSpread ≤ 4 * 0 :=
    PDCode.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one
      (PDCode.isNonSplitDiagram_iff.mp hD₁.isNonSplitDiagram)
  have hsp₂ : D₂.toPDCode.kauffmanSpread = 4 * n₂ :=
    hD₂.isAlternating.kauffmanSpread_eq_four_mul hD₂.isReduced hD₂.isPlanar
      (hD₂.isNonSplitDiagram.crossinglessComponentCount_eq_zero hn₂)
      hD₂.isNonSplitDiagram.card_monodromyOrbit_le_one
  have heqSp := hEq.toPDCode.kauffmanSpread_eq
  omega

/-- Any two Reidemeister-equivalent reduced alternating non-split link diagrams have the same
number of crossings (proved under standard Lean axioms via Kauffman–Murasugi–Thistlethwaite
crossing-minimality). -/
theorem crossing_eq_of_isReducedAlternatingLinkDiagram {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hD₁ : IsReducedAlternatingLinkDiagram D₁) (hD₂ : IsReducedAlternatingLinkDiagram D₂)
    (hEq : D₁.ReidemeisterEquiv D₂) : n₁ = n₂ := by
  by_cases hn₁ : n₁ = 0
  · subst hn₁
    exact (crossing_eq_zero_of_zero hD₁ hD₂ hEq).symm
  · have hn₂ : n₂ ≠ 0 := fun h ↦ by
      subst h
      exact hn₁ (crossing_eq_zero_of_zero hD₂ hD₁ hEq.symm)
    have hsp₁ : D₁.toPDCode.kauffmanSpread = 4 * n₁ :=
      hD₁.isAlternating.kauffmanSpread_eq_four_mul hD₁.isReduced hD₁.isPlanar
        (hD₁.isNonSplitDiagram.crossinglessComponentCount_eq_zero hn₁)
        hD₁.isNonSplitDiagram.card_monodromyOrbit_le_one
    have hsp₂ : D₂.toPDCode.kauffmanSpread = 4 * n₂ :=
      hD₂.isAlternating.kauffmanSpread_eq_four_mul hD₂.isReduced hD₂.isPlanar
        (hD₂.isNonSplitDiagram.crossinglessComponentCount_eq_zero hn₂)
        hD₂.isNonSplitDiagram.card_monodromyOrbit_le_one
    have heqSp := hEq.toPDCode.kauffmanSpread_eq
    omega

/-- The $k$-th black Tait-graph polynomial $CB_k(L; w, r) \in \mathbb{Z}[w, r]$ of an oriented
non-split alternating link `L`. -/
noncomputable def cbLink (L : AlternatingLink) (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.cbPoly d.2.isAlternating k)
    (fun d₁ d₂ hEq ↦
      PaperLib.KnotTheory.PDCode.TaitGraph.cbPoly_eq_of_reidemeisterEquiv
        d₁.2.isAlternating d₂.2.isAlternating
        d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
        d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq k) L

/-- Definitional unfolding of `cbLink`. -/
theorem cbLink_def (L : AlternatingLink) (k : ℕ) :
    cbLink L k =
      Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.cbPoly d.2.isAlternating k)
        (fun d₁ d₂ hEq ↦
          PaperLib.KnotTheory.PDCode.TaitGraph.cbPoly_eq_of_reidemeisterEquiv
            d₁.2.isAlternating d₂.2.isAlternating
            d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
            d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq k) L := by
  rfl

/-- Evaluating `cbLink` on `AlternatingLink.ofDiagram D hD` recovers `D.cbPoly`. -/
@[simp]
theorem cbLink_ofDiagram {n : ℕ} (D : OrientedPDCode n) (hD : IsReducedAlternatingLinkDiagram D)
    (k : ℕ) : cbLink (AlternatingLink.ofDiagram D hD) k = D.cbPoly hD.isAlternating k := by
  rfl

/-- Evaluating `cbLink L k` on any reduced alternating non-split diagram `D` presenting `L`. -/
theorem cbLink_eq_cbPoly_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cbLink L k = D.cbPoly hAlt k := by
  rcases hDL with ⟨hD, rfl⟩
  exact cbLink_ofDiagram D hD k

/-- The $k$-th white Tait-graph polynomial $CW_k(L; w, r) \in \mathbb{Z}[w, r]$ of an oriented
non-split alternating link `L`. -/
noncomputable def cwLink (L : AlternatingLink) (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.cwPoly d.2.isAlternating k)
    (fun d₁ d₂ hEq ↦
      PaperLib.KnotTheory.PDCode.TaitGraph.cwPoly_eq_of_reidemeisterEquiv
        d₁.2.isAlternating d₂.2.isAlternating
        d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
        d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq k) L

/-- Definitional unfolding of `cwLink`. -/
theorem cwLink_def (L : AlternatingLink) (k : ℕ) :
    cwLink L k =
      Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.cwPoly d.2.isAlternating k)
        (fun d₁ d₂ hEq ↦
          PaperLib.KnotTheory.PDCode.TaitGraph.cwPoly_eq_of_reidemeisterEquiv
            d₁.2.isAlternating d₂.2.isAlternating
            d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
            d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq k) L := by
  rfl

/-- Evaluating `cwLink` on `AlternatingLink.ofDiagram D hD` recovers `D.cwPoly`. -/
@[simp]
theorem cwLink_ofDiagram {n : ℕ} (D : OrientedPDCode n) (hD : IsReducedAlternatingLinkDiagram D)
    (k : ℕ) : cwLink (AlternatingLink.ofDiagram D hD) k = D.cwPoly hD.isAlternating k := by
  rfl

/-- Evaluating `cwLink L k` on any reduced alternating non-split diagram `D` presenting `L`. -/
theorem cwLink_eq_cwPoly_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwLink L k = D.cwPoly hAlt k := by
  rcases hDL with ⟨hD, rfl⟩
  exact cwLink_ofDiagram D hD k

/-- The $k$-th ordered $CWR$ pair $CWR_k(L; w, r) = (CB_k(L; w, r), CW_k(L; w, r))$ of an oriented
non-split alternating link `L`. -/
noncomputable def cwr (L : AlternatingLink) (k : ℕ) :
    MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ :=
  (cbLink L k, cwLink L k)

/-- Definitional unfolding of `cwr`. -/
theorem cwr_def (L : AlternatingLink) (k : ℕ) : cwr L k = (cbLink L k, cwLink L k) := by
  rfl

/-- First projection of `cwr`. -/
@[simp]
theorem cwr_fst (L : AlternatingLink) (k : ℕ) : (cwr L k).1 = cbLink L k := by
  rfl

/-- Second projection of `cwr`. -/
@[simp]
theorem cwr_snd (L : AlternatingLink) (k : ℕ) : (cwr L k).2 = cwLink L k := by
  rfl

/-- Evaluating `cwr` on `AlternatingLink.ofDiagram D hD` recovers `D.cwrPair`. -/
@[simp]
theorem cwr_ofDiagram {n : ℕ} (D : OrientedPDCode n) (hD : IsReducedAlternatingLinkDiagram D)
    (k : ℕ) : cwr (AlternatingLink.ofDiagram D hD) k = D.cwrPair hD.isAlternating k := by
  rw [cwr_def, cbLink_ofDiagram, cwLink_ofDiagram, OrientedPDCode.cwrPair_def]

/-- Evaluating `cwr L k` on any reduced alternating non-split diagram `D` presenting `L`. -/
theorem cwr_eq_cwrPair_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwr L k = D.cwrPair hAlt k := by
  rcases hDL with ⟨hD, rfl⟩
  exact cwr_ofDiagram D hD k

/-- For `k < 2`, `cbLink L k = 0`. -/
@[simp]
theorem cbLink_of_lt_two (L : AlternatingLink) {k : ℕ} (hk : k < 2) : cbLink L k = 0 := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD => exact (cbLink_ofDiagram D hD k).trans (D.cbPoly_of_lt_two hD.isAlternating hk)

/-- For `k < 2`, `cwLink L k = 0`. -/
@[simp]
theorem cwLink_of_lt_two (L : AlternatingLink) {k : ℕ} (hk : k < 2) : cwLink L k = 0 := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD => exact (cwLink_ofDiagram D hD k).trans (D.cwPoly_of_lt_two hD.isAlternating hk)

/-- For `k < 2`, `cwr L k = (0, 0)`. -/
@[simp]
theorem cwr_of_lt_two (L : AlternatingLink) {k : ℕ} (hk : k < 2) : cwr L k = (0, 0) := by
  rw [cwr_def, cbLink_of_lt_two L hk, cwLink_of_lt_two L hk]

/-- Canonical ring embedding $\mathbb{Z}[w, r] \hookrightarrow \mathbb{Q}[w, r]$ induced by
`Int.castRingHom ℚ`. -/
noncomputable def polyIntToRat : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ)

/-- Definitional unfolding of `polyIntToRat`. -/
theorem polyIntToRat_def : polyIntToRat = MvPolynomial.map (Int.castRingHom ℚ) := by
  rfl

/-- Action of `polyIntToRat` on polynomial generators `MvPolynomial.X i`. -/
@[simp]
theorem polyIntToRat_X (i : Fin 2) : polyIntToRat (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [polyIntToRat_def, MvPolynomial.map_X]

/-- Action of `polyIntToRat` on integer constants `MvPolynomial.C a`. -/
theorem polyIntToRat_C (a : ℤ) : polyIntToRat (MvPolynomial.C a) = MvPolynomial.C (a : ℚ) := by
  rw [polyIntToRat_def, MvPolynomial.map_C]; rfl

/-- Action of `polyIntToRat` on `KnotTheory.cwrW`. -/
@[simp]
theorem polyIntToRat_cwrW : polyIntToRat cwrW = MvPolynomial.X 0 := by
  rw [cwrW_def, polyIntToRat_X]

/-- Action of `polyIntToRat` on `KnotTheory.cwrR`. -/
@[simp]
theorem polyIntToRat_cwrR : polyIntToRat cwrR = MvPolynomial.X 1 := by
  rw [cwrR_def, polyIntToRat_X]

/-- The coefficient embedding `polyIntToRat : ℤ[w, r] →+* ℚ[w, r]` is injective. -/
theorem polyIntToRat_injective : Function.Injective polyIntToRat := by
  rw [polyIntToRat_def]
  exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

/-- Rational-coefficient black Tait-graph polynomial $CB_k(L; w, r) \in \mathbb{Q}[w, r]$. -/
noncomputable def cbLinkRat (L : AlternatingLink) (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
  polyIntToRat (cbLink L k)

/-- Definitional unfolding of `cbLinkRat`. -/
theorem cbLinkRat_def (L : AlternatingLink) (k : ℕ) :
    cbLinkRat L k = polyIntToRat (cbLink L k) := by
  rfl

/-- Evaluating `cbLinkRat` on `AlternatingLink.ofDiagram D hD`. -/
@[simp]
theorem cbLinkRat_ofDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) (k : ℕ) :
    cbLinkRat (AlternatingLink.ofDiagram D hD) k = polyIntToRat (D.cbPoly hD.isAlternating k) := by
  rw [cbLinkRat_def, cbLink_ofDiagram]

/-- Evaluating `cbLinkRat` on any presenting diagram `D` of `L`. -/
theorem cbLinkRat_eq_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cbLinkRat L k = polyIntToRat (D.cbPoly hAlt k) := by
  rw [cbLinkRat_def, cbLink_eq_cbPoly_of_presents hDL hAlt k]

/-- Rational-coefficient white Tait-graph polynomial $CW_k(L; w, r) \in \mathbb{Q}[w, r]$. -/
noncomputable def cwLinkRat (L : AlternatingLink) (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
  polyIntToRat (cwLink L k)

/-- Definitional unfolding of `cwLinkRat`. -/
theorem cwLinkRat_def (L : AlternatingLink) (k : ℕ) :
    cwLinkRat L k = polyIntToRat (cwLink L k) := by
  rfl

/-- Evaluating `cwLinkRat` on `AlternatingLink.ofDiagram D hD`. -/
@[simp]
theorem cwLinkRat_ofDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) (k : ℕ) :
    cwLinkRat (AlternatingLink.ofDiagram D hD) k = polyIntToRat (D.cwPoly hD.isAlternating k) := by
  rw [cwLinkRat_def, cwLink_ofDiagram]

/-- Evaluating `cwLinkRat` on any presenting diagram `D` of `L`. -/
theorem cwLinkRat_eq_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) (k : ℕ) :
    cwLinkRat L k = polyIntToRat (D.cwPoly hAlt k) := by
  rw [cwLinkRat_def, cwLink_eq_cwPoly_of_presents hDL hAlt k]

/-- Rational-coefficient ordered $CWR_k$ pair in $\mathbb{Q}[w, r] \times \mathbb{Q}[w, r]$. -/
noncomputable def cwrRat (L : AlternatingLink) (k : ℕ) :
    MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ :=
  (cbLinkRat L k, cwLinkRat L k)

/-- Definitional unfolding of `cwrRat`. -/
theorem cwrRat_def (L : AlternatingLink) (k : ℕ) : cwrRat L k = (cbLinkRat L k, cwLinkRat L k) := by
  rfl

/-- First projection of `cwrRat`. -/
@[simp]
theorem cwrRat_fst (L : AlternatingLink) (k : ℕ) : (cwrRat L k).1 = cbLinkRat L k := by
  rfl

/-- Second projection of `cwrRat`. -/
@[simp]
theorem cwrRat_snd (L : AlternatingLink) (k : ℕ) : (cwrRat L k).2 = cwLinkRat L k := by
  rfl

/-- Evaluating `cwrRat` on `AlternatingLink.ofDiagram D hD`. -/
@[simp]
theorem cwrRat_ofDiagram {n : ℕ} (D : OrientedPDCode n) (hD : IsReducedAlternatingLinkDiagram D)
    (k : ℕ) :
    cwrRat (AlternatingLink.ofDiagram D hD) k =
      (polyIntToRat (D.cbPoly hD.isAlternating k), polyIntToRat (D.cwPoly hD.isAlternating k)) := by
  rw [cwrRat_def, cbLinkRat_ofDiagram, cwLinkRat_ofDiagram]

/-- Unordered $WRP(L)$ pair of an oriented non-split alternating link `L`. -/
noncomputable def wrp (L : AlternatingLink) : Sym2 (MvPolynomial (Fin 2) ℤ) :=
  Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.wrpSet d.2.isAlternating)
    (fun d₁ d₂ hEq ↦
      PaperLib.KnotTheory.PDCode.TaitGraph.wrpSet_eq_of_reidemeisterEquiv
        d₁.2.isAlternating d₂.2.isAlternating
        d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
        d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq) L

/-- Definitional unfolding of `wrp`. -/
theorem wrp_def (L : AlternatingLink) :
    wrp L =
      Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.wrpSet d.2.isAlternating)
        (fun d₁ d₂ hEq ↦
          PaperLib.KnotTheory.PDCode.TaitGraph.wrpSet_eq_of_reidemeisterEquiv
            d₁.2.isAlternating d₂.2.isAlternating
            d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
            d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq) L := by
  rfl

/-- Evaluating `wrp` on `AlternatingLink.ofDiagram D hD` recovers `D.wrpSet`. -/
@[simp]
theorem wrp_ofDiagram {n : ℕ} (D : OrientedPDCode n) (hD : IsReducedAlternatingLinkDiagram D) :
    wrp (AlternatingLink.ofDiagram D hD) = D.wrpSet hD.isAlternating := by
  rfl

/-- Evaluating `wrp L` on any presenting diagram `D` of `L`. -/
theorem wrp_eq_wrpSet_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    wrp L = D.wrpSet hAlt := by
  rcases hDL with ⟨hD, rfl⟩
  exact wrp_ofDiagram D hD

/-- Crossing number $\mathrm{cr}(L)$ of an oriented non-split alternating link `L`, well-defined
under standard Lean axioms via Kauffman–Murasugi–Thistlethwaite crossing-minimality. -/
def crossingNumber (L : AlternatingLink) : ℕ :=
  Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.1)
    (fun d₁ d₂ hEq ↦ crossing_eq_of_isReducedAlternatingLinkDiagram d₁.2 d₂.2 hEq) L

/-- Definitional unfolding of `crossingNumber`. -/
theorem crossingNumber_def (L : AlternatingLink) :
    crossingNumber L =
      Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.1)
        (fun d₁ d₂ hEq ↦ crossing_eq_of_isReducedAlternatingLinkDiagram d₁.2 d₂.2 hEq) L := by
  rfl

/-- Every reduced alternating non-split diagram of `n` crossings realizes `crossingNumber = n`. -/
@[simp]
theorem crossingNumber_ofDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) :
    crossingNumber (AlternatingLink.ofDiagram D hD) = n := by
  rfl

/-- Any reduced alternating non-split diagram `D : OrientedPDCode n` presenting `L` has `n` equal
to `crossingNumber L`. -/
theorem crossingNumber_eq_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) : crossingNumber L = n := by
  rcases hDL with ⟨hD, rfl⟩
  exact crossingNumber_ofDiagram D hD

/-- Writhe $\mathrm{writhe}(L)$ of an oriented non-split alternating link `L`. -/
def writhe (L : AlternatingLink) : ℤ :=
  Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.writhe)
    (fun d₁ d₂ hEq ↦
      PaperLib.KnotTheory.PDCode.TaitGraph.writhe_eq_of_reidemeisterEquiv
        d₁.2.isAlternating d₂.2.isAlternating
        d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
        d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq) L

/-- Definitional unfolding of `writhe`. -/
theorem writhe_def (L : AlternatingLink) :
    writhe L =
      Quotient.lift (fun d : AlternatingLinkDiagram ↦ d.1.2.writhe)
        (fun d₁ d₂ hEq ↦
          PaperLib.KnotTheory.PDCode.TaitGraph.writhe_eq_of_reidemeisterEquiv
            d₁.2.isAlternating d₂.2.isAlternating
            d₁.2.isReduced d₂.2.isReduced d₁.2.isPlanar d₂.2.isPlanar
            d₁.2.isNonSplitDiagram d₂.2.isNonSplitDiagram hEq) L := by
  rfl

/-- Every reduced alternating non-split diagram of `L` realizes `writhe L`. -/
@[simp]
theorem writhe_ofDiagram {n : ℕ} (D : OrientedPDCode n) (hD : IsReducedAlternatingLinkDiagram D) :
    writhe (AlternatingLink.ofDiagram D hD) = D.writhe := by
  rfl

/-- Evaluating `writhe L` on any presenting diagram `D` of `L`. -/
theorem writhe_eq_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) : writhe L = D.writhe := by
  rcases hDL with ⟨hD, rfl⟩
  exact writhe_ofDiagram D hD

/-- Mirror image $mL$ of an oriented non-split alternating link `L`. -/
def mirrorLink (L : AlternatingLink) : AlternatingLink :=
  Quotient.lift
    (fun d : AlternatingLinkDiagram ↦ AlternatingLink.ofDiagram d.1.2.mirror d.2.mirror)
    (fun _ _ hEq ↦
      AlternatingLink.ofDiagram_eq_iff.mpr (OrientedPDCode.ReidemeisterEquiv.mirror hEq))
    L

/-- Definitional unfolding of `mirrorLink`. -/
theorem mirrorLink_def (L : AlternatingLink) :
    mirrorLink L =
      Quotient.lift
        (fun d : AlternatingLinkDiagram ↦ AlternatingLink.ofDiagram d.1.2.mirror d.2.mirror)
        (fun _ _ hEq ↦
          AlternatingLink.ofDiagram_eq_iff.mpr (OrientedPDCode.ReidemeisterEquiv.mirror hEq))
        L := by
  rfl

/-- Action of `mirrorLink` on `AlternatingLink.ofDiagram D hD`. -/
@[simp]
theorem mirrorLink_ofDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) :
    mirrorLink (AlternatingLink.ofDiagram D hD) =
      AlternatingLink.ofDiagram D.mirror hD.mirror := by
  rfl

/-- If `D` presents `L`, then `D.mirror` presents `mirrorLink L`. -/
theorem presents_mirrorLink_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) :
    AlternatingLink.Presents D.mirror (mirrorLink L) := by
  rcases hDL with ⟨hD, rfl⟩
  exact ⟨hD.mirror, (mirrorLink_ofDiagram D hD).symm⟩

/-- Mirroring twice returns the original `AlternatingLink`. -/
@[simp]
theorem mirrorLink_mirrorLink (L : AlternatingLink) : mirrorLink (mirrorLink L) = L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [mirrorLink_ofDiagram, AlternatingLink.ofDiagram_eq_iff]
    rw [D.mirror_mirror]

/-- Mirroring `trefoilLink` yields `mirrorTrefoilLink`. -/
@[simp]
theorem mirrorLink_trefoilLink : mirrorLink trefoilLink = mirrorTrefoilLink := by
  rw [trefoilLink_def, mirrorTrefoilLink_def, mirrorLink_ofDiagram]

/-- Crossing number is preserved under `mirrorLink`. -/
@[simp]
theorem crossingNumber_mirrorLink (L : AlternatingLink) :
    crossingNumber (mirrorLink L) = crossingNumber L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD => simp

/-- Global orientation reversal on `AlternatingLink`. -/
def reverseLink (L : AlternatingLink) : AlternatingLink :=
  Quotient.lift
    (fun d : AlternatingLinkDiagram ↦ AlternatingLink.ofDiagram d.1.2.reverse d.2.reverse)
    (fun _ _ hEq ↦
      AlternatingLink.ofDiagram_eq_iff.mpr (OrientedPDCode.ReidemeisterEquiv.reverse hEq))
    L

/-- Definitional unfolding of `reverseLink`. -/
theorem reverseLink_def (L : AlternatingLink) :
    reverseLink L =
      Quotient.lift
        (fun d : AlternatingLinkDiagram ↦ AlternatingLink.ofDiagram d.1.2.reverse d.2.reverse)
        (fun _ _ hEq ↦
          AlternatingLink.ofDiagram_eq_iff.mpr (OrientedPDCode.ReidemeisterEquiv.reverse hEq))
        L := by
  rfl

/-- Action of `reverseLink` on `AlternatingLink.ofDiagram D hD`. -/
@[simp]
theorem reverseLink_ofDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : IsReducedAlternatingLinkDiagram D) :
    reverseLink (AlternatingLink.ofDiagram D hD) =
      AlternatingLink.ofDiagram D.reverse hD.reverse := by
  rfl

/-- Reversing orientation twice returns the original `AlternatingLink`. -/
@[simp]
theorem reverseLink_reverseLink (L : AlternatingLink) : reverseLink (reverseLink L) = L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [reverseLink_ofDiagram, AlternatingLink.ofDiagram_eq_iff]
    rw [D.reverse_reverse]

/-- Crossing number is preserved under `reverseLink`. -/
@[simp]
theorem crossingNumber_reverseLink (L : AlternatingLink) :
    crossingNumber (reverseLink L) = crossingNumber L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD => simp

private lemma card_blackFace_le_crossing_add_two {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) :
    Fintype.card (D.toPDCode.BlackFace hD.isAlternating) ≤ n + 2 := by
  refine le_trans ?_ hD.faceCount_le
  rw [← PDCode.card_face_eq_faceCount]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private lemma card_whiteFace_le_crossing_add_two {n : ℕ} {D : OrientedPDCode n}
    (hD : IsReducedAlternatingLinkDiagram D) :
    Fintype.card (D.toPDCode.WhiteFace hD.isAlternating) ≤ n + 2 := by
  refine le_trans ?_ hD.faceCount_le
  rw [← PDCode.card_face_eq_faceCount]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Beyond `crossingNumber L + 2`, `cbLink L k` vanishes identically. -/
theorem cbLink_eq_zero_of_crossingNumber_add_two_lt (L : AlternatingLink) {k : ℕ}
    (hk : crossingNumber L + 2 < k) : cbLink L k = 0 := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [crossingNumber_ofDiagram] at hk
    rw [cbLink_ofDiagram]
    exact D.cbPoly_eq_zero_of_card_lt hD.isAlternating
      ((card_blackFace_le_crossing_add_two hD).trans_lt hk)

/-- Beyond `crossingNumber L + 2`, `cwLink L k` vanishes identically. -/
theorem cwLink_eq_zero_of_crossingNumber_add_two_lt (L : AlternatingLink) {k : ℕ}
    (hk : crossingNumber L + 2 < k) : cwLink L k = 0 := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [crossingNumber_ofDiagram] at hk
    rw [cwLink_ofDiagram]
    exact D.cwPoly_eq_zero_of_card_lt hD.isAlternating
      ((card_whiteFace_le_crossing_add_two hD).trans_lt hk)

/-- Beyond `crossingNumber L + 2`, `cwr L k = (0, 0)`. -/
theorem cwr_eq_zero_of_crossingNumber_add_two_lt (L : AlternatingLink) {k : ℕ}
    (hk : crossingNumber L + 2 < k) : cwr L k = (0, 0) := by
  rw [cwr_def, cbLink_eq_zero_of_crossingNumber_add_two_lt L hk,
    cwLink_eq_zero_of_crossingNumber_add_two_lt L hk]

/-- Finite sequence $CWR(L) = (CWR_2(L), CWR_3(L), \ldots)$ with all trailing `(0, 0)` pairs
omitted. -/
noncomputable def cwrTrimmed (L : AlternatingLink) :
    List (MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ) :=
  (((List.range (crossingNumber L + 1)).map fun i ↦ cwr L (i + 2)).reverse.dropWhile
    (· == (0, 0))).reverse

/-- Definitional unfolding of `cwrTrimmed`. -/
theorem cwrTrimmed_def (L : AlternatingLink) :
    cwrTrimmed L =
      (((List.range (crossingNumber L + 1)).map fun i ↦ cwr L (i + 2)).reverse.dropWhile
        (· == (0, 0))).reverse := by
  rfl

private lemma getLast_reverse_dropWhile_ne
    {α : Type*} [DecidableEq α] (z : α) (l : List α)
    (hne : (l.reverse.dropWhile (· == z)).reverse ≠ []) :
    ((l.reverse.dropWhile (· == z)).reverse).getLast hne ≠ z := by
  rw [List.getLast_reverse]
  intro ha
  have hd := List.head_dropWhile_not (· == z) (List.reverse_ne_nil_iff.mp hne)
  simp [ha] at hd

/-- Whenever `cwrTrimmed L` is nonempty, its final entry is nonzero (no trailing `(0, 0)` pair). -/
theorem getLast_cwrTrimmed_ne_zero (L : AlternatingLink) (hne : cwrTrimmed L ≠ []) :
    (cwrTrimmed L).getLast hne ≠ (0, 0) :=
  getLast_reverse_dropWhile_ne (0, 0)
    ((List.range (crossingNumber L + 1)).map fun i ↦ cwr L (i + 2)) hne

private lemma dropWhile_reverse_getD
    {α : Type*} [DecidableEq α] (z : α) (l : List α) (i : ℕ) :
    ((l.reverse.dropWhile (· == z)).reverse[i]?).getD z = (l[i]?).getD z := by
  induction l using List.reverseRecOn generalizing i with
  | nil => simp
  | append_singleton ys y ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
    by_cases hy : (y == z) = true
    · have hyz : y = z := beq_iff_eq.mp hy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, ih i]
      by_cases hi : i < ys.length
      · rw [List.getElem?_append_left hi]
      · by_cases hieq : i = ys.length
        · subst hieq
          simp [hyz]
        · have hgt : (ys ++ [y]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none hgt]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, List.reverse_cons, List.reverse_reverse]

/-- Padding `cwrTrimmed L` with `(0, 0)` beyond its length recovers every component
`cwr L (i + 2)` for all `i : ℕ`. -/
theorem getD_getElem?_cwrTrimmed (L : AlternatingLink) (i : ℕ) :
    ((cwrTrimmed L)[i]?).getD (0, 0) = cwr L (i + 2) := by
  rw [cwrTrimmed_def, dropWhile_reverse_getD (0, 0)]
  by_cases hi : i < crossingNumber L + 1
  · simp [hi]
  · have hlen : ((List.range (crossingNumber L + 1)).map fun j ↦ cwr L (j + 2)).length ≤ i := by
      simp; omega
    rw [List.getElem?_eq_none hlen, Option.getD_none,
      cwr_eq_zero_of_crossingNumber_add_two_lt L (by omega)]

private lemma cwrTrimmed_cutoff_eq_of_le (L : AlternatingLink) {N : ℕ}
    (hN : crossingNumber L ≤ N) :
    (((List.range (N + 1)).map fun i ↦ cwr L (i + 2)).reverse.dropWhile (· == (0, 0))).reverse =
      cwrTrimmed L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction d with
  | zero => exact (cwrTrimmed_def L).symm
  | succ d ih =>
    have hstep : crossingNumber L + (d + 1) + 1 = (crossingNumber L + d + 1) + 1 := by omega
    have hz : cwr L (crossingNumber L + d + 1 + 2) = (0, 0) :=
      cwr_eq_zero_of_crossingNumber_add_two_lt L (by omega)
    rw [hstep, List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
    simp only [hz, beq_self_eq_true, ↓reduceIte]
    exact ih

/-- Two alternating links have equal trimmed sequences `cwrTrimmed` if and only if all of their
components `cwr · k` agree. -/
theorem cwrTrimmed_eq_iff (L₁ L₂ : AlternatingLink) :
    cwrTrimmed L₁ = cwrTrimmed L₂ ↔ ∀ k : ℕ, cwr L₁ k = cwr L₂ k := by
  constructor
  · intro h k
    by_cases hk : k < 2
    · rw [cwr_of_lt_two L₁ hk, cwr_of_lt_two L₂ hk]
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      rw [← getD_getElem?_cwrTrimmed L₁ i, ← getD_getElem?_cwrTrimmed L₂ i, h]
  · intro h
    let N := max (crossingNumber L₁) (crossingNumber L₂)
    have hmap : ((List.range (N + 1)).map fun i ↦ cwr L₁ (i + 2)) =
        ((List.range (N + 1)).map fun i ↦ cwr L₂ (i + 2)) :=
      List.map_congr_left fun i _ ↦ h (i + 2)
    rw [← cwrTrimmed_cutoff_eq_of_le L₁ (le_max_left _ _), hmap,
      cwrTrimmed_cutoff_eq_of_le L₂ (le_max_right _ _)]

/-! ### 3. Invariance, Derivative Evaluations, $WRP$ Relation, Mirror Law, and Low-Order Traces -/

/-- Diagram-level $CWR$ invariance on `IsReducedAlternatingLinkDiagram`: Reidemeister-equivalent
reduced alternating non-split link diagrams have identical $CWR_k$ pairs for all `k`. -/
theorem cwrPair_eq_of_isReducedAlternatingLinkDiagram {n₁ n₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hD₁ : IsReducedAlternatingLinkDiagram D₁) (hD₂ : IsReducedAlternatingLinkDiagram D₂)
    (hEq : D₁.ReidemeisterEquiv D₂) (k : ℕ) :
    D₁.cwrPair hD₁.isAlternating k = D₂.cwrPair hD₂.isAlternating k :=
  PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv
    hD₁.isAlternating hD₂.isAlternating
    hD₁.isReduced hD₂.isReduced hD₁.isPlanar hD₂.isPlanar
    hD₁.isNonSplitDiagram hD₂.isNonSplitDiagram hEq k

/-- Any two reduced alternating non-split diagrams presenting the same `AlternatingLink` have equal
$CWR_k$ polynomial pairs for all `k`. -/
theorem cwrPair_eq_of_presents {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    {L : AlternatingLink} (h₁ : AlternatingLink.Presents D₁ L)
    (h₂ : AlternatingLink.Presents D₂ L) (hAlt₁ : D₁.toPDCode.IsAlternating)
    (hAlt₂ : D₂.toPDCode.IsAlternating) (k : ℕ) :
    D₁.cwrPair hAlt₁ k = D₂.cwrPair hAlt₂ k := by
  rw [← cwr_eq_cwrPair_of_presents h₁ hAlt₁ k, ← cwr_eq_cwrPair_of_presents h₂ hAlt₂ k]

/-- Global orientation reversal leaves `cbLink` invariant (in particular, for knots, `cbLink` does
not depend on knot orientation). -/
@[simp]
theorem cbLink_reverseLink (L : AlternatingLink) (k : ℕ) :
    cbLink (reverseLink L) k = cbLink L k := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [reverseLink_ofDiagram, cbLink_ofDiagram]
    exact D.cbPoly_reverse hD.isAlternating k

/-- Global orientation reversal leaves `cwLink` invariant. -/
@[simp]
theorem cwLink_reverseLink (L : AlternatingLink) (k : ℕ) :
    cwLink (reverseLink L) k = cwLink L k := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [reverseLink_ofDiagram, cwLink_ofDiagram]
    exact D.cwPoly_reverse hD.isAlternating k

/-- Global orientation reversal leaves `cwr` invariant (in particular, for knots, orientation may
be suppressed). -/
@[simp]
theorem cwr_reverseLink (L : AlternatingLink) (k : ℕ) :
    cwr (reverseLink L) k = cwr L k := by
  rw [cwr_def, cwr_def, cbLink_reverseLink, cwLink_reverseLink]

/-- Global orientation reversal leaves the trimmed sequence `cwrTrimmed` invariant. -/
@[simp]
theorem cwrTrimmed_reverseLink (L : AlternatingLink) :
    cwrTrimmed (reverseLink L) = cwrTrimmed L :=
  (cwrTrimmed_eq_iff _ _).mpr (cwr_reverseLink L)

/-- Global orientation reversal leaves `wrp` invariant. -/
@[simp]
theorem wrp_reverseLink (L : AlternatingLink) : wrp (reverseLink L) = wrp L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [reverseLink_ofDiagram, wrp_ofDiagram]
    exact D.wrpSet_reverse hD.isAlternating

/-- Crossing-number recovery from $CB_2(L; w, r)$:
$(\partial_w + \partial_r) CB_2(L; w, r)\big|_{w = r = 1} = \mathrm{cr}(L)$. -/
theorem eval_pderiv_add_cbLink_two (L : AlternatingLink) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cbLink L 2) + MvPolynomial.pderiv 1 (cbLink L 2)) =
      crossingNumber L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [cbLink_ofDiagram, crossingNumber_ofDiagram]
    exact D.eval_pderiv_add_cbPoly_two hD.isAlternating hD.isReduced

/-- Writhe recovery from $CB_2(L; w, r)$:
$(\partial_w - \partial_r) CB_2(L; w, r)\big|_{w = r = 1} = \mathrm{writhe}(L)$. -/
theorem eval_pderiv_sub_cbLink_two (L : AlternatingLink) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cbLink L 2) - MvPolynomial.pderiv 1 (cbLink L 2)) =
      writhe L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [cbLink_ofDiagram, writhe_ofDiagram]
    exact D.eval_pderiv_sub_cbPoly_two hD.isAlternating hD.isReduced

/-- Crossing-number recovery from $CW_2(L; w, r)$:
$(\partial_w + \partial_r) CW_2(L; w, r)\big|_{w = r = 1} = \mathrm{cr}(L)$. -/
theorem eval_pderiv_add_cwLink_two (L : AlternatingLink) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cwLink L 2) + MvPolynomial.pderiv 1 (cwLink L 2)) =
      crossingNumber L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [cwLink_ofDiagram, crossingNumber_ofDiagram]
    exact D.eval_pderiv_add_cwPoly_two hD.isAlternating hD.isReduced

/-- Writhe recovery from $CW_2(L; w, r)$:
$(\partial_w - \partial_r) CW_2(L; w, r)\big|_{w = r = 1} = \mathrm{writhe}(L)$. -/
theorem eval_pderiv_sub_cwLink_two (L : AlternatingLink) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cwLink L 2) - MvPolynomial.pderiv 1 (cwLink L 2)) =
      writhe L := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [cwLink_ofDiagram, writhe_ofDiagram]
    exact D.eval_pderiv_sub_cwPoly_two hD.isAlternating hD.isReduced

/-- Relation expressing $WRP(L)$ in terms of $CWR_k(L)$ for any upper summation cutoff
`N ≥ crossingNumber L + 2`. -/
theorem wrp_eq_sum_of_crossingNumber_add_two_le (L : AlternatingLink) {N : ℕ}
    (hN : crossingNumber L + 2 ≤ N) :
    wrp L =
      s(cwrSqSubst (cbLink L 2) + 2 * ∑ k ∈ Finset.Icc 3 N, cbLink L k,
        cwrSqSubst (cwLink L 2) + 2 * ∑ k ∈ Finset.Icc 3 N, cwLink L k) := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [crossingNumber_ofDiagram] at hN
    simp only [wrp_ofDiagram, cbLink_ofDiagram, cwLink_ofDiagram]
    exact D.wrpSet_eq_of_le hD.isAlternating (hD.faceCount_le.trans hN)

/-- Relation expressing $WRP(L)$ in terms of $CWR_k(L)$ summed up to `D.toPDCode.faceCount` on any
presenting diagram `D` of `L`. -/
theorem wrp_eq_sum_faceCount_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) :
    wrp L =
      s(cwrSqSubst (cbLink L 2) + 2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cbLink L k,
        cwrSqSubst (cwLink L 2) + 2 * ∑ k ∈ Finset.Icc 3 D.toPDCode.faceCount, cwLink L k) := by
  rcases hDL with ⟨hD, rfl⟩
  simp only [wrp_ofDiagram, cbLink_ofDiagram, cwLink_ofDiagram]
  exact D.wrpSet_def hD.isAlternating

/-- Explicit trimmed sequence $CWR(K3a1) = ((3w, w^3), (w^3, 0))$ on `trefoilLink`. -/
theorem cwrTrimmed_trefoilLink :
    cwrTrimmed trefoilLink = [(3 * cwrW, cwrW ^ 3), (cwrW ^ 3, 0)] := by
  rw [cwrTrimmed_def, trefoilLink_def, crossingNumber_ofDiagram]
  have hr : List.range (3 + 1) = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, cwr_ofDiagram,
    OrientedPDCode.cwrPair_def, cbPoly_rightHandedTrefoilPDCode_two,
    cwPoly_rightHandedTrefoilPDCode_two, cbPoly_rightHandedTrefoilPDCode_three,
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 3),
    cbPoly_rightHandedTrefoilPDCode_of_three_lt (by decide : 3 < 4),
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 4),
    cbPoly_rightHandedTrefoilPDCode_of_three_lt (by decide : 3 < 5),
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 5)]
  have hne : ((cwrW ^ 3, (0 : MvPolynomial (Fin 2) ℤ)) == (0, 0)) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have hw : cwrW ^ 3 = 0 := congrArg Prod.fst h
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) hw
    simp [cwrW_def] at hev
  simp [hne]

/-- Explicit unordered $WRP(K3a1) = \{3w^2 + 2w^3, w^6\}$ evaluation on `trefoilLink`. -/
theorem wrp_trefoilLink :
    wrp trefoilLink = s(3 * cwrW ^ 2 + 2 * cwrW ^ 3, cwrW ^ 6) := by
  rw [trefoilLink_def, wrp_ofDiagram]
  exact wrpSet_rightHandedTrefoilPDCode

/-- Mirror-image swap law for `cbLink`: $CB_k(mL; w, r) = CW_k(L; r, w)$. -/
@[simp]
theorem cbLink_mirrorLink (L : AlternatingLink) (k : ℕ) :
    cbLink (mirrorLink L) k = MvPolynomial.rename (Equiv.swap 0 1) (cwLink L k) := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [mirrorLink_ofDiagram, cbLink_ofDiagram, cwLink_ofDiagram]
    exact D.cbPoly_mirror hD.isAlternating k

/-- Mirror-image swap law for `cwLink`: $CW_k(mL; w, r) = CB_k(L; r, w)$. -/
@[simp]
theorem cwLink_mirrorLink (L : AlternatingLink) (k : ℕ) :
    cwLink (mirrorLink L) k = MvPolynomial.rename (Equiv.swap 0 1) (cbLink L k) := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [mirrorLink_ofDiagram, cwLink_ofDiagram, cbLink_ofDiagram]
    exact D.cwPoly_mirror hD.isAlternating k

/-- Mirror-image swap law for `cwr`:
$CWR_k(mL; w, r) = (CW_k(L; r, w), CB_k(L; r, w))$. -/
@[simp]
theorem cwr_mirrorLink (L : AlternatingLink) (k : ℕ) :
    cwr (mirrorLink L) k =
      (MvPolynomial.rename (Equiv.swap 0 1) (cwLink L k),
        MvPolynomial.rename (Equiv.swap 0 1) (cbLink L k)) := by
  rw [cwr_def, cbLink_mirrorLink, cwLink_mirrorLink]

/-- Mirror-image swap law for `wrp`: mirroring swaps the polynomial variables $w$ and $r$ in both
entries of the unordered pair $WRP(L)$. -/
@[simp]
theorem wrp_mirrorLink (L : AlternatingLink) :
    wrp (mirrorLink L) = Sym2.map (MvPolynomial.rename (Equiv.swap 0 1)) (wrp L) := by
  induction L using AlternatingLink.ind with
  | ofDiagram D hD =>
    simp only [mirrorLink_ofDiagram, wrp_ofDiagram]
    exact D.wrpSet_mirror hD.isAlternating

/-- Writhe negates under `mirrorLink`: $\mathrm{writhe}(mL) = -\mathrm{writhe}(L)$. -/
@[simp]
theorem writhe_mirrorLink (L : AlternatingLink) : writhe (mirrorLink L) = -writhe L := by
  have h1 := eval_pderiv_sub_cbLink_two (mirrorLink L)
  have h2 := eval_pderiv_sub_cwLink_two L
  rw [cbLink_mirrorLink] at h1
  have hp0 : MvPolynomial.pderiv 0 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (cwLink L 2)) =
      MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.pderiv 1 (cwLink L 2)) := by
    simpa using MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 1 (cwLink L 2)
  have hp1 : MvPolynomial.pderiv 1 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (cwLink L 2)) =
      MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.pderiv 0 (cwLink L 2)) := by
    simpa using MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 (cwLink L 2)
  rw [hp0, hp1] at h1
  have hev : ∀ p : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (MvPolynomial.rename (Equiv.swap 0 1) p) =
        MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p := fun p ↦ by
    rw [MvPolynomial.eval_rename]
    rfl
  rw [← h1, ← h2, map_sub, map_sub, hev, hev]
  ring

/-- Integral matrix trace formula for $CWR_2(L)$ in $\mathbb{Z}[w, r]$: for any diagram `D`
presenting `L`, $(2 \, CB_2(L), 2 \, CW_2(L)) = (\mathrm{tr}(\overline{A}_B A_B),
\mathrm{tr}(\overline{A}_W A_W))$. -/
theorem two_mul_cwr_two_eq_trace_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    (2 * cbLink L 2, 2 * cwLink L 2) =
      ((D.blackWeightedAdjMatrix hAlt *
          (D.toPDCode.blackTaitGraph hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace,
        (D.whiteWeightedAdjMatrix hAlt *
          (D.toPDCode.whiteTaitGraph hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace) := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt 2, cwLink_eq_cwPoly_of_presents hDL hAlt 2,
    D.two_mul_cbPoly_two_eq_trace hAlt, D.two_mul_cwPoly_two_eq_trace hAlt]

/-- Integral matrix trace formula for $CWR_3(L)$ in $\mathbb{Z}[w, r]$: for any diagram `D`
presenting `L`, $(6 \, CB_3(L), 6 \, CW_3(L)) = (\mathrm{tr}(\overline{A}_B^3),
\mathrm{tr}(\overline{A}_W^3))$. -/
theorem six_mul_cwr_three_eq_trace_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    (6 * cbLink L 3, 6 * cwLink L 3) =
      ((D.blackWeightedAdjMatrix hAlt ^ 3).trace,
        (D.whiteWeightedAdjMatrix hAlt ^ 3).trace) := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt 3, cwLink_eq_cwPoly_of_presents hDL hAlt 3,
    D.six_mul_cbPoly_three_eq_trace hAlt, D.six_mul_cwPoly_three_eq_trace hAlt]

/-- Exact rational matrix trace formula for $CWR_2(L)$ in $\mathbb{Q}[w, r]$:
$CWR_2(L) = (\frac{1}{2} \mathrm{tr}(\overline{A}_B A_B),
\frac{1}{2} \mathrm{tr}(\overline{A}_W A_W))$. -/
theorem cwrRat_two_eq_half_trace_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    cwrRat L 2 =
      ((1 / 2 : ℚ) • polyIntToRat
          ((D.blackWeightedAdjMatrix hAlt *
            (D.toPDCode.blackTaitGraph hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace),
        (1 / 2 : ℚ) • polyIntToRat
          ((D.whiteWeightedAdjMatrix hAlt *
            (D.toPDCode.whiteTaitGraph hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace)) := by
  rw [cwrRat_def, cbLinkRat_eq_of_presents hDL hAlt 2, cwLinkRat_eq_of_presents hDL hAlt 2,
    ← D.two_mul_cbPoly_two_eq_trace hAlt, ← D.two_mul_cwPoly_two_eq_trace hAlt,
    map_mul, map_mul, map_ofNat]
  have h2 : ∀ p : MvPolynomial (Fin 2) ℚ, (1 / 2 : ℚ) • (2 * p) = p := fun p ↦ by
    have hsm : (2 : MvPolynomial (Fin 2) ℚ) * p = (2 : ℚ) • p := by
      rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
    rw [hsm, ← mul_smul]
    norm_num
  rw [h2, h2]

/-- Exact rational matrix trace formula for $CWR_3(L)$ in $\mathbb{Q}[w, r]$:
$CWR_3(L) = (\frac{1}{6} \mathrm{tr}(\overline{A}_B^3),
\frac{1}{6} \mathrm{tr}(\overline{A}_W^3))$. -/
theorem cwrRat_three_eq_sixth_trace_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    cwrRat L 3 =
      ((1 / 6 : ℚ) • polyIntToRat ((D.blackWeightedAdjMatrix hAlt ^ 3).trace),
        (1 / 6 : ℚ) • polyIntToRat ((D.whiteWeightedAdjMatrix hAlt ^ 3).trace)) := by
  rw [cwrRat_def, cbLinkRat_eq_of_presents hDL hAlt 3, cwLinkRat_eq_of_presents hDL hAlt 3,
    ← D.six_mul_cbPoly_three_eq_trace hAlt, ← D.six_mul_cwPoly_three_eq_trace hAlt,
    map_mul, map_mul, map_ofNat]
  have h6 : ∀ p : MvPolynomial (Fin 2) ℚ, (1 / 6 : ℚ) • (6 * p) = p := fun p ↦ by
    have hsm : (6 : MvPolynomial (Fin 2) ℚ) * p = (6 : ℚ) • p := by
      rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
    rw [hsm, ← mul_smul]
    norm_num
  rw [h6, h6]

end Papers.arxiv_2608_06372
