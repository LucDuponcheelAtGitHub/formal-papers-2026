module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22557.ExamplesSec3
public import Papers.arxiv_2609_22557.Gonality

import Mathlib.Tactic.NormNum

/-!
# Explicit Gonality Examples of Section 4.4 and Table 1

This module completes the explicit examples of Section 4.4 and Table 1 of
Hilario, Salomão, and Martins (arXiv:2609.22557v3) on the genuine projective schemes:

* **Example 4.12**: `example_F3trigonal` proves `gon(C) = 3` for
  `curveG2twonodes` (`y² = x⁵ - x + 1` over `𝔽_3` with `φ(x) = x² + 1`, `β = 1 ∈ 𝔽_3`, two
  non-split nodes, `π = 4`), using the explicit function `f = (y + 1) / (x² - 1)`.
* **Example 4.13**: constructs `curveF3tetragonal` (`y² = x⁵ - x³ - 1`
  over `𝔽_3` with `φ(x) = x² - x - 1`, `β = 1 ∈ 𝔽_3`), proves `Sing(C) = {Q, Q⁻}` (two non-split
  nodes), `g = 2`, `π = 4`, `#C(𝔽_3) = 3`, and proves `gon(C) = 4` (`example_F3tetragonal`) via
  Remark 4.14.
* **Table 1 realizations**: `gonality_curve_g1max` (`gon = 2`), `gonality_curve_g1cusp`
  (`gon = 3`), `gonality_curve_g2max` (`gon = 3`), and `gonality_curve_g4cone` (`gon = 3`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557

private theorem two_ne_zero_zmod3_sec4 : (2 : ZMod 3) ≠ 0 := by decide

/-! ### Section 1: Example 4.12 (`ex:F3trigonal`, `q = 3`, `g = 2`, `β ∈ 𝔽_3`, `gon(C) = 3`) -/

section ExampleF3Trigonal

/-- **Example 4.12**: for the genus-two curve `y² = x⁵ - x + 1` over
`𝔽_3` with `φ(x) = x² + 1` and `β = 1 ∈ 𝔽_3`, the curve `curveG2twonodes` of Example 3.12 has
two non-split nodes, arithmetic genus `4`, and gonality `3`, realized by `f = (y + 1) / (x² - 1)`.
-/
theorem example_F3trigonal :
    let _ : curveG2twonodes.IsCurveOver (ZMod 3) :=
      isCurveOver_mainCurve finrank_F9_trig α_F3trig_notMem_range (g := 2) natDegree_f_F3trig
        βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig)
    singularGonality (ZMod 3) curveG2twonodes = 3 := by
  classical
  intro _
  let C := curveG2twonodes
  let Q := nodeQG2twonodes
  let Q' := nodeQConjG2twonodes
  let eC := mainCurveFunctionFieldEquiv finrank_F9_trig α_F3trig_notMem_range (g := 2)
    natDegree_f_F3trig βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig)
  have hodd : Odd fF3trig.natDegree := odd_of_eq_two_mul_add_one (g := 2) natDegree_f_F3trig
  have hmem34 := singularGonality_mainCurve_genus_two_of_mem_range_mem finrank_F9_trig
    α_F3trig_notMem_range natDegree_f_F3trig βF3trig (adjoin_hyperellipticY fF3trig)
    (hyperellipticY_sq fF3trig) two_ne_zero_zmod3_sec4 squarefree_f_F3trig
    interpolation_f_F3trig.1 interpolation_f_F3trig.2.1 β_F3trig_mem_range place_F3trig_restrict
    place_F3trig_ord_shiftedY
  obtain ⟨hne, hnsQ, hnsQ', hsing, -, -, -⟩ := example_g2twonodes
  have hfn_notMem : eC.symm witnessFnF3trig ∉ Set.range (algebraMap (ZMod 3) C.functionField) :=
    (notMem_range_algEquiv_symm_iff eC witnessFnF3trig).mpr witnessFn_F3trig_notMem_range
  have hfn_ne0 : eC.symm witnessFnF3trig ≠ 0 := by
    intro h0
    exact witnessFn_F3trig_ne_zero (by simpa using congrArg eC h0)
  have hP_br : placeF3trig.map eC.symm ∈ branches (ZMod 3) C Q := by
    rw [← placeOfMainCurve_def]
    exact (mem_branches_mainCurve_iff finrank_F9_trig α_F3trig_notMem_range (g := 2)
      natDegree_f_F3trig βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig) Q
      placeF3trig).mpr rfl
  have hP'_br : (conjugatePlace hodd (adjoin_hyperellipticY fF3trig)
      (hyperellipticY_sq fF3trig) placeF3trig).map eC.symm ∈ branches (ZMod 3) C Q' := by
    rw [← placeOfMainCurve_def]
    exact (mem_branches_mainCurve_iff finrank_F9_trig α_F3trig_notMem_range (g := 2)
      natDegree_f_F3trig βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig) Q'
      _).mpr rfl
  obtain ⟨⟨hPmem, hPres⟩, ⟨hP'mem, hP'res⟩⟩ :=
    witnessFn_F3trig_regular_and_residue_mem_range place_F3trig_restrict place_F3trig_ord_shiftedY
  have hεQ : localGonalityDiscrepancy (ZMod 3) C Q (eC.symm witnessFnF3trig) = 0 := by
    rw [localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ hP_br,
      AlgEquiv.apply_symm_apply]
    exact Or.inr ⟨hPmem, -1, hPres.symm⟩
  have hεQ' : localGonalityDiscrepancy (ZMod 3) C Q' (eC.symm witnessFnF3trig) = 0 := by
    rw [localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ' hP'_br,
      AlgEquiv.apply_symm_apply]
    exact Or.inr ⟨hP'mem, 0, hP'res.symm⟩
  have hdeg_fn : ByProductDivisor.degree (adjoinOneDivisor (ZMod 3) C (eC.symm witnessFnF3trig)) =
      3 := by
    have hform := degree_adjoinOneDivisor_eq (k := ZMod 3) (X := C)
      (f := eC.symm witnessFnF3trig) hfn_ne0
    have htoF : (finite_singularLocus (k := ZMod 3) (X := C)).toFinset = {Q, Q'} := by
      ext R
      rw [Set.Finite.mem_toFinset, hsing, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hpoles :
        (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := ZMod 3) (X := C))
          (Units.mk0 (eC.symm witnessFnF3trig) hfn_ne0)).degree = 3 := by
      have h1 := degree_poles_algEquiv_symm eC
        (Scheme.IsCurveOver.isFunctionField (k := ZMod 3) (X := C))
        (isFunctionField_hyperellipticFF fF3trig) witnessFn_F3trig_ne_zero
      simpa [degree_poles_witnessFn_F3trig] using h1
    rw [htoF, Finset.sum_pair hne, hεQ, hεQ', add_zero, add_zero, hpoles] at hform
    exact hform
  have hle : singularGonality (ZMod 3) curveG2twonodes ≤ 3 := by
    have h := singularGonality_le_degree_adjoinOneDivisor (k := ZMod 3) (X := C) hfn_notMem
    rw [hdeg_fn] at h
    exact Int.ofNat_le.mp h
  dsimp only at hmem34
  rcases hmem34 with h3 | h4
  · exact h3
  · change singularGonality (ZMod 3) curveG2twonodes = 4 at h4
    omega

end ExampleF3Trigonal

/-! ### Section 2: Example 4.13 (`ex:F3tetragonal`, `q = 3`, `g = 2`, `β ∈ 𝔽_3`, `gon(C) = 4`) -/

section ExampleF3Tetragonal

/-- The degree-two place `P` of `y² = x⁵ - x³ - 1` over `𝔽_3` lying over `(αF3tet, 1)`. -/
def placeF3tet : Place (ZMod 3) (HyperellipticFF fF3tet) :=
  quadPlace two_ne_zero_zmod3_sec4 finrank_F9_tet α_F3tet_notMem_range (g := 2) (by decide)
    squarefree_f_F3tet natDegree_f_F3tet interpolation_f_F3tet.1 interpolation_f_F3tet.2.1

theorem place_F3tet_restrict :
    placeF3tet.restrict (ZMod 3) (RatFunc (ZMod 3)) =
      Place.adicOfIrreducible (irreducible_minpoly_quad finrank_F9_tet αF3tet) :=
  quadPlace_restrict two_ne_zero_zmod3_sec4 finrank_F9_tet α_F3tet_notMem_range (g := 2)
    (by decide) squarefree_f_F3tet natDegree_f_F3tet interpolation_f_F3tet.1
    interpolation_f_F3tet.2.1

theorem place_F3tet_ord_shiftedY :
    1 ≤ placeF3tet.ord
      (shiftedY finrank_F9_tet α_F3tet_notMem_range βF3tet (hyperellipticY fF3tet)) :=
  quadPlace_ord_shiftedY two_ne_zero_zmod3_sec4 finrank_F9_tet α_F3tet_notMem_range (g := 2)
    (by decide) squarefree_f_F3tet natDegree_f_F3tet interpolation_f_F3tet.1
    interpolation_f_F3tet.2.1

/-- The curve `C ⊂ ℙ³` of Example 4.13 (`y² = x⁵ - x³ - 1` over `𝔽_3` via Theorem 3.3(d)). -/
abbrev curveF3tetragonal : Scheme :=
  mainCurve finrank_F9_tet α_F3tet_notMem_range (g := 2) natDegree_f_F3tet βF3tet
    (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet)

/-- The non-split node `Q = Φ(P)` of `curveF3tetragonal`. -/
abbrev nodeQF3tetragonal : CodimensionOnePoint curveF3tetragonal :=
  pointQ finrank_F9_tet α_F3tet_notMem_range (g := 2) natDegree_f_F3tet βF3tet
    (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet) placeF3tet

/-- The conjugate non-split node `Q⁻ = Φ(P⁻)` of `curveF3tetragonal`. -/
abbrev nodeQConjF3tetragonal : CodimensionOnePoint curveF3tetragonal :=
  pointQConj finrank_F9_tet α_F3tet_notMem_range (g := 2) natDegree_f_F3tet βF3tet
    (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet) placeF3tet

/-- **Example 4.13**: for `y² = x⁵ - x³ - 1` over `𝔽_3` with
`φ(x) = x² - x - 1` and `β = 1 ∈ 𝔽_3`, the curve `curveF3tetragonal` has two distinct non-split
nodes, geometric genus `2`, arithmetic genus `4`, `3` rational points over `𝔽_3`, and gonality `4`.
-/
theorem example_F3tetragonal :
    let _ : curveF3tetragonal.IsCurveOver (ZMod 3) :=
      isCurveOver_mainCurve finrank_F9_tet α_F3tet_notMem_range (g := 2) natDegree_f_F3tet
        βF3tet (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet)
    nodeQF3tetragonal ≠ nodeQConjF3tetragonal ∧
      IsNonSplitSingularity (ZMod 3) curveF3tetragonal nodeQF3tetragonal ∧
      IsNonSplitSingularity (ZMod 3) curveF3tetragonal nodeQConjF3tetragonal ∧
      singularLocus (ZMod 3) curveF3tetragonal = {nodeQF3tetragonal, nodeQConjF3tetragonal} ∧
      geometricGenus (ZMod 3) curveF3tetragonal = 2 ∧
      arithmeticGenus (ZMod 3) curveF3tetragonal = 4 ∧
      (curveF3tetragonal ↘ Spec (.of (ZMod 3))).numberOfRationalPoints (ZMod 3) = 3 ∧
      singularGonality (ZMod 3) curveF3tetragonal = 4 := by
  intro _
  obtain ⟨hnsQ, hnsQ', hsing, harith, hpts, -⟩ :=
    thm_construction_d finrank_F9_tet α_F3tet_notMem_range (g := 2) natDegree_f_F3tet βF3tet
      (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet) place_F3tet_restrict
      two_ne_zero_zmod3_sec4 (by decide) squarefree_f_F3tet interpolation_f_F3tet.1
      interpolation_f_F3tet.2.1 place_F3tet_ord_shiftedY β_F3tet_mem_range
  have hδ0 := singularityDegree_pointQInfty_eq_zero finrank_F9_tet α_F3tet_notMem_range (g := 2)
    natDegree_f_F3tet βF3tet (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet)
    le_rfl (by decide)
  have hgeom := geometricGenus_mainCurve finrank_F9_tet α_F3tet_notMem_range (g := 2)
    natDegree_f_F3tet βF3tet (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet)
    two_ne_zero_zmod3_sec4 squarefree_f_F3tet
  have hne := pointQ_ne_pointQConj finrank_F9_tet α_F3tet_notMem_range (g := 2) natDegree_f_F3tet
    βF3tet (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet) place_F3tet_restrict
    two_ne_zero_zmod3_sec4 (by decide) squarefree_f_F3tet interpolation_f_F3tet.1
    interpolation_f_F3tet.2.1 place_F3tet_ord_shiftedY
  have hgon := singularGonality_mainCurve_genus_two_eq_four_of_rationalPlaces_eq_singleton
    finrank_F9_tet α_F3tet_notMem_range natDegree_f_F3tet βF3tet
    (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet) two_ne_zero_zmod3_sec4
    squarefree_f_F3tet interpolation_f_F3tet.1 interpolation_f_F3tet.2.1 β_F3tet_mem_range
    place_F3tet_restrict place_F3tet_ord_shiftedY rationalPlaces_f_F3tet_eq_singleton
  refine ⟨hne, hnsQ, hnsQ', by simpa using hsing, hgeom, ?_, ?_, hgon⟩
  · rw [harith, hδ0]
  · rw [hpts, natCard_rationalPlaces_f_F3tet]

end ExampleF3Tetragonal

/-! ### Section 3: Table 1 Gonality Realizations (`ex:g1max`, `ex:g1cusp`, `ex:g2max`, `g = 4`) -/

section TableTwoRealizations

/-- **Table 1, row 1 (`ex:g1max`)**: `curveG1max` has gonality `2`. -/
theorem gonality_curve_g1max :
    let _ : curveG1max.IsCurveOver F25 :=
      isCurveOver_ellipticCurve finrank_F625 α_g1max_notMem_range natDegree_f_g1max βG1max
        (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
    singularGonality F25 curveG1max = 2 :=
  singularGonality_ellipticCurve finrank_F625 α_g1max_notMem_range natDegree_f_g1max βG1max
    (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) two_ne_zero_F25 squarefree_f_g1max
    interpolation_f_g1max.1 interpolation_f_g1max.2.1 place_g1max_restrict place_g1max_ord_shiftedY

/-- **Table 1, row 2 (`ex:g1cusp`)**: `curveG1cusp` has gonality `3` (the cusp at infinity raises
the gonality from `2` to `3`). -/
theorem gonality_curve_g1cusp :
    let _ : curveG1cusp.IsCurveOver F25 :=
      isCurveOver_mainCurve finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
        (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
    singularGonality F25 curveG1cusp = 3 :=
  singularGonality_mainCurve_genus_one finrank_F625 α_g1max_notMem_range natDegree_f_g1max βG1max
    (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) two_ne_zero_F25 squarefree_f_g1max
    interpolation_f_g1max.1 interpolation_f_g1max.2.1 place_g1max_restrict place_g1max_ord_shiftedY

/-- **Table 1, row 4 (`ex:g2max`)**: `curveG2max` is trigonal (`gon = 3`). -/
theorem gonality_curve_g2max :
    let _ : curveG2max.IsCurveOver F81 :=
      isCurveOver_mainCurve finrank_F6561 α_g2max_notMem_range (g := 2) natDegree_f_g2max βG2max
        (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max)
    singularGonality F81 curveG2max = 3 :=
  singularGonality_mainCurve_of_not_mem_range_two_three finrank_F6561 α_g2max_notMem_range
    (g := 2) le_rfl (by decide) natDegree_f_g2max βG2max (adjoin_hyperellipticY fG2max)
    (hyperellipticY_sq fG2max) two_ne_zero_F81 squarefree_f_g2max interpolation_f_g2max.1
    interpolation_f_g2max.2.1 β_g2max_notMem_range place_g2max_restrict place_g2max_ord_shiftedY

/-- **Table 1, row 7 (`thm:cone`, `g = 4`)**: the genus-four cone curve `curveG4cone` is trigonal
(`gon = 3`). -/
theorem gonality_curve_g4cone :
    let _ : curveG4cone.IsCurveOver (ZMod 3) :=
      isCurveOver_coneCurve finrank_F9_trig α_F3trig_notMem_range (g := 4) le_rfl natDegree_f_g4
        βG4 (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4)
    singularGonality (ZMod 3) curveG4cone = 3 :=
  singularGonality_coneCurve finrank_F9_trig α_F3trig_notMem_range (g := 4) le_rfl natDegree_f_g4
    βG4 (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4) two_ne_zero_zmod3_sec4
    squarefree_f_g4 interpolation_f_g4.1 interpolation_f_g4.2.1 place_g4_restrict
    place_g4_ord_shiftedY

end TableTwoRealizations

attribute [nolint defsWithUnderscore] placeF3tet curveF3tetragonal nodeQF3tetragonal
  nodeQConjF3tetragonal
end Papers.arxiv_2609_22557
