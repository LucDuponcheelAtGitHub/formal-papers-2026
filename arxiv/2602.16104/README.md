# Formalization of *On the discrete Heine-Shephard problem for four lattice polygons* (`arXiv:2602.16104`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Darren Gerrity and Ivan Soprunov, *"On the discrete Heine-Shephard problem for four lattice
polygons"*, `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`, dated 2026-02-18).

---

### 1. Boundary of $w_1, w_2$ in Semigroup Realizability (`Prop 4.3` and `Thm 4.5(2)`)

- **Source location (`arXiv:2602.16104`)**:
  Section 4, Proposition 4.3 (`\label{P:semigroup}`, `HS-problem-four-polygons-2-9-26.tex`
  lines 508–511) and Theorem 4.5(2) (`\label{T:diagram}`, lines 580–592).
- **Statement note**:
  Proposition 4.3 and Theorem 4.5(2) assume only that $w_1, w_2 \in \mathbb{Z}_{\ge 0}$ are not
  both zero and assert that $m_1 \frac{w_1}{d} + m_2 \frac{w_2}{d} \in \Phi_{w_1, w_2}$ for all
  $m_1, m_2 \in \mathbb{Z}_{\ge 0}$, where $d = \gcd(w_1, w_2)$. In the proof (line 525), the
  constructions $P_0 = \mathrm{conv}\{(0,0), (w_1/d, w_1), (w_1/d, w_1 - r_2)\}$ and
  $Q_0 = \mathrm{conv}\{(0,0), (0, r_1), (w_2/d, w_2)\}$ require both $w_1 > 0$ and $w_2 > 0$.
  Whenever $w_1 = 0$ and $w_2 > 1$ (e.g., $w_1 = 0, w_2 = 2$), one has $d = \gcd(0, w_2) = w_2$, so
  taking $(m_1, m_2) = (0, 1)$ gives $0 \cdot 0 + 1 \cdot 1 = 1 \in S_{0, w_2}$. However, any
  lattice polygon $P \in \mathcal{P}(\mathbb{Z}^2)$ with $w_{e_2}(P) = 0$ is a horizontal lattice
  segment, so $\mathrm{V}(P, Q) = w_{e_2}(Q) \mathrm{Vol}_1(P) = w_2 \mathrm{Vol}_1(P)$ is a
  multiple of $w_2$, and $1 \notin \Phi_{0, w_2}$. Symmetrically, semigroup realizability fails
  whenever $w_1 > 1$ and $w_2 = 0$. Conversely, when $(w_1, w_2) \in \{(0, 1), (1, 0)\}$, every
  combination $m_1 (w_1/d) + m_2 (w_2/d) \ge 0$ is realized by a lattice segment pair. Thus, under
  Section 4's standing assumption $(w_1, w_2) \neq (0, 0)$, Proposition 4.3 holds if and only if
  $(w_1 > 0 \land w_2 > 0) \lor (w_1, w_2) = (0, 1) \lor (w_1, w_2) = (1, 0)$.
- **Lean counterexamples & amended statements** (`DiscreteDiagramSemigroup.lean`):
  - Counterexamples: [`erratum_prop_4_3_not_mem_of_zero_gt_one`](Papers/arxiv_2602_16104/DiscreteDiagramSemigroup.lean),
    [`erratum_prop_4_3_not_mem_of_gt_one_zero`](Papers/arxiv_2602_16104/DiscreteDiagramSemigroup.lean), and
    [`erratum_prop_4_3_counterexample`](Papers/arxiv_2602_16104/DiscreteDiagramSemigroup.lean) prove `1 ∉ Φ_{0, w₂}` for
    all `w₂ > 1` and `1 ∉ Φ_{w₁, 0}` for all `w₁ > 1`.
  - Repair: [`prop_4_3_semigroup`](Papers/arxiv_2602_16104/DiscreteDiagramSemigroup.lean) assumes the exact condition
    `(0 < w₁ ∧ 0 < w₂) ∨ (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0)`.

---

### 2. Positivity of $w_1, w_2$ for Remainder Well-Definedness (`Prop 4.4` and `Thm 4.5(3)`)

- **Source location (`arXiv:2602.16104`)**:
  Section 4, Proposition 4.4 (`\label{P:mod-saturation}`, `HS-problem-four-polygons-2-9-26.tex`
  lines 538–543) and Theorem 4.5(3) (`\label{T:diagram}`, lines 580–599), under the Section 4
  standing assumption at line 483 (`"the widths are not both zero"`).
- **Statement note**:
  Line 536 defines `$m \bmod n$` as the division remainder when $m$ is divided by $n$, and
  Proposition 4.4 / Theorem 4.5(3) form $\beta = \min\{w_1 \bmod w_2,\ w_2 \bmod w_1\}$. While
  line 483 rules out $(w_1, w_2) = (0, 0)$, the cases $(0, w_2)$ and $(w_1, 0)$ (with the other
  width positive) leave one of $w_1 \bmod w_2$ or $w_2 \bmod w_1$ undefined mathematically due to
  division by zero (and in the proof at line 546, ordering $w_1 \le w_2$ requires $0 \le r_2 < w_1$,
  hence $w_1 > 0$). Thus `prop_4_4_mod_saturation` and `thm_4_5_diagram` in
  [`DiscreteDiagramSemigroup.lean`](Papers/arxiv_2602_16104/DiscreteDiagramSemigroup.lean) assume `0 < w₁` and `0 < w₂` so
  that both remainders modulo $w_1$ and $w_2$ are well-defined.

---

### 3. Positivity of $b$ in the GCD Quotient Identity (`Lemma 6.1`)

- **Source location (`arXiv:2602.16104`)**:
  Section 6, Lemma 6.1 (`\label{L:simpleNT}`, `HS-problem-four-polygons-2-9-26.tex`
  lines 703–705).
- **Statement note**:
  Lemma 6.1 is stated for arbitrary $a_1, a_2, b \in \mathbb{Z}$ satisfying $\gcd(a_1, a_2, b) = 1$,
  claiming
  $$\gcd\left(\frac{b}{\gcd(a_1, b)}, \frac{b}{\gcd(a_2, b)}\right) = \frac{b}{\gcd(a_1, b)\gcd(a_2, b)}.$$
  When $b < 0$, the greatest common divisor on the left-hand side is positive while the right-hand
  side is negative. Specifically, at $(a_1, a_2, b) = (2, 3, -6)$, both denominators
  $\gcd(2, -6) = 2$ and $\gcd(3, -6) = 3$ are nonzero and $\gcd(2, 3, -6) = 1$, yet the
  left-hand side equals $\gcd(-3, -2) = 1$ while the right-hand side equals $-6 / (2 \cdot 3) = -1$.
  In addition, when $b = 0$ and $a_1 = 0$ (e.g. $(0, 1, 0)$), $\gcd(a_1, b) = 0$ causes division
  by zero. In Theorem 6.2 (`HS-problem-four-polygons-2-9-26.tex` line 765), the lemma is applied
  exclusively with $b = v_{14} > 0$.
- **Lean counterexample & amended statement** (`BoundaryRealizability.lean`):
  - Counterexample: [`erratum_lemma_6_1_counterexample`](Papers/arxiv_2602_16104/BoundaryRealizability.lean) proves the
    negation of the identity at `(2, 3, -6)` with nonzero denominators.
  - Repair: [`lemma_6_1_simple_nt`](Papers/arxiv_2602_16104/BoundaryRealizability.lean) and
    [`nat_gcd_div_gcd_eq`](Papers/arxiv_2602_16104/BoundaryRealizability.lean) add the sharp hypothesis `0 < b`.

---

### Minor Typographical Notes

The following harmless typographical slips appear in compiled proof or remark prose and do not
affect the theorem statements formalized:

- **Proposition 2.2(2) proof (`HS-problem-four-polygons-2-9-26.tex`, line 415)**: $\mathrm{V}(P, Q)$
  stands for $\mathrm{V}(P, \Delta_2)$.
- **Proposition 4.2 proof (`HS-problem-four-polygons-2-9-26.tex`, line 501)**: "part (2) of
  Proposition 2.2" refers to part (1) of Proposition 2.2 ($\mathrm{V}(P, I) = w_u(P)\mathrm{Vol}_1(I)$).
- **Proposition 5.2 proof (`HS-problem-four-polygons-2-9-26.tex`, line 692)**: $\lambda_i P$ stands
  for $\lambda_i P_i$.
- **Theorem 7.1 proof (`HS-problem-four-polygons-2-9-26.tex`, line 843)**: $\mathcal{P}(\mathbb{Z}_2)$
  stands for $\mathcal{P}(\mathbb{Z}^2)$.
- **Remark 8.2 (`HS-problem-four-polygons-2-9-26.tex`, line 897)**: the 1-based indices
  $(v_{i2}, v_{i3})$ stand for $(v_{i3}, v_{i4})$ for $i = 1, 2$ (0-indexed `(0, 2)`, `(0, 3)` and
  `(1, 2)`, `(1, 3)` in [`remark_8_2_non_realizable`](Papers/arxiv_2602_16104/InteriorPolygons.lean)).

## Source & Attribution

- **Title**: *On the discrete Heine-Shephard problem for four lattice polygons*
- **Author(s)**: Darren Gerrity, Ivan Soprunov
- **Copyright**: Copyright © 2026 Darren Gerrity, Ivan Soprunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16104 (`arXiv:2602.16104v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of Darren Gerrity and Ivan Soprunov, *"On the discrete
Heine-Shephard problem for four lattice polygons"* (`arXiv:2602.16104`,
`HS-problem-four-polygons-2-9-26.tex`, dated 2026-02-18), inside
`namespace Papers.arxiv_2602_16104` **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no axiomatized external pillars and no open-conjecture hypotheses:

1. **Planar Mixed Areas, Support Formula, and Esterov–Gusev 2D Characterization (Sections 1–3)**:
   Nonempty planar lattice polygons `IsLatticePolygon`, lattice segments `latticeSeg` /
   `IsLatticeSeg` with lattice length `latticeSegLength`, affine unimodular transformations
   `unimodularAffine` ($\mathrm{AGL}_2(\mathbb{Z})$), normalized area `normVol2` and mixed area
   `normMixedArea`, properties (a)–(e) (nonnegativity, monotonicity, independent lattice-translation
   invariance, simultaneous unimodular-affine invariance, Minkowski bilinearity), Minkowski's
   inequality (`normVol2_mul_le_normMixedArea_sq`), segment determinant formulas and the
   zero-mixed-area characterization (`normMixedArea_eq_zero_iff`), outer support faces and
   support-function formulas `(2.3)`–`(2.4)` (`normMixedArea_eq_sum_supportVal_mul_latticeSegLength`,
   `normMixedArea_eq_sum_supportVal_normalized`), Example 2.1 (`example_2_1`), Proposition 2.2
   (`normMixedArea_latticePolygon_latticeSeg`, `normMixedArea_stdSimplex2_eq_min_dilate`),
   Proposition 2.3 (the 2D Esterov–Gusev classification `prop_2_3_esterov_gusev`), and Proposition 3.1
   characterizing $\mathcal{V}^{\mathrm{sf}}_{3,2}(\mathbb{Z})$ (`SFV32Int_eq_setOf_sfForm3`).
2. **The Discrete Diagram $(w_u(P), \mathrm{V}(P, Q), w_u(Q))$ (Section 4)**:
   Unimodular direction invariance and symmetry of the discrete diagram $\Phi$ and its sections
   $\Phi_{w_1, w_2}$ (`discreteDiagram_eq_of_isPrimitiveVec`, `diagramSection_comm`), the
   continuous diagram description in Remark 4.1 (`continuousDiagram_eq`), the arithmetic gap
   Proposition 4.2 (`prop_4_2_diagram_gap`) and small-mixed-area segment dichotomy
   (`normMixedArea_lt_gcd_e2_imp_isLatticeSeg_or_div_le`), semigroup realizability Proposition 4.3
   (`prop_4_3_semigroup`), modular saturation Proposition 4.4 (`prop_4_4_mod_saturation`), and
   Theorem 4.5 (`thm_4_5_diagram`). In Proposition 4.3, the formalization supplies the sharp
   condition `(0 < w₁ ∧ 0 < w₂) ∨ (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0)` alongside counterexamples
   for all other nonzero pairs (`erratum_prop_4_3_not_mem_of_zero_gt_one`,
   `erratum_prop_4_3_not_mem_of_gt_one_zero`, `erratum_prop_4_3_counterexample`), while
   Proposition 4.4 and Theorem 4.5 assume `0 < w₁` and `0 < w₂` so that both remainders
   $w_1 \bmod w_2$ and $w_2 \bmod w_1$ are well-defined (see `## Formalization Notes`). For
   Remark 4.6 at `(w₁, w₂) = (30, 50)`, we prove `7 ∈ Φ_{30, 50}` (`seven_mem_diagramSection_30_50`),
   `{0, 3} ∪ ℤ_{≥ 5} ⊆ Φ_{30, 50}` (`diagramSection_30_50_supset`), family exclusions across
   lattice-segment pairs (`remark_4_6_not_realized_by_seg`), homothetic pairs
   (`remark_4_6_not_realized_by_homothetic`), and the three non-homothetic pairs of Figure 4.4
   (`remark_4_6_not_realized_by_fig_4_4`), and unconditionally deduce `4 ∉ Φ_{30, 50}`
   (`four_not_mem_diagramSection_30_50`) and `Φ_{30, 50} = {0, 3} ∪ ℤ_{≥ 5}`
   (`diagramSection_30_50_eq`, `diagramSection_30_50_eq_of_isPrimitiveVec`) under standard Lean
   axioms.
3. **The Sets $\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z})$ and $\mathrm{Pl}_{4,2}(\mathbb{Z})$ and Boundary Realizability (Sections 5–6)**:
   $S_4$ permutation invariance (`permForm4_*`), $\mathbb{N}^4$ variable-scaling invariance
   (`scaleForm4_*`), $\mathbf{K}_4$-primitivity (`IsK4Primitive`), and Proposition 5.2
   (`prop_5_2_reduction`). In Section 6, Lemma 6.1 is proved under the sharp positivity hypothesis
   `0 < b` (`lemma_6_1_simple_nt`) together with a counterexample at `(2, 3, -6)` (see
   `## Formalization Notes`), followed by the Generalized CRT solver (`crt_linear_system`) and
   Theorem 6.2 (`thm_6_2_boundary_realizability`, `IsBoundaryPl42Int.mem_SFV42Int`) realizing every
   boundary point of $\mathrm{Pl}_{4,2}(\mathbb{Z})$ by four lattice segments.
4. **Interior Realizable and Non-Realizable Families (Sections 7–8)**:
   Strict positivity and strict Plücker inequalities on interior points
   (`IsInteriorPl42Int.pos_edgeCoeff4`, `IsInteriorPl42Int.strict_plucker`), Theorem 7.1
   (`thm_7_1_two_ones`) realizing all interior points with two adjacent `1` coordinates, Theorem 8.1
   (`thm_8_1_non_realizable`) establishing non-realizability of the family `(1, a, b, ac, bc, r)`,
   the Remark 8.2 criterion (`remark_8_2_non_realizable`), explicit non-vacuity witnesses
   (`nonvacuity_interior_non_realizable`, `nonvacuity_interior_realizable`), and proper containment
   $\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z}) \subsetneq \mathrm{Pl}_{4,2}(\mathbb{Z})$
   (`Pl42Int_not_subset_SFV42Int`).

## Module Structure & Source Correspondence

| Module | Source Location (`HS-problem-four-polygons-2-9-26.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2602_16104/Defs.lean) | §1, §2, §4 (`e:mv`, `e:polarization-2`, `S:diagram`) | `IsLatticePolygon`, `latticeSeg`, `IsLatticeSeg`, `latticeSegLength`, `stdSimplex2`, `unitSquare2`, `unimodularAffine`, `normVol2`, `normMixedArea`, `supportVal`, `dirLatticeWidth`, `continuousDiagram`, `discreteDiagram`, `diagramSection` |
| [`QuadForms.lean`](Papers/arxiv_2602_16104/QuadForms.lean) | §3 (`P:sf-3`), §5, §6 (`S:boundary`) | `sfForm3`, `SFV32Int`, `quadForm4`, `edgeCoeff4`, `IsSFQuadForm4`, `SFV42`, `Pl42`, `SFV42Int`, `Pl42Int`, `IsK4Primitive`, `IsBoundaryPl42Int`, `IsInteriorPl42Int`, `permForm4`, `scaleForm4` |
| [`MixedArea.lean`](Papers/arxiv_2602_16104/MixedArea.lean) | §1–2 (`e:volume-poly-dim2`, `e:Mink-ineq`, `(a)`–`(e)`) | `normVol2_stdSimplex2`, `normVol2_unitSquare2`, `normVol2_add_smul`, `normMixedArea_eq_normVol2_sub`, `normMixedArea_mono`, `normMixedArea_vadd`, `normMixedArea_image_unimodularAffine`, `normMixedArea_add_smul_left`, `normVol2_mul_le_normMixedArea_sq` |
| [`SegmentMixedArea.lean`](Papers/arxiv_2602_16104/SegmentMixedArea.lean) | §2 (`\label{e:polarization-2}` & vanishing criterion) | `normVol2_segment`, `normMixedArea_segment`, `normMixedArea_latticeSeg`, `normMixedArea_eq_zero_iff`, `IsLatticePolygon.eq_latticeSeg_of_normVol2_eq_zero`, `normMixedArea_eq_zero_iff_latticePolygon` |
| [`SupportFormula.lean`](Papers/arxiv_2602_16104/SupportFormula.lean) | §2 (`e:support-function`, `e:support-function-normalized`) | `outerSupportFace`, `primitiveOuterNormals`, `normMixedArea_eq_sum_supportVal_mul_latticeSegLength`, `normMixedArea_eq_sum_supportVal_normalized`, `normMixedArea_eq_sum_supportVal_mul_latticeSegLength_latticePolygon` |
| [`LatticeWidth.lean`](Papers/arxiv_2602_16104/LatticeWidth.lean) | §2, §4 (`S:diagram`) | `IsLatticePolygon.exists_int_eq_supportVal`, `IsLatticePolygon.exists_nat_eq_normMixedArea`, `IsLatticePolygon.exists_nat_eq_dirLatticeWidth`, `dirLatticeWidth_latticePolytope`, `dirLatticeWidth_image_unimodularAffine` |
| [`Preliminaries.lean`](Papers/arxiv_2602_16104/Preliminaries.lean) | §2 (`F:example`, `P:two-instances`) | `normMixedArea_latticeTriangle`, `example_2_1`, `normMixedArea_latticePolygon_latticeSeg`, `normMixedArea_stdSimplex2_eq_min_dilate` |
| [`EsterovGusev.lean`](Papers/arxiv_2602_16104/EsterovGusev.lean) | §2 (`P:EG-2d`), §3 (`P:sf-3`) | `IsLatticePolygon.isUnimodularTriangle_of_normVol2_eq_one`, `prop_2_3_esterov_gusev`, `sfForm3_realized_by_latticeSeg`, `sfForm3_mem_SFV32Int`, `SFV32Int_eq_setOf_sfForm3` |
| [`DiscreteDiagramGap.lean`](Papers/arxiv_2602_16104/DiscreteDiagramGap.lean) | §4 (`S:diagram`, Remark 4.1, `P:gap`) | `discreteDiagram_eq_of_isPrimitiveVec`, `diagramSection_eq_of_isPrimitiveVec`, `continuousDiagram_eq`, `normMixedArea_lt_gcd_e2_imp_isLatticeSeg_or_div_le`, `prop_4_2_diagram_gap` |
| [`DiscreteDiagramSemigroup.lean`](Papers/arxiv_2602_16104/DiscreteDiagramSemigroup.lean) | §4 (`P:semigroup`, `P:mod-saturation`, `T:diagram`) | `erratum_prop_4_3_not_mem_of_zero_gt_one`, `erratum_prop_4_3_not_mem_of_gt_one_zero`, `erratum_prop_4_3_counterexample`, `prop_4_3_semigroup`, `prop_4_4_mod_saturation`, `thm_4_5_diagram` |
| [`DiscreteDiagram.lean`](Papers/arxiv_2602_16104/DiscreteDiagram.lean) | §4 (Remark 4.6, `F:non-homothetic`, `F:polyhedra`) | `seven_mem_diagramSection_30_50`, `diagramSection_30_50_supset`, `remark_4_6_not_realized_by_seg`, `remark_4_6_not_realized_by_homothetic`, `fig44Pair`, `remark_4_6_not_realized_by_fig_4_4`, `four_not_mem_diagramSection_30_50`, `diagramSection_30_50_eq` |
| [`PluckerReduction.lean`](Papers/arxiv_2602_16104/PluckerReduction.lean) | §5 (`P:reduction`) | `IsLatticePolygon.nat_smul`, `IsLatticeSeg.nat_smul`, `edgeCoeff4_permForm4`, `edgeCoeff4_scaleForm4`, `permForm4_mem_Pl42Int_iff`, `scaleForm4_mem_SFV42Int`, `prop_5_2_reduction` |
| [`BoundaryRealizability.lean`](Papers/arxiv_2602_16104/BoundaryRealizability.lean) | §6 (`S:boundary`, `L:simpleNT`, `e:CRT`, Thm 6.2) | `erratum_lemma_6_1_counterexample`, `nat_gcd_div_gcd_eq`, `lemma_6_1_simple_nt`, `crt_linear_system`, `thm_6_2_boundary_realizability`, `IsBoundaryPl42Int.mem_SFV42Int` |
| [`InteriorPolygons.lean`](Papers/arxiv_2602_16104/InteriorPolygons.lean) | §7 (`T:two-ones`), §8 (`T:non-realizable`, Rem 8.2) | `IsInteriorPl42Int.pos_edgeCoeff4`, `IsInteriorPl42Int.strict_plucker`, `thm_7_1_two_ones`, `nonRealizableFamily`, `remark_8_2_non_realizable`, `thm_8_1_non_realizable`, `Pl42Int_not_subset_SFV42Int` |
| [`Papers/arxiv_2602_16104.lean`](Papers/arxiv_2602_16104/) | Umbrella module | Re-exports all modules above |
