# `arxiv-2610.39317`: Linear Hereditary Quasirandomness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jun Yue, *"Linear hereditary quasirandomness"*
(`arXiv:2610.39317`, `linear_quasirandomness_clean.tex`).

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, theorems, corollaries, and remarks in Jun Yue,
*"Linear hereditary quasirandomness"* (`arXiv:2610.39317`,
`linear_quasirandomness_clean.tex`), are formalized faithfully in
`Papers.arxiv_2610_39317` without mathematical modifications.

## Source & Attribution

- **Title**: *Linear hereditary quasirandomness*
- **Author(s)**: Jun Yue
- **Copyright**: Copyright © 2026 Jun Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.39317 (`arXiv:2610.39317v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live strictly inside `namespace Papers.arxiv_2610_39317`, exported by
[`Papers/arxiv-2610.39317.lean`](Papers/arxiv_2610_39317/). Every compiled theorem, proposition,
lemma, corollary, and remark in `linear_quasirandomness_clean.tex`
is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s, zero external axioms, and zero unproved conjecture hypotheses. In particular:

- **Main Theorem (`theorem_main`)**: For every finite simple graph `H` with at least one edge and
  every `p ∈ (0, 1)`, there exists `C = C(H, p) > 0` such that every finite graph `G` of order
  `n ≥ 1` satisfying `HereditaryCountPropWith mode H p δ G` (for `δ ≥ 0`, under either injective
  or homomorphism counting) satisfies `edgeDiscrepancy G p ≤ C * δ`.
- **Conlon–Fox–Sudakov Conjecture (`conlon_fox_sudakov_linear_conjecture`)**: States
  `ConlonFoxSudakovLinearConjecture` and proves it affirmatively from `theorem_main`.
- **Corollaries (`corollary_linear`, `corollary_prescribed`)**: Proves the triangle-free hereditary
  edge-count corollary from the stronger triangle-free local estimate (`proposition_local`), and the
  prescribed-set subgraph counting bound across arbitrary (not necessarily disjoint) subsets
  `S : U' → Finset V` for both injective and homomorphism counting.
- **Explicit Cycle Expansions (`cycleFour_local`, `cycleFive_local`, `cycleFour_main`,
  `cycleFive_main`)**: Formalizes the Appendix A one-root and two-root star expansions and
  global bounds for `C_4` and `C_5`.
- **Sharpness & Parameter Dependence (`proposition_sharpness`, `proposition_fixeddensity`,
  `constant_lower_bound_of_sharpness`, `constant_lower_bound_cycleFour`)**: Proves linear order
  optimality with asymptotic ratio `(m p^{m-1})^{-1}` (and `(4 p^3)^{-1}` for `C_4`), as well as
  sharpness at prescribed overall density `2 e(G)/n^2 = p + O(n^{-2})` (exact for rational `p`),
  and verifies joint intended-domain non-vacuity (`joint_nonvacuity_cycleFour`).

See `## Formalization Notes` for formalization notes (`None.`).

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv-2610.39317.lean`](Papers/arxiv_2610_39317/) | Paper umbrella module exporting the formalization |
| [`Defs.lean`](Papers/arxiv_2610_39317/Defs.lean) | Core definitions (`CountingMode`, `edgeDiscrepancy`, `hereditaryCountWith`, `HereditaryCountPropWith`, `prescribedCopyCountWith`, `adjGraphon`, `kernelCutNorm`, `kernelOp`, `kernelComp`, `weightedHomDensity`, `rootedOneDensity`, `rootedTwoDensity`, `avgRootedOneDensity`, `avgRootedTwoDensity`, `hereditaryDefect`, `multilinearDefectForm`) and graphon/cut-norm bridges (Sections 1, 2.1) |
| [`WeightedCounting.lean`](Papers/arxiv_2610_39317/WeightedCounting.lean) | Two-kernel weighted counting lemma `lemma_counting` (Section 4) |
| [`Polarization.lean`](Papers/arxiv_2610_39317/Polarization.lean) | Polarization bound `lemma_polarization` and averaged rooted bounds `corollary_rooted` (Section 2.1) |
| [`RademacherDiscrepancy.lean`](Papers/arxiv_2610_39317/RademacherDiscrepancy.lean) | Rademacher fourth-moment finite-size discrepancy lower bound `lemma_finitecut` (Section 4) |
| [`WeightedConversion.lean`](Papers/arxiv_2610_39317/WeightedConversion.lean) | Subset-to-function hereditary defect conversion `lemma_weighted` (Section 4) |
| [`SignedKernels.lean`](Papers/arxiv_2610_39317/SignedKernels.lean) | Exact real Grothendieck constant `grothendieckConst` (`1 ≤ K_G ≤ 8`), cut-norm duality, operator bounds `lemma_operators`, and fourth-power trace `lemma_fourthtrace` (Section 2.2) |
| [`PatternConditioning.lean`](Papers/arxiv_2610_39317/PatternConditioning.lean) | Induced-pattern weighted density bounds `lemma_patterns` for `P_4`, `2K_2`, and `C_4` (Section 2.2) |
| [`InducedPatterns.lean`](Papers/arxiv_2610_39317/InducedPatterns.lean) | Nonstar triangle-free bounds `lemma_nonstar`, paw/diamond bounds `lemma_pawdiamond`, Wolk's universal-vertex lemma, and the five-pattern theorem `lemma_fivepatterns` (Section 2.2) |
| [`GeneralLocalMaps.lean`](Papers/arxiv_2610_39317/GeneralLocalMaps.lean) | General degree-variance bound `lemma_generaldegree` and selected-edge/marginal map bounds `lemma_mapbounds` (Sections 3.1–3.2) |
| [`EdgeSubstitution.lean`](Papers/arxiv_2610_39317/EdgeSubstitution.lean) | Large-star two-root bounds `lemma_largestars` and edge-substitution bound `lemma_substitution` (Section 3.2) |
| [`GeneralLocal.lean`](Papers/arxiv_2610_39317/GeneralLocal.lean) | Marginal left inverse `lemma_marginalinverse`, composed correction bound `lemma_squaredcorrection`, and general local recovery `proposition_general_local` (Section 3.3) |
| [`Qualitative.lean`](Papers/arxiv_2610_39317/Qualitative.lean) | Qualitative hereditary quasirandomness `lemma_qualitative` via regularity, multipartite counting, and multicolor Ramsey bounds (Section 4) |
| [`StarExpansions.lean`](Papers/arxiv_2610_39317/StarExpansions.lean) | Centered degree-deviation and triangle-free star expansion identities (Section 5) |
| [`TriangleFreeLocal.lean`](Papers/arxiv_2610_39317/TriangleFreeLocal.lean) | Triangle-free degree and two-root bounds (`lemma_degree`, `lemma_tworoot`), `proposition_local`, and girth-`≥ 5`/acyclic quadratic refinements `remark_girthfive` (Section 5) |
| [`CycleExpansions.lean`](Papers/arxiv_2610_39317/CycleExpansions.lean) | Explicit `C_4` and `C_5` one-root and two-root star expansions and local recovery bounds (Appendix A) |
| [`HoeffdingSampling.lean`](Papers/arxiv_2610_39317/HoeffdingSampling.lean) | Finite-graph Hoeffding concentration sampling for inhomogeneous independent edge probabilities (Section 6) |
| [`Sharpness.lean`](Papers/arxiv_2610_39317/Sharpness.lean) | Counting-to-hereditary bridge and asymptotic sharpness `proposition_sharpness` (Section 6) |
| [`BipartitePerturbation.lean`](Papers/arxiv_2610_39317/BipartitePerturbation.lean) | Balanced two-part perturbation kernel estimates and prescribed-edge-count modification (Section 6) |
| [`FixedDensitySharpness.lean`](Papers/arxiv_2610_39317/FixedDensitySharpness.lean) | Sharpness at prescribed overall density `proposition_fixeddensity` and joint intended-domain non-vacuity witness `joint_nonvacuity_cycleFour` (Section 6) |
| [`Main.lean`](Papers/arxiv_2610_39317/Main.lean) | Fixed-accuracy reduction, `theorem_main`, `conlon_fox_sudakov_linear_conjecture`, `corollary_linear`, `corollary_prescribed`, `cycleFour_main`, `cycleFive_main`, and sharpness constant lower bounds (Sections 1, 4, 6, Appendix A) |
