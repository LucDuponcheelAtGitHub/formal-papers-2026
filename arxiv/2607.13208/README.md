# Formalization of *The Action of the Lie Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs* (`arXiv:2607.13208`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Leonid Bedratyuk, *"The Action of the Lie Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs"* (`arXiv:2607.13208`, compiled LaTeX source `stattya_sl_n_colored_graphs_eng.tex`, lines 1–1831, 0 figures), inside `namespace Papers.arxiv_2607_13208`.

## Source & Attribution

- **Title**: *The Action of the Lie Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs*
- **Author(s)**: Leonid Bedratyuk
- **Copyright**: Copyright © 2026 Leonid Bedratyuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13208 (`arXiv:2607.13208v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version provenance**: The staged source directory contains `SOURCE_LICENSE.txt` and `stattya_sl_n_colored_graphs_eng.tex` identifying the preprint as `arXiv:2607.13208` (dated 2026-07-14; no separate versioned metadata file is present in the staged folder).
- **Coverage**: All compiled mathematical definitions, constructions, lemmas, theorems, and worked examples across Sections 2–7 of `stattya_sl_n_colored_graphs_eng.tex` are formalized faithfully on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers. Three results are proved in strictly more general form while remaining immediately applicable to the paper's stated hypotheses:
  - `coloredGraphDiagLieRep_single` holds for all `a, b : Fin n` (including `a = b`, where it reduces to `|S_a| • x_c`).
  - `connected_multicoloredJohnsonGraph` proves connectivity whenever `∑ a, α a = m` (covering both the one-color trivial case and the case with at least two positive coordinates).
  - `thetaMin_twoState` establishes `θ_min = -min(k, m - k)` for all `k ≤ m` (in particular for `0 < k < m`).

## Module Map & Formalized Results

All declarations live in `namespace Papers.arxiv_2607_13208` and are exported via [`Papers/arxiv_2607_13208.lean`](Papers/arxiv_2607_13208/).

1. [`TensorAction.lean`](Papers/arxiv_2607_13208/TensorAction.lean) (Sections 2–3):
   - Matrix units `matrixUnit`, commutator identity `matrixUnit_commutator`, Cartan elements `slCartan`, diagonal Lie representation `diagLieRep` (`diagLieRep_eq_differential_tensorPowerRep`), `diagSlRep`, state-changing operators `tensorUnitOp` with `tensorUnitOp_commutator` and explicit action `tensorUnitOp_tensorPowerBasis`.
   - Symmetric group action `permRep`, `permAlgHom`, conjugation `factorOp_conj_perm`, and `S_m`-compatibility (`commute_perm_diagLieRep`, `commute_permAlgHom_diagLieRep`, `commute_perm_diagSlRep`).
   - Colored graphs `ColoredGraph`, `ColoredGraphSpace`, `coloredGraphBasis`, tensor-power identification `coloredGraphEquivTensorPower`, two-state `sl_2`-triple `isSl2Triple_twoState`, weight subspaces `weightSubspace` (`weightSubspace_eq_weightSpace`), direct-sum decomposition `isInternal_weightSubspace`, and weight-space transitions `tensorUnitOp_mapsTo_weightSubspace`.
2. [`JohnsonGraph.lean`](Papers/arxiv_2607_13208/JohnsonGraph.lean) (Section 4):
   - Multicolored Johnson graph `multicoloredJohnsonGraph` on `MultisliceVertex m n α`, Hamming-distance characterization `multicoloredJohnsonGraph_adj_iff_hamming`, colored-graph bijection `coloredGraphMultisliceEquiv`, and two-state isomorphism `multicoloredJohnsonGraphTwoEquiv` to `SimpleGraph.johnsonGraph`.
   - Stabilizer `youngFiberSubgroup`, product identification `youngFiberSubgroupMulEquiv`, coset bijection `quotientYoungFiberSubgroupEquiv`, `S_m`-module isomorphism `nonempty_equiv_weightSubspace_permutationModule` with `TauCeti.permutationModule`, orbital graphs `pairOrbitalGraph`, transposition class sum `transpositionClassSum`, and `permAlphaAlgHom_transpositionClassSum`.
   - Two-state Specht multiplicity `twoState_specht_multiplicity`, multiplicity-freeness `twoState_permutationModule_multiplicityFree`, Gelfand pair `isGelfandPair_youngFiberSubgroup_twoState`, and the `(1, 1, 1)` counterexample (`not_isGelfandPair_three_ones`, `specht_two_one_dim_and_multiplicity_three_ones`, `noncommutative_commutant_three_ones`).
3. [`Spectrum.lean`](Papers/arxiv_2607_13208/Spectrum.lean) (Section 5):
   - Operator formula `adjacency_formula` (`A_α = (1/2) (∑_{a ≠ b} E_{ab} E_{ba} - (n - 1) m I)` on `C_α`), two-state formula `adjOp_twoState`, and global quadratic Casimir identity `diagGlCasimir_eq_add_permAlgHom`.
   - Quadratic Casimir eigenvalues `casimir_eigenvalue_glIrreducible` and `casimir_eigenvalue_weylRepOfShape` (`c_λ = ∑_a λ_a(λ_a + n - 1 - 2a)`).
   - Schur–Weyl weight blocks `schurWeylWeightBlock` (`isInternal_schurWeylWeightBlock`, `finrank_schurWeylWeightBlock`), eigenvalue theorem `spectrum_schurWeylWeightBlock` (`θ_{λ,α}`), full eigenspace decomposition `finrank_eigenspace_adjOp`, centrality `adjOp_mem_center_commutantEnd` in `commutantEnd m α`, and classical Johnson spectrum `johnsonEigenvalue_twoRow`.
4. [`Applications.lean`](Papers/arxiv_2607_13208/Applications.lean) (Section 6):
   - Vertex count `card_multisliceVertex` and valency/regularity (`degreeAlpha_eq_choose_sub`, `isRegularOfDegree_multicoloredJohnsonGraph`).
   - One-color singleton connectivity `connected_multicoloredJohnsonGraph_of_atMostOnePos` and general Hamming-distance connectivity `preconnected_multicoloredJohnsonGraph`, `connected_multicoloredJohnsonGraph`.
   - Eigenvalue reality `johnsonEigenvalue_im_eq_zero`, normalized adjacency bridge `degreeAlpha_mul_minNormEig_eq_thetaMin`, negativity `thetaMin_neg`, Hoffman bound `hoffman_bound_multicoloredJohnsonGraph`, two-state minimum eigenvalue `thetaMin_twoState`, and complete analysis of `J(3; (1, 1, 1))` (`spectrum_three_ones_indiscrete`, `spectrum_three_ones_ones`, `spectrum_three_ones_twoRow`, `thetaMin_three_ones`, `multicoloredJohnsonGraph_three_ones_iso_completeBipartite`, `hoffman_bound_three_ones_sharp`).
5. [`ThreeState.lean`](Papers/arxiv_2607_13208/ThreeState.lean) (Section 7):
   - Explicit `sl_3` generators `sl3H1`, `sl3H2`, and root operators on `coloredGraphBasis N 3`.
   - Symmetrized elements `symElem`, `coloredGraphSymElem`, subspace `symmetrizedSubspace` (`symmetrizedSubspace_eq_invariants`), explicit `sl_3`-invariance and transition formulas `tensorUnitOp_{01,10,02,20,12,21}_symElem` and `diagSlRep_{sl3H1,sl3H2}_symElem`.
   - Divided-power map and `sl_3`-module isomorphism `symmetrizedEquivSymPower` (`𝒮_m^{(3)} ≃ Sym^m(ℂ^3)`), with explicit divided-power formula `symmetrizedEquivSymPower_symElem` and action check `symPowerLieRep_01_symmetrizedEquiv`.
