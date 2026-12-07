# Formalization of *L-fuzzy simplicial homology* (`arXiv:2604.08166v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization under standard Lean axioms of the mathematical
definitions, constructions, lemmas, propositions, theorems, corollaries, worked chromatic TDA
computations, and remarks in:

> Javier Perera-Lago, Alvaro Torras-Casas, and Rocio Gonzalez-Diaz,
> *L-fuzzy simplicial homology*, `arXiv:2604.08166v1` (2026).

## Formalization Notes

The notes below record five minor statement discrepancies encountered when formalizing
Javier Perera-Lago, Alvaro Torras-Casas, and Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology*
(`arXiv:2604.08166v1`, `main.tex`). Each item below cites the exact
compiled location in `arXiv:2604.08166v1`, points to a compiling counterexample to the literal
unamended wording on canonical carriers in `namespace Papers.arxiv_2604_08166`, and records the
amended theorem proved under standard Lean axioms.

---

### 1. Example 2.3 (`\label{exa:totally}`, `main.tex:172–175`): Order-Completeness of Bounded Totally Ordered Sets

- **Compiled statement**: *"Every bounded totally ordered set, such as $([0,1],\leq)$, is a CDL
  where $\bigwedge S = \inf S$ and $\bigvee S = \sup S$."*
- **Note**: A completely distributive lattice (Definition 2.1, `main.tex:140–156`) requires
  arbitrary infima $\bigwedge S$ and suprema $\bigvee S$ to exist in $L$ for every subset
  $S \subseteq L$. A bounded totally ordered set that is not order-complete need not admit all
  suprema or infima: for instance, the rational unit interval $[0, 1] \cap \mathbb{Q}$ is a bounded
  totally ordered set in which $\{q \in [0, 1] \cap \mathbb{Q} \mid q^2 \le 1/2\}$ has no least
  upper bound.
- **Counterexample**: `Papers.arxiv_2604_08166.not_exists_isLUB_unitIntervalRat`
  (`FuzzyFoundations.lean`).
- **Formalized statement**: Every *complete* linear order (`CompleteLinearOrder L`) is a completely
  distributive lattice (`Papers.arxiv_2604_08166.completelyDistribLatticeOfCompleteLinearOrder`),
  instantiated in particular on the real unit interval `Set.Icc (0 : ℝ) 1`
  (`Papers.arxiv_2604_08166.unitInterval_coe_sSup`,
  `Papers.arxiv_2604_08166.unitInterval_coe_sInf`,
  `Papers.arxiv_2604_08166.infPrime_bot_unitInterval`).

---

### 2. Theorem 4.18 (`\label{thm:modules_structure}`, `main.tex:556–564`): Uniqueness of PID Invariant Factors up to Associates

- **Compiled statement**: *"Let $\mathbb{D}$ be a PID and $M$ a finitely generated
  $\mathbb{D}$-module. Then, there exists a unique $\beta \in \mathbb{Z}_{\geq 0}$ and a unique
  sequence $a_1, \ldots, a_m$ of non-zero and non-unit elements of $\mathbb{D}$ with
  $a_1 \mid a_2 \mid \cdots \mid a_m$ such that
  $M \cong \mathbb{D}^\beta \oplus \bigoplus_{j=1}^m \mathbb{D}/(a_j)$."*
- **Note**: Over a general PID $\mathbb{D}$ (including $\mathbb{D} = \mathbb{Z}$), the
  divisibility chain $a_1 \mid \cdots \mid a_m$ of non-zero non-units determines the invariant
  factors uniquely *up to associates* (equivalently, the principal ideals $(a_j)$ are uniquely
  determined), rather than as literal ring elements: over $\mathbb{Z}$, both $(2)$ and $(-2)$ are
  1-element chains of non-zero non-units presenting $\mathbb{Z}/(2) \cong \mathbb{Z}/(-2)$.
- **Counterexample**: `Papers.arxiv_2604_08166.int_quot_two_nonunique_raw_invariantFactors`
  (`PIDStructure.lean`).
- **Formalized statement**: Existence (`Papers.arxiv_2604_08166.exists_invariantFactor_decomposition`)
  holds verbatim over every PID, uniqueness holds for $\beta$, $m$, and `Associated (a i) (b i)`
  (hence `Ideal.span {a i} = Ideal.span {b i}`) in
  `Papers.arxiv_2604_08166.invariantFactor_decomposition_unique`, and literal element equality
  holds over $\mathbb{Z}$ once invariant factors are normalized to be positive
  (`Papers.arxiv_2604_08166.int_invariantFactor_decomposition_unique`).

---

### 3. Proposition 5.5(3) (`\label{prop:subcomplexesproperties}`, `main.tex:626`): Empty Support of the Bottom $L$-Fuzzy Subcomplex

- **Compiled statement**: *"For any $\mu \in \mathcal{FC}(\Delta, L)$, the support $\mu^*$ is a
  crisp subcomplex of $\Delta$."*
- **Note**: Definition 5.2 (`\label{def:subcomplex}`, `main.tex:595–598`) defines a crisp
  subcomplex to be a *non-empty* face-closed subset $\Gamma \subseteq \Delta$ (in contrast to
  Proposition 5.5(2), which explicitly writes *"either empty or a crisp subcomplex"*), whereas
  Definition 5.3 (`\label{def:lfuzzysubcomplex}`, `main.tex:602–605`) admits the constant-zero
  $L$-fuzzy subcomplex $\bot \in \mathcal{FC}(\Delta, L)$ assigning $0 \in L$ to every simplex of
  $\Delta$. For $\mu = \bot$ on any non-trivial complete lattice $L$, $\mu^* = \mu^{> 0} = \emptyset$
  is empty and therefore not a crisp subcomplex under Definition 5.2.
- **Counterexample**: `Papers.arxiv_2604_08166.bot_lfuzzySubcomplex_not_isCrispSubcomplex` on the
  planar geometric 1-simplex complex `planarEdgeComplex` in $\mathbb{R}^2$
  (`FuzzySubcomplexes.lean`).
- **Formalized statement**: In any non-trivial complete lattice $L$, the support $\mu^*$ of
  $\mu \in \mathcal{FC}(\Delta, L)$ is a crisp subcomplex of $\Delta$ if and only if $\mu \ne \bot$
  (`Papers.arxiv_2604_08166.LFuzzySubcomplex.isCrispSubcomplex_supportComplex_iff_ne_bot`), and is
  always either empty or a crisp subcomplex
  (`Papers.arxiv_2604_08166.LFuzzySubcomplex.supportComplex_faces_eq_empty_or_isCrispSubcomplex`).

---

### 4. Proposition 7.2 (`\label{prop:diagonals-product-zero}`, `main.tex:936–938`): Domain and Codomain Change-of-Basis Indices

- **Compiled statement**: *"For each $d = 0, \dots, t+1$, there exists a basis $E^H_d$ of $C_d$
  together with invertible change-of-basis matrices $M^{H,\Delta}_d$ and
  $M^{\Delta,H}_d = (M^{H,\Delta}_d)^{-1}$ such that
  $D_d \coloneqq M^{H,\Delta}_d M_d M^{\Delta,H}_d$ has the form $D_d = [0 \mid D'_d]$..."*
- **Note**: Because $\partial_d : C_d \to C_{d-1}$ maps $d$-chains to $(d-1)$-chains, its
  matrix $M_d \in \mathbb{D}^{n_{d-1} \times n_d}$ is rectangular when $n_{d-1} \ne n_d$, and even
  when $n_{d-1} = n_d$, changing bases in both $C_d$ and $C_{d-1}$ transforms $M_d$ via
  $D_d = M^{H,\Delta}_{d-1} M_d M^{\Delta,H}_d$ (as the paper's own proof constructs at
  `main.tex:979, 1007–1010`: $M^{H,\Delta}_{d-1} M_d M^{\Delta,H}_d = Q_{d-1}^{-1} P_{d-1} M_d
  P_d^{-1} Q_d = D_d$, using that the first $r_d$ rows of $Q_{d-1}^{-1}$ form $I_{r_d}$). On the
  paper's Section 8 planar complex (`bichromaticComplex`), $n_0 = n_1 = 5$ so $M_1$ is $5 \times 5$,
  yet $\mathrm{tr}(M_1) = 1$ whereas every $5 \times 5$ matrix of the form
  $[0_{5 \times r_2} \mid \mathrm{diag}]$ with $r_2 = \mathrm{rank}(M_2) = 1$ has trace $0$; since
  trace is invariant under single-basis conjugation $P M_1 P^{-1}$, no invertible $5 \times 5$
  matrix $M^{H,\Delta}_1$ can satisfy $M^{H,\Delta}_1 M_1 (M^{H,\Delta}_1)^{-1} = [0_{5 \times 1}
  \mid D'_1]$.
- **Counterexample**: `Papers.arxiv_2604_08166.not_exists_conj_eq_zeroPadLeft_bichromaticM1`
  (`ChromaticComplex.lean`).
- **Formalized statement**: Two-sided basis change $D_d = M^{H,\Delta}_{d-1} M_d M^{\Delta,H}_d$
  with $M^{\Delta,H}_d = (M^{H,\Delta}_d)^{-1}$, $D_d = [0 \mid D'_d]$, and $D_d D_{d+1} = 0$ is
  established in `Papers.arxiv_2604_08166.ChainReductionData.reduced_eq` and
  `Papers.arxiv_2604_08166.exists_chainComplexReduction` (`ChainReduction.lean`).

---

### 5. Theorem 7.6(iv) (`\label{item:hdl_meet}`, `main.tex:1293` vs. `main.tex:1342`): Empty-Set Meet vs. Union/Intersection Inclusion

- **Compiled statement**: *"For any subset $S \in L$ [sic: $S \subseteq L$], we have
  $H_d(\bigwedge S) \supseteq \bigcap_{\ell \in S} H_d(\ell)$."*
- **Note**: In the proof of item (iv) (`main.tex:1342`), contravariance gives
  $H_d(\ell) \subseteq H_d(\bigwedge S)$ for every $\ell \in S$, from which the proof concludes
  $H_d(\bigwedge S) \supseteq \bigcup_{\ell \in S} H_d(\ell)$ (union rather than intersection).
  While $\bigcup_{\ell \in S} H_d(\ell) \supseteq \bigcap_{\ell \in S} H_d(\ell)$ holds whenever
  $S$ is non-empty, for $S = \emptyset$ one has $\bigwedge \emptyset = 1$ ($\top \in L$) while the
  empty intersection in $H_d$ is all of $H_d$; whenever $H_d(1) \subsetneq H_d$ (for instance in
  Section 8, where $H_0(1) = \{0\} \subsetneq \mathbb{Z}^2 \cong H_0$), the inclusion
  $H_d(\bigwedge \emptyset) \supseteq \bigcap_{\ell \in \emptyset} H_d(\ell)$ fails.
- **Counterexamples**: `Papers.arxiv_2604_08166.not_iInf_empty_le_solvableSubmodule_sInf_empty`
  (`FuzzyComputation.lean`) and, on the Section 8 planar complex,
  `Papers.arxiv_2604_08166.not_biInter_empty_subset_solvableSubmodule_zero_sInf_empty` and
  `Papers.arxiv_2604_08166.not_iInf_empty_le_solvableSubmodule_zero_sInf_empty`
  (`ChromaticExample.lean`).
- **Amended formulations**: Both valid forms are proved: the union inclusion
  $H_d(\bigwedge S) \supseteq \bigcup_{\ell \in S} H_d(\ell)$ (and submodule join
  $\bigsqcup_{\ell \in S} H_d(\ell) \le H_d(\bigwedge S)$) for *arbitrary* $S \subseteq L$ in
  `Papers.arxiv_2604_08166.biUnion_solvableSubmodule_subset_sInf` and
  `Papers.arxiv_2604_08166.iSup_solvableSubmodule_le_sInf`, and the intersection inclusion
  $H_d(\bigwedge S) \supseteq \bigcap_{\ell \in S} H_d(\ell)$ for *non-empty* $S \subseteq L$ in
  `Papers.arxiv_2604_08166.biInter_solvableSubmodule_subset_sInf_of_nonempty` and
  `Papers.arxiv_2604_08166.iInf_solvableSubmodule_le_sInf_of_nonempty` (`FuzzyComputation.lean`).

## Source & Attribution

- **Title**: *L-fuzzy simplicial homology*
- **Author(s)**: Javier Perera-Lago, Alvaro Torras-Casas, Rocio Gonzalez-Diaz
- **Copyright**: Copyright © 2026 Javier Perera-Lago, Alvaro Torras-Casas, Rocio Gonzalez-Diaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08166 (`arXiv:2604.08166v1`); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every type, definition, instance, lemma, and theorem is scoped inside
  `namespace Papers.arxiv_2604_08166` and exported via `Papers/arxiv_2604_08166.lean`.
- **Shared mathematical carriers**:
  - Completely distributive lattices, meet-prime elements, and upper/lower sets:
    `CompletelyDistribLattice`, `InfPrime`, `UpperSet`, and `LowerSet` from `Mathlib`.
  - $L$-fuzzy subsets and cuts: `FuzzySet.LFuzzySet`, `FuzzySet.LFuzzySet.weakCut`,
    `FuzzySet.LFuzzySet.strictCut`, and `FuzzySet.LFuzzySet.map` from
    `PaperLib.Logic.ManyValued.FuzzySet`.
  - Geometric and abstract simplicial complexes: `Geometry.SimplicialComplex` and
    `AbstractSimplicialComplex` from `Mathlib`, intertwined on oriented simplicial chains with
    `TauCeti.OrderedSimplicialChain` and `TauCeti.orderedSimplicialChainComplex` via
    `chainEquivTauCeti`.
  - Rectangular diagonal matrices and Smith normal form infrastructure: `Matrix.rectDiagonal` and
    `Matrix.exists_mul_mul_eq_rectDiagonal` from `PaperLib.LinearAlgebra.Matrix.SmithNormalForm`.
  - Planar Euclidean ambient space: `EuclideanSpace ℝ (Fin 2)` from `Mathlib`.
- **Statement discrepancies**: Five minor statement discrepancies in `arXiv:2604.08166v1` are
  documented alongside compiling counterexamples and sharp amended formulations in
  `## Formalization Notes`.

## Module Map

| Module | Sections in `arXiv:2604.08166v1` | Mathematical contents |
|:--- |:--- |:--- |
| `FuzzyFoundations.lean` | Sections 2–3 | Completely distributive lattices (`cdl_lattice_laws`, `completelyDistribLatticeOfCompleteLinearOrder`), free bounded distributive lattices (`FreeDistribLattice`, `existsUnique_boundedLatticeHom`, 6-element Hasse diagram of `FreeDistribLattice (Fin 2)`), meet-primality of $\bot$, poset filters, $L$-fuzzy subsets, chromatic datasets, and level-cut functors (`cutFunctor`). |
| `FuzzySubmodules.lean` | Section 4 | $L$-fuzzy submodules (`LFuzzySubmodule`), vector-space characterization over fields, cut and core submodules, planar axes counterexample for raw supports, generated $L$-fuzzy submodules (`span_apply`, `span_iSup_fuzzySingleton_sum`), $L$-fuzzy linear maps and equivalences, quotients (`LFuzzySubmodule.quotient`), Betti-rank cut functors (`rankCutFunctor`), and invariant-factor distinguishability (`isEmpty_lFuzzyLinearEquiv_of_ne_invariantFactors`). |
| `SmithNormalFormPID.lean` | Section 7 (Theorem 7.1) | Rectangular Smith normal form over any PID (`exists_pid_smithNormalForm`), linear Diophantine solvability criterion (`exists_mulVec_eq_iff_of_rectDiagonal`), and block-diagonal `GL` helpers. |
| `PIDStructure.lean` | Section 4 (Theorem 4.18) | Invariant-factor decomposition (`exists_invariantFactor_decomposition`), uniqueness up to associates (`invariantFactor_decomposition_unique`, `int_invariantFactor_decomposition_unique`), and Betti number (`pidBettiNumber`) for finitely generated modules over a PID. |
| `FuzzySubcomplexes.lean` | Section 5 | Euclidean geometric and abstract simplicial complexes, dimension (`complexDim`), crisp and $L$-fuzzy subcomplexes (`LFuzzySubcomplex`), chromatic TDA subcomplexes (`chromaticSubcomplex`), level-cut functors (`cutComplexFunctor`), support complexes, and poset filtrations via up-set lattices (`exists_lfuzzySubcomplex_cutComplex_eq_iff`, `filtrationFuzzySubcomplex`). |
| `SimplicialHomology.lean` | Section 6 (Part 1) | Uniform $\mathbb{Z}$-graded simplices, even-permutation orientations (`OrientedSimplex`, `sameOrientation`), free chain modules (`ChainModule`), boundary maps (`boundaryMap`, `boundaryMap_comp_boundaryNext`, `boundaryMap_comp_boundaryMap_pred`), equivariant chain isomorphism with `TauCeti.OrderedSimplicialChain` (`chainEquivTauCeti`), and crisp homology modules (`HomologyModule`). |
| `FuzzyHomology.lean` | Section 6 (Part 2) | $L$-fuzzy simplices, chains, cycles, and boundaries (`fuzzySimplices`, `fuzzyChains`, `fuzzyCycles`, `fuzzyBoundaries`), $L$-fuzzy simplicial homology (`fuzzyHomology`, `fuzzyHomologyOnH`), support-complex invariance (`fuzzyHomologySupportEquiv`), crisp recovery over `Bool`, and value-set bounds (`fuzzyValueSet_fuzzyChains_eq`, `fuzzyValueSet_fuzzyHomologyOnH_subset`). |
| `ChainReduction.lean` | Section 7 (Proposition 7.2) | Finite matrix chain complexes over a PID (`MatrixChainComplex`) and simultaneous downward Smith reduction (`ChainReductionData`, `exists_chainComplexReduction`) putting all boundary matrices into `[0 | D'_d]` block form with $D_d D_{d+1} = 0$. |
| `HomologyBlocks.lean` | Section 7 | `(U | T | R | F)` column-block decomposition of $M^{\Delta, H}_d$, coordinate characterizations of cycles and boundaries, explicit `D`-linear homology isomorphism (`ChainReductionData.homologyEquiv`), and a mixed free-plus-torsion benchmark chain complex (`benchmarkMixedComplex`). |
| `FuzzyComputation.lean` | Section 7 (Def. 7.3–Prop. 7.8) | Canonical lexicographic simplex enumeration (`simplexEnum`), simplicial matrix chain complexes, linear Diophantine constraint systems (`IsConstraintSolution`, `ConstraintSolvable`), solvable homology submodules (`solvableSubmodule`, `solvFunctor`), lattice and level-cut reconstruction formulas (`fuzzyHomologyOnH_eq_sSup_solvableSubmodule`, `weakCut_fuzzyHomologyOnH_eq_biUnion_biInter`), and kernel-projection computation via $G_{d, I(\ell)}$ (`mem_solvableSubmodule_iff_ker_GSubmatrix`). |
| `ChromaticComplex.lean` | Section 8 (Part 1) | 5-vertex, 11-face planar bi-chromatic simplicial complex in $\mathbb{R}^2$ (`bichromaticGeomComplex`, `bichromaticComplex`), `FreeDistribLattice (Fin 2)`-fuzzy subcomplex (`bichromaticSubcomplex`), explicit downward Smith reduction (`bichromaticReduction`), and single-basis conjugation trace counterexample. |
| `ChromaticHomologyBasis.lean` | Section 8 (Part 1) | Identification of `simplexEnum bichromaticComplex` with the explicit simplex bases, transported downward Smith reduction (`bichromaticSimplicialReduction`), and free cycle generators $f^0_1, f^0_2, f^1_1$ inducing $\mathbb{Z}^2 \simeq H_0$ (`bichromaticFreeHomology0Equiv`) and $\mathbb{Z} \simeq H_1$ (`bichromaticFreeHomology1Equiv`). |
| `ChromaticExample.lean` | Section 8 (Parts 2–3) | Explicit computation of $\eta_1$ (`bichromaticFuzzyHomology_one_smul_class_f1_1`), all six solvable submodules $H_0(\ell)$ (`solvableSubmodule_bichromatic_zero_eq`) and cuts $\eta_0^{\ge \ell}$ (`cutSubmodule_bichromaticFuzzyHomology_zero_eq`), three-case closed-form formula for $\eta_0$ (`bichromaticFuzzyHomology_zero_apply`), strict-inclusion counterexamples (`solvableSubmodule_bichromatic_zero_sup_lt_cutSubmodule`, `solvableSubmodule_bichromatic_zero_sSup_pair_lt_biInf`), and end-to-end pipeline verification (`bichromatic_end_to_end_pipeline`). |
