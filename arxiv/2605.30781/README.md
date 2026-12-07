# The NF-operator and the NF-Numbers of Simplicial Complexes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bilal Ahmad Rather, *"The NF-operator and the NF-Numbers of Simplicial Complexes"* (`arXiv:2605.30781v1`, 2026-05-29).

All Lean theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every mathematical result from Sections 1–5 of the compiled preprint is formalized; the open research question (`\begin{problem}`, Section 3) and future-research remarks (`\section{Conclusion}`, Section 6) contain no formal theorems and are left unformalized. Verified statement and proof discrepancies in `arXiv:2605.30781v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

The notes below record verified discrepancies observed during the Lean 4 formalization of Bilal Ahmad Rather, *"The NF-operator and the NF-Numbers of Simplicial Complexes"* (`arXiv:2605.30781v1`, compiled source `Nf_number_of_simplicial_complex.tex`, 2026-05-29). All items refer strictly to compiled text before `\end{document}` (line 1504).

---

### 1. Dumbbell NF-Number at `(n, m) = (2, 2)` (Conjecture 3.7, Table 1)

- **Source location**: Section 3, Conjecture 3.7 (lines 445–455) and Table 1 (line 466) of `arXiv:2605.30781v1`.
- **Note**: The conjecture and Table 1 list `𝒩ℱ(B_{2,2}) = 2`, while the accompanying paragraph (line 457) adopts the return-up-to-isomorphism definition of the NF-number (Section 1, line 108: smallest `q > 0` with $\delta_{\mathcal{NF}}^{(q)}(\Delta) \cong \Delta$) and notes that $B_{2,2} \cong P_4$ has isomorphism period `1` and fixed-vertex-set period `2`. Under isomorphism return, `𝒩ℱ(B_{2,2}) = 1` rather than `2`.
- **Counterexample (`DumbbellOrbit.lean`)**:
  - `Papers.arxiv_2605_30781.dumbbellTwoTwoIsoPathFour` exhibits the explicit graph isomorphism $B_{2,2} \simeq_g P_4$.
  - `Papers.arxiv_2605_30781.nfNumber_dumbbellGraph_two_two` proves `nfNumber (edgeComplex (dumbbellGraph 2 2)) = 1`, and `Papers.arxiv_2605_30781.not_nfNumber_dumbbellGraph_two_two_eq_two` proves `nfNumber (edgeComplex (dumbbellGraph 2 2)) ≠ 2`.
- **Amended statement (`DumbbellOrbit.lean`)**:
  - `Papers.arxiv_2605_30781.nfNumber_dumbbellGraph_eq` proves that for all `2 ≤ n, 2 ≤ m`, `nfNumber (edgeComplex (dumbbellGraph n m)) = if n = 2 ∧ m = 2 then 1 else n + m + 2`, while `Papers.arxiv_2605_30781.labeledNFPeriod_dumbbellGraph_eq` shows that the fixed-vertex-set labeled period is `2` at `(2, 2)` and `n + m + 2` otherwise (`Papers.arxiv_2605_30781.nfNumber_dumbbellGraph_table` and `Papers.arxiv_2605_30781.labeledNFPeriod_dumbbellGraph_table` record the `2 ≤ n, m ≤ 5` grid).

---

### 2. Rowmotion vs. Cyclic Rotation on Boundary Words (Lemma 4.9)

- **Source location**: Section 4, Lemma 4.9 (lines 737–749) of `arXiv:2605.30781v1`.
- **Note**: The lemma asserts that for every antichain $\psi \subseteq P = [0, n] \times [0, m]$ with generated order ideal $J = I(\psi)$, the Ferrers boundary word $w(I(\rho(\psi)))$ of its rowmotion equals the one-step cyclic rotation $\mathrm{rot}(w(J))$ moving the first letter to the end. While rowmotion on `[0, n] × [0, m]` indeed has orbit period dividing `n + m + 2` (by the standard involution/piecewise-linear conjugation to boundary-word rotation), rowmotion does not act literally as cyclic rotation on the Ferrers word $w(J)$ itself.
- **Counterexample (`SplitGraph.lean`)**:
  - `Papers.arxiv_2605_30781.not_rowmotion_eq_wordRot_split` proves on `(n, m) = (3, 2)` with the paper's own initial antichain $\psi_0 = \{(1, 2), (2, 1)\}$ that $w(I(\psi_0)) = \mathrm{EESESSE}$, $\rho(\psi_0) = \{(2, 2), (3, 0)\}$, and `ferrersWord 3 2 (rectOrderIdeal 3 2 (rectRowmotion 3 2 ψ₀)) = EEESSES ≠ ESESSEE = wordRot (ferrersWord 3 2 (rectOrderIdeal 3 2 ψ₀))`.
- **Amended / sound formalization (`SplitGraph.lean`, `SplitGraphOrbit.lean`)**:
  - The inner-corner characterization in the proof (lines 743–744) is valid and formalized as `Papers.arxiv_2605_30781.mem_rectRowmotion_iff_innerCorner`.
  - Section 4's main theorem Theorem 4.10 (`Papers.arxiv_2605_30781.nfNumber_completeSplitGraph`, proving $\mathcal{NF}(S_{n,m}) = n + m + 2$ for all `2 ≤ n`, `1 ≤ m`) is proved directly from `Papers.arxiv_2605_30781.facetTypeSet_nfOperator_eq` via closed-form invariant `Papers.arxiv_2605_30781.splitOrbitPred` without relying on Lemma 4.9.

---

### 3. Non-Minimal Cover Supersets in Example `S_{3,2}` Prose (Example 4.11)

- **Source location**: Section 4, Example 4.11, lines 875–877 of `arXiv:2605.30781v1` (preceding the displayed equation for $\mathrm{MinCov}(\Delta_4)$ on lines 878–885).
- **Note**: In the analysis of $\Delta_5 = \delta_{\mathcal{NF}}(\Delta_4)$ for $S_{3,2}$, the prose writes `"we get {x₁, x₂, x₃, y₁} and {x₁, x₂, x₃, y₂}"` and `"we get {xᵢ, y₁, y₂}, for i = 1, 2, 3"` as minimal vertex covers of $\Delta_4$. In fact, those five sets are the *facets* of $\Delta_5$ (given in line 889); as vertex covers of $\Delta_4$, they are non-minimal supersets of the singletons $\{y_1\}$ and $\{y_2\}$. The displayed formula on lines 878–885 gives the exact minimal cover set `{{y₁}, {y₂}, {x₁, x₂}, {x₁, x₃}, {x₂, x₃}}`.
- **Counterexample (`SplitGraphOrbit.lean`)**:
  - `Papers.arxiv_2605_30781.not_mem_minCoverFinset_s32_step4_prose_sets` proves that `{x₁, x₂, x₃, y₁}` and `{x₁, y₁, y₂}` are covers of $\Delta_4$ (`IsComplexCover`) yet do not belong to `minCoverFinset` of $\Delta_4$, since `{y₁}` already lies in `minCoverFinset`.
- **Amended statement (`SplitGraphOrbit.lean`)**:
  - `Papers.arxiv_2605_30781.minCoverFinset_s32_step4` confirms the displayed set of five minimal covers (types `(0, 1)` and `(2, 0)`), and `Papers.arxiv_2605_30781.facetFinset_s32_step5` confirms the facets of $\Delta_5$.

---

### 4. Misnumbered Cross-Reference in Section 5 (`"Lemma 2.5"`)

- **Source location**: Section 5, proof of the unlabelled Proposition for $\Delta_3 = \delta_{\mathcal{NF}}(\Delta_2)$, line 1182 of `arXiv:2605.30781v1`.
- **Note**: The proof cites `"Lemma 2.5"` for the description of $\mathrm{MinCov}(\Delta_2)$. Section 2 contains only Lemmas 2.1–2.2 and Proposition 2.3; the referenced result is Lemma 5.5 (lines 1099–1165).
- **Amended proof (`DoubleStar.lean`)**:
  - `Papers.arxiv_2605_30781.mem_facetFinset_iterate_three_edgeComplex_doubleStarGraph_iff` and `Papers.arxiv_2605_30781.facetFinset_iterate_three_edgeComplex_doubleStarGraph` prove the Proposition directly from Lemma 5.5 (`Papers.arxiv_2605_30781.minCoverFinset_iterate_two_edgeComplex_doubleStarGraph`).

---

### 5. Symmetry and Boundary-Word Length Claims in the Proof of Theorem 5.7

- **Source location**: Section 5, Theorem 5.7, proof Steps (1) (lines 1210–1223) and (4) (line 1263) of `arXiv:2605.30781v1`.
- **Note**: The theorem statement itself ($\mathcal{NF}(D_{1,1}) = 1$ and $\mathcal{NF}(D_{p,q}) = p + q + 4$ for $(p, q) \neq (1, 1)$, for all $p, q \ge 1$) is true, as are Steps (1)–(4) when applied instead to the dumbbell graph $B_{p+1,q+1}$ via Alexander duality at step 4. In the double-star proof as written:
  1. Step (1) claims that every NF-iterate $\Delta_k$ of $\Delta(D_{p,q})$ is invariant under $\mathfrak{S}_L \times \mathfrak{S}_R$ (permuting $L = A \cup \{v\}$ and $R = B \cup \{u\}$ independently) and that facets occur in full $(|F \cap L|, |F \cap R|)$ type-classes. In fact, $D_{p,q}$ distinguishes the centers $v \in L$ and $u \in R$ from the leaves $A$ and $B$, so neither $\Delta(D_{p,q})$ nor any $\Delta_k$ is invariant under $\mathfrak{S}_L \times \mathfrak{S}_R$ for any $p, q \ge 1$ and $k \ge 0$ (and facets of $\Delta_0$ and $\Delta_1$ already split within type-classes).
  2. Step (4) (line 1263) writes the word $w_0 = E^{p+1} S E S^{q+1} E$ and states that it has length $p + q + 4$. Counting letters gives $(p + 1) + 1 + 1 = p + 3$ letters $E$ and $1 + (q + 1) = q + 2$ letters $S$, so its length is $p + q + 5$.
- **Counterexamples (`DoubleStar.lean`)**:
  - `Papers.arxiv_2605_30781.not_isSubgroupInvariant_edgeComplex_doubleStarGraph` and `Papers.arxiv_2605_30781.not_isSubgroupInvariant_iterate_nfOperator_doubleStarGraph` refute $\mathfrak{S}_L \times \mathfrak{S}_R$-invariance of $\Delta_k(D_{p,q})$ for all $p, q \ge 1$ and all $k \ge 0$ (swapping $v$ and $a_1$).
  - `Papers.arxiv_2605_30781.exists_same_block_card_facet_and_notMem_doubleStarTwoOne` exhibits pairs of subsets of $D_{2,1}$ with identical $(|F \cap L|, |F \cap R|)$ where one is a facet and the other is not a face (at $k = 0$ and $k = 1$).
  - `Papers.arxiv_2605_30781.doubleStarSourceWord_length_and_counts` proves that `doubleStarSourceWord p q` ($E^{p+1} S E S^{q+1} E$) has length `p + q + 5 ≠ p + q + 4`, with `p + 3` copies of `E` and `q + 2` copies of `S`.
- **Sound proof of Theorem 5.7 (`DoubleStar.lean`)**:
  - `Papers.arxiv_2605_30781.iterate_three_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual` and `Papers.arxiv_2605_30781.iterate_four_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual` establish $\Delta_4(D_{p,q}) = (\Delta(B_{p+1,q+1}))^\vee$ directly from Lemma 5.5. Combining `nfNumber_finsetAlexanderDual` and `DumbbellOrbit`'s theorem yields `Papers.arxiv_2605_30781.nfNumber_doubleStarGraph` and `Papers.arxiv_2605_30781.labeledNFPeriod_doubleStarGraph` for all $p, q \ge 1$.

## Source & Attribution

- **Title**: The NF-operator and the NF-Numbers of Simplicial Complexes
- **Author**: Bilal Ahmad Rather (School of Mathematics and Statistics, Shandong University of Technology, Zibo 255049, China)
- **Copyright**: Copyright © 2026 Bilal Ahmad Rather (retained under CC BY 4.0; no separate copyright notice is printed in the compiled LaTeX source)
- **Source**: <https://arxiv.org/abs/2605.30781> (`arXiv:2605.30781v1`, posted 2026-05-29; compiled source `Nf_number_of_simplicial_complex.tex`, `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` strictly without warranties, representations, or guarantees (see Section 5, *Disclaimer of Warranties and Limitation of Liability*, of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2605.30781.lean`, `Papers/arxiv-2605.30781/*.lean`), and `README.md` are an AI-generated adaptation derived from the LaTeX preprint above, translating and proving its definitions, lemmas, theorems, examples, and statement repairs inside Lean 4 (`namespace Papers.arxiv_2605_30781`). No endorsement by or affiliation with Bilal Ahmad Rather or Shandong University of Technology is implied.

## Scope & Main Results

- **Root umbrella**: `Papers.arxiv_2605_30781` ([Papers/arxiv-2605.30781.lean](Papers/arxiv_2605_30781/)), placing all paper-specific definitions and theorems in `namespace Papers.arxiv_2605_30781`.
- **Section 1–2 foundations & `P_4`**: `nfOperator`, `nfComplexOfRing`, `nfComplexOfField_eq_nfOperator`, `facetIdeal_eq_iInf_coordVarIdeal`, `facetFinset_nfOperator`, `finsetAlexanderDual`, `nfOperator_bijective`, `exists_pos_iterate_nfOperator_eq`, `nfNumber`, `labeledNFPeriod`, `mapEquiv_nfOperator`, `complexDim_nfOperator`, `IsDominatingSet`, `dominationNumber`, `graphCoverNumber`, `edgeComplex`, `isMinimalVertexCover_completeGraph_iff`, `nfNumber_pathFourGraph` (`= 1`), and `labeledNFPeriod_pathFourGraph` (`= 2`).
- **Section 3 bridge and dumbbell graphs**: `bridgeGraph`, `dumbbellGraph`, bridge-position invariance (`bridgeGraph_iso`, `nfNumber_edgeComplex_bridgeGraph_eq`), minimal covers, first two NF-iterates (`nfOperator_edgeComplex_dumbbellGraph`, `iterate_two_nfOperator_dumbbellGraph`), lower bounds (`not_isComplexIso_iterate_dumbbellGraph_of_le_two`), step-3 permanence, parameterized orbit (`dumbbellDelta4`, `dumbbellOrbitStep`), complete NF-number & labeled-period determination (`nfNumber_dumbbellGraph_eq`, `bridgeGraph_nfNumber`), Table 1 grid verification (`nfNumber_dumbbellGraph_table`), and `B_{3,4}` (`nfNumber_dumbbellGraph_three_four`).
- **Section 4 complete split graphs `S_{n,m}` (`2 ≤ n`, `1 ≤ m`)**: `completeSplitGraph`, minimal covers, first two NF-iterates, `splitSymmSubgroup`-invariance, `faceType`, `typeClass`, rectangle order ideals & `rectRowmotion`, Ferrers boundary words, closed-form orbit (`splitOrbitPred`, `mem_iterate_nfOperator_completeSplitGraph_iff`), `nfNumber_completeSplitGraph` ($\mathcal{NF}(S_{n,m}) = n + m + 2$), and the 7-step `S_{3,2}` trace (`nfNumber_completeSplitGraph_three_two`).
- **Section 5 double stars `D_{p,q}` (`p, q ≥ 1`)**: `doubleStarGraph`, minimal covers and iterates 1–3, Alexander-duality bridge at steps 3 and 4 to `dumbbellGraph (p + 1) (q + 1)` (`iterate_four_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual`), `nfNumber_doubleStarGraph` (`1` at `(1, 1)` and `p + q + 4` elsewhere), `D_{1,1} ≅ P_4`, and the 7-step `D_{2,1}` trace (`nfNumber_doubleStarTwoOne`).
- **Unformalized prose items**: Section 3 `\begin{problem}` (open qualitative question relating NF-orbits and monotone graph complex topology) and Section 6 (`\section{Conclusion}`) future-research suggestions contain no formal statements.

## Section-to-Module Mapping

| Source section / labels | Module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (Lemma 2.1, Lemma 2.2, Proposition 2.3, Lemma 3.1, `P_4`) | [Basic.lean](Papers/arxiv_2605_30781/Basic.lean) | `nfOperator`, `nfComplexOfField_eq_nfOperator`, `facetIdeal_eq_iInf_coordVarIdeal`, `facetFinset_nfOperator`, `nfOperator_bijective`, `nfNumber`, `labeledNFPeriod`, `complexDim_nfOperator`, `edgeComplex`, `nfNumber_pathFourGraph` |
| Sec. 3 (Lemma 3.2–Proposition 3.9) | [Dumbbell.lean](Papers/arxiv_2605_30781/Dumbbell.lean) | `bridgeGraph`, `dumbbellGraph`, `bridgeGraph_iso`, `mem_minCoverFinset_dumbbellGraph_iff`, `nfOperator_edgeComplex_dumbbellGraph`, `iterate_two_nfOperator_dumbbellGraph`, `mem_facetFinset_iterate_three_dumbbellGraph_iff` |
| Sec. 3 (Conjecture 3.7, Table 1, Example 3.10) | [DumbbellOrbit.lean](Papers/arxiv_2605_30781/DumbbellOrbit.lean) | `dumbbellDelta4`, `dumbbellOrbitStep`, `iterate_add_two_nfOperator_dumbbellGraph`, `nfNumber_dumbbellGraph_eq`, `bridgeGraph_nfNumber`, `nfNumber_dumbbellGraph_table`, `nfNumber_dumbbellGraph_three_four` |
| Sec. 4 (Lemma 4.1–Lemma 4.9, Eq. (1)) | [SplitGraph.lean](Papers/arxiv_2605_30781/SplitGraph.lean) | `completeSplitGraph`, `mem_minCoverFinset_completeSplitGraph_iff`, `facetFinset_nf1_completeSplitGraph`, `facetFinset_nf2_completeSplitGraph`, `splitSymmSubgroup`, `rectRowmotion`, `minCoverTypeSet_eq_rectRowmotion`, `ferrersWord`, `not_rowmotion_eq_wordRot_split` |
| Sec. 4 (Theorem 4.10, Example 4.11) | [SplitGraphOrbit.lean](Papers/arxiv_2605_30781/SplitGraphOrbit.lean) | `splitOrbitPred`, `mem_iterate_nfOperator_completeSplitGraph_iff`, `nfNumber_completeSplitGraph`, `labeledNFPeriod_completeSplitGraph`, `facetFinset_s32_step0`..`step7`, `not_mem_minCoverFinset_s32_step4_prose_sets`, `nfNumber_completeSplitGraph_three_two` |
| Sec. 5 (Lemma 5.1–Example 5.8) | [DoubleStar.lean](Papers/arxiv_2605_30781/DoubleStar.lean) | `doubleStarGraph`, `minCoverFinset_doubleStarGraph`, `iterate_four_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual`, `nfNumber_doubleStarGraph`, `doubleStarOneOneIsoPathFour`, `nfNumber_doubleStarTwoOne`, `not_isSubgroupInvariant_iterate_nfOperator_doubleStarGraph`, `doubleStarSourceWord_length_and_counts` |
