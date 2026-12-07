# Locally Bipartite Subgraphs via Multicolor Ramsey Numbers (`arXiv:2608.02522`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raphael Steiner, *"Locally bipartite subgraphs via multicolor Ramsey numbers"*, `arXiv:2608.02522` (`general.tex`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Locally bipartite subgraphs via multicolor Ramsey numbers*
- **Author(s)**: Raphael Steiner
- **Copyright**: Copyright © 2026 Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02522v2 (`arXiv:2608.02522v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, theorems, and corollaries of `arXiv:2608.02522` (Sections 1–4 and Appendix A; Section 5 Question 5.1, asking whether $h_g(k)$ is polynomially bounded for odd $g \ge 5$, remains an open research question and is neither claimed as a theorem nor assumed in any proof) are formalized in `namespace Papers.arxiv_2608_02522` (with the open Erdős–Hajnal subgraph girth conjecture predicate defined in `PaperLib.Combinatorics.GirthRamseyTheory.SubgraphGirthConjecture`):

- **Results proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Superexponential multicolor Ramsey lower bounds for odd cycles** (Theorem 1.7, Section 3): for every fixed $p \ge 1$, $R_k(\mathcal{O}_p) \ge (\log^{(p-1)} k)^{k/3 - o(k)}$ and $R_k(C_{2p+1}) \ge (\log^{(p-1)} k)^{k/3 - o(k)}$, proved in both explicit $\delta$-exponent and `Asymptotics.IsLittleO` forms via coordinate-covering maps (Lemma 3.1), well-separated palette families (Lemma 3.2), and recursive odd-girth amplification (Lemma 3.3).
  - **Meta-theorem for $\chi$-amenable graph parameters** (Theorem 1.5, Section 2): for every $\chi$-amenable graph parameter $f$, odd integer $g \ge 5$, and $\varepsilon > 0$, every finite graph $G$ with $f(G) \ge \exp^{((g-3)/2)}(k^{3+\varepsilon})$ for sufficiently large $k$ contains a subgraph $G'$ with $f(G') \ge k$ and extended odd girth at least $g$.
  - **Chromatic number odd-girth theorem, Mohar–Wu conjecture resolution, girth-$4$ bound, and infinite-chromatic corollary** (Theorem 1.3, Conjecture 1.2, Corollary 1.4, Appendix A): proves Conjecture 1.2 (Mohar–Wu, 2018) with tower height $(g-3)/2$, establishes the $g = 4$ case of the Erdős–Hajnal subgraph girth conjecture (`SimpleGraph.HasSubgraphGirthChromaticProperty 4`) with single-exponential threshold $f_4(k) = h_5(k) \le \exp(k^{3+\varepsilon})$ improving Rödl's tower bound, and deduces via de Bruijn–Erdős compactness that every graph with infinite chromatic number contains an infinite-chromatic subgraph of odd girth at least $g$.
  - **$\chi$-amenability of $\chi$, $\chi_f$, and $\rho$, plus SDP duality and union submultiplicativity of $\overline{\vartheta}$** (Lemmas 4.1–4.2 in Section 4.1, and Definition 4.3 & Lemma 4.4 in Section 4.2): proves union submultiplicativity and subgraph chromatic-control for $\chi$, $\chi_f$, and $\rho$ (with constant $C = \frac{2}{1 - e^{-1}}$ via strong linear-programming duality and finite product-measure sampling for $\chi_f$, and greedy independent-set extraction for $\rho$) together with their odd-girth subgraph corollaries, as well as the duality identity $\overline{\vartheta}(G) = \vartheta(\overline{G})$ (Definition 4.3) and union submultiplicativity $\overline{\vartheta}(G_1 \cup G_2) \le \overline{\vartheta}(G_1)\overline{\vartheta}(G_2)$ (Lemma 4.4).
  - **Subgraph chromatic-control and $\chi$-amenability of the strict vector chromatic number $\overline{\vartheta}$** (Theorem 1.6 fourth bullet and Section 4.2: Lemma 4.5, Theorem 4.6, and Lemma 4.7, together with the $\overline{\vartheta}$ odd-girth subgraph corollary): proved unconditionally under standard Lean axioms using `Matrix.marcusSpielmanSrivastava_isotropic_partition` from `PaperLib.Analysis.Matrix.SpectralPartition.MultiwayPartition` (Marcus, Spielman, and Srivastava, *"Interlacing families II: Mixed characteristic polynomials and the Kadison–Singer problem"*, *Annals of Mathematics* **182** (2015), no. 1, 327–350, Theorem 1.4 and Corollary 1.5).

## Module Architecture & Source Mapping

| Module | Paper Sections & Labels | Main Formalized Content |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/GirthRamseyTheory/SubgraphGirthConjecture.lean` | Section 1 (`con:erdhajnal`) | `SimpleGraph.HasSubgraphGirthChromaticProperty` and open conjecture predicate `SimpleGraph.ErdosHajnalSubgraphGirthConjecture` (Erdős–Hajnal, 1969), spanning/least-threshold equivalences, and $g \le 3$ base cases |
| `PaperLib/Analysis/Matrix/SpectralPartition/MultiwayPartition.lean` | Section 4.2 (`thm:spielman`, `lem:matrixpartition`) | Zero-masked principal block matrices, standard-Lean-axioms proofs of `Matrix.marcusSpielmanSrivastava_random_rankOne_sum` and `Matrix.marcusSpielmanSrivastava_isotropic_partition`, real specialization, correlation-matrix principal block operator-norm partitioning, and base/sharpness theorems |
| `Papers/arxiv_2608_02522/Defs.lean` | Sections 1, 2, 3.2, 4 (`def:amenability`, `def:vartheta`) | `IsOddCycleFamilyFree`, homomorphism odd-girth lifting `eoddGirth_le_of_hom`, `oddCycleFamilyRamsey`, `oddCycleRamsey`, Greenwood–Gleason bound `oddCycleFamilyRamsey_le_three_mul_factorial`, `minOddCycleFreeColors`, `IsChiAmenable`, `strictVectorChromaticNumber`, and duality `strictVectorChromaticNumber_eq_lovaszTheta_compl` |
| `Papers/arxiv_2608_02522/RecursiveAmplification.lean` | Sections 3.1–3.2 (`lem:cover`, `lem:palettes`, `lem:recursive-amplification`, `eq:recursion`) | Coordinate-covering maps `exists_coordinate_covering_maps`, well-separated palette families `exists_well_separated_palettes`, and $j$-stage recursive odd-girth amplification `minOddCycleFreeColors_succ_amplificationOrder_le` |
| `Papers/arxiv_2608_02522/RamseyLowerBound.lean` | Sections 1 & 3.2 (`thm:ramsey`, `eq:parameter-asymptotics`, `eq:size-asymptotics`, `eq:color-asymptotics`, `eq:log-transfer`, `eq:color-complexity`) | Parameter and iterated-logarithm asymptotics, inductive color-complexity bound `minOddCycleFreeColors_le_div_iteratedLog`, and superexponential Ramsey lower bounds `oddCycleFamilyRamsey_eventually_ge_iteratedLog_rpow_sub_littleO` and `oddCycleRamsey_eventually_ge_iteratedLog_rpow_sub_littleO` |
| `Papers/arxiv_2608_02522/AmenableParameters.lean` | Section 4.1 (`lem:productver1`, `lem:amenver1`) | Union submultiplicativity and subgraph chromatic-control for $\chi$, $\chi_f$, and canonical `SimpleGraph.hallRatio` ($\rho$, imported from `PaperLib.Combinatorics.FractionalColoring.HallRatio`): `isChiAmenable_chromaticNumber`, `isChiAmenable_fractionalChromaticNumber`, `isChiAmenable_hallRatio` |
| `Papers/arxiv_2608_02522/VectorChromatic.lean` | Section 4.2 (Lemma 4.4, `lem:vartheta`, `thm:spielman`, `lem:matrixpartition`) | Under standard Lean axioms union submultiplicativity `strictVectorChromaticNumber_sup_le_mul`, principal block partitioning `exists_principal_partition_opNorm_le`, certificate matrix construction, and `isChiAmenable_strictVectorChromaticNumber` |
| `Papers/arxiv_2608_02522/MetaTheorem.lean` | Sections 1, 2 & Appendix A (`thm:meta`, `thm:main`, `con:moharwu`, `cor:infinite`, `thm:amenable`, `app`) | `exists_subgraph_oddGirth_ge_of_isChiAmenable`, `exists_subgraph_chromaticNumber_ge_and_eoddGirth_ge`, `exists_triangleFree_subgraph_chromaticNumber_ge`, `exists_least_oddGirth_chromatic_threshold`, `hasSubgraphGirthChromaticProperty_four`, `exists_least_girth_four_threshold_le_exp`, `exists_subgraph_chromaticNumber_eq_top_and_eoddGirth_ge`, `isChiAmenable_four_parameters`, concrete parameter specializations, and non-degenerate finite/infinite host witnesses |
| `Papers/arxiv_2608_02522.lean` | Paper umbrella | Public re-export of all modules in `Papers/arxiv_2608_02522/` |
