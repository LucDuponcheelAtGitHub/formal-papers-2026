# The antiferromagnetic Ising model beyond line graphs (`arXiv:2602.14915v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Jerrum, *"The antiferromagnetic Ising model beyond line graphs"* (`arXiv:2602.14915v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The antiferromagnetic Ising model beyond line graphs*
- **Author(s)**: Mark Jerrum
- **Copyright**: Copyright © 2026 Mark Jerrum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14915v1 (`arXiv:2602.14915v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2602_14915` and are re-exported by `Papers/arxiv_2602_14915.lean`.

| Paper reference (`IsingClawFree.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 2, Equation (1), Algorithm 1 | `isingPartition`, `gibbsPMF`, `hardCorePartition`, `glauberMarkovChain`, `glauberMixingTime` (`Ising.lean`) | Antiferromagnetic Ising partition function, Gibbs distribution, hard-core partition function, single-site Glauber dynamics, and mixing-time equivalence with `Cslib.Probability.MarkovChain.mixingTime`. |
| Section 2, Equation (2) | `IsLineGraph.isMultiLineGraph`, `IsMultiLineGraph.isQuasiLine`, `IsQuasiLine.isClawFree`, `exists_multiLine_not_line`, `exists_quasiLine_not_multiLine`, `exists_clawFree_not_quasiLine` (`GraphClasses.lean`) | Strict hereditary inclusion chain `{line} ⊂ {line of multigraph} ⊂ {quasi-line} ⊂ {claw-free}`. |
| Lemma 1 | `gapCubicMaxCut_0997_npHard`, `P_eq_NP_of_cubicMaxCut_approx_0997` (`CubicMaxCut.lean`) | NP-hardness of approximating Cubic MaxCut within factor `0.997` (Berman–Karpinski 1999, Theorem 1(1)), proved unconditionally from PCP via bounded-occurrence 4-LIN, bipartite `(2, 3)`-amplifiers, and cubic MaxCut gadgets. |
| Lemma 2 | `cubic_exists_cut_ge_card` (`Ising.lean`) | Every cubic graph on `n` vertices admits a cut of size at least `n`. |
| Theorem 3 | `theorem_3_quasiLine_hardness`, `P_eq_NP_of_quasiLine_isingPartition_approx_two`, `RP_eq_NP_of_quasiLine_gibbs_sampler` (`Hardness.lean`) | Universal `μ > 1` (`μ = 2 ^ 3067`) such that on quasi-line graphs of maximum degree at most `8`, factor-`2` polynomial-time approximation of `Z(H, μ)` implies `P = NP` and strict PPT sampling within total variation distance `1 / 4` of the Gibbs distribution implies `RP = NP`. |
| Theorem 4 | `exists_torpid_quasiLine_family` (`Mixing.lean`) | Universal `μ > 1` (`μ = 2 ^ 152`) and family `(G_n)` of quasi-line graphs of maximum degree at most `8` on `18 n` vertices whose Glauber dynamics mixing time is at least `2 ^ (n - 2)`. |
| Corollary 5 | `corollary_5_lineSubgraph_hardness` (`Hardness.lean`), `exists_torpid_lineSubgraph_family` (`Mixing.lean`) | Both Theorem 3 and Theorem 4 hold with "quasi-line graphs of degree at most `8`" replaced by "subgraphs of line graphs of maximum degree at most `6`" (with `12 n` vertices in the mixing-time family). |

## Module Structure

- `Ising.lean`: Ising partition function, Gibbs PMF, hard-core partition function, Lemma 2 (`cubic_exists_cut_ge_card`), single-site Glauber Markov chain, and mixing time.
- `GraphClasses.lean`: Line graphs, line graphs of multigraphs, quasi-line graphs, claw-free graphs, hereditary closure, and strict separations (`doubleK4Graph`, `circulantC7Sq`, `wheel5Graph`).
- `StarGadget.lean`: Star gadget `H_v` (`starGraph`), quasi-line and degree-`≤ 8` verification, partition-function sandwich bounds (Equations (3)–(6)), and Gibbs concentration.
- `DagGadget.lean`: Complete bipartite gadget `J_v = K_{3,3}` (`dagGraph`), subgraph-of-line-graph of degree `≤ 6` verification, partition-function sandwich bounds, and Gibbs concentration.
- `Combinatorics.lean`: Binary entropy and binomial bounds, permutation inclusion-exclusion (`bonferroni3_int`, `bonferroni5_int`), derangement and collision-free triple counts.
- `Magnifier.lean`: Existence of cubic bipartite `1 / 8`-magnifiers on `n + n` vertices for all sufficiently large `n` via probabilistic counting over collision-free permutation triples.
- `Mixing.lean`: Conductance / bottleneck lower bound (`mixingTime_ge_of_bottleneck`), Theorem 4 (`exists_torpid_quasiLine_family`), and Corollary 5 mixing part (`exists_torpid_lineSubgraph_family`).
- `BoundedLabelCover.lean`, `FourLin.lean`, `AmplifierCert.lean`, `AmplifierModel.lean`, `AmplifierSmall.lean`, `Amplifier.lean`, `CubicGadget.lean`, `AmpTable.lean`, `CubicReduction.lean`, `CubicMaxCut.lean`: Self-contained unconditional proof of Lemma 1 (`0.997`-inapproximability of Cubic MaxCut) from `CslibFrontier`'s PCP theorem (`pcp_theorem_gapCSP`).
- `HardnessGadgets.lean`, `Hardness.lean`: Polynomial-time computable encodings of `buildStarGraph` and `buildDagGraph`, graph isomorphism bridges, Theorem 3 (`theorem_3_quasiLine_hardness`), and Corollary 5 complexity part (`corollary_5_lineSubgraph_hardness`).

## Formalization Notes

- **Unconditional proof of Lemma 1**: Rather than assuming Berman–Karpinski (1999) as an external hypothesis, the formalization proves `0.997`-inapproximability of Cubic MaxCut (`gapCubicMaxCut_0997_npHard` and `P_eq_NP_of_cubicMaxCut_approx_0997`) unconditionally from the PCP theorem in `CslibFrontier`, via bounded-degree label cover, bounded-occurrence 4-LIN, probabilistic construction of bipartite `(2, 3)`-amplifiers, and cubic 4-LIN gadgets.
- **Explicit interaction constants**: In Theorem 3 and Corollary 5 we instantiate the universal constant with `hardnessMu = 2 ^ 3067 > 1`. In Theorem 4 and the mixing part of Corollary 5, for a `1 / 8`-magnifier on `2 n` vertices, a balanced set `S` of size `|S| = n` directly yields `|N(S) \ S| ≥ (1 / 8) |S| = n / 8` (compare the factor `1/8 × 2n = n/4` in the proof sketch of Theorem 4 at `IsingClawFree.tex:295`); using the direct bound `n / 8` yields the exact same `2 ^ (n - 2)` mixing-time lower bound with `μ = 2 ^ 152 > 1` (the theorem statement itself asserts the existence of a universal constant `μ > 1`, so it holds verbatim).
- **Strict PPT sampling model**: Part (ii) of Theorem 3 and Corollary 5 formalizes polynomial-time randomized sampling via `Cslib.Probability.IsPPTOn` over `Cslib.ProbComp`, showing that approximating `gibbsPMF H μ` within total variation distance `1 / 4` implies `RP = NP` (and in particular rules out polynomial-time approximate sampling unless `RP = NP`).
