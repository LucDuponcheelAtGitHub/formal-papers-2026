# Optimal Local Interventions in the Two-Dimensional Abelian Sandpile Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Optimal local interventions in the two-dimensional Abelian
sandpile model* (`arXiv:2603.24459v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record two boundary-edge conventions in the compiled preprint *Optimal local
interventions in the two-dimensional Abelian sandpile model* by Maike C. de Jongh, Richard J.
Boucherie, and M. N. M. van Lieshout (`arXiv:2603.24459v1`, `20260316.tex`), together with their
compiling Lean 4 counterexamples and unified wired-lattice formulations in
`namespace Papers.arxiv_2603_24459`.

All main polynomial formulas, wave-peeling recurrences, cornerstone characterizations, and stability
levels in Sections 3–4 and Appendix A hold without modification under the wired-lattice edge
convention of Section 2.

---

### 1. Wired Sink Edges in Algorithm 1 and Theorem 3.3

- **Source location**: `arXiv:2603.24459v1` (`20260316.tex`, Section 3, Algorithm 1, Step 1,
  line 331; proof of Theorem 3.3, lines 353 and 357).
- **Note**: Section 2 defines the sandpile model on the *wired lattice* obtained by
  identifying $\mathbb{Z}^2 \setminus V$ with a sink vertex $s$ (so every box vertex $v \in V$ has
  total degree $4$, and toppling $v$ subtracts $\Delta_{vv} = 4$). In Algorithm 1, Step 1
  initializes the auxiliary directed graph as $(V, E)$ on vertex set $V$, while Steps 2 and 4 add
  outgoing edges from each selected vertex $v$ to its neighbours "w.r.t. the lattice", and the proof
  of Theorem 3.3 (lines 353 and 357) explicitly uses $\mathrm{outdeg}(v) = 4$ for every selected
  vertex $v \in V$ so that Step 5 yields $\eta'(v) = \eta(v) + \mathrm{indeg}(v) - \mathrm{outdeg}(v)
  = \eta^A(v)$. If directed edges are restricted strictly to pairs in $V \times V$ without the
  wired sink edges, any vertex $v \in W_A(\eta)$ on the boundary of $V$ has outdegree
  $\deg_V(v) \le 3 < 4$, causing $\eta'(v)$ in Step 5 to exceed $\eta^A(v)$ by
  $4 - \deg_V(v) = \mathrm{sinkEdgeMultiplicity}(v) > 0$.
- **Lean counterexample**: `Papers.arxiv_2603_24459.boxOnlyAlg_boundary_counterexample`
  (`Papers/arxiv-2603.24459/WaveAlgorithm.lean`) considers the $3 \times 3$ wired lattice ($L = 3$),
  the $2 \times 2$ corner generator $A = \{(0, 0), (0, 1), (1, 0), (1, 1)\}$, and the stable
  sandpile $\eta = 3 \cdot \mathbf{1}_A \in \Omega$. No vertex outside $A$ triggers in Step 4
  ($W_A(\eta) = A$), and the true post-wave sandpile satisfies $\eta^A((0, 0)) = 1$ with
  `remainingCritical η A = ∅` (true conditional expected avalanche size $4$). Under the $V \times V$
  box-only Step-5 formula `boxOnlyStep5Sandpile`, the corner $(0, 0)$ has $\mathrm{indeg}_V = 2$ and
  $\mathrm{outdeg}_V = 2$, giving $\eta'_V((0, 0)) = 3 \ne 1$ and leaving a spurious post-wave
  critical component $\{(0, 0)\}$.
- **Resolution**: `AlgGraph`, `algAddOutgoing`, `AlgEvaluatesTo`, and `avalancheAnalysisAlg`
  (`Papers/arxiv-2603.24459/WaveAlgorithm.lean`) represent the auxiliary directed multigraph on the
  wired vertex set `Option (Vertex L)` ($V \cup \{s\}$), adding `wiredEdgeMultiplicity L (some v) y`
  outgoing edges from each selected vertex $v$ so every selected vertex has outdegree $4$. Under
  this wired-lattice formulation, Theorem 3.3 (`algStep4_terminates`, `algStep4_terminal_spec`,
  `algEvaluatesTo_iff_eq_condExpAvalancheSize`, `avalancheAnalysisAlg_eq_condExpAvalancheSize`)
  holds unconditionally for all generators $A \subseteq V$.

---

### 2. Wired-Lattice vs. Box-Restricted Square Boundaries and Concentric Rings in Section 4

- **Source location**: `arXiv:2603.24459v1` (`20260316.tex`, Section 4, displayed
  definitions of $\delta^{\mathrm{in}}(A)$, $C(A)$, and $\mathrm{int}(A)$ on lines 439–441, used in
  Lemma 4.3, Lemma 4.4, Lemma 4.5, and Theorem 4.6).
- **Note**: Lines 439–441 define $\delta^{\mathrm{in}}(A)$, $C(A)$, and
  $\mathrm{int}(A)$ by counting neighbours $w$ inside the finite box $V$ (explicitly writing
  "$w \in A$ for all $w \in V$ such that $v \sim w$" for $\mathrm{int}(A)$ on line 441). In the
  proofs of Theorems 4.1, 4.2, and 4.6 and Lemmas 4.3–4.5, however, an $N \times N$ square $A^{(N)}$
  is partitioned using its four corners (internal degree $2$ in $A^{(N)}$), $4(N - 2)$
  inner-boundary vertices (internal degree $3$ in $A^{(N)}$), and $(N - 2) \times (N - 2)$ interior
  (internal degree $4$ in $A^{(N)}$), matching the wired-lattice toppling dynamics where boundary
  vertices of $V$ send their remaining $4 - \deg_V(v)$ grains to the sink $s$. When $A^{(N)}$ lies
  strictly inside $V$, the $V$-restricted and wired-lattice definitions coincide; when $A^{(N)}$
  touches the boundary of $V$, the literal $V$-restricted formulas (`boxInnerBoundary`,
  `boxCorners`, `boxInterior`, `boxSquareRing`) assign box-boundary vertices of $A^{(N)}$ fewer
  outside neighbours inside $V$ than the number of grains they dissipate outside $A^{(N)}$.
- **Lean counterexample**: `Papers.arxiv_2603_24459.boxSquareRing_boundary_counterexample`
  (`Papers/arxiv-2603.24459/CornerstoneOptimization.lean`) exhibits the $3 \times 3$ square
  generator $A = \mathrm{squareSet}\,4\,0\,0\,3$ touching the top-left corner of the $4 \times 4$
  wired lattice ($L = 4$) in the stable sandpile $\eta = 3 \cdot \mathbf{1}_A \in \Omega$. Because
  both neighbours of $(0, 0)$ in $V$ belong to $A$, $(0, 0)$ has zero neighbours in $V \setminus A$
  and falls into the literal $V$-restricted center ring `boxSquareRing 3 A 1`; yet
  $\mathbb{E}[X(\gamma_{(0,0)} \eta) \mid Y \in A] = 65 / 9 \ne 8$ (contrasting with the Lemma 4.3
  center value $8$), and the true cornerstone set `cornerstones η A` (attaining minimum conditional
  expectation $64 / 9$) differs from `boxSquareRing 3 A 2 \ boxCorners A`.
- **Resolution**: `innerBoundary`, `squareCorners`, `squareInterior`, and `squareRing`
  (`Papers/arxiv-2603.24459/SquareRings.lean`) count outside neighbours in the ambient wired
  lattice (`outsideLatticeDegree A v = 4 - internalDegree A v`), making Theorems 4.1, 4.2, and 4.6,
  Lemmas 4.3–4.5, and Corollary 4.7 hold unconditionally for *all* $N \times N$ square generators
  $A \subseteq V$ (including squares touching $\partial V$). For strictly interior squares
  (`IsInteriorSquare N A`), `boxSquareRing_eq_squareRing_of_isInteriorSquare` proves exact equality
  between the two definitions, and `CornerstoneOptimization.lean` also exports
  `condExpAvalancheSize_removeGrains_center_box`,
  `condExpAvalancheSize_removeGrains_ring_noncorner_box`,
  `condExpAvalancheSize_removeGrains_ring_corner_box`, and `cornerstones_of_isInteriorSquare_box`
  directly in terms of `boxSquareRing` and `boxCorners`.

## Source & Attribution

- **Title**: *Optimal local interventions in the two-dimensional Abelian sandpile model*
- **Author(s)**: Maike C. de Jongh, Richard J. Boucherie, M. N. M. van Lieshout
- **Copyright**: Copyright © 2026 Maike C. de Jongh, Richard J. Boucherie, M. N. M. van Lieshout (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24459 (`arXiv:2603.24459v1`, submitted 2026-03-25); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

Every compiled mathematical definition, lemma, remark, algorithm, theorem, and corollary in
`arXiv:2603.24459v1` (`20260316.tex`, Sections 2–4 and Appendix A) is
formalized inside `namespace Papers.arxiv_2603_24459` under standard Lean axioms, with zero
external axioms or unformalized sections:

- **Two-dimensional wired Abelian sandpile model (Section 2)**: finite $L \times L$ grid box
  `Vertex L = Fin L × Fin L` with bijection `boxCoordEquiv` to $\{1, \ldots, L\}^2 \cap \mathbb{Z}^2$,
  sink-edge multiplicities (`sinkEdgeMultiplicity`, `wiredEdgeMultiplicity`), toppling Laplacian
  `topplingMatrix`, operators $\alpha_v, \gamma_v, \tau_v, I$, Dhar's Abelian least-action
  stabilization and unique relaxation `relax` (proved via a superharmonic row potential), toppling
  counts `topplingCount`, avalanche size `avalancheSize`, uniform Markov transition kernel
  `sandpileTransitionProb` / `sandpileStepPMF`, MeasureTheory conditional expected avalanche size
  `condExpAvalancheSize` ($\mathbb{E}[X(\eta) \mid Y \in A]$), stability level `stabilityLevel`
  ($\lambda(\eta, A)$), and cornerstone vertices `cornerstones` ($B^*_A(\eta)$).
- **Wave decomposition, generator recursion, and Algorithm 1 (Section 3)**: Ivashkevich's
  single-wave nodup and permutation-uniqueness theorems (`isWaveSeq_nodup`, `perm_of_isWaveSeq`),
  wave-size sum formula (`avalancheSize_eq_sum_waveSize`), first-wave invariance on generators
  (Lemma 3.1, `firstWave_eq_of_isGenerator`), explicit $9 \times 9$ witness of post-wave generator
  splitting with distinct second-wave sizes $2$ and $1$ (Figure 1,
  `exists_generator_split_diff_second_wave`), recursive conditional expectation across child
  generators (Lemma 3.2, `condExpAvalancheSize_generator_rec`), generator depth $\rho(\eta, A)$ and
  its maximum single-vertex toppling characterization (`generatorDepth_eq`,
  `generatorDepth_eq_max_topplingCount`), and termination and confluence of the wired-lattice
  directed-multigraph wave algorithm (Algorithm 1 and Theorem 3.3,
  `algEvaluatesTo_iff_eq_condExpAvalancheSize`, `avalancheAnalysisAlg_eq_condExpAvalancheSize`).
- **Square-shaped generators and optimal local interventions (Section 4 & Appendix A)**: concentric
  square rings $R_1(A), \ldots, R_{\lceil N/2 \rceil}(A)$ and punctured-square connectivity, exact
  expected avalanche size $(3N^4 + 15N^3 + 20N^2 - 8) / (30N)$ (Theorem 4.1,
  `condExpAvalancheSize_of_isSquareSet`), local avalanche confinement and upper bound for any
  $N \times N$ square surrounded by noncritical vertices (Remark 1,
  `topplingCount_eq_zero_of_notMem_of_isSquareSet`,
  `condExpAvalancheSize_le_of_isSquareSet_of_outerBoundary_noncritical`), generator depth
  $\lceil N / 2 \rceil$ (Theorem 4.2, `generatorDepth_of_isSquareSet`), exact post-intervention
  conditional expectations at center, non-corner ring, and subsquare-corner vertices (Lemmas 4.3,
  4.4, and 4.5), scale-free characterization of cornerstone vertices $B^*_{A^{(N)}}(\eta)$ settling
  at $R_3(A^{(N)}) \setminus C(\bigcup_{i=1}^3 R_i(A^{(N)}))$ for all $N \ge 5$ (Theorem 4.6,
  `cornerstones_of_isSquareSet`), and closed-form stability levels $\lambda(\eta, A^{(N)})$
  (Corollary 4.7, `stabilityLevel_of_isSquareSet`).

Two boundary-edge conventions in Algorithm 1 (Step 1) and Section 4 (lines 439–441) are documented
with compiling counterexamples and interior-square equivalence corollaries in
`## Formalization Notes`.

## Module Layout & Section Mapping

| Module | Paper Section | Main Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2603.24459/SandpileModel.lean` | Section 2 & Section 4 (stability level) | Wired lattice, $\Delta, \alpha_v, \gamma_v, \tau_v, I, R$, Dhar's Abelian stabilization, Markov kernel, $\mathbb{E}[X(\eta) \mid Y \in A]$, $\lambda(\eta, A)$, $B^*_A(\eta)$ |
| `Papers/arxiv-2603.24459/SquareRings.lean` | Section 4 (lines 437–450) | $N \times N$ squares, $\delta^{\mathrm{in}}(A), C(A), \mathrm{int}(A), \delta^{\mathrm{out}}(A)$, rings $R_j(A)$, peeling identities, intact & punctured square connectivity |
| `Papers/arxiv-2603.24459/WaveDecomposition.lean` | Section 3 (lines 212–318) | Ivashkevich single-wave nodup & uniqueness, wave-size sum, Lemma 3.1 (`firstWave_eq_of_isGenerator`), Lemma 3.2 (`condExpAvalancheSize_generator_rec`), depth $\rho(\eta, A)$ (`generatorDepth_eq_max_topplingCount`) |
| `Papers/arxiv-2603.24459/WaveAlgorithm.lean` | Section 3 (Figure 1, Algorithm 1, Theorem 3.3) | `exists_generator_split_diff_second_wave`, Algorithm 1 state machine, Theorem 3.3 (`algEvaluatesTo_iff_eq_condExpAvalancheSize`, `avalancheAnalysisAlg_eq_condExpAvalancheSize`), `boxOnlyAlg_boundary_counterexample` |
| `Papers/arxiv-2603.24459/SquareAvalanches.lean` | Section 4 (Theorems 4.1–4.2, Remark 1, Lemma 4.3) | `condExpAvalancheSize_of_isSquareSet`, Remark 1 confinement & upper bound, `generatorDepth_of_isSquareSet`, unified interior-puncture wave peeling, `condExpAvalancheSize_removeGrains_center` |
| `Papers/arxiv-2603.24459/CornerstoneOptimization.lean` | Section 4 (Lemmas 4.4–4.5, Theorem 4.6, Corollary 4.7) & Appendix A | `condExpAvalancheSize_removeGrains_ring_noncorner`, `condExpAvalancheSize_removeGrains_ring_corner`, `cornerstones_of_isSquareSet`, `stabilityLevel_of_isSquareSet`, `IsInteriorSquare` box corollaries, `boxSquareRing_boundary_counterexample`, `interiorSquareFive_in_seven_nonvacuous` |
| `Papers/arxiv-2603.24459.lean` | Umbrella | Re-exports all six paper modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2603_24459
lake exe axioms --module Papers.arxiv_2603_24459
```
