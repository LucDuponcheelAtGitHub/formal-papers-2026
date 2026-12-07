# Node-Weighted Triangles: Faster and Simpler (`arXiv:2605.08588`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shyan Akmal and Nick Fischer, *Node-Weighted Triangles: Faster
and Simpler* (`arXiv:2605.08588`, ICALP 2026), proving all combinatorial, asymptotic, and certified
Word-RAM and Real-RAM results in full under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Node-Weighted Triangles: Faster and Simpler*
- **Author(s)**: Shyan Akmal, Nick Fischer
- **Copyright**: \Copyright{Shyan Akmal and Nick Fischer}
- **Source**: https://arxiv.org/abs/2605.08588 (`arXiv:2605.08588v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `Matrix.Mul`, `Finset`, `Fintype`, `Asymptotics.IsBigO`,
  `Real.rpow`, `Real.log`, `Nat.log`, `Nat.clog`.
- **`CslibFrontier`**: `CslibFrontier.Computability.WordRAM` (`Code`, `Program`, `Data`,
  `ExecWithin`, `WP`, `Fits`, `wram_exec`, `wram_simp`, `Signed.Encoding`, `CountingLoop`, `Call`,
  `Compile`), `CslibFrontier.Computability.GenericRAM.Algebraic` (`Algebraic.real`), and
  `CslibFrontier.Algorithms.WordRAM.MergeSort`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_08588` across the modules in
`Papers/arxiv_2605_08588/`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Node-weighted triangle / `Min-NWT` / subgraph-pattern definitions, `TripartiteGraph`, `IsMMMonotone` (Assumption 2), `HasMMExponentBound` / `mmExponent` (Remark 1), `zeroTriangleCount`. |
| `Combinatorics.lean` | Lemma 1, greedy weight-frequency partition, Theorem 1 over any `[AddCommGroup W]` (`nwt_algorithm_correct`, `nwt_total_cost_le` `≤ 5 * MM(n)`), Footnote 1 (`nwt_unconditional_square_sizes`), and bit-scaling lemmas for `Min-NWT`. |
| `Counting.lean` | Section 4 Real Weights (`nwt_real_weights_correct`, `nwt_real_weights_cost_le`) and Counting Weighted Triangles (`counting_nwt_exact`, `counting_nwt_cost_le` `≤ 8 * MM(n)`, concrete 3-type `K₇` witness `counting_nwt_witness`). |
| `Extensions.lean` | Section 4 Larger Subgraph Patterns (`hasZeroWeightSubgraph_iff_blowup`, `pattern_nwt_cost_le`) and Sparse Graphs (`sparse_nwt_decomp`, `sparse_nwt_cost_le`, `sparse_nwt_exponent_bound`, `sparse_nwt_omega_two`). |
| `WordRAM/Callee.lean` | Certified Word-RAM callee interfaces (`SquareMMCallee`, `SquareIntMMCallee`, `RectMMCallee`, `TriCallee`) and concrete unconditional cubic witnesses (`naiveSquareMMCallee`, `naiveSquareIntMMCallee`, `naiveTriCallee`). |
| `WordRAM/Preprocess.lean` | Word-RAM input encoding (`encodeNWT`), signed-to-unsigned weight shifting (`ShiftWeights`), and merge-sort-based frequency grouping (`SortAndGroup`, `WeightGroups`). |
| `WordRAM/OneBlock.lean` | Word-RAM square-MM filtered-block subroutine (`OneBlock.code`, `OneBlock.exec` in `mm.time s + 100 * s^2`). |
| `WordRAM/OneWeightFixRect.lean` | Direct rectangular-MM Word-RAM implementation of Lemma 1 (`OneWeightFixRect.code`, `OneWeightFixRect.exec` in `rmm.time a b c + 50 * (a * b + b * c + a * c)`). |
| `WordRAM/TriBlock.lean` | Tripartite filtered graph construction (`tripartiteFilteredGraph`, `hasTriangle_tripartiteFilteredGraph_iff`), chunking bound (`ceilDiv_div_three_le_five`), register layout, and `s < 3` base-case routine (`bruteBlock`). |
| `WordRAM/TriBlockSub.lean` | Matrix initialization and tripartite adjacency/weight-filter materialization (`zeroMatBody`, `fillXY`, `fillXZ`, `fillYZ`). |
| `WordRAM/TriBlockExec.lean` | Certified Word-RAM reduction of a filtered block to unweighted triangle detection (`TriBlock.code`, `TriBlock.exec` in `125 * sup tri.time + 18000 * s^2`). |
| `WordRAM/BlockCallee.lean` | Unified `FilteredBlockCallee` interface bridging `OneBlock.toFilteredBlockCallee` (`SquareMMCallee`) and `TriBlock.toFilteredBlockCallee` (`TriCallee`). |
| `WordRAM/OneWeightFix.lean` | Unified Word-RAM Lemma 1 tiling `Y` and `Z` into `s × s` blocks (`OneWeightFix.code`, `OneWeightFix.exec`). |
| `WordRAM/ProcessWeightSub.lean` | Per-weight greedy-partition and two-pointer `Z`-matching subroutines (`ProcessWeight.code`, `exec_copySlice`, `exec_callOWF`, `exec_decJLoop`, `exec_matchZ`). |
| `WordRAM/ProcessWeight.lean` | Full per-weight execution theorem (`ProcessWeight.exec`) proving exactness and `O((n / f) * blk.time f + n * f)` time. |
| `WordRAM/ExactNWT.lean` | Full executable Word-RAM programs (`ExactNWT.program`, `ExactNWT.programBlock`) proving Theorem 1 (`theorem_exact_wordRAM` in `910 * mm.time n`), Footnote 1 (`theorem_exact_unconditional_wordRAM`), and concrete witness (`theorem_exact_naive_witness`). |
| `WordRAM/MinNWT.lean` | Full executable Word-RAM program (`MinNWT.program`) proving Corollary 1 (`Min-NWT`) witness recovery (`corollary_minNWT_wordRAM` in `3000 * mm.time n * (Nat.log 2 (2 * W) + 2)` via `ExecutesList`) and concrete witness (`corollary_minNWT_naive_witness`). |
| `WordRAM/TriNWT.lean` | Full executable Word-RAM program (`TriNWT.program`) proving the Section 4 reduction to unweighted triangle detection (`theorem_tri_reduction_wordRAM` in `73100 * tri.time n`) and concrete witness (`theorem_tri_reduction_naive_witness`). |
| `WordRAM/CountBlock.lean` | Word-RAM 0–1 integer-MM filtered-block triangle counting subroutine (`CountBlock.code`, `CountBlock.exec`). |
| `WordRAM/CountWeightFix.lean` | Word-RAM tiled slice triangle counting subroutine (`CountWeightFix.code`, `CountWeightFix.exec`). |
| `WordRAM/CountingType1Sub.lean`, `WordRAM/CountingType1.lean` | Per-weight-class Type-1 triangle counting (`CountingType1.code`, `CountingType1.exec`). |
| `WordRAM/CountingSub.lean`, `WordRAM/CountingNWT.lean` | Full executable Word-RAM program (`CountingNWT.program`) for Section 4 Counting Weighted Triangles (`theorem_counting_wordRAM` in `2000 * mm.time n`, concrete witness `theorem_counting_naive_witness`). |
| `WordRAM/PatternSub.lean`, `WordRAM/PatternOkWt.lean`, `WordRAM/PatternBuild.lean`, `WordRAM/PatternNWT.lean` | Full executable Word-RAM program (`PatternNWT.program`) for Section 4 Larger Subgraph Patterns (`theorem_pattern_wordRAM` in `n ^ (k % 3) * (1200 * k * k * mm.time (n ^ (k / 3)))`, concrete witness `theorem_pattern_naive_witness`). |
| `WordRAM/SparseSub.lean`, `WordRAM/SparseLoops.lean`, `WordRAM/SparseNWT.lean` | Full executable Word-RAM program (`SparseNWT.program`) for Section 4 Sparse Graphs (`theorem_sparse_wordRAM`, `theorem_sparse_exponent_wordRAM`, `theorem_sparse_omega_two_wordRAM`, concrete witness `theorem_sparse_naive_witness`). |
| `WordRAM/RealSub.lean`, `WordRAM/RealSort.lean`, `WordRAM/RealBlockSub.lean`, `WordRAM/RealBlock.lean`, `WordRAM/RealGroup.lean`, `WordRAM/RealProcessSub.lean`, `WordRAM/RealProcess.lean`, `WordRAM/RealNWT.lean` | Full executable `Cslib.GenericRAM.Algebraic.real` program (`RealNWT.program`) for Section 4 Real Weights (`theorem_real_weights_program` in `980 * mm.time n`, `theorem_real_weights_unconditional_program`, concrete irrational witness `theorem_real_weights_naive_witness`). |

## Source-to-Lean Correspondence

Every compiled definition, assumption, lemma, theorem, corollary, remark, and Section 4 extension
in `main.tex` is formalized 1:1 under `namespace Papers.arxiv_2605_08588`:

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2605_08588.*`) |
| :--- | :--- |
| **Theorem 1** (`main.tex:334–337, 416–478`): Exact `NWT` in `O(MM(n))` time | `nwt_algorithm_correct`, `nwt_total_cost_le` (`≤ 5 * MM n`), `ExactNWT.program`, `theorem_exact_wordRAM` (`910 * mm.time n`), `theorem_exact_naive_witness` |
| **Corollary 1** (`main.tex:350–353`): `Min-NWT` in `O(MM(n) · log W)` time | `isMinTriangleWeight_shifted_iff`, `minTruncWeight_step`, `isMinTriangleWeight_of_three_tests`, `MinNWT.program`, `corollary_minNWT_wordRAM` (`3000 * mm.time n * (Nat.log 2 (2 * W) + 2)`, returning `[x.val, y.val, z.val]` or `[]`), `corollary_minNWT_naive_witness` |
| **Remark 1** (`main.tex:355–363`): Matrix multiplication exponent `ω` and `O(n^{ω+ε})` | `HasMMExponentBound`, `mmExponent`, `hasMMExponentBound_of_gt_mmExponent` |
| **Assumption 2** (`main.tex:384–388`): `MM(n)/n²` nondecreasing | `IsMMMonotone`, `isMMMonotone_iff_nat`, `IsMMMonotone.div_mul_le`, `IsMMMonotone.natDiv_mul_le`, `IsMMMonotone.sq_le`, `IsMMMonotone.mono` |
| **Footnote 1** (`main.tex:386–387`): `n^α (log n)^β` monotonicity & unconditional `∑ MM(n_i)` with `∑ n_i² ≤ O(n²)` | `rpow_mul_log_div_sq_mono`, `rpow_mul_log_div_sq_not_mono_of_lt_two`, `nwt_unconditional_square_sizes`, `theorem_exact_unconditional_wordRAM`, `theorem_real_weights_unconditional_program` |
| **Lemma 1** (`main.tex:405–412`): Uniform-weight part `X` in `MM(|X|, |Y|, |Z|)` time | `TripartiteGraph.hasTargetTriangle_iff_filterYZ`, `TripartiteGraph.hasTriangle_iff_matrixMul`, `OneWeightFixRect.exec`, `OneWeightFix.exec` |
| **Section 4 — Reduction to Unweighted Triangle Detection** (`main.tex:484–493`): `NWT` in `O(Tri(n))` time | `tripartiteFilteredGraph`, `hasTriangle_tripartiteFilteredGraph_iff`, `TriBlock.exec`, `TriNWT.program`, `theorem_tri_reduction_wordRAM` (`73100 * tri.time n`), `theorem_tri_reduction_naive_witness` |
| **Section 4 — Real Weights** (`main.tex:495–499`): Algorithm applies unchanged over `ℝ` | `nwt_real_weights_correct`, `nwt_real_weights_cost_le`, `RealNWT.program`, `theorem_real_weights_program` (`980 * mm.time n` over `Algebraic.real`), `theorem_real_weights_unconditional_program`, `theorem_real_weights_naive_witness` |
| **Section 4 — Counting Weighted Triangles** (`main.tex:501–525`): Exact 3-type counting in `O(MM(n))` time | `zeroTriangleCount_partition`, `countType1Alg_eq_three_mul`, `countType2Alg_eq_two_mul`, `countType3Alg_eq_six_mul`, `counting_nwt_exact`, `counting_nwt_cost_le` (`≤ 8 * MM n`), `counting_nwt_witness`, `CountingNWT.program`, `theorem_counting_wordRAM` (`2000 * mm.time n`), `theorem_counting_naive_witness` |
| **Section 4 — Larger Subgraph Patterns** (`main.tex:527–532`): Node-weighted `H` (`k` vertices) in `O(n^{k mod 3} · MM(n^{⌊k/3⌋}))` | `tripartite_nwt_correct_and_cost`, `patternBlowupTripartite`, `hasZeroWeightSubgraph_iff_blowup`, `pattern_nwt_cost_le`, `PatternNWT.program`, `theorem_pattern_wordRAM` (`n ^ (k % 3) * (1200 * k * k * mm.time (n ^ (k / 3)))`), `theorem_pattern_naive_witness` |
| **Section 4 — Sparse Graphs** (`main.tex:534–539`): `m`-edge `NWT` in `O(m^{2ω/(ω+1)})` (and `O(m^{4/3})` when `ω = 2`) | `sparse_nwt_decomp`, `sparse_nwt_cost_le`, `sparse_nwt_exponent_bound`, `sparse_nwt_omega_two`, `SparseNWT.program`, `theorem_sparse_wordRAM`, `theorem_sparse_exponent_wordRAM`, `theorem_sparse_omega_two_wordRAM`, `theorem_sparse_naive_witness` |

## Concrete Unconditional Witnesses

To confirm joint satisfiability of all hypotheses and end-to-end executability of every compiled
Word-RAM and Real-RAM program without abstract oracle assumptions, the package proves concrete
ground witnesses:

- `theorem_exact_naive_witness`: executes `ExactNWT.program naiveSquareMMCallee` on a concrete
  `K₃` instance with zero-sum node weights `(-1, 2, -1)`.
- `corollary_minNWT_naive_witness`: executes `MinNWT.program naiveSquareMMCallee` via
  `ExecutesList`, returning a witness triple `[x.val, y.val, z.val]` satisfying
  `IsMinNodeWeightedTriangle` with weight sum `-4` on a weighted `K₄` instance `![10, -3, -2, 1]`
  and returning `[]` on the edgeless graph `⊥` on `Fin 3`.
- `theorem_tri_reduction_naive_witness`: executes `TriNWT.program naiveTriCallee` on a concrete
  `K₃` instance with zero-sum node weights `(-1, 2, -1)`.
- `theorem_real_weights_naive_witness`: executes `RealNWT.program naiveRealMMCallee` over
  `Cslib.GenericRAM.Algebraic.real` on `K₃` with irrational weights `(-√2, 2√2, -√2)`.
- `theorem_counting_naive_witness`: executes `CountingNWT.program naiveSquareIntMMCallee` on `K₇`
  with weights `![0, 0, 0, 1, 1, -1, -2]`, where Type-1, Type-2, and Type-3 zero-weight triangles
  are all simultaneously nonempty.
- `theorem_pattern_naive_witness`: executes `PatternNWT.program naiveSquareMMCallee` at
  `k = 4, n = 4` on both a positive `K₄` instance `![1, -2, 3, -2]` and a negative `K₄` instance
  `![1, 1, 1, 1]`.
- `theorem_sparse_naive_witness`: executes `SparseNWT.program naiveSquareMMCallee` on both `K₄`
  with weights `![1, -2, 1, 5]` (`Δ = 1`, positive) and `C₄` with weights `![1, -1, 1, -1]`
  (`Δ = 2`, negative).

## Formalization Notes

- **Footnote 1 monotonicity exponent (`Defs.lean:368–406` vs. `main.tex:387`)**: Footnote 1 in
  `main.tex:387` states that `MM(n) = n^α (log n)^β` satisfies `MM(n)/n²` nondecreasing for
  `α, β ≥ 0`. Mathematically `2 ≤ α` is needed so that `n^{α - 2}` is nondecreasing;
  `rpow_mul_log_div_sq_not_mono_of_lt_two` constructs a counterexample for every `α < 2` (at `β = 0`
  comparing `n = 1` and `n = 2`), while `rpow_mul_log_div_sq_mono` proves monotonicity for all
  `α ≥ 2` and `β ≥ 0` using `(Real.log n + 1)^β` on `n ≥ 1` (avoiding `0^0` at `n = 1`).
- **Positivity and logarithmic word-width bounds**: Concrete machine theorems (`ExactNWT`, `MinNWT`,
  `TriNWT`, `CountingNWT`, `PatternNWT`, `SparseNWT`, `RealNWT`) explicitly assume `1 ≤ n` (together
  with `1 ≤ m`, `1 ≤ Δ` in `SparseNWT`, and `3 ≤ k` in `PatternNWT` where the blowup block size is
  `n^{⌊k/3⌋}`) and `max 2 callee.widthCoeff * Nat.clog 2 (...) ≤ w` so that vertex indices, matrix
  dimensions, shifted weights, and compiled code addresses fit in `w`-bit words without overflow.
- **Machine models and callee interfaces**: Integer and Boolean Word-RAM algorithms (`ExactNWT`,
  `MinNWT`, `TriNWT`, `CountingNWT`, `PatternNWT`, `SparseNWT`) target deterministic `Cslib.WordRAM`,
  with `CountingNWT` parameterized by `SquareIntMMCallee` (0–1 integer matrix multiplication,
  matching `main.tex:506–508`) rather than Boolean matrix multiplication. Real-weighted `NWT`
  (`RealNWT`) targets `Cslib.GenericRAM.Algebraic.real` (`RealMMCallee`), matching `main.tex:495–499`
  with unit-time exact `ℝ` addition/comparison alongside `w`-bit word addressing.
- **`Min-NWT` witness recovery (`MinNWT.lean`)**: `MinNWT.program` formalizes the full
  witness-returning problem (`main.tex:318, 350–353`), combining the `[VW2013, Theorem 3.3]`
  bit-scaling optimal-weight loop with target-weight triangle extraction to output `[x.val, y.val, z.val]`
  or `[]` via `ExecutesList`.
