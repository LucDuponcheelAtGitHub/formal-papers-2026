# If Edge Coloring is Hard under SETH, then SETH is False

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Alexander S. Kulikov** and **Ivan Mihajlin**, *If Edge Coloring is Hard under SETH, then SETH is False* (`arXiv:2607.21276`). All definitions, intermediate constructions, and main theorems are proved completely (`0` `sorry`, `0` `admit`, `0` `native_decide`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Source & Attribution

- **Title**: *If Edge Coloring is Hard under SETH, then SETH is False*
- **Author(s)**: Alexander S. Kulikov, Ivan Mihajlin
- **Copyright**: Copyright © 2026 Alexander S. Kulikov, Ivan Mihajlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21276 (`arXiv:2607.21276v1`); DOI: https://doi.org/10.1137/1.9781611977936.12; Published (cs.CC, DOI 10.1137/1.9781611977936.12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Computational Model

The proof of Kulikov and Mihajlin combines fine-grained self-reducibility with the Method of Four Russians: precomputing a lookup table of size $2^\nu$ (or $2^{\binom{k}{2}}$) for small target instances and answering every oracle query of the inner reduction in $O(\nu)$ (or $O(k^2)$) random-access time. We formalize this faithfully on the standard deterministic Word RAM (`Cslib.WordRAM`, `Basis.standard`, `rand`-free structured programs with $O(\log(T + \lvert\mathrm{enc}\rvert))$-bit words):

- **Oracle compilation & generation-stamped memory** (`OracleWordRAM`, `StampedWordRAM`, `WordRAMHelpers`, `TableCompilation`): extends `Cslib.WordRAM.Code .standard` with an adaptive `query dst base len` instruction (`OracleCode`), a general inline compiler `compileOracle` routing `width%` through a logical width register, and generation-stamped scratch banks (`stampCode`, `compileOracleStamped`) that support $O(1)$ bank reset across arbitrarily many oracle calls.
- **Exact Chromatic Index DP & Inclusion–Exclusion** (`PaperLib/Combinatorics/SimpleGraph/ChromaticIndexDP.lean`): shared textbook library module establishing both Lawler's (1976) subset dynamic programming recurrence (`matchingCoverDP_edgeFinset_eq_chromaticIndex`) and the Björklund–Husfeldt–Koivisto (2009) inclusion–exclusion formula (`edgeColorable_iff_matchingCoverIE_pos`) on `SimpleGraph.chromaticIndex`.
- **Edge Coloring on the Word RAM** (`EdgeColoringDefs`, `EdgeColoringDP`, `EdgeColoring`, `EdgeColoringSolver`): implements Lawler's DP on `Cslib.WordRAM` in $O((n^2 + 1)\cdot 3^{\binom{n}{2}})$ steps (requiring zero multiword arithmetic since all DP entries are $\le \binom{n}{2}$), builds the lookup table for all $2 \le r \le k$ vertex graphs in $O((k^2 + 1)\cdot 6^{\binom{k}{2}})$ steps, and answers stamped queries on $t \le k$ vertices in $O(t^2)$ steps.
- **SAT / $k$-SAT Self-Reducibility & Theorem 1** (`SATSelfReducibility`, `BruteForceSAT`, `Theorem1`): uses the canonical `ClauseCode` word encoding (`Cslib.Algorithms.WordRAM.ClauseCode.encodeClauseBy Fin.val`, matching `Schoening.encode`) and proves efficient $O^*$ self-reducibility of `FinSAT` and `FinKSAT k` by branching on variables $n/b \dots n-1$. In Theorem 1, large formulas ($n \le B_L \lfloor\log_2(L+1)\rfloor$) are solved directly by `bruteForceSATCode` in $O(2^n L) = O((L+1)^{B_L + 1}) = O^*(1)$, while small formulas run the Edge Coloring table builder with $k = \lfloor\sqrt{n/6}\rfloor + t_0$ (so $6^{\binom{k}{2}} \le 6^{t_0^2}\cdot 2^{n/2}$), refuting `WordRAMSETH`.

## Modules

| Module | Contents |
| :--- | :--- |
| `PaperLib.Combinatorics.SimpleGraph.ChromaticIndexDP` | Lawler's matching-cover DP and BHK inclusion–exclusion for `SimpleGraph.chromaticIndex` |
| `Papers.arxiv_2607_21276.OracleWordRAM` | `OracleCode`, `OracleExec`, `compileOracle` with logical `width%` routing |
| `Papers.arxiv_2607_21276.StampedWordRAM` | Generation-stamped memory (`stampCode`, `compileOracleStamped`) |
| `Papers.arxiv_2607_21276.WordRAMHelpers` | `bitStringCode`, `computeHCode`, `natLog2Code`, stamped copy/unpack/code helpers |
| `Papers.arxiv_2607_21276.FineGrained` | Definitions 1–2, basic transfer lemma, synthetic upwards reduction |
| `Papers.arxiv_2607_21276.TableCompilation` | `bitTableLookupCode`, `buildBitTableCode`, `wrapStampedOracle` |
| `Papers.arxiv_2607_21276.ExponentiallyUpwardsCore` | Four Russians parameter arithmetic, `fourRussians_hA_on_q`, `exponentiallyUpwards_core` |
| `Papers.arxiv_2607_21276.ExponentiallyUpwards` | Theorem 2, immediate corollary, and non-vacuity witness |
| `Papers.arxiv_2607_21276.EdgeColoringDefs` | `DenseGraph`, `EdgeColoringInstance`, `EdgeColoring`, submask enumeration lemmas |
| `Papers.arxiv_2607_21276.EdgeColoringDP` | Word-RAM Lawler DP `chromaticIndexDPCode` ($O((n^2 + 1)\cdot 3^{\binom{n}{2}})$) |
| `Papers.arxiv_2607_21276.EdgeColoring` | `buildEdgeColoringTableCode` and `edgeColoringTableLookupCode` |
| `Papers.arxiv_2607_21276.EdgeColoringSolver` | Standalone exponential-time decider and $K_3$/$K_4$ witnesses |
| `Papers.arxiv_2607_21276.SATSelfReducibility` | `FinSAT`, `FinKSAT`, `WordRAMSETH`, `satBranchOracleCode`, self-reducibility |
| `Papers.arxiv_2607_21276.BruteForceSAT` | `bruteForceSATCode` ($O(2^n L)$ memory-preserving SAT decider) |
| `Papers.arxiv_2607_21276.Theorem1Arithmetic` | `natSqrtCode` and standalone quantitative real/integer bounds for Theorem 1 |
| `Papers.arxiv_2607_21276.Theorem1` | `theorem1Prog`, Theorem 1 (`edgeColoringHardness_refutes_SETH`), $k$-SAT variant |
| `Papers.arxiv_2607_21276` | Root re-export module |

## Fidelity Mapping

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`arxiv.tex:251–269`) | `FineGrainedDeltaReducible`, `FineGrainedReducible`, `FineGrainedStarReducible` | Exact match: monotone nonnegative bounds `p`, `q`, `δ(ε) > 0`, adaptive oracle calls with `O(p^{1-δ(ε)})` time and `∑ q(n_i)^{1-ε} ≤ O(p^{1-δ(ε)})` | Exact match for `(P, p) ≤_δ (Q, q)` and `(P, p) ≤ (Q, q)` | `OracleCode`, `OracleExec`, `oracleOf`, `querySize` on `Cslib.WordRAM` | Exact binder match; `∀ qi ∈ qs, qi ∈ Set.range encQ` enforces valid queries | `FAITHFUL` |
| Fine-grained transfer (`arxiv.tex:271–272`) | `FineGrainedReducible.decidableInO_of_faster` | `(P, p) ≤ (Q, q)`, integer/≥1 values, standard Word-RAM encoding fits, `Q` in `O(q^{1-ε})` | `∃ δ > 0`, `P` decidable in `O(p^{1-δ})` on Word RAM | `WordRAMDecidableInO`, `compileOracle`, `wrapPureSolverCode` | Standard Lean axioms; `InputFits` witness satisfied by `encBits`/`encFinCNF` | `FAITHFUL` |
| Synthetic upwards reduction (`arxiv.tex:184–187`) | `syntheticPad`, `syntheticP'`, `syntheticUpwardsReduction` | Any binary problem `P : Set (List Bool)` | `(P', s^{3/2}) ≤ (P, s^3)` via padding `x ↦ x01^{\lvert x\rvert^2}` | `encBits`, `FineGrainedReducible` | Exact padding length `s + 1 + s^2`; handles all `s ≥ 0` | `FAITHFUL` |
| Definition 2 (`arxiv.tex:292–307`) | `EfficientlySelfReducible`, `EfficientlyComputable` | Monotone `p ≥ 0`, `∀ 0 < α < 1` fine-grained self-reduction with query bound `p(n') ≤ p(n)^α` | Exact match of efficient self-reducibility | `OracleCode`, `OracleExec`, `EfficientlyComputable` | No invented regularity; exact query bound `p(n') ≤ p(n)^α` | `FAITHFUL` |
| SAT / `k`-SAT self-reducibility (`arxiv.tex:315–316`) | `sat_efficientlySelfReducible_star`, `ksat_efficientlySelfReducible_star` | `0 < α < 1`, `ε > 0`, canonical `ClauseCode` CNF input | `O^*` fine-grained self-reduction for `2^n` with query size `≤ 2^{α n}` | `FinSAT`, `FinKSAT`, `satBranchOracleCode`, `restrictCNF` | `restrictCNF` preserves `k`-CNF width; non-vacuity via `finSAT_nonvacuous` | `FAITHFUL` |
| Theorem 2 (`arxiv.tex:132–145`, `402–423`) | `exponentiallyUpwards_core`, `exponentiallyUpwards` | Monotone efficiently computable `p : ℕ → ℕ`, `P` efficiently self-reducible for `p`, `Q` in `O(β^s)` (`β > 1`), `(P, p) ≤ (Q, γ^s)` (`γ > 1`) | `∃ ε > 0`, `P` decidable in `O(p(s)^{1-ε})` | `fourRussiansProg`, `buildBitTableCode`, `bitTableLookupCode`, `wrapStampedOracle` | Standard Lean axioms; joint non-vacuity proved by `exponentiallyUpwards_nonvacuous` | `FAITHFUL` |
| Corollary of Theorem 2 (`arxiv.tex:147–151`) | `exponentiallyUpwards_corollary` | `α > 1`, `β > 1`, `P` in `O(α^s)`, `P` efficiently self-reducible for `β^s` | `∃ γ, 1 < γ ∧ γ < β ∧` `P` in `O(γ^s)` | `exponentiallyUpwards_core`, `corNuCode` | Rational threshold `s / b_rat + b₀` avoids real-computability gaps | `FAITHFUL` |
| Theorem 1 (`arxiv.tex:95–104`, `345–400`) | `edgeColoringHardness_refutes_SETH`, `ksat_edgeColoringHardness_implies_faster_ksat` | `α > 1` and `(SAT, 2^n) ≤^* (EdgeColoring, α^{n^2})` (or `(k-SAT, 2^n) ≤^* (EdgeColoring, α^{n^2})`) | `¬ WordRAMSETH` (and `O^*(2^{(1-σ)n})` `k`-SAT solver) | `EdgeColoring`, `FinSAT`, `FinKSAT`, `WordRAMSETH`, `theorem1Prog`, `PaperLib.SimpleGraph.matchingCoverDP` | Standard Lean axioms; zero `sorry`/megatheorems; `K₃`/`K₄` and SAT witnesses proved | `FAITHFUL` |

## Verification

Built and checked with `lake`:
- `lake build --wfail PaperLib.Combinatorics.SimpleGraph.ChromaticIndexDP Papers.arxiv_2607_21276`
- `lake exe module-system PaperLib.Combinatorics.SimpleGraph.ChromaticIndexDP Papers.arxiv_2607_21276`
- `lake exe axioms --module PaperLib.Combinatorics.SimpleGraph.ChromaticIndexDP` and `... --module Papers.arxiv_2607_21276`
- `lake exe runLinter --no-build`
