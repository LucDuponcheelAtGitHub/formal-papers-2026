# Practical Linear-Time Computation of Smallest Suffixient Sets (`arXiv:2606.31034`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Practical Linear-Time Computation of Smallest Suffixient Sets* by Francisco Olivares and Gonzalo Navarro (`arXiv:2606.31034`).

## Source & Attribution

- **Title**: *Practical Linear-Time Computation of Smallest Suffixient Sets*
- **Author(s)**: Francisco Olivares, Gonzalo Navarro
- **Copyright**: Copyright © 2026 Francisco Olivares, Gonzalo Navarro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31034 (`arXiv:2606.31034`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream stringology carriers from `Cslib` and `CslibFrontier`:

- `Cslib.Algorithms.Lean.SuffixArray.suffixArray`, `IsSuffixArray`, `lcpArray` (`CslibFrontier.Algorithms.Lean.SuffixArray.Basic`)
- `Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix`, `bwtLast` (`CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic`)
- `List.lcpLen` (`CslibFrontier.Foundations.Data.List.CommonPrefix`)

## Module Layout

| Module | Contents |
|---|---|
| `Papers/arxiv_2606_31034/Defs.lean` | Sentinel-terminated texts, reversed SA/LCP/BWT wrappers (`saR`, `lcpR`, `bwtR`, `textPos`, `bwtPos`), right-maximal substrings, suffixient and smallest suffixient sets (Def. 1), `PSV`/`NSV`/boxes, `c`-run breaks, Eq. (1), and (last) `c`-candidates (Def. 2). |
| `Papers/arxiv_2606_31034/LastCandidate.lean` | Box structural lemmas, literal `Finset.max'` equivalence for Eq. (1), and Proposition 1 (`isRightmostBoxMax_iff_isLastCCandidate`, `lastCandidateSet_eq_rightmostBoxMaxSet`). |
| `Papers/arxiv_2606_31034/SuffixientCharacterization.lean` | SA/BWT duality for sentinel-terminated texts, LCP range-minimum lemma, suffix-interval laminarity, and unconditional proof of Eq. (1)'s smallest-suffixient-set optimality (`rightmostBoxMaxSet_isSmallestSuffixientSet`, `lastCandidateSet_isSmallestSuffixientSet`). |
| `Papers/arxiv_2606_31034/PLCAlgorithm.lean` | Linear-time monotone-stack `PSV`/`NSV` computation, Algorithm 1 (`plcAlgorithm`, `plcRun`), Lemma 1 (correctness + `O(n)` time and space), guarded repair (`plcAlgorithmGuarded`), and edge-case counterexamples. |
| `Papers/arxiv_2606_31034/LCAlgorithm.lean` | Algorithm 2 (`lcAlgorithm`, `lcRun`), exact lockstep equivalence with Algorithm 1 (`lcAlgorithm_eq_plcAlgorithm`), correctness, amortized `O(n)` time and `O(\overline{r})` / `O(n)` streaming stack-space bounds (`lcRun_time_and_space_bounds`), guarded repair (`lcAlgorithmGuarded`), and counterexamples. |
| `Papers/arxiv_2606_31034/Witnesses.lean` | Concrete non-degenerate witnesses on `bananaWord` (`"banana$"`), `nestedWord` (`"ababcaba$"`), and `unusedSymbolWord` (`[1, 1, 0]` over `Fin 3`). |
| `Papers/arxiv_2606_31034.lean` | Top-level umbrella module re-exporting all submodules. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2606_31034`. Array ranks (`saR`, `lcpR`, `bwtR`, run-break indices, stacks) are `0`-indexed (`0, …, n - 1`) to match `CslibFrontier`, while suffixient-set positions `x ∈ [1, n]` and `textPos` are `1`-indexed so that `T[1, x]` is literally `T.take x` and `0` matches the uninitialized `text_pos = 0` sentinel of Algorithms 1 and 2.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
|---|---|---|
| Preliminaries: `$`-terminated string, `\overline{T}`, `\mathrm{SA}_r`, `\mathrm{LCP}_r`, `\mathrm{BWT}_r`, `text(i)`, `bwt(j)` (§2, lines 154–159) | `SentinelTerminated`, `revText`, `saR`, `lcpR`, `bwtR`, `textPos`, `bwtPos`, `getElem_bwtR_eq_getElem_textPos` | Complete |
| Preliminaries: `\mathrm{PSV}`, `\mathrm{NSV}`, `box(i)`, `c`-run breaks, `\overline{r}`, right-maximal substrings (§2, lines 156–161) | `psv`, `nsv`, `boxLeft`, `boxRight`, `box`, `IsRunBreak`, `IsCRunBreak`, `cRunBreaks`, `numRuns`, `IsRightMaximal` | Complete |
| Definition 1 (`def:suffixient`, lines 167–169) | `IsSuffixientSet`, `IsSmallestSuffixientSet` | Complete |
| Equation (1) (`eq:rightmost-maximum`, line 184) & Cenzato et al. optimality | `boxCRunBreaks`, `IsRightmostBoxMax`, `isRightmostBoxMax_iff_eq_max'`, `rightmostBoxMaxSet`, `rightmostBoxMaxSet_isSmallestSuffixientSet` | Complete |
| Definition 2 (`def:last-candidate`, lines 188–204) | `isCCandidateAt`, `isLastCCandidateAt`, `IsCCandidate`, `IsLastCCandidate`, `lastCandidateSet` | Complete |
| Proposition 1 (`prop:last-candidate`, lines 208–221) | `isRightmostBoxMax_iff_isLastCCandidate`, `isRightmostBoxMax_iff_isLastCCandidate_text`, `lastCandidateSet_eq_rightmostBoxMaxSet`, `lastCandidateSet_isSmallestSuffixientSet` | Complete |
| Algorithm 1 (`alg:plain-lc-algo`, lines 230–263) | `computeBoxLeftArray`, `computeNSVArray`, `PLCEntry`, `plcUpdate`, `plcScanLoop`, `plcFinalize`, `plcAlgorithm`, `plcRun` | Complete (effective alphabet + `\|T\| ≥ 2`; guarded repair `plcAlgorithmGuarded` for all `T`) |
| Lemma 1 (PLC correctness, `O(n)` time & `O(n)` space, lines 265–273) | `plcAlgorithm_eq_lastCandidateSet`, `plcAlgorithm_isSmallestSuffixientSet`, `plcRun_time_and_space_bounds`, `plcAlgorithmGuarded_isSmallestSuffixientSet` | Complete |
| Algorithm 2 (`alg:lc-algo`, lines 279–321) | `LCEntry`, `LCState`, `lcPopNsv`, `lcUpdate`, `lcStep`, `lcScanLoop`, `lcFinalize`, `lcAlgorithm`, `lcRun` | Complete (effective alphabet + `\|T\| ≥ 2`; guarded repair `lcAlgorithmGuarded` for all `T`) |
| Algorithm 2 correctness, `O(n)` time, and streaming `O(\overline{r})` NSV / `O(n)` PSV stack-space bounds (§3 & §5, lines 277, 414) | `lcAlgorithm_eq_plcAlgorithm`, `lcAlgorithm_isSmallestSuffixientSet`, `lcRun_time_and_space_bounds`, `lcAlgorithmGuarded_isSmallestSuffixientSet` | Complete |
| Non-degenerate witnesses | `witness_bananaWord`, `witness_bananaWord_candidate_trichotomy`, `witness_nestedWord`, `witness_unusedSymbolWord_guarded` | Complete |

Section 4 (`main.tex:323-406`) reports empirical runtime and memory benchmarks on Pizza&Chili datasets and contains no mathematical claims.

## Formalization Notes

1. **Initialization of `R[c]` on unused alphabet symbols and length-`1` texts (`main.tex:242,258-261`, `main.tex:289,316-319`, `arXiv:2606.31034`)**:
   In both Algorithm 1 (`alg:plain-lc-algo`, line 242) and Algorithm 2 (`alg:lc-algo`, line 289), the per-symbol table `R[c]` is initialized to `(sa_pos := 1, text_pos := 0, candidate := true)` for every `c ∈ Σ`, and the final loop (lines 258–261 and 316–319) unconditionally inserts `R[c].text_pos` into `S` whenever `R[c].candidate = true`.
   - If the ambient alphabet `Σ` contains a symbol `c` that does not occur in `T`, then `R[c]` is never updated during the scan and retains `text_pos = 0, candidate = true`, causing both algorithms to emit the sentinel `0 ∉ [1, n]`. This is formally witnessed by `plcAlgorithm_counterexample_unused_symbol` and `lcAlgorithm_counterexamples` on `T = [1, 1, 0]` (`"aa$"`) over `Fin 3`.
   - Likewise, on the length-`1` sentinel-only string `T = [0]` (`"$"`) over `Fin 1`, the main loop `i = 2, …, n` is empty, so both literal algorithms output `{0}` instead of the unique smallest suffixient set `{1}`. This is formally witnessed by `plcAlgorithm_counterexample_singleton` and `lcAlgorithm_counterexamples`.
   - **Sharp repairs**:
     1. Restricting the literal pseudocode (`plcAlgorithm`, `lcAlgorithm`) to `|T| ≥ 2` over its effective alphabet (`∀ c : α, c ∈ T`) — which is standard in suffix-array literature — makes both literal algorithms exact (`plcAlgorithm_isSmallestSuffixientSet`, `lcAlgorithm_isSmallestSuffixientSet`) with `O(n)` time and space (`plcRun_time_and_space_bounds`, `lcRun_time_and_space_bounds`).
     2. Guarding the final loop with `R[c].text_pos ≠ 0` and returning `{1}` when `|T| = 1` (`plcAlgorithmGuarded`, `lcAlgorithmGuarded`) yields a smallest suffixient set unconditionally for every sentinel-terminated text over any finite alphabet (`plcAlgorithmGuarded_isSmallestSuffixientSet`, `lcAlgorithmGuarded_isSmallestSuffixientSet`, witnessed on `[1, 1, 0] : List (Fin 3)` by `witness_unusedSymbolWord_guarded`).

2. **Minor proof-prose clarifications in `main.tex` (`arXiv:2606.31034`)**:
   - At `main.tex:154`, the formula for the Burrows–Wheeler Transform writes `\mathrm{BWT}(T)[i] = T[\mathrm{SA}(T)[i - 1]]`, while the accompanying verbal definition right after correctly specifies the symbol preceding the `i`-th suffix (`T[\mathrm{SA}(T)[i] - 1]`). The formalization uses the standard upstream `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` matching the verbal definition.
   - In the proof of Proposition 1 (`main.tex:218`), the inequality `i_{h - a + d} < r_{h - a + d - 1}` is written strictly, whereas the right endpoint may be attained (`i_{h - a + d} ≤ r_{h - a + d - 1}`, which is what Definition 2 requires). The proof in `LastCandidate.lean` uses the non-strict bound directly.
   - In the proof of Lemma 1 (`main.tex:269`), the prose remarks that line 253 (`R[c].sa_pos ≤ PSV[i]`) holds at the first `c`-run break `i`. When `LCP_r[i] = 0`, one has `PSV[i] = 0 < 1 = R[c].sa_pos`, so line 253 is false; however, line 247 is also false (since `NSV[1] = n + 1 > i`) and the `else` branch (line 251) propagates the initial `R[c].candidate = true`, so the algorithm itself remains completely correct at the first `c`-run break.
