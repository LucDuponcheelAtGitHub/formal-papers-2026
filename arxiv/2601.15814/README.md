# Formalization of `arXiv:2601.15814`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of Ryosuke Yamano and Tetsuo Shibuya,
*"Improved Approximation Ratios for the Shortest Common Superstring Problem with Reverse
Complements"* (`arXiv:2601.15814`, DOI `10.4230/LIPIcs.CPM.2026.15`), establishing every
definition, algorithm, equation, lemma, and theorem of the paper under standard Lean axioms.

## Source & Attribution

- **Title**: *Improved Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements*
- **Author(s)**: Ryosuke Yamano, Tetsuo Shibuya
- **Copyright**: \Copyright{Ryosuke Yamano and Tetsuo Shibuya}
- **Source**: https://arxiv.org/abs/2601.15814 (`arXiv:2601.15814v1`); DOI: https://doi.org/10.4230/LIPIcs.CPM.2026.15
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2601_15814` and are exported via
`Papers/arxiv_2601_15814.lean`:

- `Papers/arxiv_2601_15814/Defs.lean`: DNA alphabet `DnaBase` (`a, t, g, c`) with Watson–Crick
  complement `DnaBase.comp`, general reverse complement `rc` for arbitrary involutive
  `comp : α → α`, proper overlaps `IsProperOverlap`/`ov`/`ovStr`, `pref`/`suff`/`dist`,
  `mergePair`/`mergeList`, `pathDist`/`pathOverlap`, and Monge / reverse-complement Monge
  inequalities (`monge_ov`, `rc_monge_ov`).
- `Papers/arxiv_2601_15814/CycleCover.lean`: SCS-RC problem formulation (`IsSubstringFree`,
  `IsValidInstance`, `IsSuperstringRC`, `totalLen`, `optLen`, `lengthRatio`, `compressionRatio`,
  `IsLengthApprox`, `IsCompressionApprox`), oriented selections (`IsOrientedSelection`),
  optimal superstring representation (`exists_optimal_superstring_mergeList`), cycle covers
  (`IsCycleCover`, `IsOptimalCycleCover`, `coverWeight`, `optCycleCoverWeight`), and Equation (1)
  (`optCycleCoverWeight_le_optLen`).
- `Papers/arxiv_2601_15814/Periodicity.lean`: string factors, periods, cyclic shifts, primitivity,
  strong Fine–Wilf periodicity theorem (`fine_wilf`), minimal factor `factor`, `period`,
  string equivalence `StringsEquiv`, and Lemma 7 (`ov_lt_period_add_period`,
  `ov_le_period_add_period`).
- `Papers/arxiv_2601_15814/OverlapRotation.lean`: periodic semi-infinite strings
  (`IsPeriodicSemiInf`, `rotateSemiInf`, `repeatSemiInf`, `semiInfFactor`, `semiInfPeriod`,
  `StringSemiInfEquiv`, `ovSemiInf`) and Lemma 8 (`overlap_rotation_lemma_nat`,
  `overlap_rotation_lemma`).
- `Papers/arxiv_2601_15814/CyclePeriodicity.lean`: Lemmas 3, 4, 5, and 6 characterizing minimal
  factors, periods, cyclic-rotation equivalence, cycle merging, and pairwise inequivalence modulo
  reverse complement for optimal cycle covers.
- `Papers/arxiv_2601_15814/CriticalRotation.lean`: Lemma 9 (`extract_critical_rotation`) and
  validity/inequivalence of the extracted critical-rotation instance `A = {x_C}`
  (`isValidInstance_criticalSet`).
- `Papers/arxiv_2601_15814/MergeInvariants.lean`: candidate pair sets `mgreedyPairs` and
  `greedyPairs`, validity and length-conservation invariants across merge/close steps, and overlap
  identities for `mergePair` and `mergeList`.
- `Papers/arxiv_2601_15814/CycleSurgery.lean`: closing-edge minimality (`HasMinClosingOverlap`)
  and cycle-cover surgery preserving optimality and closing-edge minimality across `MGREEDY-RC`
  steps.
- `Papers/arxiv_2601_15814/MGreedy.lean`: Algorithm 1 (`IsMGreedyRun`, `mgreedyRCSet`,
  `mgreedyRC`), Lemma 1 (`mgreedy_creates_optimal_cycle_cover`), and validity/total-length
  properties of the merged cycle set `T`.
- `Papers/arxiv_2601_15814/GreedyRC.lean`: Algorithm 2 (`IsGreedyRun`, `greedyRC`), Lemma 2
  (`greedy_half_compression_nat`, `greedy_half_compression`, `isCompressionApprox_greedyRC`), and
  Algorithm 3 (`IsTGreedyRun`, `tgreedyRC`).
- `Papers/arxiv_2601_15814/Analysis.lean`: Lemmas 10–13, Theorem 1 (`framework_approx_ratio`,
  `framework_approx_ratio_of_runs`, `framework_tgreedy_approx_ratio`), Theorem 2
  (`mgreedy_approx_375_nat`, `mgreedy_approx_375`, `isLengthApprox_mgreedyRC`), Theorem 3
  (`tgreedy_approx_2875_nat`, `tgreedy_approx_2875`, `isLengthApprox_tgreedyRC`), and an
  unconditional intended-domain DNA witness (`dnaWitnessInstance`, `dna_instance_witness`).

## Formalization Scope and Generality

While Section 2 of the paper introduces the quaternary DNA alphabet `Σ = {a, t, g, c}` with
Watson–Crick complement (`DnaBase`, `DnaBase.comp`), every algorithm and theorem in this
formalization is proved uniformly for any alphabet `α : Type*` with `[DecidableEq α]` and any
involutive complement map `comp : α → α` (`Function.Involutive comp`), specializing directly to
`(DnaBase, DnaBase.comp)` via `DnaBase.comp_involutive` (demonstrated unconditionally in
`dna_instance_witness` on the 3-read DNA instance `{aag, agc, tgg}`).

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`main.tex:152-157`) | `IsSuperstringRC`, `optLen`, `IsValidInstance` | Arbitrary finite input set `S` of strings over `α` with complement map `comp`; `IsValidInstance` captures standing assumptions (nonempty, `S ∪ S̄^R` substring-free, no distinct RC pair in `S`). | `IsSuperstringRC comp S w` holds iff each `s ∈ S` has `s <:+: w` or `rc comp s <:+: w`; `optLen comp S` is the minimum superstring length. | `DnaBase`, `rc`, `rcSet`, `IsSubstringFree` on `List α` / `Finset (List α)`. | Canonical list/finset carriers; non-vacuously inhabited on `dnaWitnessInstance`. | `GENERALIZES` |
| Definition 2 (`main.tex:163-170`) | `totalLen`, `lengthRatio`, `compressionRatio`, `IsLengthApprox`, `IsCompressionApprox` | Algorithm `alg : Finset (List α) → List α`, valid instances `S`, ratio `ρ : ℝ` / `δ : ℝ`. | Exact length ratio `|w| / OPT(S)` and compression ratio `(‖S‖ - |w|) / (‖S‖ - OPT(S))`; division-free approximation predicates `|alg S| ≤ ρ * OPT(S)` and `δ * (‖S‖ - OPT(S)) ≤ ‖S‖ - |alg S|`. | `totalLen`, `optLen`, `IsSuperstringRC`, `IsValidInstance`. | Guarded against division by zero when `‖S‖ = OPT(S)` or `OPT(S) = 0`; exact match with inequalities in Section 3. | `FAITHFUL` |
| Equation (1) (`main.tex:221-223`, `eq: w <= n`) | `optCycleCoverWeight_le_optLen` | Involutive `comp`, valid instance `S`. | `optCycleCoverWeight comp S ≤ optLen comp S`. | `IsCycleCover`, `coverWeight`, `optCycleCoverWeight`, `optLen`. | Exact 1:1 statement; proved from optimal superstring merge-list representation. | `GENERALIZES` |
| Algorithm 1 (`main.tex:226-251`, `alg:MGREEDY-RC`) | `IsMGreedyRun`, `mgreedyRCSet`, `mgreedyRC`, `isMGreedyRun_mgreedyRCSet` | Involutive `comp`, valid instance `S`. | Inductive relational semantics `IsMGreedyRun` capturing every max-overlap tie-breaking execution, plus concrete deterministic `mgreedyRCSet` / `mgreedyRC` proved sound (`isMGreedyRun_mgreedyRCSet`). | `mgreedyPairs`, `ov`, `mergePair`, `rcClass`, `concat_toList_spec`. | Matches `P`, `x = y` close branch, `x ≠ y` merge branch, and final concatenation of `T`. | `GENERALIZES` |
| Algorithm 2 (`main.tex:253-267`, `alg:GREEDY-RC`) | `IsGreedyRun`, `greedyRC`, `isGreedyRun_greedyRC` | Involutive `comp`, valid instance `S`. | Inductive relational semantics `IsGreedyRun` capturing every max-overlap tie-breaking execution while `|S| > 1`, plus concrete `greedyRC` proved sound (`isGreedyRun_greedyRC`). | `greedyPairs`, `ov`, `mergePair`, `rcClass`. | Exact match to `while |S| > 1` loop and single-element return; also handles `S = ∅`. | `GENERALIZES` |
| Algorithm 3 (`main.tex:269-278`, `alg:TGREEDY-RC`) | `IsTGreedyRun`, `tgreedyRC`, `isTGreedyRun_tgreedyRC` | Involutive `comp`, valid instance `S`. | Two-stage composition: compute `T` via `MGREEDY-RC` on `S`, then run `GREEDY-RC` on `T`. | `IsMGreedyRun`, `IsGreedyRun`, `mgreedyRCSet`, `greedyRC`. | Exact 1:1 relational and concrete composition; proved valid on `dnaWitnessInstance`. | `GENERALIZES` |
| Lemma 1 (`main.tex:291-293`) | `mgreedy_creates_optimal_cycle_cover` | Involutive `comp`, valid instance `S`, any `IsMGreedyRun comp S T`. | Produces an optimal cycle cover `C` (`IsOptimalCycleCover comp S C`) with `T = (C.map cycleMerge).toFinset` and minimum closing-edge overlap on every cycle (`HasMinClosingOverlap`). | `IsMGreedyRun`, `IsOptimalCycleCover`, `cycleMerge`, `HasMinClosingOverlap`. | Captures both optimality and the closing-edge minimality used in Lemma 11; proved unconditionally via cycle-cover surgery. | `GENERALIZES` |
| Lemma 2 (`main.tex:297-299`, `lm:GREEDY-RC 0.5 compression`) | `greedy_half_compression_nat`, `greedy_half_compression`, `isCompressionApprox_greedyRC` | Involutive `comp`, valid instance `S`, any `IsGreedyRun comp S out`. | `IsSuperstringRC comp S out` and `1/2 * (‖S‖ - OPT(S)) ≤ ‖S‖ - |out|` (and exact `ℕ` form `‖S‖ - OPT(S) ≤ 2 * (‖S‖ - |out|)`). | `IsGreedyRun`, `IsCompressionApprox`, `greedyRC`, `totalLen`, `optLen`. | Proved unconditionally for arbitrary tie-breaking via reverse-complement path surgery and Monge inequalities. | `GENERALIZES` |
| Lemma 3 (`main.tex:316-325`) | `optimalCycle_factor_and_period` | Valid instance `S`, optimal cycle cover `C`, cycle `c ∈ C`. | `factor (cycleMerge c) = cycleFactor c`, `factor (cycleClosedMerge c) = cycleFactor c`, `period (cycleMerge c) = cycleWeight c`, `cycleClosedMerge c = factor (cycleMerge c) ++ c.head`, and `IsPrimitive (cycleFactor c)`. | `IsOptimalCycleCover`, `cycleMerge`, `cycleClosedMerge`, `cycleFactor`, `factor`, `period`, `IsPrimitive`. | All three equations of `main.tex:319-323` plus primitivity proved unconditionally. | `GENERALIZES` |
| Lemma 4 (`main.tex:327-336`, `lm:rotation of cycle are equivalent`) | `cycleMerge_rotate_equiv` | Valid instance `S`, optimal cycle cover `C`, cycle `c ∈ C`, arbitrary rotation `k : ℕ`. | `StringsEquiv (cycleMerge c) (cycleMerge (c.rotate k))`. | `StringsEquiv`, `cycleMerge`, `List.rotate`. | Exact 1:1 statement for every cyclic rotation of a cycle in `CYC(G_S)`. | `GENERALIZES` |
| Lemma 5 (`main.tex:338-346`, `lm:equivalent cycle mergable`) | `equivalent_cycles_merge_le`, `equivalent_cycles_merge_eq` | Valid instance `S`, two nonempty nodup vertex-disjoint cycles `c, d` in `G_S` with `StringsEquiv (cycleMerge c) (cycleMerge d)`. | `equivalent_cycles_merge_le` yields a merged cycle `e` on `c ++ d` with `cycleWeight e ≤ period (cycleMerge c) ≤ cycleWeight c`; `equivalent_cycles_merge_eq` yields exact `cycleWeight e = cycleWeight c` whenever `c` has minimum weight on its vertices (including every cycle in `CYC(G_S)`). | `StringsEquiv`, `cycleMerge`, `cycleWeight`, `List.Perm`. | Both the stronger `≤` bound (sufficient for Lemma 6 without extra hypotheses) and exact `=` on minimal cycles are proved. | `GENERALIZES` |
| Lemma 6 (`main.tex:350-361`, `lm:cycles are inequivalent`) | `optimalCycleCover_cycles_inequiv` | Involutive `comp`, valid instance `S`, optimal cycle cover `C`, distinct indices `i ≠ j < C.length`. | All four pairs `(e, f)`, `(e, f̄^R)`, `(ē^R, f)`, `(ē^R, f̄^R)` are inequivalent (`¬ StringsEquiv`), where `e = cycleMerge C[i]`, `f = cycleMerge C[j]`. | `IsOptimalCycleCover`, `StringsEquiv`, `rc`, `cycleMerge`. | All four inequivalence conclusions from `main.tex:356-360` proved directly. | `GENERALIZES` |
| Lemma 7 (`main.tex:365-367`, `lm:overlap weak lemma`) | `ov_lt_period_add_period`, `ov_le_period_add_period` | Nonempty finite strings `x, y` with `¬ StringsEquiv x y`. | `ov x y < period x + period y` and `ov x y ≤ period x + period y`. | `ov`, `period`, `StringsEquiv`, `fine_wilf`. | Nonempty guard avoids vacuous `period [] = 0`; proved via strong Fine–Wilf lemma. | `GENERALIZES` |
| Lemma 8 (`main.tex:372-377`, `lm:overlap rotation lemma`) | `overlap_rotation_lemma_nat`, `overlap_rotation_lemma` | Periodic semi-infinite string `σ : ℕ → α` (`IsPeriodicSemiInf σ`). | Exists `k < semiInfPeriod σ hσ` such that for every nonempty finite `s` inequivalent to `σ`, `ovSemiInf s (rotateSemiInf σ k) ≤ period s + (1/2) * semiInfPeriod σ hσ` (and `ℕ` form `2 * ov ≤ 2 * period s + semiInfPeriod`). | `IsPeriodicSemiInf`, `rotateSemiInf`, `ovSemiInf`, `semiInfPeriod`, `StringSemiInfEquiv`. | Full Breslauer–Jiang–Jiang (1997) overlap rotation lemma proved unconditionally from scratch. | `GENERALIZES` |
| Lemma 9 (`main.tex:382-392`, `lm:extract critical rotation from cycle`) | `extract_critical_rotation` | Valid instance `S`, optimal cycle cover `C`, cycle `c ∈ C`. | Exists nonempty `x_C` and `j < c.length` with `period x_C = w(c)`, (1) `cycleMerge (c.rotate (j + 1)) <:+ x_C`, (2) `x_C <:+: cycleClosedMerge (c.rotate j)`, (3) `StringsEquiv x_C (cycleMerge (c.rotate (j + 1)))`, and (4) `2 * ov s x_C ≤ 2 * period s + w(c)` for every nonempty `s` inequivalent to `x_C`. | `cycleMerge`, `cycleClosedMerge`, `StringsEquiv`, `ov`, `period`, `cycleWeight`. | All four properties (1)–(4) match `main.tex:384-391` 1:1; paired with `isValidInstance_criticalSet`. | `GENERALIZES` |
| Lemma 10 (`main.tex:403-405`, `lm:OPT(T) <= 2OPT(S)`) | `optLen_T_le_add_coverWeight`, `optLen_T_le_two_optLen`, `optLen_T_le_of_isMGreedyRun` | Involutive `comp`, valid instance `S`, cycle cover / optimal cycle cover `C` / `MGREEDY-RC` run `T`. | `optLen comp T ≤ optLen comp S + w(CYC(G_S)) ≤ 2 * optLen comp S`. | `optLen`, `coverWeight`, `optCycleCoverWeight`, `IsMGreedyRun`. | Exact two-step inequality from `main.tex:404`; proved via shared cycle-expansion replacement lemma. | `GENERALIZES` |
| Theorem 1 (`main.tex:110-113` & `425-448`, `thm:framework MGREEDY-RC to GREEDY-RC`) | `framework_approx_ratio`, `framework_approx_ratio_of_runs`, `framework_tgreedy_approx_ratio` | Involutive `comp`, `δ ∈ [0, 1]`, `MGREEDY-RC` `(2 + α)`-length-approximate, compression algorithm `alg` achieving compression ratio `δ`. | `S ↦ alg (mgreedyRCSet comp S)` is `(2 + (1 - δ) * α)`-length-approximate; specialization `δ = 1/2` gives `IsLengthApprox comp (tgreedyRC comp) (2 + α / 2)`. | `IsLengthApprox`, `IsCompressionApprox`, `mgreedyRC`, `mgreedyRCSet`, `tgreedyRC`. | Exact 1:1 match to both sentences of Theorem 1 (`main.tex:110-113`), plus run-level form for arbitrary tie-breaking. | `GENERALIZES` |
| Lemma 11 (`main.tex:456-458`, `lm:\|\|T\|\| <= \|\|A\|\|`) | `totalLen_T_le_totalLen_A` | Involutive `comp`, valid instance `S`, optimal cycle cover `C` with `HasMinClosingOverlap`, critical-rotation family `(xOf, jOf)`. | `totalLen T ≤ totalLen A`, where `T = (C.map cycleMerge).toFinset` and `A = Finset.univ.image xOf`. | `totalLen`, `HasMinClosingOverlap`, `cycleMerge`, `cycleClosedMerge`. | Exact 1:1 statement; accounts for closing-edge minimality from `MGREEDY-RC`. | `GENERALIZES` |
| Lemma 12 (`main.tex:512-514`, `lm:OPT(A) upperbound`) | `optLen_A_le` | Involutive `comp`, valid instance `S`, cycle cover `C`, critical-rotation family `(xOf, jOf)` with `xOf i <:+: y_C`. | `optLen comp A ≤ optLen comp S + coverWeight C`. | `optLen`, `coverWeight`, `cycleClosedMerge`. | Exact 1:1 statement via shared cycle-expansion replacement lemma. | `GENERALIZES` |
| Lemma 13 (`main.tex:541-543`, `lm:OV(A) upperbound`) | `pathOverlap_A_le_seven_fourths_coverWeight`, `ovA_le_seven_fourths_coverWeight`, `ovA_le_seven_fourths_coverWeight_real` | Involutive `comp`, valid instance `S`, optimal cycle cover `C`, critical-rotation family `(xOf, jOf)` satisfying Lemma 9. | `4 * (‖A‖ - OPT(A)) ≤ 7 * w(CYC(G_S))`, i.e., `OV(A) ≤ (7 / 4) * w(CYC(G_S)) = 1.75 * w(CYC(G_S))`. | `pathOverlap`, `totalLen`, `optLen`, `coverWeight`, `IsOrientedSelection`. | Handles both non-palindromic and palindromic (`x_C = x̄_C^R`) critical strings via reverse-complement pairing. | `GENERALIZES` |
| Theorem 2 (`main.tex:120-122` & `449-600`, `thm:MGREEDY-RC 3.75-approx`) | `mgreedy_approx_375_nat`, `mgreedy_approx_375`, `isLengthApprox_mgreedyRC` | Involutive `comp`, valid instance `S` (and any `IsMGreedyRun comp S T`). | `MGREEDY-RC` is a `3.75`-approximate (`15 / 4`) algorithm for SCS-RC: `4 * ‖T‖ ≤ 15 * OPT(S)` and `IsLengthApprox comp (mgreedyRC comp) (15 / 4)`. | `IsMGreedyRun`, `mgreedyRC`, `IsLengthApprox`, `totalLen`, `optLen`. | Exact 1:1 statement; jointly witnessed non-vacuously on `dnaWitnessInstance` (`dna_instance_witness`). | `GENERALIZES` |
| Theorem 3 (`main.tex:126-128`, `thm:TGREEDY-RC 2.875 approx`) | `tgreedy_approx_2875_nat`, `tgreedy_approx_2875`, `isLengthApprox_tgreedyRC` | Involutive `comp`, valid instance `S` (and any `IsTGreedyRun comp S out`). | `TGREEDY-RC` is a `2.875`-approximate (`23 / 8`) algorithm for SCS-RC: `8 * |out| ≤ 23 * OPT(S)` and `IsLengthApprox comp (tgreedyRC comp) (23 / 8)`. | `IsTGreedyRun`, `tgreedyRC`, `IsLengthApprox`, `optLen`. | Exact 1:1 statement combining Theorem 1 and Theorem 2; jointly witnessed non-vacuously on `dnaWitnessInstance` (`dna_instance_witness`). | `GENERALIZES` |
