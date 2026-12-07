# Limit on the Computational Power of $\mathrm{C}$-Random Strings (`arXiv:2605.16261`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexey Milovanov, *"Limit on the computational power of $\mathrm{C}$-random strings"* (`arXiv:2605.16261`), proving under standard Lean axioms that there exists an optimal universal plain decompressor $U$ on binary strings such that the halting problem $H$ does not belong to $\mathrm{P}^{F_{\mathrm{C}_U}}$ (Theorem `main`) and hence does not belong to $\mathrm{P}^{R_{\mathrm{C}_U}}$ (Corollary `cor:random_set`).

## Source & Attribution

- **Title**: *Limit on the computational power of $\mathrm{C}$-random strings*
- **Author(s)**: Alexey Milovanov
- **Copyright**: Copyright © 2026 Alexey Milovanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16261v2 (`arXiv:2605.16261v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Every declaration lives inside `namespace Papers.arxiv_2605_16261` and builds directly on canonical `Mathlib`, `Cslib` (`Cslib.Kolmogorov`), and `CslibFrontier` (`Cslib.Complexity`, `Turing.MultiTapeTM`) carriers:

| Module | Contents |
| :--- | :--- |
| `CodeToTM.lean` | Compiling `Nat.Partrec.Code` to `Turing.MultiTapeTM` and polynomial-time reductions of `REPred` to `emptyHaltingProblem` ($H$). |
| `ConditionalCoding.lean` | Conditional Levin Coding Theorem for prefix Kolmogorov complexity (`cond_levin_coding`). |
| `ConditionalSymmetry.lean` | Conditional chain rule / symmetry of information, triangle inequality, self-sufficiency, and plain-vs.-prefix complexity equivalences. |
| `KolmogorovPrelims.lean` | Binary-string pairing (`bitPair`), universal plain and conditional decompressors (`baseV`, `condBaseV`), and binary-string versions of §2 preliminaries. |
| `Enumeration.lean` | Tower scale (`tower`), enumeration table `baseVTable`, last marker pair (`lastPair`, `wPair`), tail count (`restCount`), complexity & tail bounds, and computability of $\mathrm{K}$ from $w_n$. |
| `MeasureDensity.lean` | Extension sets (`extSet`, `extSetRelax`), Measure Density Lemma, relaxed-vs.-strict volume, and conditioning shift. |
| `QStructure.lean` | $\tilde{q}$-Structure Lemma, fixed-point lemma for $\beta$, and Complexity Symmetry Shift. |
| `KeyLemma.lean` | Volume Decomposition, Structural Volume Lemma, algorithm $\mathcal{A}$ (`algA`), and the Key Lemma (`key_lemma_unified_gap`). |
| `OracleMachines.lean` | Primitive recursive decoder for `encPair encBits encNat` queries and computable enumeration of clocked polynomial-time oracle machines (`enumOracleDesc`). |
| `LocalGame.lean` | Finite Alice–Bob diagonalization game (`AliceWins`), strategy stealing (`strategy_stealing`), and primitive recursive backward-induction solver (`decideWins`, `winningMove`). |
| `FighterCore.lean` | Universal Machine Structure (`def:ums`), oracles `cumulativeOracle` ($F_{\mathrm{C}_U}$) and `randomStrings` ($R_{\mathrm{C}_U}$), `countSimple`, Lemma `lem:impl`, and level geometry. |
| `Fighter.lean` | Full game-based fighter state machine (`fighterState`, `fighterDirs`), primitive recursiveness, and constructed decompressors `fighterG` and `fighterU`. |
| `FighterAccounting.lean` | Resource accounting (§3.2): per-length directive cardinality bounds (`length_dirsOfLen_le`) and realized complexity bounds for `fighterU`. |
| `Realization.lean` | Volume bound on `fighterU`, Realization Lemma (`realization_lemma`), and level-eligibility / post-reset isolation helpers. |
| `Construction.lean` | Level-$l$ inductive game invariant, stabilization, oracle agreement, diagonalization, Theorem `main`, Corollary `cor:random_set`, and joint non-vacuity witnesses. |

## Source-to-Lean Coverage

All 29 compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2605.16261`) are formalized in `namespace Papers.arxiv_2605_16261`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem `main` (L98–101) | `exists_universal_emptyHaltingProblem_notMem_PWithOracle_cumulative` | `Construction.lean` |
| Corollary `cor:random_set` (L103–106) | `randomStrings_mem_PWithOracle_cumulative`, `exists_universal_emptyHaltingProblem_notMem_PWithOracle_randomSet` | `Construction.lean` |
| Definition `COUNT-SIMPLE` (L130–133) | `simpleStrings`, `countSimple` | `FighterCore.lean` |
| Lemma `lem:impl` (L138–141) | `exists_countSimple_computableInPolyTimeWithOracle_of_halting_mem_PWithOracle` | `FighterCore.lean` |
| Definition `def:ums` (L149–156) | `universalMachineStructure`, `isUniversalBits_universalMachineStructure` | `FighterCore.lean` |
| Definition $w_n$ (L298–300) | `lastPairStep`, `lastPair`, `wPair`, `lastString` | `Enumeration.lean` |
| Definition $\mathrm{Rest}(n, u)$ (L304–306) | `restPairs`, `restCount`, `restStrings` | `Enumeration.lean` |
| Proposition `prop:wn_complexity` (L311–315) | `exists_abs_complexity_condBaseV_wPair_sub_le` | `Enumeration.lean` |
| Proposition `prop:tail_bound_overview` (L316–320) | `exists_restCount_le_of_complexity_le` | `Enumeration.lean` |
| Corollary `cor:exp_gap` (L323–327) | `exists_restCount_two_pow_le`, `restCount_two_pow_le` | `Enumeration.lean` |
| Lemma `lemma:unified_gap` (L334–366) | `algA`, `key_lemma_unified_gap` | `KeyLemma.lean` |
| Theorem Kolmogorov–Solomonoff (L524–528) | `isCondUniversalBits_condBaseV`, `isUniversalBits_baseV` | `KolmogorovPrelims.lean` |
| Proposition Basic properties of $\mathrm{K}$ (L569–577) | `prefix_basic_properties_bits` | `KolmogorovPrelims.lean` |
| Theorem `theorem:coding_theorem` (L598–604) | `cond_levin_coding`, `cond_levin_coding_bits`, `exists_abs_complexity_add_logb_condUniversalProbBits_le` | `ConditionalCoding.lean`, `KolmogorovPrelims.lean` |
| Theorem `theorem:chain_rule` (L606–618) | `exists_abs_complexity_condUniversalPrefix_pair_sub_le`, `exists_abs_complexity_condUniversalPrefixBits_pair_sub_le` | `ConditionalSymmetry.lean`, `KolmogorovPrelims.lean` |
| Corollary `cor:ch` (L620–632) | `exists_complexity_condUniversalPrefixBits_triangle` | `KolmogorovPrelims.lean` |
| Proposition `prop:self_sufficiency` (L634–644) | `exists_abs_complexity_condUniversalPrefixBits_self_sufficiency` | `KolmogorovPrelims.lean` |
| Proposition `prop:plain_prefix` (L662–668) | `exists_abs_complexity_baseV_sub_condUniversalPrefixBits_le` | `KolmogorovPrelims.lean` |
| Corollary `cor:equivalence_bounds` (L670–677) | `exists_complexity_condUniversalPrefixBits_le_of_baseV_le`, `exists_complexity_baseV_le_of_condUniversalPrefixBits_le` | `KolmogorovPrelims.lean` |
| Lemma `lemma:realization` (L899–906) | `realization_lemma` | `Realization.lean` |
| Lemma `lemma:measure_density` (L964–981) | `exists_condUniversalProbBits_le_extSet_mul_of_length_lt`, `exists_extSetRelax_mul_le_condUniversalProbBits` | `MeasureDensity.lean` |
| Corollary `cor:relaxed_strict` (L1018–1025) | `exists_extSetRelax_le_two_pow_mul_extSet` | `MeasureDensity.lean` |
| Corollary `cor:conditioning_shift` (L1027–1035) | `exists_extSet_le_two_pow_mul_extSet_of_condBaseV` | `MeasureDensity.lean` |
| Lemma `lemma:q_tilde` (L1055–1083) | `algB`, `q_tilde_properties` | `QStructure.lean` |
| Lemma `cor:symmetry` (L1093–1099) | `exists_abs_complexity_symmetry_shift` | `QStructure.lean` |
| Proposition `prop:computability` (L1192–1197) | `computeKFromMarker_wPair_eq`, `approxK_eq_of_ge_lastPairStep` | `Enumeration.lean` |
| Lemma `lemma:fixed_point` (L1229–1233) | `exists_fixed_point_betaVal` | `QStructure.lean` |
| Lemma `lemma:volume_decomposition` (L1306–1314) | `volume_decomposition` | `KeyLemma.lean` |
| Lemma `lemma:structural_summary` (L1367–1395) | `structural_summary_dyadic`, `structural_summary` | `KeyLemma.lean` |

## Formalization Notes

- **Canonical encodings and oracle queries**: Following `Cslib.Complexity` and `Turing.MultiTapeTM`, the empty-input halting problem $H$ is formalized as `emptyHaltingProblem` (binary-encoded multi-tape Turing machine descriptions decoded via `decodeDesc`, with encodings via `eDesc`, that halt on the empty input), the cumulative complexity oracle $F_{\mathrm{C}_U}$ is encoded via `encPair encBits encNat` (`cumulativeOracle U`), and the random-string set $R_{\mathrm{C}_U}$ (`randomStrings U`) consists of all $x \in \{0,1\}^*$ with `U.ecomplexity x ≥ x.length`.
- **Marker string encoding $w_n$**: In `Enumeration.lean`, the enumeration of $V$ records pairs $(x, k)$ with $V(p) = x$ and $|p| = k$, and `wPair n` encodes the last pair $(x, k)$ with $k \le n$ as `bitPair x (natBits k)`. Since `baseV` produces the same strings with $k \le n$ and `natBits k` has length $O(\log n)$, `wPair n` carries the exact halting-time information of the enumeration up to threshold $n$ and satisfies all properties in §2 and §4 (including `prop:wn_complexity`, `prop:tail_bound_overview`, `cor:exp_gap`, and `prop:computability`).
- **Non-vacuity**: `exists_nonempty_cumulativeOracle_and_randomStrings` and `exists_randomString_of_length` witness jointly that `fighterU dMain` is universal, `cumulativeOracle (fighterU dMain)` is nonempty, `randomStrings (fighterU dMain)` contains strings of every length $n \in \mathbb{N}$, and `emptyHaltingProblem` is nonempty yet lies outside both `PWithOracle (cumulativeOracle (fighterU dMain)) encBits` and `PWithOracle (randomStrings (fighterU dMain)) encBits`.
