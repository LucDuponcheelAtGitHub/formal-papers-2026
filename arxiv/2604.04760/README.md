# Optimal Lower Bounds for Symmetric Modular Circuits (`arXiv:2604.04760`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Benedikt Pago's paper *"Optimal Lower Bounds for Symmetric
Modular Circuits"* (`arXiv:2604.04760`).

## Source & Attribution

- **Title**: *Optimal Lower Bounds for Symmetric Modular Circuits*
- **Author(s)**: Benedikt Pago
- **Copyright**: Copyright © 2026 Benedikt Pago (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04760 (`arXiv:2604.04760`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All group-theoretic prerequisites (Blass–Gurevich–Shelah unique minimal supports, Bochert's
primitive index bound, wreath-product imprimitive bounds, and Dixon–Mortimer Theorem 5.2B) and all
number-theoretic prerequisites (Laugier–Saikia prime-power binomial periodicity and minimality) are
proved directly and unconditionally from `Mathlib` under standard Lean axioms.

## Main Results

All declarations live in `namespace Papers.arxiv_2604_04760` and are re-exported by
[Papers/arxiv_2604_04760.lean](Papers/arxiv_2604_04760/).

1. **Fully symmetric circuits (`thm:main1`)** — `Papers.arxiv_2604_04760.thm_main1`:
   For every modulus `m ≥ 6` with `r ≥ 2` distinct prime divisors, there exist constants `c₁, c₂ > 0`
   (depending only on `m`) such that:
   - for every `n > 8`, every `Sym_n`-symmetric `MOD_m`-circuit (of arbitrary depth, not assumed
     rigid) computing `AND_n` has size at least `2^(c₁ * n^(1/r) * log n)`;
   - for every `n ≥ 2`, there exists a `Sym_n`-symmetric depth-2 `MOD_m`-circuit computing `AND_n`
     of size at most `2^(c₂ * n^(1/r) * log n)`.
2. **Nested block-symmetric circuits (`thm:main2`)** — `Papers.arxiv_2604_04760.thm_main2`:
   For every `m ≥ 6` with `r ≥ 2` distinct prime divisors and every nesting height `h ≥ 1`, there
   exist constants `c₁, c₂ > 0` such that for every branching tuple `k : Fin h → ℕ` with
   `∀ j, 8 < k j` (resp. `∀ j, 2 ≤ k j`), letting `n = ∏ j, k j` and `k_max = max_j k j`:
   - every `Aut(T_n^k)`-symmetric `MOD_m`-circuit (of arbitrary depth, not assumed rigid) computing
     `AND_n` has size at least `2^(c₁ * k_max^(1/r) * log k_max)`;
   - there exists an `Aut(T_n^k)`-symmetric depth-`2h` `MOD_m`-circuit computing `AND_n` of size at
     most `2^(c₂ * k_max^(1/r) * log k_max)`.
3. **Optimal balanced block sizes (`cor:optimalNestedSize`)** —
   `Papers.arxiv_2604_04760.cor_optimalNestedSize`:
   For `h ≥ 1`, `n^(1/h) ≤ k_max` with equality iff all `k j` are equal; for balanced trees
   `k = (d, ..., d)` (`n = d^h`, `d > 8`), the optimal `Aut(T_n^k)`-symmetric `MOD_m`-circuit size
   for `AND_n` is `2^{Θ(n^{1/(h * r)} * log n)}`, achieved at depth `2 * h`.
4. **Non-vacuity witnesses** — `Papers.arxiv_2604_04760.witness_main1_nonvacuous` (`m = 6, n = 9`)
   and `Papers.arxiv_2604_04760.witness_main2_nonvacuous` (`m = 6, h = 2, k = (9, 9), n = 81`):
   explicitly inhabit all hypotheses of the headline lower bounds on concrete non-degenerate rigid
   symmetric modular circuits computing `AND_n`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2604_04760/Defs.lean) | Modular circuits (`ModCircuit`), symmetry groups, rigidity, supports, periodicity, symmetric trees (`TreeNode`, `TreeBlock`, `treeAut`), and block periodicity |
| [BinomialPeriod.lean](Papers/arxiv_2604_04760/BinomialPeriod.lean) | Prime-power binomial periodicity, Laugier–Saikia minimality (`thm:binomialPeriod`), `claim:periodOfBinomialCoefficient`, `lem:ANDnotPeriodic`, `lem:nestedBlockPeriodNotAnd` |
| [CircuitSymmetry.lean](Papers/arxiv_2604_04760/CircuitSymmetry.lean) | `lem:symmetricCircuitSemantics`, iterative rigidification (`lem:rigidification`, Appendix A Claims 1–3), and tree block lifts |
| [PermSupport.lean](Papers/arxiv_2604_04760/PermSupport.lean) | Blass–Gurevich–Shelah unique minimal supports and Bochert's primitive permutation group index bound |
| [SmallIndexSubgroups.lean](Papers/arxiv_2604_04760/SmallIndexSubgroups.lean) | Wreath-product imprimitive index bound and Dixon–Mortimer Theorem 5.2B |
| [CircuitSupport.lean](Papers/arxiv_2604_04760/CircuitSupport.lean) | `lem:supportSizes` (1) & (2), `lem:supportsMoveWithPermutation` (`Sym_n` and `Aut(T_n^k)`), and Case-1 boundary counterexamples |
| [PeriodicityEngine.lean](Papers/arxiv_2604_04760/PeriodicityEngine.lean) | Unified support-periodicity induction engine and repaired `claim:sizeOfGroupedSets` via canonical stabiliser orbits |
| [LowerBound.lean](Papers/arxiv_2604_04760/LowerBound.lean) | Sections 3 & 4 periodicity and size lower bounds (`lem:inductionPeriodLength`, `cor:upperboundPeriodLength`, `thm:mainSupportLowerBound`, `cor:sizeLowerBound`, nested counterparts) and Case-1 counterexamples |
| [UpperBound.lean](Papers/arxiv_2604_04760/UpperBound.lean) | Section 5 `ℤ_{pq}`-expressions, `lem:fromExpressionsToCircuits`, `lem:symmetricCircuitsForZpqExpressions`, `thm:upperbound1` |
| [NestedUpperBound.lean](Papers/arxiv_2604_04760/NestedUpperBound.lean) | Recursive blockwise depth-`2h` `Aut(T_n^k)`-symmetric construction (`thm:upperbound2`) |
| [Main.lean](Papers/arxiv_2604_04760/Main.lean) | Elementary binomial asymptotic bridge, `thm_main1`, `thm_main2`, `cor_optimalNestedSize`, and joint non-vacuity witnesses |

## Statement Coverage

| Source item (`arxiv_version.tex`) | Lean declaration(s) in `Papers.arxiv_2604_04760` |
| :--- | :--- |
| `thm:main1` (`:248`) | `thm_main1` |
| `thm:main2` (`:271`) | `thm_main2` |
| `cor:optimalNestedSize` (`:284`) | `cor_optimalNestedSize` |
| `lem:symmetricCircuitSemantics` (`:434`) | `symmetricCircuitSemantics` |
| `def:support` (`:448`) | `IsSupport`, `HasSmallSupport`, `IsUniqueMinSupport`, `minSupport`, `gateSupport`, `maxSup`, `gateBlockStab`, `gateBlockSupport`, `maxSupBlock` |
| `lem:supportSizes` (`:458`) | `supportSizes_sym`, `supportSizes_nested` (plus counterexamples `lem_supportSizes_sym_le_counterexample`, `lem_supportSizes_nested_le_counterexample`) |
| `lem:supportsMoveWithPermutation` (`:481`) | `supportsMoveWithPermutation_sym`, `supportsMoveWithPermutation_nested` |
| `thm:binomialPeriod` (`:513`) | `binomialPeriod_minimal`, `choose_add_periodBound_modEq` |
| `lem:ANDnotPeriodic` (`:523`) | `andFun_not_periodic` |
| `thm:mainSupportLowerBound` (`:542`) | `mainSupportLowerBound`, `mainSupportLowerBound_nat` (plus counterexample `thm_mainSupportLowerBound_n1_counterexample`) |
| `cor:sizeLowerBound` (`:550`) | `cor_sizeLowerBound` |
| `lem:inductionPeriodLength` (`:580`) | `inductionPeriodLength` |
| `cor:upperboundPeriodLength` (`:593`) | `upperboundPeriodLength` |
| `claim:Ogamma` (`:652`) | `abstract_evalGate_eq_of_hammingWeight_eq`, `abstract_periodicity_induction` |
| `claim:sizeOfGroupedSets` (`:689`) | `abstract_orbit_grouped_card` (plus counterexample `claim_sizeOfGroupedSets_fixedRep_counterexample`) |
| `claim:periodOfBinomialCoefficient` (`:746`) | `choose_prod_period` |
| `thm:mainSupportLowerBoundNested` (`:811`) | `mainSupportLowerBoundNested`, `mainSupportLowerBoundNested_nat` |
| `cor:sizeLowerBoundNested` (`:819`) | `cor_sizeLowerBoundNested`, `cor_sizeLowerBoundNested_of_block` |
| `def:nestedBlockPeriod` (`:845`) | `IsBlockConstant`, `blockWeight`, `IsBlockPeriodic`, `IsPartialBlockPeriodic` |
| `lem:nestedBlockPeriodNotAnd` (`:862`) | `nestedBlockPeriod_not_andFun` |
| `lem:inductionPeriodLengthNested` (`:900`) | `inductionPeriodLengthNested` |
| `cor:upperboundPeriodLengthNested` (`:912`) | `upperboundPeriodLengthNested` |
| `thm:upperbound1` (`:977`) | `upperbound1`, `upperbound1_explicit` |
| `lem:fromExpressionsToCircuits` (`:1000`) | `fromExpressionsToCircuits` |
| `lem:symmetricCircuitsForZpqExpressions` (`:1007`) | `symmetricCircuitsForZpqExpressions` |
| `thm:upperbound2` (`:1049`) | `upperbound2` |
| `lem:rigidification` (`:1167`) & Appendix A Claims 1–3 | `rigidification`, `rigidification_claim_children_bij`, `quotStep_evalGate`, `quotStep_isSymmetric` |

## Formalization Notes

Three minor boundary/formulation refinements were needed to make the intermediate statements
formally exact while preserving all downstream proofs and main theorems of `arXiv:2604.04760`:

1. **Strict inequality in `lem:supportSizes` (`arxiv_version.tex:460, 462`, `arXiv:2604.04760`):**
   The text writes `maxOrb(C) ≤ C(n, k)` (respectively `maxOrb_{Stab(B)}(C) ≤ C(|B|, k)`). At
   `k = 1`, every circuit on `n > 8` inputs has input gates whose orbit has size `n = C(n, 1)` and
   minimal support size `1` (not `< 1`). The compiling witnesses
   `Papers.arxiv_2604_04760.lem_supportSizes_sym_le_counterexample` and
   `Papers.arxiv_2604_04760.lem_supportSizes_nested_le_counterexample` record this `k = 1`
   boundary case. Tightening the hypothesis to strict `<` (`maxOrb < C(n, k)`) matches Dixon–Mortimer
   Theorem 5.2B (`index < C(n, k)`) and yields `supportSizes_sym` and `supportSizes_nested` with all
   downstream size lower bounds unchanged.
2. **Orbit-invariant pattern grouping in `claim:sizeOfGroupedSets` (`arxiv_version.tex:688-727`,
   `arXiv:2604.04760`):**
   In the proof of `lem:inductionPeriodLength`, grouping gates `h ∈ O` by evaluating `β` along a
   fixed linear ordering of each support `supp(h)` can break `Sym([n] \ supp(g))`-invariance when
   `Stab_K(h*)` permutes `supp(h*) \ supp(g)` non-trivially. As witnessed by
   `Papers.arxiv_2604_04760.claim_sizeOfGroupedSets_fixedRep_counterexample` (on `n = 4`,
   `S_g = ∅`, unordered pairs ordered by `i < j`, pattern `γ = (false, true)`, and weight-2 inputs),
   the fixed-ordering count takes values `0`, `2`, and `4`, so `2` is not a multiple of
   `C(2, 1) * C(2, 1) = 4`. Grouping instead by `Stab_{K_g}(h*)`-orbits of patterns on
   `supp(h*) \ supp(g) → Bool` restores exact `K_g`-invariance and gives the exact formula
   `|O_{w, [γ]}| = C(W₁(w), k₁) * C(W₀(w), k₀) * λ` proved in
   `Papers.arxiv_2604_04760.abstract_orbit_grouped_card`, with every gate in the same class still
   evaluating identically.
3. **Small-`n` guard in `thm:mainSupportLowerBound` (`arxiv_version.tex:545`, `arXiv:2604.04760`):**
   At `n = 1` (where `Sym_1` is trivial), the trivial single-input circuit `C_1` is rigid and
   `Sym_1`-symmetric, computes `AND_1`, and has `maxSup(C_1) = 0 < (1 / m)^(1 / r)` for every
   `m > 3`, as recorded in `Papers.arxiv_2604_04760.thm_mainSupportLowerBound_n1_counterexample`.
   Adding the standing hypothesis `n ≥ 3` (respectively `|B| ≥ 3`, matching the threshold needed for
   unique minimal supports of input gates) makes `mainSupportLowerBound` and
   `mainSupportLowerBoundNested` hold unconditionally, with `cor:sizeLowerBound`, `thm:main1`,
   `thm:main2`, and `cor:optimalNestedSize` unaffected (since they assume `n > 8`, resp. `k_i > 8`).
