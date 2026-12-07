# Formalization of `arXiv:2603.25337v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Satoshi Matsuoka, *On Representability of Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type System* (`arXiv:2603.25337v1`). Every result in Sections 2–5 is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *On Representability of Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type System*
- **Author(s)**: Satoshi Matsuoka
- **Copyright**: Copyright © 2026 Satoshi Matsuoka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25337v1 (`arXiv:2603.25337v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live inside `namespace Papers.arxiv_2603_25337`, re-exported via `Papers/arxiv_2603_25337.lean`.

Upstream `Cslib` and `Mathlib` abstractions reused directly:

- **`Cslib`**: `Relation.Normal` (`Cslib.Foundations.Relation.Defs`) and step-counted reduction `Relation.RelatesInSteps` (`Cslib.Foundations.Relation.RelatesInSteps`).
- **`Mathlib`**: `Relation.ReflTransGen` (`Mathlib.Logic.Relation`), symmetric groups `Equiv.Perm` (`Mathlib.GroupTheory.Perm.Basic`, `Mathlib.Data.Fintype.Perm`), cardinality `Nat.card` (`Mathlib.SetTheory.Cardinal.Finite`), `Nat.factorial` (`Mathlib.Data.Nat.Factorial.Basic`), `DistribLattice` (`Mathlib.Order.Defs.Lattice`), `BoundedOrder` (`Mathlib.Order.BoundedOrder.Basic`), `Finset`, and `List.Perm`.

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Syntax.lean` | §2 | Locally nameless second-order linear lambda syntax (`Ty`, `Term`, `Ctx`), base/arrow/duplication types, opening/closing/substitution lemmas |
| `TypingAndReduction.lean` | §2, §3.1 | Polymorphic & monomorphic typing (`HasTypeGen`, `HasType`, `HasMonoType`), `no_general_duplication`, `StepBeta1`/`StepBeta2`/`StepBeta`/`StepEta1`/`StepEta2`/`StepBetaEta` |
| `BaseValues.lean` | §3 | `idComb`, `permComb`, cyclic base values `valComb`, composition chains, multi-binder typing & step-counted `β₁` reduction |
| `StepCounting.lean` | §3.1, §4.1 | `Term.absCount`, `Term.IsBinderLinear`, `constComb`, exact `2r + 2` `β₁`-step count & Note 1 counterexample |
| `UnaryCombinators.lean` | §3.1 | `unaryComb`, literal `literalComb` (`C_i^p`), repaired `cycComb` (`cyc_i`) & Note 2 counterexamples |
| `NormalForms.lean` | §3 | Exact `β`- and `βη`-normal form characterization and `r!` cardinality of `T_r` (`card_normalBeta_baseType`, `card_normalBetaEta_baseType`) |
| `BinaryCombinators.lean` | §3.1 | `constFComb`, `rowComb`, `binaryComb`, `conj2Comb`/`disj2Comb`, `n`-ary `conjNComb`/`disjNComb` |
| `CopyCombinators.lean` | §3.1 | `tpAppComb`, repaired `copy2Comb` (`copy_r`), `copyNComb` (`copy_{r,n}`) & Note 4 counterexample |
| `CircuitRepresentability.lean` | §3.1–§3.2 | `monomialComb`, `pointwiseBinComb`, circuit-style `circuitComb` (Main Theorem 1), `constNComb`, `projNComb` |
| `GeneralizedRepresentability.lean` | §3.3 | Heterogeneous unary `unaryHeteroComb` (`T_r -> T_{r'}`), `genMultiComb` (Main Theorem 2) |
| `InductiveRepresentability.lean` | §3.4 | Pure-lambda pair-free inductive `inductiveComb` (Main Theorem 3), pure-lambda `genMultiCombPure`, hybrid compositions, Note 5 counterexample |
| `Optimizations.lean` | §4.1–§4.2.1 | `I`-substitution unary/binary combinators (`optUnaryComb`, `optBinaryComb`), `C_3^4` step comparison (`45` vs `67`), `5 × 5` `M^T` repair (`13` `const_f`s) & Note 6 counterexamples, Latin square impossibility |
| `ModAddOptimization.lean` | §4.2.2 | Repaired `cycFComb` and `addModComb` for addition modulo `r` & Note 3 counterexample |
| `BelnapCaseStudy.lean` | §5.1–§5.4 | Belnap bilattice (`BelnapInfo`, `BelnapTruth` as `DistribLattice`/`BoundedOrder`), `belnapMajority`, Eq. (1), pair reduction (`(3,4)`, `(1,i)`, `(5,6)`, `(5,7)`, `(6,7)`), don't-care simplifications & Note 7 counterexample |

## Main Results Mapped to `main.tex`

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_25337.*`) |
| :--- | :--- |
| Typing rules & `β₁, β₂, η₁, η₂` reductions (§2, `main.tex:96-194`) | `HasTypeGen`, `HasType`, `HasMonoType`, `StepBeta1`, `StepBeta2`, `StepBeta`, `StepEta1`, `StepEta2`, `StepBetaEta` |
| `r!` normal terms of base type `T_r` (§3, `main.tex:206-208`) | `normalBeta_baseType_char`, `card_normalBeta_baseType`, `card_normalBetaEta_baseType` |
| Cyclic base values `v_0, ..., v_{r-1}` & `I` (§3, `main.tex:210-226`) | `valComb`, `hasMonoType_valComb`, `valComb_apply_steps`, `valComb_id_steps`, `idComb`, `idComb_beta1_steps` |
| Constant `const_i`, unary `g`, literal `C_i^p`, cyclic `cyc_i` (§3.1, `main.tex:228-267`) | `constComb`, `constComb_beta1_steps`, `unaryComb`, `unaryComb_beta1`, `literalComb`, `literalComb_beta1`, `cycComb`, `cycComb_beta1` |
| Binary `const_f_i`, `row_i`, `M`, `&_2`, `⊔_2`, `&_n`, `⊔_n` (§3.1, `main.tex:269-335`) | `constFComb`, `rowComb`, `binaryComb`, `binaryComb_beta1`, `conj2Comb`, `disj2Comb`, `conjNComb`, `disjNComb` |
| Impossibility of general duplication `∀'a. 'a -> ('a, 'a)` (§3.1, `main.tex:336-338`) | `no_general_duplication` |
| `tp_app`, `copy_r`, `copy_{r,n}` (§3.1, `main.tex:339-358`) | `tpAppComb`, `copy2Comb`, `hasType_copy2Comb`, `copy2Comb_beta`, `copyNComb`, `hasType_copyNComb`, `copyNComb_beta` |
| Circuit-style representability of all `f : (Fin r)^n → Fin r` (§3.1, `main.tex:359-376`) | `circuitComb`, `hasType_circuitComb`, `circuitComb_represents` |
| `n`-ary constant `const_{n,c}` & projection `proj_{n,i}` (§3.2, `main.tex:377-406`) | `constNComb`, `hasType_constNComb`, `constNComb_beta1`, `projNComb`, `hasType_projNComb`, `projNComb_beta1` |
| Generalized multi-radix representability `T_{r_1} -> ... -> T_{r_k} -> T_{r_{k+1}}` (§3.3, `main.tex:407-419`) | `unaryHeteroComb`, `unaryHeteroComb_beta1`, `genMultiComb`, `hasType_genMultiComb`, `genMultiComb_represents` |
| Inductive `copy`-free pure-lambda representability & hybrid styles (§3.4, `main.tex:420-453`) | `inductiveComb`, `isPureLambda_inductiveComb`, `hasType_inductiveComb`, `inductiveComb_beta1`, `genMultiCombPure_beta1`, `hybridCircuitOfInductiveComb_represents`, `hybridInductiveOfCircuitComb_represents` |
| Literal `I`-substitution & `C_3^4` (`r = 5`) step comparison (§4.1, `main.tex:456-470`) | `optUnaryComb`, `optUnaryComb_beta1_steps`, `optLiteralC34`, `optLiteralC34_beta1_steps`, `literalComb_C34_unopt_steps` |
| Binary `I`-substitution on `5 × 5` `M^T` (`13` `const_f`s) & Latin square obstruction (§4.2.1, `main.tex:472-555`) | `optBinaryComb`, `optBinaryComb_beta1`, `optExampleRepaired_constFCount`, `optExampleRepaired_beta1`, `IsLatinSquare`, `no_id_opt_of_injective_row`, `latinSquare_constFCount_eq_sq`, `latinSquare5_no_id_opt` |
| Modular addition optimization `cyc_f_i` & `add_mod` (§4.2.2, `main.tex:556-590`) | `cycFComb`, `hasMonoType_cycFComb`, `cycFComb_beta1`, `addModComb`, `hasType_addModComb`, `addModComb_beta1` |
| Belnap bilattice `4 = {⊥, f, t, ⊤}` with `(≤_k, ⊕, ⊗)` and `(≤_t, ∨, ∧)` (§5.1, `main.tex:596-723`) | `Belnap`, `belnapEquivFin4`, `BelnapInfo`, `instDistribLatticeBelnapInfo`, `instBoundedOrderBelnapInfo`, `BelnapTruth`, `instDistribLatticeBelnapTruth`, `instBoundedOrderBelnapTruth` |
| Four-argument majority function & Eq. (1) decomposition (§5.2, `main.tex:724-1023`) | `belnapMajority`, `subF`, `subG`, `belnapMajority_eq_decomposed`, `belnapMajorityDecompComb`, `hasType_belnapMajorityDecompComb`, `belnapMajorityDecompComb_beta` |
| Subfunction pair reduction (`(3,4)`, `(1,i)`, `(5,6)`, `(5,7)`, `(6,7)`) (§5.3, `main.tex:1024-1105`) | `subfunction_pair_reduction`, `belnap_pair34_reduction`, `belnapMajorityReducedComb_beta`, `belnap_pair1i_reduction`, `belnap_pair56_reduction`, `belnap_pair57_reduction`, `belnap_pair67_reduction` |
| Don't-care simplifications of `⊗` and `⊕` (§5.4, `main.tex:1106-1135`) | `dontCare_replace`, `otimesPrimeRepaired_eq`, `otimesPrimeRepairedMasks_constFCount`, `infoInfDontCare_eq_infoInf`, `subF_partition`, `infoSup_dontCare_of_disjoint`, `belnapMajorityOptComb_beta` |

## Formalization Notes

During formalization of `arXiv:2603.25337v1`, seven minor discrepancies in literal term definitions, counts, or tables in `main.tex` were encountered. Each is cleanly repairable without altering the paper's theorems or methods. In every case, we formalized both a counterexample to the literal source expression under standard Lean axioms and a verified repaired construction proving all intended results:

1. **Exact `β₁`-step count of `const_i v_j` (§4.1, `main.tex:458`, `arXiv:2603.25337v1`):** The text states that reducing `const_i v_j` to `v_i` takes `2r + 1` applications of `β₁`. Counting every `β₁`-redex (`1` for `const_i` absorbing `v_j`, `r + 1` for `v_j` absorbing `r` copies of `I` and `x`, and `r` for evaluating the resulting `r` copies of `I`) yields exactly `2r + 2` `β₁`-steps along every reduction path (`constComb_beta1_steps`, `constComb_beta1_exact_step_count`), and never `2r + 1` (`constComb_not_two_r_add_one_steps` in `StepCounting.lean`). In particular, for `r = 5`, `C_3^4` drops from `67` to `45` `β₁`-steps (`optLiteralC34_beta1_steps`, `literalComb_C34_unopt_steps` in `Optimizations.lean`).
2. **Tail variable and argument order in `cyc_i` (§3.1, `main.tex:263-267`, `arXiv:2603.25337v1`):** The displayed formula for `cyc_i` passes `v_0` instead of the bound variable `x` (leaving `x` unused, hence untypable in linear typing: `cycCombLiteralV0_not_typable`) and lists arguments in ascending index order `f_i ... f_{i+r-1}` instead of descending order matching `v_j`'s binder order `f_{r-1} ... f_0`. Even after replacing `v_0` by `x`, the ascending order reverses the permutation (`cycCombLiteralAsc_counterexample` at `r = 3, i = 1, j = 0`, where it yields `v_0` with indices swapped rather than `v_1`). Replacing `v_0` by `x` and passing `f_{i+r-1} ... f_i` in descending order gives `cycComb`, which is monomorphically typed (`hasMonoType_cycComb`) and represents `j ↦ (j + i) mod r` (`cycComb_beta1` in `UnaryCombinators.lean`).
3. **Argument order in `cyc_f_i` / `add_mod` (§4.2.2, `main.tex:579-590`, `arXiv:2603.25337v1`):** As in `cyc_i`, `cyc_f_i` lists `f_i ... f_{i+r-1}` in ascending order, so `add_mod v_1 v_0` at `r = 3` reduces to the non-cyclic transposition `permComb 3 (Equiv.swap 1 2) ≠ valComb 3 1` (`addModCombLiteral_counterexample` in `ModAddOptimization.lean`). Using descending order `f_{i+r-1} ... f_i` repairs `cycFComb` and `addModComb`, yielding `hasType_addModComb` and `addModComb_beta1` for all `r ≥ 1`.
4. **Argument order in `copy_r` (§3.1, `main.tex:348`, `arXiv:2603.25337v1`):** The displayed term applies `v` to `(const_0, const_0) ... (const_{r-1}, const_{r-1})` in ascending order rather than descending order `r - 1` down to `0`, so at `r = 2`, `copy_2 v_0` reduces to `(v_1, v_1) ≠ (v_0, v_0)` (`copy2CombLiteral_counterexample` in `CopyCombinators.lean`). Reversing the argument list to descending order (`copy2Comb`) restores `copy_r v_i ⟶*_β (v_i, v_i)` (`copy2Comb_beta`) and generalizes to `copyNComb` (`copyNComb_beta`).
5. **Number of `v_0` arguments in `M_{n,i}^{Fun}` (§3.4, `main.tex:437`, `arXiv:2603.25337v1`):** The displayed formula applies `F : U_{n, r}` to a single `v_0` before applying `r` copies of `I`, which leaves `F v_0` with type `U_{n-1, r}` instead of `T_r` whenever `n ≥ 2`. We prove that for `n = 2, r = 2` no choice of `M` makes the literal term typable at `U_{2,2} -> U_{2,2}` (`idComb_not_baseType_two`, `indStepFunLiteral2_not_typable` in `InductiveRepresentability.lean`). Applying `F` to `n` copies of `v_0` (`indStepFunComb`) restores typing (`hasType_indStepFunComb`), `β₁`-reduction (`indStepFunComb_beta1`), and the full pair-free inductive representability theorem (`inductiveComb_beta1`).
6. **Row entries in the `5 × 5` `M^T` optimization example (§4.2.1, `main.tex:495-534`, `arXiv:2603.25337v1`):** In the displayed rows for the transposed matrix `M^T`, `row_0` (`main.tex:499`) lists `const_f_0 const_f_1 I I I`, which swaps the `0` and `1` outputs (`optExampleRow0Literal_counterexample`: returns `1` instead of `0` on input `0`), and the fifth row (`main.tex:527-531`, also labeled `row_3`) lists `const_f_4 ... const_f_0` in descending order, producing `(0, 1, 2, 3, 4)` rather than row `4` of `M^T`, `(4, 3, 2, 1, 0)` (`optExampleRow4Literal_counterexample` in `Optimizations.lean`). Swapping `const_f_1 const_f_0` in `row_0` and using `const_f_0 ... const_f_4` in `row_4` (`optExampleRepairedMasks`) preserves the exact count of `13` `const_f` terms (`optExampleRepaired_constFCount`) and computes `M^T` identically (`optExampleRepaired_beta1`).
7. **Entry `(⊥, ⊤)` of the don't-care table `⊗'` (§5.4, `main.tex:1118, 1129`, `arXiv:2603.25337v1`):** The displayed table for `⊗'` places `⊤` in cell `(⊥, ⊤)` (`main.tex:1118`), even though `(⊥, ⊤)` lies in `Im(f_1) × Im(g_1)`. Consequently, `f_1(⊥, ⊥) ⊗' g_1(⊥, ⊥) = ⊤ ≠ ⊥ = f_1(⊥, ⊥) ⊗ g_1(⊥, ⊥)` (`otimesPrimeLiteral_counterexample` in `BelnapCaseStudy.lean`). Setting `(⊥, ⊤) := ⊥` (`otimesPrimeRepaired`) makes `f_1 ⊗'_rep g_1 = f_1 ⊗ g_1` identically (`otimesPrimeRepaired_eq`) and admits a `4`-`const_f` realization (`otimesPrimeRepairedMasks_constFCount`, `otimesPrimeRepairedComb_beta1`).
