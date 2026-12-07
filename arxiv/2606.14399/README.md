# `arXiv:2606.14399` — *Duality for t- modules: The Difficult Cases*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Duality for t- modules: The Difficult Cases*
- **Author(s)**: Dawid E. Kędzierski., Piotr Krasoń
- **Copyright**: Copyright © 2026 Dawid E. Kędzierski., Piotr Krasoń (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14399 (`arXiv:2606.14399v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the results of `arXiv:2606.14399` (`DDC.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms. All declarations live in `namespace Papers.arxiv_2606_14399`, built on the paper-independent `PaperLib.NumberTheory.DrinfeldModular` carriers (`AndersonTModule`, `TModuleExt`).

Main formalization coverage:
- **Cartier–Nishi and Weil–Barsotti duality for ALD triangular $t$-modules (Theorem 6.3 / `thm:main`)**: formalized in [`main_theorem`](Papers/arxiv_2606_14399/MainTheorem.lean) and [`main_theorem_of_diffConst`](Papers/arxiv_2606_14399/MainTheorem.lean) over an arbitrary base field $K$, together with a joint non-vacuity witness [`main_theorem_nonvacuous_witness`](Papers/arxiv_2606_14399/ConjectureAndWitness.lean) on non-monic, non-reduced triangular $t$-modules over `RatFunc (ZMod 2)`.
- **Explicit dual matrix & degree formula (Theorem 7.2 / `thm:postac_duala`, Proposition 5.1 / `prop:deg_dual_module`)**: formalized in [`dualBideriv_eq_explicitDual`](Papers/arxiv_2606_14399/ExplicitDual.lean), [`deg_dualDrinfeld`](Papers/arxiv_2606_14399/ExplicitDual.lean), and [`deg_dualTriangular`](Papers/arxiv_2606_14399/ExplicitDual.lean).
- **Double-dual biderivation algorithm (Algorithm 3 / `DoubleDualBiderivation`) & representation**: formalized in [`dblDualBideriv_spec`](Papers/arxiv_2606_14399/DoubleDual.lean), [`upperBlockDualTModule_representsDual`](Papers/arxiv_2606_14399/DoubleDualExt.lean), [`extOneFromUpper_representsExtOne`](Papers/arxiv_2606_14399/DoubleDualExt.lean), and [`cartierNishi_of_inDerIn`](Papers/arxiv_2606_14399/DoubleDualExt.lean).
- **Isomorphism algorithm (Algorithm 4 / `ComputeIzo`), monic reduction, and Frobenius descent**: formalized in [`computeIzo`](Papers/arxiv_2606_14399/MonicAndIzo.lean), [`computeIzo_spec`](Papers/arxiv_2606_14399/MonicAndIzo.lean), [`prop_monic_drinfeld`](Papers/arxiv_2606_14399/MonicAndIzo.lean), [`exists_reduced_over_finite_ext`](Papers/arxiv_2606_14399/MonicAndIzo.lean), and [`isALD_baseChange_of_finite`](Papers/arxiv_2606_14399/MonicAndIzo.lean).
- **Representative formulas (Lemma 8.2 / `lem:straszny`), Examples 7.1, 8.1, and 10.1 (`(8,3,7)` beyond-ALD)**: formalized in [`lem_straszny_one`](Papers/arxiv_2606_14399/DoubleDualReps.lean), [`lem_straszny_two`](Papers/arxiv_2606_14399/DoubleDualReps.lean), [`example_7_1`](Papers/arxiv_2606_14399/ExplicitDual.lean), [`example_8_1`](Papers/arxiv_2606_14399/DoubleDualReps.lean), [`example_10_1_joint_congr`](Papers/arxiv_2606_14399/Example10_1.lean), [`example_10_1_not_isALD`](Papers/arxiv_2606_14399/Example10_1.lean), and [`example_10_1_cartierNishi`](Papers/arxiv_2606_14399/Example10_1.lean).
- **Monic ALD telescoping, Section 6 observations (a)–(b), and Remark 2**: formalized in [`aldWitnessPoly`](Papers/arxiv_2606_14399/MonicALD.lean), [`monic_case1_telescoping`](Papers/arxiv_2606_14399/MonicALD.lean), [`monic_case2_telescoping`](Papers/arxiv_2606_14399/MonicALD.lean), [`inDerIn_dblDualBideriv_dualBideriv_monic`](Papers/arxiv_2606_14399/MonicALD.lean), [`obs_a_aldWitnessPoly_indep`](Papers/arxiv_2606_14399/MonicALD.lean), and [`obs_b_aldWitnessPoly_step`](Papers/arxiv_2606_14399/MonicALD.lean).
- **Conjectures & errata counterexamples**: open conjectures [`ConjectureOne`](Papers/arxiv_2606_14399/Defs.lean) and [`ConjectureTwo`](Papers/arxiv_2606_14399/Defs.lean) are defined as `Prop` predicates, the unqualified display statement [`ConjectureOneRaw`](Papers/arxiv_2606_14399/Defs.lean) is refuted in [`not_conjectureOneRaw`](Papers/arxiv_2606_14399/ConjectureAndWitness.lean), and genuine-carrier `RatFunc (ZMod p)` counterexamples to all six mathematical errata in `DDC.tex` are proved in [`ErrataCounterexamples.lean`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean).

## Module Map

Root entrypoint: [`Papers/arxiv_2606_14399.lean`](Papers/arxiv_2606_14399/).

| Module | Contents & Source Correspondence (`DDC.tex`) |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_2606_14399/Defs.lean) | Evaluation faithfulness, `IsTriangularTModule`, `CartierNishi`, `ConjectureOne`, `ConjectureOneRaw`, `ConjectureTwo`, `IsReduced`, `IsALD`, `ExtensionEquiv`, `dualDrinfeld`, `upperBlockDualTModule` (`DDC.tex:290-524, 923-926, 1010-1020`) |
| [`MonicAndIzo.lean`](Papers/arxiv_2606_14399/MonicAndIzo.lean) | Diagonal conjugation `prop_monic_drinfeld`, Algorithm 4 `computeIzo`, reduced-form uniqueness, finite-extension Frobenius descent, `IsALD` invariance (`DDC.tex:654-695, 779-807, 960-1020`) |
| [`DualStructure.lean`](Papers/arxiv_2606_14399/DualStructure.lean) | Algorithms 1–2 (`quotModDrinfeld`, `remModDrinfeld`, `dualDrinfeld_representsDual`, `dualBideriv`, `dualTriangular`, `dualTriangular_representsDual`) (`DDC.tex:395-545`) |
| [`DoubleDualConj.lean`](Papers/arxiv_2606_14399/DoubleDualConj.lean) | Double-dual Drinfeld conjugation `dblDualDrinfeld`, `dblDualConj`, Eq. (3) inner-biderivation criterion, inner-biderivation row families `rowV` and `rowW`, Remark 1 (`DDC.tex:355-375, 549-637`) |
| [`DoubleDualReduce.lean`](Papers/arxiv_2606_14399/DoubleDualReduce.lean) | Symbolic row-vector evaluation and `reduceModDualDrinfeld` reduction loop (`DDC.tex:573-637`) |
| [`DoubleDual.lean`](Papers/arxiv_2606_14399/DoubleDual.lean) | Algorithm 3 `dblDualBideriv`, `dblDualFromUpper`, base change and congruence specification (`DDC.tex:573-628`) |
| [`DoubleDualExt.lean`](Papers/arxiv_2606_14399/DoubleDualExt.lean) | `upperBlockDualTModule_representsDual`, explicit Weil–Barsotti extension `extOneFromUpper`, short exactness, `cartierNishi_of_inDerIn` (`DDC.tex:314-323, 528-544`) |
| [`ExplicitDual.lean`](Papers/arxiv_2606_14399/ExplicitDual.lean) | Block generators `deltaKL`, `explicitDualDeg`, `explicitM`, `xiCoeff`, Theorem 7.2 (`dualBideriv_eq_explicitDual`), Proposition 5.1, Example 7.1 (`DDC.tex:716-729, 1035-1255`) |
| [`DoubleDualReps.lean`](Papers/arxiv_2606_14399/DoubleDualReps.lean) | Low-degree base case `dblDualBideriv_dualBideriv_of_deg_lt`, canonical $q$-th roots `xiTwoRoot`, Lemma 8.2 (`lem_straszny_one`, `lem_straszny_two`), Example 8.1 (`DDC.tex:326, 1292-1684`) |
| [`MonicALD.lean`](Papers/arxiv_2606_14399/MonicALD.lean) | Explicit ALD polynomial `aldWitnessPoly`, monic Cases 1–2 telescoping, `inDerIn_dblDualBideriv_dualBideriv_monic`, observations (a)–(b) (`DDC.tex:900-912, 1420-1498, 1689-1730`) |
| [`UnitriangularTransfer.lean`](Papers/arxiv_2606_14399/UnitriangularTransfer.lean) | Unitriangular shift invariance `inDerIn_dblDual_of_inDerIn` (`DDC.tex:960-1026`) |
| [`MainTheorem.lean`](Papers/arxiv_2606_14399/MainTheorem.lean) | Diagonal conjugation invariance (`dualBideriv_diagConj`, `dblDualBideriv_diagConj`, `inDerIn_dblDual_diagConj_iff`), Theorem 6.3 (`main_theorem`) (`DDC.tex:779-807, 960-1026`) |
| [`Example10_1Algebra.lean`](Papers/arxiv_2606_14399/Example10_1Algebra.lean) | Skew-polynomial decomposition and Frobenius telescoping identities for `(r₁, r₂, h) = (8, 3, 7)` (`DDC.tex:1742-1784`) |
| [`Example10_1.lean`](Papers/arxiv_2606_14399/Example10_1.lean) | Example 10.1 beyond-ALD theorem `example_10_1_not_isALD`, joint congruence `example_10_1_joint_congr`, and Cartier–Nishi duality `example_10_1_cartierNishi` (`DDC.tex:1742-1784`) |
| [`ConjectureAndWitness.lean`](Papers/arxiv_2606_14399/ConjectureAndWitness.lean) | Refutation `not_conjectureOneRaw`, concrete Drinfeld/rational-function builders, joint non-vacuity witness `main_theorem_nonvacuous_witness` (`DDC.tex:312-324, 1023-1026`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean) | Explicit genuine-carrier counterexamples over `RatFunc (ZMod p)` for all six mathematical errata in `DDC.tex` |

## Formalization Notes

All references below are to `DDC.tex` of `arXiv:2606.14399` (*Duality for t- modules: The Difficult Cases*, Dawid Edmund Kędzierski and Piotr Krasoń). Each mathematical erratum is refuted by a genuine-carrier counterexample over `RatFunc (ZMod p)` in [`ErrataCounterexamples.lean`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean) and repaired in the corresponding proof module.

1. **Example 10.1 joint congruence sign (`DDC.tex:1781`)**
   - **Printed statement**:
     $(\Delta_{2,2} + \Delta_{3,0})^\vee \equiv +\xi_{2,2}^{(-1)} \sum_{j=1}^3 \delta_{\psi_2,\theta}^{(b_j^{(1)} \tau^{j+1})} \pmod{\mathrm{Der}_{\mathrm{in}}(\psi_2,\psi_1)}$.
   - **Correction**: The right-hand sign must be negative ($-\xi_{2,2}^{(-1)} \sum_{j=1}^3 \delta_{\psi_2,\theta}^{(b_j^{(1)} \tau^{j+1})}$), matching the sign convention of Lemma 8.2 (`lem:straszny`) used on $\Delta_{1,l}^\vee$ and $\Delta_{2,0}^\vee, \Delta_{2,1}^\vee$.
   - **Formal verification**: Refuted over `RatFunc (ZMod 3)` (`ψ₁ = θ + τ^8`, `ψ₂ = θ + τ + τ^2 + τ^3`, `δ = τ^7`) in [`erratum_ex10_1_sign_false`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean); the repaired congruence and Cartier–Nishi duality are proved in [`example_10_1_joint_congr`](Papers/arxiv_2606_14399/Example10_1.lean) and [`example_10_1_cartierNishi`](Papers/arxiv_2606_14399/Example10_1.lean).

2. **Example 8.1 dropped term in the $\tau^2$ coefficient (`DDC.tex:1325`)**
   - **Printed statement**: The displayed $\tau^2$-coefficient of the combined reduction for $(r_1, r_2, h) = (7, 3, 6)$ reads $(\xi_{1,2} - \xi_{2,1}^{(-1)} b_2)(\theta^{(2)} - \theta)\tau^2$ and is marked $= 0$.
   - **Correction**: The $\Delta_{2,0}^\vee$ contribution $-\xi_{2,0}^{(-1)}(\theta^{(2)} - \theta)\tau^2$ was dropped from that line; the complete $\tau^2$-coefficient is $(\xi_{1,2} - \xi_{2,0}^{(-1)} - \xi_{2,1}^{(-1)} b_2)(\theta^{(2)} - \theta) = 0$.
   - **Formal verification**: Refuted over `RatFunc (ZMod 2)` (`ψ₁ = θ + τ^7`, `ψ₂ = θ + θ τ^2 + τ^3`, `δ = τ^6`, where $(\xi_{1,2} - \xi_{2,1}^{(-1)} b_2)(\theta^{(2)} - \theta) = (\theta^8 + \theta)(\theta^4 - \theta) \neq 0$) in [`erratum_ex8_1_dropped_term_false`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean); the repaired calculation is proved in [`example_8_1`](Papers/arxiv_2606_14399/DoubleDualReps.lean).

3. **Table 3 row `(7, 3, 6)` spurious factors, $\tau^7$ twist, and sign convention (`DDC.tex:963-973`)**
   - **Printed statement**: Under the opposite sign convention solving $\delta - (\delta^\vee)^\vee = u \psi_2 - \psi_1 u$ (whereas earlier rows `(4,3,3)`, `(5,3,4)`, `(6,3,5)`, `(7,3,5)`, `(8,3,5)` use `u = aldWitnessPoly` solving $(\delta^\vee)^\vee - \delta = u \psi_2 - \psi_1 u$), `DDC.tex:964-973` prints $-a_1 d^{(1)}(b_2^{(4)} + a_1 b_2^{(1)})$ in the constant term, $-a_2 d^{(2)}(b_2^{(2)} + a_2 b_2^{(5)})\tau$ in the $\tau^1$ term, and $+\tau^7 d^{(7)}$ (which equals $+d^{(14)}\tau^7$) at the end.
   - **Correction**: Relative to `-aldWitnessPoly`, the inner factors $a_1$ multiplying $b_2^{(1)}$ (`DDC.tex:965`) and $a_2$ multiplying $b_2^{(5)}$ (`DDC.tex:966`) are spurious (the genuine terms are $-a_1 d^{(1)}(b_2^{(4)} + b_2^{(1)})$ and $-a_2 d^{(2)}(b_2^{(2)} + b_2^{(5)})\tau$), and the trailing $\tau^7$ term must be $+d^{(7)}\tau^7$ (or $-d^{(7)}\tau^7$ in the `+aldWitnessPoly` convention of the earlier rows of Table 3).
   - **Formal verification**: Refuted over `RatFunc (ZMod 3)` with nonzero `a₁ = a₂ = θ` and `d = θ` (`ψ₁ = θ + θ τ + θ τ^2 + τ^7`, `ψ₂ = θ + τ + τ^2 + τ^3`) in [`erratum_table3_736_false`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean), testing both the verbatim `DDC.tex:964-973` polynomial at $\tau^7$ and the lead-fixed polynomial at $\tau^0$ and $\tau^1$; the general formula is proved in [`aldWitnessPoly`](Papers/arxiv_2606_14399/MonicALD.lean) and [`monic_case2_telescoping`](Papers/arxiv_2606_14399/MonicALD.lean).

4. **Table 3 row `(8, 3, 6)` increment sign (`DDC.tex:979`)**
   - **Printed statement**: $u(8, 3, 6) = u(7, 3, 6) + d^{(7)}(1 - a_7)(b_2^{(7)} + b_2^{(10)})\tau^6 - (d^{(7)}(1 - a_7) + d^{(8)}(b_2^{(8)} - b_2^{(11)}))\tau^7 + d^{(8)}\tau^8$.
   - **Correction**: By observation (b) of Section 6, since $\xi_{2,1} = -d^{(1)}$ gives $\xi_{2,1}^{(6)} = -d^{(7)}$ and $\xi_{2,1}^{(7)} = -d^{(8)}$, the true step in the `+aldWitnessPoly` convention of the earlier rows of Table 3 is $u_{\mathrm{ALD}}(8,3,6) - u_{\mathrm{ALD}}(7,3,6) = (a_7 - 1)d^{(7)}(b_2^{(7)} + b_2^{(10)})\tau^6 + ((1 - a_7)d^{(7)} + d^{(8)}(b_2^{(8)} + b_2^{(11)}))\tau^7 - d^{(8)}\tau^8$. Negated to match the `-aldWitnessPoly` sign convention of row `(7,3,6)`, the increment is $d^{(7)}(1 - a_7)(b_2^{(7)} + b_2^{(10)})\tau^6 - (d^{(7)}(1 - a_7) + d^{(8)}(b_2^{(8)} + b_2^{(11)}))\tau^7 + d^{(8)}\tau^8$; thus `DDC.tex:979` inherits the `(7,3,6)` errors in $u(7,3,6)$ and prints $b_2^{(8)} - b_2^{(11)}$ instead of $b_2^{(8)} + b_2^{(11)}$ in the $\tau^7$ coefficient.
   - **Formal verification**: Refuted over `RatFunc (ZMod 3)` with non-constant `d = θ`, `a₇ = θ ≠ 1`, and `b₂ = θ` (`ψ₁ = θ + τ^7`, `ψ₁' = θ + θ τ^7 + τ^8`, `ψ₂ = θ + θ τ^2 + τ^3`) in [`erratum_table3_836_false`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean); the general step formula is proved in [`obs_b_aldWitnessPoly_step`](Papers/arxiv_2606_14399/MonicALD.lean).

5. **Remark 2 upper summation bound (`DDC.tex:1713`)**
   - **Printed statement**: Immediately after listing components $\Delta_{1,l}$ for $l = 0, 1, \dots, r_2 - 1$ and $\Delta_{2,l}$ for $l < r_2 - 1$, Remark 2 writes $u(r_1, r_2, h) = \sum_l \xi_{1,l}\tau^l + \sum_l (\dots)$ without specifying $l < r_2 - 1$ on the first sum.
   - **Correction**: The first sum must run over $l \in \{0, \dots, r_2 - 2\}$ only; for $l = r_2 - 1$, $\Delta_{1, r_2 - 1}^\vee$ already lies in $\mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$ with $u_{1, r_2 - 1} = 0$, so including $\xi_{1, r_2 - 1} \tau^{r_2 - 1}$ is spurious whenever $\xi_{1, r_2 - 1} \neq 0$.
   - **Formal verification**: Refuted over `RatFunc (ZMod 2)` (`ψ₁ = θ + τ^7`, `ψ₂ = θ + τ^2 + τ^3`, `δ = τ^6`, where $\xi_{1,2} = 1 \neq 0$) in [`erratum_remark2_spurious_term_false`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean); the sharp formula omitting $l = r_2 - 1$ is proved in [`aldWitnessPoly`](Papers/arxiv_2606_14399/MonicALD.lean) and [`dblDualBideriv_deltaKL_one_last`](Papers/arxiv_2606_14399/DoubleDualReps.lean).

6. **Table 5 rows `(13, 6, 10)` and `(13, 6, 11)` (`DDC.tex:1383, 1385`)**
   - **Printed statements**: In row `(13, 6, 11)` (`DDC.tex:1385`), the last sum in $u_{2,3}(\tau)$ prints $\xi_{2,3}^{(-1)} \sum_{j=3}^6 b_j^{(3)} \tau^{j+2}$. (Also in row `(13, 6, 10)` at `DDC.tex:1383`, the first sum prints the subscript typo $\xi_3^{(i-1)}$ for $\xi_{2,3}^{(i-1)}$.)
   - **Correction**: By Lemma 8.2 (`lem:straszny`), the shift on $b_j$ for $\Delta_{2,l}$ ($l = 3$) is $b_j^{(l-1)} = b_j^{(2)}$, matching the first three rows of Table 5 and the adjacent column $\delta_{2,3}^{\mathrm{red}}$.
   - **Formal verification**: Refuted over `RatFunc (ZMod 2)` (`ψ₁ = θ + τ^{13}`, `ψ₂ = θ + θ τ^3 + τ^6`) in [`erratum_table5_13_6_11_false`](Papers/arxiv_2606_14399/ErrataCounterexamples.lean); the general witness for $\Delta_{2,l}^\vee$ is proved in [`lem_straszny_two`](Papers/arxiv_2606_14399/DoubleDualReps.lean).

**Clarification on Conjecture 1 (`DDC.tex:312-328`)**: The formal display of Conjecture 1 at `DDC.tex:312-324` omits the hypotheses of non-nilpotence and rank $\ge 2$ on every Drinfeld subquotient, which are supplied immediately afterward in the qualifying remark at `DDC.tex:326-328`. The literal unqualified display statement ([`ConjectureOneRaw`](Papers/arxiv_2606_14399/Defs.lean)) is false for rank-1 Carlitz extensions (`Φ = Υ(C, C, 0)`, since $\mathrm{Ext}^1_{0,\tau}(\Phi, C) = 0$), as formally verified in [`not_conjectureOneRaw`](Papers/arxiv_2606_14399/ConjectureAndWitness.lean); the intended statement ([`ConjectureOne`](Papers/arxiv_2606_14399/Defs.lean)) includes both standing qualifications from `DDC.tex:326-328`.
