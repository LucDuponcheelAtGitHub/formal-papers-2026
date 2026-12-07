# Algebraic Characterization of Reversible First Degree Cellular Automata over $\mathbb{Z}_d$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Algebraic Characterization of Reversible First Degree Cellular Automata
over $\mathbb{Z}_d$* (`arXiv:2603.05253`) by Baby C. J. and Kamalika Bhattacharjee. All
definitions, lemmas, theorems, corollaries, the constant-time decision algorithm, and worked
examples from the compiled LaTeX source (`main.tex`) are
formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Algebraic Characterization of Reversible First Degree Cellular Automata over $\mathbb{Z}_d$*
- **Author(s)**: Baby C. J., Kamalika Bhattacharjee
- **Copyright**: Copyright © 2026 Baby C. J., Kamalika Bhattacharjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05253 (`arXiv:2603.05253v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every declaration lives in `namespace Papers.arxiv_2603_05253`.

| Paper item (`main.tex`) | Lean declaration(s) | Scope |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:181-183`) | `FDCARule.IsReversibleAt`, `FDCARule.isReversibleAt_iff_existsUnique`, `FDCARule.IsReversible` | Bijectivity / unique-predecessor characterization of $G_n : (\mathbb{Z}_d)^n \to (\mathbb{Z}_d)^n$ under null boundary conditions |
| Definition 2 (`\label{Def:FDCA}`, `main.tex:188-191`) | `FDCARule`, `FDCARule.localRule`, `IsFirstDegreeRule`, `FDCARule.localRule_injective` | 8-parameter multilinear local rule over $\mathbb{Z}_d$ (with uniqueness of parameters) |
| Section 2 example (`main.tex:197, 202`) | `sec2Rule_reversible`, `sec2Rule_reachable_1010`, `sec2Rule_not_reachable_1000` | $d = 2$, $\langle 0,0,0,0,1,1,0,1 \rangle$ reversible; at $n = 4$, `1010` reachable from `0000` (7 steps), `1000` unreachable |
| Example 1 (`main.tex:212-215`) | `example1Rule_reversible` | $d = 8$, $\langle 2,4,0,6,3,3,2,1 \rangle$ non-linear and reversible for all $n \in \mathbb{N}$ |
| Lemma 1 (`\label{lemma:c5}`, `main.tex:228-231`) | `reversible_gcd_c5`, `lemma_c5` | $\gcd(c_5, d) = 1$ for all $d \ge 1$ (and $c_5 \ne 0$ for $d \ge 2$) |
| Example 2 (`main.tex:246-271`) | `example2Rule_collision`, `example2Rule_not_reversible` | $d = 6$, $\langle 0,0,0,0,0,3,0,1 \rangle$ collides $(0,0,2),(0,0,4) \mapsto (1,1,1)$ at $n = 3$ |
| Lemma 2 (`\label{lemma:c0,1,2,3}`, `main.tex:275-278`) | `lemma_c0_c1_c2_c3` | $\mathrm{rad}(d) \mid c_0, c_1, c_2, c_3$ for all $d \ge 1$ |
| Example 3 (`main.tex:344-362`) | `example3Rule_collision`, `example3Rule_not_reversible` | $d = 8$, $\langle 0,1,0,0,5,1,2,0 \rangle$ collides $(7,0),(7,4) \mapsto (7,3)$ at $n = 2$ |
| Lemma 3 (`\label{lemma:c4,6}`, `main.tex:364-368`) | `lemma_c4_c6` | $\mathrm{rad}(d) \mid c_4 \cdot c_6$ for all $d \ge 1$ |
| Example 4 (`main.tex:415-427`) | `example4Rule_collision`, `example4Rule_not_reversible` | $d = 12$, $\langle 0,0,0,0,5,1,1,0 \rangle$ collides $(6,3),(3,6) \mapsto (9,9)$ at $n = 2$ |
| Theorem 1 (`\label{theorem: irrversible}`, `main.tex:459-469`) | `reversible_iff`, `theorem_reversibility_characterization`, `theorem_reversibility_characterization_modEq`, `reversible_iff_isUnit_isNilpotent` | Necessary and sufficient algebraic conditions for reversibility across all $n \in \mathbb{N}$ (holds for all $d \ge 1$) |
| Table 1 (`\label{tab:FDCA_rules_compact_final}`, `main.tex:620-702`) | `radical_table_values`, `table1_composite_characterizations` | Verified radicals and composite-modulus parameter conditions for $d \in \{2, 3, 4, 5, 6, 7, 8, 9\}$ |
| Corollary 1 (Section 4.1, `main.tex:713-715`) | `corollary_prime_reversible_iff`, `reversible_isLinear_of_prime` | Prime-$d$ specialization ($c_0 = c_1 = c_2 = c_3 = 0$, $c_4 = 0 \lor c_6 = 0$, $\gcd(c_5, d) = 1$) |
| Algorithm 1 (`\label{algo1}`, `main.tex:948-974`) | `checkReversible`, `checkReversible_eq_true_iff`, `checkReversible_eq_false_iff`, `instDecidableIsReversible` | Constant-time decision procedure with soundness, completeness, and computable `DecidablePred` |
| Section 5 examples (`main.tex:1036-1037`) | `sec5ReversibleRule_reversible`, `sec5IrreversibleRule_not_reversible` | $d = 5$: $\langle 0,0,0,0,2,3,0,4 \rangle$ reversible; $\langle 2,0,0,0,2,3,0,4 \rangle$ irreversible at $n = 3, 5$ |

## Modules

- `Papers/arxiv_2603_05253/Defs.lean`: radical API, `FDCARule` carrier, null-boundary global
  transition function, reversibility definitions, modulo-$m$ reduction, and CRT decomposition.
- `Papers/arxiv_2603_05253/Necessity.lean`: prime-field necessity proofs ($n = 1, 2, 3, 4$ and
  periodic linear recurrence for $c_4 c_6 = 0$) and lifting to Lemmas 1–3 over $\mathbb{Z}_d$.
- `Papers/arxiv_2603_05253/Sufficiency.lean`: Hensel-lifting proof over prime-power moduli
  $\mathbb{Z}_{p^e}$ and strong-induction CRT assembly over arbitrary $d \ge 1$.
- `Papers/arxiv_2603_05253/Main.lean`: Theorem 1, ring-theoretic unit/nilpotent equivalence,
  Corollary 1, exact characterization of non-linear reversible rules, and Algorithm 1.
- `Papers/arxiv_2603_05253/Examples.lean`: worked examples, Table 1 specializations,
  non-degenerate witnesses, and formalization-note counterexamples.
- `Papers/arxiv_2603_05253.lean`: public re-export umbrella module.

## Formalization Notes

All numbered definitions, lemmas (Lemmas 1–3), Theorem 1, Corollary 1, Table 1, Algorithm 1,
and worked examples in `arXiv:2603.05253` hold as stated and are proved in full. Two informal
prose remarks in the compiled manuscript (`main.tex`) are
slightly overbroad when read literally; we record the sharp statements and compiling
counterexamples under standard Lean axioms:

1. **Strict irreversibility remark after Lemma 1 (`main.tex:272`, `arXiv:2603.05253`)**:
   The text remarks that violating $\gcd(c_5, d) = 1$ makes the CA *strictly irreversible*
   (irreversible for every positive lattice size $n$). In fact, such a rule is irreversible at
   $n = 1$ (so not globally reversible), but may still be reversible for some larger $n$
   (i.e. *semi-reversible*). Specifically, `Papers.arxiv_2603_05253.counterexample_not_strictly_irreversible_of_not_coprime`
   proves that for $d = 4$ and $\langle 0, 0, 0, 0, 1, 2, 1, 0 \rangle$ ($R(x, y, z) = x + 2y + z \pmod 4$),
   we have $c_5 = 2 \ne 0$ and $\gcd(c_5, 4) = 2 \ne 1$, yet $G_2$ is bijective on
   $(\mathbb{Z}_4)^2$ while $G_1$ is irreversible.
2. **Non-linear reversible rules for composite $d$ (`main.tex:723`, `arXiv:2603.05253`)**:
   Section 4.2 states that "for any composite $d$, some non-linear rules also become reversible
   for all $n \in \mathbb{N}$." When $d$ is a squarefree composite number (such as $d = 6$,
   where $\mathrm{rad}(6) = 6$, matching Table 1), Theorem 1 forces $c_0 = c_1 = c_2 = c_3 = 0$,
   so every reversible FDCA rule over $\mathbb{Z}_6$ is linear. The exact characterization
   `Papers.arxiv_2603_05253.exists_nonlinear_reversible_iff` proves that a non-linear
   reversible FDCA rule over $\mathbb{Z}_d$ exists if and only if $d$ is not squarefree
   (equivalently $\mathrm{rad}(d) < d$), and `Papers.arxiv_2603_05253.counterexample_composite_no_nonlinear_reversible`
   exhibits $d = 6$.
