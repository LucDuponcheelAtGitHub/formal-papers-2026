# $\mathit{SB}(3,n)$ Has No Hamiltonian Cycle When $n$ Is Even

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shisheng Li's paper *"$\mathit{SB}(3,n)$ has no Hamiltonian cycle when $n$ is even: a sign-of-permutation proof, with extension to all odd $m\equiv 3\pmod 4$"* (`arXiv:2605.09489`).

## Source & Attribution

- **Title**: *$\mathit{SB}(3,n)$ has no Hamiltonian cycle when $n$ is even: a sign-of-permutation proof, with extension to all odd $m\equiv 3\pmod 4$*
- **Author(s)**: Shisheng Li
- **Copyright**: Copyright © 2026 Shisheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09489 (`arXiv:2605.09489v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, corollary, worked mathematical example, and theorem in `arXiv:2605.09489` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorem axioms or open-conjecture hypotheses are assumed. Knuth's background pre-fascicle computer-search counts for $4 \le m \le 7$ in §1.1 Ex. 223(f) (the $m = 2, 3$ counts `2` and `12` are proved in `Digraph.lean`) and the qualitative Algorithm B / auxiliary single-core Rust search notes in Remarks 14–15 are cited computational commentary rather than proved results of the paper.

All paper-specific declarations live under `namespace Papers.arxiv_2605_09489` and build directly on `Digraph`, `Digraph.HasDirectedHamiltonCycle`, `Digraph.IsOneFactor`, `deBruijnDigraph`, `Necklace`, `Equiv.Perm.sign`, `TauCeti.orbitCount`, and `DihedralGroup`.

## Mathematical Summary & Module Structure

| Paper section | Module | Main formalized content |
|:--- |:--- |:--- |
| **§1** Knuth's exercise: definitions and current status | `Papers/arxiv-2605.09489/Digraph.lean` | Definition 1 (`sbDigraph`, `saveWord`, `bumpWord`, self-loop characterization `sbDigraph_adj_self_iff`), Ex. 223(a) $2$-regularity (`outDegree_sbDigraph`, `inDegree_sbDigraph`), Ex. 223(b) de Bruijn subdigraph inclusion & binary equality (`deBruijnDigraph_adj_of_sbDigraph_adj`, `sbDigraph_adj_iff_deBruijnDigraph_adj_two`), Ex. 223(c) non-Hamiltonicity of $\mathit{SB}(m,2)$ for $m > 2$ (`not_hasDirectedHamiltonCycle_sbDigraph_two`), Ex. 223(d) Hamiltonian cycle in $\mathit{SB}(3,3)$ (`hasDirectedHamiltonCycle_sbDigraph_three_three`, `map_firstCoord_orbit_knuthChoiceSet33`), Ex. 223(e) unique choice-set bijection (`existsUnique_choiceSet_of_isOneFactor`, `oneFactorEquivChoiceSet`, `oneFactorIsCycleOnEquivChoiceSet`), and Ex. 223(f) small-order counts `2` and `12` (`card_isOneFactor_isCycleOn_two_three`, `card_isOneFactor_isCycleOn_three_three`). |
| **§2** Reformulation as an FSR sign problem | `Papers/arxiv-2605.09489/Digraph.lean` | Choice-set / binary-feedback bijection (`choiceFeedbackEquiv`), successor permutations `feedbackPerm` and `choicePerm` (Eq. (1)), FSR recurrence (`feedbackPerm_pow_apply_eq_seq`, `feedbackPerm_seq_add_val`), Proposition 2 (`hasDirectedHamiltonCycle_sbDigraph_iff_exists_feedbackPerm`, `hasDirectedHamiltonCycle_sbDigraph_iff_exists_choicePerm`), no-self-loop diagonal pruning (`const_notMem_of_isCycleOn_choicePerm`), and Example 3 (`knuthChoiceSet33`, `card_choiceSet_isCycleOn_three_three`). |
| **§3** The factorisation $f_S = A_b \circ \sigma$ | `Papers/arxiv-2605.09489/Digraph.lean` | Definition 4 (`shiftPerm`, `fiberBumpPerm`), Lemma 5 (`feedbackPerm_eq_fiberBumpPerm_mul_shiftPerm`, `choicePerm_eq_fiberBumpPerm_mul_shiftPerm`, `coe_choicePerm_eq_comp`), and Example 6 ($m = 3, n = 2$ cycle and sign evaluations). |
| **§4** Sign of $A_b$, sign of $\sigma$, and the obstruction (necklaces & dihedral Burnside) | `Papers/arxiv-2605.09489/NecklaceParity.lean` | Definition 9 (`necklaceCount`, cyclic Burnside GCD and divisor-totient formulas), `DihedralGroup n` action on $\Sigma_m^n$ (`reverseWord`, `dihedralWordMulAction`, `Bracelet`, `braceletCount`), reflection fixed-point counts (`card_fixedBy_sr_of_odd`, `card_fixedBy_sr_of_even`, `sum_card_fixedBy_sr`), Eq. (4) (`four_mul_braceletCount_eq`, `braceletCount_eq_rat`), Lemma 10 (`even_necklaceCount_of_mod_four_eq_three`), and Example 11 (index-$2$ bracelet identity `two_mul_braceletCount_eq`, closed form `reversalFixedNecklaceCount_eq`, $(m,n)=(3,4)$ table values, and the non-palindromic reversal-fixed necklace $\{0102, 1020, 0201, 2010\}$). |
| **§4 & §5** Permutation signs, Main Theorem, Ex. 224, & Scope | `Papers/arxiv-2605.09489/MainTheorem.lean` | Lemma 7 (`sign_fiberBumpPerm_of_odd`), Corollary 8 (`sign_feedbackPerm_eq_sign_shiftPerm`, `sign_choicePerm_eq_sign_shiftPerm`), Eqs. (2)–(3) (`sign_shiftPerm_eq_neg_one_pow`, `sign_shiftPerm_of_odd`), Theorem 12 (`not_hasDirectedHamiltonCycle_sbDigraph`), Corollary 13 (`not_hasDirectedHamiltonCycle_sbDigraph_three`), and Remark 16 (`odd_necklaceCount_of_mod_four_eq_one`, `sign_shiftPerm_eq_one_of_mod_four_eq_one`, `sign_fiberBumpPerm_of_even`, `exists_sign_fiberBumpPerm_ne_of_even`, and refutation of the unrestricted Ex. 225 hint via $\mathit{SB}(7,4)$ in `not_forall_gt_three_gt_two_hasDirectedHamiltonCycle`). |
| **Umbrella** | `Papers/arxiv-2605.09489.lean` | Re-exports `Digraph`, `NecklaceParity`, and `MainTheorem`. |
