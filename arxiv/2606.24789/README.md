# Faster Algorithm for Achieving Minimal-Size Quantum Decision Diagrams (`arXiv:2606.24789`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Faster algorithm for achieving minimal-size quantum decision
diagrams* by Juul Sanders, Sebastiaan Brand, Arend-Jan Quist, and Tim Coopmans (`arXiv:2606.24789`).

All mathematical definitions, algorithms, correctness theorems, complexity bounds, worked examples,
and Appendix A–B proofs in the compiled TeX source (`main.tex`) are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Section 4 (`sec:evaluation`) of the paper reports empirical C/C++ implementation benchmarks
(`PauliLim`, `QolDDer`, `MQT-DDSIM`, `MQT-LIMDD`, `LimTDD`) and contains no mathematical theorems.

## Upstream Reuse

This formalization builds directly on canonical library carriers rather than redefining them:

- `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`: `PauliOp`, `QubitHilbert`,
  `StabilizerCode`, `PauliOp.ofLocalFactors`, `PauliOp.toMatrix`, `PauliOp.toLin`,
  `PauliOp.symplecticInner`, `PauliOp.commute_iff_symplecticInner_eq_zero`, and
  `StabilizerCode.finrank_symplecticSubspace_le_card`.
- `Mathlib.LinearAlgebra.Matrix.Echelon.Basic`: `Matrix.IsRowEchelon` for the left register of the
  three-register Zassenhaus matrix after Gaussian elimination.
- `Mathlib.Analysis.SpecialFunctions.Complex.Arg`, `Mathlib.Order.PiLex`, and
  `Mathlib.Order.Prod.Lex.Basic`: polar-angle order and lexicographic ordering for Definition 1
  (`def:vectorization`).

## Module Structure & Main Results

All declarations live in `namespace Papers.arxiv_2606_24789` across six standalone modules:

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (`sec:prelims`), Def. 1 (`def:vectorization`) | `PauliWord`, `PauliWord.revbin`, `PauliLim`, `PauliLim.instLinearOrder`, `PauliLim.PauliEquiv`, `stateStabilizer`, `stateStabilizerCode`, `shannonVec`, `commSign`, `xp_group_two_identities` |
| `HighDeterminism.lean` | §3.1 (`sec:hd-problem-statement`), §3.2 (`L628–632`), App. A (`sec:gbh-proof`) | `ucanTerm`, `IsUcanMinimizer`, `gbh_eq_pm_of_word_eq`, `gbh_eq_pm_of_isUcanMinimizer`, `greedy_minimization_achieves_ucan`, `shannonVec_eq_pauli_mul_ucan`, `ucan_eq_pauli_mul_shannonVec`, `eq_xzgmin_literal_counterexample`, `singleChild_min_word_iff` |
| `Zassenhaus.lean` | §3.2 (`sec:hd-alg-min-high-label`), Eq. (3) (`eq:minimal-objective`) | `ZassenhausRow`, `initZassenhaus`, `zassenhausElim`, `zassenhausElim_isRowEchelon`, `zassenhausElim_valid` (Prop. ii), `zassenhausElim_left_linearIndependent` & `zassenhausElim_left_span` (Prop. i), `zassenhausElim_zeros_generate_inter`, `zassenhausElim_rowOps_le`, `zassenhausMinimize_correct`, `singleChildMinimize_correct` |
| `StabilizerFinding.lean` | §3.3 (`sec:stabilizerfindingalgo`), Eqs. (4)–(8) | `stateStabilizer_zero_qubits`, `mem_stateStabilizer_IZ_iff`, `mem_stateStabilizer_XY_iff`, `stateStabilizer_zero_high`, `zero_high_ref_preserved`, `zCaseLift`, `xCaseGenOption`, `insertRefRow`, `findStabGensTwoChild_correct`, `findStabGensTwoChildRef_correct`, `findStabGensSingleChildRef_correct`, `findStabGensSingleChild_correct` |
| `MaxReduced.lean` | §2.2 (`sec:prelims-limdds`), App. B (`app:max_precedence`), Defs. `def:max-precedence`, `def:max-reduced` | `PauliLIMDD`, `MergedDAG`, `MergedDAG.unfold_injective_of_merged`, `SatisfiesMaxPrecedence`, `IsHighDeterministic`, `IsMaxReduced`, `IsReduced`, `pauliEquiv_shannon_iff_exists_ucanTerm`, `max_reduced_canonical`, `max_reduced_canonical_of_norm_one`, `highDetStep`, `toMaxReducedWithEdge_spec`, `toMaxReduced`, `toMaxReduced_spec`, `reduced_canonical` |
| `Examples.lean` | Worked Examples 1–5 (`L334, 504, 531–536, 590–625, 642–648, 676–693, 725–734`) | `example_revbin_YZ`, `example_vectorization_order`, `example_high_det_and_zassenhaus`, `example_stabilizer_finding`, `example_stabilizer_finding_ref`, `maxReduced_nonvacuity_entangled` |

## Formalization Notes

- **Direction of Eq. (2) (`eq:xzgmin`, `main.tex:493`,
  `arXiv:2606.24789`)**: The preprint prints
  $\lvert u_{\mathrm{can}}\rangle = (X \otimes \beta B)^x (Z^s \otimes g_{\min}) \lvert u\rangle$.
  When $x = 1$ (permitted in the single-child case $v_0 = v_1$) and $\lvert\beta\rvert \neq 1$, the
  operator on the right acts in the inverse direction of the intended edge update:
  `Papers.arxiv_2606_24789.eq_xzgmin_literal_counterexample` (proved under standard Lean axioms)
  verifies that for $n = 1$, $\lvert v_0\rangle = \lvert v_1\rangle = \lvert 0\rangle$,
  $\beta = 2$, and $B = I$, the tuple $(g_{\min}, h_{\min}, s, x) = (I, I, 0, 1)$ attains the exact
  minimum of Eq. (1) ($\alpha A = \frac{1}{2} I$), yet the literal right-hand side has
  $\lvert 00\rangle$-amplitude $4$ while the left-hand side has $\lvert 00\rangle$-amplitude $1$
  for every $g \in \mathrm{Stab}(\lvert 0\rangle)$. The sharp identities are formalized in
  `Papers.arxiv_2606_24789.shannonVec_eq_pauli_mul_ucan`,
  $$\lvert u\rangle = (X \otimes \beta B)^x (Z^s \otimes g_{\min}) \lvert u_{\mathrm{can}}\rangle,$$
  and its inverse `Papers.arxiv_2606_24789.ucan_eq_pauli_mul_shannonVec`,
  $$\lvert u_{\mathrm{can}}\rangle = (Z^s \otimes g_{\min}) (X \otimes \beta^{-1} B)^x \lvert u\rangle$$
  (requiring $\beta \neq 0$ when $x = 1$). This matches the incoming-edge update used in
  Example 1 (`main.tex:535`) and yields `Papers.arxiv_2606_24789.pauliEquiv_ucan` and all
  downstream canonicity results unconditionally.

## Source & Attribution

- **Title**: *Faster algorithm for achieving minimal-size quantum decision diagrams*
- **Author(s)**: Juul Sanders, Sebastiaan Brand, Arend-Jan Quist, Tim Coopmans
- **Copyright**: Copyright © 2026 Juul Sanders, Sebastiaan Brand, Arend-Jan Quist, Tim Coopmans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24789 (`arXiv:2606.24789v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
