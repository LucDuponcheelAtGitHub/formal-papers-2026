# Formalization of *A separating identity for matrix semirings over $S_7$* (`arXiv:2610.13981v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A separating identity for matrix semirings over $S_7$*
- **Authors**: Lili Wang, Jiewei Zhang, Aifa Wang
- **Source**: https://arxiv.org/abs/2610.13981 (`arXiv:2610.13981v1`, submitted 23 September 2026)
- **Copyright**: Copyright © 2026 Lili Wang, Jiewei Zhang, Aifa Wang (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work and this adaptation are provided "as-is", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_13981.lean` and `Papers/arxiv_2610_13981/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. Nothing in this formalization implies endorsement by the original authors or licensors.

## Mathematical Scope & Verification Summary

This directory contains a complete, unconditional formalization of `arXiv:2610.13981v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, open-conjecture hypotheses, or unformalized computational searches are used.

All algebras are formalized in the constant-free signature $(+, \cdot)$ without nullary operations (`FirstOrder.Language.addIdempSemiring`), where:

- `AddIdempSemiring` models constant-free additively idempotent semirings $(S, +, \cdot)$ and `AddIdempSemiring.variety S` models the equational variety $\mathsf{V}(S) = \mathsf{HSP}(\{S\})$ in `Bundled addIdempSemiring.Structure`.
- `AddIdempSemiring.MatrixSemiring (Fin n) S` models the $n \times n$ matrix ai-semiring $\mathbf{M}_n(S)$ under entrywise addition and nonempty join-sum matrix multiplication (`PaperLib.Algebra.Semiring.IdempotentMatrix`).
- `AddIdempSemiring.S7` models the three-element flat ai-semiring $S_7 = \{1, a, \infty\}$.

For distinct variables $e, b, x, y, z$ (`Fin 5`), let
$$\mathbf{p}(e, b, x, y, z) = e^3 b e^3 + e x y e + b x + y e + z^2.$$
The main theorem (`AddIdempSemiring.S7.satisfies_s7Sep_iff_eq_two` and `AddIdempSemiring.S7.variety_matrixSemiring_two_lt`) proves that for every integer $n \ge 2$, the identity $\mathbf{p} \approx \mathbf{p} + b x e$ holds in $\mathbf{M}_n(S_7)$ if and only if $n = 2$, and consequently
$$\mathsf{V}(\mathbf{M}_2(S_7)) < \mathsf{V}(\mathbf{M}_n(S_7)) \qquad \text{for every } n \ge 3,$$
giving a negative answer to Jiao and Ren's question (`AddIdempSemiring.S7.not_forall_variety_matrixSemiring_eq_succ`) and establishing the strengthened chain
$$\mathsf{V}(S_7) < \mathsf{V}(\mathbf{M}_2(S_7)) < \mathsf{V}(\mathbf{M}_3(S_7)) \le \mathsf{V}(\mathbf{M}_4(S_7)) \le \cdots$$
(`AddIdempSemiring.S7.variety_ascending_chain`).

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General matrix ai-semirings $\mathbf{M}_n(S)$, constant embedding, pullback embedding | `PaperLib.Algebra.Semiring.IdempotentMatrix` | `AddIdempSemiring.MatrixSemiring`, `MatrixSemiring.constEmbedding`, `MatrixSemiring.pullbackEmbedding`, `MatrixSemiring.finEmbedding`, `AddIdempSemiring.variety_matrixSemiring_fin_mono` |
| Section 1: Table 1 ($S_7$), separating term $\mathbf{p}$ and identity $\mathbf{p} \approx \mathbf{p} + b x e$, Section 2 scalar preliminaries (`eq:flat`, complement $\overline{u}$) | `Papers.arxiv_2610_13981.Defs` | `AddIdempSemiring.S7`, `S7.comp`, `S7.finsetSum_eq_iff`, `S7.listProd_eq_one_iff`, `S7.listProd_eq_a_iff`, `AddIdempSemiring.s7PTerm`, `AddIdempSemiring.s7SepRHS`, `AddIdempSemiring.s7SepFinEq`, `AddIdempSemiring.s7EvalP`, `AddIdempSemiring.satisfiesEquation_s7Sep_iff` |
| Section 1 constant matrices ($J_n, K_n, \Omega_n$), Section 2 Lemmas 2.1 (`lem:cube`), 2.2 (`lem:factor`), `(2.5)` (`eq:sandwich`), 2.3 (`lem:embedding`), and sharp $5$-nilpotency of $\mathbf{M}_n(S_7) \setminus \{J_n\}$ | `Papers.arxiv_2610_13981.Elementary` | `S7.constMat`, `S7.matJ`, `S7.matK`, `S7.matOmega`, `S7.not_exists_mul_identity`, `S7.mat_cube_eq`, `S7.eq_matJ_of_mul_eq_matJ`, `S7.mul_eq_matK_iff`, `S7.matJ_mul_mul_matJ`, `S7.eq_constMat_of_matJ_mul_mul_matJ_apply`, `AddIdempSemiring.matrixSemiring_fin_nonempty_embedding`, `S7.nonAllOnesSubsemiring`, `S7.mul5_eq_matOmega_of_ne_matJ`, `S7.exists_mul4_ne_matOmega_of_ne_matJ` |
| Section 3 Propositions 3.1 (`prop:two`) & 3.2 (`prop:higher`), Theorem 1.1 (`thm:main`), Jiao–Ren question negation (`eq:question`), and Section 4 chain (`eq:chain`) | `Papers.arxiv_2610_13981.SeparatingIdentity` | `S7.evalP_eq_add_bxe_dim_two`, `S7.satisfies_s7Sep_dim_two`, `S7.satisfies_s7Sep_dim_one`, `S7.witnessU`, `S7.witnessX`, `S7.witnessY`, `S7.witnessZ`, `S7.not_satisfies_s7Sep_of_three_le`, `S7.satisfies_s7Sep_iff_eq_two`, `S7.variety_matrixSemiring_two_lt`, `S7.main_separating_identity`, `S7.not_forall_variety_matrixSemiring_eq_succ`, `S7.variety_lt_variety_matrixSemiring_two`, `S7.variety_ascending_chain` |
| Paper umbrella re-export | `Papers.arxiv_2610_13981` | Re-exports `Defs`, `Elementary`, and `SeparatingIdentity` |
