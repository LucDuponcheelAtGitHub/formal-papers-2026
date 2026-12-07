# Lie and Jordan Isomorphisms of Algebras of Triangular Matrices over Associative Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oksana Bezushchak's preprint *"Lie and Jordan Isomorphisms of Algebras of Triangular Matrices over Associative Rings"* (`arXiv:2607.06418v1`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: `Lie_and_Jordan_triang_matrices.tex` (`arXiv:2607.06418v1`).

None.

## Source & Attribution

- **Title**: *Lie and Jordan Isomorphisms of Algebras of Triangular Matrices over Associative Rings*
- **Author(s)**: Oksana Bezushchak
- **Copyright**: Copyright © 2026 Oksana Bezushchak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06418 (`arXiv:2607.06418v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a commutative unital ring $\Phi$, associative unital $\Phi$-algebras $R$ and $S$ (faithfully containing $\Phi \cdot 1$, modeled via `[FaithfulSMul Φ R]` and `[FaithfulSMul Φ S]`), and matrix size $n \ge 3$, let $T(R)$ denote the associative $\Phi$-algebra of $n \times n$ upper-triangular matrices over $R$ whose diagonal entries lie in $\Phi \cdot 1_R$.

1. **Lie Isomorphisms (Theorem 1)**: Every $\Phi$-Lie algebra isomorphism
   $$\varphi : T(R)^{(-)} / (\Phi \cdot I_R) \simeqₗ[\Phi] T(S)^{(-)} / (\Phi \cdot I_S)$$
   lifts to $\widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 - \widetilde{\psi}_2)$ for an idempotent $h \in \Phi$, a corner algebra isomorphism $\psi_1 : hR \simeqₐ[\Phi] hS$, a corner algebra anti-isomorphism $\psi_2 : (1 - h)R \simeqₐ[\Phi] ((1 - h)S)^{\mathrm{op}}$, an upper-unitriangular matrix $g_1 \in UT(n, S)$, and an invertible diagonal matrix $g_2 \in \mathrm{Diag}(S^\times)$.
2. **Jordan Isomorphisms (Theorem 2)**: Every $\Phi$-linear Jordan isomorphism
   $$\varphi : T(R) \to T(S)$$
   decomposes as $\varphi = \widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 + \widetilde{\psi}_2)$ for an idempotent $h \in \Phi$, a corner algebra isomorphism $\psi_1 : hR \simeqₐ[\Phi] hS$, a corner algebra anti-isomorphism $\psi_2 : (1 - h)R \simeqₐ[\Phi] ((1 - h)S)^{\mathrm{op}}$, $g_1 \in UT(n, S)$, and $g_2 \in \mathrm{Diag}(S^\times)$.
3. **Converse Constructions & Non-Vacuity**: Examples 1–4 are formalized in full, proving that every tuple $(h, \psi_1, \psi_2, g_1, g_2)$ defines a genuine Lie isomorphism and Jordan isomorphism, and instantiating all hypotheses simultaneously on $M_2(\mathbb{Z} \times \mathbb{Z})$ with $n = 3$ and proper central idempotent $h = (1, 0)$.

## Module Map & Source Correspondence

| Module | Source Section / Labels | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_06418/TriangularAlgebra.lean` | §1 (lines 48–162) | `upperTriangularAlg`, `diagUnit`, `strictUnit`, `strictUpperIdeal`, `strictUpperPow`, `scalarCenterIdeal`, `LieQuotient` |
| `Papers/arxiv_2607_06418/IdempotentCorner.lean` | §2 (lines 258–293) | `IdempotentCorner` (specializing `IsIdempotentElem.Corner`), `IdempotentCorner.proj`, `IdempotentCorner.peirce_decomp`, `IdempotentCorner.toRingUnit` |
| `Papers/arxiv_2607_06418/StandardMaps.lean` | §§1–2 (lines 53–78, 165–254) | `liftAlgHom`, `liftCornerAlgHom`, `antiTranspose`, `liftAntiCornerAlgHom`, `conjUnitriangular`, `conjDiagUnits`, `IsJordanHom` |
| `Papers/arxiv_2607_06418/CornerTransport.lean` | §§2–4 (gluing & $\tau_S$) | `cornerEmbed`, `cornerProject`, `glueUT`, `glueDiagUnits`, `conj_glue_orth`, `antiTranspose_liftCornerAlgHom` |
| `Papers/arxiv_2607_06418/MatrixReductions.lean` | §§3–4 (row/column reduction) | `exists_ut_clear_row`, `exists_ut_clear_col`, `conjLieQuotient`, `conjDiagLieQuotient` |
| `Papers/arxiv_2607_06418/Examples.lean` | §2 (Examples 1–4) | `liftAlgEquiv`, `antiLiftLieEquiv`, `antiLiftJordanHom`, `example3_unitriangular_aut`, `example4_diag_aut`, `lieEquivOfStandardData`, `jordanEquivOfStandardData`, `nonvacuity_witness_nontrivial` |
| `Papers/arxiv_2607_06418/LieIdempotentDiag.lean` | §3 | `lemma1_idempotent_diag` |
| `Papers/arxiv_2607_06418/LieCornerIso.lean` | §3 | `lemma2_corner_iso` |
| `Papers/arxiv_2607_06418/LieIsomorphisms.lean` | §2, §3 | `lemma3_corner_antiIso`, `theorem1_lie_isomorphism` |
| `Papers/arxiv_2607_06418/JordanIsomorphisms.lean` | §2, §4 (`\label{Lm4}`–`\label{Lm6}`) | `lemma4_idempotent_diag`, `lemma5_corner_iso`, `lemma6_corner_antiIso`, `theorem2_jordan_isomorphism` |
