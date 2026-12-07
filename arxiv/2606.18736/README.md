# Operator Geometry of Hilbert Ball Automorphisms (`arXiv:2606.18736v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saikat Roy, *"Operator Geometry of Hilbert Ball Automorphisms"* (`arXiv:2606.18736v1`).

## Formalization Notes

The notes below record mathematical edge cases identified while formalizing Saikat Roy, *"Operator Geometry of Hilbert Ball Automorphisms"* (`arXiv:2606.18736v1`, `Manuscript.tex`).

### 1. Tacit $\dim \mathcal{H} \ge 1$ assumption in Lemma 2.1, Proposition 3.1, Theorem 1.1, Theorem 1.3, and Corollary 4.2

- **Compiled location**: `arXiv:2606.18736v1`, `Manuscript.tex`:
  - **Lemma 2.1** (`Manuscript.tex:204–208`): *"For $A, T \in \mathcal{B}(\mathcal{H})$, $A \perp_B T$ if and only if there exists a norming sequence $(x_n)$ for $A$ such that $\lim_n \langle A x_n, T x_n \rangle = 0$."*
  - **Theorem 1.1** (`Manuscript.tex:137–139`) and **Proposition 3.1** (`Manuscript.tex:331–333`): *"Pure rotations in $M(\mathcal{H})$ are not smooth points in $B(\mathcal{H} \oplus \mathbb{C})$."*
  - **Theorem 1.3** (`Manuscript.tex:149–151`): *"In $M(\mathcal{H})$, there are no left-symmetric points, and the right-symmetric points are precisely the pure rotations."*
  - **Corollary 4.2** (`Manuscript.tex:979–981`): *"$M(\mathcal{H})$ has no symmetric points."*
- **Issue**: Throughout `Manuscript.tex`, $\mathcal{H}$ is introduced simply as *"a complex Hilbert space $\mathcal{H}$"* without excluding the zero-dimensional Hilbert space $\mathcal{H} = \{0\}$ (`Subsingleton H`). When $\mathcal{H} = \{0\}$:
  1. For $A = T = 0 \in \mathcal{B}(\{0\})$, $0 \perp_B 0$ holds trivially, whereas no unit vector—and hence no norming sequence—exists in $\{0\}$, contradicting Lemma 2.1 at $A = 0$. (Whenever $A \neq 0$, $\dim \mathcal{H} \ge 1$ holds automatically.)
  2. The augmented space $\mathcal{H} \oplus \mathbb{C} \cong \mathbb{C}$ is one-dimensional, and the only element of $M(\{0\})$ is the identity operator $M_{\phi_{0, I}} = I_{\{0\} \oplus \mathbb{C}}$. Every nonzero element of a one-dimensional normed space is a smooth point, so $M_{\phi_{0, I}}$ is a smooth point of $\mathcal{B}(\{0\} \oplus \mathbb{C})$, contradicting Proposition 3.1 and the necessity direction of the biconditional characterization in Theorem 1.1.
  3. Since $M(\{0\}) = \{M_{\phi_{0, I}}\}$ is a singleton and Birkhoff--James orthogonality is irreflexive on $M(\{0\})$ ($M_{\phi_{0, I}} \perp_B M_{\phi_{0, I}}$ fails since $\|I + (-1)I\| = 0 < 1 = \|I\|$), the universal quantification over $M_{\phi_{b, V}} \in M(\{0\})$ holds vacuously; hence $M_{\phi_{0, I}}$ is both left-symmetric and right-symmetric (and therefore symmetric) in $M(\{0\})$, contradicting Theorem 1.3 (Part 1) and Corollary 4.2.
- **Formalized counterexamples and adjusted formulations**:
  - Counterexamples for $\mathcal{H} = \{0\}$ (`[Subsingleton H]`):
    - `Papers.arxiv_2606_18736.subsingleton_birkhoffOrth_not_exists_normingSeq` in [`BhatiaSemrl.lean`](Papers/arxiv_2606_18736/BhatiaSemrl.lean) proves `BirkhoffOrth A T` together with the nonexistence of any norming sequence when `[Subsingleton H]`.
    - `Papers.arxiv_2606_18736.subsingleton_isPureRotation_isSmoothPoint` in [`SmoothnessOrtho.lean`](Papers/arxiv_2606_18736/SmoothnessOrtho.lean) proves `IsPureRotation M ∧ IsSmoothPoint M` for every `M ∈ autBlockSet H` when `[Subsingleton H]`.
    - `Papers.arxiv_2606_18736.subsingleton_isSymmetricInM` in [`SymmetryPreservation.lean`](Papers/arxiv_2606_18736/SymmetryPreservation.lean) proves `IsSymmetricInM M` for every `M ∈ autBlockSet H` when `[Subsingleton H]`.
  - Sharp amended statements for $\dim \mathcal{H} \ge 1$ (`[Nontrivial H]`):
    - `Papers.arxiv_2606_18736.birkhoffOrth_iff_exists_normingSeq` in [`BhatiaSemrl.lean`](Papers/arxiv_2606_18736/BhatiaSemrl.lean) (and `birkhoffOrth_iff_exists_normingSeq_of_ne_zero` unconditionally for `A ≠ 0`).
    - `Papers.arxiv_2606_18736.isPureRotation_not_isSmoothPoint` and `Papers.arxiv_2606_18736.isSmoothPoint_iff_not_isPureRotation_of_mem_autBlockSet` in [`SmoothnessOrtho.lean`](Papers/arxiv_2606_18736/SmoothnessOrtho.lean) (while the sufficiency direction `isSmoothPoint_of_mem_autBlockSet_of_not_isPureRotation` holds without `[Nontrivial H]`).
    - `Papers.arxiv_2606_18736.not_isLeftSymmetricInM` and `Papers.arxiv_2606_18736.not_isSymmetricInM` in [`SymmetryPreservation.lean`](Papers/arxiv_2606_18736/SymmetryPreservation.lean) (while `isRightSymmetricInM_iff_isPureRotation` holds without `[Nontrivial H]`).

## Source & Attribution

- **Title**: *Operator Geometry of Hilbert Ball Automorphisms*
- **Author**: Saikat Roy
- **Source**: `arXiv:2606.18736v1` (<https://arxiv.org/abs/2606.18736>), `Manuscript.tex`
- **Copyright**: Copyright © 2026 Saikat Roy
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>), the licensed material and this adapted work are provided "as is", without warranty of any kind, express or implied.
- **Adaptation & Modification Notice**: This directory is an AI-generated Lean 4 formalization and accompanying documentation adapted from `arXiv:2606.18736v1`, translating the mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs into formal Lean 4 code.
- **Non-Endorsement**: No endorsement of this formalization by the original author is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2606_18736` under [`Papers/arxiv_2606_18736/`](Papers/arxiv_2606_18736/):

1. [`Defs.lean`](Papers/arxiv_2606_18736/Defs.lean):
   - Möbius automorphisms $\phi_{a, U}(z) = U \frac{(P_a + \alpha(a) Q_a)z - a}{1 - \langle z, a \rangle}$ of the open unit ball $B \subset \mathcal{H}$ (`mobiusMap`, `alpha`, `projLine`, `projOrth`).
   - Block operator matrix representation $M_{\phi_{a, U}} \in \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ (`blockOp`), normalized $J$-unitary block operators $\widetilde{M}_{\phi_{a, U}} = \alpha(a)^{-1} M_{\phi_{a, U}}$ (`normBlockOp`), signature operator $J = \mathrm{diag}(I_{\mathcal{H}}, -1)$ (`signatureOp`), $J$-contraction and $J$-unitary identities (`blockOp_j_contraction`, `normBlockOp_j_unitary`), and the hyperbolic kernel identity (`one_sub_norm_mobiusMap_sq`, Lemma 5.2).
   - Smoothness (`IsSmoothPoint`), Birkhoff--James orthogonality (`BirkhoffOrth`), norming sequences (`IsNormingSeq`), and left/right symmetry predicates in $M(\mathcal{H})$ (`IsLeftSymmetricInM`, `IsRightSymmetricInM`, `IsSymmetricInM`).
2. [`Preliminaries.lean`](Papers/arxiv_2606_18736/Preliminaries.lean):
   - Characterization of smooth points in $\mathcal{B}(X) \setminus \{0\}$ via functional limit sets (`functionalLimitSet`, `isSmoothPoint_iff_subsingleton_functionalLimits`, Lemma 2.2) and its Hilbert-space Riesz specialization (`innerLimitSet`, `isSmoothPoint_iff_subsingleton_innerLimits`, Corollary 2.3).
   - Norm formula and norming-sequence reduction for operators admitting a reducing subspace (`norm_eq_max_of_reducing`, `isNormingSeq_iff_of_reducing`, Lemma 2.4).
3. [`Hyperbolic.lean`](Papers/arxiv_2606_18736/Hyperbolic.lean):
   - Exact operator norms $\|M_{\phi_{a, U}}\| = 1 + \|a\|$ (`norm_blockOp`) and $\|\widetilde{M}_{\phi_{a, U}}\| = \frac{1 + \|a\|}{\alpha(a)} = \sqrt{\frac{1 + \|\phi_{a, U}(0)\|}{1 - \|\phi_{a, U}(0)\|}}$ (`norm_normBlockOp`, Eq. (1)).
   - Schwarz--Pick monotonicity (`norm_normBlockOp_map_le_of_holomorphic`) and equality rigidity (`norm_normBlockOp_smul_eq_of_eq`) for normalized block norms under holomorphic self-maps fixing $0$ (Remark 5.1).
   - Composition law for Möbius automorphisms (`autCompParam`, `autCompUnitary`, `mobiusMap_comp`), normalized block operator product $\odot$ (`normBlockMul`, `fibreMul`), submultiplicativity of the operator norm under $\odot$ (`norm_normBlockMul_le`, `norm_fibreMul_le`, Theorem 1.5(a)), direct triangle inequality (`fibreDist_triangle`, Remark 5.3), and the surjective isometry $(F_U, d_U) \simeq_i (B, d_{\mathrm{hyp}})$ onto the open unit ball equipped with the hyperbolic metric (`HyperbolicBall`, `UnitaryFibreSpace`, `fibreToBallIsometry`, Theorem 1.5(b)).
4. [`BhatiaSemrl.lean`](Papers/arxiv_2606_18736/BhatiaSemrl.lean):
   - The Bhatia--Šemrl characterization of Birkhoff--James orthogonality $A \perp_B T$ in $\mathcal{B}(\mathcal{H})$ via norming sequences (`birkhoffOrth_iff_exists_normingSeq`, `birkhoffOrth_iff_exists_normingSeq_of_ne_zero`, Lemma 2.1), together with the $\mathcal{H} = \{0\}$ edge-case analysis (`subsingleton_birkhoffOrth_not_exists_normingSeq`).
5. [`SmoothnessOrtho.lean`](Papers/arxiv_2606_18736/SmoothnessOrtho.lean):
   - Non-smoothness of pure rotations when $\dim \mathcal{H} \ge 1$ (`isPureRotation_not_isSmoothPoint`, Proposition 3.1) together with the $\mathcal{H} = \{0\}$ edge-case analysis (`subsingleton_isPureRotation_isSmoothPoint`).
   - Explicit formula for $\Lambda(M_{\phi_{a, U}}, A)$ (`innerLimitSet_blockOp_eq`) and smoothness of every non-rotation element of $M(\mathcal{H})$ (`isSmoothPoint_of_mem_autBlockSet_of_not_isPureRotation`, `isSmoothPoint_iff_not_isPureRotation_of_mem_autBlockSet`, Theorem 1.1).
   - Geometric antipodality characterization of Birkhoff--James orthogonality in $M(\mathcal{H})$ (`birkhoffOrth_blockOp_iff`, Theorem 1.2), its unitary parameter form (`birkhoffOrth_blockOp_iff_unitary`, Corollary 3.2), and orthogonality of $M_{\phi_{a, U}} \perp_B M_{a, -U}$ (`birkhoffOrth_blockOp_neg_unitary`, Corollary 3.3).
6. [`SymmetryPreservation.lean`](Papers/arxiv_2606_18736/SymmetryPreservation.lean):
   - Transitivity of the unitary group on $\partial B$ via Householder reflectors (`exists_unitary_apply_eq`, Lemma 4.1).
   - Absence of left-symmetric points in $M(\mathcal{H})$ (`not_isLeftSymmetricInM`), characterization of right-symmetric points as precisely the pure rotations (`isRightSymmetricInM_iff_isPureRotation`, Theorem 1.3), and absence of symmetric points (`not_isSymmetricInM`, Corollary 4.2) for $\dim \mathcal{H} \ge 1$, together with the $\mathcal{H} = \{0\}$ edge-case analysis (`subsingleton_isSymmetricInM`).
   - Group structure on $\mathrm{Aut}(B)$ (`BallAut`), preservation of pure rotations by bijections preserving $\perp_{\mathrm{Aut}}$ in both directions (`preserves_isPureRotationAut_of_bijective_preservesAutOrthBoth`, Proposition 4.3), and rigidity of inner automorphisms preserving $\perp_{\mathrm{Aut}}$ in both directions (`innerAut_preservesAutOrthBoth_iff`, Theorem 1.4).

## Scope

- Every numbered definition, lemma, proposition, theorem, corollary, and mathematical remark (Remarks 5.1 and 5.3; Remarks 4.4 and 5.4 are expository prose) in `arXiv:2606.18736v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Lemma 2.1 (at $A = 0$), Proposition 3.1 (and the biconditional form of Theorem 1.1), Theorem 1.3 (Part 1), and Corollary 4.2 require $\dim \mathcal{H} \ge 1$ (`[Nontrivial H]`); see `## Formalization Notes` for the exact analysis and formalized counterexamples in the $\mathcal{H} = \{0\}$ (`Subsingleton H`) case.
