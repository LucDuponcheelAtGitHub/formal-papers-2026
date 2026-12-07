# A Reciprocity Theorem of Robinson–Benson–Webb for Finite-Dimensional Symmetric Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shigeo Koshitani, *"A reciprocity theorem of Robinson-Benson-Webb for
finite-dimensional symmetric algebras"* (`arXiv:2605.09380v1`, *Archiv der Mathematik*,
DOI `10.1007/s00013-026-02281-8`).

## Source & Attribution

- **Title**: *A reciprocity theorem of Robinson-Benson-Webb for finite-dimensional symmetric algebras*
- **Author(s)**: Shigeo Koshitani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.09380 (`arXiv:2605.09380v1`); DOI: https://doi.org/10.1007/s00013-026-02281-8; Archiv der Mathematik
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalized definition, intermediate lemma, and theorem (Theorem 1.1, Corollary 1.2,
Section 2 Equations (1)–(4), the two-group Mackey bimodule construction in Section 3 Example 3.1,
and the non-vacuity witness) is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Theorem 1.1**: For an algebraically closed field $k$, finite-dimensional symmetric $k$-algebras
  $A$ and $B$, an $(A, B)$-bimodule $M$ that is finitely generated projective as a left $A$-module
  and as a right $B$-module, a simple right $A$-module $S$ with projective cover $P(S)$, and a
  simple right $B$-module $T$ with projective cover $P(T)$,
  $$[P(T) \mid S \otimes_A M]^B = [P(S) \mid T \otimes_B M^*]^A.$$
- **Corollary 1.2**: Specializing Theorem 1.1 to $A = kG$, $B = kH$, and
  $M = (kG){\downarrow}^{G \times G}_{G \times H}$ for a subgroup $H \le G$ of a finite group $G$
  yields
  $$[P(T) \mid S{\downarrow}_H]^{kH} = [P(S) \mid T{\uparrow}^G]^{kG}.$$
- **Section 2 (Equations (1)–(4))**: Full proof of Theorem 1.1 via projective-free decompositions,
  stable Hom spaces $\underline{\mathrm{Hom}}_R(U, V)$, vanishing of projectively factoring maps
  between simple and projective-free modules (`[Lin18, Corollary 4.13.4]`), stable bimodule
  tensor–Hom adjunction (`[Lin18, Proposition 2.15.5]`), and ordinary bimodule tensor–Hom
  adjunction (`[Lin18, Theorem 2.12.7]`).
- **Section 3 (Example 3.1, Mackey bimodule setup)**: Construction of the $(kG, kH)$-bimodule
  $M = kG \otimes_{kN} kH$ connecting two finite groups $G$ and $H$ along an isomorphism of
  subgroups $N_G \simeq^* N_H$. The specific modular representation-theoretic calculations for
  $G = M_{12}$, $H = \mathrm{SL}_3(3)$, and $p = 3$ in Example 3.1 cite external decomposition
  tables (`[Kos87]`, `[KW99]`, `[NU09]`) and are not separately tabulated; instead, a concrete
  non-vacuity instantiation on nontrivial group algebras over $\overline{\mathbb{Q}}$ is verified.

## Module Structure

- [Papers/arxiv_2605_09380.lean](Papers/arxiv_2605_09380/): Top-level barrel module re-exporting all
  formalized components.
- [SymmetricAlgebra.lean](Papers/arxiv_2605_09380/SymmetricAlgebra.lean): Bimodule $k$-dual $M^* = \mathrm{Hom}_k(M, k)$,
  symmetric $k$-algebras $A \cong A^*$ (Notation 1.4), equivalence with symmetric Frobenius
  functionals, quasi-Frobenius property, symmetry of finite group algebras $kG$, bimodule
  identifications $\mathrm{Hom}_A(M, A) \simeq M^*$ and $\mathrm{Hom}_{B^{\mathrm{op}}}(M, B) \simeq M^*$,
  and projectivity of $M^*$.
- [Adjunction.lean](Papers/arxiv_2605_09380/Adjunction.lean): Balanced tensor–Hom adjunction
  $\mathrm{Hom}_B(U \otimes_A M, V) \simeq_k \mathrm{Hom}_A(U, \mathrm{Hom}_B(M, V))$, evaluation
  equivalence $V \otimes_B M^* \simeq_{A^{\mathrm{op}}} \mathrm{Hom}_B(M, V)$, natural symmetric
  bimodule adjunction
  $\mathrm{Hom}_A(U, V \otimes_B M^*) \simeq_k \mathrm{Hom}_B(U \otimes_A M, V)$, and dimension
  equality (Section 2, Equation (4)).
- [StableHom.lean](Papers/arxiv_2605_09380/StableHom.lean): Submodule $\mathrm{Hom}_R^{\mathrm{pr}}(U, V)$ of maps factoring
  through projective modules, stable Hom quotient $\underline{\mathrm{Hom}}_R(U, V)$, invariance
  under projective direct summands, vanishing of $\mathrm{Hom}_R^{\mathrm{pr}}$ for simple and
  projective-free modules (`[Lin18, Corollary 4.13.4]`), and stable bimodule adjunction
  $\underline{\mathrm{Hom}}_A(U, V \otimes_B M^*) \simeq_k \underline{\mathrm{Hom}}_B(U \otimes_A M, V)$
  (Notation 1.4 and Section 2, Equation (3)).
- [Reciprocity.lean](Papers/arxiv_2605_09380/Reciprocity.lean):
  - Hom-dimension splitting formulas (Section 2, Equations (1) and (2)).
  - Stable Hom-dimension equality (Section 2, Equation (3)).
  - **Theorem 1.1** (`Papers.arxiv_2605_09380.koshitani_reciprocity`).
- [GroupBimodules.lean](Papers/arxiv_2605_09380/GroupBimodules.lean): Restriction $X{\downarrow}_H$, induction
  $Y{\uparrow}^G = Y \otimes_{kH} kG$, the restriction bimodule
  $M = (kG){\downarrow}^{G \times G}_{G \times H}$, and its left/right projectivity for finite $G$.
- [GroupReciprocity.lean](Papers/arxiv_2605_09380/GroupReciprocity.lean): Group-algebra trace $\varphi(x) = x(1)$, bimodule
  dual equivalence $M^* \simeq kG$, tensor identifications for restriction and induction, and
  **Corollary 1.2** (`Papers.arxiv_2605_09380.robinson_benson_webb_reciprocity`).
- [MackeyExample.lean](Papers/arxiv_2605_09380/MackeyExample.lean): Two-group Mackey bimodule $kG \otimes_{kN} kH$
  (Section 3, Example 3.1) and concrete non-vacuity witness over $\overline{\mathbb{Q}}$.

## Formalization Notes

All main results (Theorem 1.1, Corollary 1.2, and Section 2 Equations (1)–(4)) are formalized
directly and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No mathematical errata in the source preprint were encountered. In Section 3 (Example 3.1), the
general two-group Mackey bimodule construction is formalized together with a concrete non-vacuity
witness over $\overline{\mathbb{Q}}$, rather than reproducing the external modular decomposition
tables cited for $M_{12}$ and $\mathrm{SL}_3(3)$.
