# Ordered Semigroups and Ideal Categories of Principal Ideal Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of P. K. Minnumol and P. G. Romeo, *"Ordered semigroups and ideal categories of principal ideal rings"*, `arXiv:2605.25184` (submitted 2026-05-24).

## Source & Attribution

- **Title**: *Ordered semigroups and ideal categories of principal ideal rings*
- **Author(s)**: P. K. Minnumol, P. G. Romeo
- **Copyright**: Copyright © 2026 P. K. Minnumol, P. G. Romeo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25184 (`arXiv:2605.25184v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Every compiled definition, theorem, proposition, remark, and example of `arXiv:2605.25184` is formalized in Lean 4 and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Section 1 (Preliminaries)**: Ordered semigroups, downward closures, ordered regularity, intra-regularity, ordered inverses, ordered idempotents, group-like, completely regular, and Clifford ordered semigroups, Green's relations and their regular ordered semigroup characterization, inverse transversals, contravariant functors, strict preorder categories, and categories with subobjects.
- **Section 2 (Ordered Semigroup of Ideals of a Principal Ideal Ring)**: The regular ordered semigroup $(\mathcal{I}(R), \cdot, \preccurlyeq)$ of ideals of a commutative principal ideal ring with unity (Theorem 2.1), generator independence of divisibility (Remark 2.2), failure of $\langle a \rangle \langle b \rangle = \langle ab \rangle$ for upper-triangular $2 \times 2$ matrices over a field (Remark 2.3 and Example 2.4), invariance under ring isomorphism (Theorem 2.5), the non-isomorphic fields $\mathbb{R}$ and $\mathbb{Q}$ with isomorphic ideal semigroups (Remark 2.6), the inverse transversal $\{\langle 1 \rangle\}$ (Proposition 2.7), equivalence between von Neumann regularity of $a \in R$ and semigroup regularity of $\langle a \rangle$ (Proposition 2.8), universality of Green's relations $\mathscr{L}, \mathscr{R}, \mathscr{H}, \mathscr{D}, \mathscr{J}$ (Theorem 2.9), all six regularity properties (Theorem 2.10), and the concrete ordered semigroup isomorphisms for $\mathcal{I}(\mathbb{Z})$, $\mathcal{I}(\mathbb{Z}/n\mathbb{Z})$, and $\mathcal{I}(F[x])$ (Examples 2.11–2.13).
- **Section 3 (Category of Ideals of a Principal Ideal Ring)**: The category $\mathbb{I}_R$ of ideals with $R$-linear morphisms, generator characterization of morphisms, and the strict preorder subcategory $\mathcal{P}$ of inclusions making $(\mathbb{I}_R, \mathcal{P})$ a category with subobjects.
- **Section 4 (Correspondence of Ideal Categories and Ordered Semigroup Structures)**: The divisibility strict preorder category $\mathcal{C}$ and the contravariant correspondence functor $F : \mathcal{C} \to \mathbb{I}_R$ mapping divisibility morphisms $A \to B$ to ideal inclusions $j_{(B,A)} : B \to A$.

## Module Structure

| Source Section | Module | Contents |
|:--- |:--- |:--- |
| Section 1.1 | `PaperLib/Algebra/OrderedSemigroup/Basic.lean` | Downward closures, ordered regularity and subclasses, ideals, Green's relations, ordered semigroup homomorphisms and isomorphisms |
| Section 1.1 | `PaperLib/Algebra/OrderedSemigroup/Transversal.lean` | Inverse transversals of regular ordered semigroups and universality of Green's relations under an absorbing top element |
| Sections 1.3, 3, 4 | `Papers/arxiv_2605_25184/CategoryCorrespondence.lean` | Contravariant functors, categories with subobjects, $(\mathbb{I}_R, \mathcal{P})$, divisibility category $\mathcal{C}$, and correspondence functor $F : \mathcal{C} \to \mathbb{I}_R$ |
| Section 2 (Main Results) | `Papers/arxiv_2605_25184/IdealSemigroup.lean` | Regular ordered semigroup $\mathcal{I}(R)$, Theorems 2.1, 2.5, 2.9, 2.10, Propositions 2.7–2.8, and Remark 2.2 |
| Sections 1.1, 2 (Examples) | `Papers/arxiv_2605_25184/Examples.lean` | Example 1.2 ($\mathbb{N}$), Remark 2.3 / Example 2.4 ($2 \times 2$ upper-triangular matrices), Remark 2.6 ($\mathbb{R}$ vs $\mathbb{Q}$), and Examples 2.11–2.13 ($\mathbb{Z}$, $\mathbb{Z}/n\mathbb{Z}$, $F[x]$) |
| Umbrella | `Papers/arxiv_2605_25184.lean` | Re-exports all formalization modules for `arXiv:2605.25184` |
