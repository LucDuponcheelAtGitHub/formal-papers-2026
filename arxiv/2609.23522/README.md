# Universal Enveloping Algebras of Hom-Lie Algebras with α-Derivations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zhangqiuyu Jiang, Chuangchuang Kang, and Jiafeng Lü**, *Universal Enveloping Algebras of Hom-Lie Algebras with $\alpha$-Derivations* (`arXiv:2609.23522`).

## Source & Attribution

- **Title**: *Universal Enveloping Algebras of Hom-Lie Algebras with $\alpha$-Derivations*
- **Author(s)**: Zhangqiuyu Jiang, Chuangchuang Kang, Jiafeng Lü
- **Copyright**: Copyright © 2026 Zhangqiuyu Jiang, Chuangchuang Kang, Jiafeng Lü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23522 (`arXiv:2609.23522v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and examples from the compiled paper (`arXiv:2609.23522`, submitted 2026-09-20) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic assumptions or omitted sections:

1. **Hom-Lie and Hom-Associative Algebras with $\alpha$-Derivations (Section 2)**:
   - Multiplicative and non-multiplicative Hom-Lie and Hom-nonassociative algebras, Hom-associative algebras, $\alpha$-derivations, and Hom-ideals with quotient structures.
   - Semidirect/direct-sum Hom-nonassociative and Hom-Lie algebras on $A \oplus A$ and $\mathfrak{g} \oplus \mathfrak{g}$, Yau twisting of ordinary Lie and nonunital associative algebras with derivations, and the concrete regular 3-dimensional twisted Heisenberg Hom-Lie algebra with $\alpha$-derivation.
   - Hom-modules, Hom-Lie modules, left Hom-associative modules, the categories $\mathbf{HomLieDer}_\alpha$ and $\mathbf{HomAsDer}_\alpha$, and the commutator functor $HLie_{\mathrm{Der}_\alpha} : \mathbf{HomAsDer}_\alpha \to \mathbf{HomLieDer}_\alpha$.
2. **Free Hom-Algebras, Universal Enveloping Algebras, and Left Adjunction (Section 3)**:
   - Planar binary $n$-trees $T_n$, weighted $n$-trees $T_n^{\mathrm{wt}}$ with grafting $\vee$ and root-weight shifts $\tau[m]$, recursive tree evaluation $(a_1 \cdots a_n)_\tau$, and the free non-multiplicative Hom-nonassociative algebra $F_{\mathrm{HNAs}}(V) = \bigoplus_{n \ge 1} \bigoplus_{\tau \in T_n^{\mathrm{wt}}} V^{\otimes n}_\tau$ with its universal property.
   - Iterated multiplicative ideals $M_1, M_{n+1}, M_\infty$, the free multiplicative Hom-nonassociative algebra $\mathcal{F}_{\mathrm{m}}(V) = F_{\mathrm{HNAs}}(V) / M_\infty$, and the unique extension $\widehat{d}$ of an $\alpha$-derivation $d$ to $\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$.
   - Stability of the Hom-associativity and bracket-commutator ideal $I = \langle S_{\mathrm{as}} \cup S_{\mathrm{br}} \rangle$ under $\alpha_{\mathrm{m}}$ and $\widehat{d}$, the universal enveloping Hom-associative algebra $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U) = \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) / I$, its universal property and uniqueness up to unique isomorphism, and the left adjunction $\mathcal{U}_{\mathrm{m},\mathrm{Der}_\alpha} \dashv HLie_{\mathrm{Der}_\alpha}$.
3. **Untwisting, Regular Comparison Isomorphism, and Poincaré–Birkhoff–Witt Theorem (Section 4)**:
   - Untwisting regular Hom-Lie and Hom-associative algebras with $\alpha$-derivations into ordinary Lie and nonunital associative algebras with derivations, together with preservation of regularity on $\mathcal{U}_{\mathrm{m}}(\mathfrak{g})$.
   - The classical nonunital universal enveloping algebra $\mathcal{U}^+(L) = T^+(L)/J_0$, its nonunital universal property, identification with the augmentation ideal of $\mathcal{U}(L)$, lifted automorphisms $\widetilde{\alpha}$ and derivations $\widetilde{\delta}$, and the Yau twist $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$.
   - The unique canonical isomorphism $\Phi : (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U) \xrightarrow{\sim} \mathcal{U}^+(\mathfrak{g}_0)^\alpha$ in $\mathbf{HomAsDer}_\alpha$ and its untwisted counterpart $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \ast, \Delta_U) \xrightarrow{\sim} (\mathcal{U}^+(\mathfrak{g}_0), \cdot, \widetilde{\delta})$.
   - Preservation of the transported PBW filtration $\{F_p \mathcal{U}_{\mathrm{m}}(\mathfrak{g})\}_{p \ge 0}$ under $\alpha_U$, $\Delta_U$, and $D_U$, the graded nonunital algebra isomorphism $\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \ast) \cong S^+(\mathfrak{g}_0)$, the positive-length ordered $\ast$-monomial PBW basis $\iota_U(x_{i_1}) \ast \cdots \ast \iota_U(x_{i_r})$ ($r \ge 1,\ 1 \le i_1 \le \cdots \le i_r \le n$) when $\mathfrak{g}$ is finite-dimensional, the specialization to involutive Hom-Lie algebras, and concrete non-commutativity and basis verification on the 3-dimensional Heisenberg Hom-Lie algebra.

All paper-specific declarations are placed inside `namespace Papers.arxiv_2609_23522` and re-exported by the top-level module `Papers/arxiv_2609_23522.lean`.

## Module Structure

| Source section | Lean module | Summary |
|:--- |:--- |:--- |
| Section 2 (`§2.1–§2.3`) | `Papers/arxiv_2609_23522/Preliminaries.lean` | Hom-Lie and Hom-(non)associative algebras with $\alpha$-derivations, direct sums, Yau twists, 3D Heisenberg example, Hom-Lie/Hom-associative modules, categories $\mathbf{HomLieDer}_\alpha$ and $\mathbf{HomAsDer}_\alpha$, and commutator functor $HLie_{\mathrm{Der}_\alpha}$ |
| Section 3 (`§3.1–§3.2`, Lemma 3.6) | `Papers/arxiv_2609_23522/FreeHomAlgebra.lean` | Planar and weighted binary trees, tree evaluation, $F_{\mathrm{HNAs}}(V)$, multiplicative ideals $M_n$ and $M_\infty$, $\mathcal{F}_{\mathrm{m}}(V)$, unique $\alpha_{\mathrm{m}}$-derivation extension $\widehat{d}$, and two-sided ideal closure |
| Section 3 (`§3.3–§3.4`) & Lemma 4.6 | `Papers/arxiv_2609_23522/EnvelopingAlgebra.lean` | Defining ideal $I$ stability, $\mathcal{U}_{\mathrm{m}}(\mathfrak{g})$, canonical morphism $\iota_U$, universal property (`thm:main`), uniqueness up to isomorphism, functor adjunction $\mathcal{U}_{\mathrm{m},\mathrm{Der}_\alpha} \dashv HLie_{\mathrm{Der}_\alpha}$, and regularity of $\alpha_U$ |
| Section 4 (`§4.2–§4.3` classical core) | `Papers/arxiv_2609_23522/NonUnitalEnveloping.lean` | Positive tensor algebra $T^+(L)$, $\mathcal{U}^+(L) = T^+(L)/J_0$, nonunital universal property, augmentation-ideal equivalence, and lifted automorphisms $\widetilde{\alpha}$ and derivations $\widetilde{\delta}$ |
| Section 4 (`§4.3`, Lemma 4.9) | `Papers/arxiv_2609_23522/NonUnitalPBW.lean` | Nonunital algebra filtrations, associated graded nonunital algebras, positive symmetric algebra $S^+(L)$, and classical PBW theorem for $\mathcal{U}(L)$ and $\mathcal{U}^+(L)$ |
| Section 4 (`§4.1–§4.2`) | `Papers/arxiv_2609_23522/Untwisting.lean` | Untwisting regular Hom-Lie and Hom-associative algebras with $\alpha$-derivations, filtration preservation on $\mathcal{U}^+(L)$, and Yau twist $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ (`prop:classical-yau-twist`) |
| Section 4 (`§4.2–§4.3`, Theorems 4.8 & 4.10) | `Papers/arxiv_2609_23522/RegularPBW.lean` | Canonical regular comparison isomorphism (`thm:regular-comparison`), PBW filtration invariance under $\alpha_U, \Delta_U, D_U$, $\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \ast) \cong S^+(\mathfrak{g}_0)$, ordered $\ast$-monomial PBW basis (`cor:regular-pbw`), involutive case, and 3D Heisenberg verification |
| Umbrella | `Papers/arxiv_2609_23522.lean` | Public re-export of all modules for `arXiv:2609.23522` |
