# On the denseness of distal points (`arXiv:2607.26446v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Su Gao, Hanfeng Li, and Ruiwen Li, *On the denseness of distal points* (`arXiv:2607.26446v1`), inside `namespace Papers.arxiv_2607_26446` across the 10 modules under `Papers/arxiv_2607_26446/`.

## Formalization Notes

The notes below record statement discrepancies observed when formalizing Su Gao, Hanfeng Li, and Ruiwen Li, *On the denseness of distal points* (`arXiv:2607.26446v1`, `DistalDenseVer1.tex`).

### 1. $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ and $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ are $2$-step solvable (metabelian), not $2$-step nilpotent

- **Source locations (`arXiv:2607.26446v1`, `DistalDenseVer1.tex`)**:
  - Abstract (line 355): *"These characterizations allow us to construct $2$-step nilpotent groups for which the answers to the Xu-Ye question differ."*
  - Section 1, Introduction (line 392): *"we construct two examples of countable $2$-step nilpotent groups $G_1$ and $G_2$"*
  - Section 4, Introduction (line 663): *"two examples of countable 2-step nilpotent groups $G_1$ and $G_2$"*
  - Section 4, Example 4.6 (line 815): *"Denote by $G_1$ the semidirect product $\mathbb{Q}\rtimes G$. It is easily checked that $G_1$ is 2-step nilpotent."*
  - Section 5, Example 5.13 (lines 999–1000): *"Denote by $G_2$ the semidirect product $\mathbb{Q}\rtimes \mathbb{Q}^*$. It is easily checked that $G_2$ is 2-step nilpotent."*
- **Mathematical note**:
  For any prime $p$, let $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ (`ExampleG1 p`) and $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ (`ExampleG2`), where units act on $(\mathbb{Q}, +)$ by rational multiplication.
  1. **Trivial center and non-nilpotency**: If $(q, r) \in Z(G_i)$, commuting with $(1, 1) \in \mathbb{Q} \rtimes \{1\}$ forces $r \cdot 1 = 1$, hence $r = 1$; commuting with $(0, -1)$ (noting $-1 \in \mathbb{Z}_{(p)}^\times \le \mathbb{Q}^\times$) forces $-q = q$, hence $q = 0$. Therefore $Z(G_1) = \{1\}$ and $Z(G_2) = \{1\}$. Because every nontrivial nilpotent group has a nontrivial center, neither $G_1$ nor $G_2$ is nilpotent of any step.
  2. **Exact repair ($2$-step solvability / metabelianity)**: The quotient $G_i / \mathbb{Q}$ is abelian, so $[G_i, G_i] \le \mathbb{Q}$, and since $\mathbb{Q}$ is abelian, the second derived subgroup satisfies $[ [G_i, G_i], [G_i, G_i] ] = \{1\}$. Thus both $G_1$ and $G_2$ are $2$-step solvable (metabelian). All dynamical and radical results established in the paper for $G_1$ and $G_2$ (that neither is MAP, that distal points are dense in $(2^{G_1}, G_1)$, and that the point-distal radical of $G_2$ is $\mathbb{Q}$ so distal points are not dense in $(2^{G_2}, G_2)$) remain completely valid with "$2$-step nilpotent" replaced by "$2$-step solvable (metabelian)".
- **Formalized counterexamples and repairs (`Papers/arxiv_2607_26446/Examples.lean`)**:
  - `center_exampleG1_eq_bot` and `not_isNilpotent_exampleG1`: for every prime $p$, `Subgroup.center (ExampleG1 p) = ⊥` and `¬ Group.IsNilpotent (ExampleG1 p)`.
  - `derivedSeries_exampleG1_two` and `isSolvable_exampleG1`: `Subgroup.derivedSeries (ExampleG1 p) 2 = ⊥` and `Group.IsSolvable (ExampleG1 p)`.
  - `center_exampleG2_eq_bot` and `not_isNilpotent_exampleG2`: `Subgroup.center ExampleG2 = ⊥` and `¬ Group.IsNilpotent ExampleG2`.
  - `derivedSeries_exampleG2_two` and `isSolvable_exampleG2`: `Subgroup.derivedSeries ExampleG2 2 = ⊥` and `Group.IsSolvable ExampleG2`.

## Source & Attribution

- **Title**: *On the denseness of distal points*
- **Author(s)**: Su Gao, Hanfeng Li, Ruiwen Li
- **Copyright**: Copyright © 2026 Su Gao, Hanfeng Li, Ruiwen Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26446 (`arXiv:2607.26446v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and concrete group example in `arXiv:2607.26446v1` is formalized inside `namespace Papers.arxiv_2607_26446`.

- **Open questions and formalization notes**: `Question 5.12` in the paper (asking whether a trivial point-distal radical implies denseness of distal points in $(2^G, G)$) is explicitly left open in the source text and not claimed here. The source preprint's assertions that $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ and $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ are $2$-step nilpotent are false because $-1$ inverts $\mathbb{Q}$ and yields trivial centers; `Examples.lean` proves non-nilpotency counterexamples and verifies the sharp $2$-step solvable (metabelian) replacement (`Subgroup.derivedSeries _ 2 = ⊥`). See `## Formalization Notes`.

## Module Map

| Module | Contents | Axiom Scope |
|:--- |:--- |:--- |
| `Papers.arxiv_2607_26446.Defs` | Bernoulli right-shifts $(2^G, G)$, syndetic/thick sets, uniform recurrence, distality, IP/IP\*/TIP\*, $\Delta/\Delta^*$/T$\Delta^*$, almost automorphic points, MAP/MinAP, action predicates | Standard Lean axioms |
| `Papers.arxiv_2607_26446.IPStarRecurrence` | Section 2 Auslander–Ellis corollary, IP\*-recurrence equivalence, Ramsey/filter properties, TIP\* characterization in $(2^G, G)$ | Standard Lean axioms |
| `Papers.arxiv_2607_26446.AlmostAutomorphic` | Section 3 $\Delta$-set Ramsey property, $\Delta^*$-recurrence $\iff$ almost automorphy, T$\Delta^*$ characterization, Flor's equicontinuous separation, Theorem 1.3 (`dense_isAlmostAutomorphicPt_iff_isMAP`) | Standard Lean axioms |
| `Papers.arxiv_2607_26446.ZeroDimExtension` | Section 4 orbit-avoiding zero-dimensional inverse-limit extension and unique-preimage distal lifting | Standard Lean axioms |
| `Papers.arxiv_2607_26446.DistalDenseness` | Section 4 six-way equivalence (`tfae_dense_isDistalPoint_shiftSpace`) and Theorem 1.4 (`dense_isDistalPoint_bernoulliShift_iff`) | Standard Lean axioms |
| `Papers.arxiv_2607_26446.PointDistalRadical` | Section 5 $\mathrm{Hom}(H, \Gamma)$ conjugation action, $G$-point-distal/distal/Bohr kernels and radicals, trivial actions on strictly AI flows, Theorem 1.5 (`pointDistalRadical_eq_bot_of_dense_isDistalPoint`) | Standard Lean axioms + `PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor` |
| `Papers.arxiv_2607_26446.Examples` | Semidirect products $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ and $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$, Abels' $p$-adic solenoid action on $G_1$, non-MAP proofs, radical of $G_2$, non-nilpotency counterexamples, and 2-step solvable repairs | Standard Lean axioms + `PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor` |
| `Papers.arxiv_2607_26446.RelatedResults` | Section 6 subgroup and finite-index extension closure (`dense_isDistalPoint_bernoulliShift_of_finiteIndex`), $\mathbb{F}_\omega$ quotient counterexample, Theorem 1.7 (`thm_main4`), and $\mathrm{Alt}(\mathbb{N})$ MinAP proof | Standard Lean axioms + `PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor` |
| `Papers.arxiv_2607_26446.HallGroup` | Direct-limit tower construction, simplicity, local finiteness, finite-group embedding universality, and ultrahomogeneity of Hall's group $\mathbb{H}$ | Standard Lean axioms |
| `Papers.arxiv_2607_26446.MinAPExamples` | Proper inclusion $\mathrm{MAP} \subsetneq \mathcal{G}$, extension non-closure via $G_2$, and MinAP / Bernoulli-shift theorems for Tarski monsters, Hall's group $\mathbb{H}$, $\mathrm{SL}(n, K)$, and $\mathrm{PSL}(n, K)$ | Standard Lean axioms + `PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor` |

Supporting paper-independent dynamics foundations reside in `PaperLib.Dynamics.Minimal.StrictlyAI` (under standard Lean axioms) and `PaperLib.Dynamics.Topological.Minimal.VeechStructure` (containing the Veech–Ellis structure megatheorem and unmarked base/sharpness results).

## Main Results Correspondence

- **Theorem 1.3 & Section 3 (`dense_isAlmostAutomorphicPt_iff_isMAP`, `thm_sec3_map_tfae`)**: Equivalence of maximal almost periodicity, existence of a totally bounded left-invariant metric, and denseness of almost automorphic points in $(2^G, G)$ for countable discrete groups.
- **Theorem 1.4 & Section 4 (`dense_isDistalPoint_bernoulliShift_iff`, `tfae_dense_isDistalPoint_shiftSpace`)**: Equivalence of denseness of distal points in $(A^G, G)$ ($|A| \ge 2$) with admitting an effective point-distal continuous action on a compact metrizable space (and minimal zero-dimensional actions with a trivial-stabilizer distal point).
- **Theorem 1.5 & Section 5 (`pointDistalRadical_eq_bot_of_dense_isDistalPoint`, `trivial_action_of_isPointDistal_of_pointDistalKernel_eq`)**: Triviality of the point-distal radical whenever distal points are dense in $(2^G, G)$.
- **Examples $G_1$ and $G_2$ (`dense_isDistalPoint_exampleG1`, `not_isMAP_exampleG1`, `pointDistalRadical_exampleG2_eq_normalQ`, `not_dense_isDistalPoint_exampleG2`, `not_isMAP_exampleG2`)**: Two countable $2$-step solvable (metabelian, non-nilpotent — see `## Formalization Notes`) non-MAP groups separating denseness of distal points from non-denseness, demonstrating proper inclusion $\mathrm{MAP} \subsetneq \mathcal{G}$ (`exists_not_isMAP_and_dense_isDistalPoint`) and failure of closure under group extensions (`exists_group_extension_not_dense_isDistalPoint`).
- **Theorem 1.7 & Section 6 (`dense_isDistalPoint_bernoulliShift_subgroup`, `dense_isDistalPoint_bernoulliShift_of_finiteIndex`, `exists_quotient_not_dense_isDistalPoint`, `thm_main4`)**: Closure under subgroups and finite-index extensions, failure under quotients via $\mathbb{F}_\omega \twoheadrightarrow \mathrm{Alt}(\mathbb{N})$, equivalence of `IsMinAP G` with having only trivial distal/almost automorphic points $\{\overline{0}, \overline{1}\}$, and MinAP proofs for Tarski monster groups, $\mathrm{Alt}(\mathbb{N})$, Hall's group $\mathbb{H}$, $\mathrm{SL}(n, K)$, and $\mathrm{PSL}(n, K)$ ($n \ge 2$, $K$ infinite).
