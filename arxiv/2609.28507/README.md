# A Proof of the Athanasiadis–Chapoton Ordinal-Sum Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Congyi Luo
- **Source**: `arXiv:2609.28507v1` (*A proof of the Athanasiadis–Chapoton ordinal-sum conjecture*, 2026)
- **Entrypoint**: `Papers/arxiv-2609.28507.lean` (`Papers.arxiv_2609_28507`)

## Source & Attribution

- **Title**: *A proof of the Athanasiadis-Chapoton ordinal-sum conjecture*
- **Author(s)**: Congyi Luo
- **Copyright**: Copyright © 2026 Congyi Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28507v1 (`arXiv:2609.28507v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a `sorry`-free Lean 4 formalization of `arXiv:2609.28507v1` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external
pillar assumptions.

All theorems, propositions, lemmas, corollaries, explicit examples, and appendix computations in
Sections 1–5 and Appendices A–B are formalized unconditionally on finite preorders (including
preorders with nontrivial equivalence classes and empty ground sets):

- **Main Theorem 1.1 (`Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_ordinalSum`)**: for arbitrary finite
  preorders $\tau_1, \tau_2$ on disjoint ground sets $A, B$, the $h^*$-polynomial of the polar
  preorder polytope of their ordinal sum $A \oplus_\ell B$ factors as
  $h^*(\mathcal{R}_{\tau_1 \oplus \tau_2}^\vee, t) =
  h^*(\mathcal{R}_{\tau_1}^\vee, t)\, h^*(\mathcal{R}_{\tau_2}^\vee, t)$.
- **Geometric Shear Theorem 1.2 (`Papers.arxiv_2609_28507.ordinalShear_geometric`,
  `Papers.arxiv_2609_28507.image_ordinalShear_smul_freeSum`, `Papers.arxiv_2609_28507.ordinalShearLatticeDilationEquiv`)**: for
  nonempty finite preorders $\tau_1, \tau_2$, the shear
  $\Phi(x, y) = (x + \|y_+\|_\infty \mathbf{1}_A, y)$ is a positively homogeneous piecewise
  unimodular homeomorphism mapping $m(\mathcal{R}_{\tau_1}^\vee \oplus \mathcal{R}_{\tau_2}^\vee)$
  onto $m\mathcal{R}_{\tau_1 \oplus \tau_2}^\vee$ and inducing lattice-point bijections at every
  real dilation scale $m \ge 0$.
- **Ehrhart Rationality and Normalized Volume (`PaperLib.Combinatorics.LatticePolytope`)**:
  general lattice-polytope Ehrhart rationality and the normalized-volume identity
  $\mathrm{Vol}_{\mathbb{Z}}(P) = d!\,\mathrm{vol}_d(P) = h^*(P, 1)$ are proved in Lean with
  standard axioms and specialized to $\mathcal{R}_\tau^\vee$ and $k$-fold ordinal sums
  (Corollary 4.2).
- **Open Conjectures and Problems (Section 5)**: Athanasiadis and Chapoton's opposite-preorder
  conjecture (Conjecture 5.1) and the piecewise-unimodular, combinatorial-mutation, and
  combinatorial-statistic questions (Problems 5.2 and 5.3) are formulated as `Prop` predicates,
  accompanied by unconditional proofs of the ordinal-sum indecomposability reduction, the
  implication from Problem 5.2 to Conjecture 5.1, the total-quotient case of Conjecture 5.1, and
  the explicit Cartesian-product statistic model when equivalence classes are totally ordered.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §1.1 (Polar Preorder Polytope & Ehrhart Series) | `PaperLib.Combinatorics.LatticePolytope.PolarPreorder`, `Papers/arxiv-2609.28507/OrdinalSumOrder.lean` | Definition of $\mathcal{R}_\tau^\vee$, preorder-isomorphism invariance, full-dimensionality, and Ehrhart series rationality |
| §1.1 (Theorem 1.1: Ordinal-Sum Product Formula) | `Papers/arxiv-2609.28507/ProductFormula.lean` | Main Theorem 1.1 ($h^*(\mathcal{R}_{\tau_1 \oplus \tau_2}^\vee, t) = h^*(\mathcal{R}_{\tau_1}^\vee, t)\, h^*(\mathcal{R}_{\tau_2}^\vee, t)$) |
| §1.2 (Theorem 1.2: Geometric Shear) | `Papers/arxiv-2609.28507/OrdinalSumShear.lean` | Free sum, polyhedral-cone piecewise unimodularity, and Theorem 1.2 ($\Phi(m(\mathcal{R}_{\tau_1}^\vee \oplus \mathcal{R}_{\tau_2}^\vee)) = m\mathcal{R}_{\tau_1 \oplus \tau_2}^\vee$ with lattice-point bijections) |
| §2, §2.1, §2.2 (Lemma 2.1, Lemma 2.2, Lemma 2.3, Proposition 2.4) | `Papers/arxiv-2609.28507/MinkowskiGauge.lean` | Spanning simplex & interiority of $0$ (Lemma 2.1), least nonnegative order-reversing majorant $\widehat{z}$ (Lemma 2.2), level-set decomposition into nonempty order ideals (Lemma 2.3), and Minkowski functional formula $\gamma_\tau(z) = \|z_+\|_\infty + \|\widehat{z} - z\|_1$ with integer lattice scales (Proposition 2.4) |
| §3.1–§3.3 (Lemma 3.1, Lemma 3.2, Lemma 3.3, Dual Mutation) | `Papers/arxiv-2609.28507/OrdinalSumShear.lean` | Gauge additivity under $\Phi$ (Lemma 3.1), unimodular cone pieces & $\mathbb{Z}$-lattice bijection (Lemma 3.2), free-sum gauge sublevels (Lemma 3.3), and dual combinatorial mutation realization $\varphi_{w, F} = \Phi$ |
| §4.1, §4.2 (Lemma 4.1, Corollary 4.2) | `Papers/arxiv-2609.28507/ProductFormula.lean`, `Papers/arxiv-2609.28507/OrdinalSumOrder.lean` | Integer-scale shell series $(1 - t)\mathrm{Ehr}_\tau(t)$ (Lemma 4.1), convolution count, associativity of ordinal sum, and $k$-fold $h^*$-polynomial and normalized-volume product formulas (Corollary 4.2) |
| §4.1, §4.3 (Ehrhart Monoid & Two-Chain Example) | `Papers/arxiv-2609.28507/PiecewiseGeometry.lean` | Ehrhart submonoid $S_P$, non-additivity of $\Phi$, and non-affine-equivalence of the two-element chain quadrilateral and diamond |
| §5.1 (Conjecture 5.1: Opposite-Preorder Conjecture) | `Papers/arxiv-2609.28507/ProductFormula.lean`, `Papers/arxiv-2609.28507/OrdinalSumOrder.lean` | Conjecture 5.1 ordinal-sum reduction to indecomposable preorders and unconditional proof for preorders with totally ordered quotient posets |
| §5.1 (Problem 5.2: Opposite-Preorder Geometry) | `Papers/arxiv-2609.28507/PiecewiseGeometry.lean` | Problem 5.2 piecewise-unimodular and mutation predicates, and proof that Problem 5.2 implies Conjecture 5.1 |
| §5.2 (Problem 5.3: Combinatorial Interpretation) | `Papers/arxiv-2609.28507/ProductFormula.lean`, `Papers/arxiv-2609.28507/OrdinalSumOrder.lean` | Problem 5.3 formulation and total-quotient word statistic model |
| Appendix A (Proposition A.1: Single Equivalence Class Simplex) | `Papers/arxiv-2609.28507/SingleClassSimplex.lean` | Simplex $S_d$ of a single equivalence class, half-open fundamental parallelepiped $\Pi \cap \mathbb{Z}^{d+1} = \{(0, k) : 0 \le k \le d\}$, and Proposition A.1 ($h^*(S_d, t) = 1 + t + \cdots + t^d$) |
| Appendix B (Totally Ordered Equivalence Classes) | `Papers/arxiv-2609.28507/OrdinalSumOrder.lean`, `Papers/arxiv-2609.28507/ProductFormula.lean` | Quotient-poset decomposition and explicit $h^*$-polynomial and normalized-volume product formulas for preorders with totally ordered equivalence classes |
