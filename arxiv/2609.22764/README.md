# On Intersections of System Normalizers (`arXiv:2609.22764v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Intersections of System Normalizers*
- **Author(s)**: Ting Gong, Yuan Lu, Yong Yang, Michael Ruofan Zeng
- **Copyright**: Copyright © 2026 Ting Gong, Yuan Lu, Yong Yang, Michael Ruofan Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22764 (`arXiv:2609.22764v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of *On Intersections of System Normalizers* (`arXiv:2609.22764v1`) by Ting Gong, Yuan Lu, Yong Yang, and Michael Ruofan Zeng, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper resolves Problem 17.39 of the *Kourovka Notebook* in the negative by constructing, for every odd prime power $q = p^f$ and every integer $m \ge 1$, a finite metabelian group

$$G_{m,q} = \mathsf{V} \rtimes H, \qquad \mathsf{V} = \mathsf{X} \oplus \mathbb{F}_q, \qquad \mathsf{X} = \mathbb{F}_q^m, \qquad H = U \times \langle t \rangle,$$

where $U = \{ u_{\mathbf{b}} : \mathbf{b} \in \mathsf{X} \}$ acts by shear transformations $u_{\mathbf{b}}(\mathbf{x}, z) = (\mathbf{x}, z + \mathbf{b} \cdot \mathbf{x})$ and $t$ acts by scalar inversion $t(\mathbf{v}) = -\mathbf{v}$. The group $G_{m,q}$ has order $2q^{2m+1}$ and trivial hypercenter $Z_\infty(G_{m,q}) = 1$, its Frattini subgroup $\Phi(G_{m,q}) = L = \{ \tau_{(\mathbf{0}, z)} : z \in \mathbb{F}_q \}$ has order $q$, the minimum number of system normalizers of $G_{m,q}$ whose intersection equals $Z_\infty(G_{m,q})$ is $m + 1$, and the minimum number for the Frattini quotient $G_{m,q} / \Phi(G_{m,q})$ is $2$. Fixing $q$ and letting $m \to \infty$ shows that no bound on the required number of system normalizers exists even among finite metabelian groups with fixed Frattini subgroup order $|\Phi(G)| = q$.

## Module Structure & Source Correspondence

| Paper Reference | Mathematical Content | Lean Module & Declarations |
| :--- | :--- | :--- |
| Section 1, Theorem A | Main structural and intersection count theorem for $G_{m,q}$ and $G_{m,q}/\Phi(G_{m,q})$ | [`Papers/arxiv_2609_22764/MainTheorems.lean`](Papers/arxiv_2609_22764/MainTheorems.lean): `paperGroup_thm_A`, `thm_A` |
| Section 1, Corollary | Unboundedness for fixed $\lvert\Phi(G)\rvert = q$, finite solvable groups, and functions of $\lvert\Phi(G)\rvert$ | [`Papers/arxiv_2609_22764/MainTheorems.lean`](Papers/arxiv_2609_22764/MainTheorems.lean): `cor_unbounded_fixed_frattini_card`, `cor_unbounded_solvable`, `cor_unbounded_function_of_frattini_card`, `cor_unbounded` |
| Section 2, Hall Systems | Hall systems $\mathcal{H}$, system normalizers $D(\mathcal{H})$, and existence in finite solvable groups | `PaperLib.GroupTheory.SystemNormalizer.Basic`, `PaperLib.GroupTheory.SystemNormalizer.Solvable`: `Subgroup.IsHallSystem`, `Subgroup.systemNormalizer`, `Subgroup.IsSystemNormalizer`, `Group.minSystemNormalizerInterCount`, `Group.IsSolvable.exists_isHallSystem` |
| Section 2, Order-$2p^r$ Lemma | System normalizers of groups of order $2p^r$ with normal Sylow $p$-subgroup; upper central series stabilization | [`Papers/arxiv_2609_22764/GroupConstruction.lean`](Papers/arxiv_2609_22764/GroupConstruction.lean): `systemNormalizer_iff_of_card_eq_two_mul_prime_pow`, `hypercenter_eq_bot_of_center_eq_bot`, `hypercenter_eq_center_of_center_quotient_eq_bot` |
| Section 3.1, Construction & Affine Lemma | Construction of $\mathsf{X}$, $\mathsf{V}$, $U$, $H$, $G_{m,q}$, $P$; metabelianity, order $2q^{2m+1}$, $Z_\infty(G_{m,q}) = 1$, and $q^{m+1}$ conjugate system normalizers | [`Papers/arxiv_2609_22764/GroupConstruction.lean`](Papers/arxiv_2609_22764/GroupConstruction.lean): `ShearAffineGroup`, `PrimePowField`, `PaperGroup`, `lem_affine`, `lem_affine_primePow` |
| Section 3.1, Minimum Intersection | Kernel dimension lower bound for $\le m$ conjugates and explicit $(m+1)$-tuple upper bound | [`Papers/arxiv_2609_22764/SystemNormalizerIntersection.lean`](Papers/arxiv_2609_22764/SystemNormalizerIntersection.lean): `not_trivial_inter_conj_HSub_of_le`, `exists_conj_HSub_inter_eq_bot`, `prop_minimum`, `prop_minimum_primePow` |
| Section 3.2, Commutator Lemma | Commutator identity $\lbrack u_{\mathbf{b}}, \tau_{(\mathbf{x}, z)} \rbrack = \tau_{(\mathbf{0}, \mathbf{b}\cdot\mathbf{x})}$ and $P' = L \le \Phi(G_{m,q})$ | [`Papers/arxiv_2609_22764/FrattiniQuotient.lean`](Papers/arxiv_2609_22764/FrattiniQuotient.lean): `commutator_uElem_τ`, `lem_commutator`, `lem_commutator_primePow` |
| Section 3.2, Frattini Proposition | Quotient decomposition $G_{m,q}/L \simeq^* B_{m,q} \times U$, $\Phi(Q_{m,q}) = 1$, and $\Phi(G_{m,q}) = L$ of order $q$ | [`Papers/arxiv_2609_22764/FrattiniQuotient.lean`](Papers/arxiv_2609_22764/FrattiniQuotient.lean): `BGroup`, `quotientLSubMulEquiv`, `frattini_BGroup_prod_UAut`, `prop_frattini`, `prop_frattini_primePow` |
| Section 3.2, Quotient Proposition | $Z_\infty(B_{m,q} \times U) = 1 \times U$, classification of the $q^m$ system normalizers $J \times U$, and minimum count $2$ for $G_{m,q}/\Phi(G_{m,q})$ | [`Papers/arxiv_2609_22764/FrattiniQuotient.lean`](Papers/arxiv_2609_22764/FrattiniQuotient.lean): `center_BGroup_eq_bot`, `prop_quotient`, `prop_quotient_primePow` |
| Section 3.2, $m = 1$ Remark & Witnesses | Specialization $m = 1$ ($G_{1,q}$ of order $2q^3$ with $q^2$ system normalizers) and explicit witnesses $G_{1,3}$, $G_{2,3}$ | [`Papers/arxiv_2609_22764/MainTheorems.lean`](Papers/arxiv_2609_22764/MainTheorems.lean): `card_hypercenter_quotient_frattini`, `rem_m1`, `witness_paperGroup_three_one`, `witness_paperGroup_three_two` |

## Formalization Notes

None.
