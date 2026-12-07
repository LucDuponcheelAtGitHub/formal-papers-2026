# A Generalisation of the Burau Representation and Groups $G_n^3$ for Classical Braids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vassily Olegovich Manturov and Igor Mikhailovich Nikonov, *"A
generalisation of the Burau representation and groups $G_{n}^{3}$ for classical braids"*,
`arXiv:2602.07890v1` (submitted 8 February 2026).

## Source & Attribution

- **Title**: *A generalisation of the Burau representation and groups $G_{n}^{3}$ for classical braids*
- **Author(s)**: Vassily Olegovich Manturov, Igor Mikhailovich Nikonov
- **Copyright**: Copyright © 2026 Vassily Olegovich Manturov, Igor Mikhailovich Nikonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07890 (`arXiv:2602.07890v1`, formalized version `arXiv:2602.07890v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, corollary, theorem, explicit matrix calculation, and remark in the
compiled preprint (`gnk2.tex`, lines 1–225) is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Modified configuration group $\hat{G}_n^3$ and braid group homomorphism**: Definition 1,
  the permutation action and semidirect product $\Sigma_n \ltimes \hat{G}_n^3$, Proposition 1
  ($\phi_n \colon B_n \to \Sigma_n \ltimes \hat{G}_n^3$), and Corollary 1
  ($\phi_n \colon PB_n \to \hat{G}_n^3$).
- **Linear representation on ordered strand pairs**: the universal Laurent polynomial ring
  $A = \mathbb{Z}[t_1^{\pm 1}, \dots, t_n^{\pm 1}, s_1^{\pm 1}, \dots, s_n^{\pm 1}]$, the free
  $A$-module $V$ of rank $n(n - 1)$ spanned by $x_{ij}$ ($i \ne j$), the operators $\rho_{ijk}$,
  Theorem 1 ($\hat{G}_n^3 \to \mathrm{End}_A(V)$), Corollary 2
  ($\rho \circ \phi_n \colon PB_n \to \mathrm{End}_A(V)$), specialization to arbitrary commutative
  rings, and Remark 1 ($V_{\mathbb{R}} = V_{\mathrm{sym}} \oplus V_{\mathrm{alt}}$,
  non-invariance of $V_{\mathrm{sym}}$, and distinction from direct-sum extensions).
- **Detection of Bigelow's Burau-kernel braid (Examples 1 and 2)**: unconditional proofs under standard
  Lean axioms that Bigelow's 5-strand pure braid $\beta \in PB_5$ and its 6-strand
  inclusion in $PB_6$ lie in the kernel of both the unreduced and reduced Burau representations over
  every commutative ring while evaluating to $-399$ at the $(x_{12}, x_{12})$ matrix entry under the
  paper's specializations, establishing that $\rho \circ \phi_5(\beta) \ne 1$ in $M_{20}(A)$ and
  $\rho \circ \phi_6(\beta) \ne 1$ in $M_{30}(A)$. Example 2 also refers in passing to an
  unpublished private communication of Liu Yangzhou (`[11]`) concerning an external virtual-braid
  representation from `[9]` that is neither defined nor proved in this preprint.

## Formalization Notes

None.

## Section-to-Module Mapping

| Paper Section (`gnk2.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Abstract & Section 1 (lines 30–59) | `Papers/arxiv_2602_07890/Examples.lean` | `exists_pureBraid_five_mem_ker_burau_not_mem_ker_universalPureBraidRep`, `not_ker_burau_le_ker_universalPureBraidRep_five` |
| Section 2: Definition 1, Eqs. (1)–(4), Proposition 1, Corollary 1 (lines 62–137) | `Papers/arxiv_2602_07890/ModifiedG3Group.lean` | `DistinctTriple`, `G3Hat`, `g3HatGen`, `G3Hat.lift`, `g3HatPermAut`, `PermSemidirectG3Hat`, `permSemidirectG3HatMulEquiv`, `phiHom`, `purePhiHom` |
| Section 2: Theorem 1, Corollary 2, Remark 1 (lines 139–164, 181–185) | `Papers/arxiv_2602_07890/Representation.lean` | `OrderedStrandPair`, `card_orderedStrandPair`, `rhoEnd`, `g3HatRepEnd`, `g3HatRepGL`, `LaurentRing`, `LaurentModule`, `finrank_laurentModule`, `universalG3HatRepEnd`, `universalG3HatModuleRep`, `universalPureBraidRepEnd`, `universalPureBraidRepGL`, `universalPureBraidModuleRep`, `laurentEval`, `symSubspace`, `altSubspace`, `isCompl_symSubspace_altSubspace`, `directSumG3HatRepEnd`, `exists_realG3HatRepEnd_ne_directSum` |
| Section 2: Examples 1–2, Burau kernel membership (lines 165–180) | `Papers/arxiv_2602_07890/BigelowBurau.lean` | `bigelowPsi1`, `bigelowPsi2`, `bigelowBraid`, `bigelowPureBraid`, `bigelowPureBraidSix`, `burau_five_bigelowBraid`, `reducedBurau_four_bigelowBraid`, `burau_six_bigelowBraidSix`, `reducedBurau_five_bigelowBraidSix` |
| Section 2: Examples 1–2, corner matrix evaluations & non-identity (lines 165–180) | `Papers/arxiv_2602_07890/Examples.lean` | `example1_end_corner_entry`, `example1_matrix_corner_entry`, `universalPureBraidRepGL_five_bigelow_ne_one`, `universalPureBraidRepEnd_five_bigelow_ne_one`, `not_injective_burau_five`, `example2_end_corner_entry`, `example2_matrix_corner_entry`, `universalPureBraidRepGL_six_bigelow_ne_one`, `universalPureBraidRepEnd_six_bigelow_ne_one` |
| Paper umbrella | `Papers/arxiv_2602_07890.lean` | Re-exports all modules under `namespace Papers.arxiv_2602_07890` |
