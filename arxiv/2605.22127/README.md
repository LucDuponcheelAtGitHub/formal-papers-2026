# Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral Groups (`arXiv:2605.22127v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral Groups* by Venkata Subbaiah Yerrapati, Rahul Dixit, and Ajay Kumar Shukla (`arXiv:2605.22127v1`).

All compiled definitions, preliminaries, propositions, lemmas, theorems, corollaries, examples, and the closing remark in `main.tex` (`arXiv:2605.22127v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with disproofs and repairs for the transposed reflection entries in Example 2.5 (Table 1; see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral Groups*
- **Author(s)**: Venkata Subbaiah Yerrapati, Rahul Dixit, Ajay Kumar Shukla
- **Copyright**: Copyright © 2026 Venkata Subbaiah Yerrapati, Rahul Dixit, Ajay Kumar Shukla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22127 (`arXiv:2605.22127v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Transposed reflection entries in Example 2.5 (Table 1, `main.tex:289-290`, `arXiv:2605.22127v1`)**:
   In Table 1 for $D_3 = \langle r, s \mid r^3 = s^2 = 1,\, srs = r^{-1}\rangle$, the reflection elements in $S_{\sigma_4}$ and $S_{\sigma_5}$ are transposed:
   - For $\sigma_4$ ($\phi(r) = r^2$, $\phi(s) = sr = r^2 s$), $\sigma_4(rs) = rs = (rs)^{-1}$ whereas $\sigma_4(r^2 s) = s \neq r^2 s$, so $S_{\sigma_4} = \{e, r, r^2, rs\}$ rather than $\{e, r, r^2, r^2 s\}$.
   - For $\sigma_5$ ($\phi(r) = r^2$, $\phi(s) = sr^2 = rs$), $\sigma_5(r^2 s) = r^2 s = (r^2 s)^{-1}$ whereas $\sigma_5(rs) = s \neq rs$, so $S_{\sigma_5} = \{e, r, r^2, r^2 s\}$ rather than $\{e, r, r^2, rs\}$.
   Both counts remain $m_{\sigma_4} = m_{\sigma_5} = 4$, so $T(D_3) \ge m_\sigma$ (`main.tex:294`) is unaffected. Public standard-Lean-axioms disproofs (`Papers.arxiv_2605_22127.d3AutSigma4_table_entry_false`, `Papers.arxiv_2605_22127.d3AutSigma5_table_entry_false`) and repaired characterizations (`Papers.arxiv_2605_22127.twistedInvolutionSet_d3AutSigma4`, `Papers.arxiv_2605_22127.twistedInvolutionSet_d3AutSigma5`) are formalized in [`ExamplesAndErrata.lean`](Papers/arxiv_2605_22127/ExamplesAndErrata.lean).
2. **Notation conventions inside proofs**:
   - In the proof of Proposition 1.7 (`main.tex:185`), the closing sentence writes $b$ in place of $x_2$; the stated inequality (`main.tex:167`) is formalized in `Papers.arxiv_2605_22127.gcd_add_gcd_le_add_gcd`.
   - In the proof of Lemma 2.3 (`main.tex:253-266`), the parameter roles $(a, b)$ of $\varphi_{a,b}$ are swapped relative to Lemma 1.5 (`main.tex:128`); [`DihedralAutomorphisms.lean`](Papers/arxiv_2605_22127/DihedralAutomorphisms.lean) uniformly follows Lemma 1.5 via `dihedralAutParam`.

## Module Overview

- [`Papers/arxiv_2605_22127.lean`](Papers/arxiv_2605_22127/) — Root export module for `Papers.arxiv_2605_22127`.
- [`Defs.lean`](Papers/arxiv_2605_22127/Defs.lean) — Twisted involution sets `S_α` and counts `m_α`, character degree sum `T(G)`, isomorphism invariance, Frobenius-Schur indicator formula (Eq. (1.1)) and trichotomy, Section 1 `gcd`/`lcm` inequalities, prime and prime-square abelianity, character degree preliminaries, and `abelian_twistedInvolutionCount_le_characterDegreeSum`.
- [`DihedralAutomorphisms.lean`](Papers/arxiv_2605_22127/DihedralAutomorphisms.lean) — Characterization of `Aut(D_l)` (`l ≥ 3`), degrees of irreducible complex representations of `D_l`, exact formula `T(D_l) = m_e`, exact `m_{f_{a,b}}` count, `m_e ≥ m_σ`, and `T(D_l) ≥ |S_α|`.
- [`OrderTwoPrime.lean`](Papers/arxiv_2605_22127/OrderTwoPrime.lean) — Classification of finite groups of order `2p` (`p` prime) as cyclic `ℤ_{2p}` or dihedral `D_p`.
- [`ExamplesAndErrata.lean`](Papers/arxiv_2605_22127/ExamplesAndErrata.lean) — Example 2.5 (Table 1) automorphisms of `D_3`, disproofs and repairs for `σ₄` and `σ₅`, irreducible representation degree counts and `T(D_3) = 4`, the `ℤ_3` counterexample (`m_e = 1 ≠ 3 = T(ℤ_3)`), and non-vacuity witnesses.
- [`MainTheorem.lean`](Papers/arxiv_2605_22127/MainTheorem.lean) — Main theorem (`final_theorem`, covering `|G| ∈ {2p, p, p²}`), closing remark (`remark_finite_abelian_and_ne_in_general`), and joint non-vacuity witnesses across all order cases.

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2605_22127`) |
| :--- | :--- |
| Eq. (1.1) & Frobenius–Schur (`L83-87`) | `frobeniusSchurIndicatorRow_eq_inv_mul_sum`, `frobeniusSchurIndicatorRow_trichotomy`, `card_identity_involutions_eq_sum_frobeniusSchur` |
| Def. 1.9 & notation `S_σ`, `m_σ`, `T(G)` (`L80-82, L103, L200-203`) | `twistedInvolutionSet`, `twistedInvolutionCount`, `characterDegreeSum` |
| Proposition 1.1 (`L111-113`) | `isCyclic_of_card_eq_prime` |
| Corollary 1.2 (`L114-116`) | `isMulCommutative_of_card_eq_prime` |
| Proposition 1.3 (`L117-119`) | `isMulCommutative_of_card_eq_prime_sq` |
| Proposition 1.4 (`L121-123`) | `mulEquiv_zmod_or_dihedralGroup_of_card_eq_two_mul_prime`, `isMulCommutative_or_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime` |
| Lemma 1.5 (`L127-129`) | `dihedralAutParam`, `dihedralAutEquiv`, `automorphism_characterization_of_dihedralGroup` |
| Lemma 1.6 (`L156-165`) | `add_le_lcm_add_gcd` |
| Proposition 1.7 (`L166-186`) | `gcd_add_gcd_le_add_gcd` |
| Proposition 1.8 (`L187-199`) | `gcd_pred_succ_eq` |
| Proposition 1.10 (`L204-206`) | `card_irreducibleCharacters_eq_card_conjClasses` |
| Proposition 1.11 (`L207-209`) | `characterDegree_eq_one_of_abelian`, `irrep_finrank_eq_one_of_abelian` |
| Proposition 1.12 (`L210-216`) | `degrres_irr_of_dihedral_even`, `degrres_irr_of_dihedral_odd` |
| Corollary 1.13 (`L218-220`) | `characterDegreeSum_dihedralGroup` |
| Lemma 2.1 (`L225-242`) | `twistedInvolutionCount_one_dihedralGroup` |
| Lemma 2.2 (`L244-246`) | `characterDegreeSum_eq_twistedInvolutionCount_one_dihedralGroup` |
| Lemma 2.3 (`L248-267`) | `twistedInvolutionCount_dihedralAutParam`, `twistedInvolutionCount_le_one_dihedralGroup` |
| Corollary 2.4 (`L270-272`) | `twistedInvolutionCount_le_characterDegreeSum_dihedralGroup`, `card_twistedInvolutionSet_le_characterDegreeSum_dihedralGroup` |
| Example 2.5 (Table 1, `L273-295`) | `d3AutE`..`d3AutSigma5`, `d3Aut_exhaustive`, `twistedInvolutionSet_d3Aut*`, `d3AutSigma4_table_entry_false`, `d3AutSigma5_table_entry_false`, `irreducibleCharacter_degrees_dihedralThree`, `characterDegreeSum_dihedralThree`, `twistedInvolutionCount_le_characterDegreeSum_dihedralThree` |
| Lemma 2.6 (`L296-301`) | `abelian_twistedInvolutionCount_le_characterDegreeSum` |
| Theorem 2.7 (`L302-320`) | `final_theorem_count`, `final_theorem` |
| Remark 2.8 (`L321-323`) | `remark_finite_abelian_and_ne_in_general` |
| Example 2.9 (`ℤ₃`, `L323-325`) | `twistedInvolutionSet_one_zmod3`, `twistedInvolutionCount_one_zmod3`, `characterDegreeSum_zmod3`, `twistedInvolutionCount_one_ne_characterDegreeSum_zmod3` |

## Verification

- Built and verified on frozen `HEAD` with `lake build`, `runLinter`, and `module-system` with zero `sorry`s and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
