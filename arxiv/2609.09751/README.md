# An elementary approach to Sun Kim's general theta function identities (`arXiv:2609.09751`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dazhao Tang's *An elementary approach to Sun Kim's general theta function
identities* (`arXiv:2609.09751`, source file `Gene_theta_iden_v2.tex`), giving elementary $q$-series
proofs of Sun Kim's four general multiplicative theta function identities together with the fifth
theta identity noted in Section 4.

## Source & Attribution

- **Title**: *An elementary approach to Sun Kim's general theta function identities*
- **Author(s)**: Dazhao Tang
- **Copyright**: Copyright © 2026 Dazhao Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09751 (`arXiv:2609.09751v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, auxiliary lemma, proposition, and theorem in Sections 1–4 of
  `Gene_theta_iden_v2.tex` (`arXiv:2609.09751`) is proved **under standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`).
- Results are stated on `TauCeti.qPochhammerInf`, `TauCeti.qTheta`, and `TauCeti.qThetaProd` over
  an arbitrary complete normed field $\mathbb{k}$ with $\lVert q \rVert < 1$, with direct
  specializations to $\mathbb{C}$ (using `Complex.sqrt` where square roots appear) and concrete
  non-vacuity and nonvanishing witnesses on $\mathbb{R}$ and $\mathbb{C}$.
- For identities containing theta-product denominators (Theorems 1.1 and 1.3), both the
  cleared-denominator polynomial identities (requiring no theta nonvanishing assumptions) and the
  quotient statements (guarding the denominator $\theta(\dots; q^2) \ne 0$) are formalized.

## Module Structure

| Source Section (`Gene_theta_iden_v2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Subsection 2.1 | `Papers.arxiv_2609_09751.Defs` | `sTerm`, `thetaA`, `thetaDProd`, `sProd`, `thetaAHat`, `thetaACheck`, `thetaD`, `thetaM`, `thetaN`, `thetaH`, `thetaC`, `thetaD_eq`, `thetaM_eq`, `thetaN_eq` |
| Section 2: Lemmas 2.1–2.2 & Theorem 1.1 | `Papers.arxiv_2609_09751.KimIdentityOne` | `fund_lem_one_mul`, `fund_lem_one`, `thetaH_eq`, `fund_lem_two_mul`, `fund_lem_two`, `kim_identity_one_mul`, `kim_identity_one`, `kim_identity_one_complex` |
| Section 3: Theorems 1.2–1.4, Section 4 & Witnesses | `Papers.arxiv_2609_09751.KimIdentitiesTwoToFour` | `kim_identity_two`, `kim_identity_three_mul`, `kim_identity_three`, `kim_identity_four`, `kim_identity_five`, `kim_identity_five_complex`, `kim_identity_one_denom_witness`, `kim_identity_two_witness`, `kim_identity_two_complex_witness`, `kim_identity_three_witness`, `kim_identity_four_witness` |
| Umbrella re-export | `Papers.arxiv_2609_09751` | Re-exports `Defs`, `KimIdentityOne`, and `KimIdentitiesTwoToFour` |
