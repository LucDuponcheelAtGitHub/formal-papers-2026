# Formalization of *Constructions of Secure Convertible Codes* (`arXiv:2610.34863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Constructions of Secure Convertible Codes* by
Manasa Suresh B P, Vinayak Ramkumar, and Myna Vajha (`arXiv:2610.34863v1`). All definitions,
lemmas, corollaries, examples, remarks, theorems, counterexamples, and non-vacuity witnesses are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Constructions of Secure Convertible Codes*
- **Author(s)**: Manasa Suresh B P, Vinayak Ramkumar, Myna Vajha
- **Copyright**: Copyright © 2026 Manasa Suresh B P, Vinayak Ramkumar, Myna Vajha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34863 (`arXiv:2610.34863v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, corollary, example, remark, and theorem in
`ITW_full_version.tex` (`arXiv:2610.34863v1`) is formalized. Two
statements in Section 5 and the Appendix require additional hypotheses to hold as proved; concrete
counterexamples to the literal statements and sharp repairs are included and detailed below under
[Formalization Notes](#formalization-notes).

## Formalization Notes

1. **Lemma 4** (`lem:nestedpropertygrs`, `ITW_full_version.tex:1088-1102`, `arXiv:2610.34863v1`):
   - *Statement in source*: Lemma 4 asserts that the $[n^I, k^I]$ initial GRS code with generator
     matrix $G^I = V_{k^I}(\mathcal{X} \cup \mathcal{Y})$ (or more generally
     $G^I = V_{k^I}(\mathcal{X} \cup \mathcal{Y})\,\mathrm{diag}(\underline{u})$ from Section 5,
     `ITW_full_version.tex:987-1012, 1057-1064`) is $[n^I, k^I]$ $\ell$-nested, i.e., that
     $P_\kappa \hat{G}^I$ generates an $[n^I, \ell]$-MDS code. The GRS code definition
     (`ITW_full_version.tex:1010`) and precoder specification (`ITW_full_version.tex:1064`) permit
     $\mathcal{X} \cup \mathcal{Y}$ to be any $n^I$-element subset of $\mathbb{F}_q$, including $0$.
   - *Observation*: In the proof (`ITW_full_version.tex:1099`),
     $P_\kappa \hat{G}^I = V_\ell(\alpha_1, \dots, \alpha_{n^I})\,\mathrm{diag}(\alpha_1^{k^I - \ell}, \dots, \alpha_{n^I}^{k^I - \ell})$
     (up to the nonzero column weights $\underline{u}$). Whenever $1 \le \ell < k^I$ and some
     evaluation point $\alpha_j = 0$, the diagonal factor $\alpha_j^{k^I - \ell}$ vanishes, so the
     $j$-th column of $P_\kappa \hat{G}^I$ is identically zero and $P_\kappa \hat{G}^I$ cannot
     generate an $[n^I, \ell]$-MDS code. (Line 1101 also writes "$[k^I, \ell]$-MDS code" as a minor
     typographical slip where the statement on line 1089 and matrix dimensions are $[n^I, \ell]$-MDS.)
   - *Counterexample and sharp repair*:
     `Papers.arxiv_2610_34863.counterexample_lem_nestedpropertygrs_zero_eval` (in
     `Papers/arxiv_2610_34863/GRSWitnesses.lean`) gives a $\mathbb{F}_3$ counterexample with
     $k^I = 2$, $r^I = 1$, $n^I = 3$, $\ell = 1$, $\alpha = (0, 1, 2)$, and $\underline{u} = (1, 1, 1)$
     where $P_\kappa \hat{G}^I = [0, 1, 2]$ fails to be $[3, 1]$-MDS and $P \hat{G}^I$ is not
     $1$-nested. Requiring nonzero evaluation points ($\alpha_c \neq 0$ for all $c$, i.e.,
     $0 \notin \mathcal{X} \cup \mathcal{Y}$) makes every factor $u_c \alpha_c^{k^I - \ell}$ nonzero
     and yields the sharp repair `Papers.arxiv_2610_34863.lem_nestedpropertygrs` (in
     `Papers/arxiv_2610_34863/GRSConstruction.lean`).

2. **Theorem 2** (`thm:GRSsecureconv`, `ITW_full_version.tex:1070-1073, 1128`, `arXiv:2610.34863v1`):
   - *Statement in source*: Given a parallel-block-reconstructible super-regular matrix
     $M \in \mathbb{F}_q^{(\lambda^I k^I) \times \max(r^I, r^F)}$,
     $\hat{G}^I = [I_{k^I} \mid M([k^I], [r^I])]$, $\hat{G}^F = [I_{\lambda^I k^I} \mid M(:, [r^F])]$
     generating GRS codes with $\hat{G}^I$ having parameters
     $[n^I, k^I, \underline{u}, \mathcal{X} \cup \mathcal{Y}]$, and
     $P = V_{k^I}(\mathcal{X})\,\mathrm{diag}(u_1, \dots, u_{k^I})$, Theorem 2 states that the
     resulting convertible code is $(\ell, \lambda^I(k^I - \ell))$-secure for
     $\lambda^I \le \max(r^I, r^F)$.
   - *Observations*: Two additional hypotheses are required for the conclusion and proof
     (`ITW_full_version.tex:1128-1238`):
     (a) **Nonzero evaluation points ($0 \notin \mathcal{X} \cup \tilde{\mathcal{Y}}$)**: even when
     $r^I = r^F$, allowing $0 \in \mathcal{X}$ makes the corresponding column of
     $P_{\kappa, D} \hat{G}_{\mathrm{joint}}$ zero while the secret column is nonzero, leaking a
     secret symbol from a single observed coordinate ($\ell = 1$).
     (b) **Unpunctured GRS compatibility when $r^I < r^F$**: the proof (`ITW_full_version.tex:1128`)
     reduces $r^I < r^F$ to $r^F \le r^I$ by viewing the initial code as a puncturing of the
     $[k^I + r^F, k^I]$ code with systematic generator matrix
     $\tilde{G}^I = [I_{k^I} \mid M([k^I], [r^F])]$. Knowing only that the punctured matrix
     $\hat{G}^I$ and $\hat{G}^F$ generate GRS codes (even with all evaluation points nonzero) does
     not guarantee that $\tilde{G}^I$ generates a GRS code compatible with $(\mathcal{X}, u_1, \dots, u_{k^I})$,
     and without that compatibility a final parity column of $P_{\kappa, D} \hat{G}_{\mathrm{joint}}$
     can vanish.
   - *Counterexamples, sharp repair, and witness*:
     - `Papers.arxiv_2610_34863.counterexample_thm_GRSsecureconv_zero_eval` (in
       `GRSWitnesses.lean`): over $\mathbb{F}_7$ with $\lambda^I = 2$, $k^I = 2$, $r^I = r^F = 2$,
       $\ell = 1$, a super-regular PBR matrix $M \in \mathbb{F}_7^{4 \times 2}$ has both $\hat{G}^I$
       and $\hat{G}^F$ generating GRS codes (with $0 \in \mathcal{X}$), yet $1$-secrecy fails on
       initial coordinate $(0, 0)$.
     - `Papers.arxiv_2610_34863.counterexample_thm_GRSsecureconv_unpunctured_gap` (in
       `GRSWitnesses.lean`): over $\mathbb{F}_7$ with $\lambda^I = 2$, $k^I = 2$, $r^I = 1$,
       $r^F = 2$, $\ell = 1$, a super-regular PBR matrix $M \in \mathbb{F}_7^{4 \times 2}$ has
       $\hat{G}^I$ generating a $[3, 2]$ GRS code on nonzero points $\{1, 2, 3\}$ and $\hat{G}^F$
       generating a $[6, 4]$ GRS code on nonzero points $\{6, 5, 2, 4, 3, 1\}$, yet $1$-secrecy
       fails on the second final parity coordinate $(0, 5)$.
     - Requiring that the unpunctured initial matrix
       $\tilde{G}^I = [I_{k^I} \mid M([k^I], [\max(r^I, r^F)])]$ generates a
       $[k^I + \max(r^I, r^F), k^I, \underline{\tilde{u}}, \mathcal{X} \cup \tilde{\mathcal{Y}}]$
       GRS code with all evaluation points nonzero yields the sharp merge- and split-regime repairs
       `Papers.arxiv_2610_34863.thm_GRSsecureconv` and
       `Papers.arxiv_2610_34863.thm_GRSsecureconv_split` (in `GRSConstruction.lean`), witnessed
       jointly over $\mathbb{F}_7$ by
       `Papers.arxiv_2610_34863.exists_GRS_secureConvertible_witness_zmod_seven` (in
       `GRSWitnesses.lean`).
3. **Lemma 1 and Corollary 1 parameter bounds** (`lem:secrecycondition`,
   `ITW_full_version.tex:337-339`, and `cor:nestedcode`, `ITW_full_version.tex:366-371`,
   `arXiv:2610.34863v1`):
   - `lem_secrecycondition` makes explicit the implicit coding-theoretic parameter bound
     `ℓ ≤ Fintype.card ι` (since `IsSecureGeneratorSplit` quantifies over subsets `B` of exact
     cardinality `ℓ`, which would be vacuous when `ℓ > |ι|`; `forall_card_le_mutualInfoRV_encodeProj_eq_zero_iff`
     provides the unconditional `|B| ≤ ℓ` equivalence without this bound).
   - `cor_nestedcode` makes explicit `1 ≤ ℓ` because `IsNestedMatrix` requires `G_κ` to generate
     an `[n, ℓ]` MDS code (`TauCeti.IsMDS` requires a nonzero code `C ≠ ⊥`).

## Module Map

- **`PaperLib.InformationTheory.Coding.VectorMRD`** (in `PaperLib`): Reusable vector MRD code API on
  `TauCeti.LinearCode`, including `RankMetric.IsVectorMRD`, `RankMetric.IsVectorMRD.isMDS`,
  Euclidean duality `RankMetric.IsVectorMRD.euclideanDual`, and a concrete
  $\mathbb{F}_8 / \mathbb{F}_2$ Gabidulin witness.
- **`Papers/arxiv_2610_34863/Defs.lean`**: Uniform message-key measure (`uniformMsgKeyMeasure`),
  linear encoding (`encodeVec`, `encodeProj`), Definitions 1–3 (`HasDecodingProperty`,
  `HasEllSecrecy`, `IsSecureConvertibleEncoding`, `IsSecureGeneratorSplit`, `IsSecureLinearCode`,
  `IsNestedMatrix`), Section 3 block-diagonal precoders and unified generator matrices
  (`blockDiagMat`, `precoderDiag`, `extFinalGen`, `jointGenGe`, `extInitialGen`, `jointGenLt`),
  and Definition 5 (`IsParallelBlockReconstructible`).
- **`Papers/arxiv_2610_34863/Secrecy.lean`**: Entropy/rank characterization of linear-code secrecy
  (`mutualInfoRV_encodeProj_eq_zero_iff_rank_eq`, `condEntropyRVReal_encodeProj_eq_shannon_iff_rank_eq`),
  Lemma 1 (`lem_secrecycondition`), Corollary 1 (`cor_nestedcode`), and Example 1
  (`example1_precoder_isNestedMatrix`, `example1_baseCode_isMDS`, `example1_codeword_eq`,
  `example1_not_secure`).
- **`Papers/arxiv_2610_34863/Framework.lean`**: Section 3 precoded convertible-code framework for
  $\lambda^I \ge \lambda^F$ and $\lambda^I < \lambda^F$, including Lemma 2
  (`lem_Gjointsecrecycondition`), Example 2 (`example2_extFinalGen_zero`,
  `example2_extFinalGen_one`), Remark 1 (`hasDecodingProperty_merge`, `hasDecodingProperty_split`),
  and Lemma 3 (`lem_Gjointsecrecycondition_general`).
- **`Papers/arxiv_2610_34863/MRDConstruction.lean`**: Section 4 MRD-precoded secure convertible
  codes, including precoder invertibility (`hasTwoSidedInverse_mrdPrecoder`), base-field MDS
  extension (`isMDS_generatedBy_map_algebraMap`), Theorem 1 (`thm_MRD`, `thm_MRD_lt`), Remark 2
  (`thm_MRD_secureConvertible_merge`, `thm_MRD_secureConvertible_split`), and an
  $\mathbb{F}_8 / \mathbb{F}_2$ witness (`exists_MRD_secureConvertible_witness_zmod_two`).
- **`Papers/arxiv_2610_34863/GRSConstruction.lean`**: Section 5 and Appendix GRS-precoded PBR
  construction, including PBR column-map injectivity (`pbr_col_index_injective`), GRS precoder
  invertibility (`hasTwoSidedInverse_grsPrecoder`), repaired Lemma 4 (`lem_nestedpropertygrs`),
  repaired Theorem 2 (`thm_GRSsecureconv`), and Remark 3 (`thm_GRSsecureconv_split`).
- **`Papers/arxiv_2610_34863/GRSWitnesses.lean`**: Counterexamples to the literal Lemma 4 and
  Theorem 2 (`counterexample_lem_nestedpropertygrs_zero_eval`,
  `counterexample_thm_GRSsecureconv_zero_eval`, `counterexample_thm_GRSsecureconv_unpunctured_gap`)
  and concrete $\mathbb{F}_7$ witness for the repaired Theorem 2 and Remark 3
  (`exists_GRS_secureConvertible_witness_zmod_seven`).

## Statement Correspondence

| Paper Item (`ITW_full_version.tex`) | Lean Declaration (`Papers.arxiv_2610_34863.*`) |
|---|---|
| Definition 1 (`def:secconv`, L242–260) | `HasDecodingProperty`, `HasEllSecrecy`, `IsSecureConvertibleEncoding` |
| Definition 2 (L317–323) | `IsSecureGeneratorSplit`, `IsSecureLinearCode` |
| Lemma 1 (`lem:secrecycondition`, L337–339) | `lem_secrecycondition` |
| Definition 3 (`def:nestedcode`, L359–360) | `IsNestedMatrix` |
| Corollary 1 (`cor:nestedcode`, L366–368) | `cor_nestedcode` |
| Example 1 (L454–468) | `example1_precoder_isNestedMatrix`, `example1_baseCode_isMDS`, `example1_codeword_eq`, `example1_not_secure` |
| Lemma 2 (`lem:Gjointsecrecycondition`, L548–550) | `lem_Gjointsecrecycondition` |
| Example 2 (L622–660) | `example2Partition`, `example2_extFinalGen_zero`, `example2_extFinalGen_one` |
| Remark 1 (`rem:decod`, L663–664) | `hasDecodingProperty_merge`, `hasDecodingProperty_split` |
| Lemma 3 (`lem:Gjointsecrecycondition_general`, L838–849) | `lem_Gjointsecrecycondition_general` |
| Theorem 1 (`thm:MRD`, L945–951) | `thm_MRD`, `thm_MRD_lt`, `exists_MRD_secureConvertible_witness_zmod_two` |
| Remark 2 (`rem:MRDdecod`, L975–977) | `thm_MRD_secureConvertible_merge`, `thm_MRD_secureConvertible_split` |
| Definition 4 (GRS code, L987–1012) | `TauCeti.grsCode` (canonical upstream carrier) |
| Definition 5 (`def:pbr`, L1031–1032) | `IsParallelBlockReconstructible` |
| Theorem 2 (`thm:GRSsecureconv`, L1070–1073) | `thm_GRSsecureconv` (sharp repair; counterexamples in `GRSWitnesses.lean`, see [Formalization Notes](#formalization-notes)) |
| Remark 3 (L1077–1079) | `thm_GRSsecureconv_split`, `exists_GRS_secureConvertible_witness_zmod_seven` |
| Lemma 4 (`lem:nestedpropertygrs`, L1088–1090) | `lem_nestedpropertygrs` (sharp repair; counterexample in `GRSWitnesses.lean`, see [Formalization Notes](#formalization-notes)) |
