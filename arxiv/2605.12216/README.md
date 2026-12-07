# Angle Between Two Vectors over Finite Fields and an Application to Projective Unique Decoding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Kamil Otal, *Angle Between Two Vectors
over Finite Fields and an Application to Projective Unique Decoding* (`arXiv:2605.12216v1`).

## Formalization Notes

All numbered definitions, propositions, theorems, corollaries, and worked examples in Kamil Otal,
*Angle Between Two Vectors over Finite Fields and an Application to Projective Unique Decoding*
(`arXiv:2605.12216v1`, `Angle.tex`) hold as stated. One minor prose
discrepancy in Section 4.4(B) is recorded below.

### Note

1. **Section 4.4(B), maximal-angle support characterization (`Angle.tex:387–389`,
   `arXiv:2605.12216v1`)**:
   - *Source text*: "By Proposition 4.4, the analogous statement holds for
     $\mathrm{angle}_H$: the maximum value $\mathrm{angle}_H(u, v) = n$ is achieved precisely when
     $u, v$ have 'disjoint structure' in the sense that at every coordinate **at most one** of them
     is nonzero."
   - *Discrepancy*: Requiring only that at most one of $u_i, v_i$ is nonzero at each coordinate
     (i.e. disjoint supports) allows shared zero coordinates ($u_i = v_i = 0$), which increase
     $N_0(u, v)$ and strictly reduce $\mathrm{angle}_H(u, v) = n - N_0(u, v)$ below $n$.
   - *Verified counterexample (under standard Lean axioms)*: For $q = 3$, $n = 3$, and the nonzero
     vectors $u = (1, 0, 0), v = (0, 1, 0) \in \mathbb{F}_3^3 \setminus \{0\}$, the supports of $u$
     and $v$ are disjoint (at most one coordinate is nonzero at every position), yet
     $\mathrm{angle}_H(u, v) = 2 < 3$. Formalized in
     `Papers.arxiv_2605_12216.exists_disjoint_support_hammingAngle_lt_card`.
   - *Sharp characterization*: As stated and proved in Proposition 4.4 (`Angle.tex:333–346`),
     $\mathrm{angle}_H(u, v) = n$ holds if and only if at every coordinate **exactly one** of
     $u_i, v_i$ is nonzero — equivalently, the supports of $u$ and $v$ are disjoint *and* their
     union is all of $[n]$ ($N_0(u, v) = 0$). Formalized in
     `Papers.arxiv_2605_12216.hammingAngle_eq_card_iff` and
     `Papers.arxiv_2605_12216.hammingAngle_eq_card_iff_disjoint_and_union_eq_univ`.

## Source & Attribution

- **Title**: *Angle Between Two Vectors over Finite Fields and an Application to Projective Unique Decoding*
- **Author**: Kamil Otal
- **Copyright**: Copyright © 2026 Kamil Otal (retained under the license below)
- **Source**: https://arxiv.org/abs/2605.12216 (`arXiv:2605.12216v1`, `Angle.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2605_12216/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from `arXiv:2605.12216v1` by translating the mathematical definitions, theorems, propositions, corollaries, examples, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

All definitions, theorems, propositions, corollaries, remarks, and worked examples in Sections 1–6
of `arXiv:2605.12216v1` are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Carriers**: vectors are modeled on `ι → F` (and `Fin n → F` / `ZMod q`) over a field `F` with
  finite coordinate index type `[Fintype ι]`; projective spaces $\mathbb{P}(\mathbb{F}_q^n)$ and
  $\mathbb{P}(C)$ are modeled on Mathlib's `Projectivization F (ι → F)` and `Projectivization F C`;
  linear codes $C \subseteq \mathbb{F}_q^n$ are modeled as `Submodule F (ι → F)` equipped with
  minimum Hamming distance `Set.hammingMinDist` and point-to-set distance `TauCeti.hammingDistInf`;
  the motivating Euclidean unsigned angle $\mathrm{angle}_E$ is modeled on real inner product
  spaces via `InnerProductGeometry.angle`; and Proposition 4.3's $O(n)$ computation is modeled in
  `Cslib.GenericRAM` (`finiteFieldRAM`) with asymptotic linear runtime proved via `Cslib.CostIsBigO`.

## Section-to-Module Mapping

All declarations live inside `namespace Papers.arxiv_2605_12216`.

| Paper Section (`Angle.tex`, `arXiv:2605.12216v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction & Notation, lines 77–143) | `Papers.arxiv_2605_12216.Defs` | `hammingNorm_units_smul`, `hammingNorm_smul_of_ne_zero`, `hammingDist_units_smul`, `hammingDist_units_smul_left`, `exists_ne_zero_dotProduct_self_eq_zero_zmod_two`, `exists_ne_zero_dotProduct_self_eq_zero_zmod_three` |
| Section 2 (Angle in the Euclidean Setting, lines 145–191) | `Papers.arxiv_2605_12216.Defs` | `euclideanAngle_smul_pos`, `euclideanAngle_unit_normalize`, `euclideanAngle_eq_zero_iff_exists_pos_smul`, `euclideanAngle_metric_properties`, `euclideanAngle_eq_pi_div_two_iff_inner_eq_zero`, `norm_sub_sq_eq_two_sub_two_mul_cos_angle` |
| Section 3 (Definition 3.1 & Theorem 3.2, lines 193–263) | `Papers.arxiv_2605_12216.Defs` | `hammingAgreement`, `hammingDist_add_hammingAgreement`, `hammingAngle`, `hammingAngle_eq_finset_inf'`, `hammingAngle_eq_card_sub_sup'_hammingAgreement`, `hammingAngle_eq_zero_iff`, `hammingAngle_comm`, `hammingAngle_eq_sInf_left`, `hammingAngle_triangle`, `hammingAngle_main_theorem`, `hammingAngle_int_main_theorem` |
| Subsection 4.1 (Proposition 4.1, lines 268–293) | `Papers.arxiv_2605_12216.Properties` | `hammingAngle_units_smul`, `projectiveHammingAngle`, `projectiveHammingAngle_mk`, `projectiveHammingAngle_eq_zero_iff`, `projectiveHammingAngle_comm`, `projectiveHammingAngle_triangle`, `projectiveHammingAngle_metric_properties`, `projectiveHammingMetricSpace` |
| Subsection 4.2 (Proposition 4.3, lines 295–326) | `Papers.arxiv_2605_12216.Properties`, `Papers.arxiv_2605_12216.ComputationRAM` | `jointZeroCount`, `leftNonzeroCount`, `rightNonzeroCount`, `ratioMatchCount`, `ratioMatchCount_eq_card_div`, `jointZeroCount_add_left_add_right_add_sum_ratioMatchCount`, `hammingDist_units_smul_eq_card_sub`, `hammingAngle_eq_card_sub_jointZeroCount_sub_sup'`, `singlePassRatioScan`, `singlePassRatioScan_divs_le`, `fastHammingAngle`, `fastHammingAngle_eq_hammingAngle`, `FieldRAMOp`, `FieldRAMTest`, `finiteFieldRAM`, `hammingAngleRAMInputMem`, `hammingAngleRAMInitState`, `hammingAngleRAMProgram`, `hammingAngleRAMProgram_executes`, `hammingAngleRAMWidth`, `hammingAngleRAMTime`, `hammingAngleRAM_executes`, `hammingAngleRAMTime_le`, `hammingAngleRAM_costIsBigO`, `hammingAngleRAM_costIsBigO_nonzero` |
| Subsections 4.3–4.4 (Proposition 4.4, Example 4.5, Example 4.6, and Differences from the Euclidean Angle, lines 328–391) | `Papers.arxiv_2605_12216.Properties` | `hammingAngle_eq_card_iff`, `hammingAngle_le_card_sub_one_iff`, `hammingAngle_le_card_sub_one_or_eq_card`, `hammingAngle_eq_add_hammingNorm_of_disjoint`, `hammingAngle_eq_card_iff_disjoint_and_union_eq_univ`, `exists_disjoint_support_hammingAngle_lt_card`, `hammingAngle_zmod_two`, `dotProduct_eq_zero_of_hammingAngle_eq_card`, `exists_dotProduct_eq_zero_and_hammingAngle_lt_card`, `exampleF3U`, `exampleF3V`, `hammingAngle_exampleF3`, `dotProduct_exampleF3` |
| Subsection 5.1 (Definition 5.1, Proposition 5.2, Remark 5.3, lines 401–449) | `Papers.arxiv_2605_12216.Decoding` | `hammingAngleToSet`, `hammingAngleToSet_submodule_eq_sInf_hammingDist`, `hammingAngleToSet_submodule_eq_hammingDistInf_diff_zero`, `hammingDistInf_eq_min_hammingNorm_hammingAngleToSet`, `hammingDistInf_le_hammingAngleToSet`, `hammingAngleToSet_eq_hammingDistInf_iff`, `hammingAngleToSet_eq_hammingDistInf_of_exists_lt_hammingNorm`, `exists_hammingDistInf_lt_hammingAngleToSet` |
| Subsection 5.2 (Theorem 5.4, Corollary 5.6, lines 450–513) | `Papers.arxiv_2605_12216.Decoding` | `eq_of_hammingDist_lt_half_hammingMinDist`, `hammingMinDist_le_hammingAngle_of_not_exists_units_smul`, `hammingAngleProjectiveCodeword`, `hammingMinDist_le_hammingAngle_of_projectivization_ne`, `ne_bot_of_hammingAngleToSet_lt_half_hammingMinDist`, `ne_zero_of_hammingAngleToSet_lt_half_hammingMinDist`, `angular_unique_decoding`, `angular_unique_decoding_projectivization`, `projectiveDecodingList`, `subsingleton_projectiveDecodingList`, `finite_projectiveDecodingList`, `encard_projectiveDecodingList_le_one`, `ncard_projectiveDecodingList_le_one` |
| Subsection 5.3 (Relation to Proximity Gaps & Ternary Repetition Example, lines 514–565) | `Papers.arxiv_2605_12216.Decoding` | `eq_of_hammingAngle_le_of_two_mul_lt_hammingMinDist`, `affineLine`, `HasCorrelatedAgreement`, `HasCorrelatedAgreement.exists_mem_hammingDist_combination_le`, `HasCorrelatedAgreement.exists_mem_hammingDist_affineLine_le`, `ternary_repetition_angular_decoding_benchmark` |
