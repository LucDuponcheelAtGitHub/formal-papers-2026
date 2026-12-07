# Sensitivity and Block Sensitivity of Elementary Symmetric Boolean Functions (`arXiv:2609.23781`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms) of Yuan Li and Jing Zhang, *Sensitivity and Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree* (`arXiv:2609.23781`, 2026-09-20).

- **Umbrella module**: `Papers.arxiv_2609_23781` (`Papers/arxiv_2609_23781.lean`)
- **Namespaces**: `BooleanFunction` (general symmetric-function inequalities and complexity invariants) and `BooleanFunction.ElemSymm` (elementary symmetric Boolean functions and arbitrary-degree theorems)
- **Build**: `lake build`

## Source & Attribution

- **Title**: *Sensitivity and Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree*
- **Author(s)**: Yuan Li, Jing Zhang
- **Source**: [https://arxiv.org/abs/2609.23781](https://arxiv.org/abs/2609.23781) (`arXiv:2609.23781v1`, dated 2026-09-20)
- **Copyright**: Dedicated to the public domain by the author(s) (2026) via CC0 1.0.
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is made available under CC0 1.0 without warranties of any kind (Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_23781.lean` and `Papers/arxiv_2609_23781/**/*.lean`) and accompanying `README.md` files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs. Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope

Every formalizable definition, lemma, proposition, theorem, corollary, remark, and example in the compiled manuscript `Sensitivity-Li-Zhang-Sept20_2026.tex` (Sections 1–7) is formalized unconditionally under standard Lean axioms, including self-contained Lean proofs of the cited symmetric-function, odd-degree sensitivity, and arbitrary-degree certificate-complexity theorems.

## Module Organization

### Supporting `PaperLib` Foundations

- `PaperLib.Combinatorics.BooleanFunction.CertificateComplexity`: certificates (`BooleanFunction.IsCertificate`), pointwise and global certificate complexity (`BooleanFunction.pointwiseCertificateComplexity`, `BooleanFunction.certificateComplexity`), the universal hierarchy $s(f) \le \mathrm{bs}(f) \le C(f)$, average sensitivity (`BooleanFunction.averageSensitivity`), the Walsh–Fourier total-influence bridge, and the sensitive-edge involution counting identity.
- `PaperLib.Combinatorics.BooleanFunction.Symmetric`: permutation-invariant symmetric functions (`BooleanFunction.IsSymmetric`), canonical Hamming-weight vectors (`BooleanFunction.weightVec`), value sequences (`BooleanFunction.IsWeightSeq`), maximal constant intervals (`BooleanFunction.IsMaxConstInterval`, `BooleanFunction.runLeft`, `BooleanFunction.runRight`, `BooleanFunction.minConstIntervalLen`), local sensitivity (`lem:local-s`), symmetric average sensitivity, Dahiya–Mahajan certificate complexity (`lem:symmetric-certificate-runs`), and local/run-endpoint block sensitivity (`lem:local-bs`, `prop:run-bs`).

### Paper Modules (`Papers/arxiv_2609_23781/`)

- `BinaryBlock.lean`: binary containment `preceqTwo` ($a \preceq_2 b$), bitwise-`&&&` decidability, Lucas modulo-$2$ characterization (`eq:lucas`), canonical dyadic decomposition (`dyadicPow`, `oddPart`), the binary block lemma (`lem:block`), isolation of $1$-blocks (`lem:isolated`), block indicator `chiMask`, and transition set `transitionSet` ($\mathcal{T}_D(q)$).
- `Prelims.lean`: the elementary symmetric Boolean function `elemSymmBool` ($\sigma_{n,d}$) via $\mathbb{F}_2$ polynomial evaluation, Hamming-weight binomial identity (`eq:value`), `elemSymmSeq`, symmetry and non-constancy, and adjacent transition characterizations.
- `Sensitivity.lean`: odd-degree sensitivity (`thm:odd`), last supermask `lastSupermask` (`def:R`) and last transition `lastTransition`, arbitrary even-degree sensitivity (`thm:main-s`), boundary-transition and power-of-two corollaries (`cor:end-transition`, `cor:power2`), degree-$6$, degree-$10$, and degree-$12$ examples, and arbitrary-degree average sensitivity (`thm:average`).
- `SymmetricHierarchy.lean`: the general symmetric-function inequality $\mathrm{bs}(f) \le \max\{s(f), C(f) - 1\}$ (`thm:symmetric-bs-c`), three-pattern trichotomy (`cor:three-patterns-symmetric`), exhaustive classification of maximal constant intervals of `elemSymmSeq d`, and self-contained proofs of exact odd- and even-degree certificate complexity for $\sigma_{n,d}$.
- `BlockSensitivity.lean`: run formula (`prop:bs-run`), internal zero-run domination (`lem:zero-run-dominated`), `finalRunCandidate` ($E_{n,d}$, `def:final-candidate`), endpoint case $d = n$, explicit four-candidate block-sensitivity formula (`thm:bs-explicit`), odd-degree corollary, equality-vs.-separation criterion (`cor:equality-separation`), binary-spacing simplifications (`rem:separation-simplifications`), and the infinite growing-degree family $\sigma_{2^{k+1}+4,\, 2^{k+1}-2}$ (`cor:s-bs-growing-family`).
- `Hierarchy.lean`: block sensitivity vs. certificate complexity (`cor:bs-certificate`), complete three-pattern classification (`thm:three-pattern-classification`), infinite $\mathrm{bs} < C$ family $\sigma_{8m+2, 6}$ (`cor:bs-c-strict-family`), complete arithmetic characterization of $s < \mathrm{bs} < C$ (`thm:strict-hierarchy`), infinite full-separation family $\sigma_{8m+4, 6}$ (`cor:full-separation-family`), recovery of earlier power-of-two and modulo-$8$/modulo-$16$ formulas (Section 7), and realization witnesses for all three patterns.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2609.23781`) | Lean Declaration(s) | Module(s) |
|:--- |:--- |:--- |
| Sec. 2, $\sigma_{n,d}(x) = \binom{\mathrm{wt}(x)}{d} \bmod 2$ (`eq:value`) | `elemSymmBool`, `elemSymmBool_eq_decide_odd_choose`, `isWeightSeq_elemSymmBool` | `Prelims` |
| Sec. 2, $a \preceq_2 b$ & Lucas mod 2 (`eq:lucas`) | `preceqTwo`, `odd_choose_iff_preceqTwo` | `BinaryBlock` |
| Sec. 2, $s$, $\overline{s}$, $\mathrm{bs}$, $C$, $s \le \mathrm{bs} \le C$ | `booleanSensitivity`, `averageSensitivity`, `blockSensitivity`, `certificateComplexity`, `booleanSensitivity_le_blockSensitivity`, `blockSensitivity_le_certificateComplexity` | `PaperLib` (`Sensitivity`, `BlockSensitivity`, `CertificateComplexity`) |
| Sec. 2, Lemma `lem:symmetric-certificate-runs` | `pointwiseCertificateComplexity_of_isWeightSeq`, `certificateComplexity_of_isWeightSeq_of_ne` | `PaperLib` (`Symmetric`) |
| Sec. 2, Lemma `lem:local-s` | `pointwiseSensitivity_of_isWeightSeq`, `pointwiseSensitivity_elemSymmBool` | `PaperLib` (`Symmetric`), `Prelims` |
| Sec. 3, Lemma `lem:block` (`eq:blockcriterion`) | `odd_choose_mul_add_iff`, `odd_choose_iff_preceqTwo_div`, `elemSymmSeq_mul_add` | `BinaryBlock`, `Prelims` |
| Sec. 3, Lemma `lem:isolated` | `not_preceqTwo_sub_one_of_preceqTwo`, `not_preceqTwo_add_one_of_preceqTwo`, `not_preceqTwo_pred_and_succ` | `BinaryBlock` |
| Sec. 3, $\chi_D$, $\mathcal{T}_D(q)$ (`eq:transition-set`, `eq:transition-equivalent`) | `chiMask`, `transitionSet`, `mem_transitionSet_iff_or` | `BinaryBlock` |
| Sec. 4, Theorem `thm:odd` | `booleanSensitivity_elemSymmBool_odd` | `Sensitivity` |
| Sec. 4, Definition `def:R` ($R_D(q)$) | `lastSupermask`, `lastTransition`, `lastTransition_eq_min` | `Sensitivity` |
| Sec. 4, Theorem `thm:main-s` (`eq:main-s`, `eq:main-s-transition`) | `booleanSensitivity_elemSymmBool_even`, `booleanSensitivity_elemSymmBool_even_of_decomp`, `booleanSensitivity_elemSymmBool_even_transition_of_decomp` | `Sensitivity` |
| Sec. 4, Corollaries `cor:end-transition`, `cor:power2` | `booleanSensitivity_elemSymmBool_of_preceqTwo`, `booleanSensitivity_elemSymmBool_two_pow` | `Sensitivity` |
| Sec. 4.1, Examples (degrees 6, 10, 12) | `booleanSensitivity_elemSymmBool_six`, `booleanSensitivity_elemSymmBool_ten`, `booleanSensitivity_elemSymmBool_twelve` | `Sensitivity` |
| Sec. 5, Theorem `thm:average` (`eq:average`, `eq:average2`) | `averageSensitivity_elemSymmBool`, `averageSensitivity_elemSymmBool_dual`, `averageSensitivity_elemSymmBool_of_decomp`, `averageSensitivity_elemSymmBool_of_decomp_dual` | `Sensitivity` |
| Sec. 6, Lemma `lem:local-bs` (`eq:local-bs`), Prop. `prop:run-bs` (`eq:run-bs`) | `pointwiseBlockSensitivity_of_isWeightSeq`, `runBsContrib`, `pointwiseBlockSensitivity_le_runBsContrib`, `exists_pointwiseBlockSensitivity_eq_runBsContrib` | `PaperLib` (`Symmetric`) |
| Sec. 6, Proposition `prop:bs-run` (`eq:bs-general`) | `blockSensitivity_elemSymmBool_le_iff` | `BlockSensitivity` |
| Sec. 6, Lemma `lem:zero-run-dominated` | `zeroRun_dominated_of_consecutive` | `BlockSensitivity` |
| Sec. 6, Definition `def:final-candidate` & $d = n$ | `finalRunCandidate`, `finalRunCandidate_eq_runBsContrib`, `blockSensitivity_elemSymmBool_self` | `BlockSensitivity` |
| Sec. 6, Theorem `thm:bs-explicit` & odd-$d$ corollary | `blockSensitivity_elemSymmBool_of_decomp`, `blockSensitivity_elemSymmBool`, `blockSensitivity_elemSymmBool_odd` | `BlockSensitivity` |
| Sec. 6, Cor. `cor:equality-separation`, Remark `rem:separation-simplifications` | `booleanSensitivity_lt_blockSensitivity_iff_of_decomp`, `booleanSensitivity_eq_blockSensitivity_iff_of_decomp`, `first_one_run_sub_initial_eq`, `finalRunCandidate_le_booleanSensitivity`, `last_one_run_sub_last_transition_eq` | `BlockSensitivity` |
| Sec. 6, Corollary `cor:s-bs-growing-family` | `growing_separation_family` | `BlockSensitivity` |
| Sec. 6.1, Theorem `thm:symmetric-bs-c` | `blockSensitivity_le_max_booleanSensitivity_certificateComplexity_sub_one`, `booleanSensitivity_eq_certificateComplexity_of_blockSensitivity_eq`, `not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity` | `SymmetricHierarchy` |
| Sec. 6.1, Corollary `cor:three-patterns-symmetric` | `three_patterns_of_isSymmetric`, `three_patterns_mutually_exclusive` | `SymmetricHierarchy` |
| Sec. 6.2, $C(\sigma_{n,d})$ & Corollary `cor:bs-certificate` | `certificateComplexity_elemSymmBool_odd`, `certificateComplexity_elemSymmBool_even`, `blockSensitivity_eq_certificateComplexity_odd`, `blockSensitivity_eq_certificateComplexity_iff_of_decomp`, `blockSensitivity_eq_certificateComplexity_two_pow` | `SymmetricHierarchy`, `Hierarchy` |
| Sec. 6.2, Theorem `thm:three-pattern-classification` | `three_pattern_I_iff_of_decomp`, `three_pattern_II_iff_of_decomp`, `three_pattern_III_iff_of_decomp`, `three_pattern_classification_elemSymmBool` | `Hierarchy` |
| Sec. 6.2, Corollary `cor:bs-c-strict-family` | `bs_lt_certificateComplexity_family`, `bs_lt_certificateComplexity_family_full` | `Hierarchy` |
| Sec. 6.2, Theorem `thm:strict-hierarchy` (`eq:strict-hierarchy-terminal`, `eq:strict-hierarchy-P`, `eq:strict-hierarchy-Q`) | `strict_hierarchy_iff_of_decomp`, `strict_hierarchy_iff`, `strict_hierarchy_iff_exists_decomp` | `Hierarchy` |
| Sec. 6.2, Corollary `cor:full-separation-family` | `full_separation_family` | `Hierarchy` |
| Sec. 7, Relation with earlier formulas | `two_pow_alternating_blocks`, `elemSymmSeq_six_mod_eight`, `elemSymmSeq_ten_mod_sixteen`, `elemSymmSeq_twelve_mod_sixteen`, `booleanSensitivity_elemSymmBool_ten_mod_sixteen`, `booleanSensitivity_elemSymmBool_twelve_mod_sixteen`, `dyadic_decomposition_role_separation` | `Hierarchy` |
