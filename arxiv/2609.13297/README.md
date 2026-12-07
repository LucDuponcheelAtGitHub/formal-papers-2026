# A Note on Lowness for $\Pi^0_1$-Immunity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David J. Webb, *"A Note on Lowness for $\Pi^0_1$-Immunity"*,
`arXiv:2609.13297v1` (2026).

## Formalization Notes

Source paper: David J. Webb, *"A Note on Lowness for $\Pi^0_1$-Immunity"*, `arXiv:2609.13297v1`
(2026).

None.

## Source & Attribution

- **Title**: *A Note on Lowness for $\Pi^0_1$-Immunity*
- **Author(s)**: David J. Webb
- **Copyright**: Copyright © 2026 David J. Webb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13297 (`arXiv:2609.13297v1`); arXiv math.LO (2026-09-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

A real $X \subseteq \mathbb{N}$ is **$\Pi^0_1$-immune** if it has no infinite $\Pi^0_1$ subsets,
and **$\Pi^0_1(A)$-immune** if it has no infinite $\Pi^0_1(A)$ subsets. A real $A$ is **low for
$\Pi^0_1$-immunity** ($A \in \mathrm{Low}(\Pi^0_1\text{-IM})$) if every $\Pi^0_1$-immune real
remains $\Pi^0_1(A)$-immune — equivalently, if $A$ cannot co-enumerate an infinite $\Pi^0_1$-immune
real ($A \in \Pi^0_1\mathrm{BN}\Pi^0_1\mathrm{IM}$).

This formalization covers all definitions, lemmas, theorems, corollaries, the standard-immunity
exercise, and both distinct proofs of $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$ in
`arXiv:2609.13297v1`:

1. **Main coding-and-minimal-pair proof**:
   - Relativizing Lachlan's minimal-pair theorem for maximal sets yields $A$-maximal sets $M, N$
     forming a minimal pair relative to $A$.
   - Splicing $M$ and $N$ along the dyadic prefix set $S(A)$ via $M_1 = M \oplus_{S(A)} \omega$
     produces $A$-maximal sets $M_1 \equiv_T M \oplus A$ and $N_1 \equiv_T N \oplus A$ forming a
     minimal pair *above* $A$.
   - Whenever every $A$-maximal set is c.e., $M_1$ and $N_1$ are c.e. with greatest lower bound
     $\deg_T(A)$, so $A$ has c.e. Turing degree by Lemma 18 of Lachlan (1966).
   - In particular, every $A \in \mathrm{Low}(\Pi^0_1\text{-IM})$ has c.e. degree, and since every
     noncomputable c.e. set $B \le_T A$ co-enumerates an infinite $\Pi^0_1$-immune real, $A$ must
     be computable ($\Delta^0_1$).
2. **Shorter Addendum proof via $\Delta^0_2$ self-moduli**:
   - Every $A \in \mathrm{Low}(\Pi^0_1\text{-IM})$ is $\Delta^0_2$ (via $\Pi^0_1$ subsets of its
     prefix set $S(A)$) and preserves maximality ($M$ is $A$-maximal iff $M$ is maximal).
   - Taking an unrelativized minimal pair of maximal sets $M_0, M_1$, both are $A$-maximal and
     hence $A$-dense simple (Martin's theorem), so the principal functions $p_{\overline{M_i}}$
     eventually dominate Soare's $\Delta^0_2$ self-modulus $c_A \le_T A$, yielding
     $A \le_T p_{\overline{M_i}} \le_T M_i$ for $i = 0, 1$ and therefore $A \in \Delta^0_1$.

## Module Map

- `Papers/arxiv_2609_13297/Pi01Immunity.lean` (`Papers.arxiv_2609_13297`):
  - `IsPi01Immune`, `IsPi01ImmuneIn`: Definition 1 and co-c.e. superset characterizations.
  - `IsLowForPi01Immunity`, `lowPi01IM`: Definition 2 and downward Turing closure.
  - `IsImmuneIn`, `IsLowForImmunity`, `lowIM`, `lowIM_eq_delta01`: standard-immunity lowness
    exercise ($\mathrm{Low}(\mathrm{IM}) = \Delta^0_1$).
  - `pi01BNPi01IM`, `lowPi01IM_eq_pi01BNPi01IM`: Lemma 3
    ($\mathrm{Low}(\Pi^0_1\text{-IM}) = \Pi^0_1\mathrm{BN}\Pi^0_1\mathrm{IM}$).
  - `toDyadicNat`, `ofDyadicNat`, `equivDyadicNat`, `prefixSet`,
    `turingReducible_of_subset_prefixSet`: bijective dyadic string coding and prefix sets $S(A)$.
  - `IsLowForPi01Immunity.isDelta_two`, `isDelta_two_of_mem_lowPi01IM`: $\Delta^0_2$ bound for
    $\mathrm{Low}(\Pi^0_1\text{-IM})$.
- `Papers/arxiv_2609_13297/PrefixCoding.lean` (`Papers.arxiv_2609_13297`):
  - `ceSet`, `ceSetIn`, `isCEMaximal_iff_forall_ceSet`, `isMaximalIn_iff_forall_ceSetIn`:
    Definition 4 index-enumeration characterization of maximal and $A$-maximal sets.
  - `spliceUniv`, `equivSdiffSpliceUnivPrefixSet`, `equivComplOfSpliceUnivSubset`,
    `enatCard_compl_of_spliceUniv_subset`, `turingEquivalent_spliceUniv_prefixSet_join`,
    `isMaximalIn_spliceUniv_prefixSet`, `exists_isMaximalIn_turingEquivalent_join`: Theorem 7
    prefix-set splicing ($M_1 = M \oplus_{S(A)} \omega \equiv_T M \oplus A$).
  - `rePred_of_mem_lowPi01IM_of_isMaximalIn`, `isMaximalIn_iff_isCEMaximal_of_mem_lowPi01IM`:
    downstream c.e. collapse and equivalence of $A$-maximality with maximality for
    $A \in \mathrm{Low}(\Pi^0_1\text{-IM})$.
- `Papers/arxiv_2609_13297/LownessCharacterization.lean` (`Papers.arxiv_2609_13297`):
  - `exists_isCEMaximal_isMinimalPair`, `exists_isMaximalIn_isMinimalPairIn`: Lemmas 5 and 6.
  - `isSetDegreeGLB_of_isMinimalPairIn_of_turingEquivalent_join`,
    `isCE_degree_of_forall_isMaximalIn_rePred`,
    `exists_rePred_turingEquivalent_of_forall_isMaximalIn_rePred`: Theorem 8.
  - `isCE_degree_of_mem_lowPi01IM`: Corollary 9.
  - `turingReducible_of_rePred_of_isDenseSimpleIn`, `turingReducible_of_rePred_of_isMaximalIn`,
    `exists_infinite_isPi_one_isPi01Immune_of_rePred_not_computablePred`,
    `computablePred_of_mem_lowPi01IM_of_rePred_of_turingReducible`: co-enumeration of infinite
    $\Pi^0_1$-immune reals by noncomputable c.e. sets.
  - `lowPi01IM_eq_delta01`, `mem_lowPi01IM_iff_computablePred`: Theorem 10 (main proof of
    $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$).
  - `isLowForPi01Immunity_iff_isDelta_one_addendum`, `lowPi01IM_eq_delta01_addendum`: Theorem 11
    (Addendum proof of $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$).
  - `exists_infinite_isPi01Immune`, `not_mem_lowPi01IM_jump_empty`,
    `not_mem_lowPi01IM_postSimpleSet`, `mem_lowPi01IM_even`,
    `exists_not_computablePred_isMaximalIn_turingEquivalent_join`,
    `not_forall_isMaximalIn_rePred_jump_empty`: intended-domain non-vacuity and sanity witnesses.
