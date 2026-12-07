# The Universal Zero-Sum Invariant and Weighted Zero-Sum for Infinite Abelian Groups II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guoqing Wang, *"The universal zero-sum invariant and weighted zero-sum for
infinite abelian groups II"*, `arXiv:2607.02132v1` (2026-07-02).

## Source & Attribution

- **Title**: *The universal zero-sum invariant and weighted zero-sum for infinite abelian groups II*
- **Author**: Guoqing Wang
- **arXiv**: [https://arxiv.org/abs/2607.02132](https://arxiv.org/abs/2607.02132) (`arXiv:2607.02132v1`, posted 2026-07-02)
- **Copyright**: Copyright (c) 2026 Guoqing Wang (the author(s)).
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)). The original work is provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Adaptation & Modifications**: Adapted (AI-generated Lean 4 formalization) from `arXiv:2607.02132v1`. All mathematical definitions, lemmas, propositions, examples, and theorems have been translated and formalized in Lean 4 inside `namespace Papers.arxiv_2607_02132`, including an explicit `0 ∉ Ψ` hypothesis repair and counterexamples for Section 4, Proposition 4.4 (documented in [Formalization Notes](#formalization-notes)). No endorsement by the original author is implied.

## Overview & Scope

All definitions, intermediate lemmas, propositions, examples, and main theorems across Sections 1–4
of `arXiv:2607.02132v1` are formalized inside `namespace Papers.arxiv_2607_02132` and exported via
`Papers/arxiv_2607_02132.lean` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses:

1. **Minimal zero-sum sets for Davenport's constant (Sections 1–3)**:
   - **Theorem A** (`isMinimalDavenportSet_iff_of_exponent_ne_three`): for every finite nontrivial
     additive abelian group $G$ with $\exp(G) \neq 3$, the set $\mathcal{A}(G)$ of minimal zero-sum
     sequences is minimal representing $\mathrm{D}(G)$ if and only if
     $G \simeq_+ \mathbb{Z}/4\mathbb{Z}$, $G \simeq_+ \mathbb{Z}/5\mathbb{Z}$, or
     $G \simeq_+ (\mathbb{Z}/2\mathbb{Z})^r$ ($r \ge 1$).
   - **Lemma 3.3** (`isMinimalZeroSum_vSeq`, `subseqSums_vSeq`,
     `exists_minimalZeroSum_cons_vSeq_ne`) and **Lemma 3.4**
     (`universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one`): the 10-term minimal
     zero-sum sequence $V$ in $(\mathbb{Z}/3\mathbb{Z})^5$ with $\Sigma(V) = (\mathbb{Z}/3\mathbb{Z})^5$
     and the subgroup lifting criterion showing $\mathsf{d}_{\mathcal{A}(G) \setminus \{W\}}(G) = \mathrm{D}(G)$.
   - **Theorem 3.5** (`isMinimalDavenportSet_pi_zmod_three_iff`,
     `isMinimalDavenportSet_iff_of_addEquiv_pi_zmod_three`): for $r \ge 1$ and
     $G \simeq_+ (\mathbb{Z}/3\mathbb{Z})^r$, $\mathcal{A}(G)$ is minimal representing
     $\mathrm{D}(G)$ if and only if $1 \le r \le 4$.
   - **Theorem 3.6** (`isMinimalDavenportSet_iff_classification`): classification of all finite
     nontrivial additive abelian groups $G$ for which $\mathcal{A}(G)$ is minimal representing
     $\mathrm{D}(G)$, namely $(\mathbb{Z}/2\mathbb{Z})^r$ ($r \ge 1$),
     $(\mathbb{Z}/3\mathbb{Z})^r$ ($1 \le r \le 4$), $\mathbb{Z}/4\mathbb{Z}$, and
     $\mathbb{Z}/5\mathbb{Z}$.

2. **Finiteness of the weighted Davenport constant and kernel-cover compactness (Sections 1, 2, 4)**:
   - **Theorem 4.1** (`weightedDavenportConstant_le_iff_kernelCover`,
     `weightedDavenportConstant_eq_sInf_kernelCover`): for $\mathbf{0} \notin \Psi$ and $n \ge 1$,
     $\mathrm{D}_{\Psi}(G) \le n$ if and only if $F^n$ is covered by the canonical kernel family
     $\mathcal{K}_n(\Psi)$ of nonzero induced universal homomorphisms
     $\operatorname{ind}[\boldsymbol{\eta}] : F^n \to G$.
   - **Proposition 4.2** (`exists_finite_leftCoset_cover_ker_of_kernelCover`) and **Theorem B**
     (`weightedDavenportConstant_lt_top_tfae_of_finite`): for any nonempty finite subset
     $\Psi \subseteq \operatorname{Hom}(F, G)$, TFAE: (i) $\mathrm{D}_{\Psi}(G) < \infty$,
     (ii) $F$ is covered by finitely many cosets of kernels $\ker(\tau)$ ($\tau \in \Psi$), and
     (iii) some $\tau \in \Psi$ has finite quotient $F / \ker(\tau)$ (via B. H. Neumann's coset
     covering theorem).
   - **Example 4.3** (`weightedDavenportConstant_int_end_ne_zero`,
     `not_exists_finite_kernelCover_int`): for $F = G = \mathbb{Z}$ and
     $\Psi = \operatorname{End}(\mathbb{Z}) \setminus \{0\}$, $\mathrm{D}_{\Psi}(\mathbb{Z}) = 2$,
     whereas $\mathbb{Z}^n$ has no finite kernel subcover at any level $n$.
   - **Proposition 4.4** (`exists_finite_subcover_kernelCover_iff_of_zero_not_mem`,
     `exists_finite_subcover_kernelCover_eq_iff_of_zero_not_mem`): equivalence between existence of
     a finite subcover of $\mathcal{K}_n(\Psi)$ and existence of a finite reduction
     $\Psi_0 \subseteq \Psi$ with $\mathrm{D}_{\Psi_0}(G) \le n$ under the explicit hypothesis
     $\mathbf{0} \notin \Psi$ (together with counterexamples for $\mathbf{0} \in \Psi$; see
     [Formalization Notes](#formalization-notes)).
   - **Definition 4.5, Remark 4.6, Lemma 4.7, and Proposition 4.8**
     (`IsKernelCoverCompact`, `IsUniformlyKernelCoverCompact`,
     `IsUniformlyKernelCoverCompact.isKernelCoverCompact`,
     `weightedDavenportConstant_lt_top_of_finite_quotient_ker`, `effectiveKernel`,
     `isUniformlyKernelCoverCompact_of_finite_quotient_effectiveKer`): $\Psi$-kernel-cover
     compactness, uniform $\Psi$-kernel-cover compactness, and sufficiency of finiteness of
     $F / N_{\Psi}$ where $N_{\Psi} = \bigcap_{\psi \in \Psi} \ker(\psi)$.

## Shared Carriers Reused

- Finite abelian Davenport constant, zero-sum-free multisets, quotient Davenport inequality
  (Lemma 3.2, `AddCommGroup.add_davenportConstant_sub_one_le`), invariant-factor decomposition, and
  Olson's $p$-group Davenport theorem from `PaperLib.GroupTheory.FiniteAbelian.{Davenport,InvariantFactors,Olson}`.
- B. H. Neumann's finite coset-cover theorem (`AddSubgroup.exists_finiteIndex_of_leftCoset_cover`)
  from `Mathlib.GroupTheory.CosetCover`, Chevalley–Warning
  (`char_dvd_card_solutions_of_fintype_sum_lt`) from `Mathlib.FieldTheory.ChevalleyWarning`, and
  universal direct-sum maps (`DirectSum.toAddMonoid`) from `Mathlib.Algebra.DirectSum.Basic`.

## Section-to-Module Mapping

| Module (`Papers/arxiv_2607_02132/`) | Paper Sections & Results (`arXiv:2607.02132v1`) |
| :--- | :--- |
| `Defs.lean` | Sections 1–2: finite sequences over additive abelian groups (`Multiset G` / `ofFn`), subsequence sums $\Sigma(T)$ (`subseqSums`), zero-sum submonoid $\mathcal{B}(G)$ (`zeroSumSubmonoid`), minimal zero-sum atoms $\mathcal{A}(G)$ (`IsMinimalZeroSum`, `minimalZeroSumSequences`). |
| `MinimalSets.lean` | Sections 1–2: universal zero-sum invariant $\mathsf{d}_{\Omega}(G)$ (Definition 1.1, `universalZeroSumInvariant`), antitonicity (Remark 2.2, `universalZeroSumInvariant_anti`), minimal sets representing $\omega$ and $\mathrm{D}(G)$ (Question 1.2 & Definition 2.1, `IsMinimalZeroSumSetFor`, `IsMinimalDavenportSet`), identity $\mathrm{D}(G) = \mathsf{d}_{\mathcal{A}(G)}(G)$ (`universalZeroSumInvariant_minimalZeroSumSequences`), isolating-sequence characterization, and isomorphism invariance. |
| `WeightedDefs.lean` | Section 2: homomorphism-weighted images $\Psi(V)$ (`weightedImages`), $\Psi$-weighted zero-sum-free sequences (`IsWeightedZeroSumFree`), and weighted Davenport constant $\mathrm{D}_{\Psi}(G) \in \mathbb{N}_{\infty}$ (Definition 2.3, `weightedDavenportConstant`). |
| `RankTwoDavenport.lean` | Section 3, Lemma 3.1 (`\label{Lemma Davenport precise value}`, `davenportConstant_chain_le_and_eq`) via short zero-sum bound in $(\mathbb{Z}/p\mathbb{Z})^2$ and rank-two Davenport formula (`davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two`). Lemma 3.2 is reused directly from `AddCommGroup.add_davenportConstant_sub_one_le`. |
| `Lifting.lean` | Section 3, Lemma 3.4 (`\label{Lemma:lifting}`, `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one`) and generalized subgroup/embedding lifting criteria (`universalZeroSumInvariant_sdiff_eq_davenportConstant_of_subgroup`, `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_injective`). |
| `PositiveGroups.lean` | Section 1 (Theorem A positive cases): minimality of $\mathcal{A}(G)$ for $\mathbb{Z}/4\mathbb{Z}$ (`isMinimalDavenportSet_zmod_four`), $\mathbb{Z}/5\mathbb{Z}$ (`isMinimalDavenportSet_zmod_five`), and $(\mathbb{Z}/2\mathbb{Z})^r$ for $r \ge 1$ (`isMinimalDavenportSet_pi_zmod_two`). |
| `CyclicNegative.lean` | Section 1 (Theorem A cyclic obstruction): non-minimality of $\mathcal{A}(\mathbb{Z}/m\mathbb{Z})$ for every $m \ge 6$ (`exists_nonIsolatable_zmod_of_six_le`, `not_isMinimalDavenportSet_zmod_of_six_le`). |
| `RankTwoNegative.lean` | Section 1 (Theorem A rank-two obstructions): explicit Lemma 3.4 witnesses and non-minimality of $\mathcal{A}(G)$ for $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (`not_isMinimalDavenportSet_zmod_two_prod_zmod_four`) and $(\mathbb{Z}/5\mathbb{Z})^2$ (`not_isMinimalDavenportSet_zmod_five_prod_zmod_five`). |
| `TheoremA.lean` | Section 1, **Theorem A** (`isMinimalDavenportSet_iff_of_exponent_ne_three`). |
| `VAtom.lean` | Section 3, Lemma 3.3 (`\label{Lemma:Vatom}`, `vSeq`, `isMinimalZeroSum_vSeq`, `subseqSums_vSeq`, `exists_minimalZeroSum_cons_vSeq_ne`) and the $r \ge 5$ direction of Theorem 3.5 (`not_isMinimalDavenportSet_pi_zmod_three_of_five_le`). |
| `ElemAbelianThreeRref.lean` | Section 3: $\mathbb{F}_3$ reduced row-echelon pivot decomposition and single-coordinate deletion lemmas (`exists_rref_decomp`, `exists_coord_no_single_two_k2`, `exists_coord_no_single_two_k3`) supporting coordinate isolation for $1 \le r \le 4$. |
| `ElemAbelianThreeSubspace.lean` | Section 3: $\mathbb{F}_3$-syzygy subspace coordinate-isolation lemma (`exists_isolating_finset_of_atomSubspace`) underlying $1 \le r \le 4$. |
| `ElemAbelianThree.lean` | Section 3: positive minimality of $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ for $1 \le r \le 4$ (`isMinimalDavenportSet_pi_zmod_three_of_le_four`). |
| `Classification.lean` | Section 3, **Theorem 3.5** (`isMinimalDavenportSet_pi_zmod_three_iff`, `isMinimalDavenportSet_iff_of_addEquiv_pi_zmod_three`) and **Theorem 3.6** (`isMinimalDavenportSet_iff_classification`), together with concrete intended-domain instantiations. |
| `KernelCover.lean` | Section 4: universal direct-sum homomorphisms $\operatorname{ind}[\boldsymbol{\eta}]$ (`indDirectSum`, `indHom`), canonical kernel family $\mathcal{K}_n(\Psi)$ (`kernelCoverSet`), **Theorem 4.1** (`weightedDavenportConstant_le_iff_kernelCover`, `weightedDavenportConstant_eq_sInf_kernelCover`), **Proposition 4.2** (`exists_finite_leftCoset_cover_ker_of_kernelCover`), **Lemma 4.7** (`weightedDavenportConstant_lt_top_of_finite_quotient_ker`), and **Theorem B** (`weightedDavenportConstant_lt_top_tfae_of_finite`). |
| `KernelCoverCompactness.lean` | Section 4: **Example 4.3** (`weightedDavenportConstant_int_end_ne_zero`, `not_exists_finite_kernelCover_int`), **Proposition 4.4** counterexamples and repaired equivalences (`exists_finite_reduction_not_kernelCover_of_zero_mem`, `exists_finite_reduction_nonempty_not_kernelCover_of_zero_mem`, `exists_finite_subcover_kernelCover_iff_of_zero_not_mem`, `exists_finite_subcover_kernelCover_eq_iff_of_zero_not_mem`), **Definition 4.5 & Remark 4.6** (`IsKernelCoverCompact`, `IsUniformlyKernelCoverCompact`), and **Proposition 4.8** (`effectiveKernel`, `isUniformlyKernelCoverCompact_of_finite_quotient_effectiveKer`). |

## Formalization Notes

This document records mathematical discrepancies encountered while formalizing
Guoqing Wang, *"The universal zero-sum invariant and weighted zero-sum for infinite abelian
groups II"*, `arXiv:2607.02132v1` (2026-07-02), in Lean 4.

### 1. Section 4, Proposition 4.4 (`UniversalZeroSumInvariantII.tex`, lines 635–688, `arXiv:2607.02132v1`)

### Source statement and proof step

In Section 4 (`UniversalZeroSumInvariantII.tex`, lines 635–654 of
`arXiv:2607.02132v1`), the fourth numbered result (following Theorem 4.1, Proposition 4.2, and
Example 4.3) states:

> Let $F$ and $G$ be abelian groups, let $\varnothing \neq \Psi \subseteq \operatorname{Hom}(F, G)$,
> and let $n \ge 1$. Then the following two conclusions are equivalent:
> (i) the canonical kernel cover
> $F^n = \bigcup_{\boldsymbol{\eta} \in (\Psi \cup \{\mathbf{0}\})^n \setminus \{(\mathbf{0}, \ldots, \mathbf{0})\}} \ker(\operatorname{ind}[\boldsymbol{\eta}])$
> has a finite subcover;
> (ii) there exists a finite subset $\Psi_0 \subseteq \Psi$ such that $\mathrm{D}_{\Psi_0}(G) \le n$.

Both directions of the proof (lines 676–677 and 680–685) invoke Theorem 4.1
(`\label{thm:kernel-cover}`, lines 463–466), which explicitly assumes
$\varnothing \neq \Psi \subseteq \operatorname{Hom}(F, G) \setminus \{\mathbf{0}\}$, i.e.,
$\mathbf{0} \notin \Psi$. In Proposition 4.4, the exclusion $\mathbf{0} \notin \Psi$ is omitted from
the hypothesis.

### Discrepancy when $\mathbf{0} \in \Psi$

When $\mathbf{0} \in \Psi$, the singleton $\Psi_0 = \{\mathbf{0}\} \subseteq \Psi$ is finite and
satisfies $\mathrm{D}_{\Psi_0}(G) = 1 \le n$ for every $n \ge 1$, because any 1-term sequence $x$
in $F$ satisfies $\mathbf{0}(x) = 0_G$. However, the index set
$(\Psi \cup \{\mathbf{0}\})^n \setminus \{(\mathbf{0}, \ldots, \mathbf{0})\}$ explicitly excludes
the all-zero tuple $(\mathbf{0}, \ldots, \mathbf{0})$, so Condition (ii) need not imply that the
canonical kernel family covers $F^n$ (or admits a finite subcover):

- For $F = G = \mathbb{Z}$, $\Psi = \{\mathbf{0}\}$, and $n = 1$, the index set
  $(\Psi \cup \{\mathbf{0}\})^1 \setminus \{(\mathbf{0})\}$ is empty, while $\Psi_0 = \{\mathbf{0}\}$
  satisfies $\mathrm{D}_{\Psi_0}(\mathbb{Z}) = 1 \le 1$.
- Even when the canonical kernel family is nonempty, for $F = G = \mathbb{Z}$,
  $\Psi = \{\mathbf{0}, \mathrm{id}_{\mathbb{Z}}\}$, and $n = 1$, the only nonzero tuple in
  $(\Psi \cup \{\mathbf{0}\})^1$ is $(\mathrm{id}_{\mathbb{Z}})$ with kernel $\{0\} \subsetneq \mathbb{Z}$,
  which does not cover $\mathbb{Z}^1$, while $\Psi_0 = \{\mathbf{0}\} \subseteq \Psi$ still
  satisfies $\mathrm{D}_{\Psi_0}(\mathbb{Z}) = 1 \le 1$.

### Formalized counterexamples and repaired statements

In `Papers/arxiv_2607_02132/KernelCoverCompactness.lean` (inside
`namespace Papers.arxiv_2607_02132`):

- **Counterexamples for $\mathbf{0} \in \Psi$**:
  - `exists_finite_reduction_not_kernelCover_of_zero_mem` ($F = G = \mathbb{Z}$,
    $\Psi = \{0\}$, $n = 1$).
  - `exists_finite_reduction_nonempty_not_kernelCover_of_zero_mem` ($F = G = \mathbb{Z}$,
    $\Psi = \{0, \mathrm{id}_{\mathbb{Z}}\}$, $n = 1$, where $\mathcal{K}_1(\Psi) \neq \varnothing$).
- **Repaired equivalences with $0 \notin \Psi$ made explicit**:
  - `exists_finite_subcover_kernelCover_iff_of_zero_not_mem`: for $\mathbf{0} \notin \Psi$ and
    $n > 0$ (noting that when $\Psi = \varnothing$, both sides are false since
    $\mathcal{K}_n(\varnothing) = \varnothing$ and $\mathrm{D}_{\varnothing}(G) = \infty$),
    $\mathcal{K}_n(\Psi)$ admits a finite subcollection covering $F^n$ if and only if there exists
    a finite subset $\Psi_0 \subseteq \Psi$ with $\mathrm{D}_{\Psi_0}(G) \le n$.
  - `exists_finite_subcover_kernelCover_eq_iff_of_zero_not_mem`: for $\mathbf{0} \notin \Psi$ and
    $\mathrm{D}_{\Psi}(G) = n < \infty$, $\mathcal{K}_n(\Psi)$ admits a finite subcollection
    covering $F^n$ if and only if there exists a finite subset $\Psi_0 \subseteq \Psi$ with
    $\mathrm{D}_{\Psi_0}(G) = \mathrm{D}_{\Psi}(G)$.
