# Zero-Divisors of Gorenstein Rings (`arXiv:2609.36021v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *"Zero-divisors of Gorenstein rings"* by Ganesh S. Kadu
and Vishnu B. Tanpure (`arXiv:2609.36021v1`, unversioned identifier `arXiv:2609.36021v1`), exported via
[`Papers/arxiv_2609_36021.lean`](Papers/arxiv_2609_36021/).

## Source & Attribution

- **Title**: *Zero divisors of Gorenstein Rings* (*Zero-divisors of Gorenstein rings* in manuscript header)
- **Author(s)**: Ganesh S. Kadu, Vishnu B. Tanpure (listed as `Ganesh S. Kadu, Vishnu Tanpure` in source metadata)
- **Copyright**: Copyright © 2026 Ganesh S. Kadu, Vishnu Tanpure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36021 (`arXiv:2609.36021v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, example, remark, and cited algebraic
prerequisite in `arXiv:2609.36021v1` is formalized unconditionally in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound` only — zero `sorry`s, zero external `megatheorem`
pillars, and zero open-conjecture hypotheses). In particular, both the local Gorenstein
characterizations from Bruns and Herzog `[BH, 3.2.15]` (Preliminaries 2.8) and the finite-ring
compressed-graph classification of Anderson and LaGrange `[ALB, Corollary 2.10]` invoked in the
proof of Theorem 6.2 are proved directly from Mathlib foundations.

Standard commutative-algebra conventions that are tacit in the manuscript — such as $1 \neq 0$
(`[Nontrivial R]`) when excluding the empty product in Theorem B / Theorem 6.2, and `¬ IsReduced S`
when taking the non-empty zero-divisor graph of a local Artinian ring $S$ in Lemma 3.5 — are made
explicit in theorem signatures, with sharpness witnesses verifying their necessity. One minor
statement discrepancy in Theorem 6.2(3) concerning the unit annihilator class $[1]_E = R^\times$ is
documented with Lean counterexamples and repaired formulations under `## Formalization Notes` below.

## Mathematical Summary

For a commutative ring $R$, three simple graphs on the nonzero zero divisors $Z^*(R)$ are compared:
- the zero-divisor graph $\Gamma(R)$ (`SimpleGraph.zeroDivisorGraph R`),
- the associate class graph $\Gamma_A(R)$ (`associateClassGraph R`, modulo unit multiplication $a \sim b$), and
- the compressed zero-divisor graph $\Gamma_E(R)$ (`compressedZeroDivisorGraph R`, modulo equal annihilators $\mathrm{ann}(a) = \mathrm{ann}(b)$),

connected by the natural surjections $\eta = \varphi \circ \psi$.

For any graph $G$ of diameter at most $3$, the vertex set partitions into the boundary $B(G)$
(vertices at distance $3$ from some vertex) and the core $C(G) = V(G) \setminus B(G)$, making the
set $D(G)$ of core-dominating vertices an isomorphism invariant. Writing any commutative Artinian
ring $R$ as a product $\prod_{i=1}^k R_i \times \prod_{j=1}^m K_j$ of non-reduced Artinian local
rings $(R_i, \mathfrak{m}_i, k_i)$ and fields $K_j$, the formalization computes $C(\Gamma(R))$,
$|D(\Gamma(R))|$, and $|D(\Gamma_E(R))| = 2^k - 1 + m + \delta$, and proves the lower bound
$|D(\Gamma_A(R))| \ge \prod_{i=1}^k (1 + P_i) - 1 + m$ in $\mathbb{N}_\infty$, where $P_i$ counts
associate classes in $\mathrm{Soc}(R_i) \setminus \{0\}$ ($P_i = 1$ if $R_i$ is Gorenstein and
$P_i \ge 3$ otherwise). This yields:

1. **Theorem A / Theorem 5.7** (`isArtinianGorenstein_mainA_tfae`,
   `isArtinianGorenstein_iff_nonempty_associateClassGraph_iso`): a commutative Artinian ring $R$ is
   Gorenstein if and only if $\Gamma_A(R) \simeq_g \Gamma_E(R)$ as abstract graphs, if and only if
   $|D(\Gamma_A(R))| = |D(\Gamma_E(R))|$, if and only if $\varphi : \Gamma_A(R) \to \Gamma_E(R)$ is
   a graph isomorphism.
2. **Theorem B / Theorem 6.2** (`andersonLaGrange_mainB_tfae`,
   `nonempty_zeroDivisorGraph_iso_compressed_iff`): a nontrivial non-field commutative Artinian ring
   $R$ satisfies $\Gamma(R) \simeq_g \Gamma_E(R)$ if and only if $R \cong \mathbb{Z}_2^n$ ($n \ge 2$),
   $R \cong \mathbb{Z}_4$, or $R \cong \mathbb{Z}_2[X] / (X^2)$.

## Section-to-Module Mapping

| Manuscript Section & Results (`arXiv:2609.36021v1`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| **§1 Introduction** (diagram $\eta = \varphi \circ \psi$, Theorems A & B) | [`CompressedGraphs.lean`](Papers/arxiv_2609_36021/CompressedGraphs.lean), [`DominationCounts.lean`](Papers/arxiv_2609_36021/DominationCounts.lean), [`AndersonLaGrange.lean`](Papers/arxiv_2609_36021/AndersonLaGrange.lean) | `associateToCompressed_comp_toAssociateVertex`, `isArtinianGorenstein_iff_nonempty_associateClassGraph_iso`, `nonempty_zeroDivisorGraph_iso_compressed_iff` |
| **§2 Preliminaries 2.1–2.5, 2.10–2.12** (annihilator/associate classes, $\Gamma_E(R)$, $\Gamma_A(R)$, connectedness, diameter $\le 3$) | [`CompressedGraphs.lean`](Papers/arxiv_2609_36021/CompressedGraphs.lean) | `elemAnnihilator`, `annihilatorClass`, `associateClass`, `CompressedVertex`, `compressedZeroDivisorGraph`, `AssociateVertex`, `associateClassGraph`, `compressedZeroDivisorGraph_diam_le_three`, `associateClassGraph_diam_le_three` |
| **§2 Preliminaries 2.6–2.8, 2.10** & **§4 Notation 4.4** | [`ArtinianProduct.lean`](Papers/arxiv_2609_36021/ArtinianProduct.lean), [`GorensteinReflexivity.lean`](Papers/arxiv_2609_36021/GorensteinReflexivity.lean) | `localSocle`, `zeroDivisors_eq_maximalIdeal`, `isGorensteinArtin_iff_finrank_localSocle_eq_one`, `isGorensteinArtin_prelim_tfae`, `artinianEquivPiLocalization`, `IsArtinianGorenstein`, `SplitArtinianProd`, `exists_splitArtinianProd_ringEquiv` |
| **§2.9 & §3 Gorenstein rings and equivalence relations** (Lemma 3.1 `\label{lem:socorbits}`, Example 3.2 `\label{ex:basic}`, Theorem 3.3 `\label{thm:gor-nat}`, Lemma 3.5 `\label{lem:unique-univ}`) | [`GorensteinRelations.lean`](Papers/arxiv_2609_36021/GorensteinRelations.lean) | `socleOrbitCard`, `associateClass_eq_punctured_span_line`, `socleOrbitCard_eq_one_iff`, `three_le_socleOrbitCard_of_not_isGorensteinArtin`, `BasicNonGorensteinRing`, `artinianGorenstein_nat_tfae`, `univ_eq_pair_of_mem_universalVerts_ne_localSocle` |
| **§4 Core of the zero-divisor graph** (Def 4.1 `\label{def:core}`, Thm 4.2 `\label{thm:dist3}`, Cor 4.3 `\label{cor:core-transfer}`, Lemma 4.5 `\label{lem:dist}`, Thm 4.6 `\label{thm:core}`, Remark 4.7) | [`CompressedGraphs.lean`](Papers/arxiv_2609_36021/CompressedGraphs.lean), [`CoreStructure.lean`](Papers/arxiv_2609_36021/CoreStructure.lean) | `graphBoundary`, `graphCore`, `dist_eq_three_tfae`, `mem_graphCore_tfae`, `zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff`, `mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff`, `image_val_graphCore_zeroDivisorGraph_splitArtinianProd` |
| **§5 Counting core-dominating vertices** (Def 5.1 `\label{def:D}`, Lemma 5.2 `\label{lem:DinC}`, Prop 5.3 `\label{prop:Dgamma}`, Lemma 5.4 `\label{lem:dS}`, Prop 5.5 `\label{prop:DE}`, Prop 5.6 `\label{prop:DA}`, Thm 5.7 `\label{thm:mainA}`) | [`CoreStructure.lean`](Papers/arxiv_2609_36021/CoreStructure.lean), [`GorensteinRelations.lean`](Papers/arxiv_2609_36021/GorensteinRelations.lean), [`CompressedDominationCount.lean`](Papers/arxiv_2609_36021/CompressedDominationCount.lean), [`DominationCounts.lean`](Papers/arxiv_2609_36021/DominationCounts.lean) | `coreDominatingSet`, `coreDominatingSet_zeroDivisorGraph_subset_graphCore`, `enatCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`, `universalVerts_compressedZeroDivisorGraph_ncard`, `ncard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`, `le_enatCard_coreDominatingSet_associateClassGraph_splitArtinianProd`, `isArtinianGorenstein_mainA_tfae` |
| **§6 Question of Anderson and LaGrange** (Lemma 6.1 `\label{lem:eta-iso}`, `[ALB, Corollary 2.10]`, Claims 1–2, Thm 6.2 `\label{thm:mainB}`) | [`CompressedGraphs.lean`](Papers/arxiv_2609_36021/CompressedGraphs.lean), [`SingletonClassification.lean`](Papers/arxiv_2609_36021/SingletonClassification.lean), [`AndersonLaGrange.lean`](Papers/arxiv_2609_36021/AndersonLaGrange.lean) | `isGraphIso_toCompressedVertex_iff_subsingleton`, `IsAndersonLaGrangeArtinianRing`, `singleton_zds_annihilatorClass_iff_isAndersonLaGrange`, `finite_of_nonempty_zeroDivisorGraph_iso_compressed`, `andersonLaGrange_mainB_tfae` |

## Formalization Notes

1. **Domain of Annihilator Classes in Theorem 6.2(3) (`Gorenstein-Rings.tex:718-730`, `arXiv:2609.36021v1`)**:
   - **Mathematical observation**: Preliminaries 2.2 (`Gorenstein-Rings.tex:177-181`) defines the
     annihilator equivalence relation $a \approx b \iff \mathrm{ann}(a) = \mathrm{ann}(b)$ on all of
     $R$, with equivalence classes $[a]_E = \{x \in R \mid \mathrm{ann}(x) = \mathrm{ann}(a)\}$
     (so $[0]_E = \{0\}$ and $[1]_E = R^\times$ for Artinian $R$, as used in Theorem 3.3(2)). In
     Section 6, Theorem 6.2 (`\label{thm:mainB}`, `Gorenstein-Rings.tex:718-730`), for an Artinian
     ring $R$ that is not a field, condition (3) (`Gorenstein-Rings.tex:723`) is phrased globally
     as *"every annihilator class of $R$ is a singleton"*, and the proof (`Gorenstein-Rings.tex:729`)
     cites Lemma 6.1 (`\label{lem:eta-iso}`, `Gorenstein-Rings.tex:706-709`) for $(3) \Leftrightarrow (2)$.
     However, Lemma 6.1 characterizes when $\eta : \Gamma(R) \to \Gamma_E(R)$ is a graph isomorphism
     by $|[a]_E| = 1$ for every nonzero zero divisor $a \in Z^*(R)$, not for every $a \in R$. For
     $R = \mathbb{Z}_4$ and $R = \mathbb{Z}_2[x] / (x^2)$ — both listed in Theorem 6.2(4) — the
     zero-divisor class is a singleton ($[2]_E = \{2\}$ and $[\bar{x}]_E = \{\bar{x}\}$), so
     conditions (1), (2), and (4) hold, whereas the unit annihilator class $[1]_E = R^\times$ has
     cardinality $2$ ($\{1, 3\}$ in $\mathbb{Z}_4$ and $\{1, 1 + \bar{x}\}$ in $\mathbb{Z}_2[x] / (x^2)$).
   - **Lean counterexamples**: Verified under all standing and local hypotheses of Theorem 6.2
     (`CommRing`, `Nontrivial`, `IsArtinianRing`, `¬ IsField`) in
     [`SingletonClassification.lean`](Papers/arxiv_2609_36021/SingletonClassification.lean):
     - `Papers.arxiv_2609_36021.zmod_four_compressed_iso_and_unit_class_witness`
       (`Papers.arxiv_2609_36021.annihilatorClass_zmod_four_one`,
       `Papers.arxiv_2609_36021.ncard_annihilatorClass_zmod_four_one`,
       `Papers.arxiv_2609_36021.not_forall_annihilatorClass_subsingleton_zmod_four`):
       $\mathbb{Z}_4$ (`ZMod 4`) is a nontrivial Artinian non-field ring for which
       `toCompressedVertex (ZMod 4)` is a graph isomorphism, yet `annihilatorClass (ZMod 4) 1` has
       cardinality `2` (`{1, 3}`).
     - `Papers.arxiv_2609_36021.dualRingF2_compressed_iso_and_unit_class_witness`
       (`Papers.arxiv_2609_36021.annihilatorClass_dualRingF2_one`,
       `Papers.arxiv_2609_36021.ncard_annihilatorClass_dualRingF2_one`,
       `Papers.arxiv_2609_36021.not_forall_annihilatorClass_subsingleton_dualRingF2`):
       $\mathbb{Z}_2[X] / (X^2)$ (`DualRingF2`) is a nontrivial Artinian non-field ring for which
       `toCompressedVertex DualRingF2` is a graph isomorphism, yet `annihilatorClass DualRingF2 1`
       has cardinality `2` (`{1, 1 + dualRingF2X}`).
   - **Repaired statements and sharp global classification**:
     - Restricting condition (3) to nonzero zero divisors $a \in Z^*(R)$ (`Ring.nonZeroZeroDivisors R`),
       matching Lemma 6.1 and the proof of Theorem 6.2, restores the full four-way equivalence
       `Papers.arxiv_2609_36021.andersonLaGrange_mainB_tfae` and
       `Papers.arxiv_2609_36021.andersonLaGrange_mainB_ncard_tfae` (together with all downstream
       consequences, including Theorem B `Papers.arxiv_2609_36021.nonempty_zeroDivisorGraph_iso_compressed_iff`)
       in [`AndersonLaGrange.lean`](Papers/arxiv_2609_36021/AndersonLaGrange.lean).
     - Quantifying over *all* $a \in R$ characterizes the Boolean-product subfamily
       $R \cong \mathbb{Z}_2^n$ ($n \ge 2$) alone:
       `Papers.arxiv_2609_36021.forall_annihilatorClass_subsingleton_iff_exists_ringEquiv_pi_zmod_two`
       and `Papers.arxiv_2609_36021.forall_annihilatorClass_ncard_eq_one_iff_exists_ringEquiv_pi_zmod_two`
       in [`SingletonClassification.lean`](Papers/arxiv_2609_36021/SingletonClassification.lean).
