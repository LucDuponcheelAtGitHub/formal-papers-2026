# Formalization of *An Erdős–Ko–Rado Result for Some Principal Series Representations*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled source `EPS260402.tex` of `arXiv:2604.01953v2`.

### 1. Left-Coset Extremal Families in the Uniqueness Conjecture (`Conjecture`, Section 1.2, lines 178–182)

- **Source statement**: Following Theorem 1.1, the paper conjectures that under the same hypotheses, if $S_1, S_2 \subseteq \mathrm{GL}_2(q)$ are cross-$1$-intersecting with respect to $V_{m, 0}$ and satisfy $\sqrt{|S_1| \cdot |S_2|} = |\mathrm{GL}_2(q)| / \ell$, then $S_1 = S_2 = H := \{g \in \mathrm{GL}_2(q) \mid \log_\varepsilon(\det g) \equiv 0 \pmod{\ell}\}$.
- **Formalization note**: Left translation $(S_1, S_2) \mapsto (a S_1, a S_2)$ by any element $a \in \mathrm{GL}_2(q)$ satisfies $(a g_2)^{-1} (a g_1) = g_2^{-1} g_1$ and preserves cardinalities, so every left coset pair $(aH, aH)$ is cross-$1$-intersecting and attains $\sqrt{|aH| \cdot |aH|} = |\mathrm{GL}_2(q)| / \ell$. Choosing $a \notin H$ (for instance $a = c_3(\varepsilon, 1) = \mathrm{diag}(\varepsilon, 1)$, where $\log_\varepsilon(\det a) = 1 \not\equiv 0 \pmod{\ell}$) yields an extremal pair $(aH, aH)$ with $aH \ne H$. In Lean, `Papers.arxiv_2604_01953.EqualityConjecture` states the literal $S_1 = S_2 = H$ formulation, `Papers.arxiv_2604_01953.crossIntersecting_leftCoset_detKerSubgroup` proves equality for every left coset $(aH, aH)$, and `Papers.arxiv_2604_01953.not_equalityConjecture` (instantiated on $\mathbb{F}_7$ in `Papers.arxiv_2604_01953.exists_main_thm_witness_zmod7`) establishes that the literal conjecture fails without allowing left-coset translates.

### 2. Normalization Scalar in the Weighted Adjacency Matrix $A_G$ (Section 4.4, line 768)

- **Source statement**: Section 4.4 defines $w = (2 \cdot m \cdot |\mathrm{GL}_2(q)|)^{-1} (w_1, w_2, w_3, w_4)^T$ (line 753) and $\Gamma_i := m^{-1} \cdot \mathrm{Cay}(\mathrm{GL}_2(q), \mathfrak{C}_i)$ (line 679), and then defines $A_G := m^{-1} \cdot \sum_{i = 1}^4 w_i \cdot \mathrm{Cay}(G, \mathfrak{C}_i)$ (line 768) with eigenvalues $\theta_1 = \ell - 1$ (multiplicity $1$) and $\theta_2 = -1$.
- **Formalization note**: Because $(w_1, w_2, w_3, w_4)^T = (2 m |\mathrm{GL}_2(q)|) w$, the unnormalized combination $A_G = m^{-1} \sum_{i = 1}^4 w_i \mathrm{Cay}(G, \mathfrak{C}_i)$ equals $(2 m |\mathrm{GL}_2(q)|) \tilde{A}_G$, where $\tilde{A}_G = \sum_{i = 1}^4 w^{(i)} \Gamma_i = (2 m^2 |\mathrm{GL}_2(q)|)^{-1} \sum_{i = 1}^4 w_i \mathrm{Cay}(G, \mathfrak{C}_i)$ is the normalized combination whose eigenvalues satisfy $\theta_1 = \ell - 1$ with multiplicity $1$ and $\theta_2 = -1$ (`count_ell_sub_one_roots_normalizedWeightedAdjMatrix`, `neg_one_mem_roots_normalizedWeightedAdjMatrix`), whereas $A_G \mathbf{1} = 2 m |\mathrm{GL}_2(q)| (\ell - 1) \mathbf{1} \ne (\ell - 1) \mathbf{1}$ (`mulVec_unnormalizedWeightedAdjMatrix_const_and_ne`). The positive scalar $2 m |\mathrm{GL}_2(q)| > 0$ cancels in the Hoffman ratio $|\theta_2| / (\theta_1 + |\theta_2|) = 1 / \ell$. Both operators (`normalizedWeightedAdjMatrix` and `unnormalizedWeightedAdjMatrix`) are formalized in [`HoffmanBound.lean`](Papers/arxiv_2604_01953/HoffmanBound.lean).

### 3. Largest-Modulus Row-Sum Condition $\theta_1 = r$ in the Sign-Indefinite Weighted Hoffman Bound (Theorem 3.2, Section 3, lines 287–292)

- **Source statement**: Theorem 3.2 states that if $A$ is a real symmetric zero-diagonal weighted adjacency matrix of an $n$-vertex graph $\Gamma$ with eigenvalues $|\theta_1| \ge |\theta_2| \ge \dots \ge |\theta_n|$ and positive constant row sum $r > 0$, then any cross-independent subsets $S_1, S_2 \subseteq V(\Gamma)$ satisfy $\sqrt{(|S_1|/n)(|S_2|/n)} \le |\theta_2| / (\theta_1 + |\theta_2|)$.
- **Formalization note**: When $A$ is allowed to have negative edge weights (as in Section 4.4, where $w_1 < 0$), positive constant row sum $r > 0$ (and even $\theta_1 > |\theta_2|$) does not automatically force the largest-modulus eigenvalue $\theta_1$ to equal $r$: on the $6$-vertex graph $K_4 \sqcup K_2$, `SimpleGraph.exists_weightedAdjSet_mulVec_one_and_lt_sqrt_fin_six` constructs a weighted adjacency matrix with constant row sum $r = 1 > 0$ and descending-modulus spectrum $(3, -2, -2, 1, 1, -1)$ for which $|\theta_2|/(\theta_1 + |\theta_2|) = 2/5 < \sqrt{2}/3 = \sqrt{(|S_1|/6)(|S_2|/6)}$. In Lean, `SimpleGraph.weighted_hoffman_cross_le_of_antitone_abs_roots` explicitly includes the hypothesis that the top eigenvalue equals $r$ (while `SimpleGraph.weighted_hoffman_cross_le_of_roots_charpoly_erase` bounds the root multiset after erasing one copy of $r$). In Section 4.4 of the paper, $\tilde{A}_G \mathbf{1} = (\ell - 1)\mathbf{1}$ (`mulVec_normalizedWeightedAdjMatrix_const`) and every non-trivial irreducible block has $|\lambda| \le 1 < \ell - 1$ (`abs_re_normalizedCayleyEigenvalue_le_one`), so $\theta_1 = r = \ell - 1$ holds unconditionally.

## Source & Attribution

- **Title**: *An Erdős–Ko–Rado result for some principal series representations*
- **Author(s)**: Jiaqi Liao, Guiying Yan
- **Copyright**: Copyright © 2026 Jiaqi Liao, Guiying Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01953 (`arXiv:2604.01953v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes `arXiv:2604.01953v2` (`EPS260402.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or placeholders:

- **Main Theorem (Theorem 1.1)**: Given a finite field $\mathbb{F}_q$ of odd cardinality $q$ with $q - 1 = \ell \cdot m$, where $\ell$ is an odd prime and $\ell \nmid m$, let $V_{m, 0}$ be the irreducible principal series representation of $\mathrm{GL}_2(q)$ induced from the Borel character $\mathrm{diag}(a, d) \mapsto \mu_m(a)$. For any two cross-$1$-intersecting subsets $S_1, S_2 \subseteq \mathrm{GL}_2(q)$ (meaning $\dim_{\mathbb{C}} \{v \in V_{m, 0} \mid g_1 v = g_2 v\} \ge 1$ for all $g_1 \in S_1, g_2 \in S_2$), we prove that
  $$\max_{(S_1, S_2)} \sqrt{|S_1| \cdot |S_2|} = \frac{|\mathrm{GL}_2(q)|}{\ell},$$
  formalized in both greatest-element form (`Papers.arxiv_2604_01953.main_thm_isGreatest`) and supremum form (`Papers.arxiv_2604_01953.main_thm_sSup`), and witnessed concretely on $\mathbb{F}_7$ ($q = 7, \ell = 3, m = 2$, maximum $2016 / 3 = 672$) in `Papers.arxiv_2604_01953.exists_main_thm_witness_zmod7`.
- **Equality Conjecture (`Conjecture`, Section 1.2)**: We formalize the uniqueness conjecture $S_1 = S_2 = H := \{g \in \mathrm{GL}_2(q) \mid \log_\varepsilon(\det g) \equiv 0 \pmod{\ell}\}$ (`Papers.arxiv_2604_01953.EqualityConjecture`), show that every left coset pair $(aH, aH)$ ($a \in \mathrm{GL}_2(q)$) is cross-$1$-intersecting and attains equality (`Papers.arxiv_2604_01953.crossIntersecting_leftCoset_detKerSubgroup`), and disprove the literal $S_1 = S_2 = H$ statement whenever $a \notin H$ (`Papers.arxiv_2604_01953.not_equalityConjecture`). See `## Formalization Notes` for details.

## Module Overview

- [`Papers/arxiv-2604.01953.lean`](Papers/arxiv_2604_01953/): Root umbrella module exporting all paper formalization leaves.
- [`Defs.lean`](Papers/arxiv_2604_01953/Defs.lean): Quadratic field extension $\mathbb{K}_q = \mathbb{F}_q[\sqrt{\varepsilon}]$, norm-compatible cyclic generators $\varepsilon$ and $\omega$, complex multiplicative characters $\mu_i, \lambda_i$, explicit Borel-equivariant function model $V_{m, n}$ and its equivalence with `TauCeti.GL2PrincipalSeries`, conjugacy representatives $c_1, c_2, c_3, c_4$, fixed-point dimension $\eta$, `CrossIntersecting`, Cayley graph reformulation, and subgroup $H$.
- [`Conjugacy.lean`](Papers/arxiv_2604_01953/Conjugacy.lean): Within-family conjugacy criteria, pairwise disjointness, individual conjugacy class sizes ($1, q^2 - 1, q^2 + q, q^2 - q$), and class counts (Lemma 4.1 and Remark).
- [`Transversals.lean`](Papers/arxiv_2604_01953/Transversals.lean): Borel transversals $T_1$ and $T_2$ of $\mathrm{GL}_2(q)$ and equivariant coordinate linear equivalences for $V_{m, 0}$.
- [`Derangements.lean`](Papers/arxiv_2604_01953/Derangements.lean): Fixed-space dimension formulas for $\eta(g)$ (Lemma 4.4), derangement characterization $\eta(g) = 0$ (Corollary 4.5), and proof that $H$ is $1$-intersecting.
- [`CharacterTable.lean`](Papers/arxiv_2604_01953/CharacterTable.lean): Exhaustion of irreducible representations of $\mathrm{GL}_2(q)$, Table 12.5(I)–(IV) character evaluations, sum domains $C, D, E$, character sums $\sigma_C, \sigma_D, \sigma_E^{(1)}, \sigma_E^{(2)}$, and disjoint partition of derangements into $\mathfrak{C}_1 \cup \mathfrak{C}_2 \cup \mathfrak{C}_3 \cup \mathfrak{C}_4$.
- [`CharacterSums.lean`](Papers/arxiv_2604_01953/CharacterSums.lean): Exact evaluations of $\sigma_C, \sigma_D, \sigma_E^{(1)}, \sigma_E^{(2)}$ (Lemma 4.10).
- [`CayleyEigenvalues.lean`](Papers/arxiv_2604_01953/CayleyEigenvalues.lean): Eigenvalues of $\mathrm{Cay}(\mathrm{GL}_2(q), \mathfrak{C}_i)$ across all four irreducible representation families (**O**, **S**, **P**, **W**).
- [`EigenvalueBounds.lean`](Papers/arxiv_2604_01953/EigenvalueBounds.lean): Eigenvalues of the scaled Cayley graphs $\Gamma_i = m^{-1} \cdot \mathrm{Cay}(\mathrm{GL}_2(q), \mathfrak{C}_i)$ (Lemma 4.11) and odd/even row proportionality (`Remark`).
- [`HoffmanBound.lean`](Papers/arxiv_2604_01953/HoffmanBound.lean): Linear programming matrix $\mathcal{L}$, weight vector $w$, verification of $\mathcal{L} \cdot w$, eigenvalue gap $\theta_1 = \ell - 1$ (multiplicity $1$) vs. $|\theta_2| = 1$, and Hoffman ratio upper bound.
- [`Main.lean`](Papers/arxiv_2604_01953/Main.lean): Main theorem (Theorem 1.1), left-coset extremal families and disproof of the literal uniqueness conjecture, and concrete $\mathbb{F}_7$ witness.
- `## Formalization Notes`: Statement discrepancies and formalization notes relative to `arXiv:2604.01953v2`.
