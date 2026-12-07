# Formalization of *Decoding Desarguesian spread codes beyond half minimum distance* (`arXiv:2607.16890v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Decoding Desarguesian spread codes beyond half minimum distance*
- **Author(s)**: Ermes Franch, Chunlei Li, Angelica Piccirillo
- **Copyright**: Copyright © 2026 Ermes Franch, Chunlei Li, Angelica Piccirillo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16890 (`arXiv:2607.16890v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, corollaries, decoding algorithms, finite-field examples, and asymptotic bounds in Sections 2–4, Section 6, and Appendix A of `arXiv:2607.16890v1`. Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

- **Experimental section**: Section 5 (*Experimental Results*, SageMath implementation and simulation curves in Figures 2–4) reports empirical decoding simulations rather than mathematical theorems and is outside the proof scope.
- **Worked examples and non-vacuity**: Worked finite-field examples in $\mathbb{F}_8$, $\mathbb{F}_{16}$, and $\mathbb{F}_{64}$ (Examples 1–2 and Appendix A.3 Problem 1) are formalized explicitly, and a concrete finite-field tower witness over $\mathbb{F}_2 \subset \mathbb{F}_8 \subset \mathbb{F}_{512}$ ($k = 3, d = 1, t = 3, d_S = 4 > 3$) demonstrates unique nearest-neighbour decoding strictly beyond half minimum distance (`exists_galoisField_unique_nnd_beyond_half_min_dist`).
- **Source discrepancies**: Five minor discrepancies in `arXiv:2607.16890v1` (along with a pseudocode typo in Algorithm 3) are documented in [Formalization Notes](#formalization-notes), each backed by a Lean counterexample and a sharp repaired theorem.

## Canonical Shared Carriers

All results are stated directly on canonical mathematical carriers from `Mathlib` and `PaperLib`:

- Subspace codes and metrics: `SubspaceCode.subspaceDist`, `SubspaceCode.IsConstantDimCode`, `SubspaceCode.IsConstantDistCode`, `SubspaceCode.IsMinDistCode`, `SubspaceCode.maxCodeCard` (`PaperLib.InformationTheory.Coding.SubspaceCode`, `PaperLib.InformationTheory.Coding.ConstantDimCode`).
- Projective spreads and partial spreads: `Projectivization.IsPartialSpread`, `Projectivization.IsSpread` (`PaperLib.LinearAlgebra.Projectivization.Spread`).
- Gaussian binomial coefficients, subspace counts, and asymptotic bounds: `qBinom`, `qBinomConst`, `Submodule.natCard_finrank_eq`, `Submodule.natCard_finrank_eq_and_finrank_inf_eq`, `Submodule.qBinom_eq_sum_finrank_inf` (`PaperLib.LinearAlgebra.FiniteDimensional.{GaussianBinomial,GaussianBinomialBounds,SubspaceCount}`).
- Finite field extensions and trace duality: `IntermediateField F E`, `Submodule F E`, `GaloisField p n`, `Algebra.traceForm F E` (`Mathlib`).

## Section-to-Module Mapping

All declarations live inside `namespace Papers.arxiv_2607_16890` and are exported via `Papers/arxiv_2607_16890.lean`.

| Paper section / items | Lean module | Main declarations |
| :--- | :--- | :--- |
| §2, §3.1, App. A.1 (spreads, NND, error model, partition) | `Preliminaries.lean` | `scaledSubspace`, `desarguesianSpread`, `isSpread_desarguesianSpread`, `IsNearestNeighbourDecoded`, `IsUniqueNearestNeighbourDecoded`, `subspaceDist_sup_eq_add_of_disjoint` |
| §3.2 Def. 5, Eqs. (1)–(2), App. A.3 Lemma 6, Eq. (22) | `SubspaceExpansion.lean` | `expandSubspace`, `mulSubspace`, `finrank_expandSubspace_le_mul`, `finrank_expandSubspace_le_min`, `expandSubspace_eq_mulSubspace_span`, `ncard_invMulSet_le`, `ncard_diff_invMulSet_prob_ge` |
| App. A.3 Problem 1 (two-step expansion) | `TwoStepExpansion.lean` | `avgTwoStepExpansionDim`, `avgTwoStepExpansionDim_toSubmodule`, `avgTwoStepExpansionDim_span_one_pair`, `exists_galoisField_two_four_avgTwoStepExpansionDim_ne` |
| Tuple counting helpers for §3.2 | `LinearIndependentCount.lean` | `natCard_linearIndependent`, `natCard_linearIndependent_and_span_eq` |
| §3.2 Prop. 1, Cor. 1, App. A.2 (low-dim expansion prob.) | `LowDimExpansionProb.lean` | `prob_finrank_mulSubspace_eq_mul_of_linearIndependent`, `prob_finrank_expandSubspace_eq_mul_of_linearIndependent` |
| §3.2 Prop. 3, Cor. 2 (full-space expansion prob., trace duality) | `FullExpansionProb.lean` | `prob_mulSubspace_eq_top_nonzero_tuple`, `prob_mulSubspace_eq_top_tuple`, `prob_expandSubspace_eq_scaledSubspace_nonzero_tuple` |
| §3.2 Def. 6, Remark 1 (subspace reduction) | `SubspaceReduction.lean` | `reduceSubspace`, `prob_reduceSubspace_eq_bot_ge`, `prob_reduceSubspace_eq_bot_joint_ge` |
| §3.2 Def. 7, Lemmas 1–2, Eq. (5), Prop. 2 ($\mathbb{F}_{q^k}$-core) | `SubfieldCore.lean` | `subfieldSpan`, `subfieldCore`, `subfieldCoreK`, `expandSubspace_eq_subfieldSpan`, `reduceSubspace_eq_subfieldCore`, `finrank_iInf_ge_sub_mul`, `exists_submodule_K_le_and_finrank_ge` |
| §3.2 $\mathbb{F}_8$ note & Example 1 ($\mathbb{F}_{16}$) | `BinaryFieldExamples.lean` | `galoisField_2_3_non_support_invariance`, `galoisField_2_4_reduction_eq_subfieldCore` |
| §3.2 Example 2 ($\mathbb{F}_{64}$) | `F64ReductionExample.lean` | `galoisField_2_6_reduction_not_subfieldLinear` |
| §3.3–§3.4 ER decoder, Eqs. (3)–(11), Alg. 1, Fig. 1, $\mathrm{Gr}_{\mathbb{F}_{q^k}}(i, \mathbb{F}_{q^n})$ | `ExpandReduceDecoder.lean` | `erDecode`, `erMaxExp`, `maxInterferenceDim`, `prob_erExpansion_and_decode_case1`, `prob_expandSubspace_strict_case2`, `prob_erDecode_eq_bot_case2`, `subfieldGrassmannian`, `subfieldBall` |
| §4.1–§4.2 ERE (Alg. 2, Eqs. (12)–(13')) & Filtered ERE (Alg. 3, Eqs. (14)–(16)) | `RefinedDecoders.lean` | `ereDecode`, `ereMaxExp`, `ere_ratio_lt_iff`, `filteredStep`, `filteredSeq`, `filteredEreMaxExp`, `bayes_filter_prob_ge` |
| §6.1 NND criteria, Defs. 8–9, Theorem 1 (evasive subspaces) | `EvasiveSubspaces.lean` | `IsEvasive`, `IsDesarguesianEvasive`, `IsDesarguesianEvasive.finrank_le_div`, `IsDesarguesianEvasive.cast_finrank_le`, `exists_counterexample_theorem_one_eta_eq_k` |
| §6.1 Props. 4–5, Cor. 3, Lemma 3 (quotient spread $\pi_a(\boldsymbol{\mathcal{D}})$) | `QuotientEvasiveness.lean` | `quotientMap`, `quotientDesarguesianSpread`, `isSpread_quotientDesarguesianSpread`, `isUniqueNearestNeighbourDecoded_of_isEvasive_quotientDesarguesianSpread`, `natCard_disjoint_and_map_quotientMap_div_eq` |
| §6.1 Lemma 4, Props. 6–7 (slice counts & $\mathrm{LB}_\eta$) | `EvasiveCounting.lean` | `evasiveSliceCount`, `deltaQ`, `evasiveLowerBound`, `evasiveLowerBound_le_natCard_isDesarguesianEvasive`, `evasiveLowerBound_eq_natCard_isDesarguesianEvasive_of_le` |
| §6.1 Eqs. (19)–(20) (existence, positivity, NND lower bound) | `EvasiveExistence.lean` | `exists_finrank_eq_and_isDesarguesianEvasive`, `evasiveLowerBound_pos`, `exists_counterexample_evasiveLowerBound_pos`, `evasiveLowerBound_div_le_prob_isUniqueNearestNeighbourDecoded` |
| §6.1 Lemma 5, Cor. 4 ($\partial_q$, $\omega_q$, $\mathrm{UB}_{\eta, \mathrm{Gev}}$) | `GruicaBounds.lean` | `qBinom_alternating_sum`, `partialQ`, `omegaQ`, `partialQ_eq_deltaQ`, `lbGev`, `ubGev`, `partialSpread_ub_ge`, `natCard_isDesarguesianEvasive_le_ubGev` |
| §6.1.1 Eq. (21) & §4.2 (asymptotic threshold $\gamma$, NND limit, witness) | `AsymptoticEvasiveness.lean` | `evasiveThreshold`, `quotientDesarguesianSpread_evasive_prob_near_one`, `quotientDesarguesianSpread_evasive_prob_near_zero`, `tendsto_quotientDesarguesianSpread_evasive_prob_one`, `tendsto_quotientDesarguesianSpread_evasive_prob_zero`, `tendsto_prob_isUniqueNearestNeighbourDecoded_one`, `exists_galoisField_unique_nnd_beyond_half_min_dist` |

## Formalization Notes

This file records minor mathematical discrepancies observed in the compiled source of
Ermes Franch, Chunlei Li, and Angelica Piccirillo, *"Decoding Desarguesian spread codes beyond half
minimum distance"* (`arXiv:2607.16890v1`), together with Lean counterexamples and sharp repaired
statements formalized in `Papers/arxiv_2607_16890/`.

### 1. Boundary condition in Theorem 1 (`ProbabiltyAnalysis.tex`, lines 50–56)

- **Source statement (`arXiv:2607.16890v1`)**: Theorem 1 states that for $n = k r$, the Desarguesian
  spread $\boldsymbol{\mathcal{D}} = \{ b \mathbb{F}_{q^k} \mid b \in \mathbb{F}_{q^n}^* \}$, and
  an integer $1 \le \eta \le k$, every $(\boldsymbol{\mathcal{D}}, \eta)$-evasive $\mathbb{F}_q$-subspace
  $\mathcal{V} \subseteq \mathbb{F}_{q^n}$ satisfies $\dim_q(\mathcal{V}) \le \frac{\eta k r}{\eta + 1}$.
- **Discrepancy**: The upper endpoint $\eta = k$ violates the inequality whenever $n > 0$, because
  the entire ambient space $\mathcal{V} = \mathbb{F}_{q^n}$ intersects every $k$-dimensional spread
  element in dimension $k \le \eta$, yet $\dim_q(\mathbb{F}_{q^n}) = k r > \frac{k^2 r}{k + 1}$.
  (The cited result, Bartoli et al., Corollary 4.9, requires $\eta < k$.)
- **Counterexample**: `exists_counterexample_theorem_one_eta_eq_k`
  (`Papers/arxiv_2607_16890/EvasiveSubspaces.lean`) constructs the tower
  $\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{16}$ ($k = 2$, $r = 2$, $n = 4$, $\eta = 2$)
  where $\top$ is $(\boldsymbol{\mathcal{D}}, 2)$-evasive with dimension $4 > 8/3$.
- **Repaired statement**: `IsDesarguesianEvasive.finrank_le_div`,
  `IsDesarguesianEvasive.mul_finrank_le`, and `IsDesarguesianEvasive.cast_finrank_le`
  (`EvasiveSubspaces.lean`) prove $\dim_F(V) \le \lfloor \frac{\eta \dim_F E}{\eta + 1} \rfloor$
  (and the rational bound when $\dim_F E = k r$) under the sharp hypothesis $\eta < k$.

### 2. Strict positivity range in Equation (19) (`ProbabiltyAnalysis.tex`, lines 327–335)

- **Source statement (`arXiv:2607.16890v1`)**: Equation (19) states
  $0 < \mathrm{LB}_{\eta,\mathrm{Gev}} = \mathrm{LB}_\eta \le \mathrm{UB}_{\eta,\mathrm{Gev}} \le
  \binom{n}{i}_q$ across the general range $0 \le i \le \lfloor \frac{\eta k r}{\eta + 1} \rfloor$.
- **Discrepancy**: While $(\boldsymbol{\mathcal{D}}, \eta)$-evasive $i$-dimensional subspaces can
  still exist when $i > 2\eta + 1$ (including up to $\lfloor \frac{\eta k r}{\eta + 1} \rfloor$
  in specific cases), the first-order union bound $\mathrm{LB}_\eta$ can become negative once
  $i > 2\eta + 1$ because pairwise intersections of bad families are subtracted multiple times.
- **Counterexample**: `evasiveLowerBound_two_eight_four_four_one` and
  `exists_counterexample_evasiveLowerBound_pos` (`Papers/arxiv_2607_16890/EvasiveExistence.lean`)
  exhibit the tower $\mathbb{F}_2 \subset \mathbb{F}_{16} \subset \mathbb{F}_{256}$ ($q = 2$,
  $k = 4$, $r = 2$, $n = 8$, $\eta = 1$, $i = 4 = \lfloor 1 \cdot 8 / 2 \rfloor$), where
  $(\boldsymbol{\mathcal{D}}, 1)$-evasive $4$-dimensional subspaces exist yet
  $\mathrm{LB}_1 = -140080 < 0$.
- **Repaired statement**: `exists_finrank_eq_and_isDesarguesianEvasive` and
  `evasiveLowerBound_pos` (`EvasiveExistence.lean`) establish existence of
  $(\boldsymbol{\mathcal{D}}, \eta)$-evasive $i$-dimensional subspaces and strict positivity
  $0 < \mathrm{LB}_\eta$ on the exact non-overlapping range
  $i \le \min(2\eta + 1, \lfloor \frac{\eta n}{\eta + 1} \rfloor)$ for $[E : K] \ge 2$ and
  $1 \le \eta < k$ (while `exists_counterexample_evasiveLowerBound_pos` exhibits existence when
  $i > 2\eta + 1$ and $\mathrm{LB}_\eta < 0$).

### 3. Pure-insertion recovery criterion (`Decoding.tex`, line 289)

- **Source statement (`arXiv:2607.16890v1`)**: Subsection 3.3 states that in the presence of pure
  insertions ($\mathcal{R} = a \mathbb{F}_{q^k} \oplus \mathcal{B}$), reduction
  $f_{\mathrm{red}}(a\mathbb{F}_{q^k} \oplus \mathcal{B}, \mathbf{b})$ recovers $a\mathbb{F}_{q^k}$
  whenever $\mathcal{B}$ contains no nonzero $\mathbb{F}_{q^k}$-linear subspace (and informally
  refers to the core as the "smallest" rather than the largest $\mathbb{F}_{q^k}$-linear subspace
  contained in $\mathcal{R}$).
- **Discrepancy**: Even when $\mathcal{B} \cap a\mathbb{F}_{q^k} = \{0\}$ and
  $\mathrm{Core}_{\mathbb{F}_{q^k}}(\mathcal{B}) = \{0\}$, the direct sum
  $a\mathbb{F}_{q^k} \oplus \mathcal{B}$ can contain a strictly larger $\mathbb{F}_{q^k}$-linear
  subspace (whenever the quotient projection $\pi_a(\mathcal{B}) \subseteq \mathbb{F}_{q^n}/a\mathbb{F}_{q^k}$
  contains a nonzero $\mathbb{F}_{q^k}$-subspace).
- **Counterexample**: `exists_galoisField_2_4_pure_insertion_core_counterexample`
  (`Papers/arxiv_2607_16890/ExpandReduceDecoder.lean`) constructs a $2$-dimensional
  $\mathbb{F}_2$-subspace $B \le \mathbb{F}_{16}$ disjoint from $K \cong \mathbb{F}_4$ with
  $\mathrm{Core}_K(B) = \{0\}$, yet $\mathrm{Core}_K(K \oplus B) = \mathbb{F}_{16} \neq K$, so
  every basis reduction fails to recover $K$.
- **Repaired statement**: `subfieldCore_sup_scaledSubspace_eq_iff` and
  `reduceSubspace_sup_scaledSubspace_eq_of_isEvasive` (`ExpandReduceDecoder.lean`) prove that
  $\mathrm{Core}_K(a K \oplus B) = a K$ holds if and only if $\mathrm{Core}_K(\pi_a(B)) = \{0\}$,
  equivalently $\pi_a(B)$ is $(\pi_a(\boldsymbol{\mathcal{D}}), k - 1)$-evasive.

### 4. Combined ER insertion bound in Equation (11) and Table 1 (`Decoding.tex`, lines 388 and 755)

- **Source statement (`arXiv:2607.16890v1`)**: Equation (11)
  combines Equations (4) and (7) into $t < (k - d)(\lfloor (n - r) / k \rfloor - 1)$, while the ER
  row of Table 1 states $t < (k - d)(\lfloor (n - k) / k \rfloor - 1)$.
- **Discrepancy**:
  1. Equation (11) does not follow from Equations (4) and (7) (or (8)): taking $(k, r, n, d, s, t)
     = (4, 2, 8, 1, 2, 1)$ satisfies $n = k r$, $k \le s(k - d)$, $s t + k \le n - r + 1$, and
     $s \le \min\{\lceil (n - r + 1 - k)/t \rceil - 1, k - 1\}$, while
     $(k - d)(\lfloor (n - r) / k \rfloor - 1) = 0 \not> 1 = t$.
  2. Table 1 differs from Equation (11), fails at the same tuple $(4, 2, 8, 1, 2, 1)$, and also
     admits $(k, r, n, d, s, t) = (3, 6, 18, 0, 1, 11)$ even though $s t + k = 14 > 13 = n - r + 1$
     violates Equation (6).
- **Counterexamples**: `er_eq11_counterexample` and `er_table1_counterexample`
  (`Papers/arxiv_2607_16890/ExpandReduceDecoder.lean`).
- **Repaired statement**: `mul_le_mul_of_er_bounds` and `mul_lt_mul_of_er_bounds_strict`
  (`ExpandReduceDecoder.lean`) prove the sharp consequence $k t \le (k - d)(n - r + 1 - k)$ (and
  strict inequality when $s t < n - r + 1 - k$ and $d < k$).

### 5. Cardinality and maximizer of $\mathrm{Gr}_{\mathbb{F}_{q^k}}(i, \mathbb{F}_{q^n})$ (`Decoding.tex`, lines 571–574)

- **Source statement (`arXiv:2607.16890v1`)**: Subsection 3.4 states that for $n = k r$, the
  maximal cardinality of $\mathrm{Gr}_{\mathbb{F}_{q^k}}(i, \mathbb{F}_{q^n})$ is achieved at
  $i \in \{\lfloor n / 2 \rfloor, \lceil n / 2 \rceil\}$ and equals $\binom{n}{i}_{q^k}$.
- **Discrepancy**: As an $\mathbb{F}_{q^k}$-vector space, $\mathbb{F}_{q^n}$ has dimension
  $r = n / k$ rather than $n$. Its Grassmannian therefore has cardinality $\binom{r}{i}_{q^k}$,
  maximized at $i \in \{\lfloor r / 2 \rfloor, \lceil r / 2 \rceil\}$; for $k \ge 3$ and $r = 3$,
  $\lfloor n / 2 \rfloor > r$, giving an empty Grassmannian.
- **Counterexample**: `subfieldGrassmannian_max_card_counterexample`
  (`Papers/arxiv_2607_16890/ExpandReduceDecoder.lean`) verifies both discrepancies over
  $\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{16}$ ($k = 2, r = 2, n = 4$) and
  $\mathbb{F}_2 \subset \mathbb{F}_8 \subset \mathbb{F}_{512}$ ($k = 3, r = 3, n = 9$).
- **Repaired statement**: `ncard_subfieldGrassmannian` and `ncard_subfieldGrassmannian_le_half`
  (`ExpandReduceDecoder.lean`) prove $|\mathrm{Gr}_K(i, E)| = \binom{\dim_K E}{i}_{|K|}$ and
  maximality at $i = \lfloor \dim_K E / 2 \rfloor$.

### Typographical Note: Algorithm 3 (`Decoding.tex`, line 737)

In Algorithm 3 (*Filtered ERE*, `Decoding.tex`, line 737), the pseudocode writes
$\mathcal{R}_2 := x_1 \mathcal{R}_2 + \cdots + x_{\mathrm{MaxExp}} \mathcal{R}_2$ before
$\mathcal{R}_2$ is initialized; the accompanying text (lines 671–675) clarifies that the intended
assignment is $\mathcal{R}_2 := x_1 \mathcal{R} + \cdots + x_{\mathrm{MaxExp}} \mathcal{R} =
f_{\mathrm{exp}}(\mathcal{R}, \mathbf{x})$. The formalization (`filteredStep`, `filteredSeq` in
`Papers/arxiv_2607_16890/RefinedDecoders.lean`) uses `expandSubspace F R x`.
