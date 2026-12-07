# Minimum Schubert Codewords and Second-Minimum Grassmann Codewords

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.04916v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Minimum Schubert Codewords and Second-Minimum Grassmann Codewords*
- **Author(s)**: Muskan Khaneja, Prasant Singh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.04916 (`arXiv:2609.04916v2`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, constructions, intermediate lemmas, remarks, theorems,
and proofs of Sections 2–4 of `arXiv:2609.04916v2` inside `namespace Papers.arxiv_2609_04916`
under standard Lean axioms:

- **Section 2 (Preliminaries, Grassmann & Schubert codes)**: dimension sequences `I(ℓ, m)`, Bruhat
  order, `δ(α)`, maximal block endpoints, partial flags, Schubert varieties `Ω_α(ℓ, m)`, Plücker
  representatives, evaluation codes `C(ℓ, m)` and `C_α(ℓ, m)` (including Grassmann length
  `[m; ℓ]_q` and dimension `binom(m, ℓ)`), annihilator subspaces `V_f` and complete
  decomposability, Schubert decomposability (Definition 2.1), weight `q^{δ(α)}` of Schubert
  decomposable codewords, Xiang's flag-inclusion lemma (Lemma 2.2), Ghorpade–Singh's incidence
  fiber counting (Lemma 2.3), the weight inequality (Lemma 2.4), the minimum-distance theorem and
  inductive properties (Theorem 2.5), and Remark 2.6.
- **Section 3 (Minimum-weight Schubert codewords)**: Ghorpade–Singh Theorem 5.5, Case 1 (`t = 1`),
  Lemma 3.1 (`a`), Remark 3.2 (`b`), Lemma 3.3 (`c`), Theorem 3.4 (`maintheorem`) for all finite
  fields `𝔽_q` and all `α ∈ I(ℓ, m)`, settling Conjecture 2.2 (Ghorpade–Singh [Conj. 5.6]),
  together with Nogin's minimum-weight Grassmann classification (all `ℓ ≤ m`).
- **Section 4 (Second-minimum Grassmann codewords)**: Darboux symplectic normal form and bivector
  rank enumeration `N(n, 4)` over arbitrary finite fields (including characteristic `2`),
  Ghorpade–Patil–Pillai [Lemma 3], Datta–Dutta [Prop. 4.6] and [Thm. 4.10] (unconditional weight
  gap between `q^{ℓ(m-ℓ)}` and `q^{ℓ(m-ℓ)-2}(q^2+1)`), characterization and dimension `ℓ + 1` of
  `ker(Ev_θ)`, Theorem 4.1 (`2a`), Lemma 4.2 (`d`), Theorem 4.3 (`2b`, repaired with the
  transversality hypothesis `span(v_1, ..., v_{m-ℓ-2}) ∩ S(ξ) = {0}` — see
  [Formalization Notes](#formalization-notes)), and Theorem 4.4 enumerating the second-minimum weight codewords
  `A_{q^{ℓ(m-ℓ)-2}(q^2+1)}`.

**Scope notes**:
- Theorems 4.1 (`2a`), 4.3 (`2b`), and 4.4 are proved for the full parameter range `2 ≤ ℓ` and
  `ℓ + 2 ≤ m` (matching Theorem 4.4 and strictly generalizing the Section 4 introductory convention
  `2 ≤ ℓ ≤ m - ℓ`).
- In eq. (3) (`eq:parametersSC`), `d_α = q^{δ(α)}` is proved in `minimumDistance_schubertCode`;
  the cited background formulas for `n_α`, the determinantal formula for `k_α` (Ghorpade–Tsfasman),
  and Ghorpade–Singh's [Thm. 7.5] count of Schubert decomposable elements are mentioned only in
  the background prose and are not invoked by the proofs.

## Module Map

| Module | Summary |
| :--- | :--- |
| [DimensionSeq.lean](Papers/arxiv_2609_04916/DimensionSeq.lean) | `DimensionSeq ℓ m` (`I(ℓ, m)`), Bruhat order, `delta`, `top`, block endpoints, `truncate`, `shiftAfterGap`, `predAll` |
| [Decomposability.lean](Papers/arxiv_2609_04916/Decomposability.lean) | `wedgeVec`, `annihilatorSubspace` (`V_f`), `IsDecomposable`, `dim V_f ≤ k` iff decomposable |
| [DecomposableSums.lean](Papers/arxiv_2609_04916/DecomposableSums.lean) | Ghorpade–Patil–Pillai Lemma 3 for non-decomposability of sums `ω_1 + ω_2` |
| [BivectorRank.lean](Papers/arxiv_2609_04916/BivectorRank.lean) | Bivector contraction, `bivectorSupport`, `bivectorRank`, Darboux normal form, `N(n, 2)`, `N(n, 4)` |
| [SchubertVarieties.lean](Papers/arxiv_2609_04916/SchubertVarieties.lean) | `PartialFlag`, `schubertVariety` (`Ω_α(ℓ, m)`), block-endpoint equivalence, `IsSchubertDecomposable` (Def 2.1), Section 2 counterexamples |
| [EvaluationCodes.lean](Papers/arxiv_2609_04916/EvaluationCodes.lean) | `pluckerRep`, `evalOnBasis`, `grassmannEval`, `grassmannCode`, `schubertEval`, `schubertCode`, `schubertKernelSubspace` (`E`) |
| [SchubertDecomposableWeight.lean](Papers/arxiv_2609_04916/SchubertDecomposableWeight.lean) | Weight `q^{δ(α)}` of Schubert decomposable codewords and Def 2.1 counterexample |
| [WeightInequality.lean](Papers/arxiv_2609_04916/WeightInequality.lean) | Xiang Lemma 2.2, Ghorpade–Singh Lemma 2.3 (fiber counting) & Lemma 2.4 (weight inequality) |
| [MinimumDistance.lean](Papers/arxiv_2609_04916/MinimumDistance.lean) | Theorem 2.5 (`d(C_α(ℓ, m)) = q^{δ(α)}` and inductive properties) & Remark 2.6 |
| [SchubertMinConverse.lean](Papers/arxiv_2609_04916/SchubertMinConverse.lean) | Ghorpade–Singh Thm. 5.5, Case 1 (`t = 1`), Lemma 3.1 (`a`), Remark 3.2 (`b`), Lemma 3.3 (`c`) |
| [SchubertClassification.lean](Papers/arxiv_2609_04916/SchubertClassification.lean) | Theorem 3.4 (`maintheorem`), Conjecture 2.2 (`conj:1`) settlement, Nogin's Grassmann theorem |
| [GrassmannSecondMinDattaDutta.lean](Papers/arxiv_2609_04916/GrassmannSecondMinDattaDutta.lean) | Dimension sequence `θ`, hyperplane weight lift, and Datta–Dutta Prop. 4.6 |
| [GrassmannSecondMinHelpers.lean](Papers/arxiv_2609_04916/GrassmannSecondMinHelpers.lean) | `ker(Ev_θ)` lift, `C(2, 4)` symplectic check, Datta–Dutta Thm. 4.10, and Lemma 4.2 (`d`) |
| [GrassmannSecondMinConverse.lean](Papers/arxiv_2609_04916/GrassmannSecondMinConverse.lean) | Repaired Theorem 4.3 (`2b`): second-minimum weight for `v_1 ∧ ... ∧ v_{m-ℓ-2} ∧ ξ` |
| [GrassmannSecondMinWedge.lean](Papers/arxiv_2609_04916/GrassmannSecondMinWedge.lean) | `ker(Ev_θ)` iff & dimension, projection invariance, Theorem 4.1 (`2a`), Theorem 4.3 counterexamples |
| [GrassmannSecondWeight.lean](Papers/arxiv_2609_04916/GrassmannSecondWeight.lean) | Combined Datta–Dutta gap, joint non-vacuity, full iff classification, and Theorem 4.4 enumeration |

## Source-to-Lean Correspondence

| Compiled Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_04916`) |
| :--- | :--- |
| Sec. 2 (`eq:defGC`, `eq:parametersGC`, lines 104–118) | `grassmannEval`, `grassmannCode`, `natCard_grassmannian`, `finrank_grassmannCode`, `hammingNorm_grassmannEval_of_isDecomposable` |
| Sec. 2 (`I(ℓ, m)`, Bruhat order, `δ`, endpoints, lines 120–167) | `DimensionSeq`, `DimensionSeq.delta`, `DimensionSeq.IsBlockEndpoint`, `schubertVariety`, `mem_schubertVariety_iff_isBlockEndpoint`, `counterexample_blockEndpoint_schubertVariety_omits_last`, `counterexample_blockEndpoint_schubertVariety_blockIndex` |
| Sec. 2 (`V_f`, lines 169–173; Def 2.1, lines 175–180) | `annihilatorSubspace`, `finrank_annihilatorSubspace_eq_iff_isDecomposable`, `IsSchubertDecomposable`, `hammingNorm_schubertEval_of_isSchubertDecomposable`, `counterexample_isSchubertDecomposable_omits_last`, `counterexample_def21_omits_last_zero_codeword` |
| Sec. 2 (`conj:1`, lines 182–185) | `minimum_weight_schubertEval_iff_exists_isSchubertDecomposable`, `minimum_weight_schubertCode_iff` |
| Sec. 2 (Lemma 2.2 `a_lminust_in_e`, lines 193–195) | `flagSubspaceOrBot_le_schubertKernelSubspace` |
| Sec. 2 (Lemma 2.3 `counting_fibres`, lines 199–210) | `schubertIncidenceProj_surjective`, `card_fiber_schubertIncidenceProj_of_not_le`, `card_fiber_schubertIncidenceProj_le_of_le` |
| Sec. 2 (Lemma 2.4 `weight_inequality`, lines 215–303) | `hammingNorm_schubertEval_ineq`, `hammingNorm_schubertEval_ineq_strict` |
| Sec. 2 (Theorem 2.5 `minimum_weight_codewords`, lines 306–309) | `minimumDistance_schubertCode`, `exists_minimum_weight_schubertCode`, `minimum_weight_schubertEval_properties`, `hammingNorm_schubertEval_ineq_eq_of_minimum_weight` |
| Sec. 2 (Remark 2.6 `theta_2`, lines 311–317) | `card_schubertSupport_le_penultimate_of_minimum_weight` |
| Sec. 3 (Lemma 3.1 `a`, lines 324–358) | `exists_wedge_eq_of_minimum_weight_of_two_le_codimE`, `evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff` |
| Sec. 3 (Remark 3.2 `b`, lines 360–372) | `DimensionSeq.shiftAfterGap`, `exists_partialFlag_shiftAfterGap`, `mem_schubertVariety_shiftAfterGap_iff` |
| Sec. 3 (Lemma 3.3 `c`, lines 374–428) | `schubertEval_shiftAfterGap_ne_zero`, `codimE_eq_of_minimum_weight_of_two_le_codimE`, `minimum_weight_shiftAfterGap_of_two_le_codimE` |
| Sec. 3 (Theorem 3.4 `maintheorem` & Cor., lines 431–513) | `exists_isDecomposable_schubertEval_eq_of_minimum_weight`, `exists_isSchubertDecomposable_schubertEval_eq_of_minimum_weight`, `minimum_weight_schubertCode_iff` |
| Sec. 4 (`ker(Ev_θ)`, lines 524–538) | `DimensionSeq.secondMinSeq`, `mem_ker_schubertEval_secondMinSeq_iff`, `finrank_ker_schubertEval_secondMinSeq` |
| Sec. 4 (Theorem 4.1 `2a`, lines 540–617) | `exists_wedge_bivectorRank_four_of_second_min` |
| Sec. 4 (Lemma 4.2 `d`, lines 619–647) | `annihilatorSubspace_wedge_bivectorRank_four`, `isDecomposable_wedgeVec_of_bivectorRank_four_iff` |
| Sec. 4 (Theorem 4.3 `2b`, lines 649–693) | `hammingNorm_wedge_bivectorRank_four` (with transversality guard), `counterexample_theorem43_unguarded_decomposable`, `counterexample_theorem43_unguarded_zero` |
| Sec. 4 (Theorem 4.4, lines 697–735) | `hammingNorm_grassmannEval_eq_second_min_iff`, `second_minimum_weight_grassmannCode_iff`, `card_second_minimum_weight_grassmannCode` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_04916'
lake exe axioms --module 'Papers.arxiv_2609_04916'
```

## Formalization Notes

Preprint: Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords and Second-Minimum
Grassmann Codewords*, `arXiv:2609.04916v2`.

### 1. Omitted Transversality Hypothesis in Theorem 4.3 (`2b`), Abstract, and Introduction

#### Source Locations (`main.tex`)

- Abstract, line 58.
- Section 1 (Introduction), lines 90–96.
- Section 4, Theorem 4.3, lines 649–658.

#### Discrepancy

Under the standing assumptions of Section 4 ($2 \le \ell \le m - 2$, finite field $\mathbb{F}_q$
of cardinality $q$, $\dim V = m$), Theorem 4.3 (`2b`) asserts that whenever $v_1, \dots,
v_{m-\ell-2} \in V$ are linearly independent and $\xi \in \bigwedge^2 V$ is an alternating
$2$-vector of rank $4$, the element $f = v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge \xi \in
\bigwedge^{m-\ell} V$ evaluates to a codeword of second-minimum weight
$q^{\ell(m-\ell)-2}(q^2 + 1)$ (and the Abstract and Introduction state the two-way
characterization with the same hypotheses).

The first step of the proof (`main.tex`, lines 657–658) writes $f = v_1 \wedge \dots \wedge
v_{m-\ell-2} \wedge (v_{m-\ell-1} \wedge v_{m-\ell} + v_{m-\ell+1} \wedge v_{m-\ell+2})$ for a
linearly independent $(m - \ell + 2)$-tuple $\{v_1, \dots, v_{m-\ell+2}\}$. Extending
$\{v_1, \dots, v_{m-\ell-2}\}$ by a symplectic basis of the $4$-dimensional support $S(\xi)$ of
$\xi$ requires the transversality condition

$$\mathrm{span}(v_1, \dots, v_{m-\ell-2}) \cap S(\xi) = \{0\}.$$

Without this transversality hypothesis, $f$ can become completely decomposable (yielding a
minimum-weight codeword) or zero, even when $v_1, \dots, v_{m-\ell-2}$ are linearly independent
and $\mathrm{rank}(\xi) = 4$.

#### Formalized Counterexamples

Both failure modes are proved in `Papers/arxiv_2609_04916/GrassmannSecondMinWedge.lean` over any
finite field $\mathbb{F}_q$ (with arbitrary basis `b` of $V$):

1. **Minimum-weight decomposable counterexample**
   (`Papers.arxiv_2609_04916.counterexample_theorem43_unguarded_decomposable`):
   taking $\ell = 2$, $m = 5$, $v_1 = b_0$ (linearly independent), and
   $\xi = b_0 \wedge b_1 + b_2 \wedge b_3$ (rank $4$), we obtain
   $f = v_1 \wedge \xi = b_0 \wedge b_2 \wedge b_3 \ne 0$, which is completely decomposable and
   evaluates to a codeword of Hamming weight $q^6 \ne q^4(q^2 + 1)$.
2. **Zero-codeword counterexample**
   (`Papers.arxiv_2609_04916.counterexample_theorem43_unguarded_zero`):
   taking $\ell = 2$, $m = 6$, $(v_1, v_2) = (b_0, b_2)$ (linearly independent), and
   $\xi = b_0 \wedge b_1 + b_2 \wedge b_3$ (rank $4$), we obtain $f = v_1 \wedge v_2 \wedge \xi = 0$,
   whose codeword has Hamming weight $0 \ne q^6(q^2 + 1)$.

#### Resolution in the Formalization

- The direct theorem (`Papers.arxiv_2609_04916.exists_wedge_bivectorRank_four_of_second_min` in
  `GrassmannSecondMinWedge.lean`) explicitly produces `v` and `ξ` satisfying
  `Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ)`.
- The converse theorem (`Papers.arxiv_2609_04916.hammingNorm_wedge_bivectorRank_four` in
  `GrassmannSecondMinConverse.lean`) explicitly assumes
  `Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ)`.
- Combining both directions gives the sharp classification
  `Papers.arxiv_2609_04916.hammingNorm_grassmannEval_eq_second_min_iff` and
  `Papers.arxiv_2609_04916.second_minimum_weight_grassmannCode_iff` in
  `GrassmannSecondWeight.lean`.

### 2. Terminal Block Endpoint $p_{u+1} = \ell$ and Index $p_i$ in Section 2 and Definition 2.1

#### Source Locations (`main.tex`)

- Section 2 (block-endpoint convention and $\Omega_\alpha(\ell, m)$), lines 164–167.
- Section 2, Definition 2.1, lines 175–180 (and proof usage in Theorem 3.4, line 449).

#### Discrepancy

In Section 2 (`main.tex`, line 164), the maximal blocks of consecutive integers in $\alpha \in
I(\ell, m)$ are partitioned with $p_0 = 0$ and terminal endpoint $p_{u+1} = \ell$. However:

1. Line 166 writes $\Omega_\alpha(\ell, m) = \{L \in G(\ell, V) : \dim(L \cap A_{p_i}) \ge i
   \text{ for } i = 1, 2, \dots, u\}$, omitting the terminal endpoint $p_{u+1} = \ell$ and writing
   the block index $i$ in place of $p_i$ (compare line 135: $\dim(L \cap A_i) \ge i$ for
   $1 \le i \le \ell$).
2. Definition 2.1 (`main.tex`, line 178) writes $\dim(V_f \cap A_{p_i}) = \alpha_{p_i} - p_i$
   for $i = 1, \dots, u$, omitting $i = u + 1$ (i.e. $p_{u+1} = \ell$), whereas Ghorpade–Singh
   [Def. 2.1] includes $i = 1, \dots, u + 1$ and the proof of Theorem 3.4 (`main.tex`, line 449)
   invokes Schubert decomposability at the terminal endpoint $\ell - 1$ of $\alpha'$ to obtain
   $\dim(V_g \cap A_{\ell-1}) = \alpha_{\ell-1} - (\ell - 1)$.

Without the terminal endpoint $p_{u+1} = \ell$ (or with $i$ in place of $p_i$), the block-endpoint
characterization admits points $L \notin \Omega_\alpha(\ell, m)$, and the truncated Definition 2.1
admits completely decomposable forms $f$ whose Schubert codeword is $c_f = 0$ (weight
$0 \ne q^{\delta(\alpha)}$).

#### Formalized Counterexamples

- **Omitted terminal endpoint in $\Omega_\alpha(\ell, m)$**
  (`Papers.arxiv_2609_04916.counterexample_blockEndpoint_schubertVariety_omits_last` in
  `SchubertVarieties.lean`): for $\ell = 2, m = 4$, $\alpha = (1, 3)$ ($u = 1$, $p_1 = 1$,
  $p_2 = 2$), and the coordinate flag $A$, $L = \langle b_0, b_3 \rangle \in G(2, V)$ satisfies
  $\dim(L \cap A_p) \ge p$ at the unique interior endpoint $p_1 = 1$, yet
  $L \notin \Omega_\alpha(2, 4)$.
- **Block index $i$ instead of $p_i$ in $\Omega_\alpha(\ell, m)$**
  (`Papers.arxiv_2609_04916.counterexample_blockEndpoint_schubertVariety_blockIndex` in
  `SchubertVarieties.lean`): for $\ell = 3, m = 5$, $\alpha = (1, 2, 4)$ ($u = 1$, $p_1 = 2$,
  $p_2 = 3$), and the coordinate flag $A$, $L = \langle b_0, b_2, b_3 \rangle \in G(3, V)$
  satisfies $\dim(L \cap A_{p_1}) = 1 \ge 1$ and $\dim(L \cap A_{p_2}) = 3 \ge 2$, yet
  $L \notin \Omega_\alpha(3, 5)$.
- **Omitted terminal endpoint in Definition 2.1 and weight $q^{\delta(\alpha)}$**
  (`Papers.arxiv_2609_04916.counterexample_isSchubertDecomposable_omits_last` in
  `SchubertVarieties.lean` and
  `Papers.arxiv_2609_04916.counterexample_def21_omits_last_zero_codeword` in
  `SchubertDecomposableWeight.lean`): for $\ell = 2, m = 4$, $\alpha = (1, 3)$ ($u = 1$,
  $p_1 = 1$, $p_2 = 2$), and the coordinate flag $A$, $f = b_1 \wedge b_2 \in \bigwedge^2 V$ is
  completely decomposable and satisfies $\dim(V_f \cap A_{p_1}) = 0 = \alpha_1 - 1$, yet fails
  at $p_2 = 2$ and evaluates to $c_f = 0 \in C_\alpha(2, 4)$ of weight $0 \ne q^{\delta(\alpha)}$.

#### Resolution in the Formalization

- `Papers.arxiv_2609_04916.DimensionSeq.IsBlockEndpoint` (`DimensionSeq.lean`) includes both
  interior jumps ($\alpha_{i+1} - \alpha_i \ge 2$) and the terminal endpoint $i + 1 = \ell$.
- `Papers.arxiv_2609_04916.mem_schubertVariety_iff_isBlockEndpoint` and
  `Papers.arxiv_2609_04916.IsSchubertDecomposable` (`SchubertVarieties.lean`) quantify over all
  `p : Fin ℓ` with `α.IsBlockEndpoint p` and use `p.1 + 1` ($p_i$), matching Ghorpade–Singh
  [Def. 2.1] and `main.tex:164, 449`.
