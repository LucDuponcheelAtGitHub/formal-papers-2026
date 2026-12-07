# Convexity and non-Markovianity of Weyl Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Convexity and non-Markovianity of Weyl Maps* by Wen Xu and Vinayak
Jagadish (`arXiv:2605.23852v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

All entries below apply strictly to the compiled text of `Final.tex`
(`arXiv:2605.23852v1`). Each item is paired with a compiling Lean 4 counterexample on concrete
Weyl superoperators and phase-space subgroups in `Papers/arxiv_2605_23852/Errata.lean` and the
corresponding amended statement in the main formalization modules.

### 1. Even-order boundary $\ell = 2$ in Lemma 3

- **Location (`arXiv:2605.23852v1`)**: Section IV.A, Lemma 3 (`Final.tex`, lines 444–446) and
  Appendix E (lines 964–971).
- **Note**: Lemma 3 states that for $p(t) = r(1 - e^{-ct})$ with $r \in (0, 1]$ and
  $c \in \mathbb{R}^+$, the Weyl dephasing map $\mathcal{E}_u^p(t)$ is eternally non-Markovian if
  "either $\ell \ge 3$ is odd, or $\ell \ge 2$ is even with the amplitude restricted to
  $0 < r \le 1/2$." In Appendix E (line 967), the proof evaluates Eq. (E6) at $y = \ell - 1$ for
  even $\ell$, writing $\gamma_{\ell-1}(t) < 0$. However:
  1. For even $\ell$, $(-B)^{\ell-2} = +B^{\ell-2} > 0$, so $y = \ell - 1$ gives a strictly
     **positive** decay rate $\gamma_{\ell-1}(t) = \frac{\dot{p}(t) p(t)^{\ell-2}}{(1 - p(t))^\ell - p(t)^\ell} > 0$
     for $t > 0$ when $0 < r \le 1/2$. To obtain a negative rate for even $\ell$, one must pick an
     even index $y \in \{2, \dots, \ell - 2\}$ (such as $y = 2$), which requires $\ell \ge 4$.
  2. When $\ell = 2$ (for example, any nonzero qubit Pauli operator in $d = 2$), the cyclic
     subgroup $H = \langle u \rangle = \{0, u\}$ has only a single nontrivial channel $y = 1$,
     whose decay rate is $\gamma_u(t) = \frac{\dot{p}(t)}{1 - 2p(t)} = \frac{r c e^{-ct}}{1 - 2r + 2r e^{-ct}} > 0$
     for all $t \ge 0$, while $\gamma_\alpha(t) = 0$ for $\alpha \notin H$. Thus $\mathcal{E}_u^p(t)$
     is CP-divisible (Weyl-Markovian) and not eternally non-Markovian.
- **Lean counterexamples**:
  - `Papers.arxiv_2605_23852.erratum1_lemma3_even_two_disproof` (`Errata.lean`): proves for
    $d = 2$, $u = (0, 1)$ ($\ell = 2$), $r = 1/4$, $c = 1$ that $\mathcal{E}_u^p(t)$ is CPTP for all
    $t \ge 0$, `IsWeylMarkovian` with $\gamma_{(0,1)}(t) = \frac{e^{-t}}{2(1 + e^{-t})} > 0$, and
    `¬ IsWeylEternallyNonMarkovian`.
  - `Papers.arxiv_2605_23852.erratum1_even_four_last_channel_positive` (`Errata.lean`): proves for
    $d = 4$, $u = (0, 1)$ ($\ell = 4$), $r = 1/4$, $c = 1$ at $t = 1$ that $\gamma_{3u}(1) > 0$
    while $\gamma_{2u}(1) < 0$.
- **Formalized statement**:
  - `Papers.arxiv_2605_23852.lem_ENM_Weyl_dephasing_repaired` (`IrreducibleENM.lean`) restricts
    the even-order branch to $\ell \ge 4$ (witnessed by $\alpha = 2u$), paired with
    `isWeylMarkovian_of_cyclicOrder_eq_two` and `not_ENM_of_cyclicOrder_eq_two` establishing
    Markovianity at $\ell = 2$. Theorem 1 (`theorem1_odd_part`, `theorem1_even_part`) holds without
    modification for all $|G| \ge 3$ and even $\ell \ge 2$ since $r = (|G|-1)/|G| > 1/2$.

### 2. Missing dual-overlap orthogonality condition in Theorem 2

- **Location (`arXiv:2605.23852v1`)**: Section IV.B, Theorem 2 (`Final.tex`, lines 503–510) and
  Appendix F (lines 1064–1077, 1100–1104).
- **Note**: Theorem 2 asserts that a convex mixture $\tilde{\mathcal{E}}(t) = \sum_{k=1}^N x_k \mathcal{E}_{\mathrm{iso}}^{(k)}(t)$
  of $N$ distinct isotropic Weyl semigroups of order $|G_k| = K \ge 2$ is eternally non-Markovian
  whenever $2 \le N < \min\{(d^2 - 1)/(K - 1), \mathcal{N}(K)\}$. In Appendix F Case 1(ii)
  (line 1075), the proof assumes that whenever $\bigcup_{k=1}^N G_k \neq \mathbb{Z}_d \times \mathbb{Z}_d$,
  there exists an uncovered index $\alpha \notin \bigcup_{k=1}^N (G_k \setminus \{0\})$ satisfying
  $\omega^{-\alpha \wedge u} = 1$ for every $u \in S_{\mathrm{int}} = \bigcup_{i \neq j}(G_i^\perp \cap G_j^\perp)$
  (i.e. $\alpha \in S_{\mathrm{int}}^\perp \setminus \bigcup_{k=1}^N G_k$). In composite dimensions
  with nontrivial dual overlaps, $S_{\mathrm{int}}^\perp$ can be completely contained in
  $\bigcup_{k=1}^N G_k$ even while $2 \le N < \min\{(d^2 - 1)/(K - 1), \mathcal{N}(K)\}$:
  for $d = 4$, $K = 4$, $N = 3$ with
  $$G_1 = \langle (1, 0) \rangle, \quad G_2 = \langle (1, 2) \rangle, \quad G_3 = \langle (2, 0), (0, 2) \rangle,$$
  one has $2 \le 3 < \min\{5, 7\} = 5$, $S_{\mathrm{int}} = \{(0, 0), (2, 0)\}$, and
  $S_{\mathrm{int}}^\perp = \mathbb{Z}_4 \times 2\mathbb{Z}_4 = G_1 \cup G_2 \cup G_3$. With
  uniform weights $x_1 = x_2 = x_3 = 1/3$ and $c = 1$, every uncovered index $(a, b)$ has $b$ odd,
  giving $\omega^{-\alpha \wedge (2,0)} = -1$, which cancels the negative term in $\gamma_\alpha(t)$
  and makes all $15$ nonzero decay rates nonnegative for all $t \ge 0$ ($\gamma_{(2,0)}(t) = \frac{2 + e^{-t}}{4(1 + 2e^{-t})}$,
  $\gamma_\alpha(t) = \frac{e^{-t}}{4(1 + 2e^{-t})}$ on the other six covered channels, and
  $\gamma_\alpha(t) = 0$ on all eight uncovered channels).
  In addition, in the uncovered and covered decay-rate formulas of Appendix F,
  the $u = 0$ contribution is already extracted into the leading terms, so the overlap summation
  ranges over $u \in S_{\mathrm{int}} \setminus \{0\}$.
- **Lean counterexample**:
  - `Papers.arxiv_2605_23852.erratum2_theorem2_overlap_disproof` (`Errata.lean`) and
    `Papers.arxiv_2605_23852.theorem2_unrepaired_counterexample` (`SemigroupMixtures.lean`):
    prove that `counterexampleSubgroups` gives three distinct order-$4$ subgroups of
    $\mathbb{Z}_4 \times \mathbb{Z}_4$ satisfying all stated hypotheses of Theorem 2, yet the
    uniform mixture is CPTP, `IsWeylMarkovian` for all $t \ge 0$, and
    `¬ IsWeylEternallyNonMarkovian`.
- **Amended statement & unconditional corollaries**:
  - `Papers.arxiv_2605_23852.theorem2_repaired` (`SemigroupMixtures.lean`) explicitly assumes
    $\exists \alpha \in S_{\mathrm{int}}^\perp \setminus \bigcup_{k=1}^N G_k$.
  - `Papers.arxiv_2605_23852.theorem2_of_pairwise_disjoint_duals` proves eternal
    non-Markovianity unconditionally whenever $N(K - 1) < d^2 - 1$ and
    $G_i^\perp \cap G_j^\perp = \{0\}$ for all $i \neq j$.
  - `Papers.arxiv_2605_23852.theorem2_of_prime_dim` proves eternal non-Markovianity
    unconditionally for every prime dimension $d$, $K = d$, and $2 \le N < d + 1$ (including the
    qubit $d = 2$ and qutrit $d = 3$ regimes in Remark 5 and Section V).

### 3. Adjoint phase factor in Section II.A

- **Location (`arXiv:2605.23852v1`)**: Section II.A (`Final.tex`, line 97).
- **Note**: For $U_{kl} = \sum_{m=0}^{d-1} \omega^{km} |m\rangle\langle m+l|$, line 97 prints
  $U_{kl}^\dagger = U_{-k,-l}$. Direct computation gives
  $$U_{kl}^\dagger = \sum_{m=0}^{d-1} \omega^{-km} |m+l\rangle\langle m| = \omega^{kl} U_{-k,-l}.$$
  This global phase cancels in conjugation $U_{kl} \rho U_{kl}^\dagger$ and does not affect any
  subsequent Weyl-map or decay-rate argument, though the operator identity itself requires the
  factor $\omega^{kl}$.
- **Lean counterexample & exact identity**:
  - `Papers.arxiv_2605_23852.weylOp_adjoint_phase_disproof` (`Errata.lean`): verifies at $d = 2$,
    $(k, l) = (1, 1)$ that `(weylOp 2 (1, 1))ᴴ = (-1 : ℂ) • weylOp 2 (-(1, 1)) ≠ weylOp 2 (-(1, 1))`.
  - `Papers.arxiv_2605_23852.weylOp_conjTranspose` (`WeylMaps.lean`): proves
    `(weylOp d u)ᴴ = WeylHeisenberg.rootOfUnity (u.1 * u.2) • weylOp d (-u)`.

### 4. Printed exponential factor in Remark 6 (Section V.A)

- **Location (`arXiv:2605.23852v1`)**: Section V.A, Remark 6 (`Final.tex`, lines 562–582, displayed
  rate on line 572).
- **Note**: For the uniform three-way qutrit mixture ($x_k = 1/3$, $c = 3c'$), Eq. (29) evaluates
  on the uncovered channels $\alpha \in \{4, 8\}$ (i.e. $(1, 1)$ and $(2, 2)$) to
  $$\gamma_4(t) = \gamma_8(t) = \frac{1}{9}\left(3c' - 3\cdot\frac{c'}{\frac{1}{3} + \frac{2}{3}e^{-3c't}}\right) = -\frac{2c'}{3}\frac{e^{3c't} - 1}{e^{3c't} + 2},$$
  whereas line 572 prints $-\frac{2c'}{3}\frac{e^{2c't} - e^{c't}}{e^{2c't} + 2e^{c't}}$
  (equivalent to $-\frac{2c'}{3}\frac{e^{c't} - 1}{e^{c't} + 2}$, off by a factor of $3$ in the
  exponent). Both expressions vanish at $t = 0$ and are strictly negative for $t > 0$, so the
  eternal non-Markovianity conclusion of Remark 6 is unaffected.
- **Lean counterexample & exact formula**:
  - `Papers.arxiv_2605_23852.erratum3_remark6_formula_disproof` (`Errata.lean`) and
    `Papers.arxiv_2605_23852.remark6_erratum_witness` (`QutritExamples.lean`): prove at $c' = 1$,
    $t = 1$ that the actual rate equals $-\frac{2}{3}\frac{e^3 - 1}{e^3 + 2}$ and differs from the
    printed expression $-\frac{2}{3}\frac{e^2 - e}{e^2 + 2e}$.
  - `Papers.arxiv_2605_23852.remark6_decayRates` (`QutritExamples.lean`): proves the exact closed
    form for all $c' > 0$ and $t \ge 0$.

## Source & Attribution

- **Title**: *Convexity and non-Markovianity of Weyl Maps*
- **Author(s)**: Wen Xu, Vinayak Jagadish
- **Copyright**: Copyright © 2026 Wen Xu, Vinayak Jagadish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23852 (`arXiv:2605.23852v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formal mathematical definitions, lemmas, propositions, theorems, remarks, and
  explicit examples in Sections II–V and Appendices A–F of `arXiv:2605.23852v1` are formalized on
  concrete `Matrix (ZMod d) (ZMod d) ℂ` superoperators and `AddSubgroup (ZMod d × ZMod d)`
  carriers.
- **Statement Discrepancies**: Four discrepancies in `arXiv:2605.23852v1` are documented in
  `## Formalization Notes` with compiling counterexamples in `Papers.arxiv_2605_23852.Errata` and
  sharp amended theorems in `IrreducibleENM.lean`, `SemigroupMixtures.lean`, `WeylMaps.lean`, and
  `QutritExamples.lean`:
  - Lemma 3: repaired in the even-order branch from $\ell \ge 2$ to $\ell \ge 4$ (for $\ell = 2$
    and $0 < r \le 1/2$, the Weyl dephasing map is Markovian).
  - Theorem 2: repaired by requiring an uncovered channel
    $\alpha \in S_{\mathrm{int}}^\perp \setminus \bigcup_{k=1}^N G_k$, alongside unconditional
    corollaries for pairwise trivial dual intersections and all prime dimensions $d$ with $K = d$.
  - Adjoint phase identity in Section II.A ($U_{kl}^\dagger = \omega^{kl} U_{-k, -l}$) and the
    exponential factor in Remark 6 (Section V.A).

## Section-to-Module Map

| Source section / appendix (`arXiv:2605.23852v1`) | Lean module | Main results |
|:--- |:--- |:--- |
| Sec. II.A–B (Weyl maps & CP-divisibility) | `Papers/arxiv_2605_23852/WeylMaps.lean` | `weylOp`, `weylOp_mul_comm`, `weylOpBasis`, `weylMap`, `weylMap_apply_weylOp`, `weylMap_isCPTP_iff`, `weylGenerator_eq_gklsGenerator`, `hasDerivAt_weylMap_eq_weylGenerator`, `isCPDivisible_weylMap_iff_isWeylMarkovian` |
| Sec. II.C, App. A (Lemma 1) | `Papers/arxiv_2605_23852/PhaseSpaceSubgroups.lean` | `existsUnique_hnf`, `hnf_trichotomy`, `sympDual_sympDual`, `card_mul_card_sympDual` |
| Sec. II.C (Remark 1) | `Papers/arxiv_2605_23852/PhaseSpaceSubgroups.lean` | `remark1_type3_witness` |
| Sec. II.C, App. B (Lemma 2) | `Papers/arxiv_2605_23852/PhaseSpaceSubgroups.lean` | `subgroupCount_eq_sum_gcd`, `subgroupCount_le_subgroupCount_self`, `subgroupCount_self_eq_sigma` |
| Sec. III.A, App. C (Proposition 1) | `Papers/arxiv_2605_23852/Semigroups.lean` | `no_semigroup_anisotropic`, `not_exists_superopExp_anisoWeylMap` |
| Sec. III.B, App. D (Proposition 2) | `Papers/arxiv_2605_23852/Semigroups.lean` | `isoWeylMap_eq_superopExp`, `isoWeylMap_semigroup_iff`, `isoWeylMap_nontrivial_semigroup_iff` |
| App. E (Lemma 4) | `Papers/arxiv_2605_23852/IrreducibleENM.lean` | `generating_function_inv`, `decayRate_dephasingWeights_zsmul` |
| Sec. IV.A, App. E (Lemma 3) | `Papers/arxiv_2605_23852/IrreducibleENM.lean` | `lem_ENM_Weyl_dephasing_repaired`, `isWeylMarkovian_of_cyclicOrder_eq_two` |
| Sec. IV.A (Theorem 1) | `Papers/arxiv_2605_23852/IrreducibleENM.lean` | `isoWeylMap_eq_avg_dephasingWeylMap`, `theorem1_odd_part`, `theorem1_even_part` |
| Sec. IV.B, App. F (Theorem 2) | `Papers/arxiv_2605_23852/SemigroupMixtures.lean` | `weylEigenvalue_mixWeights`, `overlapGap_nonneg`, `decayRate_mixWeights_uncovered`, `decayRate_mixWeights_covered`, `theorem2_repaired`, `theorem2_of_pairwise_disjoint_duals`, `theorem2_of_prime_dim` |
| Sec. IV.B (Remark 5) | `Papers/arxiv_2605_23852/SemigroupMixtures.lean` | `theorem2_qubit_pauli_witness` |
| Sec. V.A–B (Qutrit Weyl semigroup mixtures) | `Papers/arxiv_2605_23852/QutritExamples.lean` | `qutritSubgroup_selfDual`, `qutrit_two_way_ENM`, `qutrit_three_way_ENM`, `qutrit_four_way_uniform_markovian`, `qutrit_four_way_neighborhood_markovian`, `qutrit_four_way_nonuniform_nonMarkovian` |
| Sec. V.A (Remark 6) | `Papers/arxiv_2605_23852/QutritExamples.lean` | `remark6_decayRates`, `remark6_erratum_witness` |
| Sec. V.C (MUBs & generalized Pauli maps) | `Papers/arxiv_2605_23852/QutritExamples.lean` | `qutritMUB_unbiased`, `qutritMUBUnitary_eq_weylOp`, `qutritGenPauliMap_eq_weylMap`, `qutritGenPauli_two_way_four_negative_rates` |
| Statement discrepancies & counterexamples | `Papers/arxiv_2605_23852/Errata.lean` | `erratum1_lemma3_even_two_disproof`, `erratum1_even_four_last_channel_positive`, `erratum2_theorem2_overlap_disproof`, `erratum3_remark6_formula_disproof`, `weylOp_adjoint_phase_disproof` |
| Top-level umbrella export | `Papers/arxiv_2605_23852.lean` | Re-exports all seven modules |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2605_23852
```
