# Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A Finite-Time Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Siddharth Chandak, Anuj Yadav, Ayfer Ozgur, and
Nicholas Bambos, *Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
Finite-Time Analysis*, `arXiv:2603.19648v1` (pinned latest version: `v1`).

## Scope

- Every formalized theorem, lemma, application, disproof, and joint non-vacuity witness in
  `Papers/arxiv_2603_19648/` is proved without `sorry` under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) — zero external megatheorems, zero conditional
  `RH`/`GRH` axioms, and zero conjecture binders.
- **Formalized coverage**: All assumptions (Assumptions 1–4), auxiliary lemmas (Lemmas 5 and
  6), proof-outline lemmas (Lemmas 1–4), main finite-time convergence theorems (Theorems 1–3,
  including the Jensen `L^1` corollary of Theorem 2), explicit Appendix B constants
  (`constC1`–`constC9`), and Section 5 applications (SGD for strongly convex smooth
  optimization in §5.1 and gradient play in strongly monotone smooth games in §5.2) are
  formalized, together with explicit counterexamples to the unconditioned or uniform literal
  wordings and joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and `PiLp 2`.
- **Empirical / expository notes**: The numerical simulations in Section 5 (`main.tex:318-371`
  Huber-regularized regression plots under Pareto and fractional Gaussian noise;
  `main.tex:400-462` 12-link wireless SINR power-control projected gradient ascent under
  `α`-stable and truncated `FARIMA(0,c,0)` noise) and the Section 6 future-work commentary
  (`main.tex:463-465`) are empirical experiments and discussion rather than theorems.
- Minor discrepancies in the source statements (quantifier ordering in Theorems 1–3; missing
  threshold hypotheses in Lemmas 3 and 4; missing `a > 0` in Lemma 5; `K_1` typo in Theorem 2;
  `k = 0` intermediate step in Lemma 4(a)) are resolved in
  [Formalization Notes](#formalization-notes) with explicit disproofs and repaired theorems.

## Module Map

- [Papers/arxiv_2603_19648.lean](Papers/arxiv_2603_19648/): top-level umbrella export for
  `arXiv:2603.19648v1`.
- [AuxLemmas.lean](Papers/arxiv_2603_19648/AuxLemmas.lean): Appendix C recursion lemmas (`aux_prod_le`,
  `aux_sum_prod_le`, `aux_sum_prod_le'`) and scalar power/telescoping inequalities.
- [Defs.lean](Papers/arxiv_2603_19648/Defs.lean): stepsize schedule (`saStepSize`), Robbins–Monro iteration (`saIter`),
  strong monotonicity and Lipschitz continuity (`IsStronglyMonotoneLipschitz`), contraction
  reformulation (Lemma 1), and averaged-noise splitting (Lemma 2).
- [Assumptions.lean](Papers/arxiv_2603_19648/Assumptions.lean): noise models (`IsBoundedSecondMomentMDS`,
  `IsHeavyTailedNoise`, `IsLRDNoise`), Appendix B constants (`constC1`–`constC9`), threshold
  lemmas, and `L^p`/`L^2` moment integrability propagation.
- [Standard.lean](Papers/arxiv_2603_19648/Standard.lean): bounded second-moment martingale-difference SA bound
  (`sa_standard_mse_bound`, `sa_standard_converges`), counterexamples to the literal source
  statements (`lemma_aux1_missing_pos_false`, `thm_standard_uniform_quantifier_false`), and
  planar martingale-difference witness.
- [HeavyTailed.lean](Papers/arxiv_2603_19648/HeavyTailed.lean): heavy-tailed averaged-noise and auxiliary-iterate bounds
  (`avgNoise_rpow_le_heavy`, `auxIter_rpow_le_heavy`), Theorem 2 (`sa_heavy_rpow_bound`,
  `sa_heavy_converges`, `sa_heavy_mean_norm_bound`), explicit i.i.d. symmetric dyadic
  heavy-tailed witness (`dyadicHeavyTailedNoise` at `p = 3 / 2`), and counterexamples to the
  unconditioned/uniform literal statements (`lemma_heavy_unconditioned_false`,
  `thm_heavy_uniform_quantifier_false`).
- [LongRangeDependent.lean](Papers/arxiv_2603_19648/LongRangeDependent.lean): LRD averaged-noise and auxiliary-iterate
  bounds (`avgNoise_sq_le_lrd`, `avgNoise_sq_le_lrd_rpow`, `auxIter_sq_le_lrd`), Theorem 3
  (`sa_lrd_mse_bound`, `sa_lrd_converges`), stationary causal Gaussian linear process witness
  (`gaussianLRDNoise` at `δ = 1 / 2`), and counterexamples to the unconditioned/uniform literal
  statements (`lemma_LRD_unconditioned_false`, `thm_LRD_uniform_quantifier_false`).
- [Applications.lean](Papers/arxiv_2603_19648/Applications.lean): Section 5.1 SGD (`sgdIter`,
  `existsUnique_isMinOn_of_strongConvexOn_lipschitz`, `sgd_*_bound`) and Section 5.2 gradient
  play (`gameGradientOp`, `gradientPlayIter`, `gradientPlayIter_eq_saIter`,
  `gradientPlay_*_bound`).
- [Witnesses.lean](Papers/arxiv_2603_19648/Witnesses.lean): joint intended-domain non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 2)` and `PiLp 2` for Theorems 1–3 and Sections 5.1–5.2
  (`exists_nontrivial_sa_standard_witness`, `exists_nontrivial_sa_heavy_witness`,
  `exists_nontrivial_sa_lrd_witness`, `exists_nontrivial_sgd_witness`,
  `exists_nontrivial_gradientPlay_witness`).

## Source & Attribution

- **Title**: *Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A Finite-Time Analysis*
- **Authors / Creators**: Siddharth Chandak, Anuj Yadav (listed as Anuj Kumar Yadav in `main.tex`),
  Ayfer Ozgur (listed as Ayfer Özgür in `main.tex`), Nicholas Bambos
- **Copyright**: Copyright © 2026 the author(s)
- **Source**: <https://arxiv.org/abs/2603.19648> (`arXiv:2603.19648v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranties**: Provided "as-is", without warranties or conditions of any kind (see CC BY 4.0
  Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: AI-generated Lean 4 formalization and documentation adapted from the
  `arXiv:2603.19648v1` LaTeX preprint. Modifications: mathematical definitions, assumptions,
  lemmas, theorems, applications, and source-statement clarifications translated and formally
  verified in Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.

## Formalization Notes

This section logs repairable mathematical discrepancies identified while formalizing
Siddharth Chandak, Anuj Yadav, Ayfer Ozgur, and Nicholas Bambos, *Heavy-Tailed and Long-Range
Dependent Noise in Stochastic Approximation: A Finite-Time Analysis*, `arXiv:2603.19648v1`
(`main.tex`). All logged items are repaired cleanly in Lean 4
under standard Lean axioms, and genuine counterexamples to the unconditioned/uniform literal
wordings are formalized alongside the repaired theorems.

### 1. Quantifier order on threshold and error constants (Theorems 1, 2, and 3)

- **Locations**: Section 3 (Theorem 1, `main.tex:162-165`; Theorem 2, `main.tex:180-183`;
  Theorem 3, `main.tex:206-209`).
- **Discrepancy**: Each main theorem states *"there exist constants $C_i, C_j, C_k$ such that
  if $\beta > C_i$, $K_0 \ge C_j$, then for all $k \ge 0$, ..."*, placing all three existential
  quantifiers uniformly before $\beta$ and $K_0$. In Appendix B (`main.tex:742-785`), however,
  $C_2$ depends on $\beta$ ($C_2 = \beta L^2 / \mu + \beta \mu$), $C_5$ and $C_8$ depend on
  $\beta$ ($C_5 = C_8 = \beta L^2 / \mu$), and $C_3, C_6, C_9$ depend on both $\beta$ and $K_0$
  (for instance, $C_3 = K_0 \|x_0 - x^*\|^2 + 2\beta\sigma^2/\mu$). Under the literal uniform
  quantifier placement, taking $K_0$ sufficiently large relative to $C_3, C_6, C_9$ at $k = 0$
  contradicts $\|x_0 - x^*\|^2 = 1$ (or $\|x_0 - x^*\|^p = 1$).
- **Formalized counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2603_19648.thm_standard_uniform_quantifier_false` and
    `Papers.arxiv_2603_19648.thm_standard_uniform_quantifier_false_euclidean` (`Standard.lean`).
  - `Papers.arxiv_2603_19648.thm_heavy_uniform_quantifier_false` (`HeavyTailed.lean`).
  - `Papers.arxiv_2603_19648.thm_LRD_uniform_quantifier_false` (`LongRangeDependent.lean`).
- **Repair**: Formalized both the explicit Appendix B statements (`sa_standard_mse_bound`,
  `sa_heavy_rpow_bound`, `sa_lrd_mse_bound`) and the sequential quantifier statements
  `∃ C_i, ∀ β > C_i, ∃ C_j, ∀ K_0 ≥ C_j, ∃ C_k, ∀ k` (`sa_standard_converges`,
  `sa_heavy_converges`, `sa_lrd_converges`).
- **Minor notation typo in Theorem 2**: `main.tex:182` prints $(k + K_1)^{p-1}$ in place of
  $(k + K_0)^{p-1}$ (cf. `main.tex:754`). Formalized with $K_0$.

### 2. Missing step-size threshold assumptions in intermediate lemmas (Lemmas 3 and 4)

- **Locations**: Section 4.2 (Lemma 3, `main.tex:276-286`; Lemma 4, `main.tex:291-302`).
- **Discrepancy**: Both lemmas state their moment bounds under only Assumptions 1 and 3 (or 1
  and 4), omitting the step-size threshold hypotheses $\beta \ge C_4, K_0 \ge C_5$ (for Lemma 3,
  used in `main.tex:521, 582-585`) and $\beta \ge C_7, K_0 \ge C_8$ (for Lemma 4, used in
  `main.tex:629-680`). Without these thresholds, both unconditioned statements fail even on
  $F = \mathrm{id} : \mathbb{R} \to \mathbb{R}$ at $K_0 = 1, k = 1$.
- **Additional intermediate-step note at `k = 0` in Lemma 4(a)**: `main.tex:646` writes
  $\left(2 + \frac{4 k^{1-\delta}}{1-\delta}\right)\zeta^2\sigma^2\tilde{\beta}_k \le
  \frac{6\zeta^2\sigma^2}{1-\delta} k^{1-\delta}\tilde{\beta}_k$, which fails at $k = 0$
  (where the left-hand side factor is $2\zeta^2\sigma^2\tilde{\beta}_0 > 0$ while the
  right-hand side is $0$). Nevertheless, the stated conclusion of Lemma 4(a) still holds at
  $k = 0$ because $U_0 = 0$.
- **Formalized counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2603_19648.lemma_heavy_unconditioned_false` (`HeavyTailed.lean`).
  - `Papers.arxiv_2603_19648.lemma_LRD_unconditioned_false` (`LongRangeDependent.lean`).
- **Repair**: Added `constC4 p μ L ≤ β` and `constC5 β μ L ≤ K₀` in `avgNoise_rpow_le_heavy`,
  `auxIter_rpow_le_heavy`; added `constC7 δ μ L ≤ β` and `constC8 β μ L ≤ K₀` and split
  `k = 0` vs `1 ≤ k` in `avgNoise_sq_le_lrd`, `avgNoise_sq_le_lrd_rpow`, `auxIter_sq_le_lrd`.

### 3. Missing positivity hypothesis and symbol typo in Appendix C (Lemma 5)

- **Location**: Appendix C (Lemma 5, `main.tex:789-792`).
- **Discrepancy**: Lemma 5 writes *"for $\phi, K > 0$"* (a minor symbol typo for
  $K_0 > 0$) and uses $\mathfrak{a} > 0$ in its proof (`main.tex:798`), while omitting
  $\mathfrak{a} > 0$ from the hypotheses. Without $\mathfrak{a} > 0$, $\mathfrak{a} = -1$,
  $\phi = 1$, $K_0 = 1$, $k = 1$ satisfies $\phi, K_0 > 0$, $\phi > 1/\mathfrak{a} = -1$, and
  $\mathfrak{a}\phi_i \le 1$, yet $\prod_{i=0}^{0}(1 - \mathfrak{a}\phi_i) = 2 > 1/2 =
  K_0 / (1 + K_0)$.
- **Formalized counterexample**: `Papers.arxiv_2603_19648.lemma_aux1_missing_pos_false`
  (`Standard.lean`).
- **Repair**: `Papers.arxiv_2603_19648.aux_prod_le` (`AuxLemmas.lean`) explicitly assumes
  `0 < a` and `0 < K₀`.

### 4. Minor proof-text symbol slips in Appendix B.1

- **Locations**: Appendix B.1 (`main.tex:733` and `main.tex:742-743, 759, 780`).
- **Discrepancy**: At `main.tex:733`, the invocation of Lemma 6 prints
  $\epsilon = \tilde{\beta}^2$ instead of $\epsilon = \beta^2$ (with $\sigma^2$ factored out).
  Additionally, the statements of Theorems 1–3 write strict step-size threshold $\beta > C_i$,
  whereas Appendix B assumes $\beta \ge C_i$; the proof works under $\beta \ge C_i$, which
  implies the strict form $\beta > C_i$. Both are cleanly handled in `Standard.lean`,
  `HeavyTailed.lean`, and `LongRangeDependent.lean`.

### 5. Positive ambient dimension in Assumption 1

- **Location**: Section 2 (Assumption 1, `main.tex:136-143`).
- **Note**: Assumption 1 works over $\mathbb{R}^d$ and uses $\mu \le L$ and
  $\lambda = \sqrt{1 - \mu^2 / L^2} < 1$ in Lemma 1, which requires positive ambient
  dimension. When generalizing to an arbitrary real inner product space `H` in `Defs.lean`,
  this is made explicit via the `[Nontrivial H]` typeclass assumption.
