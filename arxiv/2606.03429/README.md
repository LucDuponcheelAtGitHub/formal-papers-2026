# Modeling Discrete Data with High-Order Vector Potts Models (`arXiv:2606.03429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aaron De Clercq, Merijn Moody, and Clélia de Mulatier, *"Modeling
Discrete Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`), developed inside
`namespace Papers.arxiv_2606_03429` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Modeling Discrete Data with High-Order Vector Potts Models*
- **Author(s)**: Aaron De Clercq, Merijn Moody, Clélia de Mulatier
- **Copyright**: Copyright © 2026 Aaron De Clercq, Merijn Moody, Clélia de Mulatier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03429 (`arXiv:2606.03429v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the compiled mathematical definitions, constructions,
properties, theorems, corollaries, and structural examples** in `arXiv:2606.03429v1` (Sections 1–6
and Appendices A–D) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms and zero open-conjecture hypotheses.

Seven localized statement discrepancies found in the preprint (six algebraic/combinatorial/asymptotic
discrepancies with repaired theorems, plus one finite-$N$ divergence between exact IMCM evidence and
maximum likelihood) are formally verified with counterexamples and repairs in
[Formalization Notes](#formalization-notes).

Empirical numerical results reported on external US Supreme Court voting and Big Five Personality Test
datasets (`3_MCM.tex` Tables 1–2, Figures 7 and 9), heuristic search implementations (`3_MCM.tex`
Sec. 6.2), and prose discussion (`4_Discussion.tex`) lie outside formal theorem-proving scope; all
underlying theoretical invariance, monotonicity, and pairwise-operator identities referenced by those
sections (`fixedBasis_mcmEvidence_perm_invariance`, `log_mcmEvidence_embed_strict_lt`,
`log_mcmEvidence_embed_diff_eq_of_rank_multiset`, `pairwiseSymmetricOp_colorDot_eq_zero_iff`) are
formally proved.

## Canonical Upstream Carriers Reused

- **Information theory & entropy**: `InformationTheory.pmfShannonEntropyReal`,
  `InformationTheory.discreteKLDiv`, `InformationTheory.discreteKLDiv_nonneg`
  (`PaperLib.InformationTheory.Entropy.Shannon`).
- **Dirichlet simplex & Jeffreys' prior**: `TauCeti.Probability.dirichletChartRegion`,
  `TauCeti.Probability.dirichletChartPDFReal`, `TauCeti.Probability.lintegral_dirichletChartPDF_eq_one`,
  `TauCeti.Probability.integrable_dirichletChartPDFReal`
  (`TauCeti.Probability.Distributions.Dirichlet.Density`).
- **Simplex Beta & Stirling–Binet**: `Real.simplexBetaIntegral`,
  `Real.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum`
  (`PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic`); `Real.log_Gamma_eq_binetMu`,
  `Real.binetMu_pos`, `Real.binetMu_lt_inv_twelve_mul`
  (`PaperLib.Analysis.SpecialFunctions.StirlingBinet`); `Real.Gamma_one_half_eq`
  (`Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`).
- **Combinatorics & linear algebra**: `Nat.Partition` (`Mathlib.Combinatorics.Enumerative.Partition.Basic`),
  `Finpartition`, `Nat.bell`, `Finpartition.card_finpartition`, `Nat.bell_eq_sum_stirlingSecond`
  (`PaperLib.Combinatorics.Enumerative.Twelvefold`, `Mathlib.Combinatorics.Enumerative.Bell`),
  and `Matrix.det_add_replicateCol_mul_replicateRow` (`Mathlib.LinearAlgebra.Matrix.SchurComplement`).

## Module Map

| Module | Sections / Appendices | Summary |
| :--- | :--- | :--- |
| [`SpinModels.lean`](Papers/arxiv_2606_03429/SpinModels.lean) | Sec. 2.1–2.4, App. A.1, A.5 | $q$-state spins, complex/real models, comparison Potts/Blume models, geometric energy, single-interaction entropy |
| [`FourierAnalysis.lean`](Papers/arxiv_2606_03429/FourierAnalysis.lean) | Sec. 2.3–2.4.2, App. A.2–A.4 | Complex/real spin-operator orthogonality, Fourier log-probability expansion, inverse Fourier formulas |
| [`ComparisonModels.lean`](Papers/arxiv_2606_03429/ComparisonModels.lean) | Sec. 2.2 | Continuous XY limit ($q \to \infty$), generalized pairwise Potts representation, standard Potts non-completeness |
| [`EulerCoefficients.lean`](Papers/arxiv_2606_03429/EulerCoefficients.lean) | Sec. 3.2–3.3, App. B.1–B.3 | Generalized Euler coefficients $c_r(x)$, $A_r(x)$, $B_r(x)$, $C^\eta_{r'}(x)$, $q = 2, 3$ formulas, Formalization Note #1 |
| [`ModelRankDim.lean`](Papers/arxiv_2606_03429/ModelRankDim.lean) | Sec. 3.4 | Independent operator sets, $\mathrm{rank}(\mathcal{M}) \le \dim(\mathcal{M}) \le n$, prime equality, $q = 6$ gap |
| [`LoopExpansion.lean`](Papers/arxiv_2606_03429/LoopExpansion.lean) | Sec. 3.1–3.2, App. B.4–B.5 | Loop set $\mathcal{L}_q(\mathcal{M})$, reduced loop set $\mathcal{L}_q^{cc}$, complex and real loop expansions |
| [`ClusterExpansion.lean`](Papers/arxiv_2606_03429/ClusterExpansion.lean) | Sec. 3.3.1–3.3.3 | Independent & weakly independent models, cluster expansions, Corollary 1 repair & Formalization Note #2 |
| [`GaugeTransformations.lean`](Papers/arxiv_2606_03429/GaugeTransformations.lean) | Sec. 4.1–4.4, App. C.1–C.3 | Gauge group $\mathcal{G}_q(n) \cong \mathrm{GL}_n(\mathbb{Z}/q\mathbb{Z})$, counting formulas, Fig. 4 example |
| [`ModelSymmetries.lean`](Papers/arxiv_2606_03429/ModelSymmetries.lean) | Sec. 4.5–4.7, App. C.2–C.3 | Linear map $f_{\mathcal{M}}$, loop kernel, Fisher information matrix, equivalence invariants, symmetries |
| [`OperatorIndependence.lean`](Papers/arxiv_2606_03429/OperatorIndependence.lean) | Sec. 4.3, 5.1–5.2, App. D.3 | CRT/Hensel linear independence over $\mathbb{Z}/q\mathbb{Z}$, basis extension, $\mathcal{N}_q(n, r)$ & Formalization Note #4 |
| [`CompleteComponents.lean`](Papers/arxiv_2606_03429/CompleteComponents.lean) | Sec. 5.1 | Complete components, component bases, independent components, `ppty:MCM:basis-of-ICs` & Formalization Note #3 |
| [`MinimallyComplexModels.lean`](Papers/arxiv_2606_03429/MinimallyComplexModels.lean) | Sec. 5.1–5.2, App. D.1–D.2 | MCMs, IMCMs, partition uniqueness, gauge invariance, preferred bases, Fig. 5 examples |
| [`MCMClasses.lean`](Papers/arxiv_2606_03429/MCMClasses.lean) | Sec. 5.2 | Rank-multiplicity classification (`Th:GT:MCM:inverse`) and integer partition bijection |
| [`MCMCounting.lean`](Papers/arxiv_2606_03429/MCMCounting.lean) | Sec. 5.2, App. D.3 | Exact counts $\mathcal{N}_{\mathrm{ind}}$, $\mathcal{N}_{\mathrm{CC}}$, $\mathcal{N}_{\mathrm{MCM}}$, $q = 3, n = 3$ check, Formalization Note #5 |
| [`MCMFactorization.lean`](Papers/arxiv_2606_03429/MCMFactorization.lean) | Sec. 5.3, App. D.4–D.5 | Bell-number fixed-basis count, distribution factorization, Dirichlet chart bijection |
| [`MCMInference.lean`](Papers/arxiv_2606_03429/MCMInference.lean) | Sec. 5.3, App. D.6, D.8 | Likelihood factorization, KL-divergence MLE, ICC FIM determinant, block-diagonal MCM FIM |
| [`MCMEvidence.lean`](Papers/arxiv_2606_03429/MCMEvidence.lean) | Sec. 5.3–5.4, App. D.7–D.9 | Manifold volume $V_{\mathrm{icc}}$, geometric complexity $c_{\mathcal{M}}$, Jeffreys' prior, exact evidence, stochastic complexity |
| [`MCMAsymptotics.lean`](Papers/arxiv_2606_03429/MCMAsymptotics.lean) | Sec. 1, Sec. 5.4, App. D.10 | Finite-$N$ Stirling–Binet bounds, $O(1/N)$ evidence expansion, MDL comparison & Formalization Note #6 |
| [`MCMApplications.lean`](Papers/arxiv_2606_03429/MCMApplications.lean) | Sec. 6.1.2, 6.3, 6.4 | IMCM MLE/evidence, finite-$N$ counterexample (Formalization Note #7), embedding penalty monotonicity, color-permutation invariance |

## Umbrella Entrypoint

All modules are re-exported by [`../arxiv_2606_03429.lean`](Papers/arxiv_2606_03429/).

## Formalization Notes

This section records localized statement discrepancies observed while formalizing Aaron De Clercq,
Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts
Models"* (`arXiv:2606.03429v1`). Every item below corresponds to a compiled statement in
`arXiv:2606.03429v1` and is paired with a verified Lean 4 counterexample or discrepancy theorem
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2606_03429`, together with the sharp repaired characterization where
applicable.

---

### 1. Sign in $q = 3$ generalized Euler coefficients $c_1(x)$ and $c_2(x)$
- **Source location**: Appendix B.1, Eq. (`eq:Euler:coeff:q=3`) (`5_Appendix.tex:331-341`,
  `arXiv:2606.03429v1`).
- **Discrepancy**: Eq. (`eq:Euler:coeff:q=3`) prints
  $$c_1(x) = \frac{1}{3}\left[e^x + 2e^{-x/2}\cos\!\left(\frac{\sqrt{3}}{2}x + \frac{\pi}{3}\right)\right], \qquad c_2(x) = \frac{1}{3}\left[e^x + 2e^{-x/2}\cos\!\left(\frac{\sqrt{3}}{2}x - \frac{\pi}{3}\right)\right]$$
  with a $+$ sign before $2e^{-x/2}\cos(\dots)$. At $x = 0$, the printed right-hand side equals
  $\frac{1}{3}(1 + 2\cos(\pm\frac{\pi}{3})) = \frac{2}{3} \neq 0$, whereas by definition of the
  power series $c_1(0) = c_2(0) = 0$.
- **Lean verification & repair**:
  - Discrepancy check: `Papers.arxiv_2606_03429.eulerCoeff_three_one_zero_discrepancy`
    (`EulerCoefficients.lean`).
  - Repaired closed forms: `Papers.arxiv_2606_03429.eulerCoeff_three_one` and
    `Papers.arxiv_2606_03429.eulerCoeff_three_two`, proving
    $$c_{1,2}(x) = \frac{1}{3}\left[e^x - 2e^{-x/2}\cos\!\left(\frac{\sqrt{3}}{2}x \pm \frac{\pi}{3}\right)\right].$$

---

### 2. Converse of Corollary 1 for composite even $q > 2$ with self-conjugate operators
- **Source location**: Section 3.3.2, Corollary 1 (`2a_LoopExpansion.tex:326-330`,
  `arXiv:2606.03429v1`).
- **Discrepancy**: Corollary 1 states that a real-valued model is independent (Definition
  `def:strongindependent:model`) *if and only if* its reduced loop set
  $\mathcal{L}_q^{cc}(\mathcal{M}_0, \mathcal{M}_1)$ equals $\{(\mathbf{0}, \mathbf{0})\}$. The
  forward implication holds for every $q \ge 2$, and the converse holds whenever $q = 2$ or
  $\mathcal{M}_0 = \emptyset$ (in particular for all odd or prime $q$). However, for composite
  even $q > 2$ with $\mathcal{M}_0 \neq \emptyset$, the converse fails because an operator
  $\boldsymbol{\mu} \in \mathcal{M}_0$ has additive order $2 < q$: taking $c = q/2 \neq 0$ in
  $\mathbb{Z}/q\mathbb{Z}$ yields $c\boldsymbol{\mu} = \mathbf{0}$ even though
  $\ell_0 \in (\mathbb{Z}/2\mathbb{Z})^{K_0}$ only detects $c \equiv 0, 1 \pmod 2$.
- **Lean verification & repair**:
  - Counterexample: `Papers.arxiv_2606_03429.corollary1_counterexample_q_four`
    (`ClusterExpansion.lean`), with $q = 4$, $n = 1$, $\mathcal{M}_0 = \{(2)\}$, and
    $\mathcal{M}_1 = \emptyset$, where $\mathcal{L}_4^{cc} = \{(\mathbf{0}, \mathbf{0})\}$ yet
    the model is not independent.
  - Sharp repairs: `Papers.arxiv_2606_03429.isRealIndependentDecomp_iff_reducedLoopSet_of_isEmpty`
    and `Papers.arxiv_2606_03429.isRealIndependentDecomp_iff_reducedLoopSet_and_q_two_or_empty`.

---

### 3. Basis union and dimension additivity for non-complete independent components (`ppty:MCM:basis-of-ICs`)
- **Source location**: Section 5.1, Property `ppty:MCM:basis-of-ICs` (`3_MCM.tex:313-319`,
  `arXiv:2606.03429v1`).
- **Discrepancy**: `ppty:MCM:basis-of-ICs` states that if components $\mathcal{M}_a$ are
  independent in the sense of Definition `def:ICs` (bases $B_{\mathcal{M}_a}$ are jointly
  independent over $\mathbb{Z}/q\mathbb{Z}$), then $\bigcup_a B_{\mathcal{M}_a}$ is a basis of
  $\mathcal{M} = \bigcup_a \mathcal{M}_a$ and $\dim(\mathcal{M}) = \sum_a \dim(\mathcal{M}_a)$.
  While joint independence of $\bigcup_a B_{\mathcal{M}_a}$ holds for all $q \ge 2$, minimality of
  its cardinality fails for non-complete components over composite $q$, where torsion divisors allow
  strictly smaller generating sets for $\mathcal{M}$.
- **Lean verification & repair**:
  - Counterexample: `Papers.arxiv_2606_03429.ic_basis_dim_q_six_counterexample`
    (`CompleteComponents.lean`), with $q = 6$, $n = 2$, $\mathcal{M}_1 = \{(2, 0)\}$, and
    $\mathcal{M}_2 = \{(0, 3)\}$: $\{(1, 0)\}$ and $\{(0, 1)\}$ are valid independent component
    bases, yet $\mathcal{M}_1 \cup \mathcal{M}_2 \subseteq \langle (2, 3) \rangle$, giving
    $\dim(\mathcal{M}_1 \cup \mathcal{M}_2) = 1 < 2 = \dim(\mathcal{M}_1) + \dim(\mathcal{M}_2)$.
  - Sharp repairs: holds unconditionally for prime $q$
    (`Papers.arxiv_2606_03429.ppty_ICs_basis_dim_prime` in `CompleteComponents.lean`) and for all
    $q \ge 2$ when every component is complete
    (`Papers.arxiv_2606_03429.IsMCMPartition.modelRank_eq_sum_and_dim` in
    `MinimallyComplexModels.lean`).

---

### 4. Prime-power lift exponent in $\mathcal{N}_q(n, r)$
- **Source location**: Section 5.2, Property `ppty:NbMCM:inClass` (`3_MCM.tex:545-555`, Eq.
  `eq:Nb_MCM:inClass`), and Appendix D.3 (`5_Appendix.tex:870-874`, `arXiv:2606.03429v1`).
- **Discrepancy**: For composite $q = \prod_{k=1}^K p_k^{m_k}$, the count $\mathcal{N}_q(n, r)$ of
  ordered $r$-tuples of linearly independent interaction vectors in $(\mathbb{Z}/q\mathbb{Z})^n$ is
  printed with prime-power factor $p_k^{(m_k - 1)n^2}$ instead of $p_k^{(m_k - 1)nr}$ (confusing
  the $r = n$ gauge-transformation case with general $r \le n$).
- **Lean verification & repair**:
  - Counterexample: `Papers.arxiv_2606_03429.numIndepOpTuples_paper_counterexample`
    (`OperatorIndependence.lean`), showing that for $q = 4, n = 2, r = 1$ the true count is $12$,
    whereas the printed formula evaluates to $48 > 16 = |(\mathbb{Z}/4\mathbb{Z})^2|$.
  - Sharp formula: `Papers.arxiv_2606_03429.card_linearIndependent_eq_numIndepOpTuples`
    (`OperatorIndependence.lean`), proving
    $\mathcal{N}_q(n, r) = \prod_{k=1}^K p_k^{(m_k - 1)nr} \prod_{i=0}^{r-1} (p_k^n - p_k^i)$.

---

### 5. Prime-power lift exponent in $\mathcal{N}_{\mathrm{CC}}(n, r)$
- **Source location**: Appendix D.3, unnumbered display equation for $\mathcal{N}_{\mathrm{CC}}(n, r)$ (`5_Appendix.tex:900-908`, `arXiv:2606.03429v1`).
- **Discrepancy**: Substituting the expression from Item 4 into
  $\mathcal{N}_{\mathrm{CC}}(n, r) = \mathcal{N}_q(n, r) / \mathcal{N}_q(r, r)$ gives
  $p_k^{(m_k - 1)(n^2 - r^2)}$ instead of $p_k^{(m_k - 1)r(n - r)}$.
- **Lean verification & repair**:
  - Counterexample: `Papers.arxiv_2606_03429.numCC_paper_counterexample` (`MCMCounting.lean`),
    showing that for $q = 4, n = 2, r = 1$ there are $6$ rank-$1$ complete components whereas the
    printed formula evaluates to $24$.
  - Sharp formula: `Papers.arxiv_2606_03429.card_completeComponent_eq` (`MCMCounting.lean`),
    proving $\mathcal{N}_{\mathrm{CC}}(n, r) = \prod_{k=1}^K p_k^{(m_k - 1)r(n - r)} \prod_{i=0}^{r-1} \frac{p_k^n - p_k^i}{p_k^r - p_k^i}$ and establishing the downstream MCM class count `Papers.arxiv_2606_03429.card_mcmInClass_eq`.

---

### 6. Sign in the MDL description-length expansion (`eq:MDL`)
- **Source location**: Section 1, Eq. (`eq:MDL`) (`0_intro.tex:259-261`, `arXiv:2606.03429v1`).
- **Discrepancy**: Eq. (`eq:MDL`) prints the description length of the data $\boldsymbol{\hat{s}}$
  under model $\mathcal{M}$ as
  $$L(\boldsymbol{\hat{s}} \mid \mathcal{M}) = \max_{\boldsymbol{g}} \log P(\boldsymbol{\hat{s}} \mid \boldsymbol{g}, \mathcal{M}) - \frac{K}{2}\log\!\left(\frac{N}{2\pi}\right) - c_{\mathcal{M}} + O\!\left(\frac{1}{N}\right).$$
  That right-hand side is actually the asymptotic expansion of $+\log P(\boldsymbol{\hat{s}} \mid \mathcal{M})$
  (Appendix D.10, Eq. `SM:eq:CM:LogEvidence:expansion`), which is negative, rather than Rissanen's
  positive description length / stochastic complexity $-\log P(\boldsymbol{\hat{s}} \mid \mathcal{M})$
  (Section 5.4).
- **Lean verification & repair**:
  - Verified expansions: `Papers.arxiv_2606_03429.log_mcmEvidence_eq_maxLogLikelihood_isBigO`
    (for $+\log P$) and `Papers.arxiv_2606_03429.neg_log_mcmEvidence_eq_maxLogLikelihood_isBigO`
    (for $-\log P$) in `MCMAsymptotics.lean`.
  - Sign check: `Papers.arxiv_2606_03429.iccComplexity_two_one_eq_log_pi` (`MCMAsymptotics.lean`),
    proving that for $q = 2, r = 1, N \ge 9$, $-\log P(\boldsymbol{D} \mid \mathcal{M}_{\mathrm{icc}}) \ge 0$
    whereas the leading terms on the right-hand side of Eq. (`eq:MDL`) are strictly negative.

---

### 7. Finite-$N$ divergence between maximum evidence and maximum likelihood among rank-$n$ IMCMs
- **Source location**: Section 6.1.2 (`3_MCM.tex:965-966`, `arXiv:2606.03429v1`).
- **Discrepancy**: Section 6.1.2 claims that because all IMCMs with $n$ ICCs belong to the same
  equivalence class (and share the same geometric complexity), the IMCM with the largest evidence
  among them coincides with the IMCM with the largest maximum likelihood. This holds asymptotically as
  $N \to \infty$ when every cell has positive empirical count (`log_mcmEvidence_eq_maxLogLikelihood_isBigO`),
  because the $O(1/N)$ finite-sample Stirling–Binet terms depend on the empirical count vector
  $\{k_{\boldsymbol{\nu}}\}$, not solely on the empirical entropy. At finite $N$, the highest-evidence
  rank-$n$ IMCM and the highest-ML rank-$n$ IMCM need not coincide.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2606_03429.imcm_max_evidence_ne_max_likelihood_counterexample`
    (`MCMApplications.lean`), constructing at $q = 3, n = 2, N = 11$ an explicit dataset
    $\boldsymbol{D}$ ($8 \times (0, 0)$, $1 \times (0, 1)$, $1 \times (1, 0)$, $1 \times (2, 2)$)
    and two gauge-equivalent rank-$2$ IMCMs $\mathcal{M}_1, \mathcal{M}_2$ with identical rank $2$,
    operator count $4$, and geometric complexity such that $\mathcal{M}_2$ has strictly larger maximum
    likelihood (and attains strictly larger likelihood than every parameter vector on $\mathcal{M}_1$),
    yet $\mathcal{M}_1$ has strictly larger exact Bayesian evidence (by a factor of $17/15$).
