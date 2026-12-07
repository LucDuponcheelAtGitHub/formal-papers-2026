# On $m$-Fullness in Number Fields (`arXiv:2610.12543v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *On $m$-fullness in number fields* by Michiel Horikx and Marta Pieropan
(`arXiv:2610.12543v1`).

## Formalization Notes

The notes below record two intermediate statement discrepancies observed while formalizing *On
$m$-fullness in number fields* by Michiel Horikx and Marta Pieropan (`arXiv:2610.12543v1`,
`Horikx-Pieropan_On_m-fullness_in_number_fields.tex`). Neither discrepancy affects the three main
results of the paper (Theorem 1, Corollary 2, and Theorem 3), all of which hold unconditionally as
stated.

---

### 1. Ideal-Class Condition in the $m$-th Power Estimate (Proposition 5, Section 3, lines 314–320)

- **Compiled source location (`arXiv:2610.12543v1`)**:
  `Horikx-Pieropan_On_m-fullness_in_number_fields.tex`, Section 3, Proposition 5
  (lines 314–320; proof at lines 323–333).
- **Source statement**:
  For a positive integer $m$ and every ideal class $c \in \mathrm{Cl}(K)$,
  \[
    \sum_{N(I) \le x} \mathbf{1}_{\mathcal{I}_m, c}(I)
      = \frac{\rho_K \#\mathrm{Cl}(K)[m]}{h_K}\,x^{\frac{1}{m}}
        + O\!\left(x^{\frac{d_K - 1}{m d_K}}\right).
  \]
- **Note**:
  Writing $I = J^m$ as in lines 323–327 partitions the sum over those classes $c' \in
  \mathrm{Cl}(K)$ satisfying $m c' = c$. When $c \in m\mathrm{Cl}(K)$, the fiber $\{c' \in
  \mathrm{Cl}(K): m c' = c\}$ is a coset of $\mathrm{Cl}(K)[m]$ of cardinality
  $\#\mathrm{Cl}(K)[m]$, yielding the stated leading constant. When $c \notin m\mathrm{Cl}(K)$, the
  fiber is empty and $\sum_{N(I) \le x} \mathbf{1}_{\mathcal{I}_m, c}(I) = 0$ for all $x$, whereas
  $\rho_K \#\mathrm{Cl}(K)[m] / h_K > 0$.
  In the proof of Theorem 1 (lines 355–359), Proposition 5 is applied only to ideal classes
  $c - \widetilde{c}$ with $\widetilde{c} \in c + m\mathrm{Cl}(K)$, all of which belong to
  $m\mathrm{Cl}(K)$, so Theorem 1 and Corollary 2 are unaffected.
- **Counterexample in Lean**:
  On $K = \mathbb{Q}(\sqrt{-5})$ (`QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0`), which has degree $d_K =
  2$, class number $h_K = 2$, and $2$-torsion cardinality $\#\mathrm{Cl}(K)[2] = 2$, every square
  ideal is principal, so for the non-principal class $c \ne [\mathcal{O}_K]$ and $m = 2$, the sum
  is identically $0$ while $(\rho_K \#\mathrm{Cl}(K)[2] / h_K)\,x^{1/2} = \rho_K x^{1/2}$ grows
  without bound relative to $x^{1/4}$:
  - `Papers.arxiv_2610_12543.exists_not_isBigO_sum_idealsLE_mPowerIdeals_sub_sqrtNegFive`
    (`Papers/arxiv_2610_12543/IdealBounds.lean`).
- **Sharp amended statements in Lean**:
  - `Papers.arxiv_2610_12543.isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem` (under $c \in m\mathrm{Cl}(K)$),
  - `Papers.arxiv_2610_12543.sum_idealsLE_mPowerIdeals_eq_zero_of_notMem` (exact vanishing when
    $c \notin m\mathrm{Cl}(K)$),
  - `Papers.arxiv_2610_12543.isBigO_sum_idealsLE_mPowerIdeals_sub_indicator` (unified indicator formula for all
    $c \in \mathrm{Cl}(K)$) in `Papers/arxiv_2610_12543/IdealBounds.lean`.

---

### 2. Principal-Ideal Generators vs. Elements of Fixed Norm (Proposition 7, Section 4, lines 433–442, and Section 5, lines 503–504)

- **Compiled source location (`arXiv:2610.12543v1`)**:
  `Horikx-Pieropan_On_m-fullness_in_number_fields.tex`, Section 4, Proposition 7
  (lines 433–442; proof at lines 444–464), and Section 5, proof of Theorem 3 (lines 503–504).
- **Source statement**:
  For a nonzero principal ideal $I$ of $\mathcal{O}_K$ and $x \ge N(I)$, Proposition 7 defines
  $N''_{N(I)}(x)$ as the number of elements $\alpha \in \mathcal{O}_K$ of norm $N(I)$ and height
  $H(\alpha) \le x$ (line 446), asserts $N''_{N(I)}(x) = \#\mu_K$ when $r_1 + r_2 = 1$ and
  $N''_{N(I)}(x) = \#\mu_K Q_{r_1+r_2-1}(\log x, \log N(I)) / R_K + O((\log x)^{r_1+r_2-2})$
  uniformly in $N(I)$ when $r_1 + r_2 \ge 2$, and Section 5 (lines 503–504) writes
  $N'_m(x) = 1 + \sum_{I \in \mathcal{F}_{m,0},\, N(I) \le x} N''_{N(I)}(x)$ by stating that
  principal ideals of $\mathcal{O}_K$ are equal if and only if they have the same norm.
- **Note**:
  In number fields where rational primes split into distinct principal prime ideals, distinct
  principal ideals can share the same ideal norm, and non-associate algebraic integers can share
  both the same ideal norm and the same algebraic norm. Consequently, the set $\{\alpha \in
  \mathcal{O}_K: N(\alpha) = N(I)\}$ is a union over all principal ideals of norm $N(I)$ rather
  than a single $\mathcal{O}_K^\times$-coset, whereas the generators $\{\alpha \in \mathcal{O}_K:
  \alpha\mathcal{O}_K = I\}$ of a fixed principal ideal $I = \alpha_0\mathcal{O}_K$ form a single
  $\mathcal{O}_K^\times$-orbit mapping onto one coset of the unit lattice $\Lambda$ in logarithmic
  space. Moreover, partitioning nonzero $m$-full algebraic integers directly by the principal ideal
  $I = \alpha\mathcal{O}_K$ they generate gives
  \[
    N'_m(x) = 1 + \sum_{I \in \mathcal{F}_{m,0},\, N(I) \le x}
      \#\{\alpha \in \mathcal{O}_K: \alpha\mathcal{O}_K = I,\; H(\alpha) \le x\}
  \]
  without requiring principal ideals of equal norm to coincide, so Theorem 3 remains valid verbatim.
- **Counterexample in Lean**:
  On the Gaussian field $K = \mathbb{Q}(i)$ (`Papers.arxiv_2610_12543.GaussianField`, where
  $r_1 = 0$, $r_2 = 1$, $r_1 + r_2 = 1$, and $\#\mu_K = 4$), the principal ideals
  $I_1 = (2 + i)\mathbb{Z}[i]$ and $I_2 = (2 - i)\mathbb{Z}[i]$ are distinct
  (`Papers.arxiv_2610_12543.exists_ne_isPrincipal_absNorm_eq_gaussian`) and both have norm $5$.
  For every $x \ge 5$, both the ideal-norm fiber and the algebraic-norm fiber of norm $5$ and height
  at most $x$ have cardinality $8 \ne 4 = \#\mu_{\mathbb{Q}(i)}$:
  - `Papers.arxiv_2610_12543.fixedAbsNormHeightCount_gaussianPrimePos_eq_eight`,
  - `Papers.arxiv_2610_12543.fixedAbsNormHeightCount_gaussianPrimePos_ne_torsion`,
  - `Papers.arxiv_2610_12543.fixedAlgebraNormHeightCount_gaussianPrimePos_eq_eight`,
  - `Papers.arxiv_2610_12543.fixedAlgebraNormHeightCount_gaussianPrimePos_ne_torsion`
    (`Papers/arxiv_2610_12543/GivenNorm.lean`).
- **Sharp amended statements in Lean**:
  Replacing the norm-fiber count with the generator count
  `Papers.arxiv_2610_12543.principalGeneratorHeightCount K I x` ($\#\{\alpha \in \mathcal{O}_K:
  \alpha\mathcal{O}_K = I,\; H(\alpha) \le x\}$) gives:
  - `Papers.arxiv_2610_12543.principalGeneratorHeightCount_eq_torsion_of_add_eq_one` ($r_1 + r_2 = 1$),
  - `Papers.arxiv_2610_12543.exists_abs_principalGeneratorHeightCount_sub_le_max` (for all $x \ge N(I)$ with
    $\max(1, \log x)^{r_1 + r_2 - 2}$ when $r_1 + r_2 \ge 2$),
  - `Papers.arxiv_2610_12543.exists_abs_principalGeneratorHeightCount_sub_le` (uniform in $I$ for
    $x \ge \max(N(I), 2)$ when $r_1 + r_2 \ge 2$) in `Papers/arxiv_2610_12543/GivenNorm.lean`,
  and feeds directly into `Papers.arxiv_2610_12543.mFullIntegerHeightCount_eq_one_add_sum` and
  `Papers.arxiv_2610_12543.isBigO_mFullIntegerHeightCount_sub` in
  `Papers/arxiv_2610_12543/MFullIntegers.lean`.

## Source & Attribution

- **Title**: *On $m$-fullness in number fields*
- **Authors / Creators**: Michiel Horikx, Marta Pieropan
- **Source**: [https://arxiv.org/abs/2610.12543v1](https://arxiv.org/abs/2610.12543v1) (version
  `arXiv:2610.12543v1`, October 8, 2026)
- **Copyright**: Copyright © 2026 Michiel Horikx, Marta Pieropan. Retained from the source preprint
  acknowledgements: *"For the purpose of open access, a CC BY public copyright license is applied to
  any Author Accepted Manuscript version arising from this submission."*
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties of
  any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the
  `CC BY 4.0` license.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv-2610.12543.lean` and
  `Papers/arxiv-2610.12543/*.lean`) together with `README.md` constitute an
  AI-generated formalization in Lean 4 adapted from the source preprint `arXiv:2610.12543v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.

## Mathematical Scope

Every definition, lemma, proposition, corollary, and theorem of `arXiv:2610.12543v1` is formalized
unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no custom axioms, no external pillar axioms, and no unformalized sections:

1. **Theorem 1**: Asymptotic formula for the counting function $N_{m, c}(x)$ of
   $m$-full nonzero integral ideals of $\mathcal{O}_K$ ($m \ge 2$) of norm at most $x$ in any ideal
   class $c \in \mathrm{Cl}(K)$, with explicit error $O(x^\nu (\log(x + 1))^\mu)$ where $\nu =
   1 / (m + 1)$ for $d_K \le m + 1$ and $\nu = (d_K - 1) / (m d_K)$ for $d_K > m + 1$, and $\mu = 1$
   if $d_K = m + 1$ and $0$ otherwise (`Papers.arxiv_2610_12543.isBigO_mFullIdealClassCount_sub`),
   recovering the classical Erdős--Szekeres / Bateman--Grosswald asymptotic for $m$-full positive
   integers at $K = \mathbb{Q}$ (`Papers.arxiv_2610_12543.Nat.isBigO_mFullCount_sub`).
2. **Corollary 2**: Asymptotic formula for the total count $N_m(x)$ of $m$-full
   nonzero integral ideals of $\mathcal{O}_K$ ($m \ge 1$) of norm at most $x$, with leading constant
   $\rho_K \prod_{\mathfrak{p}} (1 + \sum_{i = m + 1}^{2m - 1} N(\mathfrak{p})^{-i/m})$
   (`Papers.arxiv_2610_12543.isBigO_mFullIdealCount_sub`, accompanied by explicit convergence of the
   infinite Euler product in `Papers.arxiv_2610_12543.hasProd_mResidueEulerFactor`).
3. **Theorem 3**: Asymptotic formula for the number $N'_m(x)$ of $m$-full
   algebraic integers $\alpha \in \mathcal{O}_K$ ($m \ge 1$) of multiplicative Weil height
   $H(\alpha) \le x$, covering both the rank-zero regime $r_1 + r_2 = 1$ with error
   $O(x^\nu (\log(x + 1))^\mu)$ and the positive-unit-rank regime $r_1 + r_2 \ge 2$ with leading
   term $\frac{\#\mu_K \rho_K C_K C_{K, m}}{h_K}\,x^{1/m}(\log x)^{r_1 + r_2 - 1}$ and error
   $O(x^{1/m}(\log x)^{r_1 + r_2 - 2}\log\log x)$
   (`Papers.arxiv_2610_12543.isBigO_mFullIntegerHeightCount_sub`).

Two intermediate statement notes (an omitted $c \in m\mathrm{Cl}(K)$ condition in the first display
of Proposition 5 and the distinction between principal-ideal generators and full norm fibers in
Proposition 7) are documented with compiling counterexamples and sharp amended theorems in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2610.12543v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2610_12543.lean` | Re-exports all paper modules |
| §2 Counting tool (Proposition 4) | `Papers/arxiv_2610_12543/CountingTool.lean` | `Papers.arxiv_2610_12543.DefinesConvergentDirichletSeries`, `Papers.arxiv_2610_12543.idealBatemanGrosswaldCoeff`, `Papers.arxiv_2610_12543.isBigO_sum_idealsLE_sub_batemanGrosswald` |
| §1 & §3 Ideal factorizations, Proposition 5, Euler product | `Papers/arxiv_2610_12543/IdealBounds.lean` | `Papers.arxiv_2610_12543.Ideal.IsMFull`, `Papers.arxiv_2610_12543.mFullIdeals`, `Papers.arxiv_2610_12543.mPowerIdeals`, `Papers.arxiv_2610_12543.mResidueIdeals`, `Papers.arxiv_2610_12543.mPowerIdealsEquiv`, `Papers.arxiv_2610_12543.mFullIdealsEquiv`, `Papers.arxiv_2610_12543.isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem`, `Papers.arxiv_2610_12543.isBigO_sum_idealsLE_mResidueIdeals`, `Papers.arxiv_2610_12543.tsum_mResidueIdeals_eq_tprod` |
| §1 & §3 Theorem 1 & Corollary 2 | `Papers/arxiv_2610_12543/MFullIdeals.lean` | `Papers.arxiv_2610_12543.mFullIdealClassCount`, `Papers.arxiv_2610_12543.isBigO_mFullIdealClassCount_sub`, `Papers.arxiv_2610_12543.mFullIdealCount`, `Papers.arxiv_2610_12543.isBigO_mFullIdealCount_sub`, `Papers.arxiv_2610_12543.Nat.isBigO_mFullCount_sub` |
| §4 Subset-sum polytope volume & projections (Lemma 6) | `Papers/arxiv_2610_12543/PolytopeVolume.lean` | `Papers.arxiv_2610_12543.subsetSumPolytope`, `Papers.arxiv_2610_12543.subsetSumPoly`, `Papers.arxiv_2610_12543.volume_real_subsetSumPolytope`, `Papers.arxiv_2610_12543.image_starProjection_subsetSumPolytope`, `Papers.arxiv_2610_12543.exists_abs_ncard_indexedSubsetSumPolytope_inter_vadd_sub_le` |
| §4 Principal-ideal generators of bounded height (Proposition 7) | `Papers/arxiv_2610_12543/GivenNorm.lean` | `Papers.arxiv_2610_12543.mulHeight₁_coe_ringOfIntegers`, `Papers.arxiv_2610_12543.principalGeneratorHeightCount`, `Papers.arxiv_2610_12543.principalGeneratorHeightCount_eq_torsion_of_add_eq_one`, `Papers.arxiv_2610_12543.exists_abs_principalGeneratorHeightCount_sub_le` |
| §1 & §5 $m$-full algebraic integers (Theorem 3) | `Papers/arxiv_2610_12543/MFullIntegers.lean` | `Papers.arxiv_2610_12543.RingOfIntegers.IsMFull`, `Papers.arxiv_2610_12543.mFullIntegerHeightCount`, `Papers.arxiv_2610_12543.isBigO_mFullIntegerHeightCount_sub`, `Papers.arxiv_2610_12543.isBigO_ringOfIntegers_mulHeight₁_le_sub` |
