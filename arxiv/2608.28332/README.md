# Formalization of *The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete Hypertori* (`arXiv:2608.28332v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies noted while formalizing Yotam Svoray, *The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete Hypertori* (`arXiv:2608.28332v2`, compiled source `v6.tex`), in Lean 4 under standard Lean axioms.

### 1. Proposition 3.26 (`v6.tex:934–944`) — Omitted `1 / p` Factor on the Right-Hand Side

- **Source statement (`arXiv:2608.28332v2`, `v6.tex:935`)**: Under the standing assumption that $p$ is an odd prime (from Proposition 3.21), Proposition 3.26 states for $d = 2$:
  $$\mathrm{orb}_1 = \frac{1}{p}\sum_{[G : H] = p} (F(H) - 1) = 2 L_p - (p - 1) + \sum_{r \in \mathbb{F}_p^\times \setminus \{\pm 1\}} i\bigl(\mathrm{Cay}(\mathbb{Z}/p\mathbb{Z}, \{\pm 1, \pm r\})\bigr).$$
- **Note**: As derived in the author's own proof (`v6.tex:941–943`), the expression $2 L_p - (p - 1) + \sum_{r \in \mathbb{F}_p^\times \setminus \{\pm 1\}} i(\mathrm{Cay}(\mathbb{Z}/p\mathbb{Z}, \{\pm 1, \pm r\}))$ equals $p \cdot \mathrm{orb}_1$ rather than $\mathrm{orb}_1$; the prefactor $\frac{1}{p}$ is omitted before the rightmost sum in the displayed statement.
- **Concrete counterexample on genuine carriers (`d = 2`, `p = 3`)**: For the odd prime $p = 3$, $\mathbb{F}_3^\times \setminus \{\pm 1\} = \emptyset$ and $L_3 = 4$. The number of translation orbits of cardinality $3$ on $\mathrm{Ind}(T_2(3))$ is $\mathrm{orb}_1 = 2$, whereas the unscaled expression evaluates to $2 \cdot 4 - (3 - 1) + 0 = 6 = 3 \cdot \mathrm{orb}_1 \neq 2$.
- **Lean formalization (`Papers/arxiv-2608.28332/TamePrimes.lean`)**:
  - Amended identities: `Papers.arxiv_2608_28332.torusTransOrbitCount_two_mul_prime`, `Papers.arxiv_2608_28332.torusTransOrbitCount_two_eq_div`, and `Papers.arxiv_2608_28332.torusTransOrbitCount_two_ratCast`.
  - Compiling counterexample witness: `Papers.arxiv_2608_28332.torusTransOrbitCount_two_three_one` and `Papers.arxiv_2608_28332.not_unscaled_mobius_formula_at_three`.

### 2. Introduction Summary Theorem (`v6.tex:236–244`, Second Bullet) — Restriction to Non-Exceptional Indices `n ∉ E_d`

- **Source statement (`arXiv:2608.28332v2`, `v6.tex:241`)**: Under $d \ge 2$ and $\kappa_d$ algebraic, the second bullet of the introductory summary theorem states $\deg(a_d(n)^{1/n^d}) \to \infty$ without restricting $n \notin E_d = \{n \ge 1 : a_d(n) = \kappa_d^{n^d}\}$.
- **Note**: In the body of the paper, Theorem 4.15(2) (`v6.tex:1146–1149, 1163`) proves the quantitative lower bound and divergence $\deg(\gamma_n) \to \infty$ specifically as $n \to \infty$ through indices $n$ with $a_d(n) \neq \kappa_d^{n^d}$ ($n \notin E_d$). For any $n \in E_d$, $\gamma_n = a_d(n)^{1/n^d} = \kappa_d$ has fixed degree $D = [\mathbb{Q}(\kappa_d) : \mathbb{Q}]$, so divergence of $\deg(\gamma_n)$ along *all* $n \in \mathbb{N}$ is logically equivalent to $E_d$ being finite, whereas Section 5 proves only $\gcd(E_d) > 1$ (Proposition 5.3) and finiteness along powers of each fixed tame prime (Proposition 5.5).
- **Lean formalization (`Papers/arxiv-2608.28332/Approximation.lean`, `Papers/arxiv-2608.28332/Summary.lean`)**:
  - Divergence along $n \notin E_d$, unconditionally along all primes $p \to \infty$, and along powers of any tame prime: `Papers.arxiv_2608_28332.tendsto_natDegree_torusRoot_atTop`, `Papers.arxiv_2608_28332.tendsto_natDegree_torusRoot_primes_atTop`, `Papers.arxiv_2608_28332.tendsto_natDegree_torusRoot_tamePrime_pow_atTop`, and `Papers.arxiv_2608_28332.algebraicity_obstructions_summary`.
  - Exact equivalence with finiteness of $E_d$ and infinite-coincidence witness: `Papers.arxiv_2608_28332.tendsto_natDegree_torusRoot_atTop_iff_finite_exceptionalSet` and `Papers.arxiv_2608_28332.not_tendsto_natDegree_even_coincidence_witness`.

## Source & Attribution

- **Title**: *The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete Hypertori*
- **Author(s)**: Yotam Svoray
- **Copyright**: Copyright © 2026 Yotam Svoray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28332 (`arXiv:2608.28332v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a Lean 4 formalization of `arXiv:2608.28332v2` (`v6.tex`) inside `namespace Papers.arxiv_2608_28332`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

Every compiled definition, lemma, proposition, theorem, and corollary of the source manuscript is formalized on shared mathematical carriers (`SimpleGraph.addCayley`, `SymbolicDynamics.FullShift.Subshift`, `Matrix.perronRoot`, `PowerSeries`, `ℤ_[p]`, `ℚ_[p]`, `NumberField`, `IsDedekindDomain.HeightOneSpectrum`, `TauCeti.mahlerMeasure`, `NumberField.absLogHeight₁`, `TauCeti.IsPisot`, `Real.IsSalem`, and `Matrix.padicTraceLimit` in `PaperLib.LinearAlgebra.Matrix.TraceCongruence`):

1. **Hypertori, Grids, and Transfer Matrices (`Defs.lean`, `Asymptotics.lean`)**:
   - Discrete hypertorus Cayley graphs $T_d(n)$ on $(\mathbb{Z}/n\mathbb{Z})^d$, grid graphs $B_d(n)$, independent-set counts $a_d(n)$, Lucas-number specialization $a_1(n) = L_n$ (Definition 2.1 and Example 2.3), and trace identity $a_d(n) = \mathrm{tr}(M_d(n)^n)$ (Definition 2.12 and Proposition 2.13).
   - Existence and infimum characterization of the hard-core entropy constant $\kappa_d = \lim_{n \to \infty} a_d(n)^{1/n^d}$, finite-volume envelopes and logarithmic rate $|\frac{1}{n^d}\log a_d(n) - \log \kappa_d| \le \frac{d \log 2}{n}$, parity bounds $\sqrt{2} \le \kappa_d \le \sqrt{3}$, dimensional monotonicity $\kappa_{d+1} \le \kappa_d$, Kahn–Zhao decay $\kappa_d - \sqrt{2} < \frac{\sqrt{2}(e - 1)\log 2}{4d}$ giving $\kappa_d \to \sqrt{2}$, symmetric Perron–Frobenius spectral asymptotics for $\lambda_d(n)$ and $\eta_d(n)$, and the odd-exponent trace witness $a_2(3) = 34 < \lambda_2(3)^3$ (Theorem 2.6, Lemma 2.8, Theorem 2.10, Proposition 2.15, and Proposition 4.7).

2. **Gauss–Dold Congruences, Formal Zeta Series, and Tame Primes (`PrimePowerCongruence.lean`, `ZetaAnalytic.lean`, `TamePrimes.lean`)**:
   - Modular pullbacks, subgroup index divisibility, and prime-power congruences $\nu_p(a_d(p^k) - a_d(p^{k-1})) \ge k$ and $a_d(p^k) \equiv 1 \pmod p$ (Lemma 3.1, Lemma 3.3, Theorem 3.4, Corollary 3.5, and Corollary 3.6).
   - Modified Dold integrality $n \mid \sum_{r \mid n} \mu(n/r)\,\widehat{a}_d(r)$, general finite $G_k$-set and $\mathbb{Z}^d$-subshift Dold congruences (Section 3, general finite-action remark), integer-coefficient formal zeta series $\widehat{\zeta}_d(x) \in \mathbb{Z}[[x]]$, zero Archimedean convergence radius and irrationality of $\zeta_d(x)$ for $d \ge 2$, and the $d = 1$ identity $\zeta_1(x) = e^x / (1 - x - x^2)$ with positive radius (Lemma 3.9, Proposition 3.11, Corollary 3.14, and Proposition 3.15).
   - Tameness criteria (Definition 3.17 and Proposition 3.19), Wall–Sun–Sun specialization at $d = 1$ (Section 3, Wall–Sun–Sun remark), hyperplane reduction to circulants (Proposition 3.21 and Lemma 3.23), tameness of $2$ and $3$ for all $d$ (Corollary 3.24), mod-$25$ criterion for $p = 5$ (Proposition 3.25), and $d = 2$ four-step circulant formulas (Proposition 3.26).

3. **$p$-adic Companions, Weil-Height Approximation, and Local Comparison (`PadicCompanion.lean`, `Approximation.lean`, `LocalComparison.lean`)**:
   - $p$-adic limits $\kappa_d^{(p)} = \lim_{k \to \infty} a_d(p^k) \in 1 + p\mathbb{Z}_p$ with $\nu_p(\kappa_d^{(p)} - 1) = \nu_p(a_d(p) - 1)$ for $p \in \mathrm{Tame}_d$, $d = 1$ Teichmüller algebraicity, $p$-adic root obstructions in $\mathbb{Z}_p$, and Arnold–Zarelua matrix trace limits $\beta_d^{(p)}(k)$ and $\beta(\widehat{M}_d(n))$ (Proposition 4.1, `d = 1` example, Proposition 4.4, Proposition 4.5, and Proposition 4.8).
   - Liouville height inequality, Mahler measure and Weil height $h(\gamma_n) = \log \gamma_n$ of $\gamma_n = a_d(n)^{1/n^d}$, Northcott unboundedness, quantitative Archimedean gap and degree-growth bounds, and transcendence criteria (Lemma 4.12, Lemma 4.13, and Theorem 4.15).
   - Local-field valuation growth $v_L(u^{p^m} - 1) = C + m e$, Teichmüller convergence at residue-degree-$1$ primes, three-way $\mathfrak{p}$-adic valuation trichotomy, pinned valuation $v_{\mathfrak{p}}(\kappa_d^{(p)} - 1) = e_{\mathfrak{p}} r_p$, and non-accumulation of $\{\kappa_d^{p^{kd}}\}_{k \ge 1}$ at $\kappa_d^{(p)}$ (Lemma 4.18, Proposition 4.20, Lemma 4.21, Proposition 4.22, and Theorem 4.23).

4. **Exceptional Coincidence Set $E_d$, Local Rigidity, and Special Algebraic Families (`ExceptionalSet.lean`, `LocalRigidity.lean`, `Summary.lean`)**:
   - Non-integrality $1 \notin E_d$, common-divisor rigidity $\gcd(E_d) > 1$, pairwise non-coprimality, finiteness of $\{k \ge 1 : p^k \in E_d\}$ for $p \in \mathrm{Tame}_d$, exact radical degree $[\mathbb{Q}(A^{1/p^r}) : \mathbb{Q}] = p^{r-s}$, maximal degrees $[\mathbb{Q}(\gamma_{2^k}) : \mathbb{Q}] = 2^{kd}$ and $[\mathbb{Q}(\gamma_{3^k}) : \mathbb{Q}] = 3^{kd}$, and prime-power degree forcing (Section 5, exceptional set definition, $1 \notin E_d$ lemma, Proposition 5.3, Corollary 5.4, Proposition 5.5, Lemma 5.6, Corollary 5.7, Corollary 5.8, and Theorem 5.9).
   - $\mathfrak{p}$-integrality and residue congruence $\kappa_d \equiv 1 \pmod{\mathfrak{p}}$ above $p^k \in E_d$, norm and conjugate bounds $p \le |N_{K/\mathbb{Q}}(\kappa_d - 1)|$, modulo-$p$ minimal polynomial congruence $f(X) \equiv (X - 1)^D \pmod p$ and Kummer–Dedekind total ramification, emptiness $E_d = \emptyset$ and $d = 1$ rigidity for quadratic algebraic-integer units, and prime-power obstructions for quadratic Pisot and Salem numbers (Theorem 5.11, Corollary 5.13, Corollary 5.14, Corollary 5.15, Proposition 5.17, and Proposition 5.21).
   - Synthesis of the main algebraicity obstructions and concrete intended-domain witnesses in `Summary.lean`.

Minor statement discrepancies noted during formalization (each paired with a compiling counterexample on genuine carriers) are documented in `## Formalization Notes`.
