# Geometric Classification of Biased Quantum Capacity via Harmonic Translation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eliseo Sarmiento Rosales, Egor Maximenko, Dionisio Manuel Tun Molina, Juan
Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, and Rodrigo Leon Morales, *"Geometric
Classification of Biased Quantum Capacity via Harmonic Translation"*, `arXiv:2603.22336v1`, under
standard Lean axioms.

## Formalization Notes

Eliseo Sarmiento Rosales, Egor Maximenko, Dionisio Manuel Tun Molina, Juan Carlos Jimenez
Cervantes, Jose Alberto Guzman Vega, and Rodrigo Leon Morales, *"Geometric Classification of Biased
Quantum Capacity via Harmonic Translation"*, `arXiv:2603.22336v1` (`main_quantum.tex`).

Every item below records a mathematical discrepancy in `arXiv:2603.22336v1`, its exact compiled
location, a compiling Lean 4 counterexample on genuine carriers in
`Papers/arxiv_2603_22336/Errata.lean`, and the sharp amended statement proved in this
formalization.

---

### 1. Section 2.2, Equation (5) (label `eq:conjugation`, `main_quantum.tex:332–338`) — QFT conjugation sign / adjoint order

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:332–338`)**: Following Lemma 2.2
  ($Z^\omega |s\rangle_F = |s + \omega\rangle_F$), Equation (5) states
  $$\mathcal{F}_V Z^\omega \mathcal{F}_V^\dagger = T^\omega, \qquad T^\omega |s\rangle = |s + \omega\rangle.$$
- **Note**: Under Section 2.1's definition $\mathcal{F}_V |x\rangle = |x\rangle_F$
  (`main_quantum.tex:257–271`), Lemma 2.2 reads
  $Z^\omega \mathcal{F}_V |s\rangle = \mathcal{F}_V T^\omega |s\rangle$, so
  $\mathcal{F}_V^\dagger Z^\omega \mathcal{F}_V = T^\omega$. In contrast, forward conjugation gives
  $\mathcal{F}_V Z^\omega \mathcal{F}_V^\dagger = T^{-\omega}$, which differs from $T^\omega$
  whenever $2\omega \neq 0$ (in particular in every odd characteristic).
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_eq_conjugation_counterexample` in
  `Papers/arxiv_2603_22336/Errata.lean` (`F = ZMod 3`, `n = 1`, `ω = ![1]`).
- **Formalized statement**: `Papers.arxiv_2603_22336.qftV_symm_conj_phaseOp`
  ($\mathcal{F}_V^\dagger Z^\omega \mathcal{F}_V = T^\omega$) and
  `Papers.arxiv_2603_22336.qftV_conj_phaseOp`
  ($\mathcal{F}_V Z^\omega \mathcal{F}_V^\dagger = T^{-\omega}$) in
  `Papers/arxiv_2603_22336/Defs.lean`.

---

### 2. Section 4.2, Theorem 4.2 (label `thm:strict_separation`, `main_quantum.tex:721–750`) — Even minimum distance $d$

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:721–731`)**: Quantifies over arbitrary
  $(n, d)$ with $A_q(n, d) > B_q(n, d)$ and concludes the existence of a Fourier-support code
  correcting $t = \lfloor (d - 1) / 2 \rfloor$ phase errors whose logical dimension strictly exceeds
  that of every affine Fourier-support code correcting $t$ phase errors.
- **Note**: As noted in the first sentence of the paper's own proof (`main_quantum.tex:734–735`),
  exact $t$-error phase correction is equivalent to minimum Hamming distance $2t + 1$, not $d$. When
  $d = 2t + 2$ is even, $t = \lfloor (d - 1) / 2 \rfloor$ requires minimum distance $2t + 1 = d - 1$,
  so affine Fourier-support codes correcting $t$ phase errors can reach $B_q(n, d - 1)$ rather than
  $B_q(n, d)$. At $(q, n, d) = (3, 12, 10)$ ($t = 4$, $2t + 1 = 9$), $B_3(12, 10) = 3 < 4 \le A_3(12, 10)$,
  yet $A_3(12, 9) = B_3(12, 9) = 9$, so no Fourier-support code correcting $t = 4$ phase errors
  exceeds the `[12, 2, 9]_3` linear simplex code of size $9$.
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_strict_separation_even_distance_counterexample`
  in `Papers/arxiv_2603_22336/Errata.lean`.
- **Formalized statement**: `Papers.arxiv_2603_22336.strict_dimensional_separation` in
  `Papers/arxiv_2603_22336/NonlinearSeparation.lean` (stated for odd target distance $d = 2t + 1$).

---

### 3. Section 4.3 (`main_quantum.tex:789–799`) & Section 8.5, Theorem 8.7(i) Table (`main_quantum.tex:1959–1963`) — Linear baseline at $(n, t) = (16, 2)$

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:789–799, 1959–1963`)**: For binary
  phase-error correction at $(n, t) = (16, 2)$, Example 2 asserts that while the Nordstrom–Robinson
  code $(16, 256, 6)$ yields a Fourier-support code of logical dimension $K = 256$, "any affine
  support is limited to $128$", and the table in Theorem 8.7(i) lists "Required $d = 6$,
  $B_2(n, d) = 128$, $A_2(n, d) = 256$" for $(n, t) = (16, 2)$.
- **Note**: By Theorem 3.1 (label `thm:distance_equivalence`), $t = 2$ phase-error
  correction requires minimum distance $2t + 1 = 5$ rather than $6$. While $B_2(16, 6) = 128 < 256
  \le A_2(16, 6)$ holds at distance $d = 6$, at the required distance $d = 5$ a shortened binary
  quadratic-residue `[16, 8, 5]_2` linear code has $2^8 = 256$ codewords, giving an affine
  Fourier-support code of logical dimension $256$ that also corrects all $t = 2$ phase errors.
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_sixteen_two_affine_code_256` in
  `Papers/arxiv_2603_22336/Errata.lean`.
- **Amended statements**: `Papers.arxiv_2603_22336.maxLinearCodeCard_zmod2_sixteen_six`
  ($B_2(16, 6) = 128$) and `Papers.arxiv_2603_22336.two_five_six_le_maxHammingCodeCard_two_sixteen_six`
  ($256 \le A_2(16, 6)$) in `Papers/arxiv_2603_22336/NonlinearSeparation.lean`, together with
  `Papers.arxiv_2603_22336.catQubit_logical_capacity` (which records both $d = 2t + 1 = 5$ for
  $t = 2$ and the Nordstrom–Robinson separation at $d = 6$) in
  `Papers/arxiv_2603_22336/CatQubit.lean`.

---

### 4. Section 4.4 (`main_quantum.tex:821–823`) — Zero quadratic form in the Kerdock set $\mathcal{Q}$

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:821–823`)**: States that for even
  $m \ge 2$, $\mathcal{Q}$ is a family of $2^{m-1}$ *nondegenerate* quadratic forms on
  $G = \mathbb{F}_2^m$ whose pairwise sums $Q + Q'$ are nondegenerate for distinct
  $Q, Q' \in \mathcal{Q}$.
- **Note**: In the classical Kerdock set $\mathcal{Q}$ of size $2^{m-1}$, all pairwise
  differences $Q + Q'$ ($Q \neq Q'$) have nondegenerate alternating polarizations, which forces one
  member of $\mathcal{Q}$ to be the zero quadratic form $Q = 0$ (accounting for the Reed–Muller
  coset $\mathrm{RM}(1, m) \subseteq S_K$ of weight $2^{m-1}$). At $m = 2$, the space of alternating
  bilinear forms on $\mathbb{F}_2^2$ is $1$-dimensional, so two quadratic forms $Q_1, Q_2$ cannot
  have $Q_1$, $Q_2$, and $Q_1 + Q_2$ all nondegenerate.
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_kerdock_all_nondegenerate_impossible_m2`
  in `Papers/arxiv_2603_22336/Errata.lean`.
- **Formalized statement**: `Papers.arxiv_2603_22336.kerdockCodeSet`,
  `Papers.arxiv_2603_22336.card_kerdockCodeSet`,
  `Papers.arxiv_2603_22336.hammingMinDist_kerdockCodeSet`, and
  `Papers.arxiv_2603_22336.kerdockEvenCodeSet_params` in `Papers/arxiv_2603_22336/Kerdock.lean`
  (using the standard Kerdock family $\{Q_\alpha : \alpha \in \mathbb{F}_{2^{m-1}}\}$ including
  $Q_0 = 0$, where $Q_\alpha + Q_\beta$ is nondegenerate for all $\alpha \neq \beta$).

---

### 5. Section 6.2, Proof of Theorem 6.3 (label `thm:separated_packing`, `main_quantum.tex:1270–1275`) — Overlapping support translates

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:1270–1275`)**: The proof of Theorem
  6.3 asserts that for any dual-isolated code $\mathcal{C}$ correcting $\mathcal{E}_{X,Z}$, the
  translates $\{S_X + a : a \in \Omega_X\}$ are pairwise disjoint inside $V$ so that
  $|\Omega_X|\,|S_X| \le q^n$ (and identically $|\Omega_Z|\,|S_Z| \le q^n$ in the Fourier domain).
- **Note**: While Theorem 6.3's conclusion ($K \le q^n / |\Omega_X|$ and
  $K \le q^n / |\Omega_Z|$ for nonempty $\Omega_X, \Omega_Z$) is true, the intermediate claim
  $|\Omega_Z|\,|S_Z| \le q^n$ fails even for the unique minimal support $S_Z$ of $\mathcal{C}$:
  Theorem 6.2 (label `thm:dual_isolation`) gives a sufficient condition for error correction, not
  a necessary one. On $V = \mathbb{F}_2^3$, the $2$-dimensional code
  $\mathcal{C} = \mathrm{span}\{|000\rangle, |111\rangle\}$ corrects $\Omega_X = E_1$ ($|\Omega_X| = 4$)
  and $\Omega_Z = \{000, 011\}$ ($|\Omega_Z| = 2$), yet its unique minimal Fourier support is
  $S_Z = \mathbb{F}_2^3$ ($|S_Z| = 8$), so $|\Omega_Z|\,|S_Z| = 16 > 8 = 2^3$.
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_minimal_support_packing_counterexample`
  in `Papers/arxiv_2603_22336/Errata.lean`.
- **Amended proof**: `Papers.arxiv_2603_22336.thm_separated_packing` in
  `Papers/arxiv_2603_22336/DualTradeoffs.lean`, proved unconditionally via Knill–Laflamme
  orthogonality, Bessel's inequality, and finite-field character orthogonality.

---

### 6. Section 6.2, Corollary 6.5 (label `cor:strict_dual_penalty`, `main_quantum.tex:1322–1326, 1342–1349`) — Condition for strict inequality against $1 - \gamma_Z$

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:1322–1326, 1342–1349`)**: After
  correctly deriving $R \le 1 - (\gamma_X + \gamma_Z)/2$, the second sentence and final display of
  the proof claim that whenever $\gamma_X > 0$ and $\gamma_Z > 0$,
  $1 - (\gamma_X + \gamma_Z)/2 < 1 - \gamma_Z$.
- **Note**: Algebraically, $1 - (\gamma_X + \gamma_Z)/2 < 1 - \gamma_Z$ holds if and only if
  $\gamma_X > \gamma_Z$ (whereas $\gamma_X > 0$ unconditionally yields
  $1 - (\gamma_X + \gamma_Z)/2 < 1 - \gamma_Z / 2$). Without Theorem 6.2's support non-collision
  hypothesis, a dual-isolated code with $0 < \gamma_X \le \gamma_Z$ can match $1 - \gamma_Z$ with
  equality: on $\mathbb{F}_2^3$, $\mathcal{C} = \mathrm{span}\{|000\rangle, |111\rangle\}$ ($K = 2$)
  corrects $\Omega_X = \{000, 100\}$ ($|\Omega_X| = 2$) and even-weight
  $\Omega_Z = \{000, 011, 101, 110\}$ ($|\Omega_Z| = 4$) with
  $\frac{1}{3}\log_2 K = \frac{1}{3} = 1 - \frac{1}{3}\log_2 |\Omega_Z|$. Under Theorem 6.2's
  support non-collision hypothesis, Subspace Donoho–Stark (`K q^n \le |S_X|\,|S_Z|`) strengthens the
  coupled bound to $K |\Omega_X|\,|\Omega_Z| \le q^n$, recovering $R \le 1 - \gamma_X - \gamma_Z < 1 - \gamma_Z$
  for all $\gamma_X > 0$.
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_strict_dual_penalty_equal_rate_counterexample`
  in `Papers/arxiv_2603_22336/Errata.lean`.
- **Amended statements**: `Papers.arxiv_2603_22336.cor_strict_dual_penalty`,
  `Papers.arxiv_2603_22336.cor_strict_dual_penalty_of_noncollision`, and
  `Papers.arxiv_2603_22336.cor_strict_dual_penalty_limsup` in
  `Papers/arxiv_2603_22336/DualTradeoffs.lean`.

---

### 7. Section 6.3, Theorem 6.6 (label `thm:rate_tradeoff`, `main_quantum.tex:1376–1403`) — Missing support non-collision hypothesis and factor-of-$1/2$ exponent

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:1376–1403`)**: States that for any
  family of dual-isolated codes correcting $t_X$ bit errors and $t_Z$ phase errors under uniform
  locality ($\delta_X = t_X / n$, $\delta_Z = t_Z / n$), the asymptotic rate satisfies
  $R \le 1 - H_q(\delta_X) - H_q(\delta_Z) + o(1)$, arguing via $|S_X|\,|E_{t_X}| \le q^n$,
  $|S_Z|\,|E_{t_Z}| \le q^n$, and $K^2 \le |S_X|\,|S_Z|$.
- **Note**: First, combining $|S_X|\,|E_{t_X}| \le q^n$ and $|S_Z|\,|E_{t_Z}| \le q^n$ with
  $K^2 \le |S_X|\,|S_Z|$ alone yields $K^2 |E_{t_X}|\,|E_{t_Z}| \le q^{2n}$, i.e.
  $R \le 1 - (H_q(\delta_X) + H_q(\delta_Z))/2 + o(1)$; obtaining $1 - H_q(\delta_X) - H_q(\delta_Z)$
  requires Subspace Donoho–Stark ($K q^n \le |S_X|\,|S_Z|$) together with the Theorem 6.2 support
  non-collision hypotheses $(S_X - S_X) \cap (E_{t_X} - E_{t_X}) \subseteq \{0\}$ and
  $(S_Z - S_Z) \cap (E_{t_Z} - E_{t_Z}) \subseteq \{0\}$. Without support non-collision, degenerate
  dual-isolated codes violate both $|S_Z|\,|E_{t_Z}| \le q^n$ (even for minimal $S_Z$) and
  $R \le 1 - H_q(\delta_X) - H_q(\delta_Z) + o(1)$: over $\mathbb{F}_2$ at
  $\delta_X = \delta_Z = 1/3 \in [0, 1 - 1/2]$, the nontrivial family
  $\mathcal{C}_n = \mathrm{span}\{|0\rangle\}$ ($\dim \mathcal{C}_n = 1$) corrects all
  $\lfloor n/3 \rfloor$-bit and $\lfloor n/3 \rfloor$-phase errors with rate $R = 0$, whereas
  $1 - 2 H_2(1/3) < 0$.
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_rate_tradeoff_without_noncollision_counterexample`
  in `Papers/arxiv_2603_22336/Errata.lean`.
- **Amended statements**: `Papers.arxiv_2603_22336.thm_rate_tradeoff` and
  `Papers.arxiv_2603_22336.thm_rate_tradeoff_limsup` in
  `Papers/arxiv_2603_22336/DualTradeoffs.lean`.

---

### 8. Section 8.4, Remark 8.6 (label `rem:regime_transition`, `main_quantum.tex:1899–1903`) — Positive-dimensional subspaces inside $D_{\mathrm{unif}} = E_2 \setminus \{0\}$

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:1899–1903`)**: States that on $n = 8$
  cat qubits under uniform phase noise with $t = 1$, "$D_{\mathrm{unif}} = E_2 \setminus \{0\}$
  contains no additive subspace of positive dimension, placing the hardware in the dispersive
  regime of Theorem 7.1(i)".
- **Note**: Over $\mathbb{F}_2$, every standard coordinate line $\mathrm{span}\{e_i\}$ has
  its unique nonzero vector $e_i$ of weight $1 \le 2$ inside $E_2 \setminus \{0\}$, and every
  coordinate plane $W = \mathrm{span}\{e_i, e_j\}$ ($i \neq j$) has all three of its nonzero vectors
  $e_i, e_j, e_i + e_j$ of weight $\le 2$ inside $E_2 \setminus \{0\} = D_{\mathrm{unif}}$ (giving
  the Corollary 5.6 upper bound $2^{8 - 2} = 64$, while $K_{\max} = A_2(8, 3) = 20$ still holds by
  Corollary 5.3 / Theorem 3.1).
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_uniform_diff_contains_two_dim_subspace`
  in `Papers/arxiv_2603_22336/Errata.lean`.
- **Formalized statement**: `Papers.arxiv_2603_22336.catQubit_regime_transition` in
  `Papers/arxiv_2603_22336/CatQubit.lean` (comparing the $3$-dimensional subspace
  $W = \mathrm{span}\{e_1, e_2, e_3\} \subseteq D_{\mathrm{corr}} \cup \{0\}$ and bound $2^{8-3} = 32$
  with exact capacities $K_{\max}(E_1) = A_2(8, 3)$ vs. $K_{\max}(\Omega_{\mathrm{corr}}) = 9$).

---

### 9. Section 4.4 (`main_quantum.tex:816, 844–845, 871–874`) — Kerdock set non-affinity and linear separation at $m = 2$

- **Source statement (`arXiv:2603.22336v1`, `main_quantum.tex:816, 844–845, 871–874`)**: Begins
  with "Let $m \ge 2$ be even" and concludes unconditionally that "$S_K$ is a nonlinear binary code
  of length $2^m$ whose cardinality grows quadratically in $2^m$" and "achieves exponentially larger
  logical dimension than any affine construction with comparable phase distance".
- **Note**: While $|S_K| = 2^{2m}$ and $d(S_K) = 2^{m-1} - 2^{m/2 - 1}$ hold for all even
  $m \ge 2$, at the $m = 2$ boundary ($k = 1$, block length $2^2 = 4$) the formulas give
  $|S_K| = 2^4 = 16$ and $d(S_K) = 2^1 - 2^0 = 1$ ($t = 0$). Hence $S_K = \mathbb{F}_2^4$ is the
  entire ambient affine space (an affine/linear code, not nonlinear), and its cardinality equals the
  linear optimum $B_2(4, 1) = 16$ (note $\mathrm{RM}(1, 2)$ has parameters $[4, 3, 2]$ and size
  $8 < 16$ at distance $2 > 1$, whereas the full $[4, 4, 1]_2$ linear code matches $|S_K| = 16$ at
  distance $d = 1$). Strict non-affinity and separation over all affine constructions hold for all
  even $m \ge 4$.
- **Lean counterexample**: `Papers.arxiv_2603_22336.errata_kerdock_m2_affine_counterexample` in
  `Papers/arxiv_2603_22336/Errata.lean`.
- **Amended statements**: `Papers.arxiv_2603_22336.not_isAffineSupport_kerdockCodeSet` (stated
  for $k \ge 2$, i.e. even $m \ge 4$) and `Papers.arxiv_2603_22336.kerdockCodeSet_optimal_t_corrects_phaseErrors`
  (extended to all $k \ge 1$) in `Papers/arxiv_2603_22336/Kerdock.lean`.

## Source & Attribution

- **Title**: *Geometric Classification of Biased Quantum Capacity via Harmonic Translation*
- **Author(s)**: Eliseo Sarmiento Rosales, Egor Maximenko, Dionisio Manuel Tun Molina, Juan Carlos
  Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo Leon Morales
- **Copyright**: Copyright © 2026 Eliseo Sarmiento Rosales, Egor Maximenko, Dionisio Manuel Tun
  Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo Leon Morales (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22336 (`arXiv:2603.22336v1`, submitted 2026-03-21,
  updated 2026-03-25); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations are formalized inside `namespace Papers.arxiv_2603_22336` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external megatheorems. Nine mathematical discrepancies in `arXiv:2603.22336v1` are documented in
[Formalization Notes](#formalization-notes) together with compiling counterexamples on genuine carriers in
`Papers/arxiv_2603_22336/Errata.lean` and sharp amended theorems in the main modules.

Canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` are used throughout:

- Finite-dimensional Hilbert space `EuclideanSpace ℂ (Fin n → F)` over a finite field `F` with
  orthogonal submodule projectors `Submodule.starProjection`, finite-field trace characters via
  `WeylHeisenberg.rootOfUnity` and `Algebra.trace`, and inner-product operators.
- Classical Hamming geometry `hammingDist` / `hammingNorm`, Hamming balls `TauCeti.hammingBall`,
  linear codes `TauCeti.LinearCode`, minimum distance `Set.hammingMinDist`, optimal code sizes
  `TauCeti.maxHammingCodeCard` and `TauCeti.maxLinearCodeCard`, Krawtchouk linear-programming
  bounds `TauCeti.maxHammingCodeCard_le_hammingLPBound`, sphere-packing and Gilbert–Varshamov bounds
  (`TauCeti.hammingBallVolume`, `TauCeti.sphere_packing_bound`, `TauCeti.exists_code_gilbert_bound`),
  $q$-ary entropy `Real.qaryEntropyBase`, and first-order Reed–Muller codes `TauCeti.reedMullerCode`.
- Abelian Cayley graphs `SimpleGraph.addCayley`, strong graph powers `SimpleGraph.strongPow`,
  Lovász theta `SimpleGraph.lovaszTheta`, Shannon zero-error capacity `SimpleGraph.shannonCapacity`,
  and finite abelian discrete Fourier uncertainty `AddChar.dft`.

## Section-to-Module Mapping

| Paper Section (`main_quantum.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| §2.1–2.3, §§3–6 (core definitions) | `Papers/arxiv_2603_22336/Defs.lean` | Trace character `traceChar`, computational/Fourier bases, unitary QFT `qftV` and phase conjugation, `phaseOp`/`bitOp`/`pauliOp`, `fourierSupportCode`, `Detects`/`Corrects` (CPTP Kraus recovery), `IsDualIsolated`, `cayleyNoiseGraph`, `maxPhaseCapacity`, `maxUniformPhaseCapacity`, `IsAffineSupport` |
| §2.3 (Theorem 2.4, label `thm:KL`) | `Papers/arxiv_2603_22336/KnillLaflamme.lean` | Operational Knill–Laflamme equivalence for error detection (`knill_laflamme_detection`) and CPTP Kraus recovery (`knill_laflamme_correction`) |
| §2.2–2.3, §3.1–3.2 | `Papers/arxiv_2603_22336/SpectralCodes.lean` | Spectral translation (`spectral_translation`), exact harmonic non-collision (`thm_main_detection`, `cor_correction_uniform`), Hamming distance equivalence (`corrects_uniform_iff_hammingMinDist`), `K_max(n, t) = A_q(n, 2t + 1)` (`maxUniformPhaseCapacity_eq_maxHammingCodeCard`), sphere-packing/Singleton/GV/Hamming rate transfers, and ML decoding equivalence (`decoding_equivalence`) |
| §4.1–4.3 | `Papers/arxiv_2603_22336/NonlinearSeparation.lean` | Affine Fourier supports (`maxLinearCodeCard_eq_sup_affine`), repaired odd-distance strict separation (`strict_dimensional_separation`), `B_2(8, 3) = 16` (`maxLinearCodeCard_zmod2_eight_three`) vs. Julin `(8, 20, 3)` (`julinCode8`), and `B_2(16, 6) = 128` (`maxLinearCodeCard_zmod2_sixteen_six`) vs. Nordstrom–Robinson `(16, 256, 6)` (`nordstromRobinson16`) |
| §4.4 | `Papers/arxiv_2603_22336/Kerdock.lean` | Kerdock spectral supports over $\mathbb{F}_2^m$ for all even $m \ge 2$: Walsh–Hadamard bent weights, `card_kerdockCodeSet` ($2^{2m}$), `hammingMinDist_kerdockCodeSet` ($2^{m-1} - 2^{m/2 - 1}$), phase correction, non-affinity for even $m \ge 4$ ($m = 2$ boundary in `## Formalization Notes` §9), and comparison with $\mathrm{RM}(1, m)$ (`hammingMinDist_reedMullerCode_zmod_two_one`) |
| §5.1–5.4 | `Papers/arxiv_2603_22336/CayleyCapacity.lean` | Structured phase non-collision (`thm_general_phase_condition`), Cayley independence and capacity identity (`cor_independence_characterization`, `cor_exact_capacity_identity`), coset cliques and subgroup/subspace collapse (`lem_coset_clique`, `thm_algebraic_capacity_bound`, `cor_structural_collapse`), Lovász $\vartheta$ and Shannon capacity bounds (`maxPhaseCapacity_le_shannonCapacity_and_le_lovaszTheta`, `shannonCapacity_cayleyNoiseGraph_eq_sSup`), and binary $O(2^n / n^2)$ scaling |
| §6.1–6.3 | `Papers/arxiv_2603_22336/DualTradeoffs.lean` | Dual-isolation criterion (`thm_dual_isolation`), unconditional separated packing bounds (`thm_separated_packing`), coupled capacity and subspace Donoho–Stark bounds (`thm_coupled_capacity`, `donoho_stark_dual_isolated`), strict dual-domain rate penalties (`cor_strict_dual_penalty`, `cor_strict_dual_penalty_of_noncollision`), and asymptotic $q$-ary entropy rate tradeoffs (`thm_rate_tradeoff`, `thm_rate_tradeoff_limsup`) |
| §7 & Figure 1 | `Papers/arxiv_2603_22336/Classification.lean` | Three-regime geometric classification (`geometric_classification`) and explicit regime II/III overlap witness (`regimes_two_and_three_overlap_witness`) |
| §8.5 (orbit reduction) | `Papers/arxiv_2603_22336/CatQubitOrbits.lean` | Orbit-symmetry and branch-and-clique-cover certificate proving $\alpha(G_{\mathrm{corr}}) \le 9$ at $n = 8$ (`corrDiffMask`, `card_le_nine_of_indep_corrDiffMask`) |
| §8.1–8.5 | `Papers/arxiv_2603_22336/CatQubit.lean` | Cat-qubit uniform Cayley structure (`catQubit_uniform_cayley`, `catQubit_harmonic_capacity`), nonlinear advantage and threshold preservation (`catQubit_nonlinear_separation`, `catQubit_threshold_prob`), correlated $n = 8$ ring noise with $\lvert D_{\mathrm{corr}}\rvert = 96$ and exact $\alpha(G_{\mathrm{corr}}) = 9$ (`catQubit_correlated_eight`, `cayleyNoiseGraph_corr_eight_indepNum`), exact $A_2(8, 3) = 20$ and $A_2(16, 6) = 256$, regime transition (`catQubit_regime_transition`), and logical capacity theorem (`catQubit_logical_capacity`) |
| Formalization notes witnesses | `Papers/arxiv_2603_22336/Errata.lean` | Compiling counterexamples on genuine carriers for all nine items in [Formalization Notes](#formalization-notes) |

## Statement Fidelity Summary

| Source Item (`main_quantum.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_22336`) | Status |
|:--- |:--- |:--- |
| Definition 2.1 (QFT over $V$, `L257–271`, label `eq:QFT_V`) & Eq. (5) (`L332–338`, label `eq:conjugation`) | `traceChar`, `fourierVec`, `qftV`, `qftV_symm_conj_phaseOp`, `qftV_conj_phaseOp` (`Defs.lean`) | Formalized (with Eq. (5) adjoint-order repair; see `## Formalization Notes` §1) |
| Lemma 2.2 (Spectral Translation, `L305–329`, label `lem:spectral_translation`) | `spectral_translation` (`SpectralCodes.lean`) | Formalized |
| Definition 2.3 (Fourier-Support Code, `L362–371`) | `fourierSupportCode`, `fourierSupportCode_finrank` (`Defs.lean`, `SpectralCodes.lean`) | Formalized |
| Theorem 2.4 (Knill–Laflamme, `L381–403`, label `thm:KL`) | `knill_laflamme_detection`, `knill_laflamme_correction` (`KnillLaflamme.lean`) | Formalized |
| Theorem 2.5 (Exact Harmonic Non-Collision, `L415–454`, label `thm:main_detection`) | `thm_main_detection`, `fourierSupportCode_detects_iff` (`SpectralCodes.lean`) | Formalized |
| Corollary 2.6 (Exact Phase Correction, `L456–486`, label `cor:correction`) | `cor_correction_uniform`, `cor_correction_general`, `fourierSupportCode_corrects_iff` (`SpectralCodes.lean`) | Formalized |
| Theorem 3.1 (Distance Equivalence, `L526–541`, label `thm:distance_equivalence`) | `detects_uniform_iff_pairwise_dist`, `detects_uniform_iff_hammingMinDist`, `corrects_uniform_iff_pairwise_dist`, `corrects_uniform_iff_hammingMinDist` (`SpectralCodes.lean`) | Formalized |
| Corollary 3.2 (Exact Uniform Capacity, `L552–575`, label `cor:exact_uniform_capacity`) | `maxUniformPhaseCapacity_eq_maxHammingCodeCard` (`SpectralCodes.lean`) | Formalized |
| Corollary 3.3 (Finite-Length Bounds Transfer, `L582–607`, label `cor:upper_bounds_transfer`) | `uniform_sphere_packing_mul_bound`, `uniform_sphere_packing_bound`, `uniform_singleton_bound` (`SpectralCodes.lean`) | Formalized |
| Corollary 3.4 (Asymptotic Rate Transfer, `L611–632`, label `cor:asymptotic_transfer`) | `uniform_gilbert_varshamov_finite_rate_bound`, `uniform_gilbert_varshamov_rate_bound`, `uniform_hamming_finite_rate_bound`, `uniform_hamming_asymptotic_rate_bound` (`SpectralCodes.lean`) | Formalized |
| Proposition 3.5 (Decoding Equivalence, `L635–648`, label `prop:decoding_equivalence`) | `decoding_equivalence` (`SpectralCodes.lean`) | Formalized |
| Definition 4.1 (Additive / Affine Support, `L670–673`) | `IsAffineSupport`, `TauCeti.maxLinearCodeCard`, `affineSupport_card`, `maxLinearCodeCard_eq_sup_affine` (`Defs.lean`, `NonlinearSeparation.lean`) | Formalized |
| Theorem 4.2 (Strict Dimensional Separation, `L721–750`, label `thm:strict_separation`) | `strict_dimensional_separation` (`NonlinearSeparation.lean`) | Repaired for odd distance $d = 2t + 1$ (`## Formalization Notes` §2) |
| §4.3 Explicit Nonlinear Examples `(8, 20, 3)` & `(16, 256, 6)` (`L760–808`) | `maxLinearCodeCard_zmod2_eight_three`, `julinCode8_corrects_phaseErrorFamily`, `maxLinearCodeCard_zmod2_sixteen_six`, `nordstromRobinson16_corrects_phaseErrorFamily` (`NonlinearSeparation.lean`) | Formalized (with $(16, 2)$ distance-$5$ note; `## Formalization Notes` §3) |
| Theorem 4.3 (Kerdock-Type Spectral Support, §4.4, `L810–875`) | `kerdockCodeSet`, `card_kerdockCodeSet`, `hammingMinDist_kerdockCodeSet`, `kerdockEvenCodeSet_params`, `kerdockCodeSet_optimal_t_corrects_phaseErrors`, `not_isAffineSupport_kerdockCodeSet`, `natCard_reedMullerCode_lt_kerdockCodeSet`, `hammingMinDist_reedMullerCode_zmod_two_one` (`Kerdock.lean`) | Repaired with standard $0 \in \mathcal{Q}$ Kerdock set (`## Formalization Notes` §4); non-affinity for even $m \ge 4$ (`## Formalization Notes` §9) |
| Theorem 5.1 (Generalized Phase Correction, `L899–931`, label `thm:general_phase_condition`) | `thm_general_phase_condition`, `thm_general_phase_condition_nonempty` (`CayleyCapacity.lean`) | Formalized |
| Corollary 5.2 (Independence Characterization, `L956–973`, label `cor:independence_characterization`) | `cor_independence_characterization`, `corrects_phaseErrorFamily_iff_isIndepSet` (`CayleyCapacity.lean`) | Formalized |
| Corollary 5.3 (Exact Capacity Identity, `L975–1000`, label `cor:exact_capacity_identity`) | `cor_exact_capacity_identity` (`CayleyCapacity.lean`) | Formalized |
| Lemma 5.4 (Coset Clique Lemma, `L1015–1031`, label `lem:coset_clique`) | `lem_coset_clique` (`CayleyCapacity.lean`) | Formalized |
| Theorem 5.5 (Algebraic Capacity Bound, `L1033–1053`, label `thm:algebraic_capacity_bound`) | `thm_algebraic_capacity_bound`, `thm_algebraic_capacity_bound_div` (`CayleyCapacity.lean`) | Formalized |
| Corollary 5.6 (Structural Capacity Collapse, `L1055–1080`, label `cor:structural_collapse`) | `cor_structural_collapse`, `maxPhaseCapacity_le_pow_sub_finrank` (`CayleyCapacity.lean`) | Formalized |
| §5.4 Lovász $\vartheta$, Shannon Capacity & Binary $O(2^n / n^2)$ (`L1089–1156`) | `maxPhaseCapacity_le_shannonCapacity_and_le_lovaszTheta`, `shannonCapacity_cayleyNoiseGraph_eq_sSup`, `binary_uniform_asymptotic_scale` (`CayleyCapacity.lean`) | Formalized |
| Definition 6.1 & Theorem 6.2 (Dual Isolation, `L1185–1242`, label `thm:dual_isolation`) | `IsDualIsolated`, `thm_dual_isolation` (`Defs.lean`, `DualTradeoffs.lean`) | Formalized |
| Theorem 6.3 (Separated Packing Bounds, `L1258–1276`, label `thm:separated_packing`) | `thm_separated_packing` (`DualTradeoffs.lean`) | Formalized unconditionally (`## Formalization Notes` §5) |
| Theorem 6.4 (Coupled Capacity Bound, `L1281–1304`, label `thm:coupled_capacity`) | `thm_coupled_capacity`, `donoho_stark_dual_isolated`, `finrank_mul_pow_le_card_mul_card_of_isDualIsolated` (`DualTradeoffs.lean`) | Formalized |
| Corollary 6.5 (Strict Dual-Domain Rate Penalty, `L1306–1350`, label `cor:strict_dual_penalty`) | `cor_strict_dual_penalty`, `cor_strict_dual_penalty_of_noncollision`, `cor_strict_dual_penalty_limsup` (`DualTradeoffs.lean`) | Repaired (`## Formalization Notes` §6) |
| Theorem 6.6 (Dual-Domain Rate Tradeoff, `L1376–1403`, label `thm:rate_tradeoff`) | `thm_rate_tradeoff`, `thm_rate_tradeoff_limsup` (`DualTradeoffs.lean`) | Repaired with support non-collision (`## Formalization Notes` §7) |
| Theorem 7.1 & Figure 1 (Geometric Classification, `L1429–1601`, label `thm:geometric_classification`) | `geometric_classification`, `regimes_two_and_three_overlap_witness` (`Classification.lean`) | Formalized |
| Lemma 8.1 & Remark 8.2 (Uniform Cat-Qubit Cayley Structure, `L1663–1746`, label `lem:catq_cayley`) | `catQubit_uniform_cayley`, `catQubit_harmonic_capacity` (`CatQubit.lean`) | Formalized |
| Lemma 8.3 & Remark 8.4 (Nonlinear Separation & Threshold, `L1754–1802`, label `lem:catq_separation`) | `catQubit_nonlinear_separation`, `catQubit_threshold_prob` (`CatQubit.lean`) | Formalized |
| Lemma 8.5 & Remark 8.6 (Correlated Ring Noise & Collapse, `L1809–1929`, label `lem:catq_correlated`) | `catQubit_correlated_eight`, `cayleyNoiseGraph_corr_eight_indepNum`, `catQubit_regime_transition` (`CatQubit.lean`) | Formalized (with $D_{\mathrm{unif}}$ subspace repair; `## Formalization Notes` §8) |
| Theorem 8.7 (Logical Capacity of Cat-Qubit Arrays, `L1939–2011`, label `thm:catq_logical_capacity`) | `catQubit_logical_capacity`, `maxHammingCodeCard_two_eight_three`, `maxHammingCodeCard_two_sixteen_six` (`CatQubit.lean`) | Formalized (with $(16, 2)$ distance-$5$ repair; `## Formalization Notes` §3) |
