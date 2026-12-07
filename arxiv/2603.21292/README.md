# Parabolic Distance in $\mathbb{F}_q^2$: A Sharp Exponent and New Results

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Dao Nguyen Van Anh, Steven Senger, Dung The Tran, and Le Anh Vinh, *"Parabolic distance in $\mathbb F_q^2$: a sharp exponent and new results"* (`arXiv:2603.21292`).

## Formalization Notes

The notes below record two compiled-source statement discrepancies encountered while formalizing Dao Nguyen Van Anh, Steven Senger, Dung The Tran, and Le Anh Vinh, *"Parabolic distance in $\mathbb F_q^2$: a sharp exponent and new results"* (`arXiv:2603.21292`, `parabolicDistances.tex`). Routine formalization guards—such as making the standing odd-characteristic assumption $\mathrm{char}(\mathbb F_q) \ne 2$ explicit via `ringChar F ≠ 2` and requiring $E \ne \emptyset$ when dividing by $|E|^2$—are treated as standard mathematical conventions rather than source discrepancies.

---

### 1. Theorem 1(1) (`parabolicDistances.tex` lines 124–129): Asymptotic Magnitude vs. Literal Cardinality Equality

- **Source location (`arXiv:2603.21292`)**: Section 1, Theorem 1(1) (`parabolicDistances.tex` lines 124–129), compared with Section 4, Proposition 7 (`parabolicDistances.tex` lines 310–318).
- **Observation**: In the introductory summary of Theorem 1(1), the cardinality of the prime-field sharpness set $E \subset \mathbb F_p^2$ for arbitrary real $\varepsilon \in (0, 1)$ is displayed with literal equality $|E| = p^{\frac{3}{2} - \varepsilon}$, whereas Proposition 7, from which Theorem 1(1) is deduced in Section 4, states the asymptotic relation $|E| \sim p^{\frac{3}{2} - \varepsilon}$. For general $\varepsilon \in (0, 1)$—for instance $\varepsilon = \frac{1}{4}$, where $p^{\frac{3}{2} - \varepsilon} = p^{\frac{5}{4}}$—the real power $p^{\frac{3}{2} - \varepsilon}$ is irrational for every prime $p$, so no finite subset $E \subset \mathbb F_p^2$ can have integer cardinality literally equal to $p^{\frac{3}{2} - \varepsilon}$.
- **Formalized counterexample**: In `Papers/arxiv_2603_21292/PrimeSharpness.lean` (within `namespace Papers.arxiv_2603_21292`):
  - `not_exists_card_eq_rpow_three_halves_sub_quarter_zmod`: for every prime $p$, no subset `E : Finset (ZMod p × ZMod p)` satisfies `(E.card : ℝ) = (p : ℝ) ^ ((3 : ℝ) / 2 - 1 / 4)`.
  - `exists_odd_prime_gt_not_exists_card_eq_rpow` and `not_forall_eps_eventually_odd_prime_exists_card_eq_rpow`: arbitrarily large odd primes $p$ satisfy all standing assumptions of the paper while admitting no subset of `ZMod p × ZMod p` with literal cardinality $p^{\frac{3}{2} - \frac{1}{4}}$.
- **Amended statement proved**: Following Proposition 7, `tendsto_card_primeThreeHalvesSet`, `tendsto_card_parabolicDistSet_primeThreeHalvesSet_div`, `exists_const_primeThreeHalvesSet`, and `exists_primeCounterexample` in `Papers/arxiv_2603_21292/PrimeSharpness.lean` prove that for every $\varepsilon \in (0, 1)$, the explicit discrete box $E_{p, \varepsilon} \subset \mathbb F_p^2$ satisfies $|E_{p, \varepsilon}| / p^{\frac{3}{2} - \varepsilon} \to 1$ (in particular $\frac{1}{2} p^{\frac{3}{2} - \varepsilon} \le |E_{p, \varepsilon}| \le p^{\frac{3}{2} - \varepsilon}$ for all sufficiently large odd primes $p$) and $|\Delta_P(E_{p, \varepsilon})| = o(p)$ (with $|\Delta_P(E_{p, \varepsilon})| / p^{1 - \frac{\varepsilon}{2}} \to 2$).

---

### 2. Proposition 8 (`parabolicDistances.tex` lines 403–415) and Theorem 1(2) (lines 130–135): Exponent Divisibility on $q = p^{2m}$

- **Source location (`arXiv:2603.21292`)**: Section 4, Proposition 8 (`parabolicDistances.tex` lines 403–424), together with Section 1, Theorem 1(2) (`parabolicDistances.tex` lines 130–135); cf. Section 7, Proposition 17 (`parabolicDistances.tex` lines 1080–1084).
- **Observation**: Proposition 8 states: *"Let $q$ be a sufficiently large odd prime power and let $\varepsilon \in (0, \tfrac{1}{2})$ be a rational number. Then there exists a set $E \subset \mathbb F_q^2$ such that $|E| = q^{\frac{3}{2} - \varepsilon}$ and $|\Delta_P(E)| = o(q)$."* Its proof on lines 414–419 sets $q = p^{2m}$ with subfield $H = \mathbb F_{p^m} \subset \mathbb F_{p^{2m}} = \mathbb F_q$ and chooses $m$ as a positive integer multiple of the denominator of $1 - \varepsilon$ so that $(1 - \varepsilon) \cdot 2m \in \mathbb N$ (note also that line 414 writes *"where $m$ is a rational number"*, though $\mathbb F_{p^m} \subset \mathbb F_{p^{2m}}$ requires $m$ to be a positive integer). Unlike Proposition 17, where the divisibility hypothesis on the prime-power exponent is stated explicitly in the proposition header, Proposition 8 states universal quantification over all sufficiently large odd prime powers $q$. For $\varepsilon = \frac{1}{4} \in (0, \frac{1}{2}) \cap \mathbb Q$ and $q = p^2$ for any odd prime $p$, $q^{\frac{3}{2} - \varepsilon} = p^{\frac{5}{2}}$ is not an integer, so no subset $E \subset \mathbb F_q^2$ can satisfy $|E| = q^{\frac{3}{2} - \varepsilon}$.
- **Formalized counterexample**: In `Papers/arxiv_2603_21292/PrimePowerSharpness.lean` (within `namespace Papers.arxiv_2603_21292`):
  - `not_exists_card_eq_rpow_three_halves_sub_quarter_galoisField_two`: for every prime $p$, no subset `E : Finset (GaloisField p 2 × GaloisField p 2)` satisfies `(E.card : ℝ) = (Fintype.card (GaloisField p 2) : ℝ) ^ ((3 : ℝ) / 2 - ((1 / 4 : ℚ) : ℝ))`.
  - `exists_odd_primePower_gt_not_exists_card_eq_rpow` and `not_forall_eps_eventually_odd_field_exists_card_eq_rpow`: arbitrarily large non-prime odd prime-power fields $\mathbb F_{p^2}$ (`GaloisField p 2` with odd prime $p$) have odd cardinality and characteristic $\ne 2$ yet admit no planar subset of cardinality $q^{\frac{3}{2} - \frac{1}{4}}$.
- **Amended statements proved**: In `Papers/arxiv_2603_21292/PrimePowerSharpness.lean`:
  - `exists_primePowerCounterexample`: proves Proposition 8 under the exact exponent hypothesis used in its proof—for every rational $\varepsilon \in (0, \frac{1}{2})$, every odd prime $p$, every positive integer $m$ such that $(1 - \varepsilon) \cdot 2m \in \mathbb Z$, and every finite field $F$ of cardinality $q = p^{2m}$, there exists $E \subset F^2$ with exact equality $|E| = q^{\frac{3}{2} - \varepsilon}$ and $|\Delta_P(E)| = q^{1 - \varepsilon}$ (hence $|\Delta_P(E)| / q = q^{-\varepsilon}$).
  - `exists_arbitrarily_large_primePowerCounterexample` and `exists_finiteField_primePowerCounterexample`: deduce Theorem 1(2) for arbitrarily large odd prime-power fields $\mathbb F_q$ (in every odd characteristic $p$), achieving exact equality $|E| = q^{\frac{3}{2} - \varepsilon}$ alongside $|\Delta_P(E)| = q^{1 - \varepsilon} \le \delta q$ for any prescribed $\delta > 0$ and size threshold $Q_0$.

## Source & Attribution

- **Title**: *Parabolic distance in $\mathbb F_q^2$: a sharp exponent and new results*
- **Author(s)**: Dao Nguyen Van Anh, Steven Senger, Dung The Tran, Le Anh Vinh
- **Copyright**: Copyright © 2026 Dao Nguyen Van Anh, Steven Senger, Dung The Tran, Le Anh Vinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21292 (`arXiv:2603.21292v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and remarks in `arXiv:2603.21292` (`parabolicDistances.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom assumptions and zero open-conjecture hypotheses. Vinh's point–line incidence bound (Theorem 6) is proved under standard Lean axioms via `PaperLib.Combinatorics.FiniteFieldIncidence.Basic`.

All paper-specific declarations reside inside `namespace Papers.arxiv_2603_21292` and are re-exported by the umbrella module `Papers/arxiv_2603_21292.lean`. Two minor statement discrepancies in Section 1 / Section 4 (asymptotic magnitude $|E| \sim p^{\frac{3}{2} - \varepsilon}$ vs. literal equality in the introductory summary of Theorem 1(1), and the exponent divisibility condition $q = p^{2m}$ with $(1 - \varepsilon) \cdot 2m \in \mathbb Z$ in Proposition 8) are documented with compiling finite-field counterexamples and sharp amended statements in `## Formalization Notes`.

## Mathematical Overview

For a finite field $\mathbb F_q$ of odd characteristic (`ringChar F ≠ 2`) and points $\mathbf x = (x_1, x_2), \mathbf y = (y_1, y_2) \in \mathbb F_q^2$, the **parabolic distance** is
$$\|\mathbf x - \mathbf y\|_P := (x_2 - y_2) + (x_1 - y_1)^2,$$
and the parabolic distance set of $E \subset \mathbb F_q^2$ is $\Delta_P(E) := \{\|\mathbf x - \mathbf y\|_P : \mathbf x, \mathbf y \in E\}$.

1. **Full-distance threshold at $\frac{3}{2}$ and unconditional optimality**: Using the quadratic shear $(x_1, x_2) \mapsto (x_1, x_2 + x_1^2)$ together with Vinh's point–line incidence inequality, every subset $E \subset \mathbb F_q^2$ with $|E| > q^{\frac{3}{2}}$ satisfies $\Delta_P(E) = \mathbb F_q$. Conversely, integer-interval box constructions in $\mathbb F_p^2$ and subfield–subspace product constructions $H \times V \subset \mathbb F_{p^{2m}}^2$ show that the exponent $\frac{3}{2}$ cannot be lowered without structural hypotheses excluding concentration on vertical lines.
2. **Vertical-slice and fiber-energy lower bounds**: Controlling the maximum vertical slice $K_E := \max_{u \in \mathbb F_q} |E \cap (\{u\} \times \mathbb F_q)|$ (or more finely the fiber alignment energy $\mathcal E_{\mathrm{fib}}(E) := \sum_{u, u' \in \mathbb F_q} E_+(E_u, E_{u'})$) via discrete Fourier analysis and Plancherel's identity after parabolic shearing yields
   $$|\Delta_P(E)| \ge \frac{q}{1 + \dfrac{q^2 \mathcal E_{\mathrm{fib}}(E)}{|E|^4}} \ge \frac{q}{1 + \dfrac{q^2 K_E}{|E|^2}}$$
   for every nonempty $E \subset \mathbb F_q^2$, along with a $2 / (2 - \alpha)$ exponent corollary when $K_E \ll |E|^\alpha$ ($0 \le \alpha < 1$) and a bipartite generalization to $\Delta_P(E, F)$.
3. **Sharpness of the vertical-slice threshold**: Modified integer-interval boxes over $\mathbb F_p$ and nested $\mathbb F_p$-subspaces $U \subset \mathbb F_{p^m} \subset V \subset \mathbb F_{p^{km}}$ show that $|E| \asymp q \sqrt{K_E}$ is sharp for achieving $|\Delta_P(E)| \asymp q$.

## Section-to-Module Mapping

| Paper Section (`parabolicDistances.tex`) | Lean Module | Principal Formalized Results |
|:--- |:--- |:--- |
| §1 Introduction (Equations (1)–(2)) | `Papers/arxiv_2603_21292/Basic.lean` | `parabolicDist`, `parabolicDistSet`, `bipartiteParabolicDistSet`, `parabolicDistCount`, `bipartiteParabolicDistCount`, `verticalFiber`, `maxVerticalSlice`, `fiberAlignmentEnergy`, Cauchy–Schwarz moment bounds |
| §2 Preliminaries (Equations (4)–(5), Lemma 4) | `Papers/arxiv_2603_21292/Basic.lean` | `sum_addChar_mul_eq_ite`, `exists_ne_zero_addChar`, `unnormFourier`, `sum_norm_unnormFourier_sq`, `addEnergy_le_card_mul_min`, `addEnergy_le_rpow_three_halves`, `addEnergy_image_add_right` |
| §3 The exponent of $\frac{3}{2}$ (Theorems 5–6) | `Papers/arxiv_2603_21292/Basic.lean` | `abs_pointLineIncidences_sub_le_vinh_rpow`, `parabolicDistCount_eq_pointLineIncidences`, `parabolicDistCount_ge_of_vinh`, `parabolicDistSet_eq_univ_of_rpow_three_halves_lt`, `parabolicDistSet_eq_univ_of_one_lt_const`, `exists_const_parabolicDistSet_eq_univ`, characteristic-`2` counterexample `exists_char_two_counterexample_galoisField` |
| §4 Proof of Theorem 1 (Propositions 7–8) | `Papers/arxiv_2603_21292/PrimeSharpness.lean`, `Papers/arxiv_2603_21292/PrimePowerSharpness.lean` | `card_parabolicDistSet_primeBoxSet`, `primeThreeHalvesSet`, `tendsto_card_primeThreeHalvesSet`, `tendsto_card_parabolicDistSet_primeThreeHalvesSet_div`, `exists_primeCounterexample`, `parabolicDistSet_subfield_sandwich`, `exists_primePowerCounterexample`, `exists_arbitrarily_large_primePowerCounterexample`, `exists_finiteField_primePowerCounterexample` |
| §5 Proof of Theorem 2 (Lemmas 9–10, Proposition 11, Theorem 2, Corollary 3) | `Papers/arxiv_2603_21292/Basic.lean`, `Papers/arxiv_2603_21292/MainTheorem.lean` | `parabolicDist_eq_shear`, `parabolicDistCount_eq_shear`, `maxVerticalSlice_shearLeftSet`, `maxVerticalSlice_shearRightSet`, `sum_parabolicDistCount_sq_le`, `card_parabolicDistSet_ge`, `card_parabolicDistSet_ge_of_ge_const_mul_sqrt`, `exists_const_card_parabolicDistSet_ge`, `card_parabolicDistSet_ge_of_maxVerticalSlice_le_rpow`, `exists_const_card_parabolicDistSet_ge_of_alpha` |
| §6 Extensions (§6.1 Theorem 12, §6.2 Theorem 14) | `Papers/arxiv_2603_21292/Basic.lean`, `Papers/arxiv_2603_21292/MainTheorem.lean` | `fiberAlignmentEnergy_le_maxVerticalSlice_mul_sq`, `sum_bipartiteParabolicDistCount_sq_le_fiberAlignmentEnergy`, `sum_parabolicDistCount_sq_le_fiberAlignmentEnergy`, `card_parabolicDistSet_ge_of_fiberAlignmentEnergy`, `sum_bipartiteParabolicDistCount_sq_le`, `card_bipartiteParabolicDistSet_ge`, `card_bipartiteParabolicDistSet_ge_of_ge_const`, `exists_const_card_bipartiteParabolicDistSet_ge` |
| §7 Sharpness of Theorem 2 (Propositions 16–17) | `Papers/arxiv_2603_21292/PrimeSharpness.lean`, `Papers/arxiv_2603_21292/PrimePowerSharpness.lean` | `primeMainSharpnessSet`, `tendsto_maxVerticalSlice_primeMainSharpnessSet`, `tendsto_card_primeMainSharpnessSet_div_target`, `tendsto_card_parabolicDistSet_primeMainSharpnessSet_div`, `exists_primeMainSharpness`, `exists_primePowerExactSharpness`, `exists_params_and_set_primePowerExactSharpness`, `exists_finiteField_primePowerExactSharpness` |
