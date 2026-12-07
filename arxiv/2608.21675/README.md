# Dense ascending waves: A resolution of the Alon–Spencer conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dense ascending waves: A resolution of the Alon-Spencer conjecture*
- **Author(s)**: Yaping Mao
- **Copyright**: Copyright © 2026 Yaping Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21675 (`arXiv:2608.21675v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of `arXiv:2608.21675` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes all definitions, intermediate lemmas, propositions, theorems, and corollaries of the paper:

1. **Ascending Waves and the Alon–Spencer Conjecture (Section 1)**:
   - Strictly increasing integer sequences with nondecreasing consecutive differences (`IsAscendingWave`), wave splicing (`IsAscendingWave.splice`), half-dense subsets of $[n] = \{1, \dots, n\}$ (`HasHalfDensity`), the extremal wave-length function $g(n)$ (`denseWaveNumber`), and the Alon–Spencer conjecture $g(n) = \Theta((\log n)^2)$ (`alonSpencerConjecture`, Conjecture 1.1).
   - The classical Alon–Spencer upper bound $g(n) \le C (\log n)^2$ (`alon_spencer_upper_bound`), proved via geometric-progression subsets avoiding ascending waves of length $k$.
   - The main lower bound $g(n) \ge c (\log n)^2$ (`dense_ascending_wave_lower_bound`, Theorem 1.2) and the resulting resolution of Conjecture 1.1 (`alon_spencer_conjecture_true`).

2. **Right Projection and Phase-Space Shadow Dynamics (Section 2)**:
   - Gap structure of a finite set $A \subseteq \mathbb{Z}$ (`gapLefts`, `gapRight`, `gapInterval`, `gapLength`, `sum_gapLength_eq`), right projection $R(z) = \min \{a \in A : a \ge z\}$ (`rightProj`), and overshoot $\rho(z) = R(z) - z$ (`overshoot`).
   - Projection criterion for ascending waves (`rightProj_isAscendingWave`, Lemma 2.1).
   - The two-dimensional phase-space shadow map $T(u, d) = (u + d, d + 2\rho(u + d))$ (`shadowMap`) from $\mathcal{D}$ onto $\mathcal{X} = (-\infty, \max A] \times \mathbb{R}$, its explicit inverse $T^{-1}$ (`shadowInv`), Borel measurability and two-dimensional Lebesgue measure preservation of $T$ and $T^r$ (`shadowMap_measurePreserving`, `shadowIter_measurePreserving`, `shadowIter_image_volume`), and trajectory rollback (`shadowIter_rollback`, Proposition 2.2).

3. **Short-Gap Square Energy and the Local Square-Energy Theorem (Section 3)**:
   - Short-gap square energy $\mathcal{E}_D^{<}(I) = \sum_{G \cap I \neq \emptyset,\, |G| < D} |G|^2 / D$ (`shortGapEnergy`), local windows $J = [y, y + 20 D L]$ (`localWindow`), and initial phase-space boxes $\mathcal{R}_0 = [y + D/2, y + D] \times [10 D, 11 D]$ (`initialBox`, `initialBox_volume`).
   - Active-hit packing on a single gap (`single_gap_packing`, Lemma 3.1) using disjointness of rolled-back image slices $T^{r-t}(E_t)$ inside $\mathcal{R}_0$.
   - Local square-energy theorem (`exists_local_ascending_wave`, Theorem 3.2): when $J \subseteq (-\infty, \max A]$, $J$ meets no gap of length $\ge D$, and $\mathcal{E}_D^{<}(J) \le \varepsilon D$, phase-space area conservation produces an ascending wave of $L + 2$ elements in $A$ starting at $y$ with controlled step sizes.

4. **Global Scale Selection, Multiscale Splicing, and Asymptotics (Section 4)**:
   - Global step parameter $L = \lfloor c_* \log n \rfloor$, dyadic scales $D_i = 2^i$ for $1 \le i \le N$, main window lengths $w_i = C_{\mathrm{win}} D_i L$, and buffered window lengths $T_i = w_i + D_i$ (`global_parameter_bounds`, Lemma 4.1).
   - Dyadic gap classes $\mathcal{G}_k$, large-gap pressure $B_i$ (`sum_largeGapPressure_le`), global short-gap energy $W_i$ (`sum_globalShortGapEnergy_le`), and double-counting existence of a point $x^* \in A$ admissible at $\ge \frac{1}{32}\log n$ scales (`exists_common_admissible_point`, Proposition 4.2).
   - Geometric scale separation modulo $q = 7$ and inductive local-wave splicing (`multiscale_wave_splicing`, Proposition 4.3), completing Theorem 1.2 (`dense_ascending_wave_lower_bound`) and Corollary 4.4 (`denseWaveNumber_isTheta`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `Papers/arxiv_2608_21675/Waves.lean`, `Papers/arxiv_2608_21675/AlonSpencerUpper.lean`, `Papers/arxiv_2608_21675/GlobalSplicing.lean` | `IsAscendingWave`, `HasHalfDensity`, `denseWaveNumber`, `alonSpencerConjecture`, `alon_spencer_upper_bound`, `dense_ascending_wave_lower_bound`, `alon_spencer_conjecture_true` |
| Section 2 (Projection and phase-space dynamics) | `Papers/arxiv_2608_21675/Dynamics.lean` | `gapLefts`, `gapRight`, `gapInterval`, `gapLength`, `rightProj`, `overshoot`, `rightProj_isAscendingWave`, `shadowMap`, `shadowInv`, `shadowMap_measurePreserving`, `shadowIter_image_volume`, `shadowIter_rollback` |
| Section 3 (Local square-energy theorem) | `Papers/arxiv_2608_21675/LocalEnergy.lean` | `shortGapEnergy`, `localWindow`, `initialBox`, `initialBox_volume`, `single_gap_packing`, `exists_local_ascending_wave` |
| Section 4 (Global scale selection and multiscale splice) | `Papers/arxiv_2608_21675/ScaleSelection.lean`, `Papers/arxiv_2608_21675/GlobalSplicing.lean` | `stepParam`, `numScales`, `workingScale`, `global_parameter_bounds`, `largeGapPressure`, `globalShortGapEnergy`, `IsAdmissibleAtScale`, `exists_common_admissible_point`, `multiscale_wave_splicing`, `denseWaveNumber_isTheta` |
