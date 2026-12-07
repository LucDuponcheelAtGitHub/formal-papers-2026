# An Infinite Small-Step $\mathbb{Z}^3$-Walk with No Collinear Triple (`arXiv:2609.01766`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Stijn Cambie and Erik Kalviainen, *"An infinite small-step $\mathbb Z^3$-walk with no collinear triple"* (`arXiv:2609.01766`). No external megatheorems or unproven conjecture hypotheses are used, and every definition, equation, and proof step in the source preprint is formalized.

## Source & Attribution

- **Title**: *An infinite small-step $\mathbb Z^3$-walk with no collinear triple*
- **Author(s)**: Stijn Cambie, Erik Kalviainen
- **Copyright**: Copyright © 2026 Stijn Cambie, Erik Kalviainen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01766 (`arXiv:2609.01766v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Answering a question of Gerver and Ramsey (1979) popularized as Erdős Problem 193, Cambie and Kalviainen construct an infinite sequence $P_0, P_1, \dots \in \mathbb{Z}^3$ whose successive steps $P_{n+1} - P_n$ lie in $\{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$, use only sixteen displacement vectors, and have no three collinear terms:

1. **Gaussian-lattice binary-digit walk (`GaussianWalk.lean`)**: For $n \in \mathbb{N}$, let $s_2(n)$ be the number of $1$s in the binary expansion of $n$, put $u_n = i^{s_2(n)} \in \mathbb{Z}[i]$, and define the nearest-neighbor Gaussian walk $z_n = \sum_{0 \le r < n} u_r \in \mathbb{Z}[i]$. Binary expansion gives $u_{2n+\varepsilon} = i^\varepsilon u_n$ and $z_{2n+\varepsilon} = (1 + i) z_n + \varepsilon u_n$ for $\varepsilon \in \{0, 1\}$. Iterated parity reduction establishes the same-state $2$-adic valuation identity $\nu_2(|z_n - z_m|^2) = \nu_2(n - m)$ whenever $0 \le m < n$ and $u_m = u_n$.
2. **Unit-square-corner lift and all-pairs $2$-adic identity (`GaussianWalk.lean`)**: Tagging $\alpha_n = s_2(n) \bmod 4 \in \{0, 1, 2, 3\}$ by the cyclic unit-square corners $c_0 = 0$, $c_1 = i$, $c_2 = -1 + i$, $c_3 = -1$, the lifted coordinates $w_n = 2 z_n + c_{\alpha_n} \in \mathbb{Z}[i]$ and $h_n = 4n + \alpha_n \in \mathbb{Z}$ satisfy $\nu_2(|w_n - w_m|^2) = \nu_2(h_n - h_m)$ unconditionally for all $m < n$. Moreover, every pair $(j, k) \in \{0, 1, 2, 3\}^2$ occurs as $(\alpha_n, \alpha_{n+1})$.
3. **Bounded $16$-step $\mathbb{Z}^3$-walk and non-collinearity (`CollinearFreeWalk.lean`)**: Setting $P_n = (\Re w_n, \Im w_n, h_n) \in \mathbb{Z}^3$ (`Fin 3 → ℤ`), the step $P_{n+1} - P_n$ depends injectively on $(\alpha_n, \alpha_{n+1}) \in \{0, 1, 2, 3\}^2$, so the set of successive displacement vectors $\{P_{n+1} - P_n : n \in \mathbb{N}\}$ has exact cardinality $16$ and sits inside $\{-2, -1, 0, 1, 2\}^2 \times \{1, \dots, 7\}$. If $P_a, P_b, P_c$ were collinear for $a < b < c$, equality of complex slopes $X / A = Y / B = (X + Y) / (A + B)$ for $A = h_b - h_a > 0$, $B = h_c - h_b > 0$, $X = w_b - w_a$, $Y = w_c - w_b$ together with the rational $2$-adic valuation $\nu_2(|w_n - w_m|^2 / (h_n - h_m)^2) = -\nu_2(h_n - h_m)$ would force $\nu_2(A) = \nu_2(B) = \nu_2(A + B)$, contradicting that the sum of two odd integers is even.

## Module Mapping

All declarations live in `namespace Papers.arxiv_2609_01766` and are re-exported by `Papers/arxiv_2609_01766.lean`:

| Source (`erdos193.tex`, `arXiv:2609.01766`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Binary $1$-count $s_2(n)$, Gaussian walk $(u_n, z_n)$, `\label{eq:recurrence}` (lines 38–47) | `Papers/arxiv_2609_01766/GaussianWalk.lean` | `binaryOnes`, `binaryOnes_eq_count_one`, `gaussianI`, `walkUnit`, `gaussianWalk`, `walkUnit_two_mul_add`, `gaussianWalk_two_mul_add` |
| Same-state $2$-adic identity `\label{eq:same-state}` (lines 49–66) | `Papers/arxiv_2609_01766/GaussianWalk.lean` | `odd_natAbs_norm_gaussianWalk_sub`, `multiplicity_two_norm_gaussianWalk_sub`, `padicValInt_two_norm_gaussianWalk_sub` |
| State tags $\alpha_n$, corners $c_k$, lifted walk $(w_n, h_n)$, `\label{eq:points}` & `\label{eq:all-pairs}` (lines 68–93) | `Papers/arxiv_2609_01766/GaussianWalk.lean` | `walkState`, `exists_walkState_succ_eq`, `squareCorner`, `liftedPlanar`, `walkHeight`, `strictMono_walkHeight`, `padicValInt_two_norm_liftedPlanar_sub`, `multiplicity_two_norm_liftedPlanar_sub` |
| Step recurrences `\label{eq:steps}`, step-box bounds & exact $16$-vector range (lines 30–34, 95–106) | `Papers/arxiv_2609_01766/GaussianWalk.lean`, `Papers/arxiv_2609_01766/CollinearFreeWalk.lean` | `liftedPlanar_succ_sub`, `walkHeight_succ_sub`, `walkPoint`, `injective_walkPoint`, `stepBoxFinset`, `statePairStep`, `walkStepFinset`, `card_walkStepFinset`, `walkPoint_succ_sub_mem_stepBoxFinset`, `range_walkPoint_succ_sub`, `ncard_range_walkPoint_succ_sub` |
| Complex-slope $2$-adic non-collinearity & Theorem 1 (lines 27–35, 108–127) | `Papers/arxiv_2609_01766/CollinearFreeWalk.lean` | `padicValRat_two_norm_slope_eq`, `not_padicValInt_two_add_eq`, `not_collinear_walkPoint`, `not_collinear_rat_walkPoint`, `not_collinear_euclidean_walkPoint`, `affineIndependent_walkPoint_triple`, `encard_le_two_of_subset_range_walkPoint_of_collinear`, `walkPoint_no_collinear_triple_and_sixteen_steps`, `exists_infinite_walk_no_collinear_triple`, `exists_infinite_euclidean_walk_no_collinear_triple` |
