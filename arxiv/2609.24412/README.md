# Formalization of *Asymptotic Behavior of Iterated Sets of Remainders* (`arXiv:2609.24412`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Omkar Baraskar, Prashant Gokhale, Sarvagya Jain, Adam Kieżun, *Asymptotic Behavior of Iterated Sets of Remainders*, `arXiv:2609.24412` (`paper_draft_limit_nonexistence.tex`).

None.

## Source & Attribution

- **Title**: *Asymptotic Behavior of Iterated Sets of Remainders*
- **Author(s)**: Omkar Baraskar, Prashant Gokhale, Sarvagya Jain, Adam Kieżun
- **Copyright**: Copyright © 2026 Omkar Baraskar, Prashant Gokhale, Sarvagya Jain, Adam Kieżun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24412 (`arXiv:2609.24412v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the compiled results in `paper_draft_limit_nonexistence.tex` (`arXiv:2609.24412`), placed in `namespace Papers.arxiv_2609_24412` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or external assumptions.

The paper analyzes the asymptotic densities $s_j(n)/n$ and $t_j(n)/n$ of the $j$-th Pierce-type and Engel-type iterated remainder sets $S_j(n)$ and $T_j(n)$, proving:

1. **Nonconvergence and bounds for Pierce remainder sets** (Theorem 1.2): for every $j \ge 2$, the oscillation gap satisfies $\Delta_j^P \ge (j - 1)/(j + 4)!$, so $\lim_{n \to \infty} s_j(n)/n$ does not exist, and
   $$\frac{1}{(j + 2)!} \le \liminf_{n \to \infty} \frac{s_j(n)}{n} \le \limsup_{n \to \infty} \frac{s_j(n)}{n} \le \exp\left(-\frac{j}{e} + C \log j\right)$$
   for an absolute constant $C$ independent of $j$.
2. **Nonconvergence for $j \ge 2$, bounds, and $j = 1$ convergence for Engel remainder sets** (Theorem 1.4): for every $j \ge 2$, $\Delta_j^E \ge 1/(24 \cdot 3^j)$, so $\lim_{n \to \infty} t_j(n)/n$ does not exist, and
   $$\frac{3}{2^{j+1}} - \frac{1}{2 \cdot 3^j} \le \liminf_{n \to \infty} \frac{t_j(n)}{n} \le \limsup_{n \to \infty} \frac{t_j(n)}{n} \le 2^{-(j-1)/2},$$
   while for $j = 1$, $\lim_{n \to \infty} t_1(n)/n$ exists and equals both the band series and the prime series.
3. **Uniform lower bounds for Pierce and Engel length functions** (Theorem 1.5): for all sufficiently large $n$, $\mathcal{P}(n) \ge K(n) - 1 \ge (1 - o(1)) \log n / \log \log n$ and $\mathcal{E}(n) \ge \lfloor \log(n - 1) / \log 2 \rfloor \ge \log n / \log 2 - 2$.

## Module Structure

- `Papers/arxiv_2609_24412.lean` — Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2609_24412/RemainderSets.lean` — Engel remainder operation `engelMod`, iterated remainder sets `pierceRemainderSet` ($S_j(n)$) and `engelRemainderSet` ($T_j(n)$), cardinalities `pierceCard` ($s_j(n)$) and `engelCard` ($t_j(n)$), half-open and open remainder bands $I_t, I_t^\circ, J_t, J_t^\circ$, disjoint band decompositions, tail bounds, and arithmetic-progression counting bounds.
- `Papers/arxiv_2609_24412/LengthCriteria.lean` — Pierce and Engel trajectories, individual and global length functions `pierceLength` ($\mathcal{P}(n)$) and `engelLength` ($\mathcal{E}(n)$), and Lemmas 1.1 and 1.3.
- `Papers/arxiv_2609_24412/CongruenceCriteria.lean` — Shift coefficients `coeffAInt`, `coeffA`, `pierceCoeff`, `engelCoeff`, tuple moduli `tupleMod`, tuple index sets `pierceData` and `engelData`, Lemmas 3.1–3.7, moduli $M_\sigma(j, t)$, residue unions $U_{j,t}^{(\sigma)}(a)$, local densities $D_{j,t}^{(\sigma)}(a)$, and interval counting estimates.
- `Papers/arxiv_2609_24412/CyclicDilation.lean` — Cyclic dilation unions `dilationUnion`, the Cyclic Dilation Lemma (Lemma 4.1), finite-system Chinese remainder theorem, and inclusion-exclusion density identities.
- `Papers/arxiv_2609_24412/LimInfLimSup.lean` — Extremal densities `pierceAlpha`, `pierceBeta`, `engelAlpha`, `engelBeta`, CRT compatibility indicators, partial moduli and sums, Propositions 2.1–2.4 (including subsequence attainment along $m!$ and $m! + 1$), monotonicity of $\alpha_\sigma(j, t)$ (Lemma 5.10), and summation-by-parts identities.
- `Papers/arxiv_2609_24412/LengthLowerBounds.lean` — Factorial index `pierceFactorialIndex` ($K(n)$) and Theorem 1.5.
- `Papers/arxiv_2609_24412/PierceConvergence.lean` — Lemmas 5.6, 5.7, Proposition 5.1, Lemmas 5.11, 5.12, Proposition 5.4, and Theorem 1.2.
- `Papers/arxiv_2609_24412/EngelThreeBand.lean` — Lemmas 5.8, 5.9, and Proposition 5.2.
- `Papers/arxiv_2609_24412/EngelConvergence.lean` — Propositions 5.3 and 5.5, and Theorem 1.4.

## Paper-to-Lean Correspondence

| Paper Item | Source Label | Lean Declaration (`Papers.arxiv_2609_24412.*`) | Module |
| --- | --- | --- | --- |
| Lemma 1.1 | `lemma: pierce length criterion` | `pierceLength_eq_iff` | `LengthCriteria.lean` |
| Theorem 1.2 | `thm:non-conv-s` | `thm_nonconvergence_pierce` | `PierceConvergence.lean` |
| Lemma 1.3 | `lemma: engel length criterion` | `engelLength_eq_iff` | `LengthCriteria.lean` |
| Theorem 1.4 | `thm:non-conv-t` | `thm_nonconvergence_engel` | `EngelConvergence.lean` |
| Theorem 1.5 | `thm:lower-bounds-length-functions` | `lower_bounds_length_functions` | `LengthLowerBounds.lean` |
| Proposition 2.1 | `propn: liminf expression pierce` | `liminf_pierceCard_div_eq`, `tendsto_pierceCard_factorial_div`, `pierceAlpha_eq_inclusion_exclusion` | `LimInfLimSup.lean` |
| Proposition 2.2 | `propn: limsup expression pierce` | `limsup_pierceCard_div_eq`, `tendsto_pierceCard_factorial_add_one_div`, `pierceBeta_eq_inclusion_exclusion` | `LimInfLimSup.lean` |
| Proposition 2.3 | `propn: liminf expression engel` | `liminf_engelCard_div_eq`, `tendsto_engelCard_factorial_div`, `engelAlpha_eq_inclusion_exclusion` | `LimInfLimSup.lean` |
| Proposition 2.4 | `propn: limsup expression engel` | `limsup_engelCard_div_eq`, `tendsto_engelCard_factorial_add_one_div`, `engelBeta_eq_inclusion_exclusion` | `LimInfLimSup.lean` |
| Lemma 3.1 | `lemma: S1 characterization` | `mem_pierceRemainderSet_one_iff` | `CongruenceCriteria.lean` |
| Lemma 3.2 | `lemma: T1 characterization` | `mem_engelRemainderSet_one_iff` | `CongruenceCriteria.lean` |
| Lemma 3.3 | `lem:backward-congruence-propagation` | `backward_congruence_propagation`, `forward_congruence_propagation` | `CongruenceCriteria.lean` |
| Lemma 3.4 | `lem:congruence-criterion pierce` | `mem_pierceRemainderSet_iff_of_mem_pierceBandOpen`, `mem_pierceRemainderSet_iff_of_mem_pierceBand_ne_endpoint` | `CongruenceCriteria.lean` |
| Lemma 3.5 | `lem:congruence-criterion engel` | `mem_engelRemainderSet_iff_of_mem_engelBandOpen`, `mem_engelRemainderSet_iff_of_mem_engelBand_ne_endpoint` | `CongruenceCriteria.lean` |
| Lemma 3.6 | `lem:interval-count pierce` | `abs_pierceBand_card_div_sub_le`, `isBigO_pierceBand_card_div_sub` | `CongruenceCriteria.lean` |
| Lemma 3.7 | `lem:interval-count engel` | `abs_engelBand_card_div_sub_le`, `isBigO_engelBand_card_div_sub` | `CongruenceCriteria.lean` |
| Lemma 4.1 | `lemma: cyclic dilation` | `cyclic_dilation`, `cyclic_dilation_one` | `CyclicDilation.lean` |
| Proposition 5.1 | `propn: limit non-existence pierce` | `prop_limit_nonexistence_pierce` | `PierceConvergence.lean` |
| Proposition 5.2 | `propn: limit non-existence engel` | `prop_limit_nonexistence_engel` | `EngelThreeBand.lean` |
| Proposition 5.3 | `propn: limit for engel j = 1` | `prop_limit_engel_one`, `tendsto_engelCard_one_div` | `EngelConvergence.lean` |
| Proposition 5.4 | `propn: bounds on limsup and liminf` | `prop_bounds_pierce_liminf_limsup` | `PierceConvergence.lean` |
| Proposition 5.5 | `propn: bounds on engel limsup and liminf` | `prop_bounds_engel_liminf_limsup` | `EngelConvergence.lean` |
| Lemma 5.6 | `lemma: tail stripping` | `pierce_tail_stripping` | `PierceConvergence.lean` |
| Lemma 5.7 | `lemma: CRT incompatibility` | `pierce_crt_incompatibility` | `PierceConvergence.lean` |
| Lemma 5.8 | `lemma: engel tail stripping` | `engel_tail_stripping` | `EngelThreeBand.lean` |
| Lemma 5.9 | `lemma: engel three-band data` | `engelData_three_eq`, `tupleMod_engelBand3Tuple`, `tupleMod_engelBand3Star`, `engelCoeff_engelBand3Tuple_modEq` | `EngelThreeBand.lean` |
| Lemma 5.10 | `lem:monotonicity of alpha` | `pierceAlpha_mono`, `engelAlpha_mono` | `LimInfLimSup.lean` |
| Lemma 5.11 | `lem:improved lower bound for liminf` | `lemma_improved_lower_bound_pierce_liminf` | `PierceConvergence.lean` |
| Lemma 5.12 | (unnamed, L4405) | `limsup_pierceCard_div_le_exp` | `PierceConvergence.lean` |
