# Combinatorial Capacity Bounds for the $q$-ary Deletion Channel

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the definitions, lemmas, propositions, theorems, corollaries, and
benchmark comparisons in Hassan Tavakoli, Thinh Nguyen, and Bella Bose, *"Combinatorial Capacity
Bounds for the $q$-ary Deletion Channel"* (`arXiv:2607.19559v2`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Combinatorial Capacity Bounds for the $q$-ary Deletion Channel*
- **Author(s)**: Hassan Tavakoli, Thinh Nguyen, Bella Bose
- **Copyright**: Copyright © 2026 Hassan Tavakoli, Thinh Nguyen, Bella Bose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19559 (`arXiv:2607.19559v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The $n$-block $q$-ary deletion channel deletes each symbol independently with probability $d \in [0, 1)$
and outputs the surviving scattered subsequence of length $k \in \{0, \dots, n\}$ without position
markers. Building on the general deletion-channel foundations in
`PaperLib.InformationTheory.DeletionChannel.PatternCount` and
`PaperLib.InformationTheory.DeletionChannel.Capacity` (`BoundedWord`, `deletionPatternCount`,
`wordDeletionChannel`, `deletionPerSymbolCapacity`, `deletionAsymptoticCapacity`), this formalization
covers every mathematical definition, identity, bound, example, and analytical benchmark comparison
in Sections 1–5 of `arXiv:2607.19559v2` under standard Lean axioms:

- **Pattern-count factorization and recursion (Section 2)**: establishes
  $W_{n,d}(y \mid x) = N_n(x, y) d^{n - |y|} (1 - d)^{|y|}$, the boundary cases $k = n$ and
  $k = 0$, the complete $n = 2, q = 2$ scalar table, and the uniform $q$-ary recursion
  $N_n(sx', ty') = N_{n-1}(x', ty') + \mathbf{1}_{\{s = t\}} N_{n-1}(x', y')$.
- **Sum identities, uniform output entropy, and capacity sandwich (Section 3)**: proves the
  row-sum identity $\sum_{y \in \Sigma_q^k} N_n(x, y) = \binom{n}{k}$, the column-sum identity
  $\sum_{x \in \Sigma_q^n} N_n(x, y) = q^{n - k}\binom{n}{k}$, conditional uniformity of $Y$ given
  $|Y| = k$ under uniform input, exact uniform output entropy
  $H_2(Y) = n(1 - d)\log_2 q + H_{\mathrm{Bin}}(n, 1 - d)$, the finite-block and asymptotic capacity
  sandwiches $(1 - d)\log_2 q - h_2(d) \le C_{q,n}(d), C_q(d) \le (1 - d)\log_2 q$, and the
  small-$d$ asymptotic lower bound $C_q(d) \ge \log_2 q + d\log_2 d + O(d)$.
- **Entropy correction $\Phi_{k,n}$ and tightened bounds (Section 4)**: formalizes the per-input
  correction $\phi_{k,n}(x)$, logarithmic sum $S_{k,n}$, average correction $\Phi_{k,n}$, and
  binomial-weighted correction $\Delta_n(d)$; proves the exact conditional entropy identity
  $H_2(Y \mid X) = n h_2(d) - \Delta_n(d)$ and exact uniform-input achievable rate
  $\mathrm{LB}^+(q, n, d)$; proves small-$d$ dominance over the Diggavi–Grossglauser bound
  $\mathrm{LB}_2(q, d)$; establishes the super-additivity recurrence and closed-form lower bounds
  $\Phi_{k,n} \ge \frac{2}{q}\frac{k(n-k)}{n(n-1)}$ and $\Delta_n(d) \ge \frac{2d(1-d)}{q}$; and
  certifies $\Delta_n(d) > 0$ via adjacent-symbol repetitions to obtain the tightened capacity
  sandwich.
- **Benchmark comparisons and Table 1 ordering (Section 5)**: formalizes the binary constant-factor
  bounds $0.1185(1 - d)$ and $0.1221(1 - d)$ with their crossover threshold around $d \approx 0.193258$,
  the Kanoria–Montanari curve $\mathrm{KM}(d)$, and proves the analytical capacity sandwich ordering
  $\mathrm{LB}_1 \le \mathrm{LB}_2 \le \mathrm{LB}^+ \le C_{q,n} \le \mathrm{UB}$ (and
  $\mathrm{LB}_1 \le \mathrm{LB}_2 \le \mathrm{KM} \le \mathrm{LB}^+$ for $q = 2$,
  $(n, d) \in (\{3, 5\} \times \{0.05, 0.10, 0.20\}) \cup (\{10\} \times \{0.05, 0.10\})$) across all
  $18$ parameter triples $(q, n, d) \in \{2, 3\} \times \{3, 5, 10\} \times \{0.05, 0.10, 0.20\}$ on
  the exact operational capacity `deletionPerSymbolCapacity`. (Iterative Blahut–Arimoto
  floating-point approximations $C_{(q,n)}$ in Table 1 are numerical experiments and are not
  axiomatized.)

## Module Structure & Source Correspondence

| Module | Paper Section & Labels | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_19559.lean` | Root export (`arXiv:2607.19559v2`) | Re-exports all paper modules under `Papers.arxiv_2607_19559` |
| `Papers/arxiv_2607_19559/Model.lean` | Section 2 | `sigmaWeight`, `binWeight`, `patternCount_factorization`, `patternCount_self`, `patternCount_nil`, `example_n2q2_table`, `patternCount_recursion` |
| `Papers/arxiv_2607_19559/CapacitySandwich.lean` | Section 3 | `rowSum_identity`, `colSum_identity`, `uniformInput_output_cond_length_uniform`, `uniformInput_outputEntropy`, `finiteBlock_capacity_sandwich`, `asymptotic_capacity_sandwich`, `smallDeletion_lower_bound`, `lb1`, `lb2`, `ub` |
| `Papers/arxiv_2607_19559/EntropyCorrection.lean` | Section 4, first half | `perInputCorrection`, `sumEntropyLog`, `avgCorrection`, `deltaCorrection`, `example_phi_n2q2`, `condEntropy_eq_binEntropy_sub_perInputCorrection`, `uniformInput_condEntropy_eq`, `example_equality_n2q2`, `lbPlus`, `exact_uniform_rate`, `exact_uniform_lower_bound`, `uniform_rate_gt_lb2_small` |
| `Papers/arxiv_2607_19559/TighterBound.lean` | Section 4, second half | `sumEntropyLog_rec`, `avgCorrection_rec`, `avgCorrection_closed_form`, `deltaCorrection_ge_two_mul_div`, `deltaCorrection_cert_pos`, `tightened_capacity_sandwich`, `tightened_capacity_sandwich_n2q2` |
| `Papers/arxiv_2607_19559/Numerical.lean` | Section 5 (`\label{sec:numerical}`, Table `tab:compare`) & Section 3 remarks | `drineaMitzenmacherLB`, `rubinsteinConLB`, `kanoriaMontanariKM`, `lb1_le_lbPlus`, `lb1_lt_lbPlus`, `table_compare_ordering`, `table_compare_km_ordering` |
