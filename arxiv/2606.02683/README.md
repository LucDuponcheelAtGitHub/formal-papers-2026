# Formalization of `arXiv:2606.02683`: A note on partitions in the image of $\mathrm{pre}_2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on partitions in the image of pre$_2$*
- **Author(s)**: Arnav Garg
- **Copyright**: Copyright © 2026 Arnav Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02683 (`arXiv:2606.02683v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the complete mathematical content of Arnav Garg's preprint
`arXiv:2606.02683` (`arxiv_problem3.tex`, submitted 2026-06-01):
the definition of the Ballantine--Beck--Merca map $\mathrm{pre}_k(\lambda)$ via $k$-fold
products of parts (`Multiset.powersetCard` and `Multiset.esymm` on `Nat.Partition`), the image
finset $\mathrm{Pre}_2(n)$ and count $\mathrm{pre}_2(n)$, the baseline lower bound
$\mathrm{pre}_2(n) \ge 1$ for $n \ge 1$, the five exhaustive construction cases for $n \ge 5$,
the small-value analysis for $n \le 4$, and the full characterization:

- `pre2Count n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 4` (`pre2Count_eq_one_iff`), and
- `5 ≤ n → 2 ≤ pre2Count n` (`two_le_pre2Count`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external axioms and no conditional conjecture hypotheses. The computational verification
remark for $5 \le n \le 10000$ is superseded by the general proof for all $n \ge 5$.

## Module Structure

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [Papers/arxiv_2606_02683.lean](Papers/arxiv_2606_02683/) | Public umbrella re-exporting all modules | Full paper |
| [Defs.lean](Papers/arxiv_2606_02683/Defs.lean) | `prePartition`, `preImage`, `preCount`, `pre2Image`, `pre2Count`, $(n) = \mathrm{pre}_2(n,1)$, $\ge 3$-part reduction, and product formulas for $(a, 1, \dots, 1)$ and $(a, 2, 2)$ | Section 1; Section 2, paragraphs 1--3 |
| [MainTheorem.lean](Papers/arxiv_2606_02683/MainTheorem.lean) | Five exhaustive cases for $n \ge 5$, small-value analysis for $n \le 4$ (including $\mathrm{pre}_2(3) = 2$ and $\mathrm{pre}_2(4) = 1$), and main theorem `\label{thm:main}` | Section 2, Cases 1--5 & $n \le 4$; Section 1, `\label{thm:main}` |
