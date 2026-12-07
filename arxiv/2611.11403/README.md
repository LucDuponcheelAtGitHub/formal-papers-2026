# A Note on Two Functional Inequalities (`arXiv:2611.11403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Włodzimierz Fechner, *A note on two functional inequalities*
(`arXiv:2611.11403v1`). Every compiled theorem and claim in
[`arXiv:2611.11403`](https://arxiv.org/abs/2611.11403) is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Włodzimierz Fechner, *A note on two functional inequalities*, `arXiv:2611.11403v1`
(`main_arxiv_2.tex`).

None.

## Source & Attribution

- **Title**: *A note on two functional inequalities*
- **Author(s)**: Włodzimierz Fechner
- **Copyright**: Copyright © 2026 Włodzimierz Fechner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11403 (`arXiv:2611.11403v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For functions $f : \mathbb{R} \to \mathbb{R}$, the paper studies the two composite functional
inequalities:

- $(I_+)$: $f(x^2 + y f(z)) \ge x f(x) + z f(y)$ for all $x, y, z \in \mathbb{R}$,
- $(I_-)$: $f(x^2 + y f(z)) \le x f(x) + z f(y)$ for all $x, y, z \in \mathbb{R}$.

The main theorem establishes that $f$ solves at least one of $(I_+)$ or $(I_-)$ if and only if
$f = 0$ identically or $f(x) = x$ for all $x \in \mathbb{R}$.

## Module Map

- `Papers/arxiv-2611.11403.lean` — root export for `Papers.arxiv_2611_11403`.
- `Papers/arxiv-2611.11403/Defs.lean` — `SolvesIneqPlus`, `SolvesIneqMinus`, basic evaluation
  lemmas (`solvesIneqPlus_zero`, `solvesIneqPlus_id`, `solvesIneqMinus_zero`,
  `solvesIneqMinus_id`), vanishing at `0`, and derived two-variable inequalities.
- `Papers/arxiv-2611.11403/PlusCase.lean` — `claim1_plus`, `claim2_plus`, `claim3_plus`,
  `claim4_plus`, and `claim5`.
- `Papers/arxiv-2611.11403/MinusCase.lean` — `claim1_minus`, `claim2_minus`, `claim3_minus`,
  `claim4_minus`, and `claim6`.
- `Papers/arxiv-2611.11403/Theorem.lean` — unified `claim1`–`claim4` and `solvesIneq_iff`.

## Source Correspondence

| Compiled source item (`main_arxiv_2.tex`) | Lean declaration (`Papers.arxiv_2611_11403`) |
|:--- |:--- |
| Inequality $(I_+)$ (`main_arxiv_2.tex:64`, `\label{P}`) | `SolvesIneqPlus` |
| Inequality $(I_-)$ (`main_arxiv_2.tex:67`, `\label{M}`) | `SolvesIneqMinus` |
| `Theorem` (`main_arxiv_2.tex:61-70`, `\label{P,M}`) | `solvesIneq_iff` |
| `Claim 1` (`main_arxiv_2.tex:74-76`) | `claim1` (`claim1_plus`, `claim1_minus`) |
| `Claim 2` (`main_arxiv_2.tex:142-145`) | `claim2` (`claim2_plus`, `claim2_minus`) |
| `Claim 3` (`main_arxiv_2.tex:178-180`) | `claim3` (`claim3_plus`, `claim3_minus`) |
| `Claim 4` (`main_arxiv_2.tex:197-199`) | `claim4` (`claim4_plus`, `claim4_minus`) |
| `Claim 5` (`main_arxiv_2.tex:213-215`) | `claim5` |
| `Claim 6` (`main_arxiv_2.tex:249-251`) | `claim6` |
