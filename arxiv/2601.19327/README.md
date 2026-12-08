# `arxiv-2601.19327` — A Generalization of Boppana's Entropy Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> Boon Suan Ho, *A generalization of Boppana's entropy inequality*, `arXiv:2601.19327` (`entropy.tex`).

## Formalization Notes

Source: Boon Suan Ho, *A generalization of Boppana's entropy inequality*, `arXiv:2601.19327` (`entropy.tex`).

None.

## Source & Attribution

- **Title**: *A generalization of Boppana's entropy inequality*
- **Author(s)**: Boon Suan Ho
- **Copyright**: Copyright © 2026 Boon Suan Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19327 (`arXiv:2601.19327v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical statements in `entropy.tex` (compiled lines 32–270, submitted `2026-01-27`): Proposition 1, Theorem 1, Corollary 1 (Yuster's Conjecture 1.5), and Lemmas 1–5, together with the multivariable Boppana–Yuster product-entropy inequality used to prove Corollary 1 and non-degenerate finite-family witnesses. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, external theorem axioms, or unproven conjectures.

Notes on scope and generality:
- Lemma 3 (`le_and_eq_iff_of_deriv_eq_iff`) strictly generalizes the source lemma by omitting the unused assumptions `M > 0` and differentiability of `f` on `(0, 1)`.
- Lemma 4 (`strictAntiOn_uFun`) proves strict decreasing monotonicity on `(0, 1/2]` (matching Section 2 and the proof of Lemma 4).
- Lemma 5 (`eq_one_div_one_add_alphaParam_of_rpow_eq`) makes the standing nonnegativity domain `0 ≤ x` explicit.
- Corollary 1 is formalized in full generality across `0 ≤ ε < 1/2` and nonempty `ℱ ≠ {∅}` both with the unbranched literal formula (`approxKUnionClosed_freq_ge_unbranched` on `Fin n` and `approxKUnionClosed_freq_ge_of_type` on any finite ground type `α` with `[DecidableEq α]`) and via `yusterDelta` (`approxKUnionClosed_freq_ge`), as well as `approxKUnionClosed_freq_ge_of_pos_of_two_le_card`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2601_19327.lean`](Papers/arxiv_2601_19327/) | Paper entrypoint module re-exporting both modules. |
| [`BoppanaInequality.lean`](Papers/arxiv_2601_19327/BoppanaInequality.lean) | Parameter `alphaParam`, ratio function `qFun`, auxiliary function `uFun`, Lemmas 1–5, Theorem 1, Proposition 1, and multivariable Boppana–Yuster inequality. |
| [`ApproxUnionClosed.lean`](Papers/arxiv_2601_19327/ApproxUnionClosed.lean) | `IsApproxKUnionClosed`, `yusterDelta`, Shannon/conditional-entropy derivation of Corollary 1, unbranched and arbitrary-ground-type formulations, and non-degenerate intended-domain witnesses. |

## Source Correspondence Table

| Source item (`entropy.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Sec. 1, Prop. 1 (`lines 61–66`) | `boppana_ineq`, `boppana_eq_iff` | Classical Boppana inequality ($k = 2$) with equality characterization. |
| Sec. 1 & 2, Thm. 1 (`lines 69–73, 100–158`) | `existsUnique_alphaParam`, `alphaParam`, `generalizedBoppana_ineq`, `generalizedBoppana_eq_iff` | Generalized inequality for real $k > 1$ and equality characterization. |
| Sec. 1, Cor. 1 (`lines 81–93`) | `IsApproxKUnionClosed`, `yusterDelta`, `approxKUnionClosed_freq_ge_unbranched`, `approxKUnionClosed_freq_ge_of_type`, `approxKUnionClosed_freq_ge`, `approxKUnionClosed_freq_ge_of_pos_of_two_le_card` | Element frequency lower bound for $(1 - \epsilon)$-approximate $k$-union-closed families. |
| Sec. 3, Lemma 1 (, `lines 161–173`) | `qFun`, `tendsto_qFun_nhdsGT_zero`, `tendsto_qFun_nhdsLT_one`, `continuousOn_qFun_Icc` | Boundary limits $q(0^+) = q(1^-) = 1/k$ and continuity on $[0, 1]$. |
| Sec. 3, Lemma 2 (, `lines 175–186`) | `one_div_lt_alphaParam` | Strict lower bound $1/k < \alpha_k$. |
| Sec. 3, Lemma 3 (, `lines 188–196`) | `le_and_eq_iff_of_deriv_eq_iff` | Generalizes source by omitting unused $M > 0$ and differentiability hypotheses. |
| Sec. 3, Lemma 4 (, `lines 198–214`) | `uFun`, `strictAntiOn_uFun` | Strict antitonicity of $U(x) = \log(x)\log(1 - x)/h(x)$ on $(0, 1/2]$. |
| Sec. 3, Lemma 5 (, `lines 217–226`) | `eq_one_div_one_add_alphaParam_of_rpow_eq` | Unique solution to $x^k = 1 - x$ on $[0, \infty)$. |
| Sec. 1 (for Cor. 1) | `alphaParam_mul_binEntropy_prod_ge` | Multivariable Boppana–Yuster inequality via concavity of $t \mapsto e^t h(e^{-t})$. |

## Related formalizations

- **entropy-inequality (Lean 4 formalization by Boon Suan Ho)** ([https://github.com/boonsuan/entropy-inequality](https://github.com/boonsuan/entropy-inequality)) — Author's original Lean 4 formalization accompanying arXiv:2601.19327 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
