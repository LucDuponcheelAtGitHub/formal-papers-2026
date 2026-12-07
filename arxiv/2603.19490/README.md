# Communication Complexity of Disjointness under Product Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Zach Hunter, Aleksa Milojević, Benny Sudakov, and Istvan Tomon, *Communication Complexity of Disjointness under Product Distributions* (`arXiv:2603.19490v1`).

## Formalization Notes

The notes below record statement discrepancies identified during the formalization of Zach Hunter, Aleksa Milojević, Benny Sudakov, and Istvan Tomon, *Communication Complexity of Disjointness under Product Distributions* (`arXiv:2603.19490v1`), from `main.tex`.

### 1. Intermediate Tail Bound in the Proof of Lemma 3 (`main.tex`, Section 2, Line 197 vs Line 205)

- **Source location**: `main.tex` (`arXiv:2603.19490v1`), Section 2, proof of Lemma 3, line 197 compared with lines 204–205.
- **Note**: At line 197, the proof previews the intermediate claim
  $$\mathbb{P}\big[\mu_B(\mathcal{B}) \ge \varepsilon^\ell / 2\big] > 2^{-n},$$
  whereas the Markov/expectation calculation in lines 204–205 actually establishes the weaker lower bound
  $$\mathbb{P}\big[\mu_B(\mathcal{B}) \ge \varepsilon^\ell / 2\big] > \frac{\varepsilon^\ell}{2} \ge 2^{-n-1}.$$
  Because $\mathbb{P}[\mu_A(\mathcal{A}) \ge 2^{-3n/\ell}] \ge 1 - 2^{-2n}$ (line 195) and $(1 - 2^{-2n}) + 2^{-n-1} > 1$ for every $n \ge 2$ (and $\varepsilon \in (2^{-n}, 1/2)$ implies $n \ge 2$), the bound $> 2^{-n-1}$ proved at line 205 already suffices for the union-bound conclusion at line 207, so Lemma 3 itself holds as stated.
- **Formalized counterexample**: `Papers.arxiv_2603_19490.exists_counterexample_prob_measB_gt_two_pow_neg_n` in `Papers/arxiv_2603_19490/DisjointRectangle.lean` constructs an explicit product instance on $n = 2$ with $\varepsilon = 7/20 \in (2^{-2}, 1/2)$ (so $\ell = \lfloor \sqrt{2 / \log_2(20/7)} \rfloor = 1$), $\mu_A = \frac{6}{25}\delta_{\varnothing} + \frac{19}{25}\delta_{\{0\}}$, and $\mu_B = \frac{3}{20}\delta_{\{1\}} + \frac{17}{20}\delta_{\{0,1\}}$. This instance satisfies all hypotheses of Lemma 3 ($\mathbb{P}_{A \sim \mu_A, B \sim \mu_B}[A \cap B = \varnothing] = \frac{177}{500} \ge \frac{7}{20}$), while
  $$\mathbb{P}\big[\mu_B(\mathcal{B}) \ge \varepsilon^\ell / 2\big] = \frac{6}{25} \le \frac{1}{4} = 2^{-2}.$$
- **Formalized statement**: `Papers.arxiv_2603_19490.prob_measB_ge_gt_two_pow_neg_succ` in `Papers/arxiv_2603_19490/DisjointRectangle.lean` proves the sharp intermediate bound
  $$\mathbb{P}\big[\mu_B(\mathcal{B}) \ge \varepsilon^\ell / 2\big] > 2^{-(n+1)},$$
  which is used directly in the proofs of `exists_disjoint_rectangle_measure_ge` and `exists_disjoint_rectangle_large_measure`.

## Source & Attribution

- **Title**: *Communication Complexity of Disjointness under Product Distributions*
- **Author(s)**: Zach Hunter, Aleksa Milojević, Benny Sudakov, Istvan Tomon
- **Copyright**: Copyright © 2026 Zach Hunter, Aleksa Milojević, Benny Sudakov, Istvan Tomon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19490 (`arXiv:2603.19490v1`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, and theorems in `main.tex` (`arXiv:2603.19490v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`s):

1. **Large monochromatic disjoint rectangles under product distributions** (`DisjointRectangle.lean`):
   For any independent distributions $\mu_A, \mu_B$ on $2^{[n]}$ and $\varepsilon \in (2^{-n}, 1/2)$ with $\mathbb{P}_{A \sim \mu_A, B \sim \mu_B}[A \cap B = \varnothing] \ge \varepsilon$, there exist cross-disjoint subfamilies $\mathcal{A}, \mathcal{B} \subseteq 2^{[n]}$ with $\mu_A(\mathcal{A}), \mu_B(\mathcal{B}) \ge 2^{-C\sqrt{n\log_2(1/\varepsilon)}}$ (proved with explicit constant $C = 6$).
2. **Nisan–Wigderson subprotocol and strong distributional complexity** (`Subprotocol.lean`, `ProductDistributional.lean`):
   Iterating the single-round Nisan–Wigderson rectangle-extraction and Kushilevitz–Nisan protocol-tree rebalancing reduction halves the active ground set until $|X| \le 4\log_2(1/\varepsilon)$, yielding $SD_\varepsilon(\mathsf{DISJ}_n) \le 908\sqrt{n\log_2(1/\varepsilon)}$ for all $n \in \mathbb{N}$ and $\varepsilon \in (0, 1/2)$.
3. **Distributional complexity under bounded mutual information** (`MutualInfo.lean`):
   Combining the Classical Substate theorem of Jain, Radhakrishnan, and Sen (2002) with the product-distribution protocol at $\varepsilon' = \varepsilon \cdot 2^{-(8(k+1)/\varepsilon + 1)}$ establishes $D^\mu_\varepsilon(\mathsf{DISJ}_n) \le 3632\sqrt{n(k+1)/\varepsilon}$ for every joint distribution $\mu$ on $2^{[n]} \times 2^{[n]}$ with $I(A : B)_\mu \le k$ and $\varepsilon \in (0, 1/2)$.

## Section-to-Module Mapping

| Source Location (`main.tex`, `arXiv:2603.19490v1`) | Mathematical Statement | Lean Module & Declaration(s) |
|:--- |:--- |:--- |
| Section 1, Theorem 1 (`\label{thm:main_MI}`, lines 165–168) | $D^\mu_\varepsilon(\mathsf{DISJ}_n) \le O\big(\sqrt{n(k+1)/\varepsilon}\big)$ when $I(A : B)_\mu \le k$ | `Papers/arxiv_2603_19490/MutualInfo.lean`: `distCommComplexity_disjFn_le_of_mutualInfoBits_le` |
| Section 1, Theorem 2 (`\label{thm:main_product}`, lines 175–178) | $SD_\varepsilon(\mathsf{DISJ}_n) \le O\big(\sqrt{n\log_2(1/\varepsilon)}\big)$ for $\varepsilon \in (0, 1/2)$ | `Papers/arxiv_2603_19490/ProductDistributional.lean`: `strongDistCommComplexity_disjFn_le` |
| Section 2, Lemma 3 (`\label{sec:disjoint}`, lines 187–213) | Cross-disjoint subfamilies $\mathcal{A}, \mathcal{B} \subseteq 2^{[n]}$ with $\mu_A(\mathcal{A}), \mu_B(\mathcal{B}) \ge 2^{-O(\sqrt{n\log_2(1/\varepsilon)})}$ | `Papers/arxiv_2603_19490/DisjointRectangle.lean`: `exists_disjoint_rectangle_measure_ge`, `exists_disjoint_rectangle_large_measure` |
| Section 3 (`\label{sec:reduction}`, lines 215–244) | Terminal protocol on small ground sets, single-round NW subprotocol (`O(\sqrt{|X|\log_2(1/\varepsilon)})` bits, halving $|X|$), and multi-round protocol assembly | `Papers/arxiv_2603_19490/Subprotocol.lean`: `termDisjTree`, `SubState`, `exists_nw_subprotocol`; `Papers/arxiv_2603_19490/ProductDistributional.lean`: `exists_product_disj_commTree` |
| Section 4, Theorem 4 (`\label{sec:mutual}`, lines 246–265) | Total variation $\max_S |\mu(S) - \nu(S)|$, Substate theorem ($\|\mu - \nu\|_{\mathrm{TV}} \le \varepsilon$, $I_\infty(\nu) \le 4(k+1)/\varepsilon$), and reduction to Theorem 2 | `Papers/arxiv_2603_19490/MutualInfo.lean`: `pmfTVDist_eq_sup'_abs_sum_sub`, `substate_theorem`, `distCommComplexity_disjFn_le_of_mutualInfoBits_le` |

## Non-Vacuity Witnesses

`Papers/arxiv_2603_19490/MutualInfo.lean` provides two concrete $n = 3$ witnesses on `Finset (Fin 3)` verifying joint satisfiability of all theorem hypotheses on non-degenerate distributions:

- `exists_disj_product_nonvacuous_witness`: the uniform distribution $\mu_3$ on $2^{[3]}$ with $\varepsilon = 27/64 \in (2^{-3}, 1/2)$ and $k = 0$ achieves disjointness probability $27/64$ and $I(A : B)_{\mu_3 \otimes \mu_3} = 0$, simultaneously inhabiting Lemma 3, Theorem 2, and Theorem 1.
- `exists_disj_correlated_nonvacuous_witness`: the diagonal coupling $\mu$ on $2^{[3]} \times 2^{[3]}$ achieves $I(A : B)_\mu = 3 > 0$, inhabiting Theorem 1 at $\varepsilon = 1/4$ and $k = 3$ outside the independent product-distribution regime.
