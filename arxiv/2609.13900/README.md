# Formalization of `arXiv:2609.13900v1` — *On additive complements in natural numbers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quan-Hui Yang and Lilu Zhao, *On additive complements in natural numbers* (`arXiv:2609.13900v1`, `2026-09-12`), exported via `Papers/arxiv_2609_13900.lean` (`Papers.arxiv_2609_13900`).

## Formalization Notes

No substantive mathematical divergences from the source preprint. To avoid real-valued `Filter.limsup` truncation on unbounded functions, the primary statement `Papers.arxiv_2609_13900.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds` states the upper limit in `EReal` (`[-∞, +∞]`), accompanied by equivalent discrete `ℕ`-variable and boundedness-guarded `ℝ`-valued `Filter.limsup` formulations.

## Source & Attribution

- **Title**: *On additive complements in natural numbers*
- **Author(s)**: Quan-Hui Yang, Lilu Zhao
- **Source**: https://arxiv.org/abs/2609.13900 (`arXiv:2609.13900v1`, `2026-09-12`, `arXiv math.CO (2026)`)
- **Copyright**: Copyright © 2026 Quan-Hui Yang and Lilu Zhao (retained by the original authors under CC BY 4.0)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_13900.lean` and `Papers/arxiv_2609_13900/*.lean`) and accompanying `README.md` files are an AI-generated formalization adapted from the source preprint, translating its definitions, lemmas, equations, and proofs into machine-checked Lean 4 declarations. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, numbered equation, and theorem in Sections 1–4 of the source preprint is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external custom axioms, and zero conditional or open-conjecture hypotheses.

Let $A, B \subseteq \mathbb{N}$ be infinite additive complements, meaning $A$ and $B$ are infinite subsets of $\mathbb{N}$ whose sumset $A + B$ contains all sufficiently large natural numbers, with counting functions $A(x) = \#\{a \in A : a \le x\}$ and $B(x) = \#\{b \in B : b \le x\}$. Theorem 1.1 establishes that if
\[
  \limsup_{x \to +\infty} \frac{A(x) B(x)}{x} < \frac{4}{3},
\]
then
\[
  A(x) B(x) - x \longrightarrow +\infty \qquad (x \to +\infty),
\]
improving the earlier $3 - \sqrt{3}$ bound of Fang and Chen (2014). The proof combines the Sárközy–Szemerédi eventual-uniqueness reduction (`r(n) = 1` for $n \ge n_0$), finiteness of the signed difference-representation excess $K = \sum_{t \in \mathbb{Z}} \max(d(t) - 1, 0)$, a unilateral Cauchy convolution discrepancy estimate around doubling gaps $A \cap (x, 2x] = \varnothing$ yielding the first-moment bound
\[
  \left|\frac{1}{A(x)} \sum_{\substack{a \in A \\ a \le x}} a - \frac{x}{2}\right| \le \frac{A(x) K + n_0 + K + E}{2},
\]
and a dyadic half-interval gap extraction along a sequence attaining $L_0 = \liminf (A(x) B(x) - x)$.

To avoid real-valued `Filter.limsup` truncation on unbounded functions, the primary statement `Papers.arxiv_2609_13900.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds` states the upper limit in `EReal` (`[-∞, +∞]`); equivalent discrete `ℕ`-variable (`Papers.arxiv_2609_13900.tendsto_natCount_mul_sub_atTop_of_limsup_lt_four_thirds`) and boundedness-guarded `ℝ`-valued `Filter.limsup` (`Papers.arxiv_2609_13900.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds_real`) formulations are proved alongside it.

## Source-to-Lean Correspondence

| Source Item | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1 — Sumsets, additive complements, and counting functions $A(x), B(x)$ | `PaperLib/Combinatorics/Additive/AdditiveComplement.lean`, `DyadicGaps.lean` | `Set.IsAdditiveComplement`, `Set.realCount`, `Set.natCount`, `Papers.arxiv_2609_13900.limsup_realCount_mul_div_eq_limsup_natCount`, `Papers.arxiv_2609_13900.tendsto_realCount_mul_sub_atTop_iff_natCount` |
| Sec. 1 — Theorem 1.1, Eq. (1.1), Eq. (1.2) | `MainTheorem.lean` | `Papers.arxiv_2609_13900.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds`, `Papers.arxiv_2609_13900.tendsto_natCount_mul_sub_atTop_of_limsup_lt_four_thirds`, `Papers.arxiv_2609_13900.tendsto_realCount_mul_sub_atTop_of_limsup_lt_four_thirds_real` |
| Sec. 2 — Sum representation count $r(n)$, lower bound $A(x) B(x) \ge x - N_0$, and Eq. (2.1) | `PaperLib/Combinatorics/Additive/AdditiveComplement.lean`, `Preparations.lean` | `Set.sumRepCount`, `Papers.arxiv_2609_13900.sub_le_natCount_mul_natCount_of_forall_ge`, `Set.exists_eventually_sumRepCount_eq_one_and_tight_seq` |
| Sec. 2 — Prefix sum Eq. (2.2), discrete `liminf` sequence Eq. (2.3), upper-tail count $T(x)$, and Eq. (2.4) | `Preparations.lean` | `Set.upperTailCount`, `Papers.arxiv_2609_13900.sum_sumRepCount_eq_add_const`, `Papers.arxiv_2609_13900.natCount_mul_natCount_eq_add_upperTailCount`, `Papers.arxiv_2609_13900.exists_strictMono_excess_eq_liminf_and_upperTailCount` |
| Sec. 2 — Signed difference count $d(t)$, Lemma 2.1 ($K = \sum_{t \in \mathbb{Z}} \max(d(t) - 1, 0) < +\infty$), and defect error $E$ | `Preparations.lean` | `Papers.arxiv_2609_13900.signedDiffRepENat`, `Papers.arxiv_2609_13900.signedDiffRepCount`, `Papers.arxiv_2609_13900.signedDiffRepCount_le_one_of_le_abs`, `Papers.arxiv_2609_13900.signedDiffExcessSum`, `Papers.arxiv_2609_13900.signedDiffExcessSum_eq_sum_Ioo`, `Papers.arxiv_2609_13900.tsum_signedDiffRepENat_sub_one_lt_top_of_eventually_sumRepCount_eq_one`, `Papers.arxiv_2609_13900.tsum_signedDiffRepENat_sub_one_lt_top`, `Papers.arxiv_2609_13900.tsum_max_signedDiffRepCount_sub_one_eq`, `Papers.arxiv_2609_13900.tsum_abs_repDefect_eq_repDefectError` |
| Sec. 3 — Convolution setup, Eq. (3.1), Eq. (3.2), vanishing on $[x + n_0, 2x]$, Eq. (3.3), and Lemma 3.1 | `AsymptoticFormula.lean` | `Papers.arxiv_2609_13900.truncIndicator`, `Papers.arxiv_2609_13900.reflTruncIndicator`, `Papers.arxiv_2609_13900.convDiscrepancy`, `Papers.arxiv_2609_13900.tsum_max_neg_convDiscrepancy_le`, `Papers.arxiv_2609_13900.cauchyConv_truncIndicator_convDiscrepancy_eq`, `Papers.arxiv_2609_13900.cauchyConv_truncIndicator_convDiscrepancy_eq_zero`, `Papers.arxiv_2609_13900.sum_Icc_max_convDiscrepancy_le`, `Papers.arxiv_2609_13900.sum_abs_convDiscrepancy_le`, `Papers.arxiv_2609_13900.abs_natCount_mul_sub_two_mul_finsum_le`, `Papers.arxiv_2609_13900.abs_finsum_div_natCount_sub_half_le` |
| Sec. 4 — Sublinear growth $A(x) = o(x)$, $u_j v_j \le T(x_j)$, Eq. (4.2) dyadic gap alternative, $a_j = \max(A \cap [0, x_j])$, and gap sum $\sum_{n=0}^{2x} r(n) = \sum_{u \in A \cap [0, x]} B(2x - u)$ | `DyadicGaps.lean` | `Papers.arxiv_2609_13900.tendsto_natCount_div_atTop_zero_of_eventually_mul_le`, `Papers.arxiv_2609_13900.mul_natCount_sub_div_two_le_upperTailCount`, `Papers.arxiv_2609_13900.frequently_inter_Ioc_div_two_eq_empty`, `Papers.arxiv_2609_13900.exists_doubling_gap_seq_of_frequently_inter_Ioc_div_two_eq_empty`, `Papers.arxiv_2609_13900.sum_sumRepCount_two_mul_eq_finsum_natCount` |
| Sec. 4 — Proof of Theorem 1.1 (Eq. (4.1) to $2 \le \frac{3}{2}\kappa$) and sharpness/non-vacuity benchmarks | `MainTheorem.lean` | `Papers.arxiv_2609_13900.tendsto_realCount_mul_sub_atTop_of_eventually_le`, `Papers.arxiv_2609_13900.singleton_zero_univ_limsup_eq_one_and_not_tendsto`, `Papers.arxiv_2609_13900.evenBaseFourSet_asymptotic_witness` |

## Module Breakdown

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2609_13900/Preparations.lean` | Section 2: signed integer difference counts, finiteness of $K$, prefix representation sums, discrete `liminf` attainment, and defect error $E$. |
| `Papers/arxiv_2609_13900/AsymptoticFormula.lean` | Section 3: unilateral Cauchy convolution discrepancy estimates and the first-moment asymptotic formula around $x / 2$ (Lemma 3.1). |
| `Papers/arxiv_2609_13900/DyadicGaps.lean` | Sections 1 & 4a: sublinear counting bounds, dyadic empty-half-interval alternative, doubling-gap extraction, gap representation sum, and real/discrete bridges. |
| `Papers/arxiv_2609_13900/MainTheorem.lean` | Sections 1 & 4b: `< 4 / 3` counting-excess divergence theorem in `EReal`, discrete, and guarded `ℝ` forms, plus sharpness and non-vacuity benchmarks. |
| `Papers/arxiv_2609_13900.lean` | Top-level paper umbrella re-exporting all modules. |
