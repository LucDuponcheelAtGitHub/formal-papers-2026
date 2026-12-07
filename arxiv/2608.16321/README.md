# Supersaturation for Eventown via Generator Switching

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zicheng Han, Xiande Zhang, and Yuhao Zhao**, *"Supersaturation for Eventown via Generator Switching"*, `arXiv:2608.16321v1` (https://arxiv.org/abs/2608.16321).

## Source & Attribution

- **Title**: *Supersaturation for Eventown via Generator Switching*
- **Author(s)**: Zicheng Han, Xiande Zhang, Yuhao Zhao
- **Copyright**: Copyright © 2026 Zicheng Han, Xiande Zhang, Yuhao Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16321 (`arXiv:2608.16321v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and proofs in `arXiv:2608.16321v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems.

- **Open conjecture predicate**: Jason O'Neill's (2023) full-range eventown supersaturation conjecture (`1 ≤ s ≤ 2 ^ ⌊n / 2⌋ - 2 ^ ⌊n / 4⌋`, Conjecture 1.1) is stated as the `Prop` predicate `Finset.ONeillEventownConjecture` (pointwise `Finset.ONeillEventownConjectureAt n s`) in `PaperLib.Combinatorics.SetFamily.Eventown`, and is proved unconditionally throughout the linear-proportion range `(s : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 26` in `Papers.arxiv_2608_16321.oNeillEventownConjectureAt_of_le_div_twentySix` (and for `n ≤ 2` in `Finset.oNeillEventownConjectureAt_of_le_two`).

## Module Map

### Shared Combinatorial & Discrete-Fourier Foundations (`PaperLib/Combinatorics/SetFamily/`)

- `PaperLib/Combinatorics/SetFamily/Eventown.lean`:
  - `Finset.IsEventown`, `Finset.IsOddtown`, and `Finset.oddInterPairs`: eventown and oddtown set families and unordered odd-intersection pair counts $e(\mathcal{F})$, with off-diagonal double counting (`Finset.two_mul_oddInterPairs_eq_card_offDiag`), ground-set embedding invariance (`Finset.oddInterPairs_image_map`), and zero-defect characterization (`Finset.oddInterPairs_eq_zero_iff_isEventown`).
  - `Finset.zmodTwoIndicator` and `Finset.zmodTwoIndicatorEquiv`: modulo-$2$ characteristic vectors and dot-product intersection parity identities.
  - `Finset.IsOddtown.card_le` and `Finset.pairedEventownFamily`: classical oddtown bound and paired-block extremal eventown family of size $2^{\lfloor n/2 \rfloor}$.
  - `Finset.ONeillEventownConjectureAt` and `Finset.ONeillEventownConjecture`: O'Neill's (2023) eventown supersaturation conjecture.
- `PaperLib/Combinatorics/SetFamily/EventownFourier.lean`:
  - `Module.Dual.zmodTwoSign`, `Module.Dual.walshIndicatorCoeff`, and `Module.Dual.sum_sq_walshIndicatorCoeff`: unnormalized integer Walsh–Fourier indicator coefficients and Parseval's identity on finite $\mathbb{F}_2$-vector spaces.
  - `Finset.card_sq_sub_four_mul_oddInterPairs_le` and `Finset.excess_mul_div_four_le_oddInterPairs`: quadratic Walsh–Fourier supersaturation bounds (Wei, Zhao, Zhang, and Ge, 2025).
  - `Finset.IsEventown.card_le`: Berlekamp–Graver eventown theorem ($|\mathcal{F}| \le 2^{\lfloor |X|/2 \rfloor}$).

### Paper Formalization (`Papers/arxiv_2608_16321/`, `namespace Papers.arxiv_2608_16321`)

- `Papers/arxiv_2608_16321/VectorSpaceModel.lean` (Section 2, ambient model):
  - Standard bilinear form `stdBilin n`, all-ones vector `allOnesVec n`, even-weight hyperplane `evenVecSubspace n` (dimension $n - 1$, alternating restriction, orthogonal complement), odd-intersection graph `oddVecGraph n` and independent-set equivalence `isIndepSet_oddVecGraph_iff`, vector odd-pair and cross-edge counts `oddVecEdges` and `oddVecCrossEdges`, and maximum eventown subfamilies `IsMaxVecEventownSubfamily`.
- `Papers/arxiv_2608_16321/Generators.lean` (Section 2, Lemma 2.1, Corollary 2.2, Lemma 2.3, indicator dictionary):
  - Totally isotropic subspaces and generators (`IsTotallyIsotropicInEven`, `IsMaximalTotallyIsotropicInEven`, `IsGenerator`).
  - Structure and extension (`IsTotallyIsotropicInEven.exists_isGenerator_le`, `IsGenerator.finrank_eq`, `IsGenerator.card_subspaceFinset`, `IsGenerator.orthogonal_inf_evenVecSubspace`).
  - Half-neighbor regularity outside a generator (`IsGenerator.card_filter_dotProduct_eq_one`, `IsGenerator.card_filter_dotProduct_eq_one_real`).
  - Duality between maximum eventown subfamilies and maximum-intersection generators (`IsVecEventown.exists_isGenerator_subset`, `IsMaxVecEventownSubfamily.inter_subspaceFinset_eq`, `IsMaxVecEventownSubfamily.card_inter_subspaceFinset_le`, `isMaxVecEventownSubfamily_inter_of_forall_card_inter_le`) and set-family bridge (`toVecFamily`, `ofVecFamily`, `IsSetGenerator`).
- `Papers/arxiv_2608_16321/SwitchingFourier.lean` (Section 3, Lemma 3.1, Corollary 3.2, Lemma 3.3):
  - Switching–Fourier quadratic estimate and remainder bound (`switching_fourier_sq_le`, `remainder_card_le`).
  - Large-remainder cross-edge lower bounds at thresholds $2^{\lfloor n/2 \rfloor - 1}$ and $\frac{5}{8} 2^{\lfloor n/2 \rfloor}$ (`oddVecCrossEdges_gt_of_half_lt`, `oddVecCrossEdges_gt_of_five_eighths_lt`).
  - Small-remainder supersaturation bound (`small_remainder_oddVecEdges_ge_real`, `small_remainder_oddVecEdges_ge`).
- `Papers/arxiv_2608_16321/MainTheorem.lean` (Section 1 Theorem 1.2 & sharpness, Section 4 Proposition 4.2):
  - Greedy eventown layer decomposition (`greedyRem`, `greedyLayer`, `card_greedyLayer_antitone`, `oddVecEdges_eq_sum_oddVecCrossEdges`).
  - Main supersaturation theorem (`eventown_supersaturation_main`, `eventown_supersaturation_of_fintype`, `oddVecEdges_ge_of_le_div_twentySix`, `oNeillEventownConjectureAt_of_le_div_twentySix`): $e(\mathcal{F}) \ge s \, 2^{\lfloor n/2 \rfloor - 1}$ for $1 \le s \le 2^{\lfloor n/2 \rfloor} / 26$.
  - O'Neill's $n = 4\ell$ overlapping paired-block sharpness construction (`exists_sharp_eventown_supersaturation_four_mul`, `exists_sharp_main_theorem_four_mul`, `exists_sharp_main_theorem_twelve`).
  - General-excess averaging lower bound (`oddInterPairs_ge_averaging`, `oddInterPairs_ge_max_averaging`, `oddVecEdges_mul_ge_averaging_nat`).
- `Papers/arxiv_2608_16321/Stability.lean` (Section 5, Theorem 5.1 & Corollary 5.2):
  - Large-core stability and removal (`large_core_stability`, `large_core_vec_stability`): exact remainder bound, $|\mathcal{F} \setminus \mathcal{W}| \le 6\sqrt{e(\mathcal{F})}$, $|\mathcal{F} \triangle \mathcal{W}| \le 12\sqrt{e(\mathcal{F})}$, and $6\sqrt{e(\mathcal{F})}$-deletion to an eventown family.
  - Small-edge stability and removal (`small_edge_stability`, `exists_eventown_removal_of_small_edge`) for $|\mathcal{F}| = 2^{\lfloor n/2 \rfloor}$ with $e(\mathcal{F}) < 2^{\lfloor n/2 \rfloor - 1}$, together with the positive-defect witness `stabilityWitnessFinSix` ($n = 6$, $e(\mathcal{F}) = 3$).
- `Papers/arxiv_2608_16321.lean`: top-level umbrella module re-exporting all modules above.

## Formalization Notes

**Source**: Zicheng Han, Xiande Zhang, and Yuhao Zhao, *"Supersaturation for Eventown via Generator Switching"*, `arXiv:2608.16321v1` (https://arxiv.org/abs/2608.16321).
