# A Proof of the Holmes–Holroyd–Ramírez Cyclic-Product Conjecture (`arXiv:2609.27843v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the paper *A proof of the Holmes–Holroyd–Ramírez cyclic-product conjecture* by Paata Ivanisvili and Shengtong Zhang (`arXiv:2609.27843v1`).

## Source & Attribution

- **Title**: A proof of the Holmes–Holroyd–Ramírez cyclic-product conjecture
- **Authors**: Paata Ivanisvili and Shengtong Zhang
- **Copyright**: Copyright © 2026 Paata Ivanisvili and Shengtong Zhang, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2609.27843 (`arXiv:2609.27843v1`, `math.CO`, 2026-08-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind as described in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2609_27843/` and `Papers/arxiv_2609_27843.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from the source preprint `arXiv:2609.27843v1` by translating its mathematical definitions, lemmas, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, and theorem in Sections 1–6 of `max_cyclic.tex` (`arXiv:2609.27843v1`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, `megatheorem`s, open-conjecture hypotheses, or omitted sections:

1. **The cyclic-product theorem (Section 1)**: For any nonincreasing positive sequence $a_0 \ge a_1 \ge \dots \ge a_{m-1} > 0$, window length $1 \le r \le m$, and circular arrangement $z : \mathbb{Z}/m\mathbb{Z} \to \mathbb{R}$ of $a$, the circular-symmetric greedy arrangement $a^G$ (`CyclicProduct.greedySeq`) satisfies $P_r(a^G) \ge P_r(z)$ (`CyclicProduct.cyclicProdSum_le_greedySeq`), where $P_r(z) = \sum_{k \in \mathbb{Z}/m\mathbb{Z}} \prod_{j=0}^{r-1} z_{k+j}$.
2. **Logarithmic window-sum majorization and Karamata's inequality (Section 2)**: For any nonincreasing real sequence $x_0 \ge \dots \ge x_{m-1}$, $1 \le r \le m$, and circular arrangement $b$ of $x$, the cyclic window-sum profile $S(x^G)$ majorizes $S(b)$ (`CyclicProduct.cyclicWindowSum_greedySeq_majorizes`, `CyclicProduct.decSort_cyclicWindowSum_majorizedBy_greedySeq`), whence $\sum_k \varphi(S_k(x^G)) \ge \sum_k \varphi(S_k(b))$ for every convex $\varphi : \mathbb{R} \to \mathbb{R}$ (`CyclicProduct.sum_convexOn_cyclicWindowSum_le_greedySeq`).
3. **Ky Fan sums, circular coverage, and pairing (Section 3)**: Representation of partial window sums via circular convolution coverage $c_B(t) = |B \cap V_t| = (\mathbf{1}_B * \mathbf{1}_{\{0,\dots,r-1\}})(t)$, discrete Lipschitz-$1$ and min/max bounds on $c_B$, steep-trapezoid identification of arc coverage $c_I$, arc-coverage majorization $c_I \succ c_B$ (`CyclicProduct.coverage_arc_majorizes`), and summation-by-parts pairing (`CyclicProduct.ZModMajorizes.sum_mul_decSort_le`).
4. **Circular symmetry and comonotonicity (Section 4)**: Circular distance from integer and half-integer centres in $\frac{1}{2}\mathbb{Z}/m\mathbb{Z}$ (`CyclicProduct.circDist2`, `CyclicProduct.circDist`), preservation of circularly symmetrically decreasing functions under circular convolution (`CyclicProduct.IsCircSymDec.circConv`), and comonotonicity of $c_I$ and $x^G$ for $I = \{\sigma, \dots, \sigma + s - 1\}$ with $\sigma = -\lfloor (r + s - 1)/2 \rfloor \pmod m$ (`CyclicProduct.coverage_comonoArc_comono`, `CyclicProduct.sum_coverage_comonoArc_greedySeq`).
5. **Superlevel sets and full-amplitude sequences (Section 5)**: Superlevel profile $n_j(\tau) = H + 2(\Delta - j)$ of steep circular $[\mu, M]$-trapezoids, the layer-cake identity for prefix sums of decreasing rearrangements, concave clipping under majorization, and the discrete two-arc intermediate-value argument when $v$ attains both $\mu$ and $M$.
6. **Smaller boxes and Lipschitz isoperimetry (Section 6)**: Majorization of the trapezoid superlevel vector by the padded vector $n^\sharp$ via the explicit polynomial identity `\label{eq:E}`, strict subbox reduction $[\min v, \max v] \subsetneq [\mu, M]$, and the general circular Lipschitz-$1$ isoperimetric theorem $\tau \succ v$ (`CyclicProduct.lipschitz_isoperimetry`).

Note that while the informal paper states $m \ge 2$ as a standing convention ($m = 1$ being a singleton arrangement), the Lean main theorems hold for all `[NeZero m]` ($m \ge 1$).

## Section-to-Module Mapping

| Paper section (`max_cyclic.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1–§3, §5 core objects | `Papers.arxiv_2609_27843.Defs` | `CyclicProduct.cyclicProdSum`, `CyclicProduct.cyclicWindowSum`, `CyclicProduct.IsCircularArrangement`, `CyclicProduct.greedyPerm`, `CyclicProduct.greedySeq`, `CyclicProduct.ZModMajorizes`, `CyclicProduct.kyFanSum`, `CyclicProduct.circConv`, `CyclicProduct.coverage`, `CyclicProduct.IsCircularLipOne`, `CyclicProduct.IsSteepTrapezoid`, `CyclicProduct.superlevelVec` |
| §3–§4 coverage, symmetry & comonotonicity | `Papers.arxiv_2609_27843.ConvAndComono` | `CyclicProduct.coverage_lip`, `CyclicProduct.coverage_le_min`, `CyclicProduct.max_sub_le_coverage`, `CyclicProduct.sum_coverage`, `CyclicProduct.IsCircSymDec.circConv`, `CyclicProduct.coverage_comonoArc_comono`, `CyclicProduct.sum_coverage_comonoArc_greedySeq`, `CyclicProduct.isSteepTrapezoid_coverage_of_isCircularArc`, `CyclicProduct.ZModMajorizes.sum_mul_decSort_le`, `CyclicProduct.kyFanSum_le_max_coverage_decSort` |
| §5–§6 superlevel sets & Lipschitz isoperimetry | `Papers.arxiv_2609_27843.LipschitzIsoperimetry` | `CyclicProduct.prefixSum_decSort_toFin_eq_layerCake`, `CyclicProduct.sum_min_le_of_majorizedBy`, `CyclicProduct.two_arc_ivt_card_ge_two`, `CyclicProduct.zmodMajorizes_of_full_amplitude`, `CyclicProduct.paddedSuperlevel_prefixSum_sub_eq`, `CyclicProduct.steepSuperlevel_majorizedBy_paddedSuperlevel`, `CyclicProduct.zmodMajorizes_of_smaller_box`, `CyclicProduct.zmodMajorizes_of_ssubset_box`, `CyclicProduct.lipschitz_isoperimetry` |
| §1–§3 main theorems & witnesses | `Papers.arxiv_2609_27843.MainTheorems` | `CyclicProduct.coverage_arc_majorizes`, `CyclicProduct.kyFanSum_le_greedySeq`, `CyclicProduct.cyclicWindowSum_greedySeq_majorizes`, `CyclicProduct.decSort_cyclicWindowSum_majorizedBy_greedySeq`, `CyclicProduct.sum_convexOn_cyclicWindowSum_le_greedySeq`, `CyclicProduct.cyclicProdSum_le_greedySeq`, `CyclicProduct.cyclicProdSum_one_eq`, `CyclicProduct.cyclicProdSum_self_eq`, `CyclicProduct.exists_strict_lt_cyclicProdSum_zmod8` |
| Umbrella re-export | `Papers.arxiv_2609_27843` | Exports all modules above |
