# The Spectrum of $(\xi\alpha^n)$ Can Be Uncountable

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hikmet Burak Özcan, *"The spectrum of $(\xi\alpha^n)$ can be uncountable"* (`arXiv:2609.07714v1`).

## Formalization Notes

None.

All definitions, lemmas, theorems, and remarks in Hikmet Burak Özcan, *"The spectrum of $(\xi\alpha^n)$ can be uncountable"* (`arXiv:2609.07714v1`) hold as stated and are formalized directly without statement modifications.

## Source & Attribution

- **Title**: *The spectrum of $(\xi\alpha^n)$ can be uncountable*
- **Author**: Hikmet Burak Özcan (Department of Mathematics, İzmir Institute of Technology, İzmir, Turkey)
- **Copyright**: Copyright © 2026 Hikmet Burak Özcan, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2609.07714](https://arxiv.org/abs/2609.07714) (`arXiv:2609.07714v1`, submitted 2026-09-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the CC BY 4.0 legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_07714.lean` and `Papers/arxiv_2609_07714/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2609.07714v1`, translating and formalizing the paper's definitions, lemmas, theorems, remarks, and proofs in Lean 4. No endorsement by or affiliation with Hikmet Burak Özcan is implied.

## Mathematical Scope

Every definition, lemma, theorem, problem refutation, and remark in Sections 1–5 of `arXiv:2609.07714v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved conditional hypotheses.

For a sequence $(x_n)_{n \ge 1}$ of real numbers, its Mendès France spectrum (`Real.mendesFranceSpectrum`) is
$$
\mathrm{sp}\bigl((x_n)_{n \ge 1}\bigr) = \bigl\{\theta \in (0, 1) \setminus \mathbb{Q} : (x_n - n\theta)_{n \ge 1} \text{ is not uniformly distributed modulo } 1\bigr\}.
$$
Problem 10.4 in Y. Bugeaud's monograph *Distribution modulo one and Diophantine approximation* (going back to M. Mendès France) asserted that $\mathrm{sp}((\xi\alpha^n)_{n \ge 1})$ is at most countable for all real $\xi \ne 0$ and $\alpha > 1$. This formalization covers:

1. **Supporting special cases and metric theorems (Section 1)**:
   - Emptiness of $\mathrm{sp}((\xi\alpha^n)_{n \ge 1})$ when $\xi, \alpha \in \mathbb{Z}$, when $\xi \in \mathbb{Q}$ and $\alpha \in \mathbb{Z}$ (via eventual periodicity modulo the denominator of $\xi$), and when $\xi = 1$ and $\alpha$ is a Pisot number (`TauCeti.IsPisot α`, via trace-embedding decay $\|\alpha^n\| \to 0$ and Kuipers–Niederreiter asymptotic perturbation invariance).
   - Universal Lebesgue nullity $\lambda(\mathrm{sp}((x_n)_{n \ge 1})) = 0$ via $L^2([0, 1])$ character orthogonality and the Davenport–Erdős–LeVeque second-moment Weyl criterion, together with almost-everywhere emptiness of $\mathrm{sp}((\xi\alpha^n)_{n \ge 1})$ in $\xi \in \mathbb{R}$ for every $\alpha > 1$ via van der Corput's difference theorem and Koksma's metric equidistribution theorem.
2. **Real-base Tijdeman shadowing (Section 2 & Section 5, Remark 5.2)**:
   - Lemma 2.1 (`Real.tijdeman_shadowing`): for $\alpha > 2$, integer $m \ge 1$, and $y_n \in [0, 1)$, Tijdeman's nearest-integer recursion $x_0 = m$, $x_{n+1} = \lfloor \alpha(x_n + y_n) - y_{n+1} + 1/2 \rfloor$ produces $\xi = \lim_{n \to \infty} x_n \alpha^{-n} > m - 1/(2(\alpha - 1)) > 0$ satisfying $\|\xi\alpha^n - y_n\| \le 1/(2(\alpha - 1))$ for all $n \ge 0$ and $|\xi - (m + y_0)| \le 1/(2(\alpha - 1))$, together with the midpoint witness (`Real.exists_common_distInt_le_of_quarter_le`) establishing sharpness of $2E < 1/2$.
3. **Resonant-frequency binary tree and Cantor-type set (Section 3 & Section 5, fourth Remark)**:
   - Exponential index blocks $B_j = (N_{j-1}, N_j] \cap \mathbb{N}$ of length $L_j = R^j$, uniform block drift bound $N_j r_j \le \kappa R / (R - 1)$, nested disjoint binary-tree intervals $J_{2j}, J_{2j+1} \subset J_j \subseteq J_1 \subset (0, 1)$ (Lemma 3.1), injective branch-frequency map $\omega \mapsto \theta(\omega)$, and uncountable irrational Cantor-type set $C \subset (0, 1)$ of cardinality $2^{\aleph_0}$ and Hausdorff dimension zero (Lemma 3.2 and fourth Remark).
4. **Uncountable exponential spectra, uniformity, and density in $(0, \infty)$ (Section 4, Theorem 1.1, and Section 5, Remark 5.1 & third Remark)**:
   - Theorem 1.1 (`Real.exists_uncountable_subset_mendesFranceSpectrum_mul_pow`): for every real $\alpha > 1$, there exist an uncountable set $C \subset (0, 1)$ of irrationals and a set $\Xi_\alpha \subset (0, \infty)$ of cardinality $2^{\aleph_0}$ such that $C \subseteq \mathrm{sp}((\xi\alpha^n)_{n \ge 1})$ for every $\xi \in \Xi_\alpha$, refuting Bugeaud's Problem 10.4 (`Real.not_forall_countable_mendesFranceSpectrum_mul_pow`).
   - Uniformity of $C' = C / q$ across all bases $\alpha$ with $\alpha^q > 2q + 1$, and a single universal uncountable irrational set $C$ working simultaneously for all $\alpha > 3$ (`Real.exists_uniform_uncountable_subset_mendesFranceSpectrum_of_three_lt`).
   - Setwise scaling invariance $\alpha^{-k} S_\alpha = S_\alpha$, topological density $(0, \infty) \subseteq \overline{S_\alpha}$ (`Real.Ioi_subset_closure_uncountableSpectrumPosSet`), and Lebesgue nullity $\lambda(S_\alpha) = 0$ (`Real.volume_uncountableSpectrumPosSet_eq_zero`) for $S_\alpha = \{\xi > 0 : \mathrm{sp}((\xi\alpha^n)_{n \ge 1}) \text{ is uncountable}\}$, instantiated concretely on the golden ratio $\varphi = (1 + \sqrt{5}) / 2$.

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Uniform distribution mod $1$, Mendès France spectrum, Lebesgue nullity of $\mathrm{sp}(x)$, and a.e. empty spectrum of $(\xi\alpha^n)$ | `PaperLib/NumberTheory/Equidistribution/MetricSpectrum.lean` | `Real.mendesFranceSpectrum`, `Real.IsEquidistributedModOne.of_tendsto_distInt_sub_zero`, `Real.isEquidistributedModOne_ae_of_summable`, `Real.ae_isEquidistributedModOne_mul_pow`, `Real.volume_mendesFranceSpectrum_eq_zero`, `Real.ae_mendesFranceSpectrum_mul_pow_eq_empty` |
| Section 1 | Elementary empty-spectrum cases ($\xi, \alpha \in \mathbb{Z}$; $\xi \in \mathbb{Q}, \alpha \in \mathbb{Z}$; Pisot $\alpha$ with $\xi = 1$) | `Papers/arxiv_2609_07714/ElementaryCases.lean` | `Real.mendesFranceSpectrum_intCast_mul_intCast_pow_eq_empty`, `Real.mendesFranceSpectrum_ratCast_mul_intCast_pow_eq_empty`, `TauCeti.IsPisot.tendsto_distInt_pow_zero`, `Real.mendesFranceSpectrum_pow_eq_empty_of_isPisot`, `Real.mendesFranceSpectrum_goldenRatio_pow_eq_empty` |
| Section 2 & Remark 5.2 | Lemma 2.1 (Tijdeman shadowing for real $\alpha > 2$) and Remark 5.2 ($2E < 1/2$ separation threshold) | `Papers/arxiv_2609_07714/Shadowing.lean` | `Real.tijdemanApprox`, `Real.tijdemanStepError`, `Real.tijdemanLimit`, `Real.tijdeman_shadowing`, `Real.exists_common_distInt_le_of_quarter_le` |
| Section 3 & Remark 5.4 | Index blocks $B_j$, binary-tree intervals $J_j$, Lemma 3.1, Lemma 3.2 (Cantor-type set $C$), and $\dim_{\mathrm{H}}(C) = \dim_{\mathrm{H}}(C/q) = 0$ | `Papers/arxiv_2609_07714/ResonantTree.lean` | `Real.resonantBlock`, `Real.resonantInterval`, `Real.disjoint_resonantInterval_children`, `Real.resonantCantorSet`, `Real.exists_uncountable_irrational_resonantCantorSet`, `Real.dimH_resonantCantorSet_eq_zero`, `Real.dimH_image_div_resonantCantorSet_eq_zero` |
| Sections 1, 4 & Remarks 5.1, 5.3, 5.4 | Theorem 1.1, refutation of Problem 10.4, Section 4 short-arc concentration & $2^{\aleph_0}$ separation, Remark 5.1 uniformity, and Remark 5.3 density in $(0, \infty)$ | `Papers/arxiv_2609_07714/MainTheorem.lean` | `Real.exists_uncountable_subset_mendesFranceSpectrum_mul_pow`, `Real.not_forall_countable_mendesFranceSpectrum_mul_pow`, `Real.uniform_rescaledResonantCantorSet_subset_mendesFranceSpectrum`, `Real.exists_uniform_uncountable_subset_mendesFranceSpectrum_of_three_lt`, `Real.Ioi_subset_closure_uncountableSpectrumPosSet`, `Real.volume_uncountableSpectrumPosSet_eq_zero` |
| Umbrella | Top-level paper export | `Papers/arxiv_2609_07714.lean` | Re-exports `ElementaryCases`, `Shadowing`, `ResonantTree`, and `MainTheorem` |
