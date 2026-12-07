# Formalization of `arXiv:2608.11858`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nader H. Bshouty, *A Tight Scale-Locality Bound for Partial Detection in Non-Adaptive Group Testing* (`arXiv:2608.11858`).

All theorems, disproofs, and sharp repairs in `Papers.arxiv_2608_11858` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem or conjecture axioms.

## Source & Attribution

- **Title**: *A Tight Scale-Locality Bound for Partial Detection in Non-Adaptive Group Testing*
- **Author(s)**: Nader H. Bshouty
- **Copyright**: Copyright © 2026 Nader H. Bshouty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11858 (`arXiv:2608.11858v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The paper studies unknown-$d$ partial detection in non-adaptive group testing: given $n$ items containing an unknown set $I \subseteq [n]$ of $d = |I| \ge \ell$ defectives (with $1 \le \ell \le n / 16$), a randomized non-adaptive algorithm chooses $q$ pooled OR tests $Q_1(S), \dots, Q_q(S) \subseteq [n]$ in advance and must output a subset $L \subseteq I$ of size $|L| = \ell$.

1. **Main lower bound (`Theorem 1` / `\label{thm:main}`)**: Formalized verbatim (`Papers.arxiv_2608_11858.theorem_main`, plus the stronger `|I| \ge 4\ell` version `Papers.arxiv_2608_11858.theorem_main_strong`) with explicit constant $c_0 = 1 / 1260$, via the one-scale information lower bound (`Lemma 4`, `Papers.arxiv_2608_11858.lemma_one_scale`, constant $1/6$) and the scale-locality lemma (`Lemma 5`, `Papers.arxiv_2608_11858.lemma_scale_locality`, constant $21$).
2. **Upper bounds (`Theorem 2` / `\label{thm:upper}`, `Theorem 6` / `\label{thm:upper2}`) and `Corollary 3`**: As documented in `## Formalization Notes`, the literal statements of `Theorem 2` and `Theorem 6` cannot hold across the entire regime $1 \le \ell \le n/16$ on the boundary $|I| = \ell$ (where partial detection coincides with exact recovery of all $\ell$ defectives). We formally disprove both literal `|I| \ge \ell` statements under standard Lean axioms (`Papers.arxiv_2608_11858.not_theorem_upper_literal` and `Papers.arxiv_2608_11858.not_theorem_upper2_literal`) and prove both:
   - the sharp repairs on $|I| \ge 2\ell$ matching the paper's exact test counts (`theorem_upper2_of_two_mul_le`, `theorem_upper_of_two_mul_le`, and the tight $\Theta(\ell \log_2^2(n/\ell))$ characterization `corollary_tight_of_two_mul_le`); and
   - the full-domain $|I| \ge \ell$ upper bounds incorporating the necessary COMP exact-recovery term (`theorem_upper2_with_comp`, `theorem_upper_with_ell_log_n`), which directly imply the literal second part of `Corollary 3` (`corollary_tight_poly_sparse`: $\Theta_c(\ell \log_2^2 n)$ for every fixed $c < 1$ and $\ell \le n^c$ on $|I| \ge \ell$).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_11858.lean` | Root umbrella re-exporting all submodules. |
| `Papers/arxiv_2608_11858/Defs.lean` | Pooled OR test model (`testResult`), `RandomizedNonAdaptiveAlgorithm`, `SucceedsWithProb`, `SucceedsWithProbFrom`, `uniformSubset`, dyadic scale schedule (`scaleDefectiveCount`, `maxScaleIndex`), and canonical finite pushforward `toDetAlg`. |
| `Papers/arxiv_2608_11858/EntropyBounds.lean` | Entropy subadditivity (`entropy_pi_le_sum`), binary entropy bound (`binEntropyBits_le_three_mul_logb`), and `Lemma 4` (`lemma_one_scale`). |
| `Papers/arxiv_2608_11858/ScaleLocality.lean` | `Lemma 5` (`lemma_scale_locality`): total entropy of a fixed test across all dyadic scales is at most $21$ bits. |
| `Papers/arxiv_2608_11858/LowerBound.lean` | `Theorem 1` (`theorem_main` and `theorem_main_strong`): $\frac{1}{1260}\,\ell \log_2^2(n/\ell)$ lower bound on $|I| \ge 4\ell$ (hence on $|I| \ge \ell$). |
| `Papers/arxiv_2608_11858/Upper2Refutation.lean` | Bassalygo / Du–Hwang cover-free lower bound (`two_mul_card_ge_of_coverFree`) and refutation of literal `Theorem 6` (`not_theorem_upper2_literal`). |
| `Papers/arxiv_2608_11858/UpperRefutationHelpers.lean` | Self-contained Harris/FKG inequality (`harris_fkg_bernoulli`), disjoint-support factorization, binomial mode conditioning (`uniformSubset_prob_le_mul_bernDist`), greedy independent-set extraction, and deterministic fiber-size bound (`det_success_le_fiber_bound`). |
| `Papers/arxiv_2608_11858/UpperRefutation.lean` | Refutation of literal `Theorem 2` (`not_theorem_upper_literal`) for arbitrary positive constants $C_0, p_0 > 0$. |
| `Papers/arxiv_2608_11858/UpperBoundComponents.lean` | Self-contained non-adaptive defective-count estimator (`estimator_succeeds`), known-scale random isolator (`isolatorAlg_succeeds`), and COMP detector (`compAlg_succeeds`). |
| `Papers/arxiv_2608_11858/UpperBound.lean` | Parallel non-adaptive composition, sharp repairs on $|I| \ge 2\ell$ (`theorem_upper2_of_two_mul_le`, `theorem_upper_of_two_mul_le`, `corollary_tight_of_two_mul_le`), full-domain upper bounds (`theorem_upper2_with_comp`, `theorem_upper_with_ell_log_n`), literal `Corollary 3` Part 2 (`corollary_tight_poly_sparse`), and intended-domain non-vacuity witness (`nonvacuity_intended_domain`). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2 model (`main.tex:143-174`) | `testResult`, `RandomizedNonAdaptiveAlgorithm`, `SucceedsWithProb`, `SucceedsWithProbFrom` | Faithful |
| Entropy subadditivity (`main.tex:263-266`, `\ref{SOE}`) | `entropy_pi_le_sum` | Faithful |
| Binary entropy bound (`main.tex:273-283`, `\eqref{eq:binary-entropy-bound}`) | `binEntropyBits_le_three_mul_logb` | Faithful |
| Lemma 4 (`main.tex:302-352`) | `lemma_one_scale` | Faithful (`c = 1/6`) |
| Lemma 5 (`main.tex:373-431`) | `lemma_scale_locality` | Faithful (`C = 21`) |
| Theorem 1 (`main.tex:176-185`) | `theorem_main`, `theorem_main_strong` | Faithful (`c₀ = 1/1260`) |
| Theorem 2 (`main.tex:187-196`) | `not_theorem_upper_literal` (disproof); `theorem_upper_of_two_mul_le` & `theorem_upper_with_ell_log_n` (repairs) | Repaired (see `## Formalization Notes`) |
| Theorem 6 (`main.tex:566-579`) | `not_theorem_upper2_literal` (disproof); `theorem_upper2_of_two_mul_le` & `theorem_upper2_with_comp` (repairs) | Repaired (see `## Formalization Notes`) |
| Corollary 3, Part 1 (`main.tex:198-204`) | `corollary_tight_of_two_mul_le` | Repaired on `|I| ≥ 2 * ℓ` |
| Corollary 3, Part 2 (`main.tex:206-210`) | `corollary_tight_poly_sparse` | Faithful on `|I| ≥ ℓ` |

## Upstream Reuse

The formalization builds directly on Mathlib, Cslib, and CslibFrontier:
- `CslibFrontier.Probability.Entropy` (`entropy`, `conditionalEntropy`, `entropy_uniform`, `entropy_le_log_card`, `conditionalEntropy_bind_pair`, `conditionalEntropy_eq_sum`, `conditionalEntropy_map_fst_ge`, `conditionalEntropy_bool_le_one`, `conditionalEntropy_le_add_conditionalEntropy`)
- `CslibFrontier.Probability.Entropy.Fano` (`entropy_bool`, `entropy_coin`)
- `CslibFrontier.Probability.MutualInformation` (`mutualInfo`, `condMutualInfo`, `mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy`, `mutualInfo_map_prodMk_eq_add`, `mutualInfo_bind_map_prodMk`, `condMutualInfo_le_conditionalEntropy_fst`)
- `CslibFrontier.Probability.IID` (`iid`, `piFin`, `piFin_const`, `piFin_map`, `iid_card_ge_le`)
- `CslibFrontier.Probability.Product` (`pi`, `pi_apply`, `pi_map_eval`, `sum_pi_mul_eval`)
- `CslibFrontier.Probability.PMF.{Bool,Coin,Event,Uniform}` and `Cslib.Probability.PMF` (`uniformOfFinset`, `uniformOfFintype`, `bind_pair_apply`, `sum_toReal`)
- `Mathlib.Analysis.SpecialFunctions.BinaryEntropy` (`Real.binEntropy`, `Real.binEntropy_strictMonoOn`, `Real.binEntropy_one_sub`)

## Formalization Notes

During formalization of `arXiv:2608.11858`, we observed that the boundary case $|I| = \ell$ (where outputting an $\ell$-subset of $I$ is equivalent to exact recovery of all $\ell$ defectives) creates a genuine gap in the literal statements of the two upper-bound theorems when $|I| \ge \ell$ is allowed across all $1 \le \ell \le n/16$. Joint non-vacuity of the standing hypotheses ($1 \le \ell \le n/16$ and the success predicates) is verified on a non-degenerate instance ($n = 32, \ell = 2$) by `Papers.arxiv_2608_11858.nonvacuity_intended_domain`.

1. **Literal high-probability upper bound (`Theorem 6` / `\label{thm:upper2}`, `main.tex:566-579`, `arXiv:2608.11858`)**: The stated bound $O((\ell + \log(1/\delta))\log^2(n/\ell) + \log(1/\delta)\log n)$ for all $1 \le \ell \le n/16$, $0 < \delta < 1$, and all $|I| \ge \ell$ does not hold when $\delta$ is exponentially small in $\ell$ (even for sparse $\ell = n^{1/4}$). Taking $\ell = 2^r + 1$, $n = \ell^4$, and $\delta = 1 / (2 \binom{n}{\ell})$ forces by a union bound a deterministic $\ell$-separable test matrix, whose columns contain a $\frac{\ell - 1}{2}$-cover-free subfamily of size at least $n - (\ell + 1)/2$; the Bassalygo / Du–Hwang cover-free bound then forces $q = \Omega(\ell^2)$, contradicting $O(\ell \log^3 \ell)$. This is formally proved under standard Lean axioms in `Papers.arxiv_2608_11858.not_theorem_upper2_literal`.
2. **Literal constant-probability upper bound (`Theorem 2` / `\label{thm:upper}`, `main.tex:187-196`, `arXiv:2608.11858`)**: The stated bound $C_0\,\ell \log^2(n/\ell)$ for all $1 \le \ell \le n/16$ and all $|I| \ge \ell$ does not hold for any positive constants $C_0, p_0 > 0$ in the dense-sparse transition regime $\ell = n / m$ with $m = 2^r$ and $n = 2^{m^2}$, where $\ell \log_2^2(n/\ell) = (r^2 / m) n = o(n)$ while exact non-adaptive recovery of $\ell$ defectives requires $\Omega(n)$ tests (cf. Bay, Price, and Scarlett 2022, *Information and Inference*). A self-contained disproof via Yao's principle, the Harris/FKG inequality, 2-hop independent sets of disguised elements, binomial mode conditioning, and fiber-size counting is formalized under standard Lean axioms in `Papers.arxiv_2608_11858.not_theorem_upper_literal`.
3. **Sharp repairs and surviving tight bounds**: Both discrepancies vanish under either of two natural repairs, both of which we prove unconditionally from scratch under standard Lean axioms:
   - **Restricting to $|I| \ge 2\ell$** (so strictly more than $\ell$ defectives are present and exact recovery is never forced): the paper's exact bounds $O((\ell + \log(1/\delta))\log_2^2(n/\ell) + \log(1/\delta)\log_2 n)$ (`Papers.arxiv_2608_11858.theorem_upper2_of_two_mul_le`) and $O(\ell \log_2^2(n/\ell))$ (`Papers.arxiv_2608_11858.theorem_upper_of_two_mul_le`) hold for all $1 \le \ell \le n/16$ and $0 < \delta < 1$, matching `theorem_main_strong` to yield the tight $\Theta(\ell \log_2^2(n/\ell))$ bound (`Papers.arxiv_2608_11858.corollary_tight_of_two_mul_le`).
   - **Keeping the full domain $|I| \ge \ell$ with an added COMP exact-recovery term**: running COMP in parallel yields $O((\ell + \log(1/\delta))\log_2^2(n/\ell) + \ell \log_2(n/\delta) + \log(1/\delta)\log_2 n)$ (`Papers.arxiv_2608_11858.theorem_upper2_with_comp`) and $O(\ell \log_2^2(n/\ell) + \ell \log_2 n)$ for constant success probability (`Papers.arxiv_2608_11858.theorem_upper_with_ell_log_n`). In the polynomially sparse regime $\ell \le n^c$ ($c < 1$), $\ell \log_2 n$ is dominated by $\ell \log_2^2(n/\ell) = \Theta_c(\ell \log_2^2 n)$, so the literal second part of `Corollary 3` holds verbatim on $|I| \ge \ell$ (`Papers.arxiv_2608_11858.corollary_tight_poly_sparse`).
