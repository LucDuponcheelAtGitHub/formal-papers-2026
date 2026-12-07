# Formalization of `arXiv:2606.03281v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Arpita Mal, *Linear maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs* (`arXiv:2606.03281v1`, `TEA_preserver-v4.tex`).

All compiled definitions, lemmas, propositions, theorems, corollaries, Tables 1–2 classifications, and the explicit $3 \times 2$ complex example (Example 3.15) are formalized and proved with zero `sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem axioms. Three minor source discrepancies (the unrestricted domain in the $\ell_q$-codomain remark at `TEA_preserver-v4.tex:87`, the necessity direction of Proposition 3.14, and omitted row sign flips in Theorem 3.19) are documented in [Formalization Notes](#formalization-notes) with formal counterexamples and sharp repaired characterizations.

## Source & Attribution

- **Title**: *Linear maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs*
- **Author(s)**: Arpita Mal
- **Copyright**: Copyright © 2026 Arpita Mal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03281 (`arXiv:2606.03281v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable Library Contributions

- [`PaperLib/Analysis/NormedSpace/ParallelPairs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/ParallelPairs.lean) — general theory of triangle equality attaining (TEA) pairs (`NormedSpace.IsTEAPair`), parallel pairs (`NormedSpace.IsParallelPair`), TEA/parallel pair preservers (`NormedSpace.PreservesTEAPairs`, `NormedSpace.PreservesParallelPairs`), Hahn–Banach duality characterizations, strict-convexity equivalence with linear dependence, the smooth-vector parallel-dimension lemma (`NormedSpace.rank_le_one_of_forall_isParallelPair_of_smooth` and arbitrary-space `NormedSpace.rank_le_one_of_forall_isParallelPair`, Lemma 1.1), and sequence-space characterizations on `WithLp 1`, `PiLp 1`, `PiLp ∞`, `lp 1`, `lp ∞`, and discrete `C₀`.

## Module Structure

All paper declarations live strictly inside `namespace Papers.arxiv_2606_03281` and are re-exported by [`Papers/arxiv_2606_03281.lean`](Papers/arxiv_2606_03281/):

| Module | Contents & Source Results |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_2606_03281/Defs.lean) | Rank-one factorization (`rank_le_one_iff_exists_strongDual_smul`), kernel helpers, sequence-space decompositions, and $\ell_1^n \to \ell_1^m / \ell_1$ characterizations (Theorem 2.8, Theorem 2.9). |
| [`LInfinity.lean`](Papers/arxiv_2606_03281/LInfinity.lean) | Section 1 (`L80, 86–88`) & Table 1 (`L124–131`) observations, counterexample and repairs for `TEA_preserver-v4.tex:87`, and Section 2 parallel pair preservers (Lemma 2.1, Lemma 2.2, Theorem 2.3). |
| [`LInfinityL1.lean`](Papers/arxiv_2606_03281/LInfinityL1.lean) | $\ell_1$-direct-sum projections (Lemma 2.4), $\ell_\infty^n / \ell_\infty \to \ell_1^m / \ell_1$ parallel preservers (Theorem 2.5), and complex $\ell_\infty^2 \to \ell_1^m / \ell_1$ parallel preservers (Lemma 2.6, Theorem 2.7). |
| [`LInfinityTEA.lean`](Papers/arxiv_2606_03281/LInfinityTEA.lean) | Real $\ell_\infty^2 \to \ell_1^m / \ell_1$ preservers (Corollary 2.10), non-injective TEA pair preservers (Theorem 2.11), zero-operator characterizations (Corollary 2.12, Table 2 rows 6–7), and real $\ell_\infty^2 \to \mathcal{Y}$ TEA preservers (Theorem 2.13). |
| [`L1General.lean`](Papers/arxiv_2606_03281/L1General.lean) | Section 3 $\ell_1(J)$ rank reduction (Theorem 3.1, Corollary 3.2), invertible $\ell_1^n \to \ell_\infty^n$ parallel preservers (Lemma 3.3, Theorem 3.4, Corollary 3.5), and sufficient criterion (Proposition 3.6). |
| [`L1ToLInfty2.lean`](Papers/arxiv_2606_03281/L1ToLInfty2.lean) | $\ell_1^2 \to \ell_\infty^m$ parallel pair characterizations (Corollary 3.7, Proposition 3.8, Corollary 3.9, Proposition 3.10, Theorem 3.11, Theorem 3.12). |
| [`L1ToLInfty2Trig.lean`](Papers/arxiv_2606_03281/L1ToLInfty2Trig.lean) | Entrywise trigonometric criterion for the Section 3 cosine inequality (Lemma 3.13, repaired Proposition 3.14 with sufficiency theorem and $4 \times 2$ counterexample to necessity) and verification of the explicit $3 \times 2$ complex example (Example 3.15). |
| [`L1TEA.lean`](Papers/arxiv_2606_03281/L1TEA.lean) | TEA pair preservers on $\ell_1^n$ and $\ell_1(J)$ (Lemma 3.16, Theorem 3.17, Corollary 3.18, repaired Theorem 3.19 with signed row permutations and $2 \times 2$ counterexample, and Theorem 3.20). |

## Source-to-Lean Correspondence

| Source Item (`TEA_preserver-v4.tex`) | Lean Declaration(s) |
| --- | --- |
| Intro (`L80, 86–88`) & Table 1 (`L124–131`) | `exists_preservesParallelPairs_not_preservesTEAPairs`, `strictConvex_domain_preservesParallelPairs`, `piLp_preservesParallelPairs_of_one_lt_of_ne_top`, `lp_preservesParallelPairs_of_one_lt_of_ne_top`, `exists_counterexample_intro_strictConvex_codomain_rank`, `piLpTop_to_strictConvex_preservesParallelPairs_iff`, `lpTop_to_strictConvex_preservesParallelPairs_iff`, `c0_to_strictConvex_preservesParallelPairs_iff`, `piLpTop_to_piLp_preservesParallelPairs_iff`, `lpTop_to_piLp_preservesParallelPairs_iff`, `c0_to_piLp_preservesParallelPairs_iff`, `piLpTop_to_lp_preservesParallelPairs_iff`, `lpTop_to_lp_preservesParallelPairs_iff`, `c0_to_lp_preservesParallelPairs_iff`, `lpTop_to_finiteDimensional_preservesParallelPairs_iff`, `c0_to_finiteDimensional_preservesParallelPairs_iff`, `piLpTop_finrank_lt_preservesParallelPairs_iff` |
| Lemma 1.1 (`L205`) | `NormedSpace.rank_le_one_of_forall_isParallelPair_of_smooth`, `NormedSpace.rank_le_one_of_forall_isParallelPair` (`PaperLib.Analysis.NormedSpace.ParallelPairs`) |
| Lemma 2.1 (`L213`) | `piLpTop_rank_image_vanishing_le_one`, `lpTop_rank_image_vanishing_le_one`, `c0_rank_image_vanishing_le_one`, `piLpTop_rank_le_one_of_apply_single_eq_zero`, `lpTop_rank_le_one_of_apply_single_eq_zero`, `c0_rank_le_one_of_apply_single_eq_zero` |
| Lemma 2.2 (`L224`) | `piLpTop_exists_not_linearIndependent_single`, `lpTop_exists_not_linearIndependent_single`, `c0_exists_not_linearIndependent_single` |
| Theorem 2.3 (`L288`) | `piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot`, `lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot`, `c0_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot` |
| Lemma 2.4 (`L316`) | `preservesParallelPairs_withLp_one_projections` |
| Theorem 2.5 (`L335`) | `piLpTop_to_piLpOne_decomp_of_preservesParallelPairs`, `piLpTop_to_lpOne_decomp_of_preservesParallelPairs`, `lpTop_to_piLpOne_decomp_of_preservesParallelPairs`, `lpTop_to_lpOne_decomp_of_preservesParallelPairs`, `piLpTop_to_piLpOne_preservesParallelPairs_iff`, `piLpTop_to_lpOne_preservesParallelPairs_iff`, `lpTop_to_piLpOne_preservesParallelPairs_iff`, `lpTop_to_lpOne_preservesParallelPairs_iff` |
| Lemma 2.6 (`L356`) | `piLpTop_finTwo_to_piLpOne_finTwo_not_bijective_of_preservesParallelPairs` |
| Theorem 2.7 (`L367`) | `piLpTop_finTwo_complex_to_piLpOne_preservesParallelPairs_iff`, `piLpTop_finTwo_complex_to_lpOne_preservesParallelPairs_iff` |
| Theorem 2.8 (`L401`) | `l1Fin_preservesTEAPairs_iff`, `l1Fin_preservesParallelPairs_iff` |
| Theorem 2.9 (`L423`) | `l1Fin_to_l1_preservesTEAPairs_iff`, `l1Fin_to_l1_preservesParallelPairs_iff` |
| Corollary 2.10 (`L432`) | `piLpTop_finTwo_real_to_piLpOne_preservesTEAPairs_iff`, `piLpTop_finTwo_real_to_piLpOne_preservesParallelPairs_iff`, `piLpTop_finTwo_real_to_lpOne_preservesTEAPairs_iff`, `piLpTop_finTwo_real_to_lpOne_preservesParallelPairs_iff` |
| Theorem 2.11 (`L461`) | `piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`, `lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`, `c0_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`, `piLpTop_finTwo_complex_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot` |
| Corollary 2.12 (`L492`) & Table 2 (`L163–165`) | `piLpTop_to_strictConvex_preservesTEAPairs_iff`, `piLpTop_to_piLpOne_preservesTEAPairs_iff`, `piLpTop_to_lpOne_preservesTEAPairs_iff`, `lpTop_to_strictConvex_preservesTEAPairs_iff`, `lpTop_to_piLpOne_preservesTEAPairs_iff`, `lpTop_to_lpOne_preservesTEAPairs_iff`, `piLpTop_finTwo_complex_to_strictConvex_preservesTEAPairs_iff`, `piLpTop_finTwo_complex_to_piLpOne_preservesTEAPairs_iff`, `piLpTop_finTwo_complex_to_lpOne_preservesTEAPairs_iff`, `lpTop_to_finiteDimensional_preservesTEAPairs_iff`, `c0_to_finiteDimensional_preservesTEAPairs_iff`, `piLpTop_finrank_lt_preservesTEAPairs_iff` |
| Theorem 2.13 (`L506`) | `piLpTop_finTwo_real_to_strictConvex_preservesTEAPairs_iff` |
| Theorem 3.1 (`L597`) | `lp_rank_eq_one_or_single_eq_zero_of_ker_ne_bot` |
| Corollary 3.2 (`L615`) | `lp_nonvanishing_basis_finite_and_ncard_eq`, `exists_piLp_restrict_of_finite_support` |
| Lemma 3.3 (`L631`) | `l1Fin_to_lInftyFin_const_col_norm_of_bijective` |
| Theorem 3.4 (`L645`) | `l1Fin_to_lInftyFin_preservesParallelPairs_iff_of_bijective`, `l1Fin_to_lInftyFin_preservesParallelPairs_iff_cos_of_bijective` |
| Corollary 3.5 (`L687`) | `l1Two_to_lInftyTwo_preservesParallelPairs_iff` |
| Proposition 3.6 (`L721`) | `l1Fin_to_lInftyFin_preservesParallelPairs_of_re`, `l1Fin_to_lInftyFin_preservesParallelPairs_of_cos`, `l1Fin_to_lInftyFin_preservesParallelPairs_of_cos_div` |
| Corollary 3.7 (`L754`) | `l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos`, `l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_phase` |
| Proposition 3.8 (`L814`) | `l1Two_to_lInftyFin_cos_union_le_and_two_le_card` |
| Corollary 3.9 (`L929`) | `l1Two_to_lInftyFin_preservesParallelPairs_iff_of_inter_empty` |
| Proposition 3.10 (`L966`) | `l1Two_to_lInftyFin_discriminant_le_zero_of_mem_coordBTheta` |
| Theorem 3.11 (`L992`) | `l1Two_to_lInftyFin_complex_preservesParallelPairs_iff` |
| Theorem 3.12 (`L1046`) | `l1Two_to_lInftyFin_real_preservesParallelPairs_iff` |
| Lemma 3.13 (`L1063`) | `l1Two_to_lInftyFin_coordAs_dichotomy_of_satisfiesEqGen` |
| Proposition 3.14 (`L1139`, repaired) | `l1Two_to_lInftyFin_satisfiesEqGen_iff`, `l1Two_to_lInftyFin_satisfiesEqGen_of_paper_propGen`, `exists_counterexample_propGen_necessity` |
| Example 3.15 (`L1225`) | `propGenExampleOp`, `propGenExampleOp_preservesParallelPairs` |
| Lemma 3.16 (`L1238`) | `l1Two_to_lInftyFin_mul_ne_zero_of_norm_attain` |
| Theorem 3.17 (`L1271`) | `piLpFin_to_strictConvex_preservesTEAPairs_iff`, `piLpFin_complex_to_lInftyFin_preservesTEAPairs_iff` |
| Corollary 3.18 (`L1315`) | `lpOne_to_strictConvex_preservesTEAPairs_iff`, `lpOne_complex_to_lInftyFin_preservesTEAPairs_iff` |
| Theorem 3.19 (`L1329`, repaired) | `l1Two_real_to_lInftyFin_preservesTEAPairs_iff`, `exists_counterexample_thTear_sign_flip` |
| Theorem 3.20 (`L1354`) | `l1Two_real_to_strictConvex_preservesTEAPairs_iff` |

## Formalization Notes

Source: Arpita Mal, *Linear maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs*, `arXiv:2606.03281v1` (`TEA_preserver-v4.tex`).

All three items below are minor, repairable discrepancies in compiled statements of `arXiv:2606.03281v1`. For each item we commit a formal counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp repaired theorem and all downstream proofs.

---

### 1. Unrestricted Domain in the Strictly Convex Codomain Remark (Section 1, `TEA_preserver-v4.tex:87`)

- **Compiled statement (`TEA_preserver-v4.tex:87`, `arXiv:2606.03281v1`)**:
  > *"Therefore for $1 < q < \infty$, $T \in \mathcal{L}(\mathcal{X}, \ell_q)$ preserves parallel pairs if and only if $\operatorname{rank}(T) \leq 1$."*
- **Issue**: Without a hypothesis on the domain $\mathcal{X}$ (such as $\mathcal{X} \in \{\ell_\infty^n, \ell_\infty, c_0\}$), the necessity direction fails whenever $\mathcal{X}$ is itself strictly convex of dimension $\ge 2$ (for example $\mathcal{X} = \ell_2$), because every linear map out of a strictly convex space preserves parallel pairs regardless of rank.
- **Formal counterexample**: `Papers.arxiv_2606_03281.exists_counterexample_intro_strictConvex_codomain_rank` (`Papers/arxiv_2606_03281/LInfinity.lean`) exhibits $q = 2$ and $T = \mathrm{id}_{\ell_2} \in \mathcal{L}(\ell_2, \ell_2)$, which preserves parallel pairs while $\operatorname{rank}(T) > 1$.
- **Sharp repair**: For $\mathcal{X} \in \{\ell_\infty^n\ (n \ge 1), \ell_\infty, c_0\}$ and any strictly convex target $\mathcal{Y}$ (in particular $\ell_q^m$ or $\ell_q(\kappa)$ with $1 < q < \infty$), $T$ preserves parallel pairs if and only if $\operatorname{rank}(T) \le 1$. Proved in `Papers.arxiv_2606_03281.piLpTop_to_strictConvex_preservesParallelPairs_iff`, `lpTop_to_strictConvex_preservesParallelPairs_iff`, `c0_to_strictConvex_preservesParallelPairs_iff`, and their $\ell_q^m / \ell_q(\kappa)$ specializations (`piLpTop_to_piLp_preservesParallelPairs_iff`, `lpTop_to_piLp_preservesParallelPairs_iff`, `c0_to_piLp_preservesParallelPairs_iff`, `piLpTop_to_lp_preservesParallelPairs_iff`, `lpTop_to_lp_preservesParallelPairs_iff`, `c0_to_lp_preservesParallelPairs_iff`).

---

### 2. Necessity Condition in Proposition 3.14 (Section 3, `TEA_preserver-v4.tex:1139-1160`)

- **Compiled statement (`TEA_preserver-v4.tex:1147-1158`, `arXiv:2606.03281v1`)**:
  When both $A_s^+$ and $A_s^-$ are non-empty, Proposition 3.14(2) defines
  $$\gamma_{\min} = \min_{i \in A_s^-} \frac{\sin\phi_i - \alpha_s \sin\phi_s}{\cos\phi_i - \alpha_s \cos\phi_s}, \qquad \gamma_{\max} = \max_{i \in A_s^+} \frac{\sin\phi_i - \alpha_s \sin\phi_s}{\cos\phi_i - \alpha_s \cos\phi_s}$$
  and asserts that the Section 3 general trigonometric inequality holds for all $\theta \in [0, 2\pi)$ if and only if (when $A_s^+, A_s^- \ne \emptyset$) one of (a) $\gamma_{\min} = \gamma_{\max}$, (b) $\gamma_{\min} > \gamma_{\max}$ with some $i \in A_s^0$ having $\sin\phi_i > \alpha_s\sin\phi_s$, or (c) $\gamma_{\min} < \gamma_{\max}$ with some $i \in A_s^0$ having $\sin\phi_i < \alpha_s\sin\phi_s$ holds — and in particular, if $A_s^0 = \emptyset$ then $\gamma_{\min} = \gamma_{\max}$.
- **Issue**: The inequality $\cos(\theta - \phi_k) < \alpha_s \cos(\theta - \phi_s)$ for all $k \in A_s^+ \cup A_s^-$ splits differently on the upper and lower half-circles $\sin\theta > 0$ vs. $\sin\theta < 0$:
  - For $\sin\theta > 0$, it requires $\gamma_{\max}^- \sin\theta < \cos\theta < \gamma_{\min}^+ \sin\theta$, where $\gamma_{\max}^- = \max_{i \in A_s^-} \sigma_i$ and $\gamma_{\min}^+ = \min_{i \in A_s^+} \sigma_i$.
  - For $\sin\theta < 0$, it requires $\gamma_{\max}^+ \sin\theta < \cos\theta < \gamma_{\min}^- \sin\theta$, where $\gamma_{\max}^+ = \max_{i \in A_s^+} \sigma_i$ and $\gamma_{\min}^- = \min_{i \in A_s^-} \sigma_i$.
  In the proof (`TEA_preserver-v4.tex:1183-1185`), the case $\gamma_{\min}^- < \gamma_{\max}^+$ uses $\gamma_{\min}^- \sin\theta < \cos\theta < \gamma_{\max}^+ \sin\theta$ on $\theta \in (0, \pi)$, which flips the extremum needed on $A_s^-$ and $A_s^+$ whenever $|A_s^-| \ge 2$ or $|A_s^+| \ge 2$. Consequently, the paper's stated condition (2)(a)–(c) is **sufficient** for the trigonometric inequality (proved in `Papers.arxiv_2606_03281.l1Two_to_lInftyFin_satisfiesEqGen_of_paper_propGen`), but **not necessary** when $A_s^0 = \emptyset$ and $\gamma_{\min}^- < \gamma_{\max}^+$ while $\gamma_{\min}^+ \le \gamma_{\max}^-$ and $\gamma_{\min}^- \le \gamma_{\max}^+$.
- **Formal counterexample**: `Papers.arxiv_2606_03281.exists_counterexample_propGen_necessity` (`Papers/arxiv_2606_03281/L1ToLInfty2Trig.lean`) constructs the $4 \times 2$ complex matrix with rows $(1, 1)$, $(1, e^{2\pi i / 3})$, $(1, e^{4\pi i / 3})$, $(1, -1/4)$, which satisfies the trigonometric inequality and preserves parallel pairs, yet has $s = 3 \in C$, $A_3^+ = \{0\}$, $A_3^- = \{1, 2\}$, $A_3^0 = \emptyset$, and $\gamma_{\min}^- = -2\sqrt{3} < 0 = \gamma_{\max}^+$.
- **Sharp repair**: With all four extrema $\gamma_{\min}^-, \gamma_{\max}^-$ over $A_s^-$ and $\gamma_{\min}^+, \gamma_{\max}^+$ over $A_s^+$, the trigonometric inequality holds for all $\theta \in [0, 2\pi)$ if and only if for every $s \in C$, either condition (1) holds, or $A_s^+, A_s^-$ are both non-empty and both:
  1. $\gamma_{\min}^+ \le \gamma_{\max}^-$ or $\exists i \in A_s^0,\ \sin\phi_i < \alpha_s\sin\phi_s$, and
  2. $\gamma_{\min}^- \le \gamma_{\max}^+$ or $\exists i \in A_s^0,\ \sin\phi_i > \alpha_s\sin\phi_s$.
  Proved in `Papers.arxiv_2606_03281.l1Two_to_lInftyFin_satisfiesEqGen_iff` (`Papers/arxiv_2606_03281/L1ToLInfty2Trig.lean`). Example 3.15 (`TEA_preserver-v4.tex:1225-1234`) uses condition (1) and is verified directly in `Papers.arxiv_2606_03281.propGenExampleOp_preservesParallelPairs`.

---

### 3. Omitted Row Sign Flips in Theorem 3.19 (Section 3, `TEA_preserver-v4.tex:1329-1343`, and Table 2, `TEA_preserver-v4.tex:171-177`)

- **Compiled statement (`TEA_preserver-v4.tex:1333-1340`, `arXiv:2606.03281v1`)**:
  For $\mathbb{F} = \mathbb{R}$ and non-zero $T \in \mathcal{L}(\ell_1^2, \ell_\infty^m)$ of rank $2$, Theorem 3.19(2) (and Table 2, `TEA_preserver-v4.tex:171-177`) states that $T$ preserves TEA pairs if and only if *"up to permutation of rows"*,
  $$T = \begin{bmatrix} t_{11} & t_{12} \\ t_{11} & -t_{12} \\ t_{31} & t_{32} \\ \vdots & \vdots \\ t_{m1} & t_{m2} \end{bmatrix}, \quad |t_{11}| \ge |t_{i1}|,\quad |t_{12}| \ge |t_{i2}| \quad (3 \le i \le m).$$
- **Issue**: The proof (`TEA_preserver-v4.tex:1347`) begins with *"Without loss of generality, assume $t_{i1} \ge 0$ for all $1 \le i \le m$"*, which multiplies rows by $\pm 1$ (a linear isometry on $\ell_\infty^m$ that preserves TEA pairs), and then omits those row sign flips from the final theorem statement. Under row permutations alone, the first column entries in the two norm-attaining rows may have opposite signs.
- **Formal counterexample**: `Papers.arxiv_2606_03281.exists_counterexample_thTear_sign_flip` (`Papers/arxiv_2606_03281/L1TEA.lean`) exhibits the rank-$2$ real matrix
  $$T = \begin{bmatrix} 1 & 1 \\ -1 & 1 \end{bmatrix} : \ell_1^2 \to \ell_\infty^2,$$
  which preserves TEA pairs (negating row 2 gives $\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$), yet admits no row permutation $\tau \in S_2$ with $t_{\tau(2),1} = t_{\tau(1),1}$ and $t_{\tau(2),2} = -t_{\tau(1),2}$.
- **Sharp repair**: Allowing **signed row permutations** (a row permutation $\tau \in S_m$ together with row signs $\sigma : \mathrm{Fin}\ m \to \{1, -1\}$) yields the exact necessary and sufficient characterization, proved in `Papers.arxiv_2606_03281.l1Two_real_to_lInftyFin_preservesTEAPairs_iff` (`Papers/arxiv_2606_03281/L1TEA.lean`).
