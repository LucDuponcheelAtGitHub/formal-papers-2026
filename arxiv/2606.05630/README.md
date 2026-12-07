# Convergence Rate of the Halpern Iterations with Possibly Distinct Anchor and Initial Guess

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero external `megatheorem` axioms or conditional
conjecture hypotheses, of:

> **Jianing He and Qiao-Li Dong**, *"Convergence rate of the Halpern iterations with possibly
> distinct anchor and initial guess"*, `arXiv:2606.05630` (`math.OC`, submitted June 4, 2026).

All declarations introduced for this paper reside inside `namespace Papers.arxiv_2606_05630` and
are re-exported by [`Papers/arxiv_2606_05630.lean`](Papers/arxiv_2606_05630/).

## Source & Attribution

- **Title**: *Convergence rate of the Halpern iterations with possibly distinct anchor and initial guess*
- **Author(s)**: Jianing He, Qiao-Li Dong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.05630 (`arXiv:2606.05630v1`; staged source corresponds to the initial June 4, 2026 `math.OC` submission `Halpern.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Highlights

Every definition, lemma, theorem, example, tightness claim, and mathematical remark in Sections 1–3
of `Halpern.tex` (Section 4 consists solely of brief concluding prose) is formalized in full:

1. **General Halpern Iteration & Hilbert-Space Preliminaries (`Preliminaries.lean`, Sections 1–2)**:
   - General 1-indexed anchored iteration $x^k = \lambda_k u + (1 - \lambda_k) T x^{k-1}$ ($k \ge
     1$, $x^0 = x_0$) with possibly distinct anchor $u$ and initial guess $x_0$
     (`generalHalpernIter`) and fixed-point ball invariance
     (`norm_generalHalpernIter_sub_fixedPoint_le`).
   - Lemma 2.1 (`eq_convexProjection_iff_inner_le_zero`): obtuse-angle variational inequality
     characterization $z = P_C x \iff \forall y \in C,\ \langle x - z, y - z \rangle \le 0$ for the
     Hilbert metric projection `convexProjection`.
   - Lemma 2.2 (`demiclosedness_nonexpansiveOn`, `demiclosedness_subtype`,
     `demiclosedness_nonexpansive`, `weakSeqClusterSet_subset_fixedPointsOn`,
     `weakSeqClusterSet_subset_fixedPoints`): Goebel–Kirk demiclosedness principle for nonexpansive
     mappings on closed convex subsets of real inner product spaces (established without requiring
     completeness of the ambient space or nonemptiness of $\mathrm{Fix}(T)$).
   - Lemma 2.3 (`quad_inner_completion_identity`): exact completion-of-squares identity for
     $a, b, c \in \mathcal{H}$ and $\varphi > -1$.
   - Lemma 2.4 (`tendsto_zero_of_xu_limsup_or_summable`, `tendsto_zero_of_xu_not_summable`,
     `limsup_ereal_le_zero_iff`): Xu's contraction-perturbation recurrence $a_{k+1} \le (1 -
     \gamma_k) a_k + \gamma_k \delta_k$, with $\limsup_{k \to \infty} \delta_k \le 0$ stated in the
     extended real line `EReal` so sequences unbounded above evaluate to $\top$ rather than $0$.

2. **Predetermined Anchoring Parameters (`Predetermined.lean`, Section 3.1)**:
   - **Theorem 3.1** (`norm_sub_predeterminedHalpernIter_le`,
     `norm_sub_predeterminedHalpernIter_le_infDist`): for $x^k = \frac{1}{k+1} u + \frac{k}{k+1}
     T x^{k-1}$ (`predeterminedHalpernIter`),
     $$\|x^k - T x^k\| \le \frac{2}{k+1}\bigl(\|u - x^0\| + \|u - x^*\|\bigr),$$
     recovering Lieder's rate when $u = x^0$ (**Remark 3.1**,
     `norm_sub_predeterminedHalpernIter_same_anchor_le`).
   - **Example 3.1 & Tightness** (`planarPiRotation`,
     `two_div_le_norm_sub_predeterminedHalpernIter_example`,
     `norm_sub_predeterminedHalpernIter_example_two_mul`,
     `exists_predeterminedHalpernIter_rate_tight`): on `EuclideanSpace ℝ (Fin 2)` with $T = -I$,
     $u = (1, 0)^\top$, and $x^0 = (2, 0)^\top$, $\|x^k - T x^k\| \ge \frac{2}{k+1}$ for all $k$
     and $\|x^{2k} - T x^{2k}\| = \frac{4}{2k+1} = \frac{2}{2k+1}(\|u - x^0\| + \|u - x^*\|)$.
   - **Theorem 3.2 & Tightness** (`extrapolatedAnchor`, `extrapolatedHalpernIter`,
     `extrapolatedHalpernIter_inner_nonpos`, `norm_sub_extrapolatedHalpernIter_le`,
     `norm_sub_extrapolatedHalpernIter_planarPiRotation_two_mul`,
     `exists_extrapolatedHalpernIter_rate_tight`): for $u = 2 x^0 - T x^0$ and $x^k =
     \frac{1}{k+3} u + \frac{k+2}{k+3} T x^{k-1}$,
     $$\|x^k - T x^k\| \le \frac{2}{k+3}\|u - x^*\|,$$
     attained at even indices on `EuclideanSpace ℝ (Fin 2)` for every $x^0 \neq 0$, and strictly
     sharper than the rate obtained by plugging $u = 2 x^0 - T x^0$ into Theorem 3.1 (**Remark
     3.2**, `norm_sub_predeterminedHalpernIter_extrapolatedAnchor_le`,
     `extrapolated_bound_lt_predetermined_bound`).

3. **Adaptive Anchoring Parameters (`Adaptive.lean`, Section 3.2)**:
   - **Lemma 3.1 & Remark 3.3** (`adaptiveHalpernIter`, `adaptivePhi`, `adaptivePhi_ge_add`,
     `norm_sub_adaptiveHalpernIter_sq_le`, `adaptivePhi_ge_add_of_forall_ne`,
     `norm_sub_adaptiveHalpernIter_sq_le_of_forall_ne`): for $\varphi_0 =
     \frac{2\langle x^0 - T x^0, u - x^0\rangle}{\|x^0 - T x^0\|^2} > -1$ and non-stationary prefix
     iterates $x^j \neq T x^j$ ($j < k$), both $\varphi_k \ge \varphi_0 + k$ and
     $\|x^k - T x^k\|^2 \le \frac{2}{\varphi_k}\langle x^k - T x^k, u - x^k\rangle$ hold for every
     $k \ge 1$.
   - **Theorem 3.3 & Tightness** (`norm_sub_adaptiveHalpernIter_le`,
     `norm_sub_adaptiveHalpernIter_le_of_forall_ne`, `exists_adaptiveHalpernIter_lieder_rate_tight`,
     `exists_adaptiveHalpernIter_distinct_anchor_rate_tight`): for every $k \ge 1$,
     $$\|x^k - T x^k\| \le \frac{2}{\varphi_k + 1}\|u - x^*\|,$$
     proved tight on any nontrivial real inner product space both for Lieder's Example 3.1 ($u =
     x^0$, $\varphi_m = m$ for $1 \le m \le k$) and for distinct anchor and initial guess ($u \neq
     x^0$, $\varphi_m = \varphi_0 + m$).
   - **Remark 3.4(i) & Remark 3.4(ii)** (`norm_sub_adaptiveHalpernIter_same_anchor_le`,
     `tendsto_adaptiveHalpernIter_convexProjection_of_not_summable`,
     `exists_fixedPoint_tendsto_adaptiveHalpernIter`,
     `exists_infinite_adaptiveHalpernIter_distinct_anchor_witness`): specialization to $u = x^0$
     recovering He–Xu–Dong (2024), together with a complete proof of strong convergence of
     `adaptiveHalpernIter` to a fixed point of $T$ in any real Hilbert space (converging to
     $P_{\mathrm{Fix}(T)}(u)$ when $\sum_k \frac{1}{\varphi_k + 1} = \infty$, and converging via
     finite trajectory length $\sum_k \|x^{k+1} - x^k\| < \infty$ when $\sum_k
     \frac{1}{\varphi_k + 1} < \infty$).

## Section-to-Module Mapping

| Paper Section | Informal Source (`Halpern.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Eq. `(1)` | `Preliminaries.lean` | `generalHalpernIter`, `norm_generalHalpernIter_sub_fixedPoint_le` |
| Section 1 | Eqs. `(2)`–`(5)` | `Predetermined.lean`, `Adaptive.lean` | `norm_sub_predeterminedHalpernIter_same_anchor_le`, `norm_sub_adaptiveHalpernIter_same_anchor_le` |
| Section 2 | Lemma 2.1, Lemma 2.2, Lemma 2.3, Lemma 2.4 | `Preliminaries.lean` | `eq_convexProjection_iff_inner_le_zero`, `demiclosedness_nonexpansiveOn`, `demiclosedness_subtype`, `quad_inner_completion_identity`, `tendsto_zero_of_xu_limsup_or_summable` |
| Section 3.1 | Scheme `(7)`, Theorem 3.1, Example 3.1, Remark 3.1, Scheme `(13)`, Theorem 3.2, Remark 3.2 | `Predetermined.lean` | `predeterminedHalpernIter`, `norm_sub_predeterminedHalpernIter_le`, `planarPiRotation`, `exists_predeterminedHalpernIter_rate_tight`, `extrapolatedHalpernIter`, `norm_sub_extrapolatedHalpernIter_le`, `exists_extrapolatedHalpernIter_rate_tight`, `extrapolated_bound_lt_predetermined_bound` |
| Section 3.2 | Scheme `(23)`–`(24)`, Remark 3.3, Lemma 3.1, Theorem 3.3, Remark 3.4(i)–(ii) | `Adaptive.lean` | `adaptiveHalpernIter`, `adaptivePhi`, `adaptivePhi_ge_add`, `norm_sub_adaptiveHalpernIter_sq_le`, `norm_sub_adaptiveHalpernIter_le`, `exists_adaptiveHalpernIter_lieder_rate_tight`, `exists_fixedPoint_tendsto_adaptiveHalpernIter` |
