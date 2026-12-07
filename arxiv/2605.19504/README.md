# Formalization of *A regularity result for $BV^{\mathcal{A}}(\Omega)$* (`arXiv:2605.19504`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jakob Deutsch and Samuele Riccò, *A regularity result for $BV^{\mathcal{A}}(\Omega)$* (`arXiv:2605.19504`, compiled source `name_clean_180526_v1.tex`).

## Scope & Status

All proofs in `Papers/arxiv_2605_19504/` are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

This formalization proves all sound definitions, equivalences, propositions, and lemmas in Sections 2 and 3 (Definitions 2.1–2.3, Lemma 2.4, both converse counterexamples for Remark 2.5, Definition 2.6, Proposition 2.7 generalized to arbitrary first-order operators, Definition 3.1, identity (3.3), Lemma 3.2, Lemma 3.3, and the valid 2D core of Lemma 3.4), and formally **disproves** two key structural lemmas in Section 3—Lemma 3.4 (`lem:polarization`) and the nondegenerate form of Lemma 3.5 (`lem:directional_spectrum_surjectivity_projections`)—under all standing and local hypotheses. Downstream results whose proofs in the paper rely on those lemmas (Lemma 4.1, Theorem 4.2, Theorem 5.1, and Theorem 1.1) are omitted. See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_19504.lean` | Top-level export module for all five submodules |
| `Papers/arxiv_2605_19504/Defs.lean` | `HomogeneousPDO`, `FirstOrderPDO`, principal symbols, constant rank (Def. 2.1), $\mathbb{R}$-/$\mathbb{C}$-ellipticity (Def. 2.2), algebraic mixing `(m)` (Def. 2.3), distributional action `applyDist`, total variation `totalVariationOn`, `MemBVA` ($BV^{\mathcal{A}}(\Omega; V)$), `directionalSpectrum` (Def. 2.6), `rankOneVectors`, `imageSubspace`, and `IsRankOne` (Def. 3.1) |
| `Papers/arxiv_2605_19504/Ellipticity.lean` | Quantitative lower-bound characterizations of $\mathbb{R}$- and $\mathbb{C}$-ellipticity (Def. 2.2), Lemma 2.4 (`lmm:ellipticities`), and both converse counterexamples for Remark 2.5 (`cauchyRiemannPDO` and `traceFreeSymGradPDO`) |
| `Papers/arxiv_2605_19504/Slicing.lean` | 1D slices `sliceSet`/`sliceFun`, directional derivative identity, Proposition 2.7 (`prop:slicing_theory`, generalized without ellipticity or mixing), and non-vacuity of `MemBVA` |
| `Papers/arxiv_2605_19504/RankOne.lean` | Identity (3.3), Lemma 3.2 (`lem:injectivity_of_pullback_and_2d_property`), Lemma 3.3 (rank-one $\iff$ mixing), and the positive 2D polarization theorem `polarization_of_finrank_two` |
| `Papers/arxiv_2605_19504/Refutation.lean` | Counterexample operators `counterexamplePDO` and `transposeCounterexamplePDO`, standing-hypothesis non-vacuity, disproofs of Lemma 3.4 and nondegenerate Lemma 3.5, and triviality of literal projection surjectivity |

## Source & Attribution

- **Title**: *A regularity result for $BV^{\mathcal{A}}(\Omega)$*
- **Author(s)**: Jakob Deutsch, Samuele Riccò
- **Copyright**: Copyright © 2026 Jakob Deutsch, Samuele Riccò (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19504 (`arXiv:2605.19504v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Jakob Deutsch, Samuele Riccò, *A regularity result for $BV^{\mathcal{A}}(\Omega)$* (`arXiv:2605.19504`, compiled source `name_clean_180526_v1.tex`).

### 1. Lemma 3.4 (`lem:polarization`, `name_clean_180526_v1.tex:415-421`)

**Compiled statement.** Let $\mathcal{A}$ be a first-order homogeneous elliptic operator satisfying the rank-one property. If $(\xi, e), (\eta, f) \in \partial\sigma(\mathcal{A})$, then there exists $\gamma \in \mathbb{R} \setminus \{0\}$ such that $(\xi + \lambda \eta, e + \gamma \lambda f) \in \partial\sigma(\mathcal{A})$ for every $\lambda \in \mathbb{R}$.

**Issue.** The statement is false for $n \ge 3$ (even when $\mathcal{A}$ is $\mathbb{C}$-elliptic, satisfies both the rank-one property and algebraic mixing `(m)`, has full active image $W_{\mathcal{A}} = W$, and $(\xi, e), (\eta, f)$ are linearly independent unit-norm pairs in the nondegenerate directional spectrum $\partial\sigma^\times(\mathcal{A})$). In the paper's proof (`name_clean_180526_v1.tex:424`), Lemma 3.2(ii) yields the rank-one property for the restricted operator $\widetilde{\mathcal{A}}$ on $\Pi = \mathrm{Span}\{\xi, \eta\}$ and $\widetilde{V} = \mathrm{Span}\{e, f\}$, and the 2D argument indeed gives polarization inside $\partial\sigma(\widetilde{\mathcal{A}})$ (formalized in `Papers.arxiv_2605_19504.FirstOrderPDO.polarization_of_finrank_two`). However, elements of $\partial\sigma(\widetilde{\mathcal{A}})$ need not lift to $\partial\sigma(\mathcal{A})$, because the corresponding functional $w^* \in W^*$ need not annihilate $\mathbb{A}(\zeta)v$ for directions $\zeta \notin \Pi$.

**Counterexample.** Consider the first-order constant-coefficient operator $\mathcal{A} : \mathcal{D}'(\mathbb{R}^3; \mathbb{R}^2) \to \mathcal{D}'(\mathbb{R}^3; \mathbb{R}^4)$ (`Papers.arxiv_2605_19504.counterexamplePDO`) with principal symbol
$$
\mathbb{A}(\xi_1, \xi_2, \xi_3)(v_1, v_2) = (\xi_1 v_2,\; \xi_1 v_1 - \xi_2 v_2,\; \xi_2 v_1 - \xi_3 v_2,\; \xi_3 v_1).
$$
This operator is $\mathbb{C}$-elliptic (and hence $\mathbb{R}$-elliptic), has $W_{\mathcal{A}} = \mathbb{R}^4$, and satisfies both the rank-one property and the algebraic mixing condition `(m)` (its rank-one functionals include $(1,0,0,0)$, $(0,0,0,1)$, $(1,1,-1,1)$, and $(-1,1,1,1)$, which form a basis of $(\mathbb{R}^4)^*$). The unit-norm pairs $(e_1, e_2^*)$ and $(e_3, e_1^*)$ belong to $\partial\sigma^\times(\mathcal{A})$ and have linearly independent direction and dual components (`Papers.arxiv_2605_19504.counterexamplePDO_standing_hypotheses_nonvacuous`). Yet at $\lambda = 1$, for every $\gamma \in \mathbb{R}$, $(e_1 + e_3, e_2^* + \gamma e_1^*) \notin \partial\sigma(\mathcal{A})$ (`Papers.arxiv_2605_19504.counterexamplePDO_polarization_fails`). Indeed, any witnessing functional $w^* \in (\mathbb{R}^4)^*$ satisfies
$$
w^*(e_3) = w^*(\mathbb{A}(e_2)e_1) = \langle e_1 + e_3, e_2 \rangle (e_2^* + \gamma e_1^*)(e_1) = 0,
$$
and therefore
$$
0 = -w^*(e_3) = w^*(\mathbb{A}(e_3)e_2) = \langle e_1 + e_3, e_3 \rangle (e_2^* + \gamma e_1^*)(e_2) = 1 \cdot 1 = 1,
$$
a contradiction.

**Formal disproofs (under standard Lean axioms).**
- `Papers.arxiv_2605_19504.counterexamplePDO_standing_hypotheses_nonvacuous`
- `Papers.arxiv_2605_19504.counterexamplePDO_polarization_fails`
- `Papers.arxiv_2605_19504.refute_lemma_polarization`
- `Papers.arxiv_2605_19504.refute_lemma_polarization_literal`

### 2. Lemma 3.5 (`lem:directional_spectrum_surjectivity_projections`, `name_clean_180526_v1.tex:447-449`)

**Compiled statement.** Let $\mathcal{A}$ be a first-order homogeneous elliptic operator satisfying the rank-one property. Then $P_{\mathbb{R}^n}(\partial\sigma(\mathcal{A})) = \mathbb{R}^n$ and $P_{V^*}(\partial\sigma(\mathcal{A})) = V^*$.

**Issue.** Two distinct readings arise from Definition 2.6 (`name_clean_180526_v1.tex:272-278`):
1. Under the literal wording of Definition 2.6, where $w^* = 0$ is permitted, every $(\xi, 0)$ and $(0, v^*)$ lies in $\partial\sigma(\mathcal{A})$, making both projections trivially surjective for *every* first-order operator without any ellipticity or rank-one hypothesis (`Papers.arxiv_2605_19504.literal_directionalSpectrum_proj_surjective_trivial`).
2. Downstream proofs in the paper invoke Lemma 3.5 in its nondegenerate form, requiring nonzero partners: in Lemma 4.1 (`name_clean_180526_v1.tex:492`), given $\xi \in \mathbb{S}^{n-1}$ to obtain $v^* \in V^*$ with $|v^*| = 1$ and $(\xi, v^*) \in \partial\sigma(\mathcal{A})$, and given unit dual vectors $w_i^* \in V^*$ to obtain $\xi_i \in \mathbb{S}^{n-1}$ with $(\xi_i, w_i^*) \in \partial\sigma(\mathcal{A})$; and in Theorem 1.1 (`name_clean_180526_v1.tex:762, 852`), to obtain $(\xi, v^*) \in \partial\sigma(\mathcal{A})$ with $|w^*| = 1$ and basis dual vectors $v_i^*$. This nondegenerate surjectivity is false on both projections:
   - **Domain projection:** For `counterexamplePDO` ($\mathbb{R}^3 \times \mathbb{R}^2 \to \mathbb{R}^4$), any $(e_2, v^*) \in \partial\sigma(\mathcal{A})$ forces $v^* = 0$ (`Papers.arxiv_2605_19504.counterexamplePDO_fst_nondegenerate_misses_e1`), refuting domain-side nondegenerate projection surjectivity (`Papers.arxiv_2605_19504.refute_lemma_surjectivity_proj_domain`).
   - **Dual projection:** For the transposed operator `transposeCounterexamplePDO` ($\mathbb{R}^2 \times \mathbb{R}^3 \to \mathbb{R}^4$) with symbol $\mathbb{A}(\xi_1, \xi_2)(v_1, v_2, v_3) = (\xi_2 v_1, \xi_1 v_1 - \xi_2 v_2, \xi_1 v_2 - \xi_2 v_3, \xi_1 v_3)$—which is likewise $\mathbb{C}$-elliptic, $\mathbb{R}$-elliptic, rank-one, and algebraically mixing—any $(\xi, e_2^*) \in \partial\sigma(\mathcal{A})$ forces $\xi = 0$ (`Papers.arxiv_2605_19504.transposeCounterexamplePDO_snd_nondegenerate_misses_e1`), refuting dual-side nondegenerate projection surjectivity (`Papers.arxiv_2605_19504.refute_lemma_surjectivity_proj_dual`).

### 3. Downstream Impact

The paper's proofs of Lemma 4.1 (`lem:translation_lemma`, `name_clean_180526_v1.tex:461-526`), Theorem 4.2 (`thm:compactness`, `name_clean_180526_v1.tex:530-568`), Theorem 5.1 (`thm:local_reg`, `name_clean_180526_v1.tex:596-689`), and Theorem 1.1 (`thm:DR`, `name_clean_180526_v1.tex:175-178, 697-857`) rely directly on Lemma 3.4 and the nondegenerate form of Lemma 3.5 (with Theorem 4.2 invoking Lemma 4.1, Theorem 5.1 invoking Theorem 4.2, and Theorem 1.1 invoking Theorem 5.1, Lemma 3.4, and Lemma 3.5). Because these two lemmas do not hold as stated in general dimension, those four downstream results are not formalized here.
