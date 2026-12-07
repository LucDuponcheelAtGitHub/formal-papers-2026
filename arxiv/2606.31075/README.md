# Random Partition for Tokushige's $r$-Wise Intersecting Conjecture (`arXiv:2606.31075v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Yongjiang Wu and Lihua Feng's resolution of Tokushige's $r$-wise intersecting conjecture for
non-uniform $\mathbf{p}$-biased product measures on finite Boolean cubes.

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Random partition for Tokushige's $r$-wise intersecting conjecture*
- **Author(s)**: Yongjiang Wu, Lihua Feng (School of Mathematics and Statistics, HNP-LAMA, Central
  South University, Changsha, China)
- **Copyright**: Copyright © 2026 Yongjiang Wu, Lihua Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31075 (`arXiv:2606.31075v1`, submitted `2026-06-30`,
  arXiv math.CO (2026), `Tokushige_srwise.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2606_31075.lean` and
  `Papers/arxiv_2606_31075/*.lean`) and companion `README.md` is an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, and theorem in Sections 1–4 of `arXiv:2606.31075v1` is
proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2606_31075`:

- **Main Theorem**: For $r \ge 3$ and probabilities $1 > p_1 \ge \cdots \ge p_n > 0$
  (with $p_i = 0$ for $i > n$) satisfying $p_{r+1} < \frac{r - 1}{r}$, every $r$-wise intersecting
  family $\mathcal{A} \subseteq 2^{[n]}$ satisfies $\mu_{\mathbf{p}}(\mathcal{A}) \le p_1$
  (`Papers.arxiv_2606_31075.vecBiasedMeasure_le_first_of_padProb_lt`), with equality if and only
  if $\mathcal{A} = \mathcal{S}_i$ is a principal star at a coordinate $i$ with $p_i = p_1$
  (`Papers.arxiv_2606_31075.vecBiasedMeasure_eq_first_iff_exists_starSet`), alongside
  coordinate-free formulations on arbitrary `Fintype` ground sets
  (`Papers.arxiv_2606_31075.vecBiasedMeasure_le_of_card_ge_critical_le`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_eq_iff_exists_starSet_of_card_ge_critical_le`).
- **Tokushige's 2022 Theorem**: Both the upper bound and star equality rigidity
  under $p_2 < \frac{r - 1}{r}$ (`Papers.arxiv_2606_31075.tokushige_vecBiasedMeasure_le_first`,
  `Papers.arxiv_2606_31075.tokushige_vecBiasedMeasure_eq_first_iff`) are proved under standard
  Lean axioms.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module | Key Declarations (in `Papers.arxiv_2606_31075`) |
|:--- |:--- |:--- |:--- |
| Sections 1 & 2 | $\mu_{\mathbf{p}}$, $r$-wise $t$-intersecting, $r$-cross-intersecting, stars $\mathcal{S}_i$, upsets $\mathcal{A}^\uparrow$ | `Papers/arxiv_2606_31075/Defs.lean` | `vecBiasedMeasure`, `IsRWiseTIntersecting`, `IsRWiseIntersecting`, `IsRCrossIntersecting`, `starSet`, `vecBiasedMeasure_starSet`, `upset` |
| Section 2 | Lemma 2.1, Lemma 2.2 | `Papers/arxiv_2606_31075/AdditiveBound.lean` | `IsRWiseIntersecting.upset`, `vecBiasedMeasure_le_upset`, `coordSliceZero`, `coordSliceOne`, `vecBiasedMeasure_lt_update_iff_coordSlice_ne`, `sum_vecBiasedMeasure_le_sub_one_of_isRCrossIntersecting` |
| Sections 1 & 4 | Subcritical ($p_1 < p_*$) and critical ($p_1 = p_*$) regimes | `Papers/arxiv_2606_31075/Subcritical.lean` | `unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting`, `vecBiasedMeasure_le_of_forall_lt_critical`, `exists_eq_starSet_of_forall_lt_critical_eq`, `exists_eq_starSet_of_forall_le_critical_eq` |
| Section 3 | Slicing `\eqref{eq:slice-measure}`, Lemma 3.1, Lemma 3.2 | `Papers/arxiv_2606_31075/TailSlicing.lean` | `tailSection`, `tailWeight`, `sliceProbVec`, `vecBiasedMeasure_sliceProbVec`, `sum_tailWeight_le_sub_one_of_inf_eq_empty`, `exists_finpartition_prob_eq` |
| Section 3 | Proposition 3.3 | `Papers/arxiv_2606_31075/SupercriticalSlice.lean` | `vecBiasedMeasure_sliceProbVec_le_sub`, `vecBiasedMeasure_sliceProbVec_le`, `tailWeight_top_eq_one_of_vecBiasedMeasure_sliceProbVec_eq`, `tailSection_top_eq_univ_of_vecBiasedMeasure_sliceProbVec_eq` |
| Section 4 | Lemma 4.1 | `Papers/arxiv_2606_31075/Collapse.lean` | `highSupport`, `isRWiseIntersecting_highSupport`, `highSupport_eq_insert_image_erase`, `exists_mem_subset_starSet_of_vecBiasedMeasure_sliceProbVec_eq` |
| Sections 1 & 4 | Theorem 1.2, Theorem 1.1, sharpness witnesses | `Papers/arxiv_2606_31075/MainTheorem.lean` | `vecBiasedMeasure_le_of_card_ge_critical_le`, `vecBiasedMeasure_eq_iff_exists_starSet_of_card_ge_critical_le`, `padProb`, `vecBiasedMeasure_le_first_of_padProb_lt`, `vecBiasedMeasure_eq_first_iff_exists_starSet`, `tokushige_vecBiasedMeasure_le_first`, `tokushige_vecBiasedMeasure_eq_first_iff`, `exists_multi_supercritical_witness_fin_five` |
