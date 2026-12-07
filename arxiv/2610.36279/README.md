# Boundary and Interior of Root Sets of Power Series (`arXiv:2610.36279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Kewarth, *Boundary and Interior of Root Sets of Power Series*
(`arXiv:2610.36279v1`). All definitions, lemmas, propositions, corollaries, and main theorems
(Theorems 1.1, 1.2, and 1.3) in `Interiorpts.tex` are formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2610_36279`.

## Formalization Notes

Source: Jacob Kewarth, *Boundary and Interior of Root Sets of Power Series* (`arXiv:2610.36279`, `Interiorpts.tex`).

None.

## Source & Attribution

- **Title**: *Boundary and Interior of Root Sets of Power Series*
- **Author(s)**: Jacob Kewarth
- **Copyright**: Copyright © 2026 Jacob Kewarth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36279v1 (`arXiv:2610.36279v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every definition, construction, lemma, proposition, corollary, and theorem
  in `Interiorpts.tex` (Sections 1–6) is formalized on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers, including the characterization of connectedness
  of the self-similar attractors $A_{\lambda, M}$, Solomyak's annulus containment
  $\{(M + 1)^{-1/2} \le |\lambda| < 1\} \subseteq \mathcal{M}_M$, Schief's neighbor-count Open Set
  Condition criterion, and the three main theorems of the paper.

## Module Map

- [`Papers/arxiv_2610_36279.lean`](Papers/arxiv_2610_36279/): Umbrella module re-exporting all
  formalized declarations.
- [`Defs.lean`](Papers/arxiv_2610_36279/Defs.lean): Coefficient and digit alphabets $E_M$ and $T_M$, power series and
  derivative series on $\mathbb{D}$, polynomial truncations, the root set $\mathcal{M}_M$, its
  relative boundary $\partial \mathcal{M}_M$ in $\mathbb{D}$, the affine IFS maps
  $f_{s, \lambda}(z) = \lambda z + s$, the attractors $A_{\lambda, M}$, and the difference sets
  $D_{\lambda, M} = A_{\lambda, M} - A_{\lambda, M}$.
- [`Preliminaries.lean`](Papers/arxiv_2610_36279/Preliminaries.lean): Zero planar Lebesgue measure of $A_{\lambda, M}$
  for $|\lambda| < (M + 1)^{-1/2}$ (Lemma 2.2), simplicity of nonreal roots in
  $\{|\lambda| \le (M + 1)^{-1/2}\}$ via Jensen's formula and Parseval's identity (Lemma 2.3),
  Hausdorff Lipschitz continuity of $\lambda \mapsto A_{\lambda, M}$ (Lemma 2.4), and equivalence
  between connectedness of $A_{\lambda, M}$ and $\lambda \in \mathcal{M}_M$.
- [`Annulus.lean`](Papers/arxiv_2610_36279/Annulus.lean): Containment of the annulus
  $(M + 1)^{-1/2} \le |\lambda| < 1$ in $\mathcal{M}_M$ (Lemma 2.1) and the resulting upper bound
  $|\lambda| \le (M + 1)^{-1/2}$ on $\partial \mathcal{M}_M$.
- [`DifferenceSets.lean`](Papers/arxiv_2610_36279/DifferenceSets.lean): Planar curve-shift intersection (Lemma 3.1),
  rectangular separation for compact connected sets (Lemma 3.2), Hausdorff-limit line-section
  convexity (Lemma 3.3), nonempty interior from connected line sections (Lemma 3.4), and locally
  uniform balls around $0$ inside $D_{\eta, M}$ (Proposition 3.5 and Corollary 3.6).
- [`InteriorCriterion.lean`](Papers/arxiv_2610_36279/InteriorCriterion.lean): Rouché-based criterion showing that
  near-roots of polynomials $P(z) = 1 + \sum_{j=1}^N p_j z^j$ ($p_j \in E_M$) with bounded-below
  derivative near compact sets of empty-interior attractors lie in $\mathrm{int}\,\mathcal{M}_M$
  (Proposition 4.1).
- [`SeparationEstimates.lean`](Papers/arxiv_2610_36279/SeparationEstimates.lean): Uniform derivative lower bound near
  roots (Lemma 4.2), polynomial separation bounds on compact empty-interior boundary sets
  (Proposition 4.3) and on all nonreal boundary parameters $\lambda \in \partial \mathcal{M}_M
  \setminus \mathbb{R}$ (Theorem 4.4), and **Theorem 1.1** (`mem_interior_rootSet_of_poly_root`):
  every nonreal root in $\mathcal{M}_M$ of a polynomial $1 + \sum_{j=1}^N p_j z^j$ with
  $p_j \in E_M$ is an interior point of $\mathcal{M}_M$.
- [`HausdorffDimension.lean`](Papers/arxiv_2610_36279/HausdorffDimension.lean): Uniform lower bound for polynomials with
  leading coefficient $d \ge 2$ when $M \ge 2$ (Lemma 5.1), and positive finite
  $s(\lambda)$-dimensional Hausdorff measure, Hausdorff dimension $\dim_H(A_{\lambda, M}) =
  s(\lambda)$, and the Open Set Condition under polynomial separation bounds (Lemma 5.2).
- [`BoundaryMeasure.lean`](Papers/arxiv_2610_36279/BoundaryMeasure.lean): Accumulation of interior balls around degree-$N$
  polynomial roots near subcritical nonreal boundary points (Lemma 6.1), **Theorem 1.3**
  (`volume_boundaryM_eq_zero`: $\partial \mathcal{M}_M$ has planar Lebesgue measure zero), and
  **Theorem 1.2** (`hausdorffMeasure_and_dimH_and_osc_of_mem_boundaryM`: positive finite
  Hausdorff measure, $\dim_H(A_{\lambda, M}) = s(\lambda)$, and the Open Set Condition for all
  $\lambda \in \partial \mathcal{M}_M \setminus \mathbb{R}$).

## Main Theorems

| Paper reference | Lean declaration | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (`intthm`) | `Papers.arxiv_2610_36279.mem_interior_rootSet_of_poly_root` | `SeparationEstimates.lean` |
| Theorem 1.2 (`hthm`) | `Papers.arxiv_2610_36279.hausdorffMeasure_and_dimH_and_osc_of_mem_boundaryM` | `BoundaryMeasure.lean` |
| Theorem 1.3 (`thm3`) | `Papers.arxiv_2610_36279.volume_boundaryM_eq_zero` | `BoundaryMeasure.lean` |
| Lemma 2.1 (`annuluslemma`) | `Papers.arxiv_2610_36279.mem_rootSet_of_inv_sqrt_le_norm` | `Annulus.lean` |
| Lemma 2.2 (`zeroarealemma`) | `Papers.arxiv_2610_36279.volume_attractorSet_eq_zero` | `Preliminaries.lean` |
| Lemma 2.3 (`simplelemma`) | `Papers.arxiv_2610_36279.analyticOrderNatAt_evalSeries_eq_one` | `Preliminaries.lean` |
| Lemma 2.4 (`hlemma`) | `Papers.arxiv_2610_36279.hausdorffDist_attractorSet_le` | `Preliminaries.lean` |
| Lemma 3.1 (`gammalemma`) | `Papers.arxiv_2610_36279.exists_inter_add_real_of_im_gt` | `DifferenceSets.lean` |
| Lemma 3.2 (`squarelemma`) | `Papers.arxiv_2610_36279.not_mem_both_of_disjoint_rect` | `DifferenceSets.lean` |
| Lemma 3.3 (`convexlemma`) | `Papers.arxiv_2610_36279.ordConnected_line_inter_of_tendsto_hausdorffDist` | `DifferenceSets.lean` |
| Lemma 3.4 (`intlemma`) | `Papers.arxiv_2610_36279.nonempty_interior_attractorSet_of_line_connected` | `DifferenceSets.lean` |
| Proposition 3.5 (`prop1`) | `Papers.arxiv_2610_36279.exists_ball_subset_differenceSet_nhds` | `DifferenceSets.lean` |
| Corollary 3.6 (`cor1`) | `Papers.arxiv_2610_36279.exists_ball_subset_differenceSet_compact` | `DifferenceSets.lean` |
| Proposition 4.1 (`intprop`) | `Papers.arxiv_2610_36279.exists_mem_interior_rootSet_of_near_compact` | `InteriorCriterion.lean` |
| Lemma 4.2 (`ktlemma`) | `Papers.arxiv_2610_36279.exists_derivSeries_ge_of_norm_evalSeries_le` | `SeparationEstimates.lean` |
| Proposition 4.3 (`boundryprop`) | `Papers.arxiv_2610_36279.exists_poly_lower_bound_of_interior_empty` | `SeparationEstimates.lean` |
| Theorem 4.4 (`separationthm`) | `Papers.arxiv_2610_36279.exists_poly_lower_bound_of_mem_boundaryM` | `SeparationEstimates.lean` |
| Lemma 5.1 (`BGhelp`) | `Papers.arxiv_2610_36279.exists_pos_le_norm_eval_coeffPoly_of_two_le` | `HausdorffDimension.lean` |
| Lemma 5.2 (`BGlemma`) | `Papers.arxiv_2610_36279.hausdorffMeasure_and_dimH_and_osc_of_poly_lower_bound` | `HausdorffDimension.lean` |
| Lemma 6.1 (`m0lemma`) | `Papers.arxiv_2610_36279.exists_ball_subset_interior_rootSet_near_boundary` | `BoundaryMeasure.lean` |
