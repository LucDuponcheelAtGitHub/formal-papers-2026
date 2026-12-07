# Algebraic Maximal Numerical Range and its Preservers of Triple Products on $C^*$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Title**: *Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras*
- **Authors**: Yongqi Fan, Xiaofei Qi, Jinchuan Hou
- **Source**: `arXiv:2607.12623v1` ([https://arxiv.org/abs/2607.12623](https://arxiv.org/abs/2607.12623))

## Source & Attribution

- **Title**: *Algebraic Maximal Numerical Range and its preservers of Triple Products on $C^*$-Algebras*
- **Author(s)**: Yongqi Fan, Xiaofei Qi, Jinchuan Hou
- **Copyright**: Copyright © 2026 Yongqi Fan, Xiaofei Qi, Jinchuan Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12623 (`arXiv:2607.12623`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, and corollaries of Sections 1–3
of `arXiv:2607.12623` (Section 1, Propositions 2.1–2.7, Theorems 3.1–3.4, and Corollary) completely
and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No
custom axioms or external megatheorems are used.

## Module Structure

- `Papers/arxiv-2607.12623.lean` — Umbrella module re-exporting all sections.
- `Papers/arxiv-2607.12623/Basic.lean` — Maximal states $\mathcal{S}_{\max}(a)$, algebraic maximal
  numerical range $V_0(a)$, algebraic maximal numerical radius $v_0(a)$, Stampfli's operator
  maximal numerical range $W_0(T)$ and $w_0(T)$, coincidence $V_0(T) = W_0(T)$ and $v_0(T) = w_0(T)$
  on Hilbert spaces, the $2 \times 2$ Jordan shift witness, and pure-state excision
  (Proposition 2.1).
- `Papers/arxiv-2607.12623/Properties.lean` — Excising-net Hausdorff convergence
  (Proposition 2.2), product separation $V_0(ax) = V_0(bx) \implies a = b$ (Proposition 2.3),
  extreme quadratic eigenvectors (Proposition 2.4), self-adjointness of involutions with
  $V_0(a) \ne \{0\}$ (Proposition 2.5), Benabdi's formula $V_0(a) = \mathrm{co}(\sigma_n(a))$
  for hyponormal and positive elements (Proposition 2.6), and sequential upper semicontinuity
  (Proposition 2.7).
- `Papers/arxiv-2607.12623/Multiplicative.lean` — Multiplicativity of surjective triple-product and
  $n \ge 3$-tuple product $V_0$-preservers (Theorems 3.1 and 3.2), center preservation, central
  idempotent self-adjointness, $\mathbb{C}$-homogeneity, projection preservation, closed-graph
  continuity, and upgrade to $*$-isomorphisms under real rank zero.
- `Papers/arxiv-2607.12623/Preservers.lean` — Characterization of surjective triple-product
  $V_0$-preservers on concrete von Neumann algebras without Type $\mathrm{I}_1$ central summands
  (Theorem 3.3), unital prime $C^*$-algebras of real rank zero (Theorem 3.4), and factor von
  Neumann algebras (Corollary), together with concrete intended-domain witnesses.

## Source Correspondence

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1 ($V_0, v_0, W_0, w_0$, Stampfli $V_0 = W_0$) | `Papers.arxiv_2607_12623.CStarAlgebra.maxStateSet`, `Papers.arxiv_2607_12623.CStarAlgebra.algMaxNumericalRange`, `Papers.arxiv_2607_12623.CStarAlgebra.algMaxNumericalRadius`, `Papers.arxiv_2607_12623.ContinuousLinearMap.maxNumericalRange`, `Papers.arxiv_2607_12623.ContinuousLinearMap.maxNumericalRadius`, `Papers.arxiv_2607_12623.ContinuousLinearMap.algMaxNumericalRange_eq_maxNumericalRange`, `Papers.arxiv_2607_12623.ContinuousLinearMap.algMaxNumericalRadius_eq_maxNumericalRadius`, `Papers.arxiv_2607_12623.ContinuousLinearMap.maxNumericalRange_eq_of_finiteDimensional`, `Papers.arxiv_2607_12623.ContinuousLinearMap.maxNumericalRange_jordanShiftFinTwo` | `Basic.lean` |
| Proposition 2.1 | `Papers.arxiv_2607_12623.CStarAlgebra.exists_excising_net_of_pureState` | `Basic.lean` |
| Proposition 2.2 | `Papers.arxiv_2607_12623.CStarAlgebra.algMaxNumericalRange_tendsto_singleton_of_isExcisingNet`, `Papers.arxiv_2607_12623.CStarAlgebra.exists_excising_net_tendsto_hausdorffDist_algMaxNumericalRange` | `Properties.lean` |
| Proposition 2.3 | `Papers.arxiv_2607_12623.CStarAlgebra.eq_of_algMaxNumericalRange_mul_eq` | `Properties.lean` |
| Proposition 2.4 | `Papers.arxiv_2607_12623.ContinuousLinearMap.apply_eq_smul_of_le_smul_one_of_inner_eq` | `Properties.lean` |
| Proposition 2.5 | `Papers.arxiv_2607_12623.CStarAlgebra.isSelfAdjoint_of_sq_eq_one_of_algMaxNumericalRange_ne_singleton_zero` | `Properties.lean` |
| Proposition 2.6 | `Papers.arxiv_2607_12623.CStarAlgebra.IsHyponormal`, `Papers.arxiv_2607_12623.CStarAlgebra.spectralNormSet`, `Papers.arxiv_2607_12623.CStarAlgebra.IsHyponormal.algMaxNumericalRange_eq_convexHull_spectralNormSet`, `Papers.arxiv_2607_12623.CStarAlgebra.algMaxNumericalRange_of_nonneg` | `Properties.lean` |
| Proposition 2.7 | `Papers.arxiv_2607_12623.CStarAlgebra.mem_algMaxNumericalRange_of_tendsto` | `Properties.lean` |
| Theorem 3.1 | `Papers.arxiv_2607_12623.CStarAlgebra.triple_preserver_bijective_mul` | `Multiplicative.lean` |
| Theorem 3.2 | `Papers.arxiv_2607_12623.CStarAlgebra.prod_preserver_bijective_mul` | `Multiplicative.lean` |
| Theorem 3.3 | `Papers.arxiv_2607_12623.VonNeumannAlgebra.triple_preserver_iff` | `Preservers.lean` |
| Theorem 3.4 | `Papers.arxiv_2607_12623.CStarAlgebra.prime_realRankZero_triple_preserver_iff` | `Preservers.lean` |
| Corollary (Section 3) | `Papers.arxiv_2607_12623.VonNeumannAlgebra.factor_triple_preserver_iff` | `Preservers.lean` |

## Intended-Domain Witnesses

- `Papers.arxiv_2607_12623.ContinuousLinearMap.exists_ne_zero_maxNumericalRadius_eq_zero`: the $2 \times 2$ nilpotent Jordan
  shift has norm $1$ while $W_0(T) = \{0\}$ and $w_0(T) = 0$.
- `Papers.arxiv_2607_12623.VonNeumannAlgebra.triple_preserver_witness_nonfactor_blockTwoByTwo`: non-factor block-diagonal
  algebra `Papers.arxiv_2607_12623.VonNeumannAlgebra.blockTwoByTwo` ($M_2(\mathbb{C}) \oplus M_2(\mathbb{C})$ on
  `EuclideanSpace ℂ (Fin 4)`), verified to be non-factor with no Type $\mathrm{I}_1$ central
  summands, exhibiting a non-scalar central cube root of unity $u = p_0 + \omega (1 - p_0) \notin
  \mathbb{C} \cdot 1$ inducing a surjective triple-product $V_0$-preserver.
- `Papers.arxiv_2607_12623.VonNeumannAlgebra.triple_preserver_witness_top_euclideanSpace_two`: noncommutative factor
  `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`.
- `Papers.arxiv_2607_12623.VonNeumannAlgebra.factor_triple_preserver_witness_top_complex`: $1$-dimensional factor
  `⊤ : VonNeumannAlgebra ℂ`.
- `Papers.arxiv_2607_12623.CStarAlgebra.prime_realRankZero_triple_preserver_witness_cstarMatrix_two` and
  `Papers.arxiv_2607_12623.CStarAlgebra.prime_realRankZero_triple_preserver_witness_complex`: noncommutative and
  $1$-dimensional prime real-rank-zero $C^*$-algebras `CStarMatrix (Fin 2) (Fin 2) ℂ` and `ℂ`.
