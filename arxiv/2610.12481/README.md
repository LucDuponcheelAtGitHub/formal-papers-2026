# Quasi-Derivations of Block Lie Algebras $\mathcal{B}(q)$ (`arXiv:2610.12481v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2610.12481v2` (`QdBq.tex`) inside
`namespace Papers.arxiv_2610_12481`. All compiled definitions, lemmas, propositions, theorems,
corollaries, and remarks in the source paper are formalized and machine-checked under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quasi-derivations of Block Lie algebras $\mathcal{B}(q)$*
- **Author(s)**: Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina Shermatova
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.12481 (`arXiv:2610.12481v2`); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For $q \in \mathbb{C}$, the Block Lie algebra $\mathcal{B}(q)$ has $\mathbb{C}$-basis
$\{L_{m,i} \mid m, i \in \mathbb{Z}\}$ and Lie bracket
$$[L_{m,i}, L_{n,j}] = \big(n(i+q) - m(j+q)\big) L_{m+n, i+j}.$$
Following Leger and Luks, a linear map $f \in \mathrm{End}_{\mathbb{C}}(\mathcal{B}(q))$ is a
*quasi-derivation* if there exists $f' \in \mathrm{End}_{\mathbb{C}}(\mathcal{B}(q))$ such that
$[f(x), y] + [x, f(y)] = f'([x, y])$ for all $x, y \in \mathcal{B}(q)$.

The formalization establishes:

1. **Main Theorem & Theorems 8–10** (`qder_blockLie_eq_directSum`,
   `qder_blockLie_zero_eq_directSum`, `qder_blockLie_not_int_eq_directSum`,
   `qder_blockLie_int_ne_zero_eq_directSum`): for every $q \in \mathbb{C}$, the Lie algebra
   $\mathfrak{QDer}(\mathcal{B}(q))$ decomposes as the internal direct sum (`iSupIndep`)
   $$\mathfrak{QDer}(\mathcal{B}(q)) =
     \langle \mathrm{ad}_{L_{d,k}} \mid d \neq 0,\ k \in \mathbb{Z} \rangle \oplus
     \langle \mathrm{id} \rangle \oplus
     \langle p_k \mid k \in \mathbb{Z} \rangle \oplus
     \langle h_{d,k} \mid d, k \in \mathbb{Z} \rangle \oplus
     \mathrm{Ann}^{Q}(\mathcal{B}(q)),$$
   where $p_k(L_{m,i}) = (i+q) L_{m, k+i-1}$, $h_{d,k}(L_{m,i}) = m L_{d+m-1, k+i}$, and
   $\mathrm{Ann}^{Q}(\mathcal{B}(q)) = \mathrm{Hom}_{\mathbb{C}}(\mathcal{B}(q),
   \mathrm{Ann}(\mathcal{B}(q)))$ vanishes for $q \notin \mathbb{Z}$ and consists of arbitrary
   formal sums $\sum_{d,k \in \mathbb{Z}} \sigma_{d,k} g_{d,k}$ for $q \in \mathbb{Z}$.
2. **Derivations & $\delta$-derivations** (`der_blockLie_zero_eq_directSum`,
   `der_blockLie_int_ne_zero_eq_directSum`, `der_blockLie_not_int_eq_directSum`,
   `half_deltaDerivation_blockLie_not_int`, `half_deltaDerivation_blockLie_int`,
   `not_isNontrivialDeltaDerivation_of_not_int`,
   `mem_span_mapD5_of_isNontrivialDeltaDerivation`,
   `mem_span_id_mapD5_of_isNontrivialDeltaDerivation`, and
   `deltaDerivationSpan_lt_qder_blockLie`): full descriptions of $\mathfrak{Der}(\mathcal{B}(q))$,
   $\mathfrak{Der}_{1/2}(\mathcal{B}(q))$, and $\mathfrak{Der}_{\delta}(\mathcal{B}(q))$ ($\delta
   \neq 0$), derived directly from the Main Theorem, together with `linearIndependent_D1_D2_D5`,
   `linearIndependent_D1_D3_D4_D5`, `linearIndependent_id_D5`, `witness_nontrivialDeltaDerivation`,
   strict inclusion $\mathfrak{Der}_{[\delta]}(\mathcal{B}(q)) \subsetneq \mathfrak{QDer}(\mathcal{B}(q))$,
   and `not_isDeltaDerivation_mapH_two_zero` / `mapH_two_zero_not_mem_derLieSubalgebra`.
3. **$\delta$-biderivations & transposed $\delta$-Poisson structures**
   (`nontrivialDeltaBiderivation_classification`,
   `nontrivialTransposedDeltaPoisson_classification`,
   `isNontrivialTransposedDeltaPoissonMul_canonicalTPMul`,
   `isNontrivialTransposedDeltaPoissonMul_smul_canonicalTPMul`,
   `nonempty_transposedPoissonEquiv_canonical`,
   `nonempty_transposedPoissonEquiv_of_isNontrivialTransposedDeltaPoissonMul`,
   `witness_corollaries`, `remark_delta_zero_half_not_int`,
   `remark_delta_zero_int_ne_zero_not_canonical`,
   `isEmpty_transposedPoissonEquiv_zero_idempotent_canonical`): for $\delta \notin \{0, 1\}$,
   $\mathcal{B}(q)$ admits no nontrivial $\delta$-biderivations or transposed $\delta$-Poisson
   structures when $q \notin \mathbb{Z}$, and up to `LieAlgebra.TransposedPoissonEquiv` admits a
   unique nontrivial transposed $\delta$-Poisson structure $L_{0,-2q} \cdot L_{0,-2q} = L_{0,-q}$
   when $q \in \mathbb{Z}$; at $\delta = 0$, explicit idempotent counterexamples demonstrate
   sharpness and non-isomorphism to scalar multiples of the canonical structure.

## Module Structure

- `Papers/arxiv_2610_12481.lean`: umbrella entry point re-exporting all six leaf modules.
- `Papers/arxiv_2610_12481/Defs.lean`: thin spine recalling general Lie-algebraic and transposed
  $\delta$-Poisson definitions (`derLieSubalgebra`, `innLieSubalgebra`, `gderLieSubalgebra`,
  `qderLieSubalgebra`, `deltaDerivationSpanSubmodule`, `centroidSubmodule`, `quasiCentroidSubmodule`,
  `annQSubmodule`, `IsNontrivialDeltaDerivation`, `IsDeltaBiderivation`,
  `IsNontrivialDeltaBiderivation`, `IsTransposedDeltaPoissonMul`,
  `IsNontrivialTransposedDeltaPoissonMul`) and Lemma 4 (`isDeltaDerivation_mulRight`,
  `not_isNontrivialTransposedDeltaPoissonMul_of_deltaDerivation_le_span_id`) from
  `PaperLib.Algebra.Lie.QuasiDerivation` and `PaperLib.Algebra.TransposedPoisson.DeltaPoisson`.
- `Papers/arxiv_2610_12481/BlockAlgebra.lean`: recalls the Block Lie algebra carrier
  `BlockLie R q` (`LieAlgebra.Block R q`), basis `basisL`, involution `blockNegLieEquiv`, center,
  and derived subalgebra from `PaperLib.Algebra.Lie.BlockAlgebra`, and defines standard maps
  `mapD1`–`mapD5`, `mapG`, `annQFromCoeff`, `mapP`, `mapPPrime`, `mapH`, `mapHPrime`, and
  Proposition 6 (`isQuasiDerivationWith_mapP`, `isQuasiDerivationWith_mapH`).
- `Papers/arxiv_2610_12481/ShiftUniqueness.lean`: general coordinate constraint
  `qder_coeff_constraint` (Equation (3)), $\mathbb{Z}^2$-graded homogeneous components
  `homogeneousComp` (Remark 7, `isQuasiDerivationWith_homogeneousComp`), and per-shift uniqueness
  engines.
- `Papers/arxiv_2610_12481/QuasiDerivations.lean`: internal direct-sum independence
  (`iSupIndep_qderSummands`, `iSupIndep_qderSummandsFour`), Theorems 8–10 (with witnesses
  `witness_qder_not_int_half` and `witness_qder_int_one`), the Main Theorem
  (`qder_blockLie_eq_directSum`), and `inn_blockLie_eq_directSum`.
- `Papers/arxiv_2610_12481/DeltaDerivations.lean`: Proposition 5 (`Der(B(q))` and
  `Der_{1/2}(B(q))` together with outer generator linear independence), Corollaries 12 and 13
  (with `witness_nontrivialDeltaDerivation`), and strict inclusion
  `deltaDerivationSpan_lt_qder_blockLie`.
- `Papers/arxiv_2610_12481/Corollaries.lean`: Corollaries 15 and 16 (including
  `nonempty_transposedPoissonEquiv_canonical`,
  `nonempty_transposedPoissonEquiv_of_isNontrivialTransposedDeltaPoissonMul`, `witness_corollaries`)
  and Remark 17 (including `isEmpty_transposedPoissonEquiv_zero_idempotent_canonical`).

## Source-to-Lean Correspondence

| Source item (`QdBq.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2610_12481` |
| :--- | :--- |
| Abstract (`QdBq.tex:88`) | `deltaDerivationSpan_lt_qder_blockLie`, `mapH_two_zero_not_mem_deltaDerivationSpan`, `not_isDeltaDerivation_mapH_two_zero`, `mapH_two_zero_not_mem_derLieSubalgebra` |
| Definition 1 (`QdBq.tex:126-130`) | `derLieSubalgebra`, `derLieSubalgebraEquivLieDerivation` |
| Definition 2 & chain (`QdBq.tex:132-140`) | `IsGeneralizedDerivationWith`, `IsGeneralizedDerivation`, `gderLieSubalgebra`, `IsQuasiDerivationWith`, `IsQuasiDerivation`, `qderLieSubalgebra`, `isGeneralizedDerivationWith_smul_iff`, `deltaDerivationSpanSubmodule`, `innLieSubalgebra`, `innLieSubalgebra_le_derLieSubalgebra`, `der_le_deltaDerivationSpan`, `deltaDerivationSpan_le_qder`, `qderLieSubalgebra_le_gderLieSubalgebra` |
| Definition 3 & Equation (1) (`QdBq.tex:141-147`) | `IsTransposedDeltaPoissonMul`, `IsNontrivialTransposedDeltaPoissonMul`, `isTransposedDeltaPoissonMul_iff_of_equiv` |
| Lemma 4 (`QdBq.tex:150-152`) | `IsTransposedDeltaPoissonMul.isDeltaDerivation_mulRight`, `not_isNontrivialTransposedDeltaPoissonMul_of_deltaDerivation_le_span_id` |
| Block Lie algebra & Equation (2) (`QdBq.tex:155-159`) | `BlockLie`, `basisL`, `lie_basisL`, `blockNegLieEquiv` |
| Proposition 5 (`QdBq.tex:161-187`) | `annQSubmodule`, `mapG_mem_annQSubmodule`, `mem_annQ_blockLie_iff_exists_coeff`, `annQ_blockLie_eq_bot_of_not_int`, `center_blockLie_eq_span_of_int`, `center_blockLie_eq_bot_of_not_int`, `ad_basisL_zero_neg_eq_zero`, `mapD2_mem_inn_of_ne_zero`, `isDeltaDerivation_mapD5`, `der_blockLie_zero_eq_directSum`, `linearIndependent_D1_D2_D5`, `der_blockLie_int_ne_zero_eq_directSum`, `linearIndependent_D1_D3_D4_D5`, `der_blockLie_not_int_eq_directSum`, `half_deltaDerivation_blockLie_not_int`, `half_deltaDerivation_blockLie_int`, `linearIndependent_id_D5` |
| Proposition 6 (`QdBq.tex:189-202`) | `mapP`, `mapPPrime`, `mapH`, `mapHPrime`, `isQuasiDerivationWith_mapP`, `isQuasiDerivationWith_mapH`, `mapP_one_eq`, `mapP_one_sub_eq_mapD4`, `mapH_one_zero_eq_mapD2`, `mapH_one_neg_eq_mapD3`, `mapH_one_eq_inv_smul_ad` |
| Equation (3) & Remark 7 (`QdBq.tex:215-222`) | `qder_coeff_constraint`, `homogeneousComp`, `isQuasiDerivationWith_homogeneousComp` |
| Theorem 8 (`QdBq.tex:225-227`) | `qder_blockLie_zero_eq_directSum` |
| Theorem 9 (`QdBq.tex:353-355`) | `qder_blockLie_not_int_eq_directSum`, `witness_qder_not_int_half` |
| Theorem 10 (`QdBq.tex:478-481`) | `qder_blockLie_int_ne_zero_eq_directSum`, `witness_qder_int_one` |
| Main Theorem & `Inn` (`QdBq.tex:588-593`) | `qder_blockLie_eq_directSum`, `iSupIndep_qderSummands`, `inn_blockLie_eq_directSum` |
| Definition 11 (`QdBq.tex:595-597`) | `IsNontrivialDeltaDerivation` |
| Corollary 12 (`QdBq.tex:599-601`) | `not_isNontrivialDeltaDerivation_of_not_int` |
| Corollary 13 (`QdBq.tex:603-606`) | `mem_span_mapD5_of_isNontrivialDeltaDerivation`, `mem_span_id_mapD5_of_isNontrivialDeltaDerivation`, `isNontrivialDeltaDerivation_mapD5`, `witness_nontrivialDeltaDerivation` |
| Definition 14 (`QdBq.tex:608-615`) | `IsDeltaBiderivation`, `IsNontrivialDeltaBiderivation` |
| Corollary 15 (`QdBq.tex:617-621`) | `nontrivialDeltaBiderivation_classification`, `not_isNontrivialDeltaBiderivation_of_not_int`, `eq_smul_canonicalTPMul_of_isNontrivialDeltaBiderivation`, `isNontrivialDeltaBiderivation_smul_canonicalTPMul` |
| Corollary 16 (`QdBq.tex:623-628`) | `nontrivialTransposedDeltaPoisson_classification`, `not_isNontrivialTransposedDeltaPoissonMul_of_not_int`, `eq_smul_canonicalTPMul_of_isNontrivialTransposedDeltaPoissonMul`, `isNontrivialTransposedDeltaPoissonMul_canonicalTPMul`, `isNontrivialTransposedDeltaPoissonMul_smul_canonicalTPMul`, `nonempty_transposedPoissonEquiv_canonical`, `nonempty_transposedPoissonEquiv_of_isNontrivialTransposedDeltaPoissonMul`, `witness_corollaries` |
| Remark 17 (`QdBq.tex:630-632`) | `deltaZeroIdempotentMul`, `isNontrivialTransposedDeltaPoissonMul_zero_idempotent`, `remark_delta_zero_half_not_int`, `remark_delta_zero_int_ne_zero_not_canonical`, `isEmpty_transposedPoissonEquiv_zero_idempotent_canonical` |

## Formalization Notes

None.
