# Generalised Fermat equations in dense variables over finite fields and rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sam Chow, Zi Li Lim, and Akshat Mudgal,
*"Generalised Fermat equations in dense variables over finite fields and rings"* (`arXiv:2601.00135v1`).

## Source & Attribution

- **Title**: *Generalised Fermat equations in dense variables over finite fields and rings*
- **Author(s)**: Sam Chow, Zi Li Lim, Akshat Mudgal
- **Copyright**: Copyright © 2026 Sam Chow, Zi Li Lim, Akshat Mudgal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00135 (`arXiv:2601.00135v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, and examples in
`DenseFermat.tex` are completely formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no
additional axioms.

## Module Overview

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/Additive/FourierWrapper.lean`: arc partitions of the circle,
  inhomogeneous Bohr cells, `(τ, d)`-wrappers, Bohr set cardinality bounds (Tao–Vu Lemma 4.20),
  and the Fourier-analytic wrapper approximation lemma (Paper Lemma 2.1).
- `PaperLib/Combinatorics/Additive/PopularCauchyDavenport.lean`: maximum proper additive
  subgroup cardinality, Green–Ruzsa popular Cauchy–Davenport inequality in finite abelian groups
  (Paper Lemma 2.2), and dense `s`-fold tuple convolution lower bounds (Paper Lemma 2.3).
- `PaperLib/NumberTheory/ExponentialSum/PolynomialWeilBound.lean`: Weil's bound for
  univariate polynomial exponential sums over finite fields (Paper Lemma 2.4), Hua–Vaughan
  polynomial exponential sum bounds modulo prime powers `p^m` (Paper Lemma 2.5), and Fourier
  `L¹` bounds for unit-step progressions in `ZMod M`.

### Paper Modules (`Papers/arxiv_2601_00135/`)

- `Papers/arxiv_2601_00135.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2601_00135/Defs.lean`: discrete interval partitions (`IntervalPartition`),
  generalised Fermat solution counts (`fermatSolCount`), paper Fourier normalization
  (`paperHat`, `paperL1Norm`), and modular Bohr sets (`zmodBohrSet`).
- `Papers/arxiv_2601_00135/SemchankauWrapping.lean`: Section 3 — Semchankau's wrapping lemma
  (Theorem 3.1) and the paper-normalized wrapper approximation (Lemma 2.1).
- `Papers/arxiv_2601_00135/FiniteFieldFourier.lean`: Sections 4.1–4.2 — equidistribution of
  powers in finite fields (Lemma 4.1) and average Fourier decay for Bohr sets and wrappers
  (Lemmas 4.2 and 4.3).
- `Papers/arxiv_2601_00135/FiniteFields.lean`: Section 4.3 and Introduction — dense generalised
  Fermat equations over finite fields (Theorem 1.2), the `x + y = z²` corollary (Corollary 1.1),
  and dense Waring-type equations over finite fields (Corollary 1.3).
- `Papers/arxiv_2601_00135/CyclicRingEquidist.lean`: Section 5.1 — Fourier decay for prime power
  Bohr sets (Lemma 5.1), equidistribution of powers modulo `p^m` (Proposition 5.2), slicing
  equidistribution modulo `N` (Proposition 5.3), and equidistribution in wrappers (Corollary 5.4).
- `Papers/arxiv_2601_00135/CyclicRings.lean`: Section 5.2 and Introduction — dense generalised
  Fermat equations over rough cyclic rings `ZMod N` (Theorem 1.4) and dense Waring-type
  equations over `ZMod N` (Corollary 1.5).
- `Papers/arxiv_2601_00135/Examples.lean`: Introduction — optimal density sharpness example
  over `𝔽_p` (Example 1.6), the Csikvári–Gyarmati–Sárközy example for `x + y = z²`, and the
  congruence obstruction for composite moduli divisible by `3` (Example 1.7).

## Result Correspondence

| Paper Result | TeX Reference | Lean Declaration |
|---|---|---|
| CGS Example (`x + y = z²`) | Section 1, Eq. (1.2) (`DenseFermat.tex:502`) | `Papers.arxiv_2601_00135.cgsCounterexampleSet_no_solutions`, `cgsCounterexampleSet_density_asymptotic` |
| Corollary 1.1 | Section 1 (`DenseFermat.tex:519`) | `Papers.arxiv_2601_00135.cor1_1_dense_sum_eq_sq` |
| Theorem 1.2 | Section 1 (`DenseFermat.tex:565`) | `Papers.arxiv_2601_00135.thm1_2_dense_fermat_finite_field` |
| Corollary 1.3 | Section 1 (`DenseFermat.tex:600`) | `Papers.arxiv_2601_00135.cor1_3_dense_waring_finite_field` |
| Theorem 1.4 | Section 1 (`DenseFermat.tex:615`) | `Papers.arxiv_2601_00135.thm1_4_dense_fermat_cyclic_ring` |
| Corollary 1.5 | Section 1 (`DenseFermat.tex:643`) | `Papers.arxiv_2601_00135.cor1_5_dense_waring_cyclic_ring` |
| Example 1.6 | Section 1 (`DenseFermat.tex:659`) | `Papers.arxiv_2601_00135.exmp1_6_no_solutions`, `exmp1_6_density_error`, `exmp1_6_density_asymptotic` |
| Example 1.7 | Section 1 (`DenseFermat.tex:673`) | `Papers.arxiv_2601_00135.exmp1_7_density_odd`, `exmp1_7_density_even`, `exmp1_7_no_representation` |
| Lemma 2.1 | Section 2.1 (`DenseFermat.tex:763`) | `AddChar.exists_arcWrapper_approx`, `Papers.arxiv_2601_00135.lem2_1_wrapper_approx` |
| Lemma 2.2 | Section 2.2 (`DenseFermat.tex:778`) | `Finset.popularAdd_sum_min_sub_maxSubgroup` |
| Lemma 2.3 | Section 2.2 (`DenseFermat.tex:788`) | `Finset.exists_dense_tupleAddConvolution_maxSubgroup`, `Finset.exists_dense_tupleAddConvolution_of_subgroup_le` |
| Lemma 2.4 | Section 2.3 (`DenseFermat.tex:804`) | `ExponentialSum.norm_sum_addChar_poly_le` |
| Lemma 2.5 | Section 2.3 (`DenseFermat.tex:814`) | `ZMod.norm_sum_stdAddChar_poly_le` |
| Theorem 3.1 | Section 3 (`DenseFermat.tex:826`) | `Papers.arxiv_2601_00135.thm3_1_semchankau_wrapping` |
| Lemma 4.1 | Section 4.1 (`DenseFermat.tex:979`) | `Papers.arxiv_2601_00135.lem4_1_equidistribution_powers`, `lem4_1_equidistribution_powers'` |
| Lemma 4.2 | Section 4.2 (`DenseFermat.tex:1030`) | `Papers.arxiv_2601_00135.lem4_2_linearFunctional_fourier_decay`, `lem4_2_dotProduct_fourier_decay`, `lem4_2_arc_fourier_decay` |
| Lemma 4.3 | Section 4.2 (`DenseFermat.tex:1107`) | `Papers.arxiv_2601_00135.lem4_3_wrapper_fourier_decay`, `lem4_3_wrapper_image_mul_fourier_decay` |
| Lemma 5.1 | Section 5.1 (`DenseFermat.tex:1245`) | `Papers.arxiv_2601_00135.lem5_1_bohr_fourier_decay_prime_pow` |
| Proposition 5.2 | Section 5.1 (`DenseFermat.tex:1282`) | `Papers.arxiv_2601_00135.prop5_2_equidistribution_prime_pow` |
| Proposition 5.3 | Section 5.1 (`DenseFermat.tex:1305`) | `Papers.arxiv_2601_00135.prop5_3_equidistribution_mod_n` |
| Corollary 5.4 | Section 5.1 (`DenseFermat.tex:1362`) | `Papers.arxiv_2601_00135.cor5_4_equidistribution_wrappers` |

## Formalization Notes

Source: Sam Chow, Zi Li Lim, Akshat Mudgal,
*"Generalised Fermat equations in dense variables over finite fields and rings"*
(`arXiv:2601.00135v1`, `DenseFermat.tex`).

The formalization follows the mathematical arguments of the preprint closely, with the following
minor technical adjustments and typographical clarifications noted during formalization:

- **Non-triviality assumption in Lemma 2.1 (`lem2_1_wrapper_approx`, `AddChar.exists_arcWrapper_approx`)**:
  Lemma 2.1 produces a positive integer `d ≥ 1` and `d` pairwise distinct, non-trivial characters
  `γ₁, …, γ_d ∈ Ĝ`. When `|G| = 1`, the dual group `Ĝ` has no non-trivial characters, so the
  formalization adds the hypothesis `[Nontrivial G]` to Lemma 2.1 (while still proving Theorem 3.1
  for all finite abelian groups `G` by handling the trivial group `|G| = 1` directly). The
  formalization also states the dimension bound with the explicit constant `d ≤ 2 q / τ²` and
  allows arbitrary real-valued `f : G → ℝ`.
- **Coordinate-dependent arc partitions in `(τ, d)`-wrappers (`AddChar.IsArcWrapper`, Theorem 3.1)**:
  Section 2.1 of the preprint defines a `(τ, d)`-wrapper using a single arc partition
  `S₁, …, S_r` of `𝕊¹` shared across all `d` characters `γ₁, …, γ_d`, and Section 3 notes in the
  proof of Theorem 3.1 that translates `W_i = V_i - b_i` of `(τ_i, d_i)`-wrappers remain
  `(τ_i, d_i)`-wrappers. Translating `x ↦ x + b_i` rotates each coordinate `γ_k(x)` by a
  character-dependent phase `γ_k(b_i)`, which rotates the arc partition differently in each
  coordinate. Accordingly, `AddChar.IsArcWrapper` is defined with coordinate-dependent arc
  partitions `P : Fin d → Circle.ArcPartition τ`. This preserves translation invariance verbatim
  and leaves all downstream Fourier decay and equidistribution estimates (Lemma 4.3, Corollary 5.4,
  Theorems 1.2 and 1.4) unchanged.
- **Minor index typo in Theorem 1.4 (`thm1_4_dense_fermat_cyclic_ring`)**:
  In Eq. (1.7) of `DenseFermat.tex`, the condition on the prime factors of
  `N = p₁^{m₁} ⋯ p_t^{m_t}` is written as "`p₁, …, p_m ≥ R`"; the formalization uses the
  intended condition `p₁, …, p_t ≥ R` (and also covers the degenerate `t = 0`, `N = 1` case).
