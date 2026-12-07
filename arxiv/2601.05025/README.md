# Spectral Properties of $C_0$-Semigroups of Positive Operators on $C^*$-Algebras

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the paper
*Spectral Properties of $C_0$-Semigroups of Positive Operators on $C^*$-Algebras*
(`arXiv:2601.05025v2`, 2026) by Ulrich Groh. Every mathematical definition, identity, lemma,
proposition, theorem, corollary, and sharpness remark across Sections 1–3 of the paper is
formalized and proved in Lean 4 using unbounded partial linear operators (`LinearPMap`), strongly
continuous one-parameter semigroups and groups (`StronglyContinuousSemigroup`,
`StronglyContinuousGroup`), and Mathlib's `NonUnitalCStarAlgebra` / `CStarAlgebra` hierarchy.

## Module Structure

The package provides eight modules under `namespace Papers.arxiv_2601_05025`:

- `Papers/arxiv_2601_05025/Defs.lean`: Section 1 standing definitions and identities — positive
  bounded operators (`IsPositiveOperator`), positive continuous linear functionals
  (`IsPositiveFunctional`), Banach dual adjoints (`dualAdjoint`), peripheral spectrum
  (`peripheralSpectrum`), operator-valued poles (`IsPoleOfOrder`), positive $C_0$-semigroups and
  groups (`IsPositiveSemigroup`, `IsPositiveGroup`), Gelfand spectral-radius and Laplace resolvent
  identities, complex four-positive Jordan decomposition (`IsJordanOrderedSpace`), $W^*$-algebra
  preduals (`WStarPredual`), and the Sherman–Takeda realization of $\mathfrak{A}^*$ as a
  $W^*$-predual (`cstarDualWStarPredual`).
- `Papers/arxiv_2601_05025/WStarPredual.lean`: Sakai's four-positive Jordan decomposition theorem
  for abstract $W^*$-preduals (`WStarPredual.toIsJordanOrderedSpace`), derived directly from the
  isometric duality `M ≃ₗᵢ[ℂ] StrongDual ℂ E` and positive-cone compatibility (`nonneg_iff`).
- `Papers/arxiv_2601_05025/PositiveOperators.lean`: Section 2 spectral theory for positive
  bounded operators on $C^*$-algebras — Lemma 2.1, Theorem 2.2, Corollary 2.3, subsingleton
  sharpness, and a concrete coordinate-swap non-vacuity witness on `Fin 2 → ℂ`.
- `Papers/arxiv_2601_05025/ResolventIntegral.lean`: Section 3 improper Laplace integral
  representation of the generator resolvent for $\mathrm{Re}(\lambda) > \mathrm{s}(A)$ (Theorem 3.1)
  and the resulting positive resolvent inequality (Corollary 3.2) on $C^*$-algebras and
  $W^*$-preduals.
- `Papers/arxiv_2601_05025/PositiveSemigroups.lean`: Section 3 main semigroup theorems —
  Theorem 3.3(i)–(iii) ($\mathrm{s}(A) = \omega_0$, $\mathrm{s}(A) \in \sigma(A)$ when
  $\sigma(A) \neq \emptyset$, and existence of a state eigenvector $A'\phi = \mathrm{s}(A)\phi$ in
  the unital case) and Proposition 3.6(i)–(ii) ($\mathrm{s}(A) = \omega_0$ on $W^*$-preduals and
  $C^*$-duals).
- `Papers/arxiv_2601_05025/PeripheralAndGroups.lean`: Corollary 3.4 (maximality of pole order on
  $\mathrm{s}(A) + \mathrm{i}\mathbb{R}$), Corollary 3.5 (spectral bound of positive strongly
  continuous groups on nontrivial $C^*$-algebras), and concrete `Fin 2 → ℂ` group and generator-pole
  witnesses.
- `Papers/arxiv_2601_05025/Counterexamples.lean`: Pointwise `StarOrderedRing` structure on
  $C_0(X, \mathbb{C})$, discrete non-unitality, and Remarks 3.7(i) (Zabczyk's non-positive
  $C_0$-semigroup on $C_0(\bigsqcup_{n \in \mathbb{N}} \mathrm{Fin}(n + 1), \mathbb{C})$ with
  $\mathrm{s}(A) = 0 < 1 = \omega_0$).
- `Papers/arxiv_2601_05025/NonUnitalRemarks.lean`: Remarks 3.7(ii) and 3.7(iii) on non-unital
  commutative $C^*$-algebras — the nilpotent left-shift semigroup on $C_0([0, 1), \mathbb{C})$ with
  $-\infty = \mathrm{s}(A) = \omega_0$, refutation of $-\infty = \mathrm{s}(A) < \omega_0$ for
  positive $C_0$-semigroups on $C^*$-algebras, and the diagonal contraction semigroup on
  $C_0(\mathbb{N}, \mathbb{C})$ demonstrating necessity of a unit in Theorem 3.3(iii).

## Main Results & Source Correspondence

| Paper Item | Source Location | Lean Declarations |
| :--- | :--- | :--- |
| $-\infty \le \mathrm{s}(A) \le \omega_0 < \infty$ | `ams-sec1.tex:38,61` | `Papers.arxiv_2601_05025.section1_spectralBound_le_growthBound_lt_top` |
| $r(T(t)) = \mathrm{e}^{\omega_0 t}$ ($t > 0$) | `ams-sec1.tex:46` | `Papers.arxiv_2601_05025.gelfandRadius_complexLinearOperator_eq_exp_of_growthBound_eq`, `Papers.arxiv_2601_05025.spectralRadius_complexLinearOperator_toReal_eq_exp_of_growthBound_eq`, `Papers.arxiv_2601_05025.spectralRadius_complexLinearOperator_toReal_eq_zero_of_growthBound_eq_bot` |
| Laplace resolvent formula ($\mathrm{Re}(\lambda) > \omega_0$) | `ams-sec1.tex:52-56` | `Papers.arxiv_2601_05025.section1_resolvent_eq_integral_of_growthBound_lt` |
| Lemma 2.1 | `ams-sec2.tex:16-19` | `Papers.arxiv_2601_05025.lemma_2_1_resolvent_inequality`, `Papers.arxiv_2601_05025.lemma_2_1_resolvent_inequality_norm_le_re` |
| Eq. (1) | `ams-sec2.tex:20-23` | `Papers.arxiv_2601_05025.lemma_2_1_resolvent_inequality`, `Papers.arxiv_2601_05025.lemma_2_1_resolvent_inequality_norm_le_re` |
| Theorem 2.2 | `ams-sec2.tex:43-56` | `Papers.arxiv_2601_05025.theorem_2_2_spectralRadius_mem_spectrum`, `Papers.arxiv_2601_05025.theorem_2_2_exists_state_dualAdjoint_eq`, `Papers.arxiv_2601_05025.theorem_2_2` |
| Corollary 2.3 | `ams-sec2.tex:134-137` | `Papers.arxiv_2601_05025.corollary_2_3_pole_order_le` |
| Theorem 3.1 | `ams-sec3.tex:13-21` | `Papers.arxiv_2601_05025.IsJordanOrderedSpace.tendsto_integral_resolvent`, `Papers.arxiv_2601_05025.theorem_3_1_cstar`, `Papers.arxiv_2601_05025.theorem_3_1_wstar_predual` |
| Corollary 3.2 | `ams-sec3.tex:128-132` | `Papers.arxiv_2601_05025.IsJordanOrderedSpace.resolvent_inequality`, `Papers.arxiv_2601_05025.corollary_3_2_cstar`, `Papers.arxiv_2601_05025.corollary_3_2_wstar_predual` |
| Eq. (8) | `ams-sec3.tex:132-135` | `Papers.arxiv_2601_05025.IsJordanOrderedSpace.resolvent_inequality`, `Papers.arxiv_2601_05025.corollary_3_2_cstar`, `Papers.arxiv_2601_05025.corollary_3_2_wstar_predual` |
| Theorem 3.3(i)–(iii) | `ams-sec3.tex:141-158` | `Papers.arxiv_2601_05025.theorem_3_3_spectralBound_eq_growthBound`, `Papers.arxiv_2601_05025.IsJordanOrderedSpace.spectralBound_mem_spectrum`, `Papers.arxiv_2601_05025.theorem_3_3_spectralBound_mem_spectrum`, `Papers.arxiv_2601_05025.theorem_3_3_unital_exists_state_adjoint_eigenvector`, `Papers.arxiv_2601_05025.theorem_3_3` |
| Corollary 3.4 | `ams-sec3.tex:295-298` | `Papers.arxiv_2601_05025.IsJordanOrderedSpace.pole_order_le_on_vertical_line`, `Papers.arxiv_2601_05025.corollary_3_4_pole_order_le` |
| Corollary 3.5 | `ams-sec3.tex:313-316` | `Papers.arxiv_2601_05025.corollary_3_5_positive_group` |
| Proposition 3.6(i)–(ii) | `ams-sec3.tex:336-347` | `Papers.arxiv_2601_05025.proposition_3_6_wstar_predual`, `Papers.arxiv_2601_05025.proposition_3_6_cstar_dual_ordered`, `Papers.arxiv_2601_05025.proposition_3_6_cstar_dual` |
| Remarks 3.7(i) | `ams-sec3.tex:388-390` | `Papers.arxiv_2601_05025.zabczykSemigroup`, `Papers.arxiv_2601_05025.remark_3_7_i_zabczyk_counterexample` |
| Remarks 3.7(ii) | `ams-sec3.tex:392-393` | `Papers.arxiv_2601_05025.nilpotentShiftSemigroup`, `Papers.arxiv_2601_05025.remark_3_7_ii_nilpotent_positive_semigroup`, `Papers.arxiv_2601_05025.remark_3_7_ii_not_exists_positive_bot_lt_growthBound` |
| Remarks 3.7(iii) | `ams-sec3.tex:395-396` | `Papers.arxiv_2601_05025.c0DiagSemigroup`, `Papers.arxiv_2601_05025.remark_3_7_iii_unit_necessary_for_adjoint_eigenvector` |

## Formalization Notes

### Nontriviality Hypothesis in Spectral Existence and State Theorems

In Mathlib, `CStarAlgebra A` includes the zero $C^*$-algebra ($\mathbbm{1} = 0$), on which every
operator spectrum $\sigma(T)$ is empty, the state space is empty (`state 1 = 1 ≠ 0`), and every
strongly continuous group has empty generator spectrum with $\mathrm{s}(A) = -\infty$. Following
standard operator-algebra convention where unital $C^*$-algebras satisfy $\mathbbm{1} \neq 0$,
`[Nontrivial A]` is stated explicitly in Theorem 2.2 (`theorem_2_2`), Theorem 3.3(iii)
(`theorem_3_3_unital_exists_state_adjoint_eigenvector`), and Corollary 3.5
(`corollary_3_5_positive_group`). Necessity of `[Nontrivial A]` is verified by
`Papers.arxiv_2601_05025.not_theorem_2_2_subsingleton`.

### Abstract $W^*$-Predual Interface (`WStarPredual`)

In `Papers/arxiv_2601_05025/Defs.lean`, `WStarPredual M E` requires only the linear isometric
duality `toDualEquiv : M ≃ₗᵢ[ℂ] StrongDual ℂ E` and positive-cone compatibility `nonneg_iff`.
In `Papers/arxiv_2601_05025/WStarPredual.lean`, `WStarPredual.toIsJordanOrderedSpace` derives the
full four-positive Jordan decomposition property (`IsJordanOrderedSpace E`) directly from
`toDualEquiv` and `nonneg_iff` (via the Krein–Šmulian theorem, Banach–Dieudonné
weak*-continuity of the involution, and Hahn–Banach separation on the self-adjoint part). For the
dual $\mathfrak{A}^*$ of any $C^*$-algebra $\mathfrak{A}$ (Proposition 3.6(ii)),
`cstarDualWStarPredual` constructs
`WStarPredual (CStarAlgebra.envelopingVonNeumann A) (StrongDual ℂ A)` via Sherman–Takeda duality
(`CStarAlgebra.shermanTakedaEquiv A`).

### Statement Discrepancy in Remarks 3.7(ii) (`ams-sec3.tex:392-393`)

In `ams-sec3.tex:392-393`, Remarks 3.7(ii) writes that on a commutative $C^*$-algebra without unit
there exist positive $C_0$-semigroups satisfying $-\infty = \mathrm{s}(A) < \omega_0$ or
$-\infty = \mathrm{s}(A) = \omega_0$, citing R. Nagel (ed.), *One-Parameter Semigroups of Positive
Operators*, Lecture Notes in Mathematics 1184, Section B-III, Examples 1.2. However, Theorem 3.3(i)
(`Papers.arxiv_2601_05025.theorem_3_3_spectralBound_eq_growthBound`) proves $\mathrm{s}(A) =
\omega_0$ for every positive $C_0$-semigroup on any (including non-unital) $C^*$-algebra using
approximate units. Consequently:

- The strict inequality $-\infty = \mathrm{s}(A) < \omega_0$ cannot occur for a positive
  $C_0$-semigroup on any $C^*$-algebra, as proved in
  `Papers.arxiv_2601_05025.remark_3_7_ii_not_exists_positive_bot_lt_growthBound` (any
  counterexample with $-\infty = \mathrm{s}(A) < \omega_0$ must act on a Banach lattice or ordered
  Banach space outside the $C^*$-algebra setting, such as the $L^p$-space examples in Arendt et
  al., Section A-III / C-III).
- The equality case $-\infty = \mathrm{s}(A) = \omega_0$ (Nagel B-III, Example 1.2(a)) holds on the
  non-unital commutative $C^*$-algebra $C_0([0, 1), \mathbb{C})$ via the nilpotent translation
  semigroup and is formalized in
  `Papers.arxiv_2601_05025.remark_3_7_ii_nilpotent_positive_semigroup`.

### Commutative $C^*$-Algebra Realization of Zabczyk's Example in Remarks 3.7(i)

Classical presentations of Zabczyk's 1975 example (`ams-sec3.tex:388-390`) act on the Hilbert
direct sum $\ell^2$-block space; to place the counterexample directly on a commutative
$C^*$-algebra, `Papers.arxiv_2601_05025.zabczykSemigroup` realizes the shifted upper-triangular
nilpotent blocks on $C_0(\bigsqcup_{n \in \mathbb{N}} \mathrm{Fin}(n + 1), \mathbb{C})$ equipped
with the supremum norm, establishing $\|T(t)\| = \mathrm{e}^t$ ($\omega_0 = 1$),
$\mathrm{s}(A) = 0 < 1 = \omega_0$, and non-positivity in
`Papers.arxiv_2601_05025.remark_3_7_i_zabczyk_counterexample`.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:

- **Author**: Ulrich Groh
- **Title**: *Spectral Properties of $ C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras*
- **Source**: `arXiv:2601.05025v2` (https://arxiv.org/abs/2601.05025v2), 2026
- **Source License**: Original paper copyright (c) 2026 the author(s), licensed under Creative
  Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/),
  provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications**: Mathematical definitions, statements, remarks, and proofs from the LaTeX
  source have been translated and formalized in Lean 4; no endorsement by the original author is
  implied.
