# On the Euler–Poincaré Characteristic of Parallel Toric Arrangements (`arXiv:2606.24299v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record statement conventions, notation details, and observations from formalizing Elia Saini, *On the Euler-Poincaré characteristic of parallel toric arrangements* (`arXiv:2606.24299v5`, `Parallel_Toric_Arrangements.tex`). In the `v5` TeX source, Proposition 1.1 (`EQUIVALENCE`) and its proof are commented out with `%` and are not an active claim of the paper; the supplementary Lean module `ParallelEquivalence.lean` formalizes corrected versions alongside the active results.

### 1. Commented-Out Proposition 1.1 (`EQUIVALENCE`): Omitted Primitivity or Pairwise-Divisibility Hypothesis (`(C2) ⇒ (C1)`)

- **Source location**: Section 1.1, commented-out Proposition 1.1 (`EQUIVALENCE`, lines 173–179) and commented-out proof (lines 209–304) of `Parallel_Toric_Arrangements.tex` (`arXiv:2606.24299v5`). Proposition 1.1 is commented out with `%` in the `v5` TeX source and is not an active claim of the manuscript.
- **Note**: In the commented-out Proposition 1.1 (which assumed $m, n \ge 2$), condition `(C2)` states that $\mathcal{A}$ has rank $1$ and $T_i \not\subseteq T_j$ for all $i \neq j$, and the commented-out proof (lines 209–221) deduces from $\operatorname{rk}(\tilde{M}_{\mathcal{A}}) = 1$ that for any distinct rows $a_i, a_j \in \mathbb{Z}^n$, there exists an integer $\lambda \in \mathbb{Z}$ such that either $a_{i,k} = \lambda a_{j,k}$ for all $k$ or $a_{j,k} = \lambda a_{i,k}$ for all $k$. Over $\mathbb{Z}$, rank $1$ implies linear dependence over $\mathbb{Q}$, but not that one integer row is an integer multiple of the other when the rows have nontrivial common factors (for example, $a_1 = (2)$ and $a_2 = (3)$, or $(2, 0, \dots, 0)$ and $(3, 0, \dots, 0)$ for $n \ge 2$).
- **Counterexample (`Papers/arxiv-2606.24299/ParallelEquivalence.lean`)**: `nonprimitiveCounterexample` defines the $2 \times 1$ toric arrangement $\mathcal{A} = \{T_0, T_1\}$ in $\mathbb{C}^*$ ($m = 2, n = 1$; note that `nonprimitiveCounterexample` uses $n = 1$, whereas the commented-out Proposition 1.1 assumed $m, n \ge 2$) with $\tilde{M}_{\mathcal{A}} = \binom{2}{3}$ and $\alpha = (1, 1)$, i.e. $T_0 = \{z \in \mathbb{C}^* \mid z^2 = 1\} = \{1, -1\}$ and $T_1 = \{z \in \mathbb{C}^* \mid z^3 = 1\} = \{1, e^{2\pi i/3}, e^{4\pi i/3}\}$.
  - `rank_nonprimitiveCounterexample` proves $\operatorname{rk}(\mathcal{A}) = 1$.
  - `not_subset_nonprimitiveCounterexample` proves $T_0 \not\subseteq T_1$ (witnessed by $-1 \in T_0 \setminus T_1$) and $T_1 \not\subseteq T_0$ (witnessed by $e^{2\pi i/3} \in T_1 \setminus T_0$).
  - `not_isParallel_nonprimitiveCounterexample` proves $\mathcal{A}$ is not parallel because $1 \in T_0 \cap T_1$ (`exists_not_isParallel_of_rank_one_not_subset`).
- **Resolution in Lean**: For the supplementary formalization of the commented-out characterization, the forward implication `(C1) ⇒ (C2)` holds unconditionally (`ToricArrangement.IsParallel.rank_eq_one_and_not_subset`), and the equivalence `(C1) ↔ (C2)` is formalized under either pairwise integer divisibility of rows (`ToricArrangement.isParallel_iff_of_rowsPairwiseDivisible`) or primitivity of every exponent row (`ToricArrangement.isParallel_iff_of_rowsPrimitive`). Theorem 2.1 assumes `(C1)` (`A.IsParallel`) directly and is unaffected.

### 2. Tacit Non-Zero Row Convention in Section 1.1

- **Source location**: Section 1.1, lines 140–170 (and commented-out Proposition 1.1 (`EQUIVALENCE`), lines 173–179) of `Parallel_Toric_Arrangements.tex` (`arXiv:2606.24299v5`).
- **Note**: Each $T_i = \{z \in (\mathbb{C}^*)^n \mid z_1^{a_{i,1}}\cdots z_n^{a_{i,n}} = \alpha_i\}$ in Section 1.1 is referred to as a "subtorus", which tacitly requires the exponent row $(a_{i,1},\ldots,a_{i,n})$ to be non-zero (otherwise $T_i$ is either empty or all of $(\mathbb{C}^*)^n$, rather than a codimension-one subtorus). Without excluding zero rows, `(C1) ⇒ (C2)` in the commented-out Proposition 1.1 (`EQUIVALENCE`, which is commented out with `%` in `v5` and assumed $m, n \ge 2$) also fails. In the simplest one-dimensional settings ($m = 1, n = 1$ and $m = 2, n = 1$, which do not satisfy $m, n \ge 2$), this is illustrated by:
  - For $m = 1, n = 1, \tilde{M} = (0), \alpha = (1)$, distinct loci are vacuously disjoint (`(C1)` holds) while $\operatorname{rk}(\tilde{M}) = 0 \neq 1$ (`zeroMatrix_counterexample`).
  - For $m = 2, n = 1, \tilde{M} = \binom{0}{1}, \alpha = \binom{2}{1}$, $T_0 = \emptyset$ and $T_1 = \{1\}$ are disjoint (`(C1)` holds) and $\operatorname{rk}(\tilde{M}) = 1$, yet $T_0 = \emptyset \subseteq T_1$ (`zeroRowMatrix_counterexample`).
- **Resolution in Lean**: `ToricArrangement` includes `row_ne_zero : ∀ i : Fin m, associatedMatrix i ≠ 0`, making every `A.subtorus i` a nonempty codimension-one translated subtorus (`ToricArrangement.subtorus_nonempty`), which is used both in the proof of Theorem 2.1 (`finiteDimensional_deRhamCohomology_subtorusComplementOpens`) and in the supplementary characterization of parallelism.

### 3. Notation Slip $H_i$ vs. $T_i$ in Definition of $M(\mathcal{A})$

- **Source location**: Section 1.1, lines 151–156 of `Parallel_Toric_Arrangements.tex` (`arXiv:2606.24299v5`).
- **Note**: Lines 142–149 denote the subtori of $\mathcal{A}$ by $T_i$, whereas lines 151–155 define the complement manifold as $M(\mathcal{A}) = (\mathbb{C}^*)^n \setminus \bigcup_{i=1}^m H_i$, using $H_i$ before reverting to $T_i$ throughout the remainder of the paper.
- **Resolution in Lean**: `ToricArrangement.complement` consistently uses `ToricArrangement.subtorus` ($T_i$).

## Source & Attribution

- **Title**: *On the Euler-Poincaré characteristic of parallel toric arrangements*
- **Author(s)**: Elia Saini
- **Copyright**: Copyright © 2026 Elia Saini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24299 (`arXiv:2606.24299v5`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, theorems, and proofs of Elia Saini, *On the Euler-Poincaré characteristic of parallel toric arrangements* (`arXiv:2606.24299v5`, `Parallel_Toric_Arrangements.tex`), together with supplementary results corresponding to the commented-out Proposition 1.1 in Section 1.1, verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

Specifically, the formalization establishes:

1. **Ambient torus and toric arrangements (`Section 1.1`)**: The complex algebraic torus `(ℂˣ)^n` (`ComplexTorus n`), algebraic torus characters `z ↦ ∏ j, z j ^ a j` (`torusChar`), coordinate-straightening smooth automorphisms induced by `ℤ`-bases of `ℤ^n` (`basisTorusDiffeomorph`), and toric arrangements `ToricArrangement m n` with subtori `T_i`, complement manifolds `M(𝒜)`, associated integer matrices `M̃_𝒜`, ranks `rk(𝒜)`, and parallelism `IsParallel`.
2. **Characterization of parallel toric arrangements (commented-out Proposition 1.1 in `v5`)**:
   - `(C1) ⇒ (C2)`: Every parallel toric arrangement with `1 ≤ m` has `rk(𝒜) = 1` and `T_i ⊈ T_j` for all `i ≠ j` (`ToricArrangement.IsParallel.rank_eq_one_and_not_subset`).
   - `(C2) ⇒ (C1)`: Under the integer divisibility hypothesis (`RowsPairwiseDivisible`) or primitive-row hypothesis (`RowsPrimitive`), `rk(𝒜) = 1` and pairwise non-inclusion imply parallelism (`ToricArrangement.isParallel_iff_of_rowsPairwiseDivisible`, `ToricArrangement.isParallel_iff_of_rowsPrimitive`). Explicit counterexamples are formalized for the unstated primitivity/divisibility and non-zero row hypotheses (see `## Formalization Notes`).
3. **De Rham Euler–Poincaré characteristic (`Section 1.2`)**: Agreement of `TauCeti.deRhamEulerChar` with homological Euler characteristic, smooth homotopy invariance, and Mayer–Vietoris finite-dimensionality transfer and Euler characteristic additivity.
4. **Cohomology of `(ℂˣ)^n` and single-subtorus complements (`Section 2`)**: Smooth deformation retraction `(ℂˣ)^n ≃ (S¹)^n`, Mayer–Vietoris Künneth dimension recursion `b_k((S¹)^n) = C(n, k)`, vanishing `χ_dR((ℂˣ)^n) = 0` for `1 ≤ n`, and finite-dimensionality of de Rham cohomology for finitely punctured planes `ℂ \ F` (`χ_dR(ℂ \ F) = 1 - F.card`), single-power complements `{u : ℂˣ | u ^ d ≠ α}` (`χ_dR = -d`), and single-subtorus complements `(ℂˣ)^n \ T_i`.
5. **Main additivity theorem (`Theorem 2.1`)**: For `1 ≤ m`, `1 ≤ n`, and any parallel toric arrangement `𝒜 = {T_1, ..., T_m}` in `(ℂˣ)^n`, every de Rham cohomology group `H^k_dR(M(𝒜))` is finite-dimensional over `ℝ` and
   $$\chi_{\mathrm{dR}}(M(\mathcal{A})) = \sum_{i=1}^{m} \chi_{\mathrm{dR}}(M(\mathcal{A}_i))$$
   (`ToricArrangement.IsParallel.deRhamEulerChar_complementOpens_eq_sum_singleton` and `ToricArrangement.IsParallel.deRhamEulerChar_complementOpens_eq_sum`), instantiated on concrete 1- and 2-dimensional parallel arrangements.

## Modules

- `Papers/arxiv-2606.24299.lean`: Root re-export module.
- `Papers/arxiv-2606.24299/Defs.lean`: Torus manifold structure, characters, basis diffeomorphisms, and toric arrangements.
- `Papers/arxiv-2606.24299/DeRhamEuler.lean`: De Rham Euler characteristic, homotopy invariance, and Mayer–Vietoris additivity.
- `Papers/arxiv-2606.24299/ParallelEquivalence.lean`: Characterization of parallel toric arrangements and counterexample witnesses.
- `Papers/arxiv-2606.24299/TorusCohomology.lean`: Cohomology, Betti numbers, and Euler characteristic of `(S¹)^n` and `(ℂˣ)^n`.
- `Papers/arxiv-2606.24299/PuncturedPlane.lean`: Cohomology and Euler characteristic of punctured planes, power complements, and single-subtorus complements.
- `Papers/arxiv-2606.24299/MainResult.lean`: Finite-dimensionality of `H^k_dR(M(𝒜))`, main Euler–Poincaré characteristic additivity theorem, and concrete examples.
