# Linear Sofic Representations of Amenable Algebras (`arXiv:2602.05039v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records mathematical discrepancies found in compiled statements of Benjamin Bachner, *Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`; `Linear_sofic_representations_of_amenable_algebras_12.tex`), together with compiling Lean 4 counterexamples under all standing assumptions and the amended theorems formalized in `Papers.arxiv_2602_05039`. (In `v3`, the author updated the terminology from "sofic approximations" / "linear sofic approximations" to "sofic representations" / "linear sofic representations", noting in Footnote 1 that both terms are used in the literature; our Lean identifiers `IsSoficApproxSeq` and `IsLinearSoficApprox` formalize these exact definitions.)

### 1. Point-evaluation sequence on $K[X]$ (`sec:LSA`, Remark at lines 455–457)

- **Compiled statement (`arXiv:2602.05039v3`, `Linear_sofic_representations_of_amenable_algebras_12.tex:455-457`)**:
  For an infinite field $K$ and an injection $\alpha : \mathbb{N} \hookrightarrow K$, the remark considers the $K$-algebra homomorphisms $\phi_k : K[x] \to M_1(K) = K$ given by $\phi_k(x) = \alpha_k$, and states:
  1. $(\phi_k)$ "is clearly not even a $1$-approximation of $K[x]$"; and
  2. "the element $(\alpha_k)_k \otimes x - 1 \otimes 1 \in A_{K^\omega}$ will be mapped to $0$."

- **Note**:
  1. Under the paper's definition of a $d$-approximation (Section 3, lines 378–388), both the subspace-dimension threshold and the rank lower bound use $1 - 1/d$. For $d = 1$, $1 - 1/1 = 0$, so every $K$-linear map $\phi : A \to M_n(K)$—and in particular every $\phi_k : K[X] \to M_1(K)$—satisfies the $1$-approximation definition. What fails at every index $k$ is being a $2$-approximation (since $X - \alpha_k \in K[X]_{\le 2} \setminus \{0\}$ has $\phi_k(X - \alpha_k) = 0$).
  2. Under the induced ultrapower map $\hat{\phi} : K^\omega \otimes_K K[X] \to \prod_{k \to \omega} M_1(K)$, the element $(\alpha_k)_k \otimes x - 1 \otimes 1$ maps to $(\alpha_k \phi_k(x) - \phi_k(1))_k = (\alpha_k^2 - 1)_k$. Since $\alpha$ is injective, $\alpha_k^2 - 1 = 0$ for at most two indices $k$, so along every free ultrafilter $\omega$ the image has normalized rank $1$ and is nonzero. The nonzero element mapped to $0$ is instead $(\alpha_k)_k \otimes 1 - 1 \otimes x$.

- **Lean counterexamples and repairs (`Papers/arxiv-2602.05039/LinearSoficApprox.lean`)**:
  - `isDApprox_one`: proves `IsDApprox K S 1 φ` for every finite subset `S` and every linear map `φ : A →ₗ[K] Matrix (Fin n) (Fin n) K` (and hence for `(polyPointEvalAlgHom (α k)).toLinearMap`).
  - `not_isLinearSoficApprox_polyPointEval`: proves that `φ k := (polyPointEvalAlgHom (α k)).toLinearMap` satisfies `(φ k p).normRank → 1` for every nonzero `p ∈ K[X]`, maps `z = [α]_ω ⊗ₜ 1 - 1 ⊗ₜ X ≠ 0` to `0` under `inducedUltrapowerAlgHom`, fails `IsDApprox K (polyGenFinset K) 2 (φ k)` for every `k : ℕ`, and fails `IsLinearSoficApprox K (polyGenFinset K) φ`.
  - `polyPointEval_text_elem_ne_zero`: proves that for every injection `α : ℕ ↪ K` and every free ultrafilter `ω`, the element `[α]_ω ⊗ₜ X - 1 ⊗ₜ 1` maps under `inducedUltrapowerAlgHom` to an element with `normRank = 1` and `≠ 0`.

### 2. Subspace linear monotiling (`cor:tiling`, lines 604–615)

- **Compiled statement (`arXiv:2602.05039v3`, Corollary `cor:tiling`, `Linear_sofic_representations_of_amenable_algebras_12.tex:604-615`)**:
  "Let $d \in \mathbb{N}$, $\varepsilon > 0$ and $V \le A_{\le d}$ be a nontrivial finite dimensional subspace, and let $W \le A$ be a finite dimensional $(A_{\le 2d}, \frac{\varepsilon}{3|S^{2d}|})$-invariant subspace. Then there are vectors $v_1, \dots, v_\ell$ such that the subspaces $\{V \cdot v_i\}_{i=1}^\ell$ are independent and $\bigoplus_{i=1}^\ell V \cdot v_i \le W$ has codimension at most $\varepsilon \dim(W)$."

- **Note**:
  Without an upper bound relating $\dim_K(V)$ to $\varepsilon \dim_K(W)$ (which holds automatically when $A$ is infinite-dimensional, since invariance forces $\dim_K(W)$ to be large relative to $|S^{2d}|$), the corollary does not hold for finite-dimensional domains: if $W = A$, then $A_{\le 2d} W = W$ makes $W$ $(A_{\le 2d}, \varepsilon')$-invariant for every $\varepsilon' > 0$, even when $\dim_K(V)$ does not divide $\dim_K(W)$ within codimension $\varepsilon \dim_K(W)$.

- **Lean counterexample under all standing assumptions (`Papers/arxiv-2602.05039/LinearMonotiling.lean`)**:
  - Take $K = \mathbb{Q}$, $A = \mathbb{Q}[X]/(X^3 - 2)$ (`CubicCounterexample`, a field extension of degree $3$, hence a finitely generated $\mathbb{Q}$-algebra without zero divisors), $S = \{1, \bar{X}\}$ (`cubicGenFinset`), $d = 1$, $\varepsilon = 1/10$, $V = \mathrm{span}_{\mathbb{Q}}\{1, \bar{X}\} \le A_{\le 1}$ (`cubicTileSubmodule`, dimension $2$), and $W = A = \top$ (dimension $3$). Every right translate $V \cdot v_i$ has dimension $2$ when $v_i \ne 0$ and $0$ when $v_i = 0$, so any independent sum $\bigoplus_{i=1}^\ell V \cdot v_i \le W$ has even dimension $\le 3$, i.e., dimension $0$ or $2$, leaving codimension at least $1 > (1/10) \cdot 3 = 3/10$.
  - Formalized as `not_exists_subspace_monotiling_cubicCounterexample`.

- **Amended theorem (`Papers/arxiv-2602.05039/LinearMonotiling.lean`)**:
  - `exists_subspace_monotiling`: proves the conclusion under the sharp additional hypothesis `¬ FiniteDimensional K A ∨ (Module.finrank K ↥V : ℝ) ≤ (2 * ε / 3) * (Module.finrank K ↥W : ℝ)` (covering all infinite-dimensional domains unconditionally, and also handling `1 ≤ ε` via `ℓ = 0` and `d = 0` via `dim V = 1`).

## Source & Attribution

- **Title**: *Linear sofic representations of amenable algebras*
- **Author(s)**: Benjamin Bachner
- **Copyright**: Copyright © 2026 Benjamin Bachner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05039 (`arXiv:2602.05039v3`); arXiv math.RA (2026, updated 2026-05-28; compiled TeX: `Linear_sofic_representations_of_amenable_algebras_12.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization (`Papers.arxiv_2602_05039`) of all results and proofs in Benjamin Bachner's paper *Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`), constructed entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `megatheorem`s.

Building on Mathlib, `TauCeti`, and three paper-independent reusable modules in `PaperLib` (normalized matrix rank, metric matrix ultraproducts with unit lifting and diagonalization conjugacy, and the general Brešar–Meshulam–Šemrl theorem on locally linearly dependent operators over arbitrary fields and vector spaces), the formalization establishes:

1. **Amenable algebras and examples (§2.1)**: word filtrations `wordFinset` / `wordSubmodule`, `(V, ε)`-invariant subspaces, `IsAmenableAlgebra`, subexponential-growth algebras, commutative algebras, universal enveloping algebras of finite-dimensional Lie algebras (via the PBW filtration), group algebras of finitely generated discrete amenable groups, and non-amenability of `FreeAlgebra ℚ (Fin 2)`.
2. **Linear sofic representations and ultrapower characterization (§2.2, §3)**: the equivalence `isLinearSoficApprox_iff_ultrapower` between eventual `d`-approximations and full normalized-rank injectivity on `K^ω ⊗_K A` along every subsequence, generating-set independence, the `K[X]` point-evaluation counterexample over infinite fields, existence of linear sofic representations for amenable domains (`exists_isLinearSoficApprox`), and the group-algebra extension of sofic representations (`isLinearSoficApprox_permLinearExtension`, proved via Følner towers and finite-set Ornstein–Weiss quasi-tiling).
3. **Linear monotilings (§4)**: `W`-root vectors, disjoint root-vector extraction (`exists_isRootVector_disjoint`) via the Brešar–Meshulam–Šemrl theorem, monotiling of `d`-approximations (`exists_monotiling`), monotiling of invariant subspaces (`exists_subspace_monotiling`), and the `ℚ[X] / (X^3 - 2)` counterexample to the unguarded finite-dimensional subspace tiling statement (`not_exists_subspace_monotiling_cubicCounterexample`).
4. **Main uniqueness and hyperfiniteness theorems (§1, §5)**: dimension growth for infinite-dimensional algebras (`finiteDimensional_of_isLinearSoficApprox_bounded`, `tendsto_atTop_of_isLinearSoficApprox_of_infinite`), uniform and ultraproduct conjugacy of all linear sofic representations of a finitely generated amenable domain (`areUniformlyConjugate_of_isLinearSoficApprox`, `areUltraproductConjugate_of_isLinearSoficApprox`, `exists_and_unique_isLinearSoficApprox`), and hyperfiniteness (`isHyperfiniteApprox_of_isLinearSoficApprox`).
5. **Weak stability and Abels' group algebra (§1, §6, §6.1)**: Kronecker amplification (`exists_isLinearSoficApprox_of_tendsto_atTop`), ultraproduct lifting characterization of weak stability (`isWeaklyStable_iff_forall_lift`), residual finite-dimensionality of weakly stable amenable domains (`isResiduallyFiniteDim_of_isWeaklyStable`), weak stability of amenable domains iff admitting true linear sofic representations (`isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox`), weak stability of amenable group-algebra domains iff residually finite (`isWeaklyStable_monoidAlgebra_iff_residuallyFinite`), and the explicit construction and properties of Abels' group `AbelsGroup p` (`p` prime)—finite generation, solvability, amenability, four-tier bi-orderability and domain property of `MonoidAlgebra K (AbelsGroup p)`, Mal'cev residual finiteness, weak stability of `MonoidAlgebra K (AbelsGroup p)`, and failure of rank stability over every field `K` (including `ℂ`).

## Module Map

- `Papers/arxiv-2602.05039.lean`: top-level umbrella module re-exporting all 12 paper modules below.
- `Papers/arxiv-2602.05039/Defs.lean`: word filtrations `wordFinset`/`wordSubmodule`, `IsSubspaceInvariant`, `IsAmenableAlgebra`, `IsAsymptoticHom`, `IsUnitalAsymptoticHom`, `AreUltraproductConjugate`, `AreUniformlyConjugate`, `IsDApprox`, and `IsLinearSoficApprox`.
- `Papers/arxiv-2602.05039/AmenableExamples.lean`: `HasSubexponentialGrowth`, commutative algebras, `ℚ × ℚ` zero-divisor witness, universal enveloping algebras of finite-dimensional Lie algebras, group algebras of finitely generated discrete amenable groups, and `not_isAmenableAlgebra_freeAlgebra`.
- `Papers/arxiv-2602.05039/LinearSoficApprox.lean`: `inducedUltrapowerLinearMap`, `inducedUltrapowerMap`, `inducedUltrapowerAlgHom`, `isLinearSoficApprox_iff_ultrapower`, `polyPointEvalAlgHom`, `isDApprox_one`, `not_isLinearSoficApprox_polyPointEval`, `polyPointEval_text_elem_ne_zero`, and `exists_isLinearSoficApprox`.
- `Papers/arxiv-2602.05039/LinearMonotiling.lean`: `evalAtVec`, `rootImage`, `IsRootVector`, `exists_isRootVector_disjoint`, `monotilingCount`, `exists_monotiling`, `exists_subspace_monotiling`, and `not_exists_subspace_monotiling_cubicCounterexample`.
- `Papers/arxiv-2602.05039/MainTheorem.lean`: `finiteDimensional_of_isLinearSoficApprox_frequently_le`, `exists_gl_exact_conj_of_finiteDimensional`, `exists_gl_approx_conj_of_large_dim`, `areUniformlyConjugate_of_isLinearSoficApprox`, `areUltraproductConjugate_of_isLinearSoficApprox`, `exists_and_unique_isLinearSoficApprox`, and `isHyperfiniteApprox_of_isLinearSoficApprox`.
- `Papers/arxiv-2602.05039/SoficGroupApprox.lean`: `IsSoficApproxSeq`, `permRepMatrix`, `permLinearExtension`, `permAlgExtension`, `IsLinearSoficGroup`, `IsLinearSoficAlgebra`, `normRank_le_half_of_mul_eq_zero`, and `exists_isSoficApprox_and_normRank_sub_foelnerTruncMatrix_lt`.
- `Papers/arxiv-2602.05039/GroupAlgebraSofic.lean`: `isLinearSoficApprox_permLinearExtension` and `isLinearSoficApprox_permAlgExtension`.
- `Papers/arxiv-2602.05039/WeakStability.lean`: padding/amplification operators, `nonUnitalGroupRepToGL`, `IsWeaklyStable`, `isWeaklyStable_iff_forall_lift`, `IsRankStable`, `IsRankStableOn`, and `exists_isLinearSoficApprox_of_tendsto_atTop`.
- `Papers/arxiv-2602.05039/GroupAlgebraStability.lean`: `isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox`, `isResiduallyFiniteDim_of_isWeaklyStable` (targeting `Algebra.IsResiduallyFiniteDim`), `isWeaklyStable_monoidAlgebra_iff_residuallyFinite`, and `isWeaklyStable_monoidAlgebra_iff_residuallyFinite_of_fg`.
- `Papers/arxiv-2602.05039/AbelsGroup.lean`: `AbelsGroup` (over `Rat.subringInvPrime`), five-generator finite generation, solvability, amenability, and soficity of the central quotient.
- `Papers/arxiv-2602.05039/AbelsGroupProperties.lean`: bi-orderability, `IsDomain (MonoidAlgebra K (AbelsGroup p))`, residual finiteness via Mal'cev's theorem, non-residual-finiteness of the central quotient, and Mal'cev representation rank bounds.
- `Papers/arxiv-2602.05039/AbelsStability.lean`: `isWeaklyStable_monoidAlgebra_abelsGroup`, `not_isRankStable_monoidAlgebra_abelsGroup`, `not_isRankStable_complex_abelsGroup`, and `exists_weaklyStable_not_isRankStable_complex`.

Shared `PaperLib` modules used for reusable upstream theory:
- `PaperLib.LinearAlgebra.Matrix.NormRank`: `Matrix.normRank`, orthogonal-idempotent rank additivity, and `Ring.IsRankFunction` on matrix rings.
- `PaperLib.LinearAlgebra.Matrix.RankUltraproduct`: `Matrix.Ultraproduct`, `Filter.Germ` ultrapower scalar structure, unit lifting (`exists_gl_mk_eq_unit`), and diagonalization conjugacy (`exists_unit_conj_mk_eq_iff`).
- `PaperLib.LinearAlgebra.LinearMap.LocallyLinearlyDependent`: `LinearMap.IsLocallyLinearlyDependent` and the Brešar–Meshulam–Šemrl theorem over both finite and infinite fields (`LinearMap.exists_finrank_range_le_of_isLocallyLinearlyDependent`).

## Scope and Design Notes

- **Truthful scope vs. background citations**: Every definition, lemma, proposition, theorem, corollary, and concrete example proved by Bachner in `arXiv:2602.05039v3` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two compiled-statement adjustments documented with compiling counterexamples in `## Formalization Notes`. External background theorems cited only in prose for orientation and not used in any proof—namely Elek's paradoxical-decomposition and invariant-measure characterizations of amenable algebras, Bartholdi's converse (`K[Γ]` amenable implies `Γ` amenable), Arzhantseva–Păunescu's converse (`Γ` linear sofic implies `K[Γ]` linear sofic; the forward direction `isLinearSoficGroup_of_isLinearSoficAlgebra` is formalized), Elek's graph-hyperfiniteness characterization, Kropholler–Linnell–Moody's division-ring embedding for arbitrary torsion-free elementary amenable groups (for `AbelsGroup p`, `IsDomain (MonoidAlgebra K (AbelsGroup p))` is proved unconditionally via bi-orderability and `UniqueProds`), and Becker–Lubotzky–Thom's permutation non-stability of `A_p`—remain external background citations.
- **Definitional refinements**:
  - `IsAmenableAlgebra` uses `dim(W n ⊔ V * W n) / dim(W n) → 1` over all finite-dimensional subspaces `V`, avoiding the degenerate `V = ⊥` (`dim(⊥ * W n) = 0`) and zero-divisor ideals while equaling the literal ratio `dim(V * W n) / dim(W n) → 1` over all `V ≠ ⊥` under `[IsDomain A]` (`isAmenableAlgebra_iff_forall_ne_bot`).
  - `IsDApprox` includes `0 < d`, excluding the `d = 0` division-by-zero edge case.
  - `IsRootVector K S d φ W v` records `d`-multiplicativity on `wordSubmodule K S d` at `v` together with injectivity of `w ↦ φ w *ᵥ v` on `W`, matching the paper's use in `lem:root` and `thm:main`.
  - `areUniformlyConjugate_of_isLinearSoficApprox` and `exists_and_unique_isLinearSoficApprox` hold for arbitrary matrix-size sequences `n : ℕ → ℕ` without assuming `n k` is either bounded or tends to `∞` (using small-`n_k` vs. large-`n_k` splitting when `A` is finite-dimensional, and `tendsto_atTop_of_isLinearSoficApprox_of_infinite` when `A` is infinite-dimensional).
  - `isWeaklyStable_monoidAlgebra_iff_residuallyFinite_of_fg` makes `[Group.FG Γ]` explicit in accordance with the standing finite-generation convention of Section 2.
