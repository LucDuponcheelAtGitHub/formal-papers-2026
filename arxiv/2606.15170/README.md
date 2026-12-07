# The Dunford-Choquet Integral (`arXiv:2606.15170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Youcef Askoura, *The Dunford-Choquet integral* (`arXiv:2606.15170v1`).

## Formalization Notes

All location references below refer to the compiled LaTeX source
`Dunford-Choquet22122018_copie_ArXiv.tex` (`arXiv:2606.15170v1`).

### 1. Theorem 1 (`\label{DCBT}`, lines 210 and 220): Topological vs. sequential weak\* continuity

- **Compiled claim**: Theorem 1 (`\label{DCBT}`, line 210) asserts that if $\nu$ is sub-additive and continuous from above and $\int_\Omega \|f\| \chi_E \, d\nu < +\infty$, then $I_f(E) : X^* \to \mathbb{R}$ is continuous for the weak\* topology on $X^*$. The proof (line 220) opens with *"From Eberlein-\v Smulian Theorem, we can use sequences to describe continuity."*
- **Mathematical gap**: The weak\* topology on $X^*$ for an infinite-dimensional Banach space $X$ is not sequential, and the Eberlein–Šmulian theorem concerns weak compactness in $X$ rather than continuity of nonlinear functions in the weak\* topology on $X^*$. While sequential weak\* continuity of $I_f(E)$ holds unconditionally on all of $X^*$, global topological weak\* continuity on $X^*$ can fail even when $X$ is a separable Hilbert space.
- **Counterexample in Lean**: `Papers.arxiv_2606_15170.not_continuousAt_dunfordChoquetIntegral_weakDual_lpTwo_zero` and `Papers.arxiv_2606_15170.lpTwoCounterexample_summary` in [`WeakStarContinuity.lean`](Papers/arxiv_2606_15170/WeakStarContinuity.lean) take $\Omega = \mathbb{N}$, $E = \mathbb{N}$, the separable Hilbert space $X = \ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), the monotone, submodular (hence subadditive), order-continuous capacity `lpTwoCounterexampleCap` with weights $(n+1)^{-1/2}$, and $f(n) = e_n$ (`lpTwoBasisMap`), satisfying $\|f(n)\| = 1$ everywhere (so $\int_\mathbb{N} \|f\|\chi_E \, d\nu = 1 < \infty$). For the scaled coordinate functionals $x_m^* = \sqrt{m+1}\, e_m^*$ (`lpTwoScaledCoord m`), $I_f(E)(x_m^*) = 1$ for every $m$, whereas $0$ lies in the weak\* closure of $\{x_m^* : m \in \mathbb{N}\}$ (`zero_mem_closure_range_lpTwoScaledCoord`) and $I_f(E)(0) = 0$.
- **Adjusted formulations proved in Lean** (all in [`WeakStarContinuity.lean`](Papers/arxiv_2606_15170/WeakStarContinuity.lean)):
  - Sequential weak\* continuity on all of `WeakDual ℝ X` for every Banach space `X` (`seqContinuous_dunfordChoquetIntegral_weakDual`, `tendsto_dunfordChoquetIntegral_of_tendsto_weakDual`).
  - Global operator-norm continuity on `StrongDual ℝ X` (`continuous_dunfordChoquetIntegral_strongDual`).
  - Topological weak\* continuity on every closed ball and every norm-bounded subset of `WeakDual ℝ X` when `X` is separable (`continuousOn_dunfordChoquetIntegral_weakDual_closedBall`, `continuousOn_dunfordChoquetIntegral_weakDual_of_isBounded`).
  - Global topological weak\* continuity on `WeakDual ℝ X` when `X` is finite-dimensional (`continuous_dunfordChoquetIntegral_weakDual_of_finiteDimensional`).

### 2. Proposition 1(1) (lines 275 and 284): $\nu$-null sets need not be $I_f$-null

- **Compiled claim**: Under the standing assumption that $\nu$ is a finite monotone capacity (line 173), Proposition 1(1) (lines 275 and 284) states that if $E \in \mathcal{A}$ is $\nu$-null, then $E$ is $I_f$-null, reasoning at line 284 that *"since $\nu(Z \cap E) = 0$, $\int_\Omega x^* f \chi_{Z \cap E} \, d\nu = 0$, for every $x^* \in X^*$."*
- **Mathematical gap**: Under monotonicity alone, $\nu(Z \cap E) = 0$ forces the upper integral over $t > 0$ of $\chi_{Z \cap E}(x^* \circ f)$ to vanish, because $\{ \omega : \chi_{Z \cap E}(\omega) x^*(f(\omega)) > t \} \subseteq Z \cap E$ when $t > 0$. However, for $t < 0$, the level set contains $(Z \cap E)^c$, so the asymmetric lower integral depends on $\nu((Z \cap E)^c) - \nu(\Omega)$, which need not vanish when $\nu$ is not null-additive and $x^* \circ f$ takes negative values on $Z \cap E$.
- **Counterexample in Lean**: `Papers.arxiv_2606_15170.prop1_part1_counterexample` and `Papers.arxiv_2606_15170.not_isIndefiniteNull_singleton_true_unanimityBoolCapacity` in [`IndefiniteCapacity.lean`](Papers/arxiv_2606_15170/IndefiniteCapacity.lean) take $\Omega = \mathrm{Bool}$, $X = \mathbb{R}$, $\nu = \mathrm{unanimityBoolCapacity}$ ($\nu(A) = 1$ if $A = \mathrm{Bool}$ and $0$ otherwise — finite, monotone, supermodular, and order-continuous), $E = \{\mathrm{true}\}$, and $f \equiv -1$. Then $E$ is $\nu$-null and $f$ is Dunford–Choquet integrable, yet $I_f(\{\mathrm{true}\})(\mathrm{id}_{\mathbb{R}}) = -1 \neq 0$, so $E$ is not $I_f$-null.
- **Adjusted formulations proved in Lean** (all in [`IndefiniteCapacity.lean`](Papers/arxiv_2606_15170/IndefiniteCapacity.lean)):
  - Under null-additivity of $\nu$: `isIndefiniteNull_of_isNull`.
  - Under subadditivity of $\nu$ (which implies null-additivity for monotone capacities): `isIndefiniteNull_of_isNull_of_isSubadditive`.
  - Pointwise without null-additivity whenever $x^*(f(\omega)) \geq 0$ for all $\omega \in E$: `dunfordChoquetIntegral_inter_eq_zero_of_isNull_of_nonneg`.

### 3. Proof reduction in Proposition 1(3) (line 297)

- **Compiled step**: Proposition 1(3) (line 277) states correctly that if $\nu$ is null-additive then $I_f$ is null-additive (which, by line 271, means $I_f(E \cup Z) = I_f(E)$ for every measurable $E$ and every $I_f$-null set $Z$). However, the proof at line 297 assumes *"Let $E, Z \in \mathcal{A}$ such that $Z$ is $\nu$-null"*, which does not cover arbitrary $I_f$-null sets $Z$ because an $I_f$-null set need not be $\nu$-null (for instance when $f \equiv 0$, as noted at line 321; formalized in `exists_isIndefiniteNull_zero_not_isNull`).
- **Resolution in Lean**: The statement of Proposition 1(3) holds unconditionally (`isIndefiniteNullAdditive_of_isNullAdditive` in [`IndefiniteCapacity.lean`](Papers/arxiv_2606_15170/IndefiniteCapacity.lean)) by proving directly from $I_f$-nullity of $Z$ and monotonicity of $\nu$ that every positive tail slice $Z \cap \{ \omega : x^*(f(\omega)) > t \}$ ($t > 0$) and every negative tail slice $(Z \setminus E) \cap \{ \omega : x^*(f(\omega)) \leq t \}$ ($t < 0$) is $\nu$-null, and then applying null-additivity of $\nu$. The $\nu$-null special case matching line 297 is also recorded separately (`dunfordChoquetIntegral_union_of_isNull`).

## Source & Attribution

- **Title**: *The Dunford-Choquet integral*
- **Author(s)**: Youcef Askoura
- **Copyright**: Copyright © 2026 Youcef Askoura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15170 (`arXiv:2606.15170v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers.arxiv_2606_15170` and its supporting `PaperLib` modules is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

All results from `Dunford-Choquet22122018_copie_ArXiv.tex` (`arXiv:2606.15170v1`) are formalized in `Papers.arxiv_2606_15170`, subject to two mathematical repairs documented with compiling counterexamples in `## Formalization Notes`:
1. **Theorem 1**: global topological weak\* continuity on $X^*$ fails in infinite dimensions (disproved on $X = \ell^2(\mathbb{N}, \mathbb{R})$); we prove unconditional sequential weak\* continuity on all of $X^*$, global operator-norm continuity, topological weak\* continuity on norm-bounded subsets when $X$ is separable, and global topological weak\* continuity when $X$ is finite-dimensional.
2. **Proposition 1(1)**: a $\nu$-null set need not be $I_f$-null for a general monotone capacity when $x^* \circ f$ takes negative values (disproved on $\mathrm{Bool}$ with `SetCapacity.unanimityBoolCapacity`); we prove it under null-additivity, under subadditivity, and pointwise whenever $x^* \circ f \geq 0$ on $E$.

## Module Map

### Paper Modules (`Papers/arxiv_2606_15170/`)

- [`Papers/arxiv_2606_15170.lean`](Papers/arxiv_2606_15170/) — root umbrella re-exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2606_15170/Defs.lean) — Definition 1, weak Choquet integrability (`IsWeaklyChoquetIntegrableOn`, `IsWeaklyChoquetIntegrable`, `IsDunfordChoquetIntegrable`, `dunfordChoquetIntegral`), Remark 1 specialization to `MeasureTheory.dunfordExpectation`, Remarks 2–3 two-measure supermodular example (`remarkThreeCap` realizing `min α (2 * α)` outside `ℝ**`), Remark 4 positive homogeneity (`dunfordChoquetPosHom`), and `ℋ`-space norm bound (`dunfordChoquetBoundedPosHom`).
- [`WeakStarContinuity.lean`](Papers/arxiv_2606_15170/WeakStarContinuity.lean) — Theorem 1, capacity continuity upgrade (`isContinuousFromBelow_and_isContinuous_of_subadditive`), tail envelopes (`upperWeakEnvelope`, `lowerWeakEnvelope`), sequential weak\* continuity (`seqContinuous_dunfordChoquetIntegral_weakDual`), the post-Theorem 1 remark's dominated-convergence proof (`tendsto_dunfordChoquetIntegral_via_dominated`), sharp topological repairs (`continuous_dunfordChoquetIntegral_strongDual`, `continuousOn_dunfordChoquetIntegral_weakDual_closedBall`, `continuous_dunfordChoquetIntegral_weakDual_of_finiteDimensional`), and the Hilbert-space counterexample (`lpTwoCounterexample_summary`).
- [`IndefiniteCapacity.lean`](Papers/arxiv_2606_15170/IndefiniteCapacity.lean) — Subsection 2.1: $\mathcal{H}_0$-valued capacity `indefiniteDunfordChoquet`, $I_f$-nullity and null-additivity (`IsIndefiniteNull`, `IsIndefiniteNullAdditive`), Proposition 1(1) counterexample (`prop1_part1_counterexample`) and repairs (`isIndefiniteNull_of_isNull`, `isIndefiniteNull_of_isNull_of_isSubadditive`, `dunfordChoquetIntegral_inter_eq_zero_of_isNull_of_nonneg`), Proposition 1(2) via Hahn-Banach separation (`isNull_of_isIndefiniteNull`) and sharpness (`exists_isIndefiniteNull_zero_not_isNull`), Proposition 1(3) (`isIndefiniteNullAdditive_of_isNullAdditive` and `dunfordChoquetIntegral_union_of_isNull`), Definition 2 (`IsWeaklySubadditive`, `IsWeaklySuperadditive`), and Proposition 2 `\label{PWA}` (`isWeaklySubadditive_dunfordChoquetIntegral`, `isWeaklySuperadditive_dunfordChoquetIntegral`).
- [`NormContinuity.lean`](Papers/arxiv_2606_15170/NormContinuity.lean) — bounded norm condition (`HasBoundedNormCondition`), $\mathcal{H}$-valued indefinite capacity (`indefiniteDunfordChoquetBounded`), Theorem 2 `\label{TCON}` (proved directly for all real normed spaces via `norm_indefiniteDunfordChoquetBounded_sub_le` and `tendsto_choquetIntegral_indicator_antitone_empty`, alongside the source proof's positive/negative-part lemmas `dunfordChoquetPosPart` and `dunfordChoquetNegPart`), Comment 1 restricted vs. indicator integral separation (`restrictedDunfordChoquetIntegral`, `dunfordChoquetIntegral_ne_restricted_unanimityBoolCapacity`, `restrictedDunfordChoquetIntegral_not_weaklySuperadditive`), and Comment 2 Zorn's-lemma monotone extension (`PartialMonotoneExtension`, `exists_monotoneOn_univ_extension_zorn`, `dunfordChoquetIntegral_congr_of_measurableSet`, `exists_monotoneOn_univ_extension_dunfordChoquetIntegral`).

### Shared Supporting Libraries (`PaperLib/`)

- [`PaperLib/Analysis/Convex/BoundedPosHom.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/BoundedPosHom.lean) — positively homogeneous submodule `Convex.posHomSubmodule` ($\mathcal{H}_0$), Banach space `Convex.BoundedPosHomFun` ($\mathcal{H}$), isometric dual embedding `StrongDual.toBoundedPosHomFun`, and nonlinear witness `Convex.minRealPosHom`.
- [`PaperLib/MeasureTheory/Capacity/SetCapacity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Capacity/SetCapacity.lean) — monotone, subadditive, submodular, supermodular, continuous, and null-additive set capacities, conjugate capacities, outer extensions, `supWeightCapacity`, `unanimityBoolCapacity`, and `cofiniteIndicatorCapacity`.
- [`PaperLib/MeasureTheory/Integral/Choquet/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/Choquet/Basic.lean) — asymmetric Choquet profiles, `IsChoquetIntegrable`, `IsChoquetIntegrableOn`, monotonicity, comonotone constant translation, null invariance, finite-measure equivalence, and capacity restriction separation.
- [`PaperLib/MeasureTheory/Integral/Choquet/DominatedConvergence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/Choquet/DominatedConvergence.lean) — Choquet modulus bounds and dominated convergence theorem.
- [`PaperLib/MeasureTheory/Integral/Choquet/Subadditivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/Choquet/Subadditivity.lean) — Choquet subadditivity for submodular capacities and superadditivity for supermodular capacities.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_15170'
lake exe axioms --module 'Papers.arxiv_2606_15170'
```
