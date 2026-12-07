# Topological Shadowing for Linear Operators (`arXiv:2608.12862v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Y. Yang and C. A. Morales, *"Topological shadowing for linear operators"* (`arXiv:2608.12862v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

All definitions, lemmas (Lemmas 1–8), and main theorems (Theorems A, B, and C) in Y. Yang and C. A. Morales, *"Topological shadowing for linear operators"* (`arXiv:2608.12862v1`, `topological_shadowing_for_linear_operators_arxiv1.tex`) hold as stated and are formalized without strengthening any hypothesis or weakening any conclusion.

During formalization of Section 2, two intermediate assertions inside the source proofs required alternative proof steps in Lean 4. Both discrepancies are accompanied by machine-checked counterexamples on canonical carriers in `Papers/arxiv_2608_12862/Witnesses.lean`.

---

### 1. Boundedness of $\log h$ in the Proof of Lemma 3 (`\label{viva}`, line 269, `arXiv:2608.12862v1`)

- **Source passage**: In the proof of Lemma 3 (`\label{viva}`, lines 268–272 of `topological_shadowing_for_linear_operators_arxiv1.tex`), to extend a bounded positive continuous function $h \colon E \to (0, \infty)$ from a closed subset $E \subseteq Y$ to a bounded positive continuous function $H \colon Y \to (0, \infty)$, the proof writes:
  > *"In fact, if $h$ is continuous, positive and bounded, then $\log h \colon E \to \mathbb{R}$ is well-defined, continuous and bounded."*
- **Note**: When $E$ is noncompact, a continuous positive bounded function $h \colon E \to (0, \infty)$ can satisfy $\inf_{x \in E} h(x) = 0$, in which case $\log h$ is unbounded below.
- **Counterexample**: `Papers.arxiv_2608_12862.lemma_viva_log_unbounded_counterexample` (`Papers/arxiv_2608_12862/Witnesses.lean`) exhibits $h \in C^+(\mathbb{R})$ defined by $h(x) = (1 + x^2)^{-1}$, proving that $h(\mathbb{R}) \subseteq (0, 1]$ is bounded while $(\log \circ h)(\mathbb{R}) = (-\infty, 0]$ is unbounded in $\mathbb{R}$.
- **Resolution in Lean 4**: The extension claim itself (lines 268 and 276–277) and Lemma 3 remain valid as stated: `Dynamics.PositiveContinuousMap.exists_bounded_extension_of_isClosed` (`PaperLib/Dynamics/Topological/TopologicalShadowing.lean`) extends $h$ directly into the convex open half-line $(0, \infty)$ as a bounded continuous function via Mathlib's `BoundedContinuousFunction.exists_forall_mem_domRestrict_eq_of_closed`, and `Papers.arxiv_2608_12862.HasTopologicalBoundedShadowing.restrict_boundedOrbitSet` (`Papers/arxiv_2608_12862/Defs.lean`) proves Lemma 3 with its exact hypotheses.

---

### 2. Existence of Finite $\delta$-Chains in the Proof of Lemma 5 (`\label{l1}`, lines 330–332, `arXiv:2608.12862v1`)

- **Source passage**: In the proof of Lemma 5 (`\label{l1}`, lines 327–332 of `topological_shadowing_for_linear_operators_arxiv1.tex`), for a linear isometry $L \colon X \to X$ of a nontrivial Banach space, $\delta \in C^+(X)$ associated with $\varepsilon \equiv 1$, and an arbitrary $x \in X$, the proof writes:
  > *"Choose a sequence $0 = q_0, q_1, \dots, q_r = x$ such that $\|q_{i+1} - q_i\| \le \delta(L^{i+1}(q_i))$ for $0 \le i \le r - 1$."*
- **Note**: Because the step-size bound $\delta(L^{i+1}(q_i))$ depends on the forward iterate $L^{i+1}(q_i)$ rather than remaining uniformly bounded away from zero along the noncompact orbit $\{L^n(q) : n \ge 1\}$, such a finite chain need not exist when $X$ is infinite-dimensional and $\delta(y)$ decays rapidly along coordinates shifted by $L^{i+1}$.
- **Counterexample**: `Papers.arxiv_2608_12862.lemma_l1_chain_counterexample` (`Papers/arxiv_2608_12862/Witnesses.lean`) constructs on the nontrivial complex Hilbert space $X = \ell^2(\mathbb{Z})$ (`lp (fun _ : ℤ ↦ ℂ) 2`), with the unitary bilateral shift $L(\psi)_n = \psi_{n+1}$ (`JacobiOperator.bilateralShift.toContinuousLinearEquiv`), the basis vector $x_0 = e_0$, and the positive continuous function
  $$
  \delta(y) = \frac{1}{16 \Bigl(1 + \sum_{k=0}^{\infty} 4^k \max\bigl(0, |y_{-(k+1)}| - \tfrac{1}{4}\bigr)\Bigr)} \in C^+\bigl(\ell^2(\mathbb{Z})\bigr),
  $$
  proving that $L$ is a linear isometry (`Isometry`) and that no finite sequence $q_0, \dots, q_r \in \ell^2(\mathbb{Z})$ satisfies $q_0 = 0$, $q_r = x_0$, and $\|q_{i+1} - q_i\| \le \delta(L^{i+1}(q_i))$ for all $0 \le i < r$: once $|(q_i)_0| \ge 1/2$, we have $|(L^{i+1}(q_i))_{-(i+1)}| = |(q_i)_0| \ge 1/2$, forcing $\delta(L^{i+1}(q_i)) \le \frac{1}{4} \cdot 4^{-i}$ so the remaining steps have total norm strictly less than $7/16$.
- **Resolution in Lean 4**: Lemma 5 itself holds in full generality on every nontrivial Banach space. In `Papers.arxiv_2608_12862.not_hasTopologicalBoundedShadowing_of_isometry` (`Papers/arxiv_2608_12862/LinearIsometry.lean`), the proof splits on whether the two-sided orbit $\mathcal{O} = \{L^n(u) : n \in \mathbb{Z}\}$ of a unit vector $u$ is totally bounded: if $\mathcal{O}$ is totally bounded, $[0, 3] \cdot \overline{\mathcal{O}}$ is compact so $\delta$ has a positive minimum along the rescaled orbit segments; if $\mathcal{O}$ is not totally bounded, separated forward and backward orbit balls carry a decaying error tolerance $\varepsilon \in C^+(X)$ against which a single-jump bounded $\delta$-pseudo-orbit admits no $\varepsilon$-shadowing point.

## Source & Attribution

- **Title**: *Topological shadowing for linear operators*
- **Author(s)**: Y. Yang, C. A. Morales
- **Copyright**: Copyright © 2026 Y. Yang, C. A. Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12862 (`arXiv:2608.12862v1`, submitted 2026-08-13); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open conjecture**: The paper's open spectral conjecture (Section 1, lines 145–147) — that an invertible bounded linear operator on a nontrivial complex Banach space has the topological shadowing property if and only if its spectrum lies either in the open unit disk $\mathbb{D}$ or outside its closure $\mathbb{C} \setminus \overline{\mathbb{D}}$ — is defined as a `Prop` predicate `Dynamics.TopologicalShadowingSpectrumConjecture` in `PaperLib.Dynamics.LinearDynamics.TopologicalShadowing` (with conditional specialization `Dynamics.TopologicalShadowingSpectrumConjecture.hasTopologicalShadowing_iff`). All other lemmas and theorems are proved unconditionally.
- **Dimension generality**: Whereas line 141 of `arXiv:2608.12862v1` assumes positive dimension for ambient Banach spaces, Theorems A, B, and C hold for all complex Banach/Hilbert spaces (including the zero-dimensional space, where $\sigma(L) = \emptyset$, $\Omega(L) = \{0\}$, and topological shadowing holds trivially) and are formalized at that generality; Lemma 5 (`not_hasTopologicalBoundedShadowing_of_isometry`) and `Dynamics.TopologicalShadowingSpectrumConjecture` carry explicit `[Nontrivial X]`.

## Module Structure

### Shared `PaperLib` Foundations

- `PaperLib/Dynamics/Topological/TopologicalShadowing.lean`: `Dynamics.PositiveContinuousMap` ($C^+(X)$), bounded positive Tietze extension on normal spaces (`PositiveContinuousMap.exists_bounded_extension_of_isClosed`), two-sided and positive topological shadowing (`Dynamics.HasTopologicalShadowing`, `Dynamics.HasTopologicalPositiveShadowing`), Lipeomorphisms (`Dynamics.IsLipeomorphism`), continuous error rescaling (`Dynamics.exists_posContinuousMap_dist_lt`), inverse and Lipeomorphism conjugacy invariance, and equivalence of two-sided and positive topological shadowing on locally compact metric spaces (`Dynamics.hasTopologicalShadowing_iff_hasTopologicalPositiveShadowing`, matching Lemma 2 `\label{preparada}`).
- `PaperLib/Dynamics/LinearDynamics/TopologicalShadowing.lean`: norm-1 characterizations of `Dynamics.IsExpansiveCLM` and `Dynamics.IsUniformlyExpansiveCLM` (from `PaperLib.Dynamics.LinearDynamics.Expansivity.Basic`), hyperbolic continuous linear automorphisms (`Dynamics.IsHyperbolicCLM`), Gelfand spectral-radius decay (`Dynamics.exists_norm_pow_le_of_spectrum_subset_ball`), spectral inversion across the unit circle, and the canonical open conjecture `Dynamics.TopologicalShadowingSpectrumConjecture`.

### Paper Formalization (`namespace Papers.arxiv_2608_12862`)

- `Papers/arxiv_2608_12862/Defs.lean`:
  - Lemma 1: `exists_posContinuousMap_dist_lt_of_metric` (specializing `Dynamics.exists_posContinuousMap_dist_lt`).
  - Topological bounded shadowing (`HasTopologicalBoundedShadowing`), bounded-orbit set (`boundedOrbitSet`), and homeomorphism restriction (`boundedOrbitRestrict`).
  - Lemma 3: `HasTopologicalBoundedShadowing.restrict_boundedOrbitSet`.
  - Lemma 4: `HasTopologicalBoundedShadowing.conj_of_isLipeomorphism`, `hasTopologicalBoundedShadowing_conj_iff_of_isLipeomorphism`.
- `Papers/arxiv_2608_12862/LinearIsometry.lean`:
  - Lemma 5: `not_hasTopologicalBoundedShadowing_of_isometry` (using Mathlib's `Isometry`).
  - Lemma 6: `boundedOrbitSubmodule`, `boundedOrbitSubmodule_eq_bot_of_hasTopologicalShadowing`, and `isExpansiveCLM_of_hasTopologicalShadowing` (using `Dynamics.IsExpansiveCLM`).
- `Papers/arxiv_2608_12862/HyperbolicShadowing.lean`:
  - Mather-adapted normed space (`MatherAdaptedSpace`, `matherAdaptedLinearEquiv`, `isLipeomorphism_matherAdaptedEquiv`, `matherAdaptedLiftCLE`) built on `Dynamics.HasDiscreteDichotomyWith` and `Dynamics.matherAdaptedNorm`.
  - Lemma 7: `spectrum_subset_ball_or_compl_closedBall_of_isHyperbolicCLM`.
- `Papers/arxiv_2608_12862/UniformlyExpansiveShadowing.lean`:
  - Lemma 8: `isHyperbolicCLM_of_isUniformlyExpansiveCLM`.
  - Theorem B: `spectrum_subset_ball_or_compl_closedBall_of_isUniformlyExpansiveCLM`.
- `Papers/arxiv_2608_12862/FiniteDimShadowing.lean`:
  - Theorem A: `finiteDimensional_hasTopologicalShadowing_iff`.
- `Papers/arxiv_2608_12862/NormalOperators.lean`:
  - Theorem C: closedness of $E^c$ via the spectral projection-valued measure of an invertible normal operator (`isClosed_boundedOrbitSet_of_isStarNormal`) and `normal_nonwanderingSet_eq_singleton_zero`.
- `Papers/arxiv_2608_12862/Witnesses.lean`:
  - Concrete nontrivial operator witnesses (`exists_nontrivial_hyperbolic_and_uniformlyExpansive_not_shadowing`, `exists_nontrivial_normal_isometry_not_shadowing`, `exists_nontrivial_scaling_hasTopologicalShadowing`, `exists_fin2_normal_uniformlyExpansive_hasTopologicalShadowing`), plus verified counterexamples (`lemma_viva_log_unbounded_counterexample`, `lemma_l1_chain_counterexample`) for the intermediate proof notes in `## Formalization Notes`.
- `Papers/arxiv_2608_12862.lean`: top-level re-export module.
