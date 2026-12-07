# Formalization of `arXiv:2607.10861`: *Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and algorithms in Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, *Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations* (`arXiv:2607.10861`, submitted `2026-07-12`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations*
- **Author(s)**: Yongcun Song, Luhao Xue, Xiaoming Yuan, Hangrui Yue
- **Copyright**: Copyright © 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, Hangrui Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10861 (`arXiv:2607.10861v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2607.10861` (`Part_I_Final.tex`, submitted `2026-07-12`).
- **Hilbert-space generality**: All carriers and convergence theorems are formalized over arbitrary real Hilbert spaces without finite-dimensionality restrictions, accompanied by explicit curved witnesses on both `S² ⊂ EuclideanSpace ℝ (Fin 3)` and the infinite-dimensional Hilbert sphere `S^∞ ⊂ lp (fun _ : ℕ ↦ ℝ) 2` using non-orthogonal tangent projections.

## Section-to-Module Mapping

| Paper Section | Content Covered | Lean Module |
|:--- |:--- |:--- |
| §1.1, §2 | Ambient Hilbert submanifolds `M`, tangent spaces `T_x M`, possibly non-orthogonal projections `P_x`, global `C^2` retractions `R_x`, coercive `C^2` objectives `J`, surjective affine constraints `B x = c` | [`Defs.lean`](Papers/arxiv_2607_10861/Defs.lean) |
| §1.1, §2, §3.1, §5.1–5.2 | Feasible set `M^B`, tangent space `T_x M^B`, coupled operators `S_x`, `L_x`, `Λ_x`, `P_x^B`, Riemannian gradient `grad J^B(x)`, and standing assumptions | [`Operators.lean`](Papers/arxiv_2607_10861/Operators.lean) |
| §3.1 | Transversality vs. submersion equivalence, constructive right inverse `R_x`, Proposition 3.1, Corollary 3.1 (slice charts and tangent space of `M^B`), Remark 3.2 | [`Transversality.lean`](Papers/arxiv_2607_10861/Transversality.lean) |
| §3.2–3.3 | Implicit local retraction `R_x^B` (Lemma 3.1), Theorem 3.1 (first- and second-order directional derivatives), Proposition 3.2 (feasible tangent projection `P_x^B`) | [`Retraction.lean`](Papers/arxiv_2607_10861/Retraction.lean) |
| §4 | Pullback objective `J_x^B`, auxiliary Riesz operator `π_x`, directional derivatives `(4.4)`, Theorem 4.1 (`grad J^B(x)`, `Hess J_x^B(0) = Hess J(x) + π_x`, second-order Taylor expansions) | [`Derivatives.lean`](Papers/arxiv_2607_10861/Derivatives.lean) |
| §5.1–5.2 | Lax--Milgram inverse bounds `(5.3)` and `(5.11)`, Definition 5.1 inf--sup characterization, Remark 5.2 transverse angle sine bounds, Proposition 5.1 | [`UniformCoercivity.lean`](Papers/arxiv_2607_10861/UniformCoercivity.lean) |
| §5.3 | Uniform contraction radius `(Δ_s, r)` (Theorem 5.1), uniform `C^2` implicit correction `δ_x` and Neumann inverse bound `(5.25)` (Theorem 5.2), `𝓝 0` bridge to §3–4 | [`UniformRadius.lean`](Papers/arxiv_2607_10861/UniformRadius.lean) |
| §5.4–5.5 | Uniform directional second-order retraction bounds (Theorem 5.3), radially Lipschitz-`C^1` regularity (Definition 5.2, Theorem 5.4, Proposition 5.2), uniform gradient and Hessian bounds (Theorem 5.5) | [`UniformRegularity.lean`](Papers/arxiv_2607_10861/UniformRegularity.lean) |
| §6 | Operator bounds on `P_x^B` (Lemmas 6.1–6.2), projection-induced Riemannian metric `g̃_x`, continuity via ambient extensions `Â_x`/`K̂_x`, exact gradient `G_x` (Proposition 6.1), uniform norm and angle equivalences (Corollary 6.1) | [`MetricGradient.lean`](Papers/arxiv_2607_10861/MetricGradient.lean) |
| §7 | Feasible sublevel set `X`, Riemannian line-search Algorithms 1--2, Assumption 7.1, Remark 7.1, Lemma 7.1 (sufficient decrease), Theorem 7.1 (`‖grad J^B(x^k)‖ → 0`), constructive projected-gradient sequence | [`LineSearch.lean`](Papers/arxiv_2607_10861/LineSearch.lean) |
| §8.1 | Local quadratic model `m_k`, Algorithm 3 trust-region updates, Algorithm 4 weak Riesz characterizations, projection-induced CG--Steihaug Algorithm 5, Propositions 8.1--8.3, Lemmas 8.1--8.2, Remark 8.5 | [`TrustRegionCG.lean`](Papers/arxiv_2607_10861/TrustRegionCG.lean) |
| §8.2 | Model-accuracy bound `(8.19)`, Algorithm 3 sublevel invariance and monotonicity, Theorem 8.1 (`liminf_{k → ∞} ‖grad J^B(x^k)‖ = 0`), joint Algorithm 3 + Algorithm 5 constructive existence | [`TrustRegionConvergence.lean`](Papers/arxiv_2607_10861/TrustRegionConvergence.lean) |
| Witnesses | Polymorphic curved unit-sphere carrier (`SphereWitnessBase.lean`) and concrete non-degenerate finite- (`S² ⊂ ℝ³`) and infinite-dimensional (`S^∞ ⊂ ℓ²`) witnesses with non-orthogonal `P_x`/`P_x^B` (`Witnesses.lean`) | [`SphereWitnessBase.lean`](Papers/arxiv_2607_10861/SphereWitnessBase.lean), [`Witnesses.lean`](Papers/arxiv_2607_10861/Witnesses.lean) |

## Verification

- **Lean build**: `lake build`
- **Linters & module system**: `lake exe runLinter --no-build` and `lake exe module-system 'Papers.arxiv_2607_10861'`
- **Axioms**: `lake exe axioms --module 'Papers.arxiv_2607_10861'`
