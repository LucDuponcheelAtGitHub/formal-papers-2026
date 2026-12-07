# Radii of Concavity for Subclasses of Univalent Functions Associated with the Exponential Mapping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Pradip Das and Nabadwip Sarkar
- **Source**: `arXiv:2609.26154v1` (`final__1_.tex`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Radii of Concavity for Subclasses of Univalent Functions Associated with the Exponential Mapping*
- **Author(s)**: Pradip Das, Nabadwip Sarkar
- **Copyright**: Copyright © 2026 Pradip Das, Nabadwip Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26154 (`arXiv:2609.26154`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, auxiliary lemmas, main radius-of-concavity theorems, extremal function constructions, monotonicity and comparison remarks, and numerical table bounds in `arXiv:2609.26154`:

- The analytic concave class $\mathcal{C}_c(A)$ (`Complex.IsConcaveAnalytic`) is formalized directly via the Avkhadiev–Wirths analytic characterization $\mathrm{Re}\{T_f(z)\} > 0$ on $\mathbb{D}$ used in Definition 1.1 and Theorems 3.1–3.2, and instantiated on non-degenerate conformal mappings ($z \mapsto z/(1 - z)$ for all $A \in (1, 2]$ and the Koebe function $k(z) = z/(1 - z)^2$ at $A = 2$).
- Univalence of the starlike extremal function $f_0$ is proved unconditionally via a winding-number starlike univalence criterion (`Complex.isSchlicht_of_re_logDerivNormalized_pos`), and univalence of the convex extremal function $f_1$ via analytic convexity (`Complex.IsMaMindaConvex.isSchlicht`), using Dieudonné's lemma (`Complex.IsSchwarzMap.norm_mul_deriv_sub_le`) proved from the infinitesimal Schwarz–Pick inequality.
- All twelve 8-decimal-place approximations in Table 1 (`Complex.table1_bounds`) are rigorously certified using degree-7 Taylor polynomial enclosures for $\exp$ on $[0, 1]$.

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction, §1.1–1.2 Concave Class & Radius, §2 Lemmas 2.1–2.2, §3 $\Phi_1, \Phi_2$ Roots | [`Basic.lean`](Papers/arxiv_2609_26154/Basic.lean) | `Complex.expUnitBallDomain`, `Complex.IsExpStarlike`, `Complex.IsExpConvex`, `Complex.avkhadievWirthsOp`, `Complex.IsConcaveAnalytic`, `Complex.IsConcavityRadius`, `Complex.radiusOfConcavity`, `Complex.exp_schwarz_norm_bounds`, `Complex.re_exp_schwarz_ge`, `Complex.dieudonne_norm_le`, `Complex.expStarlikePhi`, `Complex.expConvexPhi`, `Complex.expStarlikeConcavityRadius`, `Complex.expConvexConcavityRadius` |
| §3 Theorems 3.1–3.2 (Radii of Concavity & Sharpness), §4 Remark 4.1(3) | [`ConcavityRadii.lean`](Papers/arxiv_2609_26154/ConcavityRadii.lean) | `Complex.expStarlikeExtremal`, `Complex.isExpStarlike_expStarlikeExtremal`, `Complex.re_avkhadievWirthsOp_pos_of_isExpStarlike`, `Complex.expStarlikeConcavityRadius_sharp`, `Complex.isConcavityRadius_expStarlike`, `Complex.radiusOfConcavity_expStarlike`, `Complex.expConvexExtremal`, `Complex.isExpConvex_expConvexExtremal`, `Complex.re_avkhadievWirthsOp_pos_of_isExpConvex`, `Complex.expConvexConcavityRadius_sharp`, `Complex.isConcavityRadius_expConvex`, `Complex.radiusOfConcavity_expConvex` |
| §4 Table 1 & Remark 4.1(1)–(2) (Monotonicity, Comparison, Numerical Bounds) | [`NumericalTrends.lean`](Papers/arxiv_2609_26154/NumericalTrends.lean) | `Complex.strictMonoOn_expStarlikeConcavityRadius`, `Complex.strictMonoOn_expConvexConcavityRadius`, `Complex.expStarlikeConcavityRadius_lt_expConvexConcavityRadius`, `Complex.table1_bounds` |
| Umbrella re-export | [`Papers/arxiv_2609_26154.lean`](Papers/arxiv_2609_26154/) | Re-exports `Basic`, `ConcavityRadii`, and `NumericalTrends` |
