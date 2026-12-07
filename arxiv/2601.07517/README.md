# Dually Cone-Boundedness of a Set and Applications (`arXiv:2601.07517v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dually cone-boundedness of a set and applications*
- **Author(s)**: Marius Durea, Elena-Cristina Stamate
- **Copyright**: Copyright © 2026 Marius Durea, Elena-Cristina Stamate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07517 (`arXiv:2601.07517v1`); `arXiv math.OC` (2026-01-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, lemmas, propositions, corollaries, and separating counterexamples across Sections 1–4 of Marius Durea and Elena-Cristina Stamate, *"Dually cone-boundedness of a set and applications"* (`arXiv:2601.07517v1`, `Durea_Stamate_db_arxiv.tex`), strictly inside `namespace Papers.arxiv_2601_07517`.

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or external pillar axioms.

**Statement Discrepancies & Proof Refinements**:
- Three verbatim source claims in `arXiv:2601.07517v1` (`cor_inf` (iv) with `ρ > 0`, `prop_canc_sol` without infimum attainment or closure, and `rmk3` with `(rec \tilde{A})⁻`) fail as written even on `X = ℝ` with `K = [0, ∞)`; all three are formalized with sharp repairs in `HyperbolicAndContinuity.lean` and `Cancellation.lean`, accompanied by explicit Lean counterexamples in `ErrataCounterexamples.lean` and full documentation in [Formalization Notes](#formalization-notes).
- In `Radstrom.lean`, the proof of `pr_con_cl_interior_empty` avoids forming `\operatorname{cl}(\tilde{A} + \bigcap_{i=1}^n \ker x_i^*)` (which need not be dually `K`-bounded before showing `\bigcap_{i=1}^n \ker x_i^* \subseteq K`) by instead testing single-vector ray perturbations `\tilde{K}(A + \{\lambda v\}) \in \mathcal{C}_{K^+}(X)` for all `\lambda \in \mathbb{R}`.

## Canonical Carriers & Upstream Reuse

- **Proper & dual cones**: `ProperCone ℝ X`, `ProperCone.strongDual`, `ProperCone.predual`, `ProperCone.IsSalient`, `ProperCone.IsSolid`, `ProperCone.ofFG`, `ProperCone.nonnegOrthant`, `ProperCone.secondOrderCone`.
- **Polyhedral & recession geometry**: `Set.recessionCone`, `Set.isClosed_recessionCone`, `PointedCone.fg_iff_dualFG`, `TauCeti.exists_hoffman_bound`, `GameTheory.hilbertProjection`.
- **Sequence & function spaces**: `ZeroAtInftyContinuousMap` (`C₀(ℕ, ℝ)` and `dualEquiv`), `WeakDual ℝ X`, `StrongDual ℝ X`, `banach_steinhaus`.
- **Cone compactness & ordered algebra**: `ConeCompactness.IsConeCompact`, `ConeCompactness.IsSeqConeCompact`, `Algebra.GrothendieckAddGroup`, `Metric.hausdorffEDist`, `Seminorm`, `SeminormFamily`, `WithSeminorms`.

## Module Overview & Source Correspondence

| Module | Source lines (`Durea_Stamate_db_arxiv.tex`) | Main formalized items |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2601_07517/Defs.lean) | `145–209`, `273–628`, `1131–1165` | Dual/predual cones (`negDualCone`, `predualCone`, `negPredualCone`), bipolar theorems (`bipolar_convexCone`, `weakStarBipolar_eq_weakStarClosure`), `tilde` identities (`tilde_add_cone`, `tilde_add_tilde`), `IsConeBounded`, `IsDuallyConeBounded`, `mFun`, `excess`, `barrierCone`, `IsHyperbolic`, `IsPseudoHyperbolic`, `negPredualCone_barrierCone`, `weakStarClosure_barrierCone`, `IsParetoMin`, `IsWeakParetoMin`, `HasDuallyConeMinimality`, `IsConeConvex`. |
| [ConeBoundedness.lean](Papers/arxiv_2601_07517/ConeBoundedness.lean) | `227–290`, `363–409`, `442–510` | `lm_dist_con` (`Lemma 2.1`), `prop1` / `prop1_i_iff_ii` / `prop1_ii_imp_iii` (`Proposition 2.2`), `prop2` / `prop2_equiv` (`Proposition 2.4`), `isFG_of_finrank_two` & `cor_dim2` (`Corollary 2.5`), `rmk_inf_fg_dual` (`Remark 2.6`), `isDuallyConeBounded_iff_pos_real_image` (`Remark 2.9`), `prop_xs_weak` (`Proposition 2.10`), `IsWeaklyConeBounded`, `isWeaklyConeBounded_imp_isDuallyConeBounded` & `isConeBounded_of_isWeaklyConeBounded` (`Remark 2.11`). |
| [HyperbolicAndContinuity.lean](Papers/arxiv_2601_07517/HyperbolicAndContinuity.lean) | `542–729` | `isConeBounded_tilde_iff`, `isDuallyConeBounded_tilde_iff`, `cone_subset_recessionCone_tilde`, `recessionCone_tilde_eq_of_isDuallyConeBounded` (`Remark 2.12`), `isConeBounded_iff_isHyperbolic_of_isDuallyConeBounded` (`Remark 2.13`), `isHyperbolic_iff_bddBelow_on_bounded_strongDual`, `isHyperbolic_iff_continuousWithinAt_strongDual_zero`, `rmk3_repaired` (`Remark 2.14`, repaired), `prop_b_h` (`Proposition 2.16`), `bar_tilde_eq_negDualCone` (`Proposition 2.17`), `cor_db_ph` (`Corollary 2.18`), `prop_fg_four_equiv` (`Proposition 2.20`), `cor_fin` (`Corollary 2.21`), `cor_inf` (`Corollary 2.22`, repaired). |
| [Examples.lean](Papers/arxiv_2601_07517/Examples.lean) | `316–357`, `415–432`, `498–510`, `735–873` | `(c₀)₊` dually-bounded non-cone-bounded example (`example_b_b_*`, `Example 2.3`), `ℝ³` ice-cream cone counterexample (`iceCreamCone`, `isSelfDual_iceCreamCone`, `not_fg_iceCreamCone`, `ex_Gos_*`, `ex_Gos_not_isWeaklyConeBounded`, `Example 2.7` / `Remark 2.11`), `mFun` strong discontinuity on `(c₀)₊⁺` (`exMFunSet`, `ex_mFun_not_continuousOn_strongDual`, `Example 2.24`), `ℝ²` continuous non-Lipschitz `mFun` (`exR2Set`, `ex_R2_continuousOn_mFun`, `ex_R2_not_lipschitzOnWith_mFun`, `Corollary 2.25`), Banach `w*`-compact openness (`posFunctionalSet_isOpen_of_completeSpace`), and `c₀₀` counterexample (`ex_c00_not_open`, `Example 2.26`). |
| [Cancellation.lean](Papers/arxiv_2601_07517/Cancellation.lean) | `875–1118` | `pr_Rad_conic_dual` (`Proposition 3.1`), repaired `prop_canc_sol_minimality` & `prop_canc_sol_closure` (`Proposition 3.2`), `lm_equi_star` (`Lemma 3.3`), `pr_equiv_ph2` (`Proposition 3.4`), `pr_cancellation_iff_duallyConeBounded` (converse equivalence). |
| [Pareto.lean](Papers/arxiv_2601_07517/Pareto.lean) | `1128–1219` | `isDuallyConeBounded_iff_hasDuallyConeMinimality` (`Remark 4.2`), `isDuallyConeBounded_and_hasDuallyConeMinimality_of_isSeqConeCompact` & `prop_cone_compact_duallyBounded` (`Proposition 4.3`), and linear scalarization (`isWeakParetoMin_of_strongDual_min`, `exists_weakParetoMin_of_exists_strongDual_min`, `exists_strongDual_min_of_weakParetoMin`, `exists_weakParetoMin_iff_exists_strongDual_min`). |
| [Radstrom.lean](Papers/arxiv_2601_07517/Radstrom.lean) | `1220–1696` | Cancellative ordered monoids (`DuallyConeBoundedHull`, `ConeBoundedHull`, `GoossensMonoid`, `IsNonemptyGoossens`), Rådström vector spaces (`RadstromDuallySpace`, `RadstromConeBoundedSpace`, `RadstromGoossensSpace`), `radstromEmb`, `orderingConeDually` (with `orderingConeDually_pointed`), `orderingConeBounded`, comparison maps (`psiLinearMap_injective`, `psiLinearMap_orderingConeBounded_subset`, `omegaLinearEquiv`), extended Hausdorff norm (`pr_norm_inf_wellDef`, `radstromHausdorffNorm`, `pr_norm_inf_eq_top`, `hausdorffEDist_cone_lt_top_iff`, `rmk_norm_inf_interior_witness`), and seminorm topology `tauP` (`pr_con_cl_isClosed`, `pr_con_cl_interior_empty`). |
| [ErrataCounterexamples.lean](Papers/arxiv_2601_07517/ErrataCounterexamples.lean) | `567–576`, `707–715`, `949–961` | Explicit counterexamples on `(ℝ, [0, ∞))`: `erratum_cor_inf_pos_rho_counterexample`, `erratum_prop_canc_sol_counterexample`, and `erratum_rmk3_sign_counterexample`. |
| [../arxiv-2601.07517.lean](Papers/arxiv_2601_07517/) | `1–1821` | Root aggregator exporting all eight modules. |

## Formalization Notes

All citations below refer to the compiled LaTeX source `Durea_Stamate_db_arxiv.tex` of Marius Durea and Elena-Cristina Stamate, *"Dually cone-boundedness of a set and applications"*, `arXiv:2601.07517v1`. Each discrepancy is witnessed on the canonical Banach space `X = ℝ` ordered by the closed, convex, pointed, solid cone `K = ProperCone.positive ℝ ℝ = [0, ∞)` in [ErrataCounterexamples.lean](Papers/arxiv_2601_07517/ErrataCounterexamples.lean).

---

### 1. Positivity of `\rho` in Corollary 2.22 ( (iv), lines `707–715`)

- **Compiled source statement**: Assertion (iv) of `cor_inf` requires `"there is \rho > 0 such that for every x^* \in K^+, \inf x^*(A) \ge \rho \|x^*\|"`, while asserting the implications `(ii) \Rightarrow (iv) \Leftrightarrow (v)` where `(v)` is `\exists \ell \ge 0,\; A \subset \ell D_X + K`.
- **Discrepancy**: For `A = [0, ∞)` in `X = ℝ` with `K = [0, ∞)`, `A = \{0\} + K` satisfies `(i)`, `(ii)` (`m_A(x^*) = 0` on `K^+`), `(iii)`, `(v)` (with `\ell = 0`), and `(vi)`. Evaluating at the unit positive functional `x^* = \mathrm{id} \in K^+` (`\|x^*\| = 1`) yields `m_A(\mathrm{id}) = 0`, contradicting `\rho \|x^*\| \le m_A(x^*)` for any `\rho > 0`. Compare `cor_fin` (iv) (`Durea_Stamate_db_arxiv.tex:680`), which states `\rho \in \mathbb{R}`.
- **Counterexample**: `Papers.arxiv_2601_07517.erratum_cor_inf_pos_rho_counterexample` ([ErrataCounterexamples.lean](Papers/arxiv_2601_07517/ErrataCounterexamples.lean)).
- **Repaired formalization**: `Papers.arxiv_2601_07517.cor_inf` ([HyperbolicAndContinuity.lean](Papers/arxiv_2601_07517/HyperbolicAndContinuity.lean)) states `∃ ρ : ℝ, ...` matching `cor_fin` (iv) and `prop1` (ii).

---

### 2. Strict Infimum Separation in Proposition 3.2 (, lines `949–961`)

- **Compiled source statement**: For nonempty `A, B, C \subset X` with `\operatorname{int} K \ne \emptyset` and `A, C` dually `K`-bounded, `A + C \subset C + B + \operatorname{int} K` is asserted to imply `A \subset \operatorname{conv} B + \operatorname{int} K`.
- **Discrepancy**: In the proof (`Durea_Stamate_db_arxiv.tex:975`), `x^*(A) + x^*(C) \subset x^*(C) + x^*(B) + (0, \infty)` implies only non-strict inequality `\inf x^*(A) + \inf x^*(C) \ge \inf x^*(C) + \inf x^*(B)` unless every `x^* \in K^+ \setminus \{0\}` attains its infimum on `C`. On `X = ℝ` with `K = [0, ∞)`, taking `A = \{0\}`, `B = \{0\}`, and `C = (0, 1)` satisfies all stated hypotheses (`\{0\} + (0, 1) = (0, 1) \subset (0, 1) + \{0\} + (0, ∞)`), yet `0 \notin \{0\} + (0, ∞) = \operatorname{conv} B + \operatorname{int} K`.
- **Counterexample**: `Papers.arxiv_2601_07517.erratum_prop_canc_sol_counterexample` ([ErrataCounterexamples.lean](Papers/arxiv_2601_07517/ErrataCounterexamples.lean)).
- **Repaired formalization** ([Cancellation.lean](Papers/arxiv_2601_07517/Cancellation.lean)):
  1. `Papers.arxiv_2601_07517.prop_canc_sol_minimality` strengthens dually `K`-boundedness of `C` to `HasDuallyConeMinimality K C` (every `x^* \in K^+` attains its minimum on `C`) and proves `A ⊆ convexHull ℝ B + interior (K : Set X)`.
  2. `Papers.arxiv_2601_07517.prop_canc_sol_closure` keeps `IsDuallyConeBounded K C` and proves the sharp closure conclusion `A ⊆ closure (convexHull ℝ B + interior (K : Set X))`.

---

### 3. Polar Sign in Remark 2.14 (, lines `567–576`)

- **Compiled source statement**: Remark `rmk3` states that `\tilde{A}` is hyperbolic if and only if `m_{\tilde{A}}` is bounded below on every bounded subset of `(\operatorname{rec} \tilde{A})^-` and strongly continuous at `0` on `(\operatorname{rec} \tilde{A})^-` (following [Gos, Proposition 1.4], where the polar is taken with the opposite sign convention).
- **Discrepancy**: Under the paper's notation `Q^- = -Q^+` (`Durea_Stamate_db_arxiv.tex:173`), for `X = ℝ`, `K = [0, ∞)`, and `A = [0, ∞)`, one has `\tilde{A} = [0, ∞)`, `\operatorname{rec} \tilde{A} = K`, and `IsHyperbolic \tilde{A}`, whereas `- \mathrm{id} \in K^- \cap D_{X^*}` gives `m_{\tilde{A}}(-\mathrm{id}) = -\infty`, so `m_{\tilde{A}}` is neither bounded below on `K^- \cap D_{X^*}` nor continuous on `K^-` at `0`.
- **Counterexample**: `Papers.arxiv_2601_07517.erratum_rmk3_sign_counterexample` ([ErrataCounterexamples.lean](Papers/arxiv_2601_07517/ErrataCounterexamples.lean)).
- **Repaired formalization**: `Papers.arxiv_2601_07517.isHyperbolic_iff_bddBelow_on_bounded_strongDual`, `Papers.arxiv_2601_07517.isHyperbolic_iff_continuousWithinAt_strongDual_zero`, and `Papers.arxiv_2601_07517.rmk3_repaired` ([HyperbolicAndContinuity.lean](Papers/arxiv_2601_07517/HyperbolicAndContinuity.lean)), stated on `(rec \tilde{A})^+`.
