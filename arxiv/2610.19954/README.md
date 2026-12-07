# Expansive Operators on Fréchet Spaces Without Continuous Norm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Antoni López-Martínez and Quentin Menet**, *Expansive operators on Fréchet spaces without continuous norm*, `arXiv:2610.19954` (`math.FA`, 2026).

## Scope

Every compiled mathematical definition, proposition, theorem, corollary, and mathematical remark in `arXiv:2610.19954` is formalized in Lean 4 inside `namespace Papers.arxiv_2610_19954` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses. Question 1.1 (Bernardes–Caraballo–Darji–Fávaro–Peris, Problem B, resolved negatively on $\omega$ by Theorems 2.5 and 2.8) and Problem 3.5 (characterizing Banach or Fréchet spaces $X$ for which $X \oplus \omega$ supports an expansive operator) are open/motivating problems in the paper rather than theorems; the mathematical observation immediately following Problem 3.5 ($X$ must be infinite-dimensional because finite-dimensional $X$ yields $X \oplus \omega \simeq \omega$) is formalized in full.

## Formalization Notes

None. All theorems, propositions, corollaries, and mathematical remarks of the paper are formalized faithfully without substantive divergences.

## Source & Attribution

- **Title**: *Expansive operators on Fréchet spaces without continuous norm*
- **Author(s)**: Antoni López-Martínez, Quentin Menet
- **Copyright**: Copyright © 2026 Antoni López-Martínez, Quentin Menet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.19954 (`arXiv:2610.19954v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical & Carrier Design

- **Sequence spaces and direct sums**: The Fréchet space $\omega = \mathbb{K}^{\mathbb{N}}$ is represented directly by the canonical product type `ℕ → 𝕜` equipped with `Pi.topologicalSpace`, Banach-valued $\omega$-products $\omega(X) = X^{\mathbb{N}}$ by `ℕ → X`, and direct sums $X \oplus \omega$ by `X × (ℕ → 𝕜)` with `instTopologicalSpaceProd`.
- **Topological & linear expansivity**: Metric positive expansivity and two-sided expansivity use `Dynamics.IsPositivelyExpansive` and `Dynamics.IsTwoSidedExpansive` (from `PaperLib.Dynamics.Topological.Expansivity`), while locally convex seminorm expansivity uses `Dynamics.IsPositivelyExpansiveCLM` and `Dynamics.IsExpansiveCLM` (from `PaperLib.Dynamics.LinearDynamics.Expansivity.Basic`). Non-existence theorems quantify universally over **all** pseudometrics inducing the product topology on $\omega$, and existence theorems establish metric expansivity simultaneously with respect to **all** translation-invariant pseudometrics inducing the topology alongside `IsPositivelyExpansiveCLM` / `IsExpansiveCLM`.
- **Banach-space bases and classical sequence spaces**: Section 3 is stated on Mathlib's `Submodule.ClosedComplemented`, `SchauderBasis`, `UnconditionalSchauderBasis`, `lp` ($\ell^p(\mathbb{N}, \mathbb{K})$), `ZeroAtInftyContinuousMap` ($C_0(\mathbb{N}, \mathbb{K})$), and `InnerProductSpace` / `HilbertBasis`, using James's unconditional-basis reflexivity theorem (`UnconditionalSchauderBasis.surjective_inclusionInDoubleDual_of_no_complemented_zeroAtInfty` from `PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis`) for Corollary 3.3(iv).

## Section-to-Module Mapping & Theorem Inventory

| Paper Item | Source Label / Location | Module | Lean Declaration(s) |
|:--- |:--- |:--- |:--- |
| Canonical Fréchet metric (1) | Eq. (1) (Sec. 1) | `Basic.lean` | `frechetDist`, `frechetMetricSpace`, `frechetMetricSpace_toTopologicalSpace` |
| Coordinate seminorms on $\omega$ & $\omega(X)$ | Eq. (2) (Sec. 2 & Sec. 3) | `Basic.lean` | `omegaSeminorm`, `omegaBanachSeminorm`, `withSeminorms_omegaSeminorm`, `withSeminorms_omegaBanachSeminorm` |
| Continuous-norm expansivity of $2 I_X$ | Sec. 1 (p. 2) | `Basic.lean` | `exists_expansive_of_continuous_norm` |
| Absence of continuous norm on $\omega(X)$ and $X \oplus \omega$ | Sec. 1 & Sec. 3 | `Basic.lean` | `not_exists_continuous_norm_pi_nat`, `not_exists_continuous_norm_prod_pi_nat` |
| Single-seminorm unboundedness $\Rightarrow$ metric expansivity | Sec. 1 & Sec. 3 | `Basic.lean` | `isPositivelyExpansive_of_exists_fixed_seminorm_unbounded`, `isTwoSidedExpansive_of_exists_fixed_seminorm_unbounded` |
| Valuation on $\omega$ & series convergence | Sec. 2 (p. 3) | `OmegaDecomposition.lean` | `valVec`, `valSubmodule`, `frechetDist_le_of_lt_valVec`, `hasSum_of_tendsto_valVec_top`, `summable_of_tendsto_valVec_top` |
| **Proposition 2.1** | Sec. 2 (Prop. 2.1) | `OmegaDecomposition.lean` | `exists_finDim_compl_seq_of_antitone_finiteCodim` |
| **Theorem 2.2** | Sec. 2 (Thm. 2.2) | `OmegaNonExistence.lean` | `iInf_succ_comap_pow_ne_bot` |
| **Remark 2.3** | Sec. 2 (Rem. 2.3) | `OmegaNonExistence.lean` | `iInf_succ_comap_pow_eq_comap_iInf`, `iInf_succ_comap_pow_ne_bot_iff` |
| **Corollary 2.4** & Körber invariant-subspace consequence | Sec. 2 (p. 5) | `OmegaNonExistence.lean` | `exists_nontrivial_closed_invariant_submodule_le_of_injective`, `exists_nontrivial_closed_invariant_submodule` |
| **Theorem 2.5** | Sec. 2 (Thm. 2.5) | `OmegaNonExistence.lean` | `not_isPositivelyExpansive_pi_nat` |
| **Theorem 2.6** | Sec. 2 (Thm. 2.6) | `OmegaTwoSided.lean` | `exists_iInf_comap_zpow_ge_ne_bot` |
| **Remark 2.7** (bilateral shift on $\omega$) | Sec. 2 (p. 7) | `OmegaTwoSided.lean` | `bilateralShiftEquiv`, `finiteDimensional_bilateralShiftEquiv_iInf_ge`, `bilateralShiftEquiv_iInf_eq_bot` |
| **Theorem 2.8** | Sec. 2 (p. 8) | `OmegaTwoSided.lean` | `not_isTwoSidedExpansive_pi_nat` |
| Lindenstrauss–Tzafriri coordinate bound | Proof of Thm. 3.1 (p. 8) | `BanachPlusOmega.lean` | `norm_coord_le_two_mul_nnnormProjBound_div` |
| **Theorem 3.1** | Sec. 3 (Thm. 3.1) | `BanachPlusOmega.lean` | `exists_positivelyExpansive_prod_pi_nat_of_schauderBasis`, `exists_positivelyExpansive_prod_pi_nat_of_iInf_pos` |
| **Theorem 3.2** | Sec. 3 (Thm. 3.2) | `BanachPlusOmega.lean` | `exists_expansive_prod_pi_nat_of_schauderBasis`, `exists_expansive_prod_pi_nat_of_iInf_pos` |
| **Corollary 3.3(i)** ($\ell^p \oplus \omega$, $1 \le p < \infty$) | Sec. 3 (p. 9) | `FrechetExpansiveExamples.lean` | `exists_expansive_lp_prod_pi_nat` |
| **Corollary 3.3(ii)** ($c_0 \oplus \omega$) | Sec. 3 (p. 9) | `FrechetExpansiveExamples.lean` | `exists_expansive_zeroAtInfty_prod_pi_nat` |
| **Corollary 3.3(iii)** ($H \oplus \omega$, infinite-dim Hilbert) | Sec. 3 (p. 9) | `FrechetExpansiveExamples.lean` | `exists_expansive_hilbert_prod_pi_nat` |
| **Corollary 3.3(iv)** (non-reflexive unconditional basis) | Sec. 3 (p. 9) | `FrechetExpansiveExamples.lean` | `exists_expansive_nonreflexive_unconditionalBasis_prod_pi_nat` |
| **Proposition 3.4** ($\omega(\ell^p)$ and $\omega(c_0)$) | Sec. 3 (p. 9) | `FrechetExpansiveExamples.lean` | `exists_expansive_pi_nat_lp`, `exists_expansive_pi_nat_zeroAtInfty` |
| Finite-dimensional obstruction on $X \oplus \omega$ | Sec. 3 (p. 10) | `FrechetExpansiveExamples.lean` | `prodPiNatEquivOfFiniteDimensional`, `not_isPositivelyExpansive_prod_pi_nat_of_finiteDimensional`, `not_isTwoSidedExpansive_prod_pi_nat_of_finiteDimensional` |
| Concrete intended-domain non-vacuity checks | Sec. 3 | `FrechetExpansiveExamples.lean` | `nonvacuity_lp_two_prod_omega`, `nonvacuity_pi_nat_lp_two` |
