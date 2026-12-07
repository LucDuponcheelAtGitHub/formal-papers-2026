# Compactness via Consistency Properties

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes on statement and proof discrepancies observed while formalizing `main_1_.tex` (`arXiv:2609.26509`, submitted 2026-09-23). All counterexamples and sharpness disproofs referenced below are proved on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2609_26509/ErrataCounterexamples.lean) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### E1. Regularity, $\kappa \le \mu$, and Countable-Scale Bounds in Theorem 1 (Model Existence Theorem, `main_1_.tex:236-287`)

1. **Implicit $\mu$-regularity and $\kappa \le \mu$ (`main_1_.tex:214,236-248,262`)**:
   The proof invokes regularity of $\mu$ to keep $|C_n|, |T_n| < \mu$ and $|\sigma_{n+1}| < \mu$ across conjunctions/disjunctions in $\mathcal{L}_{\kappa\omega}$. When $\kappa > \mu$, even a singleton $\mathcal{L}_{\kappa\omega}$-theory has support of cardinality $\mu$:
   - Disproof (`ErrataCounterexamples.lean`): `Papers.arxiv_2609_26509.theorem_1_support_card_failure_of_kappa_gt_mu` constructs a singleton `ℕ`-modeled $\mathcal{L}_{\aleph_1\omega}$-theory `σ₀` at $\mu = \aleph_0$ whose constant support and closed-term support both have cardinality $\aleph_0 = \mu$.
   - Repair: Theorem 1 (`exists_named_model_of_mem`, `exists_model_of_mem`) explicitly assumes `hμ : μ.IsRegular` and `hκμ : Cardinal.lift κ ≤ Cardinal.lift μ`.

2. **Countable-limit cardinality at $\mu = \aleph_0$ (`main_1_.tex:262,268`)**:
   At `main_1_.tex:262` and `268`, the proof asserts $|\sigma^+| < \mu$ and $|A| < \mu$ by regularity for $\sigma^+ = \bigcup_{n < \omega} \sigma_n$ and $A = C_\infty / {\simeq}$. This requires $\aleph_0 < \mu$: when $\mu = \aleph_0$ (which is regular), the union of $\omega$ finite sets can be countably infinite (`|σ⁺| = ℵ₀ = μ` and `|A| = ℵ₀ = μ`).
   - Disproof (`ErrataCounterexamples.lean`): `Papers.arxiv_2609_26509.theorem_1_countably_infinite_limit_counterexample` constructs a 3-sentence `< ℵ₀`-sized $\mathcal{L}_{\aleph_0\omega}$-theory of a strict linear/serial order whose quotient carrier satisfies `Infinite TermModel`, `¬ #TermModel < ℵ₀`, and `¬ #limitTheory < ℵ₀`.
   - Repair: Model existence itself (`exists_named_model_of_mem`, `exists_model_of_mem`) still holds at all regular $\mu \ge \aleph_0$ with $\kappa \le \mu$ (because each finite stage satisfies `|σ_n| < μ`), while `card_termModel_le_limitTheory` and `card_termModel_lt` / `limitTheory_card_lt` give `≤ μ` unconditionally and `< μ` whenever `ℵ₀ < μ`.

3. **Proof-construction details (`main_1_.tex:255-281`)**:
   At `main_1_.tex:255`, $\chi(\varphi)$ is a typo for $\chi(\Phi)$; at `main_1_.tex:259`, constant-naming applies to closed terms $t \in T_n$; at `main_1_.tex:258,273-275,281`, equality orientation mixes $c = t$ and $t = c$ across `(c7)` and `(c8)`; and the quotient domain is $C_\infty / {\simeq}$ rather than $C / {\simeq}$ (with `c = c` on $C_\infty$ deduced from `(c9)` + `(c7)` + `(c8)`, and a base constant fallback when $\sigma_0$ contains no constants). These adjustments are carried out in [`HenkinChain.lean`](Papers/arxiv_2609_26509/HenkinChain.lean) and [`ModelExistence.lean`](Papers/arxiv_2609_26509/ModelExistence.lean).

### E2. Missing Cardinality Bound in Clause `(c8)` (`main_1_.tex:226`)

- **Statement note (`main_1_.tex:226`)**: Clause `(c8)` states that $\{\varphi(t_i), c_i = t_i\}_{i \in I} \subset \sigma$ implies $\sigma \cup \{\varphi(c_i) : i \in I\} \in \Sigma$ without bounding $|I|$ (unlike clause `(c9)` at `main_1_.tex:227`, which explicitly requires $|I| < \mu$). Because a single sentence in $\sigma$ can arise as $\varphi_i[t]$ for $2^{\aleph_0} \ge \mu$ distinct formulas $\varphi_i(x)$ while $c = t \in \sigma$, instantiating all $\varphi_i[c]$ can exceed cardinality $\mu$.
- **Disproof (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2609_26509.not_eq_subst_without_card_bound` proves that at $\kappa = \mu = \aleph_0$, there exist a 2-element theory $\sigma$ belonging to both `InfConsistencyProperty.ofModel` and `InfConsistencyProperty.ofSatisfiable` on `ℕ` (as well as `natSatisfiableWitness`) and a $2^{\aleph_0}$-sized set $S$ of triples $(\varphi_A, 1, c_0)$ whose instances $\varphi_A[c_0]$ all lie in $\sigma$, yet $\sigma \cup \{\varphi_A[c_1] : A \subseteq \mathbb{N}\}$ has size $2^{\aleph_0} \ge \aleph_0$ and lies outside all three consistency properties.
- **Formalization**: Clause `(c8)` (`InfConsistencyProperty.eq_subst` in [`ConsistencyDefs.lean`](Papers/arxiv_2609_26509/ConsistencyDefs.lean)) includes the explicit hypothesis `#S < μ` (`Cardinal.lift #S < Cardinal.lift μ`).

### E3. Clause `(c5)` Failure in Example 2 (Precompactness) and $2 \le \kappa$ (`main_1_.tex:289-321`)

1. **Proof family fails `(c5)` (`main_1_.tex:298-317`)**:
   In the proof of Example 2 (Precompactness), the proposed collection
   $$\Sigma = \{ \sigma \subset \mathcal{L}_{\kappa^+\omega}(\tau \cup C) : |\sigma| = \kappa,\ \mathrm{Diag}_{\kappa^+\kappa}(\mathfrak{A}) \cup s \text{ has a model for each } s \in \mathcal{P}_\kappa \sigma \}$$
   both requires $|\sigma| = \kappa$ (omitting smaller subsets) and fails clause `(c5)` (`iSup_mem`): checking each $s \in \mathcal{P}_\kappa \sigma$ individually (`main_1_.tex:312`) allows different interpretations of the constants $C$ for each $s$, so choosing a single disjunct across $\sigma$ can conflict with negated equalities elsewhere in $\sigma$.
   - Disproof (`ErrataCounterexamples.lean`): `Papers.arxiv_2609_26509.example_1_smallSubsets_fails_iSup_mem` sets $\kappa = \aleph_0$, $\sigma = \{\bigvee_{n \in \mathbb{N}} (c_0 = c_{n+1})\} \cup \{c_0 \ne c_{n+1} : n \in \mathbb{N}\}$, and proves $\sigma \in \Sigma_{\mathrm{orig}}$ (every finite $s \subseteq \sigma$ is jointly modeled in `ℕ` with $\mathrm{Diag}_{\mathcal{L}_{\aleph_1\aleph_0}}(\mathbb{N})$ by varying $c_0$), whereas for every choice $\chi$ picking $c_0 = c_{m+1}$, the finite pair $\{c_0 \ne c_{m+1}, c_0 = c_{m+1}\} \subseteq \sigma \cup \chi'' S$ has no model, so $\sigma \cup \chi'' S \notin \Sigma_{\mathrm{orig}}$.

2. **Precompactness requires $1 < \kappa$ (`2 ≤ κ`, `main_1_.tex:294`)**:
   - Disproof (`ErrataCounterexamples.lean`): `Papers.arxiv_2609_26509.not_isPrecompact_one_one` shows `IsPrecompact` fails at $(\kappa, \lambda) = (1, 1)$ on $\Delta = \{\bot\}$ because every `< 1`-sized subtheory is empty. (All infinite cardinals $\kappa \ge \aleph_0$, and all $\kappa \ge 2$, satisfy $1 < \kappa$.)

3. **Minor notation slips (`main_1_.tex:291,312`)**:
   `main_1_.tex:291` writes $\mathcal{L}$ instead of $\mathcal{L}_0$; `main_1_.tex:312` writes $\mathfrak{A} \prec_{\kappa\kappa} \mathfrak{A}_s$ (intended $\mathrm{Diag}_{\mathcal{L}_{\kappa^+\kappa}}(\mathfrak{A})$) and `f \in \prod_{i \in I}` without a codomain.

4. **Repairs (`Precompactness.lean`)**:
   Precompactness of $\mathcal{L}_{\kappa^+\omega}$ relative to $\mathcal{L}_{\kappa^+\kappa}$ (`isPrecompact_infFragment_infQuant`, `isPrecompact_infFragment_infQuant_self`) is proved for all `1 < κ` (and arbitrary $\lambda$) directly from singleton subtheories and negation in $\mathcal{L}_{\kappa^+\kappa}$, alongside a consistency-property / `TermModel` bridge (`exists_model_of_precomp_via_consistency`) over `< κ⁺`-sized `L[[C]]`-theories compatible with `diagTheory`.

### E4. Explicit Scale, Structural Closure, and Converse Hypotheses in Theorem 4 (Compactness, `main_1_.tex:335-385`)

The statement of Theorem 4 (Compactness, `main_1_.tex:335-342`) omits several side conditions needed for the `(1) ↔ (2)` equivalence and its converse:

1. **Scale $\mu = \lambda^+$ and constant bound $|C| \ge \lambda^+$ (`main_1_.tex:336-340`)**:
   - If `(1)` were interpreted at $\mu = \kappa = \lambda$ (instead of $\mu = \lambda^+$), `smallSubsetsSet sets κ = sets` for every downward-closed family of `< κ`-theories (`Papers.arxiv_2609_26509.smallSubsets_equiv_self_of_kappa_eq_mu`), so `(1) ↔ (2)` would hold trivially at $\kappa = \lambda = \aleph_1$ even though `¬ Cardinal.IsLambdaStronglyCompact ℵ₁ ℵ₁` (`Papers.arxiv_2609_26509.not_isLambdaStronglyCompact_aleph1`).
   - Even at scale $\mu = \lambda^+$, assuming $|C| = \lambda$ (`main_1_.tex:336`) rather than $|C| \ge \lambda^+$ breaks `(2) → (1)` at clause `(c9)`: `Papers.arxiv_2609_26509.theorem_2_fails_with_card_C_eq_lam` constructs a counterexample for `(κ, λ, μ) = (ℵ₀, ℵ₀, ℵ₁)` with `C = ℕ` (`#C = ℵ₀ < ℵ₁`) where `smallSatFamily` satisfies `(2)`, `IsTheorySubsetClosed`, `IsSmallSaturated`, and `IsConstPermInvariant`, yet fails `(c9)` on `{k ≠ c_n | n : ℕ}` and `T = {k}`.
   - Repair: `(1)` is stated at regular scale $\mu = \lambda^+$ (or general regular $\kappa \le \mu \le \lambda^+$) with `#C ≥ Order.succ lam` (`#C ≥ μ`), matching $\S 2$'s $|C| = \mu$ convention.

2. **Small-saturation and constant-permutation invariance (`main_1_.tex:336-341,377`)**:
   The proof of `(2) → (1)` at `main_1_.tex:377` notes only subset closure of $\Sigma$, which does not suffice when passing from `< κ`-subsets back to `< μ`-sized unions or when reserving fresh constants in $C$.
   - Disproof (`ErrataCounterexamples.lean`): `Papers.arxiv_2609_26509.theorem_2_fails_without_smallSaturated` constructs a family at `(κ, λ, μ) = (ℵ₀, ℵ₀, ℵ₁)` with `#C = ℵ₁`, `IsTheorySubsetClosed`, and `IsConstPermInvariant` that satisfies `(2)` yet fails `(1)` at `(c4)`.
   - Disproof (`ErrataCounterexamples.lean`): `Papers.arxiv_2609_26509.theorem_2_fails_without_constPermInvariant` constructs a family at `(κ, λ, μ) = (ℵ₀, ℵ₀, ℵ₁)` with `#C = ℵ₁`, `IsTheorySubsetClosed`, and `IsSmallSaturated` that satisfies `(2)` yet fails `(1)` at `(c9)`.
   - Repair: `smallSubsets_consistencyProperty_iff`, `smallSubsets_consistencyProperty_self_iff`, and `smallSubsets_consistencyProperty_at_iff` explicitly require `IsSmallSaturated` and `IsConstPermInvariant` (both of which hold for `smallSatFamily` and are needed on the intended semantic domain).

3. **Converse cardinality scale and `κ = ℵ₀` edge case (`main_1_.tex:341,344-345,357`)**:
   At `main_1_.tex:344-345`, `(1) ↔ (2)` over fixed $\tau$ of size $\le \lambda$ yields $(\kappa, \lambda)$-compactness in that vocabulary (`compactness_of_smallSubsets_equivalence`), whereas recovering a $\kappa$-complete fine ultrafilter on $\mathcal{P}_\kappa \lambda$ requires compactness at the theory-space size `#{ℱ : Set (Set (FineSubsets κ lam)) | #ℱ < κ}` (`isLambdaStronglyCompact_of_compactness`) — or quantifying over all $\lambda \ge \kappa$ (`stronglyCompact_iff_compactness_iff_consistency_equiv`). Additionally, at `main_1_.tex:357`, deducing $|\prod_{i \in I} \Phi_i| < \kappa$ from measurability/inaccessibility of $\kappa$ applies when $\kappa > \aleph_0$, while at $\kappa = \aleph_0$ the bound follows directly from finiteness of finite products.

## Source & Attribution

- **Title**: *Compactness via Consistency Properties*
- **Author(s)**: Edgar A. Valenzuela Nuncio
- **Copyright**: Copyright © 2026 Edgar A. Valenzuela Nuncio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26509 (`arXiv:2609.26509v2`); arXiv math.LO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Edgar A. Valenzuela Nuncio's preprint *Compactness via Consistency Properties* (`main_1_.tex`, `arXiv:2609.26509`, submitted 2026-09-23) in Lean 4 inside `namespace Papers.arxiv_2609_26509`.

All definitions, theorems, examples, and counterexamples across `Papers/arxiv-2609.26509.lean`, `Papers/arxiv-2609.26509/*.lean`, and the three underlying reusable library modules build with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Statement and proof repairs discovered during formalization, along with explicit compiling counterexamples on genuine carriers, are documented in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source item (`main_1_.tex`) | Line(s) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |:--- |
| $\mathcal{L}_{\kappa\omega}(\tau \cup C)$ fragment & satisfaction | 214 | `FirstOrder.Language.BoundedFormulaInf.IsInfFormula`, `TheoryInf`, `AbstractLogic.infFragment` | Defined in `PaperLib.ModelTheory.AbstractLogic.InfinitaryFragment` |
| Consistency property `(c1)`–`(c9)` | 214–231 | `Papers.arxiv_2609_26509.InfConsistencyProperty`, `keislerBot`, `moveNeg` | Explicit `#S < μ` bound in `(c8)` (`eq_subst`); see `## Formalization Notes` E2 |
| Theorem 1 (Model Existence Theorem) | 236–239 | `InfConsistencyProperty.exists_named_model_of_mem`, `exists_model_of_mem`, `isSatisfiableIn_of_mem`, `exists_reduct_model_of_mem` | Regular `μ`, `κ ≤ μ`; see `## Formalization Notes` E1 |
| Henkin chain $(\sigma_n, C_n, T_n)$ & $\sigma^+$ | 242–262 | `chain`, `chainTheory`, `chainSupport`, `limitTheory`, `limitSupport`, `card_constantSupport_lt`, `card_closedTermsIn_lt` | `|σ⁺| ≤ μ`, strictly `< μ` when `ℵ₀ < μ`; see `## Formalization Notes` E1 |
| Equivalence $c \simeq d$ and term model $\mathfrak{A} \models \sigma^+$ | 263–287 | `constSetoid`, `TermModel`, `termModelStructure`, `term_eval_eq_const`, `realize_of_mem_limitTheory` | `C_∞` domain (`limitSupport`) with `card_termModel_le_limitTheory` |
| Definition 3 (Abstract precompactness) | 290–292 | `Papers.arxiv_2609_26509.IsPrecompact`, `isPrecompact_def`, `isPrecompact_iff` | Uses `AbstractLogic.diagTheory` and `AbstractLogic.infQuant` |
| Example 2 (Precompactness): $\mathcal{L}_{\kappa^+\omega}$ is $\mathcal{L}_{\kappa^+\kappa}-(\kappa,\kappa)$-precompact | 289–321 | `isPrecompact_infFragment_infQuant`, `isPrecompact_infFragment_infQuant_self`, `exists_model_of_precomp_via_consistency`, `nat_precomp_witness` | Proved for all `1 < κ`; repairs `(c5)` issue in `FamOrig`; see `## Formalization Notes` E3 |
| $\lambda$-strongly compact cardinals | 336 | `Cardinal.FineSubsets`, `Cardinal.IsLambdaStronglyCompact`, `Cardinal.IsStronglyCompact` | Defined in `PaperLib.SetTheory.Cardinal.StronglyCompact` |
| Theorem 4 (Compactness): `(1) ↔ (2)` equivalence | 335–342, 346–385 | `InfConsistencyProperty.smallSubsetsFamily`, `ofSmallSubsets`, `ofSmallSubsetsAt`, `smallSubsets_consistencyProperty_iff`, `smallSubsets_consistencyProperty_self_iff`, `smallSubsets_consistencyProperty_at_iff` | Explicit `#C ≥ Order.succ lam`, `IsSmallSaturated`, `IsConstPermInvariant`; see `## Formalization Notes` E4 |
| Theorem 4 (Compactness): Converse directions & fixed-$\lambda$ compactness | 341, 344–345 | `compactness_of_smallSubsets_equivalence`, `compactness_of_isLambdaStronglyCompact`, `isLambdaStronglyCompact_of_compactness`, `stronglyCompact_iff_compactness_iff_consistency_equiv` | Fixed-`λ` compactness, exact compactness threshold `# {ℱ ⊆ P(P_κ(λ)) | #ℱ < κ}`, & global equivalence |
| Non-vacuity & formalization notes witnesses | — | `natWitness`, `natSatisfiableWitness`, `natSatisfiableWitness_zero_ne_one_model`, `aleph0_aleph1_aleph2_compactness_witness`, and `ErrataCounterexamples.*` | Intended-domain witnesses and compiling sharpness counterexamples |

## Module Structure

### Imported Shared Library Modules (`PaperLib/`)

- `PaperLib.SetTheory.Cardinal.StronglyCompact`: `Cardinal.FineSubsets`, `Cardinal.IsLambdaStronglyCompact`, `Cardinal.IsStronglyCompact`, strong compactness of `ℵ₀`, and restriction monotonicity.
- `PaperLib.ModelTheory.AbstractLogic.InfinitaryFragment`: `FirstOrder.Language.BoundedFormulaInf.IsInfFormula`, `TheoryInf`, `AbstractLogic.infFragment`, and `AbstractLogic.diagTheory`.
- `PaperLib.ModelTheory.AbstractLogic.InfinitaryQuantifier`: `FirstOrder.Language.InfQuantFormula`, `AbstractLogic.infQuant`, `BoundedFormulaInf.toInfQuant`, and `AbstractLogic.expressivelyLe_infFragment_infQuant`.

### Paper Modules (`Papers/arxiv-2609.26509/`)

- [`Papers/arxiv-2609.26509.lean`](Papers/arxiv_2609_26509/): top-level umbrella module exporting all ten paper modules below.
- [`SyntaxSupport.lean`](Papers/arxiv_2609_26509/SyntaxSupport.lean): derived Keisler connectives (`keislerBot`, `keislerTop`, `keislerInf`, `keislerSup`, `keislerImp`), inward negation `moveNeg`, closed subterms `closedTermsIn`, and `< μ` support bounds.
- [`ConsistencyDefs.lean`](Papers/arxiv_2609_26509/ConsistencyDefs.lean): `InfConsistencyProperty` (`(c1)`–`(c9)`), `SetLike`/`PartialOrder`, indexed `(c5)`/`(c6)`/`(c9)` wrappers, `IsTheorySubsetClosed`, `smallSubsetsSet`, `IsSmallSaturated`, `withConstantsPerm`, and `IsConstPermInvariant`.
- [`SemanticInstances.lean`](Papers/arxiv_2609_26509/SemanticInstances.lean): `InfConsistencyProperty.ofModel`, `InfConsistencyProperty.ofSatisfiable`, structural closure properties, and infinite witnesses on `ℕ`.
- [`HenkinChain.lean`](Papers/arxiv_2609_26509/HenkinChain.lean): stagewise Henkin construction $(\sigma_n, D_n)$, limit theory `limitTheory`, closure under `(c1)`–`(c9)`, and congruence equivalence `constSetoid`.
- [`ModelExistence.lean`](Papers/arxiv_2609_26509/ModelExistence.lean): quotient `TermModel`, `termModelStructure`, closed-term evaluation `term_eval_eq_const`, Truth Lemma `realize_of_mem_limitTheory`, and the Model Existence Theorem (Theorem 1).
- [`Precompactness.lean`](Papers/arxiv_2609_26509/Precompactness.lean): `IsPrecompact`, direct proof of Example 2 (Precompactness) for all `1 < κ`, consistency-property bridge, and `nat_precomp_witness`.
- [`SmallSubsetsLift.lean`](Papers/arxiv_2609_26509/SmallSubsetsLift.lean): `(1) → (2)` restriction `smallSubsetsFamily`, fine-ultrafilter slicing and choice stabilization, constant-permutation witness extension, `smallSatFamily`, and non-ultrafilter clauses `(c1)`–`(c4)`, `(c7)`, `(c8)`.
- [`CompactnessLift.lean`](Papers/arxiv_2609_26509/CompactnessLift.lean): ultrafilter clauses `(c5)`, `(c6)`, `(c9)`, equivalence of `ofSatisfiable` at `κ` with `smallSubsetsSet (smallSatFamily ...) κ`, and Theorem 4 (Compactness) at scales `μ`, `Order.succ lam`, and regular `lam`.
- [`CompactnessConverse.lean`](Papers/arxiv_2609_26509/CompactnessConverse.lean): sharp converse from `(2) → (1)` on `smallSatFamily` to `(κ, lam)`-compactness, standalone fixed-`lam` compactness (`compactness_of_isLambdaStronglyCompact`), converse from compactness to `IsLambdaStronglyCompact`, the global three-way characterization for regular `κ`, and `aleph0_aleph1_aleph2_compactness_witness`.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2609_26509/ErrataCounterexamples.lean): compiling counterexamples and sharpness disproofs for `E1`–`E4` in `## Formalization Notes`.

## Verification Scope

- Every module in `'Papers.arxiv_2609_26509'` and its three new `PaperLib` dependency leaves passes `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- All theorem statements formalize the full compiled claims of `main_1_.tex` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with explicit side conditions and counterexamples recorded in `## Formalization Notes`.
