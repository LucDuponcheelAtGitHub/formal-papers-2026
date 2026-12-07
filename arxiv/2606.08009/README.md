# On the Regularity of Dominant and Almost Complete Intersection Monomial Ideals (`arXiv:2606.08009`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Regularity of Dominant and Almost Complete Intersection Monomial Ideals*
- **Author(s)**: Amir Mafi, Rando Rasul Qadir
- **Copyright**: Copyright © 2026 Amir Mafi, Rando Rasul Qadir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08009 (`arXiv:2606.08009v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Ideal.HasKuronyaPintyeProperty`, `Ideal.KuronyaPintyeConjecture`, and `Ideal.GlobalKuronyaPintyeConjecture` (`PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity`) define Conjecture 0.1 (Küronya–Pintye inequality) as explicit `Prop` predicates rather than kernel axioms.

## Scope & Faithfulness Notes

This formalization covers all definitions, constructions, propositions, theorems, lemmas, remarks, and concrete ideal computations in `Manuscript.tex` (`arXiv:2606.08009v1`, lines 1–376), formalized strictly inside `namespace Papers.arxiv_2606_08009` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Open conjecture (Conjecture 0.1, Küronya–Pintye inequality):** `Ideal.HasKuronyaPintyeProperty`, `Ideal.KuronyaPintyeConjecture`, and `Ideal.GlobalKuronyaPintyeConjecture` (`PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity`) are proved unconditionally for `0` and `1` variables (`Papers.arxiv_2606_08009.kuronyaPintyeConjecture_zero_or_one`), and verified unconditionally for dominant, complete intersection, and squarefree-extra-generator ACI monomial ideals. The paper notes (citing `arXiv:2605.13879`) that the general conjecture fails in `4` variables.
- **Theorem 1.17 (dominant ideals):** `Papers.arxiv_2606_08009.polyReg_quotient_integralClosureIdeal_le_of_isDominantMonomialIdeal` and `Papers.arxiv_2606_08009.hasKuronyaPintyeProperty_of_isDominantMonomialIdeal` prove `reg(Ī) ≤ reg(I)` unconditionally via a colon-plus reduction, Farkas/linear-programming duality, and hyperplane-sweep Mayer–Vietoris induction (replacing the paper's brief `< q`-generator omission sketch).
- **Formalization adjustments & repairs:** Five literal statements or intermediate assertions in `Manuscript.tex` require minor hypothesis or indexing adjustments as written in the preprint (Eq. (1.4) summation bound, Theorem 1.6 Eq. (1.7) disjointness for `j > h`, Lemma 1.12 minimal-generator hypothesis, Theorem 1.15 / Proposition 1.18 squarefreeness `∀ x, u (Fin.last q) x ≤ 1` on `u_{q+1}`, and Example 1.16 line 342 degree/LCM arithmetic). All five have compiling counterexamples and repaired theorems documented under `## Formalization Notes` below.

## Formalization Notes

Five literal statements or intermediate assertions in `Manuscript.tex` (`arXiv:2606.08009v1`) do not hold verbatim under the paper's standing hypotheses. Each item below cites the compiled location, provides a compiling counterexample in `Papers/arxiv_2606_08009/` proved under standard Lean axioms, and records the repaired formalization.

### 1. Eq. (1.4) — Summation Upper Limit (`Manuscript.tex`, line 145)

- **Compiled statement:** Line 139 (Eq. (1.3)) defines $a_i = \max\{\deg_{x_i} u : u \in G(I)\}$ for each variable $x_i$ and correctly sums $\operatorname{deg}(\operatorname{lcm}(u_1, \dots, u_q)) = \sum a_i$ over all $n$ variables. Line 145 (Eq. (1.4)) then writes
  $$\operatorname{reg}(I) = \sum_{i=1}^q a_i - q + 1,$$
  summing only up to the number of generators $q$ instead of the number of variables $n$.
- **Counterexample:** `Papers.arxiv_2606_08009.dominant_reg_literal_index_counterexample` (`Papers/arxiv_2606_08009/RegularityCounterexamples.lean`) exhibits `dominantIndexSlipIdeal ℚ = (x₀² x₁, x₂²)` in `ℚ[x₀, x₁, x₂]` ($q = 2$ generators in $n = 3$ variables). It proves `IsDominantMonomialIdeal I` and `polyReg I = 4`, whereas `(a₀ + a₁) - q + 1 = (2 + 1) - 2 + 1 = 2 ≠ 4`.
- **Repaired formalization:** `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_isDominantMonomialIdeal_sum` (`Papers/arxiv_2606_08009/ScarfRegularity.lean`) sums `(MvPolynomial.minimalMonomialFinset I).sup (fun α ↦ α v)` over the entire variable type `v : V`, matching Eq. (1.3).

### 2. Theorem 1.6, Eq. (1.7) — Missing Disjointness for $j > h$ (`Manuscript.tex`, lines 180–183)

- **Compiled statement:** In the dominant ACI case ($u_{q+1} \nmid \operatorname{lcm}(\sigma)$ for all $\sigma \subseteq \{u_1, \dots, u_q\}$), Theorem 1.6 assumes only that there exists $1 \le h \le q$ such that $\operatorname{Supp}(u_j) \cap \operatorname{Supp}(u_{q+1}) \neq \emptyset$ for $j = 1, \dots, h$, and asserts in Eq. (1.7) that
  $$\operatorname{reg}(I) = \sum_{l=1}^{q+1} \operatorname{deg}(u_l) - q - \sum_{i=1}^h \operatorname{deg}(\gcd(u_i, u_{q+1})),$$
  omitting the requirement $\operatorname{Supp}(u_j) \cap \operatorname{Supp}(u_{q+1}) = \emptyset$ for $h < j \le q$.
- **Counterexample:** `Papers.arxiv_2606_08009.theorem16_dreg_literal_counterexample` (`Papers/arxiv_2606_08009/ACIRegularity.lean`) exhibits `I = (x₁², x₂², x₁ x₂ x₃)` in `ℚ[x₁, x₂, x₃]` with $q = 2$ and $h = 1$. Every standing and stated hypothesis holds (`u₃ ∤ lcm(u₁, u₂)` and `Supp(u₁) ∩ Supp(u₃) ≠ ∅`), yet `polyReg I = 3`, whereas the truncated $i \le h$ formula yields `(2 + 2 + 3) - 2 - 1 = 4`.
- **Repaired formalization:** `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_aci_not_le_sup` sums $\deg(\gcd(u_i, u_{q+1}))$ over all `i : Fin q`, and `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_aci_not_le_sup_cutoff` establishes the $i < h$ cutoff formula under the explicit disjointness hypothesis `∀ i : Fin q, h ≤ i.1 → Disjoint (u i.castSucc).support (u (Fin.last q)).support` (`Papers/arxiv_2606_08009/ACIRegularity.lean`).

### 3. Lemma 1.12 — Minimal-Generator Hypothesis Omitted in Statement (`Manuscript.tex`, lines 277–279)

- **Compiled statement:** While the proof at line 282 assumes that $u'$ belongs to the minimal generating set $G(\bar{I})$, the statement of Lemma 1.12 asks only for $u' \in \bar{I}$: if $\operatorname{supp}(u_i) \cap \operatorname{supp}(u_{q+1}) = \{x_1, \dots, x_j\}$ and $u' \in \bar{I}$ has zero exponent at some $x_k$ ($1 \le k \le j$), it claims all exponents on $\operatorname{supp}(u_i)$ vanish in $u'$.
- **Counterexample:** `Papers.arxiv_2606_08009.lemma112_nonminimal_counterexample` (`Papers/arxiv_2606_08009/IntegralClosureProps.lean`) uses `example111Ideal ℚ` from Example 1.11 (`Manuscript.tex`, lines 267–275) and the non-minimal monomial $u' = x_3 u_2 = x_3 x_5^4 x_6^2 x_7^2 x_8^3 \in \bar{I}$. Here $x_1 \in \operatorname{supp}(u_1) \cap \operatorname{supp}(u_3)$ has exponent $0$ in $u'$, while $x_3 \in \operatorname{supp}(u_1)$ has exponent $1$ in $u'$ (and indeed $u' \notin G(\bar{I})$).
- **Repaired formalization:** `Papers.arxiv_2606_08009.IsACIGeneratorTuple.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero` (`Papers/arxiv_2606_08009/IntegralClosureProps.lean`) requires `u' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal` (`u' ∈ G(Ī)`), matching the proof at line 282.

### 4. Theorem 1.15 & Proposition 1.18 — Missing Squarefreeness on $u_{q+1}$ (`Manuscript.tex`, lines 306–334, 366–376)

- **Compiled statement:** Assuming Remark 1.14, Theorem 1.15 asserts
  $$\operatorname{reg}(R/\bar{I}) \le \max\left\{\operatorname{deg}\left(\operatorname{lcm}(\{u_1, \dots, u_{i-1}, u_{q+1}, u_{i+1}, \dots, u_q\})\right) - q : i = 1, \dots, s\right\}$$
  and Proposition 1.18 concludes $\operatorname{reg}(\bar{I}) \le \operatorname{reg}(I)$, with no squarefreeness restriction on $u_{q+1}$. At line 327, the proof asserts that exponents of shared variables in $v''$ do not exceed those of $v_0 \mid u_{q+1}$. When a shared variable appears with exponent $\ge 2$ in $u_{q+1}$, minimal generators of $\bar{I}$ formed solely from convex combinations of $u_1, \dots, u_q$ can have degree exceeding both $\operatorname{reg}(I)$ and the right-hand side of Theorem 1.15, even when either branch of Remark 1.14 holds.
- **Counterexamples:** Both branches of Remark 1.14 are refuted unconditionally in `Papers/arxiv_2606_08009/RegularityCounterexamples.lean`:
  1. **Branch 1 (`Papers.arxiv_2606_08009.theorem114_branch1_counterexample`):** In `ℚ[x₀, …, x₁₀]`, `branch1Ideal ℚ = (x₀³ x₁ x₂ x₃ x₄, x₅³ x₆ x₇ x₈ x₉, x₁₀², x₀² x₅²)` ($q = 3$, $s = 2$) is an ACI ideal satisfying Branch 1 of Remark 1.14 with $\operatorname{reg}(R/I) = 8$ and $\operatorname{reg}(I) = 9$, while $\bar{I}$ contains the minimal generator $g = x_0 x_1 x_2 x_3 x_4 x_5^2 x_6 x_7 x_8 x_9$ of degree $11$, forcing $10 \le \operatorname{reg}(R/\bar{I})$ and $11 \le \operatorname{reg}(\bar{I})$ and refuting both Theorem 1.15 and Proposition 1.18.
  2. **Branch 2 (`Papers.arxiv_2606_08009.theorem114_branch2_counterexample`):** In `ℚ[x₀, …, x₉]`, `branch2Ideal ℚ = (x₀² x₁³ x₂ x₃ x₄, x₅³ x₆² x₇ x₈ x₉, x₀² x₁ x₅ x₆²)` ($q = 2$, $s = 2$) fails Branch 1 and satisfies Branch 2 of Remark 1.14 with $\operatorname{reg}(R/I) = 9$ and $\operatorname{reg}(I) = 10$, while $\bar{I}$ contains the minimal generator $g = x_0 x_1^2 x_2 x_3 x_4 x_5^2 x_6 x_7 x_8 x_9$ of degree $12$, forcing $11 \le \operatorname{reg}(R/\bar{I})$ and $12 \le \operatorname{reg}(\bar{I})$ and likewise refuting both Theorem 1.15 and Proposition 1.18.
- **Repaired formalization:** Replacing Remark 1.14 with squarefreeness of the extra generator (`∀ x, u (Fin.last q) x ≤ 1`, which restricts the result to ACI ideals whose extra generator $u_{q+1}$ is squarefree) makes `Papers.arxiv_2606_08009.ACITupleIntegralClosureCondition` automatic (`Papers.arxiv_2606_08009.IsACIGeneratorTuple.aciTupleIntegralClosureCondition_of_sqf`) and yields the repaired theorems `Papers.arxiv_2606_08009.polyReg_quotient_integralClosureIdeal_le_of_aci_sqf`, `Papers.arxiv_2606_08009.polyReg_quotient_integralClosureIdeal_le_polyReg_quotient_of_aci_sqf`, `Papers.arxiv_2606_08009.polyReg_ofIdeal_integralClosureIdeal_le_of_aci_sqf`, and `Papers.arxiv_2606_08009.hasKuronyaPintyeProperty_of_aci_sqf` (`Papers/arxiv_2606_08009/RegularityBounds.lean`), inhabited by the non-integrally-closed witness `Papers.arxiv_2606_08009.joint_nonvacuity_witness_theorem114`.

### 5. Example 1.16 — Degree and LCM-Divisibility Arithmetic (`Manuscript.tex`, line 342)

- **Compiled statement:** For $I = (x_1^3 x_2^2, x_3^4 x_4^3, x_5 x_6^2, x_1^2 x_3^2)$, with $\sigma_1 = \{x_1^2 x_3^2, x_3^4 x_4^3, x_5 x_6^2\}$, $\sigma_2 = \{x_1^3 x_2^2, x_5 x_6^2, x_1^2 x_3^2\}$, and $\tau = \{x_1^2 x_3^2, x_3^2 x_4^2 x_5 x_6, x_1 x_3 x_5 x_6, x_1 x_3^3 x_4^2, x_1^2 x_2 x_5 x_6, x_1^3 x_2 x_3, x_3^4 x_4^3\}$, line 342 claims $\operatorname{lcm}(\tau) \le \operatorname{lcm}(\sigma)$ and writes $\operatorname{deg}[\operatorname{lcm}(\tau)] = 13 \le 14 = \operatorname{deg}[\operatorname{lcm}(\sigma_1)]$.
- **Counterexample / verification:** `Papers.arxiv_2606_08009.example115_line342_erratum` (`Papers/arxiv_2606_08009/Example115.lean`) proves $\operatorname{deg}(\operatorname{lcm}(\sigma_1)) = 12 \neq 14$, $\operatorname{deg}(\operatorname{lcm}(\sigma_2)) = 10$, $\operatorname{deg}(\operatorname{lcm}(\tau)) = 13 > 12$, $\neg (\operatorname{lcm}(\tau) \le \operatorname{lcm}(\sigma_1))$, and $\neg (\operatorname{lcm}(\tau) \le \operatorname{lcm}(\sigma_2))$. The example's final regularity comparison $\operatorname{reg}(\bar{I}) = 8 \le 10 = \operatorname{reg}(I)$ holds and is proved unconditionally in `Papers.arxiv_2606_08009.example115_regularities`.

## Module Map

### `Papers/arxiv_2606_08009/`
- **`Papers.arxiv_2606_08009.Defs`** (`Papers/arxiv_2606_08009/Defs.lean`): `monomialLcm`, `monomialGcd`, degree/divisibility identities, regular-sequence criteria (`isRegular_monomial_ofFn_iff`), `IsDominantMonomialIdeal`, and `IsSemidominantMonomialIdeal`.
- **`Papers.arxiv_2606_08009.ACIDichotomy`** (`Papers/arxiv_2606_08009/ACIDichotomy.lean`): `IsCompleteIntersectionMonomialIdeal`, `IsACIGeneratorTuple`, `IsAlmostCompleteIntersectionMonomialIdeal`, `IsMinimalLcmDivisibleACITuple`, `aci_dichotomy`, `aci_dominant_or_semidominant`, and the line 117 benchmark ideals (`line117IdealI`, `line117IdealJ`, `line117IdealL`).
- **`Papers.arxiv_2606_08009.IntegralClosureProps`** (`Papers/arxiv_2606_08009/IntegralClosureProps.lean`): Newton polyhedron convex-combination characterization, persistence of `u_1, ..., u_q` in `G(Ī)`, generator-count inequality (Remark 1.9), support pruning (`Lemma 1.10`, `example111Ideal`), all-or-nothing support vanishing (`Lemma 1.12`, `lemma112_nonminimal_counterexample`, `example113Ideal`), and Remark 1.14 predicates (`ACITupleIntegralClosureCondition`, `ACIIntegralClosureCondition`).
- **`Papers.arxiv_2606_08009.SimplicialResolutions`** (`Papers/arxiv_2606_08009/SimplicialResolutions.lean`): multigraded simplicial subcomplex free resolution engine, Taylor resolution (`taylorResolution`), Lyubeznik resolution (`lyubeznikResolution`, Theorem 1.3), and Betti-support bounds.
- **`Papers.arxiv_2606_08009.ScarfResolutions`** (`Papers/arxiv_2606_08009/ScarfResolutions.lean`): Scarf complex (`IsScarfFace`), minimal Scarf graded free resolution (`scarfResolution`, `isMinimal_scarfResolution`), Remark 1.4 total Betti counts, and Proposition 1.5 minimal ACI resolutions (`aciDominantMinimalResolution`, `aciSemidominantMinimalResolution`).
- **`Papers.arxiv_2606_08009.DominantIntegralClosure`** (`Papers/arxiv_2606_08009/DominantIntegralClosure.lean`): unconditional proof of `polyReg_quotient_integralClosureIdeal_le_of_isDominantMonomialIdeal` (`reg(R / Ī) ≤ deg(lcm G(I)) - |G(I)|` for dominant monomial ideals, Theorem 1.17).
- **`Papers.arxiv_2606_08009.ScarfRegularity`** (`Papers/arxiv_2606_08009/ScarfRegularity.lean`): dominant and semidominant Scarf regularity formulas (`polyReg_ofIdeal_of_isDominantMonomialIdeal_sum` for repaired Eq. (1.4), `polyReg_quotient_of_isSemidominantMonomialIdeal` for Eq. (1.5)).
- **`Papers.arxiv_2606_08009.ACIRegularity`** (`Papers/arxiv_2606_08009/ACIRegularity.lean`): Theorem 1.6 (`polyReg_ofIdeal_of_aci_minimalLcm` for Eq. (1.6), `polyReg_ofIdeal_of_aci_not_le_sup` and `polyReg_ofIdeal_of_aci_not_le_sup_cutoff` for repaired Eq. (1.7)), complete intersection regularity, and `theorem16_dreg_literal_counterexample`.
- **`Papers.arxiv_2606_08009.ACIExamples`** (`Papers/arxiv_2606_08009/ACIExamples.lean`): ten-variable Examples 1.7 (`reg = 32`) and 1.8 (`reg = 39`).
- **`Papers.arxiv_2606_08009.RegularityBounds`** (`Papers/arxiv_2606_08009/RegularityBounds.lean`): Conjecture 0.1 low-variable results, Theorem 1.17 (`hasKuronyaPintyeProperty_of_isDominantMonomialIdeal`, `hasKuronyaPintyeProperty_of_isCompleteIntersectionMonomialIdeal`), repaired Theorem 1.15 and Proposition 1.18 under squarefreeness of `u_{q+1}` (`polyReg_ofIdeal_integralClosureIdeal_le_of_aci_sqf`, `hasKuronyaPintyeProperty_of_aci_sqf`), and the five-variable joint witness `joint_nonvacuity_witness_theorem114`.
- **`Papers.arxiv_2606_08009.RegularityCounterexamples`** (`Papers/arxiv_2606_08009/RegularityCounterexamples.lean`): minimal-generator regularity lower bounds (`le_polyReg_ofIdealObj_of_mem_minimalMonomialExponents`, `le_polyReg_quotientIdealObj_of_mem_minimalMonomialExponents`) and counterexamples refuting the unqualified literal statements of Eq. (1.4), Theorem 1.15, and Proposition 1.18 (`dominant_reg_literal_index_counterexample`, `theorem114_branch1_counterexample`, `theorem114_branch2_counterexample`).
- **`Papers.arxiv_2606_08009.Example115`** (`Papers/arxiv_2606_08009/Example115.lean`): Example 1.16 (`example115_regularities` giving `reg(R/I) = 9`, `reg(I) = 10`, `reg(R/Ī) = 7`, `reg(Ī) = 8`) and `example115_line342_erratum`.

### Reusable Shared Foundations
- **`PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity`** (`PaperLib/RingTheory/GradedResolution/IntegralClosureRegularity.lean`): homogeneity of `I.integralClosureIdeal` for graded commutative rings, graded-Nakayama minimal-generator regularity lower bound, `Ideal.HasKuronyaPintyeProperty`, `Ideal.KuronyaPintyeConjecture`, `Ideal.GlobalKuronyaPintyeConjecture`, and `0`/`1`-variable theorems.
- **`Papers.arxiv_2606_08009`** (`Papers/arxiv_2606_08009.lean`): umbrella entrypoint importing all twelve paper modules.

## Verification

Verified under `Lean v4.36.0` (`--Werror` / `warningAsError = true`):
- `lake build PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity`
- `lake exe runLinter --no-build PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity`
- `lake exe module-system Papers.arxiv_2606_08009 PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity`
- `lake exe axioms --module Papers.arxiv_2606_08009` and `lake exe axioms --module PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity` (strictly standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`).
