# Formalization of `arXiv:2606.13838`: Free Product of Bi-Orderable Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every mathematical definition,
construction, intermediate lemma, proposition, theorem, corollary, and remark in Juan Alonso and
Cristóbal Rivas, *"Free product of bi-orderable group is bi-orderable: A simple dynamical proof"*
(`arXiv:2606.13838`, compiled source `Biorders_V6.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks in
`Biorders_V6.tex` (`arXiv:2606.13838`) were verified sound and
formalized faithfully without modification in `Papers/arxiv_2606_13838/`.

## Source & Attribution

- **Title**: *Free product of bi-orderable group is bi-orderable: A simple dynamical proof*
- **Author(s)**: Juan Alonso, Cristóbal Rivas
- **Copyright**: Copyright © 2026 Juan Alonso, Cristóbal Rivas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13838 (`arXiv:2606.13838v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of the compiled mathematical statements and proofs of `Biorders_V6.tex` (lines 1–902, `\end{document}` at line 902; 0 figures).
- **Canonical carriers**: Orderability predicates and positive-cone APIs (`Group.IsLeftOrderable`, `Group.IsBiOrderable`, `Group.IsBiPositiveCone`) come from `PaperLib.Algebra.Order.LeftOrderable`; dynamical realization utilities build on `PaperLib.Algebra.Order.CircularExtension.DynamicRealisation`; free products use Mathlib's `Monoid.Coprod` (`A ∗ B`) and `Monoid.CoprodI`; non-vacuity witnesses instantiate the countable and uncountable Heisenberg free products `TauCeti.HeisenbergGroup ℚ ∗ Multiplicative ℚ` and `TauCeti.HeisenbergGroup ℝ ∗ Multiplicative ℝ` using `TauCeti.HeisenbergGroup` and `PaperLib.GroupTheory.MarkedGroup.Orderable`.

## Module Structure

All declarations reside inside `namespace Papers.arxiv_2606_13838`:

1. **`Papers/arxiv_2606_13838/Preliminaries.lean`** (§2, lines 303–421):
   Partial bi-orders (`IsPartialBiOrder`, `IsPartialBiPositiveCone`, `partialBiOrderEquivCone`), Sikora Cantor-cube topologies (`PartialBiOrderSpace`, `BiOrderSpace`) and compactness (`isCompact_pboIndicatorSet`, `isCompact_boIndicatorSet`), tight embeddings into `ℝ` and dynamical realizations (`dynamicalRealization`, `dynamicalReferencePoint`), automorphism conjugacy (Proposition 2.1), empty interior of fixed-point sets (Remark 2.2), bi-order nonnegativity (Remark 2.3), and ping-pong configurations (`IsPingPongConfiguration`, Lemma 2.4).
2. **`Papers/arxiv_2606_13838/BlowUpAction.lean`** (§3 Step 1, lines 448–485):
   Normalized `[0, 1]` blow-up dynamical realization `blowUpAction : A →* (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)` with wandering reference interval `(1/5, 4/5)`, affine action with slope `≤ 1/3` for `a ≠ 1`, empty fixed-point interior and wandering gaps (Remark 3.2), and affine factor conjugator `blowUpConj` fixing `[1/5, 4/5]` (Remark 3.3).
3. **`Papers/arxiv_2606_13838/PeriodicLifts.lean`** (§3 Step 2, lines 497–500):
   `1`-periodic lifts `periodicLift0` (periods `[n, n + 1]`) and `periodicLiftHalf` (periods `[n + 1/2, n + 3/2]`) producing `widetildeRhoA`, `widetildeRhoB`, and `widetildeRho : A ∗ B →* (ℝ ≃o ℝ)`.
4. **`Papers/arxiv_2606_13838/PingPongGeometry.lean`** (§3 Step 2, lines 499–508):
   Ping-pong interval families `intervalIA`, `intervalIB`, `setIA`, `setIB`, `setI`, `compCA`, `compCB`, `setCA`, `setCB`, `1/3`-contraction bounds, orbit unions `setXA`, `setXB`, and complementary wandering sets `setUA`, `setUB`, `setU`.
5. **`Papers/arxiv_2606_13838/PingPongAction.lean`** (§3 Step 2, lines 514–549):
   Ping-pong faithfulness `widetildeRho_injective`, free orbits on `setI` and `setU`, characterization of the stabilizer of `1/2`, density of free orbits and empty fixed-point interior (Proposition 3.4), and Passman's countable left-order extension theorem `exists_leftOrder_coprod_extending` (Corollary 3.5).
6. **`Papers/arxiv_2606_13838/CutReduction.lean`** (§3 Step 3 part 1, lines 557–641):
   Cut representations `cutRhoA`, `cutRhoB`, `cutRho` fixing `(-∞, 0]` on `A` and `(-∞, 1/2]` on `B`, faithfulness `cutRho_injective`, infimum of support `supportInf`, Remark 3.7 for factor elements, conjugate-word decomposition `inl a₀ * evalConjList cs`, trajectories `trajPoint`, reduction `redConjList` / `redWord` (Definition 3.8), and right-neighborhood/jump properties (Lemma 3.9).
7. **`Papers/arxiv_2606_13838/CutOrder.lean`** (§3 Step 3 part 2, lines 571–703):
   Support-infimum dichotomy (Lemma 3.10), right-germ characterization at `1/2` (Lemma 3.11), right-neighborhood sign dichotomy (Proposition 3.6), positive cone `cutPositiveCone`, and countable bi-order extension `exists_biOrder_coprod_extending_of_countable` (Theorem 3.1(i)).
8. **`Papers/arxiv_2606_13838/AutomorphismLayers.lean`** (§3.1, lines 725–745):
   `1`-periodic factor conjugators `widetildeHA`, `widetildeHB`, commuting stage-0 map `widetildeH0`, length-indexed alternating words `AltWord`, and nested Cantor-type ping-pong component layers `layerC` with pairwise disjointness and `1/3`-length decay.
9. **`Papers/arxiv_2606_13838/AutomorphismConjugacy.lean`** (§3.1, lines 714–760):
   Uniform-limit conjugator `widetildeRhoConj f g : ℝ ≃o ℝ` fixing `(1/2)ℤ` pointwise and conjugating `widetildeRho A B` to `widetildeRho A B ∘ (f ∗ g)` (Lemma 3.12).
10. **`Papers/arxiv_2606_13838/InvariantBurnsHale.lean`** (§4, lines 790–821):
    Automorphism-orbit subgroup `autOrbitSubgroup`, invariant Burns–Hale compactness theorem `exists_biOrder_invariant_iff_countable_subgroups` (Theorem 4.1), countable factor-subgroup localization `exists_countable_factor_subgroups_of_countable_coprod`, and compactness transfer `exists_biPositiveCone_coprod_extending_invariant_of_countable`.
11. **`Papers/arxiv_2606_13838/MainTheorem.lean`** (§3.1 lines 762–764, §1 & §4 lines 266–282, 817–821):
    Cut conjugacy `cutRho_conj_coprodCongr`, full countable automorphism-invariant bi-order extension (Theorem 3.1), general-cardinality automorphism-invariant bi-order extension (Theorem 1.1), Vinogradov's theorem (`isBiOrderable_coprod`), Passman's arbitrary-cardinality left-orderability theorem (`isLeftOrderable_coprod`, Remark 1.2), and non-vacuity witnesses (`nonvacuity_countable_heisenberg_rat_coprod`, `nonvacuity_heisenberg_real_coprod`, `nonvacuity_isBiOrderable_heisenberg_coprod`).
12. **`Papers/arxiv_2606_13838.lean`**:
    Root module publicly importing all 11 formalization modules.

## Complete Map of Source Results

| Source item (`Biorders_V6.tex`) | Lean declaration(s) in `Papers.arxiv_2606_13838` | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (`\label{teo main}`, L266–268, L817–820) | `exists_biPositiveCone_coprod_extending_invariant`, `exists_biOrder_coprod_extending_invariant`, `exists_biOrder_coprod_extending_invariant_pair`, `isBiOrderable_coprod` | `MainTheorem` |
| Remark 1.2 (Passman, L273–282) | `isLeftOrderable_coprod` | `MainTheorem` |
| §2.1 Partial bi-orders & cones (L314–351) | `IsPartialBiOrder`, `IsPartialBiPositiveCone`, `isBiPositiveCone_iff_isPartialBiPositiveCone`, `partialBiOrderEquivCone` | `Preliminaries` |
| §2.2 Sikora compactness (L353–367) | `PartialBiOrderSpace`, `BiOrderSpace`, `isCompact_pboIndicatorSet`, `isCompact_boIndicatorSet` | `Preliminaries` |
| §2.3 Dynamical realization (L370–385) | `wellBehavedEmbedding`, `dynamicalRealization`, `dynamicalReferencePoint`, `dynamicalRealization_injective`, `one_lt_iff_dynamicalReferencePoint_lt` | `Preliminaries` |
| Proposition 2.1 (`\label{prop auto es conjugar}`, L386–390) | `dynamicalRealizationConj`, `exists_orderIso_conj_dynamicalRealization`, `exists_homeomorph_conj_dynamicalRealization` | `Preliminaries` |
| Remark 2.2 (`\label{rem free dynamical real}`, L394–397) | `interior_fixedPoints_dynamicalRealization_eq_empty` | `Preliminaries` |
| Remark 2.3 (`\label{rem dynamical real for bi-orders}`, L402–405) | `le_dynamicalRealization_of_one_lt`, `dynamicalRealization_le_of_lt_one` | `Preliminaries` |
| Lemma 2.4 (`\label{lem ping pong}`, L415–419) | `IsPingPongConfiguration`, `IsPingPongConfiguration.mulEquiv`, `IsPingPongConfiguration.free_orbit`, `coprodLift_injective_of_pingPong`, `coprodLift_free_orbit_of_pingPong` | `Preliminaries` |
| Theorem 3.1 (`\label{teo main 2}`, L432–439) | `exists_biOrder_coprod_extending_of_countable`, `cutRho_conj_coprodCongr`, `exists_biOrder_coprod_extending_invariant_of_countable`, `exists_biPositiveCone_coprod_extending_invariant_of_countable_factors` | `CutOrder`, `MainTheorem` |
| §3 Step 1 Blow-up realization (L448–465) | `blowUpAction`, `blowUpLeft`, `blowUpRight`, `one_lt_iff_lt_blowUpAction`, `blowUpAction_injective` | `BlowUpAction` |
| Remark 3.2 (`\label{rem extra wandering}`, L476–481) | `interior_fixedPoints_blowUpAction_eq_empty`, `blowUpAction_ne_of_mem_wandering`, `blowUpAction_mem_wandering` | `BlowUpAction` |
| Remark 3.3 (`\label{rem automorfismo blow}`, L483–485) | `blowUpConj`, `blowUpConj_conj`, `blowUpConj_id_on_ref`, `blowUpConj_eq_on_orbit` | `BlowUpAction` |
| Proposition 3.4 (`\label{prop ping pong}`, L514–533) | `widetildeRho_injective`, `widetildeRho_free_orbit_of_mem_setI`, `widetildeRho_apply_one_half_eq_iff`, `exists_widetildeRho_ne_on_Ioo`, `interior_fixedPoints_widetildeRho_eq_empty` | `PingPongAction` |
| Corollary 3.5 (`\label{coro left-orders}`, L538–549) | `coprodLeftOrder`, `exists_leftOrder_coprod_extending` | `PingPongAction` |
| Proposition 3.6 (`\label{prop principal}`, L571–574, L700–702) | `exists_right_nhd_cutRho_sign` | `CutOrder` |
| Remark 3.7 (`\label{rem free orbit under A}`, L589–597) | `supportInf_inl`, `one_lt_iff_le_cutRho_inl_of_pos`, `supportInf_inr`, `one_lt_iff_le_cutRho_inr_of_half_lt` | `CutReduction` |
| Definition 3.8 (`\label{def reduction}`, L613–615) | `trajPoint`, `redConjList`, `redWord` | `CutReduction` |
| Lemma 3.9 (`\label{lem reduction}`, L628–640) | `lem_reduction`, `exists_Icc_left_redConjList_const`, `exists_trajPoint_eq_cutRhoA_half_of_redWord_jump` | `CutReduction` |
| Lemma 3.10 (`\label{lema soporte}`, L657–678) | `supportInf_mem_cutRho_orbit_half_of_evalConjList`, `supportInf_dichotomy` | `CutOrder` |
| Lemma 3.11 (`\label{lema germen}`, L692–696) | `exists_inr_cutRho_eqOn_Ico_of_supportInf_eq_half` | `CutOrder` |
| Lemma 3.12 (`\label{lem functor}`, L714–760) | `widetildeRhoConj`, `widetildeRhoConj_apply_half_int`, `widetildeRhoConj_conj`, `exists_orderIso_conj_widetildeRho`, `exists_homeomorph_conj_widetildeRho` | `AutomorphismConjugacy` |
| Theorem 4.1 (`\label{teo invariant Burns Hale}`, L802–808) | `exists_biPositiveCone_invariant_of_countable_subgroups`, `exists_biOrder_invariant_iff_countable_subgroups` | `InvariantBurnsHale` |

## Intended-Domain Non-Vacuity

`MainTheorem.lean` establishes joint non-vacuity of the main theorems on concrete non-abelian free
products equipped with non-trivial outer scaling automorphisms:

- `nonvacuity_countable_heisenberg_rat_coprod` witnesses Theorem 3.1 on the countable non-abelian
  free product `TauCeti.HeisenbergGroup ℚ ∗ Multiplicative ℚ`.
- `nonvacuity_heisenberg_real_coprod` witnesses Theorem 1.1 on the uncountable non-abelian free
  product `TauCeti.HeisenbergGroup ℝ ∗ Multiplicative ℝ`.
- `nonvacuity_isBiOrderable_heisenberg_coprod` witnesses `Group.IsBiOrderable` on
  `TauCeti.HeisenbergGroup ℤ ∗ Multiplicative ℤ` and `TauCeti.HeisenbergGroup ℝ ∗ Multiplicative ℝ`.
