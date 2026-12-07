# Braid groups and Burnside groups (`arXiv:2607.13316v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ethan Dlugie, *Braid groups and Burnside groups* (`arXiv:2607.13316v1`,
compiled from `v1_arXiv.tex`).

## Source & Attribution

- **Title**: *Braid groups and Burnside groups*
- **Author(s)**: Ethan Dlugie
- **Copyright**: Copyright © 2026 Ethan Dlugie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13316 (`arXiv:2607.13316v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, theorem, corollary, and proof in Sections 1–2 of
  `arXiv:2607.13316v1` is formalized unconditionally under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- Cited background theorems used in the proofs — Nielsen's 1917 theorem
  `Out(F_2) ≃* GL(2, ℤ)` and Coxeter's 1959 finiteness, order, and infiniteness results for
  truncated braid groups `Br_3(d)` and `Br_4(d)` (`d = 2, 3, 4, 5`) — are likewise proved
  unconditionally under standard Lean axioms in reusable `PaperLib` modules.
- Section 3 (`sec:topology_story`) consists of informal motivational remarks on orbifold Lefschetz
  fibrations explicitly presented without theorems or proofs, and is outside the formalization
  scope.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2607_13316/Defs.lean` | `PrimitiveBurnsideGroup n d` (`def:primitive_Burnside`), benchmark examples (`x y^3` primitive, `x^2 y^2` non-primitive), exceptional quotients `braid4ToBraid3` & `truncatedBraid4ToBraid3` (`eqn:classis_SES`), and `modularAction` (`def:modular_action`). |
| `Papers/arxiv_2607_13316/ModularAction.lean` | Transitivity of `modularAction` on conjugacy classes of primitive words (`lemma:action_on_primitive`), `braid4EquivSemidirect : Br_4 ≃* F_2 ⋊_φ Br_3` (`prop:braid_4_semidirect`), and `ker_braid4ToBraid3_eq_normalClosure` / `kerBraid4ToBraid3EquivFreeGroup` (`eqn:classis_SES`). |
| `Papers/arxiv_2607_13316/SplitQuotient.lean` | Quotients of semidirect products and split short exact sequences by normal subgroups of the quotient (`lemma:quotient_of_split_sequence`). |
| `Papers/arxiv_2607_13316/SmallBurnside.lean` | Finite presentations of `F_2(2)` and `F_2(3)`, `|F_2(3)| = 27`, and the isomorphisms `PF_2(2) ≃* F_2(2)` (order `4`) and `PF_2(3) ≃* F_2(3)` (order `27`). |
| `Papers/arxiv_2607_13316/MainTheorem.lean` | Main split short exact sequence and semidirect product `Br_4(d) ≃* PF_2(d) ⋊ Br_3(d)` for all `d : ℕ` (`thm:kernel_is_primitive_burnside`, including the `d = ∞` empty-relation remark at `d = 0`), `|Br_4(3)| = 648`, infiniteness of `PF_2(4)` and `PF_2(5)`, and `primitive_burnside_orders` (`cor:primitive_Burnside_orders`). |
| `Papers/arxiv_2607_13316.lean` | Umbrella export for `Papers.arxiv_2607_13316`. |

### Reusable Background Modules (`PaperLib`)

- `PaperLib/GroupTheory/Automorphism/RankTwoOuter.lean`: Nielsen's 1917 theorem
  `ker(Aut(F_2) → GL(2, ℤ)) = Inn(F_2)` and `Out(F_2) ≃* GL(2, ℤ)`.
- `PaperLib/GroupTheory/Braid/TruncatedBraid.lean`: truncated braid groups
  `Group.TruncatedBraidGroup n d` and Coxeter's 1959 finiteness, order, and infiniteness results
  (`|Br_3(2)| = 6`, `|Br_4(2)| = 24`, `|Br_3(3)| = 24`, finiteness of `Br_3(4)` and `Br_3(5)`, and
  infiniteness of `Br_4(4)` and `Br_4(5)` via the reduced Burau representation).

## Verification

Verified on a frozen commit with scoped `lake build`,
`lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`
(confirming only `propext`, `Classical.choice`, and `Quot.sound`).
