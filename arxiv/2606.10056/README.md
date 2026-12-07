# Experimental Evaluation of Optimal Abstract Operators for Sharing and Linearity Analysis (`arXiv:2606.10056`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, abstract domains, precision separations, and matching-operator algorithms from Francesca Scozzari and Gianluca Amato, *Experimental evaluation of optimal abstract operators for sharing and linearity analysis* (`arXiv:2606.10056`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Experimental evaluation of optimal abstract operators for sharing and linearity analysis*
- **Author(s)**: Francesca Scozzari, Gianluca Amato
- **Copyright**: Copyright © 2026 Francesca Scozzari, Gianluca Amato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10056 (`arXiv:2606.10056v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all formal mathematical definitions, abstract-domain constructions, precision separations, and matching-operator soundness and optimization equivalences appearing in Sections 1–3 and Figures 1–2 of `main.tex` (`arXiv:2606.10056`) under standard Lean axioms:

- **Section 2 (`main.tex:255-288`)**: Abstract interpretation framework (`AbstractInterpretation`), correctness (`IsCorrect`), optimality (`IsOptimal`), uniqueness of best abstractions and optimal operators, complete-lattice `GaloisConnection`, and closed-form optimal operator `optimalOp`.
- **Sections 1 & 2.1–2.4 (`main.tex:114-120, 289-359`)**: Concrete first-order terms on Mathlib's `FirstOrder.Language.Term`, variable occurrence multiplicities (`varCount`) and the exact substitution multiplicity law (`varCount_subst`), term linearity (`IsLinearTerm`), sharing groups (`occ`), the abstract domains `Sharing`, `ShLin` (as reduced product of `Sharing` and `Lin`), and `ShLin²` (with 2-sharing groups and downward closure w.r.t. linearity), complete lattices, `GaloisConnection` bridges over infinite variable sets, groundness soundness, domain refinement projections, strict precision separation of `ShLin` over `Sharing` under unification with `x = f(y, z)` (Section 2.3), strict refinement of `ShLin²` over `ShLin` (Section 2.4), and every concrete substitution example in Sections 1–2.
- **Section 3.2 & Figures 1–2 (`main.tex:488-588`)**: Exact declarative definition of `match_sl` in `ShLin` (Figure 2, `def:match`), proof that `matchSl` is well-formed in `ShLin`, full soundness with respect to concrete matching (`matchSl_sound`), exactness of restricting candidates to `{ C ∈ S''₂ | C ∩ U₁ ⊆ B ∩ U₂ }` (`s0DoublePrimePruned_eq`), exactness of incremental pair construction without enumerating candidate subsets `X` (`mem_buildMatchStates_iff`, `s0DoublePrimeIncremental_eq`, `matchSl_incremental_components`), and concrete verification on the Figure 1 (`fig:plai-flow`) backward-unification flow (`example_fig1_plai_matchSl`).

Section 4 (`main.tex:643-928`) reports empirical Prolog runtime and benchmark precision measurements executed in PLAI/CiaoPP on 33 programs from the SWI-Prolog benchmark suite (Tables 1–3 and Figures 3–6) and is outside formal proof scope.

## Modules

| Module | Source sections | Main declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2606_10056.AbstractInterp` | Section 2 (`main.tex:255-288`) | `AbstractInterpretation`, `IsCorrect`, `IsOptimal`, `isOptimal_unique`, `galoisConnection`, `optimalOp`, `isOptimal_optimalOp` |
| `Papers.arxiv_2606_10056.Terms` | Sections 1–3 (`main.tex:114-120, 291, 450-452`) | `varCount`, `varCount_subst`, `IsLinearTerm`, `isLinearTerm_func_iff`, `occ`, `exists_fresh_var`, `IsConcreteMatch`, `example_linear_term`, `example_nonlinear_term`, `example_section1_sharing` |
| `Papers.arxiv_2606_10056.Domains` | Sections 2.1, 2.2, 2.4 (`main.tex:289-315, 345-359`) | `SharingElem`, `SharingDomain`, `sharingAbstractInterp`, `sharingApprox_ground`, `ShLinElem`, `ShLinDomain`, `reduceShLin_approx_iff`, `shLinAbstractInterp`, `TwoSharingGroup`, `downClosure`, `ShLin2Elem`, `ShLin2Domain`, `shLin2Approx_downClose_iff`, `shLin2AbstractInterp`, `shLin2Approx_toShLin` |
| `Papers.arxiv_2606_10056.DomainExamples` | Sections 2.1, 2.2, 2.4 (`main.tex:299, 314, 347, 350, 358`) | `example_section21_sharing`, `example_section21_sharing_repaired`, `example_section22_shLin`, `example_section24_twoSharingGroup`, `shLin2_strictly_refines_shLin` |
| `Papers.arxiv_2606_10056.LinearityPrecision` | Section 2.3 (`main.tex:317-340`) | `mguXEqFyz`, `mguXEqFyz_unifies`, `unifier_f2_sharingApprox`, `mguXEqFyz_shLin_linear_sound`, `section23_precision_separation` |
| `Papers.arxiv_2606_10056.MatchShLin` | Section 3.2, Figures 1–2 (`main.tex:488-588`) | `nl`, `nl_insert`, `lProj_eq_inf'`, `matchSl`, `matchSl_sound`, `s0DoublePrimePruned_eq`, `buildMatchStates`, `mem_buildMatchStates_iff`, `s0DoublePrimeIncremental_eq`, `matchSl_incremental_components`, `example_fig1_plai_matchSl`, `witness_nl_nontrivial_pruning` |

## Upstream Carriers Used

- `FirstOrder.Language.Term`, `FirstOrder.Language.Term.varFinset`, and `FirstOrder.Language.Term.subst` (`Mathlib.ModelTheory.Syntax`)
- `GaloisConnection` (`Mathlib.Order.GaloisConnection.Defs`) and `CompleteLattice` (`Mathlib.Order.CompleteLattice.Basic`)
- `Finset`, `Finset.powerset`, `Finset.inf'` (`Mathlib.Data.Finset.*`)

## Formalization Notes

- **Section 2.1 prose example (`main.tex:299`, `arXiv:2606.10056`)**: The prose states that `[{{x, y}, {z}, ∅}, {w, x, y, z}]` represents both `{x/y, w/a}` and `{w/a}`, while rejecting `{x/z, w/a}`. Under the standard Jacobs–Langen concretization of `Sharing`, the substitution `{w/a}` has occurrence sets `occ {w/a} {w, x, y, z} x = {x}` and `occ {w/a} {w, x, y, z} y = {y}`, neither of which belongs to `{{x, y}, {z}, ∅}` (which encodes groundness equivalence between `x` and `y` rather than optional sharing). The formal counterexample is proved in `Papers.arxiv_2606_10056.example_section21_sharing`, and the sharp repair adding the singleton groups `{x}` and `{y}` to obtain `[{{x}, {y}, {x, y}, {z}, ∅}, {w, x, y, z}]` (which represents both `{x/y, w/a}` and `{w/a}`, rejects `{x/z, w/a}`, and preserves groundness of `w`) is proved in `Papers.arxiv_2606_10056.example_section21_sharing_repaired`.
- **Linearity scope in `ShLin` (`main.tex:303-311`)**: In `ShLinElem` and `ShLinDomain`, the linearity component `L` is explicitly typed as a subset `L ⊆ U` of the variables of interest `U` (matching Section 2.2's examples and Figure 2), and the intersection `l(H)` in Figure 2 (`main.tex:580`) is evaluated within the ambient scope `U = U₁ ∪ U₂`; `Papers.arxiv_2606_10056.lProj_eq_inf'` proves exact agreement with the explicit finite intersection whenever `H` is nonempty.
