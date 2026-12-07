# Solvability and Nilpotency of Transposed Novikov–Poisson Algebras (`arXiv:2607.00323`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jiarou Jin and Yanyong Hong, *Solvability and nilpotency of transposed Novikov-Poisson algebras* (`arXiv:2607.00323`, `Jin-Hong-3-7-1-Final.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Minor statement and cross-reference discrepancies identified in the compiled LaTeX source `Jin-Hong-3-7-1-Final.tex` (`arXiv:2607.00323`), together with their Lean resolutions:

1. **Example 3.4 (`Jin-Hong-3-7-1-Final.tex`, line 526)**:
   - **Note**: In the 3-dimensional complex transposed Novikov–Poisson algebra $P = \mathbb{C}e_1 \oplus \mathbb{C}e_2 \oplus \mathbb{C}e_3$ with $e_2 \circ e_2 = e_3 \circ e_3 = e_1$ and $e_i \cdot e_j = e_1$ ($i, j \in \{2, 3\}$), the compiled text writes $(P^2)^1 = P^{(2)} = P_L^3 = 0$. Since $P^2 = \mathbb{C}e_1 \ne 0$ and $(A)^1 := A$ by Definition 2.1, one has $(P^2)^1 = P^2 = \mathbb{C}e_1 \ne 0$, whereas $(P^2)^2 = (P^2)\cdot(P^2) + (P^2)\circ(P^2) = 0$.
   - **Lean resolution & counterexample**: Verified in `Papers/arxiv_2607_00323/SolvabilityNilpotency.lean` on `TransposedNovikovPoisson.Example34` via `Example34.lowerPower_square_one_ne_bot` (proving $(P^2)^1 \ne \bot$) and `Example34.lowerPower_square_two` (proving $(P^2)^2 = \bot$).

2. **Theorem 3.10 proof cross-reference (`Jin-Hong-3-7-1-Final.tex`, line 591)**:
   - **Note**: The proof of Theorem 3.10 states *"The proof is similar to Theorem 3.6 by Lemma 3.5"*, citing Lemma 3.5 instead of Lemma 3.9.
   - **Lean resolution**: The statement of Theorem 3.10 holds verbatim as written and is proved in `Papers/arxiv_2607_00323/SolvabilityNilpotency.lean` (`TransposedNovikovPoisson.isRightNilpotent_iff_assocPart_and_novikovPart`) using Lemma 3.9 (`isMinimalIdeal_le_leftAnnihilator`).

## Source & Attribution

- **Title**: *Solvability and nilpotency of transposed Novikov-Poisson algebras*
- **Author(s)**: Jiarou Jin, Yanyong Hong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.00323 (`arXiv:2607.00323v1`); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and concrete example in Sections 1–4 of `arXiv:2607.00323` (`Jin-Hong-3-7-1-Final.tex`) is formalized completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Structural identities over commutative rings are proved in full commutative-ring generality (requiring `[Invertible (2 : R)]` only where division by `2` is used, matching the paper's standing assumption $\operatorname{char}(\mathbf{k}) \ne 2$), and finite-dimensional theorems are proved over arbitrary fields `K` with `[Invertible (2 : K)]`.

## Module Overview

- [`Papers/arxiv_2607_00323/Umbrella.lean`](Papers/arxiv_2607_00323/Umbrella.lean): top-level module importing all six formalization modules below.
- [`Papers/arxiv_2607_00323/Dialgebra.lean`](Papers/arxiv_2607_00323/Dialgebra.lean): dialgebras `(P, ·, ∘)`, left/right multiplication endomorphisms `P_x, P'_x, Q_x, Q'_x`, underlying parts `AssocPart` and `NovikovPart`, subalgebras, ideals, quotients, morphisms, isomorphisms, chief series (`exists_chiefSeries`), and derived, lower central, right-power, and left-power series (Section 2 & Definition 3.14).
- [`Papers/arxiv_2607_00323/DialgebraCharacterization.lean`](Papers/arxiv_2607_00323/DialgebraCharacterization.lean): morphism transport for dialgebra series, reductions to `AssocPart` and `NovikovPart`, and the four-way equivalence for finite-dimensional nilpotent dialgebras (Proposition 2.2).
- [`Papers/arxiv_2607_00323/TransposedNovikovPoisson.lean`](Papers/arxiv_2607_00323/TransposedNovikovPoisson.lean): transposed Novikov–Poisson algebras, induced `NonUnitalCommRing` and `LeftNovikovAlgebra` structures, closure under subalgebras/quotients/isomorphisms, commutator transposed Poisson bracket bridge, ideal closure of products and powers (Propositions 2.4–2.5), transposed right-commutativity `(x ∘ y) · z = (x ∘ z) · y` (Proposition 2.6, Eq. (5)), and the simplified lower central series recursion `A^{k+1} = A · A^k + A ∘ A^k + A^k ∘ A` (Proposition 2.7).
- [`Papers/arxiv_2607_00323/SolvabilityNilpotency.lean`](Papers/arxiv_2607_00323/SolvabilityNilpotency.lean): equivalence of right nilpotency, nilpotency of `P²`, and solvability (Lemmas 3.1–3.2, Theorem 3.3), the 3-dimensional complex witness `Example34`, minimal-ideal annihilator inclusions (Lemmas 3.5 & 3.9), finite-dimensional nilpotency, right-nilpotency, and solvability via underlying parts (Theorems 3.6, 3.10, 3.12), and existence and coincidence of nilpotent radicals `Nil(P) = Nil_N(P)` (Corollary 3.7, Definition 3.8, Corollary 3.13).
- [`Papers/arxiv_2607_00323/ChiefSeriesNilpotency.lean`](Papers/arxiv_2607_00323/ChiefSeriesNilpotency.lean): chief-factor annihilation under left or right nilpotency (Lemma 3.15), nilpotency of left- and right-nilpotent finite-dimensional transposed Novikov–Poisson algebras (Theorem 3.16), and nilpotency of finite-dimensional left-nilpotent transposed Novikov–Poisson algebras (Corollary 3.17).
- [`Papers/arxiv_2607_00323/ItoTheorem.lean`](Papers/arxiv_2607_00323/ItoTheorem.lean): metatriviality and its three-way characterization (Definition 4.1, Eq. (6), Proposition 4.2), Itô's theorem `ito_metatrivial` for sums `P = A + B` of two abelian subalgebras (Theorem 4.3), and the 2-dimensional non-nilpotent metatrivial witness `Example44`.

## Statement Correspondence

| Source Reference (`Jin-Hong-3-7-1-Final.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Eqs. (1)–(4) | `TransposedNovikovPoisson` |
| Section 2, subalgebras, ideals, `P_x, P'_x, Q_x, Q'_x`, `P_A, P_N` | `Dialgebra`, `Dialgebra.IsSubalgebra`, `Dialgebra.IsIdeal`, `Dialgebra.dotLeft`, `Dialgebra.dotRight`, `Dialgebra.circLeft`, `Dialgebra.circRight`, `Dialgebra.AssocPart`, `Dialgebra.NovikovPart` |
| Definition 2.1 | `Dialgebra.derivedSeries`, `Dialgebra.IsSolvable`, `Dialgebra.lowerPower`, `Dialgebra.IsNilpotent` |
| Proposition 2.2 | `Dialgebra.dialgebra_nil_tfae` |
| Definition 2.3 | `Dialgebra.rightPower`, `Dialgebra.IsRightNilpotent`, `Dialgebra.IsRightNilpotentOfIndex`, `Dialgebra.leftPower`, `Dialgebra.IsLeftNilpotent`, `Dialgebra.IsLeftNilpotentOfIndex` |
| Proposition 2.4 | `Dialgebra.IsIdeal.circSubmodule` |
| Proposition 2.5 | `Dialgebra.IsIdeal.mulSubmodule`, `TransposedNovikovPoisson.isIdeal_lowerPower`, `TransposedNovikovPoisson.isIdeal_derivedSeries`, `TransposedNovikovPoisson.isIdeal_rightPower`, `TransposedNovikovPoisson.isIdeal_leftPower` |
| Proposition 2.6, Eq. (5) | `TransposedNovikovPoisson.circ_dot_comm` |
| Proposition 2.7 | `TransposedNovikovPoisson.lowerPower_succ_eq` |
| Lemma 3.1 | `TransposedNovikovPoisson.lowerPower_square_le_rightPower`, `Dialgebra.IsRightNilpotent.isNilpotent_square`, `Dialgebra.IsRightNilpotent.isSolvable` |
| Lemma 3.2 | `TransposedNovikovPoisson.rightPower_three_pow_derivedSeries_le` |
| Theorem 3.3 | `TransposedNovikovPoisson.rightNilpotent_nilpotentSquare_solvable_tfae` |
| Example 3.4 | `TransposedNovikovPoisson.Example34` |
| Lemma 3.5 | `TransposedNovikovPoisson.annihilator`, `TransposedNovikovPoisson.isMinimalIdeal_le_annihilator` |
| Theorem 3.6 | `TransposedNovikovPoisson.isNilpotent_iff_assocPart_and_novikovPart` |
| Corollary 3.7 & Definition 3.8 | `TransposedNovikovPoisson.exists_greatest_nilpotent_ideal`, `TransposedNovikovPoisson.nilpotentRadical`, `TransposedNovikovPoisson.assocNilpotentRadical`, `TransposedNovikovPoisson.novikovNilpotentRadical` |
| Lemma 3.9 | `TransposedNovikovPoisson.leftAnnihilator`, `TransposedNovikovPoisson.isMinimalIdeal_le_leftAnnihilator` |
| Theorem 3.10 | `TransposedNovikovPoisson.isRightNilpotent_iff_assocPart_and_novikovPart` |
| Lemma 3.11 | `TransposedNovikovPoisson.novikovPart_nilpotent_solvable_tfae` |
| Theorem 3.12 | `TransposedNovikovPoisson.isSolvable_iff_assocPart_and_novikovPart` |
| Corollary 3.13 | `TransposedNovikovPoisson.nilpotentRadical_eq_novikovNilpotentRadical` |
| Definition 3.14 | `Dialgebra.IsChiefFactor`, `Dialgebra.ChiefSeries`, `Dialgebra.exists_chiefSeries` |
| Lemma 3.15 | `Dialgebra.IsChiefFactor.mulSubmodule_top_le_of_isLeftNilpotent`, `Dialgebra.IsChiefFactor.mulSubmodule_le_top_of_isRightNilpotent` |
| Theorem 3.16 | `TransposedNovikovPoisson.isNilpotent_of_isLeftNilpotent_of_isRightNilpotent` |
| Corollary 3.17 | `TransposedNovikovPoisson.isNilpotent_of_isLeftNilpotent` |
| Definition 4.1, Eq. (6) | `TransposedNovikovPoisson.IsMetatrivial` |
| Proposition 4.2 | `TransposedNovikovPoisson.metatrivial_tfae` |
| Theorem 4.3 | `TransposedNovikovPoisson.ito_metatrivial`, `TransposedNovikovPoisson.ito_derivedSeries_two_eq_bot`, `TransposedNovikovPoisson.ito_isSolvable` |
| Example 4.4 | `TransposedNovikovPoisson.Example44` |
