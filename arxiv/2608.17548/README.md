# Absence of Nontrivial Local Conserved Quantities in a Class of $U(1)$-Symmetric Spin-1 Chains (`arXiv:2608.17548v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Shunsuke Sengoku and Haruki Watanabe, *Absence of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`).

## Scope

All results are proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero conjecture assumptions. Every compiled definition, lemma, proposition, theorem, optimality remark, Section VIII nonlocal order-parameter corollary, Appendix C Motzkin nonintegrability proof, and Appendix D proof of Pronko's conjecture on the periodic Motzkin ground-state degeneracy is formalized in full inside `namespace Papers.arxiv_2608_17548`.

## Source & Attribution

- **Title**: *Absence of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains*
- **Author(s)**: Shunsuke Sengoku, Haruki Watanabe
- **Copyright**: Copyright © 2026 Shunsuke Sengoku, Haruki Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17548 (`arXiv:2608.17548v1`); arXiv cond-mat.str-el (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Architecture & Module Map

### Reusable Lattice-Operator & Hokkyo Reduction Theory (`PaperLib.LinearAlgebra.QuantumInformation.*`)

General, universe-polymorphic formalization of Hokkyo's locality-doubling reduction for translation-invariant lattice spin systems on `ZMod N` (proved under standard Lean axioms):

| Module | Contents |
| :--- | :--- |
| `PaperLib/LinearAlgebra/QuantumInformation/LatticeOperator.lean` | Single-site product basis (`piKroneckerBasis`), `Matrix.piKronecker`, `Matrix.subsystemLift`, `bondOp`, `periodicArc`, `opLen`, and translation automorphisms (`translateOp`). |
| `PaperLib/LinearAlgebra/QuantumInformation/LocalSubmodule.lean` | `supportSubmodule`, `strictlyLocalAtSubmodule`, `strictlyLocalSubmodule`, and orthogonal splitting of `opLen`-bounded operators. |
| `PaperLib/LinearAlgebra/QuantumInformation/LocalCommutator.lean` | Locality bounds on commutators `[Q, H]` and `commutatorBoundedSubmodule`. |
| `PaperLib/LinearAlgebra/QuantumInformation/LocalBoost.lean` | Doubling projection, boost/overlap decomposition of `⁅A, H⁆`, and Hokkyo's `IsLocallyCommutatorInjective` (`Assumption (A)`). |
| `PaperLib/LinearAlgebra/QuantumInformation/IteratedDoubling.lean` | Shift/doubling operators, iterated doubling kernels (`iteratedDoublingAt`), and `Assumption (B)`. |
| `PaperLib/LinearAlgebra/QuantumInformation/LocalConserved.lean` | Hokkyo Theorems 1 & 2 (`exists_three_local_of_commutator_le`, `no_local_conserved_of_no_three_local`): reduction of $k$-local conserved quantities ($3 \le k \le N/2$) to $3$-local witnesses with $\mathrm{len}([Q, H]) \le 2$. |

### Paper Formalization (`Papers.arxiv_2608_17548`, in `Papers/arxiv_2608_17548/`)

| Module | Paper Section(s) | Main Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. II, App. C.1 | Spin-$1$ dipolar/quadrupolar basis (`spin1Basis`), Tables I & II (`commutator_spin1TagMatrix`, `anticommutator_spin1TagMatrix`), `u1Hamiltonian`, patterns `(i)`--`(vi)` (`VanishingPattern`), `frustrationFreeHamiltonian_eq_u1Hamiltonian`, `IsKLocalConserved`, `motzkinHamiltonian`, `motzkinPBC`. |
| `TwoLocal.lean` | Sec. III & IV | `isLocallyCommutatorInjective_u1H2` (`Assumption (A)`), `prop_doubling` (`Prop. 1`), `two_local_conserved_decomposition`, `u1_commutatorBoundedSubmodule_two` (`Assumption (B)`), `exists_three_local_of_kLocalConserved`, `no_kLocalConserved_of_no_three_local` (`Thms. 2 & 3` specialization). |
| `ThreeLocalWitness.lean` | Sec. V, App. A | `conjCouplings`, `threeLocal_canonical_witness` (anti-Hermitian & translation-invariant reduction), `threeSite_comm_eq_zero` (length-$3$ overlap equations). |
| `ThreeLocalEquations.lean` | Sec. V, App. A | Weight-$0$ pairings (`qPairings_of_witness`) and derivation of the 22 equations $E_1$--$E_{11}$ and $E_1^\dagger$--$E_{11}^\dagger$ (`eqE_eq_zero_of_witness`, `eqEdag_eq_zero_of_witness`). |
| `ThreeLocalPolynomials.lean` | Sec. V & VI, App. A & B | Constraints `(C-1)`--`(C-10)` (`polyC1`--`polyC10`), linear-combination identities (`polyC_eq_zero_of_witness`), Case `(a)`/`(b)`/`(c)` incompatibility across patterns `(i)`--`(vi)` (`no_threeLocal_of_commutator_le`, `no_kLocalConserved_u1Hamiltonian`, `no_kLocalConserved_frustrationFreeHamiltonian`). |
| `MotzkinGroundStates.lean` | App. D | `[motzkinPBC N, totalSz N] = 0`, PSD & frustration-freeness, reversible moves (`MotzkinRel`), Steps 1--4 canonical reduction, and exact $(2N + 1)$-dimensional ground space (`pronko_motzkin_conjecture`, `finrank_ker_motzkinPBC`). |
| `MotzkinDoubling.lean` | App. C.1--C.3 | Basis expansion `motzkinHamiltonian_eq_sum_h2_add_h1_add_const`, $U(1)$ conservation (`commutator_totalSz_motzkinHamiltonian`), `Assumption (A)` (`isLocallyCommutatorInjective_motzkinH2`), minor matrix identities `A^{(B)}(\omega)`, `R^{(t)}(\omega)`, and Fourier-mode proof of `Assumption (B)` (`motzkin_commutatorBoundedSubmodule_two`). |
| `MotzkinNonintegrability.lean` | App. C.4 | Step-2 obstruction polynomials $\mathcal{M}_1, \mathcal{M}_2, P$, determinant identity $\mathcal{D}^{(t)} = -t^4 / 4 \neq 0$ (`motzkinDet_t_eq`), `motzkin_no_threeLocal_of_commutator_le`, `no_kLocalConserved_motzkinHamiltonian`, `no_kLocalConserved_motzkinPBC`. |
| `OneLocal.lean` | Sec. VII | Complete classification of $1$-local conserved quantities (`oneLocal_conserved_eq_smul_totalSz` under non-resonance for $3 \le N$, and `oneLocal_conserved_frustrationFree` for all $2 \le N$, $\Delta > 0$, $\Delta \neq 1$). |
| `OptimalityRemark.lean` | Sec. II Remark | Exact locality formulas $\mathrm{len}((S^z)^2) = \lfloor N/2 \rfloor + 1$, $\mathrm{len}((S^z)^n) = N - \lceil N/n \rceil + 1$ ($2 \le n \le N$), $\mathrm{len}(H^n) = N - \lceil N/n \rceil + 2$ ($2 \le n$, $2n \le N$), and conserved quantities beyond $N/2$ (`exists_conserved_len_gt_half`). |
| `MainTheorem.lean` | Sec. II, VIII, App. C.4 & D | Headline Theorem 1 (`main_theorem_u1`, `main_theorem_u1_of_nonresonant`, `main_theorem_frustrationFree`), Section VIII nonlocal commuting order parameter (`ffGroundProjector`, `ffOrderParam`, `commutator_ffOrderParam_eq_zero`, `ffOrderParam_not_mem_algebraAdjoin`, `spin1Len_ffOrderParam_gt_half`), Motzkin synthesis (`motzkinPBC_ground_and_nonintegrability`), and $N = 6$ non-vacuity theorems (`nonvacuity_u1_patterns`, `nonvacuity_frustrationFree`, `nonvacuity_motzkinPBC`). |

`Papers/arxiv_2608_17548.lean` exports the full paper formalization.

## Formalization Notes

All compiled definitions, lemmas, propositions, theorems, remarks, and appendix results of *Absence of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`) were formalized faithfully in Lean 4 without mathematical discrepancies.
