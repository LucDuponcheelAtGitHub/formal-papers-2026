# Computing the Determinant via the Generalized Euclidean Algorithm (`arXiv:2608.21932`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Janina Reuter, *"Computing the Determinant via the Generalized Euclidean Algorithm"* (`arXiv:2608.21932`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computing the Determinant via the Generalized Euclidean Algorithm*
- **Author(s)**: Janina Reuter
- **Copyright**: Copyright © 2026 Janina Reuter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21932 (`arXiv:2608.21932v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper presents a deterministic algorithm for computing the determinant of an integer matrix $B \in \mathbb{Z}^{d \times d}$ in bit complexity $\tilde{O}(d^{\omega(2)} \log \|B\|)$ by adapting the generalized Euclidean algorithm of Klein and Reuter (STOC 2025) for lattice basis computation.

All algebraic, geometric, and algorithmic correctness theorems—including an executable implementation of Algorithm 1 (`generalizedEuclid`), Cramer's rule (Fact 1), Hadamard's inequality, the parallelepiped volume recursion $\mathrm{vol}(\Pi(B^{(i)})) \cdot z_i = \mathrm{vol}(\Pi(B^{(i-1)}))$, Lemma 4 ($\det B = \det S \prod_{i=1}^d z_i$), Corollaries 2 and 3, exact modular determinant reconstruction modulo $2\Delta + 1$, black-box singularity testing (Algorithm 2), and full determinant computation (Algorithm 3)—are proved unconditionally under standard Lean axioms.

The bit-complexity results (Lemma 1 radix-splitting reduction, Corollary 1, Lemma 3, Lemma 5, Corollary 4, and Theorem 2) are formalized as exact cost-accounted reductions in `Cslib.FreeM` (`DetOp`) parameterized by the bit-cost bounds of the external subroutines invoked by the paper (Klein–Reuter STOC 2025, Birmpilis–Labahn–Storjohann JSC 2023, and Hafner–McCurley 1991), specialized to the formal circuit exponents `omega ℚ` ($\omega$) and `rectOmega ℚ 2` ($\omega(2)$), and accompanied by a concrete polynomial-cost non-vacuity witness (`determinant_complexity_nonvacuity`).

## Modules

- [`Papers/arxiv_2608_21932.lean`](Papers/arxiv_2608_21932/): public re-export umbrella.
- [`Papers/arxiv_2608_21932/Defs.lean`](Papers/arxiv_2608_21932/Defs.lean): matrix infinity norm `matInfNorm`, bit-length `matBitSize` (`Cslib.RAM.bitLength`), Hadamard determinant bounds, Fact 1 (Cramer's rule), inverse denominator-clearing bounds, integer column lattices (`PaperLib`'s `Matrix.intLatticeSubgroup`), unimodular matrices, parallelepiped volume, rectangular matrix multiplication exponent `rectOmega` extending `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`, and `IsSoftO2` / `IsSoftO3`.
- [`Papers/arxiv_2608_21932/GeneralizedEuclid.lean`](Papers/arxiv_2608_21932/GeneralizedEuclid.lean): multi-integer extended Euclidean algorithm (`bezoutList`), executable Algorithm 1 (`generalizedEuclid`), general and executable forms of Lemma 4, Corollaries 2 and 3, `‖S‖_∞ ≤ d · ‖B‖_∞`, and parallelepiped volume tracking.
- [`Papers/arxiv_2608_21932/ModularDet.lean`](Papers/arxiv_2608_21932/ModularDet.lean): `DetOp` query signature, signed reconstruction modulo $2\Delta + 1$, Lemma 5 (`lem:det_mod`), sharpness example, and Corollary 4 (`cor:sign_unomodular_complexity`).
- [`Papers/arxiv_2608_21932/Singularity.lean`](Papers/arxiv_2608_21932/Singularity.lean): radix-splitting identity and cost reduction for Lemma 1 (`lem:MM`), Corollary 1 (matrix inversion), Algorithm 2 (`alg:singularity`), and Lemma 3 (`lem:singularity`).
- [`Papers/arxiv_2608_21932/Determinant.lean`](Papers/arxiv_2608_21932/Determinant.lean): Algorithm 3 (`alg:determinant`), Theorem 2 (`theorem_determinant_omega`), unconditional concrete interpreter (`concreteDetEval`, `computeDeterminant_eq_det`), and non-degenerate witnesses (Figure 1, nonsingular `3 × 3`, singular `3 × 3` under an adversarial solver, and joint complexity non-vacuity).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2608_21932`) |
| :--- | :--- |
| §1 Hadamard inequality & parallelepiped volume (`main.tex:211-238`) | `hadamard_det_sq_le_int`, `natAbs_det_le_pow_mul_infNorm`, `volume_parallelepiped_eq_abs_det`, `volume_parallelepiped_step`, `generalizedEuclid_volume_parallelepiped_eq_prod` |
| Algorithm 1 (`alg:fasteuclidean`, `main.tex:318-338`) | `generalizedEuclidStep`, `generalizedEuclidLoop`, `generalizedEuclid` |
| Theorem 1 correctness (`theo:bit_complexity_generalized_euclid`, `main.tex:342-345`) | `generalizedEuclid_colLattice_eq`, `generalizedEuclid_det_ne_zero`, `generalizedEuclid_infNorm_le` |
| Figure 1 (`fig:gcd_translate`, `main.tex:308-315`) | `figure1_example` |
| Lemma 1 (`lem:MM`, `main.tex:372-375`) | `radixSplit`, `radixRecombine`, `mul_eq_radixRecombine`, `lemma_MM_radix_bitComplexity` |
| Lemma 2 (`lem:lin_sys`, `main.tex:376-382`) | `DetOp.linSys` interface; instantiated concretely by `concreteDetEval` |
| Corollary 1 (`main.tex:393-395`) | `inverseProg`, `inverseProg_eval`, `corollary_inverse_bitComplexity` |
| Algorithm 2 (`alg:singularity`, `main.tex:400-411`) | `singularityWithInvProg`, `singularityProg` |
| Lemma 3 (`lem:singularity`, `main.tex:413-421`) | `singularityWithInvProg_eval_nonsingular`, `singularityWithInvProg_eval_singular`, `singularityProg_eval_iff_det_eq_zero`, `singularityWithInvProg_bitComplexity`, `lemma_singularity_omega` |
| Fact 1 (Cramer's rule, `main.tex:429-432`) | `cramer_rule_rat`, `cramer_rule_of_mulVec` |
| Lemma 4 (`lem:absolute_value_of_det`, `main.tex:443-449`) | `det_eq_mul_det_updateCol_of_mulVec_coord`, `lemma_absolute_value_of_det_general`, `generalizedEuclid_det_eq_mul_prod` |
| Corollary 2 (`obs:abs_det`, `main.tex:453-458`) | `generalizedEuclid_abs_det_eq_prod` |
| Corollary 3 (`obs:same_sign_dets`, `main.tex:460-462`) | `generalizedEuclid_sign_det_eq` |
| Lemma 5 (`lem:det_mod`, `main.tex:469-487`) | `reconstructSignedDet`, `reconstructSignedDet_eq_det`, `modDetProg`, `modDetProg_eval`, `modDetProg_bitComplexity`, `lemma_det_mod_omega` |
| Corollary 4 (`cor:sign_unomodular_complexity`, `main.tex:490-492`) | `reconstructSignedDet_unimodular`, `unimodularDetProg`, `unimodularDetProg_eval`, `unimodularDetProg_bitComplexity` |
| Algorithm 3 (`alg:determinant`, `main.tex:499-520`) | `determinantProg`, `computeDeterminant` |
| Theorem 2 (`main.tex:522-535`) | `determinantProg_eval_eq_det`, `determinantProg_bitComplexity`, `theorem_determinant_omega`, `computeDeterminant_eq_det` |

## Upstream Declarations Reused

- **Mathlib**: `Matrix.det`, `Matrix.adjugate`, `Matrix.cramer`, `Matrix.det_updateCol_sum`, `ZMod`, `MeasureTheory.Measure.addHaar_parallelepiped`, `Int.gcd_eq_gcd_ab`.
- **TauCeti**: `Matrix.abs_det_le_prod_sum_abs`, `Matrix.abs_det_le_prod_sum_abs'` (`TauCeti.LinearAlgebra.Matrix.AbsoluteValue`).
- **PaperLib**: `Matrix.intLatticeSubgroup`, `Matrix.intLatticeSubgroup_eq_closure_cols`, `Matrix.intLatticeSubgroup_one` (`PaperLib.LinearAlgebra.Matrix.IntegerLattice`).
- **Cslib**: `Cslib.FreeM`, `Cslib.FreeM.eval`, `Cslib.FreeM.cost` (`Cslib.Algorithms.Lean.Query.FreeM`).
- **CslibFrontier**: `Cslib.RAM.bitLength` (`CslibFrontier.Computability.RAM.Cost`), `Matrix.hadamard_det_sq_le` (`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound`), `Cslib.Circuits.Arithmetic.MatrixMultiplication.{omega, AdmissibleExponent, ComputesMatMul, admissibleExponent_three, two_le_omega, omega_le_nine_quarters}` (`CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.{Exponent, StrassenRank, NineQuarters}`).

## Modeling & Implementation Notes

- **Bit-length conventions for edge values**: In the source preprint (`arXiv:2608.21932`), $\log \|M\|$ and $\log \Delta$ denote entry bit-lengths (always $\ge 1$, including when $\|M\|_\infty \le 1$ or $\Delta = 1$). We formalize these using `Cslib.RAM.bitLength n = Nat.log 2 n + 1 ≥ 1` and polylogarithmic factors `(Real.logb 2 (m + 2))^k ≥ 1`, avoiding logarithm degeneracy at $0$ and $1$.
- **Pivot column ordering in Algorithm 1**: Line 5 of Algorithm 1 (`main.tex:328`) selects a row maximizing the denominator lcm and assumes w.l.o.g. that it is row $i$. In `generalizedEuclidStep`, placing the newly constructed basis vector $\mathbf{s}_r$ directly into column $r$ of `curMat` implements this convention without introducing an extra permutation sign factor between `det B` and `det S`.
- **Projection in Algorithm 1 line 10**: In `generalizedEuclidStep`, projecting both the current columns of $C$ and $\mathbf{b}_r - z_r \mathbf{s}_r$ into $\mathrm{span}(B \setminus \mathbf{b}_r)$ (and reducing coordinates modulo $1$ on remaining columns, matching `main.tex:340`) preserves the exact lattice $\mathcal{L}(B \cup C)$ unconditionally (including in Figure 1, where $\mathbf{c} - 3\mathbf{s}_1 = 0$ and $\mathbf{b}_1 - 4\mathbf{s}_1 = (-2, 0)^\top$ generates the projected sublattice) and yields `‖S‖_∞ ≤ d · ‖B‖_∞`.
- **Entry-size guard in Algorithm 2**: In `singularityWithInvProg`, `DetOp.clearDenoms` checks the Cramer/Hadamard bound `L ≤ (d · ‖B‖_∞)^d` and `‖L · X‖_∞ ≤ (d · ‖B‖_∞)^d` before multiplying `B * (L · X)`, so Lemma 3's correctness and complexity bounds hold even if the black-box linear solver produces an arbitrarily large spurious matrix on singular input (`singular_finThree_adversarial_witness`).
- **Bit-complexity reductions**: Because the external bit-complexity algorithms cited by the paper (Birmpilis–Labahn–Storjohann 2023, Klein–Reuter STOC 2025, Hafner–McCurley 1991) are not formalized in the upstream libraries, the bit-complexity statements (Corollary 1, Lemma 3, Lemma 5, Corollary 4, Theorem 2) are formalized as exact `Cslib.FreeM` cost reductions parameterized by the subroutine cost bounds and specialized to the formal circuit exponents `omega ℚ` and `rectOmega ℚ 2`, alongside an unconditional concrete interpreter `concreteDetEval` proving `computeDeterminant_eq_det`.
