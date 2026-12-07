# From Clouâtre–Ostermann–Ransford to Okubo–Ando (`arXiv:2606.02922v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Hartz and John E. McCarthy, *From Clouâtre–Ostermann–Ransford to Okubo–Ando* (`arXiv:2606.02922v1`; source TeX `CORtoOA.tex`).

All declarations in `Papers/arxiv_2606_02922/` live strictly inside `namespace Papers.arxiv_2606_02922` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. The open `[COR23]` conjectures (`ClouatreOstermannRansfordPartOne`, `ClouatreOstermannRansfordPartTwo`, `ClouatreOstermannRansfordConjecture`) are formalized as `Prop` predicates, while every compiled claim in the paper—including Theorem 1.2, the scalar-range resolution of `[COR23]` Conjecture 1(ii), Lemma 4.1, and Theorem 1.3 (Okubo–Ando)—is proved unconditionally under standard Lean axioms.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *From Clouâtre–Ostermann–Ransford to Okubo–Ando*
- **Author(s)**: Michael Hartz, John E. McCarthy
- **Copyright**: Copyright © 2026 Michael Hartz, John E. McCarthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02922v1 (`arXiv:2606.02922v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Modules (`Papers/arxiv_2606_02922/`)

- `Papers/arxiv_2606_02922.lean` — Root import module re-exporting the full formalization.
- `Papers/arxiv_2606_02922/Defs.lean` — Conjecture 1 (`[COR23]`) predicates, operator-algebra matrix norms (`Subalgebra.instOperatorSpace` / `ContinuousLinearMap.blockCLM`, `matrixNorm_subalgebra_eq_opNorm_blockCLM`), `ampliation`, `cbNorm`, `IsCompletelyBounded`, `IsCompleteContraction`, `twistedLinearShift`, compression complete contractivity (`matrixNorm_map_compression_le`), unitary `ρ`-dilations (`IsUnitaryRhoDilation`), class `C_ρ` (`IsClassCRho`), polynomial dilation identity `(1)`, and the `C_1` contraction characterization.
- `Papers/arxiv_2606_02922/MainTheorem.lean` — Asymptotic extremal orthogonality (`lem_extremal`, Lemma 4.1), Potapov–Möbius proof of `‖θ^{(n)}‖ ≤ max 1 ‖(θ + β I)^{(n)}‖` (`thm_main_OA`, Theorem 1.2), completely bounded and `n = 1` corollaries (`cor_main_OA_cb`, `thm_main_OA_one`), and the scalar-range resolution of `[COR23]` Conjecture 1(ii) (`cor_conjecture_one_ii_scalar_range`).
- `Papers/arxiv_2606_02922/OkuboAndo.lean` — Naive class-`C_ρ` polynomial estimate (`norm_aeval_le_naive_of_isClassCRho`), polynomial functional calculus on `OperatorDilation.closedDiskPolyOpAlg` (`closedDiskPolyFunCalc` and continuity `continuous_closedDiskPolyFunCalc_of_isClassCRho`), matrix and scalar Okubo–Ando inequalities (`thm_OA_matrix_ineq`, `thm_OA_ineq`), Paulsen similarity characterization (`isCompleteContraction_conjCLM_closedDiskPolyFunCalc_iff`, `cbNorm_closedDiskPolyFunCalc_eq_sInf_conditionNumber`), Theorem 1.3 (`thm_OA`), converse implication to `(2)` (`thm_OA_implies_OA_ineq`), and `ρ > 1` non-contraction sharpness witnesses (`exists_thm_OA_witness_of_gt_one`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Analysis/OperatorSpace/SubalgebraClosure.lean` — Norm-closure extension of continuous linear and algebra maps (`extendTopologicalClosure`) preserving all matrix ampliation norms and complete boundedness.
- `PaperLib/Analysis/OperatorSpace/PotapovMobius.lean` — Potapov–Möbius transform `m_A(X)`, scalar-amplification `A ⊗ I_H`, norm preservation on the closed unit ball of `B(H)`, algebra-membership preservation for closed operator algebras, and holomorphic/norm estimates near `A = 0`.
- `PaperLib/Analysis/OperatorSpace/HaagerupPaulsenWittstock.lean` — Haagerup–Paulsen–Wittstock representation theorem for completely bounded maps from operator spaces into `B(H)`.
- `PaperLib/Analysis/OperatorSpace/PaulsenSimilarity.lean` — Paulsen's similarity theorem for continuous unital homomorphisms from operator algebras into `B(H)`.
- `PaperLib/Analysis/OperatorSpace/ClouatreOstermannRansford.lean` — Uniform-algebra operator space structure, twisted adjoint sum `Λ(f) = θ(f) + θ(α(f))^*`, statement of `[COR23]` Conjecture 1, base cases, and non-vacuity/sharpness witnesses.
- `PaperLib/Analysis/OperatorDilation/VonNeumannInequality.lean` — Closed-disk polynomial algebra `closedDiskPolyOpAlg` and matrix-valued von Neumann inequality for contractions and unitaries.
- `PaperLib/Analysis/OperatorDilation/RhoDilation.lean` — Unitary `ρ`-dilations `IsUnitaryRhoDilation`, class `C_ρ` (`IsClassCRho`), polynomial identity `(1)`, Sz.-Nagy `C_1` theorem, and nilpotent `C_ρ` non-contraction witnesses.

## Source Correspondence

| Source Reference (`CORtoOA.tex`) | Lean Declaration (`Papers.arxiv_2606_02922.*`) | Notes |
|:--- |:--- |:--- |
| Conjecture 1(i)–(ii) (`[COR23]`, lines 69–82) | `ClouatreOstermannRansfordPartOne`, `ClouatreOstermannRansfordPartTwo`, `ClouatreOstermannRansfordConjecture` | Formalized as `Prop` predicates |
| Scalar-range Conjecture 1(ii) (lines 83–86) | `cor_conjecture_one_ii_scalar_range` | Proves `θ` is CB and `‖θ‖_cb ≤ 2` without `α(1) = 1` or `‖α‖_cb ≤ 1` |
| Theorem 1.2 (`thm:main_OA`, lines 87–94) | `thm_main_OA` | `‖θ^{(n)}‖ ≤ max 1 ‖(θ + β I)^{(n)}‖` |
| CB-norm & `n = 1` corollaries (lines 60–61, 96–97) | `cor_main_OA_cb`, `thm_main_OA_one` | `‖θ‖_cb ≤ max 1 ‖θ + β I‖_cb` and `[COR23, Thm. 4.1]` |
| Sz.-Nagy `C_1` characterization (lines 103–104) | `isClassCRho_one_iff_contraction` | `IsClassCRho 1 T ↔ ‖T‖ ≤ 1` |
| Theorem 1.3 (`thm:OA`, lines 108–112, 256–262) | `thm_OA` | Similarity `‖S⁻¹ T S‖ ≤ 1` with `‖S‖ ‖S⁻¹‖ ≤ ρ` |
| Definition 2.1 (`defbc`, lines 133–148) | `ampliation`, `cbNorm`, `IsCompletelyBounded`, `IsCompleteContraction`, `matrixNorm_subalgebra_eq_opNorm_blockCLM` | Operator-algebra matrix norms and CB maps |
| Definition 2.2 (`def_crho`, `(1)`, lines 150–162) | `IsUnitaryRhoDilation`, `IsClassCRho`, `poly_dilation_eq`, `isUnitaryRhoDilation_iff_poly_dilation`, `isClassCRho_iff_poly_dilation` | Positive powers and polynomial `ρ`-dilation `(1)` |
| Okubo–Ando converse `(1.3) ⇒ (2)` (lines 230–235) | `thm_OA_implies_OA_ineq` | Matrix and scalar inequality `(2)` from contraction similarity |
| Inequality `(2)` (`eqn:OA_ineq`, lines 232–235, 248) | `thm_OA_ineq`, `thm_OA_matrix_ineq` | Scalar and matrix-valued Okubo–Ando bounds |
| Naive `C_ρ` bound (lines 236–240) | `norm_aeval_le_naive_of_isClassCRho` | `‖f(T)‖ ≤ ρ ‖f‖_{closedBall 0 1} + \|ρ - 1\| \|f(0)\|` |
| Paulsen similarity for `f ↦ f(T)` (lines 249–253) | `closedDiskPolyFunCalc`, `continuous_closedDiskPolyFunCalc_of_isClassCRho`, `isCompleteContraction_conjCLM_closedDiskPolyFunCalc_iff`, `cbNorm_closedDiskPolyFunCalc_eq_sInf_conditionNumber` | Infimum of `‖S‖ ‖S⁻¹‖` equals `‖f ↦ f(T)‖_cb` |
| Lemma 4.1 (`lem:extremal`, lines 293–354) | `lem_extremal` | Asymptotic orthogonality `⟪R_k x_k, (A_k ⊗ I_H) x_k⟫ → 0` |
| `C_ρ` (`ρ > 1`) sharpness witness | `exists_thm_OA_witness_of_gt_one` | Nilpotent `T` with `‖T‖ = ρ > 1` achieving `‖S‖ ‖S⁻¹‖ = ρ` |

## Verification

Verified on a clean build against Lean `v4.36.0`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_02922
lake exe axioms --module Papers.arxiv_2606_02922
```
