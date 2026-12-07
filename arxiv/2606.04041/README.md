# $A$-Generalized Hessian Pre-Lie Algebras and $A$-Generalized Yang--Baxter Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yining Sun, Zeyu Hao, Ziyi Zhang, and Liangyun Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`). Every definition, lemma, proposition, theorem, corollary, and example in the
compiled source is proved with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
- **Author(s)**: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun Chen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.04041 (`arXiv:2606.04041v1`); Adv. Theor. Math. Phys., 2027
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). All
  background results recalled from the literature (Bai 2008, Liu--Makhlouf--Song 2021,
  Wang--Bai--Liu--Sheng 2024) as well as the three-dimensional complex classification (Theorem
  4.7) are proved directly from scratch without external axioms.
- **Canonical carriers**: Built on `LinearMap.IsLeftSymmetric`, `LinearMap.leftMul`,
  `LinearMap.rightMul`, `LinearMap.commBracket`, `LinearMap.IsSymplecticLieAlgebra`, and
  `LinearMap.IsChuProduct` from `PaperLib`, together with Mathlib's `LinearMap.BilinForm`,
  `Module.Dual`, `TensorProduct`, `Submodule`, and `Module.finrank`.
- **Formalization notes**: None.

## Module Map

| File | Paper Scope | Key Public Declarations |
|---|---|---|
| `Papers/arxiv-2606.04041.lean` | Umbrella export | Re-exports all 8 submodules |
| `Papers/arxiv-2606.04041/Defs.lean` | Core definitions & tensor duality | `pair2`, `pair3`, `contract13`, `rPlus`, `rMinus`, `rDiff`, `tensorOfLinearMap`, `IsOmegaPreLie`, `IsMultiplicativeOmegaPreLie`, `rightAnnihilator`, `annihilator`, `alphaMap`, `dualMul`, `dualMulGen`, `preLieCYBE`, `genCYBE`, `classicalSEq`, `genSEq`, `jacobiOp`, `IsLAdInvariant`, `IsFactorizableGenCYBESolution`, `IsGenHessianPreLie`, `IsHessianPreLie`, `IsQuadraticPreLie`, `GenHessianPreLieEquiv` |
| `Papers/arxiv-2606.04041/DualStructures.lean` | Section 2 | `IsOmegaPreLie.isOmegaLie_commBracket`, `preLieCYBE_eq_neg_classicalSEq_of_symm`, `genCYBE_eq_neg_genSEq_of_symm`, `dualMul_isLeftSymmetric_iff` (Thm 2.8), `P_op_sub_comp_eq_zero_of_isLAdInvariant` (Lem 2.12), `jacobiOp_alpha_eq` (Lem 2.17), `dualMulGen_isMultiplicativeOmegaPreLie_iff` (Thm 2.18), `dualMulGen_isLeftSymmetric_iff` (Thm 2.22), and Corollaries 2.10, 2.13, 2.20, 2.21, 2.23, 2.24 |
| `Papers/arxiv-2606.04041/SymmetricSolutions.lean` | Sections 3.1–3.3 | `IsPreLieRepr`, `isPreLieRepr_coregular`, `IsGenRelRotaBaxterCoreg`, `classicalSEq_tensorOfLinearMap_eq_zero_iff` (Thm 3.5), `genSEq_tensorOfLinearMap_eq_zero_iff` (Thm 3.6), `genHessian_inv_isGenRelRotaBaxterCoreg` (Prop 3.10), `genHessian_tensor_isSymmGenSEqSol` (Cor 3.11), `genHessian_of_nondegenerate_symm_genSEqSol` (Prop 3.12), `type1Equiv` (Thm 3.14), `type2Equiv` (Thm 3.15), `shift_classical_to_type2` (Prop 3.16), and Examples 3.13 and 3.17 |
| `Papers/arxiv-2606.04041/FactorizableSolutions.lean` | Section 3.4 | `isFactorizableCYBESolution_iff_rMinus` (Lem 3.18), `isFactorizableGenCYBESolution_iff_rMinus` (Lem 3.24), `isFactorizableCYBESolution_of_qrb` (Thm 3.22), `isQRB_of_factorizableCYBESolution` (Thm 3.23), `isFactorizableGenCYBESolution_of_genQRB` (Thm 3.27), `isGenQRB_of_factorizableGenCYBESolution` (Thm 3.28), `isGenQuadraticRotaBaxterPreLie_iff_symplecticLie` (Prop 3.30), `finrank_eq_two_and_bracket_eq_zero_of_genRBSymplecticLie` (Thm 3.31), and 2D abelian witness |
| `Papers/arxiv-2606.04041/StructureTheory.lean` | Section 4.1 | `nonisotropic_isGenHessianPreLie` (Thm 4.1), `exists_nonisotropic_equiv` (Thm 4.2), `doubleExt_isGenHessianPreLie` (Thm 4.3), `simpleDoubleExt_isGenHessianPreLie` (Cor 4.4), `exists_doubleExt_equiv` (Thm 4.5) |
| `Papers/arxiv-2606.04041/Classification3DModels.lean` | Section 4.2 (models & irredundancy) | `Model3D` (families (1)–(13)), `Model3D.isGenHessianPreLie`, `Model3D.u_ne_zero`, `Model3D.ParamEq`, `model3D_iso_iff` |
| `Papers/arxiv-2606.04041/Classification3DProof.lean` | Section 4.2 (completeness) | `classification_3d_genHessianPreLie` (Thm 4.7) |
| `Papers/arxiv-2606.04041/ExampleN1.lean` | Section 4.2 (Example 4.8) | `exN1Mul`, `exN1EquivModelN1`, `exN1_nonzero_symmGenSEqSol_iff`, `exN1_aut_iff`, `exN1_nonzero_symmGenSEqSol_normal_form`, `exN1Gamma_invTensor_eq_solNd`, `exN1SolDeg_isType1_iff`, `exN1SolDeg_isType2_iff` |

## Proof Highlights

- **Direct proof of the 3D complex classification**: Rather than importing an external 3D pre-Lie
  classification catalogue, `Classification3DProof.lean` proves Theorem 4.7 directly from Theorems
  4.2 and 4.5 of the paper, reducing the isotropic branch (`γ(u, u) = 0`) to double extensions of
  one-dimensional Hessian pre-Lie algebras and the non-isotropic branch (`γ(u, u) ≠ 0`) to
  one-dimensional annihilator extensions of two-dimensional complex Hessian pre-Lie algebras.
- **Explicit bijections**: Theorems 3.14 and 3.15 are formalized as explicit `Equiv`s
  (`type1Equiv` and `type2Equiv`), and Theorems 3.27–3.28 include mutual-inverse theorems
  (`qrb_of_factorizableTensorOfQRB` and `factorizableTensorOfQRB_of_factorizable`).
