module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "Makhlin polytopes are
   Demazure string polytopes", arXiv:2608.23431, https://arxiv.org/abs/2608.23431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23431.MakhlinComparison
public import Papers.arxiv_2608_23431.SimilarityAndExample

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrality of `U_n` and `c_λ`, Commutative Diagram, and Main Theorem

Formalizes Section 4 (`\label{sec:proof}`), Figure 1 (`\label{fig:three-maps}`), and Theorem 1.1
(`\label{thm:main}`) of Ghislain Fourier, *"Makhlin polytopes are Demazure string polytopes"*
(`arXiv:2608.23431`):

1. **Integrality and unimodularity of `U_n` (`\label{prop:U}`)**:
   `compositeIntMatrix_mulVec_single_shortDiag`, `compositeIntMatrix_eq_diag_conj_cflLinearMatrix`,
   `det_compositeIntMatrix_eq_det_cflLinearMatrix`, `compositeIntMatrix_mem_GL`.
2. **Integrality and additivity of `c_λ` (`\label{prop:c}`)**:
   `compositeTranslation_eq_halfDiag`, `exists_int_eq_halfDiag_cflTranslation`,
   `compositeTranslation_add`, `compositeTranslation_zero`.
3. **Commutative diagram (`\label{fig:three-maps}`)**: `three_maps_square_comm_fflv`,
   `three_maps_square_comm`.
4. **Main unimodular affine equivalence (`\label{thm:main}`)**: `phiStringEquiv_intCast`,
   `isUnimodularAffineEquiv_phiStringEquiv`, `phiStringEquiv_add_apply`,
   `phiFFLVEquiv_image_makhlinPolytope`, `phiStringEquiv_image_makhlinPolytope`,
   `makhlinPolytope_equiv_demazureStringPolytope`, and `main_theorem_hypotheses_nonvacuous`.

All results in this file are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); the geometric polytope-equality statements
(`phiFFLVEquiv_image_makhlinPolytope`, `phiStringEquiv_image_makhlinPolytope`,
`makhlinPolytope_equiv_demazureStringPolytope`) assume
`Papers.arxiv_2608_23431.FflvDemazureStringEquivHypothesis` (Cleusters--Fourier--Lerner 2024,
`arXiv:2402.01492`, Theorem 3.1) as an explicit `Prop` hypothesis.
-/

public section

open scoped Matrix
open TauCeti TauCeti.DynkinType TauCeti.LSPath LatticePolytope DemazureString
open PaperLib.DemazureString PaperLib.LSPath

namespace Papers.arxiv_2608_23431

section PropositionU

/-- Column formula for `U_n` on a short-diagonal basis vector `e_{a, \bar a}`:
`U_n(e_{a, \bar a}) = -e_{a, \bar a} - ∑_{c < a} e_{c, \bar a}` (standard Lean axioms). -/
theorem compositeIntMatrix_mulVec_single_shortDiag (n : ℕ) {c₂ : FFLVIdx n}
    (hc₂ : c₂.isShortDiag) :
    (compositeIntMatrix n) *ᵥ Pi.single c₂ (1 : ℤ) =
      -Pi.single c₂ (1 : ℤ) -
        ∑ c₁ ∈ Finset.univ.filter (fun c₁ : FFLVIdx n ↦ c₁.col = c₂.col ∧ c₁.row.1 < c₂.row.1),
          Pi.single c₁ (1 : ℤ) := by
  ext c₁
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    compositeIntMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hc₂ h)]
  simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]
  by_cases heq : c₁ = c₂
  · subst heq
    have hsum0 :
        ∑ x ∈ Finset.univ.filter (fun x : FFLVIdx n ↦
            x.col = c₁.col ∧ x.row.1 < c₁.row.1),
          Pi.single (M := fun _ ↦ ℤ) x 1 c₁ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Pi.single_eq_of_ne (fun h ↦ by
        have hrow : (c₁.row : ℕ) = x.row := congrArg (fun z : FFLVIdx n ↦ (z.row : ℕ)) h
        omega) 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, le_rfl⟩ h), Pi.single_eq_same, hsum0]
    norm_num
  · have hpi0 : Pi.single (M := fun _ ↦ ℤ) c₂ 1 c₁ = 0 := Pi.single_eq_of_ne heq 1
    by_cases hcond : c₁.col = c₂.col ∧ c₁.row.1 ≤ c₂.row.1
    · have hlt : c₁.row.1 < c₂.row.1 :=
        lt_of_le_of_ne hcond.2 fun hrow ↦ heq (FFLVIdx.ext (Fin.ext hrow) hcond.1)
      have hmem : c₁ ∈ Finset.univ.filter (fun x : FFLVIdx n ↦
          x.col = c₂.col ∧ x.row.1 < c₂.row.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1, hlt⟩
      have hsum1 :
          ∑ x ∈ Finset.univ.filter (fun x : FFLVIdx n ↦
              x.col = c₂.col ∧ x.row.1 < c₂.row.1),
            Pi.single (M := fun _ ↦ ℤ) x 1 c₁ = 1 := by
        rw [Finset.sum_eq_single c₁]
        · exact Pi.single_eq_same _ _
        · intro x _ hx; exact Pi.single_eq_of_ne (Ne.symm hx) 1
        · intro hnot; exact absurd hmem hnot
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hpi0, hsum1]
      norm_num
    · have hsum0 :
          ∑ x ∈ Finset.univ.filter (fun x : FFLVIdx n ↦
              x.col = c₂.col ∧ x.row.1 < c₂.row.1),
            Pi.single (M := fun _ ↦ ℤ) x 1 c₁ = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Pi.single_eq_of_ne (fun h ↦ by
          have hcol : c₁.col = x.col := congrArg FFLVIdx.col h
          have hrow : (c₁.row : ℕ) = x.row := congrArg (fun z : FFLVIdx n ↦ (z.row : ℕ)) h
          exact hcond ⟨hcol.trans hx.1, hrow ▸ hx.2.le⟩) 1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), hpi0, hsum0]
      norm_num

/-- Conjugation identity `D_n ∘ X_n ∘ D_n⁻¹ = U_n` as linear maps on `FFLVIdx n → ℝ` (standard Lean
axioms). -/
theorem compositeIntMatrix_eq_diag_conj_cflLinearMatrix (n : ℕ) :
    (makhlinDiagEquiv n).toLinearMap.comp
        ((((cflLinearMatrix n).map (Int.cast : ℤ → ℝ)).mulVecLin).comp
          (makhlinDiagEquiv n).symm.toLinearMap) =
      ((compositeIntMatrix n).map (Int.cast : ℤ → ℝ)).mulVecLin := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
  exact makhlinDiagEquiv_cflLinearMatrix_makhlinDiagEquiv_symm n x

/-- Determinant preservation `(compositeIntMatrix n).det = (cflLinearMatrix n).det = (-1)^(n^2)`
(standard Lean axioms). -/
theorem det_compositeIntMatrix_eq_det_cflLinearMatrix (n : ℕ) :
    (compositeIntMatrix n).det = (cflLinearMatrix n).det := by
  rw [det_compositeIntMatrix, det_cflLinearMatrix]

/-- `U_n` belongs to `GL_N(ℤ)` (`\label{prop:U}`, standard Lean axioms). -/
theorem compositeIntMatrix_mem_GL (n : ℕ) :
    ∃ U : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ,
      (U : Matrix (FFLVIdx n) (FFLVIdx n) ℤ) = compositeIntMatrix n :=
  ⟨compositeLinearGL n, coe_compositeLinearGL n⟩

end PropositionU

section PropositionC

/-- Real-space equality `intCast (c_λ) = (1 / 2) D_n t_{n, μ}` (standard Lean axioms). -/
theorem compositeTranslation_eq_halfDiag (n : ℕ) (lam : Fin n → ℤ) :
    intCast (compositeTranslation n lam) =
      makhlinHalfDiagEquiv n (intCast (cflTranslation n (cWeightOfBWeight n lam))) :=
  (makhlinHalfDiagEquiv_cflTranslation n lam).symm

/-- Explicit integrality of `(1 / 2) D_n t_{n, μ}` (`\label{prop:c}`, standard Lean axioms):
there exists an integer vector `c ∈ ℤ^N` whose real embedding is `(1/2) D_n t_{n, μ}`. -/
theorem exists_int_eq_halfDiag_cflTranslation (n : ℕ) (lam : Fin n → ℤ) :
    ∃ cvec : FFLVIdx n → ℤ,
      intCast cvec =
        makhlinHalfDiagEquiv n (intCast (cflTranslation n (cWeightOfBWeight n lam))) :=
  ⟨compositeTranslation n lam, compositeTranslation_eq_halfDiag n lam⟩

/-- Additivity `c_{λ + ν} = c_λ + c_ν` (`\label{prop:c}`, standard Lean axioms). -/
theorem compositeTranslation_add (n : ℕ) (lam₁ lam₂ : Fin n → ℤ) :
    compositeTranslation n (lam₁ + lam₂) =
      compositeTranslation n lam₁ + compositeTranslation n lam₂ :=
  (compositeTranslation n).map_add lam₁ lam₂

/-- Zero property `c_0 = 0` (standard Lean axioms). -/
theorem compositeTranslation_zero (n : ℕ) :
    compositeTranslation n 0 = 0 :=
  (compositeTranslation n).map_zero

end PropositionC

section DiagramAndMainTheorem

/-- Commutative square (`\label{fig:three-maps}`) in FFLV coordinates `FFLVIdx n → ℝ`:
`Γ_n⁻¹ ∘ T_{n, μ} ∘ (2 D_n⁻¹) = Φ_{n, λ}` (standard Lean axioms). -/
theorem three_maps_square_comm_fflv (n : ℕ) (lam : Fin n → ℤ) (q : FFLVIdx n → ℝ) :
    (gammaFFLVEquiv n).symm
        (cflAffineEquiv n (cWeightOfBWeight n lam) ((makhlinHalfDiagEquiv n).symm q)) =
      phiFFLVEquiv n lam q :=
  gammaFFLVEquiv_symm_cflAffineEquiv_makhlinHalfDiagEquiv_symm n lam q

/-- Commutative square (`\label{fig:three-maps}`) on string coordinates:
`(Γ_{w_n}^{B,C})⁻¹ (T_{n, μ}(2 D_n⁻¹ q)) = Φ_{n, λ}(q)` in
`Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℝ` (standard Lean axioms). -/
theorem three_maps_square_comm (n : ℕ) (lam : Fin n → ℤ) (q : FFLVIdx n → ℝ) :
    (bcSimilarityWordEquiv (2 * n - 1) (cflDemazureWord n)).symm
        (typeCWordCast (2 * n - 1) (cflDemazureWord n)
          (cflWordSpaceEquiv n
            (cflAffineEquiv n (cWeightOfBWeight n lam) ((makhlinHalfDiagEquiv n).symm q)))) =
      phiStringEquiv n lam q := by
  rw [phiStringEquiv_apply, ← three_maps_square_comm_fflv n lam q]
  ext k
  have hj :
      ((k.cast ((length_typeBWord (2 * n - 1) (cflDemazureWord n)).trans
        (length_typeCWord (2 * n - 1) (cflDemazureWord n)).symm)).cast
        (length_typeCWord (2 * n - 1) (cflDemazureWord n))) =
        k.cast (length_typeBWord (2 * n - 1) (cflDemazureWord n)) := Fin.ext rfl
  simp only [bcSimilarityWordEquiv_symm_apply, typeCWordCast_apply, cflWordSpaceEquiv_apply,
    typeBWordCast_apply, gammaFFLVEquiv_symm_apply, hj, Equiv.apply_symm_apply, Fin.val_cast]

/-- Action of `phiStringEquiv n lam` on an integer lattice vector `z : FFLVIdx n → ℤ`
(standard Lean axioms). -/
theorem phiStringEquiv_intCast (n : ℕ) (lam : Fin n → ℤ) (z : FFLVIdx n → ℤ) :
    phiStringEquiv n lam (intCast z) =
      intCast (fun k : Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length ↦
        ((compositeIntMatrix n) *ᵥ z + compositeTranslation n lam)
          ((cflWordIdxEquiv n).symm
            (k.cast (length_typeBWord (2 * n - 1) (cflDemazureWord n))))) := by
  ext k
  rw [phiStringEquiv_apply, phiFFLVEquiv_intCast, typeBWordCast_apply, cflWordSpaceEquiv_apply,
    intCast_apply, intCast_apply]

/-- Unimodularity of the composite affine map `Φ_{n, λ} : (FFLVIdx n → ℝ) ≃ᵃ[ℝ]
(Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℝ)` (standard Lean axioms). -/
theorem isUnimodularAffineEquiv_phiStringEquiv (n : ℕ) (lam : Fin n → ℤ) :
    IsUnimodularAffineEquiv (phiStringEquiv n lam) := by
  rw [isUnimodularAffineEquiv_iff]
  constructor
  · intro z
    refine ⟨fun k ↦ ((compositeIntMatrix n) *ᵥ z + compositeTranslation n lam)
        ((cflWordIdxEquiv n).symm (k.cast (length_typeBWord (2 * n - 1) (cflDemazureWord n)))),
      phiStringEquiv_intCast n lam z⟩
  · intro w
    let w' : FFLVIdx n → ℤ :=
      fun c ↦ w ((cflWordIdxEquiv n c).cast (length_typeBWord (2 * n - 1) (cflDemazureWord n)).symm)
    have hfflv := (isUnimodularAffineEquiv_iff.mp (isUnimodularAffineEquiv_phiFFLVEquiv n lam)).2 w'
    rcases hfflv with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [phiStringEquiv_symm_apply]
    have hcast :
        (cflWordSpaceEquiv n).symm
            ((typeBWordCast (2 * n - 1) (cflDemazureWord n)).symm (intCast w)) =
          intCast w' := by
      ext c
      simp only [cflWordSpaceEquiv_symm_apply, typeBWordCast_symm_apply, intCast_apply, w']
    rw [hcast, hz]

/-- Additivity `Φ_{n, λ + ν}(x + y) = Φ_{n, λ}(x) + Φ_{n, ν}(y)` in Demazure string
coordinates (standard Lean axioms). -/
theorem phiStringEquiv_add_apply (n : ℕ) (lam₁ lam₂ : Fin n → ℤ) (x y : FFLVIdx n → ℝ) :
    phiStringEquiv n (lam₁ + lam₂) (x + y) =
      phiStringEquiv n lam₁ x + phiStringEquiv n lam₂ y := by
  ext k
  simp only [phiStringEquiv_apply, phiFFLVEquiv_add_apply, map_add, Pi.add_apply]

/-- Main polytope equality in FFLV coordinates:
`Φ_{n, λ}(P_Mak^{B_n}(λ)) = Q_{w_n}^{B_{2n-1}}(\widetilde{λ})` transported to `FFLVIdx n → ℝ`
(assumes `FflvDemazureStringEquivHypothesis`; standard Lean axioms). -/
theorem phiFFLVEquiv_image_makhlinPolytope
    (hCFL : FflvDemazureStringEquivHypothesis)
    {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℤ) (hlam : ∀ i, 0 ≤ lam i)
    (tail : List (Fin (2 * n - 1)))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
          longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1))) :
    phiFFLVEquiv n lam '' makhlinPolytope n (fun i ↦ (lam i : ℝ)) =
      (cflWordSpaceEquiv n).symm ''
        ((typeBWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
          demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1))
            (typeBWord (2 * n - 1) (cflDemazureWord n))
            (typeBWord (2 * n - 1) tail) (bLiftWeight n lam)) := by
  let μ : Fin n → ℤ := cWeightOfBWeight n lam
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    dsimp only [μ]
    rw [cWeightOfBWeight_apply]
    split_ifs <;> linarith [hlam i]
  have hredC :
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
        (typeCSimplyConnectedBase (2 * n - 1))).IsReduced
          (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) :=
    (isReduced_typeCWord_iff_isReduced_typeBWord (2 * n - 1) _).mpr hred
  have hlongC :
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
        (typeCSimplyConnectedBase (2 * n - 1))).wordProd
          (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
        longestWeyl (typeCSimplyConnectedRootDatum (2 * n - 1))
          (typeCSimplyConnectedBase (2 * n - 1)) :=
    (wordProd_typeCWord_eq_longestWeyl_iff (2 * n - 1) _).mpr hlong
  have hmak :
      (makhlinHalfDiagEquiv n).symm '' makhlinPolytope n (fun i ↦ (lam i : ℝ)) =
        fflvPolytope n (fun i ↦ (μ i : ℝ)) := by
    rw [makhlinHalfDiagEquiv_symm_image_makhlinPolytope]
    congr 1
    ext i
    exact cWeightOfBWeightR_intCast n lam i
  have hcfl := (fflvDemazureStringEquivHypothesis_iff.mp hCFL) n hn μ hμ_nonneg tail hredC hlongC
  have hsim := gammaFFLVEquiv_image_demazureStringPolytope n tail hred hlong lam
  calc
    phiFFLVEquiv n lam '' makhlinPolytope n (fun i ↦ (lam i : ℝ))
      = (gammaFFLVEquiv n).symm ''
          (cflAffineEquiv n μ ''
            ((makhlinHalfDiagEquiv n).symm '' makhlinPolytope n (fun i ↦ (lam i : ℝ)))) := by
          rw [Set.image_image, Set.image_image]
          refine Set.image_congr fun q _ ↦ ?_
          exact (three_maps_square_comm_fflv n lam q).symm
    _ = (gammaFFLVEquiv n).symm '' (cflAffineEquiv n μ '' fflvPolytope n (fun i ↦ (μ i : ℝ))) := by
          rw [hmak]
    _ = (gammaFFLVEquiv n).symm ''
          ((cflWordSpaceEquiv n).symm ''
            ((typeCWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
              demazureStringPolytope (typeCSimplyConnectedRootDatum (2 * n - 1))
                (typeCSimplyConnectedBase (2 * n - 1))
                (typeCWord (2 * n - 1) (cflDemazureWord n))
                (typeCWord (2 * n - 1) tail) (bLiftWeight n μ))) := by
          rw [hcfl, bLiftWeight_def]
    _ = (gammaFFLVEquiv n).symm ''
          (gammaFFLVEquiv n ''
            ((cflWordSpaceEquiv n).symm ''
              ((typeBWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
                demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
                  (typeBSimplyConnectedBase (2 * n - 1))
                  (typeBWord (2 * n - 1) (cflDemazureWord n))
                  (typeBWord (2 * n - 1) tail) (bLiftWeight n lam)))) := by
          rw [hsim]
    _ = (cflWordSpaceEquiv n).symm ''
          ((typeBWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
            demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
              (typeBSimplyConnectedBase (2 * n - 1))
              (typeBWord (2 * n - 1) (cflDemazureWord n))
              (typeBWord (2 * n - 1) tail) (bLiftWeight n lam)) := by
          rw [Set.image_image]
          simp

/-- Main polytope equality (`\label{thm:main}`): for `n ≥ 2` and any dominant integral weight
`λ = ∑ a_i ω_i` of type `B_n`, `phiStringEquiv n lam` is a unimodular affine equivalence mapping
Makhlin's polytope `P_Mak^{B_n}(λ)` onto the type-`B_{2n-1}` Demazure string polytope
`Q_{w_n}^{B_{2n-1}}(\widetilde{λ})` (assumes `FflvDemazureStringEquivHypothesis`; standard Lean
axioms). -/
theorem phiStringEquiv_image_makhlinPolytope
    (hCFL : FflvDemazureStringEquivHypothesis)
    {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℤ) (hlam : ∀ i, 0 ≤ lam i)
    (tail : List (Fin (2 * n - 1)))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
          longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1))) :
    phiStringEquiv n lam '' makhlinPolytope n (fun i ↦ (lam i : ℝ)) =
      demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))
        (typeBWord (2 * n - 1) (cflDemazureWord n))
        (typeBWord (2 * n - 1) tail) (bLiftWeight n lam) := by
  have hcomp :
      phiStringEquiv n lam '' makhlinPolytope n (fun i ↦ (lam i : ℝ)) =
        typeBWordCast (2 * n - 1) (cflDemazureWord n) ''
          (cflWordSpaceEquiv n ''
            (phiFFLVEquiv n lam '' makhlinPolytope n (fun i ↦ (lam i : ℝ)))) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun x _ ↦ ?_
    exact phiStringEquiv_apply n lam x
  rw [hcomp, phiFFLVEquiv_image_makhlinPolytope hCFL hn lam hlam tail hred hlong,
    Set.image_image, Set.image_image, Set.image_image]
  simp

/-- Existential formulation of the main equivalence (`\label{thm:main}`): for every `n ≥ 2`,
choosing a reduced longest-element extension of `w_n` in `B_{2n-1}`, there exists a family of
unimodular affine equivalences `Φ_{n, λ}` indexed by `λ : Fin n → ℤ` carrying
`P_Mak^{B_n}(λ)` onto `Q_{w_n}^{B_{2n-1}}(\widetilde{λ})` compatibly with addition of dominant
weights (assumes `FflvDemazureStringEquivHypothesis`; standard Lean axioms). -/
theorem makhlinPolytope_equiv_demazureStringPolytope
    (hCFL : FflvDemazureStringEquivHypothesis) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (tail : List (Fin (2 * n - 1)))
      (Φ : (Fin n → ℤ) →
        (FFLVIdx n → ℝ) ≃ᵃ[ℝ] (Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℝ)),
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
          (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) ∧
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))).wordProd
          (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
            longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
              (typeBSimplyConnectedBase (2 * n - 1)) ∧
      (∀ lam : Fin n → ℤ, IsUnimodularAffineEquiv (Φ lam)) ∧
      (∀ (lam : Fin n → ℤ), (∀ i, 0 ≤ lam i) →
        Φ lam '' makhlinPolytope n (fun i ↦ (lam i : ℝ)) =
          demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1))
            (typeBWord (2 * n - 1) (cflDemazureWord n))
            (typeBWord (2 * n - 1) tail) (bLiftWeight n lam)) ∧
      (∀ lam₁ lam₂ : Fin n → ℤ, ∀ x y : FFLVIdx n → ℝ,
        Φ (lam₁ + lam₂) (x + y) = Φ lam₁ x + Φ lam₂ y) := by
  obtain ⟨tail, hred, hlong⟩ := exists_longest_extension_typeB_cflDemazureWord n
  refine ⟨tail, phiStringEquiv n, hred, hlong,
    fun lam ↦ isUnimodularAffineEquiv_phiStringEquiv n lam,
    fun lam hlam ↦ phiStringEquiv_image_makhlinPolytope hCFL hn lam hlam tail hred hlong,
    fun lam₁ lam₂ x y ↦ phiStringEquiv_add_apply n lam₁ lam₂ x y⟩

/-- Non-vacuity witness for the hypotheses of `phiStringEquiv_image_makhlinPolytope` at rank
`n = 2`, weight `λ = ω_1 + ω_2`, showing the hypothesis tuple is jointly inhabited and the
corresponding Makhlin and Demazure string polytopes are non-empty (and `makhlinLatticePts 2 ω_2`
has cardinality `4`, strictly greater than `1`; standard Lean axioms). -/
theorem main_theorem_hypotheses_nonvacuous :
    ∃ (n : ℕ) (lam : Fin n → ℤ) (tail : List (Fin (2 * n - 1))),
      2 ≤ n ∧
      (∀ i, 0 ≤ lam i) ∧
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
          (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) ∧
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))).wordProd
          (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
            longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
              (typeBSimplyConnectedBase (2 * n - 1)) ∧
      (makhlinPolytope n (fun i ↦ (lam i : ℝ))).Nonempty ∧
      (demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))
        (typeBWord (2 * n - 1) (cflDemazureWord n))
        (typeBWord (2 * n - 1) tail) (bLiftWeight n lam)).Nonempty ∧
      (makhlinLatticePts 2 (Pi.single 1 1)).ncard = 4 := by
  obtain ⟨tail, hred, hlong⟩ := exists_longest_extension_typeB_cflDemazureWord 2
  let lam : Fin 2 → ℤ := ![1, 1]
  have hlam : ∀ i : Fin 2, 0 ≤ lam i := fun i ↦ by fin_cases i <;> decide
  have hdom :
      bLiftWeight 2 lam ∈
        (typeBSimplyConnectedRootDatum 3).dominantChamber (typeBSimplyConnectedBase 3) := by
    rw [bLiftWeight_apply]
    exact cflLiftWeight_mem_typeBDominantChamber hlam
  refine ⟨2, lam, tail, le_rfl, hlam, hred, hlong,
    ⟨0, zero_mem_makhlinPolytope (fun i ↦ Int.cast_nonneg (hlam i))⟩,
    ⟨0, zero_mem_demazureStringPolytope _ _ hdom⟩,
    ncard_makhlinLatticePts_rankTwo_spin⟩

end DiagramAndMainTheorem

end Papers.arxiv_2608_23431
