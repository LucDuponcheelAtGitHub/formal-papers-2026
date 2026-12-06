module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.BiasCanonicity
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.ODE.Regularity

/-!
# Global Well-Posedness, Positive Invariance, and Basal Escape (§2.6)

Formalization of Section 2.6 (`thm:well_posedness`, `cor:no_shutdown`) of Ismail Belgacem,
*A Bias-Corrected Weighted Logistic Model for Gene Regulatory Networks: Functional Equivalence with
the Product-of-Logistics and Comparison with Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- `RegulatoryNetwork.bcwReg_pos`, `RegulatoryNetwork.bcwReg_lt_one`,
  `RegulatoryNetwork.contDiff_bcwReg`, `RegulatoryNetwork.contDiff_bcwVecField`,
  `RegulatoryNetwork.contDiff_prodReg`, `RegulatoryNetwork.contDiff_prodVecField`
- `RegulatoryNetwork.hasFDerivAt_weightedSum`, `RegulatoryNetwork.hasFDerivAt_bcwReg`,
  `RegulatoryNetwork.hasFDerivAt_bcwVecField`, `RegulatoryNetwork.abs_fderiv_bcwVecField_single_le`
- `RegulatoryNetwork.abs_bcwReg_sub_le`, `RegulatoryNetwork.sum_abs_w_eq_inDegree`,
  `RegulatoryNetwork.bcwGeneralLipschitzNNReal`,
  `RegulatoryNetwork.lipschitzWith_bcwVecField_general`, `RegulatoryNetwork.bcwLipschitzBound`,
  `RegulatoryNetwork.row_le_bcwLipschitzBound`, `RegulatoryNetwork.norm_bcwVecField_sub_le`,
  `RegulatoryNetwork.lipschitzWith_bcwVecField`
- `RegulatoryNetwork.abs_prodReg_sub_le`, `RegulatoryNetwork.prodLipschitzBound`,
  `RegulatoryNetwork.norm_prodVecField_sub_le`, `RegulatoryNetwork.lipschitzWith_prodVecField`
- `RegulatoryNetwork.bcwTrajectory`, `RegulatoryNetwork.hasDerivAt_bcwTrajectory`,
  `RegulatoryNetwork.contDiff_bcwTrajectory`, `RegulatoryNetwork.contDiffOn_Ici_bcwTrajectory`,
  `RegulatoryNetwork.eq_bcwTrajectory_of_hasDerivWithinAt_Ici`,
  `RegulatoryNetwork.prodTrajectory`, `RegulatoryNetwork.hasDerivAt_prodTrajectory`,
  `RegulatoryNetwork.contDiff_prodTrajectory`, `RegulatoryNetwork.contDiffOn_Ici_prodTrajectory`,
  `RegulatoryNetwork.eq_prodTrajectory_of_hasDerivWithinAt_Ici`
- `RegulatoryNetwork.invariantBox`, `RegulatoryNetwork.bcwTrajectory_mem_invariantBox`,
  `RegulatoryNetwork.prodTrajectory_mem_invariantBox`, `RegulatoryNetwork.thm_well_posedness`
- `RegulatoryNetwork.bcwReg_zero_eq`, `RegulatoryNetwork.bcwVecField_zero_pos`,
  `RegulatoryNetwork.bcwVecField_zero_ne_zero`

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 2.6, Theorem 1, Eq. (17)–(19) (`journal_paper.tex:936–1006`):
  `RegulatoryNetwork.contDiff_bcwVecField`, `RegulatoryNetwork.hasFDerivAt_bcwVecField`,
  `RegulatoryNetwork.abs_fderiv_bcwVecField_single_le`, `RegulatoryNetwork.bcwLipschitzBound`,
  `RegulatoryNetwork.norm_bcwVecField_sub_le`, `RegulatoryNetwork.lipschitzWith_bcwVecField`,
  `RegulatoryNetwork.bcwTrajectory`, `RegulatoryNetwork.contDiffOn_Ici_bcwTrajectory`,
  `RegulatoryNetwork.eq_bcwTrajectory_of_hasDerivWithinAt_Ici`,
  `RegulatoryNetwork.invariantBox`, `RegulatoryNetwork.bcwTrajectory_mem_invariantBox`,
  `RegulatoryNetwork.thm_well_posedness`.
- Corollary 1, Eq. (20) (`journal_paper.tex:1020–1040`):
  `RegulatoryNetwork.bcwReg_pos`, `RegulatoryNetwork.bcwReg_zero_eq`,
  `RegulatoryNetwork.bcwVecField_zero_pos`, `RegulatoryNetwork.bcwVecField_zero_ne_zero`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2606_04709

namespace RegulatoryNetwork

section WellPosedness

variable {n : ℕ} (G : RegulatoryNetwork n)

private lemma sigmoid_mul_one_sub_le_quarter (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

private lemma abs_sigmoid_sub_le (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4 := by
  have hlip : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
    refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, congrFun Real.deriv_sigmoid z,
      abs_of_pos (mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z)))]
    exact_mod_cast sigmoid_mul_one_sub_le_quarter z
  simpa [Real.dist_eq, div_eq_inv_mul] using hlip.dist_le_mul a b

/-- Strict positivity `0 < f_i^{wgt,bc}(x)` everywhere on `ℝ^n`. -/
theorem bcwReg_pos (i : Fin n) (x : Fin n → ℝ) : 0 < G.bcwReg i x := by
  rw [bcwReg_def]; exact Real.sigmoid_pos _

/-- Strict upper bound `f_i^{wgt,bc}(x) < 1` everywhere on `ℝ^n`. -/
theorem bcwReg_lt_one (i : Fin n) (x : Fin n → ℝ) : G.bcwReg i x < 1 := by
  rw [bcwReg_def]; exact Real.sigmoid_lt_one _

/-- Smoothness of `weightedSum` of arbitrary order `k : WithTop ℕ∞` on `ℝ^n`. -/
theorem contDiff_weightedSum (i : Fin n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (G.weightedSum i) := by
  rw [funext (G.weightedSum_def i)]
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).sub contDiff_const)

/-- Smoothness (`C^∞`/`C^ω`) of `bcwReg i` on `ℝ^n`. -/
theorem contDiff_bcwReg (i : Fin n) {k : WithTop ℕ∞} : ContDiff ℝ k (G.bcwReg i) := by
  rw [funext (G.bcwReg_def i)]
  exact (contDiff_sigmoid.of_le le_top).comp
    (contDiff_const.mul ((G.contDiff_weightedSum i).add contDiff_const))

/-- Smoothness (`C^∞`/`C^ω`) of the bias-corrected weighted vector field `bcwVecField` on `ℝ^n`. -/
theorem contDiff_bcwVecField {k : WithTop ℕ∞} : ContDiff ℝ k G.bcwVecField := by
  rw [funext G.bcwVecField_def]
  exact contDiff_pi.mpr fun i ↦
    (contDiff_const.mul (G.contDiff_bcwReg i)).sub
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i))

/-- Smoothness (`C^∞`/`C^ω`) of `prodReg i` on `ℝ^n`. -/
theorem contDiff_prodReg (i : Fin n) {k : WithTop ℕ∞} : ContDiff ℝ k (G.prodReg i) := by
  rw [funext (G.prodReg_def i)]
  have ha : ContDiff ℝ k (fun x : Fin n → ℝ ↦
      ∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) :=
    contDiff_prod fun j _ ↦
      (contDiff_logisticAct (G.θ i j) G.lam).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)
  have hr : ContDiff ℝ k (fun x : Fin n → ℝ ↦
      ∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam) :=
    contDiff_prod fun k _ ↦
      (contDiff_logisticRep (G.θ i k) G.lam).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k)
  exact ha.mul hr

/-- Smoothness (`C^∞`/`C^ω`) of the product-of-logistics vector field `prodVecField` on `ℝ^n`. -/
theorem contDiff_prodVecField {k : WithTop ℕ∞} : ContDiff ℝ k G.prodVecField := by
  rw [funext G.prodVecField_def]
  exact contDiff_pi.mpr fun i ↦
    (contDiff_const.mul (G.contDiff_prodReg i)).sub
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i))

/-- Explicit Fréchet derivative of `weightedSum i` at `x`. -/
theorem hasFDerivAt_weightedSum (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (G.weightedSum i)
      (∑ j : Fin n, G.w i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun y : Fin n → ℝ ↦ G.w i j * (y j - G.θ i j))
        (G.w i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := fun j _ ↦ by
    simpa [smul_eq_mul] using
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.sub_const
        (G.θ i j)).const_mul (G.w i j))
  exact (HasFDerivAt.sum hterm).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [G.weightedSum_def i y])

/-- Explicit Fréchet derivative of `bcwReg i` at `x`:
`D(bcwReg i)(x)(v) = bcwReg i x * (1 - bcwReg i x) * λ * ∑_j w_{ij} v_j`. -/
theorem hasFDerivAt_bcwReg (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (G.bcwReg i)
      ((G.bcwReg i x * (1 - G.bcwReg i x) * G.lam) •
        ∑ j : Fin n,
          G.w i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  have harg : HasFDerivAt (fun y : Fin n → ℝ ↦ G.lam * (G.weightedSum i y + G.bcwBias i))
      (G.lam • ∑ j : Fin n,
        G.w i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
    simpa [smul_eq_mul] using
      ((G.hasFDerivAt_weightedSum i x).add_const (G.bcwBias i)).const_mul G.lam
  have hsig :=
    (Real.hasDerivAt_sigmoid (G.lam * (G.weightedSum i x + G.bcwBias i))).comp_hasFDerivAt x harg
  refine (hsig.congr_of_eventuallyEq (.of_forall fun y ↦ (G.bcwReg_def i y).symm)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, bcwReg_def]
  ring

/-- Explicit component Fréchet derivative of `bcwVecField · i` at `x`. -/
theorem hasFDerivAt_bcwVecField_coord (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y ↦ G.bcwVecField y i)
      ((G.κ i * (G.bcwReg i x * (1 - G.bcwReg i x)) * G.lam) •
          (∑ j : Fin n,
            G.w i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) -
        G.γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  have h1 := (G.hasFDerivAt_bcwReg i x).const_mul (G.κ i)
  have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ G.γ i * y i)
      (G.γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
    simpa [smul_eq_mul] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.const_mul
        (G.γ i))
  refine (h1.sub h2).congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

/-- Explicit Fréchet derivative of `bcwVecField` at `x`. -/
theorem hasFDerivAt_bcwVecField (x : Fin n → ℝ) :
    HasFDerivAt G.bcwVecField
      (ContinuousLinearMap.pi fun i ↦
        (G.κ i * (G.bcwReg i x * (1 - G.bcwReg i x)) * G.lam) •
            (∑ j : Fin n,
              G.w i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) -
          G.γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  hasFDerivAt_pi.mpr fun i ↦ G.hasFDerivAt_bcwVecField_coord i x

/-- Jacobian entry formula and uniform partial-derivative bound: for `κ_i ≥ 0`, `λ ≥ 0`, and
`γ_i ≥ 0`, the `(i, l)` partial derivative of `bcwVecField` satisfies
`|∂ F_i / ∂ x_l (x)| ≤ κ_i (λ |w_{il}| / 4) + γ_i δ_{il}`. -/
theorem abs_fderiv_bcwVecField_single_le {i l : Fin n} (hκ : 0 ≤ G.κ i) (hlam : 0 ≤ G.lam)
    (hγ : 0 ≤ G.γ i) (x : Fin n → ℝ) :
    |(fderiv ℝ (fun y ↦ G.bcwVecField y i) x) (Pi.single l 1)| ≤
      G.κ i * (G.lam * |G.w i l| / 4) + (if i = l then G.γ i else 0) := by
  classical
  let e_l : Fin n → ℝ := Pi.single l 1
  change |(fderiv ℝ (fun y ↦ G.bcwVecField y i) x) e_l| ≤ _
  rw [(G.hasFDerivAt_bcwVecField_coord i x).fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum : (∑ j : Fin n, G.w i j * e_l j) = G.w i l := by
    rw [Finset.sum_eq_single l]
    · simp [e_l]
    · intro j _ hjl; simp [e_l, Pi.single_eq_of_ne hjl]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hdiag : G.γ i * e_l i = if i = l then G.γ i else 0 := by
    rcases eq_or_ne i l with rfl | hne
    · simp [e_l]
    · simp [e_l, hne]
  rw [hsum, hdiag]
  have hsig_nonneg : 0 ≤ G.bcwReg i x * (1 - G.bcwReg i x) :=
    mul_nonneg (G.bcwReg_pos i x).le (sub_nonneg.mpr (G.bcwReg_lt_one i x).le)
  have hsig_q : G.bcwReg i x * (1 - G.bcwReg i x) ≤ 1 / 4 := by
    rw [bcwReg_def]
    exact sigmoid_mul_one_sub_le_quarter _
  calc |G.κ i * (G.bcwReg i x * (1 - G.bcwReg i x)) * G.lam * G.w i l -
          if i = l then G.γ i else 0|
      ≤ |G.κ i * (G.bcwReg i x * (1 - G.bcwReg i x)) * G.lam * G.w i l| +
          |if i = l then G.γ i else 0| := abs_sub _ _
    _ = G.κ i * (G.bcwReg i x * (1 - G.bcwReg i x)) * G.lam * |G.w i l| +
          (if i = l then G.γ i else 0) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hκ hsig_nonneg) hlam)]
        congr 1; split_ifs <;> simp [abs_of_nonneg hγ]
    _ ≤ G.κ i * (1 / 4) * G.lam * |G.w i l| + (if i = l then G.γ i else 0) := by gcongr
    _ = G.κ i * (G.lam * |G.w i l| / 4) + (if i = l then G.γ i else 0) := by ring

/-- Pointwise `ℓ^∞` difference bound for `bcwReg i` under general weights:
`|bcwReg i x - bcwReg i y| ≤ (|λ| / 4) * (∑_j |w_{ij}|) * ‖x - y‖`. -/
theorem abs_bcwReg_sub_le (i : Fin n) (x y : Fin n → ℝ) :
    |G.bcwReg i x - G.bcwReg i y| ≤ (|G.lam| / 4) * (∑ j, |G.w i j|) * ‖x - y‖ := by
  rw [bcwReg_def, bcwReg_def]
  have hsig := abs_sigmoid_sub_le (G.lam * (G.weightedSum i x + G.bcwBias i))
    (G.lam * (G.weightedSum i y + G.bcwBias i))
  have harg : G.lam * (G.weightedSum i x + G.bcwBias i) -
      G.lam * (G.weightedSum i y + G.bcwBias i) =
      G.lam * ∑ j, G.w i j * (x j - y j) := by
    have hdiff : G.weightedSum i x - G.weightedSum i y = ∑ j, G.w i j * (x j - y j) := by
      rw [weightedSum_def, weightedSum_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc G.lam * (G.weightedSum i x + G.bcwBias i) -
            G.lam * (G.weightedSum i y + G.bcwBias i)
        = G.lam * (G.weightedSum i x - G.weightedSum i y) := by ring
      _ = G.lam * ∑ j, G.w i j * (x j - y j) := by rw [hdiff]
  rw [harg, abs_mul] at hsig
  have hwsum : |∑ j, G.w i j * (x j - y j)| ≤ (∑ j, |G.w i j|) * ‖x - y‖ := by
    calc |∑ j, G.w i j * (x j - y j)|
        ≤ ∑ j, |G.w i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |G.w i j| * |x j - y j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ j, |G.w i j| * ‖x - y‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
      _ = (∑ j, |G.w i j|) * ‖x - y‖ := by rw [← Finset.sum_mul]
  calc |Real.sigmoid (G.lam * (G.weightedSum i x + G.bcwBias i)) -
          Real.sigmoid (G.lam * (G.weightedSum i y + G.bcwBias i))|
      ≤ |G.lam| * |∑ j, G.w i j * (x j - y j)| / 4 := hsig
    _ ≤ |G.lam| * ((∑ j, |G.w i j|) * ‖x - y‖) / 4 := by gcongr
    _ = (|G.lam| / 4) * (∑ j, |G.w i j|) * ‖x - y‖ := by ring

/-- Under `G.IsUnitMagnitude`, `∑_j |w_{ij}| = m_i`. -/
theorem sum_abs_w_eq_inDegree (hunit : G.IsUnitMagnitude) (i : Fin n) :
    (∑ j, |G.w i j|) = (G.inDegree i : ℝ) := by
  have hsub : (∑ j, |G.w i j|) = ∑ j ∈ G.regulators i, |G.w i j| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_regulators_iff, not_not] at hj; simp [hj]
  have hones : (∑ j ∈ G.regulators i, |G.w i j|) = ∑ _j ∈ G.regulators i, (1 : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ hunit i j (G.mem_regulators_iff.mp hj)
  rw [hsub, hones, Finset.sum_const, inDegree_def, nsmul_eq_mul, mul_one]

/-- General global `ℓ^∞` Lipschitz constant for `bcwVecField` without unit-weight restriction. -/
@[nolint defsWithUnderscore]
noncomputable def bcwGeneralLipschitzNNReal : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    ⟨|G.κ i| * (|G.lam| / 4) * (∑ j, |G.w i j|) + |G.γ i|, by positivity⟩

/-- Global Lipschitz continuity of `bcwVecField` on `ℝ^n` for arbitrary network parameters. -/
theorem lipschitzWith_bcwVecField_general :
    LipschitzWith G.bcwGeneralLipschitzNNReal G.bcwVecField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hle : |G.κ i| * (|G.lam| / 4) * (∑ j, |G.w i j|) + |G.γ i| ≤
      (G.bcwGeneralLipschitzNNReal : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun i : Fin n ↦
      (⟨|G.κ i| * (|G.lam| / 4) * (∑ j, |G.w i j|) + |G.γ i|, by positivity⟩ : ℝ≥0))
      (Finset.mem_univ i)
  have hreg := G.abs_bcwReg_sub_le i x y
  have hxi : |x i - y i| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  rw [Pi.sub_apply, bcwVecField_apply, bcwVecField_apply, Real.norm_eq_abs,
    show G.κ i * G.bcwReg i x - G.γ i * x i - (G.κ i * G.bcwReg i y - G.γ i * y i) =
      G.κ i * (G.bcwReg i x - G.bcwReg i y) - G.γ i * (x i - y i) by ring]
  calc |G.κ i * (G.bcwReg i x - G.bcwReg i y) - G.γ i * (x i - y i)|
      ≤ |G.κ i * (G.bcwReg i x - G.bcwReg i y)| + |G.γ i * (x i - y i)| := abs_sub _ _
    _ = |G.κ i| * |G.bcwReg i x - G.bcwReg i y| + |G.γ i| * |x i - y i| := by
        rw [abs_mul, abs_mul]
    _ ≤ |G.κ i| * ((|G.lam| / 4) * (∑ j, |G.w i j|) * ‖x - y‖) + |G.γ i| * ‖x - y‖ := by gcongr
    _ = (|G.κ i| * (|G.lam| / 4) * (∑ j, |G.w i j|) + |G.γ i|) * ‖x - y‖ := by ring
    _ ≤ G.bcwGeneralLipschitzNNReal * ‖x - y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Explicit Lipschitz constant `M = max_i (κ_i λ m_i / 4 + γ_i)` (as an `ℝ≥0` sup over `Fin n`,
hence `0` when `n = 0`) for the unit-magnitude bias-corrected weighted GRN vector field. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bcwLipschitzBound : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    ⟨max 0 (G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) + G.γ i), le_max_left _ _⟩

lemma bcwLipschitzBound_def :
    G.bcwLipschitzBound = Finset.univ.sup fun i ↦
      ⟨max 0 (G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) + G.γ i), le_max_left _ _⟩ := rfl

/-- For every gene `i`, `κ_i λ m_i / 4 + γ_i ≤ bcwLipschitzBound`. -/
theorem row_le_bcwLipschitzBound (i : Fin n) :
    G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) + G.γ i ≤ G.bcwLipschitzBound := by
  have hsup : (⟨max 0 (G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) + G.γ i), le_max_left _ _⟩ : ℝ≥0) ≤
      G.bcwLipschitzBound := Finset.le_sup
    (f := fun i : Fin n ↦
      (⟨max 0 (G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) + G.γ i), le_max_left _ _⟩ : ℝ≥0))
    (Finset.mem_univ i)
  exact (le_max_right 0 _).trans (NNReal.coe_le_coe.mpr hsup)

/-- Explicit global `ℓ^∞` Lipschitz bound: under `HasPosParams` and `IsUnitMagnitude`,
`‖F(x) - F(y)‖ ≤ M ‖x - y‖` with `M = bcwLipschitzBound`. -/
theorem norm_bcwVecField_sub_le (hpos : G.HasPosParams) (hunit : G.IsUnitMagnitude)
    (x y : Fin n → ℝ) :
    ‖G.bcwVecField x - G.bcwVecField y‖ ≤ G.bcwLipschitzBound * ‖x - y‖ := by
  obtain ⟨hlam, hκ, hγ, _⟩ := hpos
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hreg := G.abs_bcwReg_sub_le i x y
  rw [abs_of_pos hlam, G.sum_abs_w_eq_inDegree hunit i] at hreg
  have hxi : |x i - y i| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  have hrow := G.row_le_bcwLipschitzBound i
  have hκ0 : 0 ≤ G.κ i := (hκ i).le
  have hγ0 : 0 ≤ G.γ i := (hγ i).le
  rw [Pi.sub_apply, bcwVecField_apply, bcwVecField_apply, Real.norm_eq_abs,
    show G.κ i * G.bcwReg i x - G.γ i * x i - (G.κ i * G.bcwReg i y - G.γ i * y i) =
      G.κ i * (G.bcwReg i x - G.bcwReg i y) - G.γ i * (x i - y i) by ring]
  calc |G.κ i * (G.bcwReg i x - G.bcwReg i y) - G.γ i * (x i - y i)|
      ≤ |G.κ i * (G.bcwReg i x - G.bcwReg i y)| + |G.γ i * (x i - y i)| := abs_sub _ _
    _ = G.κ i * |G.bcwReg i x - G.bcwReg i y| + G.γ i * |x i - y i| := by
        rw [abs_mul, abs_mul, abs_of_pos (hκ i), abs_of_pos (hγ i)]
    _ ≤ G.κ i * ((G.lam / 4) * (G.inDegree i : ℝ) * ‖x - y‖) + G.γ i * ‖x - y‖ := by gcongr
    _ = (G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) + G.γ i) * ‖x - y‖ := by ring
    _ ≤ G.bcwLipschitzBound * ‖x - y‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg _)

/-- `LipschitzWith` packaging of `norm_bcwVecField_sub_le`. -/
theorem lipschitzWith_bcwVecField (hpos : G.HasPosParams) (hunit : G.IsUnitMagnitude) :
    LipschitzWith G.bcwLipschitzBound G.bcwVecField :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using G.norm_bcwVecField_sub_le hpos hunit x y

/-- Pointwise `ℓ^∞` difference bound for `prodReg i`:
`|prodReg i x - prodReg i y| ≤ (|λ| / 4) * m_i * ‖x - y‖`. -/
theorem abs_prodReg_sub_le (i : Fin n) (x y : Fin n → ℝ) :
    |G.prodReg i x - G.prodReg i y| ≤ (|G.lam| / 4) * (G.inDegree i : ℝ) * ‖x - y‖ := by
  rw [G.prodReg_eq_prod_sigmoid_sign i x, G.prodReg_eq_prod_sigmoid_sign i y]
  have hprod : |(∏ j ∈ G.regulators i,
        Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j))) -
      ∏ j ∈ G.regulators i,
        Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (y j - G.θ i j))| ≤
      ∑ j ∈ G.regulators i,
        |Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) -
          Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (y j - G.θ i j))| := by
    classical
    induction (G.regulators i) using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      simp only [Finset.prod_insert hat, Finset.sum_insert hat]
      set fa := Real.sigmoid (G.lam * (if 0 < G.w i a then 1 else -1) * (x a - G.θ i a))
      set ga := Real.sigmoid (G.lam * (if 0 < G.w i a then 1 else -1) * (y a - G.θ i a))
      set Pt := ∏ j ∈ t, Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j))
      set Qt := ∏ j ∈ t, Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (y j - G.θ i j))
      have hPt0 : 0 ≤ Pt := Finset.prod_nonneg fun _ _ ↦ Real.sigmoid_nonneg _
      have hPt1 : Pt ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ Real.sigmoid_nonneg _)
        fun _ _ ↦ Real.sigmoid_le_one _
      have hga0 : 0 ≤ ga := Real.sigmoid_nonneg _
      have hga1 : ga ≤ 1 := Real.sigmoid_le_one _
      calc |fa * Pt - ga * Qt|
          = |(fa - ga) * Pt + ga * (Pt - Qt)| := by ring_nf
        _ ≤ |(fa - ga) * Pt| + |ga * (Pt - Qt)| := abs_add_le _ _
        _ = |fa - ga| * Pt + ga * |Pt - Qt| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hPt0, abs_of_nonneg hga0]
        _ ≤ |fa - ga| * 1 + 1 * ∑ j ∈ t,
              |Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) -
                Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (y j - G.θ i j))| := by
            gcongr
        _ = |fa - ga| + _ := by ring
  refine hprod.trans ?_
  calc ∑ j ∈ G.regulators i,
        |Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) -
          Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (y j - G.θ i j))|
      ≤ ∑ j ∈ G.regulators i, (|G.lam| / 4) * ‖x - y‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hs := abs_sigmoid_sub_le
          (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j))
          (G.lam * (if 0 < G.w i j then 1 else -1) * (y j - G.θ i j))
        have hdiff : G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j) -
            G.lam * (if 0 < G.w i j then 1 else -1) * (y j - G.θ i j) =
            G.lam * (if 0 < G.w i j then 1 else -1) * (x j - y j) := by ring
        have hsign : |(if 0 < G.w i j then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [hdiff, abs_mul, abs_mul, hsign, mul_one] at hs
        have hxj : |x j - y j| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
        linarith [mul_le_mul_of_nonneg_left hxj (abs_nonneg G.lam)]
    _ = (|G.lam| / 4) * (G.inDegree i : ℝ) * ‖x - y‖ := by
        rw [Finset.sum_const, inDegree_def, nsmul_eq_mul]; ring

/-- General global `ℓ^∞` Lipschitz constant for `prodVecField`. -/
@[nolint defsWithUnderscore]
noncomputable def prodLipschitzBound : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    ⟨|G.κ i| * (|G.lam| / 4) * (G.inDegree i : ℝ) + |G.γ i|, by positivity⟩

/-- Global Lipschitz bound `‖prodVecField x - prodVecField y‖ ≤ prodLipschitzBound * ‖x - y‖`. -/
theorem norm_prodVecField_sub_le (x y : Fin n → ℝ) :
    ‖G.prodVecField x - G.prodVecField y‖ ≤ G.prodLipschitzBound * ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hle : |G.κ i| * (|G.lam| / 4) * (G.inDegree i : ℝ) + |G.γ i| ≤
      (G.prodLipschitzBound : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun i : Fin n ↦
      (⟨|G.κ i| * (|G.lam| / 4) * (G.inDegree i : ℝ) + |G.γ i|, by positivity⟩ : ℝ≥0))
      (Finset.mem_univ i)
  have hreg := G.abs_prodReg_sub_le i x y
  have hxi : |x i - y i| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  rw [Pi.sub_apply, prodVecField_apply, prodVecField_apply, Real.norm_eq_abs,
    show G.κ i * G.prodReg i x - G.γ i * x i - (G.κ i * G.prodReg i y - G.γ i * y i) =
      G.κ i * (G.prodReg i x - G.prodReg i y) - G.γ i * (x i - y i) by ring]
  calc |G.κ i * (G.prodReg i x - G.prodReg i y) - G.γ i * (x i - y i)|
      ≤ |G.κ i * (G.prodReg i x - G.prodReg i y)| + |G.γ i * (x i - y i)| := abs_sub _ _
    _ = |G.κ i| * |G.prodReg i x - G.prodReg i y| + |G.γ i| * |x i - y i| := by
        rw [abs_mul, abs_mul]
    _ ≤ |G.κ i| * ((|G.lam| / 4) * (G.inDegree i : ℝ) * ‖x - y‖) + |G.γ i| * ‖x - y‖ := by gcongr
    _ = (|G.κ i| * (|G.lam| / 4) * (G.inDegree i : ℝ) + |G.γ i|) * ‖x - y‖ := by ring
    _ ≤ G.prodLipschitzBound * ‖x - y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Global Lipschitz continuity of `prodVecField` on `ℝ^n`. -/
theorem lipschitzWith_prodVecField : LipschitzWith G.prodLipschitzBound G.prodVecField :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using G.norm_prodVecField_sub_le x y

/-- Global solution curve `t ↦ x^{bcw}(t)` of the bias-corrected weighted GRN ODE from `x₀`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bcwTrajectory (x₀ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  ODE.globalSolution G.bcwVecField G.lipschitzWith_bcwVecField_general x₀

lemma bcwTrajectory_def (x₀ : Fin n → ℝ) :
    G.bcwTrajectory x₀ =
      ODE.globalSolution G.bcwVecField G.lipschitzWith_bcwVecField_general x₀ := rfl

@[simp, grind =]
theorem bcwTrajectory_zero (x₀ : Fin n → ℝ) : G.bcwTrajectory x₀ 0 = x₀ :=
  ODE.globalSolution_zero _ _ x₀

/-- `bcwTrajectory x₀` solves `x'(t) = G.bcwVecField (x(t))` for every `t : ℝ`. -/
theorem hasDerivAt_bcwTrajectory (x₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (G.bcwTrajectory x₀) (G.bcwVecField (G.bcwTrajectory x₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ x₀ t

/-- Coordinate derivative `d/dt (bcwTrajectory x₀ t i) = bcwVecField (bcwTrajectory x₀ t) i`. -/
theorem hasDerivAt_bcwTrajectory_coord (x₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ G.bcwTrajectory x₀ s i) (G.bcwVecField (G.bcwTrajectory x₀ t) i) t :=
  (hasDerivAt_pi.mp (G.hasDerivAt_bcwTrajectory x₀ t)) i

/-- `bcwTrajectory x₀` is globally `C^∞` on `ℝ`. -/
theorem contDiff_bcwTrajectory (x₀ : Fin n → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (G.bcwTrajectory x₀) := by
  rw [← contDiffOn_univ]
  have h := TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := (⊤ : ℕ∞))
    uniqueDiffOn_univ (G.contDiff_bcwVecField (k := (⊤ : ℕ∞))).contDiffOn (mapsTo_univ _ _)
    fun t _ ↦ (G.hasDerivAt_bcwTrajectory x₀ t).hasDerivWithinAt
  simpa using h

/-- `bcwTrajectory x₀` is `C^∞` on `[0, ∞)`. -/
theorem contDiffOn_Ici_bcwTrajectory (x₀ : Fin n → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (G.bcwTrajectory x₀) (Ici 0) :=
  (G.contDiff_bcwTrajectory x₀).contDiffOn

/-- Uniqueness of forward solutions on `[0, ∞)`: any curve `γ` starting at `x₀` and solving
`γ' = bcwVecField ∘ γ` on `[0, ∞)` coincides with `bcwTrajectory x₀` on `[0, ∞)`. -/
theorem eq_bcwTrajectory_of_hasDerivWithinAt_Ici {x₀ : Fin n → ℝ} {γ : ℝ → Fin n → ℝ}
    (h0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (G.bcwVecField (γ t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    γ t = G.bcwTrajectory x₀ t := by
  have hcont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
    (hγ s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt γ (G.bcwVecField (γ s)) (Ici s) s := fun s hs ↦
    (hγ s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hcont_sol : ContinuousOn (G.bcwTrajectory x₀) (Icc 0 t) :=
    (ODE.continuous_globalSolution_apply _ _ x₀).continuousOn
  exact ODE_solution_unique (v := fun _ z ↦ G.bcwVecField z) (a := 0) (b := t)
    (fun _ ↦ G.lipschitzWith_bcwVecField_general) hcont hderiv hcont_sol
    (fun s _ ↦ (G.hasDerivAt_bcwTrajectory x₀ s).hasDerivWithinAt)
    (by rw [h0, G.bcwTrajectory_zero x₀]) ⟨ht, le_rfl⟩

/-- Global solution curve `t ↦ x^{prod}(t)` of the product-of-logistics GRN ODE from `x₀`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prodTrajectory (x₀ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  ODE.globalSolution G.prodVecField G.lipschitzWith_prodVecField x₀

lemma prodTrajectory_def (x₀ : Fin n → ℝ) :
    G.prodTrajectory x₀ = ODE.globalSolution G.prodVecField G.lipschitzWith_prodVecField x₀ := rfl

@[simp, grind =]
theorem prodTrajectory_zero (x₀ : Fin n → ℝ) : G.prodTrajectory x₀ 0 = x₀ :=
  ODE.globalSolution_zero _ _ x₀

/-- `prodTrajectory x₀` solves `x'(t) = G.prodVecField (x(t))` for every `t : ℝ`. -/
theorem hasDerivAt_prodTrajectory (x₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (G.prodTrajectory x₀) (G.prodVecField (G.prodTrajectory x₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ x₀ t

/-- Coordinate derivative `d/dt (prodTrajectory x₀ t i) = prodVecField (prodTrajectory x₀ t) i`. -/
theorem hasDerivAt_prodTrajectory_coord (x₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ G.prodTrajectory x₀ s i) (G.prodVecField (G.prodTrajectory x₀ t) i) t :=
  (hasDerivAt_pi.mp (G.hasDerivAt_prodTrajectory x₀ t)) i

/-- `prodTrajectory x₀` is globally `C^∞` on `ℝ`. -/
theorem contDiff_prodTrajectory (x₀ : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (G.prodTrajectory x₀) := by
  rw [← contDiffOn_univ]
  have h := TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := (⊤ : ℕ∞))
    uniqueDiffOn_univ (G.contDiff_prodVecField (k := (⊤ : ℕ∞))).contDiffOn (mapsTo_univ _ _)
    fun t _ ↦ (G.hasDerivAt_prodTrajectory x₀ t).hasDerivWithinAt
  simpa using h

/-- `prodTrajectory x₀` is `C^∞` on `[0, ∞)`. -/
theorem contDiffOn_Ici_prodTrajectory (x₀ : Fin n → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (G.prodTrajectory x₀) (Ici 0) :=
  (G.contDiff_prodTrajectory x₀).contDiffOn

/-- Uniqueness of forward solutions of `prodVecField` on `[0, ∞)`. -/
theorem eq_prodTrajectory_of_hasDerivWithinAt_Ici {x₀ : Fin n → ℝ} {γ : ℝ → Fin n → ℝ}
    (h0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (G.prodVecField (γ t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    γ t = G.prodTrajectory x₀ t := by
  have hcont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
    (hγ s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt γ (G.prodVecField (γ s)) (Ici s) s := fun s hs ↦
    (hγ s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hcont_sol : ContinuousOn (G.prodTrajectory x₀) (Icc 0 t) :=
    (ODE.continuous_globalSolution_apply _ _ x₀).continuousOn
  exact ODE_solution_unique (v := fun _ z ↦ G.prodVecField z) (a := 0) (b := t)
    (fun _ ↦ G.lipschitzWith_prodVecField) hcont hderiv hcont_sol
    (fun s _ ↦ (G.hasDerivAt_prodTrajectory x₀ s).hasDerivWithinAt)
    (by rw [h0, G.prodTrajectory_zero x₀]) ⟨ht, le_rfl⟩

/-- Compact positively invariant concentration hyper-rectangle `ℬ = ∏_i [0, κ_i / γ_i]`. -/
@[expose, nolint defsWithUnderscore]
def invariantBox : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ G.κ i / G.γ i}

lemma invariantBox_def :
    G.invariantBox = {x | ∀ i, 0 ≤ x i ∧ x i ≤ G.κ i / G.γ i} := rfl

@[simp, grind =]
lemma mem_invariantBox_iff {x : Fin n → ℝ} :
    x ∈ G.invariantBox ↔ ∀ i, 0 ≤ x i ∧ x i ≤ G.κ i / G.γ i := Iff.rfl

private lemma integrating_factor_bounds {y f : ℝ → ℝ} {κ γ : ℝ}
    (hκ : 0 ≤ κ) (hγ : 0 < γ)
    (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s, f s ≤ 1)
    (hy : ∀ s, HasDerivAt y (κ * f s - γ * y s) s)
    (hy0_lo : 0 ≤ y 0) (hy0_hi : y 0 ≤ κ / γ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ y t ∧ y t ≤ κ / γ := by
  have hlo : 0 ≤ y t := by
    let g : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * y s
    have hg' : ∀ s, HasDerivAt g (Real.exp (γ * s) * (κ * f s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (γ * r)) (Real.exp (γ * s) * γ) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).exp
      refine (hexp.mul (hy s)).congr_deriv ?_
      ring
    have hmono : Monotone g := monotone_of_deriv_nonneg
      (fun s ↦ (hg' s).differentiableAt)
      (fun s ↦ by rw [(hg' s).deriv]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hκ (hf0 s)))
    have hg0 : 0 ≤ g t := by
      have h0 : 0 ≤ g 0 := by simpa [g] using hy0_lo
      exact h0.trans (hmono ht)
    exact nonneg_of_mul_nonneg_right hg0 (Real.exp_pos (γ * t))
  have hhi : y t ≤ κ / γ := by
    let h : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * (y s - κ / γ)
    have hh' : ∀ s, HasDerivAt h (Real.exp (γ * s) * (κ * (f s - 1))) s := fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (γ * r)) (Real.exp (γ * s) * γ) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).exp
      refine (hexp.mul ((hy s).sub_const (κ / γ))).congr_deriv ?_
      have hγ0 : γ ≠ 0 := hγ.ne'
      field_simp [hγ0]; ring
    have hanti : Antitone h := antitone_of_deriv_nonpos
      (fun s ↦ (hh' s).differentiableAt)
      (fun s ↦ by
        rw [(hh' s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos hκ (sub_nonpos.mpr (hf1 s))))
    have hht : h t ≤ 0 := (hanti ht).trans (by simpa [h] using sub_nonpos.mpr hy0_hi)
    have hsub : y t - κ / γ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      linarith [mul_pos (Real.exp_pos (γ * t)) hpos]
    linarith
  exact ⟨hlo, hhi⟩

/-- Positive invariance of `ℬ = ∏_i [0, κ_i / γ_i]` for `bcwTrajectory`:
for `κ_i ≥ 0` and `γ_i > 0`, `x₀ ∈ ℬ` implies `bcwTrajectory x₀ t ∈ ℬ` for all `t ≥ 0`. -/
theorem bcwTrajectory_mem_invariantBox (hκ : ∀ i, 0 ≤ G.κ i) (hγ : ∀ i, 0 < G.γ i)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ G.invariantBox) {t : ℝ} (ht : 0 ≤ t) :
    G.bcwTrajectory x₀ t ∈ G.invariantBox := by
  intro i
  obtain ⟨h0, h1⟩ := hx₀ i
  exact integrating_factor_bounds (y := fun s ↦ G.bcwTrajectory x₀ s i)
    (f := fun s ↦ G.bcwReg i (G.bcwTrajectory x₀ s)) (hκ i) (hγ i)
    (fun s ↦ (G.bcwReg_pos i _).le) (fun s ↦ (G.bcwReg_lt_one i _).le)
    (fun s ↦ G.hasDerivAt_bcwTrajectory_coord x₀ s i)
    (by simpa [bcwTrajectory_zero] using h0) (by simpa [bcwTrajectory_zero] using h1) ht

/-- Positive invariance of `ℬ = ∏_i [0, κ_i / γ_i]` for `prodTrajectory`:
for `κ_i ≥ 0` and `γ_i > 0`, `x₀ ∈ ℬ` implies `prodTrajectory x₀ t ∈ ℬ` for all `t ≥ 0`. -/
theorem prodTrajectory_mem_invariantBox (hκ : ∀ i, 0 ≤ G.κ i) (hγ : ∀ i, 0 < G.γ i)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ G.invariantBox) {t : ℝ} (ht : 0 ≤ t) :
    G.prodTrajectory x₀ t ∈ G.invariantBox := by
  intro i
  obtain ⟨h0, h1⟩ := hx₀ i
  exact integrating_factor_bounds (y := fun s ↦ G.prodTrajectory x₀ s i)
    (f := fun s ↦ G.prodReg i (G.prodTrajectory x₀ s)) (hκ i) (hγ i)
    (fun s ↦ (G.prodReg_pos i _).le) (fun s ↦ G.prodReg_le_one i _)
    (fun s ↦ G.hasDerivAt_prodTrajectory_coord x₀ s i)
    (by simpa [prodTrajectory_zero] using h0) (by simpa [prodTrajectory_zero] using h1) ht

/-- Combined global well-posedness theorem for the bias-corrected weighted GRN ODE: smoothness,
uniform partial-derivative and Lipschitz bounds, global unique `C^∞([0, ∞); ℝ^n)` solutions, and
positive invariance of `∏_i [0, κ_i / γ_i]`. -/
theorem thm_well_posedness (hpos : G.HasPosParams) (hunit : G.IsUnitMagnitude) :
    ContDiff ℝ (⊤ : ℕ∞) G.bcwVecField ∧
      (∀ i l x, |(fderiv ℝ (fun y ↦ G.bcwVecField y i) x) (Pi.single l 1)| ≤
        G.κ i * (G.lam * |G.w i l| / 4) + (if i = l then G.γ i else 0)) ∧
      (∀ x y, ‖G.bcwVecField x - G.bcwVecField y‖ ≤ G.bcwLipschitzBound * ‖x - y‖) ∧
      (∀ x₀ : Fin n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (G.bcwTrajectory x₀) (Ici 0) ∧
        (∀ t, HasDerivAt (G.bcwTrajectory x₀) (G.bcwVecField (G.bcwTrajectory x₀ t)) t) ∧
        (∀ γ : ℝ → Fin n → ℝ, γ 0 = x₀ →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (G.bcwVecField (γ t)) (Ici 0) t) →
          ∀ t ≥ 0, γ t = G.bcwTrajectory x₀ t) ∧
        (x₀ ∈ G.invariantBox → ∀ t ≥ 0, G.bcwTrajectory x₀ t ∈ G.invariantBox)) := by
  have ⟨hlam, hκ, hγ, _⟩ := hpos
  refine ⟨G.contDiff_bcwVecField,
    fun i l x ↦ G.abs_fderiv_bcwVecField_single_le (hκ i).le hlam.le (hγ i).le x,
    G.norm_bcwVecField_sub_le hpos hunit, fun x₀ ↦ ⟨G.contDiffOn_Ici_bcwTrajectory x₀,
      G.hasDerivAt_bcwTrajectory x₀, fun _ h0 hγd _ ht ↦
        G.eq_bcwTrajectory_of_hasDerivWithinAt_Ici h0 hγd ht,
      fun hx₀ _ ht ↦ G.bcwTrajectory_mem_invariantBox (fun i ↦ (hκ i).le) hγ hx₀ ht⟩⟩

/-- Basal expression formula at `x = 0`: for `m_i ≥ 1` and `λ ≠ 0`,
`f_i^{wgt,bc}(0) = 1 / (1 + (2^{m_i} - 1) exp (λ ∑_j w_{ij} θ_{ij}))`. -/
theorem bcwReg_zero_eq {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) :
    G.bcwReg i 0 =
      1 / (1 + ((2 : ℝ) ^ G.inDegree i - 1) * Real.exp (G.lam * ∑ j, G.w i j * G.θ i j)) := by
  rw [G.bcwReg_eq_one_div hm hlam 0]
  have h0sum : G.weightedSum i 0 = -∑ j, G.w i j * G.θ i j := by
    rw [weightedSum_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [h0sum, show -G.lam * -∑ j, G.w i j * G.θ i j = G.lam * ∑ j, G.w i j * G.θ i j by ring]

/-- Strict basal escape: when `κ_i > 0`, `bcwVecField 0 i > 0` for every gene `i`, so `x = 0` is
never an equilibrium and initial zero expression strictly increases. -/
theorem bcwVecField_zero_pos (hκ : ∀ i, 0 < G.κ i) (i : Fin n) :
    0 < G.bcwVecField 0 i := by
  rw [bcwVecField_apply, Pi.zero_apply, mul_zero, sub_zero]
  exact mul_pos (hκ i) (G.bcwReg_pos i 0)

/-- Consequently, `x = 0` is never an equilibrium of `bcwVecField` when `n ≥ 1` and `κ_i > 0`. -/
theorem bcwVecField_zero_ne_zero [NeZero n] (hκ : ∀ i, 0 < G.κ i) :
    G.bcwVecField 0 ≠ 0 := by
  intro h
  have h0 : G.bcwVecField 0 ⟨0, NeZero.pos n⟩ = 0 := by simpa using congrFun h ⟨0, NeZero.pos n⟩
  linarith [G.bcwVecField_zero_pos hκ ⟨0, NeZero.pos n⟩]

end WellPosedness

end RegulatoryNetwork

end Papers.arxiv_2606_04709
