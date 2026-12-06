module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.ScrambledOverlap

import Papers.arxiv_2601_00266.MomentApprox
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Relative Unitary `t`-Designs and Scrambled Bipartite State-Moment Transfer

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. E l.2215): canonical
relative-error unitary `t`-designs in completely positive (Choi–Jamiołkowski) Loewner order, exact
satisfaction by the Haar measure and exact unitary `t`-designs, bipartite state-moment transfer
`(I_A ⊗ U_B)|ψ⟩`, and shared measurability/continuity lemmas for scrambled projected ensembles.

## Main declarations
* `choiBellVec`: unnormalized Choi–Bell reference vector `\sum_b |b, b⟩` on `dB × dB`.
* `IsRelativeUnitaryDesign`, `isRelativeUnitaryDesign_haarProb`,
  `isRelativeUnitaryDesign_of_isUnitaryDesign`: completely positive Loewner-order unitary designs.
* `isRelativeOperatorApprox_scrambledBipartiteState`: transfer of relative unitary design error to
  `ensembleMoment` of `(I_A ⊗ U_B)|ψ⟩`.
* `integrable_tensorPower_scrambledBipartiteState`, `aestronglyMeasurable_haar_id`,
  `continuous_unitary_entry`, `aestronglyMeasurable_unnormalizedProjectedMoment_entry`: shared
  integrability and measurability infrastructure.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): App. E l.2215.

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2601_00266

/-! ### 1. Relative-error unitary `t`-designs and bipartite state-moment transfer -/

section RelativeUnitaryDesign

/-- Unnormalized Choi–Bell reference vector `\sum_{b \in d_B} |b, b\rangle` on `dB × dB`. -/
def choiBellVec (dB : Type*) [DecidableEq dB] : dB × dB → ℂ :=
  fun p ↦ if p.1 = p.2 then 1 else 0

/-- Definitional expansion of `choiBellVec`. -/
theorem choiBellVec_def (dB : Type*) [DecidableEq dB] :
    choiBellVec dB = fun p ↦ if p.1 = p.2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `choiBellVec`. -/
@[simp, grind =] theorem choiBellVec_apply {dB : Type*} [DecidableEq dB] (p : dB × dB) :
    choiBellVec dB p = if p.1 = p.2 then 1 else 0 := by rfl

/-- Relative-error unitary `t`-design in completely positive (Choi–Jamiołkowski) Loewner order
(Brandão–Harrow–Horodecki 2016; `arXiv:2601.00266v3`, App. E l.2215). -/
def IsRelativeUnitaryDesign {Ω dB : Type*} [MeasurableSpace Ω] [Fintype dB] [DecidableEq dB]
    (μ : Measure Ω) (U : Ω → Matrix.unitaryGroup dB ℂ) (t : ℕ) (ε : ℝ) : Prop :=
  IsRelativeOperatorApprox
    (ensembleMoment μ (fun ω ↦ scrambledBipartiteState (U ω).1 (choiBellVec dB)) t)
    (ensembleMoment (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ))
      (fun V ↦ scrambledBipartiteState V.1 (choiBellVec dB)) t)
    ε

/-- Definitional equality for `IsRelativeUnitaryDesign`. -/
theorem isRelativeUnitaryDesign_def {Ω dB : Type*} [MeasurableSpace Ω] [Fintype dB]
    [DecidableEq dB] (μ : Measure Ω) (U : Ω → Matrix.unitaryGroup dB ℂ) (t : ℕ) (ε : ℝ) :
    IsRelativeUnitaryDesign μ U t ε =
      IsRelativeOperatorApprox
        (ensembleMoment μ (fun ω ↦ scrambledBipartiteState (U ω).1 (choiBellVec dB)) t)
        (ensembleMoment (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ))
          (fun V ↦ scrambledBipartiteState V.1 (choiBellVec dB)) t)
        ε := by rfl

/-- Equivalence characterization of `IsRelativeUnitaryDesign`. -/
theorem isRelativeUnitaryDesign_iff {Ω dB : Type*} [MeasurableSpace Ω] [Fintype dB]
    [DecidableEq dB] (μ : Measure Ω) (U : Ω → Matrix.unitaryGroup dB ℂ) (t : ℕ) (ε : ℝ) :
    IsRelativeUnitaryDesign μ U t ε ↔
      IsRelativeOperatorApprox
        (ensembleMoment μ (fun ω ↦ scrambledBipartiteState (U ω).1 (choiBellVec dB)) t)
        (ensembleMoment (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ))
          (fun V ↦ scrambledBipartiteState V.1 (choiBellVec dB)) t)
        ε := Iff.rfl

private lemma scrambledBipartiteState_choiBellVec_apply {dB : Type*} [Fintype dB] [DecidableEq dB]
    (V : Matrix dB dB ℂ) (p : dB × dB) :
    scrambledBipartiteState V (choiBellVec dB) p = V p.2 p.1 := by
  rcases p with ⟨b, z⟩
  simp [scrambledBipartiteState_apply, choiBellVec_apply]

private lemma norm_scrambledBipartiteState_le {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (V : Matrix.unitaryGroup dB ℂ) (ψ : dA × dB → ℂ)
    (p : dA × dB) :
    ‖scrambledBipartiteState V.1 ψ p‖ ≤ Real.sqrt (∑ q : dA × dB, ‖ψ q‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [← norm_sq_scrambledBipartiteState V ψ]
  exact Finset.single_le_sum (f := fun q ↦ ‖scrambledBipartiteState V.1 ψ q‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)

/-- Matrix entrywise continuity of unitary-group elements `V.1 z b`. -/
theorem continuous_unitary_entry {dB : Type*} [Fintype dB] [DecidableEq dB] (z b : dB) :
    Continuous (fun V : Matrix.unitaryGroup dB ℂ ↦ V.1 z b) :=
  (continuous_apply_apply z b).comp continuous_subtype_val

/-- Entrywise integrability of `(I_A ⊗ U(ω))|ψ⟩` tensor powers under any finite measure. -/
theorem integrable_tensorPower_scrambledBipartiteState {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) (ψ : dA × dB → ℂ) (t : ℕ)
    (P Q : Fin t → dA × dB) :
    Integrable (fun ω ↦
      (tensorPower t (pureStateProjector (scrambledBipartiteState (U ω).1 ψ))) P Q) μ := by
  set C : ℝ := (Real.sqrt (∑ q : dA × dB, ‖ψ q‖ ^ 2)) ^ (2 * t)
  have hentry_m (a : dA) (z : dB) :
      AEStronglyMeasurable (fun ω ↦ scrambledBipartiteState (U ω).1 ψ (a, z)) μ := by
    simp_rw [scrambledBipartiteState_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
      (((continuous_apply_apply z b).comp_aestronglyMeasurable hU).mul aestronglyMeasurable_const)
  have hmeas : AEStronglyMeasurable (fun ω ↦
      (tensorPower t (pureStateProjector (scrambledBipartiteState (U ω).1 ψ))) P Q) μ := by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦
      (hentry_m (P r).1 (P r).2).mul
        (continuous_star.comp_aestronglyMeasurable (hentry_m (Q r).1 (Q r).2))
  refine (integrable_const C).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [tensorPower_apply, norm_prod]
  have hr : ∀ r : Fin t, ‖pureStateProjector (scrambledBipartiteState (U ω).1 ψ) (P r) (Q r)‖ ≤
      (Real.sqrt (∑ q : dA × dB, ‖ψ q‖ ^ 2)) ^ 2 := fun r ↦ by
    rw [pureStateProjector_apply, norm_mul, norm_star, sq]
    exact mul_le_mul (norm_scrambledBipartiteState_le (U ω) ψ (P r))
      (norm_scrambledBipartiteState_le (U ω) ψ (Q r))
      (norm_nonneg _) (Real.sqrt_nonneg _)
  calc ∏ r : Fin t, ‖pureStateProjector (scrambledBipartiteState (U ω).1 ψ) (P r) (Q r)‖
      ≤ ∏ _r : Fin t, (Real.sqrt (∑ q : dA × dB, ‖ψ q‖ ^ 2)) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ hr r
    _ = C := by simp [C, pow_mul]

/-- The matrix coercion on `Matrix.unitaryGroup dB ℂ` is `AEStronglyMeasurable` for `haarProb`. -/
theorem aestronglyMeasurable_haar_id {dB : Type*} [Fintype dB] [DecidableEq dB] :
    AEStronglyMeasurable (fun V : Matrix.unitaryGroup dB ℂ ↦ V.1)
      (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) :=
  continuous_subtype_val.aestronglyMeasurable

/-- Entrywise `AEStronglyMeasurable` of `unnormalizedProjectedMoment` under `(I_A ⊗ U(ω))|ψ⟩`. -/
theorem aestronglyMeasurable_unnormalizedProjectedMoment_entry {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ)
    (I J : Fin k → dA) :
    AEStronglyMeasurable (fun ω ↦
      unnormalizedProjectedMoment q (scrambledBipartiteState (U ω).1 ψ) k I J) μ := by
  simp_rw [unnormalizedProjectedMoment_apply, tensorPower_apply, condBlockProjector_apply,
    scrambledBipartiteState_apply]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun z _ ↦
    aestronglyMeasurable_const.mul <| Finset.aestronglyMeasurable_fun_prod Finset.univ fun _ _ ↦
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        (((continuous_apply_apply z b).comp_aestronglyMeasurable hU).mul
          aestronglyMeasurable_const)).mul
        (continuous_star.comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
            (((continuous_apply_apply z b).comp_aestronglyMeasurable hU).mul
              aestronglyMeasurable_const)))

/-- The Haar probability measure on `Matrix.unitaryGroup dB ℂ` is an exact (`ε = 0`) relative
unitary `t`-design for every `t`. -/
theorem isRelativeUnitaryDesign_haarProb (dB : Type*) [Fintype dB] [DecidableEq dB] (t : ℕ) :
    IsRelativeUnitaryDesign (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) id t 0 := by
  rw [isRelativeUnitaryDesign_iff]
  exact isRelativeOperatorApprox_self
    (posSemidef_ensembleMoment
      (integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id
        (choiBellVec dB) t))
    le_rfl

private def matrixApplyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun M ↦ by
    change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j

/-- Any finite exact unitary `t`-design `S` (`Matrix.IsUnitaryDesign t S`) induces an exact
(`ε = 0`) relative unitary `t`-design under `Measure.uniformOfFinset`. -/
theorem isRelativeUnitaryDesign_of_isUnitaryDesign {dB : Type*} [Fintype dB] [DecidableEq dB]
    {t : ℕ} {S : Finset (Matrix dB dB ℂ)} (hS : Matrix.IsUnitaryDesign t S) :
    IsRelativeUnitaryDesign
      (Measure.uniformOfFinset (Finset.univ : Finset ↥S))
      (fun v : ↥S ↦ ⟨v.1, ((Matrix.isUnitaryDesign_def t S).mp hS).2.1 v.1 v.2⟩)
      t 0 := by
  obtain ⟨hSne, _, hStwirl⟩ := (Matrix.isUnitaryDesign_def t S).mp hS
  have : Nonempty ↥S := hSne.coe_sort
  rw [isRelativeUnitaryDesign_iff]
  have heq : ensembleMoment (Measure.uniformOfFinset (Finset.univ : Finset ↥S))
        (fun v : ↥S ↦ scrambledBipartiteState v.1 (choiBellVec dB)) t =
      ensembleMoment (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ))
        (fun V ↦ scrambledBipartiteState V.1 (choiBellVec dB)) t := by
    ext P Q
    let B₀ : Fin t → dB := fun r ↦ (P r).1
    let C₀ : Fin t → dB := fun r ↦ (Q r).1
    let I₀ : Fin t → dB := fun r ↦ (P r).2
    let J₀ : Fin t → dB := fun r ↦ (Q r).2
    let E : Matrix (Fin t → dB) (Fin t → dB) ℂ := Matrix.single B₀ C₀ 1
    have hpt (V : Matrix dB dB ℂ) :
        (tensorPower t (pureStateProjector (scrambledBipartiteState V (choiBellVec dB)))) P Q =
          (Matrix.piKronecker (fun _ : Fin t ↦ V) * E *
            (Matrix.piKronecker (fun _ : Fin t ↦ V))ᴴ) I₀ J₀ := by
      simp only [tensorPower_apply, pureStateProjector_apply,
        scrambledBipartiteState_choiBellVec_apply, Finset.prod_mul_distrib,
        Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.single_apply, ite_and]
      simp [Matrix.piKronecker_apply, B₀, C₀, I₀, J₀]
    have hLHS : ensembleMoment (Measure.uniformOfFinset (Finset.univ : Finset ↥S))
          (fun v : ↥S ↦ scrambledBipartiteState v.1 (choiBellVec dB)) t P Q =
        Matrix.empiricalTensorTwirl S t E I₀ J₀ := by
      rw [ensembleMoment_apply, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
        TauCeti.Probability.integral_uniformOn_univ, Fintype.card_coe]
      simp_rw [hpt]
      rw [Matrix.empiricalTensorTwirl_def, Matrix.smul_apply, Matrix.sum_apply,
        Finset.sum_coe_sort S (fun c ↦
          (Matrix.piKronecker (fun _ : Fin t ↦ c) * E *
            (Matrix.piKronecker (fun _ : Fin t ↦ c))ᴴ) I₀ J₀),
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul]
    have hRHS : ensembleMoment (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ))
          (fun V ↦ scrambledBipartiteState V.1 (choiBellVec dB)) t P Q =
        Matrix.haarTensorTwirl t E I₀ J₀ := by
      rw [ensembleMoment_apply]
      simp_rw [hpt]
      rw [Matrix.haarTensorTwirl_def]
      exact (matrixApplyCLM I₀ J₀).integral_comp_comm
        (Matrix.integrable_unitaryGroup_piKronecker_conj t E)
    rw [hLHS, hRHS, hStwirl E]
  rw [heq]
  exact isRelativeOperatorApprox_self
    (posSemidef_ensembleMoment
      (integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id
        (choiBellVec dB) t))
    le_rfl

private lemma pureStateProjector_mulVec {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    pureStateProjector (A.mulVec v) = A * pureStateProjector v * Aᴴ := by
  ext i j
  simp only [pureStateProjector_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma kroneckerPower_mul_kroneckerPower {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (t : ℕ) :
    A.kroneckerPower (Fin t) * B.kroneckerPower (Fin t) = (A * B).kroneckerPower (Fin t) := by
  ext I J
  simp only [Matrix.mul_apply, Matrix.kroneckerPower_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_mul_distrib).symm

private lemma conj_ensembleMoment {Ω d m : Type*} [MeasurableSpace Ω] [Fintype d]
    (μ : Measure Ω) {Ψ : Ω → d → ℂ} {t : ℕ} (L : Matrix m (Fin t → d) ℂ)
    (hint : ∀ P Q : Fin t → d,
      Integrable (fun ω ↦ (tensorPower t (pureStateProjector (Ψ ω))) P Q) μ) :
    L * ensembleMoment μ Ψ t * Lᴴ =
      Matrix.of fun I J : m ↦
        ∫ ω, (L * tensorPower t (pureStateProjector (Ψ ω)) * Lᴴ) I J ∂μ := by
  ext I J
  have hexp (X : Matrix (Fin t → d) (Fin t → d) ℂ) :
      (L * X * Lᴴ) I J = ∑ P : Fin t → d, ∑ Q : Fin t → d,
        L I P * X P Q * star (L J Q) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [Matrix.of_apply, hexp]
  rw [integral_finsetSum _ fun P _ ↦ integrable_finsetSum _ fun Q _ ↦
    ((hint P Q).const_mul (L I P)).mul_const (star (L J Q))]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [integral_finsetSum _ fun Q _ ↦ ((hint P Q).const_mul (L I P)).mul_const (star (L J Q))]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, ensembleMoment_apply]

/-- **Bipartite state-moment transfer (`arXiv:2601.00266v3`, App. E l.2215).** If `U` is a
relative-error unitary `t`-design on `dB` with error `ε`, then for any bipartite vector
`ψ : dA × dB → ℂ`, the `t`-th moment of `(I_A ⊗ U_B)|ψ⟩` approximates the Haar-scrambled `t`-th
moment within relative operator error `ε`. -/
theorem isRelativeOperatorApprox_scrambledBipartiteState {Ω dA dB : Type*}
    [MeasurableSpace Ω] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Matrix.unitaryGroup dB ℂ}
    (hU : AEStronglyMeasurable (fun ω ↦ (U ω).1) μ) {t : ℕ} {ε : ℝ}
    (hdes : IsRelativeUnitaryDesign μ U t ε) (ψ : dA × dB → ℂ) :
    IsRelativeOperatorApprox
      (ensembleMoment μ (fun ω ↦ scrambledBipartiteState (U ω).1 ψ) t)
      (ensembleMoment (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ))
        (fun V ↦ scrambledBipartiteState V.1 ψ) t)
      ε := by
  let L₁ : Matrix (dA × dB) (dB × dB) ℂ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then ψ (p.1, q.1) else 0
  let L : Matrix (Fin t → dA × dB) (Fin t → dB × dB) ℂ := L₁.kroneckerPower (Fin t)
  have hL₁_vec (V : Matrix dB dB ℂ) :
      L₁.mulVec (scrambledBipartiteState V (choiBellVec dB)) = scrambledBipartiteState V ψ := by
    ext ⟨a, z⟩
    simp only [L₁, Matrix.mulVec, dotProduct, Matrix.of_apply,
      scrambledBipartiteState_choiBellVec_apply, scrambledBipartiteState_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single z (fun z' _ hz' ↦ by simp [Ne.symm hz'])
      (fun hz ↦ (hz (Finset.mem_univ z)).elim)]
    simp [mul_comm]
  have hLH : Lᴴ = L₁ᴴ.kroneckerPower (Fin t) := by
    ext P Q; simp [L, Matrix.conjTranspose_apply, Matrix.kroneckerPower_apply]
  have hkrB (X : Matrix (dB × dB) (dB × dB) ℂ) : tensorPower t X = X.kroneckerPower (Fin t) := by
    ext; simp [tensorPower_apply]
  have hkrA (X : Matrix (dA × dB) (dA × dB) ℂ) : tensorPower t X = X.kroneckerPower (Fin t) := by
    ext; simp [tensorPower_apply]
  have hL_pt (V : Matrix dB dB ℂ) :
      L * tensorPower t (pureStateProjector (scrambledBipartiteState V (choiBellVec dB))) * Lᴴ =
        tensorPower t (pureStateProjector (scrambledBipartiteState V ψ)) := by
    rw [← hL₁_vec V, pureStateProjector_mulVec, hkrA, hkrB, hLH,
      kroneckerPower_mul_kroneckerPower, kroneckerPower_mul_kroneckerPower]
  have hμ := conj_ensembleMoment μ L
    (integrable_tensorPower_scrambledBipartiteState hU (choiBellVec dB) t)
  have hH := conj_ensembleMoment (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) L
    (integrable_tensorPower_scrambledBipartiteState aestronglyMeasurable_haar_id
      (choiBellVec dB) t)
  simp_rw [hL_pt] at hμ hH
  rw [← ensembleMoment_def] at hμ hH
  rw [← hμ, ← hH]
  exact hdes.conj L

end RelativeUnitaryDesign

end Papers.arxiv_2601_00266
