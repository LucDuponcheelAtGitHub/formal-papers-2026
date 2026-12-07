module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.CommonBlockMoments
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Multi-Feature Common Block Model: Risk Decomposition, Proposition D.1, and Stability Threshold

Rare-subgroup excess risk decomposition, deterministic risk equivalence, signal-spreading and sign
invariance, `m = 1` equivalence with `momentPair`/`rareSubgroupRisk`, Proposition D.1
(`prop_increasing_common_dim`), and the `2 × 2` homogeneous stability determinant and threshold
`α_stab` (`commonBlockStabRate`) for Appendix D (`sec:common-block-details`) of
`arXiv:2610.16845v1` under standard Lean axioms.

## Source correspondence

* `sec:common-block-details` (`main.tex` lines 1611–1718) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 1. Conditional Rare-Subgroup Risk Decomposition & `m = 1` Equivalence -/

section StochasticCommonBlock

private lemma measurableSet_block_JTest_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) :
    MeasurableSet {ω | JTest ω = 1} :=
  h.measurable_JTest (measurableSet_singleton 1)

private lemma measure_block_JTest_eq_one_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq) :
    P {ω | JTest ω = 1} ≠ 0 := by
  have hs : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hm := h.hasLaw_JTest.measure_eq hs
  change P {ω | JTest ω = 1} =
    bernoulliMeasure (1 : ℝ) 0 ⟨q, h.hq_pos.le, by linarith [h.hq_lt]⟩ {x | x = 1} at hm
  rw [hm, show ({x : ℝ | x = 1} : Set ℝ) = {1} from by ext x; simp,
    bernoulliMeasure_apply_of_mem_of_notMem _ hs (by simp) (by simp), ne_eq,
    ENNReal.coe_eq_zero]
  intro h0
  exact h.hq_pos.ne' (congrArg ((↑) : NNReal → ℝ) h0)

private lemma integral_block_cond_JTest_test_mul_train {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    {F : (Fin m → ℝ) × ℝ → ℝ} (hF : Measurable F)
    {G : Ω → ℝ} (hGm : Measurable[MeasurableSpace.comap
      (fun ω r ↦ (I r ω, J r ω, ε r ω)) inferInstance] G) (hG : Integrable G P) :
    ∫ ω, F (ITest ω, JTest ω) * G ω ∂(P[|{ω | JTest ω = 1}]) =
      (∫ ω, F (ITest ω, JTest ω) ∂(P[|{ω | JTest ω = 1}])) * (∫ ω, G ω ∂P) := by
  let s : Set Ω := {ω | JTest ω = 1}
  have hs : MeasurableSet s := measurableSet_block_JTest_eq_one h
  let f1 : Ω → ℝ := s.indicator (fun ω ↦ F (ITest ω, JTest ω))
  have hf1_comap : Measurable[MeasurableSpace.comap
      (fun ω ↦ (ITest ω, JTest ω)) inferInstance] f1 := by
    have hpre : s = (fun ω ↦ (ITest ω, JTest ω)) ⁻¹' {p : (Fin m → ℝ) × ℝ | p.2 = 1} := by
      ext ω; simp [s]
    have hs' : MeasurableSet[MeasurableSpace.comap
        (fun ω ↦ (ITest ω, JTest ω)) inferInstance] s := by
      rw [hpre]
      exact measurableSet_preimage (Measurable.of_comap_le le_rfl)
        (measurable_snd (measurableSet_singleton 1))
    exact (hF.comp (Measurable.of_comap_le le_rfl)).indicator hs'
  have hind : IndepFun f1 G P := by
    rw [IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le
      ((IndepFun_iff_Indep _ _ _).mp h.indep_test_train) hf1_comap.comap_le hGm.comap_le
  have hprod_eq : f1 * G = s.indicator (fun ω ↦ F (ITest ω, JTest ω) * G ω) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [f1, hω]
  have hint_prod : ∫ ω, f1 ω * G ω ∂P = (∫ ω, f1 ω ∂P) * (∫ ω, G ω ∂P) :=
    hind.integral_fun_mul_eq_mul_integral
      ((hF.comp (h.measurable_ITest.prodMk h.measurable_JTest)).indicator hs).aestronglyMeasurable
      hG.aestronglyMeasurable
  have hcond_eq : ∀ g : Ω → ℝ, ∫ ω, g ω ∂(P[|s]) = (P.real s)⁻¹ * ∫ ω, s.indicator g ω ∂P :=
    fun g ↦ by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
        smul_eq_mul, integral_indicator hs]
  rw [hcond_eq (fun ω ↦ F (ITest ω, JTest ω) * G ω), hcond_eq (fun ω ↦ F (ITest ω, JTest ω)),
    ← hprod_eq]
  change (P.real s)⁻¹ * ∫ ω, f1 ω * G ω ∂P = _
  rw [hint_prod]; ring

private lemma integral_cond_JTest_ITest_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (ITest ω) ∂(P[|{ω | JTest ω = 1}]) = ∫ ω, φ (ITest ω) ∂P := by
  let Z : Fin m ⊕ Unit → Ω → ℝ := Sum.elim (fun j ω ↦ ITest ω j) (fun _ : Unit ↦ JTest)
  have hmZ : ∀ x, Measurable (Z x) := fun x ↦ by
    cases x with
    | inl j => exact (measurable_pi_apply j).comp h.measurable_ITest
    | inr _ => exact h.measurable_JTest
  have hdisj : Disjoint (Set.range (Sum.inl : Fin m → Fin m ⊕ Unit)) {Sum.inr ()} := by
    rw [Set.disjoint_singleton_right]; rintro ⟨j, hj⟩; cases hj
  have hind_sig := TauCeti.Probability.indep_blockSigma_of_disjoint h.indep_test hmZ hdisj
  have hmIT_sig : Measurable[TauCeti.Probability.blockSigma Z
      (Set.range (Sum.inl : Fin m → Fin m ⊕ Unit))] ITest := by
    let _ : MeasurableSpace Ω :=
      TauCeti.Probability.blockSigma Z (Set.range (Sum.inl : Fin m → Fin m ⊕ Unit))
    exact measurable_pi_iff.mpr fun j ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_range_self j)
  have hmJT_sig : Measurable[TauCeti.Probability.blockSigma Z {Sum.inr ()}] JTest :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton _)
  have hind_all : IndepFun ITest JTest P := by
    rw [IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le hind_sig hmIT_sig.comap_le hmJT_sig.comap_le
  have hhas : HasLaw ITest (P.map ITest) (P[|{ω | JTest ω = 1}]) :=
    { aemeasurable := h.measurable_ITest.aemeasurable
      map_eq := by
        ext s hs
        have hsJ := measurableSet_block_JTest_eq_one h
        rw [Measure.map_apply h.measurable_ITest hs, cond_apply hsJ]
        have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_all.symm)
          {1} s (measurableSet_singleton 1) hs
        have hinter : {ω | JTest ω = 1} ∩ ITest ⁻¹' s = JTest ⁻¹' {1} ∩ ITest ⁻¹' s := rfl
        have hne0 : P (JTest ⁻¹' {1}) ≠ 0 := measure_block_JTest_eq_one_ne_zero h
        rw [hinter, hind, ← mul_assoc]
        change (P (JTest ⁻¹' {1}))⁻¹ * P (JTest ⁻¹' {1}) * P (ITest ⁻¹' s) = _
        rw [ENNReal.inv_mul_cancel hne0 (measure_ne_top P _), one_mul,
          Measure.map_apply h.measurable_ITest hs] }
  have h1 := hhas.integral_comp hφ.aestronglyMeasurable
  have h2 : HasLaw ITest (P.map ITest) P := ⟨h.measurable_ITest.aemeasurable, rfl⟩
  simpa [Function.comp_def] using h1.trans (h2.integral_comp hφ.aestronglyMeasurable).symm

private lemma measurable_train_delta {Ω : Type*} {m : ℕ}
    (A : FeatureScaling) (α q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) (r : Fin m ⊕ Unit) :
    Measurable[MeasurableSpace.comap (fun ω n ↦ (I n ω, J n ω, ε n ω)) inferInstance]
      (fun ω ↦ match r with
        | Sum.inl j => (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j -
            βStarCommon j
        | Sum.inr _ =>
            (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) := by
  let _ : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω n ↦ (I n ω, J n ω, ε n ω)) inferInstance
  have hm := measurable_trainSigma_commonBlockIterate A α q I J ε βStarCommon βStarRare k
  cases r with
  | inl j => exact ((measurable_pi_apply j).comp (measurable_fst.comp hm)).sub_const _
  | inr _ => exact (measurable_snd.comp hm).sub_const _

private lemma measurable_comap_mul {Ω : Type*} (mΩ : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : @Measurable Ω ℝ mΩ _ f) (hg : @Measurable Ω ℝ mΩ _ g) :
    @Measurable Ω ℝ mΩ _ (fun ω ↦ f ω * g ω) := by
  let _ : MeasurableSpace Ω := mΩ; exact hf.mul hg

/-- Exact coordinatewise decomposition of `commonBlockRareRisk` (`main.tex:1611-1614`):
`R_{R,k} = (1/8) ∑_{j=1}^m E[(β_{j,k} - β*_j)²] + ((1 - q)²/2) E[(β_{R,k} - β*_R)²]`. -/
theorem commonBlockRareRisk_eq_coord_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k =
      ((1 / 4 : ℝ) * ∑ j : Fin m,
          ∫ ω, ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j -
            βStarCommon j) ^ 2 ∂P +
        rareWeight q * ∫ ω,
          ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) ^ 2 ∂P) /
        2 := by
  have hprobCond : IsProbabilityMeasure (P[|{ω | JTest ω = 1}]) :=
    cond_isProbabilityMeasure (measure_block_JTest_eq_one_ne_zero h)
  have hJ1 : ∀ᵐ ω ∂(P[|{ω | JTest ω = 1}]), JTest ω = 1 :=
    ae_cond_mem (measurableSet_block_JTest_eq_one h)
  let δT : Fin m ⊕ Unit → Ω → ℝ := fun r ω ↦ match r with
    | Sum.inl j => (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j - βStarCommon j
    | Sum.inr _ => (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare
  have hδ_L2 : ∀ r, MemLp (δT r) 2 P := fun r ↦ by
    cases r with
    | inl j => exact (memLp_commonBlockIterate_sub h A α βStarCommon βStarRare k).1 j
    | inr _ => exact (memLp_commonBlockIterate_sub h A α βStarCommon βStarRare k).2
  have hmδ : ∀ r, Measurable[MeasurableSpace.comap
      (fun ω n ↦ (I n ω, J n ω, ε n ω)) inferInstance] (δT r) :=
    measurable_train_delta A α q I J ε βStarCommon βStarRare k
  let xTestFn : Fin m ⊕ Unit → (Fin m → ℝ) × ℝ → ℝ := fun r p ↦ match r with
    | Sum.inl j => p.1 j - 1 / 2 | Sum.inr _ => p.2 - q
  have hxTestFn_m : ∀ r, Measurable (xTestFn r) := fun r ↦ by
    cases r with
    | inl j => exact ((measurable_pi_apply j).comp measurable_fst).sub_const _
    | inr _ => exact measurable_snd.sub_const _
  have hxTest_bnd : ∀ r, ∀ᵐ ω ∂P, ‖xTestFn r (ITest ω, JTest ω)‖ ≤ 1 := fun r ↦ by
    cases r with
    | inl j =>
        filter_upwards [ae_zero_or_one_of_hasLaw_bern (h.hasLaw_ITest j)] with ω hω
        simp only [xTestFn, Real.norm_eq_abs]; rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
    | inr _ =>
        filter_upwards [ae_zero_or_one_of_hasLaw_bern h.hasLaw_JTest] with ω hω
        simp only [xTestFn, Real.norm_eq_abs]
        rcases hω with h1 | h1 <;> rw [h1, abs_le] <;> constructor <;>
          linarith [h.hq_pos, h.hq_lt]
  have hprod_int : ∀ r s : Fin m ⊕ Unit,
      Integrable (fun ω ↦ (xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)) *
        (δT r ω * δT s ω)) (P[|{ω | JTest ω = 1}]) := fun r s ↦ by
    have hb : ∀ᵐ ω ∂P, ‖xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)‖ ≤ 1 := by
      filter_upwards [hxTest_bnd r, hxTest_bnd s] with ω hr hs
      rw [norm_mul]; exact (mul_le_mul hr hs (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hFi : Integrable (fun ω ↦ (xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)) *
        (δT r ω * δT s ω)) P :=
      ((hδ_L2 r).integrable_mul (hδ_L2 s)).bdd_mul
        (((hxTestFn_m r).mul (hxTestFn_m s)).comp
          (h.measurable_ITest.prodMk h.measurable_JTest)).aestronglyMeasurable hb
    rw [ProbabilityTheory.cond]
    exact hFi.restrict.smul_measure
      (ENNReal.inv_ne_top.mpr (measure_block_JTest_eq_one_ne_zero h))
  have hprod_eq : ∀ r s : Fin m ⊕ Unit,
      ∫ ω, (xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)) *
          (δT r ω * δT s ω) ∂(P[|{ω | JTest ω = 1}]) =
        (∫ ω, xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)
            ∂(P[|{ω | JTest ω = 1}])) *
          (∫ ω, δT r ω * δT s ω ∂P) := fun r s ↦
    integral_block_cond_JTest_test_mul_train h ((hxTestFn_m r).mul (hxTestFn_m s))
      (measurable_comap_mul _ (hmδ r) (hmδ s)) ((hδ_L2 r).integrable_mul (hδ_L2 s))
  have hxTest_cond : ∀ r s : Fin m ⊕ Unit,
      ∫ ω, xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)
          ∂(P[|{ω | JTest ω = 1}]) =
        match r, s with
        | Sum.inl j, Sum.inl l => if j = l then 1 / 4 else 0
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr _, Sum.inr _ => rareWeight q := by
    intro r s
    have hI0 : ∀ j : Fin m, ∫ ω, ITest ω j - 1 / 2 ∂P = 0 := fun j ↦ by
      change ∫ ω, (fun x : ℝ ↦ x - 1 / 2) (ITest ω j) ∂P = 0
      rw [integral_comp_bern (h.hasLaw_ITest j) (fun x : ℝ ↦ x - 1 / 2) (by fun_prop)]
      norm_num
    rcases r with j | ⟨⟩ <;> rcases s with l | ⟨⟩
    · have h1 := integral_cond_JTest_ITest_fn h (φ := fun z ↦ (z j - 1 / 2) * (z l - 1 / 2))
        (((measurable_pi_apply j).sub_const _).mul ((measurable_pi_apply l).sub_const _))
      change ∫ ω, (ITest ω j - 1 / 2) * (ITest ω l - 1 / 2) ∂(P[|{ω | JTest ω = 1}]) = _
      rw [h1]
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte]
        change ∫ ω, (fun x : ℝ ↦ (x - 1 / 2) * (x - 1 / 2)) (ITest ω j) ∂P = 1 / 4
        rw [integral_comp_bern (h.hasLaw_ITest j) (fun x : ℝ ↦ (x - 1 / 2) * (x - 1 / 2))
          (by fun_prop)]
        norm_num
      · simp only [hjl, ↓reduceIte]
        have hne : (Sum.inl j : Fin m ⊕ Unit) ≠ Sum.inl l := fun h0 ↦ hjl (Sum.inl.inj h0)
        have hind : IndepFun (fun ω ↦ ITest ω j - 1 / 2) (fun ω ↦ ITest ω l - 1 / 2) P :=
          (h.indep_test.indepFun hne).comp
            (by fun_prop : Measurable fun x : ℝ ↦ x - 1 / 2)
            (by fun_prop : Measurable fun x : ℝ ↦ x - 1 / 2)
        rw [hind.integral_fun_mul_eq_mul_integral
          (((measurable_pi_apply j).comp h.measurable_ITest).sub_const _).aestronglyMeasurable
          (((measurable_pi_apply l).comp h.measurable_ITest).sub_const _).aestronglyMeasurable]
        change (∫ ω, ITest ω j - 1 / 2 ∂P) * (∫ ω, ITest ω l - 1 / 2 ∂P) = 0
        rw [hI0 j, zero_mul]
    · have hae : (fun ω ↦ xTestFn (Sum.inl j) (ITest ω, JTest ω) *
          xTestFn (Sum.inr ()) (ITest ω, JTest ω)) =ᵐ[P[|{ω | JTest ω = 1}]]
          fun ω ↦ (1 - q) * (ITest ω j - 1 / 2) := by
        filter_upwards [hJ1] with ω hω; simp [xTestFn, hω]; ring
      rw [integral_congr_ae hae, integral_const_mul,
        integral_cond_JTest_ITest_fn h ((measurable_pi_apply j).sub_const _), hI0 j, mul_zero]
    · have hae : (fun ω ↦ xTestFn (Sum.inr ()) (ITest ω, JTest ω) *
          xTestFn (Sum.inl l) (ITest ω, JTest ω)) =ᵐ[P[|{ω | JTest ω = 1}]]
          fun ω ↦ (1 - q) * (ITest ω l - 1 / 2) := by
        filter_upwards [hJ1] with ω hω; simp [xTestFn, hω]
      rw [integral_congr_ae hae, integral_const_mul,
        integral_cond_JTest_ITest_fn h ((measurable_pi_apply l).sub_const _), hI0 l, mul_zero]
    · have hae : (fun ω ↦ xTestFn (Sum.inr ()) (ITest ω, JTest ω) *
          xTestFn (Sum.inr ()) (ITest ω, JTest ω)) =ᵐ[P[|{ω | JTest ω = 1}]]
          fun _ ↦ rareWeight q := by
        filter_upwards [hJ1] with ω hω; simp [xTestFn, hω, rareWeight_def, sq]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hcongr : (fun ω ↦ ((∑ j : Fin m, (ITest ω j - 1 / 2) *
      ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j - βStarCommon j)) +
      (JTest ω - q) *
        ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare)) ^ 2) =
      fun ω ↦ ∑ r : Fin m ⊕ Unit, ∑ s : Fin m ⊕ Unit,
        (xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)) * (δT r ω * δT s ω) := by
    ext ω
    have hsum : (∑ j : Fin m, (ITest ω j - 1 / 2) *
        ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j - βStarCommon j)) +
        (JTest ω - q) *
          ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare) =
        ∑ r : Fin m ⊕ Unit, xTestFn r (ITest ω, JTest ω) * δT r ω := by
      simp [Fintype.sum_sum_type, xTestFn, δT]
    rw [hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [commonBlockRareRisk_def, hcongr,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hprod_int r s]
  have hsum_eval : ∑ r : Fin m ⊕ Unit, ∫ ω, ∑ s : Fin m ⊕ Unit,
      (xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)) * (δT r ω * δT s ω)
        ∂(P[|{ω | JTest ω = 1}]) =
      (1 / 4 : ℝ) * (∑ j : Fin m, ∫ ω, δT (Sum.inl j) ω ^ 2 ∂P) +
        rareWeight q * ∫ ω, δT (Sum.inr ()) ω ^ 2 ∂P := by
    have hrow : ∀ r : Fin m ⊕ Unit, ∫ ω, ∑ s : Fin m ⊕ Unit,
        (xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)) * (δT r ω * δT s ω)
          ∂(P[|{ω | JTest ω = 1}]) =
        ∑ s : Fin m ⊕ Unit, (∫ ω, xTestFn r (ITest ω, JTest ω) * xTestFn s (ITest ω, JTest ω)
          ∂(P[|{ω | JTest ω = 1}])) * (∫ ω, δT r ω * δT s ω ∂P) := fun r ↦ by
      rw [integral_finsetSum _ fun s _ ↦ hprod_int r s]
      exact Finset.sum_congr rfl fun s _ ↦ hprod_eq r s
    simp_rw [hrow, hxTest_cond, Fintype.sum_sum_type, Fintype.sum_unique]
    have hdiag : ∀ j : Fin m, (∑ l : Fin m, (if j = l then (1 / 4 : ℝ) else 0) *
        ∫ ω, δT (Sum.inl j) ω * δT (Sum.inl l) ω ∂P) =
        (1 / 4 : ℝ) * ∫ ω, δT (Sum.inl j) ω ^ 2 ∂P := fun j ↦ by
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro l _ hjl; simp [hjl.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hdiag, zero_mul, add_zero, Finset.sum_const_zero, zero_add, ← Finset.mul_sum, sq]
  rw [hsum_eval]; ring

/-- Exact deterministic risk equivalence for the `m`-common-feature model. -/
theorem commonBlockRareRisk_eq_deterministic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) (k : ℕ) :
    commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k =
      commonBlockDeterministicRisk m A q σSq (∑ j : Fin m, βStarCommon j ^ 2)
        (βStarRare ^ 2) α k := by
  rw [commonBlockRareRisk_eq_coord_moments h, commonBlockDeterministicRisk_def]
  have hm := commonBlockMoment_eq h A α βStarCommon βStarRare k
  have hm1 := congrArg Prod.fst hm
  have hm2 := congrArg Prod.snd hm
  dsimp at hm1 hm2; rw [hm1, hm2]

/-- Signal-spreading and sign invariance (`main.tex:1616-1619`): `commonBlockRareRisk` depends on
`(βStarCommon, βStarRare)` only through `s = ∑ j, βStarCommon j ^ 2` and `r = βStarRare ^ 2`. -/
theorem commonBlockRareRisk_signal_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) {βC₁ βC₂ : Fin m → ℝ} {βR₁ βR₂ : ℝ}
    (hs : ∑ j : Fin m, βC₁ j ^ 2 = ∑ j : Fin m, βC₂ j ^ 2) (hr : βR₁ ^ 2 = βR₂ ^ 2) (k : ℕ) :
    commonBlockRareRisk P A α q I J ε ITest JTest βC₁ βR₁ k =
      commonBlockRareRisk P A α q I J ε ITest JTest βC₂ βR₂ k := by
  simp only [commonBlockRareRisk_eq_deterministic h, hs, hr]

/-- Coordinatewise sign invariance for `commonBlockRareRisk`
(`β*_j ↦ ± β*_j`, `β*_R ↦ ± β*_R`). -/
theorem commonBlockRareRisk_sign_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) {βC₁ βC₂ : Fin m → ℝ} {βR₁ βR₂ : ℝ}
    (hC : ∀ j : Fin m, βC₁ j ^ 2 = βC₂ j ^ 2) (hr : βR₁ ^ 2 = βR₂ ^ 2) (k : ℕ) :
    commonBlockRareRisk P A α q I J ε ITest JTest βC₁ βR₁ k =
      commonBlockRareRisk P A α q I J ε ITest JTest βC₂ βR₂ k :=
  commonBlockRareRisk_signal_invariant h A α
    (Finset.sum_congr rfl fun j _ ↦ hC j) hr k

theorem commonBlockOracleRisk_signal_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) {βC₁ βC₂ : Fin m → ℝ} {βR₁ βR₂ : ℝ}
    (hs : ∑ j : Fin m, βC₁ j ^ 2 = ∑ j : Fin m, βC₂ j ^ 2) (hr : βR₁ ^ 2 = βR₂ ^ 2) (M : ℕ) :
    commonBlockOracleRisk P A q I J ε ITest JTest βC₁ βR₁ M =
      commonBlockOracleRisk P A q I J ε ITest JTest βC₂ βR₂ M := by
  simp only [commonBlockOracleRisk_def, commonBlockRareRisk_eq_deterministic h, hs, hr]

theorem commonBlockStableOracleRisk_signal_invariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {I : ℕ → Ω → Fin m → ℝ}
    {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin m → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P m I J ε ITest JTest q σSq)
    (A : FeatureScaling) {βC₁ βC₂ : Fin m → ℝ} {βR₁ βR₂ : ℝ}
    (hs : ∑ j : Fin m, βC₁ j ^ 2 = ∑ j : Fin m, βC₂ j ^ 2) (hr : βR₁ ^ 2 = βR₂ ^ 2) (M : ℕ) :
    commonBlockStableOracleRisk P A q I J ε ITest JTest βC₁ βR₁ M =
      commonBlockStableOracleRisk P A q I J ε ITest JTest βC₂ βR₂ M := by
  simp only [commonBlockStableOracleRisk_def, commonBlockRareRisk_eq_deterministic h, hs, hr]

/-- At `m = 1`, `IsCommonBlockSGD` yields `IsFreshBinarySGD` on the single common feature. -/
theorem isFreshBinarySGD_of_isCommonBlockSGD_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : ℕ → Ω → Fin 1 → ℝ} {J ε : ℕ → Ω → ℝ} {ITest : Ω → Fin 1 → ℝ} {JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsCommonBlockSGD P 1 I J ε ITest JTest q σSq) :
    IsFreshBinarySGD P (fun k ω ↦ I k ω 0) J ε (fun ω ↦ ITest ω 0) JTest q σSq := by
  have hsigma : ∀ k, MeasurableSpace.comap
      (centeredFeature q (fun k ω ↦ I k ω 0) J k) inferInstance =
      MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance := fun k ↦ by
    let φ : (Fin 1 → ℝ) × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1 0, p.2]
    let ψ : (Fin 2 → ℝ) → (Fin 1 → ℝ) × ℝ := fun v ↦ (fun _ ↦ v 0, v 1)
    have hφ : Measurable φ := by
      rw [measurable_pi_iff]; intro i; fin_cases i <;> dsimp [φ] <;> fun_prop
    have hψ : Measurable ψ :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply 0)).prodMk (measurable_pi_apply 1)
    have hc1 : centeredFeature q (fun k ω ↦ I k ω 0) J k =
        φ ∘ centeredBlockFeature q I J k := by
      ext ω i; fin_cases i <;>
        simp [φ, centeredFeature_zero, centeredFeature_one, centeredBlockFeature_fst,
          centeredBlockFeature_snd, centeredCommonFeature_apply]
    have hc2 : centeredBlockFeature q I J k =
        ψ ∘ centeredFeature q (fun k ω ↦ I k ω 0) J k := by
      ext ω : 1; simp only [Function.comp_def, centeredBlockFeature_def, ψ]
      refine Prod.ext (funext fun j ↦ ?_) (by simp [centeredFeature_one])
      rw [Fin.eq_zero j]; simp [centeredCommonFeature_apply, centeredFeature_zero]
    exact le_antisymm (by rw [hc1]; exact (hφ.comp (Measurable.of_comap_le le_rfl)).comap_le)
      (by rw [hc2]; exact (hψ.comp (Measurable.of_comap_le le_rfl)).comap_le)
  let fTest : (Fin 1 → ℝ) × ℝ → ℝ × ℝ := fun p ↦ (p.1 0, p.2)
  let fTrain : (ℕ → (Fin 1 → ℝ) × ℝ × ℝ) → (ℕ → ℝ × ℝ × ℝ) :=
    fun s k ↦ ((s k).1 0, (s k).2)
  have hfTest : Measurable fTest :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hfTrain : Measurable fTrain := measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_pi_apply k))).prodMk
      (measurable_snd.comp (measurable_pi_apply k))
  refine
    { hq_pos := h.hq_pos, hq_lt := h.hq_lt, hσSq_nonneg := h.hσSq_nonneg
      measurable_I := fun k ↦ (measurable_pi_apply 0).comp (h.measurable_I k)
      measurable_J := h.measurable_J, measurable_ε := h.measurable_ε
      measurable_ITest := (measurable_pi_apply 0).comp h.measurable_ITest
      measurable_JTest := h.measurable_JTest
      hasLaw_I := fun k ↦ h.hasLaw_I k 0, hasLaw_J := h.hasLaw_J
      indep_IJ := fun k ↦ (h.indep_IJ k).indepFun (by simp :
        (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Unit) ≠ Sum.inr ())
      memLp_ε := h.memLp_ε
      condExp_ε := fun k ↦ by rw [hsigma k]; exact h.condExp_ε k
      condExp_ε_sq := fun k ↦ by rw [hsigma k]; exact h.condExp_ε_sq k
      indep_obs := h.indep_obs.comp (fun _ z ↦ (z.1 0, z.2.1, z.2.2))
        (fun _ ↦ ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
      hasLaw_ITest := h.hasLaw_ITest 0, hasLaw_JTest := h.hasLaw_JTest
      indep_test := (h.indep_test).indepFun (by simp :
        (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Unit) ≠ Sum.inr ())
      indep_test_train := h.indep_test_train.comp hfTest hfTrain }

/-- Pathwise iterate equivalence at `m = 1` with `rareStepIterate`. -/
theorem commonBlockIterate_one_eq_rareStepIterate {Ω : Type*} (A : FeatureScaling) (α q : ℝ)
    (I : ℕ → Ω → Fin 1 → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin 1 → ℝ) (βStarRare : ℝ)
    (k : ℕ) (ω : Ω) :
    (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 0 =
        rareStepIterate A α q (fun k ω ↦ I k ω 0) J ε ![βStarCommon 0, βStarRare] k ω 0 ∧
      (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 =
        rareStepIterate A α q (fun k ω ↦ I k ω 0) J ε ![βStarCommon 0, βStarRare] k ω 1 := by
  have hd0 : 4 * commonStep q α A = rareStepDiag q α A 0 := by cases A <;> simp <;> ring
  have hd1 : α = rareStepDiag q α A 1 := by cases A <;> simp
  induction k with
  | zero => simp [commonBlockIterate_zero, rareStepIterate_zero]
  | succ k ih =>
      have hresp : commonBlockResponse q I J ε βStarCommon βStarRare k ω =
          response q (fun k ω ↦ I k ω 0) J ε ![βStarCommon 0, βStarRare] k ω := by
        simp [commonBlockResponse_def, response_def, centeredCommonFeature_apply,
          centeredFeature_zero, centeredFeature_one]
      constructor
      · rw [commonBlockIterate_succ_fst, rareStepIterate_def, diagStepIterate_succ,
          Fin.sum_univ_one, hresp, ← hd0]
        simp only [centeredCommonFeature_apply, centeredFeature_zero, centeredFeature_one]
        rw [← rareStepIterate_def, ih.1, ih.2]
      · rw [commonBlockIterate_succ_snd, rareStepIterate_def, diagStepIterate_succ,
          Fin.sum_univ_one, hresp, ← hd1]
        simp only [centeredCommonFeature_apply, centeredFeature_zero, centeredFeature_one]
        rw [← rareStepIterate_def, ih.1, ih.2]

/-- At `m = 1`, `commonBlockMomentPair` recovers `(C_k / 4, H_k)` from `momentPair`
(`main.tex:1619-1620`). -/
lemma commonBlockMomentPair_one_eq_momentPair (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) :
    commonBlockMomentPair 1 A q σSq s r α k =
      ((momentPair A q σSq s r α k).1 / 4, (momentPair A q σSq s r α k).2) := by
  rw [commonBlockMomentPair_one_eq, rescaledMomentPair_eq_momentPair]

/-- At `m = 1`, `commonBlockRareRisk`, `commonBlockOracleRisk`, and `commonBlockStableOracleRisk`
agree with `rareSubgroupRisk`, `oracleRareRisk`, and `stableOracleRareRisk`. -/
theorem commonBlockRareRisk_one_eq_rareSubgroupRisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {I : ℕ → Ω → Fin 1 → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin 1 → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P 1 I J ε ITest JTest q σSq)
    (A : FeatureScaling) (α : ℝ) (βStarCommon : Fin 1 → ℝ) (βStarRare : ℝ) (k : ℕ) :
    commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k =
      rareSubgroupRisk P A α q (fun k ω ↦ I k ω 0) J ε (fun ω ↦ ITest ω 0) JTest
        ![βStarCommon 0, βStarRare] k := by
  rw [commonBlockRareRisk_eq_deterministic h, commonBlockDeterministicRisk_one_eq,
    rareSubgroupRisk_eq_deterministicRareRisk (isFreshBinarySGD_of_isCommonBlockSGD_one h)]
  simp

theorem commonBlockOracleRisk_one_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : ℕ → Ω → Fin 1 → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin 1 → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P 1 I J ε ITest JTest q σSq)
    (A : FeatureScaling) (βStarCommon : Fin 1 → ℝ) (βStarRare : ℝ) (M : ℕ) :
    commonBlockOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M =
      oracleRareRisk P A q (fun k ω ↦ I k ω 0) J ε (fun ω ↦ ITest ω 0) JTest
        ![βStarCommon 0, βStarRare] M := by
  rw [commonBlockOracleRisk_def, oracleRareRisk_def]
  simp_rw [commonBlockRareRisk_one_eq_rareSubgroupRisk h]

theorem commonBlockStableOracleRisk_one_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : ℕ → Ω → Fin 1 → ℝ} {J ε : ℕ → Ω → ℝ}
    {ITest : Ω → Fin 1 → ℝ} {JTest : Ω → ℝ} {q σSq : ℝ}
    (h : IsCommonBlockSGD P 1 I J ε ITest JTest q σSq)
    (A : FeatureScaling) (βStarCommon : Fin 1 → ℝ) (βStarRare : ℝ) (M : ℕ) :
    commonBlockStableOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M =
      stableOracleRareRisk P A q (fun k ω ↦ I k ω 0) J ε (fun ω ↦ ITest ω 0) JTest
        ![βStarCommon 0, βStarRare] M := by
  rw [commonBlockStableOracleRisk_def, stableOracleRareRisk_def]
  simp_rw [commonBlockRareRisk_one_eq_rareSubgroupRisk h]

end StochasticCommonBlock

/-! ### 2. Proposition D.1: Increasing the Common-Feature Dimension -/

section PropositionD1

/-- Fixed `(α, k)` comparison of Proposition D.1 (`main.tex:1628-1635`). -/
theorem prop_increasing_common_dim_fixed {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {m₁ m₂ : ℕ} {I₁ : ℕ → Ω₁ → Fin m₁ → ℝ} {J₁ ε₁ : ℕ → Ω₁ → ℝ}
    {ITest₁ : Ω₁ → Fin m₁ → ℝ} {JTest₁ : Ω₁ → ℝ}
    {I₂ : ℕ → Ω₂ → Fin m₂ → ℝ} {J₂ ε₂ : ℕ → Ω₂ → ℝ}
    {ITest₂ : Ω₂ → Fin m₂ → ℝ} {JTest₂ : Ω₂ → ℝ} {q σSq : ℝ}
    (h₁ : IsCommonBlockSGD P₁ m₁ I₁ J₁ ε₁ ITest₁ JTest₁ q σSq)
    (h₂ : IsCommonBlockSGD P₂ m₂ I₂ J₂ ε₂ ITest₂ JTest₂ q σSq)
    (hm : m₁ ≤ m₂) (A : FeatureScaling) (α : ℝ)
    {βC₁ : Fin m₁ → ℝ} {βC₂ : Fin m₂ → ℝ} {βR₁ βR₂ : ℝ}
    (hs : ∑ j : Fin m₁, βC₁ j ^ 2 = ∑ j : Fin m₂, βC₂ j ^ 2) (hr : βR₁ ^ 2 = βR₂ ^ 2) (k : ℕ) :
    commonBlockRareRisk P₁ A α q I₁ J₁ ε₁ ITest₁ JTest₁ βC₁ βR₁ k ≤
      commonBlockRareRisk P₂ A α q I₂ J₂ ε₂ ITest₂ JTest₂ βC₂ βR₂ k := by
  rw [commonBlockRareRisk_eq_deterministic h₁, commonBlockRareRisk_eq_deterministic h₂, hs, hr]
  exact commonBlockDeterministicRisk_mono_dim h₁.hm_pos hm A h₁.hq_pos.le (by linarith [h₁.hq_lt])
    h₁.hσSq_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _) α k

/-- **Proposition D.1** (`prop_increasing_common_dim`, `main.tex:1628-1635`): for any scaling
`A ∈ {U, S}` and common dimensions `m₂ ≥ m₁ ≥ 1`, both the unrestricted oracle rare risk
`R_A*(M; m)` and the stable oracle rare risk are nondecreasing in `m`. -/
theorem prop_increasing_common_dim {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {m₁ m₂ : ℕ} {I₁ : ℕ → Ω₁ → Fin m₁ → ℝ} {J₁ ε₁ : ℕ → Ω₁ → ℝ}
    {ITest₁ : Ω₁ → Fin m₁ → ℝ} {JTest₁ : Ω₁ → ℝ}
    {I₂ : ℕ → Ω₂ → Fin m₂ → ℝ} {J₂ ε₂ : ℕ → Ω₂ → ℝ}
    {ITest₂ : Ω₂ → Fin m₂ → ℝ} {JTest₂ : Ω₂ → ℝ} {q σSq : ℝ}
    (h₁ : IsCommonBlockSGD P₁ m₁ I₁ J₁ ε₁ ITest₁ JTest₁ q σSq)
    (h₂ : IsCommonBlockSGD P₂ m₂ I₂ J₂ ε₂ ITest₂ JTest₂ q σSq)
    (hm : m₁ ≤ m₂) (A : FeatureScaling)
    {βC₁ : Fin m₁ → ℝ} {βC₂ : Fin m₂ → ℝ} {βR₁ βR₂ : ℝ}
    (hs : ∑ j : Fin m₁, βC₁ j ^ 2 = ∑ j : Fin m₂, βC₂ j ^ 2) (hr : βR₁ ^ 2 = βR₂ ^ 2) (M : ℕ) :
    commonBlockOracleRisk P₁ A q I₁ J₁ ε₁ ITest₁ JTest₁ βC₁ βR₁ M ≤
        commonBlockOracleRisk P₂ A q I₂ J₂ ε₂ ITest₂ JTest₂ βC₂ βR₂ M ∧
      commonBlockStableOracleRisk P₁ A q I₁ J₁ ε₁ ITest₁ JTest₁ βC₁ βR₁ M ≤
        commonBlockStableOracleRisk P₂ A q I₂ J₂ ε₂ ITest₂ JTest₂ βC₂ βR₂ M :=
  ⟨le_commonBlockOracleRisk P₂ A q I₂ J₂ ε₂ ITest₂ JTest₂ βC₂ βR₂ M fun α hα k hk ↦
    (commonBlockOracleRisk_le P₁ A q I₁ J₁ ε₁ ITest₁ JTest₁ βC₁ βR₁ hα hk).trans
      (prop_increasing_common_dim_fixed h₁ h₂ hm A α hs hr k),
  le_commonBlockStableOracleRisk P₂ A q I₂ J₂ ε₂ ITest₂ JTest₂ βC₂ βR₂ M fun α hα k hk ↦
    (commonBlockStableOracleRisk_le P₁ A q I₁ J₁ ε₁ ITest₁ JTest₁ βC₁ βR₁
      ⟨hα.1, hα.2.trans_le
        (commonBlockStabRate_anti_dim hm A h₁.hq_pos.le (by linarith [h₁.hq_lt]))⟩ hk).trans
      (prop_increasing_common_dim_fixed h₁ h₂ hm A α hs hr k)⟩

end PropositionD1

/-! ### 3. Quadratic Stability Determinant & `α_stab` (`main.tex:1707-1718`) -/

section StabilityThreshold

/-- Homogeneous `2 × 2` moment-transition matrix `T` in `eq:common-block-moments`. -/
noncomputable def commonBlockTransitionMatrix (m : ℕ) (A : FeatureScaling) (q α : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let b := rareVar q
  let u := commonStep q α A
  !![1 - 2 * u + m * u ^ 2, m * u ^ 2 * b; b * α ^ 2, rareDiagMultiplier b α]

lemma commonBlockTransitionMatrix_def (m : ℕ) (A : FeatureScaling) (q α : ℝ) :
    commonBlockTransitionMatrix m A q α =
      !![1 - 2 * commonStep q α A + m * commonStep q α A ^ 2,
          m * commonStep q α A ^ 2 * rareVar q;
         rareVar q * α ^ 2, rareDiagMultiplier (rareVar q) α] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [commonBlockTransitionMatrix]

/-- Exact determinant identity `det(I - T) = b c α² (4 - L α + K α²)` (`main.tex:1711`). -/
theorem commonBlockTransition_det_sub (m : ℕ) (A : FeatureScaling) (q α : ℝ) :
    (1 - commonBlockTransitionMatrix m A q α).det =
      rareVar q * commonStepCoeff A q * α ^ 2 *
        (4 - commonBlockStabLinearCoeff m A q * α + commonBlockStabQuadCoeff m A q * α ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, commonBlockTransitionMatrix_def,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, rareDiagMultiplier_def, commonBlockStabLinearCoeff_def,
    commonBlockStabQuadCoeff_def, commonStep_eq_coeff_mul]
  ring

lemma commonBlockStabDisc_pos {m : ℕ} (hm : 1 ≤ m) (A : FeatureScaling) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    0 < commonBlockStabLinearCoeff m A q ^ 2 - 16 * commonBlockStabQuadCoeff m A q := by
  rw [commonBlockStabDisc_eq]
  have hb : 0 < rareVar q := rareVar_pos hq0 (by linarith)
  have hc : 0 < commonStepCoeff A q := by cases A <;> simp [hb]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 0 < 4 * (m : ℝ) * commonStepCoeff A q * rareVar q := by positivity
  linarith [sq_nonneg (1 - 3 * rareVar q - (m : ℝ) * commonStepCoeff A q)]

lemma commonBlockStabRate_pos {m : ℕ} (_hm : 1 ≤ m) (A : FeatureScaling) {q : ℝ}
    (_hq0 : 0 < q) (_hq1 : q < 1 / 2) : 0 < commonBlockStabRate m A q :=
  commonBlockStabRate_pos_uncond m A q

theorem commonBlockStabRate_isRoot {m : ℕ} (hm : 1 ≤ m) (A : FeatureScaling) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    let αs := commonBlockStabRate m A q
    4 - commonBlockStabLinearCoeff m A q * αs + commonBlockStabQuadCoeff m A q * αs ^ 2 = 0 ∧
      (1 - commonBlockTransitionMatrix m A q αs).det = 0 := by
  intro αs
  set L := commonBlockStabLinearCoeff m A q
  set K := commonBlockStabQuadCoeff m A q
  set D := Real.sqrt (L ^ 2 - 16 * K)
  have hdisc := commonBlockStabDisc_pos hm A hq0 hq1
  have hD2 : D ^ 2 = L ^ 2 - 16 * K := Real.sq_sqrt hdisc.le
  have hb0 : 0 < rareVar q := rareVar_pos hq0 (by linarith)
  have hb4 : rareVar q < 1 / 4 := rareVar_lt_quarter hq1
  have hc : 0 < commonStepCoeff A q := by cases A <;> simp [hb0]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < L := by simp only [L, commonBlockStabLinearCoeff_def]; nlinarith
  have hden : L + D ≠ 0 := (add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)).ne'
  have hroot : 4 - L * αs + K * αs ^ 2 = 0 := by
    have hαs : αs = 8 / (L + D) := commonBlockStabRate_def m A q
    rw [hαs]; field_simp [hden]; linarith [hD2]
  exact ⟨hroot, by rw [commonBlockTransition_det_sub, hroot, mul_zero]⟩

theorem commonBlockStabRate_first_pos_root {m : ℕ} (hm : 1 ≤ m) (A : FeatureScaling) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (∀ α ∈ Set.Ico 0 (commonBlockStabRate m A q),
      0 < 4 - commonBlockStabLinearCoeff m A q * α + commonBlockStabQuadCoeff m A q * α ^ 2) ∧
    (∀ α, 0 < α →
      4 - commonBlockStabLinearCoeff m A q * α + commonBlockStabQuadCoeff m A q * α ^ 2 = 0 →
      commonBlockStabRate m A q ≤ α) := by
  set L := commonBlockStabLinearCoeff m A q
  set K := commonBlockStabQuadCoeff m A q
  set αs := commonBlockStabRate m A q
  set D := Real.sqrt (L ^ 2 - 16 * K)
  have hb0 : 0 < rareVar q := rareVar_pos hq0 (by linarith)
  have hb4 : rareVar q < 1 / 4 := rareVar_lt_quarter hq1
  have hc : 0 < commonStepCoeff A q := by cases A <;> simp [hb0]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < L := by simp only [L, commonBlockStabLinearCoeff_def]; nlinarith
  have hK : 0 < K := by
    have h4b : 0 < 1 - 4 * rareVar q := by linarith
    simp only [K, commonBlockStabQuadCoeff_def]; positivity
  have hdisc := commonBlockStabDisc_pos hm A hq0 hq1
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hdisc
  have hD2 : D ^ 2 = L ^ 2 - 16 * K := Real.sq_sqrt hdisc.le
  have hDL : D < L := by nlinarith
  have hden : L + D ≠ 0 := (add_pos hL hD_pos).ne'
  have hαs_eq : αs = (L - D) / (2 * K) := by
    have hαs : αs = 8 / (L + D) := commonBlockStabRate_def m A q
    rw [hαs]; field_simp [hden, hK.ne']; linarith [hD2]
  have hfac : ∀ α : ℝ, 4 - L * α + K * α ^ 2 =
      K * (α - αs) * (α - (L + D) / (2 * K)) := fun α ↦ by
    rw [hαs_eq]; field_simp [hK.ne']; linarith [hD2]
  have hlt_root : αs < (L + D) / (2 * K) := by
    rw [hαs_eq, div_lt_div_iff_of_pos_right (by positivity)]; linarith
  refine ⟨fun α hα ↦ ?_, fun α _ hroot ↦ ?_⟩
  · rw [hfac α]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hK (sub_neg.mpr hα.2))
      (sub_neg.mpr (hα.2.trans hlt_root))
  · rw [hfac α, mul_eq_zero, mul_eq_zero] at hroot
    rcases hroot with (hK0 | h1) | h2
    · exact False.elim (hK.ne' hK0)
    · exact le_of_eq (sub_eq_zero.mp h1).symm
    · exact hlt_root.le.trans (le_of_eq (sub_eq_zero.mp h2).symm)

end StabilityThreshold

end Papers.arxiv_2610_16845
