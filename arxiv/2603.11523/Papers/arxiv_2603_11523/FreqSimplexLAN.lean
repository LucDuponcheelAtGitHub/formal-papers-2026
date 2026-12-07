module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.Extremalization
public import Papers.arxiv_2603_11523.FisherOptimality

import Papers.arxiv_2603_11523.ConditionalBerryEsseen
import Papers.arxiv_2603_11523.FreqReparamLAN
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.HajekConvolution.BowlShaped
import PaperLib.Statistics.Asymptotic.HajekConvolution.LocalMinimax
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# General Non-Regular Asymptotic Frequency $L_1$ Lower Bound (`arXiv:2603.11523v2`)

Proves the unconditional asymptotic minimax frequency $L_1$ lower bound
`simplexLAN_worstFreqL1Loss_lower_bound` over the standard simplex without assuming unbiasedness,
linearity, URP structure, or local regularity of the estimator sequence.
-/

public section

namespace Papers.arxiv_2603_11523

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology
open scoped Papers.arxiv_2603_11523
open MeasureTheory ProbabilityTheory InformationTheory Filter Convexity TauCeti.Probability

section ConditionalPosteriorAndFubini

private lemma sum_col_eq_one' {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (x : Fin d) :
    ∑ o : Fin m', P o x = 1 := by
  simpa [kernelOfMatrix_apply] using hP.sum_eq_one x

private lemma p_nonneg' {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m') (x : Fin d) : 0 ≤ P o x := by
  simpa [kernelOfMatrix_apply] using hP.nonneg x o

private lemma avgRowVec_nonneg' {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m') : 0 ≤ avgRowVec P o := by
  rw [avgRowVec_apply]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦ p_nonneg' hP o x) (Nat.cast_nonneg d)

private lemma eq_zero_of_avgRowVec_eq_zero' {d m' : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    {o : Fin m'} (ho : avgRowVec P o = 0) (x : Fin d) : P o x = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [avgRowVec_apply, div_eq_zero_iff] at ho
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ p_nonneg' hP o y).mp
    (ho.resolve_right hd_pos.ne') x (Finset.mem_univ x)

private noncomputable def q0 {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (o : Fin m')
    (x : Fin d) : ℝ :=
  if avgRowVec P o = 0 then 1 / (d : ℝ) else P o x / ((d : ℝ) * avgRowVec P o)

private lemma q0_bounds {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m') (x : Fin d) :
    0 ≤ q0 P o x ∧ q0 P o x ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  dsimp only [q0]
  split_ifs with ho
  · exact ⟨by positivity, div_le_one_of_le₀ (by linarith) hd_pos.le⟩
  · have ho_pos : 0 < avgRowVec P o := lt_of_le_of_ne (avgRowVec_nonneg' hP o) (Ne.symm ho)
    have hsum : ∑ y : Fin d, P o y = (d : ℝ) * avgRowVec P o := by
      rw [avgRowVec_apply]; field_simp [hd_pos.ne']
    have hle : P o x ≤ (d : ℝ) * avgRowVec P o :=
      hsum ▸ Finset.single_le_sum (fun y _ ↦ p_nonneg' hP o y) (Finset.mem_univ x)
    exact ⟨div_nonneg (p_nonneg' hP o x) (by positivity),
      (div_le_one (by positivity)).mpr hle⟩

private noncomputable def avgQ0 {d m' n : ℕ} (P : Matrix (Fin m') (Fin d) ℝ)
    (O : Fin n → Fin m') (x : Fin d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, q0 P (O i) x

private noncomputable def condProb {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ)
    (θ : StdSimplex NNReal (Fin d)) (o : Fin m') (x : Fin d) : ℝ :=
  let p := ∑ y : Fin d, P o y * (θ.weights y : ℝ)
  if p = 0 then 1 / (d : ℝ) else (θ.weights x : ℝ) * P o x / p

private lemma condProb_nonneg {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (θ : StdSimplex NNReal (Fin d))
    (o : Fin m') (x : Fin d) : 0 ≤ condProb P θ o x := by
  dsimp only [condProb]
  split_ifs with hp
  · positivity
  · have hp_nn : 0 ≤ ∑ y : Fin d, P o y * (θ.weights y : ℝ) :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (p_nonneg' hP o y) (θ.weights y).coe_nonneg
    have hp_pos : 0 < ∑ y : Fin d, P o y * (θ.weights y : ℝ) := lt_of_le_of_ne hp_nn (Ne.symm hp)
    exact div_nonneg (mul_nonneg (θ.weights x).coe_nonneg (p_nonneg' hP o x)) hp_pos.le

private lemma sum_condProb {d m' : ℕ} (hd : 2 ≤ d) (P : Matrix (Fin m') (Fin d) ℝ)
    (θ : StdSimplex NNReal (Fin d)) (o : Fin m') :
    ∑ x : Fin d, condProb P θ o x = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  dsimp only [condProb]
  by_cases hp : ∑ y : Fin d, P o y * (θ.weights y : ℝ) = 0
  · simp [hp, hd_pos.ne']
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ← Finset.sum_div]
    rw [Finset.sum_congr rfl fun x _ ↦ mul_comm (θ.weights x : ℝ) (P o x)]
    exact div_self hp

private lemma condProb_le_one {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (θ : StdSimplex NNReal (Fin d))
    (o : Fin m') (x : Fin d) : condProb P θ o x ≤ 1 :=
  (sum_condProb hd P θ o) ▸
    Finset.single_le_sum (fun y _ ↦ condProb_nonneg hP θ o y) (Finset.mem_univ x)

private noncomputable def condSimplex {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (θ : StdSimplex NNReal (Fin d))
    (o : Fin m') : StdSimplex NNReal (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ Real.toNNReal (condProb P θ o x)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine NNReal.coe_injective ?_
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_congr rfl fun x _ ↦ Real.coe_toNNReal _ (condProb_nonneg hP θ o x)]
    exact sum_condProb hd P θ o

private lemma condSimplex_weights {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (θ : StdSimplex NNReal (Fin d))
    (o : Fin m') (x : Fin d) :
    ((condSimplex hd hP θ o).weights x : ℝ) = condProb P θ o x := by
  change (Real.toNNReal (condProb P θ o x) : ℝ) = condProb P θ o x
  exact Real.coe_toNNReal _ (condProb_nonneg hP θ o x)

private noncomputable abbrev condClientMeas {d m' n : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (θ : StdSimplex NNReal (Fin d)) (O : Fin n → Fin m') : Measure (Fin n → Fin d) :=
  Measure.pi fun i ↦ categoricalMeasure (condSimplex hd hP θ (O i))

private lemma pushSimplex_mul_condProb {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (θ : StdSimplex NNReal (Fin d))
    (o : Fin m') (x : Fin d) :
    ((pushSimplex hP θ).weights o : ℝ) * condProb P θ o x = (θ.weights x : ℝ) * P o x := by
  have hp_eq : ((pushSimplex hP θ).weights o : ℝ) = ∑ y : Fin d, P o y * (θ.weights y : ℝ) := by
    rw [pushSimplex_weights, perturbMatrix_kernelOfMatrix]
  rw [hp_eq]
  dsimp only [condProb]
  split_ifs with hp
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (p_nonneg' hP o y) (θ.weights y).coe_nonneg).mp hp x (Finset.mem_univ x)
    rw [hp, zero_mul, mul_comm, hterm]
  · rw [mul_div_cancel₀ _ hp]

private lemma integral_condClientMeas_fubini {d m' n : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (θ : StdSimplex NNReal (Fin d)) (g : (Fin n → Fin d) → (Fin n → Fin m') → ℝ) :
    ∫ O, (∫ X, g X O ∂condClientMeas hd hP θ O) ∂distResponseMeasure hP θ n =
      ∫ X, (∫ O, g X O ∂clientResponseMeasure hP X) ∂sampleMeasure (categoricalMeasure θ) n := by
  have hO_prob (O : Fin n → Fin m') :
      (distResponseMeasure hP θ n).real {O} =
        ∏ i : Fin n, ((pushSimplex hP θ).weights (O i) : ℝ) := by
    rw [distResponseMeasure_def, sampleMeasure_real_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ categoricalMeasure_real_singleton _ _
  have hX_cond (O : Fin n → Fin m') (X : Fin n → Fin d) :
      (condClientMeas hd hP θ O).real {X} = ∏ i : Fin n, condProb P θ (O i) (X i) := by
    rw [condClientMeas, Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.real_def, categoricalMeasure_real_singleton, condSimplex_weights]
  have hX_prior (X : Fin n → Fin d) :
      (sampleMeasure (categoricalMeasure θ) n).real {X} = ∏ i : Fin n, (θ.weights (X i) : ℝ) := by
    rw [sampleMeasure_real_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ categoricalMeasure_real_singleton _ _
  have hO_client (X : Fin n → Fin d) (O : Fin n → Fin m') :
      (clientResponseMeasure hP X).real {O} = ∏ i : Fin n, P (O i) (X i) := by
    rw [clientResponseMeasure_def, Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.real_def, hP.measureReal_toMeasure_singleton (X i) (O i), kernelOfMatrix_apply]
  have hL : ∫ O, (∫ X, g X O ∂condClientMeas hd hP θ O) ∂distResponseMeasure hP θ n =
      ∑ O : Fin n → Fin m', ∑ X : Fin n → Fin d,
        (((∏ i : Fin n, ((pushSimplex hP θ).weights (O i) : ℝ)) *
          (∏ i : Fin n, condProb P θ (O i) (X i))) * g X O) := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [smul_eq_mul, hO_prob O, hX_cond O X, mul_assoc]
  have hR : ∫ X, (∫ O, g X O ∂clientResponseMeasure hP X) ∂sampleMeasure (categoricalMeasure θ) n =
      ∑ X : Fin n → Fin d, ∑ O : Fin n → Fin m',
        (((∏ i : Fin n, (θ.weights (X i) : ℝ)) *
          (∏ i : Fin n, P (O i) (X i))) * g X O) := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [smul_eq_mul, hX_prior X, hO_client X O, mul_assoc]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun O _ ↦ ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ pushSimplex_mul_condProb hP θ (O i) (X i)

private lemma sum_integral_condClientMeas_le_worstFreqL1Loss {d m' n : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (θ : StdSimplex NNReal (Fin d)) (est : (Fin n → Fin m') → Fin d → ℝ) :
    ∫ O, (∑ x : Fin d, ∫ X, |est O x - empiricalFreq X x| ∂condClientMeas hd hP θ O)
      ∂distResponseMeasure hP θ n ≤ worstFreqL1Loss hP est := by
  have hswap : ∫ O, (∑ x : Fin d, ∫ X, |est O x - empiricalFreq X x| ∂condClientMeas hd hP θ O)
      ∂distResponseMeasure hP θ n =
      ∫ O, (∫ X, (∑ x : Fin d, |est O x - empiricalFreq X x|) ∂condClientMeas hd hP θ O)
        ∂distResponseMeasure hP θ n := by
    refine integral_congr_ae (Eventually.of_forall fun O ↦ ?_)
    exact (MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite).symm
  rw [hswap, integral_condClientMeas_fubini hd hP θ]
  have hle (X : Fin n → Fin d) :
      ∫ O, (∑ x : Fin d, |est O x - empiricalFreq X x|) ∂clientResponseMeasure hP X ≤
        worstFreqL1Loss hP est := by
    rw [← freqL1Loss_def, worstFreqL1Loss_def]
    exact le_csSup (bddAbove_range_freqL1Loss hP est) ⟨X, rfl⟩
  exact (integral_mono Integrable.of_finite (integrable_const _) hle).trans_eq (by simp)

private lemma sum_avgRowVec_mul_q0_var {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (x : Fin d) :
    ∑ o : Fin m', avgRowVec P o * (q0 P o x * (1 - q0 P o x)) =
      1 / (d : ℝ) - fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdiag : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x =
      ∑ o : Fin m', (P o x) ^ 2 * (avgRowVec P o)⁻¹ := by
    rw [fisherUnconstrained_uniform_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, invDiag_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hterm (o : Fin m') :
      avgRowVec P o * (q0 P o x * (1 - q0 P o x)) =
        P o x / (d : ℝ) - (P o x) ^ 2 * (avgRowVec P o)⁻¹ / (d : ℝ) ^ 2 := by
    dsimp only [q0]
    split_ifs with ho
    · have h0 := eq_zero_of_avgRowVec_eq_zero' hd hP ho x
      rw [ho, zero_mul, h0]
      ring
    · field_simp [ho, hd_pos.ne']
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, sum_col_eq_one' hP x, hdiag]

end ConditionalPosteriorAndFubini

section UniformTaylorAndVariance

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def wObsP {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (o : Fin m')
    (x : Fin d) : ℝ :=
  if avgRowVec P o = 0 then 0 else P o x / avgRowVec P o - 1

private noncomputable def linTerm {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (o : Fin m')
    (h' : EuclideanSpace ℝ (Fin d)) (x : Fin d) : ℝ :=
  if avgRowVec P o = 0 then 0
  else (P o x / avgRowVec P o) *
    (tangentProj h' x - (∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ))

private noncomputable def muTheta {d m' n : ℕ} (P : Matrix (Fin m') (Fin d) ℝ)
    (θ : StdSimplex NNReal (Fin d)) (O : Fin n → Fin m') (x : Fin d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, condProb P θ (O i) x

private noncomputable def gx {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (x : Fin d)
    (o : Fin m') : ℝ :=
  q0 P o x * (1 - q0 P o x)

private lemma tangentProj_smul {d : ℕ} (r : ℝ) (h : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    tangentProj (r • h) x = r * tangentProj h x := by
  simp only [tangentProj_def, sBar_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma abs_tangentProj_le {d : ℕ} (hd : 2 ≤ d) (h : EuclideanSpace ℝ (Fin d))
    (x : Fin d) : |tangentProj h x| ≤ 2 * ‖h‖ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hx : |h x| ≤ ‖h‖ := (Real.norm_eq_abs (h x)) ▸ PiLp.norm_apply_le h x
  have hbar : |sBar h| ≤ ‖h‖ := by
    rw [sBar_def, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hd_pos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun y _ ↦ (Real.norm_eq_abs (h y)) ▸ PiLp.norm_apply_le h y).trans_eq
        (by simp)
  rw [tangentProj_def]
  exact (abs_sub _ _).trans (by linarith)

private lemma sum_tangentProj {d : ℕ} (hd : 2 ≤ d) (h : EuclideanSpace ℝ (Fin d)) :
    ∑ x : Fin d, tangentProj h x = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  simp only [tangentProj_def, sBar_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']
  ring

private lemma p_div_avgRowVec_le {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {o : Fin m'} (ho : avgRowVec P o ≠ 0)
    (x : Fin d) : P o x / avgRowVec P o ≤ (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ho_pos : 0 < avgRowVec P o := lt_of_le_of_ne (avgRowVec_nonneg' hP o) (Ne.symm ho)
  have hsum : ∑ y : Fin d, P o y = (d : ℝ) * avgRowVec P o := by
    rw [avgRowVec_apply]; field_simp [hd_pos.ne']
  have hle : P o x ≤ (d : ℝ) * avgRowVec P o :=
    hsum ▸ Finset.single_le_sum (fun y _ ↦ p_nonneg' hP o y) (Finset.mem_univ x)
  exact (div_le_iff₀ ho_pos).mpr hle

private lemma abs_wObsP_le {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m') (y : Fin d) :
    |wObsP P o y| ≤ (d : ℝ) := by
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  dsimp only [wObsP]
  split_ifs with ho
  · rw [abs_zero]; positivity
  · have ho_pos : 0 < avgRowVec P o := lt_of_le_of_ne (avgRowVec_nonneg' hP o) (Ne.symm ho)
    have hnn : 0 ≤ P o y / avgRowVec P o := div_nonneg (p_nonneg' hP o y) ho_pos.le
    have hle := p_div_avgRowVec_le hd hP ho y
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_linTerm_le {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m')
    (h' : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    |linTerm P o h' x| ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * ‖h'‖ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  dsimp only [linTerm]
  split_ifs with ho
  · rw [abs_zero]; positivity
  · have ho_pos : 0 < avgRowVec P o := lt_of_le_of_ne (avgRowVec_nonneg' hP o) (Ne.symm ho)
    have hp_nn : 0 ≤ P o x / avgRowVec P o := div_nonneg (p_nonneg' hP o x) ho_pos.le
    have hp_le := p_div_avgRowVec_le hd hP ho x
    have hsum_le : |∑ y : Fin d, wObsP P o y * tangentProj h' y| ≤ 2 * (d : ℝ) ^ 2 * ‖h'‖ := by
      calc |∑ y : Fin d, wObsP P o y * tangentProj h' y|
          ≤ ∑ y : Fin d, |wObsP P o y * tangentProj h' y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Fin d, (d : ℝ) * (2 * ‖h'‖) := Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_wObsP_le hd hP o y) (abs_tangentProj_le hd h' y)
              (abs_nonneg _) (by positivity)
        _ = 2 * (d : ℝ) ^ 2 * ‖h'‖ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hdiv_le : |(∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ)| ≤
        2 * (d : ℝ) * ‖h'‖ := by
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      linarith [hsum_le]
    have hfac : |tangentProj h' x - (∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ)| ≤
        2 * ((d : ℝ) + 1) * ‖h'‖ := by
      calc |tangentProj h' x - (∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ)|
          ≤ |tangentProj h' x| + |(∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ)| :=
            abs_sub _ _
        _ ≤ 2 * ‖h'‖ + 2 * (d : ℝ) * ‖h'‖ := add_le_add (abs_tangentProj_le hd h' x) hdiv_le
        _ = 2 * ((d : ℝ) + 1) * ‖h'‖ := by ring
    rw [abs_mul, abs_of_nonneg hp_nn]
    calc (P o x / avgRowVec P o) *
          |tangentProj h' x - (∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ)|
        ≤ (d : ℝ) * (2 * ((d : ℝ) + 1) * ‖h'‖) := mul_le_mul hp_le hfac (abs_nonneg _) hd_pos.le
      _ = 2 * (d : ℝ) * ((d : ℝ) + 1) * ‖h'‖ := by ring

private lemma sum_avgRowVec_mul_linTerm {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (hInj : Function.Injective P.mulVec) (h : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    ∑ o : Fin m', avgRowVec P o * linTerm P o ((freqReparamMat P)⁻¹.toEuclideanLin h) x =
      tangentProj h x := by
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let h' := (freqReparamMat P)⁻¹.toEuclideanLin h
  have hsum_t : ∑ y : Fin d, tangentProj h' y = 0 := sum_tangentProj hd h'
  have hterm (o : Fin m') :
      avgRowVec P o * linTerm P o h' x =
        P o x * tangentProj h' x -
          (1 / (d : ℝ)) * ∑ y : Fin d, P o x * (avgRowVec P o)⁻¹ * P o y * tangentProj h' y := by
    dsimp only [linTerm]
    split_ifs with ho
    · have h0 (y : Fin d) := eq_zero_of_avgRowVec_eq_zero' hd hP ho y
      simp [h0]
    · have hw : ∑ y : Fin d, wObsP P o y * tangentProj h' y =
          ∑ y : Fin d, (avgRowVec P o)⁻¹ * P o y * tangentProj h' y := by
        have hpt (y : Fin d) : wObsP P o y * tangentProj h' y =
            (avgRowVec P o)⁻¹ * P o y * tangentProj h' y - tangentProj h' y := by
          dsimp only [wObsP]
          rw [ite_eq_right_iff.mpr fun hne ↦ absurd hne ho]
          field_simp [ho]
        simp_rw [hpt, Finset.sum_sub_distrib, hsum_t, sub_zero]
      rw [hw]
      have hpull : ∑ y : Fin d, P o x * (avgRowVec P o)⁻¹ * P o y * tangentProj h' y =
          P o x * ∑ y : Fin d, (avgRowVec P o)⁻¹ * P o y * tangentProj h' y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hpull]
      field_simp [ho, hd_pos.ne']
  have hF (y : Fin d) : ∑ o : Fin m', P o x * (avgRowVec P o)⁻¹ * P o y =
      fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x y := by
    rw [fisherUnconstrained_uniform_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single o (fun j _ hj ↦ by simp [invDiag_apply, hj])
      (fun hm ↦ absurd (Finset.mem_univ o) hm)]
    simp [invDiag_apply, Matrix.transpose_apply]
  have hsum_all :
      ∑ o : Fin m', avgRowVec P o * linTerm P o h' x =
        tangentProj h' x -
          (1 / (d : ℝ)) * (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) *ᵥ tangentProj h') x := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_col_eq_one' hP x, one_mul,
      ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [← Finset.sum_mul, hF y]
  rw [hsum_all]
  exact (congr_fun (freqTangentProj_reparam hd hε hP_ldp hInj h) x).symm

private lemma condProb_sub_q0_exact {d m' n : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (hn : 1 ≤ n)
    (h : EuclideanSpace ℝ (Fin d))
    (hs' : ‖(freqReparamMat P)⁻¹.toEuclideanLin ((√(n : ℝ))⁻¹ • h)‖ < freqR0 d δ)
    (o : Fin m') (x : Fin d) :
    let s := (√(n : ℝ))⁻¹ • h
    let s' := (freqReparamMat P)⁻¹.toEuclideanLin s
    let h' := (freqReparamMat P)⁻¹.toEuclideanLin h
    let θ := freqSimplexLoc hd hδ P s
    let uo := ∑ y : Fin d, wObsP P o y * tangentProj s' y
    1 / 2 ≤ 1 + uo ∧
      √(n : ℝ) * (condProb P θ o x - q0 P o x) =
        linTerm P o h' x - (uo / (1 + uo)) * linTerm P o h' x := by
  intro s s' h' θ uo
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hs'_eq : s' = (√(n : ℝ))⁻¹ • h' := by dsimp only [s', s, h']; rw [map_smul]
  have hsum_t : ∑ y : Fin d, tangentProj s' y = 0 := sum_tangentProj hd s'
  have hw_θ (y : Fin d) : (θ.weights y : ℝ) = 1 / (d : ℝ) + tangentProj s' y :=
    freqSimplexLoc_weights_of_lt hd hδ P hs' y
  have hpos_θ (y : Fin d) : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) + tangentProj s' y := by
    have hbar_le : |sBar s'| ≤ ‖s'‖ := by
      rw [sBar_def, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hd_pos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun z _ ↦ (Real.norm_eq_abs (s' z)) ▸ PiLp.norm_apply_le s' z).trans_eq
          (by simp)
    have hs_lt : ‖s'‖ < 1 / (4 * (d : ℝ)) :=
      hs'.trans_le (le_of_eq_of_le (freqR0_def d δ) (min_le_left _ _))
    have hx : |s' y| ≤ ‖s'‖ := (Real.norm_eq_abs (s' y)) ▸ PiLp.norm_apply_le s' y
    have hlt : |tangentProj s' y| < 1 / (2 * (d : ℝ)) := by
      rw [tangentProj_def]
      calc |s' y - sBar s'| ≤ |s' y| + |sBar s'| := abs_sub _ _
        _ ≤ ‖s'‖ + ‖s'‖ := add_le_add hx hbar_le
        _ < 2 * (1 / (4 * (d : ℝ))) := by linarith
        _ = 1 / (2 * (d : ℝ)) := by ring
    have h1d : 1 / (d : ℝ) = 2 * (1 / (2 * (d : ℝ))) := by field_simp [hd_pos.ne']
    linarith [(abs_lt.mp hlt).1]
  by_cases ho : avgRowVec P o = 0
  · have hu0 : uo = 0 := Finset.sum_eq_zero fun y _ ↦ by
      dsimp only [wObsP]
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd ho hne, zero_mul]
    have hp0 : ∑ y : Fin d, P o y * (θ.weights y : ℝ) = 0 := Finset.sum_eq_zero fun y _ ↦ by
      rw [eq_zero_of_avgRowVec_eq_zero' hd hP ho y, zero_mul]
    refine ⟨by linarith [hu0], ?_⟩
    dsimp only [condProb, q0, linTerm]
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd hp0 hne,
      ite_eq_left_iff.mpr fun hne ↦ absurd ho hne,
      ite_eq_left_iff.mpr fun hne ↦ absurd ho hne]
    ring
  · have ho_pos : 0 < avgRowVec P o := lt_of_le_of_ne (avgRowVec_nonneg' hP o) (Ne.symm ho)
    have hsum_P : ∑ y : Fin d, P o y = (d : ℝ) * avgRowVec P o := by
      rw [avgRowVec_apply]; field_simp [hd_pos.ne']
    have hp_eq : ∑ y : Fin d, P o y * (θ.weights y : ℝ) = avgRowVec P o * (1 + uo) := by
      simp_rw [hw_θ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_P]
      have hsub : ∑ y : Fin d, P o y * tangentProj s' y = avgRowVec P o * uo := by
        dsimp only [uo]
        rw [Finset.mul_sum]
        have hpt (y : Fin d) : avgRowVec P o * (wObsP P o y * tangentProj s' y) =
            P o y * tangentProj s' y - avgRowVec P o * tangentProj s' y := by
          dsimp only [wObsP]
          rw [ite_eq_right_iff.mpr fun hne ↦ absurd hne ho]
          field_simp [ho]
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_t, mul_zero, sub_zero]
      rw [hsub]
      field_simp [hd_pos.ne']
    have hu_half : 1 / 2 ≤ 1 + uo := by
      have hmul : (1 / 2) * avgRowVec P o ≤ avgRowVec P o * (1 + uo) := by
        rw [← hp_eq]
        calc (1 / 2) * avgRowVec P o = ∑ y : Fin d, P o y * (1 / (2 * (d : ℝ))) := by
              rw [← Finset.sum_mul, hsum_P]; field_simp [hd_pos.ne']
          _ ≤ ∑ y : Fin d, P o y * (θ.weights y : ℝ) := Finset.sum_le_sum fun y _ ↦ by
              rw [hw_θ]
              exact mul_le_mul_of_nonneg_left (hpos_θ y).le (p_nonneg' hP o y)
      exact le_of_mul_le_mul_left (by linarith) ho_pos
    have h1u_pos : 0 < 1 + uo := by linarith
    have hp_ne : ∑ y : Fin d, P o y * (θ.weights y : ℝ) ≠ 0 := by
      rw [hp_eq]
      exact (mul_pos ho_pos h1u_pos).ne'
    refine ⟨hu_half, ?_⟩
    have ht_eq (y : Fin d) : tangentProj s' y = (√(n : ℝ))⁻¹ * tangentProj h' y := by
      rw [hs'_eq, tangentProj_smul]
    have huo_eq : uo = (√(n : ℝ))⁻¹ * ∑ y : Fin d, wObsP P o y * tangentProj h' y := by
      dsimp only [uo]
      simp_rw [ht_eq, show ∀ y, wObsP P o y * ((√(n : ℝ))⁻¹ * tangentProj h' y) =
        (√(n : ℝ))⁻¹ * (wObsP P o y * tangentProj h' y) from fun y ↦ by ring,
        ← Finset.mul_sum]
    have hcond_eq : condProb P θ o x =
        ((1 / (d : ℝ) + tangentProj s' x) * P o x) / (avgRowVec P o * (1 + uo)) := by
      dsimp only [condProb]
      rw [ite_eq_right_iff.mpr fun hne ↦ absurd hne hp_ne, hp_eq, hw_θ]
    have hlin_eq : linTerm P o h' x = (P o x / avgRowVec P o) *
        (tangentProj h' x - (∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ)) := by
      dsimp only [linTerm]
      exact ite_eq_right_iff.mpr fun hne ↦ absurd hne ho
    have ht_diff : √(n : ℝ) * (tangentProj s' x - uo / (d : ℝ)) =
        tangentProj h' x - (∑ y : Fin d, wObsP P o y * tangentProj h' y) / (d : ℝ) := by
      rw [ht_eq x, huo_eq]
      field_simp [hsn_pos.ne']
    have hlhs : √(n : ℝ) * (condProb P θ o x - q0 P o x) =
        (P o x / avgRowVec P o) * (√(n : ℝ) * (tangentProj s' x - uo / (d : ℝ))) / (1 + uo) := by
      rw [hcond_eq, show q0 P o x = P o x / ((d : ℝ) * avgRowVec P o) from
        ite_eq_right_iff.mpr fun hne ↦ absurd hne ho]
      field_simp [ho, h1u_pos.ne', hd_pos.ne']
      ring
    rw [hlhs, ht_diff, ← hlin_eq]
    field_simp [h1u_pos.ne']
    ring

private lemma abs_condProb_sub_q0_le {d m' n : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    {δ : ℝ} (hδ : 0 < δ) (hn : 1 ≤ n) (h : EuclideanSpace ℝ (Fin d))
    (hs' : ‖(freqReparamMat P)⁻¹.toEuclideanLin ((√(n : ℝ))⁻¹ • h)‖ < freqR0 d δ)
    (o : Fin m') (x : Fin d) :
    let h' := (freqReparamMat P)⁻¹.toEuclideanLin h
    let θ := freqSimplexLoc hd hδ P ((√(n : ℝ))⁻¹ • h)
    |condProb P θ o x - q0 P o x| ≤
      2 * (2 * (d : ℝ) * ((d : ℝ) + 1) * ‖h'‖) / √(n : ℝ) := by
  intro h' θ
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨hu_half, hdiff⟩ := condProb_sub_q0_exact hd hP hδ hn h hs' o x
  set uo := ∑ y : Fin d, wObsP P o y *
    tangentProj ((freqReparamMat P)⁻¹.toEuclideanLin ((√(n : ℝ))⁻¹ • h)) y
  have h1u_pos : 0 < 1 + uo := by linarith
  have hrew : √(n : ℝ) * (condProb P θ o x - q0 P o x) = linTerm P o h' x / (1 + uo) := by
    rw [hdiff]
    field_simp [h1u_pos.ne']
    ring
  have habs : √(n : ℝ) * |condProb P θ o x - q0 P o x| ≤ 2 * |linTerm P o h' x| := by
    rw [← abs_of_pos hsn_pos, ← abs_mul, hrew, abs_div, abs_of_pos h1u_pos, div_le_iff₀ h1u_pos]
    nlinarith [abs_nonneg (linTerm P o h' x)]
  rw [le_div_iff₀ hsn_pos, mul_comm _ √(n : ℝ)]
  exact habs.trans (mul_le_mul_of_nonneg_left (abs_linTerm_le hd hP o h' x) zero_le_two)

private lemma pushSimplex_sub_avgRowVec_sum {d m' n : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    {δ : ℝ} (hδ : 0 < δ) (hn : 1 ≤ n) (h : EuclideanSpace ℝ (Fin d))
    (hs' : ‖(freqReparamMat P)⁻¹.toEuclideanLin ((√(n : ℝ))⁻¹ • h)‖ < freqR0 d δ) :
    let s := (√(n : ℝ))⁻¹ • h
    let h' := (freqReparamMat P)⁻¹.toEuclideanLin h
    let θ := freqSimplexLoc hd hδ P s
    ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| ≤
      2 * (d : ℝ) * ‖h'‖ / √(n : ℝ) := by
  intro s h' θ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let s' := (freqReparamMat P)⁻¹.toEuclideanLin s
  have hs'_eq : s' = (√(n : ℝ))⁻¹ • h' := by dsimp only [s', s, h']; rw [map_smul]
  have hw_θ (y : Fin d) : (θ.weights y : ℝ) = 1 / (d : ℝ) + tangentProj s' y :=
    freqSimplexLoc_weights_of_lt hd hδ P hs' y
  have hpt (o : Fin m') :
      ((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o =
        (√(n : ℝ))⁻¹ * ∑ y : Fin d, P o y * tangentProj h' y := by
    rw [pushSimplex_weights, perturbMatrix_kernelOfMatrix, avgRowVec_apply, Finset.sum_div]
    simp_rw [hw_θ, mul_add, Finset.sum_add_distrib,
      show ∀ y : Fin d, P o y * (1 / (d : ℝ)) = P o y / (d : ℝ) from fun y ↦ by ring]
    rw [add_sub_cancel_left]
    simp_rw [hs'_eq, tangentProj_smul, show ∀ y : Fin d, P o y * ((√(n : ℝ))⁻¹ * tangentProj h' y) =
      (√(n : ℝ))⁻¹ * (P o y * tangentProj h' y) from fun y ↦ by ring, ← Finset.mul_sum]
  calc ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o|
      ≤ ∑ o : Fin m', (√(n : ℝ))⁻¹ * ∑ y : Fin d, P o y * (2 * ‖h'‖) := by
        refine Finset.sum_le_sum fun o _ ↦ ?_
        rw [hpt o, abs_mul, abs_inv, abs_of_pos hsn_pos]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsn_pos.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (p_nonneg' hP o y)]
        exact mul_le_mul_of_nonneg_left (abs_tangentProj_le hd h' y) (p_nonneg' hP o y)
    _ = (√(n : ℝ))⁻¹ * ((2 * ‖h'‖) * ∑ y : Fin d, ∑ o : Fin m', P o y) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
        exact mul_comm _ _
    _ = 2 * (d : ℝ) * ‖h'‖ / √(n : ℝ) := by
        simp_rw [sum_col_eq_one' hP, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        ring

private lemma pi_avg_sub_mean_sq_integral' {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ ω : Fin n → α, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ μ) = Var[g; μ] / (n : ℝ) := by
  let _ := Fintype.ofFinite α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m_g := ∫ a, g a ∂μ
  let P₀ := Measure.pi (fun _ : Fin n ↦ μ)
  let S (ω : Fin n → α) := ∑ i : Fin n, (n : ℝ)⁻¹ * (g (ω i) - m_g)
  have hS_eq (ω : Fin n → α) : (n : ℝ)⁻¹ * (∑ i : Fin n, g (ω i)) - m_g = S ω := by
    simp only [S, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
  have hmean : ∫ ω, S ω ∂P₀ = 0 := by
    simp only [S, MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const m_g),
        integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := i)
          (measurable_of_finite g).aestronglyMeasurable,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hindep : Pairwise fun i j : Fin n ↦
      IndepFun (fun ω : Fin n → α ↦ g (ω i) - m_g) (fun ω ↦ g (ω j) - m_g) P₀ := fun _ _ hij ↦
    ((by exact iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (fun _ ↦ aemeasurable_id) :
      iIndepFun (fun i (ω : Fin n → α) ↦ ω i) P₀).indepFun hij).comp
      (measurable_of_finite (fun a ↦ g a - m_g))
      (measurable_of_finite (fun a ↦ g a - m_g))
  have hvar_i (i : Fin n) : Var[fun ω : Fin n → α ↦ g (ω i) - m_g; P₀] = Var[g; μ] :=
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).variance_fun_comp
      (f := fun a ↦ g a - m_g) (measurable_of_finite _).aemeasurable).trans
      (variance_sub_const (measurable_of_finite g).aestronglyMeasurable m_g)
  dsimp only [m_g] at hS_eq
  simp_rw [hS_eq]
  rw [← variance_of_integral_eq_zero (measurable_of_finite S).aemeasurable hmean]
  change Var[fun ω ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * (g (ω i) - m_g); P₀] = Var[g; μ] / (n : ℝ)
  rw [variance_weighted_coordinate_sum (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ MemLp.of_discrete) hindep]
  simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

private lemma pi_avg_sub_mean_abs_integral_le {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) {n : ℕ}
    (hn : 1 ≤ n) {K : ℝ} (hK_nn : 0 ≤ K) (hK : ∀ a, |g a| ≤ K) :
    ∫ ω : Fin n → α, |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|
      ∂(Measure.pi fun _ : Fin n ↦ μ) ≤ K / √(n : ℝ) := by
  let _ := Fintype.ofFinite α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P₀ := Measure.pi (fun _ : Fin n ↦ μ)
  have hvar_le : Var[g; μ] ≤ K ^ 2 := by
    rw [variance_eq_sub MemLp.of_discrete]
    have hsq : ∫ a, (g ^ 2) a ∂μ ≤ K ^ 2 := by
      calc ∫ a, (g ^ 2) a ∂μ ≤ ∫ _ : α, K ^ 2 ∂μ :=
            integral_mono Integrable.of_finite (integrable_const _) fun a ↦ by
              simpa [Pi.pow_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hK a) 2
        _ = K ^ 2 := by simp
    linarith [sq_nonneg (∫ a, g a ∂μ)]
  have hcs : (∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ| ∂P₀) ^ 2 ≤
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2 ∂P₀ := by
    have hv := variance_nonneg (fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|) P₀
    rw [variance_eq_sub MemLp.of_discrete] at hv
    simpa [Pi.pow_apply, sq_abs] using sub_nonneg.mp hv
  have hsq_le : ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2 ∂P₀ ≤
      (K / √(n : ℝ)) ^ 2 := by
    rw [show P₀ = Measure.pi fun _ : Fin n ↦ μ from rfl, pi_avg_sub_mean_sq_integral' μ g hn,
      div_pow, Real.sq_sqrt hn_pos.le]
    exact div_le_div_of_nonneg_right hvar_le hn_pos.le
  exact (Real.le_sqrt_of_sq_le (hcs.trans hsq_le)).trans_eq
    (Real.sqrt_sq (div_nonneg hK_nn (Real.sqrt_nonneg _)))

private lemma measureReal_avg_sub_mean_ge_le {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) {n : ℕ}
    (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) (hg : ∀ a, |g a| ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ μ).real
      {ω : Fin n → α | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ≤
      1 / ((n : ℝ) * η ^ 2) := by
  let _ := Fintype.ofFinite α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P₀ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let f : (Fin n → α) → ℝ := fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2
  have hvar_le : Var[g; μ] ≤ 1 := by
    rw [variance_eq_sub MemLp.of_discrete]
    have hsq : ∫ a, (g ^ 2) a ∂μ ≤ 1 := by
      calc ∫ a, (g ^ 2) a ∂μ ≤ ∫ _ : α, (1 : ℝ) ∂μ :=
            integral_mono Integrable.of_finite (integrable_const _) fun a ↦ by
              simpa [Pi.pow_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg a) 2
        _ = 1 := by simp
    linarith [sq_nonneg (∫ a, g a ∂μ)]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P₀) (f := f)
    (ae_of_all _ fun _ ↦ sq_nonneg _) Integrable.of_finite (η ^ 2)
  rw [pi_avg_sub_mean_sq_integral' μ g hn] at hmk
  have hsub : {ω : Fin n → α | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ⊆
      {ω : Fin n → α | η ^ 2 ≤ f ω} := fun ω hω ↦ by
    change η ^ 2 ≤ _
    simpa only [f, sq_abs] using pow_le_pow_left₀ hη.le hω 2
  have hmono : η ^ 2 * P₀.real {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ≤
      1 / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg η)).trans
      (hmk.trans (div_le_div_of_nonneg_right hvar_le hn_pos.le))
  rw [← div_div]
  change P₀.real {ω : Fin n → α | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ≤ _
  exact (le_div_iff₀' (sq_pos_of_pos hη)).mpr hmono

private lemma norm_reparam_inv_smul_lt {d m' n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) {δ c : ℝ}
    (hδ : 0 < δ) {P : Matrix (Fin m') (Fin d) ℝ} {h : EuclideanSpace ℝ (Fin d)}
    (hh : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c)
    (hgt : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (freqReparamMat P)⁻¹‖ * c / freqR0 d δ < √(n : ℝ)) :
    ‖(freqReparamMat P)⁻¹.toEuclideanLin ((√(n : ℝ))⁻¹ • h)‖ < freqR0 d δ := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hr0 : 0 < freqR0 d δ := freqR0_pos hd hδ
  have hc_h : ‖h‖ ≤ c := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
  have hlin : ‖(freqReparamMat P)⁻¹.toEuclideanLin h‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (freqReparamMat P)⁻¹‖ * c := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_left hc_h (norm_nonneg _))
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn, inv_mul_lt_iff₀ hsn]
  exact hlin.trans_lt ((div_lt_iff₀ hr0).mp hgt)

private lemma uniform_taylor_remainder_eventually_le {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 ≤ c) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c,
      1 ≤ n ∧
      ‖(freqReparamMat P)⁻¹.toEuclideanLin ((√(n : ℝ))⁻¹ • h)‖ < freqR0 d δ ∧
      ∫ O, ∑ x : Fin d, |√(n : ℝ) * (muTheta P (freqSimplexLoc hd hδ P ((√(n : ℝ))⁻¹ • h)) O x -
        avgQ0 P O x - tangentProj ((√(n : ℝ))⁻¹ • h) x)|
          ∂distResponseMeasure (isLDPMechanism_iff.mp hP_ldp).1
            (freqSimplexLoc hd hδ P ((√(n : ℝ))⁻¹ • h)) n ≤ ε₀ / 2 := by
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  let C_inv := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (freqReparamMat P)⁻¹‖
  let C_h := C_inv * c
  have hCh_nn : 0 ≤ C_h := mul_nonneg (norm_nonneg _) hc
  let K_lin := 2 * (d : ℝ) * ((d : ℝ) + 1) * C_h
  let K_u := 2 * (d : ℝ) ^ 2 * C_h
  let C_Δ := (d : ℝ) * (K_lin + 2 * (d : ℝ) * C_h * K_lin + 2 * K_u * K_lin)
  have hCΔ_nn : 0 ≤ C_Δ := by positivity
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hsqrt.eventually_gt_atTop (C_h / freqR0 d δ),
    hsqrt.eventually_ge_atTop (2 * C_Δ / ε₀)] with n hn1 hr0 hdel
  intro h hh
  have hs' := norm_reparam_inv_smul_lt hd hn1 hδ hh hr0
  refine ⟨hn1, hs', ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let s := (√(n : ℝ))⁻¹ • h
  let s' := (freqReparamMat P)⁻¹.toEuclideanLin s
  let h' := (freqReparamMat P)⁻¹.toEuclideanLin h
  let θ := freqSimplexLoc hd hδ P s
  let μ := distResponseMeasure hP θ n
  let p_θ : Measure (Fin m') := categoricalMeasure (pushSimplex hP θ)
  have hh'_le : ‖h'‖ ≤ C_h := by
    rw [show h' = Matrix.toEuclideanCLM (𝕜 := ℝ) (freqReparamMat P)⁻¹ h from
      (Matrix.toEuclideanCLM_apply _ h).symm]
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hh)
        (norm_nonneg _))
  have hlin_bd (o : Fin m') (x : Fin d) : |linTerm P o h' x| ≤ K_lin :=
    (abs_linTerm_le hd hP o h' x).trans (by dsimp only [K_lin]; gcongr)
  have hu_bd (o : Fin m') :
      let uo := ∑ y : Fin d, wObsP P o y * tangentProj s' y
      |uo / (1 + uo)| ≤ 2 * K_u / √(n : ℝ) := by
    intro uo
    obtain ⟨hu_half, _⟩ := condProb_sub_q0_exact hd hP hδ hn1 h hs' o ⟨0, by omega⟩
    have h1u_pos : 0 < 1 + uo := by linarith
    have hs'_eq : s' = (√(n : ℝ))⁻¹ • h' := by dsimp only [s', s, h']; rw [map_smul]
    have hu_eq : uo = (√(n : ℝ))⁻¹ * ∑ y : Fin d, wObsP P o y * tangentProj h' y := by
      dsimp only [uo]
      simp_rw [hs'_eq, tangentProj_smul, show ∀ y, wObsP P o y * ((√(n : ℝ))⁻¹ * tangentProj h' y) =
        (√(n : ℝ))⁻¹ * (wObsP P o y * tangentProj h' y) from fun y ↦ by ring, ← Finset.mul_sum]
    have hu_abs : |uo| ≤ K_u / √(n : ℝ) := by
      rw [hu_eq, abs_mul, abs_inv, abs_of_pos hsn_pos, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hsn_pos.le
      calc |∑ y : Fin d, wObsP P o y * tangentProj h' y|
          ≤ ∑ y : Fin d, |wObsP P o y * tangentProj h' y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Fin d, (d : ℝ) * (2 * C_h) := Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_wObsP_le hd hP o y)
              ((abs_tangentProj_le hd h' y).trans (by linarith)) (abs_nonneg _) (by positivity)
        _ = K_u := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [K_u]; ring
    rw [abs_div, abs_of_pos h1u_pos, div_le_iff₀ h1u_pos]
    calc |uo| ≤ K_u / √(n : ℝ) := hu_abs
      _ = (2 * K_u / √(n : ℝ)) * (1 / 2) := by ring
      _ ≤ (2 * K_u / √(n : ℝ)) * (1 + uo) :=
        mul_le_mul_of_nonneg_left hu_half (by positivity)
  have hp_diff : ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| ≤
      2 * (d : ℝ) * C_h / √(n : ℝ) :=
    (pushSimplex_sub_avgRowVec_sum hd hP hδ hn1 h hs').trans (by gcongr)
  have hx_bd (x : Fin d) :
      ∫ O, |√(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x)| ∂μ ≤
        (K_lin + 2 * (d : ℝ) * C_h * K_lin + 2 * K_u * K_lin) / √(n : ℝ) := by
    let g := fun o : Fin m' ↦ linTerm P o h' x
    have hmean_g : ∫ o, g o ∂p_θ = ∑ o : Fin m', ((pushSimplex hP θ).weights o : ℝ) * g o := by
      rw [integral_categoricalMeasure]; simp [smul_eq_mul]
    have hdecomp (O : Fin n → Fin m') :
        √(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x) =
          ((n : ℝ)⁻¹ * ∑ i : Fin n, g (O i) - ∫ o, g o ∂p_θ) +
            (∫ o, g o ∂p_θ - ∑ o : Fin m', avgRowVec P o * g o) -
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              ((∑ y : Fin d, wObsP P (O i) y * tangentProj s' y) /
                (1 + ∑ y : Fin d, wObsP P (O i) y * tangentProj s' y)) * g (O i) := by
      have htan : tangentProj s x = (√(n : ℝ))⁻¹ * tangentProj h x := tangentProj_smul _ h x
      have hsum_lin : ∑ o : Fin m', avgRowVec P o * g o = tangentProj h x :=
        sum_avgRowVec_mul_linTerm hd hε hP_ldp hInj h x
      have h1 : √(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, √(n : ℝ) * (condProb P θ (O i) x - q0 P (O i) x) -
            tangentProj h x := by
        dsimp only [muTheta, avgQ0]
        rw [htan, ← mul_sub, ← Finset.sum_sub_distrib]
        have hsn_inv : √(n : ℝ) * (√(n : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hsn_pos.ne'
        calc √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (condProb P θ (O i) x - q0 P (O i) x) -
              (√(n : ℝ))⁻¹ * tangentProj h x)
            = (n : ℝ)⁻¹ * ∑ i : Fin n, √(n : ℝ) * (condProb P θ (O i) x - q0 P (O i) x) -
                (√(n : ℝ) * (√(n : ℝ))⁻¹) * tangentProj h x := by
              rw [mul_sub, ← mul_assoc, mul_comm √(n : ℝ) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
              ring
          _ = _ := by rw [hsn_inv, one_mul]
      have h2 : ∑ i : Fin n, √(n : ℝ) * (condProb P θ (O i) x - q0 P (O i) x) =
          ∑ i : Fin n, (g (O i) - ((∑ y : Fin d, wObsP P (O i) y * tangentProj s' y) /
            (1 + ∑ y : Fin d, wObsP P (O i) y * tangentProj s' y)) * g (O i)) :=
        Finset.sum_congr rfl fun i _ ↦ (condProb_sub_q0_exact hd hP hδ hn1 h hs' (O i) x).2
      rw [h1, h2, Finset.sum_sub_distrib, mul_sub, hsum_lin]
      ring
    have htri (O : Fin n → Fin m') :
        |√(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x)| ≤
          |(n : ℝ)⁻¹ * ∑ i : Fin n, g (O i) - ∫ o, g o ∂p_θ| +
            |∫ o, g o ∂p_θ - ∑ o : Fin m', avgRowVec P o * g o| +
            2 * K_u * K_lin / √(n : ℝ) := by
      rw [hdecomp O]
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul, abs_inv, abs_of_pos hn_pos]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((∑ y, wObsP P (O i) y * tangentProj s' y) /
            (1 + ∑ y, wObsP P (O i) y * tangentProj s' y)) * g (O i)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * K_u / √(n : ℝ)) * K_lin := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr hn_pos.le)
            rw [abs_mul]
            exact mul_le_mul (hu_bd (O i)) (hlin_bd (O i) x) (abs_nonneg _) (by positivity)
        _ = 2 * K_u * K_lin / √(n : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn_pos.ne', one_mul]
            ring
    have hp1 : ∫ O, |(n : ℝ)⁻¹ * ∑ i : Fin n, g (O i) - ∫ o, g o ∂p_θ| ∂μ ≤ K_lin / √(n : ℝ) := by
      have hμ_eq : μ = Measure.pi fun _ : Fin n ↦ p_θ := by
        rw [show μ = distResponseMeasure hP θ n from rfl, distResponseMeasure_def,
          sampleMeasure_def]
      rw [hμ_eq]
      exact pi_avg_sub_mean_abs_integral_le p_θ g hn1 (by positivity) fun o ↦ hlin_bd o x
    have hp2 : |∫ o, g o ∂p_θ - ∑ o : Fin m', avgRowVec P o * g o| ≤
        2 * (d : ℝ) * C_h * K_lin / √(n : ℝ) := by
      rw [hmean_g, ← Finset.sum_sub_distrib]
      calc |∑ o : Fin m', (((pushSimplex hP θ).weights o : ℝ) * g o - avgRowVec P o * g o)|
          ≤ ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| * |g o| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ ↦ ?_)
            rw [← sub_mul, abs_mul]
        _ ≤ ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| * K_lin :=
            Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hlin_bd o x) (abs_nonneg _)
        _ = (∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o|) * K_lin :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * (d : ℝ) * C_h / √(n : ℝ)) * K_lin :=
            mul_le_mul_of_nonneg_right hp_diff (by positivity)
        _ = 2 * (d : ℝ) * C_h * K_lin / √(n : ℝ) := by ring
    calc ∫ O, |√(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x)| ∂μ
        ≤ ∫ O, (|(n : ℝ)⁻¹ * ∑ i : Fin n, g (O i) - ∫ o, g o ∂p_θ| +
            |∫ o, g o ∂p_θ - ∑ o : Fin m', avgRowVec P o * g o| +
            2 * K_u * K_lin / √(n : ℝ)) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite htri
      _ = (∫ O, |(n : ℝ)⁻¹ * ∑ i : Fin n, g (O i) - ∫ o, g o ∂p_θ| ∂μ) +
            |∫ o, g o ∂p_θ - ∑ o : Fin m', avgRowVec P o * g o| +
            2 * K_u * K_lin / √(n : ℝ) := by
          simp only [integral_add Integrable.of_finite (integrable_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ ≤ K_lin / √(n : ℝ) + 2 * (d : ℝ) * C_h * K_lin / √(n : ℝ) +
            2 * K_u * K_lin / √(n : ℝ) := by linarith
      _ = (K_lin + 2 * (d : ℝ) * C_h * K_lin + 2 * K_u * K_lin) / √(n : ℝ) := by ring
  calc ∫ O, ∑ x : Fin d, |√(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x)| ∂μ
      = ∑ x : Fin d, ∫ O, |√(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x)| ∂μ :=
        MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
    _ ≤ ∑ _x : Fin d, (K_lin + 2 * (d : ℝ) * C_h * K_lin + 2 * K_u * K_lin) / √(n : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ hx_bd x
    _ = C_Δ / √(n : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ε₀ / 2 := by
        rw [div_le_iff₀ hsn_pos]
        have h2 := (div_le_iff₀ hε₀).mp hdel
        linarith

private lemma bad_event_measure_eventually_le {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    {P : Matrix (Fin m') (Fin d) ℝ}
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 ≤ c)
    (M : ℕ) (δ_v : Fin d → ℝ) (hδ_v : ∀ x, 0 < δ_v x) (v : Fin d → ℝ≥0)
    (hv : ∀ x, (v x : ℝ) = 1 / (d : ℝ) - fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x /
      (d : ℝ) ^ 2)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c,
      let θ := freqSimplexLoc hd hδ P ((√(n : ℝ))⁻¹ • h)
      (M : ℝ) * (distResponseMeasure (isLDPMechanism_iff.mp hP_ldp).1 θ n).real
        {O : Fin n → Fin m' | ∀ x : Fin d, |(n : ℝ)⁻¹ * ∑ i : Fin n,
          condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)| ≤ δ_v x}ᶜ ≤ ε₀ / 2 := by
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  let C_inv := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (freqReparamMat P)⁻¹‖
  let C_h := C_inv * c
  have hCh_nn : 0 ≤ C_h := mul_nonneg (norm_nonneg _) hc
  let K_lin := 2 * (d : ℝ) * ((d : ℝ) + 1) * C_h
  let C_g := 2 * K_lin + 2 * (d : ℝ) * C_h
  let x₀ : Fin d := ⟨0, by omega⟩
  let δ_min := Finset.univ.inf' ⟨x₀, Finset.mem_univ x₀⟩ δ_v
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun x _ ↦ hδ_v x
  have hδ_min_le (x : Fin d) : δ_min ≤ δ_v x := Finset.inf'_le _ (Finset.mem_univ x)
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hsqrt.eventually_gt_atTop (C_h / freqR0 d δ),
    hsqrt.eventually_ge_atTop (2 * C_g / δ_min),
    eventually_gt_atTop (Nat.ceil (2 * (M : ℝ) * (d : ℝ) / (ε₀ * (δ_min / 2) ^ 2)))]
    with n hn1 hr0 hcg hn_cheb
  intro h hh θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs' := norm_reparam_inv_smul_lt hd hn1 hδ hh hr0
  let s := (√(n : ℝ))⁻¹ • h
  let h' := (freqReparamMat P)⁻¹.toEuclideanLin h
  let μ := distResponseMeasure hP θ n
  let p_θ : Measure (Fin m') := categoricalMeasure (pushSimplex hP θ)
  have hh'_le : ‖h'‖ ≤ C_h := by
    rw [show h' = Matrix.toEuclideanCLM (𝕜 := ℝ) (freqReparamMat P)⁻¹ h from
      (Matrix.toEuclideanCLM_apply _ h).symm]
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hh)
        (norm_nonneg _))
  have hcp_diff (o : Fin m') (x : Fin d) :
      |condProb P θ o x - q0 P o x| ≤ 2 * K_lin / √(n : ℝ) :=
    (abs_condProb_sub_q0_le hd hP hδ hn1 h hs' o x).trans (by dsimp only [K_lin]; gcongr)
  have hp_diff : ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| ≤
      2 * (d : ℝ) * C_h / √(n : ℝ) :=
    (pushSimplex_sub_avgRowVec_sum hd hP hδ hn1 h hs').trans (by gcongr)
  have hgx_bds (x : Fin d) (o : Fin m') : 0 ≤ gx P x o ∧ gx P x o ≤ 1 := by
    obtain ⟨hq0, hq1⟩ := q0_bounds hd hP o x
    dsimp only [gx]
    exact ⟨mul_nonneg hq0 (sub_nonneg.mpr hq1), by nlinarith⟩
  have hcoord_bad (x : Fin d) :
      μ.real {O : Fin n → Fin m' | δ_v x < |(n : ℝ)⁻¹ * ∑ i : Fin n,
        condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)|} ≤
        1 / ((n : ℝ) * (δ_min / 2) ^ 2) := by
    have hv_eq : (v x : ℝ) = ∑ o : Fin m', avgRowVec P o * gx P x o :=
      (hv x).trans (sum_avgRowVec_mul_q0_var hd hP x).symm
    have hmean_gx : ∫ o, gx P x o ∂p_θ = ∑ o : Fin m', ((pushSimplex hP θ).weights o : ℝ) *
        gx P x o := by
      rw [integral_categoricalMeasure]; simp [smul_eq_mul]
    have hmean_diff : |∫ o, gx P x o ∂p_θ - (v x : ℝ)| ≤ 2 * (d : ℝ) * C_h / √(n : ℝ) := by
      rw [hmean_gx, hv_eq, ← Finset.sum_sub_distrib]
      calc |∑ o : Fin m', (((pushSimplex hP θ).weights o : ℝ) * gx P x o -
            avgRowVec P o * gx P x o)|
          ≤ ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| * |gx P x o| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ ↦ ?_)
            rw [← sub_mul, abs_mul]
        _ ≤ ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| * 1 :=
            Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [(hgx_bds x o).1], (hgx_bds x o).2⟩) (abs_nonneg _)
        _ = ∑ o : Fin m', |((pushSimplex hP θ).weights o : ℝ) - avgRowVec P o| := by simp
        _ ≤ 2 * (d : ℝ) * C_h / √(n : ℝ) := hp_diff
    have hg_diff (o : Fin m') :
        |condProb P θ o x * (1 - condProb P θ o x) - gx P x o| ≤ 2 * K_lin / √(n : ℝ) := by
      have hid : condProb P θ o x * (1 - condProb P θ o x) - gx P x o =
          (condProb P θ o x - q0 P o x) * (1 - condProb P θ o x - q0 P o x) := by
        dsimp only [gx]; ring
      have hc0 := condProb_nonneg hP θ o x
      have hc1 := condProb_le_one hd hP θ o x
      obtain ⟨hq0, hq1⟩ := q0_bounds hd hP o x
      have hfac : |1 - condProb P θ o x - q0 P o x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hid, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hfac).trans (hcp_diff o x)
    have hcg_le : C_g / √(n : ℝ) ≤ δ_min / 2 := by
      rw [div_le_iff₀ hsn_pos]
      have h2 := (div_le_iff₀ hδ_min_pos).mp hcg
      linarith
    have hsub : {O : Fin n → Fin m' | δ_v x < |(n : ℝ)⁻¹ * ∑ i : Fin n,
        condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)|} ⊆
        {O : Fin n → Fin m' | δ_min / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, gx P x (O i) -
          ∫ o, gx P x o ∂p_θ|} := by
      intro O hO
      simp only [Set.mem_ofPred_eq] at hO ⊢
      have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n,
          condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ) =
          ((n : ℝ)⁻¹ * ∑ i : Fin n, gx P x (O i) - ∫ o, gx P x o ∂p_θ) +
            ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (condProb P θ (O i) x * (1 - condProb P θ (O i) x) - gx P x (O i))) +
            (∫ o, gx P x o ∂p_θ - (v x : ℝ)) := by
        simp only [Finset.sum_sub_distrib, mul_sub]
        ring
      have hdiff_bd : |(n : ℝ)⁻¹ * ∑ i : Fin n,
          (condProb P θ (O i) x * (1 - condProb P θ (O i) x) - gx P x (O i))| ≤
          2 * K_lin / √(n : ℝ) := by
        rw [abs_mul, abs_inv, abs_of_pos hn_pos]
        calc (n : ℝ)⁻¹ * |∑ i : Fin n,
              (condProb P θ (O i) x * (1 - condProb P θ (O i) x) - gx P x (O i))|
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * K_lin / √(n : ℝ)) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ hg_diff (O i))) (inv_nonneg.mpr hn_pos.le)
          _ = 2 * K_lin / √(n : ℝ) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hn_pos.ne', one_mul]
      have htri : |(n : ℝ)⁻¹ * ∑ i : Fin n,
          condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)| ≤
          |(n : ℝ)⁻¹ * ∑ i : Fin n, gx P x (O i) - ∫ o, gx P x o ∂p_θ| +
            C_g / √(n : ℝ) := by
        rw [hsplit]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        have hCg_eq : C_g / √(n : ℝ) = 2 * K_lin / √(n : ℝ) + 2 * (d : ℝ) * C_h / √(n : ℝ) := by
          dsimp only [C_g]; ring
        linarith [hdiff_bd, hmean_diff, hCg_eq]
      have hmin_le := hδ_min_le x
      linarith
    have hμ_eq : μ = Measure.pi fun _ : Fin n ↦ p_θ := by
      rw [show μ = distResponseMeasure hP θ n from rfl, distResponseMeasure_def, sampleMeasure_def]
    refine (measureReal_mono hsub).trans ?_
    rw [hμ_eq]
    exact measureReal_avg_sub_mean_ge_le p_θ (gx P x) hn1 (half_pos hδ_min_pos)
      fun o ↦ abs_le.mpr ⟨by linarith [(hgx_bds x o).1], (hgx_bds x o).2⟩
  have hcompl_eq : {O : Fin n → Fin m' | ∀ x : Fin d, |(n : ℝ)⁻¹ * ∑ i : Fin n,
      condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)| ≤ δ_v x}ᶜ =
      ⋃ x ∈ (Finset.univ : Finset (Fin d)), {O : Fin n → Fin m' | δ_v x < |(n : ℝ)⁻¹ * ∑ i : Fin n,
        condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)|} := by
    ext O; simp
  have hbad_le : μ.real {O : Fin n → Fin m' | ∀ x : Fin d, |(n : ℝ)⁻¹ * ∑ i : Fin n,
      condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)| ≤ δ_v x}ᶜ ≤
      (d : ℝ) / ((n : ℝ) * (δ_min / 2) ^ 2) := by
    rw [hcompl_eq]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ x : Fin d, μ.real {O : Fin n → Fin m' | δ_v x < |(n : ℝ)⁻¹ * ∑ i : Fin n,
          condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)|}
        ≤ ∑ _x : Fin d, 1 / ((n : ℝ) * (δ_min / 2) ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ hcoord_bad x
      _ = (d : ℝ) / ((n : ℝ) * (δ_min / 2) ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
  calc (M : ℝ) * μ.real {O : Fin n → Fin m' | ∀ x : Fin d, |(n : ℝ)⁻¹ * ∑ i : Fin n,
        condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)| ≤ δ_v x}ᶜ
      ≤ (M : ℝ) * ((d : ℝ) / ((n : ℝ) * (δ_min / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hbad_le (Nat.cast_nonneg M)
    _ ≤ ε₀ / 2 := by
        have hden : 0 < (n : ℝ) * (δ_min / 2) ^ 2 :=
          mul_pos hn_pos (sq_pos_of_pos (half_pos hδ_min_pos))
        have hceil : 2 * (M : ℝ) * (d : ℝ) / (ε₀ * (δ_min / 2) ^ 2) < (n : ℝ) := by
          have h1 : (Nat.ceil (2 * (M : ℝ) * (d : ℝ) / (ε₀ * (δ_min / 2) ^ 2)) : ℝ) < (n : ℝ) :=
            by exact_mod_cast hn_cheb
          exact (Nat.le_ceil _).trans_lt h1
        have hmul := (div_lt_iff₀ (mul_pos hε₀ (sq_pos_of_pos (half_pos hδ_min_pos)))).mp hceil
        rw [← mul_div_assoc, div_le_div_iff₀ hden zero_lt_two]
        nlinarith

end UniformTaylorAndVariance

section LocalMinimaxUpperAndLimit

private noncomputable def freqEstShift {d m' n : ℕ} (P : Matrix (Fin m') (Fin d) ℝ)
    (est : (Fin n → Fin m') → Fin d → ℝ) (δ : ℝ) (ω : Fin n → Fin m' × Bool) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun x ↦
    (est (fun i ↦ (ω i).1) x - avgQ0 P (fun i ↦ (ω i).1) x) +
      δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sgn (ω i).2)

private lemma rademacher_term_le {d m' n : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (hn : 1 ≤ n)
    {s : EuclideanSpace ℝ (Fin d)}
    (hs' : ‖(freqReparamMat P)⁻¹.toEuclideanLin s‖ < freqR0 d δ) :
    let s' := (freqReparamMat P)⁻¹.toEuclideanLin s
    let rad : (Fin n → Fin m' × Bool) → Fin n → Bool := fun ω i ↦ (ω i).2
    let Z : (Fin n → Bool) → ℝ := fun B ↦ δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sgn (B i)) - sBar s'
    ∫ ω, (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) ∂(freqLanMeas hd hP hδ n s) ≤ (d : ℝ) * δ := by
  intro s' rad Z
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let μ := freqLanMeas hd hP hδ n s
  let ν := categoricalMeasure (freqRadSimplex hd hδ P s)
  let μ_rad : Measure (Fin n → Bool) := Measure.pi fun _ ↦ ν
  have hν_mean : ∫ b : Bool, sgn b ∂ν = sBar s' / δ := by
    rw [integral_categoricalMeasure, Fintype.sum_bool,
      freqRadSimplex_weights_of_lt hd hδ P hs' true,
      freqRadSimplex_weights_of_lt hd hδ P hs' false]
    simp [sgn]
    ring
  have hZ_abs : ∫ B, |Z B| ∂μ_rad ≤ δ / √(n : ℝ) := by
    have hZ_eq (B : Fin n → Bool) :
        Z B = δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sgn (B i) - ∫ b, sgn b ∂ν) := by
      dsimp only [Z]
      rw [hν_mean]
      field_simp [hδ.ne']
    have hpt (B : Fin n → Bool) :
        |Z B| = δ * |(n : ℝ)⁻¹ * ∑ i : Fin n, sgn (B i) - ∫ b, sgn b ∂ν| := by
      rw [hZ_eq B, abs_mul, abs_of_pos hδ]
    simp_rw [hpt, integral_const_mul]
    have hsgn_bd (b : Bool) : |sgn b| ≤ 1 := by cases b <;> simp [sgn]
    calc δ * ∫ B, |(n : ℝ)⁻¹ * ∑ i : Fin n, sgn (B i) - ∫ b, sgn b ∂ν| ∂μ_rad
        ≤ δ * (1 / √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (pi_avg_sub_mean_abs_integral_le ν sgn hn zero_le_one hsgn_bd) hδ.le
      _ = δ / √(n : ℝ) := mul_one_div _ _
  have hmap : μ.map rad = μ_rad := freqLanMeas_map_snd_eq hd hP hδ n s
  rw [integral_const_mul, integral_const_mul,
    show ∫ ω, |Z (rad ω)| ∂μ = ∫ B, |Z B| ∂μ_rad by
      rw [← hmap, integral_map (measurable_of_finite rad).aemeasurable Integrable.of_finite.1]]
  calc (d : ℝ) * (√(n : ℝ) * ∫ B, |Z B| ∂μ_rad)
      ≤ (d : ℝ) * (√(n : ℝ) * (δ / √(n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_abs hsn_pos.le) (by positivity)
    _ = (d : ℝ) * δ := by field_simp [hsn_pos.ne']

private lemma truncated_risk_eventually_le {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (hInj : Function.Injective P.mulVec) {δ : ℝ} (hδ : 0 < δ)
    (est : (n : ℕ) → (Fin n → Fin m') → Fin d → ℝ) (M : ℕ) (v : Fin d → ℝ≥0)
    (hv : ∀ x, 0 < (v x : ℝ) ∧
      (v x : ℝ) = 1 / (d : ℝ) - fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x / (d : ℝ) ^ 2)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : ℝ} (hc : 0 ≤ c) :
    let hP := (isLDPMechanism_iff.mp hP_ldp).1
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ x : Fin d, gaussianAbsLoss (v x) (z x)
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) c,
      ∫ ω, min (M : ℝ) (W (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + (√(n : ℝ))⁻¹ • h))))
        ∂(freqLanMeas hd hP hδ n (0 + (√(n : ℝ))⁻¹ • h)) ≤
        √(n : ℝ) * worstFreqL1Loss hP (est n) + ((d : ℝ) * ε₀ + (d : ℝ) * δ + ε₀) := by
  intro hP W
  have hex (x : Fin d) := indicatorAvg_integral_abs_sub_ge (hv := (hv x).1) hε₀
  let δ_v : Fin d → ℝ := fun x ↦ (hex x).choose
  let N₁ : Fin d → ℕ := fun x ↦ (hex x).choose_spec.choose
  have hδ_v (x : Fin d) : 0 < δ_v x := (hex x).choose_spec.choose_spec.1
  let N_max : ℕ := Finset.univ.sup N₁
  filter_upwards [eventually_ge_atTop N_max,
    uniform_taylor_remainder_eventually_le hd hε hP_ldp hInj hδ hc hε₀,
    bad_event_measure_eventually_le hd hP_ldp hδ hc M δ_v hδ_v v (fun x ↦ (hv x).2) hε₀]
    with n hnN htaylor hbad h hh
  obtain ⟨hn1, hs', htaylor_h⟩ := htaylor h hh
  have hbad_h := hbad h hh
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let s := (√(n : ℝ))⁻¹ • h
  let s' := (freqReparamMat P)⁻¹.toEuclideanLin s
  let θ := freqSimplexLoc hd hδ P s
  let μ := freqLanMeas hd hP hδ n s
  let ν := distResponseMeasure hP θ n
  let obs : (Fin n → Fin m' × Bool) → Fin n → Fin m' := fun ω i ↦ (ω i).1
  let rad : (Fin n → Fin m' × Bool) → Fin n → Bool := fun ω i ↦ (ω i).2
  let u : (Fin n → Fin m') → EuclideanSpace ℝ (Fin d) := fun O ↦
    WithLp.toLp 2 fun x ↦ √(n : ℝ) * (est n O x - muTheta P θ O x)
  let Δ_n (O : Fin n → Fin m') (x : Fin d) : ℝ :=
    √(n : ℝ) * (muTheta P θ O x - avgQ0 P O x - tangentProj s x)
  let Z (B : Fin n → Bool) : ℝ := δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sgn (B i)) - sBar s'
  have hsbar_eq : sBar s' = sBar s := freqSBar_reparam hd hε hP_ldp hInj s
  have hpt (ω : Fin n → Fin m' × Bool) :
      min (M : ℝ) (W (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s)))) ≤
        min (M : ℝ) (W (u (obs ω))) + ∑ x : Fin d, |Δ_n (obs ω) x| +
          (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) := by
    have hcoord (x : Fin d) :
        (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s))) x - u (obs ω) x =
          Δ_n (obs ω) x + √(n : ℝ) * Z (rad ω) := by
      simp only [zero_add, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, freqEstShift, u,
        Δ_n, Z, obs, rad, tangentProj_def, hsbar_eq]
      ring
    have hW_le : W (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s))) ≤
        W (u (obs ω)) + (∑ x : Fin d, |Δ_n (obs ω) x| + (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|)) := by
      have hsum_step : W (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s))) - W (u (obs ω)) ≤
          ∑ x : Fin d, |Δ_n (obs ω) x| + (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) := by
        calc W (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s))) - W (u (obs ω))
            = ∑ x : Fin d, (gaussianAbsLoss (v x) ((√(n : ℝ) • (freqEstShift P (est n) δ ω -
                (0 + s))) x) - gaussianAbsLoss (v x) (u (obs ω) x)) :=
              (Finset.sum_sub_distrib _ _).symm
          _ ≤ ∑ x : Fin d, (|Δ_n (obs ω) x| + √(n : ℝ) * |Z (rad ω)|) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hlip := (abs_le.mp (gaussianAbsLoss_abs_sub_le (v x)
                ((√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s))) x) (u (obs ω) x))).2
              rw [hcoord x] at hlip
              calc gaussianAbsLoss (v x) ((√(n : ℝ) • (freqEstShift P (est n) δ ω -
                    (0 + s))) x) - gaussianAbsLoss (v x) (u (obs ω) x)
                  ≤ |Δ_n (obs ω) x + √(n : ℝ) * Z (rad ω)| := hlip
                _ ≤ |Δ_n (obs ω) x| + √(n : ℝ) * |Z (rad ω)| := by
                    refine (abs_add_le _ _).trans_eq ?_
                    rw [show |√(n : ℝ) * Z (rad ω)| = √(n : ℝ) * |Z (rad ω)| by
                      rw [abs_mul, abs_of_pos hsn_pos]]
          _ = ∑ x : Fin d, |Δ_n (obs ω) x| + (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      linarith
    have hB_nn : 0 ≤ ∑ x : Fin d, |Δ_n (obs ω) x| + (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    have hmin_le : min (M : ℝ) (W (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s)))) ≤
        min (M : ℝ) (W (u (obs ω))) +
          (∑ x : Fin d, |Δ_n (obs ω) x| + (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|)) := by
      rcases le_total (M : ℝ) (W (u (obs ω))) with hM | hM
      · rw [min_eq_left hM]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hB_nn)
      · rw [min_eq_right hM]
        exact (min_le_right _ _).trans hW_le
    linarith [hmin_le]
  have hint_all : ∫ ω, min (M : ℝ) (W (√(n : ℝ) • (freqEstShift P (est n) δ ω - (0 + s)))) ∂μ ≤
      ∫ ω, min (M : ℝ) (W (u (obs ω))) ∂μ +
        ∫ ω, ∑ x : Fin d, |Δ_n (obs ω) x| ∂μ +
        ∫ ω, (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) ∂μ := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite]
  have hmap_fst : μ.map obs = ν := freqLanMeas_map_fst_eq hd hP hδ n s
  have h_main : ∫ ω, min (M : ℝ) (W (u (obs ω))) ∂μ ≤
      √(n : ℝ) * worstFreqL1Loss hP (est n) + (d : ℝ) * ε₀ + ε₀ / 2 := by
    rw [show ∫ ω, min (M : ℝ) (W (u (obs ω))) ∂μ = ∫ O, min (M : ℝ) (W (u O)) ∂ν by
      rw [← hmap_fst, integral_map (measurable_of_finite obs).aemeasurable Integrable.of_finite.1]]
    let G : Set (Fin n → Fin m') :=
      {O : Fin n → Fin m' | ∀ x : Fin d, |(n : ℝ)⁻¹ * ∑ i : Fin n,
        condProb P θ (O i) x * (1 - condProb P θ (O i) x) - (v x : ℝ)| ≤ δ_v x}
    let B (O : Fin n → Fin m') : ℝ :=
      (∑ x : Fin d, ∫ X, √(n : ℝ) * |est n O x - empiricalFreq X x| ∂condClientMeas hd hP θ O) +
        (d : ℝ) * ε₀
    let bad (O : Fin n → Fin m') : ℝ := Gᶜ.indicator (fun _ ↦ (M : ℝ)) O
    have hB_nn (O : Fin n → Fin m') : 0 ≤ B O :=
      add_nonneg (Finset.sum_nonneg fun x _ ↦ integral_nonneg fun X ↦ by positivity)
        (by positivity)
    have hG_le (O : Fin n → Fin m') (hO : O ∈ G) : min (M : ℝ) (W (u O)) ≤ B O := by
      refine (min_le_right _ _).trans ?_
      have hx_le (x : Fin d) : gaussianAbsLoss (v x) (u O x) ≤
          (∫ X, √(n : ℝ) * |est n O x - empiricalFreq X x| ∂condClientMeas hd hP θ O) + ε₀ := by
        let μ_c : Fin n → Measure (Fin d) := fun i ↦ categoricalMeasure (condSimplex hd hP θ (O i))
        have hμ_sing (i : Fin n) : (μ_c i).real {x} = condProb P θ (O i) x := by
          dsimp only [μ_c]
          rw [categoricalMeasure_real_singleton, condSimplex_weights]
        have hclose : |(n : ℝ)⁻¹ * ∑ i : Fin n, (μ_c i).real {x} * (1 - (μ_c i).real {x}) -
            (v x : ℝ)| ≤ δ_v x := by
          simpa only [hμ_sing] using hO x
        have hN_le : N₁ x ≤ n := (Finset.le_sup (Finset.mem_univ x)).trans hnN
        have hbe_x := (hex x).choose_spec.choose_spec.2.2 x hN_le μ_c hclose (u O x)
        have heq_int : (∫ X : Fin n → Fin d, |u O x - (√(n : ℝ))⁻¹ * ∑ i : Fin n,
            ((if X i = x then (1 : ℝ) else 0) - (μ_c i).real {x})| ∂Measure.pi μ_c) =
            ∫ X, √(n : ℝ) * |est n O x - empiricalFreq X x| ∂condClientMeas hd hP θ O := by
          change ∫ X, |u O x - (√(n : ℝ))⁻¹ * ∑ i : Fin n,
              ((if X i = x then (1 : ℝ) else 0) - (μ_c i).real {x})| ∂condClientMeas hd hP θ O = _
          refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
          have hrew : u O x - (√(n : ℝ))⁻¹ * ∑ i : Fin n,
              ((if X i = x then (1 : ℝ) else 0) - (μ_c i).real {x}) =
              √(n : ℝ) * (est n O x - empiricalFreq X x) := by
            simp_rw [hμ_sing, Finset.sum_sub_distrib, mul_sub]
            have hinv_sqrt : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
              field_simp [hsn_pos.ne', hn_pos.ne']
              rw [Real.sq_sqrt hn_pos.le]
            have hemp : (√(n : ℝ))⁻¹ * ∑ i : Fin n, (if X i = x then (1 : ℝ) else 0) =
                √(n : ℝ) * empiricalFreq X x := by
              rw [empiricalFreq_apply, Finset.sum_boole, hinv_sqrt, div_eq_inv_mul]
              ring
            have hmu_eq : (√(n : ℝ))⁻¹ * ∑ i : Fin n, condProb P θ (O i) x =
                √(n : ℝ) * muTheta P θ O x := by
              dsimp only [muTheta]
              rw [hinv_sqrt]
              ring
            rw [hemp, hmu_eq]
            dsimp only [u]
            ring
          dsimp only
          rw [hrew, abs_mul, abs_of_pos hsn_pos]
        linarith [hbe_x, heq_int]
      calc W (u O) = ∑ x : Fin d, gaussianAbsLoss (v x) (u O x) := rfl
        _ ≤ ∑ x : Fin d, ((∫ X, √(n : ℝ) * |est n O x - empiricalFreq X x|
              ∂condClientMeas hd hP θ O) + ε₀) := Finset.sum_le_sum fun x _ ↦ hx_le x
        _ = B O := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hpt_O (O : Fin n → Fin m') : min (M : ℝ) (W (u O)) ≤ B O + bad O := by
      by_cases hO : O ∈ G
      · have hbad0 : bad O = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hO) _
        linarith [hG_le O hO]
      · have hbadM : bad O = (M : ℝ) := Set.indicator_of_mem (Set.mem_compl hO) _
        linarith [min_le_left (M : ℝ) (W (u O)), hB_nn O]
    have hB_int : ∫ O, B O ∂ν ≤ √(n : ℝ) * worstFreqL1Loss hP (est n) + (d : ℝ) * ε₀ := by
      have hrew : ∫ O, B O ∂ν =
          √(n : ℝ) * ∫ O, (∑ x : Fin d, ∫ X, |est n O x - empiricalFreq X x|
            ∂condClientMeas hd hP θ O) ∂ν + (d : ℝ) * ε₀ := by
        have hptB (O : Fin n → Fin m') : B O =
            √(n : ℝ) * (∑ x : Fin d, ∫ X, |est n O x - empiricalFreq X x|
              ∂condClientMeas hd hP θ O) + (d : ℝ) * ε₀ := by
          dsimp only [B]
          simp_rw [integral_const_mul, ← Finset.mul_sum]
        simp_rw [hptB]
        rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left
        (sum_integral_condClientMeas_le_worstFreqL1Loss hd hP θ (est n)) hsn_pos.le
      linarith
    have hbad_int : ∫ O, bad O ∂ν ≤ ε₀ / 2 := by
      dsimp only [bad]
      rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_comm]
      exact hbad_h
    calc ∫ O, min (M : ℝ) (W (u O)) ∂ν
        ≤ ∫ O, (B O + bad O) ∂ν := integral_mono Integrable.of_finite Integrable.of_finite hpt_O
      _ = ∫ O, B O ∂ν + ∫ O, bad O ∂ν := integral_add Integrable.of_finite Integrable.of_finite
      _ ≤ √(n : ℝ) * worstFreqL1Loss hP (est n) + (d : ℝ) * ε₀ + ε₀ / 2 := by linarith
  have h_tay : ∫ ω, ∑ x : Fin d, |Δ_n (obs ω) x| ∂μ ≤ ε₀ / 2 := by
    rw [show ∫ ω, ∑ x : Fin d, |Δ_n (obs ω) x| ∂μ = ∫ O, ∑ x : Fin d, |Δ_n O x| ∂ν by
      rw [← hmap_fst, integral_map (measurable_of_finite obs).aemeasurable Integrable.of_finite.1]]
    exact htaylor_h
  have h_rad : ∫ ω, (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) ∂μ ≤ (d : ℝ) * δ :=
    rademacher_term_le hd hP hδ hn1 hs'
  rw [show freqLanMeas hd hP hδ n (0 + (√(n : ℝ))⁻¹ • h) = μ by rw [zero_add]]
  linarith

private lemma injective_freq_lower_bound_of_delta {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε) (hInj : Function.Injective P.mulVec)
    (est : (n : ℕ) → (Fin n → Fin m') → Fin d → ℝ) {δ ε₀ : ℝ} (hδ : 0 < δ)
    (hε₀ : 0 < ε₀) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    let hP := (isLDPMechanism_iff.mp hP_ldp).1
    ENNReal.ofReal (∑ x : Fin d, √(2 * (A⁻¹ x x - 1 / (d : ℝ)) / Real.pi)) ≤
      (Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hP (est n))) +
        ENNReal.ofReal (((d : ℝ) + 3) * ε₀ + (d : ℝ) * δ) := by
  intro A hP
  obtain ⟨hF_pd, _, hv_prop⟩ := freqReparamFisher_posDef_and_inv hd hε hP_ldp hInj hδ
  let v : Fin d → ℝ≥0 := fun x ↦
    ⟨1 / (d : ℝ) - A x x / (d : ℝ) ^ 2, (hv_prop x).1.le⟩
  have hv (x : Fin d) : 0 < (v x : ℝ) ∧
      (v x : ℝ) = 1 / (d : ℝ) - A x x / (d : ℝ) ^ 2 := ⟨(hv_prop x).1, rfl⟩
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ x : Fin d, gaussianAbsLoss (v x) (z x)
  have hbowl : IsBowlShaped W := isBowlShaped_sum_gaussianAbsLoss v
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (freqReparamFisher P δ)⁻¹
  let T (n : ℕ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
    freqEstShift P (est n) δ ω
  have hM_bound (M : ℕ) :
      ∫⁻ z, ENNReal.ofReal (min (M : ℝ) (W z)) ∂γ ≤
        (Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hP (est n))) +
          ENNReal.ofReal (((d : ℝ) + 3) * ε₀ + (d : ℝ) * δ) := by
    have hint_k : Integrable (fun z ↦ min (M : ℝ) (W z)) γ :=
      Integrable.of_bound (measurable_const.min hbowl.measurable).aestronglyMeasurable (M : ℝ)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (hbowl.nonneg z))]
          exact min_le_left _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (Eventually.of_forall fun z ↦ le_min (Nat.cast_nonneg _) (hbowl.nonneg z))]
    let L_M := ∫ z, min (M : ℝ) (W z) ∂γ
    obtain ⟨c, hc_pos, hc_le⟩ := localAsymptoticMinimax_min_bowlShaped
      (hasLAN_freqSimplex hd hP hInj hδ) hF_pd (T := T)
      (fun _ _ ↦ (measurable_of_finite _).aemeasurable) hbowl (Nat.cast_nonneg M) hε₀
    let f : ℕ → ℝ := fun n ↦ sSup ((fun h ↦ ∫ ω, min (M : ℝ)
      (W (√(n : ℝ) • (T n ω - (0 + (√(n : ℝ))⁻¹ • h))))
        ∂(freqLanMeas hd hP hδ n (0 + (√(n : ℝ))⁻¹ • h))) '' Metric.closedBall 0 c)
    have hf_nn (n : ℕ) : 0 ≤ f n := by
      dsimp only [f]
      have hbdd : BddAbove ((fun h ↦ ∫ ω, min (M : ℝ)
          (W (√(n : ℝ) • (T n ω - (0 + (√(n : ℝ))⁻¹ • h))))
            ∂(freqLanMeas hd hP hδ n (0 + (√(n : ℝ))⁻¹ • h))) '' Metric.closedBall 0 c) :=
        ⟨(M : ℝ), by
          rintro _ ⟨h, _, rfl⟩
          exact (integral_mono Integrable.of_finite (integrable_const _)
            fun _ ↦ min_le_left _ _).trans_eq (by simp)⟩
      exact le_trans (integral_nonneg fun _ ↦ le_min (Nat.cast_nonneg _) (hbowl.nonneg _))
        (le_csSup hbdd ⟨0, Metric.mem_closedBall_self hc_pos.le, rfl⟩)
    have hf_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop f :=
      Filter.isBoundedUnder_of ⟨0, hf_nn⟩
    have hev_lt : ∀ᶠ n : ℕ in atTop, L_M - 2 * ε₀ < f n :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hf_bdd
    have hev_up := truncated_risk_eventually_le hd hε hP_ldp hInj hδ est M v hv hε₀ hc_pos.le
    have hev_enn : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal L_M ≤
        ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hP (est n)) +
          ENNReal.ofReal (((d : ℝ) + 3) * ε₀ + (d : ℝ) * δ) := by
      filter_upwards [hev_lt, hev_up] with n hlt hup
      have hfn_le : f n ≤
          √(n : ℝ) * worstFreqL1Loss hP (est n) + ((d : ℝ) * ε₀ + (d : ℝ) * δ + ε₀) := by
        dsimp only [f]
        refine csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self hc_pos.le, rfl⟩⟩ ?_
        rintro _ ⟨h, hh, rfl⟩
        exact hup h hh
      have h0_worst : 0 ≤ worstFreqL1Loss hP (est n) := by
        let X₀ : Fin n → Fin d := fun _ ↦ ⟨0, by omega⟩
        have hf0 : 0 ≤ freqL1Loss hP (est n) X₀ := by
          rw [freqL1Loss_def]
          exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        rw [worstFreqL1Loss_def]
        exact hf0.trans (le_csSup (bddAbove_range_freqL1Loss hP (est n)) ⟨X₀, rfl⟩)
      have hreal : L_M ≤ √(n : ℝ) * worstFreqL1Loss hP (est n) +
          (((d : ℝ) + 3) * ε₀ + (d : ℝ) * δ) := by linarith
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq
        (ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) h0_worst) (by positivity))
    exact (Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top)
      hev_enn).trans_eq
      (Monotone.map_liminf_of_continuousAt
        (f := fun x : ℝ≥0∞ ↦ x + ENNReal.ofReal (((d : ℝ) + 3) * ε₀ + (d : ℝ) * δ))
        (fun _ _ h ↦ add_le_add h le_rfl)
        (fun n : ℕ ↦ ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hP (est n)))
        (continuous_id.add continuous_const).continuousAt).symm
  have hsup_eq : ∫⁻ z, ENNReal.ofReal (W z) ∂γ =
      ⨆ M : ℕ, ∫⁻ z, ENNReal.ofReal (min (M : ℝ) (W z)) ∂γ := by
    rw [← lintegral_iSup (fun M ↦ (measurable_const.min hbowl.measurable).ennreal_ofReal)
      (fun M₁ M₂ hM z ↦ ENNReal.ofReal_le_ofReal (min_le_min (by exact_mod_cast hM) le_rfl))]
    refine lintegral_congr fun z ↦ le_antisymm ?_
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
    obtain ⟨M, hM⟩ := exists_nat_ge (W z)
    exact le_iSup_of_le M (by rw [min_eq_right hM])
  have hS := hF_pd.inv.posSemidef
  have hterm (x : Fin d) : ∫⁻ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (gaussianAbsLoss (v x) (z x)) ∂γ =
      ENNReal.ofReal √(2 * (A⁻¹ x x - 1 / (d : ℝ) + δ ^ 2) / Real.pi) := by
    let ex := EuclideanSpace.single x (1 : ℝ)
    let σ_sq : ℝ≥0 := ⟨ex.ofLp ⬝ᵥ (freqReparamFisher P δ)⁻¹.mulVec ex.ofLp,
      hS.dotProduct_mulVec_nonneg ex.ofLp⟩
    have hσ_sq : (σ_sq : ℝ) = (freqReparamFisher P δ)⁻¹ x x := by
      change (PiLp.single 2 x (1 : ℝ)).ofLp ⬝ᵥ
        (freqReparamFisher P δ)⁻¹.mulVec (PiLp.single 2 x (1 : ℝ)).ofLp = _
      rw [PiLp.ofLp_single]
      simp [single_dotProduct, Matrix.mulVec_single]
    simp_rw [fun z : EuclideanSpace ℝ (Fin d) ↦ show z x = ⟪z, ex⟫ by
      rw [EuclideanSpace.inner_single_right]; simp]
    rw [← lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal (gaussianAbsLoss (v x) y))
        (g := fun z ↦ ⟪z, ex⟫)
        (continuous_gaussianAbsLoss (v x)).measurable.ennreal_ofReal (by fun_prop),
      show γ.map (fun z ↦ ⟪z, ex⟫) = gaussianReal 0 σ_sq by
        simpa [inner_zero_left] using
          ProbabilityTheory.map_inner_right_multivariateGaussian 0 ex hS,
      lintegral_gaussianAbsLoss_gaussianReal σ_sq (v x), hσ_sq]
    dsimp only [A]
    rw [show (v x : ℝ) = 1 / (d : ℝ) - fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x /
      (d : ℝ) ^ 2 from rfl, (hv_prop x).2]
  have hgauss_val : ∫⁻ z, ENNReal.ofReal (W z) ∂γ =
      ENNReal.ofReal (∑ x : Fin d, √(2 * (A⁻¹ x x - 1 / (d : ℝ) + δ ^ 2) / Real.pi)) := by
    change ∫⁻ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (∑ x : Fin d, gaussianAbsLoss (v x) (z x)) ∂γ = _
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (∑ x : Fin d, gaussianAbsLoss (v x) (z x))) =
        fun z ↦ ∑ x : Fin d, ENNReal.ofReal (gaussianAbsLoss (v x) (z x)) from
        funext fun z ↦ ENNReal.ofReal_sum_of_nonneg fun x _ ↦ gaussianAbsLoss_nonneg (v x) (z x),
      lintegral_finsetSum Finset.univ (f := fun x (z : EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (gaussianAbsLoss (v x) (z x))) fun x _ ↦
        ((continuous_gaussianAbsLoss (v x)).comp
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) x)).measurable.ennreal_ofReal]
    simp_rw [hterm, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
  have hle_gauss : ENNReal.ofReal (∑ x : Fin d, √(2 * (A⁻¹ x x - 1 / (d : ℝ)) / Real.pi)) ≤
      ∫⁻ z, ENNReal.ofReal (W z) ∂γ := by
    rw [hgauss_val]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun x _ ↦ Real.sqrt_le_sqrt ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg δ)) zero_le_two)
      Real.pi_pos.le
  exact hle_gauss.trans (hsup_eq ▸ iSup_le hM_bound)

end LocalMinimaxUpperAndLimit

/-- **General Non-Regular Asymptotic Frequency $L_1$ Lower Bound** (`arXiv:2603.11523v2`):
for any $\varepsilon$-LDP mechanism $M$ ($d \ge 2, \varepsilon > 0$) and any arbitrary (not
necessarily unbiased, linear, URP, or locally regular) estimator sequence `est`, letting
$P_{\mathrm{ext}}$ be its extremalization (`extremalizePerturb`) and
$A = \mathscr{I}_U(P_{\mathrm{ext}}, \frac{1}{d}\mathbf{1})$, either $P_{\mathrm{ext}}$ is not
column-injective and $\liminf_{n \to \infty} \sqrt{n}\,\mathcal{L}_1^{\mathrm{freq}}(\mathrm{est}_n)
= \infty$, or $P_{\mathrm{ext}}$ is column-injective and
$\sum_x \sqrt{\frac{2}{\pi}((A^{-1})_{x,x} - \frac{1}{d})} \le
\liminf_{n \to \infty} \sqrt{n}\,\mathcal{L}_1^{\mathrm{freq}}(\mathrm{est}_n)$. -/
theorem simplexLAN_worstFreqL1Loss_lower_bound {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    let Pext := extremalizePerturb (by omega : 1 ≤ d) M ε
    let A := fisherUnconstrained Pext (fun _ ↦ 1 / (d : ℝ))
    (¬ Function.Injective Pext.mulVec ∧
      (Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) = ⊤) ∨
    (Function.Injective Pext.mulVec ∧
      ENNReal.ofReal (∑ x : Fin d, √(2 * (A⁻¹ x x - 1 / (d : ℝ)) / Real.pi)) ≤
        Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) := by
  intro Pext A
  have hd1 : 1 ≤ d := by omega
  have hM_ker := (isLDPMechanism_iff.mp hM).1
  have hPext_ldp := (extremalization_exists hd1 hM hε.le).2.1
  have hPext_ker : IsDiscreteMarkovKernel (kernelOfMatrix Pext) :=
    (isLDPMechanism_iff.mp hPext_ldp).1
  let est_ext (n : ℕ) := extremalizeEstimator (est n)
  have hlim_eq : (Filter.atTop.liminf fun n : ℕ ↦
      ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hM_ker (est n))) =
      Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hPext_ker (est_ext n)) := by
    congr 1
    funext n
    rw [(extremalizeEstimator_preserves_risks hd1 hM hε.le _).2.2.2.2.1]
  by_cases hInj : Function.Injective Pext.mulVec
  · right
    refine ⟨hInj, ?_⟩
    rw [hlim_eq]
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
    let ε₀ : ℝ := (η : ℝ) / (2 * ((d : ℝ) + 3))
    let δ : ℝ := (η : ℝ) / (2 * (d : ℝ))
    have hbound := injective_freq_lower_bound_of_delta hd hε hPext_ldp hInj est_ext
      (δ := δ) (ε₀ := ε₀) (div_pos hη_pos (by positivity)) (div_pos hη_pos (by positivity))
    rwa [show ENNReal.ofReal (((d : ℝ) + 3) * ε₀ + (d : ℝ) * δ) = (η : ℝ≥0∞) by
      rw [show ((d : ℝ) + 3) * ε₀ + (d : ℝ) * δ = (η : ℝ) by
        dsimp only [ε₀, δ]
        field_simp [hd_pos.ne', (by linarith : (d : ℝ) + 3 ≠ 0)]
        ring, ENNReal.ofReal_coe_nnreal]] at hbound
  · left
    refine ⟨hInj, ?_⟩
    rw [hlim_eq]
    exact liminf_worstFreqL1Loss_eq_top_of_not_injective hd hPext_ker
      (by simpa [perturbMatrix_kernelOfMatrix] using hInj) est_ext

end Papers.arxiv_2603_11523
