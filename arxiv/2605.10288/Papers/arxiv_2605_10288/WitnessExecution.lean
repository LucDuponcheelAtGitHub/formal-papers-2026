module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.StochasticWitness

import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Independence.InfinitePi

/-!
# Genuine Stochastic `BrosExecution` Witness and Independent Random Stopping Time

Completes the concrete multilayer stochastic witness (`L = 2`, `m = ![4, 5]`, `r = ![2, 3]`,
`n = ![2, 2]`, projection ratio $\omega_P = 2 > 1$) from `StochasticWitness.lean` by constructing
an instance of `BrosExecution` and the independent uniform random stopping time `R`:

* `witnessExecution`: constructs `BrosExecution (witnessMeasure K hK) (witnessFiltration K)
  witnessR_ge_two witnessR_le_M witnessModel` for arbitrary stepsize schedules `α β γ θ`,
* coordinate projection lemmas and exact initial-value identities (`errY 0 = 1`, `errZ 0 = 1`,
  `errH 0 = 4`, initial suboptimality gap `(∫ ω, witnessModel.bilevelObj (x 0 ω) ∂P) - (-1 / 2)
  = 2`, and `expGradSq 0 = 4 > 0`),
* `witnessStoppingTime`: independent uniform random stopping coordinate `R : WitnessΩ K → Fin K`
  satisfying `Measurable`, `map = uniformFinMeasure K hK`, and `Indep (witnessFiltration K k)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace MeasureTheory ProbabilityTheory Matrix
  Matrix.Norms.Frobenius RealInnerProductSpace Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Disjointness, Sub-$\sigma$-Algebra, and Conditional Expectation Helpers -/

section WitnessHelpers

private lemma proj_notMem_witnessStepSet (k : ℕ) : WitnessIdx.proj k ∉ witnessStepSet k := by
  rintro ⟨j, hj, h | h | ⟨c, h⟩⟩
  · cases h; exact Nat.lt_irrefl k hj
  · cases h
  · cases h

private lemma probe_notMem_witnessStepSet (k : ℕ) : WitnessIdx.probe k ∉ witnessStepSet k := by
  rintro ⟨j, hj, h | h | ⟨c, h⟩⟩
  · cases h
  · cases h; exact Nat.lt_irrefl k hj
  · cases h

private lemma noise_notMem_witnessStepSet (k : ℕ) (c : Fin 5) :
    WitnessIdx.noise k c ∉ witnessStepSet k := by
  rintro ⟨j, hj, h | h | ⟨c', h⟩⟩
  · cases h
  · cases h
  · cases h; exact Nat.lt_irrefl k hj

private lemma stop_notMem_witnessStepSet (k : ℕ) : WitnessIdx.stop ∉ witnessStepSet k := by
  rintro ⟨j, hj, h | h | ⟨c, h⟩⟩ <;> cases h

private lemma probe_notMem_witnessStepPlusSet (k : ℕ) :
    WitnessIdx.probe k ∉ witnessStepPlusSet k := by
  rintro (h | h)
  · exact probe_notMem_witnessStepSet k h
  · cases h

private lemma noise_notMem_witnessStepPlusSet (k : ℕ) (c : Fin 5) :
    WitnessIdx.noise k c ∉ witnessStepPlusSet k := by
  rintro (h | h)
  · exact noise_notMem_witnessStepSet k c h
  · cases h

private def stepOracleIdxSet (k : ℕ) : Set WitnessIdx :=
  witnessStepPlusSet k ∪ {i | ∃ c : Fin 5, i = .noise k c}

private lemma proj_mem_stepOracleIdxSet (k : ℕ) : WitnessIdx.proj k ∈ stepOracleIdxSet k :=
  Or.inl (Or.inr rfl)

private lemma noise_mem_stepOracleIdxSet (k : ℕ) (c : Fin 5) :
    WitnessIdx.noise k c ∈ stepOracleIdxSet k :=
  Or.inr ⟨c, rfl⟩

private lemma disjoint_stepOracleIdxSet_probe (k : ℕ) :
    Disjoint (stepOracleIdxSet k) {WitnessIdx.probe k} := by
  rw [Set.disjoint_singleton_right]
  rintro (h | ⟨c, h⟩)
  · exact probe_notMem_witnessStepPlusSet k h
  · cases h

private def oraclePieceIdxSet (k : ℕ) (S : Finset (Fin 5)) : Set WitnessIdx :=
  {i | ∃ c ∈ S, i = .noise k c}

private lemma disjoint_oraclePieceIdxSet {k : ℕ} {S T : Finset (Fin 5)} (hST : Disjoint S T) :
    Disjoint (oraclePieceIdxSet k S) (oraclePieceIdxSet k T) := by
  refine Set.disjoint_left.mpr fun _ ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ ↦ ?_
  have h12 : WitnessIdx.noise k c₁ = WitnessIdx.noise k c₂ := h1.symm.trans h2
  cases h12
  exact Finset.disjoint_left.mp hST hc₁ hc₂

private lemma disjoint_witnessStepPlusSet_oraclePieceIdxSet (k : ℕ) (S T : Finset (Fin 5)) :
    Disjoint (witnessStepPlusSet k) (oraclePieceIdxSet k S ∪ oraclePieceIdxSet k T) := by
  refine Set.disjoint_right.mpr fun _ hx hstep ↦ ?_
  rcases hx with ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩
  · exact noise_notMem_witnessStepPlusSet k c hstep
  · exact noise_notMem_witnessStepPlusSet k c hstep

private lemma witnessO_eq_eval (K : ℕ) :
    (witnessO (K := K)) = fun j ω ↦ ω (.proj j) :=
  funext fun j ↦ funext fun ω ↦ witnessO_def j ω

private lemma witnessO_apply_eq {K : ℕ} (k : ℕ) :
    witnessO (K := K) k = fun ω ↦ ω (.proj k) :=
  funext fun ω ↦ witnessO_def k ω

private lemma witnessP_eq {K : ℕ} (k : ℕ) :
    witnessP (K := K) k = fun ω ↦ scaledHaarLayerProj witnessR_le_M (witnessO k ω) :=
  funext fun ω ↦ witnessP_def k ω

private lemma witnessProbe_eq {K : ℕ} (k : ℕ) :
    witnessProbe (K := K) k = fun ω ↦ ω (.probe k) :=
  funext fun ω ↦ witnessProbe_def k ω

private lemma witnessNoise_eq {K : ℕ} (k : ℕ) (c : Fin 5) :
    witnessNoise (K := K) k c = fun ω ↦ ω (.noise k c) :=
  funext fun ω ↦ witnessNoise_def k c ω

private lemma measurable_witnessNoise {K : ℕ} (k : ℕ) (c : Fin 5) :
    Measurable (witnessNoise (K := K) k c) := by
  rw [witnessNoise_eq]
  exact measurable_pi_apply (WitnessIdx.noise k c)

private lemma brosFPlus_witnessO_eq (K k : ℕ) :
    brosFPlus (witnessFiltration K) (witnessO (K := K)) k =
      brosFPlus (witnessFiltration K) (fun j ω ↦ ω (.proj j)) k := by
  rw [witnessO_eq_eval]

private lemma comap_witnessO_le_mΩ {K : ℕ} (k : ℕ) :
    MeasurableSpace.comap (witnessO (K := K) k) inferInstance ≤
      (MeasurableSpace.pi : MeasurableSpace (WitnessΩ K)) := by
  rw [witnessO_apply_eq]
  exact (measurable_pi_apply (WitnessIdx.proj k)).comap_le

private lemma comap_witnessNoise_le_mΩ {K : ℕ} (k : ℕ) (c : Fin 5) :
    MeasurableSpace.comap (witnessNoise (K := K) k c) inferInstance ≤
      (MeasurableSpace.pi : MeasurableSpace (WitnessΩ K)) :=
  (measurable_witnessNoise k c).comap_le

private lemma brosFPlus_witness_le_mΩ {K : ℕ} (k : ℕ) :
    brosFPlus (witnessFiltration K) (witnessO (K := K)) k ≤
      (MeasurableSpace.pi : MeasurableSpace (WitnessΩ K)) :=
  sup_le ((witnessFiltration K).le k) (comap_witnessO_le_mΩ k)

@[instance_reducible]
private def witnessOracleMeasSpace {K : ℕ} (k : ℕ) (c : Fin 5) : MeasurableSpace (WitnessΩ K) :=
  brosFPlus (witnessFiltration K) (witnessO (K := K)) k ⊔
    MeasurableSpace.comap (witnessNoise (K := K) k c) inferInstance

private lemma witnessOracleMeasSpace_le_mΩ {K : ℕ} (k : ℕ) (c : Fin 5) :
    witnessOracleMeasSpace (K := K) k c ≤
      (MeasurableSpace.pi : MeasurableSpace (WitnessΩ K)) :=
  sup_le (brosFPlus_witness_le_mΩ k) (comap_witnessNoise_le_mΩ k c)

private lemma stronglyMeasurable_witnessP_FPlus {K : ℕ} (k : ℕ) :
    StronglyMeasurable[brosFPlus (witnessFiltration K) (witnessO (K := K)) k]
      (witnessP (K := K) k) := by
  rw [witnessP_eq]
  refine continuous_witnessP.comp_stronglyMeasurable ?_
  refine stronglyMeasurable_witnessO_of_le ?_
  rw [← witnessO_apply_eq]
  exact (le_sup_right :
    MeasurableSpace.comap (witnessO (K := K) k) inferInstance ≤
      brosFPlus (witnessFiltration K) (witnessO (K := K)) k)

private lemma stronglyMeasurable_UTildeX_orb {K : ℕ} (α β γ θ : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[witnessOracleMeasSpace (K := K) k 0]
      (fun ω ↦ witnessUTildeXFn (witnessState α β γ θ k ω).1 (witnessNoise k 0 ω)) := by
  have hx : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 0]
      (fun ω ↦ (witnessState α β γ θ k ω).1) :=
    ((stronglyMeasurable_witnessState α β γ θ k).fst.mono le_sup_left).mono le_sup_left
  have hn : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 0]
      (witnessNoise (K := K) k 0) := by
    refine stronglyMeasurable_witnessNoise_of_le ?_
    rw [← witnessNoise_eq]
    exact le_sup_right
  have hns : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 0]
      (fun ω ↦ rademacherSign (witnessNoise k 0 ω) • witnessUf1) :=
    (continuous_of_discreteTopology :
      Continuous fun b : Bool ↦ rademacherSign b • witnessUf1).comp_stronglyMeasurable hn
  simp only [witnessUTildeXFn_def]
  exact continuous_add.comp_stronglyMeasurable (hx.prodMk hns)

private lemma stronglyMeasurable_UTildeY_orb {K : ℕ} (k : ℕ) :
    StronglyMeasurable[witnessOracleMeasSpace (K := K) k 1]
      (fun ω ↦ witnessUTildeYFn (witnessP k ω) (witnessNoise k 1 ω)) := by
  have hP : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 1] (witnessP (K := K) k) :=
    (stronglyMeasurable_witnessP_FPlus k).mono le_sup_left
  have hn : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 1]
      (witnessNoise (K := K) k 1) := by
    refine stronglyMeasurable_witnessNoise_of_le ?_
    rw [← witnessNoise_eq]
    exact le_sup_right
  have hc : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 1]
      (fun _ : WitnessΩ K ↦ witnessE0) := stronglyMeasurable_const
  have hdet : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 1]
      (fun ω ↦ projCompress (witnessP k ω) witnessE0) :=
    continuous_projCompress_w.comp_stronglyMeasurable (hP.prodMk hc)
  have hns : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 1]
      (fun ω ↦ rademacherSign (witnessNoise k 1 ω) • witnessUf2) :=
    (continuous_of_discreteTopology :
      Continuous fun b : Bool ↦ rademacherSign b • witnessUf2).comp_stronglyMeasurable hn
  simp only [witnessUTildeYFn_def]
  exact continuous_add.comp_stronglyMeasurable (hdet.prodMk hns)

private lemma stronglyMeasurable_VTilde_orb {K : ℕ} (α β γ θ : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[witnessOracleMeasSpace (K := K) k 2]
      (fun ω ↦ witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
        (witnessState α β γ θ k ω).2.1 (witnessNoise k 2 ω)) := by
  have hx : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 2]
      (fun ω ↦ (witnessState α β γ θ k ω).1) :=
    ((stronglyMeasurable_witnessState α β γ θ k).fst.mono le_sup_left).mono le_sup_left
  have hy : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 2]
      (fun ω ↦ (witnessState α β γ θ k ω).2.1) :=
    ((stronglyMeasurable_witnessState α β γ θ k).snd.fst.mono le_sup_left).mono le_sup_left
  have hP : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 2] (witnessP (K := K) k) :=
    (stronglyMeasurable_witnessP_FPlus k).mono le_sup_left
  have hn : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 2]
      (witnessNoise (K := K) k 2) := by
    refine stronglyMeasurable_witnessNoise_of_le ?_
    rw [← witnessNoise_eq]
    exact le_sup_right
  have hdet : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 2]
      (fun ω ↦ projCompress (witnessP k ω)
        ((witnessState α β γ θ k ω).2.1 - witnessCoupling (witnessState α β γ θ k ω).1)) :=
    continuous_projCompress_w.comp_stronglyMeasurable
      (hP.prodMk (continuous_sub.comp_stronglyMeasurable
        (hy.prodMk (witnessCoupling.continuous.comp_stronglyMeasurable hx))))
  have hns : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 2]
      (fun ω ↦ rademacherSign (witnessNoise k 2 ω) • witnessUg1) :=
    (continuous_of_discreteTopology :
      Continuous fun b : Bool ↦ rademacherSign b • witnessUg1).comp_stronglyMeasurable hn
  simp only [witnessVTildeFn_def]
  exact continuous_add.comp_stronglyMeasurable (hdet.prodMk hns)

private lemma stronglyMeasurable_HTilde_orb {K : ℕ} (k : ℕ)
    (w : MatrixBlockSpace witnessR witnessN) :
    StronglyMeasurable[witnessOracleMeasSpace (K := K) k 3]
      (fun ω ↦ witnessHTildeFn (witnessP k ω) (witnessNoise k 3 ω) w) := by
  have hP : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 3] (witnessP (K := K) k) :=
    (stronglyMeasurable_witnessP_FPlus k).mono le_sup_left
  have hn : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 3]
      (witnessNoise (K := K) k 3) := by
    refine stronglyMeasurable_witnessNoise_of_le ?_
    rw [← witnessNoise_eq]
    exact le_sup_right
  have hc : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 3]
      (fun _ : WitnessΩ K ↦ w) := stronglyMeasurable_const
  have hdet : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 3]
      (fun ω ↦ detProjHess (witnessP k ω) (ContinuousLinearMap.id ℝ _) w) :=
    continuous_projCompress_w.comp_stronglyMeasurable
      (hP.prodMk (continuous_projLift_w.comp_stronglyMeasurable (hP.prodMk hc)))
  have hns : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 3]
      (fun ω ↦ (rademacherSign (witnessNoise k 3 ω) * (1 / 2 : ℝ)) • w) :=
    (continuous_of_discreteTopology :
      Continuous fun b : Bool ↦ (rademacherSign b * (1 / 2 : ℝ)) • w).comp_stronglyMeasurable hn
  simp only [witnessHTildeFn_apply]
  exact continuous_add.comp_stronglyMeasurable (hdet.prodMk hns)

private lemma stronglyMeasurable_JTilde_orb {K : ℕ} (k : ℕ)
    (w : MatrixBlockSpace witnessR witnessN) :
    StronglyMeasurable[witnessOracleMeasSpace (K := K) k 4]
      (fun ω ↦ witnessJTildeFn (witnessP k ω) (witnessNoise k 4 ω) w) := by
  have hP : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 4] (witnessP (K := K) k) :=
    (stronglyMeasurable_witnessP_FPlus k).mono le_sup_left
  have hn : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 4]
      (witnessNoise (K := K) k 4) := by
    refine stronglyMeasurable_witnessNoise_of_le ?_
    rw [← witnessNoise_eq]
    exact le_sup_right
  have hc : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 4]
      (fun _ : WitnessΩ K ↦ w) := stronglyMeasurable_const
  have hdet : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 4]
      (fun ω ↦ (-witnessCouplingAdj) (projLift (witnessP k ω) w)) :=
    (continuous_neg.comp witnessCouplingAdj.continuous).comp_stronglyMeasurable
      (continuous_projLift_w.comp_stronglyMeasurable (hP.prodMk hc))
  have hns : StronglyMeasurable[witnessOracleMeasSpace (K := K) k 4]
      (fun ω ↦ rademacherSign (witnessNoise k 4 ω) • witnessJNoiseOp w) :=
    (continuous_of_discreteTopology :
      Continuous fun b : Bool ↦ rademacherSign b • witnessJNoiseOp w).comp_stronglyMeasurable hn
  simp only [witnessJTildeFn_apply]
  exact continuous_add.comp_stronglyMeasurable (hdet.prodMk hns)

private lemma brosOraclePiece5_witness_le {K : ℕ} (α β γ θ : ℕ → ℝ) (k : ℕ) (c : Fin 5) :
    brosOraclePiece5
        (fun j ω ↦ witnessUTildeXFn (witnessState α β γ θ j ω).1 (witnessNoise j 0 ω))
        (fun j ω ↦ witnessUTildeYFn (witnessP j ω) (witnessNoise j 1 ω))
        (fun j ω ↦ witnessVTildeFn (witnessP j ω) (witnessState α β γ θ j ω).1
          (witnessState α β γ θ j ω).2.1 (witnessNoise j 2 ω))
        (fun j ω ↦ witnessHTildeFn (witnessP j ω) (witnessNoise j 3 ω))
        (fun j ω ↦ witnessJTildeFn (witnessP j ω) (witnessNoise j 4 ω)) k c ≤
      witnessOracleMeasSpace (K := K) k c := by
  fin_cases c
  · let _ : MeasurableSpace (UpperSpace 2) := borel (UpperSpace 2)
    have : BorelSpace (UpperSpace 2) := ⟨rfl⟩
    exact (stronglyMeasurable_UTildeX_orb α β γ θ k).measurable.comap_le
  · let _ : MeasurableSpace (MatrixBlockSpace witnessR witnessN) :=
      borel (MatrixBlockSpace witnessR witnessN)
    have : BorelSpace (MatrixBlockSpace witnessR witnessN) := ⟨rfl⟩
    exact (stronglyMeasurable_UTildeY_orb k).measurable.comap_le
  · let _ : MeasurableSpace (MatrixBlockSpace witnessR witnessN) :=
      borel (MatrixBlockSpace witnessR witnessN)
    have : BorelSpace (MatrixBlockSpace witnessR witnessN) := ⟨rfl⟩
    exact (stronglyMeasurable_VTilde_orb α β γ θ k).measurable.comap_le
  · refine iSup_le fun w ↦ ?_
    let _ : MeasurableSpace (MatrixBlockSpace witnessR witnessN) :=
      borel (MatrixBlockSpace witnessR witnessN)
    have : BorelSpace (MatrixBlockSpace witnessR witnessN) := ⟨rfl⟩
    exact (stronglyMeasurable_HTilde_orb k w).measurable.comap_le
  · refine iSup_le fun w ↦ ?_
    let _ : MeasurableSpace (UpperSpace 2) := borel (UpperSpace 2)
    have : BorelSpace (UpperSpace 2) := ⟨rfl⟩
    exact (stronglyMeasurable_JTilde_orb k w).measurable.comap_le

private lemma indep_FPlus_witnessNoise {K : ℕ} (hK : 1 ≤ K) (k : ℕ) (c : Fin 5) :
    Indep (brosFPlus (witnessFiltration K) (witnessO (K := K)) k)
      (MeasurableSpace.comap (witnessNoise (K := K) k c) inferInstance)
      (witnessMeasure K hK) := by
  have hdisj : Disjoint (witnessStepPlusSet k) {WitnessIdx.noise k c} :=
    Set.disjoint_singleton_right.mpr (noise_notMem_witnessStepPlusSet k c)
  have hind := indep_witnessStepPlusSet K hK k hdisj
  rw [brosFPlus_witnessO_eq, witnessNoise_eq]
  exact indep_of_indep_of_le_right hind (comap_coord_le_domRestrict (Set.mem_singleton _))

private lemma map_witnessNoise {K : ℕ} (hK : 1 ≤ K) (k : ℕ) (c : Fin 5) :
    (witnessMeasure K hK).map (witnessNoise k c) = boolUniformMeasure := by
  rw [witnessMeasure_def, witnessNoise_eq]
  change (Measure.infinitePi (witnessCoordMeasure K hK)).map (fun ω ↦ ω (.noise k c)) = _
  rw [Measure.infinitePi_map_eval, witnessCoordMeasure_noise]

private lemma integral_boolUniformMeasure_add_rademacher_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (u v : E) :
    ∫ b : Bool, (u + rademacherSign b • v) ∂boolUniformMeasure = u := by
  rw [integral_boolUniformMeasure]
  simp only [rademacherSign_true, rademacherSign_false, one_smul, neg_one_smul]
  have h2 : (u + v) + (u + -v) = (2 : ℝ) • u := by rw [two_smul]; abel
  rw [h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma memLp_const_norm_bound {E : Type*} [NormedAddCommGroup E]
    {K : ℕ} (hK : 1 ≤ K) {f : WitnessΩ K → E} (hf : StronglyMeasurable f) (C : ℝ)
    (hb : ∀ ω, ‖f ω‖ ≤ C) : MemLp f 2 (witnessMeasure K hK) :=
  (memLp_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

private lemma norm_projCompress_witness_le {K : ℕ} (k : ℕ) (ω : WitnessΩ K)
    (u : MatrixBlockSpace witnessM witnessN) :
    ‖projCompress (witnessP (K := K) k ω) u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  rw [witnessP_def]
  have h0 := norm_sq_projCompress_scaledHaarProj_le witnessR_le_M (witnessO (K := K) k ω) u
  have hpr : projRatio witnessM witnessR = 2 := by
    rw [← maxProjRatio_eq_projRatio (fun ℓ ↦ lt_of_lt_of_le (by decide) (witnessR_ge_two ℓ))
      witnessR_le_M, witness_maxProjRatio_eq_two]
  rw [hpr] at h0
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (h0.trans_eq (by rw [mul_pow, Real.sq_sqrt zero_le_two]))

private lemma witness_hessYY_projectedObj (x : UpperSpace 2)
    (y : MatrixBlockSpace witnessM witnessN) (P : LayerProjector witnessM witnessR)
    (w : MatrixBlockSpace witnessR witnessN) :
    hessYY (projectedObj (fun x' y' ↦ witnessModel.g (x', y')) y P) x 0 w =
      detProjHess P (ContinuousLinearMap.id ℝ _) w := by
  have h := congrArg (fun T : MatrixBlockSpace witnessR witnessN →L[ℝ] _ ↦ T w)
    (BilevelSmoothModel.hessYY_projectedObj_g_zero witnessModel y P x)
  refine h.trans ?_
  change projCompress P (witnessModel.hessGYY x y (projLift P w)) =
    projCompress P (projLift P w)
  rw [witnessModel_hessGYY]
  rfl

private lemma witness_jacXY_projectedObj (x : UpperSpace 2)
    (y : MatrixBlockSpace witnessM witnessN) (P : LayerProjector witnessM witnessR)
    (w : MatrixBlockSpace witnessR witnessN) :
    jacXY (projectedObj (fun x' y' ↦ witnessModel.g (x', y')) y P) x 0 w =
      (-witnessCouplingAdj) (projLift P w) := by
  have h := congrArg (fun T : MatrixBlockSpace witnessR witnessN →L[ℝ] _ ↦ T w)
    (BilevelSmoothModel.jacXY_projectedObj_g_zero witnessModel y P x)
  refine h.trans ?_
  change witnessModel.jacGXY x y (projLift P w) = (-witnessCouplingAdj) (projLift P w)
  rw [witnessModel_jacGXY]
  change -(witnessCouplingAdj (projLift P w)) = -(witnessCouplingAdj (projLift P w))
  rfl

end WitnessHelpers

/-! ### 2. `BrosExecution` Construction, Initial Values, and `witnessStoppingTime` -/

section WitnessExecutionDef

/-- Complete `BrosExecution` instance over the infinite product space `WitnessΩ K` driving the
two-layer coupled quadratic problem `witnessModel` (`ω_P = 2 > 1`) for any stepsize schedules
`α β γ θ`. -/
def witnessExecution {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    BrosExecution (witnessMeasure K hK) (witnessFiltration K)
      witnessR_ge_two witnessR_le_M witnessModel where
  x k ω := (witnessState α β γ θ k ω).1
  ySeq k ω := (witnessState α β γ θ k ω).2.1
  zSeq k ω := (witnessState α β γ θ k ω).2.2.1
  h k ω := (witnessState α β γ θ k ω).2.2.2
  α := α
  β := β
  γ := γ
  θ := θ
  O_proj := witnessO
  probe := witnessProbe
  UTildeX k ω := witnessUTildeXFn (witnessState α β γ θ k ω).1 (witnessNoise k 0 ω)
  UTildeY k ω := witnessUTildeYFn (witnessP k ω) (witnessNoise k 1 ω)
  VTilde k ω := witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
    (witnessState α β γ θ k ω).2.1 (witnessNoise k 2 ω)
  HTilde k ω := witnessHTildeFn (witnessP k ω) (witnessNoise k 3 ω)
  JTilde k ω := witnessJTildeFn (witnessP k ω) (witnessNoise k 4 ω)
  σ_f1 := 1 / 2
  σ_f2 := 1 / 2
  σ_g1 := 1 / 2
  σ_g2 := 1 / 2
  hσ_f1 := by norm_num
  hσ_f2 := by norm_num
  hσ_g1 := by norm_num
  hσ_g2 := by norm_num
  x0_memLp := by
    have h0 : (fun ω : WitnessΩ K ↦ (witnessState α β γ θ 0 ω).1) = fun _ ↦ witnessV0 :=
      funext fun ω ↦ by rw [witnessState_zero]
    rw [h0]
    exact memLp_const witnessV0
  y0_memLp := by
    have h0 : (fun ω : WitnessΩ K ↦ (witnessState α β γ θ 0 ω).2.1) =
        fun _ ↦ (0 : MatrixBlockSpace witnessM witnessN) :=
      funext fun ω ↦ by rw [witnessState_zero]
    rw [h0]
    exact memLp_const (0 : MatrixBlockSpace witnessM witnessN)
  z0_memLp := by
    have h0 : (fun ω : WitnessΩ K ↦ (witnessState α β γ θ 0 ω).2.2.1) =
        fun _ ↦ (0 : MatrixBlockSpace witnessM witnessN) :=
      funext fun ω ↦ by rw [witnessState_zero]
    rw [h0]
    exact memLp_const (0 : MatrixBlockSpace witnessM witnessN)
  h0_memLp := by
    have h0 : (fun ω : WitnessΩ K ↦ (witnessState α β γ θ 0 ω).2.2.2) =
        fun _ ↦ (0 : UpperSpace 2) :=
      funext fun ω ↦ by rw [witnessState_zero]
    rw [h0]
    exact memLp_const (0 : UpperSpace 2)
  x_meas k := (stronglyMeasurable_witnessState α β γ θ k).fst
  ySeq_meas k := (stronglyMeasurable_witnessState α β γ θ k).snd.fst
  zSeq_meas k := (stronglyMeasurable_witnessState α β γ θ k).snd.snd.fst
  h_meas k := (stronglyMeasurable_witnessState α β γ θ k).snd.snd.snd
  O_meas k := by
    rw [witnessO_apply_eq]
    exact measurable_pi_apply (WitnessIdx.proj k)
  O_law k := by
    rw [witnessMeasure_def, witnessO_apply_eq]
    change (Measure.infinitePi (witnessCoordMeasure K hK)).map (fun ω ↦ ω (.proj k)) = _
    rw [Measure.infinitePi_map_eval, witnessCoordMeasure_proj]
  O_indep k := by
    have hdisj : Disjoint (witnessStepSet k) {WitnessIdx.proj k} :=
      Set.disjoint_singleton_right.mpr (proj_notMem_witnessStepSet k)
    rw [witnessO_apply_eq]
    exact indep_of_indep_of_le_right (indep_witnessStepSet K hK k hdisj)
      (comap_coord_le_domRestrict (Set.mem_singleton _))
  probe_meas k := by
    rw [witnessProbe_eq]
    exact measurable_pi_apply (WitnessIdx.probe k)
  probe_law k := by
    rw [witnessMeasure_def, witnessProbe_eq]
    change (Measure.infinitePi (witnessCoordMeasure K hK)).map (fun ω ↦ ω (.probe k)) = _
    rw [Measure.infinitePi_map_eval, witnessCoordMeasure_probe]
  probe_indep k := by
    let mS := MeasurableSpace.comap
      (fun ω : WitnessΩ K ↦ (stepOracleIdxSet k).domRestrict ω) inferInstance
    let mT := MeasurableSpace.comap
      (fun ω : WitnessΩ K ↦ ({WitnessIdx.probe k} : Set WitnessIdx).domRestrict ω) inferInstance
    have hind : Indep mS mT (witnessMeasure K hK) :=
      indep_domRestrict_witnessMeasure K hK (disjoint_stepOracleIdxSet_probe k)
    have hF_le : brosFPlus (witnessFiltration K) (witnessO (K := K)) k ≤ mS := by
      rw [brosFPlus_def, witnessO_apply_eq]
      exact sup_le
        (filtration_le_domRestrict_subset (Set.subset_union_left.trans Set.subset_union_left))
        (comap_coord_le_domRestrict (proj_mem_stepOracleIdxSet k))
    have hO_le : brosOracleSigma
        (fun j ω ↦ witnessUTildeXFn (witnessState α β γ θ j ω).1 (witnessNoise j 0 ω))
        (fun j ω ↦ witnessUTildeYFn (witnessP j ω) (witnessNoise j 1 ω))
        (fun j ω ↦ witnessVTildeFn (witnessP j ω) (witnessState α β γ θ j ω).1
          (witnessState α β γ θ j ω).2.1 (witnessNoise j 2 ω))
        (fun j ω ↦ witnessHTildeFn (witnessP j ω) (witnessNoise j 3 ω))
        (fun j ω ↦ witnessJTildeFn (witnessP j ω) (witnessNoise j 4 ω)) k ≤ mS := by
      rw [brosOracleSigma_def]
      refine iSup_le fun c ↦ (brosOraclePiece5_witness_le α β γ θ k c).trans ?_
      dsimp only [witnessOracleMeasSpace]
      rw [witnessNoise_eq]
      exact sup_le hF_le (comap_coord_le_domRestrict (noise_mem_stepOracleIdxSet k c))
    have hpr_le : brosProbeSigma (witnessProbe (K := K)) k ≤ mT := by
      rw [brosProbeSigma_def, witnessProbe_eq]
      exact comap_coord_le_domRestrict (Set.mem_singleton _)
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hpr_le) (sup_le hF_le hO_le)
  UTildeX_meas k :=
    (stronglyMeasurable_UTildeX_orb α β γ θ k).mono (witnessOracleMeasSpace_le_mΩ k 0)
  UTildeX_memLp k := by
    obtain ⟨B, _, hB⟩ := witnessState_bounded (K := K) α β γ θ k
    refine memLp_const_norm_bound hK
      ((stronglyMeasurable_UTildeX_orb α β γ θ k).mono (witnessOracleMeasSpace_le_mΩ k 0))
      (B + 1 / 2) fun ω ↦ ?_
    rw [witnessUTildeXFn_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rademacher_smul_witnessUf1]
    exact add_le_add (hB ω).1 le_rfl
  UTildeX_mean k := by
    obtain ⟨B, _, hB⟩ := witnessState_bounded (K := K) α β γ θ k
    let 𝒢 := brosFPlus (witnessFiltration K) (witnessO (K := K)) k
    let Y : WitnessΩ K → UpperSpace 2 := fun ω ↦ (witnessState α β γ θ k ω).1
    let φ : UpperSpace 2 × Bool → UpperSpace 2 := fun p ↦ p.1 + rademacherSign p.2 • witnessUf1
    have hY_meas : StronglyMeasurable[𝒢] Y :=
      (stronglyMeasurable_witnessState α β γ θ k).fst.mono le_sup_left
    have hφ_cont : Continuous φ :=
      continuous_fst.add
        ((continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b • witnessUf1).comp continuous_snd)
    have hφ_eq : (fun ω ↦ φ (Y ω, witnessNoise k 0 ω)) =
        fun ω ↦ witnessUTildeXFn (witnessState α β γ θ k ω).1 (witnessNoise k 0 ω) :=
      funext fun ω ↦ by simp only [φ, Y, witnessUTildeXFn_def]
    have hint : Integrable (fun ω ↦ φ (Y ω, witnessNoise k 0 ω)) (witnessMeasure K hK) := by
      rw [hφ_eq]
      refine (memLp_const_norm_bound hK
        ((stronglyMeasurable_UTildeX_orb α β γ θ k).mono (witnessOracleMeasSpace_le_mΩ k 0))
        (B + 1 / 2) fun ω ↦ ?_).integrable one_le_two
      rw [witnessUTildeXFn_def]
      refine (norm_add_le _ _).trans ?_
      rw [norm_rademacher_smul_witnessUf1]
      exact add_le_add (hB ω).1 le_rfl
    have hce := condExp_comp_indep_eq_integral (brosFPlus_witness_le_mΩ k) hY_meas
      (measurable_witnessNoise k 0) (indep_FPlus_witnessNoise hK k 0)
      (map_witnessNoise hK k 0) hφ_cont hint
    rw [hφ_eq] at hce
    have hgr : ∀ ω : WitnessΩ K, gradX (projectedObj (fun x' y' ↦ witnessModel.f (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 = (witnessState α β γ θ k ω).1 := fun ω ↦
      (BilevelSmoothModel.gradX_projectedObj_f_zero witnessModel _ _ _).trans
        (witnessModel_gradFX _ _)
    filter_upwards [hce] with ω hω
    rw [hgr]
    simpa only [φ, Y, integral_boolUniformMeasure_add_rademacher_smul] using hω
  UTildeX_var k := by
    have hgr : ∀ ω : WitnessΩ K, gradX (projectedObj (fun x' y' ↦ witnessModel.f (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 = (witnessState α β γ θ k ω).1 := fun ω ↦
      (BilevelSmoothModel.gradX_projectedObj_f_zero witnessModel _ _ _).trans
        (witnessModel_gradFX _ _)
    have heq : (fun ω : WitnessΩ K ↦
        ‖witnessUTildeXFn (witnessState α β γ θ k ω).1 (witnessNoise k 0 ω) -
          gradX (projectedObj (fun x' y' ↦ witnessModel.f (x', y'))
            (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
            (witnessState α β γ θ k ω).1 0‖ ^ 2) = fun _ ↦ (1 / 2 : ℝ) ^ 2 := by
      ext ω
      rw [hgr, witnessUTildeXFn_def, add_sub_cancel_left, norm_rademacher_smul_witnessUf1]
    rw [heq, condExp_const (brosFPlus_witness_le_mΩ k) ((1 / 2 : ℝ) ^ 2)]
  UTildeY_meas k :=
    (stronglyMeasurable_UTildeY_orb k).mono (witnessOracleMeasSpace_le_mΩ k 1)
  UTildeY_memLp k := by
    refine memLp_const_norm_bound hK
      ((stronglyMeasurable_UTildeY_orb k).mono (witnessOracleMeasSpace_le_mΩ k 1))
      (Real.sqrt 2 * 1 + 1 / 2) fun ω ↦ ?_
    rw [witnessUTildeYFn_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rademacher_smul_witnessUf2]
    exact add_le_add ((norm_projCompress_witness_le k ω witnessE0).trans_eq
      (by rw [norm_witnessE0])) le_rfl
  UTildeY_mean k := by
    let 𝒢 := brosFPlus (witnessFiltration K) (witnessO (K := K)) k
    let Y : WitnessΩ K → MatrixBlockSpace witnessR witnessN :=
      fun ω ↦ projCompress (witnessP k ω) witnessE0
    let φ : MatrixBlockSpace witnessR witnessN × Bool → MatrixBlockSpace witnessR witnessN :=
      fun p ↦ p.1 + rademacherSign p.2 • witnessUf2
    have hY_meas : StronglyMeasurable[𝒢] Y :=
      continuous_projCompress_w.comp_stronglyMeasurable
        ((stronglyMeasurable_witnessP_FPlus k).prodMk stronglyMeasurable_const)
    have hφ_cont : Continuous φ :=
      continuous_fst.add
        ((continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b • witnessUf2).comp continuous_snd)
    have hφ_eq : (fun ω ↦ φ (Y ω, witnessNoise k 1 ω)) =
        fun ω ↦ witnessUTildeYFn (witnessP k ω) (witnessNoise k 1 ω) :=
      funext fun ω ↦ by simp only [φ, Y, witnessUTildeYFn_def]
    have hint : Integrable (fun ω ↦ φ (Y ω, witnessNoise k 1 ω)) (witnessMeasure K hK) := by
      rw [hφ_eq]
      refine (memLp_const_norm_bound hK
        ((stronglyMeasurable_UTildeY_orb k).mono (witnessOracleMeasSpace_le_mΩ k 1))
        (Real.sqrt 2 * 1 + 1 / 2) fun ω ↦ ?_).integrable one_le_two
      rw [witnessUTildeYFn_def]
      refine (norm_add_le _ _).trans ?_
      rw [norm_rademacher_smul_witnessUf2]
      exact add_le_add ((norm_projCompress_witness_le k ω witnessE0).trans_eq
        (by rw [norm_witnessE0])) le_rfl
    have hce := condExp_comp_indep_eq_integral (brosFPlus_witness_le_mΩ k) hY_meas
      (measurable_witnessNoise k 1) (indep_FPlus_witnessNoise hK k 1)
      (map_witnessNoise hK k 1) hφ_cont hint
    rw [hφ_eq] at hce
    have hgr : ∀ ω : WitnessΩ K, gradY (projectedObj (fun x' y' ↦ witnessModel.f (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 = projCompress (witnessP k ω) witnessE0 := fun ω ↦ by
      rw [BilevelSmoothModel.gradY_projectedObj_f_zero witnessModel, witnessModel_gradFY,
        witnessP_def]
    filter_upwards [hce] with ω hω
    rw [hgr]
    simpa only [φ, Y, integral_boolUniformMeasure_add_rademacher_smul] using hω
  UTildeY_var k := by
    have hgr : ∀ ω : WitnessΩ K, gradY (projectedObj (fun x' y' ↦ witnessModel.f (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 = projCompress (witnessP k ω) witnessE0 := fun ω ↦ by
      rw [BilevelSmoothModel.gradY_projectedObj_f_zero witnessModel, witnessModel_gradFY,
        witnessP_def]
    have heq : (fun ω : WitnessΩ K ↦
        ‖witnessUTildeYFn (witnessP k ω) (witnessNoise k 1 ω) -
          gradY (projectedObj (fun x' y' ↦ witnessModel.f (x', y'))
            (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
            (witnessState α β γ θ k ω).1 0‖ ^ 2) = fun _ ↦ (1 / 2 : ℝ) ^ 2 := by
      ext ω
      rw [hgr, witnessUTildeYFn_def, add_sub_cancel_left, norm_rademacher_smul_witnessUf2]
    rw [heq, condExp_const (brosFPlus_witness_le_mΩ k) ((1 / 2 : ℝ) ^ 2)]
  VTilde_meas k :=
    (stronglyMeasurable_VTilde_orb α β γ θ k).mono (witnessOracleMeasSpace_le_mΩ k 2)
  VTilde_memLp k := by
    obtain ⟨B, _, hB⟩ := witnessState_bounded (K := K) α β γ θ k
    refine memLp_const_norm_bound hK
      ((stronglyMeasurable_VTilde_orb α β γ θ k).mono (witnessOracleMeasSpace_le_mΩ k 2))
      (Real.sqrt 2 * (2 * B) + 1 / 2) fun ω ↦ ?_
    rw [witnessVTildeFn_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rademacher_smul_witnessUg1]
    have hdiff : ‖(witnessState α β γ θ k ω).2.1 -
        witnessCoupling (witnessState α β γ θ k ω).1‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans (by
        linarith [(hB ω).2.1, (norm_witnessCoupling_apply_le _).trans (hB ω).1])
    exact add_le_add ((norm_projCompress_witness_le k ω _).trans
      (mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg _))) le_rfl
  VTilde_mean k := by
    obtain ⟨B, _, hB⟩ := witnessState_bounded (K := K) α β γ θ k
    let 𝒢 := brosFPlus (witnessFiltration K) (witnessO (K := K)) k
    let Y : WitnessΩ K → MatrixBlockSpace witnessR witnessN := fun ω ↦
      projCompress (witnessP k ω)
        ((witnessState α β γ θ k ω).2.1 - witnessCoupling (witnessState α β γ θ k ω).1)
    let φ : MatrixBlockSpace witnessR witnessN × Bool → MatrixBlockSpace witnessR witnessN :=
      fun p ↦ p.1 + rademacherSign p.2 • witnessUg1
    have hY_meas : StronglyMeasurable[𝒢] Y :=
      continuous_projCompress_w.comp_stronglyMeasurable
        ((stronglyMeasurable_witnessP_FPlus k).prodMk
          (((stronglyMeasurable_witnessState α β γ θ k).snd.fst.mono le_sup_left).sub
            (witnessCoupling.continuous.comp_stronglyMeasurable
              ((stronglyMeasurable_witnessState α β γ θ k).fst.mono le_sup_left))))
    have hφ_cont : Continuous φ :=
      continuous_fst.add
        ((continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b • witnessUg1).comp continuous_snd)
    have hφ_eq : (fun ω ↦ φ (Y ω, witnessNoise k 2 ω)) =
        fun ω ↦ witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
          (witnessState α β γ θ k ω).2.1 (witnessNoise k 2 ω) :=
      funext fun ω ↦ by simp only [φ, Y, witnessVTildeFn_def]
    have hint : Integrable (fun ω ↦ φ (Y ω, witnessNoise k 2 ω)) (witnessMeasure K hK) := by
      rw [hφ_eq]
      refine (memLp_const_norm_bound hK
        ((stronglyMeasurable_VTilde_orb α β γ θ k).mono (witnessOracleMeasSpace_le_mΩ k 2))
        (Real.sqrt 2 * (2 * B) + 1 / 2) fun ω ↦ ?_).integrable one_le_two
      rw [witnessVTildeFn_def]
      refine (norm_add_le _ _).trans ?_
      rw [norm_rademacher_smul_witnessUg1]
      have hdiff : ‖(witnessState α β γ θ k ω).2.1 -
          witnessCoupling (witnessState α β γ θ k ω).1‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by
          linarith [(hB ω).2.1, (norm_witnessCoupling_apply_le _).trans (hB ω).1])
      exact add_le_add ((norm_projCompress_witness_le k ω _).trans
        (mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg _))) le_rfl
    have hce := condExp_comp_indep_eq_integral (brosFPlus_witness_le_mΩ k) hY_meas
      (measurable_witnessNoise k 2) (indep_FPlus_witnessNoise hK k 2)
      (map_witnessNoise hK k 2) hφ_cont hint
    rw [hφ_eq] at hce
    have hgr : ∀ ω : WitnessΩ K, gradY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 =
        projCompress (witnessP k ω)
          ((witnessState α β γ θ k ω).2.1 - witnessCoupling (witnessState α β γ θ k ω).1) :=
      fun ω ↦ by
        rw [BilevelSmoothModel.gradY_projectedObj_g_zero witnessModel, witnessModel_gradGY,
          witnessP_def]
    filter_upwards [hce] with ω hω
    rw [hgr]
    simpa only [φ, Y, integral_boolUniformMeasure_add_rademacher_smul] using hω
  VTilde_var k := by
    have hgr : ∀ ω : WitnessΩ K, gradY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 =
        projCompress (witnessP k ω)
          ((witnessState α β γ θ k ω).2.1 - witnessCoupling (witnessState α β γ θ k ω).1) :=
      fun ω ↦ by
        rw [BilevelSmoothModel.gradY_projectedObj_g_zero witnessModel, witnessModel_gradGY,
          witnessP_def]
    have heq : (fun ω : WitnessΩ K ↦
        ‖witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
            (witnessState α β γ θ k ω).2.1 (witnessNoise k 2 ω) -
          gradY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
            (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
            (witnessState α β γ θ k ω).1 0‖ ^ 2) = fun _ ↦ (1 / 2 : ℝ) ^ 2 := by
      ext ω
      rw [hgr, witnessVTildeFn_def, add_sub_cancel_left, norm_rademacher_smul_witnessUg1]
    rw [heq, condExp_const (brosFPlus_witness_le_mΩ k) ((1 / 2 : ℝ) ^ 2)]
  HTilde_meas k w :=
    (stronglyMeasurable_HTilde_orb k w).mono (witnessOracleMeasSpace_le_mΩ k 3)
  HTilde_memLp k w :=
    memLp_const_norm_bound hK
      ((stronglyMeasurable_HTilde_orb k w).mono (witnessOracleMeasSpace_le_mΩ k 3))
      ((5 / 2 : ℝ) * ‖w‖) fun ω ↦
        norm_witnessHTildeFn_apply_le (witnessP k ω) (witnessO k ω) (witnessP_def k ω) _ w
  HTilde_mean k w := by
    let 𝒢 := brosFPlus (witnessFiltration K) (witnessO (K := K)) k
    let Y : WitnessΩ K → MatrixBlockSpace witnessR witnessN :=
      fun ω ↦ detProjHess (witnessP k ω) (ContinuousLinearMap.id ℝ _) w
    let φ : MatrixBlockSpace witnessR witnessN × Bool → MatrixBlockSpace witnessR witnessN :=
      fun p ↦ p.1 + rademacherSign p.2 • ((1 / 2 : ℝ) • w)
    have hY_meas : StronglyMeasurable[𝒢] Y :=
      continuous_projCompress_w.comp_stronglyMeasurable
        ((stronglyMeasurable_witnessP_FPlus k).prodMk (continuous_projLift_w.comp_stronglyMeasurable
          ((stronglyMeasurable_witnessP_FPlus k).prodMk stronglyMeasurable_const)))
    have hφ_cont : Continuous φ :=
      continuous_fst.add
        ((continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b • ((1 / 2 : ℝ) • w)).comp continuous_snd)
    have hφ_eq : (fun ω ↦ φ (Y ω, witnessNoise k 3 ω)) =
        fun ω ↦ witnessHTildeFn (witnessP k ω) (witnessNoise k 3 ω) w := by
      ext ω; simp only [φ, Y, witnessHTildeFn_apply, mul_smul]
    have hint : Integrable (fun ω ↦ φ (Y ω, witnessNoise k 3 ω)) (witnessMeasure K hK) := by
      rw [hφ_eq]
      exact (memLp_const_norm_bound hK
        ((stronglyMeasurable_HTilde_orb k w).mono (witnessOracleMeasSpace_le_mΩ k 3))
        ((5 / 2 : ℝ) * ‖w‖) fun ω ↦
          norm_witnessHTildeFn_apply_le (witnessP k ω) (witnessO k ω) (witnessP_def k ω) _
            w).integrable one_le_two
    have hce := condExp_comp_indep_eq_integral (brosFPlus_witness_le_mΩ k) hY_meas
      (measurable_witnessNoise k 3) (indep_FPlus_witnessNoise hK k 3)
      (map_witnessNoise hK k 3) hφ_cont hint
    rw [hφ_eq] at hce
    have hgr : ∀ ω : WitnessΩ K, hessYY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 w =
        detProjHess (witnessP k ω) (ContinuousLinearMap.id ℝ _) w := fun ω ↦ by
      rw [← witnessP_def k ω]
      exact witness_hessYY_projectedObj _ _ _ _
    filter_upwards [hce] with ω hω
    rw [hgr]
    simpa only [φ, Y, integral_boolUniformMeasure_add_rademacher_smul] using hω
  HTilde_var k w := by
    have hgr : ∀ ω : WitnessΩ K, hessYY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 w =
        detProjHess (witnessP k ω) (ContinuousLinearMap.id ℝ _) w := fun ω ↦ by
      rw [← witnessP_def k ω]
      exact witness_hessYY_projectedObj _ _ _ _
    have heq : (fun ω : WitnessΩ K ↦ ‖witnessHTildeFn (witnessP k ω) (witnessNoise k 3 ω) w -
        hessYY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
          (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
          (witnessState α β γ θ k ω).1 0 w‖ ^ 2) = fun _ ↦ (1 / 2 : ℝ) ^ 2 * ‖w‖ ^ 2 := by
      ext ω
      rw [hgr, witnessHTildeFn_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_rademacherSign, one_mul, abs_of_nonneg (by positivity)]
      ring
    rw [heq, condExp_const (brosFPlus_witness_le_mΩ k) ((1 / 2 : ℝ) ^ 2 * ‖w‖ ^ 2)]
  JTilde_meas k w :=
    (stronglyMeasurable_JTilde_orb k w).mono (witnessOracleMeasSpace_le_mΩ k 4)
  JTilde_memLp k w :=
    memLp_const_norm_bound hK
      ((stronglyMeasurable_JTilde_orb k w).mono (witnessOracleMeasSpace_le_mΩ k 4))
      ((Real.sqrt 2 + 1 / 2) * ‖w‖) fun ω ↦ by
        rw [witnessP_def]
        exact norm_witnessJTildeFn_apply_le (witnessO k ω) _ w
  JTilde_mean k w := by
    let 𝒢 := brosFPlus (witnessFiltration K) (witnessO (K := K)) k
    let Y : WitnessΩ K → UpperSpace 2 :=
      fun ω ↦ (-witnessCouplingAdj) (projLift (witnessP k ω) w)
    let φ : UpperSpace 2 × Bool → UpperSpace 2 :=
      fun p ↦ p.1 + rademacherSign p.2 • witnessJNoiseOp w
    have hY_meas : StronglyMeasurable[𝒢] Y :=
      (continuous_neg.comp witnessCouplingAdj.continuous).comp_stronglyMeasurable
        (continuous_projLift_w.comp_stronglyMeasurable
          ((stronglyMeasurable_witnessP_FPlus k).prodMk stronglyMeasurable_const))
    have hφ_cont : Continuous φ :=
      continuous_fst.add
        ((continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b • witnessJNoiseOp w).comp continuous_snd)
    have hφ_eq : (fun ω ↦ φ (Y ω, witnessNoise k 4 ω)) =
        fun ω ↦ witnessJTildeFn (witnessP k ω) (witnessNoise k 4 ω) w := by
      ext ω; simp only [φ, Y, witnessJTildeFn_apply]
    have hint : Integrable (fun ω ↦ φ (Y ω, witnessNoise k 4 ω)) (witnessMeasure K hK) := by
      rw [hφ_eq]
      exact (memLp_const_norm_bound hK
        ((stronglyMeasurable_JTilde_orb k w).mono (witnessOracleMeasSpace_le_mΩ k 4))
        ((Real.sqrt 2 + 1 / 2) * ‖w‖) fun ω ↦ by
          rw [witnessP_def]
          exact norm_witnessJTildeFn_apply_le (witnessO k ω) _ w).integrable one_le_two
    have hce := condExp_comp_indep_eq_integral (brosFPlus_witness_le_mΩ k) hY_meas
      (measurable_witnessNoise k 4) (indep_FPlus_witnessNoise hK k 4)
      (map_witnessNoise hK k 4) hφ_cont hint
    rw [hφ_eq] at hce
    have hgr : ∀ ω : WitnessΩ K, jacXY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 w = (-witnessCouplingAdj) (projLift (witnessP k ω) w) :=
      fun ω ↦ by
        rw [← witnessP_def k ω]
        exact witness_jacXY_projectedObj _ _ _ _
    filter_upwards [hce] with ω hω
    rw [hgr]
    simpa only [φ, Y, integral_boolUniformMeasure_add_rademacher_smul] using hω
  JTilde_var k w := by
    let f : WitnessΩ K → ℝ := fun ω ↦
      ‖witnessJTildeFn (witnessP k ω) (witnessNoise k 4 ω) w -
        jacXY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
          (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
          (witnessState α β γ θ k ω).1 0 w‖ ^ 2
    have hgr : ∀ ω : WitnessΩ K, jacXY (projectedObj (fun x' y' ↦ witnessModel.g (x', y'))
        (witnessState α β γ θ k ω).2.1 (scaledHaarLayerProj witnessR_le_M (witnessO k ω)))
        (witnessState α β γ θ k ω).1 0 w = (-witnessCouplingAdj) (projLift (witnessP k ω) w) :=
      fun ω ↦ by
        rw [← witnessP_def k ω]
        exact witness_jacXY_projectedObj _ _ _ _
    have hf_eq : f = fun ω ↦ ‖rademacherSign (witnessNoise k 4 ω) • witnessJNoiseOp w‖ ^ 2 := by
      ext ω
      dsimp only [f]
      rw [hgr, witnessJTildeFn_apply, add_sub_cancel_left]
    have hf_le : ∀ ω, f ω ≤ (1 / 2 : ℝ) ^ 2 * ‖w‖ ^ 2 := fun ω ↦ by
      rw [hf_eq]
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_rademacherSign, one_mul]
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_witnessJNoiseOp_apply_le w) 2
      exact h0.trans_eq (by ring)
    have hf_int : Integrable f (witnessMeasure K hK) := by
      rw [hf_eq]
      have hsm : StronglyMeasurable[MeasurableSpace.pi] (fun ω : WitnessΩ K ↦
          ‖rademacherSign (witnessNoise k 4 ω) • witnessJNoiseOp w‖ ^ 2) :=
        (continuous_pow 2).comp_stronglyMeasurable
          (((continuous_of_discreteTopology :
            Continuous fun b : Bool ↦
              rademacherSign b • witnessJNoiseOp w).comp_stronglyMeasurable
              (measurable_witnessNoise k 4).stronglyMeasurable).norm)
      exact (integrable_const ((1 / 2 : ℝ) ^ 2 * ‖w‖ ^ 2)).mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (congrFun hf_eq ω).symm ▸ hf_le ω)
    have hmono := condExp_mono (m := brosFPlus (witnessFiltration K) (witnessO (K := K)) k)
      hf_int (integrable_const ((1 / 2 : ℝ) ^ 2 * ‖w‖ ^ 2)) (Eventually.of_forall hf_le)
    rwa [condExp_const (brosFPlus_witness_le_mΩ k) ((1 / 2 : ℝ) ^ 2 * ‖w‖ ^ 2)] at hmono
  oraclePiece5_condIndep k S T hST := by
    let SIdx := oraclePieceIdxSet k S
    let TIdx := oraclePieceIdxSet k T
    let m1 := MeasurableSpace.comap (fun ω : WitnessΩ K ↦ SIdx.domRestrict ω) inferInstance
    let m2 := MeasurableSpace.comap (fun ω : WitnessΩ K ↦ TIdx.domRestrict ω) inferInstance
    let m12 := MeasurableSpace.comap
      (fun ω : WitnessΩ K ↦ (SIdx ∪ TIdx).domRestrict ω) inferInstance
    have h𝒢_le : brosFPlus (witnessFiltration K) (witnessO (K := K)) k ≤
        (MeasurableSpace.pi : MeasurableSpace (WitnessΩ K)) :=
      brosFPlus_witness_le_mΩ k
    have hm1_le : m1 ≤ (MeasurableSpace.pi : MeasurableSpace (WitnessΩ K)) :=
      @Measurable.comap_le _ _ MeasurableSpace.pi _ _ (Set.measurable_restrict SIdx)
    have hm2_le : m2 ≤ (MeasurableSpace.pi : MeasurableSpace (WitnessΩ K)) :=
      @Measurable.comap_le _ _ MeasurableSpace.pi _ _ (Set.measurable_restrict TIdx)
    have h0' : Indep (brosFPlus (witnessFiltration K) (witnessO (K := K)) k) m12
        (witnessMeasure K hK) := by
      have h1 := indep_witnessStepPlusSet K hK k
        (disjoint_witnessStepPlusSet_oraclePieceIdxSet k S T)
      rwa [← brosFPlus_witnessO_eq] at h1
    have h0 : Indep (brosFPlus (witnessFiltration K) (witnessO (K := K)) k) (m1 ⊔ m2)
        (witnessMeasure K hK) :=
      indep_of_indep_of_le_right h0'
        (sup_le (domRestrict_subset_le Set.subset_union_left)
          (domRestrict_subset_le Set.subset_union_right))
    have h12 : Indep m1 m2 (witnessMeasure K hK) :=
      indep_domRestrict_witnessMeasure K hK (disjoint_oraclePieceIdxSet hST)
    have hCI := subsigmaCondIndep_sup_both h𝒢_le hm1_le hm2_le
      (subsigmaCondIndep_of_indep h𝒢_le hm1_le hm2_le h0 h12)
    have hS_le : (⨆ i ∈ S, brosOraclePiece5
        (fun j ω ↦ witnessUTildeXFn (witnessState α β γ θ j ω).1 (witnessNoise j 0 ω))
        (fun j ω ↦ witnessUTildeYFn (witnessP j ω) (witnessNoise j 1 ω))
        (fun j ω ↦ witnessVTildeFn (witnessP j ω) (witnessState α β γ θ j ω).1
          (witnessState α β γ θ j ω).2.1 (witnessNoise j 2 ω))
        (fun j ω ↦ witnessHTildeFn (witnessP j ω) (witnessNoise j 3 ω))
        (fun j ω ↦ witnessJTildeFn (witnessP j ω) (witnessNoise j 4 ω)) k i) ≤
        brosFPlus (witnessFiltration K) (witnessO (K := K)) k ⊔ m1 := by
      refine iSup₂_le fun i hi ↦ (brosOraclePiece5_witness_le α β γ θ k i).trans ?_
      dsimp only [witnessOracleMeasSpace]
      rw [witnessNoise_eq]
      exact sup_le le_sup_left
        ((comap_coord_le_domRestrict (⟨i, hi, rfl⟩ : WitnessIdx.noise k i ∈ SIdx)).trans
          le_sup_right)
    have hT_le : (⨆ j ∈ T, brosOraclePiece5
        (fun j ω ↦ witnessUTildeXFn (witnessState α β γ θ j ω).1 (witnessNoise j 0 ω))
        (fun j ω ↦ witnessUTildeYFn (witnessP j ω) (witnessNoise j 1 ω))
        (fun j ω ↦ witnessVTildeFn (witnessP j ω) (witnessState α β γ θ j ω).1
          (witnessState α β γ θ j ω).2.1 (witnessNoise j 2 ω))
        (fun j ω ↦ witnessHTildeFn (witnessP j ω) (witnessNoise j 3 ω))
        (fun j ω ↦ witnessJTildeFn (witnessP j ω) (witnessNoise j 4 ω)) k j) ≤
        brosFPlus (witnessFiltration K) (witnessO (K := K)) k ⊔ m2 := by
      refine iSup₂_le fun j hj ↦ (brosOraclePiece5_witness_le α β γ θ k j).trans ?_
      dsimp only [witnessOracleMeasSpace]
      rw [witnessNoise_eq]
      exact sup_le le_sup_left
        ((comap_coord_le_domRestrict (⟨j, hj, rfl⟩ : WitnessIdx.noise k j ∈ TIdx)).trans
          le_sup_right)
    exact (hCI.mono_left hS_le).mono_right hT_le
  x_step k ω := by rw [witnessState_succ]
  Y_step k ω := by rw [witnessState_succ, witnessP_def]
  Z_step k ω := by rw [witnessState_succ, witnessP_def]
  h_step k ω := by rw [witnessState_succ, witnessP_def]

theorem witnessExecution_x {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (k : ℕ) (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).x k ω = (witnessState α β γ θ k ω).1 := by rfl

theorem witnessExecution_ySeq {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (k : ℕ)
    (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).ySeq k ω = (witnessState α β γ θ k ω).2.1 := by rfl

theorem witnessExecution_zSeq {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (k : ℕ)
    (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).zSeq k ω = (witnessState α β γ θ k ω).2.2.1 := by rfl

theorem witnessExecution_h {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (k : ℕ) (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).h k ω = (witnessState α β γ θ k ω).2.2.2 := by rfl

theorem witnessExecution_α {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).α = α := by rfl

theorem witnessExecution_β {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).β = β := by rfl

theorem witnessExecution_γ {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).γ = γ := by rfl

theorem witnessExecution_θ {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).θ = θ := by rfl

theorem witnessExecution_σ_f1 {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).σ_f1 = 1 / 2 := by rfl

theorem witnessExecution_σ_f2 {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).σ_f2 = 1 / 2 := by rfl

theorem witnessExecution_σ_g1 {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).σ_g1 = 1 / 2 := by rfl

theorem witnessExecution_σ_g2 {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).σ_g2 = 1 / 2 := by rfl

theorem witnessExecution_x_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).x 0 ω = witnessV0 := by
  rw [witnessExecution_x, witnessState_zero]

theorem witnessExecution_ySeq_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).ySeq 0 ω = 0 := by
  rw [witnessExecution_ySeq, witnessState_zero]

theorem witnessExecution_zSeq_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).zSeq 0 ω = 0 := by
  rw [witnessExecution_zSeq, witnessState_zero]

theorem witnessExecution_h_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) (ω : WitnessΩ K) :
    (witnessExecution hK α β γ θ).h 0 ω = 0 := by
  rw [witnessExecution_h, witnessState_zero]

theorem witnessExecution_ω_P {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).toBrosFilteredProcess.ω_P = 2 := by
  rw [BrosExecution.toBrosFilteredProcess_ω_P, witness_maxProjRatio_eq_two]

theorem witnessExecution_errY_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).toBrosFilteredProcess.errY 0 = 1 := by
  rw [BrosFilteredProcess.errY_def]
  have hpt : ∀ ω : WitnessΩ K,
      ‖(witnessExecution hK α β γ θ).toBrosFilteredProcess.ySeq 0 ω -
        witnessModel.YStar ((witnessExecution hK α β γ θ).toBrosFilteredProcess.x 0 ω)‖ ^ 2 =
      1 := fun ω ↦ by
    rw [BrosExecution.toBrosFilteredProcess_ySeq, BrosExecution.toBrosFilteredProcess_x,
      witnessExecution_ySeq_zero, witnessExecution_x_zero, witnessModel_YStar,
      witnessCoupling_apply, real_inner_self_eq_norm_sq, norm_witnessV0, one_pow, one_smul,
      zero_sub, norm_neg, norm_witnessE0, one_pow]
  simp only [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem witnessExecution_errZ_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).toBrosFilteredProcess.errZ 0 = 1 := by
  rw [BrosFilteredProcess.errZ_def]
  have hpt : ∀ ω : WitnessΩ K,
      ‖(witnessExecution hK α β γ θ).toBrosFilteredProcess.zSeq 0 ω -
        witnessModel.ZStar ((witnessExecution hK α β γ θ).toBrosFilteredProcess.x 0 ω)‖ ^ 2 =
      1 := fun ω ↦ by
    rw [BrosExecution.toBrosFilteredProcess_zSeq, BrosExecution.toBrosFilteredProcess_x,
      witnessExecution_zSeq_zero, witnessExecution_x_zero, witnessModel_ZStar, zero_sub, norm_neg,
      norm_witnessE0, one_pow]
  simp only [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem witnessExecution_errH_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).toBrosFilteredProcess.errH 0 = 4 := by
  rw [BrosFilteredProcess.errH_def]
  have hpt : ∀ ω : WitnessΩ K,
      ‖(witnessExecution hK α β γ θ).toBrosFilteredProcess.h 0 ω -
        witnessModel.hypergrad ((witnessExecution hK α β γ θ).toBrosFilteredProcess.x 0 ω)‖ ^ 2 =
      4 := fun ω ↦ by
    rw [BrosExecution.toBrosFilteredProcess_h, BrosExecution.toBrosFilteredProcess_x,
      witnessExecution_h_zero, witnessExecution_x_zero, witnessModel_hypergrad, zero_sub, norm_neg,
      ← two_smul ℝ witnessV0, norm_smul, Real.norm_of_nonneg zero_le_two, norm_witnessV0, mul_one]
    norm_num
  simp only [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem witnessExecution_initial_gap {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (∫ ω, witnessModel.bilevelObj ((witnessExecution hK α β γ θ).x 0 ω)
        ∂witnessMeasure K hK) - -(1 / 2 : ℝ) = 2 := by
  have hpt : ∀ ω : WitnessΩ K,
      witnessModel.bilevelObj ((witnessExecution hK α β γ θ).x 0 ω) = 3 / 2 := fun ω ↦ by
    rw [witnessExecution_x_zero, BilevelSmoothModel.bilevelObj_def, witnessModel_f,
      witnessModel_YStar, norm_witnessV0, witnessCoupling_apply, real_inner_self_eq_norm_sq,
      norm_witnessV0, one_pow, one_smul, real_inner_self_eq_norm_sq, norm_witnessE0]
    norm_num
  simp only [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  norm_num

theorem witnessExecution_expGradSq_zero {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    (witnessExecution hK α β γ θ).toBrosFilteredProcess.expGradSq 0 = 4 := by
  rw [BrosFilteredProcess.expGradSq_def]
  have hpt : ∀ ω : WitnessΩ K,
      ‖witnessModel.hypergrad ((witnessExecution hK α β γ θ).toBrosFilteredProcess.x 0 ω)‖ ^ 2 =
      4 := fun ω ↦ by
    rw [BrosExecution.toBrosFilteredProcess_x, witnessExecution_x_zero, witnessModel_hypergrad,
      ← two_smul ℝ witnessV0, norm_smul, Real.norm_of_nonneg zero_le_two, norm_witnessV0, mul_one]
    norm_num
  simp only [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem witnessExecution_expGradSq_zero_pos {K : ℕ} (hK : 1 ≤ K) (α β γ θ : ℕ → ℝ) :
    0 < (witnessExecution hK α β γ θ).toBrosFilteredProcess.expGradSq 0 := by
  rw [witnessExecution_expGradSq_zero]
  norm_num

/-- Independent uniform random stopping index `R : WitnessΩ K → Fin K` drawn from coordinate
`.stop` of `witnessMeasure K hK`. -/
def witnessStoppingTime {K : ℕ} (ω : WitnessΩ K) : Fin K := ω .stop

theorem witnessStoppingTime_apply {K : ℕ} (ω : WitnessΩ K) :
    witnessStoppingTime ω = ω .stop := by rfl

theorem measurable_witnessStoppingTime {K : ℕ} : Measurable (witnessStoppingTime (K := K)) :=
  measurable_pi_apply WitnessIdx.stop

theorem map_witnessStoppingTime {K : ℕ} (hK : 1 ≤ K) :
    (witnessMeasure K hK).map witnessStoppingTime = uniformFinMeasure K hK := by
  rw [witnessMeasure_def]
  change (Measure.infinitePi (witnessCoordMeasure K hK)).map (fun ω ↦ ω .stop) = _
  rw [Measure.infinitePi_map_eval, witnessCoordMeasure_stop]

theorem indep_filtration_witnessStoppingTime {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    Indep (witnessFiltration K k)
      (MeasurableSpace.comap (witnessStoppingTime (K := K)) inferInstance)
      (witnessMeasure K hK) := by
  have hdisj : Disjoint (witnessStepSet k) {WitnessIdx.stop} :=
    Set.disjoint_singleton_right.mpr (stop_notMem_witnessStepSet k)
  exact indep_of_indep_of_le_right (indep_witnessStepSet K hK k hdisj)
    (comap_coord_le_domRestrict (Set.mem_singleton _))

end WitnessExecutionDef

end Papers.arxiv_2605_10288

end
