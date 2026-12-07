module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.CoupledMatrix
public import PaperLib.Probability.Coupling.MaximalCoupling

/-!
# Multicolor Coupling Trajectory Law and Total-Variation Tail Bound

This module constructs the trajectory law `coupledChainLaw hn x y` of the multicolor coupling
`(X_t, Y_t, u_t, v_t)` on `CoupledState n` (`Section 2.3`), proves that `X_t` follows
`coloredChainLaw hn x` while `u_t` and `v_t` follow `aldousChainLaw` started at `x` and `y`
respectively, proves almost-sure preservation of `IsCoupledInvariant` and almost-sure coalescence
`(ω t).u = (ω t).v` once the $3$-color stopping time $T$ (`coloredStoppingTime`) has elapsed, and
establishes **Lemma 2.1** (`lem:dtv-tailT`, line 2224):
$$
  \mathrm{d}^{(n)}(t) \le \sup_{x, y \in \mathcal{C}_n}
    \mathbb{P}\big[T > t \mid X_0 = \mathrm{AddColors}(x),\, Y_0 = \mathrm{AddColors}(y)\big].
$$

## Main declarations

- `coupledKernel`, `coupledChainLaw`, `aldousChainLaw`: Markov kernels and trajectory laws on
  `CoupledState n` and `CladogramN n`.
- `coupledChainLaw_map_projX`, `coupledChainLaw_map_projU`, `coupledChainLaw_map_projV`:
  marginal distribution identities along `X`, `u`, and `v`.
- `ae_isCoupledInvariant_coupledChainLaw`, `ae_u_eq_v_of_coloredStoppingTime_le`: almost-sure
  invariant preservation and coalescence of `u_t` and `v_t` by time $T$.
- `tvDistVec_aldousTransitionProb_le`, `aldousTvDist_le_sup_coupledStoppingTime_tail`,
  `aldousTvDist_le_sup_coloredStoppingTime_tail`, `aldousTvDist_le_coloredStoppingTime_tail`:
  pairwise total-variation bound and **Lemma 2.1**.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 2.3 (`\label{s: definition of the two-step coupling}`, Lemma `\label{lem:dtv-tailT}`,
lines 2210–2228).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Finset Matrix Nat
open Finset MeasureTheory PhylogeneticTree ProbabilityTheory SimpleGraph TauCeti.Probability

namespace Papers.arxiv_2609_16955

/-! ### 1. Coupled Trajectory Law, Marginal Laws, and Almost-Sure Coalescence -/

/-- One-step Markov kernel on `CoupledState n` ($n \ge 4$). -/
noncomputable def coupledKernel {n : ℕ} (hn : 4 ≤ n) :
    Kernel (CoupledState n) (CoupledState n) :=
  stochasticMatrixKernel (isStochasticMatrix_coupledMatrix hn)

/-- `coupledKernel hn` is a Markov kernel. -/
instance instIsMarkovKernelCoupledKernel {n : ℕ} (hn : 4 ≤ n) :
    IsMarkovKernel (coupledKernel hn) :=
  instIsMarkovKernelStochasticMatrixKernel (isStochasticMatrix_coupledMatrix hn)

/-- Trajectory law of the multicolor coupling started from
`(addColors hn x, addColors hn y, x, y)`. -/
noncomputable def coupledChainLaw {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    Measure (ℕ → CoupledState n) :=
  markovChainLaw (Measure.dirac (initCoupledState hn x y)) (coupledKernel hn)

/-- `coupledChainLaw hn x y` is a probability measure. -/
instance instIsProbabilityMeasureCoupledChainLaw {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    IsProbabilityMeasure (coupledChainLaw hn x y) := by
  unfold coupledChainLaw
  infer_instance

/-- Trajectory law of the Aldous Markov chain on `CladogramN n` ($n \ge 3$) started at `x`. -/
noncomputable def aldousChainLaw {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)]
    (x : CladogramN n) : Measure (ℕ → CladogramN n) :=
  @markovChainLaw (CladogramN n) _ (Measure.dirac x) (aldousKernel hn)
    (isMarkovKernel_aldousKernel hn)

/-- `aldousChainLaw hn x` is a probability measure. -/
theorem isProbabilityMeasure_aldousChainLaw {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)]
    (x : CladogramN n) : IsProbabilityMeasure (aldousChainLaw hn x) := by
  unfold aldousChainLaw
  have _ := isMarkovKernel_aldousKernel hn
  infer_instance

private lemma coloredKernel_eq {n : ℕ} (hn : 4 ≤ n) :
    coloredKernel hn = stochasticMatrixKernel (isStochasticMatrix_coloredMatrix hn) := rfl

private lemma coloredChainLaw_eq {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    coloredChainLaw hn x = markovChainLaw (Measure.dirac (addColors hn x)) (coloredKernel hn) :=
  rfl

private lemma measurable_projX (n : ℕ) :
    Measurable fun (ω : ℕ → CoupledState n) (s : ℕ) ↦ (ω s).X :=
  measurable_pi_iff.mpr fun s ↦
    (measurable_of_countable CoupledState.X).comp (measurable_pi_apply s)

private lemma measurable_projU (n : ℕ) [MeasurableSpace (CladogramN n)] :
    Measurable fun (ω : ℕ → CoupledState n) (s : ℕ) ↦ (ω s).u :=
  measurable_pi_iff.mpr fun s ↦
    (measurable_of_countable CoupledState.u).comp (measurable_pi_apply s)

private lemma measurable_projV (n : ℕ) [MeasurableSpace (CladogramN n)] :
    Measurable fun (ω : ℕ → CoupledState n) (s : ℕ) ↦ (ω s).v :=
  measurable_pi_iff.mpr fun s ↦
    (measurable_of_countable CoupledState.v).comp (measurable_pi_apply s)

/-- Pushing `coupledChainLaw hn x y` forward to the `X` coordinate yields `coloredChainLaw hn x`. -/
theorem coupledChainLaw_map_projX {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    (coupledChainLaw hn x y).map (fun ω t ↦ (ω t).X) = coloredChainLaw hn x := by
  have hf : Measurable (CoupledState.X (n := n)) := measurable_of_countable _
  have hkern : ∀ s : CoupledState n,
      (coupledKernel hn s).map CoupledState.X = coloredKernel hn s.X := by
    intro s
    rw [coupledKernel, coloredKernel_eq, stochasticMatrixKernel_map_eq_iff]
    exact sum_coupledMatrix_projX hn s
  rw [coupledChainLaw, coloredChainLaw_eq,
    Measure.markovChainLaw_map_comp _ (coupledKernel hn) (coloredKernel hn) hf hkern,
    Measure.map_dirac' hf]
  simp

/-- Pushing `coupledChainLaw hn x y` forward to the `u` coordinate yields
`aldousChainLaw (by omega) x`. -/
theorem coupledChainLaw_map_projU {n : ℕ} (hn : 4 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)]
    (x y : CladogramN n) :
    (coupledChainLaw hn x y).map (fun ω t ↦ (ω t).u) = aldousChainLaw (by omega) x := by
  have h3 : 3 ≤ n := by omega
  let _ := isMarkovKernel_aldousKernel h3
  have hf : Measurable (CoupledState.u (n := n)) := measurable_of_countable _
  have hkern : ∀ s : CoupledState n,
      (coupledKernel hn s).map CoupledState.u = aldousKernel h3 s.u := by
    intro s
    rw [coupledKernel, aldousKernel_def, stochasticMatrixKernel_map_eq_iff]
    exact sum_coupledMatrix_projU hn s
  rw [coupledChainLaw, aldousChainLaw,
    Measure.markovChainLaw_map_comp _ (coupledKernel hn) (aldousKernel h3) hf hkern,
    Measure.map_dirac' hf]
  simp

/-- Pushing `coupledChainLaw hn x y` forward to the `v` coordinate yields
`aldousChainLaw (by omega) y`. -/
theorem coupledChainLaw_map_projV {n : ℕ} (hn : 4 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)]
    (x y : CladogramN n) :
    (coupledChainLaw hn x y).map (fun ω t ↦ (ω t).v) = aldousChainLaw (by omega) y := by
  have h3 : 3 ≤ n := by omega
  let _ := isMarkovKernel_aldousKernel h3
  have hf : Measurable (CoupledState.v (n := n)) := measurable_of_countable _
  have hkern : ∀ s : CoupledState n,
      (coupledKernel hn s).map CoupledState.v = aldousKernel h3 s.v := by
    intro s
    rw [coupledKernel, aldousKernel_def, stochasticMatrixKernel_map_eq_iff]
    exact sum_coupledMatrix_projV hn s
  rw [coupledChainLaw, aldousChainLaw,
    Measure.markovChainLaw_map_comp _ (coupledKernel hn) (aldousKernel h3) hf hkern,
    Measure.map_dirac' hf]
  simp

private lemma coupledKernel_compl_invariant_eq_zero {n : ℕ} (hn : 4 ≤ n)
    {s : CoupledState n} (hs : IsCoupledInvariant s) :
    coupledKernel hn s {t : CoupledState n | ¬ IsCoupledInvariant t} = 0 := by
  rw [coupledKernel, stochasticMatrixKernel_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases ht : IsCoupledInvariant t
  · have hnot : t ∉ {u : CoupledState n | ¬ IsCoupledInvariant u} := fun h ↦ h ht
    rw [Set.indicator_of_notMem hnot, mul_zero]
  · have hnot : ¬ 0 < coupledMatrix n s t := fun hpos ↦
      ht (coupledMatrix_pos_preserves_invariant hs hpos)
    have hzero : coupledMatrix n s t = 0 :=
      le_antisymm (not_lt.mp hnot) ((isStochasticMatrix_coupledMatrix hn).nonneg s t)
    simp [hzero]

private lemma coupledChainLaw_step_not_invariant {n : ℕ} (hn : 4 ≤ n)
    (x y : CladogramN n) (s : ℕ) :
    coupledChainLaw hn x y
      {ω : ℕ → CoupledState n |
        IsCoupledInvariant (ω s) ∧ ¬ IsCoupledInvariant (ω (s + 1))} = 0 := by
  let B : Set (CoupledState n × CoupledState n) :=
    {p | IsCoupledInvariant p.1 ∧ ¬ IsCoupledInvariant p.2}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hmp : Measurable fun ω : ℕ → CoupledState n ↦ (ω s, ω (s + 1)) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply (s + 1))
  have hpre :
      {ω : ℕ → CoupledState n |
        IsCoupledInvariant (ω s) ∧ ¬ IsCoupledInvariant (ω (s + 1))} =
        (fun ω ↦ (ω s, ω (s + 1))) ⁻¹' B := rfl
  rw [hpre, ← Measure.map_apply hmp hB, coupledChainLaw, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hB]
  have hsec : ∀ a : CoupledState n, coupledKernel hn a (Prod.mk a ⁻¹' B) = 0 := by
    intro a
    by_cases ha : IsCoupledInvariant a
    · have hset : Prod.mk a ⁻¹' B = {t : CoupledState n | ¬ IsCoupledInvariant t} := by
        ext t
        change (IsCoupledInvariant a ∧ ¬ IsCoupledInvariant t) ↔ ¬ IsCoupledInvariant t
        exact ⟨And.right, fun ht ↦ ⟨ha, ht⟩⟩
      rw [hset]
      exact coupledKernel_compl_invariant_eq_zero hn ha
    · have hset : Prod.mk a ⁻¹' B = ∅ := by
        ext t
        change (IsCoupledInvariant a ∧ ¬ IsCoupledInvariant t) ↔ False
        exact ⟨fun h ↦ ha h.1, False.elim⟩
      simp [hset]
  simp [hsec]

/-- Under `coupledChainLaw hn x y`, almost surely every state `ω t` satisfies
`IsCoupledInvariant (ω t)`. -/
theorem ae_isCoupledInvariant_coupledChainLaw {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    ∀ᵐ ω ∂(coupledChainLaw hn x y), ∀ t : ℕ, IsCoupledInvariant (ω t) := by
  have h0 : ∀ᵐ ω ∂(coupledChainLaw hn x y), ω 0 = initCoupledState hn x y := by
    rw [coupledChainLaw]
    exact markovChainLaw_dirac_ae_apply_zero (coupledKernel hn) (initCoupledState hn x y)
  have hstep : ∀ᵐ ω ∂(coupledChainLaw hn x y),
      ∀ s : ℕ, IsCoupledInvariant (ω s) → IsCoupledInvariant (ω (s + 1)) := by
    rw [ae_all_iff]
    intro s
    rw [ae_iff]
    have heq :
        {ω : ℕ → CoupledState n |
          ¬ (IsCoupledInvariant (ω s) → IsCoupledInvariant (ω (s + 1)))} =
        {ω : ℕ → CoupledState n |
          IsCoupledInvariant (ω s) ∧ ¬ IsCoupledInvariant (ω (s + 1))} := by
      ext ω
      simp [not_imp]
    rw [heq]
    exact coupledChainLaw_step_not_invariant hn x y s
  filter_upwards [h0, hstep] with ω hω0 hωs t
  induction t with
  | zero =>
      rw [hω0]
      exact isCoupledInvariant_initCoupledState hn x y
  | succ k ih =>
      exact hωs k ih

/-- Under `coupledChainLaw hn x y`, almost surely whenever
`coloredStoppingTime (fun s ↦ (ω s).X) ≤ t`, both uncolored chains have coalesced
(`(ω t).u = (ω t).v`). -/
theorem ae_u_eq_v_of_coloredStoppingTime_le {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    ∀ᵐ ω ∂(coupledChainLaw hn x y),
      ∀ t : ℕ, coloredStoppingTime (fun s ↦ (ω s).X) ≤ (t : ℕ∞) → (ω t).u = (ω t).v := by
  have hae_abs :
      ∀ᵐ ω ∂(coupledChainLaw hn x y),
        ∀ ⦃s u : ℕ⦄, s ≤ u → (ω s).X.numColors = 3 → (ω u).X = (ω s).X := by
    have hae := ae_absorbed_coloredChainLaw hn x
    rw [← coupledChainLaw_map_projX hn x y] at hae
    exact ae_of_ae_map (measurable_projX n).aemeasurable hae
  filter_upwards [ae_isCoupledInvariant_coupledChainLaw hn x y, hae_abs] with ω hinv habs t hle
  obtain ⟨hs_le, hs3⟩ := toNat_coloredStoppingTime_spec hle
  have htX : (ω t).X = (ω (coloredStoppingTime (fun s ↦ (ω s).X)).toNat).X :=
    habs hs_le hs3
  have ht3 : (ω t).X.numColors = 3 := htX ▸ hs3
  exact (eq_of_isCoupledInvariant_of_numColors_eq_three (hinv t) ht3).2

/-! ### 2. Total-Variation Comparison and Lemma 2.1 (`lem:dtv-tailT`) -/

private lemma stochasticMatrixKernel_pow_apply_singleton {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    ∀ (t : ℕ) (x y : S), (stochasticMatrixKernel hP ^ t) x {y} = ENNReal.ofReal ((P ^ t) x y)
  | 0, x, y => by
      have _ : MeasurableSingletonClass S := DiscreteMeasurableSpace.toMeasurableSingletonClass
      rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply, Matrix.one_apply,
        Measure.dirac_apply' x (DiscreteMeasurableSpace.forall_measurableSet _)]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
  | t + 1, x, y => by
      have _ : MeasurableSingletonClass S := DiscreteMeasurableSpace.toMeasurableSingletonClass
      rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (DiscreteMeasurableSpace.forall_measurableSet _),
        lintegral_countable']
      simp_rw [stochasticMatrixKernel_apply_singleton,
        stochasticMatrixKernel_pow_apply_singleton hP t x]
      rw [tsum_fintype, pow_succ, Matrix.mul_apply,
        ENNReal.ofReal_sum_of_nonneg fun z _ ↦
          mul_nonneg ((hP.pow t).nonneg x z) (hP.nonneg z y)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_comm, ← ENNReal.ofReal_mul ((hP.pow t).nonneg x z)]

private lemma aldousChainLaw_map_eval {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)]
    (t : ℕ) (x : CladogramN n) :
    (aldousChainLaw hn x).map (fun ω ↦ ω t) =
      (isProbDist_aldousTransitionProb hn t x).toPMF.toMeasure := by
  have _ : MeasurableSingletonClass (CladogramN n) :=
    DiscreteMeasurableSpace.toMeasurableSingletonClass
  have _ := isMarkovKernel_aldousKernel hn
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [aldousChainLaw, Measure.markovChainLaw_map_eval,
    Measure.bind_apply (DiscreteMeasurableSpace.forall_measurableSet _)
      (Kernel.measurable _).aemeasurable]
  rw [lintegral_dirac' _ (by fun_prop)]
  rw [aldousKernel_def,
    stochasticMatrixKernel_pow_apply_singleton (isStochasticMatrix_aldousMatrix hn),
    PMF.toMeasure_apply_singleton _ _ (DiscreteMeasurableSpace.forall_measurableSet _),
    IsProbDist.toPMF_apply]
  rfl

private lemma coupledTailReal_eq_coloredTailReal {n : ℕ} (hn : 4 ≤ n) (t : ℕ)
    (x y : CladogramN n) :
    (coupledChainLaw hn x y).real {ω | (t : ℕ∞) < coloredStoppingTime (fun s ↦ (ω s).X)} =
      (coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω} := by
  rw [Measure.real, Measure.real, ← coupledChainLaw_map_projX hn x y,
    Measure.map_apply (measurable_projX n) (measurableSet_coe_lt_coloredStoppingTime t)]
  rfl

private lemma tvDistVec_aldousTransitionProb_le_aux {n : ℕ} (hn : 4 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)]
    (t : ℕ) (x y : CladogramN n) :
    tvDistVec (aldousTransitionProb n t x) (aldousTransitionProb n t y) ≤
      (coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω} := by
  have hms : MeasurableSingletonClass (CladogramN n) :=
    DiscreteMeasurableSpace.toMeasurableSingletonClass
  have hdiag : MeasurableSet (Set.diagonal (CladogramN n)) := by
    have _ : Countable (CladogramN n) := Finite.to_countable
    exact (Set.to_countable (Set.diagonal (CladogramN n))).measurableSet
  have hmeq : MeasurableEq (CladogramN n) := ⟨hdiag⟩
  let ξ : (ℕ → CoupledState n) → CladogramN n := fun ω ↦ (ω t).u
  let η : (ℕ → CoupledState n) → CladogramN n := fun ω ↦ (ω t).v
  have hξ_meas : Measurable ξ :=
    (measurable_of_countable CoupledState.u).comp (measurable_pi_apply t)
  have hη_meas : Measurable η :=
    (measurable_of_countable CoupledState.v).comp (measurable_pi_apply t)
  have hξ_map : (coupledChainLaw hn x y).map ξ =
      (isProbDist_aldousTransitionProb (by omega) t x).toPMF.toMeasure := by
    change (coupledChainLaw hn x y).map ((fun ω' : ℕ → CladogramN n ↦ ω' t) ∘
        fun ω s ↦ (ω s).u) = _
    rw [← Measure.map_map (measurable_pi_apply t) (measurable_projU n),
      coupledChainLaw_map_projU hn x y, aldousChainLaw_map_eval (by omega) t x]
  have hη_map : (coupledChainLaw hn x y).map η =
      (isProbDist_aldousTransitionProb (by omega) t y).toPMF.toMeasure := by
    change (coupledChainLaw hn x y).map ((fun ω' : ℕ → CladogramN n ↦ ω' t) ∘
        fun ω s ↦ (ω s).v) = _
    rw [← Measure.map_map (measurable_pi_apply t) (measurable_projV n),
      coupledChainLaw_map_projV hn x y, aldousChainLaw_map_eval (by omega) t y]
  have hξ_law : HasLaw ξ (isProbDist_aldousTransitionProb (by omega) t x).toPMF.toMeasure
      (coupledChainLaw hn x y) := ⟨hξ_meas.aemeasurable, hξ_map⟩
  have hη_law : HasLaw η (isProbDist_aldousTransitionProb (by omega) t y).toPMF.toMeasure
      (coupledChainLaw hn x y) := ⟨hη_meas.aemeasurable, hη_map⟩
  have htv := tvDist_le_two_mul_measureReal_ne_of_hasLaw hξ_law hη_law
  rw [← two_mul_tvDistVec_eq_tvDist (isProbDist_aldousTransitionProb (by omega) t x)
    (isProbDist_aldousTransitionProb (by omega) t y)] at htv
  have hne_le_enn :
      coupledChainLaw hn x y {ω | ξ ω ≠ η ω} ≤
        coupledChainLaw hn x y {ω | (t : ℕ∞) < coloredStoppingTime (fun s ↦ (ω s).X)} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_u_eq_v_of_coloredStoppingTime_le hn x y] with ω hω hne
    by_contra! hle
    exact hne (hω t hle)
  have hne_le : (coupledChainLaw hn x y).real {ω | ξ ω ≠ η ω} ≤
      (coupledChainLaw hn x y).real {ω | (t : ℕ∞) < coloredStoppingTime (fun s ↦ (ω s).X)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) hne_le_enn
  rw [coupledTailReal_eq_coloredTailReal hn t x y] at hne_le
  linarith

/-- Pairwise total-variation bound between $p_t(x, \cdot)$ and $p_t(y, \cdot)$ via the colored
coalescence stopping time $T$. -/
theorem tvDistVec_aldousTransitionProb_le {n : ℕ} (hn : 4 ≤ n) (t : ℕ)
    (x y : CladogramN n) :
    tvDistVec (aldousTransitionProb n t x) (aldousTransitionProb n t y) ≤
      (coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω} := by
  let _ : MeasurableSpace (CladogramN n) := ⊤
  let _ : DiscreteMeasurableSpace (CladogramN n) := ⟨fun _ ↦ trivial⟩
  exact tvDistVec_aldousTransitionProb_le_aux hn t x y

/-- Coupled-chain upper bound on worst-case total-variation distance via the tail of $T$:
$$
  \mathrm{d}^{(n)}(t) \le \sup_{x, y \in \mathcal{C}_n}
    \mathbb{P}\big[T > t \mid X_0 = \mathrm{AddColors}(x),\, Y_0 = \mathrm{AddColors}(y)\big].
$$ -/
theorem aldousTvDist_le_sup_coupledStoppingTime_tail {n : ℕ} (hn : 4 ≤ n) (t : ℕ) :
    aldousTvDist n t ≤
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr
          (nonempty_prod.mpr ⟨nonempty_cladogramN (by omega), nonempty_cladogramN (by omega)⟩))
        (fun p : CladogramN n × CladogramN n ↦
          (coupledChainLaw hn p.1 p.2).real
            {ω | (t : ℕ∞) < coloredStoppingTime (fun s ↦ (ω s).X)}) := by
  have _ : Nonempty (CladogramN n) := nonempty_cladogramN (by omega : 2 ≤ n)
  rw [aldousTvDist_eq_sup' (by omega : 3 ≤ n) t]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hstat := (isStationaryMeasure_aldousMatrix (by omega : 3 ≤ n)).pow t
  have heq_row : uniformCladogramDist n =
      uniformCladogramDist n ᵥ* (aldousMatrix n ^ t) :=
    ((isStationaryMeasure_iff _ _).mp hstat).symm
  have hconv : tvDistVec (aldousTransitionProb n t x) (uniformCladogramDist n) ≤
      ∑ y : CladogramN n, uniformCladogramDist n y *
        tvDistVec (aldousTransitionProb n t x) (aldousTransitionProb n t y) := by
    rw [tvDistVec_comm]
    calc tvDistVec (uniformCladogramDist n) (aldousTransitionProb n t x)
        = tvDistVec (uniformCladogramDist n ᵥ* (aldousMatrix n ^ t))
            (aldousTransitionProb n t x) := by rw [← heq_row]
      _ ≤ ∑ y : CladogramN n, uniformCladogramDist n y *
            tvDistVec (aldousTransitionProb n t y) (aldousTransitionProb n t x) :=
          Matrix.tvDistVec_vecMul_le_sum (aldousMatrix n ^ t) (aldousTransitionProb n t x)
            (isProbDist_uniformCladogramDist (by omega : 2 ≤ n))
      _ = ∑ y : CladogramN n, uniformCladogramDist n y *
            tvDistVec (aldousTransitionProb n t x) (aldousTransitionProb n t y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [tvDistVec_comm]
  let M : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr
      (nonempty_prod.mpr ⟨nonempty_cladogramN (by omega), nonempty_cladogramN (by omega)⟩))
    (fun p : CladogramN n × CladogramN n ↦
      (coupledChainLaw hn p.1 p.2).real
        {ω | (t : ℕ∞) < coloredStoppingTime (fun s ↦ (ω s).X)})
  calc tvDistVec (aldousTransitionProb n t x) (uniformCladogramDist n)
      ≤ ∑ y : CladogramN n, uniformCladogramDist n y *
          tvDistVec (aldousTransitionProb n t x) (aldousTransitionProb n t y) := hconv
    _ ≤ ∑ y : CladogramN n, uniformCladogramDist n y * M := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_
          ((isProbDist_uniformCladogramDist (by omega : 2 ≤ n)).nonneg y)
        exact (tvDistVec_aldousTransitionProb_le hn t x y).trans
          (((coupledTailReal_eq_coloredTailReal hn t x y).symm).le.trans
            (Finset.le_sup' (f := fun p : CladogramN n × CladogramN n ↦
              (coupledChainLaw hn p.1 p.2).real
                {ω | (t : ℕ∞) < coloredStoppingTime (fun s ↦ (ω s).X)})
              (Finset.mem_univ (x, y))))
    _ = M := by
        rw [← Finset.sum_mul, (isProbDist_uniformCladogramDist (by omega : 2 ≤ n)).sum_eq_one,
          one_mul]

/-- Marginal colored-chain upper bound on worst-case total-variation distance:
$$
  \mathrm{d}^{(n)}(t) \le \sup_{x \in \mathcal{C}_n} \mathbb{P}_x(T > t).
$$ -/
theorem aldousTvDist_le_sup_coloredStoppingTime_tail {n : ℕ} (hn : 4 ≤ n) (t : ℕ) :
    aldousTvDist n t ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (nonempty_cladogramN (by omega)))
        (fun x : CladogramN n ↦
          (coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω}) := by
  have _ : Nonempty (CladogramN n) := nonempty_cladogramN (by omega : 2 ≤ n)
  refine (aldousTvDist_le_sup_coupledStoppingTime_tail hn t).trans ?_
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  rw [coupledTailReal_eq_coloredTailReal hn t p.1 p.2]
  exact Finset.le_sup' (f := fun x : CladogramN n ↦
    (coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω}) (Finset.mem_univ p.1)

/-- Initial-state-independent stopping-time bound: since the distribution of $T$ under
`coloredChainLaw hn x` does not depend on $x \in \mathcal{C}_n$,
$\mathrm{d}^{(n)}(t) \le \mathbb{P}_x(T > t)$ for every $x \in \mathcal{C}_n$. -/
theorem aldousTvDist_le_coloredStoppingTime_tail {n : ℕ} (hn : 4 ≤ n) (t : ℕ)
    (x : CladogramN n) :
    aldousTvDist n t ≤
      (coloredChainLaw hn x).real {ω | (t : ℕ∞) < coloredStoppingTime ω} := by
  refine (aldousTvDist_le_sup_coloredStoppingTime_tail hn t).trans ?_
  refine Finset.sup'_le _ _ fun z _ ↦ ?_
  exact (coloredChainLaw_real_coloredStoppingTime_gt_eq hn z x t).le

end Papers.arxiv_2609_16955
