module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Papers.arxiv_2605_12084.Defs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hidden-Parameter MDP Trajectory Factorization, Score Decomposition, and Gaussian Models

Measure-theoretic trajectory factorization, exploration-objective splitting, additive score
decomposition, least-squares rollout matching, extended-Kalman precision updates, and concrete
linear-Gaussian MDP models for Youwei Yu, Jionghao Wang, Zhengming Yu, Wenping Wang, and Lantao
Liu, *Learning What Matters: Adaptive Information-Theoretic Objectives for Robot Exploration*,
`arXiv:2605.12084v1` (DOI: `10.15607/RSS.2026.XXII.137`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12084.trajSplitEquiv`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.measurePreserving_trajSplitEquiv`
* `Papers.arxiv_2605_12084.HiddenParamMDP.trajDensity_succ`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.isProbabilityMeasure_trajMeasure`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.isProbabilityMeasure_fixedActionRolloutMeasure`
* `Papers.arxiv_2605_12084.HiddenParamMDP.trajExplorationReturn_eq_task_add_bonus`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.policyExplorationObjective_eq_add`
* `Papers.arxiv_2605_12084.HiddenParamMDP.trajLogLikelihood_eq_add_sum`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.trajScore_eq_sum_stepScore`
* `Papers.arxiv_2605_12084.norm_sq_sub_embedFixedActionRollout`,
  `Papers.arxiv_2605_12084.posDef_ekfCovUpdate`, `Papers.arxiv_2605_12084.gaussianLinearMDP`

## Source correspondence

* `main.tex` (`arXiv:2605.12084v1`): Eq. (1)–(6), Definition 1, and Appendix B
  (trajectory log-likelihood and additive score decomposition).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12084

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology InnerProductSpace

/-! ### Prefix-Rollout Measure Splitting Helpers -/

private def rolloutProdRef {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ : Measure α) (ν : Measure β) (t : ℕ) :
    Measure (WithLp 2 (α × (PiLp 2 fun _ : Fin t ↦ β))) :=
  (μ₀.prod ((Measure.pi fun _ : Fin t ↦ ν).map (WithLp.toLp 2))).map (WithLp.toLp 2)

private def splitRolloutEquiv (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] (t : ℕ) :
    WithLp 2 (α × (PiLp 2 fun _ : Fin (t + 1) ↦ β)) ≃ᵐ
      WithLp 2 (α × (PiLp 2 fun _ : Fin t ↦ β)) × β :=
  let eSteps := (MeasurableEquiv.toLp 2 (∀ _ : Fin (t + 1), β)).symm.trans <|
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ β)
        (Fin.last t)).trans MeasurableEquiv.prodComm).trans <|
      (MeasurableEquiv.toLp 2 (∀ _ : Fin t, β)).prodCongr (MeasurableEquiv.refl _)
  (MeasurableEquiv.toLp 2 _).symm.trans <| ((MeasurableEquiv.refl α).prodCongr eSteps).trans <|
    MeasurableEquiv.prodAssoc.symm.trans <|
      (MeasurableEquiv.toLp 2 _).prodCongr (MeasurableEquiv.refl _)

private theorem splitRolloutEquiv_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (t : ℕ) (x : WithLp 2 (α × (PiLp 2 fun _ : Fin (t + 1) ↦ β))) :
    splitRolloutEquiv α β t x =
      (WithLp.toLp 2 ((WithLp.equiv 2 _ x).1,
        WithLp.toLp 2 fun k : Fin t ↦ (WithLp.equiv 2 _ (WithLp.equiv 2 _ x).2) k.castSucc),
        (WithLp.equiv 2 _ (WithLp.equiv 2 _ x).2) (Fin.last t)) := by
  ext : 1
  · change WithLp.toLp 2 ((WithLp.equiv 2 _ x).1,
      WithLp.toLp 2 ((Fin.last t).removeNth (WithLp.equiv 2 _ (WithLp.equiv 2 _ x).2))) = _
    congr 2; ext k; simp [Fin.removeNth_apply, Fin.succAbove_last]
  · rfl

private theorem sigmaFinite_rolloutProdRef {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ : Measure α) (ν : Measure β) [SigmaFinite μ₀] [SigmaFinite ν] (t : ℕ) :
    SigmaFinite (rolloutProdRef μ₀ ν t) := by
  have : SigmaFinite ((Measure.pi fun _ : Fin t ↦ ν).map (WithLp.toLp 2)) :=
    (MeasurableEquiv.toLp 2 (∀ _ : Fin t, β)).sigmaFinite_map
  exact (MeasurableEquiv.toLp 2 (α × (PiLp 2 fun _ : Fin t ↦ β))).sigmaFinite_map

private theorem measurePreserving_fst_rolloutProdRef_zero {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ₀ : Measure α) (ν : Measure β) :
    MeasurePreserving
      (fun x : WithLp 2 (α × (PiLp 2 fun _ : Fin 0 ↦ β)) ↦ (WithLp.equiv 2 _ x).1)
      (rolloutProdRef μ₀ ν 0) μ₀ := by
  have : ∀ i : Fin 0, IsProbabilityMeasure ν := fun i ↦ i.elim0
  let tail0 : Measure (PiLp 2 fun _ : Fin 0 ↦ β) :=
    (Measure.pi fun _ : Fin 0 ↦ ν).map (WithLp.toLp 2)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin 0 → β) → PiLp 2 fun _ : Fin 0 ↦ β) :=
    (MeasurableEquiv.toLp 2 _).measurable
  have : IsProbabilityMeasure tail0 := ⟨by
    dsimp only [tail0]; rw [Measure.map_apply htoLp MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  exact (measurePreserving_fst (μ := μ₀) (ν := tail0)).comp
    ((MeasurableEquiv.toLp 2 (α × (PiLp 2 fun _ : Fin 0 ↦ β))).measurable.measurePreserving _).symm

private theorem measurePreserving_splitRolloutEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ₀ : Measure α) (ν : Measure β)
    [SigmaFinite μ₀] [SigmaFinite ν] (t : ℕ) :
    MeasurePreserving (splitRolloutEquiv α β t)
      (rolloutProdRef μ₀ ν (t + 1)) ((rolloutProdRef μ₀ ν t).prod ν) := by
  let piT := (Measure.pi fun _ : Fin t ↦ ν).map (WithLp.toLp 2)
  let piSucc := (Measure.pi fun _ : Fin (t + 1) ↦ ν).map (WithLp.toLp 2)
  have : SigmaFinite piT := (MeasurableEquiv.toLp 2 (∀ _ : Fin t, β)).sigmaFinite_map
  have : SigmaFinite piSucc := (MeasurableEquiv.toLp 2 (∀ _ : Fin (t + 1), β)).sigmaFinite_map
  have hT := (MeasurableEquiv.toLp 2 (∀ _ : Fin t, β)).measurable.measurePreserving
    (Measure.pi fun _ : Fin t ↦ ν)
  have hSucc := ((MeasurableEquiv.toLp 2 (∀ _ : Fin (t + 1), β)).measurable.measurePreserving
    (Measure.pi fun _ : Fin (t + 1) ↦ ν)).symm
  have hSwap : MeasurePreserving MeasurableEquiv.prodComm
      (ν.prod (Measure.pi fun _ : Fin t ↦ ν)) ((Measure.pi fun _ : Fin t ↦ ν).prod ν) :=
    ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
  have hSteps := (hT.prod (MeasurePreserving.id ν)).comp <|
    (hSwap.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ ν)
      (Fin.last t))).comp hSucc
  exact (((MeasurableEquiv.toLp 2 _).measurable.measurePreserving _).prod
    (MeasurePreserving.id ν)).comp <| (measurePreserving_prodAssoc μ₀ piT ν).symm.comp <|
      ((MeasurePreserving.id μ₀).prod hSteps).comp
        ((MeasurableEquiv.toLp 2 _).measurable.measurePreserving _).symm

private theorem integrable_and_lintegral_eq_one_of_integral_eq_one {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂μ = 1) : Integrable f μ ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1 := by
  have hint : Integrable f μ := by
    by_contra hni; rw [integral_undef hni] at hf_int; norm_num at hf_int
  exact ⟨hint, by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf_nn), hf_int,
      ENNReal.ofReal_one]⟩

private def rolloutMarkovDensity {α β : Type*} (nextS : β → α) (f₀ : α → ℝ) {t : ℕ}
    (K : Fin t → α → β → ℝ) (w : WithLp 2 (α × (PiLp 2 fun _ : Fin t ↦ β))) : ℝ :=
  let x₀ := (WithLp.equiv 2 _ w).1
  let steps := WithLp.equiv 2 _ (WithLp.equiv 2 _ w).2
  f₀ x₀ * ∏ k : Fin t, K k (Fin.cases x₀ (fun j ↦ nextS (steps j)) k.castSucc) (steps k)

private theorem lintegral_rolloutMarkovDensity_eq_one {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ₀ : Measure α) (ν : Measure β)
    [SigmaFinite μ₀] [SigmaFinite ν] (nextS : β → α) (hnextS : Measurable nextS)
    (f₀ : α → ℝ) (hf₀_aem : AEMeasurable f₀ μ₀) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂μ₀ = 1) :
    ∀ (t : ℕ) (K : Fin t → α → β → ℝ),
      (∀ k, Measurable (Function.uncurry (K k))) → (∀ k x b, 0 ≤ K k x b) →
      (∀ k x, ∫⁻ b, ENNReal.ofReal (K k x b) ∂ν = 1) →
      AEMeasurable (rolloutMarkovDensity nextS f₀ K) (rolloutProdRef μ₀ ν t) ∧
        ∫⁻ w, ENNReal.ofReal (rolloutMarkovDensity nextS f₀ K w) ∂(rolloutProdRef μ₀ ν t) = 1
  | 0, K, _, _, _ => by
    have hmp0 := measurePreserving_fst_rolloutProdRef_zero μ₀ ν
    rw [show rolloutMarkovDensity nextS f₀ K = fun w ↦ f₀ ((WithLp.equiv 2 _ w).1)
      from funext fun w ↦ by simp [rolloutMarkovDensity]]
    refine ⟨hf₀_aem.comp_quasiMeasurePreserving hmp0.quasiMeasurePreserving, ?_⟩
    change ∫⁻ w, (fun x ↦ ENNReal.ofReal (f₀ x)) ((WithLp.equiv 2 _ w).1)
      ∂rolloutProdRef μ₀ ν 0 = 1
    have haem_map : AEMeasurable (fun x ↦ ENNReal.ofReal (f₀ x))
        (Measure.map (fun x : WithLp 2 (α × (PiLp 2 fun _ : Fin 0 ↦ β)) ↦
          (WithLp.equiv 2 _ x).1) (rolloutProdRef μ₀ ν 0)) := by
      rw [hmp0.map_eq]; exact hf₀_aem.ennreal_ofReal
    rw [← hmp0.map_eq, lintegral_map' haem_map hmp0.aemeasurable] at hf₀_lint; exact hf₀_lint
  | n + 1, K, hKm, hKnn, hKlint => by
    let K_init : Fin n → α → β → ℝ := fun k ↦ K k.castSucc
    obtain ⟨haem_n, hlint_n⟩ := lintegral_rolloutMarkovDensity_eq_one μ₀ ν nextS hnextS f₀
      hf₀_aem hf₀_nn hf₀_lint n K_init (fun k ↦ hKm k.castSucc) (fun k ↦ hKnn k.castSucc)
      (fun k ↦ hKlint k.castSucc)
    have : SigmaFinite (rolloutProdRef μ₀ ν n) := sigmaFinite_rolloutProdRef μ₀ ν n
    let e := splitRolloutEquiv α β n
    have he_mp := measurePreserving_splitRolloutEquiv μ₀ ν n
    let stAt : ∀ i : Fin (n + 1), WithLp 2 (α × (PiLp 2 fun _ : Fin n ↦ β)) → α :=
      Fin.cases (fun u ↦ (WithLp.equiv 2 _ u).1)
        (fun k u ↦ nextS ((WithLp.equiv 2 _ (WithLp.equiv 2 _ u).2) k))
    have hst_meas : Measurable (stAt (Fin.last n)) :=
      Fin.cases (measurable_fst.comp (MeasurableEquiv.toLp 2 _).symm.measurable)
        (fun k ↦ hnextS.comp <| (measurable_pi_apply k).comp <|
          (MeasurableEquiv.toLp 2 _).symm.measurable.comp <|
            measurable_snd.comp (MeasurableEquiv.toLp 2 _).symm.measurable) (Fin.last n)
    let ker : WithLp 2 (α × (PiLp 2 fun _ : Fin n ↦ β)) × β → ℝ :=
      fun z ↦ K (Fin.last n) (stAt (Fin.last n) z.1) z.2
    have hker_m : Measurable ker :=
      (hKm (Fin.last n)).comp ((hst_meas.comp measurable_fst).prodMk measurable_snd)
    have hfac : ∀ w, rolloutMarkovDensity nextS f₀ K w =
        rolloutMarkovDensity nextS f₀ K_init (e w).1 * ker (e w) := fun w ↦ by
      simp only [rolloutMarkovDensity, e, splitRolloutEquiv_apply, Fin.prod_univ_castSucc,
        ← mul_assoc]
      congr 1
      · congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
        congr 1; exact Fin.cases rfl (fun _ ↦ rfl) k.castSucc
      · simp only [ker]; congr 1; exact Fin.cases rfl (fun _ ↦ rfl) (Fin.last n)
    have haem_p : AEMeasurable (fun z ↦ rolloutMarkovDensity nextS f₀ K_init z.1 * ker z)
        ((rolloutProdRef μ₀ ν n).prod ν) := haem_n.comp_fst.mul hker_m.aemeasurable
    refine ⟨?_, ?_⟩
    · rw [show rolloutMarkovDensity nextS f₀ K =
          (fun z ↦ rolloutMarkovDensity nextS f₀ K_init z.1 * ker z) ∘ e from funext hfac]
      exact (he_mp.aemeasurable_comp_iff e.measurableEmbedding).2 haem_p
    · simp_rw [hfac]
      rw [he_mp.lintegral_comp_emb e.measurableEmbedding
          (fun z ↦ ENNReal.ofReal (rolloutMarkovDensity nextS f₀ K_init z.1 * ker z)),
        lintegral_prod _ haem_p.ennreal_ofReal]
      have hinner : ∀ u, ∫⁻ b, ENNReal.ofReal (rolloutMarkovDensity nextS f₀ K_init u * ker (u, b))
          ∂ν = ENNReal.ofReal (rolloutMarkovDensity nextS f₀ K_init u) := fun u ↦ by
        have hd_nn : 0 ≤ rolloutMarkovDensity nextS f₀ K_init u :=
          mul_nonneg (hf₀_nn _) (Finset.prod_nonneg fun k _ ↦ hKnn k.castSucc _ _)
        simp_rw [show ∀ b, ENNReal.ofReal (rolloutMarkovDensity nextS f₀ K_init u * ker (u, b)) =
            ENNReal.ofReal (rolloutMarkovDensity nextS f₀ K_init u) *
              ENNReal.ofReal (K (Fin.last n) (stAt (Fin.last n) u) b)
          from fun _ ↦ ENNReal.ofReal_mul hd_nn]
        have hmK : Measurable (fun b ↦ K (Fin.last n) (stAt (Fin.last n) u) b) :=
          (hKm (Fin.last n)).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hmK.ennreal_ofReal, hKlint, mul_one]
      simp_rw [hinner]; exact hlint_n

/-! ### Trajectory Prefix Factorization and Induced Probability Measures -/

/-- State indexing along a truncated trajectory prefix agrees with cast-bounded state indexing on
the full trajectory. -/
@[simp]
theorem stateAt_trajTrunc {d_s d_a t T : ℕ} (ht : t ≤ T) (τ : TrajPrefix d_s d_a T)
    (i : Fin (t + 1)) :
    stateAt (trajTrunc ht τ) i = stateAt τ (Fin.castLE (Nat.add_le_add_right ht 1) i) :=
  Fin.cases (by simp) (fun k ↦ by simp [Fin.castLE_succ]) i

/-- Measurable equivalence splitting a length-$(t + 1)$ trajectory prefix into its length-$t$
prefix together with the final action-next-state transition pair $(a_t, s_{t+1})$. -/
def trajSplitEquiv (d_s d_a t : ℕ) :
    TrajPrefix d_s d_a (t + 1) ≃ᵐ TrajPrefix d_s d_a t × TrajStep d_s d_a :=
  splitRolloutEquiv (StateSpace d_s) (TrajStep d_s d_a) t

theorem trajSplitEquiv_def (d_s d_a t : ℕ) (τ : TrajPrefix d_s d_a (t + 1)) :
    trajSplitEquiv d_s d_a t τ =
      (trajTrunc (Nat.le_succ t) τ,
        WithLp.toLp 2 (actionAt τ (Fin.last t), nextStateAt τ (Fin.last t))) := by
  rw [trajSplitEquiv, splitRolloutEquiv_apply, trajTrunc_def, initState_def, actionAt_def,
    nextStateAt_def]; rfl

@[simp] theorem fst_trajSplitEquiv {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a (t + 1)) :
    (trajSplitEquiv d_s d_a t τ).1 = trajTrunc (Nat.le_succ t) τ := by rw [trajSplitEquiv_def]

@[simp] theorem snd_trajSplitEquiv {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a (t + 1)) :
    (trajSplitEquiv d_s d_a t τ).2 =
      WithLp.toLp 2 (actionAt τ (Fin.last t), nextStateAt τ (Fin.last t)) := by
  rw [trajSplitEquiv_def]

namespace HiddenParamMDP

variable {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)

/-- Reference product measure on a single transition pair $(a, s') \in \mathrm{TrajStep}\;d_s\;d_a$
induced by `actionRef` and `stateRef`. -/
def stepRef : Measure (TrajStep d_s d_a) := (M.actionRef.prod M.stateRef).map (WithLp.toLp 2)

theorem stepRef_def : M.stepRef = (M.actionRef.prod M.stateRef).map (WithLp.toLp 2) := by rfl

/-- Step-splitting equivalence preserves the trajectory reference measure `trajRef`. -/
theorem measurePreserving_trajSplitEquiv [SigmaFinite M.stateRef] [SigmaFinite M.actionRef]
    (t : ℕ) :
    MeasurePreserving (trajSplitEquiv d_s d_a t) (M.trajRef (t + 1))
      ((M.trajRef t).prod M.stepRef) := by
  have : SigmaFinite M.stepRef := by
    rw [M.stepRef_def]
    exact (MeasurableEquiv.toLp 2 (ActionSpace d_a × StateSpace d_s)).sigmaFinite_map
  have h1 : M.trajRef (t + 1) = rolloutProdRef M.stateRef M.stepRef (t + 1) := by
    rw [M.trajRef_def, M.stepRef_def]; rfl
  have h2 : M.trajRef t = rolloutProdRef M.stateRef M.stepRef t := by
    rw [M.trajRef_def, M.stepRef_def]; rfl
  rw [h1, h2]; exact measurePreserving_splitRolloutEquiv M.stateRef M.stepRef t

/-- Recursive one-step factorization of the induced trajectory-prefix density at step $t + 1$. -/
theorem trajDensity_succ (t : ℕ) (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (τ : TrajPrefix d_s d_a (t + 1)) :
    M.trajDensity (t + 1) π φ τ =
      M.trajDensity t π φ (trajTrunc (Nat.le_succ t) τ) *
        (π (stateAt τ (Fin.last t).castSucc) (actionAt τ (Fin.last t)) *
          M.transDensity (stateAt τ (Fin.last t).castSucc) (actionAt τ (Fin.last t)) φ
            (nextStateAt τ (Fin.last t))) := by
  rw [M.trajDensity_def (t + 1), M.trajDensity_def t, Fin.prod_univ_castSucc, ← mul_assoc,
    initState_trajTrunc]
  congr 2; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hst : stateAt (trajTrunc (Nat.le_succ t) τ) k.castSucc = stateAt τ k.castSucc.castSucc := by
    rw [stateAt_trajTrunc]; rfl
  have hac : actionAt (trajTrunc (Nat.le_succ t) τ) k = actionAt τ k.castSucc := by
    rw [actionAt_trajTrunc]; rfl
  have hns : nextStateAt (trajTrunc (Nat.le_succ t) τ) k = nextStateAt τ k.castSucc := by
    rw [nextStateAt_trajTrunc]; rfl
  rw [hst, hac, hns]

/-- Nonnegativity of `trajDensity` under nonnegativity of the initial, policy, and transition
densities. -/
theorem trajDensity_nonneg {t : ℕ} {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    {τ : TrajPrefix d_s d_a t} (h0 : 0 ≤ M.initDensity (initState τ))
    (hπ : ∀ k : Fin t, 0 ≤ π (stateAt τ k.castSucc) (actionAt τ k))
    (hP : ∀ k : Fin t,
      0 ≤ M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k)) :
    0 ≤ M.trajDensity t π φ τ := by
  rw [M.trajDensity_def]
  exact mul_nonneg h0 (Finset.prod_nonneg fun k _ ↦ mul_nonneg (hπ k) (hP k))

/-- Strict positivity of `trajDensity` under strict positivity of the initial, policy, and
transition densities. -/
theorem trajDensity_pos {t : ℕ} {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    {τ : TrajPrefix d_s d_a t} (h0 : 0 < M.initDensity (initState τ))
    (hπ : ∀ k : Fin t, 0 < π (stateAt τ k.castSucc) (actionAt τ k))
    (hP : ∀ k : Fin t,
      0 < M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k)) :
    0 < M.trajDensity t π φ τ := by
  rw [M.trajDensity_def]; exact mul_pos h0 (Finset.prod_pos fun k _ ↦ mul_pos (hπ k) (hP k))

/-- The induced trajectory measure `M.trajMeasure t π φ` is a probability measure whenever the
initial-state density, policy density, and transition density are nonnegative, measurable, and
normalize to $1$ with respect to `stateRef` and `actionRef`. -/
theorem isProbabilityMeasure_trajMeasure [SigmaFinite M.stateRef] [SigmaFinite M.actionRef]
    (t : ℕ) (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (h0_nn : ∀ s, 0 ≤ M.initDensity s) (h0_int : ∫ s, M.initDensity s ∂M.stateRef = 1)
    (hπ_meas : Measurable (Function.uncurry π)) (hπ_nn : ∀ s a, 0 ≤ π s a)
    (hπ_int : ∀ s, ∫ a, π s a ∂M.actionRef = 1)
    (hP_meas : Measurable (fun p : StateSpace d_s × ActionSpace d_a × StateSpace d_s ↦
      M.transDensity p.1 p.2.1 φ p.2.2))
    (hP_nn : ∀ s a s', 0 ≤ M.transDensity s a φ s')
    (hP_int : ∀ s a, ∫ s', M.transDensity s a φ s' ∂M.stateRef = 1) :
    IsProbabilityMeasure (M.trajMeasure t π φ) := by
  obtain ⟨h0_intg, h0_lint⟩ := integrable_and_lintegral_eq_one_of_integral_eq_one h0_nn h0_int
  have : SigmaFinite M.stepRef := by
    rw [M.stepRef_def]
    exact (MeasurableEquiv.toLp 2 (ActionSpace d_a × StateSpace d_s)).sigmaFinite_map
  let K : Fin t → StateSpace d_s → TrajStep d_s d_a → ℝ := fun _ s b ↦
    π s (WithLp.equiv 2 _ b).1 * M.transDensity s (WithLp.equiv 2 _ b).1 φ (WithLp.equiv 2 _ b).2
  have hKm : ∀ k, Measurable (Function.uncurry (K k)) := fun _ ↦ by
    have hb : Measurable (fun z : StateSpace d_s × TrajStep d_s d_a ↦
        (MeasurableEquiv.toLp 2 (ActionSpace d_a × StateSpace d_s)).symm z.2) :=
      (MeasurableEquiv.toLp 2 _).symm.measurable.comp measurable_snd
    exact (hπ_meas.comp (measurable_fst.prodMk (measurable_fst.comp hb))).mul
      (hP_meas.comp (measurable_fst.prodMk hb))
  have hKlint : ∀ k s, ∫⁻ b, ENNReal.ofReal (K k s b) ∂M.stepRef = 1 := fun k s ↦ by
    rw [M.stepRef_def]
    have hm : Measurable (fun p : ActionSpace d_a × StateSpace d_s ↦
        ENNReal.ofReal (π s p.1 * M.transDensity s p.1 φ p.2)) :=
      ((hπ_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (hP_meas.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
    have hm_b : Measurable (fun b : TrajStep d_s d_a ↦ ENNReal.ofReal (K k s b)) :=
      ((hKm k).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have htoLp : Measurable
        (WithLp.toLp 2 : ActionSpace d_a × StateSpace d_s → TrajStep d_s d_a) :=
      (MeasurableEquiv.toLp 2 _).measurable
    rw [lintegral_map hm_b htoLp]
    change ∫⁻ p, ENNReal.ofReal (π s p.1 * M.transDensity s p.1 φ p.2)
      ∂(M.actionRef.prod M.stateRef) = 1
    rw [lintegral_prod _ hm.aemeasurable]
    have ha : ∀ a, ∫⁻ s', ENNReal.ofReal (π s a * M.transDensity s a φ s') ∂M.stateRef =
        ENNReal.ofReal (π s a) := fun a ↦ by
      simp_rw [ENNReal.ofReal_mul (hπ_nn s a)]
      have hmP : Measurable (fun s' ↦ M.transDensity s a φ s') :=
        hP_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hmP.ennreal_ofReal,
        (integrable_and_lintegral_eq_one_of_integral_eq_one (hP_nn s a) (hP_int s a)).2, mul_one]
    simp_rw [ha]; exact (integrable_and_lintegral_eq_one_of_integral_eq_one (hπ_nn s) (hπ_int s)).2
  have hnext_m : Measurable (fun b : TrajStep d_s d_a ↦ (WithLp.equiv 2 _ b).2) :=
    measurable_snd.comp (MeasurableEquiv.toLp 2 _).symm.measurable
  have hd_eq : M.trajDensity t π φ =
      rolloutMarkovDensity (fun b : TrajStep d_s d_a ↦ (WithLp.equiv 2 _ b).2) M.initDensity K := by
    ext τ; rw [M.trajDensity_def]
    simp only [rolloutMarkovDensity, initState_def, actionAt_def, nextStateAt_def, K]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hst : stateAt τ k.castSucc = Fin.cases (WithLp.equiv 2 _ τ).1
        (fun j ↦ (WithLp.equiv 2 _ ((WithLp.equiv 2 _ (WithLp.equiv 2 _ τ).2) j)).2)
        k.castSucc := by rw [stateAt_def, initState_def]; simp_rw [nextStateAt_def]
    rw [hst]
  have href_eq : M.trajRef t = rolloutProdRef M.stateRef M.stepRef t := by
    rw [M.trajRef_def, M.stepRef_def]; rfl
  rw [isProbabilityMeasure_iff, M.trajMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hd_eq, href_eq]
  exact (lintegral_rolloutMarkovDensity_eq_one M.stateRef M.stepRef _ hnext_m M.initDensity
    h0_intg.aemeasurable h0_nn h0_lint t K hKm
    (fun _ _ _ ↦ mul_nonneg (hπ_nn _ _) (hP_nn _ _ _)) hKlint).2

/-- The fixed-action rollout measure `M.fixedActionRolloutMeasure A_seq φ` is a probability
measure whenever the initial-state density and transition densities are nonnegative, measurable,
and normalize to $1$ with respect to `stateRef`. -/
theorem isProbabilityMeasure_fixedActionRolloutMeasure [SigmaFinite M.stateRef]
    {t : ℕ} (A_seq : Fin t → ActionSpace d_a) (φ : ParamSpace m)
    (h0_nn : ∀ s, 0 ≤ M.initDensity s) (h0_int : ∫ s, M.initDensity s ∂M.stateRef = 1)
    (hP_meas : ∀ a, Measurable (fun p : StateSpace d_s × StateSpace d_s ↦
      M.transDensity p.1 a φ p.2))
    (hP_nn : ∀ s a s', 0 ≤ M.transDensity s a φ s')
    (hP_int : ∀ s a, ∫ s', M.transDensity s a φ s' ∂M.stateRef = 1) :
    IsProbabilityMeasure (M.fixedActionRolloutMeasure A_seq φ) := by
  obtain ⟨h0_intg, h0_lint⟩ := integrable_and_lintegral_eq_one_of_integral_eq_one h0_nn h0_int
  let K : Fin t → StateSpace d_s → StateSpace d_s → ℝ :=
    fun k s s' ↦ M.transDensity s (A_seq k) φ s'
  have hd_eq : M.fixedActionRolloutDensity A_seq φ = rolloutMarkovDensity id M.initDensity K :=
    funext fun u ↦ by rw [M.fixedActionRolloutDensity_def]; rfl
  have href_eq : M.stateRolloutRef t = rolloutProdRef M.stateRef M.stateRef t := by
    rw [M.stateRolloutRef_def]; rfl
  rw [isProbabilityMeasure_iff, M.fixedActionRolloutMeasure_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hd_eq, href_eq]
  exact (lintegral_rolloutMarkovDensity_eq_one M.stateRef M.stateRef id measurable_id
    M.initDensity h0_intg.aemeasurable h0_nn h0_lint t K (fun k ↦ hP_meas (A_seq k))
    (fun k s s' ↦ hP_nn s (A_seq k) s') fun k s ↦
      (integrable_and_lintegral_eq_one_of_integral_eq_one
        (hP_nn s (A_seq k)) (hP_int s (A_seq k))).2).2

/-! ### Exploration-Augmented Policy Objective -/

/-- Pure discounted task return $\sum_{t=0}^{T-1} \gamma^t R(s_t, a_t)$ along $\tau_T$. -/
def trajTaskReturn (τ : TrajPrefix d_s d_a M.horizon) : ℝ :=
  ∑ t : Fin M.horizon, M.discount ^ (t : ℕ) * M.reward (stateAt τ t.castSucc) (actionAt τ t)

theorem trajTaskReturn_def (τ : TrajPrefix d_s d_a M.horizon) :
    M.trajTaskReturn τ =
      ∑ t : Fin M.horizon,
        M.discount ^ (t : ℕ) * M.reward (stateAt τ t.castSucc) (actionAt τ t) := by rfl

/-- Discounted cumulative exploration bonus $\sum_{t=0}^{T-1} \gamma^t \mathcal{B}_t(\phi, \tau_t)$
along $\tau_T$. -/
def trajBonusReturn (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (φ : ParamSpace m) (τ : TrajPrefix d_s d_a M.horizon) : ℝ :=
  ∑ t : Fin M.horizon,
    M.discount ^ (t : ℕ) * bonus (t : ℕ) φ (trajTrunc (Nat.le_of_lt t.isLt) τ)

theorem trajBonusReturn_def (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (φ : ParamSpace m) (τ : TrajPrefix d_s d_a M.horizon) :
    M.trajBonusReturn bonus φ τ =
      ∑ t : Fin M.horizon,
        M.discount ^ (t : ℕ) * bonus (t : ℕ) φ (trajTrunc (Nat.le_of_lt t.isLt) τ) := by rfl

/-- At zero exploration weight $\alpha = 0$, `trajExplorationReturn` reduces to `trajTaskReturn`. -/
@[simp]
theorem trajExplorationReturn_zero (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (φ : ParamSpace m) (τ : TrajPrefix d_s d_a M.horizon) :
    M.trajExplorationReturn 0 bonus φ τ = M.trajTaskReturn τ := by
  simp [M.trajExplorationReturn_def, M.trajTaskReturn_def]

/-- Additive decomposition of `trajExplorationReturn` into the zero-weight task return plus
$\alpha$ times the discounted prefix-bonus sum. -/
theorem trajExplorationReturn_eq_task_add_bonus (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (φ : ParamSpace m) (τ : TrajPrefix d_s d_a M.horizon) :
    M.trajExplorationReturn α bonus φ τ =
      M.trajExplorationReturn 0 bonus φ τ +
        α * ∑ t : Fin M.horizon,
          M.discount ^ (t : ℕ) * bonus (t : ℕ) φ (trajTrunc (Nat.le_of_lt t.isLt) τ) := by
  rw [M.trajExplorationReturn_def, M.trajExplorationReturn_zero, M.trajTaskReturn_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise monotonicity of `trajExplorationReturn` in `bonus` when $\alpha \ge 0$. -/
theorem trajExplorationReturn_mono_bonus {α : ℝ} (hα : 0 ≤ α)
    {bonus₁ bonus₂ : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ}
    {φ : ParamSpace m} {τ : TrajPrefix d_s d_a M.horizon}
    (hbonus : ∀ t : Fin M.horizon,
      bonus₁ (t : ℕ) φ (trajTrunc (Nat.le_of_lt t.isLt) τ) ≤
        bonus₂ (t : ℕ) φ (trajTrunc (Nat.le_of_lt t.isLt) τ)) :
    M.trajExplorationReturn α bonus₁ φ τ ≤ M.trajExplorationReturn α bonus₂ φ τ := by
  rw [M.trajExplorationReturn_def, M.trajExplorationReturn_def]
  refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.discount_pos.le _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hbonus t) hα) _

/-- At $\alpha = 0$, the exploration-augmented policy objective equals the expected discounted task
return, independent of `bonus`. -/
theorem policyExplorationObjective_zero (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (π : StochasticPolicy d_s d_a) :
    M.policyExplorationObjective 0 bonus π =
      ∫ φ, (∫ τ, M.trajTaskReturn τ ∂(M.trajMeasure M.horizon π φ)) ∂M.paramPrior := by
  simp [M.policyExplorationObjective_def]

/-- Independence of `policyExplorationObjective 0 bonus π` from the choice of bonus family. -/
theorem policyExplorationObjective_zero_congr
    (bonus₁ bonus₂ : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (π : StochasticPolicy d_s d_a) :
    M.policyExplorationObjective 0 bonus₁ π = M.policyExplorationObjective 0 bonus₂ π := by
  rw [M.policyExplorationObjective_zero, M.policyExplorationObjective_zero]

/-- Linearity splitting of `policyExplorationObjective` into expected task return plus $\alpha$
times expected discounted exploration bonus under integrability. -/
theorem policyExplorationObjective_eq_add (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ) (π : StochasticPolicy d_s d_a)
    (htask_traj : ∀ᵐ φ ∂M.paramPrior, Integrable M.trajTaskReturn (M.trajMeasure M.horizon π φ))
    (hbonus_traj : ∀ᵐ φ ∂M.paramPrior,
      Integrable (M.trajBonusReturn bonus φ) (M.trajMeasure M.horizon π φ))
    (htask_prior : Integrable
      (fun φ ↦ ∫ τ, M.trajTaskReturn τ ∂(M.trajMeasure M.horizon π φ)) M.paramPrior)
    (hbonus_prior : Integrable
      (fun φ ↦ ∫ τ, M.trajBonusReturn bonus φ τ ∂(M.trajMeasure M.horizon π φ)) M.paramPrior) :
    M.policyExplorationObjective α bonus π =
      M.policyExplorationObjective 0 bonus π +
        α * ∫ φ, (∫ τ, M.trajBonusReturn bonus φ τ ∂(M.trajMeasure M.horizon π φ))
          ∂M.paramPrior := by
  rw [M.policyExplorationObjective_def, M.policyExplorationObjective_zero]
  have hae : ∀ᵐ φ ∂M.paramPrior,
      (∫ τ, M.trajExplorationReturn α bonus φ τ ∂(M.trajMeasure M.horizon π φ)) =
        (∫ τ, M.trajTaskReturn τ ∂(M.trajMeasure M.horizon π φ)) +
          α * ∫ τ, M.trajBonusReturn bonus φ τ ∂(M.trajMeasure M.horizon π φ) := by
    filter_upwards [htask_traj, hbonus_traj] with φ htr hbr
    have hsplit : M.trajExplorationReturn α bonus φ =
        fun τ ↦ M.trajTaskReturn τ + α * M.trajBonusReturn bonus φ τ := funext fun τ ↦ by
      rw [M.trajExplorationReturn_eq_task_add_bonus, M.trajExplorationReturn_zero,
        M.trajBonusReturn_def]
    rw [hsplit, integral_add htr (hbr.const_mul α), integral_const_mul]
  rw [integral_congr_ae hae, integral_add htask_prior (hbonus_prior.const_mul α),
    integral_const_mul]

/-- Monotonicity of `policyExplorationObjective` with respect to pointwise larger exploration
bonuses when $\alpha \ge 0$. -/
theorem policyExplorationObjective_mono_bonus {α : ℝ} (hα : 0 ≤ α)
    {bonus₁ bonus₂ : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ}
    {π : StochasticPolicy d_s d_a} (hbonus : ∀ t φ τ, bonus₁ t φ τ ≤ bonus₂ t φ τ)
    (hint₁_traj : ∀ᵐ φ ∂M.paramPrior,
      Integrable (M.trajExplorationReturn α bonus₁ φ) (M.trajMeasure M.horizon π φ))
    (hint₂_traj : ∀ᵐ φ ∂M.paramPrior,
      Integrable (M.trajExplorationReturn α bonus₂ φ) (M.trajMeasure M.horizon π φ))
    (hint₁_prior : Integrable
      (fun φ ↦ ∫ τ, M.trajExplorationReturn α bonus₁ φ τ ∂(M.trajMeasure M.horizon π φ))
      M.paramPrior)
    (hint₂_prior : Integrable
      (fun φ ↦ ∫ τ, M.trajExplorationReturn α bonus₂ φ τ ∂(M.trajMeasure M.horizon π φ))
      M.paramPrior) :
    M.policyExplorationObjective α bonus₁ π ≤ M.policyExplorationObjective α bonus₂ π := by
  rw [M.policyExplorationObjective_def, M.policyExplorationObjective_def]
  refine integral_mono_ae hint₁_prior hint₂_prior ?_
  filter_upwards [hint₁_traj, hint₂_traj] with φ h1 h2
  exact integral_mono h1 h2 fun τ ↦ M.trajExplorationReturn_mono_bonus hα fun _ ↦ hbonus _ _ _

/-! ### Trajectory Log-Likelihood and Score Additive Transition Decomposition -/

/-- Additive decomposition of the trajectory log-likelihood into initial-state log-density,
policy log-densities, and per-step transition log-likelihoods under strict positivity. -/
theorem trajLogLikelihood_eq_add_sum {t : ℕ} {π : StochasticPolicy d_s d_a}
    {τ : TrajPrefix d_s d_a t} {φ : ParamSpace m}
    (h0 : 0 < M.initDensity (initState τ))
    (hπ : ∀ k : Fin t, 0 < π (stateAt τ k.castSucc) (actionAt τ k))
    (hP : ∀ k : Fin t,
      0 < M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k)) :
    M.trajLogLikelihood t π τ φ =
      Real.log (M.initDensity (initState τ)) +
        (∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k))) +
        ∑ k : Fin t,
          M.stepLogLikelihood (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ := by
  rw [M.trajLogLikelihood_def, M.trajDensity_def]
  have hprod_pos := Finset.prod_pos fun k (_ : k ∈ Finset.univ) ↦ mul_pos (hπ k) (hP k)
  rw [Real.log_mul h0.ne' hprod_pos.ne', Real.log_prod fun k _ ↦ (mul_pos (hπ k) (hP k)).ne']
  have hsum : (∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k) *
      M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k))) =
        (∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k))) +
          ∑ k : Fin t,
            M.stepLogLikelihood (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.log_mul (hπ k).ne' (hP k).ne', M.stepLogLikelihood_def]
  rw [hsum, add_assoc]

private theorem gradient_finset_sum {ι : Type*} (I : Finset ι) (f : ι → ParamSpace m → ℝ)
    (φ : ParamSpace m) (hf : ∀ i ∈ I, DifferentiableAt ℝ (f i) φ) :
    gradient (fun φ' ↦ ∑ i ∈ I, f i φ') φ = ∑ i ∈ I, gradient (f i) φ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) φ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun φ' ↦ ∑ i ∈ insert a s, f i φ') = f a + fun φ' ↦ ∑ i ∈ s, f i φ' :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq, TauCeti.gradient_add hfa (DifferentiableAt.fun_sum hfs), Finset.sum_insert ha, ih hfs]

/-- Because the initial-state density and stochastic policy do not depend on $\phi$, the trajectory
score vector decomposes into the sum of per-transition score vectors along $\tau_t$. -/
theorem trajScore_eq_sum_stepScore {t : ℕ} {π : StochasticPolicy d_s d_a}
    {τ : TrajPrefix d_s d_a t} {φ : ParamSpace m}
    (h0 : 0 < M.initDensity (initState τ))
    (hπ : ∀ k : Fin t, 0 < π (stateAt τ k.castSucc) (actionAt τ k))
    (hP : ∀ k : Fin t,
      0 < M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k))
    (hdiff : ∀ k : Fin t, DifferentiableAt ℝ
      (fun φ' ↦ M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ' (nextStateAt τ k)) φ) :
    M.trajScore t π τ φ =
      ∑ k : Fin t, M.stepScore (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ := by
  have hev_pos : ∀ᶠ φ' in 𝓝 φ, ∀ k : Fin t,
      0 < M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ' (nextStateAt τ k) :=
    Filter.eventually_all.mpr fun k ↦ (hdiff k).continuousAt.eventually (lt_mem_nhds (hP k))
  let c : ℝ := Real.log (M.initDensity (initState τ)) +
    ∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k))
  have hev_eq : M.trajLogLikelihood t π τ =ᶠ[𝓝 φ] fun φ' ↦ c +
      ∑ k : Fin t,
        M.stepLogLikelihood (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ' := by
    filter_upwards [hev_pos] with φ' hφ' using M.trajLogLikelihood_eq_add_sum h0 hπ hφ'
  have hstep_diff : ∀ k ∈ (Finset.univ : Finset (Fin t)), DifferentiableAt ℝ
      (M.stepLogLikelihood (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k)) φ :=
    fun k _ ↦ by
      rw [show M.stepLogLikelihood (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) =
          fun φ' ↦ Real.log
            (M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ' (nextStateAt τ k))
        from funext (M.stepLogLikelihood_def _ _ _)]
      exact (hdiff k).log (hP k).ne'
  rw [M.trajScore_def, hev_eq.gradient_eq]
  change gradient ((fun _ ↦ c) + fun φ' ↦ ∑ k : Fin t,
    M.stepLogLikelihood (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ') φ = _
  rw [TauCeti.gradient_add (differentiableAt_const c) (DifferentiableAt.fun_sum hstep_diff),
    gradient_fun_const, zero_add, gradient_finset_sum _ _ _ hstep_diff]
  exact Finset.sum_congr rfl fun k _ ↦ (M.stepScore_def _ _ _ _).symm

/-- Nonnegativity of the least-squares rollout-matching parameter-estimation objective. -/
theorem lseParamObjective_nonneg {t : ℕ} (τ_obs : TrajPrefix d_s d_a t) (φ : ParamSpace m) :
    0 ≤ M.lseParamObjective τ_obs φ := by
  rw [M.lseParamObjective_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

end HiddenParamMDP

/-! ### Least-Squares Rollout Matching and EKF Precision Update -/

@[simp] theorem initState_embedFixedActionRollout {d_s d_a t : ℕ} (A_seq : Fin t → ActionSpace d_a)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) :
    initState (embedFixedActionRollout A_seq s) = (WithLp.equiv 2 _ s).1 := by
  rw [embedFixedActionRollout_def, initState_toLp]

@[simp] theorem actionAt_embedFixedActionRollout {d_s d_a t : ℕ} (A_seq : Fin t → ActionSpace d_a)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) (k : Fin t) :
    actionAt (embedFixedActionRollout A_seq s) k = A_seq k := by
  rw [embedFixedActionRollout_def, actionAt_def]; rfl

@[simp] theorem nextStateAt_embedFixedActionRollout {d_s d_a t : ℕ}
    (A_seq : Fin t → ActionSpace d_a)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) (k : Fin t) :
    nextStateAt (embedFixedActionRollout A_seq s) k =
      (WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2) k := by
  rw [embedFixedActionRollout_def, nextStateAt_def]; rfl

/-- Along a fixed-action rollout matched to `actionAt τ_obs`, the squared $\ell_2$ trajectory
discrepancy cancels all action coordinates identically and reduces to state discrepancies. -/
theorem norm_sq_sub_embedFixedActionRollout {d_s d_a t : ℕ} (τ_obs : TrajPrefix d_s d_a t)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) :
    ‖τ_obs - embedFixedActionRollout (actionAt τ_obs) s‖ ^ 2 =
      ‖initState τ_obs - (WithLp.equiv 2 _ s).1‖ ^ 2 +
        ∑ k : Fin t,
          ‖nextStateAt τ_obs k - (WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2) k‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 (fun _ : Fin t ↦ TrajStep d_s d_a)]
  have hfst : (τ_obs - embedFixedActionRollout (actionAt τ_obs) s).fst =
      initState τ_obs - (WithLp.equiv 2 _ s).1 := by
    rw [initState_def, embedFixedActionRollout_def]; rfl
  rw [hfst]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  let stepDiff : TrajStep d_s d_a := (τ_obs - embedFixedActionRollout (actionAt τ_obs) s).snd k
  change ‖stepDiff‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2]
  have ha : stepDiff.fst = actionAt τ_obs k - actionAt τ_obs k := by
    dsimp only [stepDiff]; rw [embedFixedActionRollout_def]; simp_rw [actionAt_def]; rfl
  have hs : stepDiff.snd = nextStateAt τ_obs k - (WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2) k := by
    dsimp only [stepDiff]; rw [nextStateAt_def, embedFixedActionRollout_def]; rfl
  rw [ha, hs, sub_self, norm_zero]; ring

/-- Positive definiteness of the extended-Kalman covariance update
$(\mathcal{F} + \Sigma_\phi^{-1})^{-1}$. -/
theorem posDef_ekfCovUpdate {m : ℕ} {F S_cov : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.PosSemidef) (hS : S_cov.PosDef) : (ekfCovUpdate F S_cov).PosDef := by
  rw [ekfCovUpdate_def, add_comm]; exact (hS.inv.add_posSemidef hF).inv

/-- Symmetry of the extended-Kalman covariance update for symmetric $\mathcal{F}$ and
$\Sigma_\phi$. -/
theorem isSymm_ekfCovUpdate {m : ℕ} {F S_cov : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.IsSymm) (hS : S_cov.IsSymm) : (ekfCovUpdate F S_cov).IsSymm := by
  rw [ekfCovUpdate_def]; exact (hF.add hS.inv).inv

/-- Precision additivity $(\Sigma_\phi^+)^{-1} = \mathcal{F} + \Sigma_\phi^{-1}$ of the
extended-Kalman covariance update. -/
theorem inv_ekfCovUpdate {m : ℕ} {F S_cov : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.PosSemidef) (hS : S_cov.PosDef) : (ekfCovUpdate F S_cov)⁻¹ = F + S_cov⁻¹ := by
  rw [ekfCovUpdate_def]
  have hsum : (F + S_cov⁻¹).PosDef := add_comm F S_cov⁻¹ ▸ hS.inv.add_posSemidef hF
  exact Matrix.nonsing_inv_nonsing_inv (F + S_cov⁻¹)
    ((Matrix.isUnit_iff_isUnit_det _).mp hsum.isUnit)

/-! ### Reusable Concrete Linear-Gaussian Hidden-Parameter MDP -/

/-- State-independent standard multivariate Gaussian policy
$\pi_{\mathrm{std}}(a \mid s) = \mathcal{N}(a; 0, I_{d_a})$. -/
def gaussianStdPolicy (d_s d_a : ℕ) : StochasticPolicy d_s d_a :=
  fun _ a ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 1 a

theorem gaussianStdPolicy_def (d_s d_a : ℕ) :
    gaussianStdPolicy d_s d_a =
      fun _ a ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 1 a := by rfl

@[simp] theorem gaussianStdPolicy_apply {d_s d_a : ℕ} (s : StateSpace d_s) (a : ActionSpace d_a) :
    gaussianStdPolicy d_s d_a s a =
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 a := by rfl

/-- Concrete linear-Gaussian hidden-parameter MDP on $\mathbb{R}^{d_s}$, $\mathbb{R}^{d_a}$, and
$\mathbb{R}^m$ with Lebesgue reference measures, standard Gaussian initial-state density
$\mathcal{N}(0, I_{d_s})$, and linear-Gaussian transition density
$p(s' \mid s, a, \phi) = \mathcal{N}(s'; s + A\phi, I_{d_s})$. -/
def gaussianLinearMDP {d_s d_a m : ℕ} (A : ParamSpace m →L[ℝ] StateSpace d_s)
    (paramPrior : Measure (ParamSpace m)) (reward : StateSpace d_s → ActionSpace d_a → ℝ)
    (horizon : ℕ) (horizon_pos : 0 < horizon)
    (discount : ℝ) (discount_pos : 0 < discount) (discount_le_one : discount ≤ 1) :
    HiddenParamMDP d_s d_a m :=
  { stateSet := Set.univ, actionSet := Set.univ, paramSet := Set.univ,
    stateRef := volume, actionRef := volume,
    initDensity := TauCeti.Probability.multivariateGaussianPDFReal 0 1,
    transDensity := fun s _ φ s' ↦
      TauCeti.Probability.multivariateGaussianPDFReal (s + A φ) 1 s',
    paramPrior := paramPrior, reward := reward, horizon := horizon, horizon_pos := horizon_pos,
    discount := discount, discount_pos := discount_pos, discount_le_one := discount_le_one }

section GaussianLinearMDPAPI

variable {d_s d_a m : ℕ} (A : ParamSpace m →L[ℝ] StateSpace d_s)
  (paramPrior : Measure (ParamSpace m)) (reward : StateSpace d_s → ActionSpace d_a → ℝ)
  (horizon : ℕ) (hT : 0 < horizon) (discount : ℝ) (hγ₀ : 0 < discount) (hγ₁ : discount ≤ 1)

theorem gaussianLinearMDP_def :
    gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁ =
      { stateSet := Set.univ, actionSet := Set.univ, paramSet := Set.univ,
        stateRef := volume, actionRef := volume,
        initDensity := TauCeti.Probability.multivariateGaussianPDFReal 0 1,
        transDensity := fun s _ φ s' ↦
          TauCeti.Probability.multivariateGaussianPDFReal (s + A φ) 1 s',
        paramPrior := paramPrior, reward := reward, horizon := horizon, horizon_pos := hT,
        discount := discount, discount_pos := hγ₀, discount_le_one := hγ₁ } := by rfl

@[simp] theorem stateRef_gaussianLinearMDP :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).stateRef = volume := by rfl
@[simp] theorem actionRef_gaussianLinearMDP :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).actionRef = volume := by
  rfl
@[simp] theorem initDensity_gaussianLinearMDP :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).initDensity =
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 := by rfl
@[simp] theorem transDensity_gaussianLinearMDP (s : StateSpace d_s) (a : ActionSpace d_a)
    (φ : ParamSpace m) (s' : StateSpace d_s) :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).transDensity s a φ s' =
      TauCeti.Probability.multivariateGaussianPDFReal (s + A φ) 1 s' := by rfl
@[simp] theorem paramPrior_gaussianLinearMDP :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).paramPrior =
      paramPrior := by rfl
@[simp] theorem reward_gaussianLinearMDP :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).reward = reward := by rfl
@[simp] theorem horizon_gaussianLinearMDP :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).horizon = horizon := by rfl
@[simp] theorem discount_gaussianLinearMDP :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).discount = discount := by
  rfl

/-- Lebesgue reference measure on states of `gaussianLinearMDP` is $\sigma$-finite. -/
instance instSigmaFiniteStateRefGaussianLinearMDP :
    SigmaFinite (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).stateRef := by
  rw [stateRef_gaussianLinearMDP]; infer_instance

/-- Lebesgue reference measure on actions of `gaussianLinearMDP` is $\sigma$-finite. -/
instance instSigmaFiniteActionRefGaussianLinearMDP :
    SigmaFinite (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).actionRef := by
  rw [actionRef_gaussianLinearMDP]; infer_instance

private theorem integral_multivariateGaussianPDFReal_one {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ 1 x = 1 := by
  have huniv := measure_univ (μ := multivariateGaussian μ 1)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    TauCeti.Probability.multivariateGaussianPDF_def] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ 1))
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ 1).aestronglyMeasurable,
    huniv, ENNReal.toReal_one]

private theorem multivariateGaussianPDFReal_one_apply {d : ℕ}
    (μ x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ 1 x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - μ‖ ^ 2 / 2) := by
  rw [congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def μ 1) x, Fintype.card_fin,
    Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- Under `gaussianStdPolicy`, `gaussianLinearMDP` induces a genuine probability measure on
length-$t$ trajectory prefixes for every parameter $\phi$. -/
theorem isProbabilityMeasure_trajMeasure_gaussianLinearMDP (t : ℕ) (φ : ParamSpace m) :
    IsProbabilityMeasure
      ((gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).trajMeasure
        t (gaussianStdPolicy d_s d_a) φ) := by
  refine HiddenParamMDP.isProbabilityMeasure_trajMeasure _ t (gaussianStdPolicy d_s d_a) φ
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1)
    (integral_multivariateGaussianPDFReal_one 0)
    ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).comp measurable_snd)
    (fun _ a ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 a)
    (fun _ ↦ integral_multivariateGaussianPDFReal_one 0) ?_
    (fun s _ s' ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg (s + A φ) 1 s')
    (fun s _ ↦ integral_multivariateGaussianPDFReal_one (s + A φ))
  have hcont : Continuous (fun p : StateSpace d_s × ActionSpace d_a × StateSpace d_s ↦
      (2 * Real.pi) ^ (-(d_s : ℝ) / 2) * Real.exp (-‖p.2.2 - (p.1 + A φ)‖ ^ 2 / 2)) := by
    fun_prop
  convert hcont.measurable using 1; ext p
  exact multivariateGaussianPDFReal_one_apply (p.1 + A φ) p.2.2

/-- Fixed-action rollout measure of `gaussianLinearMDP` is a probability measure for every action
sequence and parameter $\phi$. -/
theorem isProbabilityMeasure_fixedActionRolloutMeasure_gaussianLinearMDP {t : ℕ}
    (A_seq : Fin t → ActionSpace d_a) (φ : ParamSpace m) :
    IsProbabilityMeasure
      ((gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).fixedActionRolloutMeasure
        A_seq φ) := by
  refine HiddenParamMDP.isProbabilityMeasure_fixedActionRolloutMeasure _ A_seq φ
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1)
    (integral_multivariateGaussianPDFReal_one 0) (fun _ ↦ ?_)
    (fun s _ s' ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg (s + A φ) 1 s')
    (fun s _ ↦ integral_multivariateGaussianPDFReal_one (s + A φ))
  have hcont : Continuous (fun p : StateSpace d_s × StateSpace d_s ↦
      (2 * Real.pi) ^ (-(d_s : ℝ) / 2) * Real.exp (-‖p.2 - (p.1 + A φ)‖ ^ 2 / 2)) := by fun_prop
  convert hcont.measurable using 1; ext p
  exact multivariateGaussianPDFReal_one_apply (p.1 + A φ) p.2

private theorem hasGradientAt_gaussianLogPDF (s s' : StateSpace d_s) (φ : ParamSpace m) :
    HasGradientAt (fun φ' ↦ Real.log
      (TauCeti.Probability.multivariateGaussianPDFReal (s + A φ') 1 s'))
      (A.adjoint (s' - (s + A φ))) φ := by
  have hC_pos : 0 < (2 * Real.pi) ^ (-(d_s : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hlog : (fun φ' ↦ Real.log
      (TauCeti.Probability.multivariateGaussianPDFReal (s + A φ') 1 s')) = fun φ' ↦
      Real.log ((2 * Real.pi) ^ (-(d_s : ℝ) / 2)) - (1 / 2 : ℝ) * ‖s' - (s + A φ')‖ ^ 2 := by
    ext φ'
    rw [multivariateGaussianPDFReal_one_apply,
      Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [hlog, hasGradientAt_iff_isLittleO_nhds_zero]
  have hdiff_eq : (fun h : ParamSpace m ↦
      (Real.log ((2 * Real.pi) ^ (-(d_s : ℝ) / 2)) - (1 / 2 : ℝ) * ‖s' - (s + A (φ + h))‖ ^ 2) -
        (Real.log ((2 * Real.pi) ^ (-(d_s : ℝ) / 2)) - (1 / 2 : ℝ) * ‖s' - (s + A φ)‖ ^ 2) -
        ⟪A.adjoint (s' - (s + A φ)), h⟫_ℝ) =
      fun h : ParamSpace m ↦ -((1 / 2 : ℝ) * ‖A h‖ ^ 2) := by
    ext h
    have hsub : s' - (s + A (φ + h)) = (s' - (s + A φ)) - A h := by rw [map_add]; abel
    rw [hsub, norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_left]; ring
  rw [hdiff_eq]
  refine Asymptotics.IsLittleO.neg_left (Asymptotics.IsLittleO.const_mul_left ?_ _)
  have hbound : (fun h : ParamSpace m ↦ ‖A h‖ ^ 2) =O[𝓝 0] fun h : ParamSpace m ↦ ‖h‖ ^ 2 := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖A‖ ^ 2, Filter.Eventually.of_forall fun h ↦ ?_⟩
    simp only [Real.norm_eq_abs, abs_sq]
    calc ‖A h‖ ^ 2 ≤ (‖A‖ * ‖h‖) ^ 2 :=
          sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (norm_nonneg _)) (A.le_opNorm h)
      _ = ‖A‖ ^ 2 * ‖h‖ ^ 2 := by ring
  exact hbound.trans_isLittleO <|
    ((Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2)).comp_tendsto
      (continuous_norm.tendsto' 0 0 norm_zero)).of_norm_right

/-- Exact per-step transition score vector of `gaussianLinearMDP`:
$\nabla_\phi \log p(s' \mid s, a, \phi) = A^\dagger (s' - (s + A\phi))$. -/
@[simp]
theorem stepScore_gaussianLinearMDP (s : StateSpace d_s) (a : ActionSpace d_a)
    (s' : StateSpace d_s) (φ : ParamSpace m) :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).stepScore s a s' φ =
      A.adjoint (s' - (s + A φ)) := by
  let M := gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁
  have hfn : M.stepLogLikelihood s a s' = fun φ' ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (s + A φ') 1 s') :=
    funext fun φ' ↦ by rw [M.stepLogLikelihood_def, transDensity_gaussianLinearMDP]
  rw [M.stepScore_def, hfn]
  exact (hasGradientAt_gaussianLogPDF A s s' φ).gradient

/-- Trajectory score vector of `gaussianLinearMDP` under `gaussianStdPolicy`. -/
theorem trajScore_gaussianLinearMDP (t : ℕ) (τ : TrajPrefix d_s d_a t) (φ : ParamSpace m) :
    (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).trajScore
        t (gaussianStdPolicy d_s d_a) τ φ =
      ∑ k : Fin t, A.adjoint (nextStateAt τ k - (stateAt τ k.castSucc + A φ)) := by
  have hdet_s : 0 < (1 : Matrix (Fin d_s) (Fin d_s) ℝ).det := by simp
  have hdet_a : 0 < (1 : Matrix (Fin d_a) (Fin d_a) ℝ).det := by simp
  rw [HiddenParamMDP.trajScore_eq_sum_stepScore]
  · simp
  · exact TauCeti.Probability.multivariateGaussianPDFReal_pos hdet_s 0 _
  · exact fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hdet_a 0 _
  · exact fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hdet_s _ _
  · intro k
    have hexp : (fun φ' ↦
        (gaussianLinearMDP A paramPrior reward horizon hT discount hγ₀ hγ₁).transDensity
          (stateAt τ k.castSucc) (actionAt τ k) φ' (nextStateAt τ k)) =
        Real.exp ∘ fun φ' ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          (stateAt τ k.castSucc + A φ') 1 (nextStateAt τ k)) := funext fun φ' ↦
      (Real.exp_log (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet_s _ _)).symm
    rw [hexp]
    exact Real.differentiableAt_exp.comp φ
      (hasGradientAt_gaussianLogPDF A (stateAt τ k.castSucc) (nextStateAt τ k) φ).differentiableAt

end GaussianLinearMDPAPI

end Papers.arxiv_2605_12084

end
