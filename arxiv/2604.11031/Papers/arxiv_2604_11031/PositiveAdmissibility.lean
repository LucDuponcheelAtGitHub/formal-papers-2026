module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.ExtrapolatedInputMaps

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Positive Control Admissibility in $L^1$ via Resolvent Lower Bounds

This module establishes positivity of the extrapolated input map on Banach lattices and proves
the positive $L^1$-admissibility criterion from a resolvent lower bound on the positive cone
under standard Lean axioms.

## Main declarations

- **Positivity of the input map**: `inputMap_mem_nonnegCone_of_ae_nonneg`.
- **$L^1$-admissibility from resolvent lower bounds**:
  `isLpAdmissible_one_of_resolvent_lower_bound`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Proof of Theorem 3.1
(El Gantouh–Liu–Lu–Cao 2025, Theorem 2.7).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

/-! ### 6. Positive Control Admissibility (`L¹`-Criterion and Lemma 4.6) -/

section PositiveAdmissibility

/-- **Positivity of the extrapolated input map**: when $T$ is positive on a Banach lattice $X$
and $B : Y \to X_{-1, A}$ maps $Y_+$ into `ExtrapolationSpace.nonnegCone T`,
$\Phi_t^A v \in X_{-1, +}$ for every a.e.-nonnegative $v \in L^p_{\mathrm{loc}}(\mathbb{R}_+; Y)$.
-/
theorem inputMap_mem_nonnegCone_of_ae_nonneg
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
    (T : StronglyContinuousSemigroup X) (hpos : T.IsPositive)
    (B : Y →L[ℝ] ExtrapolationSpace T)
    (hB_pos : ∀ ⦃y : Y⦄, 0 ≤ y → B y ∈ ExtrapolationSpace.nonnegCone T)
    (t : ℝ) {v : ℝ → Y}
    (hv_nn : ∀ᵐ s ∂(intervalMeasure t), 0 ≤ v s) :
    inputMap T B t v ∈ ExtrapolationSpace.nonnegCone T := by
  have : OrderClosedTopology X := inferInstance
  rw [ExtrapolationSpace.mem_nonnegCone_iff_forall_resolventEquiv_nonneg T isClosed_Ici hpos
    T.canonicalGrowthBound]
  intro μ hμ
  rw [resolventEquiv_inputMap, ← intervalMeasure_def]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [hv_nn] with s hs
  have hBs : 0 ≤ ExtrapolationSpace.resolventEquiv T μ
      (T.mem_resolventSet_generator T.canonicalGrowthBound hμ) (B (v s)) :=
    (ExtrapolationSpace.mem_nonnegCone_iff_forall_resolventEquiv_nonneg T isClosed_Ici hpos
      T.canonicalGrowthBound (B (v s))).mp (hB_pos hs) μ hμ
  rw [T.realOperator_def]
  exact hpos (t - s).toNNReal _ hBs

/-- For every bounded continuous $g$ and $t > 0$, `inputMap T B t g` lifts into `X` with
uniform $L^1(0, t; Y)$ bound under $T \ge 0$, $B \ge 0$, and $\|R(\mu_0, A) x\| \ge c \|x\|$. -/
private theorem isLpAdmissible_one_of_continuous_norm_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    (T : StronglyContinuousSemigroup X) (hpos : T.IsPositive)
    (B : Y →L[ℝ] ExtrapolationSpace T)
    (hB_pos : ∀ ⦃y : Y⦄, 0 ≤ y → B y ∈ ExtrapolationSpace.nonnegCone T)
    {μ₀ c : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet) (hc : 0 < c)
    (hres_lb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖T.generator.resolvent μ₀ x‖)
    {t : ℝ} (ht : 0 < t) :
    ∃ (C : ℝ), 0 ≤ C ∧
      ∀ g : BoundedContinuousFunction ℝ Y,
        ∃ x : X, ExtrapolationSpace.embed T x = inputMap T B t g ∧
          ‖x‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖g s‖ := by
  have : Fact T.IsPositive := ⟨hpos⟩
  have : OrderClosedTopology X := inferInstance
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * t)
  have hK_nn : 0 ≤ K := by have := hb.one_le; positivity
  let e₀ := (ExtrapolationSpace.resolventEquiv T μ₀ hμ₀).toContinuousLinearMap
  let R₀B : Y →L[ℝ] X := e₀.comp B
  let C : ℝ := 2 * (c⁻¹ * (K * ‖R₀B‖))
  have hC_nn : 0 ≤ C := by positivity
  have hstep_lift : ∀ (N : ℕ) (y : ℕ → Y),
      ∃ x : X, ExtrapolationSpace.embed T x = inputMap T B t (fun s ↦ ∑ k ∈ Finset.range (N + 1),
          (Set.Ioc ((k : ℝ) * t / ((N + 1 : ℕ) : ℝ))
            (((k + 1 : ℕ) : ℝ) * t / ((N + 1 : ℕ) : ℝ))).indicator (fun _ ↦ y k) s) ∧
        ‖x‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖∑ k ∈ Finset.range (N + 1),
          (Set.Ioc ((k : ℝ) * t / ((N + 1 : ℕ) : ℝ))
            (((k + 1 : ℕ) : ℝ) * t / ((N + 1 : ℕ) : ℝ))).indicator (fun _ ↦ y k) s‖ := by
    intro N y
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) * t / ((N + 1 : ℕ) : ℝ)
    let φ : ℝ → Y := fun s ↦ ∑ k ∈ Finset.range (N + 1),
      (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ y k) s
    change ∃ x : X, ExtrapolationSpace.embed T x = inputMap T B t φ ∧
      ‖x‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖φ s‖
    let M₁ : ℕ := N + 1
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
    have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
    have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht.le)
        hM₁_pos.le
    let xPlus : X := ∑ k ∈ Finset.range M₁, stepLifted T (B (y k ⊔ 0)) (a k) (a (k + 1)) t
    let xMinus : X := ∑ k ∈ Finset.range M₁, stepLifted T (B ((-y k) ⊔ 0)) (a k) (a (k + 1)) t
    let φPlus : ℝ → Y := fun s ↦ ∑ k ∈ Finset.range M₁,
      (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ y k ⊔ 0) s
    let φMinus : ℝ → Y := fun s ↦ ∑ k ∈ Finset.range M₁,
      (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ (-y k) ⊔ 0) s
    have hdisj : ∀ (j k : ℕ), j < k →
        Disjoint (Set.Ioc (a j) (a (j + 1))) (Set.Ioc (a k) (a (k + 1))) := fun j k hjk ↦ by
      refine Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right ?_ hM₁_pos.le)
      have hle_nat : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hjk)
      exact mul_le_mul_of_nonneg_right hle_nat ht.le
    have hxPlus_emb : ExtrapolationSpace.embed T xPlus = inputMap T B t φPlus := by
      dsimp [xPlus]
      rw [map_sum]
      simp_rw [embed_stepLifted T _ (ha_nn _) (ha_mono _)]
      have h_int_sum :
          ∫ s in Set.Ioc 0 t, ∑ k ∈ Finset.range M₁,
            (Set.Ioc (a k) (a (k + 1))).indicator
              (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
                (B (y k ⊔ 0))) s =
            ∑ k ∈ Finset.range M₁, ∫ s in Set.Ioc 0 t,
              (Set.Ioc (a k) (a (k + 1))).indicator
                (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
                  (B (y k ⊔ 0))) s :=
        MeasureTheory.integral_finsetSum (Finset.range M₁) fun k _ ↦
          (((ExtrapolationSpace.semigroup T).continuous_realOperator_apply _).comp
            (continuous_const.sub continuous_id)).integrableOn_Ioc.indicator measurableSet_Ioc
      rw [inputMap_def, ← h_int_sum]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [φPlus]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hks : s ∈ Set.Ioc (a k) (a (k + 1))
      · simp [hks]
      · simp [hks]
    have hxMinus_emb : ExtrapolationSpace.embed T xMinus = inputMap T B t φMinus := by
      dsimp [xMinus]
      rw [map_sum]
      simp_rw [embed_stepLifted T _ (ha_nn _) (ha_mono _)]
      have h_int_sum :
          ∫ s in Set.Ioc 0 t, ∑ k ∈ Finset.range M₁,
            (Set.Ioc (a k) (a (k + 1))).indicator
              (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
                (B ((-y k) ⊔ 0))) s =
            ∑ k ∈ Finset.range M₁, ∫ s in Set.Ioc 0 t,
              (Set.Ioc (a k) (a (k + 1))).indicator
                (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
                  (B ((-y k) ⊔ 0))) s :=
        MeasureTheory.integral_finsetSum (Finset.range M₁) fun k _ ↦
          (((ExtrapolationSpace.semigroup T).continuous_realOperator_apply _).comp
            (continuous_const.sub continuous_id)).integrableOn_Ioc.indicator measurableSet_Ioc
      rw [inputMap_def, ← h_int_sum]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [φMinus]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hks : s ∈ Set.Ioc (a k) (a (k + 1))
      · simp [hks]
      · simp [hks]
    have hxPlus_nn : 0 ≤ xPlus := by
      rw [← ExtrapolationSpace.embed_nonneg_iff T, hxPlus_emb,
        ExtrapolationSpace.nonneg_iff_mem_nonnegCone]
      refine inputMap_mem_nonnegCone_of_ae_nonneg T hpos B hB_pos t (v := φPlus) ?_
      rw [intervalMeasure_def]
      exact Eventually.of_forall fun s ↦ Finset.sum_nonneg fun k _ ↦ by
        rw [Set.indicator_apply]; split_ifs
        · exact le_sup_right
        · exact le_rfl
    have hxMinus_nn : 0 ≤ xMinus := by
      rw [← ExtrapolationSpace.embed_nonneg_iff T, hxMinus_emb,
        ExtrapolationSpace.nonneg_iff_mem_nonnegCone]
      refine inputMap_mem_nonnegCone_of_ae_nonneg T hpos B hB_pos t (v := φMinus) ?_
      rw [intervalMeasure_def]
      exact Eventually.of_forall fun s ↦ Finset.sum_nonneg fun k _ ↦ by
        rw [Set.indicator_apply]; split_ifs
        · exact le_sup_right
        · exact le_rfl
    have hnorm_bound_nn : ∀ (x : X) (ψ : ℝ → Y), 0 ≤ x →
        ExtrapolationSpace.embed T x = inputMap T B t ψ →
        IntegrableOn ψ (Set.Ioc 0 t) volume →
        ‖x‖ ≤ (c⁻¹ * (K * ‖R₀B‖)) * ∫ s in Set.Ioc 0 t, ‖ψ s‖ := by
      intro x ψ hx_nn hx_emb hψ_int
      have hres_eq : T.generator.resolvent μ₀ x =
          ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (R₀B (ψ s)) := by
        calc T.generator.resolvent μ₀ x
            = ExtrapolationSpace.resolventEquiv T μ₀ hμ₀ (ExtrapolationSpace.embed T x) :=
              (ExtrapolationSpace.resolventEquiv_embed T μ₀ hμ₀ x).symm
          _ = ExtrapolationSpace.resolventEquiv T μ₀ hμ₀ (inputMap T B t ψ) := by rw [hx_emb]
          _ = ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (R₀B (ψ s)) :=
              resolventEquiv_inputMap T B μ₀ hμ₀ t ψ
      have hint_norm : ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (R₀B (ψ s))‖ ≤
          (K * ‖R₀B‖) * ∫ s in Set.Ioc 0 t, ‖ψ s‖ := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.norm_integral_le_of_norm_le
          (hψ_int.integrable.norm.const_mul (K * ‖R₀B‖)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        calc ‖T.realOperator (t - s) (R₀B (ψ s))‖
            ≤ ‖T.realOperator (t - s)‖ * ‖R₀B (ψ s)‖ := (T.realOperator (t - s)).le_opNorm _
          _ ≤ K * (‖R₀B‖ * ‖ψ s‖) :=
              mul_le_mul (hb.norm_le_mul_exp_max_zero_mul_of_le
                (sub_nonneg.mpr hs.2) (by linarith [hs.1]))
                (R₀B.le_opNorm _) (norm_nonneg _) hK_nn
          _ = K * ‖R₀B‖ * ‖ψ s‖ := by ring
      have hc_le : c * ‖x‖ ≤ (K * ‖R₀B‖) * ∫ s in Set.Ioc 0 t, ‖ψ s‖ :=
        (hres_lb x hx_nn).trans (hres_eq ▸ hint_norm)
      calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * ((K * ‖R₀B‖) * ∫ s in Set.Ioc 0 t, ‖ψ s‖) :=
            mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr hc.le)
        _ = (c⁻¹ * (K * ‖R₀B‖)) * ∫ s in Set.Ioc 0 t, ‖ψ s‖ := by ring
    have hloc_fn : ∀ (z : ℕ → Y), MemLpLoc 1 (fun s ↦ ∑ k ∈ Finset.range M₁,
        (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ z k) s) := fun z τ _ ↦
      memLp_finset_sum_posRay (Finset.range M₁) fun k _ ↦
        memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet (z k)
          (Or.inr (measure_ne_top _ _))
    have hφPlus_int : IntegrableOn φPlus (Set.Ioc 0 t) volume :=
      (hloc_fn (fun k ↦ y k ⊔ 0)).integrableOn_Ioc t
    have hφMinus_int : IntegrableOn φMinus (Set.Ioc 0 t) volume :=
      (hloc_fn (fun k ↦ (-y k) ⊔ 0)).integrableOn_Ioc t
    have hφ_int : IntegrableOn φ (Set.Ioc 0 t) volume := (hloc_fn y).integrableOn_Ioc t
    have hptwise_le : ∀ s : ℝ, ‖φPlus s‖ ≤ ‖φ s‖ ∧ ‖φMinus s‖ ≤ ‖φ s‖ := by
      intro s
      by_cases hex : ∃ k ∈ Finset.range M₁, s ∈ Set.Ioc (a k) (a (k + 1))
      · obtain ⟨k₀, hk₀_mem, hk₀_s⟩ := hex
        have hval : ∀ z : ℕ → Y, (∑ k ∈ Finset.range M₁,
            (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ z k) s) = z k₀ := fun z ↦ by
          rw [Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hk₀_s _
          · intro j _ hne
            refine Set.indicator_of_notMem (fun hjs ↦ ?_) _
            rcases lt_trichotomy j k₀ with hlt | rfl | hgt
            · exact Set.disjoint_left.mp (hdisj j k₀ hlt) hjs hk₀_s
            · exact hne rfl
            · exact Set.disjoint_left.mp (hdisj k₀ j hgt) hk₀_s hjs
          · intro hnot; exact absurd hk₀_mem hnot
        rw [show φPlus s = y k₀ ⊔ 0 from hval (fun k ↦ y k ⊔ 0),
          show φMinus s = (-y k₀) ⊔ 0 from hval (fun k ↦ (-y k) ⊔ 0),
          show φ s = y k₀ from hval y]
        refine ⟨HasSolidNorm.solid ?_, HasSolidNorm.solid ?_⟩
        · rw [abs_of_nonneg le_sup_right]; exact sup_le (le_abs_self _) (abs_nonneg _)
        · rw [abs_of_nonneg le_sup_right]
          exact sup_le (neg_le_abs _) (abs_nonneg _)
      · push Not at hex
        have hzero : ∀ z : ℕ → Y, (∑ k ∈ Finset.range M₁,
            (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ z k) s) = 0 := fun z ↦
          Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _
        rw [show φPlus s = 0 from hzero _, show φMinus s = 0 from hzero _,
          show φ s = 0 from hzero _]
        simp
    have hsplit_φ : φ = φPlus - φMinus := by
      ext s; dsimp [φ, φPlus, φMinus]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hks : s ∈ Set.Ioc (a k) (a (k + 1))
      · simp only [Set.indicator_of_mem hks]; exact (posPart_sub_negPart (y k)).symm
      · simp [hks]
    have hx_emb : ExtrapolationSpace.embed T (xPlus - xMinus) = inputMap T B t φ := by
      rw [map_sub, hxPlus_emb, hxMinus_emb]
      have hadd := inputMap_add T B t (hloc_fn y) (hloc_fn (fun k ↦ (-y k) ⊔ 0))
      have hpm : φ + φMinus = φPlus := by rw [hsplit_φ, sub_add_cancel]
      rw [hpm] at hadd
      exact (eq_sub_of_add_eq hadd.symm).symm
    have hbdP := hnorm_bound_nn xPlus φPlus hxPlus_nn hxPlus_emb hφPlus_int
    have hbdM := hnorm_bound_nn xMinus φMinus hxMinus_nn hxMinus_emb hφMinus_int
    have hintP : ∫ s in Set.Ioc 0 t, ‖φPlus s‖ ≤ ∫ s in Set.Ioc 0 t, ‖φ s‖ :=
      MeasureTheory.setIntegral_mono hφPlus_int.integrable.norm hφ_int.integrable.norm
        fun s ↦ (hptwise_le s).1
    have hintM : ∫ s in Set.Ioc 0 t, ‖φMinus s‖ ≤ ∫ s in Set.Ioc 0 t, ‖φ s‖ :=
      MeasureTheory.setIntegral_mono hφMinus_int.integrable.norm hφ_int.integrable.norm
        fun s ↦ (hptwise_le s).2
    refine ⟨xPlus - xMinus, hx_emb, ?_⟩
    have hc_mul_nn : 0 ≤ c⁻¹ * (K * ‖R₀B‖) := by positivity
    let S₁ := ∫ s in Set.Ioc 0 t, ‖φ s‖
    let P₁ := ∫ s in Set.Ioc 0 t, ‖φPlus s‖
    let M₂ := ∫ s in Set.Ioc 0 t, ‖φMinus s‖
    let K₀ := c⁻¹ * (K * ‖R₀B‖)
    have hbdP' : ‖xPlus‖ ≤ K₀ * P₁ := hbdP
    have hbdM' : ‖xMinus‖ ≤ K₀ * M₂ := hbdM
    have hintP' : P₁ ≤ S₁ := hintP
    have hintM' : M₂ ≤ S₁ := hintM
    have h1 : ‖xPlus - xMinus‖ ≤ ‖xPlus‖ + ‖xMinus‖ := norm_sub_le _ _
    have h2 : ‖xPlus‖ + ‖xMinus‖ ≤ K₀ * P₁ + K₀ * M₂ := by linarith
    have h3 : K₀ * P₁ + K₀ * M₂ ≤ K₀ * S₁ + K₀ * S₁ := by
      have hp : K₀ * P₁ ≤ K₀ * S₁ := mul_le_mul_of_nonneg_left hintP' hc_mul_nn
      have hm : K₀ * M₂ ≤ K₀ * S₁ := mul_le_mul_of_nonneg_left hintM' hc_mul_nn
      linarith
    have h4 : K₀ * S₁ + K₀ * S₁ = C * S₁ := by dsimp [K₀, C]; ring
    exact (h1.trans (h2.trans h3)).trans_eq h4
  refine ⟨C, hC_nn, fun g ↦ ?_⟩
  let dyadA : ℕ → ℕ → ℝ := fun n k ↦ (k : ℝ) * t / ((2 ^ n : ℕ) : ℝ)
  let dyadFun : ℕ → ℝ → Y := fun n s ↦ ∑ k ∈ Finset.range (2 ^ n),
    (Set.Ioc (dyadA n k) (dyadA n (k + 1))).indicator (fun _ ↦ g (dyadA n (k + 1))) s
  have hx_dyad : ∀ n : ℕ, ∃ x : X, ExtrapolationSpace.embed T x = inputMap T B t (dyadFun n) ∧
      ‖x‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖dyadFun n s‖ := fun n ↦ by
    have hpow_ne : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (Nat.one_le_pow n 2 (by omega))
    obtain ⟨x, hx1, hx2⟩ := hstep_lift (2 ^ n - 1)
      (fun k ↦ g (((k + 1 : ℕ) : ℝ) * t / ((2 ^ n : ℕ) : ℝ)))
    have hfun : (fun s ↦ ∑ k ∈ Finset.range (2 ^ n - 1 + 1),
        (Set.Ioc ((k : ℝ) * t / ((2 ^ n - 1 + 1 : ℕ) : ℝ))
          (((k + 1 : ℕ) : ℝ) * t / ((2 ^ n - 1 + 1 : ℕ) : ℝ))).indicator
            (fun _ ↦ g (((k + 1 : ℕ) : ℝ) * t / ((2 ^ n : ℕ) : ℝ))) s) = dyadFun n := by
      ext s; dsimp [dyadFun, dyadA]; rw [hpow_ne]
    rw [hfun] at hx1
    have hfun_pt : ∀ s, (∑ k ∈ Finset.range (2 ^ n - 1 + 1),
        (Set.Ioc ((k : ℝ) * t / ((2 ^ n - 1 + 1 : ℕ) : ℝ))
          (((k + 1 : ℕ) : ℝ) * t / ((2 ^ n - 1 + 1 : ℕ) : ℝ))).indicator
            (fun _ ↦ g (((k + 1 : ℕ) : ℝ) * t / ((2 ^ n : ℕ) : ℝ))) s) = dyadFun n s :=
      fun s ↦ congrFun hfun s
    have hx2' : ‖x‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖dyadFun n s‖ := by
      simpa only [hfun_pt] using hx2
    exact ⟨x, hx1, hx2'⟩
  have hdyad_disj : ∀ (n j k : ℕ), j < k →
      Disjoint (Set.Ioc (dyadA n j) (dyadA n (j + 1)))
        (Set.Ioc (dyadA n k) (dyadA n (k + 1))) := fun n j k hjk ↦ by
    refine Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right ?_ (by positivity))
    have hle_nat : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hjk)
    exact mul_le_mul_of_nonneg_right hle_nat ht.le
  have hdyad_cov : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioc 0 t →
      ∃ k ∈ Finset.range (2 ^ n), s ∈ Set.Ioc (dyadA n k) (dyadA n (k + 1)) := by
    intro n s ⟨hs0, hst⟩
    let Mₙ : ℕ := 2 ^ n
    have hMₙ_pos : (0 : ℝ) < Mₙ := by positivity
    let q : ℝ := s * (Mₙ : ℝ) / t
    have hq_pos : 0 < q := by positivity
    have hq_le : q ≤ Mₙ := by dsimp [q]; rw [div_le_iff₀ ht]; nlinarith
    let k₀ : ℕ := Nat.ceil q - 1
    have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    have hceil_le : Nat.ceil q ≤ Mₙ := Nat.ceil_le.mpr hq_le
    refine ⟨k₀, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · dsimp [dyadA]; rw [div_lt_iff₀ hMₙ_pos]
      have hlt_q : (k₀ : ℝ) < q := by
        have hk_eq : (k₀ : ℝ) = (Nat.ceil q : ℝ) - (1 : ℕ) := Nat.cast_sub hceil_pos
        rw [Nat.cast_one] at hk_eq; rw [hk_eq]
        linarith [Nat.ceil_lt_add_one hq_pos.le]
      linarith [(lt_div_iff₀ ht).mp hlt_q]
    · dsimp [dyadA]
      rw [le_div_iff₀ hMₙ_pos, show k₀ + 1 = Nat.ceil q from Nat.sub_add_cancel hceil_pos]
      linarith [(div_le_iff₀ ht).mp (Nat.le_ceil q)]
  have hdyad_val : ∀ (n k₀ : ℕ) (hk₀ : k₀ ∈ Finset.range (2 ^ n)) (s : ℝ)
      (hs : s ∈ Set.Ioc (dyadA n k₀) (dyadA n (k₀ + 1))) (z : ℕ → Y),
      (∑ k ∈ Finset.range (2 ^ n),
        (Set.Ioc (dyadA n k) (dyadA n (k + 1))).indicator (fun _ ↦ z k) s) = z k₀ := by
    intro n k₀ hk₀ s hs z
    rw [Finset.sum_eq_single k₀]
    · exact Set.indicator_of_mem hs _
    · intro j _ hne
      refine Set.indicator_of_notMem (fun hjs ↦ ?_) _
      rcases lt_trichotomy j k₀ with hlt | rfl | hgt
      · exact Set.disjoint_left.mp (hdyad_disj n j k₀ hlt) hjs hs
      · exact hne rfl
      · exact Set.disjoint_left.mp (hdyad_disj n k₀ j hgt) hs hjs
    · intro hnot; exact absurd hk₀ hnot
  have hdiff_dyad : ∀ {n m : ℕ}, n ≤ m →
      ∃ y : ℕ → Y, ∀ s ∈ Set.Ioc 0 t, dyadFun m s - dyadFun n s =
        ∑ k ∈ Finset.range (2 ^ m),
          (Set.Ioc (dyadA m k) (dyadA m (k + 1))).indicator (fun _ ↦ y k) s := by
    intro n m hnm
    let q : ℕ := 2 ^ (m - n)
    have hq_pos : 0 < q := pow_pos (by omega) _
    have hpow : 2 ^ m = 2 ^ n * q := by
      rw [← pow_add, show n + (m - n) = m from Nat.add_sub_cancel' hnm]
    refine ⟨fun k ↦ g (dyadA m (k + 1)) - g (dyadA n (k / q + 1)), fun s _ ↦ ?_⟩
    by_cases hex : ∃ k₀ ∈ Finset.range (2 ^ m), s ∈ Set.Ioc (dyadA m k₀) (dyadA m (k₀ + 1))
    · obtain ⟨k₀, hk₀_mem, hk₀_s⟩ := hex
      have hk₀_lt : k₀ < 2 ^ n * q := hpow ▸ Finset.mem_range.mp hk₀_mem
      have hdiv_lt : k₀ / q < 2 ^ n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk₀_lt)
      have hdiv_mem : k₀ / q ∈ Finset.range (2 ^ n) := Finset.mem_range.mpr hdiv_lt
      have hsub_s : s ∈ Set.Ioc (dyadA n (k₀ / q)) (dyadA n (k₀ / q + 1)) := by
        have hq_real : (0 : ℝ) < (q : ℝ) := by positivity
        have hpow_real : ((2 ^ m : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hpow
        have hk₀_lb : (k₀ / q) * q ≤ k₀ := Nat.div_mul_le_self k₀ q
        have hk₀_ub : k₀ + 1 ≤ (k₀ / q + 1) * q := by
          have hlt := Nat.lt_mul_div_succ k₀ hq_pos
          rw [mul_comm] at hlt
          omega
        refine ⟨lt_of_le_of_lt ?_ hk₀_s.1, le_trans hk₀_s.2 ?_⟩
        · dsimp [dyadA]
          rw [div_le_div_iff₀ (by positivity) (by positivity), hpow_real]
          have hle : ((k₀ / q : ℕ) : ℝ) * (q : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_lb
          have hmul : (((k₀ / q : ℕ) : ℝ) * (q : ℝ)) * t ≤ (k₀ : ℝ) * t :=
            mul_le_mul_of_nonneg_right hle ht.le
          have hmul2 : ((((k₀ / q : ℕ) : ℝ) * (q : ℝ)) * t) * ((2 ^ n : ℕ) : ℝ) ≤
              ((k₀ : ℝ) * t) * ((2 ^ n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
          exact hmul2.trans_eq' (by ring)
        · dsimp [dyadA]
          rw [div_le_div_iff₀ (by positivity) (by positivity), hpow_real,
            Nat.cast_add, Nat.cast_one]
          have hle : ((k₀ + 1 : ℕ) : ℝ) ≤ (((k₀ / q + 1) * q : ℕ) : ℝ) :=
            Nat.cast_le.mpr hk₀_ub
          have hle' : ((k₀ : ℝ) + 1) ≤ (((k₀ / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
            simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hle
          have hmul1 : (((k₀ : ℝ) + 1) * t) ≤ ((((k₀ / q : ℕ) : ℝ) + 1) * (q : ℝ)) * t :=
            mul_le_mul_of_nonneg_right hle' ht.le
          have hmul2 : (((k₀ : ℝ) + 1) * t) * ((2 ^ n : ℕ) : ℝ) ≤
              ((((k₀ / q : ℕ) : ℝ) + 1) * (q : ℝ) * t) * ((2 ^ n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmul1 (by positivity)
          have hgoal : (((k₀ : ℝ) + 1) * t) * ((2 ^ n : ℕ) : ℝ) ≤
              (((k₀ / q + 1 : ℕ) : ℝ) * t) * (((2 ^ n : ℕ) : ℝ) * (q : ℝ)) := by
            refine hmul2.trans_eq ?_
            push_cast; ring
          exact hgoal
      rw [show dyadFun m s = g (dyadA m (k₀ + 1)) from
          hdyad_val m k₀ hk₀_mem s hk₀_s (fun k ↦ g (dyadA m (k + 1))),
        show dyadFun n s = g (dyadA n (k₀ / q + 1)) from
          hdyad_val n (k₀ / q) hdiv_mem s hsub_s (fun k ↦ g (dyadA n (k + 1))),
        hdyad_val m k₀ hk₀_mem s hk₀_s
          (fun k ↦ g (dyadA m (k + 1)) - g (dyadA n (k / q + 1)))]
    · push Not at hex
      have hm0 : dyadFun m s = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _
      have hrhs0 : (∑ k ∈ Finset.range (2 ^ m),
          (Set.Ioc (dyadA m k) (dyadA m (k + 1))).indicator
            (fun _ ↦ g (dyadA m (k + 1)) - g (dyadA n (k / q + 1))) s) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _
      have hn0 : dyadFun n s = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hjs ↦ ?_) _
        have hjs' : s ∈ Set.Ioc (dyadA m (j * q)) (dyadA m ((j + 1) * q)) := by
          have hpow_real : ((2 ^ m : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hpow
          have h1 : dyadA n j = dyadA m (j * q) := by
            dsimp [dyadA]; rw [hpow_real]; push_cast; field_simp
          have h2 : dyadA n (j + 1) = dyadA m ((j + 1) * q) := by
            dsimp [dyadA]; rw [hpow_real]; push_cast; field_simp
          rwa [← h1, ← h2]
        have hs0_pos : 0 < s := by
          have h0 : (0 : ℝ) ≤ dyadA m (j * q) := by dsimp [dyadA]; positivity
          exact lt_of_le_of_lt h0 hjs'.1
        have hst_le : s ≤ t := by
          refine hjs.2.trans ?_
          dsimp [dyadA]; rw [div_le_iff₀ (by positivity)]
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Finset.mem_range.mp hj)
          nlinarith [ht.le]
        obtain ⟨k₀, hk₀_mem, hk₀_s⟩ := hdyad_cov m s ⟨hs0_pos, hst_le⟩
        exact hex k₀ hk₀_mem hk₀_s
      rw [hm0, hn0, hrhs0, sub_zero]
  choose x_n hx_emb hx_bd using hx_dyad
  have hunif : UniformContinuousOn g (Set.Icc 0 t) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
      g.continuous.continuousOn
  have hdyad_tendsto : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * t))
      (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hmesh_lt : t / ((2 ^ n : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : t < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        exact_mod_cast hn.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
      nlinarith
    have hpt : ∀ s ∈ Set.Ioc 0 t, ‖g s - dyadFun n s‖ ≤ ε / (2 * t) := by
      intro s hs
      obtain ⟨k₀, hk₀_mem, hk₀_s⟩ := hdyad_cov n s hs
      rw [show dyadFun n s = g (dyadA n (k₀ + 1)) from
        hdyad_val n k₀ hk₀_mem s hk₀_s (fun k ↦ g (dyadA n (k + 1)))]
      have ha_mem : dyadA n (k₀ + 1) ∈ Set.Icc 0 t := by
        refine ⟨by dsimp [dyadA]; positivity, ?_⟩
        dsimp [dyadA]; rw [div_le_iff₀ hn_pos]
        have : ((k₀ + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Finset.mem_range.mp hk₀_mem)
        nlinarith [ht.le]
      have hdist_sa : dist s (dyadA n (k₀ + 1)) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hk₀_s.2]), neg_sub]
        have hlen : dyadA n (k₀ + 1) - dyadA n k₀ = t / ((2 ^ n : ℕ) : ℝ) := by
          dsimp [dyadA]; push_cast; rw [add_mul, one_mul, add_div]; ring
        linarith [hk₀_s.1]
      have hdu := hδ s ⟨hs.1.le, hs.2⟩ (dyadA n (k₀ + 1)) ha_mem hdist_sa
      rw [dist_eq_norm] at hdu; exact hdu.le
    have hg_int : IntegrableOn g (Set.Ioc 0 t) volume := g.continuous.integrableOn_Ioc
    have hdyad_loc : MemLpLoc 1 (dyadFun n) := fun τ _ ↦
      memLp_finset_sum_posRay (Finset.range (2 ^ n)) fun k _ ↦
        memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet (g (dyadA n (k + 1)))
          (Or.inr (measure_ne_top _ _))
    have hm_int : IntegrableOn (dyadFun n) (Set.Ioc 0 t) volume := hdyad_loc.integrableOn_Ioc t
    have hint_le : ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ ≤ (ε / (2 * t)) * t := by
      calc ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖
          ≤ ∫ _ in Set.Ioc 0 t, (ε / (2 * t)) :=
            MeasureTheory.setIntegral_mono_on (hg_int.sub hm_int).integrable.norm
              (integrableOn_const (by simp)) measurableSet_Ioc hpt
        _ = (ε / (2 * t)) * t := by
            rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero,
              smul_eq_mul, mul_comm]
    have hnn : 0 ≤ ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    calc ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖
        ≤ (ε / (2 * t)) * t := hint_le
      _ = ε / 2 := by field_simp [ht.ne']
      _ < ε := half_lt_self hε
  have hdyad_loc : ∀ n : ℕ, MemLpLoc 1 (dyadFun n) := fun n τ _ ↦
    memLp_finset_sum_posRay (Finset.range (2 ^ n)) fun k _ ↦
      memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet (g (dyadA n (k + 1)))
        (Or.inr (measure_ne_top _ _))
  have hdiff_bound : ∀ {n m : ℕ}, n ≤ m →
      ‖x_n m - x_n n‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖dyadFun m s - dyadFun n s‖ := by
    intro n m hnm
    obtain ⟨y, hy⟩ := hdiff_dyad hnm
    let ψ : ℝ → Y := fun s ↦ ∑ k ∈ Finset.range (2 ^ m),
      (Set.Ioc (dyadA m k) (dyadA m (k + 1))).indicator (fun _ ↦ y k) s
    have hpow_ne : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_pow m 2 (by omega))
    obtain ⟨x_diff, hxd_emb, hxd_bd⟩ := hstep_lift (2 ^ m - 1) y
    have hpsi : (fun s ↦ ∑ k ∈ Finset.range (2 ^ m - 1 + 1),
        (Set.Ioc ((k : ℝ) * t / ((2 ^ m - 1 + 1 : ℕ) : ℝ))
          (((k + 1 : ℕ) : ℝ) * t / ((2 ^ m - 1 + 1 : ℕ) : ℝ))).indicator
            (fun _ ↦ y k) s) = ψ := by
      ext s; dsimp [ψ, dyadA]; rw [hpow_ne]
    have hxd_emb' : ExtrapolationSpace.embed T x_diff = inputMap T B t ψ := by
      simpa only [hpsi] using hxd_emb
    have hxd_bd' : ‖x_diff‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖ψ s‖ := by
      have hpsi_pt : ∀ s, (∑ k ∈ Finset.range (2 ^ m - 1 + 1),
          (Set.Ioc ((k : ℝ) * t / ((2 ^ m - 1 + 1 : ℕ) : ℝ))
            (((k + 1 : ℕ) : ℝ) * t / ((2 ^ m - 1 + 1 : ℕ) : ℝ))).indicator
              (fun _ ↦ y k) s) = ψ s := fun s ↦ congrFun hpsi s
      simpa only [hpsi_pt] using hxd_bd
    have heq_x : x_n m - x_n n = x_diff := by
      apply ExtrapolationSpace.embed_injective T
      rw [map_sub, hx_emb m, hx_emb n, hxd_emb']
      have hadd := inputMap_add T B t ((hdyad_loc m).sub (hdyad_loc n)) (hdyad_loc n)
      have hsum_fn : (dyadFun m - dyadFun n) + dyadFun n = dyadFun m := sub_add_cancel _ _
      rw [hsum_fn] at hadd
      have heq1 : inputMap T B t (dyadFun m) - inputMap T B t (dyadFun n) =
          inputMap T B t (dyadFun m - dyadFun n) := by rw [hadd]; abel
      rw [heq1]
      refine inputMap_congr_ae_intervalMeasure T B t ?_
      rw [intervalMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change dyadFun m s - dyadFun n s = ψ s
      exact hy s hs
    have heq_int : ∫ s in Set.Ioc 0 t, ‖ψ s‖ = ∫ s in Set.Ioc 0 t, ‖dyadFun m s - dyadFun n s‖ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        congrArg norm (hy s hs).symm
    rw [heq_x, ← heq_int]
    exact hxd_bd'
  have hL1_cauchy : ∀ {n m : ℕ},
      ∫ s in Set.Ioc 0 t, ‖dyadFun m s - dyadFun n s‖ ≤
        (∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) +
          ∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖ := by
    intro n m
    have hgn := g.continuous.integrableOn_Ioc.sub ((hdyad_loc n).integrableOn_Ioc t)
    have hgm := g.continuous.integrableOn_Ioc.sub ((hdyad_loc m).integrableOn_Ioc t)
    have hm_n := ((hdyad_loc m).integrableOn_Ioc t).sub ((hdyad_loc n).integrableOn_Ioc t)
    calc ∫ s in Set.Ioc 0 t, ‖dyadFun m s - dyadFun n s‖
        ≤ ∫ s in Set.Ioc 0 t, (‖g s - dyadFun n s‖ + ‖g s - dyadFun m s‖) := by
          refine MeasureTheory.setIntegral_mono_on hm_n.integrable.norm
            (hgn.integrable.norm.add hgm.integrable.norm) measurableSet_Ioc fun s _ ↦ ?_
          have htri : ‖dyadFun m s - dyadFun n s‖ =
              ‖(g s - dyadFun n s) - (g s - dyadFun m s)‖ := by
            congr 1; abel
          rw [htri]; exact norm_sub_le _ _
      _ = (∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) +
            ∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖ :=
          MeasureTheory.integral_add hgn.integrable.norm hgm.integrable.norm
  have hx_cauchy : CauchySeq x_n := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdyad_tendsto (ε / (2 * (C + 1))) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_lt := hN m hm
    have hn_lt := hN n hn
    have hnn_m : 0 ≤ ∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    have hnn_n : 0 ≤ ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_m] at hm_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_n] at hn_lt
    have hsum_lt : (∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) +
        (∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖) < ε / (C + 1) := by
      have h1 : ε / (2 * (C + 1)) + ε / (2 * (C + 1)) = ε / (C + 1) := by
        field_simp [hC1.ne']; ring
      linarith
    rw [dist_eq_norm]
    rcases le_total n m with hnm | hmn
    · calc ‖x_n m - x_n n‖
          ≤ C * ∫ s in Set.Ioc 0 t, ‖dyadFun m s - dyadFun n s‖ := hdiff_bound hnm
        _ ≤ C * ((∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) +
              ∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖) := mul_le_mul_of_nonneg_left hL1_cauchy hC_nn
        _ ≤ (C + 1) * ((∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) +
              ∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖) := by nlinarith [hnn_m, hnn_n]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hsum_lt hC1
        _ = ε := mul_div_cancel₀ _ hC1.ne'
    · rw [norm_sub_rev]
      calc ‖x_n n - x_n m‖
          ≤ C * ∫ s in Set.Ioc 0 t, ‖dyadFun n s - dyadFun m s‖ := hdiff_bound hmn
        _ ≤ C * ((∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖) +
              ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) := mul_le_mul_of_nonneg_left hL1_cauchy hC_nn
        _ ≤ (C + 1) * ((∫ s in Set.Ioc 0 t, ‖g s - dyadFun m s‖) +
              ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) := by nlinarith [hnn_m, hnn_n]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (by linarith) hC1
        _ = ε := mul_div_cancel₀ _ hC1.ne'
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hx_emb_lim : ExtrapolationSpace.embed T x = inputMap T B t g := by
    have h1 : Tendsto (fun n ↦ ExtrapolationSpace.embed T (x_n n)) atTop
        (𝓝 (ExtrapolationSpace.embed T x)) :=
      ((ExtrapolationSpace.embed T).continuous.tendsto x).comp hx_lim
    have h2 : Tendsto (fun n ↦ inputMap T B t (dyadFun n)) atTop (𝓝 (inputMap T B t g)) := by
      let w_n : ℕ → Lp Y 1 posRayMeasure := fun n ↦ truncateToPosRayLp (hdyad_loc n) t
      let w : Lp Y 1 posRayMeasure := truncateToPosRayLp (Continuous.memLpLoc g.continuous) t
      have hw_lim : Tendsto w_n atTop (𝓝 w) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdyad_tendsto ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hdist : dist (w_n n) w = ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ := by
          rw [dist_comm, dist_eq_norm, Lp.norm_def]
          have hdiff_ae : ((w - w_n n : Lp Y 1 posRayMeasure) : ℝ → Y) =ᵐ[posRayMeasure]
              (Set.Ioc 0 t).indicator (fun s ↦ g s - dyadFun n s) := by
            filter_upwards [Lp.coeFn_sub w (w_n n),
              coeFn_truncateToPosRayLp_of_pos (Continuous.memLpLoc g.continuous) ht,
              coeFn_truncateToPosRayLp_of_pos (hdyad_loc n) ht] with s hs h1' h2'
            rw [hs, Pi.sub_apply, h1', h2']
            by_cases hmem : s ∈ Set.Ioc 0 t <;> simp [hmem]
          have h_e1 : eLpNorm ((w - w_n n : Lp Y 1 posRayMeasure) : ℝ → Y) 1 posRayMeasure =
              eLpNorm (fun s ↦ g s - dyadFun n s) 1 (intervalMeasure t) := by
            rw [eLpNorm_congr_ae hdiff_ae,
              eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
              ← intervalMeasure_eq_posRayMeasure_restrict]
          have h_int1 : Integrable (fun s ↦ g s - dyadFun n s) (intervalMeasure t) :=
            memLp_one_iff_integrable.mp
              (((Continuous.memLpLoc g.continuous).memLp_intervalMeasure t).sub
                ((hdyad_loc n).memLp_intervalMeasure t))
          have h_e1_val : eLpNorm (fun s ↦ g s - dyadFun n s) 1 (intervalMeasure t) =
              ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖) := by
            rw [eLpNorm_one_eq_lintegral_eNorm h_int1.aestronglyMeasurable,
              ← ofReal_integral_norm_eq_lintegral_eNorm h_int1, intervalMeasure_def]
          rw [h_e1, h_e1_val,
            ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
        rw [hdist]
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
          (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)] using
            hN n hn
      have hcont := ((inputMapCLM T B 1 t).continuous.tendsto w).comp hw_lim
      have heq_lhs : (fun n ↦ inputMapCLM T B 1 t (w_n n)) = fun n ↦ inputMap T B t (dyadFun n) :=
        funext fun n ↦ (inputMapCLM_apply T B 1 t (w_n n)).trans
          (inputMap_truncateToPosRayLp T B _ t)
      have heq_rhs : inputMapCLM T B 1 t w = inputMap T B t g :=
        (inputMapCLM_apply T B 1 t w).trans (inputMap_truncateToPosRayLp T B _ t)
      change Tendsto (fun n ↦ inputMapCLM T B 1 t (w_n n)) atTop
        (𝓝 (inputMapCLM T B 1 t w)) at hcont
      rwa [heq_lhs, heq_rhs] at hcont
    have h1' : Tendsto (fun n ↦ inputMap T B t (dyadFun n)) atTop
        (𝓝 (ExtrapolationSpace.embed T x)) := by
      simpa only [← hx_emb] using h1
    exact tendsto_nhds_unique h1' h2
  have hx_norm : ‖x‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖g s‖ := by
    have hnorm_tendsto : Tendsto (fun n ↦ ‖x_n n‖) atTop (𝓝 ‖x‖) :=
      (continuous_norm.tendsto x).comp hx_lim
    have hint_tendsto : Tendsto (fun n ↦ C * ∫ s in Set.Ioc 0 t, ‖dyadFun n s‖)
        atTop (𝓝 (C * ∫ s in Set.Ioc 0 t, ‖g s‖)) := by
      refine Tendsto.const_mul C ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdyad_tendsto ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn_lt := hN n hn
      have hnn : 0 ≤ ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn_lt
      have hg_i : Integrable (fun s ↦ ‖g s‖) (volume.restrict (Set.Ioc 0 t)) :=
        (g.continuous.integrableOn_Ioc (a := 0) (b := t)).integrable.norm
      have hm_i : Integrable (fun s ↦ ‖dyadFun n s‖) (volume.restrict (Set.Ioc 0 t)) :=
        ((hdyad_loc n).integrableOn_Ioc t).integrable.norm
      have hsub_i : IntegrableOn (fun s ↦ ‖g s - dyadFun n s‖) (Set.Ioc 0 t) volume :=
        (g.continuous.integrableOn_Ioc.sub ((hdyad_loc n).integrableOn_Ioc t)).norm
      have habs : |(∫ s in Set.Ioc 0 t, ‖dyadFun n s‖) - ∫ s in Set.Ioc 0 t, ‖g s‖| ≤
          ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ := by
        rw [← MeasureTheory.integral_sub hm_i hg_i]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.setIntegral_mono_on (hm_i.sub hg_i).norm hsub_i measurableSet_Ioc
            fun s _ ↦ ?_)
        rw [Real.norm_eq_abs]
        dsimp only [Pi.sub_apply]
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le _ _
      rw [Real.dist_eq]
      exact habs.trans_lt hn_lt
    exact le_of_tendsto_of_tendsto hnorm_tendsto hint_tendsto (Eventually.of_forall hx_bd)
  exact ⟨x, hx_emb_lim, hx_norm⟩

/-- **El Gantouh–Liu–Lu–Cao (2025, Theorem 2.7)**: On Banach lattices $X, Y$, if $T$ is a
positive $C_0$-semigroup whose resolvent satisfies the inverse cone estimate
$\|R(\lambda_0, A) x\|_X \ge c \|x\|_X$ for all $x \in X_+$ and $B \ge 0$, then $(T, B)$ is
Weiss $L^1$-admissible. -/
theorem isLpAdmissible_one_of_resolvent_lower_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    (T : StronglyContinuousSemigroup X) (hpos : T.IsPositive)
    (B : Y →L[ℝ] ExtrapolationSpace T)
    (hB_pos : ∀ ⦃y : Y⦄, 0 ≤ y → B y ∈ ExtrapolationSpace.nonnegCone T)
    {μ₀ c : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet) (hc : 0 < c)
    (hres_lb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖T.generator.resolvent μ₀ x‖) :
    IsLpAdmissible T B 1 := by
  intro t ht v
  have hweak : (intervalMeasure t).WeaklyRegular := by rw [intervalMeasure_def]; infer_instance
  obtain ⟨C, hC_nn, hg_lift⟩ :=
    isLpAdmissible_one_of_continuous_norm_bound T hpos B hB_pos hμ₀ hc hres_lb ht
  have hv_mem := (lp_memLpLoc v).memLp_intervalMeasure t
  choose g hg_err _ using fun n : ℕ ↦
    hv_mem.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).ne'
  choose x_n hx_emb hx_bd using fun n : ℕ ↦ hg_lift (g n)
  have hgn_tendsto : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem_diff : MemLp (fun s ↦ (v : ℝ → Y) s - g n s) 1 (intervalMeasure t) :=
      hv_mem.sub ((Continuous.memLpLoc (g n).continuous).memLp_intervalMeasure t)
    have hnorm_eq : ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖ =
        (eLpNorm (fun s ↦ (v : ℝ → Y) s - g n s) 1 (intervalMeasure t)).toReal := by
      have he1 : eLpNorm (fun s ↦ (v : ℝ → Y) s - g n s) 1 (intervalMeasure t) =
          ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖) := by
        have hint : Integrable (fun s ↦ (v : ℝ → Y) s - g n s) (intervalMeasure t) :=
          memLp_one_iff_integrable.mp hmem_diff
        rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint, intervalMeasure_def]
      rw [he1, ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
    have hle_n : ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖ ≤ 1 / ((n : ℝ) + 1) := by
      rw [hnorm_eq]
      have hg_err' : eLpNorm (fun s ↦ (v : ℝ → Y) s - g n s) 1 (intervalMeasure t) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := hg_err n
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_err').trans
        (ENNReal.toReal_ofReal (by positivity)).le
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt_eps : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
      nlinarith
    have hnn : 0 ≤ ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hle_n.trans_lt hlt_eps
  have hx_cauchy : CauchySeq x_n := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgn_tendsto (ε / (2 * (C + 1))) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    obtain ⟨y_diff, hyd_emb, hyd_bd⟩ := hg_lift (g m - g n)
    have heq_x : x_n m - x_n n = y_diff := by
      apply ExtrapolationSpace.embed_injective T
      rw [map_sub, hx_emb m, hx_emb n, hyd_emb]
      have hm_loc : MemLpLoc 1 (g m : ℝ → Y) := Continuous.memLpLoc (g m).continuous
      have hn_loc : MemLpLoc 1 (g n : ℝ → Y) := Continuous.memLpLoc (g n).continuous
      have hadd := inputMap_add T B t (hm_loc.sub hn_loc) hn_loc
      rw [sub_add_cancel] at hadd
      have hsub : inputMap T B t (g m) - inputMap T B t (g n) =
          inputMap T B t ((g m : ℝ → Y) - g n) := by rw [hadd]; abel
      exact hsub
    have hm_i : IntegrableOn (g m : ℝ → Y) (Set.Ioc 0 t) volume :=
      (g m).continuous.integrableOn_Ioc
    have hn_i : IntegrableOn (g n : ℝ → Y) (Set.Ioc 0 t) volume :=
      (g n).continuous.integrableOn_Ioc
    have hv_i : IntegrableOn (v : ℝ → Y) (Set.Ioc 0 t) volume := (lp_memLpLoc v).integrableOn_Ioc t
    have hvm_i := hv_i.sub hm_i
    have hvn_i := hv_i.sub hn_i
    have hL1_le : ∫ s in Set.Ioc 0 t, ‖(g m - g n) s‖ ≤
        (∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖) +
          ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g m s‖ := by
      calc ∫ s in Set.Ioc 0 t, ‖(g m - g n) s‖
          ≤ ∫ s in Set.Ioc 0 t, (‖(v : ℝ → Y) s - g n s‖ + ‖(v : ℝ → Y) s - g m s‖) := by
            refine MeasureTheory.setIntegral_mono_on (hm_i.sub hn_i).integrable.norm
              (hvn_i.integrable.norm.add hvm_i.integrable.norm) measurableSet_Ioc fun s _ ↦ ?_
            have htri : ‖(g m - g n) s‖ = ‖((v : ℝ → Y) s - g n s) - ((v : ℝ → Y) s - g m s)‖ := by
              congr 1; simp [sub_eq_add_neg]; abel
            rw [htri]; exact norm_sub_le _ _
        _ = (∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖) +
              ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g m s‖ :=
            MeasureTheory.integral_add hvn_i.integrable.norm hvm_i.integrable.norm
    have hm_lt := hN m hm
    have hn_lt := hN n hn
    have hnn_m : 0 ≤ ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g m s‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    have hnn_n : 0 ≤ ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_m] at hm_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_n] at hn_lt
    have hsum_lt : (∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖) +
        (∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g m s‖) < ε / (C + 1) := by
      have h1 : ε / (2 * (C + 1)) + ε / (2 * (C + 1)) = ε / (C + 1) := by
        field_simp [hC1.ne']; ring
      linarith
    rw [dist_eq_norm, heq_x]
    calc ‖y_diff‖
        ≤ C * ∫ s in Set.Ioc 0 t, ‖(g m - g n) s‖ := hyd_bd
      _ ≤ C * ((∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖) +
            ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g m s‖) := mul_le_mul_of_nonneg_left hL1_le hC_nn
      _ ≤ (C + 1) * ((∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖) +
            ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g m s‖) := by nlinarith [hnn_m, hnn_n]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hsum_lt hC1
      _ = ε := mul_div_cancel₀ _ hC1.ne'
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  refine ⟨x, ?_⟩
  have h1 : Tendsto (fun n ↦ ExtrapolationSpace.embed T (x_n n)) atTop
      (𝓝 (ExtrapolationSpace.embed T x)) :=
    ((ExtrapolationSpace.embed T).continuous.tendsto x).comp hx_lim
  have h2 : Tendsto (fun n ↦ inputMap T B t (g n)) atTop (𝓝 (inputMap T B t v)) := by
    let w_n : ℕ → Lp Y 1 posRayMeasure := fun n ↦
      truncateToPosRayLp (Continuous.memLpLoc (g n).continuous) t
    let w : Lp Y 1 posRayMeasure := truncateToPosRayLp (lp_memLpLoc v) t
    have hw_lim : Tendsto w_n atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgn_tendsto ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdist : dist (w_n n) w = ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖ := by
        rw [dist_comm, dist_eq_norm, Lp.norm_def]
        have hdiff_ae : ((w - w_n n : Lp Y 1 posRayMeasure) : ℝ → Y) =ᵐ[posRayMeasure]
            (Set.Ioc 0 t).indicator (fun s ↦ (v : ℝ → Y) s - g n s) := by
          filter_upwards [Lp.coeFn_sub w (w_n n),
            coeFn_truncateToPosRayLp_of_pos (lp_memLpLoc v) ht,
            coeFn_truncateToPosRayLp_of_pos (Continuous.memLpLoc (g n).continuous) ht] with
              s hs h1 h2
          rw [hs, Pi.sub_apply, h1, h2]
          by_cases hmem : s ∈ Set.Ioc 0 t <;> simp [hmem]
        have h_e1 : eLpNorm ((w - w_n n : Lp Y 1 posRayMeasure) : ℝ → Y) 1 posRayMeasure =
            eLpNorm (fun s ↦ (v : ℝ → Y) s - g n s) 1 (intervalMeasure t) := by
          rw [eLpNorm_congr_ae hdiff_ae,
            eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
            ← intervalMeasure_eq_posRayMeasure_restrict]
        have h_int1 : Integrable (fun s ↦ (v : ℝ → Y) s - g n s) (intervalMeasure t) :=
          memLp_one_iff_integrable.mp
            (hv_mem.sub ((Continuous.memLpLoc (g n).continuous).memLp_intervalMeasure t))
        have h_e1_val : eLpNorm (fun s ↦ (v : ℝ → Y) s - g n s) 1 (intervalMeasure t) =
            ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖) := by
          rw [eLpNorm_one_eq_lintegral_eNorm h_int1.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm h_int1, intervalMeasure_def]
        rw [h_e1, h_e1_val,
          ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
      rw [hdist]
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)] using hN n hn
    have hcont := ((inputMapCLM T B 1 t).continuous.tendsto w).comp hw_lim
    have heq_lhs : (fun n ↦ inputMapCLM T B 1 t (w_n n)) = fun n ↦ inputMap T B t (g n) :=
      funext fun n ↦ (inputMapCLM_apply T B 1 t (w_n n)).trans
        (inputMap_truncateToPosRayLp T B _ t)
    have heq_rhs : inputMapCLM T B 1 t w = inputMap T B t v :=
      (inputMapCLM_apply T B 1 t w).trans (inputMap_truncateToPosRayLp T B _ t)
    change Tendsto (fun n ↦ inputMapCLM T B 1 t (w_n n)) atTop
      (𝓝 (inputMapCLM T B 1 t w)) at hcont
    rwa [heq_lhs, heq_rhs] at hcont
  have h1' : Tendsto (fun n ↦ inputMap T B t (g n)) atTop
      (𝓝 (ExtrapolationSpace.embed T x)) := by
    simpa only [← hx_emb] using h1
  exact tendsto_nhds_unique h1' h2


end PositiveAdmissibility

end Papers.arxiv_2604_11031

end
