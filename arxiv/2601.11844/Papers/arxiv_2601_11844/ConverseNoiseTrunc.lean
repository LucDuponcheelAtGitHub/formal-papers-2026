module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ConverseNoiseAlign

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Truncated Shear-Cancellation Mutual-Information Bound for Section V Converse

Provides the $\delta$-truncated noisy-shear comparison inequality
`channelMutualInfo_prod_noise_shear_trunc_le` for Lemma 2 (`isit2026_ver7.tex:865–912`) in
Section V of Bi and Wigger (`arXiv:2601.11844v1`), handling deep-fade slots with
$\|h(s)\| \le \delta$ via a variance-$(1 + V_B)$ complex Gaussian reference without requiring
inverse-fading log-integrability.

## Main declarations

- `channelMutualInfo_prod_noise_shear_trunc_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder RealInnerProductSpace

theorem channelMutualInfo_prod_noise_shear_trunc_le {α ι : Type*} [Finite α] [Fintype ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {n : ℕ} (f : α → Fin n → ℂ)
    (h : Fin n → ℂ) (g : Fin n → ι → ℂ) {δ V_B : ℝ} (hδ : 0 < δ) (hVB : 0 ≤ V_B) :
    let P_Z₁ : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n ↦ stdComplexGaussian
    let P_Z₂ : Measure (Fin n → ι → ℂ) :=
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ stdComplexGaussian
    let Y₁ : α → (Fin n → ℂ) × (Fin n → ι → ℂ) → Fin n → ℂ :=
      fun x z s ↦ h s * f x s + z.1 s
    let Y₂ : α → (Fin n → ℂ) × (Fin n → ι → ℂ) → Fin n → ι → ℂ :=
      fun x z s i ↦ g s i * f x s + z.2 s i
    mutualInfoRV Prod.fst (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
        (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2)) (P_X.prod (P_Z₁.prod P_Z₂)) ≤
      mutualInfoRV Prod.fst (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
        Y₁ ω.1 ω.2) (P_X.prod (P_Z₁.prod P_Z₂)) +
        ENNReal.ofReal (∑ s : Fin n,
          if δ < ‖h s‖ then
            Real.log (1 + ∑ i : ι, ‖g s i / h s‖ ^ 2)
          else
            (Fintype.card ι : ℝ) * Real.log (1 + V_B) - (Fintype.card ι : ℝ) +
              ((Fintype.card ι : ℝ) +
                (∑ i : ι, ‖g s i‖ ^ 2) * ∫ x : α, ‖f x s‖ ^ 2 ∂P_X) / (1 + V_B)) := by
  classical
  intro P_Z₁ P_Z₂ Y₁ Y₂
  let _ : IsProbabilityMeasure stdComplexGaussian := instIsProbabilityMeasureStdComplexGaussian
  let _ : IsProbabilityMeasure (Measure.pi fun _ : ι ↦ stdComplexGaussian) := inferInstance
  let _ : IsProbabilityMeasure P_Z₁ := inferInstance
  let _ : IsProbabilityMeasure P_Z₂ := inferInstance
  let P_Z : Measure ((Fin n → ℂ) × (Fin n → ι → ℂ)) := P_Z₁.prod P_Z₂
  let P_Z_s : Measure (ℂ × (ι → ℂ)) :=
    stdComplexGaussian.prod (Measure.pi fun _ : ι ↦ stdComplexGaussian)
  let c : Fin n → ι → ℂ := fun s i ↦ if δ < ‖h s‖ then g s i / h s else 0
  let shear_eqv : ((Fin n → ℂ) × (Fin n → ι → ℂ)) ≃ᵐ ((Fin n → ℂ) × (Fin n → ι → ℂ)) :=
    { toFun := fun p ↦ (p.1, fun s i ↦ p.2 s i - c s i * p.1 s)
      invFun := fun q ↦ (q.1, fun s i ↦ q.2 s i + c s i * q.1 s)
      left_inv := fun p ↦ by ext s i <;> simp
      right_inv := fun q ↦ by ext s i <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
        measurable_pi_iff.mpr fun i ↦ by fun_prop)
      measurable_invFun := measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
        measurable_pi_iff.mpr fun i ↦ by fun_prop) }
  let φ : α → ((Fin n → ℂ) × (Fin n → ι → ℂ)) → ((Fin n → ℂ) × (Fin n → ι → ℂ)) :=
    fun x z ↦ (Y₁ x z, fun s i ↦
      if δ < ‖h s‖ then z.2 s i - (g s i / h s) * z.1 s else g s i * f x s + z.2 s i)
  have hf_meas : Measurable f := measurable_of_finite f
  have hY₁_meas : Measurable (Function.uncurry Y₁) := Measurable.of_eval fun s ↦
    (measurable_const.mul ((measurable_pi_apply s).comp (hf_meas.comp measurable_fst))).add
      ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
  have hY₂_meas : Measurable (Function.uncurry Y₂) :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦
      (measurable_const.mul ((measurable_pi_apply s).comp (hf_meas.comp measurable_fst))).add
        ((measurable_pi_apply i).comp
          ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)))
  have hφ_meas : Measurable (Function.uncurry φ) := by
    refine hY₁_meas.prodMk (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun i ↦ ?_)
    by_cases hs : δ < ‖h s‖
    · simp only [hs, ↓reduceIte]
      have hz2 : Measurable (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦ ω.2.2 s i) :=
        (measurable_pi_apply i).comp
          ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))
      have hz1 : Measurable (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦ ω.2.1 s) :=
        (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)
      exact hz2.sub (measurable_const.mul hz1)
    · simp only [hs, ↓reduceIte]
      exact (measurable_pi_apply i).comp ((measurable_pi_apply s).comp hY₂_meas)
  have hshear_eq : (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
        shear_eqv (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2)) = fun ω ↦ φ ω.1 ω.2 := by
    ext ω
    · rfl
    · rename_i s i
      simp only [shear_eqv, φ, Y₁, Y₂, c, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      by_cases hs : δ < ‖h s‖
      · simp only [hs, ↓reduceIte]
        have hhs : h s ≠ 0 := norm_pos_iff.mp (hδ.trans hs)
        have hdiv : (g s i / h s) * (h s * f ω.1 s) = g s i * f ω.1 s := by
          rw [← mul_assoc, div_mul_cancel₀ _ hhs]
        rw [mul_add, hdiv]; ring
      · simp only [hs, ↓reduceIte, zero_mul, sub_zero]
  have hmi_eq :
      mutualInfoRV Prod.fst (fun ω : α × ((Fin n → ℂ) × (Fin n → ι → ℂ)) ↦
          (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2)) (P_X.prod P_Z) =
        mutualInfoRV Prod.fst (fun ω ↦ φ ω.1 ω.2) (P_X.prod P_Z) := by
    rw [← mutualInfoRV_comp_equiv_right (V := fun ω ↦ (Y₁ ω.1 ω.2, Y₂ ω.1 ω.2))
      measurable_fst.aemeasurable (hY₁_meas.prodMk hY₂_meas).aemeasurable shear_eqv]
    simp only [Function.comp_def, hshear_eq]
  let κ : Kernel α ((Fin n → ℂ) × (Fin n → ι → ℂ)) :=
    (Kernel.deterministic (Function.uncurry φ) hφ_meas) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)
  let κ₁ : Kernel α (Fin n → ℂ) :=
    (Kernel.deterministic (Function.uncurry Y₁) hY₁_meas) ∘ₖ (Kernel.id ×ₖ Kernel.const α P_Z)
  have hκ_apply : ∀ x : α, κ x = P_Z.map (fun z ↦ φ x z) := fun x ↦
    kernel_deterministic_comp_id_prod_const_apply P_Z hφ_meas x
  have hκ₁_apply : ∀ x : α, κ₁ x = P_Z.map (fun z ↦ Y₁ x z) := fun x ↦
    kernel_deterministic_comp_id_prod_const_apply P_Z hY₁_meas x
  have hκ_fst : ∀ x : α, (κ x).fst = κ₁ x := fun x ↦ by
    have hφx : Measurable (fun z ↦ φ x z) := hφ_meas.comp measurable_prodMk_left
    rw [hκ_apply x, hκ₁_apply x, Measure.fst, Measure.map_map measurable_fst hφx]; rfl
  let φ_s : α → Fin n → ℂ × (ι → ℂ) → ℂ × (ι → ℂ) := fun x s p ↦
    (h s * f x s + p.1, fun i ↦
      if δ < ‖h s‖ then p.2 i - (g s i / h s) * p.1 else g s i * f x s + p.2 i)
  have hφ_s_meas : ∀ (x : α) (s : Fin n), Measurable (φ_s x s) := fun x s ↦ by
    refine (measurable_const.add measurable_fst).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
    by_cases hs : δ < ‖h s‖
    · simp only [hs, ↓reduceIte]
      exact ((measurable_pi_apply i).comp measurable_snd).sub (measurable_const.mul measurable_fst)
    · simp only [hs, ↓reduceIte]
      exact measurable_const.add ((measurable_pi_apply i).comp measurable_snd)
  let ρ_s : α → Fin n → Measure (ℂ × (ι → ℂ)) := fun x s ↦ P_Z_s.map (φ_s x s)
  have hρ_s_prob : ∀ (x : α) (s : Fin n), IsProbabilityMeasure (ρ_s x s) := fun _ _ ↦ inferInstance
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℂ (ι → ℂ) (Fin n)
  let P₀ : Measure (Fin n → ℂ × (ι → ℂ)) := Measure.pi fun _ : Fin n ↦ P_Z_s
  have hmp_e := measurePreserving_arrowProdEquivProdArrow ℂ (ι → ℂ) (Fin n)
    (fun _ ↦ stdComplexGaussian) (fun _ ↦ Measure.pi fun _ : ι ↦ stdComplexGaussian)
  have hκ_pi : ∀ x : α, κ x = (Measure.pi (ρ_s x)).map e := fun x ↦ by
    have hcomp : φ x ∘ e = e ∘ (fun q s ↦ φ_s x s (q s)) := rfl
    have hpi_meas : Measurable (fun (q : Fin n → ℂ × (ι → ℂ)) s ↦ φ_s x s (q s)) :=
      measurable_pi_iff.mpr fun s ↦ (hφ_s_meas x s).comp (measurable_pi_apply s)
    have hpi_map : P₀.map (fun q s ↦ φ_s x s (q s)) = Measure.pi (ρ_s x) := by
      let _ : ∀ s, IsProbabilityMeasure (ρ_s x s) := hρ_s_prob x
      refine (Measure.pi_eq fun E hE ↦ ?_).symm
      rw [Measure.map_apply hpi_meas (MeasurableSet.univ_pi hE)]
      have hpre : (fun q s ↦ φ_s x s (q s)) ⁻¹' Set.univ.pi E =
          Set.univ.pi fun k ↦ φ_s x k ⁻¹' E k := by ext q; simp
      rw [hpre, Measure.pi_pi]
      exact Finset.prod_congr rfl fun k _ ↦ (Measure.map_apply (hφ_s_meas x k) (hE k)).symm
    have hφx : Measurable (φ x) := hφ_meas.comp measurable_prodMk_left
    rw [hκ_apply x]
    dsimp only [P_Z, P_Z₁, P_Z₂]
    rw [← hmp_e.map_eq, Measure.map_map hφx e.measurable, hcomp,
      ← Measure.map_map e.measurable hpi_meas, hpi_map]
  have hκ_snd_pi : ∀ x : α, (κ x).snd = Measure.pi fun s ↦ (ρ_s x s).snd := fun x ↦ by
    let _ : ∀ s, IsProbabilityMeasure (ρ_s x s) := hρ_s_prob x
    rw [hκ_pi x, Measure.snd, Measure.map_map measurable_snd e.measurable]
    change (Measure.pi (ρ_s x)).map (fun q s ↦ Prod.snd (q s)) = _
    rw [Measure.pi_map_pi fun s ↦ measurable_snd.aemeasurable]; rfl
  let Q_s : Fin n → Measure (ι → ℂ) := fun s ↦
    if δ < ‖h s‖ then P_Z_s.map (fun p : ℂ × (ι → ℂ) ↦ fun i ↦ p.2 i - (g s i / h s) * p.1)
    else properComplexGaussianMeasure (0 : ι → ℂ) (((1 + V_B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
  have hQ_s_prob : ∀ s : Fin n, IsProbabilityMeasure (Q_s s) := fun s ↦ by
    dsimp only [Q_s]; split_ifs
    · have hm : Measurable (fun p : ℂ × (ι → ℂ) ↦ fun i ↦ p.2 i - (g s i / h s) * p.1) :=
        measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_snd).sub (measurable_const.mul measurable_fst)
      exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    · infer_instance
  let Q_W : Measure (Fin n → ι → ℂ) := Measure.pi Q_s
  have hQ_W_prob : IsProbabilityMeasure Q_W := inferInstance
  let P_U : Measure (Fin n → ℂ) := κ₁ ∘ₘ P_X
  have hP_U_prob : IsProbabilityMeasure P_U := inferInstance
  have hmi_κ : ∀ x : α,
      mutualInfo (κ x) =
        ENNReal.ofReal (∑ s : Fin n,
          if δ < ‖h s‖ then Real.log (1 + ∑ i : ι, ‖g s i / h s‖ ^ 2) else 0) := fun x ↦ by
    let _ : ∀ s, IsProbabilityMeasure (ρ_s x s) := hρ_s_prob x
    have hfst : ((Measure.pi (ρ_s x)).map e).fst = Measure.pi fun s ↦ (ρ_s x s).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
      change (Measure.pi (ρ_s x)).map (fun q s ↦ Prod.fst (q s)) = _
      rw [Measure.pi_map_pi fun s ↦ measurable_fst.aemeasurable]; rfl
    have hsnd : ((Measure.pi (ρ_s x)).map e).snd = Measure.pi fun s ↦ (ρ_s x s).snd := by
      rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
      change (Measure.pi (ρ_s x)).map (fun q s ↦ Prod.snd (q s)) = _
      rw [Measure.pi_map_pi fun s ↦ measurable_snd.aemeasurable]; rfl
    have hprod_eq : ((Measure.pi (ρ_s x)).map e).fst.prod ((Measure.pi (ρ_s x)).map e).snd =
        (Measure.pi fun s ↦ (ρ_s x s).fst.prod (ρ_s x s).snd).map e := by
      rw [hfst, hsnd]
      exact (measurePreserving_arrowProdEquivProdArrow ℂ (ι → ℂ) (Fin n)
        (fun s ↦ (ρ_s x s).fst) (fun s ↦ (ρ_s x s).snd)).map_eq.symm
    rw [hκ_pi x, mutualInfo_def, hprod_eq, klDiv_map_measurableEquiv_self,
      klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi, zero_add]
    have hterm : ∀ s : Fin n,
        klDiv ((Measure.pi (ρ_s x)).map (Function.eval s)) ((ρ_s x s).fst.prod (ρ_s x s).snd) =
          ENNReal.ofReal
            (if δ < ‖h s‖ then Real.log (1 + ∑ i : ι, ‖g s i / h s‖ ^ 2) else 0) := fun s ↦ by
      rw [(measurePreserving_eval (ρ_s x) s).map_eq, ← mutualInfo_def]
      by_cases hs : δ < ‖h s‖
      · simp only [hs, ↓reduceIte]
        let trans : ℂ ≃ᵐ ℂ :=
          { toFun := fun u ↦ h s * f x s + u, invFun := fun u ↦ u - h s * f x s
            left_inv := fun u ↦ by ring, right_inv := fun u ↦ by ring
            measurable_toFun := measurable_const.add measurable_id
            measurable_invFun := measurable_id.sub measurable_const }
        let shear_slot : ℂ × (ι → ℂ) → ℂ × (ι → ℂ) :=
          fun p ↦ (p.1, fun i ↦ p.2 i - (g s i / h s) * p.1)
        have hshear_slot_meas : Measurable shear_slot :=
          measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
            ((measurable_pi_apply i).comp measurable_snd).sub
              (measurable_const.mul measurable_fst))
        have hmap_slot : ρ_s x s =
            (P_Z_s.map shear_slot).map (trans.prodCongr (MeasurableEquiv.refl _)) := by
          dsimp only [ρ_s]
          rw [Measure.map_map (trans.prodCongr (MeasurableEquiv.refl _)).measurable
            hshear_slot_meas]
          congr 1; ext p <;> [rfl; (simp [φ_s, hs, shear_slot]; rfl)]
        rw [hmap_slot, mutualInfo_map_prodCongr, mutualInfo_shear_noise_slot_eq]
      · simp only [hs, ↓reduceIte, ENNReal.ofReal_zero]
        let f₁ : ℂ → ℂ := fun u ↦ h s * f x s + u
        let f₂ : (ι → ℂ) → (ι → ℂ) := fun w i ↦ g s i * f x s + w i
        have hf₁ : Measurable f₁ := measurable_const.add measurable_id
        have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun i ↦
          measurable_const.add (measurable_pi_apply i)
        have hfun : φ_s x s = Prod.map f₁ f₂ := by ext p <;> [rfl; simp [φ_s, hs, f₂]]
        have hprod_s : ρ_s x s = (stdComplexGaussian.map f₁).prod
            ((Measure.pi fun _ : ι ↦ stdComplexGaussian).map f₂) := by
          dsimp only [ρ_s, P_Z_s]; rw [hfun, ← Measure.map_prod_map _ _ hf₁ hf₂]
        rw [hprod_s, mutualInfo_prod]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by
      split_ifs
      · exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      · exact le_rfl]
  let M : ℕ := Fintype.card ι
  let eι : Fin M ≃ ι := (Fintype.equivFin ι).symm
  let eFin : (ι → ℂ) ≃ᵐ (Fin M → ℂ) :=
    { toFun := fun w k ↦ w (eι k), invFun := fun u i ↦ u (eι.symm i)
      left_inv := fun w ↦ funext fun i ↦ by simp
      right_inv := fun u ↦ funext fun k ↦ by simp
      measurable_toFun := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (eι k)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (eι.symm i) }
  have hkl_bad_nn : ∀ x : α, ∀ s : Fin n,
      0 ≤ (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) +
        ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B) := fun x s ↦ by
    have hu : 0 < 1 + V_B := by linarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hlog
    have h1 : 0 ≤ Real.log (1 + V_B) - 1 + 1 / (1 + V_B) := by rw [one_div]; linarith
    have hM := mul_nonneg (Nat.cast_nonneg M) h1
    have hquad : 0 ≤ ((∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B) :=
      div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)) hu.le
    nlinarith [show (M : ℝ) * (Real.log (1 + V_B) - 1 + 1 / (1 + V_B)) =
      (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) + (M : ℝ) / (1 + V_B) by ring,
      show ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B) =
        (M : ℝ) / (1 + V_B) + ((∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B) by ring]
  have hkl_snd : ∀ x : α,
      klDiv ((κ x).snd) Q_W =
        ENNReal.ofReal (∑ s : Fin n,
          if δ < ‖h s‖ then 0
          else (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) +
            ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B)) := fun x ↦ by
    let _ : ∀ s, IsProbabilityMeasure (ρ_s x s) := hρ_s_prob x
    let _ : ∀ s, IsProbabilityMeasure (ρ_s x s).snd := fun _ ↦ inferInstance
    let _ : ∀ s, IsProbabilityMeasure (Q_s s) := hQ_s_prob
    rw [hκ_snd_pi x, klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi, zero_add]
    have hterm : ∀ s : Fin n,
        klDiv ((Measure.pi fun t ↦ (ρ_s x t).snd).map (Function.eval s)) (Q_s s) =
          ENNReal.ofReal (if δ < ‖h s‖ then 0
            else (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) +
              ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B)) := fun s ↦ by
      rw [(measurePreserving_eval (fun t ↦ (ρ_s x t).snd) s).map_eq]
      by_cases hs : δ < ‖h s‖
      · simp only [hs, ↓reduceIte, ENNReal.ofReal_zero]
        have hsnd_eq : (ρ_s x s).snd = Q_s s := by
          dsimp only [ρ_s, Q_s]
          rw [Measure.snd, Measure.map_map measurable_snd (hφ_s_meas x s)]
          simp only [hs, ↓reduceIte]; congr 1; ext p i; simp [φ_s, hs]
        rw [hsnd_eq, klDiv_self]
      · simp only [hs, ↓reduceIte]
        let f₂ : (ι → ℂ) → (ι → ℂ) := fun w i ↦ g s i * f x s + w i
        have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun i ↦
          measurable_const.add (measurable_pi_apply i)
        have hsnd_map : (ρ_s x s).snd = (Measure.pi fun _ : ι ↦ stdComplexGaussian).map f₂ := by
          dsimp only [ρ_s, P_Z_s]; rw [Measure.snd, Measure.map_map measurable_snd (hφ_s_meas x s)]
          have hcomp : Prod.snd ∘ φ_s x s = f₂ ∘ Prod.snd := by ext p i; simp [φ_s, hs, f₂]
          rw [hcomp, ← Measure.map_map hf₂ measurable_snd, Measure.map_snd_prod, measure_univ,
            one_smul]
        have hgauss_s : (ρ_s x s).snd = properComplexGaussianMeasure (fun i ↦ g s i * f x s) 1 := by
          rw [hsnd_map, ← properComplexGaussianMeasure_one_eq_pi]
          have haff := map_affine_properComplexGaussianMeasure (0 : ι → ℂ)
            Matrix.PosDef.one.posSemidef (1 : Matrix ι ι ℂ) (fun i ↦ g s i * f x s)
          have hadd : (fun w : ι → ℂ ↦ (1 : Matrix ι ι ℂ) *ᵥ w + fun i ↦ g s i * f x s) = f₂ := by
            ext w i; simp [f₂, add_comm]
          rw [hadd, Matrix.mulVec_zero, zero_add, Matrix.mul_one, Matrix.conjTranspose_one,
            Matrix.mul_one] at haff
          exact haff
        have hQ_eq : Q_s s = properComplexGaussianMeasure (0 : ι → ℂ)
            (((1 + V_B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by dsimp only [Q_s]; simp [hs]
        have hmap1 : ((ρ_s x s).snd).map eFin = properComplexGaussianMeasure
            (fun k ↦ g s (eι k) * f x s) (1 : Matrix (Fin M) (Fin M) ℂ) := by
          rw [hgauss_s]
          have h := map_comp_properComplexGaussianMeasure (fun i ↦ g s i * f x s)
            (Matrix.PosDef.one (n := ι) (R := ℂ)).posSemidef eι
          have hsub : (1 : Matrix ι ι ℂ).submatrix eι eι = 1 := by ext j k; simp [Matrix.one_apply]
          rwa [hsub] at h
        have hmap2 : (Q_s s).map eFin = properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((1 + V_B : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
          rw [hQ_eq]
          let D : Matrix ι ι ℂ := ((Real.sqrt (1 + V_B) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
          have hD_eq : Dᴴ * D = ((1 + V_B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
            dsimp only [D]
            rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
          have hpsd : (((1 + V_B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
            rw [← hD_eq]; exact Matrix.posSemidef_conjTranspose_mul_self D
          have h := map_comp_properComplexGaussianMeasure (0 : ι → ℂ) hpsd eι
          have hsub : (((1 + V_B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).submatrix eι eι =
              ((1 + V_B : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
            ext j k; simp [Matrix.one_apply]
          rwa [hsub] at h
        have hsum_norm : ∑ k : Fin M, ‖g s (eι k) * f x s‖ ^ 2 =
            (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2 := by
          have h1 : (fun k : Fin M ↦ ‖g s (eι k) * f x s‖ ^ 2) =
              fun k ↦ ‖g s (eι k)‖ ^ 2 * ‖f x s‖ ^ 2 := by ext k; rw [norm_mul, mul_pow]
          rw [h1, ← Finset.sum_mul, eι.sum_comp (fun i ↦ ‖g s i‖ ^ 2)]
        rw [← klDiv_map_measurableEquiv_self _ _ eFin, hmap1, hmap2,
          klDiv_properComplexGaussian_one_diag M (fun k ↦ g s (eι k) * f x s) hVB, hsum_norm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by
      split_ifs
      · exact le_rfl
      · exact hkl_bad_nn x s]
  let rem : α → ℝ := fun x ↦ ∑ s : Fin n,
    if δ < ‖h s‖ then Real.log (1 + ∑ i : ι, ‖g s i / h s‖ ^ 2)
    else (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) +
      ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B)
  have hrem_nn : ∀ x : α, 0 ≤ rem x := fun x ↦ Finset.sum_nonneg fun s _ ↦ by
    split_ifs
    · exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    · exact hkl_bad_nn x s
  have hkl_x : ∀ x : α,
      klDiv (κ x) (P_U.prod Q_W) = klDiv (κ₁ x) (κ₁ ∘ₘ P_X) + ENNReal.ofReal (rem x) := fun x ↦ by
    rw [klDiv_prod_eq_mutualInfo_add (κ x) P_U Q_W, hmi_κ x, hκ_fst x, hκ_snd_pi x,
      ← hκ_snd_pi x, hkl_snd x, add_right_comm _ (klDiv (κ₁ x) P_U), ← ENNReal.ofReal_add
        (Finset.sum_nonneg fun s _ ↦ by
          split_ifs
          · exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          · exact le_rfl)
        (Finset.sum_nonneg fun s _ ↦ by
          split_ifs
          · exact le_rfl
          · exact hkl_bad_nn x s)]
    have hsum_eq :
        (∑ s : Fin n, if δ < ‖h s‖ then Real.log (1 + ∑ i : ι, ‖g s i / h s‖ ^ 2) else 0) +
          ∑ s : Fin n, (if δ < ‖h s‖ then 0
            else (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) +
              ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B)) = rem x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    rw [hsum_eq, add_comm (ENNReal.ofReal (rem x))]
  have hbound := mutualInfo_compProd_le_lintegral_klDiv P_X κ (P_U.prod Q_W)
  have hmeas_kl1 : Measurable (fun x : α ↦ klDiv (κ₁ x) (κ₁ ∘ₘ P_X)) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ₁ (Kernel.const α (κ₁ ∘ₘ P_X))
  have hlint_eq :
      ∫⁻ x : α, klDiv (κ x) (P_U.prod Q_W) ∂P_X =
        mutualInfo (P_X ⊗ₘ κ₁) + ENNReal.ofReal (∫ x : α, rem x ∂P_X) := by
    simp_rw [hkl_x]
    rw [lintegral_add_left hmeas_kl1, ← mutualInfo_compProd_eq_lintegral_klDiv,
      ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (Filter.Eventually.of_forall hrem_nn)]
  have hint_rem_eq :
      ∫ x : α, rem x ∂P_X =
        ∑ s : Fin n,
          if δ < ‖h s‖ then Real.log (1 + ∑ i : ι, ‖g s i / h s‖ ^ 2)
          else (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) +
            ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ∫ x : α, ‖f x s‖ ^ 2 ∂P_X) / (1 + V_B) := by
    dsimp only [rem]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : δ < ‖h s‖
    · simp only [hs, ↓reduceIte, integral_const, probReal_univ, one_smul]
    · simp only [hs, ↓reduceIte]
      have heq_fn :
          (fun x : α ↦ (M : ℝ) * Real.log (1 + V_B) - (M : ℝ) +
              ((M : ℝ) + (∑ i : ι, ‖g s i‖ ^ 2) * ‖f x s‖ ^ 2) / (1 + V_B)) =
            fun x ↦ ((M : ℝ) * Real.log (1 + V_B) - (M : ℝ) + (M : ℝ) / (1 + V_B)) +
              (((∑ i : ι, ‖g s i‖ ^ 2) / (1 + V_B)) * ‖f x s‖ ^ 2) := by ext x; ring
      rw [heq_fn, integral_add (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul, integral_const_mul]
      ring
  rw [hmi_eq, mutualInfoRV_prod_eq_mutualInfo_compProd P_X P_Z hφ_meas,
    mutualInfoRV_prod_eq_mutualInfo_compProd P_X P_Z hY₁_meas, ← hint_rem_eq]
  exact hbound.trans_eq hlint_eq

end Papers.arxiv_2601_11844
