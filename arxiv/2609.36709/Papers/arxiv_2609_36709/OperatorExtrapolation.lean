module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.OperatorFoundations
public import Papers.arxiv_2609_36709.TanhPerturbation

/-!
# Stable Extrapolation for Deep Neural Networks and Neural Operators (`arXiv:2609.36709v2`)

Proves the out-of-distribution generalization guarantees for deep neural operator (DNO) and
feedforward `tanh` deep neural network (DNN) learning of $(\bm{b}, \varepsilon)$-holomorphic
operators and functions from Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang, *"Into the danger
zone: stable extrapolation in high-dimensional function and operator learning"*
(`arXiv:2609.36709v2`, 2026):

- `opl_ood_approx`: general $(\sigma, \tau)$-approximate-minimizer out-of-distribution
  $L^\infty_\mu$ error bound for PCA-encoder / linear-decoder `tanh` neural operators between
  separable real Hilbert spaces (`arXiv_supplement_renamed.tex`, Theorem `thm:opl-ood-app`).
- `operator_learning_extrap`: unknown-anisotropy sample-efficient out-of-distribution operator
  learning bound with explicit width $O(m / \log \omega_{\min})$ and depth
  $O(\log(\log m / \log \omega_{\min}))$ (`arXiv_main_renamed.tex`, Theorem
  `thm:operator-learning-extrap`).
- `deep_learning_extrap`: unknown-anisotropy out-of-distribution deep learning bound for scalar
  $(\bm{b}, \varepsilon)$-holomorphic functions of infinitely many variables, deduced from
  `operator_learning_extrap` via the Karhunen–Loève pushforward on $\ell^2(\mathbb{N})$
  (`arXiv_main_renamed.tex`, Theorem `thm:deep-learning-extrap`).

High-probability sample-complexity bounds invoke `ProbabilityTheory.bounded_riesz_system_rip`
(via `poly_optimized_least_squares_hilbert`); all remaining arguments use standard Lean axioms.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§4.2` Theorem
`thm:deep-learning-extrap`, `§5.2` Theorem `thm:operator-learning-extrap`) and
`arXiv_supplement_renamed.tex` (`§A.5.2–A.5.3`, Theorem
`thm:opl-ood-app` and final arguments) in `arXiv:2609.36709v2`.
-/

open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set NeuralNetwork

namespace Papers.arxiv_2609_36709

public section

/-! ### 1. Measure-Theoretic Product Sample Helpers -/

section ProductMeasureHelpers

private lemma measurableSet_unitCube_local : MeasurableSet unitCube := by
  rw [unitCube_def]
  exact measurableSet_hyperrectBox _

private lemma measure_compl_forall_comp_mem_null {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    {ν : Measure Ω₁} [SigmaFinite ν] {Φ : Ω₁ → Ω₂} {S : Set Ω₂}
    (hS_ae : ∀ᵐ u ∂ν, Φ u ∈ S) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ ν) {X_s : Fin m → Ω₁ | ∀ i : Fin m, Φ (X_s i) ∈ S}ᶜ = 0 := by
  have hcompl_eq : {X_s : Fin m → Ω₁ | ∀ i : Fin m, Φ (X_s i) ∈ S}ᶜ =
      ⋃ i : Fin m, Function.eval i ⁻¹' {u : Ω₁ | Φ u ∉ S} := by
    ext X_s
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, Set.mem_preimage,
      Function.eval]
  rw [hcompl_eq]
  exact measure_iUnion_null fun i ↦
    Measure.pi_eval_preimage_null (fun _ : Fin m ↦ ν) (ae_iff.mp hS_ae)

private lemma measurableSet_forall_comp_mem {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {Φ : Ω₁ → Ω₂} (hΦ : Measurable Φ) {S : Set Ω₂} (hS : MeasurableSet S)
    (m : ℕ) :
    MeasurableSet {X_s : Fin m → Ω₁ | ∀ i : Fin m, Φ (X_s i) ∈ S} := by
  have heq : {X_s : Fin m → Ω₁ | ∀ i : Fin m, Φ (X_s i) ∈ S} =
      ⋂ i : Fin m, (fun X_s : Fin m → Ω₁ ↦ Φ (X_s i)) ⁻¹' S := by
    ext X_s; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ hS.preimage (hΦ.comp (measurable_pi_apply i))

private lemma prob_pullback_inter_full {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} [IsProbabilityMeasure ν₁] {ν₂ : Measure Ω₂} [IsProbabilityMeasure ν₂]
    {Φ : Ω₁ → Ω₂} (hΦ : Measurable Φ) (hmap : Measure.map Φ ν₁ = ν₂) {m : ℕ}
    {E₂ : Set (Fin m → Ω₂)} (hE₂_meas : MeasurableSet E₂) {ε_prob : ℝ}
    (hE₂_prob : 1 - ε_prob ≤ (Measure.pi fun _ : Fin m ↦ ν₂).real E₂)
    (hE₂_compl : (Measure.pi fun _ : Fin m ↦ ν₂) E₂ᶜ ≤ ENNReal.ofReal ε_prob)
    {G : Set (Fin m → Ω₁)} (hG_meas : MeasurableSet G)
    (hG_null : (Measure.pi fun _ : Fin m ↦ ν₁) Gᶜ = 0) :
    let Φ_m : (Fin m → Ω₁) → (Fin m → Ω₂) := fun X_s i ↦ Φ (X_s i)
    let E₁ : Set (Fin m → Ω₁) := Φ_m ⁻¹' E₂ ∩ G
    MeasurableSet E₁ ∧
      1 - ε_prob ≤ (Measure.pi fun _ : Fin m ↦ ν₁).real E₁ ∧
      (Measure.pi fun _ : Fin m ↦ ν₁) E₁ᶜ ≤ ENNReal.ofReal ε_prob := by
  intro Φ_m E₁
  let P₁ := Measure.pi fun _ : Fin m ↦ ν₁
  let P₂ := Measure.pi fun _ : Fin m ↦ ν₂
  have hΦ_m_meas : Measurable Φ_m :=
    measurable_pi_iff.mpr fun i ↦ hΦ.comp (measurable_pi_apply i)
  have _ : ∀ _ : Fin m, SigmaFinite (ν₁.map Φ) := fun _ ↦ by
    rw [hmap]; infer_instance
  have hmap_pi : Measure.map Φ_m P₁ = P₂ := by
    dsimp only [P₁, P₂, Φ_m]
    rw [Measure.pi_map_pi fun _ ↦ hΦ.aemeasurable]
    simp_rw [hmap]
  have hpre_meas : MeasurableSet (Φ_m ⁻¹' E₂) := hE₂_meas.preimage hΦ_m_meas
  have hE₁_meas : MeasurableSet E₁ := hpre_meas.inter hG_meas
  have hpre_eq : P₁ (Φ_m ⁻¹' E₂) = P₂ E₂ := by
    rw [← hmap_pi, Measure.map_apply hΦ_m_meas hE₂_meas]
  have hpre_compl_eq : P₁ (Φ_m ⁻¹' E₂)ᶜ = P₂ E₂ᶜ := by
    rw [← Set.preimage_compl, ← hmap_pi, Measure.map_apply hΦ_m_meas hE₂_meas.compl]
  have hE₁_compl_le : P₁ E₁ᶜ ≤ P₁ (Φ_m ⁻¹' E₂)ᶜ := by
    have hcup : E₁ᶜ = (Φ_m ⁻¹' E₂)ᶜ ∪ Gᶜ := Set.compl_inter _ _
    rw [hcup]
    exact (measure_union_le _ _).trans_eq (by rw [hG_null, add_zero])
  have hE₁_compl : P₁ E₁ᶜ ≤ ENNReal.ofReal ε_prob :=
    hE₁_compl_le.trans (hpre_compl_eq.trans_le hE₂_compl)
  have hE₁_eq : P₁ E₁ = P₂ E₂ := by
    apply le_antisymm
    · exact (measure_mono Set.inter_subset_left).trans_eq hpre_eq
    · have hsub : Φ_m ⁻¹' E₂ ⊆ E₁ ∪ Gᶜ := fun x hx ↦ by
        by_cases hxG : x ∈ G
        · exact Or.inl ⟨hx, hxG⟩
        · exact Or.inr hxG
      calc P₂ E₂ = P₁ (Φ_m ⁻¹' E₂) := hpre_eq.symm
        _ ≤ P₁ (E₁ ∪ Gᶜ) := measure_mono hsub
        _ ≤ P₁ E₁ + P₁ Gᶜ := measure_union_le _ _
        _ = P₁ E₁ := by rw [hG_null, add_zero]
  have hE₁_prob : 1 - ε_prob ≤ P₁.real E₁ := by
    rw [Measure.real, hE₁_eq]
    exact hE₂_prob
  exact ⟨hE₁_meas, hE₁_prob, hE₁_compl⟩

private lemma log_pow_four_le_4096_mul_sqrt_local {u : ℝ} (hu : 1 ≤ u) :
    (Real.log u) ^ 4 ≤ 4096 * Real.sqrt u := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hlog : Real.log (u ^ (1 / 8 : ℝ)) ≤ u ^ (1 / 8 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (1 / 8))]
  rw [Real.log_rpow hu0] at hlog
  refine (pow_le_pow_left₀ (Real.log_nonneg hu) (by linarith : Real.log u ≤ 8 * u ^ (1 / 8 : ℝ))
    4).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hu0.le,
    Real.sqrt_eq_rpow]
  norm_num

end ProductMeasureHelpers

/-! ### 2. General DNO Out-of-Distribution Approximation Bound (`thm:opl-ood-app`) -/

section GeneralDNOApproximation

private lemma dno_error_combine_bound {C_ls T₁ T₂ T₃ T₄ T₅ A B : ℝ}
    (hCls : 0 ≤ C_ls) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃) (hT₄ : 0 ≤ T₄) (hT₅ : 0 ≤ T₅)
    (hA : A ≤ C_ls * (3 * T₁ + 3 * T₂ + 9 * T₃ + 4 * T₄ + 20 * T₅))
    (hB : B ≤ 8 * T₅ + 2 * T₃ + T₄) :
    A + B ≤ (24 * C_ls + 8) * (T₁ + T₂ + T₃ + T₄ + T₅) := by
  have hsub1 : 3 * T₁ + 3 * T₂ + 9 * T₃ + 4 * T₄ + 20 * T₅ ≤
      24 * (T₁ + T₂ + T₃ + T₄ + T₅) := by linarith
  have hsub2 : 8 * T₅ + 2 * T₃ + T₄ ≤ 8 * (T₁ + T₂ + T₃ + T₄ + T₅) := by linarith
  have hmul1 : C_ls * (3 * T₁ + 3 * T₂ + 9 * T₃ + 4 * T₄ + 20 * T₅) ≤
      (24 * C_ls) * (T₁ + T₂ + T₃ + T₄ + T₅) := by
    calc C_ls * (3 * T₁ + 3 * T₂ + 9 * T₃ + 4 * T₄ + 20 * T₅)
        ≤ C_ls * (24 * (T₁ + T₂ + T₃ + T₄ + T₅)) := mul_le_mul_of_nonneg_left hsub1 hCls
      _ = (24 * C_ls) * (T₁ + T₂ + T₃ + T₄ + T₅) := by ring
  linarith [show (24 * C_ls) * (T₁ + T₂ + T₃ + T₄ + T₅) + 8 * (T₁ + T₂ + T₃ + T₄ + T₅) =
    (24 * C_ls + 8) * (T₁ + T₂ + T₃ + T₄ + T₅) by ring]

/-- **General out-of-distribution generalization bound for the DNO training problem**
(`arXiv_supplement_renamed.tex`, Theorem `thm:opl-ood-app`): there exist universal constants
$c_{\mathrm{opl}} \ge 1 / \log^4(2) > 0$ and $C_{\mathrm{opl}} > 0$ such that under
`OplInDistAssump ν b_hilb lam`, `OplOODAssump μ b_hilb lam ω` with $\omega_j \ge \omega_{\min} > 1$,
and `ExtrapCondMonotone b_seq ω ε p`, there exists $C_F \ge 0$ (depending only on
$\bm{b}, \bm{\omega}, \varepsilon, p$) so that for $k \ge 1$, $\lceil k \rceil \le d_{\mathcal{X}}$,
$0 < \delta \le (4 \sqrt{k})^{-1}$, $0 < \epsilon < 1$, and
$m \ge c_{\mathrm{opl}} k (\log^4(2k) + \log(1 / \epsilon))$, there is a measurable sample event
of $\nu^{\otimes m}$-probability at least $1 - \epsilon$ on which every $(\sigma, \tau)$-approximate
empirical minimizer $\hat{N} \in \mathcal{N}$ ($\sigma \ge 1, \tau \ge 0$) satisfies the uniform
out-of-distribution $L^\infty_\mu(\mathcal{X}; \mathcal{Y})$ error bound, and $\mathcal{N}$
satisfies the width and depth bounds in $(k, \omega_{\min})$. -/
theorem opl_ood_approx.{u, v} :
    ∃ c_opl C_opl : ℝ, 1 / (Real.log 2) ^ 4 ≤ c_opl ∧ 0 < c_opl ∧ 0 < C_opl ∧
      ∀ {b_seq ω : ℕ → ℝ} {ε p : ℝ}, ExtrapCondMonotone b_seq ω ε p →
      ∃ C_F : ℝ, 0 ≤ C_F ∧
        ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
          [MeasurableSpace X] [BorelSpace X]
          {Y : Type v} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
          {ν : Measure X} {b_hilb : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ},
          OplInDistAssump ν b_hilb lam →
          ∀ {ω_min : ℝ}, 1 < ω_min → (∀ j, ω_min ≤ ω j) →
          ∀ {d_X d_Y : ℕ} (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y)
            {k δ ε_prob : ℝ}, 1 ≤ k → Nat.ceil k ≤ d_X →
            0 < δ → δ ≤ 1 / (4 * Real.sqrt k) →
            0 < ε_prob → ε_prob < 1 →
          ∀ {m : ℕ},
            c_opl * k * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob)) ≤ m →
          ∀ {F : X → Y}, F ∈ HoloOpBall b_seq ε b_hilb lam Y →
        let N_class := tanhDNOClass ω k d_X d_Y δ
        let Yhat : Submodule ℝ Y := LinearMap.range D_Y.toLinearMap
        have _ : FiniteDimensional ℝ Yhat := LinearMap.finiteDimensional_range D_Y.toLinearMap
        (∀ Φ ∈ N_class,
          Φ.dims = dnoClassArch ω k d_X d_Y ∧
          Φ.inDim = d_X ∧ Φ.outDim = d_Y ∧
          (0 < d_X → 0 < d_Y → Φ.HasPosDims) ∧
          (annWidth Φ : ℝ) ≤ 4 * k * Real.log k / Real.log ω_min ∧
          (annDepth Φ : ℝ) ≤
            (2 / Real.log 2) * max 0 (Real.log (Real.log k / Real.log ω_min))) ∧
        ∃ E_sample : Set (Fin m → X),
          MeasurableSet E_sample ∧
          1 - ε_prob ≤ (Measure.pi (fun _ : Fin m ↦ ν)).real E_sample ∧
          (Measure.pi (fun _ : Fin m ↦ ν)) E_sampleᶜ ≤ ENNReal.ofReal ε_prob ∧
          ∀ X_s ∈ E_sample, ∀ {σ τ : ℝ}, 1 ≤ σ → 0 ≤ τ →
            ∀ (E_noise : Fin m → Y) {Nhat : NeuralNetwork.ANN},
            IsApproxMinimizer
              (fun N ↦ empiricalLossSq X_s (fun i ↦ F (X_s i) + E_noise i)
                (fun u ↦ D_Y (annRealizeVec d_X d_Y N (finEncoder b_hilb lam d_X u))))
              N_class σ τ Nhat →
            ∀ (hin : Nhat.inDim = d_X) (hout : Nhat.outDim = d_Y)
              {μ : Measure X}, OplOODAssump μ b_hilb lam ω →
            bochnerNorm μ ⊤ (fun u ↦
              F u - dnoRealize (finEncoder b_hilb lam d_X) D_Y Nhat hin hout u) ≤
              C_opl * (
                (σ * C_F / Real.sqrt ε_prob) * k ^ (1 - 1 / p) +
                (σ * Real.sqrt k / Real.sqrt ε_prob) *
                  bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) +
                (σ * Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) +
                Real.sqrt k * τ +
                σ * δ * k) := by
  obtain ⟨c_sample, C_ls, hc_ge, hc_pos, hCls_pos, hhilb⟩ :=
    poly_optimized_least_squares_hilbert.{v}
  refine ⟨c_sample, 24 * C_ls + 8, hc_ge, hc_pos, by positivity,
    fun {b_seq ω ε p} hcond ↦ ?_⟩
  have hmain := hcond.toMain
  have hε_holo : 0 < ε := hmain.2.2.1
  have hω1 : ∀ j, 1 ≤ ω j := hmain.2.2.2.2.1
  obtain ⟨C_f, hCf_nn, hpoly⟩ := hhilb hcond
  refine ⟨C_f, hCf_nn, fun {X} _ _ _ _ _ {Y} _ _ _ {ν b_hilb lam} hν
      {ω_min} hω_gt1 hω_min {d_X d_Y} D_Y {k δ ε_prob} hk hd_X hδ hδ_le
      hε_pos hε_lt1 {m} hm {F} hF ↦ ?_⟩
  intro N_class Yhat _
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have harch : ∀ Φ ∈ N_class,
      Φ.dims = dnoClassArch ω k d_X d_Y ∧
      Φ.inDim = d_X ∧ Φ.outDim = d_Y ∧
      (0 < d_X → 0 < d_Y → Φ.HasPosDims) ∧
      (annWidth Φ : ℝ) ≤ 4 * k * Real.log k / Real.log ω_min ∧
      (annDepth Φ : ℝ) ≤
        (2 / Real.log 2) * max 0 (Real.log (Real.log k / Real.log ω_min)) := fun Φ hΦ ↦
    ⟨dims_of_mem_tanhDNOClass hΦ, inDim_of_mem_tanhDNOClass hΦ, outDim_of_mem_tanhDNOClass hΦ,
      fun hdx hdy ↦ hasPosDims_of_mem_tanhDNOClass hk_pos hdx hdy hΦ,
      annWidth_of_mem_tanhDNOClass_le hk hω_gt1 hω_min hΦ,
      annDepth_of_mem_tanhDNOClass_le hk hω_gt1 hω_min hΦ⟩
  refine ⟨harch, ?_⟩
  obtain ⟨f, hf, hFf⟩ := mem_holoOpBall_iff.mp hF
  have _ : IsProbabilityMeasure ν := hν.isProbability
  have hm1 : 1 ≤ m := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hL4 : (Real.log 2) ^ 4 ≤ (Real.log (2 * k)) ^ 4 :=
      pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log two_pos (by linarith)) 4
    have hlog_eps : 0 < Real.log (1 / ε_prob) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
    have hmul := mul_le_mul (mul_le_mul hc_ge hk zero_le_one hc_pos.le)
      (by linarith : (Real.log 2) ^ 4 ≤ (Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob))
      (by positivity) (by positivity)
    rw [mul_one, one_div_mul_cancel (by positivity)] at hmul
    exact_mod_cast hmul.trans hm
  have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqrt_2_le_2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
  have hδ_sqrt_k_le : δ * Real.sqrt k ≤ 1 / 4 := by
    calc δ * Real.sqrt k
        ≤ (1 / (4 * Real.sqrt k)) * Real.sqrt k :=
          mul_le_mul_of_nonneg_right hδ_le hsqrt_k_pos.le
      _ = 1 / 4 := by field_simp [hsqrt_k_pos.ne']
  obtain ⟨E_poly, hEp_meas, hEp_prob, hEp_compl, hEp_good⟩ :=
    hpoly hk hε_pos hε_lt1 hm Yhat hf
  let E_inf : X → (ℕ → ℝ) := infEncoder b_hilb lam
  let E_hat : X → (Fin d_X → ℝ) := finEncoder b_hilb lam d_X
  have hE_inf_meas : Measurable E_inf := measurable_infEncoder b_hilb lam
  have hae_cube_ν : ∀ᵐ u ∂ν, E_inf u ∈ unitCube := by
    have hiff := ae_map_iff (μ := ν) (p := (· ∈ unitCube)) hE_inf_meas.aemeasurable
      measurableSet_unitCube_local
    rw [hν.map_infEncoder] at hiff
    exact hiff.mp ae_mem_unitCube_uniformProdMeasure
  let G_cube : Set (Fin m → X) := {X_s | ∀ i : Fin m, E_inf (X_s i) ∈ unitCube}
  have hG_meas : MeasurableSet G_cube :=
    measurableSet_forall_comp_mem hE_inf_meas measurableSet_unitCube_local m
  have hG_null : (Measure.pi fun _ : Fin m ↦ ν) G_cubeᶜ = 0 :=
    measure_compl_forall_comp_mem_null hae_cube_ν m
  let E_sample : Set (Fin m → X) := (fun X_s i ↦ E_inf (X_s i)) ⁻¹' E_poly ∩ G_cube
  obtain ⟨hEs_meas, hEs_prob, hEs_compl⟩ :=
    prob_pullback_inter_full hE_inf_meas hν.map_infEncoder hEp_meas hEp_prob hEp_compl
      hG_meas hG_null
  refine ⟨E_sample, hEs_meas, hEs_prob, hEs_compl,
    fun X_s ⟨hXs_poly, hXs_cube⟩ {σ τ} hσ hτ E_noise {Nhat} hNhat hin hout {μ} hμ ↦ ?_⟩
  let x_s : Fin m → (ℕ → ℝ) := fun i ↦ E_inf (X_s i)
  obtain ⟨hα_half, hpoly_bound⟩ := hEp_good x_s hXs_poly
  set α := polyStabilityAlpha (oodWeight ω) k (Yhat : Set Y) x_s
  have hα_pos : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hα_half
  have hα_inv_le : α⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hα_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hx_trunc : ∀ i : Fin m, truncCoords d_X (x_s i) = E_hat (X_s i) := fun i ↦
    (finEncoder_eq_truncCoords_infEncoder b_hilb lam d_X (X_s i)).symm
  have hF_bd : ∀ i : Fin m, ‖F (X_s i)‖ ≤ 1 := fun i ↦
    norm_holoOp_le_one_of_infEncoder_mem_unitCube hε_holo.le hF (hXs_cube i)
  have hY_eq : ∀ i : Fin m, F (X_s i) + E_noise i = f (x_s i) + E_noise i := fun i ↦ by
    rw [hFf (X_s i)]
  have hNhat_mem : Nhat ∈ N_class := (isApproxMinimizer_iff.mp hNhat).1
  obtain ⟨S_hat, hS_hat, chat, hchat, hNhat_rep⟩ :=
    exists_coeffs_of_mem_tanhDNOClass hω1 hd_X D_Y hNhat_mem
  let Phat : (ℕ → ℝ) → Y := fun z ↦ ∑ n ∈ S_hat, tensorLegPoly n z • chat n
  have hred := poly_approx_minimizer_of_dnn_approx_minimizer hω1 hk hδ hσ hτ hd_X hm1
    E_hat D_Y hx_trunc hXs_cube (fun _ ↦ rfl) hF_bd hα_pos hNhat hS_hat hchat hNhat_rep
  have hPhat_L2 := bochnerNorm_two_poly_of_dnn_approx_minimizer_le hω1 hk hδ hδ_le hσ hτ hm1
    E_hat D_Y hx_trunc hXs_cube (fun _ ↦ rfl) hF_bd hα_half hNhat hS_hat hchat hNhat_rep
  set σ' : ℝ := σ * (1 + δ * Real.sqrt k / α)
  set E_norm : ℝ := Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2)
  have hE_norm_nn : 0 ≤ E_norm := Real.sqrt_nonneg _
  set τ' : ℝ := τ + (σ * δ * Real.sqrt k / α) * (1 + E_norm / Real.sqrt m) +
    δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat
  have happrox_raw : IsApproxMinimizer (empiricalLossSq x_s (fun i ↦ f (x_s i) + E_noise i))
      (polyCalSSubspace (oodWeight ω) k (Yhat : Set Y))
      (Real.sqrt 2 * σ') (Real.sqrt 2 * τ') Phat := by
    simpa only [funext hY_eq] using hred.2.2
  have hδk_div_α_le : δ * Real.sqrt k / α ≤ 1 / 2 := by
    rw [div_eq_mul_inv]
    calc δ * Real.sqrt k * α⁻¹ ≤ (1 / 4) * 2 :=
          mul_le_mul hδ_sqrt_k_le hα_inv_le (inv_nonneg.mpr hα_pos.le) (by norm_num)
      _ = 1 / 2 := by norm_num
  let σ_tilde : ℝ := 3 * σ
  have hσ_tilde : 1 ≤ σ_tilde := by dsimp only [σ_tilde]; linarith
  have hσ'_le : Real.sqrt 2 * σ' ≤ σ_tilde := by
    dsimp only [σ', σ_tilde]
    have h1 : 1 + δ * Real.sqrt k / α ≤ 3 / 2 := by linarith
    calc Real.sqrt 2 * (σ * (1 + δ * Real.sqrt k / α))
        ≤ 2 * (σ * (3 / 2)) :=
          mul_le_mul hsqrt_2_le_2 (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hσ))
            (by positivity) zero_le_two
      _ = 3 * σ := by ring
  let τ_tilde : ℝ := 2 * τ'
  have hτ'_nn : 0 ≤ τ' := by
    dsimp only [τ']
    have := bochnerNorm_nonneg uniformProdMeasure 2 Phat
    positivity
  have hτ'_le : Real.sqrt 2 * τ' ≤ τ_tilde := by
    dsimp only [τ_tilde]; nlinarith [hsqrt_2_le_2]
  have hτ_tilde_nn : 0 ≤ τ_tilde := mul_nonneg zero_le_two hτ'_nn
  have happrox_tilde : IsApproxMinimizer (empiricalLossSq x_s (fun i ↦ f (x_s i) + E_noise i))
      (polyCalSSubspace (oodWeight ω) k (Yhat : Set Y)) σ_tilde τ_tilde Phat := by
    rw [isApproxMinimizer_iff] at happrox_raw ⊢
    refine ⟨happrox_raw.1, fun P hP ↦ (happrox_raw.2 P hP).trans ?_⟩
    refine add_le_add
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hσ'_le 2) (empiricalLossSq_nonneg _ _ _))
      (pow_le_pow_left₀ (by positivity) hτ'_le 2)
  obtain ⟨_, hμ_supp⟩ := oplOODAssump_iff.mp hμ
  have hμ_map_supp : ∀ᵐ z ∂(μ.map E_inf), z ∈ hyperrectBox ω :=
    (ae_map_iff hE_inf_meas.aemeasurable (measurableSet_hyperrectBox ω)).mpr hμ_supp
  have hpoly_err := hpoly_bound hσ_tilde hτ_tilde_nn E_noise happrox_tilde hμ_map_supp
  have hf_cont : ContinuousOn f (hyperrectBox ω) :=
    continuousOn_hyperrectBox_of_mem_UnitHoloBall hmain hf
  have htri_dno := bochnerNorm_top_dno_error_le_poly_error hω1 hδ E_inf E_hat D_Y
    hE_inf_meas (fun u ↦ (finEncoder_eq_truncCoords_infEncoder b_hilb lam d_X u).symm)
    hμ_supp hFf hf_cont hS_hat hNhat_rep
  have hdno_eq : (fun u ↦ F u - dnoRealize E_hat D_Y Nhat hin hout u) =
      F - fun u ↦ D_Y (annRealizeVec d_X d_Y Nhat (E_hat u)) := by
    ext u
    simp only [Pi.sub_apply, dnoRealize_apply, annRealizeVec_eq_realizeAt Nhat hin hout]
  rw [hdno_eq]
  have hproj_eq : bochnerNorm uniformProdMeasure 2 (fun z ↦ f z - Yhat.starProjection (f z)) =
      bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) :=
    (bochnerNorm_two_holoOp_sub_proj_eq hν hε_holo hf hFf Yhat.starProjection).symm
  have hPhat_L2' : bochnerNorm uniformProdMeasure 2 Phat ≤
      8 * σ + (8 * σ / Real.sqrt m) * E_norm + 4 * τ := by
    have h1 : 1 + σ ≤ 2 * σ := by linarith
    have h2 : (1 + σ) / Real.sqrt m * E_norm ≤ (2 * σ / Real.sqrt m) * E_norm := by
      rw [show 2 * σ / Real.sqrt m = (2 * σ) / Real.sqrt m by rfl]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg m))
        hE_norm_nn
    calc bochnerNorm uniformProdMeasure 2 Phat
        ≤ 4 * ((1 + σ) * 1 + (1 + σ) / Real.sqrt m * E_norm + τ) := hPhat_L2
      _ ≤ 4 * (2 * σ * 1 + (2 * σ / Real.sqrt m) * E_norm + τ) := by
          gcongr
      _ = 8 * σ + (8 * σ / Real.sqrt m) * E_norm + 4 * τ := by ring
  have hsqrt_k_le_k : Real.sqrt k ≤ k := by
    nlinarith [Real.sq_sqrt hk_pos.le, Real.sqrt_le_sqrt hk, Real.sqrt_one]
  have hδk_Phat_le : δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat ≤
      8 * σ * δ * Real.sqrt k + (2 * σ / Real.sqrt m) * E_norm + τ := by
    calc δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat
        ≤ δ * Real.sqrt k * (8 * σ + (8 * σ / Real.sqrt m) * E_norm + 4 * τ) :=
          mul_le_mul_of_nonneg_left hPhat_L2' (mul_nonneg hδ.le hsqrt_k_pos.le)
      _ = 8 * σ * δ * Real.sqrt k + (δ * Real.sqrt k) * ((8 * σ / Real.sqrt m) * E_norm) +
            (δ * Real.sqrt k) * (4 * τ) := by ring
      _ ≤ 8 * σ * δ * Real.sqrt k + (1 / 4) * ((8 * σ / Real.sqrt m) * E_norm) +
            (1 / 4) * (4 * τ) := by
          refine add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ_sqrt_k_le (by positivity)))
            (mul_le_mul_of_nonneg_right hδ_sqrt_k_le (by positivity))
      _ = 8 * σ * δ * Real.sqrt k + (2 * σ / Real.sqrt m) * E_norm + τ := by ring
  have hk_τ_tilde_le : Real.sqrt k * τ_tilde ≤
      4 * (Real.sqrt k * τ) + 20 * (σ * δ * k) +
        6 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) := by
    have hmid1 : (σ * δ * Real.sqrt k / α) * (1 + E_norm / Real.sqrt m) ≤
        2 * σ * δ * Real.sqrt k + (σ / (2 * Real.sqrt m)) * E_norm := by
      have ha1 : σ * δ * Real.sqrt k / α ≤ 2 * σ * δ * Real.sqrt k := by
        rw [div_eq_mul_inv]
        calc σ * δ * Real.sqrt k * α⁻¹ ≤ σ * δ * Real.sqrt k * 2 :=
              mul_le_mul_of_nonneg_left hα_inv_le (by positivity)
          _ = 2 * σ * δ * Real.sqrt k := by ring
      have ha2 : σ * δ * Real.sqrt k / α ≤ σ / 2 := by
        rw [show σ * δ * Real.sqrt k / α = σ * (δ * Real.sqrt k / α) by ring]
        calc σ * (δ * Real.sqrt k / α) ≤ σ * (1 / 2) :=
              mul_le_mul_of_nonneg_left hδk_div_α_le (zero_le_one.trans hσ)
          _ = σ / 2 := by ring
      calc (σ * δ * Real.sqrt k / α) * (1 + E_norm / Real.sqrt m)
          = (σ * δ * Real.sqrt k / α) + (σ * δ * Real.sqrt k / α) * (E_norm / Real.sqrt m) := by
            ring
        _ ≤ 2 * σ * δ * Real.sqrt k + (σ / 2) * (E_norm / Real.sqrt m) :=
            add_le_add ha1 (mul_le_mul_of_nonneg_right ha2 (by positivity))
        _ = 2 * σ * δ * Real.sqrt k + (σ / (2 * Real.sqrt m)) * E_norm := by ring
    have hτ'_bound : τ' ≤ 2 * τ + 10 * σ * δ * Real.sqrt k +
        (5 * σ / (2 * Real.sqrt m)) * E_norm := by
      calc τ'
          = τ + (σ * δ * Real.sqrt k / α) * (1 + E_norm / Real.sqrt m) +
              δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat := rfl
        _ ≤ τ + (2 * σ * δ * Real.sqrt k + (σ / (2 * Real.sqrt m)) * E_norm) +
              (8 * σ * δ * Real.sqrt k + (2 * σ / Real.sqrt m) * E_norm + τ) :=
            add_le_add (add_le_add le_rfl hmid1) hδk_Phat_le
        _ = 2 * τ + 10 * σ * δ * Real.sqrt k + (5 * σ / (2 * Real.sqrt m)) * E_norm := by ring
    have hsq_k : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
    have h1 : Real.sqrt k * τ_tilde ≤
        4 * (Real.sqrt k * τ) + 20 * (σ * δ * k) +
          5 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) := by
      calc Real.sqrt k * τ_tilde
          = Real.sqrt k * 2 * τ' := by dsimp only [τ_tilde]; ring
        _ ≤ Real.sqrt k * 2 *
              (2 * τ + 10 * σ * δ * Real.sqrt k + (5 * σ / (2 * Real.sqrt m)) * E_norm) :=
            mul_le_mul_of_nonneg_left hτ'_bound (mul_nonneg hsqrt_k_pos.le zero_le_two)
        _ = 4 * (Real.sqrt k * τ) + 20 * σ * δ * (Real.sqrt k * Real.sqrt k) +
              5 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) := by ring
        _ = 4 * (Real.sqrt k * τ) + 20 * (σ * δ * k) +
              5 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) := by rw [hsq_k]; ring
    have he_nn : 0 ≤ (σ * Real.sqrt k / Real.sqrt m) * E_norm := by positivity
    linarith
  have hextra_dno : δ * Real.sqrt k * bochnerNorm uniformProdMeasure 2 Phat ≤
      8 * (σ * δ * k) + 2 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) + Real.sqrt k * τ := by
    have hk1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr hk
    have h1 : 8 * σ * δ * Real.sqrt k ≤ 8 * (σ * δ * k) := by
      calc 8 * σ * δ * Real.sqrt k ≤ 8 * σ * δ * k :=
            mul_le_mul_of_nonneg_left hsqrt_k_le_k (by positivity)
        _ = 8 * (σ * δ * k) := by ring
    have h2 : (2 * σ / Real.sqrt m) * E_norm ≤
        2 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) := by
      have hdiv : 2 * σ / Real.sqrt m ≤ (2 * σ * Real.sqrt k) / Real.sqrt m :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hk1)
          (Real.sqrt_nonneg m)
      calc (2 * σ / Real.sqrt m) * E_norm
          ≤ ((2 * σ * Real.sqrt k) / Real.sqrt m) * E_norm :=
            mul_le_mul_of_nonneg_right hdiv hE_norm_nn
        _ = 2 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) := by ring
    have h3 : τ ≤ Real.sqrt k * τ := le_mul_of_one_le_left hτ hk1
    linarith [hδk_Phat_le]
  set T₁ := (σ * C_f / Real.sqrt ε_prob) * k ^ (1 - 1 / p)
  set T₂ := (σ * Real.sqrt k / Real.sqrt ε_prob) *
    bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u))
  set T₃ := (σ * Real.sqrt k / Real.sqrt m) * E_norm
  set T₄ := Real.sqrt k * τ
  set T₅ := σ * δ * k
  have hT₁_nn : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  have hT₂_nn : 0 ≤ T₂ := by
    dsimp only [T₂]; exact mul_nonneg (by positivity) (bochnerNorm_nonneg _ _ _)
  have hT₃_nn : 0 ≤ T₃ := by dsimp only [T₃]; positivity
  have hT₄_nn : 0 ≤ T₄ := by dsimp only [T₄]; positivity
  have hT₅_nn : 0 ≤ T₅ := by dsimp only [T₅]; positivity
  have hpoly_sum_le :
      (σ_tilde * C_f / Real.sqrt ε_prob) * k ^ (1 - 1 / p) +
        (σ_tilde * Real.sqrt k / Real.sqrt ε_prob) *
          bochnerNorm uniformProdMeasure 2 (fun z ↦ f z - Yhat.starProjection (f z)) +
        (σ_tilde * Real.sqrt k / Real.sqrt m) * E_norm +
        Real.sqrt k * τ_tilde ≤
      3 * T₁ + 3 * T₂ + 9 * T₃ + 4 * T₄ + 20 * T₅ := by
    rw [hproj_eq]
    dsimp only [σ_tilde, T₁, T₂, T₃, T₄, T₅]
    have hrew1 : 3 * σ * C_f / Real.sqrt ε_prob * k ^ (1 - 1 / p) =
        3 * ((σ * C_f / Real.sqrt ε_prob) * k ^ (1 - 1 / p)) := by ring
    have hrew2 : 3 * σ * Real.sqrt k / Real.sqrt ε_prob *
        bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) =
        3 * ((σ * Real.sqrt k / Real.sqrt ε_prob) *
          bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u))) := by ring
    have hrew3 : 3 * σ * Real.sqrt k / Real.sqrt m * E_norm =
        3 * ((σ * Real.sqrt k / Real.sqrt m) * E_norm) := by ring
    linarith [hk_τ_tilde_le]
  have hpoly_err' : bochnerNorm (μ.map E_inf) ⊤ (f - Phat) ≤
      C_ls * (3 * T₁ + 3 * T₂ + 9 * T₃ + 4 * T₄ + 20 * T₅) :=
    hpoly_err.trans (mul_le_mul_of_nonneg_left hpoly_sum_le hCls_pos.le)
  exact htri_dno.trans
    (dno_error_combine_bound hCls_pos.le hT₁_nn hT₂_nn hT₃_nn hT₄_nn hT₅_nn
      hpoly_err' hextra_dno)

end GeneralDNOApproximation

/-! ### 3. Main Operator Learning Extrapolation Theorem (`thm:operator-learning-extrap`) -/

section OperatorLearningExtrapolation

/-- **Unknown-anisotropy out-of-distribution generalization for operator learning**
(`arXiv_main_renamed.tex`, Theorem `thm:operator-learning-extrap`): there exist universal constants
$C_{\mathrm{thm}} > 0$ and $c_{\mathrm{dim}} > 0$, a sample threshold $\bar{m}(\epsilon) \ge 2$
depending only on $\epsilon$, and a regularity constant
$C_{\mathrm{const}}(\bm{b}, \bm{\omega}, \varepsilon, p) \ge 0$ depending only on
$(\bm{b}, \bm{\omega}, \varepsilon, p)$ (independent of $m, \epsilon, d_{\mathcal{X}},
d_{\mathcal{Y}}, \mathcal{X}, \mathcal{Y}, \nu, D_{\mathcal{Y}}, F, \mu, \bm{E}$) such that for
all $0 < \epsilon < 1$, $m \ge \bar{m}(\epsilon)$,
$\bm{\omega}$ with $\omega_j \ge \omega_{\min} > 1$, $d_{\mathcal{X}} \ge c_{\mathrm{dim}} m /
L(m, \epsilon)$, and $d_{\mathcal{Y}} \in \mathbb{N}$, there exists a fixed-architecture `tanh`
DNN model class $\mathcal{N}$ (depending only on $m, \bm{\omega}, \epsilon, d_{\mathcal{X}},
d_{\mathcal{Y}}$) of width $O(m / \log \omega_{\min})$ and depth
$O(\log(\log m / \log \omega_{\min}))$ admitting exact empirical minimizers so that for any
Hilbert spaces $\mathcal{X}, \mathcal{Y}$ satisfying `OplInDistAssump`, linear decoder
$D_{\mathcal{Y}}$, and $F \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{X}, \mathcal{Y})$ under
`ExtrapCondMonotone`, every exact minimizer $\hat{N} \in \mathcal{N}$ satisfies the algebraic
out-of-distribution $L^\infty_\mu(\mathcal{X}; \mathcal{Y})$ bound up to $2^{-m}$ with probability
at least $1 - \epsilon$ uniformly across all test measures $\mu$ satisfying `OplOODAssump`. -/
theorem operator_learning_extrap.{u, v} :
    ∃ (C_thm c_dim : ℝ) (mBar : ℝ → ℕ) (C_const : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ),
      0 < C_thm ∧ 0 < c_dim ∧ (∀ ε_prob, 2 ≤ mBar ε_prob) ∧
      (∀ b_seq ω ε p, 0 ≤ C_const b_seq ω ε p) ∧
      ∀ {ε_prob : ℝ}, 0 < ε_prob → ε_prob < 1 →
      ∀ {m : ℕ}, mBar ε_prob ≤ m →
      ∀ {ω : ℕ → ℝ} {ω_min : ℝ}, 1 < ω_min → (∀ j, ω_min ≤ ω j) →
      ∀ {d_X : ℕ} (d_Y : ℕ), c_dim * (m : ℝ) / polyLogFactor m ε_prob ≤ d_X →
      ∃ (N_class : Set NeuralNetwork.ANN) (arch : List ℕ),
        (∀ Φ ∈ N_class,
          Φ.dims = arch ∧ Φ.inDim = d_X ∧ Φ.outDim = d_Y ∧
          (0 < d_X → 0 < d_Y → Φ.HasPosDims) ∧
          (annWidth Φ : ℝ) ≤ (4 / (Real.log 2) ^ 3) * m / Real.log ω_min ∧
          (annDepth Φ : ℝ) ≤
            (2 / Real.log 2) * max 0 (Real.log (Real.log m / Real.log ω_min))) ∧
        (∀ {X : Type u} {Y : Type v} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
          (E_hat : X → (Fin d_X → ℝ)) (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y)
          (X_s : Fin m → X) (Y_l : Fin m → Y),
          ∃ Nhat : NeuralNetwork.ANN,
            IsExactMinimizer
              (fun N ↦ empiricalLossSq X_s Y_l
                (fun u ↦ D_Y (annRealizeVec d_X d_Y N (E_hat u))))
              N_class Nhat) ∧
        ∀ {b_seq : ℕ → ℝ} {ε p : ℝ}, ExtrapCondMonotone b_seq ω ε p →
          ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
            [MeasurableSpace X] [BorelSpace X]
            {Y : Type v} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
            {ν : Measure X} {b_hilb : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ},
            OplInDistAssump ν b_hilb lam →
            ∀ (D_Y : (Fin d_Y → ℝ) →L[ℝ] Y)
              {F : X → Y}, F ∈ HoloOpBall b_seq ε b_hilb lam Y →
          let Yhat : Submodule ℝ Y := LinearMap.range D_Y.toLinearMap
          have _ : FiniteDimensional ℝ Yhat := LinearMap.finiteDimensional_range D_Y.toLinearMap
          ∃ E_sample : Set (Fin m → X),
            MeasurableSet E_sample ∧
            1 - ε_prob ≤ (Measure.pi (fun _ : Fin m ↦ ν)).real E_sample ∧
            (Measure.pi (fun _ : Fin m ↦ ν)) E_sampleᶜ ≤ ENNReal.ofReal ε_prob ∧
            ∀ X_s ∈ E_sample, ∀ (E_noise : Fin m → Y)
              {Nhat : NeuralNetwork.ANN},
              IsExactMinimizer
                (fun N ↦ empiricalLossSq X_s (fun i ↦ F (X_s i) + E_noise i)
                  (fun u ↦ D_Y (annRealizeVec d_X d_Y N (finEncoder b_hilb lam d_X u))))
                N_class Nhat →
              ∀ (hin : Nhat.inDim = d_X) (hout : Nhat.outDim = d_Y)
                {μ : Measure X}, OplOODAssump μ b_hilb lam ω →
              bochnerNorm μ ⊤ (fun u ↦
                F u - dnoRealize (finEncoder b_hilb lam d_X) D_Y Nhat hin hout u) ≤
                C_thm * (
                  (C_const b_seq ω ε p / Real.sqrt ε_prob) *
                    (m / polyLogFactor m ε_prob) ^ (1 - 1 / p) +
                  Real.sqrt (m / (ε_prob * polyLogFactor m ε_prob)) *
                    bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) +
                  Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) /
                    Real.sqrt (polyLogFactor m ε_prob) +
                  (2 : ℝ) ^ (-(m : ℤ))) := by
  classical
  obtain ⟨c_opl, C_opl, hc_ge, hc_pos, hCopl_pos, hopl⟩ := opl_ood_approx.{u, v}
  let c_k : ℝ := max 2 (16 * c_opl)
  have hck_ge2 : 2 ≤ c_k := le_max_left _ _
  have hck_pos : 0 < c_k := zero_lt_two.trans_le hck_ge2
  have hck_16 : 16 * c_opl ≤ c_k := le_max_right _ _
  have hck_log2 : 1 / (Real.log 2) ^ 4 ≤ c_k :=
    hc_ge.trans ((by linarith : c_opl ≤ 16 * c_opl).trans hck_16)
  let mBar : ℝ → ℕ := fun ε_prob ↦
    max 2 (Nat.ceil ((c_k * (4096 + max (Real.log (1 / ε_prob)) 0)) ^ 2))
  let C_const : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ := fun b_seq ω ε p ↦
    if h : ExtrapCondMonotone b_seq ω ε p then
      (hopl h).choose * c_k ^ (1 / p - 1)
    else 0
  have hC_const_nn : ∀ b_seq ω ε p, 0 ≤ C_const b_seq ω ε p := fun b_seq ω ε p ↦ by
    dsimp only [C_const]
    split_ifs with h
    · exact mul_nonneg (hopl h).choose_spec.1 (Real.rpow_nonneg hck_pos.le _)
    · exact le_rfl
  refine ⟨C_opl, 1, mBar, C_const, hCopl_pos, zero_lt_one, fun _ ↦ le_max_left _ _, hC_const_nn,
    fun {ε_prob} hε_pos hε_lt1 {m} hm {ω ω_min} hω_gt1 hω_min {d_X} d_Y hd_X_raw ↦ ?_⟩
  have hω1 : ∀ j, 1 ≤ ω j := fun j ↦ hω_gt1.le.trans (hω_min j)
  have hm_ge2_nat : 2 ≤ m := (le_max_left _ _).trans hm
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2_nat
  have hm_ge1 : (1 : ℝ) ≤ m := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  set L : ℝ := polyLogFactor m ε_prob
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_eps_pos : 0 < Real.log (1 / ε_prob) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
  have hL_ge_log2 : (Real.log 2) ^ 4 ≤ L := by
    have h4 := pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log two_pos hm_ge2) 4
    dsimp only [L]; rw [polyLogFactor_apply]; linarith
  have hL_pos : 0 < L := (by positivity : 0 < (Real.log 2) ^ 4).trans_le hL_ge_log2
  let k : ℝ := (m : ℝ) / (c_k * L)
  have hk_ge1 : 1 ≤ k := by
    have hm_ceil : Nat.ceil ((c_k * (4096 + max (Real.log (1 / ε_prob)) 0)) ^ 2) ≤ m :=
      (le_max_right _ _).trans hm
    rw [max_eq_left hlog_eps_pos.le] at hm_ceil
    have hconst_le_sqrt : c_k * (4096 + Real.log (1 / ε_prob)) ≤ Real.sqrt m :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)))
    have hL_le : L ≤ (4096 + Real.log (1 / ε_prob)) * Real.sqrt m := by
      have h4 := log_pow_four_le_4096_mul_sqrt_local hm_ge1
      have he := le_mul_of_one_le_right hlog_eps_pos.le (Real.one_le_sqrt.mpr hm_ge1)
      dsimp only [L]; rw [polyLogFactor_apply]; linarith
    have hckL_le : c_k * L ≤ m :=
      (by nlinarith [mul_le_mul_of_nonneg_left hL_le hck_pos.le] :
        c_k * L ≤ (c_k * (4096 + Real.log (1 / ε_prob))) * Real.sqrt m).trans
        ((mul_le_mul_of_nonneg_right hconst_le_sqrt (Real.sqrt_nonneg m)).trans_eq
          (Real.mul_self_sqrt hm_pos.le))
    exact (one_le_div (mul_pos hck_pos hL_pos)).mpr hckL_le
  have hk_pos : 0 < k := zero_lt_one.trans_le hk_ge1
  have h2k_le_mL : 2 * k ≤ (m : ℝ) / L := by
    rw [show 2 * k = (2 / c_k) * ((m : ℝ) / L) by dsimp only [k]; ring]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hck_pos).mpr hck_ge2) (by positivity)).trans_eq
      (one_mul _)
  have hk_le_mL : k ≤ (m : ℝ) / L := by linarith
  have hk_le_m : k ≤ m := by
    have h1 := mul_le_mul hck_log2 hL_ge_log2 (by positivity) hck_pos.le
    rw [one_div_mul_cancel (by positivity)] at h1
    exact div_le_self hm_pos.le h1
  have hd_X_ceil : Nat.ceil k ≤ d_X := by
    have hceil_lt : (Nat.ceil k : ℝ) < k + 1 := Nat.ceil_lt_add_one hk_pos.le
    have hceil_le : (Nat.ceil k : ℝ) ≤ d_X := by
      have hd_X' : (m : ℝ) / L ≤ d_X := by simpa only [one_mul] using hd_X_raw
      linarith
    exact_mod_cast hceil_le
  have hm_sample : c_opl * k * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob)) ≤ m := by
    have hlog_2k : Real.log (2 * k) ≤ 2 * Real.log m :=
      (Real.log_le_log (by linarith) (by nlinarith : 2 * k ≤ (m : ℝ) ^ 2)).trans_eq
        (by rw [Real.log_pow]; ring)
    have hpow4_2k := (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_2k 4).trans_eq
      (by ring : (2 * Real.log m) ^ 4 = 16 * (Real.log m) ^ 4)
    have hlog_16 : (Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob) ≤ 16 * L := by
      dsimp only [L]; rw [polyLogFactor_apply]; linarith
    exact (mul_le_mul_of_nonneg_left hlog_16 (by positivity)).trans
      ((by dsimp only [k]; field_simp [hck_pos.ne', hL_pos.ne'] :
        c_opl * k * (16 * L) = ((16 * c_opl) / c_k) * m).le.trans
        ((mul_le_mul_of_nonneg_right ((div_le_one hck_pos).mpr hck_16) hm_pos.le).trans_eq
          (one_mul _)))
  let δ : ℝ := min (1 / (4 * Real.sqrt k)) ((2 : ℝ) ^ (-(m : ℤ)) / k)
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by positivity) hk_pos)
  have hδ_le_quarter : δ ≤ 1 / (4 * Real.sqrt k) := min_le_left _ _
  have hδk_le_two_pow : δ * k ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    calc δ * k ≤ ((2 : ℝ) ^ (-(m : ℤ)) / k) * k :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hk_pos.le
      _ = (2 : ℝ) ^ (-(m : ℤ)) := div_mul_cancel₀ _ hk_pos.ne'
  let N_class : Set NeuralNetwork.ANN := tanhDNOClass ω k d_X d_Y δ
  let arch : List ℕ := dnoClassArch ω k d_X d_Y
  have hclass_bounds : ∀ Φ ∈ N_class,
      Φ.dims = arch ∧ Φ.inDim = d_X ∧ Φ.outDim = d_Y ∧
      (0 < d_X → 0 < d_Y → Φ.HasPosDims) ∧
      (annWidth Φ : ℝ) ≤ (4 / (Real.log 2) ^ 3) * m / Real.log ω_min ∧
      (annDepth Φ : ℝ) ≤
        (2 / Real.log 2) * max 0 (Real.log (Real.log m / Real.log ω_min)) := by
    intro Φ hΦ
    refine ⟨dims_of_mem_tanhDNOClass hΦ, inDim_of_mem_tanhDNOClass hΦ,
      outDim_of_mem_tanhDNOClass hΦ,
      fun hdx hdy ↦ hasPosDims_of_mem_tanhDNOClass hk_pos hdx hdy hΦ,
      annWidth_of_mem_tanhDNOClass_le_sample hm_ge2_nat hε_pos hε_lt1 hk_ge1 hk_le_m hk_le_mL
        hω_gt1 hω_min hΦ, ?_⟩
    have hdepth_k := annDepth_of_mem_tanhDNOClass_le hk_ge1 hω_gt1 hω_min hΦ
    rcases lt_or_eq_of_le hk_ge1 with hk_gt1 | hk_eq1
    · have hlogk_pos : 0 < Real.log k := Real.log_pos hk_gt1
      have hlog_ω_pos : 0 < Real.log ω_min := Real.log_pos hω_gt1
      have hlogk_le : Real.log k ≤ Real.log m := Real.log_le_log hk_pos hk_le_m
      have hdiv_le : Real.log k / Real.log ω_min ≤ Real.log m / Real.log ω_min :=
        div_le_div_of_nonneg_right hlogk_le hlog_ω_pos.le
      have hlog_div_le :
          Real.log (Real.log k / Real.log ω_min) ≤ Real.log (Real.log m / Real.log ω_min) :=
        Real.log_le_log (div_pos hlogk_pos hlog_ω_pos) hdiv_le
      exact hdepth_k.trans (mul_le_mul_of_nonneg_left (max_le_max_left 0 hlog_div_le)
        (by positivity))
    · rw [← hk_eq1, Real.log_one, zero_div, Real.log_zero, max_self, mul_zero] at hdepth_k
      exact hdepth_k.trans (mul_nonneg (by positivity) (le_max_left 0 _))
  refine ⟨N_class, arch, hclass_bounds,
    fun E_hat D_Y X_s Y_l ↦ exists_isExactMinimizer_tanhDNOClass hω1 hk_pos.le hd_X_ceil δ
      E_hat D_Y X_s Y_l,
    fun {b_seq ε p} hcond {X} _ _ _ _ _ {Y} _ _ _ {ν b_hilb lam} hν D_Y {F} hF ↦ ?_⟩
  set C_F₀ : ℝ := (hopl hcond).choose
  have hCF_eq : C_const b_seq ω ε p = C_F₀ * c_k ^ (1 / p - 1) := by
    simp only [C_const, hcond, ↓reduceDIte, C_F₀]
  intro Yhat _
  obtain ⟨_, E_sample, hEs_meas, hEs_prob, hEs_compl, hEs_good⟩ :=
    (hopl hcond).choose_spec.2 hν hω_gt1 hω_min D_Y hk_ge1 hd_X_ceil hδ_pos hδ_le_quarter
      hε_pos hε_lt1 hm_sample hF
  refine ⟨E_sample, hEs_meas, hEs_prob, hEs_compl,
    fun X_s hXs E_noise {Nhat} hNhat hin hout {μ} hμ ↦ ?_⟩
  have hres := hEs_good X_s hXs le_rfl le_rfl E_noise hNhat.toApprox hin hout hμ
  have hk_pow_eq : C_F₀ * k ^ (1 - 1 / p) =
      C_const b_seq ω ε p * ((m : ℝ) / L) ^ (1 - 1 / p) := by
    rw [show k = ((m : ℝ) / L) * c_k⁻¹ by dsimp only [k]; ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hck_pos.le),
      Real.inv_rpow hck_pos.le, ← Real.rpow_neg hck_pos.le,
      show -(1 - 1 / p) = 1 / p - 1 by ring, hCF_eq]
    ring
  have hproj_term_le :
      (Real.sqrt k / Real.sqrt ε_prob) *
        bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) ≤
      Real.sqrt (m / (ε_prob * L)) *
        bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) := by
    refine mul_le_mul_of_nonneg_right ?_ (bochnerNorm_nonneg _ _ _)
    rw [← Real.sqrt_div hk_pos.le]
    refine Real.sqrt_le_sqrt ?_
    calc k / ε_prob ≤ ((m : ℝ) / L) / ε_prob := div_le_div_of_nonneg_right hk_le_mL hε_pos.le
      _ = (m : ℝ) / (ε_prob * L) := by rw [div_div, mul_comm L ε_prob]
  have hnoise_term_le :
      (Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt L := by
    have hkm_le : k / m ≤ 1 / L := (div_le_iff₀ hm_pos).mpr (hk_le_mL.trans_eq (by ring))
    have hsqrt_km : Real.sqrt k / Real.sqrt m ≤ 1 / Real.sqrt L := by
      rw [← Real.sqrt_div hk_pos.le]
      exact (Real.sqrt_le_sqrt hkm_le).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
    exact (mul_le_mul_of_nonneg_right hsqrt_km (Real.sqrt_nonneg _)).trans_eq
      (one_div_mul_eq_div _ _)
  have hinner_le :
      (1 * C_F₀ / Real.sqrt ε_prob) * k ^ (1 - 1 / p) +
        (1 * Real.sqrt k / Real.sqrt ε_prob) *
          bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) +
        (1 * Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) +
        Real.sqrt k * 0 + 1 * δ * k ≤
      (C_const b_seq ω ε p / Real.sqrt ε_prob) * (m / L) ^ (1 - 1 / p) +
        Real.sqrt (m / (ε_prob * L)) *
          bochnerNorm ν 2 (fun u ↦ F u - Yhat.starProjection (F u)) +
        Real.sqrt (∑ i : Fin m, ‖E_noise i‖ ^ 2) / Real.sqrt L +
        (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [mul_zero, add_zero, one_mul, one_mul, one_mul,
      show (C_F₀ / Real.sqrt ε_prob) * k ^ (1 - 1 / p) =
        (C_F₀ * k ^ (1 - 1 / p)) / Real.sqrt ε_prob by ring, hk_pow_eq,
      show (C_const b_seq ω ε p * ((m : ℝ) / L) ^ (1 - 1 / p)) / Real.sqrt ε_prob =
        (C_const b_seq ω ε p / Real.sqrt ε_prob) * ((m : ℝ) / L) ^ (1 - 1 / p) by ring]
    linarith [hproj_term_le, hnoise_term_le, hδk_le_two_pow]
  exact hres.trans (mul_le_mul_of_nonneg_left hinner_le hCopl_pos.le)

end OperatorLearningExtrapolation

/-! ### 4. Deep Learning Function Extrapolation (`thm:deep-learning-extrap`) -/

section DeepLearningExtrapolation

/-- **Unknown-anisotropy out-of-distribution generalization for deep learning**
(`arXiv_main_renamed.tex`, Theorem `thm:deep-learning-extrap`): deduced from
`operator_learning_extrap` via the Karhunen–Loève pushforward on $\mathcal{X} = \ell^2(\mathbb{N})$
and $\mathcal{Y} = \mathbb{R}$. There exist universal constants $C_{\mathrm{thm}} > 0$ and
$c_{\mathrm{in}} > 0$, a sample threshold $\bar{m}(\epsilon) \ge 2$ depending only on $\epsilon$,
and a regularity constant $C_{\mathrm{const}}(\bm{b}, \bm{\omega}, \varepsilon, p) \ge 0$ depending
only on $(\bm{b}, \bm{\omega}, \varepsilon, p)$ (independent of $m, \epsilon, f, \mu, \bm{e}$)
such that for all $0 < \epsilon < 1$, $m \ge \bar{m}(\epsilon)$, and $\bm{\omega}$ with
$\omega_j \ge \omega_{\min} > 1$, there exist an input dimension $n_0 \le c_{\mathrm{in}} m /
L(m, \epsilon)$ and a fixed-architecture `tanh` DNN model class $\mathcal{N}$ (depending only on
$m, \bm{\omega}, \epsilon$) of output dimension $1$, width $O(m / \log \omega_{\min})$, and depth
$O(\log(\log m / \log \omega_{\min}))$ admitting exact empirical minimizers such that for every
$f \in \mathcal{H}(\bm{b}, \varepsilon; \mathbb{R})$ under `ExtrapCondMonotone`, every exact
minimizer $\hat{N} \in \mathcal{N}$ satisfies the algebraic out-of-distribution $L^\infty_\mu$
error bound up to $2^{-m}$ with probability at least $1 - \epsilon$ across all measures $\mu$
supported a.e. in $D_{\bm{\omega}}$. -/
theorem deep_learning_extrap :
    ∃ (C_thm c_in : ℝ) (mBar : ℝ → ℕ) (C_const : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ),
      0 < C_thm ∧ 0 < c_in ∧ (∀ ε_prob, 2 ≤ mBar ε_prob) ∧
      (∀ b ω ε p, 0 ≤ C_const b ω ε p) ∧
      ∀ {ε_prob : ℝ}, 0 < ε_prob → ε_prob < 1 →
      ∀ {m : ℕ}, mBar ε_prob ≤ m →
      ∀ {ω : ℕ → ℝ} {ω_min : ℝ}, 1 < ω_min → (∀ j, ω_min ≤ ω j) →
      ∃ (n_0 : ℕ) (N_class : Set NeuralNetwork.ANN) (arch : List ℕ),
        0 < n_0 ∧ (n_0 : ℝ) ≤ c_in * (m : ℝ) / polyLogFactor m ε_prob ∧
        (∀ Φ ∈ N_class,
          Φ.dims = arch ∧ Φ.inDim = n_0 ∧ Φ.outDim = 1 ∧ Φ.HasPosDims ∧
          (annWidth Φ : ℝ) ≤ (4 / (Real.log 2) ^ 3) * m / Real.log ω_min ∧
          (annDepth Φ : ℝ) ≤
            (2 / Real.log 2) * max 0 (Real.log (Real.log m / Real.log ω_min))) ∧
        (∀ (x : Fin m → (ℕ → ℝ)) (y : Fin m → ℝ),
          ∃ Nhat : NeuralNetwork.ANN,
            IsExactMinimizer
              (fun N ↦ empiricalLossSq x y
                (fun z ↦ annRealizeVec n_0 1 N (truncCoords n_0 z) 0))
              N_class Nhat) ∧
        ∀ {b : ℕ → ℝ} {ε p : ℝ}, ExtrapCondMonotone b ω ε p →
          ∀ {f : (ℕ → ℝ) → ℝ}, f ∈ UnitHoloBall b ε ℝ →
          ∃ E : Set (Fin m → (ℕ → ℝ)),
            MeasurableSet E ∧
            1 - ε_prob ≤ (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)).real E ∧
            (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)) Eᶜ ≤ ENNReal.ofReal ε_prob ∧
            ∀ x ∈ E, ∀ (e : Fin m → ℝ) {Nhat : NeuralNetwork.ANN},
              IsExactMinimizer
                (fun N ↦ empiricalLossSq x (fun i ↦ f (x i) + e i)
                  (fun z ↦ annRealizeVec n_0 1 N (truncCoords n_0 z) 0))
                N_class Nhat →
              ∀ (hin : Nhat.inDim = n_0) (hout : Nhat.outDim = 1)
                {μ : Measure (ℕ → ℝ)}, (∀ᵐ z ∂μ, z ∈ hyperrectBox ω) →
              bochnerNorm μ ⊤ (f - annRealizeScalar Nhat hin hout) ≤ C_thm * (
                (C_const b ω ε p / Real.sqrt ε_prob) *
                  (m / polyLogFactor m ε_prob) ^ (1 - 1 / p) +
                Real.sqrt (∑ i : Fin m, (e i) ^ 2) / Real.sqrt (polyLogFactor m ε_prob) +
                (2 : ℝ) ^ (-(m : ℤ))) := by
  obtain ⟨C_thm, c_dim, mBar₀, C_const, hC_pos, hcd_pos, hmBar₀_ge2, hC_const_nn, hopl⟩ :=
    operator_learning_extrap.{0, 0}
  let c_in : ℝ := 2 * c_dim
  have hcin_pos : 0 < c_in := mul_pos two_pos hcd_pos
  let mBar : ℝ → ℕ := fun ε_prob ↦
    max (mBar₀ ε_prob)
      (Nat.ceil (((1 / c_dim) * (4096 + max (Real.log (1 / ε_prob)) 0)) ^ 2))
  refine ⟨C_thm, c_in, mBar, C_const, hC_pos, hcin_pos,
    fun ε_prob ↦ (hmBar₀_ge2 ε_prob).trans (le_max_left _ _), hC_const_nn,
    fun {ε_prob} hε_pos hε_lt1 {m} hm {ω ω_min} hω_gt1 hω_min ↦ ?_⟩
  have hm₀ : mBar₀ ε_prob ≤ m := (le_max_left _ _).trans hm
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (hmBar₀_ge2 ε_prob).trans hm₀
  have hm_ge1 : (1 : ℝ) ≤ m := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hω1 : ∀ j, 1 ≤ ω j := fun j ↦ hω_gt1.le.trans (hω_min j)
  set L : ℝ := polyLogFactor m ε_prob
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_eps_pos : 0 < Real.log (1 / ε_prob) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
  have hL_pos : 0 < L := by
    have h4 := pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log two_pos hm_ge2) 4
    dsimp only [L]; rw [polyLogFactor_apply]; linarith [(by positivity : 0 < (Real.log 2) ^ 4)]
  have hcd_m_div_L_ge1 : 1 ≤ c_dim * (m : ℝ) / L := by
    have hm_ceil : Nat.ceil (((1 / c_dim) * (4096 + max (Real.log (1 / ε_prob)) 0)) ^ 2) ≤ m :=
      (le_max_right _ _).trans hm
    rw [max_eq_left hlog_eps_pos.le] at hm_ceil
    have hconst_le_sqrt : (1 / c_dim) * (4096 + Real.log (1 / ε_prob)) ≤ Real.sqrt m :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)))
    have hL_le : L ≤ (4096 + Real.log (1 / ε_prob)) * Real.sqrt m := by
      have h4 := log_pow_four_le_4096_mul_sqrt_local hm_ge1
      have he := le_mul_of_one_le_right hlog_eps_pos.le (Real.one_le_sqrt.mpr hm_ge1)
      dsimp only [L]; rw [polyLogFactor_apply]; linarith
    have hL_div_cd : (1 / c_dim) * L ≤ m :=
      (by nlinarith [mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ 1 / c_dim)] :
        (1 / c_dim) * L ≤ ((1 / c_dim) * (4096 + Real.log (1 / ε_prob))) * Real.sqrt m).trans
        ((mul_le_mul_of_nonneg_right hconst_le_sqrt (Real.sqrt_nonneg m)).trans_eq
          (Real.mul_self_sqrt hm_pos.le))
    have hL_le_cdm : L ≤ c_dim * m := by
      have hmul := mul_le_mul_of_nonneg_left hL_div_cd hcd_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hcd_pos.ne', one_mul] at hmul
    exact (one_le_div hL_pos).mpr hL_le_cdm
  let n_0 : ℕ := Nat.ceil (c_dim * (m : ℝ) / L)
  have hn0_ge : c_dim * (m : ℝ) / L ≤ n_0 := Nat.le_ceil _
  have hn0_pos : 0 < n_0 := Nat.ceil_pos.mpr (zero_lt_one.trans_le hcd_m_div_L_ge1)
  have hn0_le : (n_0 : ℝ) ≤ c_in * (m : ℝ) / L := by
    have hlt : (n_0 : ℝ) < c_dim * (m : ℝ) / L + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hcd_m_div_L_ge1)
    have h2 : c_dim * (m : ℝ) / L + 1 ≤ c_in * (m : ℝ) / L := by
      rw [show c_in * (m : ℝ) / L = 2 * (c_dim * (m : ℝ) / L) by dsimp only [c_in]; ring]
      linarith
    exact hlt.le.trans h2
  obtain ⟨N_class, arch, harch_opl, hexact_opl, hbound_opl⟩ :=
    hopl hε_pos hε_lt1 hm₀ hω_gt1 hω_min 1 hn0_ge
  let D_1 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hD1_range_top : LinearMap.range D_1.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact ⟨fun _ ↦ y, rfl⟩
  have harch_dnn : ∀ Φ ∈ N_class,
      Φ.dims = arch ∧ Φ.inDim = n_0 ∧ Φ.outDim = 1 ∧ Φ.HasPosDims ∧
      (annWidth Φ : ℝ) ≤ (4 / (Real.log 2) ^ 3) * m / Real.log ω_min ∧
      (annDepth Φ : ℝ) ≤
        (2 / Real.log 2) * max 0 (Real.log (Real.log m / Real.log ω_min)) := by
    intro Φ hΦ
    obtain ⟨hdims, hin, hout, hpos, hw, hd⟩ := harch_opl Φ hΦ
    exact ⟨hdims, hin, hout, hpos hn0_pos Nat.zero_lt_one, hw, hd⟩
  refine ⟨n_0, N_class, arch, hn0_pos, hn0_le, harch_dnn,
    fun x y ↦ hexact_opl (truncCoords n_0) D_1 x y,
    fun {b ε p} hcond {f} hf ↦ ?_⟩
  have hmain := hcond.toMain
  let X_hilb := lp (fun _ : ℕ ↦ ℝ) 2
  let _ : MeasurableSpace X_hilb := borel X_hilb
  have _ : BorelSpace X_hilb := ⟨rfl⟩
  let b_hilb : HilbertBasis ℕ ℝ X_hilb := default
  let lam : ℕ → ℝ := auxDecayEigen ω
  obtain ⟨hlam_ant, hlam_pos, hlam_sum, hlam_ω_sum⟩ := auxDecayEigen_spec ω
  let ν : Measure X_hilb := klLaw b_hilb lam
  have hν_assump : OplInDistAssump ν b_hilb lam :=
    oplInDistAssump_klLaw b_hilb hlam_ant hlam_pos hlam_sum
  have _ : IsProbabilityMeasure ν := hν_assump.isProbability
  let F : X_hilb → ℝ := f ∘ infEncoder b_hilb lam
  have hF_mem : F ∈ HoloOpBall b ε b_hilb lam ℝ :=
    comp_infEncoder_mem_holoOpBall b_hilb lam hf
  obtain ⟨E_sample, hEs_meas, hEs_prob, hEs_compl, hEs_good⟩ :=
    hbound_opl hcond hν_assump D_1 hF_mem
  let Ψ_dec : (ℕ → ℝ) → X_hilb := infDecoder b_hilb lam
  have hΨ_meas : Measurable Ψ_dec := measurable_infDecoder b_hilb fun i ↦ (hlam_pos i).le
  have hmap_dec : Measure.map Ψ_dec uniformProdMeasure = ν := (klLaw_def b_hilb lam).symm
  let G_cube : Set (Fin m → (ℕ → ℝ)) := {x_s | ∀ i : Fin m, id (x_s i) ∈ unitCube}
  have hG_meas : MeasurableSet G_cube :=
    measurableSet_forall_comp_mem measurable_id measurableSet_unitCube_local m
  have hG_null : (Measure.pi fun _ : Fin m ↦ uniformProdMeasure) G_cubeᶜ = 0 :=
    measure_compl_forall_comp_mem_null (Φ := id) ae_mem_unitCube_uniformProdMeasure m
  let E : Set (Fin m → (ℕ → ℝ)) := (fun x_s i ↦ Ψ_dec (x_s i)) ⁻¹' E_sample ∩ G_cube
  obtain ⟨hE_meas, hE_prob, hE_compl⟩ :=
    prob_pullback_inter_full hΨ_meas hmap_dec hEs_meas hEs_prob hEs_compl hG_meas hG_null
  refine ⟨E, hE_meas, hE_prob, hE_compl,
    fun x ⟨hx_sample, hx_cube⟩ e {Nhat} hNhat hin hout {μ} hμ_supp ↦ ?_⟩
  let X_s : Fin m → X_hilb := fun i ↦ Ψ_dec (x i)
  have henc_dec_x : ∀ i : Fin m, infEncoder b_hilb lam (X_s i) = x i := fun i ↦
    infEncoder_infDecoder_of_mem_unitCube b_hilb hlam_pos hlam_sum (hx_cube i)
  have hfin_dec_x : ∀ i : Fin m, finEncoder b_hilb lam n_0 (X_s i) = truncCoords n_0 (x i) :=
    fun i ↦ by rw [finEncoder_eq_truncCoords_infEncoder, henc_dec_x i]
  have hF_dec_x : ∀ i : Fin m, F (X_s i) = f (x i) := fun i ↦ by
    dsimp only [F, Function.comp_apply]
    rw [henc_dec_x i]
  have hobj_eq :
      (fun N ↦ empiricalLossSq X_s (fun i ↦ F (X_s i) + e i)
        (fun u ↦ D_1 (annRealizeVec n_0 1 N (finEncoder b_hilb lam n_0 u)))) =
      (fun N ↦ empiricalLossSq x (fun i ↦ f (x i) + e i)
        (fun z ↦ annRealizeVec n_0 1 N (truncCoords n_0 z) 0)) := by
    ext N
    simp only [empiricalLossSq_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(F (X_s i) + e i) - (annRealizeVec n_0 1 N (finEncoder b_hilb lam n_0 (X_s i)) 0)‖ ^ 2 =
      _
    rw [hF_dec_x i, hfin_dec_x i]
  have hNhat_opl : IsExactMinimizer
      (fun N ↦ empiricalLossSq X_s (fun i ↦ F (X_s i) + e i)
        (fun u ↦ D_1 (annRealizeVec n_0 1 N (finEncoder b_hilb lam n_0 u))))
      N_class Nhat := by
    rwa [hobj_eq]
  let υ : Measure X_hilb := Measure.map Ψ_dec μ
  have hυ_ood : OplOODAssump υ b_hilb lam ω :=
    oplOODAssump_map_infDecoder b_hilb hlam_pos hω1 hlam_ω_sum hμ_supp
  have hres := hEs_good X_s hx_sample e hNhat_opl hin hout hυ_ood
  have hproj_zero : bochnerNorm ν 2
      (fun u ↦ F u - (LinearMap.range D_1.toLinearMap).starProjection (F u)) = 0 := by
    have hfun0 : (fun u ↦ F u - (LinearMap.range D_1.toLinearMap).starProjection (F u)) = 0 := by
      ext u
      have hmem_range : F u ∈ LinearMap.range D_1.toLinearMap := by
        rw [hD1_range_top]; trivial
      have hproj_eq_self : (LinearMap.range D_1.toLinearMap).starProjection (F u) = F u :=
        (Submodule.starProjection_eq_self_iff).mpr hmem_range
      simp [hproj_eq_self]
    rw [hfun0, bochnerNorm_def]
    simp
  have hg_cont : ContinuousOn (f - annRealizeScalar Nhat hin hout) (hyperrectBox ω) := by
    have hf_cont : ContinuousOn f (hyperrectBox ω) :=
      continuousOn_hyperrectBox_of_mem_UnitHoloBall hmain hf
    have hnet_cont : Continuous (annRealizeScalar Nhat hin hout) := by
      rw [show annRealizeScalar Nhat hin hout =
          fun z ↦ Nhat.realizeAt Real.tanh hin hout (truncCoords n_0 z) 0 from
        funext (annRealizeScalar_def Nhat hin hout)]
      have htrunc_cont : Continuous (truncCoords n_0) :=
        continuous_pi fun i ↦ continuous_apply (i : ℕ)
      exact (continuous_apply (0 : Fin 1)).comp
        ((ANN.continuous_realizeAt Nhat Real.continuous_tanh hin hout).comp htrunc_cont)
    exact hf_cont.sub hnet_cont.continuousOn
  let err_op : X_hilb → ℝ := fun u ↦
    F u - dnoRealize (finEncoder b_hilb lam n_0) D_1 Nhat hin hout u
  have herr_meas : AEStronglyMeasurable err_op υ := by
    have herr_eq : err_op =
        (f - annRealizeScalar Nhat hin hout) ∘ infEncoder b_hilb lam := by
      ext u
      simp only [err_op, Function.comp_apply, Pi.sub_apply, F, dnoRealize_apply,
        finEncoder_eq_truncCoords_infEncoder, annRealizeScalar_def]
      rfl
    have hmap_υ : Measure.map (infEncoder b_hilb lam) υ = μ :=
      map_infEncoder_map_infDecoder_eq b_hilb hlam_pos hlam_ω_sum hμ_supp
    have hg_meas_μ : AEStronglyMeasurable (f - annRealizeScalar Nhat hin hout)
        (Measure.map (infEncoder b_hilb lam) υ) := by
      rw [hmap_υ]
      exact (memLp_top_of_continuousOn_hyperrectBox hμ_supp hg_cont).aestronglyMeasurable
    rw [herr_eq]
    exact hg_meas_μ.comp_measurable (measurable_infEncoder b_hilb lam)
  have hnorm_pull : bochnerNorm υ ⊤ err_op =
      bochnerNorm μ ⊤ (f - annRealizeScalar Nhat hin hout) := by
    rw [bochnerNorm_map_eq hΨ_meas.aemeasurable ⊤ herr_meas]
    have hae_eq : (err_op ∘ Ψ_dec) =ᵐ[μ] (f - annRealizeScalar Nhat hin hout) :=
      hμ_supp.mono fun z hz ↦ by
        have hdec : infEncoder b_hilb lam (Ψ_dec z) = z :=
          infEncoder_infDecoder_of_mem_hyperrectBox b_hilb hlam_pos hlam_ω_sum hz
        dsimp only [err_op, Function.comp_apply, F, Pi.sub_apply]
        rw [dnoRealize_apply, finEncoder_eq_truncCoords_infEncoder, hdec, annRealizeScalar_def]
        rfl
    rw [bochnerNorm_def, bochnerNorm_def, eLpNorm_congr_ae hae_eq]
  rw [← hnorm_pull]
  have hsq_e : (∑ i : Fin m, ‖e i‖ ^ 2) = ∑ i : Fin m, (e i) ^ 2 := by
    simp_rw [Real.norm_eq_abs, sq_abs]
  rw [hproj_zero, mul_zero, add_zero, hsq_e] at hres
  exact hres

end DeepLearningExtrapolation

end

end Papers.arxiv_2609_36709
