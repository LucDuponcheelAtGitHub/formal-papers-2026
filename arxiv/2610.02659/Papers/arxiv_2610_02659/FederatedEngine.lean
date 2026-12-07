module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Piaseczny, Md Kamran Chowdhury
   Shisher, Shiqiang Wang, Christopher G. Brinton, "Distributed Learning with Selective State
   Space Models: Architecture-Aware Convergence Analysis", arXiv:2610.02659 (v2),
   https://arxiv.org/abs/2610.02659v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02659.Defs
public import Papers.arxiv_2610_02659.StochasticOptimization
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.SampleMean
/-! # Polymorphic Hilbert-Space FedProx and FedAvg Stationarity Engine
Full-participation nonconvex FedProx (`μ ≥ 0`) and FedAvg (`μ = 0`) stationarity bounds on any real
separable Borel Hilbert space, plus `E = 1` trajectory coincidence (`arXiv:2610.02659v2`,
`appendix.tex` lines 934–976, 1120–1289, 2868–2872). Errata: None. -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659
open Filter Function MeasureTheory Metric Set
open scoped ENNReal Gradient RealInnerProductSpace Topology
/-! ### Exact One-Local-Step (`E = 1`) Coincidence of FedProx and FedAvg -/
section OneStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {D T K Ξ : ℕ}
  (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ)
/-- For `E = 1` and any `μ : ℝ`, within-round FedProx equals FedAvg (`cor:supp_one_local_step`). -/
theorem fedProxRoundLocal_one_step_eq_fedAvg (W_r : H) (ω : RoundSample D 1 K Ξ) (e : ℕ) (k : Fin K)
  : fedProxRoundLocal L_seq η μ W_r ω e k = fedAvgRoundLocal L_seq η W_r ω e k := by
  rw [fedAvgRoundLocal_eq_fedProx_zero]; induction e with
  | zero => simp [fedProxRoundLocal_zero]
  | succ e ih =>
    by_cases he : e < 1
    · obtain rfl : e = 0 := by omega
      rw [fedProxRoundLocal_succ_of_lt L_seq η μ W_r ω he k, fedProxRoundLocal_succ_of_lt L_seq η 0
        W_r ω he k]; simp [fedProxRoundLocal_zero]
    · rw [fedProxRoundLocal_succ_of_not_lt L_seq η μ W_r ω he k, fedProxRoundLocal_succ_of_not_lt
        L_seq η 0 W_r ω he k, ih]
/-- For `E = 1` and any `μ : ℝ`, FedProx round output equals FedAvg (`cor:supp_one_local_step`). -/
theorem fedProxRoundAgg_one_step_eq_fedAvg (W_r : H) (ω : RoundSample D 1 K Ξ) : fedProxRoundAgg p
  L_seq η μ W_r ω = fedAvgRoundAgg p L_seq η W_r ω := by
  rw [fedProxRoundAgg_def, fedAvgRoundAgg_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fedProxRoundLocal_one_step_eq_fedAvg]
/-- For `E = 1` and any `μ : ℝ`, global FedProx equals FedAvg (`cor:supp_one_local_step`). -/
theorem fedProxGlobal_one_step_eq_fedAvg (W0 : H) (ω : TrajectorySample D T 1 K Ξ) (r : ℕ) :
  fedProxGlobal p L_seq η μ W0 ω r = fedAvgGlobal p L_seq η W0 ω r := by
  rw [fedAvgGlobal_eq_fedProx_zero]; induction r with
  | zero => simp [fedProxGlobal_zero]
  | succ r ih =>
    by_cases hr : r < T
    · rw [fedProxGlobal_succ_of_lt p L_seq η μ W0 ω hr, fedProxGlobal_succ_of_lt p L_seq η 0 W0 ω
        hr, ih, fedProxRoundAgg_one_step_eq_fedAvg, fedAvgRoundAgg_eq_fedProx_zero]
    · rw [fedProxGlobal_succ_of_not_lt p L_seq η μ W0 ω hr, fedProxGlobal_succ_of_not_lt p L_seq η 0
        W0 ω hr, ih]
/-- For `E = 1` and any `μ : ℝ`, local FedProx equals FedAvg (`cor:supp_one_local_step`). -/
theorem fedProxLocal_one_step_eq_fedAvg (W0 : H) (ω : TrajectorySample D T 1 K Ξ) (r : Fin T) (e :
  ℕ) (k : Fin K) : fedProxLocal p L_seq η μ W0 ω r e k = fedAvgLocal p L_seq η W0 ω r e k := by
  rw [fedProxLocal_def, fedAvgLocal_def, fedProxGlobal_one_step_eq_fedAvg,
    fedProxRoundLocal_one_step_eq_fedAvg]
end OneStep
/-! ### Hilbert-Space Inequalities, Product Measures, and Carathéodory Measurability -/
local notation "fpRL" => fedProxRoundLocal
local notation "fpRA" => fedProxRoundAgg
local notation "fgO" => federatedGlobalObj
local notation "mbG" => miniBatchGrad
local notation "mbM" => miniBatchMeasure
local notation "stM" => stepMeasure
local notation "rdM" => roundMeasure
local notation "RS" => RoundSample
local notation "aem_c" => aestronglyMeasurable_const
local notation "ic" => integrable_const
local notation "fsI" => integrable_finsetSum
section HilbertHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private theorem norm_add2 (a b : H) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := (norm_add_sq_real a b); have := (norm_sub_sq_real a b); nlinarith [sq_nonneg ‖a - b‖]
private theorem norm_add3 (a b c : H) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have := (norm_add_sq_real a b); have := (norm_add_sq_real (a + b) c); have := (norm_sub_sq_real a
    b); have := (norm_sub_sq_real a c); have := (norm_sub_sq_real b c); rw [inner_add_left] at *;
    linarith [sq_nonneg ‖a - b‖, sq_nonneg ‖a - c‖, sq_nonneg ‖b - c‖]
private theorem neg_mul_inner_le (g d : H) (η : ℝ) {c : ℝ} (hc : 0 < c) : -η * ⟪g, d⟫ ≤
  -(η * c / 2) * ‖g‖ ^ 2 + -(η / (2 * c)) * ‖d‖ ^ 2 + (η / (2 * c)) * ‖d - c • g‖ ^ 2 := by
  have h := norm_sub_sq_real d (c • g)
  rw [real_inner_smul_right, real_inner_comm g d, norm_smul, Real.norm_of_nonneg hc.le] at h
  exact le_of_eq (by rw [h]; have := hc.ne'; field_simp; ring)
omit [InnerProductSpace ℝ H] in
private theorem int_of_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {f : Ω → H} (hm : AEStronglyMeasurable f ν) (h2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) ν) :
  Integrable f ν := (h2.add (ic (1 : ℝ))).mono' hm (ae_of_all _ fun ω ↦ by
    change ‖f ω‖ ≤ ‖f ω‖ ^ 2 + 1; nlinarith [sq_nonneg (‖f ω‖ - 1)])
private theorem int_in2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → H} (hf :
  AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) ν)
  (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) ν) : Integrable (fun ω ↦ ⟪f ω, g ω⟫) ν := ((hf2.add
  hg2).const_mul (1 / 2)).mono' (continuous_inner.comp_aestronglyMeasurable (hf.prodMk hg))
  (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; have := abs_real_inner_le_norm (f ω) (g ω); change |⟪f ω, g ω⟫| ≤
      (1 / 2 : ℝ) * (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2); nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)])
private theorem orth_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {ν : Measure Ω} {X : ι → Ω
  → H} (hf : ∀ i, AEStronglyMeasurable (X i) ν) (hsq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) ν)
  (horth : ∀ i j, i ≠ j → (∫ ω, ⟪X i ω, X j ω⟫ ∂ν) = 0) : Integrable (fun ω ↦ ‖∑ i : ι, X i ω‖ ^ 2)
  ν ∧ (∫ ω, ‖∑ i : ι, X i ω‖ ^ 2 ∂ν) = ∑ i : ι, ∫ ω, ‖X i ω‖ ^ 2 ∂ν := by
  have hij : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), Integrable (fun ω ↦ ⟪X
    i ω, X j ω⟫) ν := (fun i _ j _ ↦ int_in2 (hf i) (hf j) (hsq i) (hsq j))
  refine ⟨(fsI Finset.univ fun i _ ↦ fsI Finset.univ fun j _ ↦ hij i (Finset.mem_univ _) j
    (Finset.mem_univ _)).congr (ae_of_all _ fun ω ↦ by
      change ∑ i : ι, ∑ j : ι, ⟪X i ω, X j ω⟫ = ‖∑ i : ι, X i ω‖ ^ 2; rw [←
        real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun _ _ ↦ (inner_sum _ _ _).symm),
    TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hij fun i _ j _ h ↦ horth i j h⟩
variable [CompleteSpace H] {D T E K Ξ : ℕ}
private theorem rl_upd (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H) (ω : RS D E K Ξ) {e e' : ℕ}
  (hee' : e' ≤ e) (he : e < E) (s : StepSample D K Ξ) (k : Fin K) : fpRL L_seq η μ W_r (update ω ⟨e,
  he⟩ s) e' k = fpRL L_seq η μ W_r ω e' k := by
  revert hee'; exact Nat.rec (fun _ ↦ (by simp [fedProxRoundLocal_zero])) (fun e' ih hle ↦ by
    have he' : e' < E := (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hle) he.le)
    rw [fedProxRoundLocal_succ_of_lt L_seq η μ W_r _ he' k, fedProxRoundLocal_succ_of_lt L_seq η μ
      W_r _ he' k, ih (Nat.le_of_succ_le hle), update_of_ne fun h ↦ (Nat.lt_of_succ_le hle).ne
      (congrArg Fin.val h)]) e'
private theorem fg_upd (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W0 : H) (ω :
  TrajectorySample D T E K Ξ) {r r' : ℕ} (hrr' : r' ≤ r) (hr : r < T) (ω_r : RS D E K Ξ) :
  fedProxGlobal p L_seq η μ W0 (update ω ⟨r, hr⟩ ω_r) r' = fedProxGlobal p L_seq η μ W0 ω r' := by
  revert hrr'; exact Nat.rec (fun _ ↦ (by simp [fedProxGlobal_zero])) (fun r' ih hle ↦ by
    have hr' : r' < T := (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hle) hr.le)
    rw [fedProxGlobal_succ_of_lt p L_seq η μ W0 _ hr', fedProxGlobal_succ_of_lt p L_seq η μ W0 _
      hr', ih (Nat.le_of_succ_le hle), update_of_ne fun h ↦ (Nat.lt_of_succ_le hle).ne (congrArg
      Fin.val h)]) r'
private theorem rl_sub_sum (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H) (ω : RS D E K Ξ) {e : ℕ}
  (he : e ≤ E) (k : Fin K) : fpRL L_seq η μ W_r ω e k - W_r = -η • ∑ j : Fin e, (mbG L_seq (fpRL
  L_seq η μ W_r ω j.1 k) (ω ⟨j.1, j.2.trans_le he⟩ k) + μ • (fpRL L_seq η μ W_r ω j.1 k - W_r))
  := by
  induction e with
  | zero => simp [fedProxRoundLocal_zero]
  | succ e ih =>
    have heE : e < E := (Nat.lt_of_succ_le he); let cur := (fpRL L_seq η μ W_r ω e k); let step :=
      (mbG L_seq cur (ω ⟨e, heE⟩ k) + μ • (cur - W_r)); rw [fedProxRoundLocal_succ_of_lt L_seq η μ
      W_r ω heE k, Fin.sum_univ_castSucc]; change (cur - η • step) - W_r = -η • ((∑ j : Fin e, _) +
      step); rw [show (cur - η • step) - W_r = (cur - W_r) + (-η) • step by rw [neg_smul]; abel, ih
      heE.le, ← smul_add]; rfl
private abbrev rN (L_seq : H → SeqPair D → ℝ) (Lc : Fin K → H → ℝ) (η μ : ℝ) (W_r : H) (e : Fin E)
  (k : Fin K) (ω : RS D E K Ξ) : H := mbG L_seq (fpRL L_seq η μ W_r ω e.1 k) (ω e k) - ∇ (Lc k)
  (fpRL L_seq η μ W_r ω e.1 k)
end HilbertHelpers
private theorem norm_sum_w {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : Finset ι) {w
  : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → H) : ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈
  s, w i * ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, √(w i) * (√(w i) * ‖v i‖) := ((norm_sum_le s _).trans_eq
    <| Finset.sum_congr rfl fun i hi ↦
    (by rw [norm_smul, Real.norm_of_nonneg (hw i hi), ← mul_assoc, Real.mul_self_sqrt (hw i hi)]));
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans <| (Finset.sum_mul_sq_le_sq_mul_sq s (fun i
    ↦ √(w i)) (fun i ↦ √(w i) * ‖v i‖)).trans_eq ?_
  congr 1 <;> exact Finset.sum_congr rfl fun i hi ↦ by simp [mul_pow, Real.sq_sqrt (hw i hi)]
private theorem isProb_round {D K : ℕ} (E Ξ : ℕ) (P : Fin K → Measure (SeqPair D)) [∀ k,
  IsProbabilityMeasure (P k)] : (∀ k, IsProbabilityMeasure (mbM Ξ (P k))) ∧ IsProbabilityMeasure
  (stM Ξ P) ∧ IsProbabilityMeasure (rdM E Ξ P) := by
  have _ : ∀ k, IsProbabilityMeasure (mbM Ξ (P k)) := (fun k ↦ (miniBatchMeasure_def Ξ (P k)).symm ▸
    inferInstance); have _ : IsProbabilityMeasure (stM Ξ P) := ((stepMeasure_def Ξ P).symm ▸
    inferInstance); exact ⟨inferInstance, inferInstance, (roundMeasure_def E Ξ P).symm ▸
    inferInstance⟩
private theorem int_mp {α β E' : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup
  E'] [NormedSpace ℝ E'] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E'} (hf :
  MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq]), hf.map_eq]
private theorem int_le_lin2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {f g₁ g₂ : Ω → ℝ} {c₀ c₁ c₂ : ℝ} (hf : Integrable f ν) (hg₁ : Integrable g₁ ν) (hg₂ : Integrable
  g₂ ν) (h : ∀ᵐ ω ∂ν, f ω ≤ c₀ + c₁ * g₁ ω + c₂ * g₂ ω) : (∫ ω, f ω ∂ν) ≤ c₀ + c₁ * (∫ ω, g₁ ω ∂ν) +
  c₂ * (∫ ω, g₂ ω ∂ν) := by
  have h1 : Integrable (fun ω ↦ c₀ + c₁ * g₁ ω) ν := ((ic c₀).add (hg₁.const_mul c₁)); refine
    (integral_mono_ae hf (h1.add (hg₂.const_mul c₂)) h).trans_eq ?_; change (∫ ω, (c₀ + c₁ * g₁ ω +
    c₂ * g₂ ω) ∂ν) = _; rw [integral_add h1 (hg₂.const_mul c₂), integral_add (ic c₀) (hg₁.const_mul
    c₁), integral_const, integral_const_mul, integral_const_mul]; simp [Measure.real]
private theorem contOn_of_lip {H E' : Type*} [SeminormedAddCommGroup H] [SeminormedAddCommGroup E']
  {S : Set H} {g : H → E'} {L : ℝ} (hL : 0 ≤ L) (hSm : ∀ U₁ ∈ S, ∀ U₂ ∈ S, ‖g U₁ - g U₂‖ ≤ L * ‖U₁ -
  U₂‖) : ContinuousOn g S := (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun U₁ h₁ U₂ h₂
  ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]; exact hSm U₁ h₁ U₂ h₂).continuousOn
section PiHelpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ j, MeasurableSpace (α j)] {ν : ∀
  j, Measure (α j)} [∀ j, IsProbabilityMeasure (ν j)] {μ_pi : Measure (∀ j, α j)}
private theorem aesm_prod_upd {Ω E' : Type*} [MeasurableSpace Ω] [TopologicalSpace E'] {μ : Measure
  Ω} [SFinite μ] (hpi : μ_pi = Measure.pi ν) (i : ι) {Φ : Ω × (∀ j, α j) → E'} (hΦ :
  AEStronglyMeasurable (fun q : (Ω × (∀ j, α j)) × α i ↦ Φ (q.1.1, update q.1.2 i q.2)) ((μ.prod
  μ_pi).prod (ν i))) : AEStronglyMeasurable Φ (μ.prod μ_pi) := by
  subst hpi; let μ_r := (Measure.pi fun j : {j // j ≠ i} ↦ ν j); let e : (∀ j, α j) ≃ᵐ α i × (∀ j :
    {j // j ≠ i}, α j) := ((MeasurableEquiv.piEquivPiSubtypeProd α (· = i)).trans
    ((MeasurableEquiv.piUnique fun j : {j // j = i} ↦ α j).prodCongr (MeasurableEquiv.refl _)));
    have hmp : MeasurePreserving e (Measure.pi ν) ((ν i).prod μ_r) :=
    ((TauCeti.measurePreserving_piSplitAt ν i).congr (by fun_prop) (ae_of_all _ fun _ ↦ rfl)); have
    hreord : MeasurePreserving (fun p : α i × ((Ω × (∀ j : {j // j ≠ i}, α j)) × α i) ↦ ((p.2.1.1,
    e.symm (p.1, p.2.1.2)), p.2.2)) ((ν i).prod ((μ.prod μ_r).prod (ν i))) ((μ.prod (Measure.pi
    ν)).prod (ν i)) := ((((((MeasurePreserving.id μ).prod (hmp.symm e)).comp
    ((measurePreserving_prodAssoc μ (ν i) μ_r).comp (((Measure.measurePreserving_swap (μ := ν i) (ν
    := μ)).prod (MeasurePreserving.id μ_r)).comp ((measurePreserving_prodAssoc (ν i) μ μ_r).symm
    MeasurableEquiv.prodAssoc)))).prod (MeasurePreserving.id (ν i))).comp
    ((measurePreserving_prodAssoc (ν i) (μ.prod μ_r) (ν i)).symm MeasurableEquiv.prodAssoc)).congr
    (by fun_prop) (ae_of_all _ fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl)); obtain ⟨x₀, hx₀⟩ :=
    (hΦ.comp_quasiMeasurePreserving hreord.quasiMeasurePreserving).prodMk_left.exists; have hback :
    MeasurePreserving (fun q : Ω × (∀ j, α j) ↦ ((q.1, (e q.2).2), (e q.2).1)) (μ.prod (Measure.pi
    ν)) ((μ.prod μ_r).prod (ν i)) := ((((measurePreserving_prodAssoc μ μ_r (ν i)).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id μ).prod ((Measure.measurePreserving_swap
    (μ := ν i) (ν := μ_r)).comp hmp))).congr (by fun_prop) (ae_of_all _ fun _ ↦ rfl)); refine
    (hx₀.comp_quasiMeasurePreserving hback.quasiMeasurePreserving).congr (ae_of_all _ fun ⟨ω₀, w⟩ ↦
    ?_); change Φ (ω₀, update (e.symm (x₀, (e w).2)) i (e w).1) = Φ (ω₀, w); congr 2; ext j
  by_cases hj : j = i
  · subst hj; simp only [update_self]; rfl
  · rw [update_of_ne hj]
    change (MeasurableEquiv.piEquivPiSubtypeProd α (· = i)).symm ((MeasurableEquiv.piUnique fun j :
      {j // j = i} ↦ α j).symm x₀, (e w).2) j = w j; simp only
      [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hj]; rfl
private theorem aesm_upd {E' : Type*} [TopologicalSpace E'] (hpi : μ_pi = Measure.pi ν) (i : ι) {Φ :
  (∀ j, α j) → E'} (hΦ : AEStronglyMeasurable (fun q : (∀ j, α j) × α i ↦ Φ (update q.1 i q.2))
  (μ_pi.prod (ν i))) : AEStronglyMeasurable Φ μ_pi := by
  subst hpi; exact (aesm_prod_upd (μ := Measure.dirac ()) rfl i (Φ := fun p ↦ Φ p.2)
    (hΦ.comp_quasiMeasurePreserving (measurePreserving_snd.prod (MeasurePreserving.id (ν
    i))).quasiMeasurePreserving)).of_comp_snd (NeZero.ne (Measure.dirac ()))
private theorem int_fubini {β E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hpi : μ_pi =
  Measure.pi ν) (i : ι) {Y : (∀ j, α j) → β} (hY : ∀ ω x, Y (update ω i x) = Y ω) {ψ : β → α i → E'}
  (hInt : Integrable (fun q : (∀ j, α j) × α i ↦ ψ (Y q.1) q.2) (μ_pi.prod (ν i))) : Integrable (fun
  ω ↦ ψ (Y ω) (ω i)) μ_pi ∧ (∫ ω, ψ (Y ω) (ω i) ∂μ_pi) = ∫ ω, (∫ x, ψ (Y ω) x ∂ν i) ∂μ_pi := by
  subst hpi; have hmp := (TauCeti.measurePreserving_update_prod_pi ν i); have hcomp : ∀ q : (∀ j, α
    j) × α i, ψ (Y (update q.1 i q.2)) (update q.1 i q.2 i) = ψ (Y q.1) q.2 := (fun ⟨ω, x⟩ ↦
    (by simp [hY ω x])); have hf_m : AEStronglyMeasurable (fun ω ↦ ψ (Y ω) (ω i)) (Measure.pi ν) :=
    (aesm_upd rfl i (hInt.aestronglyMeasurable.congr (ae_of_all _ fun q ↦ (hcomp q).symm))); refine
    ⟨by rw [← hmp.map_eq]; exact (integrable_map_measure (by rwa [hmp.map_eq])
    hmp.measurable.aemeasurable).mpr (hInt.congr (ae_of_all _ fun q ↦ (hcomp q).symm)), ?_⟩; rw [←
    int_mp hmp hf_m, integral_congr_ae (ae_of_all _ hcomp), integral_prod _ hInt]
end PiHelpers
private theorem aesm_sep {Ω H E' : Type*} [MeasurableSpace Ω] [MetricSpace H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup E']
  [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E'] {ν : Measure Ω} {A : Set H} {f :
  H → E'} (hf : ContinuousOn f A) {X : Ω → H} (hX : AEStronglyMeasurable X ν) (hXA : ∀ᵐ ω ∂ν, X ω ∈
  A) : AEStronglyMeasurable (fun ω ↦ f (X ω)) ν := by
  by_cases hA : A.Nonempty
  · obtain ⟨g, hg_m, hg_rng, hg_ae⟩ := hX.aemeasurable.exists_ae_eq_range_subset hXA hA
    exact ((hf.domRestrict.measurable.comp (hg_m.subtype_mk (h := fun ω ↦ hg_rng ⟨ω, rfl⟩))
      ).aestronglyMeasurable).congr (hg_ae.symm.mono fun _ hω ↦ congrArg f hω)
  · have hν : ν = 0 :=
      (by rw [← Measure.measure_univ_eq_zero]; simpa using hXA.mono fun ω hω ↦ hA ⟨X ω, hω⟩)
    simp [hν]
private theorem rl_prod_aesm {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] {D E K Ξ : ℕ} {μ_0 : Measure Ω} [IsProbabilityMeasure μ_0] {P : Fin K → Measure
  (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)] {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0) {L_seq
  : H → SeqPair D → ℝ} {L_client : Fin K → H → ℝ} {S_nbhd : H → Set H} (hContGrad : ∀ ξ ∈ Z,
  Continuous (fun V ↦ ∇ (fun U ↦ L_seq U ξ) V)) {W_init : Ω → H} (hW_meas : AEStronglyMeasurable
  W_init μ_0) (hUnb_ae : ∀ᵐ ω₀ ∂μ_0, ∀ k, UnbiasedGradOn L_seq (P k) (L_client k) (S_nbhd (W_init
  ω₀))) (η μ : ℝ) (hIn : ∀ᵐ q ∂(μ_0.prod (rdM E Ξ P)), ∀ e ≤ E, ∀ k : Fin K, fpRL L_seq η μ (W_init
  q.1) q.2 e k ∈ S_nbhd (W_init q.1)) : (∀ e ≤ E, ∀ k : Fin K, AEStronglyMeasurable (fun q : Ω × RS
  D E K Ξ ↦ fpRL L_seq η μ (W_init q.1) q.2 e k) (μ_0.prod (rdM E Ξ P))) ∧ (∀ e (he : e < E), ∀ k :
  Fin K, AEStronglyMeasurable (fun q : (Ω × RS D E K Ξ) × StepSample D K Ξ ↦ mbG L_seq (fpRL L_seq η
  μ (W_init q.1.1) q.1.2 e k) (q.2 k)) ((μ_0.prod (rdM E Ξ P)).prod (stM Ξ P)) ∧
  AEStronglyMeasurable (fun q : Ω × RS D E K Ξ ↦ mbG L_seq (fpRL L_seq η μ (W_init q.1) q.2 e k)
  (q.2 ⟨e, he⟩ k)) (μ_0.prod (rdM E Ξ P))) := by
  obtain ⟨_, _, _⟩ := isProb_round E Ξ P; let ν := (rdM E Ξ P); let Wl := (fun e k (q : Ω × RS D E K
    Ξ) ↦ fpRL L_seq η μ (W_init q.1) q.2 e k)
  have hstep_mb : ∀ (e : Fin E) (k : Fin K), AEStronglyMeasurable (Wl e.1 k) (μ_0.prod ν) →
    AEStronglyMeasurable (fun q : (Ω × RS D E K Ξ) × StepSample D K Ξ ↦ mbG L_seq (Wl e.1 k q.1)
    (q.2 k)) ((μ_0.prod ν).prod (stM Ξ P)) ∧ AEStronglyMeasurable (fun q : Ω × RS D E K Ξ ↦ mbG
    L_seq (Wl e.1 k q) (q.2 e k)) (μ_0.prod ν) := fun e k hY ↦ by
    have h1 := aestronglyMeasurable_uncurry_on_separable (hZ k) hContGrad hY <| by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hUnb_ae, hIn] with q hU hq; exact (hU k
        _ (hq e.1 e.2.le k)).2.1.aestronglyMeasurable
    have hi : ∀ i : Fin Ξ, AEStronglyMeasurable (fun q : (Ω × RS D E K Ξ) × MiniBatch D Ξ ↦ ∇ (fun U
      ↦ L_seq U (q.2 i)) (Wl e.1 k q.1)) ((μ_0.prod ν).prod (mbM Ξ (P k))) := fun i ↦ by
      have hmp_mb : MeasurePreserving (fun b : MiniBatch D Ξ ↦ b i) (mbM Ξ (P k)) (P k) :=
        (by rw [miniBatchMeasure_def]; exact measurePreserving_eval _ i); exact
        h1.comp_quasiMeasurePreserving ((MeasurePreserving.id _).prod hmp_mb).quasiMeasurePreserving
    have hmb : AEStronglyMeasurable (fun q : (Ω × RS D E K Ξ) × MiniBatch D Ξ ↦ mbG L_seq (Wl e.1 k
      q.1) q.2) ((μ_0.prod ν).prod (mbM Ξ (P k))) := (((Finset.aestronglyMeasurable_fun_sum
      Finset.univ fun i _ ↦ hi i).const_smul (1 / (Ξ : ℝ))).congr (ae_of_all _ fun _ ↦
      (miniBatchGrad_def ..).symm)); have hmp_st : MeasurePreserving (fun s : StepSample D K Ξ ↦ s
      k) (stM Ξ P) (mbM Ξ (P k)) := (by rw [stepMeasure_def]; exact measurePreserving_eval _ k);
      have hprod := (hmb.comp_quasiMeasurePreserving ((MeasurePreserving.id _).prod
      hmp_st).quasiMeasurePreserving); exact ⟨hprod, aesm_prod_upd (roundMeasure_def E Ξ P) e <|
      hprod.congr <| ae_of_all _ fun ⟨⟨ω₀, ω_r⟩, s⟩ ↦ by simp only [Wl, comp_apply, Prod.map_apply,
      id_eq, rl_upd L_seq η μ (W_init ω₀) ω_r le_rfl e.2 s k, update_self]⟩
  have hloc : ∀ e ≤ E, ∀ k : Fin K, AEStronglyMeasurable (Wl e k) (μ_0.prod ν) := by
    intro e; induction e with
    | zero => intro _ k; simpa only [Wl, fedProxRoundLocal_zero] using hW_meas.comp_fst
    | succ e ih =>
      intro he k; have heE : e < E := (Nat.lt_of_succ_le he); have hY := (ih heE.le k); have hmb :=
        ((hstep_mb ⟨e, heE⟩ k hY).2); rw [show Wl (e + 1) k = fun q ↦ Wl e k q - η • (mbG L_seq (Wl
        e k q) (q.2 ⟨e, heE⟩ k) + μ • (Wl e k q - W_init q.1)) from funext fun q ↦
        fedProxRoundLocal_succ_of_lt L_seq η μ (W_init q.1) q.2 heE k]; exact hY.sub ((hmb.add
        ((hY.sub hW_meas.comp_fst).const_smul μ)).const_smul η)
  exact ⟨hloc, fun e he k ↦ hstep_mb ⟨e, he⟩ k (hloc e he.le k)⟩
/-! ### Polymorphic Hilbert-Space FedProx and FedAvg Stationarity Bounds -/
section MultiRound
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {D T E K Ξ : ℕ} {p : Fin K → ℝ} {P
  : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)] {Z : Set (SeqPair D)} {L_seq : H
  → SeqPair D → ℝ} {L_client : Fin K → H → ℝ} (S_nbhd : H → Set H) (B_set : Set H) {R_ball L G μ
  σ_sq Γ_sq η : ℝ}
omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private theorem ssm_var_het (hΞ : 1 ≤ Ξ) (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1) (hZ
  : ∀ k, P k Zᶜ = 0) (hSelf : ∀ W_r, W_r ∈ S_nbhd W_r) (hG : 0 ≤ G) (hUnb : ∀ W_r ∈ B_set, ∀ k,
  UnbiasedGradOn L_seq (P k) (L_client k) (S_nbhd W_r)) (hGB : ∀ W_r ∈ B_set, ∀ U ∈ S_nbhd W_r, ∀ ξ
  ∈ Z, ‖∇ (fun V ↦ L_seq V ξ) U‖ ≤ G) : 0 ≤ 4 * G ^ 2 * heterogeneityTV p P ∧ (∀ W_r ∈ B_set, ∀ k, ∀
  U ∈ S_nbhd W_r, Integrable (fun b ↦ ‖mbG L_seq U b - ∇ (L_client k) U‖ ^ 2) (mbM Ξ (P k)) ∧ (∫ b,
  ‖mbG L_seq U b - ∇ (L_client k) U‖ ^ 2 ∂mbM Ξ (P k)) ≤ G ^ 2 / (Ξ : ℝ)) ∧ (∀ W_r ∈ B_set, ∑ k :
  Fin K, p k * ‖∇ (L_client k) W_r - ∇ (fgO p L_client) W_r‖ ^ 2 ≤ 4 * G ^ 2 * heterogeneityTV p P)
  := by
  have hHet_nn : 0 ≤ heterogeneityTV p P := ((heterogeneityTV_def p P).symm ▸ Finset.sum_nonneg fun
    k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)); exact ⟨by positivity, fun W_r hWr k U hU ↦
    ⟨(miniBatchGrad_variance_eq hΞ (hZ k) (hUnb W_r hWr k) hU (hGB W_r hWr U hU)).1,
    miniBatchGrad_variance_le hΞ (hZ k) (hUnb W_r hWr k) hU (hGB W_r hWr U hU)⟩, fun W_r hWr ↦
    heterogeneity_grad_diff_le_four_mul_tv hp_nn hp_sum hZ (hUnb W_r hWr) hG (hGB W_r hWr) (hSelf
    W_r)⟩
variable (W0 : H) (f_star : ℝ) (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hp_nn : ∀ k, 0 ≤ p k) (hp_sum
  : ∑ k : Fin K, p k = 1) (hZ : ∀ k, P k Zᶜ = 0) (hContGrad : ∀ ξ ∈ Z, Continuous (fun V ↦ ∇ (fun U
  ↦ L_seq U ξ) V)) (hSelf : ∀ W_r, W_r ∈ S_nbhd W_r) (hConv : ∀ W_r, Convex ℝ (S_nbhd W_r))
  (hS_bdd : ∀ W_r, ∀ V ∈ S_nbhd W_r, ‖V - W_r‖ ≤ R_ball) (hf_low : ∀ W : H, f_star ≤
  federatedGlobalObj p L_client W) (hL : 0 ≤ L) (hη : 0 < η) (hUnbiased : ∀ W_r ∈ B_set, ∀ k,
  UnbiasedGradOn L_seq (P k) (L_client k) (S_nbhd W_r)) (hSmooth : ∀ W_r ∈ B_set, ∀ k, ∀ U₁ ∈ S_nbhd
  W_r, ∀ U₂ ∈ S_nbhd W_r, ‖∇ (L_client k) U₁ - ∇ (L_client k) U₂‖ ≤ L * ‖U₁ - U₂‖)
include hT hE hΞ hp_nn hp_sum hZ hContGrad hSelf hConv hS_bdd hf_low hL hη hUnbiased hSmooth
section GeneralBounds
variable (hΓ : 0 ≤ Γ_sq) (hVar : ∀ W_r ∈ B_set, ∀ k, ∀ U ∈ S_nbhd W_r, Integrable (fun b ↦
  ‖miniBatchGrad L_seq U b - ∇ (L_client k) U‖ ^ 2) (miniBatchMeasure Ξ (P k)) ∧ (∫ b,
  ‖miniBatchGrad L_seq U b - ∇ (L_client k) U‖ ^ 2 ∂miniBatchMeasure Ξ (P k)) ≤ σ_sq) (hHet : ∀ W_r
  ∈ B_set, ∑ k : Fin K, p k * ‖∇ (L_client k) W_r - ∇ (federatedGlobalObj p L_client) W_r‖ ^ 2 ≤
  Γ_sq) (hη_step1 : η * (E : ℝ) * L ≤ 1 / 2)
include hΓ hVar hHet hη_step1
omit hT hE hp_nn hp_sum hSelf hConv hS_bdd hf_low hη hΓ hHet hη_step1 in
private theorem round_noise {W_r : H} (hB : W_r ∈ B_set) (hIn : ∀ᵐ ω ∂rdM E Ξ P, ∀ e ≤ E, ∀ k : Fin
  K, fpRL L_seq η μ W_r ω e k ∈ S_nbhd W_r) : let ν := rdM E Ξ P; let ζ := (rN (E := E) (Ξ := Ξ)
  L_seq L_client η μ W_r); let Z_agg : RS D E K Ξ → H := (fun ω ↦ ∑ e : Fin E, ∑ k : Fin K, p k •
  ζ e k ω); (∀ e ≤ E, ∀ k : Fin K, AEStronglyMeasurable (fun ω ↦ fpRL L_seq η μ W_r ω e k) ν) ∧ (∀
  (e : ℕ) (he : e ≤ E) (k : Fin K), Integrable (fun ω ↦ ‖∑ j : Fin e, ζ ⟨j.1, j.2.trans_le he⟩ k ω‖
  ^ 2) ν ∧ (∫ ω, ‖∑ j : Fin e, ζ ⟨j.1, j.2.trans_le he⟩ k ω‖ ^ 2 ∂ν) ≤ (e : ℝ) * σ_sq) ∧ Integrable
  Z_agg ν ∧ (∫ ω, Z_agg ω ∂ν) = 0 ∧ Integrable (fun ω ↦ ‖Z_agg ω‖ ^ 2) ν ∧ (∫ ω, ‖Z_agg ω‖ ^ 2 ∂ν) ≤
  (E : ℝ) * σ_sq * ∑ k : Fin K, p k ^ 2 := by
  intro ν ζ Z_agg; obtain ⟨_, _, _⟩ := isProb_round E Ξ P; let S_r := (S_nbhd W_r); let Wloc := (fun
    (e : ℕ) k (ω : RS D E K Ξ) ↦ fpRL L_seq η μ W_r ω e k); have hUnb := (hUnbiased W_r hB); have
    hSm := (hSmooth W_r hB); let g_mb := (fun U (s : StepSample D K Ξ) k ↦ mbG L_seq U (s k) - ∇
    (L_client k) U); have hunit := (rl_prod_aesm (μ_0 := Measure.dirac ()) (W_init := fun _ ↦ W_r)
    (S_nbhd := fun _ ↦ S_r) hZ hContGrad aem_c (ae_of_all _ fun _ ↦ hUnb) η μ
    (Measure.quasiMeasurePreserving_snd.ae hIn)); have hloc_m : ∀ e ≤ E, ∀ k : Fin K,
    AEStronglyMeasurable (Wloc e k) ν := (fun e he k ↦ (hunit.1 e he k).of_comp_snd (NeZero.ne
    (Measure.dirac ()))); have hGm : ∀ e : Fin E, ∀ k : Fin K, AEStronglyMeasurable (fun ω ↦ ∇
    (L_client k) (Wloc e.1 k ω)) ν := (fun e k ↦ aesm_sep (contOn_of_lip hL (hSm k)) (hloc_m e.1
    e.2.le k) (hIn.mono fun ω hω ↦ hω e.1 e.2.le k)); let ζp : Fin E → Fin K → RS D E K Ξ ×
    StepSample D K Ξ → H := (fun e k q ↦ g_mb (Wloc e.1 k q.1) q.2 k); have hζp_m : ∀ e : Fin E, ∀ k
    : Fin K, AEStronglyMeasurable (ζp e k) (ν.prod (stM Ξ P)) := (fun e k ↦ ((hunit.2 e.1 e.2
    k).1.comp_quasiMeasurePreserving ((⟨measurable_prodMk_left, (Measure.dirac_prod ()).symm⟩ :
    MeasurePreserving (Prod.mk ()) ν ((Measure.dirac ()).prod ν)).prod (MeasurePreserving.id
    _)).quasiMeasurePreserving).sub (hGm e k).comp_fst); have hζ_m : ∀ e : Fin E, ∀ k : Fin K,
    AEStronglyMeasurable (ζ e k) ν := (fun e k ↦ ((hunit.2 e.1 e.2 k).2.of_comp_snd (NeZero.ne
    (Measure.dirac ()))).sub (hGm e k)); have hmp_k : ∀ k : Fin K, MeasurePreserving (fun s :
    StepSample D K Ξ ↦ s k) (stM Ξ P) (mbM Ξ (P k)) := (fun k ↦
    (by rw [stepMeasure_def]; exact measurePreserving_eval _ k))
  have hsl : ∀ e k, ∀ᵐ ω ∂ν, Integrable (fun s ↦ ‖ζp e k (ω, s)‖ ^ 2) (stM Ξ P) ∧ (∫ s, ‖ζp e k (ω,
    s)‖ ^ 2 ∂stM Ξ P) ≤ σ_sq := fun e k ↦ hIn.mono fun ω hω ↦ by
    have hv := (hVar W_r hB k _ (hω e.1 e.2.le k)); exact ⟨(hmp_k k).integrable_comp_of_integrable
      hv.1, (int_mp (hmp_k k) hv.1.aestronglyMeasurable).le.trans hv.2⟩
  have hζ_psq : ∀ e : Fin E, ∀ k : Fin K, Integrable (fun q ↦ ‖ζp e k q‖ ^ 2) (ν.prod (stM Ξ P)) :=
    fun e k ↦ by
    have hm2 : AEStronglyMeasurable (fun q ↦ ‖ζp e k q‖ ^ 2) (ν.prod (stM Ξ P)) :=
      (hζp_m e k).norm.pow 2
    exact (integrable_prod_iff hm2).mpr ⟨(hsl e k).mono fun _ h ↦ h.1, Integrable.of_bound
      hm2.norm.integral_prod_right' σ_sq ((hsl e k).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hω.2)⟩
  have hζ_pint := (fun e k ↦ int_of_sq (hζp_m e k) (hζ_psq e k))
  have hz0 : ∀ k : Fin K, ∀ U ∈ S_r, Integrable (fun b ↦ mbG L_seq U b - ∇ (L_client k) U) (mbM Ξ (P
    k)) ∧ (∫ b, (mbG L_seq U b - ∇ (L_client k) U) ∂mbM Ξ (P k)) = 0 := fun k U hU ↦
      let hmb := (miniBatchGrad_integral_eq hΞ (hUnb k) hU); ⟨hmb.1.sub (ic _), (integral_sub hmb.1
        (ic _)).trans (by rw [hmb.2, integral_const]; simp [Measure.real])⟩
  have hp1 : ∀ e : Fin E, ∀ k : Fin K, Integrable (ζ e k) ν ∧ Integrable (fun ω ↦ ‖ζ e k ω‖ ^ 2) ν ∧
    (∫ ω, ‖ζ e k ω‖ ^ 2 ∂ν) ≤ σ_sq ∧ (∫ ω, ζ e k ω ∂ν) = 0 := fun e k ↦ by
    have hru := (fun (ω : RS D E K Ξ) s ↦ rl_upd L_seq η μ W_r ω le_rfl e.2 s k); have hF1 :=
      (int_fubini (roundMeasure_def E Ξ P) e hru (ψ := fun U s ↦ g_mb U s k) (hζ_pint e k)); have
      hF2 := (int_fubini (roundMeasure_def E Ξ P) e hru (ψ := fun U s ↦ ‖g_mb U s k‖ ^ 2) (hζ_psq e
      k)); refine ⟨hF1.1, hF2.1, hF2.2.trans_le ((integral_mono_ae (hζ_psq e k).integral_prod_left
      (ic σ_sq) ((hsl e k).mono fun _ h ↦ h.2)).trans_eq (by simp [Measure.real])), ?_⟩; rw [hF1.2];
      refine integral_eq_zero_of_ae (hIn.mono fun ω hω ↦ ?_); have hz := (hz0 k _ (hω e.1 e.2.le
      k)); exact (int_mp (hmp_k k) hz.1.aestronglyMeasurable).trans hz.2
  have hlt0 : ∀ {e₁ e₂ : Fin E}, e₁.1 < e₂.1 → ∀ k₁ k₂ : Fin K, (∫ ω, ⟪ζ e₁ k₁ ω, ζ e₂ k₂ ω⟫ ∂ν) = 0
    := fun {e₁ e₂} hlt k₁ k₂ ↦ by
    rw [(int_fubini (roundMeasure_def E Ξ P) e₂ (Y := fun ω ↦ (ζ e₁ k₁ ω, Wloc e₂.1 k₂ ω)) (fun ω s
      ↦ by simp only [ζ, rN, Wloc, rl_upd L_seq η μ W_r ω hlt.le e₂.2 s k₁, rl_upd L_seq η μ W_r ω
      le_rfl e₂.2 s k₂, update_of_ne fun h ↦ hlt.ne (congrArg Fin.val h)]) (ψ := fun p s ↦ ⟪p.1,
      g_mb p.2 s k₂⟫) (int_in2 (hζ_m e₁ k₁).comp_fst (hζp_m e₂ k₂) ((hp1 e₁ k₁).2.1.comp_fst (μ :=
      ν) (ν := stM Ξ P)) (hζ_psq e₂ k₂))).2]; refine integral_eq_zero_of_ae (hIn.mono fun ω hω ↦
      ?_); have hz := (hz0 k₂ _ (hω e₂.1 e₂.2.le k₂)); refine (integral_inner ((hmp_k
      k₂).integrable_comp_of_integrable hz.1) (ζ e₁ k₁ ω)).trans ?_; change ⟪ζ e₁ k₁ ω, ∫ s, g_mb
      (Wloc e₂.1 k₂ ω) s k₂ ∂stM Ξ P⟫ = 0; rw [int_mp (hmp_k k₂) hz.1.aestronglyMeasurable, hz.2,
      inner_zero_right]
  have hp2 : ∀ e₁ e₂ : Fin E, ∀ k₁ k₂ : Fin K, (e₁ ≠ e₂ ∨ k₁ ≠ k₂) → (∫ ω, ⟪ζ e₁ k₁ ω, ζ e₂ k₂ ω⟫
    ∂ν) = 0 := fun e₁ e₂ k₁ k₂ hne ↦ by
    rcases lt_trichotomy e₁.1 e₂.1 with hlt | heq | hgt
    · exact hlt0 hlt k₁ k₂
    · obtain rfl : e₁ = e₂ := Fin.ext heq
      have hk_ne := (hne.resolve_left (not_not.mpr rfl)); rw [(int_fubini (roundMeasure_def E Ξ P)
        e₁ (Y := fun ω ↦ (Wloc e₁.1 k₁ ω, Wloc e₁.1 k₂ ω)) (fun ω s ↦ by simp only [Wloc, rl_upd
        L_seq η μ W_r ω le_rfl e₁.2 s]) (ψ := fun p s ↦ ⟪g_mb p.1 s k₁, g_mb p.2 s k₂⟫) (int_in2
        (hζp_m e₁ k₁) (hζp_m e₁ k₂) (hζ_psq e₁ k₁) (hζ_psq e₁ k₂))).2]; refine
        integral_eq_zero_of_ae (hIn.mono fun ω hω ↦ ?_); have hz1 := (hz0 k₁ _ (hω e₁.1 e₁.2.le
        k₁)); have hz2 := (hz0 k₂ _ (hω e₁.1 e₁.2.le k₂)); have hmp_pair : MeasurePreserving (fun s
        : StepSample D K Ξ ↦ (s k₁, s k₂)) (stM Ξ P) ((mbM Ξ (P k₁)).prod (mbM Ξ (P k₂))) :=
        (by rw [stepMeasure_def]; exact TauCeti.measurePreserving_eval_pair _ hk_ne); have hbilin :=
        (hz1.1.op_fst_snd (by fun_prop) ⟨‖(innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)‖, (innerSL ℝ).le_opNorm₂⟩
        hz2.1); change (∫ s, (innerSL ℝ) _ _ ∂stM Ξ P) = 0; rw [int_mp hmp_pair
        hbilin.aestronglyMeasurable, integral_prod_bilin (innerSL ℝ) hz1.1 hz2.1, hz1.2]; simp
    · rw [integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)]; exact hlt0 hgt k₂ k₁
  let v : Fin E × Fin K → RS D E K Ξ → H := (fun q ω ↦ p q.2 • ζ q.1 q.2 ω); have hZ_eq : Z_agg =
    fun ω ↦ ∑ q : Fin E × Fin K, v q ω := (funext fun ω ↦ (Fintype.sum_prod_type (fun q : Fin E ×
    Fin K ↦ v q ω)).symm); have hv_sq : ∀ q : Fin E × Fin K, ∀ ω, ‖v q ω‖ ^ 2 = p q.2 ^ 2 * ‖ζ q.1
    q.2 ω‖ ^ 2 := (fun q ω ↦ (by simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]))
  have hoZ := orth_sum_sq (X := v) (fun q ↦ (hζ_m q.1 q.2).const_smul (p q.2)) (fun q ↦ ((hp1 q.1
    q.2).2.1.const_mul (p q.2 ^ 2)).congr (ae_of_all _ fun ω ↦ (hv_sq q ω).symm)) fun q₁ q₂ hne ↦ by
      rw [show (fun ω ↦ ⟪v q₁ ω, v q₂ ω⟫) = fun ω ↦ (p q₁.2 * p q₂.2) * ⟪ζ q₁.1 q₁.2 ω, ζ q₂.1 q₂.2
        ω⟫ from funext fun ω ↦ by
          simp only [v, real_inner_smul_left, real_inner_smul_right]; ring,
        integral_const_mul, hp2 q₁.1 q₂.1 q₁.2 q₂.2 (not_and_or.mp (mt (fun h ↦ Prod.ext h.1 h.2)
          hne)), mul_zero]
  refine ⟨hloc_m, fun e he k ↦ ?_, hZ_eq ▸ fsI _ fun q _ ↦ (hp1 q.1 q.2).1.smul (p q.2), ?_, hZ_eq ▸
    hoZ.1, ?_⟩
  · have ho := orth_sum_sq (X := fun j : Fin e ↦ ζ ⟨j.1, j.2.trans_le he⟩ k) (fun j ↦ hζ_m ⟨j.1,
      j.2.trans_le he⟩ k) (fun j ↦ (hp1 ⟨j.1, j.2.trans_le he⟩ k).2.1) fun j₁ j₂ hne ↦ hp2 _ _ k k
      (Or.inl fun h ↦ hne (Fin.ext (congrArg (Fin.val (n := E)) h)))
    exact ⟨ho.1, ho.2.trans_le <| (Finset.sum_le_sum fun j _ ↦ (hp1 ⟨j.1, j.2.trans_le he⟩
      k).2.2.1).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])⟩
  · rw [hZ_eq]; change (∫ ω, ∑ q : Fin E × Fin K, p q.2 • ζ q.1 q.2 ω ∂ν) = 0
    have hvI : ∀ q : Fin E × Fin K, Integrable (fun ω ↦ p q.2 • ζ q.1 q.2 ω) ν := (fun q ↦ (hp1 q.1
      q.2).1.smul (p q.2)); rw [integral_finsetSum _ fun q _ ↦ hvI q]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [integral_smul, (hp1 q.1 q.2).2.2.2, smul_zero]
  · rw [hZ_eq, hoZ.2]
    refine (Finset.sum_le_sum (g := fun q : Fin E × Fin K ↦ p q.2 ^ 2 * σ_sq) fun q _ ↦
      ?_).trans_eq (by
        rw [Fintype.sum_prod_type]; simp [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]; ring)
    rw [integral_congr_ae (ae_of_all _ (hv_sq q)), integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hp1 q.1 q.2).2.2.1 (sq_nonneg _)
omit hT in
private theorem one_round (hμ : 0 ≤ μ) (hη_step2 : 12 * η ^ 2 * (L + μ) ^ 2 * (E : ℝ) * ((E : ℝ) -
  1) ≤ 1) {W_r : H} (hB : W_r ∈ B_set) (hIn : ∀ᵐ ω ∂rdM E Ξ P, ∀ e ≤ E, ∀ k : Fin K, fpRL L_seq η μ
  W_r ω e k ∈ S_nbhd W_r) : Integrable (fun ω ↦ fgO p L_client (fpRA p L_seq η μ W_r ω)) (rdM E Ξ P)
  ∧ (∫ ω, fgO p L_client (fpRA p L_seq η μ W_r ω) ∂rdM E Ξ P) ≤ fgO p L_client W_r - (η * (E : ℝ) /
  3) * ‖∇ (fgO p L_client) W_r‖ ^ 2 + (η ^ 2 * (E : ℝ) * L * σ_sq * (∑ k : Fin K, p k ^ 2) + η ^ 3 *
  (E : ℝ) * ((E : ℝ) - 1) * (L + μ) ^ 2 * σ_sq + 2 * η ^ 3 * (E : ℝ) ^ 2 * ((E : ℝ) - 1) * (L + μ) ^
  2 * Γ_sq) := by
  let ν := (rdM E Ξ P); obtain ⟨_, _, _⟩ := isProb_round E Ξ P; let f := (fgO p L_client); have
    hE_pos : (0 : ℝ) < (E : ℝ) := (Nat.cast_pos.mpr (by omega)); let S_r := (S_nbhd W_r); let Wloc
    := (fun (e : ℕ) k (ω : RS D E K Ξ) ↦ fpRL L_seq η μ W_r ω e k); let ζ := (rN (E := E) (Ξ := Ξ)
    L_seq L_client η μ W_r); let Z_agg : RS D E K Ξ → H := (fun ω ↦ ∑ e : Fin E, ∑ k : Fin K, p k •
    ζ e k ω); let Dloc := (fun (e : Fin E) k (ω : RS D E K Ξ) ↦ ∇ (L_client k) (Wloc e.1 k ω) + μ •
    (Wloc e.1 k ω - W_r)); let D_agg : RS D E K Ξ → H := (fun ω ↦ ∑ e : Fin E, ∑ k : Fin K, p k •
    Dloc e k ω); have hUnb := (hUnbiased W_r hB); have hSm := (hSmooth W_r hB); have hWr := (hSelf
    W_r); obtain ⟨hloc_m, hnc, hZ_int, hZ_zero, hZ_sq_int, hZ_sq_le⟩ := round_noise (p := p) S_nbhd
    B_set hΞ hZ hContGrad hL hUnbiased hSmooth hVar hB hIn; have hf_diff := (fun U (hU : U ∈ S_r) ↦
    gradient_federatedGlobalObj p fun k ↦ (hUnb k U hU).1)
  have hf_sm : ∀ U₁ ∈ S_r, ∀ U₂ ∈ S_r, ‖∇ f U₁ - ∇ f U₂‖ ≤ L * ‖U₁ - U₂‖ := fun U₁ h₁ U₂ h₂ ↦ by
    rw [(hf_diff U₁ h₁).2, (hf_diff U₂ h₂).2, ← Finset.sum_sub_distrib]
    refine ((norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hp_nn k)]).trans ?_
    exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hSm k U₁ h₁ U₂ h₂) (hp_nn
      k)).trans_eq (by rw [← Finset.sum_mul, hp_sum, one_mul])
  have hprox : ∀ k : Fin K, ∀ U ∈ S_r, ‖∇ (L_client k) U + μ • (U - W_r) - ∇ (L_client k) W_r‖ ≤ (L
    + μ) * ‖U - W_r‖ := fun k U hU ↦ by
      rw [show ∇ (L_client k) U + μ • (U - W_r) - ∇ (L_client k) W_r = (∇ (L_client k) U - ∇
        (L_client k) W_r) + μ • (U - W_r) by abel]; have h1 := (norm_add_le (∇ (L_client k) U - ∇
        (L_client k) W_r) (μ • (U - W_r))); rw [norm_smul, Real.norm_of_nonneg hμ] at h1; linarith
        [hSm k U hU W_r hWr]
  have hd_int : ∀ e ≤ E, ∀ k : Fin K, Integrable (fun ω ↦ ‖Wloc e k ω - W_r‖ ^ 2) ν :=
    fun e he k ↦ Integrable.of_bound (((hloc_m e he k).sub aem_c).norm.pow 2) (R_ball ^ 2)
      (hIn.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS_bdd W_r _ (hω e he k)) 2)
  have hAgg_in : ∀ᵐ ω ∂ν, fpRA p L_seq η μ W_r ω ∈ S_r := hIn.mono fun ω hω ↦ by
    rw [fedProxRoundAgg_def]; exact (hConv W_r).sum_mem (fun k _ ↦ hp_nn k) hp_sum fun k _ ↦ hω E
      le_rfl k
  have hf_agg_int : Integrable (fun ω ↦ f (fpRA p L_seq η μ W_r ω)) ν := by
    have hAgg_m : AEStronglyMeasurable (fun ω ↦ fpRA p L_seq η μ W_r ω) ν :=
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hloc_m E le_rfl k).const_smul
      _).congr (ae_of_all _ fun _ ↦ (fedProxRoundAgg_def ..).symm)); refine ((Integrable.of_bound
      ((aesm_sep (fun U hU ↦ (hf_diff U hU).1.continuousAt.continuousWithinAt) hAgg_m hAgg_in).sub
      aem_c) (f W_r - f_star + ‖∇ f W_r‖ * R_ball + L / 2 * R_ball ^ 2) (hAgg_in.mono fun ω hω ↦
      ?_)).add (ic f_star)).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _); change ‖f (fpRA p L_seq
      η μ W_r ω) - f_star‖ ≤ _; rw [Real.norm_of_nonneg (sub_nonneg.mpr (hf_low _))]; have h1 :=
      (lipschitz_smooth_descent (hConv W_r) hWr hω (fun U hU ↦ (hf_diff U hU).1) hf_sm)
    have hin := (real_inner_le_norm (∇ f W_r) _).trans (mul_le_mul_of_nonneg_left
      (hS_bdd W_r _ hω) (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hS_bdd W_r _ hω) 2)
      (by positivity : 0 ≤ L / 2)]
  have hgdec : ∑ k : Fin K, p k * ‖∇ (L_client k) W_r‖ ^ 2 ≤ ‖∇ f W_r‖ ^ 2 + Γ_sq := by
    have hcr : ∑ k : Fin K, p k * ⟪∇ (L_client k) W_r - ∇ f W_r, ∇ f W_r⟫ = 0 := by
      simp_rw [← real_inner_smul_left, ← sum_inner, smul_sub, Finset.sum_sub_distrib, ←
        Finset.sum_smul, hp_sum, one_smul]; rw [← (hf_diff W_r hWr).2, sub_self, inner_zero_left]
    have htm : ∀ k : Fin K, p k * ‖∇ (L_client k) W_r‖ ^ 2 = p k * ‖∇ (L_client k) W_r - ∇ f W_r‖ ^
      2 + 2 * (p k * ⟪∇ (L_client k) W_r - ∇ f W_r, ∇ f W_r⟫) + p k * ‖∇ f W_r‖ ^ 2 := fun k ↦ by
      rw [(congrArg (‖·‖ ^ 2) (sub_add_cancel _ (∇ f W_r))).symm.trans (norm_add_sq_real _ _)]; ring
    have hexp : ∑ k : Fin K, p k * ‖∇ (L_client k) W_r‖ ^ 2 = ‖∇ f W_r‖ ^ 2 + ∑ k : Fin K, p k * ‖∇
      (L_client k) W_r - ∇ f W_r‖ ^ 2 := by
      simp_rw [htm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcr, hp_sum]; ring
    linarith [hHet W_r hB]
  let Dsum : ℕ → ℝ := (fun e ↦ ∑ k : Fin K, p k * ∫ ω, ‖Wloc e k ω - W_r‖ ^ 2 ∂ν); let S_drift := (∑
    e ∈ Finset.range E, Dsum e)
  have hS_drift_le : S_drift ≤ 2 * η ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * σ_sq + 4 * η ^ 2 * (E : ℝ) ^ 2
    * ((E : ℝ) - 1) * (‖∇ f W_r‖ ^ 2 + Γ_sq) := by
    let G_r := (‖∇ f W_r‖ ^ 2 + Γ_sq); have hDnn : ∀ e, 0 ≤ Dsum e := (fun e ↦ Finset.sum_nonneg fun
      k _ ↦ mul_nonneg (hp_nn k) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hstep : ∀ e (he : e ≤ E), Dsum e ≤ 3 * η ^ 2 * (e : ℝ) * σ_sq + 3 * η ^ 2 * (e : ℝ) ^ 2 *
      G_r + 3 * η ^ 2 * (e : ℝ) * (L + μ) ^ 2 * ∑ j ∈ Finset.range e, Dsum j := fun e he ↦ by
      have hcli : ∀ k : Fin K, (∫ ω, ‖Wloc e k ω - W_r‖ ^ 2 ∂ν) ≤ 3 * η ^ 2 * (e : ℝ) ^ 2 * ‖∇
        (L_client k) W_r‖ ^ 2 + 3 * η ^ 2 * (e : ℝ) * σ_sq + 3 * η ^ 2 * (e : ℝ) * (L + μ) ^ 2 * ∑ j
        : Fin e, ∫ ω, ‖Wloc j.1 k ω - W_r‖ ^ 2 ∂ν := fun k ↦ by
          let B1 := ((e : ℝ) • ∇ (L_client k) W_r); let B2 : RS D E K Ξ → H := (fun ω ↦ ∑ j : Fin e,
            ζ ⟨j.1, j.2.trans_le he⟩ k ω); let B3 : RS D E K Ξ → H := (fun ω ↦ ∑ j : Fin e, (∇
            (L_client k) (Wloc j.1 k ω) + μ • (Wloc j.1 k ω - W_r) - ∇ (L_client k) W_r))
          have hpt : ∀ᵐ ω ∂ν, ‖Wloc e k ω - W_r‖ ^ 2 ≤ 3 * η ^ 2 * (e : ℝ) ^ 2 * ‖∇ (L_client k)
            W_r‖ ^ 2 + (3 * η ^ 2) * ‖B2 ω‖ ^ 2 + (3 * η ^ 2 * (e : ℝ) * (L + μ) ^ 2) * ∑ j : Fin e,
            ‖Wloc j.1 k ω - W_r‖ ^ 2 := hIn.mono fun ω hω ↦ by
              have hd : Wloc e k ω - W_r = -η • (B1 + B2 ω + B3 ω) := by
                rw [rl_sub_sum L_seq η μ W_r ω he k, show B1 = ∑ _j : Fin e, ∇ (L_client k) W_r by
                    simp [B1, Finset.sum_const, Nat.cast_smul_eq_nsmul],
                  ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                exact congrArg (-η • ·) (Finset.sum_congr rfl fun _ _ ↦ by
                  simp only [ζ, rN, Wloc]; abel)
              rw [hd, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη, mul_pow]; have h3 :=
                (norm_add3 B1 (B2 ω) (B3 ω)); have hB1 : ‖B1‖ ^ 2 = (e : ℝ) ^ 2 * ‖∇ (L_client k)
                W_r‖ ^ 2 := (by rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]);
                have hcs := (norm_sum_w (Finset.univ : Finset (Fin e)) (w := fun _ ↦ (1 : ℝ)) (fun _
                _ ↦ zero_le_one) (fun j ↦ ∇ (L_client k) (Wloc j.1 k ω) + μ • (Wloc j.1 k ω - W_r) -
                ∇ (L_client k) W_r)); simp only [one_smul, one_mul, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
              have hpr : ∑ j : Fin e, ‖∇ (L_client k) (Wloc j.1 k ω) + μ • (Wloc j.1 k ω - W_r) - ∇
                (L_client k) W_r‖ ^ 2 ≤ (L + μ) ^ 2 * ∑ j : Fin e, ‖Wloc j.1 k ω - W_r‖ ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ (pow_le_pow_left₀
                  (norm_nonneg _) (hprox k _ (hω j.1 (j.2.trans_le he).le k)) 2).trans_eq (mul_pow _
                  _ 2)
              have hB3 := hcs.trans (mul_le_mul_of_nonneg_left hpr (Nat.cast_nonneg (α := ℝ) e))
              have hsum3 : ‖B1 + B2 ω + B3 ω‖ ^ 2 ≤ 3 * ((e : ℝ) ^ 2 * ‖∇ (L_client k) W_r‖ ^ 2 +
                ‖B2 ω‖ ^ 2 + (e : ℝ) * ((L + μ) ^ 2 * ∑ j : Fin e, ‖Wloc j.1 k ω - W_r‖ ^ 2)) := by
                linarith
              linarith [mul_le_mul_of_nonneg_left hsum3 (sq_nonneg η)]
          have hB2 := (hnc e he k); have hle := (int_le_lin2 (hd_int e he k) hB2.1 (fsI (Finset.univ
            : Finset (Fin e)) fun j _ ↦ hd_int j.1 (j.2.trans_le he).le k) hpt); rw
            [integral_finsetSum _ fun j _ ↦ hd_int j.1 (j.2.trans_le he).le k] at hle
          linarith [mul_le_mul_of_nonneg_left hB2.2 (by positivity : 0 ≤ 3 * η ^ 2)]
      have hcomb := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun k _ ↦
        mul_le_mul_of_nonneg_left (hcli k) (hp_nn k)).trans_eq (show _ = 3 * η ^ 2 * (e : ℝ) ^ 2 *
        (∑ k : Fin K, p k * ‖∇ (L_client k) W_r‖ ^ 2) + 3 * η ^ 2 * (e : ℝ) * σ_sq * (∑ k : Fin K, p
        k) + 3 * η ^ 2 * (e : ℝ) * (L + μ) ^ 2 * ∑ j ∈ Finset.range e, Dsum j by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range Dsum e]; rw
          [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; simp only [Finset.mul_sum]
        congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      change Dsum e ≤ _ at hcomb; rw [hp_sum, mul_one] at hcomb
      linarith [mul_le_mul_of_nonneg_left hgdec (by positivity : 0 ≤ 3 * η ^ 2 * (e : ℝ) ^ 2)]
    have hsub : ∀ e ∈ Finset.range E, Dsum e ≤ 3 * η ^ 2 * (e : ℝ) * σ_sq + 3 * η ^ 2 * (e : ℝ) ^ 2
      * G_r + 3 * η ^ 2 * (e : ℝ) * (L + μ) ^ 2 * S_drift := fun e he ↦ by
        have h1 := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := Dsum)
          (Finset.range_mono (Finset.mem_range.mp he).le) fun _ _ _ ↦ hDnn _)
          (by positivity : 0 ≤ 3 * η ^ 2 * (e : ℝ) * (L + μ) ^ 2)); have hs := (hstep e
          (Finset.mem_range.mp he).le); linarith
    have hsum_le := (Finset.sum_le_sum hsub).trans_eq (show _ = 3 * η ^ 2 * σ_sq * (∑ e ∈
      Finset.range E, (e : ℝ)) + 3 * η ^ 2 * G_r * (∑ e ∈ Finset.range E, (e : ℝ) ^ 2) + 3 * η ^ 2 *
      (L + μ) ^ 2 * (∑ e ∈ Finset.range E, (e : ℝ)) * S_drift by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]; congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hS1 : ∑ e ∈ Finset.range E, (e : ℝ) = (E : ℝ) * ((E : ℝ) - 1) / 2 :=
      Nat.rec (by simp) (fun n ih ↦ by rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring) E
    have hS2 : ∑ e ∈ Finset.range E, (e : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 * ((E : ℝ) - 1) := by
      rcases E with _ | n; · simp
      refine (Finset.sum_le_sum fun e he ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))) 2).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ,
        add_sub_cancel_right]
      linarith [show ((n : ℝ) + 1) ^ 2 * (n : ℝ) - ((n : ℝ) + 1) * (n : ℝ) ^ 2 =
        (n : ℝ) ^ 2 + (n : ℝ) by ring, (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 + (n : ℝ))]
    rw [hS1] at hsum_le; have hS_nn : 0 ≤ S_drift := (Finset.sum_nonneg fun e _ ↦ hDnn e); have h1 :
      3 * η ^ 2 * (L + μ) ^ 2 * ((E : ℝ) * ((E : ℝ) - 1) / 2) ≤ 1 / 4 := (by linarith); have h2 :=
      (mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 3 * η ^ 2 * G_r))
    linarith [mul_le_mul_of_nonneg_right h1 hS_nn]
  have hD_m : AEStronglyMeasurable D_agg ν := (Finset.aestronglyMeasurable_fun_sum _ fun e _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ((aesm_sep (contOn_of_lip hL (hSm k)) (hloc_m
    e.1 e.2.le k) (hIn.mono fun ω hω ↦ hω e.1 e.2.le k)).add (((hloc_m e.1 e.2.le k).sub
    aem_c).const_smul μ)).const_smul (p k))
  have hpt_d : ∀ᵐ ω ∂ν, ‖D_agg ω - (E : ℝ) • ∇ f W_r‖ ^ 2 ≤ (E : ℝ) * (L + μ) ^ 2 * ∑ q : Fin E ×
    Fin K, p q.2 * ‖Wloc q.1.1 q.2 ω - W_r‖ ^ 2 := hIn.mono fun ω hω ↦ by
      rw [show D_agg ω - (E : ℝ) • ∇ f W_r = ∑ q : Fin E × Fin K, p q.2 • (Dloc q.1 q.2 ω - ∇
        (L_client q.2) W_r) by
        rw [show (E : ℝ) • ∇ f W_r = ∑ _e : Fin E, ∑ k : Fin K, p k • ∇ (L_client k) W_r by
          rw [← (hf_diff W_r hWr).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Nat.cast_smul_eq_nsmul], Fintype.sum_prod_type]
        simp only [D_agg, ← Finset.sum_sub_distrib, ← smul_sub]]
      have hj := (norm_sum_w (Finset.univ : Finset (Fin E × Fin K)) (w := fun q ↦ p q.2) (fun q _ ↦
        hp_nn q.2) (fun q ↦ Dloc q.1 q.2 ω - ∇ (L_client q.2) W_r)); have hpE : ∑ q : Fin E × Fin K,
        p q.2 = (E : ℝ) := (by rw [Fintype.sum_prod_type]; simp [hp_sum]); rw [hpE] at hj; refine
        hj.trans ?_; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hE_pos.le; rw
        [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_; exact (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) (hprox q.2 _ (hω q.1.1 q.1.2.le q.2)) 2).trans_eq
        (mul_pow _ _ 2)) (hp_nn q.2)).trans_eq (by ring)
  have hqI : ∀ q : Fin E × Fin K, Integrable (fun ω ↦ p q.2 * ‖Wloc q.1.1 q.2 ω - W_r‖ ^ 2) ν :=
    (fun q ↦ (hd_int q.1.1 q.1.2.le q.2).const_mul (p q.2)); have hdiff_m : AEStronglyMeasurable
    (fun ω ↦ ‖D_agg ω - (E : ℝ) • ∇ f W_r‖ ^ 2) ν := ((hD_m.sub aem_c).norm.pow 2); have hdiff_int :
    Integrable (fun ω ↦ ‖D_agg ω - (E : ℝ) • ∇ f W_r‖ ^ 2) ν := (((fsI _ fun q _ ↦ hqI q).const_mul
    _).mono' hdiff_m (hpt_d.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  have hdiff_exp : (∫ ω, ‖D_agg ω - (E : ℝ) • ∇ f W_r‖ ^ 2 ∂ν) ≤ (E : ℝ) * (L + μ) ^ 2 * S_drift
    := by
    refine (integral_mono_ae hdiff_int ((fsI _ fun q _ ↦ hqI q).const_mul _) hpt_d).trans_eq ?_; rw
      [integral_const_mul, integral_finsetSum _ fun q _ ↦ hqI q]; congr 1; rw
      [Fintype.sum_prod_type]; simp only [S_drift, Dsum, ← Fin.sum_univ_eq_sum_range]; exact
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ integral_const_mul (p k) _
  have hD_sq_int : Integrable (fun ω ↦ ‖D_agg ω‖ ^ 2) ν := ((hdiff_int.add (ic (‖(E : ℝ) • ∇ f W_r‖
    ^ 2))).const_mul 2).mono' (hD_m.norm.pow 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; have h := norm_add2 (D_agg ω - (E : ℝ) • ∇ f W_r)
          ((E : ℝ) • ∇ f W_r); rwa [sub_add_cancel] at h)
  have hD_int : Integrable D_agg ν := int_of_sq hD_m hD_sq_int
  have hdesc_int : (∫ ω, f (fpRA p L_seq η μ W_r ω) ∂ν) ≤ f W_r - η * (∫ ω, ⟪∇ f W_r, D_agg ω⟫ ∂ν) +
    η ^ 2 * L * ((∫ ω, ‖Z_agg ω‖ ^ 2 ∂ν) + ∫ ω, ‖D_agg ω‖ ^ 2 ∂ν) := by
    have hpt : ∀ᵐ ω ∂ν, f (fpRA p L_seq η μ W_r ω) ≤ f W_r + -η * (⟪∇ f W_r, Z_agg ω⟫ + ⟪∇ f W_r,
      D_agg ω⟫) + (η ^ 2 * L) * (‖Z_agg ω‖ ^ 2 + ‖D_agg ω‖ ^ 2) := hAgg_in.mono fun ω hω ↦ by
      have hsm := (lipschitz_smooth_descent (hConv W_r) hWr hω (fun U hU ↦ (hf_diff U hU).1) hf_sm)
      have hsp : fpRA p L_seq η μ W_r ω - W_r = -η • (Z_agg ω + D_agg ω) := by
        rw [show fpRA p L_seq η μ W_r ω - W_r = ∑ k : Fin K, p k • (Wloc E k ω - W_r) by
          simp only [Wloc, fedProxRoundAgg_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            hp_sum, one_smul]]
        simp_rw [Wloc, rl_sub_sum L_seq η μ W_r ω le_rfl, smul_comm (p _), ← Finset.smul_sum]; congr
          1; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]; simp only [Z_agg, D_agg, ←
          Finset.sum_add_distrib, ← smul_add]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun k _ ↦
          congrArg (p k • ·) (by simp only [ζ, rN, Dloc, Wloc]; abel)
      rw [hsp, real_inner_smul_right, inner_add_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos hη, mul_pow] at hsm; have := (mul_le_mul_of_nonneg_left (norm_add2 (Z_agg ω)
        (D_agg ω)) (by positivity : 0 ≤ (L / 2) * η ^ 2)); linarith
    have hZi : Integrable (fun ω ↦ ⟪∇ f W_r, Z_agg ω⟫) ν := ((innerSL ℝ (∇ f W_r)).integrable_comp
      hZ_int); have hDi : Integrable (fun ω ↦ ⟪∇ f W_r, D_agg ω⟫) ν := ((innerSL ℝ (∇ f
      W_r)).integrable_comp hD_int); have hZD_in : Integrable (fun ω ↦ ⟪∇ f W_r, Z_agg ω⟫ + ⟪∇ f
      W_r, D_agg ω⟫) ν := hZi.add hDi; have hZD_sq : Integrable (fun ω ↦ ‖Z_agg ω‖ ^ 2 + ‖D_agg ω‖
      ^ 2) ν := hZ_sq_int.add hD_sq_int; have hle := int_le_lin2 hf_agg_int hZD_in hZD_sq hpt;
      have hZ0 : (∫ ω, ⟪∇ f W_r, Z_agg ω⟫ ∂ν) = 0 := (integral_inner hZ_int (∇ f W_r)).trans
      (by rw [hZ_zero, inner_zero_right]); rw [integral_add hZi hDi, integral_add hZ_sq_int
      hD_sq_int, hZ0, zero_add] at hle; linarith
  have hinner_exp : -η * (∫ ω, ⟪∇ f W_r, D_agg ω⟫ ∂ν) ≤ -(η * (E : ℝ) / 2) * ‖∇ f W_r‖ ^ 2 - (η / (2
    * (E : ℝ))) * (∫ ω, ‖D_agg ω‖ ^ 2 ∂ν) + (η * (L + μ) ^ 2 / 2) * S_drift := by
    have hDin : Integrable (fun ω ↦ -η * ⟪∇ f W_r, D_agg ω⟫) ν := (((innerSL ℝ (∇ f
      W_r)).integrable_comp hD_int).const_mul (-η)); have hle := (int_le_lin2 hDin hD_sq_int
      hdiff_int (ae_of_all _ fun ω ↦ neg_mul_inner_le (∇ f W_r) (D_agg ω) η hE_pos)); rw
      [integral_const_mul] at hle; have h1 := (mul_le_mul_of_nonneg_left hdiff_exp
      (by positivity : 0 ≤ η / (2 * (E : ℝ)))); linarith [show η / (2 * (E : ℝ)) * ((E : ℝ) * (L +
      μ) ^ 2 * S_drift) = (η * (L + μ) ^ 2 / 2) * S_drift by field_simp [hE_pos.ne']]
  refine ⟨hf_agg_int, ?_⟩; have hD_cancel : (η ^ 2 * L - η / (2 * (E : ℝ))) * (∫ ω, ‖D_agg ω‖ ^ 2
    ∂ν) ≤ 0 := (mul_nonpos_of_nonpos_of_nonneg
    (by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hη_step1 hη.le])
    (integral_nonneg fun _ ↦ sq_nonneg _)); have hZ_term := (mul_le_mul_of_nonneg_left hZ_sq_le
    (by positivity : 0 ≤ η ^ 2 * L)); have hdr_term := (mul_le_mul_of_nonneg_left hS_drift_le
    (by positivity : 0 ≤ η * (L + μ) ^ 2 / 2)); have h16 := (mul_le_mul_of_nonneg_left (show 2 * η ^
    2 * (L + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 / 6 by linarith) (by positivity : 0 ≤ η * (E :
    ℝ))); have hgrad_mul := (mul_le_mul_of_nonneg_right (show 2 * η ^ 3 * (E : ℝ) ^ 2 * ((E : ℝ) -
    1) * (L + μ) ^ 2 - η * (E : ℝ) / 2 ≤ -(η * (E : ℝ) / 3) by linarith) (sq_nonneg ‖∇ f W_r‖));
    linarith
/-- General nonconvex full-participation FedProx stationarity bound on any real separable Borel
Hilbert space (`appendix.tex`, lines 1120–1286), with constants `(3, 3, 3, 6)` for `μ ≥ 0`. -/
theorem hilbert_fedprox_stationarity_bound (hμ : 0 ≤ μ) (hη_step2 : 12 * η ^ 2 * (L + μ) ^ 2 * (E :
  ℝ) * ((E : ℝ) - 1) ≤ 1) (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T, fedProxGlobal p
  L_seq η μ W0 ω r.val ∈ B_set ∧ ∀ e ≤ E, ∀ k : Fin K, fedProxLocal p L_seq η μ W0 ω r e k ∈ S_nbhd
  (fedProxGlobal p L_seq η μ W0 ω r.val)) : (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj
  p L_client) (fedProxGlobal p L_seq η μ W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧ (1 / (T :
  ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client) (fedProxGlobal p L_seq η μ W0 ω r.val)‖
  ^ 2 ∂trajectoryMeasure T E Ξ P ≤ 3 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) *
  (T : ℝ)) + 3 * η * L * σ_sq * (∑ k : Fin K, p k ^ 2) + 3 * η ^ 2 * (L + μ) ^ 2 * ((E : ℝ) - 1) *
  σ_sq + 6 * η ^ 2 * (L + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * Γ_sq := by
  let μ_T := (trajectoryMeasure T E Ξ P); let ν := (rdM E Ξ P); obtain ⟨_, _, _⟩ := isProb_round E Ξ
    P; have _ : IsProbabilityMeasure (trajectoryMeasure T E Ξ P) := ((trajectoryMeasure_def T E Ξ
    P).symm ▸ inferInstance); let f := (fgO p L_client); let C_const := (η ^ 2 * (E : ℝ) * L * σ_sq
    * (∑ k : Fin K, p k ^ 2) + η ^ 3 * (E : ℝ) * ((E : ℝ) - 1) * (L + μ) ^ 2 * σ_sq + 2 * η ^ 3 * (E
    : ℝ) ^ 2 * ((E : ℝ) - 1) * (L + μ) ^ 2 * Γ_sq); have hE_pos : (0 : ℝ) < (E : ℝ) :=
    (Nat.cast_pos.mpr (by omega)); let Wg : ℕ → TrajectorySample D T E K Ξ → H := (fun r ω ↦
    fedProxGlobal p L_seq η μ W0 ω r)
  have hWg_succ : ∀ {r} (hr : r < T) ω ω_r, Wg (r + 1) (update ω ⟨r, hr⟩ ω_r) = fpRA p L_seq η μ (Wg
    r ω) ω_r := fun hr ω ω_r ↦ by
    change fedProxGlobal p L_seq η μ W0 (update ω ⟨_, hr⟩ ω_r) _ = _; rw [fedProxGlobal_succ_of_lt p
      L_seq η μ W0 _ hr, fg_upd p L_seq η μ W0 ω le_rfl hr, update_self]
  have hmp_upd : ∀ r : Fin T, MeasurePreserving (fun q : TrajectorySample D T E K Ξ × RS D E K Ξ ↦
    update q.1 r q.2) (μ_T.prod ν) μ_T := fun r ↦ by
      rw [show μ_T = Measure.pi fun _ : Fin T ↦ ν from trajectoryMeasure_def T E Ξ P]; exact
        TauCeti.measurePreserving_update_prod_pi _ r
  have hround_prod : ∀ r : Fin T, AEStronglyMeasurable (Wg r.1) μ_T → AEStronglyMeasurable (fun q :
    TrajectorySample D T E K Ξ × RS D E K Ξ ↦ fpRA p L_seq η μ (Wg r.1 q.1) q.2) (μ_T.prod ν) := fun
    r hWr ↦ by
    have hIn_r : ∀ᵐ q ∂(μ_T.prod ν), ∀ e ≤ E, ∀ k : Fin K, fpRL L_seq η μ (Wg r.1 q.1) q.2 e k ∈
      S_nbhd (Wg r.1 q.1) := ((hmp_upd r).quasiMeasurePreserving.ae hTraj).mono fun ⟨ω, ω_r⟩ hω e he
      k ↦ by
        have hloc := ((hω r).2 e he k); rwa [fedProxLocal_def, fg_upd p L_seq η μ W0 ω le_rfl r.2
          ω_r, update_self] at hloc
    have hloc := ((rl_prod_aesm hZ hContGrad hWr (hTraj.mono fun ω hω ↦ hUnbiased _ (hω r).1) η μ
      hIn_r).1 E le_rfl); exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hloc
      k).const_smul (p k)).congr (ae_of_all _ fun _ ↦ (fedProxRoundAgg_def ..).symm)
  have hWg_meas : ∀ r ≤ T, AEStronglyMeasurable (Wg r) μ_T := Nat.rec (fun _ ↦
    (by simpa only [Wg, fedProxGlobal_zero] using aem_c)) fun r ih hr ↦
      let hrT : r < T := (Nat.lt_of_succ_le hr); aesm_upd (trajectoryMeasure_def T E Ξ P) ⟨r, hrT⟩
        ((hround_prod ⟨r, hrT⟩ (ih hrT.le)).congr (ae_of_all _ fun ⟨ω, ω_r⟩ ↦ (hWg_succ hrT ω
        ω_r).symm))
  let U_set : Set H := ({V | ∃ W_r ∈ B_set, V ∈ S_nbhd W_r}); have hf_cont_U : ContinuousOn f U_set
    := (fun V ⟨W_r, hB, hV⟩ ↦ (gradient_federatedGlobalObj p fun k ↦ (hUnbiased W_r hB k V
    hV).1).1.continuousAt.continuousWithinAt)
  have hg_meas : ∀ r : Fin T, AEStronglyMeasurable (fun ω ↦ ‖∇ f (Wg r.1 ω)‖ ^ 2) μ_T := fun r ↦ by
    have hk : ∀ k : Fin K, AEStronglyMeasurable (fun ω ↦ ∫ ξ, ∇ (fun U ↦ L_seq U ξ) (Wg r.1 ω) ∂P k)
      μ_T := (fun k ↦ (aestronglyMeasurable_uncurry_on_separable (hZ k) hContGrad (hWg_meas r.1
      r.2.le) (hTraj.mono fun ω hω ↦ (hUnbiased _ (hω r).1 k _ (hSelf _)).2.1.aestronglyMeasurable)
      ).integral_prod_right'); refine ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (hk k).const_smul (p k) ).congr (hTraj.mono fun ω hω ↦ ?_)).norm.pow 2; change ∑ k : Fin K, p
      k • (∫ ξ, ∇ (fun U ↦ L_seq U ξ) (Wg r.1 ω) ∂P k) = ∇ f (Wg r.1 ω); rw
      [(gradient_federatedGlobalObj p fun k ↦ (hUnbiased _ (hω r).1 k _ (hSelf _)).1).2]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(hUnbiased _ (hω r).1 k _ (hSelf _)).2.2]
  have hInd : ∀ r (hr : r ≤ T), Integrable (fun ω ↦ f (Wg r ω)) μ_T ∧ (∀ j : Fin r, Integrable (fun
    ω ↦ ‖∇ f (Wg j.1 ω)‖ ^ 2) μ_T) ∧ (∫ ω, f (Wg r ω) ∂μ_T) + (η * (E : ℝ) / 3) * ∑ j : Fin r, (∫ ω,
    ‖∇ f (Wg j.1 ω)‖ ^ 2 ∂μ_T) ≤ f W0 + (r : ℝ) * C_const := by
    intro r; induction r with
    | zero =>
      intro _; refine ⟨by simpa only [Wg, fedProxGlobal_zero] using ic (f W0), fun j ↦ j.elim0, by
        simp [Wg, fedProxGlobal_zero, Measure.real]⟩
    | succ r ih =>
      intro hr; have hrT : r < T := (Nat.lt_of_succ_le hr); obtain ⟨hfr_int, hgr_int, htele⟩ := ih
        hrT.le
      have hae_upd : ∀ᵐ ω ∂μ_T, Wg r ω ∈ B_set ∧ ∀ᵐ ω_r ∂ν, ∀ e ≤ E, ∀ k : Fin K, fpRL L_seq η μ (Wg
        r ω) ω_r e k ∈ S_nbhd (Wg r ω) := by
        filter_upwards [hTraj, Measure.ae_ae_of_ae_prod ((hmp_upd ⟨r,
          hrT⟩).quasiMeasurePreserving.ae hTraj)] with ω hω hω_r; refine ⟨(hω ⟨r, hrT⟩).1, hω_r.mono
          fun ω_r h e he k ↦ ?_⟩; have hloc := ((h ⟨r, hrT⟩).2 e he k); rwa [fedProxLocal_def,
          fg_upd p L_seq η μ W0 ω le_rfl hrT ω_r, update_self] at hloc
      have hdesc_ae := (hae_upd.mono fun ω ⟨hB, hIn_r⟩ ↦ one_round S_nbhd B_set f_star hE hΞ hp_nn
        hp_sum hZ hContGrad hSelf hConv hS_bdd hf_low hL hη hUnbiased hSmooth hΓ hVar hHet
        hη_step1 hμ hη_step2 hB hIn_r)
      have hstep_mem : ∀ᵐ q ∂(μ_T.prod ν), fpRA p L_seq η μ (Wg r q.1) q.2 ∈ U_set := ((hmp_upd ⟨r,
        hrT⟩).quasiMeasurePreserving.ae hTraj).mono fun ⟨ω, ω_r⟩ hω ↦ by
          have hB := ((hω ⟨r, hrT⟩).1); rw [fg_upd p L_seq η μ W0 ω le_rfl hrT ω_r] at hB; refine
            ⟨Wg r ω, hB, ?_⟩; change fpRA p L_seq η μ (Wg r ω) ω_r ∈ S_nbhd (Wg r ω); rw
            [fedProxRoundAgg_def]; refine (hConv _).sum_mem (fun k _ ↦ hp_nn k) hp_sum fun k _ ↦ ?_;
            have hl := ((hω ⟨r, hrT⟩).2 E le_rfl k); rwa [fedProxLocal_def, fg_upd p L_seq η μ W0 ω
            le_rfl hrT ω_r, update_self] at hl
      let g_sh : TrajectorySample D T E K Ξ × RS D E K Ξ → ℝ := (fun q ↦ f (fpRA p L_seq η μ (Wg r
        q.1) q.2) - f_star); have hf_pm : AEStronglyMeasurable g_sh (μ_T.prod ν) := ((aesm_sep
        hf_cont_U (hround_prod ⟨r, hrT⟩ (hWg_meas r hrT.le)) hstep_mem).sub aem_c)
      have hshift_int : Integrable g_sh (μ_T.prod ν) := by
        rw [integrable_prod_iff hf_pm]; refine ⟨hdesc_ae.mono fun _ hω ↦ hω.1.sub (ic f_star),
          ((hfr_int.sub (ic f_star)).add (ic C_const)).mono' hf_pm.norm.integral_prod_right'
          (hdesc_ae.mono fun ω hω ↦ ?_)⟩; rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
          norm_nonneg _), integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sub_nonneg.mpr
          (hf_low _))), integral_sub hω.1 (ic f_star), integral_const]; simp only [Measure.real,
          measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        have : 0 ≤ (η * (E : ℝ) / 3) * ‖∇ f (Wg r ω)‖ ^ 2 := by positivity
        change (∫ ω_r, f (fpRA p L_seq η μ (Wg r ω) ω_r) ∂ν) - f_star ≤ f (Wg r ω) - f_star +
          C_const; linarith [hω.2]
      have hf_pint := ((hshift_int.add (ic f_star)).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _));
        have hFub_r := (int_fubini (trajectoryMeasure_def T E Ξ P) ⟨r, hrT⟩ (Y := Wg r) (fun ω ω_r ↦
        fg_upd p L_seq η μ W0 ω le_rfl hrT ω_r) (ψ := fun W ω_r ↦ f (fpRA p L_seq η μ W ω_r))
        hf_pint); have hfr1_eq : (fun ω ↦ f (Wg (r + 1) ω)) = fun ω ↦ f (fpRA p L_seq η μ (Wg r ω)
        (ω ⟨r, hrT⟩)) := (funext fun ω ↦ congrArg f (fedProxGlobal_succ_of_lt p L_seq η μ W0 ω
        hrT)); have hfr1_int : Integrable (fun ω ↦ f (Wg (r + 1) ω)) μ_T := (hfr1_eq ▸ hFub_r.1)
      have hgrad_r_int : Integrable (fun ω ↦ ‖∇ f (Wg r ω)‖ ^ 2) μ_T := (((hfr_int.add (ic
        C_const)).sub (ic f_star)).div_const (η * (E : ℝ) / 3)).mono' (hg_meas ⟨r, hrT⟩)
        (hdesc_ae.mono fun ω hω ↦ by
            have hlow : f_star ≤ ∫ ω_r, f (fpRA p L_seq η μ (Wg r ω) ω_r) ∂ν := ((integral_mono_ae
              (ic f_star) hω.1 (ae_of_all _ fun _ ↦ hf_low _)).trans_eq' (by simp [Measure.real]));
              change ‖‖∇ f (Wg r ω)‖ ^ 2‖ ≤ (f (Wg r ω) + C_const - f_star) / (η * (E : ℝ) / 3)
            rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀' (by positivity)]; linarith [hω.2])
      have hExp_step : (∫ ω, f (Wg (r + 1) ω) ∂μ_T) ≤ C_const + 1 * (∫ ω, f (Wg r ω) ∂μ_T) + -(η *
        (E : ℝ) / 3) * (∫ ω, ‖∇ f (Wg r ω)‖ ^ 2 ∂μ_T) :=
        ((by rw [hfr1_eq, hFub_r.2] : (∫ ω, f (Wg (r + 1) ω) ∂μ_T) = _).trans_le (int_le_lin2
        hf_pint.integral_prod_left hfr_int hgrad_r_int (hdesc_ae.mono fun _ hω ↦ by linarith
        [hω.2]))); refine ⟨hfr1_int, fun j ↦ Fin.lastCases (by simpa using hgrad_r_int) (fun j' ↦
        hgr_int j') j, ?_⟩; rw [Fin.sum_univ_castSucc, Nat.cast_succ]; simp only [Fin.val_castSucc,
        Fin.val_last]; linarith
  obtain ⟨hfT_int, hgrad_all_int, htele⟩ := hInd T le_rfl; refine ⟨hgrad_all_int, ?_⟩; have hfT_low
    : f_star ≤ ∫ ω, f (Wg T ω) ∂μ_T := ((integral_mono_ae (ic f_star) hfT_int (ae_of_all _ fun _ ↦
    hf_low _)).trans_eq' (by simp [Measure.real])); have hT_pos : (0 : ℝ) < (T : ℝ) :=
    (Nat.cast_pos.mpr (by omega)); rw [show (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ f (Wg r.val ω)‖ ^ 2
    ∂μ_T = 3 / (η * (E : ℝ) * (T : ℝ)) * ((η * (E : ℝ) / 3) * ∑ r : Fin T, ∫ ω, ‖∇ f (Wg r.val ω)‖ ^
    2 ∂μ_T) by field_simp [hη.ne', hE_pos.ne', hT_pos.ne']]; refine (mul_le_mul_of_nonneg_left (show
    (η * (E : ℝ) / 3) * ∑ r : Fin T, ∫ ω, ‖∇ f (Wg r.val ω)‖ ^ 2 ∂μ_T ≤ (f W0 - f_star) + (T : ℝ) *
    C_const by linarith) (by positivity)).trans_eq ?_; simp only [C_const]; field_simp [hη.ne',
    hE_pos.ne', hT_pos.ne']; ring
/-- General nonconvex full-participation FedAvg stationarity bound on any real separable Borel
Hilbert space (`eq:generic_fedavg_bound_appendix`, `appendix.tex` line 945; `(4, 4, 6, 12)`). -/
theorem hilbert_fedavg_stationarity_bound (hσ : 0 ≤ σ_sq) (hη_step2 : 12 * η ^ 2 * L ^ 2 * (E : ℝ) *
  ((E : ℝ) - 1) ≤ 1) (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T, fedAvgGlobal p L_seq η
  W0 ω r.val ∈ B_set ∧ ∀ e ≤ E, ∀ k : Fin K, fedAvgLocal p L_seq η W0 ω r e k ∈ S_nbhd (fedAvgGlobal
  p L_seq η W0 ω r.val)) : (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
  (fedAvgGlobal p L_seq η W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧ (1 / (T : ℝ)) * ∑ r : Fin
  T, ∫ ω, ‖∇ (federatedGlobalObj p L_client) (fedAvgGlobal p L_seq η W0 ω r.val)‖ ^ 2
  ∂trajectoryMeasure T E Ξ P ≤ 4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T :
  ℝ)) + 4 * η * L * σ_sq * (∑ k : Fin K, p k ^ 2) + 6 * η ^ 2 * L ^ 2 * ((E : ℝ) - 1) * σ_sq + 12 *
  η ^ 2 * L ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * Γ_sq := by
  have hfp := hilbert_fedprox_stationarity_bound S_nbhd B_set W0 f_star hT hE hΞ hp_nn hp_sum hZ
    hContGrad hSelf hConv hS_bdd hf_low hL hη hUnbiased hSmooth hΓ hVar hHet hη_step1 le_rfl
    (by simpa only [add_zero] using hη_step2) (hTraj.mono fun ω hω r ↦ by
      simpa only [fedAvgGlobal_eq_fedProx_zero, fedAvgLocal_eq_fedProx_zero] using hω r)
  simp only [add_zero] at hfp; refine ⟨fun r ↦
    (by simpa only [fedAvgGlobal_eq_fedProx_zero] using hfp.1 r), ?_⟩; simp_rw
    [fedAvgGlobal_eq_fedProx_zero]; have hF0 := (sub_nonneg.mpr (hf_low W0)); have hE1 : 0 ≤ (E : ℝ)
    - 1 := (sub_nonneg.mpr (Nat.one_le_cast.mpr hE)); have hP2 : 0 ≤ ∑ k : Fin K, p k ^ 2 :=
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _); have h1 := (div_le_div_of_nonneg_right (show 3 * (fgO
    p L_client W0 - f_star) ≤ 4 * (fgO p L_client W0 - f_star) by linarith)
    (by positivity : 0 ≤ η * E * T)); linarith [hfp.2,
    (by positivity : 0 ≤ η * L * σ_sq * ∑ k : Fin K, p k ^ 2),
    (by positivity : 0 ≤ η ^ 2 * L ^ 2 * ((E : ℝ) - 1) * σ_sq),
    (by positivity : 0 ≤ η ^ 2 * L ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * Γ_sq)]
end GeneralBounds
/-- Specialized nonconvex full-participation FedProx stationarity bound (`appendix.tex`, lines
1051–1053 & 1285–1289), with mini-batch variance `G² / Ξ` and heterogeneity `4 G² 𝓗_TV`. -/
theorem hilbert_fedprox_ssm_stationarity_bound (hG : 0 ≤ G) (hμ : 0 ≤ μ) (hGradBdd : ∀ W_r ∈ B_set,
  ∀ U ∈ S_nbhd W_r, ∀ ξ ∈ Z, ‖∇ (fun V ↦ L_seq V ξ) U‖ ≤ G) (hη_step1 : η * (E : ℝ) * L ≤ 1 / 2)
  (hη_step2 : 12 * η ^ 2 * (L + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1) (hTraj : ∀ᵐ ω
  ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T, fedProxGlobal p L_seq η μ W0 ω r.val ∈ B_set ∧ ∀ e ≤ E, ∀
  k : Fin K, fedProxLocal p L_seq η μ W0 ω r e k ∈ S_nbhd (fedProxGlobal p L_seq η μ W0 ω r.val)) :
  (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client) (fedProxGlobal p L_seq η μ W0
  ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧ (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇
  (federatedGlobalObj p L_client) (fedProxGlobal p L_seq η μ W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E
  Ξ P ≤ 3 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) + 3 * η * L * G ^
  2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) + 3 * η ^ 2 * (L + μ) ^ 2 * ((E : ℝ) - 1) * G ^ 2 / (Ξ : ℝ) +
  24 * η ^ 2 * (L + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G ^ 2 * heterogeneityTV p P := by
  obtain ⟨hΓ, hV, hH⟩ := ssm_var_het S_nbhd B_set hΞ hp_nn hp_sum hZ hSelf hG hUnbiased hGradBdd;
    have hres := (hilbert_fedprox_stationarity_bound S_nbhd B_set W0 f_star hT hE hΞ hp_nn hp_sum hZ
    hContGrad hSelf hConv hS_bdd hf_low hL hη hUnbiased hSmooth hΓ hV hH hη_step1 hμ hη_step2
    hTraj); exact ⟨hres.1, hres.2.trans_eq (by ring)⟩
/-- Specialized full-participation FedAvg stationarity bound (`thm:fedavg_ssm_convergence`,
`appendix.tex` lines 934–937), with mini-batch variance `G² / Ξ` and heterogeneity `4 G² 𝓗_TV`. -/
theorem hilbert_fedavg_ssm_stationarity_bound (hG : 0 ≤ G) (hGradBdd : ∀ W_r ∈ B_set, ∀ U ∈ S_nbhd
  W_r, ∀ ξ ∈ Z, ‖∇ (fun V ↦ L_seq V ξ) U‖ ≤ G) (hη_step1 : η * (E : ℝ) * L ≤ 1 / 2) (hη_step2 : 12 *
  η ^ 2 * L ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1) (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin
  T, fedAvgGlobal p L_seq η W0 ω r.val ∈ B_set ∧ ∀ e ≤ E, ∀ k : Fin K, fedAvgLocal p L_seq η W0 ω r
  e k ∈ S_nbhd (fedAvgGlobal p L_seq η W0 ω r.val)) : (∀ r : Fin T, Integrable (fun ω ↦ ‖∇
  (federatedGlobalObj p L_client) (fedAvgGlobal p L_seq η W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ
  P)) ∧ (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client) (fedAvgGlobal p L_seq η
  W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E Ξ P ≤ 4 * (federatedGlobalObj p L_client W0 - f_star) / (η
  * (E : ℝ) * (T : ℝ)) + 4 * η * L * G ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) + 6 * η ^ 2 * L ^ 2 *
  ((E : ℝ) - 1) * G ^ 2 / (Ξ : ℝ) + 48 * η ^ 2 * L ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G ^ 2 *
  heterogeneityTV p P := by
  obtain ⟨hΓ, hV, hH⟩ := ssm_var_het S_nbhd B_set hΞ hp_nn hp_sum hZ hSelf hG hUnbiased hGradBdd;
    have hres := (hilbert_fedavg_stationarity_bound S_nbhd B_set W0 f_star hT hE hΞ hp_nn hp_sum hZ
    hContGrad hSelf hConv hS_bdd hf_low hL hη hUnbiased hSmooth hΓ hV hH hη_step1 (by positivity)
    hη_step2 hTraj); exact ⟨hres.1, hres.2.trans_eq (by ring)⟩
end MultiRound
end Papers.arxiv_2610_02659
