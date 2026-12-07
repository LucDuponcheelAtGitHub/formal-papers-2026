module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.ProfileScore

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Profile Score Asymptotic Linearity, Observed Information, and Positive-Part Limit

Asymptotic linear representation of the restricted estimator `θ0_hat`, entrywise and sup-norm
convergence of the observed Fisher information matrix `obsInfoMatrix / n →_P fisherInfoMatrix`,
observed profile information limit `J_n(θ0_hat) / n →_P j_eff`, positivity `P(J_n > 0) → 1`,
studentized profile score CLT `Z_n = U_n / √J_n →_d N(0, 1)`, and
asymptotic equivalence `T - [Z_n]_+^2 = o_P(1)`.

## Source correspondence

* Section 2.1 and
  Appendix B.4 in `main.tex`
  (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

private abbrev P0 {m p : ℕ} (M : MakehamModel m p) (n : ℕ) := poissonExperiment M n 0 M.theta0
private abbrev Ep (p : ℕ) := EuclideanSpace ℝ (Fin p)
private abbrev toCLM {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Ep k →L[ℝ] Ep k :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A

private lemma contDiffAt_eventually_differentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    {k : WithTop ℕ∞} (hk : 1 ≤ k) (hc : ContDiffAt ℝ k f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  let ⟨_, hU, hUc⟩ := (hc.of_le hk).contDiffOn le_rfl (by simp)
  let ⟨_, hV_sub, hV_open, hx_V⟩ := mem_nhds_iff.mp hU
  eventually_of_mem (hV_open.mem_nhds hx_V) fun _ hy ↦
    ((hUc.mono hV_sub).contDiffAt (hV_open.mem_nhds hy)).differentiableAt one_ne_zero

private lemma contDiffAt_gradient_h {m p : ℕ} (M : MakehamModel m p) (i : Fin m) {k : ℕ}
    {θ : Ep p} (hcont : ContDiffAt ℝ (k + 1) (M.h i) θ) : ContDiffAt ℝ k (gradient (M.h i)) θ :=
  (((InnerProductSpace.toDual ℝ (Ep p)).symm.toContinuousLinearMap.contDiff.contDiffAt).comp θ
    (hcont.fderiv_right (m := (k : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq
    ((contDiffAt_eventually_differentiableAt le_add_self hcont).mono fun _ hφ ↦
      hφ.hasFDerivAt.hasGradientAt.gradient)

/-! ### 3. Asymptotic Linear Representation and Profile Score / Information Convergence -/

section ProfileAsymptotics

open scoped Matrix.Norms.Elementwise

variable {m p : ℕ}

private def TendstoInProb (M : MakehamModel m p) {α : Type*} [PseudoMetricSpace α]
    (X : ℕ → (Fin m → ℕ) → α) (c : α) : Prop :=
  ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P0 M n).real {d : Fin m → ℕ | ε ≤ dist (X n d) c}) atTop (𝓝 0)

private def IsTight (M : MakehamModel m p) (X : ℕ → (Fin m → ℕ) → ℝ) : Prop :=
  ∀ δ > 0, ∃ K > 0, ∀ᶠ n in atTop, (P0 M n).real {d | K ≤ X n d} < δ

private lemma tendsto_zero_of_forall_eventually_lt {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, f n < δ) : Tendsto f atTop (𝓝 0) :=
  Metric.tendsto_atTop.mpr fun δ hδ ↦ let ⟨N, hN⟩ := (hf δ hδ).exists_forall_of_atTop
  ⟨N, fun n hn ↦ by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn n)]; exact hN n hn⟩

private lemma tendsto_finset_sum {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {c : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s' ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s')).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_union_two {M : MakehamModel m p} {A B E : ℕ → Set (Fin m → ℕ)}
    (hA : Tendsto (fun n ↦ (P0 M n).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (P0 M n).real (B n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, E n ⊆ A n ∪ B n) : Tendsto (fun n ↦ (P0 M n).real (E n)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hsub.mono fun _ hn ↦
    (measureReal_mono hn).trans (measureReal_union_le _ _)) (by simpa using hA.add hB)

private lemma tendstoInProb_const (M : MakehamModel m p) {α : Type*} [PseudoMetricSpace α]
    (c : α) : TendstoInProb M (fun _ _ ↦ c) c := fun _ hε ↦ tendsto_const_nhds.congr fun _ ↦ by
  rw [show {d : Fin m → ℕ | _ ≤ dist c c} = ∅ from by ext _; simp [hε.not_ge], measureReal_empty]

private lemma tendstoInProb_congr' {M : MakehamModel m p} {α : Type*} [PseudoMetricSpace α]
    {X Y : ℕ → (Fin m → ℕ) → α} {c : α} (hev : ∀ᶠ n in atTop, ∀ d, X n d = Y n d)
    (hX : TendstoInProb M X c) : TendstoInProb M Y c := fun ε hε ↦
  (hX ε hε).congr' (hev.mono fun _ hn ↦ by congr 1; ext d; simp [hn d])

private lemma tendstoInProb_comp_continuousAt {M : MakehamModel m p} {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β} {X : ℕ → (Fin m → ℕ) → α} {c : α}
    (hf : ContinuousAt f c) (hX : TendstoInProb M X c) :
    TendstoInProb M (fun n d ↦ f (X n d)) (f c) := fun ε hε ↦
  let ⟨δ, hδ, hm⟩ := Metric.continuousAt_iff.mp hf ε hε
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun _ ↦
    measureReal_mono fun _ hd ↦ by_contra fun hlt ↦ (hm (lt_of_not_ge hlt)).not_ge hd) (hX δ hδ)

private lemma tendstoInProb_add {M : MakehamModel m p} {E : Type*} [NormedAddCommGroup E]
    {X Y : ℕ → (Fin m → ℕ) → E} {a b : E} (hX : TendstoInProb M X a) (hY : TendstoInProb M Y b) :
    TendstoInProb M (fun n d ↦ X n d + Y n d) (a + b) := fun ε hε ↦
  tendsto_union_two (hX (ε / 2) (by positivity)) (hY (ε / 2) (by positivity))
    (Eventually.of_forall fun n d hd ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢
      by_contra! hlt; linarith [dist_add_add_le (X n d) (Y n d) a b])

private lemma tendstoInProb_sub {M : MakehamModel m p} {E : Type*} [NormedAddCommGroup E]
    {X Y : ℕ → (Fin m → ℕ) → E} {a b : E} (hX : TendstoInProb M X a) (hY : TendstoInProb M Y b) :
    TendstoInProb M (fun n d ↦ X n d - Y n d) (a - b) := by
  simpa only [sub_eq_add_neg] using
    tendstoInProb_add hX (tendstoInProb_comp_continuousAt continuous_neg.continuousAt hY)

private lemma tendstoInProb_zero_of_tight_bound {M : MakehamModel m p}
    {f g h : ℕ → (Fin m → ℕ) → ℝ} (hg_tight : IsTight M g)
    (hh_zero : ∀ ε > 0, Tendsto (fun n ↦ (P0 M n).real {d | ε ≤ h n d}) atTop (𝓝 0))
    (hg_nn : ∀ n d, 0 ≤ g n d) (hbound : ∀ n d, |f n d| ≤ h n d * g n d) :
    TendstoInProb M f 0 := fun ε hε ↦
  tendsto_zero_of_forall_eventually_lt (fun _ ↦ measureReal_nonneg) fun η hη ↦ by
    obtain ⟨K, hK, hev_g⟩ := hg_tight (η / 2) (by positivity)
    filter_upwards [hev_g, (hh_zero (ε / K) (by positivity)).eventually
      (gt_mem_nhds (by positivity : 0 < η / 2))] with n hg hh
    refine (measureReal_mono fun d hd ↦ ?_).trans_lt ((measureReal_union_le (μ := P0 M n)
      {d | K ≤ g n d} {d | ε / K ≤ h n d}).trans_lt ((add_lt_add hg hh).trans_eq (add_halves η)))
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero] at hd ⊢; by_contra! hlt
    rcases le_or_gt (h n d) 0 with hh' | _
    · nlinarith [hg_nn n d, hbound n d]
    · nlinarith [hg_nn n d, hbound n d, div_mul_cancel₀ ε hK.ne', hK]

private lemma tight_norm_of_tendstoInProb {M : MakehamModel m p} {E : Type*}
    [NormedAddCommGroup E] {X : ℕ → (Fin m → ℕ) → E} {c : E} (hX : TendstoInProb M X c) :
    IsTight M (fun n d ↦ ‖X n d‖) :=
  fun _ hδ ↦ ⟨‖c‖ + 1, by positivity, ((hX 1 zero_lt_one).eventually (gt_mem_nhds hδ)).mono
    fun n hn ↦ (measureReal_mono fun d hd ↦ by
      simp only [Set.mem_ofPred_eq] at hd ⊢
      rw [dist_eq_norm]; linarith [norm_sub_norm_le (X n d) c]).trans_lt hn⟩

private lemma tight_abs_inner_of_tight_norm {M : MakehamModel m p} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) {X : ℕ → (Fin m → ℕ) → E}
    (hX : IsTight M (fun n d ↦ ‖X n d‖)) : IsTight M (fun n d ↦ |⟪v, X n d⟫|) := fun δ hδ ↦
  let ⟨K, hK, hev⟩ := hX δ hδ
  ⟨(‖v‖ + 1) * K, by positivity, hev.mono fun n hn ↦ (measureReal_mono fun d hd ↦ by
    simp only [Set.mem_ofPred_eq] at hd ⊢; by_contra! hlt
    nlinarith [abs_real_inner_le_norm v (X n d), norm_nonneg v, hK]).trans_lt hn⟩

private lemma tendstoInProb_mul {M : MakehamModel m p} {X Y : ℕ → (Fin m → ℕ) → ℝ} {a b : ℝ}
    (hX : TendstoInProb M X a) (hY : TendstoInProb M Y b) :
    TendstoInProb M (fun n d ↦ X n d * Y n d) (a * b) := fun ε hε ↦ by
  have h1 := tendstoInProb_zero_of_tight_bound (tight_norm_of_tendstoInProb hY)
    (fun η hη ↦ by simpa only [Real.dist_eq] using hX η hη) (fun _ _ ↦ norm_nonneg _)
    fun _ _ ↦ by rw [abs_mul, Real.norm_eq_abs]
  have h2 : TendstoInProb M (fun n d ↦ a * (Y n d - b)) 0 := by
    simpa only [sub_self, mul_zero] using tendstoInProb_comp_continuousAt
      (f := fun y : ℝ ↦ a * (y - b)) ((continuousAt_id.sub continuousAt_const).const_mul a) hY
  refine ((tendstoInProb_add h1 h2) ε (by simpa only [add_zero] using hε)).congr fun _ ↦ ?_
  congr 1; ext d; simp only [Set.mem_ofPred_eq, Real.dist_eq, add_zero, sub_zero]
  rw [show X _ d * Y _ d - a * b = (X _ d - a) * Y _ d + a * (Y _ d - b) from by ring]

private lemma tendstoInProb_div {M : MakehamModel m p} {X Y : ℕ → (Fin m → ℕ) → ℝ} {a b : ℝ}
    (hX : TendstoInProb M X a) (hY : TendstoInProb M Y b) (hb : b ≠ 0) :
    TendstoInProb M (fun n d ↦ X n d / Y n d) (a / b) := by
  simpa only [div_eq_mul_inv] using
    tendstoInProb_mul hX (tendstoInProb_comp_continuousAt (continuousAt_inv₀ hb) hY)

private lemma tendstoInProb_finset_sum {M : MakehamModel m p} {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {X : ι → ℕ → (Fin m → ℕ) → E} {c : ι → E}
    (hX : ∀ i ∈ s, TendstoInProb M (X i) (c i)) :
    TendstoInProb M (fun n d ↦ ∑ i ∈ s, X i n d) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInProb_const M (0 : E)
  | @insert a s' ha ih =>
    simpa only [Finset.sum_insert ha] using tendstoInProb_add
      (hX a (Finset.mem_insert_self a s')) (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

private lemma norm_consVec_zero_eq (t : Ep p) : ‖consVec (0 : ℝ) t‖ = ‖t‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (consVec 0 t)), ← Real.sqrt_sq (norm_nonneg t),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

private lemma tendsto_prob_not_mem_paramSet (M : MakehamModel m p)
    (hint : M.theta0 ∈ interior M.paramSet) {t_hat : ℕ → (Fin m → ℕ) → Ep p}
    (ht : IsTight M (fun n d ↦ ‖t_hat n d‖)) : Tendsto (fun n ↦ (P0 M n).real
      {d | M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • t_hat n d ∉ M.paramSet}) atTop (𝓝 0) :=
  tendsto_zero_of_forall_eventually_lt (fun _ ↦ measureReal_nonneg) fun δ hδ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨K, _, hev_t⟩ := ht δ hδ
    have hev_r := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hr).eventually (Filter.eventually_gt_atTop K)
    filter_upwards [eventually_ge_atTop 1, hev_t, hev_r] with n hn1 htn hKr
    refine (measureReal_mono fun d hd ↦ ?_).trans_lt htn
    simp only [Set.mem_ofPred_eq] at hd ⊢; by_contra! hlt; apply hd (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← div_eq_inv_mul,
      div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))]
    exact hlt.trans (by dsimp only [Function.comp_apply] at hKr; linarith)

/-- **Asymptotic linear representation of the restricted MLE**:
`√n (θ0_hat - θ_0) - I_{θθ}^{-1} S_{θ,n} →_P 0` under `AssumptionsA1toA4`. -/
theorem theta0_hat_sub_theta0_asymptotic_linear (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ ‖Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (tailVec (normScore M n d))‖})
      atTop (𝓝 0) := by
  have hh_pos := hA.h_theta0_pos; have hcont := hA.h_contDiff
  have hIθ := infoThetaTheta_posDef M hA.fisherInfo_posDef
  obtain ⟨c, _, hc_le⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef hIθ
  let t_hat (n : ℕ) (d : Fin m → ℕ) := Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0)
  let t0 (n : ℕ) (d : Fin m → ℕ) := quadProfileMinimizer M n d 0
  have ht0_tight : IsTight M (fun n d ↦ ‖t0 n d‖) := fun _ hδ ↦ quadProfileMinimizer_tight M
    hh_pos (fun _ hδ' ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ by
      rwa [show {d : Fin m → ℕ | (1 : ℝ) ≤ |(0 : ℝ)|} = ∅ from by ext _; simp,
        measureReal_empty]⟩) hδ
  let δ := (c / 2) * ε ^ 2
  have hL0 := tendsto_lan_at_tight_sequence M hh_pos hcont
    (w_hat := fun n d ↦ consVec 0 (t0 n d)) (fun δ' hδ' ↦ by
      obtain ⟨K, hK, hev⟩ := ht0_tight δ' hδ'
      exact ⟨K, hK, hev.mono fun _ hn ↦ by simpa only [norm_consVec_zero_eq] using hn⟩)
    (by positivity : 0 < δ / 3)
  have hLhat := tendsto_lan_at_tight_sequence M hh_pos hcont
    (w_hat := fun n d ↦ consVec 0 (t_hat n d))
    (fun _ ↦ theta0_hat_scaled_tight M hA) (by positivity : 0 < δ / 3)
  simp only [consVec_zero, tailVec_consVec, zero_div] at hL0 hLhat
  refine tendsto_union_two (tendsto_union_two hL0 hLhat (Eventually.of_forall fun _ ↦ Subset.rfl))
    (tendsto_union_two (tendsto_prob_not_mem_paramSet M hA.theta0_mem_interior ht0_tight)
      (hA.θ0_hat_approxMax (δ / 3) (by positivity)) (Eventually.of_forall fun _ ↦ Subset.rfl))
    (eventually_ge_atTop 1 |>.mono fun n hn d hd ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
  have h1 : δ ≤ lanQuad M n d (consVec 0 (t0 n d)) - lanQuad M n d (consVec 0 (t_hat n d)) := by
    have hq := quadProfileMinimizer_sub_opt M n d hIθ 0 (t_hat n d)
    have hpos := hc_le (t_hat n d - t0 n d)
    have hsq : δ ≤ (c / 2) * ‖t_hat n d - t0 n d‖ ^ 2 := by
      dsimp only [δ]; rw [show toCLM (infoThetaTheta M)⁻¹ (tailVec (normScore M n d)) = t0 n d by
        simp [t0, quadProfileMinimizer_def]] at hd
      nlinarith [pow_le_pow_left₀ hε.le hd 2]
    change _ = _ - (1 / 2) * ⟪t_hat n d - t0 n d, toCLM (infoThetaTheta M) (t_hat n d - t0 n d)⟫
      at hq; linarith
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [show M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • t_hat n d = θ0_hat n d by
    simp [t_hat, smul_smul, inv_mul_cancel₀ hs]] at hlt
  linarith [(abs_lt.mp hlt.1.1).1, (abs_lt.mp hlt.1.2).2, hlt.2.2 _ hlt.2.1]

/-- **Profile score asymptotic equivalence**:
`n^{-1/2} U_n(θ0_hat) - W_n →_P 0` under `AssumptionsA1toA4`. -/
theorem inv_sqrt_mul_profileScore_sub_efficientScore_tendstoInMeasure (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |(Real.sqrt (n : ℝ))⁻¹ * profileScore M n d (θ0_hat n d) -
        efficientScore M n d|}) atTop (𝓝 0) := by
  have hh_pos := hA.h_theta0_pos; obtain ⟨U, hU_nhds, hU_cont⟩ := hA.h_contDiff
  let t_hat (n : ℕ) (d : Fin m → ℕ) := Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0)
  let Y (i : Fin m) (n : ℕ) (d : Fin m → ℕ) :=
    ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)
  have ht_tight : IsTight M (fun n d ↦ ‖t_hat n d‖) := fun _ hδ ↦
    let ⟨C, hC, hev⟩ := theta0_hat_rate_sqrt_n M hA hδ; ⟨C, hC, hev.mono fun _ hn ↦ by
      simpa [t_hat, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), dist_eq_norm] using hn⟩
  have hY_tight (i : Fin m) : IsTight M (fun n d ↦ |Y i n d|) := fun _ hδ ↦
    let ⟨R, hR, hev⟩ := resid_norm_tight hh_pos hδ
    ⟨R, hR, hev.mono fun _ hn ↦ (measureReal_mono fun d hd ↦ (Set.mem_ofPred_eq.mp hd).trans
      (Finset.single_le_sum (f := fun j ↦ |Y j _ d|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i))).trans_lt hn⟩
  have hθ_prob : TendstoInProb M θ0_hat M.theta0 := fun _ hδ ↦ theta0_hat_consistent hA hδ
  have hdiff₀ (i : Fin m) : DifferentiableAt ℝ (M.h i) M.theta0 :=
    ((hU_cont i).contDiffAt hU_nhds).differentiableAt (by simp)
  have htay (i : Fin m) : TendstoInProb M (fun n d ↦ Real.sqrt (n : ℝ) *
      (M.h i (θ0_hat n d) - M.h i M.theta0) - ⟪gradH M i, t_hat n d⟫) 0 := fun η hη ↦
    tendsto_zero_of_forall_eventually_lt (fun _ ↦ measureReal_nonneg) fun γ hγ ↦ by
      obtain ⟨K, hK, hev_t⟩ := ht_tight (γ / 2) (by positivity)
      have hfd : HasFDerivAt (M.h i) (InnerProductSpace.toDual ℝ (Ep p) (gradH M i)) M.theta0 :=
        by rw [gradH_def]; exact (hdiff₀ i).hasGradientAt.hasFDerivAt
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp hfd.isLittleO (by positivity : 0 < η / K))
      filter_upwards [hev_t, (theta0_hat_consistent hA hr).eventually
        (gt_mem_nhds (by positivity : 0 < γ / 2))] with n ht_n hθ_n
      refine (measureReal_mono fun d hd ↦ ?_).trans_lt ((measureReal_union_le (μ := P0 M n)
        {d | K ≤ ‖t_hat n d‖} {d | r ≤ dist (θ0_hat n d) M.theta0}).trans_lt
        ((add_lt_add ht_n hθ_n).trans_eq (add_halves γ)))
      simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero] at hd ⊢; by_contra! hlt
      have hb := mul_le_mul_of_nonneg_left (hball (by simpa [Metric.mem_ball] using hlt.2))
        (Real.sqrt_nonneg (n : ℝ))
      simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at hb
      have hnorm : Real.sqrt (n : ℝ) * ‖θ0_hat n d - M.theta0‖ = ‖t_hat n d‖ := by
        dsimp only [t_hat]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_left_comm, hnorm] at hb
      rw [show Real.sqrt (n : ℝ) * (M.h i (θ0_hat n d) - M.h i M.theta0) -
          ⟪gradH M i, t_hat n d⟫ = Real.sqrt (n : ℝ) *
          (M.h i (θ0_hat n d) - M.h i M.theta0 - ⟪gradH M i, θ0_hat n d - M.theta0⟫) by
        dsimp only [t_hat]; rw [inner_smul_right]; ring,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hd
      have hmul : (η / K) * ‖t_hat n d‖ < (η / K) * K :=
        mul_lt_mul_of_pos_left hlt.1 (by positivity)
      rw [div_mul_cancel₀ _ hK.ne'] at hmul; linarith
  have hinv_prob (i : Fin m) : TendstoInProb M (fun n d ↦ (M.h i (θ0_hat n d))⁻¹)
      (M.h i M.theta0)⁻¹ := tendstoInProb_comp_continuousAt (f := fun θ ↦ (M.h i θ)⁻¹)
    ((continuousAt_inv₀ (hh_pos i).ne').comp (hdiff₀ i).continuousAt) hθ_prob
  have hinv_diff (i : Fin m) :
      TendstoInProb M (fun n d ↦ (M.h i (θ0_hat n d))⁻¹ - (M.h i M.theta0)⁻¹) 0 := by
    simpa only [sub_self] using
      tendstoInProb_sub (hinv_prob i) (tendstoInProb_const M (M.h i M.theta0)⁻¹)
  have heach (i : Fin m) : TendstoInProb M (fun n d ↦
      ((d i : ℝ) / M.h i (θ0_hat n d) - (n : ℝ) * M.eBar i) / Real.sqrt (n : ℝ) -
      (Y i n d / M.h i M.theta0 - (M.eBar i / M.h i M.theta0) * ⟪gradH M i, t_hat n d⟫)) 0 := by
    have ht1 := tendstoInProb_zero_of_tight_bound (hY_tight i)
      (fun η hη ↦ by simpa [Real.dist_eq] using hinv_diff i η hη) (fun _ _ ↦ abs_nonneg _)
      fun _ _ ↦ by rw [abs_mul, mul_comm]
    have ht3' := tendstoInProb_zero_of_tight_bound
      (tight_abs_inner_of_tight_norm (gradH M i) ht_tight)
      (fun η hη ↦ by simpa only [Real.dist_eq, sub_zero] using hinv_diff i η hη)
      (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by rw [abs_mul]
    have ht23 := tendstoInProb_comp_continuousAt (f := fun x : ℝ ↦ M.eBar i * x)
      (continuousAt_const.mul continuousAt_id) <| by
        simpa only [zero_mul, add_zero] using
          tendstoInProb_add (tendstoInProb_mul (htay i) (hinv_prob i)) ht3'
    rw [mul_zero] at ht23
    refine tendstoInProb_congr' (eventually_ge_atTop 1 |>.mono fun n hn d ↦ ?_)
      (by simpa only [sub_zero] using tendstoInProb_sub ht1 ht23)
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have ha : M.h i (θ0_hat n d) ≠ 0 := by simpa only [totalHazard_zero] using
      (hA.hazard_pos ⟨le_rfl, M.kappaBar_pos.le⟩ (hA.θ0_hat_mem n d) i).ne'
    dsimp only [Y]; field_simp [hs, ha, (hh_pos i).ne']; ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hlin := tendstoInProb_zero_of_tight_bound
    (f := fun n d ↦ ⟪infoThetaKappa M, t_hat n d⟫ -
      ⟪toCLM (infoThetaTheta M)⁻¹ (infoThetaKappa M), tailVec (normScore M n d)⟫)
    (g := fun _ _ ↦ ‖infoThetaKappa M‖)
    (fun _ hδ ↦ ⟨‖infoThetaKappa M‖ + 1, by positivity, Eventually.of_forall fun _ ↦ by
      rwa [show {d : Fin m → ℕ | ‖infoThetaKappa M‖ + 1 ≤ ‖infoThetaKappa M‖} = ∅ from by
        ext _; simp, measureReal_empty]⟩)
    (fun η hη ↦ by simpa only [dist_eq_norm, sub_zero] using
      theta0_hat_sub_theta0_asymptotic_linear M hA hη) (fun _ _ ↦ norm_nonneg _) fun n d ↦ by
    have hsymm : ((infoThetaTheta M)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (infoThetaTheta_isSymm M).eq]
    have hcomm : ⟪infoThetaKappa M, toCLM (infoThetaTheta M)⁻¹ (tailVec (normScore M n d))⟫ =
        ⟪toCLM (infoThetaTheta M)⁻¹ (infoThetaKappa M), tailVec (normScore M n d)⟫ := by
      simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [← congrFun (congrFun hsymm.eq j) k, Matrix.transpose_apply]; ring
    rw [← hcomm, ← inner_sub_right, mul_comm]; exact abs_real_inner_le_norm _ _
  have hsub := tendstoInProb_sub (tendstoInProb_finset_sum Finset.univ fun i _ ↦ heach i) hlin
  simp only [Finset.sum_const_zero, sub_zero] at hsub
  have hfin : TendstoInProb M (fun n d ↦
      (Real.sqrt (n : ℝ))⁻¹ * profileScore M n d (θ0_hat n d) - efficientScore M n d) 0 := by
    refine tendstoInProb_congr' (eventually_ge_atTop 1 |>.mono fun n _ d ↦ ?_) hsub
    have hns : (Real.sqrt (n : ℝ))⁻¹ * profileScore M n d (θ0_hat n d) = ∑ i : Fin m,
        ((d i : ℝ) / M.h i (θ0_hat n d) - (n : ℝ) * M.eBar i) / Real.sqrt (n : ℝ) := by
      rw [profileScore_def, kappaScore_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [totalHazard_zero]; ring
    have hscore0 : ∑ i : Fin m, Y i n d / M.h i M.theta0 = normScore M n d 0 := by
      rw [normScore_def, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Y, smul_eq_mul, scoreBasis_zero]; ring
    have hitk : ∑ i : Fin m, (M.eBar i / M.h i M.theta0) * ⟪gradH M i, t_hat n d⟫ =
        ⟪infoThetaKappa M, t_hat n d⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, infoThetaKappa_apply,
        fisherInfoMatrix_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, scoreBasis_succ, scoreBasis_zero, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hns, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hscore0, hitk, efficientScore_def]
    ring
  simpa only [TendstoInProb, Real.dist_eq, sub_zero] using hfin ε hε

private lemma continuousAt_grad_h_coord (M : MakehamModel m p) (i : Fin m)
    (hcont3 : ContDiffAt ℝ 3 (M.h i) M.theta0) (j : Fin p) :
    ContinuousAt (fun θ ↦ gradient (M.h i) θ j) M.theta0 :=
  ((PiLp.proj 2 (fun _ : Fin p ↦ ℝ) j : Ep p →L[ℝ] ℝ).continuous.continuousAt).comp
    (contDiffAt_gradient_h M i (k := 2) hcont3).continuousAt

private lemma continuousAt_hessH (M : MakehamModel m p) (i : Fin m)
    (hcont3 : ContDiffAt ℝ 3 (M.h i) M.theta0) (j k : Fin p) :
    ContinuousAt (fun θ ↦ hessH M i θ j k) M.theta0 := by
  have hc2 : ContDiffAt ℝ 2 (fun φ ↦ gradient (M.h i) φ j) M.theta0 :=
    ((PiLp.proj 2 (fun _ : Fin p ↦ ℝ) j : Ep p →L[ℝ] ℝ).contDiff.contDiffAt.comp M.theta0
      (contDiffAt_gradient_h M i hcont3)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ) : Ep p)
    ).contDiff.contDiffAt.comp M.theta0 (hc2.fderiv_right (m := 1) (by norm_num))
    ).continuousAt.congr (Eventually.of_forall fun θ ↦ (hessH_apply M i θ j k).symm)

private lemma fisherInfoMatrix_entry (M : MakehamModel m p) (a b : Fin (p + 1)) :
    fisherInfoMatrix M a b = ∑ i : Fin m,
      (M.eBar i / M.h i M.theta0) * (scoreBasis M i a * scoreBasis M i b) := by
  rw [fisherInfoMatrix_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- **Entrywise convergence of observed information**:
`(n : ℝ)⁻¹ * obsInfoMatrix M n d (θ0_hat n d) a b →_P fisherInfoMatrix M a b`. -/
theorem inv_nat_smul_obsInfoMatrix_entry_tendstoInMeasure (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) (a b : Fin (p + 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |(n : ℝ)⁻¹ * obsInfoMatrix M n d (θ0_hat n d) a b -
        fisherInfoMatrix M a b|}) atTop (𝓝 0) := by
  have hh_pos := hA.h_theta0_pos; obtain ⟨U, hU_nhds, hU_cont⟩ := hA.h_contDiff
  have hcont3 (i : Fin m) : ContDiffAt ℝ 3 (M.h i) M.theta0 := (hU_cont i).contDiffAt hU_nhds
  have hθ_prob : TendstoInProb M θ0_hat M.theta0 := fun _ hδ ↦ theta0_hat_consistent hA hδ
  have hrate (i : Fin m) : TendstoInProb M (fun n d ↦ (d i : ℝ) / (n : ℝ))
      (M.eBar i * M.h i M.theta0) := fun _ hδ ↦ by
    have h := poissonCount_div_sub_rate_tendstoInMeasure M
      (fun j ↦ by rw [totalHazard_zero]; exact (hh_pos j).le) i hδ
    rw [totalHazard_zero] at h; simpa only [Real.dist_eq] using h
  have hh_cont (i : Fin m) : ContinuousAt (M.h i) M.theta0 := (hcont3 i).continuousAt
  have hq₁ (i : Fin m) : TendstoInProb M (fun n d ↦
      ((d i : ℝ) / (n : ℝ)) / (M.h i (θ0_hat n d)) ^ 2) (M.eBar i / M.h i M.theta0) := by
    rw [show M.eBar i / M.h i M.theta0 = M.eBar i * M.h i M.theta0 / (M.h i M.theta0) ^ 2 by
      field_simp [(hh_pos i).ne']]
    exact tendstoInProb_div (hrate i) (tendstoInProb_comp_continuousAt
      (f := fun θ ↦ (M.h i θ) ^ 2) ((hh_cont i).pow 2) hθ_prob) (sq_pos_of_pos (hh_pos i)).ne'
  have hg_prob (i : Fin m) (j : Fin p) :
      TendstoInProb M (fun n d ↦ gradient (M.h i) (θ0_hat n d) j) (gradH M i j) := by
    rw [gradH_def]; exact tendstoInProb_comp_continuousAt (f := fun θ ↦ gradient (M.h i) θ j)
      (continuousAt_grad_h_coord M i (hcont3 i) j) hθ_prob
  have hq₂ (i : Fin m) (j : Fin p) := tendstoInProb_mul (hq₁ i) (hg_prob i j)
  have hdiv_sum {X : ℕ → (Fin m → ℕ) → ℝ} {Y : Fin m → ℕ → (Fin m → ℕ) → ℝ} {c : Fin m → ℝ}
      (hY : ∀ i, TendstoInProb M (Y i) (c i)) {t : ℝ} (ht : (∑ i : Fin m, c i) = t)
      (heq : ∀ n ≥ 1, ∀ d, (∑ i : Fin m, Y i n d) = (n : ℝ)⁻¹ * X n d) :
      TendstoInProb M (fun n d ↦ (n : ℝ)⁻¹ * X n d) t :=
    tendstoInProb_congr' (eventually_ge_atTop 1 |>.mono fun n hn d ↦ heq n hn d)
      (ht ▸ tendstoInProb_finset_sum Finset.univ fun i _ ↦ hY i)
  have hθκ (k : Fin p) : TendstoInProb M (fun n d ↦
      (n : ℝ)⁻¹ * obsInfoThetaKappa M n d (θ0_hat n d) k) (fisherInfoMatrix M 0 k.succ) :=
    hdiv_sum (fun i ↦ hq₂ i k) (by rw [fisherInfoMatrix_entry]; simp [scoreBasis_zero,
      scoreBasis_succ]) fun n hn d ↦ by
      simp only [obsInfoThetaKappa_def, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(Nat.cast_pos.mpr hn).ne']
  have heff_inv : ∀ a b : Fin (p + 1), TendstoInProb M
      (fun n d ↦ (n : ℝ)⁻¹ * obsInfoMatrix M n d (θ0_hat n d) a b) (fisherInfoMatrix M a b) := by
    refine Fin.cases (Fin.cases ?_ fun k ↦ ?_) (fun j ↦ Fin.cases ?_ fun k ↦ ?_)
    · exact hdiv_sum hq₁ (by rw [fisherInfoMatrix_entry]; simp [scoreBasis_zero]) fun n hn d ↦ by
        simp only [obsInfoMatrix_zero_zero, obsInfoKappaKappa_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(Nat.cast_pos.mpr hn).ne']
    · exact tendstoInProb_congr' (Eventually.of_forall fun _ _ ↦ by simp) (hθκ k)
    · rw [(congrFun (congrFun (fisherInfoMatrix_isSymm M).eq j.succ) 0).symm]
      exact tendstoInProb_congr' (Eventually.of_forall fun _ _ ↦ by simp) (hθκ j)
    · have hterm (i : Fin m) : TendstoInProb M (fun n d ↦ ((d i : ℝ) / n /
          M.h i (θ0_hat n d) ^ 2 * gradient (M.h i) (θ0_hat n d) j *
          gradient (M.h i) (θ0_hat n d) k -
          ((d i : ℝ) / n / M.h i (θ0_hat n d) - M.eBar i) * hessH M i (θ0_hat n d) j k))
          (M.eBar i / M.h i M.theta0 * gradH M i j * gradH M i k) := by
        have h2a : TendstoInProb M
            (fun n d ↦ ((d i : ℝ) / n) / M.h i (θ0_hat n d) - M.eBar i) 0 := by
          rw [show (0 : ℝ) = M.eBar i * M.h i M.theta0 / M.h i M.theta0 - M.eBar i by
            field_simp [(hh_pos i).ne']; ring]
          exact tendstoInProb_sub (tendstoInProb_div (hrate i)
            (tendstoInProb_comp_continuousAt (hh_cont i) hθ_prob) (hh_pos i).ne')
            (tendstoInProb_const M (M.eBar i))
        simpa only [zero_mul, sub_zero] using tendstoInProb_sub
          (tendstoInProb_mul (hq₂ i j) (hg_prob i k))
          (tendstoInProb_mul h2a (tendstoInProb_comp_continuousAt
            (f := fun θ ↦ hessH M i θ j k) (continuousAt_hessH M i (hcont3 i) j k) hθ_prob))
      refine hdiv_sum hterm (by rw [fisherInfoMatrix_entry]; simp [scoreBasis_succ, mul_assoc])
        fun n hn d ↦ ?_
      simp only [obsInfoMatrix_succ_succ, obsInfoThetaTheta_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(Nat.cast_pos.mpr hn).ne']
  simpa only [TendstoInProb, Real.dist_eq] using heff_inv a b ε hε

/-- **Matrix convergence of observed information**:
`(n : ℝ)⁻¹ • obsInfoMatrix M n d (θ0_hat n d) →_P fisherInfoMatrix M` in the elementwise sup norm.
-/
theorem inv_nat_smul_obsInfoMatrix_tendstoInMeasure (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ ‖(n : ℝ)⁻¹ • obsInfoMatrix M n d (θ0_hat n d) -
        fisherInfoMatrix M‖}) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ ↦ ∑ a : Fin (p + 1), ∑ b : Fin (p + 1),
      (P0 M n).real {d | ε ≤ |(n : ℝ)⁻¹ * obsInfoMatrix M n d (θ0_hat n d) a b -
        fisherInfoMatrix M a b|}) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin (p + 1))))]
    refine tendsto_finset_sum Finset.univ fun a _ ↦ ?_
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin (p + 1))))]
    exact tendsto_finset_sum Finset.univ fun b _ ↦
      inv_nat_smul_obsInfoMatrix_entry_tendstoInMeasure M hA a b hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono fun d hd ↦ ?_
    ).trans ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le _))) hsum
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hd ⊢; by_contra! hall
  have hlt := (Matrix.norm_lt_iff (A := (n : ℝ)⁻¹ • obsInfoMatrix M n d (θ0_hat n d) -
    fisherInfoMatrix M) hε).mpr fun a b ↦ by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs] using hall a b
  linarith

/-- **Observed profile information convergence**:
`J_n(θ0_hat) / n →_P j_eff` under `AssumptionsA1toA4`. -/
theorem obsProfileInfo_div_nat_tendstoInMeasure (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |obsProfileInfo M n d (θ0_hat n d) / (n : ℝ) - efficientInfo M|})
      atTop (𝓝 0) := by
  have hIθ := infoThetaTheta_posDef M hA.fisherInfo_posDef
  let subΘ (V : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun j k ↦ V j.succ k.succ
  let schur (V : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : ℝ :=
    V 0 0 - ∑ j : Fin p, ∑ k : Fin p, V j.succ 0 * (subΘ V)⁻¹ j k * V k.succ 0
  have hsubΘ_cont : Continuous subΘ :=
    continuous_matrix fun j k ↦ continuous_apply_apply j.succ k.succ
  have hsubΘ_I : subΘ (fisherInfoMatrix M) = infoThetaTheta M := by ext j k; simp [subΘ]
  have hinv_cont : ContinuousAt (fun V ↦ (subΘ V)⁻¹) (fisherInfoMatrix M) :=
    (continuousAt_matrix_inv _ ((continuousAt_inv₀ (by rw [hsubΘ_I]; exact hIθ.det_pos.ne')).congr
      (Eventually.of_forall fun r ↦ (Ring.inverse_eq_inv r).symm))).comp hsubΘ_cont.continuousAt
  have hschur_cont : ContinuousAt schur (fisherInfoMatrix M) :=
    (continuous_apply_apply (0 : Fin (p + 1)) 0).continuousAt.sub
      (tendsto_finset_sum Finset.univ fun j _ ↦ tendsto_finset_sum Finset.univ fun k _ ↦
        (((continuous_apply_apply j.succ (0 : Fin (p + 1))).continuousAt.mul
          ((continuous_apply_apply j k).continuousAt.comp hinv_cont)).mul
          (continuous_apply_apply k.succ (0 : Fin (p + 1))).continuousAt))
  have hschur_I : schur (fisherInfoMatrix M) = efficientInfo M := by
    simp only [schur, hsubΘ_I, efficientInfo_def, (infoKappaKappa_def M).symm, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, infoThetaKappa_apply]
    congr 1; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hV_prob : TendstoInProb M (fun n d ↦ (n : ℝ)⁻¹ • obsInfoMatrix M n d (θ0_hat n d))
      (fisherInfoMatrix M) := fun δ hδ ↦ by
    simpa only [dist_eq_norm] using inv_nat_smul_obsInfoMatrix_tendstoInMeasure M hA hδ
  have hsub_eq (n : ℕ) (d : Fin m → ℕ) : subΘ ((n : ℝ)⁻¹ • obsInfoMatrix M n d (θ0_hat n d)) =
      (n : ℝ)⁻¹ • obsInfoThetaTheta M n d (θ0_hat n d) := by ext j k; simp [subΘ]
  have hdet_lim : TendstoInProb M (fun n d ↦ (subΘ ((n : ℝ)⁻¹ • obsInfoMatrix M n d
      (θ0_hat n d))).det) (infoThetaTheta M).det := by
    simpa only [hsubΘ_I] using
      tendstoInProb_comp_continuousAt hsubΘ_cont.matrix_det.continuousAt hV_prob
  have hdet_prob : Tendsto (fun n ↦ (P0 M n).real
      {d | (obsInfoThetaTheta M n d (θ0_hat n d)).det = 0}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_ge_atTop 1 |>.mono fun n _ ↦ measureReal_mono fun d hd ↦ by
        simp only [Set.mem_ofPred_eq] at hd ⊢
        rw [hsub_eq, Matrix.det_smul, hd, mul_zero, Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos hIθ.det_pos]) (hdet_lim (infoThetaTheta M).det hIθ.det_pos)
  refine tendsto_union_two ((hschur_I ▸ tendstoInProb_comp_continuousAt hschur_cont hV_prob) ε hε)
    hdet_prob (eventually_ge_atTop 1 |>.mono fun n hn d hd ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_union, or_iff_not_imp_right] at hd ⊢; intro hdet0
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hinv_smul : ((n : ℝ)⁻¹ • obsInfoThetaTheta M n d (θ0_hat n d))⁻¹ =
      (n : ℝ) • (obsInfoThetaTheta M n d (θ0_hat n d))⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet0)])
  rw [Real.dist_eq, show schur ((n : ℝ)⁻¹ • obsInfoMatrix M n d (θ0_hat n d)) =
      obsProfileInfo M n d (θ0_hat n d) / (n : ℝ) from by
    simp only [schur, hsub_eq, hinv_smul, Matrix.smul_apply, obsInfoMatrix_zero_zero,
      obsInfoMatrix_succ_zero, smul_eq_mul, obsProfileInfo_def, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    rw [div_eq_inv_mul, mul_sub]; congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn_ne]]
  exact hd

/-- **Positivity of observed profile information**:
`(P0 M n).real {d | 0 < obsProfileInfo M n d (θ0_hat n d)} → 1` under `AssumptionsA1toA4`. -/
theorem obsProfileInfo_pos_tendsto_one (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | 0 < obsProfileInfo M n d (θ0_hat n d)}) atTop (𝓝 1) := by
  have hj := efficientInfo_pos M hA.fisherInfo_posDef
  have hle : Tendsto (fun n ↦ (P0 M n).real {d | obsProfileInfo M n d (θ0_hat n d) ≤ 0})
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_ge_atTop 1 |>.mono fun n _ ↦ measureReal_mono fun (d : Fin m → ℕ) hd ↦ by
        simp only [Set.mem_ofPred_eq] at hd ⊢
        have := div_nonpos_of_nonpos_of_nonneg hd (Nat.cast_nonneg n)
        exact (le_trans (by linarith) (le_abs_self _)).trans_eq (abs_sub_comm _ _))
      (obsProfileInfo_div_nat_tendstoInMeasure M hA hj)
  have h1 : Tendsto (fun n ↦ 1 - (P0 M n).real {d | obsProfileInfo M n d (θ0_hat n d) ≤ 0})
      atTop (𝓝 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub hle
  refine h1.congr fun n ↦ ?_
  rw [← probReal_univ (μ := P0 M n), ← measureReal_compl MeasurableSet.of_discrete]
  congr 1; ext _; simp

end ProfileAsymptotics

/-! ### 4. Standardized Profile Score Limit and Positive-Part LRT Equivalence -/

section ProfileZScoreAndPositivePart

variable {m p : ℕ}

private lemma profileZScore_eq_div_sqrt (M : MakehamModel m p) {n : ℕ} (hn : 1 ≤ n)
    (d : Fin m → ℕ) (θ : Ep p) : profileZScore M n d θ =
    ((Real.sqrt (n : ℝ))⁻¹ * profileScore M n d θ) / Real.sqrt (obsProfileInfo M n d θ / n) := by
  rw [profileZScore_def, Real.sqrt_div' _ (Nat.cast_nonneg n)]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']

private lemma sqrt_obsProfileInfo_div_nat_tendstoInProb (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ} {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → Ep p}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) : TendstoInProb M
    (fun n d ↦ Real.sqrt (obsProfileInfo M n d (θ0_hat n d) / n)) (Real.sqrt (efficientInfo M)) :=
  tendstoInProb_comp_continuousAt (Real.continuous_sqrt.continuousAt (x := efficientInfo M))
    fun δ hδ ↦ by simpa only [Real.dist_eq] using obsProfileInfo_div_nat_tendstoInMeasure M hA hδ

/-- **Standard normal limit of the studentized profile score**:
`Z_n = U_n(θ0_hat) / √J_n(θ0_hat) →_d N(0, 1)` under `H_0` and `AssumptionsA1toA4`. -/
theorem profileZScore_tendstoInDistribution (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    TendstoInDistribution (fun n d ↦ profileZScore M n d (θ0_hat n d)) atTop (id : ℝ → ℝ)
      (fun n ↦ poissonExperiment M n 0 M.theta0) (gaussianReal 0 1) := by
  have hj := efficientInfo_pos M hA.fisherInfo_posDef
  let c := Real.sqrt (efficientInfo M); have hc : 0 < c := Real.sqrt_pos.mpr hj
  let jNN : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have hU := tendstoInDistribution_of_tendsto_measure_dist_ge
    ((NNReal.coe_injective (Real.sq_sqrt hj.le).symm : (⟨efficientInfo M, hj.le⟩ : ℝ≥0) = jNN) ▸
      efficientScore_tendstoInDistribution M hA.h_theta0_pos hA.fisherInfo_posDef)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ by
      simpa only [Real.dist_eq] using
        inv_sqrt_mul_profileScore_sub_efficientScore_tendstoInMeasure M hA hε
  have hdiv := ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std hc hU
    (HasLaw.id (μ := gaussianReal 0 jNN)) (HasLaw.id (μ := gaussianReal 0 1))
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ by
      simpa only [Real.dist_eq] using sqrt_obsProfileInfo_div_nat_tendstoInProb M hA ε hε
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦
    tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only; rw [show {d : Fin m → ℕ | ε ≤ dist (profileZScore M n d (θ0_hat n d))
      (((Real.sqrt (n : ℝ))⁻¹ * profileScore M n d (θ0_hat n d)) /
        Real.sqrt (obsProfileInfo M n d (θ0_hat n d) / (n : ℝ)))} = ∅ from by
    ext d; simp [profileZScore_eq_div_sqrt M hn d, hε], measureReal_empty]

/-- **Positive-part profile score equivalence**:
`T - [Z_n]_+^2 →_P 0` under `H_0` and `AssumptionsA1toA4`. -/
theorem lrtStat_sub_pos_profileZScore_sq_tendstoInMeasure (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d -
        (max (profileZScore M n d (θ0_hat n d)) 0) ^ 2|}) atTop (𝓝 0) := by
  have hj := efficientInfo_pos M hA.fisherInfo_posDef
  let c := Real.sqrt (efficientInfo M); have hc : 0 < c := Real.sqrt_pos.mpr hj
  have hU_prob : TendstoInProb M (fun n d ↦ (Real.sqrt (n : ℝ))⁻¹ *
      profileScore M n d (θ0_hat n d) - efficientScore M n d) 0 := fun _ hδ ↦ by
    simpa only [Real.dist_eq, sub_zero] using
      inv_sqrt_mul_profileScore_sub_efficientScore_tendstoInMeasure M hA hδ
  have hW_tight : IsTight M (fun n d ↦ |efficientScore M n d|) := by
    simp_rw [efficientScore_eq_inner]
    exact tight_abs_inner_of_tight_norm (efficientScoreDir M)
      fun _ ↦ normScore_tight M hA.h_theta0_pos
  have hinv_prob := tendstoInProb_comp_continuousAt (continuousAt_inv₀ hc.ne')
    (sqrt_obsProfileInfo_div_nat_tendstoInProb M hA)
  have hZ_diff : TendstoInProb M
      (fun n d ↦ profileZScore M n d (θ0_hat n d) - efficientScore M n d / c) 0 := by
    have h_den := tendstoInProb_zero_of_tight_bound hW_tight (fun δ hδ ↦ by
        simpa only [Real.dist_eq, sub_zero, sub_self] using
          tendstoInProb_sub hinv_prob (tendstoInProb_const M c⁻¹) δ hδ)
      (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by rw [abs_mul, mul_comm]
    refine tendstoInProb_congr' (eventually_ge_atTop 1 |>.mono fun n hn d ↦ ?_)
      (by simpa only [zero_mul, add_zero] using
        tendstoInProb_add (tendstoInProb_mul hU_prob hinv_prob) h_den)
    rw [profileZScore_eq_div_sqrt M hn d, div_eq_mul_inv]; ring
  have hsum_tight : IsTight M (fun n d ↦ 2 * |efficientScore M n d / c| +
      |profileZScore M n d (θ0_hat n d) - efficientScore M n d / c|) := fun δ hδ ↦ by
    obtain ⟨K, _, hev_W⟩ := hW_tight (δ / 2) (by positivity)
    refine ⟨2 * (K / c) + 1, by positivity, ?_⟩
    filter_upwards [hev_W, (hZ_diff 1 zero_lt_one).eventually
      (gt_mem_nhds (by positivity : 0 < δ / 2))] with n h1 h2
    refine (measureReal_mono fun d hd ↦ ?_).trans_lt ((measureReal_union_le (μ := P0 M n)
      _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves δ)))
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, sub_zero] at hd ⊢; by_contra! hlt
    have : |efficientScore M n d / c| < K / c := by
      rw [abs_div, abs_of_pos hc]; exact (div_lt_div_iff_of_pos_right hc).mpr hlt.1
    linarith
  have hsq_diff : TendstoInProb M (fun n d ↦
      (max (profileZScore M n d (θ0_hat n d)) 0) ^ 2 - boundaryQuadMax M n d) 0 := by
    refine tendstoInProb_zero_of_tight_bound hsum_tight (fun δ hδ ↦ by
      simpa only [Real.dist_eq, sub_zero] using hZ_diff δ hδ)
      (fun _ _ ↦ by positivity) fun n d ↦ ?_
    have hbqm : boundaryQuadMax M n d = (max (efficientScore M n d / c) 0) ^ 2 := by
      rw [boundaryQuadMax_def, show efficientInfo M = c ^ 2 from (Real.sq_sqrt hj.le).symm,
        ← div_pow]; congr 1
      rcases le_total (efficientScore M n d) 0 with h | h <;>
        simp [h, div_nonpos_of_nonpos_of_nonneg, div_nonneg, hc.le]
    rw [hbqm, sq_sub_sq, abs_mul, mul_comm]
    refine mul_le_mul (abs_max_sub_max_le_abs _ _ 0) ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    linarith [max_le (by linarith [le_abs_self (profileZScore M n d (θ0_hat n d) -
        efficientScore M n d / c), le_abs_self (efficientScore M n d / c)] :
      profileZScore M n d (θ0_hat n d) ≤ |efficientScore M n d / c| +
        |profileZScore M n d (θ0_hat n d) - efficientScore M n d / c|) (by positivity),
      max_le (le_abs_self (efficientScore M n d / c)) (abs_nonneg _)]
  have hsq_half : Tendsto (fun n ↦ (P0 M n).real {d | ε / 2 ≤
      |(max (profileZScore M n d (θ0_hat n d)) 0) ^ 2 - boundaryQuadMax M n d|}) atTop (𝓝 0) := by
    simpa only [TendstoInProb, Real.dist_eq, sub_zero] using hsq_diff (ε / 2) (by positivity)
  refine tendsto_union_two (lrtStat_sub_boundaryQuadMax_tendstoInMeasure M hA (by positivity :
      0 < ε / 2)) hsq_half (Eventually.of_forall fun n d hd ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
  linarith [abs_sub_le (lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
    (boundaryQuadMax M n d) ((max (profileZScore M n d (θ0_hat n d)) 0) ^ 2),
    abs_sub_comm (boundaryQuadMax M n d) ((max (profileZScore M n d (θ0_hat n d)) 0) ^ 2)]

end ProfileZScoreAndPositivePart

end Papers.arxiv_2610_03685

end
