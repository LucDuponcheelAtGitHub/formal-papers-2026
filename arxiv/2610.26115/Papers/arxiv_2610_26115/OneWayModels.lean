module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Ivanchenko, Rostyslav Yamnenko,
   "Dunnett's and Tukey's procedures under mixed model covariance structures: dimensional
   reduction of multivariate-t integrals", arXiv:2610.26115v1, https://arxiv.org/abs/2610.26115v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2610_26115.Defs
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance

/-!
# One-Way Mixed Models, Unequal Replication, and CSH (`arXiv:2610.26115`)

Formalizes the second-moment, contrast-correlation, and block-cancellation results of
Sections 2.1, 2.3.1, and 2.4.2 under standard Lean axioms:

1. **Balanced one-way random-intercept model (`sec:model`, `eq:lmm`, `eq:contrast-moments`,
   `eq:mse`)**: subject-effect cancellation in Dunnett contrasts, intra-class correlation
   `σ_b² / (σ_b² + σ²)`, constant contrast correlation `1 / 2`, sphericity and compound symmetry
   (`prop:cs`, `prop:sphere`), and exact cancellation of fixed treatment effects and random
   subject effects in two-way interaction residuals.
2. **Unequal replication (`sec:alloc`, `eq:var-unbal`, `eq:lambda`)**: subject-effect cancellation
   and product correlation `λ_i λ_k` with `λ_i = (1 + r_0 / r_i)^(-1/2)`.
3. **Heterogeneous compound symmetry (`sec:cov-csh`, `eq:csh-cov`, `eq:csh-rep`,
   `eq:csh-moments`) & heteroscedastic residuals**: contrast second moments, collapse to `1 / 2`
   under homoscedasticity, and heteroscedastic residual loadings.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2610_26115

public section

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
private lemma memLp_finsetSum_fn {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  have h : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
  rw [h]; exact memLp_finsetSum' s hf

omit [IsFiniteMeasure P] in
private lemma memLp_finsetAvg {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 P) (c : ℝ) :
    MemLp (fun ω ↦ (∑ i, f i ω) / c) 2 P := by
  simpa [div_eq_inv_mul] using (memLp_finsetSum_fn Finset.univ fun i _ ↦ hf i).const_mul c⁻¹

private lemma variance_fun_add_of_cov_eq_zero {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hcov : cov[X, Y; P] = 0) :
    Var[fun ω ↦ X ω + Y ω; P] = Var[X; P] + Var[Y; P] := by
  rw [variance_fun_add hX hY, hcov]; ring

private lemma variance_fun_sub_of_cov_eq_zero {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hcov : cov[X, Y; P] = 0) :
    Var[fun ω ↦ X ω - Y ω; P] = Var[X; P] + Var[Y; P] := by
  rw [variance_fun_sub hX hY, hcov]; ring

private lemma variance_fun_const_add_sub [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (c : ℝ) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hcov : cov[X, Y; P] = 0) :
    Var[fun ω ↦ c + (X ω - Y ω); P] = Var[X; P] + Var[Y; P] := by
  have hsub : MemLp (fun ω ↦ X ω - Y ω) 2 P := hX.sub hY
  rw [variance_const_add hsub.aestronglyMeasurable, variance_fun_sub_of_cov_eq_zero hX hY hcov]

private lemma covariance_fun_const_add_sub [IsProbabilityMeasure P] {X₁ Y X₂ : Ω → ℝ}
    (c₁ c₂ : ℝ) (hX₁ : MemLp X₁ 2 P) (hY : MemLp Y 2 P) (hX₂ : MemLp X₂ 2 P)
    (h12 : cov[X₁, X₂; P] = 0) (h1Y : cov[X₁, Y; P] = 0) (hY2 : cov[Y, X₂; P] = 0) :
    cov[fun ω ↦ c₁ + (X₁ ω - Y ω), fun ω ↦ c₂ + (X₂ ω - Y ω); P] = Var[Y; P] := by
  have hs1 : MemLp (fun ω ↦ X₁ ω - Y ω) 2 P := hX₁.sub hY
  have hs2 : MemLp (fun ω ↦ X₂ ω - Y ω) 2 P := hX₂.sub hY
  rw [covariance_const_add_left (hs1.integrable one_le_two),
    covariance_const_add_right (hs2.integrable one_le_two),
    covariance_fun_sub_fun_sub hX₁ hY hX₂ hY, h12, h1Y, hY2, covariance_self hY.aemeasurable]
  ring

private lemma variance_fun_sum_of_pairwise_cov_eq_zero {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hcov : ∀ i j, i ≠ j → cov[X i, X j; P] = 0) :
    Var[fun ω ↦ ∑ i, X i ω; P] = ∑ i, Var[X i; P] := by
  classical
  rw [variance_fun_sum hX]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hX i).aemeasurable
  · intro j _ hji; exact hcov i j hji.symm
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma variance_fun_const_add_linear2 [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (c a b : ℝ) (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hUV : cov[U, V; P] = 0) :
    Var[fun ω ↦ c + (a * U ω + b * V ω); P] = a ^ 2 * Var[U; P] + b ^ 2 * Var[V; P] := by
  have h1 : MemLp (fun ω ↦ a * U ω) 2 P := hU.const_mul a
  have h2 : MemLp (fun ω ↦ b * V ω) 2 P := hV.const_mul b
  have hm : MemLp (fun ω ↦ a * U ω + b * V ω) 2 P := h1.add h2
  rw [variance_const_add hm.aestronglyMeasurable,
    variance_fun_add_of_cov_eq_zero h1 h2
      (by rw [covariance_const_mul_left, covariance_const_mul_right, hUV]; ring),
    variance_const_mul, variance_const_mul]

private lemma covariance_fun_const_add_linear2 [IsProbabilityMeasure P]
    {U₁ V₁ U₂ V₂ : Ω → ℝ} (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ)
    (hU₁ : MemLp U₁ 2 P) (hV₁ : MemLp V₁ 2 P) (hU₂ : MemLp U₂ 2 P) (hV₂ : MemLp V₂ 2 P)
    (hU₁V₂ : cov[U₁, V₂; P] = 0) (hV₁U₂ : cov[V₁, U₂; P] = 0) :
    cov[fun ω ↦ c₁ + (a₁ * U₁ ω + b₁ * V₁ ω), fun ω ↦ c₂ + (a₂ * U₂ ω + b₂ * V₂ ω); P] =
      a₁ * a₂ * cov[U₁, U₂; P] + b₁ * b₂ * cov[V₁, V₂; P] := by
  have h1a : MemLp (fun ω ↦ a₁ * U₁ ω) 2 P := hU₁.const_mul a₁
  have h1b : MemLp (fun ω ↦ b₁ * V₁ ω) 2 P := hV₁.const_mul b₁
  have h2a : MemLp (fun ω ↦ a₂ * U₂ ω) 2 P := hU₂.const_mul a₂
  have h2b : MemLp (fun ω ↦ b₂ * V₂ ω) 2 P := hV₂.const_mul b₂
  have hm1 : MemLp (fun ω ↦ a₁ * U₁ ω + b₁ * V₁ ω) 2 P := h1a.add h1b
  have hm2 : MemLp (fun ω ↦ a₂ * U₂ ω + b₂ * V₂ ω) 2 P := h2a.add h2b
  have hL : cov[fun ω ↦ a₁ * U₁ ω + b₁ * V₁ ω, fun ω ↦ a₂ * U₂ ω + b₂ * V₂ ω; P] =
      cov[fun ω ↦ a₁ * U₁ ω, fun ω ↦ a₂ * U₂ ω + b₂ * V₂ ω; P] +
        cov[fun ω ↦ b₁ * V₁ ω, fun ω ↦ a₂ * U₂ ω + b₂ * V₂ ω; P] := covariance_add_left h1a h1b hm2
  have hR1 : cov[fun ω ↦ a₁ * U₁ ω, fun ω ↦ a₂ * U₂ ω + b₂ * V₂ ω; P] =
      cov[fun ω ↦ a₁ * U₁ ω, fun ω ↦ a₂ * U₂ ω; P] +
        cov[fun ω ↦ a₁ * U₁ ω, fun ω ↦ b₂ * V₂ ω; P] := covariance_add_right h1a h2a h2b
  have hR2 : cov[fun ω ↦ b₁ * V₁ ω, fun ω ↦ a₂ * U₂ ω + b₂ * V₂ ω; P] =
      cov[fun ω ↦ b₁ * V₁ ω, fun ω ↦ a₂ * U₂ ω; P] +
        cov[fun ω ↦ b₁ * V₁ ω, fun ω ↦ b₂ * V₂ ω; P] := covariance_add_right h1b h2a h2b
  rw [covariance_const_add_left (hm1.integrable one_le_two),
    covariance_const_add_right (hm2.integrable one_le_two), hL, hR1, hR2]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hU₁V₂, hV₁U₂]; ring

omit [IsFiniteMeasure P] in
private lemma pearsonCorr_eq_half_of_moments {X Y : Ω → ℝ} {v : ℝ}
    (hv : 0 < v) (hVX : Var[X; P] = 2 * v) (hVY : Var[Y; P] = 2 * v)
    (hcov : cov[X, Y; P] = v) :
    pearsonCorr X Y P = 1 / 2 := by
  rw [pearsonCorr_def, hcov, hVX, hVY, Real.mul_self_sqrt (by positivity)]
  field_simp

omit [IsFiniteMeasure P] in
private lemma div_sqrt_mul_sqrt_eq_sqrt_div {a b c : ℝ} (ha : 0 ≤ a) :
    a / (√(a + b) * √(a + c)) = √(a / (a + b)) * √(a / (a + c)) := by
  calc
    a / (√(a + b) * √(a + c))
      = (√a * √a) / (√(a + b) * √(a + c)) := by rw [Real.mul_self_sqrt ha]
    _ = (√a / √(a + b)) * (√a / √(a + c)) := by ring
    _ = √(a / (a + b)) * √(a / (a + c)) := by rw [← Real.sqrt_div ha, ← Real.sqrt_div ha]

private lemma variance_finsetAvg_of_pairwise_cov_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {v : ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hvar : ∀ i, Var[X i; P] = v)
    (hcov : ∀ i j, i ≠ j → cov[X i, X j; P] = 0) :
    Var[fun ω ↦ (∑ i, X i ω) / (Fintype.card ι : ℝ); P] = v / (Fintype.card ι : ℝ) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [div_eq_inv_mul]
  rw [variance_const_mul, variance_fun_sum_of_pairwise_cov_eq_zero hX hcov]
  simp only [hvar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

private lemma covariance_finsetAvg_eq_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ i j, cov[X i, Y j; P] = 0) :
    cov[fun ω ↦ (∑ i, X i ω) / (Fintype.card ι₁ : ℝ),
      fun ω ↦ (∑ j, Y j ω) / (Fintype.card ι₂ : ℝ); P] = 0 := by
  simp_rw [div_eq_inv_mul]
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sum_fun_sum hX hY]
  simp [hcov]

end Helpers

/-! ### 1. Balanced One-Way Random-Intercept Mixed Model (`sec:model`) -/

section BalancedRandomIntercept

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Balanced one-way random-intercept linear mixed model `Y_{ij} = μ_i + b_j + ε_{ij}`
(`eq:lmm`). -/
def randomInterceptResponse {p n : ℕ} (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    (ε : Fin (p + 1) → Fin n → Ω → ℝ) (i : Fin (p + 1)) (j : Fin n) (ω : Ω) : ℝ :=
  μ i + b j ω + ε i j ω

theorem randomInterceptResponse_def {p n : ℕ} (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    (ε : Fin (p + 1) → Fin n → Ω → ℝ) :
    randomInterceptResponse μ b ε = fun i j ω ↦ μ i + b j ω + ε i j ω := by
  unfold randomInterceptResponse; rfl

@[simp]
theorem randomInterceptResponse_apply {p n : ℕ} (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    (ε : Fin (p + 1) → Fin n → Ω → ℝ) (i : Fin (p + 1)) (j : Fin n) (ω : Ω) :
    randomInterceptResponse μ b ε i j ω = μ i + b j ω + ε i j ω := by
  unfold randomInterceptResponse; rfl

/-- Sample mean `Ybar_{i·} = n⁻¹ ∑_j Y_{ij}` for treatment `i`. -/
noncomputable def treatmentMean {p n : ℕ} (Y : Fin (p + 1) → Fin n → Ω → ℝ)
    (i : Fin (p + 1)) (ω : Ω) : ℝ :=
  (∑ j : Fin n, Y i j ω) / (n : ℝ)

theorem treatmentMean_def {p n : ℕ} (Y : Fin (p + 1) → Fin n → Ω → ℝ) :
    treatmentMean Y = fun i ω ↦ (∑ j : Fin n, Y i j ω) / (n : ℝ) := by unfold treatmentMean; rfl

@[simp]
theorem treatmentMean_apply {p n : ℕ} (Y : Fin (p + 1) → Fin n → Ω → ℝ)
    (i : Fin (p + 1)) (ω : Ω) :
    treatmentMean Y i ω = (∑ j : Fin n, Y i j ω) / (n : ℝ) := by unfold treatmentMean; rfl

/-- Dunnett contrast `D_i = Ybar_{i·} - Ybar_{0·}` comparing treatment `i.succ` against
control `0`. -/
noncomputable def dunnettContrast {p n : ℕ} (Y : Fin (p + 1) → Fin n → Ω → ℝ)
    (i : Fin p) (ω : Ω) : ℝ :=
  treatmentMean Y i.succ ω - treatmentMean Y 0 ω

theorem dunnettContrast_def {p n : ℕ} (Y : Fin (p + 1) → Fin n → Ω → ℝ) :
    dunnettContrast Y = fun i ω ↦ treatmentMean Y i.succ ω - treatmentMean Y 0 ω := by
  unfold dunnettContrast; rfl

@[simp]
theorem dunnettContrast_apply {p n : ℕ} (Y : Fin (p + 1) → Fin n → Ω → ℝ)
    (i : Fin p) (ω : Ω) :
    dunnettContrast Y i ω = treatmentMean Y i.succ ω - treatmentMean Y 0 ω := by
  unfold dunnettContrast; rfl

/-- Two-way interaction residual `Y_{ij} - Ybar_{i·} - Ybar_{·j} + Ybar_{··}` (`eq:mse`). -/
noncomputable def twoWayInteractionResidual {p n : ℕ} (Y : Fin (p + 1) → Fin n → ℝ)
    (i : Fin (p + 1)) (j : Fin n) : ℝ :=
  Y i j - (∑ j' : Fin n, Y i j') / (n : ℝ) -
    (∑ i' : Fin (p + 1), Y i' j) / ((p + 1 : ℕ) : ℝ) +
    (∑ i' : Fin (p + 1), ∑ j' : Fin n, Y i' j') / (((p + 1) * n : ℕ) : ℝ)

theorem twoWayInteractionResidual_def {p n : ℕ} (Y : Fin (p + 1) → Fin n → ℝ) :
    twoWayInteractionResidual Y = fun i j ↦
      Y i j - (∑ j' : Fin n, Y i j') / (n : ℝ) -
        (∑ i' : Fin (p + 1), Y i' j) / ((p + 1 : ℕ) : ℝ) +
        (∑ i' : Fin (p + 1), ∑ j' : Fin n, Y i' j') / (((p + 1) * n : ℕ) : ℝ) := by
  unfold twoWayInteractionResidual; rfl

@[simp]
theorem twoWayInteractionResidual_apply {p n : ℕ} (Y : Fin (p + 1) → Fin n → ℝ)
    (i : Fin (p + 1)) (j : Fin n) :
    twoWayInteractionResidual Y i j =
      Y i j - (∑ j' : Fin n, Y i j') / (n : ℝ) -
        (∑ i' : Fin (p + 1), Y i' j) / ((p + 1 : ℕ) : ℝ) +
        (∑ i' : Fin (p + 1), ∑ j' : Fin n, Y i' j') / (((p + 1) * n : ℕ) : ℝ) := by
  unfold twoWayInteractionResidual; rfl

/-- Subject random effects `b_j` cancel identically in the balanced Dunnett contrasts
`D_i = Ybar_{i·} - Ybar_{0·}` (`sec:model`). -/
theorem dunnettContrast_randomIntercept {p n : ℕ} (hn : n ≠ 0) (μ : Fin (p + 1) → ℝ)
    (b : Fin n → Ω → ℝ) (ε : Fin (p + 1) → Fin n → Ω → ℝ) (i : Fin p) (ω : Ω) :
    dunnettContrast (randomInterceptResponse μ b ε) i ω =
      (μ i.succ - μ 0) +
        ((∑ j : Fin n, ε i.succ j ω) / (n : ℝ) - (∑ j : Fin n, ε 0 j ω) / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [dunnettContrast_apply, treatmentMean_apply, randomInterceptResponse_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-- Marginal variance `Var(Y_{ij}) = σ_b² + σ²` in the random-intercept model (`sec:model`). -/
theorem variance_randomInterceptResponse [IsProbabilityMeasure P] {p n : ℕ}
    {μ : Fin (p + 1) → ℝ} {b : Fin n → Ω → ℝ} {ε : Fin (p + 1) → Fin n → Ω → ℝ}
    {σbSq σSq : ℝ} (hb_mem : ∀ j, MemLp (b j) 2 P) (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hbε_cov : ∀ i j k, cov[b j, ε i k; P] = 0)
    (hb_var : ∀ j, Var[b j; P] = σbSq) (hε_var : ∀ i j, Var[ε i j; P] = σSq)
    (i : Fin (p + 1)) (j : Fin n) :
    Var[randomInterceptResponse μ b ε i j; P] = σbSq + σSq := by
  have h1 : randomInterceptResponse μ b ε i j =
      fun ω ↦ μ i + (1 * b j ω + 1 * ε i j ω) := by ext ω; simp [add_assoc]
  rw [h1, variance_fun_const_add_linear2 _ 1 1 (hb_mem j) (hε_mem i j) (hbε_cov i j j),
    hb_var j, hε_var i j]; ring

/-- Within-subject covariance `Cov(Y_{ij}, Y_{i'j}) = σ_b²` (`i ≠ i'`) and intra-class
correlation `Corr(Y_{ij}, Y_{i'j}) = σ_b² / (σ_b² + σ²)` (`sec:model`). -/
theorem covariance_randomInterceptResponse [IsProbabilityMeasure P] {p n : ℕ}
    {μ : Fin (p + 1) → ℝ} {b : Fin n → Ω → ℝ} {ε : Fin (p + 1) → Fin n → Ω → ℝ}
    {σbSq : ℝ} (hb_mem : ∀ j, MemLp (b j) 2 P) (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hbε_cov : ∀ i j k, cov[b j, ε i k; P] = 0)
    (hε_cov : ∀ i₁ i₂ j₁ j₂, (i₁, j₁) ≠ (i₂, j₂) → cov[ε i₁ j₁, ε i₂ j₂; P] = 0)
    (hb_var : ∀ j, Var[b j; P] = σbSq) {i i' : Fin (p + 1)} (hii' : i ≠ i') (j : Fin n) :
    cov[randomInterceptResponse μ b ε i j, randomInterceptResponse μ b ε i' j; P] = σbSq := by
  have h1 : randomInterceptResponse μ b ε i j =
      fun ω ↦ μ i + (1 * b j ω + 1 * ε i j ω) := by ext ω; simp [add_assoc]
  have h2 : randomInterceptResponse μ b ε i' j =
      fun ω ↦ μ i' + (1 * b j ω + 1 * ε i' j ω) := by ext ω; simp [add_assoc]
  rw [h1, h2, covariance_fun_const_add_linear2 _ 1 1 _ 1 1 (hb_mem j) (hε_mem i j)
      (hb_mem j) (hε_mem i' j) (hbε_cov i' j j) (by rw [covariance_comm]; exact hbε_cov i j j),
    covariance_self (hb_mem j).aemeasurable, hb_var j,
    hε_cov i i' j j (fun h ↦ hii' (Prod.mk.inj h).1)]; ring

theorem pearsonCorr_randomInterceptResponse [IsProbabilityMeasure P] {p n : ℕ}
    {μ : Fin (p + 1) → ℝ} {b : Fin n → Ω → ℝ} {ε : Fin (p + 1) → Fin n → Ω → ℝ}
    {σbSq σSq : ℝ} (hσb : 0 ≤ σbSq) (hσ : 0 < σSq)
    (hb_mem : ∀ j, MemLp (b j) 2 P) (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hbε_cov : ∀ i j k, cov[b j, ε i k; P] = 0)
    (hε_cov : ∀ i₁ i₂ j₁ j₂, (i₁, j₁) ≠ (i₂, j₂) → cov[ε i₁ j₁, ε i₂ j₂; P] = 0)
    (hb_var : ∀ j, Var[b j; P] = σbSq) (hε_var : ∀ i j, Var[ε i j; P] = σSq)
    {i i' : Fin (p + 1)} (hii' : i ≠ i') (j : Fin n) :
    pearsonCorr (randomInterceptResponse μ b ε i j)
      (randomInterceptResponse μ b ε i' j) P = σbSq / (σbSq + σSq) := by
  rw [pearsonCorr_def,
    covariance_randomInterceptResponse hb_mem hε_mem hbε_cov hε_cov hb_var hii' j,
    variance_randomInterceptResponse hb_mem hε_mem hbε_cov hb_var hε_var i j,
    variance_randomInterceptResponse hb_mem hε_mem hbε_cov hb_var hε_var i' j,
    Real.mul_self_sqrt (by linarith)]

private lemma variance_treatmentResidualMean [IsFiniteMeasure P] {p n : ℕ}
    {ε : Fin (p + 1) → Fin n → Ω → ℝ} {σSq : ℝ}
    (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hε_cov : ∀ i₁ i₂ j₁ j₂, (i₁, j₁) ≠ (i₂, j₂) → cov[ε i₁ j₁, ε i₂ j₂; P] = 0)
    (hε_var : ∀ i j, Var[ε i j; P] = σSq) (i : Fin (p + 1)) :
    Var[fun ω ↦ (∑ j : Fin n, ε i j ω) / (n : ℝ); P] = σSq / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun ω ↦ (∑ j : Fin 0, ε i j ω) / ((0 : ℕ) : ℝ)) = 0 := by ext ω; simp
    rw [h0, variance_zero]; simp
  · have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    simpa only [Fintype.card_fin] using variance_finsetAvg_of_pairwise_cov_eq_zero
      (fun j ↦ hε_mem i j) (fun j ↦ hε_var i j)
      (fun j₁ j₂ hj ↦ hε_cov i i j₁ j₂ (fun h ↦ hj (Prod.mk.inj h).2))

private lemma covariance_treatmentResidualMean_eq_zero [IsFiniteMeasure P] {p n : ℕ}
    {ε : Fin (p + 1) → Fin n → Ω → ℝ}
    (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hε_cov : ∀ i₁ i₂ j₁ j₂, (i₁, j₁) ≠ (i₂, j₂) → cov[ε i₁ j₁, ε i₂ j₂; P] = 0)
    {i i' : Fin (p + 1)} (hii' : i ≠ i') :
    cov[fun ω ↦ (∑ j : Fin n, ε i j ω) / (n : ℝ),
      fun ω ↦ (∑ j : Fin n, ε i' j ω) / (n : ℝ); P] = 0 := by
  simpa only [Fintype.card_fin] using covariance_finsetAvg_eq_zero
    (fun j ↦ hε_mem i j) (fun j ↦ hε_mem i' j)
    (fun j₁ j₂ ↦ hε_cov i i' j₁ j₂ (fun h ↦ hii' (Prod.mk.inj h).1))

/-- Contrast variance `Var(D_i) = 2 σ² / n`, covariance `Cov(D_i, D_k) = σ² / n` (`i ≠ k`),
and correlation `Corr(D_i, D_k) = 1 / 2` in the balanced random-intercept mixed model
(`eq:contrast-moments`). -/
theorem variance_dunnettContrast_randomIntercept [IsProbabilityMeasure P] {p n : ℕ}
    (hn : n ≠ 0) {μ : Fin (p + 1) → ℝ} {b : Fin n → Ω → ℝ}
    {ε : Fin (p + 1) → Fin n → Ω → ℝ} {σSq : ℝ}
    (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hε_cov : ∀ i₁ i₂ j₁ j₂, (i₁, j₁) ≠ (i₂, j₂) → cov[ε i₁ j₁, ε i₂ j₂; P] = 0)
    (hε_var : ∀ i j, Var[ε i j; P] = σSq) (i : Fin p) :
    Var[dunnettContrast (randomInterceptResponse μ b ε) i; P] = 2 * σSq / (n : ℝ) := by
  have hm (l : Fin (p + 1)) : MemLp (fun ω ↦ (∑ j : Fin n, ε l j ω) / (n : ℝ)) 2 P :=
    memLp_finsetAvg (fun j ↦ hε_mem l j) _
  rw [funext (dunnettContrast_randomIntercept hn μ b ε i),
    variance_fun_const_add_sub _ (hm i.succ) (hm 0)
      (covariance_treatmentResidualMean_eq_zero hε_mem hε_cov (Fin.succ_ne_zero i)),
    variance_treatmentResidualMean hε_mem hε_cov hε_var i.succ,
    variance_treatmentResidualMean hε_mem hε_cov hε_var 0]; ring

theorem covariance_dunnettContrast_randomIntercept [IsProbabilityMeasure P] {p n : ℕ}
    (hn : n ≠ 0) {μ : Fin (p + 1) → ℝ} {b : Fin n → Ω → ℝ}
    {ε : Fin (p + 1) → Fin n → Ω → ℝ} {σSq : ℝ}
    (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hε_cov : ∀ i₁ i₂ j₁ j₂, (i₁, j₁) ≠ (i₂, j₂) → cov[ε i₁ j₁, ε i₂ j₂; P] = 0)
    (hε_var : ∀ i j, Var[ε i j; P] = σSq) {i k : Fin p} (hik : i ≠ k) :
    cov[dunnettContrast (randomInterceptResponse μ b ε) i,
      dunnettContrast (randomInterceptResponse μ b ε) k; P] = σSq / (n : ℝ) := by
  have hm (l : Fin (p + 1)) : MemLp (fun ω ↦ (∑ j : Fin n, ε l j ω) / (n : ℝ)) 2 P :=
    memLp_finsetAvg (fun j ↦ hε_mem l j) _
  rw [funext (dunnettContrast_randomIntercept hn μ b ε i),
    funext (dunnettContrast_randomIntercept hn μ b ε k),
    covariance_fun_const_add_sub _ _ (hm i.succ) (hm 0) (hm k.succ)
      (covariance_treatmentResidualMean_eq_zero hε_mem hε_cov (Fin.succ_injective p |>.ne hik))
      (covariance_treatmentResidualMean_eq_zero hε_mem hε_cov (Fin.succ_ne_zero i))
      (covariance_treatmentResidualMean_eq_zero hε_mem hε_cov (Fin.succ_ne_zero k).symm),
    variance_treatmentResidualMean hε_mem hε_cov hε_var 0]

theorem pearsonCorr_dunnettContrast_randomIntercept [IsProbabilityMeasure P] {p n : ℕ}
    (hn : n ≠ 0) {μ : Fin (p + 1) → ℝ} {b : Fin n → Ω → ℝ}
    {ε : Fin (p + 1) → Fin n → Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hε_mem : ∀ i j, MemLp (ε i j) 2 P)
    (hε_cov : ∀ i₁ i₂ j₁ j₂, (i₁, j₁) ≠ (i₂, j₂) → cov[ε i₁ j₁, ε i₂ j₂; P] = 0)
    (hε_var : ∀ i j, Var[ε i j; P] = σSq) {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr (dunnettContrast (randomInterceptResponse μ b ε) i)
      (dunnettContrast (randomInterceptResponse μ b ε) k) P = 1 / 2 := by
  have hv : 0 < σSq / (n : ℝ) := div_pos hσ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  refine pearsonCorr_eq_half_of_moments hv ?_ ?_
    (covariance_dunnettContrast_randomIntercept hn hε_mem hε_cov hε_var hik)
  · rw [variance_dunnettContrast_randomIntercept hn hε_mem hε_cov hε_var i]; ring
  · rw [variance_dunnettContrast_randomIntercept hn hε_mem hε_cov hε_var k]; ring

/-- Both fixed treatment effects `μ_i` and random subject effects `b_j` cancel identically in
the two-way interaction residual `Y_{ij} - Ybar_{i·} - Ybar_{·j} + Ybar_{··}` (`eq:mse`). -/
theorem twoWayInteractionResidual_randomIntercept {p n : ℕ} (hn : n ≠ 0)
    (μ : Fin (p + 1) → ℝ) (b : Fin n → ℝ) (ε : Fin (p + 1) → Fin n → ℝ)
    (i : Fin (p + 1)) (j : Fin n) :
    twoWayInteractionResidual (fun i' j' ↦ μ i' + b j' + ε i' j') i j =
      twoWayInteractionResidual ε i j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp' : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hpn' : (((p + 1) * n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero p) hn)
  simp only [twoWayInteractionResidual_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp; simp only [← Finset.mul_sum]; ring

/-- Sphericity (`prop:sphere`): if every pairwise difference `Y_i - Y_j` (`i ≠ j`) has constant
positive variance `v`, then `Var(Y_i - Y_0) = v`, `Cov(Y_i - Y_0, Y_k - Y_0) = v / 2`, and
`Corr(Y_i - Y_0, Y_k - Y_0) = 1 / 2` for `i ≠ k`. -/
theorem pearsonCorr_baselineContrast_of_sphericity [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hY : ∀ i, MemLp (Y i) 2 P)
    (hsph : ∀ i j : Fin (p + 1), i ≠ j → Var[fun ω ↦ Y i ω - Y j ω; P] = v)
    {i k : Fin p} (hik : i ≠ k) :
    Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] = v ∧
      cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] = v / 2 ∧
      pearsonCorr (fun ω ↦ Y i.succ ω - Y 0 ω) (fun ω ↦ Y k.succ ω - Y 0 ω) P = 1 / 2 := by
  have hVi : Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] = v := hsph i.succ 0 (Fin.succ_ne_zero i)
  have hVk : Var[fun ω ↦ Y k.succ ω - Y 0 ω; P] = v := hsph k.succ 0 (Fin.succ_ne_zero k)
  have hVik : Var[fun ω ↦ Y i.succ ω - Y k.succ ω; P] = v :=
    hsph i.succ k.succ (Fin.succ_injective p |>.ne hik)
  have hdiff : (fun ω ↦ Y i.succ ω - Y k.succ ω) =
      (fun ω ↦ Y i.succ ω - Y 0 ω) - (fun ω ↦ Y k.succ ω - Y 0 ω) := by ext ω; simp
  have hpol : Var[fun ω ↦ Y i.succ ω - Y k.succ ω; P] =
      Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] -
        2 * cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] +
        Var[fun ω ↦ Y k.succ ω - Y 0 ω; P] :=
    hdiff ▸ variance_sub ((hY i.succ).sub (hY 0)) ((hY k.succ).sub (hY 0))
  have hcov : cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] = v / 2 := by linarith
  refine ⟨hVi, hcov, pearsonCorr_eq_half_of_moments (half_pos hv) ?_ ?_ hcov⟩
  · rw [hVi]; ring
  · rw [hVk]; ring

/-- Compound symmetry (`prop:cs`): common variance `τ² > 0` and common off-diagonal covariance
`ρ_Y τ²` (`ρ_Y < 1`) imply contrast correlation `1 / 2`. -/
theorem pearsonCorr_baselineContrast_of_compoundSymmetry [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {τSq ρY : ℝ} (hτ : 0 < τSq) (hρ : ρY < 1)
    (hY : ∀ i, MemLp (Y i) 2 P)
    (hvar : ∀ i : Fin (p + 1), Var[Y i; P] = τSq)
    (hcov : ∀ i j : Fin (p + 1), i ≠ j → cov[Y i, Y j; P] = ρY * τSq)
    {i k : Fin p} (hik : i ≠ k) :
    Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] = 2 * τSq * (1 - ρY) ∧
      cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] = τSq * (1 - ρY) ∧
      pearsonCorr (fun ω ↦ Y i.succ ω - Y 0 ω) (fun ω ↦ Y k.succ ω - Y 0 ω) P = 1 / 2 := by
  have hv : 0 < 2 * τSq * (1 - ρY) := by nlinarith
  have hsph : ∀ a b : Fin (p + 1), a ≠ b → Var[fun ω ↦ Y a ω - Y b ω; P] = 2 * τSq * (1 - ρY) := by
    intro a b hab
    rw [variance_fun_sub (hY a) (hY b), hvar a, hvar b, hcov a b hab]; ring
  obtain ⟨hV, hc, hcorr⟩ := pearsonCorr_baselineContrast_of_sphericity hv hY hsph hik
  exact ⟨hV, by linarith, hcorr⟩

end BalancedRandomIntercept

/-! ### 2. Unequal Replication with Block Cancellation (`sec:alloc`) -/

section UnequalReplication

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Dunnett contrast `D_i = Ybar_{i··} - Ybar_{0··}` when treatment `i` is replicated `r i`
times within each of `n` subjects (`sec:alloc`). -/
noncomputable def unbalancedReplicationContrast {p n : ℕ} (r : Fin (p + 1) → ℕ)
    (Y : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ) (i : Fin p) (ω : Ω) : ℝ :=
  (∑ j : Fin n, (∑ m : Fin (r i.succ), Y i.succ j m ω) / (r i.succ : ℝ)) / (n : ℝ) -
    (∑ j : Fin n, (∑ m : Fin (r 0), Y 0 j m ω) / (r 0 : ℝ)) / (n : ℝ)

/-- Factor loading `λ_i = (1 + r_0 / r_i)^(-1/2)` for unequal replication (`eq:lambda`). -/
noncomputable def unequalReplicationLoading (r₀ rᵢ : ℝ) : ℝ :=
  (1 + r₀ / rᵢ) ^ (-(1 / 2 : ℝ))

theorem unequalReplicationLoading_def (r₀ rᵢ : ℝ) :
    unequalReplicationLoading r₀ rᵢ = (1 + r₀ / rᵢ) ^ (-(1 / 2 : ℝ)) := by
  unfold unequalReplicationLoading; rfl

/-- Subject random effects `b_j` cancel identically under unequal within-subject replication
(`sec:alloc`). -/
theorem unbalancedReplicationContrast_block_cancel {p n : ℕ} (hn : n ≠ 0)
    {r : Fin (p + 1) → ℕ} (hr : ∀ l, r l ≠ 0)
    (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    (ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ) (i : Fin p) (ω : Ω) :
    unbalancedReplicationContrast r
      (fun l j m ω' ↦ μ l + b j ω' + ε l j m ω') i ω =
      (μ i.succ - μ 0) +
        ((∑ j : Fin n, (∑ m : Fin (r i.succ), ε i.succ j m ω) / (r i.succ : ℝ)) / (n : ℝ) -
          (∑ j : Fin n, (∑ m : Fin (r 0), ε 0 j m ω) / (r 0 : ℝ)) / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hri : (r i.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hr i.succ)
  have hr0 : (r 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hr 0)
  simp only [unbalancedReplicationContrast, Finset.sum_add_distrib, add_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

private lemma memLp_unbalResidualMean {p n : ℕ}
    {r : Fin (p + 1) → ℕ} {ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ}
    (hε_mem : ∀ l j m, MemLp (ε l j m) 2 P) (l : Fin (p + 1)) :
    MemLp (fun ω ↦ (∑ j : Fin n, (∑ m : Fin (r l), ε l j m ω) / (r l : ℝ)) / (n : ℝ)) 2 P :=
  memLp_finsetAvg (fun j ↦ memLp_finsetAvg (fun m ↦ hε_mem l j m) _) _

private lemma variance_unbalResidualMean [IsFiniteMeasure P] {p n : ℕ}
    {r : Fin (p + 1) → ℕ} (hn : n ≠ 0) (hr : ∀ l, r l ≠ 0)
    {ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ} {σSq : ℝ}
    (hε_mem : ∀ l j m, MemLp (ε l j m) 2 P)
    (hε_cov : ∀ l₁ j₁ m₁ l₂ j₂ m₂,
      (⟨l₁, j₁, m₁⟩ : Σ l, Fin n × Fin (r l)) ≠ ⟨l₂, j₂, m₂⟩ →
      cov[ε l₁ j₁ m₁, ε l₂ j₂ m₂; P] = 0)
    (hε_var : ∀ l j m, Var[ε l j m; P] = σSq) (l : Fin (p + 1)) :
    Var[fun ω ↦ (∑ j : Fin n, (∑ m : Fin (r l), ε l j m ω) / (r l : ℝ)) / (n : ℝ); P] =
      σSq / ((n : ℝ) * (r l : ℝ)) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have _ : Nonempty (Fin (r l)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (hr l))
  have hrow := variance_finsetAvg_of_pairwise_cov_eq_zero
    (fun j ↦ memLp_finsetAvg (fun m ↦ hε_mem l j m) (r l : ℝ))
    (fun j ↦ by
      simpa only [Fintype.card_fin] using variance_finsetAvg_of_pairwise_cov_eq_zero
        (fun m ↦ hε_mem l j m) (fun m ↦ hε_var l j m)
        (fun m₁ m₂ hm ↦ hε_cov l j m₁ l j m₂ (fun h ↦ hm (by cases h; rfl))))
    (fun j₁ j₂ hj ↦ by
      have hc := covariance_finsetAvg_eq_zero (fun m ↦ hε_mem l j₁ m) (fun m ↦ hε_mem l j₂ m)
        (fun m₁ m₂ ↦ hε_cov l j₁ m₁ l j₂ m₂ (fun h ↦ hj (by cases h; rfl)))
      simpa only [Fintype.card_fin] using hc)
  simpa only [Fintype.card_fin, div_div, mul_comm] using hrow

private lemma covariance_unbalResidualMean_eq_zero [IsFiniteMeasure P] {p n : ℕ}
    {r : Fin (p + 1) → ℕ} {ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ}
    (hε_mem : ∀ l j m, MemLp (ε l j m) 2 P)
    (hε_cov : ∀ l₁ j₁ m₁ l₂ j₂ m₂,
      (⟨l₁, j₁, m₁⟩ : Σ l, Fin n × Fin (r l)) ≠ ⟨l₂, j₂, m₂⟩ →
      cov[ε l₁ j₁ m₁, ε l₂ j₂ m₂; P] = 0)
    {l₁ l₂ : Fin (p + 1)} (hl : l₁ ≠ l₂) :
    cov[fun ω ↦ (∑ j : Fin n, (∑ m : Fin (r l₁), ε l₁ j m ω) / (r l₁ : ℝ)) / (n : ℝ),
      fun ω ↦ (∑ j : Fin n, (∑ m : Fin (r l₂), ε l₂ j m ω) / (r l₂ : ℝ)) / (n : ℝ); P] = 0 := by
  have h := covariance_finsetAvg_eq_zero
    (fun j ↦ memLp_finsetAvg (fun m ↦ hε_mem l₁ j m) (r l₁ : ℝ))
    (fun j ↦ memLp_finsetAvg (fun m ↦ hε_mem l₂ j m) (r l₂ : ℝ))
    (fun j₁ j₂ ↦ by
      have hc := covariance_finsetAvg_eq_zero (fun m ↦ hε_mem l₁ j₁ m) (fun m ↦ hε_mem l₂ j₂ m)
        (fun m₁ m₂ ↦ hε_cov l₁ j₁ m₁ l₂ j₂ m₂ (fun h ↦ hl (by cases h; rfl)))
      simpa only [Fintype.card_fin] using hc)
  simpa only [Fintype.card_fin] using h

/-- Contrast variance `Var(D_i) = (σ² / n)(1 / r_i + 1 / r_0)` and covariance
`Cov(D_i, D_k) = σ² / (n r_0)` under unequal replication (`eq:var-unbal`). -/
theorem variance_unbalancedReplicationContrast [IsProbabilityMeasure P] {p n : ℕ}
    (hn : n ≠ 0) {r : Fin (p + 1) → ℕ} (hr : ∀ l, r l ≠ 0)
    (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    {ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ} {σSq : ℝ}
    (hε_mem : ∀ l j m, MemLp (ε l j m) 2 P)
    (hε_cov : ∀ l₁ j₁ m₁ l₂ j₂ m₂,
      (⟨l₁, j₁, m₁⟩ : Σ l, Fin n × Fin (r l)) ≠ ⟨l₂, j₂, m₂⟩ →
      cov[ε l₁ j₁ m₁, ε l₂ j₂ m₂; P] = 0)
    (hε_var : ∀ l j m, Var[ε l j m; P] = σSq) (i : Fin p) :
    Var[unbalancedReplicationContrast r
      (fun l j m ω ↦ μ l + b j ω + ε l j m ω) i; P] =
      (σSq / (n : ℝ)) * (1 / (r i.succ : ℝ) + 1 / (r 0 : ℝ)) := by
  rw [funext (unbalancedReplicationContrast_block_cancel hn hr μ b ε i),
    variance_fun_const_add_sub _ (memLp_unbalResidualMean hε_mem i.succ)
      (memLp_unbalResidualMean hε_mem 0)
      (covariance_unbalResidualMean_eq_zero hε_mem hε_cov (Fin.succ_ne_zero i)),
    variance_unbalResidualMean hn hr hε_mem hε_cov hε_var i.succ,
    variance_unbalResidualMean hn hr hε_mem hε_cov hε_var 0]
  ring

theorem covariance_unbalancedReplicationContrast [IsProbabilityMeasure P] {p n : ℕ}
    (hn : n ≠ 0) {r : Fin (p + 1) → ℕ} (hr : ∀ l, r l ≠ 0)
    (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    {ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ} {σSq : ℝ}
    (hε_mem : ∀ l j m, MemLp (ε l j m) 2 P)
    (hε_cov : ∀ l₁ j₁ m₁ l₂ j₂ m₂,
      (⟨l₁, j₁, m₁⟩ : Σ l, Fin n × Fin (r l)) ≠ ⟨l₂, j₂, m₂⟩ →
      cov[ε l₁ j₁ m₁, ε l₂ j₂ m₂; P] = 0)
    (hε_var : ∀ l j m, Var[ε l j m; P] = σSq) {i k : Fin p} (hik : i ≠ k) :
    cov[unbalancedReplicationContrast r (fun l j m ω ↦ μ l + b j ω + ε l j m ω) i,
      unbalancedReplicationContrast r (fun l j m ω ↦ μ l + b j ω + ε l j m ω) k; P] =
      σSq / ((n : ℝ) * (r 0 : ℝ)) := by
  rw [funext (unbalancedReplicationContrast_block_cancel hn hr μ b ε i),
    funext (unbalancedReplicationContrast_block_cancel hn hr μ b ε k),
    covariance_fun_const_add_sub _ _ (memLp_unbalResidualMean hε_mem i.succ)
      (memLp_unbalResidualMean hε_mem 0) (memLp_unbalResidualMean hε_mem k.succ)
      (covariance_unbalResidualMean_eq_zero hε_mem hε_cov (Fin.succ_injective p |>.ne hik))
      (covariance_unbalResidualMean_eq_zero hε_mem hε_cov (Fin.succ_ne_zero i))
      (covariance_unbalResidualMean_eq_zero hε_mem hε_cov (Fin.succ_ne_zero k).symm),
    variance_unbalResidualMean hn hr hε_mem hε_cov hε_var 0]

private lemma unequalReplicationLoading_eq_sqrt {r₀ rᵢ : ℝ} (hr₀ : 0 < r₀) (hrᵢ : 0 < rᵢ) :
    unequalReplicationLoading r₀ rᵢ = √((1 / r₀) / (1 / rᵢ + 1 / r₀)) := by
  have hpos : 0 < 1 + r₀ / rᵢ := by positivity
  rw [unequalReplicationLoading_def, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  congr 1; field_simp; ring

/-- Product correlation `Corr(D_i, D_k) = λ_i λ_k` with `λ_i = (1 + r_0 / r_i)^(-1/2)`
(`eq:lambda`), and equicorrelated collapse `1 / (1 + r_0 / r)` when `r_1 = ··· = r_p = r`. -/
theorem pearsonCorr_unbalancedReplicationContrast [IsProbabilityMeasure P] {p n : ℕ}
    (hn : n ≠ 0) {r : Fin (p + 1) → ℕ} (hr : ∀ l, r l ≠ 0)
    (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    {ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hε_mem : ∀ l j m, MemLp (ε l j m) 2 P)
    (hε_cov : ∀ l₁ j₁ m₁ l₂ j₂ m₂,
      (⟨l₁, j₁, m₁⟩ : Σ l, Fin n × Fin (r l)) ≠ ⟨l₂, j₂, m₂⟩ →
      cov[ε l₁ j₁ m₁, ε l₂ j₂ m₂; P] = 0)
    (hε_var : ∀ l j m, Var[ε l j m; P] = σSq) {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr
      (unbalancedReplicationContrast r (fun l j m ω ↦ μ l + b j ω + ε l j m ω) i)
      (unbalancedReplicationContrast r (fun l j m ω ↦ μ l + b j ω + ε l j m ω) k) P =
      unequalReplicationLoading (r 0) (r i.succ) *
        unequalReplicationLoading (r 0) (r k.succ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr0 : (0 : ℝ) < r 0 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hr 0))
  have hri : (0 : ℝ) < r i.succ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hr i.succ))
  have hrk : (0 : ℝ) < r k.succ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hr k.succ))
  have hc_eq : σSq / ((n : ℝ) * (r 0 : ℝ)) = (σSq / (n : ℝ)) * (1 / (r 0 : ℝ)) := by ring
  rw [pearsonCorr_def,
    covariance_unbalancedReplicationContrast hn hr μ b hε_mem hε_cov hε_var hik,
    variance_unbalancedReplicationContrast hn hr μ b hε_mem hε_cov hε_var i,
    variance_unbalancedReplicationContrast hn hr μ b hε_mem hε_cov hε_var k,
    unequalReplicationLoading_eq_sqrt hr0 hri, unequalReplicationLoading_eq_sqrt hr0 hrk,
    hc_eq, add_comm (1 / (r i.succ : ℝ)), add_comm (1 / (r k.succ : ℝ)),
    mul_add (σSq / (n : ℝ)), mul_add (σSq / (n : ℝ)),
    div_sqrt_mul_sqrt_eq_sqrt_div (by positivity)]
  congr 1 <;> congr 1 <;> field_simp

theorem pearsonCorr_unbalancedReplicationContrast_equal_treatments [IsProbabilityMeasure P]
    {p n : ℕ} (hn : n ≠ 0) {r : Fin (p + 1) → ℕ} {rₜ : ℕ} (hr₀ : r 0 ≠ 0) (hrt : rₜ ≠ 0)
    (hr_eq : ∀ i : Fin p, r i.succ = rₜ)
    (μ : Fin (p + 1) → ℝ) (b : Fin n → Ω → ℝ)
    {ε : (i : Fin (p + 1)) → Fin n → Fin (r i) → Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hε_mem : ∀ l j m, MemLp (ε l j m) 2 P)
    (hε_cov : ∀ l₁ j₁ m₁ l₂ j₂ m₂,
      (⟨l₁, j₁, m₁⟩ : Σ l, Fin n × Fin (r l)) ≠ ⟨l₂, j₂, m₂⟩ →
      cov[ε l₁ j₁ m₁, ε l₂ j₂ m₂; P] = 0)
    (hε_var : ∀ l j m, Var[ε l j m; P] = σSq) {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr
      (unbalancedReplicationContrast r (fun l j m ω ↦ μ l + b j ω + ε l j m ω) i)
      (unbalancedReplicationContrast r (fun l j m ω ↦ μ l + b j ω + ε l j m ω) k) P =
      1 / (1 + (r 0 : ℝ) / (rₜ : ℝ)) := by
  have hr : ∀ l, r l ≠ 0 := fun l ↦ Fin.cases hr₀ (fun i ↦ hr_eq i ▸ hrt) l
  rw [pearsonCorr_unbalancedReplicationContrast hn hr μ b hσ hε_mem hε_cov hε_var hik,
    hr_eq i, hr_eq k]
  have hpos : 0 < 1 + (r 0 : ℝ) / (rₜ : ℝ) := by positivity
  rw [unequalReplicationLoading_def, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
    ← mul_inv, Real.mul_self_sqrt (by positivity), one_div]

end UnequalReplication

/-! ### 3. Heterogeneous Compound Symmetry & Heteroscedastic Residuals (`sec:cov-csh`) -/

section HeterogeneousCompoundSymmetry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Heterogeneous compound symmetry representation
`Y_j = μ_j + σ_j (√ρ U + √(1 - ρ) V_j)` (`eq:csh-rep`). -/
noncomputable def cshResponse {p : ℕ} (μ σ : Fin (p + 1) → ℝ) (ρ : ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) (j : Fin (p + 1)) (ω : Ω) : ℝ :=
  μ j + σ j * (√ρ * U ω + √(1 - ρ) * V j ω)

theorem cshResponse_def {p : ℕ} (μ σ : Fin (p + 1) → ℝ) (ρ : ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) :
    cshResponse μ σ ρ U V = fun j ω ↦ μ j + σ j * (√ρ * U ω + √(1 - ρ) * V j ω) := by
  unfold cshResponse; rfl

@[simp]
theorem cshResponse_apply {p : ℕ} (μ σ : Fin (p + 1) → ℝ) (ρ : ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) (j : Fin (p + 1)) (ω : Ω) :
    cshResponse μ σ ρ U V j ω = μ j + σ j * (√ρ * U ω + √(1 - ρ) * V j ω) := by
  unfold cshResponse; rfl

/-- Marginal variance `Var(Y_j) = σ_j²` and pairwise covariance `Cov(Y_j, Y_k) = ρ σ_j σ_k`
(`j ≠ k`) under heterogeneous compound symmetry (`eq:csh-cov`). -/
theorem variance_cshResponse [IsProbabilityMeasure P] {p : ℕ}
    {μ σ : Fin (p + 1) → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P)
    (hU_var : Var[U; P] = 1) (hV_var : ∀ j, Var[V j; P] = 1)
    (hUV_cov : ∀ j, cov[U, V j; P] = 0) (j : Fin (p + 1)) :
    Var[cshResponse μ σ ρ U V j; P] = σ j ^ 2 := by
  have heq : cshResponse μ σ ρ U V j =
      fun ω ↦ μ j + ((σ j * √ρ) * U ω + (σ j * √(1 - ρ)) * V j ω) := by
    ext ω; simp only [cshResponse_apply]; ring
  rw [heq, variance_fun_const_add_linear2 _ _ _ hU (hV j) (hUV_cov j),
    hU_var, hV_var, mul_pow, mul_pow, Real.sq_sqrt hρ0, Real.sq_sqrt (sub_nonneg.mpr hρ1)]; ring

theorem covariance_cshResponse [IsProbabilityMeasure P] {p : ℕ}
    {μ σ : Fin (p + 1) → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P)
    (hU_var : Var[U; P] = 1)
    (hUV_cov : ∀ j, cov[U, V j; P] = 0)
    (hVV_cov : ∀ j k, j ≠ k → cov[V j, V k; P] = 0)
    {j k : Fin (p + 1)} (hjk : j ≠ k) :
    cov[cshResponse μ σ ρ U V j, cshResponse μ σ ρ U V k; P] = ρ * σ j * σ k := by
  have heq (l : Fin (p + 1)) : cshResponse μ σ ρ U V l =
      fun ω ↦ μ l + ((σ l * √ρ) * U ω + (σ l * √(1 - ρ)) * V l ω) := by
    ext ω; simp only [cshResponse_apply]; ring
  rw [heq j, heq k, covariance_fun_const_add_linear2 _ _ _ _ _ _ hU (hV j) hU (hV k)
      (hUV_cov k) (by rw [covariance_comm]; exact hUV_cov j),
    covariance_self hU.aemeasurable, hU_var, hVV_cov j k hjk]
  have hsq : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ0
  calc
    σ j * √ρ * (σ k * √ρ) * 1 + σ j * √(1 - ρ) * (σ k * √(1 - ρ)) * 0
      = σ j * σ k * (√ρ * √ρ) := by ring
    _ = ρ * σ j * σ k := by rw [hsq]; ring

private lemma memLp_cshResponse [IsFiniteMeasure P] {p : ℕ} (μ σ : Fin (p + 1) → ℝ) (ρ : ℝ)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P) (j : Fin (p + 1)) :
    MemLp (cshResponse μ σ ρ U V j) 2 P :=
  (memLp_const _).add (((hU.const_mul _).add ((hV j).const_mul _)).const_mul _)

/-- Contrast variance `Var(D_i) = σ_i² + σ_0² - 2 ρ σ_i σ_0` and covariance
`Cov(D_i, D_k) = ρ (σ_i - σ_0)(σ_k - σ_0) + (1 - ρ) σ_0²` (`eq:csh-moments`),
reducing to correlation `1 / 2` when all `σ_j` are equal. -/
theorem variance_baselineContrast_csh [IsProbabilityMeasure P] {p : ℕ}
    {μ σ : Fin (p + 1) → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P)
    (hU_var : Var[U; P] = 1) (hV_var : ∀ j, Var[V j; P] = 1)
    (hUV_cov : ∀ j, cov[U, V j; P] = 0)
    (hVV_cov : ∀ j k, j ≠ k → cov[V j, V k; P] = 0) (i : Fin p) :
    Var[fun ω ↦ cshResponse μ σ ρ U V i.succ ω - cshResponse μ σ ρ U V 0 ω; P] =
      σ i.succ ^ 2 + σ 0 ^ 2 - 2 * ρ * σ i.succ * σ 0 := by
  rw [variance_fun_sub (memLp_cshResponse μ σ ρ hU hV i.succ) (memLp_cshResponse μ σ ρ hU hV 0),
    variance_cshResponse hρ0 hρ1 hU hV hU_var hV_var hUV_cov i.succ,
    variance_cshResponse hρ0 hρ1 hU hV hU_var hV_var hUV_cov 0,
    covariance_cshResponse hρ0 hU hV hU_var hUV_cov hVV_cov (Fin.succ_ne_zero i)]; ring

theorem covariance_baselineContrast_csh [IsProbabilityMeasure P] {p : ℕ}
    {μ σ : Fin (p + 1) → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P)
    (hU_var : Var[U; P] = 1) (hV_var : ∀ j, Var[V j; P] = 1)
    (hUV_cov : ∀ j, cov[U, V j; P] = 0)
    (hVV_cov : ∀ j k, j ≠ k → cov[V j, V k; P] = 0) {i k : Fin p} (hik : i ≠ k) :
    cov[fun ω ↦ cshResponse μ σ ρ U V i.succ ω - cshResponse μ σ ρ U V 0 ω,
      fun ω ↦ cshResponse μ σ ρ U V k.succ ω - cshResponse μ σ ρ U V 0 ω; P] =
      ρ * (σ i.succ - σ 0) * (σ k.succ - σ 0) + (1 - ρ) * σ 0 ^ 2 := by
  rw [covariance_fun_sub_fun_sub (memLp_cshResponse μ σ ρ hU hV i.succ)
      (memLp_cshResponse μ σ ρ hU hV 0) (memLp_cshResponse μ σ ρ hU hV k.succ)
      (memLp_cshResponse μ σ ρ hU hV 0),
    covariance_cshResponse hρ0 hU hV hU_var hUV_cov hVV_cov (Fin.succ_injective p |>.ne hik),
    covariance_cshResponse hρ0 hU hV hU_var hUV_cov hVV_cov (Fin.succ_ne_zero i),
    covariance_cshResponse hρ0 hU hV hU_var hUV_cov hVV_cov (Fin.succ_ne_zero k).symm,
    covariance_self (memLp_cshResponse μ σ ρ hU hV 0).aemeasurable,
    variance_cshResponse hρ0 hρ1 hU hV hU_var hV_var hUV_cov 0]; ring

theorem pearsonCorr_baselineContrast_csh_equal_sd [IsProbabilityMeasure P] {p : ℕ}
    {μ σ : Fin (p + 1) → ℝ} {σ₀ ρ : ℝ} (hσ₀ : 0 < σ₀) (hσ_eq : ∀ j, σ j = σ₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P)
    (hU_var : Var[U; P] = 1) (hV_var : ∀ j, Var[V j; P] = 1)
    (hUV_cov : ∀ j, cov[U, V j; P] = 0)
    (hVV_cov : ∀ j k, j ≠ k → cov[V j, V k; P] = 0) {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr
      (fun ω ↦ cshResponse μ σ ρ U V i.succ ω - cshResponse μ σ ρ U V 0 ω)
      (fun ω ↦ cshResponse μ σ ρ U V k.succ ω - cshResponse μ σ ρ U V 0 ω) P = 1 / 2 := by
  have hv : 0 < σ₀ ^ 2 * (1 - ρ) := mul_pos (sq_pos_of_pos hσ₀) (sub_pos.mpr hρ1)
  refine pearsonCorr_eq_half_of_moments hv ?_ ?_ ?_
  · rw [variance_baselineContrast_csh hρ0 hρ1.le hU hV hU_var hV_var hUV_cov hVV_cov i,
      hσ_eq i.succ, hσ_eq 0]; ring
  · rw [variance_baselineContrast_csh hρ0 hρ1.le hU hV hU_var hV_var hUV_cov hVV_cov k,
      hσ_eq k.succ, hσ_eq 0]; ring
  · rw [covariance_baselineContrast_csh hρ0 hρ1.le hU hV hU_var hV_var hUV_cov hVV_cov hik,
      hσ_eq i.succ, hσ_eq k.succ, hσ_eq 0]; ring

/-- Heteroscedastic residual model with common subject effect (`Var(ε_j) = ψ_j > 0`,
`sec:cov-csh`): `Corr(D_i, D_k) = √(ψ_0 / (ψ_0 + ψ_i)) √(ψ_0 / (ψ_0 + ψ_k))`. -/
theorem pearsonCorr_baselineContrast_heteroscedasticResidual [IsProbabilityMeasure P]
    {p : ℕ} {μ ψ : Fin (p + 1) → ℝ} (hψ : ∀ j, 0 < ψ j)
    {b : Ω → ℝ} {ε : Fin (p + 1) → Ω → ℝ}
    (hε : ∀ j, MemLp (ε j) 2 P)
    (hε_var : ∀ j, Var[ε j; P] = ψ j)
    (hε_cov : ∀ j k, j ≠ k → cov[ε j, ε k; P] = 0) {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr
      (fun ω ↦ (μ i.succ + b ω + ε i.succ ω) - (μ 0 + b ω + ε 0 ω))
      (fun ω ↦ (μ k.succ + b ω + ε k.succ ω) - (μ 0 + b ω + ε 0 ω)) P =
      √(ψ 0 / (ψ 0 + ψ i.succ)) * √(ψ 0 / (ψ 0 + ψ k.succ)) := by
  have heq (l : Fin p) :
      (fun ω ↦ (μ l.succ + b ω + ε l.succ ω) - (μ 0 + b ω + ε 0 ω)) =
        fun ω ↦ (μ l.succ - μ 0) + (ε l.succ ω - ε 0 ω) := by ext ω; ring
  have hvar (l : Fin p) :
      Var[fun ω ↦ (μ l.succ + b ω + ε l.succ ω) - (μ 0 + b ω + ε 0 ω); P] =
        ψ l.succ + ψ 0 := by
    rw [heq l, variance_fun_const_add_sub _ (hε l.succ) (hε 0)
      (hε_cov l.succ 0 (Fin.succ_ne_zero l)), hε_var l.succ, hε_var 0]
  have hcov :
      cov[fun ω ↦ (μ i.succ + b ω + ε i.succ ω) - (μ 0 + b ω + ε 0 ω),
        fun ω ↦ (μ k.succ + b ω + ε k.succ ω) - (μ 0 + b ω + ε 0 ω); P] = ψ 0 := by
    rw [heq i, heq k, covariance_fun_const_add_sub _ _ (hε i.succ) (hε 0) (hε k.succ)
      (hε_cov i.succ k.succ (Fin.succ_injective p |>.ne hik))
      (hε_cov i.succ 0 (Fin.succ_ne_zero i))
      (hε_cov 0 k.succ (Fin.succ_ne_zero k).symm), hε_var 0]
  rw [pearsonCorr_def, hcov, hvar i, hvar k, add_comm (ψ i.succ), add_comm (ψ k.succ),
    div_sqrt_mul_sqrt_eq_sqrt_div (hψ 0).le]

end HeterogeneousCompoundSymmetry

end

end Papers.arxiv_2610_26115
