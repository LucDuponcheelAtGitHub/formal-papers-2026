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

public import Papers.arxiv_2610_26115.OneWayModels

/-!
# Structured Linear Mixed-Model Covariances (`arXiv:2610.26115`)

Formalizes the second-moment and contrast-correlation results of Section 2.4 (`sec:cov-ar`
through `sec:cov-het`) under standard Lean axioms:

1. **AR(1), Toeplitz, and order-1 ante-dependence (`sec:cov-ar`, `eq:ar-cov`, `eq:ar-two`)**:
   contrast second moments, the `p = 2` correlation `√(1 + ρ) / 2`, and non-existence of product
   loadings for `p ≥ 4` when `0 < ρ < 1`.
2. **Random slope & factor-analytic order-1 residual (`sec:cov-slope`, `eq:rs-z`,
   `eq:rs-moments`, `eq:fa-rep`)**: contrast second moments and specializations to CSH and
   random slope.
3. **Kronecker products (`sec:cov-kron`), unstructured covariance (`sec:cov-un`), and
   heteroscedastic independent groups (`sec:cov-het`, `eq:het-lambda`)**: marginal Kronecker
   proportionality, cellwise `CS(ρ) ⊗ Σ_E` cancellation
   (`pearsonCorr_kroneckerCS_same_level`, `pearsonCorr_kroneckerCS_same_treatment`,
   `pearsonCorr_kroneckerCS_cross`), unstructured contrasts, and heteroscedastic group loadings.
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

/-! ### 1. AR(1), Toeplitz, and Order-1 Ante-Dependence (`sec:cov-ar`) -/

section AutoregressiveToeplitzAnteDependence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Toeplitz baseline contrast moments (`sec:cov-ar`): when `Cov(Y_j, Y_k) = σ² γ(|j - k|)`
with `γ(0) = 1`, `Var(D_i) = 2 σ² (1 - γ(i))` and
`Cov(D_i, D_k) = σ² (1 - γ(i) - γ(k) + γ(|i - k|))`. -/
theorem variance_baselineContrast_toeplitz [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {σSq : ℝ} {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin (p + 1),
      cov[Y j, Y k; P] = σSq * γ (Int.natAbs ((j : ℤ) - (k : ℤ))))
    (i : Fin p) :
    Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] = 2 * σSq * (1 - γ (i.succ : ℕ)) := by
  rw [variance_fun_sub (hY i.succ) (hY 0),
    ← covariance_self (hY i.succ).aemeasurable, ← covariance_self (hY 0).aemeasurable,
    hcov i.succ i.succ, hcov 0 0, hcov i.succ 0]
  simp only [sub_self, Int.natAbs_zero, hγ0, Fin.val_zero, Nat.cast_zero, sub_zero,
    Int.natAbs_natCast]; ring

theorem covariance_baselineContrast_toeplitz [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {σSq : ℝ} {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin (p + 1),
      cov[Y j, Y k; P] = σSq * γ (Int.natAbs ((j : ℤ) - (k : ℤ))))
    (i k : Fin p) :
    cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] =
      σSq * (1 - γ (i.succ : ℕ) - γ (k.succ : ℕ) + γ (Int.natAbs ((i : ℤ) - (k : ℤ)))) := by
  have habs : Int.natAbs (((i.succ : ℕ) : ℤ) - ((k.succ : ℕ) : ℤ)) =
      Int.natAbs ((i : ℤ) - (k : ℤ)) := by
    congr 1; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  rw [covariance_fun_sub_fun_sub (hY i.succ) (hY 0) (hY k.succ) (hY 0),
    hcov i.succ k.succ, hcov i.succ 0, hcov 0 k.succ, hcov 0 0, habs]
  simp only [sub_self, Int.natAbs_zero, hγ0, Fin.val_zero, Nat.cast_zero, sub_zero, zero_sub,
    Int.natAbs_neg, Int.natAbs_natCast]; ring

/-- Stationary AR(1) baseline contrast variance `Var(D_i) = 2 σ² (1 - ρ^i)` and covariance
`Cov(D_i, D_k) = σ² (1 - ρ^i - ρ^k + ρ^|i - k|)` (`eq:ar-cov`). -/
theorem variance_baselineContrast_ar1 [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {σSq ρ : ℝ}
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin (p + 1),
      cov[Y j, Y k; P] = σSq * ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ)))
    (i : Fin p) :
    Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] = 2 * σSq * (1 - ρ ^ (i.succ : ℕ)) :=
  variance_baselineContrast_toeplitz (pow_zero ρ) hY hcov i

theorem covariance_baselineContrast_ar1 [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {σSq ρ : ℝ}
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin (p + 1),
      cov[Y j, Y k; P] = σSq * ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ)))
    (i k : Fin p) :
    cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] =
      σSq * (1 - ρ ^ (i.succ : ℕ) - ρ ^ (k.succ : ℕ) + ρ ^ Int.natAbs ((i : ℤ) - (k : ℤ))) :=
  covariance_baselineContrast_toeplitz (pow_zero ρ) hY hcov i k

/-- For `p = 2` follow-up levels under stationary AR(1), the contrast correlation simplifies to
`Corr(D_1, D_2) = √(1 + ρ) / 2` (`eq:ar-two`). -/
theorem pearsonCorr_baselineContrast_ar1_two [IsFiniteMeasure P]
    {Y : Fin 3 → Ω → ℝ} {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1)
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin 3,
      cov[Y j, Y k; P] = σSq * ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ))) :
    pearsonCorr (fun ω ↦ Y 1 ω - Y 0 ω) (fun ω ↦ Y 2 ω - Y 0 ω) P = √(1 + ρ) / 2 := by
  obtain ⟨hρ_gt, hρ_lt⟩ := abs_lt.mp hρ
  have h1m : 0 < 1 - ρ := by linarith
  have h1p : 0 < 1 + ρ := by linarith
  have hV1 : Var[fun ω ↦ Y 1 ω - Y 0 ω; P] = 2 * σSq * (1 - ρ) := by
    simpa using variance_baselineContrast_ar1 hY hcov (0 : Fin 2)
  have hV2 : Var[fun ω ↦ Y 2 ω - Y 0 ω; P] = 2 * σSq * (1 - ρ) * (1 + ρ) := by
    have h2 : Var[fun ω ↦ Y 2 ω - Y 0 ω; P] = 2 * σSq * (1 - ρ ^ 2) := by
      simpa using variance_baselineContrast_ar1 hY hcov (1 : Fin 2)
    rw [h2]; ring
  have hC12 : cov[fun ω ↦ Y 1 ω - Y 0 ω, fun ω ↦ Y 2 ω - Y 0 ω; P] =
      σSq * (1 - ρ) * (1 + ρ) := by
    have h12 : cov[fun ω ↦ Y 1 ω - Y 0 ω, fun ω ↦ Y 2 ω - Y 0 ω; P] =
        σSq * (1 - ρ ^ 1 - ρ ^ 2 + ρ ^ 1) := by
      simpa using covariance_baselineContrast_ar1 hY hcov (0 : Fin 2) (1 : Fin 2)
    rw [h12]; ring
  rw [pearsonCorr_def, hC12, hV1, hV2, Real.sqrt_mul (by positivity) (1 + ρ),
    ← mul_assoc (√(2 * σSq * (1 - ρ))), Real.mul_self_sqrt (by positivity)]
  calc
    σSq * (1 - ρ) * (1 + ρ) / (2 * σSq * (1 - ρ) * √(1 + ρ))
      = σSq * (1 - ρ) * (√(1 + ρ) * √(1 + ρ)) / (2 * σSq * (1 - ρ) * √(1 + ρ)) := by
        rw [Real.mul_self_sqrt h1p.le]
    _ = √(1 + ρ) / 2 := by field_simp

/-- Non-factorizability for `p ≥ 4` under AR(1) with `0 < ρ < 1` (`sec:cov-ar`): there does not
exist `λ : Fin p → ℝ` such that `Corr(D_i, D_k) = λ_i λ_k` for all `i ≠ k`. -/
theorem not_exists_product_loadings_ar1 [IsFiniteMeasure P] {p : ℕ} (hp : 4 ≤ p)
    {Y : Fin (p + 1) → Ω → ℝ} {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin (p + 1),
      cov[Y j, Y k; P] = σSq * ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ))) :
    ¬ ∃ lam : Fin p → ℝ, ∀ i k : Fin p, i ≠ k →
      pearsonCorr (fun ω ↦ Y i.succ ω - Y 0 ω) (fun ω ↦ Y k.succ ω - Y 0 ω) P =
        lam i * lam k := by
  rintro ⟨lam, hlam⟩
  let i₀ : Fin p := ⟨0, by omega⟩; let i₁ : Fin p := ⟨1, by omega⟩
  let i₂ : Fin p := ⟨2, by omega⟩; let i₃ : Fin p := ⟨3, by omega⟩
  have hprod :
      pearsonCorr (fun ω ↦ Y i₀.succ ω - Y 0 ω) (fun ω ↦ Y i₁.succ ω - Y 0 ω) P *
        pearsonCorr (fun ω ↦ Y i₂.succ ω - Y 0 ω) (fun ω ↦ Y i₃.succ ω - Y 0 ω) P =
      pearsonCorr (fun ω ↦ Y i₀.succ ω - Y 0 ω) (fun ω ↦ Y i₂.succ ω - Y 0 ω) P *
        pearsonCorr (fun ω ↦ Y i₁.succ ω - Y 0 ω) (fun ω ↦ Y i₃.succ ω - Y 0 ω) P := by
    rw [hlam i₀ i₁ (by simp [i₀, i₁]), hlam i₂ i₃ (by simp [i₂, i₃]),
      hlam i₀ i₂ (by simp [i₀, i₂]), hlam i₁ i₃ (by simp [i₁, i₃])]; ring
  have hV_pos (m : Fin p) : 0 < √Var[fun ω ↦ Y m.succ ω - Y 0 ω; P] := by
    refine Real.sqrt_pos.mpr ?_
    rw [variance_baselineContrast_ar1 hY hcov m]
    have hpow : ρ ^ (m.succ : ℕ) < 1 := pow_lt_one₀ hρ0.le hρ1 (Nat.succ_ne_zero m)
    nlinarith
  have hden_ne :
      (√Var[fun ω ↦ Y i₀.succ ω - Y 0 ω; P] * √Var[fun ω ↦ Y i₁.succ ω - Y 0 ω; P]) *
        (√Var[fun ω ↦ Y i₂.succ ω - Y 0 ω; P] * √Var[fun ω ↦ Y i₃.succ ω - Y 0 ω; P]) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hV_pos _).ne' (hV_pos _).ne')
      (mul_ne_zero (hV_pos _).ne' (hV_pos _).ne')
  simp only [pearsonCorr_def, div_mul_div_comm] at hprod
  rw [show (√Var[fun ω ↦ Y i₀.succ ω - Y 0 ω; P] * √Var[fun ω ↦ Y i₂.succ ω - Y 0 ω; P]) *
      (√Var[fun ω ↦ Y i₁.succ ω - Y 0 ω; P] * √Var[fun ω ↦ Y i₃.succ ω - Y 0 ω; P]) =
    (√Var[fun ω ↦ Y i₀.succ ω - Y 0 ω; P] * √Var[fun ω ↦ Y i₁.succ ω - Y 0 ω; P]) *
      (√Var[fun ω ↦ Y i₂.succ ω - Y 0 ω; P] *
        √Var[fun ω ↦ Y i₃.succ ω - Y 0 ω; P]) by ring] at hprod
  have hcov_eq := div_left_inj₀ hden_ne |>.mp hprod
  rw [covariance_baselineContrast_ar1 hY hcov i₀ i₁,
    covariance_baselineContrast_ar1 hY hcov i₂ i₃,
    covariance_baselineContrast_ar1 hY hcov i₀ i₂,
    covariance_baselineContrast_ar1 hY hcov i₁ i₃] at hcov_eq
  have halg :
      (σSq * (1 - ρ ^ 1 - ρ ^ 2 + ρ ^ 1)) * (σSq * (1 - ρ ^ 3 - ρ ^ 4 + ρ ^ 1)) =
        (σSq * (1 - ρ ^ 1 - ρ ^ 3 + ρ ^ 2)) * (σSq * (1 - ρ ^ 2 - ρ ^ 4 + ρ ^ 2)) := by
    simpa [i₀, i₁, i₂, i₃] using hcov_eq
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1m2 : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by decide))
  have h1m4 : 0 < 1 - ρ ^ 4 := sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by decide))
  have hpos :
      0 < σSq ^ 2 * ρ * (1 - ρ) * ((1 - ρ ^ 2) + (1 - ρ) * ((1 - ρ ^ 4) + ρ + ρ ^ 2)) := by
    positivity
  linarith [show σSq ^ 2 * ρ * (1 - ρ) *
    ((1 - ρ ^ 2) + (1 - ρ) * ((1 - ρ ^ 4) + ρ + ρ ^ 2)) = 0 by linear_combination halg]

/-- Order-1 ante-dependence baseline contrast variance and covariance (`sec:cov-ar`). -/
theorem variance_baselineContrast_anteDependence [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {σSq : ℝ} {ρ : Fin p → ℝ}
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin (p + 1),
      cov[Y j, Y k; P] =
        σSq * ∏ t ∈ Finset.Ico (min (j : ℕ) (k : ℕ)) (max (j : ℕ) (k : ℕ)),
          if ht : t < p then ρ ⟨t, ht⟩ else 0)
    (i : Fin p) :
    Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] =
      2 * σSq * (1 - ∏ t ∈ Finset.range (i.succ : ℕ), if ht : t < p then ρ ⟨t, ht⟩ else 0) := by
  rw [variance_fun_sub (hY i.succ) (hY 0),
    ← covariance_self (hY i.succ).aemeasurable, ← covariance_self (hY 0).aemeasurable,
    hcov i.succ i.succ, hcov 0 0, hcov i.succ 0]
  simp [Nat.Ico_zero_eq_range]; ring

theorem covariance_baselineContrast_anteDependence [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} {σSq : ℝ} {ρ : Fin p → ℝ}
    (hY : ∀ j, MemLp (Y j) 2 P)
    (hcov : ∀ j k : Fin (p + 1),
      cov[Y j, Y k; P] =
        σSq * ∏ t ∈ Finset.Ico (min (j : ℕ) (k : ℕ)) (max (j : ℕ) (k : ℕ)),
          if ht : t < p then ρ ⟨t, ht⟩ else 0)
    (i k : Fin p) :
    cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] =
      σSq * (1 -
        (∏ t ∈ Finset.range (i.succ : ℕ), if ht : t < p then ρ ⟨t, ht⟩ else 0) -
        (∏ t ∈ Finset.range (k.succ : ℕ), if ht : t < p then ρ ⟨t, ht⟩ else 0) +
        ∏ t ∈ Finset.Ico (min (i.succ : ℕ) (k.succ : ℕ)) (max (i.succ : ℕ) (k.succ : ℕ)),
          if ht : t < p then ρ ⟨t, ht⟩ else 0) := by
  rw [covariance_fun_sub_fun_sub (hY i.succ) (hY 0) (hY k.succ) (hY 0),
    hcov i.succ k.succ, hcov i.succ 0, hcov 0 k.succ, hcov 0 0]
  simp [Nat.Ico_zero_eq_range]; ring

end AutoregressiveToeplitzAnteDependence

/-! ### 2. Random Slope and Factor-Analytic Order-1 Residual (`sec:cov-slope`) -/

section RandomSlopeAndFactorAnalytic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Random-intercept and random-slope model `Y_j = μ_j + b_0 + j b_1 + ε_j` (`sec:cov-slope`). -/
def randomSlopeResponse {p : ℕ} (μ : Fin (p + 1) → ℝ) (b₀ b₁ : Ω → ℝ)
    (ε : Fin (p + 1) → Ω → ℝ) (j : Fin (p + 1)) (ω : Ω) : ℝ :=
  μ j + b₀ ω + (j : ℝ) * b₁ ω + ε j ω

theorem randomSlopeResponse_def {p : ℕ} (μ : Fin (p + 1) → ℝ) (b₀ b₁ : Ω → ℝ)
    (ε : Fin (p + 1) → Ω → ℝ) :
    randomSlopeResponse μ b₀ b₁ ε = fun j ω ↦ μ j + b₀ ω + (j : ℝ) * b₁ ω + ε j ω := by
  unfold randomSlopeResponse; rfl

@[simp]
theorem randomSlopeResponse_apply {p : ℕ} (μ : Fin (p + 1) → ℝ) (b₀ b₁ : Ω → ℝ)
    (ε : Fin (p + 1) → Ω → ℝ) (j : Fin (p + 1)) (ω : Ω) :
    randomSlopeResponse μ b₀ b₁ ε j ω = μ j + b₀ ω + (j : ℝ) * b₁ ω + ε j ω := by
  unfold randomSlopeResponse; rfl

/-- Factor-analytic order-1 residual model `Y_j = μ_j + λ_j U + √(ψ_j) V_j` (`eq:fa-rep`). -/
noncomputable def factorAnalyticResponse {p : ℕ} (μ lam ψ : Fin (p + 1) → ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) (j : Fin (p + 1)) (ω : Ω) : ℝ :=
  μ j + lam j * U ω + √(ψ j) * V j ω

theorem factorAnalyticResponse_def {p : ℕ} (μ lam ψ : Fin (p + 1) → ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) :
    factorAnalyticResponse μ lam ψ U V = fun j ω ↦ μ j + lam j * U ω + √(ψ j) * V j ω := by
  unfold factorAnalyticResponse; rfl

@[simp]
theorem factorAnalyticResponse_apply {p : ℕ} (μ lam ψ : Fin (p + 1) → ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) (j : Fin (p + 1)) (ω : Ω) :
    factorAnalyticResponse μ lam ψ U V j ω = μ j + lam j * U ω + √(ψ j) * V j ω := by
  unfold factorAnalyticResponse; rfl

private lemma randomSlopeResponse_contrast {p : ℕ} (μ : Fin (p + 1) → ℝ) (b₀ b₁ : Ω → ℝ)
    (ε : Fin (p + 1) → Ω → ℝ) (l : Fin p) (ω : Ω) :
    randomSlopeResponse μ b₀ b₁ ε l.succ ω - randomSlopeResponse μ b₀ b₁ ε 0 ω =
      (μ l.succ - μ 0) + (((l.succ : ℕ) : ℝ) * b₁ ω + 1 * (ε l.succ ω - ε 0 ω)) := by
  simp only [randomSlopeResponse_apply, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]; ring

/-- Random-slope contrast variance `Var(D_i) = σ² (i² γ + 2)`, covariance
`Cov(D_i, D_k) = σ² (i k γ + 1)` (`eq:rs-moments`), and collapse to correlation `1 / 2` at
`γ = 0`. -/
theorem variance_baselineContrast_randomSlope [IsProbabilityMeasure P] {p : ℕ}
    {μ : Fin (p + 1) → ℝ} {b₀ b₁ : Ω → ℝ} {ε : Fin (p + 1) → Ω → ℝ} {σSq γ : ℝ}
    (hb₁ : MemLp b₁ 2 P) (hε : ∀ j, MemLp (ε j) 2 P)
    (hb₁_var : Var[b₁; P] = γ * σSq) (hε_var : ∀ j, Var[ε j; P] = σSq)
    (hb₁ε_cov : ∀ j, cov[b₁, ε j; P] = 0)
    (hε_cov : ∀ j k, j ≠ k → cov[ε j, ε k; P] = 0) (i : Fin p) :
    Var[fun ω ↦ randomSlopeResponse μ b₀ b₁ ε i.succ ω -
      randomSlopeResponse μ b₀ b₁ ε 0 ω; P] =
      σSq * (((i.succ : ℕ) : ℝ) ^ 2 * γ + 2) := by
  have hsub : MemLp (fun ω ↦ ε i.succ ω - ε 0 ω) 2 P := (hε i.succ).sub (hε 0)
  have hcov_bε : cov[b₁, fun ω ↦ ε i.succ ω - ε 0 ω; P] = 0 := by
    rw [covariance_fun_sub_right hb₁ (hε i.succ) (hε 0), hb₁ε_cov i.succ, hb₁ε_cov 0, sub_zero]
  rw [funext (randomSlopeResponse_contrast μ b₀ b₁ ε i),
    variance_fun_const_add_linear2 _ _ 1 hb₁ hsub hcov_bε, hb₁_var,
    variance_fun_sub_of_cov_eq_zero (hε i.succ) (hε 0) (hε_cov i.succ 0 (Fin.succ_ne_zero i)),
    hε_var i.succ, hε_var 0]; ring

theorem covariance_baselineContrast_randomSlope [IsProbabilityMeasure P] {p : ℕ}
    {μ : Fin (p + 1) → ℝ} {b₀ b₁ : Ω → ℝ} {ε : Fin (p + 1) → Ω → ℝ} {σSq γ : ℝ}
    (hb₁ : MemLp b₁ 2 P) (hε : ∀ j, MemLp (ε j) 2 P)
    (hb₁_var : Var[b₁; P] = γ * σSq) (hε_var : ∀ j, Var[ε j; P] = σSq)
    (hb₁ε_cov : ∀ j, cov[b₁, ε j; P] = 0)
    (hε_cov : ∀ j k, j ≠ k → cov[ε j, ε k; P] = 0) {i k : Fin p} (hik : i ≠ k) :
    cov[fun ω ↦ randomSlopeResponse μ b₀ b₁ ε i.succ ω - randomSlopeResponse μ b₀ b₁ ε 0 ω,
      fun ω ↦ randomSlopeResponse μ b₀ b₁ ε k.succ ω -
        randomSlopeResponse μ b₀ b₁ ε 0 ω; P] =
      σSq * (((i.succ : ℕ) : ℝ) * ((k.succ : ℕ) : ℝ) * γ + 1) := by
  have hsub (l : Fin p) : MemLp (fun ω ↦ ε l.succ ω - ε 0 ω) 2 P := (hε l.succ).sub (hε 0)
  have hcov_bε (l : Fin p) : cov[b₁, fun ω ↦ ε l.succ ω - ε 0 ω; P] = 0 := by
    rw [covariance_fun_sub_right hb₁ (hε l.succ) (hε 0), hb₁ε_cov l.succ, hb₁ε_cov 0, sub_zero]
  rw [funext (randomSlopeResponse_contrast μ b₀ b₁ ε i),
    funext (randomSlopeResponse_contrast μ b₀ b₁ ε k),
    covariance_fun_const_add_linear2 _ _ 1 _ _ 1 hb₁ (hsub i) hb₁ (hsub k)
      (hcov_bε k) (by rw [covariance_comm]; exact hcov_bε i),
    covariance_self hb₁.aemeasurable, hb₁_var,
    covariance_fun_sub_fun_sub (hε i.succ) (hε 0) (hε k.succ) (hε 0),
    hε_cov i.succ k.succ (Fin.succ_injective p |>.ne hik),
    hε_cov i.succ 0 (Fin.succ_ne_zero i), hε_cov 0 k.succ (Fin.succ_ne_zero k).symm,
    covariance_self (hε 0).aemeasurable, hε_var 0]; ring

theorem pearsonCorr_baselineContrast_randomSlope_zero [IsProbabilityMeasure P] {p : ℕ}
    {μ : Fin (p + 1) → ℝ} {b₀ b₁ : Ω → ℝ} {ε : Fin (p + 1) → Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hb₁ : MemLp b₁ 2 P) (hε : ∀ j, MemLp (ε j) 2 P)
    (hb₁_var : Var[b₁; P] = 0 * σSq) (hε_var : ∀ j, Var[ε j; P] = σSq)
    (hb₁ε_cov : ∀ j, cov[b₁, ε j; P] = 0)
    (hε_cov : ∀ j k, j ≠ k → cov[ε j, ε k; P] = 0) {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr
      (fun ω ↦ randomSlopeResponse μ b₀ b₁ ε i.succ ω - randomSlopeResponse μ b₀ b₁ ε 0 ω)
      (fun ω ↦ randomSlopeResponse μ b₀ b₁ ε k.succ ω - randomSlopeResponse μ b₀ b₁ ε 0 ω) P =
      1 / 2 := by
  refine pearsonCorr_eq_half_of_moments hσ ?_ ?_ ?_
  · rw [variance_baselineContrast_randomSlope hb₁ hε hb₁_var hε_var hb₁ε_cov hε_cov i]; ring
  · rw [variance_baselineContrast_randomSlope hb₁ hε hb₁_var hε_var hb₁ε_cov hε_cov k]; ring
  · rw [covariance_baselineContrast_randomSlope hb₁ hε hb₁_var hε_var hb₁ε_cov hε_cov hik]; ring

private lemma factorAnalyticResponse_contrast {p : ℕ} (μ lam ψ : Fin (p + 1) → ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) (l : Fin p) (ω : Ω) :
    factorAnalyticResponse μ lam ψ U V l.succ ω - factorAnalyticResponse μ lam ψ U V 0 ω =
      (μ l.succ - μ 0) +
        ((lam l.succ - lam 0) * U ω + 1 * (√(ψ l.succ) * V l.succ ω - √(ψ 0) * V 0 ω)) := by
  simp only [factorAnalyticResponse_apply]; ring

/-- Factor-analytic order-1 residual contrast variance `Var(D_i) = (λ_i - λ_0)² + ψ_i + ψ_0` and
covariance `Cov(D_i, D_k) = (λ_i - λ_0)(λ_k - λ_0) + ψ_0` (`sec:cov-slope`, `eq:fa-rep`). -/
theorem variance_baselineContrast_factorAnalytic [IsProbabilityMeasure P] {p : ℕ}
    {μ lam ψ : Fin (p + 1) → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P)
    (hU_var : Var[U; P] = 1) (hV_var : ∀ j, Var[V j; P] = 1)
    (hUV_cov : ∀ j, cov[U, V j; P] = 0)
    (hVV_cov : ∀ j k, j ≠ k → cov[V j, V k; P] = 0) (i : Fin p) :
    Var[fun ω ↦ factorAnalyticResponse μ lam ψ U V i.succ ω -
      factorAnalyticResponse μ lam ψ U V 0 ω; P] =
      (lam i.succ - lam 0) ^ 2 + ψ i.succ + ψ 0 := by
  have hsub : MemLp (fun ω ↦ √(ψ i.succ) * V i.succ ω - √(ψ 0) * V 0 ω) 2 P :=
    ((hV i.succ).const_mul _).sub ((hV 0).const_mul _)
  have hcov_uv : cov[U, fun ω ↦ √(ψ i.succ) * V i.succ ω - √(ψ 0) * V 0 ω; P] = 0 := by
    rw [covariance_fun_sub_right hU ((hV i.succ).const_mul _) ((hV 0).const_mul _)]
    simp only [covariance_const_mul_right, hUV_cov]; ring
  rw [funext (factorAnalyticResponse_contrast μ lam ψ U V i),
    variance_fun_const_add_linear2 _ _ 1 hU hsub hcov_uv, hU_var,
    variance_fun_sub_of_cov_eq_zero ((hV i.succ).const_mul _) ((hV 0).const_mul _)
      (by simp only [covariance_const_mul_left, covariance_const_mul_right,
        hVV_cov i.succ 0 (Fin.succ_ne_zero i)]; ring),
    variance_const_mul, variance_const_mul, hV_var i.succ, hV_var 0,
    Real.sq_sqrt (hψ i.succ), Real.sq_sqrt (hψ 0)]; ring

theorem covariance_baselineContrast_factorAnalytic [IsProbabilityMeasure P] {p : ℕ}
    {μ lam ψ : Fin (p + 1) → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
    {U : Ω → ℝ} {V : Fin (p + 1) → Ω → ℝ}
    (hU : MemLp U 2 P) (hV : ∀ j, MemLp (V j) 2 P)
    (hU_var : Var[U; P] = 1) (hV_var : ∀ j, Var[V j; P] = 1)
    (hUV_cov : ∀ j, cov[U, V j; P] = 0)
    (hVV_cov : ∀ j k, j ≠ k → cov[V j, V k; P] = 0) {i k : Fin p} (hik : i ≠ k) :
    cov[fun ω ↦ factorAnalyticResponse μ lam ψ U V i.succ ω -
      factorAnalyticResponse μ lam ψ U V 0 ω,
      fun ω ↦ factorAnalyticResponse μ lam ψ U V k.succ ω -
      factorAnalyticResponse μ lam ψ U V 0 ω; P] =
      (lam i.succ - lam 0) * (lam k.succ - lam 0) + ψ 0 := by
  have hsub (l : Fin p) : MemLp (fun ω ↦ √(ψ l.succ) * V l.succ ω - √(ψ 0) * V 0 ω) 2 P :=
    ((hV l.succ).const_mul _).sub ((hV 0).const_mul _)
  have hcov_uv (l : Fin p) :
      cov[U, fun ω ↦ √(ψ l.succ) * V l.succ ω - √(ψ 0) * V 0 ω; P] = 0 := by
    rw [covariance_fun_sub_right hU ((hV l.succ).const_mul _) ((hV 0).const_mul _)]
    simp only [covariance_const_mul_right, hUV_cov]; ring
  rw [funext (factorAnalyticResponse_contrast μ lam ψ U V i),
    funext (factorAnalyticResponse_contrast μ lam ψ U V k),
    covariance_fun_const_add_linear2 _ _ 1 _ _ 1 hU (hsub i) hU (hsub k)
      (hcov_uv k) (by rw [covariance_comm]; exact hcov_uv i),
    covariance_self hU.aemeasurable, hU_var,
    covariance_fun_sub_fun_sub ((hV i.succ).const_mul _) ((hV 0).const_mul _)
      ((hV k.succ).const_mul _) ((hV 0).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_self (hV 0).aemeasurable, hV_var 0,
    hVV_cov i.succ k.succ (Fin.succ_injective p |>.ne hik),
    hVV_cov i.succ 0 (Fin.succ_ne_zero i), hVV_cov 0 k.succ (Fin.succ_ne_zero k).symm,
    mul_zero, sub_zero, zero_add, mul_one, one_mul, Real.mul_self_sqrt (hψ 0)]

/-- Specialization of the factor-analytic model (`eq:fa-rep`) to heterogeneous compound symmetry
(`eq:csh-rep`) via `λ_j = σ_j √ρ` and `ψ_j = σ_j² (1 - ρ)` (`sec:cov-slope`). -/
theorem factorAnalyticResponse_eq_cshResponse {p : ℕ} (μ σ : Fin (p + 1) → ℝ)
    (hσ : ∀ j, 0 ≤ σ j) (ρ : ℝ)
    (U : Ω → ℝ) (V : Fin (p + 1) → Ω → ℝ) (j : Fin (p + 1)) (ω : Ω) :
    factorAnalyticResponse μ (fun l ↦ σ l * √ρ) (fun l ↦ σ l ^ 2 * (1 - ρ)) U V j ω =
      cshResponse μ σ ρ U V j ω := by
  simp only [factorAnalyticResponse_apply, cshResponse_apply,
    Real.sqrt_mul (sq_nonneg (σ j)), Real.sqrt_sq (hσ j)]; ring

/-- Specialization of the factor-analytic contrast moments (`sec:cov-slope`) to the random-slope
moments (`eq:rs-moments`) via `λ_j = j σ √γ` and `ψ_j = σ²`. -/
theorem factorAnalytic_recovers_randomSlope {p : ℕ} {σ γ : ℝ} (hγ : 0 ≤ γ) (i k : Fin p) :
    (((i.succ : ℕ) : ℝ) * σ * √γ - ((0 : Fin (p + 1)) : ℝ) * σ * √γ) ^ 2 +
      σ ^ 2 + σ ^ 2 = σ ^ 2 * (((i.succ : ℕ) : ℝ) ^ 2 * γ + 2) ∧
    (((i.succ : ℕ) : ℝ) * σ * √γ - ((0 : Fin (p + 1)) : ℝ) * σ * √γ) *
      (((k.succ : ℕ) : ℝ) * σ * √γ - ((0 : Fin (p + 1)) : ℝ) * σ * √γ) + σ ^ 2 =
      σ ^ 2 * (((i.succ : ℕ) : ℝ) * ((k.succ : ℕ) : ℝ) * γ + 1) := by
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hsq : √γ * √γ = γ := Real.mul_self_sqrt hγ
  refine ⟨?_, ?_⟩
  · calc (((i.succ : ℕ) : ℝ) * σ * √γ) ^ 2 + σ ^ 2 + σ ^ 2
        = σ ^ 2 * (((i.succ : ℕ) : ℝ) ^ 2 * (√γ * √γ) + 2) := by ring
      _ = σ ^ 2 * (((i.succ : ℕ) : ℝ) ^ 2 * γ + 2) := by rw [hsq]
  · calc ((i.succ : ℕ) : ℝ) * σ * √γ * (((k.succ : ℕ) : ℝ) * σ * √γ) + σ ^ 2
        = σ ^ 2 * (((i.succ : ℕ) : ℝ) * ((k.succ : ℕ) : ℝ) * (√γ * √γ) + 1) := by ring
      _ = σ ^ 2 * (((i.succ : ℕ) : ℝ) * ((k.succ : ℕ) : ℝ) * γ + 1) := by rw [hsq]

end RandomSlopeAndFactorAnalytic

/-! ### 3. Kronecker, Unstructured, and Heteroscedastic Groups (`sec:cov-kron`–`sec:cov-het`) -/

section KroneckerUnstructuredHeteroscedastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Kronecker marginal covariance (`sec:cov-kron`): if `Cov(Y_{iu}, Y_{kv}) = Σ_A(i, k) Σ_B(u, v)`
on a `(p + 1) × b` grid, the marginal means `Ybar_{i·} = b⁻¹ ∑_u Y_{iu}` have covariance
`c_B Σ_A(i, k)` where `c_B = b⁻² ∑_{u,v} Σ_B(u, v)`. -/
theorem covariance_kronecker_marginal [IsFiniteMeasure P] {p b : ℕ}
    {Y : Fin (p + 1) → Fin b → Ω → ℝ} {SA : Fin (p + 1) → Fin (p + 1) → ℝ}
    {SB : Fin b → Fin b → ℝ}
    (hY : ∀ i u, MemLp (Y i u) 2 P)
    (hcov : ∀ i k u v, cov[Y i u, Y k v; P] = SA i k * SB u v)
    (i k : Fin (p + 1)) :
    cov[fun ω ↦ (∑ u : Fin b, Y i u ω) / (b : ℝ),
      fun ω ↦ (∑ v : Fin b, Y k v ω) / (b : ℝ); P] =
      ((b : ℝ) ^ (-(2 : ℤ)) * ∑ u : Fin b, ∑ v : Fin b, SB u v) * SA i k := by
  simp_rw [div_eq_inv_mul]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum (fun u ↦ hY i u) (fun v ↦ hY k v)]
  simp only [hcov, ← Finset.mul_sum, zpow_neg, zpow_two, mul_inv]; ring

/-- Cancellation of the positive Kronecker proportionality constant `c_B > 0` in the marginal
Dunnett contrast correlation (`sec:cov-kron`). -/
theorem pearsonCorr_kronecker_marginal_eq [IsFiniteMeasure P] {p : ℕ}
    {Ybar YA : Fin (p + 1) → Ω → ℝ} {cB : ℝ} (hcB : 0 < cB)
    (hcov_eq : ∀ a d : Fin (p + 1), cov[Ybar a, Ybar d; P] = cB * cov[YA a, YA d; P])
    (hYbar : ∀ a, MemLp (Ybar a) 2 P) (hYA : ∀ a, MemLp (YA a) 2 P)
    (i k : Fin p) :
    pearsonCorr (fun ω ↦ Ybar i.succ ω - Ybar 0 ω) (fun ω ↦ Ybar k.succ ω - Ybar 0 ω) P =
      pearsonCorr (fun ω ↦ YA i.succ ω - YA 0 ω) (fun ω ↦ YA k.succ ω - YA 0 ω) P := by
  have hcontrast_cov (a d : Fin p) :
      cov[fun ω ↦ Ybar a.succ ω - Ybar 0 ω, fun ω ↦ Ybar d.succ ω - Ybar 0 ω; P] =
        cB * cov[fun ω ↦ YA a.succ ω - YA 0 ω, fun ω ↦ YA d.succ ω - YA 0 ω; P] := by
    rw [covariance_fun_sub_fun_sub (hYbar a.succ) (hYbar 0) (hYbar d.succ) (hYbar 0),
      covariance_fun_sub_fun_sub (hYA a.succ) (hYA 0) (hYA d.succ) (hYA 0),
      hcov_eq, hcov_eq, hcov_eq, hcov_eq]; ring
  have hcontrast_var (a : Fin p) :
      Var[fun ω ↦ Ybar a.succ ω - Ybar 0 ω; P] =
        cB * Var[fun ω ↦ YA a.succ ω - YA 0 ω; P] := by
    have h1 : (fun ω ↦ Ybar a.succ ω - Ybar 0 ω) = Ybar a.succ - Ybar 0 := rfl
    have h2 : (fun ω ↦ YA a.succ ω - YA 0 ω) = YA a.succ - YA 0 := rfl
    rw [h1, h2, ← covariance_self ((hYbar a.succ).sub (hYbar 0)).aemeasurable,
      ← covariance_self ((hYA a.succ).sub (hYA 0)).aemeasurable]
    exact hcontrast_cov a a
  have hcb_sq : cB / (√cB * √cB) = 1 := by rw [Real.mul_self_sqrt hcB.le, div_self hcB.ne']
  rw [pearsonCorr_def, pearsonCorr_def, hcontrast_cov i k, hcontrast_var i, hcontrast_var k,
    Real.sqrt_mul hcB.le, Real.sqrt_mul hcB.le]
  calc cB * cov[fun ω ↦ YA i.succ ω - YA 0 ω, fun ω ↦ YA k.succ ω - YA 0 ω; P] /
        (√cB * √Var[fun ω ↦ YA i.succ ω - YA 0 ω; P] *
          (√cB * √Var[fun ω ↦ YA k.succ ω - YA 0 ω; P]))
      = (cB / (√cB * √cB)) * (cov[fun ω ↦ YA i.succ ω - YA 0 ω,
          fun ω ↦ YA k.succ ω - YA 0 ω; P] /
        (√Var[fun ω ↦ YA i.succ ω - YA 0 ω; P] *
          √Var[fun ω ↦ YA k.succ ω - YA 0 ω; P])) := by ring
    _ = _ := by rw [hcb_sq, one_mul]

private lemma kroneckerCSResponse_contrast {p q : ℕ} (ρ : ℝ)
    (W : Fin q → Ω → ℝ) (Z : Fin (p + 1) → Fin q → Ω → ℝ)
    (i : Fin p) (u : Fin q) (ω : Ω) :
    (√ρ * W u ω + √(1 - ρ) * Z i.succ u ω) - (√ρ * W u ω + √(1 - ρ) * Z 0 u ω) =
      √(1 - ρ) * (Z i.succ u ω - Z 0 u ω) := by ring

private lemma variance_kroneckerCS_contrast [IsFiniteMeasure P] {p q : ℕ} {ρ : ℝ} (hρ : ρ < 1)
    {Z : Fin (p + 1) → Fin q → Ω → ℝ} {SE : Fin q → Fin q → ℝ}
    (hZ : ∀ l u, MemLp (Z l u) 2 P)
    (hZ_cov : ∀ l₁ l₂ u v, cov[Z l₁ u, Z l₂ v; P] = if l₁ = l₂ then SE u v else 0)
    (l : Fin p) (u : Fin q) :
    Var[fun ω ↦ √(1 - ρ) * (Z l.succ u ω - Z 0 u ω); P] = 2 * ((1 - ρ) * SE u u) := by
  rw [variance_const_mul, variance_fun_sub (hZ l.succ u) (hZ 0 u),
    ← covariance_self (hZ l.succ u).aemeasurable, ← covariance_self (hZ 0 u).aemeasurable,
    hZ_cov l.succ l.succ u u, hZ_cov 0 0 u u, hZ_cov l.succ 0 u u]
  simp [Fin.succ_ne_zero l, Real.sq_sqrt (sub_pos.mpr hρ).le]; ring

private lemma covariance_kroneckerCS_contrast [IsFiniteMeasure P] {p q : ℕ} {ρ : ℝ} (hρ : ρ < 1)
    {Z : Fin (p + 1) → Fin q → Ω → ℝ} {SE : Fin q → Fin q → ℝ}
    (hZ : ∀ l u, MemLp (Z l u) 2 P)
    (hZ_cov : ∀ l₁ l₂ u v, cov[Z l₁ u, Z l₂ v; P] = if l₁ = l₂ then SE u v else 0)
    (i k : Fin p) (u v : Fin q) :
    cov[fun ω ↦ √(1 - ρ) * (Z i.succ u ω - Z 0 u ω),
      fun ω ↦ √(1 - ρ) * (Z k.succ v ω - Z 0 v ω); P] =
      (1 - ρ) * ((if i = k then SE u v else 0) + SE u v) := by
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sub_fun_sub (hZ i.succ u) (hZ 0 u) (hZ k.succ v) (hZ 0 v),
    hZ_cov i.succ k.succ u v, hZ_cov i.succ 0 u v, hZ_cov 0 k.succ u v, hZ_cov 0 0 u v,
    ← mul_assoc, Real.mul_self_sqrt (sub_pos.mpr hρ).le]
  by_cases hik : i = k
  · subst hik; simp [Fin.succ_ne_zero i, (Fin.succ_ne_zero i).symm]
  · simp [hik, Fin.succ_injective p |>.ne hik, Fin.succ_ne_zero i, (Fin.succ_ne_zero k).symm]

private lemma pearsonCorr_kroneckerCS_aux [IsFiniteMeasure P] {p q : ℕ}
    {ρ : ℝ} (hρ : ρ < 1) {W : Fin q → Ω → ℝ} {Z : Fin (p + 1) → Fin q → Ω → ℝ}
    {SE : Fin q → Fin q → ℝ}
    (hZ : ∀ l u, MemLp (Z l u) 2 P)
    (hZ_cov : ∀ l₁ l₂ u v, cov[Z l₁ u, Z l₂ v; P] = if l₁ = l₂ then SE u v else 0)
    (i k : Fin p) (u v : Fin q) :
    pearsonCorr
      (fun ω ↦ (√ρ * W u ω + √(1 - ρ) * Z i.succ u ω) - (√ρ * W u ω + √(1 - ρ) * Z 0 u ω))
      (fun ω ↦ (√ρ * W v ω + √(1 - ρ) * Z k.succ v ω) - (√ρ * W v ω + √(1 - ρ) * Z 0 v ω)) P =
      (if i = k then 1 else 1 / 2) * pearsonCorr (Z 0 u) (Z 0 v) P := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ
  have hV (l : Fin p) (w : Fin q) :
      Var[fun ω ↦ √(1 - ρ) * (Z l.succ w ω - Z 0 w ω); P] = 2 * (1 - ρ) * Var[Z 0 w; P] := by
    rw [variance_kroneckerCS_contrast hρ hZ hZ_cov l w,
      ← covariance_self (hZ 0 w).aemeasurable, hZ_cov 0 0 w w]; simp; ring
  have h2m : 2 * (1 - ρ) / (√(2 * (1 - ρ)) * √(2 * (1 - ρ))) = 1 := by
    rw [Real.mul_self_sqrt (by positivity), div_self (by positivity)]
  rw [funext (kroneckerCSResponse_contrast ρ W Z i u),
    funext (kroneckerCSResponse_contrast ρ W Z k v), pearsonCorr_def, pearsonCorr_def,
    covariance_kroneckerCS_contrast hρ hZ hZ_cov i k u v, hV i u, hV k v,
    Real.sqrt_mul (by positivity) (Var[Z 0 u; P]),
    Real.sqrt_mul (by positivity) (Var[Z 0 v; P]), hZ_cov 0 0 u v]
  simp only [↓reduceIte]
  split_ifs with hik
  · calc (1 - ρ) * (SE u v + SE u v) /
          (√(2 * (1 - ρ)) * √Var[Z 0 u; P] * (√(2 * (1 - ρ)) * √Var[Z 0 v; P]))
        = (2 * (1 - ρ) / (√(2 * (1 - ρ)) * √(2 * (1 - ρ)))) *
            (SE u v / (√Var[Z 0 u; P] * √Var[Z 0 v; P])) := by ring
      _ = _ := by rw [h2m, one_mul]
  · calc (1 - ρ) * (0 + SE u v) /
          (√(2 * (1 - ρ)) * √Var[Z 0 u; P] * (√(2 * (1 - ρ)) * √Var[Z 0 v; P]))
        = (1 / 2) * (2 * (1 - ρ) / (√(2 * (1 - ρ)) * √(2 * (1 - ρ)))) *
            (SE u v / (√Var[Z 0 u; P] * √Var[Z 0 v; P])) := by ring
      _ = _ := by rw [h2m, mul_one]

/-- Cellwise `CS(ρ) ⊗ Σ_E` contrast correlations (`sec:cov-kron`):
(1) `1 / 2` between distinct treatments at the same level `u`;
(2) `Corr(Z_{0u}, Z_{0v})` between levels `u, v` of the same treatment;
(3) `(1 / 2) Corr(Z_{0u}, Z_{0v})` between distinct treatments at distinct levels. -/
theorem pearsonCorr_kroneckerCS_same_level [IsFiniteMeasure P] {p q : ℕ}
    {ρ : ℝ} (hρ : ρ < 1) {W : Fin q → Ω → ℝ} {Z : Fin (p + 1) → Fin q → Ω → ℝ}
    {SE : Fin q → Fin q → ℝ}
    (hZ : ∀ l u, MemLp (Z l u) 2 P)
    (hZ_cov : ∀ l₁ l₂ u v, cov[Z l₁ u, Z l₂ v; P] = if l₁ = l₂ then SE u v else 0)
    {u : Fin q} (hSu : 0 < SE u u) {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr
      (fun ω ↦ (√ρ * W u ω + √(1 - ρ) * Z i.succ u ω) - (√ρ * W u ω + √(1 - ρ) * Z 0 u ω))
      (fun ω ↦ (√ρ * W u ω + √(1 - ρ) * Z k.succ u ω) - (√ρ * W u ω + √(1 - ρ) * Z 0 u ω)) P =
      1 / 2 := by
  rw [funext (kroneckerCSResponse_contrast ρ W Z i u),
    funext (kroneckerCSResponse_contrast ρ W Z k u)]
  refine pearsonCorr_eq_half_of_moments (mul_pos (sub_pos.mpr hρ) hSu)
    (variance_kroneckerCS_contrast hρ hZ hZ_cov i u)
    (variance_kroneckerCS_contrast hρ hZ hZ_cov k u) ?_
  rw [covariance_kroneckerCS_contrast hρ hZ hZ_cov i k u u]; simp [hik]

theorem pearsonCorr_kroneckerCS_same_treatment [IsFiniteMeasure P] {p q : ℕ}
    {ρ : ℝ} (hρ : ρ < 1) {W : Fin q → Ω → ℝ} {Z : Fin (p + 1) → Fin q → Ω → ℝ}
    {SE : Fin q → Fin q → ℝ}
    (hZ : ∀ l u, MemLp (Z l u) 2 P)
    (hZ_cov : ∀ l₁ l₂ u v, cov[Z l₁ u, Z l₂ v; P] = if l₁ = l₂ then SE u v else 0)
    (i : Fin p) (u v : Fin q) :
    pearsonCorr
      (fun ω ↦ (√ρ * W u ω + √(1 - ρ) * Z i.succ u ω) - (√ρ * W u ω + √(1 - ρ) * Z 0 u ω))
      (fun ω ↦ (√ρ * W v ω + √(1 - ρ) * Z i.succ v ω) - (√ρ * W v ω + √(1 - ρ) * Z 0 v ω)) P =
      pearsonCorr (Z 0 u) (Z 0 v) P := by
  rw [pearsonCorr_kroneckerCS_aux hρ hZ hZ_cov i i u v]; simp

theorem pearsonCorr_kroneckerCS_cross [IsFiniteMeasure P] {p q : ℕ}
    {ρ : ℝ} (hρ : ρ < 1) {W : Fin q → Ω → ℝ} {Z : Fin (p + 1) → Fin q → Ω → ℝ}
    {SE : Fin q → Fin q → ℝ}
    (hZ : ∀ l u, MemLp (Z l u) 2 P)
    (hZ_cov : ∀ l₁ l₂ u v, cov[Z l₁ u, Z l₂ v; P] = if l₁ = l₂ then SE u v else 0)
    {i k : Fin p} (hik : i ≠ k) (u v : Fin q) :
    pearsonCorr
      (fun ω ↦ (√ρ * W u ω + √(1 - ρ) * Z i.succ u ω) - (√ρ * W u ω + √(1 - ρ) * Z 0 u ω))
      (fun ω ↦ (√ρ * W v ω + √(1 - ρ) * Z k.succ v ω) - (√ρ * W v ω + √(1 - ρ) * Z 0 v ω)) P =
      (1 / 2) * pearsonCorr (Z 0 u) (Z 0 v) P := by
  rw [pearsonCorr_kroneckerCS_aux hρ hZ hZ_cov i k u v, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]

/-- Unstructured covariance baseline contrast moments (`sec:cov-un`):
`Var(D_i) = Σ_{ii} + Σ_{00} - 2 Σ_{i0}` and
`Cov(D_i, D_k) = Σ_{ik} - Σ_{i0} - Σ_{k0} + Σ_{00}`. -/
theorem variance_baselineContrast_unstructured [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} (hY : ∀ j, MemLp (Y j) 2 P) (i : Fin p) :
    Var[fun ω ↦ Y i.succ ω - Y 0 ω; P] =
      cov[Y i.succ, Y i.succ; P] + cov[Y 0, Y 0; P] - 2 * cov[Y i.succ, Y 0; P] := by
  rw [variance_fun_sub (hY i.succ) (hY 0),
    covariance_self (hY i.succ).aemeasurable, covariance_self (hY 0).aemeasurable]; ring

theorem covariance_baselineContrast_unstructured [IsFiniteMeasure P] {p : ℕ}
    {Y : Fin (p + 1) → Ω → ℝ} (hY : ∀ j, MemLp (Y j) 2 P) (i k : Fin p) :
    cov[fun ω ↦ Y i.succ ω - Y 0 ω, fun ω ↦ Y k.succ ω - Y 0 ω; P] =
      cov[Y i.succ, Y k.succ; P] - cov[Y i.succ, Y 0; P] -
        cov[Y k.succ, Y 0; P] + cov[Y 0, Y 0; P] := by
  rw [covariance_fun_sub_fun_sub (hY i.succ) (hY 0) (hY k.succ) (hY 0),
    covariance_comm (Y 0) (Y k.succ), covariance_self (hY 0).aemeasurable]

/-- Heteroscedastic independent-group loading
`λ_i = √((σ_0² / n_0) / (σ_0² / n_0 + σ_i² / n_i))` (`eq:het-lambda`). -/
noncomputable def heteroscedasticGroupLoading (σ₀Sq n₀ σᵢSq nᵢ : ℝ) : ℝ :=
  √((σ₀Sq / n₀) / (σ₀Sq / n₀ + σᵢSq / nᵢ))

theorem heteroscedasticGroupLoading_def (σ₀Sq n₀ σᵢSq nᵢ : ℝ) :
    heteroscedasticGroupLoading σ₀Sq n₀ σᵢSq nᵢ =
      √((σ₀Sq / n₀) / (σ₀Sq / n₀ + σᵢSq / nᵢ)) := by unfold heteroscedasticGroupLoading; rfl

private lemma variance_groupSampleMean [IsFiniteMeasure P] {p : ℕ}
    {n : Fin (p + 1) → ℕ} (hn : ∀ l, n l ≠ 0)
    {X : (l : Fin (p + 1)) → Fin (n l) → Ω → ℝ} {σSq : Fin (p + 1) → ℝ}
    (hX_mem : ∀ l m, MemLp (X l m) 2 P)
    (hX_var : ∀ l m, Var[X l m; P] = σSq l)
    (hX_cov : ∀ l₁ m₁ l₂ m₂,
      (⟨l₁, m₁⟩ : Σ l, Fin (n l)) ≠ ⟨l₂, m₂⟩ → cov[X l₁ m₁, X l₂ m₂; P] = 0)
    (l : Fin (p + 1)) :
    Var[fun ω ↦ (∑ m : Fin (n l), X l m ω) / (n l : ℝ); P] = σSq l / (n l : ℝ) := by
  have _ : Nonempty (Fin (n l)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (hn l))
  simpa only [Fintype.card_fin] using variance_finsetAvg_of_pairwise_cov_eq_zero
    (fun m ↦ hX_mem l m) (fun m ↦ hX_var l m)
    (fun m₁ m₂ hm' ↦ hX_cov l m₁ l m₂ (fun h ↦ hm' (by cases h; rfl)))

private lemma covariance_groupSampleMean_eq_zero [IsFiniteMeasure P] {p : ℕ}
    {n : Fin (p + 1) → ℕ} {X : (l : Fin (p + 1)) → Fin (n l) → Ω → ℝ}
    (hX_mem : ∀ l m, MemLp (X l m) 2 P)
    (hX_cov : ∀ l₁ m₁ l₂ m₂,
      (⟨l₁, m₁⟩ : Σ l, Fin (n l)) ≠ ⟨l₂, m₂⟩ → cov[X l₁ m₁, X l₂ m₂; P] = 0)
    {l₁ l₂ : Fin (p + 1)} (hl : l₁ ≠ l₂) :
    cov[fun ω ↦ (∑ m : Fin (n l₁), X l₁ m ω) / (n l₁ : ℝ),
      fun ω ↦ (∑ m : Fin (n l₂), X l₂ m ω) / (n l₂ : ℝ); P] = 0 := by
  simpa only [Fintype.card_fin] using covariance_finsetAvg_eq_zero
    (fun m ↦ hX_mem l₁ m) (fun m ↦ hX_mem l₂ m)
    (fun m₁ m₂ ↦ hX_cov l₁ m₁ l₂ m₂ (fun h ↦ hl (by cases h; rfl)))

/-- Heteroscedastic independent groups (`sec:cov-het`, `eq:het-lambda`):
`Var(D_i) = σ_i² / n_i + σ_0² / n_0`, `Cov(D_i, D_k) = σ_0² / n_0`, and
`Corr(D_i, D_k) = λ_i λ_k`. -/
theorem variance_heteroscedasticGroupContrast [IsFiniteMeasure P] {p : ℕ}
    {n : Fin (p + 1) → ℕ} (hn : ∀ l, n l ≠ 0)
    {X : (l : Fin (p + 1)) → Fin (n l) → Ω → ℝ} {σSq : Fin (p + 1) → ℝ}
    (hX_mem : ∀ l m, MemLp (X l m) 2 P)
    (hX_var : ∀ l m, Var[X l m; P] = σSq l)
    (hX_cov : ∀ l₁ m₁ l₂ m₂,
      (⟨l₁, m₁⟩ : Σ l, Fin (n l)) ≠ ⟨l₂, m₂⟩ → cov[X l₁ m₁, X l₂ m₂; P] = 0)
    (i : Fin p) :
    Var[fun ω ↦ (∑ m : Fin (n i.succ), X i.succ m ω) / (n i.succ : ℝ) -
      (∑ m : Fin (n 0), X 0 m ω) / (n 0 : ℝ); P] =
      σSq i.succ / (n i.succ : ℝ) + σSq 0 / (n 0 : ℝ) := by
  rw [variance_fun_sub_of_cov_eq_zero (memLp_finsetAvg (fun m ↦ hX_mem i.succ m) _)
      (memLp_finsetAvg (fun m ↦ hX_mem 0 m) _)
      (covariance_groupSampleMean_eq_zero hX_mem hX_cov (Fin.succ_ne_zero i)),
    variance_groupSampleMean hn hX_mem hX_var hX_cov i.succ,
    variance_groupSampleMean hn hX_mem hX_var hX_cov 0]

theorem covariance_heteroscedasticGroupContrast [IsFiniteMeasure P] {p : ℕ}
    {n : Fin (p + 1) → ℕ} (hn : ∀ l, n l ≠ 0)
    {X : (l : Fin (p + 1)) → Fin (n l) → Ω → ℝ} {σSq : Fin (p + 1) → ℝ}
    (hX_mem : ∀ l m, MemLp (X l m) 2 P)
    (hX_var : ∀ l m, Var[X l m; P] = σSq l)
    (hX_cov : ∀ l₁ m₁ l₂ m₂,
      (⟨l₁, m₁⟩ : Σ l, Fin (n l)) ≠ ⟨l₂, m₂⟩ → cov[X l₁ m₁, X l₂ m₂; P] = 0)
    {i k : Fin p} (hik : i ≠ k) :
    cov[fun ω ↦ (∑ m : Fin (n i.succ), X i.succ m ω) / (n i.succ : ℝ) -
      (∑ m : Fin (n 0), X 0 m ω) / (n 0 : ℝ),
      fun ω ↦ (∑ m : Fin (n k.succ), X k.succ m ω) / (n k.succ : ℝ) -
      (∑ m : Fin (n 0), X 0 m ω) / (n 0 : ℝ); P] = σSq 0 / (n 0 : ℝ) := by
  rw [covariance_fun_sub_fun_sub (memLp_finsetAvg (fun m ↦ hX_mem i.succ m) _)
      (memLp_finsetAvg (fun m ↦ hX_mem 0 m) _) (memLp_finsetAvg (fun m ↦ hX_mem k.succ m) _)
      (memLp_finsetAvg (fun m ↦ hX_mem 0 m) _),
    covariance_groupSampleMean_eq_zero hX_mem hX_cov (Fin.succ_injective p |>.ne hik),
    covariance_groupSampleMean_eq_zero hX_mem hX_cov (Fin.succ_ne_zero i),
    covariance_groupSampleMean_eq_zero hX_mem hX_cov (Fin.succ_ne_zero k).symm,
    covariance_self (memLp_finsetAvg (fun m ↦ hX_mem 0 m) _).aemeasurable,
    variance_groupSampleMean hn hX_mem hX_var hX_cov 0]; ring

theorem pearsonCorr_heteroscedasticGroupContrast [IsFiniteMeasure P] {p : ℕ}
    {n : Fin (p + 1) → ℕ} (hn : ∀ l, n l ≠ 0)
    {X : (l : Fin (p + 1)) → Fin (n l) → Ω → ℝ} {σSq : Fin (p + 1) → ℝ}
    (hσ : ∀ l, 0 < σSq l)
    (hX_mem : ∀ l m, MemLp (X l m) 2 P)
    (hX_var : ∀ l m, Var[X l m; P] = σSq l)
    (hX_cov : ∀ l₁ m₁ l₂ m₂,
      (⟨l₁, m₁⟩ : Σ l, Fin (n l)) ≠ ⟨l₂, m₂⟩ → cov[X l₁ m₁, X l₂ m₂; P] = 0)
    {i k : Fin p} (hik : i ≠ k) :
    pearsonCorr
      (fun ω ↦ (∑ m : Fin (n i.succ), X i.succ m ω) / (n i.succ : ℝ) -
        (∑ m : Fin (n 0), X 0 m ω) / (n 0 : ℝ))
      (fun ω ↦ (∑ m : Fin (n k.succ), X k.succ m ω) / (n k.succ : ℝ) -
        (∑ m : Fin (n 0), X 0 m ω) / (n 0 : ℝ)) P =
      heteroscedasticGroupLoading (σSq 0) (n 0) (σSq i.succ) (n i.succ) *
        heteroscedasticGroupLoading (σSq 0) (n 0) (σSq k.succ) (n k.succ) := by
  have hn0 : (0 : ℝ) < n 0 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn 0))
  have hσ0 := hσ 0
  rw [pearsonCorr_def,
    covariance_heteroscedasticGroupContrast hn hX_mem hX_var hX_cov hik,
    variance_heteroscedasticGroupContrast hn hX_mem hX_var hX_cov i,
    variance_heteroscedasticGroupContrast hn hX_mem hX_var hX_cov k,
    heteroscedasticGroupLoading_def, heteroscedasticGroupLoading_def,
    add_comm (σSq i.succ / _), add_comm (σSq k.succ / _),
    div_sqrt_mul_sqrt_eq_sqrt_div (by positivity)]

end KroneckerUnstructuredHeteroscedastic

end

end Papers.arxiv_2610_26115
