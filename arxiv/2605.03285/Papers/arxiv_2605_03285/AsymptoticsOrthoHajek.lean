module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.AsymptoticsHT

/-!
# Orthogonalized Hájek Area-ATE Asymptotic Normality

Establishes the asymptotic linear representation and central limit theorem (`thm:an`) for the
repaired orthogonalized Hájek estimator `orthoHajekAreaATE` using $w_{ij1} + w_{ij2}$ under
`(SA1)`–`(SA3)` alone (without the extra $\pi_A$-sensitivity bias condition needed for the raw
Hájek denominator), for *Causal Small Area Estimation with Survey-only Covariates*
(`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.sqrt_mul_orthoHajekAreaATE_sub_linear_repr`: asymptotic linear
  representation of $\widehat{\tau}_j^{\mathrm{orthoHajek}}$ under `(SA1)`–`(SA3)` alone.
- `Papers.arxiv_2605_03285.tendstoInDistribution_sqrt_mul_orthoHajekAreaATE_sub`: asymptotic
  normality of $\widehat{\tau}_j^{\mathrm{orthoHajek}}$ under `(SA1)`–`(SA3)` alone.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`), Section 3.4 and Appendix S4 (`main.tex:1837-1866`).

## Formalization Notes

In `main.tex` (`arXiv:2605.03285`, Appendix S4, lines 1837–1843), the denominator expansion for the
standard Hájek estimator omits the first-order $\pi_A$-sensitivity bias. Replacing $w_{ij1}$ by
$w_{ij1} + w_{ij2}$ (`orthoHajekAreaATE`) removes $\widehat{\pi}_A$ from the denominator so
Theorem 3 holds under `(SA1)`–`(SA3)` alone (`README.md#formalization-notes`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

section AsymptoticsOrthoHajek

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Z : ℕ → Ω → 𝒵} {A : ℕ → Ω → 𝒜} {T S : ℕ → Ω → Bool}
  {Y : ℕ → Bool → Ω → ℝ}
  {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
  {K : ℕ} {fold : ∀ n, Fin n → Fin K}
  {mHat : ℕ → Fin K → Ω → Bool → 𝒳 → 𝒵 → ℝ}
  {eHat : ℕ → Fin K → Ω → 𝒳 → 𝒵 → ℝ}
  {πAHat : ℕ → Fin K → Ω → 𝒜 → 𝒳 → 𝒵 → ℝ}

/-- **Theorem 3 (`thm:an`), Part 2a (Asymptotic linear representation of repaired
$\widehat{\tau}_j^{\mathrm{orthoHajek}}$ under `(SA1)`–`(SA3)` alone)**:
$$\sqrt{n}\left(\widehat{\tau}_j^{\mathrm{orthoHajek}} - \tau_j\right) - \frac{1}{\sqrt{n}}
\sum_{i=1}^n \big(\phi_{ij}(W_i; \eta_0) - \tau_j (w_{ij1}(W_i; \eta_0) +
w_{ij2}(W_i; \eta_0))\big) \xrightarrow{p} 0.$$ -/
theorem sqrt_mul_orthoHajekAreaATE_sub_linear_repr
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA1 : IsSamplingIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hA 0))
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0))
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0)) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (orthoHajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        areaATE P (A 0) (Y 0) j *
          (drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω) +
           drWeight₂ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (A i.1 ω) (S i.1 ω))))
      atTop 0 := by
  let τ := areaATE P (A 0) (Y 0) j
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let w12 : ℕ → Ω → ℝ := fun m ω ↦
    drWeight₁ πS (areaProb P (A 0)) πA₀ j (X m ω) (Z m ω) (S m ω) +
    drWeight₂ πS (areaProb P (A 0)) πA₀ j (X m ω) (Z m ω) (A m ω) (S m ω)
  let wBar12 : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, w12 i.1 ω
  let w12_w : 𝒲_t → ℝ := fun w ↦
    drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2 +
    drWeight₂ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.1 w.2.2.2.2
  have hw12_w_meas : Measurable w12_w := by
    have hx : Measurable (fun w : 𝒲_t ↦ w.2.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have ha : Measurable (fun w : 𝒲_t ↦ w.2.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hs : Measurable (fun w : 𝒲_t ↦ w.2.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hπS_m := (isSamplingProb_meas hπS j).comp hx
    have hbool_s := measurable_boolInd_comp hs
    have harea_a := measurable_areaInd_comp ha j
    dsimp [w12_w]; simp only [drWeight₁_add_drWeight₂]
    exact (hbool_s.mul harea_a).div (hπS_m.mul measurable_const)
  have hw12_eq : ∀ m, w12 m = w12_w ∘ unitTuple Y X Z T A S m := fun m ↦ by
    ext ω; dsimp only [w12, w12_w, Function.comp_apply]; rw [unitTuple_def]
  have hw12_2 : MemLp (w12 0) 2 P :=
    (memLp_two_drWeight₁ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j).add
      (memLp_two_drWeight₂ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j)
  have hw12_mean : ∫ ω, w12 0 ω ∂P = 1 :=
    integral_drWeight₁_add_drWeight₂_eq_one (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ hA1 hov j
  have hwBar_sub : TendstoInMeasure P (fun (n : ℕ) ω ↦ wBar12 n ω - 1) atTop 0 := by
    have hslln := tendstoInMeasure_iid_sampleMean_sub_zero (hw12_2.integrable one_le_two)
      (by rw [show w12 = fun m ↦ w12_w ∘ unitTuple Y X Z T A S m from funext hw12_eq]
          exact hindep.comp (fun _ ↦ w12_w) (fun _ ↦ hw12_w_meas))
      (fun m ↦ by rw [hw12_eq m, hw12_eq 0]; exact (hident m).comp hw12_w_meas)
    refine hslln.congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩)
      (Eventually.of_forall fun _ ↦ rfl)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [wBar12]
    rw [hw12_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_ne]
  have hwBar_one : TendstoInMeasure P wBar12 atTop (fun _ ↦ (1 : ℝ)) := by
    have hadd : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar12 n ω - 1) + 1)
        atTop (fun _ ↦ (1 : ℝ)) := by
      convert tendstoInMeasure_add_const (a := (0 : ℝ)) (b := (1 : ℝ)) hwBar_sub
        (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
          (Eventually.of_forall fun _ ↦ tendsto_const_nhds (x := (1 : ℝ)))) using 1
      ext; ring
    refine hadd.congr' (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hwBar_inv_sub : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar12 n ω)⁻¹ - 1) atTop 0 := by
    convert tendstoInMeasure_sub_const (a := (1 : ℝ)) (b := (1 : ℝ))
      (by simpa only [inv_one] using tendstoInMeasure_inv_const_lim one_ne_zero hwBar_one)
      (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (Eventually.of_forall fun _ ↦ tendsto_const_nhds (x := (1 : ℝ)))) using 1
    ext; change (0 : ℝ) = 1 - 1; ring
  let ψ_o : ℕ → Ω → ℝ := fun m ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) - τ * w12 m ω
  let ψ_ow : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 - τ * w12_w w
  have hψ_ow_meas : Measurable ψ_ow :=
    (measurable_drScore_w hπS hπA₀ he₀ hm₀ j).sub (measurable_const.mul hw12_w_meas)
  have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
    fun m ω ↦ by cases T m ω <;> rfl
  have hψ_o_eq : ∀ m, ψ_o m = ψ_ow ∘ unitTuple Y X Z T A S m := fun m ↦ by
    ext ω; dsimp only [ψ_o, ψ_ow, w12, w12_w, Function.comp_apply]
    rw [unitTuple_def]; dsimp only
    rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
  have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
  have hψ_o_2 : MemLp (ψ_o 0) 2 P := hφ0_2.sub (hw12_2.const_mul τ)
  have hψ_o_mean : ∫ ω, ψ_o 0 ω ∂P = 0 := by
    dsimp only [ψ_o]; rw [integral_sub (hφ0_2.integrable one_le_two)
      ((hw12_2.integrable one_le_two).const_mul τ), integral_const_mul,
      integral_drScore_zero_eq_areaATE (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1,
      hw12_mean]; ring
  let Sn : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ_o i.1 ω
  have hSn_meas : ∀ n, Measurable (Sn n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ by
      rw [hψ_o_eq i.1]; exact hψ_ow_meas.comp (measurable_unitTuple hX hZ hA hT hS hY_meas i.1))
  have hSn_int2 : ∀ n, Integrable (fun ω ↦ Sn n ω ^ 2) P := fun n ↦ by
    have hsum : MemLp (fun ω ↦ ∑ i : Fin n, ψ_o i.1 ω) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ by
        rw [hψ_o_eq i.1]
        exact ((hident i.1).comp hψ_ow_meas).memLp_iff.mpr (by rw [← hψ_o_eq 0]; exact hψ_o_2)
    exact (hsum.const_mul (√(n : ℝ))⁻¹).integrable_sq
  have hterm1 : TendstoInMeasure P (fun (n : ℕ) ω ↦ ((wBar12 n ω)⁻¹ - 1) * Sn n ω) atTop 0 :=
    tendstoInMeasure_mul_zero_of_bdd_integral_sq (B_seq := Sn) hwBar_inv_sub hSn_meas hSn_int2
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_inv_sqrt_sum_sq_le hindep hident hψ_ow_meas hψ_o_eq hψ_o_2 hψ_o_mean)
  have hht_lin := sqrt_mul_htAreaATE_sub_linear_repr hX hZ hA hT hS hY_meas hindep hident
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval
    hm_eq he_eq hπA_eq
  have hterm2 : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar12 n ω)⁻¹ *
      (√(n : ℝ) *
        (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
            (crossFittedPropensity (fold n) (eHat n · ω))
            (crossFittedAreaProb (fold n) (πAHat n · ω)) j
            (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
            (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
            (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
          areaATE P (A 0) (Y 0) j) -
        (√(n : ℝ))⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
          areaATE P (A 0) (Y 0) j))) atTop 0 := by
    convert tendstoInMeasure_mul_const_lim (a := (1 : ℝ)) (b := (0 : ℝ))
      (by simpa only [inv_one] using tendstoInMeasure_inv_const_lim one_ne_zero hwBar_one) hht_lin
      using 1
    ext; simp [-mul_eq_zero, -zero_eq_mul]
  have hzero_ev : TendstoInMeasure P (fun (n : ℕ) ω ↦
      if wBar12 n ω = 0 then -(√(n : ℝ) * τ) else 0) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hwBar_sub) (1 / 2) (by norm_num))
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_cases hw0 : wBar12 n ω = 0
    · simp [hw0]; norm_num
    · simp only [hw0, ↓reduceIte, abs_zero] at hω; linarith
  refine (tendstoInMeasure_add_zero (tendstoInMeasure_add_zero hterm1 hterm2) hzero_ev).congr'
    (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  by_cases hn : n = 0
  · subst hn; simp [Sn, wBar12]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsqrt_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ :=
      calc √(n : ℝ) * (n : ℝ)⁻¹
          = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = (√(n : ℝ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
    have hSn_rhs : (√(n : ℝ))⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        areaATE P (A 0) (Y 0) j *
          (drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω) +
           drWeight₂ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (A i.1 ω) (S i.1 ω))) =
        Sn n ω := by dsimp only [Sn, ψ_o, w12, τ]
    by_cases hw0 : wBar12 n ω = 0
    · have hden0 : ∑ i : Fin n, (boolInd (S i.1 ω) * areaInd j (A i.1 ω)) /
          (πS (X i.1 ω) j * areaProb P (A 0) j) = 0 := by
        have : (n : ℝ)⁻¹ * ∑ i : Fin n, (boolInd (S i.1 ω) * areaInd j (A i.1 ω)) /
            (πS (X i.1 ω) j * areaProb P (A 0) j) = 0 := by
          dsimp only [wBar12, w12] at hw0; simp only [drWeight₁_add_drWeight₂] at hw0; exact hw0
        exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hn_ne)
      rw [orthoHajekAreaATE_eq, hden0, div_zero, hSn_rhs]
      simp only [hw0, ↓reduceIte, inv_zero, zero_sub, neg_mul, one_mul, zero_mul, add_zero]
      dsimp only [τ]; ring
    · simp only [hw0, ↓reduceIte, add_zero]
      have hortho_eq : orthoHajekAreaATE πS (areaProb P (A 0))
          (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) =
          htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
            (crossFittedPropensity (fold n) (eHat n · ω))
            (crossFittedAreaProb (fold n) (πAHat n · ω)) j
            (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
            (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
            (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) /
          wBar12 n ω := by
        rw [orthoHajekAreaATE_eq, htAreaATE_def]; dsimp only [wBar12, w12]
        simp_rw [drWeight₁_add_drWeight₂, mul_comm (πS _ j) (areaProb P (A 0) j)]
        field_simp [hn_ne]
      rw [hortho_eq, hSn_rhs]
      have hSn_diff : Sn n ω = (√(n : ℝ))⁻¹ * ∑ i : Fin n,
          (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
            (realizedOutcome (T i.1) (Y i.1) ω)
            (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - τ) -
          τ * (√(n : ℝ) * (wBar12 n ω - 1)) := by
        dsimp only [Sn, ψ_o, wBar12]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub]
        have h1 : (√(n : ℝ))⁻¹ * ((n : ℝ) * τ) = √(n : ℝ) * τ :=
          calc (√(n : ℝ))⁻¹ * ((n : ℝ) * τ)
              = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ) * τ) := by
                rw [Real.mul_self_sqrt hn_pos.le]
            _ = √(n : ℝ) * τ := by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
        have h2 : √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, w12 i.1 ω) =
            (√(n : ℝ))⁻¹ * ∑ i : Fin n, w12 i.1 ω := by
          rw [← mul_assoc, hsqrt_inv]
        rw [h1, h2]; ring
      dsimp only [τ] at hSn_diff ⊢
      rw [hSn_diff]; field_simp [hw0]; ring

/-- **Theorem 3 (`thm:an`), Part 2b (Asymptotic normality of repaired
$\widehat{\tau}_j^{\mathrm{orthoHajek}}$ under `(SA1)`–`(SA3)` alone)**:
$$\sqrt{n}\left(\widehat{\tau}_j^{\mathrm{orthoHajek}} - \tau_j\right) \xrightarrow{d}
\mathcal{N}\!\left(0,\, \mathrm{Var}\big[\phi_{ij}(W; \eta_0) - \tau_j (w_{ij1}(W; \eta_0) +
w_{ij2}(W; \eta_0))\big]\right).$$ -/
theorem tendstoInDistribution_sqrt_mul_orthoHajekAreaATE_sub
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA1 : IsSamplingIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hA 0))
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0))
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0)) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω))
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 Var[fun ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω) -
      areaATE P (A 0) (Y 0) j *
        (drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (S 0 ω) +
         drWeight₂ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (A 0 ω) (S 0 ω)); P].toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (orthoHajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j)) atTop G (fun _ ↦ P) P' := by
  let τ := areaATE P (A 0) (Y 0) j
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let ψ : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    τ * (drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2 +
         drWeight₂ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.1 w.2.2.2.2)
  have hψ_meas : Measurable ψ := by
    have hx : Measurable (fun w : 𝒲_t ↦ w.2.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have ha : Measurable (fun w : 𝒲_t ↦ w.2.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hs : Measurable (fun w : 𝒲_t ↦ w.2.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hπS_m := (isSamplingProb_meas hπS j).comp hx
    have hbool_s := measurable_boolInd_comp hs
    have harea_a := measurable_areaInd_comp ha j
    refine (measurable_drScore_w hπS hπA₀ he₀ hm₀ j).sub (measurable_const.mul ?_)
    simp only [drWeight₁_add_drWeight₂]
    exact (hbool_s.mul harea_a).div (hπS_m.mul measurable_const)
  have hw12_2 : MemLp (fun ω ↦ drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (S 0 ω) +
      drWeight₂ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (A 0 ω) (S 0 ω)) 2 P :=
    (memLp_two_drWeight₁ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j).add
      (memLp_two_drWeight₂ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j)
  have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
  have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
    fun m ω ↦ by cases T m ω <;> rfl
  have hψ_pt : ∀ m ω, ψ (unitTuple Y X Z T A S m ω) =
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) -
      τ * (drWeight₁ πS (areaProb P (A 0)) πA₀ j (X m ω) (Z m ω) (S m ω) +
           drWeight₂ πS (areaProb P (A 0)) πA₀ j (X m ω) (Z m ω) (A m ω) (S m ω)) := by
    intro m ω; dsimp only [ψ]; rw [unitTuple_def]; dsimp only
    rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
  have hψ_2 : MemLp (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) 2 P :=
    (hφ0_2.sub (hw12_2.const_mul τ)).ae_eq (Eventually.of_forall fun ω ↦ (hψ_pt 0 ω).symm)
  have hψ_mean : ∫ ω, ψ (unitTuple Y X Z T A S 0 ω) ∂P = 0 := by
    have heq : (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) = fun ω ↦
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω) -
        τ * (drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (S 0 ω) +
             drWeight₂ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (A 0 ω) (S 0 ω)) :=
      funext (hψ_pt 0)
    rw [heq, integral_sub (hφ0_2.integrable one_le_two)
      ((hw12_2.integrable one_le_two).const_mul _), integral_const_mul,
      integral_drScore_zero_eq_areaATE (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1,
      integral_drWeight₁_add_drWeight₂_eq_one (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ hA1 hov j]; ring
  have hV_meas : ∀ n : ℕ, Measurable (fun ω ↦ (√(n : ℝ)) *
      (orthoHajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j)) := fun n ↦
    measurable_const.mul ((measurable_cf_orthoHajekAreaATE hX hZ hA hT hS hY_meas hπS j hθ_meas
      hmEval heEval hπAEval hm_eq he_eq hπA_eq n).sub measurable_const)
  have hG' : HasLaw G (gaussianReal 0
      Var[fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω); P].toNNReal) P' := by
    rw [show (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) = _ from funext (hψ_pt 0)]
    exact hG
  have hlin' : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (orthoHajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ (unitTuple Y X Z T A S i.1 ω)) atTop 0 := by
    simp_rw [hψ_pt]
    exact sqrt_mul_orthoHajekAreaATE_sub_linear_repr hX hZ hA hT hS hY_meas hindep hident
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval
      hm_eq he_eq hπA_eq
  exact tendstoInDistribution_clt_of_linear_repr hindep hident hψ_meas hψ_2 hψ_mean hV_meas hG'
    hlin'

end AsymptoticsOrthoHajek

end

end Papers.arxiv_2605_03285
