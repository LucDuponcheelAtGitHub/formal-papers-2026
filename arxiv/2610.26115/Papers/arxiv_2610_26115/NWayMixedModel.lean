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

public import Papers.arxiv_2610_26115.Defs
public import Papers.arxiv_2610_26115.ConditionalReduction
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
import Papers.arxiv_2610_26115.SecondMoments
import Papers.arxiv_2610_26115.RangeAndBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# `N`-Way Linear Mixed Model Marginal and Block Integral Reductions (`arXiv:2610.26115`)

Formalizes Section 3 (`sec:nway`, `sec:nway-marg`, `sec:mm-twoway`) of `arXiv:2610.26115`:

* Slice counts `K = C * ∏_{r=2}^M b_r` (`eq:K-slices`) and denominator degrees of freedom for
  marginal between-subjects comparisons (`ν = C(n - 1)`) and within-cell interaction error
  (`ν = C(n - 1) ∏_{r=1}^M (b_r - 1)`).
* Marginal contrast correlations `1/2` on between-subjects factors (via `prop_common`) and on
  within-subjects factors under compound symmetry after canceling common random effects (via
  `prop_cs`).
* Probabilistic block-integral reductions `eq:mm-blocks` (two-sided and one-sided) and
  `eq:tukey-blocks` (`prob_nWayTukeyBlock`) for `K` independent slices sharing a single
  studentizing scale `s`, collapse at `K = 1`, and known-variance (`ν = ∞`) power laws.
* Jensen/Hölder inequalities comparing block-diagonal coverage against a single equicorrelated
  family of size `K * q` (`d'' ≥ d_{aq}`) and showing positive association from the shared scale
  `s` (`(P_1)^K ≤ P_K`).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2610_26115

public section

private lemma integral_mul_stdNormalPDF_eq (f : ℝ → ℝ) :
    ∫ v : ℝ, f v * stdNormalPDF v = ∫ v : ℝ, f v ∂(gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_gaussianPDFReal 0 1).aemeasurable
      (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 1))]
  congr 1 with v; rw [smul_eq_mul, mul_comm, ← stdNormalPDF_def]

/-! ### 1. `N`-Way Layout Combinatorics and Degrees of Freedom (`sec:nway`, `eq:K-slices`) -/

/-- Number of slices `K = C * ∏_{r=2}^M b_r` in an `N`-way layout with `C` between-subject
cells and `M` within-subjects factors of sizes `b_0, ..., b_{M-1}`, where `r = 0` is the Dunnett
factor (`eq:K-slices`). -/
def nWaySlices (C M : ℕ) (b : Fin M → ℕ) : ℕ :=
  C * ∏ r : Fin M with 0 < r.1, b r

theorem nWaySlices_def (C M : ℕ) (b : Fin M → ℕ) :
    nWaySlices C M b = C * ∏ r : Fin M with 0 < r.1, b r := by unfold nWaySlices; rfl

@[simp]
theorem nWaySlices_zero (C : ℕ) (b : Fin 0 → ℕ) : nWaySlices C 0 b = C := by
  simp [nWaySlices_def]

@[simp]
theorem nWaySlices_one (C : ℕ) (b : Fin 1 → ℕ) : nWaySlices C 1 b = C := by
  simp [nWaySlices_def]

@[simp]
theorem nWaySlices_two (C : ℕ) (b : Fin 2 → ℕ) : nWaySlices C 2 b = C * b 1 := by
  rw [nWaySlices_def]
  have h1 : (Finset.univ.filter fun r : Fin 2 ↦ 0 < r.1) = {1} := by decide
  rw [h1, Finset.prod_singleton]

theorem nWaySlices_pos {C M : ℕ} {b : Fin M → ℕ} (hC : 0 < C)
    (hb : ∀ r : Fin M, 0 < r.1 → 0 < b r) :
    0 < nWaySlices C M b := by
  rw [nWaySlices_def]
  exact Nat.mul_pos hC (Finset.prod_pos fun r hr ↦ hb r (Finset.mem_filter.mp hr).2)

/-- Denominator degrees of freedom `ν = C * (n - 1)` for a balanced marginal comparison on a
between-subjects factor (`sec:nway-marg`), invariant under additional within-subjects levels. -/
def betweenMarginalDf (C n : ℕ) : ℕ :=
  C * (n - 1)

theorem betweenMarginalDf_def (C n : ℕ) : betweenMarginalDf C n = C * (n - 1) := by
  unfold betweenMarginalDf; rfl

/-- Error degrees of freedom `ν = C * (n - 1) * ∏_{r=1}^M (b_r - 1)` for the interaction of
all `M` within-subjects factors with subjects within between-cells (`sec:mm-twoway`). -/
def nWayInteractionDf (C n M : ℕ) (b : Fin M → ℕ) : ℕ :=
  C * (n - 1) * ∏ r : Fin M, (b r - 1)

theorem nWayInteractionDf_def (C n M : ℕ) (b : Fin M → ℕ) :
    nWayInteractionDf C n M b = C * (n - 1) * ∏ r : Fin M, (b r - 1) := by
  unfold nWayInteractionDf; rfl

@[simp]
theorem nWayInteractionDf_one (C n : ℕ) (b : Fin 1 → ℕ) :
    nWayInteractionDf C n 1 b = C * (n - 1) * (b 0 - 1) := by
  simp [nWayInteractionDf_def]

/-! ### 2. Marginal Comparisons (`sec:nway-marg`) -/

section MarginalComparisons

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Equal-weight marginal mean `(1 / |ι|) ∑_{u ∈ ι} Y m u` of level `m` across the remaining
factor combinations `ι` (`sec:nway-marg`). -/
noncomputable def marginalAverage {ι : Type*} [Fintype ι] {α : Type*}
    (Y : α → ι → Ω → ℝ) (m : α) (ω : Ω) : ℝ :=
  (∑ u : ι, Y m u ω) / (Fintype.card ι : ℝ)

theorem marginalAverage_def {ι : Type*} [Fintype ι] {α : Type*}
    (Y : α → ι → Ω → ℝ) (m : α) (ω : Ω) :
    marginalAverage Y m ω = (∑ u : ι, Y m u ω) / (Fintype.card ι : ℝ) := by
  unfold marginalAverage; rfl

omit [IsProbabilityMeasure μ] in
private lemma memLp_marginalAverage {ι : Type*} [Fintype ι] {α : Type*}
    {Y : α → ι → Ω → ℝ} (hY : ∀ m u, MemLp (Y m u) 2 μ) (m : α) :
    MemLp (marginalAverage Y m) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ u : ι, Y m u ω) 2 μ := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ u ∈ insert a s, Y m u ω) =
          (fun ω ↦ Y m a ω) + (fun ω ↦ ∑ u ∈ s, Y m u ω) := by ext ω; simp [Finset.sum_insert ha]
      rw [heq]; exact (hY m a).add ih
  have hdiv : marginalAverage Y m = fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ u : ι, Y m u ω := by
    ext ω; rw [marginalAverage_def, div_eq_inv_mul]
  rw [hdiv]; exact hsum.const_mul _

/-- **Section 3.1 (`sec:nway-marg`, between-subjects marginal contrast)**:
Averaging the within-subjects factors with equal weights across independent between-cells yields
uncorrelated marginal means with common variance `τSq > 0`, so every pair of distinct Dunnett
contrasts has correlation `1 / 2` for every subject variance, by Proposition 5 (`prop_common`). -/
theorem pearsonCorr_betweenMarginalContrast {p : ℕ} (hp : 1 ≤ p)
    {ι : Type*} [Fintype ι] {Y : Fin (p + 1) → ι → Ω → ℝ}
    (hY : ∀ m u, MemLp (Y m u) 2 μ) {τSq : ℝ} (hτ : 0 < τSq)
    (hvar : ∀ m, Var[marginalAverage Y m; μ] = τSq)
    (hindep : ∀ m₁ m₂ : Fin (p + 1), m₁ ≠ m₂ →
      IndepFun (fun ω u ↦ Y m₁ u ω) (fun ω u ↦ Y m₂ u ω) μ)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    ProbabilityTheory.pearsonCorr
        (fun ω ↦ marginalAverage Y i ω - marginalAverage Y 0 ω)
        (fun ω ↦ marginalAverage Y k ω - marginalAverage Y 0 ω) μ = 1 / 2 := by
  have havg_meas : Measurable (fun f : ι → ℝ ↦ (∑ u : ι, f u) / (Fintype.card ι : ℝ)) :=
    (Finset.measurable_sum Finset.univ fun u _ ↦ measurable_pi_apply u).div_const _
  have huncorr : ∀ m₁ m₂ : Fin (p + 1), m₁ ≠ m₂ →
      cov[marginalAverage Y m₁, marginalAverage Y m₂; μ] = 0 := fun m₁ m₂ hm ↦
    ((hindep m₁ m₂ hm).comp havg_meas havg_meas).covariance_eq_zero
      (memLp_marginalAverage hY m₁) (memLp_marginalAverage hY m₂)
  exact ((prop_common hp (memLp_marginalAverage hY) hτ hvar huncorr).2 i k hi0 hk0 hik).2

/-- **Section 3.1 (`sec:nway-marg`, within-subjects marginal contrast)**:
Averaging the remaining factors first cancels any random effect `U` that does not involve the
compared within-subjects factor; under within-subject compound symmetry (`0 < τSq`,
`-1 / p ≤ ρY < 1`), the correlation between distinct control contrasts returns to `1 / 2`, by
Proposition 1 (`prop_cs`). -/
theorem pearsonCorr_withinMarginalContrast {p : ℕ} (hp : 1 ≤ p)
    {ι : Type*} [Fintype ι] {Y : Fin (p + 1) → ι → Ω → ℝ}
    (hY : ∀ i u, MemLp (Y i u) 2 μ) (U : Ω → ℝ)
    {τSq ρY : ℝ} (hτ : 0 < τSq) (hρ_lo : -1 / (p : ℝ) ≤ ρY) (hρ_hi : ρY < 1)
    (hvar : ∀ i, Var[marginalAverage Y i; μ] = τSq)
    (hcov : ∀ i j : Fin (p + 1), i ≠ j →
      cov[marginalAverage Y i, marginalAverage Y j; μ] = ρY * τSq)
    {i k : Fin (p + 1)} (hi0 : i ≠ 0) (hk0 : k ≠ 0) (hik : i ≠ k) :
    ProbabilityTheory.pearsonCorr
        (fun ω ↦ (marginalAverage Y i ω + U ω) - (marginalAverage Y 0 ω + U ω))
        (fun ω ↦ (marginalAverage Y k ω + U ω) - (marginalAverage Y 0 ω + U ω)) μ = 1 / 2 := by
  have hci : (fun ω ↦ (marginalAverage Y i ω + U ω) - (marginalAverage Y 0 ω + U ω)) =
      fun ω ↦ marginalAverage Y i ω - marginalAverage Y 0 ω := by ext ω; ring
  have hck : (fun ω ↦ (marginalAverage Y k ω + U ω) - (marginalAverage Y 0 ω + U ω)) =
      fun ω ↦ marginalAverage Y k ω - marginalAverage Y 0 ω := by ext ω; ring
  rw [hci, hck]
  exact ((prop_cs hp (memLp_marginalAverage hY) hτ hρ_lo hρ_hi hvar hcov).2.2
    i k hi0 hk0 hik).2

end MarginalComparisons

/-- Integrability of the root-chi-square scale density `chiSqScalePDF ν` on `(0, ∞)` for
every `0 ≤ ν`. -/
theorem integrableOn_chiSqScalePDF_Ioi {ν : ℝ} (hν : 0 ≤ ν) :
    IntegrableOn (chiSqScalePDF ν) (Ioi (0 : ℝ)) := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · exact integrableOn_zero.congr_fun
      (fun w hw ↦ by rw [chiSqScalePDF_of_pos hw]; simp) measurableSet_Ioi
  · have hconst : IntegrableOn (fun w : ℝ ↦ (ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) *
        Real.Gamma (ν / 2))) * (w ^ (ν - 1) * Real.exp (-(ν / 2) * w ^ 2))) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hν_pos) (by linarith)).const_mul _
    refine hconst.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
    rw [chiSqScalePDF_of_pos hw]; dsimp only
    rw [show -(ν / 2) * w ^ 2 = -ν * w ^ 2 / 2 by ring]; ring

/-- Normalization `∫₀^∞ f_ν(w) dw = 1` of the standardized chi-square scale density
(`eq:wdensity`) for every `0 < ν`. -/
theorem integral_chiSqScalePDF_eq_one {ν : ℝ} (hν : 0 < ν) :
    ∫ w in Ioi (0 : ℝ), chiSqScalePDF ν w = 1 := by
  have heq : EqOn (chiSqScalePDF ν) (fun w : ℝ ↦ (ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) *
      Real.Gamma (ν / 2))) * (w ^ (ν - 1) * Real.exp (-(ν / 2) * w ^ (2 : ℝ)))) (Ioi (0 : ℝ)) :=
    fun w hw ↦ by rw [chiSqScalePDF_of_pos hw]; dsimp only; rw [Real.rpow_two]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow zero_lt_two (by linarith : -1 < ν - 1) (half_pos hν),
    show ((ν - 1) + 1) / 2 = ν / 2 by ring, show -((ν - 1) + 1) / 2 = -(ν / 2) by ring,
    Real.div_rpow hν.le (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : (2 : ℝ) ^ (ν / 2 - 1) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (ν / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [Real.rpow_one] at h1
  have hnu : ν ^ (ν / 2) * ν ^ (-(ν / 2)) = 1 := by
    rw [← Real.rpow_add hν, add_neg_cancel, Real.rpow_zero]
  have h2 : (2 : ℝ) ^ (ν / 2 - 1) * 2 * (2 : ℝ) ^ (-(ν / 2)) = 1 := by
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hG : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  calc
    ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2)) *
        (ν ^ (-(ν / 2)) / (2 : ℝ) ^ (-(ν / 2)) * (1 / 2) * Real.Gamma (ν / 2)) =
        (ν ^ (ν / 2) * ν ^ (-(ν / 2))) * (Real.Gamma (ν / 2) / Real.Gamma (ν / 2)) /
          ((2 : ℝ) ^ (ν / 2 - 1) * 2 * (2 : ℝ) ^ (-(ν / 2))) := by ring
    _ = 1 := by rw [hnu, h2, div_self hG]; norm_num

/-! ### 3. Block Integral Probabilistic Reductions (`sec:mm-twoway`, `eq:mm-blocks`) -/

section BlockIntegralReductions

private lemma indepFun_prod_right_of_indepFun
    {Ω α β γ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} (hY : Measurable Y)
    {Z : Ω → γ} (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hZ_XY : IndepFun Z (fun ω ↦ (X ω, Y ω)) P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A BC hA hBC
  have hYZ : Measurable (fun ω ↦ (Y ω, Z ω)) := hY.prodMk hZ
  have hμ : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp
      (hZ_XY.symm.comp measurable_snd measurable_id)
  let μ₃ : Measure (β × γ) := (P.restrict (X ⁻¹' A)).map (fun ω ↦ (Y ω, Z ω))
  let μ₄ : Measure (β × γ) := P (X ⁻¹' A) • ((P.map Y).prod (P.map Z))
  let rects := image2 (· ×ˢ ·) {B : Set β | MeasurableSet B} {C : Set γ | MeasurableSet C}
  have h_rect : ∀ E ∈ rects, μ₃ E = μ₄ E := by
    rintro _ ⟨B, hB, C, hC, rfl⟩
    have h1 : μ₃ (B ×ˢ C) = P ((fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ B) ∩ Z ⁻¹' C) := by
      rw [Measure.map_apply hYZ (hB.prod hC), Measure.restrict_apply' (hX hA)]
      congr 1; ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
    have h2 : P ((fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ B) ∩ Z ⁻¹' C) =
        P (X ⁻¹' A) * P (Y ⁻¹' B) * P (Z ⁻¹' C) := by
      rw [hZ_XY.symm.measure_inter_preimage_eq_mul (A ×ˢ B) C (hA.prod hB) hC,
        show (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ B) = X ⁻¹' A ∩ Y ⁻¹' B by ext ω; simp,
        hXY.measure_inter_preimage_eq_mul A B hA hB]
    simp only [μ₄, smul_apply, smul_eq_mul, h1, h2, Measure.prod_prod,
      Measure.map_apply hY hB, Measure.map_apply hZ hC, mul_assoc]
  have hE := congrArg (fun m ↦ m BC) (ext_of_generate_finite rects generateFrom_prod.symm
    isPiSystem_prod h_rect
    (h_rect univ ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩))
  simp only [μ₃, μ₄, Measure.map_apply hYZ hBC, Measure.restrict_apply' (hX hA),
    smul_apply, smul_eq_mul, ← hμ] at hE
  rwa [Set.inter_comm] at hE

private lemma block_normals_indep_data
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K q : ℕ} {V : Fin K → Fin (q + 1) → Ω → ℝ}
    (hV_meas : ∀ s' j, Measurable (V s' j))
    (hV_indep : iIndepFun (fun p : Fin K × Fin (q + 1) ↦ V p.1 p.2) P)
    (hV_law : ∀ s' j, HasLaw (V s' j) (gaussianReal 0 1) P)
    {s : Ω → ℝ} (hs : Measurable s)
    (hsV : IndepFun s (fun (ω : Ω) (p : Fin K × Fin (q + 1)) ↦ V p.1 p.2 ω) P) :
    let ξ : Ω → (Fin K → ℝ) := fun ω s' ↦ V s' 0 ω
    let η : Fin (K * q) → Ω → ℝ := fun idx ω ↦
      V (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2.succ ω
    Measurable ξ ∧ HasLaw ξ (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1) P ∧
      iIndepFun η P ∧
      IndepFun (fun ω idx ↦ η idx ω) (fun ω ↦ (ξ ω, s ω)) P ∧
      IndepFun s ξ P := by
  intro ξ η
  have hξ_meas : Measurable ξ := Measurable.of_eval fun s' ↦ hV_meas s' 0
  let injTreat : Fin (K * q) → Fin K × Fin (q + 1) := fun idx ↦
    ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2.succ)
  have hinj : Function.Injective injTreat := fun _ _ h ↦ finProdFinEquiv.symm.injective
    (Prod.ext (Prod.mk.inj h).1 (Fin.succ_injective _ (Prod.mk.inj h).2))
  let S := Finset.univ.image injTreat
  let T := Finset.univ.image fun s' : Fin K ↦ (s', (0 : Fin (q + 1)))
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun p hpS hpT ↦ by
    rcases Finset.mem_image.mp hpS with ⟨idx, _, rfl⟩
    rcases Finset.mem_image.mp hpT with ⟨s', _, hs'⟩
    exact Fin.succ_ne_zero _ (congrArg Prod.snd hs'.symm)
  let projAll : (Fin K × Fin (q + 1) → ℝ) → (Fin (K * q) → ℝ) × (Fin K → ℝ) :=
    fun f ↦ (fun idx ↦ f (injTreat idx), fun s' ↦ f (s', 0))
  exact ⟨hξ_meas,
    (hV_indep.precomp (g := fun s' : Fin K ↦ (s', (0 : Fin (q + 1))))
      fun _ _ h ↦ congrArg Prod.fst h).hasLaw_pi fun s' ↦ hV_law s' 0,
    hV_indep.precomp hinj,
    indepFun_prod_right_of_indepFun (Measurable.of_eval fun _ ↦ hV_meas _ _) hξ_meas hs
      ((hV_indep.indepFun_finset S T hST fun p ↦ hV_meas p.1 p.2).comp
        (φ := fun f idx ↦ f ⟨injTreat idx, Finset.mem_image_of_mem _ (Finset.mem_univ idx)⟩)
        (ψ := fun f s' ↦ f ⟨(s', 0), Finset.mem_image_of_mem _ (Finset.mem_univ s')⟩)
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
      (hsV.comp (φ := id) (ψ := projAll) measurable_id
        ((Measurable.of_eval fun idx ↦ measurable_pi_apply (injTreat idx)).prodMk
          (Measurable.of_eval fun s' ↦ measurable_pi_apply (s', 0)))),
    hsV.comp measurable_id (Measurable.of_eval fun s' ↦ measurable_pi_apply (s', 0))⟩

private lemma integral_scale_pi_gaussianReal_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {ξ : Ω → (Fin K → ℝ)} (hξ : Measurable ξ)
    (hξ_law : HasLaw ξ (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1) P)
    {s : Ω → ℝ} (hs : Measurable s) {ν σ : ℝ} (hν : 0 < ν)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hsξ : IndepFun s ξ P)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_bound : ∀ w v, ‖g w v‖ ≤ 1) :
    ∫ ω, (∏ s' : Fin K, g (s ω / σ) (ξ ω s')) ∂P =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ, g w v * stdNormalPDF v) ^ K * chiSqScalePDF ν w := by
  let μw : Measure ℝ := volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)
  let μU : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ gaussianReal 0 1
  have hw_meas : Measurable (fun ω ↦ s ω / σ) := hs.div_const σ
  have : IsFiniteMeasure μw := by
    change IsFiniteMeasure (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r))
    rw [← hw_law.map_eq]; infer_instance
  have hmap : P.map (fun ω ↦ (s ω / σ, ξ ω)) = μw.prod μU := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hw_meas.aemeasurable hξ.aemeasurable).mp
      (hsξ.comp (measurable_id.div_const σ) measurable_id), hw_law.map_eq, hξ_law.map_eq]
  let f : ℝ → (Fin K → ℝ) → ℝ := fun r u ↦ ∏ s' : Fin K, g r (u s')
  have hf_meas : Measurable (Function.uncurry f) :=
    Finset.measurable_prod Finset.univ fun s' _ ↦
      hg_meas.comp (measurable_fst.prodMk ((measurable_pi_apply s').comp measurable_snd))
  have hf_int : Integrable (Function.uncurry f) (μw.prod μU) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [Function.uncurry, f]; rw [Real.norm_eq_abs, Finset.abs_prod]
      classical
      induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : |g q.1 (q.2 a)| ≤ 1 := by simpa [Real.norm_eq_abs] using hg_bound q.1 (q.2 a)
        nlinarith [abs_nonneg (g q.1 (q.2 a)),
          Finset.prod_nonneg (s := s) fun i _ ↦ abs_nonneg (g q.1 (q.2 i))])
  have h1 : ∫ ω, f (s ω / σ) (ξ ω) ∂P = ∫ q, Function.uncurry f q ∂(μw.prod μU) := by
    rw [← hmap, integral_map (hw_meas.prodMk hξ).aemeasurable hf_meas.aestronglyMeasurable]; rfl
  rw [h1, integral_prod _ hf_int]; dsimp only [Function.uncurry_apply_pair]
  have h_nn : 0 ≤ᵐ[volume] chiSqScalePDF ν :=
    Filter.Eventually.of_forall (chiSqScalePDF_nonneg hν.le)
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (measurable_chiSqScalePDF ν).aemeasurable h_nn]
  simp_rw [smul_eq_mul, mul_comm (chiSqScalePDF ν _)]
  have hint_outer :
      Integrable (fun r : ℝ ↦ (∫ u : Fin K → ℝ, f r u ∂μU) * chiSqScalePDF ν r) :=
    ((TauCeti.Probability.integrable_withDensity_ofReal_iff (g := fun r ↦ ∫ u, f r u ∂μU)
      (measurable_chiSqScalePDF ν).aemeasurable h_nn).mp hf_int.integral_prod_left).congr
      (Filter.Eventually.of_forall fun r ↦ by simp [smul_eq_mul, mul_comm])
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_outer.integrableOn hint_outer.integrableOn,
    setIntegral_eq_zero_of_ae_eq_zero
      (Filter.Eventually.of_forall fun r hr ↦ by simp [chiSqScalePDF_of_nonpos hr]), zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  congr 1
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin K) (v : ℝ) ↦ g r v),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← integral_mul_stdNormalPDF_eq]

private lemma prob_nWayDunnettBlock_aux
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K q : ℕ} {σ ν d : ℝ} (hν : 0 < ν)
    {z : Fin K → Fin q → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {V : Fin K → Fin (q + 1) → Ω → ℝ}
    (hV_meas : ∀ s' j, Measurable (V s' j))
    (hV_indep : iIndepFun (fun p : Fin K × Fin (q + 1) ↦ V p.1 p.2) P)
    (hV_law : ∀ s' j, HasLaw (V s' j) (gaussianReal 0 1) P)
    (hsV : IndepFun s (fun (ω : Ω) (p : Fin K × Fin (q + 1)) ↦ V p.1 p.2 ω) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ (s' : Fin K) (i : Fin q) (ω : Ω),
      z s' i ω / σ = (V s' i.succ ω - V s' 0 ω) / √2)
    (E : ℝ → ℝ → Prop) (Φ : ℝ → ℝ → ℝ)
    (hΦ_meas : Measurable (Function.uncurry Φ)) (hΦ_bound : ∀ w v, ‖Φ w v‖ ≤ 1)
    (hcond : let ξ : Ω → (Fin K → ℝ) := fun ω s' ↦ V s' 0 ω
      let η : Fin (K * q) → Ω → ℝ := fun idx ω ↦
        V (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2.succ ω
      let z' : Fin (K * q) → Ω → ℝ := fun idx ω ↦
        z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 ω
      let a : Fin (K * q) → (Fin K → ℝ) → ℝ :=
        fun idx u ↦ -(1 / √2) * u (finProdFinEquiv.symm idx).1
      Measurable ξ → (∀ idx, Measurable (a idx)) →
      iIndepFun η P → (∀ idx, HasLaw (η idx) (gaussianReal 0 1) P) →
      IndepFun (fun ω idx ↦ η idx ω) (fun ω ↦ (ξ ω, s ω)) P →
      (∀ idx ω, z' idx ω / σ = a idx (ξ ω) + (1 / √2) * η idx ω) →
      P.real {ω | ∀ idx, E (z' idx ω) (d * s ω)} =
        ∫ ω, ∏ idx : Fin (K * q), Φ (s ω / σ) (ξ ω (finProdFinEquiv.symm idx).1) ∂P) :
    P.real {ω | ∀ s' i, E (z s' i ω) (d * s ω)} =
      ∫ w in Ioi (0 : ℝ), (∫ v : ℝ, (Φ w v) ^ q * stdNormalPDF v) ^ K * chiSqScalePDF ν w := by
  obtain ⟨hξ_meas, hξ_law, hη_indep, hη_ξs, hsξ⟩ :=
    block_normals_indep_data hV_meas hV_indep hV_law hs hsV
  rw [show {ω | ∀ s' i, E (z s' i ω) (d * s ω)} = {ω | ∀ idx : Fin (K * q),
      E (z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 ω) (d * s ω)} by
    ext ω; simp only [mem_ofPred_eq]
    exact ⟨fun h idx ↦ h _ _, fun h s' i ↦ by simpa using h (finProdFinEquiv (s', i))⟩,
    hcond hξ_meas (fun _ ↦ measurable_const.mul (measurable_pi_apply _))
      hη_indep (fun _ ↦ hV_law _ _) hη_ξs (fun idx ω ↦ by dsimp only; rw [hz]; ring)]
  simp_rw [show ∀ ω, (∏ idx : Fin (K * q), Φ (s ω / σ) (V (finProdFinEquiv.symm idx).1 0 ω)) =
      ∏ s' : Fin K, (Φ (s ω / σ) (V s' 0 ω)) ^ q from fun ω ↦ by
    rw [Fintype.prod_equiv finProdFinEquiv.symm
      (fun idx : Fin (K * q) ↦ Φ (s ω / σ) (V (finProdFinEquiv.symm idx).1 0 ω))
      (fun p : Fin K × Fin q ↦ Φ (s ω / σ) (V p.1 0 ω)) (fun _ ↦ rfl),
      Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun s' _ ↦ by simp]
  exact integral_scale_pi_gaussianReal_eq hξ_meas hξ_law hs hν hw_law hsξ
    (fun w v ↦ (Φ w v) ^ q) (hΦ_meas.pow_const q)
    (fun w v ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hΦ_bound w v))

/-- **Section 3.2 (`sec:mm-twoway`, `eq:mm-blocks` one-sided)**:
Given `K` independent slices `s' : Fin K` of `q` standardized control contrasts
`z s' i / σ = (V s' i.succ - V s' 0) / √2` with i.i.d. standard normals
`V : Fin K → Fin (q + 1) → Ω → ℝ` and an independent shared scale `s` such that `w = s / σ`
has density `chiSqScalePDF ν`, the joint one-sided probability reduces to the `N`-way one-sided
Dunnett block integral (`nWayDunnettOneSidedBlockIntegral K q ν d'`). -/
theorem prob_nWayDunnettBlock_oneSided
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K q : ℕ} {σ ν d' : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    {z : Fin K → Fin q → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {V : Fin K → Fin (q + 1) → Ω → ℝ}
    (hV_meas : ∀ s' j, Measurable (V s' j))
    (hV_indep : iIndepFun (fun p : Fin K × Fin (q + 1) ↦ V p.1 p.2) P)
    (hV_law : ∀ s' j, HasLaw (V s' j) (gaussianReal 0 1) P)
    (hsV : IndepFun s (fun (ω : Ω) (p : Fin K × Fin (q + 1)) ↦ V p.1 p.2 ω) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ (s' : Fin K) (i : Fin q) (ω : Ω),
      z s' i ω / σ = (V s' i.succ ω - V s' 0 ω) / √2) :
    P.real {ω | ∀ s' i, z s' i ω < d' * s ω} =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ, (stdNormalCDF (v + d' * w * √2)) ^ q * stdNormalPDF v) ^ K *
          chiSqScalePDF ν w := by
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine prob_nWayDunnettBlock_aux hν hs hV_meas hV_indep hV_law hsV hw_law hz
    (· < ·) (fun w v ↦ stdNormalCDF (v + d' * w * √2))
    (measurable_stdNormalCDF.comp (by
      change Measurable (fun p : ℝ × ℝ ↦ p.2 + d' * p.1 * √2); fun_prop))
    (fun w v ↦ by rw [Real.norm_of_nonneg (stdNormalCDF_nonneg _)]; exact stdNormalCDF_le_one _)
    (fun hξ ha hη hη_law hη_ξs hz' ↦ ?_)
  rw [prob_forall_lt_mul_eq_integral hσ hs hξ ha (fun _ ↦ by positivity) hη hη_law hη_ξs hz']
  congr 1 with ω; refine Finset.prod_congr rfl fun idx _ ↦ ?_
  congr 1; dsimp only; field_simp [h2]; ring

/-- **Section 3.2 (`sec:mm-twoway`, `eq:mm-blocks` two-sided)**:
Under the same `N`-way independent-slice setup with `0 ≤ d''` and `0 < s`, the joint two-sided
probability reduces to the `N`-way two-sided Dunnett block integral
(`nWayDunnettBlockIntegral K q ν d''`). -/
theorem prob_nWayDunnettBlock_twoSided
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K q : ℕ} {σ ν d'' : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {z : Fin K → Fin q → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {V : Fin K → Fin (q + 1) → Ω → ℝ}
    (hV_meas : ∀ s' j, Measurable (V s' j))
    (hV_indep : iIndepFun (fun p : Fin K × Fin (q + 1) ↦ V p.1 p.2) P)
    (hV_law : ∀ s' j, HasLaw (V s' j) (gaussianReal 0 1) P)
    (hsV : IndepFun s (fun (ω : Ω) (p : Fin K × Fin (q + 1)) ↦ V p.1 p.2 ω) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ (s' : Fin K) (i : Fin q) (ω : Ω),
      z s' i ω / σ = (V s' i.succ ω - V s' 0 ω) / √2) :
    P.real {ω | ∀ s' i, |z s' i ω| < d'' * s ω} =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ,
          (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) ^ q *
            stdNormalPDF v) ^ K *
          chiSqScalePDF ν w := by
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine prob_nWayDunnettBlock_aux hν hs hV_meas hV_indep hV_law hsV hw_law hz
    (fun x b ↦ |x| < b)
    (fun w v ↦ stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2))
    ((measurable_stdNormalCDF.comp (by
      change Measurable (fun p : ℝ × ℝ ↦ p.2 + d'' * p.1 * √2); fun_prop)).sub
      (measurable_stdNormalCDF.comp (by
        change Measurable (fun p : ℝ × ℝ ↦ p.2 - d'' * p.1 * √2); fun_prop)))
    (fun w v ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [stdNormalCDF_nonneg (v + d'' * w * √2),
               stdNormalCDF_le_one (v - d'' * w * √2)],
             by linarith [stdNormalCDF_le_one (v + d'' * w * √2),
               stdNormalCDF_nonneg (v - d'' * w * √2)]⟩)
    (fun hξ ha hη hη_law hη_ξs hz' ↦ ?_)
  rw [prob_forall_abs_lt_mul_eq_integral hσ hd'' hs hs_pos hξ ha
    (fun _ ↦ by positivity) hη hη_law hη_ξs hz']
  congr 1 with ω; refine Finset.prod_congr rfl fun idx _ ↦ ?_
  have h1 : (d'' * (s ω / σ) - -(1 / √2) * V (finProdFinEquiv.symm idx).1 0 ω) / (1 / √2) =
      V (finProdFinEquiv.symm idx).1 0 ω + d'' * (s ω / σ) * √2 := by field_simp [h2]; ring
  have h2' : (-d'' * (s ω / σ) - -(1 / √2) * V (finProdFinEquiv.symm idx).1 0 ω) / (1 / √2) =
      V (finProdFinEquiv.symm idx).1 0 ω - d'' * (s ω / σ) * √2 := by field_simp [h2]; ring
  dsimp only; rw [h1, h2']

/-- **Section 3.2 (`sec:mm-twoway`, `eq:tukey-blocks`)**:
Given `K` independent slices `s' : Fin K` of `k ≥ 1` i.i.d. standard normal variables `Z s' i`
and an independent shared scale `s` such that `w = s / σ` has density `chiSqScalePDF ν`, the
simultaneous pairwise-range probability `P(∀ s' i j, Z s' i - Z s' j ≤ d_T (s / σ) √2)` reduces
to the `N`-way Tukey studentized-range block integral (`nWayTukeyBlockIntegral K k ν dT`). -/
theorem prob_nWayTukeyBlock
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K k : ℕ} (hk : 1 ≤ k) {σ ν dT : ℝ} (_hσ : 0 < σ) (hν : 0 < ν) (hdT : 0 ≤ dT)
    {Z : Fin K → Fin k → Ω → ℝ} (hZ : ∀ s' i, Measurable (Z s' i))
    (hZ_indep : iIndepFun (fun p : Fin K × Fin k ↦ Z p.1 p.2) P)
    (hZ_law : ∀ s' i, HasLaw (Z s' i) (gaussianReal 0 1) P)
    {s : Ω → ℝ} (hs : Measurable s)
    (hsZ : IndepFun s (fun (ω : Ω) (p : Fin K × Fin k) ↦ Z p.1 p.2 ω) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P) :
    P.real {ω | ∀ (s' : Fin K) (i j : Fin k),
        Z s' i ω - Z s' j ω ≤ dT * (s ω / σ) * √2} =
      ∫ w in Ioi (0 : ℝ),
        ((k : ℝ) *
          ∫ x : ℝ,
            stdNormalPDF x * (stdNormalCDF (x + dT * w * √2) - stdNormalCDF x) ^ (k - 1)) ^ K *
          chiSqScalePDF ν w := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp [integral_chiSqScalePDF_eq_one hν]
  · let μZ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
    let μK : Measure (Fin K → Fin k → ℝ) := Measure.pi fun _ : Fin K ↦ μZ
    let μAll : Measure (Fin K × Fin k → ℝ) := Measure.pi fun _ : Fin K × Fin k ↦ gaussianReal 0 1
    let μw : Measure ℝ := volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)
    let Zvec : Ω → (Fin K × Fin k → ℝ) := fun ω p ↦ Z p.1 p.2 ω
    have hZvec_meas : Measurable Zvec := Measurable.of_eval fun p ↦ hZ p.1 p.2
    have hZvec_law : HasLaw Zvec μAll P := hZ_indep.hasLaw_pi fun p ↦ hZ_law p.1 p.2
    have hw_meas : Measurable (fun ω ↦ s ω / σ) := hs.div_const σ
    have : IsFiniteMeasure μw := by
      change IsFiniteMeasure (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r))
      rw [← hw_law.map_eq]; infer_instance
    have hmap : P.map (fun ω ↦ (s ω / σ, Zvec ω)) = μw.prod μAll := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hw_meas.aemeasurable hZvec_meas.aemeasurable).mp
        (hsZ.comp (measurable_id.div_const σ) measurable_id), hw_law.map_eq, hZvec_law.map_eq]
    let E : Set (ℝ × (Fin K × Fin k → ℝ)) :=
      {q | ∀ (s' : Fin K) (i j : Fin k), q.2 (s', i) - q.2 (s', j) ≤ dT * q.1 * √2}
    have hE_meas : MeasurableSet E := by
      have heq : E = ⋂ s' : Fin K, ⋂ i : Fin k, ⋂ j : Fin k,
          {q : ℝ × (Fin K × Fin k → ℝ) | q.2 (s', i) - q.2 (s', j) ≤ dT * q.1 * √2} := by
        ext q; simp [E]
      rw [heq]; exact MeasurableSet.iInter fun s' ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun j ↦ measurableSet_le
          (((measurable_pi_apply (s', i)).comp measurable_snd).sub
            ((measurable_pi_apply (s', j)).comp measurable_snd))
          ((measurable_fst.const_mul dT).mul_const √2)
    have hpre : {ω | ∀ (s' : Fin K) (i j : Fin k), Z s' i ω - Z s' j ω ≤ dT * (s ω / σ) * √2} =
        (fun ω ↦ (s ω / σ, Zvec ω)) ⁻¹' E := by ext ω; simp [E, Zvec]
    have hE_int : Integrable (E.indicator (1 : ℝ × (Fin K × Fin k → ℝ) → ℝ)) (μw.prod μAll) :=
      Integrable.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun q ↦ by by_cases hq : q ∈ E <;> simp [hq])
    rw [hpre, measureReal_def, ← Measure.map_apply (hw_meas.prodMk hZvec_meas) hE_meas,
      hmap, ← measureReal_def, ← integral_indicator_one hE_meas, integral_prod _ hE_int]
    have h_nn : 0 ≤ᵐ[volume] chiSqScalePDF ν :=
      Filter.Eventually.of_forall (chiSqScalePDF_nonneg hν.le)
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (measurable_chiSqScalePDF ν).aemeasurable h_nn]
    simp_rw [smul_eq_mul, mul_comm (chiSqScalePDF ν _)]
    have hint_outer : Integrable (fun r : ℝ ↦
        (∫ z : Fin K × Fin k → ℝ, E.indicator (1 : ℝ × (Fin K × Fin k → ℝ) → ℝ) (r, z) ∂μAll) *
          chiSqScalePDF ν r) :=
      ((TauCeti.Probability.integrable_withDensity_ofReal_iff
        (g := fun r ↦ ∫ z, E.indicator (1 : ℝ × (Fin K × Fin k → ℝ) → ℝ) (r, z) ∂μAll)
        (measurable_chiSqScalePDF ν).aemeasurable h_nn).mp hE_int.integral_prod_left).congr
        (Filter.Eventually.of_forall fun r ↦ by simp [smul_eq_mul, mul_comm])
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := 0),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_outer.integrableOn hint_outer.integrableOn,
      setIntegral_eq_zero_of_ae_eq_zero
        (Filter.Eventually.of_forall fun r hr ↦ by simp [chiSqScalePDF_of_nonpos hr]), zero_add]
    let unc : (Fin K → Fin k → ℝ) → (Fin K × Fin k → ℝ) := fun f p ↦ f p.1 p.2
    have hunc_meas : Measurable unc :=
      Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    have hunc_map : μK.map unc = μAll := by
      refine (Measure.pi_eq fun S hS ↦ ?_).symm
      rw [Measure.map_apply hunc_meas (MeasurableSet.univ_pi hS)]
      have hpre_pi : unc ⁻¹' Set.pi Set.univ S =
          Set.pi Set.univ (fun s' : Fin K ↦ Set.pi Set.univ fun i : Fin k ↦ S (s', i)) := by
        ext f; simp [unc]
      rw [hpre_pi, Measure.pi_pi]
      simp_rw [μZ, Measure.pi_pi]
      rw [Fintype.prod_prod_type]
    let s'₀ : Fin K := ⟨0, hK_pos⟩
    have hs'₀_law : HasLaw (fun ω i ↦ Z s'₀ i ω) μZ P :=
      (hZ_indep.precomp (g := fun i : Fin k ↦ (s'₀, i))
        fun _ _ h ↦ (Prod.mk.inj h).2).hasLaw_pi fun i ↦ hZ_law s'₀ i
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    congr 1
    let Bw : Set (Fin k → ℝ) := {y | ∀ i j : Fin k, y i - y j ≤ dT * w * √2}
    have hBw_meas : MeasurableSet Bw := by
      have heq : Bw = ⋂ i : Fin k, ⋂ j : Fin k, {y : Fin k → ℝ | y i - y j ≤ dT * w * √2} := by
        ext y; simp [Bw]
      rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply j)) measurable_const
    have h_ind_prod : ∀ f : Fin K → Fin k → ℝ,
        E.indicator (1 : ℝ × (Fin K × Fin k → ℝ) → ℝ) (w, unc f) =
          ∏ s' : Fin K, Bw.indicator (1 : (Fin k → ℝ) → ℝ) (f s') := fun f ↦ by
      by_cases hf : ∀ s', f s' ∈ Bw
      · have hE : (w, unc f) ∈ E := fun s' i j ↦ hf s' i j
        rw [Set.indicator_of_mem hE,
          Finset.prod_eq_one fun s' _ ↦ Set.indicator_of_mem (hf s') 1]
        rfl
      · push Not at hf
        rcases hf with ⟨s', hs'⟩
        have hE : (w, unc f) ∉ E := fun h ↦ hs' fun i j ↦ h s' i j
        have hzero : ∏ t : Fin K, Bw.indicator (1 : (Fin k → ℝ) → ℝ) (f t) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s') (Set.indicator_of_notMem hs' _)
        rw [Set.indicator_of_notMem hE, hzero]
    have h_meas_slice :
        Measurable (fun z : Fin K × Fin k → ℝ ↦
          E.indicator (1 : ℝ × (Fin K × Fin k → ℝ) → ℝ) (w, z)) :=
      (measurable_const.indicator hE_meas).comp (measurable_const.prodMk measurable_id)
    rw [← hunc_map, integral_map hunc_meas.aemeasurable h_meas_slice.aestronglyMeasurable]
    simp_rw [h_ind_prod]
    rw [integral_fintype_prod_eq_prod
        (fun (_ : Fin K) (y : Fin k → ℝ) ↦ Bw.indicator (1 : (Fin k → ℝ) → ℝ) y),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      integral_indicator_one hBw_meas, measureReal_def, ← hs'₀_law.map_eq,
      Measure.map_apply (Measurable.of_eval fun i ↦ hZ s'₀ i) hBw_meas, ← measureReal_def]
    have hset0 : (fun ω i ↦ Z s'₀ i ω) ⁻¹' Bw =
        {ω | ∀ i j : Fin k, Z s'₀ i ω - Z s'₀ j ω ≤ dT * w * √2} := rfl
    rw [hset0]
    congr 1
    exact pearsonHartleyIntegral_eq_prob hk (fun i ↦ hZ s'₀ i)
      (hZ_indep.precomp (g := fun i : Fin k ↦ (s'₀, i)) fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun i ↦ hZ_law s'₀ i) (mul_nonneg (mul_nonneg hdT hw.le) (Real.sqrt_nonneg 2))

/-- Equivalence of `prob_nWayTukeyBlock` with `nWayTukeyBlockIntegral K k ν dT`
(`eq:tukey-blocks`). -/
theorem prob_nWayTukeyBlock_eq_nWayTukeyBlockIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K k : ℕ} (hk : 1 ≤ k) {σ ν dT : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (hdT : 0 ≤ dT)
    {Z : Fin K → Fin k → Ω → ℝ} (hZ : ∀ s' i, Measurable (Z s' i))
    (hZ_indep : iIndepFun (fun p : Fin K × Fin k ↦ Z p.1 p.2) P)
    (hZ_law : ∀ s' i, HasLaw (Z s' i) (gaussianReal 0 1) P)
    {s : Ω → ℝ} (hs : Measurable s)
    (hsZ : IndepFun s (fun (ω : Ω) (p : Fin K × Fin k) ↦ Z p.1 p.2 ω) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P) :
    P.real {ω | ∀ (s' : Fin K) (i j : Fin k),
        Z s' i ω - Z s' j ω ≤ dT * (s ω / σ) * √2} =
      nWayTukeyBlockIntegral K k ν dT := by
  rw [prob_nWayTukeyBlock hk hσ hν hdT hZ hZ_indep hZ_law hs hsZ hw_law,
    nWayTukeyBlockIntegral_def]
  simp_rw [pearsonHartleyIntegral_def]

/-- Collapse of the two-sided Dunnett block integral (`eq:mm-blocks`) at `K = 1` to the
single-slice mixed-model integral (`eq:mm-two`). -/
theorem nWayDunnettBlockIntegral_one (q : ℕ) (ν d'' : ℝ) :
    (∫ w in Ioi (0 : ℝ),
      (∫ v : ℝ, (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) ^ q *
        stdNormalPDF v) ^ 1 * chiSqScalePDF ν w) =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ, (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) ^ q *
          stdNormalPDF v) * chiSqScalePDF ν w := by
  simp only [pow_one]

/-- Collapse of the one-sided Dunnett block integral at `K = 1` to the single-slice
mixed-model integral (`eq:mm-one`). -/
theorem nWayDunnettOneSidedBlockIntegral_one (q : ℕ) (ν d' : ℝ) :
    (∫ w in Ioi (0 : ℝ),
      (∫ v : ℝ, (stdNormalCDF (v + d' * w * √2)) ^ q * stdNormalPDF v) ^ 1 *
        chiSqScalePDF ν w) =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ, (stdNormalCDF (v + d' * w * √2)) ^ q * stdNormalPDF v) *
          chiSqScalePDF ν w := by
  simp only [pow_one]

/-- Collapse of the Tukey studentized-range block integral (`eq:tukey-blocks`) at `K = 1` to
the studentized-range double integral (`eq:tukey-student`) at threshold `dT * √2`. -/
theorem nWayTukeyBlockIntegral_one (k : ℕ) (ν dT : ℝ) :
    (∫ w in Ioi (0 : ℝ), (pearsonHartleyIntegral k (dT * w * √2)) ^ 1 * chiSqScalePDF ν w) =
      ∫ w in Ioi (0 : ℝ), pearsonHartleyIntegral k ((dT * √2) * w) * chiSqScalePDF ν w := by
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [pow_one]; congr 2; ring

/-- Known-variance (`ν = ∞`) two-sided Dunnett block coverage equals the `K`-th power of the
single-slice coverage (`sec:mm-twoway`, lines 2354–2356). -/
theorem nWayDunnettKnownVarTwoSided_eq_pow (K q : ℕ) (d'' : ℝ) :
    nWayDunnettKnownVarTwoSided K q d'' = (mixedModelKnownVarTwoSided q d'') ^ K :=
  nWayDunnettKnownVarTwoSided_def K q d''

/-- Known-variance (`ν = ∞`) one-sided Dunnett block coverage equals the `K`-th power of the
single-slice coverage (`sec:mm-twoway`). -/
theorem nWayDunnettKnownVarOneSided_eq_pow (K q : ℕ) (d' : ℝ) :
    nWayDunnettKnownVarOneSided K q d' = (mixedModelKnownVarOneSided q d') ^ K :=
  nWayDunnettKnownVarOneSided_def K q d'

/-- Known-variance (`ν = ∞`) Tukey studentized-range block coverage equals the `K`-th power of
the single-slice Pearson--Hartley integral (`sec:mm-twoway`). -/
theorem nWayTukeyKnownVar_eq_pow (K k : ℕ) (dT : ℝ) :
    nWayTukeyKnownVar K k dT = (pearsonHartleyIntegral k (dT * √2)) ^ K :=
  nWayTukeyKnownVar_def K k dT

/-- Applying the single-slice critical value `d_q` (`mixedModelKnownVarTwoSided q d_q = P₀`,
e.g. `P₀ = 0.95`) unchanged across `a` independent groups yields simultaneous coverage `P₀ ^ a`
(`sec:mm-twoway`, lines 2358–2361). -/
theorem nWayDunnettKnownVarTwoSided_coverage_of_single_root {a q : ℕ} {d_q P₀ : ℝ}
    (h : mixedModelKnownVarTwoSided q d_q = P₀) :
    nWayDunnettKnownVarTwoSided a q d_q = P₀ ^ a := by
  rw [nWayDunnettKnownVarTwoSided_eq_pow, h]

end BlockIntegralReductions

/-! ### 4. Block-Diagonal vs. Equicorrelated and Shared-Scale Bounds (`sec:mm-twoway`) -/

section BlockInequalities

private lemma integral_pow_ge_pow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) {M : ℝ} (hf_le : ∀ x, f x ≤ M) (K : ℕ) :
    (∫ x, f x ∂μ) ^ K ≤ ∫ x, (f x) ^ K ∂μ :=
  (convexOn_pow K).map_integral_le (continuous_pow K).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hf_nn)
    (Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le x))
    (Integrable.of_bound (hf_meas.pow_const K).aestronglyMeasurable (M ^ K)
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp]; rw [Real.norm_of_nonneg (pow_nonneg (hf_nn x) K)]
        exact pow_le_pow_left₀ (hf_nn x) (hf_le x) K))

private lemma stdNormalCDF_sub_bounds {a b : ℝ} (hab : b ≤ a) :
    0 ≤ stdNormalCDF a - stdNormalCDF b ∧ stdNormalCDF a - stdNormalCDF b ≤ 1 :=
  ⟨by linarith [monotone_stdNormalCDF hab],
   by linarith [stdNormalCDF_le_one a, stdNormalCDF_nonneg b]⟩

private lemma measurable_integral_stdNormalPDF_mul_cdfSubPow (c₁ c₂ : ℝ) (m : ℕ) :
    Measurable fun d : ℝ ↦
      ∫ v : ℝ, (stdNormalCDF (v + c₁ * d) - stdNormalCDF (v - c₂ * d)) ^ m * stdNormalPDF v :=
  StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (Measurable.stronglyMeasurable ((((measurable_stdNormalCDF.comp (by
      change Measurable (fun p : ℝ × ℝ ↦ p.2 + c₁ * p.1); fun_prop)).sub
      (measurable_stdNormalCDF.comp (by
        change Measurable (fun p : ℝ × ℝ ↦ p.2 - c₂ * p.1); fun_prop))).pow_const m).mul
      (measurable_stdNormalPDF.comp measurable_snd))))

private lemma integral_stdNormalPDF_mul_cdfSubPow_bounds
    {c₁ c₂ d : ℝ} (hc : 0 ≤ (c₁ + c₂) * d) (m : ℕ) :
    0 ≤ (∫ v : ℝ,
        (stdNormalCDF (v + c₁ * d) - stdNormalCDF (v - c₂ * d)) ^ m * stdNormalPDF v) ∧
      (∫ v : ℝ,
        (stdNormalCDF (v + c₁ * d) - stdNormalCDF (v - c₂ * d)) ^ m * stdNormalPDF v) ≤ 1 := by
  have hb := fun v ↦ stdNormalCDF_sub_bounds (a := v + c₁ * d) (b := v - c₂ * d) (by linarith)
  refine ⟨integral_nonneg fun v ↦ mul_nonneg (pow_nonneg (hb v).1 m) (stdNormalPDF_nonneg v), ?_⟩
  rw [← integral_stdNormalPDF_eq_one]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun v ↦ mul_nonneg (pow_nonneg (hb v).1 m) (stdNormalPDF_nonneg v))
    integrable_stdNormalPDF (Filter.Eventually.of_forall fun v ↦ ?_)
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (hb v).1 (hb v).2) (stdNormalPDF_nonneg v)

/-- **Section 3.2 (`sec:mm-twoway`, lines 2363–2371, known variance)**:
By Jensen's inequality (`x ↦ x ^ K` on `[0, ∞)` under the standard normal measure `φ(v) dv`),
the known-variance block-diagonal coverage across `K` independent groups of size `q` is at most
that of a single equicorrelated family of size `K * q`. -/
theorem nWayDunnettKnownVarTwoSided_le_mixedModelKnownVarTwoSided
    {K q : ℕ} (_hK : 1 ≤ K) {d'' : ℝ} (hd'' : 0 ≤ d'') :
    nWayDunnettKnownVarTwoSided K q d'' ≤ mixedModelKnownVarTwoSided (K * q) d'' := by
  rw [nWayDunnettKnownVarTwoSided_def, mixedModelKnownVarTwoSided_def,
    mixedModelKnownVarTwoSided_def]
  let g : ℝ → ℝ := fun v ↦ (stdNormalCDF (v + d'' * √2) - stdNormalCDF (v - d'' * √2)) ^ q
  have hpow : ∀ v, (stdNormalCDF (v + d'' * √2) - stdNormalCDF (v - d'' * √2)) ^ (K * q) =
      (g v) ^ K := fun v ↦ by dsimp only [g]; rw [← pow_mul, mul_comm q K]
  simp_rw [hpow, integral_mul_stdNormalPDF_eq]
  have hb := fun v ↦ stdNormalCDF_sub_bounds (a := v + d'' * √2) (b := v - d'' * √2)
    (by nlinarith [Real.sqrt_nonneg 2])
  exact integral_pow_ge_pow_integral
    (((measurable_stdNormalCDF.comp (by fun_prop)).sub
      (measurable_stdNormalCDF.comp (by fun_prop))).pow_const q)
    (fun v ↦ pow_nonneg (hb v).1 q) (fun v ↦ pow_le_one₀ (hb v).1 (hb v).2) K

private lemma mixedModelKnownVarTwoSided_meas_and_bounds (q : ℕ) :
    Measurable (mixedModelKnownVarTwoSided q) ∧
      ∀ {d : ℝ}, 0 ≤ d →
        0 ≤ mixedModelKnownVarTwoSided q d ∧ mixedModelKnownVarTwoSided q d ≤ 1 :=
  ⟨by rw [funext (mixedModelKnownVarTwoSided_def q)]
      simpa [mul_comm (√2)] using measurable_integral_stdNormalPDF_mul_cdfSubPow (√2) (√2) q,
   fun {d} hd ↦ by
      rw [mixedModelKnownVarTwoSided_def]
      simpa [mul_comm (√2)] using
        integral_stdNormalPDF_mul_cdfSubPow_bounds (c₁ := √2) (c₂ := √2) (by positivity) q⟩

private lemma integrableOn_pow_mixedModelKnownVarTwoSided_mul_chiSq
    {K q : ℕ} {ν d'' : ℝ} (hν : 0 ≤ ν) (hd'' : 0 ≤ d'') :
    IntegrableOn (fun w ↦ (mixedModelKnownVarTwoSided q (d'' * w)) ^ K * chiSqScalePDF ν w)
      (Ioi (0 : ℝ)) := by
  obtain ⟨hmeas, hb⟩ := mixedModelKnownVarTwoSided_meas_and_bounds q
  refine (integrableOn_chiSqScalePDF_Ioi hν).bdd_mul (c := 1)
    ((hmeas.comp (measurable_const_mul d'')).pow_const K).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_)
  have hbw := hb (mul_nonneg hd'' hw.le)
  rw [Real.norm_of_nonneg (pow_nonneg hbw.1 K)]; exact pow_le_one₀ hbw.1 hbw.2

/-- **Section 3.2 (`sec:mm-twoway`, lines 2363–2371, estimated scale `ν`)**:
Integrating the known-variance Jensen bound against `chiSqScalePDF ν` shows that the `N`-way
two-sided Dunnett block integral across `K` independent slices of size `q` is at most the
single-family equicorrelated integral `mixedModelTwoSided (K * q) ν d''`. -/
theorem nWayDunnettBlockIntegral_le_mixedModelTwoSided
    {K q : ℕ} (hK : 1 ≤ K) {ν d'' : ℝ} (hν : 0 ≤ ν) (hd'' : 0 ≤ d'') :
    (∫ w in Ioi (0 : ℝ), nWayDunnettKnownVarTwoSided K q (d'' * w) * chiSqScalePDF ν w) ≤
      ∫ w in Ioi (0 : ℝ), mixedModelKnownVarTwoSided (K * q) (d'' * w) * chiSqScalePDF ν w :=
  setIntegral_mono_on
    ((integrableOn_pow_mixedModelKnownVarTwoSided_mul_chiSq (K := K) hν hd'').congr_fun
      (fun w _ ↦ by rw [nWayDunnettKnownVarTwoSided_def]) measurableSet_Ioi)
    (by simpa using
      (integrableOn_pow_mixedModelKnownVarTwoSided_mul_chiSq (K := 1) (q := K * q) hν hd''))
    measurableSet_Ioi fun w hw ↦ mul_le_mul_of_nonneg_right
      (nWayDunnettKnownVarTwoSided_le_mixedModelKnownVarTwoSided hK (mul_nonneg hd'' hw.le))
      (chiSqScalePDF_nonneg hν w)

/-- At the critical value `d_{aq}` of a single equicorrelated family of size `a * q`
(`mixedModelKnownVarTwoSided (a * q) d_{aq} = P₀`, e.g. `P₀ = 0.95`), the block-diagonal coverage
across `a` independent groups is at most `P₀` (`sec:mm-twoway`, lines 2363–2367). -/
theorem nWayDunnettKnownVarTwoSided_le_of_equicorr_root
    {a q : ℕ} (ha : 1 ≤ a) {d_aq P₀ : ℝ} (hd : 0 ≤ d_aq)
    (h_eq : mixedModelKnownVarTwoSided (a * q) d_aq = P₀) :
    nWayDunnettKnownVarTwoSided a q d_aq ≤ P₀ :=
  (nWayDunnettKnownVarTwoSided_le_mixedModelKnownVarTwoSided ha hd).trans_eq h_eq

/-- Strict monotonicity of the known-variance single-slice two-sided Dunnett integral on
`[0, ∞)` for `1 ≤ q`. -/
theorem strictMonoOn_mixedModelKnownVarTwoSided {q : ℕ} (hq : 1 ≤ q) :
    StrictMonoOn (mixedModelKnownVarTwoSided q) (Ici (0 : ℝ)) := by
  intro d₁ hd₁ d₂ hd₂ hd
  have : Continuous stdNormalCDF :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCDF x).continuousAt
  have : Continuous stdNormalPDF := by rw [funext stdNormalPDF_apply]; fun_prop
  rw [mixedModelKnownVarTwoSided_def, mixedModelKnownVarTwoSided_def]
  let f : ℝ → ℝ → ℝ := fun d v ↦
    (stdNormalCDF (v + d * √2) - stdNormalCDF (v - d * √2)) ^ q * stdNormalPDF v
  have hb0 := fun d (hd0 : 0 ≤ d) v ↦ stdNormalCDF_sub_bounds (a := v + d * √2) (b := v - d * √2)
    (by nlinarith [Real.sqrt_nonneg 2])
  have hint : ∀ d, 0 ≤ d → Integrable (f d) := fun d hd0 ↦
    integrable_stdNormalPDF.bdd_mul (c := 1)
      (((measurable_stdNormalCDF.comp (by fun_prop)).sub
        (measurable_stdNormalCDF.comp (by fun_prop))).pow_const q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hb0 d hd0 v).1 q)]
        exact pow_le_one₀ (hb0 d hd0 v).1 (hb0 d hd0 v).2)
  have hpos2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hle : ∀ v, f d₁ v ≤ f d₂ v := fun v ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hb0 d₁ hd₁ v).1 (by
      linarith [monotone_stdNormalCDF (by nlinarith : v + d₁ * √2 ≤ v + d₂ * √2),
        monotone_stdNormalCDF (by nlinarith : v - d₂ * √2 ≤ v - d₁ * √2)]) q)
    (stdNormalPDF_nonneg v)
  have hlt0 : f d₁ 0 < f d₂ 0 := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (by
      linarith [strictMono_stdNormalCDF (by nlinarith : 0 + d₁ * √2 < 0 + d₂ * √2),
        strictMono_stdNormalCDF (by nlinarith : 0 - d₂ * √2 < 0 - d₁ * √2)])
      (hb0 d₁ hd₁ 0).1 (by omega)) (stdNormalPDF_pos 0)
  have hpos_int : 0 < ∫ v : ℝ, (f d₂ v - f d₁ v) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun v ↦ sub_nonneg.mpr (hle v))
      ((hint d₂ hd₂).sub (hint d₁ hd₁))]
    exact IsOpen.measure_pos volume (isOpen_ne.preimage (by dsimp only [f]; fun_prop))
      ⟨0, by simp only [Function.mem_support, ne_eq]; linarith⟩
  rw [integral_sub (hint d₂ hd₂) (hint d₁ hd₁)] at hpos_int; linarith

/-- Ordering of critical values `d_{aq} ≤ d''` when `d''` solves the known-variance block-diagonal
equation `nWayDunnettKnownVarTwoSided a q d'' = mixedModelKnownVarTwoSided (a * q) d_{aq}`
(`sec:mm-twoway`, lines 2364–2366). -/
theorem equicorr_root_le_block_root {a q : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q)
    {d_aq d'' : ℝ} (hd_aq : 0 ≤ d_aq) (hd'' : 0 ≤ d'')
    (h_root : nWayDunnettKnownVarTwoSided a q d'' = mixedModelKnownVarTwoSided (a * q) d_aq) :
    d_aq ≤ d'' := by
  by_contra hlt; push Not at hlt
  have hmono : nWayDunnettKnownVarTwoSided a q d'' < nWayDunnettKnownVarTwoSided a q d_aq := by
    rw [nWayDunnettKnownVarTwoSided_def, nWayDunnettKnownVarTwoSided_def]
    exact pow_lt_pow_left₀ (strictMonoOn_mixedModelKnownVarTwoSided hq hd'' hd_aq hlt)
      ((mixedModelKnownVarTwoSided_meas_and_bounds q).2 hd'').1 (by omega)
  linarith [nWayDunnettKnownVarTwoSided_le_mixedModelKnownVarTwoSided (q := q) ha hd_aq]

private lemma setIntegral_Ioi_pow_mul_chiSqScalePDF_ge
    {ν : ℝ} (hν : 0 ≤ ν) (h_norm : ∫ w in Ioi (0 : ℝ), chiSqScalePDF ν w = 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ w ∈ Ioi (0 : ℝ), 0 ≤ g w) {M : ℝ} (hg_le : ∀ w ∈ Ioi (0 : ℝ), g w ≤ M)
    (K : ℕ) :
    (∫ w in Ioi (0 : ℝ), g w * chiSqScalePDF ν w) ^ K ≤
      ∫ w in Ioi (0 : ℝ), (g w) ^ K * chiSqScalePDF ν w := by
  let μw : Measure ℝ :=
    volume.withDensity fun w ↦ ENNReal.ofReal (Set.indicator (Ioi (0 : ℝ)) (chiSqScalePDF ν) w)
  have hind_nn : 0 ≤ᵐ[volume] Set.indicator (Ioi (0 : ℝ)) (chiSqScalePDF ν) :=
    Filter.Eventually.of_forall fun w ↦ Set.indicator_nonneg (fun w _ ↦ chiSqScalePDF_nonneg hν w) w
  have : IsProbabilityMeasure μw := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_chiSqScalePDF_Ioi hν).integrable_indicator measurableSet_Ioi) hind_nn,
      integral_indicator measurableSet_Ioi, h_norm, ENNReal.ofReal_one]⟩
  have heq : ∀ n : ℕ, ∫ w, (if 0 < w then g w else 0) ^ n ∂μw =
      ∫ w in Ioi (0 : ℝ), (g w) ^ n * chiSqScalePDF ν w := fun n ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal
      ((measurable_chiSqScalePDF ν).indicator measurableSet_Ioi).aemeasurable hind_nn,
      ← integral_indicator measurableSet_Ioi]
    congr 1 with w; by_cases hw : 0 < w <;> simp [hw, smul_eq_mul, mul_comm]
  have h1 := heq 1; simp only [pow_one] at h1; rw [← h1, ← heq K]
  exact integral_pow_ge_pow_integral (M := max M 0)
    (Measurable.ite measurableSet_Ioi hg_meas measurable_const)
    (fun w ↦ by by_cases hw : 0 < w <;> simp [hw, hg_nn])
    (fun w ↦ by by_cases hw : 0 < w <;> simp [hw, le_max_of_le_left, hg_le]) K

/-- **Section 3.2 (`sec:mm-twoway`, line 2448, Dunnett shared-scale lower bound)**:
Because the `K` slices share a single studentizing scale `w` (`f_ν(w) dw` integrating to `1`),
Jensen's inequality (`x ↦ x ^ K`) implies that the simultaneous block coverage is at least the
`K`-th power of the single-slice coverage (`(mixedModelTwoSided q ν d'') ^ K ≤
nWayDunnettBlockIntegral K q ν d''`). -/
theorem pow_mixedModelTwoSided_le_nWayDunnettBlockIntegral
    {K q : ℕ} (_hK : 1 ≤ K) {ν d'' : ℝ} (hν : 0 ≤ ν) (hd'' : 0 ≤ d'')
    (h_norm : ∫ w in Ioi (0 : ℝ), chiSqScalePDF ν w = 1) :
    (∫ w in Ioi (0 : ℝ), mixedModelKnownVarTwoSided q (d'' * w) * chiSqScalePDF ν w) ^ K ≤
      ∫ w in Ioi (0 : ℝ), (mixedModelKnownVarTwoSided q (d'' * w)) ^ K * chiSqScalePDF ν w := by
  obtain ⟨hmeas, hb⟩ := mixedModelKnownVarTwoSided_meas_and_bounds q
  exact setIntegral_Ioi_pow_mul_chiSqScalePDF_ge hν h_norm
    (hmeas.comp (measurable_const_mul d''))
    (fun _ hw ↦ (hb (mul_nonneg hd'' hw.le)).1)
    (fun _ hw ↦ (hb (mul_nonneg hd'' hw.le)).2) K

/-- **Section 3.2 (`sec:mm-twoway`, line 2448, Tukey shared-scale lower bound)**:
Because the `K` slices share a single studentizing scale `w` (`f_ν(w) dw` integrating to `1`),
Jensen's inequality (`x ↦ x ^ K`) implies that the simultaneous Tukey block coverage is at least
the `K`-th power of the single-slice studentized-range coverage
(`(tukeyStudentizedRangeIntegral k ν (dT * √2)) ^ K ≤ nWayTukeyBlockIntegral K k ν dT`). -/
theorem pow_tukeyStudentizedRangeIntegral_le_nWayTukeyBlockIntegral
    {K k : ℕ} (_hK : 1 ≤ K) {ν dT : ℝ} (hν : 0 ≤ ν) (hdT : 0 ≤ dT)
    (h_norm : ∫ w in Ioi (0 : ℝ), chiSqScalePDF ν w = 1) :
    (∫ w in Ioi (0 : ℝ),
      ((k : ℝ) * ∫ x : ℝ,
        stdNormalPDF x * (stdNormalCDF (x + (dT * √2) * w) - stdNormalCDF x) ^ (k - 1)) *
        chiSqScalePDF ν w) ^ K ≤
      ∫ w in Ioi (0 : ℝ),
        ((k : ℝ) * ∫ x : ℝ,
          stdNormalPDF x * (stdNormalCDF (x + dT * w * √2) - stdNormalCDF x) ^ (k - 1)) ^ K *
          chiSqScalePDF ν w := by
  let g : ℝ → ℝ := fun w ↦
    (k : ℝ) * ∫ x : ℝ, (stdNormalCDF (x + dT * w * √2) - stdNormalCDF x) ^ (k - 1) * stdNormalPDF x
  have hg_eq : ∀ w, ((k : ℝ) * ∫ x : ℝ,
      stdNormalPDF x * (stdNormalCDF (x + dT * w * √2) - stdNormalCDF x) ^ (k - 1)) = g w :=
    fun w ↦ by dsimp only [g]; congr 2; ext x; ring
  simp_rw [show (∫ w in Ioi (0 : ℝ), ((k : ℝ) * ∫ x : ℝ,
        stdNormalPDF x * (stdNormalCDF (x + (dT * √2) * w) - stdNormalCDF x) ^ (k - 1)) *
        chiSqScalePDF ν w) = ∫ w in Ioi (0 : ℝ), g w * chiSqScalePDF ν w from
      setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        rw [← hg_eq w]; congr 3; ext x; congr 2; ring, hg_eq]
  have hb : ∀ w ∈ Ioi (0 : ℝ), 0 ≤ g w ∧ g w ≤ (k : ℝ) := fun w hw ↦ by
    have h := integral_stdNormalPDF_mul_cdfSubPow_bounds (c₁ := 1) (c₂ := 0) (d := dT * w * √2)
      (by have := hw.le; positivity) (k - 1)
    simp only [one_mul, zero_mul, sub_zero] at h
    exact ⟨mul_nonneg (Nat.cast_nonneg k) h.1,
      by simpa [g] using mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg k)⟩
  exact setIntegral_Ioi_pow_mul_chiSqScalePDF_ge hν h_norm
    (by have hm := (measurable_integral_stdNormalPDF_mul_cdfSubPow 1 0 (k - 1)).comp
          (f := fun w : ℝ ↦ dT * w * √2) (by fun_prop)
        simp only [one_mul, zero_mul, sub_zero] at hm; exact hm.const_mul (k : ℝ))
    (fun w hw ↦ (hb w hw).1) (fun w hw ↦ (hb w hw).2) K

end BlockInequalities

end

end Papers.arxiv_2610_26115
