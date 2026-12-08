module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.LinearizedDuhamel
public import Papers.arxiv_2606_01358.LinearizedOperator
public import Papers.arxiv_2606_01358.LocalWellPosedness
public import Papers.arxiv_2606_01358.PerturbationNonlinearity
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2606_01358.LinearizedOperatorL2
import Papers.arxiv_2606_01358.LinearizedSemigroup
import Papers.arxiv_2606_01358.WeightedKernelOperators

/-!
# Nonlinear Perturbation Duhamel Formula and Orthogonality Conservation

Formalizes the perturbation Duhamel representation (`\eqref{Duhamel}`, lines 3236–3250) and
conservation of orthogonality to $\ker L$ in Section 8.5 (`arXiv:2606.01358v1`) under standard
Lean axioms:

* `isHomogeneousFputSolutionOn_perturbation_duhamel`: expresses $g(t) =
  \mathfrak{f}_{\beta,\gamma}^{-1} f(t) - 1$ as $S_t g_0 + \int_0^t S_{t-s} N(s)\,\mathrm{d}s$
  with $N(s) = \mathcal{Q}(g(s)) + \mathcal{C}(g(s)) \in \omega^{1/2} L^\infty(\mathbb{T}) \cap
  (\ker L)^\perp$.
* `isHomogeneousFputSolutionOn_perturbation_mem_orthogonal`: conservation of $g(t) \perp \ker L$.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann NormedSpace
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosNonlinDuhamel : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoNonlinDuhamel : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma memWeightedLinfty_one_nd : MemWeightedLinfty 0 (fun _ : T ↦ (1 : ℝ)) := by
  simpa only [Real.rpow_zero] using (memWeightedLinfty_fputDispersion_rpow 0).1

private lemma memWeightedLinfty_continuous_mul_nd {α : ℝ} {φ g : T → ℝ} (hφ : Continuous φ)
    {M : ℝ} (hM : 0 ≤ M) (hφM : ∀ ξ, |φ ξ| ≤ M) (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ φ ξ * g ξ) ∧
      weightedLinftyNorm α (fun ξ ↦ φ ξ * g ξ) ≤ M * weightedLinftyNorm α g := by
  refine weightedLinftyNorm_le_of_ae_bound
    (hφ.measurable.aestronglyMeasurable.mul ((memWeightedLinfty_iff _ _).mp hg).1)
    (mul_nonneg hM (weightedLinftyNorm_nonneg α g)) ?_
  filter_upwards [ae_abs_le_weightedLinftyNorm_mul_rpow hg] with ξ hξ
  rw [abs_mul]; exact (mul_le_mul (hφM ξ) hξ (abs_nonneg _) hM).trans_eq (by ring)

private lemma memWeightedLinfty_inv_rayleighJeans_mul_bound_nd {α β γ c : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hc : 0 < c)
    (hlo : ∀ ξ, c ≤ rayleighJeans fputDispersion β γ ξ) {g : T → ℝ} (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * g ξ) ∧
      weightedLinftyNorm α (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * g ξ) ≤
        c⁻¹ * weightedLinftyNorm α g :=
  memWeightedLinfty_continuous_mul_nd (φ := fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹)
    ((rayleighJeans_fput_continuous hpos).inv₀ fun ξ ↦ (rayleighJeans_fput_pos hpos ξ).ne')
    (inv_nonneg.2 hc.le) (fun ξ ↦ by
      rw [abs_of_pos (inv_pos.2 (rayleighJeans_fput_pos hpos ξ))]; exact inv_anti₀ hc (hlo ξ)) hg

private lemma memWeightedLinfty_inv_rayleighJeans_mul_nd {α β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : T → ℝ} (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * g ξ) :=
  let ⟨_, _, hc, _, hbd⟩ := exists_bounds_rayleighJeans_fput hpos
  (memWeightedLinfty_inv_rayleighJeans_mul_bound_nd hpos hc (fun ξ ↦ (hbd ξ).1) hg).1

private lemma fputLinearizedSemigroupLinf_add (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (s t : ℝ) :
    fputLinearizedSemigroupLinf β γ hpos (s + t) =
      fputLinearizedSemigroupLinf β γ hpos s * fputLinearizedSemigroupLinf β γ hpos t := by
  let _ : NormedAlgebra ℚ (Lp ℝ ⊤ μB →L[ℝ] Lp ℝ ⊤ μB) := .restrictScalars ℚ ℝ _
  set L := fputLinearizedOpLinf β γ hpos
  rw [fputLinearizedSemigroupLinf_def, fputLinearizedSemigroupLinf_def,
    fputLinearizedSemigroupLinf_def, add_smul s t L]
  exact NormedSpace.exp_add_of_commute (by
    change (s • L) * (t • L) = (t • L) * (s • L); ext x; simp [smul_smul, mul_comm])

private lemma continuous_fputLinearizedSemigroupLinf (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Continuous (fputLinearizedSemigroupLinf β γ hpos) :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    rw [show fputLinearizedSemigroupLinf β γ hpos =
      fun r ↦ NormedSpace.exp (r • fputLinearizedOpLinf β γ hpos) from
        funext (fputLinearizedSemigroupLinf_def β γ hpos)]
    exact (hasDerivAt_exp_smul_const' (fputLinearizedOpLinf β γ hpos) t).continuousAt

private lemma memLp_invRayleighJeans_weight {α β γ : ℝ} (hα : -(1 / 2 : ℝ) < α)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    MemLp (fun ξ : T ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * fputDispersion ξ ^ α) 2 μB := by
  obtain ⟨c, _, hc, _, hbd⟩ := exists_bounds_rayleighJeans_fput hpos
  have h2 := memLp_fputDispersion_rpow (r := α) (p := 2) (by norm_num) (by norm_num)
    (by simp; linarith)
  exact (h2.const_mul c⁻¹).mono' (((rayleighJeans_fput_continuous hpos).inv₀ fun ξ ↦
    (rayleighJeans_fput_pos hpos ξ).ne').measurable.mul
    (measurable_fputDispersion.pow_const α)).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (rayleighJeans_fput_pos hpos ξ)),
        abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) α)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hbd ξ).1)
        (Real.rpow_nonneg (fputDispersion_nonneg ξ) α))

private lemma memLp_invRayleighJeans_weighted_mul {α β γ : ℝ} (hα : -(1 / 2 : ℝ) < α)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (u : Lp ℝ ⊤ μB) :
    MemLp (fun ξ : T ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * fputDispersion ξ ^ α *
      (u : T → ℝ) ξ) 2 μB := by
  have hm := memLp_invRayleighJeans_weight hα hpos
  refine (hm.const_mul ‖u‖).mono' (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_abs_le_norm_lpTop u] with ξ hξ
  have hnn : 0 ≤ (rayleighJeans fputDispersion β γ ξ)⁻¹ * fputDispersion ξ ^ α :=
    mul_nonneg (inv_nonneg.2 (rayleighJeans_fput_pos hpos ξ).le)
      (Real.rpow_nonneg (fputDispersion_nonneg ξ) α)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left hξ hnn

private def invRayleighJeansWeightedToL2 {α β γ : ℝ} (hα : -(1 / 2 : ℝ) < α)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) : Lp ℝ ⊤ μB →L[ℝ] Lp ℝ 2 μB :=
  let m : T → ℝ := fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * fputDispersion ξ ^ α
  let mem := memLp_invRayleighJeans_weighted_mul hα hpos
  let hm := memLp_invRayleighJeans_weight hα hpos
  LinearMap.mkContinuous
    { toFun := fun u ↦ (mem u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (mem (u + v)),
          Lp.coeFn_add ((mem u).toLp _) ((mem v).toLp _), MemLp.coeFn_toLp (mem u),
          MemLp.coeFn_toLp (mem v), Lp.coeFn_add u v] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢; rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun r u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (mem (r • u)), Lp.coeFn_smul r ((mem u).toLp _),
          MemLp.coeFn_toLp (mem u), Lp.coeFn_smul r u] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    (eLpNorm m 2 μB).toReal fun u ↦ by
      change ‖(mem u).toLp _‖ ≤ _; rw [Lp.norm_toLp]
      have hle : eLpNorm (fun ξ : T ↦ m ξ * (u : T → ℝ) ξ) 2 μB ≤
          ENNReal.ofReal ‖u‖ * eLpNorm m 2 μB :=
        (eLpNorm_mono_ae (mem u).aestronglyMeasurable
          ((ae_abs_le_norm_lpTop u).mono fun ξ hξ ↦ by
            change ‖m ξ * (u : T → ℝ) ξ‖ ≤ ‖‖u‖ * m ξ‖
            have hma : |m ξ * (u : T → ℝ) ξ| = |m ξ| * |(u : T → ℝ) ξ| := abs_mul (m ξ) _
            have hmb : |‖u‖ * m ξ| = ‖u‖ * |m ξ| := by
              rw [abs_mul, abs_of_nonneg (norm_nonneg u)]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, hma, hmb]
            exact (mul_le_mul_of_nonneg_left hξ (abs_nonneg _)).trans_eq (mul_comm _ _)) :
          eLpNorm _ 2 μB ≤ eLpNorm (‖u‖ • m) 2 μB).trans_eq
          (by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg u)])
      exact (ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_lt_top.ne) hle).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg u), mul_comm])

private lemma invRayleighJeansWeightedToL2_weightedLpLift {α β γ : ℝ} (hα : -(1 / 2 : ℝ) < α)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {h : T → ℝ} (hh : MemWeightedLinfty α h) :
    (invRayleighJeansWeightedToL2 hα hpos (weightedLpLift α h) : T → ℝ) =ᵐ[μB]
      fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * h ξ := by
  filter_upwards [MemLp.coeFn_toLp (memLp_invRayleighJeans_weighted_mul hα hpos
      (weightedLpLift α h)), coeFn_weightedLpLift hh, ae_fputDispersion_pos] with ξ h1 h2 hω
  change (((memLp_invRayleighJeans_weighted_mul hα hpos (weightedLpLift α h)).toLp _ :
      Lp ℝ 2 μB) : T → ℝ) ξ = _
  rw [h1, h2, mul_assoc, ← mul_assoc (fputDispersion ξ ^ α), ← Real.rpow_add hω, add_neg_cancel,
    Real.rpow_zero, one_mul]

/-- **Nonlinear perturbation Duhamel formula** (Section 8.5, equations (8.29)–(8.30)):
for any homogeneous FPUT solution $f \in \mathcal{C}([0, T], \omega^\alpha L^\infty(\mathbb{T}))$
with $-1/6 \le \alpha \le 0$ and initial data $\mathfrak{f}_{\beta,\gamma}(1 + g_0)$
($g_0 \in L^\infty(\mathbb{T})$), the perturbation
$g(t) = \mathfrak{f}_{\beta,\gamma}^{-1} f(t) - 1$ belongs to
$\mathcal{C}([0, T], L^\infty(\mathbb{T}))$, the nonlinearity
$N(s) = \mathcal{Q}_{\mathrm{exact}}(g(s)) + \mathcal{C}_{\mathrm{exact}}(g(s))$ belongs to
$\mathcal{C}([0, T], L^\infty(\mathbb{T})) \cap \omega^{1/2} L^\infty(\mathbb{T})$ with
$N(s) \perp \ker L$, and $g$ satisfies Duhamel's formula
$g(t) = S_t g_0 + \int_0^t S_{t-s} N(s)\,\mathrm{d}s$ in $L^\infty(\mathbb{T})$. -/
theorem isHomogeneousFputSolutionOn_perturbation_duhamel {α β γ T₀ : ℝ}
    (hα₁ : -(1 / 6 : ℝ) ≤ α) (hα₂ : α ≤ 0) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (hT : 0 ≤ T₀) {g₀ : AddCircle (2 * Real.pi) → ℝ} (hg₀ : MemWeightedLinfty 0 g₀)
    {f : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hsol : IsHomogeneousFputSolutionOn α
      (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T₀) :
    let g : ℝ → AddCircle (2 * Real.pi) → ℝ :=
      fun t ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1
    let N : ℝ → AddCircle (2 * Real.pi) → ℝ :=
      fun t ↦ fputPerturbQuad β γ (g t) + fputPerturbCubic β γ (g t)
    (∀ t ∈ Icc 0 T₀, MemWeightedLinfty 0 (g t)) ∧
      ContinuousOn (fun t ↦ weightedLpLift 0 (g t)) (Icc 0 T₀) ∧
      (∀ s ∈ Icc 0 T₀, MemWeightedLinfty (1 / 2 : ℝ) (N s)) ∧
      ContinuousOn (fun s ↦ weightedLpLift 0 (N s)) (Icc 0 T₀) ∧
      (∀ s ∈ Icc 0 T₀,
        lpTopToTwo (weightedLpLift 0 (N s)) ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ) ∧
      (∀ t ∈ Icc 0 T₀, weightedLpLift 0 (g t) =
        fputLinearizedSemigroupLinf β γ hpos t (weightedLpLift 0 g₀) +
          ∫ s in (0 : ℝ)..t, fputLinearizedSemigroupLinf β γ hpos (t - s)
            (weightedLpLift 0 (N s))) := by
  rw [isHomogeneousFputSolutionOn_iff] at hsol
  rcases hsol with ⟨hf_mem, hf_cont, hf0, _, hf_deriv⟩
  set fRJ := rayleighJeans fputDispersion β γ; set SL := fputLinearizedSemigroupLinf β γ hpos
  set S2 := fputLinearizedSemigroupLp β γ hpos; set L2 := fputLinearizedOpLp β γ hpos
  set g : ℝ → T → ℝ := fun t ξ ↦ (fRJ ξ)⁻¹ * f t ξ - 1
  set N : ℝ → T → ℝ := fun t ↦ fputPerturbQuad β γ (g t) + fputPerturbCubic β γ (g t)
  have hg_mem_α : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty α (g t) := fun t ht ↦
    (memWeightedLinfty_inv_rayleighJeans_mul_nd hpos (hf_mem t ht)).sub
      (memWeightedLinfty_one_nd.mono hα₂)
  have hg_mem_16 : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty (-(1 / 6 : ℝ)) (g t) :=
    fun t ht ↦ (hg_mem_α t ht).mono hα₁
  have hg_mem_12 : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty (-(1 / 2 : ℝ)) (g t) :=
    fun t ht ↦ (hg_mem_16 t ht).mono (by norm_num)
  obtain ⟨_, _, hQbd⟩ := exists_fputPerturbQuad_weighted_bound hpos
  obtain ⟨_, _, hCbd⟩ := exists_fputPerturbCubic_weighted_bound hpos
  obtain ⟨LQ, hLQ, hQlip⟩ := exists_fputPerturbQuad_lipschitz_weighted hpos
  obtain ⟨LC, hLC, hClip⟩ := exists_fputPerturbCubic_lipschitz_weighted hpos
  have hN_mem : ∀ s ∈ Icc 0 T₀, MemWeightedLinfty (1 / 2 : ℝ) (N s) :=
    fun s hs ↦ (hQbd (g s) (hg_mem_12 s hs)).1.add (hCbd (g s) (hg_mem_16 s hs)).1
  have hN_mem0 : ∀ s ∈ Icc 0 T₀, MemWeightedLinfty 0 (N s) :=
    fun s hs ↦ (hN_mem s hs).mono (by norm_num)
  have hN_orth : ∀ s ∈ Icc 0 T₀,
      lpTopToTwo (weightedLpLift 0 (N s)) ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ :=
    fun s hs ↦ (perturbNonlinear_mem_orthogonal_rayleighJeansSpanL2 hpos (hg_mem_12 s hs)).2.2
  have hN_cont : ContinuousOn (fun s ↦ weightedLpLift 0 (N s)) (Icc 0 T₀) := by
    obtain ⟨c, _, hc, _, hbd⟩ := exists_bounds_rayleighJeans_fput hpos
    obtain ⟨M0, hM0⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T₀)).exists_bound_of_continuousOn hf_cont
    set Rf : ℝ := max M0 0; set Rg : ℝ := c⁻¹ * Rf + 1
    set n16 := weightedLinftyNorm (-(1 / 6 : ℝ)); set n12 := weightedLinftyNorm (-(1 / 2 : ℝ))
    have hRg : ∀ s ∈ Icc 0 T₀, n16 (g s) ≤ Rg ∧ n12 (g s) ≤ Rg := fun s hs ↦ by
      have hRf : weightedLinftyNorm α (f s) ≤ Rf :=
        norm_weightedLpLift (hf_mem s hs) ▸ (hM0 s hs).trans (le_max_left _ _)
      have h1le : weightedLinftyNorm α (-fun _ : T ↦ (1 : ℝ)) ≤ 1 :=
        (weightedLinftyNorm_mono_exponent hα₂ memWeightedLinfty_one_nd.neg).trans
          (weightedLinftyNorm_le_of_ae_bound (f := -fun _ : T ↦ (1 : ℝ)) (α := 0)
            aestronglyMeasurable_const zero_le_one (Eventually.of_forall fun _ ↦ by
              simp only [Pi.neg_apply, Real.rpow_zero, mul_one, abs_neg, abs_one,
                le_refl])).2
      have hgα : weightedLinftyNorm α (g s) ≤ Rg := by
        rw [show g s = (fun ξ ↦ (fRJ ξ)⁻¹ * f s ξ) + (-fun _ : T ↦ (1 : ℝ)) from
          funext fun _ ↦ by simp only [g, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]]
        linarith [weightedLinftyNorm_add_le
            (memWeightedLinfty_inv_rayleighJeans_mul_nd hpos (hf_mem s hs))
            (memWeightedLinfty_one_nd.mono hα₂).neg,
          (memWeightedLinfty_inv_rayleighJeans_mul_bound_nd hpos hc (fun ξ ↦ (hbd ξ).1)
            (hf_mem s hs)).2, mul_le_mul_of_nonneg_left hRf (inv_nonneg.2 hc.le)]
      have h16 := (weightedLinftyNorm_mono_exponent hα₁ (hg_mem_α s hs)).trans hgα
      exact ⟨h16, (weightedLinftyNorm_mono_exponent (by norm_num) (hg_mem_16 s hs)).trans h16⟩
    set L : ℝ := (LQ * (2 * Rg) + LC * (3 * Rg ^ 2)) * c⁻¹
    have hL_nn : 0 ≤ L := by positivity
    rw [Metric.continuousOn_iff]; intro t ht ε hε
    obtain ⟨δ, hδ, hfc⟩ := Metric.continuousOn_iff.mp hf_cont t ht (ε / (L + 1)) (by positivity)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    rw [dist_eq_norm] at hst ⊢
    have hfst := by simpa [dist_eq_norm] using hfc s hs (by simpa [dist_eq_norm] using hst)
    have hdiff_g : weightedLinftyNorm α (g s - g t) ≤
        c⁻¹ * ‖weightedLpLift α (f s) - weightedLpLift α (f t)‖ := by
      rw [show g s - g t = fun ξ ↦ (fRJ ξ)⁻¹ * (f s - f t) ξ from
          funext fun _ ↦ by simp only [Pi.sub_apply, g]; ring,
        ← weightedLpLift_sub (hf_mem s hs) (hf_mem t ht),
        norm_weightedLpLift ((hf_mem s hs).sub (hf_mem t ht))]
      exact (memWeightedLinfty_inv_rayleighJeans_mul_bound_nd hpos hc (fun ξ ↦ (hbd ξ).1)
        ((hf_mem s hs).sub (hf_mem t ht))).2
    have hd16 := (weightedLinftyNorm_mono_exponent hα₁
      ((hg_mem_α s hs).sub (hg_mem_α t ht))).trans hdiff_g
    have hd12 := (weightedLinftyNorm_mono_exponent (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 6 : ℝ))
      ((hg_mem_16 s hs).sub (hg_mem_16 t ht))).trans hd16
    have hNsub : N s - N t = (fputPerturbQuad β γ (g s) - fputPerturbQuad β γ (g t)) +
        (fputPerturbCubic β γ (g s) - fputPerturbCubic β γ (g t)) :=
      funext fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply, N]; ring
    have h0 := (weightedLinftyNorm_mono_exponent (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((hN_mem s hs).sub (hN_mem t ht))).trans (hNsub ▸ weightedLinftyNorm_add_le
        ((hQbd (g s) (hg_mem_12 s hs)).1.sub (hQbd (g t) (hg_mem_12 t ht)).1)
        ((hCbd (g s) (hg_mem_16 s hs)).1.sub (hCbd (g t) (hg_mem_16 t ht)).1))
    have hQfac : n12 (g s) + n12 (g t) ≤ 2 * Rg := by linarith [(hRg s hs).2, (hRg t ht).2]
    have hCfac : n16 (g s) ^ 2 + n16 (g s) * n16 (g t) + n16 (g t) ^ 2 ≤ 3 * Rg ^ 2 := by
      nlinarith [(hRg s hs).1, (hRg t ht).1, weightedLinftyNorm_nonneg (-(1 / 6 : ℝ)) (g s),
        weightedLinftyNorm_nonneg (-(1 / 6 : ℝ)) (g t)]
    have hlip : ‖weightedLpLift 0 (N s) - weightedLpLift 0 (N t)‖ ≤
        L * ‖weightedLpLift α (f s) - weightedLpLift α (f t)‖ := by
      rw [← weightedLpLift_sub (hN_mem0 s hs) (hN_mem0 t ht),
        norm_weightedLpLift ((hN_mem0 s hs).sub (hN_mem0 t ht))]
      dsimp only [L]
      linarith [hQlip (g s) (g t) (hg_mem_12 s hs) (hg_mem_12 t ht),
        hClip (g s) (g t) (hg_mem_16 s hs) (hg_mem_16 t ht),
        mul_le_mul (mul_le_mul_of_nonneg_left hQfac hLQ.le) hd12
          (weightedLinftyNorm_nonneg _ _) (by positivity),
        mul_le_mul (mul_le_mul_of_nonneg_left hCfac hLC.le) hd16
          (weightedLinftyNorm_nonneg _ _) (by positivity)]
    calc ‖weightedLpLift 0 (N s) - weightedLpLift 0 (N t)‖
        ≤ L * (ε / (L + 1)) := hlip.trans (mul_le_mul_of_nonneg_left hfst.le hL_nn)
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < L + 1)]; nlinarith
  have hα_half : -(1 / 2 : ℝ) < α := by linarith
  set J := invRayleighJeansWeightedToL2 hα_half hpos
  set oneL2 : Lp ℝ 2 μB := (memLp_const (1 : ℝ)).toLp (fun _ : T ↦ (1 : ℝ))
  set G : ℝ → Lp ℝ 2 μB := fun t ↦ J (weightedLpLift α (f t)) - oneL2
  have hG_coe : ∀ t ∈ Icc 0 T₀, (G t : T → ℝ) =ᵐ[μB] g t := fun t ht ↦ by
    filter_upwards [Lp.coeFn_sub (J (weightedLpLift α (f t))) oneL2,
      invRayleighJeansWeightedToL2_weightedLpLift hα_half hpos (hf_mem t ht),
      MemLp.coeFn_toLp (memLp_const (1 : ℝ) : MemLp (fun _ : T ↦ (1 : ℝ)) 2 μB)]
      with ξ h1 h2 h3
    simp only [Pi.sub_apply] at h1; rw [h1, h2, h3]
  have hG0 : G 0 = lpTopToTwo (weightedLpLift 0 g₀) := by
    rw [Lp.ext_iff]
    filter_upwards [hG_coe 0 ⟨le_rfl, hT⟩, hf0, lpTopToTwo_coeFn (weightedLpLift 0 g₀),
      coeFn_weightedLpLift hg₀] with ξ h1 h2 h3 h4
    rw [h1, h3, h4, neg_zero, Real.rpow_zero, one_mul]; dsimp only [g]
    rw [h2, inv_mul_cancel_left₀ (rayleighJeans_fput_pos hpos ξ).ne', add_sub_cancel_left]
  obtain ⟨_, _, hCcol⟩ := fputCollisionOp_bounded_weightedLinfty (α := α) (by linarith)
  have hG_deriv : ∀ t ∈ Icc 0 T₀,
      HasDerivWithinAt G (L2 (G t) + lpTopToTwo (weightedLpLift 0 (N t))) (Icc 0 T₀) t :=
    fun t ht ↦ ((J.hasFDerivAt.comp_hasDerivWithinAt t (hf_deriv t ht)).sub_const
      oneL2).congr_deriv <| by
      rw [Lp.ext_iff]
      have hft_eq : f t =ᵐ[μB] fun ξ ↦ fRJ ξ * (1 + g t ξ) := Eventually.of_forall fun ξ ↦ by
        dsimp only [g]
        rw [add_sub_cancel, mul_inv_cancel_left₀ (rayleighJeans_fput_pos hpos ξ).ne']
      filter_upwards [invRayleighJeansWeightedToL2_weightedLpLift hα_half hpos
          (hCcol (f t) (hf_mem t ht)).1, fputCollisionOp_congr_ae hft_eq,
        fputCollisionOp_rayleighJeans_perturbation hpos (hg_mem_12 t ht),
        Lp.coeFn_add (L2 (G t)) (lpTopToTwo (weightedLpLift 0 (N t))),
        fputLinearizedOpLp_coeFn β γ hpos (G t), fputLinearizedOp_congr_ae β γ (hG_coe t ht),
        lpTopToTwo_coeFn (weightedLpLift 0 (N t)), coeFn_weightedLpLift (hN_mem0 t ht)]
        with ξ h1 h2 h3 h4 h5 h6 h7 h8
      simp only [Pi.add_apply] at h4 ⊢
      rw [h4, h5, h6, h7, h8, neg_zero, Real.rpow_zero, one_mul, h1, h2, h3]
      simp only [N, Pi.add_apply]; ring
  set U : ℝ → Lp ℝ ⊤ μB := fun t ↦
    SL t (weightedLpLift 0 g₀) + ∫ s in (0 : ℝ)..t, SL (t - s) (weightedLpLift 0 (N s))
  have hS_cont : Continuous S2 := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_fputLinearizedSemigroupLp β γ hpos t).continuousAt
  have hG_eq_U : ∀ t ∈ Icc 0 T₀, G t = lpTopToTwo (U t) := fun t ht ↦ by
    let Ψ : ℝ → Lp ℝ 2 μB := fun s ↦ S2 (t - s) (G s)
    have hΨ_cont : ContinuousOn Ψ (Icc 0 t) :=
      ContinuousOn.clm_apply (hS_cont.comp (continuous_const.sub continuous_id)).continuousOn
        (fun s hs ↦ (hG_deriv s (Icc_subset_Icc_right ht.2 hs)).continuousWithinAt.mono
          (Icc_subset_Icc_right ht.2))
    have hΨ_deriv : ∀ s ∈ Ioo 0 t,
        HasDerivAt Ψ (S2 (t - s) (lpTopToTwo (weightedLpLift 0 (N s)))) s := fun s hs ↦ by
      have hSd : HasDerivAt (fun r ↦ S2 (t - r)) (-(L2 * S2 (t - s))) s := by
        have hsub : HasDerivAt (fun r ↦ t - r) (-1) s :=
          ((hasDerivAt_id s).const_sub t).congr_deriv (by ring)
        refine ((hasDerivAt_fputLinearizedSemigroupLp β γ hpos (t - s)).scomp s
          hsub).congr_deriv ?_
        rw [neg_one_smul]
      refine (HasDerivAt.clm_apply hSd ((hG_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))).congr_deriv ?_
      let _ : NormedAlgebra ℚ (Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB) := .restrictScalars ℚ ℝ _
      have hcomm : Commute L2 (S2 (t - s)) := by
        rw [show S2 (t - s) = NormedSpace.exp ((t - s) • L2) from
          fputLinearizedSemigroupLp_def β γ hpos (t - s)]
        exact (show Commute L2 ((t - s) • L2) by
          change L2 * ((t - s) • L2) = ((t - s) • L2) * L2; ext x; simp).exp_right
      have heq : S2 (t - s) (L2 (G s)) = (L2 * S2 (t - s)) (G s) := by
        change (S2 (t - s) * L2) (G s) = _; rw [hcomm.eq]
      rw [map_add, neg_apply, heq, neg_add_cancel_left]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hΨ_cont hΨ_deriv
      ((ContinuousOn.clm_apply (hS_cont.comp (continuous_const.sub continuous_id)).continuousOn
        (lpTopToTwo.continuous.comp_continuousOn
          (hN_cont.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1)
    have hSL_sub : ContinuousOn (fun s ↦ SL (t - s) (weightedLpLift 0 (N s))) (Icc 0 t) :=
      ContinuousOn.clm_apply ((continuous_fputLinearizedSemigroupLinf β γ hpos).comp
        ((continuous_const (y := t)).sub continuous_id)).continuousOn
        (hN_cont.mono (Icc_subset_Icc_right ht.2))
    simp only [Ψ, sub_self, S2, fputLinearizedSemigroupLp_zero, one_apply_eq_self, sub_zero, hG0]
      at hftc
    dsimp only [U]; rw [map_add, lpTopToTwo_fputLinearizedSemigroupLinf,
      ← lpTopToTwo.intervalIntegral_comp_comm (hSL_sub.intervalIntegrable_of_Icc ht.1),
      intervalIntegral.integral_congr fun s _ ↦
        lpTopToTwo_fputLinearizedSemigroupLinf β γ hpos (t - s) _, hftc, add_sub_cancel]
  have hg_ae_U : ∀ t ∈ Icc 0 T₀, g t =ᵐ[μB] (U t : T → ℝ) := fun t ht ↦ by
    filter_upwards [(hG_coe t ht).symm, Lp.ext_iff.mp (hG_eq_U t ht), lpTopToTwo_coeFn (U t)]
      with ξ h1 h2 h3; exact h1.trans (h2.trans h3)
  have hg_mem0 : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty 0 (g t) := fun t ht ↦
    ((weightedLinftyNorm_le_of_ae_bound (Lp.aestronglyMeasurable (U t)) (norm_nonneg (U t))
      ((ae_abs_le_norm_lpTop (U t)).mono fun _ hξ ↦ by
        simpa only [Real.rpow_zero, mul_one] using hξ)).1).congr_ae (hg_ae_U t ht).symm
  have hg_lift_eq : ∀ t ∈ Icc 0 T₀, weightedLpLift 0 (g t) = U t := fun t ht ↦ by
    ext1; filter_upwards [coeFn_weightedLpLift (hg_mem0 t ht), hg_ae_U t ht] with ξ h1 h2
    rw [h1, neg_zero, Real.rpow_zero, one_mul, h2]
  have hU_cont : ContinuousOn U (Icc 0 T₀) := by
    have hcont_neg : ContinuousOn (fun s ↦ SL (-s) (weightedLpLift 0 (N s))) (Icc 0 T₀) :=
      ContinuousOn.clm_apply
        ((continuous_fputLinearizedSemigroupLinf β γ hpos).comp continuous_neg).continuousOn
        hN_cont
    have hfac : ∀ t ∈ Icc 0 T₀, U t = SL t (weightedLpLift 0 g₀ +
        ∫ s in (0 : ℝ)..t, SL (-s) (weightedLpLift 0 (N s))) := fun t ht ↦ by
      dsimp only [U]
      rw [map_add, ← (SL t).intervalIntegral_comp_comm
        ((hcont_neg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hadd := fputLinearizedSemigroupLinf_add β γ hpos t (-s)
      rw [← sub_eq_add_neg] at hadd; rw [show SL (t - s) = SL t * SL (-s) from hadd]; rfl
    have hint_neg :
        IntegrableOn (fun s ↦ SL (-s) (weightedLpLift 0 (N s))) (uIcc 0 T₀) volume := by
      rw [uIcc_of_le hT]; exact hcont_neg.integrableOn_Icc
    have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, SL (-s) (weightedLpLift 0 (N s)))
        (Icc 0 T₀) := by
      have hp := intervalIntegral.continuousOn_primitive_interval hint_neg
      rwa [uIcc_of_le hT] at hp
    exact (ContinuousOn.clm_apply (continuous_fputLinearizedSemigroupLinf β γ hpos).continuousOn
      (continuousOn_const.add hprim)).congr hfac
  exact ⟨hg_mem0, hU_cont.congr hg_lift_eq, hN_mem, hN_cont, hN_orth, hg_lift_eq⟩

/-- Conservation of orthogonality to $\ker L = \mathrm{Span}\{\mathfrak{f}_{\beta,\gamma},
\omega \mathfrak{f}_{\beta,\gamma}\}$ along any homogeneous FPUT solution starting from
$\mathfrak{f}_{\beta,\gamma}(1 + g_0)$ with $g_0 \perp \ker L$. -/
theorem isHomogeneousFputSolutionOn_perturbation_mem_orthogonal {α β γ T₀ : ℝ}
    (hα₁ : -(1 / 6 : ℝ) ≤ α) (hα₂ : α ≤ 0) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (hT : 0 ≤ T₀) {g₀ : AddCircle (2 * Real.pi) → ℝ} (hg₀ : MemWeightedLinfty 0 g₀)
    (horth₀ : lpTopToTwo (weightedLpLift 0 g₀) ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ)
    {f : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hsol : IsHomogeneousFputSolutionOn α
      (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T₀) :
    ∀ t ∈ Icc 0 T₀,
      lpTopToTwo (weightedLpLift 0
        (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1)) ∈
        (rayleighJeansSpanL2 β γ hpos)ᗮ := by
  obtain ⟨_, _, _, hN_cont, hN_orth, hduhamel⟩ :=
    isHomogeneousFputSolutionOn_perturbation_duhamel hα₁ hα₂ hpos hT hg₀ hsol
  intro t ht
  rw [hduhamel t ht, map_add, lpTopToTwo_fputLinearizedSemigroupLinf]
  refine Submodule.add_mem _ (fputLinearizedSemigroupLp_mem_orthogonal hpos t horth₀) ?_
  have hcont_sub : ContinuousOn (fun s ↦ fputLinearizedSemigroupLinf β γ hpos (t - s)
      (weightedLpLift 0 (fputPerturbQuad β γ
          (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f s ξ - 1) +
        fputPerturbCubic β γ
          (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f s ξ - 1)))) (Icc 0 t) :=
    ContinuousOn.clm_apply
      ((continuous_fputLinearizedSemigroupLinf β γ hpos).comp
        ((continuous_const (y := t)).sub continuous_id)).continuousOn
      (hN_cont.mono (Icc_subset_Icc_right ht.2))
  rw [Submodule.mem_orthogonal]; intro v hv
  rw [← innerSL_apply_apply (𝕜 := ℝ) v,
    show (innerSL ℝ v) (lpTopToTwo _) = ((innerSL ℝ v).comp lpTopToTwo) _ from rfl,
    ← ((innerSL ℝ v).comp lpTopToTwo).intervalIntegral_comp_comm
      (hcont_sub.intervalIntegrable_of_Icc ht.1)]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_le ht.1] at hs
  change ⟪v, lpTopToTwo (fputLinearizedSemigroupLinf β γ hpos (t - s) _)⟫_ℝ = 0
  rw [lpTopToTwo_fputLinearizedSemigroupLinf]
  exact (Submodule.mem_orthogonal _ _).1
    (fputLinearizedSemigroupLp_mem_orthogonal hpos (t - s)
      (hN_orth s (Icc_subset_Icc_right ht.2 hs))) v hv

end Papers.arxiv_2606_01358

end
end
