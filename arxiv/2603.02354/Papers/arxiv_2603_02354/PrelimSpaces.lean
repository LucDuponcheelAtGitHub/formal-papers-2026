module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru F. Radu, "Uniqueness in Lorentz
   Spaces of the 2d Navier-Stokes equation", arXiv:2603.02354v1, https://arxiv.org/abs/2603.02354.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzBanach
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousOn

import Mathlib.MeasureTheory.Function.Holder

/-!
# Functional-Analytic Setup, Lorentz Embedding, and Product Estimates on `𝕋²`

This module establishes the spatial carriers on the two-dimensional flat torus
`𝕋² := UnitAddTorus (Fin 2)` equipped with its normalized Haar probability measure `μT2`,
the `L^{2,q}(𝕋²) ↪ L²(𝕋²)` continuous linear embedding for `1 ≤ q ≤ 2`
(Lemma 2.2, `lem:L2q-into-L2`),
the `L²(𝕋²) ↪ L¹(𝕋²)` continuous linear embedding on the probability torus,
the `L² × L² → L¹` bilinear outer product `outerL1`, and the `L∞ × L² → L²` product and tensor
estimates (Lemma 2.3, `lem:Linfty-L2`).

## Main declarations

* `Papers.arxiv_2603_02354.Torus2`, `Papers.arxiv_2603_02354.μT2`,
  `Papers.arxiv_2603_02354.μT2_eq_pi`, `Papers.arxiv_2603_02354.Vec2`,
  `Papers.arxiv_2603_02354.Mat2`:
  the two-dimensional torus, its normalized Haar measure, and real `2`-vector / `2 × 2` tensor
  fibers.
* `Papers.arxiv_2603_02354.vecOuter`, `Papers.arxiv_2603_02354.norm_vecOuter`:
  the outer product `a ⊗ b` of two `2`-vectors and its exact Frobenius norm identity
  `‖vecOuter a b‖ = ‖a‖ * ‖b‖`.
* `Papers.arxiv_2603_02354.eLpNorm_two_mul_le_essSup_mul`,
  `Papers.arxiv_2603_02354.norm_outerLp_le_essSup_mul`:
  the `L∞ × L² → L²` scalar and tensor product bounds (Lemma 2.3, `lem:Linfty-L2`).
* `Papers.arxiv_2603_02354.lp2ToLp1`, `Papers.arxiv_2603_02354.toL1Mat`,
  `Papers.arxiv_2603_02354.toL1Real`, `Papers.arxiv_2603_02354.toL1Vec`,
  `Papers.arxiv_2603_02354.outerL1`, `Papers.arxiv_2603_02354.norm_outerL1_le`:
  continuous linear `L² → L¹` embedding on `(𝕋², μT2)` and unconditional `L² × L² → L¹`
  outer product `a ⊗ b`.
* `Papers.arxiv_2603_02354.lorentz2qEmbeddingConst`,
  `Papers.arxiv_2603_02354.eLpNorm_two_le_const_mul_eLorentzNorm`,
  `Papers.arxiv_2603_02354.memLp_two_of_memLorentz`,
  `Papers.arxiv_2603_02354.Lorentz2q`,
  `Papers.arxiv_2603_02354.lorentz2qToL2`,
  `Papers.arxiv_2603_02354.continuousOn_lorentz2qToL2_comp`,
  `Papers.arxiv_2603_02354.eLorentzNorm_lorentz2q_le_norm`,
  `Papers.arxiv_2603_02354.norm_lorentz2q_le_two_mul_eLorentzNorm`,
  `Papers.arxiv_2603_02354.continuousOn_lorentz2q_iff_tendsto_eLorentzNorm`:
  continuous linear embedding `L^{2,q}(𝕋²) ↪ L²(𝕋²)` for `1 ≤ q ≤ 2`, induced continuity
  `C([0, T), L^{2,q}(𝕋²)) → C([0, T), L²(𝕋²))` (Lemma 2.2, `lem:L2q-into-L2`), and exact
  equivalence between the Calderón Banach norm and the `f*`-based quasi-norm `eLorentzNorm`.

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Section 2):
  * `Eq. (15)` (`eq:lorentz-monotone`), Lemma 2.2 (`lem:L2q-into-L2`):
    `lorentz2qEmbeddingConst`, `eLpNorm_two_le_const_mul_eLorentzNorm`,
    `memLp_two_of_memLorentz`, `Lorentz2q`, `lorentz2qToL2`,
    `continuousOn_lorentz2qToL2_comp`, `eLorentzNorm_lorentz2q_le_norm`,
    `norm_lorentz2q_le_two_mul_eLorentzNorm`, `continuousOn_lorentz2q_iff_tendsto_eLorentzNorm`.
  * Lemma 2.3 (`lem:Linfty-L2`):
    `eLpNorm_two_mul_le_essSup_mul`, `memLp_two_vecOuter`,
    `outerLp`, `norm_outerLp_le_essSup_mul`.

-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Two-dimensional torus `𝕋²` and vector/tensor fibers -/

/-- The two-dimensional flat torus `𝕋² = ℝ² / ℤ²`. -/
@[nolint defsWithUnderscore]
abbrev Torus2 := UnitAddTorus (Fin 2)

/-- The normalized Haar probability measure on `𝕋² = UnitAddTorus (Fin 2)`. -/
@[nolint defsWithUnderscore]
def μT2 : Measure Torus2 :=
  Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle

/-- Definitional unfolding of `μT2` as a product of Haar circle measures. -/
theorem μT2_eq_pi : μT2 = Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle := by
  rw [μT2]

/-- `μT2` is an additive Haar measure on `Torus2`. -/
instance instIsAddHaarMeasureμT2 : μT2.IsAddHaarMeasure :=
  inferInstanceAs (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle).IsAddHaarMeasure

/-- `μT2` is a probability measure on `Torus2` (total mass `|𝕋²| = 1`). -/
instance instIsProbabilityMeasureμT2 : IsProbabilityMeasure μT2 :=
  Measure.pi.instIsProbabilityMeasure _

/-- Two-dimensional Euclidean velocity space `ℝ²`. -/
@[nolint defsWithUnderscore]
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Four-dimensional Euclidean space of `2 × 2` real tensors equipped with the Frobenius norm. -/
@[nolint defsWithUnderscore]
abbrev Mat2 := EuclideanSpace ℝ (Fin 2 × Fin 2)

/-- The outer product `a ⊗ b` of two vectors `a, b ∈ ℝ²`, with `(a ⊗ b)_{ij} = a_i b_j`. -/
@[nolint defsWithUnderscore]
def vecOuter (a b : Vec2) : Mat2 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ a.ofLp p.1 * b.ofLp p.2

/-- Definitional unfolding of `vecOuter`. -/
theorem vecOuter_def (a b : Vec2) :
    vecOuter a b = WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ a.ofLp p.1 * b.ofLp p.2 := (rfl)

/-- Coordinate evaluation of `vecOuter a b`. -/
@[simp]
theorem vecOuter_apply (a b : Vec2) (i j : Fin 2) :
    (vecOuter a b).ofLp (i, j) = a.ofLp i * b.ofLp j := (rfl)

/-- Left additivity of `vecOuter`. -/
theorem vecOuter_add_left (a₁ a₂ b : Vec2) :
    vecOuter (a₁ + a₂) b = vecOuter a₁ b + vecOuter a₂ b := by
  ext ⟨i, j⟩
  simp [add_mul]

/-- Right additivity of `vecOuter`. -/
theorem vecOuter_add_right (a b₁ b₂ : Vec2) :
    vecOuter a (b₁ + b₂) = vecOuter a b₁ + vecOuter a b₂ := by
  ext ⟨i, j⟩
  simp [mul_add]

/-- Bilinear expansion `v₁ ⊗ v₁ - v₂ ⊗ v₂ = (v₁ - v₂) ⊗ v₁ + v₂ ⊗ (v₁ - v₂)`. -/
theorem vecOuter_sub_self (v₁ v₂ : Vec2) :
    vecOuter v₁ v₁ - vecOuter v₂ v₂ =
      vecOuter (v₁ - v₂) v₁ + vecOuter v₂ (v₁ - v₂) := by
  ext ⟨i, j⟩
  simp only [PiLp.sub_apply, PiLp.add_apply, vecOuter_apply]
  ring

/-- The Frobenius norm of `vecOuter a b` equals the product of the Euclidean norms `‖a‖ * ‖b‖`. -/
@[simp]
theorem norm_vecOuter (a b : Vec2) : ‖vecOuter a b‖ = ‖a‖ * ‖b‖ := by
  have hsq : ‖vecOuter a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, vecOuter_apply, mul_pow, Fintype.sum_prod_type,
      ← Finset.mul_sum, ← Finset.sum_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hsq

/-- Measurability of the pointwise outer product `x ↦ a x ⊗ b x`. -/
theorem aestronglyMeasurable_vecOuter {a b : Torus2 → Vec2}
    (ha : AEStronglyMeasurable a μT2) (hb : AEStronglyMeasurable b μT2) :
    AEStronglyMeasurable (fun x ↦ vecOuter (a x) (b x)) μT2 := by
  have hcont : Continuous (fun p : Vec2 × Vec2 ↦ vecOuter p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦ ?_)
    exact ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact hcont.comp_aestronglyMeasurable (ha.prodMk hb)

/-! ### Section 2: `L∞ × L² → L²` product and tensor bounds (Lemma 2.3, `lem:Linfty-L2`) -/

/-- Scalar `L∞ × L² → L²` product bound (Lemma 2.3, `lem:Linfty-L2`):
`eLpNorm (fun x ↦ f x * g x) 2 μT2 ≤ eLpNormEssSup f μT2 * eLpNorm g 2 μT2`. -/
theorem eLpNorm_two_mul_le_essSup_mul {f g : Torus2 → ℝ}
    (hf : AEStronglyMeasurable f μT2) (hg : AEStronglyMeasurable g μT2) :
    eLpNorm (fun x ↦ f x * g x) 2 μT2 ≤ eLpNormEssSup f μT2 * eLpNorm g 2 μT2 := by
  by_cases htop : eLpNormEssSup f μT2 = ∞
  · by_cases hg0 : eLpNorm g 2 μT2 = 0
    · have hga : g =ᵐ[μT2] 0 := (eLpNorm_eq_zero_iff (by norm_num)).1 hg0
      have hfg0 : (fun x ↦ f x * g x) =ᵐ[μT2] 0 := by
        filter_upwards [hga] with x hx; simp [hx]
      rw [eLpNorm_congr_ae hfg0, eLpNorm_zero, hg0, mul_zero]
    · simp [htop, hg0]
  · set M : ℝ := (eLpNormEssSup f μT2).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hle : ∀ᵐ x ∂μT2, ‖f x * g x‖ₑ ≤ ‖M • g x‖ₑ := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μT2)] with x hx
      rw [eNorm_mul, eNorm_smul, Real.eNorm_eq_ofReal hM, ENNReal.ofReal_toReal htop]
      gcongr
    calc eLpNorm (fun x ↦ f x * g x) 2 μT2
        ≤ eLpNorm (M • g) 2 μT2 := eLpNorm_mono_eNorm_ae (hf.mul hg) hle
      _ = ‖M‖ₑ * eLpNorm g 2 μT2 := eLpNorm_const_smul M g 2 μT2
      _ = eLpNormEssSup f μT2 * eLpNorm g 2 μT2 := by
          rw [Real.eNorm_eq_ofReal hM, ENNReal.ofReal_toReal htop]

/-- Tensor `L∞ × L² → L²` bound (Lemma 2.3, `lem:Linfty-L2`):
`eLpNorm (fun x ↦ vecOuter (a x) (b x)) 2 μT2 ≤ eLpNormEssSup a μT2 * eLpNorm b 2 μT2`. -/
theorem eLpNorm_two_vecOuter_le_essSup_mul {a b : Torus2 → Vec2}
    (ha : AEStronglyMeasurable a μT2) (hb : AEStronglyMeasurable b μT2) :
    eLpNorm (fun x ↦ vecOuter (a x) (b x)) 2 μT2 ≤ eLpNormEssSup a μT2 * eLpNorm b 2 μT2 := by
  have heq : (fun x ↦ ‖vecOuter (a x) (b x)‖) = fun x ↦ ‖a x‖ * ‖b x‖ := by
    ext x; exact norm_vecOuter (a x) (b x)
  have hsup_a : eLpNormEssSup (fun x ↦ ‖a x‖) μT2 = eLpNormEssSup a μT2 := by
    simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_norm]
  calc eLpNorm (fun x ↦ vecOuter (a x) (b x)) 2 μT2
      = eLpNorm (fun x ↦ ‖vecOuter (a x) (b x)‖) 2 μT2 :=
          (eLpNorm_norm (fun x ↦ vecOuter (a x) (b x))
            (aestronglyMeasurable_vecOuter ha hb)).symm
    _ = eLpNorm (fun x ↦ ‖a x‖ * ‖b x‖) 2 μT2 := by rw [heq]
    _ ≤ eLpNormEssSup (fun x ↦ ‖a x‖) μT2 * eLpNorm (fun x ↦ ‖b x‖) 2 μT2 :=
        eLpNorm_two_mul_le_essSup_mul ha.norm hb.norm
    _ = eLpNormEssSup a μT2 * eLpNorm b 2 μT2 := by rw [hsup_a, eLpNorm_norm b hb]

/-- Membership of `a ⊗ b` in `L²(𝕋²; ℝ^{2×2})` whenever `a ∈ L∞(𝕋²; ℝ²)` and `b ∈ L²(𝕋²; ℝ²)`. -/
theorem memLp_two_vecOuter {a b : Torus2 → Vec2}
    (ha_meas : AEStronglyMeasurable a μT2) (ha_inf : eLpNormEssSup a μT2 < ∞)
    (hb : MemLp b 2 μT2) :
    MemLp (fun x ↦ vecOuter (a x) (b x)) 2 μT2 :=
  (eLpNorm_two_vecOuter_le_essSup_mul ha_meas hb.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ha_inf hb.eLpNorm_lt_top)

/-- Bundled `L²(𝕋²; ℝ^{2×2})` element `a ⊗ b` for `a ∈ L∞` and `b ∈ L²` (defaulting to `0` if
the hypotheses fail). -/
@[nolint defsWithUnderscore]
def outerLp (a b : Torus2 → Vec2) : Lp Mat2 2 μT2 := by
  classical
  exact if h : MemLp (fun x ↦ vecOuter (a x) (b x)) 2 μT2 then h.toLp _ else 0

/-- Almost-everywhere representative of `outerLp a b`. -/
theorem coeFn_outerLp {a b : Torus2 → Vec2}
    (h : MemLp (fun x ↦ vecOuter (a x) (b x)) 2 μT2) :
    outerLp a b =ᵐ[μT2] fun x ↦ vecOuter (a x) (b x) := by
  simp only [outerLp, h, ↓reduceDIte]
  exact h.coeFn_toLp

/-- `L²` norm estimate for `outerLp a b` (Lemma 2.3, `lem:Linfty-L2`):
`‖outerLp a b‖ ≤ (eLpNormEssSup a μT2).toReal * (eLpNorm b 2 μT2).toReal`. -/
theorem norm_outerLp_le_essSup_mul {a b : Torus2 → Vec2}
    (ha_meas : AEStronglyMeasurable a μT2) (ha_inf : eLpNormEssSup a μT2 < ∞)
    (hb : MemLp b 2 μT2) :
    ‖outerLp a b‖ ≤ (eLpNormEssSup a μT2).toReal * (eLpNorm b 2 μT2).toReal := by
  have hmem := memLp_two_vecOuter ha_meas ha_inf hb
  simp only [outerLp, hmem, ↓reduceDIte, Lp.norm_toLp]
  have hle := eLpNorm_two_vecOuter_le_essSup_mul ha_meas hb.aestronglyMeasurable
  have hfin : eLpNormEssSup a μT2 * eLpNorm b 2 μT2 ≠ ∞ :=
    (ENNReal.mul_lt_top ha_inf hb.eLpNorm_lt_top).ne
  calc (eLpNorm (fun x ↦ vecOuter (a x) (b x)) 2 μT2).toReal
      ≤ (eLpNormEssSup a μT2 * eLpNorm b 2 μT2).toReal := ENNReal.toReal_mono hfin hle
    _ = (eLpNormEssSup a μT2).toReal * (eLpNorm b 2 μT2).toReal := ENNReal.toReal_mul

/-- Linearity of `outerLp` in the left argument. -/
theorem outerLp_add_left {a₁ a₂ b : Torus2 → Vec2}
    (h₁ : MemLp (fun x ↦ vecOuter (a₁ x) (b x)) 2 μT2)
    (h₂ : MemLp (fun x ↦ vecOuter (a₂ x) (b x)) 2 μT2) :
    outerLp (a₁ + a₂) b = outerLp a₁ b + outerLp a₂ b := by
  have heq : (fun x ↦ vecOuter ((a₁ + a₂) x) (b x)) =
      (fun x ↦ vecOuter (a₁ x) (b x)) + (fun x ↦ vecOuter (a₂ x) (b x)) := by
    ext x : 1; exact vecOuter_add_left (a₁ x) (a₂ x) (b x)
  have hsum : MemLp (fun x ↦ vecOuter ((a₁ + a₂) x) (b x)) 2 μT2 := by
    rw [heq]; exact h₁.add h₂
  apply Lp.ext
  filter_upwards [coeFn_outerLp hsum, Lp.coeFn_add (outerLp a₁ b) (outerLp a₂ b),
    coeFn_outerLp h₁, coeFn_outerLp h₂] with x hx hadd hx₁ hx₂
  simp only [hx, hadd, Pi.add_apply, hx₁, hx₂, vecOuter_add_left]

/-- Linearity of `outerLp` in the right argument. -/
theorem outerLp_add_right {a b₁ b₂ : Torus2 → Vec2}
    (h₁ : MemLp (fun x ↦ vecOuter (a x) (b₁ x)) 2 μT2)
    (h₂ : MemLp (fun x ↦ vecOuter (a x) (b₂ x)) 2 μT2) :
    outerLp a (b₁ + b₂) = outerLp a b₁ + outerLp a b₂ := by
  have heq : (fun x ↦ vecOuter (a x) ((b₁ + b₂) x)) =
      (fun x ↦ vecOuter (a x) (b₁ x)) + (fun x ↦ vecOuter (a x) (b₂ x)) := by
    ext x : 1; exact vecOuter_add_right (a x) (b₁ x) (b₂ x)
  have hsum : MemLp (fun x ↦ vecOuter (a x) ((b₁ + b₂) x)) 2 μT2 := by
    rw [heq]; exact h₁.add h₂
  apply Lp.ext
  filter_upwards [coeFn_outerLp hsum, Lp.coeFn_add (outerLp a b₁) (outerLp a b₂),
    coeFn_outerLp h₁, coeFn_outerLp h₂] with x hx hadd hx₁ hx₂
  simp only [hx, hadd, Pi.add_apply, hx₁, hx₂, vecOuter_add_right]

/-- Quadratic bilinear difference decomposition in `L²(𝕋²; ℝ^{2×2})`:
`outerLp v₁ v₁ - outerLp v₂ v₂ = outerLp (v₁ - v₂) v₁ + outerLp v₂ (v₁ - v₂)`. -/
theorem outerLp_sub_self {v₁ v₂ : Torus2 → Vec2}
    (h₁₁ : MemLp (fun x ↦ vecOuter (v₁ x) (v₁ x)) 2 μT2)
    (h₂₂ : MemLp (fun x ↦ vecOuter (v₂ x) (v₂ x)) 2 μT2)
    (hw₁ : MemLp (fun x ↦ vecOuter ((v₁ - v₂) x) (v₁ x)) 2 μT2)
    (h₂w : MemLp (fun x ↦ vecOuter (v₂ x) ((v₁ - v₂) x)) 2 μT2) :
    outerLp v₁ v₁ - outerLp v₂ v₂ = outerLp (v₁ - v₂) v₁ + outerLp v₂ (v₁ - v₂) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (outerLp v₁ v₁) (outerLp v₂ v₂),
    Lp.coeFn_add (outerLp (v₁ - v₂) v₁) (outerLp v₂ (v₁ - v₂)),
    coeFn_outerLp h₁₁, coeFn_outerLp h₂₂, coeFn_outerLp hw₁, coeFn_outerLp h₂w]
    with x hsub hadd hx₁₁ hx₂₂ hxw₁ hx₂w
  simp only [hsub, hadd, Pi.sub_apply, Pi.add_apply, hx₁₁, hx₂₂, hxw₁, hx₂w, vecOuter_sub_self]

/-! ### Section 3: Unconditional `L² → L¹` embedding and `L² × L² → L¹` outer product -/

/-- Continuous linear embedding `L²(𝕋²; F) ↪ L¹(𝕋²; F)` on the probability torus `(𝕋², μT2)`,
with operator norm `≤ 1`. -/
@[nolint defsWithUnderscore]
def lp2ToLp1 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp F 2 μT2 →L[ℝ] Lp F 1 μT2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f
      map_add' := fun f g ↦ by
        have hfg1 := (Lp.memLp (f + g)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hf1 := (Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hg1 := (Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        apply Lp.ext
        filter_upwards [hfg1.coeFn_toLp, Lp.coeFn_add (hf1.toLp f) (hg1.toLp g),
          hf1.coeFn_toLp, hg1.coeFn_toLp, Lp.coeFn_add f g] with x hfg hadd hf hg hfg'
        simp only [hfg, hadd, Pi.add_apply, hf, hg, hfg']
      map_smul' := fun c f ↦ by
        have hcf1 := (Lp.memLp (c • f)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hf1 := (Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        apply Lp.ext
        filter_upwards [hcf1.coeFn_toLp, Lp.coeFn_smul c (hf1.toLp f),
          hf1.coeFn_toLp, Lp.coeFn_smul c f] with x hcf hc hf hcf'
        simp only [hcf, hc, Pi.smul_apply, hf, hcf', RingHom.id_apply] }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm (⇑f) 1 μT2 ≤ eLpNorm (⇑f) 2 μT2 :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hfin : eLpNorm (⇑f) 2 μT2 ≠ ∞ := (Lp.memLp f).eLpNorm_lt_top.ne
      exact ENNReal.toReal_mono hfin hle

/-- Underlying `AEEqFun` equality for `lp2ToLp1 F f`. -/
theorem lp2ToLp1_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Lp F 2 μT2) :
    (lp2ToLp1 F f : Torus2 →ₘ[μT2] F) = (f : Torus2 →ₘ[μT2] F) := by
  apply AEEqFun.ext
  exact ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp

/-- Almost-everywhere representative of `lp2ToLp1 F f`. -/
theorem coeFn_lp2ToLp1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Lp F 2 μT2) :
    ⇑(lp2ToLp1 F f) =ᵐ[μT2] ⇑f :=
  ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp

/-- Operator norm bound `‖lp2ToLp1 F‖ ≤ 1`. -/
theorem norm_lp2ToLp1_le (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖lp2ToLp1 F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `lp2ToLp1` sends constant `L²` functions to constant `L¹` functions. -/
theorem lp2ToLp1_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    lp2ToLp1 F (Lp.const 2 μT2 c) = Lp.const 1 μT2 c := by
  apply Lp.ext
  filter_upwards [coeFn_lp2ToLp1 (Lp.const 2 μT2 c), Lp.coeFn_const 2 μT2 c,
    Lp.coeFn_const 1 μT2 c] with x h1 h2 h3
  simp only [h1, h2, h3]

/-- Post-composition by a continuous linear map `L : E →L[ℝ] F` commutes with `lp2ToLp1`. -/
theorem compLpL_comp_lp2ToLp1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    (L.compLpL 1 μT2).comp (lp2ToLp1 E) = (lp2ToLp1 F).comp (L.compLpL 2 μT2) := by
  ext f
  filter_upwards [L.coeFn_compLpL (lp2ToLp1 E f), coeFn_lp2ToLp1 f,
    coeFn_lp2ToLp1 (L.compLpL 2 μT2 f), L.coeFn_compLpL f] with x h1 h2 h3 h4
  simp only [ContinuousLinearMap.comp_apply, h1, h2, h3, h4]

/-- Continuous linear embedding `L²(𝕋²; ℝ^{2×2}) ↪ L¹(𝕋²; ℝ^{2×2})`. -/
@[nolint defsWithUnderscore]
abbrev toL1Mat : Lp Mat2 2 μT2 →L[ℝ] Lp Mat2 1 μT2 := lp2ToLp1 Mat2

/-- Continuous linear embedding `L²(𝕋²; ℝ) ↪ L¹(𝕋²; ℝ)`. -/
@[nolint defsWithUnderscore]
abbrev toL1Real : Lp ℝ 2 μT2 →L[ℝ] Lp ℝ 1 μT2 := lp2ToLp1 ℝ

/-- Continuous linear embedding `L²(𝕋²; ℝ²) ↪ L¹(𝕋²; ℝ²)`. -/
@[nolint defsWithUnderscore]
abbrev toL1Vec : Lp Vec2 2 μT2 →L[ℝ] Lp Vec2 1 μT2 := lp2ToLp1 Vec2

/-- Unconditional `L¹(𝕋²; ℝ^{2×2})` membership of the outer product `a ⊗ b` for
`a, b ∈ L²(𝕋²; ℝ²)`. -/
theorem memLp_one_vecOuter (a b : Lp Vec2 2 μT2) :
    MemLp (fun x ↦ vecOuter (a x) (b x)) 1 μT2 := by
  have hprod : MemLp (fun x ↦ ‖a x‖ * ‖b x‖) 1 μT2 :=
    (Lp.memLp a).norm.fun_mul (Lp.memLp b).norm
  have hmeas := aestronglyMeasurable_vecOuter (Lp.aestronglyMeasurable a)
    (Lp.aestronglyMeasurable b)
  have heq : (fun x ↦ ‖vecOuter (a x) (b x)‖) = fun x ↦ ‖a x‖ * ‖b x‖ := by
    ext x; exact norm_vecOuter (a x) (b x)
  calc eLpNorm (fun x ↦ vecOuter (a x) (b x)) 1 μT2
      = eLpNorm (fun x ↦ ‖vecOuter (a x) (b x)‖) 1 μT2 := (eLpNorm_norm _ hmeas).symm
    _ = eLpNorm (fun x ↦ ‖a x‖ * ‖b x‖) 1 μT2 := by rw [heq]
    _ < ∞ := hprod.eLpNorm_lt_top

/-- Unconditional bundled `L¹(𝕋²; ℝ^{2×2})` outer product `a ⊗ b` for `a, b ∈ L²(𝕋²; ℝ²)`. -/
@[nolint defsWithUnderscore]
def outerL1 (a b : Lp Vec2 2 μT2) : Lp Mat2 1 μT2 :=
  (memLp_one_vecOuter a b).toLp _

/-- Almost-everywhere representative of `outerL1 a b`. -/
theorem coeFn_outerL1 (a b : Lp Vec2 2 μT2) :
    ⇑(outerL1 a b) =ᵐ[μT2] fun x ↦ vecOuter (a x) (b x) :=
  (memLp_one_vecOuter a b).coeFn_toLp

/-- Cauchy–Schwarz `L¹` norm bound `‖outerL1 a b‖ ≤ ‖a‖ * ‖b‖` for `a, b ∈ L²(𝕋²; ℝ²)`. -/
theorem norm_outerL1_le (a b : Lp Vec2 2 μT2) :
    ‖outerL1 a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hmeas := aestronglyMeasurable_vecOuter (Lp.aestronglyMeasurable a)
    (Lp.aestronglyMeasurable b)
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have hmul : eLpNorm (fun x ↦ vecOuter (a x) (b x)) 1 μT2 ≤
      eLpNorm (fun x ↦ ‖a x‖) 2 μT2 * eLpNorm (fun x ↦ ‖b x‖) 2 μT2 := by
    calc eLpNorm (fun x ↦ vecOuter (a x) (b x)) 1 μT2
        = eLpNorm (fun x ↦ ‖vecOuter (a x) (b x)‖) 1 μT2 := (eLpNorm_norm _ hmeas).symm
      _ = eLpNorm (fun x ↦ ContinuousLinearMap.mul ℝ ℝ ‖a x‖ ‖b x‖) 1 μT2 := by simp
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
            eLpNorm (fun x ↦ ‖a x‖) 2 μT2 * eLpNorm (fun x ↦ ‖b x‖) 2 μT2 :=
          eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (B := ContinuousLinearMap.mul ℝ ℝ)
            (Lp.aestronglyMeasurable a).norm (Lp.aestronglyMeasurable b).norm
      _ ≤ 1 * eLpNorm (fun x ↦ ‖a x‖) 2 μT2 * eLpNorm (fun x ↦ ‖b x‖) 2 μT2 := by gcongr
      _ = eLpNorm (fun x ↦ ‖a x‖) 2 μT2 * eLpNorm (fun x ↦ ‖b x‖) 2 μT2 := by rw [one_mul]
  rw [eLpNorm_norm a (Lp.aestronglyMeasurable a),
    eLpNorm_norm b (Lp.aestronglyMeasurable b)] at hmul
  have hfin : eLpNorm (⇑a) 2 μT2 * eLpNorm (⇑b) 2 μT2 ≠ ∞ :=
    (ENNReal.mul_lt_top (Lp.memLp a).eLpNorm_lt_top (Lp.memLp b).eLpNorm_lt_top).ne
  rw [outerL1, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin hmul

/-- Linearity of `outerL1` in the left argument. -/
theorem outerL1_add_left (a₁ a₂ b : Lp Vec2 2 μT2) :
    outerL1 (a₁ + a₂) b = outerL1 a₁ b + outerL1 a₂ b := by
  apply Lp.ext
  filter_upwards [coeFn_outerL1 (a₁ + a₂) b, Lp.coeFn_add (outerL1 a₁ b) (outerL1 a₂ b),
    coeFn_outerL1 a₁ b, coeFn_outerL1 a₂ b, Lp.coeFn_add a₁ a₂] with x h12 hadd h1 h2 ha
  simp only [h12, hadd, Pi.add_apply, h1, h2, ha, vecOuter_add_left]

/-- Linearity of `outerL1` in the right argument. -/
theorem outerL1_add_right (a b₁ b₂ : Lp Vec2 2 μT2) :
    outerL1 a (b₁ + b₂) = outerL1 a b₁ + outerL1 a b₂ := by
  apply Lp.ext
  filter_upwards [coeFn_outerL1 a (b₁ + b₂), Lp.coeFn_add (outerL1 a b₁) (outerL1 a b₂),
    coeFn_outerL1 a b₁, coeFn_outerL1 a b₂, Lp.coeFn_add b₁ b₂] with x h12 hadd h1 h2 hb
  simp only [h12, hadd, Pi.add_apply, h1, h2, hb, vecOuter_add_right]

/-- Quadratic bilinear difference decomposition in `L¹(𝕋²; ℝ^{2×2})`:
`outerL1 v₁ v₁ - outerL1 v₂ v₂ = outerL1 (v₁ - v₂) v₁ + outerL1 v₂ (v₁ - v₂)`. -/
theorem outerL1_sub_self (v₁ v₂ : Lp Vec2 2 μT2) :
    outerL1 v₁ v₁ - outerL1 v₂ v₂ = outerL1 (v₁ - v₂) v₁ + outerL1 v₂ (v₁ - v₂) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (outerL1 v₁ v₁) (outerL1 v₂ v₂),
    Lp.coeFn_add (outerL1 (v₁ - v₂) v₁) (outerL1 v₂ (v₁ - v₂)),
    coeFn_outerL1 v₁ v₁, coeFn_outerL1 v₂ v₂, coeFn_outerL1 (v₁ - v₂) v₁,
    coeFn_outerL1 v₂ (v₁ - v₂), Lp.coeFn_sub v₁ v₂] with x hsub hadd h11 h22 hw1 h2w hw
  simp only [hsub, hadd, Pi.sub_apply, Pi.add_apply, h11, h22, hw1, h2w, hw, vecOuter_sub_self]

/-- `outerL1` evaluated on identical constant `L²` vectors yields the constant `L¹` tensor. -/
theorem outerL1_const (c : Vec2) :
    outerL1 (Lp.const 2 μT2 c) (Lp.const 2 μT2 c) = Lp.const 1 μT2 (vecOuter c c) := by
  apply Lp.ext
  filter_upwards [coeFn_outerL1 (Lp.const 2 μT2 c) (Lp.const 2 μT2 c),
    Lp.coeFn_const 2 μT2 c, Lp.coeFn_const 1 μT2 (vecOuter c c)] with x h1 h2 h3
  simp only [h1, h2, h3, Function.const_apply]

/-! ### Section 4: Lorentz space `L^{2,q}(𝕋²)` and `L²(𝕋²)` embedding
(Lemma 2.2, `lem:L2q-into-L2`) -/

/-- The Lorentz-staircase embedding constant `C_q = (q / 2)^{1/q - 1/2}` from `L^{2,q}` into
`L^{2,2} = L²` for `1 ≤ q ≤ 2`. -/
@[nolint defsWithUnderscore]
def lorentz2qEmbeddingConst (q : ℝ) : ℝ :=
  (q / 2) ^ (q⁻¹ - 1 / 2)

/-- Positivity of `lorentz2qEmbeddingConst q` for `1 ≤ q`. -/
theorem lorentz2qEmbeddingConst_pos {q : ℝ} (hq1 : 1 ≤ q) :
    0 < lorentz2qEmbeddingConst q :=
  Real.rpow_pos_of_pos (by linarith) _

/-- Monotonicity of Lorentz norms (`Eq. (15)` / `eq:lorentz-monotone` &
Lemma 2.2, `lem:L2q-into-L2`):
for `1 ≤ q ≤ 2` and any `AEStronglyMeasurable` `f : Torus2 → Vec2`,
`eLpNorm f 2 μT2` is bounded by `lorentz2qEmbeddingConst q` times
`eLorentzNorm f 2 (ENNReal.ofReal q) μT2`. -/
theorem eLpNorm_two_le_const_mul_eLorentzNorm {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {f : Torus2 → Vec2} (hf : AEStronglyMeasurable f μT2) :
    eLpNorm f 2 μT2 ≤
      ENNReal.ofReal (lorentz2qEmbeddingConst q) *
        eLorentzNorm f 2 (ENNReal.ofReal q) μT2 := by
  have hq_pos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hle_exp : ENNReal.ofReal q ≤ (2 : ℝ≥0∞) := by
    calc ENNReal.ofReal q ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hq2
      _ = 2 := by norm_num
  have hstair := eLorentzNorm_le_of_exponent_le f (p := 2) (q₁ := ENNReal.ofReal q) (q₂ := 2)
    (by norm_num) (by norm_num) hq0 hle_exp μT2
  rw [eLorentzNorm_same_eq_eLpNorm hf 2] at hstair
  have hconst : ((ENNReal.ofReal q).toReal / (2 : ℝ≥0∞).toReal) ^
      (((ENNReal.ofReal q)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal) = lorentz2qEmbeddingConst q := by
    rw [ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le,
      ENNReal.toReal_inv]
    norm_num [lorentz2qEmbeddingConst]
  rwa [hconst] at hstair

/-- Continuous embedding at the membership level (Lemma 2.2, `lem:L2q-into-L2`):
for `1 ≤ q ≤ 2`, `MemLorentz f 2 (ENNReal.ofReal q) μT2` implies `MemLp f 2 μT2`. -/
theorem memLp_two_of_memLorentz {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {f : Torus2 → Vec2} (hf : MemLorentz f 2 (ENNReal.ofReal q) μT2) :
    MemLp f 2 μT2 := by
  have hq_pos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hle_exp : ENNReal.ofReal q ≤ (2 : ℝ≥0∞) := by
    calc ENNReal.ofReal q ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hq2
      _ = 2 := by norm_num
  exact (memLorentz_same_iff_memLp f 2 μT2).1
    (hf.mono_exponent (by norm_num) (by norm_num) hq0 hle_exp)

/-- Canonical coercion of a function `f : Torus2 → Vec2` into `Lp Vec2 2 μT2` (defaulting to `0`
if `¬ MemLp f 2 μT2`). -/
@[nolint defsWithUnderscore]
def toL2Vec (f : Torus2 → Vec2) : Lp Vec2 2 μT2 := by
  classical
  exact if h : MemLp f 2 μT2 then h.toLp f else 0

/-- Almost-everywhere representative of `toL2Vec f`. -/
theorem coeFn_toL2Vec {f : Torus2 → Vec2} (hf : MemLp f 2 μT2) :
    toL2Vec f =ᵐ[μT2] f := by
  simp only [toL2Vec, hf, ↓reduceDIte]
  exact hf.coeFn_toLp

/-- `toL2Vec` of the zero function is `0`. -/
@[simp]
theorem toL2Vec_zero : toL2Vec (0 : Torus2 → Vec2) = 0 := by
  simp [toL2Vec, MemLp.zero]

/-- `toL2Vec` is additive on `MemLp` functions. -/
theorem toL2Vec_add {f g : Torus2 → Vec2} (hf : MemLp f 2 μT2) (hg : MemLp g 2 μT2) :
    toL2Vec (f + g) = toL2Vec f + toL2Vec g := by
  apply Lp.ext
  filter_upwards [coeFn_toL2Vec (hf.add hg), Lp.coeFn_add (toL2Vec f) (toL2Vec g),
    coeFn_toL2Vec hf, coeFn_toL2Vec hg] with x hfg hadd hfx hgx
  simp only [hfg, hadd, Pi.add_apply, hfx, hgx]

/-- `toL2Vec` is subtractive on `MemLp` functions. -/
theorem toL2Vec_sub {f g : Torus2 → Vec2} (hf : MemLp f 2 μT2) (hg : MemLp g 2 μT2) :
    toL2Vec (f - g) = toL2Vec f - toL2Vec g := by
  apply Lp.ext
  filter_upwards [coeFn_toL2Vec (hf.sub hg), Lp.coeFn_sub (toL2Vec f) (toL2Vec g),
    coeFn_toL2Vec hf, coeFn_toL2Vec hg] with x hfg hsub hfx hgx
  simp only [hfg, hsub, Pi.sub_apply, hfx, hgx]

/-- Compatibility of `outerLp` and `outerL1` when the left factor lies in `L∞(𝕋²; ℝ²)`. -/
theorem toL1Mat_outerLp_eq_outerL1 {a : Torus2 → Vec2}
    (ha_meas : AEStronglyMeasurable a μT2) (ha_inf : eLpNormEssSup a μT2 < ∞)
    (b : Lp Vec2 2 μT2) :
    toL1Mat (outerLp a b) = outerL1 (toL2Vec a) b := by
  have ha_top : MemLp a ∞ μT2 := by
    rw [MemLp, eLpNorm_exponent_top ha_meas]
    exact ha_inf
  have ha_two : MemLp a 2 μT2 := ha_top.mono_exponent le_top
  have hab_two : MemLp (fun x ↦ vecOuter (a x) (b x)) 2 μT2 :=
    memLp_two_vecOuter ha_meas ha_inf (Lp.memLp b)
  apply Lp.ext
  filter_upwards [coeFn_lp2ToLp1 (outerLp a b), coeFn_outerLp hab_two,
    coeFn_outerL1 (toL2Vec a) b, coeFn_toL2Vec ha_two] with x h1 h2 h3 h4
  simp only [h1, h2, h3, h4]

/-- Compatibility of `outerLp` and `outerL1` when the right factor lies in `L∞(𝕋²; ℝ²)`. -/
theorem toL1Mat_outerLp_right_eq_outerL1 (a : Lp Vec2 2 μT2)
    {b : Torus2 → Vec2} (hb_meas : AEStronglyMeasurable b μT2) (hb_inf : eLpNormEssSup b μT2 < ∞) :
    toL1Mat (outerLp a b) = outerL1 a (toL2Vec b) := by
  have hb_top : MemLp b ∞ μT2 := by
    rw [MemLp, eLpNorm_exponent_top hb_meas]
    exact hb_inf
  have hb_two : MemLp b 2 μT2 := hb_top.mono_exponent le_top
  have hmeas := aestronglyMeasurable_vecOuter (Lp.aestronglyMeasurable a) hb_meas
  have hab_two : MemLp (fun x ↦ vecOuter (a x) (b x)) 2 μT2 := by
    have heq : (fun x ↦ ‖vecOuter (a x) (b x)‖) = fun x ↦ ‖b x‖ * ‖a x‖ := by
      ext x; rw [norm_vecOuter, mul_comm]
    calc eLpNorm (fun x ↦ vecOuter (a x) (b x)) 2 μT2
        = eLpNorm (fun x ↦ ‖vecOuter (a x) (b x)‖) 2 μT2 := (eLpNorm_norm _ hmeas).symm
      _ = eLpNorm (fun x ↦ ‖b x‖ * ‖a x‖) 2 μT2 := by rw [heq]
      _ ≤ eLpNormEssSup (fun x ↦ ‖b x‖) μT2 * eLpNorm (fun x ↦ ‖a x‖) 2 μT2 :=
          eLpNorm_two_mul_le_essSup_mul hb_meas.norm (Lp.aestronglyMeasurable a).norm
      _ = eLpNormEssSup b μT2 * eLpNorm (⇑a) 2 μT2 := by
          simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_norm,
            eLpNorm_norm a (Lp.aestronglyMeasurable a)]
      _ < ∞ := ENNReal.mul_lt_top hb_inf (Lp.memLp a).eLpNorm_lt_top
  apply Lp.ext
  filter_upwards [coeFn_lp2ToLp1 (outerLp a b), coeFn_outerLp hab_two,
    coeFn_outerL1 a (toL2Vec b), coeFn_toL2Vec hb_two] with x h1 h2 h3 h4
  simp only [h1, h2, h3, h4]

/-- The `L²` norm of `toL2Vec f` is bounded by `lorentz2qEmbeddingConst q` times the `L^{2,q}`
norm for `1 ≤ q ≤ 2`. -/
theorem norm_toL2Vec_le_const_mul_eLorentzNorm {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {f : Torus2 → Vec2} (hf : MemLorentz f 2 (ENNReal.ofReal q) μT2) :
    ‖toL2Vec f‖ ≤
      lorentz2qEmbeddingConst q * (eLorentzNorm f 2 (ENNReal.ofReal q) μT2).toReal := by
  have hmem := memLp_two_of_memLorentz hq1 hq2 hf
  obtain ⟨hmeas, hfin_lor⟩ := memLorentz_iff.1 hf
  simp only [toL2Vec, hmem, ↓reduceDIte, Lp.norm_toLp]
  have hle := eLpNorm_two_le_const_mul_eLorentzNorm hq1 hq2 hmeas
  have hfin : ENNReal.ofReal (lorentz2qEmbeddingConst q) *
      eLorentzNorm f 2 (ENNReal.ofReal q) μT2 ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_lor).ne
  calc (eLpNorm f 2 μT2).toReal
      ≤ (ENNReal.ofReal (lorentz2qEmbeddingConst q) *
          eLorentzNorm f 2 (ENNReal.ofReal q) μT2).toReal := ENNReal.toReal_mono hfin hle
    _ = lorentz2qEmbeddingConst q * (eLorentzNorm f 2 (ENNReal.ofReal q) μT2).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lorentz2qEmbeddingConst_pos hq1).le]

/-- Scoped `Fact ((1 : ℝ≥0∞) < 2)` instance for the Banach space structure on `L^{2,q}(𝕋²)`. -/
scoped instance instFactOneLtTwoENNReal : Fact ((1 : ℝ≥0∞) < 2) := ⟨by norm_num⟩

/-- Canonical Lorentz Banach space `L^{2,q}(𝕋²; ℝ²)` equipped with the Calderón maximal
rearrangement norm. -/
@[nolint defsWithUnderscore]
abbrev Lorentz2q (q : ℝ) : Type :=
  MeasureTheory.Lorentz Vec2 2 (ENNReal.ofReal q) μT2

/-- Continuous linear embedding `L^{2,q}(𝕋²; ℝ²) ↪ L²(𝕋²; ℝ²)` for `1 ≤ q ≤ 2`
(Lemma 2.2, `lem:L2q-into-L2`), with operator norm bounded by `lorentz2qEmbeddingConst q`. -/
@[nolint defsWithUnderscore]
def lorentz2qToL2 (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    Lorentz2q q →L[ℝ] Lp Vec2 2 μT2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz f)).toLp f
      map_add' := fun f g ↦ by
        have hfg2 := memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz (f + g))
        have hf2 := memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz f)
        have hg2 := memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz g)
        apply Lp.ext
        filter_upwards [hfg2.coeFn_toLp, Lp.coeFn_add (hf2.toLp f) (hg2.toLp g),
          hf2.coeFn_toLp, hg2.coeFn_toLp, Lorentz.coeFn_add f g] with x hfg hadd hf hg hfg'
        simp only [hfg, hadd, Pi.add_apply, hf, hg, hfg']
      map_smul' := fun c f ↦ by
        have hcf2 := memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz (c • f))
        have hf2 := memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz f)
        apply Lp.ext
        filter_upwards [hcf2.coeFn_toLp, Lp.coeFn_smul c (hf2.toLp f),
          hf2.coeFn_toLp, Lorentz.coeFn_smul c f] with x hcf hc hf hcf'
        simp only [hcf, hc, Pi.smul_apply, hf, hcf', RingHom.id_apply] }
    (lorentz2qEmbeddingConst q)
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lorentz.norm_def]
      have hle1 := eLpNorm_two_le_const_mul_eLorentzNorm hq1 hq2 (Lorentz.aestronglyMeasurable f)
      have hle2 : ENNReal.ofReal (lorentz2qEmbeddingConst q) *
          eLorentzNorm f 2 (ENNReal.ofReal q) μT2 ≤
          ENNReal.ofReal (lorentz2qEmbeddingConst q) *
            eMaximalLorentzNorm f 2 (ENNReal.ofReal q) μT2 := by
        have := eLorentzNorm_le_eMaximalLorentzNorm (⇑f) 2 (ENNReal.ofReal q) μT2
        gcongr
      have hfin : ENNReal.ofReal (lorentz2qEmbeddingConst q) *
          eMaximalLorentzNorm f 2 (ENNReal.ofReal q) μT2 ≠ ∞ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lorentz.eMaximalLorentzNorm_lt_top f)).ne
      calc (eLpNorm f 2 μT2).toReal
          ≤ (ENNReal.ofReal (lorentz2qEmbeddingConst q) *
              eMaximalLorentzNorm f 2 (ENNReal.ofReal q) μT2).toReal :=
            ENNReal.toReal_mono hfin (hle1.trans hle2)
        _ = lorentz2qEmbeddingConst q *
              (eMaximalLorentzNorm f 2 (ENNReal.ofReal q) μT2).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lorentz2qEmbeddingConst_pos hq1).le]

/-- Underlying `AEEqFun` equality for `lorentz2qToL2 q hq1 hq2 f`. -/
theorem lorentz2qToL2_val (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (f : Lorentz2q q) :
    (lorentz2qToL2 q hq1 hq2 f : Torus2 →ₘ[μT2] Vec2) = (f : Torus2 →ₘ[μT2] Vec2) := by
  apply AEEqFun.ext
  exact (memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz f)).coeFn_toLp

/-- Almost-everywhere representative of `lorentz2qToL2 q hq1 hq2 f`. -/
theorem coeFn_lorentz2qToL2 (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (f : Lorentz2q q) :
    ⇑(lorentz2qToL2 q hq1 hq2 f) =ᵐ[μT2] ⇑f :=
  (memLp_two_of_memLorentz hq1 hq2 (Lorentz.memLorentz f)).coeFn_toLp

/-- Injectivity of the continuous linear embedding `lorentz2qToL2 q hq1 hq2`. -/
theorem lorentz2qToL2_injective (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    Function.Injective (lorentz2qToL2 q hq1 hq2) := by
  intro f g hfg
  apply Lorentz.ext
  filter_upwards [coeFn_lorentz2qToL2 q hq1 hq2 f, coeFn_lorentz2qToL2 q hq1 hq2 g] with x hf hg
  rw [← hf, ← hg, hfg]

/-- Operator norm bound `‖lorentz2qToL2 q hq1 hq2‖ ≤ lorentz2qEmbeddingConst q`. -/
theorem norm_lorentz2qToL2_le (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ‖lorentz2qToL2 q hq1 hq2‖ ≤ lorentz2qEmbeddingConst q :=
  LinearMap.mkContinuous_norm_le _ (lorentz2qEmbeddingConst_pos hq1).le _

/-- Continuity transfer `C([0, T), L^{2,q}(𝕋²)) → C([0, T), L²(𝕋²))` for `1 ≤ q ≤ 2`
(Lemma 2.2, `lem:L2q-into-L2`). -/
theorem continuousOn_lorentz2qToL2_comp {T : ℝ≥0∞} (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {u : ℝ → Lorentz2q q}
    (hu : ContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}) :
    ContinuousOn (fun t ↦ lorentz2qToL2 q hq1 hq2 (u t)) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} :=
  (lorentz2qToL2 q hq1 hq2).continuous.comp_continuousOn hu

/-- Constant vector field in `L^{2,q}(𝕋²; ℝ²)`. -/
@[nolint defsWithUnderscore]
def constLorentz2q (q : ℝ) (c : Vec2) : Lorentz2q q :=
  MeasureTheory.Lorentz.indicatorConst 2 (ENNReal.ofReal q) MeasurableSet.univ (by simp)
    (by norm_num) c

/-- Almost-everywhere representative of `constLorentz2q q c`. -/
theorem coeFn_constLorentz2q (q : ℝ) (c : Vec2) :
    ⇑(constLorentz2q q c) =ᵐ[μT2] fun _ ↦ c := by
  simpa [constLorentz2q] using
    Lorentz.coeFn_indicatorConst (μ := μT2) 2 (ENNReal.ofReal q) MeasurableSet.univ (by simp)
      (by norm_num) c

/-- `lorentz2qToL2` sends `constLorentz2q q c` to `Lp.const 2 μT2 c`. -/
theorem lorentz2qToL2_constLorentz2q (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (c : Vec2) :
    lorentz2qToL2 q hq1 hq2 (constLorentz2q q c) = Lp.const 2 μT2 c := by
  apply Lp.ext
  filter_upwards [coeFn_lorentz2qToL2 q hq1 hq2 (constLorentz2q q c),
    coeFn_constLorentz2q q c, Lp.coeFn_const 2 μT2 c] with x h1 h2 h3
  simp only [h1, h2, h3, Function.const_apply]

/-- Non-vanishing of `constLorentz2q q c` whenever `c ≠ 0`. -/
theorem constLorentz2q_ne_zero {q : ℝ} {c : Vec2} (hc : c ≠ 0) :
    constLorentz2q q c ≠ 0 := by
  rw [constLorentz2q, ne_eq, Lorentz.indicatorConst_eq_zero_iff]
  simp [hc]

/-- Re-embedding the `CoeFn` representative of `u : Lp Vec2 2 μT2` via `toL2Vec` recovers `u`. -/
theorem toL2Vec_coeFn_eq (u : Lp Vec2 2 μT2) :
    toL2Vec (u : Torus2 → Vec2) = u :=
  Lp.ext (coeFn_toL2Vec (Lp.memLp u))

/-- Essential supremum of `lorentz2qToL2 q hq1 hq2 f` equals that of `f : Lorentz2q q`. -/
@[simp]
theorem eLpNormEssSup_lorentz2qToL2 (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (f : Lorentz2q q) :
    eLpNormEssSup ((lorentz2qToL2 q hq1 hq2 f : Lp Vec2 2 μT2) : Torus2 → Vec2) μT2 =
      eLpNormEssSup (f : Torus2 → Vec2) μT2 :=
  eLpNormEssSup_congr_ae (coeFn_lorentz2qToL2 q hq1 hq2 f)

/-- Lower Calderón norm equivalence (`Eq. (15)`): the `f*`-based Lorentz quasi-norm
`eLorentzNorm` is bounded above by the Calderón Banach norm on `Lorentz2q q`. -/
theorem eLorentzNorm_lorentz2q_le_norm (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (f : Lorentz2q q) :
    (eLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2).toReal ≤ ‖f‖ := by
  rw [Lorentz.norm_def]
  exact ENNReal.toReal_mono (Lorentz.eMaximalLorentzNorm_ne_top f)
    (eLorentzNorm_le_eMaximalLorentzNorm (⇑f) 2 (ENNReal.ofReal q) μT2)

/-- Upper Calderón norm equivalence (`Eq. (15)`): for `1 ≤ q`, the Calderón Banach norm on
`Lorentz2q q` is bounded above by `2` times the `f*`-based quasi-norm `eLorentzNorm`. -/
theorem norm_lorentz2q_le_two_mul_eLorentzNorm (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lorentz2q q) :
    ‖f‖ ≤ 2 * (eLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2).toReal := by
  have hle : eMaximalLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2 ≤
      2 * eLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2 := by
    have h := eMaximalLorentzNorm_le_const_mul_eLorentzNorm
      (p := (2 : ℝ≥0∞)) (q := ENNReal.ofReal q) (by norm_num) Fact.out (⇑f) μT2
    have hconst : (if (2 : ℝ≥0∞) = ∞ then (1 : ℝ≥0∞) else
        ENNReal.ofReal ((2 : ℝ≥0∞).toReal / ((2 : ℝ≥0∞).toReal - 1))) = 2 := by
      norm_num
    rwa [hconst] at h
  have hfin : (2 : ℝ≥0∞) * eLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2 ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (Lorentz.eLorentzNorm_ne_top f)
  rw [Lorentz.norm_def]
  calc (eMaximalLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2).toReal
      ≤ ((2 : ℝ≥0∞) * eLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = 2 * (eLorentzNorm (f : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2).toReal := by
        rw [ENNReal.toReal_mul]
        norm_num

/-- Topological equivalence on `Lorentz2q q`: `ContinuousOn` with respect to the Calderón
Banach norm coincides with continuity in the `f*`-based Lorentz quasi-norm `eLorentzNorm`. -/
theorem continuousOn_lorentz2q_iff_tendsto_eLorentzNorm (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] {u : ℝ → Lorentz2q q} {S : Set ℝ} :
    ContinuousOn u S ↔
      ∀ t ∈ S, Tendsto
        (fun s ↦ eLorentzNorm (fun x ↦ u s x - u t x) 2 (ENNReal.ofReal q) μT2)
        (𝓝[S] t) (𝓝 0) := by
  have heq (s t : ℝ) :
      eLorentzNorm (fun x ↦ u s x - u t x) 2 (ENNReal.ofReal q) μT2 =
        eLorentzNorm ((u s - u t : Lorentz2q q) : Torus2 → Vec2) 2 (ENNReal.ofReal q) μT2 :=
    (eLorentzNorm_congr_ae (Lorentz.coeFn_sub (u s) (u t)) 2 (ENNReal.ofReal q)).symm
  constructor
  · intro hu t ht
    have hnorm : Tendsto (fun s ↦ ‖u s - u t‖) (𝓝[S] t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (hu t ht)
    have henorm : Tendsto (fun s ↦ ENNReal.ofReal ‖u s - u t‖) (𝓝[S] t) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henorm
      (fun _ ↦ bot_le) (fun s ↦ ?_)
    rw [heq s t, Lorentz.ofReal_norm (u s - u t)]
    exact eLorentzNorm_le_eMaximalLorentzNorm _ 2 (ENNReal.ofReal q) μT2
  · intro h t ht
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hreal : Tendsto
        (fun s ↦ 2 * (eLorentzNorm ((u s - u t : Lorentz2q q) : Torus2 → Vec2)
          2 (ENNReal.ofReal q) μT2).toReal) (𝓝[S] t) (𝓝 0) := by
      have h0 : Tendsto (fun s ↦ (eLorentzNorm ((u s - u t : Lorentz2q q) : Torus2 → Vec2)
          2 (ENNReal.ofReal q) μT2).toReal) (𝓝[S] t) (𝓝 0) := by
        have h' : Tendsto
            (fun s ↦ eLorentzNorm ((u s - u t : Lorentz2q q) : Torus2 → Vec2)
              2 (ENNReal.ofReal q) μT2) (𝓝[S] t) (𝓝 0) := by
          simpa only [← heq] using h t ht
        have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h'
        simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
      simpa using tendsto_const_nhds.mul h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
      (fun s ↦ norm_nonneg _) (fun s ↦ norm_lorentz2q_le_two_mul_eLorentzNorm q (u s - u t))

end Papers.arxiv_2603_02354
