module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral

import Mathlib.Analysis.Complex.Circle

/-!
# Rotated Lipschitz Graphs and the Coifman–McIntosh–Meyer Theorem

This module formalizes Section 2.3 of Hernández, Mateu, and Prat (`arXiv:2610.20489v3`):

* Rotated Lipschitz graphs $\Gamma = e^{i\theta} \{s + i\varphi(s) : s \in \mathbb{R}\}$ with
  Lipschitz constant $\le M$.
* The $\varepsilon$-truncated Cauchy singular integral $\mathcal{C}_{\Gamma, \varepsilon} F(z) =
  \int_{\{w \in \Gamma : |z - w| > \varepsilon\}} \frac{F(w)}{z - w}\,d\sigma(w)$ with respect to
  arclength Hausdorff measure $\sigma = \mathcal{H}^1 \llcorner_\Gamma$.
* **Definition 3** (`def:CM`): the uniform $L^2(\sigma)$ operator norm constant $C_M$ over all
  rotated Lipschitz graphs with constant $\le M$ and all $\varepsilon > 0$, together with its
  monotonicity $M_1 \le M_2 \implies C_{M_1} \le C_{M_2}$.
* **Theorem 4** (`thm:CMM`): finiteness of $C_M$ for every $M \ge 0$, proved unconditionally from
  `Complex.david_cauchyIntegral_Lp_bounded_lipschitzGraph` via isometric rotational invariance of
  $1$-dimensional Hausdorff measure.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_20489

/-! ### 1. Rotated Lipschitz Graphs and Truncated Cauchy Operator -/

/-- Unrotated Lipschitz graph
$\Gamma_0 = \{s + i\varphi(s) : s \in \mathbb{R}\} \subseteq \mathbb{C}$. -/
@[expose] def lipschitzGraphSet (φ : ℝ → ℝ) : Set ℂ :=
  Set.range (fun s : ℝ ↦ (s : ℂ) + Complex.I * (φ s : ℂ))

theorem lipschitzGraphSet_def (φ : ℝ → ℝ) :
    lipschitzGraphSet φ = Set.range (fun s : ℝ ↦ (s : ℂ) + Complex.I * (φ s : ℂ)) := rfl

/-- Rotated Lipschitz graph $\Gamma = e^{i\theta} \{s + i\varphi(s) : s \in \mathbb{R}\}$. -/
@[expose] noncomputable def rotatedLipschitzGraphSet (θ : ℝ) (φ : ℝ → ℝ) : Set ℂ :=
  (fun z : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * z) '' lipschitzGraphSet φ

theorem rotatedLipschitzGraphSet_def (θ : ℝ) (φ : ℝ → ℝ) :
    rotatedLipschitzGraphSet θ φ =
      (fun z : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * z) '' lipschitzGraphSet φ := rfl

/-- Predicate stating that $\Gamma \subseteq \mathbb{C}$ is a rotated Lipschitz graph with
Lipschitz constant at most $M$ (Section 2.3). -/
@[expose] def IsRotatedLipschitzGraph (M : ℝ) (Γ : Set ℂ) : Prop :=
  ∃ (θ : ℝ) (φ : ℝ → ℝ) (L : ℝ≥0),
    (L : ℝ) ≤ M ∧ LipschitzWith L φ ∧ Γ = rotatedLipschitzGraphSet θ φ

/-- Monotonicity of `IsRotatedLipschitzGraph` in the slope bound $M$. -/
theorem IsRotatedLipschitzGraph.mono {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) {Γ : Set ℂ}
    (hΓ : IsRotatedLipschitzGraph M₁ Γ) : IsRotatedLipschitzGraph M₂ Γ := by
  rcases hΓ with ⟨θ, φ, L, hL, hφ, rfl⟩
  exact ⟨θ, φ, L, hL.trans hM, hφ, rfl⟩

/-- Truncated Cauchy operator on $\Gamma$ with respect to arclength measure $\sigma$:
$\mathcal{C}_{\Gamma, \varepsilon} F(z) =
\int_{\{w \in \Gamma : |z - w| > \varepsilon\}} \frac{F(w)}{z - w}\,d\sigma(w)$. -/
@[expose] noncomputable def cauchyGraphTrunc (Γ : Set ℂ) (ε : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w in {w : ℂ | ε < dist z w}, F w / (z - w) ∂Complex.curveArcLengthMeasure Γ

theorem cauchyGraphTrunc_def (Γ : Set ℂ) (ε : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    cauchyGraphTrunc Γ ε F z =
      ∫ w in {w : ℂ | ε < dist z w}, F w / (z - w) ∂Complex.curveArcLengthMeasure Γ := rfl

/-- Pointwise relation between `cauchyGraphTrunc` and `Complex.truncatedCauchyIntegral`:
they differ only by sign, so their $L^2(\sigma)$ norms coincide. -/
theorem cauchyGraphTrunc_eq_neg_truncatedCauchyIntegral (Γ : Set ℂ) (ε : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    cauchyGraphTrunc Γ ε F z = -Complex.truncatedCauchyIntegral Γ ε F z := by
  simp only [cauchyGraphTrunc, Complex.truncatedCauchyIntegral_apply]
  have hset : {w : ℂ | ε < dist z w} = (Metric.closedBall z ε)ᶜ := by
    ext w
    simp [Metric.mem_closedBall, dist_comm, not_le]
  rw [hset, ← integral_neg]
  refine setIntegral_congr_fun isClosed_closedBall.isOpen_compl.measurableSet fun w _ ↦ ?_
  have hsub : z - w = -(w - z) := by ring
  rw [hsub, div_neg]

/-- Equality of $L^2(\sigma)$ norms of `cauchyGraphTrunc` and `Complex.truncatedCauchyIntegral`. -/
theorem eLpNorm_cauchyGraphTrunc_eq (Γ : Set ℂ) (ε : ℝ) (F : ℂ → ℂ) :
    eLpNorm (cauchyGraphTrunc Γ ε F) 2 (Complex.curveArcLengthMeasure Γ) =
      eLpNorm (Complex.truncatedCauchyIntegral Γ ε F) 2 (Complex.curveArcLengthMeasure Γ) := by
  have heq : cauchyGraphTrunc Γ ε F = fun z ↦ -Complex.truncatedCauchyIntegral Γ ε F z :=
    funext (cauchyGraphTrunc_eq_neg_truncatedCauchyIntegral Γ ε F)
  rw [heq]
  exact eLpNorm_neg _ _ _

/-! ### 2. Rotational Invariance of Arclength Measure and Truncated Cauchy Bounds -/

/-- Planar rotation $z \mapsto e^{i\theta} z$ as an isometric equivalence on $\mathbb{C}$. -/
@[expose] noncomputable def rotateEquiv (θ : ℝ) : ℂ ≃ᵢ ℂ where
  toFun z := Complex.exp ((θ : ℂ) * Complex.I) * z
  invFun z := Complex.exp (-(θ : ℂ) * Complex.I) * z
  left_inv z := by
    dsimp
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  right_inv z := by
    dsimp
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ by
    simp only [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma rotateEquiv_apply (θ : ℝ) (z : ℂ) :
    rotateEquiv θ z = Complex.exp ((θ : ℂ) * Complex.I) * z := rfl

private lemma rotateEquiv_measurableEmbedding (θ : ℝ) :
    MeasurableEmbedding (rotateEquiv θ) :=
  (rotateEquiv θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding

private lemma rotateEquiv_image_eq (θ : ℝ) (φ : ℝ → ℝ) :
    (rotateEquiv θ) '' lipschitzGraphSet φ = rotatedLipschitzGraphSet θ φ := rfl

private lemma curveArcLengthMeasure_rotateEquiv_image (θ : ℝ) (Γ₀ : Set ℂ) :
    Measure.map (rotateEquiv θ) (Complex.curveArcLengthMeasure Γ₀) =
      Complex.curveArcLengthMeasure ((rotateEquiv θ) '' Γ₀) := by
  let R := rotateEquiv θ
  ext E hE
  rw [Complex.curveArcLengthMeasure_def, Complex.curveArcLengthMeasure_def,
    Measure.map_apply R.continuous.measurable hE,
    Measure.restrict_apply (R.continuous.measurable hE),
    Measure.restrict_apply hE,
    ← R.isometry.hausdorffMeasure_image (Or.inl zero_le_one)]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨w, ⟨hwE, hwΓ⟩, rfl⟩
    exact ⟨hwE, w, hwΓ, rfl⟩
  · rintro ⟨hzE, w, hwΓ, rfl⟩
    exact ⟨w, ⟨hzE, hwΓ⟩, rfl⟩

private lemma truncatedCauchyIntegral_rotateEquiv (θ : ℝ) (Γ₀ : Set ℂ) (ε : ℝ) (F : ℂ → ℂ)
    (z : ℂ) :
    Complex.truncatedCauchyIntegral ((rotateEquiv θ) '' Γ₀) ε F (rotateEquiv θ z) =
      Complex.exp (-(θ : ℂ) * Complex.I) *
        Complex.truncatedCauchyIntegral Γ₀ ε (F ∘ rotateEquiv θ) z := by
  let R := rotateEquiv θ
  rw [Complex.truncatedCauchyIntegral_apply, Complex.truncatedCauchyIntegral_apply,
    ← curveArcLengthMeasure_rotateEquiv_image]
  have hball_meas : MeasurableSet (Metric.closedBall (R z) ε)ᶜ :=
    isClosed_closedBall.isOpen_compl.measurableSet
  have hpre : R ⁻¹' (Metric.closedBall (R z) ε)ᶜ = (Metric.closedBall z ε)ᶜ := by
    ext w
    simp [Metric.mem_closedBall]
  rw [Measure.restrict_map R.continuous.measurable hball_meas, hpre,
    (rotateEquiv_measurableEmbedding θ).integral_map, ← integral_const_mul]
  refine setIntegral_congr_fun isClosed_closedBall.isOpen_compl.measurableSet fun w _ ↦ ?_
  simp only [Function.comp_apply, rotateEquiv_apply]
  have hsub : Complex.exp ((θ : ℂ) * Complex.I) * w -
      Complex.exp ((θ : ℂ) * Complex.I) * z =
      Complex.exp ((θ : ℂ) * Complex.I) * (w - z) := by ring
  rw [hsub, div_mul_eq_div_div, div_eq_inv_mul (a := F _), ← Complex.exp_neg, neg_mul]
  ring

private lemma eLpNorm_comp_rotateEquiv (θ : ℝ) (Γ₀ : Set ℂ) (G : ℂ → ℂ) :
    eLpNorm (G ∘ rotateEquiv θ) 2 (Complex.curveArcLengthMeasure Γ₀) =
      eLpNorm G 2 (Complex.curveArcLengthMeasure ((rotateEquiv θ) '' Γ₀)) := by
  rw [← curveArcLengthMeasure_rotateEquiv_image,
    (rotateEquiv_measurableEmbedding θ).eLpNorm_map_measure]

private lemma memLp_comp_rotateEquiv_iff (θ : ℝ) (Γ₀ : Set ℂ) (G : ℂ → ℂ) :
    MemLp (G ∘ rotateEquiv θ) 2 (Complex.curveArcLengthMeasure Γ₀) ↔
      MemLp G 2 (Complex.curveArcLengthMeasure ((rotateEquiv θ) '' Γ₀)) := by
  rw [← curveArcLengthMeasure_rotateEquiv_image]
  exact (rotateEquiv_measurableEmbedding θ).memLp_map_measure_iff.symm

/-- Rotational invariance of `Complex.IsTruncatedCauchyLpBounded` (Section 2.3(b)):
if the truncated Cauchy operator on $\Gamma_0$ is uniformly $L^2$-bounded with constant $B$, then
the same bound $B$ holds on the rotated curve $e^{i\theta} \Gamma_0$. -/
theorem isTruncatedCauchyLpBounded_rotate (θ : ℝ) {Γ₀ : Set ℂ} {B : ℝ≥0}
    (hΓ₀ : Complex.IsTruncatedCauchyLpBounded Γ₀ 2 B) :
    Complex.IsTruncatedCauchyLpBounded ((rotateEquiv θ) '' Γ₀) 2 B := by
  intro F hF ε hε
  have hF₀ : MemLp (F ∘ rotateEquiv θ) 2 (Complex.curveArcLengthMeasure Γ₀) :=
    (memLp_comp_rotateEquiv_iff θ Γ₀ F).mpr hF
  obtain ⟨hT₀_mem, hT₀_le⟩ := hΓ₀ (F ∘ rotateEquiv θ) hF₀ ε hε
  have hcomp : Complex.truncatedCauchyIntegral ((rotateEquiv θ) '' Γ₀) ε F ∘ rotateEquiv θ =
      fun z : ℂ ↦ Complex.exp (-(θ : ℂ) * Complex.I) *
        Complex.truncatedCauchyIntegral Γ₀ ε (F ∘ rotateEquiv θ) z :=
    funext (truncatedCauchyIntegral_rotateEquiv θ Γ₀ ε F)
  have hT_comp_mem :
      MemLp (Complex.truncatedCauchyIntegral ((rotateEquiv θ) '' Γ₀) ε F ∘ rotateEquiv θ) 2
        (Complex.curveArcLengthMeasure Γ₀) := by
    rw [hcomp]
    exact hT₀_mem.const_mul _
  refine ⟨(memLp_comp_rotateEquiv_iff θ Γ₀ _).mp hT_comp_mem, ?_⟩
  rw [← eLpNorm_comp_rotateEquiv θ Γ₀, ← eLpNorm_comp_rotateEquiv θ Γ₀ F, hcomp]
  have hunit : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsmul :
      (fun z : ℂ ↦ Complex.exp (-(θ : ℂ) * Complex.I) *
        Complex.truncatedCauchyIntegral Γ₀ ε (F ∘ rotateEquiv θ) z) =
      Complex.exp (-(θ : ℂ) * Complex.I) •
        Complex.truncatedCauchyIntegral Γ₀ ε (F ∘ rotateEquiv θ) := rfl
  rw [hsmul, eLpNorm_const_smul, ← ofReal_norm, hunit,
    ENNReal.ofReal_one, one_mul]
  exact hT₀_le

/-! ### 3. Definition 3 (`def:CM`) and Theorem 4 (`thm:CMM`) -/

/-- Set of uniform $L^2(\sigma)$ operator norm bounds for $\mathcal{C}_{\Gamma, \varepsilon}$ over
all rotated Lipschitz graphs $\Gamma$ with constant $\le M$ and all $\varepsilon > 0$. -/
def cmmBoundSet (M : ℝ) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ ∀ (Γ : Set ℂ), IsRotatedLipschitzGraph M Γ →
    ∀ (ε : ℝ), 0 < ε → ∀ (F : ℂ → ℂ),
      MemLp F 2 (Complex.curveArcLengthMeasure Γ) →
        eLpNorm (cauchyGraphTrunc Γ ε F) 2 (Complex.curveArcLengthMeasure Γ) ≤
          ENNReal.ofReal C * eLpNorm F 2 (Complex.curveArcLengthMeasure Γ)}

/-- **Definition 3 (`def:CM`)**: For $M \ge 0$, $C_M$ is the infimum of all uniform $L^2(\sigma)$
bounds for $\mathcal{C}_{\Gamma, \varepsilon}$ over rotated Lipschitz graphs $\Gamma$ with
constant $\le M$ and $\varepsilon > 0$. -/
noncomputable def cmmConstant (M : ℝ) : ℝ :=
  sInf (cmmBoundSet M)

/-- Uniform $L^2(\sigma)$ boundedness of $\mathcal{C}_{\Gamma, \varepsilon}$ across all rotated
Lipschitz graphs with constant $\le M$ (obtained from
`Complex.david_cauchyIntegral_Lp_bounded_lipschitzGraph` at $p = 2$). -/
theorem exists_mem_cmmBoundSet {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, B ∈ cmmBoundSet M := by
  let L₀ : ℝ≥0 := Real.toNNReal M
  obtain ⟨B₀, hB₀⟩ := Complex.david_cauchyIntegral_Lp_bounded_lipschitzGraph L₀
    (p := 2) (by norm_num)
  refine ⟨(B₀ : ℝ), B₀.coe_nonneg, ?_⟩
  intro Γ hΓ ε hε F hF
  rcases hΓ with ⟨θ, φ, L, hL, hφ, rfl⟩
  have hL_le : L ≤ L₀ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]
    exact hL
  have hrot : Complex.IsTruncatedCauchyLpBounded (rotatedLipschitzGraphSet θ φ) 2 B₀ := by
    rw [← rotateEquiv_image_eq]
    exact isTruncatedCauchyLpBounded_rotate θ (by
      simpa [ENNReal.ofReal_ofNat, lipschitzGraphSet] using hB₀ φ (hφ.weaken hL_le))
  rw [eLpNorm_cauchyGraphTrunc_eq, ENNReal.ofReal_coe_nnreal]
  exact (hrot F hF ε hε).2

/-- Every element of `cmmBoundSet M` is nonnegative. -/
theorem bddBelow_cmmBoundSet (M : ℝ) : BddBelow (cmmBoundSet M) :=
  ⟨0, fun _ hC ↦ hC.1⟩

/-- Nonnegativity of $C_M$ for every $M \ge 0$. -/
theorem cmmConstant_nonneg (M : ℝ) : 0 ≤ cmmConstant M :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- **Theorem 4 (`thm:CMM`)**: For every $M \ge 0$, the constant $C_M$ is finite and satisfies the
uniform operator bound
$\|\mathcal{C}_{\Gamma, \varepsilon} F\|_{L^2(\sigma)} \le C_M \|F\|_{L^2(\sigma)}$
for every rotated Lipschitz graph $\Gamma$ with constant $\le M$, every $\varepsilon > 0$, and every
$F \in L^2(\sigma)$. -/
theorem cmmConstant_spec {M : ℝ} (hM : 0 ≤ M) {Γ : Set ℂ}
    (hΓ : IsRotatedLipschitzGraph M Γ) {ε : ℝ} (hε : 0 < ε) {F : ℂ → ℂ}
    (hF : MemLp F 2 (Complex.curveArcLengthMeasure Γ)) :
    eLpNorm (cauchyGraphTrunc Γ ε F) 2 (Complex.curveArcLengthMeasure Γ) ≤
      ENNReal.ofReal (cmmConstant M) * eLpNorm F 2 (Complex.curveArcLengthMeasure Γ) := by
  have hne : (cmmBoundSet M).Nonempty := exists_mem_cmmBoundSet hM
  by_cases hT0 : eLpNorm (cauchyGraphTrunc Γ ε F) 2 (Complex.curveArcLengthMeasure Γ) = 0
  · rw [hT0]
    exact zero_le
  · by_cases hF0 : eLpNorm F 2 (Complex.curveArcLengthMeasure Γ) = 0
    · obtain ⟨B, hB⟩ := hne
      have hle0 := hB.2 Γ hΓ ε hε F hF
      rw [hF0, mul_zero, nonpos_iff_eq_zero] at hle0
      exact False.elim (hT0 hle0)
    · have hFtop : eLpNorm F 2 (Complex.curveArcLengthMeasure Γ) ≠ ⊤ := hF.eLpNorm_lt_top.ne
      rw [← ENNReal.div_le_iff hF0 hFtop, ENNReal.le_ofReal_iff_toReal_le
        (ENNReal.div_ne_top (by
          obtain ⟨B, hB⟩ := hne
          exact ne_top_of_le_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFtop) (hB.2 Γ hΓ ε hε F hF)) hF0)
        (cmmConstant_nonneg M)]
      refine le_csInf hne fun C hC ↦ ?_
      have hle := hC.2 Γ hΓ ε hε F hF
      rw [← ENNReal.div_le_iff hF0 hFtop] at hle
      exact (ENNReal.le_ofReal_iff_toReal_le
        (ENNReal.div_ne_top
          (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFtop)
            (hC.2 Γ hΓ ε hε F hF)) hF0) hC.1).mp hle

/-- Monotonicity of $C_M$ (Definition 3, line 372):
$0 \le M_1 \le M_2 \implies C_{M_1} \le C_{M_2}$. -/
theorem cmmConstant_mono {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    cmmConstant M₁ ≤ cmmConstant M₂ := by
  refine csInf_le_csInf (bddBelow_cmmBoundSet M₁) (exists_mem_cmmBoundSet (hM₁.trans hM)) ?_
  intro C hC
  exact ⟨hC.1, fun Γ hΓ ε hε F hF ↦ hC.2 Γ (hΓ.mono hM) ε hε F hF⟩

end Papers.arxiv_2610_20489
