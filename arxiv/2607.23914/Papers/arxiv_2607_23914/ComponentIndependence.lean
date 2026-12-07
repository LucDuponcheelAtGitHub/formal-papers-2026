module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance

import all Papers.arxiv_2607_23914.FiltrationAndProb
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Orthogonal Component Independence, Simplified Martingale, and Uniform Moment Bounds

Distributional independence and exact marginal laws of the orthogonal sample components
$(A_k, C_k, \|D_k\|^2)$ relative to the streaming filtration $\mathcal{F}_k$, the induced i.i.d.
simplified martingale increment sequence, and dimension-uniform moment bounds for Apratim Dey,
*The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `spikeVar`, `spikedGaussian_eq_map_spikedColoring`: variance parameter $\theta^2 + 1$ and
  representation of $\mathcal{N}(0, \theta^2 v_0 v_0^\top + I_d)$ as the pushforward of the
  standard Gaussian by the symmetric coloring matrix.
* `map_orthoComponents_spikedGaussian`: deterministic product law
  $\mathcal{N}(0, \theta^2 + 1) \otimes \mathcal{N}(0, 1) \otimes \chi^2_{d-2}$ of
  $(\langle x, v_0 \rangle, \langle x, e \rangle, \|P_{\{v_0, e\}}^\perp x\|^2)$ for any
  orthonormal pair $\{v_0, e\}$.
* `indep_streamingFiltration_sample`: independence of $X_k$ from $\mathcal{F}_k$.
* `orthoComponentLaw`, `lemma_Xk_components_indep_joint`, `hasLaw_compA`, `hasLaw_compC`,
  `hasLaw_compD_norm_sq`, `iIndepFun_compA_compC_compD`, `indepFun_compA_compC`,
  `indepFun_compA_compD`, `indepFun_compC_compD`, `indepFun_past_triple`: formalization of
  `lemma:Xk_components_indep` for any $\mathcal{F}_k$-measurable unit vector $u$.
* `simplifiedMartingaleLaw`, `iIndepFun_simplifiedMartingale_with_init`,
  `identDistrib_simplifiedMartingale`: i.i.d. law, zero mean, variance $\delta^2(\theta^2 + 1)$,
  and uniform moments of $\tilde M_k = \delta A_k C_k$.
* `integral_abs_pow_chiSquared_div_le`, `integral_abs_pow_gaussianReal_bound`: uniform-in-$(d,k)$
  polynomial moment bounds.

## Source correspondence

* `sections/main_results.tex` (`lemma:Xk_components_indep`), `sections/proofs.tex` (Proof of
  `lemma:Xk_components_indep`, moment bounds used in `lemma:main_recursion`, and the simplified
  martingale used in `lemma:martingale_simplified`).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2607_23914

/-! ### 1. Deterministic Orthogonal Component Map for Fixed Orthonormal Pair -/

/-- The variance parameter $\theta^2 + 1 \in \mathbb{R}_{\ge 0}$ of
$A_k = \langle X_k, v_0 \rangle$. -/
noncomputable def spikeVar (θ : ℝ) : ℝ≥0 :=
  ⟨θ ^ 2 + 1, by positivity⟩

theorem spikeVar_def (θ : ℝ) : spikeVar θ = ⟨θ ^ 2 + 1, by positivity⟩ := by rfl

@[simp]
theorem coe_spikeVar (θ : ℝ) : (spikeVar θ : ℝ) = θ ^ 2 + 1 := by rfl

/-- The spiked Gaussian $\mathcal{N}(0, \theta^2 v_0 v_0^\top + I_d)$ is the pushforward of the
standard Gaussian under the symmetric rank-one coloring operator. -/
theorem spikedGaussian_eq_map_spikedColoring {d : ℕ} (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1) :
    multivariateGaussian 0 (spikedCov θ v₀) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin := by
  have hvsum : ∑ i : Fin d, ‖v₀.ofLp i‖ ^ 2 = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq v₀
    rw [hv₀, one_pow] at hnorm
    exact hnorm.symm
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have h2 : (0 : ℝ) ≤ 1 + θ ^ 2 := by positivity
  have hT_herm : (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).transpose =
      Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_spikedColoring 1 (θ ^ 2) v₀.ofLp).eq
  have hcov : Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp * 1 *
      (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).transpose = spikedCov θ v₀ := by
    rw [Matrix.mul_one, hT_herm, Matrix.spikedColoring_mul_self h1 h2 hvsum, spikedCov_def]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one
    (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp) 0
  simp only [add_zero, map_zero, multivariateGaussian_zero_one, hcov] at haff
  exact haff.symm

private lemma spikedColoring_toEuclideanLin_apply {d : ℕ} (θ : ℝ)
    (v₀ z : EuclideanSpace ℝ (Fin d)) :
    (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin z =
      z + ((Real.sqrt (1 + θ ^ 2) - 1) * ⟪z, v₀⟫) • v₀ := by
  ext i
  have hmul := Matrix.spikedCovariance_mulVec (𝕜 := ℝ) (Real.sqrt 1)
    (Real.sqrt (1 + θ ^ 2) - Real.sqrt 1) v₀.ofLp z.ofLp
  have hdot : star v₀.ofLp ⬝ᵥ z.ofLp = ⟪z, v₀⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have happly : ((Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin z).ofLp =
      Matrix.mulVec (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp) z.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp) z
  have hrow : ((Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin z).ofLp i =
      (z.ofLp + ((Real.sqrt (1 + θ ^ 2) - 1) * ⟪z, v₀⟫) • v₀.ofLp) i := by
    rw [happly, Matrix.spikedColoring_def, hmul, Real.sqrt_one, RCLike.ofReal_one, one_smul,
      RCLike.ofReal_real_eq_id, id_eq, hdot]
  simpa using hrow

private lemma inner_spikedColoring_self {d : ℕ} (θ : ℝ) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪(Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin z, v₀⟫ =
      Real.sqrt (1 + θ ^ 2) * ⟪z, v₀⟫ := by
  rw [spikedColoring_toEuclideanLin_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one]
  ring

private lemma inner_spikedColoring_ortho {d : ℕ} (θ : ℝ) {v₀ e : EuclideanSpace ℝ (Fin d)}
    (horth : ⟪e, v₀⟫ = 0) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪(Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin z, e⟫ = ⟪z, e⟫ := by
  have horth' : ⟪v₀, e⟫ = 0 := by rw [real_inner_comm]; exact horth
  rw [spikedColoring_toEuclideanLin_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, horth', mul_zero, add_zero]

private lemma projOrtho_spikedColoring {d : ℕ} (θ : ℝ) {v₀ e : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (horth : ⟪e, v₀⟫ = 0) (z : EuclideanSpace ℝ (Fin d)) :
    projOrtho v₀ e ((Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin z) =
      projOrtho v₀ e z := by
  rw [projOrtho_def, projOrtho_def, inner_spikedColoring_self θ hv₀ z,
    inner_spikedColoring_ortho θ horth z, spikedColoring_toEuclideanLin_apply]
  module

private lemma projOrtho_eq_starProjection {d : ℕ} {v₀ e : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (he : ‖e‖ = 1) (horth : ⟪e, v₀⟫ = 0) (z : EuclideanSpace ℝ (Fin d)) :
    projOrtho v₀ e z =
      (Submodule.span ℝ ({v₀, e} : Set (EuclideanSpace ℝ (Fin d))))ᗮ.starProjection z := by
  set K := (Submodule.span ℝ ({v₀, e} : Set (EuclideanSpace ℝ (Fin d))))ᗮ
  have horth' : ⟪v₀, e⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hmem : projOrtho v₀ e z ∈ K := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    rcases hy with ⟨a, b, rfl⟩
    rw [projOrtho_def, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₀, he, one_pow, horth, horth',
      real_inner_comm v₀ z, real_inner_comm e z]
    ring
  have hdiff : z - projOrtho v₀ e z ∈ Kᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    have heq : z - projOrtho v₀ e z = ⟪z, v₀⟫ • v₀ + ⟪z, e⟫ • e := by
      rw [projOrtho_def]; abel
    rw [heq]
    exact Submodule.mem_span_pair.mpr ⟨⟪z, v₀⟫, ⟪z, e⟫, rfl⟩
  have hzero : K.starProjection (z - projOrtho v₀ e z) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff K).mpr hdiff
  rw [map_sub, sub_eq_zero] at hzero
  calc projOrtho v₀ e z = K.starProjection (projOrtho v₀ e z) :=
        (Submodule.starProjection_eq_self_iff.mpr hmem).symm
    _ = K.starProjection z := hzero.symm

private lemma finrank_ortho_span_pair {d : ℕ} {v₀ e : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (he : ‖e‖ = 1) (horth : ⟪e, v₀⟫ = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({v₀, e} : Set (EuclideanSpace ℝ (Fin d))))ᗮ = d - 2 := by
  have hspan_eq : Module.finrank ℝ (Submodule.span ℝ ({v₀, e} : Set (EuclideanSpace ℝ (Fin d)))) =
      2 := by
    let f : Fin 2 → EuclideanSpace ℝ (Fin d) := ![v₀, e]
    have horth' : ⟪v₀, e⟫ = 0 := by rw [real_inner_comm]; exact horth
    have hon : Orthonormal ℝ f := by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [f, hv₀, he, horth, horth']
    have hrange : Set.range f = ({v₀, e} : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, f,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      tauto
    rw [← hrange, finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
  have hadd := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({v₀, e} : Set (EuclideanSpace ℝ (Fin d))))
  rw [hspan_eq, finrank_euclideanSpace_fin] at hadd
  omega

private lemma measurable_inner_right {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, w⟫ :=
  continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)

private lemma measurable_orthoTriple {d : ℕ} (v₀ e : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪x, v₀⟫, ⟪x, e⟫, ‖projOrtho v₀ e x‖ ^ 2) := by
  have h1 := measurable_inner_right v₀
  have h2 := measurable_inner_right e
  have hp : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ e x := by
    have hEq : (fun x : EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ e x) =
        fun x ↦ x - ⟪x, v₀⟫ • v₀ - ⟪x, e⟫ • e := by
      funext x; exact projOrtho_def v₀ e x
    rw [hEq]
    exact (measurable_id.sub (h1.smul measurable_const)).sub (h2.smul measurable_const)
  exact h1.prodMk (h2.prodMk ((measurable_norm.comp hp).pow_const 2))

private lemma map_inner_stdGaussian_unit {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    (stdGaussian (Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d))))).map
      (fun y : Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d))) ↦
        ⟪(y : EuclideanSpace ℝ (Fin d)), w⟫) = gaussianReal 0 1 := by
  set K := Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d)))
  have hproj : (stdGaussian (EuclideanSpace ℝ (Fin d))).map K.orthogonalProjectionOnto =
      stdGaussian K := K.map_orthogonalProjectionOnto_stdGaussian
  have hmeas_y : Measurable fun y : K ↦ ⟪(y : EuclideanSpace ℝ (Fin d)), w⟫ :=
    (measurable_inner_right w).comp continuous_subtype_val.measurable
  rw [← hproj, Measure.map_map hmeas_y (by fun_prop)]
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ w
  have hcomp : (fun y : K ↦ ⟪(y : EuclideanSpace ℝ (Fin d)), w⟫) ∘ K.orthogonalProjectionOnto =
      (L : EuclideanSpace ℝ (Fin d) → ℝ) := by
    funext z
    simp only [Function.comp_apply, L, innerSL_apply_apply]
    let wK : K := ⟨w, Submodule.subset_span (Set.mem_singleton w)⟩
    have h0 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left wK z
    rw [real_inner_comm]
    exact h0
  rw [hcomp, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  have hLnorm : ‖L‖ = 1 := by
    simp [L, hw]
  rw [hLnorm, one_pow, Real.toNNReal_one]

/-- Deterministic orthogonal component law: for any orthonormal pair $\{v_0, e\}$ in $\mathbb{R}^d$
($d \ge 2$), the map $x \mapsto (\langle x, v_0 \rangle, \langle x, e \rangle,
\|P_{\{v_0, e\}}^\perp x\|^2)$ pushes $\mathcal{N}(0, \theta^2 v_0 v_0^\top + I_d)$ forward to the
product measure $\mathcal{N}(0, \theta^2 + 1) \otimes \mathcal{N}(0, 1) \otimes \chi^2_{d-2}$,
independently of $e$. -/
theorem map_orthoComponents_spikedGaussian {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ e : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1) (he : ‖e‖ = 1) (horth : ⟪e, v₀⟫ = 0) :
    (multivariateGaussian 0 (spikedCov θ v₀)).map
        (fun x ↦ (⟪x, v₀⟫, ⟪x, e⟫, ‖projOrtho v₀ e x‖ ^ 2)) =
      (gaussianReal 0 (spikeVar θ)).prod
        ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))) := by
  let K : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    ![Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin d))),
      Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin d))),
      (Submodule.span ℝ ({v₀, e} : Set (EuclideanSpace ℝ (Fin d))))ᗮ]
  have horth' : ⟪v₀, e⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hK_orth : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rw [Submodule.isOrtho_iff_inner_eq]
      intro x hx y hy
      dsimp only [K, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
      rw [Submodule.mem_span_singleton] at hx hy
      rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth', mul_zero, mul_zero]
    · rw [Submodule.isOrtho_iff_inner_eq]
      intro x hx y hy
      exact (Submodule.mem_orthogonal _ _).mp hy x
        (Submodule.span_mono (by simp) hx)
    · rw [Submodule.isOrtho_iff_inner_eq]
      intro x hx y hy
      dsimp only [K, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
      rw [Submodule.mem_span_singleton] at hx hy
      rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth, mul_zero, mul_zero]
    · exact (hij rfl).elim
    · rw [Submodule.isOrtho_iff_inner_eq]
      intro x hx y hy
      exact (Submodule.mem_orthogonal _ _).mp hy x
        (Submodule.span_mono (by simp) hx)
    · rw [Submodule.isOrtho_iff_inner_eq]
      intro x hx y hy
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hx y
        (Submodule.span_mono (by simp) hy)
    · rw [Submodule.isOrtho_iff_inner_eq]
      intro x hx y hy
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hx y
        (Submodule.span_mono (by simp) hy)
    · exact (hij rfl).elim
  have hT_meas :
      Measurable (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin :=
    (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin
      |>.continuous_of_finiteDimensional.measurable
  rw [spikedGaussian_eq_map_spikedColoring θ hv₀,
    Measure.map_map (measurable_orthoTriple v₀ e) hT_meas]
  let g₀ : K 0 → ℝ := fun y ↦ Real.sqrt (1 + θ ^ 2) * ⟪(y : EuclideanSpace ℝ (Fin d)), v₀⟫
  let g₁ : K 1 → ℝ := fun y ↦ ⟪(y : EuclideanSpace ℝ (Fin d)), e⟫
  let g₂ : K 2 → ℝ := fun y ↦ ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2
  have hmeas₀ : Measurable g₀ :=
    ((measurable_inner_right v₀).comp continuous_subtype_val.measurable).const_mul _
  have hmeas₁ : Measurable g₁ :=
    (measurable_inner_right e).comp continuous_subtype_val.measurable
  have hmeas₂ : Measurable g₂ :=
    (measurable_norm.comp continuous_subtype_val.measurable).pow_const 2
  have hcomp_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪x, v₀⟫, ⟪x, e⟫, ‖projOrtho v₀ e x‖ ^ 2)) ∘
      (Matrix.spikedColoring 1 (θ ^ 2) v₀.ofLp).toEuclideanLin =
      (fun p : (i : Fin 3) → K i ↦ (g₀ (p 0), g₁ (p 1), g₂ (p 2))) ∘
        (fun z i ↦ (K i).orthogonalProjectionOnto z) := by
    funext z
    simp only [Function.comp_apply, g₀, g₁, g₂]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [inner_spikedColoring_self θ hv₀ z]
      congr 1
      let v₀K : K 0 := ⟨v₀, Submodule.subset_span (Set.mem_singleton v₀)⟩
      have h0 : ⟪v₀, ((K 0).orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin d))⟫ = ⟪v₀, z⟫ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v₀K z
      rw [real_inner_comm v₀ z, ← h0, real_inner_comm]
    · dsimp only
      rw [inner_spikedColoring_ortho θ horth z]
      let eK : K 1 := ⟨e, Submodule.subset_span (Set.mem_singleton e)⟩
      have h1 : ⟪e, ((K 1).orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin d))⟫ = ⟪e, z⟫ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left eK z
      rw [real_inner_comm e z, ← h1, real_inner_comm]
    · dsimp only
      rw [projOrtho_spikedColoring θ hv₀ horth z, projOrtho_eq_starProjection hv₀ he horth z]
      rfl
  have hmeas_g : Measurable (fun p : (i : Fin 3) → K i ↦ (g₀ (p 0), g₁ (p 1), g₂ (p 2))) :=
    (hmeas₀.comp (measurable_pi_apply 0)).prodMk
      ((hmeas₁.comp (measurable_pi_apply 1)).prodMk (hmeas₂.comp (measurable_pi_apply 2)))
  have hmeas_proj : Measurable (fun z (i : Fin 3) ↦ (K i).orthogonalProjectionOnto z) :=
    Measurable.of_eval fun i ↦ (K i).orthogonalProjectionOnto.continuous.measurable
  rw [hcomp_eq, ← Measure.map_map hmeas_g hmeas_proj,
    TauCeti.Probability.map_orthogonalProjectionOnto_stdGaussian_pi K hK_orth]
  have hpi_map : (Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)).map
      (fun p : (i : Fin 3) → K i ↦ (g₀ (p 0), g₁ (p 1), g₂ (p 2))) =
      ((stdGaussian (K 0)).map g₀).prod
        (((stdGaussian (K 1)).map g₁).prod ((stdGaussian (K 2)).map g₂)) := by
    let f : (i : Fin 3) → K i → ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => g₀
      | ⟨1, _⟩ => g₁
      | ⟨2, _⟩ => g₂
    have hf_meas : ∀ i : Fin 3, Measurable (f i) := by
      intro i; fin_cases i
      · exact hmeas₀
      · exact hmeas₁
      · exact hmeas₂
    have h_iindep : iIndepFun (fun i (p : (j : Fin 3) → K j) ↦ f i (p i))
        (Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)) :=
      iIndepFun_pi fun i ↦ (hf_meas i).aemeasurable
    have hind_0_12 : IndepFun (fun p : (j : Fin 3) → K j ↦ g₀ (p 0))
        (fun p : (j : Fin 3) → K j ↦ (g₁ (p 1), g₂ (p 2)))
        (Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)) :=
      (h_iindep.indepFun_prodMk
        (fun i ↦ (hf_meas i).comp (measurable_pi_apply i)) (1 : Fin 3) (2 : Fin 3) (0 : Fin 3)
        (by decide) (by decide)).symm
    have hind_1_2 : IndepFun (fun p : (j : Fin 3) → K j ↦ g₁ (p 1))
        (fun p : (j : Fin 3) → K j ↦ g₂ (p 2))
        (Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)) :=
      h_iindep.indepFun (by decide : (1 : Fin 3) ≠ 2)
    have hmap012 : (Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)).map
        (fun p : (i : Fin 3) → K i ↦ (g₀ (p 0), g₁ (p 1), g₂ (p 2))) =
        ((Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)).map (fun p ↦ g₀ (p 0))).prod
          ((Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)).map (fun p ↦ (g₁ (p 1), g₂ (p 2)))) :=
      hind_0_12.map_prod_eq_prod_map_map
        (hmeas₀.comp (measurable_pi_apply 0)).aemeasurable
        ((hmeas₁.comp (measurable_pi_apply 1)).prodMk
          (hmeas₂.comp (measurable_pi_apply 2))).aemeasurable
    have hmap12 : (Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)).map
        (fun p : (i : Fin 3) → K i ↦ (g₁ (p 1), g₂ (p 2))) =
        ((Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)).map (fun p ↦ g₁ (p 1))).prod
          ((Measure.pi fun i : Fin 3 ↦ stdGaussian (K i)).map (fun p ↦ g₂ (p 2))) :=
      hind_1_2.map_prod_eq_prod_map_map
        (hmeas₁.comp (measurable_pi_apply 1)).aemeasurable
        (hmeas₂.comp (measurable_pi_apply 2)).aemeasurable
    have heval (i : Fin 3) (h : K i → ℝ) (hm : Measurable h) :
        (Measure.pi fun j : Fin 3 ↦ stdGaussian (K j)).map (fun p ↦ h (p i)) =
          (stdGaussian (K i)).map h := by
      rw [← (measurePreserving_eval (fun j : Fin 3 ↦ stdGaussian (K j)) i).map_eq,
        Measure.map_map hm (measurable_pi_apply i)]
      rfl
    rw [hmap012, hmap12, heval 0 g₀ hmeas₀, heval 1 g₁ hmeas₁, heval 2 g₂ hmeas₂]
  rw [hpi_map]
  have hlaw0 : (stdGaussian (K 0)).map g₀ = gaussianReal 0 (spikeVar θ) := by
    have hg0 : g₀ = (fun t : ℝ ↦ Real.sqrt (1 + θ ^ 2) * t) ∘
        (fun y : K 0 ↦ ⟪(y : EuclideanSpace ℝ (Fin d)), v₀⟫) := rfl
    have hinner_meas : Measurable fun y : K 0 ↦ ⟪(y : EuclideanSpace ℝ (Fin d)), v₀⟫ :=
      (measurable_inner_right v₀).comp continuous_subtype_val.measurable
    have hunit0 : (stdGaussian (K 0)).map (fun y : K 0 ↦ ⟪(y : EuclideanSpace ℝ (Fin d)), v₀⟫) =
        gaussianReal 0 1 := map_inner_stdGaussian_unit hv₀
    rw [hg0, ← Measure.map_map (measurable_const_mul (Real.sqrt (1 + θ ^ 2))) hinner_meas,
      hunit0, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp only [coe_spikeVar, NNReal.coe_mk, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + θ ^ 2)]
    ring
  have hlaw1 : (stdGaussian (K 1)).map g₁ = gaussianReal 0 1 :=
    map_inner_stdGaussian_unit he
  have hlaw2 : (stdGaussian (K 2)).map g₂ =
      TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2) := by
    have hnorm := TauCeti.Probability.stdGaussian_map_norm_sq (K 2)
    have hdim : (Module.finrank ℝ (K 2) : ℝ) = (d : ℝ) - 2 := by
      change (Module.finrank ℝ (Submodule.span ℝ ({v₀, e} : Set (EuclideanSpace ℝ (Fin d))))ᗮ :
        ℝ) = (d : ℝ) - 2
      rw [finrank_ortho_span_pair hv₀ he horth, Nat.cast_sub hd, Nat.cast_ofNat]
    simpa [g₂, hdim] using hnorm
  rw [hlaw0, hlaw1, hlaw2]

/-! ### 2. Independence of $X_k$ from the Streaming Filtration $\mathcal{F}_k$ -/

/-- Sample $X_k$ is independent of the streaming filtration
$\mathcal{F}_k = \sigma(\hat v_0, X_0, \dots, X_{k-1})$. -/
theorem indep_streamingFiltration_sample {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P) (k : ℕ) :
    Indep (streamingFiltration vHat₀ X hvHat₀_meas hX_meas k)
      (MeasurableSpace.comap (X k) inferInstance) P := by
  let Y : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      (Fin k → EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (vHat₀ ω, fun j : Fin k ↦ X j.1 ω)
  have hY_meas : Measurable Y :=
    hvHat₀_meas.prodMk (Measurable.of_eval fun j : Fin k ↦ hX_meas j.1)
  have hF_le : streamingFiltration vHat₀ X hvHat₀_meas hX_meas k ≤
      MeasurableSpace.comap Y inferInstance := by
    rw [streamingFiltration_apply]
    have haux : ∀ m ≤ k, streamingSigma vHat₀ X m ≤ MeasurableSpace.comap Y inferInstance := by
      intro m hm
      induction m with
      | zero =>
        have h0 : streamingSigma vHat₀ X 0 = MeasurableSpace.comap vHat₀ inferInstance := rfl
        rw [h0, ← measurable_iff_comap_le]
        have : vHat₀ = Prod.fst ∘ Y := rfl
        rw [this]
        exact measurable_fst.comp (Measurable.of_comap_le le_rfl)
      | succ m ih =>
        have hs : streamingSigma vHat₀ X (m + 1) =
            streamingSigma vHat₀ X m ⊔ MeasurableSpace.comap (X m) inferInstance := rfl
        rw [hs]
        refine sup_le (ih (Nat.le_of_succ_le hm)) ?_
        rw [← measurable_iff_comap_le]
        have : X m = (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
            (Fin k → EuclideanSpace ℝ (Fin d)) ↦ p.2 ⟨m, hm⟩) ∘ Y := rfl
        rw [this]
        exact ((measurable_pi_apply (⟨m, hm⟩ : Fin k)).comp measurable_snd).comp
          (Measurable.of_comap_le le_rfl)
    exact haux k le_rfl
  suffices hYX : IndepFun Y (X k) P by
    exact indep_of_indep_of_le_left ((IndepFun_iff_Indep Y (X k) P).mp hYX) hF_le
  have hX_past_indep : IndepFun (fun ω (j : Fin k) ↦ X j.1 ω) (X k) P := by
    have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
    have hfin := hX_indep.indepFun_finset (Finset.range k) ({k} : Finset ℕ) hdisj hX_meas
    let φ : (↥(Finset.range k) → EuclideanSpace ℝ (Fin d)) → (Fin k → EuclideanSpace ℝ (Fin d)) :=
      fun f j ↦ f ⟨j.1, Finset.mem_range.mpr j.2⟩
    let ψ : (↥({k} : Finset ℕ) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
    have hφ : Measurable φ :=
      Measurable.of_eval fun j : Fin k ↦
        measurable_pi_apply (⟨j.1, Finset.mem_range.mpr j.2⟩ : ↥(Finset.range k))
    have hψ : Measurable ψ :=
      measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ↥({k} : Finset ℕ))
    exact hfin.comp hφ hψ
  have hv₀_indep_pair : IndepFun vHat₀ (fun ω ↦ (fun j : Fin k ↦ X j.1 ω, X k ω)) P := by
    let ψ : (ℕ → EuclideanSpace ℝ (Fin d)) →
        (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
      fun f ↦ (fun j : Fin k ↦ f j.1, f k)
    have hψ : Measurable ψ :=
      (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.1).prodMk (measurable_pi_apply k)
    exact hv₀_indep.comp measurable_id hψ
  have hv₀_indep_past : IndepFun vHat₀ (fun ω (j : Fin k) ↦ X j.1 ω) P :=
    hv₀_indep_pair.comp measurable_id measurable_fst
  rw [IndepFun_iff_Indep]
  let p₁ : Set (Set Ω) :=
    Set.image (fun s ↦ Y ⁻¹' s)
      (Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t})
  let p₂ : Set (Set Ω) :=
    Set.image (fun s ↦ X k ⁻¹' s) {s : Set (EuclideanSpace ℝ (Fin d)) | MeasurableSet s}
  have hp₁ : IsPiSystem p₁ := isPiSystem_prod.comap Y
  have hp₂ : IsPiSystem p₂ := by
    rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ _
    have hC₁' : MeasurableSet C₁ := hC₁
    have hC₂' : MeasurableSet C₂ := hC₂
    exact ⟨C₁ ∩ C₂, hC₁'.inter hC₂', rfl⟩
  have hgen₁ : MeasurableSpace.comap Y inferInstance = MeasurableSpace.generateFrom p₁ := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have hgen₂ : MeasurableSpace.comap (X k) inferInstance = MeasurableSpace.generateFrom p₂ := by
    rw [← MeasurableSpace.generateFrom_measurableSet (α := EuclideanSpace ℝ (Fin d)),
      MeasurableSpace.comap_generateFrom]
  refine IndepSets.indep hY_meas.comap_le (hX_meas k).comap_le hp₁ hp₂ hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩ ⟨C, hC, rfl⟩
  dsimp only
  have hpre : Y ⁻¹' (A ×ˢ B) = vHat₀ ⁻¹' A ∩ (fun ω (j : Fin k) ↦ X j.1 ω) ⁻¹' B := rfl
  have hpre_pair : (fun ω (j : Fin k) ↦ X j.1 ω) ⁻¹' B ∩ X k ⁻¹' C =
      (fun ω ↦ (fun j : Fin k ↦ X j.1 ω, X k ω)) ⁻¹' (B ×ˢ C) := rfl
  rw [hpre, Set.inter_assoc, hpre_pair,
    hv₀_indep_pair.measure_inter_preimage_eq_mul A (B ×ˢ C) hA (hB.prod hC),
    ← hpre_pair, hX_past_indep.measure_inter_preimage_eq_mul B C hB hC,
    ← mul_assoc, ← hv₀_indep_past.measure_inter_preimage_eq_mul A B hA hB]

/-! ### 3. Joint Component Independence (`lemma:Xk_components_indep`) -/

/-- The canonical joint law of $(A_k, C_k, \|D_k\|^2)$:
$\mathcal{N}(0, \theta^2 + 1) \otimes \mathcal{N}(0, 1) \otimes \chi^2_{d-2}$. -/
noncomputable def orthoComponentLaw (d : ℕ) (θ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal 0 (spikeVar θ)).prod
    ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)))

theorem orthoComponentLaw_def (d : ℕ) (θ : ℝ) :
    orthoComponentLaw d θ =
      (gaussianReal 0 (spikeVar θ)).prod
        ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))) := by rfl

private lemma isProbabilityMeasure_chiSquared_sub_two {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith)

private lemma isProbabilityMeasure_orthoComponentLaw {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    IsProbabilityMeasure (orthoComponentLaw d θ) := by
  rw [orthoComponentLaw_def]
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  infer_instance

/-- Joint formalization of `lemma:Xk_components_indep`: for any $\mathcal{F}_k$-measurable unit
vector $u$, the triple $(A_k, C_k, \|D_k\|^2)$ is independent of $\mathcal{F}_k$ and has exact
product law $\mathcal{N}(0, \theta^2 + 1) \otimes \mathcal{N}(0, 1) \otimes \chi^2_{d-2}$. -/
theorem lemma_Xk_components_indep_joint {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    Indep (streamingFiltration vHat₀ X hvHat₀_meas hX_meas k)
        (MeasurableSpace.comap
          (fun ω ↦ (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
            ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2)) inferInstance) P ∧
      HasLaw
        (fun ω ↦ (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
          ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2))
        (orthoComponentLaw d θ) P := by
  let T : Ω → ℝ × ℝ × ℝ :=
    fun ω ↦ (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
      ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2)
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d) →
      ℝ × ℝ × ℝ :=
    fun p ↦ (⟪p.2, v₀⟫, ⟪p.2, orthoUnitVec hd v₀ p.1⟫,
      ‖projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2‖ ^ 2)
  have hΦ_meas : Measurable Φ := by
    have h1 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, v₀⟫ :=
      (measurable_inner_right v₀).comp measurable_snd
    have he : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ orthoUnitVec hd v₀ p.1 :=
      (measurable_orthoUnitVec hd v₀).comp measurable_fst
    have h2 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, orthoUnitVec hd v₀ p.1⟫ :=
      continuous_inner.measurable.comp (measurable_snd.prodMk he)
    have hproj : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2 := by
      have hEq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
          EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2) =
          fun p ↦ p.2 - ⟪p.2, v₀⟫ • v₀ - ⟪p.2, orthoUnitVec hd v₀ p.1⟫ •
            orthoUnitVec hd v₀ p.1 := by
        funext p; exact projOrtho_def v₀ (orthoUnitVec hd v₀ p.1) p.2
      rw [hEq]
      exact (measurable_snd.sub (h1.smul measurable_const)).sub (h2.smul he)
    exact h1.prodMk (h2.prodMk ((measurable_norm.comp hproj).pow_const 2))
  have hu_meas : Measurable u :=
    hu.mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le k) le_rfl
  have hT_meas : Measurable T := hΦ_meas.comp (hu_meas.prodMk (hX_meas k))
  have hInd_FX : Indep (streamingFiltration vHat₀ X hvHat₀_meas hX_meas k)
      (MeasurableSpace.comap (X k) inferInstance) P :=
    indep_streamingFiltration_sample hvHat₀_meas hX_meas hX_indep hv₀_indep k
  have hslice (s : Set Ω)
      (hs : MeasurableSet[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] s)
      (B : Set (ℝ × ℝ × ℝ)) (hB : MeasurableSet B) :
      P (s ∩ T ⁻¹' B) = P s * orthoComponentLaw d θ B := by
    let Z : Ω → Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      fun ω ↦ (by classical exact decide (ω ∈ s), u ω)
    have hZ_F : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z := by
      have hbool : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k]
          (fun ω ↦ by classical exact decide (ω ∈ s)) := by
        intro A _
        classical
        have hEq : (fun ω ↦ decide (ω ∈ s)) ⁻¹' A =
            (if true ∈ A then s else ∅) ∪ (if false ∈ A then sᶜ else ∅) := by
          ext ω
          by_cases hω : ω ∈ s <;> simp [hω]
        rw [hEq]
        refine @MeasurableSet.union Ω (streamingFiltration vHat₀ X hvHat₀_meas hX_meas k) _ _ ?_ ?_
        · split_ifs
          · exact hs
          · exact @MeasurableSet.empty Ω (streamingFiltration vHat₀ X hvHat₀_meas hX_meas k)
        · split_ifs
          · exact hs.compl
          · exact @MeasurableSet.empty Ω (streamingFiltration vHat₀ X hvHat₀_meas hX_meas k)
      exact hbool.prodMk hu
    have hZ_meas : Measurable Z :=
      hZ_F.mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le k) le_rfl
    have hZX_indep : IndepFun Z (X k) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left hInd_FX hZ_F.comap_le
    let E : Set ((Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ×
        EuclideanSpace ℝ (Fin d)) :=
      {q | q.1.1 = true ∧ Φ (q.1.2, q.2) ∈ B}
    have hE_meas : MeasurableSet E := by
      have hE1 : MeasurableSet
          {q : (Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ×
            EuclideanSpace ℝ (Fin d) | q.1.1 = true} :=
        (MeasurableSet.singleton true).preimage (measurable_fst.comp measurable_fst)
      have hE2 : MeasurableSet
          {q : (Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ×
            EuclideanSpace ℝ (Fin d) | Φ (q.1.2, q.2) ∈ B} :=
        hB.preimage (hΦ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hE1.inter hE2
    have hpre : s ∩ T ⁻¹' B = (fun ω ↦ (Z ω, X k ω)) ⁻¹' E := by
      ext ω
      classical
      simp [E, Z, T, Φ]
    rw [hpre, ← Measure.map_apply (hZ_meas.prodMk (hX_meas k)) hE_meas,
      hZX_indep.map_prod_eq_prod_map_map hZ_meas.aemeasurable (hX_meas k).aemeasurable,
      hXk_law.map_eq, Measure.prod_apply hE_meas]
    have hinner : ∀ z : Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (multivariateGaussian 0 (spikedCov θ v₀)) (Prod.mk z ⁻¹' E) =
          if z.1 = true then orthoComponentLaw d θ B else 0 := by
      intro z
      cases hzb : z.1 with
      | false =>
        have hempty : Prod.mk z ⁻¹' E = ∅ := by ext x; simp [E, hzb]
        simp [hempty]
      | true =>
        have hsec : Prod.mk z ⁻¹' E =
            (fun x ↦ (⟪x, v₀⟫, ⟪x, orthoUnitVec hd v₀ z.2⟫,
              ‖projOrtho v₀ (orthoUnitVec hd v₀ z.2) x‖ ^ 2)) ⁻¹' B := by
          ext x; simp [E, Φ, hzb]
        rw [ite_eq_left rfl, hsec,
          ← Measure.map_apply (measurable_orthoTriple v₀ (orthoUnitVec hd v₀ z.2)) hB,
          map_orthoComponents_spikedGaussian hd θ hv₀ (norm_orthoUnitVec hd v₀ z.2)
            (inner_orthoUnitVec_eq_zero hd hv₀ z.2), orthoComponentLaw_def]
    simp_rw [hinner]
    have hset_true : MeasurableSet {z : Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        z.1 = true} :=
      (MeasurableSet.singleton true).preimage measurable_fst
    have hite_eq : (fun z : Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        if z.1 = true then orthoComponentLaw d θ B else 0) =
        {z | z.1 = true}.indicator (fun _ ↦ orthoComponentLaw d θ B) := by
      funext z; by_cases hz : z.1 = true <;> simp [hz]
    rw [hite_eq, lintegral_indicator hset_true, lintegral_const,
      Measure.restrict_apply_univ, Measure.map_apply hZ_meas hset_true]
    have hZpre : Z ⁻¹' {z | z.1 = true} = s := by
      ext ω; classical simp [Z]
    rw [hZpre, mul_comm]
  have hlaw : HasLaw T (orthoComponentLaw d θ) P := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hT_meas hB]
    have huniv := hslice Set.univ MeasurableSet.univ B hB
    simpa [measure_univ] using huniv
  refine ⟨?_, hlaw⟩
  rw [Indep_iff]
  rintro s _ hs ⟨B, hB, rfl⟩
  rw [hslice s hs B hB, ← hlaw.map_eq, Measure.map_apply hT_meas hB]

private lemma hasLaw_orthoComponentLaw_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {T : Ω → ℝ × ℝ × ℝ} (hT : HasLaw T (orthoComponentLaw d θ) P) :
    HasLaw (fun ω ↦ (T ω).1) (gaussianReal 0 (spikeVar θ)) P := by
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  let ν := (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))
  exact (measurePreserving_fst (μ := gaussianReal 0 (spikeVar θ)) (ν := ν)).fun_comp_hasLaw hT

private lemma hasLaw_orthoComponentLaw_snd_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {T : Ω → ℝ × ℝ × ℝ} (hT : HasLaw T (orthoComponentLaw d θ) P) :
    HasLaw (fun ω ↦ (T ω).2.1) (gaussianReal 0 1) P := by
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  let ν := (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))
  have h23 := (measurePreserving_snd (μ := gaussianReal 0 (spikeVar θ)) (ν := ν)).fun_comp_hasLaw
    hT
  exact (measurePreserving_fst (μ := gaussianReal 0 1)
    (ν := TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))).fun_comp_hasLaw h23

private lemma hasLaw_orthoComponentLaw_snd_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {T : Ω → ℝ × ℝ × ℝ} (hT : HasLaw T (orthoComponentLaw d θ) P) :
    HasLaw (fun ω ↦ (T ω).2.2) (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) P := by
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  let ν := (gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))
  have h23 := (measurePreserving_snd (μ := gaussianReal 0 (spikeVar θ)) (ν := ν)).fun_comp_hasLaw
    hT
  exact (measurePreserving_snd (μ := gaussianReal 0 1)
    (ν := TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))).fun_comp_hasLaw h23

/-- Marginal law of $A_k = \langle X_k, v_0 \rangle$: $A_k \sim \mathcal{N}(0, \theta^2 + 1)$. -/
theorem hasLaw_compA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    HasLaw (fun ω ↦ ⟪X k ω, v₀⟫) (gaussianReal 0 (spikeVar θ)) P :=
  hasLaw_orthoComponentLaw_fst hd θ
    (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu).2

/-- Marginal law of $C_k = \langle X_k, e(u) \rangle$: $C_k \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_compC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    HasLaw (fun ω ↦ ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫) (gaussianReal 0 1) P :=
  hasLaw_orthoComponentLaw_snd_fst hd θ
    (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu).2

/-- Marginal law of $\|D_k\|^2$: $\|D_k\|^2 \sim \chi^2_{d-2}$. -/
theorem hasLaw_compD_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    HasLaw (fun ω ↦ ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) P :=
  hasLaw_orthoComponentLaw_snd_snd hd θ
    (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu).2

/-- Mutual independence of $(A_k, C_k, \|D_k\|^2)$ as a `Fin 3`-indexed family. -/
theorem iIndepFun_compA_compC_compD {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    iIndepFun
      (fun (i : Fin 3) ω ↦
        match i with
        | ⟨0, _⟩ => ⟪X k ω, v₀⟫
        | ⟨1, _⟩ => ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫
        | ⟨2, _⟩ => ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2) P := by
  have hjoint := (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep
    hv₀_indep hXk_law hu).2
  have hA := hasLaw_orthoComponentLaw_fst hd θ hjoint
  have hC := hasLaw_orthoComponentLaw_snd_fst hd θ hjoint
  have hD := hasLaw_orthoComponentLaw_snd_snd hd θ hjoint
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  let μs : Fin 3 → Measure ℝ :=
    ![gaussianReal 0 (spikeVar θ), gaussianReal 0 1,
      TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)]
  have hμ_prob : ∀ i : Fin 3, IsProbabilityMeasure (μs i) := by
    intro i; fin_cases i <;> dsimp [μs] <;> infer_instance
  let F : Fin 3 → Ω → ℝ := fun i ω ↦
    match i with
    | ⟨0, _⟩ => ⟪X k ω, v₀⟫
    | ⟨1, _⟩ => ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫
    | ⟨2, _⟩ => ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2
  have hF_law : ∀ i : Fin 3, HasLaw (F i) (μs i) P := by
    intro i; fin_cases i
    · exact hA
    · exact hC
    · exact hD
  rw [iIndepFun_iff_hasLaw_pi_pi hF_law]
  let ψ : ℝ × ℝ × ℝ → (Fin 3 → ℝ) := fun p i ↦
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  have hψ_meas : Measurable ψ := by
    refine Measurable.of_eval fun i : Fin 3 ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hψ_law : HasLaw ψ (Measure.pi μs) (orthoComponentLaw d θ) := by
    refine ⟨hψ_meas.aemeasurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hψ_meas (MeasurableSet.univ_pi hs), orthoComponentLaw_def]
    have hpre : ψ ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0, h1, h2⟩ i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
    rfl
  exact hψ_law.fun_comp hjoint

/-- Pairwise independence of $A_k$ and $C_k$. -/
theorem indepFun_compA_compC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    IndepFun (fun ω ↦ ⟪X k ω, v₀⟫) (fun ω ↦ ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫) P :=
  (iIndepFun_compA_compC_compD hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu).indepFun
    (by decide : (0 : Fin 3) ≠ 1)

/-- Pairwise independence of $A_k$ and $\|D_k\|^2$. -/
theorem indepFun_compA_compD {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    IndepFun (fun ω ↦ ⟪X k ω, v₀⟫)
      (fun ω ↦ ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2) P :=
  (iIndepFun_compA_compC_compD hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu).indepFun
    (by decide : (0 : Fin 3) ≠ 2)

/-- Pairwise independence of $C_k$ and $\|D_k\|^2$. -/
theorem indepFun_compC_compD {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u) :
    IndepFun (fun ω ↦ ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫)
      (fun ω ↦ ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2) P :=
  (iIndepFun_compA_compC_compD hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu).indepFun
    (by decide : (1 : Fin 3) ≠ 2)

/-- Any $\mathcal{F}_k$-measurable random variable $Z$ is independent of the triple
$(A_k, C_k, \|D_k\|^2)$. -/
theorem indepFun_past_triple {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u)
    {Z : Ω → β} (hZ : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z) :
    IndepFun Z
      (fun ω ↦ (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
        ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2)) P := by
  have hInd := (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep
    hv₀_indep hXk_law hu).1
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left hInd hZ.comap_le

/-! ### 4. Simplified Martingale Sequence (i.i.d., Moments, Independence from $\rho_0$) -/

/-- The canonical law of a single simplified martingale increment
$\tilde M_k = \delta A_k C_k$ where $A_k \sim \mathcal{N}(0, \theta^2 + 1)$ and
$C_k \sim \mathcal{N}(0, 1)$ are independent. -/
noncomputable def simplifiedMartingaleLaw (θ δ : ℝ) : Measure ℝ :=
  ((gaussianReal 0 (spikeVar θ)).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦ δ * p.1 * p.2)

theorem simplifiedMartingaleLaw_def (θ δ : ℝ) :
    simplifiedMartingaleLaw θ δ =
      ((gaussianReal 0 (spikeVar θ)).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ δ * p.1 * p.2) := by rfl

private lemma isProbabilityMeasure_simplifiedMartingaleLaw (θ δ : ℝ) :
    IsProbabilityMeasure (simplifiedMartingaleLaw θ δ) := by
  rw [simplifiedMartingaleLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma measurable_simplifiedMartingale_step {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 2 ≤ d) (δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    {u : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ k, Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] (u k))
    (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫) := by
  have hXk : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)] (X k) :=
    measurable_sample_streamingFiltration vHat₀ X hvHat₀_meas hX_meas (Nat.lt_succ_self k)
  have huk : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)] (u k) :=
    (hu k).mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).mono (Nat.le_succ k)) le_rfl
  have hA : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ ⟪X k ω, v₀⟫) :=
    (measurable_inner_right v₀).comp hXk
  have hC : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫) :=
    continuous_inner.measurable.comp (hXk.prodMk ((measurable_orthoUnitVec hd v₀).comp huk))
  exact (hA.const_mul δ).mul hC

/-- Independence of the simplified martingale sequence $\tilde M_k = \delta A_k C_k$ from $\rho_0$
and mutual independence of $(\tilde M_0, \dots, \tilde M_{n-1})$ for every $n \in \mathbb{N}$. -/
theorem iIndepFun_simplifiedMartingale_with_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    (hX_law : ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ k, Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] (u k)) (n : ℕ) :
    IndepFun (fun ω ↦ ⟪(vHat₀ ω : EuclideanSpace ℝ (Fin d)), v₀⟫)
        (fun ω (j : Fin n) ↦
          δ * ⟪X j.1 ω, v₀⟫ * ⟪X j.1 ω, orthoUnitVec hd v₀ (u j.1 ω)⟫) P ∧
      iIndepFun
        ((Finset.range n).restrict
          (fun k ω ↦ δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫)) P := by
  let M : ℕ → Ω → ℝ := fun k ω ↦ δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫
  let ρ₀ : Ω → ℝ := fun ω ↦ ⟪(vHat₀ ω : EuclideanSpace ℝ (Fin d)), v₀⟫
  have _ : IsProbabilityMeasure (simplifiedMartingaleLaw θ δ) :=
    isProbabilityMeasure_simplifiedMartingaleLaw θ δ
  have hρ₀_F : ∀ k, Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] ρ₀ := fun k ↦
    (measurable_inner_right v₀).comp
      (continuous_subtype_val.measurable.comp
        (measurable_vHat₀_streamingFiltration vHat₀ X hvHat₀_meas hX_meas k))
  have hρ₀_meas : Measurable ρ₀ :=
    (hρ₀_F 0).mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le 0) le_rfl
  have _ : IsProbabilityMeasure (P.map ρ₀) :=
    (Measure.isProbabilityMeasure_map_iff hρ₀_meas.aemeasurable).mpr inferInstance
  have hM_law : ∀ k, HasLaw (M k) (simplifiedMartingaleLaw θ δ) P := by
    intro k
    have hjoint := (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep
      hv₀_indep (hX_law k) (hu k)).2
    have hproj : HasLaw (fun ω ↦ (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫))
        ((gaussianReal 0 (spikeVar θ)).prod (gaussianReal 0 1)) P := by
      have _ := isProbabilityMeasure_chiSquared_sub_two hd
      have hpair : (orthoComponentLaw d θ).map (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) =
          (gaussianReal 0 (spikeVar θ)).prod (gaussianReal 0 1) := by
        rw [orthoComponentLaw_def]
        symm
        refine Measure.prod_eq fun A B hA hB ↦ ?_
        rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
        have hpre : (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) ⁻¹' (A ×ˢ B) =
            A ×ˢ (B ×ˢ Set.univ) := by ext ⟨a, b, c⟩; simp
        rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
      exact (HasLaw.mk (by fun_prop) hpair).fun_comp hjoint
    have hmul_meas : Measurable fun p : ℝ × ℝ ↦ δ * p.1 * p.2 :=
      (measurable_fst.const_mul δ).mul measurable_snd
    exact (HasLaw.mk hmul_meas.aemeasurable rfl).fun_comp hproj
  have h_joint_law : ∀ m : ℕ,
      HasLaw (fun ω ↦ (ρ₀ ω, fun j : Fin m ↦ M j.1 ω))
        ((P.map ρ₀).prod (Measure.pi fun _ : Fin m ↦ simplifiedMartingaleLaw θ δ)) P := by
    intro m
    induction m with
    | zero =>
      have h0_meas : Measurable (fun ω ↦ (ρ₀ ω, fun j : Fin 0 ↦ M j.1 ω)) :=
        hρ₀_meas.prodMk (Measurable.of_eval fun j : Fin 0 ↦ Fin.elim0 j)
      refine ⟨h0_meas.aemeasurable, ?_⟩
      symm
      refine Measure.prod_eq fun A B hA hB ↦ ?_
      rw [Measure.map_apply h0_meas (hA.prod hB), Measure.map_apply hρ₀_meas hA]
      by_cases hmem : Fin.elim0 ∈ B
      · have hB_eq : B = Set.univ := by
          ext f; simp only [Set.mem_univ, iff_true]
          have : f = Fin.elim0 := funext fun j ↦ Fin.elim0 j
          rwa [this]
        have hpre : (fun ω ↦ (ρ₀ ω, fun j : Fin 0 ↦ M j.1 ω)) ⁻¹' (A ×ˢ B) = ρ₀ ⁻¹' A := by
          ext ω; simp [hB_eq]
        rw [hpre, hB_eq, measure_univ, mul_one]
      · have hB_eq : B = ∅ := by
          ext f; simp only [Set.mem_empty_iff_false, iff_false]
          intro hf
          have : f = Fin.elim0 := funext fun j ↦ Fin.elim0 j
          exact hmem (this ▸ hf)
        simp [hB_eq]
    | succ m ih =>
      have hZ_F : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas m]
          (fun ω ↦ (ρ₀ ω, fun j : Fin m ↦ M j.1 ω)) := by
        refine (hρ₀_F m).prodMk
          (@Measurable.of_eval _ _ _ (streamingFiltration vHat₀ X hvHat₀_meas hX_meas m) _ _
            fun j : Fin m ↦ ?_)
        exact (measurable_simplifiedMartingale_step hd δ v₀ hvHat₀_meas hX_meas hu j.1).mono
          ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).mono j.2) le_rfl
      have hind_step : IndepFun (fun ω ↦ (ρ₀ ω, fun j : Fin m ↦ M j.1 ω)) (M m) P := by
        have htri := indepFun_past_triple hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
          (hX_law m) (hu m) hZ_F
        exact htri.comp measurable_id (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ δ * p.1 * p.2.1)
      have hpair_law : HasLaw (fun ω ↦ ((ρ₀ ω, fun j : Fin m ↦ M j.1 ω), M m ω))
          (((P.map ρ₀).prod (Measure.pi fun _ : Fin m ↦ simplifiedMartingaleLaw θ δ)).prod
            (simplifiedMartingaleLaw θ δ)) P :=
        hind_step.hasLaw_prod ih (hM_law m)
      let snocR : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) :=
        fun q ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2
      have hsnoc_meas : Measurable snocR := by
        refine Measurable.of_eval fun j : Fin (m + 1) ↦ ?_
        refine Fin.lastCases ?_ ?_ j
        · simpa only [snocR, Fin.snoc_last] using measurable_snd
        · intro i
          simpa only [snocR, Fin.snoc_castSucc, Function.comp_def] using
            (measurable_pi_apply i).comp measurable_fst
      let e : (ℝ × (Fin m → ℝ)) × ℝ → ℝ × (Fin (m + 1) → ℝ) :=
        fun p ↦ (p.1.1, snocR (p.1.2, p.2))
      have he_meas : Measurable e :=
        (measurable_fst.comp measurable_fst).prodMk
          (hsnoc_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have he_law : HasLaw e
          ((P.map ρ₀).prod (Measure.pi fun _ : Fin (m + 1) ↦ simplifiedMartingaleLaw θ δ))
          (((P.map ρ₀).prod (Measure.pi fun _ : Fin m ↦ simplifiedMartingaleLaw θ δ)).prod
            (simplifiedMartingaleLaw θ δ)) := by
        refine ⟨he_meas.aemeasurable, ?_⟩
        symm
        refine Measure.prod_eq fun A B hA hB ↦ ?_
        have hpi_snoc : ((Measure.pi fun _ : Fin m ↦ simplifiedMartingaleLaw θ δ).prod
            (simplifiedMartingaleLaw θ δ)).map snocR =
            Measure.pi fun _ : Fin (m + 1) ↦ simplifiedMartingaleLaw θ δ := by
          symm
          refine Measure.pi_eq fun s hs ↦ ?_
          rw [Measure.map_apply hsnoc_meas (MeasurableSet.univ_pi hs)]
          have hpre : snocR ⁻¹' Set.univ.pi s =
              (Set.univ.pi fun i : Fin m ↦ s i.castSucc) ×ˢ s (Fin.last m) := by
            ext ⟨f, x⟩
            simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, snocR]
            constructor
            · intro h
              refine ⟨fun i ↦ ?_, ?_⟩
              · simpa only [Fin.snoc_castSucc] using h i.castSucc
              · simpa only [Fin.snoc_last] using h (Fin.last m)
            · rintro ⟨h1, h2⟩ j
              refine Fin.lastCases ?_ ?_ j
              · simpa only [Fin.snoc_last] using h2
              · intro i
                simpa only [Fin.snoc_castSucc] using h1 i
          rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
        rw [Measure.map_apply he_meas (hA.prod hB), ← hpi_snoc,
          Measure.map_apply hsnoc_meas hB]
        let S : Set ((Fin m → ℝ) × ℝ) := snocR ⁻¹' B
        have hS_meas : MeasurableSet S := hsnoc_meas hB
        have hE_pre : e ⁻¹' (A ×ˢ B) = {q : (ℝ × (Fin m → ℝ)) × ℝ |
            q.1.1 ∈ A ∧ (q.1.2, q.2) ∈ S} := rfl
        have hE_set_meas : MeasurableSet
            {q : (ℝ × (Fin m → ℝ)) × ℝ | q.1.1 ∈ A ∧ (q.1.2, q.2) ∈ S} :=
          hE_pre ▸ he_meas (hA.prod hB)
        rw [hE_pre, Measure.prod_apply hE_set_meas, Measure.prod_apply hS_meas]
        have h1 : ∀ p : ℝ × (Fin m → ℝ),
            simplifiedMartingaleLaw θ δ
              (Prod.mk p ⁻¹' {q : (ℝ × (Fin m → ℝ)) × ℝ | q.1.1 ∈ A ∧ (q.1.2, q.2) ∈ S}) =
              A.indicator (fun _ ↦ simplifiedMartingaleLaw θ δ (Prod.mk p.2 ⁻¹' S)) p.1 := by
          intro p
          by_cases hp : p.1 ∈ A
          · simp only [Set.indicator_of_mem hp]
            congr 1; ext x; simp [hp]
          · simp only [Set.indicator_of_notMem hp]
            have : Prod.mk p ⁻¹' {q : (ℝ × (Fin m → ℝ)) × ℝ | q.1.1 ∈ A ∧ (q.1.2, q.2) ∈ S} =
                ∅ := by ext x; simp [hp]
            simp [this]
        simp_rw [h1]
        have hmeas_sec : Measurable fun f : Fin m → ℝ ↦
            simplifiedMartingaleLaw θ δ (Prod.mk f ⁻¹' S) :=
          measurable_measure_prodMk_left hS_meas
        have hmeas_prod_fn : Measurable fun p : ℝ × (Fin m → ℝ) ↦
            A.indicator (fun _ ↦ simplifiedMartingaleLaw θ δ (Prod.mk p.2 ⁻¹' S)) p.1 := by
          have : (fun p : ℝ × (Fin m → ℝ) ↦
              A.indicator (fun _ ↦ simplifiedMartingaleLaw θ δ (Prod.mk p.2 ⁻¹' S)) p.1) =
              fun p ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
                simplifiedMartingaleLaw θ δ (Prod.mk p.2 ⁻¹' S) := by
            funext p; by_cases hp : p.1 ∈ A <;> simp [hp]
          rw [this]
          exact ((measurable_const.indicator hA).comp measurable_fst).mul
            (hmeas_sec.comp measurable_snd)
        rw [lintegral_prod _ hmeas_prod_fn.aemeasurable]
        have hinner (a : ℝ) : ∫⁻ f, A.indicator
            (fun _ ↦ simplifiedMartingaleLaw θ δ (Prod.mk f ⁻¹' S)) a
            ∂(Measure.pi fun _ : Fin m ↦ simplifiedMartingaleLaw θ δ) =
            A.indicator (fun _ ↦ ∫⁻ f, simplifiedMartingaleLaw θ δ (Prod.mk f ⁻¹' S)
              ∂(Measure.pi fun _ : Fin m ↦ simplifiedMartingaleLaw θ δ)) a := by
          by_cases ha : a ∈ A <;> simp [ha]
        simp_rw [hinner]
        rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]
      have hcomp := he_law.fun_comp hpair_law
      have hfun_eq : (fun ω ↦ e ((ρ₀ ω, fun j : Fin m ↦ M j.1 ω), M m ω)) =
          fun ω ↦ (ρ₀ ω, fun j : Fin (m + 1) ↦ M j.1 ω) := by
        funext ω
        refine Prod.ext rfl (funext fun j ↦ ?_)
        refine Fin.lastCases ?_ ?_ j
        · simp [e, snocR]
        · intro i; simp [e, snocR]
      rwa [hfun_eq] at hcomp
  have hlaw_n := h_joint_law n
  have hlaw_vec : HasLaw (fun ω (j : Fin n) ↦ M j.1 ω)
      (Measure.pi fun _ : Fin n ↦ simplifiedMartingaleLaw θ δ) P :=
    (measurePreserving_snd (μ := P.map ρ₀)
      (ν := Measure.pi fun _ : Fin n ↦ simplifiedMartingaleLaw θ δ)).fun_comp_hasLaw hlaw_n
  have hind_init : IndepFun ρ₀ (fun ω (j : Fin n) ↦ M j.1 ω) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hρ₀_meas.aemeasurable) hlaw_vec).mpr hlaw_n
  have hind_fin : iIndepFun (fun (j : Fin n) ω ↦ M j.1 ω) P :=
    (iIndepFun_iff_hasLaw_pi_pi fun j : Fin n ↦ hM_law j.1).mpr hlaw_vec
  have hind_range : iIndepFun ((Finset.range n).restrict M) P := by
    let g : ↥(Finset.range n) → Fin n := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
    have hg : Function.Injective g := fun a b hab ↦
      Subtype.ext (congrArg Fin.val hab)
    exact hind_fin.precomp (g := g) hg
  exact ⟨hind_init, hind_range⟩

/-- Uniform-in-$(d,k)$ law, zero mean, variance $\delta^2(\theta^2 + 1)$, and finite absolute
moments of all orders for the simplified martingale increments $\tilde M_k = \delta A_k C_k$. -/
theorem identDistrib_simplifiedMartingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    (hX_law : ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ k, Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] (u k)) (k : ℕ) :
    HasLaw (fun ω ↦ δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫)
        (simplifiedMartingaleLaw θ δ) P ∧
      (∫ ω, δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫ ∂P = 0) ∧
      (Var[fun ω ↦ δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫; P] =
        δ ^ 2 * (θ ^ 2 + 1)) ∧
      (∀ p : ℕ,
        Integrable (fun ω ↦ |δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫| ^ p) P ∧
        ∫ ω, |δ * ⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫| ^ p ∂P =
          ∫ x, |x| ^ p ∂simplifiedMartingaleLaw θ δ) := by
  let A : Ω → ℝ := fun ω ↦ ⟪X k ω, v₀⟫
  let C : Ω → ℝ := fun ω ↦ ⟪X k ω, orthoUnitVec hd v₀ (u k ω)⟫
  let M : Ω → ℝ := fun ω ↦ δ * A ω * C ω
  have hA : HasLaw A (gaussianReal 0 (spikeVar θ)) P :=
    hasLaw_compA hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law k) (hu k)
  have hC : HasLaw C (gaussianReal 0 1) P :=
    hasLaw_compC hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law k) (hu k)
  have hAC : IndepFun A C P :=
    indepFun_compA_compC hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law k) (hu k)
  have hAC_law : HasLaw (fun ω ↦ (A ω, C ω))
      ((gaussianReal 0 (spikeVar θ)).prod (gaussianReal 0 1)) P :=
    hAC.hasLaw_prod hA hC
  have hmul_meas : Measurable fun p : ℝ × ℝ ↦ δ * p.1 * p.2 :=
    (measurable_fst.const_mul δ).mul measurable_snd
  have hM_law : HasLaw M (simplifiedMartingaleLaw θ δ) P :=
    (HasLaw.mk hmul_meas.aemeasurable rfl).fun_comp hAC_law
  have hA_int : Integrable A P := hA.integrable (by
    change Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (spikeVar θ))
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 1)
  have hC_int : Integrable C P := hC.integrable (by
    change Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1)
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1)
  have hmean : ∫ ω, M ω ∂P = 0 := by
    have hmul : ∫ ω, A ω * C ω ∂P = (∫ ω, A ω ∂P) * (∫ ω, C ω ∂P) :=
      hAC.integral_fun_mul_eq_mul_integral hA_int.aestronglyMeasurable hC_int.aestronglyMeasurable
    have hEq : (fun ω ↦ M ω) = fun ω ↦ δ * (A ω * C ω) := by funext ω; dsimp [M]; ring
    rw [hEq, integral_const_mul, hmul, hA.integral_eq, hC.integral_eq, integral_id_gaussianReal,
      integral_id_gaussianReal, mul_zero, mul_zero]
  have hA_sq_int : Integrable (fun ω ↦ A ω ^ 2) P :=
    hA.integrable_fun_comp (TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 2)
  have hC_sq_int : Integrable (fun ω ↦ C ω ^ 2) P :=
    hC.integrable_fun_comp (TauCeti.integrable_pow_gaussianReal 0 1 2)
  have hpow2 : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  have hM_sq_int : Integrable (fun ω ↦ M ω ^ 2) P := by
    have hsq : (fun ω ↦ M ω ^ 2) = fun ω ↦ δ ^ 2 * (A ω ^ 2 * C ω ^ 2) := by
      funext ω; dsimp [M]; ring
    rw [hsq]
    have hind2 : IndepFun (fun ω ↦ A ω ^ 2) (fun ω ↦ C ω ^ 2) P := hAC.comp hpow2 hpow2
    have hprod : Integrable (fun ω ↦ A ω ^ 2 * C ω ^ 2) P :=
      hind2.integrable_mul hA_sq_int hC_sq_int
    exact hprod.const_mul (δ ^ 2)
  have hM_memLp2 : MemLp M 2 P :=
    (memLp_two_iff_integrable_sq hM_law.aemeasurable.aestronglyMeasurable).mpr hM_sq_int
  have hvar : Var[M; P] = δ ^ 2 * (θ ^ 2 + 1) := by
    rw [variance_eq_sub hM_memLp2, hmean, zero_pow two_ne_zero, sub_zero]
    have hsq : (fun ω ↦ (M ^ 2) ω) = fun ω ↦ δ ^ 2 * (A ω ^ 2 * C ω ^ 2) := by
      funext ω; simp only [Pi.pow_apply, M]; ring
    rw [hsq, integral_const_mul]
    have hind2 : IndepFun (fun ω ↦ A ω ^ 2) (fun ω ↦ C ω ^ 2) P := hAC.comp hpow2 hpow2
    have hA2_eq : ∫ ω, A ω ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 (spikeVar θ) :=
      hA.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
    have hC2_eq : ∫ ω, C ω ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 1 :=
      hC.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
    rw [hind2.integral_fun_mul_eq_mul_integral hA_sq_int.aestronglyMeasurable
        hC_sq_int.aestronglyMeasurable, hA2_eq, hC2_eq,
      TauCeti.Probability.integral_sq_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hmom : ∀ p : ℕ,
      Integrable (fun ω ↦ |M ω| ^ p) P ∧
        ∫ ω, |M ω| ^ p ∂P = ∫ x, |x| ^ p ∂simplifiedMartingaleLaw θ δ := by
    intro p
    have hAp : Integrable (fun ω ↦ |A ω| ^ p) P := by
      have hg : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 (spikeVar θ)) := by
        simpa [norm_pow] using (TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) p).norm
      exact hA.integrable_fun_comp hg
    have hCp : Integrable (fun ω ↦ |C ω| ^ p) P := by
      have hg : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
        simpa [norm_pow] using (TauCeti.integrable_pow_gaussianReal 0 1 p).norm
      exact hC.integrable_fun_comp hg
    have hMp : Integrable (fun ω ↦ |M ω| ^ p) P := by
      have hEq : (fun ω ↦ |M ω| ^ p) = fun ω ↦ |δ| ^ p * (|A ω| ^ p * |C ω| ^ p) := by
        funext ω; simp only [M, abs_mul, mul_pow]; ring
      rw [hEq]
      have habsp : Measurable (fun x : ℝ ↦ |x| ^ p) := continuous_abs.measurable.pow_const p
      have hindp : IndepFun (fun ω ↦ |A ω| ^ p) (fun ω ↦ |C ω| ^ p) P := hAC.comp habsp habsp
      have hprod : Integrable (fun ω ↦ |A ω| ^ p * |C ω| ^ p) P :=
        hindp.integrable_mul hAp hCp
      exact hprod.const_mul (|δ| ^ p)
    refine ⟨hMp, ?_⟩
    exact hM_law.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ p) _)
  exact ⟨hM_law, hmean, hvar, hmom⟩

/-! ### 5. Uniform-in-$(d,k)$ Moment Bounds -/

private lemma gamma_add_nat_div_gamma {a : ℝ} (ha : 0 < a) (p : ℕ) :
    Real.Gamma (a + (p : ℝ)) / Real.Gamma a = ∏ j ∈ Finset.range p, (a + (j : ℝ)) := by
  induction p with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos ha).ne']
  | succ p ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity : a + (p : ℝ) ≠ 0)]
    ring

/-- Uniform-in-$d$ polynomial moment bound for normalized $\chi^2_{d-2} / d$: for every $p \in
\mathbb{N}$, there exists $C > 0$ independent of $d$ such that for all $d \ge 2$, $(x / d)^p$ is
integrable under $\chi^2_{d-2}$ with $\int |x / d|^p \, d\chi^2_{d-2} \le C$. -/
theorem integral_abs_pow_chiSquared_div_le (p : ℕ) :
    ∃ C > 0, ∀ d : ℕ, 2 ≤ d →
      Integrable (fun x : ℝ ↦ (x / (d : ℝ)) ^ p)
        (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) ∧
      ∫ x, |x / (d : ℝ)| ^ p ∂(TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) ≤ C := by
  refine ⟨((2 * (p : ℝ) + 1) ^ p), by positivity, fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  by_cases hd2 : d = 2
  · subst hd2
    simp only [Nat.cast_ofNat, sub_self, TauCeti.Probability.chiSquaredMeasure_zero,
      integral_dirac, zero_div, abs_zero]
    refine ⟨integrable_dirac (by norm_num), ?_⟩
    cases p with
    | zero => simp
    | succ p =>
      rw [zero_pow (Nat.succ_ne_zero p)]
      positivity
  · have hd3 : 3 ≤ d := by omega
    have hk_pos : (0 : ℝ) < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hint_rpow : Integrable (fun x : ℝ ↦ x ^ (p : ℝ))
        (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk_pos (p : ℝ)).mpr (by
        have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        linarith)
    have hint_pow : Integrable (fun x : ℝ ↦ x ^ p)
        (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) := by
      refine hint_rpow.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      exact Real.rpow_natCast x p
    have hint_div : Integrable (fun x : ℝ ↦ (x / (d : ℝ)) ^ p)
        (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) := by
      have hEq : (fun x : ℝ ↦ (x / (d : ℝ)) ^ p) = fun x ↦ ((d : ℝ) ^ p)⁻¹ * x ^ p := by
        funext x; rw [div_pow, inv_mul_eq_div]
      rw [hEq]
      exact hint_pow.const_mul _
    refine ⟨hint_div, ?_⟩
    have hae_nonneg : ∀ᵐ x ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2),
        |x / (d : ℝ)| ^ p = ((d : ℝ) ^ p)⁻¹ * x ^ (p : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure ((d : ℝ) - 2)] with x hx
      rw [abs_of_nonneg (div_nonneg hx hd_pos.le), div_pow, inv_mul_eq_div, Real.rpow_natCast]
    rw [integral_congr_ae hae_nonneg, integral_const_mul,
      TauCeti.Probability.integral_rpow_chiSquaredMeasure hk_pos (by
        have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        linarith),
      Real.rpow_natCast, mul_div_assoc, gamma_add_nat_div_gamma (half_pos hk_pos) p]
    have hprod_le : (2 : ℝ) ^ p * ∏ j ∈ Finset.range p, (((d : ℝ) - 2) / 2 + (j : ℝ)) ≤
        ((2 * (p : ℝ) + 1) * (d : ℝ)) ^ p := by
      have h2p : (2 : ℝ) ^ p = ∏ _j ∈ Finset.range p, (2 : ℝ) := by simp
      have hRp : ((2 * (p : ℝ) + 1) * (d : ℝ)) ^ p =
          ∏ _j ∈ Finset.range p, ((2 * (p : ℝ) + 1) * (d : ℝ)) := by simp
      rw [h2p, hRp, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j hj ↦ ?_
      · positivity
      · have hj_le : (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        have h1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
        have h2 : 2 * (((d : ℝ) - 2) / 2 + (j : ℝ)) = (d : ℝ) - 2 + 2 * (j : ℝ) := by ring
        rw [h2]
        nlinarith
    calc ((d : ℝ) ^ p)⁻¹ *
          ((2 : ℝ) ^ p * ∏ j ∈ Finset.range p, (((d : ℝ) - 2) / 2 + (j : ℝ)))
        ≤ ((d : ℝ) ^ p)⁻¹ * ((2 * (p : ℝ) + 1) * (d : ℝ)) ^ p :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (2 * (p : ℝ) + 1) ^ p := by
          rw [mul_pow, ← mul_assoc, mul_comm (((d : ℝ) ^ p)⁻¹), mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero p hd_pos.ne'), mul_one]

/-- Integrability of $|x|^p$ under any centered real Gaussian measure $\mathcal{N}(0, v)$. -/
theorem integral_abs_pow_gaussianReal_bound (v : ℝ≥0) (p : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 v) := by
  simpa [norm_pow] using (TauCeti.integrable_pow_gaussianReal 0 v p).norm

end Papers.arxiv_2607_23914
