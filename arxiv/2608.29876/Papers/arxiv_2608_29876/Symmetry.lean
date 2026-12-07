module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Anh Thu Doan, Dinh-Thi Nguyen, "Local
   Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas with Repulsive
   Three-Body Interactions in Low-Dimensional Space", arXiv:2608.29876v1,
   https://arxiv.org/abs/2608.29876v1, DOI: https://doi.org/10.1007/s10013-026-00811-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29876.Regularity
public import Papers.arxiv_2608_29876.WeinsteinAndTF

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueProof
import Mathlib.Analysis.Normed.Affine.Isometry
import Papers.arxiv_2608_29876.Existence
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Strict Sign Dichotomy and Radial Symmetry for NLS Minimizers

Strong maximum principle positivity and strict sign dichotomy for classical $C^2(\mathbb{R}^d)$
representatives of cubic--quintic NLS minimizers, Gidas--Ni--Nirenberg moving-plane radial
symmetry and strict radial decrease on $\mathbb{R}^d$ ($d \ge 1$), unconditional radial
monotonicity of the translated squared density $u(\cdot - y)^2$, an explicit everywhere-negative
$C^2$ minimizer witness, and the positive radial $C^2$ profile of the normalized 2D Weinstein
ground state $Q_0$.

## Main declarations

* **Classical $C^2$ positivity and strict sign dichotomy**:
  `exists_classicalC2_sign_dichotomy_of_isNLSMinimizer`.
* **Gidas--Ni--Nirenberg moving planes for cubic--quintic solutions**:
  `cubicQuintic_movingPlanes_radial`.
* **Radial profiles, squared-density monotonicity, and negative-minimizer witness**:
  `exists_radial_profile_of_isNLSMinimizer`,
  `exists_pos_radial_profile_of_isNLSMinimizer_ae_nonneg`,
  `exists_translate_sq_ae_radial_antitone_of_isNLSMinimizer`,
  `exists_neg_c2_nlsMinimizer`,
  `exists_radial_profile_weinsteinNormalizedGroundState`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{ineq:gn}` (Section 1, L105) —
  `exists_radial_profile_weinsteinNormalizedGroundState`.
* `\label{energy:NLS}` and Remark 1.3(1) (Section 1, L185) —
  `exists_classicalC2_sign_dichotomy_of_isNLSMinimizer`,
  `cubicQuintic_movingPlanes_radial`,
  `exists_radial_profile_of_isNLSMinimizer`,
  `exists_pos_radial_profile_of_isNLSMinimizer_ae_nonneg`,
  `exists_translate_sq_ae_radial_antitone_of_isNLSMinimizer`,
  `exists_neg_c2_nlsMinimizer`.

## Formalization notes

* **Sign symmetry in Remark 1.3(1)** (`1D-2D-Homogeneous-Bose-Gases_Ver-3.tex`, line 185,
  `arXiv:2608.29876`): The remark states that a minimizer of $E_{a,b}^{\mathrm{NLS}}$ (when it
  exists) is nonnegative, radially symmetric, and decreasing. Because both the unit-mass
  constraint $\|u\|_{L^2}^2 = 1$ and the real functional $\mathcal{E}_{a,b}^{\mathrm{NLS}}[u]$
  are invariant under $u \mapsto -u$, if $u_0$ is a minimizer then $-|u_0|$ is an everywhere
  strictly negative $C^2$ minimizer (`exists_neg_c2_nlsMinimizer`). Every minimizer has a strict
  sign and is radially symmetric and strictly radially decreasing up to a global sign
  $\sigma \in \{1, -1\}$ and spatial translation (`exists_radial_profile_of_isNLSMinimizer`), is
  strictly positive once almost-everywhere nonnegativity is imposed
  (`exists_pos_radial_profile_of_isNLSMinimizer_ae_nonneg`), and has an unconditionally positive
  radially decreasing squared density $u(\cdot - y)^2$ up to translation
  (`exists_translate_sq_ae_radial_antitone_of_isNLSMinimizer`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Laplacian Pointwise

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section SignDichotomy

private lemma bdd_of_continuous_tendsto_cocompact {d : ℕ} {f : ℝ^[d] → ℝ}
    (hf_cont : Continuous f) (hf_lim : Tendsto f (cocompact ℝ^[d]) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ^[d], |f x| ≤ M := by
  have hev := (cobounded_eq_cocompact (α := ℝ^[d]) ▸ hf_lim).eventually
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : ℝ^[d]) (max R 1)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) hf_cont.abs.continuousOn
  refine ⟨max |f x₀| 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ max R 1
  · exact (hx₀ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · push Not at hx
    have hlt : |f x| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        hR (le_trans (le_max_left R 1) hx.le)
    exact hlt.le.trans (le_max_right _ _)

private lemma eq_of_continuous_ae_eq {d : ℕ} {f₁ f₂ : ℝ^[d] → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hae : f₁ =ᵐ[volume] f₂) (x : ℝ^[d]) :
    f₁ x = f₂ x := by
  by_contra hne
  exact ((isOpen_ne_fun hf₁ hf₂).measure_pos volume ⟨x, hne⟩).ne' (ae_iff.mp hae)

private lemma strict_pos_of_nonneg_c2_cubicQuintic {d : ℕ} {a b lam : ℝ} {g : ℝ^[d] → ℝ}
    (hg_cd : ContDiff ℝ 2 g) (hg_nn : ∀ x : ℝ^[d], 0 ≤ g x)
    (hg_pde : ∀ x : ℝ^[d], -Δ g x + lam * g x = a * g x ^ 3 - (b / 2) * g x ^ 5)
    (hg_lim : Tendsto g (cocompact ℝ^[d]) (𝓝 0)) (hg_nz : ∃ x : ℝ^[d], g x ≠ 0) :
    ∀ x : ℝ^[d], 0 < g x := by
  obtain ⟨M, _, hg_bdd⟩ := bdd_of_continuous_tendsto_cocompact hg_cd.continuous hg_lim
  let C₀ : ℝ := |lam| + |a| * M ^ 2 + (|b| / 2) * M ^ 4 + 1
  have hC₀ : 0 < C₀ := by positivity
  have hsuper : ∀ x ∈ (Set.univ : Set ℝ^[d]),
      Δ g x + fderiv ℝ g x (0 : ℝ^[d]) ≤ C₀ * g x := fun x _ ↦ by
    simp only [map_zero, add_zero]
    have hlap : Δ g x = (lam - a * g x ^ 2 + (b / 2) * g x ^ 4) * g x := by linarith [hg_pde x]
    rw [hlap]
    refine mul_le_mul_of_nonneg_right ?_ (hg_nn x)
    have hgx_le : g x ≤ M := (le_abs_self _).trans (hg_bdd x)
    have h2 : -a * g x ^ 2 ≤ |a| * M ^ 2 :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_neg, abs_sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg_nn x) hgx_le 2) (abs_nonneg a)
    have h3 : (b / 2) * g x ^ 4 ≤ (|b| / 2) * M ^ 4 :=
      (le_abs_self _).trans <| by
        have h2abs : |(2 : ℝ)| = 2 := by norm_num
        have h4abs : |g x ^ 4| = g x ^ 4 :=
          abs_of_nonneg (Even.pow_nonneg (by decide : Even 4) (g x))
        rw [abs_mul, abs_div, h2abs, h4abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg_nn x) hgx_le 4) (by positivity)
    dsimp only [C₀]; linarith [le_abs_self lam]
  intro x₀
  refine lt_of_le_of_ne (hg_nn x₀) fun hx₀ ↦ ?_
  have hx₀' : g x₀ = 0 := hx₀.symm
  have hconst := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
    (u := g) (b := fun _ ↦ (0 : ℝ^[d])) (c := fun _ ↦ C₀) isOpen_univ (mem_univ x₀)
    isPreconnected_univ (fun x _ ↦ hg_cd.contDiffAt) (fun _ _ ↦ hC₀.le)
    (fun _ _ ↦ isBoundedUnder_const) (fun _ _ ↦ isBoundedUnder_const)
    hsuper hx₀'.le (fun x _ ↦ hx₀' ▸ hg_nn x)
  obtain ⟨z, hz⟩ := hg_nz
  exact hz ((hconst (mem_univ z)).trans hx₀')

private lemma sign_dichotomy_of_abs_pos {d : ℕ} {g g_abs : ℝ^[d] → ℝ}
    (hg_cont : Continuous g) (habs_eq : ∀ x : ℝ^[d], g_abs x = |g x|)
    (habs_pos : ∀ x : ℝ^[d], 0 < g_abs x) :
    (∀ x : ℝ^[d], g x = g_abs x ∧ 0 < g x) ∨
      (∀ x : ℝ^[d], g x = -g_abs x ∧ g x < 0) := by
  have hnz : ∀ x : ℝ^[d], g x ≠ 0 := fun x h0 ↦
    lt_irrefl 0 (by simpa [habs_eq x, h0] using habs_pos x)
  rcases lt_or_gt_of_ne (hnz 0) with hneg0 | hpos0
  · right; intro x
    have hlt : g x < 0 := (lt_or_gt_of_ne (hnz x)).resolve_right fun hgt ↦
      let ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ x)
        hg_cont.continuousOn ⟨hneg0.le, hgt.le⟩
      hnz z hz
    exact ⟨by rw [habs_eq x, abs_of_neg hlt, neg_neg], hlt⟩
  · left; intro x
    have hgt : 0 < g x := (lt_or_gt_of_ne (hnz x)).resolve_left fun hlt ↦
      let ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0)
        hg_cont.continuousOn ⟨hlt.le, hpos0.le⟩
      hnz z hz
    exact ⟨by rw [habs_eq x, abs_of_pos hgt], hgt⟩

/-- **Classical $C^2$ positivity and strict sign dichotomy for NLS minimizers**: for $1 \le d \le 2$
and $b \ge 0$, the precise representatives $g$ of $u$ and $g_{\mathrm{abs}}$ of $|u|$ are $C^2$,
$g_{\mathrm{abs}}$ is everywhere strictly positive, and either $g = g_{\mathrm{abs}} > 0$
everywhere or $g = -g_{\mathrm{abs}} < 0$ everywhere. -/
theorem exists_classicalC2_sign_dichotomy_of_isNLSMinimizer {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b : ℝ} (hb : 0 ≤ b) (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hu : IsNLSMinimizer d a b u) :
    let g : ℝ^[d] → ℝ :=
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[d])))
    let g_abs : ℝ^[d] → ℝ :=
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (absW1p0 u : H¹(⊤Ω[d])))
    ContDiff ℝ 2 g ∧ ContDiff ℝ 2 g_abs ∧
    ((W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] g) ∧
    ((W1p.value (absW1p0 u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] g_abs) ∧
    (∀ x : ℝ^[d], 0 < g_abs x) ∧
    ((∀ x : ℝ^[d], g x = g_abs x ∧ 0 < g x) ∨
      (∀ x : ℝ^[d], g x = -g_abs x ∧ g x < 0)) := by
  obtain ⟨lam, _, hsol⟩ : ∃ lam : ℝ, 0 < lam ∧ IsWeakCubicQuinticSol d a b lam u :=
    ⟨_, exists_pos_freq_isWeakCubicQuinticSol_of_isNLSMinimizer hd1 hd2 hb hbdd hu⟩
  have hsol_abs := IsWeakCubicQuinticSol.absW1p0_same_freq hd1 hd2 hb hbdd hu hsol
  obtain ⟨hg_cd, hug, _, _⟩ := exists_classicalC2_of_isWeakCubicQuinticSol hd1 hd2 hsol
  obtain ⟨hga_cd, huga, hga_pde, hga_lim⟩ :=
    exists_classicalC2_of_isWeakCubicQuinticSol hd1 hd2 hsol_abs
  let g : ℝ^[d] → ℝ :=
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[d])))
  let g_abs : ℝ^[d] → ℝ :=
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (absW1p0 u : H¹(⊤Ω[d])))
  have habs_ae : g_abs =ᵐ[volume] fun x ↦ |g x| := by
    filter_upwards [huga.symm, value_absW1p0_ae u, hug] with x hx1 hx2 hx3
    exact hx1.trans (hx2.trans (congrArg abs hx3))
  have habs_eq : ∀ x : ℝ^[d], g_abs x = |g x| :=
    eq_of_continuous_ae_eq hga_cd.continuous hg_cd.continuous.abs habs_ae
  have hga_nn : ∀ x : ℝ^[d], 0 ≤ g_abs x := fun x ↦ (habs_eq x).symm ▸ abs_nonneg (g x)
  have hga_nz : ∃ x : ℝ^[d], g_abs x ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hsq : ‖W1p.value (absW1p0 u : H¹(⊤Ω[d]))‖ ^ 2 = 0 := by
      rw [← integral_pow_two_value_eq (absW1p0 u)]
      have hz : (fun x : ℝ^[d] ↦ W1p.value (absW1p0 u : H¹(⊤Ω[d])) x ^ 2) =ᵐ[volume] 0 :=
        huga.mono fun x hx ↦ by
          dsimp only; rw [hx]; change g_abs x ^ 2 = 0; rw [hzero x, zero_pow (by decide)]
      rw [integral_congr_ae hz, Pi.zero_def, integral_zero]
    rw [mem_massSphere_iff.mp (hu.absW1p0 hbdd).mem_massSphere, one_pow] at hsq
    exact one_ne_zero hsq
  have hga_pos : ∀ x : ℝ^[d], 0 < g_abs x :=
    strict_pos_of_nonneg_c2_cubicQuintic hga_cd hga_nn hga_pde hga_lim hga_nz
  exact ⟨hg_cd, hga_cd, hug, huga, hga_pos,
    sign_dichotomy_of_abs_pos hg_cd.continuous habs_eq hga_pos⟩

end SignDichotomy

section MovingPlanes

private def reflectVec {d : ℕ} (e x : ℝ^[d]) : ℝ^[d] := x - (2 * ⟪x, e⟫_ℝ) • e

private def reflect {d : ℕ} (e : ℝ^[d]) (μ : ℝ) (x : ℝ^[d]) : ℝ^[d] :=
  x + (2 * (μ - ⟪x, e⟫_ℝ)) • e

private lemma reflectVec_norm {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (x : ℝ^[d]) :
    ‖reflectVec e x‖ = ‖x‖ := by
  have he2 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have hsq : ‖reflectVec e x‖ ^ 2 = ‖x‖ ^ 2 := by
    dsimp only [reflectVec]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he2]
    ring
  nlinarith [norm_nonneg (reflectVec e x), norm_nonneg x]

private lemma reflectVec_invol {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (x : ℝ^[d]) :
    reflectVec e (reflectVec e x) = x := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflectVec]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one,
    show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

private def reflectLIE {d : ℕ} (e : ℝ^[d]) (he : ‖e‖ = 1) : ℝ^[d] ≃ₗᵢ[ℝ] ℝ^[d] where
  toFun := reflectVec e
  map_add' x y := by dsimp only [reflectVec]; rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' c x := by
    dsimp only [reflectVec, RingHom.id_apply]
    rw [real_inner_smul_left, smul_sub, smul_smul]; congr 2; ring
  invFun := reflectVec e
  left_inv := reflectVec_invol he
  right_inv := reflectVec_invol he
  norm_map' := reflectVec_norm he

private lemma reflect_eq_add {d : ℕ} (e : ℝ^[d]) (μ : ℝ) (x : ℝ^[d]) :
    reflect e μ x = reflectVec e x + (2 * μ) • e := by
  dsimp only [reflect, reflectVec]; rw [mul_sub, sub_smul]; abel

private def reflectAIE {d : ℕ} (e : ℝ^[d]) (he : ‖e‖ = 1) (μ : ℝ) : ℝ^[d] ≃ᵃⁱ[ℝ] ℝ^[d] :=
  AffineIsometryEquiv.mk' (reflect e μ) (reflectLIE e he) 0 fun x ↦ by
    have h0 : reflect e μ 0 = (2 * μ) • e := by simp [reflect]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, h0]
    exact reflect_eq_add e μ x

private lemma reflect_invol {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (μ : ℝ) (x : ℝ^[d]) :
    reflect e μ (reflect e μ x) = x := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflect]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one, add_assoc, ← add_smul,
    show 2 * (μ - ⟪x, e⟫_ℝ) + 2 * (μ - (⟪x, e⟫_ℝ + 2 * (μ - ⟪x, e⟫_ℝ))) = 0 by ring, zero_smul,
    add_zero]

private lemma inner_reflect {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (μ : ℝ) (x : ℝ^[d]) :
    ⟪reflect e μ x, e⟫_ℝ = 2 * μ - ⟪x, e⟫_ℝ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflect]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one]; ring

private lemma reflect_eq_self_of_inner {d : ℕ} {e : ℝ^[d]} {μ : ℝ} {x : ℝ^[d]}
    (hx : ⟪x, e⟫_ℝ = μ) : reflect e μ x = x := by simp [reflect, hx]

private lemma norm_reflect_ge {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (μ : ℝ) (x : ℝ^[d]) :
    ‖x‖ - 2 * |μ| ≤ ‖reflect e μ x‖ := by
  have h1 : reflectVec e x = reflect e μ x - (2 * μ) • e :=
    eq_sub_of_add_eq (reflect_eq_add e μ x).symm
  have htri : ‖reflectVec e x‖ ≤ ‖reflect e μ x‖ + ‖(2 * μ) • e‖ := h1 ▸ norm_sub_le _ _
  rw [reflectVec_norm he, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos zero_lt_two] at htri
  linarith

private lemma contDiff_reflect {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (μ : ℝ) :
    ContDiff ℝ 2 (reflect e μ) := by
  rw [show reflect e μ = fun x ↦ (reflectLIE e he).toContinuousLinearMap x + (2 * μ) • e from
    funext (reflect_eq_add e μ)]
  exact (reflectLIE e he).toContinuousLinearMap.contDiff.add contDiff_const

private lemma laplacian_comp_reflect {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (μ : ℝ)
    (g : ℝ^[d] → ℝ) (x : ℝ^[d]) :
    Δ (fun z ↦ g (reflect e μ z)) x = Δ g (reflect e μ x) := by
  have h := congrFun (laplacian_comp_affineIsometryEquiv_right (reflectAIE e he μ) g) x
  change Δ (g ∘ reflect e μ) x = (Δ g ∘ reflect e μ) x
  simpa only [reflectAIE, AffineIsometryEquiv.coe_mk'] using h

private lemma fderiv_comp_reflect_apply {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (μ : ℝ)
    {g : ℝ^[d] → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ^[d]) :
    fderiv ℝ (fun z ↦ g (reflect e μ z)) x e = -fderiv ℝ g (reflect e μ x) e := by
  have hlin : HasFDerivAt (reflect e μ) (reflectLIE e he).toContinuousLinearMap x := by
    rw [show reflect e μ = fun z ↦ (reflectLIE e he).toContinuousLinearMap z + (2 * μ) • e from
      funext (reflect_eq_add e μ)]
    exact (reflectLIE e he).toContinuousLinearMap.hasFDerivAt.add_const ((2 * μ) • e)
  have hcomp := (hg.differentiable (by norm_num) (reflect e μ x)).hasFDerivAt.comp x hlin
  change fderiv ℝ (g ∘ reflect e μ) x e = -fderiv ℝ g (reflect e μ x) e
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hre : (reflectLIE e he).toContinuousLinearMap e = -e := by
    change reflectVec e e = -e; dsimp only [reflectVec]
    rw [real_inner_self_eq_norm_sq, he, one_pow, mul_one, two_smul, sub_add_eq_sub_sub,
      sub_self, zero_sub]
  rw [hre, map_neg]

private lemma fderiv_reflect_sub_apply {d : ℕ} {e : ℝ^[d]} (he : ‖e‖ = 1) (μ : ℝ)
    {g : ℝ^[d] → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ^[d]) :
    fderiv ℝ (fun z ↦ g (reflect e μ z) - g z) x e =
      -fderiv ℝ g (reflect e μ x) e - fderiv ℝ g x e := by
  have hsub : fderiv ℝ (fun z ↦ g (reflect e μ z) - g z) x =
      fderiv ℝ (fun z ↦ g (reflect e μ z)) x - fderiv ℝ g x :=
    fderiv_sub ((hg.comp (contDiff_reflect he μ)).differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x)
  rw [hsub, sub_apply, fderiv_comp_reflect_apply he μ hg x]

private lemma cubicQuintic_diff_le (a b : ℝ) {s t M : ℝ}
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    |(a * t ^ 3 - (b / 2) * t ^ 5) - (a * s ^ 3 - (b / 2) * s ^ 5)| ≤
      (3 * |a| * M ^ 2 + (5 * |b| / 2) * M ^ 4) * |t - s| := by
  have hM0 : 0 ≤ M := hs0.trans hsM
  have hfac : (a * t ^ 3 - (b / 2) * t ^ 5) - (a * s ^ 3 - (b / 2) * s ^ 5) =
      (a * (t ^ 2 + t * s + s ^ 2) -
        (b / 2) * (t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4)) * (t - s) := by ring
  have hq3_nn : 0 ≤ t ^ 2 + t * s + s ^ 2 := by positivity
  have hq3_le : t ^ 2 + t * s + s ^ 2 ≤ 3 * M ^ 2 := by
    linarith [pow_le_pow_left₀ ht0 htM 2, mul_le_mul htM hsM hs0 hM0, pow_le_pow_left₀ hs0 hsM 2]
  have hq5_nn : 0 ≤ t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4 := by positivity
  have hq5_le : t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4 ≤ 5 * M ^ 4 := by
    linarith [pow_le_pow_left₀ ht0 htM 4,
      mul_le_mul (pow_le_pow_left₀ ht0 htM 3) hsM hs0 (pow_nonneg hM0 3),
      mul_le_mul (pow_le_pow_left₀ ht0 htM 2) (pow_le_pow_left₀ hs0 hsM 2)
        (pow_nonneg hs0 2) (pow_nonneg hM0 2),
      mul_le_mul htM (pow_le_pow_left₀ hs0 hsM 3) (pow_nonneg hs0 3) hM0,
      pow_le_pow_left₀ hs0 hsM 4]
  have hcoef : |a * (t ^ 2 + t * s + s ^ 2) -
      (b / 2) * (t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4)| ≤
      3 * |a| * M ^ 2 + (5 * |b| / 2) * M ^ 4 := by
    have h2abs : |(2 : ℝ)| = 2 := by norm_num
    have hq3a : |t ^ 2 + t * s + s ^ 2| = t ^ 2 + t * s + s ^ 2 := abs_of_nonneg hq3_nn
    have hq5a : |t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4| =
        t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4 := abs_of_nonneg hq5_nn
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, hq3a, abs_mul, abs_div, h2abs, hq5a]
    linarith [mul_le_mul_of_nonneg_left hq3_le (abs_nonneg a),
      mul_le_mul_of_nonneg_left hq5_le (show 0 ≤ |b| / 2 by positivity)]
  rw [hfac, abs_mul]
  exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

private lemma movingPlanes_cubicQuintic_direction {d : ℕ} {a b lam : ℝ} (hlam : 0 < lam)
    {g : ℝ^[d] → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[d], 0 < g x)
    (hg_pde : ∀ x : ℝ^[d], -Δ g x + lam * g x = a * g x ^ 3 - (b / 2) * g x ^ 5)
    (hg_lim : Tendsto g (cocompact ℝ^[d]) (𝓝 0)) {e : ℝ^[d]} (he : ‖e‖ = 1) :
    ∃ μ₀ : ℝ, (∀ x : ℝ^[d], g (reflect e μ₀ x) = g x) ∧
      (∀ x : ℝ^[d], μ₀ < ⟪x, e⟫_ℝ → fderiv ℝ g x e < 0) ∧
      (∀ x : ℝ^[d], ⟪x, e⟫_ℝ < μ₀ → 0 < fderiv ℝ g x e) := by
  let f : ℝ → ℝ := fun s ↦ a * s ^ 3 - (b / 2) * s ^ 5
  let w : ℝ → ℝ^[d] → ℝ := fun μ x ↦ g (reflect e μ x) - g x
  let Hset : ℝ → Set ℝ^[d] := fun μ ↦ {x : ℝ^[d] | μ < ⟪x, e⟫_ℝ}
  have hw_cd : ∀ μ, ContDiff ℝ 2 (w μ) := fun μ ↦ (hg_cd.comp (contDiff_reflect he μ)).sub hg_cd
  have hw_lap : ∀ μ x, Δ (w μ) x = lam * w μ x - (f (g (reflect e μ x)) - f (g x)) := fun μ x ↦ by
    have h1 : ContDiffAt ℝ 2 (fun z ↦ g (reflect e μ z)) x :=
      (hg_cd.comp (contDiff_reflect he μ)).contDiffAt
    rw [show w μ = (fun z ↦ g (reflect e μ z)) - g from rfl,
      h1.laplacian_sub hg_cd.contDiffAt, laplacian_comp_reflect he μ g x]
    dsimp only [Pi.sub_apply, f]; linarith [hg_pde (reflect e μ x), hg_pde x]
  have hw_lim : ∀ μ, Tendsto (w μ) (cocompact ℝ^[d]) (𝓝 0) := fun μ ↦ by
    have h1 : Tendsto (fun x ↦ g (reflect e μ x)) (cocompact ℝ^[d]) (𝓝 0) := by
      refine hg_lim.comp ?_
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have hnorm : Tendsto (fun x : ℝ^[d] ↦ ‖x‖ - 2 * |μ|) (Bornology.cobounded ℝ^[d]) atTop := by
        simpa only [sub_eq_add_neg] using
          tendsto_norm_cobounded_atTop.atTop_add (tendsto_const_nhds (x := -(2 * |μ|)))
      exact tendsto_atTop_mono (norm_reflect_ge he μ) hnorm
    simpa only [sub_self] using h1.sub hg_lim
  obtain ⟨M, _, hg_bdd⟩ := bdd_of_continuous_tendsto_cocompact hg_cd.continuous hg_lim
  have hg_le_M : ∀ z : ℝ^[d], g z ≤ M := fun z ↦ (le_abs_self _).trans (hg_bdd z)
  let L_f : ℝ := 3 * |a| * M ^ 2 + (5 * |b| / 2) * M ^ 4
  have hc_nn : 0 ≤ lam + L_f := add_nonneg hlam.le (by positivity)
  obtain ⟨R₀, _, hR₀⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : ℝ^[d], R₀ ≤ ‖x‖ →
      3 * |a| * (g x) ^ 2 + (5 * |b| / 2) * (g x) ^ 4 < lam / 2 := by
    let q : ℝ → ℝ := fun t ↦ 3 * |a| * t ^ 2 + (5 * |b| / 2) * t ^ 4
    have hq_cont : Continuous q := by dsimp [q]; fun_prop
    have hq_lim : Tendsto (q ∘ g) (cocompact ℝ^[d]) (𝓝 0) :=
      (show q 0 = 0 by dsimp [q]; ring) ▸ (hq_cont.tendsto 0).comp hg_lim
    have hev := (cobounded_eq_cocompact (α := ℝ^[d]) ▸ hq_lim).eventually
      (Iio_mem_nhds (half_pos hlam))
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    exact ⟨max R 1 + 1, by positivity, fun x hx ↦ hR (le_trans (le_max_left R 1) (by linarith))⟩
  have hneg_min : ∀ μ : ℝ, (∃ x ∈ Hset μ, w μ x < 0) →
      ∃ y ∈ Hset μ, w μ y < 0 ∧ ‖y‖ < R₀ ∧ fderiv ℝ (w μ) y e = 0 := by
    rintro μ ⟨x₁, hx₁_mem, hx₁_neg⟩
    let ε : ℝ := -(w μ x₁) / 2
    have hev := (cobounded_eq_cocompact (α := ℝ^[d]) ▸ hw_lim μ).eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by dsimp [ε]; linarith : 0 < ε))
    obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    let R : ℝ := max (R1 + 1) (‖x₁‖ + 1)
    let K : Set ℝ^[d] := closedBall 0 R ∩ {x : ℝ^[d] | μ ≤ ⟪x, e⟫_ℝ}
    have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℝ^[d]) R).inter_right
      (isClosed_le continuous_const (continuous_id.inner continuous_const))
    have hx₁K : x₁ ∈ K := ⟨mem_closedBall_zero_iff.mpr (le_trans (by linarith) (le_max_right _ _)),
      show μ ≤ ⟪x₁, e⟫_ℝ from le_of_lt hx₁_mem⟩
    obtain ⟨y, hyK, hy_min⟩ := hK_comp.exists_isMinOn ⟨x₁, hx₁K⟩ (hw_cd μ).continuous.continuousOn
    have hwy_le : w μ y ≤ w μ x₁ := hy_min hx₁K
    have hwy_neg : w μ y < 0 := hwy_le.trans_lt hx₁_neg
    have hy_norm_lt : ‖y‖ < R := by
      by_contra hge; push Not at hge
      have hlt : R1 < ‖y‖ := lt_of_lt_of_le (by linarith [le_max_left (R1 + 1) (‖x₁‖ + 1)]) hge
      have h1 : |w μ y| < ε := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hR1 hlt.le
      have h2 : -ε < w μ y := (abs_lt.mp h1).1
      dsimp only [ε] at h2; linarith
    have hy_mem : y ∈ Hset μ := (eq_or_lt_of_le (show μ ≤ ⟪y, e⟫_ℝ from hyK.2)).resolve_left
      fun hEq ↦ by linarith [show w μ y = 0 by simp [w, reflect_eq_self_of_inner hEq.symm]]
    have hU_open : IsOpen (ball (0 : ℝ^[d]) R ∩ Hset μ) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hy_locMin : IsLocalMin (w μ) y :=
      Filter.eventually_of_mem (hU_open.mem_nhds ⟨mem_ball_zero_iff.mpr hy_norm_lt, hy_mem⟩)
        fun z hz ↦ hy_min ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz.1).le,
          show μ ≤ ⟪z, e⟫_ℝ from le_of_lt hz.2⟩
    have hy_lt_R₀ : ‖y‖ < R₀ := by
      by_contra hge; push Not at hge
      have hlap_nn : 0 ≤ Δ (w μ) y := laplacian_nonneg_of_isLocalMin (hw_cd μ).contDiffAt hy_locMin
      have hlt_g : g (reflect e μ y) < g y := sub_neg.mp hwy_neg
      have hsub_pos : 0 < g y - g (reflect e μ y) := sub_pos.mpr hlt_g
      have hlip := cubicQuintic_diff_le a b (hg_pos _).le hlt_g.le (hg_pos y).le le_rfl
      rw [abs_of_pos hsub_pos] at hlip
      have hsmall : (3 * |a| * (g y) ^ 2 + (5 * |b| / 2) * (g y) ^ 4) *
          (g y - g (reflect e μ y)) < (lam / 2) * (-w μ y) := by
        simpa only [w, neg_sub] using mul_lt_mul_of_pos_right (hR₀ y hge) hsub_pos
      have hf_diff : f (g y) - f (g (reflect e μ y)) < (lam / 2) * (-w μ y) :=
        (le_abs_self _).trans_lt (hlip.trans_lt hsmall)
      linarith [hw_lap μ y, mul_neg_of_pos_of_neg (half_pos hlam) hwy_neg]
    exact ⟨y, hy_mem, hwy_neg, hy_lt_R₀, by rw [hy_locMin.fderiv_eq_zero, zero_apply]⟩
  have hdichot : ∀ μ : ℝ, (∀ x ∈ Hset μ, 0 ≤ w μ x) →
      (∀ x : ℝ^[d], g (reflect e μ x) = g x) ∨
      ((∀ x ∈ Hset μ, 0 < w μ x) ∧ ∀ x₀ : ℝ^[d], ⟪x₀, e⟫_ℝ = μ → fderiv ℝ g x₀ e < 0) := by
    intro μ hnn
    have hH_open : IsOpen (Hset μ) :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hH_conn : IsPreconnected (Hset μ) := by
      have hH_eq : Hset μ = {x : ℝ^[d] | μ < (InnerProductSpace.toDual ℝ ℝ^[d] e) x} := by
        ext x; simp [Hset, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact hH_eq ▸ (convex_halfSpace_gt (InnerProductSpace.toDual ℝ ℝ^[d] e).isLinear μ
        ).isPreconnected
    have hsuper : ∀ x ∈ Hset μ, Δ (w μ) x + fderiv ℝ (w μ) x 0 ≤ (lam + L_f) * w μ x := by
      intro x hx
      simp only [map_zero, add_zero]; rw [hw_lap μ x]
      have hlip := cubicQuintic_diff_le a b (hg_pos x).le (hg_le_M x)
        (hg_pos (reflect e μ x)).le (hg_le_M (reflect e μ x))
      rw [abs_of_nonneg (hnn x hx)] at hlip
      have hneg_le : -(f (g (reflect e μ x)) - f (g x)) ≤ L_f * w μ x :=
        (neg_le_abs _).trans hlip
      linarith
    by_cases hzero : ∃ x₀ ∈ Hset μ, w μ x₀ = 0
    · left
      obtain ⟨x₀, hx₀_mem, hx₀_0⟩ := hzero
      have hconst := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        (u := w μ) (b := fun _ ↦ (0 : ℝ^[d])) (c := fun _ ↦ lam + L_f) hH_open hx₀_mem hH_conn
        (fun x _ ↦ (hw_cd μ).contDiffAt) (fun _ _ ↦ hc_nn) (fun _ _ ↦ isBoundedUnder_const)
        (fun _ _ ↦ isBoundedUnder_const) hsuper hx₀_0.le (fun x hx ↦ hx₀_0 ▸ hnn x hx)
      intro x
      rcases lt_trichotomy μ ⟪x, e⟫_ℝ with hgt | hEq | hlt
      · exact sub_eq_zero.mp (by simpa only [Function.const_apply, hx₀_0] using hconst hgt)
      · exact congrArg g (reflect_eq_self_of_inner hEq.symm)
      · have href : reflect e μ x ∈ Hset μ := by
          change μ < ⟪reflect e μ x, e⟫_ℝ; rw [inner_reflect he]; linarith
        exact (sub_eq_zero.mp (by
          simpa only [Function.const_apply, hx₀_0, w, reflect_invol he] using hconst href)).symm
    · right
      have hpos : ∀ x ∈ Hset μ, 0 < w μ x := fun x hx ↦
        lt_of_le_of_ne (hnn x hx) fun h0 ↦ hzero ⟨x, hx, h0.symm⟩
      refine ⟨hpos, fun x₀ hx₀ ↦ ?_⟩
      let y0 : ℝ^[d] := x₀ + e
      have hin_y0 : ∀ z : ℝ^[d], μ + 1 - ‖z - y0‖ ≤ ⟪z, e⟫_ℝ := fun z ↦ by
        have hcs : ⟪y0 - z, e⟫_ℝ ≤ ‖z - y0‖ := by
          simpa only [he, mul_one, norm_sub_rev] using real_inner_le_norm (y0 - z) e
        have hy0e : ⟪y0, e⟫_ℝ = μ + 1 := by
          dsimp only [y0]; rw [inner_add_left, hx₀, real_inner_self_eq_norm_sq, he, one_pow]
        rw [inner_sub_left, hy0e] at hcs; linarith
      have hball_sub : ball y0 1 ⊆ Hset μ := fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz; change μ < ⟪z, e⟫_ℝ; linarith [hin_y0 z]
      have hsphere_ge : ∀ z ∈ sphere y0 1, 0 ≤ w μ z := fun z hz ↦ by
        rw [mem_sphere, dist_eq_norm] at hz
        rcases eq_or_lt_of_le (show μ ≤ ⟪z, e⟫_ℝ by linarith [hin_y0 z]) with hEq | hlt
        · simp [w, reflect_eq_self_of_inner hEq.symm]
        · exact hnn z hlt
      have hx₀_eq : y0 + (1 : ℝ) • (-e) = x₀ := by
        dsimp only [y0]; rw [one_smul, add_neg_cancel_right]
      have hwx₀ : w μ x₀ = 0 := by simp [w, reflect_eq_self_of_inner hx₀]
      have hhopf := fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball_of_ge_sphere
        (u := w μ) (b := fun _ ↦ (0 : ℝ^[d])) (c := fun _ ↦ lam + L_f)
        (y := y0) (e := -e) (R := 1) (β := 0) (γ := lam + L_f) zero_lt_one (by rw [norm_neg, he])
        (hw_cd μ).continuous.continuousOn (fun z _ ↦ (hw_cd μ).contDiffAt)
        ((hw_cd μ).differentiable (by norm_num) _) (fun _ _ ↦ hc_nn) (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ by simp) (fun z hz ↦ hsuper z (hball_sub hz)) (by rw [hx₀_eq, hwx₀])
        (fun z hz ↦ by rw [hx₀_eq, hwx₀]; exact hpos z (hball_sub hz))
        (fun z hz ↦ by rw [hx₀_eq, hwx₀]; exact hsphere_ge z hz)
      rw [hx₀_eq, map_neg] at hhopf
      have hfd_w : fderiv ℝ (w μ) x₀ e = -2 * fderiv ℝ g x₀ e := by
        dsimp only [w]
        rw [fderiv_reflect_sub_apply he μ hg_cd x₀, reflect_eq_self_of_inner hx₀]; ring
      linarith
  let Λ : Set ℝ := {ν : ℝ | ∀ μ ≥ ν, ∀ x ∈ Hset μ, 0 ≤ w μ x}
  have hR₀_mem : R₀ ∈ Λ := fun μ hμ x hx ↦ by
    by_contra hneg; push Not at hneg
    obtain ⟨y, hy_mem, _, hy_lt, _⟩ := hneg_min μ ⟨x, hx, hneg⟩
    have hcs : ⟪y, e⟫_ℝ ≤ ‖y‖ := by simpa only [he, mul_one] using real_inner_le_norm y e
    linarith [show μ < ⟪y, e⟫_ℝ from hy_mem]
  have hΛ_bdd : BddBelow Λ := by
    have hev := (cobounded_eq_cocompact (α := ℝ^[d]) ▸ hg_lim).eventually
      (Iio_mem_nhds (hg_pos 0))
    obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    refine ⟨-(max R1 1) / 2 - 1, fun ν hν ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hm : 0 < max R1 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h0_mem : (0 : ℝ^[d]) ∈ Hset ν := by
      change ν < ⟪(0 : ℝ^[d]), e⟫_ℝ; rw [inner_zero_left]; linarith
    have hnorm0 : R1 < ‖reflect e ν 0‖ := by
      rw [show reflect e ν 0 = (2 * ν) • e by simp [reflect], norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, abs_of_neg (by linarith)]
      linarith [le_max_left R1 1]
    have hnn := hν ν le_rfl 0 h0_mem
    dsimp only [w] at hnn; linarith [hR1 hnorm0.le]
  let μ₀ : ℝ := sInf Λ
  have hμ₀_nn : ∀ x ∈ Hset μ₀, 0 ≤ w μ₀ x := fun x hx ↦ by
    have hcont_μ : Continuous (fun μ : ℝ ↦ w μ x) :=
      (hg_cd.continuous.comp (continuous_const.add
        ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const))).sub
        continuous_const
    have hseq : ∀ n : ℕ, ∃ ν ∈ Λ, ν < μ₀ + 1 / (n + 1 : ℝ) ∧ ν < ⟪x, e⟫_ℝ := fun n ↦ by
      have hpos : 0 < min (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - μ₀) :=
        lt_min (div_pos zero_lt_one (Nat.cast_add_one_pos n)) (sub_pos.mpr hx)
      obtain ⟨ν, hνΛ, hνlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ (lt_add_of_pos_right μ₀ hpos)
      exact ⟨ν, hνΛ, by linarith [min_le_left (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - μ₀)],
        by linarith [min_le_right (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - μ₀)]⟩
    let νs : ℕ → ℝ := fun n ↦ (hseq n).choose
    have hν_tendsto : Tendsto νs atTop (𝓝 μ₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := μ₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ csInf_le hΛ_bdd (hseq n).choose_spec.1) (fun n ↦ (hseq n).choose_spec.2.1.le)
    exact ge_of_tendsto ((hcont_μ.tendsto μ₀).comp hν_tendsto)
      (Eventually.of_forall fun n ↦ (hseq n).choose_spec.1 (νs n) le_rfl x
        (hseq n).choose_spec.2.2)
  have hsymm : ∀ x : ℝ^[d], g (reflect e μ₀ x) = g x := by
    rcases hdichot μ₀ hμ₀_nn with hsym | ⟨hpos, hhopf⟩
    · exact hsym
    · exfalso
      have hfail : ∀ k : ℕ, ∃ μ : ℝ, μ₀ - 1 / (k + 1 : ℝ) ≤ μ ∧ μ < μ₀ ∧
          ∃ x ∈ Hset μ, w μ x < 0 := fun k ↦ by
        have hnot : μ₀ - 1 / (k + 1 : ℝ) ∉ Λ := fun hmem ↦ by
          linarith [csInf_le hΛ_bdd hmem, show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
        simp only [Λ, mem_ofPred_eq, not_forall, not_le] at hnot
        obtain ⟨μ, hμge, x, hx, hneg⟩ := hnot
        refine ⟨μ, hμge, ?_, x, hx, hneg⟩
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith [hμ₀_nn x hx]
        · obtain ⟨ν, hνΛ, hνlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ hgt
          linarith [hνΛ μ hνlt.le x hx]
      let μk : ℕ → ℝ := fun k ↦ (hfail k).choose
      have hμ_lim : Tendsto μk atTop (𝓝 μ₀) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using
            (tendsto_const_nhds (x := μ₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
          tendsto_const_nhds (fun k ↦ (hfail k).choose_spec.1)
          (fun k ↦ (hfail k).choose_spec.2.1.le)
      have hy_ex : ∀ k : ℕ, ∃ y ∈ Hset (μk k), w (μk k) y < 0 ∧ ‖y‖ < R₀ ∧
          fderiv ℝ (w (μk k)) y e = 0 := fun k ↦ hneg_min (μk k) (hfail k).choose_spec.2.2
      let yk : ℕ → ℝ^[d] := fun k ↦ (hy_ex k).choose
      obtain ⟨yStar, _, ψ, hψ_mono, hy_lim⟩ :=
        (isCompact_closedBall (0 : ℝ^[d]) R₀).tendsto_subseq
          (fun k ↦ mem_closedBall_zero_iff.mpr (hy_ex k).choose_spec.2.2.1.le)
      have hμψ_lim : Tendsto (μk ∘ ψ) atTop (𝓝 μ₀) := hμ_lim.comp hψ_mono.tendsto_atTop
      have hy_in_lim : Tendsto (fun k ↦ ⟪yk (ψ k), e⟫_ℝ) atTop (𝓝 ⟪yStar, e⟫_ℝ) :=
        ((continuous_id.inner continuous_const).tendsto yStar).comp hy_lim
      have hinner_ge : μ₀ ≤ ⟪yStar, e⟫_ℝ := le_of_tendsto_of_tendsto hμψ_lim hy_in_lim
        (Eventually.of_forall fun k ↦ (hy_ex (ψ k)).choose_spec.1.le)
      have href_lim : Tendsto (fun k ↦ reflect e (μk (ψ k)) (yk (ψ k))) atTop
          (𝓝 (reflect e μ₀ yStar)) :=
        hy_lim.add (((tendsto_const_nhds.mul (hμψ_lim.sub hy_in_lim))).smul tendsto_const_nhds)
      have hw_le0 : w μ₀ yStar ≤ 0 := le_of_tendsto
        (((hg_cd.continuous.tendsto _).comp href_lim).sub
          ((hg_cd.continuous.tendsto _).comp hy_lim))
        (Eventually.of_forall fun k ↦ (hy_ex (ψ k)).choose_spec.2.1.le)
      rcases eq_or_lt_of_le hinner_ge with hEq | hgt
      · have hfd_cont : Continuous (fun z : ℝ^[d] ↦ fderiv ℝ g z e) :=
          (hg_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
        have hfd_lim : Tendsto (fun k ↦ -fderiv ℝ g (reflect e (μk (ψ k)) (yk (ψ k))) e -
            fderiv ℝ g (yk (ψ k)) e) atTop
            (𝓝 (-fderiv ℝ g (reflect e μ₀ yStar) e - fderiv ℝ g yStar e)) :=
          (((hfd_cont.tendsto _).comp href_lim).neg).sub ((hfd_cont.tendsto _).comp hy_lim)
        have hfd_zero : ∀ k : ℕ, -fderiv ℝ g (reflect e (μk (ψ k)) (yk (ψ k))) e -
            fderiv ℝ g (yk (ψ k)) e = 0 := fun k ↦
          (fderiv_reflect_sub_apply he (μk (ψ k)) hg_cd (yk (ψ k))).symm.trans
            (hy_ex (ψ k)).choose_spec.2.2.2
        have hlim0 : -fderiv ℝ g (reflect e μ₀ yStar) e - fderiv ℝ g yStar e = 0 :=
          tendsto_nhds_unique hfd_lim (tendsto_const_nhds.congr fun k ↦ (hfd_zero k).symm)
        rw [reflect_eq_self_of_inner hEq.symm] at hlim0
        linarith [hhopf yStar hEq.symm]
      · linarith [hpos yStar hgt]
  have hgt_neg : ∀ x : ℝ^[d], μ₀ < ⟪x, e⟫_ℝ → fderiv ℝ g x e < 0 := fun x hx ↦ by
    let μ : ℝ := ⟪x, e⟫_ℝ
    obtain ⟨ν, hνΛ, hνlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ (show μ₀ < μ from hx)
    rcases hdichot μ (hνΛ μ hνlt.le) with hsym_μ | ⟨_, hhopf_μ⟩
    · exfalso
      let δ : ℝ := 2 * (μ - μ₀)
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [show μ₀ < μ from hx]
      have hshift : ∀ z : ℝ^[d], g (z + δ • e) = g z := fun z ↦ by
        have hcomp : reflect e μ (reflect e μ₀ z) = z + δ • e := by
          dsimp only [reflect, δ]
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, add_assoc, ← add_smul]
          congr 2; ring
        rw [← hcomp, hsym_μ, hsymm]
      have hper : ∀ k : ℕ, g ((k : ℝ) • (δ • e)) = g 0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, hshift, ih]
      have hev := (cobounded_eq_cocompact (α := ℝ^[d]) ▸ hg_lim).eventually
        (Iio_mem_nhds (hg_pos 0))
      obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
      obtain ⟨k, hk⟩ := exists_nat_gt (max R 0 / δ)
      have hnorm_k : R < ‖(k : ℝ) • (δ • e)‖ := by
        rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hδ_pos]
        linarith [(div_lt_iff₀ hδ_pos).mp hk, le_max_left R 0]
      linarith [hR hnorm_k.le, hper k]
    · exact hhopf_μ x rfl
  refine ⟨μ₀, hsymm, hgt_neg, fun x hx ↦ ?_⟩
  have h1 : fderiv ℝ (fun z ↦ g (reflect e μ₀ z)) x e = fderiv ℝ g x e := by
    rw [show (fun z ↦ g (reflect e μ₀ z)) = g from funext hsymm]
  rw [fderiv_comp_reflect_apply he μ₀ hg_cd x] at h1
  linarith [hgt_neg (reflect e μ₀ x) (by rw [inner_reflect he]; linarith)]

/-- **Gidas--Ni--Nirenberg moving-plane radial symmetry and strict radial decrease** for every
positive decaying $C^2(\mathbb{R}^d)$ solution ($d \ge 1$) of
$-\Delta g + \lambda g = a g^3 - \frac{b}{2} g^5$ with $\lambda > 0$. -/
theorem cubicQuintic_movingPlanes_radial {d : ℕ} (hd1 : 1 ≤ d) {a b lam : ℝ} (hlam : 0 < lam)
    {g : ℝ^[d] → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[d], 0 < g x)
    (hg_pde : ∀ x : ℝ^[d], -Δ g x + lam * g x = a * g x ^ 3 - (b / 2) * g x ^ 5)
    (hg_lim : Tendsto g (cocompact ℝ^[d]) (𝓝 0)) :
    ∃ (y : ℝ^[d]) (φ : ℝ → ℝ),
      ContDiff ℝ 2 φ ∧ (∀ r : ℝ, 0 ≤ r → 0 < φ r) ∧ StrictAntiOn φ (Ici 0) ∧
      (∀ x : ℝ^[d], g x = φ ‖x - y‖) ∧ deriv φ 0 = 0 := by
  obtain ⟨y, hy_max⟩ : ∃ y : ℝ^[d], ∀ x : ℝ^[d], g x ≤ g y := by
    have hev := (cobounded_eq_cocompact (α := ℝ^[d]) ▸ hg_lim).eventually
      (Iio_mem_nhds (hg_pos 0))
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : ℝ^[d]) (max R 1)).exists_isMaxOn
      (nonempty_closedBall.mpr (by positivity)) hg_cd.continuous.continuousOn
    refine ⟨y, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ max R 1
    · exact hy (mem_closedBall_zero_iff.mpr hx)
    · push Not at hx
      exact (hR (le_trans (le_max_left R 1) hx.le)).le.trans
        (hy (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)))
  have hy_fderiv : fderiv ℝ g y = 0 := IsLocalMax.fderiv_eq_zero (Eventually.of_forall hy_max)
  let h : ℝ^[d] → ℝ := fun x ↦ g (x + y)
  have hh_symm : ∀ e : ℝ^[d], ‖e‖ = 1 → (∀ x : ℝ^[d], h (reflectVec e x) = h x) ∧
      (∀ x : ℝ^[d], 0 < ⟪x, e⟫_ℝ → fderiv ℝ g (x + y) e < 0) := fun e he ↦ by
    obtain ⟨μ₀, hsym, hneg, hpos⟩ :=
      movingPlanes_cubicQuintic_direction hlam hg_cd hg_pos hg_pde hg_lim he
    have hμ_eq : μ₀ = ⟪y, e⟫_ℝ := by
      rcases lt_trichotomy μ₀ ⟪y, e⟫_ℝ with hlt | hEq | hgt
      · exact False.elim (lt_irrefl 0 (by simpa [hy_fderiv] using hneg y hlt))
      · exact hEq
      · exact False.elim (lt_irrefl 0 (by simpa [hy_fderiv] using hpos y hgt))
    refine ⟨fun x ↦ ?_, fun x hx ↦ hneg (x + y) (by rw [inner_add_left, hμ_eq]; linarith)⟩
    have h1 : reflectVec e x + y = reflect e μ₀ (x + y) := by
      rw [hμ_eq]; dsimp only [reflectVec, reflect]
      rw [inner_add_left, sub_add_cancel_right, mul_neg, neg_smul, sub_eq_add_neg, add_right_comm]
    dsimp only [h]; rw [h1, hsym]
  have hh_radial : ∀ x₁ x₂ : ℝ^[d], ‖x₁‖ = ‖x₂‖ → h x₁ = h x₂ := fun x₁ x₂ hnorm ↦ by
    by_cases heq : x₁ = x₂
    · rw [heq]
    · have hne : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      let e : ℝ^[d] := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
      have he : ‖e‖ = 1 := by
        dsimp only [e]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr heq))), inv_mul_cancel₀ hne]
      have href : reflectVec e x₁ = x₂ := by
        have h2in : 2 * ⟪x₁, x₁ - x₂⟫_ℝ = ‖x₁ - x₂‖ ^ 2 := by
          have h1 := norm_sub_sq_real x₁ x₂
          have h2 : ⟪x₁, x₁ - x₂⟫_ℝ = ‖x₁‖ ^ 2 - ⟪x₁, x₂⟫_ℝ := by
            rw [inner_sub_right, real_inner_self_eq_norm_sq]
          rw [hnorm] at h1 h2; linarith
        dsimp only [reflectVec, e]
        rw [real_inner_smul_right, smul_smul,
          show 2 * (‖x₁ - x₂‖⁻¹ * ⟪x₁, x₁ - x₂⟫_ℝ) * ‖x₁ - x₂‖⁻¹ =
            (2 * ⟪x₁, x₁ - x₂⟫_ℝ) * (‖x₁ - x₂‖⁻¹ * ‖x₁ - x₂‖⁻¹) by ring,
          h2in, show ‖x₁ - x₂‖ ^ 2 * (‖x₁ - x₂‖⁻¹ * ‖x₁ - x₂‖⁻¹) = 1 by field_simp [hne],
          one_smul, sub_sub_cancel]
      rw [← href, (hh_symm e he).1]
  let e0 : ℝ^[d] := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let φ : ℝ → ℝ := fun r ↦ h (r • e0)
  have hlin : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s • e0) e0 r := fun r ↦
    ((hasDerivAt_id r).smul_const e0).congr_deriv (one_smul ℝ e0)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (hg_cd.comp (contDiff_id.add contDiff_const)).comp (contDiff_id.smul contDiff_const)
  have hφ_rep : ∀ x : ℝ^[d], g x = φ ‖x - y‖ := fun x ↦ by
    have hnorm : ‖x - y‖ = ‖‖x - y‖ • e0‖ := by
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa only [h, sub_add_cancel] using hh_radial (x - y) (‖x - y‖ • e0) hnorm
  have hφ_deriv : ∀ r : ℝ, deriv φ r = fderiv ℝ g (r • e0 + y) e0 := fun r ↦ by
    have hadd : HasFDerivAt (fun z : ℝ^[d] ↦ z + y) (ContinuousLinearMap.id ℝ ℝ^[d]) (r • e0) :=
      (hasFDerivAt_id (r • e0)).add_const y
    have h1 : HasFDerivAt h (fderiv ℝ g (r • e0 + y)) (r • e0) := by
      change HasFDerivAt (g ∘ fun z : ℝ^[d] ↦ z + y) (fderiv ℝ g (r • e0 + y)) (r • e0)
      simpa only [ContinuousLinearMap.comp_id] using
        (hg_cd.differentiable (by norm_num) (r • e0 + y)).hasFDerivAt.comp (r • e0) hadd
    exact (h1.comp_hasDerivAt r (hlin r)).deriv
  have hφ_d0 : deriv φ 0 = 0 := by rw [hφ_deriv 0, zero_smul, zero_add, hy_fderiv, zero_apply]
  refine ⟨y, φ, hφ_cd, fun _ _ ↦ hg_pos _,
    strictAntiOn_of_deriv_neg (convex_Ici 0) hφ_cd.continuous.continuousOn fun r hr ↦ ?_,
    hφ_rep, hφ_d0⟩
  rw [hφ_deriv r]
  refine (hh_symm e0 he0).2 (r • e0) ?_
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he0, one_pow, mul_one]
  simpa only [interior_Ici, mem_Ioi] using hr

end MovingPlanes

section RadialMinimizerProfiles

private lemma value_smul_w1p0_ae {d : ℕ} (c : ℝ) (z : H₀¹(⊤Ω[d])) :
    (W1p.value ((c • z : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ c * W1p.value (z : H¹(⊤Ω[d])) x := by
  have hcoe : ((c • z : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) = c • (z : H¹(⊤Ω[d])) := rfl
  have h0 := W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[d]) (p := 2) c (z : H¹(⊤Ω[d]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h0
  exact h0.mono fun x hx ↦ (congrArg (fun f : H¹(⊤Ω[d]) ↦ W1p.value f x) hcoe).trans
    (hx.trans (by simp only [Pi.smul_apply, smul_eq_mul]))

/-- **Radial symmetry and strict radial decrease up to sign and translation** for every NLS
minimizer in dimensions $1 \le d \le 2$ with $b \ge 0$. -/
theorem exists_radial_profile_of_isNLSMinimizer {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b : ℝ} (hb : 0 ≤ b) (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hu : IsNLSMinimizer d a b u) :
    ∃ (y : ℝ^[d]) (σ : ℝ) (φ : ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ ContDiff ℝ 2 φ ∧ (∀ r : ℝ, 0 ≤ r → 0 < φ r) ∧
      StrictAntiOn φ (Ici 0) ∧
      ((W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] fun x ↦ σ * φ ‖x - y‖) := by
  obtain ⟨lam, hlam_pos, hsol⟩ : ∃ lam : ℝ, 0 < lam ∧ IsWeakCubicQuinticSol d a b lam u :=
    ⟨_, exists_pos_freq_isWeakCubicQuinticSol_of_isNLSMinimizer hd1 hd2 hb hbdd hu⟩
  have hsol_abs := IsWeakCubicQuinticSol.absW1p0_same_freq hd1 hd2 hb hbdd hu hsol
  obtain ⟨_, _, hga_pde, hga_lim⟩ := exists_classicalC2_of_isWeakCubicQuinticSol hd1 hd2 hsol_abs
  obtain ⟨_, hga_cd, hug, _, hga_pos, hdichot⟩ :=
    exists_classicalC2_sign_dichotomy_of_isNLSMinimizer hd1 hd2 hb hbdd hu
  obtain ⟨y, φ, hφ_cd, hφ_pos, hφ_anti, hφ_rep, _⟩ :=
    cubicQuintic_movingPlanes_radial hd1 hlam_pos hga_cd hga_pos hga_pde hga_lim
  rcases hdichot with hpos_br | hneg_br
  · refine ⟨y, 1, φ, Or.inl rfl, hφ_cd, hφ_pos, hφ_anti, hug.mono fun x hx ↦ ?_⟩
    dsimp only; rw [hx, (hpos_br x).1, hφ_rep x, one_mul]
  · refine ⟨y, -1, φ, Or.inr rfl, hφ_cd, hφ_pos, hφ_anti, hug.mono fun x hx ↦ ?_⟩
    dsimp only; rw [hx, (hneg_br x).1, hφ_rep x, neg_one_mul]

/-- **Positive radial $C^2$ profile** for every almost-everywhere nonnegative NLS minimizer in
dimensions $1 \le d \le 2$ with $b \ge 0$. -/
theorem exists_pos_radial_profile_of_isNLSMinimizer_ae_nonneg {d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2) {a b : ℝ} (hb : 0 ≤ b)
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hu : IsNLSMinimizer d a b u)
    (hnn : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x) :
    ∃ (y : ℝ^[d]) (φ : ℝ → ℝ),
      ContDiff ℝ 2 φ ∧ (∀ r : ℝ, 0 ≤ r → 0 < φ r) ∧ StrictAntiOn φ (Ici 0) ∧
      ((W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] fun x ↦ φ ‖x - y‖) := by
  obtain ⟨y, σ, φ, hσ, hφ_cd, hφ_pos, hφ_anti, hae⟩ :=
    exists_radial_profile_of_isNLSMinimizer hd1 hd2 hb hbdd hu
  rcases hσ with rfl | rfl
  · exact ⟨y, φ, hφ_cd, hφ_pos, hφ_anti, hae.mono fun _ hx ↦ by simpa only [one_mul] using hx⟩
  · exfalso
    obtain ⟨x₀, hx₀_nn, hx₀_eq⟩ := (hnn.and hae).exists
    linarith [hφ_pos ‖x₀ - y‖ (norm_nonneg _)]

/-- **Unconditional radial monotonicity of the translated squared density**: for every NLS
minimizer $u$ ($1 \le d \le 2$, $b \ge 0$), some spatial translate of $u^2$ agrees almost
everywhere with a strictly positive, radially decreasing profile $\psi(\|x\|)$. -/
theorem exists_translate_sq_ae_radial_antitone_of_isNLSMinimizer {d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2) {a b : ℝ} (hb : 0 ≤ b)
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hu : IsNLSMinimizer d a b u) :
    ∃ (y : ℝ^[d]) (ψ : ℝ → ℝ),
      (∀ r : ℝ, 0 ≤ r → 0 < ψ r) ∧ AntitoneOn ψ (Ici 0) ∧
      ((fun x : ℝ^[d] ↦ W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ 2)
        =ᵐ[volume] fun x ↦ ψ ‖x‖) := by
  obtain ⟨y₀, σ, φ, hσ, _, hφ_pos, hφ_anti, hae⟩ :=
    exists_radial_profile_of_isNLSMinimizer hd1 hd2 hb hbdd hu
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨-y₀, fun r ↦ φ r ^ 2, fun r hr ↦ sq_pos_of_pos (hφ_pos r hr),
    fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
      pow_le_pow_left₀ (hφ_pos r₂ hr₂).le (hφ_anti.antitoneOn hr₁ hr₂ hr₁₂) 2, ?_⟩
  have hcomp := (measurePreserving_sub_right (volume : Measure ℝ^[d]) (-y₀)
    ).quasiMeasurePreserving.ae_eq_comp hae
  filter_upwards [W1p0.value_translateUniv_ae (-y₀) u, hcomp] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2 ⊢
  rw [hx1, hx2, show x - -y₀ - y₀ = x by abel, mul_pow, hσ2, one_mul]

/-- **Existence of an everywhere strictly negative $C^2$ NLS minimizer** in the subcritical 1D
and stabilized supercritical 2D parameter regimes, witnessing that sign nonnegativity of NLS
minimizers holds only up to the global sign symmetry $u \mapsto -u$. -/
theorem exists_neg_c2_nlsMinimizer {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℝ}
    (hreg : (d = 1 ∧ 0 < a ∧ 0 ≤ b) ∨ (d = 2 ∧ aStar < a ∧ 0 < b)) :
    ∃ (u : H₀¹(⊤Ω[d])) (g : ℝ^[d] → ℝ),
      IsNLSMinimizer d a b u ∧ ContDiff ℝ 2 g ∧
      ((W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] g) ∧
      (∀ x : ℝ^[d], g x < 0) ∧ ¬ (∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x) := by
  have hb : 0 ≤ b := hreg.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2.le)
  have hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1) :=
    hreg.elim (fun h ↦ bddBelow_nlsEnergy_massSphere hd1 hd2 a hb (Or.inl h.1))
      (fun h ↦ bddBelow_nlsEnergy_massSphere hd1 hd2 a hb (Or.inr (Or.inl h.2.2)))
  obtain ⟨u₀, hu₀⟩ := exists_nlsMinimizer hd1 hd2 hreg
  obtain ⟨_, hga_cd, _, huga, hga_pos, _⟩ :=
    exists_classicalC2_sign_dichotomy_of_isNLSMinimizer hd1 hd2 hb hbdd hu₀
  let u : H₀¹(⊤Ω[d]) := -absW1p0 u₀
  let g : ℝ^[d] → ℝ := fun x ↦ -TauCeti.MeasureTheory.preciseRepresentative volume
    (W1p.value (absW1p0 u₀ : H¹(⊤Ω[d]))) x
  have hneg_val : (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      -(W1p.value (absW1p0 u₀ : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
    simpa only [u, Submodule.coe_neg, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_neg_ae (absW1p0 u₀ : H¹(⊤Ω[d]))
  have hu_ae : (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] g := by
    filter_upwards [hneg_val, huga] with x hx1 hx2
    dsimp only [g]; rw [hx1, Pi.neg_apply, hx2]
  have hg_neg : ∀ x : ℝ^[d], g x < 0 := fun x ↦ neg_lt_zero.mpr (hga_pos x)
  refine ⟨u, g, (hu₀.absW1p0 hbdd).neg, hga_cd.neg, hu_ae, hg_neg, fun hnn ↦ ?_⟩
  obtain ⟨x₀, hx₀_nn, hx₀_eq⟩ := (hnn.and hu_ae).exists
  linarith [hg_neg x₀]

/-- **Positive $C^2$ strictly radially decreasing profile** of the $L^2$-normalized 2D Weinstein
ground state $Q_0$. -/
theorem exists_radial_profile_weinsteinNormalizedGroundState :
    ∃ (y : ℝ^[2]) (φ : ℝ → ℝ),
      ContDiff ℝ 2 φ ∧ (∀ r : ℝ, 0 ≤ r → 0 < φ r) ∧ StrictAntiOn φ (Ici 0) ∧
      ((W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) : ℝ^[2] → ℝ)
        =ᵐ[volume] fun x ↦ φ ‖x - y‖) := by
  obtain ⟨w, w_rad, _, hw_cd, _, hw_pos, hw_anti, hw_ae, hw_uniq, _⟩ :=
    kwong_fixedFreq_uniqueness_proof
      (isEnergySubcritical_massCritical (by decide : 1 ≤ 2)) one_pos
  obtain ⟨y, hy⟩ := hw_uniq (weinsteinGroundState 2 (by decide))
    (weinsteinGroundState_ne_zero (by decide))
    (weinsteinGroundState_ae_nonneg (by decide))
    (weinsteinGroundState_isAutonomousLimitSol (by decide))
  have hc : 0 < (√aStar)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr aStar_pos)
  refine ⟨y, fun r ↦ (√aStar)⁻¹ * w_rad r, contDiff_const.mul hw_cd,
    fun r hr ↦ mul_pos hc (hw_pos r hr),
    fun r₁ hr₁ r₂ hr₂ hlt ↦ mul_lt_mul_of_pos_left (hw_anti hr₁ hr₂ hlt) hc, ?_⟩
  have hwgs_fn : (W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) : ℝ^[2] → ℝ) =
      W1p.value (((√aStar)⁻¹ • W1p0.translateUniv y w : H₀¹(⊤Ω[2])) : H¹(⊤Ω[2])) :=
    congrArg (fun z : H₀¹(⊤Ω[2]) ↦ (W1p.value (z : H¹(⊤Ω[2])) : ℝ^[2] → ℝ))
      (weinsteinNormalizedGroundState_def.trans (congrArg _ hy))
  have hsmul := value_smul_w1p0_ae (√aStar)⁻¹ (W1p0.translateUniv y w)
  have hcomp := (measurePreserving_sub_right (volume : Measure ℝ^[2]) y
    ).quasiMeasurePreserving.ae_eq_comp hw_ae
  filter_upwards [hsmul, W1p0.value_translateUniv_ae y w, hcomp] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3 ⊢
  exact (congrFun hwgs_fn x).trans (hx1.trans (by rw [hx2, hx3]))

end RadialMinimizerProfiles

end Papers.arxiv_2608_29876
