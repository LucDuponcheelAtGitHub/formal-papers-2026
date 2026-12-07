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

public import PaperLib.Analysis.SemilinearEllipticSplitting.EulerLagrange
public import PaperLib.Analysis.SemilinearEllipticSplitting.WeinsteinGagliardoNirenberg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Variational Setup, Weinstein Constant, and Thomas--Fermi Model for 1D/2D Bose Gases

Foundational Sobolev $L^q$ embeddings ($d \in \{1, 2\}$), the cubic--quintic nonlinear
Schrödinger (NLS) energy functional $\mathcal{E}_{a,b}^{\mathrm{NLS}}$ and mass-constrained
infimum $E_{a,b}^{\mathrm{NLS}}$, Weinstein's sharp 2D Gagliardo--Nirenberg constant $a_*$ and
normalized ground state $Q_0$, coercivity and parameter/mass rescaling laws, and the
Thomas--Fermi (TF) variational problem $E_{a,b}^{\mathrm{TF}}$ with its explicit radial
canonical minimizer $\varrho_{a,b}^{\mathrm{TF}}$.

## Main declarations

* **Sobolev $L^q$ integrability (`1 ≤ d ∧ d ≤ 2`)**:
  `memLp_value_of_ge_two`,
  `integrable_pow_two_value`,
  `integral_pow_two_value_eq`,
  `integrable_pow_four_value`,
  `integrable_pow_six_value`.
* **Cubic--quintic NLS energy and minimizers**:
  `nlsEnergy`, `nlsEnergy_def`,
  `nlsEnergy_zero`, `nlsEnergy_neg`,
  `nlsEnergy_translateUniv`, `nlsEnergy_fiberDilateUniv`,
  `nlsEnergy_absW1p0_le`, `nlsInfEnergy`,
  `nlsInfEnergy_def`, `IsNLSMinimizer`,
  `isNLSMinimizer_def`, `isNLSMinimizer_iff`,
  `IsNLSMinimizer.mem_massSphere`,
  `IsNLSMinimizer.energy_eq`, `IsNLSMinimizer.neg`,
  `IsNLSMinimizer.translateUniv`,
  `IsNLSMinimizer.absW1p0`.
* **Weinstein constant and normalized 2D ground state**:
  `aStar`, `aStar_def`, `aStar_pos`,
  `weinstein_gagliardoNirenberg_2d`,
  `IsWeinsteinOptimizer`, `isWeinsteinOptimizer_def`,
  `isWeinsteinOptimizer_iff`,
  `weinsteinNormalizedGroundState`,
  `weinsteinNormalizedGroundState_def`,
  `weinsteinNormalizedGroundState_mem_massSphere`,
  `weinsteinNormalizedGroundState_ne_zero`,
  `weinsteinNormalizedGroundState_ae_nonneg`,
  `weinsteinNormalizedGroundState_norm_gradient_sq`,
  `weinsteinNormalizedGroundState_integral_pow_four`,
  `weinsteinNormalizedGroundState_integral_pow_six_pos`,
  `weinsteinNormalizedGroundState_isWeinsteinOptimizer`.
* **Coercivity, lower boundedness, mass scaling, and 1D/2D parameter rescalings**:
  `nonempty_nlsEnergy_massSphere`,
  `exists_nlsEnergy_coercive_1d`,
  `exists_nlsEnergy_coercive_2d`,
  `bddBelow_nlsEnergy_massSphere_1d`,
  `bddBelow_nlsEnergy_massSphere_2d`,
  `nlsInfEnergy_le_of_mem_massSphere`,
  `nlsEnergy_scaling_mass`,
  `mul_nlsInfEnergy_le_nlsEnergy`,
  `mul_nlsInfEnergy_lt_nlsEnergy`,
  `nlsEnergy_1d_scaling`, `nlsEnergy_1d_inv_scaling`,
  `nlsInfEnergy_1d_scaling`, `isNLSMinimizer_1d_scaling`,
  `isNLSMinimizer_1d_inv_scaling`,
  `nlsEnergy_2d_scaling`, `nlsEnergy_2d_inv_scaling`,
  `nlsInfEnergy_2d_scaling`, `isNLSMinimizer_2d_scaling`,
  `isNLSMinimizer_2d_inv_scaling`.
* **Thomas--Fermi variational setup, canonical minimizer, and NLS comparison**:
  `tfAdmissible`, `tfAdmissible_def`,
  `tfAdmissible_iff`,
  `tfAdmissible_sq_value_of_mem_massSphere`,
  `tfEnergy`, `tfEnergy_def`,
  `tfEnergy_eq_add_integral_sq`, `bddBelow_tfEnergy`,
  `tfInfEnergy`, `tfInfEnergy_def`,
  `IsTFMinimizer`, `isTFMinimizer_def`,
  `isTFMinimizer_iff`, `unitBallVolume`,
  `unitBallVolume_def`, `unitBallVolume_pos`,
  `volume_ball_eq_unitBallVolume`, `tfRadius`,
  `tfRadius_def`, `tfRadius_pos`,
  `tfRadius_eq_scaling`, `tfCanonicalMinimizer`,
  `tfCanonicalMinimizer_def`,
  `tfCanonicalMinimizer_nonneg`,
  `tfCanonicalMinimizer_eq_scaling`,
  `tfCanonicalMinimizer_radiallySymmetric_antitone`,
  `tfCanonicalMinimizer_eq_of_norm_eq`,
  `tfInfEnergy_le_nlsEnergy`,
  `tfInfEnergy_le_nlsInfEnergy`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{energy:NLS}` — `nlsInfEnergy`, `IsNLSMinimizer`.
* `\label{functional:NLS}` — `nlsEnergy`.
* `\label{ineq:gn}` — `aStar`,
  `weinstein_gagliardoNirenberg_2d`,
  `IsWeinsteinOptimizer`,
  `weinsteinNormalizedGroundState`.
* `\label{energy:TF}` — `tfAdmissible`, `tfInfEnergy`,
  `IsTFMinimizer`.
* `\label{functional:TF}` — `tfEnergy`.
* `\label{energy:TF-scaling}` — `tfRadius_eq_scaling`,
  `tfCanonicalMinimizer_eq_scaling`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section SobolevIntegrability

private lemma abs_rpow_four_eq (r : ℝ) : |r| ^ (4 : ℝ) = r ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]

private lemma abs_rpow_six_eq (r : ℝ) : |r| ^ (6 : ℝ) = r ^ 6 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]

/-- Whole-space $H^1(\mathbb{R}^d) \hookrightarrow L^q(\mathbb{R}^d)$ embedding for
$1 \le d \le 2$ and every finite exponent $q \ge 2$. -/
theorem memLp_value_of_ge_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {q : ℝ} (hq : 2 ≤ q)
    (u : H₀¹(⊤Ω[d])) :
    MemLp (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) (ENNReal.ofReal q) volume :=
  ((kwong_memLp_of_le_sobolevCritical hd1 hq (fun h3 ↦ absurd h3 (by omega))).choose_spec.2 u).1

/-- Integrability of $u^2$ on $\mathbb{R}^d$ for every $u \in H^1(\mathbb{R}^d)$. -/
theorem integrable_pow_two_value {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 2) volume :=
  (Lp.memLp (W1p.value (u : H¹(⊤Ω[d])))).integrable_sq.mono_measure (by simp)

/-- Identity $\int_{\mathbb{R}^d} u(x)^2 \, dx = \|u\|_{L^2(\mathbb{R}^d)}^2$ for
$u \in H^1(\mathbb{R}^d)$. -/
theorem integral_pow_two_value_eq {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 2) = ‖W1p.value (u : H¹(⊤Ω[d]))‖ ^ 2 := by
  simpa only [Opens.coe_top, setIntegral_univ] using
    W1p.integral_value_sq_eq_norm_value_sq (u : H¹(⊤Ω[d]))

/-- Integrability of $u^4$ on $\mathbb{R}^d$ for $1 \le d \le 2$ and $u \in H^1(\mathbb{R}^d)$. -/
theorem integrable_pow_four_value {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (u : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 4) volume := by
  have hm := ((kwong_memLp_of_le_sobolevCritical hd1 (by norm_num : (2 : ℝ) ≤ 4)
    (fun h3 ↦ absurd h3 (by omega))).choose_spec.2 u).2.1
  simpa only [abs_rpow_four_eq] using hm

/-- Integrability of $u^6$ on $\mathbb{R}^d$ for $1 \le d \le 2$ and $u \in H^1(\mathbb{R}^d)$. -/
theorem integrable_pow_six_value {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (u : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 6) volume := by
  have hm := ((kwong_memLp_of_le_sobolevCritical hd1 (by norm_num : (2 : ℝ) ≤ 6)
    (fun h3 ↦ absurd h3 (by omega))).choose_spec.2 u).2.1
  simpa only [abs_rpow_six_eq] using hm

end SobolevIntegrability

section NLSFunctional

/-- Cubic--quintic NLS energy functional
$\mathcal{E}_{a,b}^{\mathrm{NLS}}[u] = \|\nabla u\|_{L^2}^2 - \frac{a}{2} \int u^4 +
\frac{b}{6} \int u^6$ on $H^1(\mathbb{R}^d)$. -/
def nlsEnergy (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d])) : ℝ :=
  ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
    (a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
    (b / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6)

/-- Definitional equality for `nlsEnergy`. -/
theorem nlsEnergy_def (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d])) :
    nlsEnergy d a b u =
      ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
        (a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
        (b / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) := by rfl

private lemma nlsEnergy_eq_of_parts (a b : ℝ) {g₁ g₂ i₄₁ i₄₂ i₆₁ i₆₂ : ℝ}
    (hg : g₁ = g₂) (h4 : i₄₁ = i₄₂) (h6 : i₆₁ = i₆₂) :
    g₁ ^ 2 - (a / 2) * i₄₁ + (b / 6) * i₆₁ = g₂ ^ 2 - (a / 2) * i₄₂ + (b / 6) * i₆₂ := by
  rw [hg, h4, h6]

private lemma nlsEnergy_le_of_parts (a b : ℝ) {g₁ g₂ i₄₁ i₄₂ i₆₁ i₆₂ : ℝ}
    (hg : g₁ ≤ g₂) (hg1 : 0 ≤ g₁) (h4 : i₄₁ = i₄₂) (h6 : i₆₁ = i₆₂) :
    g₁ ^ 2 - (a / 2) * i₄₁ + (b / 6) * i₆₁ ≤ g₂ ^ 2 - (a / 2) * i₄₂ + (b / 6) * i₆₂ := by
  rw [h4, h6]
  have hsq : g₁ ^ 2 ≤ g₂ ^ 2 := (sq_le_sq₀ hg1 (hg1.trans hg)).mpr hg
  linarith

private lemma integral_pow_zero_top (d k : ℕ) (hk : k ≠ 0) :
    (∫ x : ℝ^[d], W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ k) = 0 := by
  have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))) =ᵐ[volume] 0 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))
  have hae : (fun x : ℝ^[d] ↦ W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ k) =ᵐ[volume] 0 :=
    hz.mono fun x hx ↦ by
      change W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ k = 0
      rw [Submodule.coe_zero, W1p.value_zero, hx, Pi.zero_apply, zero_pow hk]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- Vanishing of `nlsEnergy` at $0 \in H^1(\mathbb{R}^d)$. -/
@[simp, grind =] theorem nlsEnergy_zero (d : ℕ) (a b : ℝ) : nlsEnergy d a b 0 = 0 := by
  rw [nlsEnergy_def]
  have hg : ‖W1p.gradient ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ = 0 := by
    rw [Submodule.coe_zero, W1p.gradient_zero, norm_zero]
  have h4 := integral_pow_zero_top d 4 (by decide)
  have h6 := integral_pow_zero_top d 6 (by decide)
  rw [hg, h4, h6]
  ring

private lemma integral_pow_even_neg {d k : ℕ} (hk : Even k) (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ k) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  have hneg : (W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      -(W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
    simpa only [Submodule.coe_neg, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_neg_ae (u : H¹(⊤Ω[d]))
  refine integral_congr_ae (hneg.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, Pi.neg_apply, hk.neg_pow]

/-- Evenness of `nlsEnergy` under $u \mapsto -u$. -/
@[simp, grind =] theorem nlsEnergy_neg (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d])) :
    nlsEnergy d a b (-u) = nlsEnergy d a b u := by
  have hg : ‖W1p.gradient ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ =
      ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ := by
    rw [Submodule.coe_neg, W1p.gradient_neg, norm_neg]
  rw [nlsEnergy_def, nlsEnergy_def]
  exact nlsEnergy_eq_of_parts a b hg
    (integral_pow_even_neg (by decide : Even 4) u)
    (integral_pow_even_neg (by decide : Even 6) u)

private lemma integral_pow_translateUniv {d : ℕ} (y : ℝ^[d]) (k : ℕ) (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ k) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  rw [integral_congr_ae ((W1p0.value_translateUniv_ae y u).mono fun x hx ↦ congrArg (· ^ k) hx)]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding
    (fun x ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k)

/-- Spatial translation invariance of `nlsEnergy`. -/
@[grind =] theorem nlsEnergy_translateUniv (d : ℕ) (a b : ℝ) (y : ℝ^[d])
    (u : H₀¹(⊤Ω[d])) :
    nlsEnergy d a b (W1p0.translateUniv y u) = nlsEnergy d a b u :=
  (nlsEnergy_def d a b (W1p0.translateUniv y u)).trans
    ((nlsEnergy_eq_of_parts a b (W1p0.norm_gradient_translateUniv y u)
      (integral_pow_translateUniv y 4 u) (integral_pow_translateUniv y 6 u)).trans
      (nlsEnergy_def d a b u).symm)

private lemma integral_pow_dilateUniv {d : ℕ} {t : ℝ} (ht : 0 < t) (k : ℕ)
    (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value (W1p0.dilateUniv (N := d) t ht u : H¹(⊤Ω[d])) x ^ k) =
      t ^ (-(d : ℝ)) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  rw [integral_congr_ae ((W1p0.value_dilateUniv_ae t ht u).mono fun x hx ↦ congrArg (· ^ k) hx)]
  rw [Measure.integral_comp_smul_of_nonneg volume
      (fun x ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k) t (hR := ht.le),
    finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma integral_pow_fiberDilateUniv {d : ℕ} {t : ℝ} (ht : 0 < t) (k : ℕ)
    (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[d])) x ^ k) =
      t ^ ((d : ℝ) * (k : ℝ) / 2 - (d : ℝ)) *
        ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  have hae : (fun x : ℝ^[d] ↦ W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[d])) x ^ k) =ᵐ[volume]
      fun x ↦ (t ^ ((d : ℝ) / 2)) ^ k * W1p.value (u : H¹(⊤Ω[d])) (t • x) ^ k :=
    (W1p0.value_fiberDilateUniv_ae t ht u).mono fun x hx ↦ by
      dsimp only; rw [hx, mul_pow]
  rw [integral_congr_ae hae, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k) t
      (hR := ht.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_natCast (t ^ ((d : ℝ) / 2)) k, ← Real.rpow_mul ht.le,
    ← Real.rpow_natCast t d, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
  congr 1; congr 1; ring

private lemma nlsEnergy_fiber_alg {d : ℕ} (a b t g₁ g₂ i₄₁ i₄₂ i₆₁ i₆₂ : ℝ)
    (hg : g₁ = t * g₂) (h4 : i₄₁ = t ^ d * i₄₂) (h6 : i₆₁ = t ^ (2 * d) * i₆₂) :
    g₁ ^ 2 - (a / 2) * i₄₁ + (b / 6) * i₆₁ =
      t ^ 2 * g₂ ^ 2 - t ^ d * (a / 2) * i₄₂ + t ^ (2 * d) * (b / 6) * i₆₂ := by
  rw [hg, h4, h6]; ring

/-- Exact scaling identity for `nlsEnergy` under the $L^2$-norm-preserving fiber dilation
`W1p0.fiberDilateUniv`. -/
theorem nlsEnergy_fiberDilateUniv {d : ℕ} (a b : ℝ) {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[d])) :
    nlsEnergy d a b (W1p0.fiberDilateUniv t ht u) =
      t ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
        t ^ d * (a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
        t ^ (2 * d) * (b / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) := by
  have hg := W1p0.norm_gradient_fiberDilateUniv t ht u
  have h4 := integral_pow_fiberDilateUniv ht 4 u
  have h6 := integral_pow_fiberDilateUniv ht 6 u
  have hp4 : t ^ ((d : ℝ) * ((4 : ℕ) : ℝ) / 2 - (d : ℝ)) = t ^ d := by
    rw [← Real.rpow_natCast t d]; congr 1; push_cast; ring
  have hp6 : t ^ ((d : ℝ) * ((6 : ℕ) : ℝ) / 2 - (d : ℝ)) = t ^ (2 * d) := by
    rw [← Real.rpow_natCast t (2 * d)]; congr 1; push_cast; ring
  rw [hp4] at h4
  rw [hp6] at h6
  exact (nlsEnergy_def d a b (W1p0.fiberDilateUniv t ht u)).trans
    (nlsEnergy_fiber_alg a b t _ _ _ _ _ _ hg h4 h6)

private lemma integral_pow_even_absW1p0 {d k : ℕ} (hk : Even k) (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value (absW1p0 u : H¹(⊤Ω[d])) x ^ k) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul m]
  refine integral_congr_ae ((value_absW1p0_ae u).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, pow_mul, sq_abs, ← pow_mul]

/-- Passing to `absW1p0 u` does not increase `nlsEnergy`. -/
theorem nlsEnergy_absW1p0_le {d : ℕ} (a b : ℝ) (u : H₀¹(⊤Ω[d])) :
    nlsEnergy d a b (absW1p0 u) ≤ nlsEnergy d a b u := by
  rw [nlsEnergy_def, nlsEnergy_def]
  exact nlsEnergy_le_of_parts a b (norm_gradient_absW1p0_le u) (norm_nonneg _)
    (integral_pow_even_absW1p0 (by decide : Even 4) u)
    (integral_pow_even_absW1p0 (by decide : Even 6) u)

/-- Ground-state energy infimum
$E_{a,b}^{\mathrm{NLS}} = \inf \{\mathcal{E}_{a,b}^{\mathrm{NLS}}[u] \mid
u \in H^1(\mathbb{R}^d), \|u\|_{L^2}^2 = 1\}$. -/
def nlsInfEnergy (d : ℕ) (a b : ℝ) : ℝ :=
  sInf (nlsEnergy d a b '' massSphere ⊤Ω[d] 1)

/-- Definitional equality for `nlsInfEnergy`. -/
theorem nlsInfEnergy_def (d : ℕ) (a b : ℝ) :
    nlsInfEnergy d a b = sInf (nlsEnergy d a b '' massSphere ⊤Ω[d] 1) := by rfl

/-- Predicate expressing that $u \in H^1(\mathbb{R}^d)$ is a unit-mass minimizer of
$\mathcal{E}_{a,b}^{\mathrm{NLS}}$. -/
def IsNLSMinimizer (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d])) : Prop :=
  u ∈ massSphere ⊤Ω[d] 1 ∧ nlsEnergy d a b u = nlsInfEnergy d a b

/-- Definitional equality for `IsNLSMinimizer`. -/
theorem isNLSMinimizer_def (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d])) :
    IsNLSMinimizer d a b u =
      (u ∈ massSphere ⊤Ω[d] 1 ∧ nlsEnergy d a b u = nlsInfEnergy d a b) := by rfl

/-- Characterization of `IsNLSMinimizer`. -/
@[simp, grind =] theorem isNLSMinimizer_iff {d : ℕ} {a b : ℝ} {u : H₀¹(⊤Ω[d])} :
    IsNLSMinimizer d a b u ↔
      u ∈ massSphere ⊤Ω[d] 1 ∧ nlsEnergy d a b u = nlsInfEnergy d a b := by rfl

/-- An NLS minimizer lies on the unit $L^2$-mass sphere. -/
theorem IsNLSMinimizer.mem_massSphere {d : ℕ} {a b : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsNLSMinimizer d a b u) : u ∈ massSphere ⊤Ω[d] 1 := h.1

/-- An NLS minimizer attains `nlsInfEnergy`. -/
theorem IsNLSMinimizer.energy_eq {d : ℕ} {a b : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsNLSMinimizer d a b u) : nlsEnergy d a b u = nlsInfEnergy d a b := h.2

/-- Sign symmetry of NLS minimizers: if `u` is a minimizer, so is `-u`. -/
theorem IsNLSMinimizer.neg {d : ℕ} {a b : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsNLSMinimizer d a b u) : IsNLSMinimizer d a b (-u) :=
  ⟨neg_mem_massSphere_iff.mpr h.1, (nlsEnergy_neg d a b u).trans h.2⟩

/-- Translation invariance of NLS minimizers. -/
theorem IsNLSMinimizer.translateUniv {d : ℕ} {a b : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsNLSMinimizer d a b u) (y : ℝ^[d]) :
    IsNLSMinimizer d a b (W1p0.translateUniv y u) :=
  ⟨(translateUniv_mem_massSphere_iff y).mpr h.1,
    (nlsEnergy_translateUniv d a b y u).trans h.2⟩

end NLSFunctional

section Weinstein2D

/-- Optimal constant $a_* = \|Q\|_{L^2(\mathbb{R}^2)}^2$ in the 2D sharp Gagliardo--Nirenberg
inequality, where $Q = \mathrm{weinsteinGroundState}\ 2$. -/
def aStar : ℝ :=
  ‖W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))‖ ^ 2

/-- Definitional equality for `aStar`. -/
theorem aStar_def :
    aStar = ‖W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))‖ ^ 2 := by rfl

/-- Positivity of the 2D Weinstein critical constant $a_* > 0$. -/
theorem aStar_pos : 0 < aStar := by
  rw [aStar_def]
  exact sq_pos_of_pos (weinsteinGroundState_norm_value_pos (by decide))

private lemma wgn_2d_alg {aS i4 qSq g n : ℝ} (haS : 0 < aS) (hq : qSq = aS)
    (h : i4 ≤ (((2 : ℕ) : ℝ) + 2) / ((2 : ℕ) : ℝ) * (n / √qSq) ^ (4 / ((2 : ℕ) : ℝ)) * g ^ 2) :
    (aS / 2) * i4 ≤ g ^ 2 * n ^ 2 := by
  rw [hq] at h
  have h1 : (((2 : ℕ) : ℝ) + 2) / ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h2 : (4 : ℝ) / ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h1, h2, Real.rpow_two, div_pow, Real.sq_sqrt haS.le] at h
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ aS / 2)
  have hrhs : (aS / 2) * (2 * (n ^ 2 / aS) * g ^ 2) = g ^ 2 * n ^ 2 := by
    field_simp [haS.ne']
  exact hmul.trans_eq hrhs

/-- Weinstein's sharp 2D Gagliardo--Nirenberg inequality:
$\frac{a_*}{2} \int_{\mathbb{R}^2} u^4 \le \|\nabla u\|_{L^2}^2 \|u\|_{L^2}^2$ for all
$u \in H^1(\mathbb{R}^2)$. -/
theorem weinstein_gagliardoNirenberg_2d (u : H₀¹(⊤Ω[2])) :
    (aStar / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ≤
      ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 * ‖W1p.value (u : H¹(⊤Ω[2]))‖ ^ 2 := by
  have hgn := (weinstein_gagliardoNirenberg_real (N := 2) (by decide) u).2
  have hint_eq : (∫ x : ℝ^[2], |W1p.value (u : H¹(⊤Ω[2])) x| ^ (2 + 4 / ((2 : ℕ) : ℝ))) =
      ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (2 + 4 / ((2 : ℕ) : ℝ)) = (4 : ℝ) by norm_num, abs_rpow_four_eq]
  have hq : ‖W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))‖ =
      √(‖W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  have hgn' : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ≤
      (((2 : ℕ) : ℝ) + 2) / ((2 : ℕ) : ℝ) *
        (‖W1p.value (u : H¹(⊤Ω[2]))‖ /
          √(‖W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))‖ ^ 2)) ^
            (4 / ((2 : ℕ) : ℝ)) *
        ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 := by
    rw [← hint_eq, ← hq]
    exact hgn
  exact wgn_2d_alg aStar_pos aStar_def.symm hgn'

/-- Predicate characterizing nonzero optimizers of the 2D sharp Gagliardo--Nirenberg
inequality `weinstein_gagliardoNirenberg_2d`. -/
def IsWeinsteinOptimizer (u : H₀¹(⊤Ω[2])) : Prop :=
  u ≠ 0 ∧
    (aStar / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) =
      ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 * ‖W1p.value (u : H¹(⊤Ω[2]))‖ ^ 2

/-- Definitional equality for `IsWeinsteinOptimizer`. -/
theorem isWeinsteinOptimizer_def (u : H₀¹(⊤Ω[2])) :
    IsWeinsteinOptimizer u =
      (u ≠ 0 ∧
        (aStar / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) =
          ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 * ‖W1p.value (u : H¹(⊤Ω[2]))‖ ^ 2) := by rfl

/-- Characterization of `IsWeinsteinOptimizer`. -/
@[simp, grind =] theorem isWeinsteinOptimizer_iff {u : H₀¹(⊤Ω[2])} :
    IsWeinsteinOptimizer u ↔
      u ≠ 0 ∧
        (aStar / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) =
          ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 * ‖W1p.value (u : H¹(⊤Ω[2]))‖ ^ 2 := by rfl

/-- Canonical $L^2$-normalized Weinstein ground state
$Q_0 = a_*^{-1/2} Q \in H^1(\mathbb{R}^2)$ with $\|Q_0\|_{L^2}^2 = 1$. -/
def weinsteinNormalizedGroundState : H₀¹(⊤Ω[2]) :=
  (√aStar)⁻¹ • weinsteinGroundState 2 (by decide)

/-- Definitional equality for `weinsteinNormalizedGroundState`. -/
theorem weinsteinNormalizedGroundState_def :
    weinsteinNormalizedGroundState = (√aStar)⁻¹ • weinsteinGroundState 2 (by decide) := by rfl

/-- `weinsteinNormalizedGroundState` lies on the unit $L^2$-mass sphere in $\mathbb{R}^2$. -/
theorem weinsteinNormalizedGroundState_mem_massSphere :
    weinsteinNormalizedGroundState ∈ massSphere ⊤Ω[2] 1 := by
  have hval : ‖W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2]))‖ =
      ‖(√aStar)⁻¹ • W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))‖ := by
    rw [weinsteinNormalizedGroundState_def, Submodule.coe_smul,
      W1p.value_smul (mu := volume) (Omega := ⊤Ω[2]) (p := 2)]
  have hnorm : ‖W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))‖ = √aStar := by
    have h := (Real.sqrt_sq (norm_nonneg
      (W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))))).symm
    exact h.trans (congrArg Real.sqrt aStar_def.symm)
  rw [mem_massSphere_iff, hval, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hnorm,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr aStar_pos).ne']

/-- `weinsteinNormalizedGroundState` is nonzero. -/
theorem weinsteinNormalizedGroundState_ne_zero : weinsteinNormalizedGroundState ≠ 0 := by
  intro h0
  have hmem := mem_massSphere_iff.mp weinsteinNormalizedGroundState_mem_massSphere
  rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hmem
  norm_num at hmem

/-- `weinsteinNormalizedGroundState` is almost everywhere nonnegative. -/
theorem weinsteinNormalizedGroundState_ae_nonneg :
    ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x := by
  have hval : (W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) : ℝ^[2] → ℝ) =ᵐ[volume]
      fun x ↦ (√aStar)⁻¹ * W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2])) x := by
    have hsmul := W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[2]) (p := 2)
      (√aStar)⁻¹ (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
    refine hsmul.mono fun x hx ↦ ?_
    rw [weinsteinNormalizedGroundState_def, Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hval, weinsteinGroundState_ae_nonneg (N := 2) (by decide)] with x hx hnn
  rw [hx]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hnn

/-- Gradient $L^2$-norm identity $\|\nabla Q_0\|_{L^2(\mathbb{R}^2)}^2 = 1$. -/
theorem weinsteinNormalizedGroundState_norm_gradient_sq :
    ‖W1p.gradient (weinsteinNormalizedGroundState : H¹(⊤Ω[2]))‖ ^ 2 = 1 := by
  have hgrad : W1p.gradient (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) =
      (√aStar)⁻¹ • W1p.gradient (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2])) := by
    rw [weinsteinNormalizedGroundState_def, Submodule.coe_smul,
      W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[2]) (p := 2)]
  have hq := weinsteinGroundState_norm_gradient_sq (N := 2) (by decide)
  rw [Nat.cast_ofNat, ← aStar_def] at hq
  rw [hgrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
    hq, inv_pow, Real.sq_sqrt aStar_pos.le]
  field_simp [aStar_pos.ne']

/-- Quartic integral identity $\int_{\mathbb{R}^2} Q_0^4 \, dx = \frac{2}{a_*}$. -/
theorem weinsteinNormalizedGroundState_integral_pow_four :
    (∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 4) =
      2 / aStar := by
  have hae : (fun x : ℝ^[2] ↦ W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 4)
      =ᵐ[volume] fun x ↦ ((√aStar)⁻¹) ^ 4 *
        |W1p.value (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2])) x| ^
          (2 + 4 / ((2 : ℕ) : ℝ)) := by
    have hsmul := W1p.value_smul_ae (mu := volume) (Omega := ⊤Ω[2]) (p := 2)
      (√aStar)⁻¹ (weinsteinGroundState 2 (by decide) : H¹(⊤Ω[2]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
    refine hsmul.mono fun x hx ↦ ?_
    dsimp only
    rw [weinsteinNormalizedGroundState_def, Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul,
      mul_pow, show (2 + 4 / ((2 : ℕ) : ℝ)) = (4 : ℝ) by norm_num, abs_rpow_four_eq]
  have hq := weinsteinGroundState_integral_rpow (N := 2) (by decide)
  rw [← aStar_def] at hq
  rw [integral_congr_ae hae, integral_const_mul, hq, inv_pow,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt aStar_pos.le]
  field_simp [aStar_pos.ne']
  norm_num

/-- Positivity of the sextic integral $\int_{\mathbb{R}^2} Q_0^6 \, dx > 0$. -/
theorem weinsteinNormalizedGroundState_integral_pow_six_pos :
    0 < ∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6 := by
  have hint := integrable_pow_six_value (by decide) (by decide) weinsteinNormalizedGroundState
  have hnn : 0 ≤ ∫ x : ℝ^[2], W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6 :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hae0 : (fun x : ℝ^[2] ↦ W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) x ^ 6)
      =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Even.pow_nonneg (by decide : Even 6) _) hint).mp
      h0.symm
  have hval0 : W1p.value (weinsteinNormalizedGroundState : H¹(⊤Ω[2])) = 0 := by
    apply Lp.ext
    have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[2] : Set ℝ^[2]))) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[2] : Set ℝ^[2]))
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hae0, hz] with x hx hzx
    rw [hzx, Pi.zero_apply]
    exact (pow_eq_zero_iff (by decide : (6 : ℕ) ≠ 0)).mp hx
  have hmem := mem_massSphere_iff.mp weinsteinNormalizedGroundState_mem_massSphere
  rw [hval0, norm_zero] at hmem
  norm_num at hmem

/-- `weinsteinNormalizedGroundState` optimizes the 2D sharp Gagliardo--Nirenberg inequality. -/
theorem weinsteinNormalizedGroundState_isWeinsteinOptimizer :
    IsWeinsteinOptimizer weinsteinNormalizedGroundState := by
  refine ⟨weinsteinNormalizedGroundState_ne_zero, ?_⟩
  rw [weinsteinNormalizedGroundState_integral_pow_four,
    weinsteinNormalizedGroundState_norm_gradient_sq,
    mem_massSphere_iff.mp weinsteinNormalizedGroundState_mem_massSphere]
  field_simp [aStar_pos.ne']

end Weinstein2D

section CoercivityAndScaling

/-- Nonemptiness of the unit-mass energy image $\mathcal{E}_{a,b}^{\mathrm{NLS}}(S_1(\mathbb{R}^d))$
for every dimension `d` and parameters `a, b`. -/
theorem nonempty_nlsEnergy_massSphere {d : ℕ} (a b : ℝ) :
    (nlsEnergy d a b '' massSphere ⊤Ω[d] 1).Nonempty :=
  let ⟨u, hu⟩ := exists_mem_massSphere (Omega := ⊤Ω[d]) ⟨0, trivial⟩ one_pos
  ⟨nlsEnergy d a b u, u, hu, rfl⟩

private lemma coercive_1d_alg {a b Cgn g n i4a i4 i6 : ℝ} (hi4_nn : 0 ≤ i4)
    (hi4_eq : i4a = i4) (hn : n = 1)
    (hgn : i4a ≤ Cgn * g ^ (((1 : ℕ) : ℝ) * (4 - 2) / 2) *
      n ^ (4 - ((1 : ℕ) : ℝ) * (4 - 2) / 2)) :
    (1 / 2 : ℝ) * g ^ 2 + (b / 6) * i6 - (|a| * Cgn) ^ 2 / 8 ≤
      g ^ 2 - (a / 2) * i4 + (b / 6) * i6 := by
  have h1 : ((1 : ℕ) : ℝ) * (4 - 2) / 2 = 1 := by norm_num
  have h2 : 4 - ((1 : ℕ) : ℝ) * (4 - 2) / 2 = 3 := by norm_num
  rw [hi4_eq, hn, h2, h1, Real.rpow_one, Real.one_rpow, mul_one] at hgn
  have ha_le : (a / 2) * i4 ≤ (|a| / 2) * (Cgn * g) :=
    calc (a / 2) * i4
        ≤ (|a| / 2) * i4 := by gcongr; exact le_abs_self a
      _ ≤ (|a| / 2) * (Cgn * g) := mul_le_mul_of_nonneg_left hgn (by positivity)
  have hyoung : (|a| / 2) * (Cgn * g) ≤ (1 / 2 : ℝ) * g ^ 2 + (|a| * Cgn) ^ 2 / 8 := by
    nlinarith [sq_nonneg (g - |a| * Cgn / 2)]
  linarith

/-- Coercivity of the 1D NLS energy on $S_1(\mathbb{R})$: there exists $C \ge 0$ such that
$\frac{1}{2} \|\nabla u\|_{L^2}^2 + \frac{b}{6} \int u^6 - C \le
\mathcal{E}_{a,b}^{\mathrm{NLS}}[u]$ for every $u \in S_1(\mathbb{R})$. -/
theorem exists_nlsEnergy_coercive_1d (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H₀¹(⊤Ω[1]), u ∈ massSphere ⊤Ω[1] 1 →
      (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[1]))‖ ^ 2 +
        (b / 6) * (∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 6) - C ≤ nlsEnergy 1 a b u := by
  have hsub : IsMassSubcritical 1 4 := isMassSubcritical_iff.mpr
    ⟨le_rfl, by norm_num, by rw [massCriticalExponent_def]; norm_num⟩
  obtain ⟨Cgn, _, hgn⟩ := exists_gagliardoNirenberg_massSubcritical hsub
  refine ⟨(|a| * Cgn) ^ 2 / 8, by positivity, fun u hu ↦ ?_⟩
  have hint_eq : (∫ x : ℝ^[1], |W1p.value (u : H¹(⊤Ω[1])) x| ^ (4 : ℝ)) =
      ∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 4 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ abs_rpow_four_eq _)
  have h4_nn : 0 ≤ ∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 4 :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _
  rw [nlsEnergy_def]
  exact coercive_1d_alg h4_nn hint_eq (mem_massSphere_iff.mp hu) (hgn u)

private lemma coercive_2d_alg {a b g i4 i6 : ℝ}
    (hint : (a / 2) * i4 ≤ (b / 12) * i6 + 3 * a ^ 2 / (4 * b)) :
    g ^ 2 + (b / 12) * i6 - 3 * a ^ 2 / (4 * b) ≤ g ^ 2 - (a / 2) * i4 + (b / 6) * i6 := by
  linarith

/-- Coercivity of the 2D NLS energy on $S_1(\mathbb{R}^2)$ for $b > 0$: there exists $C \ge 0$ such
that $\|\nabla u\|_{L^2}^2 + \frac{b}{12} \int u^6 - C \le \mathcal{E}_{a,b}^{\mathrm{NLS}}[u]$
for every $u \in S_1(\mathbb{R}^2)$. -/
theorem exists_nlsEnergy_coercive_2d (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H₀¹(⊤Ω[2]), u ∈ massSphere ⊤Ω[2] 1 →
      ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 +
        (b / 12) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6) - C ≤ nlsEnergy 2 a b u := by
  refine ⟨3 * a ^ 2 / (4 * b), by positivity, fun u hu ↦ ?_⟩
  have hpw : ∀ x : ℝ^[2],
      (a / 2) * W1p.value (u : H¹(⊤Ω[2])) x ^ 4 ≤
        (b / 12) * W1p.value (u : H¹(⊤Ω[2])) x ^ 6 +
        (3 * a ^ 2 / (4 * b)) * W1p.value (u : H¹(⊤Ω[2])) x ^ 2 := fun x ↦ by
    set y : ℝ := W1p.value (u : H¹(⊤Ω[2])) x
    have hsq : 0 ≤ (b / 12) * y ^ 2 * (y ^ 2 - 3 * |a| / b) ^ 2 := by positivity
    have halg : (b / 12) * y ^ 2 * (y ^ 2 - 3 * |a| / b) ^ 2 =
        (b / 12) * y ^ 6 - (|a| / 2) * y ^ 4 + (3 * a ^ 2 / (4 * b)) * y ^ 2 := by
      rw [← sq_abs a]
      field_simp [hb.ne']
      ring
    have ha_y : (a / 2) * y ^ 4 ≤ (|a| / 2) * y ^ 4 := by
      gcongr; exact le_abs_self a
    linarith
  have h2 := integrable_pow_two_value u
  have h4 := integrable_pow_four_value (by decide) (by decide) u
  have h6 := integrable_pow_six_value (by decide) (by decide) u
  have hint := integral_mono (h4.const_mul (a / 2))
    ((h6.const_mul (b / 12)).add (h2.const_mul (3 * a ^ 2 / (4 * b)))) hpw
  have hcm4 : (a / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) =
      ∫ x : ℝ^[2], (a / 2) * W1p.value (u : H¹(⊤Ω[2])) x ^ 4 :=
    (integral_const_mul _ _).symm
  have hcm6 : (∫ x : ℝ^[2], (b / 12) * W1p.value (u : H¹(⊤Ω[2])) x ^ 6) =
      (b / 12) * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
    integral_const_mul _ _
  have hcm2 : (∫ x : ℝ^[2], (3 * a ^ 2 / (4 * b)) * W1p.value (u : H¹(⊤Ω[2])) x ^ 2) =
      (3 * a ^ 2 / (4 * b)) * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 2 :=
    integral_const_mul _ _
  have hadd := integral_add (h6.const_mul (b / 12)) (h2.const_mul (3 * a ^ 2 / (4 * b)))
  have h2_eq : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 2) = 1 := by
    rw [integral_pow_two_value_eq u, mem_massSphere_iff.mp hu, one_pow]
  have hint' : (a / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ≤
      (b / 12) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6) + 3 * a ^ 2 / (4 * b) := by
    have hrhs : (∫ x : ℝ^[2], (b / 12) * W1p.value (u : H¹(⊤Ω[2])) x ^ 6 +
        (3 * a ^ 2 / (4 * b)) * W1p.value (u : H¹(⊤Ω[2])) x ^ 2) =
        (b / 12) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6) + 3 * a ^ 2 / (4 * b) :=
      hadd.trans (congrArg₂ (· + ·) hcm6 (hcm2.trans (by rw [h2_eq, mul_one])))
    exact (hcm4.trans_le hint).trans_eq hrhs
  rw [nlsEnergy_def]
  exact coercive_2d_alg hint'

private lemma bddBelow_1d_alg {b C g i6 E : ℝ} (hgrad : 0 ≤ (1 / 2 : ℝ) * g ^ 2)
    (h6 : 0 ≤ (b / 6) * i6) (hcoerc : (1 / 2 : ℝ) * g ^ 2 + (b / 6) * i6 - C ≤ E) :
    -C ≤ E := by
  linarith

/-- Lower boundedness of `nlsEnergy 1 a b` on the unit $L^2$-mass sphere for $b \ge 0$. -/
theorem bddBelow_nlsEnergy_massSphere_1d (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    BddBelow (nlsEnergy 1 a b '' massSphere ⊤Ω[1] 1) := by
  obtain ⟨C, _, hcoerc⟩ := exists_nlsEnergy_coercive_1d a b
  refine ⟨-C, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hgrad : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[1]))‖ ^ 2 := by positivity
  have h6 : 0 ≤ (b / 6) * ∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 6 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _)
  exact bddBelow_1d_alg hgrad h6 (hcoerc u hu)

private lemma bddBelow_2d_pos_alg {b C g i6 E : ℝ} (hgrad : 0 ≤ g ^ 2) (h6 : 0 ≤ (b / 12) * i6)
    (hcoerc : g ^ 2 + (b / 12) * i6 - C ≤ E) : -C ≤ E := by
  linarith

private lemma bddBelow_2d_subcrit_alg {a b aS g i4 i6 : ℝ} (ha : a ≤ aS) (hb : 0 ≤ b)
    (hi4 : 0 ≤ i4) (hi6 : 0 ≤ i6) (hgn : (aS / 2) * i4 ≤ g ^ 2) :
    0 ≤ g ^ 2 - (a / 2) * i4 + (b / 6) * i6 := by
  have ha_mul : (a / 2) * i4 ≤ (aS / 2) * i4 := by gcongr
  have hb_mul : 0 ≤ (b / 6) * i6 := mul_nonneg (by positivity) hi6
  linarith

/-- Lower boundedness of `nlsEnergy 2 a b` on the unit $L^2$-mass sphere when $b > 0$ or
$b \ge 0$ and $a \le a_*$. -/
theorem bddBelow_nlsEnergy_massSphere_2d (a : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hreg : 0 < b ∨ a ≤ aStar) :
    BddBelow (nlsEnergy 2 a b '' massSphere ⊤Ω[2] 1) := by
  rcases hreg with hb_pos | ha_le
  · obtain ⟨C, _, hcoerc⟩ := exists_nlsEnergy_coercive_2d a hb_pos
    refine ⟨-C, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h6 : 0 ≤ (b / 12) * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _)
    exact bddBelow_2d_pos_alg (sq_nonneg _) h6 (hcoerc u hu)
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hgn : (aStar / 2) * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ≤
        ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2 := by
      have h0 := weinstein_gagliardoNirenberg_2d u
      rw [mem_massSphere_iff.mp hu, one_pow, mul_one] at h0
      exact h0
    have h4_nn : 0 ≤ ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 :=
      integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _
    have h6_nn : 0 ≤ ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
      integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _
    rw [nlsEnergy_def]
    exact bddBelow_2d_subcrit_alg ha_le hb h4_nn h6_nn hgn

/-- Variational upper bound `nlsInfEnergy d a b ≤ nlsEnergy d a b u` for any unit-mass state
$u \in S_1(\mathbb{R}^d)$, assuming lower boundedness. -/
theorem nlsInfEnergy_le_of_mem_massSphere {d : ℕ} {a b : ℝ}
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1)) {u : H₀¹(⊤Ω[d])}
    (hu : u ∈ massSphere ⊤Ω[d] 1) :
    nlsInfEnergy d a b ≤ nlsEnergy d a b u :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- Nonnegativity symmetry of NLS minimizers: if `u` is a minimizer and the energy is bounded
below on $S_1(\mathbb{R}^d)$, then `absW1p0 u` is also a minimizer. -/
theorem IsNLSMinimizer.absW1p0 {d : ℕ} {a b : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsNLSMinimizer d a b u) (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1)) :
    IsNLSMinimizer d a b (TauCeti.absW1p0 u) := by
  have hmem : TauCeti.absW1p0 u ∈ massSphere ⊤Ω[d] 1 := by
    rw [mem_massSphere_iff, norm_value_absW1p0, mem_massSphere_iff.mp h.1]
  exact ⟨hmem, le_antisymm ((nlsEnergy_absW1p0_le a b u).trans_eq h.2)
    (nlsInfEnergy_le_of_mem_massSphere hbdd hmem)⟩

private lemma eq_zero_of_gradient_eq_zero_univ {d : ℕ} (hd : 1 ≤ d) {u : H₀¹(⊤Ω[d])}
    (hg : W1p.gradient (u : H¹(⊤Ω[d])) = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (Omega := ⊤Ω[d]) (by simp [isPreconnected_univ]) hg
  simp only [Opens.coe_top, Measure.restrict_univ] at hc
  have hc0 : c = 0 := by
    by_contra hne
    have hmem := ((Lp.memLp (W1p.value (u : H¹(⊤Ω[d])))).mono_measure (by simp)).ae_eq hc
    have hneFin : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hinf := measure_univ_of_isAddLeftInvariant (volume : Measure ℝ^[d])
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_const c (by norm_num) (by intro h0; simp [h0] at hinf), hinf,
      ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (eNorm_ne_zero.mpr hne)] at hlt
    exact lt_irrefl ∞ hlt
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have hc_ae : (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume.restrict ⊤Ω[d]] 0 := by
    simp only [Opens.coe_top, Measure.restrict_univ]; exact hc.mono fun _ hx ↦ hx.trans hc0
  rw [Submodule.coe_zero, W1p.value_zero]
  exact hc_ae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))).symm

private lemma norm_gradient_pos_of_ne_zero {d : ℕ} (hd : 1 ≤ d) {u : H₀¹(⊤Ω[d])}
    (hu : u ≠ 0) : 0 < ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ :=
  norm_pos_iff.mpr fun hg ↦ hu (eq_zero_of_gradient_eq_zero_univ hd hg)

private lemma mass_scale_norm_alg {d : ℕ} (hd : 1 ≤ d) {n : ℝ} (hn : 0 < n) :
    ((n ^ 2) ^ (1 / (d : ℝ))) ^ (-(d : ℝ) / 2) * n = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hρ : 0 < n ^ 2 := sq_pos_of_pos hn
  have h1 : ((n ^ 2) ^ (1 / (d : ℝ))) ^ (-(d : ℝ) / 2) = (n ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_mul hρ.le]; congr 1; field_simp [hd_pos.ne']
  have h2 : n = (n ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn.le]; norm_num
  rw [h1]
  conv_lhs => rhs; rw [h2]
  rw [← Real.rpow_add hρ]
  norm_num

private lemma mass_scale_grad_alg {d : ℕ} (hd : 1 ≤ d) {ρ g gw : ℝ} (hρ : 0 < ρ)
    (h : gw = (ρ ^ (1 / (d : ℝ))) ^ (1 - (d : ℝ) / 2) * g) :
    g ^ 2 = ρ ^ (1 - 2 / (d : ℝ)) * gw ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ht_sq : ((ρ ^ (1 / (d : ℝ))) ^ (1 - (d : ℝ) / 2)) ^ 2 = ρ ^ (2 / (d : ℝ) - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le]
    congr 1; push_cast; field_simp [hd_pos.ne']
  have hgw2 : gw ^ 2 = ρ ^ (2 / (d : ℝ) - 1) * g ^ 2 := by
    rw [h, mul_pow, ht_sq]
  rw [hgw2, ← mul_assoc, ← Real.rpow_add hρ,
    show (1 - 2 / (d : ℝ)) + (2 / (d : ℝ) - 1) = 0 by ring, Real.rpow_zero, one_mul]

private lemma mass_scale_int_alg {d : ℕ} (hd : 1 ≤ d) {ρ i iw : ℝ} (hρ : 0 < ρ)
    (h : iw = (ρ ^ (1 / (d : ℝ))) ^ (-(d : ℝ)) * i) :
    i = ρ * iw := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have htd : (ρ ^ (1 / (d : ℝ))) ^ (-(d : ℝ)) = ρ⁻¹ := by
    rw [← Real.rpow_mul hρ.le, show (1 / (d : ℝ)) * -(d : ℝ) = -1 by field_simp [hd_pos.ne'],
      Real.rpow_neg_one]
  rw [h, htd, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]

private lemma nlsEnergy_scaling_mass_alg {d : ℕ} (a b ρ g gw i4 i4w i6 i6w : ℝ)
    (hg : g ^ 2 = ρ ^ (1 - 2 / (d : ℝ)) * gw ^ 2)
    (h4 : i4 = ρ * i4w) (h6 : i6 = ρ * i6w) :
    g ^ 2 - (a / 2) * i4 + (b / 6) * i6 =
      ρ * (gw ^ 2 - (a / 2) * i4w + (b / 6) * i6w) +
        (ρ ^ (1 - 2 / (d : ℝ)) - ρ) * gw ^ 2 := by
  rw [hg, h4, h6]
  ring

/-- Mass-normalization scaling identity for `nlsEnergy`: normalizing a nonzero
$w \in H^1(\mathbb{R}^d)$ with $\rho = \|w\|_{L^2}^2$ by
$\widetilde{w} = D_{\rho^{1/d}} w \in S_1(\mathbb{R}^d)$ gives
$\mathcal{E}_{a,b}^{\mathrm{NLS}}[w] = \rho \mathcal{E}_{a,b}^{\mathrm{NLS}}[\widetilde{w}] +
(\rho^{1 - 2/d} - \rho) \|\nabla \widetilde{w}\|_{L^2}^2$. -/
theorem nlsEnergy_scaling_mass {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) {w : H₀¹(⊤Ω[d])}
    (hw : w ≠ 0) :
    ∃ ht : 0 < (‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ)),
      let ρ := ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2
      let wTilde :=
        W1p0.dilateUniv (N := d) ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ))) ht w
      wTilde ∈ massSphere ⊤Ω[d] 1 ∧
      nlsEnergy d a b w = ρ * nlsEnergy d a b wTilde +
        (ρ ^ (1 - 2 / (d : ℝ)) - ρ) * ‖W1p.gradient (wTilde : H¹(⊤Ω[d]))‖ ^ 2 := by
  have hv_pos : 0 < ‖W1p.value (w : H¹(⊤Ω[d]))‖ := norm_pos_iff.mpr fun h0 ↦
    hw (W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero]))
  have hρ_pos : 0 < ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 := sq_pos_of_pos hv_pos
  have ht : 0 < (‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ)) :=
    Real.rpow_pos_of_pos hρ_pos _
  refine ⟨ht, ?_, ?_⟩
  · exact mem_massSphere_iff.mpr
      ((W1p0.norm_value_dilateUniv (N := d) _ ht w).trans (mass_scale_norm_alg hd hv_pos))
  · have hgrad_w := mass_scale_grad_alg hd hρ_pos (W1p0.norm_gradient_dilateUniv (N := d) _ ht w)
    have h4 := mass_scale_int_alg hd hρ_pos (integral_pow_dilateUniv ht 4 w)
    have h6 := mass_scale_int_alg hd hρ_pos (integral_pow_dilateUniv ht 6 w)
    have halg := nlsEnergy_scaling_mass_alg (d := d) a b _ _ _ _ _ _ _ hgrad_w h4 h6
    exact (nlsEnergy_def d a b w).trans
      (halg.trans (congrArg (fun E ↦ (‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) * E +
        ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 - 2 / (d : ℝ)) -
          ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) *
          ‖W1p.gradient (W1p0.dilateUniv (N := d)
            ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ))) ht w : H¹(⊤Ω[d]))‖ ^ 2)
        (nlsEnergy_def d a b _).symm))

/-- Mass-subcritical / sub-unit mass energy inequality: for $d \ge 1$ and nonzero $w$ with
$\rho = \|w\|_{L^2}^2 \le 1$, $\rho E_{a,b}^{\mathrm{NLS}} \le \mathcal{E}_{a,b}^{\mathrm{NLS}}[w]$.
-/
theorem mul_nlsInfEnergy_le_nlsEnergy {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1)) {w : H₀¹(⊤Ω[d])}
    (hw : w ≠ 0) (hρ : ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 ≤ 1) :
    ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 * nlsInfEnergy d a b ≤ nlsEnergy d a b w := by
  obtain ⟨ht, hw_sph, hscal⟩ := nlsEnergy_scaling_mass hd a b hw
  have hρ_pos : 0 < ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    hw (W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero])))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hexp : 1 - 2 / (d : ℝ) ≤ 1 := by linarith [div_pos zero_lt_two hd_pos]
  have hrpow : ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 ≤
      (‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 - 2 / (d : ℝ)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ hexp
  have hgrad_nn : 0 ≤ ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 - 2 / (d : ℝ)) -
      ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) *
      ‖W1p.gradient (W1p0.dilateUniv (N := d)
        ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ))) ht w : H¹(⊤Ω[d]))‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hrpow) (sq_nonneg _)
  have hinf := mul_le_mul_of_nonneg_left (nlsInfEnergy_le_of_mem_massSphere hbdd hw_sph)
    hρ_pos.le
  linarith

private lemma mul_nlsInfEnergy_lt_alg {ρ eInf eW eTilde D : ℝ}
    (hscal : eW = ρ * eTilde + D) (hinf : ρ * eInf ≤ ρ * eTilde) (hstrict : 0 < D) :
    ρ * eInf < eW := by
  linarith

/-- Strict sub-unit mass energy inequality: for $d \ge 1$ and nonzero $w$ with
$\rho = \|w\|_{L^2}^2 < 1$, $\rho E_{a,b}^{\mathrm{NLS}} < \mathcal{E}_{a,b}^{\mathrm{NLS}}[w]$.
-/
theorem mul_nlsInfEnergy_lt_nlsEnergy {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1)) {w : H₀¹(⊤Ω[d])}
    (hw : w ≠ 0) (hρ : ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 < 1) :
    ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 * nlsInfEnergy d a b < nlsEnergy d a b w := by
  obtain ⟨ht, hw_sph, hscal⟩ := nlsEnergy_scaling_mass hd a b hw
  have hρ_pos : 0 < ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    hw (W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero])))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hexp : 1 - 2 / (d : ℝ) < 1 := by linarith [div_pos zero_lt_two hd_pos]
  have hrpow : ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 <
      (‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 - 2 / (d : ℝ)) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hρ_pos hρ hexp
  have hw_tilde_ne : W1p0.dilateUniv (N := d)
      ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ))) ht w ≠ 0 := by
    intro h0
    have hmem := mem_massSphere_iff.mp hw_sph
    rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hmem
    norm_num at hmem
  have hgrad_pos : 0 < ‖W1p.gradient (W1p0.dilateUniv (N := d)
      ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ))) ht w : H¹(⊤Ω[d]))‖ ^ 2 :=
    sq_pos_of_pos (norm_gradient_pos_of_ne_zero hd hw_tilde_ne)
  have hstrict : 0 < ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 - 2 / (d : ℝ)) -
      ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) *
      ‖W1p.gradient (W1p0.dilateUniv (N := d)
        ((‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2) ^ (1 / (d : ℝ))) ht w : H¹(⊤Ω[d]))‖ ^ 2 :=
    mul_pos (sub_pos.mpr hrpow) hgrad_pos
  have hinf := mul_le_mul_of_nonneg_left (nlsInfEnergy_le_of_mem_massSphere hbdd hw_sph)
    hρ_pos.le
  exact mul_nlsInfEnergy_lt_alg hscal hinf hstrict

private lemma fiberDilateUniv_fiberDilateUniv {d : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv t₁ ht₁ (W1p0.fiberDilateUniv t₂ ht₂ u) =
      W1p0.fiberDilateUniv (t₁ * t₂) (mul_pos ht₁ ht₂) u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_fiberDilateUniv_ae t₁ ht₁ (W1p0.fiberDilateUniv t₂ ht₂ u)
  have h2 := W1p0.value_fiberDilateUniv_ae t₂ ht₂ u
  have h12 := W1p0.value_fiberDilateUniv_ae (t₁ * t₂) (mul_pos ht₁ ht₂) u
  have hmap := (Measure.quasiMeasurePreserving_smul (μ := volume) ht₁.ne').ae_eq_comp h2
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1, hmap, h12] with x hx1 hx2 hx12
  dsimp only [Function.comp_apply] at hx1 hx2 hx12
  rw [hx1, hx2, hx12, smul_smul, mul_comm t₂ t₁, Real.mul_rpow ht₁.le ht₂.le, mul_assoc]

private lemma fiberDilateUniv_one {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv 1 one_pos u = u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_fiberDilateUniv_ae 1 one_pos u
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h1] with x hx
  rw [hx, Real.one_rpow, one_mul, one_smul]

private lemma fiberDilateUniv_inv_cancel {d : ℕ} {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv t ht (W1p0.fiberDilateUniv t⁻¹ (inv_pos.mpr ht) u) = u := by
  rw [fiberDilateUniv_fiberDilateUniv]
  have hmul : W1p0.fiberDilateUniv (t * t⁻¹) (mul_pos ht (inv_pos.mpr ht)) u =
      W1p0.fiberDilateUniv 1 one_pos u := by
    congr 1; exact mul_inv_cancel₀ ht.ne'
  rw [hmul, fiberDilateUniv_one]

/-- 1D energy scaling identity under $u \mapsto a^{1/2} u(a \cdot)$ for $a > 0$:
$\mathcal{E}_{a,b}^{\mathrm{NLS}}[a^{1/2} u(a \cdot)] = a^2 \mathcal{E}_{1,b}^{\mathrm{NLS}}[u]$.
-/
theorem nlsEnergy_1d_scaling {a : ℝ} (ha : 0 < a) (b : ℝ) (u : H₀¹(⊤Ω[1])) :
    nlsEnergy 1 a b (W1p0.fiberDilateUniv a ha u) = a ^ 2 * nlsEnergy 1 1 b u := by
  rw [nlsEnergy_fiberDilateUniv a b ha u, nlsEnergy_def]
  simp only [pow_one, Nat.mul_one]
  ring

/-- Inverse 1D energy scaling identity for $a > 0$:
$\mathcal{E}_{a,b}^{\mathrm{NLS}}[u] =
a^2 \mathcal{E}_{1,b}^{\mathrm{NLS}}[a^{-1/2} u(a^{-1} \cdot)]$. -/
theorem nlsEnergy_1d_inv_scaling {a : ℝ} (ha : 0 < a) (b : ℝ) (u : H₀¹(⊤Ω[1])) :
    nlsEnergy 1 a b u =
      a ^ 2 * nlsEnergy 1 1 b (W1p0.fiberDilateUniv a⁻¹ (inv_pos.mpr ha) u) := by
  have h := nlsEnergy_1d_scaling ha b (W1p0.fiberDilateUniv a⁻¹ (inv_pos.mpr ha) u)
  rwa [fiberDilateUniv_inv_cancel ha u] at h

/-- 1D ground-state energy scaling law $E_{a,b}^{\mathrm{NLS}} = a^2 E_{1,b}^{\mathrm{NLS}}$ for
$a > 0$. -/
theorem nlsInfEnergy_1d_scaling {a : ℝ} (ha : 0 < a) (b : ℝ) :
    nlsInfEnergy 1 a b = a ^ 2 * nlsInfEnergy 1 1 b := by
  have him : nlsEnergy 1 a b '' massSphere ⊤Ω[1] 1 =
      (a ^ 2) • (nlsEnergy 1 1 b '' massSphere ⊤Ω[1] 1) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨nlsEnergy 1 1 b (W1p0.fiberDilateUniv a⁻¹ (inv_pos.mpr ha) u),
        ⟨_, (fiberDilateUniv_mem_massSphere_iff a⁻¹ (inv_pos.mpr ha)).mpr hu, rfl⟩, ?_⟩
      change a ^ 2 * nlsEnergy 1 1 b (W1p0.fiberDilateUniv a⁻¹ (inv_pos.mpr ha) u) =
        nlsEnergy 1 a b u
      exact (nlsEnergy_1d_inv_scaling ha b u).symm
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨W1p0.fiberDilateUniv a ha w, (fiberDilateUniv_mem_massSphere_iff a ha).mpr hw, ?_⟩
      exact nlsEnergy_1d_scaling ha b w
  rw [nlsInfEnergy_def, nlsInfEnergy_def, him, Real.sInf_smul_of_nonneg (sq_nonneg a)]
  rfl

/-- Equivalence of 1D NLS minimizers under forward fiber dilation $w \mapsto a^{1/2} w(a \cdot)$
for $a > 0$. -/
theorem isNLSMinimizer_1d_scaling {a : ℝ} (ha : 0 < a) (b : ℝ) (u : H₀¹(⊤Ω[1])) :
    IsNLSMinimizer 1 a b (W1p0.fiberDilateUniv a ha u) ↔ IsNLSMinimizer 1 1 b u := by
  have hs := fiberDilateUniv_mem_massSphere_iff a ha (u := u) (ρ := 1)
  have he := nlsEnergy_1d_scaling ha b u
  have hi := nlsInfEnergy_1d_scaling ha b
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  rw [isNLSMinimizer_iff, isNLSMinimizer_iff]
  constructor <;> rintro ⟨hm, heq⟩
  · exact ⟨hs.mp hm, mul_left_cancel₀ ha2.ne' (he.symm.trans (heq.trans hi))⟩
  · exact ⟨hs.mpr hm, he.trans ((congrArg (a ^ 2 * ·) heq).trans hi.symm)⟩

/-- Equivalence of 1D NLS minimizers under inverse fiber dilation
$u \mapsto a^{-1/2} u(a^{-1} \cdot)$ for $a > 0$. -/
theorem isNLSMinimizer_1d_inv_scaling {a : ℝ} (ha : 0 < a) (b : ℝ) (u : H₀¹(⊤Ω[1])) :
    IsNLSMinimizer 1 a b u ↔
      IsNLSMinimizer 1 1 b (W1p0.fiberDilateUniv a⁻¹ (inv_pos.mpr ha) u) := by
  have h := isNLSMinimizer_1d_scaling ha b (W1p0.fiberDilateUniv a⁻¹ (inv_pos.mpr ha) u)
  rwa [fiberDilateUniv_inv_cancel ha u] at h

/-- 2D energy scaling identity under $u \mapsto b^{1/2} u(b^{1/2} \cdot)$ for $b > 0$:
$\mathcal{E}_{a,b}^{\mathrm{NLS}}[u] =
b^{-1} \mathcal{E}_{a,1}^{\mathrm{NLS}}[b^{1/2} u(b^{1/2} \cdot)]$. -/
theorem nlsEnergy_2d_scaling (a : ℝ) {b : ℝ} (hb : 0 < b) (u : H₀¹(⊤Ω[2])) :
    nlsEnergy 2 a b u =
      b⁻¹ * nlsEnergy 2 a 1 (W1p0.fiberDilateUniv (√b) (Real.sqrt_pos.mpr hb) u) := by
  have h := nlsEnergy_fiberDilateUniv a 1 (Real.sqrt_pos.mpr hb) u
  have hsq : (√b) ^ 2 = b := Real.sq_sqrt hb.le
  have h4 : (√b) ^ (2 * 2) = b ^ 2 := by rw [pow_mul, hsq]
  rw [hsq, h4] at h
  rw [h, nlsEnergy_def]
  field_simp [hb.ne']

/-- Inverse 2D energy scaling identity:
$\mathcal{E}_{a,b}^{\mathrm{NLS}}[b^{-1/2} u(b^{-1/2} \cdot)] =
b^{-1} \mathcal{E}_{a,1}^{\mathrm{NLS}}[u]$ for $b > 0$. -/
theorem nlsEnergy_2d_inv_scaling (a : ℝ) {b : ℝ} (hb : 0 < b) (u : H₀¹(⊤Ω[2])) :
    nlsEnergy 2 a b (W1p0.fiberDilateUniv (√b)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hb)) u) =
      b⁻¹ * nlsEnergy 2 a 1 u := by
  have h := nlsEnergy_2d_scaling a hb
    (W1p0.fiberDilateUniv (√b)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hb)) u)
  rwa [fiberDilateUniv_inv_cancel (Real.sqrt_pos.mpr hb) u] at h

/-- 2D ground-state energy scaling law $E_{a,b}^{\mathrm{NLS}} = b^{-1} E_{a,1}^{\mathrm{NLS}}$ for
$b > 0$. -/
theorem nlsInfEnergy_2d_scaling (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nlsInfEnergy 2 a b = b⁻¹ * nlsInfEnergy 2 a 1 := by
  have hs : 0 < √b := Real.sqrt_pos.mpr hb
  have him : nlsEnergy 2 a b '' massSphere ⊤Ω[2] 1 =
      b⁻¹ • (nlsEnergy 2 a 1 '' massSphere ⊤Ω[2] 1) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨nlsEnergy 2 a 1 (W1p0.fiberDilateUniv (√b) hs u),
        ⟨_, (fiberDilateUniv_mem_massSphere_iff (√b) hs).mpr hu, rfl⟩, ?_⟩
      change b⁻¹ * nlsEnergy 2 a 1 (W1p0.fiberDilateUniv (√b) hs u) = nlsEnergy 2 a b u
      exact (nlsEnergy_2d_scaling a hb u).symm
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨W1p0.fiberDilateUniv (√b)⁻¹ (inv_pos.mpr hs) w,
        (fiberDilateUniv_mem_massSphere_iff (√b)⁻¹ (inv_pos.mpr hs)).mpr hw, ?_⟩
      exact nlsEnergy_2d_inv_scaling a hb w
  rw [nlsInfEnergy_def, nlsInfEnergy_def, him, Real.sInf_smul_of_nonneg (inv_nonneg.mpr hb.le)]
  rfl

/-- Equivalence of 2D NLS minimizers under $u \mapsto b^{1/2} u(b^{1/2} \cdot)$ for $b > 0$. -/
theorem isNLSMinimizer_2d_scaling (a : ℝ) {b : ℝ} (hb : 0 < b) (u : H₀¹(⊤Ω[2])) :
    IsNLSMinimizer 2 a b u ↔
      IsNLSMinimizer 2 a 1 (W1p0.fiberDilateUniv (√b) (Real.sqrt_pos.mpr hb) u) := by
  have hs : 0 < √b := Real.sqrt_pos.mpr hb
  have hm := fiberDilateUniv_mem_massSphere_iff (√b) hs (u := u) (ρ := 1)
  have he := nlsEnergy_2d_scaling a hb u
  have hi := nlsInfEnergy_2d_scaling a hb
  rw [isNLSMinimizer_iff, isNLSMinimizer_iff]
  constructor <;> rintro ⟨hmem, heq⟩
  · exact ⟨hm.mpr hmem, mul_left_cancel₀ (inv_pos.mpr hb).ne' (he.symm.trans (heq.trans hi))⟩
  · exact ⟨hm.mp hmem, he.trans ((congrArg (b⁻¹ * ·) heq).trans hi.symm)⟩

/-- Equivalence of 2D NLS minimizers under inverse fiber dilation
$w \mapsto b^{-1/2} w(b^{-1/2} \cdot)$ for $b > 0$. -/
theorem isNLSMinimizer_2d_inv_scaling (a : ℝ) {b : ℝ} (hb : 0 < b) (u : H₀¹(⊤Ω[2])) :
    IsNLSMinimizer 2 a b
        (W1p0.fiberDilateUniv (√b)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hb)) u) ↔
      IsNLSMinimizer 2 a 1 u := by
  have hs : 0 < √b := Real.sqrt_pos.mpr hb
  have h := isNLSMinimizer_2d_scaling a hb (W1p0.fiberDilateUniv (√b)⁻¹ (inv_pos.mpr hs) u)
  rwa [fiberDilateUniv_inv_cancel hs u] at h

end CoercivityAndScaling

section ThomasFermi

/-- Admissibility predicate for Thomas--Fermi densities: $\varrho \ge 0$ everywhere,
$\varrho \in L^1(\mathbb{R}^d) \cap L^3(\mathbb{R}^d)$, and $\int_{\mathbb{R}^d} \varrho = 1$. -/
def tfAdmissible (d : ℕ) (ρ : ℝ^[d] → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ MemLp ρ 1 volume ∧ MemLp ρ 3 volume ∧ (∫ x : ℝ^[d], ρ x) = 1

/-- Definitional equality for `tfAdmissible`. -/
theorem tfAdmissible_def (d : ℕ) (ρ : ℝ^[d] → ℝ) :
    tfAdmissible d ρ =
      ((∀ x, 0 ≤ ρ x) ∧ MemLp ρ 1 volume ∧ MemLp ρ 3 volume ∧ (∫ x : ℝ^[d], ρ x) = 1) := by rfl

/-- Characterization of `tfAdmissible`. -/
@[simp, grind =] theorem tfAdmissible_iff {d : ℕ} {ρ : ℝ^[d] → ℝ} :
    tfAdmissible d ρ ↔
      (∀ x, 0 ≤ ρ x) ∧ MemLp ρ 1 volume ∧ MemLp ρ 3 volume ∧ (∫ x : ℝ^[d], ρ x) = 1 := by rfl

/-- Pointwise nonnegativity of an admissible Thomas--Fermi density. -/
theorem tfAdmissible.nonneg {d : ℕ} {ρ : ℝ^[d] → ℝ} (h : tfAdmissible d ρ) :
    ∀ x, 0 ≤ ρ x := h.1

/-- $L^1$ integrability of an admissible Thomas--Fermi density. -/
theorem tfAdmissible.integrable {d : ℕ} {ρ : ℝ^[d] → ℝ} (h : tfAdmissible d ρ) :
    Integrable ρ volume :=
  memLp_one_iff_integrable.mp h.2.1

/-- $L^2$ membership of an admissible Thomas--Fermi density by $L^1 \cap L^3$ interpolation. -/
theorem tfAdmissible.memLp_two {d : ℕ} {ρ : ℝ^[d] → ℝ} (h : tfAdmissible d ρ) :
    MemLp ρ 2 volume :=
  h.2.1.of_le_of_le h.2.2.1 one_ne_zero one_le_two (by norm_num)

/-- $L^1$ integrability of $\varrho^2$ for an admissible Thomas--Fermi density $\varrho$. -/
theorem tfAdmissible.integrable_sq {d : ℕ} {ρ : ℝ^[d] → ℝ} (h : tfAdmissible d ρ) :
    Integrable (fun x : ℝ^[d] ↦ ρ x ^ 2) volume :=
  h.memLp_two.integrable_sq

/-- $L^1$ integrability of $\varrho^3$ for an admissible Thomas--Fermi density $\varrho$. -/
theorem tfAdmissible.integrable_pow_three {d : ℕ} {ρ : ℝ^[d] → ℝ} (h : tfAdmissible d ρ) :
    Integrable (fun x : ℝ^[d] ↦ ρ x ^ 3) volume := by
  have hint := h.2.2.1.integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (h.nonneg x)]

/-- For $1 \le d \le 2$ and $u \in S_1(\mathbb{R}^d)$, the density $\varrho = u^2$ is
Thomas--Fermi admissible. -/
theorem tfAdmissible_sq_value_of_mem_massSphere {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {u : H₀¹(⊤Ω[d])} (hu : u ∈ massSphere ⊤Ω[d] 1) :
    tfAdmissible d (fun x ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 2) := by
  have h2 := integrable_pow_two_value u
  have h6 := integrable_pow_six_value hd1 hd2 u
  refine ⟨fun _ ↦ sq_nonneg _, memLp_one_iff_integrable.mpr h2, ?_, ?_⟩
  · refine (integrable_norm_rpow_iff h2.aestronglyMeasurable
      (by norm_num : (3 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp ?_
    refine h6.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofNat,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  · rw [integral_pow_two_value_eq u, mem_massSphere_iff.mp hu, one_pow]

/-- Thomas--Fermi energy functional
$\mathcal{E}_{a,b}^{\mathrm{TF}}[\varrho] = \int_{\mathbb{R}^d}
\left(-\frac{a}{2} \varrho^2 + \frac{b}{6} \varrho^3\right) dx$. -/
def tfEnergy (d : ℕ) (a b : ℝ) (ρ : ℝ^[d] → ℝ) : ℝ :=
  ∫ x : ℝ^[d], (-(a / 2) * ρ x ^ 2 + (b / 6) * ρ x ^ 3)

/-- Definitional equality for `tfEnergy`. -/
theorem tfEnergy_def (d : ℕ) (a b : ℝ) (ρ : ℝ^[d] → ℝ) :
    tfEnergy d a b ρ = ∫ x : ℝ^[d], (-(a / 2) * ρ x ^ 2 + (b / 6) * ρ x ^ 3) := by rfl

/-- Completing-the-square identity for the Thomas--Fermi energy: for $b > 0$ and admissible
$\varrho$,
$\mathcal{E}_{a,b}^{\mathrm{TF}}[\varrho] = -\frac{3 a^2}{8 b} +
\frac{b}{6} \int_{\mathbb{R}^d} \varrho(x) \left(\varrho(x) - \frac{3 a}{2 b}\right)^2 dx$. -/
theorem tfEnergy_eq_add_integral_sq {d : ℕ} {a b : ℝ} (hb : 0 < b) {ρ : ℝ^[d] → ℝ}
    (hρ : tfAdmissible d ρ) :
    tfEnergy d a b ρ =
      -(3 * a ^ 2) / (8 * b) +
        (b / 6) * ∫ x : ℝ^[d], ρ x * (ρ x - 3 * a / (2 * b)) ^ 2 := by
  have h1 := hρ.integrable
  have h2 := hρ.integrable_sq
  have h3 := hρ.integrable_pow_three
  have heq : (fun x : ℝ^[d] ↦ (b / 6) * (ρ x * (ρ x - 3 * a / (2 * b)) ^ 2)) =
      fun x ↦ (-(a / 2) * ρ x ^ 2 + (b / 6) * ρ x ^ 3) + (3 * a ^ 2 / (8 * b)) * ρ x := by
    ext x
    field_simp [hb.ne']
    ring
  have hadd : (∫ x : ℝ^[d],
      (-(a / 2) * ρ x ^ 2 + (b / 6) * ρ x ^ 3) + (3 * a ^ 2 / (8 * b)) * ρ x) =
      (∫ x : ℝ^[d], -(a / 2) * ρ x ^ 2 + (b / 6) * ρ x ^ 3) +
        ∫ x : ℝ^[d], (3 * a ^ 2 / (8 * b)) * ρ x :=
    integral_add ((h2.const_mul (-(a / 2))).add (h3.const_mul (b / 6)))
      (h1.const_mul (3 * a ^ 2 / (8 * b)))
  have hsplit : (b / 6) * (∫ x : ℝ^[d], ρ x * (ρ x - 3 * a / (2 * b)) ^ 2) =
      tfEnergy d a b ρ + (3 * a ^ 2 / (8 * b)) * ∫ x : ℝ^[d], ρ x := by
    rw [← integral_const_mul, heq, hadd, integral_const_mul, tfEnergy_def]
  rw [hρ.2.2.2, mul_one] at hsplit
  have hdiv : -(3 * a ^ 2) / (8 * b) = -(3 * a ^ 2 / (8 * b)) := neg_div _ _
  linarith

/-- Lower boundedness of the Thomas--Fermi energy on admissible densities for $b > 0$. -/
theorem bddBelow_tfEnergy {d : ℕ} (a : ℝ) {b : ℝ} (hb : 0 < b) :
    BddBelow (tfEnergy d a b '' {ρ | tfAdmissible d ρ}) := by
  refine ⟨-(3 * a ^ 2) / (8 * b), ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  rw [tfEnergy_eq_add_integral_sq hb hρ]
  have hint_nn : 0 ≤ (b / 6) * ∫ x : ℝ^[d], ρ x * (ρ x - 3 * a / (2 * b)) ^ 2 :=
    mul_nonneg (by positivity)
      (integral_nonneg fun x ↦ mul_nonneg (hρ.nonneg x) (sq_nonneg _))
  linarith

/-- Thomas--Fermi ground-state energy infimum $E_{a,b}^{\mathrm{TF}}$. -/
def tfInfEnergy (d : ℕ) (a b : ℝ) : ℝ :=
  sInf (tfEnergy d a b '' {ρ | tfAdmissible d ρ})

/-- Definitional equality for `tfInfEnergy`. -/
theorem tfInfEnergy_def (d : ℕ) (a b : ℝ) :
    tfInfEnergy d a b = sInf (tfEnergy d a b '' {ρ | tfAdmissible d ρ}) := by rfl

/-- Predicate expressing that $\varrho$ is a Thomas--Fermi minimizer for `(d, a, b)`. -/
def IsTFMinimizer (d : ℕ) (a b : ℝ) (ρ : ℝ^[d] → ℝ) : Prop :=
  tfAdmissible d ρ ∧ tfEnergy d a b ρ = tfInfEnergy d a b

/-- Definitional equality for `IsTFMinimizer`. -/
theorem isTFMinimizer_def (d : ℕ) (a b : ℝ) (ρ : ℝ^[d] → ℝ) :
    IsTFMinimizer d a b ρ =
      (tfAdmissible d ρ ∧ tfEnergy d a b ρ = tfInfEnergy d a b) := by rfl

/-- Characterization of `IsTFMinimizer`. -/
@[simp, grind =] theorem isTFMinimizer_iff {d : ℕ} {a b : ℝ} {ρ : ℝ^[d] → ℝ} :
    IsTFMinimizer d a b ρ ↔
      tfAdmissible d ρ ∧ tfEnergy d a b ρ = tfInfEnergy d a b := by rfl

/-- Lebesgue volume of the Euclidean unit ball in $\mathbb{R}^d$,
$\omega_d = \pi^{d/2} / \Gamma(d/2 + 1)$. -/
def unitBallVolume (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Definitional equality for `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d = Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by rfl

/-- Positivity of the Euclidean unit ball volume $\omega_d > 0$ for every $d : \mathbb{N}$. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))

/-- Volume of an open Euclidean ball $B(x, r) \subseteq \mathbb{R}^d$ for $d \ge 1$ and
$r \ge 0$. -/
theorem volume_ball_eq_unitBallVolume {d : ℕ} (hd : 1 ≤ d) (x : ℝ^[d]) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball (Fin d) x r, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr d), unitBallVolume_def]

/-- Radius $R_{a,b}^{\mathrm{TF}} = \left(\frac{2 b}{3 a \omega_d}\right)^{1/d}$ of the
support ball of the canonical Thomas--Fermi minimizer. -/
def tfRadius (d : ℕ) (a b : ℝ) : ℝ :=
  ((2 * b / (3 * a)) / unitBallVolume d) ^ (1 / (d : ℝ))

/-- Definitional equality for `tfRadius`. -/
theorem tfRadius_def (d : ℕ) (a b : ℝ) :
    tfRadius d a b = ((2 * b / (3 * a)) / unitBallVolume d) ^ (1 / (d : ℝ)) := by rfl

/-- Positivity of `tfRadius d a b` for $a > 0$ and $b > 0$. -/
theorem tfRadius_pos (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < tfRadius d a b := by
  rw [tfRadius_def]
  exact Real.rpow_pos_of_pos
    (div_pos (div_pos (by positivity) (by positivity)) (unitBallVolume_pos d)) _

/-- Parameter scaling law $R_{a,b}^{\mathrm{TF}} = (b/a)^{1/d} R_{1,1}^{\mathrm{TF}}$ for
$a, b > 0$. -/
theorem tfRadius_eq_scaling (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tfRadius d a b = (b / a) ^ (1 / (d : ℝ)) * tfRadius d 1 1 := by
  rw [tfRadius_def, tfRadius_def]
  have hfac : (2 * b / (3 * a)) / unitBallVolume d =
      (b / a) * ((2 * 1 / (3 * 1)) / unitBallVolume d) := by
    field_simp [ha.ne', (unitBallVolume_pos d).ne']
  rw [hfac, Real.mul_rpow (div_nonneg hb.le ha.le)
    (div_pos (by norm_num) (unitBallVolume_pos d)).le]

/-- Canonical radially symmetric decreasing Thomas--Fermi minimizer
$\varrho_{a,b}^{\mathrm{TF}} = \frac{3 a}{2 b} \mathbf{1}_{B(0, R_{a,b}^{\mathrm{TF}})}$. -/
def tfCanonicalMinimizer (d : ℕ) (a b : ℝ) : ℝ^[d] → ℝ :=
  (Metric.ball (0 : ℝ^[d]) (tfRadius d a b)).indicator (fun _ ↦ 3 * a / (2 * b))

/-- Definitional equality for `tfCanonicalMinimizer`. -/
theorem tfCanonicalMinimizer_def (d : ℕ) (a b : ℝ) :
    tfCanonicalMinimizer d a b =
      (Metric.ball (0 : ℝ^[d]) (tfRadius d a b)).indicator (fun _ ↦ 3 * a / (2 * b)) := by rfl

/-- Nonnegativity of `tfCanonicalMinimizer d a b` when $a \ge 0$ and $b \ge 0$. -/
theorem tfCanonicalMinimizer_nonneg {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ^[d]) :
    0 ≤ tfCanonicalMinimizer d a b x := by
  rw [tfCanonicalMinimizer_def]
  exact indicator_nonneg (fun _ _ ↦ div_nonneg (mul_nonneg (by norm_num) ha)
    (mul_nonneg (by norm_num) hb)) x

/-- Exact scaling relation
$\varrho_{a,b}^{\mathrm{TF}}(x) = \frac{a}{b} \varrho_{1,1}^{\mathrm{TF}}((a/b)^{1/d} x)$
for $a, b > 0$. -/
theorem tfCanonicalMinimizer_eq_scaling {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : ℝ^[d]) :
    tfCanonicalMinimizer d a b x =
      (a / b) * tfCanonicalMinimizer d 1 1 (((a / b) ^ (1 / (d : ℝ))) • x) := by
  rw [tfCanonicalMinimizer_def, tfCanonicalMinimizer_def]
  have hs_pos : 0 < (a / b) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (div_pos ha hb) _
  have hinv : ((a / b) ^ (1 / (d : ℝ)))⁻¹ = (b / a) ^ (1 / (d : ℝ)) := by
    rw [← Real.inv_rpow (div_nonneg ha.le hb.le), inv_div]
  have hmem : ((a / b) ^ (1 / (d : ℝ))) • x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1) ↔
      x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b) := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
      tfRadius_eq_scaling d ha hb]
    rw [← lt_div_iff₀' hs_pos, div_eq_inv_mul, hinv]
  by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b)
  · have hx' : ((a / b) ^ (1 / (d : ℝ))) • x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1) :=
      hmem.mpr hx
    simp only [indicator_of_mem hx, indicator_of_mem hx']
    field_simp [hb.ne']
  · have hx' : ((a / b) ^ (1 / (d : ℝ))) • x ∉ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1) :=
      fun h ↦ hx (hmem.mp h)
    rw [indicator_of_notMem hx, indicator_of_notMem hx', mul_zero]

/-- Radial symmetry and monotonicity (nonincreasing in $\|x\|$) of `tfCanonicalMinimizer` for
$a, b \ge 0$. -/
theorem tfCanonicalMinimizer_radiallySymmetric_antitone {d : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {x y : ℝ^[d]} (hxy : ‖x‖ ≤ ‖y‖) :
    tfCanonicalMinimizer d a b y ≤ tfCanonicalMinimizer d a b x := by
  rw [tfCanonicalMinimizer_def]
  by_cases hy : y ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b)
  · have hx : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b) := by
      simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
      exact hxy.trans_lt hy
    simp [hx, hy]
  · rw [indicator_of_notMem hy]
    exact indicator_nonneg (fun _ _ ↦ div_nonneg (mul_nonneg (by norm_num) ha)
      (mul_nonneg (by norm_num) hb)) x

/-- Exact radial symmetry of `tfCanonicalMinimizer`: its value depends only on $\|x\|$. -/
theorem tfCanonicalMinimizer_eq_of_norm_eq {d : ℕ} (a b : ℝ) {x y : ℝ^[d]} (hxy : ‖x‖ = ‖y‖) :
    tfCanonicalMinimizer d a b x = tfCanonicalMinimizer d a b y := by
  rw [tfCanonicalMinimizer_def]
  have hmem : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b) ↔
      y ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b) := by
    simp only [Metric.mem_ball, dist_zero_right, hxy]
  by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d a b)
  · simp [hx, hmem.mp hx]
  · simp [hx, mt hmem.mpr hx]

private lemma tfInfEnergy_le_nls_alg {a b T g i4 i6 : ℝ}
    (hinf : T ≤ -(a / 2) * i4 + (b / 6) * i6) :
    T ≤ g ^ 2 - (a / 2) * i4 + (b / 6) * i6 := by
  linarith [sq_nonneg g]

/-- Pointwise Thomas--Fermi energy lower bound $E_{a,b}^{\mathrm{TF}} \le
\mathcal{E}_{a,b}^{\mathrm{NLS}}[u]$ for $1 \le d \le 2$, $b > 0$, and $u \in S_1(\mathbb{R}^d)$. -/
theorem tfInfEnergy_le_nlsEnergy {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (a : ℝ) {b : ℝ}
    (hb : 0 < b) {u : H₀¹(⊤Ω[d])} (hu : u ∈ massSphere ⊤Ω[d] 1) :
    tfInfEnergy d a b ≤ nlsEnergy d a b u := by
  have hadm := tfAdmissible_sq_value_of_mem_massSphere hd1 hd2 hu
  have hinf : tfInfEnergy d a b ≤
      tfEnergy d a b (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 2) :=
    csInf_le (bddBelow_tfEnergy a hb) ⟨_, hadm, rfl⟩
  have h4 := integrable_pow_four_value hd1 hd2 u
  have h6 := integrable_pow_six_value hd1 hd2 u
  have hpow : (fun x : ℝ^[d] ↦ -(a / 2) * (W1p.value (u : H¹(⊤Ω[d])) x ^ 2) ^ 2 +
      (b / 6) * (W1p.value (u : H¹(⊤Ω[d])) x ^ 2) ^ 3) =
      fun x ↦ -(a / 2) * W1p.value (u : H¹(⊤Ω[d])) x ^ 4 +
        (b / 6) * W1p.value (u : H¹(⊤Ω[d])) x ^ 6 := by
    ext x; ring
  have hcm4 : (∫ x : ℝ^[d], -(a / 2) * W1p.value (u : H¹(⊤Ω[d])) x ^ 4) =
      -(a / 2) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 :=
    integral_const_mul _ _
  have hcm6 : (∫ x : ℝ^[d], (b / 6) * W1p.value (u : H¹(⊤Ω[d])) x ^ 6) =
      (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 :=
    integral_const_mul _ _
  have hadd : (∫ x : ℝ^[d], -(a / 2) * W1p.value (u : H¹(⊤Ω[d])) x ^ 4 +
      (b / 6) * W1p.value (u : H¹(⊤Ω[d])) x ^ 6) =
      -(a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
        (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 :=
    (integral_add (h4.const_mul (-(a / 2))) (h6.const_mul (b / 6))).trans
      (congrArg₂ (· + ·) hcm4 hcm6)
  have htf_eq : tfEnergy d a b (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 2) =
      -(a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
        (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 :=
    (tfEnergy_def d a b _).trans ((congrArg (fun f ↦ ∫ x : ℝ^[d], f x) hpow).trans hadd)
  rw [nlsEnergy_def]
  exact tfInfEnergy_le_nls_alg (hinf.trans_eq htf_eq)

/-- Infimum comparison $E_{a,b}^{\mathrm{TF}} \le E_{a,b}^{\mathrm{NLS}}$ for $1 \le d \le 2$
and $b > 0$. -/
theorem tfInfEnergy_le_nlsInfEnergy {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (a : ℝ) {b : ℝ}
    (hb : 0 < b) :
    tfInfEnergy d a b ≤ nlsInfEnergy d a b := by
  rw [nlsInfEnergy_def]
  refine le_csInf (nonempty_nlsEnergy_massSphere a b) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact tfInfEnergy_le_nlsEnergy hd1 hd2 a hb hu

end ThomasFermi

end Papers.arxiv_2608_29876
