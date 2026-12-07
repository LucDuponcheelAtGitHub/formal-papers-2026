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

public import Papers.arxiv_2608_29876.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Euler--Lagrange Equation and Elliptic Regularity for NLS Minimizers

Lower-boundedness on the unit mass sphere, the weak cubic--quintic Euler--Lagrange equation with
strictly positive frequency $\lambda > 0$, and classical $C^2(\mathbb{R}^d)$ regularity and decay
at infinity for solutions in dimensions $d \in \{1, 2\}$.

## Main declarations

* **Lower-boundedness wrapper**: `bddBelow_nlsEnergy_massSphere`.
* **Weak cubic--quintic Euler--Lagrange equation**:
  `IsWeakCubicQuinticSol`,
  `isWeakCubicQuinticSol_def`,
  `isWeakCubicQuinticSol_iff`,
  `isWeakCubicQuinticSol_zero`,
  `IsWeakCubicQuinticSol.neg`,
  `IsWeakCubicQuinticSol.translateUniv`,
  `IsWeakCubicQuinticSol.freq_eq_of_mem_massSphere`,
  `IsWeakCubicQuinticSol.absW1p0_same_freq`,
  `exists_pos_freq_isWeakCubicQuinticSol_of_isNLSMinimizer`.
* **Classical $C^2$ regularity and decay**:
  `exists_classicalC2_of_isWeakCubicQuinticSol`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex`
(`arXiv:2608.29876`):

* `\label{energy:NLS}`, `\label{functional:NLS}`, and Remark 1.3(1) —
  `IsWeakCubicQuinticSol`,
  `exists_pos_freq_isWeakCubicQuinticSol_of_isNLSMinimizer`,
  `exists_classicalC2_of_isWeakCubicQuinticSol`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric PDE Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace Laplacian Pointwise

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section EulerLagrange

/-- Combined lower-boundedness of `nlsEnergy d a b` on the unit $L^2$-mass sphere for
$1 \le d \le 2$, $b \ge 0$, whenever either $d = 1$, $b > 0$, or $a \le a_*$. -/
theorem bddBelow_nlsEnergy_massSphere {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hreg : d = 1 ∨ 0 < b ∨ a ≤ aStar) :
    BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1) := by
  rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
  · exact bddBelow_nlsEnergy_massSphere_1d a hb
  · refine bddBelow_nlsEnergy_massSphere_2d a hb ?_
    rcases hreg with h1 | hpos | ha
    · exact absurd h1 (by decide)
    · exact Or.inl hpos
    · exact Or.inr ha

/-- Weak whole-space Euler--Lagrange equation
$-\Delta u + \lambda u = a u^3 - \frac{b}{2} u^5$ for $u \in H^1(\mathbb{R}^d)$. -/
def IsWeakCubicQuinticSol (d : ℕ) (a b lam : ℝ) (u : H₀¹(⊤Ω[d])) : Prop :=
  ∀ v : H₀¹(⊤Ω[d]),
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
    ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
        lam * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
      a * (∫ x : ℝ^[d],
        W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) -
      (b / 2) * (∫ x : ℝ^[d],
        W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x)

/-- Definitional equality for `IsWeakCubicQuinticSol`. -/
theorem isWeakCubicQuinticSol_def (d : ℕ) (a b lam : ℝ) (u : H₀¹(⊤Ω[d])) :
    IsWeakCubicQuinticSol d a b lam u = ∀ v : H₀¹(⊤Ω[d]),
      Integrable (fun x : ℝ^[d] ↦
        W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
      Integrable (fun x : ℝ^[d] ↦
        W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
      ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
          lam * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
        a * (∫ x : ℝ^[d],
          W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) -
        (b / 2) * (∫ x : ℝ^[d],
          W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) := by rfl

/-- Characterization of `IsWeakCubicQuinticSol` via testing against all
$v \in H^1(\mathbb{R}^d)$. -/
@[grind =] theorem isWeakCubicQuinticSol_iff {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])} :
    IsWeakCubicQuinticSol d a b lam u ↔ ∀ v : H₀¹(⊤Ω[d]),
      Integrable (fun x : ℝ^[d] ↦
        W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
      Integrable (fun x : ℝ^[d] ↦
        W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
      ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
          lam * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
        a * (∫ x : ℝ^[d],
          W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) -
        (b / 2) * (∫ x : ℝ^[d],
          W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) := by rfl

private lemma zero_weak_alg (a b lam g v i3 i5 : ℝ)
    (hg : g = 0) (hv : v = 0) (h3 : i3 = 0) (h5 : i5 = 0) :
    g + lam * v = a * i3 - (b / 2) * i5 := by
  rw [hg, hv, h3, h5]
  ring

/-- The zero function $0 \in H^1(\mathbb{R}^d)$ solves `IsWeakCubicQuinticSol` for every
`a, b, lam`. -/
theorem isWeakCubicQuinticSol_zero (d : ℕ) (a b lam : ℝ) :
    IsWeakCubicQuinticSol d a b lam (0 : H₀¹(⊤Ω[d])) := by
  rw [isWeakCubicQuinticSol_iff]
  intro v
  have hgv : W1p.gradient ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) = 0 := by
    rw [Submodule.coe_zero, W1p.gradient_zero]
  have hvv : W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) = 0 := by
    rw [Submodule.coe_zero, W1p.value_zero]
  have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))) =ᵐ[volume] 0 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))
  have h3 : (fun x : ℝ^[d] ↦
      W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 3 *
        W1p.value (v : H¹(⊤Ω[d])) x) =ᵐ[volume] 0 :=
    hz.mono fun x hx ↦ by
      dsimp only
      rw [hvv, hx, Pi.zero_apply, zero_pow (by decide), zero_mul]
  have h5 : (fun x : ℝ^[d] ↦
      W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 5 *
        W1p.value (v : H¹(⊤Ω[d])) x) =ᵐ[volume] 0 :=
    hz.mono fun x hx ↦ by
      dsimp only
      rw [hvv, hx, Pi.zero_apply, zero_pow (by decide), zero_mul]
  have hg_in : ⟪W1p.gradient ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])),
      W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ = 0 := by
    rw [hgv, inner_zero_left]
  have hv_in : ⟪W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])),
      W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ = 0 := by
    rw [hvv, inner_zero_left]
  have h3_eq : (∫ x : ℝ^[d], W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 3 *
      W1p.value (v : H¹(⊤Ω[d])) x) = 0 := by
    rw [integral_congr_ae h3, Pi.zero_def, integral_zero]
  have h5_eq : (∫ x : ℝ^[d], W1p.value ((0 : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 5 *
      W1p.value (v : H¹(⊤Ω[d])) x) = 0 := by
    rw [integral_congr_ae h5, Pi.zero_def, integral_zero]
  exact ⟨(integrable_zero _ _ _).congr h3.symm, (integrable_zero _ _ _).congr h5.symm,
    zero_weak_alg a b lam _ _ _ _ hg_in hv_in h3_eq h5_eq⟩

private lemma neg_value_top_ae {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    (W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      -(W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) := by
  simpa only [Submodule.coe_neg, Opens.coe_top, Measure.restrict_univ] using
    W1p.value_neg_ae (u : H¹(⊤Ω[d]))

private lemma integrable_and_integral_pow_odd_neg {d k : ℕ} (hk : Odd k)
    {f g h : ℝ^[d] → ℝ} (hint : Integrable (fun x ↦ f x ^ k * h x) volume)
    (hae : g =ᵐ[volume] -f) :
    Integrable (fun x ↦ g x ^ k * h x) volume ∧
      (∫ x : ℝ^[d], g x ^ k * h x) = -∫ x : ℝ^[d], f x ^ k * h x := by
  have heq : (fun x ↦ g x ^ k * h x) =ᵐ[volume] fun x ↦ -(f x ^ k * h x) :=
    hae.mono fun x hx ↦ by dsimp only; rw [hx, Pi.neg_apply, hk.neg_pow, neg_mul]
  exact ⟨hint.neg.congr heq.symm, (integral_congr_ae heq).trans (integral_neg _)⟩

private lemma neg_weak_alg (a b lam g₁ g₂ v₁ v₂ i₃₁ i₃₂ i₅₁ i₅₂ : ℝ)
    (hg : g₁ = -g₂) (hv : v₁ = -v₂) (h3 : i₃₁ = -i₃₂) (h5 : i₅₁ = -i₅₂)
    (heq : g₂ + lam * v₂ = a * i₃₂ - (b / 2) * i₅₂) :
    g₁ + lam * v₁ = a * i₃₁ - (b / 2) * i₅₁ := by
  rw [hg, hv, h3, h5]
  linarith

private lemma inner_gradient_neg_left_top {d : ℕ} (u v : H₀¹(⊤Ω[d])) :
    ⟪W1p.gradient ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ =
      -⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ := by
  have h : W1p.gradient ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) = -W1p.gradient (u : H¹(⊤Ω[d])) := by
    rw [Submodule.coe_neg, W1p.gradient_neg]
  rw [h, inner_neg_left]

private lemma inner_value_neg_left_top {d : ℕ} (u v : H₀¹(⊤Ω[d])) :
    ⟪W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
      -⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ := by
  have h : W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) = -W1p.value (u : H¹(⊤Ω[d])) := by
    rw [Submodule.coe_neg, W1p.value_neg]
  rw [h, inner_neg_left]

private lemma neg_weak_part1 {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (v : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) volume :=
  (integrable_and_integral_pow_odd_neg (by decide : Odd 3)
    ((isWeakCubicQuinticSol_iff.mp h) v).1 (neg_value_top_ae u)).1

private lemma neg_weak_part2 {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (v : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) volume :=
  (integrable_and_integral_pow_odd_neg (by decide : Odd 5)
    ((isWeakCubicQuinticSol_iff.mp h) v).2.1 (neg_value_top_ae u)).1

private lemma neg_weak_part3 {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (v : H₀¹(⊤Ω[d])) :
    ⟪W1p.gradient ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
        lam * ⟪W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
      a * (∫ x : ℝ^[d],
        W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) -
      (b / 2) * (∫ x : ℝ^[d],
        W1p.value ((-u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) := by
  have hv_all := (isWeakCubicQuinticSol_iff.mp h) v
  have h3 := (integrable_and_integral_pow_odd_neg (by decide : Odd 3) hv_all.1
    (neg_value_top_ae u)).2
  have h5 := (integrable_and_integral_pow_odd_neg (by decide : Odd 5) hv_all.2.1
    (neg_value_top_ae u)).2
  exact neg_weak_alg a b lam _ _ _ _ _ _ _ _
    (inner_gradient_neg_left_top u v) (inner_value_neg_left_top u v) h3 h5 hv_all.2.2

/-- Oddness symmetry of `IsWeakCubicQuinticSol` under $u \mapsto -u$. -/
theorem IsWeakCubicQuinticSol.neg {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) :
    IsWeakCubicQuinticSol d a b lam (-u) :=
  isWeakCubicQuinticSol_iff.mpr fun v ↦ ⟨neg_weak_part1 h v, neg_weak_part2 h v, neg_weak_part3 h v⟩

private lemma inner_l2_eq_of_ae_sub_top {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (y : ℝ^[d]) (f₁ g₁ f₂ g₂ : Lp F 2 (volume.restrict ⊤Ω[d]))
    (hf : (f₁ : ℝ^[d] → F) =ᵐ[volume] fun x ↦ f₂ (x - y))
    (hg : (g₁ : ℝ^[d] → F) =ᵐ[volume] fun x ↦ g₂ (x - y)) : ⟪f₁, g₁⟫_ℝ = ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hae : (fun x ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume] fun x ↦ ⟪f₂ (x - y), g₂ (x - y)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by change ⟪f₁ x, g₁ x⟫_ℝ = _; rw [hxf, hxg])
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ)

private lemma eq_translateUniv_neg_top {d : ℕ} (y : ℝ^[d]) (v : H₀¹(⊤Ω[d])) :
    v = W1p0.translateUniv y (W1p0.translateUniv (-y) v) := by
  simpa only [W1p0.translateUniv_symm] using
    ((W1p0.translateUniv y).apply_symm_apply v).symm

private lemma value_eq_ae_translateUniv_neg_top {d : ℕ} (y : ℝ^[d]) (v : H₀¹(⊤Ω[d])) :
    (W1p.value (v : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (W1p0.translateUniv (-y) v : H¹(⊤Ω[d])) (x - y) := by
  have heq : (W1p.value (v : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =
      W1p.value (W1p0.translateUniv y (W1p0.translateUniv (-y) v) : H¹(⊤Ω[d])) :=
    congrArg (fun w : H₀¹(⊤Ω[d]) ↦ (W1p.value (w : H¹(⊤Ω[d])) : ℝ^[d] → ℝ))
      (eq_translateUniv_neg_top y v)
  rw [heq]
  exact W1p0.value_translateUniv_ae y (W1p0.translateUniv (-y) v)

private lemma gradient_eq_ae_translateUniv_neg_top {d : ℕ} (y : ℝ^[d]) (v : H₀¹(⊤Ω[d])) :
    (W1p.gradient (v : H¹(⊤Ω[d])) : ℝ^[d] → ℝ^[d]) =ᵐ[volume]
      fun x ↦ W1p.gradient (W1p0.translateUniv (-y) v : H¹(⊤Ω[d])) (x - y) := by
  have heq : (W1p.gradient (v : H¹(⊤Ω[d])) : ℝ^[d] → ℝ^[d]) =
      W1p.gradient (W1p0.translateUniv y (W1p0.translateUniv (-y) v) : H¹(⊤Ω[d])) :=
    congrArg (fun w : H₀¹(⊤Ω[d]) ↦ (W1p.gradient (w : H¹(⊤Ω[d])) : ℝ^[d] → ℝ^[d]))
      (eq_translateUniv_neg_top y v)
  rw [heq]
  exact W1p0.gradient_translateUniv_ae y (W1p0.translateUniv (-y) v)

private lemma integrable_and_integral_pow_translate {d : ℕ} (k : ℕ)
    {f₁ g₁ f₂ g₂ : ℝ^[d] → ℝ} {y : ℝ^[d]}
    (hf : f₁ =ᵐ[volume] fun x ↦ f₂ (x - y)) (hg : g₁ =ᵐ[volume] fun x ↦ g₂ (x - y))
    (hint : Integrable (fun x ↦ f₂ x ^ k * g₂ x) volume) :
    Integrable (fun x ↦ f₁ x ^ k * g₁ x) volume ∧
      (∫ x : ℝ^[d], f₁ x ^ k * g₁ x) = ∫ x : ℝ^[d], f₂ x ^ k * g₂ x := by
  have hae : (fun x ↦ f₁ x ^ k * g₁ x) =ᵐ[volume]
      (fun x ↦ f₂ x ^ k * g₂ x) ∘ fun x ↦ x - y :=
    hf.mp (hg.mono fun x hxg hxf ↦ by dsimp only [Function.comp_apply]; rw [hxf, hxg])
  refine ⟨((measurePreserving_sub_right volume y).integrable_comp_of_integrable hint).congr
    hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ f₂ x ^ k * g₂ x)

private lemma tr_weak_alg (a b lam g₁ g₂ v₁ v₂ i₃₁ i₃₂ i₅₁ i₅₂ : ℝ)
    (hg : g₁ = g₂) (hv : v₁ = v₂) (h3 : i₃₁ = i₃₂) (h5 : i₅₁ = i₅₂)
    (heq : g₂ + lam * v₂ = a * i₃₂ - (b / 2) * i₅₂) :
    g₁ + lam * v₁ = a * i₃₁ - (b / 2) * i₅₁ := by
  rw [hg, hv, h3, h5]
  exact heq

private lemma tr_weak_part1 {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (y : ℝ^[d]) (v : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x)
      volume :=
  (integrable_and_integral_pow_translate 3 (W1p0.value_translateUniv_ae y u)
    (value_eq_ae_translateUniv_neg_top y v)
    ((isWeakCubicQuinticSol_iff.mp h) (W1p0.translateUniv (-y) v)).1).1

private lemma tr_weak_part2 {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (y : ℝ^[d]) (v : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x)
      volume :=
  (integrable_and_integral_pow_translate 5 (W1p0.value_translateUniv_ae y u)
    (value_eq_ae_translateUniv_neg_top y v)
    ((isWeakCubicQuinticSol_iff.mp h) (W1p0.translateUniv (-y) v)).2.1).1

private lemma tr_weak_part3 {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (y : ℝ^[d]) (v : H₀¹(⊤Ω[d])) :
    ⟪W1p.gradient (W1p0.translateUniv y u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
        lam * ⟪W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
      a * (∫ x : ℝ^[d],
        W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) -
      (b / 2) * (∫ x : ℝ^[d],
        W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ 5 *
          W1p.value (v : H¹(⊤Ω[d])) x) := by
  have hv_all := (isWeakCubicQuinticSol_iff.mp h) (W1p0.translateUniv (-y) v)
  have h3 := (integrable_and_integral_pow_translate 3 (W1p0.value_translateUniv_ae y u)
    (value_eq_ae_translateUniv_neg_top y v) hv_all.1).2
  have h5 := (integrable_and_integral_pow_translate 5 (W1p0.value_translateUniv_ae y u)
    (value_eq_ae_translateUniv_neg_top y v) hv_all.2.1).2
  have hg := inner_l2_eq_of_ae_sub_top y
    (W1p.gradient (W1p0.translateUniv y u : H¹(⊤Ω[d])))
    (W1p.gradient (v : H¹(⊤Ω[d])))
    (W1p.gradient (u : H¹(⊤Ω[d])))
    (W1p.gradient (W1p0.translateUniv (-y) v : H¹(⊤Ω[d])))
    (W1p0.gradient_translateUniv_ae y u) (gradient_eq_ae_translateUniv_neg_top y v)
  have hv := inner_l2_eq_of_ae_sub_top y
    (W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])))
    (W1p.value (v : H¹(⊤Ω[d])))
    (W1p.value (u : H¹(⊤Ω[d])))
    (W1p.value (W1p0.translateUniv (-y) v : H¹(⊤Ω[d])))
    (W1p0.value_translateUniv_ae y u) (value_eq_ae_translateUniv_neg_top y v)
  exact tr_weak_alg a b lam _ _ _ _ _ _ _ _ hg hv h3 h5 hv_all.2.2

/-- Translation invariance of `IsWeakCubicQuinticSol`. -/
theorem IsWeakCubicQuinticSol.translateUniv {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (y : ℝ^[d]) :
    IsWeakCubicQuinticSol d a b lam (W1p0.translateUniv y u) :=
  isWeakCubicQuinticSol_iff.mpr fun v ↦
    ⟨tr_weak_part1 h y v, tr_weak_part2 h y v, tr_weak_part3 h y v⟩

private lemma freq_eq_alg {a b lam g v i4 i6 : ℝ} (hv : v = 1)
    (heq : g + lam * v = a * i4 - (b / 2) * i6) :
    lam = a * i4 - g - (b / 2) * i6 := by
  rw [hv, mul_one] at heq
  linarith

/-- Every unit-mass weak solution of the cubic--quintic equation has frequency uniquely determined
by $\lambda = a \int u^4 - \|\nabla u\|_{L^2}^2 - \frac{b}{2} \int u^6$. -/
theorem IsWeakCubicQuinticSol.freq_eq_of_mem_massSphere {d : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[d])}
    (h : IsWeakCubicQuinticSol d a b lam u) (hu : u ∈ massSphere ⊤Ω[d] 1) :
    lam = a * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) -
      ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
      (b / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) := by
  have heq := ((isWeakCubicQuinticSol_iff.mp h) u).2.2
  have hp4 : (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (u : H¹(⊤Ω[d])) x) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hp6 : (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (u : H¹(⊤Ω[d])) x) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hgn := real_inner_self_eq_norm_sq (W1p.gradient (u : H¹(⊤Ω[d])))
  have hvn : ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (u : H¹(⊤Ω[d]))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_massSphere_iff.mp hu, one_pow]
  rw [hgn, hp4, hp6] at heq
  exact freq_eq_alg hvn heq

private lemma norm_gradient_pos_of_mem_massSphere {d : ℕ} (hd : 1 ≤ d) {u : H₀¹(⊤Ω[d])}
    (hu : u ∈ massSphere ⊤Ω[d] 1) : 0 < ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ := by
  refine norm_pos_iff.mpr fun hg ↦ ?_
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
  have hval : ‖W1p.value (u : H¹(⊤Ω[d]))‖ = 0 := by
    have hsq : ‖W1p.value (u : H¹(⊤Ω[d]))‖ ^ 2 = 0 := by
      rw [← integral_pow_two_value_eq u]
      have hz : (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 2) =ᵐ[volume] 0 :=
        hc.mono fun x hx ↦ by dsimp only; rw [hx, hc0, zero_pow (by decide)]; rfl
      rw [integral_congr_ae hz, Pi.zero_def, integral_zero]
    exact sq_eq_zero_iff.mp hsq
  have h1 := mem_massSphere_iff.mp hu
  rw [hval] at h1
  norm_num at h1

private lemma pow_deriv_bound_alg {k : ℕ} (hk : 2 ≤ k) (t a b : ℝ) (ht : |t| ≤ 1) :
    (k : ℝ) * |a + t * b| ^ (k - 1) * |b| ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) * (|a| ^ k + |b| ^ k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hab : |a + t * b| ≤ 2 * max |a| |b| := by
    have h1 : |a + t * b| ≤ |a| + |t * b| := abs_add_le _ _
    have h2 : |t * b| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht
    linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hm_pow : (max |a| |b|) ^ k ≤ |a| ^ k + |b| ^ k := by
    rcases le_total |a| |b| with hfg | hgf
    · rw [max_eq_right hfg]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left hgf]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  have hmul : (max |a| |b|) ^ (k - 1) * max |a| |b| = (max |a| |b|) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc (k : ℝ) * |a + t * b| ^ (k - 1) * |b|
      ≤ (k : ℝ) * (2 * max |a| |b|) ^ (k - 1) * max |a| |b| := by
        gcongr
        · exact le_max_right _ _
    _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * ((max |a| |b|) ^ (k - 1) * max |a| |b|) := by
        rw [mul_pow]; ring
    _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * (max |a| |b|) ^ k := by rw [hmul]
    _ ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) * (|a| ^ k + |b| ^ k) := by gcongr

private lemma hasDerivAt_integral_pow_linear {d : ℕ} {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    {f g : ℝ^[d] → ℝ} (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf_int : Integrable (fun x : ℝ^[d] ↦ f x ^ k) volume)
    (hg_int : Integrable (fun x : ℝ^[d] ↦ g x ^ k) volume) :
    Integrable (fun x : ℝ^[d] ↦ f x ^ (k - 1) * g x) volume ∧
      HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ^[d], (f x + t * g x) ^ k)
        ((k : ℝ) * ∫ x : ℝ^[d], f x ^ (k - 1) * g x) 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (fun x : ℝ^[d] ↦ (f x + t * g x) ^ k) volume :=
    fun t ↦ (hf_m.add (hg_m.const_mul t)).pow k
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ^[d] ↦ (k : ℝ) * f x ^ (k - 1) * g x) volume :=
    (((hf_m.pow (k - 1)).const_mul (k : ℝ)).mul hg_m)
  have hbound : ∀ x : ℝ^[d], ∀ t ∈ closedBall (0 : ℝ) 1,
      ‖(k : ℝ) * (f x + t * g x) ^ (k - 1) * g x‖ ≤
        (k : ℝ) * (2 : ℝ) ^ (k - 1) * (f x ^ k + g x ^ k) := fun x t ht ↦ by
    have ht1 : |t| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    have hfx_abs : |f x| ^ k = f x ^ k := by
      obtain ⟨m, rfl⟩ := hk_even
      rw [← two_mul m, pow_mul, sq_abs, ← pow_mul]
    have hgx_abs : |g x| ^ k = g x ^ k := by
      obtain ⟨m, rfl⟩ := hk_even
      rw [← two_mul m, pow_mul, sq_abs, ← pow_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk_pos, abs_pow, ← hfx_abs, ← hgx_abs]
    exact pow_deriv_bound_alg hk t (f x) (g x) ht1
  have hdiff : ∀ x : ℝ^[d], ∀ t ∈ closedBall (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (f x + s * g x) ^ k)
        ((k : ℝ) * (f x + t * g x) ^ (k - 1) * g x) t := fun x t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ f x + s * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    exact ((hlin.pow k)).congr_deriv (by ring)
  obtain ⟨hint_k, hderiv_k⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall hF_meas)
    (by simpa only [zero_mul, add_zero] using hf_int)
    (by simpa only [zero_mul, add_zero] using hF'_meas)
    (Eventually.of_forall hbound)
    ((hf_int.add hg_int).const_mul _)
    (Eventually.of_forall hdiff)
  refine ⟨(hint_k.const_mul (1 / (k : ℝ))).congr (Eventually.of_forall fun x ↦ by
    simp only [zero_mul, add_zero]; field_simp [hk_pos.ne']), ?_⟩
  refine hderiv_k.congr_deriv ?_
  simp only [zero_mul, add_zero]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma exists_w1p0_lincomb_top {d : ℕ} (s t : ℝ) (u v : H₀¹(⊤Ω[d])) :
    ∃ w : H₀¹(⊤Ω[d]),
      W1p.value (w : H¹(⊤Ω[d])) =
        s • (W1p.value (u : H¹(⊤Ω[d])) + t • W1p.value (v : H¹(⊤Ω[d]))) ∧
      W1p.gradient (w : H¹(⊤Ω[d])) =
        s • (W1p.gradient (u : H¹(⊤Ω[d])) + t • W1p.gradient (v : H¹(⊤Ω[d]))) := by
  refine ⟨⟨s • ((u : H¹(⊤Ω[d])) + t • (v : H¹(⊤Ω[d]))),
    Submodule.smul_mem _ s (Submodule.add_mem _ u.2 (Submodule.smul_mem _ t v.2))⟩, ?_, ?_⟩
  · change W1p.value (s • ((u : H¹(⊤Ω[d])) + t • (v : H¹(⊤Ω[d])))) = _
    rw [W1p.value_smul (mu := volume) (Omega := ⊤Ω[d]) (p := 2),
      W1p.value_add (mu := volume) (Omega := ⊤Ω[d]) (p := 2),
      W1p.value_smul (mu := volume) (Omega := ⊤Ω[d]) (p := 2)]
  · change W1p.gradient (s • ((u : H¹(⊤Ω[d])) + t • (v : H¹(⊤Ω[d])))) = _
    rw [W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[d]) (p := 2),
      W1p.gradient_add (mu := volume) (Omega := ⊤Ω[d]) (p := 2),
      W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[d]) (p := 2)]

private lemma norm_smul_add_smul_sq_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y : F) (s t : ℝ) :
    ‖s • (x + t • y)‖ ^ 2 = s ^ 2 * (‖x‖ ^ 2 + 2 * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma nlsEnergy_of_eq_lincomb_alg (a b s g i4 i6 G I4 I6 : ℝ)
    (hg : g = s ^ 2 * G) (h4 : i4 = s ^ 4 * I4) (h6 : i6 = s ^ 6 * I6) :
    g - (a / 2) * i4 + (b / 6) * i6 =
      s ^ 2 * G - (a / 2) * s ^ 4 * I4 + (b / 6) * s ^ 6 * I6 := by
  rw [hg, h4, h6]
  ring

private lemma value_ae_of_eq_lincomb_top {d : ℕ} {s t : ℝ} {w u v : H₀¹(⊤Ω[d])}
    (hval : W1p.value (w : H¹(⊤Ω[d])) =
      s • (W1p.value (u : H¹(⊤Ω[d])) + t • W1p.value (v : H¹(⊤Ω[d])))) :
    (W1p.value (w : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ s * (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) := by
  rw [hval]
  have hs := Lp.coeFn_smul s (W1p.value (u : H¹(⊤Ω[d])) + t • W1p.value (v : H¹(⊤Ω[d])))
  have ha := Lp.coeFn_add (W1p.value (u : H¹(⊤Ω[d]))) (t • W1p.value (v : H¹(⊤Ω[d])))
  have ht := Lp.coeFn_smul t (W1p.value (v : H¹(⊤Ω[d])))
  simp only [Opens.coe_top, Measure.restrict_univ] at hs ha ht
  filter_upwards [hs, ha, ht] with x hsx hax htx
  rw [hsx, Pi.smul_apply, smul_eq_mul, hax, Pi.add_apply, htx, Pi.smul_apply, smul_eq_mul]

private lemma nlsEnergy_of_eq_lincomb_top {d : ℕ} (a b : ℝ) {s t : ℝ} {w u v : H₀¹(⊤Ω[d])}
    (hval : W1p.value (w : H¹(⊤Ω[d])) =
      s • (W1p.value (u : H¹(⊤Ω[d])) + t • W1p.value (v : H¹(⊤Ω[d]))))
    (hgrad : W1p.gradient (w : H¹(⊤Ω[d])) =
      s • (W1p.gradient (u : H¹(⊤Ω[d])) + t • W1p.gradient (v : H¹(⊤Ω[d])))) :
    nlsEnergy d a b w =
      s ^ 2 * (‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 +
          2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
          t ^ 2 * ‖W1p.gradient (v : H¹(⊤Ω[d]))‖ ^ 2) -
        (a / 2) * s ^ 4 *
          (∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ 4) +
        (b / 6) * s ^ 6 *
          (∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ 6) := by
  have hg : ‖W1p.gradient (w : H¹(⊤Ω[d]))‖ ^ 2 =
      s ^ 2 * (‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 +
        2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
        t ^ 2 * ‖W1p.gradient (v : H¹(⊤Ω[d]))‖ ^ 2) := by
    rw [hgrad]
    exact norm_smul_add_smul_sq_top _ _ s t
  have hval_ae := value_ae_of_eq_lincomb_top hval
  have hpow_int : ∀ k : ℕ, (∫ x : ℝ^[d], W1p.value (w : H¹(⊤Ω[d])) x ^ k) =
      s ^ k * ∫ x : ℝ^[d],
        (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ k := fun k ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (hval_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, mul_pow]
  exact (nlsEnergy_def d a b w).trans
    (nlsEnergy_of_eq_lincomb_alg a b s _ _ _ _ _ _ hg (hpow_int 4) (hpow_int 6))

private lemma inv_sqrt_sq_mul_eq_one {x : ℝ} (hx : 0 < x) : (1 / √x) ^ 2 * x = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt hx.le, one_div]
  exact inv_mul_cancel₀ hx.ne'

private lemma sq_eq_one_imp_eq_one {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 = 1) : r = 1 := by
  nlinarith

private lemma mem_massSphere_of_eq_lincomb_top {d : ℕ} {t : ℝ} {w u v : H₀¹(⊤Ω[d])}
    (hu_sph : u ∈ massSphere ⊤Ω[d] 1)
    (ht : 0 < 1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
      t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2)
    (hval : W1p.value (w : H¹(⊤Ω[d])) =
      (1 / √(1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2)) •
        (W1p.value (u : H¹(⊤Ω[d])) + t • W1p.value (v : H¹(⊤Ω[d])))) :
    w ∈ massSphere ⊤Ω[d] 1 := by
  have h1 : ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 =
      (1 / √(1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2)) ^ 2 *
        (‖W1p.value (u : H¹(⊤Ω[d]))‖ ^ 2 +
          2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
          t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2) := by
    rw [hval]
    exact norm_smul_add_smul_sq_top _ _ _ t
  have hu1 : ‖W1p.value (u : H¹(⊤Ω[d]))‖ ^ 2 = 1 := by
    rw [mem_massSphere_iff.mp hu_sph, one_pow]
  rw [hu1] at h1
  have hsq : ‖W1p.value (w : H¹(⊤Ω[d]))‖ ^ 2 = 1 := h1.trans (inv_sqrt_sq_mul_eq_one ht)
  exact mem_massSphere_iff.mpr (sq_eq_one_imp_eq_one (norm_nonneg _) hsq)

private lemma nlsEnergy_le_variation_at {d : ℕ} {a b : ℝ}
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1)) {u : H₀¹(⊤Ω[d])}
    (hu_sph : u ∈ massSphere ⊤Ω[d] 1) (hu_min : nlsEnergy d a b u = nlsInfEnergy d a b)
    (v : H₀¹(⊤Ω[d])) {t : ℝ}
    (ht : 0 < 1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
      t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2) :
    ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
        (a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
        (b / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) ≤
      (1 / √(1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2)) ^ 2 *
        (‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 +
          2 * t * ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
          t ^ 2 * ‖W1p.gradient (v : H¹(⊤Ω[d]))‖ ^ 2) -
      (a / 2) * (1 / √(1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2)) ^ 4 *
        (∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ 4) +
      (b / 6) * (1 / √(1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
        t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2)) ^ 6 *
        (∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ 6) := by
  let s : ℝ := 1 / √(1 + 2 * t * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ +
    t ^ 2 * ‖W1p.value (v : H¹(⊤Ω[d]))‖ ^ 2)
  obtain ⟨w, hval, hgrad⟩ := exists_w1p0_lincomb_top s t u v
  have hw_mem := mem_massSphere_of_eq_lincomb_top hu_sph ht hval
  have hle : nlsEnergy d a b u ≤ nlsEnergy d a b w :=
    hu_min.le.trans (nlsInfEnergy_le_of_mem_massSphere hbdd hw_mem)
  exact (nlsEnergy_def d a b u).symm.trans_le
    (hle.trans_eq (nlsEnergy_of_eq_lincomb_top a b hval hgrad))

private lemma lagrange_cubic_quintic_scalar {a b G₀ G₁ G₂ V₁ V₂ I₄₀ I₄₁ I₆₀ I₆₁ : ℝ}
    {I4 I6 : ℝ → ℝ} (hI4_0 : I4 0 = I₄₀) (hI6_0 : I6 0 = I₆₀)
    (hdI4 : HasDerivAt I4 (4 * I₄₁) 0) (hdI6 : HasDerivAt I6 (6 * I₆₁) 0)
    (hle : ∀ t : ℝ, 0 < 1 + 2 * t * V₁ + t ^ 2 * V₂ →
      G₀ - (a / 2) * I₄₀ + (b / 6) * I₆₀ ≤
        (1 / √(1 + 2 * t * V₁ + t ^ 2 * V₂)) ^ 2 * (G₀ + 2 * t * G₁ + t ^ 2 * G₂) -
          (a / 2) * (1 / √(1 + 2 * t * V₁ + t ^ 2 * V₂)) ^ 4 * I4 t +
          (b / 6) * (1 / √(1 + 2 * t * V₁ + t ^ 2 * V₂)) ^ 6 * I6 t) :
    G₁ + (a * I₄₀ - G₀ - (b / 2) * I₆₀) * V₁ = a * I₄₁ - (b / 2) * I₆₁ := by
  let n : ℝ → ℝ := fun t ↦ 1 + 2 * t * V₁ + t ^ 2 * V₂
  let g : ℝ → ℝ := fun t ↦ G₀ + 2 * t * G₁ + t ^ 2 * G₂
  let s : ℝ → ℝ := fun t ↦ 1 / √(n t)
  have hn0 : n 0 = 1 := by dsimp [n]; ring
  have hg0 : g 0 = G₀ := by dsimp [g]; ring
  have hs0 : s 0 = 1 := by dsimp [s]; rw [hn0, Real.sqrt_one, div_one]
  have hmin : IsLocalMin (fun t : ℝ ↦ s t ^ 2 * g t - (a / 2) * s t ^ 4 * I4 t +
      (b / 6) * s t ^ 6 * I6 t) 0 := by
    have hcont_n : Continuous n := by dsimp [n]; fun_prop
    have hn_pos_0 : 0 < n 0 := by rw [hn0]; positivity
    refine (hcont_n.continuousAt.eventually (isOpen_Ioi.mem_nhds hn_pos_0)).mono fun t ht ↦ ?_
    dsimp only
    rw [hs0, one_pow, one_pow, one_pow, hg0, hI4_0, hI6_0, one_mul, mul_one, mul_one]
    exact hle t ht
  have hdn : HasDerivAt n (2 * V₁) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const V₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const V₂)
    exact h1.congr_deriv (by ring)
  have hdg : HasDerivAt g (2 * G₁) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) G₀).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const G₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const G₂)
    exact h1.congr_deriv (by ring)
  have hds : HasDerivAt s (-V₁) 0 := by
    have hsqrt : HasDerivAt (fun t ↦ √(n t)) V₁ 0 := by
      refine (hdn.sqrt (by rw [hn0]; norm_num)).congr_deriv ?_
      rw [hn0, Real.sqrt_one]; ring
    have hdiv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hsqrt
      (by rw [hn0, Real.sqrt_one]; norm_num)
    refine hdiv.congr_deriv ?_
    rw [hn0, Real.sqrt_one]; ring
  have hds2 : HasDerivAt (fun t ↦ s t ^ 2) (2 * (-V₁)) 0 := by
    refine ((hds.pow 2)).congr_deriv ?_; rw [hs0]; ring
  have hds4 : HasDerivAt (fun t ↦ s t ^ 4) (4 * (-V₁)) 0 := by
    refine ((hds.pow 4)).congr_deriv ?_; rw [hs0]; ring
  have hds6 : HasDerivAt (fun t ↦ s t ^ 6) (6 * (-V₁)) 0 := by
    refine ((hds.pow 6)).congr_deriv ?_; rw [hs0]; ring
  have hdF : HasDerivAt (fun t : ℝ ↦ s t ^ 2 * g t - (a / 2) * s t ^ 4 * I4 t +
      (b / 6) * s t ^ 6 * I6 t)
      (2 * (G₁ + (a * I₄₀ - G₀ - (b / 2) * I₆₀) * V₁ - (a * I₄₁ - (b / 2) * I₆₁))) 0 := by
    have ht1 := hds2.mul hdg
    have ht2 := (hds4.const_mul (a / 2)).mul hdI4
    have ht3 := (hds6.const_mul (b / 6)).mul hdI6
    refine ((ht1.sub ht2).add ht3).congr_deriv ?_
    rw [hs0, one_pow, one_pow, one_pow, hg0, hI4_0, hI6_0]
    ring
  have h0 := hmin.hasDerivAt_eq_zero hdF
  linarith

private lemma pos_freq_alg {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {b G₀ I₆₀ : ℝ}
    (hb : 0 ≤ b) (hG₀ : 0 < G₀) (hI₆ : 0 ≤ I₆₀) :
    0 < ((4 : ℝ) / d - 1) * G₀ + (b / 6) * I₆₀ := by
  have hcoeff : 0 < (4 : ℝ) / d - 1 := by
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> norm_num
  have h1 : 0 < ((4 : ℝ) / d - 1) * G₀ := mul_pos hcoeff hG₀
  have h2 : 0 ≤ (b / 6) * I₆₀ := mul_nonneg (by positivity) hI₆
  linarith

private lemma dilate_deriv_alg {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b G₀ I₄₀ I₆₀ : ℝ}
    (h0 : 2 * G₀ - (d : ℝ) * (a / 2) * I₄₀ + (2 * (d : ℝ)) * (b / 6) * I₆₀ = 0) :
    ((4 : ℝ) / d - 1) * G₀ + (b / 6) * I₆₀ = a * I₄₀ - G₀ - (b / 2) * I₆₀ := by
  rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
  · norm_num at h0 ⊢; linarith
  · norm_num at h0 ⊢; linarith

private lemma pohozaev_freq_eq_of_isNLSMinimizer {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b : ℝ} (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hu : IsNLSMinimizer d a b u) :
    ((4 : ℝ) / d - 1) * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 +
        (b / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) =
      a * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) -
        ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
        (b / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) := by
  let φ : ℝ → ℝ := fun t ↦
    t ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
      t ^ d * (a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
      t ^ (2 * d) * (b / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6)
  have hmin_φ : IsLocalMin φ 1 := by
    refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun t ht ↦ ?_
    have ht_mem : W1p0.fiberDilateUniv t ht u ∈ massSphere ⊤Ω[d] 1 :=
      (fiberDilateUniv_mem_massSphere_iff t ht).mpr hu.mem_massSphere
    have hle := hu.energy_eq.le.trans (nlsInfEnergy_le_of_mem_massSphere hbdd ht_mem)
    rw [nlsEnergy_def, nlsEnergy_fiberDilateUniv a b ht u] at hle
    simpa only [φ, one_pow, one_mul] using hle
  have hderiv_φ : HasDerivAt φ
      (2 * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
        (d : ℝ) * (a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
        (2 * (d : ℝ)) * (b / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6)) 1 := by
    have hd1_t := (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2)
    have hd2_t := ((hasDerivAt_pow d (1 : ℝ)).mul_const (a / 2)).mul_const
      (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4)
    have hd3_t := ((hasDerivAt_pow (2 * d) (1 : ℝ)).mul_const (b / 6)).mul_const
      (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6)
    refine ((hd1_t.sub hd2_t).add hd3_t).congr_deriv ?_
    simp only [one_pow, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  exact dilate_deriv_alg hd1 hd2 (hmin_φ.hasDerivAt_eq_zero hderiv_φ)

private lemma value_pow_deriv_at {d k : ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (u v : H₀¹(⊤Ω[d]))
    (hu_int : Integrable (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k) volume)
    (hv_int : Integrable (fun x : ℝ^[d] ↦ W1p.value (v : H¹(⊤Ω[d])) x ^ k) volume) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (u : H¹(⊤Ω[d])) x ^ (k - 1) * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
    HasDerivAt (fun t : ℝ ↦
        ∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ k)
      ((k : ℝ) * ∫ x : ℝ^[d],
        W1p.value (u : H¹(⊤Ω[d])) x ^ (k - 1) * W1p.value (v : H¹(⊤Ω[d])) x) 0 := by
  have hfm : AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) volume :=
    (Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[d])))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  have hgm : AEStronglyMeasurable (W1p.value (v : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) volume :=
    (Lp.aestronglyMeasurable (W1p.value (v : H¹(⊤Ω[d])))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  exact hasDerivAt_integral_pow_linear (f := (W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ))
    (g := (W1p.value (v : H¹(⊤Ω[d])) : ℝ^[d] → ℝ)) hk hk_even hfm hgm hu_int hv_int

private lemma value_pow_four_deriv_at {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (u v : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
    HasDerivAt (fun t : ℝ ↦
        ∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ 4)
      (4 * ∫ x : ℝ^[d],
        W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) 0 := by
  have h := value_pow_deriv_at (by decide : 2 ≤ 4) (by decide : Even 4) u v
    (integrable_pow_four_value hd1 hd2 u) (integrable_pow_four_value hd1 hd2 v)
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using h

private lemma value_pow_six_deriv_at {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (u v : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
    HasDerivAt (fun t : ℝ ↦
        ∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x + t * W1p.value (v : H¹(⊤Ω[d])) x) ^ 6)
      (6 * ∫ x : ℝ^[d],
        W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) 0 := by
  have h := value_pow_deriv_at (by decide : 2 ≤ 6) (by decide : Even 6) u v
    (integrable_pow_six_value hd1 hd2 u) (integrable_pow_six_value hd1 hd2 v)
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using h

private lemma weak_eq_at_of_isNLSMinimizer {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℝ}
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hu : IsNLSMinimizer d a b u) (v : H₀¹(⊤Ω[d])) :
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
    Integrable (fun x : ℝ^[d] ↦
      W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) volume ∧
    ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
        (a * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) -
          ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
          (b / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6)) *
          ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
      a * (∫ x : ℝ^[d],
        W1p.value (u : H¹(⊤Ω[d])) x ^ 3 * W1p.value (v : H¹(⊤Ω[d])) x) -
      (b / 2) * (∫ x : ℝ^[d],
        W1p.value (u : H¹(⊤Ω[d])) x ^ 5 * W1p.value (v : H¹(⊤Ω[d])) x) := by
  have h4 := value_pow_four_deriv_at hd1 hd2 u v
  have h6 := value_pow_six_deriv_at hd1 hd2 u v
  refine ⟨h4.1, h6.1, ?_⟩
  have hI4_0 : (∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x +
      (0 : ℝ) * W1p.value (v : H¹(⊤Ω[d])) x) ^ 4) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 := by
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; ring
  have hI6_0 : (∫ x : ℝ^[d], (W1p.value (u : H¹(⊤Ω[d])) x +
      (0 : ℝ) * W1p.value (v : H¹(⊤Ω[d])) x) ^ 6) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 := by
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; ring
  exact lagrange_cubic_quintic_scalar hI4_0 hI6_0 h4.2 h6.2
    (fun _ ht ↦ nlsEnergy_le_variation_at hbdd hu.mem_massSphere hu.energy_eq v ht)

/-- **Euler--Lagrange equation with strictly positive frequency** for every NLS minimizer in
dimensions $d \in \{1, 2\}$ with $b \ge 0$ (assuming lower-boundedness of `nlsEnergy` on the unit
mass sphere, as guaranteed by `bddBelow_nlsEnergy_massSphere`). -/
theorem exists_pos_freq_isWeakCubicQuinticSol_of_isNLSMinimizer {d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2) {a b : ℝ} (hb : 0 ≤ b)
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hu : IsNLSMinimizer d a b u) :
    let lam : ℝ :=
      ((4 : ℝ) / d - 1) * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 +
        (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6
    0 < lam ∧ IsWeakCubicQuinticSol d a b lam u := by
  have hG₀_pos : 0 < ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 :=
    sq_pos_of_pos (norm_gradient_pos_of_mem_massSphere hd1 hu.mem_massSphere)
  have hI₆_nn : 0 ≤ ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 :=
    integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _
  have hlam_pos := pos_freq_alg hd1 hd2 hb hG₀_pos hI₆_nn
  have hlam_eq := pohozaev_freq_eq_of_isNLSMinimizer hd1 hd2 hbdd hu
  refine ⟨hlam_pos, isWeakCubicQuinticSol_iff.mpr fun v ↦ ?_⟩
  have hv_all := weak_eq_at_of_isNLSMinimizer hd1 hd2 hbdd hu v
  refine ⟨hv_all.1, hv_all.2.1, ?_⟩
  exact (congrArg (fun l ↦ ⟪W1p.gradient (u : H¹(⊤Ω[d])), W1p.gradient (v : H¹(⊤Ω[d]))⟫_ℝ +
    l * ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ) hlam_eq).trans hv_all.2.2

private lemma integral_pow_even_absW1p0_eq {d k : ℕ} (hk : Even k) (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value (absW1p0 u : H¹(⊤Ω[d])) x ^ k) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul m]
  refine integral_congr_ae ((value_absW1p0_ae u).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, pow_mul, sq_abs, ← pow_mul]

private lemma absW1p0_freq_alg {a b lam lam' gu ga i4 i6 i4a i6a : ℝ}
    (he : ga - (a / 2) * i4a + (b / 6) * i6a = gu - (a / 2) * i4 + (b / 6) * i6)
    (h4 : i4a = i4) (h6 : i6a = i6)
    (hl1 : lam = a * i4 - gu - (b / 2) * i6)
    (hl2 : lam' = a * i4a - ga - (b / 2) * i6a) : lam' = lam := by
  rw [h4, h6] at he hl2
  linarith

/-- Passing to `absW1p0 u` for an NLS minimizer preserves the gradient $L^2$ norm and solves the
cubic--quintic Euler--Lagrange equation with the exact same frequency $\lambda$. -/
theorem IsWeakCubicQuinticSol.absW1p0_same_freq {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b lam : ℝ} (hb : 0 ≤ b)
    (hbdd : BddBelow (nlsEnergy d a b '' massSphere ⊤Ω[d] 1))
    {u : H₀¹(⊤Ω[d])} (hmin : IsNLSMinimizer d a b u)
    (hsol : IsWeakCubicQuinticSol d a b lam u) :
    IsWeakCubicQuinticSol d a b lam (absW1p0 u) := by
  have habs_min : IsNLSMinimizer d a b (absW1p0 u) := hmin.absW1p0 hbdd
  have h4 := integral_pow_even_absW1p0_eq (by decide : Even 4) u
  have h6 := integral_pow_even_absW1p0_eq (by decide : Even 6) u
  have he_eq : nlsEnergy d a b (absW1p0 u) = nlsEnergy d a b u :=
    habs_min.energy_eq.trans hmin.energy_eq.symm
  rw [nlsEnergy_def, nlsEnergy_def] at he_eq
  have hl1 := hsol.freq_eq_of_mem_massSphere hmin.mem_massSphere
  obtain ⟨_, hsol_abs⟩ :=
    exists_pos_freq_isWeakCubicQuinticSol_of_isNLSMinimizer hd1 hd2 hb hbdd habs_min
  have hl2 := hsol_abs.freq_eq_of_mem_massSphere habs_min.mem_massSphere
  have hlam_eq :
      ((4 : ℝ) / d - 1) * ‖W1p.gradient (absW1p0 u : H¹(⊤Ω[d]))‖ ^ 2 +
        (b / 6) * (∫ x : ℝ^[d], W1p.value (absW1p0 u : H¹(⊤Ω[d])) x ^ 6) = lam :=
    absW1p0_freq_alg he_eq h4 h6 hl1 hl2
  rwa [hlam_eq] at hsol_abs

end EulerLagrange

section ClassicalRegularity

private lemma tail_integral_tendsto_zero {d : ℕ} {h : ℝ^[d] → ℝ} (hh : Integrable h volume) :
    Tendsto (fun n : ℕ ↦ ∫ x in (ball (0 : ℝ^[d]) (n : ℝ))ᶜ, h x) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ ∫ x in (ball (0 : ℝ^[d]) (n : ℝ))ᶜ, h x) =
      fun n : ℕ ↦ ∫ x : ℝ^[d], (ball (0 : ℝ^[d]) (n : ℝ))ᶜ.indicator h x :=
    funext fun n ↦ (integral_indicator isOpen_ball.isClosed_compl.measurableSet).symm
  rw [heq]
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun (n : ℕ) (x : ℝ^[d]) ↦ (ball (0 : ℝ^[d]) (n : ℝ))ᶜ.indicator h x)
    (f := fun _ : ℝ^[d] ↦ (0 : ℝ))
    (fun x ↦ ‖h x‖)
    (fun n ↦ hh.aestronglyMeasurable.indicator isOpen_ball.isClosed_compl.measurableSet)
    hh.norm
    (fun n ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (ball (0 : ℝ^[d]) (n : ℝ))ᶜ
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx])
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨Nat.floor ‖x‖ + 1, fun n hn ↦ by
        have hmem : x ∈ ball (0 : ℝ^[d]) (n : ℝ) := by
          rw [mem_ball_zero_iff]
          have h1 : ‖x‖ < (Nat.floor ‖x‖ + 1 : ℝ) := Nat.lt_floor_add_one ‖x‖
          have h2 : (Nat.floor ‖x‖ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) h).symm⟩))
  simpa only [integral_zero] using hlim

private lemma le_of_ae_le_ball {d : ℕ} {g : ℝ^[d] → ℝ} (hg : Continuous g) {x₀ : ℝ^[d]} {R B : ℝ}
    (hR : 0 < R) (hae : ∀ᵐ x ∂volume.restrict (ball x₀ R), |g x| ≤ B) :
    |g x₀| ≤ B := by
  by_contra hlt; push Not at hlt
  have hopen : IsOpen {x : ℝ^[d] | x ∈ ball x₀ R ∧ B < |g x|} :=
    isOpen_ball.inter (isOpen_lt continuous_const hg.abs)
  have hne : {x : ℝ^[d] | x ∈ ball x₀ R ∧ B < |g x|}.Nonempty := ⟨x₀, mem_ball_self hR, hlt⟩
  have hpos : 0 < volume {x : ℝ^[d] | x ∈ ball x₀ R ∧ B < |g x|} := hopen.measure_pos volume hne
  have hsub : {x : ℝ^[d] | x ∈ ball x₀ R ∧ B < |g x|} ⊆
      {x : ℝ^[d] | B < |g x|} ∩ ball x₀ R := fun x hx ↦ ⟨hx.2, hx.1⟩
  have hle : volume {x : ℝ^[d] | x ∈ ball x₀ R ∧ B < |g x|} ≤ 0 := by
    calc volume {x : ℝ^[d] | x ∈ ball x₀ R ∧ B < |g x|}
        ≤ volume ({x : ℝ^[d] | B < |g x|} ∩ ball x₀ R) := measure_mono hsub
      _ = 0 := by
          rw [← Measure.restrict_apply (isOpen_lt continuous_const hg.abs).measurableSet]
          have h0 : (volume.restrict (ball x₀ R)) {x : ℝ^[d] | ¬ |g x| ≤ B} = 0 := ae_iff.mp hae
          simpa only [not_le] using h0
  exact hpos.not_ge hle

private lemma bdd_of_continuous_tendsto_cocompact {d : ℕ} {g : ℝ^[d] → ℝ}
    (hg_cont : Continuous g) (hg_lim : Tendsto g (cocompact ℝ^[d]) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ^[d], |g x| ≤ M := by
  have hev := (cobounded_eq_cocompact (α := ℝ^[d]) ▸ hg_lim).eventually
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨R1, -, hR1⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  obtain ⟨xK, _, hxK⟩ := (isCompact_closedBall (0 : ℝ^[d]) (max R1 1)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) hg_cont.abs.continuousOn
  refine ⟨max |g xK| 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ max R1 1
  · exact (hxK (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · push Not at hx
    have h1 : |g x| < 1 := by
      have := hR1 (show R1 ≤ ‖x‖ from le_of_lt (lt_of_le_of_lt (le_max_left R1 1) hx))
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using this
    exact h1.le.trans (le_max_right _ _)

private lemma tendsto_zero_of_local_L2_L2_bound {m : ℕ} {g uval fu : ℝ^[m] → ℝ}
    {D c1 c2 : ℝ} (hDpos : 0 < D) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hu2_int : Integrable (fun x : ℝ^[m] ↦ uval x ^ 2) volume)
    (hfu2_int : Integrable (fun x : ℝ^[m] ↦ fu x ^ 2) volume)
    (hfu_2 : MemLp fu 2 volume)
    (hpt_bd : ∀ x₀ : ℝ^[m], |g x₀| ≤ D * (c1 * √(∫ y in ball x₀ 2, uval y ^ 2) +
      c2 * (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal)) :
    Tendsto g (cocompact ℝ^[m]) (𝓝 0) := by
  rw [← cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  rw [hasBasis_cobounded_norm.eventually_iff]
  have hlim1 : Tendsto (fun k : ℕ ↦
      √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun k : ℕ ↦
      ∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tail_integral_tendsto_zero hu2_int)
  have hlim2 : Tendsto (fun k : ℕ ↦
      √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, fu x ^ 2)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun k : ℕ ↦
      ∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, fu x ^ 2) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tail_integral_tendsto_zero hfu2_int)
  have hlim_tot : Tendsto (fun k : ℕ ↦
      D * (c1 * √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2) +
        c2 * √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, fu x ^ 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hlim1.const_mul c1).add (hlim2.const_mul c2)).const_mul D
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim_tot ε hε)
  have hk_lt : D * (c1 * √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval x ^ 2) +
      c2 * √(∫ x in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, fu x ^ 2)) < ε := by
    have h := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  refine ⟨(k : ℝ) + 2, trivial, fun x₀ hx₀ ↦ ?_⟩
  have hx₀' : (k : ℝ) + 2 ≤ ‖x₀‖ := hx₀
  rw [Real.dist_eq, sub_zero]
  have hsub_ball : ball x₀ 2 ⊆ (ball (0 : ℝ^[m]) (k : ℝ))ᶜ := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    rw [mem_ball, dist_eq_norm] at hy
    have htri : ‖x₀‖ - ‖y‖ ≤ ‖y - x₀‖ := by
      have := norm_sub_norm_le x₀ y; rwa [norm_sub_rev] at this
    linarith
  have hI1 : √(∫ y in ball x₀ 2, uval y ^ 2) ≤
      √(∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval y ^ 2) :=
    Real.sqrt_le_sqrt (setIntegral_mono_set hu2_int.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_ball))
  have hI2 : (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal ≤
      √(∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, fu y ^ 2) := by
    have hfu_compl : MemLp fu 2 (volume.restrict (ball (0 : ℝ^[m]) (k : ℝ))ᶜ) :=
      hfu_2.restrict _
    have hmono := eLpNorm_mono_measure (f := fu) (p := (2 : ℝ≥0∞))
      (Measure.restrict_mono hsub_ball (le_refl volume))
    have hto : (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal ≤
        (eLpNorm fu 2 (volume.restrict (ball (0 : ℝ^[m]) (k : ℝ))ᶜ)).toReal :=
      ENNReal.toReal_mono hfu_compl.eLpNorm_lt_top.ne hmono
    refine hto.trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hfu_compl.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      Real.sqrt_eq_rpow]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hfu2_int.integrableOn.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun y ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two, sq_abs]
  calc |g x₀| ≤ D * (c1 * √(∫ y in ball x₀ 2, uval y ^ 2) +
        c2 * (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal) := hpt_bd x₀
    _ ≤ D * (c1 * √(∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, uval y ^ 2) +
        c2 * √(∫ y in (ball (0 : ℝ^[m]) (k : ℝ))ᶜ, fu y ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hI1 hc1)
        (mul_le_mul_of_nonneg_left hI2 hc2)) hDpos.le
    _ < ε := hk_lt

private lemma memLp_two_pow_of_ge_two {d k : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hk : 1 ≤ k)
    (u : H₀¹(⊤Ω[d])) :
    MemLp (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k) 2 volume := by
  have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hm := memLp_value_of_ge_two hd1 hd2 h2k u
  have hmeas : AEStronglyMeasurable (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k) volume :=
    (hm.aestronglyMeasurable.pow k)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    ENNReal.toReal_ofNat]
  have hfin := hm.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)] at hfin
  have hlint_lt : (∫⁻ x : ℝ^[d], ‖W1p.value (u : H¹(⊤Ω[d])) x‖ₑ ^ (2 * (k : ℝ))) < ∞ := by
    by_contra htop; push Not at htop
    change (∫⁻ x : ℝ^[d], ‖W1p.value (u : H¹(⊤Ω[d])) x‖ₑ ^ (2 * (k : ℝ))) ^
      (1 / (2 * (k : ℝ))) < ∞ at hfin
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
    exact lt_irrefl ∞ hfin
  have hcongr : (∫⁻ x : ℝ^[d], ‖W1p.value (u : H¹(⊤Ω[d])) x ^ k‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x : ℝ^[d], ‖W1p.value (u : H¹(⊤Ω[d])) x‖ₑ ^ (2 * (k : ℝ)) :=
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (abs_nonneg _) _) zero_le_two,
        ← Real.rpow_natCast (|W1p.value (u : H¹(⊤Ω[d])) x|) k,
        ← Real.rpow_mul (abs_nonneg _), mul_comm (k : ℝ) 2,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  rw [hcongr]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_lt.ne

private lemma lip_cubic_quintic_poly (a b lam M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : ℝ, |y| ≤ M → |z| ≤ M →
      |(a * y ^ 3 - (b / 2) * y ^ 5 - lam * y) -
        (a * z ^ 3 - (b / 2) * z ^ 5 - lam * z)| ≤ L * |y - z| := by
  let L : ℝ := |a| * (3 * M ^ 2) + (|b| / 2) * (5 * M ^ 4) + |lam|
  refine ⟨L, by positivity, fun y z hy hz ↦ ?_⟩
  have h3 : |y ^ 2 + y * z + z ^ 2| ≤ 3 * M ^ 2 := by
    have h1 : |y ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have h2 : |y * z| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hy hz (abs_nonneg _) hM
    have h3 : |z ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    calc |y ^ 2 + y * z + z ^ 2|
        ≤ |y ^ 2 + y * z| + |z ^ 2| := abs_add_le _ _
      _ ≤ |y ^ 2| + |y * z| + |z ^ 2| := by linarith [abs_add_le (y ^ 2) (y * z)]
      _ ≤ 3 * M ^ 2 := by linarith
  have h5 : |y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4| ≤ 5 * M ^ 4 := by
    have hp : ∀ i j : ℕ, i + j = 4 → |y ^ i * z ^ j| ≤ M ^ 4 := fun i j hij ↦ by
      rw [abs_mul, abs_pow, abs_pow, ← hij, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy i)
        (pow_le_pow_left₀ (abs_nonneg _) hz j) (by positivity) (by positivity)
    have h40 := hp 4 0 rfl
    have h31 := hp 3 1 rfl
    have h22 := hp 2 2 rfl
    have h13 := hp 1 3 rfl
    have h04 := hp 0 4 rfl
    simp only [pow_zero, mul_one, one_mul, pow_one] at h40 h31 h22 h13 h04
    calc |y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4|
        ≤ |y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3| + |z ^ 4| := abs_add_le _ _
      _ ≤ |y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2| + |y * z ^ 3| + |z ^ 4| := by
          linarith [abs_add_le (y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2) (y * z ^ 3)]
      _ ≤ |y ^ 4 + y ^ 3 * z| + |y ^ 2 * z ^ 2| + |y * z ^ 3| + |z ^ 4| := by
          linarith [abs_add_le (y ^ 4 + y ^ 3 * z) (y ^ 2 * z ^ 2)]
      _ ≤ |y ^ 4| + |y ^ 3 * z| + |y ^ 2 * z ^ 2| + |y * z ^ 3| + |z ^ 4| := by
          linarith [abs_add_le (y ^ 4) (y ^ 3 * z)]
      _ ≤ 5 * M ^ 4 := by linarith
  have hfac : (a * y ^ 3 - (b / 2) * y ^ 5 - lam * y) -
      (a * z ^ 3 - (b / 2) * z ^ 5 - lam * z) =
      (y - z) * (a * (y ^ 2 + y * z + z ^ 2) -
        (b / 2) * (y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4) - lam) := by ring
  rw [hfac, abs_mul]
  have hbd : |a * (y ^ 2 + y * z + z ^ 2) -
      (b / 2) * (y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4) - lam| ≤ L := by
    calc |a * (y ^ 2 + y * z + z ^ 2) -
          (b / 2) * (y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4) - lam|
        ≤ |a * (y ^ 2 + y * z + z ^ 2) -
            (b / 2) * (y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4)| + |lam| :=
          abs_sub _ _
      _ ≤ |a * (y ^ 2 + y * z + z ^ 2)| +
            |(b / 2) * (y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4)| + |lam| := by
          linarith [abs_sub (a * (y ^ 2 + y * z + z ^ 2))
            ((b / 2) * (y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4))]
      _ = |a| * |y ^ 2 + y * z + z ^ 2| +
            (|b| / 2) * |y ^ 4 + y ^ 3 * z + y ^ 2 * z ^ 2 + y * z ^ 3 + z ^ 4| + |lam| := by
          rw [abs_mul, abs_mul, abs_div, abs_two]
      _ ≤ |a| * (3 * M ^ 2) + (|b| / 2) * (5 * M ^ 4) + |lam| := by gcongr
  rw [mul_comm L |y - z|]
  exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)

private lemma setIntegral_top_eq_univ {d : ℕ} (f : ℝ^[d] → ℝ) :
    (∫ x in (⊤Ω[d] : Set ℝ^[d]), f x) = ∫ x : ℝ^[d], f x := by
  simp only [Opens.coe_top, setIntegral_univ]

private lemma integral_sub_sub_const_mul {d : ℕ} {a b lam : ℝ} {f3 f5 f1 : ℝ^[d] → ℝ}
    (h3 : Integrable f3 volume) (h5 : Integrable f5 volume) (h1 : Integrable f1 volume) :
    (∫ x : ℝ^[d], a * f3 x - (b / 2) * f5 x - lam * f1 x) =
      a * (∫ x : ℝ^[d], f3 x) - (b / 2) * (∫ x : ℝ^[d], f5 x) - lam * (∫ x : ℝ^[d], f1 x) := by
  have ha := h3.const_mul a
  have hb := h5.const_mul (b / 2)
  have hl := h1.const_mul lam
  have hs1 : (∫ x : ℝ^[d], (a * f3 x - (b / 2) * f5 x) - lam * f1 x) =
      (∫ x : ℝ^[d], a * f3 x - (b / 2) * f5 x) - ∫ x : ℝ^[d], lam * f1 x :=
    integral_sub (ha.sub hb) hl
  have hs2 : (∫ x : ℝ^[d], a * f3 x - (b / 2) * f5 x) =
      (∫ x : ℝ^[d], a * f3 x) - ∫ x : ℝ^[d], (b / 2) * f5 x :=
    integral_sub ha hb
  rw [hs1, hs2, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma inner_value_top_eq {d : ℕ} (u v : H₀¹(⊤Ω[d])) :
    ⟪W1p.value (u : H¹(⊤Ω[d])), W1p.value (v : H¹(⊤Ω[d]))⟫_ℝ =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x * W1p.value (v : H¹(⊤Ω[d])) x := by
  refine (L2.inner_def (W1p.value (u : H¹(⊤Ω[d]))) (W1p.value (v : H¹(⊤Ω[d])))).trans ?_
  rw [setIntegral_top_eq_univ]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma weak_fu_top_rhs {n : ℕ} {a b lam : ℝ} (u v : H₀¹(⊤Ω[n + 1]))
    (h3_int : Integrable (fun x : ℝ^[n + 1] ↦
      W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 * W1p.value (v : H¹(⊤Ω[n + 1])) x) volume)
    (h5_int : Integrable (fun x : ℝ^[n + 1] ↦
      W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 * W1p.value (v : H¹(⊤Ω[n + 1])) x) volume) :
    (∫ x in ⊤Ω[n + 1],
      (a * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 -
        (b / 2) * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 -
        lam * W1p.value (u : H¹(⊤Ω[n + 1])) x) * W1p.value (v : H¹(⊤Ω[n + 1])) x) =
      a * (∫ x : ℝ^[n + 1],
        W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 * W1p.value (v : H¹(⊤Ω[n + 1])) x) -
      (b / 2) * (∫ x : ℝ^[n + 1],
        W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 * W1p.value (v : H¹(⊤Ω[n + 1])) x) -
      lam * (∫ x : ℝ^[n + 1],
        W1p.value (u : H¹(⊤Ω[n + 1])) x * W1p.value (v : H¹(⊤Ω[n + 1])) x) := by
  have hu_int : Integrable (fun x : ℝ^[n + 1] ↦
      W1p.value (u : H¹(⊤Ω[n + 1])) x * W1p.value (v : H¹(⊤Ω[n + 1])) x) volume :=
    ((Lp.memLp (W1p.value (u : H¹(⊤Ω[n + 1])))).integrable_mul
      (Lp.memLp (W1p.value (v : H¹(⊤Ω[n + 1]))))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  have hcongr : (∫ x : ℝ^[n + 1],
      (a * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 -
        (b / 2) * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 -
        lam * W1p.value (u : H¹(⊤Ω[n + 1])) x) * W1p.value (v : H¹(⊤Ω[n + 1])) x) =
      ∫ x : ℝ^[n + 1],
        a * (W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 * W1p.value (v : H¹(⊤Ω[n + 1])) x) -
          (b / 2) * (W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 * W1p.value (v : H¹(⊤Ω[n + 1])) x) -
          lam * (W1p.value (u : H¹(⊤Ω[n + 1])) x * W1p.value (v : H¹(⊤Ω[n + 1])) x) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact (setIntegral_top_eq_univ _).trans
    (hcongr.trans (integral_sub_sub_const_mul h3_int h5_int hu_int))

private lemma weak_fu_top {n : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[n + 1])}
    (hu : IsWeakCubicQuinticSol (n + 1) a b lam u) (v : H₀¹(⊤Ω[n + 1])) :
    energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
      ∫ x in ⊤Ω[n + 1],
        (a * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 -
          (b / 2) * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 -
          lam * W1p.value (u : H¹(⊤Ω[n + 1])) x) *
          W1p.value (v : H¹(⊤Ω[n + 1])) x := by
  have hv_all := (isWeakCubicQuinticSol_iff.mp hu) v
  have hlam : lam * ⟪W1p.value (u : H¹(⊤Ω[n + 1])), W1p.value (v : H¹(⊤Ω[n + 1]))⟫_ℝ =
      lam * (∫ x : ℝ^[n + 1],
        W1p.value (u : H¹(⊤Ω[n + 1])) x * W1p.value (v : H¹(⊤Ω[n + 1])) x) :=
    congrArg (lam * ·) (inner_value_top_eq u v)
  have he : energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
      ⟪W1p.gradient (u : H¹(⊤Ω[n + 1])), W1p.gradient (v : H¹(⊤Ω[n + 1]))⟫_ℝ :=
    energyFormH1_one_zero_zero_eq_inner (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1]))
  have hsplit := weak_fu_top_rhs (a := a) (b := b) (lam := lam) u v hv_all.1 hv_all.2.1
  exact he.trans ((eq_sub_of_add_eq hv_all.2.2).trans
    ((congrArg (_ - ·) hlam).trans hsplit.symm))

private lemma degiorgi_cubicQuintic_holder_and_decay {n : ℕ} (hn2 : n + 1 ≤ 2) {a b lam : ℝ}
    {u : H₀¹(⊤Ω[n + 1])} (hu : IsWeakCubicQuinticSol (n + 1) a b lam u) :
    let uH : H¹(⊤Ω[n + 1]) := u
    let g : ℝ^[n + 1] → ℝ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value uH)
    let fu : ℝ^[n + 1] → ℝ := fun x ↦
      a * W1p.value uH x ^ 3 - (b / 2) * W1p.value uH x ^ 5 - lam * W1p.value uH x
    ∃ (Cα α : ℝ≥0), 0 < α ∧ α ≤ 1 ∧ HolderWith Cα α g ∧
      Tendsto g (cocompact ℝ^[n + 1]) (𝓝 0) ∧
      MemLp fu 2 (volume.restrict ⊤Ω[n + 1]) ∧
      (∀ v : H₀¹(⊤Ω[n + 1]),
        energyFormH1 (fun _ ↦ 1) 0 0 uH (v : H¹(⊤Ω[n + 1])) =
          ∫ x in ⊤Ω[n + 1], fu x * W1p.value (v : H¹(⊤Ω[n + 1])) x) := by
  let uH : H¹(⊤Ω[n + 1]) := u
  let g : ℝ^[n + 1] → ℝ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value uH)
  have hug : (W1p.value uH : ℝ^[n + 1] → ℝ) =ᵐ[volume] g :=
    (W1p.ae_eq_preciseRepresentative uH).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  let fu : ℝ^[n + 1] → ℝ := fun x ↦
    a * W1p.value uH x ^ 3 - (b / 2) * W1p.value uH x ^ 5 - lam * W1p.value uH x
  have hfu_2 : MemLp fu 2 volume := by
    have h1 : MemLp (fun x : ℝ^[n + 1] ↦ W1p.value uH x ^ 1) 2 volume :=
      memLp_two_pow_of_ge_two (Nat.succ_pos n) hn2 (by decide) u
    have h3 := memLp_two_pow_of_ge_two (Nat.succ_pos n) hn2 (by decide : 1 ≤ 3) u
    have h5 := memLp_two_pow_of_ge_two (Nat.succ_pos n) hn2 (by decide : 1 ≤ 5) u
    have h1' : MemLp (fun x : ℝ^[n + 1] ↦ W1p.value uH x) 2 volume := by
      simpa only [pow_one] using h1
    exact ((h3.const_mul a).sub (h5.const_mul (b / 2))).sub (h1'.const_mul lam)
  have hfu_2_top : MemLp fu 2 (volume.restrict ⊤Ω[n + 1]) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hfu_2
  have hfu2_int : Integrable (fun x : ℝ^[n + 1] ↦ fu x ^ 2) volume := hfu_2.integrable_sq
  have hweak_fu : ∀ v : H₀¹(⊤Ω[n + 1]),
      energyFormH1 (fun _ ↦ 1) 0 0 uH (v : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fu x * W1p.value (v : H¹(⊤Ω[n + 1])) x := fun v ↦
    weak_fu_top hu v
  have hr1 : (1 : ℝ≥0) < (2 : ℝ≥0) := by norm_num
  have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    simp only [Fintype.card_fin, NNReal.coe_ofNat]; exact_mod_cast (by omega : n + 1 < 4)
  have hdg_ex := exists_holderOnWith_preciseRepresentative_of_memLp (ι := Fin (n + 1))
    (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1) (r := (2 : ℝ≥0)) hr1 hrn
  let α : ℝ≥0 := hdg_ex.choose
  let Cdg : ℝ := hdg_ex.choose_spec.choose
  have hαpos : 0 < α := hdg_ex.choose_spec.choose_spec.1
  have hα1 : α ≤ 1 := hdg_ex.choose_spec.choose_spec.2.1
  have hHolderUniv := hdg_ex.choose_spec.choose_spec.2.2.2 (Omega := ⊤Ω[n + 1]) (K := Set.univ)
    (R := 1) (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hfu_2_top hweak_fu
    zero_lt_one (by simp)
  let Cα : ℝ≥0 := (Cdg * (1 : ℝ) ^ (-(α : ℝ)) *
    ((1 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
        √(∫ y in ⊤Ω[n + 1], W1p.value uH y ^ 2) +
      (1 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) *
        (eLpNorm fu (2 : ℝ≥0) (volume.restrict ⊤Ω[n + 1])).toReal / 1)).toNNReal
  have hg_holder : HolderWith Cα α g := fun x y ↦ hHolderUniv x (mem_univ x) y (mem_univ y)
  have hg_cont : Continuous g := hg_holder.continuous hαpos
  obtain ⟨D, hDpos, hD⟩ := exists_ae_abs_value_le_mul_add_of_memLp (ι := Fin (n + 1))
    (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1) (r := (2 : ℝ≥0)) hr1 hrn
  have hpt_bd : ∀ x₀ : ℝ^[n + 1], |g x₀| ≤
      D * ((2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
          √(∫ x in ball x₀ 2, W1p.value uH x ^ 2) +
        (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) *
          (eLpNorm fu 2 (volume.restrict (ball x₀ 2))).toReal) := fun x₀ ↦ by
    have hae := hD (Omega := ⊤Ω[n + 1]) (x₀ := x₀) (R := 2)
      (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
      (hfu_2_top.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl))
      hweak_fu zero_lt_two (subset_univ _)
    have hae_g : ∀ᵐ x ∂volume.restrict (ball x₀ (2 / 2)), |g x| ≤
        D * ((2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
            √(∫ y in ball x₀ 2, W1p.value uH y ^ 2) +
          (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) *
            (eLpNorm fu (2 : ℝ≥0) (volume.restrict (ball x₀ 2))).toReal / 1) := by
      filter_upwards [hae, ae_restrict_of_ae hug] with x hx hgx; rwa [← hgx]
    simpa only [div_one, ENNReal.coe_ofNat] using le_of_ae_le_ball hg_cont (by norm_num) hae_g
  have hg_lim : Tendsto g (cocompact ℝ^[n + 1]) (𝓝 0) :=
    tendsto_zero_of_local_L2_L2_bound
      (c1 := (2 : ℝ) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2))
      (c2 := (2 : ℝ) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)))
      hDpos (by positivity) (by positivity)
      ((Lp.memLp (W1p.value uH)).integrable_sq.mono_measure
        (by rw [Opens.coe_top, Measure.restrict_univ]))
      hfu2_int hfu_2 hpt_bd
  exact ⟨Cα, α, hαpos, hα1, hg_holder, hg_lim, hfu_2_top, hweak_fu⟩

private lemma schauder_cubicQuintic_of_holder {n : ℕ} {a b lam : ℝ} {u : H₀¹(⊤Ω[n + 1])}
    {Cα α : ℝ≥0} (hαpos : 0 < α) (hα1 : α ≤ 1)
    (hg_holder : HolderWith Cα α
      (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1])))))
    (hg_lim : Tendsto
      (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1]))))
      (cocompact ℝ^[n + 1]) (𝓝 0))
    (hfu_2_top : MemLp (fun x : ℝ^[n + 1] ↦
      a * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 - (b / 2) * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 -
        lam * W1p.value (u : H¹(⊤Ω[n + 1])) x) 2 (volume.restrict ⊤Ω[n + 1]))
    (hweak_fu : ∀ v : H₀¹(⊤Ω[n + 1]),
      energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], (a * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 -
          (b / 2) * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 -
          lam * W1p.value (u : H¹(⊤Ω[n + 1])) x) * W1p.value (v : H¹(⊤Ω[n + 1])) x) :
    let g := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1])))
    ContDiff ℝ 2 g ∧
    (∀ x : ℝ^[n + 1], -Δ g x + lam * g x = a * g x ^ 3 - (b / 2) * g x ^ 5) := by
  let g : ℝ^[n + 1] → ℝ :=
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1])))
  have hug : (W1p.value (u : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume] g :=
    (W1p.ae_eq_preciseRepresentative (u : H¹(⊤Ω[n + 1]))).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  let fg : ℝ^[n + 1] → ℝ := fun x ↦ a * g x ^ 3 - (b / 2) * g x ^ 5 - lam * g x
  have hfug : (fun x : ℝ^[n + 1] ↦
      a * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 3 -
        (b / 2) * W1p.value (u : H¹(⊤Ω[n + 1])) x ^ 5 -
        lam * W1p.value (u : H¹(⊤Ω[n + 1])) x) =ᵐ[volume] fg :=
    hug.mono fun x hx ↦ by dsimp only [fg]; rw [hx]
  have hfg_2 : MemLp fg 2 (volume.restrict ⊤Ω[n + 1]) :=
    hfu_2_top.ae_eq (hfug.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ])))
  have hweak_fg : ∀ v : H₀¹(⊤Ω[n + 1]),
      energyFormH1 (fun _ ↦ 1) 0 0 (u : H¹(⊤Ω[n + 1])) (v : H¹(⊤Ω[n + 1])) =
        ∫ x in ⊤Ω[n + 1], fg x * W1p.value (v : H¹(⊤Ω[n + 1])) x := fun v ↦ by
    rw [hweak_fu v]
    refine integral_congr_ae ((hfug.filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
  obtain ⟨M, hM0, hg_bdd⟩ := bdd_of_continuous_tendsto_cocompact (hg_holder.continuous hαpos) hg_lim
  obtain ⟨L, _, hLip⟩ := lip_cubic_quintic_poly a b lam M hM0
  let β : ℝ≥0 := α / 2
  have hβpos : 0 < β := half_pos hαpos
  have hβlt1 : β < 1 := (half_lt_self hαpos).trans_le hα1
  have hfg_loc : ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K β fg T := fun x _ ↦ by
    let K : ℝ≥0 := (L * (Cα : ℝ) * (2 : ℝ) ^ (β : ℝ)).toNNReal
    refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    have hdist_le2 : dist y z ≤ 2 := by
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ = dist y x + dist z x := by rw [dist_comm x z]
        _ ≤ 1 + 1 := add_le_add (le_of_lt hy) (le_of_lt hz)
        _ = 2 := by norm_num
    have hdg_yz : dist (g y) (g z) ≤ (Cα : ℝ) * dist y z ^ (α : ℝ) :=
      (hg_holder.holderOnWith Set.univ).dist_le (mem_univ y) (mem_univ z)
    have hα_eq : (α : ℝ) = (β : ℝ) + (β : ℝ) := by dsimp only [β]; push_cast; ring
    have hrpow_split : dist y z ^ (α : ℝ) ≤ (2 : ℝ) ^ (β : ℝ) * dist y z ^ (β : ℝ) := by
      by_cases h0 : dist y z = 0
      · rw [h0, Real.zero_rpow (NNReal.coe_pos.mpr hαpos).ne',
          Real.zero_rpow (NNReal.coe_pos.mpr hβpos).ne', mul_zero]
      · have hdpos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        rw [hα_eq, Real.rpow_add hdpos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow dist_nonneg hdist_le2 β.coe_nonneg) (by positivity)
    rw [Real.dist_eq] at hdg_yz ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    have hlip_yz : |fg y - fg z| ≤ L * |g y - g z| := by
      dsimp only [fg]; exact hLip (g y) (g z) (hg_bdd y) (hg_bdd z)
    calc |fg y - fg z| ≤ L * |g y - g z| := hlip_yz
      _ ≤ L * ((Cα : ℝ) * dist y z ^ (α : ℝ)) := by gcongr
      _ ≤ L * ((Cα : ℝ) * ((2 : ℝ) ^ (β : ℝ) * dist y z ^ (β : ℝ))) := by gcongr
      _ = L * (Cα : ℝ) * (2 : ℝ) ^ (β : ℝ) * dist y z ^ (β : ℝ) := by ring
  have hschauder := TauCeti.PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq hβpos hβlt1
    hfg_2 hweak_fg le_rfl hfg_loc
  have hg_cd : ContDiff ℝ 2 g := contDiffOn_univ.mp (by simpa using hschauder.1)
  have hg_pde : ∀ x : ℝ^[n + 1], -Δ g x + lam * g x = a * g x ^ 3 - (b / 2) * g x ^ 5 :=
    fun x ↦ by
      have h1 : -Δ g x = a * g x ^ 3 - (b / 2) * g x ^ 5 - lam * g x :=
        hschauder.2 x (mem_univ x)
      linarith
  exact ⟨hg_cd, hg_pde⟩

/-- **Classical $C^2(\mathbb{R}^d)$ regularity and decay at infinity** for every weak
cubic--quintic solution in dimensions $d \in \{1, 2\}$. -/
theorem exists_classicalC2_of_isWeakCubicQuinticSol {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b lam : ℝ} {u : H₀¹(⊤Ω[d])} (hu : IsWeakCubicQuinticSol d a b lam u) :
    let g : ℝ^[d] → ℝ :=
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[d])))
    ContDiff ℝ 2 g ∧
    ((W1p.value (u : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume] g) ∧
    (∀ x : ℝ^[d], -Δ g x + lam * g x = a * g x ^ 3 - (b / 2) * g x ^ 5) ∧
    Tendsto g (cocompact ℝ^[d]) (𝓝 0) := by
  cases d with
  | zero => exact absurd hd1 (by omega)
  | succ n =>
    have hug : (W1p.value (u : H¹(⊤Ω[n + 1])) : ℝ^[n + 1] → ℝ) =ᵐ[volume]
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : H¹(⊤Ω[n + 1]))) :=
      (W1p.ae_eq_preciseRepresentative (u : H¹(⊤Ω[n + 1]))).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    obtain ⟨Cα, α, hαpos, hα1, hg_holder, hg_lim, hfu_2_top, hweak_fu⟩ :=
      degiorgi_cubicQuintic_holder_and_decay hd2 hu
    obtain ⟨hg_cd, hg_pde⟩ :=
      schauder_cubicQuintic_of_holder hαpos hα1 hg_holder hg_lim hfu_2_top hweak_fu
    exact ⟨hg_cd, hug, hg_pde, hg_lim⟩

end ClassicalRegularity

end Papers.arxiv_2608_29876
