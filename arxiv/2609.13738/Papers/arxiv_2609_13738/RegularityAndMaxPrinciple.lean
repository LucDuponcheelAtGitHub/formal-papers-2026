/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.SemilinearRegularity
public import Papers.arxiv_2609_13738.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import PaperLib.Analysis.StokesOseenExterior.Basic
import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

/-!
# Interior `C³` Regularity on `Ω \ Ω_0` and Superlevel Maximum Principle (`arXiv:2609.13738` v1)

This module establishes:

1. `Papers.arxiv_2609_13738.contDiffOn_three_compl_gradZero`: any positive `C¹` weak solution `u`
   of `-Δu = u^p + M |∇u|^q` belongs to `C³(Ω \ Ω_0)` and solves the PDE pointwise on
   `Ω \ Ω_0 = {x ∈ Ω | ∇u(x) ≠ 0}`.
2. `Papers.arxiv_2609_13738.abs_laplacian_le_sqrt_mul_hilbertSchmidtNorm`: pointwise bound
   `|Δ φ x| ≤ √N ‖fderiv ℝ (∇ φ) x‖_HS`.
3. `Papers.arxiv_2609_13738.not_max_principle_without_boundary`: explicit counterexample on
   `ball 0 1 ⊂ ℝ²` showing Lemma `lem:maxi-pric` (TeX line 775) fails without boundary control.
4. `Papers.arxiv_2609_13738.max_principle_superlevel`: repaired superlevel maximum principle on
   closed balls `closedBall x₀ R'` assuming `z ≤ A` on `sphere x₀ R'` (with no `L^∞` assumption
   needed on the drift field `b`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section InteriorRegularity

/-- The open subset `Ω \ Ω_0 = {x ∈ Ω | ∇u(x) ≠ 0}` on which `|∇u|^q` is smooth. -/
@[expose]
def complGradZeroSet {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) | ∇ u x ≠ 0}

lemma isOpen_complGradZeroSet {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hu : ContDiffOn ℝ 1 u Ω) :
    IsOpen (complGradZeroSet u Ω) := by
  have hgrad_cont : ContinuousOn (∇ u) Ω :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  exact hgrad_cont.isOpen_inter_preimage Ω.isOpen isOpen_ne

/-- `Ω \ Ω_0` bundled as an `Opens` when `u ∈ C¹(Ω)`. -/
@[expose]
def openComplementGradZero {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hu : ContDiffOn ℝ 1 u Ω) :
    Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨complGradZeroSet u Ω, isOpen_complGradZeroSet hu⟩

lemma mem_openComplementGradZero_iff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hu : ContDiffOn ℝ 1 u Ω)
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ (openComplementGradZero u hu : Set (EuclideanSpace ℝ (Fin N))) ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ∧ ∇ u x ≠ 0 :=
  Iff.rfl

lemma openComplementGradZero_le {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hu : ContDiffOn ℝ 1 u Ω) :
    openComplementGradZero u hu ≤ Ω :=
  fun _ hx ↦ hx.1

/-- Every positive `C¹` weak solution of `-Δu = u^p + M |∇u|^q` is `C³` on `Ω \ Ω_0` and
satisfies the PDE pointwise on `Ω \ Ω_0`. -/
theorem contDiffOn_three_compl_gradZero {N : ℕ} {M p q : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWeakSolutionEq1 N M p q Ω u) :
    ContDiffOn ℝ 3 u (openComplementGradZero u hu.contDiffOn) ∧
      ∀ x ∈ (openComplementGradZero u hu.contDiffOn : Set (EuclideanSpace ℝ (Fin N))),
        -Δ u x = u x ^ p + M * ‖∇ u x‖ ^ q := by
  let E := EuclideanSpace ℝ (Fin N)
  let A := E × ℝ × E
  let Ω' : Opens E := openComplementGradZero u hu.contDiffOn
  let S : Set A := {t : A | 0 < t.2.1 ∧ t.2.2 ≠ 0}
  have hS : IsOpen S :=
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_ne.preimage (continuous_snd.comp continuous_snd))
  let G : A → ℝ := fun t ↦ t.2.1 ^ p + M * (‖t.2.2‖ ^ 2) ^ (q / 2)
  have hG : ContDiffOn ℝ 2 G S := by
    intro t ht
    have hr_cd : ContDiffAt ℝ ∞ (fun a : A ↦ a.2.1 ^ p) t :=
      (Real.contDiffAt_rpow_const_of_ne ht.1.ne').comp t
        (contDiff_fst.comp contDiff_snd).contDiffAt
    have hnorm_cd : ContDiffAt ℝ ∞ (fun a : A ↦ ‖a.2.2‖ ^ 2) t := by
      have heq : (fun a : A ↦ ‖a.2.2‖ ^ 2) = fun a ↦ ⟪a.2.2, a.2.2⟫_ℝ :=
        funext fun a ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      have hsnd : ContDiff ℝ ∞ (fun a : A ↦ a.2.2) := contDiff_snd.comp contDiff_snd
      exact (ContDiff.inner ℝ hsnd hsnd).contDiffAt
    have hnorm_ne : ‖t.2.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ht.2)
    have hq_cd : ContDiffAt ℝ ∞ (fun a : A ↦ (‖a.2.2‖ ^ 2) ^ (q / 2)) t := by
      change ContDiffAt ℝ ∞ ((fun r : ℝ ↦ r ^ (q / 2)) ∘ fun a : A ↦ ‖a.2.2‖ ^ 2) t
      exact (Real.contDiffAt_rpow_const_of_ne hnorm_ne).comp t hnorm_cd
    have hsum : ContDiffAt ℝ ∞ G t := hr_cd.add (contDiffAt_const.mul hq_cd)
    exact (hsum.of_le (by simp)).contDiffWithinAt
  have hu_c1' : ContDiffOn ℝ 1 u Ω' := hu.contDiffOn.mono (openComplementGradZero_le hu.contDiffOn)
  have hmap : ∀ x ∈ (Ω' : Set E), (x, u x, ∇ u x) ∈ S := fun x hx ↦ ⟨hu.pos x hx.1, hx.2⟩
  have hnorm_eq : ∀ y : E, (‖∇ u y‖ ^ 2) ^ (q / 2) = ‖∇ u y‖ ^ q := fun y ↦ by
    rw [← Real.rpow_natCast ‖∇ u y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  have hweak' : ∀ φ : 𝓓(Ω', ℝ),
      ∫ x, ⟪∇ u x, ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x, G (x, u x, ∇ u x) * (φ : E → ℝ) x := by
    intro φ
    let φ' : 𝓓(Ω, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport,
        φ.tsupport_subset.trans (openComplementGradZero_le hu.contDiffOn)⟩
    have hwe := hu.weak_eq φ'
    change ∫ x, ⟪∇ u x, ∇ (φ : E → ℝ) x⟫_ℝ =
        ∫ x, (u x ^ p + M * ‖∇ u x‖ ^ q) * (φ : E → ℝ) x at hwe
    rw [hwe]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [hnorm_eq x]
  have hboot := EllipticPDE.exists_contDiff_three_of_energy_laplacian_semilinear
    (by have := hu.dim_ge_two; omega : 0 < N) hS hG hu_c1' hmap hweak'
  refine ⟨hboot.1, fun x hx ↦ ?_⟩
  rw [hboot.2 x hx]
  dsimp only [G]
  rw [hnorm_eq x]

end InteriorRegularity

section LaplacianAndMaximumPrinciple

/-- For any `C²` scalar function `φ` at `x ∈ ℝ^N`, `|Δ φ x| ≤ √N ‖fderiv ℝ (∇ φ) x‖_HS`. -/
theorem abs_laplacian_le_sqrt_mul_hilbertSchmidtNorm {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ x) :
    |Δ φ x| ≤ √(N : ℝ) * (fderiv ℝ (∇ φ) x).hilbertSchmidtNorm := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  let T := fderiv ℝ (∇ φ) x
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlap : Δ φ x = ∑ i, ⟪T (b i), b i⟫_ℝ := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : fderiv ℝ (fun y ↦ fderiv ℝ φ y (b i)) x (b i) =
        fderiv ℝ (fderiv ℝ φ) x (b i) (b i) := by
      rw [fderiv_clm_apply hdiff (differentiableAt_const (b i))]
      simp
    rw [hconst, TauCeti.PDE.inner_fderiv_gradient_eq]
  have hsum_le : |Δ φ x| ≤ ∑ i, ‖T (b i)‖ := by
    rw [hlap]
    calc |∑ i, ⟪T (b i), b i⟫_ℝ|
        ≤ ∑ i, |⟪T (b i), b i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖T (b i)‖ * ‖b i‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
      _ = ∑ i, ‖T (b i)‖ := by
          simp [b.orthonormal.norm_eq_one]
  have hhs_sq : ∑ i, ‖T (b i)‖ ^ 2 = T.hilbertSchmidtNorm ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis,
      T.hilbertSchmidtEnergy_def b.toHilbertBasis, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.pow_ne_top (by simp))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b.coe_toHilbertBasis, ENNReal.toReal_pow]
  have hsq : |Δ φ x| ^ 2 ≤ (√(N : ℝ) * T.hilbertSchmidtNorm) ^ 2 := by
    calc |Δ φ x| ^ 2
        ≤ (∑ i, ‖T (b i)‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
      _ ≤ (Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)))) : ℝ) *
            ∑ i, ‖T (b i)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (N : ℝ) * T.hilbertSchmidtNorm ^ 2 := by simp [hhs_sq]
      _ = (√(N : ℝ) * T.hilbertSchmidtNorm) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) T.hilbertSchmidtNorm_nonneg)

/-- Explicit counterexample to literal Lemma `lem:maxi-pric` (TeX line 775) when boundary
control on `∂Ω` is omitted: on `Ω = ball 0 1 ⊂ ℝ²`, `z(x) = ‖x‖² + 2 > 0`, `b = 0 ∈ L^∞(Ω)`,
`-Δ z = -4 < 0` everywhere on `{x ∈ Ω | z x > 1} = Ω`, yet `z(0) = 2 > 1`. -/
theorem not_max_principle_without_boundary :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let z : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 + 2
    let A : ℝ := 1
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < z x) ∧
      ContDiffOn ℝ 2 z Ω ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), A < z x →
        -Δ z x + ⟪(0 : EuclideanSpace ℝ (Fin 2)), ∇ z x⟫_ℝ < 0) ∧
      ¬ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), z x ≤ A := by
  dsimp only
  refine ⟨fun x _ ↦ by positivity, ?_, fun x _ _ ↦ ?_, fun h ↦ ?_⟩
  · have hnsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
      have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ :=
        funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
      rw [this]
      exact ContDiff.inner ℝ contDiff_id contDiff_id
    exact (hnsq.add contDiff_const).contDiffOn
  · have hnsq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x := by
      have : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
      rw [this]
      exact (ContDiff.inner ℝ contDiff_id contDiff_id).contDiffAt
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 + 2) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) + fun _ ↦ 2 := rfl
    rw [heq, hnsq.laplacian_add contDiffAt_const, TauCeti.laplacian_norm_sq x,
      laplacian_const, Pi.zero_apply, add_zero, finrank_euclideanSpace_fin,
      inner_zero_left, add_zero]
    norm_num
  · have h0 := h 0 (mem_ball_self zero_lt_one)
    norm_num at h0

/-- Repaired superlevel maximum principle replacing Lemma `lem:maxi-pric` on closed balls:
if `z` is continuous on `closedBall x₀ R'` (`R' > 0`), satisfies `z ≤ A` on `sphere x₀ R'`,
is `C²` on `{x ∈ ball x₀ R' | A < z x}`, and satisfies `-Δz + ⟪b, ∇z⟫ < 0` on
`{x ∈ ball x₀ R' | A < z x}`, then `z ≤ A` everywhere on `closedBall x₀ R'` (no `L^∞` bound
on `b` is required). -/
theorem max_principle_superlevel {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {R' A : ℝ}
    (hR' : 0 < R') {z : EuclideanSpace ℝ (Fin N) → ℝ}
    {b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_cont : ContinuousOn z (closedBall x₀ R'))
    (hz_bdry : ∀ x ∈ sphere x₀ R', z x ≤ A)
    (hz_c2 : ∀ x ∈ ball x₀ R', A < z x → ContDiffAt ℝ 2 z x)
    (hz_pde : ∀ x ∈ ball x₀ R', A < z x → -Δ z x + ⟪b x, ∇ z x⟫_ℝ < 0) :
    ∀ x ∈ closedBall x₀ R', z x ≤ A := by
  obtain ⟨xm, hxm_mem, hxm_max⟩ :=
    (isCompact_closedBall x₀ R').exists_isMaxOn (nonempty_closedBall.2 hR'.le) hz_cont
  have hxm_le : z xm ≤ A := by
    by_contra! hgt
    have hxm_not_sph : xm ∉ sphere x₀ R' := fun hs ↦ not_le_of_gt hgt (hz_bdry xm hs)
    have hxm_ball : xm ∈ ball x₀ R' := by
      rw [mem_ball]
      exact lt_of_le_of_ne (mem_closedBall.1 hxm_mem) (mt mem_sphere.1 hxm_not_sph)
    have hlocMax : IsLocalMax z xm :=
      hxm_max.isLocalMax (Filter.mem_of_superset (isOpen_ball.mem_nhds hxm_ball)
        ball_subset_closedBall)
    have hpos : 0 < Δ z xm + fderiv ℝ z xm (-b xm) := by
      have hpde := hz_pde xm hxm_ball hgt
      rw [real_inner_comm] at hpde
      rw [map_neg, ← inner_gradient_left]
      linarith
    exact TauCeti.not_isLocalMax_of_laplacian_add_fderiv_pos (hz_c2 xm hxm_ball hgt) hpos hlocMax
  intro x hx
  exact (hxm_max hx).trans hxm_le

end LaplacianAndMaximumPrinciple

section BallAndLiouvilleHelpers

/-- Any open ball of positive radius in `ℝ^N` (`N > 0`) is a proper open subset (`≠ ⊤`). -/
theorem ball_opens_ne_top {N : ℕ} (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}
    (hR : 0 < R) :
    (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))) ≠ ⊤ := by
  let e₀ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N)) ⟨0, by simp [hN]⟩
  have he₀ : ‖e₀‖ = 1 :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))).orthonormal.norm_eq_one _
  intro htop
  have hmem : x₀ + R • e₀ ∈ ball x₀ R := by
    have : x₀ + R • e₀ ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) := trivial
    rwa [← htop] at this
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, he₀,
    mul_one] at hmem
  exact lt_irrefl R hmem

/-- Distance from `x₀` to `(ball x₀ R)ᶜ` in `ℝ^N` (`N > 0`, `R > 0`) equals `R`. -/
theorem infDist_ball_compl {N : ℕ} (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}
    (hR : 0 < R) :
    infDist x₀ (ball x₀ R : Set (EuclideanSpace ℝ (Fin N)))ᶜ = R := by
  let e₀ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N)) ⟨0, by simp [hN]⟩
  have he₀ : ‖e₀‖ = 1 :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))).orthonormal.norm_eq_one _
  have hmem : x₀ + R • e₀ ∈ (ball x₀ R : Set (EuclideanSpace ℝ (Fin N)))ᶜ := by
    rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le, he₀, mul_one]
    exact lt_irrefl R
  have hne : (ball x₀ R : Set (EuclideanSpace ℝ (Fin N))) ≠ Set.univ := by
    intro huniv
    have : x₀ + R • e₀ ∈ ball x₀ R := huniv.symm ▸ Set.mem_univ _
    exact hmem this
  have hle : infDist x₀ (ball x₀ R : Set (EuclideanSpace ℝ (Fin N)))ᶜ ≤ R := by
    calc infDist x₀ (ball x₀ R : Set (EuclideanSpace ℝ (Fin N)))ᶜ
        ≤ dist x₀ (x₀ + R • e₀) := infDist_le_dist_of_mem hmem
      _ = R := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hR.le, he₀, mul_one]
  have hge : R ≤ infDist x₀ (ball x₀ R : Set (EuclideanSpace ℝ (Fin N)))ᶜ :=
    (EuclideanGeometry.ball_subset_iff_le_infDist_compl hne x₀ R).1 subset_rfl
  exact le_antisymm hle hge

/-- A `C¹` function on `ℝ^N` with identically vanishing gradient is constant. -/
theorem const_of_forall_gradient_eq_zero {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u (⊤ : Opens (EuclideanSpace ℝ (Fin N))))
    (hgrad : ∀ x, ∇ u x = 0) :
    ∀ x, u x = u 0 := by
  have hdiff : Differentiable ℝ u := fun x ↦
    (hu.differentiableOn one_ne_zero).differentiableAt (isOpen_univ.mem_nhds trivial)
  have hfd : ∀ x, fderiv ℝ u x = 0 := fun x ↦ by
    have h0 := hgrad x
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ u x) = 0 at h0
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.map_eq_zero_iff.1 h0
  exact fun x ↦ is_const_of_fderiv_eq_zero hdiff hfd x 0

/-- A positive weak solution to `-Δu = u^p + M |∇u|^q` on `ℝ^N` cannot have identically
vanishing gradient. -/
theorem not_isWeakSolutionEq1_of_grad_eq_zero {N : ℕ} {M p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionEq1 N M p q ⊤ u)
    (hgrad : ∀ x, ∇ u x = 0) : False := by
  have hconst : u = fun _ ↦ u 0 := funext (const_of_forall_gradient_eq_zero hu.contDiffOn hgrad)
  rw [hconst] at hu
  exact not_isWeakSolutionEq1_const_univ (hu.pos 0 trivial) hu

end BallAndLiouvilleHelpers

end Papers.arxiv_2609_13738
