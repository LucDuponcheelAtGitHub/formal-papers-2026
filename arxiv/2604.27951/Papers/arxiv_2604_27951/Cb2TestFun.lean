module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2604_27951.Model

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# $C_b^2(\mathbb{H}_+)$ Test Functions for the Basic Adjoint Relationship

This module defines the class `IsCb2TestFun` of $C_b^2(\mathbb{H}_+)$ test functions
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ (twice continuously differentiable on
$\mathbb{R}^2$ with $f$, $Df$, and $D^2 f$ uniformly bounded on the closed upper half-plane
$\mathbb{H}_+$), together with closure/constructor lemmas for bounded exponentials, compactly
supported $C^2$ bump functions, horizontal reflections, and partial-derivative / Clairaut
identities.
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology

namespace Papers.arxiv_2604_27951

/-- A test function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ belongs to
$C_b^2(\mathbb{H}_+)$ if $f$ is twice continuously differentiable on $\mathbb{R} \times \mathbb{R}$
and $f$, its first Fréchet derivative $Df$, and its second Fréchet derivative $D^2 f$ are
uniformly bounded on the closed upper half-plane $\mathbb{H}_+ = \{p \in \mathbb{R}^2 \mid
p_2 \ge 0\}$. -/
def IsCb2TestFun (f : ℝ × ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧
  ∃ M : ℝ, ∀ p ∈ upperHalfPlane2D,
    ‖f p‖ ≤ M ∧ ‖fderiv ℝ f p‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M

/-- Bounded exponential test functions $(u, v) \mapsto e^{xu + yv}$ with $\mathrm{Re}(x) = 0$ and
$\mathrm{Re}(y) \le 0$ belong to $C_b^2(\mathbb{H}_+)$. -/
theorem isCb2TestFun_exp_bivariate {x y : ℂ} (hx : x.re = 0) (hy : y.re ≤ 0) :
    IsCb2TestFun (fun p : ℝ × ℝ ↦ Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ))) := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ :=
    (x • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (y • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_apply : ∀ p : ℝ × ℝ, L p = x * (p.1 : ℂ) + y * (p.2 : ℂ) := fun p ↦ by
    simp [L, smul_eq_mul]
  let f : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (L p)
  have hf_eq : (fun p : ℝ × ℝ ↦ Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ))) = f := by
    ext p; simp [f, hL_apply]
  rw [hf_eq]
  have hcd : ContDiff ℝ 2 f :=
    ((Complex.contDiff_exp : ContDiff ℂ 2 Complex.exp).restrict_scalars ℝ).comp L.contDiff
  let hT_lin : ℂ →ₗ[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
    { toFun := fun c ↦ c • L
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ L
      map_smul' := fun r c ↦ by
        apply ContinuousLinearMap.ext
        intro p
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
          Complex.real_smul, smul_eq_mul]
        ring }
  let T : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
    hT_lin.mkContinuous ‖L‖ fun c ↦ by
      change ‖c • L‖ ≤ ‖L‖ * ‖c‖
      rw [norm_smul, mul_comm]
  have hT_apply : ∀ c : ℂ, T c = c • L := fun _ ↦ rfl
  have hf1 : ∀ p : ℝ × ℝ, HasFDerivAt f (T (f p)) p := fun p ↦ by
    have hexp : HasFDerivAt Complex.exp
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L p))) (L p) :=
      (Complex.hasDerivAt_exp (L p)).hasFDerivAt
    have hcomp := (hexp.restrictScalars ℝ).comp p L.hasFDerivAt
    have heq :
        ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L p))).restrictScalars ℝ).comp L =
          T (f p) := by
      apply ContinuousLinearMap.ext
      intro h
      simp [hT_apply, f, smul_eq_mul, mul_comm]
    rw [← heq]
    exact hcomp
  have hfd1 : fderiv ℝ f = fun p ↦ T (f p) := funext fun p ↦ (hf1 p).fderiv
  have hf2 : ∀ p : ℝ × ℝ, HasFDerivAt (fderiv ℝ f) (T.comp (T (f p))) p := fun p ↦ by
    rw [hfd1]
    exact T.hasFDerivAt.comp p (hf1 p)
  refine ⟨hcd, max 1 (max ‖L‖ (‖T‖ * ‖L‖)), fun p hp ↦ ?_⟩
  have hnorm_f : ‖f p‖ ≤ 1 := by
    dsimp [f]
    rw [hL_apply, Complex.norm_exp]
    have hre : (x * (p.1 : ℂ) + y * (p.2 : ℂ)).re = y.re * p.2 := by simp [hx]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hy hp)
  have hnorm_1 : ‖fderiv ℝ f p‖ ≤ ‖L‖ := by
    rw [(hf1 p).fderiv, hT_apply, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg L) hnorm_f
  have hnorm_2 : ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ ‖T‖ * ‖L‖ := by
    rw [(hf2 p).fderiv]
    calc ‖T.comp (T (f p))‖ ≤ ‖T‖ * ‖T (f p)‖ := ContinuousLinearMap.opNorm_comp_le T (T (f p))
      _ = ‖T‖ * ‖fderiv ℝ f p‖ := by rw [(hf1 p).fderiv]
      _ ≤ ‖T‖ * ‖L‖ := mul_le_mul_of_nonneg_left hnorm_1 (norm_nonneg T)
  refine ⟨hnorm_f.trans (le_max_left _ _),
    hnorm_1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hnorm_2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Any $C^2$ function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ vanishing outside a
bounded ball belongs to $C_b^2(\mathbb{H}_+)$. -/
theorem isCb2TestFun_of_bounded_support {f : ℝ × ℝ → ℂ}
    (hcd : ContDiff ℝ 2 f) (hsupp : ∃ R : ℝ, ∀ p : ℝ × ℝ, R < ‖p‖ → f p = 0) :
    IsCb2TestFun f := by
  obtain ⟨R, hR⟩ := hsupp
  have hc0 : Continuous f := hcd.continuous
  have hc1 : Continuous (fderiv ℝ f) := hcd.continuous_fderiv (by decide)
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ f) := hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hcd1.continuous_fderiv (by decide)
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) (max R 0)
  have hK : IsCompact K := isCompact_closedBall (0 : ℝ × ℝ) (max R 0)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  have hopen_out : IsOpen {p : ℝ × ℝ | R < ‖p‖} := isOpen_lt continuous_const continuous_norm
  have hfd1_zero : ∀ p : ℝ × ℝ, R < ‖p‖ → fderiv ℝ f p = 0 := fun p hp ↦ by
    have hev : f =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_of_mem (hopen_out.mem_nhds hp) fun q hq ↦ hR q hq
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hfd2_zero : ∀ p : ℝ × ℝ, R < ‖p‖ → fderiv ℝ (fderiv ℝ f) p = 0 := fun p hp ↦ by
    have hev : fderiv ℝ f =ᶠ[𝓝 p] fun _ ↦ (0 : (ℝ × ℝ) →L[ℝ] ℂ) :=
      Filter.eventuallyEq_of_mem (hopen_out.mem_nhds hp) fun q hq ↦ hfd1_zero q hq
    rw [hev.fderiv_eq, fderiv_const_apply]
  refine ⟨hcd, max 0 (max M₀ (max M₁ M₂)), fun p _ ↦ ?_⟩
  by_cases hpK : p ∈ K
  · refine ⟨(hM₀ p hpK).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₁ p hpK).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      (hM₂ p hpK).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  · have hlt : R < ‖p‖ := by
      have hnot : ¬ ‖p‖ ≤ max R 0 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hpK
      exact lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hnot)
    rw [hR p hlt, hfd1_zero p hlt, hfd2_zero p hlt, norm_zero, norm_zero, norm_zero]
    exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

/-- Horizontal coordinate reflection $(u, v) \mapsto (-u, v)$ preserves $C_b^2(\mathbb{H}_+)$. -/
theorem isCb2TestFun_reflect_horiz {f : ℝ × ℝ → ℂ} (hf : IsCb2TestFun f) :
    IsCb2TestFun (fun p : ℝ × ℝ ↦ f (-p.1, p.2)) := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hS_apply : ∀ p : ℝ × ℝ, S p = (-p.1, p.2) := fun p ↦ rfl
  have hS_norm : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound S zero_le_one fun p ↦ ?_
    rw [one_mul, hS_apply, Prod.norm_def, Prod.norm_def, norm_neg]
  have hcomp_eq : (fun p : ℝ × ℝ ↦ f (-p.1, p.2)) = f ∘ S := rfl
  rw [hcomp_eq]
  obtain ⟨hcd, M, hM⟩ := hf
  have hcd' : ContDiff ℝ 2 (f ∘ S) := hcd.comp S.contDiff
  have hf_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ f p := fun p ↦
    (hcd.differentiable (by decide)).differentiableAt
  have hfd_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fderiv ℝ f) p := fun p ↦
    ((hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by decide)).differentiableAt
  have hfd1_eq : fderiv ℝ (f ∘ S) = fun p ↦ (fderiv ℝ f (S p)).comp S := by
    ext1 p
    exact ((hf_diff (S p)).hasFDerivAt.comp p S.hasFDerivAt).fderiv
  let compS : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℂ).flip S
  have hcompS_norm : ‖compS‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound compS zero_le_one fun L ↦ ?_
    rw [one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le L S).trans
      (mul_le_of_le_one_right (norm_nonneg L) hS_norm)
  have hfd2_eq : ∀ p : ℝ × ℝ,
      fderiv ℝ (fderiv ℝ (f ∘ S)) p =
        compS.comp ((fderiv ℝ (fderiv ℝ f) (S p)).comp S) := fun p ↦ by
    have hfun : fderiv ℝ (f ∘ S) = fun q ↦ compS (fderiv ℝ f (S q)) := hfd1_eq
    rw [hfun]
    have h1 : HasFDerivAt (fun q ↦ fderiv ℝ f (S q)) ((fderiv ℝ (fderiv ℝ f) (S p)).comp S) p :=
      (hfd_diff (S p)).hasFDerivAt.comp p S.hasFDerivAt
    exact (compS.hasFDerivAt.comp p h1).fderiv
  refine ⟨hcd', max M 0, fun p hp ↦ ?_⟩
  have hSp : S p ∈ upperHalfPlane2D := hp
  obtain ⟨h0, h1, h2⟩ := hM (S p) hSp
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have h0' : ‖(f ∘ S) p‖ ≤ max M 0 := h0.trans (le_max_left M 0)
  have h1' : ‖fderiv ℝ (f ∘ S) p‖ ≤ max M 0 := by
    rw [hfd1_eq]
    calc ‖(fderiv ℝ f (S p)).comp S‖ ≤ ‖fderiv ℝ f (S p)‖ * ‖S‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max M 0 * 1 := mul_le_mul (h1.trans (le_max_left M 0)) hS_norm (norm_nonneg _) hM_nn
      _ = max M 0 := mul_one _
  have h2' : ‖fderiv ℝ (fderiv ℝ (f ∘ S)) p‖ ≤ max M 0 := by
    rw [hfd2_eq p]
    have hinner : ‖(fderiv ℝ (fderiv ℝ f) (S p)).comp S‖ ≤ max M 0 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (h2.trans (le_max_left M 0)) hS_norm (norm_nonneg _) hM_nn).trans
          (mul_one _).le
    calc ‖compS.comp ((fderiv ℝ (fderiv ℝ f) (S p)).comp S)‖
      _ ≤ ‖compS‖ * ‖(fderiv ℝ (fderiv ℝ f) (S p)).comp S‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * max M 0 := mul_le_mul hcompS_norm hinner (norm_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  exact ⟨h0', h1', h2'⟩

/-! ### Partial-Derivative and Clairaut Identities for $C^2$ Functions -/

lemma hasDerivAt_fst_of_contDiff2 {f : ℝ × ℝ → ℂ} (hcd : ContDiff ℝ 2 f) (u v : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (r, v)) (fderiv ℝ f (u, v) (1, 0)) u := by
  have hf : HasFDerivAt f (fderiv ℝ f (u, v)) (u, v) :=
    (hcd.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hlin : HasDerivAt (fun r : ℝ ↦ (r, v)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  exact hf.comp_hasDerivAt u hlin

lemma hasDerivAt_snd_of_contDiff2 {f : ℝ × ℝ → ℂ} (hcd : ContDiff ℝ 2 f) (u v : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (u, r)) (fderiv ℝ f (u, v) (0, 1)) v := by
  have hf : HasFDerivAt f (fderiv ℝ f (u, v)) (u, v) :=
    (hcd.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hlin : HasDerivAt (fun r : ℝ ↦ (u, r)) (0, 1) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  exact hf.comp_hasDerivAt v hlin

lemma hasDerivAt_fderiv_apply_fst {f : ℝ × ℝ → ℂ} (hcd : ContDiff ℝ 2 f)
    (e : ℝ × ℝ) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (s, v) e)
      (fderiv ℝ (fderiv ℝ f) (u, v) (1, 0) e) u := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (u, v)) (u, v) :=
    ((hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by decide)).differentiableAt.hasFDerivAt
  have hev : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L e)
      (ContinuousLinearMap.apply ℝ ℂ e) (fderiv ℝ f (u, v)) :=
    (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ (s, v)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  exact (hev.comp (u, v) hfd).comp_hasDerivAt u hlin

lemma hasDerivAt_fderiv_apply_snd {f : ℝ × ℝ → ℂ} (hcd : ContDiff ℝ 2 f)
    (e : ℝ × ℝ) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (u, s) e)
      (fderiv ℝ (fderiv ℝ f) (u, v) (0, 1) e) v := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (u, v)) (u, v) :=
    ((hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by decide)).differentiableAt.hasFDerivAt
  have hev : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L e)
      (ContinuousLinearMap.apply ℝ ℂ e) (fderiv ℝ f (u, v)) :=
    (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ (u, s)) (0, 1) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  exact (hev.comp (u, v) hfd).comp_hasDerivAt v hlin

lemma fderiv_snd_symm_of_contDiff2 {f : ℝ × ℝ → ℂ} (hcd : ContDiff ℝ 2 f) (p : ℝ × ℝ)
    (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ f) p v w = fderiv ℝ (fderiv ℝ f) p w v :=
  hcd.contDiffAt.isSymmSndFDerivAt (by simp) v w

end Papers.arxiv_2604_27951
