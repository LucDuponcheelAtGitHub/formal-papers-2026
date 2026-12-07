
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Su, Yang Xu, Guangyue Han, "A
   Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula", arXiv:2609.15977,
   https://arxiv.org/abs/2609.15977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15977.SzegoOuter
public import PaperLib.Analysis.Complex.BlaschkeRybkin

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Section 2.2: Carathéodory–Schur Real Inner Approximation and Power Convergence

This module formalizes Section 2.2 (*Inner Approximation and Power Convergence*, Proposition 2.3,
Eqs. (34)–(37)) of Jun Su, Yang Xu, and
Guangyue Han, *"A Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula"*
(`arXiv:2609.15977v2`).

## Main definitions and results

- `Papers.«arxiv-2609.15977».HasRealTaylorCoeffs.toeplitz`: multiplication by an analytic
  multiplier $\phi \in \mathcal{H}^\infty(\mathbb{T})$ with real Taylor coefficients preserves real
  Taylor coefficients on $\mathcal{H}^2$.
- `Papers.«arxiv-2609.15977».IsRealFiniteBlaschkeApprox`: package for a real-symmetric finite
  Blaschke product $\Theta$ analytic on a neighborhood of $\overline{\mathbb{D}}$ paired with its
  boundary inner multiplier $\vartheta \in \mathcal{H}^\infty(\mathbb{T})$.
- `Papers.«arxiv-2609.15977».tendsto_inner_toeplitz_sub`: weak convergence in $\mathcal{H}^2$
  (Eq. (39)), $\langle T_{\vartheta_n} G - T_\phi G, h \rangle_{\mathcal{H}^2} \to 0$.
- `Papers.«arxiv-2609.15977».tendsto_integral_mul_sub_of_integrable`: weak-star convergence in
  $L^\infty(\mathbb{T})$ (Eq. (38)),
  $\int_{\mathbb{T}} (\vartheta_n - \phi) \omega \, d\mu \to 0$ for every
  $\omega \in L^1(\mathbb{T})$.
- `Papers.«arxiv-2609.15977».tendsto_norm_sq_toeplitz_sub`: power convergence
  (Eq. (37)),
  $\|T_{\vartheta_n} G - H\|_2^2 \to \|G\|_2^2 + \|H\|_2^2 -
  2\mathrm{Re}\langle T_\phi G, H\rangle_{\mathcal{H}^2}$.
- `Papers.«arxiv-2609.15977».exists_real_finiteBlaschke_approx_origin`: Proposition 2.3
  (Eqs. (34)–(37)), constructing via the
  $n$-step Schur algorithm a sequence of real-symmetric finite Blaschke products
  $(\Theta_n, \vartheta_n)$ approximating any real Schur multiplier
  $\phi \in \mathcal{H}^\infty(\mathbb{T})$ ($\|\phi\|_\infty \le 1$) with $\Theta_n(0) = \phi(0)$,
  locally uniform convergence on $\mathbb{D}$, weak-star convergence in $L^\infty(\mathbb{T})$,
  weak convergence in $\mathcal{H}^2$, and power convergence.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2609_15977

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_one_div_nat_add_two :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_nat_add_two

private def invNatSeq (k : ℕ) : ℂ := ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)

private lemma tendsto_invNatSeq : Tendsto invNatSeq atTop (𝓝 (0 : ℂ)) := by
  rw [← Complex.ofReal_zero]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_nat_add_two).congr
    fun _ ↦ rfl

private lemma invNatSeq_mem_ball (k : ℕ) : invNatSeq k ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  dsimp [invNatSeq]
  rw [Complex.norm_of_nonneg (by positivity)]
  exact (div_lt_one (by linarith)).mpr (by linarith)

private lemma invNatSeq_mem_closedBall_half (k : ℕ) :
    invNatSeq k ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
  rw [mem_closedBall_zero_iff]
  dsimp [invNatSeq]
  rw [Complex.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma invNatSeq_ne_zero (k : ℕ) : invNatSeq k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))

private lemma conj_invNatSeq (k : ℕ) : starRingEnd ℂ (invNatSeq k) = invNatSeq k :=
  Complex.conj_ofReal _

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) :
    ((TauCeti.toeplitz a (TauCeti.hardyBasis 0) : TauCeti.HardySpace) : L2T) =ᵐ[μT]
      (a : UnitAddCircle → ℂ) := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [
    Lp.multiplicationOperator_ae a ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
    smul_eq_mul, mul_one]

/-- Multiplication by an analytic multiplier $\phi \in \mathcal{H}^\infty(\mathbb{T})$ whose disk
function $T_\phi e_0$ has real Taylor coefficients preserves real Taylor coefficients on
$\mathcal{H}^2$. -/
theorem HasRealTaylorCoeffs.toeplitz {φ : LinfT} (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra)
    (hφ_real : HasRealTaylorCoeffs (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)))
    {G : TauCeti.HardySpace} (hG_real : HasRealTaylorCoeffs G) :
    HasRealTaylorCoeffs (TauCeti.toeplitz φ G) := by
  rw [hasRealTaylorCoeffs_iff_diskFunction_conj] at hφ_real hG_real ⊢
  intro z hz
  have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
  rw [TauCeti.diskFunction_toeplitz_apply hφ G (mem_ball_zero_iff.mp hzc),
    TauCeti.diskFunction_toeplitz_apply hφ G (mem_ball_zero_iff.mp hz),
    hφ_real z hz, hG_real z hz, map_mul]

/-! ### Real Finite Blaschke Multiplier Package -/

/-- A function $\Theta : \mathbb{C} \to \mathbb{C}$ paired with a boundary symbol
$\vartheta \in L^\infty(\mathbb{T})$ is a *real finite Blaschke approximant* if $\Theta$ is analytic
on a neighborhood of $\overline{\mathbb{D}}$, has unit modulus on $\partial\mathbb{D}$ and modulus
at most $1$ on $\overline{\mathbb{D}}$, is conjugation-symmetric
($\Theta(\bar{z}) = \overline{\Theta(z)}$ on $\overline{\mathbb{D}}$), agrees on
$\overline{\mathbb{D}}$ with a finite Blaschke product $B_{u, A}$, and lifts to an inner multiplier
$\vartheta \in \mathcal{H}^\infty(\mathbb{T})$ with boundary trace $\Theta(e^{i\theta})$, disk
function $\Theta$ on $\mathbb{D}$, and real Taylor coefficients. -/
structure IsRealFiniteBlaschkeApprox (Θ : ℂ → ℂ) (ϑ : LinfT) : Prop where
  /-- $\Theta$ is analytic on an open neighborhood of the closed unit disk
  $\overline{\mathbb{D}}$. -/
  analyticOnNhd : AnalyticOnNhd ℂ Θ (Metric.closedBall (0 : ℂ) 1)
  /-- $\Theta$ has unit modulus everywhere on the unit circle $\partial\mathbb{D}$. -/
  norm_eq_one_on_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Θ z‖ = 1
  /-- $\Theta$ has modulus at most $1$ on the closed unit disk $\overline{\mathbb{D}}$. -/
  norm_le_one_on_closedBall : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Θ z‖ ≤ 1
  /-- $\Theta$ is conjugation-symmetric on $\overline{\mathbb{D}}$. -/
  conj_symm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Θ (starRingEnd ℂ z) = starRingEnd ℂ (Θ z)
  /-- $\Theta$ agrees on $\overline{\mathbb{D}}$ with an explicit finite Blaschke product
  $B_{u, A}$. -/
  exists_blaschkeProduct :
    ∃ (u : Circle) (A : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Θ z = Complex.blaschkeProduct u A z
  /-- The boundary symbol $\vartheta$ is an inner multiplier in $\mathcal{H}^\infty(\mathbb{T})$. -/
  isInnerMultiplier : TauCeti.IsInnerMultiplier ϑ
  /-- Almost everywhere on $\mathbb{T}$, $\vartheta(t) = \Theta(e^{2\pi i t})$. -/
  ae_coe_eq : ((ϑ : UnitAddCircle → ℂ)) =ᵐ[μT] fun t ↦ Θ (AddCircle.toCircle t : ℂ)
  /-- On the open unit disk $\mathbb{D}$, the disk function of $T_\vartheta e_0$ equals $\Theta$. -/
  diskFunction_toeplitz_hardyBasis_zero :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz ϑ (TauCeti.hardyBasis 0)).diskFunction z = Θ z
  /-- $T_\vartheta e_0 \in \mathcal{H}^2$ has real Taylor coefficients. -/
  hasRealTaylorCoeffs : HasRealTaylorCoeffs (TauCeti.toeplitz ϑ (TauCeti.hardyBasis 0))

/-- Propositional equivalence for `IsRealFiniteBlaschkeApprox`. -/
theorem isRealFiniteBlaschkeApprox_iff {Θ : ℂ → ℂ} {ϑ : LinfT} :
    IsRealFiniteBlaschkeApprox Θ ϑ ↔
      AnalyticOnNhd ℂ Θ (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Θ z‖ = 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Θ z‖ ≤ 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, Θ (starRingEnd ℂ z) = starRingEnd ℂ (Θ z)) ∧
      (∃ (u : Circle) (A : Multiset ℂ),
        Complex.IsUnitDiscBlaschkeZeros A ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Θ z = Complex.blaschkeProduct u A z) ∧
      TauCeti.IsInnerMultiplier ϑ ∧
      (((ϑ : UnitAddCircle → ℂ)) =ᵐ[μT] fun t ↦ Θ (AddCircle.toCircle t : ℂ)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz ϑ (TauCeti.hardyBasis 0)).diskFunction z = Θ z) ∧
      HasRealTaylorCoeffs (TauCeti.toeplitz ϑ (TauCeti.hardyBasis 0)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Every real finite Blaschke approximant multiplier belongs to
`TauCeti.hardyMultiplierAlgebra`. -/
theorem IsRealFiniteBlaschkeApprox.mem_hardyMultiplierAlgebra {Θ : ℂ → ℂ} {ϑ : LinfT}
    (h : IsRealFiniteBlaschkeApprox Θ ϑ) : ϑ ∈ TauCeti.hardyMultiplierAlgebra :=
  h.isInnerMultiplier.mem_hardyMultiplierAlgebra

/-- For a real finite Blaschke approximant, $(T_\vartheta G)(z) = \Theta(z) G(z)$ on
$\mathbb{D}$. -/
theorem IsRealFiniteBlaschkeApprox.diskFunction_toeplitz_apply {Θ : ℂ → ℂ} {ϑ : LinfT}
    (h : IsRealFiniteBlaschkeApprox Θ ϑ) (G : TauCeti.HardySpace)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.toeplitz ϑ G).diskFunction z = Θ z * G.diskFunction z := by
  rw [TauCeti.diskFunction_toeplitz_apply h.mem_hardyMultiplierAlgebra G
    (mem_ball_zero_iff.mp hz), h.diskFunction_toeplitz_hardyBasis_zero z hz]

/-- Almost everywhere on $\mathbb{T}$,
$(T_\vartheta G)(e^{i\theta}) = \Theta(e^{i\theta}) G(e^{i\theta})$. -/
theorem IsRealFiniteBlaschkeApprox.ae_coe_toeplitz_apply {Θ : ℂ → ℂ} {ϑ : LinfT}
    (h : IsRealFiniteBlaschkeApprox Θ ϑ) (G : TauCeti.HardySpace) :
    (((TauCeti.toeplitz ϑ G : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ Θ (AddCircle.toCircle t : ℂ) * ((G : L2T) t) := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra h.mem_hardyMultiplierAlgebra G]
  filter_upwards [Lp.multiplicationOperator_ae ϑ (G : L2T), h.ae_coe_eq] with t hmul hϑ
  rw [hmul, smul_eq_mul, hϑ]

/-- **Boundary Modulus Preservation** (Eq. (35)):
for a real finite Blaschke approximant $(\Theta, \vartheta)$ and any $G \in \mathcal{H}^2$,
$|(T_\vartheta G)(e^{i\theta})|^2 = |G(e^{i\theta})|^2$ almost everywhere on $\mathbb{T}$. -/
theorem IsRealFiniteBlaschkeApprox.ae_norm_sq_toeplitz_apply {Θ : ℂ → ℂ} {ϑ : LinfT}
    (h : IsRealFiniteBlaschkeApprox Θ ϑ) (G : TauCeti.HardySpace) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      ‖(((TauCeti.toeplitz ϑ G : TauCeti.HardySpace) : L2T) t)‖ ^ 2 = ‖((G : L2T) t)‖ ^ 2 := by
  filter_upwards [h.ae_coe_toeplitz_apply G] with t ht
  rw [ht, norm_mul, h.norm_eq_one_on_sphere (AddCircle.toCircle t : ℂ)
    (by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]), one_mul]

/-- Multiplication by a real finite Blaschke approximant preserves the $\mathcal{H}^2$ norm. -/
theorem IsRealFiniteBlaschkeApprox.norm_toeplitz_apply {Θ : ℂ → ℂ} {ϑ : LinfT}
    (h : IsRealFiniteBlaschkeApprox Θ ϑ) (G : TauCeti.HardySpace) :
    ‖TauCeti.toeplitz ϑ G‖ = ‖G‖ :=
  TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier h.isInnerMultiplier G

/-- Multiplication by a real finite Blaschke approximant preserves real Taylor coefficients. -/
theorem IsRealFiniteBlaschkeApprox.hasRealTaylorCoeffs_toeplitz {Θ : ℂ → ℂ} {ϑ : LinfT}
    (h : IsRealFiniteBlaschkeApprox Θ ϑ) {G : TauCeti.HardySpace}
    (hG : HasRealTaylorCoeffs G) :
    HasRealTaylorCoeffs (TauCeti.toeplitz ϑ G) :=
  h.hasRealTaylorCoeffs.toeplitz h.mem_hardyMultiplierAlgebra hG

private lemma norm_le_one_on_closedBall_of_analyticOnNhd_of_sphere
    {Θ : ℂ → ℂ} (hΘ_ana : AnalyticOnNhd ℂ Θ (Metric.closedBall (0 : ℂ) 1))
    (hΘ_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Θ z‖ = 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Θ z‖ ≤ 1 := by
  intro z hz
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
    frontier_ball (0 : ℂ) one_ne_zero
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hcl.symm ▸ hΘ_ana.differentiableOn).diffContOnCl
    (fun w hw ↦ (hΘ_sphere w (hfr ▸ hw)).le) (hcl.symm ▸ hz)

private lemma exists_isRealFiniteBlaschkeApprox_of_analyticOnNhd
    {Θ : ℂ → ℂ} (hΘ_ana : AnalyticOnNhd ℂ Θ (Metric.closedBall (0 : ℂ) 1))
    (hΘ_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Θ z‖ = 1)
    (hΘ_conj : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Θ (starRingEnd ℂ z) = starRingEnd ℂ (Θ z)) :
    ∃ ϑ : LinfT, IsRealFiniteBlaschkeApprox Θ ϑ := by
  have hΘ_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Θ z‖ ≤ 1 :=
    norm_le_one_on_closedBall_of_analyticOnNhd_of_sphere hΘ_ana hΘ_sphere
  obtain ⟨u, A, hA, _, hΘ_eq⟩ :=
    Complex.exists_blaschkeProduct_of_analyticOnNhd_closedBall_norm_eq_one hΘ_ana hΘ_sphere
  let q : UnitAddCircle → ℂ := fun t ↦ Θ (toC t)
  have htoC_sphere (t : UnitAddCircle) : toC t ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hq_cont : Continuous q :=
    hΘ_ana.continuousOn.comp_continuous cont_toC fun t ↦ sphere_subset_closedBall (htoC_sphere t)
  have hq_norm (t : UnitAddCircle) : ‖q t‖ = 1 := hΘ_sphere (toC t) (htoC_sphere t)
  have hMem : MemLp q ∞ μT :=
    memLp_top_of_bound hq_cont.aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ (hq_norm t).le)
  let ϑ : LinfT := hMem.toLp q
  have hϑ_ae : ((ϑ : UnitAddCircle → ℂ)) =ᵐ[μT] q := hMem.coeFn_toLp
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (M := 1) (hΘ_ana.differentiableOn.mono ball_subset_closedBall)
    (fun w hw ↦ hΘ_le w (ball_subset_closedBall hw))
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := ϑ)
    (by filter_upwards [hϑ_ae] with t ht
        rw [ht]
        have hcontAt : ContinuousAt Θ (toC t) :=
          (hΘ_ana (toC t) (sphere_subset_closedBall (htoC_sphere t))).continuousAt
        have hrad : Tendsto (fun n : ℕ ↦ (radialSeq n : ℂ) * toC t) atTop (𝓝 (toC t)) := by
          simpa using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_radialSeq).mul_const
              (toC t)
        exact hcontAt.tendsto.comp hrad)
  have hϑ_inner : TauCeti.IsInnerMultiplier ϑ := by
    refine TauCeti.isInnerMultiplier_iff.mpr ⟨hspec.1, ?_⟩
    filter_upwards [hϑ_ae] with t ht
    rw [ht, hq_norm t]
  have hϑ_real : HasRealTaylorCoeffs (TauCeti.toeplitz ϑ (TauCeti.hardyBasis 0)) := by
    rw [hasRealTaylorCoeffs_iff_diskFunction_conj]
    intro z hz
    have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
    rw [hspec.2 (starRingEnd ℂ z) hzc, hspec.2 z hz]
    exact hΘ_conj z (ball_subset_closedBall hz)
  exact ⟨ϑ, ⟨hΘ_ana, hΘ_sphere, hΘ_le, hΘ_conj, ⟨u, A, hA, hΘ_eq⟩, hϑ_inner, hϑ_ae, hspec.2,
    hϑ_real⟩⟩

/-! ### The $n$-Step Schur Algorithm on the Unit Disk -/

private structure IsRealSchurOnDisk (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)
  norm_le_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1
  conj_symm : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)

private lemma IsRealSchurOnDisk.apply_zero_eq_re {f : ℂ → ℂ} (hf : IsRealSchurOnDisk f) :
    f 0 = ((f 0).re : ℂ) := by
  have h0 := hf.conj_symm 0 (mem_ball_self zero_lt_one)
  rw [map_zero] at h0
  exact (Complex.conj_eq_iff_re.mp h0.symm).symm

private lemma norm_le_of_differentiableOn_ball_of_norm_pow_mul_le
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    {n : ℕ} {C : ℝ} (hC : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖w ^ n * h w‖ ≤ C)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖h z‖ ≤ C := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hmax : max ‖z‖ (1 / 2) < 1 := max_lt hz1 (by norm_num)
  have hlim : Tendsto (fun r : ℝ ↦ C / r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 C) := by
    have h1 : Tendsto (fun r : ℝ ↦ C / r ^ n) (𝓝 (1 : ℝ)) (𝓝 (C / (1 : ℝ) ^ n)) :=
      tendsto_const_nhds.div (tendsto_id.pow n) (by positivity)
    rw [one_pow, div_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hmax] with r ⟨hr_lo, hr_hi⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    ((le_max_right ‖z‖ (1 / 2)).trans hr_lo.le)
  have hzr : ‖z‖ < r := (le_max_left ‖z‖ (1 / 2)).trans_lt hr_lo
  have hcl : closure (Metric.ball (0 : ℂ) r) = Metric.closedBall (0 : ℂ) r :=
    closure_ball (0 : ℂ) hr_pos.ne'
  have hfr : frontier (Metric.ball (0 : ℂ) r) = Metric.sphere (0 : ℂ) r :=
    frontier_ball (0 : ℂ) hr_pos.ne'
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hh.mono (hcl ▸ closedBall_subset_ball hr_hi)).diffContOnCl (fun w hw ↦ ?_)
    (hcl ▸ mem_closedBall_zero_iff.mpr hzr.le)
  have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp (hfr ▸ hw)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw_norm]; exact hr_hi
  rw [le_div_iff₀ (pow_pos hr_pos n), mul_comm, ← hw_norm, ← norm_pow, ← norm_mul]
  exact hC w hw_ball

private lemma conj_symm_dslope_zero {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_conj : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (starRingEnd ℂ z) = starRingEnd ℂ (g z))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope g 0 (starRingEnd ℂ z) = starRingEnd ℂ (dslope g 0 z) := by
  have hd_diff : DifferentiableOn ℂ (dslope g 0) (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hg_diff
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      dslope g 0 (starRingEnd ℂ w) = starRingEnd ℂ (dslope g 0 w) := by
    intro w hw hw0
    have hwc0 : starRingEnd ℂ w ≠ 0 := map_ne_zero_iff (starRingEnd ℂ)
      (RingHom.injective (starRingEnd ℂ)) |>.mpr hw0
    have hg0 : starRingEnd ℂ (g 0) = g 0 := by
      simpa using (hg_conj 0 (mem_ball_self zero_lt_one)).symm
    rw [dslope_of_ne g hwc0, dslope_of_ne g hw0, slope_def_field, slope_def_field,
      sub_zero, sub_zero, hg_conj w hw, map_div₀, map_sub, hg0]
  by_cases hz0 : z = 0
  · subst hz0
    rw [map_zero]
    have hcont0 : ContinuousAt (dslope g 0) 0 :=
      (hd_diff.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).continuousAt
    have hlim1 : Tendsto (fun k : ℕ ↦ dslope g 0 (invNatSeq k)) atTop (𝓝 (dslope g 0 0)) :=
      hcont0.tendsto.comp tendsto_invNatSeq
    have hlim2 : Tendsto (fun k : ℕ ↦ dslope g 0 (invNatSeq k)) atTop
        (𝓝 (starRingEnd ℂ (dslope g 0 0))) := by
      refine (Complex.conjCLE.continuous.continuousAt.tendsto.comp hlim1).congr fun k ↦ ?_
      dsimp only [Function.comp_apply, Complex.conjCLE_apply]
      rw [← hne (invNatSeq k) (invNatSeq_mem_ball k) (invNatSeq_ne_zero k), conj_invNatSeq k]
    exact tendsto_nhds_unique hlim1 hlim2
  · exact hne z hz hz0

private lemma one_sub_real_mul_ne_zero_of_abs_lt_one {γ : ℝ} (hγ : |γ| < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : (1 : ℂ) - (γ : ℂ) * w ≠ 0 := by
  have hγc : ‖(γ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hγ
  simpa [Complex.conj_ofReal] using
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw hγc

private lemma one_add_real_mul_ne_zero_of_abs_lt_one {γ : ℝ} (hγ : |γ| < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : (1 : ℂ) + (γ : ℂ) * w ≠ 0 := by
  have hneg : |-γ| < 1 := by simpa using hγ
  simpa using one_sub_real_mul_ne_zero_of_abs_lt_one hneg hw

private lemma norm_sub_div_one_sub_real_mul_le_one {γ : ℝ} (hγ : |γ| < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖(w - (γ : ℂ)) / (1 - (γ : ℂ) * w)‖ ≤ 1 := by
  have hden_ne : (1 : ℂ) - (γ : ℂ) * w ≠ 0 := one_sub_real_mul_ne_zero_of_abs_lt_one hγ hw
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (γ : ℂ)
  rw [Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs] at hid
  have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg w) hw)
  have h2 : 0 ≤ 1 - |γ| ^ 2 := sub_nonneg.mpr (pow_le_one₀ (abs_nonneg γ) hγ.le)
  have hsq : ‖w - (γ : ℂ)‖ ^ 2 ≤ ‖(1 : ℂ) - (γ : ℂ) * w‖ ^ 2 := by
    linarith [mul_nonneg h1 h2]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma norm_add_div_one_add_real_mul_eq_one {γ : ℝ} (hγ : |γ| < 1)
    {w : ℂ} (hw : ‖w‖ = 1) : ‖(w + (γ : ℂ)) / (1 + (γ : ℂ) * w)‖ = 1 := by
  have hden_ne : (1 : ℂ) + (γ : ℂ) * w ≠ 0 := one_add_real_mul_ne_zero_of_abs_lt_one hγ hw.le
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne)]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (-(γ : ℂ))
  simp only [map_neg, Complex.conj_ofReal, neg_mul, sub_neg_eq_add, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, hw, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid).symm

private lemma isRealSchurOnDisk_dslope_moebius {f : ℂ → ℂ} (hf : IsRealSchurOnDisk f)
    {γ : ℝ} (hγ0 : f 0 = (γ : ℂ)) (hγ : |γ| < 1) :
    let g : ℂ → ℂ := fun z ↦ (f z - (γ : ℂ)) / (1 - (γ : ℂ) * f z)
    IsRealSchurOnDisk (dslope g 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (1 : ℂ) + (γ : ℂ) * (z * dslope g 0 z) ≠ 0 ∧
        f z = (z * dslope g 0 z + (γ : ℂ)) / (1 + (γ : ℂ) * (z * dslope g 0 z))) := by
  intro g
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    (hf.differentiableOn.sub (differentiableOn_const (γ : ℂ))).div
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const (γ : ℂ)).mul hf.differentiableOn))
      fun z hz ↦ one_sub_real_mul_ne_zero_of_abs_lt_one hγ (hf.norm_le_one z hz)
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦
    norm_sub_div_one_sub_real_mul_le_one hγ (hf.norm_le_one z hz)
  have hg_conj : ∀ z ∈ Metric.ball (0 : ℂ) 1, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
    intro z hz
    dsimp only [g]
    rw [hf.conj_symm z hz, map_div₀, map_sub, map_sub, map_one, map_mul, Complex.conj_ofReal]
  have hd_diff : DifferentiableOn ℂ (dslope g 0) (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hg_diff
  have hmul_eq : ∀ z : ℂ, z * dslope g 0 z = g z := fun z ↦ by
    have h := sub_smul_dslope g 0 z
    rwa [sub_zero, smul_eq_mul, hg0, sub_zero] at h
  have hd_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖dslope g 0 z‖ ≤ 1 :=
    fun z hz ↦ norm_le_of_differentiableOn_ball_of_norm_pow_mul_le hd_diff (n := 1)
      (fun w hw ↦ by rw [pow_one, hmul_eq w]; exact hg_le w hw) hz
  have hd_conj : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope g 0 (starRingEnd ℂ z) = starRingEnd ℂ (dslope g 0 z) :=
    fun _ hz ↦ conj_symm_dslope_zero hg_diff hg_conj hz
  refine ⟨⟨hd_diff, hd_le, hd_conj⟩, fun z hz ↦ ?_⟩
  have hzw_le : ‖z * dslope g 0 z‖ ≤ 1 := by
    rw [hmul_eq z]; exact hg_le z hz
  have hden2 : (1 : ℂ) + (γ : ℂ) * (z * dslope g 0 z) ≠ 0 :=
    one_add_real_mul_ne_zero_of_abs_lt_one hγ hzw_le
  have hden1 : (1 : ℂ) - (γ : ℂ) * f z ≠ 0 :=
    one_sub_real_mul_ne_zero_of_abs_lt_one hγ (hf.norm_le_one z hz)
  refine ⟨hden2, (eq_div_iff hden2).mpr ?_⟩
  rw [hmul_eq z]
  have h2 : g z * (1 - (γ : ℂ) * f z) = f z - (γ : ℂ) := div_mul_cancel₀ _ hden1
  linear_combination -h2

private lemma exists_schur_blaschke_step (n : ℕ) {f : ℂ → ℂ} (hf : IsRealSchurOnDisk f) :
    ∃ B h : ℂ → ℂ,
      AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖B z‖ = 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, B (starRingEnd ℂ z) = starRingEnd ℂ (B z)) ∧
      DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, B z - f z = z ^ n * h z) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ ↦ 1, fun z ↦ 1 - f z, fun _ _ ↦ analyticAt_const, fun _ _ ↦ norm_one,
      fun _ _ ↦ by simp, (differentiableOn_const 1).sub hf.differentiableOn,
      fun z _ ↦ by simp⟩
  | succ n ih =>
    let γ : ℝ := (f 0).re
    have hγ0 : f 0 = (γ : ℂ) := hf.apply_zero_eq_re
    have hγ_le : |γ| ≤ 1 := by
      have h0 := hf.norm_le_one 0 (mem_ball_self zero_lt_one)
      rwa [hγ0, Complex.norm_real, Real.norm_eq_abs] at h0
    rcases lt_or_eq_of_le hγ_le with hγ_lt | hγ_eq
    · obtain ⟨hf₁, hf_inv⟩ := isRealSchurOnDisk_dslope_moebius hf hγ0 hγ_lt
      let g : ℂ → ℂ := fun z ↦ (f z - (γ : ℂ)) / (1 - (γ : ℂ) * f z)
      let f₁ : ℂ → ℂ := dslope g 0
      obtain ⟨B₀, h₀, hB₀_ana, hB₀_sphere, hB₀_conj, hh₀_diff, hih⟩ := ih hf₁
      have hB₀_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖B₀ z‖ ≤ 1 :=
        norm_le_one_on_closedBall_of_analyticOnNhd_of_sphere hB₀_ana hB₀_sphere
      have hdenB : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (1 : ℂ) + (γ : ℂ) * (z * B₀ z) ≠ 0 := by
        intro z hz
        refine one_add_real_mul_ne_zero_of_abs_lt_one hγ_lt ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans
          (hB₀_le z hz)
      let B : ℂ → ℂ := fun z ↦ (z * B₀ z + (γ : ℂ)) / (1 + (γ : ℂ) * (z * B₀ z))
      let h : ℂ → ℂ := fun z ↦
        ((1 - (γ : ℂ) ^ 2) * h₀ z) /
          ((1 + (γ : ℂ) * (z * B₀ z)) * (1 + (γ : ℂ) * (z * f₁ z)))
      refine ⟨B, h, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        exact ((analyticAt_id.mul (hB₀_ana z hz)).add analyticAt_const).div
          (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.mul (hB₀_ana z hz))))
          (hdenB z hz)
      · intro z hz
        dsimp only [B]
        refine norm_add_div_one_add_real_mul_eq_one hγ_lt ?_
        rw [norm_mul, mem_sphere_zero_iff_norm.mp hz, hB₀_sphere z hz, one_mul]
      · intro z hz
        simp [B, hB₀_conj z hz]
      · refine ((differentiableOn_const ((1 : ℂ) - (γ : ℂ) ^ 2)).mul hh₀_diff).div
          (((differentiableOn_const (1 : ℂ)).add
            ((differentiableOn_const (γ : ℂ)).mul
              (differentiableOn_id.mul (hB₀_ana.differentiableOn.mono ball_subset_closedBall)))).mul
            ((differentiableOn_const (1 : ℂ)).add
              ((differentiableOn_const (γ : ℂ)).mul
                (differentiableOn_id.mul hf₁.differentiableOn))))
          fun z hz ↦ mul_ne_zero (hdenB z (ball_subset_closedBall hz)) (hf_inv z hz).1
      · intro z hz
        have hD₁ : (1 : ℂ) + (γ : ℂ) * (z * B₀ z) ≠ 0 := hdenB z (ball_subset_closedBall hz)
        have hD₂ : (1 : ℂ) + (γ : ℂ) * (z * f₁ z) ≠ 0 := (hf_inv z hz).1
        have hfz : f z = (z * f₁ z + (γ : ℂ)) / (1 + (γ : ℂ) * (z * f₁ z)) := (hf_inv z hz).2
        dsimp only [B, h]
        rw [hfz, div_sub_div _ _ hD₁ hD₂, ← mul_div_assoc, pow_succ']
        congr 1
        linear_combination ((1 : ℂ) - (γ : ℂ) ^ 2) * z * hih z hz
    · have hf0_norm : ‖f 0‖ = 1 := by
        rw [hγ0, Complex.norm_real, Real.norm_eq_abs, hγ_eq]
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hf.differentiableOn
        (mem_ball_self zero_lt_one) fun z hz ↦ by
          change ‖f z‖ ≤ ‖f 0‖
          rw [hf0_norm]; exact hf.norm_le_one z hz
      refine ⟨fun _ ↦ (γ : ℂ), fun _ ↦ 0, fun _ _ ↦ analyticAt_const,
        fun _ _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, hγ_eq],
        fun _ _ ↦ (Complex.conj_ofReal γ).symm, differentiableOn_const 0, fun z hz ↦ ?_⟩
      rw [hconst hz, Function.const_apply, hγ0, sub_self, mul_zero]

/-! ### Vanishing Taylor Coefficients, Weak-Star Convergence, Weak Convergence, and Power Limit -/

private lemma hardyBasis_repr_eq_zero_of_norm_diskFunction_le (k : ℕ) :
    ∀ {x : TauCeti.HardySpace} {N : ℕ} (_ : k < N) {C : ℝ}
      (_ : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖x.diskFunction z‖ ≤ C * ‖z‖ ^ N),
      TauCeti.hardyBasis.repr x k = 0 := by
  induction k with
  | zero =>
    intro x N hN C hbd
    have h0 := hbd 0 (mem_closedBall_self (by norm_num))
    rw [norm_zero, zero_pow (by omega), mul_zero] at h0
    have hx0 : x.diskFunction 0 = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    rw [TauCeti.hardyBasis_repr, Nat.cast_zero, ← TauCeti.HardySpace.diskFunction_apply_zero, hx0]
  | succ k ih =>
    intro x N hk C hbd
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := N) (by omega)
    have h0 := hbd 0 (mem_closedBall_self (by norm_num))
    rw [norm_zero, zero_pow (by omega), mul_zero] at h0
    have hx0 : x.diskFunction 0 = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    rw [← TauCeti.hardyBasis_repr_hardyBackwardShift]
    refine ih (N := M) (by omega) (C := C) fun z hz ↦ ?_
    have hne : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 2), w ≠ 0 →
        ‖(TauCeti.hardyBackwardShift x).diskFunction w‖ ≤ C * ‖w‖ ^ M := by
      intro w hw hw0
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)
      have hmul : ‖w‖ * ‖(TauCeti.hardyBackwardShift x).diskFunction w‖ ≤
          ‖w‖ * (C * ‖w‖ ^ M) := by
        rw [← norm_mul, TauCeti.diskFunction_hardyBackwardShift x hw_lt1, hx0, sub_zero]
        exact (hbd w hw).trans_eq (by rw [pow_succ']; ring)
      exact le_of_mul_le_mul_left hmul hw_pos
    by_cases hz0 : z = 0
    · subst hz0
      have hcont0 : ContinuousAt (TauCeti.hardyBackwardShift x).diskFunction 0 :=
        ((TauCeti.hardyBackwardShift x).differentiableOn_diskFunction.analyticOnNhd isOpen_ball
          0 (mem_ball_self zero_lt_one)).continuousAt
      have hlim_lhs :
          Tendsto (fun m : ℕ ↦ ‖(TauCeti.hardyBackwardShift x).diskFunction (invNatSeq m)‖)
            atTop (𝓝 ‖(TauCeti.hardyBackwardShift x).diskFunction 0‖) :=
        (hcont0.tendsto.comp tendsto_invNatSeq).norm
      have hlim_rhs :
          Tendsto (fun m : ℕ ↦ C * ‖invNatSeq m‖ ^ M) atTop (𝓝 (C * ‖(0 : ℂ)‖ ^ M)) :=
        tendsto_const_nhds.mul ((tendsto_invNatSeq.norm).pow M)
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Eventually.of_forall fun m ↦ hne (invNatSeq m) (invNatSeq_mem_closedBall_half m)
          (invNatSeq_ne_zero m))
    · exact hne z hz hz0

/-- If $(\vartheta_n)$ and $\phi$ are multipliers in $\mathcal{H}^\infty(\mathbb{T})$ satisfying the
disk approximation bound $\|(T_{\vartheta_n} e_0)(z) - (T_\phi e_0)(z)\| \le 2 \|z\|^{n+1}$ on
$\mathbb{D}$, then for every $G \in \mathcal{H}^2$ and every $k \le n$, the $k$-th Taylor/Fourier
coefficient of $T_{\vartheta_n} G - T_\phi G$ vanishes. -/
theorem hardyBasis_repr_toeplitz_sub_eq_zero
    {φ : LinfT} (hφ_alg : φ ∈ TauCeti.hardyMultiplierAlgebra)
    {ϑ : ℕ → LinfT} (hϑ_alg : ∀ n, ϑ n ∈ TauCeti.hardyMultiplierAlgebra)
    (happrox : ∀ (n : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(TauCeti.toeplitz (ϑ n) (TauCeti.hardyBasis 0)).diskFunction z -
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ ≤ 2 * ‖z‖ ^ (n + 1))
    (G : TauCeti.HardySpace) {n k : ℕ} (hk : k ≤ n) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (ϑ n) G - TauCeti.toeplitz φ G) k = 0 := by
  have hcl_sub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (G.differentiableOn_diskFunction.continuousOn.mono hcl_sub)
  refine hardyBasis_repr_eq_zero_of_norm_diskFunction_le k (Nat.lt_succ_iff.mpr hk)
    (C := 2 * MG) fun z hz ↦ ?_
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hcl_sub hz
  have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  rw [TauCeti.HardySpace.diskFunction_sub _ _ hz_lt1,
    TauCeti.diskFunction_toeplitz_apply (hϑ_alg n) G hz_lt1,
    TauCeti.diskFunction_toeplitz_apply hφ_alg G hz_lt1, ← sub_mul, norm_mul]
  calc ‖(TauCeti.toeplitz (ϑ n) (TauCeti.hardyBasis 0)).diskFunction z -
          (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ * ‖G.diskFunction z‖
      ≤ (2 * ‖z‖ ^ (n + 1)) * MG :=
        mul_le_mul (happrox n z hz_ball) (hMG z hz) (norm_nonneg _) (by positivity)
    _ = (2 * MG) * ‖z‖ ^ (n + 1) := by ring

/-- **Weak Convergence in $\mathcal{H}^2$** (Proposition 2.3, Eq. (39)):
if $(\vartheta_n)$ are inner multipliers in $\mathcal{H}^\infty(\mathbb{T})$ and
$\phi \in \mathcal{H}^\infty(\mathbb{T})$ satisfies $\|\phi\|_\infty \le 1$ and
$\|(T_{\vartheta_n} e_0)(z) - (T_\phi e_0)(z)\| \le 2 \|z\|^{n+1}$ on $\mathbb{D}$, then for every
$G, h \in \mathcal{H}^2$,
$$\lim_{n \to \infty} \langle T_{\vartheta_n} G - T_\phi G, h \rangle_{\mathcal{H}^2} = 0.$$ -/
theorem tendsto_inner_toeplitz_sub
    {φ : LinfT} (hφ_alg : φ ∈ TauCeti.hardyMultiplierAlgebra) (hφ_norm : ‖φ‖ ≤ 1)
    {ϑ : ℕ → LinfT} (hϑ_inner : ∀ n, TauCeti.IsInnerMultiplier (ϑ n))
    (happrox : ∀ (n : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(TauCeti.toeplitz (ϑ n) (TauCeti.hardyBasis 0)).diskFunction z -
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ ≤ 2 * ‖z‖ ^ (n + 1))
    (G h : TauCeti.HardySpace) :
    Tendsto (fun n : ℕ ↦ ⟪TauCeti.toeplitz (ϑ n) G - TauCeti.toeplitz φ G, h⟫_ℂ)
      atTop (𝓝 0) := by
  let x : ℕ → TauCeti.HardySpace := fun n ↦ TauCeti.toeplitz (ϑ n) G - TauCeti.toeplitz φ G
  have hx_norm (n : ℕ) : ‖x n‖ ≤ 2 * ‖G‖ := by
    dsimp [x]
    calc ‖TauCeti.toeplitz (ϑ n) G - TauCeti.toeplitz φ G‖
        ≤ ‖TauCeti.toeplitz (ϑ n) G‖ + ‖TauCeti.toeplitz φ G‖ := norm_sub_le _ _
      _ = ‖G‖ + ‖TauCeti.toeplitz φ G‖ := by
          rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier (hϑ_inner n) G]
      _ ≤ ‖G‖ + ‖φ‖ * ‖G‖ := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm (TauCeti.toeplitz φ) G).trans_eq
            (by rw [TauCeti.norm_toeplitz])
      _ ≤ ‖G‖ + 1 * ‖G‖ := by gcongr
      _ = 2 * ‖G‖ := by ring
  have hx_orth (n k : ℕ) (hk : k ≤ n) : ⟪x n, TauCeti.hardyBasis k⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply,
      hardyBasis_repr_toeplitz_sub_eq_zero hφ_alg
        (fun m ↦ (hϑ_inner m).mem_hardyMultiplierAlgebra) happrox G hk,
      map_zero]
  let hsum : ℕ → TauCeti.HardySpace := fun N ↦
    ∑ k ∈ Finset.range N, (TauCeti.hardyBasis.repr h k) • TauCeti.hardyBasis k
  have hh_lim : Tendsto hsum atTop (𝓝 h) :=
    (TauCeti.hardyBasis.hasSum_repr h).tendsto_sum_nat
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM_pos : 0 < 2 * ‖G‖ + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hh_lim.eventually (Metric.ball_mem_nhds h
    (div_pos hε hM_pos)))
  have hdistN : ‖h - hsum N‖ < ε / (2 * ‖G‖ + 1) := by
    simpa [dist_eq_norm'] using hN N le_rfl
  rw [eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hinner_sum : ⟪x n, hsum N⟫_ℂ = 0 := by
    change ⟪x n, ∑ k ∈ Finset.range N,
      (TauCeti.hardyBasis.repr h k) • TauCeti.hardyBasis k⟫_ℂ = 0
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [inner_smul_right, hx_orth n k (by have := Finset.mem_range.mp hk; omega), mul_zero]
  rw [dist_zero_right]
  have hsub : ⟪x n, h⟫_ℂ = ⟪x n, h - hsum N⟫_ℂ := by
    rw [inner_sub_right, hinner_sum, sub_zero]
  rw [hsub]
  calc ‖⟪x n, h - hsum N⟫_ℂ‖
      ≤ ‖x n‖ * ‖h - hsum N‖ := norm_inner_le_norm _ _
    _ ≤ (2 * ‖G‖ + 1) * ‖h - hsum N‖ :=
        mul_le_mul_of_nonneg_right ((hx_norm n).trans (by linarith)) (norm_nonneg _)
    _ < (2 * ‖G‖ + 1) * (ε / (2 * ‖G‖ + 1)) :=
        mul_lt_mul_of_pos_left hdistN hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Weak-Star Convergence in $L^\infty(\mathbb{T})$** (Proposition 2.3, Eq. (38)):
if $(\vartheta_n)$ are inner multipliers in $\mathcal{H}^\infty(\mathbb{T})$ and
$\phi \in \mathcal{H}^\infty(\mathbb{T})$ satisfies $\|\phi\|_\infty \le 1$ and
$\|(T_{\vartheta_n} e_0)(z) - (T_\phi e_0)(z)\| \le 2 \|z\|^{n+1}$ on $\mathbb{D}$, then for every
$\omega \in L^1(\mathbb{T})$,
$$\lim_{n \to \infty} \int_{\mathbb{T}} (\vartheta_n(e^{i\theta}) - \phi(e^{i\theta}))
\omega(e^{i\theta}) \frac{d\theta}{2\pi} = 0.$$ -/
theorem tendsto_integral_mul_sub_of_integrable
    {φ : LinfT} (hφ_alg : φ ∈ TauCeti.hardyMultiplierAlgebra) (hφ_norm : ‖φ‖ ≤ 1)
    {ϑ : ℕ → LinfT} (hϑ_inner : ∀ n, TauCeti.IsInnerMultiplier (ϑ n))
    (happrox : ∀ (n : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(TauCeti.toeplitz (ϑ n) (TauCeti.hardyBasis 0)).diskFunction z -
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ ≤ 2 * ‖z‖ ^ (n + 1))
    {ω : UnitAddCircle → ℂ} (hω : Integrable ω μT) :
    Tendsto (fun n : ℕ ↦
      ∫ t : UnitAddCircle,
        (((ϑ n : UnitAddCircle → ℂ) t) - ((φ : UnitAddCircle → ℂ) t)) * ω t ∂μT)
      atTop (𝓝 0) := by
  let Δ : ℕ → UnitAddCircle → ℂ := fun n t ↦
    ((ϑ n : UnitAddCircle → ℂ) t) - ((φ : UnitAddCircle → ℂ) t)
  have hφ_ae_le1 : ∀ᵐ t ∂μT, ‖(φ : UnitAddCircle → ℂ) t‖ ≤ 1 := by
    have hmeas : AEStronglyMeasurable (φ : UnitAddCircle → ℂ) μT :=
      (Lp.memLp φ).aestronglyMeasurable
    filter_upwards [ae_le_eLpNormEssSup (f := (φ : UnitAddCircle → ℂ)) (μ := μT)] with t ht
    have htop : (eLpNormEssSup (φ : UnitAddCircle → ℂ) μT).toReal ≤ 1 := by
      have h1 : ‖φ‖ = (eLpNormEssSup (φ : UnitAddCircle → ℂ) μT).toReal := by
        rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
      exact h1 ▸ hφ_norm
    have hne : eLpNormEssSup (φ : UnitAddCircle → ℂ) μT ≠ ∞ := by
      rw [← eLpNorm_exponent_top hmeas]
      exact Lp.eLpNorm_ne_top φ
    rw [← toReal_eNorm]
    exact (ENNReal.toReal_mono hne ht).trans htop
  have hΔ_meas (n : ℕ) : AEStronglyMeasurable (Δ n) μT :=
    (Lp.memLp (ϑ n)).aestronglyMeasurable.sub (Lp.memLp φ).aestronglyMeasurable
  have hΔ_le2 (n : ℕ) : ∀ᵐ t ∂μT, ‖Δ n t‖ ≤ 2 := by
    filter_upwards [(hϑ_inner n).ae_norm_eq_one, hφ_ae_le1] with t h1 h2
    dsimp [Δ]
    calc ‖((ϑ n : UnitAddCircle → ℂ) t) - ((φ : UnitAddCircle → ℂ) t)‖
        ≤ ‖(ϑ n : UnitAddCircle → ℂ) t‖ + ‖(φ : UnitAddCircle → ℂ) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hΔ_int_mul (n : ℕ) {g : UnitAddCircle → ℂ} (hg : Integrable g μT) :
      Integrable (fun t ↦ Δ n t * g t) μT :=
    (hg.norm.const_mul 2).mono' ((hΔ_meas n).mul hg.aestronglyMeasurable)
      ((hΔ_le2 n).mono fun t ht ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  let I : ℕ → Lp ℂ 1 μT → ℂ := fun n u ↦
    ∫ t : UnitAddCircle, Δ n t * (u : UnitAddCircle → ℂ) t ∂μT
  have hI_norm_sub (n : ℕ) (u v : Lp ℂ 1 μT) : ‖I n u - I n v‖ ≤ 2 * ‖u - v‖ := by
    dsimp [I]
    rw [← integral_sub (hΔ_int_mul n (L1.integrable_coeFn u))
      (hΔ_int_mul n (L1.integrable_coeFn v))]
    have hcongr : (fun t ↦ Δ n t * (u : UnitAddCircle → ℂ) t -
        Δ n t * (v : UnitAddCircle → ℂ) t) =ᵐ[μT]
        fun t ↦ Δ n t * ((u - v : Lp ℂ 1 μT) : UnitAddCircle → ℂ) t := by
      filter_upwards [Lp.coeFn_sub u v] with t ht
      rw [ht, Pi.sub_apply, mul_sub]
    rw [integral_congr_ae hcongr, L1.norm_eq_integral_norm, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hΔ_int_mul n (L1.integrable_coeFn (u - v))).norm
      ((L1.integrable_coeFn (u - v)).norm.const_mul 2)
      ((hΔ_le2 n).mono fun t ht ↦ ?_))
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hI_span : ∀ P ∈ Submodule.span ℂ (Set.range (fourierLp (T := 1) 1)),
      Tendsto (fun n : ℕ ↦ I n P) atTop (𝓝 0) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, rfl⟩
      have hfc_eq (n : ℕ) : I n (fourierLp (T := 1) 1 m) =
          fourierCoeff (ϑ n - φ : LinfT) (-m) := by
        dsimp only [I]
        rw [fourierCoeff]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_fourierLp (T := 1) 1 m, Lp.coeFn_sub (ϑ n) φ] with t hft hsub
        change Δ n t * ((fourierLp (T := 1) 1 m : Lp ℂ 1 μT) t) =
          fourier (T := 1) (- -m) t • ((ϑ n - φ : LinfT) t)
        rw [hft, hsub, Pi.sub_apply, neg_neg, smul_eq_mul, mul_comm]
      simp_rw [hfc_eq]
      by_cases hm : 0 ≤ -m
      · lift -m to ℕ using hm with k hk
        refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ ?_
        have h1 := hardyBasis_repr_toeplitz_sub_eq_zero hφ_alg
          (fun j ↦ (hϑ_inner j).mem_hardyMultiplierAlgebra) happrox
          (TauCeti.hardyBasis 0) hn
        have hsub_t :
            TauCeti.toeplitz (ϑ n) (TauCeti.hardyBasis 0) -
              TauCeti.toeplitz φ (TauCeti.hardyBasis 0) =
              TauCeti.toeplitz (ϑ n - φ) (TauCeti.hardyBasis 0) := by
          rw [map_sub, sub_apply]
        rw [hsub_t, TauCeti.hardyBasis_repr] at h1
        have hcoe := coe_toeplitz_hardyBasis_zero_ae
          (sub_mem (hϑ_inner n).mem_hardyMultiplierAlgebra hφ_alg)
        rwa [fourierCoeff_congr_ae hcoe] at h1
      · push Not at hm
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        exact ((TauCeti.mem_hardyMultiplierAlgebra_iff (ϑ n - φ)).mp
          (sub_mem (hϑ_inner n).mem_hardyMultiplierAlgebra hφ_alg) (-m) hm).symm
    | zero =>
      have hI0 (n : ℕ) : I n 0 = 0 := by
        dsimp only [I]
        have hae : (fun t ↦ Δ n t * ((0 : Lp ℂ 1 μT) : UnitAddCircle → ℂ) t) =ᵐ[μT]
            fun _ ↦ (0 : ℂ) := by
          filter_upwards [Lp.coeFn_zero ℂ 1 μT] with t ht
          rw [ht, Pi.zero_apply, mul_zero]
        rw [integral_congr_ae hae, integral_zero]
      simp [hI0]
    | add u v _ _ hu hv =>
      have h0 : (0 : ℂ) + 0 = 0 := add_zero 0
      refine (h0 ▸ hu.add hv).congr fun n ↦ ?_
      dsimp only [I]
      rw [← integral_add (hΔ_int_mul n (L1.integrable_coeFn u))
        (hΔ_int_mul n (L1.integrable_coeFn v))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u v] with t ht
      change Δ n t * (u t) + Δ n t * (v t) = Δ n t * ((u + v : Lp ℂ 1 μT) t)
      rw [ht, Pi.add_apply, mul_add]
    | smul c u _ hu =>
      have h0 : c * (0 : ℂ) = 0 := mul_zero c
      refine (h0 ▸ hu.const_mul c).congr fun n ↦ ?_
      dsimp only [I]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c u] with t ht
      change c * (Δ n t * (u t)) = Δ n t * ((c • u : Lp ℂ 1 μT) t)
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hMemW : MemLp ω 1 μT := memLp_one_iff_integrable.mpr hω
  let W : Lp ℂ 1 μT := hMemW.toLp ω
  have hIW (n : ℕ) : (∫ t : UnitAddCircle, Δ n t * ω t ∂μT) = I n W := by
    dsimp only [I, W]
    refine integral_congr_ae ?_
    filter_upwards [hMemW.coeFn_toLp] with t ht
    rw [ht]
  change Tendsto (fun n : ℕ ↦ ∫ t : UnitAddCircle, Δ n t * ω t ∂μT) atTop (𝓝 0)
  simp_rw [hIW]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hclosure : W ∈ closure (Submodule.span ℂ (Set.range (fourierLp (T := 1) 1)) :
      Set (Lp ℂ 1 μT)) := by
    change W ∈ (Submodule.span ℂ (Set.range (fourierLp (T := 1) 1))).topologicalClosure
    rw [span_fourierLp_closure_eq_top (T := 1) (p := 1) ENNReal.one_ne_top]
    exact Submodule.mem_top
  obtain ⟨P, hP_mem, hWP⟩ := Metric.mem_closure_iff.mp hclosure (ε / 4) (by positivity)
  have hWP_norm : ‖W - P‖ < ε / 4 := by simpa [dist_eq_norm] using hWP
  filter_upwards [(hI_span P hP_mem).eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with n hn
  rw [dist_zero_right] at hn ⊢
  linarith [norm_le_norm_sub_add (I n W) (I n P), hI_norm_sub n W P]

/-- **Power Convergence** (Proposition 2.3, Eq. (37)):
if $(\vartheta_n)$ are inner multipliers in $\mathcal{H}^\infty(\mathbb{T})$ and
$\phi \in \mathcal{H}^\infty(\mathbb{T})$ satisfies $\|\phi\|_\infty \le 1$ and
$\|(T_{\vartheta_n} e_0)(z) - (T_\phi e_0)(z)\| \le 2 \|z\|^{n+1}$ on $\mathbb{D}$, then for every
$G, H \in \mathcal{H}^2$,
$$\lim_{n \to \infty} \|T_{\vartheta_n} G - H\|_2^2 =
\|G\|_2^2 + \|H\|_2^2 - 2\mathrm{Re}\langle T_\phi G, H \rangle_{\mathcal{H}^2}.$$ -/
theorem tendsto_norm_sq_toeplitz_sub
    {φ : LinfT} (hφ_alg : φ ∈ TauCeti.hardyMultiplierAlgebra) (hφ_norm : ‖φ‖ ≤ 1)
    {ϑ : ℕ → LinfT} (hϑ_inner : ∀ n, TauCeti.IsInnerMultiplier (ϑ n))
    (happrox : ∀ (n : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(TauCeti.toeplitz (ϑ n) (TauCeti.hardyBasis 0)).diskFunction z -
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ ≤ 2 * ‖z‖ ^ (n + 1))
    (G H : TauCeti.HardySpace) :
    Tendsto (fun n : ℕ ↦ ‖TauCeti.toeplitz (ϑ n) G - H‖ ^ 2) atTop
      (𝓝 (‖G‖ ^ 2 + ‖H‖ ^ 2 - 2 * (⟪TauCeti.toeplitz φ G, H⟫_ℂ).re)) := by
  have hinner : Tendsto (fun n : ℕ ↦ ⟪TauCeti.toeplitz (ϑ n) G, H⟫_ℂ) atTop
      (𝓝 ⟪TauCeti.toeplitz φ G, H⟫_ℂ) := by
    have hsub := tendsto_inner_toeplitz_sub hφ_alg hφ_norm hϑ_inner happrox G H
    simpa only [inner_sub_left, sub_add_cancel, zero_add] using
      hsub.add (tendsto_const_nhds (x := ⟪TauCeti.toeplitz φ G, H⟫_ℂ))
  have hre : Tendsto (fun n : ℕ ↦ (⟪TauCeti.toeplitz (ϑ n) G, H⟫_ℂ).re) atTop
      (𝓝 (⟪TauCeti.toeplitz φ G, H⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hinner
  refine ((tendsto_const_nhds (x := ‖G‖ ^ 2 + ‖H‖ ^ 2)).sub (hre.const_mul 2)).congr fun n ↦ ?_
  rw [norm_sub_sq (𝕜 := ℂ),
    TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier (hϑ_inner n) G, RCLike.re_to_complex]
  ring

/-- **Proposition 2.3 (Carathéodory–Schur Real Origin-Preserving Finite Blaschke
Approximation and Power Convergence, Eqs. (34)–(37))**:
For every Schur multiplier $\phi \in \mathcal{H}^\infty(\mathbb{T})$
(`TauCeti.hardyMultiplierAlgebra`) with $\|\phi\|_\infty \le 1$ whose disk function
$T_\phi e_0 \in \mathcal{H}^2$ has real Taylor coefficients, there exist sequences of
real-symmetric finite Blaschke products $\Theta_n : \mathbb{C} \to \mathbb{C}$ and boundary inner
multipliers $\vartheta_n \in L^\infty(\mathbb{T})$ such that:
1. For each $n$, `IsRealFiniteBlaschkeApprox (Θ n) (ϑ n)` holds.
2. Quantitative disk bound: for all $n \in \mathbb{N}$ and $z \in \mathbb{D}$,
   $\|\Theta_n(z) - \phi(z)\| \le 2 \|z\|^{n+1}$.
3. Origin preservation (Eqs. (34), (36)): for all
   $n \in \mathbb{N}$, $\Theta_n(0) = \phi(0)$, and for all $G \in \mathcal{H}^2$,
   $(T_{\vartheta_n} G)(0) = (T_\phi G)(0)$.
4. Locally uniform convergence on $\mathbb{D}$ (Eq. (34)): $\Theta_n \to \phi$
   uniformly on every compact subset $K \subseteq \mathbb{D}$.
5. Vanishing low-order Taylor coefficients: for every $G \in \mathcal{H}^2$ and $k \le n$, the
   $k$-th Taylor coefficient of $T_{\vartheta_n} G - T_\phi G$ vanishes.
6. Weak-star convergence in $L^\infty(\mathbb{T})$ (Eq. (38)): for every
   $\omega \in L^1(\mathbb{T})$, $\int_{\mathbb{T}} (\vartheta_n - \phi) \omega \, d\mu \to 0$.
7. Weak convergence in $\mathcal{H}^2$ (Eq. (39)): for every $G, h \in \mathcal{H}^2$,
   $\langle T_{\vartheta_n} G - T_\phi G, h \rangle_{\mathcal{H}^2} \to 0$.
8. Power convergence (Eq. (37)): for every $G, H \in \mathcal{H}^2$,
   $\|T_{\vartheta_n} G - H\|_2^2 \to \|G\|_2^2 + \|H\|_2^2 -
   2\mathrm{Re}\langle T_\phi G, H \rangle_{\mathcal{H}^2}$. -/
theorem exists_real_finiteBlaschke_approx_origin
    {φ : LinfT} (hφ_alg : φ ∈ TauCeti.hardyMultiplierAlgebra) (hφ_norm : ‖φ‖ ≤ 1)
    (hφ_real : HasRealTaylorCoeffs (TauCeti.toeplitz φ (TauCeti.hardyBasis 0))) :
    ∃ (Θ : ℕ → ℂ → ℂ) (ϑ : ℕ → LinfT),
      (∀ n : ℕ, IsRealFiniteBlaschkeApprox (Θ n) (ϑ n)) ∧
      (∀ (n : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖Θ n z - (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ ≤
          2 * ‖z‖ ^ (n + 1)) ∧
      (∀ n : ℕ, Θ n 0 = (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0) ∧
      (∀ (G : TauCeti.HardySpace) (n : ℕ),
        (TauCeti.toeplitz (ϑ n) G).diskFunction 0 = (TauCeti.toeplitz φ G).diskFunction 0) ∧
      (∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        TendstoUniformlyOn Θ (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction atTop K) ∧
      (∀ (G : TauCeti.HardySpace) {n k : ℕ}, k ≤ n →
        TauCeti.hardyBasis.repr (TauCeti.toeplitz (ϑ n) G - TauCeti.toeplitz φ G) k = 0) ∧
      (∀ ⦃ω : UnitAddCircle → ℂ⦄, Integrable ω μT →
        Tendsto (fun n : ℕ ↦
          ∫ t : UnitAddCircle,
            (((ϑ n : UnitAddCircle → ℂ) t) - ((φ : UnitAddCircle → ℂ) t)) * ω t ∂μT)
          atTop (𝓝 0)) ∧
      (∀ (G h : TauCeti.HardySpace),
        Tendsto (fun n : ℕ ↦ ⟪TauCeti.toeplitz (ϑ n) G - TauCeti.toeplitz φ G, h⟫_ℂ)
          atTop (𝓝 0)) ∧
      (∀ (G H : TauCeti.HardySpace),
        Tendsto (fun n : ℕ ↦ ‖TauCeti.toeplitz (ϑ n) G - H‖ ^ 2) atTop
          (𝓝 (‖G‖ ^ 2 + ‖H‖ ^ 2 - 2 * (⟪TauCeti.toeplitz φ G, H⟫_ℂ).re))) := by
  let f : ℂ → ℂ := (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction
  have hf_schur : IsRealSchurOnDisk f :=
    ⟨(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).differentiableOn_diskFunction,
      fun z hz ↦ (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le hφ_alg hz).trans hφ_norm,
      (hasRealTaylorCoeffs_iff_diskFunction_conj _).mp hφ_real⟩
  have hstep (n : ℕ) := exists_schur_blaschke_step (n + 1) hf_schur
  let Θ : ℕ → ℂ → ℂ := fun n ↦ (hstep n).choose
  let hrem : ℕ → ℂ → ℂ := fun n ↦ (hstep n).choose_spec.choose
  have hΘ_spec (n : ℕ) := (hstep n).choose_spec.choose_spec
  have hex_ϑ (n : ℕ) : ∃ ϑ : LinfT, IsRealFiniteBlaschkeApprox (Θ n) ϑ :=
    exists_isRealFiniteBlaschkeApprox_of_analyticOnNhd
      (hΘ_spec n).1 (hΘ_spec n).2.1 (hΘ_spec n).2.2.1
  let ϑ : ℕ → LinfT := fun n ↦ (hex_ϑ n).choose
  have hϑ_approx (n : ℕ) : IsRealFiniteBlaschkeApprox (Θ n) (ϑ n) := (hex_ϑ n).choose_spec
  have hbound : ∀ (n : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Θ n z - f z‖ ≤ 2 * ‖z‖ ^ (n + 1) := by
    intro n z hz
    have hh_le : ‖hrem n z‖ ≤ 2 :=
      norm_le_of_differentiableOn_ball_of_norm_pow_mul_le (hΘ_spec n).2.2.2.1 (n := n + 1)
        (fun w hw ↦ by
          rw [← (hΘ_spec n).2.2.2.2 w hw]
          calc ‖Θ n w - f w‖
              ≤ ‖Θ n w‖ + ‖f w‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add
                ((hϑ_approx n).norm_le_one_on_closedBall w (ball_subset_closedBall hw))
                (hf_schur.norm_le_one w hw)
            _ = 2 := by norm_num)
        hz
    rw [(hΘ_spec n).2.2.2.2 z hz, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hh_le (pow_nonneg (norm_nonneg z) (n + 1))
  have hbound_disk : ∀ (n : ℕ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(TauCeti.toeplitz (ϑ n) (TauCeti.hardyBasis 0)).diskFunction z - f z‖ ≤
        2 * ‖z‖ ^ (n + 1) := by
    intro n z hz
    rw [(hϑ_approx n).diskFunction_toeplitz_hardyBasis_zero z hz]
    exact hbound n z hz
  have hΘ0 (n : ℕ) : Θ n 0 = f 0 := by
    have h0 := hbound n 0 (mem_ball_self zero_lt_one)
    rw [norm_zero, zero_pow (by positivity), mul_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  have hTG0 (G : TauCeti.HardySpace) (n : ℕ) :
      (TauCeti.toeplitz (ϑ n) G).diskFunction 0 = (TauCeti.toeplitz φ G).diskFunction 0 := by
    rw [(hϑ_approx n).diskFunction_toeplitz_apply G (mem_ball_self zero_lt_one), hΘ0 n,
      TauCeti.diskFunction_toeplitz_apply hφ_alg G (by simp)]
  have hunif : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
      TendstoUniformlyOn Θ f atTop K := by
    intro K hK_comp hK_sub
    have hK0_comp : IsCompact (K ∪ {0}) := hK_comp.union isCompact_singleton
    have hK0_sub : K ∪ {0} ⊆ Metric.ball (0 : ℂ) 1 :=
      union_subset hK_sub (singleton_subset_iff.mpr (mem_ball_self zero_lt_one))
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
      hK0_comp.exists_isMaxOn ⟨0, Or.inr rfl⟩ continuous_norm.continuousOn
    let r : ℝ := ‖z₀‖
    have hr0 : 0 ≤ r := norm_nonneg z₀
    have hr1 : r < 1 := mem_ball_zero_iff.mp (hK0_sub hz₀_mem)
    have hr_lim : Tendsto (fun n : ℕ ↦ 2 * r ^ (n + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_add_atTop_nat 1)).const_mul 2
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hr_lim.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_eq_norm']
    have hzr : ‖z‖ ≤ r := hz₀_max (Or.inl hz)
    calc ‖Θ n z - f z‖
        ≤ 2 * ‖z‖ ^ (n + 1) := hbound n z (hK_sub hz)
      _ ≤ 2 * r ^ (n + 1) := by gcongr
      _ < ε := hn
  exact ⟨Θ, ϑ, hϑ_approx, hbound, hΘ0, hTG0, hunif,
    fun G {_ _} hk ↦ hardyBasis_repr_toeplitz_sub_eq_zero hφ_alg
      (fun m ↦ (hϑ_approx m).mem_hardyMultiplierAlgebra) hbound_disk G hk,
    fun {_} hω ↦ tendsto_integral_mul_sub_of_integrable hφ_alg hφ_norm
      (fun m ↦ (hϑ_approx m).isInnerMultiplier) hbound_disk hω,
    fun G h ↦ tendsto_inner_toeplitz_sub hφ_alg hφ_norm
      (fun m ↦ (hϑ_approx m).isInnerMultiplier) hbound_disk G h,
    fun G H ↦ tendsto_norm_sq_toeplitz_sub hφ_alg hφ_norm
      (fun m ↦ (hϑ_approx m).isInnerMultiplier) hbound_disk G H⟩

end Papers.arxiv_2609_15977

end
