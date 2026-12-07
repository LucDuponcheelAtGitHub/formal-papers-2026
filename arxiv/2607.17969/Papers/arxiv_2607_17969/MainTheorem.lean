module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A multiplicity theorem for
   a class of nonlocal elliptic equations involving even nonlinearities", arXiv:2607.17969,
   https://arxiv.org/abs/2607.17969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17969.EnergyPS
public import Papers.arxiv_2607_17969.StrictMinimax

import PaperLib.Analysis.CalculusOfVariations.RicceriThreeCritical
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Module.DoubleDual

/-!
# Main Multiplicity Theorem, Non-Vacuity Witness, and Primitive-Oscillation Counterexample

This module completes the formalization of Biagio Ricceri,
*"A multiplicity theorem for a class of nonlocal elliptic equations involving even nonlinearities"*
(`arXiv:2607.17969`), proving Theorem 1 (`even.tex` lines 58–75 and 166–180) together with a
non-degenerate one-dimensional witness and a counterexample showing why the small-oscillation
condition in Theorem 1 must be imposed on the primitive `G(x, t) = \int_0^t g(x, s)\,ds` rather
than on `g(x, t)` itself.

## Main declarations

* `exists_three_weakSolutions_mul_add`: Theorem 1 of `arXiv:2607.17969` (`even.tex` lines 58–75),
  establishing that for every sufficiently large `\mu > 0` there exists `\epsilon_\mu^* > 0` such
  that for every `g \in \mathcal{A}` whose primitive `G` has integrated oscillation
  `\int_\Omega (\sup_{t \in \mathbb{R}} G(x, t) - \inf_{t \in \mathbb{R}} G(x, t))\,dx <
  \epsilon_\mu^*`, there exist a nonempty open interval `A \subseteq \mathbb{R}` and a radius
  `\rho > 0` such that for every `\lambda \in A` the nonlocal Dirichlet problem admits at least
  three distinct weak solutions in `H^1_0(\Omega)` of norm `< \rho`.
* `exists_nonlocal_three_weakSolutions_witness`: concrete non-degenerate instantiation on
  `\Omega = (0, 1) \subset \mathbb{R}` verifying joint satisfiability of all hypotheses of
  Theorem 1.
* `exists_counterexample_literal_g_oscillation`: concrete instantiation on
  `\Omega = (0, 1) \subset \mathbb{R}` showing that the literal lowercase-`g` oscillation bound
  printed on `even.tex` line 72 allows `g(x, t) = 1`, for which the perturbation functional
  `\varphi(u) = -\int_\Omega G(x, u(x))\,dx` is unbounded above and below on `H^1_0(\Omega)`.

## Source correspondence

* `even.tex` lines 58–75 and 166–180: `exists_three_weakSolutions_mul_add` (Theorem 1).

## Formalization Notes

* In `even.tex` line 72, Theorem 1 prints `\int_\Omega \sup_{t \in \mathbf{R}} g(x, t)\,dx -
  \int_\Omega \inf_{t \in \mathbf{R}} g(x, t)\,dx < \epsilon_\mu^*` with lowercase `g` instead of
  uppercase `G(x, t) = \int_0^t g(x, s)\,ds` as used in the proof (`even.tex` lines 169–176).
  Taking `g(x, t) = 1` gives zero lowercase-`g` oscillation while `\varphi(u) = -\int_\Omega G(x,
  u(x))\,dx` is unbounded (`exists_counterexample_literal_g_oscillation`). We state Theorem 1 with
  the primitive `G` matching `even.tex` line 169.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17969

open MeasureTheory TopologicalSpace Filter Set
open scoped InnerProductSpace ENNReal NNReal Topology Distributions

/-! ### Helper lemmas for Theorem 1 (`even.tex` lines 166–180) -/

section MainTheorem

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private lemma inClassA_neg {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f) :
    InClassA n Omega (fun x t ↦ -f x t) := by
  obtain ⟨hf_meas, hf_cont⟩ := (isCaratheodoryOn_def Omega f).mp hf.isCaratheodoryOn
  have hcar : IsCaratheodoryOn Omega (fun x t ↦ -f x t) :=
    (isCaratheodoryOn_def Omega _).mpr ⟨fun t ↦ (hf_meas t).neg, hf_cont.mono fun x hx ↦ hx.neg⟩
  by_cases hn2 : 2 ≤ n
  · obtain ⟨_, q, C, hq0, hqn, hC, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
    exact (inClassA_iff_of_two_le hn2 Omega _).mpr
      ⟨hcar, q, C, hq0, hqn, hC, hbound.mono fun x hx t ↦ by simpa [abs_neg] using hx t⟩
  · obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (not_le.mp hn2) Omega f).mp hf
    exact (inClassA_iff_of_lt_two (not_le.mp hn2) Omega _).mpr
      ⟨hcar, fun r hr ↦ let ⟨h, hint, hb⟩ := hprof r hr
        ⟨h, hint, hb.mono fun x hx t ht ↦ by simpa [abs_neg] using hx t ht⟩⟩

private lemma nemytskiiPotential_neg_fn {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : DirichletH10 Omega) :
    nemytskiiPotential (fun x t ↦ -f x t) u = -nemytskiiPotential f u := by
  simp only [nemytskiiPotential_def, primitive_def, intervalIntegral.integral_neg, integral_neg]

private lemma primitiveScalar_affine_add_mul {γ : ℝ → ℝ} (hγ_cont : Continuous γ)
    (lam c S : ℝ) :
    primitiveScalar (fun s : ℝ ↦ lam + c * γ s) S = lam * S + c * gammaPrim γ S := by
  rw [primitiveScalar_def, gammaPrim_def,
    intervalIntegral.integral_add intervalIntegrable_const
      ((hγ_cont.intervalIntegrable 0 S).const_mul c),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero,
    mul_comm S lam]

private lemma auxP_sub_nemytskii_eq_energyPhi_sub
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (α : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (μ : ℝ)
    (u : DirichletH10 Omega) (lam : ℝ) :
    auxP Omega α f γ μ 1 u lam - nemytskiiPotential g u =
      energyPhi Omega (fun s : ℝ ↦ lam + μ * α lam * γ s) f g u - μ * α lam := by
  rw [auxP_def, energyPhi_def, energyJ_def,
    primitiveScalar_affine_add_mul hγ_cont lam (μ * α lam), nemytskiiPotential_def]
  ring

private lemma convexOn_subgradient_zero_le {α : ℝ → ℝ} (hconv : ConvexOn ℝ univ α)
    (hdiff : Differentiable ℝ α) (hderiv0 : deriv α 0 = 0) (lam : ℝ) :
    α 0 ≤ α lam := by
  have hcomp : HasDerivAt (α ∘ fun t : ℝ ↦ t * lam) (deriv α (0 * lam) * (1 * lam)) 0 :=
    (hdiff (0 * lam)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const lam)
  simp only [Function.comp_def, zero_mul, hderiv0] at hcomp
  have hline : HasDerivAt (fun t : ℝ ↦ α (t * lam)) 0 0 := hcomp
  have hslope := hline.tendsto_slope_zero_right
  have hev : ∀ᶠ c : ℝ in nhdsWithin 0 (Ioi 0),
      c⁻¹ • (α ((0 + c) * lam) - α (0 * lam)) ≤ α lam - α 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
    rw [smul_eq_mul, zero_add, zero_mul, inv_mul_le_iff₀ hc.1]
    have hsec := hconv.2 (mem_univ (0 : ℝ)) (mem_univ lam) (sub_nonneg.mpr hc.2.le) hc.1.le
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hsec
    linarith
  have hle : (0 : ℝ) ≤ α lam - α 0 := le_of_tendsto hslope hev
  linarith

private lemma nemytskiiPotential_bounds
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hg : InClassA n Omega g)
    {epsStar : ℝ} (heps : 0 < epsStar)
    (hg_osc :
      (∫⁻ x in Omega, ⨆ t : ℝ, ENNReal.ofReal (primitive g x t)) +
        (∫⁻ x in Omega, ⨆ t : ℝ, ENNReal.ofReal (-primitive g x t)) <
        ENNReal.ofReal epsStar) :
    let φ : DirichletH10 Omega → ℝ := fun u ↦ nemytskiiPotential g u
    BddAbove (range φ) ∧ BddBelow (range φ) ∧
      sSup (range φ) - sInf (range φ) < epsStar := by
  intro φ
  set I_pos : ℝ≥0∞ := ∫⁻ x in Omega, ⨆ t : ℝ, ENNReal.ofReal (primitive g x t)
  set I_neg : ℝ≥0∞ := ∫⁻ x in Omega, ⨆ t : ℝ, ENNReal.ofReal (-primitive g x t)
  have hsum_lt_top : I_pos + I_neg < ⊤ := hg_osc.trans_le le_top
  have hpos_ne_top : I_pos ≠ ⊤ := (lt_of_le_of_lt le_self_add hsum_lt_top).ne
  have hneg_ne_top : I_neg ≠ ⊤ := (lt_of_le_of_lt le_add_self hsum_lt_top).ne
  have hpos_part_le : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}
      (_hh : IntegrableOn h Omega volume)
      (S : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
      (hS : ∀ x, ENNReal.ofReal (h x) ≤ S x)
      (hS_ne_top : (∫⁻ x in Omega, S x) ≠ ⊤),
      (∫ x in Omega, h x) ≤ (∫⁻ x in Omega, S x).toReal := by
    intro h hh S hS hS_ne_top
    have hh_pos_int : IntegrableOn (fun x ↦ max (h x) 0) Omega volume :=
      Integrable.pos_part hh
    have hle_pos : (∫ x in Omega, h x) ≤ ∫ x in Omega, max (h x) 0 :=
      setIntegral_mono_ae_restrict hh hh_pos_int
        (ae_of_all _ fun x ↦ le_max_left (h x) 0)
    have hofReal_int :
        ENNReal.ofReal (∫ x in Omega, max (h x) 0) =
          ∫⁻ x in Omega, ENNReal.ofReal (max (h x) 0) :=
      ofReal_integral_eq_lintegral_ofReal hh_pos_int (ae_of_all _ fun x ↦ le_max_right _ 0)
    have hlint_le :
        (∫⁻ x in Omega, ENNReal.ofReal (max (h x) 0)) ≤ ∫⁻ x in Omega, S x := by
      refine lintegral_mono fun x ↦ ?_
      rcases le_total (h x) 0 with hx | hx
      · rw [max_eq_right hx, ENNReal.ofReal_zero]
        exact zero_le
      · rw [max_eq_left hx]
        exact hS x
    have htoReal_le :
        (ENNReal.ofReal (∫ x in Omega, max (h x) 0)).toReal ≤ (∫⁻ x in Omega, S x).toReal :=
      ENNReal.toReal_mono hS_ne_top (hofReal_int.le.trans hlint_le)
    have hint_nonneg : 0 ≤ ∫ x in Omega, max (h x) 0 :=
      integral_nonneg fun x ↦ le_max_right _ 0
    rw [ENNReal.toReal_ofReal hint_nonneg] at htoReal_le
    exact hle_pos.trans htoReal_le
  have hpoint : ∀ u : DirichletH10 Omega, -I_neg.toReal ≤ φ u ∧ φ u ≤ I_pos.toReal := by
    intro u
    have hle_sup : φ u ≤ I_pos.toReal := by
      dsimp only [φ]
      rw [nemytskiiPotential_def]
      exact hpos_part_le (integrableOn_primitive_valLp hg u)
        (fun x ↦ ⨆ t : ℝ, ENNReal.ofReal (primitive g x t))
        (fun x ↦ le_iSup (fun t : ℝ ↦ ENNReal.ofReal (primitive g x t)) _)
        hpos_ne_top
    have hge_inf : -I_neg.toReal ≤ φ u := by
      dsimp only [φ]
      rw [nemytskiiPotential_def]
      have hneg_le : (∫ x in Omega, -primitive g x (DirichletH10.valLp u x)) ≤ I_neg.toReal :=
        hpos_part_le (integrableOn_primitive_valLp hg u).neg
          (fun x ↦ ⨆ t : ℝ, ENNReal.ofReal (-primitive g x t))
          (fun x ↦ le_iSup (fun t : ℝ ↦ ENNReal.ofReal (-primitive g x t)) _)
          hneg_ne_top
      rw [integral_neg] at hneg_le
      linarith
    exact ⟨hge_inf, hle_sup⟩
  have hbdd_above : BddAbove (range φ) := ⟨I_pos.toReal, by rintro _ ⟨u, rfl⟩; exact (hpoint u).2⟩
  have hbdd_below : BddBelow (range φ) := ⟨-I_neg.toReal, by rintro _ ⟨u, rfl⟩; exact (hpoint u).1⟩
  have hsup_le : sSup (range φ) ≤ I_pos.toReal :=
    csSup_le (range_nonempty φ) (by rintro _ ⟨u, rfl⟩; exact (hpoint u).2)
  have hinf_ge : -I_neg.toReal ≤ sInf (range φ) :=
    le_csInf (range_nonempty φ) (by rintro _ ⟨u, rfl⟩; exact (hpoint u).1)
  have hsum_lt : (I_pos + I_neg).toReal < epsStar := by
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hg_osc
    rwa [ENNReal.toReal_ofReal heps.le] at hlt
  rw [ENNReal.toReal_add hpos_ne_top hneg_ne_top] at hsum_lt
  exact ⟨hbdd_above, hbdd_below, by linarith⟩

/-- **Theorem 1 of `arXiv:2607.17969` (`even.tex` lines 58–75 and 166–180).**
Let `\Omega \subset \mathbb{R}^n` (`n \ge 1`) be a nonempty bounded open domain, let
`\alpha : \mathbb{R} \to \mathbb{R}` be differentiable and strictly convex with
`\lim_{|\lambda| \to +\infty} \alpha(\lambda) = +\infty`, `\alpha(0) > 0`, `\alpha'(0) = 0`, and
`\alpha'(\mathbb{R}) = \mathbb{R}`, let `f \in \mathcal{A}` satisfy (a)–(c), and let
`\gamma : \mathbb{R} \to \mathbb{R}` be continuous, odd, vanishing only at `0`, with
`\gamma(1) > 0`, satisfying (d). Then for every `\mu > \frac{1}{2 \alpha(0) \eta^*}`, there exists
`\epsilon_\mu^* > 0` such that for every `g \in \mathcal{A}` whose primitive `G(x, t) =
\int_0^t g(x, s)\,ds` has integrated oscillation
`\int_\Omega \sup_{t \in \mathbb{R}} G(x, t)\,dx - \int_\Omega \inf_{t \in \mathbb{R}} G(x, t)\,dx <
\epsilon_\mu^*`, there exist a nonempty open interval `(a, b) \subseteq \mathbb{R}` and a radius
`\rho > 0` such that for every `\lambda \in (a, b)` the nonlocal Dirichlet problem
`-\Delta u = (\lambda + \mu \alpha(\lambda) \gamma(\int_\Omega F(x, u(x))\,dx)) f(x, u) + g(x, u)`
in `\Omega`, `u = 0` on `\partial\Omega`, admits at least three distinct weak solutions in
`H^1_0(\Omega)` of norm `< \rho`. -/
theorem exists_three_weakSolutions_mul_add
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {α : ℝ → ℝ} (hstrict : StrictConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hα_coc : Tendsto α (cocompact ℝ) atTop)
    (hα0_pos : 0 < α 0) (hderiv0 : deriv α 0 = 0) (hsurj : Function.Surjective (deriv α))
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (heven : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
      ∀ t : ℝ, f x (-t) = f x t)
    (hpos_meas : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
      {x : EuclideanSpace ℝ (Fin n) | ∃ t : ℝ, f x t ≠ 0})
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1)
    (hγ_limsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤) :
    ∀ μ : ℝ, 1 / (2 * ENNReal.ofReal (α 0) * etaStar Omega f γ) < ENNReal.ofReal μ →
      ∃ epsStar : ℝ, 0 < epsStar ∧
        ∀ g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ, InClassA n Omega g →
          (∫⁻ x in Omega, ⨆ t : ℝ, ENNReal.ofReal (primitive g x t)) +
            (∫⁻ x in Omega, ⨆ t : ℝ, ENNReal.ofReal (-primitive g x t)) <
            ENNReal.ofReal epsStar →
          ∃ a b ρ : ℝ, a < b ∧ 0 < ρ ∧
            ∀ lam ∈ Ioo a b, ∃ u₁ u₂ u₃ : DirichletH10 Omega,
              u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
              ‖u₁‖ < ρ ∧ ‖u₂‖ < ρ ∧ ‖u₃‖ < ρ ∧
              IsWeakSolution Omega (fun s : ℝ ↦ lam + μ * α lam * γ s) f g u₁ ∧
              IsWeakSolution Omega (fun s : ℝ ↦ lam + μ * α lam * γ s) f g u₂ ∧
              IsWeakSolution Omega (fun s : ℝ ↦ lam + μ * α lam * γ s) f g u₃ := by
  intro μ hμ_gt
  have hμ_pos : 0 < μ := ENNReal.ofReal_pos.mp (pos_of_gt hμ_gt)
  let P : DirichletH10 Omega → ℝ → ℝ := auxP Omega α f γ μ 1
  have hwlsc_P : ∀ lam : ℝ,
      TauCeti.IsWeakSeqLowerSemicontinuous (fun u : DirichletH10 Omega ↦ (P u lam : EReal)) := by
    intro lam
    let Qlam : ℝ → ℝ := fun s ↦ lam + μ * α lam * γ s
    have hQlam_cont : Continuous Qlam := by dsimp [Qlam]; fun_prop
    have heq_fn : (fun u : DirichletH10 Omega ↦ P u lam) =
        fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - (energyJ Omega Qlam f (fun _ _ ↦ 0) u + μ * α lam) := by
      ext u
      have h0 := auxP_sub_nemytskii_eq_energyPhi_sub α f (fun _ _ ↦ 0) hγ_cont μ u lam
      have hg0 : nemytskiiPotential (fun _ _ ↦ (0 : ℝ)) u = 0 := by
        simp [nemytskiiPotential_def, primitive_def]
      rw [hg0, sub_zero, energyPhi_def] at h0
      dsimp only [P, Qlam]
      linarith
    simp_rw [congrFun heq_fn]
    refine isWeakSeqLowerSemicontinuous_half_norm_sq_sub fun {uSeq} {u} hw ↦ ?_
    have hcar0 : IsCaratheodoryOn Omega (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) ↦ (0 : ℝ)) :=
      (isCaratheodoryOn_def Omega _).mpr
        ⟨fun _ ↦ measurable_const, ae_of_all _ fun _ ↦ continuous_const⟩
    exact (tendsto_energyJ_of_weaklyConvergent hQlam_cont hf (by
      by_cases hn2 : 2 ≤ n
      · exact (inClassA_iff_of_two_le hn2 Omega _).mpr
          ⟨hcar0, 1, 0, zero_lt_one,
            fun hn ↦ by
              have hsub : (0 : ℝ) < (n : ℝ) - 2 := by exact_mod_cast Nat.sub_pos_of_lt hn
              exact (one_lt_div hsub).mpr (by linarith),
            le_rfl, ae_of_all _ fun _ _ ↦ by simp⟩
      · exact (inClassA_iff_of_lt_two (not_le.mp hn2) Omega _).mpr
          ⟨hcar0, fun _ _ ↦ ⟨0, integrableOn_zero, ae_of_all _ fun _ _ ↦ by simp⟩⟩) hw).add_const _
  have hstrict_P :
      (⨆ lam : ℝ, ⨅ u : DirichletH10 Omega, P u lam) <
        ⨅ u : DirichletH10 Omega, ⨆ lam : ℝ, P u lam :=
    strict_minimax_auxP Omega hOmega hstrict hdiff hα_coc hα0_pos hderiv0 hsurj hf heven
      hpos_meas hsubquad hγ_cont hγ_odd hγ_zero hγ_pos1 hγ_limsup hμ_gt zero_lt_one
      hwlsc_P
  let epsStar : ℝ :=
    (⨅ u : DirichletH10 Omega, ⨆ lam : ℝ, P u lam) -
      (⨆ lam : ℝ, ⨅ u : DirichletH10 Omega, P u lam)
  have heps_pos : 0 < epsStar := sub_pos.mpr hstrict_P
  refine ⟨epsStar, heps_pos, ?_⟩
  intro g hg hg_osc
  let φ : DirichletH10 Omega → ℝ := fun u ↦ nemytskiiPotential g u
  obtain ⟨hφ_above, hφ_below, hφ_osc⟩ :=
    nemytskiiPotential_bounds hg heps_pos hg_osc
  have hP_x : ∀ lam : ℝ, BddBelow (range fun u : DirichletH10 Omega ↦ P u lam) :=
    bddBelow_range_auxP_u Omega hOmega hstrict.convexOn hdiff hα0_pos hderiv0 hf
      hsubquad hγ_cont hγ_odd hγ_limsup hμ_pos 1
  have hP_lam : ∀ u : DirichletH10 Omega, BddAbove (range fun lam : ℝ ↦ P u lam) :=
    bddAbove_range_auxP_lam Omega hstrict hdiff hsurj f hγ_cont hγ_odd hγ_zero hγ_pos1 hμ_pos
      zero_lt_one
  have hP_inf : BddAbove (range fun lam : ℝ ↦ ⨅ u : DirichletH10 Omega, P u lam) :=
    bddAbove_range_iInf_auxP Omega hOmega hstrict hdiff hsurj hα0_pos hderiv0 hf
      hsubquad hγ_cont hγ_odd hγ_zero hγ_pos1 hγ_limsup hμ_pos zero_lt_one
  have hP_sup : BddBelow (range fun u : DirichletH10 Omega ↦ ⨆ lam : ℝ, P u lam) :=
    bddBelow_range_iSup_auxP Omega hOmega hstrict hdiff hsurj hα0_pos hderiv0 hf
      hsubquad hγ_cont hγ_odd hγ_zero hγ_pos1 hγ_limsup hμ_pos zero_lt_one
  have hstrict_sub :
      (⨆ lam : ℝ, ⨅ u : DirichletH10 Omega, (P u lam - φ u)) <
        ⨅ u : DirichletH10 Omega, ⨆ lam : ℝ, (P u lam - φ u) :=
    CalculusOfVariations.strict_minimax_sub_of_osc_lt hP_x hP_lam hP_inf hP_sup hφ_above hφ_below
      hφ_osc
  let h : DirichletH10 Omega → ℝ → ℝ := fun u lam ↦ P u lam - φ u
  have hconc : ∀ u : DirichletH10 Omega, ConcaveOn ℝ univ (fun lam : ℝ ↦ h u lam) := by
    intro u
    refine (concaveOn_auxP_lam Omega hstrict.convexOn f hγ_cont hγ_odd hγ_zero hγ_pos1 hμ_pos
      zero_lt_one u).sub ?_
    refine ⟨convex_univ, fun _ _ _ _ a' b' _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : φ u = a' * φ u + b' * φ u := by
      calc
        φ u = 1 * φ u := (one_mul _).symm
        _ = (a' + b') * φ u := by rw [hab]
        _ = a' * φ u + b' * φ u := by ring
    exact hlin.le
  have hcont_lam : ∀ u : DirichletH10 Omega, ContinuousOn (fun lam : ℝ ↦ h u lam) univ := by
    intro u
    exact ((continuous_auxP_lam Omega hdiff.continuous f γ μ 1 u).sub continuous_const).continuousOn
  have hdiff_h : ∀ lam ∈ (univ : Set ℝ), ContDiff ℝ 1 (fun u : DirichletH10 Omega ↦ h u lam) := by
    intro lam _
    let Qlam : ℝ → ℝ := fun s ↦ lam + μ * α lam * γ s
    have hQlam_cont : Continuous Qlam := by dsimp [Qlam]; fun_prop
    have heq_fn : (fun u : DirichletH10 Omega ↦ h u lam) =
        fun u ↦ energyPhi Omega Qlam f g u - μ * α lam :=
      funext fun u ↦ auxP_sub_nemytskii_eq_energyPhi_sub α f g hγ_cont μ u lam
    rw [heq_fn]
    exact (contDiff_energyPhi hQlam_cont hf hg).sub contDiff_const
  have hwlsc_h : ∀ lam ∈ (univ : Set ℝ),
      TauCeti.IsWeakSeqLowerSemicontinuous (fun u : DirichletH10 Omega ↦ (h u lam : EReal)) := by
    intro lam _
    let Qlam : ℝ → ℝ := fun s ↦ lam + μ * α lam * γ s
    have hQlam_cont : Continuous Qlam := by dsimp [Qlam]; fun_prop
    have heq_fn : (fun u : DirichletH10 Omega ↦ h u lam) =
        fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - (energyJ Omega Qlam f g u + μ * α lam) := by
      ext u
      have h0 := auxP_sub_nemytskii_eq_energyPhi_sub α f g hγ_cont μ u lam
      rw [energyPhi_def] at h0
      dsimp only [h, P, φ, Qlam]
      linarith
    simp_rw [congrFun heq_fn]
    refine isWeakSeqLowerSemicontinuous_half_norm_sq_sub fun {uSeq} {u} hw ↦ ?_
    exact (tendsto_energyJ_of_weaklyConvergent hQlam_cont hf hg hw).add_const _
  have ⟨Mφ, hMφ⟩ := hφ_above
  have hcoerc_h : ∀ lam ∈ (univ : Set ℝ),
      TauCeti.IsNormCoercive (fun u : DirichletH10 Omega ↦ (h u lam : EReal)) := by
    intro lam _
    have hcoerc_P := isNormCoercive_auxP Omega hOmega hstrict.convexOn hdiff hα0_pos hderiv0 hf
      hsubquad hγ_cont hγ_odd hγ_limsup hμ_pos 1 lam
    rw [TauCeti.isNormCoercive_iff] at hcoerc_P ⊢
    intro t
    refine (hcoerc_P (t + Mφ)).subset fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hu ⊢
    have hφu : φ u ≤ Mφ := hMφ (mem_range_self u)
    dsimp only [h] at hu
    linarith
  have hps_h : ∀ lam ∈ (univ : Set ℝ),
      TauCeti.IsPalaisSmale (fun u : DirichletH10 Omega ↦ h u lam) := by
    intro lam _
    let Qlam : ℝ → ℝ := fun s ↦ lam + μ * α lam * γ s
    have hQlam_cont : Continuous Qlam := by dsimp [Qlam]; fun_prop
    let Jlam : DirichletH10 Omega → ℝ := fun u ↦ energyJ Omega Qlam f g u + μ * α lam
    have heq_fn : (fun u : DirichletH10 Omega ↦ h u lam) =
        fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - Jlam u := by
      ext u
      have h0 := auxP_sub_nemytskii_eq_energyPhi_sub α f g hγ_cont μ u lam
      rw [energyPhi_def] at h0
      dsimp only [h, P, φ, Jlam, Qlam]
      linarith
    rw [heq_fn]
    refine isPalaisSmale_half_norm_sq_sub ((contDiff_energyJ hQlam_cont hf hg).add contDiff_const)
      ?_ (fun {uSeq} {u} hw ↦ ?_)
    · simp_rw [← congrFun heq_fn]
      exact hcoerc_h lam (mem_univ lam)
    · have hfderiv_eq : ∀ w : DirichletH10 Omega,
          fderiv ℝ Jlam w = fderiv ℝ (energyJ Omega Qlam f g) w := fun w ↦ by
        dsimp only [Jlam]
        exact fderiv_add_const _
      simp_rw [hfderiv_eq]
      exact tendsto_fderiv_energyJ_of_weaklyConvergent hQlam_cont hf hg hw
  have hbdd_ball : ∀ lam ∈ (univ : Set ℝ), ∀ r : ℝ,
      BddAbove ((fun u : DirichletH10 Omega ↦ h u lam) '' Metric.closedBall 0 r) := by
    intro lam _ r
    obtain ⟨Mf_pos, hMf_pos⟩ := bddAbove_nemytskiiPotential_closedBall hf r
    obtain ⟨Mf_neg, hMf_neg⟩ := bddAbove_nemytskiiPotential_closedBall (inClassA_neg hf) r
    obtain ⟨Mg_neg, hMg_neg⟩ := bddAbove_nemytskiiPotential_closedBall (inClassA_neg hg) r
    have hα_nn : 0 ≤ α lam :=
      hα0_pos.le.trans (convexOn_subgradient_zero_le hstrict.convexOn hdiff hderiv0 lam)
    let R₀ : ℝ := max r 0
    refine ⟨(1 / 2 : ℝ) * R₀ ^ 2 + |lam| * max (max Mf_pos Mf_neg) 0 + Mg_neg, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ ≤ R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      exact hu.trans (le_max_left _ _)
    have h1 : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * R₀ ^ 2 := by
      gcongr
    have hIf_abs : |nemytskiiPotential f u| ≤ max (max Mf_pos Mf_neg) 0 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hle : -nemytskiiPotential f u ≤ Mf_neg := by
          rw [← nemytskiiPotential_neg_fn]
          exact hMf_neg (mem_image_of_mem _ hu)
        linarith [(le_max_right Mf_pos Mf_neg).trans (le_max_left _ (0 : ℝ))]
      · exact (hMf_pos (mem_image_of_mem _ hu)).trans
          ((le_max_left Mf_pos Mf_neg).trans (le_max_left _ (0 : ℝ)))
    have h2 : -lam * nemytskiiPotential f u ≤ |lam| * max (max Mf_pos Mf_neg) 0 := by
      calc
        -lam * nemytskiiPotential f u ≤ |-lam * nemytskiiPotential f u| := le_abs_self _
        _ = |lam| * |nemytskiiPotential f u| := by rw [abs_mul, abs_neg]
        _ ≤ |lam| * max (max Mf_pos Mf_neg) 0 :=
            mul_le_mul_of_nonneg_left hIf_abs (abs_nonneg lam)
    have hgamma_nn : 0 ≤ gammaPrim γ (nemytskiiPotential f u) :=
      gammaPrim_nonneg hγ_cont hγ_odd hγ_zero hγ_pos1 _
    have h3 : -(μ * α lam * (gammaPrim γ (nemytskiiPotential f u) + 1)) ≤ 0 := by
      have : 0 ≤ μ * α lam * (gammaPrim γ (nemytskiiPotential f u) + 1) := by positivity
      linarith
    have h4 : -nemytskiiPotential g u ≤ Mg_neg := by
      rw [← nemytskiiPotential_neg_fn]
      exact hMg_neg (mem_image_of_mem _ hu)
    have heq : h u lam =
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + (-lam * nemytskiiPotential f u) +
          (-(μ * α lam * (gammaPrim γ (nemytskiiPotential f u) + 1))) +
          (-nemytskiiPotential g u) := by
      dsimp only [h, P, φ]
      rw [auxP_def, ← nemytskiiPotential_def]
      ring
    dsimp only
    rw [heq]
    linarith
  have hbdd_x_above : ∀ u : DirichletH10 Omega,
      BddAbove (range fun lam : (univ : Set ℝ) ↦ h u lam) := by
    intro u
    have hr : (range fun lam : (univ : Set ℝ) ↦ h u lam) = range fun lam : ℝ ↦ h u lam := by
      ext y; simp
    rw [hr]
    exact CalculusOfVariations.bddAbove_range_sub φ u (hP_lam u)
  have hbdd_inf_above :
      BddAbove (range fun lam : (univ : Set ℝ) ↦ ⨅ u : DirichletH10 Omega, h u lam) := by
    have hr : (range fun lam : (univ : Set ℝ) ↦ ⨅ u : DirichletH10 Omega, h u lam) =
        range fun lam : ℝ ↦ ⨅ u : DirichletH10 Omega, h u lam := by
      ext y; simp
    rw [hr]
    exact CalculusOfVariations.bddAbove_range_iInf_sub hP_x hP_inf hφ_above hφ_below
  have hbdd_sup_below :
      BddBelow (range fun u : DirichletH10 Omega ↦ ⨆ lam : (univ : Set ℝ), h u lam) := by
    have heq : (fun u : DirichletH10 Omega ↦ ⨆ lam : (univ : Set ℝ), h u lam) =
        fun u ↦ ⨆ lam : ℝ, h u lam := by
      ext u
      exact (Equiv.Set.univ ℝ).iSup_comp (g := fun lam : ℝ ↦ h u lam)
    rw [heq]
    exact CalculusOfVariations.bddBelow_range_iSup_sub hP_lam hP_sup hφ_above
  have hstrict_univ :
      (⨆ lam : (univ : Set ℝ), ⨅ u : DirichletH10 Omega, h u lam) <
        ⨅ u : DirichletH10 Omega, ⨆ lam : (univ : Set ℝ), h u lam := by
    have hl : (⨆ lam : (univ : Set ℝ), ⨅ u : DirichletH10 Omega, h u lam) =
        ⨆ lam : ℝ, ⨅ u : DirichletH10 Omega, h u lam :=
      (Equiv.Set.univ ℝ).iSup_comp (g := fun lam : ℝ ↦ ⨅ u : DirichletH10 Omega, h u lam)
    have hr : (⨅ u : DirichletH10 Omega, ⨆ lam : (univ : Set ℝ), h u lam) =
        ⨅ u : DirichletH10 Omega, ⨆ lam : ℝ, h u lam := by
      congr 1
      ext u
      exact (Equiv.Set.univ ℝ).iSup_comp (g := fun lam : ℝ ↦ h u lam)
    rw [hl, hr]
    exact hstrict_sub
  obtain ⟨a, b, ρ, hab, _, hρ_pos, hcrit⟩ :=
    CalculusOfVariations.exists_open_interval_three_critical_points
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      convex_univ (by simp : (interior (univ : Set ℝ)).Nonempty)
      hconc hcont_lam hdiff_h hwlsc_h hcoerc_h hps_h hbdd_ball
      hbdd_x_above hbdd_inf_above hbdd_sup_below hstrict_univ
  refine ⟨a, b, ρ, hab, hρ_pos, fun lam hlam ↦ ?_⟩
  obtain ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, hnorm₁, hnorm₂, hnorm₃, hdf₁, hdf₂, hdf₃⟩ :=
    hcrit lam hlam
  let Qlam : ℝ → ℝ := fun s ↦ lam + μ * α lam * γ s
  have hQlam_cont : Continuous Qlam := by dsimp [Qlam]; fun_prop
  have hderiv_eq : ∀ u : DirichletH10 Omega,
      fderiv ℝ (fun w : DirichletH10 Omega ↦ h w lam) u =
        fderiv ℝ (energyPhi Omega Qlam f g) u := by
    intro u
    have heq_fn : (fun w : DirichletH10 Omega ↦ h w lam) =
        fun w ↦ energyPhi Omega Qlam f g w - μ * α lam :=
      funext fun w ↦ auxP_sub_nemytskii_eq_energyPhi_sub α f g hγ_cont μ w lam
    rw [heq_fn, fderiv_sub_const]
  refine ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, hnorm₁, hnorm₂, hnorm₃, ?_, ?_, ?_⟩
  · exact (isWeakSolution_iff_fderiv_energyPhi_eq_zero hQlam_cont hf hg u₁).mpr
      ((hderiv_eq u₁).symm.trans hdf₁)
  · exact (isWeakSolution_iff_fderiv_energyPhi_eq_zero hQlam_cont hf hg u₂).mpr
      ((hderiv_eq u₂).symm.trans hdf₂)
  · exact (isWeakSolution_iff_fderiv_energyPhi_eq_zero hQlam_cont hf hg u₃).mpr
      ((hderiv_eq u₃).symm.trans hdf₃)

end MainTheorem

/-! ### Non-degenerate 1D witness and primitive-oscillation counterexample -/

section WitnessAndErrata

/-- The unit open interval `(0, 1) \subset \mathbb{R}`. -/
def omegaUnit : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)⟩

private lemma omegaUnit_nonempty : (omegaUnit : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 2], ?_⟩
  change (0 : ℝ) < (![1 / 2] : Fin 1 → ℝ) 0 ∧ (![1 / 2] : Fin 1 → ℝ) 0 < 1
  norm_num

/-- Boundedness of the unit open interval `(0, 1) \subset \mathbb{R}`. -/
local instance instBoundedOmegaUnit :
    Fact (Bornology.IsBounded (omegaUnit : Set (EuclideanSpace ℝ (Fin 1)))) := by
  refine ⟨Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1).subset
    fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  have hx1 : 0 < x.ofLp 0 := hx.1
  have hx2 : x.ofLp 0 < 1 := hx.2
  nlinarith

/-- The quadratic strictly convex test weight `\alpha(\lambda) = \lambda^2 + 1`. -/
def alphaQuad (lam : ℝ) : ℝ := lam ^ 2 + 1

private lemma alphaQuad_strictConvexOn : StrictConvexOn ℝ univ alphaQuad := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [alphaQuad, smul_eq_mul]
  have h1 : a * (x ^ 2 + 1) + b * (y ^ 2 + 1) - ((a * x + b * y) ^ 2 + 1) =
      a * b * (x - y) ^ 2 := by
    have hlin : a * (x ^ 2 + 1) + b * (y ^ 2 + 1) = a * x ^ 2 + b * y ^ 2 + 1 := by
      linear_combination hab
    have hsq : a * x ^ 2 + b * y ^ 2 = (a + b) * (a * x ^ 2 + b * y ^ 2) := by
      rw [hab, one_mul]
    rw [hlin, hsq]
    ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

private lemma alphaQuad_differentiable : Differentiable ℝ alphaQuad := by
  unfold alphaQuad; fun_prop

private lemma deriv_alphaQuad (lam : ℝ) : deriv alphaQuad lam = 2 * lam := by
  have hd : HasDerivAt alphaQuad (2 * lam) lam := by
    unfold alphaQuad
    simpa using ((hasDerivAt_id' lam).pow 2).add_const (1 : ℝ)
  exact hd.deriv

private lemma alphaQuad_cocompact : Tendsto alphaQuad (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  refine Filter.Tendsto.sup ?_ ?_
  · refine tendsto_atTop_mono' atBot ?_
      (tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [Filter.eventually_le_atBot (-1)] with x hx
    unfold alphaQuad
    nlinarith
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    unfold alphaQuad
    simp only [id_eq]
    nlinarith

/-- The odd bounded test nonlinearity `\gamma(s) = s / (1 + s^2)`. -/
def gammaFrac (s : ℝ) : ℝ := s / (1 + s ^ 2)

private lemma gammaFrac_continuous : Continuous gammaFrac := by
  unfold gammaFrac
  exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun s ↦ by positivity

private lemma gammaFrac_odd (s : ℝ) : gammaFrac (-s) = -gammaFrac s := by
  unfold gammaFrac; ring

private lemma gammaFrac_zero_iff (s : ℝ) : gammaFrac s = 0 ↔ s = 0 := by
  unfold gammaFrac
  rw [div_eq_zero_iff]
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro (h | h)
  · exact h
  · nlinarith [sq_nonneg s]

private lemma gammaFrac_limsup :
    Filter.limsup (fun t : ℝ ↦ ((gammaPrim gammaFrac t / t : ℝ) : EReal)) Filter.atTop < ⊤ := by
  have hev : ∀ᶠ t : ℝ in Filter.atTop,
      ((gammaPrim gammaFrac t / t : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [EReal.coe_le_coe_iff, div_le_one ht, gammaPrim_def]
    calc
      ∫ s in (0 : ℝ)..t, gammaFrac s ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on ht.le
          (gammaFrac_continuous.intervalIntegrable 0 t) intervalIntegrable_const fun s hs ↦ ?_
        unfold gammaFrac
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (s - 1), hs.1]
      _ = t := by simp
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt (EReal.coe_lt_top 1)

/-- The constant Carathéodory nonlinearity `f(x, t) = 1` on `(0, 1)`. -/
def constOneFn : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ 1

private lemma constOneFn_inClassA : InClassA 1 omegaUnit constOneFn := by
  refine (inClassA_iff_of_lt_two (by decide) omegaUnit constOneFn).mpr ?_
  have hcar : IsCaratheodoryOn omegaUnit constOneFn :=
    (isCaratheodoryOn_def omegaUnit _).mpr
      ⟨fun _ ↦ measurable_const, ae_of_all _ fun _ ↦ continuous_const⟩
  refine ⟨hcar, ?_⟩
  intro r _
  have hfin : volume (omegaUnit : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ :=
    (Fact.out : Bornology.IsBounded (omegaUnit : Set (EuclideanSpace ℝ (Fin 1)))).measure_lt_top
  refine ⟨fun _ ↦ 1, integrableOn_const (hs := hfin.ne),
    ae_of_all _ fun _ _ _ ↦ by simp [constOneFn]⟩

private lemma primitive_constOneFn (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    primitive constOneFn x t = t := by
  simp [primitive_def, constOneFn]

/-- **Non-degenerate witness for Theorem 1 (`arXiv:2607.17969`).** On `\Omega = (0, 1) \subset
\mathbb{R}` with `\alpha(\lambda) = \lambda^2 + 1`, `f(x, t) = 1`, `\gamma(s) = s / (1 + s^2)`,
and `g(x, t) = 0`, all hypotheses of `exists_three_weakSolutions_mul_add` hold and yield an open
interval `(a, b)` and `\rho > 0` on which the nonlocal problem has three distinct weak solutions. -/
theorem exists_nonlocal_three_weakSolutions_witness :
    ∃ (mu epsStar a b rho : ℝ),
      0 < mu ∧ 0 < epsStar ∧ a < b ∧ 0 < rho ∧
      ∀ lam ∈ Ioo a b, ∃ u₁ u₂ u₃ : DirichletH10 omegaUnit,
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        ‖u₁‖ < rho ∧ ‖u₂‖ < rho ∧ ‖u₃‖ < rho ∧
        IsWeakSolution omegaUnit (fun s : ℝ ↦ lam + mu * alphaQuad lam * gammaFrac s)
          constOneFn (fun _ _ ↦ 0) u₁ ∧
        IsWeakSolution omegaUnit (fun s : ℝ ↦ lam + mu * alphaQuad lam * gammaFrac s)
          constOneFn (fun _ _ ↦ 0) u₂ ∧
        IsWeakSolution omegaUnit (fun s : ℝ ↦ lam + mu * alphaQuad lam * gammaFrac s)
          constOneFn (fun _ _ ↦ 0) u₃ := by
  have heta_pos : 0 < etaStar omegaUnit constOneFn gammaFrac :=
    etaStar_pos omegaUnit omegaUnit_nonempty constOneFn constOneFn_inClassA
      (ae_of_all _ fun _ _ ↦ rfl)
      (by
        have heq : {x : EuclideanSpace ℝ (Fin 1) | ∃ t : ℝ, constOneFn x t ≠ 0} = univ := by
          ext x; simp [constOneFn]
        rw [heq, Measure.restrict_apply_univ]
        exact omegaUnit.isOpen.measure_pos volume omegaUnit_nonempty)
      gammaFrac gammaFrac_continuous gammaFrac_odd gammaFrac_zero_iff
      (by unfold gammaFrac; norm_num)
  let B : ℝ :=
    (1 / (2 * ENNReal.ofReal (alphaQuad 0) * etaStar omegaUnit constOneFn gammaFrac)).toReal
  let mu : ℝ := max B 0 + 1
  have hmu_pos : 0 < mu := by positivity
  have hmu_gt :
      1 / (2 * ENNReal.ofReal (alphaQuad 0) * etaStar omegaUnit constOneFn gammaFrac) <
        ENNReal.ofReal mu := by
    have hden_ne_zero :
        2 * ENNReal.ofReal (alphaQuad 0) * etaStar omegaUnit constOneFn gammaFrac ≠ 0 := by
      have hα0 : (0 : ℝ≥0∞) < ENNReal.ofReal (alphaQuad 0) := by
        unfold alphaQuad; norm_num
      positivity
    have hne_top :
        1 / (2 * ENNReal.ofReal (alphaQuad 0) * etaStar omegaUnit constOneFn gammaFrac) ≠ ⊤ :=
      ENNReal.div_ne_top ENNReal.one_ne_top hden_ne_zero
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_lt_ofReal_iff hmu_pos |>.mpr (by dsimp [mu, B]; linarith [le_max_left B 0])
  have hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (omegaUnit : Set (EuclideanSpace ℝ (Fin 1))),
        ENNReal.ofReal |primitive constOneFn x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    have hreal : Tendsto (fun t : ℝ ↦ |t| / t ^ 2) (cocompact ℝ) (𝓝 0) := by
      rw [cocompact_eq_atBot_atTop]
      refine Filter.Tendsto.sup ?_ ?_
      · refine (by simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).neg :
            Tendsto (fun t : ℝ ↦ -t⁻¹) atBot (𝓝 0)).congr' ?_
        filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with t ht
        rw [abs_of_neg ht, sq]
        field_simp
      · refine tendsto_inv_atTop_zero.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [abs_of_pos ht, sq]
        field_simp
    have hev : (fun t : ℝ ↦ (⨆ x ∈ (omegaUnit : Set (EuclideanSpace ℝ (Fin 1))),
          ENNReal.ofReal |primitive constOneFn x t|) / ENNReal.ofReal (t ^ 2)) =ᶠ[cocompact ℝ]
        fun t : ℝ ↦ ENNReal.ofReal (|t| / t ^ 2) := by
      have hne0 : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := by
        rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
        exact ⟨Filter.eventually_lt_atBot (0 : ℝ) |>.mono fun _ ht ↦ ht.ne,
          Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun _ ht ↦ ht.ne'⟩
      filter_upwards [hne0] with t ht
      obtain ⟨x₀, hx₀⟩ := omegaUnit_nonempty
      have hsup_eq : (⨆ x ∈ (omegaUnit : Set (EuclideanSpace ℝ (Fin 1))),
          ENNReal.ofReal |primitive constOneFn x t|) = ENNReal.ofReal |t| := by
        refine le_antisymm (iSup₂_le fun x _ ↦ by rw [primitive_constOneFn]) ?_
        refine le_iSup_of_le x₀ (le_iSup_of_le hx₀ ?_)
        rw [primitive_constOneFn]
      rw [hsup_eq, ENNReal.ofReal_div_of_pos (sq_pos_of_ne_zero ht)]
    have hcomp : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (|t| / t ^ 2)) (cocompact ℝ) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact hcomp.congr' hev.symm
  obtain ⟨epsStar, heps_pos, hrest⟩ :=
    exists_three_weakSolutions_mul_add omegaUnit omegaUnit_nonempty
      alphaQuad_strictConvexOn alphaQuad_differentiable alphaQuad_cocompact
      (by unfold alphaQuad; norm_num) (by rw [deriv_alphaQuad]; norm_num)
      (fun y ↦ ⟨y / 2, by rw [deriv_alphaQuad]; ring⟩)
      constOneFn_inClassA (ae_of_all _ fun _ _ ↦ rfl)
      (by
        have heq : {x : EuclideanSpace ℝ (Fin 1) | ∃ t : ℝ, constOneFn x t ≠ 0} = univ := by
          ext x; simp [constOneFn]
        rw [heq, Measure.restrict_apply_univ]
        exact omegaUnit.isOpen.measure_pos volume omegaUnit_nonempty)
      hsubquad gammaFrac_continuous gammaFrac_odd gammaFrac_zero_iff
      (by unfold gammaFrac; norm_num) gammaFrac_limsup mu hmu_gt
  have hg0_inA : InClassA 1 omegaUnit (fun _ _ ↦ (0 : ℝ)) := by
    have hcar0 :
        IsCaratheodoryOn omegaUnit (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ (0 : ℝ)) :=
      (isCaratheodoryOn_def omegaUnit _).mpr
        ⟨fun _ ↦ measurable_const, ae_of_all _ fun _ ↦ continuous_const⟩
    exact (inClassA_iff_of_lt_two (by decide) omegaUnit _).mpr
      ⟨hcar0, fun _ _ ↦ ⟨0, integrableOn_zero, ae_of_all _ fun _ _ _ ↦ by simp⟩⟩
  have hprim0 : ∀ (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      primitive (fun _ _ ↦ (0 : ℝ)) x t = 0 := fun x t ↦ by
    simp [primitive_def]
  obtain ⟨a, b, rho, hab, hrho_pos, hsols⟩ := hrest (fun _ _ ↦ 0) hg0_inA (by
    simp only [hprim0, neg_zero, ENNReal.ofReal_zero, iSup_const, lintegral_zero, add_zero]
    exact ENNReal.ofReal_pos.mpr heps_pos)
  exact ⟨mu, epsStar, a, b, rho, hmu_pos, heps_pos, hab, hrho_pos, hsols⟩

/-- **Counterexample to the literal lowercase-`g` oscillation condition (`even.tex` line 72).**
For `\Omega = (0, 1) \subset \mathbb{R}` and `g(x, t) = 1 \in \mathcal{A}`, the integrated
oscillation of `g` itself vanishes (`\int_\Omega (\sup_t g(x, t) - \inf_t g(x, t))\,dx = 0 <
\epsilon_\mu^*` for every `\epsilon_\mu^* > 0`), whereas the functional
`\varphi(u) = -\int_\Omega G(x, u(x))\,dx = -\int_\Omega u(x)\,dx` is unbounded above and below
on `H^1_0(\Omega)`, refuting the oscillation inequality on `even.tex` lines 173–176 unless the
hypothesis is stated for the primitive `G(x, t) = \int_0^t g(x, s)\,ds`. -/
theorem exists_counterexample_literal_g_oscillation (epsStar : ℝ) (heps : 0 < epsStar) :
    InClassA 1 omegaUnit constOneFn ∧
      (∫ x in omegaUnit, sSup (range fun t : ℝ ↦ constOneFn x t)) -
        (∫ x in omegaUnit, sInf (range fun t : ℝ ↦ constOneFn x t)) < epsStar ∧
      ¬ BddAbove (range fun u : DirichletH10 omegaUnit ↦ -nemytskiiPotential constOneFn u) ∧
      ¬ BddBelow (range fun u : DirichletH10 omegaUnit ↦ -nemytskiiPotential constOneFn u) := by
  refine ⟨constOneFn_inClassA, ?_, ?_, ?_⟩
  · have hsup : ∀ x : EuclideanSpace ℝ (Fin 1),
        sSup (range fun t : ℝ ↦ constOneFn x t) = 1 := fun x ↦ by
      have hr : (range fun t : ℝ ↦ constOneFn x t) = {1} := by
        ext r; simp [constOneFn]
      rw [hr, csSup_singleton]
    have hinf : ∀ x : EuclideanSpace ℝ (Fin 1),
        sInf (range fun t : ℝ ↦ constOneFn x t) = 1 := fun x ↦ by
      have hr : (range fun t : ℝ ↦ constOneFn x t) = {1} := by
        ext r; simp [constOneFn]
      rw [hr, csInf_singleton]
    simp_rw [hsup, hinf]
    simpa using heps
  all_goals
    let K : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x : EuclideanSpace ℝ (Fin 1) | (1 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
    have hK_bdd : Bornology.IsBounded K := by
      refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1).subset
        fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
      have hx1 : (1 / 4 : ℝ) ≤ x.ofLp 0 := hx.1
      have hx2 : x.ofLp 0 ≤ 3 / 4 := hx.2
      nlinarith
    have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    have hK_sub : K ⊆ (omegaUnit : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨χ, hχ01, hχ1_nhds, hχ_supp⟩ :=
      TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞)) hK_comp omegaUnit.isOpen hK_sub
        (Subset.refl _)
    let u₀ : DirichletH10 omegaUnit :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume omegaUnit 2 χ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule χ⟩
    have hu₀_ae : DirichletH10.valLp u₀ =ᵐ[volume.restrict omegaUnit] (χ : _ → ℝ) := by
      rw [DirichletH10.valLp_apply]
      exact TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := omegaUnit) (p := 2) χ
    have hI₀_eq : nemytskiiPotential constOneFn u₀ = ∫ x in omegaUnit, χ x := by
      rw [nemytskiiPotential_def]
      refine integral_congr_ae (hu₀_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [primitive_constOneFn, hx]
    have hK_pos : 0 < volume K := by
      have hopen_sub : {x : EuclideanSpace ℝ (Fin 1) | (1 / 4 : ℝ) < x 0 ∧ x 0 < 3 / 4} ⊆ K :=
        fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | (1 / 4 : ℝ) < x 0 ∧ x 0 < 3 / 4} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
      exact (hopen.measure_pos volume ⟨WithLp.toLp 2 ![1 / 2], by norm_num⟩).trans_le
        (measure_mono hopen_sub)
    have hI₀_pos : 0 < nemytskiiPotential constOneFn u₀ := by
      rw [hI₀_eq]
      have hfin : volume (omegaUnit : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ :=
        (Fact.out : Bornology.IsBounded (omegaUnit : Set (EuclideanSpace ℝ (Fin 1)))).measure_lt_top
      have hχ_int : IntegrableOn (fun x ↦ χ x) omegaUnit volume :=
        χ.continuous.continuousOn.integrableOn_compact
          (Metric.isCompact_of_isClosed_isBounded isClosed_closure
            (Fact.out : Bornology.IsBounded (omegaUnit : Set _)).closure) |>.mono_set
          subset_closure
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x ↦ (hχ01 x).1) hχ_int]
      refine hK_pos.trans_le (measure_mono fun x hxK ↦ ?_)
      have h1 : χ x = 1 := hχ1_nhds.self_of_nhdsSet x hxK
      exact ⟨by simp [Function.mem_support, h1], hK_sub hxK⟩
    have hpot_smul : ∀ c : ℝ,
        nemytskiiPotential constOneFn (c • u₀) = c * nemytskiiPotential constOneFn u₀ := by
      intro c
      rw [nemytskiiPotential_def, nemytskiiPotential_def, ← integral_const_mul]
      refine integral_congr_ae ((valLp_smul_ae c u₀).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, primitive_constOneFn, primitive_constOneFn]
  · rintro ⟨M, hM⟩
    let c : ℝ := (-M - 1) / nemytskiiPotential constOneFn u₀
    have hle := hM (mem_range_self (c • u₀))
    rw [hpot_smul] at hle
    have hcancel : c * nemytskiiPotential constOneFn u₀ = -M - 1 :=
      div_mul_cancel₀ _ hI₀_pos.ne'
    linarith
  · rintro ⟨m, hm⟩
    let c : ℝ := (-m + 1) / nemytskiiPotential constOneFn u₀
    have hge := hm (mem_range_self (c • u₀))
    rw [hpot_smul] at hge
    have hcancel : c * nemytskiiPotential constOneFn u₀ = -m + 1 :=
      div_mul_cancel₀ _ hI₀_pos.ne'
    linarith

end WitnessAndErrata

end Papers.arxiv_2607_17969
