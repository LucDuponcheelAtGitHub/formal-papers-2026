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

public import Papers.arxiv_2608_29876.Existence
public import Papers.arxiv_2608_29876.WeinsteinAndTF

import PaperLib.Analysis.SemilinearEllipticSplitting.BrezisLieb

/-!
# Cubic--Quintic Limit Regimes in 1D and 2D and Critical Scale Setup

Establishes the subcritical/supercritical non-Thomas--Fermi asymptotic limit regimes for
ground-state energies and minimizers of the 1D and 2D cubic--quintic nonlinear Schrödinger
functional $\mathcal{E}_{a,b}^{\mathrm{NLS}}$, together with the critical 2D rescaling parameter
and variational energy upper bound as $a \searrow a_*$:

1. **1D cubic(-quintic) approximation ($d = 1$, $b_n \to b_0 \in [0, \infty)$)**: exact energy
   rescaling $a_n^{-2} E_{a_n, b_n}^{\mathrm{NLS}} \to E_{1, b_0}^{\mathrm{NLS}}$ and strong
   $H^1(\mathbb{R})$ convergence (up to subsequence and spatial translations) of rescaled
   minimizers $a_n^{-1/2} u_n(a_n^{-1} \cdot)$ to a minimizer of $E_{1, b_0}^{\mathrm{NLS}}$.
2. **2D supercritical cubic--quintic approximation ($d = 2$, $a_n \to a_0 \in (a_*, \infty)$)**:
   energy convergence $b_n E_{a_n, b_n}^{\mathrm{NLS}} \to E_{a_0, 1}^{\mathrm{NLS}}$ and strong
   $H^1(\mathbb{R}^2)$ convergence (up to subsequence and spatial translations) of rescaled
   minimizers $b_n^{1/2} u_n(b_n^{1/2} \cdot)$ to a minimizer of $E_{a_0, 1}^{\mathrm{NLS}}$.
3. **2D critical cubic scale and trial upper bound ($d = 2$, $a > a_*$)**: optimal scaling
   parameter $\ell = \mathrm{cubic2dScale}(Q_0, a, b)$ and variational energy upper bound
   $E_{a,b}^{\mathrm{NLS}} \le -\frac{3 \|Q_0\|_{L^4}^8 (a - a_*)^2}{8 \|Q_0\|_{L^6}^6 b}$.

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **1D cubic(-quintic) limit**:
  `tendsto_nlsInfEnergy_cubicQuintic_1d`,
  `exists_subseq_tendsto_cubicQuintic_1d`.
* **2D supercritical cubic--quintic limit ($a_* < a_0 < \infty$)**:
  `tendsto_nlsInfEnergy_cubicQuintic_2d`,
  `exists_subseq_tendsto_cubicQuintic_2d`.
* **2D critical cubic scale and upper bound**:
  `cubic2dScale`, `cubic2dScale_def`, `cubic2dScale_pos`,
  `nlsInfEnergy_cubic_2d_upper_bound`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{thm:behavior}` (items `(ii)` and `(iii)`),
  `\label{cv:minimizer-cubic-quintic-1d}`, `\label{cv:energy-cubic-quintic-1d}` —
  `tendsto_nlsInfEnergy_cubicQuintic_1d`, `exists_subseq_tendsto_cubicQuintic_1d`.
* `\label{cv:minimizer-cubic-quintic-2d}`, `\label{cv:energy-cubic-quintic-2d}` —
  `tendsto_nlsInfEnergy_cubicQuintic_2d`, `exists_subseq_tendsto_cubicQuintic_2d`.
* `\label{cv:minimizer-cubic-2d}`, `\label{cv:energy-cubic-2d-upper-bound}` —
  `cubic2dScale`, `nlsInfEnergy_cubic_2d_upper_bound`.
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

section SharedHelpers

private lemma forall_le_of_ge {f : ℕ → ℝ} :
    ∀ (N : ℕ) {B : ℝ}, (∀ n ≥ N, f n ≤ B) → ∃ M : ℝ, ∀ n, f n ≤ M
  | 0, B, h => ⟨B, fun n ↦ h n (Nat.zero_le n)⟩
  | N + 1, B, h =>
    forall_le_of_ge N (B := max B (f N)) fun n hn ↦ by
      rcases eq_or_lt_of_le hn with hEq | hlt
      · rw [← hEq]
        exact le_max_right B (f N)
      · exact (h n hlt).trans (le_max_left B (f N))

private lemma exists_forall_le_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ n, f n ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hf).2 (L + 1) (lt_add_one L))
  exact forall_le_of_ge N fun n hn ↦ (hN n hn).le

private lemma isEnergySubcritical_of_le_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {p : ℝ}
    (hp : 2 < p) : IsEnergySubcritical d p :=
  isEnergySubcritical_iff.mpr ⟨hd1, hp, fun h3 ↦ absurd h3 (by omega)⟩

private lemma abs_rpow_three_eq_cube (r : ℝ) : |r| ^ (3 : ℝ) = |r| ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma abs_rpow_four_eq (r : ℝ) : |r| ^ (4 : ℝ) = r ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]

private lemma abs_rpow_six_eq (r : ℝ) : |r| ^ (6 : ℝ) = r ^ 6 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]

private lemma exists_integral_pow_four_le_norm {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H₀¹(⊤Ω[d]),
      (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) ≤ C * ‖u‖ ^ 4 := by
  obtain ⟨C, hC, hglob⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_of_le_two hd1 hd2 (by norm_num : (2 : ℝ) < 4))
  refine ⟨C, hC, fun u ↦ ?_⟩
  have h1 := (hglob u).2.2
  simp_rw [abs_rpow_four_eq] at h1
  have hrpow : ‖u‖ ^ (4 : ℝ) = ‖u‖ ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h1.trans_eq (by rw [hrpow])

private lemma exists_integral_pow_six_le_norm {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H₀¹(⊤Ω[d]),
      (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) ≤ C * ‖u‖ ^ 6 := by
  obtain ⟨C, hC, hglob⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_of_le_two hd1 hd2 (by norm_num : (2 : ℝ) < 6))
  refine ⟨C, hC, fun u ↦ ?_⟩
  have h1 := (hglob u).2.2
  simp_rw [abs_rpow_six_eq] at h1
  have hrpow : ‖u‖ ^ (6 : ℝ) = ‖u‖ ^ 6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h1.trans_eq (by rw [hrpow])

private lemma integral_even_pow_pos_of_mem_massSphere {d k : ℕ} (hk0 : k ≠ 0) (hk : Even k)
    {u : H₀¹(⊤Ω[d])} (hu : u ∈ massSphere ⊤Ω[d] 1)
    (hint : Integrable (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k) volume) :
    0 < ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  have hnn : 0 ≤ ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k :=
    integral_nonneg fun _ ↦ hk.pow_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hae0 : (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ hk.pow_nonneg _) hint).mp h0.symm
  have hval0 : W1p.value (u : H¹(⊤Ω[d])) = 0 := by
    apply Lp.ext
    have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hae0, hz] with x hx hzx
    rw [hzx, Pi.zero_apply]
    exact (pow_eq_zero_iff hk0).mp hx
  have hmem := mem_massSphere_iff.mp hu
  rw [hval0, norm_zero] at hmem
  norm_num at hmem

private lemma integral_const_mul_le_add_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} {c₁ c₂ : ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hpw : ∀ x, c₁ * f x ≤ g x + c₂ * h x) :
    c₁ * (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + c₂ * (∫ x, h x ∂μ) := by
  have h1 := integral_mono (hf.const_mul c₁) (hg.add (hh.const_mul c₂)) hpw
  have hl : c₁ * (∫ x, f x ∂μ) = ∫ x, c₁ * f x ∂μ := (integral_const_mul c₁ f).symm
  have hr : (∫ x, (g x + c₂ * h x) ∂μ) = (∫ x, g x ∂μ) + c₂ * (∫ x, h x ∂μ) :=
    (integral_add hg (hh.const_mul c₂)).trans (congrArg (_ + ·) (integral_const_mul c₂ h))
  exact (hl.trans_le h1).trans_eq hr

private lemma cs_unit_alg {i4 i6 i2 : ℝ} (hi2 : i2 = 1) (h : (2 * i4) * i4 ≤ i6 + i4 ^ 2 * i2) :
    i4 ^ 2 ≤ i6 := by
  rw [hi2, mul_one] at h
  linarith

private lemma sq_sub_cube_alg (y c : ℝ) : (2 * c) * y ^ 4 ≤ y ^ 6 + c ^ 2 * y ^ 2 := by
  nlinarith [sq_nonneg (y ^ 3 - c * y)]

private lemma sq_integral_pow_four_le_integral_pow_six_2d {u : H₀¹(⊤Ω[2])}
    (hu : u ∈ massSphere ⊤Ω[2] 1) :
    (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ^ 2 ≤
      ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 := by
  have h2 := integrable_pow_two_value u
  have h4 := integrable_pow_four_value (by decide) (by decide) u
  have h6 := integrable_pow_six_value (by decide) (by decide) u
  have hi2 : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 2) = 1 := by
    rw [integral_pow_two_value_eq u, mem_massSphere_iff.mp hu, one_pow]
  exact cs_unit_alg hi2 (integral_const_mul_le_add_const_mul h4 h6 h2 fun x ↦
    sq_sub_cube_alg _ _)

private lemma squeeze_lower_alg {e₀ eₙ E δ c y K : ℝ} (hc : 0 < c) (hy0 : 0 ≤ y) (hyK : y ≤ K)
    (hinf : e₀ ≤ E) (hrel : E = eₙ + (δ / c) * y) :
    e₀ - (|δ| / c) * K ≤ eₙ := by
  have h1 : (δ / c) * y ≤ (|δ| / c) * y :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self δ) hc.le) hy0
  have h2 : (|δ| / c) * y ≤ (|δ| / c) * K :=
    mul_le_mul_of_nonneg_left hyK (div_nonneg (abs_nonneg δ) hc.le)
  linarith

private lemma nlsEnergy_diff_b_alg {g i4 i6 b₁ b₂ : ℝ} :
    g ^ 2 - (1 / 2 : ℝ) * i4 + (b₁ / 6) * i6 =
      (g ^ 2 - (1 / 2 : ℝ) * i4 + (b₂ / 6) * i6) + ((b₁ - b₂) / 6) * i6 := by
  ring

private lemma nlsEnergy_diff_a_alg {g i4 i6 a₁ a₂ : ℝ} :
    g ^ 2 - (a₁ / 2) * i4 + (1 / 6 : ℝ) * i6 =
      (g ^ 2 - (a₂ / 2) * i4 + (1 / 6 : ℝ) * i6) + ((a₂ - a₁) / 2) * i4 := by
  ring

private lemma nlsEnergy_eq_add_b_1d (b₁ b₂ : ℝ) (u : H₀¹(⊤Ω[1])) :
    nlsEnergy 1 1 b₁ u = nlsEnergy 1 1 b₂ u +
      ((b₁ - b₂) / 6) * ∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 6 := by
  rw [nlsEnergy_def, nlsEnergy_def]
  exact nlsEnergy_diff_b_alg

private lemma nlsEnergy_eq_add_a_2d (a₁ a₂ : ℝ) (u : H₀¹(⊤Ω[2])) :
    nlsEnergy 2 a₁ 1 u = nlsEnergy 2 a₂ 1 u +
      ((a₂ - a₁) / 2) * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 := by
  rw [nlsEnergy_def, nlsEnergy_def]
  exact nlsEnergy_diff_a_alg

end SharedHelpers

section CubicQuintic1D

private lemma tendsto_nlsInfEnergy_1d_unit_a {b : ℕ → ℝ} {b₀ : ℝ}
    (hb : ∀ n, 0 ≤ b n) (hb₀ : 0 ≤ b₀) (hb_lim : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n ↦ nlsInfEnergy 1 1 (b n)) atTop (𝓝 (nlsInfEnergy 1 1 b₀)) := by
  obtain ⟨u₀, hu₀⟩ := exists_nlsMinimizer_1d one_pos hb₀
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice fun n ↦ exists_nlsMinimizer_1d one_pos (hb n)
  have hup_lim : Tendsto (fun n ↦ nlsEnergy 1 1 (b n) u₀) atTop (𝓝 (nlsInfEnergy 1 1 b₀)) := by
    have hdiff : Tendsto (fun n ↦ nlsEnergy 1 1 b₀ u₀ +
        ((b n - b₀) / 6) * ∫ x : ℝ^[1], W1p.value (u₀ : H¹(⊤Ω[1])) x ^ 6) atTop
        (𝓝 (nlsInfEnergy 1 1 b₀)) := by
      have hb_sub : Tendsto (fun n ↦ b n - b₀) atTop (𝓝 0) := by
        simpa only [sub_self] using hb_lim.sub_const b₀
      have hterm : Tendsto (fun n ↦
          ((b n - b₀) / 6) * ∫ x : ℝ^[1], W1p.value (u₀ : H¹(⊤Ω[1])) x ^ 6) atTop (𝓝 0) := by
        simpa only [zero_div, zero_mul] using
          (hb_sub.div_const 6).mul_const (∫ x : ℝ^[1], W1p.value (u₀ : H¹(⊤Ω[1])) x ^ 6)
      rw [← hu₀.energy_eq]
      simpa only [add_zero] using (tendsto_const_nhds (x := nlsEnergy 1 1 b₀ u₀)).add hterm
    exact hdiff.congr fun n ↦ (nlsEnergy_eq_add_b_1d (b n) b₀ u₀).symm
  have hup_le : ∀ n, nlsInfEnergy 1 1 (b n) ≤ nlsEnergy 1 1 (b n) u₀ := fun n ↦
    nlsInfEnergy_le_of_mem_massSphere (bddBelow_nlsEnergy_massSphere_1d 1 (hb n))
      hu₀.mem_massSphere
  obtain ⟨C₁, hC₁⟩ := exists_forall_le_of_tendsto hup_lim
  have hE_w : ∀ n, nlsEnergy 1 1 (b n) (w n) ≤ C₁ := fun n ↦
    (hw n).energy_eq.trans_le ((hup_le n).trans (hC₁ n))
  obtain ⟨M, hM⟩ := uniform_h1_bound_of_nlsEnergy_le_1d (a := fun _ ↦ 1) (A := 1)
    (fun _ ↦ le_rfl) hb (fun n ↦ (hw n).mem_massSphere) hE_w
  obtain ⟨C₆, hC₆, hsobolev6⟩ := exists_integral_pow_six_le_norm (d := 1) le_rfl (by decide)
  have hw6_le : ∀ n, (∫ x : ℝ^[1], W1p.value (w n : H¹(⊤Ω[1])) x ^ 6) ≤ C₆ * max M 0 ^ 6 :=
    fun n ↦ (hsobolev6 (w n)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((hM n).trans (le_max_left M 0)) 6) hC₆)
  have hlow_lim : Tendsto (fun n ↦ nlsInfEnergy 1 1 b₀ - (|b₀ - b n| / 6) * (C₆ * max M 0 ^ 6))
      atTop (𝓝 (nlsInfEnergy 1 1 b₀)) := by
    have hb_sub : Tendsto (fun n ↦ b₀ - b n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := b₀)).sub hb_lim
    have habs : Tendsto (fun n ↦ |b₀ - b n|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hb_sub
    have hterm : Tendsto (fun n ↦ (|b₀ - b n| / 6) * (C₆ * max M 0 ^ 6)) atTop (𝓝 0) := by
      simpa only [zero_div, zero_mul] using (habs.div_const 6).mul_const (C₆ * max M 0 ^ 6)
    simpa only [sub_zero] using (tendsto_const_nhds (x := nlsInfEnergy 1 1 b₀)).sub hterm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun n ↦ ?_) hup_le
  have hinf_w : nlsInfEnergy 1 1 b₀ ≤ nlsEnergy 1 1 b₀ (w n) :=
    nlsInfEnergy_le_of_mem_massSphere (bddBelow_nlsEnergy_massSphere_1d 1 hb₀)
      (hw n).mem_massSphere
  have hrel : nlsEnergy 1 1 b₀ (w n) = nlsInfEnergy 1 1 (b n) +
      ((b₀ - b n) / 6) * ∫ x : ℝ^[1], W1p.value (w n : H¹(⊤Ω[1])) x ^ 6 :=
    (nlsEnergy_eq_add_b_1d b₀ (b n) (w n)).trans (congrArg (· + _) (hw n).energy_eq)
  exact squeeze_lower_alg (by norm_num)
    (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _) (hw6_le n) hinf_w hrel

/-- **1D cubic(-quintic) ground-state energy limit**: for any positive sequence $a_n > 0$ and
nonnegative sequence $b_n \ge 0$ converging to $b_0 \in [0, \infty)$,
$a_n^{-2} E_{a_n, b_n}^{\mathrm{NLS}} \to E_{1, b_0}^{\mathrm{NLS}}$. -/
theorem tendsto_nlsInfEnergy_cubicQuintic_1d {a b : ℕ → ℝ} {b₀ : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 ≤ b n) (hb₀ : 0 ≤ b₀)
    (hb_lim : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n ↦ (a n ^ 2)⁻¹ * nlsInfEnergy 1 (a n) (b n)) atTop
      (𝓝 (nlsInfEnergy 1 1 b₀)) := by
  refine (tendsto_nlsInfEnergy_1d_unit_a hb hb₀ hb_lim).congr fun n ↦ ?_
  rw [nlsInfEnergy_1d_scaling (ha n) (b n), inv_mul_cancel_left₀ (pow_pos (ha n) 2).ne']

private lemma subseq_tendsto_1d_of_unit_a {b : ℕ → ℝ} {b₀ : ℝ}
    (hb : ∀ n, 0 ≤ b n) (hb₀ : 0 ≤ b₀) (hb_lim : Tendsto b atTop (𝓝 b₀))
    {w : ℕ → H₀¹(⊤Ω[1])} (hw : ∀ n, IsNLSMinimizer 1 1 (b n) (w n)) :
    ∃ (u₀ : H₀¹(⊤Ω[1])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[1]),
      StrictMono φ ∧ IsNLSMinimizer 1 1 b₀ u₀ ∧
        Tendsto (fun k ↦ W1p0.translateUniv (y k) (w (φ k))) atTop (𝓝 u₀) := by
  have hw_energy : Tendsto (fun n ↦ nlsEnergy 1 1 (b n) (w n)) atTop
      (𝓝 (nlsInfEnergy 1 1 b₀)) :=
    (tendsto_nlsInfEnergy_1d_unit_a hb hb₀ hb_lim).congr fun n ↦ ((hw n).energy_eq).symm
  have hw_bdd : ∃ M : ℝ, ∀ n, ‖w n‖ ≤ M := by
    have hE0 : ∀ n, nlsEnergy 1 1 (b n) (w n) ≤ (0 : ℝ) := fun n ↦
      (hw n).energy_eq.trans_le (nlsInfEnergy_neg_1d one_pos (hb n)).le
    exact uniform_h1_bound_of_nlsEnergy_le_1d (a := fun _ ↦ 1) (A := 1)
      (fun _ ↦ le_rfl) hb (fun n ↦ (hw n).mem_massSphere) hE0
  exact nls_compactness_of_tendsto_params (d := 1) le_rfl (by decide) (a₀ := 1) (b₀ := b₀)
    (Or.inl ⟨rfl, one_pos, hb₀⟩) (a := fun _ ↦ 1) (b := b) (tendsto_const_nhds (x := (1 : ℝ)))
    hb_lim (fun n ↦ (hw n).mem_massSphere) hw_bdd hw_energy

/-- **1D cubic(-quintic) minimizer convergence**: for any $a_n > 0$, $b_n \ge 0$ with
$b_n \to b_0 \in [0, \infty)$, and minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$, up to a
subsequence and spatial translations, $a_n^{-1/2} u_n(a_n^{-1} \cdot)$ converges strongly in
$H^1(\mathbb{R})$ to a minimizer $u_0$ of $E_{1, b_0}^{\mathrm{NLS}}$. -/
theorem exists_subseq_tendsto_cubicQuintic_1d {a b : ℕ → ℝ} {b₀ : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 ≤ b n) (hb₀ : 0 ≤ b₀)
    (hb_lim : Tendsto b atTop (𝓝 b₀))
    {u : ℕ → H₀¹(⊤Ω[1])} (hu : ∀ n, IsNLSMinimizer 1 (a n) (b n) (u n)) :
    ∃ (u₀ : H₀¹(⊤Ω[1])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[1]),
      StrictMono φ ∧ IsNLSMinimizer 1 1 b₀ u₀ ∧
        Tendsto (fun k ↦ W1p0.translateUniv (y k)
          (W1p0.fiberDilateUniv (a (φ k))⁻¹ (inv_pos.mpr (ha (φ k))) (u (φ k))))
          atTop (𝓝 u₀) :=
  subseq_tendsto_1d_of_unit_a hb hb₀ hb_lim fun n ↦
    (isNLSMinimizer_1d_inv_scaling (ha n) (b n) (u n)).mp (hu n)

end CubicQuintic1D

section CubicQuintic2DSubcriticalLimit

private lemma tendsto_nlsInfEnergy_2d_unit_b_of_gt {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : ∀ n, aStar < a n) (ha₀ : aStar < a₀) (ha_lim : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ nlsInfEnergy 2 (a n) 1) atTop (𝓝 (nlsInfEnergy 2 a₀ 1)) := by
  obtain ⟨u₀, hu₀⟩ := exists_nlsMinimizer_2d ha₀ one_pos
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice fun n ↦ exists_nlsMinimizer_2d (ha n) one_pos
  have hbdd_1 : ∀ x : ℝ, BddBelow (nlsEnergy 2 x 1 '' massSphere ⊤Ω[2] 1) := fun x ↦
    bddBelow_nlsEnergy_massSphere_2d x zero_le_one (Or.inl one_pos)
  have hup_lim : Tendsto (fun n ↦ nlsEnergy 2 (a n) 1 u₀) atTop (𝓝 (nlsInfEnergy 2 a₀ 1)) := by
    have hdiff : Tendsto (fun n ↦ nlsEnergy 2 a₀ 1 u₀ +
        ((a₀ - a n) / 2) * ∫ x : ℝ^[2], W1p.value (u₀ : H¹(⊤Ω[2])) x ^ 4) atTop
        (𝓝 (nlsInfEnergy 2 a₀ 1)) := by
      have ha_sub : Tendsto (fun n ↦ a₀ - a n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := a₀)).sub ha_lim
      have hterm : Tendsto (fun n ↦
          ((a₀ - a n) / 2) * ∫ x : ℝ^[2], W1p.value (u₀ : H¹(⊤Ω[2])) x ^ 4) atTop (𝓝 0) := by
        simpa only [zero_div, zero_mul] using
          (ha_sub.div_const 2).mul_const (∫ x : ℝ^[2], W1p.value (u₀ : H¹(⊤Ω[2])) x ^ 4)
      rw [← hu₀.energy_eq]
      simpa only [add_zero] using (tendsto_const_nhds (x := nlsEnergy 2 a₀ 1 u₀)).add hterm
    exact hdiff.congr fun n ↦ (nlsEnergy_eq_add_a_2d (a n) a₀ u₀).symm
  have hup_le : ∀ n, nlsInfEnergy 2 (a n) 1 ≤ nlsEnergy 2 (a n) 1 u₀ := fun n ↦
    nlsInfEnergy_le_of_mem_massSphere (hbdd_1 (a n)) hu₀.mem_massSphere
  obtain ⟨A, hA⟩ := exists_forall_le_of_tendsto ha_lim
  obtain ⟨C₁, hC₁⟩ := exists_forall_le_of_tendsto hup_lim
  have hE_w : ∀ n, nlsEnergy 2 (a n) 1 (w n) ≤ C₁ := fun n ↦
    (hw n).energy_eq.trans_le ((hup_le n).trans (hC₁ n))
  obtain ⟨M, hM⟩ := uniform_h1_bound_of_nlsEnergy_le_2d (b := fun _ ↦ 1) hA one_pos
    (fun _ ↦ le_rfl) (fun n ↦ (hw n).mem_massSphere) hE_w
  obtain ⟨C₄, hC₄, hsobolev4⟩ := exists_integral_pow_four_le_norm (d := 2) (by decide) le_rfl
  have hw4_le : ∀ n, (∫ x : ℝ^[2], W1p.value (w n : H¹(⊤Ω[2])) x ^ 4) ≤ C₄ * max M 0 ^ 4 :=
    fun n ↦ (hsobolev4 (w n)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((hM n).trans (le_max_left M 0)) 4) hC₄)
  have hlow_lim : Tendsto (fun n ↦ nlsInfEnergy 2 a₀ 1 - (|a n - a₀| / 2) * (C₄ * max M 0 ^ 4))
      atTop (𝓝 (nlsInfEnergy 2 a₀ 1)) := by
    have ha_sub : Tendsto (fun n ↦ a n - a₀) atTop (𝓝 0) := by
      simpa only [sub_self] using ha_lim.sub_const a₀
    have habs : Tendsto (fun n ↦ |a n - a₀|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp ha_sub
    have hterm : Tendsto (fun n ↦ (|a n - a₀| / 2) * (C₄ * max M 0 ^ 4)) atTop (𝓝 0) := by
      simpa only [zero_div, zero_mul] using (habs.div_const 2).mul_const (C₄ * max M 0 ^ 4)
    simpa only [sub_zero] using (tendsto_const_nhds (x := nlsInfEnergy 2 a₀ 1)).sub hterm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun n ↦ ?_) hup_le
  have hinf_w : nlsInfEnergy 2 a₀ 1 ≤ nlsEnergy 2 a₀ 1 (w n) :=
    nlsInfEnergy_le_of_mem_massSphere (hbdd_1 a₀) (hw n).mem_massSphere
  have hrel : nlsEnergy 2 a₀ 1 (w n) = nlsInfEnergy 2 (a n) 1 +
      ((a n - a₀) / 2) * ∫ x : ℝ^[2], W1p.value (w n : H¹(⊤Ω[2])) x ^ 4 :=
    (nlsEnergy_eq_add_a_2d a₀ (a n) (w n)).trans (congrArg (· + _) (hw n).energy_eq)
  exact squeeze_lower_alg (by norm_num)
    (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _) (hw4_le n) hinf_w hrel

private lemma tendsto_nlsInfEnergy_2d_unit_b {a : ℕ → ℝ} {a₀ : ℝ}
    (ha₀ : aStar < a₀) (ha_lim : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ nlsInfEnergy 2 (a n) 1) atTop (𝓝 (nlsInfEnergy 2 a₀ 1)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp ha_lim).1 aStar ha₀)
  rw [← tendsto_add_atTop_iff_nat N₀]
  exact tendsto_nlsInfEnergy_2d_unit_b_of_gt (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)) ha₀
    ((tendsto_add_atTop_iff_nat N₀).mpr ha_lim)

/-- **2D cubic--quintic ground-state energy limit ($a_* < a_0 < \infty$)**: for any $b_n > 0$
and $a_n \to a_0$ with $a_* < a_0$, $b_n E_{a_n, b_n}^{\mathrm{NLS}} \to E_{a_0, 1}^{\mathrm{NLS}}$.
-/
theorem tendsto_nlsInfEnergy_cubicQuintic_2d {a b : ℕ → ℝ} {a₀ : ℝ}
    (hb : ∀ n, 0 < b n) (ha₀ : aStar < a₀) (ha_lim : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ b n * nlsInfEnergy 2 (a n) (b n)) atTop
      (𝓝 (nlsInfEnergy 2 a₀ 1)) := by
  refine (tendsto_nlsInfEnergy_2d_unit_b ha₀ ha_lim).congr fun n ↦ ?_
  rw [nlsInfEnergy_2d_scaling (a n) (hb n), mul_inv_cancel_left₀ (hb n).ne']

private lemma subseq_tendsto_2d_of_unit_b {a : ℕ → ℝ} {a₀ : ℝ}
    (ha₀ : aStar < a₀) (ha_lim : Tendsto a atTop (𝓝 a₀))
    {w : ℕ → H₀¹(⊤Ω[2])} (hw : ∀ n, IsNLSMinimizer 2 (a n) 1 (w n)) :
    ∃ (u₀ : H₀¹(⊤Ω[2])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[2]),
      StrictMono φ ∧ IsNLSMinimizer 2 a₀ 1 u₀ ∧
        Tendsto (fun k ↦ W1p0.translateUniv (y k) (w (φ k))) atTop (𝓝 u₀) := by
  have hw_energy : Tendsto (fun n ↦ nlsEnergy 2 (a n) 1 (w n)) atTop
      (𝓝 (nlsInfEnergy 2 a₀ 1)) :=
    (tendsto_nlsInfEnergy_2d_unit_b ha₀ ha_lim).congr fun n ↦ ((hw n).energy_eq).symm
  have hw_bdd : ∃ M : ℝ, ∀ n, ‖w n‖ ≤ M := by
    obtain ⟨A, hA⟩ := exists_forall_le_of_tendsto ha_lim
    obtain ⟨C₁, hC₁⟩ := exists_forall_le_of_tendsto hw_energy
    exact uniform_h1_bound_of_nlsEnergy_le_2d (b := fun _ ↦ 1) hA one_pos
      (fun _ ↦ le_rfl) (fun n ↦ (hw n).mem_massSphere) hC₁
  exact nls_compactness_of_tendsto_params (d := 2) (by decide) le_rfl (a₀ := a₀) (b₀ := 1)
    (Or.inr ⟨rfl, ha₀, one_pos⟩) ha_lim
    (tendsto_const_nhds (x := (1 : ℝ))) (fun n ↦ (hw n).mem_massSphere) hw_bdd hw_energy

/-- **2D cubic--quintic minimizer convergence ($a_* < a_0 < \infty$)**: for any $b_n > 0$,
$a_n \to a_0$ with $a_* < a_0$, and minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$, up to a
subsequence and spatial translations, $b_n^{1/2} u_n(b_n^{1/2} \cdot)$ converges strongly in
$H^1(\mathbb{R}^2)$ to a minimizer $u_0$ of $E_{a_0, 1}^{\mathrm{NLS}}$. -/
theorem exists_subseq_tendsto_cubicQuintic_2d {a b : ℕ → ℝ} {a₀ : ℝ}
    (hb : ∀ n, 0 < b n) (ha₀ : aStar < a₀) (ha_lim : Tendsto a atTop (𝓝 a₀))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n)) :
    ∃ (u₀ : H₀¹(⊤Ω[2])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[2]),
      StrictMono φ ∧ IsNLSMinimizer 2 a₀ 1 u₀ ∧
        Tendsto (fun k ↦ W1p0.translateUniv (y k)
          (W1p0.fiberDilateUniv (√(b (φ k))) (Real.sqrt_pos.mpr (hb (φ k))) (u (φ k))))
          atTop (𝓝 u₀) :=
  subseq_tendsto_2d_of_unit_b ha₀ ha_lim fun n ↦
    (isNLSMinimizer_2d_scaling (a n) (hb n) (u n)).mp (hu n)

end CubicQuintic2DSubcriticalLimit

section Cubic2DCriticalLimit

/-- Critical 2D rescaling parameter
$\ell = \frac{2 \|Q_0\|_{L^6}^6 b}{3 \|Q_0\|_{L^4}^4 (a - a_*)}$ governing the collapse profile
as $a \searrow a_*$. -/
def cubic2dScale (Q₀ : H₀¹(⊤Ω[2])) (a b : ℝ) : ℝ :=
  (2 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6) * b) /
    (3 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4) * (a - aStar))

/-- Definitional equality for `cubic2dScale`. -/
theorem cubic2dScale_def (Q₀ : H₀¹(⊤Ω[2])) (a b : ℝ) :
    cubic2dScale Q₀ a b =
      (2 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6) * b) /
        (3 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4) * (a - aStar)) := by rfl

private lemma cubic2dScale_pos_alg {i4 i6 a aS b : ℝ} (hi4 : 0 < i4) (hi6 : 0 < i6)
    (ha : aS < a) (hb : 0 < b) :
    0 < (2 * i6 * b) / (3 * i4 * (a - aS)) := by
  have hsub : 0 < a - aS := sub_pos.mpr ha
  positivity

/-- Strict positivity of `cubic2dScale Q₀ a b` for $Q_0 \in S_1(\mathbb{R}^2)$, $a > a_*$, and
$b > 0$. -/
theorem cubic2dScale_pos {Q₀ : H₀¹(⊤Ω[2])} (hQ₀ : Q₀ ∈ massSphere ⊤Ω[2] 1)
    {a b : ℝ} (ha : aStar < a) (hb : 0 < b) :
    0 < cubic2dScale Q₀ a b := by
  rw [cubic2dScale_def]
  exact cubic2dScale_pos_alg
    (integral_even_pow_pos_of_mem_massSphere (by decide) (by decide) hQ₀
      (integrable_pow_four_value (by decide) (by decide) Q₀))
    (integral_even_pow_pos_of_mem_massSphere (by decide) (by decide) hQ₀
      (integrable_pow_six_value (by decide) (by decide) Q₀))
    ha hb

private lemma cubic_2d_trial_alg {a b aS g i4 i6 ℓ t : ℝ} (hb : 0 < b) (hℓ : 0 < ℓ)
    (hi6 : 0 < i6) (hg : g ^ 2 = (aS / 2) * i4)
    (hℓ_eq : ℓ = (2 * i6 * b) / (3 * i4 * (a - aS))) (ht : t = (√ℓ)⁻¹) :
    t ^ 2 * g ^ 2 - t ^ 2 * (a / 2) * i4 + t ^ (2 * 2) * (b / 6) * i6 =
      -(3 * i4 ^ 2 * (a - aS) ^ 2) / (8 * i6 * b) := by
  have ht2 : t ^ 2 = (3 * i4 * (a - aS)) / (2 * i6 * b) := by
    rw [ht, inv_pow, Real.sq_sqrt hℓ.le, hℓ_eq, inv_div]
  have ht4 : t ^ (2 * 2) = (t ^ 2) ^ 2 := by ring
  rw [hg, ht4, ht2]
  field_simp [hi6.ne', hb.ne']
  ring

private lemma nlsInfEnergy_cubic_2d_upper_of_scale {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b ℓ : ℝ} (hb : 0 < b) (hℓ : 0 < ℓ) (hℓ_eq : ℓ = cubic2dScale Q₀ a b) :
    nlsInfEnergy 2 a b ≤
      -(3 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4) ^ 2 * (a - aStar) ^ 2) /
        (8 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6) * b) := by
  have ht : 0 < (√ℓ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hℓ)
  have hmem : W1p0.fiberDilateUniv (√ℓ)⁻¹ ht Q₀ ∈ massSphere ⊤Ω[2] 1 :=
    (fiberDilateUniv_mem_massSphere_iff (√ℓ)⁻¹ ht).mpr hQ₀_mem
  have hbdd := bddBelow_nlsEnergy_massSphere_2d a hb.le (Or.inl hb)
  have hinf := nlsInfEnergy_le_of_mem_massSphere hbdd hmem
  have hfib := nlsEnergy_fiberDilateUniv a b ht Q₀
  have h6 : 0 < ∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6 :=
    integral_even_pow_pos_of_mem_massSphere (by decide) (by decide) hQ₀_mem
      (integrable_pow_six_value (by decide) (by decide) Q₀)
  have hg : ‖W1p.gradient (Q₀ : H¹(⊤Ω[2]))‖ ^ 2 =
      (aStar / 2) * ∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4 := by
    have hopt := (isWeinsteinOptimizer_iff.mp hQ₀_opt).2
    rw [mem_massSphere_iff.mp hQ₀_mem, one_pow, mul_one] at hopt
    exact hopt.symm
  exact hinf.trans_eq (hfib.trans (cubic_2d_trial_alg hb hℓ h6 hg
    (hℓ_eq.trans (cubic2dScale_def Q₀ a b)) rfl))

/-- **Variational upper bound in the 2D critical cubic regime**: for any unit-mass Weinstein
optimizer $Q_0$, $a > a_*$, and $b > 0$,
$E_{a,b}^{\mathrm{NLS}} \le -\frac{3 \|Q_0\|_{L^4}^8 (a - a_*)^2}{8 \|Q_0\|_{L^6}^6 b}$. -/
theorem nlsInfEnergy_cubic_2d_upper_bound {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℝ} (ha : aStar < a) (hb : 0 < b) :
    nlsInfEnergy 2 a b ≤
      -(3 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4) ^ 2 * (a - aStar) ^ 2) /
        (8 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6) * b) :=
  nlsInfEnergy_cubic_2d_upper_of_scale hQ₀_mem hQ₀_opt hb
    (cubic2dScale_pos hQ₀_mem ha hb) rfl

end Cubic2DCriticalLimit

end Papers.arxiv_2608_29876
