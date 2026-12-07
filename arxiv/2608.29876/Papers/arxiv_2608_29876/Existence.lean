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

import PaperLib.Analysis.SemilinearEllipticSplitting.BrezisLieb

/-!
# Strict Negativity, Variational Compactness, and Existence of NLS Minimizers

Strict negativity $E_{a,b}^{\mathrm{NLS}} < 0$, uniform $H^1(\mathbb{R}^d)$ coercivity bounds
for bounded-energy sequences with varying interaction parameters, a general Lions non-vanishing
plus Brezis--Lieb compactness theorem for minimizing sequences $(u_n)$ with $(a_n, b_n) \to
(a_0, b_0)$, and existence of ground-state minimizers for the 1D and 2D cubic--quintic
nonlinear Schrödinger variational problem $E_{a,b}^{\mathrm{NLS}}$.

## Main declarations

* `nlsInfEnergy_neg_1d`, `nlsInfEnergy_neg_2d`,
  `nlsInfEnergy_neg`,
  `exists_mem_massSphere_nlsEnergy_neg_2d`: strict negativity of the NLS energy
  infimum $E_{a,b}^{\mathrm{NLS}} < 0$ in dimensions $d = 1$ ($a > 0, b \ge 0$) and $d = 2$
  ($a > a_*, b > 0$).
* `nlsEnergy_mono_params`,
  `uniform_h1_bound_of_nlsEnergy_le_1d`,
  `uniform_h1_bound_of_nlsEnergy_le_2d`,
  `uniform_h1_bound_of_nlsEnergy_le`: parameter monotonicity and uniform
  $H^1(\mathbb{R}^d)$ norm bounds along unit-mass energy-bounded sequences.
* `nls_compactness_of_tendsto_params`: Lions non-vanishing plus Brezis--Lieb
  strong $H^1(\mathbb{R}^d)$ compactness (up to translation and subsequence) toward a minimizer
  of $E_{a_0, b_0}^{\mathrm{NLS}}$ for sequences with $(a_n, b_n) \to (a_0, b_0)$ and
  $\mathcal{E}_{a_n, b_n}^{\mathrm{NLS}}[u_n] \to E_{a_0, b_0}^{\mathrm{NLS}}$.
* `exists_nlsMinimizer_1d`, `exists_nlsMinimizer_2d`,
  `exists_nlsMinimizer`: existence of unit-mass minimizers for
  $E_{a,b}^{\mathrm{NLS}}$.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{thm:existence}` (item `(i)`, `\label{thm:existence-2d}`) and `\label{sec:existence-nls}` —
  `nlsInfEnergy_neg_1d`, `nlsInfEnergy_neg_2d`,
  `nlsInfEnergy_neg`, `exists_nlsMinimizer_1d`,
  `exists_nlsMinimizer_2d`, `exists_nlsMinimizer`.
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

section StrictNegativity

private lemma integral_pow_four_pos_of_mem_massSphere {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {u : H₀¹(⊤Ω[d])} (hu : u ∈ massSphere ⊤Ω[d] 1) :
    0 < ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 := by
  have hint := integrable_pow_four_value hd1 hd2 u
  have hnn : 0 ≤ ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 :=
    integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 4) _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hae0 : (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 4) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ Even.pow_nonneg (by decide : Even 4) _) hint).mp
      h0.symm
  have hval0 : W1p.value (u : H¹(⊤Ω[d])) = 0 := by
    apply Lp.ext
    have hz : (0 : Lp ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))) =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[d] : Set ℝ^[d]))
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hae0, hz] with x hx hzx
    rw [hzx, Pi.zero_apply]
    exact (pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp hx
  have hmem := mem_massSphere_iff.mp hu
  rw [hval0, norm_zero] at hmem
  norm_num at hmem

private lemma fiber_neg_1d_alg {a b g i4 i6 t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hi4 : 0 < i4) (hi6 : 0 ≤ i6)
    (ht_eq : t = (a / 2 * i4) / (2 * (g ^ 2 + b / 6 * i6 + 1))) :
    t ^ 2 * g ^ 2 - t ^ 1 * (a / 2) * i4 + t ^ (2 * 1) * (b / 6) * i6 < 0 := by
  have hden : 0 < g ^ 2 + b / 6 * i6 + 1 := by positivity
  have ht_pos : 0 < t := by rw [ht_eq]; positivity
  have hfac : t ^ 2 * g ^ 2 - t ^ 1 * (a / 2) * i4 + t ^ (2 * 1) * (b / 6) * i6 =
      t * (t * (g ^ 2 + b / 6 * i6) - a / 2 * i4) := by ring
  rw [hfac]
  refine mul_neg_of_pos_of_neg ht_pos ?_
  have h1 : t * (g ^ 2 + b / 6 * i6) ≤ t * (g ^ 2 + b / 6 * i6 + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht_pos.le
  have h2 : t * (g ^ 2 + b / 6 * i6 + 1) = (a / 2 * i4) / 2 := by
    rw [ht_eq]
    field_simp [hden.ne']
  have h3 : 0 < a / 2 * i4 := by positivity
  calc t * (g ^ 2 + b / 6 * i6) - a / 2 * i4
      ≤ t * (g ^ 2 + b / 6 * i6 + 1) - a / 2 * i4 := sub_le_sub_right h1 _
    _ = (a / 2 * i4) / 2 - a / 2 * i4 := by rw [h2]
    _ < 0 := by linarith

/-- Strict negativity of the 1D cubic--quintic NLS energy infimum:
$E_{a,b}^{\mathrm{NLS}} < 0$ for all $a > 0$ and $b \ge 0$. -/
theorem nlsInfEnergy_neg_1d {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    nlsInfEnergy 1 a b < 0 := by
  obtain ⟨u, hu⟩ := exists_mem_massSphere (Omega := ⊤Ω[1]) ⟨0, trivial⟩ one_pos
  have hi4 := integral_pow_four_pos_of_mem_massSphere le_rfl (by decide) hu
  have hi6 : 0 ≤ ∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 6 :=
    integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 6) _
  let g : ℝ := ‖W1p.gradient (u : H¹(⊤Ω[1]))‖
  let i4 : ℝ := ∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 4
  let i6 : ℝ := ∫ x : ℝ^[1], W1p.value (u : H¹(⊤Ω[1])) x ^ 6
  let t : ℝ := (a / 2 * i4) / (2 * (g ^ 2 + b / 6 * i6 + 1))
  have ht : 0 < t := by positivity
  have hmem : W1p0.fiberDilateUniv t ht u ∈ massSphere ⊤Ω[1] 1 :=
    (fiberDilateUniv_mem_massSphere_iff t ht).mpr hu
  have heneg : nlsEnergy 1 a b (W1p0.fiberDilateUniv t ht u) < 0 := by
    rw [nlsEnergy_fiberDilateUniv a b ht u]
    exact fiber_neg_1d_alg ha hb hi4 hi6 rfl
  exact lt_of_le_of_lt
    (nlsInfEnergy_le_of_mem_massSphere (bddBelow_nlsEnergy_massSphere_1d a hb) hmem) heneg

private lemma fiber_neg_2d_alg {a b aS i6 t : ℝ} (haS : 0 < aS) (ha : aS < a) (hb : 0 ≤ b)
    (hi6 : 0 ≤ i6) (ht_sq : t ^ 2 = ((a - aS) / aS) / (2 * (b / 6 * i6 + 1))) :
    t ^ 2 * 1 - t ^ 2 * (a / 2) * (2 / aS) + t ^ (2 * 2) * (b / 6) * i6 < 0 := by
  have ht2_pos : 0 < t ^ 2 := by
    rw [ht_sq]
    have hnum : 0 < (a - aS) / aS := div_pos (sub_pos.mpr ha) haS
    positivity
  have hden : 0 < b / 6 * i6 + 1 := by positivity
  have hfac : t ^ 2 * 1 - t ^ 2 * (a / 2) * (2 / aS) + t ^ (2 * 2) * (b / 6) * i6 =
      t ^ 2 * (t ^ 2 * (b / 6 * i6) - (a - aS) / aS) := by
    field_simp [haS.ne']
    ring
  rw [hfac]
  refine mul_neg_of_pos_of_neg ht2_pos ?_
  have h1 : t ^ 2 * (b / 6 * i6) ≤ t ^ 2 * (b / 6 * i6 + 1) := by gcongr; linarith
  have h2 : t ^ 2 * (b / 6 * i6 + 1) = ((a - aS) / aS) / 2 := by
    rw [ht_sq]
    field_simp [hden.ne']
  have h3 : 0 < (a - aS) / aS := div_pos (sub_pos.mpr ha) haS
  linarith

/-- Existence of a unit-mass 2D trial state with strictly negative cubic--quintic NLS energy
for every $a > a_*$ and $b \ge 0$. -/
theorem exists_mem_massSphere_nlsEnergy_neg_2d {a b : ℝ} (ha : aStar < a) (hb : 0 ≤ b) :
    ∃ u : H₀¹(⊤Ω[2]), u ∈ massSphere ⊤Ω[2] 1 ∧ nlsEnergy 2 a b u < 0 := by
  let Q₀ : H₀¹(⊤Ω[2]) := weinsteinNormalizedGroundState
  let i6 : ℝ := ∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6
  have hi6 : 0 ≤ i6 := weinsteinNormalizedGroundState_integral_pow_six_pos.le
  let s : ℝ := ((a - aStar) / aStar) / (2 * (b / 6 * i6 + 1))
  have hs : 0 < s := by
    have hnum : 0 < (a - aStar) / aStar := div_pos (sub_pos.mpr ha) aStar_pos
    positivity
  let t : ℝ := √s
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hmem : W1p0.fiberDilateUniv t ht Q₀ ∈ massSphere ⊤Ω[2] 1 :=
    (fiberDilateUniv_mem_massSphere_iff t ht).mpr weinsteinNormalizedGroundState_mem_massSphere
  refine ⟨W1p0.fiberDilateUniv t ht Q₀, hmem, ?_⟩
  rw [nlsEnergy_fiberDilateUniv a b ht Q₀, weinsteinNormalizedGroundState_norm_gradient_sq,
    weinsteinNormalizedGroundState_integral_pow_four]
  exact fiber_neg_2d_alg aStar_pos ha hb hi6 (Real.sq_sqrt hs.le)

/-- Strict negativity of the 2D cubic--quintic NLS energy infimum:
$E_{a,b}^{\mathrm{NLS}} < 0$ for all $a > a_*$ and $b > 0$. -/
theorem nlsInfEnergy_neg_2d {a b : ℝ} (ha : aStar < a) (hb : 0 < b) :
    nlsInfEnergy 2 a b < 0 := by
  obtain ⟨u, hmem, heneg⟩ := exists_mem_massSphere_nlsEnergy_neg_2d ha hb.le
  exact lt_of_le_of_lt
    (nlsInfEnergy_le_of_mem_massSphere (bddBelow_nlsEnergy_massSphere_2d a hb.le (Or.inl hb)) hmem)
    heneg

/-- Strict negativity $E_{a,b}^{\mathrm{NLS}} < 0$ in dimensions $d \in \{1, 2\}$ under the
parameter regime $a > 0, b \ge 0$ ($d = 1$) or $a > a_*, b > 0$ ($d = 2$). -/
theorem nlsInfEnergy_neg {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℝ}
    (hreg : (d = 1 ∧ 0 < a ∧ 0 ≤ b) ∨ (d = 2 ∧ aStar < a ∧ 0 < b)) :
    nlsInfEnergy d a b < 0 := by
  by_cases hd : d = 1
  · subst hd
    rcases hreg with ⟨_, ha, hb⟩ | ⟨h12, _⟩
    · exact nlsInfEnergy_neg_1d ha hb
    · norm_num at h12
  · have hd2_eq : d = 2 := by omega
    subst hd2_eq
    rcases hreg with ⟨h21, _⟩ | ⟨_, ha, hb⟩
    · norm_num at h21
    · exact nlsInfEnergy_neg_2d ha hb

end StrictNegativity

section UniformH1Bounds

/-- Parameter monotonicity of `nlsEnergy`: increasing the attractive parameter $a$ or decreasing
the repulsive parameter $b$ decreases $\mathcal{E}_{a,b}^{\mathrm{NLS}}[u]$. -/
theorem nlsEnergy_mono_params {d : ℕ} {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (u : H₀¹(⊤Ω[d])) :
    nlsEnergy d a₂ b₁ u ≤ nlsEnergy d a₁ b₂ u := by
  rw [nlsEnergy_def, nlsEnergy_def]
  have h4 : 0 ≤ ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 :=
    integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 4) _
  have h6 : 0 ≤ ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 :=
    integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 6) _
  have ha' : (a₁ / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) ≤
      (a₂ / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) := by gcongr
  have hb' : (b₁ / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) ≤
      (b₂ / 6) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) := by gcongr
  linarith

private lemma norm_le_sqrt_add_grad_bound {d : ℕ} {u : H₀¹(⊤Ω[d])}
    (hu : u ∈ massSphere ⊤Ω[d] 1) {B : ℝ}
    (hgrad : ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 ≤ B) :
    ‖u‖ ≤ √(max (1 + B) 0) := by
  have hsq : ‖u‖ ^ 2 ≤ max (1 + B) 0 := by
    rw [W1p0.norm_sq_eq, mem_massSphere_iff.mp hu]
    exact (by linarith : (1 : ℝ) ^ 2 + ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 ≤ 1 + B).trans
      (le_max_left _ _)
  calc ‖u‖ = √(‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
    _ ≤ √(max (1 + B) 0) := Real.sqrt_le_sqrt hsq

/-- Uniform $H^1(\mathbb{R})$ norm bound for unit-mass sequences with bounded 1D NLS energy
whenever $a_n \le A$ and $b_n \ge 0$. -/
theorem uniform_h1_bound_of_nlsEnergy_le_1d {a b : ℕ → ℝ} {A C₁ : ℝ}
    (ha : ∀ n, a n ≤ A) (hb : ∀ n, 0 ≤ b n) {u : ℕ → H₀¹(⊤Ω[1])}
    (hu_sph : ∀ n, u n ∈ massSphere ⊤Ω[1] 1)
    (hE : ∀ n, nlsEnergy 1 (a n) (b n) (u n) ≤ C₁) :
    ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  obtain ⟨C, _, hcoerc⟩ := exists_nlsEnergy_coercive_1d A 0
  refine ⟨√(max (1 + 2 * (C + C₁)) 0), fun n ↦ ?_⟩
  have hmono := nlsEnergy_mono_params (ha n) (hb n) (u n)
  have hc := hcoerc (u n) (hu_sph n)
  simp only [zero_div, zero_mul, add_zero] at hc
  have hgrad : ‖W1p.gradient (u n : H¹(⊤Ω[1]))‖ ^ 2 ≤ 2 * (C + C₁) := by
    linarith [hE n]
  exact norm_le_sqrt_add_grad_bound (hu_sph n) hgrad

/-- Uniform $H^1(\mathbb{R}^2)$ norm bound for unit-mass sequences with bounded 2D NLS energy
whenever $a_n \le A$ and $0 < b_{\mathrm{low}} \le b_n$. -/
theorem uniform_h1_bound_of_nlsEnergy_le_2d {a b : ℕ → ℝ} {A b_low C₁ : ℝ}
    (ha : ∀ n, a n ≤ A) (hb_low : 0 < b_low) (hb : ∀ n, b_low ≤ b n)
    {u : ℕ → H₀¹(⊤Ω[2])} (hu_sph : ∀ n, u n ∈ massSphere ⊤Ω[2] 1)
    (hE : ∀ n, nlsEnergy 2 (a n) (b n) (u n) ≤ C₁) :
    ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  obtain ⟨C, _, hcoerc⟩ := exists_nlsEnergy_coercive_2d A hb_low
  refine ⟨√(max (1 + (C + C₁)) 0), fun n ↦ ?_⟩
  have hmono := nlsEnergy_mono_params (ha n) (hb n) (u n)
  have hc := hcoerc (u n) (hu_sph n)
  have h6 : 0 ≤ (b_low / 12) * ∫ x : ℝ^[2], W1p.value (u n : H¹(⊤Ω[2])) x ^ 6 :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 6) _)
  have hgrad : ‖W1p.gradient (u n : H¹(⊤Ω[2]))‖ ^ 2 ≤ C + C₁ := by
    linarith [hE n]
  exact norm_le_sqrt_add_grad_bound (hu_sph n) hgrad

/-- Unified uniform $H^1(\mathbb{R}^d)$ norm bound for unit-mass energy-bounded sequences in
dimensions $d \in \{1, 2\}$. -/
theorem uniform_h1_bound_of_nlsEnergy_le {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b : ℕ → ℝ} {A C₁ : ℝ} (ha : ∀ n, a n ≤ A)
    (hb : (d = 1 ∧ ∀ n, 0 ≤ b n) ∨ (d = 2 ∧ ∃ b_low > 0, ∀ n, b_low ≤ b n))
    {u : ℕ → H₀¹(⊤Ω[d])} (hu_sph : ∀ n, u n ∈ massSphere ⊤Ω[d] 1)
    (hE : ∀ n, nlsEnergy d (a n) (b n) (u n) ≤ C₁) :
    ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  by_cases hd : d = 1
  · subst hd
    rcases hb with ⟨_, hb_nn⟩ | ⟨h12, _⟩
    · exact uniform_h1_bound_of_nlsEnergy_le_1d ha hb_nn hu_sph hE
    · norm_num at h12
  · have hd2_eq : d = 2 := by omega
    subst hd2_eq
    rcases hb with ⟨h21, _⟩ | ⟨_, b_low, hb_low, hb_ge⟩
    · norm_num at h21
    · exact uniform_h1_bound_of_nlsEnergy_le_2d ha hb_low hb_ge hu_sph hE

end UniformH1Bounds

section Compactness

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

private lemma bddBelow_nlsEnergy_of_reg {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a₀ b₀ : ℝ}
    (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀)) :
    BddBelow (nlsEnergy d a₀ b₀ '' massSphere ⊤Ω[d] 1) := by
  by_cases hd : d = 1
  · subst hd
    rcases hreg with ⟨_, _, hb₀⟩ | ⟨h12, _⟩
    · exact bddBelow_nlsEnergy_massSphere_1d a₀ hb₀
    · norm_num at h12
  · have hd2_eq : d = 2 := by omega
    subst hd2_eq
    rcases hreg with ⟨h21, _⟩ | ⟨_, _, hb₀⟩
    · norm_num at h21
    · exact bddBelow_nlsEnergy_massSphere_2d a₀ hb₀.le (Or.inl hb₀)

private lemma reg_params_pos {d : ℕ} {a₀ b₀ : ℝ}
    (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀)) :
    0 < a₀ ∧ 0 ≤ b₀ := by
  rcases hreg with ⟨_, ha₀, hb₀⟩ | ⟨_, ha₀, hb₀⟩
  · exact ⟨ha₀, hb₀⟩
  · exact ⟨aStar_pos.trans ha₀, hb₀.le⟩

private lemma integral_pow_four_le_of_norm_le {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (M : ℝ) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ u : H₀¹(⊤Ω[d]), ‖u‖ ≤ M →
      (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) ≤ C₄ := by
  obtain ⟨C, hC, hglob⟩ := exists_global_sobolev_rpow_le (isEnergySubcritical_of_le_two hd1 hd2
    (by norm_num : (2 : ℝ) < 4))
  refine ⟨C * M ^ 4, mul_nonneg hC (Even.pow_nonneg (by decide : Even 4) _), fun u hu ↦ ?_⟩
  have h1 := (hglob u).2.2
  simp_rw [abs_rpow_four_eq] at h1
  have hpow : ‖u‖ ^ (4 : ℝ) ≤ M ^ (4 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg u) hu (by norm_num)
  have hM4 : M ^ (4 : ℝ) = M ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h1.trans ((mul_le_mul_of_nonneg_left hpow hC).trans_eq (by rw [hM4]))

private lemma integral_pow_six_le_of_norm_le {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (M : ℝ) :
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧ ∀ u : H₀¹(⊤Ω[d]), ‖u‖ ≤ M →
      (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) ≤ C₆ := by
  obtain ⟨C, hC, hglob⟩ := exists_global_sobolev_rpow_le (isEnergySubcritical_of_le_two hd1 hd2
    (by norm_num : (2 : ℝ) < 6))
  refine ⟨C * M ^ 6, mul_nonneg hC (Even.pow_nonneg (by decide : Even 6) _), fun u hu ↦ ?_⟩
  have h1 := (hglob u).2.2
  simp_rw [abs_rpow_six_eq] at h1
  have hpow : ‖u‖ ^ (6 : ℝ) ≤ M ^ (6 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg u) hu (by norm_num)
  have hM6 : M ^ (6 : ℝ) = M ^ 6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h1.trans ((mul_le_mul_of_nonneg_left hpow hC).trans_eq (by rw [hM6]))

private lemma tendsto_nlsEnergy_fixed_params {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a₀ b₀ : ℝ} {a b : ℕ → ℝ} (ha_lim : Tendsto a atTop (𝓝 a₀))
    (hb_lim : Tendsto b atTop (𝓝 b₀)) {u : ℕ → H₀¹(⊤Ω[d])} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M)
    (hu_energy : Tendsto (fun n ↦ nlsEnergy d (a n) (b n) (u n)) atTop
      (𝓝 (nlsInfEnergy d a₀ b₀))) :
    Tendsto (fun n ↦ nlsEnergy d a₀ b₀ (u n)) atTop (𝓝 (nlsInfEnergy d a₀ b₀)) := by
  obtain ⟨C₄, hC₄, hbd4⟩ := integral_pow_four_le_of_norm_le hd1 hd2 M
  obtain ⟨C₆, hC₆, hbd6⟩ := integral_pow_six_le_of_norm_le hd1 hd2 M
  have hdiff4 : Tendsto (fun n ↦ ((a n - a₀) / 2) *
      (∫ x : ℝ^[d], W1p.value (u n : H¹(⊤Ω[d])) x ^ 4)) atTop (𝓝 0) := by
    have ha0 : Tendsto (fun n ↦ |a n - a₀| / 2 * C₄) atTop (𝓝 0) := by
      have ha_sub : Tendsto (fun n ↦ a n - a₀) atTop (𝓝 0) := by
        simpa only [sub_self] using ha_lim.sub_const a₀
      have hsub : Tendsto (fun n ↦ |a n - a₀|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using
          (continuous_abs.tendsto (0 : ℝ)).comp ha_sub
      simpa only [zero_div, zero_mul] using (hsub.div_const 2).mul_const C₄
    refine squeeze_zero_norm (fun n ↦ ?_) ha0
    have h4_nn : 0 ≤ ∫ x : ℝ^[d], W1p.value (u n : H¹(⊤Ω[d])) x ^ 4 :=
      integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 4) _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg h4_nn]
    exact mul_le_mul_of_nonneg_left (hbd4 (u n) (hM n)) (by positivity)
  have hdiff6 : Tendsto (fun n ↦ ((b₀ - b n) / 6) *
      (∫ x : ℝ^[d], W1p.value (u n : H¹(⊤Ω[d])) x ^ 6)) atTop (𝓝 0) := by
    have hb0 : Tendsto (fun n ↦ |b₀ - b n| / 6 * C₆) atTop (𝓝 0) := by
      have hb_sub : Tendsto (fun n ↦ b₀ - b n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := b₀)).sub hb_lim
      have hsub : Tendsto (fun n ↦ |b₀ - b n|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using
          (continuous_abs.tendsto (0 : ℝ)).comp hb_sub
      simpa only [zero_div, zero_mul] using (hsub.div_const 6).mul_const C₆
    refine squeeze_zero_norm (fun n ↦ ?_) hb0
    have h6_nn : 0 ≤ ∫ x : ℝ^[d], W1p.value (u n : H¹(⊤Ω[d])) x ^ 6 :=
      integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 6) _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_nonneg h6_nn]
    exact mul_le_mul_of_nonneg_left (hbd6 (u n) (hM n)) (by positivity)
  have hcomb : Tendsto (fun n ↦ nlsEnergy d (a n) (b n) (u n) +
      (((a n - a₀) / 2) * (∫ x : ℝ^[d], W1p.value (u n : H¹(⊤Ω[d])) x ^ 4) +
        ((b₀ - b n) / 6) * (∫ x : ℝ^[d], W1p.value (u n : H¹(⊤Ω[d])) x ^ 6))) atTop
      (𝓝 (nlsInfEnergy d a₀ b₀)) := by
    simpa only [add_zero] using hu_energy.add (hdiff4.add hdiff6)
  refine hcomb.congr fun n ↦ ?_
  rw [nlsEnergy_def, nlsEnergy_def]
  ring

private lemma real_pow_four_eq_abs (y : ℝ) : y ^ 4 = |y| ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]

private lemma real_pow_six_eq_abs (y : ℝ) : y ^ 6 = |y| ^ 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]

private lemma real_pow_four_le_mul_cube_add_pow_six {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    t ^ 4 ≤ A * t ^ 3 + (A ^ 2)⁻¹ * t ^ 6 := by
  rcases le_total t A with hle | hge
  · have h1 : t ^ 4 ≤ A * t ^ 3 := by
      calc t ^ 4 = t * t ^ 3 := by ring
        _ ≤ A * t ^ 3 := mul_le_mul_of_nonneg_right hle (pow_nonneg ht 3)
    have h2 : 0 ≤ (A ^ 2)⁻¹ * t ^ 6 := by positivity
    linarith
  · have h1 : 1 ≤ t ^ 2 * (A ^ 2)⁻¹ := by
      rw [← mul_inv_cancel₀ (pow_pos hA 2).ne']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hge 2) (by positivity)
    have h2 : t ^ 4 ≤ (A ^ 2)⁻¹ * t ^ 6 := by
      calc t ^ 4 = t ^ 4 * 1 := (mul_one _).symm
        _ ≤ t ^ 4 * (t ^ 2 * (A ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (pow_nonneg ht 4)
        _ = (A ^ 2)⁻¹ * t ^ 6 := by ring
    have h3 : 0 ≤ A * t ^ 3 := by positivity
    linarith

private lemma pow_four_le_mul_abs_cube_add_pow_six {A y : ℝ} (hA : 0 < A) :
    y ^ 4 ≤ A * |y| ^ (3 : ℝ) + (A ^ 2)⁻¹ * y ^ 6 := by
  rw [real_pow_four_eq_abs, real_pow_six_eq_abs, abs_rpow_three_eq_cube]
  exact real_pow_four_le_mul_cube_add_pow_six hA (abs_nonneg _)

private lemma integral_le_const_mul_add_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} {c₁ c₂ : ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hpw : ∀ x, f x ≤ c₁ * g x + c₂ * h x) :
    (∫ x, f x ∂μ) ≤ c₁ * (∫ x, g x ∂μ) + c₂ * (∫ x, h x ∂μ) := by
  have h1 := integral_mono hf ((hg.const_mul c₁).add (hh.const_mul c₂)) hpw
  have h2 : (∫ x, (c₁ * g x + c₂ * h x) ∂μ) = c₁ * (∫ x, g x ∂μ) + c₂ * (∫ x, h x ∂μ) :=
    (integral_add (hg.const_mul c₁) (hh.const_mul c₂)).trans
      (congrArg₂ (· + ·) (integral_const_mul c₁ g) (integral_const_mul c₂ h))
  exact h1.trans_eq h2

private lemma integral_cube_lower_bound_2d {M η₄ : ℝ} (hη₄ : 0 < η₄) :
    ∃ η₃ : ℝ, 0 < η₃ ∧ ∀ u : H₀¹(⊤Ω[2]), ‖u‖ ≤ M →
      η₄ ≤ (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) →
      η₃ ≤ ∫ x : ℝ^[2], |W1p.value (u : H¹(⊤Ω[2])) x| ^ (3 : ℝ) := by
  obtain ⟨C₆, hC₆, hbd6⟩ := integral_pow_six_le_of_norm_le (d := 2) (by decide) (by decide) M
  let A : ℝ := √(2 * (C₆ + 1) / η₄)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = 2 * (C₆ + 1) / η₄ := Real.sq_sqrt (by positivity)
  refine ⟨η₄ / (2 * A), by positivity, fun u hu h4 ↦ ?_⟩
  have hsub23 : IsEnergySubcritical 2 3 :=
    isEnergySubcritical_of_le_two (d := 2) (by decide) le_rfl (by norm_num)
  have hint3 : Integrable (fun x : ℝ^[2] ↦ |W1p.value (u : H¹(⊤Ω[2])) x| ^ (3 : ℝ)) volume :=
    ((exists_global_sobolev_rpow_le hsub23).choose_spec.2 u).2.1
  have hint4 : Integrable (fun x : ℝ^[2] ↦ W1p.value (u : H¹(⊤Ω[2])) x ^ 4) volume :=
    integrable_pow_four_value (by decide) (by decide) u
  have hint6 : Integrable (fun x : ℝ^[2] ↦ W1p.value (u : H¹(⊤Ω[2])) x ^ 6) volume :=
    integrable_pow_six_value (by decide) (by decide) u
  have hpw : ∀ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 ≤
      A * |W1p.value (u : H¹(⊤Ω[2])) x| ^ (3 : ℝ) +
        (A ^ 2)⁻¹ * W1p.value (u : H¹(⊤Ω[2])) x ^ 6 := fun x ↦
    pow_four_le_mul_abs_cube_add_pow_six hA
  have hint_le := integral_le_const_mul_add_const_mul hint4 hint3 hint6 hpw
  have h6_bound : (A ^ 2)⁻¹ * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6) ≤ η₄ / 2 := by
    calc (A ^ 2)⁻¹ * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6)
        ≤ (A ^ 2)⁻¹ * (C₆ + 1) := by
          gcongr; exact (hbd6 u hu).trans (le_add_of_nonneg_right zero_le_one)
      _ = η₄ / 2 := by
          rw [hA2]
          field_simp [hη₄.ne', (show 0 < C₆ + 1 by positivity).ne']
  have hmul : η₄ / 2 ≤ A * ∫ x : ℝ^[2], |W1p.value (u : H¹(⊤Ω[2])) x| ^ (3 : ℝ) := by linarith
  exact (div_le_iff₀' (mul_pos zero_lt_two hA)).mpr (by linarith)

private lemma exists_lions_shift_of_rpow_lower {d : ℕ} {p η M : ℝ}
    (hp : IsMassSubcritical d p) (hη : 0 < η) (hM : 0 < M)
    {u : ℕ → H₀¹(⊤Ω[d])} (hnorm : ∀ n, ‖u n‖ ≤ M)
    (hlower : ∀ n, η ≤ ∫ x : ℝ^[d], |W1p.value (u n : H¹(⊤Ω[d])) x| ^ p) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ n : ℕ, ∃ y : ℝ^[d],
      δ ≤ ∫ x in ball y R, W1p.value (u n : H¹(⊤Ω[d])) x ^ 2 := by
  obtain ⟨R, C_L, θ, hR, hCL, hθ0, hθ1, hlions⟩ := exists_lions_nonvanishing_estimate hp
  have hp0 : 0 < p := zero_lt_two.trans (isMassSubcritical_iff.mp hp).2.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hα_pos : 0 < p * (1 - θ) / 2 := by positivity
  have hc₀_pos : 0 < η / (C_L * (M ^ 2) ^ (p * θ / 2)) := by positivity
  let δ₀ : ℝ := (η / (C_L * (M ^ 2) ^ (p * θ / 2))) ^ (1 / (p * (1 - θ) / 2))
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hc₀_pos _
  refine ⟨R, δ₀ / 2, hR, half_pos hδ₀_pos, fun n ↦ ?_⟩
  have hsq_int : Integrable (fun x : ℝ^[d] ↦ W1p.value (u n : H¹(⊤Ω[d])) x ^ 2) volume :=
    integrable_pow_two_value (u n)
  have hbdd_y : BddAbove (range fun y : ℝ^[d] ↦
      ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2) := by
    have hsq_abs : Integrable (fun x : ℝ^[d] ↦ |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2) volume := by
      simpa only [sq_abs] using hsq_int
    exact ⟨∫ x : ℝ^[d], |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2, by
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral hsq_abs (Eventually.of_forall fun x ↦ sq_nonneg _)⟩
  have hSn_nn : 0 ≤ ⨆ y : ℝ^[d], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2 :=
    le_ciSup_of_le hbdd_y 0 (setIntegral_nonneg isOpen_ball.measurableSet fun x _ ↦ sq_nonneg _)
  have hden : 0 < C_L * (M ^ 2) ^ (p * θ / 2) :=
    mul_pos hCL (Real.rpow_pos_of_pos (sq_pos_of_pos hM) _)
  have hSn_pow : η / (C_L * (M ^ 2) ^ (p * θ / 2)) ≤
      (⨆ y : ℝ^[d], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2) ^
        (p * (1 - θ) / 2) := by
    have hMn : (‖u n‖ ^ 2) ^ (p * θ / 2) ≤ (M ^ 2) ^ (p * θ / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hnorm n) 2)
        (by positivity)
    have h1 : η ≤ C_L *
        (⨆ y : ℝ^[d], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2) ^
          (p * (1 - θ) / 2) *
        (M ^ 2) ^ (p * θ / 2) :=
      (hlower n).trans ((hlions (u n)).trans (by gcongr))
    rw [mul_right_comm] at h1
    exact (div_le_iff₀ hden).mpr (by linarith)
  have hSn_ge : δ₀ ≤ ⨆ y : ℝ^[d], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2 := by
    have h1 := Real.rpow_le_rpow hc₀_pos.le hSn_pow (one_div_pos.mpr hα_pos).le
    rw [← Real.rpow_mul hSn_nn, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h1
    exact h1
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup
    (by linarith : δ₀ / 2 < ⨆ y : ℝ^[d], ∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2)
  refine ⟨y, ?_⟩
  have heq : (∫ x in ball y R, |W1p.value (u n : H¹(⊤Ω[d])) x| ^ 2) =
      ∫ x in ball y R, W1p.value (u n : H¹(⊤Ω[d])) x ^ 2 := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
    exact sq_abs _
  rw [← heq]
  exact hy.le

private lemma integral_ball_translateUniv_neg {d : ℕ} (R : ℝ) (y : ℝ^[d]) (u : H₀¹(⊤Ω[d])) :
    ∫ x in ball (y : ℝ^[d]) R, W1p.value (u : H¹(⊤Ω[d])) x ^ 2 =
      ∫ x in ball (0 : ℝ^[d]) R,
        W1p.value ((W1p0.translateUniv (-y) u : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 2 := by
  have hpre : (fun x : ℝ^[d] ↦ x + y) ⁻¹' ball y R = ball (0 : ℝ^[d]) R := by
    ext x; simp [Metric.mem_ball, dist_eq_norm]
  have hshift : ∫ x in ball y R, W1p.value (u : H¹(⊤Ω[d])) x ^ 2 =
      ∫ x in ball (0 : ℝ^[d]) R, W1p.value (u : H¹(⊤Ω[d])) (x + y) ^ 2 := by
    rw [← hpre]
    exact ((measurePreserving_add_right (volume : Measure ℝ^[d])
      y).setIntegral_preimage_emb (measurableEmbedding_addRight _)
      (fun x ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ 2) (ball y R)).symm
  rw [hshift]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (W1p0.value_translateUniv_ae (-y) u)] with x hx
  rw [hx, sub_neg_eq_add]

private lemma nlsEnergy_lower_quartic {d : ℕ} {a b E : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {u : H₀¹(⊤Ω[d])} (hE : nlsEnergy d a b u ≤ E) :
    (-E) / a * 2 ≤ ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 := by
  rw [nlsEnergy_def] at hE
  have hg : 0 ≤ ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 := sq_nonneg _
  have h6 : 0 ≤ (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6 :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 6) _)
  have hmul : -E ≤ (a / 2) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4 := by linarith
  have hdiv : (-E) / (a / 2) = (-E) / a * 2 := by field_simp [ha.ne']
  exact hdiv ▸ (div_le_iff₀' (half_pos ha)).mpr hmul

private lemma exists_unshifted_nonvanishing_tail {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a₀ b₀ : ℝ} (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀))
    {u : ℕ → H₀¹(⊤Ω[d])} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M)
    (hu_energy : Tendsto (fun n ↦ nlsEnergy d a₀ b₀ (u n)) atTop (𝓝 (nlsInfEnergy d a₀ b₀))) :
    ∃ (N₀ : ℕ) (R δ : ℝ) (z : ℕ → ℝ^[d]), 0 < R ∧ 0 < δ ∧
      ∀ k, δ ≤ ∫ x in ball (z k) R, W1p.value (u (k + N₀) : H¹(⊤Ω[d])) x ^ 2 := by
  have hEneg : nlsInfEnergy d a₀ b₀ < 0 := nlsInfEnergy_neg hd1 hd2 hreg
  obtain ⟨ha₀, hb₀⟩ := reg_params_pos hreg
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hu_energy).2 (nlsInfEnergy d a₀ b₀ / 2) (by linarith))
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_shift : ∀ k, ‖u (k + N₀)‖ ≤ M' := fun k ↦ (hM (k + N₀)).trans (le_max_left M 1)
  let η₄ : ℝ := (-nlsInfEnergy d a₀ b₀) / a₀
  have hη₄ : 0 < η₄ := div_pos (neg_pos.mpr hEneg) ha₀
  have h4_lower : ∀ k, η₄ ≤ ∫ x : ℝ^[d], W1p.value (u (k + N₀) : H¹(⊤Ω[d])) x ^ 4 := fun k ↦ by
    have hq := nlsEnergy_lower_quartic ha₀ hb₀ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
    have heq : (-(nlsInfEnergy d a₀ b₀ / 2)) / a₀ * 2 = η₄ := by
      dsimp [η₄]; field_simp [ha₀.ne']
    exact (le_of_eq heq.symm).trans hq
  have hlions_ex : ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ k : ℕ, ∃ y : ℝ^[d],
      δ ≤ ∫ x in ball y R, W1p.value (u (k + N₀) : H¹(⊤Ω[d])) x ^ 2 := by
    by_cases hd : d = 1
    · subst hd
      have hsub : IsMassSubcritical 1 4 := isMassSubcritical_iff.mpr
        ⟨le_rfl, by norm_num, by rw [massCriticalExponent_def]; norm_num⟩
      exact exists_lions_shift_of_rpow_lower hsub hη₄ hM' hM_shift fun k ↦
        (h4_lower k).trans_eq (integral_congr_ae (Eventually.of_forall fun x ↦
          (abs_rpow_four_eq _).symm))
    · have hd2_eq : d = 2 := by omega
      subst hd2_eq
      have hsub : IsMassSubcritical 2 3 := isMassSubcritical_iff.mpr
        ⟨by decide, by norm_num, by rw [massCriticalExponent_def]; norm_num⟩
      obtain ⟨η₃, hη₃, h3_lower⟩ := integral_cube_lower_bound_2d (M := M') hη₄
      exact exists_lions_shift_of_rpow_lower hsub hη₃ hM' hM_shift
        fun k ↦ h3_lower (u (k + N₀)) (hM_shift k) (h4_lower k)
  obtain ⟨R, δ, hR, hδ, hy_ex⟩ := hlions_ex
  choose z hz using hy_ex
  exact ⟨N₀, R, δ, z, hR, hδ, hz⟩

private lemma norm_value_pos_of_ball_lower {d : ℕ} {R δ : ℝ} (hδ : 0 < δ)
    {w : ℕ → H₀¹(⊤Ω[d])} {u₀ : H₀¹(⊤Ω[d])}
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₀¹(⊤Ω[d]) (w k)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[d]) u₀)))
    (hw_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[d]) R,
      W1p.value (w k : H¹(⊤Ω[d])) x ^ 2) :
    0 < ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ∧ u₀ ≠ 0 := by
  have hrel := tendsto_setIntegral_sq_sub_zero_of_weak hw_weak R
  have hball_u₀ : δ ≤ 2 * ∫ x in ball (0 : ℝ^[d]) R, W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2 := by
    have hupper : ∀ k, δ ≤ 2 * (∫ x in ball (0 : ℝ^[d]) R,
        (W1p.value (w k : H¹(⊤Ω[d])) x - W1p.value (u₀ : H¹(⊤Ω[d])) x) ^ 2) +
        2 * ∫ x in ball (0 : ℝ^[d]) R, W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2 := by
      intro k
      have hint_diff : IntegrableOn (fun x : ℝ^[d] ↦
          (W1p.value (w k : H¹(⊤Ω[d])) x - W1p.value (u₀ : H¹(⊤Ω[d])) x) ^ 2)
          (ball (0 : ℝ^[d]) R) volume := by
        have hm := (Lp.memLp (W1p.value (w k : H¹(⊤Ω[d])) -
          W1p.value (u₀ : H¹(⊤Ω[d])))).integrable_sq
        simp only [Opens.coe_top, Measure.restrict_univ] at hm
        refine hm.integrableOn.congr_fun_ae ?_
        have hsub_ae := Lp.coeFn_sub
          (W1p.value (w k : H¹(⊤Ω[d]))) (W1p.value (u₀ : H¹(⊤Ω[d])))
        simp only [Opens.coe_top, Measure.restrict_univ] at hsub_ae
        filter_upwards [ae_restrict_of_ae hsub_ae] with x hx
        rw [hx, Pi.sub_apply]
      have hint_u₀ : IntegrableOn (fun x : ℝ^[d] ↦ W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2)
          (ball (0 : ℝ^[d]) R) volume := (integrable_pow_two_value u₀).integrableOn
      have hint_wk : IntegrableOn (fun x : ℝ^[d] ↦ W1p.value (w k : H¹(⊤Ω[d])) x ^ 2)
          (ball (0 : ℝ^[d]) R) volume := (integrable_pow_two_value (w k)).integrableOn
      have hpw : ∀ x : ℝ^[d], W1p.value (w k : H¹(⊤Ω[d])) x ^ 2 ≤
          2 * (W1p.value (w k : H¹(⊤Ω[d])) x - W1p.value (u₀ : H¹(⊤Ω[d])) x) ^ 2 +
            2 * W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2 := fun x ↦ by
        nlinarith [sq_nonneg (W1p.value (w k : H¹(⊤Ω[d])) x - 2 * W1p.value (u₀ : H¹(⊤Ω[d])) x)]
      have hm := integral_le_const_mul_add_const_mul hint_wk hint_diff hint_u₀ hpw
      exact (hw_ball k).trans hm
    have hlim : Tendsto (fun k ↦ 2 * (∫ x in ball (0 : ℝ^[d]) R,
        (W1p.value (w k : H¹(⊤Ω[d])) x - W1p.value (u₀ : H¹(⊤Ω[d])) x) ^ 2) +
        2 * ∫ x in ball (0 : ℝ^[d]) R, W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2) atTop
        (𝓝 (2 * ∫ x in ball (0 : ℝ^[d]) R, W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2)) := by
      simpa only [mul_zero, zero_add] using
        ((hrel.const_mul 2).add_const
          (2 * ∫ x in ball (0 : ℝ^[d]) R, W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2))
    exact ge_of_tendsto hlim (Eventually.of_forall hupper)
  have htot : ∫ x in ball (0 : ℝ^[d]) R, W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 2 ≤
      ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 := by
    rw [← integral_pow_two_value_eq u₀]
    exact setIntegral_le_integral (integrable_pow_two_value u₀)
      (Eventually.of_forall fun x ↦ sq_nonneg _)
  have hsq_pos : 0 < ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 := by linarith
  have hv_pos : 0 < ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ :=
    norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  refine ⟨hv_pos, fun hu0 ↦ ?_⟩
  rw [hu0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hv_pos
  exact lt_irrefl 0 hv_pos

private lemma tendsto_integral_pow_sub_of_brezisLieb {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {w : ℕ → H₀¹(⊤Ω[d])} {u₀ : H₀¹(⊤Ω[d])} {M : ℝ} (hw_bdd : ∀ k, ‖w k‖ ≤ M)
    (hw_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (w k : H¹(⊤Ω[d])) x) atTop
      (𝓝 (W1p.value (u₀ : H¹(⊤Ω[d])) x))) :
    Tendsto (fun k ↦ (∫ x : ℝ^[d], W1p.value (w k : H¹(⊤Ω[d])) x ^ 4) -
        ∫ x : ℝ^[d], W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 4) atTop
      (𝓝 (∫ x : ℝ^[d], W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 4)) ∧
    Tendsto (fun k ↦ (∫ x : ℝ^[d], W1p.value (w k : H¹(⊤Ω[d])) x ^ 6) -
        ∫ x : ℝ^[d], W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 6) atTop
      (𝓝 (∫ x : ℝ^[d], W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 6)) := by
  have h4 := brezisLieb_tendsto (isEnergySubcritical_of_le_two hd1 hd2 (by norm_num : (2 : ℝ) < 4))
    ⟨M, hw_bdd⟩ hw_ae
  have h6 := brezisLieb_tendsto (isEnergySubcritical_of_le_two hd1 hd2 (by norm_num : (2 : ℝ) < 6))
    ⟨M, hw_bdd⟩ hw_ae
  simp_rw [abs_rpow_four_eq] at h4
  simp_rw [abs_rpow_six_eq] at h6
  exact ⟨h4, h6⟩

private lemma nlsEnergy_sub_eq_parts {d : ℕ} (a b : ℝ) (u v : H₀¹(⊤Ω[d])) :
    nlsEnergy d a b u - nlsEnergy d a b v =
      (‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 - ‖W1p.gradient (v : H¹(⊤Ω[d]))‖ ^ 2) -
        (a / 2) * ((∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) -
          ∫ x : ℝ^[d], W1p.value (v : H¹(⊤Ω[d])) x ^ 4) +
        (b / 6) * ((∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) -
          ∫ x : ℝ^[d], W1p.value (v : H¹(⊤Ω[d])) x ^ 6) := by
  rw [nlsEnergy_def, nlsEnergy_def]
  ring

private lemma tendsto_sub_add_congr {f g : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hf : Tendsto f atTop (𝓝 L₁)) (hfg : ∀ k, f k = g k) (hL : L₁ = L₂) :
    Tendsto g atTop (𝓝 L₂) :=
  hL ▸ hf.congr hfg

private lemma tendsto_nlsEnergy_sub_of_weak_ae {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (a₀ b₀ : ℝ) {w : ℕ → H₀¹(⊤Ω[d])} {u₀ : H₀¹(⊤Ω[d])} {M : ℝ} (hw_bdd : ∀ k, ‖w k‖ ≤ M)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₀¹(⊤Ω[d]) (w k)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[d]) u₀)))
    (hw_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (w k : H¹(⊤Ω[d])) x) atTop
      (𝓝 (W1p.value (u₀ : H¹(⊤Ω[d])) x))) :
    Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (w k) - nlsEnergy d a₀ b₀ (w k - u₀)) atTop
      (𝓝 (nlsEnergy d a₀ b₀ u₀)) := by
  have hg := tendsto_gradient_norm_sq_sub_of_weak hw_weak
  obtain ⟨h4, h6⟩ := tendsto_integral_pow_sub_of_brezisLieb hd1 hd2 hw_bdd hw_ae
  have hcomb := (hg.sub (h4.const_mul (a₀ / 2))).add (h6.const_mul (b₀ / 6))
  have hlim : ‖W1p.gradient (u₀ : H¹(⊤Ω[d]))‖ ^ 2 -
      (a₀ / 2) * (∫ x : ℝ^[d], W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 4) +
      (b₀ / 6) * (∫ x : ℝ^[d], W1p.value (u₀ : H¹(⊤Ω[d])) x ^ 6) = nlsEnergy d a₀ b₀ u₀ :=
    (nlsEnergy_def d a₀ b₀ u₀).symm
  exact tendsto_sub_add_congr hcomb
    (fun k ↦ (nlsEnergy_sub_eq_parts a₀ b₀ (w k) (w k - u₀)).symm) hlim

private lemma norm_value_sq_eq_one_of_nlsEnergy_split {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a₀ b₀ : ℝ} (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀))
    {w : ℕ → H₀¹(⊤Ω[d])} {u₀ : H₀¹(⊤Ω[d])} (hu₀_ne : u₀ ≠ 0)
    (hL2_rem : Tendsto (fun k ↦ ‖W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ ^ 2) atTop
      (𝓝 (1 - ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2)))
    (hE_rem : Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (w k - u₀)) atTop
      (𝓝 (nlsInfEnergy d a₀ b₀ - nlsEnergy d a₀ b₀ u₀))) :
    ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 = 1 := by
  have hρ_le : ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ 1 - ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 :=
      ge_of_tendsto hL2_rem (Eventually.of_forall fun k ↦ sq_nonneg _)
    linarith
  refine le_antisymm hρ_le (le_of_not_gt fun hρ_lt ↦ ?_)
  have hbdd := bddBelow_nlsEnergy_of_reg hd1 hd2 hreg
  have hlt_u₀ := mul_nlsInfEnergy_lt_nlsEnergy hd1 hbdd hu₀_ne hρ_lt
  have hrem_pos : 0 < 1 - ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 := sub_pos.mpr hρ_lt
  have hev_pos : ∀ᶠ k in atTop,
      0 < ‖W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ ^ 2 :=
    (tendsto_order.mp hL2_rem).1 0 hrem_pos
  have hev_le1 : ∀ᶠ k in atTop,
      ‖W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ ^ 2 ≤ 1 := by
    have h1lt : 1 - ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 < 1 := by
      have hv_pos : 0 < ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ := norm_pos_iff.mpr fun h0 ↦
        hu₀_ne (W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero]))
      linarith [sq_pos_of_pos hv_pos]
    filter_upwards [(tendsto_order.mp hL2_rem).2 1 h1lt] with k hk
    exact hk.le
  have hrem_ineq : (1 - ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2) * nlsInfEnergy d a₀ b₀ ≤
      nlsInfEnergy d a₀ b₀ - nlsEnergy d a₀ b₀ u₀ := by
    refine le_of_tendsto_of_tendsto (hL2_rem.mul_const (nlsInfEnergy d a₀ b₀)) hE_rem ?_
    filter_upwards [hev_pos, hev_le1] with k hk_pos hk_le1
    have hk_ne : w k - u₀ ≠ 0 := by
      intro h0
      rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero, zero_pow two_ne_zero] at hk_pos
      exact lt_irrefl 0 hk_pos
    exact mul_nlsInfEnergy_le_nlsEnergy hd1 hbdd hk_ne hk_le1
  linarith

private lemma gn_1d_four_alg {i4 c g n : ℝ}
    (h : i4 ≤ c * g ^ (((1 : ℕ) : ℝ) * (4 - 2) / 2) * n ^ (4 - ((1 : ℕ) : ℝ) * (4 - 2) / 2)) :
    i4 ≤ c * g * n ^ 3 := by
  have h1 : ((1 : ℕ) : ℝ) * (4 - 2) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  exact h

private lemma tendsto_integral_pow_four_zero_of_value_tendsto {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {r : ℕ → H₀¹(⊤Ω[d])} {M : ℝ} (hM : ∀ k, ‖r k‖ ≤ M)
    (hval0 : Tendsto (fun k ↦ ‖W1p.value (r k : H¹(⊤Ω[d]))‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x : ℝ^[d], W1p.value (r k : H¹(⊤Ω[d])) x ^ 4) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg (r 0)).trans (hM 0)
  have hgrad : ∀ k, ‖W1p.gradient (r k : H¹(⊤Ω[d]))‖ ≤ M := fun k ↦ by
    have hsq : ‖W1p.gradient (r k : H¹(⊤Ω[d]))‖ ^ 2 ≤ M ^ 2 := by
      have hn : ‖r k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM k) 2
      rw [W1p0.norm_sq_eq] at hn
      linarith [sq_nonneg ‖W1p.value (r k : H¹(⊤Ω[d]))‖]
    nlinarith [norm_nonneg (W1p.gradient (r k : H¹(⊤Ω[d])))]
  by_cases hd : d = 1
  · subst hd
    have hsub : IsMassSubcritical 1 4 := isMassSubcritical_iff.mpr
      ⟨le_rfl, by norm_num, by rw [massCriticalExponent_def]; norm_num⟩
    obtain ⟨Cgn, hCgn, hgn⟩ := exists_gagliardoNirenberg_massSubcritical hsub
    have htop : Tendsto (fun k ↦ Cgn * M * ‖W1p.value (r k : H¹(⊤Ω[1]))‖ ^ 3) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] using
        (hval0.pow 3).const_mul (Cgn * M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k ↦ integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 4) _) fun k ↦ ?_
    have hk := gn_1d_four_alg ((integral_congr_ae (Eventually.of_forall fun x ↦
      (abs_rpow_four_eq _).symm)).le.trans (hgn (r k)))
    refine hk.trans ?_
    have hgr := hgrad k
    gcongr
  · have hd2_eq : d = 2 := by omega
    subst hd2_eq
    have htop : Tendsto (fun k ↦
        (2 / aStar) * M ^ 2 * ‖W1p.value (r k : H¹(⊤Ω[2]))‖ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using
        (hval0.pow 2).const_mul ((2 / aStar) * M ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k ↦ integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 4) _) fun k ↦ ?_
    have hwgn := weinstein_gagliardoNirenberg_2d (r k)
    have hmul : (aStar / 2) * ∫ x : ℝ^[2], W1p.value (r k : H¹(⊤Ω[2])) x ^ 4 ≤
        M ^ 2 * ‖W1p.value (r k : H¹(⊤Ω[2]))‖ ^ 2 := by
      refine hwgn.trans ?_
      have hgr := hgrad k
      gcongr
    have hle : (∫ x : ℝ^[2], W1p.value (r k : H¹(⊤Ω[2])) x ^ 4) ≤
        M ^ 2 * ‖W1p.value (r k : H¹(⊤Ω[2]))‖ ^ 2 / (aStar / 2) :=
      (le_div_iff₀' (half_pos aStar_pos)).mpr hmul
    refine hle.trans_eq ?_
    field_simp [aStar_pos.ne']

private lemma one_sub_sub_eq_of_eq_one {a b : ℝ} (ha : a = 1) : 1 - (a ^ 2 - b) = b := by
  rw [ha]; ring

private lemma neg_quartic_le_nlsEnergy {d : ℕ} (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (v : H₀¹(⊤Ω[d])) :
    -(a / 2) * (∫ x : ℝ^[d], W1p.value (v : H¹(⊤Ω[d])) x ^ 4) ≤ nlsEnergy d a b v := by
  rw [nlsEnergy_def]
  have hg : 0 ≤ ‖W1p.gradient (v : H¹(⊤Ω[d]))‖ ^ 2 := sq_nonneg _
  have h6 : 0 ≤ (b / 6) * ∫ x : ℝ^[d], W1p.value (v : H¹(⊤Ω[d])) x ^ 6 :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 6) _)
  linarith

private lemma norm_gradient_sq_le_nlsEnergy_add_quartic {d : ℕ} (a : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (v : H₀¹(⊤Ω[d])) :
    ‖W1p.gradient (v : H¹(⊤Ω[d]))‖ ^ 2 ≤
      nlsEnergy d a b v + (a / 2) * (∫ x : ℝ^[d], W1p.value (v : H¹(⊤Ω[d])) x ^ 4) := by
  rw [nlsEnergy_def]
  have h6 : 0 ≤ (b / 6) * ∫ x : ℝ^[d], W1p.value (v : H¹(⊤Ω[d])) x ^ 6 :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ Even.pow_nonneg (by decide : Even 6) _)
  linarith

private lemma minimizer_and_tendsto_of_weak_ae {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a₀ b₀ R δ M : ℝ}
    (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀))
    (hδ : 0 < δ) {w : ℕ → H₀¹(⊤Ω[d])} {u₀ : H₀¹(⊤Ω[d])}
    (hw_sph : ∀ k, w k ∈ massSphere ⊤Ω[d] 1) (hw_bdd : ∀ k, ‖w k‖ ≤ M)
    (hw_energy : Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (w k)) atTop (𝓝 (nlsInfEnergy d a₀ b₀)))
    (hw_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[d]) R, W1p.value (w k : H¹(⊤Ω[d])) x ^ 2)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₀¹(⊤Ω[d]) (w k)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[d]) u₀)))
    (hw_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (w k : H¹(⊤Ω[d])) x) atTop
      (𝓝 (W1p.value (u₀ : H¹(⊤Ω[d])) x))) :
    IsNLSMinimizer d a₀ b₀ u₀ ∧ Tendsto w atTop (𝓝 u₀) := by
  obtain ⟨_, hb₀⟩ := reg_params_pos hreg
  have ⟨_, hu₀_ne⟩ := norm_value_pos_of_ball_lower hδ hw_weak hw_ball
  have hL2_split := tendsto_value_norm_sq_sub_of_weak hw_weak
  have hL2_rem : Tendsto (fun k ↦ ‖W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ ^ 2) atTop
      (𝓝 (1 - ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hL2_split).congr fun k ↦
      one_sub_sub_eq_of_eq_one (mem_massSphere_iff.mp (hw_sph k))
  have hE_split := tendsto_nlsEnergy_sub_of_weak_ae hd1 hd2 a₀ b₀ hw_bdd hw_weak hw_ae
  have hE_rem : Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (w k - u₀)) atTop
      (𝓝 (nlsInfEnergy d a₀ b₀ - nlsEnergy d a₀ b₀ u₀)) :=
    (hw_energy.sub hE_split).congr fun k ↦ by ring
  have hu₀_sq : ‖W1p.value (u₀ : H¹(⊤Ω[d]))‖ ^ 2 = 1 :=
    norm_value_sq_eq_one_of_nlsEnergy_split hd1 hd2 hreg hu₀_ne hL2_rem hE_rem
  have hu₀_sph : u₀ ∈ massSphere ⊤Ω[d] 1 := by
    rw [mem_massSphere_iff]
    nlinarith [norm_nonneg (W1p.value (u₀ : H¹(⊤Ω[d])))]
  have hval_sq_0 : Tendsto (fun k ↦ ‖W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ ^ 2) atTop
      (𝓝 0) := by
    simpa only [hu₀_sq, sub_self] using hL2_rem
  have hval_0 : Tendsto (fun k ↦ ‖W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖) atTop
      (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hval_sq_0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq
  have hM_rem : ∀ k, ‖w k - u₀‖ ≤ M + ‖u₀‖ := fun k ↦
    (norm_sub_le (w k) u₀).trans (add_le_add (hw_bdd k) le_rfl)
  have h4_0 := tendsto_integral_pow_four_zero_of_value_tendsto hd1 hd2 hM_rem hval_0
  have h4_lim : Tendsto (fun k ↦ -(a₀ / 2) *
      ∫ x : ℝ^[d], W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 4) atTop (𝓝 0) := by
    simpa only [mul_zero] using h4_0.const_mul (-(a₀ / 2))
  have hrem_nn : 0 ≤ nlsInfEnergy d a₀ b₀ - nlsEnergy d a₀ b₀ u₀ :=
    le_of_tendsto_of_tendsto' h4_lim hE_rem fun k ↦ neg_quartic_le_nlsEnergy a₀ hb₀ (w k - u₀)
  have hu₀_min : IsNLSMinimizer d a₀ b₀ u₀ :=
    isNLSMinimizer_iff.mpr ⟨hu₀_sph, le_antisymm (by linarith)
      (nlsInfEnergy_le_of_mem_massSphere (bddBelow_nlsEnergy_of_reg hd1 hd2 hreg) hu₀_sph)⟩
  have hE_rem_0 : Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (w k - u₀)) atTop (𝓝 0) := by
    simpa only [hu₀_min.energy_eq, sub_self] using hE_rem
  have hgrad_sq_0 : Tendsto (fun k ↦
      ‖W1p.gradient ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (w k - u₀) + (a₀ / 2) *
        ∫ x : ℝ^[d], W1p.value ((w k - u₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 4) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hE_rem_0.add (h4_0.const_mul (a₀ / 2))
    exact squeeze_zero (fun k ↦ sq_nonneg _)
      (fun k ↦ norm_gradient_sq_le_nlsEnergy_add_quartic a₀ hb₀ (w k - u₀)) hupper
  have hnorm_sq_0 : Tendsto (fun k ↦ ‖w k - u₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [W1p0.norm_sq_eq, add_zero] using hval_sq_0.add hgrad_sq_0
  have hnorm_0 : Tendsto (fun k ↦ ‖w k - u₀‖) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hnorm_sq_0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq
  exact ⟨hu₀_min, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_0⟩

private lemma nls_compactness_of_nonvanishing_seq {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a₀ b₀ R δ M' : ℝ}
    (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀))
    (hδ : 0 < δ) {v : ℕ → H₀¹(⊤Ω[d])}
    (hv_sph : ∀ k, v k ∈ massSphere ⊤Ω[d] 1) (hv_bdd : ∀ k, ‖v k‖ ≤ M')
    (hv_energy : Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (v k)) atTop (𝓝 (nlsInfEnergy d a₀ b₀)))
    (hv_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[d]) R, W1p.value (v k : H¹(⊤Ω[d])) x ^ 2) :
    ∃ (u₀ : H₀¹(⊤Ω[d])) (φ₀ : ℕ → ℕ),
      StrictMono φ₀ ∧ IsNLSMinimizer d a₀ b₀ u₀ ∧
        Tendsto (fun k ↦ v (φ₀ k)) atTop (𝓝 u₀) := by
  obtain ⟨u₀, ψ, hψ_mono, hweak_ψ⟩ :=
    exists_weak_tendsto_subseq (N := d) (Omega := ⊤Ω[d]) (u := v) ⟨M', hv_bdd⟩
  obtain ⟨χ, hχ_mono, hae⟩ :=
    exists_subseq_ae_tendsto_of_weak (N := d) (f := fun k ↦ v (ψ k)) (f₀ := u₀) hweak_ψ
  have hcomp := minimizer_and_tendsto_of_weak_ae hd1 hd2 hreg hδ
    (fun k ↦ hv_sph (ψ (χ k))) (fun k ↦ hv_bdd (ψ (χ k)))
    (hv_energy.comp (hψ_mono.comp hχ_mono).tendsto_atTop)
    (fun k ↦ hv_ball (ψ (χ k)))
    (hweak_ψ.comp hχ_mono.tendsto_atTop) hae
  exact ⟨u₀, ψ ∘ χ, hψ_mono.comp hχ_mono, hcomp.1, hcomp.2⟩

private lemma exists_shifted_nonvanishing_step {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a₀ b₀ R δ M : ℝ}
    (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀))
    (hδ : 0 < δ) (N₀ : ℕ) (z : ℕ → ℝ^[d]) {u : ℕ → H₀¹(⊤Ω[d])}
    (hu_sph : ∀ n, u n ∈ massSphere ⊤Ω[d] 1) (hM : ∀ n, ‖u n‖ ≤ M)
    (hu_fixed : Tendsto (fun n ↦ nlsEnergy d a₀ b₀ (u n)) atTop (𝓝 (nlsInfEnergy d a₀ b₀)))
    (hz : ∀ k, δ ≤ ∫ x in ball (z k) R, W1p.value (u (k + N₀) : H¹(⊤Ω[d])) x ^ 2) :
    ∃ (u₀ : H₀¹(⊤Ω[d])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[d]),
      StrictMono φ ∧ IsNLSMinimizer d a₀ b₀ u₀ ∧
        Tendsto (fun n ↦ W1p0.translateUniv (y n) (u (φ n))) atTop (𝓝 u₀) := by
  let v : ℕ → H₀¹(⊤Ω[d]) := fun k ↦ W1p0.translateUniv (-z k) (u (k + N₀))
  have hv_sph : ∀ k, v k ∈ massSphere ⊤Ω[d] 1 := fun k ↦
    (translateUniv_mem_massSphere_iff (-z k)).mpr (hu_sph (k + N₀))
  have hv_bdd : ∀ k, ‖v k‖ ≤ M := fun k ↦
    (LinearIsometryEquiv.norm_map (W1p0.translateUniv (-z k)) (u (k + N₀))).le.trans
      (hM (k + N₀))
  have hv_energy : Tendsto (fun k ↦ nlsEnergy d a₀ b₀ (v k)) atTop (𝓝 (nlsInfEnergy d a₀ b₀)) :=
    ((tendsto_add_atTop_iff_nat N₀).mpr hu_fixed).congr fun k ↦
      (nlsEnergy_translateUniv d a₀ b₀ (-z k) (u (k + N₀))).symm
  have hv_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[d]) R, W1p.value (v k : H¹(⊤Ω[d])) x ^ 2 :=
    fun k ↦ (hz k).trans_eq (integral_ball_translateUniv_neg R (z k) (u (k + N₀)))
  obtain ⟨u₀, φ₀, hφ₀_mono, hmin, hconv⟩ :=
    nls_compactness_of_nonvanishing_seq hd1 hd2 hreg hδ hv_sph hv_bdd hv_energy hv_ball
  refine ⟨u₀, fun k ↦ φ₀ k + N₀, fun k ↦ -z (φ₀ k), ?_, hmin, hconv⟩
  intro m n hmn
  exact Nat.add_lt_add_right (hφ₀_mono hmn) N₀

/-- **Compactness of minimizing sequences with varying parameters**: if $(a_n, b_n) \to (a_0, b_0)$
in the subcritical/stabilized regime ($a_0 > 0, b_0 \ge 0$ for $d = 1$; $a_0 > a_*, b_0 > 0$ for
$d = 2$), $(u_n) \subset S_1(\mathbb{R}^d)$ is bounded in $H^1(\mathbb{R}^d)$, and
$\mathcal{E}_{a_n, b_n}^{\mathrm{NLS}}[u_n] \to E_{a_0, b_0}^{\mathrm{NLS}}$, then up to a
subsequence and spatial translations, $u_n$ converges strongly in $H^1(\mathbb{R}^d)$ to a
minimizer $u_0$ of $E_{a_0, b_0}^{\mathrm{NLS}}$. -/
theorem nls_compactness_of_tendsto_params {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a₀ b₀ : ℝ}
    (hreg : (d = 1 ∧ 0 < a₀ ∧ 0 ≤ b₀) ∨ (d = 2 ∧ aStar < a₀ ∧ 0 < b₀))
    {a b : ℕ → ℝ} (ha_lim : Tendsto a atTop (𝓝 a₀)) (hb_lim : Tendsto b atTop (𝓝 b₀))
    {u : ℕ → H₀¹(⊤Ω[d])} (hu_sph : ∀ n, u n ∈ massSphere ⊤Ω[d] 1)
    (hu_bdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hu_energy : Tendsto (fun n ↦ nlsEnergy d (a n) (b n) (u n)) atTop
      (𝓝 (nlsInfEnergy d a₀ b₀))) :
    ∃ (u₀ : H₀¹(⊤Ω[d])) (φ : ℕ → ℕ) (y : ℕ → ℝ^[d]),
      StrictMono φ ∧ IsNLSMinimizer d a₀ b₀ u₀ ∧
        Tendsto (fun n ↦ W1p0.translateUniv (y n) (u (φ n))) atTop (𝓝 u₀) := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hu_fixed := tendsto_nlsEnergy_fixed_params hd1 hd2 ha_lim hb_lim hM hu_energy
  obtain ⟨N₀, R, δ, z, _, hδ, hz⟩ :=
    exists_unshifted_nonvanishing_tail hd1 hd2 hreg hM hu_fixed
  exact exists_shifted_nonvanishing_step hd1 hd2 hreg hδ N₀ z hu_sph hM hu_fixed hz

end Compactness

section Existence

/-- **Existence of NLS minimizers** in dimensions $d \in \{1, 2\}$: $E_{a,b}^{\mathrm{NLS}}$ admits
a unit-mass minimizer whenever $a > 0, b \ge 0$ ($d = 1$) or $a > a_*, b > 0$ ($d = 2$). -/
theorem exists_nlsMinimizer {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℝ}
    (hreg : (d = 1 ∧ 0 < a ∧ 0 ≤ b) ∨ (d = 2 ∧ aStar < a ∧ 0 < b)) :
    ∃ u : H₀¹(⊤Ω[d]), IsNLSMinimizer d a b u := by
  have hbdd := bddBelow_nlsEnergy_of_reg hd1 hd2 hreg
  have hne := nonempty_nlsEnergy_massSphere (d := d) a b
  have hex : ∀ n : ℕ, ∃ u : H₀¹(⊤Ω[d]), u ∈ massSphere ⊤Ω[d] 1 ∧
      nlsEnergy d a b u < nlsInfEnergy d a b + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : sInf (nlsEnergy d a b '' massSphere ⊤Ω[d] 1) <
        nlsInfEnergy d a b + 1 / ((n : ℝ) + 1) := by
      rw [← nlsInfEnergy_def]
      linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨u, hu, hult⟩
  choose u hu_sph hu_lt using hex
  have hu_energy : Tendsto (fun n ↦ nlsEnergy d a b (u n)) atTop (𝓝 (nlsInfEnergy d a b)) := by
    have hup : Tendsto (fun n : ℕ ↦ nlsInfEnergy d a b + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (nlsInfEnergy d a b)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := nlsInfEnergy d a b)).add
          tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ nlsInfEnergy_le_of_mem_massSphere hbdd (hu_sph n)) fun n ↦ (hu_lt n).le
  have hE_le : ∀ n, nlsEnergy d a b (u n) ≤ nlsInfEnergy d a b + 1 := fun n ↦ by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hu_lt n]
  have hb_reg : (d = 1 ∧ ∀ _n : ℕ, 0 ≤ b) ∨ (d = 2 ∧ ∃ b_low > 0, ∀ _n : ℕ, b_low ≤ b) := by
    rcases hreg with ⟨hd, _, hb⟩ | ⟨hd, _, hb⟩
    · exact Or.inl ⟨hd, fun _ ↦ hb⟩
    · exact Or.inr ⟨hd, b, hb, fun _ ↦ le_rfl⟩
  have hu_bdd := uniform_h1_bound_of_nlsEnergy_le hd1 hd2 (a := fun _ ↦ a) (b := fun _ ↦ b)
    (fun _ ↦ le_rfl) hb_reg hu_sph hE_le
  obtain ⟨u₀, _, _, _, hmin, _⟩ := nls_compactness_of_tendsto_params hd1 hd2 hreg
    tendsto_const_nhds tendsto_const_nhds hu_sph hu_bdd hu_energy
  exact ⟨u₀, hmin⟩

/-- **Existence of 1D NLS minimizers** for all $a > 0$ and $b \ge 0$. -/
theorem exists_nlsMinimizer_1d {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ u : H₀¹(⊤Ω[1]), IsNLSMinimizer 1 a b u :=
  exists_nlsMinimizer le_rfl (by decide) (Or.inl ⟨rfl, ha, hb⟩)

/-- **Existence of 2D NLS minimizers** for all $a > a_*$ and $b > 0$. -/
theorem exists_nlsMinimizer_2d {a b : ℝ} (ha : aStar < a) (hb : 0 < b) :
    ∃ u : H₀¹(⊤Ω[2]), IsNLSMinimizer 2 a b u :=
  exists_nlsMinimizer (by decide) le_rfl (Or.inr ⟨rfl, ha, hb⟩)

end Existence

end Papers.arxiv_2608_29876
