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

public import Papers.arxiv_2608_29876.CubicQuinticLimits
public import Papers.arxiv_2608_29876.Symmetry

import PaperLib.Analysis.SemilinearEllipticSplitting.BrezisLieb

/-!
# 2D Critical Cubic Limit Regime ($a \searrow a_*$)

Establishes the critical 2D cubic limit regime for ground-state energies and minimizers of the
cubic--quintic nonlinear Schrödinger functional $\mathcal{E}_{a,b}^{\mathrm{NLS}}$ as
$a_n \searrow a_*$ with $b_n > 0$:

1. **Whole-sequence energy convergence**:
   $\frac{b_n}{(a_n - a_*)^2} E_{a_n, b_n}^{\mathrm{NLS}} \to
   -\frac{3 \|Q_0\|_{L^4}^8}{8 \|Q_0\|_{L^6}^6}$ for any unit-mass Weinstein optimizer $Q_0$.
2. **Whole-sequence strong $H^1(\mathbb{R}^2)$ minimizer convergence**:
   for arbitrary real-valued minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$, there exist signs
   $\sigma_n \in \{1, -1\}$ and spatial translations $y_n \in \mathbb{R}^2$ such that the
   rescaled profiles $\sigma_n T_{y_n} (u_n)_{\sqrt{\ell_n}}$ converge strongly in
   $H^1(\mathbb{R}^2)$ to $Q_0$, where $\ell_n = \mathrm{cubic2dScale}(Q_0, a_n, b_n)$.
3. **Positive minimizer convergence**:
   for almost-everywhere nonnegative minimizers $u_n$ and an almost-everywhere nonnegative
   unit-mass Weinstein optimizer $Q_0$, the sign factors are unnecessary ($\sigma_n = 1$).
4. **Sign-symmetry necessity witness**:
   for everywhere-negative minimizers $u_n$, no sequence of translations $y_n$ makes
   $T_{y_n} (u_n)_{\sqrt{\ell_n}}$ converge to the positive Weinstein ground state $Q_0$.

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tendsto_nlsInfEnergy_cubic_2d`
* `exists_sign_translate_tendsto_cubic_2d`
* `exists_translate_tendsto_cubic_2d_of_ae_nonneg`
* `exists_neg_minimizer_seq_not_tendsto_cubic_2d`

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{thm:behavior}` (item `(iii)`), `\label{cv:energy-cubic-2d}` —
  `tendsto_nlsInfEnergy_cubic_2d`.
* `\label{thm:behavior}` (item `(iii)`), `\label{cv:minimizer-cubic-2d}` —
  `exists_sign_translate_tendsto_cubic_2d`, `exists_translate_tendsto_cubic_2d_of_ae_nonneg`,
  `exists_neg_minimizer_seq_not_tendsto_cubic_2d`.

## Formalization notes

* **Sign symmetry in the critical 2D minimizer limit**
  (`1D-2D-Homogeneous-Bose-Gases_Ver-3.tex`, `\label{cv:minimizer-cubic-2d}`, `arXiv:2608.29876`):
  Because $\mathcal{E}_{a,b}^{\mathrm{NLS}}$ is even, real-valued minimizers $u_n$ may be
  strictly negative (`exists_neg_minimizer_seq_not_tendsto_cubic_2d`), so convergence to a
  nonnegative Weinstein optimizer $Q_0$ holds unconditionally up to signs $\sigma_n \in \{1, -1\}$
  (`exists_sign_translate_tendsto_cubic_2d`) and without sign factors for a.e. nonnegative
  minimizers (`exists_translate_tendsto_cubic_2d_of_ae_nonneg`).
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

section RescaledBounds

private def cubic2dRescale (Q₀ : H₀¹(⊤Ω[2])) (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1)
    {a b : ℝ} (ha : aStar < a) (hb : 0 < b) (u : H₀¹(⊤Ω[2])) : H₀¹(⊤Ω[2]) :=
  W1p0.fiberDilateUniv (√(cubic2dScale Q₀ a b))
    (Real.sqrt_pos.mpr (cubic2dScale_pos hQ₀_mem ha hb)) u

private lemma cubic2dRescale_def (Q₀ : H₀¹(⊤Ω[2])) (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1)
    {a b : ℝ} (ha : aStar < a) (hb : 0 < b) (u : H₀¹(⊤Ω[2])) :
    cubic2dRescale Q₀ hQ₀_mem ha hb u =
      W1p0.fiberDilateUniv (√(cubic2dScale Q₀ a b))
        (Real.sqrt_pos.mpr (cubic2dScale_pos hQ₀_mem ha hb)) u := rfl

private def quartic2d (u : H₀¹(⊤Ω[2])) : ℝ :=
  ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4

private def sextic2d (u : H₀¹(⊤Ω[2])) : ℝ :=
  ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6

private def gradSq2d (u : H₀¹(⊤Ω[2])) : ℝ :=
  ‖W1p.gradient (u : H¹(⊤Ω[2]))‖ ^ 2

private def valSq2d (u : H₀¹(⊤Ω[2])) : ℝ :=
  ‖W1p.value (u : H¹(⊤Ω[2]))‖ ^ 2

private def weinsteinDeficit2d (u : H₀¹(⊤Ω[2])) : ℝ :=
  gradSq2d u - (aStar / 2) * quartic2d u

private lemma weinstein_gn_unit_2d {w : H₀¹(⊤Ω[2])} (hw : w ∈ massSphere ⊤Ω[2] 1) :
    (aStar / 2) * quartic2d w ≤ gradSq2d w := by
  have h := weinstein_gagliardoNirenberg_2d w
  have hm := mem_massSphere_iff.mp hw
  have h1 : ‖W1p.value (w : H¹(⊤Ω[2]))‖ ^ 2 = 1 := by rw [hm, one_pow]
  rw [h1, mul_one] at h
  exact h

private lemma forall_le_of_ge {f : ℕ → ℝ} :
    ∀ (N : ℕ) {B : ℝ}, (∀ n ≥ N, f n ≤ B) → ∃ M : ℝ, ∀ n, f n ≤ M
  | 0, B, h => ⟨B, fun n ↦ h n (Nat.zero_le n)⟩
  | N + 1, B, h =>
    forall_le_of_ge N (B := max B (f N)) fun n hn ↦ by
      rcases eq_or_lt_of_le hn with hEq | hlt
      · rw [← hEq]; exact le_max_right B (f N)
      · exact (h n hlt).trans (le_max_left B (f N))

private lemma exists_forall_le_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ n, f n ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hf).2 (L + 1) (lt_add_one L))
  exact forall_le_of_ge N fun n hn ↦ (hN n hn).le

private lemma isEnergySubcritical_of_le_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {p : ℝ}
    (hp : 2 < p) : IsEnergySubcritical d p :=
  isEnergySubcritical_iff.mpr ⟨hd1, hp, fun h3 ↦ absurd h3 (by omega)⟩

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

private lemma integral_even_pow_pos_of_ne_zero {d k : ℕ} (hk0 : k ≠ 0) (hk : Even k)
    {u : H₀¹(⊤Ω[d])} (hu : u ≠ 0)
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
  exact hu (W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero]))

private lemma ne_zero_of_mem_massSphere {d : ℕ} {u : H₀¹(⊤Ω[d])}
    (hu : u ∈ massSphere ⊤Ω[d] 1) : u ≠ 0 := by
  intro h0
  have hmem := mem_massSphere_iff.mp hu
  rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hmem
  norm_num at hmem

private lemma integral_pow_four_pos_of_mem_massSphere {u : H₀¹(⊤Ω[2])}
    (hu : u ∈ massSphere ⊤Ω[2] 1) :
    0 < ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 :=
  integral_even_pow_pos_of_ne_zero (by decide) (by decide) (ne_zero_of_mem_massSphere hu)
    (integrable_pow_four_value (by decide) le_rfl u)

private lemma integral_pow_six_pos_of_mem_massSphere {u : H₀¹(⊤Ω[2])}
    (hu : u ∈ massSphere ⊤Ω[2] 1) :
    0 < ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 :=
  integral_even_pow_pos_of_ne_zero (by decide) (by decide) (ne_zero_of_mem_massSphere hu)
    (integrable_pow_six_value (by decide) le_rfl u)

private lemma integral_pow_translateUniv {d : ℕ} (y : ℝ^[d]) (k : ℕ) (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ k) =
      ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ k := by
  rw [integral_congr_ae ((W1p0.value_translateUniv_ae y u).mono fun x hx ↦ congrArg (· ^ k) hx)]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding
    (fun x ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ k)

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

private lemma integral_pow_four_fiberDilateUniv_2d {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[2])) :
    (∫ x : ℝ^[2], W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[2])) x ^ 4) =
      t ^ 2 * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4 := by
  have h := integral_pow_fiberDilateUniv ht 4 u
  have hexp : ((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / 2 - ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  exact h.trans (by rw [hexp, Real.rpow_natCast])

private lemma integral_pow_six_fiberDilateUniv_2d {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[2])) :
    (∫ x : ℝ^[2], W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[2])) x ^ 6) =
      t ^ 4 * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 := by
  have h := integral_pow_fiberDilateUniv ht 6 u
  have hexp : ((2 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) / 2 - ((2 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  exact h.trans (by rw [hexp, Real.rpow_natCast])

private lemma fiberDilateUniv_one {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    W1p0.fiberDilateUniv 1 one_pos u = u := by
  apply W1p0.ext_value (p := 2)
  apply Lp.ext
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [W1p0.value_fiberDilateUniv_ae 1 one_pos u] with x hx
  simpa only [Real.one_rpow, one_smul, one_mul] using hx

private lemma ae_comp_smul_pos {d : ℕ} {P : ℝ^[d] → Prop} {β : ℝ} (hβ : 0 < β)
    (h : ∀ᵐ x : ℝ^[d], P x) : ∀ᵐ x : ℝ^[d], P (β • x) := by
  rw [ae_iff] at h ⊢
  change (volume : Measure ℝ^[d]) ((fun x : ℝ^[d] ↦ β • x) ⁻¹' {z : ℝ^[d] | ¬ P z}) = 0
  rw [Measure.addHaar_preimage_smul volume hβ.ne', h, mul_zero]

private lemma ae_comp_sub_right {d : ℕ} {P : ℝ^[d] → Prop} (y : ℝ^[d])
    (h : ∀ᵐ x : ℝ^[d], P x) : ∀ᵐ x : ℝ^[d], P (x - y) := by
  rw [ae_iff] at h ⊢
  exact (measurePreserving_sub_right (volume : Measure ℝ^[d]) y
    ).quasiMeasurePreserving.preimage_null h

private lemma value_fiberDilateUniv_ae_nonneg {d : ℕ} {β : ℝ} (hβ : 0 < β) {u : H₀¹(⊤Ω[d])}
    (hu : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x) :
    ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[d])) x := by
  filter_upwards [W1p0.value_fiberDilateUniv_ae β hβ u, ae_comp_smul_pos hβ hu] with x hx1 hx2
  rw [hx1]; exact mul_nonneg (Real.rpow_nonneg hβ.le _) hx2

private lemma value_translateUniv_ae_nonneg {d : ℕ} (y : ℝ^[d]) {u : H₀¹(⊤Ω[d])}
    (hu : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (u : H¹(⊤Ω[d])) x) :
    ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x := by
  filter_upwards [W1p0.value_translateUniv_ae y u, ae_comp_sub_right y hu] with x hx1 hx2
  rwa [hx1]

private lemma value_fiberDilateUniv_ae_nonpos {d : ℕ} {β : ℝ} (hβ : 0 < β) {u : H₀¹(⊤Ω[d])}
    (hu : ∀ᵐ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ≤ 0) :
    ∀ᵐ x : ℝ^[d], W1p.value (W1p0.fiberDilateUniv β hβ u : H¹(⊤Ω[d])) x ≤ 0 := by
  filter_upwards [W1p0.value_fiberDilateUniv_ae β hβ u, ae_comp_smul_pos hβ hu] with x hx1 hx2
  rw [hx1]; exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hβ.le _) hx2

private lemma value_translateUniv_ae_nonpos {d : ℕ} (y : ℝ^[d]) {u : H₀¹(⊤Ω[d])}
    (hu : ∀ᵐ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ≤ 0) :
    ∀ᵐ x : ℝ^[d], W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ≤ 0 := by
  filter_upwards [W1p0.value_translateUniv_ae y u, ae_comp_sub_right y hu] with x hx1 hx2
  rwa [hx1]

private lemma integral_const_mul_le_add_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} {c₁ c₂ : ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hpw : ∀ x, c₁ * f x ≤ g x + c₂ * h x) :
    c₁ * (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + c₂ * (∫ x, h x ∂μ) := by
  have h1 := integral_mono (hf.const_mul c₁) (hg.add (hh.const_mul c₂)) hpw
  have hl : c₁ * (∫ x, f x ∂μ) = ∫ x, c₁ * f x ∂μ := (integral_const_mul c₁ f).symm
  have hr : (∫ x, (g x + c₂ * h x) ∂μ) = (∫ x, g x ∂μ) + c₂ * (∫ x, h x ∂μ) :=
    (integral_add hg (hh.const_mul c₂)).trans (congrArg (_ + ·) (integral_const_mul c₂ h))
  exact (hl.trans_le h1).trans_eq hr

private lemma sq_integral_pow_four_le_integral_pow_six_2d {u : H₀¹(⊤Ω[2])}
    (hu : u ∈ massSphere ⊤Ω[2] 1) :
    (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ^ 2 ≤
      ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6 := by
  have h2 := integrable_pow_two_value u
  have h4 := integrable_pow_four_value (by decide) le_rfl u
  have h6 := integrable_pow_six_value (by decide) le_rfl u
  have hi2 : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 2) = 1 := by
    rw [integral_pow_two_value_eq u, mem_massSphere_iff.mp hu, one_pow]
  have h := integral_const_mul_le_add_const_mul h4 h6 h2
    (c₁ := 2 * ∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4)
    (c₂ := (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 4) ^ 2)
    fun x ↦ by nlinarith [sq_nonneg (W1p.value (u : H¹(⊤Ω[2])) x ^ 3 -
      (∫ y : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) y ^ 4) * W1p.value (u : H¹(⊤Ω[2])) x)]
  rw [hi2, mul_one] at h
  linarith

private lemma nlsEnergy_rescaled_alg {a b ℓ g₁ g₂ i₄₁ i₄₂ i₆₁ i₆₂ : ℝ} (hℓ : 0 < ℓ)
    (hg : g₁ = √ℓ * g₂) (h4 : i₄₁ = (√ℓ) ^ 2 * i₄₂) (h6 : i₆₁ = (√ℓ) ^ 4 * i₆₂) :
    g₂ ^ 2 - (a / 2) * i₄₂ + (b / 6) * i₆₂ =
      ℓ⁻¹ * (g₁ ^ 2 - (a / 2) * i₄₁) + (ℓ ^ 2)⁻¹ * (b / 6) * i₆₁ := by
  have hsq : (√ℓ) ^ 2 = ℓ := Real.sq_sqrt hℓ.le
  have hq : (√ℓ) ^ 4 = ℓ ^ 2 := by
    calc (√ℓ) ^ 4 = ((√ℓ) ^ 2) ^ 2 := by ring
      _ = ℓ ^ 2 := by rw [hsq]
  rw [hg, h4, h6, mul_pow, hsq, hq]
  field_simp [hℓ.ne']

private lemma nlsEnergy_eq_cubic2dRescale {Q₀ u : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) {a b : ℝ} (ha : aStar < a) (hb : 0 < b) :
    nlsEnergy 2 a b u =
      (cubic2dScale Q₀ a b)⁻¹ *
        (‖W1p.gradient (cubic2dRescale Q₀ hQ₀_mem ha hb u : H¹(⊤Ω[2]))‖ ^ 2 -
          (a / 2) * ∫ x : ℝ^[2], W1p.value (cubic2dRescale Q₀ hQ₀_mem ha hb u : H¹(⊤Ω[2])) x ^ 4) +
      (cubic2dScale Q₀ a b ^ 2)⁻¹ * (b / 6) *
        ∫ x : ℝ^[2], W1p.value (cubic2dRescale Q₀ hQ₀_mem ha hb u : H¹(⊤Ω[2])) x ^ 6 :=
  (nlsEnergy_def 2 a b u).trans (nlsEnergy_rescaled_alg (cubic2dScale_pos hQ₀_mem ha hb)
    (W1p0.norm_gradient_fiberDilateUniv _ _ u)
    (integral_pow_four_fiberDilateUniv_2d _ u)
    (integral_pow_six_fiberDilateUniv_2d _ u))

private lemma cubic2dRescale_mem_massSphere {Q₀ u : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) {a b : ℝ} (ha : aStar < a) (hb : 0 < b)
    (hu : u ∈ massSphere ⊤Ω[2] 1) :
    cubic2dRescale Q₀ hQ₀_mem ha hb u ∈ massSphere ⊤Ω[2] 1 :=
  (fiberDilateUniv_mem_massSphere_iff _ _).mpr hu

private lemma rescaled_energy_lower_alg {a b aS i4 i6 j4 j6 ℓ g2 E : ℝ}
    (ha : aS < a) (hb : 0 < b) (hi4 : 0 < i4) (hi6 : 0 < i6) (hℓ : 0 < ℓ)
    (hℓ_eq : ℓ = (2 * i6 * b) / (3 * i4 * (a - aS)))
    (hgn : (aS / 2) * j4 ≤ g2)
    (hE : E = ℓ⁻¹ * (g2 - (a / 2) * j4) + (ℓ ^ 2)⁻¹ * (b / 6) * j6) :
    -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * j4 - i6⁻¹ * j6) ≤ (b / (a - aS) ^ 2) * E := by
  have hda : 0 < a - aS := sub_pos.mpr ha
  have hstep : ℓ⁻¹ * (-((a - aS) / 2) * j4) + (ℓ ^ 2)⁻¹ * (b / 6) * j6 ≤ E := by
    rw [hE]
    have h1 : -((a - aS) / 2) * j4 ≤ g2 - (a / 2) * j4 := by linarith
    have h2 : ℓ⁻¹ * (-((a - aS) / 2) * j4) ≤ ℓ⁻¹ * (g2 - (a / 2) * j4) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hℓ.le)
    linarith
  have hmul : (b / (a - aS) ^ 2) *
      (ℓ⁻¹ * (-((a - aS) / 2) * j4) + (ℓ ^ 2)⁻¹ * (b / 6) * j6) ≤
      (b / (a - aS) ^ 2) * E :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  refine le_trans ?_ hmul
  rw [hℓ_eq]
  have heq : -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * j4 - i6⁻¹ * j6) =
      (b / (a - aS) ^ 2) *
        (((2 * i6 * b) / (3 * i4 * (a - aS)))⁻¹ * (-((a - aS) / 2) * j4) +
          (((2 * i6 * b) / (3 * i4 * (a - aS))) ^ 2)⁻¹ * (b / 6) * j6) := by
    field_simp [hb.ne', hda.ne', hi4.ne', hi6.ne']
    ring
  exact heq.le

private lemma rescaled_energy_lower {Q₀ u : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) {a b : ℝ} (ha : aStar < a) (hb : 0 < b)
    (hu : IsNLSMinimizer 2 a b u) :
    -(3 * quartic2d Q₀ ^ 2 / (8 * sextic2d Q₀)) *
      (2 * (quartic2d Q₀)⁻¹ * quartic2d (cubic2dRescale Q₀ hQ₀_mem ha hb u) -
        (sextic2d Q₀)⁻¹ * sextic2d (cubic2dRescale Q₀ hQ₀_mem ha hb u)) ≤
      (b / (a - aStar) ^ 2) * nlsInfEnergy 2 a b :=
  rescaled_energy_lower_alg ha hb (integral_pow_four_pos_of_mem_massSphere hQ₀_mem)
    (integral_pow_six_pos_of_mem_massSphere hQ₀_mem) (cubic2dScale_pos hQ₀_mem ha hb)
    (cubic2dScale_def Q₀ a b)
    (weinstein_gn_unit_2d (cubic2dRescale_mem_massSphere hQ₀_mem ha hb hu.mem_massSphere))
    (hu.energy_eq.symm.trans (nlsEnergy_eq_cubic2dRescale hQ₀_mem ha hb))

private lemma rescaled_energy_upper {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℝ} (ha : aStar < a) (hb : 0 < b) :
    (b / (a - aStar) ^ 2) * nlsInfEnergy 2 a b ≤
      -(3 * quartic2d Q₀ ^ 2) / (8 * sextic2d Q₀) := by
  have hi6 : 0 < sextic2d Q₀ := integral_pow_six_pos_of_mem_massSphere hQ₀_mem
  have hda : 0 < a - aStar := sub_pos.mpr ha
  have hmul := mul_le_mul_of_nonneg_left
    (nlsInfEnergy_cubic_2d_upper_bound hQ₀_mem hQ₀_opt ha hb)
    (by positivity : 0 ≤ b / (a - aStar) ^ 2)
  refine hmul.trans_eq ?_
  change (b / (a - aStar) ^ 2) * (-(3 * quartic2d Q₀ ^ 2 * (a - aStar) ^ 2) /
      (8 * sextic2d Q₀ * b)) = -(3 * quartic2d Q₀ ^ 2) / (8 * sextic2d Q₀)
  field_simp [hb.ne', hda.ne', hi6.ne']

private lemma normalized_moment_ineq_of_bounds {i4 i6 j4 j6 e : ℝ}
    (hi4 : 0 < i4) (hi6 : 0 < i6)
    (hlow : -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * j4 - i6⁻¹ * j6) ≤ e)
    (hup : e ≤ -(3 * i4 ^ 2) / (8 * i6)) :
    1 ≤ 2 * i4⁻¹ * j4 - i6⁻¹ * j6 := by
  have hc : 0 < 3 * i4 ^ 2 / (8 * i6) := by positivity
  have h1 : -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * j4 - i6⁻¹ * j6) ≤
      -(3 * i4 ^ 2 / (8 * i6)) := by
    calc -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * j4 - i6⁻¹ * j6)
        ≤ e := hlow
      _ ≤ -(3 * i4 ^ 2) / (8 * i6) := hup
      _ = -(3 * i4 ^ 2 / (8 * i6)) := neg_div _ _
  nlinarith

private lemma moment_bounds_alg {i4 i6 j4 j6 : ℝ} (hi4 : 0 < i4) (hi6 : 0 < i6)
    (hj6_nn : 0 ≤ j6) (hcs : j4 ^ 2 ≤ j6) (hineq : 1 ≤ 2 * i4⁻¹ * j4 - i6⁻¹ * j6) :
    i4 / 2 ≤ j4 ∧ j4 ≤ 2 * i6 / i4 := by
  have hj4_low : i4 / 2 ≤ j4 := by
    have h1 : 1 ≤ 2 * i4⁻¹ * j4 := by
      have : 0 ≤ i6⁻¹ * j6 := by positivity
      linarith
    have h2 : i4 * 1 ≤ i4 * (2 * i4⁻¹ * j4) := mul_le_mul_of_nonneg_left h1 hi4.le
    have h3 : i4 * (2 * i4⁻¹ * j4) = 2 * j4 := by field_simp [hi4.ne']
    linarith
  have hj4_pos : 0 < j4 := lt_of_lt_of_le (half_pos hi4) hj4_low
  have hrel : i4 * j6 ≤ 2 * i6 * j4 := by
    have h1 : i6⁻¹ * j6 ≤ 2 * i4⁻¹ * j4 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hi4 hi6).le
    have hl : (i4 * i6) * (i6⁻¹ * j6) = i4 * j6 := by field_simp [hi6.ne']
    have hr : (i4 * i6) * (2 * i4⁻¹ * j4) = 2 * i6 * j4 := by field_simp [hi4.ne']
    linarith
  have hsq : i4 * j4 ^ 2 ≤ 2 * i6 * j4 :=
    (mul_le_mul_of_nonneg_left hcs hi4.le).trans hrel
  exact ⟨hj4_low, (le_div_iff₀' hi4).mpr (by nlinarith)⟩

private lemma deficit_and_grad_alg {a b aS ℓ g2 j4 j6 U E : ℝ}
    (ha : aS < a) (hb : 0 < b) (hℓ : 0 < ℓ) (haS : 0 < aS)
    (hj6_nn : 0 ≤ j6) (hj4_up : j4 ≤ U) (hgn : (aS / 2) * j4 ≤ g2)
    (hE_neg : E < 0) (hE : E = ℓ⁻¹ * (g2 - (a / 2) * j4) + (ℓ ^ 2)⁻¹ * (b / 6) * j6) :
    0 ≤ g2 - (aS / 2) * j4 ∧
    g2 - (aS / 2) * j4 ≤ ((a - aS) / 2) * U ∧
    g2 ≤ (a / 2) * U := by
  have h6_nn : 0 ≤ (ℓ ^ 2)⁻¹ * (b / 6) * j6 := by positivity
  have hmul : ℓ⁻¹ * (g2 - (a / 2) * j4) ≤ 0 := by linarith
  have hle : g2 - (a / 2) * j4 ≤ 0 := nonpos_of_mul_nonpos_right hmul (inv_pos.mpr hℓ)
  have hdef : g2 - (aS / 2) * j4 ≤ ((a - aS) / 2) * j4 := by linarith
  refine ⟨sub_nonneg.mpr hgn, hdef.trans (mul_le_mul_of_nonneg_left hj4_up (by linarith)), ?_⟩
  have ha_pos : 0 < a := haS.trans ha
  exact (by linarith : g2 ≤ (a / 2) * j4).trans
    (mul_le_mul_of_nonneg_left hj4_up (half_pos ha_pos).le)

private lemma sextic2d_nonneg (w : H₀¹(⊤Ω[2])) : 0 ≤ sextic2d w :=
  integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _

private lemma weinstein_deficit_and_grad_bounds {Q₀ u : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℝ} (ha : aStar < a) (hb : 0 < b) (hu : IsNLSMinimizer 2 a b u) :
    quartic2d Q₀ / 2 ≤ quartic2d (cubic2dRescale Q₀ hQ₀_mem ha hb u) ∧
    0 ≤ weinsteinDeficit2d (cubic2dRescale Q₀ hQ₀_mem ha hb u) ∧
    weinsteinDeficit2d (cubic2dRescale Q₀ hQ₀_mem ha hb u) ≤
      ((a - aStar) / 2) * (2 * sextic2d Q₀ / quartic2d Q₀) ∧
    gradSq2d (cubic2dRescale Q₀ hQ₀_mem ha hb u) ≤
      (a / 2) * (2 * sextic2d Q₀ / quartic2d Q₀) := by
  have hi4 : 0 < quartic2d Q₀ := integral_pow_four_pos_of_mem_massSphere hQ₀_mem
  have hi6 : 0 < sextic2d Q₀ := integral_pow_six_pos_of_mem_massSphere hQ₀_mem
  have hw_mem := cubic2dRescale_mem_massSphere hQ₀_mem ha hb hu.mem_massSphere
  have hmom := normalized_moment_ineq_of_bounds hi4 hi6
    (rescaled_energy_lower hQ₀_mem ha hb hu) (rescaled_energy_upper hQ₀_mem hQ₀_opt ha hb)
  have hj6_nn := sextic2d_nonneg (cubic2dRescale Q₀ hQ₀_mem ha hb u)
  have ⟨hj4_low, hj4_up⟩ := moment_bounds_alg hi4 hi6 hj6_nn
    (sq_integral_pow_four_le_integral_pow_six_2d hw_mem) hmom
  have ⟨h1, h2, h3⟩ := deficit_and_grad_alg ha hb (cubic2dScale_pos hQ₀_mem ha hb) aStar_pos
    hj6_nn hj4_up (weinstein_gn_unit_2d hw_mem) (nlsInfEnergy_neg_2d ha hb)
    (hu.energy_eq.symm.trans (nlsEnergy_eq_cubic2dRescale hQ₀_mem ha hb))
  exact ⟨hj4_low, h1, h2, h3⟩

end RescaledBounds

section SubsequentialCompactness

private lemma pow_four_le_mul_abs_cube_add_pow_six {A y : ℝ} (hA : 0 < A) :
    y ^ 4 ≤ A * |y| ^ (3 : ℝ) + (A ^ 2)⁻¹ * y ^ 6 := by
  have h3 : |y| ^ (3 : ℝ) = |y| ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3]
  by_cases hy : |y| ≤ A
  · have hy4 : y ^ 4 = |y| * |y| ^ 3 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |y| * |y| ^ 3 := by ring
    have h1 : y ^ 4 ≤ A * |y| ^ 3 :=
      hy4 ▸ mul_le_mul_of_nonneg_right hy (pow_nonneg (abs_nonneg y) 3)
    have h2 : 0 ≤ (A ^ 2)⁻¹ * y ^ 6 := by positivity
    linarith
  · push Not at hy
    have hy2 : A ^ 2 ≤ y ^ 2 := by
      have h : A ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ hA.le hy.le 2
      rwa [sq_abs] at h
    have h1 : y ^ 4 ≤ (A ^ 2)⁻¹ * y ^ 6 := by
      have hmul : A ^ 2 * y ^ 4 ≤ y ^ 6 := by
        calc A ^ 2 * y ^ 4 ≤ y ^ 2 * y ^ 4 :=
              mul_le_mul_of_nonneg_right hy2 (Even.pow_nonneg (by decide : Even 4) y)
          _ = y ^ 6 := by ring
      have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg A))
      rwa [inv_mul_cancel_left₀ (pow_pos hA 2).ne'] at this
    have h2 : 0 ≤ A * |y| ^ 3 := mul_nonneg hA.le (pow_nonneg (abs_nonneg y) 3)
    linarith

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
  obtain ⟨C₆, hC₆, hsobolev6⟩ := exists_integral_pow_six_le_norm (d := 2) (by decide) le_rfl
  let K : ℝ := C₆ * max M 0 ^ 6
  have hK : 0 ≤ K := by positivity
  let A : ℝ := √(2 * (K + 1) / η₄)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = 2 * (K + 1) / η₄ := Real.sq_sqrt (by positivity)
  refine ⟨η₄ / (2 * A), by positivity, fun u hu h4 ↦ ?_⟩
  have hsub23 : IsEnergySubcritical 2 3 :=
    isEnergySubcritical_of_le_two (by decide) le_rfl (by norm_num)
  have hint3 : Integrable (fun x : ℝ^[2] ↦ |W1p.value (u : H¹(⊤Ω[2])) x| ^ (3 : ℝ)) volume :=
    ((exists_global_sobolev_rpow_le hsub23).choose_spec.2 u).2.1
  have hint_le := integral_le_const_mul_add_const_mul
    (integrable_pow_four_value (by decide) le_rfl u) hint3
    (integrable_pow_six_value (by decide) le_rfl u)
    fun x ↦ pow_four_le_mul_abs_cube_add_pow_six hA
  have h6_le : (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6) ≤ K :=
    (hsobolev6 u).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg u) (hu.trans (le_max_left M 0)) 6) hC₆)
  have h6_bound : (A ^ 2)⁻¹ * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6) ≤ η₄ / 2 := by
    calc (A ^ 2)⁻¹ * (∫ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ^ 6)
        ≤ (A ^ 2)⁻¹ * (K + 1) := by
          gcongr; exact h6_le.trans (le_add_of_nonneg_right zero_le_one)
      _ = η₄ / 2 := by
          rw [hA2]; field_simp [hη₄.ne', (show 0 < K + 1 by positivity).ne']
  have hmul : η₄ / 2 ≤ A * ∫ x : ℝ^[2], |W1p.value (u : H¹(⊤Ω[2])) x| ^ (3 : ℝ) := by linarith
  exact (div_le_iff₀' (mul_pos zero_lt_two hA)).mpr (by linarith)

private lemma exists_lions_shift_2d {η₄ M : ℝ} (hη₄ : 0 < η₄) (hM : 0 < M)
    {w : ℕ → H₀¹(⊤Ω[2])} (hnorm : ∀ k, ‖w k‖ ≤ M)
    (h4 : ∀ k, η₄ ≤ ∫ x : ℝ^[2], W1p.value (w k : H¹(⊤Ω[2])) x ^ 4) :
    ∃ (R δ : ℝ) (z : ℕ → ℝ^[2]), 0 < R ∧ 0 < δ ∧ ∀ k : ℕ,
      δ ≤ ∫ x in ball (z k) R, W1p.value (w k : H¹(⊤Ω[2])) x ^ 2 := by
  have hsub : IsMassSubcritical 2 3 := isMassSubcritical_iff.mpr
    ⟨by decide, by norm_num, by rw [massCriticalExponent_def]; norm_num⟩
  obtain ⟨η₃, hη₃, h3_lower⟩ := integral_cube_lower_bound_2d (M := M) hη₄
  obtain ⟨R, C_L, θ, hR, hCL, hθ0, hθ1, hlions⟩ := exists_lions_nonvanishing_estimate hsub
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hα_pos : 0 < (3 : ℝ) * (1 - θ) / 2 := by positivity
  have hden : 0 < C_L * (M ^ 2) ^ ((3 : ℝ) * θ / 2) :=
    mul_pos hCL (Real.rpow_pos_of_pos (sq_pos_of_pos hM) _)
  have hc₀_pos : 0 < η₃ / (C_L * (M ^ 2) ^ ((3 : ℝ) * θ / 2)) := div_pos hη₃ hden
  let δ₀ : ℝ := (η₃ / (C_L * (M ^ 2) ^ ((3 : ℝ) * θ / 2))) ^ (1 / ((3 : ℝ) * (1 - θ) / 2))
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hc₀_pos _
  have hy_ex : ∀ k : ℕ, ∃ y : ℝ^[2],
      δ₀ / 2 ≤ ∫ x in ball y R, W1p.value (w k : H¹(⊤Ω[2])) x ^ 2 := fun k ↦ by
    have hsq_abs : Integrable (fun x : ℝ^[2] ↦ |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2) volume := by
      simpa only [sq_abs] using integrable_pow_two_value (w k)
    have hbdd_y : BddAbove (range fun y : ℝ^[2] ↦
        ∫ x in ball y R, |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2) :=
      ⟨∫ x : ℝ^[2], |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2, by
        rintro _ ⟨y, rfl⟩
        exact setIntegral_le_integral hsq_abs (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩
    have hSn_nn : 0 ≤ ⨆ y : ℝ^[2], ∫ x in ball y R, |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2 :=
      le_ciSup_of_le hbdd_y 0 (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
    have hSn_pow : η₃ / (C_L * (M ^ 2) ^ ((3 : ℝ) * θ / 2)) ≤
        (⨆ y : ℝ^[2], ∫ x in ball y R, |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2) ^
          ((3 : ℝ) * (1 - θ) / 2) := by
      have hMn : (‖w k‖ ^ 2) ^ ((3 : ℝ) * θ / 2) ≤ (M ^ 2) ^ ((3 : ℝ) * θ / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hnorm k) 2)
          (by positivity)
      have h1 : η₃ ≤ C_L *
          (⨆ y : ℝ^[2], ∫ x in ball y R, |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2) ^
            ((3 : ℝ) * (1 - θ) / 2) *
          (M ^ 2) ^ ((3 : ℝ) * θ / 2) :=
        (h3_lower (w k) (hnorm k) (h4 k)).trans ((hlions (w k)).trans (by gcongr))
      rw [mul_right_comm] at h1
      exact (div_le_iff₀ hden).mpr (by linarith)
    have hSn_ge : δ₀ ≤ ⨆ y : ℝ^[2], ∫ x in ball y R, |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2 := by
      have h1 := Real.rpow_le_rpow hc₀_pos.le hSn_pow (one_div_pos.mpr hα_pos).le
      rw [← Real.rpow_mul hSn_nn, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h1
      exact h1
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup
      (by linarith : δ₀ / 2 < ⨆ y : ℝ^[2], ∫ x in ball y R, |W1p.value (w k : H¹(⊤Ω[2])) x| ^ 2)
    refine ⟨y, hy.le.trans_eq ?_⟩
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun _ _ ↦ sq_abs _
  choose z hz using hy_ex
  exact ⟨R, δ₀ / 2, z, hR, half_pos hδ₀_pos, hz⟩

private lemma integral_ball_translateUniv_neg {d : ℕ} (R : ℝ) (y : ℝ^[d]) (u : H₀¹(⊤Ω[d])) :
    ∫ x in ball y R, W1p.value (u : H¹(⊤Ω[d])) x ^ 2 =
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
  refine hshift.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (W1p0.value_translateUniv_ae (-y) u)] with x hx
  rw [hx, sub_neg_eq_add]

private lemma norm_value_pos_of_ball_lower_2d {R δ : ℝ} (hδ : 0 < δ)
    {v : ℕ → H₀¹(⊤Ω[2])} {w₀ : H₀¹(⊤Ω[2])}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₀¹(⊤Ω[2]) (v k)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[2]) w₀)))
    (hv_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[2]) R,
      W1p.value (v k : H¹(⊤Ω[2])) x ^ 2) :
    0 < ‖W1p.value (w₀ : H¹(⊤Ω[2]))‖ ∧ w₀ ≠ 0 := by
  have hrel := tendsto_setIntegral_sq_sub_zero_of_weak hv_weak R
  have hball_w₀ : δ ≤ 2 * ∫ x in ball (0 : ℝ^[2]) R, W1p.value (w₀ : H¹(⊤Ω[2])) x ^ 2 := by
    have hupper : ∀ k, δ ≤ 2 * (∫ x in ball (0 : ℝ^[2]) R,
        (W1p.value (v k : H¹(⊤Ω[2])) x - W1p.value (w₀ : H¹(⊤Ω[2])) x) ^ 2) +
        2 * ∫ x in ball (0 : ℝ^[2]) R, W1p.value (w₀ : H¹(⊤Ω[2])) x ^ 2 := fun k ↦ by
      have hint_diff : IntegrableOn (fun x : ℝ^[2] ↦
          (W1p.value (v k : H¹(⊤Ω[2])) x - W1p.value (w₀ : H¹(⊤Ω[2])) x) ^ 2)
          (ball (0 : ℝ^[2]) R) volume := by
        have hm := (Lp.memLp (W1p.value (v k : H¹(⊤Ω[2])) -
          W1p.value (w₀ : H¹(⊤Ω[2])))).integrable_sq
        simp only [Opens.coe_top, Measure.restrict_univ] at hm
        refine hm.integrableOn.congr_fun_ae ?_
        have hsub_ae := Lp.coeFn_sub (W1p.value (v k : H¹(⊤Ω[2]))) (W1p.value (w₀ : H¹(⊤Ω[2])))
        simp only [Opens.coe_top, Measure.restrict_univ] at hsub_ae
        filter_upwards [ae_restrict_of_ae hsub_ae] with x hx
        rw [hx, Pi.sub_apply]
      have hm := integral_le_const_mul_add_const_mul
        ((integrable_pow_two_value (v k)).integrableOn (s := ball (0 : ℝ^[2]) R))
        hint_diff
        ((integrable_pow_two_value w₀).integrableOn (s := ball (0 : ℝ^[2]) R)) fun x ↦ by
          nlinarith [sq_nonneg (W1p.value (v k : H¹(⊤Ω[2])) x - 2 * W1p.value (w₀ : H¹(⊤Ω[2])) x)]
      exact (hv_ball k).trans hm
    have hlim : Tendsto (fun k ↦ 2 * (∫ x in ball (0 : ℝ^[2]) R,
        (W1p.value (v k : H¹(⊤Ω[2])) x - W1p.value (w₀ : H¹(⊤Ω[2])) x) ^ 2) +
        2 * ∫ x in ball (0 : ℝ^[2]) R, W1p.value (w₀ : H¹(⊤Ω[2])) x ^ 2) atTop
        (𝓝 (2 * ∫ x in ball (0 : ℝ^[2]) R, W1p.value (w₀ : H¹(⊤Ω[2])) x ^ 2)) := by
      simpa only [mul_zero, zero_add] using
        ((hrel.const_mul 2).add_const
          (2 * ∫ x in ball (0 : ℝ^[2]) R, W1p.value (w₀ : H¹(⊤Ω[2])) x ^ 2))
    exact ge_of_tendsto hlim (Eventually.of_forall hupper)
  have htot : ∫ x in ball (0 : ℝ^[2]) R, W1p.value (w₀ : H¹(⊤Ω[2])) x ^ 2 ≤
      ‖W1p.value (w₀ : H¹(⊤Ω[2]))‖ ^ 2 := by
    rw [← integral_pow_two_value_eq w₀]
    exact setIntegral_le_integral (integrable_pow_two_value w₀)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hsq_pos : 0 < ‖W1p.value (w₀ : H¹(⊤Ω[2]))‖ ^ 2 := by linarith
  have hv_pos : 0 < ‖W1p.value (w₀ : H¹(⊤Ω[2]))‖ :=
    norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  refine ⟨hv_pos, fun hw0 ↦ ?_⟩
  rw [hw0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hv_pos
  exact lt_irrefl 0 hv_pos

private lemma one_sub_sub_eq_of_eq_one {a b : ℝ} (ha : a = 1) : 1 - (a ^ 2 - b) = b := by
  rw [ha]; ring

private lemma deficit_sub_alg {c g1 g2 i1 i2 : ℝ} :
    (g1 - g2) - c * (i1 - i2) = (g1 - c * i1) - (g2 - c * i2) := by ring

private lemma sub_sub_cancel_alg {x y : ℝ} : x - (x - y) = y := by ring

private lemma sub_add_cancel_alg {x y : ℝ} : (x - y) + y = x := by ring

private lemma tendsto_add_mul_zero {f g : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k + c * g k) atTop (𝓝 0) := by
  simpa only [mul_zero, add_zero] using hf.add (hg.const_mul c)

private lemma tendsto_zero_of_sq_eq_add {f g h : ℕ → ℝ}
    (hf : Tendsto (fun k ↦ f k ^ 2) atTop (𝓝 0)) (hg : Tendsto (fun k ↦ g k ^ 2) atTop (𝓝 0))
    (hnn : ∀ k, 0 ≤ h k) (hsq : ∀ k, h k ^ 2 = f k ^ 2 + g k ^ 2) :
    Tendsto h atTop (𝓝 0) := by
  have hsum : Tendsto (fun k ↦ h k ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ f k ^ 2 + g k ^ 2) atTop (𝓝 0) := by
      simpa only [add_zero] using hf.add hg
    exact h1.congr fun k ↦ (hsq k).symm
  have hrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsum
  simpa only [Function.comp_def, Real.sqrt_zero] using hrt.congr fun k ↦ Real.sqrt_sq (hnn k)

private lemma tendsto_of_sub_tendsto_add_zero {f g : ℕ → ℝ} {L : ℝ}
    (hsub : Tendsto (fun k ↦ f k - g k) atTop (𝓝 L)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 L) := by
  simpa only [add_zero] using (hsub.add hg).congr fun _ ↦ sub_add_cancel_alg

private lemma weinstein_deficit_split_2d {M : ℝ}
    {v : ℕ → H₀¹(⊤Ω[2])} {w₀ : H₀¹(⊤Ω[2])} (hv_bdd : ∀ k, ‖v k‖ ≤ M)
    (hv_def : Tendsto (fun k ↦ weinsteinDeficit2d (v k)) atTop (𝓝 0))
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₀¹(⊤Ω[2]) (v k)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[2]) w₀)))
    (hv_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (v k : H¹(⊤Ω[2])) x) atTop
      (𝓝 (W1p.value (w₀ : H¹(⊤Ω[2])) x))) :
    Tendsto (fun k ↦ weinsteinDeficit2d (v k - w₀)) atTop (𝓝 (-weinsteinDeficit2d w₀)) := by
  have h4_bl := brezisLieb_tendsto (isEnergySubcritical_of_le_two (by decide) le_rfl
    (by norm_num : (2 : ℝ) < 4)) ⟨M, hv_bdd⟩ hv_ae
  simp_rw [abs_rpow_four_eq] at h4_bl
  have hD_split : Tendsto (fun k ↦ weinsteinDeficit2d (v k) - weinsteinDeficit2d (v k - w₀))
      atTop (𝓝 (weinsteinDeficit2d w₀)) :=
    ((tendsto_gradient_norm_sq_sub_of_weak hv_weak).sub (h4_bl.const_mul (aStar / 2))).congr
      fun _ ↦ deficit_sub_alg
  simpa only [zero_sub] using (hv_def.sub hD_split).congr fun _ ↦ sub_sub_cancel_alg

private lemma weinstein_deficit_nonneg_of_valSq_le_one {u : H₀¹(⊤Ω[2])} (hu : valSq2d u ≤ 1) :
    0 ≤ weinsteinDeficit2d u := by
  have hgn : (aStar / 2) * quartic2d u ≤ gradSq2d u * valSq2d u := weinstein_gagliardoNirenberg_2d u
  have hgr_nn : 0 ≤ gradSq2d u := sq_nonneg _
  change 0 ≤ gradSq2d u - (aStar / 2) * quartic2d u
  nlinarith

private lemma gradSq2d_pos_of_ne_zero {w₀ : H₀¹(⊤Ω[2])} (hw₀_ne : w₀ ≠ 0) :
    0 < gradSq2d w₀ := by
  have h4_pos : 0 < quartic2d w₀ := integral_even_pow_pos_of_ne_zero (by decide) (by decide)
    hw₀_ne (integrable_pow_four_value (by decide) le_rfl w₀)
  have hprod_pos : 0 < gradSq2d w₀ * valSq2d w₀ :=
    lt_of_lt_of_le (mul_pos (half_pos aStar_pos) h4_pos) (weinstein_gagliardoNirenberg_2d w₀)
  exact pos_of_mul_pos_left hprod_pos (sq_nonneg _)

private lemma mem_massSphere_of_valSq_eq_one {w₀ : H₀¹(⊤Ω[2])} (h : valSq2d w₀ = 1) :
    w₀ ∈ massSphere ⊤Ω[2] 1 := by
  rw [mem_massSphere_iff]
  have hsq : ‖W1p.value (w₀ : H¹(⊤Ω[2]))‖ ^ 2 = 1 := h
  nlinarith [norm_nonneg (W1p.value (w₀ : H¹(⊤Ω[2])))]

private lemma weinstein_limit_unit_opt_alg {g2 v2 q4 c : ℝ} (hg2 : 0 < g2) (hv2_le : v2 ≤ 1)
    (hgn : c * q4 ≤ g2 * v2) (hd_le : g2 - c * q4 ≤ 0) :
    v2 = 1 ∧ 1 - v2 = 0 ∧ -(g2 - c * q4) = 0 ∧ c * q4 = g2 * v2 := by
  have hv2 : v2 = 1 := by nlinarith
  exact ⟨hv2, by linarith, by nlinarith, by nlinarith⟩

private lemma tendsto_valSq2d_rem_of_weak {v : ℕ → H₀¹(⊤Ω[2])} {w₀ : H₀¹(⊤Ω[2])}
    (hv_sph : ∀ k, v k ∈ massSphere ⊤Ω[2] 1)
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₀¹(⊤Ω[2]) (v k)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[2]) w₀))) :
    Tendsto (fun k ↦ valSq2d (v k - w₀)) atTop (𝓝 (1 - valSq2d w₀)) :=
  ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_value_norm_sq_sub_of_weak hv_weak)).congr
    fun k ↦ one_sub_sub_eq_of_eq_one (mem_massSphere_iff.mp (hv_sph k))

private lemma weinstein_gn_2d (u : H₀¹(⊤Ω[2])) :
    (aStar / 2) * quartic2d u ≤ gradSq2d u * valSq2d u :=
  weinstein_gagliardoNirenberg_2d u

private lemma isWeinsteinOptimizer_of_eq_2d {w₀ : H₀¹(⊤Ω[2])} (hne : w₀ ≠ 0)
    (heq : (aStar / 2) * quartic2d w₀ = gradSq2d w₀ * valSq2d w₀) :
    IsWeinsteinOptimizer w₀ :=
  isWeinsteinOptimizer_iff.mpr ⟨hne, heq⟩

private lemma weinstein_limit_of_weak_ae {R δ M : ℝ} (hδ : 0 < δ)
    {v : ℕ → H₀¹(⊤Ω[2])} {w₀ : H₀¹(⊤Ω[2])}
    (hv_sph : ∀ k, v k ∈ massSphere ⊤Ω[2] 1) (hv_bdd : ∀ k, ‖v k‖ ≤ M)
    (hv_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[2]) R, W1p.value (v k : H¹(⊤Ω[2])) x ^ 2)
    (hv_def : Tendsto (fun k ↦ weinsteinDeficit2d (v k)) atTop (𝓝 0))
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₀¹(⊤Ω[2]) (v k)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[2]) w₀)))
    (hv_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (v k : H¹(⊤Ω[2])) x) atTop
      (𝓝 (W1p.value (w₀ : H¹(⊤Ω[2])) x))) :
    w₀ ∈ massSphere ⊤Ω[2] 1 ∧ IsWeinsteinOptimizer w₀ ∧
      Tendsto (fun k ↦ valSq2d (v k - w₀)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ weinsteinDeficit2d (v k - w₀)) atTop (𝓝 0) := by
  have hpos := norm_value_pos_of_ball_lower_2d hδ hv_weak hv_ball
  have hL2_rem := tendsto_valSq2d_rem_of_weak hv_sph hv_weak
  have hρ_le : valSq2d w₀ ≤ 1 := sub_nonneg.mp (ge_of_tendsto hL2_rem
    (Eventually.of_forall fun _ ↦ sq_nonneg _))
  have hev_le1 : ∀ᶠ k in atTop, valSq2d (v k - w₀) ≤ 1 :=
    ((tendsto_order.mp hL2_rem).2 1 (sub_lt_self 1 (sq_pos_of_pos hpos.1))).mono fun _ hk ↦ hk.le
  have hD_rem := weinstein_deficit_split_2d hv_bdd hv_def hv_weak hv_ae
  have hD_w₀_le : weinsteinDeficit2d w₀ ≤ 0 := neg_nonneg.mp (ge_of_tendsto hD_rem
    (hev_le1.mono fun _ hk ↦ weinstein_deficit_nonneg_of_valSq_le_one hk))
  have halg := weinstein_limit_unit_opt_alg (gradSq2d_pos_of_ne_zero hpos.2) hρ_le
    (weinstein_gn_2d w₀) hD_w₀_le
  have h0_L2 : 1 - valSq2d w₀ = 0 := halg.2.1
  have h0_D : -weinsteinDeficit2d w₀ = 0 := halg.2.2.1
  rw [h0_L2] at hL2_rem
  rw [h0_D] at hD_rem
  exact ⟨mem_massSphere_of_valSq_eq_one halg.1,
    isWeinsteinOptimizer_of_eq_2d hpos.2 halg.2.2.2,
    hL2_rem, hD_rem⟩

private lemma strong_tendsto_of_weinstein_rem_zero {M : ℝ}
    {v : ℕ → H₀¹(⊤Ω[2])} {w₀ : H₀¹(⊤Ω[2])} (hv_bdd : ∀ k, ‖v k‖ ≤ M)
    (hval_sq_0 : Tendsto (fun k ↦ valSq2d (v k - w₀)) atTop (𝓝 0))
    (hD_rem_0 : Tendsto (fun k ↦ weinsteinDeficit2d (v k - w₀)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 w₀) := by
  have hM_rem : ∀ k, ‖v k - w₀‖ ≤ M + ‖w₀‖ := fun k ↦
    (norm_sub_le (v k) w₀).trans (add_le_add (hv_bdd k) le_rfl)
  have h4_rem_0 : Tendsto (fun k ↦ quartic2d (v k - w₀)) atTop (𝓝 0) := by
    have htop : Tendsto (fun k ↦ (2 / aStar) * (M + ‖w₀‖) ^ 2 * valSq2d (v k - w₀))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hval_sq_0.const_mul ((2 / aStar) * (M + ‖w₀‖) ^ 2)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _)
      (fun k ↦ ?_) htop
    have hgr : gradSq2d (v k - w₀) ≤ (M + ‖w₀‖) ^ 2 := by
      have hn : ‖v k - w₀‖ ^ 2 ≤ (M + ‖w₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM_rem k) 2
      have heq : ‖v k - w₀‖ ^ 2 = valSq2d (v k - w₀) + gradSq2d (v k - w₀) :=
        W1p0.norm_sq_eq (v k - w₀)
      have hvn : 0 ≤ valSq2d (v k - w₀) := sq_nonneg _
      linarith
    have hmul : (aStar / 2) * quartic2d (v k - w₀) ≤ (M + ‖w₀‖) ^ 2 * valSq2d (v k - w₀) :=
      (weinstein_gagliardoNirenberg_2d (v k - w₀)).trans
        (mul_le_mul_of_nonneg_right hgr (sq_nonneg _))
    exact ((le_div_iff₀' (half_pos aStar_pos)).mpr hmul).trans_eq (by field_simp [aStar_pos.ne'])
  have hgrad_sq_0 : Tendsto (fun k ↦ gradSq2d (v k - w₀)) atTop (𝓝 0) :=
    (tendsto_add_mul_zero (c := aStar / 2) hD_rem_0 h4_rem_0).congr fun _ ↦ sub_add_cancel_alg
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_of_sq_eq_add hval_sq_0 hgrad_sq_0
    (fun k ↦ norm_nonneg (v k - w₀)) (fun k ↦ W1p0.norm_sq_eq (v k - w₀)))

private lemma tendsto_quartic_sextic_of_strong_ae_2d {M : ℝ}
    {v : ℕ → H₀¹(⊤Ω[2])} {w₀ : H₀¹(⊤Ω[2])} (hv_bdd : ∀ k, ‖v k‖ ≤ M)
    (hv_strong : Tendsto v atTop (𝓝 w₀))
    (hv_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (v k : H¹(⊤Ω[2])) x) atTop
      (𝓝 (W1p.value (w₀ : H¹(⊤Ω[2])) x))) :
    Tendsto (fun k ↦ quartic2d (v k)) atTop (𝓝 (quartic2d w₀)) ∧
    Tendsto (fun k ↦ sextic2d (v k)) atTop (𝓝 (sextic2d w₀)) := by
  have hnorm_0 : Tendsto (fun k ↦ ‖v k - w₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv_strong
  have h4_bl := brezisLieb_tendsto
    (isEnergySubcritical_of_le_two (by decide) le_rfl (by norm_num : (2 : ℝ) < 4))
    ⟨M, hv_bdd⟩ hv_ae
  have h6_bl := brezisLieb_tendsto
    (isEnergySubcritical_of_le_two (by decide) le_rfl (by norm_num : (2 : ℝ) < 6))
    ⟨M, hv_bdd⟩ hv_ae
  simp_rw [abs_rpow_four_eq] at h4_bl
  simp_rw [abs_rpow_six_eq] at h6_bl
  obtain ⟨C₄, _, hsob4⟩ := exists_integral_pow_four_le_norm (d := 2) (by decide) le_rfl
  obtain ⟨C₆, _, hsob6⟩ := exists_integral_pow_six_le_norm (d := 2) (by decide) le_rfl
  have h4_rem_0 : Tendsto (fun k ↦ quartic2d (v k - w₀)) atTop (𝓝 0) := by
    have htop : Tendsto (fun k ↦ C₄ * ‖v k - w₀‖ ^ 4) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] using (hnorm_0.pow 4).const_mul C₄
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _)
      (fun k ↦ hsob4 (v k - w₀)) htop
  have h6_rem_0 : Tendsto (fun k ↦ sextic2d (v k - w₀)) atTop (𝓝 0) := by
    have htop : Tendsto (fun k ↦ C₆ * ‖v k - w₀‖ ^ 6) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (6 : ℕ) ≠ 0), mul_zero] using (hnorm_0.pow 6).const_mul C₆
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 6) _)
      (fun k ↦ hsob6 (v k - w₀)) htop
  exact ⟨tendsto_of_sub_tendsto_add_zero h4_bl h4_rem_0,
    tendsto_of_sub_tendsto_add_zero h6_bl h6_rem_0⟩

private lemma scale_eq_one_alg {β i4 i6 j4 j6 : ℝ} (hβ : 0 < β) (hi4 : 0 < i4) (hi6 : 0 < i6)
    (h4 : j4 = β ^ 2 * i4) (h6 : j6 = β ^ 4 * i6)
    (hmom : 1 ≤ 2 * i4⁻¹ * j4 - i6⁻¹ * j6) :
    β = 1 ∧ j4 = i4 ∧ j6 = i6 := by
  rw [h4, h6] at hmom
  have hsimp : 2 * i4⁻¹ * (β ^ 2 * i4) - i6⁻¹ * (β ^ 4 * i6) = 2 * β ^ 2 - β ^ 4 := by
    field_simp [hi4.ne', hi6.ne']
  rw [hsimp] at hmom
  have hβ2 : β ^ 2 = 1 := by nlinarith [sq_nonneg (β ^ 2 - 1)]
  have hβ1 : β = 1 := by nlinarith
  exact ⟨hβ1, by rw [h4, hβ1, one_pow, one_mul], by rw [h6, hβ1, one_pow, one_mul]⟩

private lemma scale_eq_one_of_moment_ineq {Q₀ w₀ : H₀¹(⊤Ω[2])} {β : ℝ} (hβ : 0 < β)
    {y₀ : ℝ^[2]} (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1)
    (hw₀_eq : w₀ = W1p0.translateUniv y₀ (W1p0.fiberDilateUniv β hβ Q₀) ∨
      w₀ = -W1p0.translateUniv y₀ (W1p0.fiberDilateUniv β hβ Q₀))
    (hmom : 1 ≤ 2 * (quartic2d Q₀)⁻¹ * quartic2d w₀ - (sextic2d Q₀)⁻¹ * sextic2d w₀) :
    β = 1 ∧ quartic2d w₀ = quartic2d Q₀ ∧ sextic2d w₀ = sextic2d Q₀ := by
  have hi4 : 0 < quartic2d Q₀ := integral_pow_four_pos_of_mem_massSphere hQ₀_mem
  have hi6 : 0 < sextic2d Q₀ := integral_pow_six_pos_of_mem_massSphere hQ₀_mem
  have h4 : quartic2d w₀ = β ^ 2 * quartic2d Q₀ := by
    rcases hw₀_eq with rfl | rfl
    · exact (integral_pow_translateUniv y₀ 4 _).trans (integral_pow_four_fiberDilateUniv_2d hβ Q₀)
    · exact (integral_pow_even_neg (by decide) _).trans
        ((integral_pow_translateUniv y₀ 4 _).trans (integral_pow_four_fiberDilateUniv_2d hβ Q₀))
  have h6 : sextic2d w₀ = β ^ 4 * sextic2d Q₀ := by
    rcases hw₀_eq with rfl | rfl
    · exact (integral_pow_translateUniv y₀ 6 _).trans (integral_pow_six_fiberDilateUniv_2d hβ Q₀)
    · exact (integral_pow_even_neg (by decide) _).trans
        ((integral_pow_translateUniv y₀ 6 _).trans (integral_pow_six_fiberDilateUniv_2d hβ Q₀))
  exact scale_eq_one_alg hβ hi4 hi6 h4 h6 hmom

private lemma rescaled_seq_bounds {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n)) :
    ∃ M : ℝ, 0 < M ∧
      (∀ n, ‖cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)‖ ≤ M) ∧
      (∀ n, quartic2d Q₀ / 2 ≤ quartic2d (cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n))) ∧
      Tendsto (fun n ↦ weinsteinDeficit2d (cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)))
        atTop (𝓝 0) := by
  have hi4 : 0 < quartic2d Q₀ := integral_pow_four_pos_of_mem_massSphere hQ₀_mem
  have hi6 : 0 < sextic2d Q₀ := integral_pow_six_pos_of_mem_massSphere hQ₀_mem
  obtain ⟨A, hA⟩ := exists_forall_le_of_tendsto ha_lim
  let A' := max A 1
  have hA'_pos : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  let M : ℝ := √(1 + (A' / 2) * (2 * sextic2d Q₀ / quartic2d Q₀))
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = 1 + (A' / 2) * (2 * sextic2d Q₀ / quartic2d Q₀) :=
    Real.sq_sqrt (by positivity)
  refine ⟨M, hM_pos, fun n ↦ ?_,
    fun n ↦ (weinstein_deficit_and_grad_bounds hQ₀_mem hQ₀_opt (ha n) (hb n) (hu n)).1, ?_⟩
  · have hgrad := (weinstein_deficit_and_grad_bounds hQ₀_mem hQ₀_opt (ha n) (hb n) (hu n)).2.2.2
    have hval := mem_massSphere_iff.mp
      (cubic2dRescale_mem_massSphere hQ₀_mem (ha n) (hb n) (hu n).mem_massSphere)
    have hnsq : ‖cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)‖ ^ 2 =
        valSq2d (cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)) +
          gradSq2d (cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)) :=
      W1p0.norm_sq_eq _
    have hvsq : valSq2d (cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)) = 1 := by
      change ‖W1p.value (cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n) : H¹(⊤Ω[2]))‖ ^ 2 = 1
      rw [hval, one_pow]
    have hAn : a n / 2 ≤ A' / 2 := div_le_div_of_nonneg_right
      ((hA n).trans (le_max_left A 1)) zero_le_two
    have h264 : 0 ≤ 2 * sextic2d Q₀ / quartic2d Q₀ := by positivity
    have hmul := mul_le_mul_of_nonneg_right hAn h264
    nlinarith [norm_nonneg (cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n))]
  · have htop : Tendsto (fun n ↦ ((a n - aStar) / 2) * (2 * sextic2d Q₀ / quartic2d Q₀))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ a n - aStar) atTop (𝓝 0) := by
        simpa only [sub_self] using ha_lim.sub_const aStar
      simpa only [zero_div, zero_mul] using
        (hsub.div_const 2).mul_const (2 * sextic2d Q₀ / quartic2d Q₀)
    exact squeeze_zero
      (fun n ↦ (weinstein_deficit_and_grad_bounds hQ₀_mem hQ₀_opt (ha n) (hb n) (hu n)).2.1)
      (fun n ↦ (weinstein_deficit_and_grad_bounds hQ₀_mem hQ₀_opt (ha n) (hb n) (hu n)).2.2.1)
      htop

private lemma energy_limit_const_alg {i4 i6 : ℝ} (hi4 : 0 < i4) (hi6 : 0 < i6) :
    -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * i4 - i6⁻¹ * i6) = -(3 * i4 ^ 2) / (8 * i6) := by
  field_simp [hi4.ne', hi6.ne']
  ring

private lemma weinsteinDeficit2d_translateUniv (y : ℝ^[2]) (u : H₀¹(⊤Ω[2])) :
    weinsteinDeficit2d (W1p0.translateUniv y u) = weinsteinDeficit2d u :=
  congrArg₂ (fun g i4 ↦ g ^ 2 - (aStar / 2) * i4)
    (W1p0.norm_gradient_translateUniv y u)
    (integral_pow_translateUniv y 4 u)

private lemma lions_weinstein_compact_2d {η₄ M : ℝ} (hη₄ : 0 < η₄) (hM : 0 < M)
    {w : ℕ → H₀¹(⊤Ω[2])}
    (hw_sph : ∀ k, w k ∈ massSphere ⊤Ω[2] 1) (hw_bdd : ∀ k, ‖w k‖ ≤ M)
    (hw_4low : ∀ k, η₄ ≤ quartic2d (w k))
    (hw_def : Tendsto (fun k ↦ weinsteinDeficit2d (w k)) atTop (𝓝 0)) :
    ∃ (χ : ℕ → ℕ) (z : ℕ → ℝ^[2]) (w₀ : H₀¹(⊤Ω[2])),
      StrictMono χ ∧ w₀ ∈ massSphere ⊤Ω[2] 1 ∧ IsWeinsteinOptimizer w₀ ∧
      Tendsto (fun k ↦ W1p0.translateUniv (-z k) (w (χ k))) atTop (𝓝 w₀) ∧
      (∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (W1p0.translateUniv (-z k) (w (χ k)) : H¹(⊤Ω[2])) x)
        atTop (𝓝 (W1p.value (w₀ : H¹(⊤Ω[2])) x))) ∧
      Tendsto (fun k ↦ quartic2d (w (χ k))) atTop (𝓝 (quartic2d w₀)) ∧
      Tendsto (fun k ↦ sextic2d (w (χ k))) atTop (𝓝 (sextic2d w₀)) :=
  (exists_lions_shift_2d hη₄ hM hw_bdd hw_4low).elim fun R hR ↦
  hR.elim fun δ hδ_ex ↦ hδ_ex.elim fun z₀ hz₀_all ↦ by
    have hδ := hz₀_all.2.1
    have hz₀ := hz₀_all.2.2
    let v : ℕ → H₀¹(⊤Ω[2]) := fun k ↦ W1p0.translateUniv (-z₀ k) (w k)
    have hv_sph : ∀ k, v k ∈ massSphere ⊤Ω[2] 1 := fun k ↦
      (translateUniv_mem_massSphere_iff (-z₀ k)).mpr (hw_sph k)
    have hv_bdd : ∀ k, ‖v k‖ ≤ M := fun k ↦
      (LinearIsometryEquiv.norm_map (W1p0.translateUniv (-z₀ k)) _).le.trans (hw_bdd k)
    have hv_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[2]) R, W1p.value (v k : H¹(⊤Ω[2])) x ^ 2 := fun k ↦
      (hz₀ k).trans_eq (integral_ball_translateUniv_neg R (z₀ k) _)
    have hv_def : Tendsto (fun k ↦ weinsteinDeficit2d (v k)) atTop (𝓝 0) :=
      hw_def.congr fun k ↦ (weinsteinDeficit2d_translateUniv (-z₀ k) (w k)).symm
    refine (exists_weak_tendsto_subseq (N := 2) (Omega := ⊤Ω[2]) (u := v) ⟨M, hv_bdd⟩).elim
      fun w₀ hw₀_ex ↦ hw₀_ex.elim fun φ₁ hφ₁_all ↦ ?_
    have hφ₁ := hφ₁_all.1
    have hweak₁ := hφ₁_all.2
    refine (exists_subseq_ae_tendsto_of_weak (N := 2) (f := fun k ↦ v (φ₁ k)) (f₀ := w₀)
      hweak₁).elim fun φ₂ hφ₂_all ↦ ?_
    have hφ₂ := hφ₂_all.1
    have hae := hφ₂_all.2
    let χ : ℕ → ℕ := φ₁ ∘ φ₂
    have hχ : StrictMono χ := hφ₁.comp hφ₂
    have hlim := weinstein_limit_of_weak_ae hδ
      (fun k ↦ hv_sph (χ k)) (fun k ↦ hv_bdd (χ k)) (fun k ↦ hv_ball (χ k))
      (hv_def.comp hχ.tendsto_atTop) (hweak₁.comp hφ₂.tendsto_atTop) hae
    have hstrong :=
      strong_tendsto_of_weinstein_rem_zero (fun k ↦ hv_bdd (χ k)) hlim.2.2.1 hlim.2.2.2
    have h46 := tendsto_quartic_sextic_of_strong_ae_2d (fun k ↦ hv_bdd (χ k)) hstrong hae
    exact ⟨χ, fun k ↦ z₀ (χ k), w₀, hχ, hlim.1, hlim.2.1, hstrong, hae,
      h46.1.congr fun k ↦ integral_pow_translateUniv (-z₀ (χ k)) 4 _,
      h46.2.congr fun k ↦ integral_pow_translateUniv (-z₀ (χ k)) 6 _⟩

private lemma tendsto_energy_of_moments_alg {i4 i6 : ℝ} (hi4 : 0 < i4) (hi6 : 0 < i6)
    {j4 j6 e : ℕ → ℝ} (hj4 : Tendsto j4 atTop (𝓝 i4)) (hj6 : Tendsto j6 atTop (𝓝 i6))
    (hlow : ∀ k, -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * j4 k - i6⁻¹ * j6 k) ≤ e k)
    (hup : ∀ k, e k ≤ -(3 * i4 ^ 2) / (8 * i6)) :
    Tendsto e atTop (𝓝 (-(3 * i4 ^ 2) / (8 * i6))) := by
  have hmom := (hj4.const_mul (2 * i4⁻¹)).sub (hj6.const_mul i6⁻¹)
  have hlow_lim : Tendsto (fun k ↦ -(3 * i4 ^ 2 / (8 * i6)) * (2 * i4⁻¹ * j4 k - i6⁻¹ * j6 k))
      atTop (𝓝 (-(3 * i4 ^ 2) / (8 * i6))) :=
    (energy_limit_const_alg hi4 hi6) ▸ hmom.const_mul (-(3 * i4 ^ 2 / (8 * i6)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hlow hup

private lemma subseq_weinstein_limit_cubic_2d {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (χ : ℕ → ℕ) (z : ℕ → ℝ^[2]) (w₀ : H₀¹(⊤Ω[2])),
      StrictMono χ ∧ w₀ ∈ massSphere ⊤Ω[2] 1 ∧ IsWeinsteinOptimizer w₀ ∧
      Tendsto (fun k ↦ W1p0.translateUniv (-z k)
        (cubic2dRescale Q₀ hQ₀_mem (ha (ψ (χ k))) (hb (ψ (χ k))) (u (ψ (χ k))))) atTop (𝓝 w₀) ∧
      (∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (W1p0.translateUniv (-z k)
        (cubic2dRescale Q₀ hQ₀_mem (ha (ψ (χ k))) (hb (ψ (χ k))) (u (ψ (χ k)))) : H¹(⊤Ω[2])) x)
        atTop (𝓝 (W1p.value (w₀ : H¹(⊤Ω[2])) x))) ∧
      1 ≤ 2 * (quartic2d Q₀)⁻¹ * quartic2d w₀ - (sextic2d Q₀)⁻¹ * sextic2d w₀ ∧
      Tendsto (fun k ↦ (b (ψ (χ k)) / (a (ψ (χ k)) - aStar) ^ 2) *
          nlsInfEnergy 2 (a (ψ (χ k))) (b (ψ (χ k)))) atTop
        (𝓝 (-(3 * quartic2d Q₀ ^ 2) / (8 * sextic2d Q₀))) :=
  (rescaled_seq_bounds hQ₀_mem hQ₀_opt ha hb ha_lim hu).elim fun M hM_all ↦
  (lions_weinstein_compact_2d (half_pos (integral_pow_four_pos_of_mem_massSphere hQ₀_mem)) hM_all.1
    (w := fun k ↦ cubic2dRescale Q₀ hQ₀_mem (ha (ψ k)) (hb (ψ k)) (u (ψ k)))
    (fun k ↦ cubic2dRescale_mem_massSphere hQ₀_mem (ha (ψ k)) (hb (ψ k)) (hu (ψ k)).mem_massSphere)
    (fun k ↦ hM_all.2.1 (ψ k)) (fun k ↦ hM_all.2.2.1 (ψ k))
    (hM_all.2.2.2.comp hψ.tendsto_atTop)).elim fun χ hχ_ex ↦
  hχ_ex.elim fun z hz_ex ↦ hz_ex.elim fun w₀ hw₀_all ↦ by
    have hi4 : 0 < quartic2d Q₀ := integral_pow_four_pos_of_mem_massSphere hQ₀_mem
    have hi6 : 0 < sextic2d Q₀ := integral_pow_six_pos_of_mem_massSphere hQ₀_mem
    have hχ := hw₀_all.1
    have hw₀_sph := hw₀_all.2.1
    have hw₀_opt := hw₀_all.2.2.1
    have hstrong := hw₀_all.2.2.2.1
    have hae := hw₀_all.2.2.2.2.1
    have h4_unsh := hw₀_all.2.2.2.2.2.1
    have h6_unsh := hw₀_all.2.2.2.2.2.2
    have hlow : ∀ k, -(3 * quartic2d Q₀ ^ 2 / (8 * sextic2d Q₀)) *
        (2 * (quartic2d Q₀)⁻¹ *
            quartic2d (cubic2dRescale Q₀ hQ₀_mem (ha (ψ (χ k))) (hb (ψ (χ k))) (u (ψ (χ k)))) -
          (sextic2d Q₀)⁻¹ *
            sextic2d (cubic2dRescale Q₀ hQ₀_mem (ha (ψ (χ k))) (hb (ψ (χ k))) (u (ψ (χ k))))) ≤
        (b (ψ (χ k)) / (a (ψ (χ k)) - aStar) ^ 2) * nlsInfEnergy 2 (a (ψ (χ k))) (b (ψ (χ k))) :=
      fun k ↦ rescaled_energy_lower hQ₀_mem (ha (ψ (χ k))) (hb (ψ (χ k))) (hu (ψ (χ k)))
    have hup : ∀ k, (b (ψ (χ k)) / (a (ψ (χ k)) - aStar) ^ 2) *
          nlsInfEnergy 2 (a (ψ (χ k))) (b (ψ (χ k))) ≤
        -(3 * quartic2d Q₀ ^ 2) / (8 * sextic2d Q₀) :=
      fun k ↦ rescaled_energy_upper hQ₀_mem hQ₀_opt (ha (ψ (χ k))) (hb (ψ (χ k)))
    have hmom_w₀ : 1 ≤ 2 * (quartic2d Q₀)⁻¹ * quartic2d w₀ - (sextic2d Q₀)⁻¹ * sextic2d w₀ :=
      ge_of_tendsto
        ((h4_unsh.const_mul (2 * (quartic2d Q₀)⁻¹)).sub (h6_unsh.const_mul (sextic2d Q₀)⁻¹))
        (Eventually.of_forall fun k ↦ normalized_moment_ineq_of_bounds hi4 hi6 (hlow k) (hup k))
    refine (weinsteinOptimizer_unitMass_relative hQ₀_mem hQ₀_opt hw₀_sph hw₀_opt).elim
      fun β hβ_ex ↦ hβ_ex.2.elim fun y₀ hw₀_rel ↦ ?_
    have hsc := scale_eq_one_of_moment_ineq hβ_ex.1 hQ₀_mem hw₀_rel hmom_w₀
    have hE_lim := tendsto_energy_of_moments_alg hi4 hi6 (hsc.2.1 ▸ h4_unsh) (hsc.2.2 ▸ h6_unsh)
      hlow hup
    exact ⟨χ, z, w₀, hχ, hw₀_sph, hw₀_opt, hstrong, hae, hmom_w₀, hE_lim⟩

private lemma translateUniv_neg_cancel {d : ℕ} (y₀ : ℝ^[d]) (u : H₀¹(⊤Ω[d])) :
    W1p0.translateUniv (-y₀) (W1p0.translateUniv y₀ u) = u :=
  (W1p0.translateUniv_translateUniv (-y₀) y₀ u).trans
    ((congrArg (fun z ↦ W1p0.translateUniv z u) (neg_add_cancel y₀)).trans
      (by rw [W1p0.translateUniv_zero]; rfl))

private lemma translate_sign_back_2d {Q₀ w₀ : H₀¹(⊤Ω[2])} {v : ℕ → H₀¹(⊤Ω[2])}
    {y₀ : ℝ^[2]} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hv : Tendsto v atTop (𝓝 w₀))
    (hw₀ : w₀ = σ • W1p0.translateUniv y₀ Q₀) :
    Tendsto (fun k ↦ σ • W1p0.translateUniv (-y₀) (v k)) atTop (𝓝 Q₀) := by
  have hsm : Tendsto (fun k ↦ σ • W1p0.translateUniv (-y₀) (v k)) atTop
      (𝓝 (σ • W1p0.translateUniv (-y₀) w₀)) :=
    (continuous_const_smul σ).continuousAt.tendsto.comp
      ((W1p0.translateUniv (-y₀)).continuous.continuousAt.tendsto.comp hv)
  have h1 : W1p0.translateUniv (-y₀) w₀ = σ • Q₀ :=
    (congrArg (W1p0.translateUniv (-y₀)) hw₀).trans
      ((map_smul _ σ _).trans (congrArg (σ • ·) (translateUniv_neg_cancel y₀ Q₀)))
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlim : σ • W1p0.translateUniv (-y₀) w₀ = Q₀ :=
    (congrArg (σ • ·) h1).trans ((smul_smul σ σ Q₀).trans (by rw [hσ2, one_smul]))
  exact hlim ▸ hsm

end SubsequentialCompactness

section WholeSequenceLimits

private lemma extract_strictMono_of_frequently {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, P (ψ k) := by
  choose next hnext_ge hnext_P using h
  let ψ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hmono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
  have hP : ∀ k, P (ψ k) := fun k ↦ by
    cases k with
    | zero => exact hnext_P 0
    | succ k => exact hnext_P (ψ k + 1)
  exact ⟨ψ, hmono, hP⟩

private lemma exists_seq_tendsto_of_subseq_orbit_2d {ι : Type*} [Nonempty ι]
    (F : ι → H₀¹(⊤Ω[2]) → H₀¹(⊤Ω[2])) (w : ℕ → H₀¹(⊤Ω[2])) (Q₀ : H₀¹(⊤Ω[2]))
    (hsub : ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∃ (χ : ℕ → ℕ) (i : ℕ → ι),
      StrictMono χ ∧ Tendsto (fun k ↦ F (i k) (w (ψ (χ k)))) atTop (𝓝 Q₀)) :
    ∃ i : ℕ → ι, Tendsto (fun n ↦ F (i n) (w n)) atTop (𝓝 Q₀) := by
  let S : ℕ → Set ℝ := fun n ↦ {r : ℝ | ∃ j : ι, r = ‖F j (w n) - Q₀‖}
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦
    let ⟨j₀⟩ := ‹Nonempty ι›
    ⟨‖F j₀ (w n) - Q₀‖, j₀, rfl⟩
  have hS_bdd : ∀ n, BddBelow (S n) := fun n ↦
    ⟨0, by rintro r ⟨j, rfl⟩; exact norm_nonneg _⟩
  let d : ℕ → ℝ := fun n ↦ sInf (S n)
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦
    le_csInf (hS_ne n) (by rintro r ⟨j, rfl⟩; exact norm_nonneg _)
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hfreq : ∀ N, ∃ n ≥ N, ε ≤ d n := fun N ↦ by
      obtain ⟨n, hnN, hge⟩ := hnot N
      refine ⟨n, hnN, ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n)] at hge
    obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extract_strictMono_of_frequently hfreq
    obtain ⟨χ, i, _, hconv⟩ := hsub hψ_mono
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hconv
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hnorm).2 ε hε)
    have hle : d (ψ (χ K)) ≤ ‖F (i K) (w (ψ (χ K))) - Q₀‖ :=
      csInf_le (hS_bdd (ψ (χ K))) ⟨i K, rfl⟩
    linarith [hK K le_rfl, hψ_ge (χ K)]
  have hex_i : ∀ n, ∃ j : ι, ‖F j (w n) - Q₀‖ < d n + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : d n < d n + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right (d n) (by positivity)
    obtain ⟨r, ⟨j, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hS_ne n) hlt
    exact ⟨j, hr⟩
  choose i hi using hex_i
  refine ⟨i, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htop : Tendsto (fun n ↦ d n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using hd_lim.add hinv
  exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hi n).le) htop

/-- **2D critical cubic ground-state energy limit ($a_n \searrow a_*$)**: for any unit-mass
Weinstein optimizer $Q_0$, any $a_n > a_*$ with $a_n \to a_*$, and any $b_n > 0$,
$\frac{b_n}{(a_n - a_*)^2} E_{a_n, b_n}^{\mathrm{NLS}} \to
-\frac{3 \|Q_0\|_{L^4}^8}{8 \|Q_0\|_{L^6}^6}$. -/
theorem tendsto_nlsInfEnergy_cubic_2d {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar)) :
    Tendsto (fun n ↦ (b n / (a n - aStar) ^ 2) * nlsInfEnergy 2 (a n) (b n)) atTop
      (𝓝 (-(3 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 4) ^ 2) /
        (8 * (∫ x : ℝ^[2], W1p.value (Q₀ : H¹(⊤Ω[2])) x ^ 6)))) := by
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice fun n ↦ exists_nlsMinimizer_2d (ha n) (hb n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extract_strictMono_of_frequently hnot
  obtain ⟨χ, _, _, _, _, _, _, _, _, hE_lim⟩ :=
    subseq_weinstein_limit_cubic_2d hQ₀_mem hQ₀_opt ha hb ha_lim hu hψ_mono
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hE_lim ε hε
  exact not_lt.mpr (hψ_ge (χ K)) (hK K le_rfl)

private lemma fiberDilateUniv_eq_self_of_eq_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (h1 : β = 1)
    (u : H₀¹(⊤Ω[d])) : W1p0.fiberDilateUniv β hβ u = u := by
  subst h1; exact fiberDilateUniv_one u

private lemma sign_translate_of_weinstein_limit_2d {Q₀ w₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    (hw₀_sph : w₀ ∈ massSphere ⊤Ω[2] 1) (hw₀_opt : IsWeinsteinOptimizer w₀)
    (hmom_w₀ : 1 ≤ 2 * (quartic2d Q₀)⁻¹ * quartic2d w₀ - (sextic2d Q₀)⁻¹ * sextic2d w₀)
    {v : ℕ → H₀¹(⊤Ω[2])} {z : ℕ → ℝ^[2]}
    (hstrong : Tendsto (fun k ↦ W1p0.translateUniv (-z k) (v k)) atTop (𝓝 w₀)) :
    ∃ i : ℕ → {s : ℝ // s = 1 ∨ s = -1} × ℝ^[2],
      Tendsto (fun k ↦ (i k).1.1 • W1p0.translateUniv (i k).2 (v k)) atTop (𝓝 Q₀) :=
  (weinsteinOptimizer_unitMass_relative hQ₀_mem hQ₀_opt hw₀_sph hw₀_opt).elim fun β hβ_ex ↦
  hβ_ex.2.elim fun y₀ hw₀_rel ↦ by
    have hβ1 := (scale_eq_one_of_moment_ineq hβ_ex.1 hQ₀_mem hw₀_rel hmom_w₀).1
    have htr : W1p0.translateUniv y₀ (W1p0.fiberDilateUniv β hβ_ex.1 Q₀) =
        W1p0.translateUniv y₀ Q₀ :=
      congrArg (W1p0.translateUniv y₀) (fiberDilateUniv_eq_self_of_eq_one hβ_ex.1 hβ1 Q₀)
    refine (show ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ w₀ = s • W1p0.translateUniv y₀ Q₀ from
      hw₀_rel.elim
        (fun hpos ↦ ⟨1, Or.inl rfl, (hpos.trans htr).trans (one_smul ℝ _).symm⟩)
        (fun hneg ↦ ⟨-1, Or.inr rfl,
          (hneg.trans (congrArg (- ·) htr)).trans (neg_one_smul ℝ _).symm⟩)).elim
      fun s hs_all ↦ ?_
    exact ⟨fun k ↦ ⟨⟨s, hs_all.1⟩, -y₀ + -z k⟩,
      (translate_sign_back_2d hs_all.1 hstrong hs_all.2).congr fun k ↦
        congrArg (s • ·) (W1p0.translateUniv_translateUniv (-y₀) (-z k) (v k))⟩

private lemma subseq_sign_translate_cubic_2d {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (χ : ℕ → ℕ) (i : ℕ → {s : ℝ // s = 1 ∨ s = -1} × ℝ^[2]),
      StrictMono χ ∧ Tendsto (fun k ↦ (i k).1.1 • W1p0.translateUniv (i k).2
        (cubic2dRescale Q₀ hQ₀_mem (ha (ψ (χ k))) (hb (ψ (χ k))) (u (ψ (χ k))))) atTop (𝓝 Q₀) :=
  (subseq_weinstein_limit_cubic_2d hQ₀_mem hQ₀_opt ha hb ha_lim hu hψ).elim fun χ hχ_ex ↦
  hχ_ex.elim fun _z hz_ex ↦ hz_ex.elim fun _w₀ hw₀_all ↦
  (sign_translate_of_weinstein_limit_2d hQ₀_mem hQ₀_opt hw₀_all.2.1 hw₀_all.2.2.1
    hw₀_all.2.2.2.2.2.1 hw₀_all.2.2.2.1).elim fun i hi ↦ ⟨χ, i, hw₀_all.1, hi⟩

/-- **Whole-sequence 2D critical cubic minimizer convergence up to sign and translation**: for any
unit-mass Weinstein optimizer $Q_0$, sequences $a_n > a_*$ ($a_n \to a_*$) and $b_n > 0$, and
arbitrary real-valued minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$, there exist signs
$\sigma_n \in \{1, -1\}$ and spatial translations $y_n \in \mathbb{R}^2$ such that the rescaled
minimizers $\sigma_n T_{y_n} (u_n)_{\sqrt{\ell_n}}$ converge strongly in $H^1(\mathbb{R}^2)$ to
$Q_0$. -/
theorem exists_sign_translate_tendsto_cubic_2d {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n)) :
    ∃ (σ : ℕ → ℝ) (y : ℕ → ℝ^[2]), (∀ n, σ n = 1 ∨ σ n = -1) ∧
      Tendsto (fun n ↦ σ n • W1p0.translateUniv (y n)
        (W1p0.fiberDilateUniv (√(cubic2dScale Q₀ (a n) (b n)))
          (Real.sqrt_pos.mpr (cubic2dScale_pos hQ₀_mem (ha n) (hb n))) (u n)))
        atTop (𝓝 Q₀) :=
  let : Nonempty ({s : ℝ // s = 1 ∨ s = -1} × ℝ^[2]) := ⟨⟨⟨1, Or.inl rfl⟩, 0⟩⟩
  (exists_seq_tendsto_of_subseq_orbit_2d
    (fun (p : {s : ℝ // s = 1 ∨ s = -1} × ℝ^[2]) (v : H₀¹(⊤Ω[2])) ↦
      p.1.1 • W1p0.translateUniv p.2 v)
    (fun n ↦ cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)) Q₀
    (fun hψ ↦ subseq_sign_translate_cubic_2d hQ₀_mem hQ₀_opt ha hb ha_lim hu hψ)).elim
    fun i hi ↦ ⟨fun n ↦ (i n).1.1, fun n ↦ (i n).2, fun n ↦ (i n).1.2,
      hi.congr fun n ↦ congrArg (fun x ↦ (i n).1.1 • W1p0.translateUniv (i n).2 x)
        (cubic2dRescale_def Q₀ hQ₀_mem (ha n) (hb n) (u n))⟩

private lemma translate_of_weinstein_limit_nonneg_2d {Q₀ w₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    (hQ₀_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (Q₀ : H¹(⊤Ω[2])) x)
    (hw₀_sph : w₀ ∈ massSphere ⊤Ω[2] 1) (hw₀_opt : IsWeinsteinOptimizer w₀)
    (hmom_w₀ : 1 ≤ 2 * (quartic2d Q₀)⁻¹ * quartic2d w₀ - (sextic2d Q₀)⁻¹ * sextic2d w₀)
    {v : ℕ → H₀¹(⊤Ω[2])} {z : ℕ → ℝ^[2]}
    (hv_nn : ∀ k, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (v k : H¹(⊤Ω[2])) x)
    (hstrong : Tendsto (fun k ↦ W1p0.translateUniv (-z k) (v k)) atTop (𝓝 w₀))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ W1p.value (W1p0.translateUniv (-z k) (v k) : H¹(⊤Ω[2])) x)
      atTop (𝓝 (W1p.value (w₀ : H¹(⊤Ω[2])) x))) :
    ∃ y : ℕ → ℝ^[2], Tendsto (fun k ↦ W1p0.translateUniv (y k) (v k)) atTop (𝓝 Q₀) := by
  have hw₀_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (w₀ : H¹(⊤Ω[2])) x := by
    have hall : ∀ᵐ x : ℝ^[2], ∀ k,
        0 ≤ W1p.value (W1p0.translateUniv (-z k) (v k) : H¹(⊤Ω[2])) x :=
      ae_all_iff.mpr fun k ↦ value_translateUniv_ae_nonneg (-z k) (hv_nn k)
    filter_upwards [hae, hall] with x hx_lim hx_nn
    exact ge_of_tendsto' hx_lim hx_nn
  refine (weinsteinOptimizer_unitMass_nonneg_relative hQ₀_mem hQ₀_nn hQ₀_opt
    hw₀_sph hw₀_nn hw₀_opt).elim fun β hβ_ex ↦ hβ_ex.2.elim fun y₀ hw₀_eq ↦ ?_
  have hβ1 := (scale_eq_one_of_moment_ineq hβ_ex.1 hQ₀_mem (Or.inl hw₀_eq) hmom_w₀).1
  have htr : W1p0.translateUniv y₀ (W1p0.fiberDilateUniv β hβ_ex.1 Q₀) =
      W1p0.translateUniv y₀ Q₀ :=
    congrArg (W1p0.translateUniv y₀) (fiberDilateUniv_eq_self_of_eq_one hβ_ex.1 hβ1 Q₀)
  have hw₀_1 : w₀ = (1 : ℝ) • W1p0.translateUniv y₀ Q₀ :=
    (hw₀_eq.trans htr).trans (one_smul ℝ _).symm
  exact ⟨fun k ↦ -y₀ + -z k,
    (translate_sign_back_2d (Or.inl rfl) hstrong hw₀_1).congr fun k ↦
      (one_smul ℝ _).trans (W1p0.translateUniv_translateUniv (-y₀) (-z k) (v k))⟩

private lemma subseq_translate_cubic_2d_of_ae_nonneg {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    (hQ₀_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (Q₀ : H¹(⊤Ω[2])) x)
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n))
    (hu_nn : ∀ n, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u n : H¹(⊤Ω[2])) x)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (χ : ℕ → ℕ) (y : ℕ → ℝ^[2]),
      StrictMono χ ∧ Tendsto (fun k ↦ W1p0.translateUniv (y k)
        (cubic2dRescale Q₀ hQ₀_mem (ha (ψ (χ k))) (hb (ψ (χ k))) (u (ψ (χ k))))) atTop (𝓝 Q₀) :=
  (subseq_weinstein_limit_cubic_2d hQ₀_mem hQ₀_opt ha hb ha_lim hu hψ).elim fun χ hχ_ex ↦
  hχ_ex.elim fun _z hz_ex ↦ hz_ex.elim fun _w₀ hw₀_all ↦
  (translate_of_weinstein_limit_nonneg_2d hQ₀_mem hQ₀_opt hQ₀_nn hw₀_all.2.1 hw₀_all.2.2.1
    hw₀_all.2.2.2.2.2.1 (fun k ↦ value_fiberDilateUniv_ae_nonneg _ (hu_nn (ψ (χ k))))
    hw₀_all.2.2.2.1 hw₀_all.2.2.2.2.1).elim fun y hy ↦ ⟨χ, y, hw₀_all.1, hy⟩

/-- **Whole-sequence 2D critical cubic minimizer convergence for a.e. nonnegative minimizers**:
for any a.e. nonnegative unit-mass Weinstein optimizer $Q_0$, sequences $a_n > a_*$
($a_n \to a_*$) and $b_n > 0$, and a.e. nonnegative minimizers $u_n$ of
$E_{a_n, b_n}^{\mathrm{NLS}}$, there exist spatial translations $y_n \in \mathbb{R}^2$ such that
the rescaled minimizers $T_{y_n} (u_n)_{\sqrt{\ell_n}}$ converge strongly in $H^1(\mathbb{R}^2)$
to $Q_0$. -/
theorem exists_translate_tendsto_cubic_2d_of_ae_nonneg {Q₀ : H₀¹(⊤Ω[2])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[2] 1) (hQ₀_opt : IsWeinsteinOptimizer Q₀)
    (hQ₀_nn : ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (Q₀ : H¹(⊤Ω[2])) x)
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n)
    (ha_lim : Tendsto a atTop (𝓝 aStar))
    {u : ℕ → H₀¹(⊤Ω[2])} (hu : ∀ n, IsNLSMinimizer 2 (a n) (b n) (u n))
    (hu_nn : ∀ n, ∀ᵐ x : ℝ^[2], 0 ≤ W1p.value (u n : H¹(⊤Ω[2])) x) :
    ∃ y : ℕ → ℝ^[2],
      Tendsto (fun n ↦ W1p0.translateUniv (y n)
        (W1p0.fiberDilateUniv (√(cubic2dScale Q₀ (a n) (b n)))
          (Real.sqrt_pos.mpr (cubic2dScale_pos hQ₀_mem (ha n) (hb n))) (u n)))
        atTop (𝓝 Q₀) :=
  exists_seq_tendsto_of_subseq_orbit_2d
    (fun (y : ℝ^[2]) (v : H₀¹(⊤Ω[2])) ↦ W1p0.translateUniv y v)
    (fun n ↦ cubic2dRescale Q₀ hQ₀_mem (ha n) (hb n) (u n)) Q₀
    (fun hψ ↦ subseq_translate_cubic_2d_of_ae_nonneg hQ₀_mem hQ₀_opt hQ₀_nn ha hb ha_lim hu
      hu_nn hψ)

private lemma norm_sub_sq_ge_one_of_nonpos_nonneg {d : ℕ} {v Q₀ : H₀¹(⊤Ω[d])}
    (hQ₀_mem : Q₀ ∈ massSphere ⊤Ω[d] 1)
    (hQ₀_nn : ∀ᵐ x : ℝ^[d], 0 ≤ W1p.value (Q₀ : H¹(⊤Ω[d])) x)
    (hv_np : ∀ᵐ x : ℝ^[d], W1p.value (v : H¹(⊤Ω[d])) x ≤ 0) :
    1 ≤ ‖v - Q₀‖ ^ 2 := by
  have hsub_ae : (W1p.value ((v - Q₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (v : H¹(⊤Ω[d])) x - W1p.value (Q₀ : H¹(⊤Ω[d])) x := by
    have h1 := W1p.value_sub_ae (v : H¹(⊤Ω[d])) (Q₀ : H¹(⊤Ω[d]))
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    exact h1.mono fun x hx ↦ hx.trans (Pi.sub_apply _ _ x)
  have hpw : (fun x : ℝ^[d] ↦ W1p.value (Q₀ : H¹(⊤Ω[d])) x ^ 2) ≤ᵐ[volume]
      fun x : ℝ^[d] ↦ W1p.value ((v - Q₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d])) x ^ 2 := by
    filter_upwards [hv_np, hQ₀_nn, hsub_ae] with x hvn hQ₀ hsub
    rw [hsub]
    nlinarith [sq_nonneg (W1p.value (v : H¹(⊤Ω[d])) x)]
  have hint_le := integral_mono_ae (integrable_pow_two_value Q₀)
    (integrable_pow_two_value (v - Q₀)) hpw
  have h1 := integral_pow_two_value_eq Q₀
  have h2 := integral_pow_two_value_eq (v - Q₀)
  have h3 := mem_massSphere_iff.mp hQ₀_mem
  have h4 := W1p0.norm_sq_eq (v - Q₀)
  nlinarith [sq_nonneg ‖W1p.gradient ((v - Q₀ : H₀¹(⊤Ω[d])) : H¹(⊤Ω[d]))‖]

/-- **Witness that sign normalization is necessary in the 2D critical cubic limit**: for any
$a_n > a_*$ and $b_n > 0$, there exists a sequence of minimizers $u_n$ of
$E_{a_n, b_n}^{\mathrm{NLS}}$ such that no sequence of spatial translations $y_n \in \mathbb{R}^2$
makes $T_{y_n} (u_n)_{\sqrt{\ell_n}}$ converge in $H^1(\mathbb{R}^2)$ to the positive Weinstein
ground state $Q_0$. -/
theorem exists_neg_minimizer_seq_not_tendsto_cubic_2d
    {a b : ℕ → ℝ} (ha : ∀ n, aStar < a n) (hb : ∀ n, 0 < b n) :
    ∃ u : ℕ → H₀¹(⊤Ω[2]), (∀ n, IsNLSMinimizer 2 (a n) (b n) (u n)) ∧
      ∀ y : ℕ → ℝ^[2],
        ¬ Tendsto (fun n ↦ W1p0.translateUniv (y n)
            (W1p0.fiberDilateUniv
              (√(cubic2dScale weinsteinNormalizedGroundState (a n) (b n)))
              (Real.sqrt_pos.mpr
                (cubic2dScale_pos weinsteinNormalizedGroundState_mem_massSphere
                  (ha n) (hb n)))
              (u n)))
          atTop (𝓝 weinsteinNormalizedGroundState) := by
  have hneg_ex : ∀ n, ∃ u : H₀¹(⊤Ω[2]), IsNLSMinimizer 2 (a n) (b n) u ∧
      ∀ᵐ x : ℝ^[2], W1p.value (u : H¹(⊤Ω[2])) x ≤ 0 := fun n ↦ by
    obtain ⟨u, g, hmin, _, hae, hlt, _⟩ :=
      exists_neg_c2_nlsMinimizer (d := 2) (by decide) le_rfl (Or.inr ⟨rfl, ha n, hb n⟩)
    exact ⟨u, hmin, hae.mono fun x hx ↦ hx.le.trans (hlt x).le⟩
  choose u hu_min hu_np using hneg_ex
  refine ⟨u, hu_min, fun y hconv ↦ ?_⟩
  have hv_dist : ∀ n, 1 ≤ ‖W1p0.translateUniv (y n)
      (W1p0.fiberDilateUniv (√(cubic2dScale weinsteinNormalizedGroundState (a n) (b n)))
        (Real.sqrt_pos.mpr
          (cubic2dScale_pos weinsteinNormalizedGroundState_mem_massSphere (ha n) (hb n)))
        (u n)) - weinsteinNormalizedGroundState‖ ^ 2 := fun n ↦
    norm_sub_sq_ge_one_of_nonpos_nonneg weinsteinNormalizedGroundState_mem_massSphere
      weinsteinNormalizedGroundState_ae_nonneg
      (value_translateUniv_ae_nonpos (y n) (value_fiberDilateUniv_ae_nonpos _ (hu_np n)))
  have hnorm_sq_0 : Tendsto (fun n ↦ ‖W1p0.translateUniv (y n)
      (W1p0.fiberDilateUniv (√(cubic2dScale weinsteinNormalizedGroundState (a n) (b n)))
        (Real.sqrt_pos.mpr
          (cubic2dScale_pos weinsteinNormalizedGroundState_mem_massSphere (ha n) (hb n)))
        (u n)) - weinsteinNormalizedGroundState‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hconv).pow 2
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hnorm_sq_0 hv_dist
  linarith

end WholeSequenceLimits

end Papers.arxiv_2608_29876
