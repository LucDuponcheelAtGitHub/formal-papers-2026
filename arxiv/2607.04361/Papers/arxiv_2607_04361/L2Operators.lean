module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.Constants
public import Papers.arxiv_2607_04361.KernelSliceBound
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Spatial $L^2(0, 1)$ Volterra Operator Estimates and Truncated Inverse Transformation

This module establishes the static spatial $L^2(0, 1)$ bounds, partially symmetrized Lipschitz
estimates, and local Banach-contraction invertibility of the truncated Volterra backstepping
transformation $\mathcal{T}_N = I - K_N$:
* Permutation-symmetric $L^2(0, 1)$ bounds on homogeneous Volterra terms, the truncation tail
  $\widetilde K_N$, the truncated controller trace $K_N[u](1)$, and the plant operator $F[u]$.
* Partially symmetrized $L^2(0, 1)$ Lipschitz bounds on $K$, $K_N$, $\mathcal{T}$, and
  $\mathcal{T}_N$, where binomial Cauchy--Schwarz renormalizes $C_K \mapsto \sqrt{2}\,C_K$.
* Partially symmetrized $L^2(0, 1) \to L^\infty(0, 1)$ Lipschitzness of the plant nonlinearity $F$,
  where $L^1$ partial symmetrization renormalizes $\rho_f \mapsto \rho_f / 2$.
* Uniform-in-$N$ invertibility and Lipschitzness of $\mathcal{T}_N^{-1}$ on closed $L^2(0, 1)$
  balls under standard Lean axioms.

## Main declarations

* `Papers.arxiv-2607.04361.abs_volterraTerm_le_l2Norm`,
  `Papers.arxiv-2607.04361.abs_tailVolterraK_le_l2Norm`,
  `Papers.arxiv-2607.04361.l2Norm_tailVolterraK_le_l2Norm`: uniform pointwise and $L^2(0, 1)$
  estimates for the Volterra truncation tail $\widetilde K_N$.
* `Papers.arxiv-2607.04361.abs_truncVolterraK_unit_le_of_l2Norm`,
  `Papers.arxiv-2607.04361.linfNorm_plantF_le_of_l2Norm`: symmetric $L^2$-input bounds for
  $K_N[u](1)$ and $\|F[u]\|_{L^\infty(0, 1)}$.
* `Papers.arxiv-2607.04361.l2Norm_volterraK_sub_le`,
  `Papers.arxiv-2607.04361.l2Norm_truncVolterraK_sub_le`,
  `Papers.arxiv-2607.04361.linfNorm_plantF_sub_le_l2Norm`: partially symmetrized $L^2$ Lipschitz
  estimates for $K$, $K_N$, and $F$.
* `Papers.arxiv-2607.04361.exists_unique_truncBacksteppingT_inv`,
  `Papers.arxiv-2607.04361.truncBacksteppingTInv`,
  `Papers.arxiv-2607.04361.l2Norm_truncBacksteppingTInv_sub_le`: local $L^2(0, 1)$ inverse
  $\mathcal{T}_N^{-1}$ and its uniform Lipschitz bound.

## Source correspondence

Formalizes static $L^2(0, 1)$ estimates of `arXiv:2607.04361v1`:
* Section 10 (`sec:L2`), Lemma 9 (`lem:tailL2`, `eq:tailL2`, `eq:tailL2_two`,
  `eq:tailL2_pointwise`): `abs_volterraTerm_le_l2Norm`,
  `summable_volterraTerm_controllerKernel_of_l2Norm_lt`, `memL201_tailVolterraK`,
  `abs_tailVolterraK_le_l2Norm`, `abs_tailVolterraK_unit_le_l2Norm`,
  `l2Norm_tailVolterraK_le_l2Norm`.
* Section 10 (`sec:L2`), `eq:BKN_MF_L2`: `abs_truncVolterraK_unit_le_of_l2Norm`,
  `memLinf01_plantF_of_l2Norm_lt`, `abs_plantF_le_of_l2Norm`, `linfNorm_plantF_le_of_l2Norm`.
* Section 10 (`sec:L2`) & Appendix D (`app:L2`), Lemma 10 (`lem:KLipL2`, `eq:KLipL2`,
  `eq:LipK2def`, `eq:LipKN2def`, `eq:ordern_final`): `memL201_volterraK`,
  `memL201_truncVolterraK`, `memL201_backsteppingT`, `memL201_truncBacksteppingT`,
  `abs_volterraK_sub_le_l2Norm`, `l2Norm_volterraK_sub_le`, `l2Norm_backsteppingT_sub_le`,
  `abs_truncVolterraK_sub_le_l2Norm`, `l2Norm_truncVolterraK_sub_le`.
* Appendix D (`app:L2`), Lemma 18 (`lem:FLipL2`, `eq:FLipL2`, `eq:LF2def`):
  `abs_plantF_sub_le_l2Norm`, `linfNorm_plantF_sub_le_l2Norm`.
* Appendix D (`app:L2`), Lemma 19 (`lem:TNinv`, `eq:TNinvLip`):
  `exists_unique_truncBacksteppingT_inv`, `truncBacksteppingTInv`,
  `memL201_truncBacksteppingTInv`, `l2Norm_truncBacksteppingTInv_le_r0`,
  `truncBacksteppingT_truncBacksteppingTInv`, `truncBacksteppingTInv_zero_ae`,
  `l2Norm_truncBacksteppingTInv_sub_le`, `l2Norm_truncBacksteppingTInv_le`,
  `l2Norm_le_lipTInv2_mul_of_truncBacksteppingT_ae_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Internal Series, Integral, and $L^2(0, 1)$ Helpers -/

private lemma abs_tsum_le_of_hasSum {a b : ℕ → ℝ} {S : ℝ}
    (hab : ∀ n, |a n| ≤ b n) (hb : HasSum b S) :
    Summable a ∧ |∑' n, a n| ≤ S := by
  have hnorm : Summable (fun n ↦ ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs] using hab n) hb.summable
  refine ⟨hnorm.of_norm, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum (fun n ↦ by simpa only [Real.norm_eq_abs] using hab n)
      hb.summable).trans_eq hb.tsum_eq)

private lemma abs_tsum_sub_le_of_hasSum {a₁ a₂ b : ℕ → ℝ} {S : ℝ}
    (ha₁ : Summable a₁) (ha₂ : Summable a₂)
    (hab : ∀ n, |a₁ n - a₂ n| ≤ b n) (hb : HasSum b S) :
    |(∑' n, a₁ n) - ∑' n, a₂ n| ≤ S := by
  rw [← ha₁.tsum_sub ha₂]
  exact (abs_tsum_le_of_hasSum hab hb).2

private lemma controllerKernel_simplexL2Norm_le_const
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplexL2Norm n x (controllerKernel f n x) ≤
      Real.sqrt (n.factorial : ℝ) * controllerDK D_f *
        controllerCK D_f rho_f ^ (n - 1) * Real.exp controllerUpsilonK := by
  refine (controllerKernel_simplexL2Norm_le hf hn hx).trans ?_
  have hbase_nn : 0 ≤ Real.sqrt (n.factorial : ℝ) * controllerDK D_f *
      controllerCK D_f rho_f ^ (n - 1) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hf.controllerDK_pos.le)
      (pow_nonneg hf.controllerCK_pos.le _)
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (pow_le_one₀ hx.1 hx.2)) hbase_nn)
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right controllerUpsilonK_pos.le hx.2))
    (Real.exp_nonneg _) (mul_nonneg hbase_nn zero_le_one)).trans_eq (by ring)

private lemma integrable_mul_of_bound_simplex {n : ℕ} {x M : ℝ}
    {k G : (Fin n → ℝ) → ℝ} (hk_meas : Measurable k)
    (hk_bd : ∀ ξ ∈ simplex n x, |k ξ| ≤ M)
    (hG : IntegrableOn G (simplex n x) volume) :
    Integrable (fun ξ ↦ k ξ * G ξ) (simplexMeasure n x) := by
  have hG' : Integrable G (simplexMeasure n x) := by rwa [simplexMeasure_def]
  refine Integrable.mono' (hG'.abs.const_mul M)
    (hk_meas.aestronglyMeasurable.mul hG'.aestronglyMeasurable) ?_
  have hmem : ∀ᵐ ξ ∂simplexMeasure n x, ξ ∈ simplex n x := by
    rw [simplexMeasure_def]
    exact self_mem_ae_restrict (measurableSet_simplex n x)
  filter_upwards [hmem] with ξ hξ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hk_bd ξ hξ) (abs_nonneg _)

private lemma abs_integral_mul_le_mul_simplexL1Norm {n : ℕ} {x M : ℝ}
    {k G : (Fin n → ℝ) → ℝ} (hk_meas : Measurable k)
    (hk_bd : ∀ ξ ∈ simplex n x, |k ξ| ≤ M)
    (hG : IntegrableOn G (simplex n x) volume) :
    |∫ ξ in simplex n x, k ξ * G ξ| ≤ M * simplexL1Norm n x G := by
  have hprod := integrable_mul_of_bound_simplex hk_meas hk_bd hG
  have hG' : Integrable G (simplexMeasure n x) := by rwa [simplexMeasure_def]
  have hmem : ∀ᵐ ξ ∂simplexMeasure n x, ξ ∈ simplex n x := by
    rw [simplexMeasure_def]
    exact self_mem_ae_restrict (measurableSet_simplex n x)
  refine abs_integral_le_integral_abs.trans ?_
  have hle : (∫ ξ in simplex n x, |k ξ * G ξ|) ≤ ∫ ξ in simplex n x, M * |G ξ| := by
    rw [← simplexMeasure_def]
    refine integral_mono_ae hprod.abs (hG'.abs.const_mul M) ?_
    filter_upwards [hmem] with ξ hξ
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hk_bd ξ hξ) (abs_nonneg _)
  exact hle.trans_eq (by rw [integral_const_mul, simplexL1Norm_eq_integral hG])

private lemma l2Norm_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[unitIntervalMeasure] u₂) :
    l2Norm u₁ = l2Norm u₂ := by
  rw [l2Norm_def, l2Norm_def, eLpNorm_congr_ae h]

private lemma ae_eq_of_l2Norm_sub_eq_zero {u₁ u₂ : ℝ → ℝ}
    (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂) (h0 : l2Norm (u₁ - u₂) = 0) :
    u₁ =ᵐ[unitIntervalMeasure] u₂ := by
  have hsub : MemLp (u₁ - u₂) 2 unitIntervalMeasure := (memL201_def _).mp (hu₁.sub hu₂)
  have hnorm : ‖hsub.toLp (u₁ - u₂)‖ = 0 := by rw [Lp.norm_toLp, ← l2Norm_def]; exact h0
  have hlp0 : hsub.toLp (u₁ - u₂) = 0 := norm_eq_zero.mp hnorm
  have hae : u₁ - u₂ =ᵐ[unitIntervalMeasure] (0 : ℝ → ℝ) :=
    hsub.coeFn_toLp.symm.trans (hlp0 ▸ Lp.coeFn_zero ℝ 2 unitIntervalMeasure)
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

/-! ## Section 2: $L^2(0, 1)$ Truncation-Tail Bounds -/

/-- Uniform-in-$x$ bound on the homogeneous order-$n$ controller Volterra term in terms of
$\|u\|_{L^2(0, 1)}$, cancelling $\sqrt{n!}$ between kernel-slice and symmetric tensor bounds. -/
theorem abs_volterraTerm_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n (controllerKernel f n) u x| ≤
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * l2Norm u) ^ n := by
  refine (abs_volterraTerm_le_simplexL2Norm (controllerKernel_memLp_two hf n hx)
    (memLp_tensorProd_simplex hu hx)).trans ?_
  have hm := mul_le_mul (controllerKernel_simplexL2Norm_le_const hf hn hx)
    (simplexL2Norm_tensorProd_le (n := n) hu hx) (simplexL2Norm_nonneg n x _)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hf.controllerDK_pos.le)
      (pow_nonneg hf.controllerCK_pos.le _)) (Real.exp_nonneg _))
  refine hm.trans_eq ?_
  have hfac_ne : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  have hCK_ne : controllerCK D_f rho_f ≠ 0 := hf.controllerCK_pos.ne'
  have hpow : controllerCK D_f rho_f ^ n =
      controllerCK D_f rho_f ^ (n - 1) * controllerCK D_f rho_f := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [mul_pow, hpow]
  field_simp [hfac_ne, hCK_ne]

/-- Pointwise absolute summability of the infinite controller Volterra series on $[0, 1]$ whenever
$\|u\|_{L^2(0, 1)} < 1 / C_K$. -/
theorem summable_volterraTerm_controllerKernel_of_l2Norm_lt
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ volterraTerm (n + 2) (controllerKernel f (n + 2)) u x) := by
  have hy0 : 0 ≤ controllerCK D_f rho_f * l2Norm u :=
    mul_nonneg hf.controllerCK_pos.le (l2Norm_nonneg u)
  have hy1 : controllerCK D_f rho_f * l2Norm u < 1 :=
    (lt_div_iff₀' hf.controllerCK_pos).mp hu_lt
  exact (abs_tsum_le_of_hasSum
    (fun n ↦ abs_volterraTerm_le_l2Norm hf hu (by omega) hx)
    ((hasSum_geom_from_succ hy0 hy1 1).mul_left
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f))).1

private lemma hasSum_tail_majorant (D_f : ℝ) {rho_f : ℝ}
    (hC : 0 < controllerCK D_f rho_f) {u : ℝ → ℝ}
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) (N : ℕ) :
    HasSum (fun n : ℕ ↦
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * l2Norm u) ^ (N + 1 + n))
      (epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N (l2Norm u)) := by
  have hy0 : 0 ≤ controllerCK D_f rho_f * l2Norm u := mul_nonneg hC.le (l2Norm_nonneg u)
  have hy1 : controllerCK D_f rho_f * l2Norm u < 1 := (lt_div_iff₀' hC).mp hu_lt
  rw [epsN_def]
  exact ((hasSum_geom_from_succ hy0 hy1 N).mul_left
    (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f)).congr_fun
    fun n ↦ by rw [Nat.add_comm n (N + 1)]

/-- Uniform pointwise bound on the Volterra truncation tail $\widetilde K_N[u](x)$ on $[0, 1]$ in
terms of $\varepsilon_N(\|u\|_{L^2(0, 1)})$. -/
theorem abs_tailVolterraK_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |tailVolterraK f N u x| ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N (l2Norm u) := by
  rw [tailVolterraK_def]
  exact (abs_tsum_le_of_hasSum
    (fun _ ↦ abs_volterraTerm_le_l2Norm hf hu (Nat.le_trans hN (by omega)) hx)
    (hasSum_tail_majorant D_f hf.controllerCK_pos hu_lt N)).2

/-- Membership of the Volterra truncation tail $\widetilde K_N[u]$ in $L^2(0, 1)$ whenever
$u \in L^2(0, 1)$ satisfies $\|u\|_{L^2(0, 1)} < 1 / C_K$ and $N \ge 2$. -/
theorem memL201_tailVolterraK
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) {N : ℕ} (hN : 2 ≤ N) :
    MemL201 (tailVolterraK f N u) := by
  have haesm : AEStronglyMeasurable (tailVolterraK f N u) unitIntervalMeasure :=
    aestronglyMeasurable_tailVolterraK hf N ((memL201_def u).mp hu).aestronglyMeasurable
      fun _ hx ↦ (abs_tsum_le_of_hasSum
        (fun _ ↦ abs_volterraTerm_le_l2Norm hf hu (Nat.le_trans hN (by omega)) hx)
        (hasSum_tail_majorant D_f hf.controllerCK_pos hu_lt N)).1
  exact memL201_of_memLinf01 (memLinf01_of_forall_Icc haesm fun _ hx ↦
    abs_tailVolterraK_le_l2Norm hf hu hu_lt hN hx)

/-- Boundary trace bound $|\widetilde K_N[u](1)| \le \varepsilon_N(\|u\|_{L^2(0, 1)})$ for the
Volterra truncation tail. -/
theorem abs_tailVolterraK_unit_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) {N : ℕ} (hN : 2 ≤ N) :
    |tailVolterraK f N u 1| ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N (l2Norm u) :=
  abs_tailVolterraK_le_l2Norm hf hu hu_lt hN ⟨zero_le_one, le_rfl⟩

/-- Spatial $L^2(0, 1)$ norm bound $\|\widetilde K_N[u]\|_{L^2(0, 1)} \le
\varepsilon_N(\|u\|_{L^2(0, 1)})$ for the Volterra truncation tail. -/
theorem l2Norm_tailVolterraK_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) {N : ℕ} (hN : 2 ≤ N) :
    l2Norm (tailVolterraK f N u) ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N (l2Norm u) :=
  l2Norm_le_of_forall_Icc
    (epsN_nonneg hf.controllerDK_pos hf.controllerCK_pos ⟨l2Norm_nonneg u, hu_lt⟩)
    (memL201_tailVolterraK hf hu hu_lt hN)
    (fun _ hx ↦ abs_tailVolterraK_le_l2Norm hf hu hu_lt hN hx)

/-! ## Section 3: Symmetric $L^2(0, 1)$ Bounds for $K_N[u](1)$ and $F[u]$ -/

/-- Symmetric $L^2(0, 1)$ bound $|K_N[u](1)| \le B_{K_N}(R)$ on the truncated controller trace
for $\|u\|_{L^2(0, 1)} \le R < 1 / C_K$ and $N \ge 2$. -/
theorem abs_truncVolterraK_unit_le_of_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u : ℝ → ℝ} (hu : MemL201 u) (hu_R : l2Norm u ≤ R) {N : ℕ} (hN : 2 ≤ N) :
    |truncVolterraK f N u 1| ≤
      truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R := by
  have hEq : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  have hsub : N + 1 - 2 = N - 1 := Nat.sub_eq_of_eq_add (by omega)
  rw [truncVolterraK_def, truncControllerBoundBKN_def, hEq, Finset.sum_Ico_eq_sum_range,
    Finset.sum_Ico_eq_sum_range, hsub, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hterm : |volterraTerm (2 + k) (controllerKernel f (2 + k)) u 1| ≤
      controllerDK D_f * Real.exp controllerUpsilonK *
        (l2Norm u * (controllerCK D_f rho_f * l2Norm u) ^ (k + 1)) := by
    refine (abs_volterraTerm_le_l2Norm hf hu (Nat.le_add_right 2 k)
      ⟨zero_le_one, le_rfl⟩).trans_eq ?_
    have hCK_ne : controllerCK D_f rho_f ≠ 0 := hf.controllerCK_pos.ne'
    rw [show 2 + k = (k + 1) + 1 by omega, pow_succ]
    field_simp [hCK_ne]
  have hpow := pow_le_pow_left₀ (mul_nonneg hf.controllerCK_pos.le (l2Norm_nonneg u))
    (mul_le_mul_of_nonneg_left hu_R hf.controllerCK_pos.le) (k + 1)
  have hprod := mul_le_mul hu_R hpow
    (pow_nonneg (mul_nonneg hf.controllerCK_pos.le (l2Norm_nonneg u)) (k + 1)) hR.1
  refine (hterm.trans (mul_le_mul_of_nonneg_left hprod
    (mul_nonneg hf.controllerDK_pos.le (Real.exp_nonneg _)))).trans_eq ?_
  rw [show 2 + k - 1 = k + 1 by omega]
  ring

private lemma abs_volterraTerm_plant_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n (f n) u x| ≤ (D_f * rho_f) * (l2Norm u / rho_f) ^ n := by
  rw [volterraTerm_apply]
  have hM : 0 ≤ (n.factorial : ℝ) * D_f / rho_f ^ (n - 1) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le) (pow_nonneg hf.rho_f_pos.le _)
  have hint := abs_integral_mul_le_mul_simplexL1Norm (hf.measurable_slice n x)
    (fun _ hξ ↦ hf.bound hn hx hξ)
    (integrableOn_tensorProd_simplex (memL101_of_memL201 hu) hx)
  refine (hint.trans (mul_le_mul_of_nonneg_left
    (simplexL1Norm_tensorProd_le_l2Norm (n := n) hu hx) hM)).trans_eq ?_
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrho_ne : rho_f ≠ 0 := hf.rho_f_pos.ne'
  have hpow : rho_f ^ n = rho_f ^ (n - 1) * rho_f := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [div_pow, hpow]
  field_simp [hfac_ne, hrho_ne]

private lemma hasSum_plant_majorant (D_f : ℝ) {rho_f R : ℝ}
    (hrho : 0 < rho_f) (hR : R ∈ Set.Ico 0 rho_f) :
    HasSum (fun n : ℕ ↦ (D_f * rho_f) * (R / rho_f) ^ (n + 2))
      (plantBoundMF D_f rho_f R) := by
  have hy0 : 0 ≤ R / rho_f := div_nonneg hR.1 hrho.le
  have hy1 : R / rho_f < 1 := (div_lt_one hrho).mpr hR.2
  have h := (hasSum_geom_from_succ hy0 hy1 1).mul_left (D_f * rho_f)
  have hval : (D_f * rho_f) * ((R / rho_f) ^ 2 / (1 - R / rho_f)) =
      plantBoundMF D_f rho_f R := by
    rw [plantBoundMF_def]
    have hrho_ne : rho_f ≠ 0 := hrho.ne'
    have hsub_ne : rho_f - R ≠ 0 := (sub_pos.mpr hR.2).ne'
    field_simp [hrho_ne, hsub_ne]
  rwa [hval] at h

/-- Pointwise bound $|F[u](x)| \le M_F(R)$ on the plant nonlinearity for $u \in L^2(0, 1)$ with
$\|u\|_{L^2(0, 1)} \le R < \rho_f$ and $x \in [0, 1]$. -/
theorem abs_plantF_le_of_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f)
    {u : ℝ → ℝ} (hu : MemL201 u) (hu_R : l2Norm u ≤ R) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |plantF f u x| ≤ plantBoundMF D_f rho_f R := by
  rw [plantF_def]
  refine (abs_tsum_le_of_hasSum (fun n ↦ ?_) (hasSum_plant_majorant D_f hf.rho_f_pos hR)).2
  refine (abs_volterraTerm_plant_le_l2Norm hf hu (by omega) hx).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hf.D_f_pos.le hf.rho_f_pos.le)
  exact pow_le_pow_left₀ (div_nonneg (l2Norm_nonneg u) hf.rho_f_pos.le)
    (div_le_div_of_nonneg_right hu_R hf.rho_f_pos.le) (n + 2)

/-- Membership of the plant nonlinearity $F[u]$ in $L^\infty(0, 1)$ whenever $u \in L^2(0, 1)$
satisfies $\|u\|_{L^2(0, 1)} < \rho_f$. -/
theorem memLinf01_plantF_of_l2Norm_lt
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < rho_f) : MemLinf01 (plantF f u) := by
  have hR : l2Norm u ∈ Set.Ico 0 rho_f := ⟨l2Norm_nonneg u, hu_lt⟩
  have haesm : AEStronglyMeasurable (plantF f u) unitIntervalMeasure :=
    aestronglyMeasurable_plantF hf ((memL201_def u).mp hu).aestronglyMeasurable
      fun _ hx ↦ (abs_tsum_le_of_hasSum
        (fun _ ↦ abs_volterraTerm_plant_le_l2Norm hf hu (by omega) hx)
        (hasSum_plant_majorant D_f hf.rho_f_pos hR)).1
  exact memLinf01_of_forall_Icc haesm fun _ hx ↦
    abs_plantF_le_of_l2Norm hf hR hu le_rfl hx

/-- Sup-norm bound $\|F[u]\|_{L^\infty(0, 1)} \le M_F(R)$ on the plant nonlinearity for
$u \in L^2(0, 1)$ with $\|u\|_{L^2(0, 1)} \le R < \rho_f$. -/
theorem linfNorm_plantF_le_of_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f)
    {u : ℝ → ℝ} (hu : MemL201 u) (hu_R : l2Norm u ≤ R) :
    linfNorm (plantF f u) ≤ plantBoundMF D_f rho_f R := by
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |plantF f u x| ≤ plantBoundMF D_f rho_f R :=
    fun _ hx ↦ abs_plantF_le_of_l2Norm hf hR hu hu_R hx
  exact linfNorm_le_of_forall_Icc ((abs_nonneg _).trans (hpt 0 ⟨le_rfl, zero_le_one⟩)) hpt

/-! ## Section 4: Partially Symmetrized $L^2$ Lipschitz Bounds for $K$, $K_N$, $\mathcal{T}$ -/

/-- Membership of $K[u]$ in $L^2(0, 1)$ for $u \in L^2(0, 1)$ with
$\|u\|_{L^2(0, 1)} < 1 / C_K$. -/
theorem memL201_volterraK
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) :
    MemL201 (volterraK f u) := by
  set C := controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f
  set y := controllerCK D_f rho_f * l2Norm u
  have hy0 : 0 ≤ y := mul_nonneg hf.controllerCK_pos.le (l2Norm_nonneg u)
  have hy1 : y < 1 := (lt_div_iff₀' hf.controllerCK_pos).mp hu_lt
  have haesm : AEStronglyMeasurable (volterraK f u) unitIntervalMeasure :=
    aestronglyMeasurable_volterraK hf ((memL201_def u).mp hu).aestronglyMeasurable
      fun _ hx ↦ summable_volterraTerm_controllerKernel_of_l2Norm_lt hf hu hu_lt hx
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |volterraK f u x| ≤ C * (y ^ 2 / (1 - y)) := fun x hx ↦ by
    rw [volterraK_def]
    exact (abs_tsum_le_of_hasSum
      (fun _ ↦ abs_volterraTerm_le_l2Norm hf hu (by omega) hx)
      ((hasSum_geom_from_succ hy0 hy1 1).mul_left C)).2
  exact memL201_of_memLinf01 (memLinf01_of_forall_Icc haesm hbd)

/-- Membership of the truncated controller $K_N[u]$ in $L^2(0, 1)$ for every $u \in L^2(0, 1)$
and every $N \in \mathbb{N}$. -/
theorem memL201_truncVolterraK
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) {u : ℝ → ℝ} (hu : MemL201 u) :
    MemL201 (truncVolterraK f N u) := by
  have haesm : AEStronglyMeasurable (truncVolterraK f N u) unitIntervalMeasure :=
    aestronglyMeasurable_truncVolterraK hf N ((memL201_def u).mp hu).aestronglyMeasurable
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |truncVolterraK f N u x| ≤
      ∑ n ∈ Finset.Icc 2 N,
        (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
          (controllerCK D_f rho_f * l2Norm u) ^ n := fun x hx ↦ by
    rw [truncVolterraK_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hn ↦
      abs_volterraTerm_le_l2Norm hf hu (Finset.mem_Icc.mp hn).1 hx)
  exact memL201_of_memLinf01 (memLinf01_of_forall_Icc haesm hbd)

/-- Membership of the exact backstepping transformation $\mathcal{T}[u] = u - K[u]$ in
$L^2(0, 1)$ for $u \in L^2(0, 1)$ with $\|u\|_{L^2(0, 1)} < 1 / C_K$. -/
theorem memL201_backsteppingT
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u)
    (hu_lt : l2Norm u < 1 / controllerCK D_f rho_f) :
    MemL201 (backsteppingT f u) := by
  rw [show backsteppingT f u = u - volterraK f u from funext fun x ↦ backsteppingT_def f u x]
  exact hu.sub (memL201_volterraK hf hu hu_lt)

/-- Membership of the truncated backstepping transformation $\mathcal{T}_N[u] = u - K_N[u]$ in
$L^2(0, 1)$ for every $u \in L^2(0, 1)$ and $N \in \mathbb{N}$. -/
theorem memL201_truncBacksteppingT
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) {u : ℝ → ℝ} (hu : MemL201 u) :
    MemL201 (truncBacksteppingT f N u) := by
  rw [show truncBacksteppingT f N u = u - truncVolterraK f N u from
    funext fun x ↦ truncBacksteppingT_def f N u x]
  exact hu.sub (memL201_truncVolterraK hf N hu)

private lemma abs_volterraTerm_sub_le_simplexL2Norm {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ}
    {u₁ u₂ : ℝ → ℝ} {x : ℝ} (hg : MemLp (g x) 2 (simplexMeasure n x))
    (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n g u₁ x - volterraTerm n g u₂ x| ≤
      simplexL2Norm n x (g x) *
        simplexL2Norm n x (fun ξ ↦ tensorProd n u₁ ξ - tensorProd n u₂ ξ) := by
  have htp₁ : MemLp (tensorProd n u₁) 2 (simplexMeasure n x) := memLp_tensorProd_simplex hu₁ hx
  have htp₂ : MemLp (tensorProd n u₂) 2 (simplexMeasure n x) := memLp_tensorProd_simplex hu₂ hx
  have hint₁ : Integrable (fun ξ ↦ g x ξ * tensorProd n u₁ ξ) (simplexMeasure n x) :=
    hg.integrable_mul htp₁
  have hint₂ : Integrable (fun ξ ↦ g x ξ * tensorProd n u₂ ξ) (simplexMeasure n x) :=
    hg.integrable_mul htp₂
  have hdiff : MemLp (fun ξ ↦ tensorProd n u₁ ξ - tensorProd n u₂ ξ) 2 (simplexMeasure n x) :=
    htp₁.sub htp₂
  have hsub_eq : volterraTerm n g u₁ x - volterraTerm n g u₂ x =
      ∫ ξ in simplex n x, g x ξ * (tensorProd n u₁ ξ - tensorProd n u₂ ξ) := by
    rw [volterraTerm_apply, volterraTerm_apply, ← simplexMeasure_def, ← integral_sub hint₁ hint₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hsub_eq, abs_le]
  refine ⟨?_, integral_mul_le_simplexL2Norm_mul_simplexL2Norm hg hdiff⟩
  have hneg := integral_mul_le_simplexL2Norm_mul_simplexL2Norm hg.neg hdiff
  have hnorm : simplexL2Norm n x (-g x) = simplexL2Norm n x (g x) := by
    rw [simplexL2Norm_def, simplexL2Norm_def, eLpNorm_neg]
  have hint : (∫ ξ in simplex n x, (-g x) ξ * (tensorProd n u₁ ξ - tensorProd n u₂ ξ)) =
      -(∫ ξ in simplex n x, g x ξ * (tensorProd n u₁ ξ - tensorProd n u₂ ξ)) := by
    simp_rw [Pi.neg_apply, neg_mul]
    exact integral_neg _
  rw [hint, hnorm] at hneg
  linarith

private lemma abs_volterraTerm_controllerKernel_sub_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂)
    (hr₁ : l2Norm u₁ ≤ r) (hr₂ : l2Norm u₂ ≤ r) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n (controllerKernel f n) u₁ x -
        volterraTerm n (controllerKernel f n) u₂ x| ≤
      controllerDK D_f * Real.exp controllerUpsilonK *
        ((n : ℝ) * (Real.sqrt 2 * controllerCK D_f rho_f * r) ^ (n - 1)) *
        l2Norm (u₁ - u₂) := by
  refine (abs_volterraTerm_sub_le_simplexL2Norm (controllerKernel_memLp_two hf n hx)
    hu₁ hu₂ hx).trans ?_
  have hk := controllerKernel_simplexL2Norm_le_const hf hn hx
  have htp := simplexL2Norm_tensorProd_sub_le (n := n) hu₁ hu₂ hx hr₁ hr₂
  have htp_nn : 0 ≤ (n : ℝ) * (Real.sqrt 2 * r) ^ (n - 1) * l2Norm (u₁ - u₂) /
      Real.sqrt (n.factorial : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hr) (n - 1))) (l2Norm_nonneg _))
      (Real.sqrt_nonneg _)
  have hm := (mul_comm (simplexL2Norm n x (controllerKernel f n x)) _).le.trans
    (mul_le_mul htp hk (simplexL2Norm_nonneg n x _) htp_nn)
  refine hm.trans_eq ?_
  have hfac_ne : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  have hpow : controllerCK D_f rho_f ^ (n - 1) * (Real.sqrt 2 * r) ^ (n - 1) =
      (Real.sqrt 2 * controllerCK D_f rho_f * r) ^ (n - 1) := by
    rw [← mul_pow]; congr 1; ring
  calc
    ((n : ℝ) * (Real.sqrt 2 * r) ^ (n - 1) * l2Norm (u₁ - u₂) /
          Real.sqrt (n.factorial : ℝ)) *
        (Real.sqrt (n.factorial : ℝ) * controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) *
          Real.exp controllerUpsilonK)
      = (Real.sqrt (n.factorial : ℝ) / Real.sqrt (n.factorial : ℝ)) *
          (controllerDK D_f * Real.exp controllerUpsilonK *
            ((n : ℝ) * (controllerCK D_f rho_f ^ (n - 1) * (Real.sqrt 2 * r) ^ (n - 1))) *
            l2Norm (u₁ - u₂)) := by ring
    _ = controllerDK D_f * Real.exp controllerUpsilonK *
          ((n : ℝ) * (Real.sqrt 2 * controllerCK D_f rho_f * r) ^ (n - 1)) *
          l2Norm (u₁ - u₂) := by rw [div_self hfac_ne, one_mul, hpow]

private lemma inv_sqrt_two_mul_le_inv {C : ℝ} (hC : 0 < C) :
    1 / (Real.sqrt 2 * C) ≤ 1 / C := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  exact one_div_le_one_div_of_le hC (le_mul_of_one_le_left hC.le hsqrt2)

/-- Uniform pointwise Lipschitz bound $|K[u_1](x) - K[u_2](x)| \le
\mathrm{Lip}_K^{(2)}(r)\,\|u_1 - u_2\|_{L^2(0, 1)}$ for $r \in [0, 1 / (\sqrt{2}\,C_K))$ and
$\|u_1\|_{L^2}, \|u_2\|_{L^2} \le r$. -/
theorem abs_volterraK_sub_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr : r ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)))
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂)
    (hr₁ : l2Norm u₁ ≤ r) (hr₂ : l2Norm u₂ ≤ r) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraK f u₁ x - volterraK f u₂ x| ≤
      lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r *
        l2Norm (u₁ - u₂) := by
  have hr_CK : r < 1 / controllerCK D_f rho_f :=
    lt_of_lt_of_le hr.2 (inv_sqrt_two_mul_le_inv hf.controllerCK_pos)
  have hsum₁ := summable_volterraTerm_controllerKernel_of_l2Norm_lt hf hu₁
    (lt_of_le_of_lt hr₁ hr_CK) hx
  have hsum₂ := summable_volterraTerm_controllerKernel_of_l2Norm_lt hf hu₂
    (lt_of_le_of_lt hr₂ hr_CK) hx
  set y := Real.sqrt 2 * controllerCK D_f rho_f * r
  have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hf.controllerCK_pos.le) hr.1
  have hy1 : y < 1 :=
    (lt_div_iff₀' (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hf.controllerCK_pos)).mp hr.2
  rw [volterraK_def, volterraK_def, lipK2_eq_formula]
  exact abs_tsum_sub_le_of_hasSum hsum₁ hsum₂
    (fun _ ↦ abs_volterraTerm_controllerKernel_sub_le_l2Norm hf (by omega) hr.1 hu₁ hu₂ hr₁ hr₂ hx)
    (((hasSum_deriv_geom_from_two hy0 hy1).mul_left
      (controllerDK D_f * Real.exp controllerUpsilonK)).mul_right (l2Norm (u₁ - u₂)))

/-- Spatial $L^2(0, 1)$ Lipschitz bound $\|K[u_1] - K[u_2]\|_{L^2(0, 1)} \le
\mathrm{Lip}_K^{(2)}(r)\,\|u_1 - u_2\|_{L^2(0, 1)}$ on the closed $L^2(0, 1)$ ball of radius
$r \in [0, 1 / (\sqrt{2}\,C_K))$. -/
theorem l2Norm_volterraK_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr : r ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)))
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂)
    (hr₁ : l2Norm u₁ ≤ r) (hr₂ : l2Norm u₂ ≤ r) :
    l2Norm (volterraK f u₁ - volterraK f u₂) ≤
      lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r *
        l2Norm (u₁ - u₂) := by
  have hr_CK : r < 1 / controllerCK D_f rho_f :=
    lt_of_lt_of_le hr.2 (inv_sqrt_two_mul_le_inv hf.controllerCK_pos)
  have hmem := (memL201_volterraK hf hu₁ (lt_of_le_of_lt hr₁ hr_CK)).sub
    (memL201_volterraK hf hu₂ (lt_of_le_of_lt hr₂ hr_CK))
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(volterraK f u₁ - volterraK f u₂) x| ≤
      lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r *
        l2Norm (u₁ - u₂) :=
    fun _ hx ↦ abs_volterraK_sub_le_l2Norm hf hr hu₁ hu₂ hr₁ hr₂ hx
  exact l2Norm_le_of_forall_Icc ((abs_nonneg _).trans (hpt 0 ⟨le_rfl, zero_le_one⟩)) hmem hpt

/-- Spatial $L^2(0, 1)$ Lipschitz bound $\|\mathcal{T}[u_1] - \mathcal{T}[u_2]\|_{L^2(0, 1)} \le
(1 + \mathrm{Lip}_K^{(2)}(r))\,\|u_1 - u_2\|_{L^2(0, 1)}$ for the exact backstepping
transformation. -/
theorem l2Norm_backsteppingT_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr : r ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)))
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂)
    (hr₁ : l2Norm u₁ ≤ r) (hr₂ : l2Norm u₂ ≤ r) :
    l2Norm (backsteppingT f u₁ - backsteppingT f u₂) ≤
      (1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r) *
        l2Norm (u₁ - u₂) := by
  have hr_CK : r < 1 / controllerCK D_f rho_f :=
    lt_of_lt_of_le hr.2 (inv_sqrt_two_mul_le_inv hf.controllerCK_pos)
  have hEq : backsteppingT f u₁ - backsteppingT f u₂ =
      (u₁ - u₂) - (volterraK f u₁ - volterraK f u₂) := by
    ext x; simp only [Pi.sub_apply, backsteppingT_def]; ring
  rw [hEq]
  refine (l2Norm_sub_le (hu₁.sub hu₂)
    ((memL201_volterraK hf hu₁ (lt_of_le_of_lt hr₁ hr_CK)).sub
      (memL201_volterraK hf hu₂ (lt_of_le_of_lt hr₂ hr_CK)))).trans ?_
  have hlip := l2Norm_volterraK_sub_le hf hr hu₁ hu₂ hr₁ hr₂
  linarith

/-- Uniform pointwise Lipschitz bound $|K_N[u_1](x) - K_N[u_2](x)| \le
\mathrm{Lip}_{K_N}^{(2)}(r)\,\|u_1 - u_2\|_{L^2(0, 1)}$ for the truncated Volterra controller on
any closed $L^2(0, 1)$ ball of radius $r \ge 0$. -/
theorem abs_truncVolterraK_sub_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) (hr : 0 ≤ r)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂)
    (hr₁ : l2Norm u₁ ≤ r) (hr₂ : l2Norm u₂ ≤ r) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |truncVolterraK f N u₁ x - truncVolterraK f N u₂ x| ≤
      lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r *
        l2Norm (u₁ - u₂) := by
  rw [truncVolterraK_def, truncVolterraK_def, ← Finset.sum_sub_distrib, lipKN2_def,
    truncControllerLipKN_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun _ hn ↦
    abs_volterraTerm_controllerKernel_sub_le_l2Norm hf (Finset.mem_Icc.mp hn).1 hr
      hu₁ hu₂ hr₁ hr₂ hx).trans_eq ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Spatial $L^2(0, 1)$ Lipschitz bound $\|K_N[u_1] - K_N[u_2]\|_{L^2(0, 1)} \le
\mathrm{Lip}_{K_N}^{(2)}(r)\,\|u_1 - u_2\|_{L^2(0, 1)}$ on any closed $L^2(0, 1)$ ball of radius
$r \ge 0$. -/
theorem l2Norm_truncVolterraK_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) (hr : 0 ≤ r)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂)
    (hr₁ : l2Norm u₁ ≤ r) (hr₂ : l2Norm u₂ ≤ r) :
    l2Norm (truncVolterraK f N u₁ - truncVolterraK f N u₂) ≤
      lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r *
        l2Norm (u₁ - u₂) := by
  have hmem := (memL201_truncVolterraK hf N hu₁).sub (memL201_truncVolterraK hf N hu₂)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(truncVolterraK f N u₁ - truncVolterraK f N u₂) x| ≤
      lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r *
        l2Norm (u₁ - u₂) :=
    fun _ hx ↦ abs_truncVolterraK_sub_le_l2Norm hf N hr hu₁ hu₂ hr₁ hr₂ hx
  exact l2Norm_le_of_forall_Icc ((abs_nonneg _).trans (hpt 0 ⟨le_rfl, zero_le_one⟩)) hmem hpt

/-- Spatial $L^2(0, 1)$ Lipschitz bound $\|\mathcal{T}_N[u_1] - \mathcal{T}_N[u_2]\|_{L^2(0, 1)}
\le (1 + \mathrm{Lip}_{K_N}^{(2)}(r))\,\|u_1 - u_2\|_{L^2(0, 1)}$ for the truncated backstepping
transformation. -/
theorem l2Norm_truncBacksteppingT_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) (hr : 0 ≤ r)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂)
    (hr₁ : l2Norm u₁ ≤ r) (hr₂ : l2Norm u₂ ≤ r) :
    l2Norm (truncBacksteppingT f N u₁ - truncBacksteppingT f N u₂) ≤
      (1 + lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r) *
        l2Norm (u₁ - u₂) := by
  have hEq : truncBacksteppingT f N u₁ - truncBacksteppingT f N u₂ =
      (u₁ - u₂) - (truncVolterraK f N u₁ - truncVolterraK f N u₂) := by
    ext x; simp only [Pi.sub_apply, truncBacksteppingT_def]; ring
  rw [hEq]
  refine (l2Norm_sub_le (hu₁.sub hu₂)
    ((memL201_truncVolterraK hf N hu₁).sub (memL201_truncVolterraK hf N hu₂))).trans ?_
  have hlip := l2Norm_truncVolterraK_sub_le hf N hr hu₁ hu₂ hr₁ hr₂
  linarith

/-! ## Section 5: Partially Symmetrized $L^2(0, 1)$ Plant Lipschitzness -/

private lemma abs_volterraTerm_plant_sub_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {u v : ℝ → ℝ} (hu : MemL201 u) (hv : MemL201 v)
    (hu_R : l2Norm u ≤ R) (hv_R : l2Norm v ≤ R) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n (f n) u x - volterraTerm n (f n) v x| ≤
      D_f * ((n : ℝ) * (2 * R / rho_f) ^ (n - 1)) * l2Norm (u - v) := by
  have hM : 0 ≤ (n.factorial : ℝ) * D_f / rho_f ^ (n - 1) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le) (pow_nonneg hf.rho_f_pos.le _)
  have htu := integrableOn_tensorProd_simplex (n := n) (memL101_of_memL201 hu) hx
  have htv := integrableOn_tensorProd_simplex (n := n) (memL101_of_memL201 hv) hx
  have hsub_eq : volterraTerm n (f n) u x - volterraTerm n (f n) v x =
      ∫ ξ in simplex n x, f n x ξ * (tensorProd n u ξ - tensorProd n v ξ) := by
    rw [volterraTerm_apply, volterraTerm_apply, ← simplexMeasure_def,
      ← integral_sub (integrable_mul_of_bound_simplex (hf.measurable_slice n x)
        (fun _ hξ ↦ hf.bound hn hx hξ) htu)
        (integrable_mul_of_bound_simplex (hf.measurable_slice n x)
          (fun _ hξ ↦ hf.bound hn hx hξ) htv)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hsub_eq]
  have hint := abs_integral_mul_le_mul_simplexL1Norm (hf.measurable_slice n x)
    (fun _ hξ ↦ hf.bound hn hx hξ) (htu.sub htv)
  refine (hint.trans (mul_le_mul_of_nonneg_left
    (simplexL1Norm_tensorProd_sub_le_l2Norm (n := n) hu hv hx hu_R hv_R) hM)).trans_eq ?_
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrho_ne : rho_f ≠ 0 := hf.rho_f_pos.ne'
  rw [div_pow]
  field_simp [hfac_ne, hrho_ne]

/-- Pointwise Lipschitz bound $|F[u](x) - F[v](x)| \le L_F^{(2)}(R)\,\|u - v\|_{L^2(0, 1)}$ for
$u, v \in L^2(0, 1)$ with $\|u\|_{L^2}, \|v\|_{L^2} \le R < \rho_f / 2$ and $x \in [0, 1]$. -/
theorem abs_plantF_sub_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 (rho_f / 2))
    {u v : ℝ → ℝ} (hu : MemL201 u) (hv : MemL201 v)
    (hu_R : l2Norm u ≤ R) (hv_R : l2Norm v ≤ R) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |plantF f u x - plantF f v x| ≤ plantLipLF2 D_f rho_f R * l2Norm (u - v) := by
  have hR_rho : R ∈ Set.Ico 0 rho_f := ⟨hR.1, by linarith [hf.rho_f_pos, hR.2]⟩
  have hsum : ∀ g : ℝ → ℝ, MemL201 g → l2Norm g ≤ R →
      Summable (fun n : ℕ ↦ volterraTerm (n + 2) (f (n + 2)) g x) := fun g hg hg_R ↦
    (abs_tsum_le_of_hasSum
      (fun n ↦ (abs_volterraTerm_plant_le_l2Norm hf hg (by omega) hx).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (l2Norm_nonneg g) hf.rho_f_pos.le)
            (div_le_div_of_nonneg_right hg_R hf.rho_f_pos.le) (n + 2))
          (mul_nonneg hf.D_f_pos.le hf.rho_f_pos.le)))
      (hasSum_plant_majorant D_f hf.rho_f_pos hR_rho)).1
  set y := 2 * R / rho_f
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg zero_le_two hR.1) hf.rho_f_pos.le
  have hy1 : y < 1 := (div_lt_one hf.rho_f_pos).mpr (by linarith [hR.2])
  have hderiv : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * y ^ (n + 1)) (1 / (1 - y) ^ 2 - 1) := by
    rw [← tsum_deriv_geom_from_two_eq_sub_one hy0 hy1]
    exact (hasSum_deriv_geom_from_two hy0 hy1).summable.hasSum
  rw [plantF_def, plantF_def, plantLipLF2_eq_formula]
  exact abs_tsum_sub_le_of_hasSum (hsum u hu hu_R) (hsum v hv hv_R)
    (fun _ ↦ abs_volterraTerm_plant_sub_le_l2Norm hf (by omega) hu hv hu_R hv_R hx)
    ((hderiv.mul_left D_f).mul_right (l2Norm (u - v)))

/-- Spatial $L^2(0, 1) \to L^\infty(0, 1)$ Lipschitz bound
$\|F[u] - F[v]\|_{L^\infty(0, 1)} \le L_F^{(2)}(R)\,\|u - v\|_{L^2(0, 1)}$ for
$\|u\|_{L^2}, \|v\|_{L^2} \le R < \rho_f / 2$. -/
theorem linfNorm_plantF_sub_le_l2Norm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 (rho_f / 2))
    {u v : ℝ → ℝ} (hu : MemL201 u) (hv : MemL201 v)
    (hu_R : l2Norm u ≤ R) (hv_R : l2Norm v ≤ R) :
    linfNorm (plantF f u - plantF f v) ≤ plantLipLF2 D_f rho_f R * l2Norm (u - v) := by
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(plantF f u - plantF f v) x| ≤
      plantLipLF2 D_f rho_f R * l2Norm (u - v) :=
    fun _ hx ↦ abs_plantF_sub_le_l2Norm hf hR hu hv hu_R hv_R hx
  exact linfNorm_le_of_forall_Icc ((abs_nonneg _).trans (hpt 0 ⟨le_rfl, zero_le_one⟩)) hpt

/-! ## Section 6: Banach Contraction Invertibility of $\mathcal{T}_N$ in $L^2(0, 1)$ -/

private lemma lipKN2_le_lipK2_of_two_le {D_K C_K Upsilon_K r : ℝ} {N : ℕ}
    (hD : 0 < D_K) (hC : 0 < C_K) (hN : 2 ≤ N)
    (hr : r ∈ Set.Ico 0 (1 / (Real.sqrt 2 * C_K))) :
    lipKN2 D_K C_K Upsilon_K N r ≤ lipK2 D_K C_K Upsilon_K r := by
  have hy0 : 0 ≤ Real.sqrt 2 * C_K * r :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC.le) hr.1
  have hy1 : Real.sqrt 2 * C_K * r < 1 :=
    (lt_div_iff₀' (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC)).mp hr.2
  have hEq : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  have hsub : N + 1 - 2 = N - 1 := Nat.sub_eq_of_eq_add (by omega)
  rw [lipKN2_def, truncControllerLipKN_def, lipK2_eq_formula, hEq,
    Finset.sum_Ico_eq_sum_range, hsub]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD.le (Real.exp_nonneg Upsilon_K))
  rw [← tsum_deriv_geom_from_two hy0 hy1]
  simp_rw [Nat.add_comm 2]
  exact (summable_deriv_geom_from_two hy0 hy1).sum_le_tsum (Finset.range (N - 1))
    fun k _ ↦ mul_nonneg (Nat.cast_nonneg (k + 2)) (pow_nonneg hy0 (k + 1))

private lemma l2Norm_truncVolterraK_le_lipK2_mul
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {u : ℝ → ℝ} (hu : MemL201 u) (hu_r : l2Norm u ≤ r0) :
    l2Norm (truncVolterraK f N u) ≤
      lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * l2Norm u := by
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)) :=
    ⟨hr0.1.le, lt_trans hr0.2
      (r2Star_lt_inv_sqrt_two_CK hf.controllerDK_pos hf.controllerCK_pos)⟩
  have h1 := l2Norm_truncVolterraK_sub_le hf N hr0.1.le hu memL201_zero hu_r
    (by simpa only [l2Norm_zero] using hr0.1.le)
  rw [truncVolterraK_zero, sub_zero, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (lipKN2_le_lipK2_of_two_le hf.controllerDK_pos hf.controllerCK_pos hN hr0_Ico)
    (l2Norm_nonneg u))

private noncomputable def truncContractionRaw
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) {w : ℝ → ℝ} (hw : MemL201 w)
    (U : Lp ℝ 2 unitIntervalMeasure) : Lp ℝ 2 unitIntervalMeasure :=
  ((memL201_def w).mp hw).toLp w +
    ((memL201_def _).mp
      (memL201_truncVolterraK hf N ((memL201_def _).mpr (Lp.memLp U)))).toLp
      (truncVolterraK f N U)

private lemma norm_truncContractionRaw_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    {U : Lp ℝ 2 unitIntervalMeasure} (hU : ‖U‖ ≤ r0) :
    ‖truncContractionRaw hf N hw U‖ ≤ r0 := by
  unfold truncContractionRaw
  refine (norm_add_le _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, ← l2Norm_def, ← l2Norm_def]
  have hU_mem : MemL201 (U : ℝ → ℝ) := (memL201_def _).mpr (Lp.memLp U)
  have hU_l2 : l2Norm (U : ℝ → ℝ) ≤ r0 := by rwa [l2Norm_def, ← Lp.norm_def]
  have hq_pos := lipK2_pos hf.controllerDK_pos hf.controllerCK_pos hr0
  have hK := (l2Norm_truncVolterraK_le_lipK2_mul hf hN hr0 hU_mem hU_l2).trans
    (mul_le_mul_of_nonneg_left hU_l2 hq_pos.le)
  have hrho := rhoW2_def (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0
  linarith

private lemma norm_truncContractionRaw_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    {U₁ U₂ : Lp ℝ 2 unitIntervalMeasure} (hU₁ : ‖U₁‖ ≤ r0) (hU₂ : ‖U₂‖ ≤ r0) :
    ‖truncContractionRaw hf N hw U₁ - truncContractionRaw hf N hw U₂‖ ≤
      lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * ‖U₁ - U₂‖ := by
  have hM₁ : MemL201 (U₁ : ℝ → ℝ) := (memL201_def _).mpr (Lp.memLp U₁)
  have hM₂ : MemL201 (U₂ : ℝ → ℝ) := (memL201_def _).mpr (Lp.memLp U₂)
  have hK₁ : MemLp (truncVolterraK f N U₁) 2 unitIntervalMeasure :=
    (memL201_def _).mp (memL201_truncVolterraK hf N hM₁)
  have hK₂ : MemLp (truncVolterraK f N U₂) 2 unitIntervalMeasure :=
    (memL201_def _).mp (memL201_truncVolterraK hf N hM₂)
  have hsub : truncContractionRaw hf N hw U₁ - truncContractionRaw hf N hw U₂ =
      (hK₁.sub hK₂).toLp (truncVolterraK f N U₁ - truncVolterraK f N U₂) := by
    unfold truncContractionRaw
    rw [add_sub_add_left_eq_sub, ← MemLp.toLp_sub]
  rw [hsub, Lp.norm_toLp, ← l2Norm_def]
  have hnorm_sub : ‖U₁ - U₂‖ = l2Norm ((U₁ : ℝ → ℝ) - (U₂ : ℝ → ℝ)) := by
    rw [Lp.norm_def, ← l2Norm_def, l2Norm_congr_ae (Lp.coeFn_sub U₁ U₂)]
  have hU₁_l2 : l2Norm (U₁ : ℝ → ℝ) ≤ r0 := by rwa [l2Norm_def, ← Lp.norm_def]
  have hU₂_l2 : l2Norm (U₂ : ℝ → ℝ) ≤ r0 := by rwa [l2Norm_def, ← Lp.norm_def]
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)) :=
    ⟨hr0.1.le, lt_trans hr0.2
      (r2Star_lt_inv_sqrt_two_CK hf.controllerDK_pos hf.controllerCK_pos)⟩
  rw [hnorm_sub]
  exact (l2Norm_truncVolterraK_sub_le hf N hr0.1.le hM₁ hM₂ hU₁_l2 hU₂_l2).trans
    (mul_le_mul_of_nonneg_right
      (lipKN2_le_lipK2_of_two_le hf.controllerDK_pos hf.controllerCK_pos hN hr0_Ico)
      (l2Norm_nonneg _))

/-- Existence and a.e. uniqueness of the local inverse of $\mathcal{T}_N = I - K_N$ on the closed
$L^2(0, 1)$ ball of radius $r_0 \in (0, r_2^*)$ for every $N \ge 2$ and every target profile $w$
with $\|w\|_{L^2(0, 1)} \le \rho_w^{(2)}(r_0)$. -/
theorem exists_unique_truncBacksteppingT_inv
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    ∃ u : ℝ → ℝ, MemL201 u ∧ l2Norm u ≤ r0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, truncBacksteppingT f N u x = w x) ∧
      ∀ u' : ℝ → ℝ, MemL201 u' → l2Norm u' ≤ r0 →
        truncBacksteppingT f N u' =ᵐ[unitIntervalMeasure] w → u' =ᵐ[unitIntervalMeasure] u := by
  have : CompleteSpace (Metric.closedBall (0 : Lp ℝ 2 unitIntervalMeasure) r0) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : Lp ℝ 2 unitIntervalMeasure) r0) :=
    ⟨⟨0, Metric.mem_closedBall_self hr0.1.le⟩⟩
  set q := lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0
  have hq_pos : 0 < q := lipK2_pos hf.controllerDK_pos hf.controllerCK_pos hr0
  have hq_lt : q < 1 := lipK2_lt_one hf.controllerDK_pos hf.controllerCK_pos hr0
  have hball_norm : ∀ U : Metric.closedBall (0 : Lp ℝ 2 unitIntervalMeasure) r0, ‖U.1‖ ≤ r0 :=
    fun U ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using U.2
  let Φ : Metric.closedBall (0 : Lp ℝ 2 unitIntervalMeasure) r0 →
      Metric.closedBall (0 : Lp ℝ 2 unitIntervalMeasure) r0 :=
    fun U ↦ ⟨truncContractionRaw hf N hw U.1, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_truncContractionRaw_le hf hN hr0 hw hwb (hball_norm U)⟩
  let K_lip : ℝ≥0 := ⟨q, hq_pos.le⟩
  have hContract : ContractingWith K_lip Φ := by
    refine ⟨NNReal.coe_lt_one.mp hq_lt, LipschitzWith.of_dist_le_mul fun U₁ U₂ ↦ ?_⟩
    change dist (Φ U₁).1 (Φ U₂).1 ≤ q * dist U₁.1 U₂.1
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_truncContractionRaw_sub_le hf hN hr0 hw (hball_norm U₁) (hball_norm U₂)
  let U_fix := hContract.fixedPoint Φ
  have hfix : (Φ U_fix).1 = U_fix.1 := congrArg Subtype.val hContract.fixedPoint_isFixedPt
  have hU_fix_mem : MemL201 (U_fix.1 : ℝ → ℝ) := (memL201_def _).mpr (Lp.memLp U_fix.1)
  let u : ℝ → ℝ := fun x ↦ w x + truncVolterraK f N U_fix.1 x
  have hu_ae : u =ᵐ[unitIntervalMeasure] (U_fix.1 : ℝ → ℝ) := by
    have hw_lp : MemLp w 2 unitIntervalMeasure := (memL201_def w).mp hw
    have hK_lp : MemLp (truncVolterraK f N U_fix.1) 2 unitIntervalMeasure :=
      (memL201_def _).mp (memL201_truncVolterraK hf N hU_fix_mem)
    have hsum_ae : (truncContractionRaw hf N hw U_fix.1 : ℝ → ℝ) =ᵐ[unitIntervalMeasure] u := by
      unfold truncContractionRaw
      filter_upwards [Lp.coeFn_add (hw_lp.toLp w) (hK_lp.toLp (truncVolterraK f N U_fix.1)),
        hw_lp.coeFn_toLp, hK_lp.coeFn_toLp] with x hx_add hxw hxK
      rw [hx_add, Pi.add_apply, hxw, hxK]
    have hval : ((Φ U_fix).1 : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (U_fix.1 : ℝ → ℝ) := by
      rw [hfix]
    exact hsum_ae.symm.trans hval
  have hu_mem : MemL201 u := hw.add (memL201_truncVolterraK hf N hU_fix_mem)
  have hu_r0 : l2Norm u ≤ r0 := by
    rw [l2Norm_congr_ae hu_ae, l2Norm_def, ← Lp.norm_def]
    exact hball_norm U_fix
  have hu_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, truncBacksteppingT f N u x = w x := fun x hx ↦ by
    rw [truncBacksteppingT_def, truncVolterraK_congr_ae f N hu_ae hx]
    dsimp only [u]; ring
  refine ⟨u, hu_mem, hu_r0, hu_pt, fun u' hu' hu'_r heq ↦ ?_⟩
  have hu_ae_w : truncBacksteppingT f N u =ᵐ[unitIntervalMeasure] w := by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall hu_pt
  have hdiff_K : u' - u =ᵐ[unitIntervalMeasure]
      truncVolterraK f N u' - truncVolterraK f N u := by
    filter_upwards [heq.trans hu_ae_w.symm] with x hx
    simp only [Pi.sub_apply, truncBacksteppingT_def] at hx ⊢
    linarith
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)) :=
    ⟨hr0.1.le, lt_trans hr0.2
      (r2Star_lt_inv_sqrt_two_CK hf.controllerDK_pos hf.controllerCK_pos)⟩
  have hcontr : l2Norm (u' - u) ≤ q * l2Norm (u' - u) :=
    (l2Norm_congr_ae hdiff_K).le.trans
      ((l2Norm_truncVolterraK_sub_le hf N hr0.1.le hu' hu_mem hu'_r hu_r0).trans
        (mul_le_mul_of_nonneg_right
          (lipKN2_le_lipK2_of_two_le hf.controllerDK_pos hf.controllerCK_pos hN hr0_Ico)
          (l2Norm_nonneg _)))
  exact ae_eq_of_l2Norm_sub_eq_zero hu' hu_mem (by have := l2Norm_nonneg (u' - u); nlinarith)

/-- The local inverse $\mathcal{T}_N^{-1}$ of the truncated Volterra backstepping transformation
on the target ball $\{w \in L^2(0, 1) : \|w\|_{L^2(0, 1)} \le \rho_w^{(2)}(r_0)\}$, totalized to
$0$ outside its domain. -/
noncomputable def truncBacksteppingTInv (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ)
    (D_f rho_f : ℝ) (N : ℕ) (r0 : ℝ) (w : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : PlantAssump f D_f rho_f ∧ 2 ≤ N ∧
      r0 ∈ Set.Ioo 0
        (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) ∧
      MemL201 w ∧
      l2Norm w ≤
        rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 then
    (exists_unique_truncBacksteppingT_inv h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else
    0

private lemma truncBacksteppingTInv_spec
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    MemL201 (truncBacksteppingTInv f D_f rho_f N r0 w) ∧
      l2Norm (truncBacksteppingTInv f D_f rho_f N r0 w) ≤ r0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        truncBacksteppingT f N (truncBacksteppingTInv f D_f rho_f N r0 w) x = w x) ∧
      ∀ u' : ℝ → ℝ, MemL201 u' → l2Norm u' ≤ r0 →
        truncBacksteppingT f N u' =ᵐ[unitIntervalMeasure] w →
        u' =ᵐ[unitIntervalMeasure] truncBacksteppingTInv f D_f rho_f N r0 w := by
  unfold truncBacksteppingTInv
  split_ifs with hcond
  · exact (exists_unique_truncBacksteppingT_inv hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2).choose_spec
  · exact absurd ⟨hf, hN, hr0, hw, hwb⟩ hcond

/-- Membership of $\mathcal{T}_N^{-1}[w]$ in $L^2(0, 1)$ on the admissible target ball. -/
theorem memL201_truncBacksteppingTInv
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    MemL201 (truncBacksteppingTInv f D_f rho_f N r0 w) :=
  (truncBacksteppingTInv_spec hf hN hr0 hw hwb).1

/-- State-ball bound $\|\mathcal{T}_N^{-1}[w]\|_{L^2(0, 1)} \le r_0$ on the admissible target
ball. -/
theorem l2Norm_truncBacksteppingTInv_le_r0
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    l2Norm (truncBacksteppingTInv f D_f rho_f N r0 w) ≤ r0 :=
  (truncBacksteppingTInv_spec hf hN hr0 hw hwb).2.1

/-- Pointwise right-inverse identity $\mathcal{T}_N[\mathcal{T}_N^{-1}[w]](x) = w(x)$ on $[0, 1]$
for $w$ in the admissible target ball. -/
theorem truncBacksteppingT_truncBacksteppingTInv
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    truncBacksteppingT f N (truncBacksteppingTInv f D_f rho_f N r0 w) x = w x :=
  (truncBacksteppingTInv_spec hf hN hr0 hw hwb).2.2.1 x hx

/-- Almost-everywhere uniqueness of $\mathcal{T}_N^{-1}[w]$ among profiles $u' \in L^2(0, 1)$ with
$\|u'\|_{L^2(0, 1)} \le r_0$ solving $\mathcal{T}_N[u'] = w$ a.e. on $[0, 1]$. -/
theorem ae_eq_truncBacksteppingTInv
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {u' w : ℝ → ℝ} (hu' : MemL201 u') (hu'_r : l2Norm u' ≤ r0)
    (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (heq : truncBacksteppingT f N u' =ᵐ[unitIntervalMeasure] w) :
    u' =ᵐ[unitIntervalMeasure] truncBacksteppingTInv f D_f rho_f N r0 w :=
  (truncBacksteppingTInv_spec hf hN hr0 hw hwb).2.2.2 u' hu' hu'_r heq

/-- Zero-preservation $\mathcal{T}_N^{-1}[0] = 0$ almost everywhere on $[0, 1]$. -/
theorem truncBacksteppingTInv_zero_ae
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK)) :
    truncBacksteppingTInv f D_f rho_f N r0 0 =ᵐ[unitIntervalMeasure] 0 := by
  have h0_wb : l2Norm (0 : ℝ → ℝ) ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 := by
    rw [l2Norm_zero]; exact (rhoW2_pos hf.controllerDK_pos hf.controllerCK_pos hr0).le
  have h0_r : l2Norm (0 : ℝ → ℝ) ≤ r0 := by rw [l2Norm_zero]; exact hr0.1.le
  exact (ae_eq_truncBacksteppingTInv hf hN hr0 memL201_zero h0_r memL201_zero h0_wb
    (Filter.Eventually.of_forall fun _ ↦ by rw [truncBacksteppingT_zero])).symm

/-- Uniform-in-$N$ Lipschitz bound
$\|\mathcal{T}_N^{-1}[w_1] - \mathcal{T}_N^{-1}[w_2]\|_{L^2(0, 1)} \le
\mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}(r_0)\,\|w_1 - w_2\|_{L^2(0, 1)}$ on the closed target ball of
radius $\rho_w^{(2)}(r_0)$. -/
theorem l2Norm_truncBacksteppingTInv_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w₁ w₂ : ℝ → ℝ} (hw₁ : MemL201 w₁) (hw₂ : MemL201 w₂)
    (hwb₁ : l2Norm w₁ ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hwb₂ : l2Norm w₂ ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    l2Norm (truncBacksteppingTInv f D_f rho_f N r0 w₁ -
        truncBacksteppingTInv f D_f rho_f N r0 w₂) ≤
      lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        l2Norm (w₁ - w₂) := by
  set u₁ := truncBacksteppingTInv f D_f rho_f N r0 w₁
  set u₂ := truncBacksteppingTInv f D_f rho_f N r0 w₂
  have hu₁ := memL201_truncBacksteppingTInv hf hN hr0 hw₁ hwb₁
  have hu₂ := memL201_truncBacksteppingTInv hf hN hr0 hw₂ hwb₂
  have hr₁ := l2Norm_truncBacksteppingTInv_le_r0 hf hN hr0 hw₁ hwb₁
  have hr₂ := l2Norm_truncBacksteppingTInv_le_r0 hf hN hr0 hw₂ hwb₂
  have hae : u₁ - u₂ =ᵐ[unitIntervalMeasure]
      (w₁ - w₂) + (truncVolterraK f N u₁ - truncVolterraK f N u₂) := by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have h₁ := truncBacksteppingT_truncBacksteppingTInv hf hN hr0 hw₁ hwb₁ hx
    have h₂ := truncBacksteppingT_truncBacksteppingTInv hf hN hr0 hw₂ hwb₂ hx
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [truncBacksteppingT_def] at h₁ h₂
    linarith
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)) :=
    ⟨hr0.1.le, lt_trans hr0.2
      (r2Star_lt_inv_sqrt_two_CK hf.controllerDK_pos hf.controllerCK_pos)⟩
  set q := lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0
  have hsub_pos : 0 < 1 - q :=
    sub_pos.mpr (lipK2_lt_one hf.controllerDK_pos hf.controllerCK_pos hr0)
  have h1 : l2Norm (u₁ - u₂) ≤
      l2Norm (w₁ - w₂) + l2Norm (truncVolterraK f N u₁ - truncVolterraK f N u₂) := by
    rw [l2Norm_congr_ae hae]
    exact l2Norm_add_le (hw₁.sub hw₂)
      ((memL201_truncVolterraK hf N hu₁).sub (memL201_truncVolterraK hf N hu₂))
  have h2 : l2Norm (truncVolterraK f N u₁ - truncVolterraK f N u₂) ≤ q * l2Norm (u₁ - u₂) :=
    (l2Norm_truncVolterraK_sub_le hf N hr0.1.le hu₁ hu₂ hr₁ hr₂).trans
      (mul_le_mul_of_nonneg_right
        (lipKN2_le_lipK2_of_two_le hf.controllerDK_pos hf.controllerCK_pos hN hr0_Ico)
        (l2Norm_nonneg _))
  rw [lipTInv2_def, one_div_mul_eq_div, le_div_iff₀ hsub_pos]
  linarith

/-- Norm bound $\|\mathcal{T}_N^{-1}[w]\|_{L^2(0, 1)} \le
\mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}(r_0)\,\|w\|_{L^2(0, 1)}$ on the admissible target ball. -/
theorem l2Norm_truncBacksteppingTInv_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    l2Norm (truncBacksteppingTInv f D_f rho_f N r0 w) ≤
      lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * l2Norm w := by
  have h0_wb : l2Norm (0 : ℝ → ℝ) ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 := by
    rw [l2Norm_zero]; exact (rhoW2_pos hf.controllerDK_pos hf.controllerCK_pos hr0).le
  have hsub := l2Norm_truncBacksteppingTInv_sub_le hf hN hr0 hw memL201_zero hwb h0_wb
  have hae : truncBacksteppingTInv f D_f rho_f N r0 w -
      truncBacksteppingTInv f D_f rho_f N r0 0 =ᵐ[unitIntervalMeasure]
      truncBacksteppingTInv f D_f rho_f N r0 w := by
    filter_upwards [truncBacksteppingTInv_zero_ae hf hN hr0] with x hx
    simp only [Pi.sub_apply, Pi.zero_apply] at hx ⊢
    rw [hx, sub_zero]
  rw [l2Norm_congr_ae hae, sub_zero] at hsub
  exact hsub

/-- Direct state-from-target $L^2(0, 1)$ norm conversion: any $u \in L^2(0, 1)$ with
$\|u\|_{L^2(0, 1)} \le r_0$ solving $\mathcal{T}_N[u] = w$ almost everywhere on $[0, 1]$ for $w$ in
the target ball obeys $\|u\|_{L^2(0, 1)} \le \mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}(r_0)\,
\|w\|_{L^2(0, 1)}$. -/
theorem l2Norm_le_lipTInv2_mul_of_truncBacksteppingT_ae_eq
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {u w : ℝ → ℝ} (hu : MemL201 u) (hu_r : l2Norm u ≤ r0)
    (hw : MemL201 w)
    (hwb : l2Norm w ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (heq : truncBacksteppingT f N u =ᵐ[unitIntervalMeasure] w) :
    l2Norm u ≤
      lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * l2Norm w := by
  rw [l2Norm_congr_ae (ae_eq_truncBacksteppingTInv hf hN hr0 hu hu_r hw hwb heq)]
  exact l2Norm_truncBacksteppingTInv_le hf hN hr0 hw hwb

end Papers.arxiv_2607_04361
