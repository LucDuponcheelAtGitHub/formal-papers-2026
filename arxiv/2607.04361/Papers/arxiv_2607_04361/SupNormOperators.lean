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
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Sup-Norm Volterra Operator Bounds and Local Backstepping Invertibility

This module establishes the static $L^\infty(0, 1)$ boundedness, Lipschitz continuity, truncation
tail decay, and local Banach-contraction invertibility of the spatial Volterra operators and
backstepping transformation under standard Lean axioms.

## Main declarations

* `Papers.arxiv-2607.04361.abs_volterraTerm_unit_le_linfNorm`,
  `Papers.arxiv-2607.04361.abs_volterraK_sub_truncVolterraK_unit_le`: pointwise boundary tail
  estimate for individual Volterra terms and geometric truncation-tail bound $\varepsilon_N(r)$ at
  $x = 1$.
* `Papers.arxiv-2607.04361.memLinf01_volterraK`, `Papers.arxiv-2607.04361.linfNorm_volterraK_le`,
  `Papers.arxiv-2607.04361.linfNorm_volterraK_sub_le`: $L^\infty(0, 1)$ boundedness and Lipschitz
  continuity of the infinite-series Volterra controller operator $K$.
* `Papers.arxiv-2607.04361.linfNorm_backsteppingT_sub_le`,
  `Papers.arxiv-2607.04361.exists_unique_backsteppingT_inv`,
  `Papers.arxiv-2607.04361.backsteppingTInv`,
  `Papers.arxiv-2607.04361.linfNorm_backsteppingTInv_sub_le`,
  `Papers.arxiv-2607.04361.linfNorm_backsteppingTInv_le`: Lipschitz continuity of
  $\mathcal{T} = I - K$, local invertibility on $\overline{B}_{\rho_w(r_0)}$ via Banach contraction
  on $\overline{B}_{r_0} \subset L^\infty(0, 1)$, Lipschitz continuity of $\mathcal{T}^{-1}$, and
  plant-from-target state norm conversion.
* `Papers.arxiv-2607.04361.linfNorm_plantF_le`,
  `Papers.arxiv-2607.04361.linfNorm_plantF_sub_le`,
  `Papers.arxiv-2607.04361.abs_truncVolterraK_unit_le`,
  `Papers.arxiv-2607.04361.abs_truncVolterraK_unit_sub_le`: sup-norm boundedness and Lipschitz
  estimates for the plant nonlinearity $F$ and the order-$N$ truncated controller trace
  $K_N[\cdot](1)$.

## Source correspondence

Formalizes static $L^\infty(0, 1)$ operator estimates of `arXiv:2607.04361v1`:
* Section 4 (`sec:tail`), Lemma 1 (`lem:pointwise_tail`, `eq:pointwise_tail`) and Lemma 2
  (`lem:trunc_tail`, `eq:trunc_tail`): `abs_volterraTerm_unit_le_linfNorm_raw`,
  `abs_volterraTerm_unit_le_linfNorm`, `summable_volterraTerm_controllerKernel_of_linfNorm_lt`,
  `abs_volterraK_sub_truncVolterraK_unit_le`.
* Section 5 (`sec:KLip`), Lemma 4 (`lem:Kbdd`, `eq:Kbdd`) and Lemma 5 (`lem:KLip`, `eq:KLip`):
  `memLinf01_volterraK`, `abs_volterraK_le`, `linfNorm_volterraK_le`, `abs_volterraK_sub_le`,
  `linfNorm_volterraK_sub_le`.
* Section 6 (`sec:Tinv`), Lemma 6 (`lem:TLip`, `eq:TLip`) and Corollary 1 (`cor:state_from_w`,
  `eq:state_from_w`), together with Appendix B (`app:Tinv`), Lemma 14 (`lem:Tinv`) and Lemma 15
  (`lem:TinvLip`, `eq:TinvLip`): `memLinf01_backsteppingT`, `linfNorm_backsteppingT_sub_le`,
  `exists_unique_backsteppingT_inv`, `backsteppingTInv`, `linfNorm_backsteppingTInv_sub_le`,
  `linfNorm_backsteppingTInv_le`, `linfNorm_le_lipTInv_mul_of_backsteppingT_ae_eq`.
* Appendix C (`app:Fbounds`), Lemma 16 (`lem:Fbounds`, `eq:Fbound`, `eq:Flip`) and Lemma 17
  (`lem:KNbounds`, `eq:KNbound`, `eq:KNlip`): `memLinf01_plantF`, `abs_plantF_le`,
  `linfNorm_plantF_le`, `abs_plantF_sub_le`, `linfNorm_plantF_sub_le`,
  `abs_truncVolterraK_unit_le`, `abs_truncVolterraK_unit_sub_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_04361

/-! ## Elementary Infinite-Sum and $L^\infty(0, 1)$ Helpers -/

private lemma summable_and_abs_tsum_le {a b : ℕ → ℝ} (hb : Summable b)
    (hab : ∀ n, |a n| ≤ b n) : Summable a ∧ |∑' n, a n| ≤ ∑' n, b n := by
  have ha_norm : Summable (fun n ↦ ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [Real.norm_eq_abs]; exact hab n) hb
  have ha : Summable a := ha_norm.of_norm
  have hnorm : |∑' n, a n| ≤ ∑' n, ‖a n‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm ha_norm
  have hle : (∑' n, ‖a n‖) ≤ ∑' n, b n :=
    ha_norm.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact hab n) hb
  exact ⟨ha, hnorm.trans hle⟩

private lemma linfNorm_congr_ae {u₁ u₂ : ℝ → ℝ}
    (h : u₁ =ᵐ[unitIntervalMeasure] u₂) : linfNorm u₁ = linfNorm u₂ := by
  rw [linfNorm_def, linfNorm_def, eLpNorm_congr_ae h]

private lemma ae_eq_of_linfNorm_sub_eq_zero {u₁ u₂ : ℝ → ℝ}
    (hu₁ : MemLinf01 u₁) (hu₂ : MemLinf01 u₂) (h0 : linfNorm (u₁ - u₂) = 0) :
    u₁ =ᵐ[unitIntervalMeasure] u₂ := by
  have hmem : MemLp (u₁ - u₂) ⊤ unitIntervalMeasure := (memLinf01_def _).mp (hu₁.sub hu₂)
  have hnorm : ‖hmem.toLp (u₁ - u₂)‖ = 0 := by
    rw [Lp.norm_toLp, ← linfNorm_def, h0]
  have hzero : hmem.toLp (u₁ - u₂) = 0 := (Lp.norm_eq_zero_iff ENNReal.zero_lt_top).mp hnorm
  filter_upwards [hmem.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hzero)] with x hx
  exact sub_eq_zero.mp hx

private lemma mul_pow_pred_eq_div_mul_pow {D_K C_K Upsilon_K s : ℝ} (hCK : C_K ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (D_K * C_K ^ (n - 1) * Real.exp Upsilon_K) * s ^ n =
      (D_K * Real.exp Upsilon_K / C_K) * (C_K * s) ^ n := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  calc
    (D_K * C_K ^ (n - 1) * Real.exp Upsilon_K) * s ^ n
      = (D_K * Real.exp Upsilon_K / C_K) * ((C_K ^ (n - 1) * C_K) * s ^ n) := by
          field_simp [hCK]
    _ = (D_K * Real.exp Upsilon_K / C_K) * (C_K ^ n * s ^ n) := by
          rw [← pow_succ, hn_eq]
    _ = (D_K * Real.exp Upsilon_K / C_K) * (C_K * s) ^ n := by
          rw [mul_pow]

/-! ## Section 1: Pointwise Tail and Truncation-Tail Bounds at $x = 1$ -/

private lemma abs_volterraTerm_unit_le_l2Norm_aux
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemL201 u) {n : ℕ} (hn : 2 ≤ n) :
    |volterraTerm n (controllerKernel f n) u 1| ≤
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * l2Norm u) ^ n := by
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcs := abs_volterraTerm_le_simplexL2Norm
    (controllerKernel_memLp_two hf n hx1) (memLp_tensorProd_simplex hu hx1)
  rw [simplexL2Norm_tensorProd_unit hu] at hcs
  have hker := controllerKernel_simplexL2Norm_unit_le hf hn
  have hfac_ne : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  refine hcs.trans ((mul_le_mul_of_nonneg_right hker
    (div_nonneg (pow_nonneg (l2Norm_nonneg u) n) (Real.sqrt_nonneg _))).trans_eq ?_)
  calc
    Real.sqrt (n.factorial : ℝ) * controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) *
        Real.exp controllerUpsilonK * (l2Norm u ^ n / Real.sqrt (n.factorial : ℝ))
      = (Real.sqrt (n.factorial : ℝ) / Real.sqrt (n.factorial : ℝ)) *
          ((controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) *
            Real.exp controllerUpsilonK) * l2Norm u ^ n) := by ring
    _ = (controllerDK D_f * controllerCK D_f rho_f ^ (n - 1) *
          Real.exp controllerUpsilonK) * l2Norm u ^ n := by rw [div_self hfac_ne, one_mul]
    _ = (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
          (controllerCK D_f rho_f * l2Norm u) ^ n :=
          mul_pow_pred_eq_div_mul_pow hf.controllerCK_pos.ne' (by omega)

/-- Radius-free pointwise bound on the order-$n$ controller Volterra term at the boundary $x = 1$
for any $u \in L^\infty(0, 1)$ and $n \ge 2$. -/
theorem abs_volterraTerm_unit_le_linfNorm_raw
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u) {n : ℕ} (hn : 2 ≤ n) :
    |volterraTerm n (controllerKernel f n) u 1| ≤
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * linfNorm u) ^ n := by
  have hCK_pos : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hcoef : 0 ≤ controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f :=
    div_nonneg (mul_nonneg hf.controllerDK_pos.le (Real.exp_nonneg _)) hCK_pos.le
  refine (abs_volterraTerm_unit_le_l2Norm_aux hf (memL201_of_memLinf01 hu) hn).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hCK_pos.le (l2Norm_nonneg u))
      (mul_le_mul_of_nonneg_left (l2Norm_le_linfNorm hu) hCK_pos.le) n) hcoef

/-- Pointwise bound on the order-$n$ controller Volterra term at the boundary $x = 1$ inside the
convergence ball $\|u\|_{L^\infty(0,1)} < 1 / C_K$. -/
theorem abs_volterraTerm_unit_le_linfNorm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < 1 / controllerCK D_f rho_f) {n : ℕ} (hn : 2 ≤ n) :
    |volterraTerm n (controllerKernel f n) u 1| ≤
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * linfNorm u) ^ n := by
  have hCK_pos : 0 < controllerCK D_f rho_f :=
    one_div_pos.mp ((linfNorm_nonneg u).trans_lt hu_lt)
  have hcoef : 0 ≤ controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f :=
    div_nonneg (mul_nonneg hf.controllerDK_pos.le (Real.exp_nonneg _)) hCK_pos.le
  refine (abs_volterraTerm_unit_le_l2Norm_aux hf (memL201_of_memLinf01 hu) hn).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hCK_pos.le (l2Norm_nonneg u))
      (mul_le_mul_of_nonneg_left (l2Norm_le_linfNorm hu) hCK_pos.le) n) hcoef

private lemma abs_volterraTerm_controllerKernel_le_linfNorm
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraTerm n (controllerKernel f n) u x| ≤
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * linfNorm u) ^ n := by
  have h1 := abs_volterraTerm_le_simplexL1Norm_mul_pow
    (controllerKernel_integrableOn_simplex hf n hx) hu hx
  have h2 := mul_le_mul_of_nonneg_right (controllerKernel_simplexL1Norm_le_const hf hn hx)
    (pow_nonneg (linfNorm_nonneg u) n)
  exact (h1.trans h2).trans_eq (mul_pow_pred_eq_div_mul_pow hf.controllerCK_pos.ne' (by omega))

/-- Pointwise summability on $[0, 1]$ of the infinite Volterra controller series whenever
$\|u\|_{L^\infty(0,1)} < 1 / C_K$. -/
theorem summable_volterraTerm_controllerKernel_of_linfNorm_lt
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < 1 / controllerCK D_f rho_f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ volterraTerm (n + 2) (controllerKernel f (n + 2)) u x) := by
  have hy0 : 0 ≤ controllerCK D_f rho_f * linfNorm u :=
    mul_nonneg hf.controllerCK_pos.le (linfNorm_nonneg u)
  have hy1 : controllerCK D_f rho_f * linfNorm u < 1 :=
    (lt_div_iff₀' hf.controllerCK_pos).mp hu_lt
  have hmaj : Summable (fun n : ℕ ↦
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * linfNorm u) ^ (n + 2)) :=
    (summable_geom_from_two hy0 hy1).mul_left _
  exact (summable_and_abs_tsum_le hmaj fun n ↦
    abs_volterraTerm_controllerKernel_le_linfNorm hf hu (by omega) hx).1

/-- Geometric decay bound $\varepsilon_N(r)$ on the boundary truncation residual
$|K[u](1) - K_N[u](1)|$ for $\|u\|_{L^\infty(0,1)} \le r < 1 / C_K$ and $N \ge 2$. -/
theorem abs_volterraK_sub_truncVolterraK_unit_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {r : ℝ}
    (hr : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u : ℝ → ℝ} (hu : MemLinf01 u) (hu_r : linfNorm u ≤ r) {N : ℕ} (hN : 2 ≤ N) :
    |volterraK f u 1 - truncVolterraK f N u 1| ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r := by
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hu_lt : linfNorm u < 1 / controllerCK D_f rho_f := lt_of_le_of_lt hu_r hr.2
  have hCK : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hy0 : 0 ≤ controllerCK D_f rho_f * r := mul_nonneg hCK.le hr.1
  have hy1 : controllerCK D_f rho_f * r < 1 := (lt_div_iff₀' hCK).mp hr.2
  have hcoef : 0 ≤ controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f :=
    div_nonneg (mul_nonneg hf.controllerDK_pos.le (Real.exp_nonneg _)) hCK.le
  rw [volterraK_sub_truncVolterraK_eq_tailVolterraK hN
    (summable_volterraTerm_controllerKernel_of_linfNorm_lt hf hu hu_lt hx1), tailVolterraK_def]
  have hmaj : Summable (fun k : ℕ ↦
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * r) ^ (k + (N + 1))) :=
    (hasSum_geom_from_succ hy0 hy1 N).summable.mul_left _
  have hbd : ∀ k : ℕ,
      |volterraTerm (N + 1 + k) (controllerKernel f (N + 1 + k)) u 1| ≤
        (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
          (controllerCK D_f rho_f * r) ^ (k + (N + 1)) := by
    intro k
    refine (abs_volterraTerm_unit_le_linfNorm_raw hf hu (by omega)).trans ?_
    rw [add_comm (N + 1) k]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hCK.le (linfNorm_nonneg u))
        (mul_le_mul_of_nonneg_left hu_r hCK.le) (k + (N + 1))) hcoef
  refine (summable_and_abs_tsum_le hmaj hbd).2.trans_eq ?_
  rw [tsum_mul_left, tsum_geom_from_succ hy0 hy1 N, epsN_def]

/-! ## Section 2: Sup-Norm Boundedness and Lipschitz Continuity of $K$ -/

/-- Pointwise bound on $|K[u](x)|$ for $x \in [0, 1]$ and $\|u\|_{L^\infty(0,1)} < 1 / C_K$. -/
theorem abs_volterraK_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < 1 / controllerCK D_f rho_f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraK f u x| ≤
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        ((controllerCK D_f rho_f * linfNorm u) ^ 2 /
          (1 - controllerCK D_f rho_f * linfNorm u)) := by
  have hy0 : 0 ≤ controllerCK D_f rho_f * linfNorm u :=
    mul_nonneg hf.controllerCK_pos.le (linfNorm_nonneg u)
  have hy1 : controllerCK D_f rho_f * linfNorm u < 1 :=
    (lt_div_iff₀' hf.controllerCK_pos).mp hu_lt
  have hmaj : Summable (fun n : ℕ ↦
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        (controllerCK D_f rho_f * linfNorm u) ^ (n + 2)) :=
    (summable_geom_from_two hy0 hy1).mul_left _
  rw [volterraK_def]
  refine (summable_and_abs_tsum_le hmaj fun n ↦
    abs_volterraTerm_controllerKernel_le_linfNorm hf hu (by omega) hx).2.trans_eq ?_
  rw [tsum_mul_left, tsum_geom_from_two hy0 hy1]

/-- Membership of $K[u]$ in $L^\infty(0, 1)$ whenever $u \in L^\infty(0, 1)$ satisfies
$\|u\|_{L^\infty(0,1)} < 1 / C_K$. -/
theorem memLinf01_volterraK
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < 1 / controllerCK D_f rho_f) :
    MemLinf01 (volterraK f u) := by
  have haesm : AEStronglyMeasurable u unitIntervalMeasure := by
    rw [memLinf01_def] at hu
    exact hu.aestronglyMeasurable
  exact memLinf01_of_forall_Icc
    (aestronglyMeasurable_volterraK hf haesm fun _ hx ↦
      summable_volterraTerm_controllerKernel_of_linfNorm_lt hf hu hu_lt hx)
    fun _ hx ↦ abs_volterraK_le hf hu hu_lt hx

/-- Sup-norm bound on $\|K[u]\|_{L^\infty(0,1)}$ for $\|u\|_{L^\infty(0,1)} < 1 / C_K$. -/
theorem linfNorm_volterraK_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < 1 / controllerCK D_f rho_f) :
    linfNorm (volterraK f u) ≤
      (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
        ((controllerCK D_f rho_f * linfNorm u) ^ 2 /
          (1 - controllerCK D_f rho_f * linfNorm u)) := by
  have hy1 : controllerCK D_f rho_f * linfNorm u < 1 :=
    (lt_div_iff₀' hf.controllerCK_pos).mp hu_lt
  have hM : 0 ≤ (controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
      ((controllerCK D_f rho_f * linfNorm u) ^ 2 /
        (1 - controllerCK D_f rho_f * linfNorm u)) :=
    mul_nonneg
      (div_nonneg (mul_nonneg hf.controllerDK_pos.le (Real.exp_nonneg _)) hf.controllerCK_pos.le)
      (div_nonneg (sq_nonneg _) (sub_pos.mpr hy1).le)
  exact linfNorm_le_of_forall_Icc hM fun _ hx ↦ abs_volterraK_le hf hu hu_lt hx

/-- Pointwise Lipschitz difference bound on $|K[u_1](x) - K[u_2](x)|$ for $x \in [0, 1]$ on the
closed sup-norm ball of radius $r \in [0, 1 / C_K)$. -/
theorem abs_volterraK_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {r : ℝ}
    (hr : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemLinf01 u₁) (hu₂ : MemLinf01 u₂)
    (hr₁ : linfNorm u₁ ≤ r) (hr₂ : linfNorm u₂ ≤ r) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |volterraK f u₁ x - volterraK f u₂ x| ≤
      lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r *
        linfNorm (u₁ - u₂) := by
  have hCK : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hy0 : 0 ≤ controllerCK D_f rho_f * r := mul_nonneg hCK.le hr.1
  have hy1 : controllerCK D_f rho_f * r < 1 := (lt_div_iff₀' hCK).mp hr.2
  have hsum₁ := summable_volterraTerm_controllerKernel_of_linfNorm_lt hf hu₁
    (lt_of_le_of_lt hr₁ hr.2) hx
  have hsum₂ := summable_volterraTerm_controllerKernel_of_linfNorm_lt hf hu₂
    (lt_of_le_of_lt hr₂ hr.2) hx
  rw [volterraK_def, volterraK_def, ← (hsum₁.hasSum.sub hsum₂.hasSum).tsum_eq]
  set C := controllerDK D_f * Real.exp controllerUpsilonK * linfNorm (u₁ - u₂)
  have hmaj : Summable (fun n : ℕ ↦
      C * (((n + 2 : ℕ) : ℝ) * (controllerCK D_f rho_f * r) ^ (n + 1))) :=
    (summable_deriv_geom_from_two hy0 hy1).mul_left C
  have hbd : ∀ n : ℕ,
      |volterraTerm (n + 2) (controllerKernel f (n + 2)) u₁ x -
          volterraTerm (n + 2) (controllerKernel f (n + 2)) u₂ x| ≤
        C * (((n + 2 : ℕ) : ℝ) * (controllerCK D_f rho_f * r) ^ (n + 1)) := by
    intro n
    have h1 := abs_volterraTerm_sub_le_simplexL1Norm
      (controllerKernel_integrableOn_simplex hf (n + 2) hx) hu₁ hu₂ hr₁ hr₂ hx
    have h2 := mul_le_mul_of_nonneg_right
      (controllerKernel_simplexL1Norm_le_const hf (by omega : 2 ≤ n + 2) hx)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (n + 2)) (pow_nonneg hr.1 (n + 1)))
        (linfNorm_nonneg (u₁ - u₂)))
    refine (h1.trans h2).trans_eq ?_
    dsimp only [C]
    change controllerDK D_f * controllerCK D_f rho_f ^ (n + 1) * Real.exp controllerUpsilonK *
        (((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * linfNorm (u₁ - u₂)) =
      controllerDK D_f * Real.exp controllerUpsilonK * linfNorm (u₁ - u₂) *
        (((n + 2 : ℕ) : ℝ) * (controllerCK D_f rho_f * r) ^ (n + 1))
    rw [mul_pow]
    ring
  refine (summable_and_abs_tsum_le hmaj hbd).2.trans_eq ?_
  rw [tsum_mul_left, tsum_deriv_geom_from_two hy0 hy1, lipK_def]
  dsimp only [C]
  ring

/-- Sup-norm Lipschitz continuity of the Volterra controller operator $K$ on the closed ball of
radius $r \in [0, 1 / C_K)$. -/
theorem linfNorm_volterraK_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {r : ℝ}
    (hr : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemLinf01 u₁) (hu₂ : MemLinf01 u₂)
    (hr₁ : linfNorm u₁ ≤ r) (hr₂ : linfNorm u₂ ≤ r) :
    linfNorm (volterraK f u₁ - volterraK f u₂) ≤
      lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r *
        linfNorm (u₁ - u₂) := by
  have hM : 0 ≤ lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r *
      linfNorm (u₁ - u₂) :=
    mul_nonneg (lipK_nonneg hf.controllerDK_pos hf.controllerCK_pos hr) (linfNorm_nonneg _)
  exact linfNorm_le_of_forall_Icc hM fun x hx ↦ abs_volterraK_sub_le hf hr hu₁ hu₂ hr₁ hr₂ hx

/-! ## Section 3: Backstepping Transformation $\mathcal{T}$ and Local Inverse $\mathcal{T}^{-1}$ -/

/-- Membership of $\mathcal{T}[u] = u - K[u]$ in $L^\infty(0, 1)$ for
$\|u\|_{L^\infty(0,1)} < 1 / C_K$. -/
theorem memLinf01_backsteppingT
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < 1 / controllerCK D_f rho_f) :
    MemLinf01 (backsteppingT f u) := by
  have hEq : backsteppingT f u = u - volterraK f u := funext fun x ↦ backsteppingT_def f u x
  rw [hEq]
  exact hu.sub (memLinf01_volterraK hf hu hu_lt)

/-- Sup-norm Lipschitz continuity of $\mathcal{T} = I - K$ on the closed ball of radius
$r \in [0, 1 / C_K)$. -/
theorem linfNorm_backsteppingT_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {r : ℝ}
    (hr : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u₁ u₂ : ℝ → ℝ} (hu₁ : MemLinf01 u₁) (hu₂ : MemLinf01 u₂)
    (hr₁ : linfNorm u₁ ≤ r) (hr₂ : linfNorm u₂ ≤ r) :
    linfNorm (backsteppingT f u₁ - backsteppingT f u₂) ≤
      (1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r) *
        linfNorm (u₁ - u₂) := by
  have hEq : backsteppingT f u₁ - backsteppingT f u₂ =
      (u₁ - u₂) - (volterraK f u₁ - volterraK f u₂) := by
    ext x
    simp only [Pi.sub_apply, backsteppingT_def]
    ring
  have hK₁ : MemLinf01 (volterraK f u₁) :=
    memLinf01_volterraK hf hu₁ (lt_of_le_of_lt hr₁ hr.2)
  have hK₂ : MemLinf01 (volterraK f u₂) :=
    memLinf01_volterraK hf hu₂ (lt_of_le_of_lt hr₂ hr.2)
  rw [hEq]
  have htri := linfNorm_sub_le (hu₁.sub hu₂) (hK₁.sub hK₂)
  have hlip := linfNorm_volterraK_sub_le hf hr hu₁ hu₂ hr₁ hr₂
  linarith

/-- Sup-norm bound $\|\mathcal{T}[u]\|_{L^\infty(0,1)} \le (1 + \mathrm{Lip}_K(r))\,
\|u\|_{L^\infty(0,1)}$ on the closed ball of radius $r \in [0, 1 / C_K)$. -/
theorem linfNorm_backsteppingT_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {r : ℝ}
    (hr : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u : ℝ → ℝ} (hu : MemLinf01 u) (hu_r : linfNorm u ≤ r) :
    linfNorm (backsteppingT f u) ≤
      (1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r) *
        linfNorm u := by
  have h := linfNorm_backsteppingT_sub_le hf hr hu memLinf01_zero hu_r
    (by rw [linfNorm_zero]; exact hr.1)
  rwa [backsteppingT_zero, sub_zero, sub_zero] at h

/-- Local sup-norm invertibility of $\mathcal{T} = I - K$: for every $r_0 \in (0, r^*)$ and every
target profile $w \in L^\infty(0, 1)$ with $\|w\|_{L^\infty(0,1)} \le \rho_w(r_0)$, there exists an
a.e.-unique plant profile $u \in L^\infty(0, 1)$ with $\|u\|_{L^\infty(0,1)} \le r_0$ solving
$\mathcal{T}[u](x) = w(x)$ pointwise on $[0, 1]$. -/
theorem exists_unique_backsteppingT_inv
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    ∃ u : ℝ → ℝ, MemLinf01 u ∧ linfNorm u ≤ r0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, backsteppingT f u x = w x) ∧
      ∀ u' : ℝ → ℝ, MemLinf01 u' → linfNorm u' ≤ r0 →
        backsteppingT f u' =ᵐ[unitIntervalMeasure] w → u' =ᵐ[unitIntervalMeasure] u := by
  have hDK : 0 < controllerDK D_f := hf.controllerDK_pos
  have hCK : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
    ⟨hr0.1.le, hr0.2.trans (rStar_lt_inv_CK hDK hCK)⟩
  have hlip_nn : 0 ≤ lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
    lipK_nonneg hDK hCK hr0_Ico
  have hlip_lt : lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 < 1 :=
    lipK_lt_one hDK hCK hr0
  let B := Metric.closedBall (0 : Lp ℝ ⊤ unitIntervalMeasure) r0
  have hB_complete : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hB_nonempty : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hr0.1.le⟩⟩
  have hw_lp : MemLp w ⊤ unitIntervalMeasure := (memLinf01_def w).mp hw
  let W : Lp ℝ ⊤ unitIntervalMeasure := hw_lp.toLp w
  have hU_mem : ∀ U : B, MemLinf01 (U.1 : ℝ → ℝ) := fun U ↦ (memLinf01_def _).mpr (Lp.memLp U.1)
  have hU_norm : ∀ U : B, linfNorm (U.1 : ℝ → ℝ) ≤ r0 := by
    intro U
    rw [linfNorm_def, ← Lp.norm_def]
    exact mem_closedBall_zero_iff.mp U.2
  have hKU_lp : ∀ U : B, MemLp (volterraK f (U.1 : ℝ → ℝ)) ⊤ unitIntervalMeasure := fun U ↦
    (memLinf01_def _).mp (memLinf01_volterraK hf (hU_mem U)
      (lt_of_le_of_lt (hU_norm U) hr0_Ico.2))
  let Φ : B → B := fun U ↦
    ⟨W + (hKU_lp U).toLp (volterraK f (U.1 : ℝ → ℝ)), by
      rw [mem_closedBall_zero_iff]
      have hW_norm : ‖W‖ = linfNorm w := by rw [Lp.norm_toLp, linfNorm_def]
      have hK_norm : ‖(hKU_lp U).toLp (volterraK f (U.1 : ℝ → ℝ))‖ =
          linfNorm (volterraK f (U.1 : ℝ → ℝ)) := by rw [Lp.norm_toLp, linfNorm_def]
      have hK0 := linfNorm_volterraK_sub_le hf hr0_Ico (hU_mem U) memLinf01_zero (hU_norm U)
        (by rw [linfNorm_zero]; exact hr0.1.le)
      rw [volterraK_zero, sub_zero, sub_zero] at hK0
      have hK_le : linfNorm (volterraK f (U.1 : ℝ → ℝ)) ≤
          lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * r0 :=
        hK0.trans (mul_le_mul_of_nonneg_left (hU_norm U) hlip_nn)
      calc
        ‖W + (hKU_lp U).toLp (volterraK f (U.1 : ℝ → ℝ))‖
          ≤ ‖W‖ + ‖(hKU_lp U).toLp (volterraK f (U.1 : ℝ → ℝ))‖ := norm_add_le _ _
        _ = linfNorm w + linfNorm (volterraK f (U.1 : ℝ → ℝ)) := by rw [hW_norm, hK_norm]
        _ ≤ rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 +
              lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * r0 :=
              add_le_add hwb hK_le
        _ = r0 := by rw [rhoW_def]; ring⟩
  let K_nn : ℝ≥0 := ⟨lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0,
    hlip_nn⟩
  have hContract : ContractingWith K_nn Φ := by
    refine ⟨by exact_mod_cast hlip_lt, LipschitzWith.of_dist_le_mul fun U₁ U₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsub : (Φ U₁).1 - (Φ U₂).1 =
        (hKU_lp U₁).toLp (volterraK f (U₁.1 : ℝ → ℝ)) -
          (hKU_lp U₂).toLp (volterraK f (U₂.1 : ℝ → ℝ)) := by
      dsimp only [Φ]
      abel
    rw [hsub, ← MemLp.toLp_sub, Lp.norm_toLp, ← linfNorm_def]
    have hdist : ‖U₁.1 - U₂.1‖ = linfNorm ((U₁.1 : ℝ → ℝ) - (U₂.1 : ℝ → ℝ)) := by
      rw [Lp.norm_def, linfNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub U₁.1 U₂.1)]
    rw [hdist]
    exact linfNorm_volterraK_sub_le hf hr0_Ico (hU_mem U₁) (hU_mem U₂) (hU_norm U₁) (hU_norm U₂)
  let U_fix : B := ContractingWith.fixedPoint Φ hContract
  have hfix : Φ U_fix = U_fix := hContract.fixedPoint_isFixedPt
  have hfix_val : W + (hKU_lp U_fix).toLp (volterraK f (U_fix.1 : ℝ → ℝ)) = U_fix.1 :=
    congrArg Subtype.val hfix
  let u : ℝ → ℝ := w + volterraK f (U_fix.1 : ℝ → ℝ)
  have hu_ae : u =ᵐ[unitIntervalMeasure] (U_fix.1 : ℝ → ℝ) := by
    have h1 := Lp.coeFn_add W ((hKU_lp U_fix).toLp (volterraK f (U_fix.1 : ℝ → ℝ)))
    rw [hfix_val] at h1
    filter_upwards [h1, hw_lp.coeFn_toLp, (hKU_lp U_fix).coeFn_toLp] with x hx hwx hKx
    dsimp only [u, Pi.add_apply] at hx ⊢
    rw [← hwx, ← hKx, ← hx]
  have hu_mem : MemLinf01 u :=
    hw.add (memLinf01_volterraK hf (hU_mem U_fix) (lt_of_le_of_lt (hU_norm U_fix) hr0_Ico.2))
  have hu_norm : linfNorm u ≤ r0 := by
    rw [linfNorm_congr_ae hu_ae]
    exact hU_norm U_fix
  have hu_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, backsteppingT f u x = w x := by
    intro x hx
    rw [backsteppingT_def, volterraK_congr_ae f hu_ae hx]
    dsimp only [u, Pi.add_apply]
    ring
  refine ⟨u, hu_mem, hu_norm, hu_eq, fun u' hu'_mem hu'_norm hu'_eq ↦ ?_⟩
  have hx01 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]
    exact self_mem_ae_restrict measurableSet_Icc
  have hdiff_ae : u' - u =ᵐ[unitIntervalMeasure] volterraK f u' - volterraK f u := by
    filter_upwards [hu'_eq, hx01] with x hx' hx
    have hux := hu_eq x hx
    rw [backsteppingT_def] at hx' hux
    dsimp only [Pi.sub_apply]
    linarith
  have hdiff_le : linfNorm (u' - u) ≤
      lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        linfNorm (u' - u) :=
    (linfNorm_congr_ae hdiff_ae).trans_le
      (linfNorm_volterraK_sub_le hf hr0_Ico hu'_mem hu_mem hu'_norm hu_norm)
  have hzero : linfNorm (u' - u) = 0 := by
    have hnn := linfNorm_nonneg (u' - u)
    nlinarith
  exact ae_eq_of_linfNorm_sub_eq_zero hu'_mem hu_mem hzero

/-- Local sup-norm inverse operator $\mathcal{T}^{-1}[w]$ on the target ball
$\overline{B}_{\rho_w(r_0)}$ associated with $(f, D_f, \rho_f, r_0)$ (returning `0` outside the
admissible domain). -/
noncomputable def backsteppingTInv (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ)
    (D_f rho_f r0 : ℝ) (w : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : PlantAssump f D_f rho_f ∧
      r0 ∈ Set.Ioo 0 (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) ∧
      MemLinf01 w ∧
      linfNorm w ≤ rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0
    then (exists_unique_backsteppingT_inv h.1 h.2.1 h.2.2.1 h.2.2.2).choose
    else 0

/-- Outside the admissible target ball or plant domain, `backsteppingTInv` returns `0`. -/
theorem backsteppingTInv_of_not
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {w : ℝ → ℝ}
    (hnot : ¬ (PlantAssump f D_f rho_f ∧
      r0 ∈ Set.Ioo 0 (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) ∧
      MemLinf01 w ∧
      linfNorm w ≤ rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) :
    backsteppingTInv f D_f rho_f r0 w = 0 := by
  classical
  change (if h : PlantAssump f D_f rho_f ∧
      r0 ∈ Set.Ioo 0 (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) ∧
      MemLinf01 w ∧
      linfNorm w ≤ rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0
    then (exists_unique_backsteppingT_inv h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 0) = 0
  split_ifs
  rfl

private lemma backsteppingTInv_spec
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    MemLinf01 (backsteppingTInv f D_f rho_f r0 w) ∧
      linfNorm (backsteppingTInv f D_f rho_f r0 w) ≤ r0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, backsteppingT f (backsteppingTInv f D_f rho_f r0 w) x = w x) ∧
      ∀ u' : ℝ → ℝ, MemLinf01 u' → linfNorm u' ≤ r0 →
        backsteppingT f u' =ᵐ[unitIntervalMeasure] w →
        u' =ᵐ[unitIntervalMeasure] backsteppingTInv f D_f rho_f r0 w := by
  classical
  have heq : backsteppingTInv f D_f rho_f r0 w =
      (exists_unique_backsteppingT_inv hf hr0 hw hwb).choose := by
    change (if h : PlantAssump f D_f rho_f ∧
        r0 ∈ Set.Ioo 0 (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) ∧
        MemLinf01 w ∧
        linfNorm w ≤ rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0
      then (exists_unique_backsteppingT_inv h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 0) = _
    split_ifs with h
    · rfl
    · exact absurd ⟨hf, hr0, hw, hwb⟩ h
  rw [heq]
  exact (exists_unique_backsteppingT_inv hf hr0 hw hwb).choose_spec

/-- Membership of $\mathcal{T}^{-1}[w]$ in $L^\infty(0, 1)$ for
$w \in \overline{B}_{\rho_w(r_0)}$. -/
theorem memLinf01_backsteppingTInv
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    MemLinf01 (backsteppingTInv f D_f rho_f r0 w) :=
  (backsteppingTInv_spec hf hr0 hw hwb).1

/-- State-ball bound $\|\mathcal{T}^{-1}[w]\|_{L^\infty(0,1)} \le r_0$ for
$w \in \overline{B}_{\rho_w(r_0)}$. -/
theorem linfNorm_backsteppingTInv_le_r0
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    linfNorm (backsteppingTInv f D_f rho_f r0 w) ≤ r0 :=
  (backsteppingTInv_spec hf hr0 hw hwb).2.1

/-- Pointwise right-inverse identity $\mathcal{T}[\mathcal{T}^{-1}[w]](x) = w(x)$ on $[0, 1]$ for
$w \in \overline{B}_{\rho_w(r_0)}$. -/
theorem backsteppingT_backsteppingTInv
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    backsteppingT f (backsteppingTInv f D_f rho_f r0 w) x = w x :=
  (backsteppingTInv_spec hf hr0 hw hwb).2.2.1 x hx

/-- Uniqueness characterization of $\mathcal{T}^{-1}[w]$ up to a.e. equality on $[0, 1]$. -/
theorem ae_eq_backsteppingTInv_of_backsteppingT_ae_eq
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {u w : ℝ → ℝ} (hu : MemLinf01 u) (hu_r : linfNorm u ≤ r0)
    (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (heq : backsteppingT f u =ᵐ[unitIntervalMeasure] w) :
    u =ᵐ[unitIntervalMeasure] backsteppingTInv f D_f rho_f r0 w :=
  (backsteppingTInv_spec hf hr0 hw hwb).2.2.2 u hu hu_r heq

/-- Zero-preservation $\mathcal{T}^{-1}[0] = 0$ almost everywhere on $[0, 1]$. -/
theorem backsteppingTInv_zero_ae
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK)) :
    backsteppingTInv f D_f rho_f r0 0 =ᵐ[unitIntervalMeasure] 0 := by
  have h0b : linfNorm (0 : ℝ → ℝ) ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 := by
    rw [linfNorm_zero]
    exact (rhoW_pos hf.controllerDK_pos hf.controllerCK_pos hr0).le
  exact (ae_eq_backsteppingTInv_of_backsteppingT_ae_eq hf hr0 memLinf01_zero
    (by rw [linfNorm_zero]; exact hr0.1.le) memLinf01_zero h0b
    (by rw [backsteppingT_zero])).symm

/-- Sup-norm Lipschitz continuity of $\mathcal{T}^{-1}$ on the target ball
$\overline{B}_{\rho_w(r_0)}$ with Lipschitz factor $\mathrm{Lip}_{\mathcal{T}^{-1}}(r_0)$. -/
theorem linfNorm_backsteppingTInv_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w₁ w₂ : ℝ → ℝ} (hw₁ : MemLinf01 w₁) (hw₂ : MemLinf01 w₂)
    (hwb₁ : linfNorm w₁ ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hwb₂ : linfNorm w₂ ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    linfNorm (backsteppingTInv f D_f rho_f r0 w₁ - backsteppingTInv f D_f rho_f r0 w₂) ≤
      lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        linfNorm (w₁ - w₂) := by
  set u₁ := backsteppingTInv f D_f rho_f r0 w₁
  set u₂ := backsteppingTInv f D_f rho_f r0 w₂
  have hDK : 0 < controllerDK D_f := hf.controllerDK_pos
  have hCK : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
    ⟨hr0.1.le, hr0.2.trans (rStar_lt_inv_CK hDK hCK)⟩
  have hu₁ : MemLinf01 u₁ := memLinf01_backsteppingTInv hf hr0 hw₁ hwb₁
  have hu₂ : MemLinf01 u₂ := memLinf01_backsteppingTInv hf hr0 hw₂ hwb₂
  have hr₁ : linfNorm u₁ ≤ r0 := linfNorm_backsteppingTInv_le_r0 hf hr0 hw₁ hwb₁
  have hr₂ : linfNorm u₂ ≤ r0 := linfNorm_backsteppingTInv_le_r0 hf hr0 hw₂ hwb₂
  have hK₁ : MemLinf01 (volterraK f u₁) :=
    memLinf01_volterraK hf hu₁ (lt_of_le_of_lt hr₁ hr0_Ico.2)
  have hK₂ : MemLinf01 (volterraK f u₂) :=
    memLinf01_volterraK hf hu₂ (lt_of_le_of_lt hr₂ hr0_Ico.2)
  have hdecomp : u₁ - u₂ =ᵐ[unitIntervalMeasure]
      (w₁ - w₂) + (volterraK f u₁ - volterraK f u₂) := by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have h₁ := backsteppingT_backsteppingTInv hf hr0 hw₁ hwb₁ hx
    have h₂ := backsteppingT_backsteppingTInv hf hr0 hw₂ hwb₂ hx
    rw [backsteppingT_def] at h₁ h₂
    dsimp only [u₁, u₂, Pi.sub_apply, Pi.add_apply] at h₁ h₂ ⊢
    linarith
  have hstep : linfNorm (u₁ - u₂) ≤ linfNorm (w₁ - w₂) +
      lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        linfNorm (u₁ - u₂) := by
    have heq := linfNorm_congr_ae hdecomp
    have htri := linfNorm_add_le (hw₁.sub hw₂) (hK₁.sub hK₂)
    have hlip := linfNorm_volterraK_sub_le hf hr0_Ico hu₁ hu₂ hr₁ hr₂
    linarith
  have hpos : 0 < 1 - lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
    sub_pos.mpr (lipK_lt_one hDK hCK hr0)
  rw [lipTInv_def, one_div, inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

/-- Sup-norm conversion bound $\|\mathcal{T}^{-1}[w]\|_{L^\infty(0,1)} \le
\mathrm{Lip}_{\mathcal{T}^{-1}}(r_0)\,\|w\|_{L^\infty(0,1)}$ on $\overline{B}_{\rho_w(r_0)}$. -/
theorem linfNorm_backsteppingTInv_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {w : ℝ → ℝ} (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    linfNorm (backsteppingTInv f D_f rho_f r0 w) ≤
      lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * linfNorm w := by
  have h0b : linfNorm (0 : ℝ → ℝ) ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 := by
    rw [linfNorm_zero]
    exact (rhoW_pos hf.controllerDK_pos hf.controllerCK_pos hr0).le
  have hsub := linfNorm_backsteppingTInv_sub_le hf hr0 hw memLinf01_zero hwb h0b
  have hae : backsteppingTInv f D_f rho_f r0 w - backsteppingTInv f D_f rho_f r0 0 =ᵐ[
      unitIntervalMeasure] backsteppingTInv f D_f rho_f r0 w := by
    filter_upwards [backsteppingTInv_zero_ae hf hr0] with x hx
    simp [hx]
  rwa [linfNorm_congr_ae hae, sub_zero] at hsub

/-- Direct plant-from-target norm conversion: if $u \in \overline{B}_{r_0}$ and
$w \in \overline{B}_{\rho_w(r_0)}$ satisfy $\mathcal{T}[u] = w$ a.e. on $[0, 1]$, then
$\|u\|_{L^\infty(0,1)} \le \mathrm{Lip}_{\mathcal{T}^{-1}}(r_0)\,\|w\|_{L^\infty(0,1)}$. -/
theorem linfNorm_le_lipTInv_mul_of_backsteppingT_ae_eq
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK))
    {u w : ℝ → ℝ} (hu : MemLinf01 u) (hu_r : linfNorm u ≤ r0)
    (hw : MemLinf01 w)
    (hwb : linfNorm w ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (heq : backsteppingT f u =ᵐ[unitIntervalMeasure] w) :
    linfNorm u ≤
      lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 * linfNorm w := by
  rw [linfNorm_congr_ae (ae_eq_backsteppingTInv_of_backsteppingT_ae_eq hf hr0 hu hu_r hw hwb heq)]
  exact linfNorm_backsteppingTInv_le hf hr0 hw hwb

/-! ## Section 4: Plant Nonlinearity and Truncated Controller Bounds -/

private lemma plant_integrableOn_simplex
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (n : ℕ) (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (f n x) (simplex n x) volume := by
  have hlp := (hf.memLp_two_slice hn hx).mono_exponent one_le_two
  rwa [memLp_one_iff_integrable, simplexMeasure_def] at hlp

private lemma plant_simplexL1Norm_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplexL1Norm n x (f n x) ≤ D_f / rho_f ^ (n - 1) := by
  have hint := plant_integrableOn_simplex hf n hn hx
  set M := (n.factorial : ℝ) * D_f / rho_f ^ (n - 1)
  rw [simplexL1Norm_eq_integral hint]
  have hle : (∫ ξ in simplex n x, |f n x ξ|) ≤ ∫ _ in simplex n x, M := by
    refine setIntegral_mono_on hint.abs
      (integrableOn_const (hs := (isCompact_simplex n x).measure_lt_top.ne))
      (measurableSet_simplex n x) fun ξ hξ ↦ hf.bound hn hx hξ
  refine hle.trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_simplex hx.1,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hx.1 n) (Nat.cast_nonneg _))]
  have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.D_f_pos.le)
    (pow_nonneg hf.rho_f_pos.le _)
  have hx_le : x ^ n / (n.factorial : ℝ) ≤ 1 / (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right hx_le hM_nn).trans_eq ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp only [M]
  field_simp [hfac]

/-- Pointwise summability on $[0, 1]$ of the plant Volterra series whenever
$\|u\|_{L^\infty(0,1)} < \rho_f$. -/
theorem summable_volterraTerm_plant_of_linfNorm_lt
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < rho_f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ volterraTerm (n + 2) (f (n + 2)) u x) := by
  have hrho : 0 < rho_f := hf.rho_f_pos
  have hy0 : 0 ≤ linfNorm u / rho_f := div_nonneg (linfNorm_nonneg u) hrho.le
  have hy1 : linfNorm u / rho_f < 1 := (div_lt_one hrho).mpr hu_lt
  have hmaj : Summable (fun n : ℕ ↦ (D_f * rho_f) * (linfNorm u / rho_f) ^ (n + 2)) :=
    (summable_geom_from_two hy0 hy1).mul_left _
  refine (summable_and_abs_tsum_le hmaj fun n ↦ ?_).1
  have h1 := abs_volterraTerm_le_simplexL1Norm_mul_pow
    (plant_integrableOn_simplex hf (n + 2) (by omega) hx) hu hx
  have h2 := mul_le_mul_of_nonneg_right
    (plant_simplexL1Norm_le hf (by omega : 2 ≤ n + 2) hx)
    (pow_nonneg (linfNorm_nonneg u) (n + 2))
  refine (h1.trans h2).trans_eq ?_
  change (D_f / rho_f ^ (n + 1)) * linfNorm u ^ (n + 2) =
    (D_f * rho_f) * (linfNorm u / rho_f) ^ (n + 2)
  rw [div_pow, pow_succ rho_f (n + 1)]
  field_simp [hrho.ne']

/-- Pointwise bound $|F[u](x)| \le M_F(R)$ on $[0, 1]$ for
$\|u\|_{L^\infty(0,1)} \le R < \rho_f$. -/
theorem abs_plantF_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f)
    {u : ℝ → ℝ} (hu : MemLinf01 u) (hu_R : linfNorm u ≤ R) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |plantF f u x| ≤ plantBoundMF D_f rho_f R := by
  have hrho : 0 < rho_f := hf.rho_f_pos
  have hy0 : 0 ≤ R / rho_f := div_nonneg hR.1 hrho.le
  have hy1 : R / rho_f < 1 := (div_lt_one hrho).mpr hR.2
  have hmaj : Summable (fun n : ℕ ↦ (D_f * rho_f) * (R / rho_f) ^ (n + 2)) :=
    (summable_geom_from_two hy0 hy1).mul_left _
  have hbd : ∀ n : ℕ,
      |volterraTerm (n + 2) (f (n + 2)) u x| ≤ (D_f * rho_f) * (R / rho_f) ^ (n + 2) := by
    intro n
    have h1 := abs_volterraTerm_le_simplexL1Norm_mul_pow
      (plant_integrableOn_simplex hf (n + 2) (by omega) hx) hu hx
    have h2 := mul_le_mul (plant_simplexL1Norm_le hf (by omega : 2 ≤ n + 2) hx)
      (pow_le_pow_left₀ (linfNorm_nonneg u) hu_R (n + 2))
      (pow_nonneg (linfNorm_nonneg u) _)
      (div_nonneg hf.D_f_pos.le (pow_nonneg hrho.le _))
    refine (h1.trans h2).trans_eq ?_
    change (D_f / rho_f ^ (n + 1)) * R ^ (n + 2) = (D_f * rho_f) * (R / rho_f) ^ (n + 2)
    rw [div_pow, pow_succ rho_f (n + 1)]
    field_simp [hrho.ne']
  rw [plantF_def]
  refine (summable_and_abs_tsum_le hmaj hbd).2.trans_eq ?_
  rw [tsum_mul_left, tsum_geom_from_two hy0 hy1, plantBoundMF_def]
  have hsub1 : rho_f - R ≠ 0 := (sub_pos.mpr hR.2).ne'
  have hsub2 : 1 - R / rho_f ≠ 0 := (sub_pos.mpr hy1).ne'
  field_simp [hrho.ne', hsub1, hsub2]

/-- Membership of $F[u]$ in $L^\infty(0, 1)$ whenever $u \in L^\infty(0, 1)$ satisfies
$\|u\|_{L^\infty(0,1)} < \rho_f$. -/
theorem memLinf01_plantF
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {u : ℝ → ℝ} (hu : MemLinf01 u)
    (hu_lt : linfNorm u < rho_f) : MemLinf01 (plantF f u) := by
  have haesm : AEStronglyMeasurable u unitIntervalMeasure := by
    rw [memLinf01_def] at hu
    exact hu.aestronglyMeasurable
  exact memLinf01_of_forall_Icc
    (aestronglyMeasurable_plantF hf haesm fun _ hx ↦
      summable_volterraTerm_plant_of_linfNorm_lt hf hu hu_lt hx)
    fun _ hx ↦ abs_plantF_le hf ⟨linfNorm_nonneg u, hu_lt⟩ hu le_rfl hx

/-- Sup-norm bound $\|F[u]\|_{L^\infty(0,1)} \le M_F(R)$ on the closed ball of radius
$R \in [0, \rho_f)$. -/
theorem linfNorm_plantF_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f)
    {u : ℝ → ℝ} (hu : MemLinf01 u) (hu_R : linfNorm u ≤ R) :
    linfNorm (plantF f u) ≤ plantBoundMF D_f rho_f R := by
  have hM : 0 ≤ plantBoundMF D_f rho_f R := by
    rw [plantBoundMF_def]
    exact mul_nonneg hf.D_f_pos.le (div_nonneg (sq_nonneg R) (sub_pos.mpr hR.2).le)
  exact linfNorm_le_of_forall_Icc hM fun _ hx ↦ abs_plantF_le hf hR hu hu_R hx

/-- Pointwise Lipschitz difference bound $|F[u](x) - F[v](x)| \le L_F(R)\,\|u - v\|_{L^\infty(0,1)}$
on $[0, 1]$ for $u, v$ in the closed ball of radius $R \in [0, \rho_f)$. -/
theorem abs_plantF_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f)
    {u v : ℝ → ℝ} (hu : MemLinf01 u) (hv : MemLinf01 v)
    (hu_R : linfNorm u ≤ R) (hv_R : linfNorm v ≤ R) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |plantF f u x - plantF f v x| ≤ plantLipLF D_f rho_f R * linfNorm (u - v) := by
  have hrho : 0 < rho_f := hf.rho_f_pos
  have hy0 : 0 ≤ R / rho_f := div_nonneg hR.1 hrho.le
  have hy1 : R / rho_f < 1 := (div_lt_one hrho).mpr hR.2
  have hsum_u := summable_volterraTerm_plant_of_linfNorm_lt hf hu (lt_of_le_of_lt hu_R hR.2) hx
  have hsum_v := summable_volterraTerm_plant_of_linfNorm_lt hf hv (lt_of_le_of_lt hv_R hR.2) hx
  rw [plantF_def, plantF_def, ← (hsum_u.hasSum.sub hsum_v.hasSum).tsum_eq]
  set C := D_f * linfNorm (u - v)
  have hmaj : Summable (fun n : ℕ ↦ C * (((n + 2 : ℕ) : ℝ) * (R / rho_f) ^ (n + 1))) :=
    (summable_deriv_geom_from_two hy0 hy1).mul_left C
  have hbd : ∀ n : ℕ,
      |volterraTerm (n + 2) (f (n + 2)) u x - volterraTerm (n + 2) (f (n + 2)) v x| ≤
        C * (((n + 2 : ℕ) : ℝ) * (R / rho_f) ^ (n + 1)) := by
    intro n
    have h1 := abs_volterraTerm_sub_le_simplexL1Norm
      (plant_integrableOn_simplex hf (n + 2) (by omega) hx) hu hv hu_R hv_R hx
    have h2 := mul_le_mul_of_nonneg_right
      (plant_simplexL1Norm_le hf (by omega : 2 ≤ n + 2) hx)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (n + 2)) (pow_nonneg hR.1 (n + 1)))
        (linfNorm_nonneg (u - v)))
    refine (h1.trans h2).trans_eq ?_
    dsimp only [C]
    change (D_f / rho_f ^ (n + 1)) * (((n + 2 : ℕ) : ℝ) * R ^ (n + 1) * linfNorm (u - v)) =
      D_f * linfNorm (u - v) * (((n + 2 : ℕ) : ℝ) * (R / rho_f) ^ (n + 1))
    rw [div_pow]
    field_simp [hrho.ne']
  refine (summable_and_abs_tsum_le hmaj hbd).2.trans_eq ?_
  rw [tsum_mul_left, tsum_deriv_geom_from_two_eq_sub_one hy0 hy1, plantLipLF_def]
  dsimp only [C]
  ring

/-- Sup-norm Lipschitz continuity $\|F[u] - F[v]\|_{L^\infty(0,1)} \le L_F(R)\,
\|u - v\|_{L^\infty(0,1)}$ on the closed ball of radius $R \in [0, \rho_f)$. -/
theorem linfNorm_plantF_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f)
    {u v : ℝ → ℝ} (hu : MemLinf01 u) (hv : MemLinf01 v)
    (hu_R : linfNorm u ≤ R) (hv_R : linfNorm v ≤ R) :
    linfNorm (plantF f u - plantF f v) ≤ plantLipLF D_f rho_f R * linfNorm (u - v) := by
  have hLF_nn : 0 ≤ plantLipLF D_f rho_f R := by
    rcases eq_or_lt_of_le hR.1 with rfl | hR_pos
    · rw [plantLipLF_def]
      simp
    · exact (plantLipLF_pos hf.D_f_pos ⟨hR_pos, hR.2⟩).le
  exact linfNorm_le_of_forall_Icc (mul_nonneg hLF_nn (linfNorm_nonneg _)) fun _ hx ↦
    abs_plantF_sub_le hf hR hu hv hu_R hv_R hx

/-- Boundary magnitude bound $|K_N[u](1)| \le B_{K_N}(R)$ for the order-$N$ truncated controller
on the closed ball of radius $R \in [0, 1 / C_K)$. -/
theorem abs_truncVolterraK_unit_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hR : R ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u : ℝ → ℝ} (hu : MemLinf01 u) (hu_R : linfNorm u ≤ R) {N : ℕ} (hN : 2 ≤ N) :
    |truncVolterraK f N u 1| ≤
      truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R := by
  have hEq : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  have hsub : N + 1 - 2 = N - 1 := Nat.sub_eq_of_eq_add (by omega)
  have hCK : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hu_lt : linfNorm u < 1 / controllerCK D_f rho_f := lt_of_le_of_lt hu_R hR.2
  have hcoef : 0 ≤ controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f :=
    div_nonneg (mul_nonneg hf.controllerDK_pos.le (Real.exp_nonneg _)) hCK.le
  rw [truncVolterraK_def, truncControllerBoundBKN_def, hEq, Finset.sum_Ico_eq_sum_range,
    Finset.sum_Ico_eq_sum_range, hsub, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 := abs_volterraTerm_unit_le_linfNorm hf hu hu_lt (Nat.le_add_right 2 k)
  have h2 : (controllerCK D_f rho_f * linfNorm u) ^ (2 + k) ≤
      (controllerCK D_f rho_f * R) ^ (2 + k) :=
    pow_le_pow_left₀ (mul_nonneg hCK.le (linfNorm_nonneg u))
      (mul_le_mul_of_nonneg_left hu_R hCK.le) (2 + k)
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 hcoef)).trans_eq ?_
  have hexp : 2 + k - 1 = k + 1 := by omega
  have hexp2 : 2 + k = (k + 1) + 1 := by omega
  rw [hexp, hexp2, pow_succ]
  field_simp [hCK.ne']

/-- Boundary Lipschitz bound $|K_N[u](1) - K_N[v](1)| \le \mathrm{Lip}_{K_N}(R)\,
\|u - v\|_{L^\infty(0,1)}$ for the order-$N$ truncated controller on the closed ball of radius
$R \in [0, 1 / C_K)$. -/
theorem abs_truncVolterraK_unit_sub_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hR : R ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    {u v : ℝ → ℝ} (hu : MemLinf01 u) (hv : MemLinf01 v)
    (hu_R : linfNorm u ≤ R) (hv_R : linfNorm v ≤ R) {N : ℕ} (hN : 2 ≤ N) :
    |truncVolterraK f N u 1 - truncVolterraK f N v 1| ≤
      truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R * linfNorm (u - v) := by
  have hEq : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  have hsub : N + 1 - 2 = N - 1 := Nat.sub_eq_of_eq_add (by omega)
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [truncVolterraK_def, truncVolterraK_def, truncControllerLipKN_def, ← Finset.sum_sub_distrib,
    hEq, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, hsub, Finset.mul_sum,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 := abs_volterraTerm_sub_le_simplexL1Norm
    (controllerKernel_integrableOn_simplex hf (2 + k) hx1) hu hv hu_R hv_R hx1
  have h2 := mul_le_mul_of_nonneg_right
    (controllerKernel_simplexL1Norm_le_const hf (Nat.le_add_right 2 k) hx1)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (2 + k)) (pow_nonneg hR.1 (2 + k - 1)))
      (linfNorm_nonneg (u - v)))
  refine (h1.trans h2).trans_eq ?_
  rw [mul_pow]
  ring

end Papers.arxiv_2607_04361
