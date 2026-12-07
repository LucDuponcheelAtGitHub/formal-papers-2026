module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang,
   "An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical
   Performance", arXiv:2610.02963, https://arxiv.org/abs/2610.02963.
   Original paper copyright (c) 2026 Yi Zhang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2610_02963.WeakAux

import Mathlib.Analysis.PSeries

/-!
# Weak Convergence and $o(1 / k^2)$ Rate of ASPPA

Formalization of Theorem A.6 from Appendix A of the paper: under
maximal monotonicity of $A$, nonempty $\mathrm{zero}(A)$, $r > 1$, $0 < c < r - 1$,
$0 < \alpha < 1$, and `AsppaBetaSummable` (Eq. (A.1)), the ASPPA iterate sequence
$\{x_k\}$ converges weakly to a point in $\mathrm{zero}(A)$ and $\lim_{k \to \infty} k^2
\|a_k\|^2 = 0$, together with a non-degenerate infinite-dimensional $\ell^2(\mathbb{N})$
normal-cone inhabitation witness.

## Main declarations

All declarations below live in namespace `Papers.arxiv_2610_02963`:

- `tendsto_toWeakSpace_asppaX_and_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable`: main
  Appendix A theorem establishing both weak convergence of $\{x_k\}$ to a point $x^* \in
  \mathrm{zero}(A)$ and $\lim_{k \to \infty} k^2 \|a_k\|^2 = 0$.
- `tendsto_toWeakSpace_asppaX_of_asppaBetaSummable`: weak convergence projection of Theorem A.6.
- `tendsto_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable`: $o(1 / k^2)$ residual rate
  projection of Theorem A.6.
- `sppaX`, `sppaZ`, `sppaA`, `sppaTildeX`, `sppaLyapunov`, `sppaX_succ_eq`, `sppaA_succ_eq`,
  `sppaZ_succ_eq_sub`, `tendsto_toWeakSpace_sppaX_and_natCast_sq_mul_norm_sppaA_sq`: original
  SPPA ($\varphi_k = k$) specialization from Remark A.7, proving weak convergence and
  $\lim_{k \to \infty} k^2 \|a_k\|^2 = 0$ unconditionally for $r > 1$ and $0 < c < r - 1$.
- `exists_infiniteDimensional_convexNormalCone_asppaBetaSummable_witness`: non-degenerate
  infinite-dimensional $\ell^2(\mathbb{N})$ witness for the normal cone of the closed unit ball
  jointly inhabiting every hypothesis of Theorem A.6.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2610.02963`):
- Proposition A.4 (Appendix A, lines 655–658): applied via
  `MonotoneOperator.IsMaximalMonotone.mem_of_tendsto_toWeakSpace_of_tendsto`.
- Theorem A.6 (Appendix A, lines 677–850; Case 1 Eq. (A.6)–(A.9) and Case 2):
  `tendsto_toWeakSpace_asppaX_and_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable`,
  `tendsto_toWeakSpace_asppaX_of_asppaBetaSummable`,
  `tendsto_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable`.
- Remark A.7 (Appendix A, lines 852–854): `sppaX`, `sppaZ`, `sppaA`,
  `tendsto_toWeakSpace_sppaX_and_natCast_sq_mul_norm_sppaA_sq`.

## Formalization Notes

None.
-/

public section

open Filter MonotoneOperator
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_02963

/-! ### Case 1 and Case 2 of Appendix A Weak Convergence and $o(1 / k^2)$ Rate -/

section ThreePoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma three_point_asppaX_sub_sq_step {r φk : ℝ} (hr : 1 < r) (hφ_ge : 1 ≤ φk)
    {xk zk xNext zNext aNext xStar : H}
    (hx_diff : r • (zk - xk) = (φk + r) • (aNext + xNext - xk))
    (hφ_diff : φk • (xNext - xk) = r • (zk - xNext) - (φk + r) • aNext)
    (hmono : 0 ≤ ⟪aNext, xNext - xStar⟫_ℝ) :
    1 / 2 * ‖xNext - xStar‖ ^ 2 ≤
      1 / 2 * ‖xk - xStar‖ ^ 2 +
        r / (φk + r) * (1 / 2 * (‖xk - zk‖ ^ 2 + ‖xNext - zNext‖ ^ 2) +
          1 / 2 * (‖xk - zk‖ ^ 2 + ‖zNext - xStar‖ ^ 2)) +
        r * (φk + r) / φk ^ 2 * (1 / 2 * (‖zk - xStar‖ ^ 2 + ‖aNext‖ ^ 2)) := by
  have hφ_pos : 0 < φk := by linarith
  have hφr_pos : 0 < φk + r := by linarith
  have hthree : 1 / 2 * ‖xNext - xStar‖ ^ 2 - 1 / 2 * ‖xk - xStar‖ ^ 2 =
      ⟪xNext - xk, xNext - xStar⟫_ℝ - 1 / 2 * ‖xNext - xk‖ ^ 2 := by
    have hsq : ‖xk - xStar‖ ^ 2 =
        ‖xNext - xStar‖ ^ 2 - 2 * ⟪xNext - xk, xNext - xStar⟫_ℝ + ‖xNext - xk‖ ^ 2 := by
      rw [show xk - xStar = (xNext - xStar) - (xNext - xk) by abel, norm_sub_sq_real,
        real_inner_comm (xNext - xStar)]
    linarith
  have hx1 : xNext - xk = (r / (φk + r)) • (zk - xk) - aNext := by
    have hinv := congrArg ((φk + r)⁻¹ • ·) hx_diff
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hφr_pos.ne', one_smul, inv_mul_eq_div] at hinv
    calc
      xNext - xk = aNext + xNext - xk - aNext := by abel
      _ = (r / (φk + r)) • (zk - xk) - aNext := by rw [← hinv]
  have hx2 : xNext - xk = (r / φk) • (zk - xNext) - ((φk + r) / φk) • aNext := by
    have hinv := congrArg (φk⁻¹ • ·) hφ_diff
    rw [smul_smul, inv_mul_cancel₀ hφ_pos.ne', one_smul, smul_sub, smul_smul, smul_smul,
      inv_mul_eq_div, inv_mul_eq_div] at hinv
    exact hinv
  have hinner1 : ⟪xNext - xk, xNext - xStar⟫_ℝ =
      r / (φk + r) * ⟪zk - xk, xNext - xStar⟫_ℝ - ⟪aNext, xNext - xStar⟫_ℝ := by
    rw [hx1, inner_sub_left, real_inner_smul_left]
  have hnorm1 : -(1 / 2 * ‖xNext - xk‖ ^ 2) =
      -(r ^ 2 / (2 * φk ^ 2)) * ‖zk - xNext‖ ^ 2 +
        r * (φk + r) / φk ^ 2 * ⟪zk - xNext, aNext⟫_ℝ -
        (φk + r) ^ 2 / (2 * φk ^ 2) * ‖aNext‖ ^ 2 := by
    rw [hx2, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    have hr0 : 0 ≤ r := by linarith
    ring
  have hsplit_inner : ⟪zk - xNext, aNext⟫_ℝ =
      ⟪zk - xStar, aNext⟫_ℝ - ⟪aNext, xNext - xStar⟫_ℝ := by
    rw [show zk - xNext = (zk - xStar) - (xNext - xStar) by abel, inner_sub_left,
      real_inner_comm (xNext - xStar)]
  have hnorm2 : -(1 / 2 * ‖xNext - xk‖ ^ 2) =
      -(r ^ 2 / (2 * φk ^ 2)) * ‖zk - xNext‖ ^ 2 +
        r * (φk + r) / φk ^ 2 * ⟪zk - xStar, aNext⟫_ℝ -
        r * (φk + r) / φk ^ 2 * ⟪aNext, xNext - xStar⟫_ℝ -
        (φk + r) ^ 2 / (2 * φk ^ 2) * ‖aNext‖ ^ 2 := by
    rw [hnorm1, hsplit_inner]; ring
  have hnonpos1 : -(1 + r * (φk + r) / φk ^ 2) * ⟪aNext, xNext - xStar⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hmono
  have hnonpos2 : -(r ^ 2 / (2 * φk ^ 2)) * ‖zk - xNext‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have hnonpos3 : -((φk + r) ^ 2 / (2 * φk ^ 2)) * ‖aNext‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have hcs1 : ⟪zk - xk, xNext - xStar⟫_ℝ ≤
      1 / 2 * (‖xk - zk‖ ^ 2 + ‖xNext - zNext‖ ^ 2) +
        1 / 2 * (‖xk - zk‖ ^ 2 + ‖zNext - xStar‖ ^ 2) := by
    have hsplit : ⟪zk - xk, xNext - xStar⟫_ℝ =
        ⟪zk - xk, xNext - zNext⟫_ℝ + ⟪zk - xk, zNext - xStar⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hsq1 : 0 ≤ ‖(zk - xk) - (xNext - zNext)‖ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ‖(zk - xk) - (zNext - xStar)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_sub_rev zk xk] at hsq1 hsq2
    linarith
  have hcs2 : ⟪zk - xStar, aNext⟫_ℝ ≤ 1 / 2 * (‖zk - xStar‖ ^ 2 + ‖aNext‖ ^ 2) := by
    have hsq : 0 ≤ ‖(zk - xStar) - aNext‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith
  have hmul1 : r / (φk + r) * ⟪zk - xk, xNext - xStar⟫_ℝ ≤
      r / (φk + r) * (1 / 2 * (‖xk - zk‖ ^ 2 + ‖xNext - zNext‖ ^ 2) +
        1 / 2 * (‖xk - zk‖ ^ 2 + ‖zNext - xStar‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs1 (by positivity)
  have hmul2 : r * (φk + r) / φk ^ 2 * ⟪zk - xStar, aNext⟫_ℝ ≤
      r * (φk + r) / φk ^ 2 * (1 / 2 * (‖zk - xStar‖ ^ 2 + ‖aNext‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs2 (by positivity)
  linarith [show -(1 + r * (φk + r) / φk ^ 2) * ⟪aNext, xNext - xStar⟫_ℝ =
      -⟪aNext, xNext - xStar⟫_ℝ - r * (φk + r) / φk ^ 2 * ⟪aNext, xNext - xStar⟫_ℝ by ring]

end ThreePoint

section Cases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma mem_zeroSet_of_schedule_subseq_tendsto_toWeakSpace {A : H → Set H}
    (hA : IsMaximalMonotone A) {x a : ℕ → H} (ha_tendsto : Tendsto a atTop (𝓝 0))
    (ha_mem : ∀ k : ℕ, 1 ≤ k → a k ∈ A (x k)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : H}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z))) :
    z ∈ zeroSet A := by
  have ha0 : Tendsto (fun k ↦ a (φ (k + 1))) atTop (𝓝 0) :=
    ha_tendsto.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ (k + 1)))) atTop
      (𝓝 (toWeakSpace ℝ H z)) := hlim.comp (tendsto_add_atTop_nat 1)
  have hmem : ∀ k : ℕ, a (φ (k + 1)) ∈ A (x (φ (k + 1))) :=
    fun k ↦ ha_mem (φ (k + 1)) (Nat.one_le_iff_ne_zero.mpr (by
      have hpos : 0 < φ (k + 1) := (Nat.zero_le (φ 0)).trans_lt (hφ (Nat.succ_pos k))
      omega))
  exact mem_zeroSet_iff.mpr (hA.mem_of_tendsto_toWeakSpace_of_tendsto hx_weak ha0 hmem)

private lemma mem_zeroSet_of_subseq_tendsto_toWeakSpace {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x₀ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : H}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (asppaX A r c α x₀ (φ k))) atTop
      (𝓝 (toWeakSpace ℝ H z))) :
    z ∈ zeroSet A :=
  mem_zeroSet_of_schedule_subseq_tendsto_toWeakSpace hA
    (tendsto_asppaA_zero hA hzero hr hc0 hcr hα0 hα1 x₀)
    (fun _ hk ↦ asppaA_mem_apply hA r c α x₀ hk) hφ hlim

private lemma case1_weak_and_rate {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀)
    (hactive : ∀ m : ℕ, asppaHalted A r c α x₀ m = false)
    (hsum_inv : Summable (fun k : ℕ ↦ 1 / asppaPhi A r c α x₀ (k + 1))) :
    (∃ xStar ∈ zeroSet A,
        Tendsto (fun k ↦ toWeakSpace ℝ H (asppaX A r c α x₀ k)) atTop
          (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨x₀Star, hx₀Star⟩ := id hzero
  have hrate : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) atTop (𝓝 0) := by
    have hdiv := tendsto_natCast_div_asppaPhi_zero_of_summable hA hr hc0 hcr hα1 x₀ hsum_inv
    set Ca : ℝ := r ^ 2 * (r - 1) ^ 2 * ‖x₀ - x₀Star‖ ^ 2 / (c * (r - 1 - c))
    have hupper : Tendsto (fun k : ℕ ↦ Ca * ((k : ℝ) / asppaPhi A r c α x₀ k) ^ 2) atTop
        (𝓝 0) := by
      simpa using (hdiv.pow 2).const_mul Ca
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity)
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_) hupper
    have hφ_pos : 0 < asppaPhi A r c α x₀ k := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
    have hbound := asppaPhi_sq_mul_norm_asppaA_sq_le hA hr hc0 hcr hα0.le hα1 x₀ hx₀Star k
    have heq : (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2 =
        ((k : ℝ) / asppaPhi A r c α x₀ k) ^ 2 *
          (asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) := by
      have hne : asppaPhi A r c α x₀ k ≠ 0 := hφ_pos.ne'
      field_simp
    rw [heq, mul_comm Ca]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
  obtain ⟨lxz, -, hxz_lim⟩ := exists_tendsto_norm_asppaX_sub_asppaZ_sq hA ⟨x₀Star, hx₀Star⟩
    hr hc0 hcr hα0 hα1 x₀ hbeta hactive
  obtain ⟨B₁, hB₁⟩ := hxz_lim.bddAbove_range
  have hB₁_nn : 0 ≤ B₁ := (sq_nonneg _).trans (hB₁ (Set.mem_range_self 0))
  have hnorm_lim : ∀ xStar ∈ zeroSet A,
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖asppaX A r c α x₀ k - xStar‖) atTop (𝓝 l) := by
    intro xStar hxStar
    set B₂ : ℝ := (r - 1) / (r - 1 - c) * ‖x₀ - xStar‖ ^ 2
    have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
    have hB₂_nn : 0 ≤ B₂ := by positivity
    set Ca : ℝ := r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c))
    have hCa_nn : 0 ≤ Ca := by positivity
    set D : ℝ := r * (3 * B₁ + B₂) / 2 + r * (1 + r) * (B₂ + Ca) / 2
    have hD_nn : 0 ≤ D := by positivity
    let a : ℕ → ℝ := fun k ↦ 1 / 2 * ‖asppaX A r c α x₀ k - xStar‖ ^ 2
    let d : ℕ → ℝ := fun k ↦ D * (1 / asppaPhi A r c α x₀ k)
    have hrec : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ a k - 0 + d k := fun k hk ↦ by
      have hφ_ge : 1 ≤ asppaPhi A r c α x₀ k := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact h1.trans (natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k)
      have hφ_pos : 0 < asppaPhi A r c α x₀ k := by linarith
      have hφr_pos : 0 < asppaPhi A r c α x₀ k + r := by linarith
      have hmono : 0 ≤ ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ := by
        have hm := hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (Nat.succ_pos k))
          (mem_zeroSet_iff.mp hxStar)
        rwa [sub_zero, real_inner_comm] at hm
      have hstep := three_point_asppaX_sub_sq_step (zNext := asppaZ A r c α x₀ (k + 1)) hr hφ_ge
        (r_smul_asppaZ_sub_asppaX (hactive k) hφr_pos.ne')
        (asppaPhi_smul_asppaX_succ_sub (hactive k) hφr_pos.ne') hmono
      have hxk_zk : ‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 ≤ B₁ :=
        hB₁ (Set.mem_range_self k)
      have hxNext_zNext : ‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2 ≤ B₁ :=
        hB₁ (Set.mem_range_self (k + 1))
      have hzk_xStar : ‖asppaZ A r c α x₀ k - xStar‖ ^ 2 ≤ B₂ :=
        norm_asppaZ_sub_sq_le hA hr hc0 hcr hα0.le hα1 x₀ hxStar k
      have hzNext_xStar : ‖asppaZ A r c α x₀ (k + 1) - xStar‖ ^ 2 ≤ B₂ :=
        norm_asppaZ_sub_sq_le hA hr hc0 hcr hα0.le hα1 x₀ hxStar (k + 1)
      have haNext_le : ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 ≤ Ca := by
        have h1 := asppaPhi_sq_mul_norm_asppaA_sq_le hA hr hc0 hcr hα0.le hα1 x₀ hxStar (k + 1)
        have hφNext_ge : 1 ≤ asppaPhi A r c α x₀ (k + 1) := by
          linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k]
        have hsq_ge : 1 ≤ asppaPhi A r c α x₀ (k + 1) ^ 2 := by nlinarith
        have hmul_sq : 1 * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 ≤
            asppaPhi A r c α x₀ (k + 1) ^ 2 * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
        linarith
      have hdiv1 : r / (asppaPhi A r c α x₀ k + r) ≤ r * (1 / asppaPhi A r c α x₀ k) := by
        rw [mul_one_div, div_le_div_iff₀ hφr_pos hφ_pos]
        linarith [mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ r)]
      have hdiv2 : r * (asppaPhi A r c α x₀ k + r) / asppaPhi A r c α x₀ k ^ 2 ≤
          r * (1 + r) * (1 / asppaPhi A r c α x₀ k) := by
        have hr_le : r ≤ r * asppaPhi A r c α x₀ k := by
          simpa using mul_le_mul_of_nonneg_left hφ_ge (by linarith : 0 ≤ r)
        have hlin : asppaPhi A r c α x₀ k + r ≤ (1 + r) * asppaPhi A r c α x₀ k := by linarith
        have hnum : r * (asppaPhi A r c α x₀ k + r) ≤ r * ((1 + r) * asppaPhi A r c α x₀ k) :=
          mul_le_mul_of_nonneg_left hlin (by linarith)
        have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (asppaPhi A r c α x₀ k))
        refine hdiv.trans_eq ?_
        have hφ_ne : asppaPhi A r c α x₀ k ≠ 0 := hφ_pos.ne'
        field_simp
      have hterm1 : r / (asppaPhi A r c α x₀ k + r) *
          (1 / 2 * (‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 +
            ‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2) +
           1 / 2 * (‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 +
            ‖asppaZ A r c α x₀ (k + 1) - xStar‖ ^ 2)) ≤
          r * (3 * B₁ + B₂) / 2 * (1 / asppaPhi A r c α x₀ k) := by
        have hsum_le :
            1 / 2 * (‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 +
              ‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2) +
            1 / 2 * (‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 +
              ‖asppaZ A r c α x₀ (k + 1) - xStar‖ ^ 2) ≤ (3 * B₁ + B₂) / 2 := by
          linarith
        have hsum_nn :
            0 ≤ 1 / 2 * (‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 +
              ‖asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ (k + 1)‖ ^ 2) +
            1 / 2 * (‖asppaX A r c α x₀ k - asppaZ A r c α x₀ k‖ ^ 2 +
              ‖asppaZ A r c α x₀ (k + 1) - xStar‖ ^ 2) := by
          positivity
        have hr_nn : 0 ≤ r * (1 / asppaPhi A r c α x₀ k) := by positivity
        exact (mul_le_mul hdiv1 hsum_le hsum_nn hr_nn).trans_eq (by ring)
      have hterm2 : r * (asppaPhi A r c α x₀ k + r) / asppaPhi A r c α x₀ k ^ 2 *
          (1 / 2 * (‖asppaZ A r c α x₀ k - xStar‖ ^ 2 + ‖asppaA A r c α x₀ (k + 1)‖ ^ 2)) ≤
          r * (1 + r) * (B₂ + Ca) / 2 * (1 / asppaPhi A r c α x₀ k) := by
        have hsum_le :
            1 / 2 * (‖asppaZ A r c α x₀ k - xStar‖ ^ 2 + ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) ≤
              (B₂ + Ca) / 2 := by
          linarith
        have hsum_nn :
            0 ≤ 1 / 2 * (‖asppaZ A r c α x₀ k - xStar‖ ^ 2 + ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) := by
          positivity
        have hr_nn : 0 ≤ r * (1 + r) * (1 / asppaPhi A r c α x₀ k) := by positivity
        exact (mul_le_mul hdiv2 hsum_le hsum_nn hr_nn).trans_eq (by ring)
      have hD_mul : d k =
          r * (3 * B₁ + B₂) / 2 * (1 / asppaPhi A r c α x₀ k) +
            r * (1 + r) * (B₂ + Ca) / 2 * (1 / asppaPhi A r c α x₀ k) := by
        dsimp only [d, D]
        ring
      dsimp only [a]
      linarith
    have hd_sum : Summable (fun k : ℕ ↦ d (k + 1)) := hsum_inv.mul_left D
    obtain ⟨-, l, hl⟩ := quasi_fejer_summable_and_tendsto (a := a) (b := fun _ ↦ (0 : ℝ)) (d := d)
      ⟨0, by rintro _ ⟨k, -, rfl⟩; positivity⟩ (fun _ _ ↦ le_rfl)
      (fun k hk ↦ by
        have hφ := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
        dsimp only [d]; positivity)
      hd_sum hrec
    refine ⟨Real.sqrt (2 * l), ?_⟩
    have hsq : Tendsto (fun k : ℕ ↦ ‖asppaX A r c α x₀ k - xStar‖ ^ 2) atTop (𝓝 (2 * l)) :=
      (hl.const_mul 2).congr fun k ↦ by dsimp only [a]; ring
    have hsqrt := (Real.continuous_sqrt.tendsto (2 * l)).comp hsq
    exact hsqrt.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      exact Real.sqrt_sq (norm_nonneg _)
  obtain ⟨xStar, ⟨hxStar, hx_weak⟩, -⟩ :=
    opial_weak_convergence hzero hnorm_lim fun φ hφ z hlim ↦
      mem_zeroSet_of_subseq_tendsto_toWeakSpace hA hzero hr hc0 hcr hα0.le hα1 x₀ hφ hlim
  exact ⟨⟨xStar, hxStar, hx_weak⟩, hrate⟩

private lemma case2_schedule_weak_and_rate {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    {φ : ℕ → ℝ} {x z a : ℕ → H}
    (hφ_ge : ∀ k : ℕ, (k : ℝ) ≤ φ k)
    (hφ_step : ∀ k : ℕ, φ k + 1 ≤ φ (k + 1))
    (ha_mem : ∀ k : ℕ, 1 ≤ k → a k ∈ A (x k))
    (hx_eq : ∀ k : ℕ, 1 ≤ k →
      x k = ((φ k + r) / φ k) • x (k + 1) - (r / φ k) • z k + ((φ k + r) / φ k) • a (k + 1))
    (hz_eq : ∀ k : ℕ, z (k + 1) = z k - (c * (φ (k + 1) - φ k) / r) • a (k + 1))
    (hbeta : BetaSummable φ a)
    (hsum_alpha : Summable (fun k : ℕ ↦ (φ (k + 1) - φ k) * φ k * ‖a (k + 1)‖ ^ 2))
    (ha_tendsto : Tendsto a atTop (𝓝 0))
    (hphi_sq_a_bound : ∀ xStar ∈ zeroSet A, ∃ C : ℝ, ∀ k : ℕ, φ k ^ 2 * ‖a k‖ ^ 2 ≤ C)
    (hE_tendsto : ∀ xStar ∈ zeroSet A, ∃ lE : ℝ, Tendsto (fun k : ℕ ↦
      (φ k + r) * φ k / (2 * r ^ 2) * ‖a k‖ ^ 2 +
        φ k / r * ⟪a k, x k - z k⟫_ℝ +
        (r - 1) / (2 * c) * ‖z k - xStar‖ ^ 2) atTop (𝓝 lE))
    (hnotsum : ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1))) :
    (∃ xStar ∈ zeroSet A,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖a k‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨x₀Star, hx₀Star⟩ := id hzero
  have hφ_nn : ∀ k : ℕ, 0 ≤ φ k := fun k ↦ (Nat.cast_nonneg k).trans (hφ_ge k)
  have hφ_pos : ∀ k : ℕ, 1 ≤ k → 0 < φ k := fun k hk ↦ by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hφ_ge k]
  obtain ⟨lxz, hlxz_nn, hxz_lim⟩ := exists_tendsto_norm_diff_sq_of_schedule hA hzero hr hc0 hcr
    hφ_ge hφ_step ha_mem hx_eq hz_eq hbeta hsum_alpha
  have hlxz_zero : lxz = 0 := by
    by_contra hne
    have hpos : 0 < lxz := lt_of_le_of_ne hlxz_nn (Ne.symm hne)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hxz_lim.eventually (lt_mem_nhds (half_lt_self hpos)))
    have hxz_sum := (step1_auxG_of_schedule hA hr hc0 hcr hx₀Star
      hφ_ge hφ_step ha_mem hx_eq hz_eq hbeta).1
    have hsum_shift : Summable (fun k : ℕ ↦
        (2 / lxz) * (‖x (k + 2) - z (k + 2)‖ ^ 2 / φ (k + 1))) :=
      ((summable_nat_add_iff 1).mpr hxz_sum).mul_left (2 / lxz)
    have hinv_tail : Summable (fun k : ℕ ↦ 1 / φ (k + K + 1)) := by
      refine ((summable_nat_add_iff K).mpr hsum_shift).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      · have hφ := hφ_pos (k + K + 1) (Nat.succ_pos (k + K))
        positivity
      · have hk_ge : K ≤ k + K + 2 := by omega
        have hlt := hK (k + K + 2) hk_ge
        have hφ := hφ_pos (k + K + 1) (Nat.succ_pos (k + K))
        have hdiv : lxz / 2 / φ (k + K + 1) ≤
            ‖x (k + K + 2) - z (k + K + 2)‖ ^ 2 / φ (k + K + 1) :=
          div_le_div_of_nonneg_right hlt.le hφ.le
        have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 2 / lxz by positivity)
        have hlxz_ne : lxz ≠ 0 := hpos.ne'
        have hsimp : 2 / lxz * (lxz / 2 / φ (k + K + 1)) = 1 / φ (k + K + 1) := by field_simp
        rwa [hsimp, show k + K + 1 + 1 = k + K + 2 by omega] at hmul
    exact hnotsum ((summable_nat_add_iff K).mp hinv_tail)
  rw [hlxz_zero] at hxz_lim
  have hxz_norm : Tendsto (fun k : ℕ ↦ ‖x k - z k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hxz_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      exact Real.sqrt_sq (norm_nonneg _)
  have hxz_diff : Tendsto (fun k : ℕ ↦ x k - z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hxz_norm
  have hxz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k - z k)) atTop (𝓝 0) := by
    have hcont := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hxz_diff
    rw [map_zero] at hcont
    exact hcont
  have hz_norm_lim : ∀ xStar ∈ zeroSet A,
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖z k - xStar‖) atTop (𝓝 l) := by
    intro xStar hxStar
    obtain ⟨lz, -, hlz⟩ := exists_tendsto_norm_sub_sq_of_schedule hA hr hc0 hcr hxStar
      hφ_ge hφ_step ha_mem hx_eq hz_eq hbeta hsum_alpha
    refine ⟨Real.sqrt lz, ?_⟩
    have hsqrt := (Real.continuous_sqrt.tendsto lz).comp hlz
    exact hsqrt.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      exact Real.sqrt_sq (norm_nonneg _)
  have hz_cluster : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ w : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (z (ψ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
        w ∈ zeroSet A := by
    intro ψ hψ w hz_lim
    have hx_sub : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop
        (𝓝 (toWeakSpace ℝ H w)) := by
      have hadd := hz_lim.add (hxz_weak.comp hψ.tendsto_atTop)
      rw [add_zero] at hadd
      refine hadd.congr fun k ↦ ?_
      change toWeakSpace ℝ H (z (ψ k)) + toWeakSpace ℝ H (x (ψ k) - z (ψ k)) =
        toWeakSpace ℝ H (x (ψ k))
      rw [← map_add, add_sub_cancel]
    exact mem_zeroSet_of_schedule_subseq_tendsto_toWeakSpace hA ha_tendsto ha_mem hψ hx_sub
  obtain ⟨zStar, ⟨hzStar, hz_weak⟩, -⟩ := opial_weak_convergence hzero hz_norm_lim hz_cluster
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
    have hadd := hz_weak.add hxz_weak
    rw [add_zero] at hadd
    refine hadd.congr fun k ↦ ?_
    rw [← map_add, add_sub_cancel]
  obtain ⟨lE, hlE⟩ := hE_tendsto x₀Star hx₀Star
  obtain ⟨lz, -, hlz⟩ := exists_tendsto_norm_sub_sq_of_schedule hA hr hc0 hcr hx₀Star
    hφ_ge hφ_step ha_mem hx_eq hz_eq hbeta hsum_alpha
  obtain ⟨Ca, hCa⟩ := hphi_sq_a_bound x₀Star hx₀Star
  have hCa_nn : 0 ≤ Ca := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hCa 0)
  have hcross_sq : Tendsto (fun k : ℕ ↦ (φ k / r * ⟪a k, x k - z k⟫_ℝ) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ Ca / r ^ 2 * ‖x k - z k‖ ^ 2) atTop (𝓝 0) := by
      simpa using hxz_lim.const_mul (Ca / r ^ 2)
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hupper
    have hcs := abs_real_inner_le_norm (a k) (x k - z k)
    have hφk_nn : 0 ≤ φ k := hφ_nn k
    have hr_pos : 0 < r := by linarith
    have habs : |φ k / r * ⟪a k, x k - z k⟫_ℝ| ≤ (φ k * ‖a k‖) / r * ‖x k - z k‖ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hφk_nn hr_pos.le)]
      calc
        φ k / r * |⟪a k, x k - z k⟫_ℝ|
          ≤ φ k / r * (‖a k‖ * ‖x k - z k‖) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg hφk_nn hr_pos.le)
        _ = (φ k * ‖a k‖) / r * ‖x k - z k‖ := by ring
    have hsq_le := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq_le
    have hbound := hCa k
    have hprod_sq : ((φ k * ‖a k‖) / r * ‖x k - z k‖) ^ 2 ≤ Ca / r ^ 2 * ‖x k - z k‖ ^ 2 := by
      have hr2_pos : 0 < r ^ 2 := by positivity
      have hdiv_le : φ k ^ 2 * ‖a k‖ ^ 2 / r ^ 2 ≤ Ca / r ^ 2 :=
        div_le_div_of_nonneg_right hbound hr2_pos.le
      have hmul_le := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg ‖x k - z k‖)
      linarith [show ((φ k * ‖a k‖) / r * ‖x k - z k‖) ^ 2 =
        φ k ^ 2 * ‖a k‖ ^ 2 / r ^ 2 * ‖x k - z k‖ ^ 2 by ring]
    exact hsq_le.trans hprod_sq
  have hcross_zero : Tendsto (fun k : ℕ ↦ φ k / r * ⟪a k, x k - z k⟫_ℝ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hcross_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  set L : ℝ := 2 * r ^ 2 * (lE - (r - 1) / (2 * c) * lz)
  have hfirst_lim : Tendsto (fun k : ℕ ↦ (φ k + r) * φ k * ‖a k‖ ^ 2) atTop (𝓝 L) := by
    have hdiff :=
      ((hlE.sub hcross_zero).sub (hlz.const_mul ((r - 1) / (2 * c)))).const_mul (2 * r ^ 2)
    rw [sub_zero] at hdiff
    refine hdiff.congr fun k ↦ ?_
    have hr0 : r ≠ 0 := by linarith
    field_simp
    ring
  have hinv_phi : Tendsto (fun k : ℕ ↦ (φ k)⁻¹) atTop (𝓝 0) :=
    squeeze_zero'
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ inv_nonneg.mpr (hφ_pos k hk).le)
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        exact inv_anti₀ hk_pos (hφ_ge k))
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hratio_lim : Tendsto (fun k : ℕ ↦ 1 + r * (φ k)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_phi)
  have hphi_sq_a_lim : Tendsto (fun k : ℕ ↦ φ k ^ 2 * ‖a k‖ ^ 2) atTop (𝓝 L) := by
    have hdiv := hfirst_lim.div hratio_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
    have hφk_pos := hφ_pos k hk
    have hφk : φ k ≠ 0 := hφk_pos.ne'
    have hφr : φ k + r ≠ 0 := by linarith
    have hadd : 1 + r * (φ k)⁻¹ = (φ k + r) / φ k := by field_simp
    dsimp only [Pi.div_apply]
    rw [hadd]
    field_simp
  have hL_zero : L = 0 := by
    have hL_nn : 0 ≤ L := ge_of_tendsto' hphi_sq_a_lim fun _ ↦ by positivity
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((hphi_sq_a_lim.comp (tendsto_add_atTop_nat 1)).eventually
        (lt_mem_nhds (half_lt_self hL_pos)))
    have hsum_beta := (betaSummable_iff φ a).mp hbeta
    have hsum_both := (hsum_alpha.add hsum_beta).mul_left (18 / L)
    have hinv_tail : Summable (fun k : ℕ ↦ 1 / φ (k + max K 1 + 1)) := by
      refine ((summable_nat_add_iff (max K 1 + 1)).mpr hsum_both).of_nonneg_of_le
        (fun k ↦ by
          have hφ := hφ_pos (k + max K 1 + 1) (Nat.succ_pos (k + max K 1))
          positivity)
        fun k ↦ ?_
      set m : ℕ := k + max K 1 + 1
      have hm_K : K ≤ m := by omega
      have hm_1 : 1 ≤ m := by omega
      have hφ_ge1 : 1 ≤ φ m := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_1
        exact h1.trans (hφ_ge m)
      have hφm_pos : 0 < φ m := by linarith
      have hstep : 1 ≤ φ (m + 1) - φ m := by linarith [hφ_step m]
      have hL2 : L / 2 ≤ φ (m + 1) ^ 2 * ‖a (m + 1)‖ ^ 2 := (hK m hm_K).le
      have hcore : L / 18 * (1 / φ m) ≤
          (φ (m + 1) - φ m) * φ m * ‖a (m + 1)‖ ^ 2 +
          (φ (m + 1) - φ m - 1) ^ 2 * φ m * ‖a (m + 1)‖ ^ 2 := by
        by_cases h3 : φ (m + 1) ≤ 3 * φ m
        · have hsq_le : φ (m + 1) ^ 2 ≤ 9 * φ m ^ 2 := by
            have hφNext_nn : 0 ≤ φ (m + 1) := by linarith
            nlinarith
          have h1 : L / 18 ≤ φ m ^ 2 * ‖a (m + 1)‖ ^ 2 := by nlinarith [sq_nonneg ‖a (m + 1)‖]
          have h2 : L / 18 * (1 / φ m) ≤ φ m * ‖a (m + 1)‖ ^ 2 := by
            have hdiv := div_le_div_of_nonneg_right h1 hφm_pos.le
            have hφ_ne : φ m ≠ 0 := hφm_pos.ne'
            have hid : φ m ^ 2 * ‖a (m + 1)‖ ^ 2 / φ m = φ m * ‖a (m + 1)‖ ^ 2 := by field_simp
            linarith [show L / 18 * (1 / φ m) = L / 18 / φ m by ring]
          have h3' : φ m * ‖a (m + 1)‖ ^ 2 ≤ (φ (m + 1) - φ m) * φ m * ‖a (m + 1)‖ ^ 2 := by
            nlinarith [sq_nonneg ‖a (m + 1)‖]
          have h4_nn : 0 ≤ (φ (m + 1) - φ m - 1) ^ 2 * φ m * ‖a (m + 1)‖ ^ 2 := by positivity
          linarith
        · push Not at h3
          have hlin : φ (m + 1) ≤ 3 * (φ (m + 1) - φ m - 1) := by linarith
          have hsq_le : φ (m + 1) ^ 2 ≤ 9 * (φ (m + 1) - φ m - 1) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ φ (m + 1) by linarith]
          have hinv_le : 1 / φ m ≤ φ m := by
            rw [div_le_iff₀ hφm_pos]
            nlinarith
          have hmul1 : L / 18 ≤ (φ (m + 1) - φ m - 1) ^ 2 * ‖a (m + 1)‖ ^ 2 := by
            nlinarith [sq_nonneg ‖a (m + 1)‖]
          have hmul2 : L / 18 * (1 / φ m) ≤ L / 18 * φ m :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
          have hmul3 : L / 18 * φ m ≤ (φ (m + 1) - φ m - 1) ^ 2 * φ m * ‖a (m + 1)‖ ^ 2 := by
            nlinarith
          have h1_nn : 0 ≤ (φ (m + 1) - φ m) * φ m * ‖a (m + 1)‖ ^ 2 := by positivity
          linarith
      have hmul_L := mul_le_mul_of_nonneg_left hcore (show (0 : ℝ) ≤ 18 / L by positivity)
      have hL_ne : L ≠ 0 := hL_pos.ne'
      have hsimp : 18 / L * (L / 18 * (1 / φ m)) = 1 / φ m := by field_simp
      rw [hsimp] at hmul_L
      exact hmul_L
    exact hnotsum ((summable_nat_add_iff (max K 1)).mp hinv_tail)
  rw [hL_zero] at hphi_sq_a_lim
  have hrate : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖a k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by
      have hk_le : (k : ℝ) ≤ φ k := hφ_ge k
      have hk_sq : (k : ℝ) ^ 2 ≤ φ k ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)) hphi_sq_a_lim
  exact ⟨⟨zStar, hzStar, hx_weak⟩, hrate⟩

private lemma case2_weak_and_rate {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀)
    (hactive : ∀ m : ℕ, asppaHalted A r c α x₀ m = false)
    (hnotsum : ¬ Summable (fun k : ℕ ↦ 1 / asppaPhi A r c α x₀ (k + 1))) :
    (∃ xStar ∈ zeroSet A,
        Tendsto (fun k ↦ toWeakSpace ℝ H (asppaX A r c α x₀ k)) atTop
          (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) atTop (𝓝 0) :=
  case2_schedule_weak_and_rate hA hzero hr hc0 hcr
    (natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀)
    (asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀)
    (fun _ hk ↦ asppaA_mem_apply hA r c α x₀ hk)
    (fun k hk ↦ by
      have hφ_pos := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
      have hφr_pos : 0 < asppaPhi A r c α x₀ k + r := by linarith
      exact asppaX_eq_of_halted_eq_false (hactive k) hφ_pos.ne' hφr_pos.ne')
    (asppaZ_succ_eq A r c α x₀) hbeta
    (summable_sub_asppaPhi_mul_norm_asppaA_succ_sq hA hzero hr hc0 hcr hα0 hα1 x₀)
    (tendsto_asppaA_zero hA hzero hr hc0 hcr hα0.le hα1 x₀)
    (fun xStar hxStar ↦ ⟨r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c)),
      fun k ↦ asppaPhi_sq_mul_norm_asppaA_sq_le hA hr hc0 hcr hα0.le hα1 x₀ hxStar k⟩)
    (fun xStar hxStar ↦ by
      obtain ⟨lE, -, hlE⟩ := exists_tendsto_asppaLyapunov hA hr hc0 hcr hα0.le hα1 x₀ hxStar
      refine ⟨lE, hlE.congr fun k ↦ ?_⟩
      rw [asppaLyapunov_def])
    hnotsum

end Cases

/-! ### Main Appendix A Theorem -/

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak convergence and $o(1 / k^2)$ residual rate for ASPPA: if $A$ is maximally monotone on a
real Hilbert space with $\mathrm{zero}(A)$ nonempty, $r > 1$, $0 < c < r - 1$, $0 < \alpha < 1$,
and `AsppaBetaSummable A r c α x₀` holds, then $\{x_k\}$ converges weakly to a point
$x^* \in \mathrm{zero}(A)$ and $\lim_{k \to \infty} k^2 \|a_k\|^2 = 0$. -/
theorem tendsto_toWeakSpace_asppaX_and_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzero : (zeroSet A).Nonempty)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 < α) (hα1 : α < 1)
    (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀) :
    (∃ xStar ∈ zeroSet A,
        Tendsto (fun k ↦ toWeakSpace ℝ H (asppaX A r c α x₀ k)) atTop
          (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) atTop (𝓝 0) := by
  by_cases hhalt : ∃ K : ℕ, asppaHalted A r c α x₀ K = true
  · obtain ⟨K, hK⟩ := hhalt
    refine ⟨⟨asppaX A r c α x₀ K, asppaX_mem_zeroSet_of_halted_eq_true hA hK, ?_⟩, ?_⟩
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩)
      dsimp only
      rw [asppaX_eq_of_halted_eq_true_of_le hK hm]
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩)
      dsimp only
      rw [asppaA_eq_zero_of_halted_eq_true_of_le hK hm]
      simp
  · push Not at hhalt
    have hactive : ∀ m : ℕ, asppaHalted A r c α x₀ m = false := fun m ↦
      Bool.eq_false_iff.mpr (hhalt m)
    by_cases hsum : Summable (fun k : ℕ ↦ 1 / asppaPhi A r c α x₀ (k + 1))
    · exact case1_weak_and_rate hA hzero hr hc0 hcr hα0 hα1 x₀ hbeta hactive hsum
    · exact case2_weak_and_rate hA hzero hr hc0 hcr hα0 hα1 x₀ hbeta hactive hsum

/-- Weak convergence of the ASPPA iterate sequence $\{x_k\}$ to a zero of $A$ under
`AsppaBetaSummable` and $\alpha \in (0, 1)$. -/
theorem tendsto_toWeakSpace_asppaX_of_asppaBetaSummable
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzero : (zeroSet A).Nonempty)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 < α) (hα1 : α < 1)
    (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀) :
    ∃ xStar ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (asppaX A r c α x₀ k)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) :=
  (tendsto_toWeakSpace_asppaX_and_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable
    hA hzero hr hc0 hcr hα0 hα1 x₀ hbeta).1

/-- Full $o(1 / k^2)$ residual convergence $\lim_{k \to \infty} k^2 \|a_k\|^2 = 0$ for ASPPA
under `AsppaBetaSummable` and $\alpha \in (0, 1)$. -/
theorem tendsto_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzero : (zeroSet A).Nonempty)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 < α) (hα1 : α < 1)
    (x₀ : H) (hbeta : AsppaBetaSummable A r c α x₀) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) atTop (𝓝 0) :=
  (tendsto_toWeakSpace_asppaX_and_natCast_sq_mul_norm_asppaA_sq_of_asppaBetaSummable
    hA hzero hr hc0 hcr hα0 hα1 x₀ hbeta).2

end MainTheorem

/-! ### Original SPPA ($\varphi_k = k$) Weak Convergence and $o(1 / k^2)$ Rate (Remark A.7) -/

section SPPA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def sppaIter (A : H → Set H) (r c : ℝ) (x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, x₀, 0)
  | k + 1 =>
    let s := sppaIter A r c x₀ k
    let tildeX : H := ((k : ℝ) / ((k : ℝ) + r)) • s.1 + (r / ((k : ℝ) + r)) • s.2.1
    let xNext : H := resolvent A 1 tildeX
    let aNext : H := tildeX - xNext
    let zNext : H := s.2.1 - (c / r) • aNext
    (xNext, zNext, aNext)

/-- Primary iterate sequence $x_k$ of the original Symplectic Proximal Point Algorithm (SPPA,
$\varphi_k = k$). -/
noncomputable def sppaX (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) : H :=
  (sppaIter A r c x₀ k).1

/-- Auxiliary sequence $z_k$ of the original SPPA ($\varphi_k = k$) starting from
$z_0 = x_0$. -/
noncomputable def sppaZ (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) : H :=
  (sppaIter A r c x₀ k).2.1

/-- Residual sequence $a_k$ of the original SPPA ($\varphi_k = k$) starting from $a_0 = 0$. -/
noncomputable def sppaA (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) : H :=
  (sppaIter A r c x₀ k).2.2

/-- Extrapolated proximal input $\tilde{x}_{k+1} = \frac{k}{k + r} x_k + \frac{r}{k + r} z_k$
for the original SPPA ($\varphi_k = k$). -/
@[expose] noncomputable def sppaTildeX (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) : H :=
  ((k : ℝ) / ((k : ℝ) + r)) • sppaX A r c x₀ k +
    (r / ((k : ℝ) + r)) • sppaZ A r c x₀ k

/-- Discrete Lyapunov energy $\mathcal{E}(k)$ for the original SPPA ($\varphi_k = k$). -/
@[expose] noncomputable def sppaLyapunov (A : H → Set H) (r c : ℝ) (x₀ xStar : H) (k : ℕ) : ℝ :=
  ((k : ℝ) + r) * (k : ℝ) / (2 * r ^ 2) * ‖sppaA A r c x₀ k‖ ^ 2 +
    (k : ℝ) / r * ⟪sppaA A r c x₀ k, sppaX A r c x₀ k - sppaZ A r c x₀ k⟫_ℝ +
    (r - 1) / (2 * c) * ‖sppaZ A r c x₀ k - xStar‖ ^ 2

/-- Initial value $x_0$ of `sppaX` at $k = 0$. -/
@[simp, grind =]
theorem sppaX_zero (A : H → Set H) (r c : ℝ) (x₀ : H) : sppaX A r c x₀ 0 = x₀ := by
  simp [sppaX, sppaIter]

/-- Initial value $z_0 = x_0$ of `sppaZ` at $k = 0$. -/
@[simp, grind =]
theorem sppaZ_zero (A : H → Set H) (r c : ℝ) (x₀ : H) : sppaZ A r c x₀ 0 = x₀ := by
  simp [sppaZ, sppaIter]

/-- Initial value $a_0 = 0$ of `sppaA` at $k = 0$. -/
@[simp, grind =]
theorem sppaA_zero (A : H → Set H) (r c : ℝ) (x₀ : H) : sppaA A r c x₀ 0 = 0 := by
  simp [sppaA, sppaIter]

/-- Step $(k + 1)$ proximal update $x_{k+1} = J_A(\tilde{x}_{k+1})$ of the original SPPA. -/
theorem sppaX_succ_eq (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) :
    sppaX A r c x₀ (k + 1) = resolvent A 1 (sppaTildeX A r c x₀ k) := by
  simp [sppaX, sppaZ, sppaIter, sppaTildeX]

/-- Step $(k + 1)$ residual equation $a_{k+1} = \tilde{x}_{k+1} - x_{k+1}$ of the original SPPA. -/
theorem sppaA_succ_eq (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) :
    sppaA A r c x₀ (k + 1) = sppaTildeX A r c x₀ k - sppaX A r c x₀ (k + 1) := by
  simp [sppaA, sppaX, sppaZ, sppaIter, sppaTildeX]

/-- Step $(k + 1)$ auxiliary update $z_{k+1} = z_k - \frac{c}{r} a_{k+1}$ of the original SPPA. -/
theorem sppaZ_succ_eq_sub (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) :
    sppaZ A r c x₀ (k + 1) = sppaZ A r c x₀ k - (c / r) • sppaA A r c x₀ (k + 1) := by
  simp [sppaZ, sppaA, sppaIter]

private lemma sppaZ_succ_eq_schedule (A : H → Set H) (r c : ℝ) (x₀ : H) (k : ℕ) :
    sppaZ A r c x₀ (k + 1) =
      sppaZ A r c x₀ k - (c * (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / r) • sppaA A r c x₀ (k + 1) := by
  rw [sppaZ_succ_eq_sub]
  congr 2
  push_cast
  ring

private lemma sppaX_eq_schedule (A : H → Set H) {r c : ℝ} (hr : 1 < r) (x₀ : H) {k : ℕ}
    (hk : 1 ≤ k) :
    sppaX A r c x₀ k =
      (((k : ℝ) + r) / (k : ℝ)) • sppaX A r c x₀ (k + 1) -
        (r / (k : ℝ)) • sppaZ A r c x₀ k +
        (((k : ℝ) + r) / (k : ℝ)) • sppaA A r c x₀ (k + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkr : (k : ℝ) + r ≠ 0 := by linarith
  have hsum : ((k : ℝ) + r) • (sppaA A r c x₀ (k + 1) + sppaX A r c x₀ (k + 1)) =
      (k : ℝ) • sppaX A r c x₀ k + r • sppaZ A r c x₀ k := by
    rw [sppaA_succ_eq, sub_add_cancel, sppaTildeX, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hkr, mul_div_cancel₀ _ hkr]
  have hxk : (k : ℝ) • sppaX A r c x₀ k =
      ((k : ℝ) + r) • sppaX A r c x₀ (k + 1) - r • sppaZ A r c x₀ k +
        ((k : ℝ) + r) • sppaA A r c x₀ (k + 1) := by
    rw [smul_add] at hsum
    calc
      (k : ℝ) • sppaX A r c x₀ k =
          ((k : ℝ) • sppaX A r c x₀ k + r • sppaZ A r c x₀ k) - r • sppaZ A r c x₀ k := by abel
      _ = ((k : ℝ) + r) • sppaX A r c x₀ (k + 1) - r • sppaZ A r c x₀ k +
            ((k : ℝ) + r) • sppaA A r c x₀ (k + 1) := by rw [← hsum]; abel
  have hinv := congrArg (((k : ℝ))⁻¹ • ·) hxk
  simpa only [inv_smul_smul₀ hk_pos.ne', smul_add, smul_sub, smul_smul, inv_mul_eq_div] using hinv

private lemma sppaA_mem_apply [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (r c : ℝ) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    sppaA A r c x₀ k ∈ A (sppaX A r c x₀ k) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [sppaA_succ_eq, sppaX_succ_eq]
    have hmem := hA.sub_resolvent_mem zero_lt_one (sppaTildeX A r c x₀ m)
    rwa [inv_one, one_smul] at hmem

private lemma sppaLyapunov_zero (A : H → Set H) (r c : ℝ) (x₀ xStar : H) :
    sppaLyapunov A r c x₀ xStar 0 = (r - 1) / (2 * c) * ‖x₀ - xStar‖ ^ 2 := by
  simp [sppaLyapunov]

private lemma sppaLyapunov_eq_sum_three_terms (A : H → Set H) {r c : ℝ} (hr : 1 < r)
    (hc : 0 < c) (x₀ xStar : H) (k : ℕ) :
    sppaLyapunov A r c x₀ xStar k =
      ((r - 1 - c) * (k : ℝ) ^ 2 + r * (r - 1) * (k : ℝ)) / (2 * r ^ 2 * (r - 1)) *
          ‖sppaA A r c x₀ k‖ ^ 2 +
        (k : ℝ) / r * ⟪sppaA A r c x₀ k, sppaX A r c x₀ k - xStar⟫_ℝ +
        1 / 2 * ‖((k : ℝ) / r * Real.sqrt (c / (r - 1))) • sppaA A r c x₀ k +
          Real.sqrt ((r - 1) / c) • (xStar - sppaZ A r c x₀ k)‖ ^ 2 := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr0 : r ≠ 0 := by linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hnorm :
      1 / 2 * ‖((k : ℝ) / r * Real.sqrt (c / (r - 1))) • sppaA A r c x₀ k +
          Real.sqrt ((r - 1) / c) • (xStar - sppaZ A r c x₀ k)‖ ^ 2 =
        1 / 2 * (((k : ℝ) / r) ^ 2 * (c / (r - 1)) * ‖sppaA A r c x₀ k‖ ^ 2 +
          2 * ((k : ℝ) / r * ⟪sppaA A r c x₀ k, xStar - sppaZ A r c x₀ k⟫_ℝ) +
          (r - 1) / c * ‖xStar - sppaZ A r c x₀ k‖ ^ 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), real_inner_smul_left, real_inner_smul_right]
    have hsqrt_prod :
        Real.sqrt (c / (r - 1)) * Real.sqrt ((r - 1) / c) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show c / (r - 1) * ((r - 1) / c) = 1 by field_simp, Real.sqrt_one]
    have hcross :
        (k : ℝ) / r * Real.sqrt (c / (r - 1)) *
            (Real.sqrt ((r - 1) / c) * ⟪sppaA A r c x₀ k, xStar - sppaZ A r c x₀ k⟫_ℝ) =
          (k : ℝ) / r * ⟪sppaA A r c x₀ k, xStar - sppaZ A r c x₀ k⟫_ℝ := by
      calc
        (k : ℝ) / r * Real.sqrt (c / (r - 1)) *
            (Real.sqrt ((r - 1) / c) * ⟪sppaA A r c x₀ k, xStar - sppaZ A r c x₀ k⟫_ℝ)
          = (k : ℝ) / r * (Real.sqrt (c / (r - 1)) * Real.sqrt ((r - 1) / c)) *
              ⟪sppaA A r c x₀ k, xStar - sppaZ A r c x₀ k⟫_ℝ := by ring
        _ = (k : ℝ) / r * ⟪sppaA A r c x₀ k, xStar - sppaZ A r c x₀ k⟫_ℝ := by
              rw [hsqrt_prod, mul_one]
    rw [hcross]
  have hinner : ⟪sppaA A r c x₀ k, sppaX A r c x₀ k - sppaZ A r c x₀ k⟫_ℝ =
      ⟪sppaA A r c x₀ k, sppaX A r c x₀ k - xStar⟫_ℝ +
        ⟪sppaA A r c x₀ k, xStar - sppaZ A r c x₀ k⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [sppaLyapunov, hnorm, hinner, norm_sub_rev xStar (sppaZ A r c x₀ k)]
  field_simp
  ring

private lemma sppaLyapunov_nonneg [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (x₀ : H) {xStar : H}
    (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    0 ≤ sppaLyapunov A r c x₀ xStar k := by
  rw [sppaLyapunov_eq_sum_three_terms A hr hc0 x₀ xStar k]
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hfirst : 0 ≤ ((r - 1 - c) * (k : ℝ) ^ 2 + r * (r - 1) * (k : ℝ)) /
      (2 * r ^ 2 * (r - 1)) * ‖sppaA A r c x₀ k‖ ^ 2 := by positivity
  have hsecond : 0 ≤ (k : ℝ) / r * ⟪sppaA A r c x₀ k, sppaX A r c x₀ k - xStar⟫_ℝ := by
    cases k with
    | zero => simp
    | succ m =>
      have hmono : 0 ≤ ⟪sppaX A r c x₀ (m + 1) - xStar, sppaA A r c x₀ (m + 1) - 0⟫_ℝ :=
        hA.isSetMonotone (sppaA_mem_apply hA r c x₀ (Nat.succ_pos m)) (mem_zeroSet_iff.mp hxStar)
      rw [sub_zero, real_inner_comm] at hmono
      exact mul_nonneg (by positivity) hmono
  have hthird : 0 ≤ 1 / 2 * ‖((k : ℝ) / r * Real.sqrt (c / (r - 1))) • sppaA A r c x₀ k +
      Real.sqrt ((r - 1) / c) • (xStar - sppaZ A r c x₀ k)‖ ^ 2 := by positivity
  linarith

private lemma sppaLyapunov_succ_sub_eq_stepQuad_sub (A : H → Set H) {r c : ℝ} (hr : 1 < r)
    (hc0 : 0 < c) (x₀ xStar : H) (k : ℕ) :
    sppaLyapunov A r c x₀ xStar (k + 1) - sppaLyapunov A r c x₀ xStar k =
      asppaQuad r c 0 (k : ℝ) (sppaX A r c x₀ k) (sppaZ A r c x₀ k) (sppaA A r c x₀ k)
          (sppaX A r c x₀ (k + 1)) (sppaA A r c x₀ (k + 1)) ((k : ℝ) + 1) -
        (r - 1) / r * ⟪sppaA A r c x₀ (k + 1), sppaX A r c x₀ (k + 1) - xStar⟫_ℝ := by
  have hr_pos : 0 < r := by linarith
  have hkr : (k : ℝ) + r ≠ 0 := by positivity
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hc : c ≠ 0 := hc0.ne'
  rw [sppaLyapunov, sppaLyapunov, asppaQuad_eq_expanded, sppaZ_succ_eq_sub]
  set φk : ℝ := (k : ℝ)
  set xk : H := sppaX A r c x₀ k
  set xNext : H := sppaX A r c x₀ (k + 1)
  set zk : H := sppaZ A r c x₀ k
  set ak : H := sppaA A r c x₀ k
  set aNext : H := sppaA A r c x₀ (k + 1)
  have hsucc : ((k + 1 : ℕ) : ℝ) = φk + 1 := by push_cast; ring
  rw [hsucc]
  have hz_diff : zk - (c / r) • aNext - xStar = (zk - xStar) - (c / r) • aNext := by abel
  have hnorm_z : ‖(zk - xStar) - (c / r) • aNext‖ ^ 2 =
      ‖zk - xStar‖ ^ 2 - 2 * (c / r) * ⟪aNext, zk - xStar⟫_ℝ + (c / r) ^ 2 * ‖aNext‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (zk - xStar) aNext, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hx_sub_zNext : xNext - (zk - (c / r) • aNext) = (xNext - zk) + (c / r) • aNext := by abel
  have hinner_zNext : ⟪aNext, (xNext - zk) + (c / r) • aNext⟫_ℝ =
      ⟪aNext, xNext - zk⟫_ℝ + (c / r) * ‖aNext‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hsum : (φk + r) • (aNext + xNext) = φk • xk + r • zk := by
    change ((k : ℝ) + r) • (sppaA A r c x₀ (k + 1) + sppaX A r c x₀ (k + 1)) =
      (k : ℝ) • sppaX A r c x₀ k + r • sppaZ A r c x₀ k
    rw [sppaA_succ_eq, sub_add_cancel, sppaTildeX, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hkr, mul_div_cancel₀ _ hkr]
  have hφ_diff : φk • (xNext - xk) = r • (zk - xNext) - (φk + r) • aNext := by
    rw [smul_add, add_smul φk r xNext] at hsum
    rw [smul_sub, smul_sub]
    calc
      φk • xNext - φk • xk =
          (φk • xk + r • zk) - ((φk + r) • aNext + r • xNext) - φk • xk := by rw [← hsum]; abel
      _ = r • zk - r • xNext - (φk + r) • aNext := by abel
  have hr_diff : r • (zk - xk) = (φk + r) • (aNext + xNext - xk) := by
    calc
      r • (zk - xk) = (φk • xk + r • zk) - (φk + r) • xk := by
        rw [smul_sub, add_smul]; abel
      _ = (φk + r) • (aNext + xNext) - (φk + r) • xk := by rw [← hsum]
      _ = (φk + r) • (aNext + xNext - xk) := by rw [← smul_sub]
  have hrel1 : φk * ⟪aNext, xNext - xk⟫_ℝ =
      -(r * ⟪aNext, xNext - zk⟫_ℝ) - (φk + r) * ‖aNext‖ ^ 2 := by
    have hv : ⟪aNext, φk • (xNext - xk)⟫_ℝ = ⟪aNext, r • (zk - xNext) - (φk + r) • aNext⟫_ℝ :=
      congrArg (⟪aNext, ·⟫_ℝ) hφ_diff
    rw [real_inner_smul_right, inner_sub_right aNext (r • (zk - xNext)) ((φk + r) • aNext),
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show zk - xNext = -(xNext - zk) by abel, inner_neg_right] at hv
    linarith
  have hrel2 : r * ⟪aNext - ak, xk - zk⟫_ℝ =
      -(φk + r) * ⟪aNext - ak, aNext⟫_ℝ - (φk + r) * ⟪aNext - ak, xNext - xk⟫_ℝ := by
    have hv : ⟪aNext - ak, r • (zk - xk)⟫_ℝ = ⟪aNext - ak, (φk + r) • (aNext + xNext - xk)⟫_ℝ :=
      congrArg (⟪aNext - ak, ·⟫_ℝ) hr_diff
    rw [real_inner_smul_right, real_inner_smul_right,
      show aNext + xNext - xk = aNext + (xNext - xk) by abel, inner_add_right,
      show zk - xk = -(xk - zk) by abel, inner_neg_right] at hv
    linarith
  have hnorm_a : ⟪aNext - ak, aNext⟫_ℝ =
      (‖aNext‖ ^ 2 - ‖ak‖ ^ 2 + ‖aNext - ak‖ ^ 2) / 2 := by
    have hsq := norm_sub_sq_real aNext ak
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm aNext ak]
    linarith
  have hterm_ak : φk / r * ⟪ak, xk - zk⟫_ℝ =
      (r * φk * ⟪aNext, xNext - zk⟫_ℝ +
        r * (r * ⟪aNext, xNext - zk⟫_ℝ + (φk + r) * ‖aNext‖ ^ 2) +
        φk * (φk + r) * ((‖aNext‖ ^ 2 - ‖ak‖ ^ 2 + ‖aNext - ak‖ ^ 2) / 2) +
        φk * (φk + r) * ⟪aNext - ak, xNext - xk⟫_ℝ) / r ^ 2 := by
    have hsplit : ⟪ak, xk - zk⟫_ℝ =
        ⟪aNext, xNext - zk⟫_ℝ - ⟪aNext, xNext - xk⟫_ℝ - ⟪aNext - ak, xk - zk⟫_ℝ := by
      have h1 : ⟪aNext - ak, xk - zk⟫_ℝ = ⟪aNext, xk - zk⟫_ℝ - ⟪ak, xk - zk⟫_ℝ :=
        inner_sub_left _ _ _
      have h2 : ⟪aNext, xk - zk⟫_ℝ = ⟪aNext, xNext - zk⟫_ℝ - ⟪aNext, xNext - xk⟫_ℝ := by
        rw [show xk - zk = (xNext - zk) - (xNext - xk) by abel, inner_sub_right]
      linarith
    rw [eq_div_iff (pow_ne_zero 2 hr0)]
    calc
      φk / r * ⟪ak, xk - zk⟫_ℝ * r ^ 2 = φk * (r * ⟪ak, xk - zk⟫_ℝ) := by field_simp
      _ = φk * (r * ⟪aNext, xNext - zk⟫_ℝ - r * ⟪aNext, xNext - xk⟫_ℝ -
            r * ⟪aNext - ak, xk - zk⟫_ℝ) := by rw [hsplit]; ring
      _ = r * φk * ⟪aNext, xNext - zk⟫_ℝ - r * (φk * ⟪aNext, xNext - xk⟫_ℝ) -
            φk * (r * ⟪aNext - ak, xk - zk⟫_ℝ) := by ring
      _ = r * φk * ⟪aNext, xNext - zk⟫_ℝ +
            r * (r * ⟪aNext, xNext - zk⟫_ℝ + (φk + r) * ‖aNext‖ ^ 2) +
            φk * (φk + r) * ((‖aNext‖ ^ 2 - ‖ak‖ ^ 2 + ‖aNext - ak‖ ^ 2) / 2) +
            φk * (φk + r) * ⟪aNext - ak, xNext - xk⟫_ℝ := by
        rw [hrel1, hrel2, hnorm_a]
        ring
  have hinner_xStar : ⟪aNext, xNext - xStar⟫_ℝ =
      ⟪aNext, xNext - zk⟫_ℝ + ⟪aNext, zk - xStar⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [hz_diff, hnorm_z, hx_sub_zNext, hinner_zNext, hterm_ak, hinner_xStar]
  field_simp
  ring

private lemma sppaLyapunov_succ_sub_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (x₀ xStar : H)
    (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    sppaLyapunov A r c x₀ xStar (k + 1) - sppaLyapunov A r c x₀ xStar k ≤
      -((2 * (r - 1 - c) * (k : ℝ) + 2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
          ‖sppaA A r c x₀ (k + 1)‖ ^ 2) := by
  rw [sppaLyapunov_succ_sub_eq_stepQuad_sub A hr hc0 x₀ xStar k, asppaQuad_eval_add_one,
    sub_zero, one_mul]
  have hsq : 0 ≤ (k : ℝ) * ((k : ℝ) + r) / (2 * r ^ 2) *
      ‖sppaA A r c x₀ (k + 1) - sppaA A r c x₀ k‖ ^ 2 := by positivity
  have hmono_step : 0 ≤ (k : ℝ) * ((k : ℝ) + r) / r ^ 2 *
      ⟪sppaA A r c x₀ (k + 1) - sppaA A r c x₀ k,
        sppaX A r c x₀ (k + 1) - sppaX A r c x₀ k⟫_ℝ := by
    cases k with
    | zero => simp
    | succ m =>
      have hmono : 0 ≤ ⟪sppaX A r c x₀ (m + 2) - sppaX A r c x₀ (m + 1),
          sppaA A r c x₀ (m + 2) - sppaA A r c x₀ (m + 1)⟫_ℝ :=
        hA.isSetMonotone (sppaA_mem_apply hA r c x₀ (by omega))
          (sppaA_mem_apply hA r c x₀ (by omega))
      rw [real_inner_comm] at hmono
      exact mul_nonneg (by positivity) hmono
  have hmono_xStar : 0 ≤ (r - 1) / r *
      ⟪sppaA A r c x₀ (k + 1), sppaX A r c x₀ (k + 1) - xStar⟫_ℝ := by
    have hm := hA.isSetMonotone (sppaA_mem_apply hA r c x₀ (Nat.succ_pos k))
      (mem_zeroSet_iff.mp hxStar)
    rw [sub_zero, real_inner_comm] at hm
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hm
  linarith

private lemma sppaLyapunov_antitone [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (x₀ : H) {xStar : H}
    (hxStar : xStar ∈ zeroSet A) :
    Antitone (sppaLyapunov A r c x₀ xStar) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hle := sppaLyapunov_succ_sub_le hA hr hc0 hcr x₀ xStar hxStar k
    have hc_base : 0 < 2 * r ^ 2 - (r + 1) * (c + 1) := by nlinarith
    have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
    have hterm : 0 ≤ (2 * (r - 1 - c) * (k : ℝ) + 2 * r ^ 2 - (r + 1) * (c + 1)) /
        (2 * r ^ 2) * ‖sppaA A r c x₀ (k + 1)‖ ^ 2 := by
      rw [add_sub_assoc]
      positivity
    linarith

private lemma sppa_natCast_sq_mul_norm_sppaA_sq_le [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    (k : ℝ) ^ 2 * ‖sppaA A r c x₀ k‖ ^ 2 ≤
      r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c)) := by
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hden : 0 < c * (r - 1 - c) := mul_pos hc0 hrc
  rw [le_div_iff₀ hden]
  have h3 := sppaLyapunov_eq_sum_three_terms A hr hc0 x₀ xStar k
  have hsecond : 0 ≤ (k : ℝ) / r * ⟪sppaA A r c x₀ k, sppaX A r c x₀ k - xStar⟫_ℝ := by
    cases k with
    | zero => simp
    | succ m =>
      have hm := hA.isSetMonotone (sppaA_mem_apply hA r c x₀ (Nat.succ_pos m))
        (mem_zeroSet_iff.mp hxStar)
      rw [sub_zero, real_inner_comm] at hm
      exact mul_nonneg (by positivity) hm
  have hthird : 0 ≤ 1 / 2 * ‖((k : ℝ) / r * Real.sqrt (c / (r - 1))) • sppaA A r c x₀ k +
      Real.sqrt ((r - 1) / c) • (xStar - sppaZ A r c x₀ k)‖ ^ 2 := by positivity
  have hEk_le : sppaLyapunov A r c x₀ xStar k ≤ (r - 1) / (2 * c) * ‖x₀ - xStar‖ ^ 2 :=
    (sppaLyapunov_antitone hA hr hc0 hcr x₀ hxStar (Nat.zero_le k)).trans_eq
      (sppaLyapunov_zero A r c x₀ xStar)
  have h1 : ((r - 1 - c) * (k : ℝ) ^ 2 + r * (r - 1) * (k : ℝ)) / (2 * r ^ 2 * (r - 1)) *
      ‖sppaA A r c x₀ k‖ ^ 2 ≤ (r - 1) / (2 * c) * ‖x₀ - xStar‖ ^ 2 := by linarith
  have hd1 : 0 < 2 * r ^ 2 * (r - 1) := mul_pos (by positivity) hr1
  have hd2 : 0 < 2 * c := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hd1 hd2] at h1
  have hextra : 0 ≤ r * (r - 1) * (k : ℝ) * ‖sppaA A r c x₀ k‖ ^ 2 * (2 * c) := by positivity
  linarith

private lemma tendsto_sppaA_zero [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (x₀ : H) :
    Tendsto (sppaA A r c x₀) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hzero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c))
  have hsq : Tendsto (fun k ↦ ‖sppaA A r c x₀ k‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat C) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    rw [le_div_iff₀ hk_pos]
    calc
      ‖sppaA A r c x₀ k‖ ^ 2 * (k : ℝ) ≤ (k : ℝ) ^ 2 * ‖sppaA A r c x₀ k‖ ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)
      _ ≤ C := sppa_natCast_sq_mul_norm_sppaA_sq_le hA hr hc0 hcr x₀ hxStar k
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma summable_sppa_natCast_mul_norm_sppaA_succ_sq [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzero : (zeroSet A).Nonempty) {r c : ℝ} (hr : 1 < r)
    (hc0 : 0 < c) (hcr : c < r - 1) (x₀ : H) :
    Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) - (k : ℝ)) * (k : ℝ) *
      ‖sppaA A r c x₀ (k + 1)‖ ^ 2) := by
  obtain ⟨xStar, hxStar⟩ := hzero
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  refine summable_of_sum_range_le (c := r ^ 2 * sppaLyapunov A r c x₀ xStar 0 / (r - 1 - c))
    (fun k ↦ by
      have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hdiff, one_mul]
      positivity)
    fun n ↦ ?_
  have hstep : ∀ k : ℕ,
      (r - 1 - c) / r ^ 2 *
          ((((k + 1 : ℕ) : ℝ) - (k : ℝ)) * (k : ℝ) * ‖sppaA A r c x₀ (k + 1)‖ ^ 2) ≤
        sppaLyapunov A r c x₀ xStar k - sppaLyapunov A r c x₀ xStar (k + 1) := fun k ↦ by
    have hdiff := sppaLyapunov_succ_sub_le hA hr hc0 hcr x₀ xStar hxStar k
    have hc_base : 0 ≤ (2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
        ‖sppaA A r c x₀ (k + 1)‖ ^ 2 := by
      have hbase : 0 < 2 * r ^ 2 - (r + 1) * (c + 1) := by nlinarith
      positivity
    have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul]
    have hsplit : (2 * (r - 1 - c) * (k : ℝ) + 2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
          ‖sppaA A r c x₀ (k + 1)‖ ^ 2 =
        (r - 1 - c) / r ^ 2 * ((k : ℝ) * ‖sppaA A r c x₀ (k + 1)‖ ^ 2) +
          (2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) * ‖sppaA A r c x₀ (k + 1)‖ ^ 2 := by
      have hr0 : r ≠ 0 := by linarith
      field_simp
      ring
    rw [hsplit] at hdiff
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hstep k
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ sppaLyapunov A r c x₀ xStar k) n] at hsum
  have hEn : 0 ≤ sppaLyapunov A r c x₀ xStar n :=
    sppaLyapunov_nonneg hA hr hc0 hcr x₀ hxStar n
  have hmul : (r - 1 - c) / r ^ 2 *
      (∑ k ∈ Finset.range n,
        (((k + 1 : ℕ) : ℝ) - (k : ℝ)) * (k : ℝ) * ‖sppaA A r c x₀ (k + 1)‖ ^ 2) ≤
      sppaLyapunov A r c x₀ xStar 0 := by linarith
  rw [le_div_iff₀ hrc]
  have hr2 : 0 < r ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hr2] at hmul
  linarith

/-- Remark A.7 (weak convergence and $o(1 / k^2)$ rate of the original SPPA): setting
$\varphi_k = k$ satisfies `BetaSummable` automatically by `betaSummable_of_forall_eq_natCast`, so
under maximal monotonicity of $A$, nonempty $\mathrm{zero}(A)$, $r > 1$, and $0 < c < r - 1$, the
SPPA iterate sequence $\{x_k\}$ converges weakly to a point $x^* \in \mathrm{zero}(A)$ and
$\lim_{k \to \infty} k^2 \|a_k\|^2 = 0$. -/
theorem tendsto_toWeakSpace_sppaX_and_natCast_sq_mul_norm_sppaA_sq [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hzero : (zeroSet A).Nonempty)
    {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (x₀ : H) :
    (∃ xStar ∈ zeroSet A,
        Tendsto (fun k ↦ toWeakSpace ℝ H (sppaX A r c x₀ k)) atTop
          (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖sppaA A r c x₀ k‖ ^ 2) atTop (𝓝 0) :=
  case2_schedule_weak_and_rate hA hzero hr hc0 hcr
    (fun _ ↦ le_rfl)
    (fun k ↦ by push_cast; rfl)
    (fun _ hk ↦ sppaA_mem_apply hA r c x₀ hk)
    (fun _ hk ↦ sppaX_eq_schedule A hr x₀ hk)
    (sppaZ_succ_eq_schedule A r c x₀)
    (betaSummable_of_forall_eq_natCast fun _ ↦ rfl)
    (summable_sppa_natCast_mul_norm_sppaA_succ_sq hA hzero hr hc0 hcr x₀)
    (tendsto_sppaA_zero hA hzero hr hc0 hcr x₀)
    (fun xStar hxStar ↦ ⟨r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c)),
      fun k ↦ sppa_natCast_sq_mul_norm_sppaA_sq_le hA hr hc0 hcr x₀ hxStar k⟩)
    (fun xStar hxStar ↦ by
      have hanti := sppaLyapunov_antitone hA hr hc0 hcr x₀ hxStar
      have hbdd : BddBelow (Set.range (sppaLyapunov A r c x₀ xStar)) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact sppaLyapunov_nonneg hA hr hc0 hcr x₀ hxStar k⟩
      exact ⟨⨅ k, sppaLyapunov A r c x₀ xStar k,
        (tendsto_atTop_ciInf hanti hbdd).congr fun k ↦ rfl⟩)
    (by
      have hinv : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) :=
        (summable_nat_add_iff 1).not.mpr Real.not_summable_natCast_inv
      simpa only [one_div] using hinv)

end SPPA

/-! ### Infinite-Dimensional Non-Singleton-Zero Witness for Theorem A.6 -/

section Witness

private lemma not_finiteDimensional_l2 :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
    refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · simp [lp.norm_single]
    · dsimp only
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij]
      simp
  have : Finite ℕ := horth.linearIndependent.finite
  exact not_finite ℕ

/-- Concrete infinite-dimensional joint inhabitation witness on $\ell^2(\mathbb{N})$: for the
maximally monotone convex normal cone $A = N_B$ of the closed unit ball $B = \overline{B}(0, 1)$
(non-strongly-monotone, genuinely set-valued, with non-singleton zero set $B$) and initial point
$x_0 = 2 e_0 \notin B$, parameters $(r, c, \alpha) = (4, 2, 1/2)$ satisfy all hypotheses of
weak ASPPA convergence (`AsppaBetaSummable`), with $a_1 = e_0 \ne 0$. -/
theorem exists_infiniteDimensional_convexNormalCone_asppaBetaSummable_witness :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsMaximalMonotone A ∧
      (zeroSet A).Nonempty ∧
      (zeroSet A).Nontrivial ∧
      x₀ ∉ zeroSet A ∧
      asppaA A 4 2 (1 / 2) x₀ 1 ≠ 0 ∧
      AsppaBetaSummable A 4 2 (1 / 2) x₀ := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let C : Set E := Metric.closedBall (0 : E) 1
  let A : E → Set E := VariationalAnalysis.convexNormalCone C
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  let x₀ : E := (2 : ℝ) • e₀
  have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hmax : IsMaximalMonotone A := isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hzero_eq : zeroSet A = C := by
    ext x
    rw [mem_zeroSet_iff]
    exact VariationalAnalysis.zero_mem_convexNormalCone_iff
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single, norm_one]
    positivity
  have he₀_mem : e₀ ∈ C := by simp [C, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg norm h
    rw [he₀_norm, norm_zero] at this
    norm_num at this
  have hzero_nontriv : (zeroSet A).Nontrivial := by
    rw [hzero_eq]
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, e₀, he₀_mem, he₀_ne.symm⟩
  have hx₀_norm : ‖x₀‖ = 2 := by
    dsimp only [x₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hx₀_notMem : x₀ ∉ zeroSet A := by
    rw [hzero_eq, Metric.mem_closedBall, dist_zero_right, hx₀_norm]
    norm_num
  have hunp : ∀ y : E, y ∈ Metric.unpSet C := fun y ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have hproj_mem : ∀ y ∈ C, Metric.nearestPointProj C y = y := fun y hy ↦
    (Metric.eq_nearestPointProj_of_mem_unpSet (hunp y)
      ((Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).2
        ⟨hy, fun z _ ↦ by simp only [sub_self, inner_zero_left, le_rfl]⟩)).symm
  have hproj_x₀ : Metric.nearestPointProj C x₀ = e₀ := by
    refine (Metric.eq_nearestPointProj_of_mem_unpSet (hunp x₀)
      ((Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).2 ⟨he₀_mem, fun y hy ↦ ?_⟩)).symm
    have hsub : x₀ - e₀ = e₀ := by dsimp only [x₀]; rw [two_smul, add_sub_cancel_right]
    rw [hsub, show y - e₀ = y + (-e₀) by abel, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    have hy_norm : ‖y‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hy
    have hcs : ⟪e₀, y⟫_ℝ ≤ 1 :=
      (real_inner_le_norm e₀ y).trans (by rw [he₀_norm, one_mul]; exact hy_norm)
    linarith
  have htilde0 : asppaTildeX A 4 2 (1 / 2) x₀ 0 = x₀ := by
    simp [asppaTildeX_def]
  have hx1 : asppaX A 4 2 (1 / 2) x₀ 1 = e₀ := by
    rw [asppaX_succ_of_halted_eq_false (asppaHalted_zero A 4 2 (1 / 2) x₀), htilde0,
      resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv zero_lt_one, hproj_x₀]
  have ha1 : asppaA A 4 2 (1 / 2) x₀ 1 = e₀ := by
    rw [asppaA_succ_of_halted_eq_false (asppaHalted_zero A 4 2 (1 / 2) x₀), htilde0, hx1]
    dsimp only [x₀]
    rw [two_smul, add_sub_cancel_right]
  have hphi1_ge : 2 ≤ asppaPhi A 4 2 (1 / 2) x₀ 1 := by
    refine le_asppaPhi_succ_of_asppaStepQuad_nonpos (by norm_num) (by norm_num)
      (by rw [ha1]; exact he₀_ne) ?_
    rw [asppaStepQuad_def, asppaQuad_def, asppaCoeffG1_def, asppaCoeffG2_def, asppaCoeffG3_def,
      asppaPhi_zero, asppaX_zero, asppaZ_zero, asppaA_zero, hx1, ha1]
    have hinner1 : ⟪e₀, e₀ - x₀⟫_ℝ = -1 := by
      rw [show e₀ - x₀ = -e₀ by dsimp only [x₀]; rw [two_smul]; abel, inner_neg_right,
        real_inner_self_eq_norm_sq, he₀_norm]
      norm_num
    rw [he₀_norm, hinner1]
    norm_num
  have hz1 : asppaZ A 4 2 (1 / 2) x₀ 1 =
      (2 - asppaPhi A 4 2 (1 / 2) x₀ 1 / 2) • e₀ := by
    rw [asppaZ_succ_eq, asppaZ_zero, asppaPhi_zero, ha1, sub_zero]
    dsimp only [x₀]
    rw [← sub_smul]
    congr 1
    ring
  have htilde1_mem : asppaTildeX A 4 2 (1 / 2) x₀ 1 ∈ C := by
    set φ₁ : ℝ := asppaPhi A 4 2 (1 / 2) x₀ 1
    have hcomb : asppaTildeX A 4 2 (1 / 2) x₀ 1 = ((8 - φ₁) / (φ₁ + 4)) • e₀ := by
      rw [asppaTildeX_def, hx1, hz1, smul_smul, ← add_smul]
      congr 1
      dsimp only [φ₁]
      have hne : φ₁ + 4 ≠ 0 := by linarith
      field_simp; ring
    dsimp only [C]
    rw [hcomb, Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < φ₁ + 4),
      div_le_one (by linarith : 0 < φ₁ + 4), abs_le]
    constructor <;> linarith
  have hhalt1 : asppaHalted A 4 2 (1 / 2) x₀ 1 = false :=
    asppaHalted_succ_eq_false_iff.mpr (by rw [ha1]; exact he₀_ne)
  have hx2 : asppaX A 4 2 (1 / 2) x₀ 2 = asppaTildeX A 4 2 (1 / 2) x₀ 1 := by
    rw [asppaX_succ_of_halted_eq_false hhalt1,
      resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv zero_lt_one,
      hproj_mem _ htilde1_mem]
  have ha2 : asppaA A 4 2 (1 / 2) x₀ 2 = 0 := by
    rw [asppaA_succ_of_halted_eq_false hhalt1, hx2, sub_self]
  have hhalt2 : asppaHalted A 4 2 (1 / 2) x₀ 2 = true :=
    asppaHalted_succ_eq_true_iff.mpr ha2
  have hbeta : AsppaBetaSummable A 4 2 (1 / 2) x₀ := by
    rw [asppaBetaSummable_iff]
    refine summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := by simpa [Finset.mem_range, not_lt] using hk
    have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    have ha_k1 : asppaA A 4 2 (1 / 2) x₀ (k + 1) = 0 := by
      rcases eq_or_lt_of_le hk_ge with rfl | hgt
      · exact ha2
      · exact asppaA_eq_zero_of_halted_eq_true_of_le hhalt2 (by omega)
    rw [ha_k1, norm_zero, zero_pow two_ne_zero, mul_zero]
  exact ⟨A, x₀, not_finiteDimensional_l2, hmax, ⟨0, by rw [hzero_eq]; simp [C]⟩, hzero_nontriv,
    hx₀_notMem, by rw [ha1]; exact he₀_ne, hbeta⟩

end Witness

end Papers.arxiv_2610_02963
