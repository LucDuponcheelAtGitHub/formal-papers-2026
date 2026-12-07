module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14380.LpLattice

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Papers.arxiv_2610_14380.ThetaNumericalBounds

/-!
# Lattice $\ell_p$ Theta Functions, Ball Point-Counting Bounds, and Product Lattices

This file formalizes Section 2.5 (`thm:ball_point_count`) and the direct-sum product lattice
Theta-function identities of Section 5.2 (`eq:orthogonal_theta_bound`) from Bennett, Hhan, Li,
and Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density", arXiv:2610.14380
(2026-10-09).

## Main declarations

- `latticeTheta`, `intTheta`, `intShiftedTheta`, `intPointBoundConst`: the $\ell_p$ lattice
  Theta series $\Theta_p(\mathcal{L}, \tau) = \sum_{\vec{z} \in \mathcal{L}} e^{-\tau
  \|\vec{z}\|_p^p}$,
  its 1D integer specialization $\Theta_p(\mathbb{Z}, \tau)$, the shifted objective
  $g(p, \tau) = e^{\tau / 2^p} \Theta_p(\mathbb{Z}, \tau)$, and the infimum
  $c_p = \min_{\tau > 0} g(p, \tau)$.
- `summable_exp_neg_mul_lpNorm_rpow`, `summable_intTheta`,
  `exists_pos_isMinOn_exp_mul_latticeTheta`: unconditional summability for discrete lattices and
  attainment of the minimum over $\tau > 0$.
- `closedBallCount_lt_exp_mul_latticeTheta`, `closedBallCount_lt_sInf_exp_mul_latticeTheta`,
  `stdIntLattice`, `latticeTheta_stdIntLattice`,
  `closedBallCount_stdIntLattice_lt_pow_intPointBoundConst`: Theorem 2.10,
  parts 1 and 2.
- `existsUnique_znCriticalP`, `znCriticalP`, `znCriticalP_mem_approx`, `abs_znCriticalP_sub_lt`,
  `intPointBoundConst_lt_two_of_gt_znCriticalP`, `tendsto_intPointBoundConst_atTop_one`: existence
  and uniqueness of $p_0 \in (2, 3)$ with $c_{p_0} = 2$, numerical enclosure
  $|p_0 - 2.1397| < 0.00005$, $0 < c_p < 2$ for all $p > p_0$ (Theorem 2.10,
  part 3), and $\lim_{p \to \infty} c_p = 1$.
- `blockVec`, `repeatTarget`, `directSumLattice`, `isRankLattice_directSumLattice`,
  `distToLattice_directSumLattice`, `ncard_cvpSet_directSumLattice`,
  `latticeTheta_directSumLattice`, `closedBallCount_directSumLattice_lt`:
  direct-sum lattices $\mathcal{L}^\ell \subseteq \mathbb{R}^{m\ell}$, closest vectors, and
  multiplicative Theta factorization.

## Source correspondence

- Theorem 2.10, Equation (1):
  `closedBallCount_lt_sInf_exp_mul_latticeTheta`, `latticeTheta_stdIntLattice`,
  `closedBallCount_stdIntLattice_lt_pow_intPointBoundConst`, `existsUnique_znCriticalP`,
  `intPointBoundConst_lt_two_of_gt_znCriticalP`.
- Equation (3): `latticeTheta_directSumLattice`,
  `closedBallCount_directSumLattice_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open Filter Topology
open scoped BigOperators Matrix

/-! ### Definitions of $\Theta_p(\mathcal{L}, \tau)$, $g(p, \tau)$, and $c_p$ -/

section Defs

/-- The $\ell_p$ lattice Theta series
$\Theta_p(\mathcal{L}, \tau) = \sum_{\vec{z} \in \mathcal{L}} e^{-\tau \|\vec{z}\|_p^p}$. -/
noncomputable def latticeTheta (p : ℝ) {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) (τ : ℝ) : ℝ :=
  ∑' z : L, Real.exp (-τ * (lpNorm p (z : Fin n → ℝ)) ^ p)

/-- Definitional equation for `latticeTheta`. -/
theorem latticeTheta_def (p : ℝ) {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) (τ : ℝ) :
    latticeTheta p L τ = ∑' z : L, Real.exp (-τ * (lpNorm p (z : Fin n → ℝ)) ^ p) := by
  unfold latticeTheta; rfl

/-- The one-dimensional integer Theta series
$\Theta_p(\mathbb{Z}, \tau) = \sum_{z \in \mathbb{Z}} e^{-\tau |z|^p}$. -/
noncomputable def intTheta (p τ : ℝ) : ℝ :=
  ∑' z : ℤ, Real.exp (-τ * |(z : ℝ)| ^ p)

/-- Definitional equation for `intTheta`. -/
theorem intTheta_def (p τ : ℝ) :
    intTheta p τ = ∑' z : ℤ, Real.exp (-τ * |(z : ℝ)| ^ p) := by
  unfold intTheta; rfl

/-- The shifted one-dimensional objective
$g(p, \tau) = e^{\tau / 2^p} \sum_{z \in \mathbb{Z}} e^{-\tau |z|^p}$. -/
noncomputable def intShiftedTheta (p τ : ℝ) : ℝ :=
  Real.exp (τ / (2 : ℝ) ^ p) * intTheta p τ

/-- Definitional equation for `intShiftedTheta`. -/
theorem intShiftedTheta_def (p τ : ℝ) :
    intShiftedTheta p τ = Real.exp (τ / (2 : ℝ) ^ p) * intTheta p τ := by
  unfold intShiftedTheta; rfl

/-- The constant $c_p = \inf_{\tau > 0} e^{\tau / 2^p} \sum_{z \in \mathbb{Z}} e^{-\tau |z|^p}$
of Theorem 2.10. -/
noncomputable def intPointBoundConst (p : ℝ) : ℝ :=
  sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦ intShiftedTheta p τ.1)

/-- Definitional equation for `intPointBoundConst`. -/
theorem intPointBoundConst_def (p : ℝ) :
    intPointBoundConst p =
      sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦ intShiftedTheta p τ.1) := by
  unfold intPointBoundConst; rfl

/-- The standard integer lattice $\mathbb{Z}^n \subseteq \mathbb{R}^n$. -/
def stdIntLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  colLatticeSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional equation for `stdIntLattice`. -/
theorem stdIntLattice_def (n : ℕ) :
    stdIntLattice n = colLatticeSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  unfold stdIntLattice; rfl

/-- Coordinatewise characterization of `stdIntLattice n`. -/
theorem mem_stdIntLattice_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ stdIntLattice n ↔ ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = x i := by
  rw [stdIntLattice_def, mem_colLatticeSubmodule_iff]
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, by simp⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext fun i ↦ by simpa using hz i⟩

/-- `stdIntLattice n` is a rank-$n$ lattice in $\mathbb{R}^n$. -/
theorem isRankLattice_stdIntLattice (n : ℕ) : IsRankLattice n (stdIntLattice n) := by
  rw [stdIntLattice_def]
  refine isRankLattice_colLatticeSubmodule ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hj := congr_fun hg j
  simpa [Matrix.col_apply, Matrix.one_apply] using hj

end Defs

/-! ### Summability, Uniform Convergence, Continuity, and Minimum Attainment -/

section SummabilityAndMin

private lemma exp_neg_le_factorial_div_pow {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Real.exp (-u) ≤ (Nat.factorial k : ℝ) / u ^ k := by
  have h1 : u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu.le k
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : (0 : ℝ) < u ^ k := pow_pos hu k
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) hpow]
  have h2 := (div_le_iff₀ hfac).mp h1
  linarith

/-- Unconditional summability of the $\ell_p$ Theta series on any discrete lattice `L` for
`1 ≤ p` and `0 < τ`. -/
theorem summable_exp_neg_mul_lpNorm_rpow {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) {n : ℕ}
    {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) :
    Summable fun z : L ↦ Real.exp (-τ * (lpNorm p (z : Fin n → ℝ)) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hdisc : DiscreteTopology L := (isLattice_def L).mp hL
  let k : ℕ := n + 1
  have hr : (-(k : ℝ)) < -(Module.finrank ℤ L : ℝ) := by
    have hsp : Submodule.span ℤ (L : Set (Fin n → ℝ)) = L := Submodule.span_eq L
    have hdisc' : DiscreteTopology (Submodule.span ℤ (L : Set (Fin n → ℝ))) := by rwa [hsp]
    have hfr := Real.finrank_eq_int_finrank_of_discrete (s := (L : Set (Fin n → ℝ))) hdisc'
    rw [Set.finrank, Set.finrank, (LinearEquiv.ofEq _ _ hsp).finrank_eq] at hfr
    have hle : Module.finrank ℤ L ≤ n := by
      rw [← hfr]
      have := Submodule.finrank_le (Submodule.span ℝ (L : Set (Fin n → ℝ)))
      simpa using this
    have hleR : (Module.finrank ℤ L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    dsimp only [k]
    push_cast
    linarith
  have hbase : Summable fun z : L ↦ ‖(z : Fin n → ℝ)‖ ^ (-(k : ℝ)) :=
    ZLattice.summable_norm_rpow L (-(k : ℝ)) hr
  let C : ℝ := (Nat.factorial k : ℝ) / τ ^ k
  have hdom : Summable fun z : L ↦ C * ‖(z : Fin n → ℝ)‖ ^ (-(k : ℝ)) :=
    hbase.mul_left C
  have hfin : ({z : L | ‖(z : Fin n → ℝ)‖ ≤ 1} : Set L).Finite := by
    have h1 := finite_inter_lpBall_zero hp0 hL ((n : ℝ) ^ (1 / p) * 1)
    refine (h1.preimage Subtype.val_injective.injOn).subset fun z hz ↦ ?_
    refine ⟨z.2, (lpNorm_le_mul_norm hp0 z.1).trans ?_⟩
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) ?_
    (hdom.add (summable_of_ne_finset_zero (s := hfin.toFinset)
      (f := fun z : L ↦ if z ∈ hfin.toFinset then Real.exp (-τ * (lpNorm p z.1) ^ p) else 0)
      (fun z hz ↦ by simp [hz])))
  intro z
  by_cases hz1 : ‖(z : Fin n → ℝ)‖ ≤ 1
  · have hmem : z ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hz1
    simp only [hmem, ↓reduceIte]
    have hnn : 0 ≤ C * ‖(z : Fin n → ℝ)‖ ^ (-(k : ℝ)) := by positivity
    linarith
  · push Not at hz1
    have hmem : z ∉ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact not_le.mpr hz1
    simp only [hmem, ↓reduceIte, add_zero]
    have hnorm_pos : 0 < ‖(z : Fin n → ℝ)‖ := by linarith
    have hlp_ge1 : (1 : ℝ) ≤ lpNorm p z.1 := hz1.le.trans (norm_le_lpNorm hp0 z.1)
    have hlp_pow : ‖(z : Fin n → ℝ)‖ ≤ (lpNorm p z.1) ^ p := by
      calc ‖(z : Fin n → ℝ)‖
          ≤ lpNorm p z.1 := norm_le_lpNorm hp0 z.1
        _ = (lpNorm p z.1) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (lpNorm p z.1) ^ p := Real.rpow_le_rpow_of_exponent_le hlp_ge1 hp
    have hu_pos : 0 < τ * ‖(z : Fin n → ℝ)‖ := mul_pos hτ hnorm_pos
    calc Real.exp (-τ * (lpNorm p z.1) ^ p)
        ≤ Real.exp (-(τ * ‖(z : Fin n → ℝ)‖)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ (Nat.factorial k : ℝ) / (τ * ‖(z : Fin n → ℝ)‖) ^ k :=
          exp_neg_le_factorial_div_pow hu_pos k
      _ = C * ‖(z : Fin n → ℝ)‖ ^ (-(k : ℝ)) := by
          rw [mul_pow, Real.rpow_neg hnorm_pos.le, Real.rpow_natCast]
          dsimp only [C]
          field_simp [hτ.ne', hnorm_pos.ne']

/-- Summability of the one-dimensional integer Theta series for `1 ≤ p` and `0 < τ`. -/
theorem summable_intTheta {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) :
    Summable fun z : ℤ ↦ Real.exp (-τ * |(z : ℝ)| ^ p) := by
  have hp0 : 0 < p := by linarith
  have h1 := summable_exp_neg_mul_lpNorm_rpow hp hτ (isRankLattice_stdIntLattice 1).isLattice
  let emb : ℤ → stdIntLattice 1 := fun z ↦
    ⟨fun _ ↦ (z : ℝ), (mem_stdIntLattice_iff).mpr fun _ ↦ ⟨z, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦ by
    have h0 := congr_fun (congr_arg Subtype.val h) 0
    exact Int.cast_injective h0
  have hcomp : (fun z : ℤ ↦ Real.exp (-τ * |(z : ℝ)| ^ p)) =
      (fun v : stdIntLattice 1 ↦ Real.exp (-τ * (lpNorm p (v : Fin 1 → ℝ)) ^ p)) ∘ emb := by
    funext z
    simp [emb, lpNorm_rpow hp0]
  rw [hcomp]
  exact h1.comp_injective hemb_inj

private lemma summable_intTheta_succ {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) :
    Summable fun n : ℕ ↦ Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ p) := by
  have h := (summable_intTheta hp hτ).comp_injective
    (Int.ofNat_injective.comp Nat.succ_injective)
  refine h.congr fun n ↦ ?_
  change Real.exp (-τ * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ p) = _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]

/-- Evaluation of `intTheta p τ` as `1 + 2 * ∑_{n ≥ 1} e^{-τ n^p}`. -/
theorem intTheta_eq_one_add_two_mul_tsum {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) :
    intTheta p τ = 1 + 2 * ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ p) := by
  have hp0 : 0 < p := by linarith
  have heven : Function.Even fun z : ℤ ↦ Real.exp (-τ * |(z : ℝ)| ^ p) := fun z ↦ by
    simp only [Int.cast_neg, abs_neg]
  rw [intTheta_def, tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_intTheta hp hτ),
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ Real.exp (-τ * |((k : ℤ) : ℝ)| ^ p))]
  have h0 : Real.exp (-τ * |((0 : ℤ) : ℝ)| ^ p) = 1 := by simp [Real.zero_rpow hp0.ne']
  rw [h0, two_smul]
  have hsucc : (∑' n : ℕ, Real.exp (-τ * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ p)) =
      ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ p) := by
    refine tsum_congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
  rw [hsucc]
  ring

/-- The lattice Theta series is at least `1` (from the zero vector) for `1 ≤ p` and `0 < τ`. -/
theorem one_le_latticeTheta {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) {n : ℕ}
    {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) :
    1 ≤ latticeTheta p L τ := by
  have hp0 : 0 < p := by linarith
  have hs := summable_exp_neg_mul_lpNorm_rpow hp hτ hL
  rw [latticeTheta_def]
  have h0 : Real.exp (-τ * (lpNorm p ((0 : L) : Fin n → ℝ)) ^ p) = 1 := by
    simp [lpNorm_zero hp0, Real.zero_rpow hp0.ne']
  rw [← h0]
  exact hs.le_tsum (0 : L) fun _ _ ↦ (Real.exp_pos _).le

/-- Continuity of `τ ↦ latticeTheta p L τ` on `(0, ∞)` for any discrete lattice `L` and `1 ≤ p`. -/
theorem continuousOn_latticeTheta {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) :
    ContinuousOn (fun τ : ℝ ↦ latticeTheta p L τ) (Set.Ioi 0) := by
  intro τ₀ hτ₀
  have ha : 0 < τ₀ / 2 := half_pos hτ₀
  have hmem : Set.Ici (τ₀ / 2) ∈ 𝓝 τ₀ := Ici_mem_nhds (half_lt_self hτ₀)
  have hcont_on : ContinuousOn (fun τ : ℝ ↦ latticeTheta p L τ) (Set.Ici (τ₀ / 2)) := by
    refine continuousOn_tsum (u := fun z : L ↦ Real.exp (-(τ₀ / 2) * (lpNorm p z.1) ^ p))
      (fun z ↦ ?_) (summable_exp_neg_mul_lpNorm_rpow hp ha hL) (fun z τ hτ ↦ ?_)
    · fun_prop
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ (lpNorm p z.1) ^ p := Real.rpow_nonneg (lpNorm_nonneg p z.1) p
      nlinarith [Set.mem_Ici.mp hτ]
  exact (hcont_on.continuousAt hmem).continuousWithinAt

/-- As `τ → 0+`, `latticeTheta p L τ → ∞` whenever `L` is a nontrivial lattice. -/
private theorem tendsto_latticeTheta_nhdsWithin_zero {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) (hne : L ≠ ⊥) :
    Tendsto (fun τ : ℝ ↦ latticeTheta p L τ) (𝓝[>] 0) atTop := by
  have hp0 : 0 < p := by linarith
  have hex : ∃ v₀ ∈ L, v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (eq_bot_iff.mpr fun x hx ↦ h x hx)
  obtain ⟨v₀, hv₀L, hv₀ne⟩ := hex
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℕ := Nat.ceil (max B 0) + 1
  have hM_gt : B < (M : ℝ) := by
    have h1 : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
    have h2 : B ≤ max B 0 := le_max_left B 0
    dsimp [M]; push_cast; linarith
  have hvn_pos : 0 < (lpNorm p v₀) ^ p := Real.rpow_pos_of_pos ((lpNorm_pos_iff hp0).mpr hv₀ne) p
  let K : ℝ := ((2 * M : ℕ) : ℝ) ^ p * (lpNorm p v₀) ^ p
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := Real.log 2 / K
  have hδ_pos : 0 < δ := div_pos (Real.log_pos one_lt_two) hK_pos
  have hIoo : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Set.Ioo 0 δ, hIoo, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ.1
  have hτ_lt : τ < δ := hτ.2
  let S : Finset L := (Finset.range (2 * M)).image fun k : ℕ ↦ ⟨(k : ℤ) • v₀, L.smul_mem k hv₀L⟩
  have hSinj : Set.InjOn (fun k : ℕ ↦ (⟨(k : ℤ) • v₀, L.smul_mem k hv₀L⟩ : L))
      (Finset.range (2 * M) : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    have h1 : ((k₁ : ℝ) • v₀) = ((k₂ : ℝ) • v₀) := by
      have hval : (k₁ : ℤ) • v₀ = (k₂ : ℤ) • v₀ := congr_arg Subtype.val heq
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
        Int.cast_natCast, Int.cast_natCast] at hval
      exact hval
    have hsub : ((k₁ : ℝ) - (k₂ : ℝ)) • v₀ = 0 := by rw [sub_smul, h1, sub_self]
    have hcoeff : (k₁ : ℝ) - (k₂ : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hv₀ne
    exact Nat.cast_injective (sub_eq_zero.mp hcoeff)
  have hScard : S.card = 2 * M := by
    rw [Finset.card_image_of_injOn hSinj, Finset.card_range]
  have hs := summable_exp_neg_mul_lpNorm_rpow hp hτ_pos hL
  have hsum_le : ∑ z ∈ S, Real.exp (-τ * (lpNorm p z.1) ^ p) ≤ latticeTheta p L τ := by
    rw [latticeTheta_def]
    exact hs.sum_le_tsum S fun _ _ ↦ (Real.exp_pos _).le
  have hterm_ge : ∀ z ∈ S, (1 / 2 : ℝ) ≤ Real.exp (-τ * (lpNorm p z.1) ^ p) := by
    intro z hzS
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzS
    have hk_lt : k < 2 * M := Finset.mem_range.mp hk
    have hlp_eq : (lpNorm p ((k : ℤ) • v₀)) ^ p = (k : ℝ) ^ p * (lpNorm p v₀) ^ p := by
      rw [lpNorm_zsmul hp0, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k),
        Real.mul_rpow (Nat.cast_nonneg k) (lpNorm_nonneg p v₀)]
    have hkp_le : (k : ℝ) ^ p ≤ ((2 * M : ℕ) : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk_lt.le) hp0.le
    have harg : -Real.log 2 ≤ -τ * (lpNorm p ((k : ℤ) • v₀)) ^ p := by
      rw [hlp_eq]
      have hleK : (k : ℝ) ^ p * (lpNorm p v₀) ^ p ≤ K :=
        mul_le_mul_of_nonneg_right hkp_le hvn_pos.le
      have hτK : τ * K ≤ Real.log 2 := by
        have := (lt_div_iff₀ hK_pos).mp hτ_lt
        linarith
      nlinarith
    calc (1 / 2 : ℝ)
        = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      _ ≤ Real.exp (-τ * (lpNorm p ((k : ℤ) • v₀)) ^ p) := Real.exp_le_exp.mpr harg
  have hlow : (M : ℝ) ≤ ∑ z ∈ S, Real.exp (-τ * (lpNorm p z.1) ^ p) := by
    calc (M : ℝ)
        = (S.card : ℝ) * (1 / 2 : ℝ) := by rw [hScard]; push_cast; ring
      _ = ∑ _z ∈ S, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, Real.exp (-τ * (lpNorm p z.1) ^ p) := Finset.sum_le_sum hterm_ge
  exact hM_gt.le.trans (hlow.trans hsum_le)

/-- **Attainment of `min_{τ > 0} e^{τ r^p} Θ_p(L, τ)`**: for any nontrivial lattice `L`, `1 ≤ p`,
and `0 < r`, there exists `τ₀ > 0` attaining the global minimum of `e^{τ r^p} Θ_p(L, τ)` over
`τ > 0`. -/
theorem exists_pos_isMinOn_exp_mul_latticeTheta {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {n : ℕ}
    {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) (hne : L ≠ ⊥) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      (∀ τ : ℝ, 0 < τ →
        Real.exp (τ₀ * r ^ p) * latticeTheta p L τ₀ ≤ Real.exp (τ * r ^ p) * latticeTheta p L τ) ∧
      Real.exp (τ₀ * r ^ p) * latticeTheta p L τ₀ =
        sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦
          Real.exp (τ.1 * r ^ p) * latticeTheta p L τ.1) := by
  let F : ℝ → ℝ := fun τ ↦ Real.exp (τ * r ^ p) * latticeTheta p L τ
  have hF_cont : ContinuousOn F (Set.Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_latticeTheta hp hL)
  let M : ℝ := F 1
  have hM_pos : 0 < M := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one
    (one_le_latticeTheta hp one_pos hL))
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  have ht0 := tendsto_latticeTheta_nhdsWithin_zero hp hL hne
  have hev0 : {τ : ℝ | M ≤ latticeTheta p L τ} ∈ 𝓝[>] (0 : ℝ) :=
    ht0.eventually (eventually_ge_atTop M)
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp hev0
  let a : ℝ := min (δ / 2) 1
  have ha_pos : 0 < a := lt_min (half_pos hδ_pos) one_pos
  have ha_le1 : a ≤ 1 := min_le_right _ _
  have hleft : ∀ τ : ℝ, 0 < τ → τ ≤ a → M ≤ F τ := by
    intro τ hτ_pos hτ_le
    have hdist : τ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
      calc τ ≤ a := hτ_le
        _ ≤ δ / 2 := min_le_left _ _
        _ < δ := half_lt_self hδ_pos
    have hθ : M ≤ latticeTheta p L τ := hδ_spec ⟨hdist, hτ_pos⟩
    have hexp1 : 1 ≤ Real.exp (τ * r ^ p) := Real.one_le_exp (mul_nonneg hτ_pos.le hrp_pos.le)
    calc M = 1 * M := (one_mul M).symm
      _ ≤ Real.exp (τ * r ^ p) * latticeTheta p L τ :=
          mul_le_mul hexp1 hθ hM_pos.le (Real.exp_pos _).le
  let b : ℝ := max 1 (Real.log (max M 1) / r ^ p + 1)
  have hb_ge1 : 1 ≤ b := le_max_left _ _
  have hab : a ≤ b := ha_le1.trans hb_ge1
  have hright : ∀ τ : ℝ, b ≤ τ → M ≤ F τ := by
    intro τ hτ_ge
    have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_of_lt_of_le ha_pos hab) hτ_ge
    have hθ1 : 1 ≤ latticeTheta p L τ := one_le_latticeTheta hp hτ_pos hL
    have hexp_ge : M ≤ Real.exp (τ * r ^ p) := by
      have hlog : Real.log (max M 1) ≤ τ * r ^ p := by
        have h1 : Real.log (max M 1) / r ^ p ≤ τ := by
          have : Real.log (max M 1) / r ^ p + 1 ≤ b := le_max_right _ _
          linarith
        exact (div_le_iff₀ hrp_pos).mp h1
      calc M ≤ max M 1 := le_max_left M 1
        _ = Real.exp (Real.log (max M 1)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one
            (le_max_right M 1))).symm
        _ ≤ Real.exp (τ * r ^ p) := Real.exp_le_exp.mpr hlog
    calc M = M * 1 := (mul_one M).symm
      _ ≤ Real.exp (τ * r ^ p) * latticeTheta p L τ :=
          mul_le_mul hexp_ge hθ1 zero_le_one (Real.exp_pos _).le
  have hsub_Ioi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun τ hτ ↦ lt_of_lt_of_le ha_pos hτ.1
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, ha_le1, hb_ge1⟩ (hF_cont.mono hsub_Ioi)
  have hτ₀_pos : 0 < τ₀ := hsub_Ioi hτ₀_mem
  have hτ₀_le_M : F τ₀ ≤ M := hτ₀_min ⟨ha_le1, hb_ge1⟩
  have hglobal : ∀ τ : ℝ, 0 < τ → F τ₀ ≤ F τ := by
    intro τ hτ_pos
    by_cases h1 : τ ≤ a
    · exact hτ₀_le_M.trans (hleft τ hτ_pos h1)
    · by_cases h2 : b ≤ τ
      · exact hτ₀_le_M.trans (hright τ h2)
      · exact hτ₀_min ⟨le_of_not_ge h1, le_of_not_ge h2⟩
  have hbdd : BddBelow (Set.range fun τ : {t : ℝ // 0 < t} ↦ F τ.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨τ, hτ⟩, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (one_le_latticeTheta hp hτ hL))
  refine ⟨τ₀, hτ₀_pos, hglobal, le_antisymm ?_ (csInf_le hbdd ⟨⟨τ₀, hτ₀_pos⟩, rfl⟩)⟩
  refine le_csInf ⟨F τ₀, ⟨τ₀, hτ₀_pos⟩, rfl⟩ ?_
  rintro _ ⟨⟨τ, hτ⟩, rfl⟩
  exact hglobal τ hτ

/-- Attainment of `intPointBoundConst p` at some `τ₀ > 0` for every `1 ≤ p`. -/
theorem exists_pos_intShiftedTheta_eq_intPointBoundConst {p : ℝ} (hp : 1 ≤ p) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ intShiftedTheta p τ₀ = intPointBoundConst p := by
  have hp0 : 0 < p := by linarith
  have hL : IsRankLattice 1 (stdIntLattice 1) := isRankLattice_stdIntLattice 1
  have hne : stdIntLattice 1 ≠ ⊥ := hL.ne_bot le_rfl
  obtain ⟨τ₀, hτ₀_pos, hmin, hsInf⟩ :=
    exists_pos_isMinOn_exp_mul_latticeTheta hp (r := 1 / 2) (by norm_num) hL.isLattice hne
  have hθ_eq : ∀ τ : ℝ, 0 < τ → latticeTheta p (stdIntLattice 1) τ = intTheta p τ := fun τ _ ↦ by
    let e : ℤ ≃ stdIntLattice 1 :=
      { toFun := fun z ↦ ⟨fun _ ↦ (z : ℝ), (mem_stdIntLattice_iff (n := 1)).mpr fun _ ↦ ⟨z, rfl⟩⟩
        invFun := fun v ↦ ((mem_stdIntLattice_iff (n := 1)).mp v.2 0).choose
        left_inv := fun z ↦ Int.cast_injective (((mem_stdIntLattice_iff (n := 1)).mp
          ((mem_stdIntLattice_iff (n := 1)).mpr fun _ ↦ ⟨z, rfl⟩) 0).choose_spec)
        right_inv := fun v ↦ Subtype.ext (funext fun i ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          exact ((mem_stdIntLattice_iff (n := 1)).mp v.2 0).choose_spec) }
    rw [latticeTheta_def, intTheta_def, ← e.tsum_eq]
    refine tsum_congr fun z ↦ ?_
    simp [e, lpNorm_rpow hp0]
  have hrp : (1 / 2 : ℝ) ^ p = 1 / (2 : ℝ) ^ p := by
    rw [one_div, Real.inv_rpow (by norm_num), one_div]
  have hF_eq : ∀ τ : ℝ, 0 < τ →
      Real.exp (τ * (1 / 2 : ℝ) ^ p) * latticeTheta p (stdIntLattice 1) τ =
        intShiftedTheta p τ := fun τ hτ ↦ by
    rw [hθ_eq τ hτ, hrp, mul_one_div, intShiftedTheta_def]
  refine ⟨τ₀, hτ₀_pos, ?_⟩
  rw [← hF_eq τ₀ hτ₀_pos, hsInf, intPointBoundConst_def]
  congr 1
  ext y
  constructor <;> rintro ⟨⟨τ, hτ⟩, rfl⟩
  · exact ⟨⟨τ, hτ⟩, (hF_eq τ hτ).symm⟩
  · exact ⟨⟨τ, hτ⟩, hF_eq τ hτ⟩

end SummabilityAndMin

/-! ### Theorem 2.10 (`thm:ball_point_count`): Point-Counting Bounds and $p_0$ -/

section BallPointCount

/-- Theorem 2.10, part 1 (fixed $\tau > 0$): for any nontrivial lattice $L$, $1 \le p$,
$r \in \mathbb{R}$, and $\tau > 0$, $N_p(L, r) < e^{\tau r^p} \Theta_p(L, \tau)$. -/
theorem closedBallCount_lt_exp_mul_latticeTheta {p r τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ)
    {n : ℕ} {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) (hne : L ≠ ⊥) :
    (closedBallCount p (L : Set (Fin n → ℝ)) r : ℝ) <
      Real.exp (τ * r ^ p) * latticeTheta p L τ := by
  classical
  have hp0 : 0 < p := by linarith
  have hs := summable_exp_neg_mul_lpNorm_rpow hp hτ hL
  have hfinB : {y ∈ (L : Set (Fin n → ℝ)) | lpNorm p y ≤ r}.Finite :=
    finite_inter_lpBall_zero hp0 hL r
  let S : Finset L := (hfinB.preimage Subtype.val_injective.injOn).toFinset
  have hScard : S.card = closedBallCount p (L : Set (Fin n → ℝ)) r := by
    rw [closedBallCount_def, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp [S, and_comm]
  have hex_out : ∃ z₀ : L, z₀ ∉ S := by
    have hex : ∃ v₀ ∈ L, v₀ ≠ 0 := by
      by_contra h; push Not at h; exact hne (eq_bot_iff.mpr fun x hx ↦ h x hx)
    obtain ⟨v₀, hv₀L, hv₀ne⟩ := hex
    have hvn_pos : 0 < lpNorm p v₀ := (lpNorm_pos_iff hp0).mpr hv₀ne
    let k : ℕ := Nat.floor (r / lpNorm p v₀) + 1
    have hk_gt : r < (k : ℝ) * lpNorm p v₀ := by
      have h1 : r / lpNorm p v₀ < (k : ℝ) := by
        dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hvn_pos).mp h1
    refine ⟨⟨(k : ℤ) • v₀, L.smul_mem k hv₀L⟩, fun hmem ↦ ?_⟩
    have hle : lpNorm p ((k : ℤ) • v₀) ≤ r := by
      have := (Set.Finite.mem_toFinset _).mp hmem
      exact this.2
    rw [lpNorm_zsmul hp0, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)] at hle
    linarith
  obtain ⟨z₀, hz₀⟩ := hex_out
  have hstrict_sum :
      ∑ z ∈ S, Real.exp (-τ * (lpNorm p z.1) ^ p) < latticeTheta p L τ := by
    rw [latticeTheta_def]
    have h1 := hs.sum_le_tsum (insert z₀ S) fun _ _ ↦ (Real.exp_pos _).le
    rw [Finset.sum_insert hz₀] at h1
    linarith [Real.exp_pos (-τ * (lpNorm p z₀.1) ^ p)]
  have hterm_ge : ∀ z ∈ S, Real.exp (-τ * r ^ p) ≤ Real.exp (-τ * (lpNorm p z.1) ^ p) := by
    intro z hzS
    have hle : lpNorm p z.1 ≤ r := ((Set.Finite.mem_toFinset _).mp hzS).2
    have hpow : (lpNorm p z.1) ^ p ≤ r ^ p := Real.rpow_le_rpow (lpNorm_nonneg p z.1) hle hp0.le
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hlower :
      (closedBallCount p (L : Set (Fin n → ℝ)) r : ℝ) * Real.exp (-τ * r ^ p) <
        latticeTheta p L τ := by
    calc (closedBallCount p (L : Set (Fin n → ℝ)) r : ℝ) * Real.exp (-τ * r ^ p)
        = (S.card : ℝ) * Real.exp (-τ * r ^ p) := by rw [hScard]
      _ = ∑ _z ∈ S, Real.exp (-τ * r ^ p) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, Real.exp (-τ * (lpNorm p z.1) ^ p) := Finset.sum_le_sum hterm_ge
      _ < latticeTheta p L τ := hstrict_sum
  have hmul := mul_lt_mul_of_pos_left hlower (Real.exp_pos (τ * r ^ p))
  have hcancel : Real.exp (τ * r ^ p) *
      ((closedBallCount p (L : Set (Fin n → ℝ)) r : ℝ) * Real.exp (-τ * r ^ p)) =
      (closedBallCount p (L : Set (Fin n → ℝ)) r : ℝ) := by
    rw [mul_left_comm, ← Real.exp_add]
    simp
  rwa [hcancel] at hmul

/-- Theorem 2.10, part 1:
for any nontrivial lattice $L \subseteq \mathbb{R}^n$, $1 \le p$, and $r > 0$,
$N_p(L, r) < \min_{\tau > 0} e^{\tau r^p} \Theta_p(L, \tau)$. -/
theorem closedBallCount_lt_sInf_exp_mul_latticeTheta {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {n : ℕ}
    {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) (hne : L ≠ ⊥) :
    (closedBallCount p (L : Set (Fin n → ℝ)) r : ℝ) <
      sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦
        Real.exp (τ.1 * r ^ p) * latticeTheta p L τ.1) := by
  obtain ⟨τ₀, hτ₀, _, hmin⟩ := exists_pos_isMinOn_exp_mul_latticeTheta hp hr hL hne
  rw [← hmin]
  exact closedBallCount_lt_exp_mul_latticeTheta hp hτ₀ hL hne

/-- `openBallCount` is bounded above by `closedBallCount` on any discrete lattice. -/
theorem openBallCount_le_closedBallCount {p : ℝ} (hp : 0 < p) {n : ℕ}
    {L : Submodule ℤ (Fin n → ℝ)} (hL : IsLattice L) (r : ℝ) :
    openBallCount p (L : Set (Fin n → ℝ)) r ≤ closedBallCount p (L : Set (Fin n → ℝ)) r := by
  rw [openBallCount_def, closedBallCount_def]
  exact Set.ncard_le_ncard (fun _ hx ↦ ⟨hx.1, hx.2.le⟩) (finite_inter_lpBall_zero hp hL r)

private lemma tsum_prod_fin_eq_pow {α : Type*} {f : α → ℝ} (hf : Summable f) (n : ℕ) :
    (∑' z : Fin n → α, ∏ i : Fin n, f (z i)) = (∑' a : α, f a) ^ n ∧
      Summable fun z : Fin n → α ↦ ∏ i : Fin n, f (z i) := by
  induction n with
  | zero =>
    constructor
    · rw [tsum_fintype]; simp
    · exact Summable.of_finite
  | succ k ih =>
    let eqv : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun z ↦ (z 0, fun i ↦ z i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun z ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    have hsplit : ∀ x : α × (Fin k → α),
        (∏ i : Fin (k + 1), f (eqv.symm x i)) = f x.1 * ∏ i : Fin k, f (x.2 i) :=
      fun ⟨_, _⟩ ↦ by simp [eqv, Fin.prod_univ_succ]
    have hprod_summ : Summable fun x : α × (Fin k → α) ↦ f x.1 * ∏ i : Fin k, f (x.2 i) :=
      summable_mul_of_summable_norm hf.norm ih.2.norm
    have hsumm : Summable fun z : Fin (k + 1) → α ↦ ∏ i : Fin (k + 1), f (z i) := by
      rw [← eqv.symm.summable_iff]
      simpa only [Function.comp_def, hsplit] using hprod_summ
    refine ⟨?_, hsumm⟩
    rw [← eqv.symm.tsum_eq]
    simp_rw [hsplit]
    rw [(tsum_mul_tsum_of_summable_norm hf.norm ih.2.norm).symm, ih.1, pow_succ']

/-- Factorization (Equation (1)):
$\Theta_p(\mathbb{Z}^n, \tau) = \Theta_p(\mathbb{Z}, \tau)^n$ for $1 \le p$ and $\tau > 0$. -/
theorem latticeTheta_stdIntLattice {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) (n : ℕ) :
    latticeTheta p (stdIntLattice n) τ = (intTheta p τ) ^ n := by
  have hp0 : 0 < p := by linarith
  let e : (Fin n → ℤ) ≃ stdIntLattice n :=
    { toFun := fun z ↦ ⟨fun i ↦ (z i : ℝ), mem_stdIntLattice_iff.mpr fun i ↦ ⟨z i, rfl⟩⟩
      invFun := fun v i ↦ (mem_stdIntLattice_iff.mp v.2 i).choose
      left_inv := fun z ↦ funext fun i ↦
        Int.cast_injective ((mem_stdIntLattice_iff.mp
          (mem_stdIntLattice_iff.mpr fun j ↦ ⟨z j, rfl⟩) i).choose_spec)
      right_inv := fun v ↦ Subtype.ext (funext fun i ↦
        (mem_stdIntLattice_iff.mp v.2 i).choose_spec) }
  rw [latticeTheta_def, ← e.tsum_eq]
  have hprod : (fun z : Fin n → ℤ ↦ Real.exp (-τ * (lpNorm p (e z : Fin n → ℝ)) ^ p)) =
      fun z : Fin n → ℤ ↦ ∏ i : Fin n, Real.exp (-τ * |(z i : ℝ)| ^ p) := by
    funext z
    rw [lpNorm_rpow hp0, Finset.mul_sum, Real.exp_sum]
    rfl
  rw [hprod, (tsum_prod_fin_eq_pow (summable_intTheta hp hτ) n).1, intTheta_def]

/-- Theorem 2.10, part 2:
for any $p \ge 1$ and $n \ge 1$, $N_p(\mathbb{Z}^n, n^{1/p} / 2) < c_p^n$. -/
theorem closedBallCount_stdIntLattice_lt_pow_intPointBoundConst {p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) :
    (closedBallCount p (stdIntLattice n : Set (Fin n → ℝ)) ((n : ℝ) ^ (1 / p) / 2) : ℝ) <
      (intPointBoundConst p) ^ n := by
  have hp0 : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨τ₀, hτ₀_pos, hτ₀_eq⟩ := exists_pos_intShiftedTheta_eq_intPointBoundConst hp
  have hL : IsRankLattice n (stdIntLattice n) := isRankLattice_stdIntLattice n
  have hlt := closedBallCount_lt_exp_mul_latticeTheta (r := (n : ℝ) ^ (1 / p) / 2)
    hp hτ₀_pos hL.isLattice (hL.ne_bot hn)
  rw [latticeTheta_stdIntLattice hp hτ₀_pos n] at hlt
  have hrp : ((n : ℝ) ^ (1 / p) / 2) ^ p = (n : ℝ) / (2 : ℝ) ^ p := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hn_pos.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hrp] at hlt
  rw [← hτ₀_eq, intShiftedTheta_def, mul_pow, ← Real.exp_nat_mul]
  have hexp_eq : τ₀ * ((n : ℝ) / (2 : ℝ) ^ p) = (n : ℝ) * (τ₀ / (2 : ℝ) ^ p) := by ring
  rwa [hexp_eq] at hlt

/-- Open-ball version of Theorem 2.10, part 2:
$N_p^o(\mathbb{Z}^n, n^{1/p} / 2) < c_p^n$ for all $p \ge 1$ and $n \ge 1$. -/
theorem openBallCount_stdIntLattice_lt_pow_intPointBoundConst {p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) :
    (openBallCount p (stdIntLattice n : Set (Fin n → ℝ)) ((n : ℝ) ^ (1 / p) / 2) : ℝ) <
      (intPointBoundConst p) ^ n := by
  have hle : openBallCount p (stdIntLattice n : Set (Fin n → ℝ)) ((n : ℝ) ^ (1 / p) / 2) ≤
      closedBallCount p (stdIntLattice n : Set (Fin n → ℝ)) ((n : ℝ) ^ (1 / p) / 2) :=
    openBallCount_le_closedBallCount (by linarith) (isRankLattice_stdIntLattice n).isLattice _
  exact lt_of_le_of_lt (Nat.cast_le.mpr hle)
    (closedBallCount_stdIntLattice_lt_pow_intPointBoundConst hp hn)

end BallPointCount

/-! ### Properties of $c_p$, Existence and Uniqueness of $p_0$, and $\lim_{p \to \infty} c_p = 1$ -/

section CriticalExponent

private lemma bddBelow_range_intShiftedTheta (p : ℝ) :
    BddBelow (Set.range fun τ : {t : ℝ // 0 < t} ↦ intShiftedTheta p τ.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨τ, _⟩, rfl⟩
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Lower bound `1 ≤ intPointBoundConst p` for all `1 ≤ p`. -/
theorem one_le_intPointBoundConst {p : ℝ} (hp : 1 ≤ p) : 1 ≤ intPointBoundConst p := by
  obtain ⟨τ₀, hτ₀, hmin⟩ := exists_pos_intShiftedTheta_eq_intPointBoundConst hp
  rw [← hmin, intShiftedTheta_def]
  have h1 : 1 ≤ Real.exp (τ₀ / (2 : ℝ) ^ p) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ intTheta p τ₀ := by
    rw [intTheta_eq_one_add_two_mul_tsum hp hτ₀]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-τ₀ * ((n + 1 : ℕ) : ℝ) ^ p) :=
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    linarith
  nlinarith

/-- Strict positivity `0 < intPointBoundConst p` for all `1 ≤ p`. -/
theorem intPointBoundConst_pos {p : ℝ} (hp : 1 ≤ p) : 0 < intPointBoundConst p :=
  lt_of_lt_of_le zero_lt_one (one_le_intPointBoundConst hp)

/-- For fixed `τ > 0`, `p ↦ intShiftedTheta p τ` is strictly decreasing on `[1, ∞)`. -/
theorem intShiftedTheta_strictAntiOn {τ : ℝ} (hτ : 0 < τ) :
    StrictAntiOn (fun p : ℝ ↦ intShiftedTheta p τ) (Set.Ici 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  dsimp only
  rw [intShiftedTheta_def, intShiftedTheta_def]
  have h2lt : (2 : ℝ) ^ p₁ < (2 : ℝ) ^ p₂ :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
  have hexp_lt : Real.exp (τ / (2 : ℝ) ^ p₂) < Real.exp (τ / (2 : ℝ) ^ p₁) := by
    apply Real.exp_lt_exp.mpr
    exact div_lt_div_of_pos_left hτ (Real.rpow_pos_of_pos two_pos p₁) h2lt
  have hθ_le : intTheta p₂ τ ≤ intTheta p₁ τ := by
    rw [intTheta_eq_one_add_two_mul_tsum hp₂ hτ, intTheta_eq_one_add_two_mul_tsum hp₁ hτ]
    have htsum_le :
        (∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ p₂)) ≤
          ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ p₁) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_intTheta_succ hp₂ hτ)
        (summable_intTheta_succ hp₁ hτ)
      apply Real.exp_le_exp.mpr
      have h1_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hrp := Real.rpow_le_rpow_of_exponent_le h1_le hlt.le
      nlinarith
    linarith
  have hθ2_pos : 0 < intTheta p₂ τ := by
    rw [intTheta_eq_one_add_two_mul_tsum hp₂ hτ]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ p₂) :=
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    linarith
  exact (mul_lt_mul_of_pos_right hexp_lt hθ2_pos).trans_le
    (mul_le_mul_of_nonneg_left hθ_le (Real.exp_pos _).le)

/-- `intPointBoundConst` is strictly decreasing on `[1, ∞)`. -/
theorem intPointBoundConst_strictAntiOn : StrictAntiOn intPointBoundConst (Set.Ici 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  obtain ⟨τ₁, hτ₁_pos, hτ₁_eq⟩ := exists_pos_intShiftedTheta_eq_intPointBoundConst hp₁
  have hle : intPointBoundConst p₂ ≤ intShiftedTheta p₂ τ₁ := by
    rw [intPointBoundConst_def]
    exact csInf_le (bddBelow_range_intShiftedTheta p₂) ⟨⟨τ₁, hτ₁_pos⟩, rfl⟩
  exact hle.trans_lt (hτ₁_eq ▸ intShiftedTheta_strictAntiOn hτ₁_pos hp₁ hp₂ hlt)

/-- Geometric tail upper bound for `intTheta p τ`: for `1 ≤ p` and `0 < τ`,
`intTheta p τ ≤ 1 + 2 * Real.exp (-τ) / (1 - Real.exp (-τ))`. -/
theorem intTheta_le_geom {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) :
    intTheta p τ ≤ 1 + 2 * Real.exp (-τ) / (1 - Real.exp (-τ)) := by
  rw [intTheta_eq_one_add_two_mul_tsum hp hτ]
  have hr_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
  have hr_lt1 : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs_geom : Summable fun n : ℕ ↦ (Real.exp (-τ)) ^ (n + 1) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).comp_injective Nat.succ_injective
  have htsum_le :
      (∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ p)) ≤
        ∑' n : ℕ, (Real.exp (-τ)) ^ (n + 1) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_intTheta_succ hp hτ) hs_geom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpow : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hp
    nlinarith
  have hgeom_eq :
      (∑' n : ℕ, (Real.exp (-τ)) ^ (n + 1)) = Real.exp (-τ) / (1 - Real.exp (-τ)) := by
    have hpow : (fun n : ℕ ↦ (Real.exp (-τ)) ^ (n + 1)) =
        fun n : ℕ ↦ Real.exp (-τ) * (Real.exp (-τ)) ^ n := by
      funext n; rw [pow_succ']
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, ← div_eq_mul_inv]
  rw [hgeom_eq] at htsum_le
  rw [mul_div_assoc]
  linarith

/-- For all `1 ≤ p`, `intPointBoundConst p < 4`. -/
private theorem intPointBoundConst_lt_four {p : ℝ} (hp : 1 ≤ p) : intPointBoundConst p < 4 := by
  have hle : intPointBoundConst p ≤ intShiftedTheta 1 2 := by
    have h1 : intPointBoundConst p ≤ intShiftedTheta p 2 := by
      rw [intPointBoundConst_def]
      exact csInf_le (bddBelow_range_intShiftedTheta p) ⟨⟨2, two_pos⟩, rfl⟩
    rcases eq_or_lt_of_le hp with rfl | hgt
    · exact h1
    · exact h1.trans (intShiftedTheta_strictAntiOn two_pos le_rfl hp hgt).le
  have hbound : intShiftedTheta 1 2 ≤
      Real.exp 1 * (1 + 2 * Real.exp (-2) / (1 - Real.exp (-2))) := by
    rw [intShiftedTheta_def]
    have hpow : (2 : ℝ) / (2 : ℝ) ^ (1 : ℝ) = 1 := by norm_num
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (intTheta_le_geom le_rfl two_pos) (Real.exp_pos 1).le
  have he_lo : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he2_lo : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have heneg2_lt : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hfrac : 2 * Real.exp (-2) / (1 - Real.exp (-2)) < 1 / 3 := by
    have hpos : 0 < 1 - Real.exp (-2) := by linarith
    rw [div_lt_iff₀ hpos]
    linarith
  have hprod : Real.exp 1 * (1 + 2 * Real.exp (-2) / (1 - Real.exp (-2))) < 4 := by
    nlinarith
  exact (hle.trans hbound).trans_lt hprod

/-- Lower bound at $p = 2$: $2 < c_2$, proved via Jacobi–Poisson summation
(`Real.tsum_exp_neg_mul_int_sq`). -/
theorem two_lt_intPointBoundConst_two : 2 < intPointBoundConst 2 := by
  obtain ⟨τ₀, hτ₀_pos, hτ₀_eq⟩ := exists_pos_intShiftedTheta_eq_intPointBoundConst (p := 2)
    (by norm_num)
  rw [← hτ₀_eq, intShiftedTheta_def]
  have hpois := Real.tsum_exp_neg_mul_int_sq (a := τ₀ / Real.pi) (div_pos hτ₀_pos Real.pi_pos)
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * (τ₀ / Real.pi) * (n : ℝ) ^ 2)) = intTheta 2 τ₀ := by
    rw [intTheta_def]
    refine tsum_congr fun z ↦ ?_
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [Real.rpow_two, sq_abs]
    field_simp [hpi]
  have hrhs_ge : 1 ≤ ∑' n : ℤ, Real.exp (-Real.pi / (τ₀ / Real.pi) * (n : ℝ) ^ 2) := by
    have hτ' : 0 < Real.pi / (τ₀ / Real.pi) := div_pos Real.pi_pos (div_pos hτ₀_pos Real.pi_pos)
    have hs : Summable fun n : ℤ ↦ Real.exp (-Real.pi / (τ₀ / Real.pi) * (n : ℝ) ^ 2) := by
      have h1 := summable_intTheta (p := 2) (by norm_num) hτ'
      refine h1.congr fun n ↦ ?_
      congr 1
      rw [Real.rpow_two, sq_abs, neg_div]
    have h0 : Real.exp (-Real.pi / (τ₀ / Real.pi) * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
    rw [← h0]
    exact hs.le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le
  have hθ_ge : Real.sqrt (Real.pi / τ₀) ≤ intTheta 2 τ₀ := by
    rw [← hlhs, hpois]
    have hinv : 1 / (τ₀ / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi / τ₀) := by
      rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
    rw [hinv]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hrhs_ge
  have hexp_ge : Real.exp 1 * (τ₀ / 2) ≤ Real.exp (τ₀ / 2) := by
    have h := Real.add_one_le_exp (τ₀ / 2 - 1)
    have h1 : τ₀ / 2 ≤ Real.exp (τ₀ / 2) / Real.exp 1 := by
      rw [← Real.exp_sub]
      linarith
    exact (le_div_iff₀ (Real.exp_pos 1)).mp h1 |>.trans_eq (by ring) |>
      fun h' ↦ (mul_comm (τ₀ / 2) (Real.exp 1)) ▸ h'
  have hsq_gt : (4 : ℝ) < (Real.exp (τ₀ / (2 : ℝ) ^ (2 : ℝ)) * intTheta 2 τ₀) ^ 2 := by
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h22, mul_pow, ← Real.exp_nat_mul]
    have h24 : (2 : ℕ) * (τ₀ / 4) = τ₀ / 2 := by push_cast; ring
    rw [h24]
    have hθ_sq : Real.pi / τ₀ ≤ (intTheta 2 τ₀) ^ 2 := by
      rw [← Real.sq_sqrt (div_pos Real.pi_pos hτ₀_pos).le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hθ_ge 2
    have hmul_ge : Real.exp 1 * Real.pi / 2 ≤ Real.exp (τ₀ / 2) * (intTheta 2 τ₀) ^ 2 := by
      calc Real.exp 1 * Real.pi / 2
          = (Real.exp 1 * (τ₀ / 2)) * (Real.pi / τ₀) := by field_simp [hτ₀_pos.ne']
        _ ≤ Real.exp (τ₀ / 2) * (intTheta 2 τ₀) ^ 2 :=
            mul_le_mul hexp_ge hθ_sq (div_pos Real.pi_pos hτ₀_pos).le (Real.exp_pos _).le
    have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    nlinarith
  have hpos_val : 0 ≤ Real.exp (τ₀ / (2 : ℝ) ^ (2 : ℝ)) * intTheta 2 τ₀ :=
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  nlinarith

/-- Upper bound at $p = 3$: $c_3 < 2$. -/
theorem intPointBoundConst_three_lt_two : intPointBoundConst 3 < 2 := by
  have hle : intPointBoundConst 3 ≤ intShiftedTheta 3 3 := by
    rw [intPointBoundConst_def]
    exact csInf_le (bddBelow_range_intShiftedTheta 3) ⟨⟨3, by norm_num⟩, rfl⟩
  have hbound : intShiftedTheta 3 3 ≤
      Real.exp (3 / 8) * (1 + 2 * Real.exp (-3) / (1 - Real.exp (-3))) := by
    rw [intShiftedTheta_def]
    have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [h23]
    exact mul_le_mul_of_nonneg_left (intTheta_le_geom (by norm_num) (by norm_num))
      (Real.exp_pos _).le
  have he_lo : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he3_lo : (19 : ℝ) < Real.exp 3 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hsq : (7.29 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    rw [h3, pow_succ]
    nlinarith
  have heneg3_lt : Real.exp (-3) < 1 / 19 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
    linarith
  have hfrac : 2 * Real.exp (-3) / (1 - Real.exp (-3)) < 1 / 8 := by
    have hpos : 0 < 1 - Real.exp (-3) := by linarith
    rw [div_lt_iff₀ hpos]
    linarith
  have hexp38 : Real.exp (3 / 8) < 1.7 := by
    have h1 : Real.exp (3 / 8) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h17 : Real.exp (1 / 2) < 1.7 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hprod : Real.exp (3 / 8) * (1 + 2 * Real.exp (-3) / (1 - Real.exp (-3))) < 2 := by
    nlinarith [Real.exp_pos (3 / 8 : ℝ)]
  exact (hle.trans hbound).trans_lt hprod

/-- Continuity of `p ↦ intPointBoundConst p` on `[1, ∞)`. -/
theorem continuousOn_intPointBoundConst : ContinuousOn intPointBoundConst (Set.Ici 1) := by
  intro p₀ hp₀
  have hp₀1 : 1 ≤ p₀ := Set.mem_Ici.mp hp₀
  let P : ℝ := p₀ + 1
  have hP1 : 1 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  let a : ℝ := Real.log (5 / 4) / (2 : ℝ) ^ P
  have ha_pos : 0 < a := div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos two_pos P)
  let b : ℝ := Real.log 4 * (2 : ℝ) ^ P
  have hb_pos : 0 < b := mul_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos two_pos P)
  have hab : a ≤ b := by
    have hlog_le : Real.log (5 / 4 : ℝ) ≤ Real.log 4 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2P_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P := Real.one_le_rpow one_le_two hPpos.le
    calc a = Real.log (5 / 4 : ℝ) / (2 : ℝ) ^ P := rfl
      _ ≤ Real.log 4 / 1 := div_le_div₀ (Real.log_nonneg (by norm_num)) hlog_le one_pos h2P_ge1
      _ = Real.log 4 * 1 := by ring
      _ ≤ Real.log 4 * (2 : ℝ) ^ P :=
          mul_le_mul_of_nonneg_left h2P_ge1 (Real.log_nonneg (by norm_num))
  have hmin_in : ∀ p ∈ Set.Icc (1 : ℝ) P,
      ∃ τ₀ ∈ Set.Icc a b, intShiftedTheta p τ₀ = intPointBoundConst p := by
    intro p hpI
    have hp1 : 1 ≤ p := hpI.1
    have hpP : p ≤ P := hpI.2
    obtain ⟨τ₀, hτ₀_pos, hτ₀_eq⟩ := exists_pos_intShiftedTheta_eq_intPointBoundConst hp1
    have hlt4 : intShiftedTheta p τ₀ < 4 := hτ₀_eq.symm ▸ intPointBoundConst_lt_four hp1
    have ha_le_τ₀ : a ≤ τ₀ := by
      by_contra hlt
      push Not at hlt
      have hs := summable_intTheta hp1 hτ₀_pos
      let S5 : Finset ℤ := Finset.Icc (-2) 2
      have hS5_card : S5.card = 5 := by decide
      have hsum_le : ∑ z ∈ S5, Real.exp (-τ₀ * |(z : ℝ)| ^ p) ≤ intTheta p τ₀ := by
        rw [intTheta_def]
        exact hs.sum_le_tsum S5 fun _ _ ↦ (Real.exp_pos _).le
      have hterm_ge : ∀ z ∈ S5, (4 / 5 : ℝ) ≤ Real.exp (-τ₀ * |(z : ℝ)| ^ p) := by
        intro z hz
        have hz_abs : |(z : ℝ)| ≤ 2 := by
          have hmem := Finset.mem_Icc.mp hz
          exact_mod_cast abs_le.mpr hmem
        have hz_pow : |(z : ℝ)| ^ p ≤ (2 : ℝ) ^ P := by
          calc |(z : ℝ)| ^ p
              ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (abs_nonneg _) hz_abs (by linarith)
            _ ≤ (2 : ℝ) ^ P := Real.rpow_le_rpow_of_exponent_le one_le_two hpP
        have hτ2P : τ₀ * (2 : ℝ) ^ P ≤ Real.log (5 / 4) := by
          have := (lt_div_iff₀ (Real.rpow_pos_of_pos two_pos P)).mp hlt
          linarith
        have harg : -Real.log (5 / 4) ≤ -τ₀ * |(z : ℝ)| ^ p := by nlinarith
        calc (4 / 5 : ℝ)
            = Real.exp (-Real.log (5 / 4)) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          _ ≤ Real.exp (-τ₀ * |(z : ℝ)| ^ p) := Real.exp_le_exp.mpr harg
      have hθ_ge4 : 4 ≤ intTheta p τ₀ := by
        calc (4 : ℝ) = (S5.card : ℝ) * (4 / 5 : ℝ) := by rw [hS5_card]; norm_num
          _ = ∑ _z ∈ S5, (4 / 5 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ S5, Real.exp (-τ₀ * |(z : ℝ)| ^ p) := Finset.sum_le_sum hterm_ge
          _ ≤ intTheta p τ₀ := hsum_le
      have hexp1 : 1 ≤ Real.exp (τ₀ / (2 : ℝ) ^ p) := Real.one_le_exp (by positivity)
      rw [intShiftedTheta_def] at hlt4
      nlinarith
    have hτ₀_le_b : τ₀ ≤ b := by
      by_contra hgt
      push Not at hgt
      have hθ_ge1 : 1 ≤ intTheta p τ₀ := by
        rw [intTheta_eq_one_add_two_mul_tsum hp1 hτ₀_pos]
        have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-τ₀ * ((n + 1 : ℕ) : ℝ) ^ p) :=
          tsum_nonneg fun _ ↦ (Real.exp_pos _).le
        linarith
      have h2p_le : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ P := Real.rpow_le_rpow_of_exponent_le one_le_two hpP
      have harg : Real.log 4 ≤ τ₀ / (2 : ℝ) ^ p := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos two_pos p)]
        have h1 : Real.log 4 * (2 : ℝ) ^ p ≤ Real.log 4 * (2 : ℝ) ^ P :=
          mul_le_mul_of_nonneg_left h2p_le (Real.log_nonneg (by norm_num))
        linarith
      have hexp4 : 4 ≤ Real.exp (τ₀ / (2 : ℝ) ^ p) := by
        calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (τ₀ / (2 : ℝ) ^ p) := Real.exp_le_exp.mpr harg
      rw [intShiftedTheta_def] at hlt4
      nlinarith
    exact ⟨τ₀, ⟨ha_le_τ₀, hτ₀_le_b⟩, hτ₀_eq⟩
  have hjoint : ContinuousOn (fun q : ℝ × ℝ ↦ intShiftedTheta q.1 q.2)
      (Set.Icc (1 : ℝ) P ×ˢ Set.Icc a b) := by
    have hθ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ intTheta q.1 q.2)
        (Set.Icc (1 : ℝ) P ×ˢ Set.Icc a b) := by
      refine continuousOn_tsum (u := fun z : ℤ ↦ Real.exp (-a * |(z : ℝ)| ^ (1 : ℝ)))
        (fun z ↦ ?_) (summable_intTheta le_rfl ha_pos) (fun z q hq ↦ ?_)
      · rcases eq_or_ne z 0 with rfl | hz0
        · refine (continuousOn_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
          have hq1 : (0 : ℝ) < q.1 := lt_of_lt_of_le zero_lt_one hq.1.1
          simp [Real.zero_rpow hq1.ne']
        · have habs_pos : 0 < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz0)
          refine ContinuousOn.rexp (ContinuousOn.mul continuousOn_snd.neg ?_)
          exact continuousOn_const.rpow continuousOn_fst (fun _ _ ↦ Or.inl habs_pos.ne')
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        rcases eq_or_ne z 0 with rfl | hz0
        · have hq1 : (0 : ℝ) < q.1 := lt_of_lt_of_le zero_lt_one hq.1.1
          simp [Real.zero_rpow hq1.ne']
        · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
          have hrpow : |(z : ℝ)| ^ (1 : ℝ) ≤ |(z : ℝ)| ^ q.1 :=
            Real.rpow_le_rpow_of_exponent_le hz1 hq.1.1
          have hmul_le : a * |(z : ℝ)| ^ (1 : ℝ) ≤ q.2 * |(z : ℝ)| ^ q.1 :=
            mul_le_mul hq.2.1 hrpow (by positivity) (lt_of_lt_of_le ha_pos hq.2.1).le
          linarith
    have hexp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (q.2 / (2 : ℝ) ^ q.1))
        (Set.Icc (1 : ℝ) P ×ˢ Set.Icc a b) := by
      refine ContinuousOn.rexp
        (continuousOn_snd.div ?_ (fun _ _ ↦ (Real.rpow_pos_of_pos two_pos _).ne'))
      exact continuousOn_const.rpow continuousOn_fst (fun _ _ ↦ Or.inl two_ne_zero)
    exact hexp_cont.mul hθ_cont
  have huc : UniformContinuousOn (fun q : ℝ × ℝ ↦ intShiftedTheta q.1 q.2)
      (Set.Icc (1 : ℝ) P ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun p hpI hdist ↦ ?_⟩
  have hp1 : 1 ≤ p := Set.mem_Ici.mp hpI
  have hpP : p ≤ P := by
    have hlt1 : |p - p₀| < 1 :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
    linarith [(abs_lt.mp hlt1).2]
  have hdistδ : dist p p₀ < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  obtain ⟨τ₀, hτ₀, hτ₀_eq⟩ := hmin_in p₀ ⟨hp₀1, by linarith⟩
  obtain ⟨τ₁, hτ₁, hτ₁_eq⟩ := hmin_in p ⟨hp1, hpP⟩
  have hle1 : intPointBoundConst p ≤ intShiftedTheta p τ₀ := by
    rw [intPointBoundConst_def]
    exact csInf_le (bddBelow_range_intShiftedTheta p) ⟨⟨τ₀, lt_of_lt_of_le ha_pos hτ₀.1⟩, rfl⟩
  have hle2 : intPointBoundConst p₀ ≤ intShiftedTheta p₀ τ₁ := by
    rw [intPointBoundConst_def]
    exact csInf_le (bddBelow_range_intShiftedTheta p₀) ⟨⟨τ₁, lt_of_lt_of_le ha_pos hτ₁.1⟩, rfl⟩
  have hd1 : dist (intShiftedTheta p τ₀) (intShiftedTheta p₀ τ₀) < ε := by
    refine hδ (p, τ₀) ⟨⟨hp1, hpP⟩, hτ₀⟩ (p₀, τ₀) ⟨⟨hp₀1, by linarith⟩, hτ₀⟩ ?_
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdistδ
  have hd2 : dist (intShiftedTheta p τ₁) (intShiftedTheta p₀ τ₁) < ε := by
    refine hδ (p, τ₁) ⟨⟨hp1, hpP⟩, hτ₁⟩ (p₀, τ₁) ⟨⟨hp₀1, by linarith⟩, hτ₁⟩ ?_
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdistδ
  rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
  rw [hτ₀_eq] at hd1
  rw [hτ₁_eq] at hd2
  exact ⟨by linarith, by linarith⟩

/-- **Existence and uniqueness of $p_0 \in (2, 3)$ with $c_{p_0} = 2$**
(Theorem 2.10, part 3). -/
theorem existsUnique_znCriticalP :
    ∃! p₀ : ℝ, 1 ≤ p₀ ∧ intPointBoundConst p₀ = 2 := by
  have hcont : ContinuousOn intPointBoundConst (Set.Icc (2 : ℝ) 3) :=
    continuousOn_intPointBoundConst.mono fun x hx ↦ Set.mem_Ici.mpr (by linarith [hx.1])
  have h2mem : (2 : ℝ) ∈ Set.Icc (intPointBoundConst 3) (intPointBoundConst 2) :=
    ⟨intPointBoundConst_three_lt_two.le, two_lt_intPointBoundConst_two.le⟩
  obtain ⟨p₀, hp₀I, hp₀_eq⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) hcont h2mem
  have hp₀1 : 1 ≤ p₀ := by linarith [hp₀I.1]
  refine ⟨p₀, ⟨hp₀1, hp₀_eq⟩, ?_⟩
  rintro p' ⟨hp'1, hp'_eq⟩
  exact intPointBoundConst_strictAntiOn.injOn (Set.mem_Ici.mpr hp'1) (Set.mem_Ici.mpr hp₀1)
    (hp'_eq.trans hp₀_eq.symm)

/-- The unique critical exponent $p_0 \in (2, 3)$ satisfying $c_{p_0} = 2$. -/
noncomputable def znCriticalP : ℝ :=
  existsUnique_znCriticalP.choose

/-- `1 ≤ znCriticalP` and `intPointBoundConst znCriticalP = 2`. -/
theorem znCriticalP_spec : 1 ≤ znCriticalP ∧ intPointBoundConst znCriticalP = 2 :=
  existsUnique_znCriticalP.choose_spec.1

/-- Uniqueness characterization of `znCriticalP`. -/
theorem eq_znCriticalP_of_intPointBoundConst_eq_two {p : ℝ} (hp : 1 ≤ p)
    (heq : intPointBoundConst p = 2) : p = znCriticalP :=
  existsUnique_znCriticalP.choose_spec.2 p ⟨hp, heq⟩

/-- `2 < znCriticalP` and `znCriticalP < 3`. -/
theorem znCriticalP_mem_Ioo : 2 < znCriticalP ∧ znCriticalP < 3 := by
  have hspec := znCriticalP_spec
  constructor
  · by_contra hle
    push Not at hle
    have hge : intPointBoundConst 2 ≤ intPointBoundConst znCriticalP :=
      intPointBoundConst_strictAntiOn.antitoneOn (Set.mem_Ici.mpr hspec.1)
        (Set.mem_Ici.mpr (by norm_num)) hle
    linarith [two_lt_intPointBoundConst_two, hspec.2]
  · by_contra hge
    push Not at hge
    have hle : intPointBoundConst znCriticalP ≤ intPointBoundConst 3 :=
      intPointBoundConst_strictAntiOn.antitoneOn (Set.mem_Ici.mpr (by norm_num))
        (Set.mem_Ici.mpr hspec.1) hge
    linarith [intPointBoundConst_three_lt_two, hspec.2]

private lemma two_lt_intPointBoundConst_pLo : (2 : ℝ) < intPointBoundConst (2.13965 : ℝ) := by
  obtain ⟨τ₀, hτ₀_pos, hτ₀_eq⟩ :=
    exists_pos_intShiftedTheta_eq_intPointBoundConst (p := 2.13965) (by norm_num)
  rw [← hτ₀_eq, intShiftedTheta_def, intTheta_eq_one_add_two_mul_tsum (by norm_num) hτ₀_pos]
  exact two_lt_shiftedSeries_pLo (summable_intTheta_succ (by norm_num) hτ₀_pos)

private lemma intPointBoundConst_pHi_lt_two : intPointBoundConst (2.13975 : ℝ) < 2 := by
  have hle : intPointBoundConst (2.13975 : ℝ) ≤ intShiftedTheta 2.13975 1.9265 := by
    rw [intPointBoundConst_def]
    exact csInf_le (bddBelow_range_intShiftedTheta 2.13975) ⟨⟨1.9265, by norm_num⟩, rfl⟩
  have hsh_lt : intShiftedTheta 2.13975 1.9265 < 2 := by
    rw [intShiftedTheta_def, intTheta_eq_one_add_two_mul_tsum (by norm_num) (by norm_num)]
    exact shiftedSeries_pHi_lt_two (summable_intTheta_succ (by norm_num) (by norm_num))
  exact hle.trans_lt hsh_lt

/-- Explicit numerical enclosure of `znCriticalP` (Theorem 2.10, part 3):
`2.13965 < znCriticalP < 2.13975`. -/
theorem znCriticalP_mem_approx : (2.13965 : ℝ) < znCriticalP ∧ znCriticalP < 2.13975 := by
  have hspec := znCriticalP_spec
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    linarith [intPointBoundConst_strictAntiOn.antitoneOn (Set.mem_Ici.mpr hspec.1)
      (Set.mem_Ici.mpr (by norm_num)) hle, two_lt_intPointBoundConst_pLo, hspec.2]
  · by_contra hge; push Not at hge
    linarith [intPointBoundConst_strictAntiOn.antitoneOn (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr hspec.1) hge, intPointBoundConst_pHi_lt_two, hspec.2]

/-- Decimal approximation of the critical exponent $p_0 \approx 2.1397$
(Theorem 2.10, part 3): $|p_0 - 2.1397| < 0.00005$. -/
theorem abs_znCriticalP_sub_lt : |znCriticalP - 2.1397| < 0.00005 := by
  obtain ⟨hlo, hhi⟩ := znCriticalP_mem_approx
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Theorem 2.10, part 3:
for every $p > p_0$, $0 < c_p < 2$. -/
theorem intPointBoundConst_lt_two_of_gt_znCriticalP {p : ℝ} (hp : znCriticalP < p) :
    0 < intPointBoundConst p ∧ intPointBoundConst p < 2 := by
  have hspec := znCriticalP_spec
  have hp1 : 1 ≤ p := le_trans hspec.1 hp.le
  refine ⟨intPointBoundConst_pos hp1, ?_⟩
  rw [← hspec.2]
  exact intPointBoundConst_strictAntiOn (Set.mem_Ici.mpr hspec.1) (Set.mem_Ici.mpr hp1) hp

/-- Limit $\lim_{p \to \infty} c_p = 1$ (used for $\lim_{p \to \infty} \alpha_p = 2$
in Theorem 1.1(2)). -/
theorem tendsto_intPointBoundConst_atTop_one :
    Tendsto intPointBoundConst atTop (𝓝 1) := by
  have hupper : ∀ᶠ p : ℝ in atTop,
      intPointBoundConst p ≤ Real.exp (p / (2 : ℝ) ^ p) *
        (1 + 2 * Real.exp (-p) / (1 - Real.exp (-p))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
    have hp0 : 0 < p := by linarith
    have hle : intPointBoundConst p ≤ intShiftedTheta p p := by
      rw [intPointBoundConst_def]
      exact csInf_le (bddBelow_range_intShiftedTheta p) ⟨⟨p, hp0⟩, rfl⟩
    rw [intShiftedTheta_def] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (intTheta_le_geom hp1 hp0) (Real.exp_pos _).le)
  have hlim_div : Tendsto (fun p : ℝ ↦ p / (2 : ℝ) ^ p) atTop (𝓝 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 2) hlog2
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
    rw [Real.rpow_one, Real.rpow_def_of_pos two_pos, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have hlim_exp_neg : Tendsto (fun p : ℝ ↦ Real.exp (-p)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim_rhs : Tendsto (fun p : ℝ ↦ Real.exp (p / (2 : ℝ) ^ p) *
      (1 + 2 * Real.exp (-p) / (1 - Real.exp (-p)))) atTop (𝓝 1) := by
    have hA : Tendsto (fun p : ℝ ↦ Real.exp (p / (2 : ℝ) ^ p)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hlim_div
    have hB : Tendsto (fun p : ℝ ↦ 1 + 2 * Real.exp (-p) / (1 - Real.exp (-p)))
        atTop (𝓝 (1 + 2 * 0 / (1 - 0))) := by
      refine tendsto_const_nhds.add ((hlim_exp_neg.const_mul 2).div
        (tendsto_const_nhds.sub hlim_exp_neg) (by norm_num))
    simpa using hA.mul hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ hupper
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
  exact one_le_intPointBoundConst hp1

end CriticalExponent

/-! ### Direct-Sum Product Lattices $\mathcal{L}^\ell \subseteq \mathbb{R}^{m \ell}$ -/

section DirectSumLattice

/-- Assemble `ℓ` vectors in `Fin m → ℝ` into a single vector in `Fin (m * ℓ) → ℝ`. -/
def blockVec {m ℓ : ℕ} (y : Fin ℓ → (Fin m → ℝ)) : Fin (m * ℓ) → ℝ :=
  fun idx ↦
    let pair := finProdFinEquiv.symm idx
    y pair.2 pair.1

/-- Extract the `j`-th block of length `m` from a vector `x : Fin (m * ℓ) → ℝ`. -/
def unBlockVec {m ℓ : ℕ} (x : Fin (m * ℓ) → ℝ) (j : Fin ℓ) : Fin m → ℝ :=
  fun i ↦ x (finProdFinEquiv (i, j))

/-- Repeat a single target vector `t : Fin m → ℝ` across `ℓ` blocks: `t^ℓ ∈ ℝ^{m ℓ}`. -/
def repeatTarget {m : ℕ} (ℓ : ℕ) (t : Fin m → ℝ) : Fin (m * ℓ) → ℝ :=
  blockVec fun _ : Fin ℓ ↦ t

theorem blockVec_def {m ℓ : ℕ} (y : Fin ℓ → (Fin m → ℝ)) :
    blockVec y = fun idx ↦ y (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 := by
  unfold blockVec; rfl

theorem unBlockVec_def {m ℓ : ℕ} (x : Fin (m * ℓ) → ℝ) (j : Fin ℓ) :
    unBlockVec x j = fun i ↦ x (finProdFinEquiv (i, j)) := by
  unfold unBlockVec; rfl

theorem repeatTarget_def {m : ℕ} (ℓ : ℕ) (t : Fin m → ℝ) :
    repeatTarget ℓ t = blockVec fun _ : Fin ℓ ↦ t := by
  unfold repeatTarget; rfl

theorem blockVec_apply {m ℓ : ℕ} (y : Fin ℓ → (Fin m → ℝ)) (idx : Fin (m * ℓ)) :
    blockVec y idx = y (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 := by
  unfold blockVec; rfl

theorem repeatTarget_apply {m ℓ : ℕ} (t : Fin m → ℝ) (idx : Fin (m * ℓ)) :
    repeatTarget ℓ t idx = t (finProdFinEquiv.symm idx).1 := by
  unfold repeatTarget blockVec; rfl

@[simp]
theorem unBlockVec_blockVec {m ℓ : ℕ} (y : Fin ℓ → (Fin m → ℝ)) :
    unBlockVec (blockVec y) = y := by
  funext j i
  simp [unBlockVec, blockVec]

@[simp]
theorem blockVec_unBlockVec {m ℓ : ℕ} (x : Fin (m * ℓ) → ℝ) :
    blockVec (unBlockVec x) = x := by
  funext idx
  change x (finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) = x idx
  rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

theorem blockVec_injective {m ℓ : ℕ} : Function.Injective (@blockVec m ℓ) :=
  Function.LeftInverse.injective unBlockVec_blockVec

@[simp]
theorem unBlockVec_add {m ℓ : ℕ} (x y : Fin (m * ℓ) → ℝ) (j : Fin ℓ) :
    unBlockVec (x + y) j = unBlockVec x j + unBlockVec y j := by
  unfold unBlockVec; rfl

@[simp]
theorem unBlockVec_sub {m ℓ : ℕ} (x y : Fin (m * ℓ) → ℝ) (j : Fin ℓ) :
    unBlockVec (x - y) j = unBlockVec x j - unBlockVec y j := by
  unfold unBlockVec; rfl

@[simp]
theorem unBlockVec_zero {m ℓ : ℕ} (j : Fin ℓ) :
    unBlockVec (0 : Fin (m * ℓ) → ℝ) j = 0 := by
  unfold unBlockVec; rfl

theorem unBlockVec_smul {m ℓ : ℕ} (c : ℤ) (x : Fin (m * ℓ) → ℝ) (j : Fin ℓ) :
    unBlockVec (c • x) j = c • unBlockVec x j := by
  unfold unBlockVec; rfl

@[simp]
theorem unBlockVec_repeatTarget {m ℓ : ℕ} (t : Fin m → ℝ) (j : Fin ℓ) :
    unBlockVec (repeatTarget ℓ t) j = t := by
  funext i; simp [repeatTarget, unBlockVec, blockVec]

/-- The $p$-th power of the $\ell_p$ norm splits additively across blocks. -/
theorem lpNorm_rpow_blockVec {p : ℝ} (hp : 0 < p) {m ℓ : ℕ} (y : Fin ℓ → (Fin m → ℝ)) :
    (lpNorm p (blockVec y)) ^ p = ∑ j : Fin ℓ, (lpNorm p (y j)) ^ p := by
  rw [lpNorm_rpow hp]
  simp_rw [lpNorm_rpow hp]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun pair : Fin m × Fin ℓ ↦ |y pair.2 pair.1| ^ p)
    (fun idx : Fin (m * ℓ) ↦ |blockVec y idx| ^ p)
    (fun pair ↦ by simp [blockVec])]
  rw [Fintype.sum_prod_type_right]

/-- The $p$-th power of the $\ell_p$ norm of `x : Fin (m * ℓ) → ℝ` splits across `unBlockVec x`. -/
theorem lpNorm_rpow_eq_sum_unBlockVec {p : ℝ} (hp : 0 < p) {m ℓ : ℕ} (x : Fin (m * ℓ) → ℝ) :
    (lpNorm p x) ^ p = ∑ j : Fin ℓ, (lpNorm p (unBlockVec x j)) ^ p := by
  conv_lhs => rw [← blockVec_unBlockVec x]
  exact lpNorm_rpow_blockVec hp (unBlockVec x)

/-- The $\ell$-fold direct-sum lattice $\mathcal{L}^\ell \subseteq \mathbb{R}^{m \ell}$. -/
def directSumLattice {m : ℕ} (ℓ : ℕ) (L : Submodule ℤ (Fin m → ℝ)) :
    Submodule ℤ (Fin (m * ℓ) → ℝ) where
  carrier := {x : Fin (m * ℓ) → ℝ | ∀ j : Fin ℓ, unBlockVec x j ∈ L}
  zero_mem' := fun _ ↦ L.zero_mem
  add_mem' := fun hx hy j ↦ L.add_mem (hx j) (hy j)
  smul_mem' := fun c _ hx j ↦ L.smul_mem c (hx j)

theorem mem_directSumLattice_iff {m ℓ : ℕ} {L : Submodule ℤ (Fin m → ℝ)} {x : Fin (m * ℓ) → ℝ} :
    x ∈ directSumLattice ℓ L ↔ ∀ j : Fin ℓ, unBlockVec x j ∈ L := by
  unfold directSumLattice; rfl

/-- `ℤ`-linear equivalence between `Fin ℓ → L` and `directSumLattice ℓ L`. -/
def directSumLatticeEquiv {m : ℕ} (ℓ : ℕ) (L : Submodule ℤ (Fin m → ℝ)) :
    (Fin ℓ → L) ≃ₗ[ℤ] directSumLattice ℓ L where
  toFun y := ⟨blockVec fun j ↦ (y j).1, fun j ↦ by simp [(y j).2]⟩
  invFun x j := ⟨unBlockVec x.1 j, x.2 j⟩
  left_inv y := by funext j; exact Subtype.ext (by simp)
  right_inv x := Subtype.ext (blockVec_unBlockVec x.1)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- If `L` is a discrete lattice in `ℝ^m`, then `directSumLattice ℓ L` is a discrete lattice. -/
theorem isLattice_directSumLattice {m : ℕ} (ℓ : ℕ) {L : Submodule ℤ (Fin m → ℝ)}
    (hL : IsLattice L) : IsLattice (directSumLattice ℓ L) := by
  have hdiscL : DiscreteTopology L := (isLattice_def L).mp hL
  have hcont : Continuous (directSumLatticeEquiv ℓ L).symm := by
    refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    exact (continuous_apply (finProdFinEquiv (i, j))).comp continuous_subtype_val
  exact (isLattice_def _).mpr
    (DiscreteTopology.of_continuous_injective hcont (directSumLatticeEquiv ℓ L).symm.injective)

/-- If `L` is a rank-`r` lattice in `ℝ^m`, then `directSumLattice ℓ L` is a rank-`r * ℓ` lattice
in `ℝ^{m * ℓ}`. -/
theorem isRankLattice_directSumLattice {m r ℓ : ℕ} {L : Submodule ℤ (Fin m → ℝ)}
    (hL : IsRankLattice r L) : IsRankLattice (r * ℓ) (directSumLattice ℓ L) := by
  have hdiscL : DiscreteTopology L := (isLattice_def L).mp hL.isLattice
  have hdisc : DiscreteTopology (directSumLattice ℓ L) :=
    (isLattice_def _).mp (isLattice_directSumLattice ℓ hL.isLattice)
  have hfinL : Module.Finite ℤ L := inferInstance
  have hfreeL : Module.Free ℤ L := inferInstance
  have hrank : Module.finrank ℤ (directSumLattice ℓ L) = r * ℓ := by
    rw [← (directSumLatticeEquiv ℓ L).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hL.finrank_eq, mul_comm]
  rw [isRankLattice_def]
  exact ⟨hdisc, hrank⟩

/-- Distance of `repeatTarget ℓ t` to `directSumLattice ℓ L` equals `ℓ ^ (1 / p) * dist_p(t, L)`. -/
theorem distToLattice_directSumLattice {p : ℝ} (hp : 1 ≤ p) {m ℓ : ℕ}
    {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) (t : Fin m → ℝ) :
    distToLattice p (repeatTarget ℓ t) (directSumLattice ℓ L) =
      (ℓ : ℝ) ^ (1 / p) * distToLattice p t L := by
  have hp0 : 0 < p := by linarith
  have hdiscD : IsLattice (directSumLattice ℓ L) := isLattice_directSumLattice ℓ hL
  obtain ⟨v₀, hv₀L, hv₀_eq⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp t hL
  have hle : distToLattice p (repeatTarget ℓ t) (directSumLattice ℓ L) ≤
      (ℓ : ℝ) ^ (1 / p) * distToLattice p t L := by
    let w₀ : Fin (m * ℓ) → ℝ := blockVec fun _ : Fin ℓ ↦ v₀
    have hw₀ : w₀ ∈ directSumLattice ℓ L := fun _ ↦ by simpa [w₀] using hv₀L
    have h1 := distToLattice_le_lpNorm_sub p (repeatTarget ℓ t) hw₀
    have hnorm : lpNorm p (w₀ - repeatTarget ℓ t) = (ℓ : ℝ) ^ (1 / p) * distToLattice p t L := by
      have hpow : (lpNorm p (w₀ - repeatTarget ℓ t)) ^ p =
          (ℓ : ℝ) * (distToLattice p t L) ^ p := by
        rw [lpNorm_rpow_eq_sum_unBlockVec hp0]
        simp only [unBlockVec_sub, unBlockVec_repeatTarget, w₀, unBlockVec_blockVec, hv₀_eq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htake := congr_arg (fun x : ℝ ↦ x ^ (1 / p)) hpow
      rw [← Real.rpow_mul (lpNorm_nonneg p _), mul_one_div_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (Nat.cast_nonneg ℓ) (Real.rpow_nonneg (distToLattice_nonneg p t L) p),
        ← Real.rpow_mul (distToLattice_nonneg p t L), mul_one_div_cancel hp0.ne', Real.rpow_one]
        at htake
      exact htake
    rwa [hnorm] at h1
  have hge : (ℓ : ℝ) ^ (1 / p) * distToLattice p t L ≤
      distToLattice p (repeatTarget ℓ t) (directSumLattice ℓ L) := by
    obtain ⟨w, hwL, hweq⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp (repeatTarget ℓ t) hdiscD
    rw [← hweq]
    have hpow_ge : (ℓ : ℝ) * (distToLattice p t L) ^ p ≤ (lpNorm p (w - repeatTarget ℓ t)) ^ p := by
      rw [lpNorm_rpow_eq_sum_unBlockVec hp0]
      calc (ℓ : ℝ) * (distToLattice p t L) ^ p
          = ∑ _j : Fin ℓ, (distToLattice p t L) ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin ℓ, (lpNorm p (unBlockVec (w - repeatTarget ℓ t) j)) ^ p := by
            refine Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (distToLattice_nonneg p t L) ?_
              hp0.le
            rw [unBlockVec_sub, unBlockVec_repeatTarget]
            exact distToLattice_le_lpNorm_sub p t (hwL j)
    have hnn_lhs : 0 ≤ (ℓ : ℝ) * (distToLattice p t L) ^ p :=
      mul_nonneg (Nat.cast_nonneg ℓ) (Real.rpow_nonneg (distToLattice_nonneg p t L) p)
    have htake := Real.rpow_le_rpow hnn_lhs hpow_ge (one_div_pos.mpr hp0).le
    rw [Real.mul_rpow (Nat.cast_nonneg ℓ) (Real.rpow_nonneg (distToLattice_nonneg p t L) p),
      ← Real.rpow_mul (distToLattice_nonneg p t L), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (lpNorm_nonneg p _), mul_one_div_cancel hp0.ne', Real.rpow_one] at htake
    exact htake
  exact le_antisymm hle hge

/-- Exact CVP set cardinality on direct sums:
`|(cvpSet p (repeatTarget ℓ t) (directSumLattice ℓ L))| = |(cvpSet p t L)| ^ ℓ`. -/
theorem ncard_cvpSet_directSumLattice {p : ℝ} (hp : 1 ≤ p) {m ℓ : ℕ}
    {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) (t : Fin m → ℝ) :
    (cvpSet p (repeatTarget ℓ t) (directSumLattice ℓ L)).ncard = (cvpSet p t L).ncard ^ ℓ := by
  classical
  have hp0 : 0 < p := by linarith
  have hfin : (cvpSet p t L).Finite := cvpSet_finite hp t hL
  have hcvp_eq : cvpSet p (repeatTarget ℓ t) (directSumLattice ℓ L) =
      blockVec '' {y : Fin ℓ → (Fin m → ℝ) | ∀ j : Fin ℓ, y j ∈ cvpSet p t L} := by
    ext x
    rw [cvpSet_def, Set.mem_image]
    constructor
    · rintro ⟨hxL, hxnorm⟩
      refine ⟨unBlockVec x, fun j ↦ ?_, blockVec_unBlockVec x⟩
      rw [cvpSet_def]
      refine ⟨hxL j, ?_⟩
      have hge_j : distToLattice p t L ≤ lpNorm p (unBlockVec x j - t) :=
        distToLattice_le_lpNorm_sub p t (hxL j)
      by_contra hne
      have hlt_j : distToLattice p t L < lpNorm p (unBlockVec x j - t) :=
        lt_of_le_of_ne hge_j (Ne.symm hne)
      have hpow_lt : (distToLattice p t L) ^ p < (lpNorm p (unBlockVec x j - t)) ^ p :=
        Real.rpow_lt_rpow (distToLattice_nonneg p t L) hlt_j hp0
      have hsum_lt :
          ∑ i : Fin ℓ, (distToLattice p t L) ^ p <
            ∑ i : Fin ℓ, (lpNorm p (unBlockVec x i - t)) ^ p := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, hpow_lt⟩
        exact Real.rpow_le_rpow (distToLattice_nonneg p t L)
          (distToLattice_le_lpNorm_sub p t (hxL i)) hp0.le
      have hsum_eq :
          ∑ i : Fin ℓ, (lpNorm p (unBlockVec x i - t)) ^ p =
            (lpNorm p (x - repeatTarget ℓ t)) ^ p := by
        rw [lpNorm_rpow_eq_sum_unBlockVec hp0]
        simp [unBlockVec_sub, unBlockVec_repeatTarget]
      have hlhs : ∑ _i : Fin ℓ, (distToLattice p t L) ^ p =
          (ℓ : ℝ) * (distToLattice p t L) ^ p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrhs : (lpNorm p (x - repeatTarget ℓ t)) ^ p =
          (ℓ : ℝ) * (distToLattice p t L) ^ p := by
        rw [hxnorm, distToLattice_directSumLattice hp hL t,
          Real.mul_rpow (by positivity) (distToLattice_nonneg p t L),
          ← Real.rpow_mul (Nat.cast_nonneg ℓ), one_div_mul_cancel hp0.ne', Real.rpow_one]
      linarith
    · rintro ⟨y, hy, rfl⟩
      have hy' : ∀ j : Fin ℓ, y j ∈ L ∧ lpNorm p (y j - t) = distToLattice p t L := fun j ↦ by
        have h := hy j
        rw [cvpSet_def] at h
        exact h
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [unBlockVec_blockVec]; exact (hy' j).1
      · rw [distToLattice_directSumLattice hp hL t]
        have hpow : (lpNorm p (blockVec y - repeatTarget ℓ t)) ^ p =
            ((ℓ : ℝ) ^ (1 / p) * distToLattice p t L) ^ p := by
          rw [lpNorm_rpow_eq_sum_unBlockVec hp0,
            Real.mul_rpow (by positivity) (distToLattice_nonneg p t L),
            ← Real.rpow_mul (Nat.cast_nonneg ℓ), one_div_mul_cancel hp0.ne', Real.rpow_one]
          simp only [unBlockVec_sub, unBlockVec_blockVec, unBlockVec_repeatTarget]
          have hterm : ∀ j : Fin ℓ, (lpNorm p (y j - t)) ^ p = (distToLattice p t L) ^ p :=
            fun j ↦ by rw [(hy' j).2]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnn_rhs : 0 ≤ (ℓ : ℝ) ^ (1 / p) * distToLattice p t L :=
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _) (distToLattice_nonneg p t L)
        have htake := congr_arg (fun z : ℝ ↦ z ^ (1 / p)) hpow
        rwa [← Real.rpow_mul (lpNorm_nonneg p _), mul_one_div_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul hnn_rhs, mul_one_div_cancel hp0.ne', Real.rpow_one] at htake
  rw [hcvp_eq, Set.ncard_image_of_injective _ blockVec_injective]
  have hpi_eq : {y : Fin ℓ → (Fin m → ℝ) | ∀ j : Fin ℓ, y j ∈ cvpSet p t L} =
      Set.pi Set.univ fun _ : Fin ℓ ↦ cvpSet p t L := by
    ext y; simp
  rw [hpi_eq]
  have hfin_pi : (Set.pi Set.univ fun _ : Fin ℓ ↦ cvpSet p t L).Finite :=
    Set.Finite.pi fun _ ↦ hfin
  rw [Set.ncard_eq_toFinset_card _ hfin_pi, Set.ncard_eq_toFinset_card _ hfin]
  have htoFinset : hfin_pi.toFinset = Fintype.piFinset fun _ : Fin ℓ ↦ hfin.toFinset := by
    ext y; simp
  rw [htoFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Multiplicative Theta-series factorization on direct sums:
$\Theta_p(\mathcal{L}^\ell, \tau) = \Theta_p(\mathcal{L}, \tau)^\ell$ for $1 \le p$, $\tau > 0$. -/
theorem latticeTheta_directSumLattice {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) {m : ℕ}
    (ℓ : ℕ) {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) :
    latticeTheta p (directSumLattice ℓ L) τ = (latticeTheta p L τ) ^ ℓ := by
  have hp0 : 0 < p := by linarith
  have hs := summable_exp_neg_mul_lpNorm_rpow hp hτ hL
  rw [latticeTheta_def, ← (directSumLatticeEquiv ℓ L).toEquiv.tsum_eq]
  have hprod :
      (fun y : Fin ℓ → L ↦
        Real.exp (-τ * (lpNorm p ((directSumLatticeEquiv ℓ L).toEquiv y : Fin (m * ℓ) → ℝ)) ^ p)) =
        fun y : Fin ℓ → L ↦ ∏ j : Fin ℓ, Real.exp (-τ * (lpNorm p (y j).1) ^ p) := by
    funext y
    change Real.exp (-τ * (lpNorm p (blockVec fun j ↦ (y j).1)) ^ p) = _
    rw [lpNorm_rpow_blockVec hp0, Finset.mul_sum, Real.exp_sum]
  rw [hprod, (tsum_prod_fin_eq_pow hs ℓ).1, latticeTheta_def]

/-- Equation (3):
for any nontrivial lattice $L \subseteq \mathbb{R}^m$, $1 \le p$, $r > 0$, and $\ell \ge 1$,
$N_p(L^\ell, r) < \min_{\tau > 0} e^{\tau r^p} \Theta_p(L, \tau)^\ell$. -/
theorem closedBallCount_directSumLattice_lt {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {m ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {L : Submodule ℤ (Fin m → ℝ)} (hL : IsLattice L) (hne : L ≠ ⊥) :
    (closedBallCount p (directSumLattice ℓ L : Set (Fin (m * ℓ) → ℝ)) r : ℝ) <
      sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦
        Real.exp (τ.1 * r ^ p) * (latticeTheta p L τ.1) ^ ℓ) := by
  have hdiscD : IsLattice (directSumLattice ℓ L) := isLattice_directSumLattice ℓ hL
  have hneD : directSumLattice ℓ L ≠ ⊥ := by
    have hex : ∃ v₀ ∈ L, v₀ ≠ 0 := by
      by_contra h; push Not at h; exact hne (eq_bot_iff.mpr fun x hx ↦ h x hx)
    obtain ⟨v₀, hv₀L, hv₀ne⟩ := hex
    intro hbot
    let w : Fin (m * ℓ) → ℝ := blockVec fun _ : Fin ℓ ↦ v₀
    have hw : w ∈ directSumLattice ℓ L := fun _ ↦ by simpa [w] using hv₀L
    rw [hbot, Submodule.mem_bot] at hw
    have h0 : v₀ = 0 := by
      have := congr_arg (fun x ↦ unBlockVec x ⟨0, hℓ⟩) hw
      simpa [w] using this
    exact hv₀ne h0
  have hlt := closedBallCount_lt_sInf_exp_mul_latticeTheta hp hr hdiscD hneD
  have hset :
      (Set.range fun τ : {t : ℝ // 0 < t} ↦
        Real.exp (τ.1 * r ^ p) * latticeTheta p (directSumLattice ℓ L) τ.1) =
      (Set.range fun τ : {t : ℝ // 0 < t} ↦
        Real.exp (τ.1 * r ^ p) * (latticeTheta p L τ.1) ^ ℓ) := by
    ext y
    constructor <;> rintro ⟨⟨τ, hτ⟩, rfl⟩
    · exact ⟨⟨τ, hτ⟩, by dsimp only; rw [latticeTheta_directSumLattice hp hτ ℓ hL]⟩
    · exact ⟨⟨τ, hτ⟩, by dsimp only; rw [latticeTheta_directSumLattice hp hτ ℓ hL]⟩
  rwa [hset] at hlt

end DirectSumLattice

end Papers.arxiv_2610_14380
