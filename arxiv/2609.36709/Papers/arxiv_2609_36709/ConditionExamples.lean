module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.WeightedCoeffSummability

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extrapolation Condition Examples, Rate Balancing, and ALS Benchmarks (`arXiv:2609.36709`)

Formalizes the concrete analysis of the monotone extrapolation condition, finite-precision accuracy
balancing, rational benchmark holomorphy and theoretical convergence rates, and the Adaptive Least
Squares (ALS) bulk-chasing update from Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang, *"Into
the danger zone: stable extrapolation in high-dimensional function and operator learning"*
(`arXiv:2609.36709v2`, 2026):

- Equivalence of `ExtrapCondMonotone` and `ExtrapCondMain` under nonincreasing weighted decay and
  in-distribution reduction at $\bm{\omega} \equiv \bm{1}$.
- Constant side-length characterization via the Joukowsky map `joukowskyInv` and critical threshold
  `omegaStar`.
- Unbounded algebraic side-length characterization for $b_i = c (i + 1)^{-a}$ and
  $\omega_i = (i + 1)^\beta$, automatic $\ell^1$ summability, and joint satisfiability.
- Perturbation balancing under uniform $\ell^\infty$ data errors yielding the fractional accuracy
  exponent $(1/p - 1)/(1/p - 1/2)$.
- Multivariate rational test family `rationalTestFun`, unit $L^2(\varrho)$-norm,
  $(\bm{b}, \varepsilon)$-holomorphic extension and uniform bound on `holoDomain`, theoretical rate
  exponents `qThyConst` and `qThyUnbounded`, and ALS margin/bulk-chasing operators.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§4.1`, `§4.3` Examples
`ex:const-side lengths` and `ex:unbounded-side lengths` and Remark `rem:condition-number`, `§6.1`
Eqs. `delta-fun`, `f-delta-holo-region`, `b-delta-relation`, `q-thy-const-side lengths`, and
`q-thy-unbounded-side lengths`) and `arXiv_supplement_renamed.tex` (`§B.1`, Eq. `bulk-estimator`).
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

public section

/-! ### 1. Monotone vs Non-Monotone Extrapolation Conditions and In-Distribution Reduction -/

section MonotoneReduction

/-- Equivalence of `ExtrapCondMonotone` and `ExtrapCondMain` whenever the scaled sequence
$i \mapsto b_i r_{p, i}$ is nonincreasing (`Antitone`). -/
theorem extrapCondMonotone_iff_extrapCondMain_of_antitone {b ω : ℕ → ℝ} {ε p : ℝ}
    (hant : Antitone (fun i : ℕ ↦ b i * extrapScale ω p i)) :
    ExtrapCondMonotone b ω ε p ↔ ExtrapCondMain b ω ε p := by
  refine ⟨ExtrapCondMonotone.toMain, fun h ↦ ?_⟩
  rcases extrapCondMain_iff.mp h with ⟨hp0, hp1, hε, hb, hω, hlp, hsum, hlt⟩
  let z : ℕ → ℝ := fun i ↦ b i * extrapScale ω p i
  have hz_nn : ∀ i, 0 ≤ z i := fun i ↦
    mul_nonneg (hb i) (by rw [extrapScale_def]; exact Real.rpow_nonneg (zeta_pos (hω i)).le _)
  have hbdd : BddAbove (Set.range (fun i : ℕ ↦ |z i|)) := by
    refine ⟨z 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [abs_of_nonneg (hz_nn i)]
    exact hant (Nat.zero_le i)
  have hmaj : (fun i : ℕ ↦ (monotoneMajorant z i) ^ p) = fun i : ℕ ↦ |z i| ^ p := by
    ext i
    rw [monotoneMajorant_eq_self_of_antitone hz_nn hant i, abs_of_nonneg (hz_nn i)]
  refine extrapCondMonotone_iff.mpr ⟨hp0, hp1, hε, hb, hω, ⟨hbdd, ?_⟩, hsum, hlt⟩
  rwa [hmaj]

@[simp]
theorem extrapScale_const_one (p : ℝ) (i : ℕ) : extrapScale (fun _ ↦ 1) p i = 1 := by
  rw [extrapScale_def, zeta_one, Real.one_rpow]

/-- In the in-distribution case $\bm{\omega} \equiv \bm{1}$, `ExtrapCondMain` reduces to
$\bm{b} \in \ell^p(\mathbb{N})$. -/
theorem extrapCondMain_const_one_iff {b : ℕ → ℝ} {ε p : ℝ} :
    ExtrapCondMain b (fun _ ↦ 1) ε p ↔
      0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ i, 0 ≤ b i) ∧ InLpSeq p b := by
  rw [extrapCondMain_iff]
  simp only [extrapScale_const_one, mul_one, sub_self, mul_zero, summable_zero, tsum_zero, le_rfl,
    implies_true, true_and]
  tauto

/-- In the in-distribution case $\bm{\omega} \equiv \bm{1}$, `ExtrapCondMonotone` reduces to
$\bm{b} \in \ell^p_{\mathsf{M}}(\mathbb{N})$. -/
theorem extrapCondMonotone_const_one_iff {b : ℕ → ℝ} {ε p : ℝ} :
    ExtrapCondMonotone b (fun _ ↦ 1) ε p ↔
      0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ i, 0 ≤ b i) ∧ InMonotoneLp p b := by
  rw [extrapCondMonotone_iff]
  simp only [extrapScale_const_one, mul_one, sub_self, mul_zero, summable_zero, tsum_zero, le_rfl,
    implies_true, true_and]
  tauto

end MonotoneReduction

/-! ### 2. Constant Side Lengths -/

section ConstantSideLengths

/-- The Joukowsky map $\zeta^{-1}(r) = (r + r^{-1}) / 2$, inverse to `zeta` on $[1, \infty)$. -/
noncomputable def joukowskyInv (r : ℝ) : ℝ := (r + r⁻¹) / 2

theorem joukowskyInv_def (r : ℝ) : joukowskyInv r = (r + r⁻¹) / 2 := by rfl

@[simp]
theorem joukowskyInv_one : joukowskyInv 1 = 1 := by
  norm_num [joukowskyInv]

theorem joukowskyInv_zeta {ω : ℝ} (hω : 1 ≤ ω) : joukowskyInv (zeta ω) = ω :=
  joukowskyReal_zeta hω

theorem zeta_joukowskyInv {r : ℝ} (hr : 1 ≤ r) : zeta (joukowskyInv r) = r :=
  zeta_joukowskyReal hr

theorem one_le_joukowskyInv {r : ℝ} (hr : 1 ≤ r) : 1 ≤ joukowskyInv r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [joukowskyInv_def]
  have hsq : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * r ≤ r * (r + r⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hr0.ne']
    nlinarith
  nlinarith

theorem strictMonoOn_joukowskyInv : StrictMonoOn joukowskyInv (Set.Ici 1) := by
  intro u hu v hv huv
  have hu1 : (1 : ℝ) ≤ u := hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hv0 : 0 < v := hu0.trans huv
  have huv1 : 1 < u * v := by nlinarith
  have hdiff : joukowskyInv v - joukowskyInv u = (v - u) * (u * v - 1) / (2 * u * v) := by
    rw [joukowskyInv_def, joukowskyInv_def]
    field_simp [hu0.ne', hv0.ne']
    ring
  have hpos : 0 < (v - u) * (u * v - 1) / (2 * u * v) :=
    div_pos (mul_pos (sub_pos.mpr huv) (sub_pos.mpr huv1)) (by positivity)
  linarith

theorem lt_joukowskyInv_iff_zeta_lt {ω r : ℝ} (hω : 1 ≤ ω) (hr : 1 ≤ r) :
    ω < joukowskyInv r ↔ zeta ω < r := by
  constructor
  · intro hlt
    have h := strictMonoOn_zeta hω (one_le_joukowskyInv hr) hlt
    rwa [zeta_joukowskyInv hr] at h
  · intro hlt
    have h := strictMonoOn_joukowskyInv (one_le_zeta hω) hr hlt
    rwa [joukowskyInv_zeta hω] at h

/-- Critical side-length threshold
$\omega_*(\bm{b}, \varepsilon, p) =
\zeta^{-1}\bigl((1 + \varepsilon / \|\bm{b}\|_1)^{p/(2-p)}\bigr)$ for constant hypercube side
lengths. -/
noncomputable def omegaStar (b : ℕ → ℝ) (ε p : ℝ) : ℝ :=
  joukowskyInv ((1 + ε / (∑' i : ℕ, b i)) ^ (p / (2 - p)))

theorem omegaStar_def (b : ℕ → ℝ) (ε p : ℝ) :
    omegaStar b ε p = joukowskyInv ((1 + ε / (∑' i : ℕ, b i)) ^ (p / (2 - p))) := by rfl

private lemma inLpSeq_of_inMonotoneLp {z : ℕ → ℝ} {p : ℝ} (hp0 : 0 < p) (hz : InMonotoneLp p z) :
    InLpSeq p z := by
  obtain ⟨hbdd, hsum⟩ := hz
  refine hsum.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (abs_nonneg _) p) fun i ↦ ?_
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_le_monotoneMajorant hbdd i) hp0.le

private lemma monotoneMajorant_mul_const {z : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hbdd : BddAbove (Set.range (fun i : ℕ ↦ |z i|))) (i : ℕ) :
    monotoneMajorant (fun k ↦ z k * c) i = monotoneMajorant z i * c := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_sub : BddAbove (Set.range (fun j : {j : ℕ // i ≤ j} ↦ |z j.1|)) :=
    ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨j.1, rfl⟩⟩
  have hbdd_mul : BddAbove (Set.range (fun j : {j : ℕ // i ≤ j} ↦ |z j.1 * c|)) := by
    refine ⟨M * c, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hM ⟨j.1, rfl⟩) hc
  have : Nonempty {j : ℕ // i ≤ j} := ⟨⟨i, le_rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun j ↦ ?_
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (le_ciSup hbdd_sub j) hc
  · by_cases hc0 : c = 0
    · subst hc0
      rw [mul_zero]
      exact le_ciSup_of_le hbdd_mul ⟨i, le_rfl⟩ (by simp)
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀ hc_pos]
      refine ciSup_le fun j ↦ ?_
      rw [le_div_iff₀ hc_pos]
      have hj := le_ciSup hbdd_mul j
      rwa [abs_mul, abs_of_nonneg hc] at hj

private lemma inMonotoneLp_mul_const_iff {z : ℕ → ℝ} {p c : ℝ} (hc : 0 < c) :
    InMonotoneLp p (fun i ↦ z i * c) ↔ InMonotoneLp p z := by
  have hbdd_iff : BddAbove (Set.range (fun i : ℕ ↦ |z i * c|)) ↔
      BddAbove (Set.range (fun i : ℕ ↦ |z i|)) := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M / c, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul]
      exact hM ⟨i, rfl⟩
    · rintro ⟨M, hM⟩
      refine ⟨M * c, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_right (hM ⟨i, rfl⟩) hc.le
  constructor
  · rintro ⟨hbdd_c, hsum_c⟩
    have hbdd : BddAbove (Set.range (fun i : ℕ ↦ |z i|)) := hbdd_iff.mp hbdd_c
    refine ⟨hbdd, ?_⟩
    have heq : (fun i : ℕ ↦ (monotoneMajorant z i) ^ p) =
        fun i : ℕ ↦ (monotoneMajorant (fun k ↦ z k * c) i) ^ p * (c ^ p)⁻¹ := by
      ext i
      rw [monotoneMajorant_mul_const hc.le hbdd i,
        Real.mul_rpow ((abs_nonneg _).trans (abs_le_monotoneMajorant hbdd i)) hc.le,
        mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hc p).ne']
    rw [heq]
    exact hsum_c.mul_right _
  · rintro ⟨hbdd, hsum⟩
    refine ⟨hbdd_iff.mpr hbdd, ?_⟩
    have heq : (fun i : ℕ ↦ (monotoneMajorant (fun k ↦ z k * c) i) ^ p) =
        fun i : ℕ ↦ (monotoneMajorant z i) ^ p * c ^ p := by
      ext i
      rw [monotoneMajorant_mul_const hc.le hbdd i,
        Real.mul_rpow ((abs_nonneg _).trans (abs_le_monotoneMajorant hbdd i)) hc.le]
    rw [heq]
    exact hsum.mul_right _

/-- **Constant Side-Length Extrapolation Characterization**: for constant side lengths
$\omega_i \equiv \omega_0 > 1$ and nonzero $\bm{b} \ge \bm{0}$, `ExtrapCondMonotone` holds if and
only if $\bm{b} \in \ell^p_{\mathsf{M}}(\mathbb{N})$ and
$\omega_0 < \omega_*(\bm{b}, \varepsilon, p)$. -/
theorem extrapCondMonotone_const_iff {b : ℕ → ℝ} {ω₀ ε p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (hb : ∀ i, 0 ≤ b i) (hω : 1 < ω₀) (hb_pos : ∃ i, 0 < b i) :
    ExtrapCondMonotone b (fun _ ↦ ω₀) ε p ↔ InMonotoneLp p b ∧ ω₀ < omegaStar b ε p := by
  let α : ℝ := 2 / p - 1
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    have h2p : 2 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
    linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  have h2mp_pos : 0 < 2 - p := by linarith
  have hα_inv : α⁻¹ = p / (2 - p) := by
    dsimp only [α]
    field_simp [hp0.ne', h2mp_pos.ne']
  let R : ℝ := (zeta ω₀) ^ α
  have hζ_gt1 : 1 < zeta ω₀ := one_lt_zeta hω
  have hR_gt1 : 1 < R := Real.one_lt_rpow hζ_gt1 hα_pos
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  have hscale : ∀ i : ℕ, extrapScale (fun _ ↦ ω₀) p i = R := fun _ ↦ by
    rw [extrapScale_def]
  have hmono_iff : InMonotoneLp p (fun i ↦ b i * extrapScale (fun _ ↦ ω₀) p i) ↔
      InMonotoneLp p b := by
    simp_rw [hscale]
    exact inMonotoneLp_mul_const_iff hR_pos
  constructor
  · intro hcond
    rcases extrapCondMonotone_iff.mp hcond with ⟨_, _, _, _, _, hmono_R, _, hlt_R⟩
    have hmono : InMonotoneLp p b := hmono_iff.mp hmono_R
    refine ⟨hmono, ?_⟩
    have hsum_b : Summable b := summable_of_inLpSeq hp0 hp1 hb (inLpSeq_of_inMonotoneLp hp0 hmono)
    obtain ⟨i₀, hi₀⟩ := hb_pos
    have hS_pos : 0 < ∑' i : ℕ, b i := lt_of_lt_of_le hi₀ (hsum_b.le_tsum i₀ fun k _ ↦ hb k)
    simp_rw [hscale] at hlt_R
    rw [tsum_mul_right] at hlt_R
    have hR_lt : R < 1 + ε / ∑' i : ℕ, b i := by
      have h1 : R - 1 < ε / ∑' i : ℕ, b i := (lt_div_iff₀' hS_pos).mpr hlt_R
      linarith
    have hbase_gt1 : 1 < 1 + ε / ∑' i : ℕ, b i := by linarith [div_pos hε hS_pos]
    have hζ_lt : zeta ω₀ < (1 + ε / ∑' i : ℕ, b i) ^ (p / (2 - p)) := by
      have hpow := Real.rpow_lt_rpow hR_pos.le hR_lt (inv_pos.mpr hα_pos)
      rwa [← Real.rpow_mul (zeta_pos hω.le).le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one,
        hα_inv] at hpow
    have hrhs_ge1 : 1 ≤ (1 + ε / ∑' i : ℕ, b i) ^ (p / (2 - p)) :=
      (Real.one_lt_rpow hbase_gt1 (div_pos hp0 h2mp_pos)).le
    rw [omegaStar_def]
    exact (lt_joukowskyInv_iff_zeta_lt hω.le hrhs_ge1).mpr hζ_lt
  · rintro ⟨hmono, hω_lt⟩
    have hsum_b : Summable b := summable_of_inLpSeq hp0 hp1 hb (inLpSeq_of_inMonotoneLp hp0 hmono)
    obtain ⟨i₀, hi₀⟩ := hb_pos
    have hS_pos : 0 < ∑' i : ℕ, b i := lt_of_lt_of_le hi₀ (hsum_b.le_tsum i₀ fun k _ ↦ hb k)
    have hbase_gt1 : 1 < 1 + ε / ∑' i : ℕ, b i := by linarith [div_pos hε hS_pos]
    have hrhs_ge1 : 1 ≤ (1 + ε / ∑' i : ℕ, b i) ^ (p / (2 - p)) :=
      (Real.one_lt_rpow hbase_gt1 (div_pos hp0 h2mp_pos)).le
    rw [omegaStar_def] at hω_lt
    have hζ_lt : zeta ω₀ < (1 + ε / ∑' i : ℕ, b i) ^ (p / (2 - p)) :=
      (lt_joukowskyInv_iff_zeta_lt hω.le hrhs_ge1).mp hω_lt
    have hR_lt : R < 1 + ε / ∑' i : ℕ, b i := by
      have hpow := Real.rpow_lt_rpow (zeta_pos hω.le).le hζ_lt hα_pos
      rwa [← Real.rpow_mul (by positivity), ← hα_inv, inv_mul_cancel₀ hα_pos.ne',
        Real.rpow_one] at hpow
    refine extrapCondMonotone_iff.mpr
      ⟨hp0, hp1, hε, hb, fun _ ↦ hω.le, hmono_iff.mpr hmono, ?_, ?_⟩
    · simp_rw [hscale]
      exact hsum_b.mul_right (R - 1)
    · simp_rw [hscale]
      rw [tsum_mul_right]
      have h1 : R - 1 < ε / ∑' i : ℕ, b i := by linarith
      exact (lt_div_iff₀' hS_pos).mp h1

/-- Degenerate zero-anisotropy case ($\bm{b} \equiv \bm{0}$, corresponding to $\omega_* = +\infty$):
`ExtrapCondMonotone` holds for every $\omega_0 \ge 1$. -/
theorem extrapCondMonotone_zero_const {ω₀ ε p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε)
    (hω : 1 ≤ ω₀) :
    ExtrapCondMonotone (fun _ ↦ 0) (fun _ ↦ ω₀) ε p := by
  rw [extrapCondMonotone_iff]
  refine ⟨hp0, hp1, hε, fun _ ↦ le_rfl, fun _ ↦ hω, ?_, ?_, ?_⟩
  · refine ⟨⟨0, by rintro _ ⟨i, rfl⟩; simp⟩, ?_⟩
    have h0 : ∀ i : ℕ, (monotoneMajorant (fun k : ℕ ↦ 0 * extrapScale (fun _ ↦ ω₀) p k) i) ^ p =
        0 := fun i ↦ by
      have hm : monotoneMajorant (fun _ : ℕ ↦ (0 : ℝ)) i = 0 :=
        monotoneMajorant_eq_self_of_antitone (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) i
      simp only [zero_mul, hm, Real.zero_rpow hp0.ne']
    simp_rw [h0]
    exact summable_zero
  · simp only [zero_mul]; exact summable_zero
  · simp only [zero_mul, tsum_zero]; exact hε

end ConstantSideLengths

/-! ### 3. Unbounded Algebraic Side Lengths -/

section UnboundedSideLengths

/-- Algebraic anisotropy decay $b_i = c (i + 1)^{-a}$ ($0$-indexed shift of $c i^{-a}$,
$i \ge 1$). -/
noncomputable def algDecaySeq (c a : ℝ) (i : ℕ) : ℝ :=
  c * (((i + 1 : ℕ) : ℝ) ^ (-a))

theorem algDecaySeq_def (c a : ℝ) (i : ℕ) :
    algDecaySeq c a i = c * (((i + 1 : ℕ) : ℝ) ^ (-a)) := by rfl

/-- Algebraic hyperrectangle half-side lengths $\omega_i = (i + 1)^\beta$. -/
noncomputable def algSideSeq (β : ℝ) (i : ℕ) : ℝ :=
  (((i + 1 : ℕ) : ℝ) ^ β)

theorem algSideSeq_def (β : ℝ) (i : ℕ) :
    algSideSeq β i = (((i + 1 : ℕ) : ℝ) ^ β) := by rfl

theorem one_le_algSideSeq {β : ℝ} (hβ : 0 ≤ β) (i : ℕ) : 1 ≤ algSideSeq β i := by
  rw [algSideSeq_def]
  exact Real.one_le_rpow (by norm_cast; omega) hβ

/-- For $\beta > 0$, `algSideSeq β` grows without bound ($\omega_i \to \infty$). -/
theorem tendsto_algSideSeq_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (algSideSeq β) atTop atTop := by
  have h1 : Tendsto (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact (tendsto_rpow_atTop hβ).comp h1

private lemma summable_shifted_rpow_iff (s : ℝ) :
    Summable (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ s)) ↔ s < -1 :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ s) 1).trans Real.summable_nat_rpow

private lemma alg_rate_ineq_iff {a β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) :
    1 / p < (a + β) / (1 + 2 * β) ↔ 1 < p * (a - β * (2 / p - 1)) := by
  have hden : 0 < 1 + 2 * β := by linarith
  rw [div_lt_div_iff₀ hp0 hden]
  have heq : p * (a - β * (2 / p - 1)) = p * (a + β) - 2 * β := by
    field_simp [hp0.ne']
    ring
  rw [heq]
  constructor <;> intro h <;> linarith

/-- In-distribution monotone $\ell^p_{\mathsf{M}}$ characterization for `algDecaySeq c a`:
$c (i + 1)^{-a} \in \ell^p_{\mathsf{M}}(\mathbb{N}) \iff 1 / p < a$. -/
theorem inMonotoneLp_algDecaySeq_iff {c a p : ℝ} (hc : 0 < c) (ha : 0 < a) (hp0 : 0 < p) :
    InMonotoneLp p (algDecaySeq c a) ↔ 1 / p < a := by
  have hnn : ∀ i, 0 ≤ algDecaySeq c a i := fun i ↦ by
    rw [algDecaySeq_def]
    exact mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)
  have hant : Antitone (algDecaySeq c a) := fun i j hij ↦ by
    rw [algDecaySeq_def, algDecaySeq_def]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1) (by linarith)
  have hbdd : BddAbove (Set.range (fun i : ℕ ↦ |algDecaySeq c a i|)) := by
    refine ⟨algDecaySeq c a 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [abs_of_nonneg (hnn i)]
    exact hant (Nat.zero_le i)
  rw [inMonotoneLp_iff, and_iff_right hbdd]
  have heq : (fun i : ℕ ↦ (monotoneMajorant (algDecaySeq c a) i) ^ p) =
      fun i : ℕ ↦ c ^ p * (((i + 1 : ℕ) : ℝ) ^ (-a * p)) := by
    ext i
    rw [monotoneMajorant_eq_self_of_antitone hnn hant i, algDecaySeq_def,
      Real.mul_rpow hc.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity)]
  rw [heq, summable_mul_left_iff (Real.rpow_pos_of_pos hc p).ne', summable_shifted_rpow_iff,
    div_lt_iff₀ hp0]
  constructor <;> intro h <;> linarith

private lemma algDecay_mul_extrapScale_bounds {c : ℝ} (a : ℝ) {β p : ℝ} (hc : 0 ≤ c)
    (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    c * (((i + 1 : ℕ) : ℝ) ^ (-(a - β * (2 / p - 1)))) ≤
        algDecaySeq c a i * extrapScale (algSideSeq β) p i ∧
      algDecaySeq c a i * extrapScale (algSideSeq β) p i ≤
        (c * (2 : ℝ) ^ (2 / p - 1)) * (((i + 1 : ℕ) : ℝ) ^ (-(a - β * (2 / p - 1)))) := by
  let α : ℝ := 2 / p - 1
  have hα_pos : 0 < α := by
    dsimp only [α]
    have h2p : 2 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
    linarith
  let t : ℝ := ((i + 1 : ℕ) : ℝ)
  have ht1 : 1 ≤ t := by dsimp only [t]; norm_cast; omega
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hx1 : 1 ≤ algSideSeq β i := one_le_algSideSeq hβ.le i
  have hlo_ζ : t ^ β ≤ zeta (algSideSeq β i) := by
    have h := self_le_zeta (algSideSeq β i)
    rwa [algSideSeq_def] at h
  have hhi_ζ : zeta (algSideSeq β i) ≤ 2 * t ^ β := by
    have h := zeta_le_two_mul hx1
    rwa [algSideSeq_def] at h
  have hlo_pow : t ^ (β * α) ≤ extrapScale (algSideSeq β) p i := by
    rw [extrapScale_def, Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg ht0.le β) hlo_ζ hα_pos.le
  have hhi_pow : extrapScale (algSideSeq β) p i ≤ (2 : ℝ) ^ α * t ^ (β * α) := by
    rw [extrapScale_def, Real.rpow_mul ht0.le,
      ← Real.mul_rpow zero_le_two (Real.rpow_nonneg ht0.le β)]
    exact Real.rpow_le_rpow (zeta_pos hx1).le hhi_ζ hα_pos.le
  have hexp : t ^ (-a) * t ^ (β * α) = t ^ (-(a - β * α)) := by
    rw [← Real.rpow_add ht0]
    congr 1; ring
  have hfac_nn : 0 ≤ c * t ^ (-a) := mul_nonneg hc (Real.rpow_nonneg ht0.le _)
  rw [algDecaySeq_def]
  constructor
  · calc c * t ^ (-(a - β * α))
      _ = (c * t ^ (-a)) * t ^ (β * α) := by rw [mul_assoc, hexp]
      _ ≤ (c * t ^ (-a)) * extrapScale (algSideSeq β) p i :=
        mul_le_mul_of_nonneg_left hlo_pow hfac_nn
  · calc (c * t ^ (-a)) * extrapScale (algSideSeq β) p i
      _ ≤ (c * t ^ (-a)) * ((2 : ℝ) ^ α * t ^ (β * α)) :=
        mul_le_mul_of_nonneg_left hhi_pow hfac_nn
      _ = (c * (2 : ℝ) ^ α) * (t ^ (-a) * t ^ (β * α)) := by ring
      _ = (c * (2 : ℝ) ^ α) * t ^ (-(a - β * α)) := by rw [hexp]

private lemma inMonotoneLp_algDecay_mul_extrapScale_iff {a β c p : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p < 1) :
    InMonotoneLp p (fun i ↦ algDecaySeq c a i * extrapScale (algSideSeq β) p i) ↔
      1 / p < (a + β) / (1 + 2 * β) := by
  let α : ℝ := 2 / p - 1
  let q : ℝ := a - β * α
  let z : ℕ → ℝ := fun i ↦ algDecaySeq c a i * extrapScale (algSideSeq β) p i
  have hz_nn : ∀ i, 0 ≤ z i := fun i ↦ by
    dsimp only [z]
    rw [algDecaySeq_def, extrapScale_def]
    exact mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (zeta_pos (one_le_algSideSeq hβ.le i)).le _)
  rw [alg_rate_ineq_iff hβ hp0]
  constructor
  · intro hmono
    have hlp : InLpSeq p z := inLpSeq_of_inMonotoneLp hp0 hmono
    have hsum_lo : Summable (fun i : ℕ ↦ c ^ p * (((i + 1 : ℕ) : ℝ) ^ (-q * p))) := by
      refine hlp.of_nonneg_of_le (fun i ↦ by positivity) fun i ↦ ?_
      have hlo := (algDecay_mul_extrapScale_bounds a hc.le hβ hp0 hp1 i).1
      rw [abs_of_nonneg (hz_nn i)]
      calc c ^ p * (((i + 1 : ℕ) : ℝ) ^ (-q * p))
        _ = (c * (((i + 1 : ℕ) : ℝ) ^ (-q))) ^ p := by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]
        _ ≤ (z i) ^ p := Real.rpow_le_rpow (by positivity) hlo hp0.le
    rw [summable_mul_left_iff (Real.rpow_pos_of_pos hc p).ne',
      summable_shifted_rpow_iff] at hsum_lo
    linarith
  · intro hpq
    have hq_pos : 0 < q := by
      have : 0 < p * q := zero_lt_one.trans hpq
      exact pos_of_mul_pos_right this hp0.le
    let C : ℝ := c * (2 : ℝ) ^ α
    have hC_pos : 0 < C := mul_pos hc (Real.rpow_pos_of_pos zero_lt_two _)
    let g : ℕ → ℝ := fun i ↦ C * (((i + 1 : ℕ) : ℝ) ^ (-q))
    have hg_anti : Antitone g := fun i j hij ↦ by
      refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1) (by linarith)
    have hz_le_g : ∀ i, |z i| ≤ g i := fun i ↦ by
      rw [abs_of_nonneg (hz_nn i)]
      exact (algDecay_mul_extrapScale_bounds a hc.le hβ hp0 hp1 i).2
    have hbdd : BddAbove (Set.range (fun i : ℕ ↦ |z i|)) := by
      refine ⟨g 0, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (hz_le_g i).trans (hg_anti (Nat.zero_le i))
    refine ⟨hbdd, ?_⟩
    have hsum_g : Summable (fun i : ℕ ↦ C ^ p * (((i + 1 : ℕ) : ℝ) ^ (-q * p))) :=
      ((summable_shifted_rpow_iff (-q * p)).mpr (by linarith)).mul_left (C ^ p)
    refine hsum_g.of_nonneg_of_le
      (fun i ↦ Real.rpow_nonneg ((abs_nonneg _).trans (abs_le_monotoneMajorant hbdd i)) p)
      fun i ↦ ?_
    have hmaj_le : monotoneMajorant z i ≤ g i :=
      ciSup_le fun j ↦ (hz_le_g j.1).trans (hg_anti j.2)
    calc (monotoneMajorant z i) ^ p
      _ ≤ (g i) ^ p :=
        Real.rpow_le_rpow ((abs_nonneg _).trans (abs_le_monotoneMajorant hbdd i)) hmaj_le hp0.le
      _ = C ^ p * (((i + 1 : ℕ) : ℝ) ^ (-q * p)) := by
        rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]

/-- Automatic $\ell^1$-summability of $b_i (r_{p, i} - 1)$ for algebraic decay and side lengths
whenever $0 < p < 1$ and $1 / p < (a + \beta) / (1 + 2\beta)$. -/
theorem summable_algDecaySeq_mul_extrapScale_sub_one {a β c p : ℝ} (hβ : 0 < β) (hc : 0 ≤ c)
    (hp0 : 0 < p) (hp1 : p < 1) (hrate : 1 / p < (a + β) / (1 + 2 * β)) :
    Summable (fun i : ℕ ↦ algDecaySeq c a i * (extrapScale (algSideSeq β) p i - 1)) := by
  let q : ℝ := a - β * (2 / p - 1)
  have hpq : 1 < p * q := (alg_rate_ineq_iff hβ hp0).mp hrate
  have hq_gt1 : 1 < q := by
    have hq_pos : 0 < q := pos_of_mul_pos_right (zero_lt_one.trans hpq) hp0.le
    nlinarith
  have hsum_dom : Summable (fun i : ℕ ↦
      (c * (2 : ℝ) ^ (2 / p - 1)) * (((i + 1 : ℕ) : ℝ) ^ (-q))) :=
    ((summable_shifted_rpow_iff (-q)).mpr (by linarith)).mul_left _
  refine hsum_dom.of_nonneg_of_le (fun i ↦ ?_) fun i ↦ ?_
  · rw [algDecaySeq_def]
    refine mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by positivity) _)) ?_
    rw [sub_nonneg, extrapScale_def]
    exact Real.one_le_rpow (one_le_zeta (one_le_algSideSeq hβ.le i))
      (by have : 2 < 2 / p := (lt_div_iff₀ hp0).mpr (by linarith); linarith)
  · have hb_nn : 0 ≤ algDecaySeq c a i := by
      rw [algDecaySeq_def]
      exact mul_nonneg hc (Real.rpow_nonneg (by positivity) _)
    calc algDecaySeq c a i * (extrapScale (algSideSeq β) p i - 1)
      _ ≤ algDecaySeq c a i * extrapScale (algSideSeq β) p i :=
        mul_le_mul_of_nonneg_left (by linarith) hb_nn
      _ ≤ (c * (2 : ℝ) ^ (2 / p - 1)) * (((i + 1 : ℕ) : ℝ) ^ (-q)) :=
        (algDecay_mul_extrapScale_bounds a hc hβ hp0 hp1 i).2

/-- **Unbounded Side-Length Extrapolation Characterization**: for $b_i = c (i + 1)^{-a}$ and
$\omega_i = (i + 1)^\beta$ with $a, \beta, c, \varepsilon > 0$ and $0 < p < 1$,
`ExtrapCondMonotone` holds if and only if $1 / p < (a + \beta) / (1 + 2\beta)$ and
$\sum_{i=0}^\infty b_i (r_{p, i} - 1) < \varepsilon$. -/
theorem extrapCondMonotone_alg_iff {a β c ε p : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1) :
    ExtrapCondMonotone (algDecaySeq c a) (algSideSeq β) ε p ↔
      1 / p < (a + β) / (1 + 2 * β) ∧
        Summable (fun i : ℕ ↦ algDecaySeq c a i * (extrapScale (algSideSeq β) p i - 1)) ∧
        (∑' i : ℕ, algDecaySeq c a i * (extrapScale (algSideSeq β) p i - 1)) < ε := by
  rw [extrapCondMonotone_iff]
  have hb_nn : ∀ i, 0 ≤ algDecaySeq c a i := fun i ↦ by
    rw [algDecaySeq_def]
    exact mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)
  have hω_ge1 : ∀ i, 1 ≤ algSideSeq β i := one_le_algSideSeq hβ.le
  rw [inMonotoneLp_algDecay_mul_extrapScale_iff hβ hc hp0 hp1]
  tauto

/-- Joint satisfiability witness on unbounded hyperrectangles: whenever $\beta > 0$,
$a > 1 + \beta$, and $\varepsilon > 0$, there exist $p \in (0, 1)$ and $c > 0$ satisfying
`ExtrapCondMonotone (algDecaySeq c a) (algSideSeq β) ε p`. -/
theorem exists_extrapCondMonotone_alg {a β ε : ℝ} (hβ : 0 < β) (ha : 1 + β < a) (hε : 0 < ε) :
    ∃ p c : ℝ, 0 < p ∧ p < 1 ∧ 0 < c ∧
      ExtrapCondMonotone (algDecaySeq c a) (algSideSeq β) ε p := by
  have hden : 0 < 1 + 2 * β := by linarith
  have hgt1 : 1 < (a + β) / (1 + 2 * β) := (one_lt_div hden).mpr (by linarith)
  let r : ℝ := (1 + (a + β) / (1 + 2 * β)) / 2
  have hr_gt1 : 1 < r := by dsimp only [r]; linarith
  have hr_lt : r < (a + β) / (1 + 2 * β) := by dsimp only [r]; linarith
  let p : ℝ := 1 / r
  have hp0 : 0 < p := one_div_pos.mpr (zero_lt_one.trans hr_gt1)
  have hp1 : p < 1 := (div_lt_one (zero_lt_one.trans hr_gt1)).mpr hr_gt1
  have h1p : 1 / p = r := one_div_one_div r
  have hrate : 1 / p < (a + β) / (1 + 2 * β) := h1p ▸ hr_lt
  let S : ℝ := ∑' i : ℕ, algDecaySeq 1 a i * (extrapScale (algSideSeq β) p i - 1)
  have hS_nn : 0 ≤ S := tsum_nonneg fun i ↦ by
    rw [algDecaySeq_def]
    refine mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)) ?_
    rw [sub_nonneg, extrapScale_def]
    exact Real.one_le_rpow (one_le_zeta (one_le_algSideSeq hβ.le i))
      (by have : 2 < 2 / p := (lt_div_iff₀ hp0).mpr (by linarith); linarith)
  let c : ℝ := ε / (2 * (S + 1))
  have hc : 0 < c := div_pos hε (by positivity)
  refine ⟨p, c, hp0, hp1, hc, ?_⟩
  rw [extrapCondMonotone_alg_iff hβ hc hε hp0 hp1]
  have hmul : (fun i : ℕ ↦ algDecaySeq c a i * (extrapScale (algSideSeq β) p i - 1)) =
      fun i : ℕ ↦ c * (algDecaySeq 1 a i * (extrapScale (algSideSeq β) p i - 1)) := by
    ext i; simp only [algDecaySeq_def, one_mul]; ring
  refine ⟨hrate, summable_algDecaySeq_mul_extrapScale_sub_one hβ hc.le hp0 hp1 hrate, ?_⟩
  rw [hmul, tsum_mul_left]
  change c * S < ε
  have h1 : c * S ≤ c * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h2 : c * (S + 1) = ε / 2 := by
    dsimp only [c]
    field_simp [(show S + 1 ≠ 0 by positivity)]
  linarith

end UnboundedSideLengths

/-! ### 4. Perturbation Balancing and Fractional Machine-Precision Rate -/

section PerturbationBalance

/-- Uniform $\ell^\infty$ bound $|e_i| \le \chi$ implies $\ell^2$ bound
$\|\bm{e}\|_2 \le \sqrt{m}\, \chi$. -/
theorem sqrt_sum_sq_le_sqrt_mul_of_abs_le {m : ℕ} {e : Fin m → ℝ} {χ : ℝ} (hχ : 0 ≤ χ)
    (he : ∀ i : Fin m, |e i| ≤ χ) :
    Real.sqrt (∑ i : Fin m, (e i) ^ 2) ≤ Real.sqrt (m : ℝ) * χ := by
  have hsum : ∑ i : Fin m, (e i) ^ 2 ≤ (m : ℝ) * χ ^ 2 := by
    calc ∑ i : Fin m, (e i) ^ 2
      _ ≤ ∑ _i : Fin m, χ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have := he i
        nlinarith [abs_le.mp this]
      _ = (m : ℝ) * χ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin m, (e i) ^ 2)
    _ ≤ Real.sqrt ((m : ℝ) * χ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (m : ℝ) * Real.sqrt (χ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg m) _
    _ = Real.sqrt (m : ℝ) * χ := by rw [Real.sqrt_sq hχ]

/-- Best-guaranteed accuracy exponent $\frac{1/p - 1}{1/p - 1/2}$ under $\ell^\infty$ data
perturbations. -/
noncomputable def bestAccuracyExp (p : ℝ) : ℝ :=
  (1 / p - 1) / (1 / p - 1 / 2)

theorem bestAccuracyExp_def (p : ℝ) :
    bestAccuracyExp p = (1 / p - 1) / (1 / p - 1 / 2) := by rfl

/-- For $0 < p < 1$, `bestAccuracyExp p` lies strictly in $(0, 1)$, and balancing
$A M^{1 - 1/p} + B \sqrt{M}\, \chi$ at $M = \chi^{-1 / (1/p - 1/2)}$ yields
$(A + B) \chi^{(1/p - 1)/(1/p - 1/2)}$. -/
theorem best_accuracy_balance {p A B χ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hχ : 0 < χ) :
    0 < bestAccuracyExp p ∧
      bestAccuracyExp p < 1 ∧
      let M := χ ^ (-1 / (1 / p - 1 / 2))
      0 < M ∧ A * M ^ (1 - 1 / p) + B * Real.sqrt M * χ = (A + B) * χ ^ bestAccuracyExp p := by
  have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hnum : 0 < 1 / p - 1 := by linarith
  have hden : 0 < 1 / p - 1 / 2 := by linarith
  have h2mp : 2 - p ≠ 0 := by linarith
  refine ⟨by rw [bestAccuracyExp_def]; exact div_pos hnum hden,
    by rw [bestAccuracyExp_def]; exact (div_lt_one hden).mpr (by linarith), ?_⟩
  intro M
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hχ _
  refine ⟨hM_pos, ?_⟩
  have hterm1 : M ^ (1 - 1 / p) = χ ^ bestAccuracyExp p := by
    dsimp only [M]
    rw [← Real.rpow_mul hχ.le]
    congr 1
    rw [bestAccuracyExp_def]
    field_simp [hden.ne', hp0.ne', h2mp]
    ring
  have hterm2 : Real.sqrt M * χ = χ ^ bestAccuracyExp p := by
    dsimp only [M]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hχ.le, ← Real.rpow_add_one hχ.ne']
    congr 1
    rw [bestAccuracyExp_def]
    field_simp [hden.ne', hp0.ne', h2mp]
    ring
  rw [hterm1, mul_assoc B, hterm2]
  ring

end PerturbationBalance

/-! ### 5. Rational Benchmark Family and Theoretical Convergence Exponents -/

section RationalBenchmarkAndRates

/-- Normalized $d$-dimensional rational test function
$f(\bm{x}) = \prod_{i=0}^{d-1} \frac{\sqrt{2\delta_i + \delta_i^2}}{x_i + 1 + \delta_i}$. -/
noncomputable def rationalTestFun (d : ℕ) (δ : Fin d → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∏ i : Fin d, Real.sqrt (2 * δ i + (δ i) ^ 2) / (x i + 1 + δ i)

theorem rationalTestFun_def (d : ℕ) (δ : Fin d → ℝ) (x : ℕ → ℝ) :
    rationalTestFun d δ x =
      ∏ i : Fin d, Real.sqrt (2 * δ i + (δ i) ^ 2) / (x i + 1 + δ i) := by rfl

private lemma integral_rationalFactor_sq {δ : ℝ} (hδ : 0 < δ) :
    ∫ t : ℝ, (Real.sqrt (2 * δ + δ ^ 2) / (t + 1 + δ)) ^ 2
      ∂(TauCeti.Probability.uniformMeasure (-1) 1) = 1 := by
  let C : ℝ := 2 * δ + δ ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  have hne : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, t + 1 + δ ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (-C) * (x + 1 + δ)⁻¹)
        ((Real.sqrt C / (t + 1 + δ)) ^ 2) t := fun t ht ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ (-C) * (x + 1 + δ)⁻¹)
        ((-C) * (-1 / (t + 1 + δ) ^ 2)) t :=
      (((hasDerivAt_id t).add_const 1).add_const δ).inv (hne t ht) |>.const_mul (-C)
    refine hd.congr_deriv ?_
    rw [div_pow, Real.sq_sqrt hC.le]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (Real.sqrt C / (x + 1 + δ)) ^ 2) volume (-1) 1 :=
    ((continuousOn_const.div
      (((continuous_id.add continuous_const).add continuous_const).continuousOn)
      hne).pow 2).intervalIntegrable
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
    smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [C]
  have h2δ : 2 + δ ≠ 0 := by linarith
  field_simp [hδ.ne', h2δ]
  ring

/-- Unit $L^2(\varrho)$-norm of `rationalTestFun d δ` for $\delta_i > 0$. -/
theorem bochnerNorm_two_rationalTestFun_eq_one (d : ℕ) {δ : Fin d → ℝ}
    (hδ : ∀ i : Fin d, 0 < δ i) :
    bochnerNorm uniformProdMeasure 2 (rationalTestFun d δ) = 1 := by
  have hmeas : Measurable (rationalTestFun d δ) := by
    rw [show rationalTestFun d δ =
        fun x : ℕ → ℝ ↦ ∏ i : Fin d, Real.sqrt (2 * δ i + (δ i) ^ 2) / (x i + 1 + δ i)
      from funext (rationalTestFun_def d δ)]
    exact Finset.measurable_prod _ fun i _ ↦
      measurable_const.div (((measurable_pi_apply (i : ℕ)).add measurable_const).add
        measurable_const)
  let M : ℝ := ∏ i : Fin d, Real.sqrt (2 * δ i + (δ i) ^ 2) / δ i
  have hmem : MemLp (rationalTestFun d δ) 2 uniformProdMeasure := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable M ?_
    filter_upwards [ae_mem_unitCube_uniformProdMeasure] with x hx
    rw [Real.norm_eq_abs, rationalTestFun_def, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have hxi : -1 ≤ x i := (abs_le.mp (hx i)).1
    have hden_ge : δ i ≤ x i + 1 + δ i := by linarith
    have hden_pos : 0 < x i + 1 + δ i := (hδ i).trans_le hden_ge
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (hδ i) hden_ge
  rw [bochnerNorm_two_eq_sqrt_integral hmem]
  let Φ : (Fin d → ℝ) → ℝ := fun y ↦
    ∏ i : Fin d, (Real.sqrt (2 * δ i + (δ i) ^ 2) / (y i + 1 + δ i)) ^ 2
  let proj : (ℕ → ℝ) → (Fin d → ℝ) := fun x i ↦ x i
  have hfun : (fun x : ℕ → ℝ ↦ ‖rationalTestFun d δ x‖ ^ 2) = fun x : ℕ → ℝ ↦ Φ (proj x) := by
    ext x
    rw [Real.norm_eq_abs, sq_abs, rationalTestFun_def, ← Finset.prod_pow]
  have hmap : uniformProdMeasure.map proj =
      Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1) := by
    have hinf := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (-1) 1)
      (f := fun i : Fin d ↦ (i : ℕ)) Fin.val_injective
    rw [uniformProdMeasure_def, hinf, Measure.infinitePi_eq_pi]
  have hΦ_meas : AEStronglyMeasurable Φ
      (Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1)) := by
    refine (Finset.measurable_prod _ fun i _ ↦ ?_).aestronglyMeasurable
    exact (measurable_const.div
      (((measurable_pi_apply i).add measurable_const).add measurable_const)).pow_const 2
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [hfun, ← integral_map (φ := proj) (f := Φ) hproj_meas.aemeasurable
    (by simpa [hmap] using hΦ_meas), hmap]
  change Real.sqrt (∫ y : Fin d → ℝ,
      (∏ i : Fin d, (Real.sqrt (2 * δ i + (δ i) ^ 2) / (y i + 1 + δ i)) ^ 2)
      ∂(Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-1) 1))) = 1
  rw [integral_fintype_prod_eq_prod (fun (i : Fin d) t ↦
      (Real.sqrt (2 * δ i + (δ i) ^ 2) / (t + 1 + δ i)) ^ 2)]
  simp_rw [integral_rationalFactor_sq (hδ _)]
  simp

/-- Scalar complex extension of `rationalTestFun d δ` on $\mathbb{C}^{\mathbb{N}}$. -/
noncomputable def rationalTestFunComplex (d : ℕ) (δ : Fin d → ℝ) (z : ℕ → ℂ) : ℂ :=
  ∏ i : Fin d, ((Real.sqrt (2 * δ i + (δ i) ^ 2) : ℝ) : ℂ) / (z i + 1 + (δ i : ℂ))

theorem rationalTestFunComplex_def (d : ℕ) (δ : Fin d → ℝ) (z : ℕ → ℂ) :
    rationalTestFunComplex d δ z =
      ∏ i : Fin d, ((Real.sqrt (2 * δ i + (δ i) ^ 2) : ℝ) : ℂ) / (z i + 1 + (δ i : ℂ)) := by rfl

/-- Explicit uniform upper bound $\prod_{i=0}^{d-1} \frac{\sqrt{2\delta_i + \delta_i^2}}{\delta_i
- \varepsilon / b_i}$ for `rationalTestFunComplex d δ` on `holoDomain b ε`. -/
noncomputable def rationalTestUpperBound (d : ℕ) (δ : Fin d → ℝ) (b : ℕ → ℝ) (ε : ℝ) : ℝ :=
  ∏ i : Fin d, Real.sqrt (2 * δ i + (δ i) ^ 2) / (δ i - ε / b i)

theorem rationalTestUpperBound_def (d : ℕ) (δ : Fin d → ℝ) (b : ℕ → ℝ) (ε : ℝ) :
    rationalTestUpperBound d δ b ε =
      ∏ i : Fin d, Real.sqrt (2 * δ i + (δ i) ^ 2) / (δ i - ε / b i) := by rfl

private lemma neg_joukowskyInv_le_re_of_mem_bernsteinSlice {ρ : ℝ} (hρ : 1 ≤ ρ) {w : ℂ}
    (hw : w ∈ bernsteinSlice ρ) : -joukowskyInv ρ ≤ w.re := by
  rw [bernsteinSlice_def] at hw
  split_ifs at hw with h1
  · have hmem := (Complex.mem_bernsteinEllipse_iff h1).mp hw
    have ha_pos : 0 < Complex.bernsteinSemiMajor ρ :=
      Complex.bernsteinSemiMajor_pos (zero_lt_one.trans h1)
    have ha_eq : Complex.bernsteinSemiMajor ρ = joukowskyInv ρ := by
      rw [Complex.bernsteinSemiMajor_def, joukowskyInv_def]
    have hsq : (w.re / joukowskyInv ρ) ^ 2 < 1 := by
      rw [← ha_eq]
      linarith [sq_nonneg (w.im / Complex.bernsteinSemiMinor ρ)]
    have hge : -1 ≤ w.re / joukowskyInv ρ := by nlinarith
    have hj_pos : 0 < joukowskyInv ρ := ha_eq ▸ ha_pos
    have := mul_le_mul_of_nonneg_right hge hj_pos.le
    rw [div_mul_cancel₀ _ hj_pos.ne'] at this
    linarith
  · have hρ_eq : ρ = 1 := le_antisymm (not_lt.mp h1) hρ
    rcases hw with ⟨x, hx, rfl⟩
    rw [hρ_eq, joukowskyInv_one, Complex.ofReal_re]
    exact hx.1

private lemma continuousOn_finset_prod_complex {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {A : Set X} {g : ι → X → ℂ} (hg : ∀ i ∈ s, ContinuousOn (g i) A) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, g i x) A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact continuousOn_const
  | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hg a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_finset_prod_complex {ι : Type*} (s : Finset ι) {A : Set ℂ}
    {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) A) :
    DifferentiableOn ℂ (fun w ↦ ∏ i ∈ s, g i w) A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const 1
  | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hg a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma norm_finset_prod_complex {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖∏ i ∈ s, g i‖ = ∏ i ∈ s, ‖g i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, ih]

private lemma ofReal_smul_one_complexification (r : ℝ) :
    (r : ℂ) • TauCeti.Complexification.ofReal (1 : ℝ) = TauCeti.Complexification.ofReal r := by
  apply (TauCeti.Complexification.equivProd ℝ).injective
  rw [TauCeti.Complexification.equivProd_apply, TauCeti.Complexification.equivProd_apply]
  ext <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]

/-- Holomorphy of `rationalTestFunComplex d δ` on any Bernstein polyellipse
$\mathcal{E}_{\bm{\rho}}$ with $\rho_i < \zeta(1 + \delta_i)$ for $i < d$. -/
theorem rationalTestFunComplex_holo_on_polyEllipse (d : ℕ) {δ : Fin d → ℝ} {ρ : ℕ → ℝ}
    (hδ : ∀ i : Fin d, 0 < δ i) (hρ1 : ∀ k : ℕ, 1 ≤ ρ k)
    (hρ_lt : ∀ i : Fin d, ρ i < zeta (1 + δ i)) :
    (∀ z ∈ bernsteinPolyEllipse ρ, ∀ i : Fin d,
        1 + δ i - joukowskyInv (ρ i) ≤ ‖z i + 1 + (δ i : ℂ)‖ ∧
          0 < 1 + δ i - joukowskyInv (ρ i)) ∧
      ContinuousOn (rationalTestFunComplex d δ) (bernsteinPolyEllipse ρ) ∧
      ∀ z ∈ bernsteinPolyEllipse ρ, ∀ j : ℕ, 1 < ρ j →
        DifferentiableOn ℂ (fun w ↦ rationalTestFunComplex d δ (Function.update z j w))
          (Complex.bernsteinEllipse (ρ j)) := by
  have hgap : ∀ i : Fin d, 0 < 1 + δ i - joukowskyInv (ρ i) := fun i ↦ by
    have h1δ : 1 ≤ 1 + δ i := by linarith [hδ i]
    have hj_lt : joukowskyInv (ρ i) < 1 + δ i := by
      have h := strictMonoOn_joukowskyInv (hρ1 i) (one_le_zeta h1δ) (hρ_lt i)
      rwa [joukowskyInv_zeta h1δ] at h
    linarith
  have hnorm_ge : ∀ z ∈ bernsteinPolyEllipse ρ, ∀ i : Fin d,
      1 + δ i - joukowskyInv (ρ i) ≤ ‖z i + 1 + (δ i : ℂ)‖ := fun z hz i ↦ by
    have hre := neg_joukowskyInv_le_re_of_mem_bernsteinSlice (hρ1 i) (hz i)
    have hre_add : 1 + δ i - joukowskyInv (ρ i) ≤ (z i + 1 + (δ i : ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith
    exact hre_add.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine ⟨fun z hz i ↦ ⟨hnorm_ge z hz i, hgap i⟩, ?_, ?_⟩
  · rw [show rationalTestFunComplex d δ = fun z : ℕ → ℂ ↦
        ∏ i : Fin d, ((Real.sqrt (2 * δ i + (δ i) ^ 2) : ℝ) : ℂ) / (z i + 1 + (δ i : ℂ))
      from funext (rationalTestFunComplex_def d δ)]
    refine continuousOn_finset_prod_complex Finset.univ fun i _ ↦ ?_
    refine continuousOn_const.div
      (((continuous_apply (i : ℕ)).add continuous_const).add continuous_const).continuousOn
      fun z hz h0 ↦ ?_
    have := (hgap i).trans_le (hnorm_ge z hz i)
    simp [h0] at this
  · intro z hz j hj
    have hupd_mem : ∀ w ∈ Complex.bernsteinEllipse (ρ j),
        Function.update z j w ∈ bernsteinPolyEllipse ρ := fun w hw k ↦ by
      by_cases hkj : k = j
      · subst hkj
        simpa [bernsteinSlice_def, hj] using hw
      · rw [Function.update_of_ne hkj]
        exact hz k
    simp_rw [rationalTestFunComplex_def]
    refine differentiableOn_finset_prod_complex Finset.univ fun i _ ↦ ?_
    refine (differentiableOn_const _).div ?_ fun w hw h0 ↦ ?_
    · by_cases hij : (i : ℕ) = j
      · have heq : (fun w : ℂ ↦ Function.update z j w (i : ℕ) + 1 + (δ i : ℂ)) =
            fun w : ℂ ↦ w + 1 + (δ i : ℂ) := by
          ext w; rw [hij, Function.update_self]
        rw [heq]
        exact ((differentiableOn_id.add (differentiableOn_const 1)).add
          (differentiableOn_const _))
      · have heq : (fun w : ℂ ↦ Function.update z j w (i : ℕ) + 1 + (δ i : ℂ)) =
            fun _ : ℂ ↦ z (i : ℕ) + 1 + (δ i : ℂ) := by
          ext w; rw [Function.update_of_ne hij]
        rw [heq]
        exact differentiableOn_const _
    · have := (hgap i).trans_le (hnorm_ge _ (hupd_mem w hw) i)
      simp [h0] at this

/-- Under $b_i > \varepsilon / \delta_i$ for $i < d$ and $b_i = 0$ for $i \ge d$,
`rationalTestFun d δ` admits a $(\bm{b}, \varepsilon; \mathbb{R})$-holomorphic extension uniformly
bounded by `rationalTestUpperBound d δ b ε` on `holoDomain b ε`. -/
theorem isBEpsHolomorphic_rationalTestFun (d : ℕ) {δ : Fin d → ℝ} {b : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hδ : ∀ i : Fin d, 0 < δ i) (hb_gt : ∀ i : Fin d, ε / δ i < b i)
    (hb_zero : ∀ k : ℕ, d ≤ k → b k = 0) :
    0 < rationalTestUpperBound d δ b ε ∧
      ∃ F : (ℕ → ℂ) → TauCeti.Complexification ℝ,
        IsBEpsHolomorphicExt b ε (rationalTestFun d δ) F ∧
        ∀ z ∈ holoDomain b ε, ‖F z‖ ≤ rationalTestUpperBound d δ b ε := by
  have hb_pos : ∀ i : Fin d, 0 < b i := fun i ↦ (div_pos hε (hδ i)).trans (hb_gt i)
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by
    by_cases hk : k < d
    · exact (hb_pos ⟨k, hk⟩).le
    · rw [hb_zero k (not_lt.mp hk)]
  have hden_pos : ∀ i : Fin d, 0 < δ i - ε / b i := fun i ↦ by
    have h1 : ε / b i < δ i := (div_lt_iff₀' (hb_pos i)).mpr ((div_lt_iff₀ (hδ i)).mp (hb_gt i))
    linarith
  have hM_pos : 0 < rationalTestUpperBound d δ b ε := by
    rw [rationalTestUpperBound_def]
    refine Finset.prod_pos fun i _ ↦ ?_
    have hδi := hδ i
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) (hden_pos i)
  have hadm_est : ∀ ρ : ℕ → ℝ, IsAdmissibleRho b ε ρ →
      ∀ i : Fin d, joukowskyInv (ρ i) - 1 ≤ ε / b i ∧ ρ i < zeta (1 + δ i) := fun ρ hρ i ↦ by
    rcases isAdmissibleRho_iff.mp hρ with ⟨hρ1, hsum, hle⟩
    have hterm_nn : ∀ k : ℕ, 0 ≤ ((ρ k + (ρ k)⁻¹) / 2 - 1) * b k := fun k ↦ by
      refine mul_nonneg ?_ (hb_nn k)
      have := one_le_joukowskyInv (hρ1 k)
      rw [joukowskyInv_def] at this; linarith
    have hi_le : (joukowskyInv (ρ i) - 1) * b i ≤ ε := by
      rw [joukowskyInv_def]
      exact (hsum.le_tsum (i : ℕ) fun k _ ↦ hterm_nn k).trans hle
    have hj_le : joukowskyInv (ρ i) - 1 ≤ ε / b i := (le_div_iff₀ (hb_pos i)).mpr hi_le
    have hj_lt : joukowskyInv (ρ i) < 1 + δ i := by linarith [hden_pos i]
    have h1δ : 1 ≤ 1 + δ i := by linarith [hδ i]
    refine ⟨hj_le, ?_⟩
    have hζ := strictMonoOn_zeta (one_le_joukowskyInv (hρ1 i)) h1δ hj_lt
    rwa [zeta_joukowskyInv (hρ1 i)] at hζ
  let Φ : ℂ →L[ℂ] TauCeti.Complexification ℝ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (TauCeti.Complexification.ofReal (1 : ℝ))
  let F : (ℕ → ℂ) → TauCeti.Complexification ℝ := fun z ↦ Φ (rationalTestFunComplex d δ z)
  refine ⟨hM_pos, F, ?_, ?_⟩
  · rw [isBEpsHolomorphicExt_iff]
    refine ⟨fun x _ ↦ ?_, fun ρ hρ ↦ ?_⟩
    · dsimp only [F, Φ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      have hcast : rationalTestFunComplex d δ (fun k ↦ (x k : ℂ)) =
          ((rationalTestFun d δ x : ℝ) : ℂ) := by
        rw [rationalTestFunComplex_def, rationalTestFun_def, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast; rfl
      rw [hcast, ofReal_smul_one_complexification]
    · have hholo := rationalTestFunComplex_holo_on_polyEllipse d hδ hρ.1
        (fun i ↦ (hadm_est ρ hρ i).2)
      refine ⟨Φ.continuous.comp_continuousOn hholo.2.1, fun z hz j hj ↦ ?_⟩
      exact Φ.differentiable.comp_differentiableOn (hholo.2.2 z hz j hj)
  · intro z hz
    rcases mem_holoDomain_iff.mp hz with ⟨ρ, hρ, hzρ⟩
    have hholo := rationalTestFunComplex_holo_on_polyEllipse d hδ hρ.1
      (fun i ↦ (hadm_est ρ hρ i).2)
    dsimp only [F, Φ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [norm_smul, TauCeti.Complexification.norm_ofReal, norm_one, mul_one,
      rationalTestFunComplex_def, rationalTestUpperBound_def, norm_finset_prod_complex]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hden_le : δ i - ε / b i ≤ ‖z i + 1 + (δ i : ℂ)‖ := by
      have h1 := (hadm_est ρ hρ i).1
      have h2 := (hholo.1 z hzρ i).1
      linarith
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (hden_pos i) hden_le

/-- Rescaling `rationalTestFun d δ` by `(rationalTestUpperBound d δ b ε)⁻¹` places it in
`UnitHoloBall b ε ℝ`. -/
theorem smul_rationalTestFun_mem_UnitHoloBall (d : ℕ) {δ : Fin d → ℝ} {b : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hδ : ∀ i : Fin d, 0 < δ i) (hb_gt : ∀ i : Fin d, ε / δ i < b i)
    (hb_zero : ∀ k : ℕ, d ≤ k → b k = 0) :
    (rationalTestUpperBound d δ b ε)⁻¹ • rationalTestFun d δ ∈ UnitHoloBall b ε ℝ := by
  obtain ⟨hM_pos, F, hF_ext, hF_bd⟩ := isBEpsHolomorphic_rationalTestFun d hε hδ hb_gt hb_zero
  let c : ℝ := (rationalTestUpperBound d δ b ε)⁻¹
  refine mem_unitHoloBall_iff.mpr ⟨fun z ↦ (c : ℂ) • F z, ?_, ?_⟩
  · rw [isBEpsHolomorphicExt_iff] at hF_ext ⊢
    refine ⟨fun x hx ↦ ?_, fun ρ hρ ↦ ?_⟩
    · rw [hF_ext.1 x hx]
      change (c : ℂ) • TauCeti.Complexification.ofReal (rationalTestFun d δ x) =
        TauCeti.Complexification.ofReal (c * rationalTestFun d δ x)
      apply (TauCeti.Complexification.equivProd ℝ).injective
      rw [TauCeti.Complexification.equivProd_apply, TauCeti.Complexification.equivProd_apply]
      ext <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
    · refine ⟨((hF_ext.2 ρ hρ).1).const_smul (c : ℂ), fun z hz j hj ↦ ?_⟩
      exact ((hF_ext.2 ρ hρ).2 z hz j hj).const_smul (c : ℂ)
  · intro z hz
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    calc (rationalTestUpperBound d δ b ε)⁻¹ * ‖F z‖
      _ ≤ (rationalTestUpperBound d δ b ε)⁻¹ * rationalTestUpperBound d δ b ε :=
        mul_le_mul_of_nonneg_left (hF_bd z hz) (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'

/-- Partial Basel sum $\sum_{i=1}^d i^{-2}$ appearing in the theoretical rate formulas. -/
noncomputable def harmonicSqSum (d : ℕ) : ℝ :=
  ∑ i : Fin d, (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹

theorem harmonicSqSum_def (d : ℕ) :
    harmonicSqSum d = ∑ i : Fin d, (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by rfl

/-- Theoretical algebraic convergence exponent $q_{\mathrm{thy}}$ for constant side lengths. -/
noncomputable def qThyConst (d : ℕ) (ω : ℝ) : ℝ :=
  ((Real.log (1 + 2 / harmonicSqSum d) / Real.log (zeta ω)) - 1) / 2

theorem qThyConst_def (d : ℕ) (ω : ℝ) :
    qThyConst d ω = ((Real.log (1 + 2 / harmonicSqSum d) / Real.log (zeta ω)) - 1) / 2 := by rfl

private lemma inMonotoneLp_of_support_lt {d : ℕ} {z : ℕ → ℝ} {p : ℝ} (hp0 : 0 < p)
    (hz : ∀ k : ℕ, d ≤ k → z k = 0) : InMonotoneLp p z := by
  let M : ℝ := ∑ k ∈ Finset.range d, |z k|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbdd : BddAbove (Set.range (fun k : ℕ ↦ |z k|)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k < d
    · exact Finset.single_le_sum (f := fun j ↦ |z j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hk)
    · rw [hz k (not_lt.mp hk), abs_zero]; exact hM_nn
  refine ⟨hbdd, summable_of_ne_finset_zero (s := Finset.range d) fun k hk ↦ ?_⟩
  have hkd : d ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
  have hmaj0 : monotoneMajorant z k = 0 := by
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (le_ciSup_of_le ⟨0, by rintro _ ⟨j, rfl⟩; simp [hz j.1 (hkd.trans j.2)]⟩ ⟨k, le_rfl⟩
        (by simp [hz k hkd]))
    simp [hz j.1 (hkd.trans j.2)]
  rw [hmaj0, Real.zero_rpow hp0.ne']

private lemma exists_extrapCondMonotone_quad_iff_sum {d : ℕ} {ω : ℕ → ℝ} {ε p : ℝ}
    (hω : ∀ k : ℕ, 1 ≤ ω k) (hω_gt : ∃ i₀ : Fin d, 1 < ω i₀)
    (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ b : ℕ → ℝ, (∀ i : Fin d, ε / (2 * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))) < b i) ∧
        (∀ k : ℕ, d ≤ k → b k = 0) ∧
        ExtrapCondMonotone b ω ε p) ↔
      (∑ i : Fin d, (extrapScale ω p i - 1) * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) < 2 := by
  have hα_pos : 0 < 2 / p - 1 := by
    have : 2 < 2 / p := (lt_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hscale_nn : ∀ i : Fin d, 0 ≤ extrapScale ω p i - 1 := fun i ↦ by
    rw [sub_nonneg, extrapScale_def]
    exact Real.one_le_rpow (one_le_zeta (hω i)) hα_pos.le
  obtain ⟨i₀, hi₀⟩ := hω_gt
  have hscale_i₀ : 0 < extrapScale ω p i₀ - 1 := by
    rw [sub_pos, extrapScale_def]
    exact Real.one_lt_rpow (one_lt_zeta hi₀) hα_pos
  let S_sum : ℝ := ∑ i : Fin d, (extrapScale ω p i - 1) * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
  constructor
  · rintro ⟨b, hb_gt, hb_zero, hcond⟩
    rcases extrapCondMonotone_iff.mp hcond with ⟨_, _, _, _, _, _, _, hlt⟩
    rw [tsum_eq_sum (s := Finset.range d) (fun k hk ↦ by
        rw [hb_zero k (not_lt.mp (Finset.mem_range.not.mp hk)), zero_mul]),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ b k * (extrapScale ω p k - 1)) d] at hlt
    have hsum_lt : (ε / 2) * S_sum < ∑ i : Fin d, b i * (extrapScale ω p i - 1) := by
      dsimp only [S_sum]; rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
      · convert mul_le_mul_of_nonneg_right (hb_gt i).le (hscale_nn i) using 1; ring
      · convert mul_lt_mul_of_pos_right (hb_gt i₀) hscale_i₀ using 1; ring
    have := hsum_lt.trans hlt; nlinarith
  · intro hlt
    let gap : ℝ := ε - (ε / 2) * S_sum
    have hgap_pos : 0 < gap := by dsimp only [gap]; nlinarith
    let W : ℝ := ∑ i : Fin d, (extrapScale ω p i - 1)
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hscale_nn i
    let η : ℝ := gap / (2 * (W + 1))
    have hη_pos : 0 < η := div_pos hgap_pos (by positivity)
    let b : ℕ → ℝ := fun k ↦
      if k < d then ε / (2 * (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) + η else 0
    have hb_gt : ∀ i : Fin d, ε / (2 * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))) < b i := fun i ↦ by
      simp only [b, i.2, ↓reduceIte]; linarith
    have hb_zero : ∀ k : ℕ, d ≤ k → b k = 0 := fun k hk ↦ by
      simp only [b, not_lt.mpr hk, ↓reduceIte]
    have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦
      if hk : k < d then ((div_pos hε (by positivity)).trans (hb_gt ⟨k, hk⟩)).le
      else by rw [hb_zero k (not_lt.mp hk)]
    refine ⟨b, hb_gt, hb_zero, extrapCondMonotone_iff.mpr ⟨hp0, hp1, hε, hb_nn, hω,
      inMonotoneLp_of_support_lt hp0 (fun k hk ↦ by rw [hb_zero k hk, zero_mul]),
      summable_of_ne_finset_zero (s := Finset.range d) (fun k hk ↦ by
        rw [hb_zero k (not_lt.mp (Finset.mem_range.not.mp hk)), zero_mul]), ?_⟩⟩
    rw [tsum_eq_sum (s := Finset.range d) (fun k hk ↦ by
        rw [hb_zero k (not_lt.mp (Finset.mem_range.not.mp hk)), zero_mul]),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ b k * (extrapScale ω p k - 1)) d]
    have hterm : ∀ i : Fin d, b i * (extrapScale ω p i - 1) =
        (ε / 2) * ((extrapScale ω p i - 1) * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) +
          η * (extrapScale ω p i - 1) := fun i ↦ by
      simp only [b, i.2, ↓reduceIte]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (ε / 2) * S_sum + η * W < ε
    have hηW : η * W ≤ gap / 2 := by
      have h1 : η * W ≤ η * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      have h2 : η * (W + 1) = gap / 2 := by
        dsimp only [η]; field_simp [(show W + 1 ≠ 0 by positivity)]
      linarith
    have := hgap_pos; dsimp only [gap] at this hηW; linarith

/-- Exact characterization of `qThyConst d ω`: for quadratic pole parameters
$\delta_i = 2 (i + 1)^2$ and constant side length $\omega > 1$, an exponent $p \in (0, 1)$ admits
an anisotropy sequence $b_i > \varepsilon / (2 (i + 1)^2)$ ($i < d$, $b_i = 0$ for $i \ge d$)
satisfying `ExtrapCondMonotone b (fun _ ↦ ω) ε p` if and only if $1 / p - 1 < q_{\mathrm{thy}}$. -/
theorem exists_extrapCondMonotone_quad_const_iff {d : ℕ} (hd : 0 < d) {ω ε p : ℝ}
    (hω : 1 < ω) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ b : ℕ → ℝ, (∀ i : Fin d, ε / (2 * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))) < b i) ∧
        (∀ k : ℕ, d ≤ k → b k = 0) ∧
        ExtrapCondMonotone b (fun _ ↦ ω) ε p) ↔
      1 / p - 1 < qThyConst d ω := by
  rw [exists_extrapCondMonotone_quad_iff_sum (fun _ ↦ hω.le) ⟨⟨0, hd⟩, hω⟩ hε hp0 hp1]
  have hharm_pos : 0 < harmonicSqSum d := by
    rw [harmonicSqSum_def]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty
  have hsum_eq : (∑ i : Fin d,
        (extrapScale (fun _ ↦ ω) p i - 1) * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) =
      ((zeta ω) ^ (2 / p - 1) - 1) * harmonicSqSum d := by
    simp_rw [extrapScale_def, ← Finset.mul_sum, ← harmonicSqSum_def]
  rw [hsum_eq, qThyConst_def]
  have hlogζ_pos : 0 < Real.log (zeta ω) := Real.log_pos (one_lt_zeta hω)
  have h1 : 1 / p - 1 < ((Real.log (1 + 2 / harmonicSqSum d) / Real.log (zeta ω)) - 1) / 2 ↔
      (2 / p - 1) * Real.log (zeta ω) < Real.log (1 + 2 / harmonicSqSum d) := by
    rw [lt_div_iff₀ two_pos, lt_sub_iff_add_lt, lt_div_iff₀ hlogζ_pos]
    have hα_eq : (1 / p - 1) * 2 + 1 = 2 / p - 1 := by ring
    rw [hα_eq]
  rw [h1, ← Real.log_rpow (zeta_pos hω.le),
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (zeta_pos hω.le) _) (by positivity)]
  have h2 : (zeta ω) ^ (2 / p - 1) < 1 + 2 / harmonicSqSum d ↔
      ((zeta ω) ^ (2 / p - 1) - 1) * harmonicSqSum d < 2 := by
    rw [← lt_div_iff₀ hharm_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact h2.symm

/-- When $q_{\mathrm{thy}} > 0$, `qThyConst d ω` equals the supremum of all convergence exponents
$1 / p - 1$ over $p \in (0, 1)$ admitting an admissible quadratic-pole weight sequence. -/
theorem sSup_rate_quad_const_eq_qThyConst {d : ℕ} (hd : 0 < d) {ω ε : ℝ} (hω : 1 < ω)
    (hε : 0 < ε) (hq : 0 < qThyConst d ω) :
    sSup {q : ℝ | ∃ p : ℝ, 0 < p ∧ p < 1 ∧ q = 1 / p - 1 ∧
      ∃ b : ℕ → ℝ, (∀ i : Fin d, ε / (2 * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))) < b i) ∧
        (∀ k : ℕ, d ≤ k → b k = 0) ∧ ExtrapCondMonotone b (fun _ ↦ ω) ε p} = qThyConst d ω := by
  let S_set : Set ℝ := {q : ℝ | ∃ p : ℝ, 0 < p ∧ p < 1 ∧ q = 1 / p - 1 ∧
    ∃ b : ℕ → ℝ, (∀ i : Fin d, ε / (2 * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))) < b i) ∧
      (∀ k : ℕ, d ≤ k → b k = 0) ∧ ExtrapCondMonotone b (fun _ ↦ ω) ε p}
  have hmem : ∀ q : ℝ, 0 < q → q < qThyConst d ω → q ∈ S_set := fun q hq0 hq_lt ↦ by
    let p : ℝ := 1 / (q + 1)
    have hp0 : 0 < p := one_div_pos.mpr (by linarith)
    have hp1 : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hq_eq : 1 / p - 1 = q := by dsimp only [p]; rw [one_div_one_div]; ring
    exact ⟨p, hp0, hp1, hq_eq.symm,
      (exists_extrapCondMonotone_quad_const_iff hd hω hε hp0 hp1).mpr (hq_eq.symm ▸ hq_lt)⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨qThyConst d ω / 2, hmem _ (half_pos hq) (half_lt_self hq)⟩ (fun q hqS ↦ ?_) (fun w hw ↦ ?_)
  · rcases hqS with ⟨p, hp0, hp1, rfl, hb⟩
    exact ((exists_extrapCondMonotone_quad_const_iff hd hω hε hp0 hp1).mp hb).le
  · let u : ℝ := max (qThyConst d ω / 2) ((w + qThyConst d ω) / 2)
    exact ⟨u, hmem u (lt_of_lt_of_le (half_pos hq) (le_max_left _ _))
      (max_lt (half_lt_self hq) (by linarith)), lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩

/-- Finite sum $\sum_{i=1}^d (\zeta(i^\beta)^{2/p - 1} - 1) i^{-2}$ defining $p_{\mathrm{thy}}$
under algebraic side lengths. -/
noncomputable def unboundedRateSum (d : ℕ) (β p : ℝ) : ℝ :=
  ∑ i : Fin d, ((zeta (((i.1 + 1 : ℕ) : ℝ) ^ β)) ^ (2 / p - 1) - 1) *
    (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹

theorem unboundedRateSum_def (d : ℕ) (β p : ℝ) :
    unboundedRateSum d β p =
      ∑ i : Fin d, ((zeta (((i.1 + 1 : ℕ) : ℝ) ^ β)) ^ (2 / p - 1) - 1) *
        (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by rfl

/-- Critical exponent $p_{\mathrm{thy}}$ solving `unboundedRateSum d β p = 2`. -/
noncomputable def pThyUnbounded (d : ℕ) (β : ℝ) : ℝ :=
  sInf {p : ℝ | 0 < p ∧ unboundedRateSum d β p ≤ 2}

theorem pThyUnbounded_def (d : ℕ) (β : ℝ) :
    pThyUnbounded d β = sInf {p : ℝ | 0 < p ∧ unboundedRateSum d β p ≤ 2} := by rfl

/-- Theoretical algebraic convergence exponent $q_{\mathrm{thy}} = 1 / p_{\mathrm{thy}} - 1$ for
varying side lengths $\omega_i = (i + 1)^\beta$. -/
noncomputable def qThyUnbounded (d : ℕ) (β : ℝ) : ℝ :=
  1 / pThyUnbounded d β - 1

theorem qThyUnbounded_def (d : ℕ) (β : ℝ) :
    qThyUnbounded d β = 1 / pThyUnbounded d β - 1 := by rfl

private lemma continuousOn_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {A : Set X} {g : ι → X → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- For $d \ge 2$ and $\beta > 0$, `pThyUnbounded d β` is the unique positive root in $(0, 2)$ of
`unboundedRateSum d β p = 2`, and `unboundedRateSum d β p < 2 ↔ pThyUnbounded d β < p` on
$(0, \infty)$. -/
theorem unboundedRateSum_pThyUnbounded {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    0 < pThyUnbounded d β ∧
      pThyUnbounded d β < 2 ∧
      unboundedRateSum d β (pThyUnbounded d β) = 2 ∧
      ∀ p : ℝ, 0 < p → (unboundedRateSum d β p < 2 ↔ pThyUnbounded d β < p) := by
  have hanti : StrictAntiOn (unboundedRateSum d β) (Set.Ioi 0) := by
    intro p₁ hp₁ p₂ _ hp12
    have hexp_lt : 2 / p₂ - 1 < 2 / p₁ - 1 := by
      have : 2 / p₂ < 2 / p₁ := div_lt_div_of_pos_left two_pos hp₁ hp12
      linarith
    rw [unboundedRateSum_def, unboundedRateSum_def]
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity))
      ⟨⟨1, by omega⟩, Finset.mem_univ _, mul_lt_mul_of_pos_right ?_ (by positivity)⟩
    · have hζ1 := one_le_zeta (Real.one_le_rpow (by norm_cast; omega : 1 ≤ ((i.1 + 1 : ℕ) : ℝ))
        hβ.le)
      linarith [Real.rpow_le_rpow_of_exponent_le hζ1 hexp_lt.le]
    · have hζ_gt1 := one_lt_zeta (Real.one_lt_rpow (by norm_num : 1 < ((1 + 1 : ℕ) : ℝ)) hβ)
      linarith [Real.rpow_lt_rpow_of_exponent_lt hζ_gt1 hexp_lt]
  have hcont : ContinuousOn (unboundedRateSum d β) (Set.Ioi 0) := by
    rw [show unboundedRateSum d β = fun p : ℝ ↦
        ∑ i : Fin d, ((zeta (((i.1 + 1 : ℕ) : ℝ) ^ β)) ^ (2 / p - 1) - 1) *
          (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
      from funext (unboundedRateSum_def d β)]
    refine continuousOn_finset_sum_real Finset.univ fun i _ ↦ ?_
    have hζ_pos : 0 < zeta (((i.1 + 1 : ℕ) : ℝ) ^ β) :=
      zeta_pos (Real.one_le_rpow (by norm_cast; omega) hβ.le)
    have hexp_cont : ContinuousOn (fun p : ℝ ↦ 2 / p - 1) (Set.Ioi 0) :=
      (continuousOn_const.div continuousOn_id fun _ hp ↦ ne_of_gt hp).sub continuousOn_const
    have hfun_eq : (fun p : ℝ ↦
          ((zeta (((i.1 + 1 : ℕ) : ℝ) ^ β)) ^ (2 / p - 1) - 1) *
            (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) =
        fun p : ℝ ↦
          (Real.exp (Real.log (zeta (((i.1 + 1 : ℕ) : ℝ) ^ β)) * (2 / p - 1)) - 1) *
            (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
      ext p; rw [Real.rpow_def_of_pos hζ_pos]
    rw [hfun_eq]
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hexp_cont)).sub
      continuousOn_const).mul continuousOn_const
  let ζ₂ : ℝ := zeta (((1 + 1 : ℕ) : ℝ) ^ β)
  have hζ₂_gt1 : 1 < ζ₂ := one_lt_zeta (Real.one_lt_rpow (by norm_num) hβ)
  have hlog_pos : 0 < Real.log ζ₂ := Real.log_pos hζ₂_gt1
  let M_exp : ℝ := Real.log 10 / Real.log ζ₂ + 1
  have hM_gt1 : 1 < M_exp := by
    dsimp only [M_exp]; linarith [div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 10)) hlog_pos]
  let a : ℝ := 2 / (M_exp + 1)
  have ha_pos : 0 < a := div_pos two_pos (by linarith)
  have ha_lt2 : a < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hexp_a : 2 / a - 1 = M_exp := by
    dsimp only [a]; field_simp [(show M_exp + 1 ≠ 0 by linarith)]; ring
  have hpow_gt10 : 10 < ζ₂ ^ (2 / a - 1) := by
    rw [hexp_a, Real.rpow_def_of_pos (zero_lt_one.trans hζ₂_gt1),
      ← Real.exp_log (by norm_num : (0 : ℝ) < 10)]
    refine Real.exp_lt_exp.mpr ?_
    have h2 := (div_lt_iff₀ hlog_pos).mp (show Real.log 10 / Real.log ζ₂ < M_exp by
      dsimp only [M_exp]; linarith)
    linarith
  have ha_gt2 : 2 < unboundedRateSum d β a := by
    rw [unboundedRateSum_def]
    let i₁ : Fin d := ⟨1, by omega⟩
    have hle_sum := Finset.single_le_sum
      (f := fun i : Fin d ↦ ((zeta (((i.1 + 1 : ℕ) : ℝ) ^ β)) ^ (2 / a - 1) - 1) *
        (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹)
      (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow
        (one_le_zeta (Real.one_le_rpow (by norm_cast; omega) hβ.le)) (by linarith)))
        (by positivity)) (Finset.mem_univ i₁)
    have hi₁_gt : 2 < ((zeta (((i₁.1 + 1 : ℕ) : ℝ) ^ β)) ^ (2 / a - 1) - 1) *
        (((i₁.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
      change 2 < (ζ₂ ^ (2 / a - 1) - 1) * (((1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
      rw [show (((1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ = 1 / 4 by norm_num]; linarith
    exact hi₁_gt.trans_le hle_sum
  have hivt : (2 : ℝ) ∈ unboundedRateSum d β '' Set.Ioo a 2 := by
    apply intermediate_value_Ioo' ha_lt2.le (hcont.mono fun x hx ↦ ha_pos.trans_le hx.1)
    rw [show unboundedRateSum d β 2 = 0 by rw [unboundedRateSum_def]; norm_num]
    exact ⟨two_pos, ha_gt2⟩
  rcases hivt with ⟨pstar, ⟨hp_gt_a, hp_lt2⟩, hp_eq2⟩
  have hp_pos : 0 < pstar := ha_pos.trans hp_gt_a
  have hset_eq : {p : ℝ | 0 < p ∧ unboundedRateSum d β p ≤ 2} = Set.Ici pstar := by
    ext p; change (0 < p ∧ unboundedRateSum d β p ≤ 2) ↔ p ∈ Set.Ici pstar; rw [Set.mem_Ici]
    refine ⟨fun ⟨hp0, hle⟩ ↦ ?_, fun hge ↦ ⟨hp_pos.trans_le hge, ?_⟩⟩
    · by_contra hlt; push Not at hlt; linarith [hanti hp0 hp_pos hlt]
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hp_eq2.le
      · exact (hanti hp_pos (hp_pos.trans hgt) hgt).le.trans hp_eq2.le
  rw [show pThyUnbounded d β = pstar by rw [pThyUnbounded_def, hset_eq, csInf_Ici]]
  refine ⟨hp_pos, hp_lt2, hp_eq2, fun p hp0 ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · linarith
    · linarith [hanti hp0 hp_pos hlt']
  · exact (hanti hp_pos hp0 hgt).trans_eq hp_eq2

/-- Exact characterization of `qThyUnbounded d β`: for $d \ge 2$, $\beta > 0$, and $p \in (0, 1)$,
an anisotropy sequence $b_i > \varepsilon / (2 (i + 1)^2)$ ($i < d$, $b_i = 0$ for $i \ge d$)
satisfies `ExtrapCondMonotone b (algSideSeq β) ε p` if and only if
$1 / p - 1 < q_{\mathrm{thy}}$. -/
theorem exists_extrapCondMonotone_quad_unbounded_iff {d : ℕ} (hd : 2 ≤ d) {β ε p : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ b : ℕ → ℝ, (∀ i : Fin d, ε / (2 * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))) < b i) ∧
        (∀ k : ℕ, d ≤ k → b k = 0) ∧
        ExtrapCondMonotone b (algSideSeq β) ε p) ↔
      1 / p - 1 < qThyUnbounded d β := by
  have h1gt : 1 < algSideSeq β (⟨1, by omega⟩ : Fin d) := by
    rw [algSideSeq_def]; exact Real.one_lt_rpow (by norm_num) hβ
  rw [exists_extrapCondMonotone_quad_iff_sum (one_le_algSideSeq hβ.le)
    ⟨⟨1, by omega⟩, h1gt⟩ hε hp0 hp1]
  have hsum_eq : (∑ i : Fin d,
        (extrapScale (algSideSeq β) p i - 1) * (((i.1 + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) =
      unboundedRateSum d β p := by
    rw [unboundedRateSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [extrapScale_def, algSideSeq_def]
  rw [hsum_eq]
  obtain ⟨hpthy_pos, _, _, hlt_iff⟩ := unboundedRateSum_pThyUnbounded hd hβ
  rw [qThyUnbounded_def, sub_lt_sub_iff_right, one_div_lt_one_div hp0 hpthy_pos]
  exact hlt_iff p hp0

end RationalBenchmarkAndRates

/-! ### 6. Adaptive Least Squares (ALS) Margin, Reduced Margin, and Bulk Chasing -/

section AdaptiveLeastSquares

/-- Multi-index margin $\mathcal{M}(S) = \{\bm{n} \notin S : \exists j,\, n_j \ne 0 \land
\bm{n} - \bm{e}_j \in S\}$. -/
def alsMargin (S : Set (ℕ →₀ ℕ)) : Set (ℕ →₀ ℕ) :=
  {n | n ∉ S ∧ ∃ j : ℕ, n j ≠ 0 ∧ n - Finsupp.single j 1 ∈ S}

theorem alsMargin_def (S : Set (ℕ →₀ ℕ)) :
    alsMargin S = {n | n ∉ S ∧ ∃ j : ℕ, n j ≠ 0 ∧ n - Finsupp.single j 1 ∈ S} := by rfl

@[simp]
theorem mem_alsMargin_iff {S : Set (ℕ →₀ ℕ)} {n : ℕ →₀ ℕ} :
    n ∈ alsMargin S ↔ n ∉ S ∧ ∃ j : ℕ, n j ≠ 0 ∧ n - Finsupp.single j 1 ∈ S := by rfl

/-- Reduced margin $\mathcal{R}(S) = \{\bm{n} \in \mathcal{M}(S) : \forall j,\, n_j \ne 0 \implies
\bm{n} - \bm{e}_j \in S\}$. -/
def alsReducedMargin (S : Set (ℕ →₀ ℕ)) : Set (ℕ →₀ ℕ) :=
  {n ∈ alsMargin S | ∀ j : ℕ, n j ≠ 0 → n - Finsupp.single j 1 ∈ S}

theorem alsReducedMargin_def (S : Set (ℕ →₀ ℕ)) :
    alsReducedMargin S = {n ∈ alsMargin S | ∀ j : ℕ, n j ≠ 0 → n - Finsupp.single j 1 ∈ S} := by
  rfl

@[simp]
theorem mem_alsReducedMargin_iff {S : Set (ℕ →₀ ℕ)} {n : ℕ →₀ ℕ} :
    n ∈ alsReducedMargin S ↔
      n ∈ alsMargin S ∧ ∀ j : ℕ, n j ≠ 0 → n - Finsupp.single j 1 ∈ S := by rfl

theorem alsReducedMargin_subset_alsMargin (S : Set (ℕ →₀ ℕ)) :
    alsReducedMargin S ⊆ alsMargin S := fun _ hn ↦ (mem_alsReducedMargin_iff.mp hn).1

/-- Adding any subset $T \subseteq \mathcal{R}(S)$ of the reduced margin to a lower index set $S$
preserves `IsLowerIndexSet`. -/
theorem isLowerIndexSet_union_of_subset_alsReducedMargin {S T : Set (ℕ →₀ ℕ)}
    (hS : IsLowerIndexSet S) (hT : T ⊆ alsReducedMargin S) :
    IsLowerIndexSet (S ∪ T) := by
  rw [isLowerIndexSet_iff]
  rintro n (hnS | hnT) m hmn
  · exact Or.inl (hS n hnS m hmn)
  · by_cases hmeq : m = n
    · exact Or.inr (hmeq ▸ hnT)
    · have hex : ∃ j : ℕ, m j < n j := by
        by_contra hall
        push Not at hall
        exact hmeq (Finsupp.ext fun j ↦ le_antisymm (hmn j) (hall j))
      obtain ⟨j, hj⟩ := hex
      have hnj_ne : n j ≠ 0 := Nat.pos_iff_ne_zero.mp ( Nat.zero_le (m j) |>.trans_lt hj )
      have hsub_mem : n - Finsupp.single j 1 ∈ S :=
        (mem_alsReducedMargin_iff.mp (hT hnT)).2 j hnj_ne
      have hm_le : m ≤ n - Finsupp.single j 1 := fun k ↦ by
        rw [Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hkj : j = k
        · subst hkj; simp only [↓reduceIte]; omega
        · simp only [hkj, ↓reduceIte, Nat.sub_zero]; exact hmn k
      exact Or.inl (hS _ hsub_mem m hm_le)

/-- Bulk-chasing optimality predicate `IsBulkSet R e β T`: $T \subseteq R$ has minimal positive
cardinality among subsets capturing at least a fraction $\beta$ of $\sum_{\bm{n} \in R} e(\bm{n})$.
-/
def IsBulkSet (R : Finset (ℕ →₀ ℕ)) (e : (ℕ →₀ ℕ) → ℝ) (β : ℝ) (T : Finset (ℕ →₀ ℕ)) : Prop :=
  T ⊆ R ∧ T.Nonempty ∧ β * (∑ n ∈ R, e n) ≤ ∑ n ∈ T, e n ∧
    ∀ T' : Finset (ℕ →₀ ℕ),
      T' ⊆ R → T'.Nonempty → β * (∑ n ∈ R, e n) ≤ ∑ n ∈ T', e n → T.card ≤ T'.card

theorem isBulkSet_iff {R : Finset (ℕ →₀ ℕ)} {e : (ℕ →₀ ℕ) → ℝ} {β : ℝ} {T : Finset (ℕ →₀ ℕ)} :
    IsBulkSet R e β T ↔
      T ⊆ R ∧ T.Nonempty ∧ β * (∑ n ∈ R, e n) ≤ ∑ n ∈ T, e n ∧
        ∀ T' : Finset (ℕ →₀ ℕ),
          T' ⊆ R → T'.Nonempty → β * (∑ n ∈ R, e n) ≤ ∑ n ∈ T', e n → T.card ≤ T'.card := by rfl

/-- Discrete empirical residual estimator $e(\bm{n}) = \bigl|\frac{1}{m} \sum_{i=1}^m
(f(\bm{x}_i) - \hat{f}(\bm{x}_i)) \Psi_{\bm{n}}(\bm{x}_i)\bigr|^2$. -/
noncomputable def alsBulkEstimator {m : ℕ} (f fHat : (ℕ → ℝ) → ℝ)
    (x : Fin m → (ℕ → ℝ)) (n : ℕ →₀ ℕ) : ℝ :=
  |((m : ℝ)⁻¹) * ∑ i : Fin m, (f (x i) - fHat (x i)) * tensorLegPoly n (x i)| ^ 2

theorem alsBulkEstimator_def {m : ℕ} (f fHat : (ℕ → ℝ) → ℝ) (x : Fin m → (ℕ → ℝ))
    (n : ℕ →₀ ℕ) :
    alsBulkEstimator f fHat x n =
      |((m : ℝ)⁻¹) * ∑ i : Fin m, (f (x i) - fHat (x i)) * tensorLegPoly n (x i)| ^ 2 := by rfl

theorem alsBulkEstimator_nonneg {m : ℕ} (f fHat : (ℕ → ℝ) → ℝ) (x : Fin m → (ℕ → ℝ))
    (n : ℕ →₀ ℕ) :
    0 ≤ alsBulkEstimator f fHat x n := by
  rw [alsBulkEstimator_def]; exact sq_nonneg _

/-- Existence of an optimal bulk-chasing set `T` for any finite nonempty candidate set `R`,
nonnegative residual `e` on `R`, and parameter $\beta \le 1$. -/
theorem exists_isBulkSet {R : Finset (ℕ →₀ ℕ)} (hR : R.Nonempty) {e : (ℕ →₀ ℕ) → ℝ}
    (he : ∀ n ∈ R, 0 ≤ e n) {β : ℝ} (hβ : β ≤ 1) :
    ∃ T : Finset (ℕ →₀ ℕ), IsBulkSet R e β T := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ T : Finset (ℕ →₀ ℕ), T ⊆ R ∧ T.Nonempty ∧ β * (∑ n ∈ R, e n) ≤ ∑ n ∈ T, e n ∧ T.card = k
  have hex : ∃ k : ℕ, P k := by
    refine ⟨R.card, R, Finset.Subset.refl R, hR, ?_, rfl⟩
    have hsum_nn : 0 ≤ ∑ n ∈ R, e n := Finset.sum_nonneg he
    nlinarith
  obtain ⟨T, hTR, hTne, hTsum, hTcard⟩ := Nat.find_spec hex
  refine ⟨T, isBulkSet_iff.mpr ⟨hTR, hTne, hTsum, fun T' hT'R hT'ne hT'sum ↦ ?_⟩⟩
  rw [hTcard]
  exact Nat.find_min' hex ⟨T', hT'R, hT'ne, hT'sum, rfl⟩

/-- Existence of an optimal bulk-chasing set for `alsBulkEstimator` and any $\beta \le 1$. -/
theorem exists_isBulkSet_alsBulkEstimator {m : ℕ} {R : Finset (ℕ →₀ ℕ)} (hR : R.Nonempty)
    (f fHat : (ℕ → ℝ) → ℝ) (x : Fin m → (ℕ → ℝ)) {β : ℝ} (hβ : β ≤ 1) :
    ∃ T : Finset (ℕ →₀ ℕ), IsBulkSet R (alsBulkEstimator f fHat x) β T :=
  exists_isBulkSet hR (fun n _ ↦ alsBulkEstimator_nonneg f fHat x n) hβ

end AdaptiveLeastSquares

end
end Papers.arxiv_2609_36709
