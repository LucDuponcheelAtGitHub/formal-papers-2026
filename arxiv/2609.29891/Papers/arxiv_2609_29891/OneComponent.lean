module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.OneComponentDefs
public import Papers.arxiv_2609_29891.MainTheorem
public import Papers.arxiv_2609_29891.StandardCoefficients

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 3.3: Improved Long-Time Theorem for the One-Component Becker--Döring System

Formalizes Section 3.3 (`MainTheorem.tex` lines 71–83, `theorems/longtimeSlemrod.tex`,
`Introduction.tex` lines 30–36) of Jens Scholten, *Long Time Behaviour of the Two-Component
Becker--Döring System* (`arXiv:2609.29891v2`), establishing long-time convergence to equilibrium
for the one-component Becker--Döring system under the decoupled energy-ratio and dyadic-block
condition `HasImprovedOcCond`, via the binomial coloring reduction, under standard Lean axioms:

1. **Gibbs free-energy decomposition (`tendsto_root_of_ratio`,
   `hasGibbsFreeEnergyDecomp_twoCompQ`)**: verifies `HasGibbsFreeEnergyDecomp` for
   $Q_{r,s} = \binom{r+s}{r} Q_{r+s}$ with ideal-entropy potential
   `standardPhi 1 (1 / zs) (1 / zs)` and radial step factor $z_s Q_{r+s+1} / Q_{r+s}$.
2. **Kinetic ratio bound (`hasKineticRatioBound_twoCompA`)**: lifts `HasImprovedOcCond A Q1 zs` and
   $A_r = \mathcal{O}(r)$ to `HasKineticRatioBound (twoCompA A) (twoCompA A) κ`.
3. **Region of existence and steady-state selection (`regionOfExistence_twoCompQ_iff`,
   `add_le_zs_of_mem_regionOfExistence_twoCompQ`, `isSteadyStateLimit_twoCompQ_half`)**:
   characterizes $\mathcal{E}(Q)$ via $\bar{c}^{u+v} \in \mathrm{OcInXPlus}$, proves $u + v \le z_s$
   on $\mathcal{E}(Q)$, and verifies `IsSteadyStateLimit` at $(z_*/2, z_*/2)$ for
   $z_* = \mathrm{ocLimitFugacity}(Q_1, z_s, \rho)$ in both subcritical and supercritical regimes.
4. **Improved one-component long-time convergence (`summable_ocRelEntropy_ocEquil`,
   `tendsto_coord_of_ocRelEntropy_zero`, `longtime_ocBD_new`, `longtime_ocBD_new_of_unique`)**:
   proves global mild existence, coordinatewise convergence $x_r(t) \to z_*^r Q_r$, and relative
   entropy convergence $H[x(t) \mid \bar{c}^{z_*}] \to 0$.
5. **Parity-oscillating non-vacuity (`ocMonomerInit`, `osc_longtime_ocBD_new`,
   `osc_exists_longtime_solution`)**: instantiates `longtime_ocBD_new` on
   `(oscA α, oscB α zs, normKelvinQ zs)`, which violates Slemrod's monotonicity bound.

Source discrepancies: None.
-/

public section

open scoped ENNReal
open Filter Topology Set

namespace Papers.arxiv_2609_29891

/-! ### Ratio-to-Root Asymptotics and Binomial Gibbs Free-Energy Decomposition -/

/-- Ratio-to-root limit: if $Q_r > 0$ for all $r \ge 1$ and $Q_r / Q_{r+1} \to z_s > 0$, then
$Q_r^{1/r} \to 1 / z_s$ as $r \to \infty$. -/
theorem tendsto_root_of_ratio {Q1 : ℕ → ℝ} {zs : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hratio : Tendsto (fun r : ℕ ↦ Q1 r / Q1 (r + 1)) atTop (nhds zs)) :
    Tendsto (fun r : ℕ ↦ (Q1 r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)) := by
  set μ : ℝ := Real.log (1 / zs)
  let a : ℕ → ℝ := fun k ↦ Real.log (Q1 (k + 1)) - Real.log (Q1 k)
  have ha : Tendsto a atTop (nhds μ) := by
    have hinv : Tendsto (fun k : ℕ ↦ (Q1 k / Q1 (k + 1))⁻¹) atTop (nhds (1 / zs)) := by
      simpa only [one_div] using hratio.inv₀ hzs.ne'
    refine ((Real.continuousAt_log (one_div_pos.mpr hzs).ne').tendsto.comp hinv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [Function.comp_def, a]
    rw [inv_div, Real.log_div (hQ1 (k + 1) (by omega)).ne' (hQ1 k hk).ne']
  have htel : ∀ r ≥ 1, Real.log (Q1 1) + ∑ k ∈ Finset.Ico 1 r, a k = Real.log (Q1 r) := by
    intro r hr; induction r, hr using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← add_assoc, ih]; dsimp [a]; ring
  have hlog : Tendsto (fun r : ℕ ↦ Real.log (Q1 r) / (r : ℝ)) atTop (nhds μ) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
    set N : ℕ := max 1 N₀; have h1N : 1 ≤ N := le_max_left 1 N₀
    let b : ℕ → ℝ := fun k ↦ a k - μ
    set C : ℝ := |Real.log (Q1 1) - μ| + ∑ k ∈ Finset.Ico 1 N, |b k|
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨max N M₀, fun r hr ↦ ?_⟩
    have hNr : N ≤ r := (le_max_left N M₀).trans hr; have hr1 : 1 ≤ r := h1N.trans hNr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hC_lt : C / (r : ℝ) < ε / 2 := (div_lt_iff₀ hr_pos).mpr <| by
      linarith [(div_lt_iff₀ hε).mp (hM₀.trans_le (Nat.cast_le.mpr ((le_max_right N M₀).trans hr)))]
    have hsum_b : ∑ k ∈ Finset.Ico 1 r, b k =
        Real.log (Q1 r) - (r : ℝ) * μ - (Real.log (Q1 1) - μ) := by
      dsimp only [b]; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hr1, Nat.cast_one]; linarith [htel r hr1]
    have hsplit : Real.log (Q1 r) - (r : ℝ) * μ =
        (Real.log (Q1 1) - μ) + (∑ k ∈ Finset.Ico 1 N, b k) + ∑ k ∈ Finset.Ico N r, b k := by
      rw [add_assoc, Finset.sum_Ico_consecutive b h1N hNr]; linarith [hsum_b]
    have htail : ∑ k ∈ Finset.Ico N r, |b k| ≤ (r : ℝ) * (ε / 2) :=
      (Finset.sum_le_sum (g := fun _ ↦ ε / 2) fun k hk ↦ by
        have hd := hN₀ k ((le_max_right 1 N₀).trans (Finset.mem_Ico.mp hk).1)
        rw [Real.dist_eq] at hd; exact hd.le).trans <| by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r N)) (half_pos hε).le
    have habs : |Real.log (Q1 r) - (r : ℝ) * μ| ≤ C + (r : ℝ) * (ε / 2) := by
      rw [hsplit]
      linarith [abs_add_le ((Real.log (Q1 1) - μ) + ∑ k ∈ Finset.Ico 1 N, b k)
          (∑ k ∈ Finset.Ico N r, b k),
        abs_add_le (Real.log (Q1 1) - μ) (∑ k ∈ Finset.Ico 1 N, b k),
        Finset.abs_sum_le_sum_abs b (Finset.Ico 1 N), Finset.abs_sum_le_sum_abs b (Finset.Ico N r)]
    rw [Real.dist_eq, show Real.log (Q1 r) / (r : ℝ) - μ =
      (Real.log (Q1 r) - (r : ℝ) * μ) / (r : ℝ) by field_simp [hr_pos.ne'],
      abs_div, abs_of_pos hr_pos]
    calc |Real.log (Q1 r) - (r : ℝ) * μ| / (r : ℝ)
        ≤ (C + (r : ℝ) * (ε / 2)) / (r : ℝ) := div_le_div_of_nonneg_right habs hr_pos.le
      _ = C / (r : ℝ) + ε / 2 := by field_simp [hr_pos.ne']
      _ < ε := by linarith
  have hexp : Tendsto (fun r : ℕ ↦ Real.exp (Real.log (Q1 r) / (r : ℝ))) atTop (nhds (1 / zs)) := by
    simpa only [Function.comp_def, μ, Real.exp_log (one_div_pos.mpr hzs)] using
      (Real.continuous_exp.tendsto μ).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [Real.rpow_def_of_pos (hQ1 r hr), mul_one_div]

/-- Verification of `HasGibbsFreeEnergyDecomp` for the binomial two-component partition function
`twoCompQ Q1` with ideal-mixing potential `standardPhi 1 (1 / zs) (1 / zs)` and radial error factor
$f_{r,s} = g_{r,s} = z_s Q_{r+s+1} / Q_{r+s}$ when $Q_r / Q_{r+1} \to z_s > 0$. -/
theorem hasGibbsFreeEnergyDecomp_twoCompQ {Q1 : ℕ → ℝ} {zs : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hratio : Tendsto (fun r : ℕ ↦ Q1 r / Q1 (r + 1)) atTop (nhds zs)) :
    HasGibbsFreeEnergyDecomp (twoCompQ Q1) (standardPhi 1 (1 / zs) (1 / zs))
      (fun p ↦ zs * (Q1 (p.1 + p.2 + 1) / Q1 (p.1 + p.2)))
      (fun p ↦ zs * (Q1 (p.1 + p.2 + 1) / Q1 (p.1 + p.2))) := by
  have hlam : 0 < 1 / zs := one_div_pos.mpr hzs
  obtain ⟨_, hC2, hCont, hl₁, hl₀, _, _, hConc, hb₀, hb₁, _, _⟩ :=
    hasGibbsFreeEnergyDecomp_def.mp
      (standardCoeffApplicable zero_lt_one le_rfl hlam hlam zero_lt_one zero_lt_one le_rfl
        (qLow := fun _ ↦ 1) (fun _ _ _ ↦ zero_lt_one)).1
  set Φ := standardPhi 1 (1 / zs) (1 / zs)
  let f : ℕ × ℕ → ℝ := fun p ↦ zs * (Q1 (p.1 + p.2 + 1) / Q1 (p.1 + p.2))
  have hQ_pos : ∀ p ∈ Omega, 0 < twoCompQ Q1 p := fun p hp ↦
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))) (hQ1 _ hp)
  have hStep : ∀ p ∈ Omega,
      twoCompQ Q1 (p.1 + 1, p.2) / twoCompQ Q1 p =
        phiGibbs Φ (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * f p ∧
      twoCompQ Q1 (p.1, p.2 + 1) / twoCompQ Q1 p =
        psiGibbs Φ ((p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * f p := by
    intro ⟨r, s⟩ hp
    have hrs : 1 ≤ r + s := mem_Omega_iff.mp hp
    have hden_pos : (0 : ℝ) < ((r + s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose (r + s) r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right r s))
    have hQrs_ne : Q1 (r + s) ≠ 0 := (hQ1 (r + s) hrs).ne'
    constructor
    · set ξ₁ : ℝ := ((r + 1 : ℕ) : ℝ) / ((r + s + 1 : ℕ) : ℝ)
      have hξ₁ : ξ₁ ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hr1_pos hden_pos, (div_le_one hden_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      have hch1 : ((Nat.choose (r + 1 + s) (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          ((r + s + 1 : ℕ) : ℝ) * (Nat.choose (r + s) r : ℝ) := by
        rw [show r + 1 + s = r + s + 1 by omega]
        exact_mod_cast (Nat.add_one_mul_choose_eq (r + s) r).symm
      rw [phiGibbs_standardPhi hlam hξ₁, Real.rpow_one]
      dsimp only [twoCompQ_apply, f, ξ₁]
      rw [show r + 1 + s = r + s + 1 by omega] at hch1 ⊢
      field_simp [hzs.ne', hr1_pos.ne', hden_pos.ne', hch_pos.ne', hQrs_ne]
      linear_combination Q1 (r + s + 1) * hch1
    · set ξ₂ : ℝ := (r : ℝ) / ((r + s + 1 : ℕ) : ℝ)
      have hξ₂ : ξ₂ ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg r) hden_pos.le,
          (div_lt_one hden_pos).mpr (Nat.cast_lt.mpr (by omega))⟩
      have h1sub : 1 - ξ₂ = ((s + 1 : ℕ) : ℝ) / ((r + s + 1 : ℕ) : ℝ) := by
        dsimp only [ξ₂]; rw [one_sub_div hden_pos.ne']; congr 1; push_cast; ring
      have hch2 : ((Nat.choose (r + (s + 1)) r : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((r + s + 1 : ℕ) : ℝ) * (Nat.choose (r + s) r : ℝ) := by
        have hsym1 : Nat.choose (r + (s + 1)) r = Nat.choose (s + r + 1) (s + 1) := by
          rw [show s + r + 1 = r + (s + 1) by omega]; exact Nat.choose_symm_add
        have hsym2 : Nat.choose (r + s) r = Nat.choose (s + r) s := by
          rw [show s + r = r + s by omega]; exact Nat.choose_symm_add
        rw [hsym1, hsym2, show r + s + 1 = s + r + 1 by omega]
        exact_mod_cast (Nat.add_one_mul_choose_eq (s + r) s).symm
      rw [psiGibbs_standardPhi hlam hξ₂, Real.rpow_one, h1sub]
      dsimp only [twoCompQ_apply, f]
      rw [show r + (s + 1) = r + s + 1 by omega] at hch2 ⊢
      field_simp [hzs.ne', hs1_pos.ne', hden_pos.ne', hch_pos.ne', hQrs_ne]
      linear_combination Q1 (r + s + 1) * hch2
  have hf_lim : ∀ ε > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → |1 - f p| < ε ∧ |1 - f p| < ε := by
    have ht : Tendsto (fun n : ℕ ↦ zs * (Q1 (n + 1) / Q1 n)) atTop (nhds 1) := by
      have hinv := (hratio.inv₀ hzs.ne').const_mul zs
      rw [mul_inv_cancel₀ hzs.ne'] at hinv
      exact hinv.congr fun n ↦ by simp only [inv_div]
    intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨N, fun p _ hpN ↦ ?_⟩
    have hd := hN (p.1 + p.2) hpN; rw [Real.dist_eq, abs_sub_comm] at hd; exact ⟨hd, hd⟩
  have hf_pos : ∀ n ≥ 1, 0 < zs * (Q1 (n + 1) / Q1 n) := fun n hn ↦
    mul_pos hzs (div_pos (hQ1 (n + 1) (by omega)) (hQ1 n hn))
  refine hasGibbsFreeEnergyDecomp_def.mpr
    ⟨hQ_pos, hC2, hCont, hl₁, hl₀, hStep, hf_lim, hConc, hb₀, hb₁,
      fun ε hε ↦ ⟨1, fun n hn r hr0 hrn ↦ by
        dsimp only [f]; rw [show r + (n - r) = n by omega, show r - 1 + (n - r + 1) = n by omega,
          div_self (hf_pos n hn).ne', one_pow]; linarith⟩,
      fun ε hε ↦ ⟨1, fun n hn r hrn ↦ by
        dsimp only [f]; rw [show r + 1 + (n - r - 1) = n by omega, show r + (n - r) = n by omega,
          div_self (hf_pos n hn).ne', one_pow]; linarith⟩⟩

/-! ### Kinetic Ratio Bound for Binomial Coagulation Kernels -/

/-- Under positivity, sublinear growth $A_r \le C r$, and `HasImprovedOcCond A Q1 zs`, the binomial
coagulation kernel `twoCompA A` satisfies `HasKineticRatioBound`. -/
theorem hasKineticRatioBound_twoCompA {A Q1 : ℕ → ℝ} {zs : ℝ}
    (hA_pos : ∀ r ≥ 1, 0 < A r) (hA_sub : ∃ C : ℝ, ∀ r ≥ 1, A r ≤ C * (r : ℝ))
    (hImp : HasImprovedOcCond A Q1 zs) :
    ∃ κ > 0, HasKineticRatioBound (twoCompA A) (twoCompA A) κ := by
  obtain ⟨C, hC⟩ := hA_sub
  obtain ⟨_, κ, hκ, hdyad⟩ := hasImprovedOcCond_def.mp hImp
  refine ⟨κ, hκ, hasKineticRatioBound_def.mpr ⟨?_, fun _ hp ↦ ⟨hA_pos _ hp, hA_pos _ hp⟩, hκ, ?_⟩⟩
  · refine hasSublinearCoag_def.mpr
      ⟨fun _ hp ↦ ⟨(hA_pos _ hp).le, (hA_pos _ hp).le⟩, 2 * C, fun p hp ↦ ?_⟩
    dsimp only [twoCompA_apply]; linarith [hC (p.1 + p.2) hp]
  · intro N hN p hp hp3N q hq hqN
    dsimp only [twoCompA_apply]; rw [max_self, min_self]
    exact hdyad N hN (p.1 + p.2) (q.1 + q.2) hp hp3N hq hqN

/-! ### Region of Existence and Steady-State Selection for `twoCompQ` -/

private lemma equil_twoCompQ_eq (Q1 : ℕ → ℝ) (q z : ℝ) :
    equil (twoCompQ Q1) (q * z) ((1 - q) * z) = binomialLift q (ocEquil Q1 z) :=
  funext fun p ↦ by
    simp only [equil_apply, twoCompQ_apply, binomialLift_apply, ocEquil_apply, mul_pow, pow_add]
    ring

private lemma equil_twoCompQ_half (Q1 : ℕ → ℝ) (z : ℝ) :
    equil (twoCompQ Q1) (z / 2) (z / 2) = binomialLift (1 / 2) (ocEquil Q1 z) := by
  have h := equil_twoCompQ_eq Q1 (1 / 2) z
  rwa [show (1 / 2 : ℝ) * z = z / 2 by ring, show (1 - (1 / 2 : ℝ)) * z = z / 2 by ring] at h

/-- Characterization of `regionOfExistence (twoCompQ Q1)`: $(u, v) \in \mathcal{E}$ if and only if
$u, v \ge 0$ and the one-component equilibrium $\bar{c}^{u+v}$ lies in `OcInXPlus`. -/
theorem regionOfExistence_twoCompQ_iff {Q1 : ℕ → ℝ} {u v : ℝ} :
    (u, v) ∈ regionOfExistence (twoCompQ Q1) ↔
      0 ≤ u ∧ 0 ≤ v ∧ OcInXPlus (ocEquil Q1 (u + v)) := by
  rw [mem_regionOfExistence_iff]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := ⟨by linarith, by linarith⟩
    have heq0 : ∀ p ∈ Omega, equil (twoCompQ Q1) 0 0 p = 0 := fun p hp ↦ by
      have hp1 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by have := mem_Omega_iff.mp hp; omega
      rcases hp1 with h1 | h2
      · simp [equil_apply, zero_pow h1]
      · simp [equil_apply, zero_pow h2]
    have hoc0 : ∀ n ≥ 1, ocEquil Q1 0 n = 0 := fun n hn ↦ by
      simp [ocEquil_apply, zero_pow (by omega : n ≠ 0)]
    have hL : InXPlus (equil (twoCompQ Q1) 0 0) :=
      ⟨fun p hp ↦ (heq0 p hp).symm.le,
        summable_zero.congr fun p ↦ by rw [heq0 p.1 p.2, mul_zero],
        summable_zero.congr fun p ↦ by rw [heq0 p.1 p.2, mul_zero]⟩
    have hR : OcInXPlus (ocEquil Q1 (0 + 0)) := by
      rw [add_zero]
      exact ⟨fun n hn ↦ (hoc0 n hn).symm.le,
        summable_zero.congr fun n ↦ by rw [hoc0 n.1 n.2, mul_zero]⟩
    exact iff_of_true hL hR
  · set q : ℝ := u / (u + v)
    have hq : q ∈ Icc 0 1 := ⟨div_nonneg hu hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    have hlift : equil (twoCompQ Q1) u v = binomialLift q (ocEquil Q1 (u + v)) := by
      have h := equil_twoCompQ_eq Q1 q (u + v)
      rwa [div_mul_cancel₀ u hpos.ne',
        show (1 - q) * (u + v) = v by dsimp [q]; field_simp [hpos.ne']; ring] at h
    rw [hlift]; exact inXPlus_binomialLift_iff hq

private lemma le_zs_of_ocInXPlus_ocEquil {Q1 : ℕ → ℝ} {zs z : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hroot : Tendsto (fun r : ℕ ↦ (Q1 r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hX : OcInXPlus (ocEquil Q1 z)) : z ≤ zs := by
  by_contra! hgt
  have hz_pos : 0 < z := hzs.trans hgt
  let emb : ℕ → OcOmega := fun n ↦ ⟨n + 1, mem_OcOmega_iff.mpr (Nat.le_add_left 1 n)⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Nat.succ.inj (congrArg Subtype.val h)
  have hzero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ocEquil Q1 z (n + 1)) atTop (nhds 0) :=
    (hX.summable.comp_injective hemb).tendsto_atTop_zero
  have hge1 : ∀ᶠ r : ℕ in atTop, 1 ≤ (r : ℝ) * ocEquil Q1 z r := by
    filter_upwards [(tendsto_order.mp hroot).1 (1 / z) (one_div_lt_one_div_of_lt hzs hgt),
      eventually_ge_atTop 1] with r hr_lo hr1
    have hq_pos := hQ1 r hr1; have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hid : ((Q1 r) ^ (1 / (r : ℝ))) ^ r = Q1 r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hr_pos.ne',
        Real.rpow_one]
    have hQ_ge : (1 / z) ^ r ≤ Q1 r := hid ▸ pow_le_pow_left₀ (by positivity) hr_lo.le r
    have hprod : 1 ≤ ocEquil Q1 z r := by
      rw [ocEquil_apply]
      calc (1 : ℝ) = (z * (1 / z)) ^ r := by field_simp [hz_pos.ne']; exact (one_pow r).symm
        _ = z ^ r * (1 / z) ^ r := mul_pow z (1 / z) r
        _ ≤ z ^ r * Q1 r := mul_le_mul_of_nonneg_left hQ_ge (pow_nonneg hz_pos.le r)
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    nlinarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp hge1
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hzero (1 / 2) (by norm_num)
  set m : ℕ := max R K
  have hm_ge1 := hR (m + 1) (by omega); have hm_lt := hK m (le_max_right R K)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hm_lt; linarith

/-- Any $(u, v) \in \mathrm{regionOfExistence}(\mathrm{twoCompQ}\,Q_1)$ satisfies $u + v \le z_s$
when $Q_r / Q_{r+1} \to z_s > 0$. -/
theorem add_le_zs_of_mem_regionOfExistence_twoCompQ {Q1 : ℕ → ℝ} {zs u v : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hratio : Tendsto (fun r : ℕ ↦ Q1 r / Q1 (r + 1)) atTop (nhds zs))
    (huv : (u, v) ∈ regionOfExistence (twoCompQ Q1)) :
    u + v ≤ zs :=
  le_zs_of_ocInXPlus_ocEquil hQ1 hzs (tendsto_root_of_ratio hQ1 hzs hratio)
    (regionOfExistence_twoCompQ_iff.mp huv).2.2

/-- Symmetric steady-state selection for `twoCompQ Q1`: for $\rho > 0$ and
$z_* = \mathrm{ocLimitFugacity}\,Q_1\,z_s\,\rho$, we have $0 < z_* \le z_s$,
$\bar{c}^{z_*} \in \mathrm{OcInXPlus}$, and $(z_*/2, z_*/2)$ satisfies `IsSteadyStateLimit` for
component masses $(\rho/2, \rho/2)$. -/
theorem isSteadyStateLimit_twoCompQ_half {Q1 : ℕ → ℝ} {zs ρ : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hratio : Tendsto (fun r : ℕ ↦ Q1 r / Q1 (r + 1)) atTop (nhds zs)) (hρ : 0 < ρ) :
    let zStar := ocLimitFugacity Q1 zs ρ
    0 < zStar ∧ zStar ≤ zs ∧ OcInXPlus (ocEquil Q1 zStar) ∧
      IsSteadyStateLimit (twoCompQ Q1) (ρ / 2) (ρ / 2) (zStar / 2) (zStar / 2) := by
  intro zStar
  have hroot := tendsto_root_of_ratio hQ1 hzs hratio
  have hq : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  by_cases hsub : ENNReal.ofReal ρ ≤ ocRhoS Q1 zs
  · have hz_eq : zStar = ocFugacityOfMass Q1 zs ρ := by
      dsimp [zStar]; rw [ocLimitFugacity_def, ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    obtain ⟨hz_Icc, hXz, hmass, _⟩ := ocFugacityOfMass_spec hQ1 hzs hroot hρ.le hsub
    rw [← hz_eq] at hz_Icc hXz hmass
    have hz_pos : 0 < zStar := lt_of_le_of_ne hz_Icc.1 fun h0 ↦ by
      rw [← h0, ocEquil_zero_mass] at hmass; linarith
    obtain ⟨hmI, hmII⟩ := masses_binomialLift hq hXz
    rw [← equil_twoCompQ_half, hmass] at hmI hmII
    have hmem : (zStar / 2, zStar / 2) ∈ regionOfExistence (twoCompQ Q1) :=
      regionOfExistence_twoCompQ_iff.mpr
        ⟨by positivity, by positivity, by simpa [add_halves] using hXz⟩
    refine ⟨hz_pos, hz_Icc.2, hXz, isSteadyStateLimit_def.mpr
      ⟨half_pos hz_pos, half_pos hz_pos, hmem, fun _ _ _ _ _ ↦ ?_⟩⟩
    rw [hmI, hmII]; ring_nf; exact le_rfl
  · have hsup : ocRhoS Q1 zs < ENNReal.ofReal ρ := not_le.mp hsub
    have hz_eq : zStar = zs := by
      dsimp [zStar]; rw [ocLimitFugacity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
    have hfin : ocRhoS Q1 zs ≠ ⊤ := (hsup.trans ENNReal.ofReal_lt_top).ne
    have hXzs : OcInXPlus (ocEquil Q1 zs) := (ocInXPlus_ocEquil_zs_iff hQ1 hzs.le).mpr hfin
    have hmass_lt : ocMass (ocEquil Q1 zs) < ρ :=
      (ENNReal.ofReal_lt_ofReal_iff hρ).mp (by rwa [ofReal_ocMass_ocEquil_zs hQ1 hzs.le hfin])
    obtain ⟨hmI, hmII⟩ := masses_binomialLift hq hXzs
    rw [← equil_twoCompQ_half] at hmI hmII
    have hmem : (zs / 2, zs / 2) ∈ regionOfExistence (twoCompQ Q1) :=
      regionOfExistence_twoCompQ_iff.mpr
        ⟨by positivity, by positivity, by simpa [add_halves] using hXzs⟩
    rw [hz_eq]
    refine ⟨hzs, le_rfl, hXzs, isSteadyStateLimit_def.mpr
      ⟨half_pos hzs, half_pos hzs, hmem, fun u v hu hv huv ↦ ?_⟩⟩
    have huv_le : u + v ≤ zs := add_le_zs_of_mem_regionOfExistence_twoCompQ hQ1 hzs hratio huv
    have huv_prod : u * v ≤ (zs / 2) ^ 2 := by
      nlinarith [sq_nonneg (u - v), mul_nonneg (add_pos hu hv).le (sub_nonneg.mpr huv_le)]
    have hlog_nn : 0 ≤ Real.log ((zs / 2) / u) + Real.log ((zs / 2) / v) := by
      rw [← Real.log_mul (div_pos (half_pos hzs) hu).ne' (div_pos (half_pos hzs) hv).ne',
        show (zs / 2 / u) * (zs / 2 / v) = (zs / 2) ^ 2 / (u * v) by ring]
      exact Real.log_nonneg ((one_le_div (mul_pos hu hv)).mpr huv_prod)
    rw [hmI, hmII, show ρ / 2 - 1 / 2 * ocMass (ocEquil Q1 zs) =
      (ρ - ocMass (ocEquil Q1 zs)) / 2 by ring,
      show ρ / 2 - (1 - 1 / 2) * ocMass (ocEquil Q1 zs) =
      (ρ - ocMass (ocEquil Q1 zs)) / 2 by ring, ← add_mul]
    exact mul_nonneg hlog_nn (by linarith)

/-! ### Relative Entropy Summability, Coordinate Convergence, and Improved 1-Component Theorem -/

/-- Root asymptotic $Q_r^{1/r} \to 1 / z_s > 0$ implies `HasRootBounds (twoCompQ Q1)`. -/
theorem hasRootBounds_twoCompQ_of_root {Q1 : ℕ → ℝ} {zs : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hroot : Tendsto (fun r : ℕ ↦ (Q1 r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs))) :
    HasRootBounds (twoCompQ Q1) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hroot).1 (1 / (2 * zs)) (one_div_lt_one_div_of_lt hzs (by linarith)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp hroot).2 (2 / zs) (div_lt_div_of_pos_right one_lt_two hzs))
  refine hasRootBounds_def.mpr
    ⟨fun p hp ↦ mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))) (hQ1 _ hp),
      ⟨1 / (2 * zs), by positivity, max 1 N₁, fun p hp hN ↦ ?_⟩,
      ⟨4 / zs, by positivity, max 1 N₂, fun p hp hN ↦ ?_⟩⟩
  · set n := p.1 + p.2; have hn1 : 1 ≤ n := mem_Omega_iff.mp hp
    have hq_le : Q1 n ≤ twoCompQ Q1 p := le_mul_of_one_le_left (hQ1 n hn1).le
      (by exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1 p.2))
    exact (hN₁ n ((le_max_right 1 N₁).trans hN)).le.trans
      (Real.rpow_le_rpow (hQ1 n hn1).le hq_le (by positivity))
  · set n := p.1 + p.2; have hn1 : 1 ≤ n := mem_Omega_iff.mp hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hq_hi : twoCompQ Q1 p ≤ (2 : ℝ) ^ n * Q1 n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n p.1) (hQ1 n hn1).le
    have h2pow : ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one]
    calc (twoCompQ Q1 p) ^ (1 / (n : ℝ))
        ≤ ((2 : ℝ) ^ n * Q1 n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (hQ1 n hn1).le) hq_hi (by positivity)
      _ = 2 * (Q1 n) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (hQ1 n hn1).le, h2pow]
      _ ≤ 2 * (2 / zs) := mul_le_mul_of_nonneg_left (hN₂ n ((le_max_right 1 N₂).trans hN)).le
          zero_le_two
      _ = 4 / zs := by ring

/-- Summability of the one-component relative entropy summands against $\bar{c}^{z_*}$ whenever
$Q_r^{1/r} \to 1 / z_s > 0$, $x \in \mathrm{OcInXPlus}$, $z_* > 0$, and
$\bar{c}^{z_*} \in \mathrm{OcInXPlus}$. -/
theorem summable_ocRelEntropy_ocEquil {Q1 x : ℕ → ℝ} {zs zStar : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hroot : Tendsto (fun r : ℕ ↦ (Q1 r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hx : OcInXPlus x) (hz : 0 < zStar) (hXz : OcInXPlus (ocEquil Q1 zStar)) :
    Summable (fun n : OcOmega ↦ ocEquil Q1 zStar n.1 * psi (x n.1 / ocEquil Q1 zStar n.1)) := by
  have hRoot2 := hasRootBounds_twoCompQ_of_root hQ1 hzs hroot
  have hc : InXPlus (binomialLift (1 / 2) x) :=
    (inXPlus_binomialLift_iff ⟨by norm_num, by norm_num⟩).mpr hx
  have hzw : (zStar / 2, zStar / 2) ∈ regionOfExistence (twoCompQ Q1) :=
    regionOfExistence_twoCompQ_iff.mpr
      ⟨by positivity, by positivity, by simpa [add_halves] using hXz⟩
  let F : ℕ × ℕ → ℝ := fun p ↦ equil (twoCompQ Q1) (zStar / 2) (zStar / 2) p *
    psi (binomialLift (1 / 2) x p / equil (twoCompQ Q1) (zStar / 2) (zStar / 2) p)
  have hsumF : Summable (fun p : Omega ↦ F p.1) :=
    summable_relEntropy_equil hRoot2 hc (half_pos hz) (half_pos hz) hzw
  have hF_nn : ∀ p ∈ Omega, 0 ≤ F p := fun p hp ↦
    mul_nonneg ((mem_regionOfExistence_iff.mp hzw).2.2.nonneg hp) (psi_nonneg _)
  have hslice_eq : ∀ n : OcOmega,
      ∑ p ∈ omegaEq n.1, F p = ocEquil Q1 zStar n.1 * psi (x n.1 / ocEquil Q1 zStar n.1) := by
    intro n
    have hpt : ∀ p ∈ omegaEq n.1,
        F p = binomialLift (1 / 2) (ocEquil Q1 zStar) p * psi (x n.1 / ocEquil Q1 zStar n.1) := by
      intro p hp
      have hp_eq := mem_omegaEq_iff.mp hp
      have hne : (1 / 2 : ℝ) ^ p.1 * (1 - (1 / 2 : ℝ)) ^ p.2 *
          (Nat.choose (p.1 + p.2) p.1 : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
          (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right p.1 p.2)).ne')
      dsimp only [F]; rw [equil_twoCompQ_half]; congr 2
      simp only [binomialLift_apply, hp_eq]; rw [← hp_eq]; exact mul_div_mul_left _ _ hne
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← binomialProj_apply,
      binomialProj_binomialLift]
  refine summable_of_sum_le
    (fun n ↦ mul_nonneg (mul_nonneg (pow_nonneg hz.le _) (hQ1 n.1 n.2).le) (psi_nonneg _))
    (c := ∑' p : Omega, F p.1) fun S ↦ ?_
  classical
  let subS : OcOmega → Finset Omega := fun n ↦ (omegaEq n.1).subtype (· ∈ Omega)
  have hdisj : (S : Set OcOmega).PairwiseDisjoint subS := fun n₁ _ n₂ _ hne ↦
    Finset.disjoint_left.mpr fun q hq1 hq2 ↦ hne <| Subtype.ext <| by
      have h1 := mem_omegaEq_iff.mp (Finset.mem_subtype.mp hq1)
      have h2 := mem_omegaEq_iff.mp (Finset.mem_subtype.mp hq2); omega
  have hsum_sub : ∀ n : OcOmega, ∑ q ∈ subS n, F q.1 = ∑ p ∈ omegaEq n.1, F p := fun n ↦
    Finset.sum_subtype_of_mem F fun p hp ↦ mem_Omega_iff.mpr (mem_omegaEq_iff.mp hp ▸ n.2)
  calc ∑ n ∈ S, ocEquil Q1 zStar n.1 * psi (x n.1 / ocEquil Q1 zStar n.1)
      = ∑ n ∈ S, ∑ q ∈ subS n, F q.1 :=
        Finset.sum_congr rfl fun n _ ↦ (hslice_eq n).symm.trans (hsum_sub n).symm
    _ = ∑ q ∈ S.biUnion subS, F q.1 := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' q : Omega, F q.1 := hsumF.sum_le_tsum (S.biUnion subS) fun q _ ↦ hF_nn q.1 q.2

private lemma hasDerivAt_psi_pos {t : ℝ} (ht : 0 < t) : HasDerivAt psi (Real.log t) t :=
  (((Real.hasDerivAt_mul_log ht.ne').add_const 1).sub (hasDerivAt_id t) |>.congr_deriv
    (by simp)).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact psi_of_pos hx

private lemma continuousOn_psi_Ioi : ContinuousOn psi (Ioi 0) :=
  (((Real.continuous_mul_log.add continuous_const).sub continuous_id).continuousOn).congr
    fun _ hx ↦ psi_of_pos hx

private lemma tendsto_one_of_tendsto_psi_zero {α : Type*} {l : Filter α} {u : α → ℝ}
    (h : Tendsto (fun a ↦ psi (u a)) l (nhds 0)) : Tendsto u l (nhds 1) := by
  have hAnti : AntitoneOn psi (Ioc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (continuousOn_psi_Ioi.mono Ioc_subset_Ioi_self)
      (fun t ht ↦ (hasDerivAt_psi_pos (by rw [interior_Ioc] at ht; exact ht.1)).differentiableAt
        |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht; rw [(hasDerivAt_psi_pos ht.1).deriv]
        exact Real.log_nonpos ht.1.le ht.2.le)
  have hMono : MonotoneOn psi (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (continuousOn_psi_Ioi.mono fun _ ht ↦ lt_of_lt_of_le zero_lt_one ht)
      (fun t ht ↦ (hasDerivAt_psi_pos
        (zero_lt_one.trans (by simpa [interior_Ici] using ht))).differentiableAt
        |>.differentiableWithinAt)
      (fun t ht ↦ by
        have ht1 : 1 < t := by simpa [interior_Ici] using ht
        rw [(hasDerivAt_psi_pos (zero_lt_one.trans ht1)).deriv]; exact Real.log_nonneg ht1.le)
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  set r : ℝ := min (1 / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hε)
  have hr_le : r ≤ 1 / 2 := min_le_left _ _
  have hpsi_lo : 0 < psi (1 - r) :=
    lt_of_le_of_ne (psi_nonneg _) (Ne.symm (psi_eq_zero_iff.not.mpr (by linarith)))
  have hpsi_hi : 0 < psi (1 + r) :=
    lt_of_le_of_ne (psi_nonneg _) (Ne.symm (psi_eq_zero_iff.not.mpr (by linarith)))
  set η : ℝ := min 1 (min (psi (1 - r)) (psi (1 + r)))
  filter_upwards [h η (lt_min zero_lt_one (lt_min hpsi_lo hpsi_hi))] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (psi_nonneg _)] at ha
  have hua_pos : 0 < u a := by
    by_contra hle; push Not at hle
    have : psi (u a) = 1 := by simp [psi_def, hle]
    linarith [min_le_left 1 (min (psi (1 - r)) (psi (1 + r)))]
  have hgt_lo : 1 - r < u a := by
    by_contra hle; push Not at hle
    have hge := hAnti ⟨hua_pos, by linarith⟩ ⟨by linarith, by linarith⟩ hle
    linarith [(min_le_right 1 _).trans (min_le_left (psi (1 - r)) (psi (1 + r)))]
  have hlt_hi : u a < 1 + r := by
    by_contra hge; push Not at hge
    have hge' := hMono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hge
    linarith [(min_le_right 1 _).trans (min_le_right (psi (1 - r)) (psi (1 + r)))]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_right (1 / 2) (ε / 2)], by linarith [min_le_right (1 / 2) (ε / 2)]⟩

/-- Coordinate convergence $x_r(t) \to \bar{c}^{z_*}_r$ for every $r \ge 1$ from
`ocRelEntropy (x t) (ocEquil Q1 zStar) → 0` when $x(t) \in \mathrm{OcInXPlus}$ for $t \ge 0$. -/
theorem tendsto_coord_of_ocRelEntropy_zero {Q1 : ℕ → ℝ} {x : ℝ → ℕ → ℝ} {zs zStar : ℝ}
    (hQ1 : ∀ r ≥ 1, 0 < Q1 r) (hzs : 0 < zs)
    (hroot : Tendsto (fun r : ℕ ↦ (Q1 r) ^ (1 / (r : ℝ))) atTop (nhds (1 / zs)))
    (hz : 0 < zStar) (hXz : OcInXPlus (ocEquil Q1 zStar))
    (hx : ∀ t ≥ 0, OcInXPlus (x t))
    (hH : Tendsto (fun t ↦ ocRelEntropy (x t) (ocEquil Q1 zStar)) atTop (nhds 0)) :
    ∀ r ≥ 1, Tendsto (fun t ↦ x t r) atTop (nhds (ocEquil Q1 zStar r)) := by
  intro r hr
  set d := ocEquil Q1 zStar r
  have hd_pos : 0 < d := mul_pos (pow_pos hz r) (hQ1 r hr)
  have hterm : Tendsto (fun t ↦ d * psi (x t r / d)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH
      (Eventually.of_forall fun _ ↦ mul_nonneg hd_pos.le (psi_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [ocRelEntropy_def]
    exact (summable_ocRelEntropy_ocEquil hQ1 hzs hroot (hx t ht) hz hXz).le_tsum
      ⟨r, mem_OcOmega_iff.mpr hr⟩ fun m _ ↦
        mul_nonneg (mul_nonneg (pow_nonneg hz.le _) (hQ1 m.1 m.2).le) (psi_nonneg _)
  have hpsi : Tendsto (fun t ↦ psi (x t r / d)) atTop (nhds 0) := by
    have hd0 := hterm.div_const d
    rw [zero_div] at hd0
    exact hd0.congr fun t ↦ mul_div_cancel_left₀ _ hd_pos.ne'
  have hm := (tendsto_one_of_tendsto_psi_zero hpsi).mul_const d
  rw [one_mul] at hm
  exact hm.congr fun t ↦ div_mul_cancel₀ _ hd_pos.ne'

private lemma ocIsGlobalMildSolution_zero {A B x0 : ℕ → ℝ}
    (hx0 : OcInXPlus x0) (hm0 : ocMass x0 = 0) :
    OcIsGlobalMildSolution A B x0 (fun _ _ ↦ 0) := by
  have hx0_zero : ∀ n ≥ 1, x0 n = 0 := fun n hn ↦ by
    have hle := hx0.summable.le_tsum ⟨n, mem_OcOmega_iff.mpr hn⟩
      fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx0.nonneg m.2)
    change (n : ℝ) * x0 n ≤ ocMass x0 at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith [hx0.nonneg hn]
  refine ocIsMildSolution_def.mpr ⟨ENNReal.zero_lt_top,
    fun _ _ ↦ ⟨fun _ _ ↦ le_rfl, by simp⟩,
    ⟨0, by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [ocMass_def]⟩,
    fun n hn ↦ (hx0_zero n hn).symm, fun _ _ ↦ continuousOn_const,
    fun _ _ ↦ ⟨Filter.Eventually.of_forall fun _ ↦ by simp, by simp⟩,
    fun _ _ ↦ ⟨by simp [hx0_zero 1 le_rfl, ocFlux_apply],
      fun n hn ↦ by simp [hx0_zero n (by omega), ocFlux_apply]⟩⟩

/-- **Improved one-component long-time convergence theorem** (`MainTheorem.tex` lines 75–83):
under $A_r > 0$, $A_r = \mathcal{O}(r)$, detailed balance `OcSatisfiesDetailedBalance A B Q1`,
$z_s > 0$, and the decoupled ratio and dyadic-block condition `HasImprovedOcCond A Q1 zs`, every
initial state $x^0 \in X^+$ admits a global mild solution $x$ converging coordinatewise to
$z_*^r Q_r$ where $z_* = \mathrm{ocLimitFugacity}(Q_1, z_s, \mathrm{ocMass}\,x^0)$, with strict
positivity on $(0, \infty)$ and $H[x(t) \mid \bar{c}^{z_*}] \to 0$ whenever
$\mathrm{ocMass}\,x^0 > 0$. -/
theorem longtime_ocBD_new {A B Q1 x0 : ℕ → ℝ} {zs : ℝ}
    (hA_pos : ∀ r ≥ 1, 0 < A r) (hA_sub : ∃ C : ℝ, ∀ r ≥ 1, A r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance A B Q1) (hzs : 0 < zs)
    (hImp : HasImprovedOcCond A Q1 zs) (hx0 : OcInXPlus x0) :
    ∃ x : ℝ → ℕ → ℝ,
      OcIsGlobalMildSolution A B x0 x ∧
      (∀ r ≥ 1,
        Tendsto (fun t ↦ x t r) atTop (nhds ((ocLimitFugacity Q1 zs (ocMass x0)) ^ r * Q1 r))) ∧
      (0 < ocMass x0 →
        (∀ t > 0, ∀ r ≥ 1, 0 < x t r) ∧
        Tendsto (fun t ↦ ocRelEntropy (x t) (ocEquil Q1 (ocLimitFugacity Q1 zs (ocMass x0))))
          atTop (nhds 0)) := by
  obtain ⟨hQ1_pos, _, hB_eq⟩ := ocSatisfiesDetailedBalance_def.mp hDB
  have hroot := tendsto_root_of_ratio hQ1_pos hzs hImp.1
  rcases (ocMass_nonneg hx0).eq_or_lt with hm0 | hρ
  · refine ⟨fun _ _ ↦ 0, ocIsGlobalMildSolution_zero hx0 hm0.symm, fun r hr ↦ ?_,
      fun hpos ↦ absurd hpos (by linarith)⟩
    have hz0 : ocLimitFugacity Q1 zs 0 = 0 := by
      rw [ocLimitFugacity_def, ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]
      have h0_in : OcInXPlus (ocEquil Q1 0) :=
        ocInXPlus_ocEquil_of_lt hQ1_pos hzs hroot le_rfl hzs
      exact ((ocFugacityOfMass_spec hQ1_pos hzs hroot le_rfl (by simp)).2.2.2 0
        ⟨le_rfl, hzs.le⟩ h0_in (ocEquil_zero_mass Q1)).symm
    rw [← hm0, hz0, zero_pow (by omega : r ≠ 0), zero_mul]; exact tendsto_const_nhds
  · have hRates : ∀ n ≥ 1, 0 ≤ A n ∧ 0 ≤ B (n + 1) := fun n hn ↦
      ⟨(hA_pos n hn).le, (hB_eq n hn).symm ▸
        div_nonneg (mul_nonneg (hA_pos n hn).le (hQ1_pos n hn).le) (hQ1_pos _ (by omega)).le⟩
    have hDB2 := satisfiesDetailedBalance_twoComp hDB
    obtain ⟨κ, _, hRatio⟩ := hasKineticRatioBound_twoCompA hA_pos hA_sub hImp
    have hGibbs := hasGibbsFreeEnergyDecomp_twoCompQ hQ1_pos hzs hImp.1
    obtain ⟨hRoot2, ⟨lam, mu, hComb⟩, ⟨L, hL, hConc⟩, hm, hq_lim, _⟩ := mainAssumptions hGibbs
    have hq_Icc : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
    have hq_Ioo : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    set c0 := binomialLift (1 / 2) x0
    have hc0 : InXPlus c0 := (inXPlus_binomialLift_iff hq_Icc).mpr hx0
    obtain ⟨hmI, hmII⟩ := masses_binomialLift hq_Icc hx0
    have hmI_eq : typeIMass c0 = ocMass x0 / 2 := by rw [hmI]; ring
    have hmII_eq : typeIIMass c0 = ocMass x0 / 2 := by rw [hmII]; ring
    set zStar := ocLimitFugacity Q1 zs (ocMass x0)
    obtain ⟨hz_pos, _, hXz, hLim⟩ := isSteadyStateLimit_twoCompQ_half hQ1_pos hzs hImp.1 hρ
    have hLim' : IsSteadyStateLimit (twoCompQ Q1) (typeIMass c0) (typeIIMass c0)
        (zStar / 2) (zStar / 2) := by rwa [hmI_eq, hmII_eq]
    obtain ⟨c, hSol2, hPos2, hH2, _, _⟩ := longtimeMain_of_ratio hRatio hDB2 hRoot2 hComb hm
      hq_lim hL hConc hc0 (hmI_eq ▸ half_pos hρ) (hmII_eq ▸ half_pos hρ) hLim'
    let x : ℝ → ℕ → ℝ := fun t ↦ binomialProj (c t)
    have hSol1 : OcIsGlobalMildSolution A B x0 x := by
      have hp := ocIsGlobalMildSolution_binomialProj hRates hSol2
      rwa [show binomialProj c0 = x0 from funext (binomialProj_binomialLift (1 / 2) x0)] at hp
    have hx_inX : ∀ t ≥ 0, OcInXPlus (x t) := fun t ht ↦ hSol1.2.1 t (by simp [ht])
    have hH1 : Tendsto (fun t ↦ ocRelEntropy (x t) (ocEquil Q1 zStar)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH2
        (Eventually.of_forall fun _ ↦ tsum_nonneg fun n ↦
          mul_nonneg (mul_nonneg (pow_nonneg hz_pos.le _) (hQ1_pos n.1 n.2).le) (psi_nonneg _)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hle := ocRelEntropy_binomialProj_le_symm (hSol2.2.1 t (by simp [ht])) hq_Ioo hz_pos
        hQ1_pos
      rwa [show (1 / 2 : ℝ) * zStar = zStar / 2 by ring,
        show (1 - (1 / 2 : ℝ)) * zStar = zStar / 2 by ring] at hle
    have hPt1 : ∀ r ≥ 1, Tendsto (fun t ↦ x t r) atTop (nhds (zStar ^ r * Q1 r)) :=
      tendsto_coord_of_ocRelEntropy_zero hQ1_pos hzs hroot hz_pos hXz hx_inX hH1
    have hPos1 : ∀ t > 0, ∀ r ≥ 1, 0 < x t r := fun t ht r hr ↦ by
      have hr0_mem : (r, 0) ∈ omegaEq r := mem_omegaEq_iff.mpr (Nat.add_zero r)
      have hr0_pos : 0 < c t (r, 0) := hPos2 t ht (r, 0) (mem_Omega_iff.mpr (by omega))
      have hc_nn : ∀ p ∈ omegaEq r, 0 ≤ c t p := fun p hp ↦
        (hSol2.2.1 t (by simp [ht.le])).nonneg (mem_Omega_iff.mpr (mem_omegaEq_iff.mp hp ▸ hr))
      exact hr0_pos.trans_le (Finset.single_le_sum hc_nn hr0_mem)
    exact ⟨x, hSol1, hPt1, fun _ ↦ ⟨hPos1, hH1⟩⟩

/-- Uniqueness transfer for `longtime_ocBD_new` (matching `theorems/longtimeSlemrod.tex`): if $x$
is the unique global mild solution with initial datum $x^0$, then $x$ itself satisfies
Equation `(1.4)` and relative-entropy decay. -/
theorem longtime_ocBD_new_of_unique {A B Q1 x0 : ℕ → ℝ} {x : ℝ → ℕ → ℝ} {zs : ℝ}
    (hA_pos : ∀ r ≥ 1, 0 < A r) (hA_sub : ∃ C : ℝ, ∀ r ≥ 1, A r ≤ C * (r : ℝ))
    (hDB : OcSatisfiesDetailedBalance A B Q1) (hzs : 0 < zs)
    (hImp : HasImprovedOcCond A Q1 zs) (hSol : OcIsGlobalMildSolution A B x0 x)
    (hUniq : ∀ x', OcIsGlobalMildSolution A B x0 x' → ∀ t ≥ 0, ∀ r ≥ 1, x' t r = x t r) :
    (∀ r ≥ 1,
      Tendsto (fun t ↦ x t r) atTop (nhds ((ocLimitFugacity Q1 zs (ocMass x0)) ^ r * Q1 r))) ∧
    (0 < ocMass x0 →
      (∀ t > 0, ∀ r ≥ 1, 0 < x t r) ∧
      Tendsto (fun t ↦ ocRelEntropy (x t) (ocEquil Q1 (ocLimitFugacity Q1 zs (ocMass x0))))
        atTop (nhds 0)) := by
  obtain ⟨x', hSol', hPt', hPosH'⟩ :=
    longtime_ocBD_new hA_pos hA_sub hDB hzs hImp hSol.ocInXPlus_init
  have heq := hUniq x' hSol'
  refine ⟨fun r hr ↦ (hPt' r hr).congr' ?_, fun hρ ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact heq t ht r hr
  · obtain ⟨hPos', hH'⟩ := hPosH' hρ
    refine ⟨fun t ht r hr ↦ heq t ht.le r hr ▸ hPos' t ht r hr, hH'.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [ocRelEntropy_def]; exact tsum_congr fun n ↦ by rw [heq t ht n.1 n.2]

/-! ### Parity-Oscillating Coagulation Counterexample and Concrete Non-Vacuity -/

/-- Pure-monomer one-component initial cluster profile concentrating mass $\rho$ at $r = 1$. -/
@[expose]
def ocMonomerInit (ρ : ℝ) (r : ℕ) : ℝ := if r = 1 then ρ else 0

lemma ocMonomerInit_def (ρ : ℝ) (r : ℕ) : ocMonomerInit ρ r = if r = 1 then ρ else 0 := rfl

@[simp, grind =]
lemma ocMonomerInit_one (ρ : ℝ) : ocMonomerInit ρ 1 = ρ := by simp [ocMonomerInit]

lemma ocMonomerInit_of_ne_one (ρ : ℝ) {r : ℕ} (hr : r ≠ 1) : ocMonomerInit ρ r = 0 := by
  simp [ocMonomerInit, hr]

/-- For $\rho \ge 0$, `ocMonomerInit ρ` lies in `OcInXPlus` and has total mass $\rho$. -/
theorem ocInXPlus_ocMonomerInit {ρ : ℝ} (hρ : 0 ≤ ρ) :
    OcInXPlus (ocMonomerInit ρ) ∧ ocMass (ocMonomerInit ρ) = ρ := by
  have hzero : ∀ n : OcOmega, n ≠ ⟨1, mem_OcOmega_iff.mpr le_rfl⟩ →
      (n.1 : ℝ) * ocMonomerInit ρ n.1 = 0 := fun n hn ↦ by
    have hne : n.1 ≠ 1 := fun h ↦ hn (Subtype.ext h)
    simp [ocMonomerInit, hne]
  refine ⟨⟨fun _ _ ↦ by dsimp [ocMonomerInit]; split_ifs; exacts [hρ, le_rfl],
    summable_of_ne_finset_zero (s := {⟨1, mem_OcOmega_iff.mpr le_rfl⟩})
      fun n hn ↦ hzero n (by simpa using hn)⟩, ?_⟩
  rw [ocMass_def, tsum_eq_single ⟨1, mem_OcOmega_iff.mpr le_rfl⟩ hzero]; simp [ocMonomerInit]

/-- Instantiation of `longtime_ocBD_new` on the parity-oscillating coagulation rates `oscA α`
($\alpha \in [0, 1]$) and Kelvin partition function `normKelvinQ zs` ($z_s > 0$) for arbitrary
initial data $x^0 \in \mathrm{OcInXPlus}$, simultaneous with failure of Slemrod's monotonicity
condition `HasSlemrodMonoBound`. -/
theorem osc_longtime_ocBD_new {α zs : ℝ} {x0 : ℕ → ℝ}
    (hα : α ∈ Icc 0 1) (hzs : 0 < zs) (hx0 : OcInXPlus x0) :
    ¬ HasSlemrodMonoBound (oscA α) (oscB α zs) zs ∧
    ∃ x : ℝ → ℕ → ℝ,
      OcIsGlobalMildSolution (oscA α) (oscB α zs) x0 x ∧
      (∀ r ≥ 1,
        Tendsto (fun t ↦ x t r) atTop
          (nhds ((ocLimitFugacity (normKelvinQ zs) zs (ocMass x0)) ^ r * normKelvinQ zs r))) ∧
      (0 < ocMass x0 →
        (∀ t > 0, ∀ r ≥ 1, 0 < x t r) ∧
        Tendsto (fun t ↦ ocRelEntropy (x t)
          (ocEquil (normKelvinQ zs) (ocLimitFugacity (normKelvinQ zs) zs (ocMass x0))))
          atTop (nhds 0)) := by
  obtain ⟨hpos, C, _, hsub⟩ := osc_rates_pos_and_sublinear hα hzs
  exact ⟨osc_not_hasSlemrodMonoBound hα.1 hzs,
    longtime_ocBD_new (fun r hr ↦ (hpos r hr).1) ⟨C, fun r hr ↦ (hsub r hr).1⟩
      (ocSatisfiesDetailedBalance_osc α hzs) hzs (osc_hasImprovedOcCond hα hzs) hx0⟩

/-- Concrete unconditional non-vacuity witness on `(oscA α, oscB α zs, normKelvinQ zs)` with pure
monomer initial state `ocMonomerInit ρ` ($\alpha \in [0, 1]$, $z_s > 0$, $\rho > 0$): Slemrod's
monotonicity bound fails while a strictly positive global mild solution exists and converges both
coordinatewise and in relative entropy to equilibrium. -/
theorem osc_exists_longtime_solution {α zs ρ : ℝ}
    (hα : α ∈ Icc 0 1) (hzs : 0 < zs) (hρ : 0 < ρ) :
    ¬ HasSlemrodMonoBound (oscA α) (oscB α zs) zs ∧
    OcInXPlusMass ρ (ocMonomerInit ρ) ∧
    ∃ x : ℝ → ℕ → ℝ,
      OcIsGlobalMildSolution (oscA α) (oscB α zs) (ocMonomerInit ρ) x ∧
      (∀ t > 0, ∀ r ≥ 1, 0 < x t r) ∧
      (∀ r ≥ 1,
        Tendsto (fun t ↦ x t r) atTop
          (nhds ((ocLimitFugacity (normKelvinQ zs) zs ρ) ^ r * normKelvinQ zs r))) ∧
      Tendsto (fun t ↦ ocRelEntropy (x t)
        (ocEquil (normKelvinQ zs) (ocLimitFugacity (normKelvinQ zs) zs ρ))) atTop (nhds 0) := by
  obtain ⟨hx0, hm⟩ := ocInXPlus_ocMonomerInit hρ.le
  obtain ⟨hnotS, x, hSol, hPt, hPosH⟩ := osc_longtime_ocBD_new hα hzs hx0
  rw [hm] at hPt hPosH; obtain ⟨hPos, hH⟩ := hPosH hρ
  exact ⟨hnotS, ⟨hx0, hm⟩, x, hSol, hPos, hPt, hH⟩

end Papers.arxiv_2609_29891
