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

public import Papers.arxiv_2609_29891.EntropyDissipation
public import Papers.arxiv_2609_29891.CauchyProblem
public import Papers.arxiv_2609_29891.DissipationCombined
public import Papers.arxiv_2609_29891.Timescale
public import Papers.arxiv_2609_29891.CriticalLine
public import Papers.arxiv_2609_29891.GibbsFreeEnergy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Long-Time Behaviour and Main Theorems for the Two-Component Becker--Döring System

This module completes the formalization of the main long-time convergence results of Jens Scholten,
*Long Time Behaviour of the Two-Component Becker--Döring System* (`arXiv:2609.29891v2`), all under
standard Lean axioms:

1. **Generalized kinetic ratio bound (`HasKineticRatioBound`,
   `HasIsotropicKinetics.hasKineticRatioBound`, `dissipation_ge_dnlin_of_kineticRatio`)**:
   formalizes the generalized kinetic separation condition between head coagulation rates up to
   $3N$ and tail coagulation rates above $N$, verifies that isotropic kinetics
   $c_\alpha (r+s)^\alpha \le a_{r,s}, \dot{a}_{r,s} \le C_\alpha (r+s)^\alpha$ ($\alpha \in [0,1]$)
   satisfies this bound with $\kappa = c_\alpha / (12 C_\alpha)$, and derives the lower comparison
   $\kappa\,\mathrm{tailCoagSup}(a,\dot{a},N)\,D^{3N,1}(c) \le D(c)$.
2. **Long-time convergence under direct $Q$ assumptions (`longtimeMain_of_ratio`, `longtimeMain`)**:
   combines the relative-entropy dissipation inequality (`EntropyDissipation.lean`), the uniform
   truncated dissipation estimate (`DissipationCombined.lean`), and the timescale tail-transfer
   bound (`Timescale.lean`) to prove $H[c(t) \mid \bar{c}^{z,w}] \to 0$ as $t \to \infty$, together
   with weak* convergence on $\Omega$ and weighted $\ell^1$ convergence on subcritical regions.
3. **Thermodynamic main theorems (`dissipationEstimateIntro_of_steadyStateLimit`,
   `dissipationEstimateIntro`, `mainTheorem_of_steadyStateLimit`, `mainTheorem`)**:
   reduces the Gibbs free-energy assumptions `HasGibbsFreeEnergyDecomp Q Φ f g` to the direct $Q$
   assumptions via `mainAssumptions` (`GibbsFreeEnergy.lean`) and combines `longtimeMain` with
   the lost-mass binding-energy dichotomy and critical-ray concentration (`CriticalLine.lean`).
4. **Concrete droplet and multiplicative specializations (`standardCoeff_mainTheorem`,
   `multiplicativeCoeff_longtimeMain`, `kelvinStandard_exists_longtime_solution`,
   `multiplicative_exists_longtime_solution`)**: instantiates the main theorems on the standard
   two-component capillarity/Kelvin model ($\beta \in (0, 1]$) and on equal-volume multiplicative
   partition coefficients ($\beta = 0$) with explicit power-law coagulation kernels,
   detailed-balance fragmentation rates, and monomer initial data.

## Main declarations

* `HasKineticRatioBound`, `hasKineticRatioBound_def`,
  `HasIsotropicKinetics.hasKineticRatioBound`, `dissipation_ge_dnlin_of_kineticRatio`:
  generalized kinetic ratio bound and comparison between $D^{3N,1}(c)$ and $D(c)$.
* `longtimeMain_of_ratio`, `longtimeMain`: long-time relative-entropy, weak*, and subcritical
  weighted $\ell^1$ convergence under direct assumptions on $Q$.
* `dissipationEstimateIntro_of_steadyStateLimit`, `dissipationEstimateIntro`: uniform dissipation
  lower bound $D(c) \ge N^{\alpha - 1} / K$ under Gibbs free-energy assumptions.
* `mainTheorem_of_steadyStateLimit`, `mainTheorem`: full thermodynamic long-time convergence,
  lost-mass binding-energy characterization, and concentration on the critical composition ray.
* `standardCoeff_mainTheorem`, `multiplicativeCoeff_longtimeMain`,
  `kelvinStandard_exists_longtime_solution`, `multiplicative_exists_longtime_solution`:
  concrete specializations and joint non-vacuity witnesses.

## Source correspondence

* Generalized kinetic ratio condition: `MainTheorem.tex` lines 20--21 (`arXiv:2609.29891v2`).
* Theorem 3.1 (`dissipationEstimate`, imported from `DissipationCombined.lean`):
  `theorems/dissipationEstimate.tex`, `MainTheorem.tex` lines 11--14.
* Theorem 3.2 (`longtimeMain`, `longtimeMain_of_ratio`): `theorems/longtimeMain.tex`,
  `proofs/longtimeMain.tex`, `MainTheorem.tex` lines 16--21.
* Theorem 1.9 (`mainTheorem`) and Theorem 1.10 (`dissipationEstimateIntro`):
  `Introduction.tex` lines 218--238.
* Standard droplet and multiplicative coefficient specializations: `MainTheorem.tex` lines 22--24
  and 52--56, `examples/standardCoeffApplicable.tex`, `examples/multiplicativeCoeff.tex`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open Filter Topology

namespace Papers.arxiv_2609_29891

/-! ### Generalized Kinetic Ratio Bound and Dissipation Comparison -/

/-- Generalized kinetic ratio condition separating head coagulation rates below $3N$ from tail
coagulation rates with $r + s + 1 \ge N$, together with sublinear growth and strict positivity on
$\Omega$. -/
@[expose]
def HasKineticRatioBound (a aDot : ℕ × ℕ → ℝ) (κ : ℝ) : Prop :=
  HasSublinearCoag a aDot ∧ (∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p) ∧ 0 < κ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ p ∈ Omega, p.1 + p.2 < 3 * N → ∀ q ∈ Omega, N ≤ q.1 + q.2 + 1 →
      κ * max (a q / ((q.1 + q.2 : ℕ) : ℝ)) (aDot q / ((q.1 + q.2 : ℕ) : ℝ)) ≤
        min (a p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 + 1 : ℕ) : ℝ))

lemma hasKineticRatioBound_def {a aDot : ℕ × ℕ → ℝ} {κ : ℝ} :
    HasKineticRatioBound a aDot κ ↔
      HasSublinearCoag a aDot ∧ (∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p) ∧ 0 < κ ∧
        ∀ N : ℕ, 1 ≤ N → ∀ p ∈ Omega, p.1 + p.2 < 3 * N → ∀ q ∈ Omega, N ≤ q.1 + q.2 + 1 →
          κ * max (a q / ((q.1 + q.2 : ℕ) : ℝ)) (aDot q / ((q.1 + q.2 : ℕ) : ℝ)) ≤
            min (a p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) :=
  Iff.rfl

/-- Isotropic power-law coagulation bounds $c_\alpha (r+s)^\alpha \le a_{r,s}, \dot{a}_{r,s} \le
C_\alpha (r+s)^\alpha$ with $\alpha \in [0, 1]$ imply `HasKineticRatioBound` with ratio constant
$\kappa = c_\alpha / (12 C_\alpha)$. -/
theorem HasIsotropicKinetics.hasKineticRatioBound {a aDot : ℕ × ℕ → ℝ} {α cα Cα : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα) :
    HasKineticRatioBound a aDot (cα / (12 * Cα)) := by
  obtain ⟨hα0, hα1, hcα, hCα, hb⟩ := hasIsotropicKinetics_def.mp hKin
  rw [hasKineticRatioBound_def]
  refine ⟨hKin.hasSublinearCoag, fun p hp ↦ ?_, by positivity,
    fun N hN p hp hp3N q hq hqN ↦ ?_⟩
  · obtain ⟨ha_lo, _, haDot_lo, _⟩ := hb p hp
    have hn_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (mem_Omega_iff.mp hp)
    have hlo_pos : 0 < cα * ((p.1 + p.2 : ℕ) : ℝ) ^ α :=
      mul_pos hcα (Real.rpow_pos_of_pos hn_pos α)
    exact ⟨hlo_pos.trans_le ha_lo, hlo_pos.trans_le haDot_lo⟩
  · obtain ⟨ha_p, _, haDot_p, _⟩ := hb p hp
    obtain ⟨_, ha_q, _, haDot_q⟩ := hb q hq
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmp_ge1 : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp
    have hmq_ge1 : 1 ≤ q.1 + q.2 := mem_Omega_iff.mp hq
    set mp : ℝ := ((p.1 + p.2 : ℕ) : ℝ)
    set mq : ℝ := ((q.1 + q.2 : ℕ) : ℝ)
    have hmp_pos : 0 < mp := Nat.cast_pos.mpr (by omega)
    have hmq_pos : 0 < mq := Nat.cast_pos.mpr (by omega)
    have hmp1_pos : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
    have hmp1_le : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 2 * mp := by
      dsimp only [mp]; exact_mod_cast (by omega : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2))
    have h3_rpow : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (α - 1) := by
      rw [show (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmp_rpow : (1 / 3 : ℝ) * (N : ℝ) ^ (α - 1) ≤ mp ^ (α - 1) := by
      have hle3N : mp ≤ 3 * (N : ℝ) := by
        dsimp only [mp]; exact_mod_cast (by omega : p.1 + p.2 ≤ 3 * N)
      calc (1 / 3 : ℝ) * (N : ℝ) ^ (α - 1)
          ≤ (3 : ℝ) ^ (α - 1) * (N : ℝ) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right h3_rpow (Real.rpow_nonneg hN_pos.le _)
        _ = (3 * (N : ℝ)) ^ (α - 1) :=
            (Real.mul_rpow (by norm_num) hN_pos.le).symm
        _ ≤ mp ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hmp_pos hle3N (by linarith)
    have hp_step : ∀ x : ℝ, cα * mp ^ α ≤ x →
        (cα / 6) * (N : ℝ) ^ (α - 1) ≤ x / ((p.1 + p.2 + 1 : ℕ) : ℝ) := fun x hx ↦ by
      have hx_nn : 0 ≤ cα * mp ^ α := mul_nonneg hcα.le (Real.rpow_nonneg hmp_pos.le _)
      calc (cα / 6) * (N : ℝ) ^ (α - 1)
          = (cα / 2) * ((1 / 3 : ℝ) * (N : ℝ) ^ (α - 1)) := by ring
        _ ≤ (cα / 2) * mp ^ (α - 1) := mul_le_mul_of_nonneg_left hmp_rpow (by positivity)
        _ = (cα * mp ^ α) / (2 * mp) := by
            rw [Real.rpow_sub_one hmp_pos.ne']; field_simp [hmp_pos.ne']
        _ ≤ (cα * mp ^ α) / ((p.1 + p.2 + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hx_nn hmp1_pos hmp1_le
        _ ≤ x / ((p.1 + p.2 + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hx hmp1_pos.le
    have h2_rpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (α - 1) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmq_rpow : mq ^ (α - 1) ≤ 2 * (N : ℝ) ^ (α - 1) := by
      have hN_le_2mq : (N : ℝ) ≤ 2 * mq := by
        dsimp only [mq]; exact_mod_cast (by omega : N ≤ 2 * (q.1 + q.2))
      have h1 : (1 / 2 : ℝ) * mq ^ (α - 1) ≤ (N : ℝ) ^ (α - 1) :=
        calc (1 / 2 : ℝ) * mq ^ (α - 1)
            ≤ (2 : ℝ) ^ (α - 1) * mq ^ (α - 1) :=
              mul_le_mul_of_nonneg_right h2_rpow (Real.rpow_nonneg hmq_pos.le _)
          _ = (2 * mq) ^ (α - 1) := (Real.mul_rpow (by norm_num) hmq_pos.le).symm
          _ ≤ (N : ℝ) ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hN_pos hN_le_2mq (by linarith)
      linarith
    have hq_step : ∀ y : ℝ, y ≤ Cα * mq ^ α → y / mq ≤ 2 * Cα * (N : ℝ) ^ (α - 1) := fun y hy ↦
      calc y / mq ≤ (Cα * mq ^ α) / mq := div_le_div_of_nonneg_right hy hmq_pos.le
        _ = Cα * mq ^ (α - 1) := by rw [mul_div_assoc, ← Real.rpow_sub_one hmq_pos.ne']
        _ ≤ Cα * (2 * (N : ℝ) ^ (α - 1)) := mul_le_mul_of_nonneg_left hmq_rpow hCα.le
        _ = 2 * Cα * (N : ℝ) ^ (α - 1) := by ring
    have hmax_le : max (a q / mq) (aDot q / mq) ≤ 2 * Cα * (N : ℝ) ^ (α - 1) :=
      max_le (hq_step _ ha_q) (hq_step _ haDot_q)
    have hmin_ge : (cα / 6) * (N : ℝ) ^ (α - 1) ≤
        min (a p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) :=
      le_min (hp_step _ ha_p) (hp_step _ haDot_p)
    calc (cα / (12 * Cα)) * max (a q / mq) (aDot q / mq)
        ≤ (cα / (12 * Cα)) * (2 * Cα * (N : ℝ) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = (cα / 6) * (N : ℝ) ^ (α - 1) := by field_simp [hCα.ne']; ring
      _ ≤ min (a p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) := hmin_ge

/-- Strict positivity of `tailCoagSup a aDot N` under sublinear strictly positive coagulation
kernels. -/
lemma tailCoagSup_pos {a aDot : ℕ × ℕ → ℝ} (hCoag : HasSublinearCoag a aDot)
    (haPos : ∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p) (N : ℕ) :
    0 < tailCoagSup a aDot N := by
  have hp : (N, 1) ∈ Omega := by rw [mem_Omega_iff]; omega
  have hpos : 0 < a (N, 1) / (((N, 1).1 + (N, 1).2 : ℕ) : ℝ) :=
    div_pos (haPos (N, 1) hp).1 (by positivity)
  exact (hpos.trans_le (le_max_left _ _)).trans_le
    (max_div_le_tailCoagSup (N := N) hCoag hp (by dsimp; omega))

/-- Lower comparison $\kappa\,\mathrm{tailCoagSup}(a,\dot{a},N)\,D^{3N,1}(c) \le D(c)$ under
`HasKineticRatioBound a aDot κ` and `SatisfiesDetailedBalance a aDot b bDot Q` for $N \ge 1$. -/
theorem dissipation_ge_dnlin_of_kineticRatio {a aDot b bDot Q c : ℕ × ℕ → ℝ} {κ : ℝ} {N : ℕ}
    (hRatio : HasKineticRatioBound a aDot κ)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q) (hN : 1 ≤ N) :
    ENNReal.ofReal (κ * tailCoagSup a aDot N) * dnlin Q (3 * N) c ≤
      dissipation a aDot b bDot c := by
  obtain ⟨hCoag, haPos, hκ, hBound⟩ := hasKineticRatioBound_def.mp hRatio
  obtain ⟨_, _, _, hDB_eq⟩ := satisfiesDetailedBalance_def.mp hDB
  have hpref_nn : 0 ≤ κ * tailCoagSup a aDot N :=
    mul_nonneg hκ.le (tailCoagSup_nonneg hCoag N)
  rw [dnlin_def, Finset.mul_sum, dissipation_def]
  refine le_trans ?_ (sum_le_tsum (omegaSubFinset (3 * N - 1)))
  rw [sum_omegaSubFinset (3 * N - 1) (fun p ↦
    logDissKernel (a p * c (1, 0) * c p) (b (p.1 + 1, p.2) * c (p.1 + 1, p.2)) +
      logDissKernel (aDot p * c (0, 1) * c p) (bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)))]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_mem := mem_omegaLe_iff.mp hp
  have hp_om : p ∈ Omega := hp_mem.1
  have hp_lt : p.1 + p.2 < 3 * N := by omega
  obtain ⟨ha_pos, haDot_pos⟩ := haPos p hp_om
  obtain ⟨hb_eq, hbDot_eq⟩ := hDB_eq p hp_om
  have hne : ((fun q : {q : ℕ × ℕ // q ∈ Omega ∧ N ≤ q.1 + q.2 + 1} ↦
      max (a q.1 / ((q.1.1 + q.1.2 : ℕ) : ℝ))
        (aDot q.1 / ((q.1.1 + q.1.2 : ℕ) : ℝ))) '' Set.univ).Nonempty :=
    ⟨_, ⟨⟨(N, 1), by rw [mem_Omega_iff]; omega, by omega⟩, Set.mem_univ _, rfl⟩⟩
  have hsup_le : tailCoagSup a aDot N ≤
      min (a p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) / κ := by
    rw [tailCoagSup_def]
    refine csSup_le hne ?_
    rintro _ ⟨q, _, rfl⟩
    exact (le_div_iff₀' hκ).mpr (hBound N hN p hp_om hp_lt q.1 q.2.1 q.2.2)
  have hκ_sup : κ * tailCoagSup a aDot N ≤
      min (a p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) (aDot p / ((p.1 + p.2 + 1 : ℕ) : ℝ)) :=
    (le_div_iff₀' hκ).mp hsup_le
  have hn1_pos : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
  have ha_ge : κ * tailCoagSup a aDot N * ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ a p :=
    (le_div_iff₀ hn1_pos).mp (hκ_sup.trans (min_le_left _ _))
  have haDot_ge : κ * tailCoagSup a aDot N * ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ aDot p :=
    (le_div_iff₀ hn1_pos).mp (hκ_sup.trans (min_le_right _ _))
  have hcoeff_a : ENNReal.ofReal (κ * tailCoagSup a aDot N) *
      ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ ENNReal.ofReal (a p) := by
    rw [← ENNReal.ofReal_mul hpref_nn]; exact ENNReal.ofReal_le_ofReal ha_ge
  have hcoeff_aDot : ENNReal.ofReal (κ * tailCoagSup a aDot N) *
      ENNReal.ofReal ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ ENNReal.ofReal (aDot p) := by
    rw [← ENNReal.ofReal_mul hpref_nn]; exact ENNReal.ofReal_le_ofReal haDot_ge
  have hR_eq : logDissKernel (a p * c (1, 0) * c p) (b (p.1 + 1, p.2) * c (p.1 + 1, p.2)) =
      ENNReal.ofReal (a p) *
        logDissKernel (c (1, 0) * c p) (Q p / Q (p.1 + 1, p.2) * c (p.1 + 1, p.2)) := by
    rw [← logDissKernel_mul_left ha_pos, hb_eq]; congr 1 <;> ring
  have hS_eq : logDissKernel (aDot p * c (0, 1) * c p) (bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)) =
      ENNReal.ofReal (aDot p) *
        logDissKernel (c (0, 1) * c p) (Q p / Q (p.1, p.2 + 1) * c (p.1, p.2 + 1)) := by
    rw [← logDissKernel_mul_left haDot_pos, hbDot_eq]; congr 1 <;> ring
  rw [hR_eq, hS_eq, ← mul_assoc, mul_add]
  exact add_le_add (mul_le_mul_left hcoeff_a _) (mul_le_mul_left hcoeff_aDot _)

/-! ### Long-Time Convergence Under Direct Assumptions on $Q$ -/

private lemma tendsto_sInf_of_antitoneOn_Ici {f : ℝ → ℝ}
    (hAnti : AntitoneOn f (Set.Ici 0)) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) :
    0 ≤ sInf (f '' Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → sInf (f '' Set.Ici 0) ≤ f t) ∧
      Tendsto f atTop (nhds (sInf (f '' Set.Ici 0))) := by
  have hne : (f '' Set.Ici 0).Nonempty := ⟨f 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hbdd : BddBelow (f '' Set.Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hnn t ht⟩
  have h0_le : 0 ≤ sInf (f '' Set.Ici 0) :=
    le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hnn t ht)
  have h_le : ∀ t : ℝ, 0 ≤ t → sInf (f '' Set.Ici 0) ≤ f t :=
    fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩
  refine ⟨h0_le, h_le, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hT_lt⟩ := (csInf_lt_iff hbdd hne).mp (lt_add_of_pos_right _ hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT.trans ht
  have hft_le : f t ≤ f T := hAnti hT ht0 ht
  have hft_ge : sInf (f '' Set.Ici 0) ≤ f t := h_le t ht0
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hft_ge)]
  linarith

private lemma tendsto_atTop_of_seq_nonneg {f : ℝ → ℝ} {y : ℝ}
    (hseq : ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto u atTop atTop →
      Tendsto (fun n ↦ f (u n)) atTop (nhds y)) :
    Tendsto f atTop (nhds y) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose u hu_ge hu_dist using fun n : ℕ ↦ hbad (n : ℝ)
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ (Nat.cast_nonneg n).trans (hu_ge n)
  have hu_top : Tendsto u atTop atTop :=
    tendsto_atTop_mono hu_ge tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq u hu_nn hu_top) ε hε
  exact absurd (hN N le_rfl) (not_lt.mpr (hu_dist N))

/-- Long-time convergence to equilibrium under `HasKineticRatioBound`, detailed balance, and direct
structural assumptions on $Q$: for any initial datum $c^0 \in X^+$ with positive Type I and Type II
masses, there exists a strictly positive global mild solution $c$ satisfying
$H[c(t) \mid \bar{c}^{z,w}] \to 0$, pointwise convergence $c_{r,s}(t) \to \bar{c}^{z,w}_{r,s}$ on
$\Omega$, and weighted $\ell^1$ convergence to $0$ on every subcritical region. -/
theorem longtimeMain_of_ratio {a aDot b bDot Q c0 : ℕ × ℕ → ℝ} {mInf qInf : ℝ → ℝ → ℝ}
    {L : ℕ} {κ lam mu z w : ℝ}
    (hRatio : HasKineticRatioBound a aDot κ)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hRoot : HasRootBounds Q)
    (hComb : HasBoundaryCombBounds Q lam mu)
    (hm : HasLevelSumRatioLimit Q mInf) (hq : HasLevelMaxRatioLimit Q qInf)
    (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hc0 : InXPlus c0) (hρ : 0 < typeIMass c0) (hσ : 0 < typeIIMass c0)
    (hLim : IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) z w) :
    ∃ c : ℝ → ℕ × ℕ → ℝ,
      IsGlobalMildSolution a aDot b bDot c0 c ∧
      (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
      Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) ∧
      (∀ p ∈ Omega, Tendsto (fun t ↦ c t p) atTop (nhds (equil Q z w p))) ∧
      ∀ M : ℕ, ∀ δ > 0,
        Tendsto (fun t ↦ ∑' q : {p : ℕ × ℕ | p ∈ Omega ∧
          (p.1 + p.2 ≤ M ∨ Real.log (equil Q z w p) / ((p.1 + p.2 : ℕ) : ℝ) ≤ -δ)},
          ((q.1.1 + q.1.2 : ℕ) : ℝ) * |c t q.1 - equil Q z w q.1|) atTop (nhds 0) := by
  obtain ⟨hCoag, haPos, hκ, _⟩ := hasKineticRatioBound_def.mp hRatio
  obtain ⟨hQpos, hQ10, hQ01, hDB_eq⟩ := satisfiesDetailedBalance_def.mp hDB
  obtain ⟨hz, hw, hzw, _⟩ := isSteadyStateLimit_def.mp hLim
  have heq_inX : InXPlus (equil Q z w) := (mem_regionOfExistence_iff.mp hzw).2.2
  have hPos : ∀ p ∈ Omega,
      0 < a p ∧ 0 < aDot p ∧ 0 < b (p.1 + 1, p.2) ∧ 0 < bDot (p.1, p.2 + 1) := fun p hp ↦ by
    obtain ⟨ha, haDot⟩ := haPos p hp
    obtain ⟨hb_eq, hbDot_eq⟩ := hDB_eq p hp
    refine ⟨ha, haDot, ?_, ?_⟩
    · rw [hb_eq]
      exact div_pos (mul_pos ha (hQpos p hp)) (hQpos (p.1 + 1, p.2) (succ_fst_mem_Omega p))
    · rw [hbDot_eq]
      exact div_pos (mul_pos haDot (hQpos p hp)) (hQpos (p.1, p.2 + 1) (succ_snd_mem_Omega p))
  have hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) :=
    fun p hp ↦ ⟨(hPos p hp).2.2.1.le, (hPos p hp).2.2.2.le⟩
  obtain ⟨c, hSol, hStrictPos, hRelAll⟩ :=
    exists_mild_solution_relEntropy hCoag hPos hDB hRoot hc0 hρ.ne' hσ.ne'
  obtain ⟨hAnti, hDissInt⟩ := hRelAll z w hz hw hzw
  have hcMass : ∀ t : ℝ, 0 ≤ t → InXPlusMass (typeIMass c0) (typeIIMass c0) (c t) := fun t ht ↦ by
    obtain ⟨hm1, hm2⟩ := mcBDCauchy_mass_conservation hCoag hb hSol ht
    exact ⟨hSol.2.1 t (by simp [ht]), hm1, hm2⟩
  have hH_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ relEntropy (c t) (equil Q z w) :=
    fun t _ ↦ relEntropy_nonneg (c t) fun p hp ↦ heq_inX.nonneg hp
  obtain ⟨hInf_nn, hInf_le, hInf_tend⟩ := tendsto_sInf_of_antitoneOn_Ici hAnti hH_nn
  set H_inf : ℝ := sInf ((fun t ↦ relEntropy (c t) (equil Q z w)) '' Set.Ici 0)
  have hH_zero : Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) := by
    rcases eq_or_lt_of_le hInf_nn with h0 | hInf_pos
    · exact h0 ▸ hInf_tend
    · exfalso
      set δ : ℝ := H_inf / 2
      have hδ_pos : 0 < δ := by positivity
      have hH_gt_δ : ∀ t : ℝ, 0 ≤ t → δ < relEntropy (c t) (equil Q z w) := fun t ht ↦
        (by dsimp [δ]; linarith : δ < H_inf).trans_le (hInf_le t ht)
      obtain ⟨K, hK, δ₂, hδ₂, M_d, hEst⟩ :=
        dissipationEstimate hRoot hQ10 hQ01 hComb hm hq hL hConc hρ hσ hLim hδ_pos
      set H₀ : ℝ := relEntropy (c 0) (equil Q z w)
      have hH₀_pos : 0 < H₀ := hδ_pos.trans (hH_gt_δ 0 le_rfl)
      set M_tot : ℝ := typeIMass c0 + typeIIMass c0
      have hM_tot_pos : 0 < M_tot := add_pos hρ hσ
      set ε : ℝ := κ * (δ₂ / 2) ^ 2 / (8 * K * M_tot ^ 2 * H₀)
      have hε_pos : 0 < ε := by positivity
      obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hInf_tend ε hε_pos
      set T : ℝ := max 0 T₀
      have hT_nn : 0 ≤ T := le_max_left 0 T₀
      have hHT_diff : relEntropy (c T) (equil Q z w) - H_inf < ε := by
        have hd := hT₀ T (le_max_right 0 T₀)
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hInf_le T hT_nn))] at hd
      have hHT_le_H₀ : relEntropy (c T) (equil Q z w) ≤ H₀ :=
        hAnti (Set.mem_Ici.mpr le_rfl) hT_nn hT_nn
      obtain ⟨N₀, hN₀⟩ :=
        Metric.tendsto_atTop.mp (hcMass T hT_nn).1.tendsto_tailMass_zero (δ₂ / 2) (by positivity)
      set N : ℕ := max (max M_d 2) N₀
      have hN1 : 1 ≤ N := by omega
      have htail_T : tailMass N (c T) ≤ δ₂ / 2 := by
        have hd := hN₀ N (le_max_right _ _)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (tailMass_nonneg (hcMass T hT_nn).1 N)] at hd
        exact hd.le
      set S_N : ℝ := tailCoagSup a aDot N
      have hSN_pos : 0 < S_N := tailCoagSup_pos hCoag haPos N
      set Δt : ℝ := (δ₂ / 2) ^ 2 / (4 * M_tot ^ 2 * H₀ * S_N)
      have hΔt_pos : 0 < Δt := by positivity
      have hdiss_pt : ∀ t ∈ Set.Icc T (T + Δt),
          ENNReal.ofReal (κ * S_N / K) ≤ dissipation a aDot b bDot (c t) := fun t ht ↦ by
        have ht_nn : 0 ≤ t := hT_nn.trans ht.1
        obtain ⟨hFin_t, htoR_t, _⟩ := hDissInt T t hT_nn ht.1
        have hInt_le_H₀ :
            (∫⁻ τ in Set.Icc T t, dissipation a aDot b bDot (c τ)).toReal ≤ H₀ := by
          linarith [hH_nn t ht_nn]
        have hts := timescale hCoag hb hSol hT_nn ht.1 (by simp [ht_nn]) hN1 hFin_t
        have hsub_le : (t - T) * S_N ≤ Δt * S_N :=
          mul_le_mul_of_nonneg_right (by linarith [ht.2]) hSN_pos.le
        have hsqrt_prod :
            Real.sqrt ((∫⁻ τ in Set.Icc T t, dissipation a aDot b bDot (c τ)).toReal) *
              Real.sqrt ((t - T) * S_N) ≤ (δ₂ / 2) / (2 * M_tot) := by
          calc Real.sqrt ((∫⁻ τ in Set.Icc T t, dissipation a aDot b bDot (c τ)).toReal) *
                Real.sqrt ((t - T) * S_N)
              ≤ Real.sqrt H₀ * Real.sqrt (Δt * S_N) :=
                mul_le_mul (Real.sqrt_le_sqrt hInt_le_H₀) (Real.sqrt_le_sqrt hsub_le)
                  (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = Real.sqrt (H₀ * (Δt * S_N)) := (Real.sqrt_mul hH₀_pos.le _).symm
            _ = Real.sqrt (((δ₂ / 2) / (2 * M_tot)) ^ 2) := by
                congr 1; dsimp only [Δt]
                field_simp [hM_tot_pos.ne', hH₀_pos.ne', hSN_pos.ne']; ring
            _ = (δ₂ / 2) / (2 * M_tot) := Real.sqrt_sq (by positivity)
        have herr_le : 2 * M_tot *
            Real.sqrt ((∫⁻ τ in Set.Icc T t, dissipation a aDot b bDot (c τ)).toReal) *
            Real.sqrt ((t - T) * S_N) ≤ δ₂ / 2 := by
          calc 2 * M_tot *
                Real.sqrt ((∫⁻ τ in Set.Icc T t, dissipation a aDot b bDot (c τ)).toReal) *
                Real.sqrt ((t - T) * S_N)
              = (2 * M_tot) *
                  (Real.sqrt ((∫⁻ τ in Set.Icc T t, dissipation a aDot b bDot (c τ)).toReal) *
                    Real.sqrt ((t - T) * S_N)) := by ring
            _ ≤ (2 * M_tot) * ((δ₂ / 2) / (2 * M_tot)) :=
                mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
            _ = δ₂ / 2 := by field_simp [hM_tot_pos.ne']
        have htail_3N : tailMass (3 * N) (c t) ≤ δ₂ := by linarith [hts, htail_T, herr_le]
        have htail_3N1 : tailMass (3 * N + 1) (c t) ≤ δ₂ :=
          (tailMass_anti (hcMass t ht_nn).1 (by omega)).trans htail_3N
        have hdn := hEst (3 * N) (c t) (by omega) (hcMass t ht_nn) htail_3N1 (hH_gt_δ t ht_nn)
        calc ENNReal.ofReal (κ * S_N / K)
            = ENNReal.ofReal (κ * S_N) * ENNReal.ofReal (1 / K) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
          _ ≤ ENNReal.ofReal (κ * S_N) * dnlin Q (3 * N) (c t) := mul_le_mul_right hdn _
          _ ≤ dissipation a aDot b bDot (c t) :=
              dissipation_ge_dnlin_of_kineticRatio hRatio hDB hN1
      have hlint_ge : ENNReal.ofReal (2 * ε) ≤
          ∫⁻ τ in Set.Icc T (T + Δt), dissipation a aDot b bDot (c τ) := by
        have hconst : ∫⁻ _τ in Set.Icc T (T + Δt), ENNReal.ofReal (κ * S_N / K) =
            ENNReal.ofReal (2 * ε) := by
          rw [MeasureTheory.setLIntegral_const, Real.volume_Icc, add_sub_cancel_left,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [Δt, ε]
          field_simp [hK.ne', hM_tot_pos.ne', hH₀_pos.ne', hSN_pos.ne']
          ring
        rw [← hconst]
        exact MeasureTheory.setLIntegral_mono' measurableSet_Icc hdiss_pt
      obtain ⟨hFin_end, htoR_end, _⟩ := hDissInt T (T + Δt) hT_nn (by linarith)
      have h2ε_le : 2 * ε ≤
          (∫⁻ τ in Set.Icc T (T + Δt), dissipation a aDot b bDot (c τ)).toReal := by
        have hm := ENNReal.toReal_mono hFin_end hlint_ge
        rwa [ENNReal.toReal_ofReal (by positivity)] at hm
      have hHT_end_ge : H_inf ≤ relEntropy (c (T + Δt)) (equil Q z w) :=
        hInf_le (T + Δt) (by linarith)
      linarith
  have hMinSeq := (steadyStateMinimising hRoot hρ hσ hLim).2
  refine ⟨c, hSol, hStrictPos, hH_zero, fun p hp ↦ ?_, fun M δ hδ ↦ ?_⟩
  · exact tendsto_atTop_of_seq_nonneg fun u hu_nn hu_top ↦
      (hMinSeq (fun n ↦ c (u n)) (fun n ↦ hcMass (u n) (hu_nn n)) (hH_zero.comp hu_top)).1 p hp
  · exact tendsto_atTop_of_seq_nonneg fun u hu_nn hu_top ↦
      (hMinSeq (fun n ↦ c (u n)) (fun n ↦ hcMass (u n) (hu_nn n)) (hH_zero.comp hu_top)).2 M hδ

/-- Long-time convergence to equilibrium under isotropic coagulation kinetics
$c_\alpha (r+s)^\alpha \le a_{r,s}, \dot{a}_{r,s} \le C_\alpha (r+s)^\alpha$ ($\alpha \in [0, 1]$),
detailed balance, and direct structural assumptions on $Q$. -/
theorem longtimeMain {a aDot b bDot Q c0 : ℕ × ℕ → ℝ} {mInf qInf : ℝ → ℝ → ℝ}
    {L : ℕ} {α cα Cα lam mu z w : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hRoot : HasRootBounds Q)
    (hComb : HasBoundaryCombBounds Q lam mu)
    (hm : HasLevelSumRatioLimit Q mInf) (hq : HasLevelMaxRatioLimit Q qInf)
    (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hc0 : InXPlus c0) (hρ : 0 < typeIMass c0) (hσ : 0 < typeIIMass c0)
    (hLim : IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) z w) :
    ∃ c : ℝ → ℕ × ℕ → ℝ,
      IsGlobalMildSolution a aDot b bDot c0 c ∧
      (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
      Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) ∧
      (∀ p ∈ Omega, Tendsto (fun t ↦ c t p) atTop (nhds (equil Q z w p))) ∧
      ∀ M : ℕ, ∀ δ > 0,
        Tendsto (fun t ↦ ∑' q : {p : ℕ × ℕ | p ∈ Omega ∧
          (p.1 + p.2 ≤ M ∨ Real.log (equil Q z w p) / ((p.1 + p.2 : ℕ) : ℝ) ≤ -δ)},
          ((q.1.1 + q.1.2 : ℕ) : ℝ) * |c t q.1 - equil Q z w q.1|) atTop (nhds 0) :=
  longtimeMain_of_ratio hKin.hasKineticRatioBound hDB hRoot hComb hm hq hL hConc hc0 hρ hσ hLim

/-! ### Thermodynamic Dissipation Estimate and Main Theorem -/

/-- Uniform dissipation lower bound $D(c) \ge N^{\alpha - 1} / K$ for all $c \in X^+_{\rho,\sigma}$
with $\mathrm{tailMass}_{N+1}(c) \le \delta_2$ and $H[c \mid \bar{c}^{z,w}] > \delta$ ($N \ge M$),
under isotropic kinetics, detailed balance, Gibbs free-energy decomposition, and a given
steady-state limit $(z, w)$. -/
theorem dissipationEstimateIntro_of_steadyStateLimit {a aDot b bDot Q : ℕ × ℕ → ℝ}
    {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ} {α cα Cα ρ σ z w δ : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w) (hδ : 0 < δ) :
    ∃ K > 0, ∃ δ₂ > 0, ∃ M : ℕ, ∀ (N : ℕ) (c : ℕ × ℕ → ℝ),
      M ≤ N → InXPlusMass ρ σ c → tailMass (N + 1) c ≤ δ₂ →
      δ < relEntropy c (equil Q z w) →
      ENNReal.ofReal ((N : ℝ) ^ (α - 1) / K) ≤ dissipation a aDot b bDot c := by
  obtain ⟨hRoot, ⟨lam, mu, hComb⟩, ⟨L, hL, hConc⟩, hm, hq, _⟩ := mainAssumptions hG
  obtain ⟨_, hQ10, hQ01, _⟩ := satisfiesDetailedBalance_def.mp hDB
  obtain ⟨_, _, hcα, _, _⟩ := hasIsotropicKinetics_def.mp hKin
  obtain ⟨K₀, hK₀, δ₂, hδ₂, M₀, hEst⟩ :=
    dissipationEstimate hRoot hQ10 hQ01 hComb hm hq hL hConc hρ hσ hLim hδ
  refine ⟨2 * K₀ / cα, by positivity, δ₂, hδ₂, max M₀ 2, fun N c hMN hcMass htail hH ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_right M₀ 2).trans hMN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpref_nn : 0 ≤ (cα / 2) * (N : ℝ) ^ (α - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hN_pos.le _)
  have hdn := hEst N c ((le_max_left M₀ 2).trans hMN) hcMass htail hH
  calc ENNReal.ofReal ((N : ℝ) ^ (α - 1) / (2 * K₀ / cα))
      = ENNReal.ofReal ((cα / 2) * (N : ℝ) ^ (α - 1)) * ENNReal.ofReal (1 / K₀) := by
        rw [← ENNReal.ofReal_mul hpref_nn]
        congr 1
        field_simp [hK₀.ne', hcα.ne']
    _ ≤ ENNReal.ofReal ((cα / 2) * (N : ℝ) ^ (α - 1)) * dnlin Q N c := mul_le_mul_right hdn _
    _ ≤ dissipation a aDot b bDot c := dissipation_ge_dnlin hKin hDB hN2

/-- Uniform dissipation lower bound $D(c) \ge N^{\alpha - 1} / K$ under isotropic kinetics,
detailed balance, and Gibbs free-energy decomposition, quantified over the unique steady-state
limit $(z, w) \in \mathcal{E}$ selected by $(\rho, \sigma) \in (0, \infty)^2$. -/
theorem dissipationEstimateIntro {a aDot b bDot Q : ℕ × ℕ → ℝ}
    {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ} {α cα Cα ρ σ δ : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ K > 0, ∃ δ₂ > 0, ∃ M : ℕ, ∀ (z w : ℝ), IsSteadyStateLimit Q ρ σ z w →
      ∀ (N : ℕ) (c : ℕ × ℕ → ℝ),
        M ≤ N → InXPlusMass ρ σ c → tailMass (N + 1) c ≤ δ₂ →
        δ < relEntropy c (equil Q z w) →
        ENNReal.ofReal ((N : ℝ) ^ (α - 1) / K) ≤ dissipation a aDot b bDot c := by
  obtain ⟨⟨z₀, w₀⟩, hLim₀, hUniq⟩ := steadyStateLimit (hasRootBounds_of_gibbs hG) hρ hσ
  obtain ⟨K, hK, δ₂, hδ₂, M, hMain₀⟩ :=
    dissipationEstimateIntro_of_steadyStateLimit hKin hDB hG hρ hσ hLim₀ hδ
  refine ⟨K, hK, δ₂, hδ₂, M, fun z w hLim N c hMN hcMass htail hH ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hUniq (z, w) hLim)
  exact hMain₀ N c hMN hcMass htail hH

/-- Long-time convergence, lost-mass binding-energy characterization, and critical-direction
concentration under isotropic kinetics, detailed balance, and Gibbs free-energy decomposition for a
given steady-state limit $(z, w)$. -/
theorem mainTheorem_of_steadyStateLimit {a aDot b bDot Q : ℕ × ℕ → ℝ}
    {Φ : ℝ → ℝ} {f g c0 : ℕ × ℕ → ℝ} {α cα Cα z w : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g)
    (hc0 : InXPlus c0) (hρ : 0 < typeIMass c0) (hσ : 0 < typeIIMass c0)
    (hLim : IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) z w) :
    ((typeIMass (equil Q z w) = typeIMass c0 ∧
        typeIIMass (equil Q z w) = typeIIMass c0) ∨
      (0 < typeIMass c0 + typeIIMass c0 -
          typeIMass (equil Q z w) - typeIIMass (equil Q z w) ∧
        bindingEnergy Φ z w
          ((typeIMass c0 - typeIMass (equil Q z w)) /
            (typeIMass c0 + typeIIMass c0 -
              typeIMass (equil Q z w) - typeIIMass (equil Q z w))) = 0 ∧
        (typeIMass c0 - typeIMass (equil Q z w)) /
            (typeIMass c0 + typeIIMass c0 -
              typeIMass (equil Q z w) - typeIIMass (equil Q z w)) = xiCrit Φ z w ∧
        gibbsRateLimit Φ z w = 1)) ∧
    ∃ c : ℝ → ℕ × ℕ → ℝ,
      IsGlobalMildSolution a aDot b bDot c0 c ∧
      (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
      Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) ∧
      (∀ p ∈ Omega, Tendsto (fun t ↦ c t p) atTop (nhds (equil Q z w p))) ∧
      ∀ M : ℕ, ∀ δ > 0,
        Tendsto (fun t ↦ ∑' q : critDirectionGamma Φ z w M δ,
          ((q.1.1 + q.1.2 : ℕ) : ℝ) * |c t q.1 - equil Q z w q.1|) atTop (nhds 0) := by
  obtain ⟨hRoot, ⟨lam, mu, hComb⟩, ⟨L, hL, hConc⟩, hm, hq, _⟩ := mainAssumptions hG
  obtain ⟨c, hSol, hStrictPos, hH_zero, hPt, _⟩ :=
    longtimeMain hKin hDB hRoot hComb hm hq hL hConc hc0 hρ hσ hLim
  obtain ⟨hQpos, _, _, hDB_eq⟩ := satisfiesDetailedBalance_def.mp hDB
  obtain ⟨haPos, _⟩ := (hasKineticRatioBound_def.mp hKin.hasKineticRatioBound).2
  have hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(hDB_eq p hp).1 ▸ div_nonneg (mul_nonneg (haPos p hp).1.le (hQpos p hp).le)
        (hQpos _ (succ_fst_mem_Omega p)).le,
      (hDB_eq p hp).2 ▸ div_nonneg (mul_nonneg (haPos p hp).2.le (hQpos p hp).le)
        (hQpos _ (succ_snd_mem_Omega p)).le⟩
  have hcMass : ∀ t : ℝ, 0 ≤ t → InXPlusMass (typeIMass c0) (typeIIMass c0) (c t) := fun t ht ↦ by
    obtain ⟨hm1, hm2⟩ := mcBDCauchy_mass_conservation hKin.hasSublinearCoag hb hSol ht
    exact ⟨hSol.2.1 t (by simp [ht]), hm1, hm2⟩
  refine ⟨?_, c, hSol, hStrictPos, hH_zero, hPt, fun M δ hδ ↦ ?_⟩
  · rcases criticalDirection hG hρ hσ hLim with hcons | ⟨hloss, hbind0⟩
    · exact Or.inl hcons
    · obtain ⟨hxi, hrate⟩ := criticalDirection_eq_xiCrit hG hρ hσ hLim hloss
      exact Or.inr ⟨hloss, hbind0, hxi, hrate⟩
  · refine tendsto_atTop_of_seq_nonneg fun u hu_nn hu_top ↦ ?_
    rw [critDirectionGamma_def]
    exact massConcentrationOnCritDirection hG hρ hσ hLim
      (fun n ↦ hcMass (u n) (hu_nn n)) (hH_zero.comp hu_top) M hδ

/-- Full thermodynamic long-time convergence theorem: under isotropic coagulation kinetics,
detailed balance, and Gibbs free-energy decomposition `HasGibbsFreeEnergyDecomp Q Φ f g`, for any
initial datum $c^0 \in X^+$ with positive Type I and Type II masses there exists a unique
steady-state limit $(z, w) \in \mathcal{E}$ together with a strictly positive global mild solution
$c$ satisfying $H[c(t) \mid \bar{c}^{z,w}] \to 0$, pointwise convergence on $\Omega$, critical-ray
concentration, and the lost-mass binding-energy dichotomy. -/
theorem mainTheorem {a aDot b bDot Q : ℕ × ℕ → ℝ}
    {Φ : ℝ → ℝ} {f g c0 : ℕ × ℕ → ℝ} {α cα Cα : ℝ}
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g)
    (hc0 : InXPlus c0) (hρ : 0 < typeIMass c0) (hσ : 0 < typeIIMass c0) :
    (∃! zw : ℝ × ℝ, IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) zw.1 zw.2) ∧
    ∃ z w : ℝ,
      IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) z w ∧
      ((typeIMass (equil Q z w) = typeIMass c0 ∧
          typeIIMass (equil Q z w) = typeIIMass c0) ∨
        (0 < typeIMass c0 + typeIIMass c0 -
            typeIMass (equil Q z w) - typeIIMass (equil Q z w) ∧
          bindingEnergy Φ z w
            ((typeIMass c0 - typeIMass (equil Q z w)) /
              (typeIMass c0 + typeIIMass c0 -
                typeIMass (equil Q z w) - typeIIMass (equil Q z w))) = 0 ∧
          (typeIMass c0 - typeIMass (equil Q z w)) /
              (typeIMass c0 + typeIIMass c0 -
                typeIMass (equil Q z w) - typeIIMass (equil Q z w)) = xiCrit Φ z w ∧
          gibbsRateLimit Φ z w = 1)) ∧
      ∃ c : ℝ → ℕ × ℕ → ℝ,
        IsGlobalMildSolution a aDot b bDot c0 c ∧
        (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
        Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) ∧
        (∀ p ∈ Omega, Tendsto (fun t ↦ c t p) atTop (nhds (equil Q z w p))) ∧
        ∀ M : ℕ, ∀ δ > 0,
          Tendsto (fun t ↦ ∑' q : critDirectionGamma Φ z w M δ,
            ((q.1.1 + q.1.2 : ℕ) : ℝ) * |c t q.1 - equil Q z w q.1|) atTop (nhds 0) := by
  have hexu := steadyStateLimit (hasRootBounds_of_gibbs hG) hρ hσ
  obtain ⟨⟨z, w⟩, hLim, _⟩ := id hexu
  exact ⟨hexu, z, w, hLim, mainTheorem_of_steadyStateLimit hKin hDB hG hc0 hρ hσ hLim⟩

/-! ### Specializations to Standard Droplet and Multiplicative Coefficients -/

/-- Specialization of `mainTheorem` to the standard two-component capillarity/Kelvin partition
coefficients `standardQ β lam mu v₁ v₂ M qLow` ($\beta \in (0, 1]$), yielding the explicit interior
$\{(z, w) \in (0, \infty)^2 \mid ((\lambda z)^{1/\beta} + (\mu w)^{1/\beta})^\beta < 1\}$ and the
explicit lost-mass composition ratio
$(\lambda z)^{1/\beta} / ((\lambda z)^{1/\beta} + (\mu w)^{1/\beta})$ on the critical curve
$((\lambda z)^{1/\beta} + (\mu w)^{1/\beta})^\beta = 1$. -/
theorem standardCoeff_mainTheorem {a aDot b bDot c0 qLow : ℕ × ℕ → ℝ}
    {β lam mu v₁ v₂ α cα Cα : ℝ} {M : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : 0 < lam) (hmu : 0 < mu)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hM : 1 ≤ M)
    (hqLow : ∀ p ∈ Omega, p.1 + p.2 ≤ M → 0 < qLow p)
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot (standardQ β lam mu v₁ v₂ M qLow))
    (hc0 : InXPlus c0) (hρ : 0 < typeIMass c0) (hσ : 0 < typeIIMass c0) :
    let Q := standardQ β lam mu v₁ v₂ M qLow
    let Φ := standardPhi β lam mu
    interior (regionOfExistence Q) =
      {zw : ℝ × ℝ | 0 < zw.1 ∧ 0 < zw.2 ∧
        ((lam * zw.1) ^ (1 / β) + (mu * zw.2) ^ (1 / β)) ^ β < 1} ∧
    (∃! zw : ℝ × ℝ, IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) zw.1 zw.2) ∧
    ∃ z w : ℝ,
      IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) z w ∧
      ((typeIMass (equil Q z w) = typeIMass c0 ∧
          typeIIMass (equil Q z w) = typeIIMass c0) ∨
        (0 < typeIMass c0 + typeIIMass c0 -
            typeIMass (equil Q z w) - typeIIMass (equil Q z w) ∧
          bindingEnergy Φ z w
            ((typeIMass c0 - typeIMass (equil Q z w)) /
              (typeIMass c0 + typeIIMass c0 -
                typeIMass (equil Q z w) - typeIIMass (equil Q z w))) = 0 ∧
          (typeIMass c0 - typeIMass (equil Q z w)) /
              (typeIMass c0 + typeIIMass c0 -
                typeIMass (equil Q z w) - typeIIMass (equil Q z w)) =
            (lam * z) ^ (1 / β) / ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β)) ∧
          ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β)) ^ β = 1)) ∧
      ∃ c : ℝ → ℕ × ℕ → ℝ,
        IsGlobalMildSolution a aDot b bDot c0 c ∧
        (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
        Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) ∧
        (∀ p ∈ Omega, Tendsto (fun t ↦ c t p) atTop (nhds (equil Q z w p))) ∧
        ∀ K : ℕ, ∀ δ > 0,
          Tendsto (fun t ↦ ∑' q : critDirectionGamma Φ z w K δ,
            ((q.1.1 + q.1.2 : ℕ) : ℝ) * |c t q.1 - equil Q z w q.1|) atTop (nhds 0) := by
  intro Q Φ
  have hG := (standardCoeffApplicable hβ0 hβ1 hlam hmu hv₁ hv₂ hM hqLow).1
  have hint := standardCoeff_interior_regionOfExistence hβ0 hβ1 hlam hmu hv₁ hv₂ hM hqLow
  obtain ⟨hexu, z, w, hLim, hDich, hSolEx⟩ := mainTheorem hKin hDB hG hc0 hρ hσ
  obtain ⟨hz, hw, _, _⟩ := isSteadyStateLimit_def.mp hLim
  refine ⟨hint, hexu, z, w, hLim, ?_, hSolEx⟩
  rcases hDich with hcons | ⟨hloss, hbind0, hxi, hrate⟩
  · exact Or.inl hcons
  · rw [xiCrit_standardPhi hβ0 hβ1 hlam hmu hz hw] at hxi
    rw [gibbsRateLimit_standardPhi hβ0 hβ1 hlam hmu hz hw] at hrate
    exact Or.inr ⟨hloss, hbind0, hxi, hrate⟩

/-- Specialization of `longtimeMain` to the equal-volume multiplicative partition coefficients
`multiplicativeQ lam mu v` ($\beta = 0$), combining relative-entropy convergence to equilibrium
with the rectangular region of existence $[0, 1/\lambda] \times [0, 1/\mu]$ and boundary pinning
($z = 1/\lambda$ under Type I mass loss, $w = 1/\mu$ under Type II mass loss). -/
theorem multiplicativeCoeff_longtimeMain {a aDot b bDot c0 : ℕ × ℕ → ℝ}
    {lam mu v α cα Cα : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v)
    (hKin : HasIsotropicKinetics a aDot α cα Cα)
    (hDB : SatisfiesDetailedBalance a aDot b bDot (multiplicativeQ lam mu v))
    (hc0 : InXPlus c0) (hρ : 0 < typeIMass c0) (hσ : 0 < typeIIMass c0) :
    let Q := multiplicativeQ lam mu v
    regionOfExistence Q = Set.Icc 0 (1 / lam) ×ˢ Set.Icc 0 (1 / mu) ∧
    (∃! zw : ℝ × ℝ, IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) zw.1 zw.2) ∧
    ∃ z w : ℝ,
      IsSteadyStateLimit Q (typeIMass c0) (typeIIMass c0) z w ∧
      (typeIMass (equil Q z w) < typeIMass c0 → z = 1 / lam) ∧
      (typeIIMass (equil Q z w) < typeIIMass c0 → w = 1 / mu) ∧
      ∃ c : ℝ → ℕ × ℕ → ℝ,
        IsGlobalMildSolution a aDot b bDot c0 c ∧
        (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
        Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) ∧
        (∀ p ∈ Omega, Tendsto (fun t ↦ c t p) atTop (nhds (equil Q z w p))) ∧
        ∀ M : ℕ, ∀ δ > 0,
          Tendsto (fun t ↦ ∑' q : {p : ℕ × ℕ | p ∈ Omega ∧
            (p.1 + p.2 ≤ M ∨ Real.log (equil Q z w p) / ((p.1 + p.2 : ℕ) : ℝ) ≤ -δ)},
            ((q.1.1 + q.1.2 : ℕ) : ℝ) * |c t q.1 - equil Q z w q.1|) atTop (nhds 0) := by
  intro Q
  obtain ⟨_, hRoot, ⟨L₁, L₂, hComb⟩, hConc, hm, hq, hReg, hPin⟩ :=
    multiplicativeCoeff hlam hmu hv
  have hexu := steadyStateLimit hRoot hρ hσ
  obtain ⟨⟨z, w⟩, hLim, _⟩ := id hexu
  obtain ⟨hPin1, hPin2⟩ := hPin (typeIMass c0) (typeIIMass c0) z w hρ hσ hLim
  exact ⟨hReg, hexu, z, w, hLim, hPin1, hPin2,
    longtimeMain hKin hDB hRoot hComb hm hq (by omega : 1 ≤ 2) hConc hc0 hρ hσ hLim⟩

/-! ### Concrete Kernel Instantiations and Joint Non-Vacuity Witnesses -/

/-- Canonical isotropic power-law coagulation kernel $a_{r,s} = (r + s)^\alpha$. -/
@[expose]
noncomputable def powerCoag (α : ℝ) (p : ℕ × ℕ) : ℝ := ((p.1 + p.2 : ℕ) : ℝ) ^ α
lemma powerCoag_def (α : ℝ) (p : ℕ × ℕ) : powerCoag α p = ((p.1 + p.2 : ℕ) : ℝ) ^ α := rfl
@[simp, grind =]
lemma powerCoag_apply (α : ℝ) (p : ℕ × ℕ) : powerCoag α p = ((p.1 + p.2 : ℕ) : ℝ) ^ α := rfl

/-- Type I fragmentation rate uniquely determined by detailed balance from $a$ and $Q$. -/
@[expose]
noncomputable def dbFragR (a Q : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1 = 0 then 0 else a (p.1 - 1, p.2) * Q (p.1 - 1, p.2) / Q p
lemma dbFragR_def (a Q : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    dbFragR a Q p = if p.1 = 0 then 0 else a (p.1 - 1, p.2) * Q (p.1 - 1, p.2) / Q p := rfl
@[simp, grind =] lemma dbFragR_succ_fst (a Q : ℕ × ℕ → ℝ) (r s : ℕ) :
    dbFragR a Q (r + 1, s) = a (r, s) * Q (r, s) / Q (r + 1, s) := by simp [dbFragR]

/-- Type II fragmentation rate uniquely determined by detailed balance from $\dot{a}$ and $Q$. -/
@[expose]
noncomputable def dbFragS (aDot Q : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.2 = 0 then 0 else aDot (p.1, p.2 - 1) * Q (p.1, p.2 - 1) / Q p
lemma dbFragS_def (aDot Q : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    dbFragS aDot Q p = if p.2 = 0 then 0 else aDot (p.1, p.2 - 1) * Q (p.1, p.2 - 1) / Q p := rfl
@[simp, grind =] lemma dbFragS_succ_snd (aDot Q : ℕ × ℕ → ℝ) (r s : ℕ) :
    dbFragS aDot Q (r, s + 1) = aDot (r, s) * Q (r, s) / Q (r, s + 1) := by simp [dbFragS]

/-- Pure-monomer initial cluster profile concentrating mass $\rho$ at $(1, 0)$ and $\sigma$ at
$(0, 1)$. -/
@[expose]
def monomerInit (ρ σ : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p = (1, 0) then ρ else if p = (0, 1) then σ else 0
lemma monomerInit_def (ρ σ : ℝ) (p : ℕ × ℕ) :
    monomerInit ρ σ p = if p = (1, 0) then ρ else if p = (0, 1) then σ else 0 := rfl
@[simp, grind =] lemma monomerInit_one_zero (ρ σ : ℝ) : monomerInit ρ σ (1, 0) = ρ := by
  simp [monomerInit]
@[simp, grind =] lemma monomerInit_zero_one (ρ σ : ℝ) : monomerInit ρ σ (0, 1) = σ := by
  simp [monomerInit]

private lemma hasIsotropicKinetics_powerCoag {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    HasIsotropicKinetics (powerCoag α) (powerCoag α) α 1 1 :=
  hasIsotropicKinetics_def.mpr ⟨hα0, hα1, zero_lt_one, zero_lt_one, fun _ _ ↦ by simp [powerCoag]⟩

private lemma satisfiesDetailedBalance_dbFrag {a aDot Q : ℕ × ℕ → ℝ}
    (hQpos : ∀ p ∈ Omega, 0 < Q p) (hQ10 : Q (1, 0) = 1) (hQ01 : Q (0, 1) = 1) :
    SatisfiesDetailedBalance a aDot (dbFragR a Q) (dbFragS aDot Q) Q :=
  satisfiesDetailedBalance_def.mpr ⟨hQpos, hQ10, hQ01, fun ⟨_, _⟩ _ ↦ by simp⟩

private lemma monomerInit_inXPlus_masses {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    InXPlus (monomerInit ρ σ) ∧
      typeIMass (monomerInit ρ σ) = ρ ∧ typeIIMass (monomerInit ρ σ) = σ := by
  have hsupp : ∀ w : ℕ × ℕ → ℝ, Summable (fun p : Omega ↦ w p.1 * monomerInit ρ σ p.1) := fun w ↦
    summable_of_ne_finset_zero (s := omegaSubFinset 1) fun p hp ↦ by
      have hgt : 1 < p.1.1 + p.1.2 := by have := mem_omegaSubFinset_iff.not.mp hp; omega
      have h10 : p.1 ≠ (1, 0) := fun h ↦ by rw [h] at hgt; omega
      have h01 : p.1 ≠ (0, 1) := fun h ↦ by rw [h] at hgt; omega
      simp [monomerInit, h10, h01]
  refine ⟨⟨fun _ _ ↦ by dsimp [monomerInit]; split_ifs; exacts [hρ, hσ, le_rfl],
      hsupp (fun p ↦ (p.1 : ℝ)), hsupp (fun p ↦ (p.2 : ℝ))⟩, ?_, ?_⟩
  · rw [typeIMass_def, tsum_eq_single ⟨(1, 0), one_zero_mem_Omega⟩]
    · simp [monomerInit]
    · intro p hp
      have h10 : p.1 ≠ (1, 0) := fun h ↦ hp (Subtype.ext h)
      by_cases h01 : p.1 = (0, 1) <;> simp [monomerInit, h10, h01]
  · rw [typeIIMass_def, tsum_eq_single ⟨(0, 1), zero_one_mem_Omega⟩]
    · simp [monomerInit]
    · intro p hp
      have h01 : p.1 ≠ (0, 1) := fun h ↦ hp (Subtype.ext h)
      by_cases h10 : p.1 = (1, 0) <;> simp [monomerInit, h10, h01]

/-- Concrete unconditional instantiation of `standardCoeff_mainTheorem` on `kelvinStandardQ` with
power-law coagulation `powerCoag α`, detailed-balance fragmentation rates, and monomer initial
profile `monomerInit ρ σ`. -/
theorem kelvinStandard_exists_longtime_solution {β lam mu v₁ v₂ α ρ σ : ℝ} {M : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : 0 < lam) (hmu : 0 < mu)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hM : 1 ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let Q := kelvinStandardQ β lam mu v₁ v₂ M
    let a := powerCoag α
    ∃ z w : ℝ,
      IsSteadyStateLimit Q ρ σ z w ∧
      ((typeIMass (equil Q z w) = ρ ∧ typeIIMass (equil Q z w) = σ) ∨
        (0 < ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w) ∧
          (ρ - typeIMass (equil Q z w)) /
              (ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w)) =
            (lam * z) ^ (1 / β) / ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β)) ∧
          ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β)) ^ β = 1)) ∧
      ∃ c : ℝ → ℕ × ℕ → ℝ,
        IsGlobalMildSolution a a (dbFragR a Q) (dbFragS a Q) (monomerInit ρ σ) c ∧
        (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
        Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) := by
  intro Q a
  have hStd := standardCoeffApplicable hβ0 hβ1 hlam hmu hv₁ hv₂ hM
    (qLow := fun _ ↦ 1) (fun _ _ _ ↦ zero_lt_one)
  have hDB := satisfiesDetailedBalance_dbFrag
    (a := a) (aDot := a) (hasGibbsFreeEnergyDecomp_def.mp hStd.1).1 hStd.2.1 hStd.2.2
  obtain ⟨hc0, hm1, hm2⟩ := monomerInit_inXPlus_masses hρ.le hσ.le
  obtain ⟨_, _, z, w, hLim, hDich, c, hSol, hPos, hH, _, _⟩ :=
    standardCoeff_mainTheorem hβ0 hβ1 hlam hmu hv₁ hv₂ hM (fun _ _ _ ↦ zero_lt_one)
      (hasIsotropicKinetics_powerCoag hα0 hα1) hDB hc0 (hm1.symm ▸ hρ) (hm2.symm ▸ hσ)
  rw [hm1, hm2] at hLim hDich
  refine ⟨z, w, hLim, ?_, c, hSol, hPos, hH⟩
  rcases hDich with hcons | ⟨hloss, _, hxi, hrate⟩
  · exact Or.inl hcons
  · exact Or.inr ⟨hloss, hxi, hrate⟩

/-- Concrete unconditional instantiation of `multiplicativeCoeff_longtimeMain` on
`multiplicativeQ lam mu v` with power-law coagulation `powerCoag α`, detailed-balance fragmentation
rates, and monomer initial profile `monomerInit ρ σ`. -/
theorem multiplicative_exists_longtime_solution {lam mu v α ρ σ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv : 0 < v)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let Q := multiplicativeQ lam mu v
    let a := powerCoag α
    ∃ z w : ℝ,
      IsSteadyStateLimit Q ρ σ z w ∧
      (typeIMass (equil Q z w) < ρ → z = 1 / lam) ∧
      (typeIIMass (equil Q z w) < σ → w = 1 / mu) ∧
      ∃ c : ℝ → ℕ × ℕ → ℝ,
        IsGlobalMildSolution a a (dbFragR a Q) (dbFragS a Q) (monomerInit ρ σ) c ∧
        (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
        Tendsto (fun t ↦ relEntropy (c t) (equil Q z w)) atTop (nhds 0) := by
  intro Q a
  obtain ⟨⟨h10, h01⟩, hRoot, _⟩ := multiplicativeCoeff hlam hmu hv
  have hDB := satisfiesDetailedBalance_dbFrag
    (a := a) (aDot := a) (hasRootBounds_def.mp hRoot).1 h10 h01
  obtain ⟨hc0, hm1, hm2⟩ := monomerInit_inXPlus_masses hρ.le hσ.le
  obtain ⟨_, _, z, w, hLim, hPin1, hPin2, c, hSol, hPos, hH, _, _⟩ :=
    multiplicativeCoeff_longtimeMain hlam hmu hv
      (hasIsotropicKinetics_powerCoag hα0 hα1) hDB hc0 (hm1.symm ▸ hρ) (hm2.symm ▸ hσ)
  rw [hm1, hm2] at hLim; rw [hm1] at hPin1; rw [hm2] at hPin2
  exact ⟨z, w, hLim, hPin1, hPin2, c, hSol, hPos, hH⟩

end Papers.arxiv_2609_29891
