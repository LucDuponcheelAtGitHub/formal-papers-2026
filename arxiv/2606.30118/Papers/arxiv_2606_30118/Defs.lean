module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping

/-!
# Problem Statement, Phase Profiles, Effective Horizons, and Stopping Rules

This module formalizes the foundational objects of `arXiv:2606.30118v2` (Sections 2–7 and
Appendix A):

1. **Cumulative decay coefficients and phase partitions**:
   - `cumDecay`: cumulative phase discount factor $\Gamma_s = \prod_{t=0}^{s-1} \gamma_t$ with
     $\Gamma_0 = 1$.
   - `cumPhaseLen`, `phaseInterval`, `stagePhase`, `stageDecay`, `decayedReward`: partition of a
     finite horizon $n = \sum_{s=0}^{S-1} n_s$ into $S$ consecutive phases
     $\mathcal{T}_s = [N_s, N_{s+1})$ and decayed observations $X_i = \Gamma_s Y_i$ for
     $i \in \mathcal{T}_s$.
2. **Canonical, general, DP, static-value, and infinite-horizon quantities**:
   - `canonicalDecayAvg` ($c_{\widetilde{\gamma}}$), `canonicalQuantileRate`
     ($x_{\widetilde{\gamma}} = a = 1 / c_{\widetilde{\gamma}}$), `canonicalEffectiveHorizon` ($B$),
     `canonicalThresholdBound` ($U_S(\widetilde{\gamma}) = R_q(\widetilde{\gamma}, S)$), and
     `asymptoticThresholdBound` ($U_\infty(\widetilde{\gamma})$).
   - `cumPhaseProp` ($\Lambda_s$), `normEffectiveHorizon` ($C_S$), `genEffectiveHorizon` ($B_G$),
     `genQuantileRate` ($\widetilde{a} = n / B_G$), `phaseWeightedAcceptProb` ($A_S(x)$), and
     `genThresholdBound` ($A_S(1 / C_S)$).
   - `dpAsymptoticBound` ($\frac{1}{1 + \widetilde{\gamma} - \widetilde{\gamma}^S}$),
     `staticValueRatioRate` ($r_{\widetilde{\gamma}, S}$), `staticValueUpperBound` ($Q(r)$),
     `infEffectiveHorizon` ($B_\infty$), `infDecayedReward`, and `infThresholdBound`
     ($\frac{1}{1 + \widetilde{\gamma}}$).
3. **Stopping rules, prophet benchmark, competitive ratio, survival integrals, and hard instances**:
   - `stoppedRewardAt`, `prophetMax`, `expectedStoppedReward`, `expectedProphetMax`,
     `competitiveRatio` (paired with Mathlib's `MeasureTheory.Filtration.natural` and
     `MeasureTheory.IsStoppingTime`).
   - `firstAcceptTime`, `thresholdAcceptEvent`, `thresholdStoppingTime`, `tieBreakAcceptEvent`,
     `staticValueStoppingTime` (Algorithm 1, Remark 2, Remark 3, and Appendix A.1).
   - `scaledCdf`, `effectiveHorizonMaxIntegral`, `decayedMaxIntegral`.
   - `infStoppedReward`, `expectedInfStoppedReward`, `infProphetSup`, `expectedInfProphetSup`,
     `infCompetitiveRatio`, `truncInfStoppingTime`, `infFirstAcceptTime`, `nonIdenticalProcess`.
   - `twoPointBaseReward`, `twoPointDecayedReward`, `IsTwoPointThresholdProcess`.

## Main declarations

- `Papers.arxiv_2606_30118.cumDecay`, `Papers.arxiv_2606_30118.cumPhaseLen`,
  `Papers.arxiv_2606_30118.phaseInterval`, `Papers.arxiv_2606_30118.stagePhase`,
  `Papers.arxiv_2606_30118.stageDecay`, `Papers.arxiv_2606_30118.decayedReward`.
- `Papers.arxiv_2606_30118.canonicalDecayAvg`,
  `Papers.arxiv_2606_30118.canonicalQuantileRate`,
  `Papers.arxiv_2606_30118.canonicalEffectiveHorizon`,
  `Papers.arxiv_2606_30118.canonicalThresholdBound`,
  `Papers.arxiv_2606_30118.asymptoticThresholdBound`.
- `Papers.arxiv_2606_30118.cumPhaseProp`, `Papers.arxiv_2606_30118.normEffectiveHorizon`,
  `Papers.arxiv_2606_30118.genEffectiveHorizon`, `Papers.arxiv_2606_30118.genQuantileRate`,
  `Papers.arxiv_2606_30118.phaseWeightedAcceptProb`,
  `Papers.arxiv_2606_30118.genThresholdBound`.
- `Papers.arxiv_2606_30118.dpAsymptoticBound`,
  `Papers.arxiv_2606_30118.staticValueRatioRate`,
  `Papers.arxiv_2606_30118.staticValueUpperBound`,
  `Papers.arxiv_2606_30118.infEffectiveHorizon`,
  `Papers.arxiv_2606_30118.infDecayedReward`,
  `Papers.arxiv_2606_30118.infThresholdBound`.
- `Papers.arxiv_2606_30118.stoppedRewardAt`, `Papers.arxiv_2606_30118.prophetMax`,
  `Papers.arxiv_2606_30118.expectedStoppedReward`,
  `Papers.arxiv_2606_30118.expectedProphetMax`,
  `Papers.arxiv_2606_30118.competitiveRatio`.
- `Papers.arxiv_2606_30118.firstAcceptTime`,
  `Papers.arxiv_2606_30118.thresholdAcceptEvent`,
  `Papers.arxiv_2606_30118.thresholdStoppingTime`,
  `Papers.arxiv_2606_30118.tieBreakAcceptEvent`.
- `Papers.arxiv_2606_30118.scaledCdf`,
  `Papers.arxiv_2606_30118.effectiveHorizonMaxIntegral`,
  `Papers.arxiv_2606_30118.decayedMaxIntegral`.
- `Papers.arxiv_2606_30118.staticValueStoppingTime`,
  `Papers.arxiv_2606_30118.infStoppedReward`,
  `Papers.arxiv_2606_30118.expectedInfStoppedReward`,
  `Papers.arxiv_2606_30118.infProphetSup`,
  `Papers.arxiv_2606_30118.expectedInfProphetSup`,
  `Papers.arxiv_2606_30118.infCompetitiveRatio`,
  `Papers.arxiv_2606_30118.truncInfStoppingTime`,
  `Papers.arxiv_2606_30118.infFirstAcceptTime`,
  `Papers.arxiv_2606_30118.nonIdenticalProcess`.
- `Papers.arxiv_2606_30118.twoPointBaseReward`,
  `Papers.arxiv_2606_30118.twoPointDecayedReward`,
  `Papers.arxiv_2606_30118.IsTwoPointThresholdProcess`.

## Source correspondence

- `problem.tex` (Section 2): `cumDecay`, `cumPhaseLen`, `phaseInterval`, `decayedReward`,
  `stoppedRewardAt`, `prophetMax`, `competitiveRatio`.
- `common_decay.tex` (Section 3) and `proof_upper.tex` (Appendix A.2): `canonicalDecayAvg`,
  `canonicalQuantileRate`, `canonicalThresholdBound`, `asymptoticThresholdBound`,
  `twoPointBaseReward`, `twoPointDecayedReward`, `IsTwoPointThresholdProcess`.
- `upper_bound_common_decay.tex` (Section 4): `canonicalEffectiveHorizon`, `thresholdStoppingTime`,
  `tieBreakAcceptEvent`, `scaledCdf`, `effectiveHorizonMaxIntegral`, `decayedMaxIntegral`.
- `DP.tex` (Section 5) and `comparision_value_quantile.tex` (Appendix A.1): `dpAsymptoticBound`,
  `staticValueRatioRate`, `staticValueUpperBound`, `staticValueStoppingTime`.
- `upper_bound.tex` (Section 6): `cumPhaseProp`, `normEffectiveHorizon`, `genEffectiveHorizon`,
  `genQuantileRate`, `phaseWeightedAcceptProb`, `genThresholdBound`.
- `infinite.tex` (Section 7), `classical_continuous_decay.tex` (Appendix A.8),
  `proof_S=n.tex` (Appendix A.9), and `proof_continuous_decay_lower.tex` (Appendix A.10):
  `infEffectiveHorizon`, `infDecayedReward`, `infThresholdBound`, `infStoppedReward`,
  `expectedInfStoppedReward`, `infProphetSup`, `expectedInfProphetSup`, `infCompetitiveRatio`,
  `truncInfStoppingTime`, `infFirstAcceptTime`, `nonIdenticalProcess`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Phase partitions and cumulative decay coefficients -/

/-- Cumulative decay factor $\Gamma_s = \prod_{t=0}^{s-1} \gamma_t$ prior to phase $s$ (0-indexed,
so $\Gamma_0 = 1$ corresponds to the unscaled first phase). -/
def cumDecay (γ : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∏ t ∈ Finset.range s, γ t

theorem cumDecay_def (γ : ℕ → ℝ) (s : ℕ) :
    cumDecay γ s = ∏ t ∈ Finset.range s, γ t :=
  rfl

@[simp]
theorem cumDecay_zero (γ : ℕ → ℝ) : cumDecay γ 0 = 1 := by
  simp [cumDecay]

@[simp]
theorem cumDecay_succ (γ : ℕ → ℝ) (s : ℕ) :
    cumDecay γ (s + 1) = cumDecay γ s * γ s := by
  simp [cumDecay, Finset.prod_range_succ]

@[simp]
theorem cumDecay_const (g : ℝ) (s : ℕ) :
    cumDecay (fun _ ↦ g) s = g ^ s := by
  simp [cumDecay]

/-- If all phase decay factors are nonnegative, then every cumulative decay coefficient is
nonnegative. -/
theorem cumDecay_nonneg {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t) (s : ℕ) :
    0 ≤ cumDecay γ s :=
  Finset.prod_nonneg fun t _ ↦ hγ t

/-- If all phase decay factors are strictly positive, then every cumulative decay coefficient is
strictly positive. -/
theorem cumDecay_pos {γ : ℕ → ℝ} (hγ : ∀ t, 0 < γ t) (s : ℕ) :
    0 < cumDecay γ s :=
  Finset.prod_pos fun t _ ↦ hγ t

/-- If all phase decay factors lie in $[0, 1]$, then every cumulative decay coefficient is at most
$1$. -/
theorem cumDecay_le_one {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (s : ℕ) :
    cumDecay γ s ≤ 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [cumDecay_succ]
    calc
      cumDecay γ s * γ s ≤ cumDecay γ s * 1 :=
        mul_le_mul_of_nonneg_left (hγ1 s) (cumDecay_nonneg hγ0 s)
      _ = cumDecay γ s := mul_one _
      _ ≤ 1 := ih

/-- If all phase decay factors lie in $[0, 1]$, then the cumulative decay coefficients are
non-increasing across phases. -/
theorem cumDecay_antitone {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) :
    Antitone (cumDecay γ) := by
  refine antitone_nat_of_succ_le fun s ↦ ?_
  rw [cumDecay_succ]
  exact mul_le_of_le_one_right (cumDecay_nonneg hγ0 s) (hγ1 s)

/-- Cumulative phase length $N_s = \sum_{t=0}^{s-1} n_t$ before phase $s$ (0-indexed, with
$N_0 = 0$ and total horizon $N_S = \sum_{t=0}^{S-1} n_t$). -/
def cumPhaseLen (n_s : ℕ → ℕ) (s : ℕ) : ℕ :=
  ∑ t ∈ Finset.range s, n_s t

theorem cumPhaseLen_def (n_s : ℕ → ℕ) (s : ℕ) :
    cumPhaseLen n_s s = ∑ t ∈ Finset.range s, n_s t :=
  rfl

@[simp]
theorem cumPhaseLen_zero (n_s : ℕ → ℕ) : cumPhaseLen n_s 0 = 0 := by
  simp [cumPhaseLen]

@[simp]
theorem cumPhaseLen_succ (n_s : ℕ → ℕ) (s : ℕ) :
    cumPhaseLen n_s (s + 1) = cumPhaseLen n_s s + n_s s := by
  simp [cumPhaseLen, Finset.sum_range_succ]

@[simp]
theorem cumPhaseLen_const (m s : ℕ) :
    cumPhaseLen (fun _ ↦ m) s = s * m := by
  simp [cumPhaseLen]

/-- Cumulative phase lengths are monotone in the phase index. -/
theorem cumPhaseLen_mono (n_s : ℕ → ℕ) : Monotone (cumPhaseLen n_s) :=
  monotone_nat_of_le_succ fun s ↦ by
    rw [cumPhaseLen_succ]
    exact Nat.le_add_right _ _

/-- If every phase has positive length, cumulative phase lengths are strictly increasing. -/
theorem cumPhaseLen_strictMono {n_s : ℕ → ℕ} (hn : ∀ s, 0 < n_s s) :
    StrictMono (cumPhaseLen n_s) :=
  strictMono_nat_of_lt_succ fun s ↦ by
    rw [cumPhaseLen_succ]
    exact Nat.lt_add_of_pos_right (hn s)

/-- The stage index set $\mathcal{T}_s = [N_s, N_{s+1})$ of phase $s$ (0-indexed). -/
def phaseInterval (n_s : ℕ → ℕ) (s : ℕ) : Finset ℕ :=
  Finset.Ico (cumPhaseLen n_s s) (cumPhaseLen n_s (s + 1))

theorem phaseInterval_def (n_s : ℕ → ℕ) (s : ℕ) :
    phaseInterval n_s s = Finset.Ico (cumPhaseLen n_s s) (cumPhaseLen n_s (s + 1)) :=
  rfl

@[simp]
theorem mem_phaseInterval {n_s : ℕ → ℕ} {s i : ℕ} :
    i ∈ phaseInterval n_s s ↔ cumPhaseLen n_s s ≤ i ∧ i < cumPhaseLen n_s (s + 1) :=
  Finset.mem_Ico

@[simp]
theorem card_phaseInterval (n_s : ℕ → ℕ) (s : ℕ) :
    (phaseInterval n_s s).card = n_s s := by
  simp [phaseInterval, cumPhaseLen_succ]

/-- Distinct phases have disjoint stage intervals. -/
theorem disjoint_phaseInterval (n_s : ℕ → ℕ) {s t : ℕ} (hst : s ≠ t) :
    Disjoint (phaseInterval n_s s) (phaseInterval n_s t) := by
  rw [Finset.disjoint_left]
  intro i his hit
  rw [mem_phaseInterval] at his hit
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hle : cumPhaseLen n_s (s + 1) ≤ cumPhaseLen n_s t :=
      cumPhaseLen_mono n_s (Nat.succ_le_of_lt hlt)
    omega
  · have hle : cumPhaseLen n_s (t + 1) ≤ cumPhaseLen n_s s :=
      cumPhaseLen_mono n_s (Nat.succ_le_of_lt hgt)
    omega

/-- The union of the first $S$ phase intervals partitions the horizon $[0, N_S)$. -/
theorem biUnion_phaseInterval (n_s : ℕ → ℕ) (S : ℕ) :
    (Finset.range S).biUnion (phaseInterval n_s) = Finset.range (cumPhaseLen n_s S) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext i
    simp only [Finset.mem_union, Finset.mem_range, mem_phaseInterval]
    have hle : cumPhaseLen n_s S ≤ cumPhaseLen n_s (S + 1) :=
      cumPhaseLen_mono n_s (Nat.le_succ S)
    omega

/-- Phase index $s \in \{0, \dots, S-1\}$ containing stage $i$: counts the number of phases
$t < S$ whose right endpoint $N_{t+1}$ is at most $i$. -/
def stagePhase (n_s : ℕ → ℕ) (S i : ℕ) : ℕ :=
  ((Finset.range S).filter (fun t ↦ cumPhaseLen n_s (t + 1) ≤ i)).card

theorem stagePhase_def (n_s : ℕ → ℕ) (S i : ℕ) :
    stagePhase n_s S i = ((Finset.range S).filter (fun t ↦ cumPhaseLen n_s (t + 1) ≤ i)).card :=
  rfl

/-- For any stage $i$ belonging to phase interval $\mathcal{T}_s$ with $s < S$, `stagePhase`
identifies the phase index as $s$. -/
theorem stagePhase_of_mem_phaseInterval {n_s : ℕ → ℕ} {S s i : ℕ}
    (hi : i ∈ phaseInterval n_s s) (hs : s < S) :
    stagePhase n_s S i = s := by
  rw [mem_phaseInterval] at hi
  have hfilter :
      (Finset.range S).filter (fun t ↦ cumPhaseLen n_s (t + 1) ≤ i) = Finset.range s := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hle⟩
      by_contra hnot
      have hst : s + 1 ≤ t + 1 := by omega
      have hmono : cumPhaseLen n_s (s + 1) ≤ cumPhaseLen n_s (t + 1) :=
        cumPhaseLen_mono n_s hst
      omega
    · intro hts
      refine ⟨Nat.lt_trans hts hs, ?_⟩
      exact le_trans (cumPhaseLen_mono n_s (Nat.succ_le_of_lt hts)) hi.1
  rw [stagePhase, hfilter, Finset.card_range]

/-- Cumulative decay coefficient $\Gamma_s$ acting on stage $i \in \mathcal{T}_s$. -/
def stageDecay (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S i : ℕ) : ℝ :=
  cumDecay γ (stagePhase n_s S i)

theorem stageDecay_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S i : ℕ) :
    stageDecay γ n_s S i = cumDecay γ (stagePhase n_s S i) :=
  rfl

/-- On phase interval $\mathcal{T}_s$ ($s < S$), the stage decay equals $\Gamma_s$. -/
theorem stageDecay_of_mem_phaseInterval {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S s i : ℕ}
    (hi : i ∈ phaseInterval n_s s) (hs : s < S) :
    stageDecay γ n_s S i = cumDecay γ s := by
  simp [stageDecay, stagePhase_of_mem_phaseInterval hi hs]

/-- Decayed reward observation $X_i(\omega) = \Gamma_s Y_i(\omega)$ for stage $i \in \mathcal{T}_s$
from base reward sequence $Y$. -/
def decayedReward {Ω : Type*} (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  stageDecay γ n_s S i * Y i ω

theorem decayedReward_def {Ω : Type*} (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) :
    decayedReward γ n_s S Y i ω = stageDecay γ n_s S i * Y i ω :=
  rfl

/-- On phase interval $\mathcal{T}_s$ ($s < S$), the decayed reward equals
$\Gamma_s Y_i(\omega)$. -/
theorem decayedReward_of_mem_phaseInterval {Ω : Type*} (γ : ℕ → ℝ) {n_s : ℕ → ℕ} {S s i : ℕ}
    (Y : ℕ → Ω → ℝ) (ω : Ω) (hi : i ∈ phaseInterval n_s s) (hs : s < S) :
    decayedReward γ n_s S Y i ω = cumDecay γ s * Y i ω := by
  simp [decayedReward, stageDecay_of_mem_phaseInterval hi hs]

/-! ### Canonical and general effective-horizon quantities -/

/-- Average decay weight $c_{\widetilde{\gamma}}$ in the canonical common-decay, equal-length
model (`common_decay.tex`, Eq. (51)). -/
noncomputable def canonicalDecayAvg (g : ℝ) (S : ℕ) : ℝ :=
  (∑ s ∈ Finset.range S, g ^ s) / (S : ℝ)

theorem canonicalDecayAvg_def (g : ℝ) (S : ℕ) :
    canonicalDecayAvg g S = (∑ s ∈ Finset.range S, g ^ s) / (S : ℝ) :=
  rfl

/-- Closed-form geometric-series formula for $c_{\widetilde{\gamma}}$ when
$\widetilde{\gamma} \ne 1$. -/
theorem canonicalDecayAvg_eq_of_ne_one {g : ℝ} (hg : g ≠ 1) (S : ℕ) :
    canonicalDecayAvg g S = (1 - g ^ S) / ((S : ℝ) * (1 - g)) := by
  have hg1 : g - 1 ≠ 0 := sub_ne_zero.mpr hg
  have hg2 : 1 - g ≠ 0 := sub_ne_zero.mpr hg.symm
  rw [canonicalDecayAvg, geom_sum_eq hg, div_div]
  by_cases hS : (S : ℝ) = 0
  · simp [hS]
  · rw [div_eq_div_iff (mul_ne_zero hg1 hS) (mul_ne_zero hS hg2)]
    ring

@[simp]
theorem canonicalDecayAvg_one {S : ℕ} (hS : 0 < S) :
    canonicalDecayAvg 1 S = 1 := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  rw [canonicalDecayAvg]
  simp [hSr]

/-- For $S \ge 1$ and $\widetilde{\gamma} \ge 0$, the average decay weight
$c_{\widetilde{\gamma}}$ is strictly positive. -/
theorem canonicalDecayAvg_pos {g : ℝ} (hg : 0 ≤ g) {S : ℕ} (hS : 0 < S) :
    0 < canonicalDecayAvg g S := by
  rw [canonicalDecayAvg]
  refine div_pos ?_ (Nat.cast_pos.mpr hS)
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS) with ⟨S', rfl⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  have hsum : 0 ≤ ∑ k ∈ Finset.range S', g ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg hg _
  linarith

/-- For $S \ge 1$ and $\widetilde{\gamma} \in [0, 1]$, the average decay weight satisfies
$c_{\widetilde{\gamma}} \le 1$. -/
theorem canonicalDecayAvg_le_one {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) :
    canonicalDecayAvg g S ≤ 1 := by
  rw [canonicalDecayAvg, div_le_iff₀ (Nat.cast_pos.mpr hS)]
  calc
    ∑ s ∈ Finset.range S, g ^ s ≤ ∑ _s ∈ Finset.range S, (1 : ℝ) :=
      Finset.sum_le_sum fun s _ ↦ pow_le_one₀ hg0 hg1
    _ = 1 * (S : ℝ) := by simp

/-- Canonical acceptance quantile scale $x_{\widetilde{\gamma}} = a = 1 / c_{\widetilde{\gamma}}$
in the common-decay, equal-length model (`common_decay.tex`, Eq. (118);
`upper_bound_common_decay.tex`, Eq. (216)). -/
noncomputable def canonicalQuantileRate (g : ℝ) (S : ℕ) : ℝ :=
  (canonicalDecayAvg g S)⁻¹

theorem canonicalQuantileRate_def (g : ℝ) (S : ℕ) :
    canonicalQuantileRate g S = (canonicalDecayAvg g S)⁻¹ :=
  rfl

/-- Closed-form expression for the canonical quantile rate $x_{\widetilde{\gamma}}$ when
$\widetilde{\gamma} \ne 1$. -/
theorem canonicalQuantileRate_eq_of_ne_one {g : ℝ} (hg : g ≠ 1) (S : ℕ) :
    canonicalQuantileRate g S = (S : ℝ) * (1 - g) / (1 - g ^ S) := by
  rw [canonicalQuantileRate, canonicalDecayAvg_eq_of_ne_one hg, inv_div]

@[simp]
theorem canonicalQuantileRate_one {S : ℕ} (hS : 0 < S) :
    canonicalQuantileRate 1 S = 1 := by
  rw [canonicalQuantileRate, canonicalDecayAvg_one hS, inv_one]

/-- For $S \ge 1$ and $\widetilde{\gamma} \ge 0$, the canonical quantile rate
$x_{\widetilde{\gamma}}$ is strictly positive. -/
theorem canonicalQuantileRate_pos {g : ℝ} (hg : 0 ≤ g) {S : ℕ} (hS : 0 < S) :
    0 < canonicalQuantileRate g S :=
  inv_pos.mpr (canonicalDecayAvg_pos hg hS)

/-- Effective horizon $B = \sum_{s=0}^{S-1} \widetilde{\gamma}^s m$ for $S$ equal-length phases of
length $m = n / S$ (`upper_bound_common_decay.tex`, Eq. (7)). -/
def canonicalEffectiveHorizon (g : ℝ) (S m : ℕ) : ℝ :=
  ∑ s ∈ Finset.range S, g ^ s * (m : ℝ)

theorem canonicalEffectiveHorizon_def (g : ℝ) (S m : ℕ) :
    canonicalEffectiveHorizon g S m = ∑ s ∈ Finset.range S, g ^ s * (m : ℝ) :=
  rfl

/-- The canonical effective horizon equals $(S m) c_{\widetilde{\gamma}}$. -/
theorem canonicalEffectiveHorizon_eq_mul_canonicalDecayAvg (g : ℝ) {S : ℕ} (hS : 0 < S) (m : ℕ) :
    canonicalEffectiveHorizon g S m = ((S * m : ℕ) : ℝ) * canonicalDecayAvg g S := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  rw [canonicalEffectiveHorizon, canonicalDecayAvg, ← Finset.sum_mul, Nat.cast_mul]
  field_simp

/-- Tight asymptotic competitive-ratio bound $U_S(\widetilde{\gamma}) = R_q(\widetilde{\gamma}, S)$
for single-quantile threshold policies in the canonical common-decay, equal-length model
(`common_decay.tex`, Theorem 1 / Corollary 2; `upper_bound_common_decay.tex`, Theorem 4). -/
noncomputable def canonicalThresholdBound (g : ℝ) (S : ℕ) : ℝ :=
  if g = 1 then
    1 - Real.exp (-1)
  else
    let r := (1 - g) / (1 - g ^ S)
    (1 - g ^ S * Real.exp (-(S : ℝ) * r)) * (1 - Real.exp (-r)) /
      (1 - g * Real.exp (-r))

theorem canonicalThresholdBound_def (g : ℝ) (S : ℕ) :
    canonicalThresholdBound g S =
      if g = 1 then
        1 - Real.exp (-1)
      else
        let r := (1 - g) / (1 - g ^ S)
        (1 - g ^ S * Real.exp (-(S : ℝ) * r)) * (1 - Real.exp (-r)) /
          (1 - g * Real.exp (-r)) :=
  rfl

@[simp]
theorem canonicalThresholdBound_one (S : ℕ) :
    canonicalThresholdBound 1 S = 1 - Real.exp (-1) := by
  simp [canonicalThresholdBound]

/-- Explicit form of `canonicalThresholdBound` for $\widetilde{\gamma} \ne 1$. -/
theorem canonicalThresholdBound_of_ne_one {g : ℝ} (hg : g ≠ 1) (S : ℕ) :
    canonicalThresholdBound g S =
      (1 - g ^ S * Real.exp (-(S : ℝ) * ((1 - g) / (1 - g ^ S)))) *
        (1 - Real.exp (-((1 - g) / (1 - g ^ S)))) /
        (1 - g * Real.exp (-((1 - g) / (1 - g ^ S)))) := by
  simp [canonicalThresholdBound, hg]

/-- Limiting infinite-phase threshold bound $U_\infty(\widetilde{\gamma})$ as $S \to \infty$
(`common_decay.tex`, Corollary 2, Eq. (199)). -/
noncomputable def asymptoticThresholdBound (g : ℝ) : ℝ :=
  (1 - Real.exp (-(1 - g))) / (1 - g * Real.exp (-(1 - g)))

theorem asymptoticThresholdBound_def (g : ℝ) :
    asymptoticThresholdBound g =
      (1 - Real.exp (-(1 - g))) / (1 - g * Real.exp (-(1 - g))) :=
  rfl

/-- Cumulative phase proportion $\Lambda_s = \sum_{t=0}^{s-1} \lambda_t$ prior to phase $s$
(0-indexed, so $\Lambda_0 = 0$; `upper_bound.tex`, Eq. (32)). -/
def cumPhaseProp (lam : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ Finset.range s, lam t

theorem cumPhaseProp_def (lam : ℕ → ℝ) (s : ℕ) :
    cumPhaseProp lam s = ∑ t ∈ Finset.range s, lam t :=
  rfl

@[simp]
theorem cumPhaseProp_zero (lam : ℕ → ℝ) : cumPhaseProp lam 0 = 0 := by
  simp [cumPhaseProp]

@[simp]
theorem cumPhaseProp_succ (lam : ℕ → ℝ) (s : ℕ) :
    cumPhaseProp lam (s + 1) = cumPhaseProp lam s + lam s := by
  simp [cumPhaseProp, Finset.sum_range_succ]

@[simp]
theorem cumPhaseProp_const (c : ℝ) (s : ℕ) :
    cumPhaseProp (fun _ ↦ c) s = (s : ℝ) * c := by
  simp [cumPhaseProp]

/-- Normalized effective horizon $C_S = \sum_{s=0}^{S-1} \Gamma_s \lambda_s$ for a general phase
profile (`upper_bound.tex`, Eq. (34)). -/
def normEffectiveHorizon (γ lam : ℕ → ℝ) (S : ℕ) : ℝ :=
  ∑ s ∈ Finset.range S, cumDecay γ s * lam s

theorem normEffectiveHorizon_def (γ lam : ℕ → ℝ) (S : ℕ) :
    normEffectiveHorizon γ lam S = ∑ s ∈ Finset.range S, cumDecay γ s * lam s :=
  rfl

@[simp]
theorem normEffectiveHorizon_canonical (g : ℝ) (S : ℕ) :
    normEffectiveHorizon (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S = canonicalDecayAvg g S := by
  simp [normEffectiveHorizon, canonicalDecayAvg, div_eq_mul_inv, Finset.sum_mul]

/-- If $S \ge 1$, decay factors are nonnegative, and phase proportions are positive, then the
normalized effective horizon $C_S$ is strictly positive. -/
theorem normEffectiveHorizon_pos {γ lam : ℕ → ℝ} {S : ℕ} (hS : 0 < S)
    (hγ : ∀ t, 0 ≤ γ t) (hlam : ∀ s < S, 0 < lam s) :
    0 < normEffectiveHorizon γ lam S := by
  rw [normEffectiveHorizon]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS) with ⟨S', rfl⟩
  rw [Finset.sum_range_succ']
  simp only [cumDecay_zero, one_mul]
  have h0 : 0 < lam 0 := hlam 0 (Nat.succ_pos S')
  have hrest : 0 ≤ ∑ k ∈ Finset.range S', cumDecay γ (k + 1) * lam (k + 1) :=
    Finset.sum_nonneg fun k hk ↦
      mul_nonneg (cumDecay_nonneg hγ _)
        (le_of_lt (hlam (k + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hk))))
  linarith

/-- Effective horizon $B_G = \sum_{s=0}^{S-1} \Gamma_s n_s$ for general decay factors and phase
lengths (`upper_bound.tex`, Eq. (38); `proof_dis.tex`, Eq. (8)). -/
def genEffectiveHorizon (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) : ℝ :=
  ∑ s ∈ Finset.range S, cumDecay γ s * (n_s s : ℝ)

theorem genEffectiveHorizon_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    genEffectiveHorizon γ n_s S = ∑ s ∈ Finset.range S, cumDecay γ s * (n_s s : ℝ) :=
  rfl

@[simp]
theorem genEffectiveHorizon_canonical (g : ℝ) (S m : ℕ) :
    genEffectiveHorizon (fun _ ↦ g) (fun _ ↦ m) S = canonicalEffectiveHorizon g S m := by
  simp [genEffectiveHorizon, canonicalEffectiveHorizon]

/-- Generalized acceptance quantile rate $\widetilde{a} = n / B_G$
(`upper_bound.tex`, Eq. (109)). -/
noncomputable def genQuantileRate (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) : ℝ :=
  (cumPhaseLen n_s S : ℝ) / genEffectiveHorizon γ n_s S

theorem genQuantileRate_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    genQuantileRate γ n_s S = (cumPhaseLen n_s S : ℝ) / genEffectiveHorizon γ n_s S :=
  rfl

/-- Phase-weighted asymptotic acceptance reward functional
$A_S(x) = \sum_{s=0}^{S-1} \Gamma_s \exp(-x \Lambda_s)(1 - \exp(-x \lambda_s))$
(`proof_upper_final.tex`, Eq. (310); `common_decay.tex`, Eq. (91)). -/
noncomputable def phaseWeightedAcceptProb (γ lam : ℕ → ℝ) (S : ℕ) (x : ℝ) : ℝ :=
  ∑ s ∈ Finset.range S,
    cumDecay γ s * Real.exp (-x * cumPhaseProp lam s) * (1 - Real.exp (-x * lam s))

theorem phaseWeightedAcceptProb_def (γ lam : ℕ → ℝ) (S : ℕ) (x : ℝ) :
    phaseWeightedAcceptProb γ lam S x =
      ∑ s ∈ Finset.range S,
        cumDecay γ s * Real.exp (-x * cumPhaseProp lam s) * (1 - Real.exp (-x * lam s)) :=
  rfl

@[simp]
theorem phaseWeightedAcceptProb_zero (γ lam : ℕ → ℝ) (S : ℕ) :
    phaseWeightedAcceptProb γ lam S 0 = 0 := by
  simp [phaseWeightedAcceptProb]

/-- Tight asymptotic competitive-ratio bound
$\sum_{s=0}^{S-1} \Gamma_s \exp(-\Lambda_s / C_S)(1 - \exp(-\lambda_s / C_S))$ for general decay
factors and phase proportions (`upper_bound.tex`, Theorems 6 and 7). -/
noncomputable def genThresholdBound (γ lam : ℕ → ℝ) (S : ℕ) : ℝ :=
  phaseWeightedAcceptProb γ lam S (normEffectiveHorizon γ lam S)⁻¹

theorem genThresholdBound_def (γ lam : ℕ → ℝ) (S : ℕ) :
    genThresholdBound γ lam S =
      phaseWeightedAcceptProb γ lam S (normEffectiveHorizon γ lam S)⁻¹ :=
  rfl

/-- Worst-case asymptotic dynamic-programming competitive ratio
$\frac{1}{1 + \widetilde{\gamma} - \widetilde{\gamma}^S}$ in the canonical common-decay,
equal-length model (`proof_DP.tex`, Eq. (171)). -/
noncomputable def dpAsymptoticBound (g : ℝ) (S : ℕ) : ℝ :=
  (1 + g - g ^ S)⁻¹

theorem dpAsymptoticBound_def (g : ℝ) (S : ℕ) :
    dpAsymptoticBound g S = (1 + g - g ^ S)⁻¹ :=
  rfl

/-- Ratio parameter $r_{\widetilde{\gamma}, S}$ in the separation between static-value and
single-quantile thresholds (`comparision_value_quantile.tex`, Eq. (22)). -/
noncomputable def staticValueRatioRate (g : ℝ) (S : ℕ) : ℝ :=
  (1 - g) / (1 - g ^ S)

theorem staticValueRatioRate_def (g : ℝ) (S : ℕ) :
    staticValueRatioRate g S = (1 - g) / (1 - g ^ S) :=
  rfl

/-- Intermediate upper bound $Q(r) = \frac{1 - e^{-r}}{1 - (1 - r) e^{-r}}$ on the competitive
ratio of static-value threshold policies (`comparision_value_quantile.tex`, Eq. (356)). -/
noncomputable def staticValueUpperBound (r : ℝ) : ℝ :=
  (1 - Real.exp (-r)) / (1 - (1 - r) * Real.exp (-r))

theorem staticValueUpperBound_def (r : ℝ) :
    staticValueUpperBound r = (1 - Real.exp (-r)) / (1 - (1 - r) * Real.exp (-r)) :=
  rfl

/-- Infinite-horizon continuous-decay effective horizon
$B_\infty(\widetilde{\gamma}) = \frac{1}{1 - \widetilde{\gamma}}$ (`infinite.tex`, Eq. (81)). -/
noncomputable def infEffectiveHorizon (g : ℝ) : ℝ :=
  (1 - g)⁻¹

theorem infEffectiveHorizon_def (g : ℝ) :
    infEffectiveHorizon g = (1 - g)⁻¹ :=
  rfl

/-- Infinite-horizon continuously decayed observation
$X_i(\omega) = \widetilde{\gamma}^i Y_i(\omega)$ (`infinite.tex`, Eq. (17)). -/
def infDecayedReward {Ω : Type*} (g : ℝ) (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  g ^ i * Y i ω

theorem infDecayedReward_def {Ω : Type*} (g : ℝ) (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    infDecayedReward g Y i ω = g ^ i * Y i ω :=
  rfl

/-- Optimal competitive ratio $\frac{1}{1 + \widetilde{\gamma}}$ in the infinite-horizon
continuous-decay regime (`infinite.tex`, Theorems 8 and 9). -/
noncomputable def infThresholdBound (g : ℝ) : ℝ :=
  (1 + g)⁻¹

theorem infThresholdBound_def (g : ℝ) :
    infThresholdBound g = (1 + g)⁻¹ :=
  rfl

/-! ### Stopping rules, prophet benchmark, and competitive ratio -/

/-- Reward collected by a stopping rule $\tau : \Omega \to \mathbb{N}$ over finite horizon $n$:
equals $X_{\tau(\omega)}(\omega)$ if $\tau(\omega) < n$ and $0$ if $\tau(\omega) \ge n$
(`problem.tex`, paragraph "Stopping rule"). -/
def stoppedRewardAt {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) (ω : Ω) : ℝ :=
  if τ ω < n then X (τ ω) ω else 0

theorem stoppedRewardAt_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) (ω : Ω) :
    stoppedRewardAt X n τ ω = if τ ω < n then X (τ ω) ω else 0 :=
  rfl

/-- Decomposition of the stopped reward into stage-wise acceptance indicators
$X_{\tau(\omega)}(\omega) = \sum_{i=0}^{n-1} X_i(\omega) \mathbf{1}\{\tau(\omega) = i\}$
(`problem.tex`, Eq. (54)). -/
theorem stoppedRewardAt_eq_sum_indicator {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ)
    (ω : Ω) :
    stoppedRewardAt X n τ ω =
      ∑ i ∈ Finset.range n, ({ω' : Ω | τ ω' = i}.indicator (X i)) ω := by
  rw [stoppedRewardAt]
  split_ifs with hlt
  · symm
    rw [Finset.sum_eq_single (τ ω)]
    · simp [Set.indicator_of_mem]
    · intro i _ hne
      have hnotMem : ω ∉ {ω' : Ω | τ ω' = i} := by
        intro h
        exact hne (Set.mem_ofPred_eq.mp h).symm
      exact Set.indicator_of_notMem hnotMem _
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hlt))
  · symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hnotMem : ω ∉ {ω' : Ω | τ ω' = i} := by
      intro h
      have heq : τ ω = i := Set.mem_ofPred_eq.mp h
      omega
    exact Set.indicator_of_notMem hnotMem _

/-- Offline prophet maximum $\max_{0 \le i < n} \max(0, X_i(\omega))$ over finite horizon $n$
(`problem.tex`, paragraph "Prophet benchmark and competitive ratio"). -/
def prophetMax {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range n).fold max 0 (fun i ↦ X i ω)

theorem prophetMax_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prophetMax X n ω = (Finset.range n).fold max 0 (fun i ↦ X i ω) :=
  rfl

@[simp]
theorem prophetMax_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    prophetMax X 0 ω = 0 := by
  simp [prophetMax]

@[simp]
theorem prophetMax_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    prophetMax X (n + 1) ω = max (prophetMax X n ω) (X n ω) := by
  rw [prophetMax, Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self,
    max_comm]
  rfl

/-- The offline prophet maximum is always nonnegative. -/
theorem prophetMax_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ prophetMax X n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prophetMax_succ]
    exact le_max_of_le_left ih

/-- The offline prophet maximum dominates every stage reward $X_i(\omega)$ for $i < n$. -/
theorem le_prophetMax {Ω : Type*} (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) (ω : Ω) :
    X i ω ≤ prophetMax X n ω := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prophetMax_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact le_max_of_le_left (ih hlt)
    · exact le_max_right _ _

/-- Every stopping rule collects at most the prophet's offline maximum reward. -/
theorem stoppedRewardAt_le_prophetMax {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ)
    (ω : Ω) :
    stoppedRewardAt X n τ ω ≤ prophetMax X n ω := by
  rw [stoppedRewardAt]
  split_ifs with hlt
  · exact le_prophetMax X hlt ω
  · exact prophetMax_nonneg X n ω

/-- Expected reward $\mathbb{E}[X_\tau]$ of a stopping policy $\tau$ over horizon $n$
(`problem.tex`, Eq. (54)). -/
noncomputable def expectedStoppedReward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) : ℝ :=
  ∫ ω, stoppedRewardAt X n τ ω ∂μ

theorem expectedStoppedReward_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) :
    expectedStoppedReward μ X n τ = ∫ ω, stoppedRewardAt X n τ ω ∂μ :=
  rfl

/-- Expected offline maximum $\mathbb{E}[\max_{i < n} X_i]$ of the prophet over horizon $n$
(`problem.tex`, Eq. (60)). -/
noncomputable def expectedProphetMax {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, prophetMax X n ω ∂μ

theorem expectedProphetMax_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    expectedProphetMax μ X n = ∫ ω, prophetMax X n ω ∂μ :=
  rfl

/-- Competitive ratio of a stopping rule $\tau$ over finite horizon $n$
(`problem.tex`, Eq. (65)). -/
noncomputable def competitiveRatio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) : ℝ :=
  expectedStoppedReward μ X n τ / expectedProphetMax μ X n

theorem competitiveRatio_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) :
    competitiveRatio μ X n τ = expectedStoppedReward μ X n τ / expectedProphetMax μ X n :=
  rfl

/-- First acceptance time $\tau(\omega) = \min\{i < n : \omega \in A_i\}$ with default value $n$
(representing no acceptance within horizon $n$). -/
noncomputable def firstAcceptTime {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℕ :=
  by
    classical
    exact ((List.range n).find? (fun i ↦ decide (ω ∈ A i))).getD n

theorem firstAcceptTime_def {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    firstAcceptTime A n ω =
      by
        classical
        exact ((List.range n).find? (fun i ↦ decide (ω ∈ A i))).getD n :=
  rfl

/-- The first acceptance time over horizon $n$ is at most $n$. -/
theorem firstAcceptTime_le {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    firstAcceptTime A n ω ≤ n := by
  classical
  rw [firstAcceptTime]
  cases h : (List.range n).find? (fun i ↦ decide (ω ∈ A i)) with
  | none => simp
  | some i =>
    have hi : i ∈ List.range n := List.mem_of_find?_eq_some h
    exact le_of_lt (List.mem_range.mp hi)

/-- Stage-$i$ strict threshold acceptance event $\{X_i > \alpha_i\}$
(`upper_bound_common_decay.tex`, Algorithm 1). -/
def thresholdAcceptEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℕ → ℝ) (i : ℕ) : Set Ω :=
  {ω | α i < X i ω}

theorem thresholdAcceptEvent_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℕ → ℝ) (i : ℕ) :
    thresholdAcceptEvent X α i = {ω | α i < X i ω} :=
  rfl

/-- Threshold stopping rule $\tau(\omega) = \min\{i < n : X_i(\omega) > \alpha_i\}$ of Algorithm 1
(`upper_bound_common_decay.tex`, `alg:phase-threshold`). -/
noncomputable def thresholdStoppingTime {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℕ → ℝ) (n : ℕ)
    (ω : Ω) : ℕ :=
  firstAcceptTime (thresholdAcceptEvent X α) n ω

theorem thresholdStoppingTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    thresholdStoppingTime X α n ω = firstAcceptTime (thresholdAcceptEvent X α) n ω :=
  rfl

/-- Stage-$i$ randomized tie-breaking acceptance event
$A_i = \{X_i > \alpha_i\} \cup \{X_i = \alpha_i,\; U_i \le \theta_i\}$ for atomic base
distributions (`upper_bound_common_decay.tex`, Remark 3; `proof_lower.tex`, Remark 5). -/
def tieBreakAcceptEvent {Ω : Type*} (X U : ℕ → Ω → ℝ) (α θ : ℕ → ℝ) (i : ℕ) : Set Ω :=
  {ω | α i < X i ω} ∪ ({ω | X i ω = α i} ∩ {ω | U i ω ≤ θ i})

theorem tieBreakAcceptEvent_def {Ω : Type*} (X U : ℕ → Ω → ℝ) (α θ : ℕ → ℝ) (i : ℕ) :
    tieBreakAcceptEvent X U α θ i =
      {ω | α i < X i ω} ∪ ({ω | X i ω = α i} ∩ {ω | U i ω ≤ θ i}) :=
  rfl

/-! ### Scaled CDF and survival-function integrals for expected maxima -/

/-- Rescaled cumulative distribution function $z \mapsto F(z / w)$ with the paper's explicit
convention $F(z / 0) := 1$ for $w = 0$ (`upper_bound_common_decay.tex`, Lemma 3;
`proof_dis.tex`, Lemma 14). -/
noncomputable def scaledCdf (F : ℝ → ℝ) (w z : ℝ) : ℝ :=
  if w = 0 then 1 else F (z / w)

theorem scaledCdf_def (F : ℝ → ℝ) (w z : ℝ) :
    scaledCdf F w z = if w = 0 then 1 else F (z / w) :=
  rfl

@[simp]
theorem scaledCdf_zero (F : ℝ → ℝ) (z : ℝ) : scaledCdf F 0 z = 1 := by
  simp [scaledCdf]

@[simp]
theorem scaledCdf_one (F : ℝ → ℝ) (z : ℝ) : scaledCdf F 1 z = F z := by
  simp [scaledCdf]

/-- For nonzero decay factor $w$, `scaledCdf F w z` evaluates to $F(z / w)$. -/
theorem scaledCdf_of_ne_zero (F : ℝ → ℝ) {w : ℝ} (hw : w ≠ 0) (z : ℝ) :
    scaledCdf F w z = F (z / w) := by
  simp [scaledCdf, hw]

/-- Effective-horizon expected maximum survival integral
$\int_0^\infty (1 - F(z)^B)\,dz$ (`upper_bound_common_decay.tex`, Eq. (38);
`proof_dis.tex`, Eq. (20)). -/
noncomputable def effectiveHorizonMaxIntegral (F : ℝ → ℝ) (B : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (1 - F z ^ B)

theorem effectiveHorizonMaxIntegral_def (F : ℝ → ℝ) (B : ℝ) :
    effectiveHorizonMaxIntegral F B = ∫ z in Ioi (0 : ℝ), (1 - F z ^ B) :=
  rfl

/-- Decayed multistage expected maximum survival integral
$\int_0^\infty \bigl(1 - \prod_{s=0}^{S-1} F(z / \Gamma_s)^{n_s}\bigr)\,dz$
(`upper_bound_common_decay.tex`, Eq. (38); `proof_dis.tex`, Eq. (20)). -/
noncomputable def decayedMaxIntegral (F : ℝ → ℝ) (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (1 - ∏ s ∈ Finset.range S, scaledCdf F (cumDecay γ s) z ^ (n_s s))

theorem decayedMaxIntegral_def (F : ℝ → ℝ) (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    decayedMaxIntegral F γ n_s S =
      ∫ z in Ioi (0 : ℝ), (1 - ∏ s ∈ Finset.range S, scaledCdf F (cumDecay γ s) z ^ (n_s s)) :=
  rfl

/-! ### First-acceptance API, static-value rules, and infinite-horizon stopping carriers -/

/-- If $\mathrm{firstAcceptTime}\ A\ n\ \omega < n$, then $\omega$ belongs to the accepted event at
that stage. -/
theorem mem_of_firstAcceptTime_lt {Ω : Type*} (A : ℕ → Set Ω) {n : ℕ} {ω : Ω}
    (hlt : firstAcceptTime A n ω < n) :
    ω ∈ A (firstAcceptTime A n ω) := by
  classical
  rw [firstAcceptTime_def] at hlt ⊢
  cases h : (List.range n).find? (fun i ↦ decide (ω ∈ A i)) with
  | none =>
    rw [h, Option.getD_none] at hlt
    exact (lt_irrefl n hlt).elim
  | some i =>
    simp only [Option.getD_some]
    rw [List.find?_eq_some_iff_append] at h
    exact of_decide_eq_true h.1

/-- If $i < \mathrm{firstAcceptTime}\ A\ n\ \omega$ and $i < n$, then $\omega \notin A_i$. -/
theorem notMem_of_lt_firstAcceptTime {Ω : Type*} (A : ℕ → Set Ω) {n i : ℕ} {ω : Ω}
    (hi : i < n) (hlt : i < firstAcceptTime A n ω) :
    ω ∉ A i := by
  classical
  rw [firstAcceptTime_def] at hlt
  cases h : (List.range n).find? (fun k ↦ decide (ω ∈ A k)) with
  | none =>
    have hall := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    simpa using hall
  | some k =>
    rw [h, Option.getD_some] at hlt
    rw [List.find?_eq_some_iff_append] at h
    rcases h with ⟨_, as, bs, hrng, hbefore⟩
    have hk_lt_n : k < n := List.mem_range.mp (by simp [hrng])
    have hlen_as : as.length = k := by
      have hidx : (List.range n)[as.length]? = some k := by
        rw [hrng, List.getElem?_append_right (le_refl _)]; simp
      rw [List.getElem?_range (by
        have : as.length < (List.range n).length := by rw [hrng]; simp
        simpa using this)] at hidx
      exact Option.some.inj hidx
    have hi_mem : i ∈ as := by
      have htake : as = (List.range n).take k := by rw [← hlen_as, hrng, List.take_left]
      rw [htake, List.take_range, Nat.min_eq_left (le_of_lt hk_lt_n)]
      exact List.mem_range.mpr hlt
    simpa using hbefore i hi_mem

/-- For $i < n$, we have $i < \mathrm{firstAcceptTime}\ A\ n\ \omega$ if and only if
$\omega \notin A_k$ for all $k \le i$. -/
theorem lt_firstAcceptTime_iff {Ω : Type*} (A : ℕ → Set Ω) {n i : ℕ} (hi : i < n) (ω : Ω) :
    i < firstAcceptTime A n ω ↔ ∀ k ≤ i, ω ∉ A k := by
  constructor
  · intro hlt k hk
    exact notMem_of_lt_firstAcceptTime A (lt_of_le_of_lt hk hi) (lt_of_le_of_lt hk hlt)
  · intro hall
    by_contra hnot
    have hle : firstAcceptTime A n ω ≤ i := Nat.le_of_not_lt hnot
    have hlt : firstAcceptTime A n ω < n := lt_of_le_of_lt hle hi
    exact hall (firstAcceptTime A n ω) hle (mem_of_firstAcceptTime_lt A hlt)

/-- Stagewise characterization of `firstAcceptTime`: for $i < n$, stage $i$ is the first accepted
stage if and only if $\omega \in A_i$ and $\omega \notin A_j$ for all $j < i$. -/
theorem firstAcceptTime_eq_iff {Ω : Type*} (A : ℕ → Set Ω) {n i : ℕ} (hi : i < n) (ω : Ω) :
    firstAcceptTime A n ω = i ↔ ω ∈ A i ∧ ∀ j < i, ω ∉ A j := by
  constructor
  · rintro rfl
    exact ⟨mem_of_firstAcceptTime_lt A hi, fun j hj ↦
      notMem_of_lt_firstAcceptTime A (lt_trans hj hi) hj⟩
  · rintro ⟨hmem, hnot⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot (firstAcceptTime A n ω) hlt (mem_of_firstAcceptTime_lt A (lt_trans hlt hi))
    · exact notMem_of_lt_firstAcceptTime A hi hgt hmem

/-- No stage before $n$ is accepted if and only if $\mathrm{firstAcceptTime}\ A\ n\ \omega = n$. -/
theorem firstAcceptTime_eq_self_iff {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    firstAcceptTime A n ω = n ↔ ∀ i < n, ω ∉ A i := by
  constructor
  · intro heq i hi
    exact notMem_of_lt_firstAcceptTime A hi (by omega)
  · intro hall
    by_contra hne
    have hlt : firstAcceptTime A n ω < n := lt_of_le_of_ne (firstAcceptTime_le A n ω) hne
    exact hall (firstAcceptTime A n ω) hlt (mem_of_firstAcceptTime_lt A hlt)

/-- Static observed-value threshold stopping rule
$\tau_v(\omega) = \min\{i < n : X_i(\omega) > \alpha \lor
(X_i(\omega) = \alpha \land U_i(\omega) \le \rho)\}$ with constant value threshold
$\alpha \in \mathbb{R}$ and tie-breaking probability $\rho \in [0, 1]$
(`comparision_value_quantile.tex`, lines 120–122). -/
noncomputable def staticValueStoppingTime {Ω : Type*} (X U : ℕ → Ω → ℝ) (α ρ : ℝ) (n : ℕ)
    (ω : Ω) : ℕ :=
  firstAcceptTime (tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ)) n ω

theorem staticValueStoppingTime_def {Ω : Type*} (X U : ℕ → Ω → ℝ) (α ρ : ℝ) (n : ℕ) (ω : Ω) :
    staticValueStoppingTime X U α ρ n ω =
      firstAcceptTime (tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ)) n ω :=
  rfl

/-- Infinite-horizon stopped reward $X_{\tau(\omega)}(\omega)$ for a stopping rule
$\tau : \Omega \to \mathbb{N}_\infty$, with payoff $X_\infty := 0$ when $\tau(\omega) = \top$
(`infinite.tex`, line 8; `proof_S=n.tex`, line 223). -/
def infStoppedReward {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (ω : Ω) : ℝ :=
  match τ ω with
  | (i : ℕ) => X i ω
  | ⊤ => 0

theorem infStoppedReward_def {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (ω : Ω) :
    infStoppedReward X τ ω =
      match τ ω with
      | (i : ℕ) => X i ω
      | ⊤ => 0 :=
  rfl

@[simp]
theorem infStoppedReward_coe {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (ω : Ω) (i : ℕ)
    (h : τ ω = (i : ℕ∞)) :
    infStoppedReward X τ ω = X i ω := by
  rw [infStoppedReward, h]

@[simp]
theorem infStoppedReward_top {Ω : Type*} (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (ω : Ω)
    (h : τ ω = ⊤) :
    infStoppedReward X τ ω = 0 := by
  rw [infStoppedReward, h]; rfl

/-- Expected reward $\mathbb{E}[X_\tau]$ of an infinite-horizon stopping rule
$\tau : \Omega \to \mathbb{N}_\infty$ (`infinite.tex`, Eq. (10)). -/
noncomputable def expectedInfStoppedReward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) : ℝ :=
  ∫ ω, infStoppedReward X τ ω ∂μ

theorem expectedInfStoppedReward_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) :
    expectedInfStoppedReward μ X τ = ∫ ω, infStoppedReward X τ ω ∂μ :=
  rfl

/-- Infinite-horizon offline prophet supremum
$\mathrm{OPT}_\infty(\omega) = \sup_{i \in \mathbb{N}} X_i(\omega)$
(`infinite.tex`, Eq. (10); `proof_continuous_decay_lower.tex`, Eq. (12)). -/
noncomputable def infProphetSup {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ i : ℕ, X i ω

theorem infProphetSup_def {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    infProphetSup X ω = ⨆ i : ℕ, X i ω :=
  rfl

/-- Expected infinite-horizon prophet supremum $\mathbb{E}[\sup_{i \in \mathbb{N}} X_i]$
(`infinite.tex`, Eq. (10)). -/
noncomputable def expectedInfProphetSup {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, infProphetSup X ω ∂μ

theorem expectedInfProphetSup_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) :
    expectedInfProphetSup μ X = ∫ ω, infProphetSup X ω ∂μ :=
  rfl

/-- Infinite-horizon competitive ratio
$\mathrm{CR}_\infty(\tau) = \mathbb{E}[X_\tau] / \mathbb{E}[\sup_{i \in \mathbb{N}} X_i]$
(`infinite.tex`, Eq. (10)). -/
noncomputable def infCompetitiveRatio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) : ℝ :=
  expectedInfStoppedReward μ X τ / expectedInfProphetSup μ X

theorem infCompetitiveRatio_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) :
    infCompetitiveRatio μ X τ = expectedInfStoppedReward μ X τ / expectedInfProphetSup μ X :=
  rfl

/-- Finite-horizon truncation $\tau \wedge T : \Omega \to \mathbb{N}$ of an infinite-horizon
stopping rule $\tau : \Omega \to \mathbb{N}_\infty$ at horizon $T \in \mathbb{N}$
(`proof_S=n.tex`, line 258). -/
def truncInfStoppingTime {Ω : Type*} (τ : Ω → ℕ∞) (T : ℕ) (ω : Ω) : ℕ :=
  match τ ω with
  | (i : ℕ) => min i T
  | ⊤ => T

theorem truncInfStoppingTime_def {Ω : Type*} (τ : Ω → ℕ∞) (T : ℕ) (ω : Ω) :
    truncInfStoppingTime τ T ω =
      match τ ω with
      | (i : ℕ) => min i T
      | ⊤ => T :=
  rfl

@[simp]
theorem truncInfStoppingTime_coe {Ω : Type*} (τ : Ω → ℕ∞) (T : ℕ) (ω : Ω) (i : ℕ)
    (h : τ ω = (i : ℕ∞)) :
    truncInfStoppingTime τ T ω = min i T := by
  rw [truncInfStoppingTime, h]

@[simp]
theorem truncInfStoppingTime_top {Ω : Type*} (τ : Ω → ℕ∞) (T : ℕ) (ω : Ω)
    (h : τ ω = ⊤) :
    truncInfStoppingTime τ T ω = T := by
  rw [truncInfStoppingTime, h]; rfl

/-- The truncated stopping time `truncInfStoppingTime τ T ω` is always at most $T$. -/
theorem truncInfStoppingTime_le {Ω : Type*} (τ : Ω → ℕ∞) (T : ℕ) (ω : Ω) :
    truncInfStoppingTime τ T ω ≤ T := by
  rw [truncInfStoppingTime]
  cases τ ω with
  | top => exact le_rfl
  | coe i => exact Nat.min_le_right i T

/-- Infinite-horizon first acceptance time
$\tau(\omega) = \inf\{i \in \mathbb{N} : \omega \in A_i\} \in \mathbb{N}_\infty$ with value
$\top$ if no stage is accepted (`proof_continuous_decay_lower.tex`, Eq. (29);
`classical_continuous_decay.tex`, Eq. (24)). -/
noncomputable def infFirstAcceptTime {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) : ℕ∞ :=
  by
    classical
    exact if h : ∃ i : ℕ, ω ∈ A i then (Nat.find h : ℕ∞) else ⊤

theorem infFirstAcceptTime_def {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) :
    infFirstAcceptTime A ω =
      by
        classical
        exact if h : ∃ i : ℕ, ω ∈ A i then (Nat.find h : ℕ∞) else ⊤ :=
  rfl

/-- Stagewise characterization of `infFirstAcceptTime`: stage $i$ is the first accepted stage if
and only if $\omega \in A_i$ and $\omega \notin A_j$ for all $j < i$. -/
theorem infFirstAcceptTime_eq_coe_iff {Ω : Type*} (A : ℕ → Set Ω) (i : ℕ) (ω : Ω) :
    infFirstAcceptTime A ω = (i : ℕ∞) ↔ ω ∈ A i ∧ ∀ j < i, ω ∉ A j := by
  classical
  rw [infFirstAcceptTime_def]
  constructor
  · intro h
    split_ifs at h with hex
    · have hi : Nat.find hex = i := Nat.cast_injective h
      subst hi
      exact ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
    · exact absurd h WithTop.top_ne_coe
  · rintro ⟨hmem, hnot⟩
    have hex : ∃ k : ℕ, ω ∈ A k := ⟨i, hmem⟩
    simp only [hex, ↓reduceDIte, Nat.cast_inj]
    exact (Nat.find_eq_iff hex).mpr ⟨hmem, hnot⟩

/-- `infFirstAcceptTime A ω = ⊤` if and only if $\omega \notin A_i$ for every $i \in \mathbb{N}$. -/
theorem infFirstAcceptTime_eq_top_iff {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) :
    infFirstAcceptTime A ω = ⊤ ↔ ∀ i : ℕ, ω ∉ A i := by
  classical
  rw [infFirstAcceptTime_def]
  constructor
  · intro h i hi
    have hex : ∃ k : ℕ, ω ∈ A k := ⟨i, hi⟩
    simp only [hex, ↓reduceDIte] at h
    exact WithTop.coe_ne_top h
  · intro hall
    have hnot : ¬ ∃ k : ℕ, ω ∈ A k := fun ⟨k, hk⟩ ↦ hall k hk
    simp only [hnot, ↓reduceDIte]

/-- Non-identically distributed infinite-horizon hard reward process of Proposition 18:
$X_0(\omega) = 1$, $X_1(\omega) = \varepsilon^{-1} \mathbf{1}_E(\omega)$, and $X_i(\omega) = 0$
for $i \ge 2$ (`classical_continuous_decay.tex`, lines 52–65). -/
noncomputable def nonIdenticalProcess {Ω : Type*} (ε : ℝ) (E : Set Ω) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | 1 => E.indicator (fun _ ↦ 1 / ε)
  | _ + 2 => fun _ ↦ 0

@[simp]
theorem nonIdenticalProcess_zero {Ω : Type*} (ε : ℝ) (E : Set Ω) (ω : Ω) :
    nonIdenticalProcess ε E 0 ω = 1 :=
  rfl

@[simp]
theorem nonIdenticalProcess_one {Ω : Type*} (ε : ℝ) (E : Set Ω) (ω : Ω) :
    nonIdenticalProcess ε E 1 ω = E.indicator (fun _ ↦ 1 / ε) ω :=
  rfl

@[simp]
theorem nonIdenticalProcess_add_two {Ω : Type*} (ε : ℝ) (E : Set Ω) (i : ℕ) (ω : Ω) :
    nonIdenticalProcess ε E (i + 2) ω = 0 :=
  rfl

/-! ### Two-point hard instance reward sequences and threshold-process structure -/

/-- Base two-point reward sequence $Y_i(\omega) = n \mathbf{1}_{E_i}(\omega) + y
\mathbf{1}_{E_i^c}(\omega)$ taking value $n$ on the rare-draw event $E_i$ and baseline value $y$
otherwise (`proof_upper.tex`, lines 50–58; `proof_upper_final.tex`, lines 38–45). -/
noncomputable def twoPointBaseReward {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) (y : ℝ) (i : ℕ)
    (ω : Ω) : ℝ :=
  by
    classical
    exact if ω ∈ E i then (n : ℝ) else y

theorem twoPointBaseReward_def {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) (y : ℝ) (i : ℕ) (ω : Ω) :
    twoPointBaseReward E n y i ω =
      by
        classical
        exact if ω ∈ E i then (n : ℝ) else y :=
  rfl

@[simp]
theorem twoPointBaseReward_of_mem {Ω : Type*} {E : ℕ → Set Ω} {n : ℕ} {y : ℝ} {i : ℕ} {ω : Ω}
    (h : ω ∈ E i) :
    twoPointBaseReward E n y i ω = (n : ℝ) := by
  simp [twoPointBaseReward, h]

@[simp]
theorem twoPointBaseReward_of_notMem {Ω : Type*} {E : ℕ → Set Ω} {n : ℕ} {y : ℝ} {i : ℕ} {ω : Ω}
    (h : ω ∉ E i) :
    twoPointBaseReward E n y i ω = y := by
  simp [twoPointBaseReward, h]

/-- Decayed two-point reward process $X_i(\omega) = \Gamma_s Y_i(\omega)$ for $i \in \mathcal{T}_s$
generated by the two-point base reward sequence `twoPointBaseReward E n y`
(`proof_upper.tex`, Eq. (45); `proof_upper_final.tex`, Eq. (27)). -/
noncomputable def twoPointDecayedReward {Ω : Type*} (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ)
    (E : ℕ → Set Ω) : ℕ → Ω → ℝ :=
  decayedReward γ n_s S (twoPointBaseReward E n y)

theorem twoPointDecayedReward_def {Ω : Type*} (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ)
    (E : ℕ → Set Ω) :
    twoPointDecayedReward γ n_s S n y E = decayedReward γ n_s S (twoPointBaseReward E n y) :=
  rfl

/-- On phase interval $\mathcal{T}_s$ ($s < S$), the decayed two-point reward equals
$\Gamma_s Y_i(\omega)$. -/
theorem twoPointDecayedReward_of_mem_phaseInterval {Ω : Type*} (γ : ℕ → ℝ) {n_s : ℕ → ℕ}
    {S s n i : ℕ} (y : ℝ) (E : ℕ → Set Ω) (ω : Ω)
    (hi : i ∈ phaseInterval n_s s) (hs : s < S) :
    twoPointDecayedReward γ n_s S n y E i ω = cumDecay γ s * twoPointBaseReward E n y i ω :=
  decayedReward_of_mem_phaseInterval γ (twoPointBaseReward E n y) ω hi hs

/-- For nonnegative decay factors and $y \ge 0$, every observation of `twoPointDecayedReward` is
nonnegative. -/
theorem twoPointDecayedReward_nonneg {Ω : Type*} {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t)
    (n_s : ℕ → ℕ) (S n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (E : ℕ → Set Ω) (i : ℕ) (ω : Ω) :
    0 ≤ twoPointDecayedReward γ n_s S n y E i ω := by
  rw [twoPointDecayedReward, decayedReward_def, stageDecay_def]
  refine mul_nonneg (cumDecay_nonneg hγ0 _) ?_
  by_cases h : ω ∈ E i
  · rw [twoPointBaseReward_of_mem h]; exact Nat.cast_nonneg n
  · rw [twoPointBaseReward_of_notMem h]; exact hy0

/-- A two-point i.i.d. reward process with rare-draw events $E_i$ ($\mathbb{P}(E_i) = 1 / n^2$)
and top-$p$ quantile acceptance events $A_i$ ($\mathbb{P}(A_i) = p$) across stages
$i \in \mathbb{N}$ (`proof_upper.tex`, lines 50–58 and 233–245; `proof_upper_final.tex`,
lines 38–45 and 118–136). -/
structure IsTwoPointThresholdProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (p : ℝ) (E A : ℕ → Set Ω) : Prop where
  /-- Each rare-draw event $E_i$ is measurable. -/
  measurableSet_rare : ∀ i, MeasurableSet (E i)
  /-- Each top-$p$ acceptance event $A_i$ is measurable. -/
  measurableSet_accept : ∀ i, MeasurableSet (A i)
  /-- The stage $\sigma$-algebras $\sigma(E_i, A_i)$ are mutually independent across stages $i$. -/
  indep_stage : ProbabilityTheory.iIndep (fun i ↦ MeasurableSpace.generateFrom {E i, A i}) μ
  /-- Each stage draws the rare high value $n$ with probability $1 / n^2$. -/
  measureReal_rare : ∀ i, μ.real (E i) = 1 / (n : ℝ) ^ 2
  /-- Each stage accepts with probability $p$. -/
  measureReal_accept : ∀ i, μ.real (A i) = p
  /-- When $p \le 1 / n^2$, accepting at stage $i$ requires a rare draw ($A_i \subseteq E_i$). -/
  accept_subset_rare : p ≤ 1 / (n : ℝ) ^ 2 → ∀ i, A i ⊆ E i
  /-- When $p > 1 / n^2$, every rare draw at stage $i$ is accepted ($E_i \subseteq A_i$). -/
  rare_subset_accept : 1 / (n : ℝ) ^ 2 < p → ∀ i, E i ⊆ A i

end Papers.arxiv_2606_30118

