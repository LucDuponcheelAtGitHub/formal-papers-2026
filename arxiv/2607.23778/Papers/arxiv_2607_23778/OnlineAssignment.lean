module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doan Dai Nguyen, Ana Bušić, "Stability in
   stochastic hypergraph matching I: necessary and sufficient criteria", arXiv:2607.23778,
   https://arxiv.org/abs/2607.23778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23778.Defs
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Invariant
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_23778.Foster
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Sufficiency of `(eq:onlcond)` and Stationary Online Assignment Policies (Section 3.3)

This module formalizes Lemma 3.2 and the stationary online-assignment Markov chain machinery from
Doan Dai Nguyen and Ana Bušić, *Stability in stochastic hypergraph matching I: necessary and
sufficient criteria* (`arXiv:2607.23778`, `main.tex:380-470`).

## Main definitions

* `assignmentPMF` and `onlineRuleKernel`: stationary Markov kernel on `ReducedState M` induced by a
  state-dependent assignment rule `rule : ReducedState M → (M.IncPair → ℝ)`.
* `greedyAssignedStep` and `replayAssignedBuffer`: greedy multiset-buffer execution coupling an
  incidence-pair sample path to `ReducedState.assignStep`.
* `onlineRandKernel`: the stationary size-based randomized online assignment Markov chain
  constructed from `(eq:onlcond)` (`main.tex:406-414`).
* `edgeMax` and `stateDeficit`: maximum per-edge count and deficit potential used for universal
  reachability of `0`.

## Main results

* `sum_rate_lyapunovPlus_diff` and `sum_rate_edgeCard_le`: exact expected `L_+` drift identity and
  uniform quadratic bound (`main.tex:423-446`).
* `isOnlineStabilizable_of_rule` and `foster_of_online_rule_drift`: lift Foster Lyapunov drift and
  reachability of `0` on `ReducedState M` to positive recurrence and `IsOnlineStabilizable M`.
* `onlineRandKernel_reaches_zero`: every reduced state reaches `0` under `onlineRandKernel`.
* `lemma_sufficiency_online_assignment` (Lemma 3.2, `main.tex:402-470`): `OnlCond M →
  (onlineRandKernel M hOnl).IsPositiveRecurrent 0 ∧ IsOnlineStabilizable M`.
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Expected `L_+` drift identity for an assignment rate `ν` at reduced state `c`
(`main.tex:423-446`). -/
theorem sum_rate_lyapunovPlus_diff (M : MatchingModel V) (c : ReducedState M)
    (ν : M.IncPair → ℝ) :
    ∑ p : M.IncPair, ν p * (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) =
      (∑ p : M.IncPair, ν p * (((M.edgeCard p.edge : ℝ) - 1) / 2)) +
      ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
        (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) := by
  simp_rw [lyapunovPlusState_assignStep, mul_add]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  have hlin :
      ∑ p : M.IncPair,
        ν p * ((M.edgeCard p.edge : ℝ) * (c.count p : ℝ) - (c.edgeSum p.edge : ℝ)) =
      ∑ p : M.IncPair,
        (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
          (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) := by
    rw [M.sum_incPair_eq_sum_edges, M.sum_incPair_eq_sum_edges]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he_pos : (M.edgeCard e : ℝ) ≠ 0 := (M.edgeCard_cast_pos e).ne'
    have hL :
        ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
          ν p * ((M.edgeCard p.edge : ℝ) * (c.count p : ℝ) - (c.edgeSum p.edge : ℝ)) =
        (M.edgeCard e : ℝ) *
          (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), ν p * (c.count p : ℝ)) -
        edgeRate ν e * (c.edgeSum e : ℝ) := by
      have hcongr :
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            ν p * ((M.edgeCard p.edge : ℝ) * (c.count p : ℝ) - (c.edgeSum p.edge : ℝ)) =
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            ((M.edgeCard e : ℝ) * (ν p * (c.count p : ℝ)) - ν p * (c.edgeSum e : ℝ)) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]; ring
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, edgeRate_eq_sum]
    have hR :
        ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
          (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
            (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) =
        (M.edgeCard e : ℝ) *
          (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), ν p * (c.count p : ℝ)) -
        edgeRate ν e * (c.edgeSum e : ℝ) := by
      have hcongr :
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
              (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) =
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            ((M.edgeCard e : ℝ) * (ν p * (c.count p : ℝ)) - edgeRate ν e * (c.count p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]
        field_simp [he_pos]
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      rw [ReducedState.edgeSum_eq_sum, Nat.cast_sum]
    rw [hL, hR]
  rw [hlin]
  symm
  refine Finset.sum_subset (Finset.subset_univ c.support) fun p _ hp => ?_
  simp only [ReducedState.mem_support, not_lt, Nat.le_zero] at hp
  simp [hp]

/-- Uniform bound on the constant quadratic term `∑ p, ν p * ((|p.edge| - 1)/2) ≤ |V| / 2`
(`main.tex:428-431`). -/
theorem sum_rate_edgeCard_le (M : MatchingModel V) {ν : M.IncPair → ℝ}
    (hν : IsAssignmentRate M ν) :
    ∑ p : M.IncPair, ν p * (((M.edgeCard p.edge : ℝ) - 1) / 2) ≤ (Fintype.card V : ℝ) / 2 := by
  calc
    ∑ p : M.IncPair, ν p * (((M.edgeCard p.edge : ℝ) - 1) / 2)
        ≤ ∑ p : M.IncPair, ν p * ((Fintype.card V : ℝ) / 2) := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hν.nonneg p)
          have hcast : (M.edgeCard p.edge : ℝ) ≤ (Fintype.card V : ℝ) :=
            Nat.cast_le.2 (M.edgeCard_le_card p.edge)
          linarith
    _ = (∑ p : M.IncPair, ν p) * ((Fintype.card V : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
    _ = (Fintype.card V : ℝ) / 2 := by rw [hν.sum_eq_one, one_mul]

/-- Negative drift bound whenever `ν` has uniform gap `-εG` on `c.support`. -/
theorem drift_le_of_gap (M : MatchingModel V) (c : ReducedState M) {ν : M.IncPair → ℝ}
    (hν : IsAssignmentRate M ν) {εG : ℝ} (hεpos : 0 < εG)
    (hgap : ∀ p ∈ c.support, ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ) ≤ -εG) :
    ∑ p : M.IncPair, ν p * (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) ≤
      (Fintype.card V : ℝ) / 2 - εG * (c.l1Norm : ℝ) := by
  rw [sum_rate_lyapunovPlus_diff]
  have h1 := sum_rate_edgeCard_le M hν
  have hle1 :
      ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
        (ν p - edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)) ≤
      ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) * (-εG) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hgap p hp) (by positivity)
  have hle2 :
      ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) * (-εG) ≤
      ∑ p ∈ c.support, (c.count p : ℝ) * (-εG) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have he1 : (1 : ℝ) ≤ (M.edgeCard p.edge : ℝ) := by exact_mod_cast M.edgeCard_pos p.edge
    have hc0 : (0 : ℝ) ≤ (c.count p : ℝ) := Nat.cast_nonneg _
    have hmul : (c.count p : ℝ) * 1 ≤ (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) :=
      mul_le_mul_of_nonneg_left he1 hc0
    nlinarith
  have hsum_l1 : (∑ p ∈ c.support, (c.count p : ℝ)) = (c.l1Norm : ℝ) := by
    rw [c.l1Norm_eq_sum_support, Nat.cast_sum]
  rw [← Finset.sum_mul] at hle1
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_l1] at hle2
  linarith

/-- PMF on `M.IncPair` induced by an assignment rate `ν`. -/
noncomputable def assignmentPMF (M : MatchingModel V) (ν : M.IncPair → ℝ)
    (hν : IsAssignmentRate M ν) : PMF M.IncPair :=
  PMF.ofFintype (fun p => ENNReal.ofReal (ν p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hν.nonneg p), hν.sum_eq_one, ENNReal.ofReal_one])

/-- Stationary Markov kernel on `ReducedState M` induced by a state-dependent assignment rule
`rule : ReducedState M → (M.IncPair → ℝ)`. -/
noncomputable def onlineRuleKernel (M : MatchingModel V)
    (rule : ReducedState M → (M.IncPair → ℝ))
    (hrule : ∀ c, IsAssignmentRate M (rule c)) :
    Kernel (ReducedState M) (ReducedState M) :=
  Kernel.ofPMF fun c => (assignmentPMF M (rule c) (hrule c)).map c.assignStep

instance instIsMarkovKernelOnlineRule (M : MatchingModel V)
    (rule : ReducedState M → (M.IncPair → ℝ))
    (hrule : ∀ c, IsAssignmentRate M (rule c)) :
    IsMarkovKernel (onlineRuleKernel M rule hrule) := by
  unfold onlineRuleKernel
  infer_instance

/-- Lebesgue expectation of any function under `onlineRuleKernel M rule hrule`. -/
theorem lintegral_onlineRuleKernel (M : MatchingModel V)
    (rule : ReducedState M → (M.IncPair → ℝ))
    (hrule : ∀ c, IsAssignmentRate M (rule c))
    (c : ReducedState M) (f : ReducedState M → ℝ≥0∞) :
    ∫⁻ y, f y ∂onlineRuleKernel M rule hrule c =
      ∑ p : M.IncPair, ENNReal.ofReal (rule c p) * f (c.assignStep p) := by
  unfold onlineRuleKernel
  rw [Kernel.ofPMF_apply,
    ← PMF.toMeasure_map c.assignStep (assignmentPMF M (rule c) (hrule c))
      (fun _ _ => .of_discrete),
    lintegral_map (show Measurable f from fun _ _ => .of_discrete) (fun _ _ => .of_discrete),
    PMF.lintegral_toMeasure (assignmentPMF M (rule c) (hrule c)) (fun _ _ => .of_discrete),
    tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [assignmentPMF]

/-- If `rule c p > 0`, then `onlineRuleKernel M rule hrule` transitions from `c` to `c.assignStep p`
with positive probability. -/
theorem onlineRuleKernel_step_pos (M : MatchingModel V)
    (rule : ReducedState M → (M.IncPair → ℝ))
    (hrule : ∀ c, IsAssignmentRate M (rule c))
    (c : ReducedState M) (p : M.IncPair) (hpos : 0 < rule c p) :
    0 < onlineRuleKernel M rule hrule c {c.assignStep p} := by
  have h1 := lintegral_onlineRuleKernel M rule hrule c
    (Set.indicator {c.assignStep p} (1 : ReducedState M → ℝ≥0∞))
  rw [lintegral_indicator_one .of_discrete] at h1
  rw [h1]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ p))
  simp only [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  exact ENNReal.ofReal_pos.2 hpos

/-- Helper: drop `m` elements deterministically from a `Multiset ℕ` via `Multiset.sort`. -/
private def multisetDrop (s : Multiset ℕ) (m : ℕ) : Multiset ℕ :=
  Multiset.ofList ((s.sort (· ≤ ·)).drop m)

private theorem multisetDrop_le (s : Multiset ℕ) (m : ℕ) : multisetDrop s m ≤ s := by
  unfold multisetDrop
  have hsub : List.Sublist ((s.sort (· ≤ ·)).drop m) (s.sort (· ≤ ·)) := List.drop_sublist m _
  have hle : (Multiset.ofList ((s.sort (· ≤ ·)).drop m) : Multiset ℕ) ≤
      Multiset.ofList (s.sort (· ≤ ·)) := Multiset.coe_le.2 hsub.subperm
  rwa [Multiset.sort_eq] at hle

private theorem multisetDrop_card (s : Multiset ℕ) (m : ℕ) :
    (multisetDrop s m).card = s.card - m := by
  simp [multisetDrop, List.length_drop, Multiset.length_sort]

/-- Deterministic greedy dedicated-buffer transition: add `{t}` at `p`, then realize all
available type-`e` matches on each hyperedge `e`. -/
def greedyAssignedStep (M : MatchingModel V) (X : AssignedBuffer M) (p : M.IncPair) (t : ℕ) :
    AssignedBuffer M :=
  fun q =>
    let Xplus : M.IncPair → Multiset ℕ := fun r => if r = p then X r + {t} else X r
    let s := Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)
    have hne : s.Nonempty := ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl⟩⟩
    let m := s.inf' hne (fun r => (Xplus r).card)
    multisetDrop (Xplus q) m

/-- `greedyAssignedStep` is always an admissible dedicated-buffer transition. -/
theorem admissibleAssignedStep_greedy (M : MatchingModel V) (X : AssignedBuffer M)
    (p : M.IncPair) (t : ℕ) :
    AdmissibleAssignedStep M X p t (greedyAssignedStep M X p t) := by
  rw [admissibleAssignedStep_iff]
  let Xplus : M.IncPair → Multiset ℕ := fun r => if r = p then X r + {t} else X r
  let mEdge : M.Edge → ℕ := fun e =>
    let s := Finset.univ.filter (fun r : M.IncPair => r.edge = e)
    let v₀ := (M.nonempty_edges e.1 e.2).choose
    have hv₀ : v₀ ∈ e.1 := (M.nonempty_edges e.1 e.2).choose_spec
    have hne : s.Nonempty := ⟨⟨v₀, e, hv₀⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    s.inf' hne (fun r => (Xplus r).card)
  refine ⟨mEdge, fun q => multisetDrop_le _ _, fun q => ?_⟩
  have hcard_plus : (Xplus q).card = (X q).card + if q = p then 1 else 0 := by
    by_cases hqp : q = p <;> simp [Xplus, hqp]
  have hm_eq :
      (Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)).inf'
        ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl⟩⟩ (fun r => (Xplus r).card) =
      mEdge q.edge := rfl
  have hm_le : mEdge q.edge ≤ (Xplus q).card := by
    rw [← hm_eq]
    have hqmem : q ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl⟩
    exact Finset.inf'_le (fun r => (Xplus r).card) hqmem
  change (multisetDrop (Xplus q) (mEdge q.edge)).card + mEdge q.edge = _
  rw [multisetDrop_card, Nat.sub_add_cancel hm_le, hcard_plus]

/-- After one `greedyAssignedStep`, the counts are reduced and equal
`(reduce M (assignedCounts X)).assignStep p`. -/
theorem assignedCounts_greedyAssignedStep (M : MatchingModel V) (X : AssignedBuffer M)
    (p : M.IncPair) (t : ℕ) :
    assignedCounts (greedyAssignedStep M X p t) =
      ((ReducedState.reduce M (assignedCounts X)).assignStep p).count := by
  funext q
  rw [assignedCounts_apply]
  unfold greedyAssignedStep
  dsimp only
  rw [multisetDrop_card]
  set s := Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)
  have hne : s.Nonempty := ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl⟩⟩
  let g : M.IncPair → ℕ := fun r => if r = p then (X r).card + 1 else (X r).card
  let m0 : ℕ := s.inf' hne (assignedCounts X)
  have hLHS : (if q = p then X q + {t} else X q).card -
      s.inf' hne (fun r => (if r = p then X r + {t} else X r).card) =
      g q - s.inf' hne g := by
    have hcard_r : ∀ r : M.IncPair, (if r = p then X r + {t} else X r).card = g r := by
      intro r; by_cases hrp : r = p <;> simp [g, hrp]
    simp_rw [hcard_r]
  rw [hLHS]
  let f : M.IncPair → ℕ := Function.update (ReducedState.reduce M (assignedCounts X)).count p
    ((ReducedState.reduce M (assignedCounts X)).count p + 1)
  have hRHS : ((ReducedState.reduce M (assignedCounts X)).assignStep p).count q =
      f q - s.inf' hne f := by
    rw [ReducedState.assignStep_eq_reduce, ReducedState.reduce_count]
  rw [hRHS]
  have hshift : ∀ r ∈ s, g r = f r + m0 := by
    intro r hr
    have hre : r.edge = q.edge := (Finset.mem_filter.1 hr).2
    have hm0_le : m0 ≤ (X r).card := by
      rw [← assignedCounts_apply X r]
      exact Finset.inf'_le (assignedCounts X) hr
    have hred_r : (ReducedState.reduce M (assignedCounts X)).count r = (X r).card - m0 := by
      rw [ReducedState.reduce_count, assignedCounts_apply]
      congr 1
      have hs_eq : Finset.univ.filter (fun u : M.IncPair => u.edge = r.edge) = s := by
        ext u; simp [s, hre]
      simp [m0, hs_eq]
    by_cases hrp : r = p
    · subst hrp
      simp only [g, f, ↓reduceIte, Function.update_self, hred_r]
      omega
    · simp only [g, f, hrp, ↓reduceIte, Function.update_of_ne hrp, hred_r]
      omega
  have hinf_eq : s.inf' hne g = s.inf' hne f + m0 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨r₀, hr₀s, hr₀eq⟩ := Finset.exists_mem_eq_inf' hne f
      have h1 : s.inf' hne g ≤ g r₀ := Finset.inf'_le g hr₀s
      rw [hshift r₀ hr₀s, ← hr₀eq] at h1
      exact h1
    · rw [Finset.le_inf'_iff]
      intro r hr
      rw [hshift r hr]
      exact Nat.add_le_add_right (Finset.inf'_le f hr) m0
  have hqmem : q ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl⟩
  rw [hshift q hqmem, hinf_eq, Nat.add_sub_add_right]

/-- Replay dedicated buffers greedily from `X₀` along a sequence `ω : ℕ → M.IncPair`. -/
def replayAssignedBuffer (M : MatchingModel V) (X₀ : AssignedBuffer M) :
    ℕ → (ℕ → M.IncPair) → AssignedBuffer M
  | 0, _ => X₀
  | t + 1, ω => greedyAssignedStep M (replayAssignedBuffer M X₀ t ω) (ω (t + 1)) (t + 1)

private theorem replayAssignedBuffer_factor (M : MatchingModel V) (X₀ : AssignedBuffer M) (t : ℕ) :
    ∃ f : (Fin (t + 1) → M.IncPair) → AssignedBuffer M,
      ∀ ω : ℕ → M.IncPair, replayAssignedBuffer M X₀ t ω = f (fun i => ω i.1) := by
  induction t with
  | zero => exact ⟨fun _ => X₀, fun _ => rfl⟩
  | succ t ih =>
    rcases ih with ⟨f, hf⟩
    exact ⟨fun w => greedyAssignedStep M (f (fun i => w i.castSucc)) (w (Fin.last _)) (t + 1),
      fun ω => by simp [replayAssignedBuffer, hf ω]⟩

/-- Augmented discrete state `(c, p)` tracking the reduced state and the last assigned pair. -/
private structure AugState (M : MatchingModel V) where
  reduced : ReducedState M
  last : M.IncPair

private instance instCountableAugState (M : MatchingModel V) : Countable (AugState M) :=
  Function.Injective.countable (f := fun s : AugState M => (s.reduced, s.last)) fun s₁ s₂ h => by
    cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private instance instMeasurableSpaceAugState (M : MatchingModel V) :
    MeasurableSpace (AugState M) := ⊤

private instance instDiscreteMeasurableSpaceAugState (M : MatchingModel V) :
    DiscreteMeasurableSpace (AugState M) := ⟨fun _ => trivial⟩

private theorem reduce_count_id (M : MatchingModel V) (c : ReducedState M) :
    ReducedState.reduce M c.count = c := by
  ext q
  rw [ReducedState.reduce_count]
  obtain ⟨v, hv, h0⟩ := c.exists_zero q.edge
  have hr₀ : (⟨v, q.edge, hv⟩ : M.IncPair) ∈
      Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hle0 : (Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)).inf'
      ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl⟩⟩ c.count ≤ 0 := by
    rw [← h0]
    exact Finset.inf'_le c.count hr₀
  rw [Nat.eq_zero_of_le_zero hle0, Nat.sub_zero]

/-- Helper: express `ENat.toENNReal (τ ω)` as a countable sum of indicator functions. -/
private theorem toENNReal_eq_tsum_gt {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) :
    ENat.toENNReal (τ ω) =
      ∑' n : ℕ, {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  cases hτ : τ ω with
  | top =>
    have h1 : ∀ n : ℕ,
        {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun n =>
      Set.indicator_of_mem (by simp [hτ]) _
    simp_rw [h1]
    rw [ENNReal.tsum_one, ENat.card_eq_top_of_infinite]
    rfl
  | coe m =>
    have hfin :
        ∑' n : ℕ, {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω =
        ∑ n ∈ Finset.range m,
          {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      refine tsum_eq_sum fun n hn => ?_
      rw [Set.indicator_of_notMem]
      simp only [Finset.mem_range, not_lt] at hn
      simp [hτ, hn]
    rw [hfin]
    have h1 : ∀ n ∈ Finset.range m,
        {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
      fun n hn => Set.indicator_of_mem (by simp [hτ, Finset.mem_range.1 hn]) _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rfl

/-- Lift any stationary assignment rule `rule` whose reduced Markov chain satisfies finite expected
clearing times `E_c[τ_0] ≤ V(c)/δ + B` to a full stabilizing `OnlineAssignmentPolicy M`. -/
theorem isOnlineStabilizable_of_rule (M : MatchingModel V)
    (rule : ReducedState M → (M.IncPair → ℝ))
    (hrule : ∀ c, IsAssignmentRate M (rule c))
    (Vfn : ReducedState M → ℝ≥0∞) (hVfin : ∀ c, Vfn c ≠ ∞)
    (δ Mjump B : ℝ≥0∞) (hδpos : 0 < δ) (hMfin : Mjump ≠ ∞) (hBfin : B ≠ ∞)
    (hstepV : ∀ c, ∫⁻ y, Vfn y ∂onlineRuleKernel M rule hrule c ≤ Vfn c + Mjump)
    (hbound : ∀ c : ReducedState M,
      ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω => ω k) {0} 0 ω)
        ∂markovChainLaw (Measure.dirac c) (onlineRuleKernel M rule hrule) ≤
        Vfn c / δ + B) :
    IsOnlineStabilizable M := by
  rw [isOnlineStabilizable_iff]
  obtain ⟨v₀⟩ := M.nonempty_vertex
  have hp_ex : ∃ p : M.IncPair, p.vertex = v₀ := by
    by_contra hno
    push Not at hno
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v₀), rule 0 p = 0 :=
      Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2 (hno p)
    linarith [(hrule 0).sum_vertex v₀, M.arrivalRate_pos v₀]
  obtain ⟨p_def, _⟩ := hp_ex
  let augKernel : Kernel (AugState M) (AugState M) :=
    Kernel.ofPMF fun s =>
      (assignmentPMF M (rule s.reduced) (hrule s.reduced)).map fun p =>
        ⟨s.reduced.assignStep p, p⟩
  have hmk : IsMarkovKernel augKernel := by dsimp [augKernel]; infer_instance
  let extract : (ℕ → AugState M) → (ℕ → M.IncPair) := fun traj t => (traj t).last
  have hextract_meas : Measurable extract :=
    measurable_pi_iff.2 fun t =>
      (show Measurable (AugState.last : AugState M → M.IncPair) from fun _ _ => .of_discrete).comp
        (measurable_pi_apply t)
  -- Helper: a.e. one-step transition agreement for `augKernel` from any `s₀`.
  have hstep_ae_all : ∀ (s₀ : AugState M) (t : ℕ),
      ∀ᵐ traj ∂markovChainLaw (Measure.dirac s₀) augKernel,
        (traj (t + 1)).reduced = (traj t).reduced.assignStep (traj (t + 1)).last := by
    intro s₀ t
    let Q := markovChainLaw (Measure.dirac s₀) augKernel
    have hpair : Q.map (fun traj => (traj t, traj (t + 1))) =
        (Q.map fun traj => traj t) ⊗ₘ augKernel :=
      markovChainLaw_map_pair_succ (Measure.dirac s₀) augKernel t
    have hmeas_set : MeasurableSet
        {ab : AugState M × AugState M | ab.2.reduced = ab.1.reduced.assignStep ab.2.last} :=
      .of_discrete
    have hae_comp : ∀ᵐ ab ∂((Q.map fun traj => traj t) ⊗ₘ augKernel),
        ab.2.reduced = ab.1.reduced.assignStep ab.2.last := by
      rw [Measure.ae_compProd_iff hmeas_set]
      refine ae_of_all _ fun s => ?_
      rw [ae_iff]
      dsimp [augKernel]
      rw [Kernel.ofPMF_apply, ← PMF.toMeasure_map _ _ (fun _ _ => .of_discrete),
        Measure.map_apply (fun _ _ => .of_discrete) .of_discrete]
      have hempty : (fun p : M.IncPair => (⟨s.reduced.assignStep p, p⟩ : AugState M)) ⁻¹'
          {s' : AugState M | ¬(s'.reduced = s.reduced.assignStep s'.last)} = ∅ := by
        ext p; simp
      rw [hempty, measure_empty]
    rw [← hpair, ae_map_iff (by fun_prop) hmeas_set] at hae_comp
    exact hae_comp
  -- Helper: a.e. replay agreement `(traj t).reduced = reduce (assignedCounts (replay t))`.
  have hreplay_red_all : ∀ (X₀ : AssignedBuffer M) (t : ℕ),
      ∀ᵐ traj ∂markovChainLaw (Measure.dirac
          (⟨ReducedState.reduce M (assignedCounts X₀), p_def⟩ : AugState M)) augKernel,
        ReducedState.reduce M (assignedCounts (replayAssignedBuffer M X₀ t (extract traj))) =
          (traj t).reduced := by
    intro X₀ t
    let c₀ : ReducedState M := ReducedState.reduce M (assignedCounts X₀)
    let s₀ : AugState M := ⟨c₀, p_def⟩
    induction t with
    | zero =>
      filter_upwards [markovChainLaw_dirac_ae_apply_zero augKernel s₀] with traj h0
      simp [replayAssignedBuffer, h0, s₀, c₀]
    | succ t ih =>
      filter_upwards [ih, hstep_ae_all s₀ t] with traj hih hst
      change ReducedState.reduce M (assignedCounts (greedyAssignedStep M
        (replayAssignedBuffer M X₀ t (extract traj)) (extract traj (t + 1)) (t + 1))) = _
      rw [assignedCounts_greedyAssignedStep, reduce_count_id, hih, hst]
  refine ⟨⟨fun X₀ => ?_⟩, ?_⟩
  · let c₀ : ReducedState M := ReducedState.reduce M (assignedCounts X₀)
    let s₀ : AugState M := ⟨c₀, p_def⟩
    let Q : Measure (ℕ → AugState M) := markovChainLaw (Measure.dirac s₀) augKernel
    let P : Measure (ℕ → M.IncPair) := Q.map extract
    have hprob : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff hextract_meas.aemeasurable).2 inferInstance
    have hreplay_filt : ∀ (t : ℕ) (X : AssignedBuffer M),
        MeasurableSet[Filtration.piLE t]
          {ω : ℕ → M.IncPair | replayAssignedBuffer M X₀ t ω = X} := by
      intro t X
      rcases replayAssignedBuffer_factor M X₀ t with ⟨g, hg⟩
      rw [Filtration.piLE_eq_comap_prefix]
      refine ⟨g ⁻¹' {X}, .of_discrete, ?_⟩
      ext ω; simp [hg ω]
    refine
      { Ω := ℕ → M.IncPair
        mΩ := inferInstance
        P := P
        isProb := inferInstance
        hist := Filtration.piLE
        rate := fun t ω =>
          rule (ReducedState.reduce M (assignedCounts (replayAssignedBuffer M X₀ t ω)))
        rate_valid := fun t ω => hrule _
        rate_measurable := fun t p => by
          rcases replayAssignedBuffer_factor M X₀ t with ⟨f, hf⟩
          have hg : (fun ω : ℕ → M.IncPair =>
              rule (ReducedState.reduce M (assignedCounts (replayAssignedBuffer M X₀ t ω))) p) =
            (fun w => rule (ReducedState.reduce M (assignedCounts (f w))) p) ∘
              (fun ω (i : Fin (t + 1)) => ω i.1) := funext fun ω => by simp [hf ω]
          rw [hg, Filtration.piLE_eq_comap_prefix]
          exact (show Measurable (fun w => rule (ReducedState.reduce M (assignedCounts (f w))) p)
            from fun _ _ => .of_discrete).comp
              (comap_measurable (fun (ω : ℕ → M.IncPair) (i : Fin (t + 1)) => ω i.1))
        assigned := fun t ω => ω t
        assigned_measurable := fun t p => by
          rw [Filtration.piLE_eq_comap_prefix]
          refine ⟨{w : Fin (t + 2) → M.IncPair | w (Fin.last (t + 1)) = p}, .of_discrete, ?_⟩
          ext ω; simp
        assigned_law := fun t s hs p => by
          have hs_meas : MeasurableSet s := Filtration.le _ t _ hs
          have hp_meas : MeasurableSet {ω : ℕ → M.IncPair | ω (t + 1) = p} :=
            (show MeasurableSet ({p} : Set M.IncPair) from .of_discrete).preimage
              (measurable_pi_apply (t + 1))
          have hs_pre_filt : MeasurableSet[Filtration.piLE t] (extract ⁻¹' s) := by
            rw [Filtration.piLE_eq_comap_prefix] at hs ⊢
            rcases hs with ⟨A, hA, rfl⟩
            refine ⟨(fun (w : Fin (t + 1) → AugState M) i => (w i).last) ⁻¹' A, .of_discrete, ?_⟩
            ext traj; rfl
          have hpre_p : extract ⁻¹' {ω : ℕ → M.IncPair | ω (t + 1) = p} =
              (fun traj : ℕ → AugState M => traj (t + 1)) ⁻¹' {s' : AugState M | s'.last = p} := rfl
          rw [Measure.map_apply hextract_meas (hs_meas.inter hp_meas), Set.preimage_inter, hpre_p,
            Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s₀) augKernel t
              hs_pre_filt .of_discrete]
          have hker_p : ∀ s' : AugState M,
              augKernel s' {s'' : AugState M | s''.last = p} =
                ENNReal.ofReal (rule s'.reduced p) := by
            intro s'
            dsimp [augKernel]
            rw [Kernel.ofPMF_apply, ← PMF.toMeasure_map _ _ (fun _ _ => .of_discrete),
              Measure.map_apply (fun _ _ => .of_discrete) .of_discrete]
            have hset : (fun q : M.IncPair =>
                (⟨s'.reduced.assignStep q, q⟩ : AugState M)) ⁻¹'
                {s'' : AugState M | s''.last = p} = {p} := by
              ext q; simp
            rw [hset, PMF.toMeasure_apply_singleton _ _ .of_discrete]
            simp [assignmentPMF]
          simp_rw [hker_p]
          have hr_meas : Measurable (fun ω : ℕ → M.IncPair =>
              ENNReal.ofReal (rule (ReducedState.reduce M
                (assignedCounts (replayAssignedBuffer M X₀ t ω))) p)) := by
            rcases replayAssignedBuffer_factor M X₀ t with ⟨f, hf⟩
            have hg : (fun ω : ℕ → M.IncPair =>
                ENNReal.ofReal (rule (ReducedState.reduce M
                  (assignedCounts (replayAssignedBuffer M X₀ t ω))) p)) =
              (fun w => ENNReal.ofReal (rule (ReducedState.reduce M (assignedCounts (f w))) p)) ∘
                (fun ω (i : Fin (t + 1)) => ω i.1) := funext fun ω => by simp [hf ω]
            rw [hg]
            exact (show Measurable _ from fun _ _ => .of_discrete).comp (by fun_prop)
          rw [setLIntegral_map hs_meas hr_meas hextract_meas]
          refine setLIntegral_congr_fun_ae (Filtration.le _ t _ hs_pre_filt) ?_
          filter_upwards [hreplay_red_all X₀ t] with traj hred _
          rw [hred]
        buffer := replayAssignedBuffer M X₀
        buffer_adapted := hreplay_filt
        buffer_init := fun _ => rfl
        buffer_step := fun t ω => admissibleAssignedStep_greedy M _ _ _ }
  · intro X₀
    rw [OnlineAssignmentRun.isStabilizing_iff]
    intro T
    let c₀ : ReducedState M := ReducedState.reduce M (assignedCounts X₀)
    let s₀ : AugState M := ⟨c₀, p_def⟩
    let Q : Measure (ℕ → AugState M) := markovChainLaw (Measure.dirac s₀) augKernel
    have hproj : Q.map (fun traj n => (traj n).reduced) =
        markovChainLaw (Measure.dirac c₀) (onlineRuleKernel M rule hrule) := by
      have hcomm : ∀ s : AugState M,
          (augKernel s).map AugState.reduced = onlineRuleKernel M rule hrule s.reduced := by
        intro s
        dsimp [augKernel, onlineRuleKernel]
        rw [Kernel.ofPMF_apply, Kernel.ofPMF_apply,
          ← PMF.toMeasure_map _ _ (fun _ _ => .of_discrete),
          ← PMF.toMeasure_map _ _ (fun _ _ => .of_discrete),
          Measure.map_map (fun _ _ => .of_discrete) (fun _ _ => .of_discrete)]
        rfl
      have hmap := Measure.markovChainLaw_map_comp (Measure.dirac s₀) augKernel
        (onlineRuleKernel M rule hrule) (fun _ _ => .of_discrete) hcomm
      have hdir : (Measure.dirac s₀).map AugState.reduced = Measure.dirac c₀ :=
        Measure.map_dirac (f := AugState.reduced) s₀
      rwa [hdir] at hmap
    have hzero_iff : ∀ᵐ traj ∂Q, ∀ k : ℕ, k ≥ 1 →
        (replayAssignedBuffer M X₀ k (extract traj) = 0 ↔ (traj k).reduced = 0) := by
      have hstep_cnt : ∀ k : ℕ, ∀ᵐ traj ∂Q,
          assignedCounts (replayAssignedBuffer M X₀ (k + 1) (extract traj)) =
            (traj (k + 1)).reduced.count := by
        intro k
        filter_upwards [hreplay_red_all X₀ k, hstep_ae_all s₀ k] with traj h1 h2
        change assignedCounts (greedyAssignedStep M _ _ _) = _
        rw [assignedCounts_greedyAssignedStep, h1, h2]
      rw [← ae_all_iff] at hstep_cnt
      filter_upwards [hstep_cnt] with traj htraj k hk
      cases k with
      | zero => omega
      | succ k' =>
        have hcnt := htraj k'
        constructor
        · intro h0
          ext q
          rw [← hcnt, h0, assignedCounts_apply, ReducedState.zero_count]
          rfl
        · intro h0
          funext q
          have hq : (replayAssignedBuffer M X₀ (k' + 1) (extract traj) q).card = 0 := by
            have := congrFun hcnt q
            rw [assignedCounts_apply, h0, ReducedState.zero_count] at this
            exact this
          exact Multiset.card_eq_zero.1 hq
    have hclear_le : ∀ᵐ traj ∂Q,
        ENat.toENNReal (clearingTime (replayAssignedBuffer M X₀) T (extract traj)) ≤
          1 + ENat.toENNReal
            (hittingAfter (fun k (w : ℕ → ReducedState M) => w (k + (T + 1))) {0} 0
              (fun n => (traj n).reduced)) := by
      filter_upwards [hzero_iff] with traj hiff
      cases hh : hittingAfter (fun k (w : ℕ → ReducedState M) => w (k + (T + 1))) {0} 0
          (fun n => (traj n).reduced) with
      | top =>
        have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := rfl
        rw [htop, add_top]
        exact le_top
      | coe m =>
        have hex : ∃ j, 0 ≤ j ∧ (traj (j + (T + 1))).reduced ∈ ({0} : Set (ReducedState M)) := by
          by_contra hno
          rw [hittingAfter_def] at hh
          dsimp only at hh
          rw [ite_eq_right hno] at hh
          exact WithTop.coe_ne_top hh.symm
        have hmem := hittingAfter_mem_set
          (u := fun k (w : ℕ → ReducedState M) => w (k + (T + 1)))
          (s := ({0} : Set (ReducedState M))) (n := 0) (ω := fun n => (traj n).reduced) hex
        rw [hh] at hmem
        have hred0 : (traj (m + (T + 1))).reduced = 0 := by
          change (traj (m + (T + 1))).reduced ∈ ({0} : Set (ReducedState M)) at hmem
          simpa using hmem
        have hbuf0 : replayAssignedBuffer M X₀ (m + 1 + T) (extract traj) = 0 := by
          have h1 : m + 1 + T = m + (T + 1) := by omega
          rw [h1]
          exact (hiff (m + (T + 1)) (by omega)).2 hred0
        have hle : clearingTime (replayAssignedBuffer M X₀) T (extract traj) ≤
            ((1 + m : ℕ) : WithTop ℕ) := by
          rw [clearingTime_eq]
          have : 1 + m + T = m + 1 + T := by omega
          exact hittingAfter_le_of_mem (Nat.zero_le (1 + m)) (by simpa [this] using hbuf0)
        have hcast : ENat.toENNReal (clearingTime (replayAssignedBuffer M X₀) T (extract traj)) ≤
            ENat.toENNReal ((1 + m : ℕ) : WithTop ℕ) := ENat.toENNReal_mono hle
        refine hcast.trans (le_of_eq ?_)
        change ((1 + m : ℕ) : ℝ≥0∞) = 1 + (m : ℝ≥0∞)
        rw [Nat.cast_add, Nat.cast_one]
    have hmeas_cl : Measurable (fun ω : ℕ → M.IncPair =>
        ENat.toENNReal (clearingTime (replayAssignedBuffer M X₀) T ω)) := by
      have hEq : (fun ω : ℕ → M.IncPair =>
          ENat.toENNReal (clearingTime (replayAssignedBuffer M X₀) T ω)) =
          fun ω => ⨆ N : ℕ, ∑ n ∈ Finset.range N, {ω' : ℕ → M.IncPair |
            (n : WithTop ℕ) < clearingTime (replayAssignedBuffer M X₀) T ω'}.indicator
            (fun _ => (1 : ℝ≥0∞)) ω := by
        funext ω
        rw [toENNReal_eq_tsum_gt, ENNReal.tsum_eq_iSup_nat]
      rw [hEq]
      refine Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
        measurable_const.indicator ?_
      have hset_eq : {ω' : ℕ → M.IncPair |
            (n : WithTop ℕ) < clearingTime (replayAssignedBuffer M X₀) T ω'} =
          ⋂ j ∈ Finset.range (n + 1),
            {ω' : ℕ → M.IncPair | replayAssignedBuffer M X₀ (j + T) ω' ≠ 0} := by
        ext ω'
        simp only [clearingTime_eq, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        constructor
        · intro hlt j hj h0
          have hle := hittingAfter_le_of_mem
            (u := fun k ω => replayAssignedBuffer M X₀ (k + T) ω) (s := {0}) (n := 0) (ω := ω')
            (Nat.zero_le j) (by simpa using h0)
          exact not_lt_of_ge (hle.trans (WithTop.coe_le_coe.2 (Nat.lt_succ_iff.1 hj))) hlt
        · intro hall
          by_contra hnot
          rw [not_lt] at hnot
          obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1
            (ne_top_of_le_ne_top WithTop.coe_ne_top hnot)
          have hmle : m ≤ n := WithTop.coe_le_coe.1 (hm.symm ▸ hnot)
          have hex : ∃ j, 0 ≤ j ∧ replayAssignedBuffer M X₀ (j + T) ω' ∈
              ({0} : Set (AssignedBuffer M)) := by
            by_contra hno
            rw [hittingAfter_def] at hm
            dsimp only at hm
            rw [ite_eq_right hno] at hm
            exact WithTop.coe_ne_top hm
          have hmem := hittingAfter_mem_set
            (u := fun k ω => replayAssignedBuffer M X₀ (k + T) ω) (s := {0}) (n := 0) (ω := ω') hex
          rw [← hm] at hmem
          have hm0 : replayAssignedBuffer M X₀ (m + T) ω' = 0 := by
            change replayAssignedBuffer M X₀ (m + T) ω' ∈ ({0} : Set (AssignedBuffer M)) at hmem
            simpa using hmem
          exact hall m (by omega) hm0
      rw [hset_eq]
      refine Finset.measurableSet_biInter _ fun j _ => ?_
      rcases replayAssignedBuffer_factor M X₀ (j + T) with ⟨f, hf⟩
      have hset : {ω' : ℕ → M.IncPair | replayAssignedBuffer M X₀ (j + T) ω' ≠ 0} =
          (fun ω' (i : Fin ((j + T) + 1)) => ω' i.1) ⁻¹' {w | f w ≠ 0} := by
        ext ω'; simp [hf ω']
      rw [hset]
      exact MeasurableSet.of_discrete.preimage (by fun_prop)
    have hmeas_red_hit : Measurable (fun w : ℕ → ReducedState M =>
        ENat.toENNReal (hittingAfter (fun k w => w (k + (T + 1))) {0} 0 w)) := by
      have hshift_eq : (fun w : ℕ → ReducedState M =>
          ENat.toENNReal (hittingAfter (fun k w => w (k + (T + 1))) {0} 0 w)) =
          (fun w : ℕ → ReducedState M =>
            ENat.toENNReal (hittingAfter (fun k w => w k) {0} 0 w)) ∘
            (shift (ReducedState M))^[T + 1] := by
        funext w
        have hsh : ∀ j : ℕ, ((shift (ReducedState M))^[T + 1] w) j = w (j + (T + 1)) := fun j => by
          rw [shift_iterate_apply, Nat.add_comm]
        have hEq : hittingAfter (fun k w => w (k + (T + 1))) {0} 0 w =
            hittingAfter (fun k w => w k) {0} 0 ((shift (ReducedState M))^[T + 1] w) := by
          classical
          simp only [hittingAfter_def]
          refine if_congr (by simp only [hsh]) ?_ rfl
          congr 2
          ext j
          simp only [Set.mem_ofPred_eq, hsh]
        exact congrArg ENat.toENNReal hEq
      rw [hshift_eq]
      have h0 : Measurable (fun w : ℕ → ReducedState M =>
          ENat.toENNReal (hittingAfter (fun k w => w k) {0} 0 w)) := by
        have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ReducedState M))
            (hittingAfter (fun k (w : ℕ → ReducedState M) => w k) {0} 0) :=
          Filtration.adapted_piLE.isStoppingTime_hittingAfter .of_discrete
        rw [show (fun w : ℕ → ReducedState M =>
            ENat.toENNReal (hittingAfter (fun k w => w k) {0} 0 w)) =
            fun w => ⨆ N : ℕ, ∑ n ∈ Finset.range N, {w' | (n : WithTop ℕ) <
              hittingAfter (fun k w => w k) {0} 0 w'}.indicator (fun _ => (1 : ℝ≥0∞)) w from
            funext fun w => by rw [toENNReal_eq_tsum_gt, ENNReal.tsum_eq_iSup_nat]]
        exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
          measurable_const.indicator (Filtration.le _ n _ (hτ.measurableSet_gt n))
      exact h0.comp (measurable_shift_iterate (T + 1))
    have hfin_red := lintegral_shifted_hittingAfter_lt_top (onlineRuleKernel M rule hrule)
      Vfn hVfin Set.univ ((Kernel.isClosedSet_def _ _).2 fun _ _ => by simp) 0 δ Mjump B hδpos
      hMfin hBfin (fun c _ => hstepV c) (fun c _ => hbound c) (Set.mem_univ c₀) (T + 1)
    have hfin_cl :
        ∫⁻ ω, ENat.toENNReal (clearingTime (replayAssignedBuffer M X₀) T ω)
          ∂(Q.map extract) < ∞ := by
      rw [lintegral_map hmeas_cl hextract_meas]
      calc
        ∫⁻ traj, ENat.toENNReal (clearingTime (replayAssignedBuffer M X₀) T (extract traj)) ∂Q
            ≤ ∫⁻ traj, (1 + ENat.toENNReal
                (hittingAfter (fun k (w : ℕ → ReducedState M) => w (k + (T + 1))) {0} 0
                  (fun n => (traj n).reduced))) ∂Q := lintegral_mono_ae hclear_le
        _ = 1 + ∫⁻ traj, ENat.toENNReal
              (hittingAfter (fun k (w : ℕ → ReducedState M) => w (k + (T + 1))) {0} 0
                (fun n => (traj n).reduced)) ∂Q := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = 1 + ∫⁻ w, ENat.toENNReal
              (hittingAfter (fun k (w : ℕ → ReducedState M) => w (k + (T + 1))) {0} 0 w)
              ∂(Q.map fun traj n => (traj n).reduced) := by
              congr 1
              exact (lintegral_map hmeas_red_hit
                (measurable_pi_iff.2 fun n =>
                  (show Measurable (AugState.reduced : AugState M → ReducedState M) from
                    fun _ _ => .of_discrete).comp (measurable_pi_apply n))).symm
        _ = 1 + ∫⁻ w, ENat.toENNReal
              (hittingAfter (fun k (w : ℕ → ReducedState M) => w (k + (T + 1))) {0} 0 w)
              ∂markovChainLaw (Measure.dirac c₀) (onlineRuleKernel M rule hrule) := by rw [hproj]
        _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hfin_red⟩
    exact MeasureTheory.condLExp_lt_top hfin_cl.ne

/-- Uniform negative drift gap `ε_G > 0` across all nonempty supports under `(eq:onlcond)`
(`main.tex:452-459`). -/
theorem exists_onlcond_rule_with_gap (M : MatchingModel V) (hOnl : OnlCond M) :
    ∃ (rule : ReducedState M → (M.IncPair → ℝ)) (εG : ℝ),
      0 < εG ∧ (∀ c, IsAssignmentRate M (rule c)) ∧
      ∀ (c : ReducedState M) (p : M.IncPair), p ∈ c.support →
        rule c p - edgeRate (rule c) p.edge / (M.edgeCard p.edge : ℝ) ≤ -εG := by
  classical
  let suppFinset : Finset (Finset M.IncPair) :=
    Finset.univ.filter (fun U : Finset M.IncPair => IsSupport M U)
  have hchoice : ∀ U : Finset M.IncPair, IsSupport M U →
      ∃ ν : M.IncPair → ℝ, IsAssignmentRate M ν ∧
        ∀ p ∈ U, ν p < edgeRate ν p.edge / (M.edgeCard p.edge : ℝ) := (onlCond_iff M).1 hOnl
  let νOf : ∀ U : Finset M.IncPair, IsSupport M U → (M.IncPair → ℝ) :=
    fun U hU => (hchoice U hU).choose
  have hνOf_rate : ∀ U hU, IsAssignmentRate M (νOf U hU) :=
    fun U hU => (hchoice U hU).choose_spec.1
  have hνOf_lt : ∀ U hU, ∀ p ∈ U,
      νOf U hU p < edgeRate (νOf U hU) p.edge / (M.edgeCard p.edge : ℝ) :=
    fun U hU => (hchoice U hU).choose_spec.2
  let rule : ReducedState M → (M.IncPair → ℝ) := fun c => νOf c.support c.support_isSupport
  let nonEmptySupps : Finset (Finset M.IncPair) :=
    suppFinset.filter (fun U => U.Nonempty)
  by_cases hne : nonEmptySupps.Nonempty
  · let gapU : (U : Finset M.IncPair) → U ∈ nonEmptySupps → ℝ := fun U hU =>
      have hUsupp : IsSupport M U := (Finset.mem_filter.1 (Finset.mem_filter.1 hU).1).2
      have hUne : U.Nonempty := (Finset.mem_filter.1 hU).2
      (Finset.exists_min_image U (fun p =>
        edgeRate (νOf U hUsupp) p.edge / (M.edgeCard p.edge : ℝ) - νOf U hUsupp p) hUne).choose
        |> fun p => edgeRate (νOf U hUsupp) p.edge / (M.edgeCard p.edge : ℝ) - νOf U hUsupp p
    have hgapU_pos : ∀ U hU, 0 < gapU U hU := by
      intro U hU
      have hUsupp : IsSupport M U := (Finset.mem_filter.1 (Finset.mem_filter.1 hU).1).2
      have hUne : U.Nonempty := (Finset.mem_filter.1 hU).2
      have hspec := (Finset.exists_min_image U (fun p =>
        edgeRate (νOf U hUsupp) p.edge / (M.edgeCard p.edge : ℝ) - νOf U hUsupp p)
        hUne).choose_spec
      linarith [hνOf_lt U hUsupp _ hspec.1]
    have hgapU_le : ∀ U hU (p : M.IncPair), p ∈ U →
        gapU U hU ≤ edgeRate (νOf U (Finset.mem_filter.1 (Finset.mem_filter.1 hU).1).2) p.edge /
          (M.edgeCard p.edge : ℝ) -
          νOf U (Finset.mem_filter.1 (Finset.mem_filter.1 hU).1).2 p := by
      intro U hU p hp
      have hUsupp : IsSupport M U := (Finset.mem_filter.1 (Finset.mem_filter.1 hU).1).2
      have hUne : U.Nonempty := (Finset.mem_filter.1 hU).2
      exact (Finset.exists_min_image U (fun q =>
        edgeRate (νOf U hUsupp) q.edge / (M.edgeCard q.edge : ℝ) - νOf U hUsupp q)
        hUne).choose_spec.2 p hp
    obtain ⟨⟨Umin, hUmin⟩, _, hmin_all⟩ :=
      Finset.exists_min_image nonEmptySupps.attach (fun x => gapU x.1 x.2)
        (Finset.attach_nonempty_iff.2 hne)
    refine ⟨rule, gapU Umin hUmin, hgapU_pos Umin hUmin,
      fun c => hνOf_rate c.support c.support_isSupport, fun c p hp => ?_⟩
    have hcU : c.support ∈ nonEmptySupps :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, c.support_isSupport⟩, ⟨p, hp⟩⟩
    have h1 : gapU Umin hUmin ≤ gapU c.support hcU :=
      hmin_all ⟨c.support, hcU⟩ (Finset.mem_attach _ _)
    have h2 := hgapU_le c.support hcU p hp
    dsimp [rule]
    linarith
  · refine ⟨rule, 1, zero_lt_one,
      fun c => hνOf_rate c.support c.support_isSupport, fun c p hp => ?_⟩
    have hcU : c.support ∈ nonEmptySupps :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, c.support_isSupport⟩, ⟨p, hp⟩⟩
    exact absurd ⟨c.support, hcU⟩ hne

/-- The stationary size-based randomized online assignment Markov kernel built from `(eq:onlcond)`
(`main.tex:406-414`). -/
noncomputable def onlineRandKernel (M : MatchingModel V) (hOnl : OnlCond M) :
    Kernel (ReducedState M) (ReducedState M) :=
  onlineRuleKernel M (exists_onlcond_rule_with_gap M hOnl).choose
    (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.2.1

instance instIsMarkovKernelOnlineRand (M : MatchingModel V) (hOnl : OnlCond M) :
    IsMarkovKernel (onlineRandKernel M hOnl) := by
  unfold onlineRandKernel
  infer_instance

/-- Maximum count on hyperedge `e` in reduced state `c`. -/
def edgeMax (M : MatchingModel V) (c : ReducedState M) (e : M.Edge) : ℕ :=
  (Finset.univ.filter (fun p : M.IncPair => p.edge = e)).sup c.count

/-- Formula for `edgeMax`. -/
theorem edgeMax_eq_sup (M : MatchingModel V) (c : ReducedState M) (e : M.Edge) :
    edgeMax M c e = (Finset.univ.filter (fun p : M.IncPair => p.edge = e)).sup c.count := by rfl

/-- Every incidence pair on `e` has count at most `edgeMax M c e`. -/
theorem count_le_edgeMax (M : MatchingModel V) (c : ReducedState M) (p : M.IncPair) :
    c.count p ≤ edgeMax M c p.edge :=
  Finset.le_sup (f := c.count) (Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩)

/-- `edgeMax` of the zero state is `0`. -/
@[simp]
theorem edgeMax_zero (M : MatchingModel V) (e : M.Edge) : edgeMax M 0 e = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun p _ => (ReducedState.zero_count M p).le)

/-- Deficit on a single hyperedge `e`: `∑_{p.edge = e} (edgeMax M c e - c.count p)`. -/
def edgeDeficit (M : MatchingModel V) (c : ReducedState M) (e : M.Edge) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), (edgeMax M c e - c.count p)

/-- Sum formula for `edgeDeficit`. -/
theorem edgeDeficit_eq_sum (M : MatchingModel V) (c : ReducedState M) (e : M.Edge) :
    edgeDeficit M c e =
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
        (edgeMax M c e - c.count p) := by rfl

/-- Total deficit potential `D(c) = ∑_{e ∈ E} edgeDeficit M c e`. -/
def stateDeficit (M : MatchingModel V) (c : ReducedState M) : ℕ :=
  ∑ e : M.Edge, edgeDeficit M c e

/-- `edgeDeficit M c e` is unchanged by `c.assignStep p` when `e ≠ p.edge`. -/
theorem edgeDeficit_assignStep_of_ne (M : MatchingModel V) (c : ReducedState M)
    (p : M.IncPair) {e : M.Edge} (he : e ≠ p.edge) :
    edgeDeficit M (c.assignStep p) e = edgeDeficit M c e := by
  have hcnt : ∀ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
      (c.assignStep p).count q = c.count q := by
    intro q hq
    have hqe : q.edge = e := (Finset.mem_filter.1 hq).2
    have hqp : q ≠ p := fun h => he (hqe.symm.trans (congrArg MatchingModel.IncPair.edge h))
    have hne : q.edge ≠ p.edge := hqe.symm ▸ he
    rw [c.assignStep_count p q, ite_eq_right hqp, ite_eq_right hne, Nat.sub_zero]
  have hmax : edgeMax M (c.assignStep p) e = edgeMax M c e := Finset.sup_congr rfl hcnt
  exact Finset.sum_congr rfl fun q hq => by rw [hmax, hcnt q hq]

/-- Assigning to a pair `p` with `c.count p < edgeMax M c p.edge` strictly decreases
`edgeDeficit M c p.edge`. -/
theorem edgeDeficit_assignStep_lt (M : MatchingModel V) (c : ReducedState M)
    (p : M.IncPair) (hlt : c.count p < edgeMax M c p.edge) :
    edgeDeficit M (c.assignStep p) p.edge < edgeDeficit M c p.edge := by
  let s := Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge)
  let flag := c.assignMatchFlag p
  have hflag_le : ∀ q ∈ s, flag ≤ (if q = p then c.count q + 1 else c.count q) := fun q hq =>
    c.assignMatchFlag_le p q (Finset.mem_filter.1 hq).2
  have hmax_e₀ : edgeMax M (c.assignStep p) p.edge = edgeMax M c p.edge - flag := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun q hq => ?_
      have hqe : q.edge = p.edge := (Finset.mem_filter.1 hq).2
      rw [c.assignStep_count p q, ite_eq_left hqe]
      have hle_max : (if q = p then c.count q + 1 else c.count q) ≤ edgeMax M c p.edge := by
        by_cases hqp : q = p
        · subst hqp; simp only [↓reduceIte]; omega
        · simp only [hqp, ↓reduceIte]; exact Finset.le_sup (f := c.count) hq
      exact Nat.sub_le_sub_right hle_max flag
    · obtain ⟨qmax, hqmax_s, hqmax_eq⟩ := Finset.exists_mem_eq_sup s
        ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩⟩ c.count
      have hqmax_e : qmax.edge = p.edge := (Finset.mem_filter.1 hqmax_s).2
      have hle : (c.assignStep p).count qmax ≤ edgeMax M (c.assignStep p) p.edge :=
        Finset.le_sup (f := (c.assignStep p).count) hqmax_s
      rw [c.assignStep_count p qmax, ite_eq_left hqmax_e] at hle
      have hge : c.count qmax - flag ≤
          (if qmax = p then c.count qmax + 1 else c.count qmax) - flag :=
        Nat.sub_le_sub_right (by split_ifs <;> omega) flag
      have hmax_eq : edgeMax M c p.edge = c.count qmax := hqmax_eq
      rw [hmax_eq]
      exact hge.trans hle
  have hdiff_q : ∀ q ∈ s,
      edgeMax M (c.assignStep p) p.edge - (c.assignStep p).count q =
        (edgeMax M c p.edge - c.count q) - if q = p then 1 else 0 := by
    intro q hq
    have hqe : q.edge = p.edge := (Finset.mem_filter.1 hq).2
    rw [hmax_e₀, c.assignStep_count p q, ite_eq_left hqe]
    have hle1 := hflag_le q hq
    have hle2 : c.count q ≤ edgeMax M c p.edge := Finset.le_sup (f := c.count) hq
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte] at hle1 ⊢
      omega
    · simp only [hqp, ↓reduceIte] at hle1 ⊢
      omega
  unfold edgeDeficit
  refine Finset.sum_lt_sum (fun q hq => by rw [hdiff_q q hq]; exact Nat.sub_le _ _) ?_
  refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩, ?_⟩
  rw [hdiff_q p (Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩)]
  simp only [↓reduceIte]
  omega

/-- Assigning to `p` with `c.count p < edgeMax M c p.edge` strictly decreases `stateDeficit`. -/
theorem stateDeficit_assignStep_lt (M : MatchingModel V) (c : ReducedState M)
    (p : M.IncPair) (hlt : c.count p < edgeMax M c p.edge) :
    stateDeficit M (c.assignStep p) < stateDeficit M c := by
  unfold stateDeficit
  refine Finset.sum_lt_sum (fun e _ => ?_)
    ⟨p.edge, Finset.mem_univ p.edge, edgeDeficit_assignStep_lt M c p hlt⟩
  by_cases he : e = p.edge
  · subst he; exact (edgeDeficit_assignStep_lt M c p hlt).le
  · rw [edgeDeficit_assignStep_of_ne M c p he]

/-- Under `onlineRandKernel M hOnl`, every reduced state `c` reaches `0`. -/
theorem onlineRandKernel_reaches_zero (M : MatchingModel V) (hOnl : OnlCond M)
    (c : ReducedState M) : (onlineRandKernel M hOnl).Reaches c 0 := by
  let rule := (exists_onlcond_rule_with_gap M hOnl).choose
  let εG := (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose
  have hεpos : 0 < εG := (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.1
  have hrule : ∀ d, IsAssignmentRate M (rule d) :=
    (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.2.1
  have hgap : ∀ d p, p ∈ d.support →
      rule d p - edgeRate (rule d) p.edge / (M.edgeCard p.edge : ℝ) ≤ -εG :=
    (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.2.2
  suffices h : ∀ D : ℕ, ∀ d : ReducedState M, stateDeficit M d = D →
      (onlineRandKernel M hOnl).Reaches d 0 from h (stateDeficit M c) c rfl
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; exact Kernel.Reaches.refl 0
    · have hneg : ∑ p : M.IncPair,
          rule d p * ((M.edgeCard p.edge : ℝ) * (d.count p : ℝ) - (d.edgeSum p.edge : ℝ)) < 0 := by
        have h1 := sum_rate_lyapunovPlus_diff M d (rule d)
        have h2 : ∑ p : M.IncPair, rule d p *
            ((M.edgeCard p.edge : ℝ) * (d.count p : ℝ) - (d.edgeSum p.edge : ℝ)) =
            ∑ p ∈ d.support, (d.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
              (rule d p - edgeRate (rule d) p.edge / (M.edgeCard p.edge : ℝ)) := by
          have hadd :
              ∑ p : M.IncPair, rule d p *
                (lyapunovPlusState M (d.assignStep p) - lyapunovPlusState M d) =
              (∑ p : M.IncPair, rule d p *
                ((M.edgeCard p.edge : ℝ) * (d.count p : ℝ) - (d.edgeSum p.edge : ℝ))) +
              (∑ p : M.IncPair, rule d p * (((M.edgeCard p.edge : ℝ) - 1) / 2)) := by
            simp_rw [lyapunovPlusState_assignStep, mul_add]
            rw [Finset.sum_add_distrib]
          linarith
        rw [h2]
        have hsup_ne : d.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hd0
          ext p
          have hnot : p ∉ d.support := hemp ▸ Finset.notMem_empty p
          simp only [ReducedState.mem_support, not_lt, Nat.le_zero] at hnot
          exact hnot
        obtain ⟨p₀, hp₀⟩ := hsup_ne
        have hterm_le : ∀ p ∈ d.support,
            (d.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
              (rule d p - edgeRate (rule d) p.edge / (M.edgeCard p.edge : ℝ)) ≤ 0 := by
          intro p hp
          have h1' : 0 ≤ (d.count p : ℝ) * (M.edgeCard p.edge : ℝ) := by positivity
          have h2' : rule d p - edgeRate (rule d) p.edge / (M.edgeCard p.edge : ℝ) ≤ 0 :=
            (hgap d p hp).trans (by linarith)
          exact mul_nonpos_of_nonneg_of_nonpos h1' h2'
        have hterm_lt : (d.count p₀ : ℝ) * (M.edgeCard p₀.edge : ℝ) *
            (rule d p₀ - edgeRate (rule d) p₀.edge / (M.edgeCard p₀.edge : ℝ)) < 0 := by
          have hcpos : (0 : ℝ) < (d.count p₀ : ℝ) :=
            Nat.cast_pos.2 ((ReducedState.mem_support d p₀).1 hp₀)
          have hepos : (0 : ℝ) < (M.edgeCard p₀.edge : ℝ) := M.edgeCard_cast_pos p₀.edge
          have hgaplt : rule d p₀ - edgeRate (rule d) p₀.edge / (M.edgeCard p₀.edge : ℝ) < 0 :=
            lt_of_le_of_lt (hgap d p₀ hp₀) (by linarith)
          exact mul_neg_of_pos_of_neg (mul_pos hcpos hepos) hgaplt
        calc
          ∑ p ∈ d.support, (d.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
              (rule d p - edgeRate (rule d) p.edge / (M.edgeCard p.edge : ℝ))
              < ∑ _p ∈ d.support, (0 : ℝ) := Finset.sum_lt_sum hterm_le ⟨p₀, hp₀, hterm_lt⟩
          _ = 0 := Finset.sum_const_zero
      have hex_p : ∃ p : M.IncPair, 0 < rule d p ∧
          (M.edgeCard p.edge : ℝ) * (d.count p : ℝ) < (d.edgeSum p.edge : ℝ) := by
        by_contra hno
        push Not at hno
        have hge0 : 0 ≤ ∑ p : M.IncPair, rule d p *
            ((M.edgeCard p.edge : ℝ) * (d.count p : ℝ) - (d.edgeSum p.edge : ℝ)) := by
          refine Finset.sum_nonneg fun p _ => ?_
          by_cases hp : rule d p = 0
          · simp [hp]
          · have hppos : 0 < rule d p := lt_of_le_of_ne ((hrule d).nonneg p) (Ne.symm hp)
            exact mul_nonneg hppos.le (sub_nonneg.2 (hno p hppos))
        linarith
      obtain ⟨p, hppos, hplt⟩ := hex_p
      have hlt_max : d.count p < edgeMax M d p.edge := by
        by_contra hge
        push Not at hge
        have hsum_le : d.edgeSum p.edge ≤ M.edgeCard p.edge * d.count p := by
          rw [d.edgeSum_eq_sum]
          calc
            ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), d.count q
                ≤ ∑ _q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), d.count p :=
                  Finset.sum_le_sum fun q hq =>
                    (Finset.le_sup (f := d.count) hq).trans hge
            _ = M.edgeCard p.edge * d.count p := by
                  rw [Finset.sum_const, M.card_incPair_edge, smul_eq_mul]
        have hcast : (d.edgeSum p.edge : ℝ) ≤ (M.edgeCard p.edge : ℝ) * (d.count p : ℝ) := by
          exact_mod_cast hsum_le
        linarith
      have hreach1 : (onlineRandKernel M hOnl).Reaches d (d.assignStep p) := by
        rw [Kernel.reaches_def]
        refine ⟨1, ?_⟩
        rw [pow_one]
        exact onlineRuleKernel_step_pos M rule hrule d p hppos
      exact hreach1.trans (ih (stateDeficit M (d.assignStep p))
        (hd ▸ stateDeficit_assignStep_lt M d p hlt_max) (d.assignStep p) rfl)

/-- General Foster stabilization theorem for any stationary online assignment rule satisfying
uniform linear negative drift in `L_+` and universal reachability of `0`. -/
theorem foster_of_online_rule_drift (M : MatchingModel V)
    (rule : ReducedState M → (M.IncPair → ℝ))
    (hrule : ∀ c, IsAssignmentRate M (rule c))
    (εG : ℝ) (hεpos : 0 < εG)
    (hdrift : ∀ c : ReducedState M,
      ∑ p : M.IncPair, rule c p *
        (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) ≤
      (Fintype.card V : ℝ) / 2 - εG * (c.l1Norm : ℝ))
    (hreach : ∀ c : ReducedState M, (onlineRuleKernel M rule hrule).Reaches c 0) :
    (onlineRuleKernel M rule hrule).IsPositiveRecurrent 0 ∧ IsOnlineStabilizable M := by
  let Vfn : ReducedState M → ℝ≥0∞ := fun c => ENNReal.ofReal (lyapunovPlusState M c)
  have hVfin : ∀ c, Vfn c ≠ ∞ := fun _ => ENNReal.ofReal_ne_top
  let Mjump : ℝ≥0∞ := ENNReal.ofReal ((Fintype.card V : ℝ) / 2)
  have hMfin : Mjump ≠ ∞ := ENNReal.ofReal_ne_top
  have hV_int : ∀ c : ReducedState M,
      ∫⁻ y, Vfn y ∂onlineRuleKernel M rule hrule c =
        ENNReal.ofReal (lyapunovPlusState M c +
          ∑ p : M.IncPair, rule c p *
            (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) := by
    intro c
    rw [lintegral_onlineRuleKernel]
    have hnonneg : ∀ p : M.IncPair,
        0 ≤ rule c p * lyapunovPlusState M (c.assignStep p) := fun p =>
      mul_nonneg ((hrule c).nonneg p) (lyapunovPlusState_nonneg M _)
    have hrew : ∀ p : M.IncPair,
        ENNReal.ofReal (rule c p) * Vfn (c.assignStep p) =
          ENNReal.ofReal (rule c p * lyapunovPlusState M (c.assignStep p)) := fun p =>
      (ENNReal.ofReal_mul ((hrule c).nonneg p)).symm
    simp_rw [hrew]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hnonneg p)]
    congr 1
    have hsplit :
        ∑ p : M.IncPair, rule c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) =
        (∑ p : M.IncPair, rule c p * lyapunovPlusState M (c.assignStep p)) -
          (∑ p : M.IncPair, rule c p) * lyapunovPlusState M c := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsplit, (hrule c).sum_eq_one, one_mul]
    ring
  have hstep_all : ∀ c : ReducedState M,
      ∫⁻ y, Vfn y ∂onlineRuleKernel M rule hrule c ≤ Vfn c + Mjump := by
    intro c
    rw [hV_int c]
    have hle : lyapunovPlusState M c +
        ∑ p : M.IncPair, rule c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) ≤
        lyapunovPlusState M c + (Fintype.card V : ℝ) / 2 := by
      have h1 := hdrift c
      have h2 : 0 ≤ εG * (c.l1Norm : ℝ) := mul_nonneg hεpos.le (Nat.cast_nonneg _)
      linarith
    calc
      ENNReal.ofReal (lyapunovPlusState M c + _)
          ≤ ENNReal.ofReal (lyapunovPlusState M c + (Fintype.card V : ℝ) / 2) :=
            ENNReal.ofReal_le_ofReal hle
      _ = Vfn c + Mjump := ENNReal.ofReal_add (lyapunovPlusState_nonneg M c) (by positivity)
  let R : ℕ := Nat.ceil (((Fintype.card V : ℝ) / 2 + 1) / εG)
  let F : Finset (ReducedState M) := (ReducedState.finite_setOf_l1Norm_le M R).toFinset
  have h0F : (0 : ReducedState M) ∈ F := by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ReducedState.l1Norm_zero]
    exact Nat.zero_le R
  have hdrift_out : ∀ c ∈ (Set.univ : Set (ReducedState M)), c ∉ (F : Set (ReducedState M)) →
      ∫⁻ y, Vfn y ∂onlineRuleKernel M rule hrule c + 1 ≤ Vfn c := by
    intro c _ hcF
    have hgt : R < c.l1Norm := by
      simp only [F, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hcF
      exact hcF
    have hR_ge : ((Fintype.card V : ℝ) / 2 + 1) / εG ≤ (c.l1Norm : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hgt.le)
    have hdrift_le : ∑ p : M.IncPair, rule c p *
        (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) ≤ -1 := by
      have hmul : (Fintype.card V : ℝ) / 2 + 1 ≤ εG * (c.l1Norm : ℝ) := by
        have := (div_le_iff₀ hεpos).1 hR_ge
        linarith
      linarith [hdrift c]
    have hsum_nonneg : 0 ≤ lyapunovPlusState M c +
        ∑ p : M.IncPair, rule c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) := by
      have hsplit :
          lyapunovPlusState M c + ∑ p : M.IncPair, rule c p *
            (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) =
          ∑ p : M.IncPair, rule c p * lyapunovPlusState M (c.assignStep p) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (hrule c).sum_eq_one, one_mul]
        ring
      rw [hsplit]
      exact Finset.sum_nonneg fun p _ =>
        mul_nonneg ((hrule c).nonneg p) (lyapunovPlusState_nonneg M _)
    rw [hV_int c, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hsum_nonneg zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨⟨B, hBfin, hbound⟩, hposRec⟩ := foster_hittingTime_singleton_lt_top
    (onlineRuleKernel M rule hrule) Vfn hVfin F Set.univ
    ((Kernel.isClosedSet_def _ _).2 fun _ _ => by simp)
    h0F (Set.mem_univ 0) 1 Mjump zero_lt_one ENNReal.one_ne_top hMfin
    hdrift_out (fun c _ _ => hstep_all c) (fun y _ _ => hreach y)
  refine ⟨hposRec, isOnlineStabilizable_of_rule M rule hrule Vfn hVfin 1 Mjump B
    zero_lt_one hMfin hBfin hstep_all (fun c => hbound c (Set.mem_univ c))⟩

/-- **Lemma 3.2 (`main.tex:402-470`)**:
Condition `(eq:onlcond)` is sufficient for stability within the class of online assignment
policies: the stationary size-based randomized online assignment chain `onlineRandKernel M hOnl`
is positive recurrent at `0` and stabilizes `M`. -/
theorem lemma_sufficiency_online_assignment (M : MatchingModel V) (hOnl : OnlCond M) :
    (onlineRandKernel M hOnl).IsPositiveRecurrent 0 ∧ IsOnlineStabilizable M := by
  let rule := (exists_onlcond_rule_with_gap M hOnl).choose
  let εG := (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose
  have hεpos : 0 < εG := (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.1
  have hrule : ∀ c, IsAssignmentRate M (rule c) :=
    (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.2.1
  have hgap : ∀ c p, p ∈ c.support →
      rule c p - edgeRate (rule c) p.edge / (M.edgeCard p.edge : ℝ) ≤ -εG :=
    (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.2.2
  exact foster_of_online_rule_drift M rule hrule εG hεpos
    (fun c => drift_le_of_gap M c (hrule c) hεpos (hgap c))
    (onlineRandKernel_reaches_zero M hOnl)

end Papers.arxiv_2607_23778

end
