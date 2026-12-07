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

public import Papers.arxiv_2607_23778.Reassignment
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_23778.Foster

/-!
# General Policies, Equivalence of Criteria, and Theorem 4.1 / 5.1 (Sections 4 & 5)

This module completes Sections 4 and 5 of Doan Dai Nguyen and Ana Bušić, *Stability in stochastic
hypergraph matching I: necessary and sufficient criteria* (`arXiv:2607.23778`,
`main.tex:587-745`).

## Main results

* `exists_nonneg_conservation_of_gencond`: Foster positive recurrence and invariant-measure flow
  conservation yielding a nonnegative solution `A λ = μ` from `(eq:gencond)` (`main.tex:644-685`).
* `lemma_gencond_implies_inccond` (Lemma 5.1, `main.tex:641-691`): `GenCond M → IncCond M`.
* `theorem_equivalence_onlcond_gencond_inccond` (Theorem 5.1, `main.tex:738-741`):
  `OnlCond M ↔ GenCond M ↔ IncCond M`.
* `lemma_sufficiency_general_policies` (Lemma 4.2, `main.tex:592-595`): `GenCond M →
  IsStabilizable M`.
* `theorem_necessity_and_sufficiency_of_gencond` (Theorem 4.1, `main.tex:598-605`):
  `IsStabilizable M ↔ GenCond M`, `IsStabilizable M ↔ IsOnlineStabilizable M`, and
  `L_+`-MaxWeight stabilization whenever every hyperedge has cardinality at least `2`.
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Flow conservation from `(eq:gencond)` via Foster positive recurrence (`main.tex:644-685`) -/

/-- Under `(eq:gencond)`, the incidence flow equation `A λ = μ` admits a nonnegative solution
`λ ≥ 0` (`main.tex:644-685`). Proved by running a modified stationary reassignment Markov chain
with `α̃ = 1` on a finite core `F`, finding a positive recurrent state `x* ∈ F` via Foster's
criterion, and integrating the exact `ℝ≥0∞` vertex-count balance against `cycleOccupation x*`. -/
theorem exists_nonneg_conservation_of_gencond (M : MatchingModel V) (hGen : GenCond M) :
    ∃ lam : M.Edge → ℝ, (∀ e : M.Edge, 0 ≤ lam e) ∧
      M.incidenceMatrix.mulVec lam = M.arrivalRate := by
  classical
  obtain ⟨νRule, γRule, αRule, εG, hεG_pos, hνRule, hγRule, hαRule, hgap⟩ :=
    exists_gencond_rules_with_gap M hGen
  let R : ℕ := Nat.ceil (((Fintype.card V : ℝ) + 1) / εG)
  let F : Finset (ReducedState M) := (ReducedState.finite_setOf_l1Norm_le M R).toFinset
  have h0F : (0 : ReducedState M) ∈ F := by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ReducedState.l1Norm_zero]
    exact Nat.zero_le R
  have hFne : F.Nonempty := ⟨0, h0F⟩
  -- Modified rules: pure online assignment `(α = 1, γ = 0, ν = νRule 0)` on `F`; `(αRule, νRule,
  -- γRule)` outside `F`.
  let αTilde : ReducedState M → ℝ := fun c => if c ∈ F then 1 else αRule c
  let νTilde : ReducedState M → (M.IncPair → ℝ) := fun c => if c ∈ F then νRule 0 else νRule c
  let γTilde : ReducedState M → (ReassignTriple M → ℝ) := fun c => if c ∈ F then 0 else γRule c
  have hαT : ∀ c, 0 ≤ αTilde c ∧ αTilde c ≤ 1 := fun c => by
    dsimp [αTilde]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hαRule c
  have hνT : ∀ c, IsAssignmentRate M (νTilde c) := fun c => by
    dsimp [νTilde]; split_ifs
    · exact hνRule 0
    · exact hνRule c
  have hγT : ∀ c, IsReassignmentRate M c.support (γTilde c) := fun c => by
    dsimp [γTilde]; split_ifs
    · exact isReassignmentRate_zero M c.support
    · exact hγRule c
  -- Build the one-step PMF on `Act := Option (M.IncPair ⊕ ReassignTriple M)`.
  let Act := Option (M.IncPair ⊕ ReassignTriple M)
  let _ : MeasurableSpace Act := ⊤
  have _ : DiscreteMeasurableSpace Act := ⟨fun _ => trivial⟩
  let wt : ReducedState M → Act → ℝ := fun c a =>
    match a with
    | some (Sum.inl p) => αTilde c * νTilde c p
    | some (Sum.inr t) => (1 - αTilde c) * γTilde c t
    | none => (1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t)
  have hwt_nn : ∀ c a, 0 ≤ wt c a := by
    intro c a
    rcases (isReassignmentRate_iff M c.support (γTilde c)).1 (hγT c) with ⟨hγnn, _, hγsum⟩
    cases a with
    | none => exact mul_nonneg (by linarith [(hαT c).2]) (by linarith)
    | some x =>
      cases x with
      | inl p => exact mul_nonneg (hαT c).1 ((hνT c).nonneg p)
      | inr t => exact mul_nonneg (by linarith [(hαT c).2]) (hγnn t)
  have hwt_sum : ∀ c, ∑ a : Act, wt c a = 1 := by
    intro c
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [wt]
    rw [← Finset.mul_sum, ← Finset.mul_sum, (hνT c).sum_eq_one]
    ring
  let actPMF : ReducedState M → PMF Act := fun c =>
    PMF.ofFintype (fun a => ENNReal.ofReal (wt c a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hwt_nn c a), hwt_sum c, ENNReal.ofReal_one])
  let stepAct : ReducedState M → Act → ReducedState M := fun c a =>
    match a with
    | some (Sum.inl p) => c.assignStep p
    | some (Sum.inr t) => c.reassignStep t
    | none => c
  let tildeκ : Kernel (ReducedState M) (ReducedState M) :=
    Kernel.ofPMF fun c => (actPMF c).map (stepAct c)
  have _ : IsMarkovKernel tildeκ := by dsimp [tildeκ]; infer_instance
  -- Expectation formula under `tildeκ c`.
  have hlintegral_κ : ∀ (c : ReducedState M) (f : ReducedState M → ℝ≥0∞),
      ∫⁻ y, f y ∂tildeκ c =
        (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) * f (c.assignStep p)) +
        (∑ t : ReassignTriple M,
          ENNReal.ofReal ((1 - αTilde c) * γTilde c t) * f (c.reassignStep t)) +
        ENNReal.ofReal ((1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t)) * f c := by
    intro c f
    dsimp [tildeκ]
    rw [Kernel.ofPMF_apply, ← PMF.toMeasure_map _ _ (fun _ _ => .of_discrete),
      lintegral_map (fun _ _ => .of_discrete) (fun _ _ => .of_discrete),
      PMF.lintegral_toMeasure _ (fun _ _ => .of_discrete), tsum_fintype,
      Fintype.sum_option, Fintype.sum_sum_type]
    simp only [actPMF, PMF.ofFintype_apply, stepAct, wt]
    ac_rfl
  -- Real `L_+` expectation identity for `Vfn c := ENNReal.ofReal (lyapunovPlusState M c)`.
  let Vfn : ReducedState M → ℝ≥0∞ := fun c => ENNReal.ofReal (lyapunovPlusState M c)
  have hVfin : ∀ c, Vfn c ≠ ∞ := fun _ => ENNReal.ofReal_ne_top
  have hV_int : ∀ c : ReducedState M,
      ∫⁻ y, Vfn y ∂tildeκ c =
        ENNReal.ofReal (lyapunovPlusState M c +
          αTilde c * (∑ p : M.IncPair, νTilde c p *
            (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) +
          (1 - αTilde c) * (∑ t : ReassignTriple M, γTilde c t *
            (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c))) := by
    intro c
    dsimp [tildeκ]
    rw [Kernel.ofPMF_apply, ← PMF.toMeasure_map _ _ (fun _ _ => .of_discrete),
      lintegral_map (fun _ _ => .of_discrete) (fun _ _ => .of_discrete),
      PMF.lintegral_toMeasure _ (fun _ _ => .of_discrete), tsum_fintype]
    have hrew : ∀ a : Act,
        actPMF c a * Vfn (stepAct c a) =
          ENNReal.ofReal (wt c a * lyapunovPlusState M (stepAct c a)) :=
      fun a => by
        simp only [actPMF, PMF.ofFintype_apply, Vfn]
        exact (ENNReal.ofReal_mul (hwt_nn c a)).symm
    simp_rw [hrew]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hwt_nn c a)
      (lyapunovPlusState_nonneg M _))]
    congr 1
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hsum_act :
        (∑ p : M.IncPair, (αTilde c * νTilde c p) * lyapunovPlusState M (c.assignStep p)) +
        (∑ t : ReassignTriple M,
          ((1 - αTilde c) * γTilde c t) * lyapunovPlusState M (c.reassignStep t)) +
        ((1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t)) * lyapunovPlusState M c =
        lyapunovPlusState M c +
          αTilde c * (∑ p : M.IncPair, νTilde c p *
            (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) +
          (1 - αTilde c) * (∑ t : ReassignTriple M, γTilde c t *
            (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)) := by
      have h1 : ∑ p : M.IncPair, νTilde c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) =
          (∑ p : M.IncPair, νTilde c p * lyapunovPlusState M (c.assignStep p)) -
            lyapunovPlusState M c := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (hνT c).sum_eq_one, one_mul]
      have h2 : ∑ t : ReassignTriple M, γTilde c t *
          (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c) =
          (∑ t : ReassignTriple M, γTilde c t * lyapunovPlusState M (c.reassignStep t)) -
            (∑ t : ReassignTriple M, γTilde c t) * lyapunovPlusState M c := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_mul]
      have hm1 : ∑ p : M.IncPair, (αTilde c * νTilde c p) * lyapunovPlusState M (c.assignStep p) =
          αTilde c * ∑ p : M.IncPair, νTilde c p * lyapunovPlusState M (c.assignStep p) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      have hm2 : ∑ t : ReassignTriple M,
          ((1 - αTilde c) * γTilde c t) * lyapunovPlusState M (c.reassignStep t) =
          (1 - αTilde c) * ∑ t : ReassignTriple M,
            γTilde c t * lyapunovPlusState M (c.reassignStep t) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      rw [h1, h2, hm1, hm2]
      ring
    dsimp [wt, stepAct]
    linarith
  -- Real drift bound outside `F`: `drift c ≤ |V| - εG * c.l1Norm`.
  have hdrift_real_out : ∀ c : ReducedState M, c ∉ F →
      αTilde c * (∑ p : M.IncPair, νTilde c p *
        (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) +
      (1 - αTilde c) * (∑ t : ReassignTriple M, γTilde c t *
        (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)) ≤
      (Fintype.card V : ℝ) - εG * (c.l1Norm : ℝ) := by
    intro c hcF
    have hαeq : αTilde c = αRule c := by simp [αTilde, hcF]
    have hνeq : νTilde c = νRule c := by simp [νTilde, hcF]
    have hγeq : γTilde c = γRule c := by simp [γTilde, hcF]
    rw [hαeq, hνeq, hγeq]
    have h1 := sum_rate_lyapunovPlus_diff M c (νRule c)
    have h1c := sum_rate_edgeCard_le M (hνRule c)
    have h2 := sum_reassign_lyapunovPlus_diff_le M c (hγRule c)
    have hcomb :
        αRule c * (∑ p : M.IncPair, νRule c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) +
        (1 - αRule c) * (∑ t : ReassignTriple M, γRule c t *
          (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)) ≤
        (Fintype.card V : ℝ) +
        ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
          (αRule c * (νRule c p - edgeRate (νRule c) p.edge / (M.edgeCard p.edge : ℝ)) +
          (1 - αRule c) * (netReassignment (γRule c) p -
            edgeNetReassignment (γRule c) p.edge / (M.edgeCard p.edge : ℝ))) := by
      have ha : αRule c * (∑ p : M.IncPair, νRule c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) ≤
          αRule c * ((Fintype.card V : ℝ) +
            ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
              (νRule c p - edgeRate (νRule c) p.edge / (M.edgeCard p.edge : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (hαRule c).1
        rw [h1]
        have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
        linarith
      have hb : (1 - αRule c) * (∑ t : ReassignTriple M, γRule c t *
          (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)) ≤
          (1 - αRule c) * ((Fintype.card V : ℝ) +
            ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
              (netReassignment (γRule c) p -
                edgeNetReassignment (γRule c) p.edge / (M.edgeCard p.edge : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by linarith [(hαRule c).2])
      have hmerge :
          αRule c * (∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
            (νRule c p - edgeRate (νRule c) p.edge / (M.edgeCard p.edge : ℝ))) +
          (1 - αRule c) * (∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
            (netReassignment (γRule c) p -
              edgeNetReassignment (γRule c) p.edge / (M.edgeCard p.edge : ℝ))) =
          ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
            (αRule c * (νRule c p - edgeRate (νRule c) p.edge / (M.edgeCard p.edge : ℝ)) +
            (1 - αRule c) * (netReassignment (γRule c) p -
              edgeNetReassignment (γRule c) p.edge / (M.edgeCard p.edge : ℝ))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      linarith
    have hgap_sum :
        ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
          (αRule c * (νRule c p - edgeRate (νRule c) p.edge / (M.edgeCard p.edge : ℝ)) +
          (1 - αRule c) * (netReassignment (γRule c) p -
            edgeNetReassignment (γRule c) p.edge / (M.edgeCard p.edge : ℝ))) ≤
        -εG * (c.l1Norm : ℝ) := by
      have hle1 :
          ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
            (αRule c * (νRule c p - edgeRate (νRule c) p.edge / (M.edgeCard p.edge : ℝ)) +
            (1 - αRule c) * (netReassignment (γRule c) p -
              edgeNetReassignment (γRule c) p.edge / (M.edgeCard p.edge : ℝ))) ≤
          ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) * (-εG) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hgap c p hp) (by positivity)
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
    linarith
  -- Real drift bound on `F`: since `c ∈ F` has `c.l1Norm ≤ R`, bound drift uniformly by `M_F`.
  let MF : ℝ := (Fintype.card V : ℝ) * (R : ℝ) + (Fintype.card V : ℝ)
  have hMF_nn : 0 ≤ MF := by positivity
  have hdrift_real_in : ∀ c ∈ F,
      αTilde c * (∑ p : M.IncPair, νTilde c p *
        (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) +
      (1 - αTilde c) * (∑ t : ReassignTriple M, γTilde c t *
        (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)) ≤ MF := by
    intro c hcF
    have hαeq : αTilde c = 1 := by simp [αTilde, hcF]
    have hνeq : νTilde c = νRule 0 := by simp [νTilde, hcF]
    have hcR : c.l1Norm ≤ R := by
      simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hcF
      exact hcF
    rw [hαeq, hνeq, sub_self, zero_mul, add_zero, one_mul]
    have hstep_le : ∀ p : M.IncPair,
        lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c ≤ MF := by
      intro p
      rw [lyapunovPlusState_assignStep]
      have hc_le : (c.count p : ℝ) ≤ (R : ℝ) := by
        have h1 : c.count p ≤ c.l1Norm := by
          rw [c.l1Norm_eq_sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        exact_mod_cast h1.trans hcR
      have he_le : (M.edgeCard p.edge : ℝ) ≤ (Fintype.card V : ℝ) :=
        Nat.cast_le.2 (M.edgeCard_le_card p.edge)
      have hmul : (M.edgeCard p.edge : ℝ) * (c.count p : ℝ) ≤ (Fintype.card V : ℝ) * (R : ℝ) :=
        mul_le_mul he_le hc_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hsum_nn : (0 : ℝ) ≤ (c.edgeSum p.edge : ℝ) := Nat.cast_nonneg _
      dsimp [MF]
      linarith
    calc
      ∑ p : M.IncPair, νRule 0 p * (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)
          ≤ ∑ p : M.IncPair, νRule 0 p * MF :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hstep_le p)
              ((hνRule 0).nonneg p)
      _ = (∑ p : M.IncPair, νRule 0 p) * MF := (Finset.sum_mul _ _ _).symm
      _ = MF := by rw [(hνRule 0).sum_eq_one, one_mul]
  -- Nonnegativity of `L_+(c) + expected drift`.
  have hsum_nn : ∀ c : ReducedState M,
      0 ≤ lyapunovPlusState M c +
        αTilde c * (∑ p : M.IncPair, νTilde c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) +
        (1 - αTilde c) * (∑ t : ReassignTriple M, γTilde c t *
          (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)) := by
    intro c
    have heq : lyapunovPlusState M c +
        αTilde c * (∑ p : M.IncPair, νTilde c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)) +
        (1 - αTilde c) * (∑ t : ReassignTriple M, γTilde c t *
          (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)) =
        ∑ a : Act, wt c a * lyapunovPlusState M (stepAct c a) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 : ∑ p : M.IncPair, νTilde c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) =
          (∑ p : M.IncPair, νTilde c p * lyapunovPlusState M (c.assignStep p)) -
            lyapunovPlusState M c := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (hνT c).sum_eq_one, one_mul]
      have h2 : ∑ t : ReassignTriple M, γTilde c t *
          (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c) =
          (∑ t : ReassignTriple M, γTilde c t * lyapunovPlusState M (c.reassignStep t)) -
            (∑ t : ReassignTriple M, γTilde c t) * lyapunovPlusState M c := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_mul]
      have hm1 : ∑ p : M.IncPair, (αTilde c * νTilde c p) * lyapunovPlusState M (c.assignStep p) =
          αTilde c * ∑ p : M.IncPair, νTilde c p * lyapunovPlusState M (c.assignStep p) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      have hm2 : ∑ t : ReassignTriple M,
          ((1 - αTilde c) * γTilde c t) * lyapunovPlusState M (c.reassignStep t) =
          (1 - αTilde c) * ∑ t : ReassignTriple M,
            γTilde c t * lyapunovPlusState M (c.reassignStep t) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      dsimp [wt, stepAct]
      rw [h1, h2, hm1, hm2]
      ring
    rw [heq]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hwt_nn c a) (lyapunovPlusState_nonneg M _)
  -- Verify Foster hypotheses for `exists_isPositiveRecurrent_of_foster`.
  have hdrift_foster : ∀ c : ReducedState M, c ∉ (F : Set (ReducedState M)) →
      ∫⁻ y, Vfn y ∂tildeκ c + 1 ≤ Vfn c := by
    intro c hcF
    have hgt : R < c.l1Norm := by
      simp only [F, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hcF
      exact hcF
    have hR_ge : ((Fintype.card V : ℝ) + 1) / εG ≤ (c.l1Norm : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hgt.le)
    have hmul : (Fintype.card V : ℝ) + 1 ≤ εG * (c.l1Norm : ℝ) := by
      have := (div_le_iff₀ hεG_pos).1 hR_ge
      linarith
    have hd := hdrift_real_out c hcF
    rw [hV_int c, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hsum_nn c) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hstepF : ∀ c ∈ F, ∫⁻ y, Vfn y ∂tildeκ c ≤ Vfn c + ENNReal.ofReal MF := by
    intro c hcF
    rw [hV_int c, ← ENNReal.ofReal_add (lyapunovPlusState_nonneg M c) hMF_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith [hdrift_real_in c hcF])
  obtain ⟨xStar, hxStarF, hposRec⟩ := exists_isPositiveRecurrent_of_foster tildeκ Vfn hVfin F hFne
    1 (ENNReal.ofReal MF) zero_lt_one ENNReal.one_ne_top ENNReal.ofReal_ne_top
    hdrift_foster hstepF
  -- Global drift inequality for `lintegral_cycleOccupation_le_of_drift` with `g c = c.l1Norm`.
  let M0 : ℝ := MF + εG * (R : ℝ)
  have hM0_nn : 0 ≤ M0 := by positivity
  have hdrift_global : ∀ c : ReducedState M,
      ∫⁻ y, Vfn y ∂tildeκ c + ENNReal.ofReal εG * (c.l1Norm : ℝ≥0∞) ≤
        Vfn c + ENNReal.ofReal M0 := by
    intro c
    have hcoe : ENNReal.ofReal εG * (c.l1Norm : ℝ≥0∞) = ENNReal.ofReal (εG * (c.l1Norm : ℝ)) := by
      rw [ENNReal.ofReal_mul hεG_pos.le, ENNReal.ofReal_natCast]
    rw [hV_int c, hcoe, ← ENNReal.ofReal_add (hsum_nn c) (by positivity),
      ← ENNReal.ofReal_add (lyapunovPlusState_nonneg M c) hM0_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hcF : c ∈ F
    · have hcR : (c.l1Norm : ℝ) ≤ (R : ℝ) := by
        simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hcF
        exact_mod_cast hcF
      have hd := hdrift_real_in c hcF
      have hmul : εG * (c.l1Norm : ℝ) ≤ εG * (R : ℝ) := mul_le_mul_of_nonneg_left hcR hεG_pos.le
      dsimp [M0]
      linarith
    · have hd := hdrift_real_out c hcF
      have h1 : (Fintype.card V : ℝ) ≤ MF := by dsimp [MF]; nlinarith
      have hεR : 0 ≤ εG * (R : ℝ) := by positivity
      dsimp [M0]
      linarith
  let π : Measure (ReducedState M) := tildeκ.cycleOccupation xStar
  have hinv : tildeκ.Invariant π := hposRec.invariant_cycleOccupation
  have hπ_univ_lt : π Set.univ < ∞ := by
    rw [Kernel.cycleOccupation_univ]
    exact (Kernel.isPositiveRecurrent_iff tildeκ xStar).1 hposRec
  have hπ_xStar : π {xStar} = 1 := Kernel.cycleOccupation_singleton_self tildeκ xStar
  have hl1_lt : ∫⁻ c, (c.l1Norm : ℝ≥0∞) ∂π < ∞ := by
    have hbound := lintegral_cycleOccupation_le_of_drift tildeκ Vfn
      (fun c => (c.l1Norm : ℝ≥0∞)) (ENNReal.ofReal εG) (ENNReal.ofReal M0) hdrift_global xStar
    have hRHS_lt : Vfn xStar + ENNReal.ofReal M0 * tildeκ.meanReturnTime xStar < ∞ := by
      rw [lt_top_iff_ne_top]
      exact ENNReal.add_ne_top.2 ⟨hVfin xStar, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((Kernel.isPositiveRecurrent_iff tildeκ xStar).1 hposRec).ne⟩
    have hmul_lt : ENNReal.ofReal εG * ∫⁻ c, (c.l1Norm : ℝ≥0∞) ∂π < ∞ :=
      lt_of_le_of_lt hbound hRHS_lt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hεG_pos).ne'] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  -- Exact one-step `ℝ≥0∞` vertex-count conservation identity for every `v : V`.
  let Zv : V → ReducedState M → ℝ≥0∞ := fun v c =>
    ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), (c.count p : ℝ≥0∞)
  have hZv_assign : ∀ (v : V) (c : ReducedState M) (p : M.IncPair),
      Zv v (c.assignStep p) + (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0) =
        Zv v c + (if p.vertex = v then 1 else 0) := by
    intro v c p
    have hcast : ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v),
          (c.assignStep p).count q + if v ∈ p.edge.1 then c.assignMatchFlag p else 0 : ℕ) :
          ℝ≥0∞) =
        ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), c.count q +
          if p.vertex = v then 1 else 0 : ℕ) : ℝ≥0∞) :=
      congrArg Nat.cast (ReducedState.vertexCount_assignStep v c p)
    simpa [Zv, apply_ite] using hcast
  have hZv_reassign : ∀ (v : V) (c : ReducedState M) (t : ReassignTriple M),
      Zv v (c.reassignStep t) + (if v ∈ t.dst.1 then (c.reassignMatchFlag t : ℝ≥0∞) else 0) =
        Zv v c := by
    intro v c t
    have hcast : ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v),
          (c.reassignStep t).count q + if v ∈ t.dst.1 then c.reassignMatchFlag t else 0 : ℕ) :
          ℝ≥0∞) =
        ((∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), c.count q : ℕ) : ℝ≥0∞) :=
      congrArg Nat.cast (ReducedState.vertexCount_reassignStep v c t)
    simpa [Zv, apply_ite] using hcast
  -- Expected one-step match rate per edge `e`.
  let matchRate : ReducedState M → M.Edge → ℝ≥0∞ := fun c e =>
    (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
      ENNReal.ofReal (αTilde c * νTilde c p) * (c.assignMatchFlag p : ℝ≥0∞)) +
    (∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dst = e),
      ENNReal.ofReal ((1 - αTilde c) * γTilde c t) * (c.reassignMatchFlag t : ℝ≥0∞))
  have hmatch_le_one : ∀ c e, matchRate c e ≤ 1 := by
    intro c e
    rcases (isReassignmentRate_iff M c.support (γTilde c)).1 (hγT c) with ⟨hγnn, _, hγsum⟩
    have h1 :
        ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
          ENNReal.ofReal (αTilde c * νTilde c p) * (c.assignMatchFlag p : ℝ≥0∞) ≤
        ENNReal.ofReal (αTilde c) := by
      calc
        ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
            ENNReal.ofReal (αTilde c * νTilde c p) * (c.assignMatchFlag p : ℝ≥0∞)
            ≤ ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
                ENNReal.ofReal (αTilde c * νTilde c p) := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hle : (c.assignMatchFlag p : ℝ≥0∞) ≤ 1 := by
                exact_mod_cast c.assignMatchFlag_le_one p
              simpa using mul_le_mul_right hle (ENNReal.ofReal (αTilde c * νTilde c p))
        _ ≤ ∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
        _ = ENNReal.ofReal (αTilde c) := by
              rw [← ENNReal.ofReal_sum_of_nonneg
                (fun p _ => mul_nonneg (hαT c).1 ((hνT c).nonneg p)),
                ← Finset.mul_sum, (hνT c).sum_eq_one, mul_one]
    have h2 :
        ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dst = e),
          ENNReal.ofReal ((1 - αTilde c) * γTilde c t) * (c.reassignMatchFlag t : ℝ≥0∞) ≤
        ENNReal.ofReal (1 - αTilde c) := by
      calc
        ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dst = e),
            ENNReal.ofReal ((1 - αTilde c) * γTilde c t) * (c.reassignMatchFlag t : ℝ≥0∞)
            ≤ ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dst = e),
                ENNReal.ofReal ((1 - αTilde c) * γTilde c t) := by
              refine Finset.sum_le_sum fun t _ => ?_
              have hle : (c.reassignMatchFlag t : ℝ≥0∞) ≤ 1 := by
                exact_mod_cast c.reassignMatchFlag_le_one t
              simpa using mul_le_mul_right hle (ENNReal.ofReal ((1 - αTilde c) * γTilde c t))
        _ ≤ ∑ t : ReassignTriple M, ENNReal.ofReal ((1 - αTilde c) * γTilde c t) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
        _ ≤ ENNReal.ofReal (1 - αTilde c) := by
              rw [← ENNReal.ofReal_sum_of_nonneg
                (fun t _ => mul_nonneg (by linarith [(hαT c).2]) (hγnn t)), ← Finset.mul_sum]
              exact ENNReal.ofReal_le_ofReal (by nlinarith [(hαT c).2])
    calc
      matchRate c e ≤ ENNReal.ofReal (αTilde c) + ENNReal.ofReal (1 - αTilde c) :=
        add_le_add h1 h2
      _ = ENNReal.ofReal (αTilde c + (1 - αTilde c)) :=
            (ENNReal.ofReal_add (hαT c).1 (by linarith [(hαT c).2])).symm
      _ = 1 := by simp
  -- Pointwise one-step `Zv` expectation identity for every `c` and `v`.
  have hstep_bal : ∀ (v : V) (c : ReducedState M),
      (∫⁻ y, Zv v y ∂tildeκ c) +
        ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), matchRate c e =
      Zv v c + ENNReal.ofReal (αTilde c) * ENNReal.ofReal (M.arrivalRate v) := by
    intro v c
    rw [hlintegral_κ c (Zv v)]
    have hmatch_sum :
        ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), matchRate c e =
        (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) *
          (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0)) +
        (∑ t : ReassignTriple M, ENNReal.ofReal ((1 - αTilde c) * γTilde c t) *
          (if v ∈ t.dst.1 then (c.reassignMatchFlag t : ℝ≥0∞) else 0)) := by
      dsimp [matchRate]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [M.sum_incPair_eq_sum_edges]
        have hdrop :
            ∑ e : M.Edge,
              ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
                ENNReal.ofReal (αTilde c * νTilde c p) *
                  (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0) =
            ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1),
              ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
                ENNReal.ofReal (αTilde c * νTilde c p) *
                  (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          have hnv : v ∉ e.1 := fun hv => he (Finset.mem_filter.2 ⟨Finset.mem_univ e, hv⟩)
          exact Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.1 hp).2, ite_eq_right hnv,
            mul_zero]
        rw [hdrop]
        refine Finset.sum_congr rfl fun e he => ?_
        have hv : v ∈ e.1 := (Finset.mem_filter.1 he).2
        refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2, ite_eq_left hv]
      · rw [← Finset.sum_fiberwise_of_maps_to (g := ReassignTriple.dst)
          (fun _ _ => Finset.mem_univ _)]
        have hdrop :
            ∑ e : M.Edge,
              ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dst = e),
                ENNReal.ofReal ((1 - αTilde c) * γTilde c t) *
                  (if v ∈ t.dst.1 then (c.reassignMatchFlag t : ℝ≥0∞) else 0) =
            ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1),
              ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dst = e),
                ENNReal.ofReal ((1 - αTilde c) * γTilde c t) *
                  (if v ∈ t.dst.1 then (c.reassignMatchFlag t : ℝ≥0∞) else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          have hnv : v ∉ e.1 := fun hv => he (Finset.mem_filter.2 ⟨Finset.mem_univ e, hv⟩)
          exact Finset.sum_eq_zero fun t ht => by rw [(Finset.mem_filter.1 ht).2, ite_eq_right hnv,
            mul_zero]
        rw [hdrop]
        refine Finset.sum_congr rfl fun e he => ?_
        have hv : v ∈ e.1 := (Finset.mem_filter.1 he).2
        refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2, ite_eq_left hv]
    rw [hmatch_sum]
    have hp_comb :
        (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) * Zv v (c.assignStep p)) +
        (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) *
          (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0)) =
        (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p)) * Zv v c +
        ENNReal.ofReal (αTilde c) * ENNReal.ofReal (M.arrivalRate v) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ p : M.IncPair,
          ENNReal.ofReal (αTilde c * νTilde c p) * Zv v (c.assignStep p) +
          ENNReal.ofReal (αTilde c * νTilde c p) *
            (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0) =
          ENNReal.ofReal (αTilde c * νTilde c p) * Zv v c +
          ENNReal.ofReal (αTilde c * νTilde c p) * (if p.vertex = v then 1 else 0) := by
        intro p
        rw [← mul_add, hZv_assign v c p, mul_add]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      have hfilt :
          ∑ p : M.IncPair,
            ENNReal.ofReal (αTilde c * νTilde c p) * (if p.vertex = v then 1 else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
            ENNReal.ofReal (αTilde c * νTilde c p) := by
        have hrew :
            ∑ p : M.IncPair,
              ENNReal.ofReal (αTilde c * νTilde c p) * (if p.vertex = v then 1 else 0) =
            ∑ p : M.IncPair,
              if p.vertex = v then ENNReal.ofReal (αTilde c * νTilde c p) else 0 :=
          Finset.sum_congr rfl fun p _ => by by_cases h : p.vertex = v <;> simp [h]
        rw [hrew, ← Finset.sum_filter]
      rw [hfilt, ← ENNReal.ofReal_sum_of_nonneg
        (fun p _ => mul_nonneg (hαT c).1 ((hνT c).nonneg p)), ← Finset.mul_sum,
        (hνT c).sum_vertex v, ENNReal.ofReal_mul (hαT c).1]
    have ht_comb :
        (∑ t : ReassignTriple M,
          ENNReal.ofReal ((1 - αTilde c) * γTilde c t) * Zv v (c.reassignStep t)) +
        (∑ t : ReassignTriple M,
          ENNReal.ofReal ((1 - αTilde c) * γTilde c t) *
            (if v ∈ t.dst.1 then (c.reassignMatchFlag t : ℝ≥0∞) else 0)) =
        (∑ t : ReassignTriple M, ENNReal.ofReal ((1 - αTilde c) * γTilde c t)) * Zv v c := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_add, hZv_reassign v c t]
    have htotal_wt :
        (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p)) +
        (∑ t : ReassignTriple M, ENNReal.ofReal ((1 - αTilde c) * γTilde c t)) +
        ENNReal.ofReal ((1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t)) = 1 := by
      rcases (isReassignmentRate_iff M c.support (γTilde c)).1 (hγT c) with ⟨hγnn, _, hγsum⟩
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (hαT c).1 ((hνT c).nonneg p)),
        ← ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (by linarith [(hαT c).2]) (hγnn t)),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun p _ => mul_nonneg (hαT c).1 ((hνT c).nonneg p))
          (Finset.sum_nonneg fun t _ => mul_nonneg (by linarith [(hαT c).2]) (hγnn t)),
        ← ENNReal.ofReal_add
          (add_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hαT c).1 ((hνT c).nonneg p))
            (Finset.sum_nonneg fun t _ => mul_nonneg (by linarith [(hαT c).2]) (hγnn t)))
          (mul_nonneg (by linarith [(hαT c).2]) (by linarith)),
        ← Finset.mul_sum, ← Finset.mul_sum, (hνT c).sum_eq_one]
      have h1 : αTilde c * 1 + (1 - αTilde c) * (∑ t : ReassignTriple M, γTilde c t) +
          (1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t) = 1 := by ring
      rw [h1, ENNReal.ofReal_one]
    calc
      (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) * Zv v (c.assignStep p)) +
        (∑ t : ReassignTriple M,
          ENNReal.ofReal ((1 - αTilde c) * γTilde c t) * Zv v (c.reassignStep t)) +
        ENNReal.ofReal ((1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t)) * Zv v c +
        ((∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) *
            (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0)) +
          ∑ t : ReassignTriple M, ENNReal.ofReal ((1 - αTilde c) * γTilde c t) *
            (if v ∈ t.dst.1 then (c.reassignMatchFlag t : ℝ≥0∞) else 0))
          = ((∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) * Zv v (c.assignStep p)) +
              (∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p) *
                (if v ∈ p.edge.1 then (c.assignMatchFlag p : ℝ≥0∞) else 0))) +
            ((∑ t : ReassignTriple M,
                ENNReal.ofReal ((1 - αTilde c) * γTilde c t) * Zv v (c.reassignStep t)) +
              (∑ t : ReassignTriple M, ENNReal.ofReal ((1 - αTilde c) * γTilde c t) *
                (if v ∈ t.dst.1 then (c.reassignMatchFlag t : ℝ≥0∞) else 0))) +
            ENNReal.ofReal ((1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t)) *
              Zv v c := by ac_rfl
      _ = ((∑ p : M.IncPair, ENNReal.ofReal (αTilde c * νTilde c p)) +
            (∑ t : ReassignTriple M, ENNReal.ofReal ((1 - αTilde c) * γTilde c t)) +
            ENNReal.ofReal ((1 - αTilde c) * (1 - ∑ t : ReassignTriple M, γTilde c t))) * Zv v c +
          ENNReal.ofReal (αTilde c) * ENNReal.ofReal (M.arrivalRate v) := by
            rw [hp_comb, ht_comb]
            ring
      _ = Zv v c + ENNReal.ofReal (αTilde c) * ENNReal.ofReal (M.arrivalRate v) := by
            rw [htotal_wt, one_mul]
  -- Integrate `hstep_bal` against the invariant measure `π` and cancel `∫⁻ Zv v dπ < ∞`.
  let D : ℝ≥0∞ := ∫⁻ c, ENNReal.ofReal (αTilde c) ∂π
  have hD_ge1 : 1 ≤ D := by
    have h1 : ∫⁻ c in ({xStar} : Set (ReducedState M)), ENNReal.ofReal (αTilde c) ∂π ≤ D :=
      setLIntegral_le_lintegral _ _
    have hx : ENNReal.ofReal (αTilde xStar) = 1 := by simp [αTilde, hxStarF]
    have hconst : ∫⁻ c in ({xStar} : Set (ReducedState M)), ENNReal.ofReal (αTilde c) ∂π =
        1 * π {xStar} := by
      have hcongr := setLIntegral_congr_fun (μ := π) (s := {xStar}) .of_discrete
        (f := fun c => ENNReal.ofReal (αTilde c)) (g := fun _ => (1 : ℝ≥0∞))
        (fun c hc => by dsimp only; rw [Set.mem_singleton_iff.1 hc, hx])
      rw [hcongr, setLIntegral_const]
    rw [hconst, one_mul, hπ_xStar] at h1
    exact h1
  have hD_ne0 : D ≠ 0 := (lt_of_lt_of_le zero_lt_one hD_ge1).ne'
  have hD_ne_top : D ≠ ∞ := by
    have hle : D ≤ π Set.univ := by
      calc
        D ≤ ∫⁻ _c, (1 : ℝ≥0∞) ∂π :=
          lintegral_mono fun c =>
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hαT c).2)
        _ = π Set.univ := by rw [lintegral_const, one_mul]
    exact ne_top_of_le_ne_top hπ_univ_lt.ne hle
  have hmatch_ne_top : ∀ e : M.Edge, ∫⁻ c, matchRate c e ∂π ≠ ∞ := by
    intro e
    have hle : ∫⁻ c, matchRate c e ∂π ≤ π Set.univ := by
      calc
        ∫⁻ c, matchRate c e ∂π ≤ ∫⁻ _c, (1 : ℝ≥0∞) ∂π := lintegral_mono fun c => hmatch_le_one c e
        _ = π Set.univ := by rw [lintegral_const, one_mul]
    exact ne_top_of_le_ne_top hπ_univ_lt.ne hle
  have hcons_enn : ∀ v : V,
      ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), ∫⁻ c, matchRate c e ∂π =
        D * ENNReal.ofReal (M.arrivalRate v) := by
    intro v
    have hint_eq := lintegral_congr (μ := π) (hstep_bal v)
    rw [lintegral_add_left (fun _ _ => .of_discrete), lintegral_add_left (fun _ _ => .of_discrete),
      lintegral_finsetSum _ fun _ _ => (fun _ _ => .of_discrete),
      lintegral_mul_const _ (fun _ _ => .of_discrete)] at hint_eq
    have hinv_Z : ∫⁻ c, (∫⁻ y, Zv v y ∂tildeκ c) ∂π = ∫⁻ c, Zv v c ∂π := by
      rw [← Measure.lintegral_bind tildeκ.aemeasurable
        (show Measurable (Zv v) from fun _ _ => .of_discrete).aemeasurable, hinv.def]
    rw [hinv_Z] at hint_eq
    have hZ_ne_top : ∫⁻ c, Zv v c ∂π ≠ ∞ := by
      have hle : ∫⁻ c, Zv v c ∂π ≤ ∫⁻ c, (c.l1Norm : ℝ≥0∞) ∂π := by
        refine lintegral_mono fun c => ?_
        rw [c.l1Norm_eq_sum, Nat.cast_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
      exact ne_top_of_le_ne_top hl1_lt.ne hle
    exact (ENNReal.add_right_inj hZ_ne_top).1 hint_eq
  let lam : M.Edge → ℝ := fun e => ((∫⁻ c, matchRate c e ∂π) / D).toReal
  refine ⟨lam, fun _ => ENNReal.toReal_nonneg, ?_⟩
  funext v
  rw [M.incidenceMatrix_mulVec]
  have hdiv :
      ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), (∫⁻ c, matchRate c e ∂π) / D =
        ENNReal.ofReal (M.arrivalRate v) := by
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, hcons_enn v, ← mul_assoc, ENNReal.inv_mul_cancel hD_ne0 hD_ne_top,
      one_mul]
  have htoReal :
      (∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), (∫⁻ c, matchRate c e ∂π) / D).toReal =
      ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), lam e := by
    rw [ENNReal.toReal_sum fun e _ => ENNReal.div_ne_top (hmatch_ne_top e) hD_ne0]
  rw [← htoReal, hdiv, ENNReal.toReal_ofReal (M.arrivalRate_pos v).le]

/-! ### Lemma 5.1, Theorem 5.1, Lemma 4.2, and Theorem 4.1 -/

/-- **Lemma 5.1 (`main.tex:641-691`)**:
Condition `(eq:gencond)` implies `(eq:inccond)`. -/
theorem lemma_gencond_implies_inccond (M : MatchingModel V) (hGen : GenCond M) : IncCond M := by
  obtain ⟨δ, hδpos, hopen⟩ := genCond_open M hGen
  obtain ⟨lam0, hlam0_nn, hlam0_eq⟩ := exists_nonneg_conservation_of_gencond M hGen
  have hsolve : ∀ η : V → ℝ, (∀ v : V, |η v - M.arrivalRate v| < δ) →
      ∃ lam : M.Edge → ℝ, (∀ e : M.Edge, 0 ≤ lam e) ∧ M.incidenceMatrix.mulVec lam = η := by
    intro η hη
    obtain ⟨hpos, hS, hGen'⟩ := hopen η hη
    obtain ⟨lam', hlam'_nn, hlam'_eq⟩ :=
      exists_nonneg_conservation_of_gencond (scaledModel M η hpos hS) hGen'
    let S : ℝ := ∑ u : V, η u
    let M' := scaledModel M η hpos hS
    have hedges : M'.edges = M.edges := scaledModel_edges M η hpos hS
    let eCast : M.Edge → M'.Edge := fun e => ⟨e.1, hedges.symm ▸ e.2⟩
    refine ⟨fun e => S * lam' (eCast e), fun e => mul_nonneg hS.le (hlam'_nn (eCast e)), ?_⟩
    funext v
    have h1 := congrFun hlam'_eq v
    rw [MatchingModel.incidenceMatrix_mulVec] at h1 ⊢
    rw [← Finset.mul_sum]
    have hbij : ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), lam' (eCast e) =
        ∑ e ∈ Finset.univ.filter (fun e : M'.Edge => v ∈ e.1), lam' e :=
      Finset.sum_nbij eCast (fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 he).2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : M'.Edge → Finset V) h))
        (fun e he => ⟨⟨e.1, hedges ▸ e.2⟩, Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩), Subtype.ext rfl⟩) (fun _ _ => rfl)
    rw [hbij, h1, scaledModel_arrivalRate]
    exact mul_div_cancel₀ _ hS.ne'
  rw [incCond_iff]
  constructor
  · intro w
    let K : ℝ := (∑ v : V, |w v|) + 1
    have hKpos : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      zero_lt_one
    let t : ℝ := δ / (2 * K)
    have htpos : 0 < t := by positivity
    let η : V → ℝ := fun v => M.arrivalRate v + t * w v
    have hη : ∀ v : V, |η v - M.arrivalRate v| < δ := by
      intro v
      have hw : |w v| < K := by
        have h1 : |w v| ≤ ∑ u : V, |w u| :=
          Finset.single_le_sum (f := fun u : V => |w u|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ v)
        linarith
      have heq : η v - M.arrivalRate v = t * w v := by dsimp [η]; ring
      rw [heq, abs_mul, abs_of_pos htpos]
      have hmul : t * |w v| < t * K := mul_lt_mul_of_pos_left hw htpos
      have htK : t * K = δ / 2 := by dsimp [t]; field_simp [hKpos.ne']
      linarith
    obtain ⟨lam1, _, hlam1_eq⟩ := hsolve η hη
    refine ⟨t⁻¹ • (lam1 - lam0), ?_⟩
    change M.incidenceMatrix.mulVec (t⁻¹ • (lam1 - lam0)) = w
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hlam1_eq, hlam0_eq]
    funext v
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, η]
    field_simp [htpos.ne']
    ring
  · let a : V → ℝ := M.incidenceMatrix.mulVec (fun _ => 1)
    let K : ℝ := (∑ v : V, |a v|) + 1
    have hKpos : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      zero_lt_one
    let ε : ℝ := δ / (2 * K)
    have hεpos : 0 < ε := by positivity
    let η : V → ℝ := fun v => M.arrivalRate v - ε * a v
    have hη : ∀ v : V, |η v - M.arrivalRate v| < δ := by
      intro v
      have ha : |a v| < K := by
        have h1 : |a v| ≤ ∑ u : V, |a u| :=
          Finset.single_le_sum (f := fun u : V => |a u|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ v)
        linarith
      have heq : η v - M.arrivalRate v = -(ε * a v) := by dsimp [η]; ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hεpos]
      have hmul : ε * |a v| < ε * K := mul_lt_mul_of_pos_left ha hεpos
      have hεK : ε * K = δ / 2 := by dsimp [ε]; field_simp [hKpos.ne']
      linarith
    obtain ⟨lamε, hlamε_nn, hlamε_eq⟩ := hsolve η hη
    refine ⟨lamε + ε • (fun _ => 1), fun e => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      linarith [hlamε_nn e]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hlamε_eq]
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, η, a]
      ring

/-- **Theorem 5.1 (`main.tex:738-741`)**:
Conditions `(eq:onlcond)`, `(eq:gencond)`, and `(eq:inccond)` are pairwise equivalent. -/
theorem theorem_equivalence_onlcond_gencond_inccond (M : MatchingModel V) :
    (OnlCond M ↔ GenCond M) ∧ (GenCond M ↔ IncCond M) ∧ (OnlCond M ↔ IncCond M) :=
  ⟨⟨onlcond_implies_gencond M, fun h =>
      lemma_inccond_implies_onlcond M (lemma_gencond_implies_inccond M h)⟩,
   ⟨lemma_gencond_implies_inccond M, fun h =>
      onlcond_implies_gencond M (lemma_inccond_implies_onlcond M h)⟩,
   ⟨fun h => lemma_gencond_implies_inccond M (onlcond_implies_gencond M h),
      lemma_inccond_implies_onlcond M⟩⟩

/-- **Lemma 4.2 (`main.tex:592-595`)**:
Condition `(eq:gencond)` is sufficient for stability within the class of general matching
policies. -/
theorem lemma_sufficiency_general_policies (M : MatchingModel V) (hGen : GenCond M) :
    IsStabilizable M :=
  isStabilizable_of_isOnlineStabilizable M
    (lemma_sufficiency_online_assignment M
      (lemma_inccond_implies_onlcond M (lemma_gencond_implies_inccond M hGen))).2

/-- **Theorem 4.1 (`main.tex:598-605`)**:
1. Condition `(eq:gencond)` is necessary and sufficient for stability within the class of general
   matching policies (`IsStabilizable M ↔ GenCond M`).
2. Online assignment policies achieve the maximum stability region (`IsStabilizable M ↔
   IsOnlineStabilizable M`, `main.tex:599-601, 743-745`).
3. Whenever every hyperedge has cardinality at least `2`, deterministic arrival-rate agnostic
   `L_+`-MaxWeight is positive recurrent at `0` and achieves the maximum stability region
   (`main.tex:603-605`). -/
theorem theorem_necessity_and_sufficiency_of_gencond (M : MatchingModel V) :
    (IsStabilizable M ↔ GenCond M) ∧
    (IsStabilizable M ↔ IsOnlineStabilizable M) ∧
    ((∀ e : M.Edge, 2 ≤ M.edgeCard e) →
      ∀ hStab : IsStabilizable M,
        (lplusMaxWeightKernel M
          (exists_incPair_of_onlcond M
            ((theorem_equivalence_onlcond_gencond_inccond M).1.2
              (lemma_necessity_general_policies M hStab)))).IsPositiveRecurrent 0) :=
  ⟨⟨lemma_necessity_general_policies M, lemma_sufficiency_general_policies M⟩,
   ⟨fun h => (lemma_sufficiency_online_assignment M
      ((theorem_equivalence_onlcond_gencond_inccond M).1.2
        (lemma_necessity_general_policies M h))).2,
    isStabilizable_of_isOnlineStabilizable M⟩,
   fun hcard2 hStab =>
    (lplusMaxWeight_isPositiveRecurrent_and_stabilizes M
      ((theorem_equivalence_onlcond_gencond_inccond M).1.2
        (lemma_necessity_general_policies M hStab)) hcard2).1⟩

end Papers.arxiv_2607_23778

end
