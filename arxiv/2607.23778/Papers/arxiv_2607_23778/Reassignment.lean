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

public import Papers.arxiv_2607_23778.GeneralNecessity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reassignment Transitions, Lyapunov Drift, and Openness of `(eq:gencond)` (Sections 4 & 5)

This module develops the one-step reassignment transition mechanics, exact vertex-count conservation
identities, `L_+` Lyapunov drift bounds, and openness of `(eq:gencond)` under arrival-rate
perturbations for Doan Dai Nguyen and Ana Bušić, *Stability in stochastic hypergraph matching I:
necessary and sufficient criteria* (`arXiv:2607.23778`, `main.tex:587-678`).

## Main definitions

* `ReducedState.reassignStep`: one-step reassignment transition moving an item of class `t.vertex`
  from `t.src` to `t.dst` and realizing any resulting match on `t.dst`.
* `ReducedState.reassignMatchFlag`: `0`/`1` match indicator on `t.dst` triggered by a reassignment
  step.
* `scaledModel`: normalized `MatchingModel V` on the same hypergraph with rescaled arrival rates
  `η v / ∑ u, η u`.

## Main results

* `lyapunovPlusState_reassignStep` and `sum_reassign_lyapunovPlus_diff_le`: exact `L_+` change and
  drift upper bound under reassignment transitions.
* `ReducedState.vertexCount_assignStep` and `ReducedState.vertexCount_reassignStep`: exact one-step
  vertex-count conservation identities.
* `exists_gencond_rules_with_gap`: uniform drift gap extraction from `(eq:gencond)`.
* `genCond_open`: openness of `(eq:gencond)` under small perturbations of the arrival-rate vector
  `μ` (`main.tex:648-678`).
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Reassignment transitions, match flags, and vertex-count conservation -/

/-- Helper reduced state obtained by decrementing `t.srcPair` by `1` when `0 < c.count t.srcPair`.
-/
private def decrementSrc {M : MatchingModel V} (c : ReducedState M) (t : ReassignTriple M)
    (hpos : 0 < c.count t.srcPair) : ReducedState M where
  count := Function.update c.count t.srcPair (c.count t.srcPair - 1)
  exists_zero e := by
    obtain ⟨v, hv, h0⟩ := c.exists_zero e
    refine ⟨v, hv, ?_⟩
    by_cases heq : (⟨v, e, hv⟩ : M.IncPair) = t.srcPair
    · rw [heq, Function.update_self]
      have : c.count t.srcPair = 0 := heq ▸ h0
      omega
    · rw [Function.update_of_ne heq, h0]

/-- One-step reassignment transition from reduced state `c` moving one class-`t.vertex` item from
`t.src` to `t.dst` (when `c.count t.srcPair > 0` and `t.src ≠ t.dst`) and realizing any resulting
match on `t.dst`. -/
def ReducedState.reassignStep {M : MatchingModel V} (c : ReducedState M) (t : ReassignTriple M) :
    ReducedState M :=
  if h : 0 < c.count t.srcPair ∧ t.src ≠ t.dst then
    (decrementSrc c t h.1).assignStep t.dstPair
  else
    c

/-- Match indicator (`0` or `1`) on `t.dst` triggered by `c.reassignStep t`. -/
def ReducedState.reassignMatchFlag {M : MatchingModel V} (c : ReducedState M)
    (t : ReassignTriple M) : ℕ :=
  if h : 0 < c.count t.srcPair ∧ t.src ≠ t.dst then
    (decrementSrc c t h.1).assignMatchFlag t.dstPair
  else
    0

/-- A reassignment step triggers at most one match on `t.dst`. -/
theorem ReducedState.reassignMatchFlag_le_one {M : MatchingModel V} (c : ReducedState M)
    (t : ReassignTriple M) : c.reassignMatchFlag t ≤ 1 := by
  unfold ReducedState.reassignMatchFlag
  split_ifs with h
  · exact ReducedState.assignMatchFlag_le_one (decrementSrc c t h.1) t.dstPair
  · exact Nat.zero_le 1

/-- Exact one-step vertex-count conservation identity under an assignment step `c.assignStep p`. -/
theorem ReducedState.vertexCount_assignStep {M : MatchingModel V} (v : V) (c : ReducedState M)
    (p : M.IncPair) :
    (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), (c.assignStep p).count q) +
      (if v ∈ p.edge.1 then c.assignMatchFlag p else 0) =
    (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), c.count q) +
      (if p.vertex = v then 1 else 0) := by
  have hterm : ∀ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v),
      (c.assignStep p).count q + (if q.edge = p.edge then c.assignMatchFlag p else 0) =
        c.count q + (if q = p then 1 else 0) := by
    intro q _
    rw [c.assignStep_count p q]
    by_cases hqe : q.edge = p.edge
    · simp only [hqe, ↓reduceIte]
      have hle := c.assignMatchFlag_le p q hqe
      by_cases hqp : q = p <;> simp only [hqp, ↓reduceIte] at hle ⊢ <;> omega
    · simp only [hqe, ↓reduceIte, Nat.sub_zero, add_zero]
      have hqp : q ≠ p := fun h => hqe (congrArg MatchingModel.IncPair.edge h)
      simp [hqp]
  have hsum_eq := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
  have h1 :
      ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v),
        (if q.edge = p.edge then c.assignMatchFlag p else 0) =
      if v ∈ p.edge.1 then c.assignMatchFlag p else 0 := by
    by_cases hv : v ∈ p.edge.1
    · let q₀ : M.IncPair := ⟨v, p.edge, hv⟩
      rw [ite_eq_left hv, Finset.sum_eq_single q₀]
      · simp [q₀]
      · intro q hq hne
        have hqe : q.edge ≠ p.edge := fun h =>
          hne (MatchingModel.IncPair.ext (Finset.mem_filter.1 hq).2 h)
        simp [hqe]
      · intro hnot
        exact absurd (show q₀ ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v) from
          Finset.mem_filter.2 ⟨Finset.mem_univ q₀, rfl⟩) hnot
    · rw [ite_eq_right hv]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqe : q.edge ≠ p.edge := fun h => hv ((Finset.mem_filter.1 hq).2 ▸ h ▸ q.mem)
      simp [hqe]
  have h2 :
      ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v),
        (if q = p then 1 else 0) =
      if p.vertex = v then 1 else 0 := by
    rw [Finset.sum_ite_eq']
    by_cases hpv : p.vertex = v <;> simp [hpv]
  rwa [h1, h2] at hsum_eq

/-- Exact one-step vertex-count conservation identity under a reassignment step
`c.reassignStep t`. -/
theorem ReducedState.vertexCount_reassignStep {M : MatchingModel V} (v : V) (c : ReducedState M)
    (t : ReassignTriple M) :
    (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), (c.reassignStep t).count q) +
      (if v ∈ t.dst.1 then c.reassignMatchFlag t else 0) =
    ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), c.count q := by
  by_cases h : 0 < c.count t.srcPair ∧ t.src ≠ t.dst
  · have hstep : c.reassignStep t = (decrementSrc c t h.1).assignStep t.dstPair := by
      simp [ReducedState.reassignStep, h]
    have hflag : c.reassignMatchFlag t = (decrementSrc c t h.1).assignMatchFlag t.dstPair := by
      simp [ReducedState.reassignMatchFlag, h]
    rw [hstep, hflag]
    have h1 := ReducedState.vertexCount_assignStep v (decrementSrc c t h.1) t.dstPair
    rw [t.dstPair_edge, t.dstPair_vertex] at h1
    rw [h1]
    by_cases htv : t.vertex = v
    · rw [ite_eq_left htv]
      have hmem : t.srcPair ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [t.srcPair_vertex, htv]⟩
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest :
          ∑ q ∈ (Finset.univ.filter (fun q : M.IncPair => q.vertex = v)).erase t.srcPair,
            (decrementSrc c t h.1).count q =
          ∑ q ∈ (Finset.univ.filter (fun q : M.IncPair => q.vertex = v)).erase t.srcPair,
            c.count q :=
        Finset.sum_congr rfl fun q hq => by
          simp [decrementSrc, Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      simp only [decrementSrc, Function.update_self] at hrest ⊢
      rw [hrest]
      have hpos := h.1
      omega
    · rw [ite_eq_right htv, add_zero]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqne : q ≠ t.srcPair := fun heq =>
        htv (by rw [← t.srcPair_vertex, ← heq, (Finset.mem_filter.1 hq).2])
      simp [decrementSrc, Function.update_of_ne hqne]
  · simp [ReducedState.reassignStep, ReducedState.reassignMatchFlag, h]

/-! ### `L_+` Lyapunov change and reassignment drift bound -/

/-- Exact Lyapunov change under a reassignment step when `c.count t.srcPair > 0` and
`t.src ≠ t.dst`. -/
theorem lyapunovPlusState_reassignStep (M : MatchingModel V) (c : ReducedState M)
    (t : ReassignTriple M) (hpos : 0 < c.count t.srcPair) (hne : t.src ≠ t.dst) :
    lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c =
      ((M.edgeCard t.dst : ℝ) * (c.count t.dstPair : ℝ) - (c.edgeSum t.dst : ℝ)) -
      ((M.edgeCard t.src : ℝ) * (c.count t.srcPair : ℝ) - (c.edgeSum t.src : ℝ)) +
      ((M.edgeCard t.src : ℝ) - 1) / 2 + ((M.edgeCard t.dst : ℝ) - 1) / 2 := by
  let c₁ := decrementSrc c t hpos
  have hstep : c.reassignStep t = c₁.assignStep t.dstPair := by
    simp [ReducedState.reassignStep, hpos, hne, c₁]
  rw [hstep]
  have hsplit : lyapunovPlusState M (c₁.assignStep t.dstPair) - lyapunovPlusState M c =
      (lyapunovPlusState M (c₁.assignStep t.dstPair) - lyapunovPlusState M c₁) +
      (lyapunovPlusState M c₁ - lyapunovPlusState M c) := by ring
  rw [hsplit, lyapunovPlusState_assignStep]
  have hne_pair : t.dstPair ≠ t.srcPair := by
    intro h
    have he := congrArg MatchingModel.IncPair.edge h
    simp only [ReassignTriple.dstPair_edge, ReassignTriple.srcPair_edge] at he
    exact hne he.symm
  have hc₁_dst : c₁.count t.dstPair = c.count t.dstPair := by
    simp [c₁, decrementSrc, Function.update_of_ne hne_pair]
  have hc₁_edgeSum : c₁.edgeSum t.dst = c.edgeSum t.dst := by
    rw [ReducedState.edgeSum_eq_sum, ReducedState.edgeSum_eq_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqne : q ≠ t.srcPair := by
      intro heq
      have h1 : q.edge = t.src := by rw [heq, t.srcPair_edge]
      have h2 : q.edge = t.dst := (Finset.mem_filter.1 hq).2
      exact hne (h1.symm.trans h2)
    simp [c₁, decrementSrc, Function.update_of_ne hqne]
  have hc₁_fun : (fun q : M.IncPair => (c₁.count q : ℝ)) =
      Function.update (fun q : M.IncPair => (c.count q : ℝ)) t.srcPair
        ((c.count t.srcPair : ℝ) + (-1 : ℝ)) := by
    funext q
    by_cases hq : q = t.srcPair
    · subst hq
      simp only [c₁, decrementSrc, Function.update_self]
      rw [Nat.cast_sub (Nat.succ_le_of_lt hpos)]
      norm_num
      ring
    · simp [c₁, decrementSrc, Function.update_of_ne hq]
  have hdiff1 : lyapunovPlusState M c₁ - lyapunovPlusState M c =
      -((M.edgeCard t.src : ℝ) * (c.count t.srcPair : ℝ) - (c.edgeSum t.src : ℝ)) +
      ((M.edgeCard t.src : ℝ) - 1) / 2 := by
    rw [lyapunovPlusState_eq, lyapunovPlusState_eq, hc₁_fun, lyapunovPlus_add_single]
    rw [t.srcPair_edge]
    have hsum :
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = t.src), (c.count q : ℝ) =
          (c.edgeSum t.src : ℝ) := by
      rw [ReducedState.edgeSum_eq_sum, Nat.cast_sum]
    rw [hsum]
    ring
  rw [t.dstPair_edge, hc₁_dst, hc₁_edgeSum, hdiff1]
  ring

/-- Upper bound on the expected `L_+` drift of a reassignment rate `γ` adapted to `c.support`. -/
theorem sum_reassign_lyapunovPlus_diff_le (M : MatchingModel V) (c : ReducedState M)
    {γ : ReassignTriple M → ℝ} (hγ : IsReassignmentRate M c.support γ) :
    ∑ t : ReassignTriple M, γ t * (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c) ≤
      (Fintype.card V : ℝ) +
      ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
        (netReassignment γ p - edgeNetReassignment γ p.edge / (M.edgeCard p.edge : ℝ)) := by
  rcases (isReassignmentRate_iff M c.support γ).1 hγ with ⟨hγ_nn, hγ_out, hγ_sum⟩
  let φ : M.IncPair → ℝ := fun p =>
    (M.edgeCard p.edge : ℝ) * (c.count p : ℝ) - (c.edgeSum p.edge : ℝ)
  have hpt : ∀ t : ReassignTriple M,
      γ t * (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c) ≤
        γ t * (Fintype.card V : ℝ) + γ t * (φ t.dstPair - φ t.srcPair) := by
    intro t
    by_cases hmem : t.srcPair ∈ c.support
    · have hpos : 0 < c.count t.srcPair := (ReducedState.mem_support c t.srcPair).1 hmem
      by_cases hne : t.src ≠ t.dst
      · rw [lyapunovPlusState_reassignStep M c t hpos hne]
        have h1 : (M.edgeCard t.src : ℝ) ≤ (Fintype.card V : ℝ) :=
          Nat.cast_le.2 (M.edgeCard_le_card t.src)
        have h2 : (M.edgeCard t.dst : ℝ) ≤ (Fintype.card V : ℝ) :=
          Nat.cast_le.2 (M.edgeCard_le_card t.dst)
        have hdiff : ((M.edgeCard t.dst : ℝ) * (c.count t.dstPair : ℝ) - (c.edgeSum t.dst : ℝ)) -
            ((M.edgeCard t.src : ℝ) * (c.count t.srcPair : ℝ) - (c.edgeSum t.src : ℝ)) +
            ((M.edgeCard t.src : ℝ) - 1) / 2 + ((M.edgeCard t.dst : ℝ) - 1) / 2 ≤
            (Fintype.card V : ℝ) + (φ t.dstPair - φ t.srcPair) := by
          dsimp [φ]
          rw [t.dstPair_edge, t.srcPair_edge]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (hγ_nn t)
        linarith
      · push Not at hne
        have hsame : c.reassignStep t = c := by simp [ReducedState.reassignStep, hne]
        have hpair : t.dstPair = t.srcPair :=
          MatchingModel.IncPair.ext (by simp) (by simp [hne])
        rw [hsame, hpair, sub_self, sub_self, mul_zero, add_zero]
        exact mul_nonneg (hγ_nn t) (Nat.cast_nonneg _)
    · rw [hγ_out t hmem]
      simp
  have hsum_le :
      ∑ t : ReassignTriple M,
        γ t * (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c) ≤
      (∑ t : ReassignTriple M, γ t) * (Fintype.card V : ℝ) +
      ∑ t : ReassignTriple M, γ t * (φ t.dstPair - φ t.srcPair) := by
    calc
      ∑ t : ReassignTriple M,
          γ t * (lyapunovPlusState M (c.reassignStep t) - lyapunovPlusState M c)
          ≤ ∑ t : ReassignTriple M,
              (γ t * (Fintype.card V : ℝ) + γ t * (φ t.dstPair - φ t.srcPair)) :=
            Finset.sum_le_sum fun t _ => hpt t
      _ = (∑ t : ReassignTriple M, γ t) * (Fintype.card V : ℝ) +
            ∑ t : ReassignTriple M, γ t * (φ t.dstPair - φ t.srcPair) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hconst : (∑ t : ReassignTriple M, γ t) * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) := by
    calc
      (∑ t : ReassignTriple M, γ t) * (Fintype.card V : ℝ)
          ≤ 1 * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hγ_sum (Nat.cast_nonneg _)
      _ = (Fintype.card V : ℝ) := one_mul _
  have hlin1 : ∑ t : ReassignTriple M, γ t * (φ t.dstPair - φ t.srcPair) =
      ∑ p : M.IncPair, netReassignment γ p * φ p := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, netReassignment_eq, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := ReassignTriple.dstPair)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := ReassignTriple.srcPair)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
  have hlin2 : ∑ p : M.IncPair, netReassignment γ p * φ p =
      ∑ p ∈ c.support, (c.count p : ℝ) * (M.edgeCard p.edge : ℝ) *
        (netReassignment γ p - edgeNetReassignment γ p.edge / (M.edgeCard p.edge : ℝ)) := by
    have hdiff := sum_rate_lyapunovPlus_diff M c (netReassignment γ)
    have hadd :
        ∑ p : M.IncPair, netReassignment γ p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) =
        (∑ p : M.IncPair, netReassignment γ p * φ p) +
        (∑ p : M.IncPair, netReassignment γ p * (((M.edgeCard p.edge : ℝ) - 1) / 2)) := by
      simp_rw [lyapunovPlusState_assignStep, mul_add]
      rw [Finset.sum_add_distrib]
    have hedge_eq : ∀ e : M.Edge, edgeRate (netReassignment γ) e = edgeNetReassignment γ e :=
      fun e => by rw [edgeRate_eq_sum, edgeNetReassignment_eq]
    simp_rw [hedge_eq] at hdiff
    linarith
  linarith

/-! ### Openness of `(eq:gencond)` under arrival-rate perturbations (`main.tex:648-678`) -/

/-- Construct a `MatchingModel V` with the same hypergraph as `M` and normalized arrival rates
`η v / ∑ u, η u`. -/
noncomputable def scaledModel (M : MatchingModel V) (η : V → ℝ) (hpos : ∀ v : V, 0 < η v)
    (hS : 0 < ∑ u : V, η u) : MatchingModel V where
  edges := M.edges
  nonempty_edges := M.nonempty_edges
  arrivalRate := fun v => η v / ∑ u : V, η u
  arrivalRate_pos := fun v => div_pos (hpos v) hS
  arrivalRate_sum := by
    rw [← Finset.sum_div, div_self hS.ne']

/-- The edge set of `scaledModel M η hpos hS` equals `M.edges`. -/
@[simp]
theorem scaledModel_edges (M : MatchingModel V) (η : V → ℝ) (hpos : ∀ v : V, 0 < η v)
    (hS : 0 < ∑ u : V, η u) : (scaledModel M η hpos hS).edges = M.edges := by rfl

/-- The arrival rate of `scaledModel M η hpos hS` at vertex `v` is `η v / ∑ u, η u`. -/
@[simp]
theorem scaledModel_arrivalRate (M : MatchingModel V) (η : V → ℝ) (hpos : ∀ v : V, 0 < η v)
    (hS : 0 < ∑ u : V, η u) (v : V) :
    (scaledModel M η hpos hS).arrivalRate v = η v / ∑ u : V, η u := by rfl

/-- Uniform gap extraction across all nonempty supports under `GenCond M`. -/
theorem exists_gencond_rules_with_gap (M : MatchingModel V) (hGen : GenCond M) :
    ∃ (νRule : ReducedState M → (M.IncPair → ℝ))
      (γRule : ReducedState M → (ReassignTriple M → ℝ))
      (αRule : ReducedState M → ℝ) (εG : ℝ),
      0 < εG ∧
      (∀ c, IsAssignmentRate M (νRule c)) ∧
      (∀ c, IsReassignmentRate M c.support (γRule c)) ∧
      (∀ c, 0 ≤ αRule c ∧ αRule c ≤ 1) ∧
      ∀ (c : ReducedState M) (p : M.IncPair), p ∈ c.support →
        αRule c * (νRule c p - edgeRate (νRule c) p.edge / (M.edgeCard p.edge : ℝ)) +
        (1 - αRule c) *
          (netReassignment (γRule c) p - edgeNetReassignment (γRule c) p.edge /
            (M.edgeCard p.edge : ℝ)) ≤ -εG := by
  classical
  have hch := (genCond_iff M).1 hGen
  let νOf : ∀ U : Finset M.IncPair, IsSupport M U → (M.IncPair → ℝ) := fun U hU => (hch U hU).choose
  let γOf : ∀ U : Finset M.IncPair, IsSupport M U → (ReassignTriple M → ℝ) :=
    fun U hU => (hch U hU).choose_spec.choose
  let αOf : ∀ U : Finset M.IncPair, IsSupport M U → ℝ :=
    fun U hU => (hch U hU).choose_spec.choose_spec.choose
  have hspec : ∀ U hU,
      IsAssignmentRate M (νOf U hU) ∧ IsReassignmentRate M U (γOf U hU) ∧
      0 ≤ αOf U hU ∧ αOf U hU ≤ 1 ∧
      ∀ p ∈ U, αOf U hU * νOf U hU p + (1 - αOf U hU) * netReassignment (γOf U hU) p <
        (αOf U hU * edgeRate (νOf U hU) p.edge +
          (1 - αOf U hU) * edgeNetReassignment (γOf U hU) p.edge) / (M.edgeCard p.edge : ℝ) :=
    fun U hU => (hch U hU).choose_spec.choose_spec.choose_spec
  let nonEmptySupps : Finset (Finset M.IncPair) :=
    Finset.univ.filter (fun U : Finset M.IncPair => IsSupport M U ∧ U.Nonempty)
  let expr : ∀ (U : Finset M.IncPair) (hU : IsSupport M U), M.IncPair → ℝ := fun U hU p =>
    (αOf U hU * edgeRate (νOf U hU) p.edge +
      (1 - αOf U hU) * edgeNetReassignment (γOf U hU) p.edge) / (M.edgeCard p.edge : ℝ) -
    (αOf U hU * νOf U hU p + (1 - αOf U hU) * netReassignment (γOf U hU) p)
  have hexpr_eq : ∀ U hU p,
      αOf U hU * (νOf U hU p - edgeRate (νOf U hU) p.edge / (M.edgeCard p.edge : ℝ)) +
      (1 - αOf U hU) *
        (netReassignment (γOf U hU) p - edgeNetReassignment (γOf U hU) p.edge /
          (M.edgeCard p.edge : ℝ)) = -expr U hU p := fun U hU p => by
    dsimp [expr]
    ring
  by_cases hne : nonEmptySupps.Nonempty
  · let gapU : (U : Finset M.IncPair) → U ∈ nonEmptySupps → ℝ := fun U hU =>
      have hUsupp : IsSupport M U := (Finset.mem_filter.1 hU).2.1
      have hUne : U.Nonempty := (Finset.mem_filter.1 hU).2.2
      expr U hUsupp (Finset.exists_min_image U (expr U hUsupp) hUne).choose
    have hgapU_pos : ∀ U hU, 0 < gapU U hU := by
      intro U hU
      have hUsupp : IsSupport M U := (Finset.mem_filter.1 hU).2.1
      have hUne : U.Nonempty := (Finset.mem_filter.1 hU).2.2
      have hm := (Finset.exists_min_image U (expr U hUsupp) hUne).choose_spec
      linarith [(hspec U hUsupp).2.2.2.2 _ hm.1]
    have hgapU_le : ∀ U hU (p : M.IncPair), p ∈ U →
        gapU U hU ≤ expr U (Finset.mem_filter.1 hU).2.1 p := by
      intro U hU p hp
      have hUsupp : IsSupport M U := (Finset.mem_filter.1 hU).2.1
      have hUne : U.Nonempty := (Finset.mem_filter.1 hU).2.2
      exact (Finset.exists_min_image U (expr U hUsupp) hUne).choose_spec.2 p hp
    obtain ⟨⟨Umin, hUmin⟩, _, hmin_all⟩ :=
      Finset.exists_min_image nonEmptySupps.attach (fun x => gapU x.1 x.2)
        (Finset.attach_nonempty_iff.2 hne)
    refine ⟨fun c => νOf c.support c.support_isSupport,
      fun c => γOf c.support c.support_isSupport,
      fun c => αOf c.support c.support_isSupport,
      gapU Umin hUmin, hgapU_pos Umin hUmin,
      fun c => (hspec c.support c.support_isSupport).1,
      fun c => (hspec c.support c.support_isSupport).2.1,
      fun c => ⟨(hspec c.support c.support_isSupport).2.2.1,
        (hspec c.support c.support_isSupport).2.2.2.1⟩,
      fun c p hp => ?_⟩
    rw [hexpr_eq c.support c.support_isSupport p]
    have hcU : c.support ∈ nonEmptySupps :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, c.support_isSupport, ⟨p, hp⟩⟩
    have h1 : gapU Umin hUmin ≤ gapU c.support hcU :=
      hmin_all ⟨c.support, hcU⟩ (Finset.mem_attach _ _)
    have h2 : gapU c.support hcU ≤ expr c.support c.support_isSupport p :=
      hgapU_le c.support hcU p hp
    exact neg_le_neg (h1.trans h2)
  · refine ⟨fun c => νOf c.support c.support_isSupport,
      fun c => γOf c.support c.support_isSupport,
      fun c => αOf c.support c.support_isSupport, 1, zero_lt_one,
      fun c => (hspec c.support c.support_isSupport).1,
      fun c => (hspec c.support c.support_isSupport).2.1,
      fun c => ⟨(hspec c.support c.support_isSupport).2.2.1,
        (hspec c.support c.support_isSupport).2.2.2.1⟩,
      fun c p hp => ?_⟩
    have hcU : c.support ∈ nonEmptySupps :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, c.support_isSupport, ⟨p, hp⟩⟩
    exact absurd ⟨c.support, hcU⟩ hne

/-- Openness of `(eq:gencond)` under arrival-rate perturbations (`main.tex:648-678`): if `M`
satisfies `GenCond`, then there exists `δ > 0` such that every positive vector `η` within `δ` of
`M.arrivalRate` in `ℓ∞` norm yields a normalized model `scaledModel M η` satisfying `GenCond`. -/
theorem genCond_open (M : MatchingModel V) (hGen : GenCond M) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (η : V → ℝ), (∀ v : V, |η v - M.arrivalRate v| < δ) →
        ∃ (hpos : ∀ v : V, 0 < η v) (hS : 0 < ∑ u : V, η u),
          GenCond (scaledModel M η hpos hS) := by
  classical
  -- Extract minimum arrival rate `μmin > 0`.
  have hVne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨v₀⟩ := M.nonempty_vertex
    exact ⟨v₀, Finset.mem_univ v₀⟩
  obtain ⟨vmin, _, hμmin_le⟩ := Finset.exists_min_image (Finset.univ : Finset V) M.arrivalRate hVne
  let μmin : ℝ := M.arrivalRate vmin
  have hμmin_pos : 0 < μmin := M.arrivalRate_pos vmin
  -- Extract uniform support gap `εG > 0` across all nonempty supports `U`.
  have hch := (genCond_iff M).1 hGen
  let νOf : ∀ U : Finset M.IncPair, IsSupport M U → (M.IncPair → ℝ) := fun U hU => (hch U hU).choose
  let γOf : ∀ U : Finset M.IncPair, IsSupport M U → (ReassignTriple M → ℝ) :=
    fun U hU => (hch U hU).choose_spec.choose
  let αOf : ∀ U : Finset M.IncPair, IsSupport M U → ℝ :=
    fun U hU => (hch U hU).choose_spec.choose_spec.choose
  have hspec : ∀ U hU,
      IsAssignmentRate M (νOf U hU) ∧ IsReassignmentRate M U (γOf U hU) ∧
      0 ≤ αOf U hU ∧ αOf U hU ≤ 1 ∧
      ∀ p ∈ U, αOf U hU * νOf U hU p + (1 - αOf U hU) * netReassignment (γOf U hU) p <
        (αOf U hU * edgeRate (νOf U hU) p.edge +
          (1 - αOf U hU) * edgeNetReassignment (γOf U hU) p.edge) / (M.edgeCard p.edge : ℝ) :=
    fun U hU => (hch U hU).choose_spec.choose_spec.choose_spec
  let expr : ∀ (U : Finset M.IncPair) (hU : IsSupport M U), M.IncPair → ℝ := fun U hU p =>
    (αOf U hU * edgeRate (νOf U hU) p.edge +
      (1 - αOf U hU) * edgeNetReassignment (γOf U hU) p.edge) / (M.edgeCard p.edge : ℝ) -
    (αOf U hU * νOf U hU p + (1 - αOf U hU) * netReassignment (γOf U hU) p)
  let nonEmptySupps : Finset (Finset M.IncPair) :=
    Finset.univ.filter (fun U : Finset M.IncPair => IsSupport M U ∧ U.Nonempty)
  have hex_eps : ∃ εG : ℝ, 0 < εG ∧ ∀ (U : Finset M.IncPair) (hU : IsSupport M U) (p : M.IncPair),
      p ∈ U → εG ≤ expr U hU p := by
    by_cases hne : nonEmptySupps.Nonempty
    · let gapU : (U : Finset M.IncPair) → U ∈ nonEmptySupps → ℝ := fun U hU =>
        have hUsupp : IsSupport M U := (Finset.mem_filter.1 hU).2.1
        have hUne : U.Nonempty := (Finset.mem_filter.1 hU).2.2
        expr U hUsupp (Finset.exists_min_image U (expr U hUsupp) hUne).choose
      obtain ⟨⟨Umin, hUmin⟩, _, hmin_all⟩ :=
        Finset.exists_min_image nonEmptySupps.attach (fun x => gapU x.1 x.2)
          (Finset.attach_nonempty_iff.2 hne)
      refine ⟨gapU Umin hUmin, ?_, fun U hU p hp => ?_⟩
      · have hUsupp : IsSupport M Umin := (Finset.mem_filter.1 hUmin).2.1
        have hUne : Umin.Nonempty := (Finset.mem_filter.1 hUmin).2.2
        have hm := (Finset.exists_min_image Umin (expr Umin hUsupp) hUne).choose_spec
        linarith [(hspec Umin hUsupp).2.2.2.2 _ hm.1]
      · have hUmem : U ∈ nonEmptySupps := Finset.mem_filter.2 ⟨Finset.mem_univ _, hU, ⟨p, hp⟩⟩
        have h1 := hmin_all ⟨U, hUmem⟩ (Finset.mem_attach _ _)
        have h2 := (Finset.exists_min_image U (expr U hU) ⟨p, hp⟩).choose_spec.2 p hp
        exact h1.trans h2
    · refine ⟨1, zero_lt_one, fun U hU p hp => ?_⟩
      exact absurd ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU, ⟨p, hp⟩⟩⟩ hne
  obtain ⟨εG, hεG_pos, hεG_le⟩ := hex_eps
  let δ : ℝ := min (μmin / 2) (μmin * εG / 4)
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδpos, fun η hη => ?_⟩
  have hpos : ∀ v : V, 0 < η v := by
    intro v
    have h1 := (abs_lt.1 (hη v)).1
    have h2 : δ ≤ μmin / 2 := min_le_left _ _
    have h3 : μmin ≤ M.arrivalRate v := hμmin_le v (Finset.mem_univ v)
    linarith
  have hS : 0 < ∑ u : V, η u := Finset.sum_pos (fun u _ => hpos u) hVne
  refine ⟨hpos, hS, ?_⟩
  let M' := scaledModel M η hpos hS
  -- Notice `M'.Edge`, `M'.IncPair`, `ReassignTriple M'`, and `M'.edgeCard` are identical to `M`'s!
  let eMap : M'.Edge ≃ M.Edge := Equiv.refl _
  let pMap : M'.IncPair ≃ M.IncPair :=
    { toFun := fun p => ⟨p.vertex, eMap p.edge, p.mem⟩
      invFun := fun p => ⟨p.vertex, eMap.symm p.edge, p.mem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let tMap : ReassignTriple M' ≃ ReassignTriple M :=
    { toFun := fun t => ⟨t.vertex, eMap t.src, eMap t.dst, t.mem_src, t.mem_dst⟩
      invFun := fun t => ⟨t.vertex, eMap.symm t.src, eMap.symm t.dst, t.mem_src, t.mem_dst⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [genCond_iff]
  intro U' hU'
  let U : Finset M.IncPair := U'.map pMap.toEmbedding
  have hUsupp : IsSupport M U := by
    rw [isSupport_iff]
    intro e
    obtain ⟨v, hv, hnot⟩ := (isSupport_iff M' U').1 hU' (eMap.symm e)
    refine ⟨v, hv, ?_⟩
    intro hmem
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨q, hqU', hqeq⟩
    have hq_eq : q = ⟨v, eMap.symm e, hv⟩ := pMap.injective hqeq
    exact hnot (hq_eq ▸ hqU')
  let ν := νOf U hUsupp
  let γ := γOf U hUsupp
  let α := αOf U hUsupp
  have hν : IsAssignmentRate M ν := (hspec U hUsupp).1
  have hγ : IsReassignmentRate M U γ := (hspec U hUsupp).2.1
  have hα0 : 0 ≤ α := (hspec U hUsupp).2.2.1
  have hα1 : α ≤ 1 := (hspec U hUsupp).2.2.2.1
  let S : ℝ := ∑ u : V, η u
  let νTilde : M.IncPair → ℝ := fun p => (η p.vertex / M.arrivalRate p.vertex) * ν p
  let ν' : M'.IncPair → ℝ := fun p => νTilde (pMap p) / S
  let γ' : ReassignTriple M' → ℝ := fun t => γ (tMap t)
  let denom : ℝ := α * S + (1 - α)
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    by_cases hαz : α = 0
    · rw [hαz]; norm_num
    · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      have h1 : 0 < α * S := mul_pos hαp hS
      linarith
  let α' : ℝ := (α * S) / denom
  have hα'0 : 0 ≤ α' := div_nonneg (mul_nonneg hα0 hS.le) hdenom_pos.le
  have hα'1 : α' ≤ 1 := (div_le_one hdenom_pos).2 (by dsimp [denom]; linarith)
  have h1mα' : 1 - α' = (1 - α) / denom := by
    have hd : α * S + (1 - α) ≠ 0 := hdenom_pos.ne'
    dsimp [α', denom]
    field_simp [hd]
    ring
  have hν'_rate : IsAssignmentRate M' ν' := by
    rw [isAssignmentRate_iff]
    refine ⟨fun p => div_nonneg (mul_nonneg (div_nonneg (hpos _).le (M.arrivalRate_pos _).le)
      (hν.nonneg _)) hS.le, fun v => ?_⟩
    dsimp [ν', νTilde]
    rw [← Finset.sum_div]
    have hsum_eq :
        ∑ p ∈ Finset.univ.filter (fun p : M'.IncPair => p.vertex = v),
          (η (pMap p).vertex / M.arrivalRate (pMap p).vertex) * ν (pMap p) = η v := by
      have hbij :
          ∑ p ∈ Finset.univ.filter (fun p : M'.IncPair => p.vertex = v),
            (η (pMap p).vertex / M.arrivalRate (pMap p).vertex) * ν (pMap p) =
          ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v),
            (η q.vertex / M.arrivalRate q.vertex) * ν q := by
        refine Finset.sum_nbij pMap (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hp).2⟩) (fun _ _ _ _ h => pMap.injective h)
          (fun q hq => ⟨pMap.symm q, Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩), pMap.apply_symm_apply q⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hconst_v :
          ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v),
            (η q.vertex / M.arrivalRate q.vertex) * ν q =
          (η v / M.arrivalRate v) *
            ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), ν q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]
      rw [hconst_v, hν.sum_vertex v, div_mul_cancel₀ _ (M.arrivalRate_pos v).ne']
    rw [hsum_eq]
    rfl
  have htMap_src : ∀ t : ReassignTriple M', (tMap t).srcPair = pMap t.srcPair := fun t =>
    MatchingModel.IncPair.ext
      (by rw [ReassignTriple.srcPair_vertex]; exact (ReassignTriple.srcPair_vertex t).symm)
      (by rw [ReassignTriple.srcPair_edge]; exact (ReassignTriple.srcPair_edge t).symm)
  have htMap_dst : ∀ t : ReassignTriple M', (tMap t).dstPair = pMap t.dstPair := fun t =>
    MatchingModel.IncPair.ext
      (by rw [ReassignTriple.dstPair_vertex]; exact (ReassignTriple.dstPair_vertex t).symm)
      (by rw [ReassignTriple.dstPair_edge]; exact (ReassignTriple.dstPair_edge t).symm)
  have hγ'_rate : IsReassignmentRate M' U' γ' := by
    rcases (isReassignmentRate_iff M U γ).1 hγ with ⟨h1, h2, h3⟩
    rw [isReassignmentRate_iff]
    refine ⟨fun t => h1 (tMap t), fun t ht => ?_, ?_⟩
    · refine h2 (tMap t) fun hmem => ht ?_
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨q, hqU', hqeq⟩
      have hq : q = t.srcPair := pMap.injective (hqeq.trans (htMap_src t))
      exact hq ▸ hqU'
    · have hsum_t : ∑ t : ReassignTriple M', γ (tMap t) = ∑ t : ReassignTriple M, γ t :=
        Equiv.sum_comp tMap γ
      rw [hsum_t]
      exact h3
  have hedge_ν' : ∀ e : M'.Edge, edgeRate ν' e = edgeRate νTilde (eMap e) / S := by
    intro e
    rw [edgeRate_eq_sum, edgeRate_eq_sum]
    dsimp [ν']
    rw [← Finset.sum_div]
    congr 1
    exact Finset.sum_nbij pMap (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 hp).2⟩) (fun _ _ _ _ h => pMap.injective h)
      (fun q hq => ⟨pMap.symm q, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩), pMap.apply_symm_apply q⟩)
      (fun _ _ => rfl)
  have hnet_γ' : ∀ p : M'.IncPair, netReassignment γ' p = netReassignment γ (pMap p) := by
    intro p
    rw [netReassignment_eq, netReassignment_eq]
    congr 1
    · refine Finset.sum_nbij tMap ?_ (fun _ _ _ _ h => tMap.injective h) ?_ (fun _ _ => rfl)
      · intro t ht
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [htMap_dst, (Finset.mem_filter.1 ht).2]⟩
      · intro t ht
        refine ⟨tMap.symm t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩),
          tMap.apply_symm_apply t⟩
        apply pMap.injective
        rw [← htMap_dst, tMap.apply_symm_apply]
        exact (Finset.mem_filter.1 ht).2
    · refine Finset.sum_nbij tMap ?_ (fun _ _ _ _ h => tMap.injective h) ?_ (fun _ _ => rfl)
      · intro t ht
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [htMap_src, (Finset.mem_filter.1 ht).2]⟩
      · intro t ht
        refine ⟨tMap.symm t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩),
          tMap.apply_symm_apply t⟩
        apply pMap.injective
        rw [← htMap_src, tMap.apply_symm_apply]
        exact (Finset.mem_filter.1 ht).2
  have hedgeNet_γ' : ∀ e : M'.Edge,
      edgeNetReassignment γ' e = edgeNetReassignment γ (eMap e) := by
    intro e
    rw [edgeNetReassignment_eq, edgeNetReassignment_eq]
    simp_rw [hnet_γ']
    exact Finset.sum_nbij pMap (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 hp).2⟩) (fun _ _ _ _ h => pMap.injective h)
      (fun q hq => ⟨pMap.symm q, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩), pMap.apply_symm_apply q⟩)
      (fun _ _ => rfl)
  refine ⟨ν', γ', α', hν'_rate, hγ'_rate, hα'0, hα'1, fun p hpU' => ?_⟩
  let q : M.IncPair := pMap p
  have hqU : q ∈ U := Finset.mem_map.2 ⟨p, hpU', rfl⟩
  have hcard_eq : M'.edgeCard p.edge = M.edgeCard q.edge := by
    rw [MatchingModel.edgeCard_eq_card, MatchingModel.edgeCard_eq_card]; rfl
  -- Perturbation bound `|νTilde r - ν r| ≤ δ / μmin` for every `r : M.IncPair`.
  have hpert : ∀ r : M.IncPair, |νTilde r - ν r| ≤ δ / μmin := by
    intro r
    have hdiff : νTilde r - ν r = ((η r.vertex - M.arrivalRate r.vertex) /
        M.arrivalRate r.vertex) * ν r := by
      dsimp [νTilde]
      have hpos_r := (M.arrivalRate_pos r.vertex).ne'
      field_simp [hpos_r]
    rw [hdiff, abs_mul, abs_div, abs_of_pos (M.arrivalRate_pos r.vertex),
      abs_of_nonneg (hν.nonneg r)]
    have h1 : |η r.vertex - M.arrivalRate r.vertex| / M.arrivalRate r.vertex ≤ δ / μmin := by
      calc
        |η r.vertex - M.arrivalRate r.vertex| / M.arrivalRate r.vertex
            ≤ δ / M.arrivalRate r.vertex :=
              div_le_div_of_nonneg_right (hη r.vertex).le (M.arrivalRate_pos r.vertex).le
        _ ≤ δ / μmin :=
              div_le_div_of_nonneg_left hδpos.le hμmin_pos (hμmin_le r.vertex (Finset.mem_univ _))
    calc
      |η r.vertex - M.arrivalRate r.vertex| / M.arrivalRate r.vertex * ν r
          ≤ (δ / μmin) * 1 := mul_le_mul h1 (hν.le_one r) (hν.nonneg r) (div_nonneg hδpos.le
            hμmin_pos.le)
      _ = δ / μmin := mul_one _
  have hedge_pert : |edgeRate νTilde q.edge - edgeRate ν q.edge| / (M.edgeCard q.edge : ℝ) ≤
      δ / μmin := by
    have hsub : edgeRate νTilde q.edge - edgeRate ν q.edge =
        ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), (νTilde r - ν r) := by
      rw [edgeRate_eq_sum, edgeRate_eq_sum, Finset.sum_sub_distrib]
    have habs : |edgeRate νTilde q.edge - edgeRate ν q.edge| ≤
        (M.edgeCard q.edge : ℝ) * (δ / μmin) := by
      rw [hsub]
      calc
        |∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), (νTilde r - ν r)|
            ≤ ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge),
                |νTilde r - ν r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), (δ / μmin) :=
              Finset.sum_le_sum fun r _ => hpert r
        _ = (M.edgeCard q.edge : ℝ) * (δ / μmin) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 1
              exact_mod_cast M.card_incPair_edge q.edge
    exact (div_le_iff₀ (M.edgeCard_cast_pos q.edge)).2 (by linarith)
  have hδ_bound : 2 * (δ / μmin) ≤ εG / 2 := by
    have h1 : δ ≤ μmin * εG / 4 := min_le_right _ _
    have h2 : δ / μmin ≤ εG / 4 := (div_le_iff₀ hμmin_pos).2 (by linarith)
    linarith
  have hnum_lt :
      α * νTilde q + (1 - α) * netReassignment γ q <
        (α * edgeRate νTilde q.edge + (1 - α) * edgeNetReassignment γ q.edge) /
          (M.edgeCard q.edge : ℝ) := by
    have hgap := hεG_le U hUsupp q hqU
    have h1 := (abs_le.1 (hpert q)).2
    have hdiff_le :
        α * ((νTilde q - ν q) - (edgeRate νTilde q.edge - edgeRate ν q.edge) /
          (M.edgeCard q.edge : ℝ)) ≤ 2 * (δ / μmin) := by
      have hinner : (νTilde q - ν q) - (edgeRate νTilde q.edge - edgeRate ν q.edge) /
          (M.edgeCard q.edge : ℝ) ≤ 2 * (δ / μmin) := by
        have h3 : -(δ / μmin) ≤ (edgeRate νTilde q.edge - edgeRate ν q.edge) /
            (M.edgeCard q.edge : ℝ) := by
          have := neg_abs_le ((edgeRate νTilde q.edge - edgeRate ν q.edge) /
            (M.edgeCard q.edge : ℝ))
          rw [abs_div, abs_of_pos (M.edgeCard_cast_pos q.edge)] at this
          linarith
        linarith
      calc
        α * ((νTilde q - ν q) - (edgeRate νTilde q.edge - edgeRate ν q.edge) /
            (M.edgeCard q.edge : ℝ))
            ≤ 1 * (2 * (δ / μmin)) := by
              by_cases hneg : (νTilde q - ν q) -
                  (edgeRate νTilde q.edge - edgeRate ν q.edge) / (M.edgeCard q.edge : ℝ) ≤ 0
              · exact (mul_nonpos_of_nonneg_of_nonpos hα0 hneg).trans (by positivity)
              · push Not at hneg
                exact mul_le_mul hα1 hinner hneg.le zero_le_one
        _ = 2 * (δ / μmin) := one_mul _
    have hident :
        (α * νTilde q + (1 - α) * netReassignment γ q) -
          (α * edgeRate νTilde q.edge + (1 - α) * edgeNetReassignment γ q.edge) /
            (M.edgeCard q.edge : ℝ) =
        -expr U hUsupp q +
          α * ((νTilde q - ν q) - (edgeRate νTilde q.edge - edgeRate ν q.edge) /
            (M.edgeCard q.edge : ℝ)) := by
      dsimp [expr]
      ring
    linarith
  have hqe : eMap p.edge = q.edge := rfl
  have hS_ne : S ≠ 0 := hS.ne'
  have hd_ne : denom ≠ 0 := hdenom_pos.ne'
  have hc_ne : (M.edgeCard q.edge : ℝ) ≠ 0 := (M.edgeCard_cast_pos q.edge).ne'
  rw [hcard_eq, hedge_ν', hnet_γ', hedgeNet_γ', h1mα', hqe]
  have hLHS : α' * ν' p + (1 - α) / denom * netReassignment γ q =
      (α * νTilde q + (1 - α) * netReassignment γ q) / denom := by
    have hνp : ν' p = νTilde q / S := rfl
    rw [hνp]
    dsimp only [α']
    field_simp [hS_ne, hd_ne]
  have hRHS : (α' * (edgeRate νTilde q.edge / S) +
      (1 - α) / denom * edgeNetReassignment γ q.edge) / (M.edgeCard q.edge : ℝ) =
      ((α * edgeRate νTilde q.edge + (1 - α) * edgeNetReassignment γ q.edge) /
        (M.edgeCard q.edge : ℝ)) / denom := by
    dsimp only [α']
    field_simp [hS_ne, hd_ne, hc_ne]
  rw [hLHS, hRHS]
  exact div_lt_div_of_pos_right hnum_lt hdenom_pos

end Papers.arxiv_2607_23778

end
