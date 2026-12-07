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

public import Papers.arxiv_2607_23778.MaxWeight
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessity of `(eq:inccond)` and `(eq:gencond)` for General Policies (Sections 4.2 & 5.2)

This module proves the necessity half of the stability equivalence for general matching policies
and the algebraic implication `(eq:inccond) → (eq:onlcond) → (eq:gencond)` from Doan Dai Nguyen
and Ana Bušić, *Stability in stochastic hypergraph matching I: necessary and sufficient criteria*
(`arXiv:2607.23778`, `main.tex:552-586, 695-735`).

## Main results

* `isStabilizable_of_isOnlineStabilizable`: every online-stabilizable model is stabilizable by a
  general matching policy (projecting dedicated buffers via `aggregateAssignedBuffer`).
* `exists_dual_vector_of_not_inccond`: Farkas / Hahn–Banach dual witness when `¬IncCond M`.
* `isStabilizable_implies_inccond`: direct martingale / optional-stopping proof that general
  policy stabilizability implies `(eq:inccond)`.
* `lemma_inccond_implies_onlcond` (Lemma 5.2, `main.tex:695-735`): `IncCond M → OnlCond M`.
* `onlcond_implies_gencond`: `OnlCond M → GenCond M`.
* `auxY_reassignStep`: exact one-step increment of `auxY` under item reassignment
  (`main.tex:559-583`).
* `lemma_necessity_general_policies` (Lemma 4.1, `main.tex:552-586`): `IsStabilizable M →
  GenCond M`.
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Projection from online assignment policies to general matching policies -/

/-- Projecting a dedicated-buffer step `AdmissibleAssignedStep` via `aggregateAssignedBuffer`
yields an admissible general matching step `AdmissibleStep`. -/
theorem admissibleStep_aggregateAssignedBuffer (M : MatchingModel V)
    {X X' : AssignedBuffer M} {p : M.IncPair} {t : ℕ}
    (hstep : AdmissibleAssignedStep M X p t X') :
    AdmissibleStep M (arrivalBuffer (aggregateAssignedBuffer X) p.vertex t)
      (aggregateAssignedBuffer X') := by
  rcases (admissibleAssignedStep_iff M X p t X').1 hstep with ⟨m, hle, hcard⟩
  let Xplus : AssignedBuffer M := fun q => if q = p then X q + {t} else X q
  have hagg_plus : aggregateAssignedBuffer Xplus =
      arrivalBuffer (aggregateAssignedBuffer X) p.vertex t := by
    funext v
    rw [aggregateAssignedBuffer_apply]
    by_cases hv : v = p.vertex
    · subst hv
      have hpmem : p ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = p.vertex) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩
      rw [← Finset.add_sum_erase _ _ hpmem]
      simp only [Xplus, ↓reduceIte]
      have hrest :
          ∑ q ∈ (Finset.univ.filter (fun q : M.IncPair => q.vertex = p.vertex)).erase p,
            (if q = p then X q + {t} else X q) =
          ∑ q ∈ (Finset.univ.filter (fun q : M.IncPair => q.vertex = p.vertex)).erase p, X q :=
        Finset.sum_congr rfl fun q hq => by simp [Finset.ne_of_mem_erase hq]
      rw [hrest, add_right_comm, Finset.add_sum_erase _ _ hpmem]
      simp [arrivalBuffer_apply, aggregateAssignedBuffer_apply]
    · have hcongr :
          ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), Xplus q =
          ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v), X q := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q ≠ p := fun h => hv ((Finset.mem_filter.1 hq).2.symm.trans (congrArg _ h))
        simp [Xplus, hqp]
      rw [hcongr]
      simp [arrivalBuffer_apply, hv, aggregateAssignedBuffer_apply]
  rw [← hagg_plus]
  have hcard_plus : ∀ q : M.IncPair, (X' q).card + m q.edge = (Xplus q).card := by
    intro q
    have hc : (Xplus q).card = (X q).card + if q = p then 1 else 0 := by
      by_cases hqp : q = p <;> simp [Xplus, hqp]
    rw [hc]
    exact hcard q
  -- Induct on `N = ∑ e : M.Edge, m e`.
  suffices hmain : ∀ (N : ℕ) (Y : AssignedBuffer M) (m : M.Edge → ℕ),
      (∑ e : M.Edge, m e = N) →
      (∀ q : M.IncPair, X' q ≤ Y q) →
      (∀ q : M.IncPair, (X' q).card + m q.edge = (Y q).card) →
      AdmissibleStep M (aggregateAssignedBuffer Y) (aggregateAssignedBuffer X') from
    hmain (∑ e : M.Edge, m e) Xplus m rfl hle hcard_plus
  intro N
  induction N with
  | zero =>
    intro Y m hsum hleY hcardY
    have hm0 : ∀ e : M.Edge, m e = 0 := fun e =>
      Finset.sum_eq_zero_iff.1 hsum e (Finset.mem_univ e)
    have hYX : Y = X' := by
      funext q
      have h1 : X' q ≤ Y q := hleY q
      have h2 : (X' q).card = (Y q).card := by simpa [hm0 q.edge] using hcardY q
      have hsub0 : (Y q - X' q).card = 0 := by
        rw [Multiset.card_sub h1]; omega
      have hsub := Multiset.card_eq_zero.1 hsub0
      calc
        Y q = Y q - X' q + X' q := (tsub_add_cancel_of_le h1).symm
        _ = X' q := by rw [hsub, zero_add]
    rw [hYX]
    exact AdmissibleStep.refl _
  | succ N ih =>
    intro Y m hsum hleY hcardY
    have hex_e : ∃ e₀ : M.Edge, 0 < m e₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∑ e : M.Edge, m e = 0 :=
        Finset.sum_eq_zero fun e _ => Nat.eq_zero_of_le_zero (hno e)
      omega
    obtain ⟨e₀, he₀⟩ := hex_e
    -- For each `v ∈ e₀.1`, pick one element from `Y ⟨v, e₀, hv⟩ - X' ⟨v, e₀, hv⟩`.
    have hel : ∀ (v : V) (hv : v ∈ e₀.1), ∃ a : ℕ, a ∈ Y ⟨v, e₀, hv⟩ - X' ⟨v, e₀, hv⟩ := by
      intro v hv
      have hpos : 0 < (Y ⟨v, e₀, hv⟩ - X' ⟨v, e₀, hv⟩).card := by
        rw [Multiset.card_sub (hleY ⟨v, e₀, hv⟩), ← hcardY ⟨v, e₀, hv⟩]
        simp only
        omega
      exact Multiset.card_pos_iff_exists_mem.1 hpos
    let aOf : ∀ (v : V) (hv : v ∈ e₀.1), ℕ := fun v hv => (hel v hv).choose
    have haOf_mem : ∀ (v : V) (hv : v ∈ e₀.1), aOf v hv ∈ Y ⟨v, e₀, hv⟩ - X' ⟨v, e₀, hv⟩ :=
      fun v hv => (hel v hv).choose_spec
    let matchBuf : BufferState V := fun v => if hv : v ∈ e₀.1 then {aOf v hv} else 0
    have htype : IsTypeMatching M e₀ matchBuf := by
      rw [isTypeMatching_iff]
      intro v
      by_cases hv : v ∈ e₀.1 <;> simp [matchBuf, hv]
    let Y' : AssignedBuffer M := fun q =>
      if hqe : q.edge = e₀ then
        Y q - {aOf q.vertex (hqe ▸ q.mem)}
      else Y q
    have hY'_le : ∀ q : M.IncPair, X' q ≤ Y' q := by
      intro q
      by_cases hqe : q.edge = e₀
      · simp only [Y', hqe, ↓reduceDIte]
        have hqeq : q = ⟨q.vertex, e₀, hqe ▸ q.mem⟩ := MatchingModel.IncPair.ext rfl hqe
        have hmem : aOf q.vertex (hqe ▸ q.mem) ∈ Y q - X' q := by
          have := haOf_mem q.vertex (hqe ▸ q.mem)
          rwa [← hqeq] at this
        have hsing : ({aOf q.vertex (hqe ▸ q.mem)} : Multiset ℕ) ≤ Y q - X' q :=
          Multiset.singleton_le.2 hmem
        have hsum_le : X' q + {aOf q.vertex (hqe ▸ q.mem)} ≤ Y q := by
          have h1 := add_le_add_right hsing (X' q)
          rwa [add_comm (X' q) (Y q - X' q), tsub_add_cancel_of_le (hleY q)] at h1
        refine Multiset.le_iff_count.2 fun x => ?_
        have hcnt := Multiset.le_iff_count.1 hsum_le x
        simp only [Multiset.count_add, Multiset.count_sub] at hcnt ⊢
        omega
      · simp only [Y', hqe, ↓reduceDIte]
        exact hleY q
    have hsing_le_Y : ∀ (q : M.IncPair) (hqe : q.edge = e₀),
        ({aOf q.vertex (hqe ▸ q.mem)} : Multiset ℕ) ≤ Y q := by
      intro q hqe
      have hqeq : q = ⟨q.vertex, e₀, hqe ▸ q.mem⟩ := MatchingModel.IncPair.ext rfl hqe
      have hmem : aOf q.vertex (hqe ▸ q.mem) ∈ Y q - X' q := by
        have := haOf_mem q.vertex (hqe ▸ q.mem)
        rwa [← hqeq] at this
      exact (Multiset.singleton_le.2 hmem).trans (Multiset.sub_le_self _ _)
    have hadm : IsAdmissibleMatching matchBuf (aggregateAssignedBuffer Y) := by
      rw [isAdmissibleMatching_iff]
      intro v
      by_cases hv : v ∈ e₀.1
      · simp only [matchBuf, hv, ↓reduceDIte, aggregateAssignedBuffer_apply]
        let q₀ : M.IncPair := ⟨v, e₀, hv⟩
        have hq₀mem : q₀ ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ q₀, rfl⟩
        have hle1 : ({aOf v hv} : Multiset ℕ) ≤ Y q₀ := hsing_le_Y q₀ rfl
        rw [← Finset.add_sum_erase _ _ hq₀mem]
        exact hle1.trans (Multiset.le_add_right _ _)
      · simp [matchBuf, hv]
    have hrealize : realizeMatching (aggregateAssignedBuffer Y) matchBuf =
        aggregateAssignedBuffer Y' := by
      funext v
      simp only [realizeMatching_apply, aggregateAssignedBuffer_apply]
      by_cases hv : v ∈ e₀.1
      · simp only [matchBuf, hv, ↓reduceDIte]
        let q₀ : M.IncPair := ⟨v, e₀, hv⟩
        have hq₀mem : q₀ ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = v) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ q₀, rfl⟩
        rw [← Finset.add_sum_erase _ _ hq₀mem, ← Finset.add_sum_erase _ _ hq₀mem]
        have hrest :
            ∑ q ∈ (Finset.univ.filter (fun q : M.IncPair => q.vertex = v)).erase q₀, Y' q =
            ∑ q ∈ (Finset.univ.filter (fun q : M.IncPair => q.vertex = v)).erase q₀, Y q := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqne : q ≠ q₀ := Finset.ne_of_mem_erase hq
          have hqv : q.vertex = v := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hq)).2
          have hqe : q.edge ≠ e₀ := fun h => hqne (MatchingModel.IncPair.ext hqv h)
          simp [Y', hqe]
        rw [hrest]
        have hq₀eq : Y' q₀ = Y q₀ - {aOf v hv} := by simp [Y', q₀]
        rw [hq₀eq, add_comm (Y q₀), Multiset.add_sub_assoc (hsing_le_Y q₀ rfl), add_comm]
      · simp only [matchBuf, hv, ↓reduceDIte, tsub_zero]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqv : q.vertex = v := (Finset.mem_filter.1 hq).2
        have hqe : q.edge ≠ e₀ := fun h => hv (hqv ▸ h ▸ q.mem)
        simp [Y', hqe]
    refine AdmissibleStep.cons e₀ matchBuf htype hadm ?_
    rw [hrealize]
    let m' : M.Edge → ℕ := Function.update m e₀ (m e₀ - 1)
    have hsum' : ∑ e : M.Edge, m' e = N := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)] at hsum
      have hrest : ∑ e ∈ Finset.univ.erase e₀, m' e = ∑ e ∈ Finset.univ.erase e₀, m e :=
        Finset.sum_congr rfl fun e he => Function.update_of_ne (Finset.ne_of_mem_erase he) _ _
      simp only [m', Function.update_self] at hrest ⊢
      rw [hrest]
      omega
    have hcardY' : ∀ q : M.IncPair, (X' q).card + m' q.edge = (Y' q).card := by
      intro q
      by_cases hqe : q.edge = e₀
      · simp only [Y', m', hqe, ↓reduceDIte, Function.update_self]
        rw [Multiset.card_sub (hsing_le_Y q hqe), Multiset.card_singleton]
        have hcq := hcardY q
        rw [hqe] at hcq
        omega
      · simp only [Y', m', hqe, ↓reduceDIte, Function.update_of_ne hqe]
        exact hcardY q
    exact ih Y' m' hsum' hY'_le hcardY'

/-- Every online-stabilizable matching model is stabilizable by a general matching policy. -/
theorem isStabilizable_of_isOnlineStabilizable (M : MatchingModel V)
    (hstab : IsOnlineStabilizable M) : IsStabilizable M := by
  have hOnl : OnlCond M := lemma_necessity_online_assignment M hstab
  have hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v := exists_incPair_of_onlcond M hOnl
  rcases (isOnlineStabilizable_iff M).1 hstab with ⟨Φ, hΦ⟩
  let liftB : BufferState V → AssignedBuffer M := fun B p =>
    if p = (hcov p.vertex).choose then B p.vertex else 0
  have hagg_lift : ∀ B : BufferState V, aggregateAssignedBuffer (liftB B) = B := by
    intro B
    funext v
    rw [aggregateAssignedBuffer_apply]
    let p₀ := (hcov v).choose
    have hp₀v : p₀.vertex = v := (hcov v).choose_spec
    rw [Finset.sum_eq_single p₀]
    · simp [liftB, p₀, hp₀v]
    · intro p hp hpne
      have hpv : p.vertex = v := (Finset.mem_filter.1 hp).2
      have hne : p ≠ (hcov p.vertex).choose := by rw [hpv]; exact hpne
      simp [liftB, hne]
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ p₀, hp₀v⟩) hnot
  rw [isStabilizable_iff]
  refine ⟨⟨fun B₀ => ?_⟩, ?_⟩
  · let r := Φ.run (liftB B₀)
    let _ : MeasurableSpace r.Ω := r.mΩ
    have _ : IsProbabilityMeasure r.P := r.isProb
    refine
      { Ω := r.Ω
        mΩ := r.mΩ
        P := r.P
        isProb := r.isProb
        hist := r.hist
        arrival := fun t ω => (r.assigned t ω).vertex
        arrival_measurable := fun t v => by
          have heq : {ω : r.Ω | (r.assigned (t + 1) ω).vertex = v} =
              ⋃ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
                {ω : r.Ω | r.assigned (t + 1) ω = p} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨fun h => ⟨r.assigned (t + 1) ω, h, rfl⟩, fun ⟨p, hp, he⟩ => he ▸ hp⟩
          rw [heq]
          exact Finset.measurableSet_biUnion _ fun p _ => r.assigned_measurable t p
        arrival_indep_law := fun t s hs v => by
          have heq : s ∩ {ω : r.Ω | (r.assigned (t + 1) ω).vertex = v} =
              ⋃ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
                (s ∩ {ω : r.Ω | r.assigned (t + 1) ω = p}) := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨fun ⟨hsω, hv⟩ => ⟨r.assigned (t + 1) ω, hv, hsω, rfl⟩,
              fun ⟨p, hp, hsω, he⟩ => ⟨hsω, he ▸ hp⟩⟩
          rw [heq, measure_biUnion_finset]
          · have hsum_eq :
                ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
                  r.P (s ∩ {ω | r.assigned (t + 1) ω = p}) =
                ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
                  ∫⁻ ω in s, ENNReal.ofReal (r.rate t ω p) ∂r.P :=
              Finset.sum_congr rfl fun p _ => r.assigned_law t s hs p
            rw [hsum_eq, ← lintegral_finsetSum]
            · have hpt : ∀ ω : r.Ω,
                  ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
                    ENNReal.ofReal (r.rate t ω p) = ENNReal.ofReal (M.arrivalRate v) := by
                intro ω
                rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => (r.rate_valid t ω).nonneg p),
                  (r.rate_valid t ω).sum_vertex v]
              simp_rw [hpt]
              rw [setLIntegral_const, mul_comm]
            · intro p _
              exact ENNReal.measurable_ofReal.comp
                ((r.rate_measurable t p).mono (r.hist.le t) le_rfl)
          · intro p₁ _ p₂ _ hne
            change Disjoint _ _
            rw [Set.disjoint_left]
            rintro ω ⟨_, h1⟩ ⟨_, h2⟩
            exact hne (h1.symm.trans h2)
          · intro p _
            exact (r.hist.le t _ hs).inter (r.hist.le (t + 1) _ (r.assigned_measurable t p))
        buffer := fun t ω => aggregateAssignedBuffer (r.buffer t ω)
        buffer_adapted := fun t B => by
          have hcnt : Countable (AssignedBuffer M) := inferInstance
          have heq : {ω : r.Ω | aggregateAssignedBuffer (r.buffer t ω) = B} =
              ⋃ X ∈ {X : AssignedBuffer M | aggregateAssignedBuffer X = B},
                {ω : r.Ω | r.buffer t ω = X} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            exact ⟨fun h => ⟨r.buffer t ω, h, rfl⟩, fun ⟨X, hX, he⟩ => he ▸ hX⟩
          rw [heq]
          exact MeasurableSet.biUnion (Set.to_countable _) fun X _ => r.buffer_adapted t X
        buffer_init := fun ω => by rw [r.buffer_init ω, hagg_lift B₀]
        buffer_step := fun t ω => admissibleStep_aggregateAssignedBuffer M (r.buffer_step t ω) }
  · intro B₀
    rw [GeneralPolicyRun.isStabilizing_iff]
    intro T
    let r := Φ.run (liftB B₀)
    have hcl_eq : ∀ ω : r.Ω,
        clearingTime (fun t ω => aggregateAssignedBuffer (r.buffer t ω)) T ω =
          clearingTime r.buffer T ω := by
      intro ω
      classical
      rw [clearingTime_eq, clearingTime_eq, hittingAfter_def, hittingAfter_def]
      have hiff : ∀ j : ℕ,
          aggregateAssignedBuffer (r.buffer (j + T) ω) ∈ ({0} : Set (BufferState V)) ↔
          r.buffer (j + T) ω ∈ ({0} : Set (AssignedBuffer M)) := fun j => by
        simp [aggregateAssignedBuffer_eq_zero_iff]
      refine if_congr (by simp only [hiff]) ?_ rfl
      congr 2
      ext j
      simp only [Set.mem_ofPred_eq, hiff]
    change ∀ᵐ ω ∂r.P,
      r.P⁻[fun ω' => ENat.toENNReal
        (clearingTime (fun t ω => aggregateAssignedBuffer (r.buffer t ω)) T ω') | r.hist T] ω < ∞
    simp_rw [hcl_eq]
    exact (OnlineAssignmentRun.isStabilizing_iff r).1 (hΦ (liftB B₀)) T

/-! ### Dual separation when `¬IncCond M` and direct necessity `IsStabilizable M → IncCond M` -/

/-- Dual separation lemma: if `(eq:inccond)` fails, there exists a nonzero vector `y : V → ℝ`
such that `∑ v ∈ e, y v ≤ 0` for every hyperedge `e ∈ E` and `0 ≤ ∑ v, y v * μ_v`. -/
theorem exists_dual_vector_of_not_inccond (M : MatchingModel V) (hnot : ¬IncCond M) :
    ∃ y : V → ℝ, y ≠ 0 ∧ (∀ e : M.Edge, ∑ v ∈ e.1, y v ≤ 0) ∧
      0 ≤ ∑ v : V, y v * M.arrivalRate v := by
  by_cases hsurj : Function.Surjective M.incidenceMatrix.mulVecLin
  · -- Case 2: `A` is surjective, so `μ ∉ A(ℝ_{>0}^E)`, where `A(ℝ_{>0}^E)` is open and convex.
    have hnotmem : ∀ lam : M.Edge → ℝ, (∀ e : M.Edge, 0 < lam e) →
        M.incidenceMatrix.mulVec lam ≠ M.arrivalRate := by
      intro lam hpos heq
      exact hnot ((incCond_iff M).2 ⟨hsurj, lam, hpos, heq⟩)
    let C : Set (M.Edge → ℝ) := Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)
    have hCopen : IsOpen C := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
    have hCconv : Convex ℝ C := convex_pi fun _ _ => convex_Ioi 0
    let Simg : Set (V → ℝ) := M.incidenceMatrix.mulVecLin '' C
    have hSconv : Convex ℝ Simg := hCconv.linear_image M.incidenceMatrix.mulVecLin
    -- Elementary openness of `Simg` via a linear right inverse of `M.incidenceMatrix.mulVecLin`.
    have hright : ∀ v : V, ∃ b : M.Edge → ℝ, M.incidenceMatrix.mulVec b = Pi.single v 1 :=
      fun v => hsurj (Pi.single v 1)
    let bOf : V → (M.Edge → ℝ) := fun v => (hright v).choose
    have hbOf : ∀ v : V, M.incidenceMatrix.mulVec (bOf v) = Pi.single v 1 :=
      fun v => (hright v).choose_spec
    let sInv : (V → ℝ) → (M.Edge → ℝ) := fun w e => ∑ v : V, w v * bOf v e
    have hsInv_cont : Continuous sInv := by fun_prop
    have hsInv_right : ∀ w : V → ℝ, M.incidenceMatrix.mulVec (sInv w) = w := by
      intro w
      have hvec : sInv w = ∑ v : V, w v • bOf v := by
        funext e
        simp [sInv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvec]
      change M.incidenceMatrix.mulVecLin (∑ v : V, w v • bOf v) = w
      rw [map_sum]
      ext u
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ v : V, w v * M.incidenceMatrix.mulVecLin (bOf v) u =
          if u = v then w v else 0 := by
        intro v
        change w v * M.incidenceMatrix.mulVec (bOf v) u = _
        rw [hbOf v, Pi.single_apply]
        by_cases h : u = v <;> simp [h]
      simp_rw [hterm]
      simp
    have hSopen : IsOpen Simg := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨x₀, hx₀C, rfl⟩
      let g : (V → ℝ) → (M.Edge → ℝ) := fun w => x₀ + sInv (w - M.incidenceMatrix.mulVec x₀)
      have hg_cont : Continuous g := continuous_const.add (hsInv_cont.comp (continuous_id.sub
        continuous_const))
      have hg0 : g (M.incidenceMatrix.mulVec x₀) = x₀ := by
        change x₀ + sInv (M.incidenceMatrix.mulVec x₀ - M.incidenceMatrix.mulVec x₀) = x₀
        funext e
        simp [sInv]
      have hsub : g ⁻¹' C ⊆ Simg := by
        intro w hw
        refine ⟨g w, hw, ?_⟩
        change M.incidenceMatrix.mulVec (x₀ + sInv (w - M.incidenceMatrix.mulVec x₀)) = w
        rw [Matrix.mulVec_add, hsInv_right]
        abel
      have hmem0 : M.incidenceMatrix.mulVecLin x₀ ∈ g ⁻¹' C := by
        change g (M.incidenceMatrix.mulVec x₀) ∈ C
        rw [hg0]
        exact hx₀C
      exact Filter.mem_of_superset ((hCopen.preimage hg_cont).mem_nhds hmem0) hsub
    have hμ_notmem : M.arrivalRate ∉ Simg := by
      rintro ⟨lam, hlam, heq⟩
      exact hnotmem lam (fun e => hlam e (Set.mem_univ e)) heq
    obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hSconv hSopen hμ_notmem
    let y : V → ℝ := fun v => f (Pi.single v 1)
    have hf_eq : ∀ w : V → ℝ, f w = ∑ v : V, w v * y v := by
      intro w
      have hw : w = ∑ v : V, w v • Pi.single v (1 : ℝ) := by
        ext u
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
    have hf_mulVec : ∀ lam : M.Edge → ℝ,
        f (M.incidenceMatrix.mulVec lam) = ∑ e : M.Edge, lam e * (∑ v ∈ e.1, y v) := by
      intro lam
      rw [hf_eq]
      simp_rw [M.incidenceMatrix_mulVec, Finset.sum_mul]
      have hswap :
          ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), lam e * y v =
          ∑ e : M.Edge, ∑ v ∈ e.1, lam e * y v := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext v; simp
      rw [hswap]
      refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    have h1_mem : (fun _ : M.Edge => (1 : ℝ)) ∈ C := fun _ _ => zero_lt_one
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hf0 : ∀ w : V → ℝ, f w = 0 := fun w => by rw [hf_eq, hy0]; simp
      have hlt := hsep (M.incidenceMatrix.mulVecLin (fun _ => 1)) ⟨_, h1_mem, rfl⟩
      rw [hf0, hf0] at hlt
      exact lt_irrefl 0 hlt
    have hedge_le : ∀ e : M.Edge, ∑ v ∈ e.1, y v ≤ 0 := by
      intro e
      by_contra hpos
      push Not at hpos
      let c₀ : ℝ := f (M.incidenceMatrix.mulVec (fun _ => 1))
      let t : ℝ := max 1 ((|f M.arrivalRate - c₀| + 1) / (∑ v ∈ e.1, y v))
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have htge : (|f M.arrivalRate - c₀| + 1) / (∑ v ∈ e.1, y v) ≤ t := le_max_right _ _
      let lam : M.Edge → ℝ := (fun _ => 1) + t • Pi.single e (1 : ℝ)
      have hlamC : lam ∈ C := by
        intro e' _
        by_cases he : e' = e
        · subst he
          simp only [lam, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            Set.mem_Ioi]
          linarith
        · simp [lam, Pi.single_eq_of_ne he]
      have hlt := hsep (M.incidenceMatrix.mulVecLin lam) ⟨lam, hlamC, rfl⟩
      have hval : f (M.incidenceMatrix.mulVecLin lam) = c₀ + t * (∑ v ∈ e.1, y v) := by
        change f (M.incidenceMatrix.mulVec ((fun _ => 1) + t • Pi.single e 1)) = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul, smul_eq_mul]
        congr 1
        rw [hf_mulVec]
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ e) h
      rw [hval] at hlt
      have hmul : |f M.arrivalRate - c₀| + 1 ≤ t * (∑ v ∈ e.1, y v) := (div_le_iff₀ hpos).1 htge
      have habs : f M.arrivalRate - c₀ ≤ |f M.arrivalRate - c₀| := le_abs_self _
      linarith
    have hμ_ge : 0 ≤ ∑ v : V, y v * M.arrivalRate v := by
      have hfμ : f M.arrivalRate = ∑ v : V, y v * M.arrivalRate v := by
        rw [hf_eq]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [← hfμ]
      by_contra hneg
      push Not at hneg
      let c₀ : ℝ := f (M.incidenceMatrix.mulVec (fun _ => 1))
      have hneg' : 0 < -f M.arrivalRate := by linarith
      let ε : ℝ := (-f M.arrivalRate) / (2 * (|c₀| + 1))
      have hεpos : 0 < ε := div_pos hneg' (by positivity)
      have hεC : (fun _ : M.Edge => ε) ∈ C := fun _ _ => hεpos
      have hlt := hsep (M.incidenceMatrix.mulVecLin (fun _ => ε)) ⟨_, hεC, rfl⟩
      have hval : f (M.incidenceMatrix.mulVecLin (fun _ => ε)) = ε * c₀ := by
        have hsmul : (fun _ : M.Edge => ε) = ε • (fun _ : M.Edge => (1 : ℝ)) := by
          funext _; simp
        rw [hsmul, map_smul, map_smul, smul_eq_mul]
        rfl
      rw [hval] at hlt
      have hbound : -(|c₀| + 1) ≤ c₀ := by linarith [neg_abs_le c₀]
      have hεmul : ε * (|c₀| + 1) = (-f M.arrivalRate) / 2 := by
        dsimp [ε]
        have hden : |c₀| + 1 ≠ 0 := by positivity
        field_simp [hden]
      have : -(ε * (|c₀| + 1)) ≤ ε * c₀ := by nlinarith
      linarith
    exact ⟨y, hy_ne, hedge_le, hμ_ge⟩
  · -- Case 1: `A` is not surjective, so `range A < ⊤`; take nonzero `f` vanishing on `range A`.
    have hlt_top : LinearMap.range M.incidenceMatrix.mulVecLin < ⊤ :=
      lt_top_iff_ne_top.2 fun htop => hsurj (LinearMap.range_eq_top.1 htop)
    obtain ⟨f, hfne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt_top
    let y0 : V → ℝ := fun v => f (Pi.single v 1)
    have hf_eq : ∀ w : V → ℝ, f w = ∑ v : V, w v * y0 v := by
      intro w
      have hw : w = ∑ v : V, w v • Pi.single v (1 : ℝ) := by
        ext u
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
    have hy0_ne : y0 ≠ 0 := by
      intro h0
      apply hfne
      apply LinearMap.ext
      intro w
      rw [hf_eq, h0]
      simp
    have hedge0 : ∀ e : M.Edge, ∑ v ∈ e.1, y0 v = 0 := by
      intro e
      have hmem : M.incidenceMatrix.mulVecLin (Pi.single e 1) ∈ LinearMap.ker f :=
        hker ⟨Pi.single e 1, rfl⟩
      rw [LinearMap.mem_ker, hf_eq] at hmem
      have hcalc : ∑ v : V, M.incidenceMatrix.mulVecLin (Pi.single e 1) v * y0 v =
          ∑ v ∈ e.1, y0 v := by
        have hterm : ∀ v : V, M.incidenceMatrix.mulVecLin (Pi.single e 1) v * y0 v =
            if v ∈ e.1 then y0 v else 0 := by
          intro v
          change M.incidenceMatrix.mulVec (Pi.single e 1) v * y0 v = _
          rw [M.incidenceMatrix_mulVec]
          by_cases hv : v ∈ e.1
          · rw [Finset.sum_eq_single e]
            · simp [hv]
            · intro e' _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ e, hv⟩) h
          · have h0 : ∑ e' ∈ Finset.univ.filter (fun e' : M.Edge => v ∈ e'.1),
                (Pi.single e (1 : ℝ)) e' = 0 := by
              refine Finset.sum_eq_zero fun e' he' => ?_
              have hne : e' ≠ e := fun h => hv (h ▸ (Finset.mem_filter.1 he').2)
              simp [Pi.single_eq_of_ne hne]
            rw [h0]
            simp [hv]
        simp_rw [hterm, ← Finset.sum_filter]
        congr 1
        ext v; simp
      rwa [hcalc] at hmem
    by_cases hsum : 0 ≤ ∑ v : V, y0 v * M.arrivalRate v
    · exact ⟨y0, hy0_ne, fun e => (hedge0 e).le, hsum⟩
    · refine ⟨-y0, neg_ne_zero.2 hy0_ne, fun e => ?_, ?_⟩
      · simp [Finset.sum_neg_distrib, hedge0 e]
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        linarith

/-- Direct necessity of `(eq:inccond)` for general matching policies: `IsStabilizable M →
IncCond M`. Uses the dual vector `y` from `exists_dual_vector_of_not_inccond` to build a
submartingale `F(t) = ∑_v y_v Z_v(t)` with `F(0) = y_u > 0`, bounded by `‖y‖₁ (1 + τ) ∈ L¹`,
contradicting `F(τ) = 0`. -/
theorem isStabilizable_implies_inccond (M : MatchingModel V) (hstab : IsStabilizable M) :
    IncCond M := by
  by_contra hnot
  obtain ⟨y, hy_ne, hedge_le, hμ_ge⟩ := exists_dual_vector_of_not_inccond M hnot
  -- Show there exists `u : V` with `0 < y u`.
  have hex_pos : ∃ u : V, 0 < y u := by
    by_contra hall
    push Not at hall
    have hex_neg : ∃ v₀ : V, y v₀ < 0 := by
      by_contra hge
      push Not at hge
      apply hy_ne
      funext v
      exact le_antisymm (hall v) (hge v)
    obtain ⟨v₀, hv₀⟩ := hex_neg
    have hlt0 : ∑ v : V, y v * M.arrivalRate v < 0 := by
      calc
        ∑ v : V, y v * M.arrivalRate v
            < ∑ _v : V, (0 : ℝ) := Finset.sum_lt_sum
              (fun v _ => mul_nonpos_of_nonpos_of_nonneg (hall v) (M.arrivalRate_pos v).le)
              ⟨v₀, Finset.mem_univ v₀, mul_neg_of_neg_of_pos hv₀ (M.arrivalRate_pos v₀)⟩
        _ = 0 := Finset.sum_const_zero
    linarith
  obtain ⟨u, hyu_pos⟩ := hex_pos
  rcases (isStabilizable_iff M).1 hstab with ⟨Φ, hΦ⟩
  let B₀ : BufferState V := fun v => if v = u then {0} else 0
  let r := Φ.run B₀
  let _ : MeasurableSpace r.Ω := r.mΩ
  have hprob : IsProbabilityMeasure r.P := r.isProb
  let τ : r.Ω → WithTop ℕ := clearingTime r.buffer 0
  have hτ_cond : ∀ᵐ ω ∂r.P,
      r.P⁻[fun ω' => ENat.toENNReal (τ ω') | r.hist 0] ω < ∞ :=
    (GeneralPolicyRun.isStabilizing_iff r).1 (hΦ B₀) 0
  obtain ⟨S, hS_hist0, hS_real_pos, hτ_fin⟩ :=
    exists_pos_prob_restrict_lintegral_lt_top r.P (r.hist 0) (r.hist.le 0)
      (fun ω' => ENat.toENNReal (τ ω')) hτ_cond
  have hS_meas : MeasurableSet S := r.hist.le 0 _ hS_hist0
  let μS : Measure r.Ω := r.P.restrict S
  let Fproc : ℕ → r.Ω → ℝ := fun t ω => ∑ v : V, y v * (bufferSize (r.buffer t ω) v : ℝ)
  have hF0 : ∀ ω : r.Ω, Fproc 0 ω = y u := by
    intro ω
    dsimp [Fproc]
    rw [r.buffer_init ω, Finset.sum_eq_single u]
    · simp [B₀, bufferSize_apply]
    · intro v _ hvu; simp [B₀, hvu, bufferSize_apply]
    · intro h; exact absurd (Finset.mem_univ u) h
  -- Total buffer size satisfies `∑ v, bufferSize (r.buffer t ω) v ≤ 1 + t`.
  have htot_le : ∀ (t : ℕ) (ω : r.Ω), ∑ v : V, bufferSize (r.buffer t ω) v ≤ 1 + t := by
    intro t ω
    induction t with
    | zero =>
      rw [r.buffer_init ω, Finset.sum_eq_single u]
      · simp [B₀, bufferSize_apply]
      · intro v _ hvu; simp [B₀, hvu, bufferSize_apply]
      · intro h; exact absurd (Finset.mem_univ u) h
    | succ t ih =>
      obtain ⟨c, _, hcard⟩ := admissibleStep_exists_counts (r.buffer_step t ω)
      have hstep_le : ∀ v : V, bufferSize (r.buffer (t + 1) ω) v ≤
          bufferSize (r.buffer t ω) v + if v = r.arrival (t + 1) ω then 1 else 0 := by
        intro v
        have h1 := hcard v
        rw [bufferSize_arrivalBuffer] at h1
        omega
      calc
        ∑ v : V, bufferSize (r.buffer (t + 1) ω) v
            ≤ ∑ v : V, (bufferSize (r.buffer t ω) v +
                if v = r.arrival (t + 1) ω then 1 else 0) := Finset.sum_le_sum fun v _ => hstep_le v
        _ = (∑ v : V, bufferSize (r.buffer t ω) v) + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp
        _ ≤ (1 + t) + 1 := Nat.add_le_add_right ih 1
        _ = 1 + (t + 1) := by omega
  let Ky : ℝ := ∑ v : V, |y v|
  have hKy_nonneg : 0 ≤ Ky := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF_abs_le : ∀ (t : ℕ) (ω : r.Ω), |Fproc t ω| ≤ Ky * (1 + (t : ℝ)) := by
    intro t ω
    have htot_r : (∑ v : V, (bufferSize (r.buffer t ω) v : ℝ)) ≤ 1 + (t : ℝ) := by
      have := htot_le t ω
      exact_mod_cast this
    calc
      |Fproc t ω| ≤ ∑ v : V, |y v * (bufferSize (r.buffer t ω) v : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : V, |y v| * (bufferSize (r.buffer t ω) v : ℝ) :=
            Finset.sum_congr rfl fun v _ => by
              rw [abs_mul,
                abs_of_nonneg (a := (bufferSize (r.buffer t ω) v : ℝ)) (Nat.cast_nonneg _)]
      _ ≤ ∑ v : V, |y v| * (1 + (t : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hle1 : (bufferSize (r.buffer t ω) v : ℝ) ≤
                ∑ w : V, (bufferSize (r.buffer t ω) w : ℝ) :=
              Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ v)
            exact hle1.trans htot_r
      _ = Ky * (1 + (t : ℝ)) := (Finset.sum_mul _ _ _).symm
  -- One-step inequality `y (r.arrival (t+1) ω) ≤ Fproc (t+1) ω - Fproc t ω`.
  have hF_step_ge : ∀ (t : ℕ) (ω : r.Ω),
      y (r.arrival (t + 1) ω) ≤ Fproc (t + 1) ω - Fproc t ω := by
    intro t ω
    obtain ⟨c, _, hcard⟩ := admissibleStep_exists_counts (r.buffer_step t ω)
    have hdiff_v : ∀ v : V,
        (bufferSize (r.buffer (t + 1) ω) v : ℝ) - (bufferSize (r.buffer t ω) v : ℝ) =
        (if v = r.arrival (t + 1) ω then (1 : ℝ) else 0) -
          ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), (c e : ℝ) := by
      intro v
      have h1 := hcard v
      rw [bufferSize_arrivalBuffer] at h1
      have hcast : (bufferSize (r.buffer (t + 1) ω) v : ℝ) +
          ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), (c e : ℝ) =
          (bufferSize (r.buffer t ω) v : ℝ) + if v = r.arrival (t + 1) ω then 1 else 0 := by
        exact_mod_cast h1
      linarith
    have hF_diff : Fproc (t + 1) ω - Fproc t ω =
        y (r.arrival (t + 1) ω) - ∑ e : M.Edge, (c e : ℝ) * (∑ v ∈ e.1, y v) := by
      dsimp [Fproc]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ v : V,
          y v * (bufferSize (r.buffer (t + 1) ω) v : ℝ) -
            y v * (bufferSize (r.buffer t ω) v : ℝ) =
          (if v = r.arrival (t + 1) ω then y v else 0) -
            ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), (c e : ℝ) * y v := by
        intro v
        rw [← mul_sub, hdiff_v v, mul_sub, Finset.mul_sum]
        congr 1
        · by_cases h : v = r.arrival (t + 1) ω <;> simp [h]
        · exact Finset.sum_congr rfl fun e _ => mul_comm _ _
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp
    rw [hF_diff]
    have hnonpos : ∑ e : M.Edge, (c e : ℝ) * (∑ v ∈ e.1, y v) ≤ 0 :=
      Finset.sum_nonpos fun e _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hedge_le e)
    linarith
  -- Measurability of `Fproc t` (since `BufferState V` is countable!).
  have hF_meas : ∀ t : ℕ, Measurable (Fproc t) := by
    intro t
    have hcnt : Countable (BufferState V) := inferInstance
    let valB : BufferState V → ℝ := fun B => ∑ v : V, y v * (bufferSize B v : ℝ)
    intro s hs
    have hpre : Fproc t ⁻¹' s = ⋃ B ∈ {B : BufferState V | valB B ∈ s},
        {ω : r.Ω | r.buffer t ω = B} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨r.buffer t ω, h, rfl⟩,
        fun ⟨B, hB, he⟩ => by simpa [Fproc, valB, he] using hB⟩
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable _) fun B _ => r.hist.le t _ (r.buffer_adapted t B)
  -- Stopping event `E n = {ω | n < τ ω}` is `r.hist n`-measurable.
  let E : ℕ → Set r.Ω := fun n => {ω | (n : WithTop ℕ) < τ ω}
  have hE_eq : ∀ n : ℕ, E n = ⋂ j ∈ Finset.range (n + 1), {ω | r.buffer j ω ≠ 0} := by
    intro n
    ext ω
    simp only [E, τ, clearingTime_eq, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hlt j hj h0
      have hle := hittingAfter_le_of_mem (u := fun k ω => r.buffer (k + 0) ω)
        (s := {0}) (n := 0) (ω := ω) (Nat.zero_le j) (by simpa using h0)
      exact not_lt_of_ge (hle.trans (WithTop.coe_le_coe.2 (Nat.lt_succ_iff.1 hj))) hlt
    · intro hall
      by_contra hnot
      rw [not_lt] at hnot
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1
        (ne_top_of_le_ne_top WithTop.coe_ne_top hnot)
      have hmle : m ≤ n := WithTop.coe_le_coe.1 (hm.symm ▸ hnot)
      have hex : ∃ j, 0 ≤ j ∧ r.buffer (j + 0) ω ∈ ({0} : Set (BufferState V)) := by
        by_contra hno
        rw [hittingAfter_def] at hm
        dsimp only at hm
        rw [ite_eq_right hno] at hm
        exact WithTop.coe_ne_top hm
      have hmem := hittingAfter_mem_set (u := fun k ω => r.buffer (k + 0) ω)
        (s := {0}) (n := 0) (ω := ω) hex
      rw [← hm] at hmem
      have hbuf0 : r.buffer m ω = 0 := by
        change r.buffer (m + 0) ω ∈ ({0} : Set (BufferState V)) at hmem
        simpa using hmem
      exact hall m (by omega) hbuf0
  have hE_meas_hist : ∀ n : ℕ, MeasurableSet[r.hist n] (E n) := by
    intro n
    rw [hE_eq n]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    exact r.hist.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _ (r.buffer_adapted j 0).compl
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n => r.hist.le n _ (hE_meas_hist n)
  -- Key submartingale step: `0 ≤ ∫ ω in E t, (Fproc (t+1) ω - Fproc t ω) ∂μS`.
  have hsub_step : ∀ t : ℕ, 0 ≤ ∫ ω in E t, (Fproc (t + 1) ω - Fproc t ω) ∂μS := by
    intro t
    have hEtS_hist : MeasurableSet[r.hist t] (E t ∩ S) :=
      (hE_meas_hist t).inter (r.hist.mono (Nat.zero_le t) _ hS_hist0)
    have hEtS_meas : MeasurableSet (E t ∩ S) := (hE_meas t).inter hS_meas
    change 0 ≤ ∫ ω, (Fproc (t + 1) ω - Fproc t ω) ∂(μS.restrict (E t))
    rw [show μS.restrict (E t) = r.P.restrict (E t ∩ S) from
      Measure.restrict_restrict (hE_meas t)]
    have hdiff_int : IntegrableOn (fun ω => Fproc (t + 1) ω - Fproc t ω) (E t ∩ S) r.P := by
      refine Integrable.integrableOn (Integrable.of_bound
        ((hF_meas (t + 1)).sub (hF_meas t)).aestronglyMeasurable
        (Ky * (1 + ((t + 1 : ℕ) : ℝ)) + Ky * (1 + (t : ℝ))) ?_)
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hF_abs_le (t + 1) ω) (hF_abs_le t ω))
    have harr_eq : (fun ω => y (r.arrival (t + 1) ω)) =
        fun ω => ∑ v : V, ({ω' | r.arrival (t + 1) ω' = v}).indicator (fun _ => y v) ω := by
      funext ω
      rw [Finset.sum_eq_single (r.arrival (t + 1) ω)]
      · simp
      · intro v _ hv
        rw [Set.indicator_of_notMem]
        exact fun h => hv h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    have harr_int : IntegrableOn (fun ω => y (r.arrival (t + 1) ω)) (E t ∩ S) r.P := by
      rw [harr_eq]
      refine integrable_finsetSum _ fun v _ => ?_
      exact (integrable_const (y v)).indicator (r.hist.le (t + 1) _ (r.arrival_measurable t v))
    have hle_int : ∫ ω in E t ∩ S, y (r.arrival (t + 1) ω) ∂r.P ≤
        ∫ ω in E t ∩ S, (Fproc (t + 1) ω - Fproc t ω) ∂r.P :=
      setIntegral_mono_on harr_int hdiff_int hEtS_meas fun ω _ => hF_step_ge t ω
    have hval_arr : ∫ ω in E t ∩ S, y (r.arrival (t + 1) ω) ∂r.P =
        r.P.real (E t ∩ S) * ∑ v : V, y v * M.arrivalRate v := by
      rw [harr_eq, integral_finsetSum _ fun v _ =>
        (integrable_const (y v)).indicator (r.hist.le (t + 1) _ (r.arrival_measurable t v))]
      have hterm : ∀ v : V,
          ∫ ω in E t ∩ S, ({ω' | r.arrival (t + 1) ω' = v}).indicator (fun _ => y v) ω ∂r.P =
            r.P.real (E t ∩ S) * (y v * M.arrivalRate v) := by
        intro v
        have hmv : MeasurableSet {ω' : r.Ω | r.arrival (t + 1) ω' = v} :=
          r.hist.le (t + 1) _ (r.arrival_measurable t v)
        rw [setIntegral_indicator hmv, setIntegral_const, smul_eq_mul, Measure.real,
          r.arrival_indep_law t (E t ∩ S) hEtS_hist v, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (M.arrivalRate_pos v).le]
        dsimp [Measure.real]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hnonneg : 0 ≤ r.P.real (E t ∩ S) * ∑ v : V, y v * M.arrivalRate v :=
      mul_nonneg ENNReal.toReal_nonneg hμ_ge
    linarith
  -- Stopped process `Sseq n ω = Fproc 0 ω + ∑ k < n, 1_{E k} (Fproc (k+1) - Fproc k)`.
  let Sseq : ℕ → r.Ω → ℝ := fun n ω =>
    Fproc 0 ω + ∑ k ∈ Finset.range n, (E k).indicator (fun ω => Fproc (k + 1) ω - Fproc k ω) ω
  have hS_eq : ∀ (n : ℕ) (ω : r.Ω),
      Sseq n ω = match τ ω with
        | ⊤ => Fproc n ω
        | (m : ℕ) => Fproc (min n m) ω := by
    intro n ω
    induction n with
    | zero => cases hτ : τ ω <;> simp [Sseq]
    | succ n ih =>
      simp only [Sseq, Finset.sum_range_succ, ← add_assoc]
      change Sseq n ω + (E n).indicator (fun ω => Fproc (n + 1) ω - Fproc n ω) ω = _
      rw [ih]
      cases hτ : τ ω with
      | top =>
        rw [Set.indicator_of_mem (by simp [E, hτ])]
        ring
      | coe m =>
        dsimp only
        by_cases hnm : n < m
        · rw [Set.indicator_of_mem (by simp [E, hτ, hnm]), Nat.min_eq_left (le_of_lt hnm),
            Nat.min_eq_left hnm]
          ring
        · rw [Set.indicator_of_notMem (by simp [E, hτ, hnm]), add_zero,
            Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  have hS_meas : ∀ n : ℕ, Measurable (Sseq n) := by
    intro n
    change Measurable (fun ω => Fproc 0 ω +
      ∑ k ∈ Finset.range n, (E k).indicator (fun ω => Fproc (k + 1) ω - Fproc k ω) ω)
    simp_rw [hF0]
    exact measurable_const.add (Finset.measurable_sum _ fun k _ =>
      ((hF_meas (k + 1)).sub (hF_meas k)).indicator (hE_meas k))
  have hS_int_ge : ∀ n : ℕ, r.P.real S * y u ≤ ∫ ω, Sseq n ω ∂μS := by
    intro n
    induction n with
    | zero =>
      have h0 : Sseq 0 = fun _ => y u := funext fun ω => by simp [Sseq, hF0 ω]
      rw [h0, integral_const, smul_eq_mul]
      simp [μS, Measure.real]
    | succ n ih =>
      have hstep_S : ∀ ω, Sseq (n + 1) ω =
          Sseq n ω + (E n).indicator (fun ω => Fproc (n + 1) ω - Fproc n ω) ω := fun ω => by
        simp [Sseq, Finset.sum_range_succ, add_assoc]
      simp_rw [hstep_S]
      have hSn_int : Integrable (Sseq n) μS := by
        refine Integrable.of_bound (hS_meas n).aestronglyMeasurable (Ky * (1 + (n : ℝ))) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, hS_eq n ω]
        cases hτ : τ ω with
        | top => exact hF_abs_le n ω
        | coe m =>
          dsimp only
          have hmin : ((min n m : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.min_le_left n m)
          exact (hF_abs_le (min n m) ω).trans (mul_le_mul_of_nonneg_left (by linarith) hKy_nonneg)
      have hdiff_int : Integrable ((E n).indicator (fun ω => Fproc (n + 1) ω - Fproc n ω)) μS := by
        refine Integrable.of_bound
          (((hF_meas (n + 1)).sub (hF_meas n)).indicator (hE_meas n)).aestronglyMeasurable
          (Ky * (1 + ((n + 1 : ℕ) : ℝ)) + Ky * (1 + (n : ℝ))) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        by_cases hn : ω ∈ E n
        · rw [Set.indicator_of_mem hn]
          exact (abs_sub _ _).trans (add_le_add (hF_abs_le (n + 1) ω) (hF_abs_le n ω))
        · rw [Set.indicator_of_notMem hn, abs_zero]
          positivity
      rw [integral_add hSn_int hdiff_int, integral_indicator (hE_meas n)]
      linarith [hsub_step n]
  -- Dominated convergence with `bound ω = Ky * (1 + (ENat.toENNReal (τ ω)).toReal)`.
  have hτ_meas : Measurable (fun ω => ENat.toENNReal (τ ω)) := by
    have hfun : (fun ω => ENat.toENNReal (τ ω)) =
        fun ω => ⨆ N : ℕ, ∑ n ∈ Finset.range N, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      funext ω
      rw [toENNReal_eq_tsum_indicator τ ω, ENNReal.tsum_eq_iSup_nat]
    rw [hfun]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
      measurable_const.indicator (hE_meas n)
  have hτ_ae_ne_top : ∀ᵐ ω ∂μS, τ ω ≠ ⊤ := by
    filter_upwards [ae_lt_top' hτ_meas.aemeasurable hτ_fin.ne] with ω hω htop
    rw [htop] at hω
    exact lt_irrefl ⊤ hω
  let bound : r.Ω → ℝ := fun ω => Ky * (1 + (ENat.toENNReal (τ ω)).toReal)
  have hbound_int : Integrable bound μS :=
    ((integrable_const (1 : ℝ)).add
      (integrable_toReal_of_lintegral_ne_top hτ_meas.aemeasurable hτ_fin.ne)).const_mul Ky
  have hS_bound : ∀ n : ℕ, ∀ᵐ ω ∂μS, ‖Sseq n ω‖ ≤ bound ω := by
    intro n
    filter_upwards [hτ_ae_ne_top] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    rw [Real.norm_eq_abs, hS_eq n ω, ← hm]
    dsimp only
    have hmin : ((min n m : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (Nat.min_le_right n m)
    have hto : (ENat.toENNReal (τ ω)).toReal = (m : ℝ) := by
      have h1 : ENat.toENNReal (τ ω) = (m : ℝ≥0∞) := by rw [← hm]; rfl
      rw [h1, ENNReal.toReal_natCast]
    dsimp [bound]
    rw [hto]
    exact (hF_abs_le (min n m) ω).trans (mul_le_mul_of_nonneg_left (by linarith) hKy_nonneg)
  have hS_lim : ∀ᵐ ω ∂μS, Tendsto (fun n => Sseq n ω) atTop (𝓝 0) := by
    filter_upwards [hτ_ae_ne_top] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    have hex : ∃ j, 0 ≤ j ∧ r.buffer (j + 0) ω ∈ ({0} : Set (BufferState V)) := by
      by_contra hno
      have htop : τ ω = ⊤ := by
        simp only [τ, clearingTime_eq, hittingAfter_def]
        exact ite_eq_right hno
      exact hω htop
    have hmem := hittingAfter_mem_set (u := fun k ω => r.buffer (k + 0) ω)
      (s := {0}) (n := 0) (ω := ω) hex
    have hm' : hittingAfter (fun k ω => r.buffer (k + 0) ω) {0} 0 ω = (m : WithTop ℕ) := by
      rw [← clearingTime_eq]; exact hm.symm
    rw [hm'] at hmem
    have hbuf0 : r.buffer m ω = 0 := by
      change r.buffer (m + 0) ω ∈ ({0} : Set (BufferState V)) at hmem
      simpa using hmem
    refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn => ?_
    rw [hS_eq n ω, ← hm]
    dsimp only
    rw [Nat.min_eq_right hn]
    simp [Fproc, hbuf0]
  have htend := tendsto_integral_of_dominated_convergence bound
    (fun n => (hS_meas n).aestronglyMeasurable) hbound_int hS_bound hS_lim
  rw [integral_zero] at htend
  have hle0 : r.P.real S * y u ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hS_int_ge)
  nlinarith

/-! ### Lemma 5.2 (`IncCond → OnlCond`), `OnlCond → GenCond`, and Lemma 4.1 -/

/-- **Lemma 5.2 (`main.tex:695-735`)**:
Condition `(eq:inccond)` implies `(eq:onlcond)`. -/
theorem lemma_inccond_implies_onlcond (M : MatchingModel V) (hInc : IncCond M) : OnlCond M := by
  rcases (incCond_iff M).1 hInc with ⟨hsurj, lam, hlam_pos, hlam_eq⟩
  rw [onlCond_iff]
  intro U hUsupp
  let ζ0 : M.IncPair → ℝ := fun p => if p ∈ U then 1 else 0
  let η0 : V → ℝ := fun v =>
    ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), ζ0 p
  obtain ⟨ξ0, hξ0⟩ := hsurj η0
  -- Choose `ε > 0` small enough so `lam e - ε + ε * ξ0 e ≥ 0` for all `e : M.Edge`.
  let Kmax : ℝ := Finset.univ.sup'
    (by
      obtain ⟨v₀⟩ := M.nonempty_vertex
      by_contra hemp
      have hno : ∀ e : M.Edge, False := fun e => hemp ⟨e, Finset.mem_univ e⟩
      have h0 : M.incidenceMatrix.mulVec lam v₀ = 0 := by
        rw [M.incidenceMatrix_mulVec]
        exact Finset.sum_eq_zero fun e _ => (hno e).elim
      have h1 := congrFun hlam_eq v₀
      linarith [M.arrivalRate_pos v₀])
    (fun e : M.Edge => (1 + |ξ0 e|) / lam e)
  have hKmax_ge : ∀ e : M.Edge, (1 + |ξ0 e|) / lam e ≤ Kmax :=
    fun e => Finset.le_sup' (fun e : M.Edge => (1 + |ξ0 e|) / lam e) (Finset.mem_univ e)
  have hKmax_pos : 0 < Kmax := by
    obtain ⟨v₀⟩ := M.nonempty_vertex
    have hex_e : ∃ e : M.Edge, True := by
      by_contra hno
      push Not at hno
      have h0 : M.incidenceMatrix.mulVec lam v₀ = 0 := by
        rw [M.incidenceMatrix_mulVec]
        exact Finset.sum_eq_zero fun e _ => False.elim (hno e)
      have h1 := congrFun hlam_eq v₀
      linarith [M.arrivalRate_pos v₀]
    obtain ⟨e₀, _⟩ := hex_e
    exact lt_of_lt_of_le (div_pos (by positivity) (hlam_pos e₀)) (hKmax_ge e₀)
  let ε : ℝ := 1 / (2 * Kmax)
  have hεpos : 0 < ε := by positivity
  let ν : M.IncPair → ℝ := fun p => lam p.edge - ε * ζ0 p + ε * ξ0 p.edge
  have hν_rate : IsAssignmentRate M ν := by
    rw [isAssignmentRate_iff]
    refine ⟨fun p => ?_, fun v => ?_⟩
    · have hζle : ζ0 p ≤ 1 := by unfold ζ0; split_ifs <;> norm_num
      have hξle : -|ξ0 p.edge| ≤ ξ0 p.edge := neg_abs_le _
      have hbound : ε * (1 + |ξ0 p.edge|) ≤ lam p.edge / 2 := by
        have h1 : (1 + |ξ0 p.edge|) / lam p.edge ≤ Kmax := hKmax_ge p.edge
        have h2 : 1 + |ξ0 p.edge| ≤ Kmax * lam p.edge := (div_le_iff₀ (hlam_pos p.edge)).1 h1
        have h3 : ε * (Kmax * lam p.edge) = lam p.edge / 2 := by
          dsimp [ε]
          field_simp [hKmax_pos.ne']
        nlinarith
      nlinarith [hlam_pos p.edge]
    · dsimp [ν]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), lam p.edge =
          M.incidenceMatrix.mulVec lam v := by
        rw [M.sum_incPair_vertex, M.incidenceMatrix_mulVec]
        exact Finset.sum_attach _ _
      have h2 : ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), ξ0 p.edge =
          M.incidenceMatrix.mulVec ξ0 v := by
        rw [M.sum_incPair_vertex, M.incidenceMatrix_mulVec]
        exact Finset.sum_attach _ _
      have h3 : M.incidenceMatrix.mulVec ξ0 v = η0 v := congrFun hξ0 v
      rw [h1, h2, h3, congrFun hlam_eq v]
      dsimp [η0]
      ring
  refine ⟨ν, hν_rate, fun p hpU => ?_⟩
  have hedge : edgeRate ν p.edge =
      (M.edgeCard p.edge : ℝ) * (lam p.edge + ε * ξ0 p.edge) -
        ε * ((U.filter (fun q : M.IncPair => q.edge = p.edge)).card : ℝ) := by
    rw [edgeRate_eq_sum]
    have hsplit :
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), ν q =
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge),
          ((lam p.edge + ε * ξ0 p.edge) - ε * ζ0 q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      dsimp [ν]
      rw [(Finset.mem_filter.1 hq).2]
      ring
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : ((Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge)).card : ℝ) =
        (M.edgeCard p.edge : ℝ) := by exact_mod_cast M.card_incPair_edge p.edge
    have hζsum :
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), ζ0 q =
        ((U.filter (fun q : M.IncPair => q.edge = p.edge)).card : ℝ) := by
      dsimp [ζ0]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext q
      simp [and_comm]
    rw [hcard, hζsum]
  have hcard_lt : ((U.filter (fun q : M.IncPair => q.edge = p.edge)).card : ℝ) <
      (M.edgeCard p.edge : ℝ) := Nat.cast_lt.2 (hUsupp.card_slice_lt p.edge)
  have he_pos : (0 : ℝ) < (M.edgeCard p.edge : ℝ) := M.edgeCard_cast_pos p.edge
  have hζp : ζ0 p = 1 := by simp [ζ0, hpU]
  rw [hedge, lt_div_iff₀ he_pos]
  dsimp [ν]
  rw [hζp]
  nlinarith

/-- `(eq:onlcond)` immediately implies `(eq:gencond)` by choosing `α = 1` and `γ = 0`. -/
theorem onlcond_implies_gencond (M : MatchingModel V) (hOnl : OnlCond M) : GenCond M := by
  rw [genCond_iff]
  intro U hU
  obtain ⟨ν, hν, hlt⟩ := (onlCond_iff M).1 hOnl U hU
  refine ⟨ν, 0, 1, hν, isReassignmentRate_zero M U, zero_le_one, le_rfl, fun p hp => ?_⟩
  simpa using hlt p hp

/-- Reassignment invariance of the auxiliary process `Y` (`main.tex:559-583`): moving a single
item of class `t.vertex` from `t.src` to `t.dst` changes `auxY` by `1_{dst} - 1_{src}` minus the
corresponding edge averages, independent of any realized matchings. -/
theorem auxY_reassign_diff (M : MatchingModel V) (X X' : AssignedBuffer M)
    (t : ReassignTriple M) (m : M.Edge → ℕ)
    (hcard : ∀ q : M.IncPair,
      ((X' q).card : ℝ) + (m q.edge : ℝ) =
        ((X q).card : ℝ) + (if q = t.dstPair then 1 else 0) -
          (if q = t.srcPair then 1 else 0)) (q : M.IncPair) :
    auxY M X' q - auxY M X q =
      ((if q = t.dstPair then (1 : ℝ) else 0) - if q = t.srcPair then 1 else 0) -
      ((if q.edge = t.dst then (1 : ℝ) else 0) - if q.edge = t.src then 1 else 0) /
        (M.edgeCard q.edge : ℝ) := by
  have hreal : ∀ r : M.IncPair,
      ((X' r).card : ℝ) = ((X r).card : ℝ) + (if r = t.dstPair then 1 else 0) -
        (if r = t.srcPair then 1 else 0) - (m r.edge : ℝ) := fun r => by linarith [hcard r]
  have hsum :
      ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), ((X' r).card : ℝ) =
      (∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), ((X r).card : ℝ)) +
        (if q.edge = t.dst then 1 else 0) - (if q.edge = t.src then 1 else 0) -
        (M.edgeCard q.edge : ℝ) * (m q.edge : ℝ) := by
    have hrw :
        ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge), ((X' r).card : ℝ) =
        ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge),
          (((X r).card : ℝ) + (if r = t.dstPair then 1 else 0) -
            (if r = t.srcPair then 1 else 0) - (m q.edge : ℝ)) :=
      Finset.sum_congr rfl fun r hr => by rw [hreal r, (Finset.mem_filter.1 hr).2]
    rw [hrw, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
    have hcard_e : ((Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)).card : ℝ) =
        (M.edgeCard q.edge : ℝ) := by exact_mod_cast M.card_incPair_edge q.edge
    have hite_pair : ∀ p₀ : M.IncPair,
        ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge),
          (if r = p₀ then (1 : ℝ) else 0) = if q.edge = p₀.edge then 1 else 0 := by
      intro p₀
      by_cases hqe : q.edge = p₀.edge
      · rw [ite_eq_left hqe, Finset.sum_ite_eq']
        have hmem : p₀ ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ p₀, hqe.symm⟩
        simp [hmem]
      · rw [ite_eq_right hqe]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrne : r ≠ p₀ := fun h => hqe ((Finset.mem_filter.1 hr).2.symm.trans (congrArg _ h))
        simp [hrne]
    rw [hcard_e, hite_pair t.dstPair, hite_pair t.srcPair, t.dstPair_edge, t.srcPair_edge]
  have hpos : (M.edgeCard q.edge : ℝ) ≠ 0 := (M.edgeCard_cast_pos q.edge).ne'
  rw [auxY_eq M X' q, auxY_eq M X q, hreal q, hsum]
  field_simp [hpos]
  ring

/-- **Lemma 4.1 (`main.tex:552-586`)**:
Condition `(eq:gencond)` is necessary for stability within the class of general matching
policies. -/
theorem lemma_necessity_general_policies (M : MatchingModel V) (hstab : IsStabilizable M) :
    GenCond M :=
  onlcond_implies_gencond M
    (lemma_inccond_implies_onlcond M (isStabilizable_implies_inccond M hstab))

end Papers.arxiv_2607_23778

end
