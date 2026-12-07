module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24386.Sparsification

import Mathlib.Tactic.Linarith

/-!
# Demand Sparsification: Line-Supported OD Splitting (Section 5.3)

Line-supported DPTN OD splitting theory, objective invariance under restriction to line-supported
routes, and the non-degenerate active OD-splitting step witness from *Line Planning at Scale:
Models, Methods, and Insights* (`arXiv:2606.24386`, Sections 4.2, 5.3, and 6.1):

## Main declarations

- **Line-supported DPTN routes**: `IsSupportedDPTNRoute`, `isSupportedDPTNRoute_iff`,
  `eq_zero_of_isDPTNFeasible_of_not_isSupportedDPTNRoute`, `IsShortestSupportedDPTNRoute`,
  `isShortestSupportedDPTNRoute_iff`, `IsMinLenShortestSupportedDPTNRoute`,
  `isMinLenShortestSupportedDPTNRoute_iff`, `minShortestSupportedDPTNLength`,
  `minShortestSupportedDPTNLength_eq_of_isMinLen`,
  `exists_isMinLenShortestSupportedDPTNRoute_of_exists`,
  `minShortestSupportedDPTNLength_le_of_isShortest`, `IsSupportedDPTNRoute.split_at_transfer`,
  `IsMinLenShortestSupportedDPTNRoute.transfer_ne_endpoints`, `isShortestSupportedDPTNRoute_split`.
- **Line-supported OD splitting**: `IsSupportedODSplitStep`, `isSupportedODSplitStep_iff`,
  `supportedODSplitPotential`, `supportedODSplitPotential_def`,
  `IsSupportedODSplitStep.isDemandMatrix`, `IsSupportedODSplitStep.netFlow_eq`,
  `IsSupportedODSplitStep.totalDemand_eq`, `IsSupportedODSplitStep.potential_lt`,
  `exists_supportedODSplitting_terminal`.
- **DPTN objective invariance & witnesses**: `dptnOptVal_eq_supported`,
  `exists_nontrivial_odSplitStep`, `exists_nontrivial_supportedODSplitStep`.

## Source correspondence

- `Sections/4Models.tex` (Section 4.2) & `Sections/6Results.tex` (Section 6.1):
  `IsSupportedDPTNRoute`, `eq_zero_of_isDPTNFeasible_of_not_isSupportedDPTNRoute`,
  `dptnOptVal_eq_supported`.
- `Sections/5Solution.tex`, Section 5.3 (`sec:preprocessing`, *OD splitting*):
  `IsSupportedODSplitStep`, `exists_supportedODSplitting_terminal`,
  `exists_nontrivial_odSplitStep`, `exists_nontrivial_supportedODSplitStep`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

section ODSplitting

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

section SupportedODSplitting

variable [Fintype L]

private def allowSup : (Σ u v : DPTNVertex inst, DPTNHom inst u v) → Prop :=
  fun a ↦ DPTNHom.isRD a.2.2 → (dptnLines inst a.2.2).Nonempty

private lemma allowSup_nonRD {u v : DPTNVertex inst} (e : DPTNHom inst u v)
    (h : ¬ DPTNHom.isRD e) : allowSup inst ⟨u, v, e⟩ := fun hrd ↦ absurd hrd h

/-- A line-supported DPTN route (`IsDPTNRoute` whose running and dwelling arcs `\mathcal{E}^{RD}`
each have nonempty supporting line set `dptnLines inst a.2.2`, per `Sections/4Models.tex` and
`Sections/6Results.tex`). -/
def IsSupportedDPTNRoute {o d : S} (q : DPTNStationRoute inst o d) : Prop :=
  IsDPTNRoute inst q ∧ ∀ a ∈ q.1.arrows, DPTNHom.isRD a.2.2 → (dptnLines inst a.2.2).Nonempty

@[simp] lemma isSupportedDPTNRoute_iff {o d : S} (q : DPTNStationRoute inst o d) :
    IsSupportedDPTNRoute inst q ↔ IsDPTNRoute inst q ∧
      ∀ a ∈ q.1.arrows, DPTNHom.isRD a.2.2 → (dptnLines inst a.2.2).Nonempty :=
  Iff.rfl

/-- Any DPTN route traversing an unsupported (`0`-line) running or dwelling arc must carry zero
passenger flow in every feasible `DPTN` solution. -/
theorem eq_zero_of_isDPTNFeasible_of_not_isSupportedDPTNRoute [DecidableEq S] [Fintype S]
    [Fintype OD] [Fintype inst.ptn.edgeSet] {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ}
    {y : L → ℕ} {z : L → Bool} (hfeas : IsDPTNFeasible inst x u y z)
    {k : OD} {q : DPTNRoute inst k} (hq_mem : q ∈ dptnRouteFinset inst k)
    (hnotsup : ¬ IsSupportedDPTNRoute inst q) : x k q = 0 := by
  classical
  have hroute : IsDPTNRoute inst q := (mem_dptnRouteFinset_iff inst).mp hq_mem
  rw [isSupportedDPTNRoute_iff, not_and] at hnotsup
  have hex : ∃ a ∈ q.1.arrows, DPTNHom.isRD a.2.2 ∧ dptnLines inst a.2.2 = ∅ := by
    have h := hnotsup hroute; push Not at h; exact h
  obtain ⟨a, ha, hrd, hemp⟩ := hex
  have hcap := hfeas.2.2.2.1 a hrd
  rw [hemp, Finset.sum_empty] at hcap
  let F : OD → ℝ := fun k' ↦
    ∑ q' ∈ (dptnRouteFinset inst k').filter (fun q' ↦ a ∈ q'.1.arrows), x k' q'
  have h1 : x k q ≤ F k :=
    Finset.single_le_sum (fun q' _ ↦ hfeas.1 k q') (Finset.mem_filter.mpr ⟨hq_mem, ha⟩)
  have h2 : F k ≤ ∑ k' : OD, F k' :=
    Finset.single_le_sum (f := F) (fun k' _ ↦ Finset.sum_nonneg fun q' _ ↦ hfeas.1 k' q')
      (Finset.mem_univ k)
  refine le_antisymm (le_trans (le_trans (h1.trans h2) ?_) hcap) (hfeas.1 k q)
  exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr (by ext q'; simp) fun _ _ ↦ rfl)

/-- Predicate expressing that `q` is a shortest line-supported DPTN route from `o` to `d`. -/
def IsShortestSupportedDPTNRoute {o d : S} (q : DPTNStationRoute inst o d) : Prop :=
  IsSupportedDPTNRoute inst q ∧
    ∀ q' : DPTNStationRoute inst o d, IsSupportedDPTNRoute inst q' →
      dptnRouteTime inst q ≤ dptnRouteTime inst q'

@[simp] lemma isShortestSupportedDPTNRoute_iff {o d : S} (q : DPTNStationRoute inst o d) :
    IsShortestSupportedDPTNRoute inst q ↔
      IsSupportedDPTNRoute inst q ∧
        ∀ q' : DPTNStationRoute inst o d, IsSupportedDPTNRoute inst q' →
          dptnRouteTime inst q ≤ dptnRouteTime inst q' := Iff.rfl

/-- Predicate expressing that `q` is a minimum-length shortest line-supported DPTN route. -/
def IsMinLenShortestSupportedDPTNRoute {o d : S} (q : DPTNStationRoute inst o d) : Prop :=
  IsShortestSupportedDPTNRoute inst q ∧
    ∀ q' : DPTNStationRoute inst o d, IsShortestSupportedDPTNRoute inst q' →
      q.1.length ≤ q'.1.length

lemma isMinLenShortestSupportedDPTNRoute_iff {o d : S} (q : DPTNStationRoute inst o d) :
    IsMinLenShortestSupportedDPTNRoute inst q ↔
      IsShortestSupportedDPTNRoute inst q ∧
        ∀ q' : DPTNStationRoute inst o d, IsShortestSupportedDPTNRoute inst q' →
          q.1.length ≤ q'.1.length := Iff.rfl

/-- Minimum arc length among all shortest line-supported DPTN routes from `o` to `d`. -/
noncomputable def minShortestSupportedDPTNLength (o d : S) : ℕ := by
  classical
  exact if h : ∃ q : DPTNStationRoute inst o d, IsMinLenShortestSupportedDPTNRoute inst q then
    (Classical.choose h).1.length
  else 0

lemma minShortestSupportedDPTNLength_eq_of_isMinLen {o d : S} {q : DPTNStationRoute inst o d}
    (hq : IsMinLenShortestSupportedDPTNRoute inst q) :
    minShortestSupportedDPTNLength inst o d = q.1.length := by
  classical
  have hex : ∃ q' : DPTNStationRoute inst o d, IsMinLenShortestSupportedDPTNRoute inst q' := ⟨q, hq⟩
  simp only [minShortestSupportedDPTNLength, hex, ↓reduceDIte]
  exact le_antisymm ((Classical.choose_spec hex).2 q hq.1) (hq.2 _ (Classical.choose_spec hex).1)

lemma exists_isMinLenShortestSupportedDPTNRoute_of_exists [Finite S] {o d : S}
    (hex : ∃ q : DPTNStationRoute inst o d, IsSupportedDPTNRoute inst q) :
    ∃ q : DPTNStationRoute inst o d, IsMinLenShortestSupportedDPTNRoute inst q :=
  exists_isMinLenShortestAllowRoute_of_exists inst (allowSup inst) hex

lemma minShortestSupportedDPTNLength_le_of_isShortest [Finite S] {o d : S}
    {q : DPTNStationRoute inst o d} (hq : IsShortestSupportedDPTNRoute inst q) :
    minShortestSupportedDPTNLength inst o d ≤ q.1.length := by
  obtain ⟨q_m, hqm⟩ := exists_isMinLenShortestSupportedDPTNRoute_of_exists inst ⟨q, hq.1⟩
  rw [minShortestSupportedDPTNLength_eq_of_isMinLen inst hqm]; exact hqm.2 q hq

theorem IsSupportedDPTNRoute.split_at_transfer {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsSupportedDPTNRoute inst q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows)
    (hto : t ≠ o) (htd : t ≠ d) :
    ∃ (q₁ : DPTNStationRoute inst o t) (q₂ : DPTNStationRoute inst t d),
      IsSupportedDPTNRoute inst q₁ ∧ IsSupportedDPTNRoute inst q₂ ∧
      q₁.1.length < q.1.length ∧ q₂.1.length < q.1.length ∧
      dptnStationRouteTransfers inst q₁ + dptnStationRouteTransfers inst q₂ + 1 =
        dptnStationRouteTransfers inst q ∧
      dptnRouteTime inst q₁ + dptnRouteTime inst q₂ + inst.transferPenalty =
        dptnRouteTime inst q :=
  allowRoute_split_at_transfer inst (allowSup inst) (allowSup_nonRD inst) hq hmem hto htd

theorem IsMinLenShortestSupportedDPTNRoute.transfer_ne_endpoints {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsMinLenShortestSupportedDPTNRoute inst q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows) :
    t ≠ o ∧ t ≠ d :=
  isMinLenShortestAllowRoute_transfer_ne_endpoints inst (allowSup inst) (allowSup_nonRD inst)
    hq hmem

theorem isShortestSupportedDPTNRoute_split {o d t : S}
    {c₁ c₂ : inst.ptn.edgeSet} {hc₁ : t ∈ c₁.1} {hc₂ : t ∈ c₂.1} {hne : c₁ ≠ c₂}
    {q : DPTNStationRoute inst o d} (hq : IsShortestSupportedDPTNRoute inst q)
    (hmem : (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows)
    (hto : t ≠ o) (htd : t ≠ d)
    {q₁ : DPTNStationRoute inst o t} {q₂ : DPTNStationRoute inst t d}
    (hq₁ : IsSupportedDPTNRoute inst q₁) (hq₂ : IsSupportedDPTNRoute inst q₂)
    (htime : dptnRouteTime inst q₁ + dptnRouteTime inst q₂ + inst.transferPenalty =
      dptnRouteTime inst q) :
    IsShortestSupportedDPTNRoute inst q₁ ∧ IsShortestSupportedDPTNRoute inst q₂ :=
  isShortestAllowRoute_split inst (allowSup inst) (allowSup_nonRD inst) hq hmem hto htd hq₁ hq₂
    htime

/-- One OD-splitting step over shortest line-supported DPTN routes (`Sections/5Solution.tex`,
Section 5.3). -/
def IsSupportedODSplitStep [DecidableEq S] (D D' : S → S → ℝ) : Prop :=
  ∃ (o d t : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : t ∈ c₁.1) (hc₂ : t ∈ c₂.1)
    (hne : c₁ ≠ c₂) (q : DPTNStationRoute inst o d),
    o ≠ d ∧ 0 < D o d ∧ IsMinLenShortestSupportedDPTNRoute inst q ∧
    (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
      DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows ∧
    D' = odSplitMatrix D o d t

lemma isSupportedODSplitStep_iff [DecidableEq S] (D D' : S → S → ℝ) :
    IsSupportedODSplitStep inst D D' ↔
      ∃ (o d t : S) (c₁ c₂ : inst.ptn.edgeSet) (hc₁ : t ∈ c₁.1) (hc₂ : t ∈ c₂.1)
        (hne : c₁ ≠ c₂) (q : DPTNStationRoute inst o d),
        o ≠ d ∧ 0 < D o d ∧ IsMinLenShortestSupportedDPTNRoute inst q ∧
        (⟨.trv t c₁ hc₁ .arr, .trv t c₂ hc₂ .dep,
          DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne⟩ : Σ a b, DPTNHom inst a b) ∈ q.1.arrows ∧
        D' = odSplitMatrix D o d t := Iff.rfl

/-- Strictly decreasing base-3 potential function for line-supported OD splitting. -/
noncomputable def supportedODSplitPotential [Fintype S] (D : S → S → ℝ) : ℕ :=
  ∑ p ∈ activeODPairs D, 3 ^ minShortestSupportedDPTNLength inst p.1 p.2

lemma supportedODSplitPotential_def [Fintype S] (D : S → S → ℝ) :
    supportedODSplitPotential inst D =
      ∑ p ∈ activeODPairs D, 3 ^ minShortestSupportedDPTNLength inst p.1 p.2 := rfl

section SupportedODSplitStepAPI

variable {inst}

theorem IsSupportedODSplitStep.isDemandMatrix
    [DecidableEq S] {D D' : S → S → ℝ} (h : IsSupportedODSplitStep inst D D')
    (hD : IsDemandMatrix D) : IsDemandMatrix D' := by
  rcases h with ⟨o, d, t, _, _, _, _, _, q, hod, _, hmin, hmem, rfl⟩
  obtain ⟨hto, htd⟩ := hmin.transfer_ne_endpoints inst hmem
  exact isDemandMatrix_odSplitMatrix hD hod hto htd

theorem IsSupportedODSplitStep.netFlow_eq
    [Fintype S] [DecidableEq S] {D D' : S → S → ℝ} (h : IsSupportedODSplitStep inst D D')
    (s : S) : ∑ x, D' s x - ∑ x, D' x s = ∑ x, D s x - ∑ x, D x s := by
  rcases h with ⟨o, d, t, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact netFlow_odSplitMatrix D o d t s

theorem IsSupportedODSplitStep.totalDemand_eq
    [Fintype S] [DecidableEq S] {D D' : S → S → ℝ} (h : IsSupportedODSplitStep inst D D') :
    ∃ o d : S, 0 < D o d ∧ ∑ x, ∑ y, D' x y = ∑ x, ∑ y, D x y + D o d := by
  rcases h with ⟨o, d, t, _, _, _, _, _, _, _, hpos, _, _, rfl⟩
  exact ⟨o, d, hpos, sum_odSplitMatrix D o d t⟩

theorem IsSupportedODSplitStep.potential_lt
    [Fintype S] [DecidableEq S] {D D' : S → S → ℝ} (h : IsSupportedODSplitStep inst D D') :
    supportedODSplitPotential inst D' < supportedODSplitPotential inst D := by
  rcases h with ⟨o, d, t, c₁, c₂, hc₁, hc₂, hne, q, _, hpos, hmin, hmem, rfl⟩
  obtain ⟨hto, htd⟩ := hmin.transfer_ne_endpoints inst hmem
  obtain ⟨q₁, q₂, hq₁, hq₂, hlen₁, hlen₂, _, htime⟩ :=
    hmin.1.1.split_at_transfer inst hmem hto htd
  obtain ⟨hq₁_s, hq₂_s⟩ :=
    isShortestSupportedDPTNRoute_split inst hmin.1 hmem hto htd hq₁ hq₂ htime
  have hk := minShortestSupportedDPTNLength_eq_of_isMinLen inst hmin
  have hqpos : 1 ≤ minShortestSupportedDPTNLength inst o d := by
    rw [hk]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlen₁
  exact odSplitPotential_lt_of_lengths (minShortestSupportedDPTNLength inst) D hpos hto htd
    (hk ▸ lt_of_le_of_lt (minShortestSupportedDPTNLength_le_of_isShortest inst hq₁_s) hlen₁)
    (hk ▸ lt_of_le_of_lt (minShortestSupportedDPTNLength_le_of_isShortest inst hq₂_s) hlen₂) hqpos

end SupportedODSplitStepAPI

/-- **Finite termination of line-supported OD splitting (Section 5.3).** Iterated OD splitting
along shortest line-supported DPTN routes terminates in finitely many steps at a valid demand
matrix `D*` preserving station net flows, such that every active OD pair `(o, d)` (`0 < D* o d`)
has either no line-supported DPTN route or a direct (zero-transfer) minimum-length shortest
line-supported DPTN route. -/
theorem exists_supportedODSplitting_terminal [Fintype S] [DecidableEq S] {D : S → S → ℝ}
    (hD : IsDemandMatrix D) :
    ∃ D_term : S → S → ℝ,
      Relation.ReflTransGen (IsSupportedODSplitStep inst) D D_term ∧
      IsDemandMatrix D_term ∧
      (∀ s, ∑ x, D_term s x - ∑ x, D_term x s = ∑ x, D s x - ∑ x, D x s) ∧
      (∀ o d, 0 < D_term o d →
        ∀ q : DPTNStationRoute inst o d,
          IsMinLenShortestSupportedDPTNRoute inst q → IsDirectDPTNRoute inst q) ∧
      (∀ o d, 0 < D_term o d →
        (¬ ∃ q : DPTNStationRoute inst o d, IsSupportedDPTNRoute inst q) ∨
        ∃ q : DPTNStationRoute inst o d,
          IsMinLenShortestSupportedDPTNRoute inst q ∧ IsDirectDPTNRoute inst q) := by
  induction hn : supportedODSplitPotential inst D using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hstep : ∃ D', IsSupportedODSplitStep inst D D'
    · obtain ⟨D', hDD'⟩ := hstep
      obtain ⟨D_term, hrtg, hDt, hnet, hall, hor⟩ :=
        ih (supportedODSplitPotential inst D') (hn ▸ hDD'.potential_lt)
          (hDD'.isDemandMatrix hD) rfl
      exact ⟨D_term, Relation.ReflTransGen.head hDD' hrtg, hDt,
        fun s ↦ by rw [hnet s, hDD'.netFlow_eq s], hall, hor⟩
    · have hall : ∀ o d, 0 < D o d → ∀ q : DPTNStationRoute inst o d,
          IsMinLenShortestSupportedDPTNRoute inst q → IsDirectDPTNRoute inst q := by
        intro o d hpos q hmin
        rw [isDirectDPTNRoute_iff, dptnStationRouteTransfers_def]
        by_contra hne0
        obtain ⟨⟨_, _, e⟩, hmem, htr⟩ :=
          (dptnWalkTransfers_pos_iff inst q.1).mp (Nat.pos_of_ne_zero hne0)
        obtain ⟨t, c₁, c₂, hc₁, hc₂, hne, rfl, rfl, he⟩ := dptnHom_of_isTransfer inst htr
        have heq : e = DPTNHom.transfer t c₁ c₂ hc₁ hc₂ hne := eq_of_heq he; subst heq
        have hod : o ≠ d := by rintro rfl; linarith [hD.2 o]
        exact hstep ⟨odSplitMatrix D o d t, o, d, t, c₁, c₂, hc₁, hc₂, hne, q, hod, hpos, hmin,
          hmem, rfl⟩
      refine ⟨D, Relation.ReflTransGen.refl, hD, fun _ ↦ rfl, hall, fun o d hpos ↦ ?_⟩
      by_cases hex : ∃ q : DPTNStationRoute inst o d, IsSupportedDPTNRoute inst q
      · obtain ⟨q, hmin⟩ := exists_isMinLenShortestSupportedDPTNRoute_of_exists inst hex
        exact Or.inr ⟨q, hmin, hall o d hpos q hmin⟩
      · exact Or.inl hex

/-- Restricting DPTN passenger flows to line-supported routes (`IsSupportedDPTNRoute`) preserves
the exact optimal objective value `dptnOptVal inst`
(`Sections/4Models.tex`, `Sections/6Results.tex`). -/
theorem dptnOptVal_eq_supported [DecidableEq S] [Fintype S] [Fintype OD]
    [Fintype inst.ptn.edgeSet] :
    dptnOptVal inst = sInf { obj | ∃ x u y z,
      IsDPTNFeasible inst x u y z ∧
      (∀ k q, ¬ IsSupportedDPTNRoute inst q → x k q = 0) ∧
      obj = dptnObj inst x u } := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, _, _, _, _, isDPTNFeasible_zero inst, fun _ _ _ ↦ rfl, rfl⟩ ?_
    rintro _ ⟨x, u, y, z, hfeas, _, rfl⟩
    exact dptnOptVal_le_of_feasible inst hfeas
  · refine le_csInf ⟨_, _, _, _, _, isDPTNFeasible_zero inst, rfl⟩ ?_
    rintro _ ⟨x, u, y, z, hfeas, rfl⟩
    let x' : ∀ k : OD, DPTNRoute inst k → ℝ := fun k q ↦ if IsDPTNRoute inst q then x k q else 0
    have hx'eq : ∀ k (q : DPTNRoute inst k), q ∈ dptnRouteFinset inst k → x' k q = x k q :=
      fun k q hq ↦ ite_eq_left_iff.mpr fun h ↦ absurd ((mem_dptnRouteFinset_iff inst).mp hq) h
    have hfeas' : IsDPTNFeasible inst x' u y z := by
      refine ⟨fun k q ↦ ?_, hfeas.2.1, fun k ↦ ?_, fun a ha ↦ ?_, hfeas.2.2.2.2⟩
      · dsimp only [x']; split_ifs <;> [exact hfeas.1 k q; exact le_rfl]
      · rw [Finset.sum_congr rfl fun q hq ↦ hx'eq k q hq]; exact hfeas.2.2.1 k
      · have hcap := hfeas.2.2.2.1 a ha
        simp only [Finset.sum_filter] at hcap ⊢
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun q hq ↦ ?_)) hcap
        by_cases haq : a ∈ q.1.arrows <;> simp [haq, hx'eq k q hq]
    have hobj : dptnObj inst x' u = dptnObj inst x u := by
      rw [dptnObj_def, dptnObj_def]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q hq ↦ by rw [hx'eq k q hq]
    refine csInf_le ⟨0, ?_⟩ ⟨x', u, y, z, hfeas', fun k q hnotsup ↦ ?_, hobj.symm⟩
    · rintro _ ⟨x₀, u₀, _, _, h₀, _, rfl⟩; exact dptnObj_nonneg inst h₀.1 h₀.2.1
    · by_cases hr : IsDPTNRoute inst q
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd hr h).trans
          (eq_zero_of_isDPTNFeasible_of_not_isSupportedDPTNRoute inst hfeas
            ((mem_dptnRouteFinset_iff inst).mpr hr) hnotsup)
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hr

end SupportedODSplitting

end ODSplitting

section ODSplitWitness

private def odSplitWitnessPTN : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance instDecidableRelODSplitWitnessPTN : DecidableRel odSplitWitnessPTN.Adj :=
  fun _ _ ↦ by dsimp only [odSplitWitnessPTN]; infer_instance

private abbrev odSplitEdge01 : odSplitWitnessPTN.edgeSet := ⟨s(0, 1), by decide⟩
private abbrev odSplitEdge12 : odSplitWitnessPTN.edgeSet := ⟨s(1, 2), by decide⟩

private lemma mem0_01 : (0 : Fin 3) ∈ odSplitEdge01.1 := by decide
private lemma mem1_01 : (1 : Fin 3) ∈ odSplitEdge01.1 := by decide
private lemma not_mem2_01 : (2 : Fin 3) ∉ odSplitEdge01.1 := by decide
private lemma not_mem0_12 : (0 : Fin 3) ∉ odSplitEdge12.1 := by decide
private lemma mem1_12 : (1 : Fin 3) ∈ odSplitEdge12.1 := by decide
private lemma mem2_12 : (2 : Fin 3) ∈ odSplitEdge12.1 := by decide
private lemma hne_01_12 : odSplitEdge01 ≠ odSplitEdge12 := by decide
private lemma hne_12_01 : odSplitEdge12 ≠ odSplitEdge01 := by decide

private abbrev odSplitDart01 : odSplitWitnessPTN.Dart := ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩
private abbrev odSplitDart12 : odSplitWitnessPTN.Dart :=
  ⟨(1, 2), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

private def odSplitWitnessLine : Bool → DirectedLine odSplitWitnessPTN
  | false => ⟨0, 1, ⟨.cons (by decide) .nil, by simp⟩, by decide⟩
  | true => ⟨1, 2, ⟨.cons (by decide) .nil, by simp⟩, by decide⟩

private abbrev odSplitWitnessInst (tp : ℝ) (htp : 0 ≤ tp) :
    LinePlanningInstance (Fin 3) Bool Unit where
  ptn := odSplitWitnessPTN
  connTime _ := 1
  connTime_nonneg _ := by norm_num
  maxFreq _ := 1
  maxFreq_nonneg _ := by norm_num
  line := odSplitWitnessLine
  lineCap _ := 1
  lineCap_nonneg _ := by norm_num
  varCost _ := 1
  varCost_nonneg _ := by norm_num
  fixCost _ := 0
  fixCost_nonneg _ := le_rfl
  budget := 2
  budget_nonneg := by norm_num
  origin _ := 0
  dest _ := 2
  origin_ne_dest _ := by decide
  demand _ := 1
  demand_nonneg _ := by norm_num
  penalty _ := 10
  penalty_nonneg _ := by norm_num
  transferPenalty := tp
  transferPenalty_nonneg := htp

private def odSplitWitnessWalk (tp : ℝ) (htp : 0 ≤ tp) :
    TauCeti.ArrowWalk (DPTNHom (odSplitWitnessInst tp htp)) (.od 0) (.od 2) :=
  (((((TauCeti.ArrowWalk.nil (.od 0)).cons
    (DPTNHom.board (inst := odSplitWitnessInst tp htp) 0 odSplitEdge01 mem0_01)).cons
    (DPTNHom.run (inst := odSplitWitnessInst tp htp) odSplitDart01)).cons
    (DPTNHom.transfer (inst := odSplitWitnessInst tp htp) 1 odSplitEdge01 odSplitEdge12
      mem1_01 mem1_12 hne_01_12)).cons
    (DPTNHom.run (inst := odSplitWitnessInst tp htp) odSplitDart12)).cons
    (DPTNHom.alight (inst := odSplitWitnessInst tp htp) 2
      ⟨odSplitDart12.edge, odSplitDart12.edge_mem⟩ mem2_12)

private def odSplitWitnessRoute (tp : ℝ) (htp : 0 ≤ tp) :
    DPTNStationRoute (odSplitWitnessInst tp htp) 0 2 :=
  ⟨odSplitWitnessWalk tp htp, by
    rw [TauCeti.ArrowWalk.isPath_def]
    refine List.Nodup.of_map (fun v : DPTNVertex (odSplitWitnessInst tp htp) ↦
      match v with
      | .od s => (s : ℕ)
      | .trv s _ _ .dep => 10 + s
      | .trv s _ _ .arr => 20 + s) ?_
    dsimp only [odSplitWitnessWalk]
    erw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
    simp⟩

private lemma odSplitWitnessRoute_val (tp : ℝ) (htp : 0 ≤ tp) :
    (odSplitWitnessRoute tp htp).1 = odSplitWitnessWalk tp htp := rfl

private lemma odSplitWitnessWalk_vertices_mem (tp : ℝ) (htp : 0 ≤ tp) :
    (odSplitWitnessWalk tp htp).vertices.tail.dropLast =
      [DPTNVertex.trv (inst := odSplitWitnessInst tp htp) 0 odSplitEdge01 mem0_01 .dep,
       DPTNVertex.trv (inst := odSplitWitnessInst tp htp) 1
         ⟨odSplitDart01.edge, odSplitDart01.edge_mem⟩ (Sym2.mem_mk_right 0 1) .arr,
       DPTNVertex.trv (inst := odSplitWitnessInst tp htp) 1 odSplitEdge12 mem1_12 .dep,
       DPTNVertex.trv (inst := odSplitWitnessInst tp htp) 2
         ⟨odSplitDart12.edge, odSplitDart12.edge_mem⟩ (Sym2.mem_mk_right 1 2) .arr] := by
  dsimp only [odSplitWitnessWalk]
  erw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
  rfl

private lemma odSplitWitnessWalk_arrows (tp : ℝ) (htp : 0 ≤ tp) :
    (odSplitWitnessWalk tp htp).arrows =
      [⟨_, _, DPTNHom.board (inst := odSplitWitnessInst tp htp) 0 odSplitEdge01 mem0_01⟩,
       ⟨_, _, DPTNHom.run (inst := odSplitWitnessInst tp htp) odSplitDart01⟩,
       ⟨_, _, DPTNHom.transfer (inst := odSplitWitnessInst tp htp)
         1 odSplitEdge01 odSplitEdge12 mem1_01 mem1_12 hne_01_12⟩,
       ⟨_, _, DPTNHom.run (inst := odSplitWitnessInst tp htp) odSplitDart12⟩,
       ⟨_, _, DPTNHom.alight (inst := odSplitWitnessInst tp htp) 2
         ⟨odSplitDart12.edge, odSplitDart12.edge_mem⟩ mem2_12⟩] := by
  dsimp only [odSplitWitnessWalk]
  erw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
  rfl

private def odSplitPotT (tp : ℝ) (htp : 0 ≤ tp) :
    DPTNVertex (odSplitWitnessInst tp htp) → ℝ
  | .od 0 => 2 + tp
  | .od 1 => 1
  | .od 2 => 0
  | .trv 0 _ _ _ => 2 + tp
  | .trv 1 c _ .dep => if c = odSplitEdge12 then 1 else 3 + tp
  | .trv 1 c _ .arr => if c = odSplitEdge01 then 1 + tp else 3 + tp
  | .trv 2 _ _ .dep => 1
  | .trv 2 _ _ .arr => 0

private def odSplitPotL (tp : ℝ) (htp : 0 ≤ tp) :
    DPTNVertex (odSplitWitnessInst tp htp) → ℕ
  | .od 0 => 5
  | .od 1 => 3
  | .od 2 => 0
  | .trv 0 _ _ _ => 4
  | .trv 1 c _ .dep => if c = odSplitEdge12 then 2 else 4
  | .trv 1 c _ .arr => if c = odSplitEdge01 then 3 else 5
  | .trv 2 _ _ .dep => 2
  | .trv 2 _ _ .arr => 1

private lemma dptnArcTime_od_dep {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {s s' : S} {c : inst.ptn.edgeSet} {hc : s' ∈ c.1}
    (e : DPTNHom inst (.od s) (.trv s' c hc .dep)) :
    dptnArcTime inst e = 0 := by
  rcases e with ⟨rfl⟩
  exact dptnArcTime_board inst s c hc

private lemma dptnArcTime_arr_od {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {s s' : S} {c : inst.ptn.edgeSet} {hc : s ∈ c.1}
    (e : DPTNHom inst (.trv s c hc .arr) (.od s')) :
    dptnArcTime inst e = 0 := by
  rcases e with ⟨rfl⟩
  exact dptnArcTime_alight inst s c hc

private lemma dptnArcTime_dep_arr {S : Type u} {L : Type v} {OD : Type w}
    (inst : LinePlanningInstance S L OD) {s s' : S} {c c' : inst.ptn.edgeSet}
    {hc : s ∈ c.1} {hc' : s' ∈ c'.1}
    (e : DPTNHom inst (.trv s c hc .dep) (.trv s' c' hc' .arr)) :
    dptnArcTime inst e = inst.connTime c := by
  rcases e with ⟨⟨rfl, hadj, hedge⟩⟩
  have hc_eq : (⟨s(s, s'), hadj⟩ : inst.ptn.edgeSet) = c := Subtype.ext hedge
  subst hc_eq
  exact dptnArcTime_run inst ⟨(s, s'), hadj⟩

private lemma fin3_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 :=
  match s with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma not_allowSup_dwell012 (tp : ℝ) (htp : 0 ≤ tp)
    {c₁ c₂ : (odSplitWitnessInst tp htp).ptn.edgeSet}
    (hc₁ : (1 : Fin 3) ∈ c₁.1) (hc₂ : (1 : Fin 3) ∈ c₂.1)
    (hc_eq : c₁ = odSplitEdge01) (hc'_eq : c₂ = odSplitEdge12)
    (hne : c₁ ≠ c₂) :
    ¬ allowSup (odSplitWitnessInst tp htp)
      ⟨.trv 1 c₁ hc₁ .arr, .trv 1 c₂ hc₂ .dep,
        DPTNHom.dwell (inst := odSplitWitnessInst tp htp) 1 c₁ c₂ hc₁ hc₂ hne⟩ := by
  intro hall
  obtain ⟨ℓ, hℓ⟩ := hall (DPTNHom.isRD_dwell 1 c₁ c₂ hc₁ hc₂ hne)
  rw [mem_dptnLines_dwell_iff] at hℓ
  obtain ⟨d₁, d₂, hconsec, h1, h2⟩ := hℓ
  have hedge1 : (⟨d₁.edge, d₁.edge_mem⟩ : odSplitWitnessPTN.edgeSet) = odSplitEdge01 :=
    (Subtype.ext h1).trans hc_eq
  have hedge2 : (⟨d₂.edge, d₂.edge_mem⟩ : odSplitWitnessPTN.edgeSet) = odSplitEdge12 :=
    (Subtype.ext h2).trans hc'_eq
  have hd_mem1 := hconsec.1
  have hd_mem2 := hconsec.2.1
  rw [DirectedLine.darts_def, DirectedLine.walk_def] at hd_mem1 hd_mem2
  cases ℓ
  · dsimp only [odSplitWitnessLine, SimpleGraph.Walk.darts] at hd_mem2
    simp only [List.mem_singleton] at hd_mem2
    have hm : d₂.edge = s(0, 1) := congrArg SimpleGraph.Dart.edge hd_mem2
    exact hne_01_12 (Subtype.ext ((congrArg Subtype.val hedge2).symm.trans hm).symm)
  · dsimp only [odSplitWitnessLine, SimpleGraph.Walk.darts] at hd_mem1
    simp only [List.mem_singleton] at hd_mem1
    have hm : d₁.edge = s(1, 2) := congrArg SimpleGraph.Dart.edge hd_mem1
    exact hne_01_12 (Subtype.ext ((congrArg Subtype.val hedge1).symm.trans hm))

private lemma odSplitWitness_arc_pot (tp : ℝ) (htp : 0 ≤ tp)
    {u v : DPTNVertex (odSplitWitnessInst tp htp)}
    (e : DPTNHom (odSplitWitnessInst tp htp) u v)
    (hv : ∀ s : Fin 3, v = .od s → s = 2)
    (ha : tp = 0 ∨ allowSup (odSplitWitnessInst tp htp) ⟨u, v, e⟩) :
    odSplitPotT tp htp u ≤ dptnArcTime (odSplitWitnessInst tp htp) e + odSplitPotT tp htp v ∧
      odSplitPotL tp htp u ≤ 1 + odSplitPotL tp htp v := by
  have hedge : ∀ c : odSplitWitnessPTN.edgeSet, c = odSplitEdge01 ∨ c = odSplitEdge12 := by
    rintro ⟨e', he'⟩; induction e' using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [odSplitWitnessPTN] at he' <;>
        simp [odSplitEdge01, odSplitEdge12, Sym2.eq_swap]
  have hmem01 : ∀ s : Fin 3, s ∈ odSplitEdge01.1 → s = 0 ∨ s = 1 := by decide
  have hmem12 : ∀ s : Fin 3, s ∈ odSplitEdge12.1 → s = 1 ∨ s = 2 := by decide
  cases u with
  | od s => cases v with
    | od _ => exact PEmpty.elim e
    | trv s' c hc k => cases k with
      | arr => exact PEmpty.elim e
      | dep =>
        rw [dptnArcTime_od_dep]
        rcases e with ⟨rfl⟩
        rcases fin3_cases s with rfl | rfl | rfl <;> rcases hedge c with hc_eq | hc_eq
        all_goals first
          | (rcases hmem01 _ (hc_eq ▸ hc) with h | h <;> cases h; done)
          | (rcases hmem12 _ (hc_eq ▸ hc) with h | h <;> cases h; done)
          | (simp [odSplitPotT, odSplitPotL]; done)
          | (simp [odSplitPotT, odSplitPotL]; simp [hc_eq]; done)
          | (simp [odSplitPotT, odSplitPotL]; simp [hc_eq]; linarith)
  | trv s c hc k => cases k with
    | dep => cases v with
      | od _ => exact PEmpty.elim e
      | trv s' c' hc' k' => cases k' with
        | dep => exact PEmpty.elim e
        | arr =>
          rw [dptnArcTime_dep_arr]
          rcases e with ⟨⟨rfl, hadj, _⟩⟩
          change odSplitWitnessPTN.Adj s s' at hadj
          change odSplitPotT tp htp (.trv s c hc .dep) ≤
              1 + odSplitPotT tp htp (.trv s' c hc' .arr) ∧
            odSplitPotL tp htp (.trv s c hc .dep) ≤ 1 + odSplitPotL tp htp (.trv s' c hc' .arr)
          rcases fin3_cases s with rfl | rfl | rfl <;> rcases fin3_cases s' with rfl | rfl | rfl
          all_goals simp [odSplitWitnessPTN] at hadj
          all_goals rcases hedge c with hc_eq | hc_eq
          all_goals first
            | (rcases hmem01 _ (hc_eq ▸ hc) with h | h <;> cases h; done)
            | (rcases hmem12 _ (hc_eq ▸ hc) with h | h <;> cases h; done)
            | (rcases hmem01 _ (hc_eq ▸ hc') with h | h <;> cases h; done)
            | (rcases hmem12 _ (hc_eq ▸ hc') with h | h <;> cases h; done)
            | (simp [odSplitPotT, odSplitPotL]; simp [hc_eq]; done)
            | (simp [odSplitPotT, odSplitPotL]; simp [hc_eq]; linarith)
    | arr => cases v with
      | od s' =>
        rw [dptnArcTime_arr_od]
        rcases e with ⟨rfl⟩; obtain rfl := hv s rfl
        rcases hedge c with hc_eq | hc_eq
        · exact absurd (hc_eq ▸ hc) not_mem2_01
        · simp [odSplitPotT, odSplitPotL]
      | trv s' c' hc' k' => cases k' with
        | arr => exact PEmpty.elim e
        | dep =>
          rcases e with ⟨⟨rfl, hne⟩, mk⟩
          rcases fin3_cases s with rfl | rfl | rfl <;>
            rcases hedge c with hc_eq | hc_eq <;> rcases hedge c' with hc'_eq | hc'_eq
          all_goals first
            | exact absurd (hc_eq.trans hc'_eq.symm) hne
            | (rcases hmem01 _ (hc_eq ▸ hc) with h | h <;> cases h; done)
            | (rcases hmem12 _ (hc_eq ▸ hc) with h | h <;> cases h; done)
            | (rcases hmem01 _ (hc'_eq ▸ hc') with h | h <;> cases h; done)
            | (rcases hmem12 _ (hc'_eq ▸ hc') with h | h <;> cases h; done)
            | (cases mk with
              | transfer =>
                erw [dptnArcTime_transfer (odSplitWitnessInst tp htp) 1 c c' hc hc' hne]
                simp [odSplitWitnessInst, odSplitPotT, odSplitPotL]
                simp [hc_eq, hc'_eq]
                linarith
              | dwell =>
                erw [dptnArcTime_dwell (odSplitWitnessInst tp htp) 1 c c' hc hc' hne]
                first
                | (simp [odSplitPotT, odSplitPotL]; simp [hc_eq, hc'_eq]; done)
                | (rcases ha with rfl | hall <;>
                    first
                    | (simp [odSplitPotT, odSplitPotL]; simp [hc_eq, hc'_eq]; done)
                    | exact absurd hall
                        (not_allowSup_dwell012 tp htp hc hc' hc_eq hc'_eq hne)))

private lemma odSplitWitness_walk_pot (tp : ℝ) (htp : 0 ≤ tp)
    {u v : DPTNVertex (odSplitWitnessInst tp htp)}
    (w : TauCeti.ArrowWalk (DPTNHom (odSplitWitnessInst tp htp)) u v)
    (hod : ∀ z ∈ w.vertices.tail, ∀ s : Fin 3, z = .od s → s = 2)
    (hallow : ∀ a ∈ w.arrows, tp = 0 ∨ allowSup (odSplitWitnessInst tp htp) a) :
    odSplitPotT tp htp u ≤
        TauCeti.walkCost (dptnArcTime (odSplitWitnessInst tp htp)) w + odSplitPotT tp htp v ∧
      odSplitPotL tp htp u ≤ w.length + odSplitPotL tp htp v := by
  let : Quiver (DPTNVertex (odSplitWitnessInst tp htp)) := ⟨DPTNHom (odSplitWitnessInst tp htp)⟩
  induction w with
  | nil => simp [TauCeti.walkCost_nil]
  | @cons x y p e ih =>
    have hod_p : ∀ z ∈ p.vertices.tail, ∀ s : Fin 3, z = .od s → s = 2 := by
      intro z hz s hzs
      apply hod z _ s hzs
      change z ∈ (TauCeti.ArrowWalk.cons p e).vertices.tail
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil (Quiver.Path.vertices_ne_nil p)]
      exact List.mem_append_left _ hz
    have hy_tail : y ∈ (TauCeti.ArrowWalk.cons p e).vertices.tail := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil (Quiver.Path.vertices_ne_nil p)]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hallow_p :
        ∀ a ∈ TauCeti.ArrowWalk.arrows p, tp = 0 ∨ allowSup (odSplitWitnessInst tp htp) a := by
      intro a ha
      apply hallow a
      change a ∈ (TauCeti.ArrowWalk.cons p e).arrows
      rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_left _ ha
    have hallow_e : tp = 0 ∨ allowSup (odSplitWitnessInst tp htp) ⟨x, y, e⟩ := by
      apply hallow ⟨x, y, e⟩
      change (⟨x, y, e⟩ : Σ a b, DPTNHom (odSplitWitnessInst tp htp) a b) ∈
        (TauCeti.ArrowWalk.cons p e).arrows
      rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    obtain ⟨ht1, hl1⟩ := ih hod_p hallow_p
    obtain ⟨ht2, hl2⟩ := odSplitWitness_arc_pot tp htp e (hod y hy_tail) hallow_e
    change _ ≤ TauCeti.walkCost (dptnArcTime (odSplitWitnessInst tp htp))
      (TauCeti.ArrowWalk.cons p e) + _ ∧ _
    rw [TauCeti.walkCost_cons]
    have hlen : TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons p e) =
        TauCeti.ArrowWalk.length p + 1 := rfl
    rw [hlen]
    constructor <;> linarith

private lemma odSplitWitness_hod_tail (tp : ℝ) (htp : 0 ≤ tp)
    {q' : DPTNStationRoute (odSplitWitnessInst tp htp) 0 2}
    (hq' : IsDPTNRoute (odSplitWitnessInst tp htp) q') :
    ∀ z ∈ q'.1.vertices.tail, ∀ s : Fin 3, z = .od s → s = 2 := by
  intro z hz s hzs; subst hzs
  obtain ⟨_, p, e, hp⟩ := arrowWalk_eq_cons_of_ne q'.1 (by simp)
  rcases dptnHom_to_od (odSplitWitnessInst tp htp) e with ⟨c, hc, rfl⟩
  rw [hp, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    List.tail_append_of_ne_nil (@Quiver.Path.vertices_ne_nil _ ⟨_⟩ _ _ p),
    List.mem_append, List.mem_singleton] at hz
  refine hz.elim (fun h ↦ False.elim ((isDPTNRoute_def (odSplitWitnessInst tp htp) q' ▸ hq')
    (.od s) ?_ s rfl)) (fun h ↦ by cases h; rfl)
  rwa [hp, tail_dropLast_cons_eq]

private lemma odSplitWitness_isSupported (tp : ℝ) (htp : 0 ≤ tp) :
    IsSupportedDPTNRoute (odSplitWitnessInst tp htp) (odSplitWitnessRoute tp htp) := by
  have hq_route : IsDPTNRoute (odSplitWitnessInst tp htp) (odSplitWitnessRoute tp htp) := by
    rw [isDPTNRoute_def, odSplitWitnessRoute_val, odSplitWitnessWalk_vertices_mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) s hs <;> cases hs
  refine ⟨hq_route, fun a ha hrd ↦ ?_⟩
  rw [odSplitWitnessRoute_val, odSplitWitnessWalk_arrows] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact absurd hrd (DPTNHom.not_isRD_board _ _ _)
  · refine ⟨false, ?_⟩
    rw [mem_dptnLines_run_iff, DirectedLine.darts_def, DirectedLine.walk_def]
    dsimp only [odSplitWitnessLine, SimpleGraph.Walk.darts]
    simp [odSplitDart01]
  · exact absurd hrd (DPTNHom.not_isRD_transfer (inst := odSplitWitnessInst tp htp)
      1 odSplitEdge01 odSplitEdge12 mem1_01 mem1_12 hne_01_12)
  · refine ⟨true, ?_⟩
    rw [mem_dptnLines_run_iff, DirectedLine.darts_def, DirectedLine.walk_def]
    dsimp only [odSplitWitnessLine, SimpleGraph.Walk.darts]
    simp [odSplitDart12]
  · exact absurd hrd (DPTNHom.not_isRD_alight _ _ _)

private lemma odSplitWitness_routeTime (tp : ℝ) (htp : 0 ≤ tp) :
    dptnRouteTime (odSplitWitnessInst tp htp) (odSplitWitnessRoute tp htp) = 2 + tp := by
  rw [dptnRouteTime_def, odSplitWitnessRoute_val]
  dsimp only [odSplitWitnessWalk]
  erw [TauCeti.walkCost_cons, dptnArcTime_arr_od,
    TauCeti.walkCost_cons, dptnArcTime_dep_arr,
    TauCeti.walkCost_cons, dptnArcTime_transfer,
    TauCeti.walkCost_cons, dptnArcTime_dep_arr,
    TauCeti.walkCost_cons, dptnArcTime_od_dep,
    TauCeti.walkCost_nil]
  dsimp only [odSplitWitnessInst]
  ring

private lemma odSplitWitness_isMinLenSupported (tp : ℝ) (htp : 0 ≤ tp) :
    IsMinLenShortestSupportedDPTNRoute (odSplitWitnessInst tp htp)
      (odSplitWitnessRoute tp htp) := by
  have hsup := odSplitWitness_isSupported tp htp
  have htime := odSplitWitness_routeTime tp htp
  refine ⟨⟨hsup, fun q' hq' ↦ ?_⟩, fun q' hq' ↦ ?_⟩
  · have hpot := (odSplitWitness_walk_pot tp htp q'.1 (odSplitWitness_hod_tail tp htp hq'.1)
      (fun a ha ↦ Or.inr (hq'.2 a ha))).1
    rw [htime, dptnRouteTime_def]
    simpa [odSplitPotT] using hpot
  · have hpot := (odSplitWitness_walk_pot tp htp q'.1 (odSplitWitness_hod_tail tp htp hq'.1.1)
      (fun a ha ↦ Or.inr (hq'.1.2 a ha))).2
    have hlen : (odSplitWitnessWalk tp htp).length = 5 := rfl
    rw [odSplitWitnessRoute_val, hlen]
    simpa [odSplitPotL] using hpot

private lemma odSplitWitness_transfer_mem (tp : ℝ) (htp : 0 ≤ tp) :
    (⟨DPTNVertex.trv (inst := odSplitWitnessInst tp htp) 1 odSplitEdge01 mem1_01 .arr,
      DPTNVertex.trv (inst := odSplitWitnessInst tp htp) 1 odSplitEdge12 mem1_12 .dep,
      DPTNHom.transfer (inst := odSplitWitnessInst tp htp)
        1 odSplitEdge01 odSplitEdge12 mem1_01 mem1_12 hne_01_12⟩ :
        Σ a b, DPTNHom (odSplitWitnessInst tp htp) a b) ∈
      (odSplitWitnessRoute tp htp).1.arrows := by
  rw [odSplitWitnessRoute_val, odSplitWitnessWalk_arrows]
  simp

/-- Non-degenerate witness of an active OD-splitting step (both `IsODSplitStep` and
`IsSupportedODSplitStep`) on a 3-station path PTN `0 - 1 - 2` with two single-edge lines `0 → 1`
and `1 → 2` (with zero transfer penalty so unrestricted DPTN cannot bypass via `dwell`) and
positive demand `D 0 2 = 1` split into `D' 0 1 = 1` and `D' 1 2 = 1`. -/
theorem exists_nontrivial_odSplitStep :
    ∃ (inst : LinePlanningInstance (Fin 3) Bool Unit) (D : Fin 3 → Fin 3 → ℝ),
      IsDemandMatrix D ∧ ∃ D' : Fin 3 → Fin 3 → ℝ,
        IsODSplitStep inst D D' ∧ IsSupportedODSplitStep inst D D' ∧
        D' 0 1 = 1 ∧ D' 1 2 = 1 ∧ D' 0 2 = 0 := by
  classical
  let D : Fin 3 → Fin 3 → ℝ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0
  have hD : IsDemandMatrix D := ⟨fun x y ↦ by dsimp only [D]; split_ifs <;> norm_num,
    fun s ↦ by dsimp only [D]; fin_cases s <;> simp⟩
  have hsup := odSplitWitness_isSupported 0 le_rfl
  have htime := odSplitWitness_routeTime 0 le_rfl
  have hmin_sup := odSplitWitness_isMinLenSupported 0 le_rfl
  have hmin : IsMinLenShortestDPTNRoute (odSplitWitnessInst 0 le_rfl)
      (odSplitWitnessRoute 0 le_rfl) := by
    refine ⟨⟨hsup.1, fun q' hq' ↦ ?_⟩, fun q' hq' ↦ ?_⟩
    · have hpot := (odSplitWitness_walk_pot 0 le_rfl q'.1 (odSplitWitness_hod_tail 0 le_rfl hq')
        (fun _ _ ↦ Or.inl rfl)).1
      rw [htime, dptnRouteTime_def]
      simpa [odSplitPotT] using hpot
    · have hpot := (odSplitWitness_walk_pot 0 le_rfl q'.1 (odSplitWitness_hod_tail 0 le_rfl hq'.1)
        (fun _ _ ↦ Or.inl rfl)).2
      have hlen : (odSplitWitnessWalk 0 le_rfl).length = 5 := rfl
      rw [odSplitWitnessRoute_val, hlen]
      simpa [odSplitPotL] using hpot
  have hmem := odSplitWitness_transfer_mem 0 le_rfl
  refine ⟨odSplitWitnessInst 0 le_rfl, D, hD, odSplitMatrix D 0 2 1,
    ⟨0, 2, 1, odSplitEdge01, odSplitEdge12, mem1_01, mem1_12, hne_01_12,
      odSplitWitnessRoute 0 le_rfl, by decide, by simp [D], hmin, hmem, rfl⟩,
    ⟨0, 2, 1, odSplitEdge01, odSplitEdge12, mem1_01, mem1_12, hne_01_12,
      odSplitWitnessRoute 0 le_rfl, by decide, by simp [D], hmin_sup, hmem, rfl⟩,
    ?_, ?_, ?_⟩ <;> simp [odSplitMatrix_def, D]

/-- Non-degenerate witness of an active line-supported OD-splitting step (`IsSupportedODSplitStep`)
with strictly positive transfer penalty (`0 < inst.transferPenalty`) on the 3-station two-line path
PTN `0 - 1 - 2`. -/
theorem exists_nontrivial_supportedODSplitStep :
    ∃ (inst : LinePlanningInstance (Fin 3) Bool Unit) (D : Fin 3 → Fin 3 → ℝ),
      0 < inst.transferPenalty ∧ IsDemandMatrix D ∧ ∃ D' : Fin 3 → Fin 3 → ℝ,
        IsSupportedODSplitStep inst D D' ∧ D' 0 1 = 1 ∧ D' 1 2 = 1 ∧ D' 0 2 = 0 := by
  classical
  let D : Fin 3 → Fin 3 → ℝ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0
  have hD : IsDemandMatrix D := ⟨fun x y ↦ by dsimp only [D]; split_ifs <;> norm_num,
    fun s ↦ by dsimp only [D]; fin_cases s <;> simp⟩
  refine ⟨odSplitWitnessInst 1 zero_le_one, D, zero_lt_one, hD, odSplitMatrix D 0 2 1,
    ⟨0, 2, 1, odSplitEdge01, odSplitEdge12, mem1_01, mem1_12, hne_01_12,
      odSplitWitnessRoute 1 zero_le_one, by decide, by simp [D],
      odSplitWitness_isMinLenSupported 1 zero_le_one, odSplitWitness_transfer_mem 1 zero_le_one,
      rfl⟩,
    ?_, ?_, ?_⟩ <;> simp [odSplitMatrix_def, D]

end ODSplitWitness

end Papers.arxiv_2606_24386
