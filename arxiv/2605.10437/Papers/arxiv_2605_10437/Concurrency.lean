module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for
   Verifying Physical Collisions of CNC Programs", arXiv:2605.10437v1,
   https://arxiv.org/abs/2605.10437. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10437.SpatialHeap

import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.Tauto

/-!
# Concurrent Separation Logic, Critical Regions, and Scenario C

This module formalizes Section 8 (Concurrency and Shared Workspaces) of Yeonseok Lee,
*"Separation Logic for Verifying Physical Collisions of CNC Programs"*
(`arXiv:2605.10437v1`, `main.tex`).

## Main definitions

- `ConcCmd`: concurrent zero-store command language with `skip`, `mutate`, generalized `g00` /
  `g01` motion steps, `seq`, parallel composition `par` (`C₁ ∥ C₂`), and Conditional Critical
  Regions `withRes r C` (`with Res do C`, Section 8.2, `main.tex:937-945`) plus runtime
  `inWith r C`.
- `CStep`, `CFaults`, `CMultiStep`: genuine small-step interleaving operational semantics with
  mutual-exclusion resource locks `L : Finset Res`.
- `Safe`, `ValidCSLTriple`: step-indexed Concurrent Separation Logic safety (Vafeiadis 2011 /
  Brookes 2016) with respect to a resource invariant environment `Γ : Res → Assertion σ`.
- `resPool`: iterated separating conjunction of invariants for all currently unlocked resources.

## Main results

- `csl_consequence`, `csl_frame`, `csl_seq`: Consequence, Frame, and Sequence rules for CSL.
- `csl_par`: **Parallel Composition Rule** (Section 8.3.1, Eq. (15), `main.tex:955`):
  `{P₁} C₁ {Q₁}` and `{P₂} C₂ {Q₂}` imply `{P₁ ∗ P₂} C₁ ∥ C₂ {Q₁ ∗ Q₂}`.
- `csl_withRes`: **Critical Region (CCR) Rule** (Section 8.3.2, Eq. (16), `main.tex:964`):
  `{P ∗ RI} C {Q ∗ RI}` implies `{P} with Res do C {Q}`.
- `csl_g00_rule`, `csl_g01_rule`: atomic `G00` and `G01` CSL rules for arbitrary tool labels.
- `csl_mutual_exclusion`: while resource `r` is held (`r ∈ L`), no concurrent `withRes r C`
  thread can enter its critical section.
- `csl_adequacy`: soundness/adequacy — every interleaved multi-step execution of a verified CSL
  program from `h ⊎ h_pool` is fault-free and preserves all shared resource invariants on exit.
- `scenarioC_phase1_parallel`, `scenarioC_phase2_handoff`, `scenarioC_nonvacuous_and_adequate`:
  complete formalization of Scenario C (Section 8.4, `main.tex:974-1036`), including concrete
  disjoint domains, Phase 1 parallel execution, Phase 2 `Res_handoff` critical-region
  enter/retract verification (`main.tex:1033`), and fault-freedom.
-/

public section

namespace Papers.arxiv_2605_10437

section CSLCore

variable {σ Res : Type*} [DecidableEq Res]

/-- Concurrent zero-store CNC command language with parallel composition `C₁ ∥ C₂` and
Conditional Critical Regions `with Res do C` (Section 8.2–8.3, `main.tex:937-972`). -/
inductive ConcCmd (σ Res : Type*) : Type _
  | skip
  | mutate (c : Voxel) (θ : σ)
  | g00 (toolRole emptyRole : σ) (vStart vFinal vPath : Finset Voxel)
  | g01 (toolRole stockRole emptyRole : σ) (vStart vFinal vPath : Finset Voxel)
  | seq (c₁ c₂ : ConcCmd σ Res)
  | par (c₁ c₂ : ConcCmd σ Res)
  | withRes (r : Res) (body : ConcCmd σ Res)
  | inWith (r : Res) (body : ConcCmd σ Res)

/-- Generalized piecewise motion update on `SpatialHeap σ`. -/
def concMotionUpdate (toolRole emptyRole : σ) (h : SpatialHeap σ)
    (vFinal vPath : Finset Voxel) : SpatialHeap σ :=
  overrideRegion (overrideRegion h (vPath \ vFinal) emptyRole) vFinal toolRole

/-- Safety predicate for concurrent `G00` rapid traversal: every voxel in `vPath` is owned and
holds either this tool (`toolRole`) or `emptyRole`. -/
def ConcG00Safe (toolRole emptyRole : σ) (h : SpatialHeap σ)
    (vFinal vPath : Finset Voxel) : Prop :=
  vPath ⊆ h.keys ∧ vFinal ⊆ vPath ∧
    ∀ c ∈ vPath, h.lookup c = some toolRole ∨ h.lookup c = some emptyRole

/-- Safety predicate for concurrent `G01` linear cutting: every voxel in `vPath` is owned and
holds `toolRole`, `stockRole`, or `emptyRole` (forbidding environment and other tools). -/
def ConcG01Safe (toolRole stockRole emptyRole : σ) (h : SpatialHeap σ)
    (vFinal vPath : Finset Voxel) : Prop :=
  vPath ⊆ h.keys ∧ vFinal ⊆ vPath ∧
    ∀ c ∈ vPath, h.lookup c = some toolRole ∨ h.lookup c = some stockRole ∨
      h.lookup c = some emptyRole

/-- Small-step interleaving operational semantics `CStep C h L C' h' L'` with explicit lock set
`L : Finset Res` (Section 8.3, `main.tex:947-972`). -/
inductive CStep :
    ConcCmd σ Res → SpatialHeap σ → Finset Res →
    ConcCmd σ Res → SpatialHeap σ → Finset Res → Prop
  | mutate {h : SpatialHeap σ} {L : Finset Res} {c : Voxel} {θ : σ} (hc : c ∈ h.keys) :
      CStep (.mutate c θ) h L .skip (h.insert c θ) L
  | g00 {h : SpatialHeap σ} {L : Finset Res} {toolRole emptyRole : σ}
      {vStart vFinal vPath : Finset Voxel} (hsafe : ConcG00Safe toolRole emptyRole h vFinal vPath) :
      CStep (.g00 toolRole emptyRole vStart vFinal vPath) h L
        .skip (concMotionUpdate toolRole emptyRole h vFinal vPath) L
  | g01 {h : SpatialHeap σ} {L : Finset Res} {toolRole stockRole emptyRole : σ}
      {vStart vFinal vPath : Finset Voxel}
      (hsafe : ConcG01Safe toolRole stockRole emptyRole h vFinal vPath) :
      CStep (.g01 toolRole stockRole emptyRole vStart vFinal vPath) h L
        .skip (concMotionUpdate toolRole emptyRole h vFinal vPath) L
  | seq_step {c₁ c₁' c₂ : ConcCmd σ Res} {h h' : SpatialHeap σ} {L L' : Finset Res}
      (hstep : CStep c₁ h L c₁' h' L') :
      CStep (.seq c₁ c₂) h L (.seq c₁' c₂) h' L'
  | seq_skip (c₂ : ConcCmd σ Res) (h : SpatialHeap σ) (L : Finset Res) :
      CStep (.seq .skip c₂) h L c₂ h L
  | par_left {c₁ c₁' c₂ : ConcCmd σ Res} {h h' : SpatialHeap σ} {L L' : Finset Res}
      (hstep : CStep c₁ h L c₁' h' L') :
      CStep (.par c₁ c₂) h L (.par c₁' c₂) h' L'
  | par_right {c₁ c₂ c₂' : ConcCmd σ Res} {h h' : SpatialHeap σ} {L L' : Finset Res}
      (hstep : CStep c₂ h L c₂' h' L') :
      CStep (.par c₁ c₂) h L (.par c₁ c₂') h' L'
  | par_skip (h : SpatialHeap σ) (L : Finset Res) :
      CStep (.par .skip .skip) h L .skip h L
  | with_enter {r : Res} {body : ConcCmd σ Res} {h : SpatialHeap σ} {L : Finset Res}
      (hfree : r ∉ L) :
      CStep (.withRes r body) h L (.inWith r body) h (insert r L)
  | inWith_step {r : Res} {body body' : ConcCmd σ Res} {h h' : SpatialHeap σ} {L L' : Finset Res}
      (hstep : CStep body h L body' h' L') :
      CStep (.inWith r body) h L (.inWith r body') h' L'
  | inWith_exit {r : Res} {h : SpatialHeap σ} {L : Finset Res} (hheld : r ∈ L) :
      CStep (.inWith r .skip) h L .skip h (L.erase r)

/-- Immediate spatial fault predicate for a concurrent command on heap `h`. -/
inductive CFaults : ConcCmd σ Res → SpatialHeap σ → Prop
  | mutate {h : SpatialHeap σ} {c : Voxel} {θ : σ} (hc : c ∉ h.keys) :
      CFaults (.mutate c θ) h
  | g00 {h : SpatialHeap σ} {toolRole emptyRole : σ} {vStart vFinal vPath : Finset Voxel}
      (hunsafe : ¬ ConcG00Safe toolRole emptyRole h vFinal vPath) :
      CFaults (.g00 toolRole emptyRole vStart vFinal vPath) h
  | g01 {h : SpatialHeap σ} {toolRole stockRole emptyRole : σ} {vStart vFinal vPath : Finset Voxel}
      (hunsafe : ¬ ConcG01Safe toolRole stockRole emptyRole h vFinal vPath) :
      CFaults (.g01 toolRole stockRole emptyRole vStart vFinal vPath) h
  | seq {c₁ c₂ : ConcCmd σ Res} {h : SpatialHeap σ} (hf : CFaults c₁ h) :
      CFaults (.seq c₁ c₂) h
  | par_left {c₁ c₂ : ConcCmd σ Res} {h : SpatialHeap σ} (hf : CFaults c₁ h) :
      CFaults (.par c₁ c₂) h
  | par_right {c₁ c₂ : ConcCmd σ Res} {h : SpatialHeap σ} (hf : CFaults c₂ h) :
      CFaults (.par c₁ c₂) h
  | inWith {r : Res} {body : ConcCmd σ Res} {h : SpatialHeap σ} (hf : CFaults body h) :
      CFaults (.inWith r body) h

/-- Reflexive-transitive closure of small-step concurrent execution `CStep`. -/
inductive CMultiStep :
    ConcCmd σ Res → SpatialHeap σ → Finset Res →
    ConcCmd σ Res → SpatialHeap σ → Finset Res → Prop
  | refl (C : ConcCmd σ Res) (h : SpatialHeap σ) (L : Finset Res) :
      CMultiStep C h L C h L
  | step {C₁ C₂ C₃ : ConcCmd σ Res} {h₁ h₂ h₃ : SpatialHeap σ} {L₁ L₂ L₃ : Finset Res}
      (h1 : CStep C₁ h₁ L₁ C₂ h₂ L₂) (h2 : CMultiStep C₂ h₂ L₂ C₃ h₃ L₃) :
      CMultiStep C₁ h₁ L₁ C₃ h₃ L₃

/-- Mutual exclusion for Conditional Critical Regions (`main.tex:969, 1025`): when resource `r`
is already held in lock set `L`, no thread can enter `with r do body`. -/
theorem csl_mutual_exclusion {r : Res} {body : ConcCmd σ Res} {h : SpatialHeap σ}
    {L : Finset Res} (hheld : r ∈ L) :
    ¬ ∃ C' h' L', CStep (.withRes r body) h L C' h' L' := by
  rintro ⟨C', h', L', hstep⟩
  cases hstep with
  | with_enter hfree => exact hfree hheld

/-- Set of shared resources referenced by a concurrent command (`resource Res in V_shared`). -/
def usedResources : ConcCmd σ Res → Finset Res
  | .skip => ∅
  | .mutate _ _ => ∅
  | .g00 _ _ _ _ _ => ∅
  | .g01 _ _ _ _ _ _ => ∅
  | .seq c₁ c₂ => usedResources c₁ ∪ usedResources c₂
  | .par c₁ c₂ => usedResources c₁ ∪ usedResources c₂
  | .withRes r body => insert r (usedResources body)
  | .inWith r body => insert r (usedResources body)

private lemma cstep_usedResources_subset {C C' : ConcCmd σ Res} {h h' : SpatialHeap σ}
    {L L' : Finset Res} (hstep : CStep C h L C' h' L') :
    usedResources C' ⊆ usedResources C := by
  induction hstep with
  | mutate => exact Finset.empty_subset _
  | g00 => exact Finset.empty_subset _
  | g01 => exact Finset.empty_subset _
  | seq_step _ ih => exact Finset.union_subset_union_left ih
  | seq_skip => exact Finset.subset_union_right
  | par_left _ ih => exact Finset.union_subset_union_left ih
  | par_right _ ih => exact Finset.union_subset_union_right ih
  | par_skip => exact Finset.empty_subset _
  | with_enter => exact Finset.Subset.rfl
  | inWith_step _ ih => exact Finset.insert_subset_insert _ ih
  | inWith_exit => exact Finset.empty_subset _

private lemma cstep_acquire_mem_usedResources {C C' : ConcCmd σ Res} {h h' : SpatialHeap σ}
    {L L' : Finset Res} {r : Res}
    (hstep : CStep C h L C' h' L') (hr : r ∉ L) (hL' : L' = insert r L) :
    r ∈ usedResources C := by
  induction hstep with
  | mutate | g00 | g01 | seq_skip | par_skip =>
      exact absurd (hL' ▸ Finset.mem_insert_self r _) hr
  | seq_step _ ih => exact Finset.mem_union_left _ (ih hr hL')
  | par_left _ ih => exact Finset.mem_union_left _ (ih hr hL')
  | par_right _ ih => exact Finset.mem_union_right _ (ih hr hL')
  | with_enter hfree =>
      rename_i r₀ _ _ L₀
      have heq : r = r₀ := by
        have hin : r ∈ insert r₀ L₀ := by rw [hL']; exact Finset.mem_insert_self r L₀
        exact (Finset.mem_insert.mp hin).resolve_right hr
      subst heq
      exact Finset.mem_insert_self _ _
  | inWith_step _ ih => exact Finset.mem_insert_of_mem (ih hr hL')
  | inWith_exit hheld =>
      rename_i r₀ _ L₀
      exfalso
      have hcard : (insert r L₀).card = (L₀.erase r₀).card := congrArg Finset.card hL'.symm
      rw [Finset.card_insert_of_notMem hr, Finset.card_erase_of_mem hheld] at hcard
      have hpos : 0 < L₀.card := Finset.card_pos.mpr ⟨r₀, hheld⟩
      omega

/-- Step-indexed Concurrent Separation Logic safety predicate `Safe n Γ C h Q`
(Vafeiadis 2011 / Brookes 2016) with respect to resource invariant map `Γ : Res → Assertion σ`. -/
def Safe : ℕ → (Res → Assertion σ) → ConcCmd σ Res → SpatialHeap σ → Assertion σ → Prop
  | 0, _, _, _, _ => True
  | n + 1, Γ, C, h, Q =>
      (C = .skip → Q h) ∧
      (∀ hF, heapDisjoint h hF → ¬ CFaults C (heapUnion h hF)) ∧
      (∀ hF L C' h' L', heapDisjoint h hF →
        CStep C (heapUnion h hF) L C' h' L' →
        (L' = L ∧ ∃ h1', heapDisjoint h1' hF ∧ h' = heapUnion h1' hF ∧ Safe n Γ C' h1' Q) ∨
        (∃ r, r ∉ L ∧ L' = insert r L ∧ h' = heapUnion h hF ∧
          ∀ hR, heapDisjoint h hR → Γ r hR → Safe n Γ C' (heapUnion h hR) Q) ∨
        (∃ r, r ∈ L ∧ L' = L.erase r ∧ h' = heapUnion h hF ∧
          ∃ h1 hR, heapDisjoint h1 hR ∧ h = heapUnion h1 hR ∧ Γ r hR ∧ Safe n Γ C' h1 Q))

/-- Concurrent Separation Logic triple validity `Γ ⊨ {P} C {Q}`: for every step bound `n` and
initial local heap `h ⊨ P`, command `C` is `n`-step safe under resource invariants `Γ`. -/
def ValidCSLTriple (Γ : Res → Assertion σ) (P : Assertion σ) (C : ConcCmd σ Res)
    (Q : Assertion σ) : Prop :=
  ∀ n h, P h → Safe n Γ C h Q

theorem validCSLTriple_iff (Γ : Res → Assertion σ) (P : Assertion σ) (C : ConcCmd σ Res)
    (Q : Assertion σ) :
    ValidCSLTriple Γ P C Q ↔ ∀ n h, P h → Safe n Γ C h Q :=
  Iff.rfl

/-- Downward monotonicity of `Safe` in the step index `n`. -/
theorem safe_mono {m n : ℕ} {Γ : Res → Assertion σ} {C : ConcCmd σ Res}
    {h : SpatialHeap σ} {Q : Assertion σ}
    (hmn : n ≤ m) (hs : Safe m Γ C h Q) : Safe n Γ C h Q := by
  induction n generalizing m C h with
  | zero => trivial
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          rcases hs with ⟨hskip, hnf, hstep⟩
          refine ⟨hskip, hnf, fun hF L C' h' L' hd hst ↦ ?_⟩
          rcases hstep hF L C' h' L' hd hst with
            ⟨hL, h1', hd', hh', hs'⟩ |
            ⟨r, hr, hL, hh', hacq⟩ |
            ⟨r, hr, hL, hh', h1, hR, hd1, heq1, hΓ, hs'⟩
          · exact Or.inl ⟨hL, h1', hd', hh', ih (by omega) hs'⟩
          · exact Or.inr (Or.inl ⟨r, hr, hL, hh', fun hR hdR hΓ ↦ ih (by omega) (hacq hR hdR hΓ)⟩)
          · exact Or.inr (Or.inr ⟨r, hr, hL, hh', h1, hR, hd1, heq1, hΓ, ih (by omega) hs'⟩)

theorem safe_skip {n : ℕ} {Γ : Res → Assertion σ} {h : SpatialHeap σ} {Q : Assertion σ}
    (hq : Q h) : Safe n Γ .skip h Q := by
  cases n with
  | zero => trivial
  | succ n =>
      refine ⟨fun _ ↦ hq, fun _ _ hf ↦ (by cases hf), fun _ _ _ _ _ _ hst ↦ (by cases hst)⟩

/-- Postcondition weakening for `Safe`. -/
theorem safe_weaken {n : ℕ} {Γ : Res → Assertion σ} {C : ConcCmd σ Res}
    {h : SpatialHeap σ} {Q Q' : Assertion σ}
    (hs : Safe n Γ C h Q) (hQ : entails Q Q') : Safe n Γ C h Q' := by
  induction n generalizing C h with
  | zero => trivial
  | succ n ih =>
      rcases hs with ⟨hskip, hnf, hstep⟩
      refine ⟨fun hc ↦ (entails_iff Q Q').mp hQ h (hskip hc), hnf, fun hF L C' h' L' hd hst ↦ ?_⟩
      rcases hstep hF L C' h' L' hd hst with
        ⟨hL, h1', hd', hh', hs'⟩ |
        ⟨r, hr, hL, hh', hacq⟩ |
        ⟨r, hr, hL, hh', h1, hR, hd1, heq1, hΓ, hs'⟩
      · exact Or.inl ⟨hL, h1', hd', hh', ih hs'⟩
      · exact Or.inr (Or.inl ⟨r, hr, hL, hh', fun hR hdR hΓ ↦ ih (hacq hR hdR hΓ)⟩)
      · exact Or.inr (Or.inr ⟨r, hr, hL, hh', h1, hR, hd1, heq1, hΓ, ih hs'⟩)

/-- **CSL Rule of Consequence**: precondition strengthening and postcondition weakening. -/
theorem csl_consequence {Γ : Res → Assertion σ} {P P' Q Q' : Assertion σ} {C : ConcCmd σ Res}
    (hpre : entails P P') (ht : ValidCSLTriple Γ P' C Q') (hpost : entails Q' Q) :
    ValidCSLTriple Γ P C Q :=
  fun n h hp ↦ safe_weaken (ht n h ((entails_iff P P').mp hpre h hp)) hpost

/-- Core frame lemma for step-indexed `Safe`. -/
theorem safe_frame {n : ℕ} {Γ : Res → Assertion σ} {C : ConcCmd σ Res}
    {h₁ h₂ : SpatialHeap σ} {Q R : Assertion σ}
    (hs : Safe n Γ C h₁ Q) (hd₁₂ : heapDisjoint h₁ h₂) (hr : R h₂) :
    Safe n Γ C (heapUnion h₁ h₂) (sepConj Q R) := by
  induction n generalizing C h₁ with
  | zero => trivial
  | succ n ih =>
      rcases hs with ⟨hskip, hnf, hstep⟩
      refine ⟨fun hc ↦ (sepConj_iff Q R _).mpr ⟨h₁, h₂, hd₁₂, rfl, hskip hc, hr⟩, ?_, ?_⟩
      · intro hF hdF
        rw [heapDisjoint_union_left] at hdF
        rw [heapUnion_assoc]
        exact hnf (heapUnion h₂ hF) (heapDisjoint_union_right.mpr ⟨hd₁₂, hdF.1⟩)
      · intro hF L C' h' L' hdF hst
        rw [heapDisjoint_union_left] at hdF
        rw [heapUnion_assoc] at hst
        rcases hstep (heapUnion h₂ hF) L C' h' L'
            (heapDisjoint_union_right.mpr ⟨hd₁₂, hdF.1⟩) hst with
          ⟨hL, h1', hd1', hh', hs'⟩ |
          ⟨r, hnr, hL, hh', hacq⟩ |
          ⟨r, hrL, hL, hh', h1, hR, hd1R, heq1, hΓ, hs'⟩
        · rw [heapDisjoint_union_right] at hd1'
          refine Or.inl ⟨hL, heapUnion h1' h₂,
            heapDisjoint_union_left.mpr ⟨hd1'.2, hdF.2⟩,
            by rw [hh', heapUnion_assoc], ih hs' hd1'.1⟩
        · refine Or.inr (Or.inl ⟨r, hnr, hL, by rw [hh', heapUnion_assoc], fun hR hdR hΓ ↦ ?_⟩)
          rw [heapDisjoint_union_left] at hdR
          have hcomm : heapUnion (heapUnion h₁ h₂) hR = heapUnion (heapUnion h₁ hR) h₂ := by
            rw [heapUnion_assoc, heapUnion_comm_of_disjoint hdR.2, ← heapUnion_assoc]
          rw [hcomm]
          exact ih (hacq hR hdR.1 hΓ) (heapDisjoint_union_left.mpr ⟨hd₁₂, heapDisjoint_symm hdR.2⟩)
        · subst heq1
          rw [heapDisjoint_union_left] at hd₁₂
          refine Or.inr (Or.inr ⟨r, hrL, hL, by rw [hh', ← heapUnion_assoc],
            heapUnion h1 h₂, hR, heapDisjoint_union_left.mpr ⟨hd1R, heapDisjoint_symm hd₁₂.2⟩,
            ?_, hΓ, ih hs' hd₁₂.1⟩)
          rw [heapUnion_assoc, heapUnion_comm_of_disjoint hd₁₂.2, ← heapUnion_assoc]

/-- **CSL Frame Rule** (Eq. (8) lifted to Concurrent Separation Logic):
`Γ ⊨ {P} C {Q}` implies `Γ ⊨ {P ∗ R} C {Q ∗ R}`. -/
theorem csl_frame {Γ : Res → Assertion σ} {P Q R : Assertion σ} {C : ConcCmd σ Res}
    (ht : ValidCSLTriple Γ P C Q) :
    ValidCSLTriple Γ (sepConj P R) C (sepConj Q R) := by
  intro n h hpr
  rw [sepConj_iff] at hpr
  rcases hpr with ⟨h₁, h₂, hd, rfl, hp, hr⟩
  exact safe_frame (ht n h₁ hp) hd hr

/-- Core sequential composition lemma for `Safe`. -/
theorem safe_seq {n : ℕ} {Γ : Res → Assertion σ} {C₁ C₂ : ConcCmd σ Res}
    {h : SpatialHeap σ} {R Q : Assertion σ}
    (hs₁ : Safe n Γ C₁ h R) (hs₂ : ∀ m h', m ≤ n → R h' → Safe m Γ C₂ h' Q) :
    Safe n Γ (.seq C₁ C₂) h Q := by
  induction n generalizing C₁ h with
  | zero => trivial
  | succ n ih =>
      rcases hs₁ with ⟨hskip, hnf, hstep⟩
      refine ⟨fun hc ↦ (by cases hc), fun hF hdF hf ↦ ?_, fun hF L C' h' L' hdF hst ↦ ?_⟩
      · cases hf with
        | seq hf₁ => exact hnf hF hdF hf₁
      · cases hst with
        | seq_skip =>
            exact Or.inl ⟨rfl, h, hdF, rfl, hs₂ n h (Nat.le_succ n) (hskip rfl)⟩
        | seq_step hst₁ =>
            rcases hstep hF L _ h' L' hdF hst₁ with
              ⟨hL, h1', hd', hh', hs₁'⟩ |
              ⟨r, hnr, hL, hh', hacq⟩ |
              ⟨r, hrL, hL, hh', h1, hR, hd1R, heq1, hΓ, hs₁'⟩
            · exact Or.inl ⟨hL, h1', hd', hh',
                ih hs₁' (fun m h'' hm ↦ hs₂ m h'' (Nat.le_trans hm (Nat.le_succ n)))⟩
            · exact Or.inr (Or.inl ⟨r, hnr, hL, hh', fun hR hdR hΓ ↦
                ih (hacq hR hdR hΓ) (fun m h'' hm ↦ hs₂ m h'' (Nat.le_trans hm (Nat.le_succ n)))⟩)
            · exact Or.inr (Or.inr ⟨r, hrL, hL, hh', h1, hR, hd1R, heq1, hΓ,
                ih hs₁' (fun m h'' hm ↦ hs₂ m h'' (Nat.le_trans hm (Nat.le_succ n)))⟩)

/-- **CSL Sequential Composition Rule**:
`Γ ⊨ {P} C₁ {R}` and `Γ ⊨ {R} C₂ {Q}` imply `Γ ⊨ {P} C₁ ; C₂ {Q}`. -/
theorem csl_seq {Γ : Res → Assertion σ} {P R Q : Assertion σ} {C₁ C₂ : ConcCmd σ Res}
    (ht₁ : ValidCSLTriple Γ P C₁ R) (ht₂ : ValidCSLTriple Γ R C₂ Q) :
    ValidCSLTriple Γ P (.seq C₁ C₂) Q :=
  fun n h hp ↦ safe_seq (ht₁ n h hp) (fun m h' _ hr ↦ ht₂ m h' hr)

/-- Core parallel composition lemma for step-indexed `Safe` under genuine interleaving. -/
theorem safe_par {n : ℕ} {Γ : Res → Assertion σ} {C₁ C₂ : ConcCmd σ Res}
    {h₁ h₂ : SpatialHeap σ} {Q₁ Q₂ : Assertion σ}
    (hs₁ : Safe n Γ C₁ h₁ Q₁) (hs₂ : Safe n Γ C₂ h₂ Q₂) (hd₁₂ : heapDisjoint h₁ h₂) :
    Safe n Γ (.par C₁ C₂) (heapUnion h₁ h₂) (sepConj Q₁ Q₂) := by
  induction n generalizing C₁ C₂ h₁ h₂ with
  | zero => trivial
  | succ n ih =>
      rcases hs₁ with ⟨hskip₁, hnf₁, hstep₁⟩
      rcases hs₂ with ⟨hskip₂, hnf₂, hstep₂⟩
      refine ⟨fun hc ↦ (by cases hc), ?_, ?_⟩
      · intro hF hdF hf
        rw [heapDisjoint_union_left] at hdF
        cases hf with
        | par_left hf₁ =>
            rw [heapUnion_assoc] at hf₁
            exact hnf₁ (heapUnion h₂ hF) (heapDisjoint_union_right.mpr ⟨hd₁₂, hdF.1⟩) hf₁
        | par_right hf₂ =>
            have hsw : heapUnion (heapUnion h₁ h₂) hF = heapUnion h₂ (heapUnion h₁ hF) := by
              rw [heapUnion_comm_of_disjoint hd₁₂, heapUnion_assoc]
            rw [hsw] at hf₂
            exact hnf₂ (heapUnion h₁ hF)
              (heapDisjoint_union_right.mpr ⟨heapDisjoint_symm hd₁₂, hdF.2⟩) hf₂
      · intro hF L C' h' L' hdF hst
        rw [heapDisjoint_union_left] at hdF
        cases hst with
        | par_skip =>
            refine Or.inl ⟨rfl, heapUnion h₁ h₂, heapDisjoint_union_left.mpr hdF, rfl, ?_⟩
            exact safe_skip ((sepConj_iff Q₁ Q₂ _).mpr ⟨h₁, h₂, hd₁₂, rfl, hskip₁ rfl, hskip₂ rfl⟩)
        | par_left hst₁ =>
            rw [heapUnion_assoc] at hst₁
            have hs₂_sub : Safe n Γ C₂ h₂ Q₂ :=
              safe_mono (Nat.le_succ n) ⟨hskip₂, hnf₂, hstep₂⟩
            rcases hstep₁ (heapUnion h₂ hF) L _ h' L'
                (heapDisjoint_union_right.mpr ⟨hd₁₂, hdF.1⟩) hst₁ with
              ⟨hL, h1', hd1', hh', hs₁'⟩ |
              ⟨r, hnr, hL, hh', hacq⟩ |
              ⟨r, hrL, hL, hh', h1, hR, hd1R, heq1, hΓ, hs₁'⟩
            · rw [heapDisjoint_union_right] at hd1'
              exact Or.inl ⟨hL, heapUnion h1' h₂, heapDisjoint_union_left.mpr ⟨hd1'.2, hdF.2⟩,
                by rw [hh', heapUnion_assoc], ih hs₁' hs₂_sub hd1'.1⟩
            · refine Or.inr (Or.inl ⟨r, hnr, hL, by rw [hh', heapUnion_assoc], fun hR hdR hΓ ↦ ?_⟩)
              rw [heapDisjoint_union_left] at hdR
              have hcomm : heapUnion (heapUnion h₁ h₂) hR = heapUnion (heapUnion h₁ hR) h₂ := by
                rw [heapUnion_assoc, heapUnion_comm_of_disjoint hdR.2, ← heapUnion_assoc]
              rw [hcomm]
              exact ih (hacq hR hdR.1 hΓ) hs₂_sub
                (heapDisjoint_union_left.mpr ⟨hd₁₂, heapDisjoint_symm hdR.2⟩)
            · subst heq1
              rw [heapDisjoint_union_left] at hd₁₂
              refine Or.inr (Or.inr ⟨r, hrL, hL, by rw [hh', ← heapUnion_assoc],
                heapUnion h1 h₂, hR,
                heapDisjoint_union_left.mpr ⟨hd1R, heapDisjoint_symm hd₁₂.2⟩,
                ?_, hΓ, ih hs₁' hs₂_sub hd₁₂.1⟩)
              rw [heapUnion_assoc, heapUnion_comm_of_disjoint hd₁₂.2, ← heapUnion_assoc]
        | par_right hst₂ =>
            have hsw : heapUnion (heapUnion h₁ h₂) hF = heapUnion h₂ (heapUnion h₁ hF) := by
              rw [heapUnion_comm_of_disjoint hd₁₂, heapUnion_assoc]
            rw [hsw] at hst₂
            have hs₁_sub : Safe n Γ C₁ h₁ Q₁ :=
              safe_mono (Nat.le_succ n) ⟨hskip₁, hnf₁, hstep₁⟩
            rcases hstep₂ (heapUnion h₁ hF) L _ h' L'
                (heapDisjoint_union_right.mpr ⟨heapDisjoint_symm hd₁₂, hdF.2⟩) hst₂ with
              ⟨hL, h2', hd2', hh', hs₂'⟩ |
              ⟨r, hnr, hL, hh', hacq⟩ |
              ⟨r, hrL, hL, hh', h2, hR, hd2R, heq2, hΓ, hs₂'⟩
            · rw [heapDisjoint_union_right] at hd2'
              have hh'' : h' = heapUnion (heapUnion h₁ h2') hF := by
                rw [hh', ← heapUnion_assoc, heapUnion_comm_of_disjoint hd2'.1]
              exact Or.inl ⟨hL, heapUnion h₁ h2', heapDisjoint_union_left.mpr ⟨hdF.1, hd2'.2⟩,
                hh'', ih hs₁_sub hs₂' (heapDisjoint_symm hd2'.1)⟩
            · refine Or.inr (Or.inl ⟨r, hnr, hL, by rw [hh', ← hsw], fun hR hdR hΓ ↦ ?_⟩)
              rw [heapDisjoint_union_left] at hdR
              rw [heapUnion_assoc]
              exact ih hs₁_sub (hacq hR hdR.2 hΓ) (heapDisjoint_union_right.mpr ⟨hd₁₂, hdR.1⟩)
            · subst heq2
              rw [heapDisjoint_union_right] at hd₁₂
              refine Or.inr (Or.inr ⟨r, hrL, hL, by rw [hh', ← hsw],
                heapUnion h₁ h2, hR, heapDisjoint_union_left.mpr ⟨hd₁₂.2, hd2R⟩,
                (heapUnion_assoc h₁ h2 hR).symm, hΓ, ih hs₁_sub hs₂' hd₁₂.1⟩)

/-- **Disjoint Concurrency: Parallel Composition Rule** (Section 8.3.1, Eq. (15), `main.tex:955`):
if `Γ ⊨ {P₁} C₁ {Q₁}` and `Γ ⊨ {P₂} C₂ {Q₂}`, then `Γ ⊨ {P₁ ∗ P₂} C₁ ∥ C₂ {Q₁ ∗ Q₂}`. -/
theorem csl_par {Γ : Res → Assertion σ} {P₁ P₂ Q₁ Q₂ : Assertion σ} {C₁ C₂ : ConcCmd σ Res}
    (ht₁ : ValidCSLTriple Γ P₁ C₁ Q₁) (ht₂ : ValidCSLTriple Γ P₂ C₂ Q₂) :
    ValidCSLTriple Γ (sepConj P₁ P₂) (.par C₁ C₂) (sepConj Q₁ Q₂) := by
  intro n h hp
  rw [sepConj_iff] at hp
  rcases hp with ⟨h₁, h₂, hd, rfl, hp₁, hp₂⟩
  exact safe_par (ht₁ n h₁ hp₁) (ht₂ n h₂ hp₂) hd

/-- Core safety preservation inside an active critical region `inWith r body`. -/
theorem safe_inWith {n : ℕ} {Γ : Res → Assertion σ} {r : Res} {body : ConcCmd σ Res}
    {h : SpatialHeap σ} {Q : Assertion σ}
    (hs : Safe n Γ body h (sepConj Q (Γ r))) :
    Safe n Γ (.inWith r body) h Q := by
  induction n generalizing body h with
  | zero => trivial
  | succ n ih =>
      rcases hs with ⟨hskip, hnf, hstep⟩
      refine ⟨fun hc ↦ (by cases hc), fun hF hdF hf ↦ ?_, fun hF L C' h' L' hdF hst ↦ ?_⟩
      · cases hf with
        | inWith hf' => exact hnf hF hdF hf'
      · cases hst with
        | inWith_step hst' =>
            rcases hstep hF L _ h' L' hdF hst' with
              ⟨hL, h1', hd', hh', hs'⟩ |
              ⟨r', hnr, hL, hh', hacq⟩ |
              ⟨r', hrL, hL, hh', h1, hR, hd1R, heq1, hΓ, hs'⟩
            · exact Or.inl ⟨hL, h1', hd', hh', ih hs'⟩
            · exact Or.inr (Or.inl ⟨r', hnr, hL, hh', fun hR hdR hΓ ↦ ih (hacq hR hdR hΓ)⟩)
            · exact Or.inr (Or.inr ⟨r', hrL, hL, hh', h1, hR, hd1R, heq1, hΓ, ih hs'⟩)
        | inWith_exit hheld =>
            have hq := hskip rfl
            rw [sepConj_iff] at hq
            rcases hq with ⟨h1, hR, hd1R, heq1, hQ1, hΓR⟩
            exact Or.inr (Or.inr ⟨r, hheld, rfl, rfl, h1, hR, hd1R, heq1, hΓR, safe_skip hQ1⟩)

/-- **Sequential Hand-offs: Conditional Critical Region (CCR) Rule**
(Section 8.3.2, Eq. (16), `main.tex:964`):
if `Γ ⊨ {P ∗ Γ r} C {Q ∗ Γ r}`, then `Γ ⊨ {P} with r do C {Q}`. -/
theorem csl_withRes {Γ : Res → Assertion σ} {r : Res} {P Q : Assertion σ} {C : ConcCmd σ Res}
    (ht : ValidCSLTriple Γ (sepConj P (Γ r)) C (sepConj Q (Γ r))) :
    ValidCSLTriple Γ P (.withRes r C) Q := by
  intro n h hp
  cases n with
  | zero => trivial
  | succ n =>
      refine ⟨fun hc ↦ (by cases hc), fun _ _ hf ↦ (by cases hf), fun hF L C' h' L' hdF hst ↦ ?_⟩
      cases hst with
      | with_enter hfree =>
          refine Or.inr (Or.inl ⟨r, hfree, rfl, rfl, fun hR hdR hΓ ↦ ?_⟩)
          have hpre : sepConj P (Γ r) (heapUnion h hR) :=
            (sepConj_iff P (Γ r) _).mpr ⟨h, hR, hdR, rfl, hp, hΓ⟩
          exact safe_inWith (ht n (heapUnion h hR) hpre)

/-! ### Atomic CSL Rules for `G00` and `G01` -/

private lemma concOverrideRegion_union_of_subset {h₁ h₂ : SpatialHeap σ} {V : Finset Voxel}
    (hV : V ⊆ h₁.keys) (θ : σ) :
    overrideRegion (heapUnion h₁ h₂) V θ = heapUnion (overrideRegion h₁ V θ) h₂ := by
  apply Finmap.ext_lookup
  intro c
  rw [lookup_overrideRegion]
  by_cases hcV : c ∈ V
  · simp only [hcV, ↓reduceIte]
    have hc1 : c ∈ (overrideRegion h₁ V θ).keys := by
      rw [keys_overrideRegion, Finset.mem_union]; exact Or.inl hcV
    rw [heapUnion_lookup_left hc1, lookup_overrideRegion]
    simp only [hcV, ↓reduceIte]
  · simp only [hcV, ↓reduceIte]
    by_cases hc1 : c ∈ h₁.keys
    · have hc1' : c ∈ (overrideRegion h₁ V θ).keys := by
        rw [keys_overrideRegion, Finset.mem_union]; exact Or.inr hc1
      rw [heapUnion_lookup_left hc1, heapUnion_lookup_left hc1', lookup_overrideRegion]
      simp only [hcV, ↓reduceIte]
    · have hc1' : c ∉ (overrideRegion h₁ V θ).keys := by
        rw [keys_overrideRegion, Finset.mem_union]
        exact fun h' ↦ hc1 (h'.elim (fun hv ↦ hV hv) id)
      rw [heapUnion_lookup_right hc1, heapUnion_lookup_right hc1']

private lemma concMotionUpdate_union_of_subset {toolRole emptyRole : σ} {h₁ h₂ : SpatialHeap σ}
    {vFinal vPath : Finset Voxel} (hfin : vFinal ⊆ vPath) (hdom : vPath ⊆ h₁.keys) :
    concMotionUpdate toolRole emptyRole (heapUnion h₁ h₂) vFinal vPath =
      heapUnion (concMotionUpdate toolRole emptyRole h₁ vFinal vPath) h₂ := by
  have hsub1 : vPath \ vFinal ⊆ h₁.keys := Finset.Subset.trans Finset.sdiff_subset hdom
  have hdom1 : (overrideRegion h₁ (vPath \ vFinal) emptyRole).keys = h₁.keys := by
    rw [keys_overrideRegion]; exact Finset.union_eq_right.mpr hsub1
  have hfin1 : vFinal ⊆ (overrideRegion h₁ (vPath \ vFinal) emptyRole).keys := by
    rw [hdom1]; exact Finset.Subset.trans hfin hdom
  unfold concMotionUpdate
  rw [concOverrideRegion_union_of_subset hsub1 emptyRole,
    concOverrideRegion_union_of_subset hfin1 toolRole]

private lemma keys_concMotionUpdate_of_subset {toolRole emptyRole : σ} {h : SpatialHeap σ}
    {vFinal vPath : Finset Voxel} (hfin : vFinal ⊆ vPath) (hdom : vPath ⊆ h.keys) :
    (concMotionUpdate toolRole emptyRole h vFinal vPath).keys = h.keys := by
  rw [concMotionUpdate, keys_overrideRegion, keys_overrideRegion]
  ext c
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hf | ⟨hp, _⟩ | hh)
    · exact hdom (hfin hf)
    · exact hdom hp
    · exact hh
  · exact fun hh ↦ Or.inr (Or.inr hh)

private lemma lookup_concMotionUpdate (toolRole emptyRole : σ) (h : SpatialHeap σ)
    (vFinal vPath : Finset Voxel) (c : Voxel) :
    (concMotionUpdate toolRole emptyRole h vFinal vPath).lookup c =
      if c ∈ vFinal then some toolRole
      else if c ∈ vPath \ vFinal then some emptyRole
      else h.lookup c := by
  simp only [concMotionUpdate, lookup_overrideRegion]

/-- Local CSL rule for concurrent `G00` rapid positioning. -/
theorem csl_g00_rule (Γ : Res → Assertion σ) (toolRole emptyRole : σ)
    {vStart vFinal vPath : Finset Voxel} (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath) :
    ValidCSLTriple Γ
      (sepConj (region vStart toolRole) (region (vPath \ vStart) emptyRole))
      (.g00 toolRole emptyRole vStart vFinal vPath)
      (sepConj (region vFinal toolRole) (region (vPath \ vFinal) emptyRole)) := by
  intro n h hpre
  cases n with
  | zero => trivial
  | succ n =>
      rw [sepConj_iff] at hpre
      rcases hpre with ⟨h₁, h₂, hd, rfl, hr₁, hr₂⟩
      rw [region_iff] at hr₁ hr₂
      have hkeys : (heapUnion h₁ h₂).keys = vPath := by
        rw [heapUnion_keys, hr₁.1, hr₂.1, Finset.union_sdiff_of_subset hstart]
      have hsafe_loc : ConcG00Safe toolRole emptyRole (heapUnion h₁ h₂) vFinal vPath := by
        refine ⟨by rw [hkeys], hfin, fun c hc ↦ ?_⟩
        by_cases hcs : c ∈ vStart
        · exact Or.inl (by rw [heapUnion_lookup_left (by rw [hr₁.1]; exact hcs), hr₁.2 c hcs])
        · have hce : c ∈ vPath \ vStart := Finset.mem_sdiff.mpr ⟨hc, hcs⟩
          exact Or.inr
            (by rw [heapUnion_lookup_right_of_disjoint hd (by rw [hr₂.1]; exact hce), hr₂.2 c hce])
      have hsafe_ext : ∀ hF, ConcG00Safe toolRole emptyRole (heapUnion (heapUnion h₁ h₂) hF)
          vFinal vPath := by
        intro hF
        refine ⟨by rw [heapUnion_keys, hkeys]; exact Finset.subset_union_left, hfin, fun c hc ↦ ?_⟩
        rw [heapUnion_lookup_left (by rw [hkeys]; exact hc)]
        exact hsafe_loc.2.2 c hc
      refine ⟨fun hc ↦ (by cases hc), fun hF _ hf ↦ ?_, fun hF L C' h' L' hdF hst ↦ ?_⟩
      · cases hf with
        | g00 hunsafe => exact hunsafe (hsafe_ext hF)
      · cases hst with
        | g00 _ =>
            have hdom : vPath ⊆ (heapUnion h₁ h₂).keys := by rw [hkeys]
            have hpost_keys : (concMotionUpdate toolRole emptyRole (heapUnion h₁ h₂)
                vFinal vPath).keys = (heapUnion h₁ h₂).keys :=
              keys_concMotionUpdate_of_subset hfin hdom
            have hd' : heapDisjoint (concMotionUpdate toolRole emptyRole (heapUnion h₁ h₂)
                vFinal vPath) hF := by
              rw [heapDisjoint_iff_keys, hpost_keys]
              exact (heapDisjoint_iff_keys _ _).mp hdF
            have hpost_sat :
                sepConj (region vFinal toolRole) (region (vPath \ vFinal) emptyRole)
                  (concMotionUpdate toolRole emptyRole (heapUnion h₁ h₂) vFinal vPath) := by
              have hd_res : heapDisjoint (mkRegionHeap vFinal toolRole)
                  (mkRegionHeap (vPath \ vFinal) emptyRole) := by
                rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]
                exact Finset.disjoint_sdiff
              refine (sepConj_iff _ _ _).mpr
                ⟨mkRegionHeap vFinal toolRole, mkRegionHeap (vPath \ vFinal) emptyRole, hd_res, ?_,
                  mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩
              apply Finmap.ext_lookup
              intro c
              rw [lookup_concMotionUpdate]
              by_cases hcf : c ∈ vFinal
              · simp only [hcf, ↓reduceIte]
                rw [heapUnion_lookup_left (by rw [keys_mkRegionHeap]; exact hcf),
                  lookup_mkRegionHeap]
                simp only [hcf, ↓reduceIte]
              · simp only [hcf, ↓reduceIte]
                conv_rhs =>
                  rw [heapUnion_lookup_right (by rw [keys_mkRegionHeap]; exact hcf),
                    lookup_mkRegionHeap]
                by_cases hcp : c ∈ vPath
                · have hsd : c ∈ vPath \ vFinal := Finset.mem_sdiff.mpr ⟨hcp, hcf⟩
                  simp only [hsd, ↓reduceIte]
                · have hnsd : c ∉ vPath \ vFinal := fun h' ↦ hcp (Finset.mem_sdiff.mp h').1
                  simp only [hnsd, ↓reduceIte]
                  rw [Finmap.lookup_eq_none, ← Finmap.mem_keys, hkeys]
                  exact hcp
            exact Or.inl ⟨rfl, concMotionUpdate toolRole emptyRole (heapUnion h₁ h₂) vFinal vPath,
              hd', concMotionUpdate_union_of_subset hfin hdom, safe_skip hpost_sat⟩

/-- Local CSL rule for concurrent `G01` linear cutting over `toolRole`, `stockRole`, `emptyRole`. -/
theorem csl_g01_rule (Γ : Res → Assertion σ) (toolRole stockRole emptyRole : σ)
    {vStart vFinal vPath cStock cEmpty : Finset Voxel}
    (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath)
    (hprem : vPath \ vStart ⊆ cStock ∪ cEmpty) :
    ValidCSLTriple Γ
      (sepConj (sepConj (region vStart toolRole) (region cStock stockRole))
        (region cEmpty emptyRole))
      (.g01 toolRole stockRole emptyRole vStart vFinal vPath)
      (sepConj (sepConj (region vFinal toolRole) (region (cStock \ vPath) stockRole))
        (region ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) emptyRole)) := by
  intro n h hpre
  cases n with
  | zero => trivial
  | succ n =>
      rw [sepConj_iff] at hpre
      rcases hpre with ⟨h₁₂, h₃, hd₁₂₃, rfl, h12s, hr₃⟩
      rw [sepConj_iff] at h12s
      rcases h12s with ⟨h₁, h₂, hd₁₂, rfl, hr₁, hr₂⟩
      rw [region_iff] at hr₁ hr₂ hr₃
      have hkeys : (heapUnion (heapUnion h₁ h₂) h₃).keys = vStart ∪ cStock ∪ cEmpty := by
        rw [heapUnion_keys, heapUnion_keys, hr₁.1, hr₂.1, hr₃.1]
      have hdom : vPath ⊆ (heapUnion (heapUnion h₁ h₂) h₃).keys := by
        rw [hkeys]
        intro c hc
        by_cases hcs : c ∈ vStart
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hcs)
        · rcases Finset.mem_union.mp (hprem (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)) with hs | he
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
          · exact Finset.mem_union_right _ he
      have hsafe_loc : ConcG01Safe toolRole stockRole emptyRole
          (heapUnion (heapUnion h₁ h₂) h₃) vFinal vPath := by
        refine ⟨hdom, hfin, fun c hc ↦ ?_⟩
        by_cases hcs : c ∈ vStart
        · have h1 : c ∈ h₁.keys := by rw [hr₁.1]; exact hcs
          have h12 : c ∈ (heapUnion h₁ h₂).keys := by
            rw [heapUnion_keys]; exact Finset.mem_union_left _ h1
          exact Or.inl
            (by rw [heapUnion_lookup_left h12, heapUnion_lookup_left h1, hr₁.2 c hcs])
        · rcases Finset.mem_union.mp (hprem (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)) with hst | hem
          · have h2 : c ∈ h₂.keys := by rw [hr₂.1]; exact hst
            have h12 : c ∈ (heapUnion h₁ h₂).keys := by
              rw [heapUnion_keys]; exact Finset.mem_union_right _ h2
            exact Or.inr (Or.inl (by
              rw [heapUnion_lookup_left h12, heapUnion_lookup_right_of_disjoint hd₁₂ h2,
                hr₂.2 c hst]))
          · have h3 : c ∈ h₃.keys := by rw [hr₃.1]; exact hem
            exact Or.inr (Or.inr
              (by rw [heapUnion_lookup_right_of_disjoint hd₁₂₃ h3, hr₃.2 c hem]))
      have hsafe_ext : ∀ hF, ConcG01Safe toolRole stockRole emptyRole
          (heapUnion (heapUnion (heapUnion h₁ h₂) h₃) hF) vFinal vPath := by
        intro hF
        refine ⟨by rw [heapUnion_keys]; exact Finset.Subset.trans hdom Finset.subset_union_left,
          hfin, fun c hc ↦ ?_⟩
        rw [heapUnion_lookup_left (hdom hc)]
        exact hsafe_loc.2.2 c hc
      refine ⟨fun hc ↦ (by cases hc), fun hF _ hf ↦ ?_, fun hF L C' h' L' hdF hst ↦ ?_⟩
      · cases hf with
        | g01 hunsafe => exact hunsafe (hsafe_ext hF)
      · cases hst with
        | g01 _ =>
            have hpost_keys : (concMotionUpdate toolRole emptyRole (heapUnion (heapUnion h₁ h₂) h₃)
                vFinal vPath).keys = (heapUnion (heapUnion h₁ h₂) h₃).keys :=
              keys_concMotionUpdate_of_subset hfin hdom
            have hd' : heapDisjoint (concMotionUpdate toolRole emptyRole
                (heapUnion (heapUnion h₁ h₂) h₃) vFinal vPath) hF := by
              rw [heapDisjoint_iff_keys, hpost_keys]
              exact (heapDisjoint_iff_keys _ _).mp hdF
            have hd_ts : Disjoint vFinal (cStock \ vPath) := by
              rw [Finset.disjoint_left]
              intro c hcf hcs
              exact (Finset.mem_sdiff.mp hcs).2 (hfin hcf)
            have hd_se : Disjoint cStock cEmpty := by
              rw [heapDisjoint_union_left] at hd₁₂₃
              have := (heapDisjoint_iff_keys h₂ h₃).mp hd₁₂₃.2
              rwa [hr₂.1, hr₃.1] at this
            have hd_tse : Disjoint (vFinal ∪ (cStock \ vPath))
                ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) := by
              rw [Finset.disjoint_left]
              intro c hc1 hc2
              rw [Finset.mem_union] at hc1 hc2
              rcases hc1 with hcf | hcs
              · rcases hc2 with hce | hcp
                · exact (Finset.mem_sdiff.mp hce).2 hcf
                · exact (Finset.mem_sdiff.mp hcp).2 hcf
              · rcases Finset.mem_sdiff.mp hcs with ⟨hcst, hncp⟩
                rcases hc2 with hce | hcp
                · exact Finset.disjoint_left.mp hd_se hcst (Finset.mem_sdiff.mp hce).1
                · exact hncp (Finset.mem_sdiff.mp hcp).1
            let ht' := mkRegionHeap vFinal toolRole
            let hs' := mkRegionHeap (cStock \ vPath) stockRole
            let he' := mkRegionHeap ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) emptyRole
            have hd_ht_hs : heapDisjoint ht' hs' := by
              rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; exact hd_ts
            have hd_hts_he : heapDisjoint (heapUnion ht' hs') he' := by
              rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
                keys_mkRegionHeap]
              exact hd_tse
            have hpost_sat :
                sepConj (sepConj (region vFinal toolRole) (region (cStock \ vPath) stockRole))
                  (region ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) emptyRole)
                  (concMotionUpdate toolRole emptyRole (heapUnion (heapUnion h₁ h₂) h₃)
                    vFinal vPath) := by
              refine (sepConj_iff _ _ _).mpr
                ⟨heapUnion ht' hs', he', hd_hts_he, ?_,
                  (sepConj_iff _ _ _).mpr ⟨ht', hs', hd_ht_hs, rfl,
                    mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
                  mkRegionHeap_satisfies_region _ _⟩
              apply Finmap.ext_lookup
              intro c
              rw [lookup_concMotionUpdate]
              by_cases hcf : c ∈ vFinal
              · simp only [hcf, ↓reduceIte]
                have hc1 : c ∈ ht'.keys := by rw [keys_mkRegionHeap]; exact hcf
                have hc12 : c ∈ (heapUnion ht' hs').keys := by
                  rw [heapUnion_keys]; exact Finset.mem_union_left _ hc1
                rw [heapUnion_lookup_left hc12, heapUnion_lookup_left hc1, lookup_mkRegionHeap]
                simp only [hcf, ↓reduceIte]
              · simp only [hcf, ↓reduceIte]
                by_cases hcp : c ∈ vPath
                · have hsd : c ∈ vPath \ vFinal := Finset.mem_sdiff.mpr ⟨hcp, hcf⟩
                  simp only [hsd, ↓reduceIte]
                  have hnot12 : c ∉ (heapUnion ht' hs').keys := by
                    rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap, Finset.mem_union,
                      Finset.mem_sdiff]
                    tauto
                  rw [heapUnion_lookup_right hnot12, lookup_mkRegionHeap]
                  have hmem_e : c ∈ (cEmpty \ vFinal) ∪ (vPath \ vFinal) :=
                    Finset.mem_union_right _ hsd
                  simp only [hmem_e, ↓reduceIte]
                · have hnsd : c ∉ vPath \ vFinal := fun h' ↦ hcp (Finset.mem_sdiff.mp h').1
                  simp only [hnsd, ↓reduceIte]
                  by_cases hcst : c ∈ cStock
                  · have hst' : c ∈ cStock \ vPath := Finset.mem_sdiff.mpr ⟨hcst, hcp⟩
                    have hc2 : c ∈ hs'.keys := by rw [keys_mkRegionHeap]; exact hst'
                    have hc12 : c ∈ (heapUnion ht' hs').keys := by
                      rw [heapUnion_keys]; exact Finset.mem_union_right _ hc2
                    rw [heapUnion_lookup_left hc12,
                      heapUnion_lookup_right_of_disjoint hd_ht_hs hc2, lookup_mkRegionHeap]
                    simp only [hst', ↓reduceIte]
                    have hc_h2 : c ∈ h₂.keys := by rw [hr₂.1]; exact hcst
                    have hc_h12 : c ∈ (heapUnion h₁ h₂).keys := by
                      rw [heapUnion_keys]; exact Finset.mem_union_right _ hc_h2
                    rw [heapUnion_lookup_left hc_h12,
                      heapUnion_lookup_right_of_disjoint hd₁₂ hc_h2, hr₂.2 c hcst]
                  · have hnot12 : c ∉ (heapUnion ht' hs').keys := by
                      rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap, Finset.mem_union,
                        Finset.mem_sdiff]
                      tauto
                    rw [heapUnion_lookup_right hnot12, lookup_mkRegionHeap]
                    by_cases hcem : c ∈ cEmpty
                    · have hmem_e : c ∈ (cEmpty \ vFinal) ∪ (vPath \ vFinal) :=
                        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcem, hcf⟩)
                      simp only [hmem_e, ↓reduceIte]
                      have hc_h3 : c ∈ h₃.keys := by rw [hr₃.1]; exact hcem
                      rw [heapUnion_lookup_right_of_disjoint hd₁₂₃ hc_h3, hr₃.2 c hcem]
                    · have hnot_e : c ∉ (cEmpty \ vFinal) ∪ (vPath \ vFinal) := by
                        simp [hcem, hcp]
                      simp only [hnot_e, ↓reduceIte]
                      have hnot_dom : c ∉ (heapUnion (heapUnion h₁ h₂) h₃).keys := by
                        rw [hkeys]
                        have hns : c ∉ vStart := fun hs ↦ hcp (hstart hs)
                        simp [hns, hcst, hcem]
                      exact Finmap.lookup_eq_none.mpr (fun hm ↦ hnot_dom (Finmap.mem_keys.mpr hm))
            exact Or.inl ⟨rfl,
              concMotionUpdate toolRole emptyRole (heapUnion (heapUnion h₁ h₂) h₃) vFinal vPath,
              hd', concMotionUpdate_union_of_subset hfin hdom, safe_skip hpost_sat⟩

/-! ### CSL Adequacy Theorem (Fault-Freedom Under Arbitrary Interleavings) -/

/-- Iterated separating conjunction of resource invariants `Γ r` over a finite set of unlocked
resources `R : Finset Res`. -/
def resPool (Γ : Res → Assertion σ) (R : Finset Res) : Assertion σ :=
  @Finset.fold _ _ sepConj ⟨sepConj_comm⟩ ⟨sepConj_assoc⟩ emp Γ R

omit [DecidableEq Res] in
theorem resPool_empty (Γ : Res → Assertion σ) : resPool Γ ∅ = emp := by
  simp [resPool]

theorem resPool_insert (Γ : Res → Assertion σ) {r : Res} {R : Finset Res} (hr : r ∉ R) :
    resPool Γ (insert r R) = sepConj (Γ r) (resPool Γ R) := by
  let _ : Std.Commutative (sepConj (σ := σ)) := ⟨sepConj_comm⟩
  let _ : Std.Associative (sepConj (σ := σ)) := ⟨sepConj_assoc⟩
  exact Finset.fold_insert hr

theorem resPool_erase_sepConj (Γ : Res → Assertion σ) {r : Res} {R : Finset Res} (hr : r ∈ R) :
    resPool Γ R = sepConj (Γ r) (resPool Γ (R.erase r)) := by
  have hins : insert r (R.erase r) = R := Finset.insert_erase hr
  have hnot : r ∉ R.erase r := Finset.notMem_erase r R
  rw [← hins, resPool_insert Γ hnot]
  simp [hins]

/-- **CSL Adequacy Theorem** (soundness of Concurrent Separation Logic with respect to
interleaving operational semantics): if `Γ ⊨ {P} C {Q}` and `usedResources C ⊆ AllRes`, then
from any `hLoc ⊨ P` disjoint from `hPool ⊨ ⊛_{r ∈ AllRes} Γ r`, every interleaved execution
trace `(C, hLoc ⊎ hPool, ∅) →* (C', h', L')` is **fault-free**, and upon termination
(`C' = skip`, `L' = ∅`) establishes `Q ∗ ⊛_{r ∈ AllRes} Γ r`. -/
theorem csl_adequacy {Γ : Res → Assertion σ} {AllRes : Finset Res}
    {P Q : Assertion σ} {C : ConcCmd σ Res}
    (ht : ValidCSLTriple Γ P C Q) (hused : usedResources C ⊆ AllRes)
    {hLoc hPool : SpatialHeap σ} (hp : P hLoc) (hd : heapDisjoint hLoc hPool)
    (hpool : resPool Γ AllRes hPool)
    {C' : ConcCmd σ Res} {h' : SpatialHeap σ} {L' : Finset Res}
    (hsteps : CMultiStep C (heapUnion hLoc hPool) ∅ C' h' L') :
    ¬ CFaults C' h' ∧ (C' = .skip → L' = ∅ → sepConj Q (resPool Γ AllRes) h') := by
  have haux : ∀ {C C' : ConcCmd σ Res} {h h' : SpatialHeap σ} {L L' : Finset Res},
      CMultiStep C h L C' h' L' →
      ∃ k : ℕ, ∀ {hLoc hPool : SpatialHeap σ},
        usedResources C ⊆ AllRes →
        L ⊆ AllRes →
        heapDisjoint hLoc hPool →
        h = heapUnion hLoc hPool →
        resPool Γ (AllRes \ L) hPool →
        Safe (k + 1) Γ C hLoc Q →
        ¬ CFaults C' h' ∧ (C' = .skip → L' = ∅ → sepConj Q (resPool Γ AllRes) h') := by
    intro C C' h h' L L' htr
    induction htr with
    | refl C₀ h₀ L₀ =>
        refine ⟨0, fun {hLoc₀ hPool₀} _ _ hd₀ heq₀ hpool₀ hsafe₀ ↦ ?_⟩
        subst heq₀
        refine ⟨hsafe₀.2.1 hPool₀ hd₀, fun hc hL ↦ ?_⟩
        rw [hL, Finset.sdiff_empty] at hpool₀
        exact (sepConj_iff Q (resPool Γ AllRes) _).mpr
          ⟨hLoc₀, hPool₀, hd₀, rfl, hsafe₀.1 hc, hpool₀⟩
    | step h1 h2 ih =>
        rename_i C₁ C₂ C₃ h₁ h₂ h₃ L₁ L₂ L₃
        obtain ⟨k, hk⟩ := ih
        refine ⟨k + 1, fun {hLoc₁ hPool₁} hused₁ hLsub hd₁ heq₁ hpool₁ hsafe₁ ↦ ?_⟩
        subst heq₁
        have hused₂ : usedResources C₂ ⊆ AllRes :=
          Finset.Subset.trans (cstep_usedResources_subset h1) hused₁
        rcases hsafe₁.2.2 hPool₁ L₁ C₂ h₂ L₂ hd₁ h1 with
          ⟨hL, h1', hd', hh₂, hs₂⟩ |
          ⟨r, hnr, hL, hh₂, hacq⟩ |
          ⟨r, hrL, hL, hh₂, h1', hR, hd1R, heq1, hΓR, hs₂⟩
        · rw [← hL] at hLsub hpool₁
          exact hk hused₂ hLsub hd' hh₂ hpool₁ hs₂
        · have hr_all : r ∈ AllRes := hused₁ (cstep_acquire_mem_usedResources h1 hnr hL)
          have hr_free : r ∈ AllRes \ L₁ := Finset.mem_sdiff.mpr ⟨hr_all, hnr⟩
          rw [resPool_erase_sepConj Γ hr_free, sepConj_iff] at hpool₁
          rcases hpool₁ with ⟨hR, hPool', hdRP, rfl, hΓR, hpool'⟩
          rw [heapDisjoint_union_right] at hd₁
          have hL2sub : L₂ ⊆ AllRes := by rw [hL]; exact Finset.insert_subset hr_all hLsub
          have hsdiff : (AllRes \ L₁).erase r = AllRes \ L₂ := by
            rw [hL]; ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
          rw [hsdiff] at hpool'
          exact hk hused₂ hL2sub (heapDisjoint_union_left.mpr ⟨hd₁.2, hdRP⟩)
            (by rw [hh₂, heapUnion_assoc]) hpool' (hacq hR hd₁.1 hΓR)
        · subst heq1
          rw [heapDisjoint_union_left] at hd₁
          have hL2sub : L₂ ⊆ AllRes := by
            rw [hL]; exact Finset.Subset.trans (Finset.erase_subset r L₁) hLsub
          have hr_all : r ∈ AllRes := hLsub hrL
          have hr_not : r ∉ AllRes \ L₁ := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hrL
          have hsdiff : insert r (AllRes \ L₁) = AllRes \ L₂ := by
            rw [hL]; ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨ha, hnl⟩)
              · exact ⟨hr_all, fun h' ↦ h'.1 rfl⟩
              · exact ⟨ha, fun h' ↦ hnl h'.2⟩
            · rintro ⟨ha, hn⟩
              by_cases hxr : x = r
              · exact Or.inl hxr
              · exact Or.inr ⟨ha, fun hxl ↦ hn ⟨hxr, hxl⟩⟩
          have hpool₂ : resPool Γ (AllRes \ L₂) (heapUnion hR hPool₁) := by
            rw [← hsdiff, resPool_insert Γ hr_not]
            exact (sepConj_iff (Γ r) (resPool Γ (AllRes \ L₁)) _).mpr
              ⟨hR, hPool₁, hd₁.2, rfl, hΓR, hpool₁⟩
          exact hk hused₂ hL2sub (heapDisjoint_union_right.mpr ⟨hd1R, hd₁.1⟩)
            (by rw [hh₂, heapUnion_assoc]) hpool₂ hs₂
  obtain ⟨k, hk⟩ := haux hsteps
  exact hk hused (Finset.empty_subset AllRes) hd rfl (by simpa using hpool) (ht (k + 1) hLoc hp)

end CSLCore

/-! ### Section 8.4 Scenario C: Multi-Tool Concurrent Execution & Sequential Hand-off -/

/-- Shared resource identifier for Scenario C (`resource Res_handoff in V_shared`,
`main.tex:988`). -/
inductive ScenarioCRes : Type
  | resHandoff
  deriving DecidableEq, Repr

/-- Tool A local workspace `V_localA = {10, …, 28} × {10} × {0}` (Section 8.4, `main.tex:982`),
contiguous with the hand-off zone `V_shared = {29, 30} × {10} × {0}` along `Y = 10, Z = 0`. -/
def scenarioCVLocalA : Finset Voxel :=
  (Finset.Icc (10 : ℤ) 28).image (fun x ↦ (x, 10, 0))

/-- Tool B local workspace `V_localB = {50, 51, 52} × {50} × {0}` (Section 8.4, `main.tex:982`). -/
def scenarioCVLocalB : Finset Voxel := {(50, 50, 0), (51, 50, 0), (52, 50, 0)}

/-- Shared hand-off zone `V_shared = {29, 30} × {10} × {0}` (Section 8.4, `main.tex:983`). -/
def scenarioCVShared : Finset Voxel := {(29, 10, 0), (30, 10, 0)}

/-- Resource invariant `RI ≜ ℛ(V_shared, Empty)` (`main.tex:991`). -/
def scenarioCEnv : ScenarioCRes → Assertion DualStatus
  | .resHandoff => region scenarioCVShared .empty

/-- Phase 1 precondition `P_A` (`main.tex:1003`): Tool A at `(10, 10, 0)` with local empty space
`V_localA \ {(10, 10, 0)}`. -/
def scenarioCPA : Assertion DualStatus :=
  sepConj (region {(10, 10, 0)} .toolA) (region (scenarioCVLocalA \ {(10, 10, 0)}) .empty)

/-- Phase 1 precondition `P_B` (`main.tex:1006`): Tool B at `(50, 50, 0)` with local empty space
`V_localB \ {(50, 50, 0)}`. -/
def scenarioCPB : Assertion DualStatus :=
  sepConj (region {(50, 50, 0)} .toolB) (region (scenarioCVLocalB \ {(50, 50, 0)}) .empty)

/-- Phase 1 postcondition `Q_A`: Tool A moved to `(12, 10, 0)` inside `V_localA`. -/
def scenarioCQA : Assertion DualStatus :=
  sepConj (region {(12, 10, 0)} .toolA) (region (scenarioCVLocalA \ {(12, 10, 0)}) .empty)

/-- Phase 1 postcondition `Q_B`: Tool B moved to `(52, 50, 0)` inside `V_localB`. -/
def scenarioCQB : Assertion DualStatus :=
  sepConj (region {(52, 50, 0)} .toolB) (region (scenarioCVLocalB \ {(52, 50, 0)}) .empty)

/-- Thread A Phase 1 local operation (`main.tex:997`), using `pathLin`. -/
def scenarioCThreadA1 : ConcCmd DualStatus ScenarioCRes :=
  .g01 .toolA .stock .empty {(10, 10, 0)} {(12, 10, 0)} (pathLin (10, 10, 0) (12, 10, 0))

/-- Thread B Phase 1 local operation (`main.tex:998`), using `pathLin`. -/
def scenarioCThreadB1 : ConcCmd DualStatus ScenarioCRes :=
  .g01 .toolB .stock .empty {(50, 50, 0)} {(52, 50, 0)} (pathLin (50, 50, 0) (52, 50, 0))

/-- Thread A Phase 2 entry into `V_shared` (`G01 X30`, `main.tex:1016`), using the full
linear Bresenham trajectory `pathLin (12, 10, 0) (30, 10, 0)`. -/
def scenarioCEnter : ConcCmd DualStatus ScenarioCRes :=
  .g01 .toolA .stock .empty {(12, 10, 0)} {(30, 10, 0)} (pathLin (12, 10, 0) (30, 10, 0))

/-- Thread A Phase 2 retraction out of `V_shared` back to `(10, 10, 0)` (`G00 X10`,
`main.tex:1017`), using the full bounding-box trajectory `pathBox (30, 10, 0) (10, 10, 0)`. -/
def scenarioCRetract : ConcCmd DualStatus ScenarioCRes :=
  .g00 .toolA .empty {(30, 10, 0)} {(10, 10, 0)} (pathBox (30, 10, 0) (10, 10, 0))

private lemma pathLin_scenarioCA1 :
    pathLin (10, 10, 0) (12, 10, 0) = {(10, 10, 0), (11, 10, 0), (12, 10, 0)} := by
  rw [pathLin_xAxis (by omega)]
  decide

private lemma pathLin_scenarioCB1 :
    pathLin (50, 50, 0) (52, 50, 0) = scenarioCVLocalB := by
  rw [pathLin_xAxis (by omega)]
  decide

private lemma pathLin_scenarioCEnter :
    pathLin (12, 10, 0) (30, 10, 0) = (Finset.Icc (12 : ℤ) 30).image (fun x ↦ (x, 10, 0)) :=
  pathLin_xAxis (by omega)

private lemma pathBox_scenarioCRetract :
    pathBox (30, 10, 0) (10, 10, 0) = scenarioCVLocalA ∪ scenarioCVShared := by
  ext ⟨x, y, z⟩
  simp only [mem_pathBox_coord_iff, scenarioCVLocalA, scenarioCVShared, Finset.mem_union,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
    have hy : y = 10 := by omega
    have hz : z = 0 := by omega
    subst hy; subst hz
    by_cases hx : x ≤ 28
    · left; exact ⟨x, Finset.mem_Icc.mpr ⟨by omega, hx⟩, rfl, rfl, rfl⟩
    · right; omega
  · rintro (⟨a, ha, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [Finset.mem_Icc] at ha; omega
    · omega
    · omega

/-- **Scenario C, Phase 1: Disjoint Parallel Concurrency** (Section 8.4.2, `main.tex:994-1009`):
`{P_A ∗ P_B} C_A ∥ C_B {Q_A ∗ Q_B}` proved via the Parallel Composition Rule Eq. (15). -/
theorem scenarioC_phase1_parallel :
    ValidCSLTriple scenarioCEnv
      (sepConj scenarioCPA scenarioCPB)
      (.par scenarioCThreadA1 scenarioCThreadB1)
      (sepConj scenarioCQA scenarioCQB) := by
  have hA : ValidCSLTriple scenarioCEnv scenarioCPA scenarioCThreadA1 scenarioCQA := by
    let pA : Finset Voxel := {(10, 10, 0), (11, 10, 0), (12, 10, 0)}
    let remA : Finset Voxel := scenarioCVLocalA \ pA
    have hdisjA1 : Disjoint (pA \ {(10, 10, 0)}) remA := by decide
    have hdisjA2 : Disjoint (pA \ {(12, 10, 0)}) remA := by decide
    have h1 := csl_g01_rule scenarioCEnv DualStatus.toolA DualStatus.stock DualStatus.empty
      (vStart := {(10, 10, 0)}) (vFinal := {(12, 10, 0)}) (vPath := pA)
      (cStock := ∅) (cEmpty := pA \ {(10, 10, 0)})
      (by decide) (by decide) (by decide)
    have h1f := csl_frame (R := region remA DualStatus.empty) h1
    have hpre : entails scenarioCPA
        (sepConj
          (sepConj (sepConj (region {(10, 10, 0)} DualStatus.toolA) (region ∅ DualStatus.stock))
            (region (pA \ {(10, 10, 0)}) DualStatus.empty))
          (region remA DualStatus.empty)) := by
      have hsplit : scenarioCVLocalA \ {(10, 10, 0)} = (pA \ {(10, 10, 0)}) ∪ remA := by decide
      rw [scenarioCPA, hsplit, region_union_of_disjoint hdisjA1, region_empty, sepConj_emp,
        ← sepConj_assoc]
      exact entails_refl _
    have hpost : entails
        (sepConj
          (sepConj (sepConj (region {(12, 10, 0)} DualStatus.toolA)
            (region (∅ \ pA) DualStatus.stock))
            (region (((pA \ {(10, 10, 0)}) \ {(12, 10, 0)}) ∪
              (pA \ {(12, 10, 0)})) DualStatus.empty))
          (region remA DualStatus.empty))
        scenarioCQA := by
      have hset1 : ((pA \ {(10, 10, 0)}) \ {(12, 10, 0)}) ∪ (pA \ {(12, 10, 0)}) =
          pA \ {(12, 10, 0)} := by decide
      have hset2 : (pA \ {(12, 10, 0)}) ∪ remA = scenarioCVLocalA \ {(12, 10, 0)} := by decide
      rw [Finset.empty_sdiff, region_empty, sepConj_emp, hset1, sepConj_assoc,
        ← region_union_of_disjoint hdisjA2, hset2]
      exact entails_refl _
    simpa only [scenarioCThreadA1, pathLin_scenarioCA1] using csl_consequence hpre h1f hpost
  have hB : ValidCSLTriple scenarioCEnv scenarioCPB scenarioCThreadB1 scenarioCQB := by
    have h1 := csl_g01_rule scenarioCEnv DualStatus.toolB DualStatus.stock DualStatus.empty
      (vStart := {(50, 50, 0)}) (vFinal := {(52, 50, 0)}) (vPath := scenarioCVLocalB)
      (cStock := ∅) (cEmpty := scenarioCVLocalB \ {(50, 50, 0)})
      (by decide) (by decide) (by decide)
    have hpre : entails scenarioCPB
        (sepConj (sepConj (region {(50, 50, 0)} DualStatus.toolB) (region ∅ DualStatus.stock))
          (region (scenarioCVLocalB \ {(50, 50, 0)}) DualStatus.empty)) := by
      simp [scenarioCPB, region_empty, sepConj_emp, entails_refl]
    have hpost : entails
        (sepConj (sepConj (region {(52, 50, 0)} DualStatus.toolB)
          (region (∅ \ scenarioCVLocalB) DualStatus.stock))
          (region (((scenarioCVLocalB \ {(50, 50, 0)}) \ {(52, 50, 0)}) ∪
            (scenarioCVLocalB \ {(52, 50, 0)})) DualStatus.empty))
        scenarioCQB := by
      have hset : ((scenarioCVLocalB \ {(50, 50, 0)}) \ {(52, 50, 0)}) ∪
          (scenarioCVLocalB \ {(52, 50, 0)}) = scenarioCVLocalB \ {(52, 50, 0)} := by decide
      rw [Finset.empty_sdiff, region_empty, sepConj_emp, hset]
      exact entails_refl _
    simpa only [scenarioCThreadB1, pathLin_scenarioCB1] using csl_consequence hpre h1 hpost
  exact csl_par hA hB

/-- **Scenario C, Phase 2: Sequential Hand-off via Critical Regions**
(Section 8.4.3, `main.tex:1011-1035`):
`{Q_A} with Res_handoff do (C_enter ; C_retract) {P_A}` proved via the CCR Rule Eq. (16),
restoring the Resource Invariant `RI = ℛ(V_shared, Empty)` upon exit (`main.tex:1033`). -/
theorem scenarioC_phase2_handoff :
    ValidCSLTriple scenarioCEnv
      scenarioCQA
      (.withRes .resHandoff (.seq scenarioCEnter scenarioCRetract))
      scenarioCPA := by
  apply csl_withRes
  let vEnter : Finset Voxel := (Finset.Icc (12 : ℤ) 30).image (fun x ↦ (x, 10, 0))
  let vFrame : Finset Voxel := {(10, 10, 0), (11, 10, 0)}
  have hmid_disj : Disjoint (scenarioCVLocalA \ {(12, 10, 0)}) scenarioCVShared := by decide
  have hdisj_pre_frame : Disjoint (vEnter \ {(12, 10, 0)}) vFrame := by decide
  have hdisj_post_frame : Disjoint (vEnter \ {(30, 10, 0)}) vFrame := by decide
  have henter_raw := csl_g01_rule scenarioCEnv DualStatus.toolA DualStatus.stock DualStatus.empty
    (vStart := {(12, 10, 0)}) (vFinal := {(30, 10, 0)})
    (vPath := vEnter)
    (cStock := ∅) (cEmpty := vEnter \ {(12, 10, 0)})
    (by decide) (by decide) (by decide)
  have henter_framed := csl_frame (R := region vFrame DualStatus.empty) henter_raw
  have hpre_ent : entails (sepConj scenarioCQA (scenarioCEnv .resHandoff))
      (sepConj
        (sepConj (sepConj (region {(12, 10, 0)} DualStatus.toolA) (region ∅ DualStatus.stock))
          (region (vEnter \ {(12, 10, 0)}) DualStatus.empty))
        (region vFrame DualStatus.empty)) := by
    have hset : (scenarioCVLocalA \ {(12, 10, 0)}) ∪ scenarioCVShared =
        (vEnter \ {(12, 10, 0)}) ∪ vFrame := by decide
    rw [scenarioCQA, scenarioCEnv, sepConj_assoc, ← region_union_of_disjoint hmid_disj,
      hset, region_union_of_disjoint hdisj_pre_frame, region_empty, sepConj_emp, ← sepConj_assoc]
    exact entails_refl _
  have henter_eq :
      ((vEnter \ {(12, 10, 0)}) \ {(30, 10, 0)}) ∪ (vEnter \ {(30, 10, 0)}) =
        vEnter \ {(30, 10, 0)} := by decide
  have henter_eq2 :
      (vEnter \ {(30, 10, 0)}) ∪ vFrame =
        (scenarioCVLocalA ∪ scenarioCVShared) \ {(30, 10, 0)} := by decide
  have henter : ValidCSLTriple scenarioCEnv
      (sepConj scenarioCQA (scenarioCEnv .resHandoff))
      scenarioCEnter
      (sepConj (region {(30, 10, 0)} DualStatus.toolA)
        (region ((scenarioCVLocalA ∪ scenarioCVShared) \ {(30, 10, 0)}) DualStatus.empty)) := by
    have h1 := csl_consequence hpre_ent henter_framed (by
      rw [Finset.empty_sdiff, region_empty, sepConj_emp, henter_eq, sepConj_assoc,
        ← region_union_of_disjoint hdisj_post_frame, henter_eq2]
      exact entails_refl _)
    simpa only [scenarioCEnter, pathLin_scenarioCEnter] using h1
  have hretract_loc := csl_g00_rule scenarioCEnv DualStatus.toolA DualStatus.empty
    (vStart := {(30, 10, 0)}) (vFinal := {(10, 10, 0)})
    (vPath := scenarioCVLocalA ∪ scenarioCVShared)
    (by decide) (by decide)
  have hretract : ValidCSLTriple scenarioCEnv
      (sepConj (region {(30, 10, 0)} DualStatus.toolA)
        (region ((scenarioCVLocalA ∪ scenarioCVShared) \ {(30, 10, 0)}) DualStatus.empty))
      scenarioCRetract
      (sepConj (region {(10, 10, 0)} DualStatus.toolA)
        (region ((scenarioCVLocalA ∪ scenarioCVShared) \ {(10, 10, 0)}) DualStatus.empty)) := by
    simpa only [scenarioCRetract, pathBox_scenarioCRetract] using hretract_loc
  have hdisj_out : Disjoint (scenarioCVLocalA \ {(10, 10, 0)}) scenarioCVShared := by decide
  have hpost_ent : entails
      (sepConj (region {(10, 10, 0)} DualStatus.toolA)
        (region ((scenarioCVLocalA ∪ scenarioCVShared) \ {(10, 10, 0)}) DualStatus.empty))
      (sepConj scenarioCPA (scenarioCEnv .resHandoff)) := by
    have hsh : (scenarioCVLocalA ∪ scenarioCVShared) \ {(10, 10, 0)} =
        (scenarioCVLocalA \ {(10, 10, 0)}) ∪ scenarioCVShared := by decide
    rw [hsh, region_union_of_disjoint hdisj_out, ← sepConj_assoc]
    exact entails_refl _
  exact csl_seq henter (csl_consequence (entails_refl _) hretract hpost_ent)

/-- Joint non-vacuity and full interleaving fault-freedom of Scenario C (Phase 1 parallel
execution followed by Phase 2 shared-resource hand-off): concrete disjoint sub-heaps inhabit
`P_A ∗ P_B` and `RI`, and every interleaved execution trace is fault-free by `csl_adequacy`. -/
theorem scenarioC_nonvacuous_and_adequate :
    ∃ hLoc hPool : SpatialHeap DualStatus,
      sepConj scenarioCPA scenarioCPB hLoc ∧
      heapDisjoint hLoc hPool ∧
      resPool scenarioCEnv {.resHandoff} hPool ∧
      ∀ C' h' L',
        CMultiStep
          (.seq (.par scenarioCThreadA1 scenarioCThreadB1)
            (.par (.withRes .resHandoff (.seq scenarioCEnter scenarioCRetract)) .skip))
          (heapUnion hLoc hPool) ∅ C' h' L' →
        ¬ CFaults C' h' ∧
          (C' = .skip → L' = ∅ →
            sepConj (sepConj scenarioCPA scenarioCQB) (resPool scenarioCEnv {.resHandoff}) h') := by
  let hA := heapUnion (mkRegionHeap {(10, 10, 0)} DualStatus.toolA)
    (mkRegionHeap (scenarioCVLocalA \ {(10, 10, 0)}) DualStatus.empty)
  let hB := heapUnion (mkRegionHeap {(50, 50, 0)} DualStatus.toolB)
    (mkRegionHeap (scenarioCVLocalB \ {(50, 50, 0)}) DualStatus.empty)
  let hLoc := heapUnion hA hB
  let hPool := mkRegionHeap scenarioCVShared DualStatus.empty
  have hPA : scenarioCPA hA := by
    refine (sepConj_iff _ _ _).mpr ⟨_, _, ?_, rfl,
      mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩
    rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide
  have hPB : scenarioCPB hB := by
    refine (sepConj_iff _ _ _).mpr ⟨_, _, ?_, rfl,
      mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩
    rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide
  have hdAB : heapDisjoint hA hB := by
    rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
      keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]
    decide
  have hLoc_sat : sepConj scenarioCPA scenarioCPB hLoc :=
    (sepConj_iff _ _ _).mpr ⟨hA, hB, hdAB, rfl, hPA, hPB⟩
  have hdLP : heapDisjoint hLoc hPool := by
    rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
      keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]
    decide
  have hPool_sat : resPool scenarioCEnv {.resHandoff} hPool := by
    have h1 : resPool scenarioCEnv {.resHandoff} = scenarioCEnv .resHandoff := by
      have hins : ({.resHandoff} : Finset ScenarioCRes) = insert .resHandoff ∅ := rfl
      rw [hins, resPool_insert _ (Finset.notMem_empty _), resPool_empty, sepConj_emp]
    rw [h1, scenarioCEnv]
    exact mkRegionHeap_satisfies_region _ _
  have hphase2_par : ValidCSLTriple scenarioCEnv
      (sepConj scenarioCQA scenarioCQB)
      (.par (.withRes .resHandoff (.seq scenarioCEnter scenarioCRetract)) .skip)
      (sepConj scenarioCPA scenarioCQB) :=
    csl_par scenarioC_phase2_handoff (fun _ _ hq ↦ safe_skip hq)
  have hfull : ValidCSLTriple scenarioCEnv
      (sepConj scenarioCPA scenarioCPB)
      (.seq (.par scenarioCThreadA1 scenarioCThreadB1)
        (.par (.withRes .resHandoff (.seq scenarioCEnter scenarioCRetract)) .skip))
      (sepConj scenarioCPA scenarioCQB) :=
    csl_seq scenarioC_phase1_parallel hphase2_par
  have hused : usedResources
      (.seq (.par scenarioCThreadA1 scenarioCThreadB1)
        (.par (.withRes .resHandoff (.seq scenarioCEnter scenarioCRetract)) .skip)) ⊆
      ({.resHandoff} : Finset ScenarioCRes) := by
    simp [usedResources, scenarioCThreadA1, scenarioCThreadB1, scenarioCEnter, scenarioCRetract]
  exact ⟨hLoc, hPool, hLoc_sat, hdLP, hPool_sat, fun C' h' L' htr ↦
    csl_adequacy hfull hused hLoc_sat hdLP hPool_sat htr⟩

attribute [nolint defsWithUnderscore]
  concMotionUpdate ConcG00Safe ConcG01Safe usedResources Safe ValidCSLTriple resPool
  instReprScenarioCRes instReprScenarioCRes.repr instDecidableEqScenarioCRes scenarioCVLocalA
  scenarioCVLocalB scenarioCVShared scenarioCEnv scenarioCPA scenarioCPB scenarioCQA scenarioCQB
  scenarioCThreadA1 scenarioCThreadB1 scenarioCEnter scenarioCRetract

end Papers.arxiv_2605_10437
