module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek Prateek, Giuseppe Capobianco, Kai
   Partmann, Kerstin Weinberg, Michael Ortiz, Sigrid Leyendecker, "A variational framework for
   bond-based peridynamics with spatially varying horizons and its asynchronous time
   integration", arXiv:2608.23121 (v2), https://arxiv.org/abs/2608.23121. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23121.Defs
public import Papers.arxiv_2608_23121.DiscreteMechanics

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous Variational Integrators for Dual-Horizon Bond-Based Peridynamics

Formalization of Section 4.2 and Section 4.2.1 (`\label{sec:async_velocity_verlet}`,
Eqs. (42)–(49), Algorithm 1, and Figure 7) of Prateek et al. (`arXiv:2608.23121v2`):
1. Asynchronous time grids `AsyncTimeGrid`, active potential sets $\mathcal{K}(k)$, local index
   map $\mathcal{J}(k, i)$, active family $\mathcal{A}(k, i)$, active dual family
   $\mathcal{A}'(k, i)$, duality swap, and the Figure 7 two-potential grid witness.
2. Asynchronous Velocity–Verlet (AVV): global trapezoidal action (Eqs. (45)–(46)) decomposition
   into stepwise discrete Lagrangians (Eq. (49)), equivalence (`↔`) between forced discrete
   Euler–Lagrange equations and the AVV scheme (Eq. (48)), exact discrete linear and 3D angular
   momentum conservation, and synchronous Velocity–Verlet reduction.

Asynchronous Symplectic Euler (Section 4.2.2) and priority-queue impulse accumulation for
Algorithms 1–2 are formalized in `Papers.«arxiv-2608.23121».AsynchronousStepEuler`.

Checked under standard Lean axioms.

## Source correspondence
- `chapter/vi_section.tex`
  (`\label{sec:async_velocity_verlet}`): Equations (42)–(49), Algorithm 1, and Figure 7.
-/

public section

namespace Papers.arxiv_2608_23121

open scoped BigOperators

/-! ### 1. Asynchronous Time Grids, Active Sets, and Index Map -/

section AsyncGrids

/-- An asynchronous time grid over a finite set of potentials `ι` with `M + 1` strictly increasing
global time nodes $\theta^0 < \theta^1 < \dots < \theta^M$ formed as the union of local time
grids $\mathcal{T}_i = \{ t_i^0, \dots, t_i^{M_i} \}$ sharing initial and terminal times. -/
structure AsyncTimeGrid (ι : Type*) [Fintype ι] (M : ℕ) where
  /-- Strictly increasing global time nodes $\theta^0, \dots, \theta^M$. -/
  theta : Fin (M + 1) → ℝ
  /-- Number of local subintervals $M_i$ for each potential `i`. -/
  M_loc : ι → ℕ
  /-- Strictly increasing embedding of local time index $\tau$ into global index $k$. -/
  localToGlobal : ∀ i : ι, Fin (M_loc i + 1) → Fin (M + 1)
  /-- Global time nodes are strictly increasing. -/
  strictMono_theta : StrictMono theta
  /-- Local time nodes are strictly increasing in the global index. -/
  strictMono_local : ∀ i : ι, StrictMono (localToGlobal i)
  /-- Every local time grid starts at global node `0`. -/
  local_zero : ∀ i : ι, localToGlobal i 0 = 0
  /-- Every local time grid ends at global node `M`. -/
  local_last : ∀ i : ι, localToGlobal i (Fin.last (M_loc i)) = Fin.last M
  /-- Every global time node belongs to at least one local time grid. -/
  union_cover : ∀ k : Fin (M + 1), ∃ i : ι, ∃ τ : Fin (M_loc i + 1), localToGlobal i τ = k

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- Global time step $\Delta\theta_k = \theta^{k+1} - \theta^k$. -/
def AsyncTimeGrid.globalStep (g : AsyncTimeGrid ι M) (k : Fin M) : ℝ :=
  g.theta k.succ - g.theta k.castSucc

lemma AsyncTimeGrid.globalStep_def (g : AsyncTimeGrid ι M) (k : Fin M) :
    g.globalStep k = g.theta k.succ - g.theta k.castSucc := by
  unfold AsyncTimeGrid.globalStep; rfl

theorem AsyncTimeGrid.globalStep_pos (g : AsyncTimeGrid ι M) (k : Fin M) :
    0 < g.globalStep k :=
  sub_pos.mpr (g.strictMono_theta (Fin.castSucc_lt_succ (i := k)))

theorem AsyncTimeGrid.globalStep_ne_zero (g : AsyncTimeGrid ι M) (k : Fin M) :
    g.globalStep k ≠ 0 :=
  (g.globalStep_pos k).ne'

/-- Local update time $t_i^\tau = \theta^{\mathrm{localToGlobal}(i, \tau)}$. -/
def AsyncTimeGrid.localTime (g : AsyncTimeGrid ι M) (i : ι) (τ : Fin (g.M_loc i + 1)) : ℝ :=
  g.theta (g.localToGlobal i τ)

lemma AsyncTimeGrid.localTime_def (g : AsyncTimeGrid ι M) (i : ι) (τ : Fin (g.M_loc i + 1)) :
    g.localTime i τ = g.theta (g.localToGlobal i τ) := by
  unfold AsyncTimeGrid.localTime; rfl

/-- Local time step $\Delta t_i^\tau = t_i^{\tau+1} - t_i^\tau$. -/
def AsyncTimeGrid.localStep (g : AsyncTimeGrid ι M) (i : ι) (τ : Fin (g.M_loc i)) : ℝ :=
  g.localTime i τ.succ - g.localTime i τ.castSucc

lemma AsyncTimeGrid.localStep_def (g : AsyncTimeGrid ι M) (i : ι) (τ : Fin (g.M_loc i)) :
    g.localStep i τ = g.localTime i τ.succ - g.localTime i τ.castSucc := by
  unfold AsyncTimeGrid.localStep; rfl

theorem AsyncTimeGrid.localStep_pos (g : AsyncTimeGrid ι M) (i : ι) (τ : Fin (g.M_loc i)) :
    0 < g.localStep i τ :=
  sub_pos.mpr (g.strictMono_theta (g.strictMono_local i (Fin.castSucc_lt_succ (i := τ))))

/-- Active potential set $\mathcal{K}(k) = \{ i \mid \exists \tau, t_i^\tau = \theta^k \}$ at
global time node `k` (Equation (43)). -/
noncomputable def activePotentials (g : AsyncTimeGrid ι M) (k : Fin (M + 1)) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ τ : Fin (g.M_loc i + 1), g.localToGlobal i τ = k

@[simp, grind =]
lemma mem_activePotentials_iff {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι} :
    i ∈ activePotentials g k ↔ ∃ τ : Fin (g.M_loc i + 1), g.localToGlobal i τ = k := by
  classical
  unfold activePotentials
  simp

theorem zero_mem_activePotentials (g : AsyncTimeGrid ι M) (i : ι) :
    i ∈ activePotentials g 0 :=
  mem_activePotentials_iff.mpr ⟨0, g.local_zero i⟩

theorem last_mem_activePotentials (g : AsyncTimeGrid ι M) (i : ι) :
    i ∈ activePotentials g (Fin.last M) :=
  mem_activePotentials_iff.mpr ⟨Fin.last (g.M_loc i), g.local_last i⟩

/-- Local time index map $\mathcal{J}(k, i)$ returning the unique local index $\tau$ with
$t_i^\tau = \theta^k$ when $i \in \mathcal{K}(k)$, and `0` otherwise. -/
noncomputable def localIndex (g : AsyncTimeGrid ι M) (k : Fin (M + 1)) (i : ι) : ℕ := by
  classical
  exact ∑ τ : Fin (g.M_loc i + 1), if g.localToGlobal i τ = k then τ.1 else 0

theorem localIndex_eq_of_eq {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι}
    {τ : Fin (g.M_loc i + 1)} (h : g.localToGlobal i τ = k) :
    localIndex g k i = τ.1 := by
  classical
  unfold localIndex
  rw [Finset.sum_eq_single τ]
  · simp [h]
  · intro τ' _ hne
    have hneq : g.localToGlobal i τ' ≠ k := fun h' ↦
      hne ((g.strictMono_local i).injective (h'.trans h.symm))
    simp [hneq]
  · intro hnot; exact absurd (Finset.mem_univ τ) hnot

theorem localIndex_lt {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι}
    (hk : i ∈ activePotentials g k) : localIndex g k i < g.M_loc i + 1 := by
  obtain ⟨τ, hτ⟩ := mem_activePotentials_iff.mp hk
  rw [localIndex_eq_of_eq hτ]
  exact τ.2

theorem localToGlobal_localIndex {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι}
    (hk : i ∈ activePotentials g k) :
    g.localToGlobal i ⟨localIndex g k i, localIndex_lt hk⟩ = k := by
  obtain ⟨τ, hτ⟩ := mem_activePotentials_iff.mp hk
  have hidx : (⟨localIndex g k i, localIndex_lt hk⟩ : Fin (g.M_loc i + 1)) = τ :=
    Fin.ext (localIndex_eq_of_eq hτ)
  rw [hidx, hτ]

theorem localIndex_lt_M_loc_of_lt_last {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι}
    (hk : i ∈ activePotentials g k) (hkM : k.1 < M) :
    localIndex g k i < g.M_loc i := by
  have hle : localIndex g k i ≤ g.M_loc i := Nat.lt_succ_iff.mp (localIndex_lt hk)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfin : (⟨localIndex g k i, localIndex_lt hk⟩ : Fin (g.M_loc i + 1)) =
      Fin.last (g.M_loc i) := Fin.ext heq
  have hgl := localToGlobal_localIndex hk
  rw [hfin, g.local_last] at hgl
  have := congrArg Fin.val hgl
  simp at this
  omega

theorem zero_lt_localIndex_of_zero_lt {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι}
    (hk : i ∈ activePotentials g k) (hk0 : 0 < k.1) :
    0 < localIndex g k i := by
  refine Nat.pos_of_ne_zero fun heq ↦ ?_
  have hfin : (⟨localIndex g k i, localIndex_lt hk⟩ : Fin (g.M_loc i + 1)) = 0 := Fin.ext heq
  have hgl := localToGlobal_localIndex hk
  rw [hfin, g.local_zero] at hgl
  have := congrArg Fin.val hgl
  simp at this
  omega

/-- Forward local interval duration $t_i^{\mathcal{J}(k, i)+1} - t_i^{\mathcal{J}(k, i)}$ for
$i \in \mathcal{K}(k)$ with $k < M$, and `0` otherwise. -/
noncomputable def forwardLocalStep (g : AsyncTimeGrid ι M) (k : Fin (M + 1)) (i : ι) : ℝ := by
  classical
  exact if _hk : i ∈ activePotentials g k then
    if hτ : localIndex g k i < g.M_loc i then
      g.localStep i ⟨localIndex g k i, hτ⟩
    else 0
  else 0

theorem forwardLocalStep_eq_of_eq {g : AsyncTimeGrid ι M} {i : ι}
    (τ : Fin (g.M_loc i)) :
    forwardLocalStep g (g.localToGlobal i τ.castSucc) i = g.localStep i τ := by
  have hk : i ∈ activePotentials g (g.localToGlobal i τ.castSucc) :=
    mem_activePotentials_iff.mpr ⟨τ.castSucc, rfl⟩
  have hidx : localIndex g (g.localToGlobal i τ.castSucc) i = τ.1 :=
    localIndex_eq_of_eq rfl
  unfold forwardLocalStep
  split_ifs with h1
  · congr 1; exact Fin.ext hidx
  · exact absurd (hidx ▸ τ.2) h1

theorem forwardLocalStep_eq_zero_of_notMem {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι}
    (hk : i ∉ activePotentials g k) : forwardLocalStep g k i = 0 := by
  unfold forwardLocalStep; exact dite_eq_right fun h ↦ absurd h hk

/-- Backward local interval duration $t_i^{\mathcal{J}(k, i)} - t_i^{\mathcal{J}(k, i)-1}$ for
$i \in \mathcal{K}(k)$ with $0 < k$, and `0` otherwise. -/
noncomputable def backwardLocalStep (g : AsyncTimeGrid ι M) (k : Fin (M + 1)) (i : ι) : ℝ := by
  classical
  exact if hk : i ∈ activePotentials g k then
    if hτ : 0 < localIndex g k i then
      g.localStep i ⟨localIndex g k i - 1, by
        have := localIndex_lt hk; omega⟩
    else 0
  else 0

theorem backwardLocalStep_eq_of_eq {g : AsyncTimeGrid ι M} {i : ι}
    (τ : Fin (g.M_loc i)) :
    backwardLocalStep g (g.localToGlobal i τ.succ) i = g.localStep i τ := by
  have hk : i ∈ activePotentials g (g.localToGlobal i τ.succ) :=
    mem_activePotentials_iff.mpr ⟨τ.succ, rfl⟩
  have hidx : localIndex g (g.localToGlobal i τ.succ) i = τ.1 + 1 :=
    localIndex_eq_of_eq rfl
  unfold backwardLocalStep
  split_ifs with h1
  · congr 1; exact Fin.ext (by simp [hidx])
  · omega

theorem backwardLocalStep_eq_zero_of_notMem {g : AsyncTimeGrid ι M} {k : Fin (M + 1)} {i : ι}
    (hk : i ∉ activePotentials g k) : backwardLocalStep g k i = 0 := by
  unfold backwardLocalStep; exact dite_eq_right fun h ↦ absurd h hk

/-- Reindexing identity from local subintervals $\tau \in \{0, \dots, M_i - 1\}$ to active global
left endpoints $k \in \{0, \dots, M - 1\}$. -/
theorem sum_localStep_mul_left_eq_sum_forward (g : AsyncTimeGrid ι M) (i : ι)
    (w : Fin (g.M_loc i + 1) → ℝ)
    [DecidablePred fun k : Fin M ↦ i ∈ activePotentials g k.castSucc] :
    (∑ τ : Fin (g.M_loc i), g.localStep i τ * w τ.castSucc) =
      ∑ k : Fin M,
        if hk : i ∈ activePotentials g k.castSucc then
          forwardLocalStep g k.castSucc i *
            w ⟨localIndex g k.castSucc i, localIndex_lt hk⟩
        else 0 := by
  classical
  have hrhs : (∑ k : Fin M,
      if hk : i ∈ activePotentials g k.castSucc then
        forwardLocalStep g k.castSucc i *
          w ⟨localIndex g k.castSucc i, localIndex_lt hk⟩
      else 0) =
    ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ i ∈ activePotentials g k.castSucc),
      if hk : i ∈ activePotentials g k.castSucc then
        forwardLocalStep g k.castSucc i *
          w ⟨localIndex g k.castSucc i, localIndex_lt hk⟩
      else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> rfl
  rw [hrhs]
  refine Finset.sum_bij
    (fun (τ : Fin (g.M_loc i)) _ ↦
      (⟨(g.localToGlobal i τ.castSucc).1, by
        have hlt := g.strictMono_local i (Fin.castSucc_lt_succ (i := τ))
        have hle := Nat.lt_succ_iff.mp (g.localToGlobal i τ.succ).2
        exact lt_of_lt_of_le hlt hle⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activePotentials_iff]
    exact ⟨τ.castSucc, Fin.ext rfl⟩
  · intro τ₁ _ τ₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hfin : g.localToGlobal i τ₁.castSucc = g.localToGlobal i τ₂.castSucc := Fin.ext hval
    exact Fin.castSucc_injective _ ((g.strictMono_local i).injective hfin)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hidx_lt : localIndex g k.castSucc i < g.M_loc i :=
      localIndex_lt_M_loc_of_lt_last hk (by simp)
    refine ⟨⟨localIndex g k.castSucc i, hidx_lt⟩, Finset.mem_univ _, ?_⟩
    have hfin : (⟨localIndex g k.castSucc i, hidx_lt⟩ : Fin (g.M_loc i)).castSucc =
        ⟨localIndex g k.castSucc i, localIndex_lt hk⟩ := Fin.ext rfl
    ext
    dsimp only
    rw [hfin]
    exact congrArg Fin.val (localToGlobal_localIndex hk)
  · intro τ _
    have hcast : (⟨(g.localToGlobal i τ.castSucc).1, by
        have hlt := g.strictMono_local i (Fin.castSucc_lt_succ (i := τ))
        have hle := Nat.lt_succ_iff.mp (g.localToGlobal i τ.succ).2
        exact lt_of_lt_of_le hlt hle⟩ : Fin M).castSucc = g.localToGlobal i τ.castSucc :=
      Fin.ext rfl
    have hk : i ∈ activePotentials g (g.localToGlobal i τ.castSucc) :=
      mem_activePotentials_iff.mpr ⟨τ.castSucc, rfl⟩
    simp only [hcast, hk, ↓reduceDIte, forwardLocalStep_eq_of_eq]
    congr 2
    exact Fin.ext (localIndex_eq_of_eq rfl).symm

/-- Reindexing identity from local subintervals $\tau \in \{0, \dots, M_i - 1\}$ to active global
right endpoints $k + 1 \in \{1, \dots, M\}$. -/
theorem sum_localStep_mul_right_eq_sum_backward (g : AsyncTimeGrid ι M) (i : ι)
    (w : Fin (g.M_loc i + 1) → ℝ)
    [DecidablePred fun k : Fin M ↦ i ∈ activePotentials g k.succ] :
    (∑ τ : Fin (g.M_loc i), g.localStep i τ * w τ.succ) =
      ∑ k : Fin M,
        if hk : i ∈ activePotentials g k.succ then
          backwardLocalStep g k.succ i *
            w ⟨localIndex g k.succ i, localIndex_lt hk⟩
        else 0 := by
  classical
  have hrhs : (∑ k : Fin M,
      if hk : i ∈ activePotentials g k.succ then
        backwardLocalStep g k.succ i *
          w ⟨localIndex g k.succ i, localIndex_lt hk⟩
      else 0) =
    ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ i ∈ activePotentials g k.succ),
      if hk : i ∈ activePotentials g k.succ then
        backwardLocalStep g k.succ i *
          w ⟨localIndex g k.succ i, localIndex_lt hk⟩
      else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> rfl
  rw [hrhs]
  refine Finset.sum_bij
    (fun (τ : Fin (g.M_loc i)) _ ↦
      (⟨(g.localToGlobal i τ.succ).1 - 1, by
        have hlt : 0 < (g.localToGlobal i τ.succ).1 := by
          have := g.strictMono_local i (Fin.succ_pos τ)
          rw [g.local_zero] at this
          exact this
        have hle := Nat.lt_succ_iff.mp (g.localToGlobal i τ.succ).2
        omega⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro τ _
    have hlt : 0 < (g.localToGlobal i τ.succ).1 := by
      have := g.strictMono_local i (Fin.succ_pos τ)
      rw [g.local_zero] at this
      exact this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activePotentials_iff]
    exact ⟨τ.succ, Fin.ext (by simp; omega)⟩
  · intro τ₁ _ τ₂ _ heq
    have hlt₁ : 0 < (g.localToGlobal i τ₁.succ).1 := by
      have := g.strictMono_local i (Fin.succ_pos τ₁)
      rw [g.local_zero] at this; exact this
    have hlt₂ : 0 < (g.localToGlobal i τ₂.succ).1 := by
      have := g.strictMono_local i (Fin.succ_pos τ₂)
      rw [g.local_zero] at this; exact this
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hfin : g.localToGlobal i τ₁.succ = g.localToGlobal i τ₂.succ :=
      Fin.ext (by omega)
    exact Fin.succ_injective _ ((g.strictMono_local i).injective hfin)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hpos : 0 < localIndex g k.succ i :=
      zero_lt_localIndex_of_zero_lt hk (by simp)
    have hlt := localIndex_lt hk
    refine ⟨⟨localIndex g k.succ i - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hsucc : (⟨localIndex g k.succ i - 1, by omega⟩ : Fin (g.M_loc i)).succ =
        ⟨localIndex g k.succ i, hlt⟩ := Fin.ext (by simp; omega)
    ext
    dsimp only
    have hgl := localToGlobal_localIndex hk
    rw [hsucc, hgl]
    simp
  · intro τ _
    have hlt : 0 < (g.localToGlobal i τ.succ).1 := by
      have := g.strictMono_local i (Fin.succ_pos τ)
      rw [g.local_zero] at this; exact this
    have hsucc : (⟨(g.localToGlobal i τ.succ).1 - 1, by
        have hle := Nat.lt_succ_iff.mp (g.localToGlobal i τ.succ).2
        omega⟩ : Fin M).succ = g.localToGlobal i τ.succ :=
      Fin.ext (by simp; omega)
    have hk : i ∈ activePotentials g (g.localToGlobal i τ.succ) :=
      mem_activePotentials_iff.mpr ⟨τ.succ, rfl⟩
    simp only [hsucc, hk, ↓reduceDIte, backwardLocalStep_eq_of_eq]
    congr 2
    exact Fin.ext (localIndex_eq_of_eq rfl).symm

/-- Active family set $\mathcal{A}(k, i)$: equals $\mathscr{H}_i$ when $i \in \mathcal{K}(k)$
and $\varnothing$ otherwise (Equation (47)). -/
noncomputable def activeFamily {d : ℕ} (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ)
    (k : Fin (M + 1)) (i : ι) : Finset ι := by
  classical
  exact if i ∈ activePotentials g k then horizonFamily X δ i else ∅

@[simp, grind =]
lemma mem_activeFamily_iff {d : ℕ} {g : AsyncTimeGrid ι M}
    {X : ι → EuclideanSpace ℝ (Fin d)} {δ : ι → ℝ} {k : Fin (M + 1)} {i j : ι} :
    j ∈ activeFamily g X δ k i ↔ i ∈ activePotentials g k ∧ j ∈ horizonFamily X δ i := by
  classical
  unfold activeFamily
  split_ifs with h <;> simp [h]

/-- Active dual-family set
$\mathcal{A}'(k, i) = \{ j \in \mathscr{H}'_i \mid j \in \mathcal{K}(k) \}$ collecting all active
potentials at global node `k` that contain point `i` as a neighbour (Equation (47)). -/
noncomputable def activeDualFamily {d : ℕ} (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ)
    (k : Fin (M + 1)) (i : ι) : Finset ι := by
  classical
  exact (dualHorizonFamily X δ i).filter fun j ↦ j ∈ activePotentials g k

@[simp, grind =]
lemma mem_activeDualFamily_iff {d : ℕ} {g : AsyncTimeGrid ι M}
    {X : ι → EuclideanSpace ℝ (Fin d)} {δ : ι → ℝ} {k : Fin (M + 1)} {i j : ι} :
    j ∈ activeDualFamily g X δ k i ↔ j ∈ activePotentials g k ∧ i ∈ horizonFamily X δ j := by
  classical
  unfold activeDualFamily
  simp [mem_dualHorizonFamily_iff, and_comm]

/-- Duality swap identity at global time node `k`: summing over active dual families
$\mathcal{A}'(k, i)$ is equivalent to summing over active potentials $i \in \mathcal{K}(k)$ and
their primary horizon families $\mathscr{H}_i$. -/
theorem sum_activeDualFamily_swap {d : ℕ} {N : Type*} [AddCommMonoid N]
    (g : AsyncTimeGrid ι M) (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ)
    (k : Fin (M + 1)) (h : ι → ι → N) :
    (∑ i : ι, ∑ j ∈ activeDualFamily g X δ k i, h j i) =
      ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i, h i j := by
  classical
  have h1 : (∑ i : ι, ∑ j ∈ activeDualFamily g X δ k i, h j i) =
      ∑ i : ι, ∑ j ∈ dualHorizonFamily X δ i,
        if j ∈ activePotentials g k then h j i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold activeDualFamily
    rw [Finset.sum_filter]
  rw [h1, sum_dualHorizon_swap X δ (fun a b ↦ if a ∈ activePotentials g k then h a b else 0)]
  calc (∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        if i ∈ activePotentials g k then h i j else 0)
      = ∑ i : ι, if i ∈ activePotentials g k then
          ∑ j ∈ horizonFamily X δ i, h i j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i, h i j := by
        rw [← Finset.univ_inter (activePotentials g k), ← Finset.sum_ite_mem, Finset.univ_inter]

end AsyncGrids

/-! ### 2. Two-Potential Concrete Grid Witness (Figure 7) -/

section TwoPotentialWitness

/-- Concrete two-potential asynchronous time grid from Figure 7
(`\label{fig:example_time_grid_for_two_potentials}`, `vi_section.tex` lines 96–102):
potential `0` (`i`) updates on `{0, 3, 6}` while potential `1` (`j`) updates on
`{0, 1, 2, 3, 4, 5, 6}`. -/
def twoPotentialGrid : AsyncTimeGrid (Fin 2) 6 where
  theta k := (k.1 : ℝ)
  M_loc i := if i = 0 then 2 else 6
  localToGlobal
    | 0, 0 => 0
    | 0, 1 => 3
    | 0, 2 => 6
    | 1, τ => τ
  strictMono_theta a b hab := Nat.cast_lt.mpr hab
  strictMono_local i := by
    fin_cases i
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro a b hab; exact hab
  local_zero i := by fin_cases i <;> rfl
  local_last i := by fin_cases i <;> rfl
  union_cover k := ⟨1, k, rfl⟩

/-- At global time node $\theta^3$, both potentials `0` and `1` belong to $\mathcal{K}(3)$, with
local indices $\mathcal{J}(3, 0) = 1$ and $\mathcal{J}(3, 1) = 3$, and initial local step
$\Delta t_0^0 = \theta^3 - \theta^0 = 3$ (Figure 7 caption). -/
theorem twoPotentialGrid_node_three {d : ℕ}
    (X : Fin 2 → EuclideanSpace ℝ (Fin d)) (δ : Fin 2 → ℝ) :
    (0 : Fin 2) ∈ activePotentials twoPotentialGrid 3 ∧
    (1 : Fin 2) ∈ activePotentials twoPotentialGrid 3 ∧
    localIndex twoPotentialGrid 3 0 = 1 ∧
    localIndex twoPotentialGrid 3 1 = 3 ∧
    activeFamily twoPotentialGrid X δ 3 0 = horizonFamily X δ 0 ∧
    activeFamily twoPotentialGrid X δ 3 1 = horizonFamily X δ 1 ∧
    forwardLocalStep twoPotentialGrid 0 0 = 3 := by
  have h0 : (0 : Fin 2) ∈ activePotentials twoPotentialGrid 3 :=
    mem_activePotentials_iff.mpr ⟨1, rfl⟩
  have h1 : (1 : Fin 2) ∈ activePotentials twoPotentialGrid 3 :=
    mem_activePotentials_iff.mpr ⟨3, rfl⟩
  refine ⟨h0, h1,
    localIndex_eq_of_eq (g := twoPotentialGrid) (k := 3) (i := 0) (τ := (1 : Fin 3)) rfl,
    localIndex_eq_of_eq (g := twoPotentialGrid) (k := 3) (i := 1) (τ := (3 : Fin 7)) rfl,
    ?_, ?_, ?_⟩
  · classical simp only [activeFamily, h0, ↓reduceIte]
  · classical simp only [activeFamily, h1, ↓reduceIte]
  · refine (forwardLocalStep_eq_of_eq (g := twoPotentialGrid) (i := 0) (0 : Fin 2)).trans ?_
    dsimp [AsyncTimeGrid.localStep, AsyncTimeGrid.localTime, twoPotentialGrid]
    norm_num

end TwoPotentialWitness

/-! ### 3. Asynchronous Velocity–Verlet (AVV, Section 4.2.1) -/

section AsynchronousVelocityVerlet

variable {ι : Type*} [Fintype ι] {M d : ℕ}

/-- Global asynchronous Velocity–Verlet discrete action (Equations (45)–(46)):
kinetic energy integrated over global intervals $[\theta^k, \theta^{k+1}]$ minus trapezoidal
quadrature of each local potential $\pi_i^{\mathrm{int}}$ over its local intervals
$[t_i^\tau, t_i^{\tau+1}]$. -/
noncomputable def avvDiscreteAction (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k : Fin M, g.globalStep k *
      kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x k.succ - x k.castSucc))) -
    ∑ i : ι, ∑ τ : Fin (g.M_loc i), g.localStep i τ *
      ((localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.succ)) +
        localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.castSucc))) / 2) * V i

/-- Stepwise AVV discrete Lagrangian $L_d^{\mathrm{AVV}, k}(\mathbf{x}^k, \mathbf{x}^{k+1})$ on
the global interval $[\theta^k, \theta^{k+1}]$ (Equation (49) and Figure 8). -/
noncomputable def avvStepDiscreteLagrangian (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hk : k < M then
    let kFin : Fin M := ⟨k, hk⟩
    g.globalStep kFin * kineticEnergy ϱ V ((g.globalStep kFin)⁻¹ • (x₁ - x₀)) -
      (∑ i ∈ activePotentials g kFin.castSucc,
        (forwardLocalStep g kFin.castSucc i / 2) * localPotentialEnergy X V δ π i x₀ * V i) -
      (∑ i ∈ activePotentials g kFin.succ,
        (backwardLocalStep g kFin.succ i / 2) * localPotentialEnergy X V δ π i x₁ * V i)
  else 0

theorem avvStepDiscreteLagrangian_eq_of_lt (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin M) (x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)) :
    avvStepDiscreteLagrangian g ϱ V δ X π k.1 x₀ x₁ =
      g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x₁ - x₀)) -
        (∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x₀ * V i) -
        (∑ i ∈ activePotentials g k.succ,
          (backwardLocalStep g k.succ i / 2) * localPotentialEnergy X V δ π i x₁ * V i) := by
  unfold avvStepDiscreteLagrangian
  simp only [k.2, ↓reduceDIte]

/-- **AVV Discrete Action Decomposition** (Equations (45)–(46) = sum of Equation (49)):
summing the two-point stepwise discrete Lagrangians $L_d^{\mathrm{AVV}, k}(\mathbf{x}^k,
\mathbf{x}^{k+1})$ over $k = 0, \dots, M - 1$ reproduces the global asynchronous action
$\mathcal{S}_d^{\mathrm{AVV}}[\mathbf{x}_d]$ identically. -/
theorem avvDiscreteAction_eq_stepDiscreteActionSum (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d)) :
    stepDiscreteActionSum (avvStepDiscreteLagrangian g ϱ V δ X π) x =
      avvDiscreteAction g ϱ V δ X π x := by
  classical
  rw [stepDiscreteActionSum_def]
  simp_rw [avvStepDiscreteLagrangian_eq_of_lt, sub_sub, Finset.sum_sub_distrib]
  unfold avvDiscreteAction
  congr 1
  have h1 : ∀ m : Fin (M + 1),
      (∑ i ∈ activePotentials g m,
        (forwardLocalStep g m i / 2) * localPotentialEnergy X V δ π i (x m) * V i) =
      ∑ i : ι, if i ∈ activePotentials g m then
        (forwardLocalStep g m i / 2) * localPotentialEnergy X V δ π i (x m) * V i else 0 :=
    fun m ↦ by
      rw [← Finset.univ_inter (activePotentials g m), ← Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∀ m : Fin (M + 1),
      (∑ i ∈ activePotentials g m,
        (backwardLocalStep g m i / 2) * localPotentialEnergy X V δ π i (x m) * V i) =
      ∑ i : ι, if i ∈ activePotentials g m then
        (backwardLocalStep g m i / 2) * localPotentialEnergy X V δ π i (x m) * V i else 0 :=
    fun m ↦ by
      rw [← Finset.univ_inter (activePotentials g m), ← Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1, h2, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleft := sum_localStep_mul_left_eq_sum_forward g i
    (fun τ ↦ localPotentialEnergy X V δ π i (x (g.localToGlobal i τ)) * V i / 2)
  have hright := sum_localStep_mul_right_eq_sum_backward g i
    (fun τ ↦ localPotentialEnergy X V δ π i (x (g.localToGlobal i τ)) * V i / 2)
  have hloc : (∑ τ : Fin (g.M_loc i), g.localStep i τ *
        ((localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.succ)) +
          localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.castSucc))) / 2) * V i) =
      (∑ τ : Fin (g.M_loc i), g.localStep i τ *
        (localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.castSucc)) * V i / 2)) +
      ∑ τ : Fin (g.M_loc i), g.localStep i τ *
        (localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.succ)) * V i / 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [hloc, hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : i ∈ activePotentials g k.castSucc <;> by_cases hk1 : i ∈ activePotentials g k.succ
  · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]
    have hg0 : g.localToGlobal i ⟨localIndex g k.castSucc i, localIndex_lt hk0⟩ = k.castSucc :=
      localToGlobal_localIndex hk0
    have hg1 : g.localToGlobal i ⟨localIndex g k.succ i, localIndex_lt hk1⟩ = k.succ :=
      localToGlobal_localIndex hk1
    rw [hg0, hg1]
    ring
  · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]
    have hg0 : g.localToGlobal i ⟨localIndex g k.castSucc i, localIndex_lt hk0⟩ = k.castSucc :=
      localToGlobal_localIndex hk0
    rw [hg0]
    ring
  · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]
    have hg1 : g.localToGlobal i ⟨localIndex g k.succ i, localIndex_lt hk1⟩ = k.succ :=
      localToGlobal_localIndex hk1
    rw [hg1]
    ring
  · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]

/-- Forward asynchronous internal impulse at global node `k` on material point `i`:
$\Delta t_i^+(k) \sum_{j \in \mathcal{A}(k, i)} \mathbf{f}_{ij} V_j -
 \sum_{j \in \mathcal{A}'(k, i)} \Delta t_j^+(k) \mathbf{f}_{ji} V_j$. -/
noncomputable def avvInternalImpulsePlus (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  forwardLocalStep g k i •
    (∑ j ∈ activeFamily g X δ k i, V j • f i j (defBond x i j) (refBond X i j)) -
  ∑ j ∈ activeDualFamily g X δ k i,
    (forwardLocalStep g k j * V j) • f j i (defBond x j i) (refBond X j i)

theorem avvInternalImpulsePlus_def (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    avvInternalImpulsePlus g X V δ f k x i =
      forwardLocalStep g k i •
        (∑ j ∈ activeFamily g X δ k i, V j • f i j (defBond x i j) (refBond X i j)) -
      ∑ j ∈ activeDualFamily g X δ k i,
        (forwardLocalStep g k j * V j) • f j i (defBond x j i) (refBond X j i) := by
  rfl

/-- Backward asynchronous internal impulse at global node `k` on material point `i`:
$\Delta t_i^-(k) \sum_{j \in \mathcal{A}(k, i)} \mathbf{f}_{ij} V_j -
 \sum_{j \in \mathcal{A}'(k, i)} \Delta t_j^-(k) \mathbf{f}_{ji} V_j$. -/
noncomputable def avvInternalImpulseMinus (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  backwardLocalStep g k i •
    (∑ j ∈ activeFamily g X δ k i, V j • f i j (defBond x i j) (refBond X i j)) -
  ∑ j ∈ activeDualFamily g X δ k i,
    (backwardLocalStep g k j * V j) • f j i (defBond x j i) (refBond X j i)

private lemma sum_activeFamily_eq {N : Type*} [AddCommMonoid N]
    (g : AsyncTimeGrid ι M) (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ)
    (k : Fin (M + 1)) (W : ι → ι → N) :
    (∑ i : ι, ∑ j ∈ activeFamily g X δ k i, W i j) =
      ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i, W i j := by
  classical
  symm
  rw [← Finset.univ_inter (activePotentials g k), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ activePotentials g k
  · simp only [activeFamily, hi, ↓reduceIte]
  · simp only [activeFamily, hi, ↓reduceIte, Finset.sum_empty]

/-- Total volume-weighted forward asynchronous internal impulse vanishes identically at every
global node `k`. -/
theorem sum_avvInternalImpulsePlus_eq_zero (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i : ι, V i • avvInternalImpulsePlus g X V δ f k x i) = 0 := by
  classical
  unfold avvInternalImpulsePlus
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [sum_activeDualFamily_swap g X δ k
      (fun a b ↦ (V b * (forwardLocalStep g k a * V a)) • f a b (defBond x a b) (refBond X a b)),
    sum_activeFamily_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hc : V i * (forwardLocalStep g k i * V j) = V j * (forwardLocalStep g k i * V i) := by ring
  rw [hc, sub_self]

/-- Total volume-weighted backward asynchronous internal impulse vanishes identically at every
global node `k`. -/
theorem sum_avvInternalImpulseMinus_eq_zero (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i : ι, V i • avvInternalImpulseMinus g X V δ f k x i) = 0 := by
  classical
  unfold avvInternalImpulseMinus
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [sum_activeDualFamily_swap g X δ k
      (fun a b ↦ (V b * (backwardLocalStep g k a * V a)) • f a b (defBond x a b) (refBond X a b)),
    sum_activeFamily_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hc : V i * (backwardLocalStep g k i * V j) = V j * (backwardLocalStep g k i * V i) := by ring
  rw [hc, sub_self]

/-- Total 3D internal torque of the forward asynchronous impulse vanishes identically for central
pairwise forces. -/
theorem sum_cross_avvInternalImpulsePlus_eq_zero (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin 3)) (V δ : ι → ℝ)
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin 3))
    (hcentral : ∀ i j, ∃ φ : ℝ, f i j (defBond x i j) (refBond X i j) = φ • defBond x i j) :
    (∑ i : ι, V i • cross3 (x i) (avvInternalImpulsePlus g X V δ f k x i)) = 0 := by
  classical
  unfold avvInternalImpulsePlus
  simp only [map_sub, map_sum, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    LinearMap.map_smul, smul_smul]
  rw [sum_activeDualFamily_swap g X δ k
      (fun a b ↦ (V b * (forwardLocalStep g k a * V a)) •
        cross3 (x b) (f a b (defBond x a b) (refBond X a b))),
    sum_activeFamily_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨φ, hφ⟩ := hcentral i j
  have hc : V i * (forwardLocalStep g k i * V j) * φ =
      V j * (forwardLocalStep g k i * V i) * φ := by ring
  rw [hφ, LinearMap.map_smul, LinearMap.map_smul, smul_smul, smul_smul, hc,
    ← smul_sub (V j * (forwardLocalStep g k i * V i) * φ)
      (cross3 (x i) (defBond x i j)) (cross3 (x j) (defBond x i j)),
    defBond_def, cross3_sub_self_eq_zero, smul_zero]

/-- Total 3D internal torque of the backward asynchronous impulse vanishes identically for central
pairwise forces. -/
theorem sum_cross_avvInternalImpulseMinus_eq_zero (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin 3)) (V δ : ι → ℝ)
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin 3))
    (hcentral : ∀ i j, ∃ φ : ℝ, f i j (defBond x i j) (refBond X i j) = φ • defBond x i j) :
    (∑ i : ι, V i • cross3 (x i) (avvInternalImpulseMinus g X V δ f k x i)) = 0 := by
  classical
  unfold avvInternalImpulseMinus
  simp only [map_sub, map_sum, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    LinearMap.map_smul, smul_smul]
  rw [sum_activeDualFamily_swap g X δ k
      (fun a b ↦ (V b * (backwardLocalStep g k a * V a)) •
        cross3 (x b) (f a b (defBond x a b) (refBond X a b))),
    sum_activeFamily_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨φ, hφ⟩ := hcentral i j
  have hc : V i * (backwardLocalStep g k i * V j) * φ =
      V j * (backwardLocalStep g k i * V i) * φ := by ring
  rw [hφ, LinearMap.map_smul, LinearMap.map_smul, smul_smul, smul_smul, hc,
    ← smul_sub (V j * (backwardLocalStep g k i * V i) * φ)
      (cross3 (x i) (defBond x i j)) (cross3 (x j) (defBond x i j)),
    defBond_def, cross3_sub_self_eq_zero, smul_zero]

theorem hasFDerivAt_activePotentialSum (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (k : Fin (M + 1)) (w : ι → ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ i ∈ activePotentials g k, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x i j) (refBond X i j)) (defBond x i j)) :
    HasFDerivAt
      (fun y : ι → EuclideanSpace ℝ (Fin d) ↦
        ∑ i ∈ activePotentials g k, (w i / 2) * localPotentialEnergy X V δ π i y * V i)
      (bodyPairing fun i ↦ -(V i • ((1 / 2 : ℝ) •
        (w i • (∑ j ∈ activeFamily g X δ k i, V j • f i j (defBond x i j) (refBond X i j)) -
          ∑ j ∈ activeDualFamily g X δ k i,
            (w j * V j) • f j i (defBond x j i) (refBond X j i))))) x := by
  classical
  let proj : ι → (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.proj
  have hterm : ∀ i ∈ activePotentials g k, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun y : ι → EuclideanSpace ℝ (Fin d) ↦
        (w i / 2) * (π i j (defBond y i j) (refBond X i j) * V j) * V i)
        (((w i / 2) * V j * V i) • ((innerSL ℝ (f i j (defBond x i j) (refBond X i j))).comp
          (proj j - proj i))) x := fun i hi j hj ↦ by
    have hbond : HasFDerivAt (fun y : ι → EuclideanSpace ℝ (Fin d) ↦ defBond y i j)
        (proj j - proj i) x := by
      rw [(funext fun y ↦ defBond_def y i j :
        (fun y : ι → EuclideanSpace ℝ (Fin d) ↦ defBond y i j) = fun y ↦ y j - y i)]
      exact (proj j).hasFDerivAt.sub (proj i).hasFDerivAt
    refine (((((hasGradientAt_iff_hasFDerivAt.mp (hgrad i hi j hj)).comp x hbond).mul_const
      (V j)).const_mul (w i / 2)).mul_const (V i)).congr_fderiv ?_
    ext δx
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.proj_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      smul_eq_mul, proj]
    ring
  have hsum : HasFDerivAt
      (fun y : ι → EuclideanSpace ℝ (Fin d) ↦
        ∑ i ∈ activePotentials g k, (w i / 2) * localPotentialEnergy X V δ π i y * V i)
      (∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i,
        ((w i / 2) * V j * V i) • ((innerSL ℝ (f i j (defBond x i j) (refBond X i j))).comp
          (proj j - proj i))) x := by
    have h0 := HasFDerivAt.fun_sum fun i hi ↦ HasFDerivAt.fun_sum fun j hj ↦ hterm i hi j hj
    have heq : (fun y : ι → EuclideanSpace ℝ (Fin d) ↦
          ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i,
            (w i / 2) * (π i j (defBond y i j) (refBond X i j) * V j) * V i) =
        fun y : ι → EuclideanSpace ℝ (Fin d) ↦
          ∑ i ∈ activePotentials g k, (w i / 2) * localPotentialEnergy X V δ π i y * V i := by
      funext y
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [localPotentialEnergy_def, Finset.mul_sum, Finset.sum_mul]
    rwa [heq] at h0
  refine hsum.congr_fderiv ?_
  ext δx
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, inner_sub_right, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, bodyPairing_apply, inner_neg_left, real_inner_smul_left,
    inner_sub_left, sum_inner, Finset.sum_neg_distrib, proj]
  have hswap := sum_activeDualFamily_swap g X δ k (fun a b ↦
    ((w a / 2) * V b * V a) * inner ℝ (f a b (defBond x a b) (refBond X a b)) (δx b))
  have h1 : (∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i,
      (w i / 2) * V j * V i * inner ℝ (f i j (defBond x i j) (refBond X i j)) (δx j)) =
      ∑ i : ι, V i * ((1 / 2 : ℝ) * ∑ j ∈ activeDualFamily g X δ k i,
        (w j * V j) * inner ℝ (f j i (defBond x j i) (refBond X j i)) (δx i)) := by
    rw [← hswap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i,
      (w i / 2) * V j * V i * inner ℝ (f i j (defBond x i j) (refBond X i j)) (δx i)) =
      ∑ i : ι, V i * ((1 / 2 : ℝ) * (w i * ∑ j ∈ activeFamily g X δ k i,
        V j * inner ℝ (f i j (defBond x i j) (refBond X i j)) (δx i))) := by
    rw [← Finset.univ_inter (activePotentials g k), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ activePotentials g k
    · simp only [activeFamily, hi, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [activeFamily, hi, ↓reduceIte, Finset.sum_empty, mul_zero]
  rw [h1, h2, neg_sub]

/-- **Asynchronous Velocity–Verlet (AVV) step relation** (Equation (48)):
half-step velocity kick from active potentials at $\theta^k$, position drift across
$\Delta\theta_k = \theta^{k+1} - \theta^k$, and full-step velocity kick from active potentials at
$\theta^{k+1}$. -/
def IsAVVStep (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin M) (bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  let vHalf : ι → EuclideanSpace ℝ (Fin d) := fun i ↦
    v₀ i + (2 * ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i +
      (ϱ i)⁻¹ • bMinus i
  x₁ = x₀ + g.globalStep k • vHalf ∧
  v₁ = fun i ↦
    vHalf i + (2 * ϱ i)⁻¹ • avvInternalImpulseMinus g X V δ f k.succ x₁ i +
      (ϱ i)⁻¹ • bPlus i

@[simp, grind =]
lemma isAVVStep_iff (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin M) (bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) :
    IsAVVStep g ϱ V δ X f k bMinus bPlus x₀ v₀ x₁ v₁ ↔
      let vHalf : ι → EuclideanSpace ℝ (Fin d) := fun i ↦
        v₀ i + (2 * ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i +
          (ϱ i)⁻¹ • bMinus i
      x₁ = x₀ + g.globalStep k • vHalf ∧
      v₁ = fun i ↦
        vHalf i + (2 * ϱ i)⁻¹ • avvInternalImpulseMinus g X V δ f k.succ x₁ i +
          (ϱ i)⁻¹ • bPlus i := Iff.rfl

private theorem forcedMomentum_avv_minus (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (X : ι → EuclideanSpace ℝ (Fin d))
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (k : Fin M) (bMinus x₀ x₁ : ι → EuclideanSpace ℝ (Fin d))
    (hgrad₀ : ∀ i ∈ activePotentials g k.castSucc, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x₀ i j) (refBond X i j)) (defBond x₀ i j)) :
    forcedDiscreteMomentumMinus (avvStepDiscreteLagrangian g ϱ V δ X π k.1)
        (fun _ _ ↦ voxelPairing V bMinus) x₀ x₁ =
      bodyPairing fun i ↦
        (ϱ i * V i / g.globalStep k) • (x₁ i - x₀ i) -
          (1 / 2 : ℝ) • (V i • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i) -
          V i • bMinus i := by
  have hL : (fun x ↦ avvStepDiscreteLagrangian g ϱ V δ X π k.1 x x₁) =
      fun x ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x₁ - x)) -
        (∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x * V i) -
        (∑ i ∈ activePotentials g k.succ,
          (backwardLocalStep g k.succ i / 2) * localPotentialEnergy X V δ π i x₁ * V i) := by
    funext x; exact avvStepDiscreteLagrangian_eq_of_lt g ϱ V δ X π k x x₁
  have hvel := ((hasFDerivAt_const x₁ x₀).fun_sub (hasFDerivAt_id (𝕜 := ℝ) x₀)).const_smul
    (g.globalStep k)⁻¹
  have hkin := ((hasFDerivAt_kineticEnergy_bodyPairing ϱ V ((g.globalStep k)⁻¹ • (x₁ - x₀))).comp
    x₀ hvel).const_mul (g.globalStep k)
  have hpot := hasFDerivAt_activePotentialSum g X V δ k.castSucc
    (forwardLocalStep g k.castSucc) hgrad₀
  have htot : HasFDerivAt
      (fun x ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x₁ - x)) -
        (∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x * V i) -
        (∑ i ∈ activePotentials g k.succ,
          (backwardLocalStep g k.succ i / 2) * localPotentialEnergy X V δ π i x₁ * V i))
      _ x₀ :=
    (hkin.fun_sub hpot).fun_sub
      (hasFDerivAt_const (∑ i ∈ activePotentials g k.succ,
        (backwardLocalStep g k.succ i / 2) * localPotentialEnergy X V δ π i x₁ * V i) x₀)
  rw [forcedDiscreteMomentumMinus_def, VariationalIntegrator.discreteMomentumMinus_def,
    hL, htot.fderiv]
  ext δx
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, bodyPairing_apply, voxelPairing_apply,
    Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_neg_left, inner_neg_right, smul_eq_mul, zero_sub, sub_zero,
    neg_sub, Finset.mul_sum, Finset.sum_neg_distrib, avvInternalImpulsePlus]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  have hh := g.globalStep_ne_zero k
  field_simp [hh]
  ring

private theorem forcedMomentum_avv_plus (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (X : ι → EuclideanSpace ℝ (Fin d))
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (k : Fin M) (bPlus x₀ x₁ : ι → EuclideanSpace ℝ (Fin d))
    (hgrad₁ : ∀ i ∈ activePotentials g k.succ, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x₁ i j) (refBond X i j)) (defBond x₁ i j)) :
    forcedDiscreteMomentumPlus (avvStepDiscreteLagrangian g ϱ V δ X π k.1)
        (fun _ _ ↦ voxelPairing V bPlus) x₀ x₁ =
      bodyPairing fun i ↦
        (ϱ i * V i / g.globalStep k) • (x₁ i - x₀ i) +
          (1 / 2 : ℝ) • (V i • avvInternalImpulseMinus g X V δ f k.succ x₁ i) +
          V i • bPlus i := by
  have hL : (fun y ↦ avvStepDiscreteLagrangian g ϱ V δ X π k.1 x₀ y) =
      fun y ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (y - x₀)) -
        (∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x₀ * V i) -
        (∑ i ∈ activePotentials g k.succ,
          (backwardLocalStep g k.succ i / 2) * localPotentialEnergy X V δ π i y * V i) := by
    funext y; exact avvStepDiscreteLagrangian_eq_of_lt g ϱ V δ X π k x₀ y
  have hvel := ((hasFDerivAt_id (𝕜 := ℝ) x₁).fun_sub (hasFDerivAt_const x₀ x₁)).const_smul
    (g.globalStep k)⁻¹
  have hkin := ((hasFDerivAt_kineticEnergy_bodyPairing ϱ V ((g.globalStep k)⁻¹ • (x₁ - x₀))).comp
    x₁ hvel).const_mul (g.globalStep k)
  have hpot := hasFDerivAt_activePotentialSum g X V δ k.succ
    (backwardLocalStep g k.succ) hgrad₁
  have htot : HasFDerivAt
      (fun y ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (y - x₀)) -
        (∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x₀ * V i) -
        (∑ i ∈ activePotentials g k.succ,
          (backwardLocalStep g k.succ i / 2) * localPotentialEnergy X V δ π i y * V i))
      _ x₁ :=
    (hkin.fun_sub
      (hasFDerivAt_const (∑ i ∈ activePotentials g k.castSucc,
        (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x₀ * V i)
        x₁)).fun_sub hpot
  rw [forcedDiscreteMomentumPlus_def, VariationalIntegrator.discreteMomentumPlus_def,
    hL, htot.fderiv]
  ext δx
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, bodyPairing_apply, voxelPairing_apply, Pi.smul_apply,
    Pi.sub_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_sub_left, inner_neg_left, smul_eq_mul, sub_zero,
    sub_neg_eq_add, Finset.mul_sum, Finset.sum_neg_distrib, avvInternalImpulseMinus]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  have hh := g.globalStep_ne_zero k
  field_simp [hh]

private lemma avv_scalar_equiv {h ϱ V : ℝ} (hh : h ≠ 0) (hϱ : ϱ ≠ 0) (hV : V ≠ 0)
    (x₀ v₀ x₁ v₁ I₀ I₁ b₀ b₁ : ℝ) :
    (x₁ = x₀ + h * (v₀ + (2 * ϱ)⁻¹ * I₀ + ϱ⁻¹ * b₀) ∧
      v₁ = v₀ + (2 * ϱ)⁻¹ * I₀ + ϱ⁻¹ * b₀ + (2 * ϱ)⁻¹ * I₁ + ϱ⁻¹ * b₁) ↔
    (ϱ * V * v₀ = ϱ * V / h * (x₁ - x₀) - (1 / 2) * (V * I₀) - V * b₀ ∧
      ϱ * V * v₁ = ϱ * V / h * (x₁ - x₀) + (1 / 2) * (V * I₁) + V * b₁) := by
  constructor <;> rintro ⟨hx, hv⟩
  · exact ⟨by rw [hx]; field_simp [hh, hϱ, hV]; ring,
      by rw [hv, hx]; field_simp [hh, hϱ, hV]; ring⟩
  · have hx' : x₁ = x₀ + h * (v₀ + (2 * ϱ)⁻¹ * I₀ + ϱ⁻¹ * b₀) := by
      calc x₁ = x₀ + (h / (ϱ * V)) * (ϱ * V / h * (x₁ - x₀)) := by
            field_simp [hh, hϱ, hV]; ring
        _ = x₀ + (h / (ϱ * V)) * (ϱ * V * v₀ + (1 / 2) * (V * I₀) + V * b₀) := by
            congr 2; linarith
        _ = _ := by field_simp [hh, hϱ, hV]
    refine ⟨hx', ?_⟩
    calc v₁ = (ϱ * V)⁻¹ * (ϱ * V * v₁) := by field_simp [hϱ, hV]
      _ = (ϱ * V)⁻¹ * (ϱ * V / h * (x₁ - x₀) + (1 / 2) * (V * I₁) + V * b₁) := by rw [hv]
      _ = _ := by rw [hx']; field_simp [hh, hϱ, hV]; ring

/-- Single-panel equivalence (`↔`): `IsAVVStep` holds iff the conjugate momenta satisfy the
forced discrete Legendre transforms of `avvStepDiscreteLagrangian`. -/
theorem isAVVStep_iff_forcedLegendre (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d))
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (k : Fin M) {bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)}
    (hgrad₀ : ∀ i ∈ activePotentials g k.castSucc, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x₀ i j) (refBond X i j)) (defBond x₀ i j))
    (hgrad₁ : ∀ i ∈ activePotentials g k.succ, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x₁ i j) (refBond X i j)) (defBond x₁ i j)) :
    IsAVVStep g ϱ V δ X f k bMinus bPlus x₀ v₀ x₁ v₁ ↔
      bodyPairing (fun i ↦ (ϱ i * V i) • v₀ i) =
        forcedDiscreteMomentumMinus (avvStepDiscreteLagrangian g ϱ V δ X π k.1)
          (fun _ _ ↦ voxelPairing V bMinus) x₀ x₁ ∧
      bodyPairing (fun i ↦ (ϱ i * V i) • v₁ i) =
        forcedDiscreteMomentumPlus (avvStepDiscreteLagrangian g ϱ V δ X π k.1)
          (fun _ _ ↦ voxelPairing V bPlus) x₀ x₁ := by
  rw [forcedMomentum_avv_minus g X k bMinus x₀ x₁ hgrad₀,
    forcedMomentum_avv_plus g X k bPlus x₀ x₁ hgrad₁,
    bodyPairing_inj, bodyPairing_inj, isAVVStep_iff]
  dsimp only
  have hh := g.globalStep_ne_zero k
  constructor <;> rintro ⟨hx, hv⟩ <;> refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> ext c <;>
    have hxk := congrArg (fun fn ↦ (fn i : EuclideanSpace ℝ (Fin d)) c) hx <;>
    have hvk := congrArg (fun fn ↦ (fn i : EuclideanSpace ℝ (Fin d)) c) hv <;>
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at hxk hvk ⊢
  · exact ((avv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mp ⟨hxk, hvk⟩).1
  · exact ((avv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mp ⟨hxk, hvk⟩).2
  · exact ((avv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mpr ⟨hxk, hvk⟩).1
  · exact ((avv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mpr ⟨hxk, hvk⟩).2

/-- **Variational derivation of AVV** (Equation (48) `↔` Equation (36) for Equation (49)):
the step-indexed forced discrete Euler–Lagrange equations for `avvStepDiscreteLagrangian` hold iff
there exists a velocity trajectory satisfying `IsAVVStep` on every global interval. -/
theorem isStepForcedDEL_avv_iff_exists_avv (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d))
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {bMinus bPlus : ℕ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ k : Fin (M + 1), ∀ i ∈ activePotentials g k, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond (x k) i j) (refBond X i j)) (defBond (x k) i j)) :
    IsStepForcedDiscreteEulerLagrange
        (avvStepDiscreteLagrangian g ϱ V δ X π)
        (fun k _ _ ↦ voxelPairing V (bMinus k))
        (fun k _ _ ↦ voxelPairing V (bPlus k)) x ↔
      ∃ v : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d), ∀ k : Fin M,
        IsAVVStep g ϱ V δ X f k (bMinus k.1) (bPlus k.1)
          (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ) := by
  rw [isStepForcedDiscreteEulerLagrange_iff_exists_momentum]
  constructor
  · rintro ⟨p, hp⟩
    let v₀ : Fin M → ι → EuclideanSpace ℝ (Fin d) := fun k i ↦
      (g.globalStep k)⁻¹ • (x k.succ i - x k.castSucc i) -
        (2 * ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc (x k.castSucc) i -
        (ϱ i)⁻¹ • bMinus k.1 i
    let v₁ : Fin M → ι → EuclideanSpace ℝ (Fin d) := fun k i ↦
      v₀ k i + (2 * ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc (x k.castSucc) i +
        (ϱ i)⁻¹ • bMinus k.1 i +
        (2 * ϱ i)⁻¹ • avvInternalImpulseMinus g X V δ f k.succ (x k.succ) i +
        (ϱ i)⁻¹ • bPlus k.1 i
    have hM : ∀ k : Fin M, p k.castSucc = bodyPairing (fun i ↦ (ϱ i * V i) • v₀ k i) :=
      fun k ↦ by
        have hm := (hp k).1
        rw [stepForcedDiscreteMomentumMinus_def,
          ← forcedDiscreteMomentumMinus_def (fMinus := fun _ _ ↦ voxelPairing V (bMinus k.1)),
          forcedMomentum_avv_minus g X k (bMinus k.1) _ _ (hgrad k.castSucc)] at hm
        refine hm.trans (congrArg bodyPairing (funext fun i ↦ ?_))
        ext c; simp only [v₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hh := g.globalStep_ne_zero k
        field_simp [hh, hϱ i, hV i]
    have hP : ∀ k : Fin M, p k.succ = bodyPairing (fun i ↦ (ϱ i * V i) • v₁ k i) := fun k ↦ by
      have hpl := (hp k).2
      rw [stepForcedDiscreteMomentumPlus_def,
        ← forcedDiscreteMomentumPlus_def (fPlus := fun _ _ ↦ voxelPairing V (bPlus k.1)),
        forcedMomentum_avv_plus g X k (bPlus k.1) _ _ (hgrad k.succ)] at hpl
      refine hpl.trans (congrArg bodyPairing (funext fun i ↦ ?_))
      ext c; simp only [v₁, v₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hh := g.globalStep_ne_zero k
      field_simp [hh, hϱ i, hV i]; ring
    refine ⟨fun i ↦ if hi : i.1 < M then v₀ ⟨i.1, hi⟩
      else if _ : 0 < M then v₁ ⟨M - 1, by omega⟩ else 0, fun k ↦ ?_⟩
    dsimp only
    have hcast : (if hk : k.castSucc.1 < M then v₀ ⟨k.castSucc.1, hk⟩
        else if _ : 0 < M then v₁ ⟨M - 1, by omega⟩ else 0) = v₀ k := by
      simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
    have hsucc : (if hk : k.succ.1 < M then v₀ ⟨k.succ.1, hk⟩
        else if _ : 0 < M then v₁ ⟨M - 1, by omega⟩ else 0) = v₁ k := by
      by_cases hk : k.1 + 1 < M
      · simp only [Fin.val_succ, hk, ↓reduceDIte]
        have hpeq : bodyPairing (fun i ↦ (ϱ i * V i) • v₀ ⟨k.1 + 1, hk⟩ i) =
            bodyPairing (fun i ↦ (ϱ i * V i) • v₁ k i) := by
          rw [← hM ⟨k.1 + 1, hk⟩, ← hP k]; congr 1
        rw [bodyPairing_inj] at hpeq; ext i c
        exact mul_left_cancel₀ (mul_ne_zero (hϱ i) (hV i))
          (by simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun fn ↦ fn i c) hpeq)
      · have hM0 : 0 < M := by omega
        have hkM : k.1 = M - 1 := by omega
        simp only [Fin.val_succ, hk, ↓reduceDIte, hM0]; congr 1; exact Fin.ext hkM.symm
    rw [hcast, hsucc,
      isAVVStep_iff_forcedLegendre g hϱ hV X k (hgrad k.castSucc) (hgrad k.succ)]
    refine ⟨?_, ?_⟩
    · rw [← hM k]; convert (hp k).1 using 1
      simp only [forcedDiscreteMomentumMinus_def, stepForcedDiscreteMomentumMinus_def]
    · rw [← hP k]; convert (hp k).2 using 1
      simp only [forcedDiscreteMomentumPlus_def, stepForcedDiscreteMomentumPlus_def]
  · rintro ⟨v, hv⟩
    refine ⟨fun i ↦ bodyPairing (fun n ↦ (ϱ n * V n) • v i n), fun k ↦ ?_⟩
    have hk :=
      (isAVVStep_iff_forcedLegendre g hϱ hV X k (hgrad k.castSucc) (hgrad k.succ)).mp (hv k)
    simpa only [stepForcedDiscreteMomentumMinus_def, stepForcedDiscreteMomentumPlus_def,
      forcedDiscreteMomentumMinus_def, forcedDiscreteMomentumPlus_def] using hk

/-- **Exact discrete linear momentum conservation for conservative AVV**: across any global step
$[\theta^k, \theta^{k+1}]$ with zero external body forces, total linear momentum
$\mathbf{P} = \sum_i \varrho_i V_i \mathbf{v}_i$ is preserved identically on arbitrary
asynchronous time grids. -/
theorem linearMomentum_eq_of_isAVVStep (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d))
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin M) {x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)}
    (havv : IsAVVStep g ϱ V δ X f k 0 0 x₀ v₀ x₁ v₁) :
    linearMomentum ϱ V v₁ = linearMomentum ϱ V v₀ := by
  rcases havv with ⟨_, hv₁⟩
  rw [linearMomentum_def, linearMomentum_def, hv₁]
  simp only [Pi.zero_apply, smul_zero, add_zero, smul_add, smul_smul, Finset.sum_add_distrib]
  have hterm : ∀ (I : ι → EuclideanSpace ℝ (Fin d)),
      (∑ i : ι, V i • I i) = 0 →
      (∑ i : ι, (ϱ i * V i * (2 * ϱ i)⁻¹) • I i) = 0 := fun I hbal ↦ by
    calc (∑ i : ι, (ϱ i * V i * (2 * ϱ i)⁻¹) • I i)
        = ∑ i : ι, (1 / 2 : ℝ) • (V i • I i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; field_simp [hϱ i]
      _ = (1 / 2 : ℝ) • ∑ i : ι, V i • I i := Finset.smul_sum.symm
      _ = 0 := by rw [hbal, smul_zero]
  rw [hterm _ (sum_avvInternalImpulsePlus_eq_zero g X V δ f k.castSucc x₀),
    hterm _ (sum_avvInternalImpulseMinus_eq_zero g X V δ f k.succ x₁), add_zero, add_zero]

/-- Multi-step discrete linear momentum conservation along any conservative AVV trajectory. -/
theorem linearMomentum_eq_of_avv (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d))
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x v : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d)}
    (havv : ∀ k : Fin M, IsAVVStep g ϱ V δ X f k 0 0
      (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ)) (k : Fin (M + 1)) :
    linearMomentum ϱ V (v k) = linearMomentum ϱ V (v 0) := by
  have hind : ∀ n (hn : n < M + 1),
      linearMomentum ϱ V (v ⟨n, hn⟩) = linearMomentum ϱ V (v 0) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (linearMomentum_eq_of_isAVVStep g hϱ X f ⟨m, by omega⟩ (havv ⟨m, by omega⟩)).trans
        (ih (by omega))
  exact hind k.1 k.2

/-- **Exact discrete 3D angular momentum conservation for conservative AVV**: across any global
step $[\theta^k, \theta^{k+1}]$ with central pairwise forces and zero external body forces, total
angular momentum $\mathbf{J} = \sum_i \varrho_i V_i (\mathbf{x}_i \times \mathbf{v}_i)$ is
preserved identically on arbitrary asynchronous time grids. -/
theorem angularMomentum_eq_of_isAVVStep (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin 3))
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (k : Fin M) {x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin 3)}
    (havv : IsAVVStep g ϱ V δ X f k 0 0 x₀ v₀ x₁ v₁)
    (hcentral₀ : ∀ i j, ∃ φ : ℝ, f i j (defBond x₀ i j) (refBond X i j) = φ • defBond x₀ i j)
    (hcentral₁ : ∀ i j, ∃ φ : ℝ, f i j (defBond x₁ i j) (refBond X i j) = φ • defBond x₁ i j) :
    angularMomentum ϱ V x₁ v₁ = angularMomentum ϱ V x₀ v₀ := by
  rcases havv with ⟨hx₁, hv₁⟩
  let vHalf : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦
    v₀ i + (2 * ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i
  have hx₁' : ∀ i, x₁ i = x₀ i + g.globalStep k • vHalf i := fun i ↦ by
    simpa [vHalf] using congrArg (fun fn ↦ fn i) hx₁
  have hv₁' : ∀ i, v₁ i =
      vHalf i + (2 * ϱ i)⁻¹ • avvInternalImpulseMinus g X V δ f k.succ x₁ i := fun i ↦ by
    simpa [vHalf] using congrArg (fun fn ↦ fn i) hv₁
  have htorKill : ∀ (x I : ι → EuclideanSpace ℝ (Fin 3)),
      (∑ i : ι, V i • cross3 (x i) (I i)) = 0 →
      (∑ i : ι, (ϱ i * V i * (2 * ϱ i)⁻¹) • cross3 (x i) (I i)) = 0 := fun x I htor ↦ by
    calc (∑ i : ι, (ϱ i * V i * (2 * ϱ i)⁻¹) • cross3 (x i) (I i))
        = ∑ i : ι, (1 / 2 : ℝ) • (V i • cross3 (x i) (I i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; field_simp [hϱ i]
      _ = (1 / 2 : ℝ) • ∑ i : ι, V i • cross3 (x i) (I i) := Finset.smul_sum.symm
      _ = 0 := by rw [htor, smul_zero]
  rw [angularMomentum_def, angularMomentum_def]
  have step1 : (∑ i : ι, (ϱ i * V i) • cross3 (x₁ i) (v₁ i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₁ i) (vHalf i) := by
    simp_rw [hv₁', map_add, LinearMap.map_smul, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [htorKill x₁ _ (sum_cross_avvInternalImpulseMinus_eq_zero g X V δ k.succ x₁ hcentral₁),
      add_zero]
  have step2 : (∑ i : ι, (ϱ i * V i) • cross3 (x₁ i) (vHalf i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (vHalf i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hx₁', LinearMap.map_add cross3 (x₀ i) (g.globalStep k • vHalf i), LinearMap.add_apply,
        LinearMap.map_smul cross3 (g.globalStep k) (vHalf i), LinearMap.smul_apply, cross3_self,
        smul_zero, add_zero]
  have step3 : (∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (vHalf i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (v₀ i) := by
    simp_rw [vHalf, map_add, LinearMap.map_smul, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [htorKill x₀ _ (sum_cross_avvInternalImpulsePlus_eq_zero g X V δ k.castSucc x₀ hcentral₀),
      add_zero]
  exact step1.trans (step2.trans step3)

/-- Multi-step discrete 3D angular momentum conservation along any conservative AVV trajectory
with central pairwise forces. -/
theorem angularMomentum_eq_of_avv (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin 3))
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x v : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin 3)}
    (hcentral : ∀ k : Fin (M + 1), ∀ i j,
      ∃ φ : ℝ, f i j (defBond (x k) i j) (refBond X i j) = φ • defBond (x k) i j)
    (havv : ∀ k : Fin M, IsAVVStep g ϱ V δ X f k 0 0
      (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ)) (k : Fin (M + 1)) :
    angularMomentum ϱ V (x k) (v k) = angularMomentum ϱ V (x 0) (v 0) := by
  have hind : ∀ n (hn : n < M + 1),
      angularMomentum ϱ V (x ⟨n, hn⟩) (v ⟨n, hn⟩) = angularMomentum ϱ V (x 0) (v 0) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (angularMomentum_eq_of_isAVVStep g hϱ X ⟨m, by omega⟩ (havv ⟨m, by omega⟩)
        (hcentral ⟨m, by omega⟩) (hcentral ⟨m + 1, hm⟩)).trans (ih (by omega))
  exact hind k.1 k.2

/-- **Synchronous reduction of AVV**: when all potentials share the global grid (`M_loc i = M`
and `localToGlobal i = id`) with uniform step size `h`, `avvStepDiscreteLagrangian` coincides
with `syncTrapezoidalDiscreteLagrangian` and `IsAVVStep` coincides with `IsSyncVVStep`. -/
theorem avv_reduces_to_syncVV (g : AsyncTimeGrid ι M) {h : ℝ}
    (hstep : ∀ k : Fin M, g.globalStep k = h)
    (hMloc : ∀ i : ι, g.M_loc i = M)
    (hloc : ∀ (i : ι) (τ : Fin (g.M_loc i + 1)), (g.localToGlobal i τ).1 = τ.1)
    (ϱ V δ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin M) (bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) :
    avvStepDiscreteLagrangian g ϱ V δ X π k.1 x₀ x₁ =
      syncTrapezoidalDiscreteLagrangian h ϱ V (internalPotentialEnergy X V δ π) x₀ x₁ ∧
    (IsAVVStep g ϱ V δ X f k bMinus bPlus x₀ v₀ x₁ v₁ ↔
      IsSyncVVStep h ϱ (dualHorizonInternalForce X V δ f) bMinus bPlus x₀ v₀ x₁ v₁) := by
  classical
  have hact : ∀ (m : Fin (M + 1)) (i : ι), i ∈ activePotentials g m := fun m i ↦ by
    rw [mem_activePotentials_iff]
    refine ⟨⟨m.1, by rw [hMloc i]; exact m.2⟩, Fin.ext ?_⟩
    exact hloc i _
  have hfwd : ∀ i : ι, forwardLocalStep g k.castSucc i = h := fun i ↦ by
    let τ : Fin (g.M_loc i) := ⟨k.1, by rw [hMloc i]; exact k.2⟩
    have hτ : g.localToGlobal i τ.castSucc = k.castSucc := Fin.ext (hloc i τ.castSucc)
    rw [← hτ, forwardLocalStep_eq_of_eq τ, AsyncTimeGrid.localStep_def,
      AsyncTimeGrid.localTime_def, AsyncTimeGrid.localTime_def]
    have hs1 : g.localToGlobal i τ.succ = k.succ := Fin.ext (hloc i τ.succ)
    rw [hτ, hs1, ← AsyncTimeGrid.globalStep_def, hstep k]
  have hbwd : ∀ i : ι, backwardLocalStep g k.succ i = h := fun i ↦ by
    let τ : Fin (g.M_loc i) := ⟨k.1, by rw [hMloc i]; exact k.2⟩
    have hτ : g.localToGlobal i τ.succ = k.succ := Fin.ext (hloc i τ.succ)
    rw [← hτ, backwardLocalStep_eq_of_eq τ, AsyncTimeGrid.localStep_def,
      AsyncTimeGrid.localTime_def, AsyncTimeGrid.localTime_def]
    have hs0 : g.localToGlobal i τ.castSucc = k.castSucc := Fin.ext (hloc i τ.castSucc)
    rw [hτ, hs0, ← AsyncTimeGrid.globalStep_def, hstep k]
  refine ⟨?_, ?_⟩
  · rw [avvStepDiscreteLagrangian_eq_of_lt, syncTrapezoidalDiscreteLagrangian_def, hstep k,
      internalPotentialEnergy_def, internalPotentialEnergy_def]
    have hs0 : (∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x₀ * V i) =
        (h / 2) * ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
          π i j (defBond x₀ i j) (refBond X i j) * V j * V i := by
      have huniv : activePotentials g k.castSucc = Finset.univ :=
        Finset.eq_univ_of_forall (hact k.castSucc)
      rw [huniv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hfwd i, localPotentialEnergy_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hs1 : (∑ i ∈ activePotentials g k.succ,
          (backwardLocalStep g k.succ i / 2) * localPotentialEnergy X V δ π i x₁ * V i) =
        (h / 2) * ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
          π i j (defBond x₁ i j) (refBond X i j) * V j * V i := by
      have huniv : activePotentials g k.succ = Finset.univ :=
        Finset.eq_univ_of_forall (hact k.succ)
      rw [huniv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbwd i, localPotentialEnergy_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs0, hs1]; ring
  · have himp0 : ∀ i, avvInternalImpulsePlus g X V δ f k.castSucc x₀ i =
        h • dualHorizonInternalForce X V δ f x₀ i := fun i ↦ by
      unfold avvInternalImpulsePlus
      have haf : activeFamily g X δ k.castSucc i = horizonFamily X δ i := by
        simp only [activeFamily, hact k.castSucc i, ↓reduceIte]
      have hadf : activeDualFamily g X δ k.castSucc i = dualHorizonFamily X δ i := by
        unfold activeDualFamily
        exact Finset.filter_true_of_mem fun j _ ↦ hact k.castSucc j
      rw [hfwd i, haf, hadf, dualHorizonInternalForce_def, smul_sub]
      congr 1
      simp_rw [hfwd, ← smul_smul]
      rw [← Finset.smul_sum]
    have himp1 : ∀ i, avvInternalImpulseMinus g X V δ f k.succ x₁ i =
        h • dualHorizonInternalForce X V δ f x₁ i := fun i ↦ by
      unfold avvInternalImpulseMinus
      have haf : activeFamily g X δ k.succ i = horizonFamily X δ i := by
        simp only [activeFamily, hact k.succ i, ↓reduceIte]
      have hadf : activeDualFamily g X δ k.succ i = dualHorizonFamily X δ i := by
        unfold activeDualFamily
        exact Finset.filter_true_of_mem fun j _ ↦ hact k.succ j
      rw [hbwd i, haf, hadf, dualHorizonInternalForce_def, smul_sub]
      congr 1
      simp_rw [hbwd, ← smul_smul]
      rw [← Finset.smul_sum]
    simp only [isAVVStep_iff, isSyncVVStep_iff, hstep k, himp0, himp1, smul_smul]
    have hcoeff : ∀ (ϱi : ℝ), (2 * ϱi)⁻¹ * h = h / (2 * ϱi) := fun ϱi ↦ by ring
    simp_rw [hcoeff]

end AsynchronousVelocityVerlet

end Papers.arxiv_2608_23121
