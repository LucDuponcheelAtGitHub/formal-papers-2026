module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Papers.arxiv_2608_25349.CantorSchedule
public import Papers.arxiv_2608_25349.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Hausdorff Dimension Bounds for the Strong $\Psi$-Rapid Game

Formalization of Section 2 of Mumtaz Hussain and David Simmons,
*Well and badly approximable sets, and rapid winning* (`arXiv:2608.25349`), establishing
Hausdorff dimension lower bounds for strong $\Psi$-rapid winning sets on $\mathbb{R}$:
- **Cantor play tree and Frostman measure**: for any separated template of $m \ge 2$ legal Bob
  replies inside $[-1, 1]$ of radius $\beta$, Bob's branching tree against Alice's winning strategy
  $\sigma$ induces a continuous coding map into $S$ whose uniform Bernoulli pushforward is an
  $s$-Frostman probability measure for every $0 < s < \frac{\Delta_\beta}{1 + \omega}$.
- **Main theorems**: `proposition_dimension_general`, `proposition_dimension_fixed_beta`, and
  `proposition_dimension` (`\label{prop:dimension}`), together with
  `isStrongPsiRapidWinningOn_rpowGauge_of_comp` and `corollary_gauge_comparable`
  (`\label{cor:gauge-comparable}`).

## Source correspondence

- Section 2 (`arXiv:2608.25349`): `\label{prop:dimension}` (`proposition_dimension_general`,
  `proposition_dimension_fixed_beta`, `proposition_dimension`) and `\label{cor:gauge-comparable}`
  (`corollary_gauge_comparable`).

## Formalization notes

See `Papers.«arxiv-2608.25349».CantorSchedule` (`not_exists_disjoint_closedBalls_packCount_alpha0`)
and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_25349

/-! ### Separated Templates, Cantor Play Tree, and Frostman Measure -/

section CantorConstruction

private def templateBall (c : ℕ → ℝ) (y r' β : ℝ) (k : ℕ) : RapidBall ℝ :=
  ⟨y + r' * c k, β * r'⟩

private theorem templateBall_toSet_subset {c : ℕ → ℝ} {y r' β : ℝ} {k : ℕ}
    (hc : |c k| + β ≤ 1) (hr' : 0 ≤ r') :
    (templateBall c y r' β k).toSet ⊆ Metric.closedBall y r' := by
  intro x hx
  rw [RapidBall.mem_toSet_iff, Real.dist_eq] at hx
  rw [Metric.mem_closedBall, Real.dist_eq]; dsimp [templateBall] at hx
  calc |x - y| = |(x - (y + r' * c k)) + r' * c k| := by ring_nf
    _ ≤ |x - (y + r' * c k)| + |r' * c k| := abs_add_le _ _
    _ = |x - (y + r' * c k)| + r' * |c k| := by rw [abs_mul, abs_of_nonneg hr']
    _ ≤ β * r' + r' * |c k| := add_le_add_left hx _
    _ ≤ 1 * r' := by
        rw [show β * r' + r' * |c k| = (|c k| + β) * r' by ring]
        exact mul_le_mul_of_nonneg_right hc hr'
    _ = r' := one_mul r'

private theorem templateBall_sep {c : ℕ → ℝ} {y r' β δ : ℝ} {j k : ℕ}
    (hsep : 2 * β + δ ≤ |c j - c k|) (hr' : 0 ≤ r')
    {x z : ℝ} (hx : x ∈ (templateBall c y r' β j).toSet)
    (hz : z ∈ (templateBall c y r' β k).toSet) :
    δ * r' ≤ |x - z| := by
  rw [RapidBall.mem_toSet_iff, Real.dist_eq] at hx hz; dsimp [templateBall] at hx hz
  have htri : r' * |c j - c k| ≤ |x - z| + |x - (y + r' * c j)| + |z - (y + r' * c k)| := by
    calc r' * |c j - c k| = |r' * (c j - c k)| := by rw [abs_mul, abs_of_nonneg hr']
      _ = |(x - z) - (x - (y + r' * c j)) + (z - (y + r' * c k))| := congrArg abs (by ring)
      _ ≤ |(x - z) - (x - (y + r' * c j))| + |z - (y + r' * c k)| := abs_add_le _ _
      _ ≤ |x - z| + |x - (y + r' * c j)| + |z - (y + r' * c k)| :=
          add_le_add_left (abs_sub _ _) _
  linarith [mul_le_mul_of_nonneg_right hsep hr']

private theorem exists_separated_template {m : ℕ} {β : ℝ} (hm : 2 ≤ m) (hβ0 : 0 < β)
    (hpack : ∃ B : Fin m → RapidBall ℝ,
      Pairwise (fun j k ↦ Disjoint (B j).toSet (B k).toSet) ∧
      ∀ k : Fin m, (B k).toSet ⊆ Metric.closedBall (0 : ℝ) 1 ∧ β ≤ (B k).radius) :
    β < 1 ∧ ∃ (c : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ k < m, |c k| + β ≤ 1) ∧
      (∀ j < m, ∀ k < m, j ≠ k → 2 * β + δ ≤ |c j - c k|) := by
  obtain ⟨B, hdisj, hsub⟩ := hpack
  let c : ℕ → ℝ := fun k ↦ if hk : k < m then (B ⟨k, hk⟩).center else 0
  have hc_eq : ∀ k (hk : k < m), c k = (B ⟨k, hk⟩).center := fun k hk ↦ by simp [c, hk]
  have hc_bound : ∀ k < m, |c k| + β ≤ 1 := fun k hk ↦ by
    rw [hc_eq k hk]
    have hplus : (B ⟨k, hk⟩).center + β ∈ Metric.closedBall (0 : ℝ) 1 := by
      refine (hsub ⟨k, hk⟩).1 (RapidBall.mem_toSet_iff.mpr ?_)
      rw [Real.dist_eq]; simp [abs_of_pos hβ0, (hsub ⟨k, hk⟩).2]
    have hminus : (B ⟨k, hk⟩).center - β ∈ Metric.closedBall (0 : ℝ) 1 := by
      refine (hsub ⟨k, hk⟩).1 (RapidBall.mem_toSet_iff.mpr ?_)
      rw [Real.dist_eq, show (B ⟨k, hk⟩).center - β - (B ⟨k, hk⟩).center = -β by ring,
        abs_neg, abs_of_pos hβ0]
      exact (hsub ⟨k, hk⟩).2
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hplus hminus
    linarith [abs_le.mpr (⟨by linarith, by linarith⟩ :
      -(1 - β) ≤ (B ⟨k, hk⟩).center ∧ (B ⟨k, hk⟩).center ≤ 1 - β)]
  have hpair_pos : ∀ j (hj : j < m) k (hk : k < m), j ≠ k → 0 < |c j - c k| - 2 * β := by
    intro j hj k hk hjk; rw [hc_eq j hj, hc_eq k hk]; by_contra hle; push Not at hle
    let mid := ((B ⟨j, hj⟩).center + (B ⟨k, hk⟩).center) / 2
    have hmj : mid ∈ (B ⟨j, hj⟩).toSet := by
      rw [RapidBall.mem_toSet_iff, Real.dist_eq]
      have heq : mid - (B ⟨j, hj⟩).center = -((B ⟨j, hj⟩).center - (B ⟨k, hk⟩).center) / 2 := by
        dsimp [mid]; ring
      rw [heq, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]; linarith [(hsub ⟨j, hj⟩).2]
    have hmk : mid ∈ (B ⟨k, hk⟩).toSet := by
      rw [RapidBall.mem_toSet_iff, Real.dist_eq]
      have heq : mid - (B ⟨k, hk⟩).center = ((B ⟨j, hj⟩).center - (B ⟨k, hk⟩).center) / 2 := by
        dsimp [mid]; ring
      rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [(hsub ⟨k, hk⟩).2]
    exact Set.disjoint_left.mp (hdisj fun h ↦ hjk (congrArg Fin.val h)) hmj hmk
  have hβ1 : β < 1 := by
    linarith [hpair_pos 0 (by omega) 1 (by omega) (by omega),
      hc_bound 0 (by omega), hc_bound 1 (by omega), abs_sub (c 0) (c 1)]
  let pairs : Finset (Fin m × Fin m) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      fun h ↦ by simpa using congrArg Fin.val h⟩⟩
  let δ := pairs.inf' hpairs_ne fun p ↦ |c p.1 - c p.2| - 2 * β
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hpairs_ne (fun p : Fin m × Fin m ↦ |c p.1 - c p.2| - 2 * β)
  have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [hp₀_eq]
    exact hpair_pos p₀.1 p₀.1.isLt p₀.2 p₀.2.isLt
      (Fin.val_ne_of_ne (Finset.mem_filter.mp hp₀_mem).2)
  refine ⟨hβ1, c, δ, hδ_pos, hc_bound, fun j hj k hk hjk ↦ ?_⟩
  have hmem : ((⟨j, hj⟩ : Fin m), (⟨k, hk⟩ : Fin m)) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      fun h ↦ hjk (congrArg Fin.val h)⟩
  linarith [Finset.inf'_le (f := fun p : Fin m × Fin m ↦ |c p.1 - c p.2| - 2 * β) hmem]

private noncomputable def treePlay (σ : AliceStrategy ℝ) (c : ℕ → ℝ) (a₀ b₀ ω β α₀ : ℝ)
    (m : ℕ) : (n : ℕ) → (Fin n → Fin m) → (Fin (n + 1) → BobMove ℝ) × (Fin n → AliceMove ℝ)
  | 0, _ => (fun _ ↦ ⟨⟨(a₀ + b₀) / 2, (b₀ - a₀) / 2⟩, α₀⟩, Fin.elim0)
  | n + 1, w =>
      let prev := treePlay σ c a₀ b₀ ω β α₀ m n (Fin.init w)
      let aLast := σ n prev.1 prev.2
      let bBall := templateBall c aLast.center aLast.radius β (w (Fin.last n))
      let ρ₀ := (b₀ - a₀) / 2
      let αNext := if isMicroRound ω β α₀ ρ₀ m (n + 1) then
        microEta ω β α₀ ρ₀ m (n + 1) * bBall.radius ^ ω else α₀
      (Fin.snoc prev.1 ⟨bBall, αNext⟩, Fin.snoc prev.2 aLast)

private noncomputable def bobSeq (σ : AliceStrategy ℝ) (c : ℕ → ℝ) (a₀ b₀ ω β α₀ : ℝ) (m : ℕ)
    (w : ℕ → Fin m) (n : ℕ) : BobMove ℝ :=
  (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).1 (Fin.last n)

private theorem fin_init_prefix {m : ℕ} (w : ℕ → Fin m) (n : ℕ) :
    Fin.init (fun i : Fin (n + 1) ↦ w i) = (fun i : Fin n ↦ w i) := by ext; rfl

private theorem treePlay_fst_eq_bobSeq (σ : AliceStrategy ℝ) (c : ℕ → ℝ) (a₀ b₀ ω β α₀ : ℝ)
    (m : ℕ) (w : ℕ → Fin m) (n : ℕ) (k : Fin (n + 1)) :
    (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).1 k =
      bobSeq σ c a₀ b₀ ω β α₀ m w k := by
  induction n with
  | zero => fin_cases k; rfl
  | succ n ih =>
    refine Fin.lastCases rfl (fun j ↦ ?_) k
    dsimp [treePlay]; rw [Fin.snoc_castSucc, fin_init_prefix]; exact ih j

private theorem treePlay_snd_eq_aliceMovesOfSeq (σ : AliceStrategy ℝ) (c : ℕ → ℝ)
    (a₀ b₀ ω β α₀ : ℝ) (m : ℕ) (w : ℕ → Fin m) (n : ℕ) (k : Fin n) :
    (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).2 k =
      aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ k
    · dsimp [treePlay]; rw [Fin.snoc_last, fin_init_prefix, aliceMovesOfSeq_apply]
      rw [funext (treePlay_fst_eq_bobSeq σ c a₀ b₀ ω β α₀ m w n), funext ih]
    · intro j; dsimp [treePlay]; rw [Fin.snoc_castSucc, fin_init_prefix]; exact ih j

private theorem bobSeq_zero (σ : AliceStrategy ℝ) (c : ℕ → ℝ) (a₀ b₀ ω β α₀ : ℝ) (m : ℕ)
    (w : ℕ → Fin m) :
    bobSeq σ c a₀ b₀ ω β α₀ m w 0 = ⟨⟨(a₀ + b₀) / 2, (b₀ - a₀) / 2⟩, α₀⟩ := rfl

private theorem bobSeq_succ (σ : AliceStrategy ℝ) (c : ℕ → ℝ) (a₀ b₀ ω β α₀ : ℝ) (m : ℕ)
    (w : ℕ → Fin m) (n : ℕ) :
    bobSeq σ c a₀ b₀ ω β α₀ m w (n + 1) =
      let aLast := aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) n
      let bBall := templateBall c aLast.center aLast.radius β (w n)
      let ρ₀ := (b₀ - a₀) / 2
      ⟨bBall, if isMicroRound ω β α₀ ρ₀ m (n + 1) then
        microEta ω β α₀ ρ₀ m (n + 1) * bBall.radius ^ ω else α₀⟩ := by
  dsimp [bobSeq, treePlay]; rw [Fin.snoc_last, fin_init_prefix]
  have ha : σ n (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).1
      (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).2 =
      aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) n := by
    rw [funext (treePlay_fst_eq_bobSeq σ c a₀ b₀ ω β α₀ m w n),
      funext (treePlay_snd_eq_aliceMovesOfSeq σ c a₀ b₀ ω β α₀ m w n), aliceMovesOfSeq_apply]
  rw [ha]

private theorem bobSeq_congr_prefix (σ : AliceStrategy ℝ) (c : ℕ → ℝ) (a₀ b₀ ω β α₀ : ℝ)
    (m : ℕ) {w w' : ℕ → Fin m} {n : ℕ} (h : ∀ i < n, w i = w' i) :
    bobSeq σ c a₀ b₀ ω β α₀ m w n = bobSeq σ c a₀ b₀ ω β α₀ m w' n := by
  have hp : (fun i : Fin n ↦ w i) = (fun i : Fin n ↦ w' i) := funext fun i ↦ h i.val i.isLt
  dsimp [bobSeq]; rw [hp]

private theorem aliceMovesOfSeq_congr_prefix (σ : AliceStrategy ℝ) (c : ℕ → ℝ)
    (a₀ b₀ ω β α₀ : ℝ) (m : ℕ) {w w' : ℕ → Fin m} {n : ℕ} (h : ∀ i < n, w i = w' i) :
    aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) n =
      aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w') n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [aliceMovesOfSeq_apply, aliceMovesOfSeq_apply]
    rw [funext fun i : Fin (n + 1) ↦ bobSeq_congr_prefix σ c a₀ b₀ ω β α₀ m
      (fun j hj ↦ h j (lt_of_lt_of_le hj (Nat.le_of_lt_succ i.isLt))),
      funext fun k : Fin n ↦ ih k.val k.isLt (fun j hj ↦ h j (hj.trans k.isLt))]

private theorem bobSeq_radius_congr_prefix (σ : AliceStrategy ℝ) (c : ℕ → ℝ)
    (a₀ b₀ ω β α₀ : ℝ) (m : ℕ) {w w' : ℕ → Fin m} {n : ℕ} (h : ∀ i, i + 1 < n → w i = w' i) :
    (bobSeq σ c a₀ b₀ ω β α₀ m w n).radius = (bobSeq σ c a₀ b₀ ω β α₀ m w' n).radius := by
  rcases n with _ | d
  · rfl
  · rw [bobSeq_succ, bobSeq_succ]; dsimp [templateBall]
    rw [aliceMovesOfSeq_congr_prefix σ c a₀ b₀ ω β α₀ m (fun i hi ↦ h i (Nat.succ_lt_succ hi))]

private theorem aliceStep_radius_le {bm : BobMove ℝ} {am : AliceMove ℝ}
    (hstep : IsLegalAliceStep bm am) : am.radius ≤ bm.radius := by
  rw [isLegalAliceStep_iff] at hstep
  have hplus : am.center + am.radius ∈ bm.toSet := hstep.1 (by
    rw [AliceMove.mem_toSet_iff, Real.dist_eq]; simp [abs_of_nonneg hstep.2.2.le])
  have hminus : am.center - am.radius ∈ bm.toSet := hstep.1 (by
    rw [AliceMove.mem_toSet_iff, Real.dist_eq,
      show am.center - am.radius - am.center = -am.radius by ring,
      abs_neg, abs_of_nonneg hstep.2.2.le])
  rw [BobMove.mem_toSet_iff, Real.dist_eq, abs_le] at hplus hminus; linarith

private theorem isLegalPlay_and_radius_bounds {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hβ0 : 0 < β) (hα₀0 : 0 < α₀) (hα₀α : α₀ < α)
    (hc : ∀ k < m, |c k| + β ≤ 1) {σ : AliceStrategy ℝ}
    (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ) (w : ℕ → Fin m) :
    let ρ₀ := (b₀ - a₀) / 2
    let B := bobSeq σ c a₀ b₀ ω β α₀ m w
    let A := aliceMovesOfSeq σ B
    IsLegalPlay α β (Set.Icc a₀ b₀) B A ∧
      ∀ n : ℕ, modelRadius ω β α₀ ρ₀ m n ≤ (B n).radius ∧ (B n).radius ≤ β ^ n * ρ₀ := by
  intro ρ₀ B A
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  have hinit : IsLegalBobInit α (Set.Icc a₀ b₀) (B 0) := by
    rw [isLegalBobInit_iff]; refine ⟨fun x hx ↦ ?_, hρ₀, hα₀0, hα₀α⟩
    rw [BobMove.mem_toSet_iff, Real.dist_eq] at hx
    have hx' : |x - (a₀ + b₀) / 2| ≤ (b₀ - a₀) / 2 := hx
    rw [abs_le] at hx'; exact ⟨by linarith, by linarith⟩
  suffices hrec : ∀ n : ℕ, IsLegalAliceStep (B n) (A n) ∧ IsLegalBobNext α β (A n) (B (n + 1)) ∧
      modelRadius ω β α₀ ρ₀ m n ≤ (B n).radius ∧ (B n).radius ≤ β ^ n * ρ₀ by
    exact ⟨isLegalPlay_iff.mpr ⟨hinit, fun n ↦ (hrec n).1, fun n ↦ (hrec n).2.1⟩,
      fun n ↦ (hrec n).2.2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrad_n : modelRadius ω β α₀ ρ₀ m n ≤ (B n).radius ∧ (B n).radius ≤ β ^ n * ρ₀ := by
      rcases n with _ | n
      · simp [B, bobSeq_zero, modelRadius_zero, ρ₀]
      · obtain ⟨hA_n, _, hlo_n, hhi_n⟩ := ih n (Nat.lt_succ_self n)
        have hA_n' := isLegalAliceStep_iff.mp hA_n
        have hstep_eq := bobSeq_succ σ c a₀ b₀ ω β α₀ m w n
        have hrad_eq : (B (n + 1)).radius = β * (A n).radius := by dsimp [B]; rw [hstep_eq]; rfl
        have hA_rad_le := aliceStep_radius_le hA_n
        have hlo : modelRadius ω β α₀ ρ₀ m (n + 1) ≤ (B (n + 1)).radius := by
          cases hm : isMicroRound ω β α₀ ρ₀ m n with
          | false =>
            rw [modelRadius_step_ord hm, hrad_eq]
            have hα_eq : (B n).alpha = α₀ := by
              rcases n with _ | n'
              · rfl
              · dsimp [B]; rw [bobSeq_succ]; dsimp
                have hm' : isMicroRound ω β α₀ ((b₀ - a₀) / 2) m (n' + 1) = false := hm
                simp [hm']
            have h1 : α₀ * modelRadius ω β α₀ ρ₀ m n ≤ (A n).radius := by
              calc α₀ * modelRadius ω β α₀ ρ₀ m n
                  ≤ α₀ * (B n).radius := mul_le_mul_of_nonneg_left hlo_n hα₀0.le
                _ = (B n).alpha * (B n).radius := by rw [hα_eq]
                _ ≤ (A n).radius := hA_n'.2.1
            nlinarith
          | true =>
            rw [modelRadius_step_micro hm, hrad_eq]
            have hα_eq : (B n).alpha = microEta ω β α₀ ρ₀ m n * (B n).radius ^ ω := by
              rcases n with _ | n'
              · rw [isMicroRound_zero] at hm; exact absurd hm (by decide)
              · dsimp [B]; rw [bobSeq_succ]; dsimp
                have hm' : isMicroRound ω β α₀ ((b₀ - a₀) / 2) m (n' + 1) = true := hm
                simp [hm', ρ₀]
            have hrM := modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m n
            have hrBn : 0 < (B n).radius := hrM.trans_le hlo_n
            have hrpow_le : modelRadius ω β α₀ ρ₀ m n ^ (1 + ω) ≤ (B n).radius ^ (1 + ω) :=
              Real.rpow_le_rpow hrM.le hlo_n (by linarith)
            have hrpow_eq : (B n).radius ^ (1 + ω) = (B n).radius ^ ω * (B n).radius := by
              rw [Real.rpow_add hrBn, Real.rpow_one, mul_comm]
            have heta_pos := microEta_pos (ω := ω) hβ0 hα₀0 hρ₀ m n
            have h1 : microEta ω β α₀ ρ₀ m n * modelRadius ω β α₀ ρ₀ m n ^ (1 + ω) ≤
                (A n).radius := by
              calc microEta ω β α₀ ρ₀ m n * modelRadius ω β α₀ ρ₀ m n ^ (1 + ω)
                  ≤ microEta ω β α₀ ρ₀ m n * (B n).radius ^ (1 + ω) :=
                    mul_le_mul_of_nonneg_left hrpow_le heta_pos.le
                _ = (B n).alpha * (B n).radius := by rw [hα_eq, hrpow_eq]; ring
                _ ≤ (A n).radius := hA_n'.2.1
            nlinarith
        exact ⟨hlo, by rw [hrad_eq, pow_succ']; nlinarith⟩
    have hA_step : IsLegalAliceStep (B n) (A n) := by
      have htree_eq : A n = σ n (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).1
          (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).2 := by
        dsimp [A]; rw [aliceMovesOfSeq_apply]
        exact congrArg₂ (σ n)
          (funext fun i ↦ (treePlay_fst_eq_bobSeq σ c a₀ b₀ ω β α₀ m w n i).symm)
          (funext fun j ↦ (treePlay_snd_eq_aliceMovesOfSeq σ c a₀ b₀ ω β α₀ m w n j).symm)
      rw [htree_eq]
      have hleg := isLegalAliceStrategy_iff.mp hσ n
        (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).1
        (treePlay σ c a₀ b₀ ω β α₀ m n (fun i : Fin n ↦ w i)).2
        (by rw [treePlay_fst_eq_bobSeq]; exact hinit)
        (fun k ↦ by
          rw [treePlay_fst_eq_bobSeq, treePlay_snd_eq_aliceMovesOfSeq]; exact (ih k.val k.isLt).1)
        (fun k ↦ by
          rw [treePlay_fst_eq_bobSeq, treePlay_snd_eq_aliceMovesOfSeq]
          exact (ih k.val k.isLt).2.1)
      rwa [treePlay_fst_eq_bobSeq] at hleg
    have hA_step' := isLegalAliceStep_iff.mp hA_step
    have hB_next : IsLegalBobNext α β (A n) (B (n + 1)) := by
      rw [isLegalBobNext_iff]
      have hstep_eq := bobSeq_succ σ c a₀ b₀ ω β α₀ m w n
      have hrad_n1 : (B (n + 1)).radius = β * (A n).radius := by dsimp [B]; rw [hstep_eq]; rfl
      have hrad_n1_ub : (templateBall c (A n).center (A n).radius β (w n)).radius ≤
          β ^ (n + 1) * ρ₀ := by
        have hA_le := aliceStep_radius_le hA_step
        dsimp [templateBall]; rw [pow_succ']; nlinarith [hrad_n.2]
      refine ⟨?_, by rw [hrad_n1], by rw [hrad_n1]; exact mul_pos hβ0 hA_step'.2.2, ?_, ?_⟩
      · intro x hx
        rw [BobMove.toSet_def] at hx; dsimp [B] at hx; rw [hstep_eq] at hx
        rw [AliceMove.toSet_def, RapidBall.toSet_def]
        exact templateBall_toSet_subset (hc (w n).val (w n).isLt) hA_step'.2.2.le hx
      · dsimp [B]; rw [hstep_eq]; dsimp; split_ifs with hm
        · exact mul_pos (microEta_pos hβ0 hα₀0 hρ₀ m _)
            (Real.rpow_pos_of_pos (by dsimp [templateBall]; exact mul_pos hβ0 hA_step'.2.2) ω)
        · exact hα₀0
      · dsimp [B]; rw [hstep_eq]; dsimp; split_ifs with hm
        · exact microEta_rpow_lt_alpha hω hβ0 hα₀0 hα₀α hρ₀
            (by dsimp [templateBall]; exact mul_nonneg hβ0.le hA_step'.2.2.le)
            m (n + 1) hrad_n1_ub hm
        · exact hα₀α
    exact ⟨hA_step, hB_next, hrad_n⟩

private theorem tendsto_bobSeq_radius {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hc : ∀ k < m, |c k| + β ≤ 1)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ) (w : ℕ → Fin m) :
    Tendsto (fun n ↦ (bobSeq σ c a₀ b₀ ω β α₀ m w n).radius) atTop (𝓝 0) := by
  have hbounds := isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w
  have hρ₀ : 0 < (b₀ - a₀) / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ β ^ n * ((b₀ - a₀) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const ((b₀ - a₀) / 2)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ (hbounds.2 n).2) hlim
  exact (modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m n).le.trans (hbounds.2 n).1

private theorem isPsiRapidPlay_bobSeq {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hc : ∀ k < m, |c k| + β ≤ 1)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ) (w : ℕ → Fin m) :
    IsPsiRapidPlay (rpowGauge ω) (bobSeq σ c a₀ b₀ ω β α₀ m w) := by
  set ρ₀ := (b₀ - a₀) / 2; set B := bobSeq σ c a₀ b₀ ω β α₀ m w
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  have hbounds := isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w
  have hplay' := isLegalPlay_iff.mp hbounds.1
  refine (isPsiRapidPlay_iff_of_eventually_nonneg
    (Filter.Eventually.of_forall fun n ↦ ?_)).mpr (fun ε hε ↦ ?_)
  · have hrn : 0 < (B n).radius :=
      (modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m n).trans_le (hbounds.2 n).1
    have hαn : 0 < (B n).alpha := by
      rcases n with _ | n
      · exact hα₀0
      · exact (isLegalBobNext_iff.mp (hplay'.2.2 n)).2.2.2.1
    exact div_nonneg hαn.le (rpowGauge_nonneg ω hrn.le)
  · rw [frequently_atTop]; intro N
    obtain ⟨n, hn_ge, hn_pos, hmicro, hη_lt⟩ :=
      frequently_isMicroRound_and_microEta_lt hω hβ0 hβ1 hα₀0 (hα₀α.trans hα1) hρ₀ hε m N
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hαn : (B (k + 1)).alpha = microEta ω β α₀ ρ₀ m (k + 1) * (B (k + 1)).radius ^ ω := by
      dsimp [B]; rw [bobSeq_succ]; dsimp
      have hmicro' : isMicroRound ω β α₀ ((b₀ - a₀) / 2) m (k + 1) = true := hmicro
      simp [hmicro', ρ₀]
    have hrn : 0 < (B (k + 1)).radius :=
      (modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m (k + 1)).trans_le (hbounds.2 (k + 1)).1
    have hdiv_eq : (B (k + 1)).alpha / rpowGauge ω (B (k + 1)).radius =
        microEta ω β α₀ ρ₀ m (k + 1) := by
      rw [hαn, rpowGauge_def, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hrn ω).ne']
    exact ⟨k + 1, hn_ge, hdiv_eq ▸ hη_lt.le⟩

private noncomputable def codingMap {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hc : ∀ k < m, |c k| + β ≤ 1)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ) (w : ℕ → Fin m) : ℝ :=
  ((isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w).1.existsUnique_iInter_toSet
    (tendsto_bobSeq_radius hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w)).choose

private theorem codingMap_mem_toSet {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hc : ∀ k < m, |c k| + β ≤ 1)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ)
    (w : ℕ → Fin m) (n : ℕ) :
    codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w ∈ (bobSeq σ c a₀ b₀ ω β α₀ m w n).toSet :=
  mem_iInter.mp ((isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w
    ).1.existsUnique_iInter_toSet
    (tendsto_bobSeq_radius hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w)).choose_spec.1 n

private theorem codingMap_mem_target {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {c : ℕ → ℝ} {S : Set ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hc : ∀ k < m, |c k| + β ≤ 1)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ)
    (hwin : ∀ B : ℕ → BobMove ℝ,
      IsLegalPlay α β (Set.Icc a₀ b₀) B (aliceMovesOfSeq σ B) → AliceWinsPlay (rpowGauge ω) S B)
    (w : ℕ → Fin m) :
    codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w ∈ S := by
  have hplay := (isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w).1
  have hrad := tendsto_bobSeq_radius hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w
  have hrap := isPsiRapidPlay_bobSeq hab hω hα1 hβ0 hβ1 hα₀0 hα₀α hc hσ w
  rcases aliceWinsPlay_iff.mp (hwin _ hplay) with h1 | h2 | ⟨x, hx_inter, hxS⟩
  · exact absurd hrad h1
  · exact absurd hrap h2
  · rwa [show codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w = x from
      ((hplay.existsUnique_iInter_toSet hrad).choose_spec.2 x hx_inter).symm]

private theorem continuous_codingMap {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hc : ∀ k < m, |c k| + β ≤ 1)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ) :
    Continuous (codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ) := by
  set f := codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ
  rw [continuous_iff_continuousAt]; intro w
  change Tendsto f (𝓝 w) (𝓝 (f w)); rw [Metric.tendsto_nhds]; intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (β ^ n * ((b₀ - a₀) / 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const
      ((b₀ - a₀) / 2)).const_mul 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hε))
  have hopen : IsOpen {w' : ℕ → Fin m | ∀ i ∈ Finset.range N, w' i = w i} := by
    have : {w' : ℕ → Fin m | ∀ i ∈ Finset.range N, w' i = w i} =
        ⋂ i ∈ Finset.range N, (fun w' : ℕ → Fin m ↦ w' i) ⁻¹' {w i} := by ext; simp
    rw [this]
    exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete ({w i} : Set (Fin m))).preimage
      (continuous_apply i)
  refine Filter.mem_of_superset (hopen.mem_nhds fun i _ ↦ rfl) fun w' hw' ↦ ?_
  change dist (f w') (f w) < ε
  have hB_eq : bobSeq σ c a₀ b₀ ω β α₀ m w' N = bobSeq σ c a₀ b₀ ω β α₀ m w N :=
    bobSeq_congr_prefix σ c a₀ b₀ ω β α₀ m fun i hi ↦ hw' i (Finset.mem_range.mpr hi)
  have hx' : f w' ∈ (bobSeq σ c a₀ b₀ ω β α₀ m w N).toSet := by
    rw [← hB_eq]; exact codingMap_mem_toSet hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w' N
  have hx : f w ∈ (bobSeq σ c a₀ b₀ ω β α₀ m w N).toSet :=
    codingMap_mem_toSet hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w N
  rw [BobMove.mem_toSet_iff] at hx' hx
  have hbounds := isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w
  have hρ₀ : 0 < (b₀ - a₀) / 2 := by linarith
  have hN_lt : 2 * (β ^ N * ((b₀ - a₀) / 2)) < ε := by
    have hb := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hb
  calc dist (f w') (f w)
      ≤ dist (f w') (bobSeq σ c a₀ b₀ ω β α₀ m w N).center +
          dist (f w) (bobSeq σ c a₀ b₀ ω β α₀ m w N).center := dist_triangle_right _ _ _
    _ ≤ (bobSeq σ c a₀ b₀ ω β α₀ m w N).radius +
          (bobSeq σ c a₀ b₀ ω β α₀ m w N).radius := add_le_add hx' hx
    _ = 2 * (bobSeq σ c a₀ b₀ ω β α₀ m w N).radius := by ring
    _ ≤ 2 * (β ^ N * ((b₀ - a₀) / 2)) := mul_le_mul_of_nonneg_left (hbounds.2 N).2 zero_le_two
    _ < ε := hN_lt

private theorem dist_codingMap_ge_of_split {a₀ b₀ ω α β α₀ δ : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hc : ∀ k < m, |c k| + β ≤ 1)
    (hsep : ∀ j < m, ∀ k < m, j ≠ k → 2 * β + δ ≤ |c j - c k|)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ)
    {w w' : ℕ → Fin m} {d : ℕ} (hpre : ∀ i < d, w i = w' i) (hne : w d ≠ w' d) :
    (δ / β) * (bobSeq σ c a₀ b₀ ω β α₀ m w (d + 1)).radius ≤
      dist (codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w)
        (codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w') := by
  have hA_eq : aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w') d =
      aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d :=
    aliceMovesOfSeq_congr_prefix σ c a₀ b₀ ω β α₀ m fun i hi ↦ (hpre i hi).symm
  have hx : codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w ∈
      (templateBall c (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d).center
        (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d).radius β (w d)).toSet := by
    have hm := codingMap_mem_toSet hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w (d + 1)
    rw [BobMove.toSet_def] at hm; rw [bobSeq_succ] at hm; exact hm
  have hx' : codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w' ∈
      (templateBall c (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d).center
        (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d).radius β (w' d)).toSet := by
    have hm := codingMap_mem_toSet hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w' (d + 1)
    rw [BobMove.toSet_def] at hm; rw [bobSeq_succ, hA_eq] at hm; exact hm
  have hplay := isLegalPlay_iff.mp (isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w).1
  have hA_pos : 0 ≤ (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d).radius :=
    (isLegalAliceStep_iff.mp (hplay.2.1 d)).2.2.le
  have hrad_eq : (bobSeq σ c a₀ b₀ ω β α₀ m w (d + 1)).radius =
      β * (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d).radius := by rw [bobSeq_succ]; rfl
  have hmul : (δ / β) * (bobSeq σ c a₀ b₀ ω β α₀ m w (d + 1)).radius =
      δ * (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w) d).radius := by
    rw [hrad_eq]; field_simp [hβ0.ne']
  rw [Real.dist_eq, hmul]
  exact templateBall_sep (hsep (w d).val (w d).isLt (w' d).val (w' d).isLt
    (Fin.val_ne_of_ne hne)) hA_pos hx hx'

private noncomputable def uniformFinMeasure (m : ℕ) : Measure (Fin m) :=
  ((m : ℝ≥0∞)⁻¹) • Measure.count

private instance instIsProbabilityMeasure_uniformFinMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (uniformFinMeasure m) := by
  refine ⟨?_⟩; have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [uniformFinMeasure, Measure.count_univ,
    ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top m)]

private noncomputable def uniformWordMeasure (m : ℕ) : Measure (ℕ → Fin m) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure m)

private instance instIsProbabilityMeasure_uniformWordMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (uniformWordMeasure m) := by
  dsimp [uniformWordMeasure]; infer_instance

private theorem uniformWordMeasure_cylinder {m : ℕ} [NeZero m] (k : ℕ) (v : Fin k → Fin m) :
    uniformWordMeasure m {w : ℕ → Fin m | ∀ i : Fin k, w i = v i} = ((m : ℝ≥0∞)⁻¹) ^ k := by
  have hset : {w : ℕ → Fin m | ∀ i : Fin k, w i = v i} =
      Set.pi (Finset.range k)
        (fun i ↦ if hi : i < k then ({v ⟨i, hi⟩} : Set (Fin m)) else Set.univ) := by
    ext w; simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h i ↦ by simpa [i.isLt] using h i.val i.isLt⟩
  rw [uniformWordMeasure, hset, Measure.infinitePi_pi]
  · calc ∏ i ∈ Finset.range k,
          uniformFinMeasure m (if hi : i < k then {v ⟨i, hi⟩} else univ)
        = ∏ _i ∈ Finset.range k, (m : ℝ≥0∞)⁻¹ :=
          Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi, uniformFinMeasure]
      _ = ((m : ℝ≥0∞)⁻¹) ^ k := by simp
  · intro _ _; exact MeasurableSet.of_discrete

private theorem isFrostmanMeasure_map_codingMap {a₀ b₀ ω α β α₀ δ s : ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hm2 : 2 ≤ m) (hδ0 : 0 < δ)
    (hc : ∀ k < m, |c k| + β ≤ 1)
    (hsep : ∀ j < m, ∀ k < m, j ≠ k → 2 * β + δ ≤ |c j - c k|)
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β (Set.Icc a₀ b₀) σ) (hs0 : 0 < s)
    (hs : s < (Real.log (m : ℝ) / Real.log (1 / (α₀ * β))) / (1 + ω)) :
    let f := codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ
    let μ : Measure ℝ := (uniformWordMeasure m).map f
    ∃ (C : ℝ≥0∞) (r₀ : ℝ≥0), 0 < r₀ ∧ IsFrostmanMeasure μ s C r₀ := by
  intro f μ
  have hm_ne0 : NeZero m := ⟨by omega⟩
  have hρ₀ : 0 < (b₀ - a₀) / 2 := by linarith
  have hα₀1 : α₀ < 1 := hα₀α.trans hα1
  obtain ⟨N₀, hN₀1, hN₀⟩ :=
    eventually_inv_pow_le_modelRadius_rpow hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ hm2 hs
  set κ : ℝ := δ / (2 * β)
  have hκ0 : 0 < κ := div_pos hδ0 (by positivity)
  let r₀Real : ℝ := κ * modelRadius ω β α₀ ((b₀ - a₀) / 2) m N₀ / 2
  have hr₀_pos : 0 < r₀Real :=
    half_pos (mul_pos hκ0 (modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m N₀))
  let r₀ : ℝ≥0 := ⟨r₀Real, hr₀_pos.le⟩
  let C : ℝ≥0∞ := (m : ℝ≥0∞) * ENNReal.ofReal ((κ⁻¹) ^ s)
  have hC_top : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) ENNReal.ofReal_ne_top
  have hmeas_f : Measurable f :=
    (continuous_codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ).measurable
  refine ⟨C, r₀, hr₀_pos, isFrostmanMeasure_of_closedBall_le hr₀_pos hC_top ?_⟩
  intro z r hr_le
  rw [Measure.map_apply hmeas_f Metric.isClosed_closedBall.measurableSet]
  by_cases hne : (f ⁻¹' Metric.closedBall z (r : ℝ)).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hsub_of_lt : ∀ k' : ℕ,
        (r : ℝ) < κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k').radius →
        f ⁻¹' Metric.closedBall z (r : ℝ) ⊆ {w : ℕ → Fin m | ∀ i : Fin k', w i = w₀ i} := by
      intro k' hr_lt w hw i; by_contra hne_i
      have hex : ∃ d < k', w d ≠ w₀ d := ⟨i.val, i.isLt, hne_i⟩
      classical
      let d := Nat.find hex
      have hd_lt : d < k' := (Nat.find_spec hex).1
      have hd_ne : w d ≠ w₀ d := (Nat.find_spec hex).2
      have hd_pre : ∀ j < d, w j = w₀ j := fun j hj ↦ by
        by_contra hne_j; exact Nat.find_min hex hj ⟨hj.trans hd_lt, hne_j⟩
      have hdist := dist_codingMap_ge_of_split hab hω hβ0 hβ1 hα₀0 hα₀α hc hsep hσ hd_pre hd_ne
      have hrad_eq : (bobSeq σ c a₀ b₀ ω β α₀ m w (d + 1)).radius =
          (bobSeq σ c a₀ b₀ ω β α₀ m w₀ (d + 1)).radius :=
        bobSeq_radius_congr_prefix σ c a₀ b₀ ω β α₀ m
          fun j hj ↦ hd_pre j (Nat.lt_of_succ_lt_succ hj)
      have hplay₀ := isLegalPlay_iff.mp
        (isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w₀).1
      have hrad_mono : (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k').radius ≤
          (bobSeq σ c a₀ b₀ ω β α₀ m w₀ (d + 1)).radius := by
        refine antitone_nat_of_succ_le
          (f := fun n ↦ (bobSeq σ c a₀ b₀ ω β α₀ m w₀ n).radius) (fun n ↦ ?_)
          (Nat.succ_le_of_lt hd_lt)
        have hA := hplay₀.2.1 n; have hA_le := aliceStep_radius_le hA
        have hrad_n1 : (bobSeq σ c a₀ b₀ ω β α₀ m w₀ (n + 1)).radius =
            β * (aliceMovesOfSeq σ (bobSeq σ c a₀ b₀ ω β α₀ m w₀) n).radius := by
          rw [bobSeq_succ]; rfl
        rw [hrad_n1]; nlinarith [(isLegalAliceStep_iff.mp hA).2.2]
      have hdist_le : dist (f w) (f w₀) ≤ 2 * (r : ℝ) := by
        calc dist (f w) (f w₀) ≤ dist (f w) z + dist (f w₀) z := dist_triangle_right _ _ _
          _ ≤ (r : ℝ) + (r : ℝ) :=
              add_le_add (Metric.mem_closedBall.mp hw) (Metric.mem_closedBall.mp hw₀)
          _ = 2 * (r : ℝ) := by ring
      have h2κ : 2 * κ = δ / β := by dsimp [κ]; field_simp [hβ0.ne']
      have hlo : 2 * κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k').radius ≤ dist (f w) (f w₀) := by
        calc 2 * κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k').radius
            ≤ 2 * κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ (d + 1)).radius :=
              mul_le_mul_of_nonneg_left hrad_mono (by positivity)
          _ = (δ / β) * (bobSeq σ c a₀ b₀ ω β α₀ m w (d + 1)).radius := by rw [h2κ, hrad_eq]
          _ ≤ dist (f w) (f w₀) := hdist
      linarith
    have hbounds₀ := isLegalPlay_and_radius_bounds hab hω hβ0 hα₀0 hα₀α hc hσ w₀
    rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr_zero | hr_pos
    · have hmeas0 : uniformWordMeasure m (f ⁻¹' Metric.closedBall z (r : ℝ)) = 0 := by
        rw [← nonpos_iff_eq_zero]
        have hinv_lt : (m : ℝ≥0∞)⁻¹ < 1 :=
          ENNReal.inv_lt_one.mpr (by exact_mod_cast (by omega : 1 < m))
        refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt) fun k ↦ ?_
        have hr_lt_k : (r : ℝ) < κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k).radius := by
          rw [← hr_zero]
          exact mul_pos hκ0 ((modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m k).trans_le (hbounds₀.2 k).1)
        exact (measure_mono (hsub_of_lt k hr_lt_k)).trans_eq
          (uniformWordMeasure_cylinder k fun i ↦ w₀ i)
      rw [hmeas0]; exact zero_le
    · have hex_k : ∃ n : ℕ, κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ n).radius ≤ (r : ℝ) := by
        have hlim := (tendsto_bobSeq_radius hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ w₀).const_mul κ
        rw [mul_zero] at hlim
        obtain ⟨n, hn⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hr_pos))
        have hb := hn n le_rfl
        have hpos_n : 0 < κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ n).radius :=
          mul_pos hκ0 ((modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m n).trans_le (hbounds₀.2 n).1)
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos_n] at hb; exact ⟨n, hb.le⟩
      classical
      let k := Nat.find hex_k
      have hk_le : κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k).radius ≤ (r : ℝ) := Nat.find_spec hex_k
      have hk_gt_N₀ : N₀ < k := by
        by_contra hle; push Not at hle
        have hanti := (modelRadius_strictAnti hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m).antitone hle
        have hr_ub : (r : ℝ) ≤ r₀Real := hr_le
        have h1 : κ * modelRadius ω β α₀ ((b₀ - a₀) / 2) m N₀ ≤
            κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k).radius :=
          mul_le_mul_of_nonneg_left (hanti.trans (hbounds₀.2 k).1) hκ0.le
        dsimp [r₀Real] at hr_ub
        linarith [mul_pos hκ0 (modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m N₀)]
      have hk_pos : 1 ≤ k := hN₀1.trans hk_gt_N₀.le
      have hk_pred : (r : ℝ) < κ * (bobSeq σ c a₀ b₀ ω β α₀ m w₀ (k - 1)).radius := by
        by_contra hle; push Not at hle; exact Nat.find_min hex_k (by omega : k - 1 < k) hle
      have hpow_eq : ((m : ℝ≥0∞)⁻¹) ^ (k - 1) = (m : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹) ^ k := by
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hk', Nat.add_sub_cancel, pow_succ', ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m),
          one_mul]
      have hrad_le_div : (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k).radius ≤ κ⁻¹ * (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_le (inv_nonneg.mpr hκ0.le)
        rwa [inv_mul_cancel_left₀ hκ0.ne'] at this
      have hreal_bound : ((m : ℝ)⁻¹) ^ k ≤ (κ⁻¹) ^ s * (r : ℝ) ^ s := by
        calc ((m : ℝ)⁻¹) ^ k ≤ modelRadius ω β α₀ ((b₀ - a₀) / 2) m k ^ s := hN₀ k hk_gt_N₀.le
          _ ≤ (bobSeq σ c a₀ b₀ ω β α₀ m w₀ k).radius ^ s :=
              Real.rpow_le_rpow (modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m k).le (hbounds₀.2 k).1
                hs0.le
          _ ≤ (κ⁻¹ * (r : ℝ)) ^ s :=
              Real.rpow_le_rpow
                ((modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m k).le.trans (hbounds₀.2 k).1)
                hrad_le_div hs0.le
          _ = (κ⁻¹) ^ s * (r : ℝ) ^ s :=
              Real.mul_rpow (inv_nonneg.mpr hκ0.le) (NNReal.coe_nonneg r)
      have henn_bound : ((m : ℝ≥0∞)⁻¹) ^ k ≤ ENNReal.ofReal ((κ⁻¹) ^ s) * (r : ℝ≥0∞) ^ s := by
        have hm_cast : ((m : ℝ≥0∞)⁻¹) ^ k = ENNReal.ofReal (((m : ℝ)⁻¹) ^ k) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_natCast]
        have hr_cast : (r : ℝ≥0∞) ^ s = ENNReal.ofReal ((r : ℝ) ^ s) := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hr_pos]
        rw [hm_cast, hr_cast, ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hκ0.le) s)]
        exact ENNReal.ofReal_le_ofReal hreal_bound
      calc uniformWordMeasure m (f ⁻¹' Metric.closedBall z (r : ℝ))
          ≤ uniformWordMeasure m {w : ℕ → Fin m | ∀ i : Fin (k - 1), w i = w₀ i} :=
            measure_mono (hsub_of_lt (k - 1) hk_pred)
        _ = ((m : ℝ≥0∞)⁻¹) ^ (k - 1) := uniformWordMeasure_cylinder (k - 1) (fun i ↦ w₀ i)
        _ = (m : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹) ^ k := hpow_eq
        _ ≤ (m : ℝ≥0∞) * (ENNReal.ofReal ((κ⁻¹) ^ s) * (r : ℝ≥0∞) ^ s) :=
            mul_le_mul_right henn_bound _
        _ = C * (r : ℝ≥0∞) ^ s := by dsimp [C]; rw [mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

private theorem le_dimH_of_forall_lt {A : ℝ} {S : Set ℝ} (hA : 0 < A)
    (h : ∀ s : ℝ, 0 < s → s < A → ENNReal.ofReal s ≤ dimH S) :
    ENNReal.ofReal A ≤ dimH S := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hy_top : y < ⊤ := lt_of_lt_of_le hy le_top
  have hy_real : y.toReal < A := by
    have h1 := (ENNReal.toReal_lt_toReal hy_top.ne ENNReal.ofReal_ne_top).mpr hy
    rwa [ENNReal.toReal_ofReal hA.le] at h1
  set s : ℝ := max (A / 2) ((y.toReal + A) / 2)
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos hA) (le_max_left _ _)
  have hs_lt : s < A := max_lt (half_lt_self hA) (by linarith)
  have hy_le : y ≤ ENNReal.ofReal s := by
    calc y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy_top.ne).symm
      _ ≤ ENNReal.ofReal ((y.toReal + A) / 2) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact hy_le.trans (h s hs0 hs_lt)

end CantorConstruction

/-! ### Main Dimension Theorems -/

section MainTheorems

/-- General fixed-$\beta$ dimension lower bound (`\label{prop:dimension}`, first claim): if
$S \subseteq \mathbb{R}$ is strong $(\Psi_\omega, \alpha, \beta)$-rapid winning on $[a_0, b_0]$
($a_0 < b_0$) with $\omega \ge 0$, $0 < \alpha < 1$, $\beta > 0$, $\alpha_0 \in (0, \alpha)$, and
$m \ge 1$ is an integer such that inside every closed ball $B(y, r')$ ($r' > 0$) Bob has at least
$m$ pairwise disjoint closed replies of radius $\ge \beta r'$, then
$$\dim_{\mathrm{H}} S \ge \frac{\log m / \log(1 / (\alpha_0 \beta))}{1 + \omega}.$$ -/
theorem proposition_dimension_general {a₀ b₀ ω α β α₀ : ℝ} {m : ℕ} {S : Set ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hα1 : α < 1) (hβ0 : 0 < β)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hm1 : 1 ≤ m)
    (hpack : ∀ y r' : ℝ, 0 < r' →
      ∃ B : Fin m → RapidBall ℝ,
        Pairwise (fun j k ↦ Disjoint (B j).toSet (B k).toSet) ∧
        ∀ k : Fin m, (B k).toSet ⊆ Metric.closedBall y r' ∧ β * r' ≤ (B k).radius)
    (hwin : IsStrongPsiRapidWinningOn (rpowGauge ω) α β (Set.Icc a₀ b₀) S) :
    ENNReal.ofReal ((Real.log (m : ℝ) / Real.log (1 / (α₀ * β))) / (1 + ω)) ≤ dimH S := by
  rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
  · simp
  · have hm2 : 2 ≤ m := hm_gt1
    have hpack01 : ∃ B : Fin m → RapidBall ℝ,
        Pairwise (fun j k ↦ Disjoint (B j).toSet (B k).toSet) ∧
        ∀ k : Fin m, (B k).toSet ⊆ Metric.closedBall (0 : ℝ) 1 ∧ β ≤ (B k).radius := by
      obtain ⟨B, hdisj, hsub⟩ := hpack 0 1 zero_lt_one
      exact ⟨B, hdisj, fun k ↦ ⟨(hsub k).1, by simpa using (hsub k).2⟩⟩
    obtain ⟨hβ1, c, δ, hδ0, hc, hsep⟩ := exists_separated_template hm2 hβ0 hpack01
    have hm_ne0 : NeZero m := ⟨by omega⟩
    have hL : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm_gt1)
    have hh : 0 < Real.log (1 / (α₀ * β)) :=
      Real.log_pos ((one_lt_div (mul_pos hα₀0 hβ0)).mpr (by nlinarith [hα₀α.trans hα1]))
    have htarget_pos : 0 < (Real.log (m : ℝ) / Real.log (1 / (α₀ * β))) / (1 + ω) :=
      div_pos (div_pos hL hh) (by linarith)
    obtain ⟨σ, hσ_leg, hσ_win⟩ := isStrongPsiRapidWinningOn_iff.mp hwin
    let f := codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ_leg
    have hcont : Continuous f := continuous_codingMap hab hω hβ0 hβ1 hα₀0 hα₀α hc hσ_leg
    have hrange_sub : Set.range f ⊆ S := by
      rintro _ ⟨w, rfl⟩
      exact codingMap_mem_target hab hω hα1 hβ0 hβ1 hα₀0 hα₀α hc hσ_leg hσ_win w
    have hμ_range : ((uniformWordMeasure m).map f) (Set.range f) ≠ 0 := by
      rw [Measure.map_apply hcont.measurable (isCompact_range hcont).isClosed.measurableSet,
        Set.preimage_range, measure_univ]
      exact one_ne_zero
    refine le_dimH_of_forall_lt htarget_pos fun s hs0 hs_lt ↦ ?_
    obtain ⟨C, r₀, _, hFrost⟩ :=
      isFrostmanMeasure_map_codingMap hab hω hα1 hβ0 hβ1 hα₀0 hα₀α hm2 hδ0 hc hsep
        hσ_leg hs0 hs_lt
    exact (hFrost.ofReal_le_dimH hμ_range).trans (dimH_mono hrange_sub)

/-- Explicit fixed-scale dimension lower bound (`\label{prop:dimension}`, repaired packing count
$m_\beta = \lfloor 1/(4\beta) \rfloor$): if $S \subseteq \mathbb{R}$ is strong
$(\Psi_\omega, \alpha, \beta)$-rapid winning on $[a_0, b_0]$ ($a_0 < b_0$) with $\omega \ge 0$,
$0 < \alpha < 1$, $0 < \beta \le 1/8$, and $\alpha_0 \in (0, \alpha)$, then
$\dim_{\mathrm{H}} S \ge \Delta_\beta / (1 + \omega)$ for
$\Delta_\beta = \log \lfloor 1/(4\beta) \rfloor / \log(1/(\alpha_0\beta))$. -/
theorem proposition_dimension_fixed_beta {a₀ b₀ ω α β α₀ : ℝ} {S : Set ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ8 : β ≤ 1 / 8) (hα₀0 : 0 < α₀) (hα₀α : α₀ < α)
    (hwin : IsStrongPsiRapidWinningOn (rpowGauge ω) α β (Set.Icc a₀ b₀) S) :
    ENNReal.ofReal ((Real.log (packCount β : ℝ) / Real.log (1 / (α₀ * β))) / (1 + ω)) ≤
      dimH S := by
  have hm2 : 2 ≤ packCount β := two_le_packCount hβ0 hβ8
  exact proposition_dimension_general hab hω hα1 hβ0 hα₀0 hα₀α (by omega)
    (fun y r' hr' ↦ ⟨packBall y r' β (packCount β), packBall_pairwise_disjoint hβ0 hr',
      fun k ↦ ⟨packBall_toSet_subset hβ0 (four_mul_packCount_mul_le hβ0) hr'.le k,
        by rw [packBall_radius]⟩⟩) hwin

/-- **Proposition 2.1 (`\label{prop:dimension}`)**: If $S \subseteq \mathbb{R}$ is strong
$\Psi_\omega$-rapid winning on a nonempty closed interval $[a_0, b_0]$ ($a_0 < b_0$) for
$\Psi_\omega(\rho) = \rho^\omega$ ($\omega \ge 0$), then
$$\dim_{\mathrm{H}} S \ge \frac{1}{1 + \omega}.$$ -/
theorem proposition_dimension {a₀ b₀ ω : ℝ} {S : Set ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω)
    (hwin : IsEventuallyStrongPsiRapidWinningOn (rpowGauge ω) (Set.Icc a₀ b₀) S) :
    ENNReal.ofReal (1 / (1 + ω)) ≤ dimH S := by
  obtain ⟨α, hα0, hα1, β₀, hβ₀, hwin_β⟩ := isEventuallyStrongPsiRapidWinningOn_iff.mp hwin
  have h1ω : 0 < 1 + ω := by linarith
  refine le_dimH_of_forall_lt (div_pos zero_lt_one h1ω) fun s _ hs_lt ↦ ?_
  have hs_prod : s * (1 + ω) < 1 := (lt_div_iff₀ h1ω).mp hs_lt
  set ε : ℝ := (1 - s * (1 + ω)) / 2
  obtain ⟨β, hβ0, hβ_lt, hβ8, hΔ⟩ :=
    exists_beta_deltaBeta_ge (half_pos hα0) hβ₀ (by dsimp [ε]; linarith : 0 < ε)
  have hfixed := proposition_dimension_fixed_beta hab hω hα1 hβ0 hβ8
    (half_pos hα0) (half_lt_self hα0) (hwin_β β hβ0 hβ_lt)
  have hs_le_Δ : s ≤ (Real.log (packCount β : ℝ) / Real.log (1 / ((α / 2) * β))) / (1 + ω) := by
    rw [le_div_iff₀ h1ω]; linarith [show ε = (1 - s * (1 + ω)) / 2 from rfl]
  exact (ENNReal.ofReal_le_ofReal hs_le_Δ).trans hfixed

/-- Any strong $(\Psi, \alpha, \beta)$-rapid winning set is also strong
$(\Psi_\omega, \alpha, \beta)$-rapid winning whenever
$c_1 \rho^\omega \le \Psi(\rho) \le c_2 \rho^\omega$ on $(0, \rho_1]$ with $c_1, \rho_1 > 0$. -/
theorem isStrongPsiRapidWinningOn_rpowGauge_of_comp {Ψ : ℝ → ℝ} {α β ω c₁ c₂ ρ₁ : ℝ}
    {I₀ S : Set ℝ} (hc₁ : 0 < c₁) (hρ₁ : 0 < ρ₁)
    (hcomp : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → c₁ * ρ ^ ω ≤ Ψ ρ ∧ Ψ ρ ≤ c₂ * ρ ^ ω)
    (hwin : IsStrongPsiRapidWinningOn Ψ α β I₀ S) :
    IsStrongPsiRapidWinningOn (rpowGauge ω) α β I₀ S := by
  have hc₂ : 0 < c₂ := by
    nlinarith [(hcomp ρ₁ hρ₁ le_rfl).1.trans (hcomp ρ₁ hρ₁ le_rfl).2,
      mul_pos hc₁ (Real.rpow_pos_of_pos hρ₁ ω)]
  obtain ⟨σ, hσ_leg, hσ_win⟩ := isStrongPsiRapidWinningOn_iff.mp hwin
  refine isStrongPsiRapidWinningOn_iff.mpr ⟨σ, hσ_leg, fun B hplay ↦ ?_⟩
  have hplay' := isLegalPlay_iff.mp hplay
  by_cases hrad_lim : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0)
  · rcases aliceWinsPlay_iff.mp (hσ_win B hplay) with h1 | h2 | h3
    · exact absurd hrad_lim h1
    · refine aliceWinsPlay_iff.mpr (Or.inr (Or.inl fun hrap ↦ h2 ?_))
      have hpos : ∀ n : ℕ, 0 < (B n).radius ∧ 0 < (B n).alpha := fun n ↦ by
        rcases n with _ | n
        · exact ⟨(isLegalBobInit_iff.mp hplay'.1).2.1, (isLegalBobInit_iff.mp hplay'.1).2.2.1⟩
        · exact ⟨(isLegalBobNext_iff.mp (hplay'.2.2 n)).2.2.1,
            (isLegalBobNext_iff.mp (hplay'.2.2 n)).2.2.2.1⟩
      have hev : ∀ᶠ n : ℕ in atTop,
          0 ≤ (B n).alpha / Ψ (B n).radius ∧
          c₂⁻¹ * ((B n).alpha / rpowGauge ω (B n).radius) ≤ (B n).alpha / Ψ (B n).radius ∧
          (B n).alpha / Ψ (B n).radius ≤ c₁⁻¹ * ((B n).alpha / rpowGauge ω (B n).radius) := by
        filter_upwards [hrad_lim.eventually (Metric.ball_mem_nhds 0 hρ₁)] with n hn
        have hn' : (B n).radius < ρ₁ := by
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hpos n).1] at hn
        have hcomp_n := hcomp (B n).radius (hpos n).1 hn'.le
        have hΨ_ge : c₁ * rpowGauge ω (B n).radius ≤ Ψ (B n).radius := by
          rw [rpowGauge_def]; exact hcomp_n.1
        have hΨ_le : Ψ (B n).radius ≤ c₂ * rpowGauge ω (B n).radius := by
          rw [rpowGauge_def]; exact hcomp_n.2
        have hΨ_pos : 0 < Ψ (B n).radius :=
          lt_of_lt_of_le (mul_pos hc₁ (rpowGauge_pos ω (hpos n).1)) hΨ_ge
        refine ⟨div_nonneg (hpos n).2.le hΨ_pos.le, ?_, ?_⟩
        · rw [show c₂⁻¹ * ((B n).alpha / rpowGauge ω (B n).radius) =
            (B n).alpha / (c₂ * rpowGauge ω (B n).radius) by ring]
          exact div_le_div_of_nonneg_left (hpos n).2.le hΨ_pos hΨ_le
        · rw [show c₁⁻¹ * ((B n).alpha / rpowGauge ω (B n).radius) =
            (B n).alpha / (c₁ * rpowGauge ω (B n).radius) by ring]
          exact div_le_div_of_nonneg_left (hpos n).2.le
            (mul_pos hc₁ (rpowGauge_pos ω (hpos n).1)) hΨ_ge
      have hev_rpow : ∀ᶠ n : ℕ in atTop, 0 ≤ (B n).alpha / rpowGauge ω (B n).radius :=
        Filter.Eventually.of_forall fun n ↦
          div_nonneg (hpos n).2.le (rpowGauge_nonneg ω (hpos n).1.le)
      have hfreq_rpow := (isPsiRapidPlay_iff_of_eventually_nonneg hev_rpow).mp hrap
      refine (isPsiRapidPlay_iff_of_eventually_nonneg (hev.mono fun _ h ↦ h.1)).mpr fun ε hε ↦ ?_
      refine ((hfreq_rpow (ε * c₁) (mul_pos hε hc₁)).and_eventually hev).mono fun n ⟨hn1, hn2⟩ ↦ ?_
      calc (B n).alpha / Ψ (B n).radius
          ≤ c₁⁻¹ * ((B n).alpha / rpowGauge ω (B n).radius) := hn2.2.2
        _ ≤ c₁⁻¹ * (ε * c₁) := mul_le_mul_of_nonneg_left hn1 (inv_nonneg.mpr hc₁.le)
        _ = ε := by field_simp [hc₁.ne']
    · exact aliceWinsPlay_iff.mpr (Or.inr (Or.inr h3))
  · exact aliceWinsPlay_iff.mpr (Or.inl hrad_lim)

/-- **Corollary 2.2 (`\label{cor:gauge-comparable}`)**: If $\Psi$ satisfies
$c_1 \rho^\omega \le \Psi(\rho) \le c_2 \rho^\omega$ for all $0 < \rho \le \rho_1$ with
$c_1, \rho_1 > 0$ and $\omega \ge 0$, and $S \subseteq \mathbb{R}$ is strong $\Psi$-rapid winning
on $[a_0, b_0]$ ($a_0 < b_0$), then
$$\dim_{\mathrm{H}} S \ge \frac{1}{1 + \omega}.$$ -/
theorem corollary_gauge_comparable {Ψ : ℝ → ℝ} {a₀ b₀ ω c₁ c₂ ρ₁ : ℝ} {S : Set ℝ}
    (hab : a₀ < b₀) (hω : 0 ≤ ω) (hc₁ : 0 < c₁) (hρ₁ : 0 < ρ₁)
    (hcomp : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → c₁ * ρ ^ ω ≤ Ψ ρ ∧ Ψ ρ ≤ c₂ * ρ ^ ω)
    (hwin : IsEventuallyStrongPsiRapidWinningOn Ψ (Set.Icc a₀ b₀) S) :
    ENNReal.ofReal (1 / (1 + ω)) ≤ dimH S := by
  obtain ⟨α, hα0, hα1, β₀, hβ₀, hwin_β⟩ := isEventuallyStrongPsiRapidWinningOn_iff.mp hwin
  exact proposition_dimension hab hω
    (isEventuallyStrongPsiRapidWinningOn_iff.mpr ⟨α, hα0, hα1, β₀, hβ₀, fun β hβ0 hβ_lt ↦
      isStrongPsiRapidWinningOn_rpowGauge_of_comp hc₁ hρ₁ hcomp (hwin_β β hβ0 hβ_lt)⟩)

end MainTheorems

end Papers.arxiv_2608_25349
