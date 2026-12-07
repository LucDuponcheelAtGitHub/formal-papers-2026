module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.DiameterBounds
public import Papers.arxiv_2606_22614.MonotoneReduction
public import PaperLib.Combinatorics.OrigamiFlatFold.MiuraOri
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Row Extremal Diameter, Miura-Ori Bridges, and the `1 × 3` Counterexample

This module completes the diameter formalization of `arXiv:2606.22614v2` under standard Lean
axioms:

1. **Two-row extremal upper bound and exact diameter** (Proposition 4.3): an explicit
   $2n$-cycle embedding `Papers.«arxiv-2606.22614».twoRowCycleEquiv` around
   $\mathrm{Fin}\,2 \times \mathrm{Fin}\,n$, vertex expansion of non-trivial sublevel sets on
   the $2n$-cycle, an arithmetic $+2$-step sum bound, and the exact diameter
   $\mathrm{diam}\,\mathrm{OFG}(M_{2,n}) = \lceil n^2 / 2 \rceil$ for $n \ge 2$.
2. **Miura-ori flip-graph bridges** (Equation (3), Theorem 4.1,
   Proposition 4.2, Conjecture 4.6): whenever $(m \ge 2 \wedge n \ge 2)$
   or $m n \le 2$, lifting the distance formula, diameter lower bound, $1$-Lipschitz reduction,
   and conditional Slowest-Chain diameter equality directly to
   `OrigamiFlatFold.miuraOrigamiFlipGraph` (including real Euclidean angle specializations
   $(\theta, \pi - \theta)$ for $0 < \theta < \pi / 2$).
3. **`1 × 3` strip counterexamples**: explicit refutations of Equation (3),
   Theorem 4.1, and Proposition 4.2 on the $1 \times 3$ strip, where
   $\mathrm{OFG}(M_{1,3}) \cong K_4$ has diameter $1$ and distance $1$ between the standard
   gradient and its negation, while $D(1, 3) = 2$.

## Main declarations

- **Two-row cycle and diameter**: `Papers.«arxiv-2606.22614».twoRowCycleEquiv`,
  `Papers.«arxiv-2606.22614».adj_twoRowCycleEquiv`,
  `Papers.«arxiv-2606.22614».IsCycleOneLipschitz`,
  `Papers.«arxiv-2606.22614».l1MedianDisp_le_two_row_bound`,
  `Papers.«arxiv-2606.22614».diam_heightFlipGraph_two_left`,
  `Papers.«arxiv-2606.22614».diam_miuraOrigamiFlipGraph_two_left`,
  `Papers.«arxiv-2606.22614».diam_miuraOrigamiFlipGraph_real_two_left`.
- **Miura-ori bridges**:
  `Papers.«arxiv-2606.22614».dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff`,
  `Papers.«arxiv-2606.22614».dist_miuraOrigamiFlipGraph_standard_neg`,
  `Papers.«arxiv-2606.22614».diagDispSum_le_diam_miuraOrigamiFlipGraph`,
  `Papers.«arxiv-2606.22614».diam_miuraOrigamiFlipGraph_eq_sup_realizable`,
  `Papers.«arxiv-2606.22614».diam_miuraOrigamiFlipGraph_le_maxLipschitzDisp`,
  `Papers.«arxiv-2606.22614».diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_slowestChainConjecture`,
  `Papers.«arxiv-2606.22614».diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_global_conjecture`.
- **`1 × 3` counterexamples**: `Papers.«arxiv-2606.22614».diagDispSum_one_three`,
  `Papers.«arxiv-2606.22614».not_diagDispSum_le_diam_miuraOrigamiFlipGraph_one_three`,
  `Papers.«arxiv-2606.22614».dist_miuraOrigamiFlipGraph_one_three_standard_neg`,
  `Papers.«arxiv-2606.22614».not_dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff_one_three`,
  `Papers.«arxiv-2606.22614».not_diam_miuraOrigamiFlipGraph_eq_sup_realizable_one_three`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`,
  Section 4):
  - Equation (3): `dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff`.
  - Theorem 4.1: `dist_miuraOrigamiFlipGraph_standard_neg`,
    `diagDispSum_le_diam_miuraOrigamiFlipGraph`, `diagDispSum_le_diam_miuraOrigamiFlipGraph_real`.
  - Proposition 4.2: `diam_miuraOrigamiFlipGraph_eq_sup_realizable`,
    `diam_miuraOrigamiFlipGraph_le_maxLipschitzDisp`.
  - Proposition 4.3: `l1MedianDisp_le_two_row_bound`,
    `diam_heightFlipGraph_two_left`, `diam_miuraOrigamiFlipGraph_two_left`,
    `diam_miuraOrigamiFlipGraph_real_two_left`.
  - Conjecture 4.6:
    `diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_slowestChainConjecture`,
    `diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_global_conjecture`,
    `diam_miuraOrigamiFlipGraph_real_eq_diagDispSum_of_slowestChainConjecture`,
    `diam_miuraOrigamiFlipGraph_real_eq_diagDispSum_of_global_conjecture`.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid OrigamiFlatFold

section TwoRowCycleAndExtremalBound

/-- Equivalence indexing the boundary $2n$-cycle of $\mathrm{Fin}\,2 \times \mathrm{Fin}\,n$:
indices $0, \dots, n - 1$ traverse row $0$ from left to right, and indices $n, \dots, 2n - 1$
traverse row $1$ from right to left. -/
def twoRowCycleEquiv (n : ℕ) : Fin (2 * n) ≃ Fin 2 × Fin n where
  toFun k :=
    if hk : k.1 < n then (⟨0, by omega⟩, ⟨k.1, hk⟩)
    else (⟨1, by omega⟩, ⟨2 * n - 1 - k.1, by have := k.isLt; omega⟩)
  invFun p :=
    if p.1.1 = 0 then ⟨p.2.1, by have := p.2.isLt; omega⟩
    else ⟨2 * n - 1 - p.2.1, by have := p.2.isLt; omega⟩
  left_inv k := by
    by_cases hk : k.1 < n
    · simp [hk]
    · have hklt := k.isLt
      simp only [hk, ↓reduceDIte, Fin.ext_iff, Fin.val_mk, one_ne_zero, ↓reduceIte]
      omega
  right_inv p := by
    rcases p with ⟨r, c⟩
    fin_cases r
    · have hc := c.isLt
      simp [hc]
    · have hc := c.isLt
      have hnot : ¬ (2 * n - 1 - c.1 < n) := by omega
      simp only [one_ne_zero, ↓reduceIte, hnot, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff,
        Fin.val_mk]
      exact ⟨trivial, by omega⟩

/-- Definitional expansion of `twoRowCycleEquiv`. -/
lemma twoRowCycleEquiv_def (n : ℕ) :
    (twoRowCycleEquiv n : Fin (2 * n) → Fin 2 × Fin n) = fun k ↦
      if hk : k.1 < n then (⟨0, by omega⟩, ⟨k.1, hk⟩)
      else (⟨1, by omega⟩, ⟨2 * n - 1 - k.1, by have := k.isLt; omega⟩) := by
  rfl

/-- Pointwise evaluation of `twoRowCycleEquiv`. -/
@[simp] lemma twoRowCycleEquiv_apply (n : ℕ) (k : Fin (2 * n)) :
    twoRowCycleEquiv n k =
      if hk : k.1 < n then (⟨0, by omega⟩, ⟨k.1, hk⟩)
      else (⟨1, by omega⟩, ⟨2 * n - 1 - k.1, by have := k.isLt; omega⟩) := by
  rfl

/-- Consecutive vertices along `twoRowCycleEquiv` $n$ are adjacent in `rectGridGraph` $2$ $n$
whenever $1 \le n$. -/
theorem adj_twoRowCycleEquiv {n : ℕ} (hn : 1 ≤ n) (k : Fin (2 * n)) :
    (rectGridGraph 2 n).Adj (twoRowCycleEquiv n k)
      (twoRowCycleEquiv n ⟨(k.1 + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩) := by
  rw [rectGridGraph_adj, rectGridDist_def]
  have hklt := k.isLt
  by_cases hk1 : k.1 + 1 < n
  · have hmod : (k.1 + 1) % (2 * n) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hkn : k.1 < n := by omega
    simp only [twoRowCycleEquiv_apply, hkn, hmod, hk1, ↓reduceDIte]
    omega
  · by_cases hk2 : k.1 + 1 = n
    · have hmod : (k.1 + 1) % (2 * n) = n := by rw [hk2, Nat.mod_eq_of_lt (by omega)]
      have hkn : k.1 < n := by omega
      have hnot : ¬ (n < n) := Nat.lt_irrefl n
      simp only [twoRowCycleEquiv_apply, hkn, hmod, hnot, ↓reduceDIte]
      omega
    · by_cases hk3 : k.1 + 1 < 2 * n
      · have hmod : (k.1 + 1) % (2 * n) = k.1 + 1 := Nat.mod_eq_of_lt hk3
        have hnot1 : ¬ (k.1 < n) := by omega
        simp only [twoRowCycleEquiv_apply, hnot1, hmod, hk1, ↓reduceDIte]
        omega
      · have hk_eq : k.1 + 1 = 2 * n := by omega
        have hmod : (k.1 + 1) % (2 * n) = 0 := by rw [hk_eq, Nat.mod_self]
        have hnot1 : ¬ (k.1 < n) := by omega
        have h0 : (0 : ℕ) < n := by omega
        simp only [twoRowCycleEquiv_apply, hnot1, hmod, h0, ↓reduceDIte]
        omega

/-- A function $\psi : \mathrm{Fin}\,N \to \mathbb{Z}$ is $1$-Lipschitz along the $N$-cycle if
$|\psi(k) - \psi((k + 1) \bmod N)| \le 1$ for every $k \in \mathrm{Fin}\,N$. -/
def IsCycleOneLipschitz (N : ℕ) (ψ : Fin N → ℤ) : Prop :=
  ∀ (k : Fin N) (hk : 0 < N),
    (ψ k - ψ ⟨(k.1 + 1) % N, Nat.mod_lt _ hk⟩).natAbs ≤ 1

/-- Definitional expansion of `IsCycleOneLipschitz`. -/
lemma isCycleOneLipschitz_def (N : ℕ) (ψ : Fin N → ℤ) :
    IsCycleOneLipschitz N ψ =
      (∀ (k : Fin N) (hk : 0 < N),
        (ψ k - ψ ⟨(k.1 + 1) % N, Nat.mod_lt _ hk⟩).natAbs ≤ 1) := by
  rfl

/-- Characterization of `IsCycleOneLipschitz`. -/
@[simp] lemma isCycleOneLipschitz_iff {N : ℕ} {ψ : Fin N → ℤ} :
    IsCycleOneLipschitz N ψ ↔
      ∀ (k : Fin N) (hk : 0 < N),
        (ψ k - ψ ⟨(k.1 + 1) % N, Nat.mod_lt _ hk⟩).natAbs ≤ 1 :=
  Iff.rfl

/-- Every integer $1$-Lipschitz function on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,n$ pulls back
via `twoRowCycleEquiv` $n$ to a cycle $1$-Lipschitz function on $\mathrm{Fin}\,(2n)$. -/
theorem isCycleOneLipschitz_comp_twoRowCycleEquiv {n : ℕ} (hn : 1 ≤ n)
    {φ : Fin 2 × Fin n → ℤ} (hφ : IsIntOneLipschitz φ) :
    IsCycleOneLipschitz (2 * n) (φ ∘ twoRowCycleEquiv n) := by
  rw [isCycleOneLipschitz_iff]
  intro k _
  exact isIntOneLipschitz_iff.mp hφ (adj_twoRowCycleEquiv hn k)

/-- Reindexing along `twoRowCycleEquiv` preserves `l1MedianDisp`. -/
theorem l1MedianDisp_comp_twoRowCycleEquiv (n : ℕ) (φ : Fin 2 × Fin n → ℤ) :
    l1MedianDisp (φ ∘ twoRowCycleEquiv n) = l1MedianDisp φ := by
  refine l1MedianDisp_eq_of_map_eq (φ ∘ twoRowCycleEquiv n) φ ?_
  have huniv :
      (Finset.univ.map (twoRowCycleEquiv n).toEmbedding).val =
        (Finset.univ : Finset (Fin 2 × Fin n)).val := by
    rw [Finset.map_univ_equiv]
  rw [← huniv, Finset.map_val, Multiset.map_map]
  rfl

private def cycleShift {N : ℕ} (hN : 0 < N) (u : Fin N) (k : ℕ) : Fin N :=
  ⟨(u.1 + k) % N, Nat.mod_lt _ hN⟩

private lemma cycleShift_zero {N : ℕ} (hN : 0 < N) (u : Fin N) : cycleShift hN u 0 = u :=
  Fin.ext (by simp [cycleShift, Nat.mod_eq_of_lt u.isLt])

private lemma cycleShift_self {N : ℕ} (hN : 0 < N) (u : Fin N) : cycleShift hN u N = u :=
  Fin.ext (by simp [cycleShift, Nat.mod_eq_of_lt u.isLt])

private lemma cycleShift_add_one {N : ℕ} (hN : 0 < N) (u : Fin N) (k : ℕ) :
    cycleShift hN (cycleShift hN u k) 1 = cycleShift hN u (k + 1) := by
  apply Fin.ext
  dsimp only [cycleShift]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma cycleShift_inj {N : ℕ} (hN : 0 < N) (u : Fin N) {x y : ℕ}
    (hx : x < N) (hy : y < N) (h : cycleShift hN u x = cycleShift hN u y) : x = y := by
  have hmod : (u.1 + x) % N = (u.1 + y) % N := congrArg Fin.val h
  have hu := u.isLt
  have hval : ∀ z < N, (u.1 + z) % N = if u.1 + z < N then u.1 + z else u.1 + z - N :=
    fun z hz ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
  rw [hval x hx, hval y hy] at hmod
  split_ifs at hmod <;> omega

private lemma cycleShift_surj {N : ℕ} (hN : 0 < N) (u v : Fin N) :
    ∃ x < N, cycleShift hN u x = v := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases huv : u.1 ≤ v.1
  · refine ⟨v.1 - u.1, by omega, Fin.ext ?_⟩
    dsimp only [cycleShift]
    rw [show u.1 + (v.1 - u.1) = v.1 by omega, Nat.mod_eq_of_lt hv]
  · refine ⟨N + v.1 - u.1, by omega, Fin.ext ?_⟩
    dsimp only [cycleShift]
    rw [show u.1 + (N + v.1 - u.1) = v.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private lemma cycle_two_boundary_vertices {N : ℕ} (hN : 0 < N) (S : Finset (Fin N))
    (hS1 : 1 ≤ S.card) (hS2 : S.card ≤ N - 2) :
    ∃ a b : Fin N, a ∉ S ∧ b ∉ S ∧ a ≠ b ∧
      (∃ u ∈ S, cycleShift hN u 1 = a) ∧ (∃ v ∈ S, cycleShift hN b 1 = v) := by
  classical
  have hN3 : 3 ≤ N := by omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hex_out : ∃ w₀ : Fin N, w₀ ∉ S := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ S := fun x _ ↦ hno x
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨w₀, hw₀⟩ := hex_out
  obtain ⟨d₀, hd₀_lt, hd₀_eq⟩ := cycleShift_surj hN u₀ w₀
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hd0 : d₀ = 0 := by omega
    rw [hd0, cycleShift_zero] at hd₀_eq
    exact hw₀ (hd₀_eq ▸ hu₀)
  let T₁ : Finset ℕ := (Finset.range N).filter fun d ↦ cycleShift hN u₀ d ∉ S
  have hT₁ : T₁.Nonempty := ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd₀_lt,
    by rw [hd₀_eq]; exact hw₀⟩⟩
  let d₁ : ℕ := T₁.min' hT₁
  have hd₁_mem := Finset.mem_filter.mp (Finset.min'_mem T₁ hT₁)
  have hd₁_lt : d₁ < N := Finset.mem_range.mp hd₁_mem.1
  have ha_not : cycleShift hN u₀ d₁ ∉ S := hd₁_mem.2
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0
    have hd0 : d₁ = 0 := by omega
    rw [hd0, cycleShift_zero] at ha_not
    exact ha_not hu₀
  have hmem_lt : ∀ d < d₁, cycleShift hN u₀ d ∈ S := fun d hd ↦ by
    by_contra hnot
    have hdT : d ∈ T₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
    have hle := Finset.min'_le T₁ d hdT
    omega
  let a : Fin N := cycleShift hN u₀ d₁
  let u_pred : Fin N := cycleShift hN u₀ (d₁ - 1)
  have hu_pred : u_pred ∈ S := hmem_lt (d₁ - 1) (by omega)
  have ha_step : cycleShift hN u_pred 1 = a := by
    dsimp only [u_pred, a]
    rw [cycleShift_add_one, show d₁ - 1 + 1 = d₁ by omega]
  let T₂ : Finset ℕ := (Finset.range N).filter fun k ↦ cycleShift hN u₀ (N - k) ∉ S
  have hT₂ : T₂.Nonempty := ⟨N - d₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    rw [show N - (N - d₀) = d₀ by omega, hd₀_eq]; exact hw₀⟩⟩
  let d₂ : ℕ := T₂.min' hT₂
  have hd₂_mem := Finset.mem_filter.mp (Finset.min'_mem T₂ hT₂)
  have hd₂_lt : d₂ < N := Finset.mem_range.mp hd₂_mem.1
  have hb_not : cycleShift hN u₀ (N - d₂) ∉ S := hd₂_mem.2
  have hd₂_pos : 1 ≤ d₂ := by
    by_contra h0
    have hd0 : d₂ = 0 := by omega
    rw [hd0, Nat.sub_zero, cycleShift_self] at hb_not
    exact hb_not hu₀
  have hmem_back : ∀ k < d₂, cycleShift hN u₀ (N - k) ∈ S := fun k hk ↦ by
    by_contra hnot
    have hkT : k ∈ T₂ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
    have hle := Finset.min'_le T₂ k hkT
    omega
  let b : Fin N := cycleShift hN u₀ (N - d₂)
  let v_succ : Fin N := cycleShift hN u₀ (N - (d₂ - 1))
  have hv_succ : v_succ ∈ S := hmem_back (d₂ - 1) (by omega)
  have hb_step : cycleShift hN b 1 = v_succ := by
    dsimp only [b, v_succ]
    rw [cycleShift_add_one, show N - d₂ + 1 = N - (d₂ - 1) by omega]
  have hab : a ≠ b := by
    intro heq
    have hd_eq : d₁ = N - d₂ := cycleShift_inj hN u₀ hd₁_lt (by omega) heq
    have hcov : (Finset.univ : Finset (Fin N)) ⊆ insert a S := by
      intro v _
      obtain ⟨x, hx, rfl⟩ := cycleShift_surj hN u₀ v
      rcases lt_trichotomy x d₁ with hlt | rfl | hgt
      · exact Finset.mem_insert_of_mem (hmem_lt x hlt)
      · exact Finset.mem_insert_self a S
      · have hk_lt : N - x < d₂ := by omega
        have hmem := hmem_back (N - x) hk_lt
        rw [show N - (N - x) = x by omega] at hmem
        exact Finset.mem_insert_of_mem hmem
    have hle := Finset.card_le_card hcov
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem ha_not] at hle
    omega
  exact ⟨a, b, ha_not, hb_not, hab, ⟨u_pred, hu_pred, ha_step⟩, ⟨v_succ, hv_succ, hb_step⟩⟩

private lemma cycle_sublevel_card_add_two_le {N : ℕ} (hN : 0 < N) {ψ : Fin N → ℤ}
    (hψ : IsCycleOneLipschitz N ψ) (ℓ : ℤ)
    (h1 : 1 ≤ (Finset.univ.filter fun k : Fin N ↦ ψ k ≤ ℓ).card)
    (h2 : (Finset.univ.filter fun k : Fin N ↦ ψ k ≤ ℓ).card ≤ N - 2) :
    (Finset.univ.filter fun k : Fin N ↦ ψ k ≤ ℓ).card + 2 ≤
      (Finset.univ.filter fun k : Fin N ↦ ψ k ≤ ℓ + 1).card := by
  let S : Finset (Fin N) := Finset.univ.filter fun k ↦ ψ k ≤ ℓ
  let S' : Finset (Fin N) := Finset.univ.filter fun k ↦ ψ k ≤ ℓ + 1
  obtain ⟨a, b, haS, hbS, hab, ⟨u, huS, hua⟩, ⟨v, hvS, hbv⟩⟩ :=
    cycle_two_boundary_vertices hN S h1 h2
  have haS' : a ∈ S' := by
    have huψ : ψ u ≤ ℓ := (Finset.mem_filter.mp huS).2
    have hstep := isCycleOneLipschitz_iff.mp hψ u hN
    have hnext : (⟨(u.1 + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = a := hua
    rw [hnext] at hstep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩
  have hbS' : b ∈ S' := by
    have hvψ : ψ v ≤ ℓ := (Finset.mem_filter.mp hvS).2
    have hstep := isCycleOneLipschitz_iff.mp hψ b hN
    have hnext : (⟨(b.1 + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = v := hbv
    rw [hnext] at hstep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by omega⟩
  have hsub : insert a (insert b S) ⊆ S' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haS'
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hbS'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
          have := (Finset.mem_filter.mp hx).2; omega⟩
  have hcard := Finset.card_le_card hsub
  have ha_nb : a ∉ insert b S := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨hab, haS⟩
  rw [Finset.card_insert_of_notMem ha_nb, Finset.card_insert_of_notMem hbS] at hcard
  exact hcard

private lemma four_mul_sum_step_two_le (f : ℕ → ℕ) :
    ∀ k : ℕ, 0 < k → (∀ i, i + 1 < k → f i + 2 ≤ f (i + 1)) →
      4 * (∑ i ∈ Finset.range k, f i) ≤ (f (k - 1) + 1) ^ 2
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _ => by
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self]
    zify
    nlinarith [sq_nonneg ((f 0 : ℤ) - 1)]
  | k + 2, _, hstep => by
    have ih := four_mul_sum_step_two_le f (k + 1) (by omega) fun i hi ↦ hstep i (by omega)
    have hlast : f k + 2 ≤ f (k + 1) := hstep k (by omega)
    have hle : f k + 1 ≤ f (k + 1) - 1 := by omega
    have hsq : (f k + 1) ^ 2 ≤ (f (k + 1) - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    have hid : (f (k + 1) - 1) ^ 2 + 4 * f (k + 1) = (f (k + 1) + 1) ^ 2 := by
      zify [show 1 ≤ f (k + 1) by omega]
      ring
    rw [Finset.sum_range_succ, mul_add, show k + 2 - 1 = k + 1 from rfl]
    simp only [Nat.add_sub_cancel] at ih
    omega

private lemma nat_step_two_sum_le (n r : ℕ) (c : ℕ → ℕ)
    (hc0 : 0 < r → 1 ≤ c 0)
    (hcr : 0 < r → c (r - 1) ≤ 2 * n - 1)
    (hcstep : ∀ i, i + 1 < r → c i + 2 ≤ c (i + 1)) :
    ∑ i ∈ Finset.range r, min (c i) (2 * n - c i) ≤ (n ^ 2 + 1) / 2 := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hc_mono : ∀ i j, i ≤ j → j < r → c i ≤ c j := by
    intro i j hij hjr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 : c (i + d) + 2 ≤ c (i + (d + 1)) := by
        simpa only [add_assoc] using hcstep (i + d) (by omega)
      omega
  have hc_ge1 : ∀ i < r, 1 ≤ c i := fun i hi ↦ (hc0 hrpos).trans (hc_mono 0 i (Nat.zero_le i) hi)
  have hc_le : ∀ i < r, c i ≤ 2 * n - 1 := fun i hi ↦
    (hc_mono i (r - 1) (by omega) (by omega)).trans (hcr hrpos)
  have hnpos : 1 ≤ n := by have := hc_ge1 0 hrpos; have := hc_le 0 hrpos; omega
  let A : Finset ℕ := (Finset.range r).filter fun i ↦ c i ≤ n
  let k : ℕ := A.card
  have hk_le : k ≤ r := by
    have h := Finset.card_filter_le (Finset.range r) fun i ↦ c i ≤ n
    rwa [Finset.card_range] at h
  have hA_eq : A = Finset.range k := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_range])
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hsub : Finset.range (i + 1) ⊆ A := by
      intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (hc_mono j i (by omega) hi.1).trans hi.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    exact Finset.mem_range.mpr hle
  have hsplit :
      ∑ i ∈ Finset.range r, min (c i) (2 * n - c i) =
        (∑ i ∈ Finset.range k, c i) + ∑ i ∈ Finset.Ico k r, (2 * n - c i) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk_le,
      ← Finset.range_eq_Ico]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ ?_)
      (Finset.sum_congr rfl fun i hi ↦ ?_)
    · have hiA : i ∈ A := hA_eq ▸ hi
      have hcin := (Finset.mem_filter.mp hiA).2
      omega
    · rw [Finset.mem_Ico] at hi
      have hnot : i ∉ A := by rw [hA_eq, Finset.mem_range]; omega
      simp only [A, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot
      have hgt := hnot hi.2
      omega
  let L : ℕ := ∑ i ∈ Finset.range k, c i
  let R : ℕ := ∑ i ∈ Finset.Ico k r, (2 * n - c i)
  have hL : 0 < k → 4 * L ≤ (c (k - 1) + 1) ^ 2 := fun hk ↦
    four_mul_sum_step_two_le c k hk fun i hi ↦ hcstep i (by omega)
  have hR : k < r → 4 * R ≤ (2 * n - c k + 1) ^ 2 := fun hkr ↦ by
    let d : ℕ → ℕ := fun j ↦ 2 * n - c (r - 1 - j)
    have hR_eq : R = ∑ j ∈ Finset.range (r - k), d j := by
      refine Finset.sum_bij (fun i _ ↦ r - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨r - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Ico] at hi
        dsimp only [d]
        rw [show r - 1 - (r - 1 - i) = i by omega]
    rw [hR_eq]
    have hd_bound := four_mul_sum_step_two_le d (r - k) (by omega) fun j hj ↦ by
      have h1 := hcstep (r - 1 - (j + 1)) (by omega)
      have h2 := hc_le (r - 1 - j) (by omega)
      dsimp only [d]
      rw [show r - 1 - (j + 1) + 1 = r - 1 - j by omega] at h1
      omega
    simpa only [d, show r - 1 - (r - k - 1) = k by omega] using hd_bound
  have h4 : 4 * (L + R) ≤ 2 * n ^ 2 + 2 := by
    by_cases hk0 : k = 0
    · have hL0 : L = 0 := by simp [L, hk0]
      have hR' := hR (by omega)
      rw [hk0] at hR'
      have hc0_gt : n < c 0 := by
        have hnot : 0 ∉ A := by rw [hA_eq, hk0, Finset.range_zero]; exact Finset.notMem_empty 0
        simp only [A, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot
        exact hnot hrpos
      have hle_n : 2 * n - c 0 + 1 ≤ n := by omega
      have hsq : (2 * n - c 0 + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle_n 2
      have hsq2 : n ^ 2 ≤ 2 * n ^ 2 + 2 := by omega
      linarith
    · by_cases hkr : k = r
      · have hR0 : R = 0 := by
          dsimp only [R]
          rw [hkr, Finset.Ico_self, Finset.sum_empty]
        have hL' := hL (by omega)
        have hc_le_n : c (k - 1) ≤ n := by
          have hmem : k - 1 ∈ A := by rw [hA_eq, Finset.mem_range]; omega
          exact (Finset.mem_filter.mp hmem).2
        have hle_n1 : c (k - 1) + 1 ≤ n + 1 := by omega
        have hsq : (c (k - 1) + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hle_n1 2
        have hsq2 : (n + 1) ^ 2 ≤ 2 * n ^ 2 + 2 := by
          zify; nlinarith [sq_nonneg ((n : ℤ) - 1)]
        linarith
      · have hL' := hL (by omega)
        have hR' := hR (by omega)
        have ha_le : c (k - 1) ≤ n := by
          have hmem : k - 1 ∈ A := by rw [hA_eq, Finset.mem_range]; omega
          exact (Finset.mem_filter.mp hmem).2
        have hb_gt : n < c k := by
          have hnot : k ∉ A := by rw [hA_eq, Finset.mem_range]; exact lt_irrefl k
          simp only [A, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot
          exact hnot (by omega)
        have hstep_k : c (k - 1) + 2 ≤ c k := by
          have := hcstep (k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
        have hck_le : c k ≤ 2 * n - 1 := hc_le k (by omega)
        let a : ℕ := c (k - 1)
        let b : ℕ := 2 * n - c k
        have hab_bound : (a + 1) ^ 2 + (b + 1) ^ 2 ≤ 2 * n ^ 2 + 2 := by
          by_cases han : a = n
          · have hbn : b ≤ n - 1 := by omega
            have hbn2 : b ≤ n - 2 := by dsimp only [b]; omega
            have h1 : b + 1 ≤ n - 1 := by omega
            have hsq1 : (b + 1) ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left h1 2
            have hid : (n + 1) ^ 2 + (n - 1) ^ 2 = 2 * n ^ 2 + 2 := by
              zify [hnpos]; ring
            rw [han]
            omega
          · have ha1 : a + 1 ≤ n := by omega
            have hb1 : b + 1 ≤ n := by omega
            have hsq1 : (a + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left ha1 2
            have hsq2 : (b + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hb1 2
            omega
        change 4 * L ≤ (a + 1) ^ 2 at hL'
        change 4 * R ≤ (b + 1) ^ 2 at hR'
        omega
  rw [hsplit]
  change L + R ≤ (n ^ 2 + 1) / 2
  omega

/-- Every cycle $1$-Lipschitz function on $\mathrm{Fin}\,(2n)$ ($n \ge 2$) has $\ell_1$ median
dispersion at most $\lceil n^2 / 2 \rceil = (n^2 + 1) / 2$. -/
theorem l1MedianDisp_cycle_le_two_row_bound {n : ℕ} (hn : 2 ≤ n) (ψ : Fin (2 * n) → ℤ)
    (hψ : IsCycleOneLipschitz (2 * n) ψ) :
    l1MedianDisp ψ ≤ (n ^ 2 + 1) / 2 := by
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty := by
    obtain ⟨k⟩ := Fin.pos_iff_nonempty.mp (by omega : 0 < 2 * n)
    exact ⟨k, Finset.mem_univ k⟩
  let a : ℤ := Finset.univ.inf' hne ψ
  let b : ℤ := Finset.univ.sup' hne ψ
  have hbound : ∀ k : Fin (2 * n), a ≤ ψ k ∧ ψ k ≤ b := fun k ↦
    ⟨Finset.inf'_le ψ (Finset.mem_univ k), Finset.le_sup' ψ (Finset.mem_univ k)⟩
  rw [l1MedianDisp_eq_sum_levelCrossing ψ hbound]
  have hcard : Fintype.card (Fin (2 * n)) = 2 * n := Fintype.card_fin (2 * n)
  rw [hcard]
  have hab : a ≤ b := by
    obtain ⟨k₀, _⟩ := hne
    exact (hbound k₀).1.trans (hbound k₀).2
  let r : ℕ := (b - a).toNat
  let c : ℕ → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ a + (i : ℤ)).card
  have hsum :
      ∑ ℓ ∈ Finset.Ico a b,
        min (Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ).card
          (2 * n - (Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ).card) =
        ∑ i ∈ Finset.range r, min (c i) (2 * n - c i) := by
    refine Finset.sum_bij (fun ℓ _ ↦ (ℓ - a).toNat) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ
      exact Finset.mem_range.mpr (by omega)
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      rw [Finset.mem_Ico] at hℓ₁ hℓ₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨a + (i : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ
      dsimp only [c]
      rw [show a + (((ℓ - a).toNat : ℕ) : ℤ) = ℓ by omega]
  rw [hsum]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' hne ψ
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_sup' hne ψ
  refine nat_step_two_sum_le n r c ?_ ?_ ?_
  · intro _
    have hk₀_mem : k₀ ∈ Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ a + (0 : ℕ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, by simp [a, hk₀]⟩
    exact Finset.card_pos.mpr ⟨k₀, hk₀_mem⟩
  · intro hr
    have hkb : ψ k₁ = b := hk₁.symm
    have hnot : k₁ ∉ Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ a + ((r - 1 : ℕ) : ℤ) := by
      rw [Finset.mem_filter]
      intro h
      have h1 : ψ k₁ ≤ b - 1 := by have := h.2; omega
      omega
    have hsub : (Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ a + ((r - 1 : ℕ) : ℤ)) ⊆
        Finset.univ.erase k₁ := fun k hk ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hk), Finset.mem_univ k⟩
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ,
      Fintype.card_fin] at hle
    exact hle
  · intro i hi
    let ℓ : ℤ := a + (i : ℤ)
    have hℓb : ℓ + 1 < b := by dsimp only [ℓ, r] at hi ⊢; omega
    have hka : ψ k₀ = a := hk₀.symm
    have hkb : ψ k₁ = b := hk₁.symm
    have hk₀_mem : k₀ ∈ Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, by dsimp only [ℓ]; omega⟩
    have h1 : 1 ≤ c i := Finset.card_pos.mpr ⟨k₀, hk₀_mem⟩
    have hk₁_not : k₁ ∉ Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ := by
      rw [Finset.mem_filter]
      intro h
      omega
    have hsub_erase : (Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ) ⊆
        Finset.univ.erase k₁ := fun k hk ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hk₁_not (heq ▸ hk), Finset.mem_univ k⟩
    have hle1 : c i ≤ 2 * n - 1 := by
      have hle := Finset.card_le_card hsub_erase
      simp only [Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ,
        Fintype.card_fin] at hle
      exact hle
    have h2 : c i ≤ 2 * n - 2 := by
      by_contra hgt
      have hcard_eq : (Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ).card =
          (Finset.univ.erase k₁ : Finset (Fin (2 * n))).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, Fintype.card_fin]
        change c i = 2 * n - 1
        omega
      have heq_set : (Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ) =
          Finset.univ.erase k₁ :=
        Finset.eq_of_subset_of_card_le hsub_erase (by omega)
      let w : Fin (2 * n) := ⟨(k₁.1 + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
      have hw_ne : w ≠ k₁ := by
        intro heq
        have hval : (k₁.1 + 1) % (2 * n) = k₁.1 := congrArg Fin.val heq
        have hk₁_lt := k₁.isLt
        by_cases hk₁_last : k₁.1 + 1 < 2 * n
        · rw [Nat.mod_eq_of_lt hk₁_last] at hval; omega
        · have hk₁_eq : k₁.1 + 1 = 2 * n := by omega
          rw [hk₁_eq, Nat.mod_self] at hval
          omega
      have hw_mem : w ∈ Finset.univ.filter fun k : Fin (2 * n) ↦ ψ k ≤ ℓ := by
        rw [heq_set]
        exact Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ w⟩
      have hwψ : ψ w ≤ ℓ := (Finset.mem_filter.mp hw_mem).2
      have hstep := isCycleOneLipschitz_iff.mp hψ k₁ (by omega)
      change (ψ k₁ - ψ w).natAbs ≤ 1 at hstep
      omega
    have hstep := cycle_sublevel_card_add_two_le (by omega) hψ ℓ h1 h2
    dsimp only [c]
    rwa [show a + ((i + 1 : ℕ) : ℤ) = ℓ + 1 by dsimp only [ℓ]; push_cast; ring]

/-- Every integer $1$-Lipschitz function on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,n$ ($n \ge 2$)
has $\ell_1$ median dispersion at most $\lceil n^2 / 2 \rceil = (n^2 + 1) / 2$. -/
theorem l1MedianDisp_le_two_row_bound (n : ℕ) (hn : 2 ≤ n) (φ : Fin 2 × Fin n → ℤ)
    (hφ : IsIntOneLipschitz φ) : l1MedianDisp φ ≤ (n ^ 2 + 1) / 2 := by
  rw [← l1MedianDisp_comp_twoRowCycleEquiv n φ]
  exact l1MedianDisp_cycle_le_two_row_bound hn (φ ∘ twoRowCycleEquiv n)
    (isCycleOneLipschitz_comp_twoRowCycleEquiv (by omega) hφ)

/-- **Two-row height-flip diameter**: for all $n \ge 2$, the diameter of
`Combinatorics.Grid.heightFlipGraph` $2$ $n$ equals $\lceil n^2 / 2 \rceil = (n^2 + 1) / 2$. -/
theorem diam_heightFlipGraph_two_left {n : ℕ} (hn : 2 ≤ n) :
    (heightFlipGraph 2 n).diam = (n ^ 2 + 1) / 2 := by
  apply le_antisymm
  · exact diam_heightFlipGraph_le_of_forall_lipschitz (l1MedianDisp_le_two_row_bound n hn)
  · rw [← diagDispSum_two_left n]
    exact diagDispSum_le_diam_heightFlipGraph 2 n

/-- **Two-row Miura-ori diameter** (Proposition 4.3): for every ordered abelian group
`R` with $0 < \alpha_1 < \alpha_2$ and every $n \ge 2$,
$\mathrm{diam}\,\mathrm{OFG}(M_{2,n}) = \lceil n^2 / 2 \rceil$. -/
theorem diam_miuraOrigamiFlipGraph_two_left {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {n : ℕ} (hn : 2 ≤ n) :
    (miuraOrigamiFlipGraph α₁ α₂ 2 n).diam = (n ^ 2 + 1) / 2 := by
  rw [diam_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 2 n (Or.inl ⟨le_rfl, hn⟩)]
  exact diam_heightFlipGraph_two_left hn

/-- **Two-row Miura-ori diameter for real Euclidean angles**: for $0 < \theta < \pi / 2$ and
$n \ge 2$, $\mathrm{diam}\,\mathrm{OFG}(M_{2,n}) = \lceil n^2 / 2 \rceil$ for angles
$(\theta, \pi - \theta)$. -/
theorem diam_miuraOrigamiFlipGraph_real_two_left {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    {n : ℕ} (hn : 2 ≤ n) :
    (miuraOrigamiFlipGraph θ (Real.pi - θ) 2 n).diam = (n ^ 2 + 1) / 2 :=
  diam_miuraOrigamiFlipGraph_two_left hθ₁ (by linarith) hn

end TwoRowCycleAndExtremalBound

section MiuraOriDiameterBridges

/-- **Miura-ori Distance Formula** (Equation (3)): when
$(2 \le m \wedge 2 \le n) \vee m n \le 2$, shortest-path distance in `miuraOrigamiFlipGraph`
equals `l1MedianDisp` of `halvedDiff` of the lifted height functions. -/
theorem dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f₁ f₂ : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).dist f₁ f₂ =
      l1MedianDisp (halvedDiff (miuraOriToHeightFn h1 h2 f₁.2)
        (miuraOriToHeightFn h1 h2 f₂.2)) := by
  rw [← (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).dist_eq f₁ f₂]
  simp only [miuraOrigamiFlipGraphIsoHeightGraph_apply, miuraOriEquivHeightFn_apply]
  exact dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff _ _

/-- Real Euclidean angle specialization of
`dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff`. -/
theorem dist_miuraOrigamiFlipGraph_real_eq_l1MedianDisp_halvedDiff {θ : ℝ}
    (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2) {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (f₁ f₂ :
      {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri θ (Real.pi - θ) f}) :
    (miuraOrigamiFlipGraph θ (Real.pi - θ) m n).dist f₁ f₂ =
      l1MedianDisp (halvedDiff (miuraOriToHeightFn hθ₁ (by linarith) f₁.2)
        (miuraOriToHeightFn hθ₁ (by linarith) f₂.2)) :=
  dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff hθ₁ (by linarith) hmn f₁ f₂

/-- The halved height difference of any two locally flat-foldable Miura-ori assignments is
integer $1$-Lipschitz. -/
theorem isIntOneLipschitz_halvedDiff_miuraOri {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ}
    (f₁ f₂ : {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f}) :
    IsIntOneLipschitz
      (halvedDiff (miuraOriToHeightFn h1 h2 f₁.2) (miuraOriToHeightFn h1 h2 f₂.2)) :=
  isIntOneLipschitz_halvedDiff _ _

/-- **Opposite Corner-Gradient Distance in `miuraOrigamiFlipGraph`**: when
$(2 \le m \wedge 2 \le n) \vee m n \le 2$, the Miura-ori patterns corresponding to the standard
gradient and its negation have flip distance `diagDispSum` $m$ $n$. -/
theorem dist_miuraOrigamiFlipGraph_standard_neg {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).dist
        ((miuraOriEquivHeightFn h1 h2 m n).symm (RectGridHeightFn.standard m n))
        ((miuraOriEquivHeightFn h1 h2 m n).symm (-RectGridHeightFn.standard m n)) =
      diagDispSum m n := by
  rw [← (miuraOrigamiFlipGraphIsoHeightGraph h1 h2 m n hmn).dist_eq,
    miuraOrigamiFlipGraphIsoHeightGraph_apply, miuraOrigamiFlipGraphIsoHeightGraph_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact dist_heightFlipGraph_standard_neg m n

/-- **Miura-ori Diameter Lower Bound** (Theorem 4.1): when
$(2 \le m \wedge 2 \le n) \vee m n \le 2$, `diagDispSum` $m$ $n$ bounds the diameter of
`miuraOrigamiFlipGraph` from below. -/
theorem diagDispSum_le_diam_miuraOrigamiFlipGraph {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    diagDispSum m n ≤ (miuraOrigamiFlipGraph α₁ α₂ m n).diam := by
  rw [diam_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 m n hmn]
  exact diagDispSum_le_diam_heightFlipGraph m n

/-- Real Euclidean angle specialization of `diagDispSum_le_diam_miuraOrigamiFlipGraph`. -/
theorem diagDispSum_le_diam_miuraOrigamiFlipGraph_real {θ : ℝ}
    (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2) {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    diagDispSum m n ≤ (miuraOrigamiFlipGraph θ (Real.pi - θ) m n).diam :=
  diagDispSum_le_diam_miuraOrigamiFlipGraph hθ₁ (by linarith) hmn

/-- **Miura-ori Diameter as Supremum over Realizable Differences** (Proposition 4.2):
when $(2 \le m \wedge 2 \le n) \vee m n \le 2$, the diameter of `miuraOrigamiFlipGraph` equals
the supremum of `l1MedianDisp` over halved height differences of locally flat-foldable MV
assignments. -/
theorem diam_miuraOrigamiFlipGraph_eq_sup_realizable {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).diam =
      sSup {d : ℕ | ∃ f₁ f₂ :
        {f : MVAssignment (StampCrease m n) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f},
        l1MedianDisp
          (halvedDiff (miuraOriToHeightFn h1 h2 f₁.2) (miuraOriToHeightFn h1 h2 f₂.2)) = d} := by
  rw [diam_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 m n hmn,
    diam_heightFlipGraph_eq_sup_realizable m n]
  congr 1
  ext d
  constructor
  · rintro ⟨h, h', rfl⟩
    refine ⟨(miuraOriEquivHeightFn h1 h2 m n).symm h,
      (miuraOriEquivHeightFn h1 h2 m n).symm h', ?_⟩
    have he1 : miuraOriToHeightFn h1 h2 ((miuraOriEquivHeightFn h1 h2 m n).symm h).2 = h := by
      rw [← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply]
    have he2 : miuraOriToHeightFn h1 h2 ((miuraOriEquivHeightFn h1 h2 m n).symm h').2 = h' := by
      rw [← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply]
    rw [he1, he2]
  · rintro ⟨f₁, f₂, rfl⟩
    exact ⟨miuraOriToHeightFn h1 h2 f₁.2, miuraOriToHeightFn h1 h2 f₂.2, rfl⟩

/-- **Miura-ori Reduction Upper Bound** (Proposition 4.2): when
$(2 \le m \wedge 2 \le n) \vee m n \le 2$, the diameter of `miuraOrigamiFlipGraph` is at most
`maxLipschitzDisp` $m$ $n$. -/
theorem diam_miuraOrigamiFlipGraph_le_maxLipschitzDisp {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R} (h1 : 0 < α₁) (h2 : α₁ < α₂)
    {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).diam ≤ maxLipschitzDisp m n := by
  rw [diam_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 m n hmn]
  exact diam_heightFlipGraph_le_maxLipschitzDisp m n

/-- **Conditional Miura-ori Diameter Identity** (Conjecture 4.6): assuming
`SlowestChainConjectureFor` $(\max m\,n)$ $(\min m\,n)$ and $(2 \le m \wedge 2 \le n) \vee
m n \le 2$, the diameter of `miuraOrigamiFlipGraph` equals `diagDispSum` $m$ $n$. -/
theorem diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_slowestChainConjecture {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (hconj : SlowestChainConjectureFor (max m n) (min m n)) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).diam = diagDispSum m n := by
  rw [diam_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 m n hmn]
  exact diam_heightFlipGraph_eq_diagDispSum_of_slowestChainConjecture hconj

/-- **Global Conditional Miura-ori Diameter Theorem** (Conjecture 4.6): assuming
`SlowestChainConjecture`, for all $m, n \ge 1$ with $(2 \le m \wedge 2 \le n) \vee m n \le 2$,
the diameter of `miuraOrigamiFlipGraph` equals `diagDispSum` $m$ $n$. -/
theorem diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_global_conjecture {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) (hconj : SlowestChainConjecture) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraph α₁ α₂ m n).diam = diagDispSum m n := by
  rw [diam_miuraOrigamiFlipGraph_eq_heightFlipGraph h1 h2 m n hmn]
  exact diam_heightFlipGraph_eq_diagDispSum_of_global_conjecture hconj hm hn

/-- Real Euclidean angle specialization of
`diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_slowestChainConjecture`. -/
theorem diam_miuraOrigamiFlipGraph_real_eq_diagDispSum_of_slowestChainConjecture {θ : ℝ}
    (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2) {m n : ℕ} (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2)
    (hconj : SlowestChainConjectureFor (max m n) (min m n)) :
    (miuraOrigamiFlipGraph θ (Real.pi - θ) m n).diam = diagDispSum m n :=
  diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_slowestChainConjecture hθ₁ (by linarith) hmn hconj

/-- Real Euclidean angle specialization of
`diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_global_conjecture`. -/
theorem diam_miuraOrigamiFlipGraph_real_eq_diagDispSum_of_global_conjecture {θ : ℝ}
    (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi / 2) (hconj : SlowestChainConjecture) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : (2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2) :
    (miuraOrigamiFlipGraph θ (Real.pi - θ) m n).diam = diagDispSum m n :=
  diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_global_conjecture hθ₁ (by linarith) hconj hm hn hmn

end MiuraOriDiameterBridges

section OneThreeErratumCounterexamples

/-- Exact value $D(1, 3) = 2$. -/
theorem diagDispSum_one_three : diagDispSum 1 3 = 2 := by
  rw [diagDispSum_def]
  apply le_antisymm
  · refine (l1MedianDisp_le _ 1).trans_eq ?_
    simp only [RectGridHeightFn.standard_apply]
    decide
  · obtain ⟨K, hK⟩ := exists_l1MedianDisp_eq (RectGridHeightFn.standard 1 3)
    rw [hK, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, Fin.sum_univ_three, RectGridHeightFn.standard_apply]
    omega

/-- **`1 × 3` Counterexample to Theorem 4.1**: on the $1 \times 3$ strip,
`diagDispSum 1 3 = 2` strictly exceeds `(miuraOrigamiFlipGraph α₁ α₂ 1 3).diam = 1`. -/
theorem not_diagDispSum_le_diam_miuraOrigamiFlipGraph_one_three {R : Type*}
    [AddCommGroup R] [LinearOrder R] (α₁ α₂ : R) :
    ¬ (diagDispSum 1 3 ≤ (miuraOrigamiFlipGraph α₁ α₂ 1 3).diam) := by
  rw [diagDispSum_one_three, diam_miuraOrigamiFlipGraph_one_three]
  omega

/-- Real Euclidean angle specialization of
`not_diagDispSum_le_diam_miuraOrigamiFlipGraph_one_three`. -/
theorem not_diagDispSum_le_diam_miuraOrigamiFlipGraph_real_one_three (θ : ℝ) :
    ¬ (diagDispSum 1 3 ≤ (miuraOrigamiFlipGraph θ (Real.pi - θ) 1 3).diam) :=
  not_diagDispSum_le_diam_miuraOrigamiFlipGraph_one_three θ (Real.pi - θ)

/-- **`1 × 3` Opposite-Gradient Witness**: for the Miura-ori assignments corresponding to
`RectGridHeightFn.standard 1 3` and `-RectGridHeightFn.standard 1 3`, the flip distance in
`miuraOrigamiFlipGraph α₁ α₂ 1 3` is `1` while the halved-difference $\ell_1$ median dispersion
is `2`. -/
theorem dist_miuraOrigamiFlipGraph_one_three_standard_neg {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) :
    let f₁ := (miuraOriEquivHeightFn h1 h2 1 3).symm (RectGridHeightFn.standard 1 3)
    let f₂ := (miuraOriEquivHeightFn h1 h2 1 3).symm (-RectGridHeightFn.standard 1 3)
    (miuraOrigamiFlipGraph α₁ α₂ 1 3).dist f₁ f₂ = 1 ∧
      l1MedianDisp (halvedDiff (miuraOriToHeightFn h1 h2 f₁.2)
        (miuraOriToHeightFn h1 h2 f₂.2)) = 2 := by
  intro f₁ f₂
  have hf_ne : f₁ ≠ f₂ := by
    intro heq
    have hst : RectGridHeightFn.standard 1 3 = -RectGridHeightFn.standard 1 3 := by
      have h' := congrArg (miuraOriEquivHeightFn h1 h2 1 3) heq
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    have h01 := congrArg (fun h : RectGridHeightFn 1 3 ↦ h (0, 1)) hst
    simp only [RectGridHeightFn.neg_apply, RectGridHeightFn.standard_apply] at h01
    omega
  have hadj : (miuraOrigamiFlipGraph α₁ α₂ 1 3).Adj f₁ f₂ := by
    rw [miuraOrigamiFlipGraph_one_three_eq_top]
    exact hf_ne
  have hdist : (miuraOrigamiFlipGraph α₁ α₂ 1 3).dist f₁ f₂ = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have he1 : miuraOriToHeightFn h1 h2 f₁.2 = RectGridHeightFn.standard 1 3 := by
    dsimp only [f₁]
    rw [← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply]
  have he2 : miuraOriToHeightFn h1 h2 f₂.2 = -RectGridHeightFn.standard 1 3 := by
    dsimp only [f₂]
    rw [← miuraOriEquivHeightFn_apply, Equiv.apply_symm_apply]
  have hhalf :
      halvedDiff (miuraOriToHeightFn h1 h2 f₁.2) (miuraOriToHeightFn h1 h2 f₂.2) =
        fun v ↦ -RectGridHeightFn.standard 1 3 v := by
    ext v
    rw [halvedDiff_apply, he1, he2, RectGridHeightFn.neg_apply]
    omega
  refine ⟨hdist, ?_⟩
  rw [hhalf, l1MedianDisp_neg, ← diagDispSum_def, diagDispSum_one_three]

/-- **`1 × 3` Counterexample to Equation (3)**: there exist vertices $f_1, f_2$ of
`miuraOrigamiFlipGraph α₁ α₂ 1 3` whose flip distance differs from the halved-difference
$\ell_1$ median dispersion. -/
theorem not_dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff_one_three {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) :
    ∃ f₁ f₂ :
      {f : MVAssignment (StampCrease 1 3) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f},
      (miuraOrigamiFlipGraph α₁ α₂ 1 3).dist f₁ f₂ ≠
        l1MedianDisp (halvedDiff (miuraOriToHeightFn h1 h2 f₁.2)
          (miuraOriToHeightFn h1 h2 f₂.2)) := by
  obtain ⟨hdist, hdisp⟩ := dist_miuraOrigamiFlipGraph_one_three_standard_neg h1 h2
  refine ⟨(miuraOriEquivHeightFn h1 h2 1 3).symm (RectGridHeightFn.standard 1 3),
    (miuraOriEquivHeightFn h1 h2 1 3).symm (-RectGridHeightFn.standard 1 3), ?_⟩
  omega

/-- **`1 × 3` Counterexample to Proposition 4.2**: on the $1 \times 3$ strip, the
diameter of `miuraOrigamiFlipGraph` is strictly smaller than the supremum of `l1MedianDisp`
over realizable halved height differences. -/
theorem not_diam_miuraOrigamiFlipGraph_eq_sup_realizable_one_three {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {α₁ α₂ : R}
    (h1 : 0 < α₁) (h2 : α₁ < α₂) :
    (miuraOrigamiFlipGraph α₁ α₂ 1 3).diam ≠
      sSup {d : ℕ | ∃ f₁ f₂ :
        {f : MVAssignment (StampCrease 1 3) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f},
        l1MedianDisp
          (halvedDiff (miuraOriToHeightFn h1 h2 f₁.2) (miuraOriToHeightFn h1 h2 f₂.2)) = d} := by
  let S : Set ℕ := {d : ℕ | ∃ f₁ f₂ :
    {f : MVAssignment (StampCrease 1 3) // IsLocallyFlatFoldableMiuraOri α₁ α₂ f},
    l1MedianDisp
      (halvedDiff (miuraOriToHeightFn h1 h2 f₁.2) (miuraOriToHeightFn h1 h2 f₂.2)) = d}
  have hbdd : BddAbove S := by
    refine ⟨maxLipschitzDisp 1 3, ?_⟩
    rintro d ⟨f₁, f₂, rfl⟩
    exact l1MedianDisp_le_maxLipschitzDisp (isIntOneLipschitz_halvedDiff _ _)
  obtain ⟨_, hdisp⟩ := dist_miuraOrigamiFlipGraph_one_three_standard_neg h1 h2
  have h2mem : 2 ∈ S := ⟨_, _, hdisp⟩
  have h2le : 2 ≤ sSup S := le_csSup hbdd h2mem
  rw [diam_miuraOrigamiFlipGraph_one_three]
  change 1 ≠ sSup S
  omega

end OneThreeErratumCounterexamples

end Papers.arxiv_2606_22614
