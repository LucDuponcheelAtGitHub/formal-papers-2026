module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lior Pachter, "Optimal pebbling of the hypercube", arXiv:2606.01685 (v2),
https://arxiv.org/abs/2606.01685v2. Original paper copyright (c) 2026 Lior Pachter, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Combinatorics.GraphPebbling.BoxProduct
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Hypercube Cartesian Product Composition Step

Deterministic Cartesian product composition step on binary hypercubes `SimpleGraph.hypercubeGraph`
($Q_n = Q_a \mathbin{\square} Q_m$):

1. **Hypercube fiber-product distributions**: `SimpleGraph.hypercubeProductDist` transports
   `SimpleGraph.pebblingBoxFiberDist E F` across `SimpleGraph.hypercubeGraphAddIsoBoxProd a m`,
   preserving total pebble size, occupied-pile lower bounds, and demand/unit solvability.
2. **Product / composition step and recursive composition**: bounding
   `(hypercubeGraph (a + m)).optimalPebblingNumber` and `(hypercubeGraph n).optimalPebblingNumber`
   (`n = a + m`) above by `(1 + δ) * |E| * (4 / 3) ^ a`, together with distribution-level
   composition helpers preserving occupied-pile lower bounds `B`.
3. **Concrete witness on $Q_2 = Q_1 \mathbin{\square} Q_1$**: instantiating the product step at
   `a = 1`, `m = 1` with `E = pebblingSingleStack (fun _ ↦ false) 2` establishes
   `(hypercubeGraph 2).optimalPebblingNumber ≤ 3`.

## Main declarations
* `SimpleGraph.hypercubeProductDist`, `SimpleGraph.pebblingSize_hypercubeProductDist`,
  `SimpleGraph.le_hypercubeProductDist_of_pos`,
  `SimpleGraph.IsDemandSolvable.hypercubeProductDist`,
  `SimpleGraph.IsPebblingSolvable.hypercubeProductDist`.
* `SimpleGraph.pebblingSize_hypercubeProductDist_le`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_add_le_sum`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_add_le`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_le_of_product`,
  `SimpleGraph.exists_isPebblingSolvable_hypercubeGraph_add`,
  `SimpleGraph.exists_isPebblingSolvable_hypercubeGraph_of_product`.
* `SimpleGraph.isPebblingSolvable_hypercubeGraph_one_singleStack`,
  `SimpleGraph.optimalDemandPebblingNumber_hypercubeGraph_one_two`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_two_le`.

## Source correspondence
* `main.tex` (`arXiv:2606.01685v2`):
  * `\label{def:product}`: `SimpleGraph.hypercubeProductDist`,
    `SimpleGraph.hypercubeProductDist_def`, `SimpleGraph.hypercubeProductDist_apply`,
    `SimpleGraph.pebblingSize_hypercubeProductDist`, `SimpleGraph.le_hypercubeProductDist_of_pos`,
    `SimpleGraph.IsDemandSolvable.hypercubeProductDist`,
    `SimpleGraph.IsPebblingSolvable.hypercubeProductDist`.
  * `\label{lem:product-step}`: `SimpleGraph.pebblingSize_hypercubeProductDist_le`,
    `SimpleGraph.optimalPebblingNumber_hypercubeGraph_add_le_sum`,
    `SimpleGraph.optimalPebblingNumber_hypercubeGraph_add_le`,
    `SimpleGraph.optimalPebblingNumber_hypercubeGraph_le_of_product`,
    `SimpleGraph.isPebblingSolvable_hypercubeGraph_one_singleStack`,
    `SimpleGraph.optimalDemandPebblingNumber_hypercubeGraph_one_two`,
    `SimpleGraph.optimalPebblingNumber_hypercubeGraph_two_le`.
  * `\label{lem:recurrence}`: `SimpleGraph.exists_isPebblingSolvable_hypercubeGraph_add`,
    `SimpleGraph.exists_isPebblingSolvable_hypercubeGraph_of_product`.

## Formalization Notes
None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Hypercube Fiber-Product Distributions -/
section HypercubeProductDist

/-- Fiber-product pebbling distribution on `Fin (a + m) → Bool` obtained by transporting
`pebblingBoxFiberDist E F` across `hypercubeGraphAddIsoBoxProd a m`. -/
def hypercubeProductDist {a m : ℕ} (E : (Fin m → Bool) → ℕ)
    (F : (Fin m → Bool) → (Fin a → Bool) → ℕ) : (Fin (a + m) → Bool) → ℕ :=
  fun v ↦ pebblingBoxFiberDist E F (hypercubeGraphAddIsoBoxProd a m v)

/-- Definitional expansion of `SimpleGraph.hypercubeProductDist`. -/
theorem hypercubeProductDist_def {a m : ℕ} (E : (Fin m → Bool) → ℕ)
    (F : (Fin m → Bool) → (Fin a → Bool) → ℕ) :
    hypercubeProductDist E F =
      fun v ↦ pebblingBoxFiberDist E F (hypercubeGraphAddIsoBoxProd a m v) := rfl

/-- Pointwise evaluation of `SimpleGraph.hypercubeProductDist` at `v : Fin (a + m) → Bool`. -/
@[simp, grind =]
theorem hypercubeProductDist_apply {a m : ℕ} (E : (Fin m → Bool) → ℕ)
    (F : (Fin m → Bool) → (Fin a → Bool) → ℕ) (v : Fin (a + m) → Bool) :
    hypercubeProductDist E F v =
      pebblingBoxFiberDist E F (hypercubeGraphAddIsoBoxProd a m v) := rfl

/-- Total pebble size of `hypercubeProductDist E F` equals the sum of fiber sizes
`pebblingSize (F z)` over all occupied vertices `z : Fin m → Bool` (`0 < E z`). -/
theorem pebblingSize_hypercubeProductDist {a m : ℕ} (E : (Fin m → Bool) → ℕ)
    (F : (Fin m → Bool) → (Fin a → Bool) → ℕ) :
    pebblingSize (hypercubeProductDist E F) =
      ∑ z : Fin m → Bool, if 0 < E z then pebblingSize (F z) else 0 := by
  change pebblingSize (pebblingBoxFiberDist E F ∘ (hypercubeGraphAddIsoBoxProd a m).toEquiv) = _
  rw [pebblingSize_comp_equiv, pebblingSize_pebblingBoxFiberDist]

/-- If every positive pile of `F z` on an occupied fiber `0 < E z` has size at least `B`, then
every positive pile of `hypercubeProductDist E F` has size at least `B`. -/
theorem le_hypercubeProductDist_of_pos {a m B : ℕ} {E : (Fin m → Bool) → ℕ}
    {F : (Fin m → Bool) → (Fin a → Bool) → ℕ}
    (h : ∀ z : Fin m → Bool, 0 < E z → ∀ x : Fin a → Bool, 0 < F z x → B ≤ F z x)
    {v : Fin (a + m) → Bool} (hv : 0 < hypercubeProductDist E F v) :
    B ≤ hypercubeProductDist E F v :=
  le_pebblingBoxFiberDist_of_pos h hv

/-- Demand composition on `hypercubeGraph (a + m)`: if `E` is `T`-solvable on `hypercubeGraph m`
and `F z` is `(E z)`-solvable on `hypercubeGraph a` whenever `0 < E z`, then
`hypercubeProductDist E F` is `T`-solvable on `hypercubeGraph (a + m)`. -/
theorem IsDemandSolvable.hypercubeProductDist {a m T : ℕ} {E : (Fin m → Bool) → ℕ}
    {F : (Fin m → Bool) → (Fin a → Bool) → ℕ} (hE : (hypercubeGraph m).IsDemandSolvable T E)
    (hF : ∀ z : Fin m → Bool, 0 < E z → (hypercubeGraph a).IsDemandSolvable (E z) (F z)) :
    (hypercubeGraph (a + m)).IsDemandSolvable T (SimpleGraph.hypercubeProductDist E F) :=
  ((hypercubeGraphAddIsoBoxProd a m).symm.isDemandSolvable_iff).mpr (hE.pebblingBoxFiberDist hF)

/-- Unit-demand fiber composition on `hypercubeGraph (a + m)`: if `E` is `1`-solvable on
`hypercubeGraph m` and `F z` is `(E z)`-solvable on `hypercubeGraph a` whenever `0 < E z`, then
`hypercubeProductDist E F` is `1`-solvable on `hypercubeGraph (a + m)`. -/
theorem IsPebblingSolvable.hypercubeProductDist {a m : ℕ} {E : (Fin m → Bool) → ℕ}
    {F : (Fin m → Bool) → (Fin a → Bool) → ℕ} (hE : (hypercubeGraph m).IsPebblingSolvable E)
    (hF : ∀ z : Fin m → Bool, 0 < E z → (hypercubeGraph a).IsDemandSolvable (E z) (F z)) :
    (hypercubeGraph (a + m)).IsPebblingSolvable (SimpleGraph.hypercubeProductDist E F) := by
  rw [isPebblingSolvable_iff] at hE ⊢; exact hE.hypercubeProductDist hF
end HypercubeProductDist

/-! ### 2. Product / Composition Step and Recursive Distribution Composition -/
section ProductStep

/-- Real pebble-size upper bound for `hypercubeProductDist E F` from per-fiber size bounds. -/
theorem pebblingSize_hypercubeProductDist_le {a m : ℕ} {δ : ℝ} {E : (Fin m → Bool) → ℕ}
    {F : (Fin m → Bool) → (Fin a → Bool) → ℕ}
    (hF : ∀ z : Fin m → Bool, 0 < E z →
      (pebblingSize (F z) : ℝ) ≤ (1 + δ) * (E z : ℝ) * ((4 : ℝ) / 3) ^ a) :
    (pebblingSize (hypercubeProductDist E F) : ℝ) ≤
      (1 + δ) * (pebblingSize E : ℝ) * ((4 : ℝ) / 3) ^ a := by
  rw [pebblingSize_hypercubeProductDist, Nat.cast_sum]
  calc
    ∑ z : Fin m → Bool, ((if 0 < E z then pebblingSize (F z) else 0 : ℕ) : ℝ)
        ≤ ∑ z : Fin m → Bool, (1 + δ) * (E z : ℝ) * ((4 : ℝ) / 3) ^ a := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hz : 0 < E z
      · simp only [hz, ↓reduceIte]; exact hF z hz
      · simp [Nat.eq_zero_of_not_pos hz]
    _ = (1 + δ) * (pebblingSize E : ℝ) * ((4 : ℝ) / 3) ^ a := by
      rw [pebblingSize_def, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]

/-- Integer fiber-sum upper bound on `(hypercubeGraph (a + m)).optimalPebblingNumber` for any
`1`-solvable distribution `E` on `hypercubeGraph m`. -/
theorem optimalPebblingNumber_hypercubeGraph_add_le_sum {a m : ℕ} {E : (Fin m → Bool) → ℕ}
    (hE : (hypercubeGraph m).IsPebblingSolvable E) :
    (hypercubeGraph (a + m)).optimalPebblingNumber ≤
      ∑ z : Fin m → Bool, if 0 < E z then
        (hypercubeGraph a).optimalDemandPebblingNumber (E z) else 0 := by
  rw [(hypercubeGraphAddIsoBoxProd a m).optimalPebblingNumber_eq]
  exact optimalPebblingNumber_boxProd_le_sum hE

/-- Hypercube product / composition step on `hypercubeGraph (a + m)`: if `E` is `1`-solvable on
`hypercubeGraph m` and every occupied `z` (`0 < E z`) satisfies
`((hypercubeGraph a).optimalDemandPebblingNumber (E z) : ℝ) ≤ (1 + δ) * (E z : ℝ) * (4 / 3) ^ a`,
then `((hypercubeGraph (a + m)).optimalPebblingNumber : ℝ) ≤
(1 + δ) * (pebblingSize E : ℝ) * (4 / 3) ^ a`. -/
theorem optimalPebblingNumber_hypercubeGraph_add_le {a m : ℕ} {δ : ℝ}
    {E : (Fin m → Bool) → ℕ} (hE : (hypercubeGraph m).IsPebblingSolvable E)
    (hfib : ∀ z : Fin m → Bool, 0 < E z →
      ((hypercubeGraph a).optimalDemandPebblingNumber (E z) : ℝ) ≤
        (1 + δ) * (E z : ℝ) * ((4 : ℝ) / 3) ^ a) :
    ((hypercubeGraph (a + m)).optimalPebblingNumber : ℝ) ≤
      (1 + δ) * (pebblingSize E : ℝ) * ((4 : ℝ) / 3) ^ a := by
  choose F hFsolv hFsize using fun z : Fin m → Bool ↦
    (hypercubeGraph a).exists_isDemandSolvable_pebblingSize_eq (E z)
  have hsolv : (hypercubeGraph (a + m)).IsPebblingSolvable (hypercubeProductDist E F) :=
    hE.hypercubeProductDist fun z _ ↦ hFsolv z
  exact (Nat.cast_le.mpr
    ((hypercubeGraph (a + m)).optimalPebblingNumber_le_of_isPebblingSolvable hsolv)).trans
    (pebblingSize_hypercubeProductDist_le fun z hz ↦ (hFsize z).symm ▸ hfib z hz)

/-- Hypercube product / composition step on `hypercubeGraph n` under `hn : n = a + m`
($Q_n = Q_a \mathbin{\square} Q_m$). -/
theorem optimalPebblingNumber_hypercubeGraph_le_of_product {n a m : ℕ} {δ : ℝ}
    (hn : n = a + m) {E : (Fin m → Bool) → ℕ} (hE : (hypercubeGraph m).IsPebblingSolvable E)
    (hfib : ∀ z : Fin m → Bool, 0 < E z →
      ((hypercubeGraph a).optimalDemandPebblingNumber (E z) : ℝ) ≤
        (1 + δ) * (E z : ℝ) * ((4 : ℝ) / 3) ^ a) :
    ((hypercubeGraph n).optimalPebblingNumber : ℝ) ≤
      (1 + δ) * (pebblingSize E : ℝ) * ((4 : ℝ) / 3) ^ a := by
  subst hn; exact optimalPebblingNumber_hypercubeGraph_add_le hE hfib

/-- Distribution-level product composition on `hypercubeGraph (a + m)` preserving occupied-pile
lower bounds `B`. -/
theorem exists_isPebblingSolvable_hypercubeGraph_add {a m B : ℕ} {δ : ℝ}
    {E : (Fin m → Bool) → ℕ} (hE : (hypercubeGraph m).IsPebblingSolvable E)
    (hfib : ∀ z : Fin m → Bool, 0 < E z → ∃ F_z : (Fin a → Bool) → ℕ,
      (hypercubeGraph a).IsDemandSolvable (E z) F_z ∧
      (pebblingSize F_z : ℝ) ≤ (1 + δ) * (E z : ℝ) * ((4 : ℝ) / 3) ^ a ∧
      ∀ x : Fin a → Bool, 0 < F_z x → B ≤ F_z x) :
    ∃ D : (Fin (a + m) → Bool) → ℕ, (hypercubeGraph (a + m)).IsPebblingSolvable D ∧
      (pebblingSize D : ℝ) ≤ (1 + δ) * (pebblingSize E : ℝ) * ((4 : ℝ) / 3) ^ a ∧
      ∀ v : Fin (a + m) → Bool, 0 < D v → B ≤ D v := by
  have hchoice : ∀ z : Fin m → Bool, ∃ F_z : (Fin a → Bool) → ℕ, 0 < E z →
      (hypercubeGraph a).IsDemandSolvable (E z) F_z ∧
      (pebblingSize F_z : ℝ) ≤ (1 + δ) * (E z : ℝ) * ((4 : ℝ) / 3) ^ a ∧
      ∀ x : Fin a → Bool, 0 < F_z x → B ≤ F_z x := fun z ↦ by
    by_cases hz : 0 < E z
    · obtain ⟨F_z, hsolv, hsize, hpile⟩ := hfib z hz; exact ⟨F_z, fun _ ↦ ⟨hsolv, hsize, hpile⟩⟩
    · exact ⟨0, fun hpos ↦ absurd hpos hz⟩
  choose F hF using hchoice
  exact ⟨hypercubeProductDist E F, hE.hypercubeProductDist (fun z hz ↦ (hF z hz).1),
    pebblingSize_hypercubeProductDist_le (fun z hz ↦ (hF z hz).2.1),
    fun _ hv ↦ le_hypercubeProductDist_of_pos (fun z hz ↦ (hF z hz).2.2) hv⟩

/-- Distribution-level product composition on `hypercubeGraph n` (`hn : n = a + m`), transporting
`hypercubeProductDist` across `hammingGraphCongr (finCongr hn.symm) (Equiv.refl Bool)`. -/
theorem exists_isPebblingSolvable_hypercubeGraph_of_product {n a m B : ℕ} {δ : ℝ}
    (hn : n = a + m) {E : (Fin m → Bool) → ℕ} (hE : (hypercubeGraph m).IsPebblingSolvable E)
    (hfib : ∀ z : Fin m → Bool, 0 < E z → ∃ F_z : (Fin a → Bool) → ℕ,
      (hypercubeGraph a).IsDemandSolvable (E z) F_z ∧
      (pebblingSize F_z : ℝ) ≤ (1 + δ) * (E z : ℝ) * ((4 : ℝ) / 3) ^ a ∧
      ∀ x : Fin a → Bool, 0 < F_z x → B ≤ F_z x) :
    ∃ D : (Fin n → Bool) → ℕ, (hypercubeGraph n).IsPebblingSolvable D ∧
      (pebblingSize D : ℝ) ≤ (1 + δ) * (pebblingSize E : ℝ) * ((4 : ℝ) / 3) ^ a ∧
      ∀ v : Fin n → Bool, 0 < D v → B ≤ D v := by
  obtain ⟨D₀, hsolv₀, hsize₀, hpile₀⟩ := exists_isPebblingSolvable_hypercubeGraph_add hE hfib
  let e : hypercubeGraph (a + m) ≃g hypercubeGraph n :=
    hammingGraphCongr (finCongr hn.symm) (Equiv.refl Bool)
  have hsize : pebblingSize (D₀ ∘ e.symm) = pebblingSize D₀ :=
    pebblingSize_comp_equiv e.toEquiv.symm D₀
  exact ⟨D₀ ∘ e.symm, (e.isPebblingSolvable_iff).mpr hsolv₀, hsize.symm ▸ hsize₀,
    fun v hv ↦ hpile₀ (e.symm v) hv⟩
end ProductStep

/-! ### 3. Concrete Witness on $Q_2 = Q_1 \mathbin{\square} Q_1$ -/
section ProductWitness

private def topFinTwoIsoHypercubeGraphOne : (⊤ : SimpleGraph (Fin 2)) ≃g hypercubeGraph 1 :=
  (hammingGraphUniqueIsoTop (Fin 1) (Fin 2)).symm.trans (uniformHammingGraphTwoIsoHypercubeGraph 1)

/-- Placing `2` pebbles at `fun _ ↦ false` solves every vertex of `hypercubeGraph 1` ($Q_1$). -/
theorem isPebblingSolvable_hypercubeGraph_one_singleStack :
    (hypercubeGraph 1).IsPebblingSolvable (pebblingSingleStack (fun _ : Fin 1 ↦ false) 2) := by
  intro v; cases hv : v 0
  · have hv_eq : v = fun _ : Fin 1 ↦ false := funext fun i ↦ by fin_cases i; exact hv
    subst hv_eq; exact canReachTarget_of_le (by simp)
  · have hv_eq : v = Function.update (fun _ : Fin 1 ↦ false) 0 true :=
      funext fun i ↦ by fin_cases i; simpa using hv
    rw [hv_eq]
    exact (adj_hypercubeGraph_update (fun _ : Fin 1 ↦ false) 0
      Bool.false_ne_true.symm).toWalk.pebblingReachable_pebblingSingleStack (by simp)

/-- Exact optimal demand-`2` pebbling number of the $1$-cube: $o_2(Q_1) = 3$. -/
theorem optimalDemandPebblingNumber_hypercubeGraph_one_two :
    (hypercubeGraph 1).optimalDemandPebblingNumber 2 = 3 :=
  (topFinTwoIsoHypercubeGraphOne.symm.optimalDemandPebblingNumber_eq 2).trans
    optimalDemandPebblingNumber_top_fin_two_two

/-- Concrete witness for the hypercube product step on $Q_2 = Q_1 \mathbin{\square} Q_1$
(`a = 1`, `m = 1`, `E = pebblingSingleStack (fun _ ↦ false) 2`, `δ = 1 / 8`):
`(hypercubeGraph 2).optimalPebblingNumber ≤ 3`. -/
theorem optimalPebblingNumber_hypercubeGraph_two_le :
    (hypercubeGraph 2).optimalPebblingNumber ≤ 3 := by
  let E : (Fin 1 → Bool) → ℕ := pebblingSingleStack (fun _ : Fin 1 ↦ false) 2
  have hfib : ∀ z : Fin 1 → Bool, 0 < E z →
      ((hypercubeGraph 1).optimalDemandPebblingNumber (E z) : ℝ) ≤
        (1 + (1 / 8 : ℝ)) * (E z : ℝ) * ((4 : ℝ) / 3) ^ 1 := by
    intro z hz
    have hz_eq : z = fun _ : Fin 1 ↦ false := by
      by_contra hne; exact Nat.not_lt_zero 0 ((pebblingSingleStack_of_ne 2 hne : E z = 0) ▸ hz)
    subst hz_eq
    rw [show E (fun _ : Fin 1 ↦ false) = 2 from pebblingSingleStack_self _ 2,
      optimalDemandPebblingNumber_hypercubeGraph_one_two]; norm_num
  have hreal := optimalPebblingNumber_hypercubeGraph_le_of_product (a := 1) (m := 1) rfl
    isPebblingSolvable_hypercubeGraph_one_singleStack hfib
  rw [pebblingSize_pebblingSingleStack] at hreal
  exact Nat.cast_le.mp (hreal.trans_eq (by norm_num : _ = ((3 : ℕ) : ℝ)))
end ProductWitness

end SimpleGraph
