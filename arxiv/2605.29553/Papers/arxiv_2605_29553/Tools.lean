module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guorui Ma, Zhifei Yan, "Sharp threshold for
   Hamilton cycles in randomly perturbed sparse graphs", arXiv:2605.29553 (v2),
   https://arxiv.org/abs/2605.29553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Booster
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.Sprinkling
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal

/-!
# Pósa Boosters and Sprinkling in Sparse Expanders

Formalizes the two standard rotation-extension tools under standard Lean axioms: Pósa's
quadratic lower bound on the number of boosters in connected non-Hamiltonian expanders (`lem_posa`,
`lem_posa_of_one_le`, `posa_counterexample_fin_two`, `posa_counterexample_neg_int`,
`lem_posa_intended_witness`), and high-probability Hamiltonicity of connected linear-sublinear
`2`-expanders after sprinkling `ω(n)` random edges (`lem_sprinkling_eventually`, `lem_sprinkling`,
`lem_sprinkling_of_isBigO`, `lem_sprinkling_intended_witness`).

## Main declarations

* `Papers.arxiv_2605_29553.lem_posa`, `Papers.arxiv_2605_29553.lem_posa_of_one_le`:
  quadratic Pósa booster lower bounds for connected non-Hamiltonian `2`-expanders.
* `Papers.arxiv_2605_29553.posa_counterexample_fin_two`,
  `Papers.arxiv_2605_29553.posa_counterexample_neg_int`:
  boundary counterexamples on `K_2` (`k = 0`) and `P_3` (`k = -3`).
* `Papers.arxiv_2605_29553.lem_posa_intended_witness`:
  intended-domain witness on `completeBipartiteGraph (Fin 2) (Fin 3)` (`5` vertices, `k = 1`).
* `Papers.arxiv_2605_29553.lem_sprinkling_eventually`,
  `Papers.arxiv_2605_29553.lem_sprinkling`,
  `Papers.arxiv_2605_29553.lem_sprinkling_of_isBigO`:
  sprinkling booster theorems for connected `n / 4`-bounded `2`-expanders.
* `Papers.arxiv_2605_29553.balancedBipartiteFin`,
  `Papers.arxiv_2605_29553.lem_sprinkling_intended_witness`:
  intended-domain witness on `V n = Fin n` with balanced complete bipartite graph
  `K_{⌊n/2⌋, ⌈n/2⌉}` (connected for `n ≥ 1`, `2`-expanding up to `n / 4`, non-Hamiltonian for
  all odd `n ≥ 3`), and `lam n = Real.log n`.

## Source correspondence

Corresponds to Section 2 of `HCbbl2.tex`:
* `\label{lem:posa}`: `lem_posa`, `lem_posa_of_one_le`, `posa_counterexample_fin_two`,
  `posa_counterexample_neg_int`, `lem_posa_intended_witness`.
* `\label{lem:sprinkling}`: `lem_sprinkling_eventually`, `lem_sprinkling`,
  `lem_sprinkling_of_isBigO`, `lem_sprinkling_intended_witness`.

## Formalization Notes

In `HCbbl2.tex`, the Pósa booster lemma is
stated for any connected non-Hamiltonian graph `G` on `n` vertices and any integer `k` satisfying
`|N_G(X) \ X| ≥ 2|X|` for every `X ⊆ V(G)` with `|X| ≤ k`. Two boundary cases require additional
hypotheses:
1. When `k = 0` and `n = 2`, the complete graph `K_2` (`(⊤ : SimpleGraph (Fin 2))`) is connected,
   non-Hamiltonian, and vacuously satisfies the expansion condition for `|X| ≤ 0`, yet has
   `0 < (0 + 1)^2 / 2` boosters (`posa_counterexample_fin_two`). Assuming `3 ≤ |V|` (`lem_posa`)
   or `1 ≤ k` (`lem_posa_of_one_le`) rules out `K_2`.
2. When `k ≤ -3` (such as `k = -3` on `SimpleGraph.pathGraph 3`), the expansion condition holds
   vacuously for all `X` with `|X| ≤ k`, yet `(k + 1)^2 / 2 = 2` exceeds the single non-edge
   booster of `P_3` (`posa_counterexample_neg_int`). Restricting `k : ℕ` (`0 ≤ k`) rules out
   negative integers.
-/

@[expose] public section

namespace Papers.arxiv_2605_29553

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Pósa Boosters Lemma -/

section PosaBoosters

/-- Pósa's booster lemma: if `G` is a connected non-Hamiltonian graph on at least `3` vertices
satisfying `#(G.externalNeighborFinset X) ≥ 2 * #X` for every vertex subset `X` of cardinality at
most `k`, then `G` has at least `(k + 1)^2 / 2` boosters. -/
theorem lem_posa {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected) (hnotHam : ¬ G.IsHamiltonian)
    (k : ℕ)
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    ((k + 1 : ℝ) ^ 2 / 2) ≤ (G.boosterFinset.card : ℝ) :=
  posa_booster_card_ge_real hcard hconn hnotHam hexp

/-- Pósa's booster lemma for positive expansion parameter `1 ≤ k`, where `3 ≤ |V|` follows
automatically from connectedness and singleton expansion. -/
theorem lem_posa_of_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hconn : G.Connected) (hnotHam : ¬ G.IsHamiltonian)
    (k : ℕ) (hk : 1 ≤ k)
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    ((k + 1 : ℝ) ^ 2 / 2) ≤ (G.boosterFinset.card : ℝ) :=
  posa_booster_card_ge_real_of_one_le hconn hnotHam hk hexp

/-- Boundary counterexample on `Fin 2` for `k = 0`: `⊤` on `2` vertices is connected,
non-Hamiltonian, and vacuously satisfies the `k = 0` expansion bound, yet has
`0 < (0 + 1)^2 / 2` boosters. -/
theorem posa_counterexample_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let k : ℕ := 0
    G.Connected ∧
      ¬ G.IsHamiltonian ∧
      (∀ X : Finset (Fin 2), X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) ∧
      ((G.boosterFinset.card : ℝ) < (0 + 1 : ℝ) ^ 2 / 2) :=
  posa_k2_boundary_witness

/-- Boundary counterexample for negative integer expansion parameter `k = -3`:
`SimpleGraph.pathGraph 3` is connected, non-Hamiltonian, and vacuously satisfies
`2 * |X| ≤ |N_G(X) \ X|` for all `|X| ≤ -3`, yet has at most
`1 < ((-3 : ℤ) + 1)^2 / 2 = 2` boosters. -/
theorem posa_counterexample_neg_int :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let k : ℤ := -3
    G.Connected ∧
      ¬ G.IsHamiltonian ∧
      (∀ X : Finset (Fin 3),
        (X.card : ℤ) ≤ k → 2 * (X.card : ℤ) ≤ (#(G.externalNeighborFinset X) : ℤ)) ∧
      ((G.boosterFinset.card : ℝ) < (((-3 : ℤ) + 1 : ℝ) ^ 2 / 2)) := by
  refine ⟨connected_pathGraph_add_one 2, ?_, ?_, ?_⟩
  · refine not_isHamiltonian_of_neighbor_subset (by decide) (S := {0, 2}) (T := {1})
      ⟨0, by decide⟩ ?_ (Or.inl (by decide))
    intro x hx y hy
    fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
  · intro X hX
    omega
  · have hsub : (pathGraph 3).boosterFinset ⊆ ({s((0 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by
      intro e he
      rw [mem_boosterFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [isBooster_mk] at he
        fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj, Sym2.eq_swap]
    have hcard_le : (pathGraph 3).boosterFinset.card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    have hcard_r : ((pathGraph 3).boosterFinset.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
    linarith

/-- Intended-domain witness for `lem_posa` on `completeBipartiteGraph (Fin 2) (Fin 3)` (`5`
vertices, `k = 1`). -/
theorem lem_posa_intended_witness :
    let V := Fin 2 ⊕ Fin 3
    let G : SimpleGraph V := completeBipartiteGraph (Fin 2) (Fin 3)
    let k : ℕ := 1
    3 ≤ Fintype.card V ∧
      G.Connected ∧
      ¬ G.IsHamiltonian ∧
      (∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) ∧
      ((k + 1 : ℝ) ^ 2 / 2) ≤ (G.boosterFinset.card : ℝ) := by
  intro V G k
  have hcard : 3 ≤ Fintype.card V := by simp [V]
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun x ↦ ?_⟩
    have hadj0 : G.Adj (Sum.inl 0) (Sum.inr 0) := by simp [G]
    rcases x with i | j
    · exact hadj0.reachable.trans (by simp [G] : G.Adj (Sum.inr 0) (Sum.inl i)).reachable
    · exact (by simp [G] : G.Adj (Sum.inl 0) (Sum.inr j)).reachable
  have hnotHam : ¬ G.IsHamiltonian := by
    let S : Finset V := Finset.univ.image Sum.inr
    let T : Finset V := Finset.univ.image Sum.inl
    refine not_isHamiltonian_of_neighbor_subset (by simp [V]) (S := S) (T := T)
      ⟨Sum.inr 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ ?_ (Or.inl ?_)
    · rintro x hx y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rcases y with i | j'
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · simp [G] at hy
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
      simp
  have hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X) := by
    intro X hX
    rcases Nat.eq_zero_or_pos #X with hx0 | hx1
    · rw [hx0]
      simp
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : #X = 1)
      rcases x with i | j
      · have hsub : (Finset.univ : Finset (Fin 3)).image Sum.inr ⊆
            G.externalNeighborFinset {Sum.inl i} := by
          rintro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          rw [mem_externalNeighborFinset_iff]
          exact ⟨by simp, Sum.inl i, Finset.mem_singleton_self _, by simp [G]⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
          at hle
        omega
      · have hsub : (Finset.univ : Finset (Fin 2)).image Sum.inl ⊆
            G.externalNeighborFinset {Sum.inr j} := by
          rintro y hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          rw [mem_externalNeighborFinset_iff]
          exact ⟨by simp, Sum.inr j, Finset.mem_singleton_self _, by simp [G]⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
          at hle
        omega
  exact ⟨hcard, hconn, hnotHam, hexp, lem_posa G hcard hconn hnotHam k hexp⟩

end PosaBoosters

/-! ### 2. Sprinkling Boosters Lemma -/

section SprinklingBoosters

/-- Asymptotic sprinkling boosters lemma: along any sequence of `n`-vertex graphs `G n` that are
eventually connected and `2`-expanders up to size `n / 4`, sprinkling random edges with edge
probability `p n = lam n / n` (`lam n → ∞`) yields a Hamiltonian graph with probability tending
to `1`. -/
theorem lem_sprinkling_eventually
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (G : ∀ n, SimpleGraph (V n))
    (hexp : ∀ᶠ n in atTop, ∀ X : Finset (V n),
      X.card ≤ n / 4 → 2 * X.card ≤ #((G n).externalNeighborFinset X))
    (hconn : ∀ᶠ n in atTop, (G n).Connected)
    (lam : ℕ → ℝ) (hlam_top : Tendsto lam atTop atTop)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (p n : ℝ) = lam n / n) :
    Tendsto
      (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
  have hcard3 : ∀ᶠ n in atTop, 3 ≤ Fintype.card (V n) :=
    (eventually_ge_atTop 3).mono fun n hn ↦ (hcard n).symm ▸ hn
  have hexp' : ∀ᶠ n in atTop, ∀ X : Finset (V n),
      X.card ≤ Fintype.card (V n) / 4 → 2 * X.card ≤ #((G n).externalNeighborFinset X) :=
    hexp.mono fun n hn X hX ↦ hn X (hX.trans_eq (by rw [hcard n]))
  have hp' : Tendsto (fun n ↦ (p n : ℝ) * (Fintype.card (V n) : ℝ)) atTop atTop := by
    refine hlam_top.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hcard n, hpn, div_mul_cancel₀ _ hn_pos.ne']
  exact tendsto_binomialRandom_isHamiltonian_sup_of_expander G hcard3 hconn hexp' p hp'

/-- Sprinkling boosters lemma for sequences of `n`-vertex graphs `G n` that are connected for
all `1 ≤ n` and `2`-expanders up to size `n / 4` for all `n`. -/
theorem lem_sprinkling
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (G : ∀ n, SimpleGraph (V n))
    (hexp : ∀ n, ∀ X : Finset (V n),
      X.card ≤ n / 4 → 2 * X.card ≤ #((G n).externalNeighborFinset X))
    (hconn : ∀ n, 1 ≤ n → (G n).Connected)
    (lam : ℕ → ℝ) (hlam_top : Tendsto lam atTop atTop)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (p n : ℝ) = lam n / n) :
    Tendsto
      (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) :=
  lem_sprinkling_eventually hcard G (Eventually.of_forall hexp)
    ((eventually_ge_atTop 1).mono hconn) lam hlam_top p hp

/-- Sprinkling boosters lemma with existential probability sequence `p : ℕ → unitInterval`: when
`lam n → ∞` and `lam = O(log n)`, there exists `p : ℕ → unitInterval` eventually equal to
`lam n / n` such that `G n ⊔ R` is Hamiltonian with probability tending to `1`. -/
theorem lem_sprinkling_of_isBigO
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (G : ∀ n, SimpleGraph (V n))
    (hexp : ∀ n, ∀ X : Finset (V n),
      X.card ≤ n / 4 → 2 * X.card ≤ #((G n).externalNeighborFinset X))
    (hconn : ∀ n, 1 ≤ n → (G n).Connected)
    (lam : ℕ → ℝ) (hlam_top : Tendsto lam atTop atTop)
    (hlam_log : lam =O[atTop] fun n : ℕ ↦ Real.log n) :
    ∃ p : ℕ → unitInterval,
      (∀ᶠ n in atTop, (p n : ℝ) = lam n / n) ∧
      Tendsto
        (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
        atTop (nhds 1) := by
  let p : ℕ → unitInterval := fun n ↦
    ⟨max 0 (min 1 (lam n / n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨C, hC_pos, hC_bound⟩ := (Asymptotics.isBigO_iff').mp hlam_log
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C * |Real.log (2 * C)|)
  have hp_ev : ∀ᶠ n in atTop, (p n : ℝ) = lam n / n := by
    filter_upwards [eventually_ge_atTop (max 2 N), hlam_top.eventually_ge_atTop 0,
      hC_bound] with n hn hlam_nn hbound
    have hn2 : 2 ≤ n := (le_max_left 2 N).trans hn
    have hnN : N ≤ n := (le_max_right 2 N).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos h1n
    have hlam_le_C : lam n ≤ C * Real.log n := by
      have h1 : lam n ≤ ‖lam n‖ := Real.le_norm_self (lam n)
      have h2 : ‖Real.log n‖ = Real.log n := Real.norm_of_nonneg hlog_pos.le
      rw [h2] at hbound
      linarith
    have ha_pos : 0 < 2 * C := by positivity
    have hdiv_pos : 0 < (n : ℝ) / (2 * C) := div_pos hn_pos ha_pos
    have hlog_split : Real.log n = Real.log (2 * C) + Real.log ((n : ℝ) / (2 * C)) := by
      rw [← Real.log_mul ha_pos.ne' hdiv_pos.ne', mul_div_cancel₀ _ ha_pos.ne']
    have hlog_sub : Real.log ((n : ℝ) / (2 * C)) ≤ (n : ℝ) / (2 * C) :=
      (Real.log_le_sub_one_of_pos hdiv_pos).trans (by linarith)
    have hC_log_le : C * Real.log n ≤ (n : ℝ) := by
      have hmul1 : C * Real.log n ≤ C * (Real.log (2 * C) + (n : ℝ) / (2 * C)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
      have hmul2 : C * (Real.log (2 * C) + (n : ℝ) / (2 * C)) =
          C * Real.log (2 * C) + (n : ℝ) / 2 := by
        rw [mul_add, mul_div_assoc', mul_comm C (n : ℝ),
          mul_div_mul_right (n : ℝ) 2 hC_pos.ne']
      have hmul3 : C * Real.log n ≤ C * Real.log (2 * C) + (n : ℝ) / 2 := hmul1.trans_eq hmul2
      have hC_abs : C * Real.log (2 * C) ≤ (n : ℝ) / 2 := by
        have hN' : 2 * C * |Real.log (2 * C)| ≤ (n : ℝ) :=
          hN.trans (Nat.cast_le.mpr hnN)
        have hle1 : C * Real.log (2 * C) ≤ C * |Real.log (2 * C)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hC_pos.le
        linarith
      linarith
    have hval_nn : 0 ≤ lam n / n := div_nonneg hlam_nn hn_pos.le
    have hval_le1 : lam n / n ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    dsimp [p]
    rw [min_eq_right hval_le1, max_eq_right hval_nn]
  exact ⟨p, hp_ev, lem_sprinkling hcard G hexp hconn lam hlam_top p hp_ev⟩

/-- Balanced complete bipartite graph `K_{⌊n/2⌋, ⌈n/2⌉}` on `Fin n`, joining vertices with
`u.val < n / 2` to vertices with `n / 2 ≤ v.val`. -/
def balancedBipartiteFin (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val < n / 2 ∧ n / 2 ≤ v.val) ∨ (n / 2 ≤ u.val ∧ v.val < n / 2)
  symm.symm _ _ h := h.elim (fun h1 ↦ Or.inr h1.symm) (fun h2 ↦ Or.inl h2.symm)
  loopless.irrefl _ h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Decidable adjacency instance for `balancedBipartiteFin`. -/
instance instDecidableRelBalancedBipartiteFin (n : ℕ) :
    DecidableRel (balancedBipartiteFin n).Adj := fun u v ↦ by
  dsimp [balancedBipartiteFin]
  infer_instance

private lemma balancedBipartiteFin_connected (n : ℕ) (hn : 1 ≤ n) :
    (balancedBipartiteFin n).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hn⟩, fun v ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · have : v = ⟨0, hn⟩ := Subsingleton.elim _ _
    subst this
    exact Reachable.refl _
  · have hn2 : 2 ≤ n := by omega
    have hr_pos : n / 2 < n := by omega
    let r0 : Fin n := ⟨n / 2, hr_pos⟩
    have hadj0 : (balancedBipartiteFin n).Adj ⟨0, hn⟩ r0 := Or.inl ⟨by dsimp; omega, le_rfl⟩
    by_cases hv : v.val < n / 2
    · have hadj1 : (balancedBipartiteFin n).Adj r0 v := Or.inr ⟨le_rfl, hv⟩
      exact hadj0.reachable.trans hadj1.reachable
    · have hadj2 : (balancedBipartiteFin n).Adj ⟨0, hn⟩ v :=
        Or.inl ⟨by dsimp; omega, Nat.le_of_not_lt hv⟩
      exact hadj2.reachable

private lemma card_filter_val_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ u.val < k).card = k := by
  have hbij : (Finset.univ.filter fun u : Fin n ↦ u.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
    have hik : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
    exact ⟨⟨i, hik⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩
  simpa using hbij

private lemma balancedBipartiteFin_expander (n : ℕ) (X : Finset (Fin n)) (hX : X.card ≤ n / 4) :
    2 * X.card ≤ #((balancedBipartiteFin n).externalNeighborFinset X) := by
  let A : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val < n / 2
  let B : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ n / 2 ≤ u.val
  have hA_card : A.card = n / 2 := card_filter_val_lt n (n / 2) (Nat.div_le_self n 2)
  have hB_card : B.card = n - n / 2 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u huA huB
      have h1 := (Finset.mem_filter.mp huA).2
      have h2 := (Finset.mem_filter.mp huB).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext u
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hA_card] at hsum
    omega
  have hdisj_AB : Disjoint (X ∩ A) (X ∩ B) := by
    rw [Finset.disjoint_left]
    intro u huA huB
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp huA).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp huB).2).2
    omega
  have hX_split : X = (X ∩ A) ∪ (X ∩ B) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, A, B, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hu ↦ if h : u.val < n / 2 then Or.inl ⟨hu, h⟩ else Or.inr ⟨hu, Nat.le_of_not_lt h⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hX_card : X.card = (X ∩ A).card + (X ∩ B).card := by
    conv_lhs => rw [hX_split]
    exact Finset.card_union_of_disjoint hdisj_AB
  have hB_sub : (X ∩ A).Nonempty →
      B \ X ⊆ (balancedBipartiteFin n).externalNeighborFinset X := by
    rintro ⟨a, ha⟩ b hb
    rw [Finset.mem_sdiff] at hb
    rw [mem_externalNeighborFinset_iff]
    refine ⟨hb.2, a, (Finset.mem_inter.mp ha).1, Or.inl ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
    · exact (Finset.mem_filter.mp hb.1).2
  have hA_sub : (X ∩ B).Nonempty →
      A \ X ⊆ (balancedBipartiteFin n).externalNeighborFinset X := by
    rintro ⟨b, hb⟩ a ha
    rw [Finset.mem_sdiff] at ha
    rw [mem_externalNeighborFinset_iff]
    refine ⟨ha.2, b, (Finset.mem_inter.mp hb).1, Or.inr ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
    · exact (Finset.mem_filter.mp ha.1).2
  have hB_sdiff : #(B \ X) = B.card - (X ∩ B).card := by
    have hsub : X ∩ B ⊆ B := Finset.inter_subset_right
    have heq : B \ X = B \ (X ∩ B) := by ext y; simp [and_comm]
    rw [heq, Finset.card_sdiff_of_subset hsub]
  have hA_sdiff : #(A \ X) = A.card - (X ∩ A).card := by
    have hsub : X ∩ A ⊆ A := Finset.inter_subset_right
    have heq : A \ X = A \ (X ∩ A) := by ext y; simp [and_comm]
    rw [heq, Finset.card_sdiff_of_subset hsub]
  have hAB_le : (X ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  have hBA_le : (X ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hn_two_div : 2 * (n / 4) ≤ n / 2 := by omega
  have hA_two : 2 * X.card ≤ A.card := by omega
  have hB_two : 2 * X.card ≤ B.card := by omega
  by_cases hXA : (X ∩ A).Nonempty <;> by_cases hXB : (X ∩ B).Nonempty
  · have hdisj_sdiff : Disjoint (A \ X) (B \ X) := by
      rw [Finset.disjoint_left]
      intro u huA huB
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huA).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huB).1).2
      omega
    have hunion_sub : (A \ X) ∪ (B \ X) ⊆ (balancedBipartiteFin n).externalNeighborFinset X :=
      Finset.union_subset (hA_sub hXB) (hB_sub hXA)
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_sdiff, hA_sdiff, hB_sdiff] at hle
    have hbound : 2 * X.card ≤ A.card - (X ∩ A).card + (B.card - (X ∩ B).card) := by omega
    exact hbound.trans hle
  · have hXB0 : (X ∩ B).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hXB)
    have hle := Finset.card_le_card (hB_sub hXA)
    rw [hB_sdiff, hXB0] at hle
    omega
  · have hXA0 : (X ∩ A).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hXA)
    have hle := Finset.card_le_card (hA_sub hXB)
    rw [hA_sdiff, hXA0] at hle
    omega
  · have hXA0 : (X ∩ A).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hXA)
    have hXB0 : (X ∩ B).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hXB)
    omega

private lemma balancedBipartiteFin_odd_not_isHamiltonian (m : ℕ) :
    ¬ (balancedBipartiteFin (2 * m + 3)).IsHamiltonian := by
  let S : Finset (Fin (2 * m + 3)) := Finset.univ.filter fun u ↦ (2 * m + 3) / 2 ≤ u.val
  let T : Finset (Fin (2 * m + 3)) := Finset.univ.filter fun u ↦ u.val < (2 * m + 3) / 2
  have hS_pos : S.Nonempty :=
    ⟨⟨(2 * m + 3) / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hT_card : T.card = m + 1 := by
    have hdiv : (2 * m + 3) / 2 = m + 1 := by omega
    simpa [T, hdiv] using card_filter_val_lt (2 * m + 3) ((2 * m + 3) / 2) (Nat.div_le_self _ 2)
  have hS_card : S.card = m + 2 := by
    have hdisj : Disjoint T S := by
      rw [Finset.disjoint_left]
      intro u huT huS
      have h1 := (Finset.mem_filter.mp huT).2
      have h2 := (Finset.mem_filter.mp huS).2
      omega
    have hunion : T ∪ S = Finset.univ := by
      ext u
      simp only [T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hT_card] at hsum
    omega
  refine not_isHamiltonian_of_neighbor_subset (by simp) (S := S) (T := T) hS_pos ?_
    (Or.inl (by omega))
  intro u hu v huv
  rcases huv with ⟨h1, _⟩ | ⟨_, hv⟩
  · exfalso
    have h2 := (Finset.mem_filter.mp hu).2
    omega
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩

/-- Intended-domain witness for `lem_sprinkling` on `V n = Fin n`, the balanced complete bipartite
graph `K_{⌊n/2⌋, ⌈n/2⌉}` (`balancedBipartiteFin n`, connected for `n ≥ 1`, `2`-expanding up to
`n / 4`, and non-Hamiltonian for all odd `n ≥ 3`), and `lam n = Real.log n`. -/
theorem lem_sprinkling_intended_witness :
    let V : ℕ → Type := fun n ↦ Fin n
    let G : ∀ n, SimpleGraph (V n) := balancedBipartiteFin
    let lam : ℕ → ℝ := fun n ↦ Real.log n
    (∀ n, 1 ≤ n → (G n).Connected) ∧
    (∀ n, ∀ X : Finset (V n),
      X.card ≤ Fintype.card (V n) / 4 →
        2 * X.card ≤ #((G n).externalNeighborFinset X)) ∧
    (∀ m : ℕ, ¬ (G (2 * m + 3)).IsHamiltonian) ∧
    Tendsto lam atTop atTop ∧
    (lam =O[atTop] fun n : ℕ ↦ Real.log n) ∧
    ∃ p : ℕ → unitInterval,
      (∀ᶠ n in atTop, (p n : ℝ) = lam n / Fintype.card (V n)) ∧
      Tendsto
        (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
        atTop (nhds 1) := by
  intro V G lam
  have hconn : ∀ n, 1 ≤ n → (G n).Connected := balancedBipartiteFin_connected
  have hexp : ∀ n, ∀ X : Finset (V n),
      X.card ≤ Fintype.card (V n) / 4 → 2 * X.card ≤ #((G n).externalNeighborFinset X) := by
    intro n X hX
    rw [Fintype.card_fin] at hX
    exact balancedBipartiteFin_expander n X hX
  have hnotHam : ∀ m : ℕ, ¬ (G (2 * m + 3)).IsHamiltonian :=
    balancedBipartiteFin_odd_not_isHamiltonian
  have hlam_top : Tendsto lam atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlam_log : lam =O[atTop] fun n : ℕ ↦ Real.log n := isBigO_refl _ _
  obtain ⟨p, hp, htend⟩ := lem_sprinkling_of_isBigO (V := V) Fintype.card_fin G
    balancedBipartiteFin_expander hconn lam hlam_top hlam_log
  exact ⟨hconn, hexp, hnotHam, hlam_top, hlam_log, p, by simpa [V] using hp, htend⟩

end SprinklingBoosters

end Papers.arxiv_2605_29553
