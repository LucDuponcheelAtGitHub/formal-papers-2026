module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_17602.GloveOptimal

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concluding Conjectures and Extremal Bounds for `d`-Regular Graphs

This module formalizes the concluding conjectures on the exact glove numbers of `K_{n,n}` and
`K_n` (together with the `n = 2` exception for `K_{n,n}` and small-`n` values for `K_n`) and the
asymptotic extremal parameter `Mgl(d)` for `d`-regular graphs (`1/2 ≤ Mgl(d) ≤ 1 - 1/(d + 2)`,
`Mgl(1) = 1/2`, and `1/2 ≤ Mgl(3) ≤ 4/5`) from Byrne, Sherwood, and Wilmarth (*Clean handshake
sequences*, `arXiv:2610.17602v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».BalancedBipartiteGloveConjecture`,
  `Papers.«arxiv-2610.17602».CompleteGraphGloveConjecture`: concluding conjectures on `gl(K_{n,n})`
  and `gl(K_n)`, accompanied by `not_forall_gloveNumber_completeBipartite_eq` (`gl(K_{2,2}) = 2`)
  and `gloveNumber_completeGraph_eq_sub_one_of_le_three`.
- `Papers.«arxiv-2610.17602».mglNat`, `Papers.«arxiv-2610.17602».mgl`: extremal glove number
  `Mgl(d, n)` and asymptotic density `Mgl(d) = limsup_{n → ∞} Mgl(d, n) / n` of `d`-regular graphs.
- `Papers.«arxiv-2610.17602».half_le_mgl`, `Papers.«arxiv-2610.17602».mgl_le_one`,
  `Papers.«arxiv-2610.17602».mgl_one`, `Papers.«arxiv-2610.17602».mgl_le_one_sub_inv`,
  `Papers.«arxiv-2610.17602».mgl_three_bounds`: lower and upper bounds on `Mgl(d)`, exact value
  `Mgl(1) = 1/2`, general upper bound `Mgl(d) ≤ 1 - 1 / (d + 2)`, and `1/2 ≤ Mgl(3) ≤ 4/5`.

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, Section 1.2 lines 257, 264 and Section 4 lines 536–566):
  `BalancedBipartiteGloveConjecture`, `CompleteGraphGloveConjecture`, `mglNat`, `mgl`,
  `half_le_mgl`, `mgl_le_one`, `mgl_one`, `moc_mul_le_of_isRegularOfDegree`,
  `mgl_le_one_sub_inv`, `mgl_three_bounds`.

## Formalization notes

- None in this module (`Mgl(d) ≥ 1/2` requires `d ≥ 1`, since `0`-regular graphs are edgeless and
  have `Mgl(0) = 0`).
-/

public section

namespace Papers.arxiv_2610_17602

open SimpleGraph Filter

/-! ### Concluding conjectures and small complete-graph cases -/

section Conjectures

/-- Conjecture that for all sufficiently large `n`, `gl(K_{n,n}) = ⌊3n / 2⌋`. -/
def BalancedBipartiteGloveConjecture : Prop :=
  ∀ᶠ n in atTop, gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) = 3 * n / 2

theorem balancedBipartiteGloveConjecture_def :
    BalancedBipartiteGloveConjecture =
      (∀ᶠ n in atTop, gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) = 3 * n / 2) := by rfl

@[simp] theorem balancedBipartiteGloveConjecture_iff :
    BalancedBipartiteGloveConjecture ↔
      ∀ᶠ n in atTop, gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) = 3 * n / 2 := by rfl

/-- Witness that `gl(K_{n,n}) = ⌊3n / 2⌋` does not hold for all `n` (`gl(K_{2,2}) = 2 ≠ 3`). -/
theorem not_forall_gloveNumber_completeBipartite_eq :
    ¬ ∀ n : ℕ, gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) = 3 * n / 2 := by
  intro h
  have h2 := h 2
  rw [gloveNumber_completeBipartite_two_two] at h2
  omega

/-- Conjecture that for every positive integer `n`, `gl(K_n) = n - 1`. -/
def CompleteGraphGloveConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → gloveNumber (completeGraph (Fin n)) = n - 1

theorem completeGraphGloveConjecture_def :
    CompleteGraphGloveConjecture =
      (∀ n : ℕ, 1 ≤ n → gloveNumber (completeGraph (Fin n)) = n - 1) := by rfl

@[simp] theorem completeGraphGloveConjecture_iff :
    CompleteGraphGloveConjecture ↔
      ∀ n : ℕ, 1 ≤ n → gloveNumber (completeGraph (Fin n)) = n - 1 := by rfl

/-- `gl(K_2) = 1`. -/
theorem gloveNumber_completeGraph_two : gloveNumber (completeGraph (Fin 2)) = 1 := by
  classical
  let s : List (Handshake (Fin 2) (Fin 1)) := [ .single 0 (.pos 0) 1 ]
  have hc : IsClean s := by
    simp [s, isClean_def]
  have hs : IsHandshakeSeq (completeGraph (Fin 2)) s := by
    refine ⟨?_, ?_⟩
    · have hset : (completeGraph (Fin 2)).edgeSet = {s(0, 1)} := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        fin_cases u <;> fin_cases v <;> simp [Sym2.eq_swap]
      rw [hset, Set.ncard_singleton]
      rfl
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      fin_cases u <;> fin_cases v
      · exact (he rfl).elim
      · exact ⟨.single 0 (.pos 0) 1, List.mem_cons_self, rfl⟩
      · exact ⟨.single 0 (.pos 0) 1, List.mem_cons_self, Sym2.eq_swap⟩
      · exact (he rfl).elim
  have hle : gloveNumber (completeGraph (Fin 2)) ≤ 1 :=
    (gloveNumber_le_cost hs hc).trans (cost_le_fintype_card.trans_eq (Fintype.card_fin 1))
  have hiso : ∀ v : Fin 2, ¬ (completeGraph (Fin 2)).IsIsolated v := by
    intro v
    rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hge : 1 ≤ gloveNumber (completeGraph (Fin 2)) := by
    simpa using ceil_half_card_le_gloveNumber hiso
  omega

/-- `gl(K_3) = 2`. -/
theorem gloveNumber_completeGraph_three : gloveNumber (completeGraph (Fin 3)) = 2 := by
  classical
  let s : List (Handshake (Fin 3) (Fin 2)) :=
    [ .double 0 (.pos 0) (.pos 1) (by decide) 1,
      .single 2 (.neg 0) 0,
      .single 2 (.neg 1) 1 ]
  have hc : IsClean s := by
    simp only [s, isClean_def, isCleanFrom_cons, isCleanFrom_nil,
      stepIsClean_double, stepIsClean_single, and_true]
    refine ⟨⟨Set.empty_subset _, Set.empty_subset _⟩, ?_, ?_⟩
    · constructor
      · rw [← GloveSide.flip_pos (0 : Fin 2), stepContam_double_mid_left]
        simp
      · rw [GloveSide.flip_neg, stepContam_double_left]
        simp
    · constructor
      · rw [stepContam_single_other (hca := by decide) (hcaf := by decide),
          ← GloveSide.flip_pos (1 : Fin 2), stepContam_double_mid_right]
        simp
      · rw [GloveSide.flip_neg,
          stepContam_single_other (hca := by decide) (hcaf := by decide),
          stepContam_double_right]
        simp
  have hnodup : (s.map Handshake.edge).Nodup := by decide
  have hset : (s.map Handshake.edge).toFinset =
      (completeGraph (Fin 3)).edgeSet.toFinite.toFinset := by
    ext e
    simp only [List.mem_toFinset, Set.Finite.mem_toFinset]
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide
  have hs : IsHandshakeSeq (completeGraph (Fin 3)) s := by
    refine ⟨?_, fun e he ↦ ?_⟩
    · rw [← List.length_map Handshake.edge, ← List.toFinset_card_of_nodup hnodup, hset,
        ← Set.ncard_eq_toFinset_card]
    · have hm : e ∈ (s.map Handshake.edge).toFinset := by
        rw [hset]
        exact (Set.Finite.mem_toFinset _).mpr he
      exact List.mem_map.mp (List.mem_toFinset.mp hm)
  have hle : gloveNumber (completeGraph (Fin 3)) ≤ 2 :=
    (gloveNumber_le_cost hs hc).trans (cost_le_fintype_card.trans_eq (Fintype.card_fin 2))
  have hiso : ∀ v : Fin 3, ¬ (completeGraph (Fin 3)).IsIsolated v := by
    intro v
    rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hge : 2 ≤ gloveNumber (completeGraph (Fin 3)) := by
    simpa using ceil_half_card_le_gloveNumber hiso
  omega

/-- Unconditional verification of `gl(K_n) = n - 1` for `1 ≤ n ≤ 3`. -/
theorem gloveNumber_completeGraph_eq_sub_one_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    gloveNumber (completeGraph (Fin n)) = n - 1 := by
  interval_cases n
  · exact gloveNumber_completeGraph_one
  · exact gloveNumber_completeGraph_two
  · exact gloveNumber_completeGraph_three

end Conjectures

/-! ### Extremal glove numbers `Mgl(d, n)` and `Mgl(d)` of `d`-regular graphs -/

section RegularGraphs

/-- Extremal glove number `Mgl(d, n)` over all `d`-regular simple graphs on `n` vertices (taking
value `0` when no `d`-regular graph on `n` vertices exists). -/
noncomputable def mglNat (d n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
    G.IsRegularOfDegree d ∧ gloveNumber G = k}

theorem mglNat_def (d n : ℕ) :
    mglNat d n =
      sSup {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree d ∧ gloveNumber G = k} := by
  rfl

theorem bddAbove_mglNatSet (d n : ℕ) :
    BddAbove {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
      G.IsRegularOfDegree d ∧ gloveNumber G = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨G, _, _, rfl⟩
  calc gloveNumber G ≤ moc G := gloveNumber_le_moc G
    _ ≤ Nat.card (Fin n) := moc_le_card G
    _ = n := by simp

theorem mglNat_le_self (d n : ℕ) : mglNat d n ≤ n := by
  rw [mglNat_def]
  by_cases hne :
      {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree d ∧ gloveNumber G = k}.Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨G, _, _, rfl⟩
    calc gloveNumber G ≤ moc G := gloveNumber_le_moc G
      _ ≤ Nat.card (Fin n) := moc_le_card G
      _ = n := by simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem mglNat_eq_zero_of_not_exists {d n : ℕ}
    (h : ¬ ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite), G.IsRegularOfDegree d) :
    mglNat d n = 0 := by
  rw [mglNat_def]
  have hemp :
      {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree d ∧ gloveNumber G = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨G, inst, hreg, _⟩
    exact h ⟨G, inst, hreg⟩
  rw [hemp]
  simp

theorem not_exists_isRegularOfDegree_of_le {d n : ℕ} (hn : 1 ≤ n) (hd : n ≤ d) :
    ¬ ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite), G.IsRegularOfDegree d := by
  classical
  rintro ⟨G, inst, hreg⟩
  let v₀ : Fin n := ⟨0, by omega⟩
  have hlt : @SimpleGraph.degree _ G v₀ (inst v₀) < Fintype.card (Fin n) := by
    convert G.degree_lt_card_verts v₀
  have heq : @SimpleGraph.degree _ G v₀ (inst v₀) = d := hreg v₀
  simp only [Fintype.card_fin] at hlt
  omega

theorem gloveNumber_le_mglNat {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    gloveNumber G ≤ mglNat d (Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [G'] }
  have hreg' : G'.IsRegularOfDegree d := by
    intro i
    have hdeg : G'.degree i = G.degree (e.symm i) := by
      rw [← G'.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
      exact Fintype.card_congr (iso.symm.mapNeighborSet i)
    rw [hdeg, hreg (e.symm i)]
  rw [Iso.gloveNumber_eq iso, mglNat_def]
  exact le_csSup (bddAbove_mglNatSet d (Fintype.card V)) ⟨G', inferInstance, hreg', rfl⟩

theorem exists_isRegularOfDegree_gloveNumber_eq_mglNat {d n : ℕ}
    (hne : ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite), G.IsRegularOfDegree d) :
    ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
      G.IsRegularOfDegree d ∧ gloveNumber G = mglNat d n := by
  obtain ⟨G₀, inst₀, hreg₀⟩ := hne
  have hset :
      {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree d ∧ gloveNumber G = k}.Nonempty :=
    ⟨gloveNumber G₀, G₀, inst₀, hreg₀, rfl⟩
  rw [mglNat_def]
  exact Nat.sSup_mem hset (bddAbove_mglNatSet d n)

/-- Asymptotic extremal glove density `Mgl(d) = limsup_{n → ∞} Mgl(d, n) / n` of `d`-regular
graphs. -/
noncomputable def mgl (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (mglNat d n : ℝ) / (n : ℝ)) atTop

theorem mgl_def (d : ℕ) :
    mgl d = Filter.limsup (fun n : ℕ ↦ (mglNat d n : ℝ) / (n : ℝ)) atTop := by rfl

theorem mglNat_div_nonneg (d n : ℕ) : 0 ≤ (mglNat d n : ℝ) / (n : ℝ) := by
  positivity

theorem mglNat_div_le_one (d n : ℕ) : (mglNat d n : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : (mglNat d n : ℝ) ≤ (n : ℝ) := by exact_mod_cast mglNat_le_self d n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_one hn_pos).mpr hle

theorem isBoundedUnder_mglRatio (d : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (mglNat d n : ℝ) / (n : ℝ)) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (mglNat_div_le_one d))⟩

theorem isCoboundedUnder_mglRatio (d : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (mglNat d n : ℝ) / (n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le atTop (mglNat_div_nonneg d)

theorem mgl_nonneg (d : ℕ) : 0 ≤ mgl d := by
  rw [mgl_def]
  exact Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall (mglNat_div_nonneg d)))
    (isBoundedUnder_mglRatio d)

/-- Upper bound `Mgl(d) ≤ 1` for every `d ∈ ℕ`. -/
theorem mgl_le_one (d : ℕ) : mgl d ≤ 1 := by
  rw [mgl_def]
  exact Filter.limsup_le_of_le (isCoboundedUnder_mglRatio d)
    (Filter.Eventually.of_forall (mglNat_div_le_one d))

@[simp] theorem mgl_zero : mgl 0 = 0 := by
  have h0 : ∀ n : ℕ, mglNat 0 n = 0 := by
    intro n
    refine le_antisymm ?_ (Nat.zero_le _)
    rw [mglNat_def]
    by_cases hne :
        {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
          G.IsRegularOfDegree 0 ∧ gloveNumber G = k}.Nonempty
    · refine csSup_le hne ?_
      rintro k ⟨G, _, hreg, rfl⟩
      have hbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have hdeg : G.degree u = 0 := hreg u
        have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
        have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
        exact absurd hdeg (ne_of_gt hpos)
      rw [hbot, gloveNumber_bot]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hle : mgl 0 ≤ 0 := by
    rw [mgl_def]
    refine Filter.limsup_le_of_le (isCoboundedUnder_mglRatio 0) (Filter.Eventually.of_forall ?_)
    intro n
    simp [h0 n]
  exact le_antisymm hle (mgl_nonneg 0)

/-- Model `d`-regular graph `m K_{d+1}` on `Fin m × Fin (d + 1)` consisting of `m` disjoint cliques
of size `d + 1`. -/
private def disjointCliques (m s : ℕ) : SimpleGraph (Fin m × Fin s) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

private instance instDecidableRelDisjointCliques (m s : ℕ) :
    DecidableRel (disjointCliques m s).Adj :=
  fun p q ↦ by dsimp [disjointCliques]; infer_instance

private lemma disjointCliques_isRegularOfDegree (m d : ℕ) :
    (disjointCliques m (d + 1)).IsRegularOfDegree d := by
  rintro ⟨i, j⟩
  have hset : (disjointCliques m (d + 1)).neighborFinset (i, j) =
      ({i} : Finset (Fin m)) ×ˢ (Finset.univ.erase j) := by
    ext ⟨i', j'⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_product, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_univ, and_true, disjointCliques]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  rw [SimpleGraph.degree, hset, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  omega

/-- Every multiple `m * (d + 1)` admits a `d`-regular graph on `Fin (m * (d + 1))`. -/
theorem exists_isRegularOfDegree_mul (m d : ℕ) :
    ∃ (G : SimpleGraph (Fin (m * (d + 1)))) (_ : G.LocallyFinite), G.IsRegularOfDegree d := by
  classical
  let e : Fin m × Fin (d + 1) ≃ Fin (m * (d + 1)) :=
    Fintype.equivOfCardEq (by simp)
  let G : SimpleGraph (Fin (m * (d + 1))) := (disjointCliques m (d + 1)).comap e.symm
  let iso : disjointCliques m (d + 1) ≃g G :=
    { toEquiv := e
      map_rel_iff' := by intro u v; simp [G] }
  refine ⟨G, inferInstance, fun k ↦ ?_⟩
  rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    Nat.card_congr (iso.symm.mapNeighborSet k), Nat.card_eq_fintype_card,
    (disjointCliques m (d + 1)).card_neighborSet_eq_degree]
  exact disjointCliques_isRegularOfDegree m d (e.symm k)

/-- For every `d ≥ 1`, `1 / 2 ≤ Mgl(d)`. -/
theorem half_le_mgl {d : ℕ} (hd : 1 ≤ d) : (1 : ℝ) / 2 ≤ mgl d := by
  classical
  rw [mgl_def]
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_mglRatio d)
  rw [Filter.frequently_atTop]
  intro N
  let m := N + 1
  refine ⟨m * (d + 1), show N ≤ (N + 1) * (d + 1) by nlinarith, ?_⟩
  let H := disjointCliques m (d + 1)
  have hiso : ∀ v : Fin m × Fin (d + 1), ¬ H.IsIsolated v := by
    rintro ⟨i, j⟩
    rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
    by_cases hj : j.1 = 0
    · refine ⟨(i, ⟨1, by omega⟩), rfl, ?_⟩
      intro heq
      have hval : j.1 = 1 := congrArg Fin.val heq
      omega
    · refine ⟨(i, ⟨0, by omega⟩), rfl, ?_⟩
      intro heq
      have hval : j.1 = 0 := congrArg Fin.val heq
      omega
  have hcard : Fintype.card (Fin m × Fin (d + 1)) = m * (d + 1) := by simp
  have hgl_ge : (m * (d + 1) + 1) / 2 ≤ gloveNumber H := by
    have h := ceil_half_card_le_gloveNumber hiso
    simpa [Nat.card_eq_fintype_card, hcard] using h
  have hmgl_ge : (m * (d + 1) + 1) / 2 ≤ mglNat d (m * (d + 1)) := by
    have hle := gloveNumber_le_mglNat (disjointCliques_isRegularOfDegree m d)
    rw [hcard] at hle
    exact hgl_ge.trans hle
  have h2mul : m * (d + 1) ≤ 2 * mglNat d (m * (d + 1)) := by omega
  have h2real : ((m * (d + 1) : ℕ) : ℝ) ≤ 2 * (mglNat d (m * (d + 1)) : ℝ) := by
    exact_mod_cast h2mul
  have hpos : (0 : ℝ) < ((m * (d + 1) : ℕ) : ℝ) := by
    have : 0 < m * (d + 1) := by positivity
    exact_mod_cast this
  rw [le_div_iff₀ hpos]
  linarith

/-- Every `1`-regular graph on `Fin n` is a perfect matching, hence admits a balanced
cross-matching bipartition and satisfies `gl(G) = n / 2`, giving `Mgl(1) = 1 / 2`. -/
theorem mgl_one : mgl 1 = (1 : ℝ) / 2 := by
  classical
  refine le_antisymm ?_ (half_le_mgl (le_refl 1))
  have hmgl_le : ∀ n : ℕ, 2 * mglNat 1 n ≤ n := by
    intro n
    rw [mglNat_def]
    by_cases hne :
        {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
          G.IsRegularOfDegree 1 ∧ gloveNumber G = k}.Nonempty
    · have hsup : sSup {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
          G.IsRegularOfDegree 1 ∧ gloveNumber G = k} ≤ n / 2 := by
        refine csSup_le hne ?_
        rintro k ⟨G, _, hreg, rfl⟩
        have hex_uniq : ∀ v : Fin n, ∃! w : Fin n, G.Adj v w := by
          intro v
          have hcard : (G.neighborFinset v).card = 1 := hreg v
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
          refine ⟨w, (G.mem_neighborFinset v w).mp (hw ▸ Finset.mem_singleton_self w), ?_⟩
          intro w' hw'
          have hmem : w' ∈ G.neighborFinset v := (G.mem_neighborFinset v w').mpr hw'
          exact Finset.mem_singleton.mp (hw ▸ hmem)
        let mate : Fin n → Fin n := fun v ↦ (hex_uniq v).choose
        have hmate_adj : ∀ v : Fin n, G.Adj v (mate v) := fun v ↦ (hex_uniq v).choose_spec.1
        have hmate_inv : ∀ v : Fin n, mate (mate v) = v := fun v ↦
          ((hex_uniq (mate v)).choose_spec.2 v (hmate_adj v).symm).symm
        let X : Set (Fin n) := {v : Fin n | v < mate v}
        let Y : Set (Fin n) := {v : Fin n | mate v < v}
        have hdisj : Disjoint X Y :=
          Set.disjoint_left.mpr fun v (hvX : v < mate v) (hvY : mate v < v) ↦ lt_asymm hvX hvY
        have huniv : X ∪ Y = Set.univ := by
          ext v
          simp only [Set.mem_union, Set.mem_univ, iff_true, X, Y, Set.mem_ofPred_eq]
          exact lt_or_gt_of_ne (hmate_adj v).ne
        have himg : mate '' X = Y := by
          ext w
          simp only [Set.mem_image, X, Y, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨v, hv, rfl⟩
            simpa [hmate_inv v] using hv
          · intro hw
            exact ⟨mate w, by simpa [hmate_inv w] using hw, hmate_inv w⟩
        have hinj : Function.Injective mate :=
          Function.LeftInverse.injective hmate_inv
        have hXY_card : X.ncard = Y.ncard := by
          rw [← himg, Set.ncard_image_of_injective X hinj]
        have hcross : IsCrossMatching G X Y := by
          rw [isCrossMatching_iff]
          exact ⟨fun x _ y₁ _ y₂ _ h1 h2 ↦
              ((hex_uniq x).choose_spec.2 y₁ h1).trans ((hex_uniq x).choose_spec.2 y₂ h2).symm,
            fun y _ x₁ _ x₂ _ h1 h2 ↦
              ((hex_uniq y).choose_spec.2 x₁ h1.symm).trans
                ((hex_uniq y).choose_spec.2 x₂ h2.symm).symm⟩
        have hbipart : HasBalancedMatchingBipartition G :=
          hasBalancedMatchingBipartition_iff.mpr ⟨X, Y, hdisj, huniv, hXY_card, hcross⟩
        simpa using hbipart.gloveNumber_le_half
      omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  rw [mgl_def]
  refine Filter.limsup_le_of_le (isCoboundedUnder_mglRatio 1) (Filter.Eventually.of_forall ?_)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h2real : 2 * (mglNat 1 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmgl_le n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hn_pos]
    linarith

/-- Deterministic two-clique cover bound for `d`-regular graphs: for any `d`-regular graph `G` on
`n` vertices, `(d + 2) * moc(G) ≤ (d + 1) * n + (d + 1)`. -/
theorem moc_mul_le_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (d + 2) * moc G ≤ (d + 1) * Fintype.card V + (d + 1) := by
  classical
  let n := Fintype.card V
  let k := n / (d + 2)
  have hk_le : k ≤ (Set.univ : Set V).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    exact Nat.div_le_self n (d + 2)
  obtain ⟨U, _, hUcard⟩ := Set.exists_subset_card_eq hk_le
  let Next : Set V := {v ∈ Uᶜ | ∃ u ∈ U, G.Adj u v}
  have hcov : IsTwoCliqueCover G (U ∪ Next) Uᶜ := by
    rw [isTwoCliqueCover_iff]
    intro u v huv
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · exact Or.inl ⟨Or.inl hu, Or.inl hv⟩
      · exact Or.inl ⟨Or.inl hu, Or.inr ⟨hv, u, hu, huv⟩⟩
    · by_cases hv : v ∈ U
      · exact Or.inl ⟨Or.inr ⟨hu, v, hv, huv.symm⟩, Or.inl hv⟩
      · exact Or.inr ⟨hu, hv⟩
  let Uf : Finset V := (Set.toFinite U).toFinset
  have hUf_card : Uf.card = k := by
    rw [← Set.ncard_eq_toFinset_card U (Set.toFinite U), hUcard]
  have hNext_sub : Next ⊆ ⋃ u ∈ Uf, G.neighborSet u := by
    rintro v ⟨_, u, huU, huv⟩
    exact Set.mem_iUnion₂.mpr ⟨u, (Set.Finite.mem_toFinset _).mpr huU, huv⟩
  have hdeg_ncard : ∀ u : V, (G.neighborSet u).ncard = d := by
    intro u
    rw [← G.coe_neighborFinset u, Set.ncard_coe_finset]
    exact hreg u
  have hiUnion_le : (⋃ u ∈ Uf, G.neighborSet u).ncard ≤ d * Uf.card := by
    induction Uf using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.card_insert_of_notMem has, Nat.mul_succ, Nat.add_comm]
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      calc (G.neighborSet a ∪ ⋃ u ∈ s, G.neighborSet u).ncard
          ≤ (G.neighborSet a).ncard + (⋃ u ∈ s, G.neighborSet u).ncard := Set.ncard_union_le _ _
        _ ≤ d + d * s.card := by rw [hdeg_ncard a]; exact Nat.add_le_add_left ih d
  have hNext_card : Next.ncard ≤ d * k := by
    calc Next.ncard ≤ (⋃ u ∈ Uf, G.neighborSet u).ncard :=
          Set.ncard_le_ncard hNext_sub (Set.toFinite _)
      _ ≤ d * Uf.card := hiUnion_le
      _ = d * k := by rw [hUf_card]
  have hUN_card : (U ∪ Next).ncard ≤ (d + 1) * k := by
    have hle := Set.ncard_union_le U Next
    rw [hUcard] at hle
    have : k + d * k = (d + 1) * k := by ring_nf
    omega
  have hUc_card : Uᶜ.ncard = n - k := by
    have hunion : (U ∪ Uᶜ).ncard = U.ncard + Uᶜ.ncard :=
      Set.ncard_union_eq disjoint_compl_right (Set.toFinite U) (Set.toFinite Uᶜ)
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, hUcard] at hunion
    omega
  have hmoc_le : moc G ≤ max ((d + 1) * k) (n - k) := by
    calc moc G ≤ max (U ∪ Next).ncard Uᶜ.ncard := moc_le_of_isTwoCliqueCover G hcov
      _ ≤ max ((d + 1) * k) (n - k) := max_le_max hUN_card (le_of_eq hUc_card)
  have hdiv : (d + 2) * k + n % (d + 2) = n := Nat.div_add_mod n (d + 2)
  have hmod : n % (d + 2) < d + 2 := Nat.mod_lt n (by omega)
  rcases le_max_iff.mp hmoc_le with h1 | h2
  · calc (d + 2) * moc G ≤ (d + 2) * ((d + 1) * k) := Nat.mul_le_mul_left _ h1
      _ = (d + 1) * ((d + 2) * k) := by ring
      _ ≤ (d + 1) * n := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (d + 1) * n + (d + 1) := Nat.le_add_right _ _
  · have hnk : n - k = (d + 1) * k + n % (d + 2) := by
      have : (d + 2) * k = (d + 1) * k + k := by ring
      omega
    calc (d + 2) * moc G ≤ (d + 2) * (n - k) := Nat.mul_le_mul_left _ h2
      _ = (d + 2) * ((d + 1) * k + n % (d + 2)) := by rw [hnk]
      _ = (d + 1) * ((d + 2) * k + n % (d + 2)) + n % (d + 2) := by ring
      _ = (d + 1) * n + n % (d + 2) := by rw [hdiv]
      _ ≤ (d + 1) * n + (d + 1) := by omega

theorem mglNat_mul_le (d n : ℕ) : (d + 2) * mglNat d n ≤ (d + 1) * n + (d + 1) := by
  rw [mglNat_def]
  by_cases hne :
      {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree d ∧ gloveNumber G = k}.Nonempty
  · obtain ⟨G, _, hreg, hgl⟩ := Nat.sSup_mem hne (bddAbove_mglNatSet d n)
    rw [← hgl]
    calc (d + 2) * gloveNumber G ≤ (d + 2) * moc G :=
          Nat.mul_le_mul_left _ (gloveNumber_le_moc G)
      _ ≤ (d + 1) * Fintype.card (Fin n) + (d + 1) := moc_mul_le_of_isRegularOfDegree hreg
      _ = (d + 1) * n + (d + 1) := by simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Upper bound on the asymptotic glove density of `d`-regular graphs:
`Mgl(d) ≤ 1 - 1 / (d + 2)` for every `d ∈ ℕ`. -/
theorem mgl_le_one_sub_inv (d : ℕ) : mgl d ≤ 1 - 1 / ((d : ℝ) + 2) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / ε))
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_left 1 (1 / ε)).trans_lt hN
  have hNε : 1 / ε < (N : ℝ) := (le_max_right 1 (1 / ε)).trans_lt hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hinv_le : 1 / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hNε
    linarith
  rw [mgl_def]
  refine Filter.limsup_le_of_le (isCoboundedUnder_mglRatio d) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := hN_pos.trans_le hn_ge
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hmul : ((d : ℝ) + 2) * (mglNat d n : ℝ) ≤
      ((d : ℝ) + 1) * (n : ℝ) + ((d : ℝ) + 1) := by
    exact_mod_cast mglNat_mul_le d n
  have hdiv1 : (mglNat d n : ℝ) / (n : ℝ) ≤
      ((d : ℝ) + 1) / ((d : ℝ) + 2) + (((d : ℝ) + 1) / ((d : ℝ) + 2)) / (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hprod_pos : (0 : ℝ) < (d : ℝ) + 2 := hd2_pos
    rw [← mul_le_mul_iff_right₀ hprod_pos]
    have hrhs : (((d : ℝ) + 1) / ((d : ℝ) + 2) +
        (((d : ℝ) + 1) / ((d : ℝ) + 2)) / (n : ℝ)) * (n : ℝ) * ((d : ℝ) + 2) =
        ((d : ℝ) + 1) * (n : ℝ) + ((d : ℝ) + 1) := by
      have hd2_ne : ((d : ℝ) + 2) ≠ 0 := ne_of_gt hd2_pos
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hd2_ne, hn_ne]
    linarith
  have hcoeff_le : ((d : ℝ) + 1) / ((d : ℝ) + 2) ≤ 1 := by
    rw [div_le_one hd2_pos]
    linarith
  have hcoeff_eq : ((d : ℝ) + 1) / ((d : ℝ) + 2) = 1 - 1 / ((d : ℝ) + 2) := by
    have hd2_ne : ((d : ℝ) + 2) ≠ 0 := ne_of_gt hd2_pos
    field_simp [hd2_ne]
    ring
  have hterm2 : (((d : ℝ) + 1) / ((d : ℝ) + 2)) / (n : ℝ) ≤ 1 / (N : ℝ) := by
    have h1 : (((d : ℝ) + 1) / ((d : ℝ) + 2)) / (n : ℝ) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_right hcoeff_le (le_of_lt hn_pos)
    have h2 : 1 / (n : ℝ) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos hn_ge
    exact h1.trans h2
  linarith

/-- Proved lower and upper bounds `1 / 2 ≤ Mgl(3) ≤ 4 / 5` accompanying the open problem of
determining `Mgl(3)`. -/
theorem mgl_three_bounds : (1 : ℝ) / 2 ≤ mgl 3 ∧ mgl 3 ≤ 4 / 5 :=
  ⟨half_le_mgl (by omega), (mgl_le_one_sub_inv 3).trans_eq (by norm_num)⟩

end RegularGraphs

end Papers.arxiv_2610_17602
