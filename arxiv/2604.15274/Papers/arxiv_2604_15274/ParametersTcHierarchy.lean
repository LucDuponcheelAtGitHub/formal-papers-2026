module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_15274.ParametersHierarchy

import Mathlib.Tactic.Linarith

/-!
# Transitive-Closure Incomparability for Diversity and Clique-Width (`arXiv:2604.15274`)

This module formalizes Propositions 10 (`\label{prop:nd-cw-tc-not-upper-bound}`,
`paper.tex:630–650`) and 12 (`\label{prop:ndu-cwu-tc-incomparable}`, `paper.tex:668–685`) of
*"The Parameterized Complexity of Coloring Mixed Graphs"* (`arXiv:2604.15274`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2604_15274

open Function PaperLib PaperLib.Digraph

/-! ### 5. Proposition 10 (`prop:nd-cw-tc-not-upper-bound`, `paper.tex:630–650`) -/

/-- Snake index of `(r, c) : Fin n × Fin n` along a Hamiltonian path of `gridGraph n`. -/
private def snakeIdx {n : ℕ} (p : Fin n × Fin n) : ℕ :=
  p.1.1 * n + if p.1.1 % 2 = 0 then p.2.1 else n - 1 - p.2.1

private theorem snakeIdx_lt {n : ℕ} (p : Fin n × Fin n) : snakeIdx p < n * n := by
  unfold snakeIdx
  have hr := p.1.2; have hc := p.2.2
  have hcol : (if p.1.1 % 2 = 0 then p.2.1 else n - 1 - p.2.1) < n := by
    split_ifs <;> omega
  nlinarith

private theorem snakeIdx_injective {n : ℕ} : Injective (snakeIdx (n := n)) := by
  intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  have hr₁ := r₁.2; have hr₂ := r₂.2; have hc₁ := c₁.2; have hc₂ := c₂.2
  set k₁ := if r₁.1 % 2 = 0 then c₁.1 else n - 1 - c₁.1
  set k₂ := if r₂.1 % 2 = 0 then c₂.1 else n - 1 - c₂.1
  have h' : r₁.1 * n + k₁ = r₂.1 * n + k₂ := h
  have hk₁ : k₁ < n := by dsimp only [k₁]; split_ifs <;> omega
  have hk₂ : k₂ < n := by dsimp only [k₂]; split_ifs <;> omega
  have hr_eq : r₁.1 = r₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁.1 + 1) * n ≤ r₂.1 * n := Nat.mul_le_mul_right n (by omega)
      nlinarith
    · have : (r₂.1 + 1) * n ≤ r₁.1 * n := Nat.mul_le_mul_right n (by omega)
      nlinarith
  have hr : r₁ = r₂ := Fin.ext hr_eq
  subst hr
  have hk_eq : k₁ = k₂ := by omega
  dsimp only [k₁, k₂] at hk_eq
  by_cases hm : r₁.1 % 2 = 0
  · simp only [hm, ↓reduceIte] at hk_eq
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  · simp only [hm, ↓reduceIte] at hk_eq
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

private theorem snake_step_adj {n : ℕ} (u v : Fin n × Fin n)
    (hstep : snakeIdx u + 1 = snakeIdx v) : (gridGraph n).Adj u v := by
  rcases u with ⟨r₁, c₁⟩; rcases v with ⟨r₂, c₂⟩
  have hr₁ := r₁.2; have hr₂ := r₂.2; have hc₁ := c₁.2; have hc₂ := c₂.2
  unfold snakeIdx at hstep; dsimp only at hstep
  set k₁ := if r₁.1 % 2 = 0 then c₁.1 else n - 1 - c₁.1
  set k₂ := if r₂.1 % 2 = 0 then c₂.1 else n - 1 - c₂.1
  have hk₁ : k₁ < n := by dsimp only [k₁]; split_ifs <;> omega
  have hk₂ : k₂ < n := by dsimp only [k₂]; split_ifs <;> omega
  by_cases hrow : r₁ = r₂
  · subst hrow
    left; refine ⟨rfl, ?_⟩
    have hk_step : k₁ + 1 = k₂ := by omega
    dsimp only [k₁, k₂] at hk_step
    dsimp only
    by_cases hm : r₁.1 % 2 = 0
    · simp only [hm, ↓reduceIte] at hk_step; omega
    · simp only [hm, ↓reduceIte] at hk_step; omega
  · have hne : r₁.1 ≠ r₂.1 := fun h ↦ hrow (Fin.ext h)
    have hrow_lt : r₁.1 + 1 = r₂.1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_contra hne2
        have : (r₁.1 + 2) * n ≤ r₂.1 * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
      · have : (r₂.1 + 1) * n ≤ r₁.1 * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
    have hk1_end : k₁ = n - 1 := by
      have : r₂.1 * n = r₁.1 * n + n := by rw [← hrow_lt, Nat.add_mul, Nat.one_mul]
      omega
    have hk2_zero : k₂ = 0 := by
      have : r₂.1 * n = r₁.1 * n + n := by rw [← hrow_lt, Nat.add_mul, Nat.one_mul]
      omega
    have hcol : c₁ = c₂ := by
      ext
      dsimp only [k₁] at hk1_end; dsimp only [k₂] at hk2_zero
      by_cases hp : r₁.1 % 2 = 0
      · have hp2 : ¬ r₂.1 % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at hk1_end
        simp only [hp2, ↓reduceIte] at hk2_zero
        omega
      · have hp2 : r₂.1 % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at hk1_end
        simp only [hp2, ↓reduceIte] at hk2_zero
        omega
    exact Or.inr ⟨hcol, Or.inl hrow_lt⟩

/-- Partial orientation of `gridGraph n` orienting the snake Hamiltonian path as arcs
(`paper.tex:635`). -/
def snakeGridMixedGraph (n : ℕ) : MixedGraph (Fin n × Fin n) where
  edgeGraph := SimpleGraph.fromRel fun u v ↦
    (gridGraph n).Adj u v ∧ snakeIdx u + 1 ≠ snakeIdx v ∧ snakeIdx v + 1 ≠ snakeIdx u
  arcGraph := { Adj := fun u v ↦ snakeIdx u + 1 = snakeIdx v }
  arc_loopless := isLoopless_iff.mpr fun _ h ↦ by omega
  disjoint_edge_arc {u v} he ha := by
    obtain ⟨_, ⟨_, h1, _⟩ | ⟨_, _, h2⟩⟩ := (SimpleGraph.fromRel_adj _ u v).mp he
    · exact h1 ha
    · exact h2 ha

theorem isAcyclic_snakeGridMixedGraph (n : ℕ) : (snakeGridMixedGraph n).IsAcyclic := by
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {u v : Fin n × Fin n},
      Relation.TransGen (snakeGridMixedGraph n).Arc u v → snakeIdx u < snakeIdx v := by
    intro u v h; induction h with
    | single hab => change _ + 1 = _ at hab; omega
    | tail _ hbc ih => change _ + 1 = _ at hbc; omega
  exact fun u hu ↦ Nat.lt_irrefl _ (hlt hu)

theorem underlyingGraph_snakeGridMixedGraph (n : ℕ) :
    (snakeGridMixedGraph n).underlyingGraph = gridGraph n := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj]
  constructor
  · rintro (he | ha | har)
    · obtain ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩⟩ := (SimpleGraph.fromRel_adj _ u v).mp he
      · exact h
      · exact (gridGraph n).adj_symm h
    · exact snake_step_adj u v ha
    · exact (gridGraph n).adj_symm (snake_step_adj v u har)
  · intro hg
    by_cases h1 : snakeIdx u + 1 = snakeIdx v
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : snakeIdx v + 1 = snakeIdx u
      · exact Or.inr (Or.inr h2)
      · left; exact (SimpleGraph.fromRel_adj _ u v).mpr ⟨hg.ne, Or.inl ⟨hg, h1, h2⟩⟩

theorem isAcyclicTournament_tc_snakeGridMixedGraph (n : ℕ) :
    IsAcyclicTournament (snakeGridMixedGraph n).transitiveClosure := by
  have hAcyc := isAcyclic_snakeGridMixedGraph n
  have hreach : ∀ (d : ℕ) (u v : Fin n × Fin n),
      snakeIdx u + (d + 1) = snakeIdx v →
        Relation.TransGen (snakeGridMixedGraph n).Arc u v := by
    intro d
    induction d with
    | zero => intro u v huv; exact .single (by change _ + 1 = _; omega)
    | succ d ih =>
      intro u v huv
      -- Since `snakeIdx` is a bijection `Fin n × Fin n ≃ Fin (n * n)`, there exists `w` with
      -- `snakeIdx w = snakeIdx u + 1`:
      have hsurj : Surjective (fun p : Fin n × Fin n ↦ (⟨snakeIdx p,
        snakeIdx_lt p⟩ : Fin (n * n))) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b h ↦ snakeIdx_injective (congrArg Fin.val h), by simp⟩ |>.2
      obtain ⟨w, hw⟩ := hsurj ⟨snakeIdx u + 1, by have := snakeIdx_lt v; omega⟩
      have hw_val : snakeIdx w = snakeIdx u + 1 := congrArg Fin.val hw
      exact Relation.TransGen.head hw_val.symm (ih w v (by omega))
  refine ⟨hAcyc.transitiveClosure, fun u v ⟨he, h1, h2⟩ ↦ ?_, fun u v hne ↦ ?_⟩
  · have hne_idx : snakeIdx u ≠ snakeIdx v := fun h ↦ he.ne (snakeIdx_injective h)
    rcases lt_or_gt_of_ne hne_idx with hlt | hgt
    · exact h1 (hreach (snakeIdx v - snakeIdx u - 1) u v (by omega))
    · exact h2 (hreach (snakeIdx u - snakeIdx v - 1) v u (by omega))
  · have hne_idx : snakeIdx u ≠ snakeIdx v := fun h ↦ hne (snakeIdx_injective h)
    rcases lt_or_gt_of_ne hne_idx with hlt | hgt
    · exact Or.inl ⟨hne, hreach (snakeIdx v - snakeIdx u - 1) u v (by omega)⟩
    · exact Or.inr ⟨hne.symm, hreach (snakeIdx u - snakeIdx v - 1) v u (by omega)⟩

/-- Tripartite graph `G'_ℓ` from `paper.tex:644–649` separating `nd`/`mnd` from `nd⁺`/`mnd⁺`. -/
def tripartiteNdGraph (ℓ : ℕ) : MixedGraph (Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ ⊕ Fin 3) where
  edgeGraph := SimpleGraph.fromRel fun a b ↦
    (∃ i : Fin ℓ, a = .inr (.inr (.inr 0)) ∧ b = .inl i) ∨
    (∃ i : Fin ℓ, a = .inr (.inr (.inr 1)) ∧ b = .inr (.inl i)) ∨
    (∃ i : Fin ℓ, a = .inr (.inr (.inr 2)) ∧ b = .inr (.inr (.inl i)))
  arcGraph :=
    { Adj := fun a b ↦
        (∃ i j : Fin ℓ, a = .inl i ∧ b = .inr (.inl j)) ∨
        (∃ i j : Fin ℓ, a = .inr (.inl i) ∧ b = .inr (.inr (.inl j))) ∨
        (∃ i : Fin ℓ, a = .inl i ∧ b = .inr (.inr (.inl i))) }
  arc_loopless := isLoopless_iff.mpr fun a h ↦ by
    rcases h with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> (rw [h1] at h2; cases h2)
  disjoint_edge_arc {u v} he ha := by
    obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ u v).mp he
    · rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        rcases ha with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> cases h1
    · rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        rcases ha with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> cases h2

theorem tripartiteNdGraph_edge (ℓ : ℕ) (a b : Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ ⊕ Fin 3) :
    (tripartiteNdGraph ℓ).Edge a b ↔
      (∃ i : Fin ℓ, (a = .inr (.inr (.inr 0)) ∧ b = .inl i) ∨
        (b = .inr (.inr (.inr 0)) ∧ a = .inl i)) ∨
      (∃ i : Fin ℓ, (a = .inr (.inr (.inr 1)) ∧ b = .inr (.inl i)) ∨
        (b = .inr (.inr (.inr 1)) ∧ a = .inr (.inl i))) ∨
      (∃ i : Fin ℓ, (a = .inr (.inr (.inr 2)) ∧ b = .inr (.inr (.inl i))) ∨
        (b = .inr (.inr (.inr 2)) ∧ a = .inr (.inr (.inl i)))) := by
  change (SimpleGraph.fromRel _).Adj a b ↔ _
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) |
        (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)⟩
    · exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
  · rintro (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨by simp, Or.inl (Or.inl ⟨i, rfl, rfl⟩)⟩
    · exact ⟨by simp, Or.inr (Or.inl ⟨i, rfl, rfl⟩)⟩
    · exact ⟨by simp, Or.inl (Or.inr (Or.inl ⟨i, rfl, rfl⟩))⟩
    · exact ⟨by simp, Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))⟩
    · exact ⟨by simp, Or.inl (Or.inr (Or.inr ⟨i, rfl, rfl⟩))⟩
    · exact ⟨by simp, Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))⟩

theorem isAcyclic_tripartiteNdGraph (ℓ : ℕ) : (tripartiteNdGraph ℓ).IsAcyclic := by
  let rk : Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ ⊕ Fin 3 → ℕ
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => 2
    | .inr (.inr (.inr _)) => 3
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {a b}, Relation.TransGen (tripartiteNdGraph ℓ).Arc a b → rk a < rk b := by
    intro a b h; induction h with
    | single hab =>
        rcases hab with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> dsimp [rk] <;> omega
    | tail _ hbc ih =>
        rcases hbc with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
          dsimp [rk] at ih ⊢ <;> omega
  exact fun x hx ↦ Nat.lt_irrefl _ (hlt hx)

/-- **Proposition 10 (`\label{prop:nd-cw-tc-not-upper-bound}`, `paper.tex:630–650`)**: none of
`mnd`, `nd`, `mcw`, `cw` is bounded by its transitive-closure counterpart. -/
theorem prop_nd_cw_tc_not_upper_bound :
    ¬ ParamBounds (tcParam mndParam) mndParam ∧
    ¬ ParamBounds (tcParam ndParam) ndParam ∧
    ¬ ParamBounds (tcParam mcwParam) mcwParam ∧
    ¬ ParamBounds (tcParam cwParam) cwParam := by
  -- Grid family for `cw` and `mcw`:
  have hcw : ¬ ParamBounds (tcParam cwParam) cwParam := by
    refine not_paramBounds_of_family (B := 2) fun ℓ ↦ ?_
    let m := max ℓ 1
    refine ⟨Fin (6 * m) × Fin (6 * m), inferInstance, snakeGridMixedGraph (6 * m),
      isAcyclic_snakeGridMixedGraph (6 * m), ?_, ?_⟩
    · exact (cliqueWidth_le_mixedCliqueWidth _).trans
        (claim_cwm_dir_comp_graph (isAcyclicTournament_tc_snakeGridMixedGraph (6 * m)))
    · change ℓ ≤ (snakeGridMixedGraph (6 * m)).underlyingGraph.cliqueWidth
      rw [underlyingGraph_snakeGridMixedGraph]
      exact (le_max_left ℓ 1).trans (le_cliqueWidth_gridGraph m (le_max_right ℓ 1))
  have hmcw : ¬ ParamBounds (tcParam mcwParam) mcwParam := by
    refine not_paramBounds_of_family (B := 2) fun ℓ ↦ ?_
    let m := max ℓ 1
    refine ⟨Fin (6 * m) × Fin (6 * m), inferInstance, snakeGridMixedGraph (6 * m),
      isAcyclic_snakeGridMixedGraph (6 * m),
      claim_cwm_dir_comp_graph (isAcyclicTournament_tc_snakeGridMixedGraph (6 * m)), ?_⟩
    calc ℓ ≤ m := le_max_left ℓ 1
      _ ≤ (gridGraph (6 * m)).cliqueWidth := le_cliqueWidth_gridGraph m (le_max_right ℓ 1)
      _ = (snakeGridMixedGraph (6 * m)).cliqueWidth := by
          rw [MixedGraph.cliqueWidth_eq_underlying, underlyingGraph_snakeGridMixedGraph]
      _ ≤ (snakeGridMixedGraph (6 * m)).mixedCliqueWidth := cliqueWidth_le_mixedCliqueWidth _
  -- Tripartite family for `nd` and `mnd`:
  have htri_bounds : ∀ m : ℕ, 1 ≤ m →
      (tripartiteNdGraph m).transitiveClosure.mixedNeighborhoodDiversity ≤ 6 ∧
      m ≤ (tripartiteNdGraph m).neighborhoodDiversity := by
    intro m hm
    let G := tripartiteNdGraph m
    let z₀ : Fin m := ⟨0, hm⟩
    have hAcyc := isAcyclic_tripartiteNdGraph m
    -- Characterize `G⁺.Arc`:
    have htc_arc : ∀ a b, G.transitiveClosure.Arc a b ↔
        (∃ i j : Fin m, a = .inl i ∧ b = .inr (.inl j)) ∨
        (∃ i j : Fin m, a = .inr (.inl i) ∧ b = .inr (.inr (.inl j))) ∨
        (∃ i j : Fin m, a = .inl i ∧ b = .inr (.inr (.inl j))) := by
      intro a b
      rw [hAcyc.transitiveClosure_arc_iff]
      constructor
      · intro h; induction h with
        | single hab =>
            rcases hab with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
            · exact Or.inl ⟨i, j, rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨i, j, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨i, i, rfl, rfl⟩)
        | tail _ hbc ih =>
            rcases ih with ⟨i, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
              rcases hbc with ⟨_, _, h1, _⟩ | ⟨_, j, h1, rfl⟩ | ⟨_, h1, _⟩ <;>
              cases h1
            exact Or.inr (Or.inr ⟨i, j, rfl, rfl⟩)
      · rintro (⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
        · exact .single (Or.inl ⟨i, j, rfl, rfl⟩)
        · exact .single (Or.inr (Or.inl ⟨i, j, rfl, rfl⟩))
        · exact Relation.TransGen.head (Or.inl ⟨i, z₀, rfl, rfl⟩)
            (.single (Or.inr (Or.inl ⟨z₀, j, rfl, rfl⟩)))
    have htc_edge : ∀ a b, G.transitiveClosure.Edge a b ↔ G.Edge a b := fun a b ↦ by
      rw [MixedGraph.transitiveClosure_edge]
      refine ⟨And.left, fun he ↦ ⟨he, fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
      · have htr := (htc_arc a b).mp ((hAcyc.transitiveClosure_arc_iff).mpr h1)
        rw [tripartiteNdGraph_edge] at he
        rcases he with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp at htr
      · have htr := (htc_arc b a).mp ((hAcyc.transitiveClosure_arc_iff).mpr h2)
        rw [tripartiteNdGraph_edge] at he
        rcases he with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp at htr
    -- Map vertices to 6 groups `Fin 6`:
    let grp : Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin 3 → Fin 6
      | .inl _ => 0
      | .inr (.inl _) => 1
      | .inr (.inr (.inl _)) => 2
      | .inr (.inr (.inr 0)) => 3
      | .inr (.inr (.inr 1)) => 4
      | .inr (.inr (.inr 2)) => 5
    have hgrp_same : ∀ a b, grp a = grp b → G.transitiveClosure.SameMixedType a b := by
      intro a b hab
      rcases a with i | i | i | s <;> rcases b with j | j | j | t
      all_goals try (fin_cases s)
      all_goals try (fin_cases t)
      all_goals try (dsimp [grp] at hab; exact absurd hab (by decide))
      all_goals
        refine ⟨?_, ?_, ?_⟩
      all_goals
        ext w
        rcases w with k | k | k | r
        · simp [htc_edge, htc_arc, G, tripartiteNdGraph_edge]
        · simp [htc_edge, htc_arc, G, tripartiteNdGraph_edge]
        · simp [htc_edge, htc_arc, G, tripartiteNdGraph_edge]
        · fin_cases r <;> simp [htc_edge, htc_arc, G, tripartiteNdGraph_edge]
    have hmnd_le : G.transitiveClosure.mixedNeighborhoodDiversity ≤ 6 := by
      let _ : Fintype (Quotient G.transitiveClosure.mixedTypeSetoid) := Fintype.ofFinite _
      let f : Quotient G.transitiveClosure.mixedTypeSetoid → Fin 6 := fun q ↦ grp q.out
      have hfinj : Injective f := fun q₁ q₂ h ↦ by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound (hgrp_same _ _ h)
      simpa [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card,
        Fintype.card_fin] using
        Fintype.card_le_of_injective f hfinj
    -- Lower bound `m ≤ G.neighborhoodDiversity`: `u_i = .inl i` are pairwise non-twins in `U(G)`:
    have hnd_ge : m ≤ G.neighborhoodDiversity := by
      obtain ⟨P, hP, _⟩ := G.underlyingGraph.exists_isTwinPartition_neighborhoodDiversity
      obtain ⟨_, hcov, hcl⟩ := SimpleGraph.isTwinPartition_iff.mp hP
      have hex_idx : ∀ i : Fin m, ∃ t : Fin G.neighborhoodDiversity, Sum.inl i ∈ P t := fun i ↦ by
        have : (Sum.inl i : Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin 3) ∈ ⋃ t, P t := by rw [hcov]; trivial
        exact Set.mem_iUnion.mp this
      choose idx hidx using hex_idx
      have hinj : Injective idx := by
        intro i₁ i₂ heq
        by_contra hne
        have htw := SimpleGraph.isTwinClass_iff.mp (hcl (idx i₁)) (hidx i₁) (heq ▸ hidx i₂)
          (fun h ↦ hne (Sum.inl.inj h))
        have hiff := (SimpleGraph.areTwins_iff.mp htw).2 (.inr (.inr (.inl i₁)))
          (by simp) (by simp)
        have h1 : G.underlyingGraph.Adj (.inl i₁) (.inr (.inr (.inl i₁))) :=
          Or.inr (Or.inl (Or.inr (Or.inr ⟨i₁, rfl, rfl⟩)))
        have h2 := hiff.mp h1
        rcases h2 with he | ha | har
        · obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp he <;>
            rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
        · rcases ha with ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩ | ⟨k, h1, h2⟩
          · cases h2
          · cases h1
          · exact hne
              ((Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h2))).trans (Sum.inl.inj h1).symm)
        · rcases har with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective idx hinj
    exact ⟨hmnd_le, hnd_ge⟩
  have hnd : ¬ ParamBounds (tcParam ndParam) ndParam := by
    refine not_paramBounds_of_family (B := 6) fun ℓ ↦ ?_
    let m := max ℓ 1
    refine ⟨_, inferInstance, tripartiteNdGraph m, isAcyclic_tripartiteNdGraph m,
      (neighborhoodDiversity_le_mixedNeighborhoodDiversity _).trans
        (htri_bounds m (le_max_right ℓ 1)).1,
      (le_max_left ℓ 1).trans (htri_bounds m (le_max_right ℓ 1)).2⟩
  have hmnd : ¬ ParamBounds (tcParam mndParam) mndParam := by
    refine not_paramBounds_of_family (B := 6) fun ℓ ↦ ?_
    let m := max ℓ 1
    refine ⟨_, inferInstance, tripartiteNdGraph m, isAcyclic_tripartiteNdGraph m,
      (htri_bounds m (le_max_right ℓ 1)).1,
      (le_max_left ℓ 1).trans ((htri_bounds m (le_max_right ℓ 1)).2.trans
        (neighborhoodDiversity_le_mixedNeighborhoodDiversity _))⟩
  exact ⟨hmnd, hnd, hmcw, hcw⟩

/-! ### 6. Proposition 12 (`prop:ndu-cwu-tc-incomparable`, `paper.tex:668–685`) -/

/-- Even-to-odd oriented grid edge type for `gridSubdivMixedGraph n`. -/
abbrev GridArcIdx (n : ℕ) : Type :=
  {p : (Fin n × Fin n) × (Fin n × Fin n) //
    (gridGraph n).Adj p.1 p.2 ∧ (p.1.1.1 + p.1.2.1) % 2 = 0}

/-- Bipartite grid-subdivision mixed graph `G_n` (`paper.tex:674`, Figure `fig:grid-tc-example`):
grid vertices (`Fin n × Fin n`) and arc vertices (`GridArcIdx n`), with arcs `u → a_{(u, v)} → v`
from even-parity to odd-parity grid endpoints and undirected edges `{a_e, g}` for all other grid
vertices `g ∉ {u, v}`. Then `U(G_n)` is complete bipartite (`nd ≤ 2`, `cw ≤ 2`), while the grid
vertices induce `gridGraph n` inside `U(G_n⁺)`. -/
def gridSubdivMixedGraph (n : ℕ) : MixedGraph ((Fin n × Fin n) ⊕ GridArcIdx n) where
  edgeGraph := SimpleGraph.fromRel fun a b ↦
    ∃ (g : Fin n × Fin n) (e : GridArcIdx n), a = .inl g ∧ b = .inr e ∧ g ≠ e.1.1 ∧ g ≠ e.1.2
  arcGraph :=
    { Adj := fun a b ↦
        (∃ e : GridArcIdx n, a = .inl e.1.1 ∧ b = .inr e) ∨
        (∃ e : GridArcIdx n, a = .inr e ∧ b = .inl e.1.2) }
  arc_loopless := isLoopless_iff.mpr fun a h ↦ by
    rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> (rw [h1] at h2; cases h2)
  disjoint_edge_arc {u v} he ha := by
    obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ u v).mp he
    · obtain ⟨g, e, rfl, rfl, h1, _⟩ := h
      rcases ha with ⟨e', ha1, ha2⟩ | ⟨_, ha1, _⟩
      · cases Sum.inr.inj ha2; exact h1 (Sum.inl.inj ha1)
      · cases ha1
    · obtain ⟨g, e, rfl, rfl, _, h2⟩ := h
      rcases ha with ⟨_, ha1, _⟩ | ⟨e', ha1, ha2⟩
      · cases ha1
      · cases Sum.inr.inj ha1; exact h2 (Sum.inl.inj ha2)

private theorem gridGraph_adj_parity {n : ℕ} {u v : Fin n × Fin n} (h : (gridGraph n).Adj u v) :
    (u.1.1 + u.2.1) % 2 ≠ (v.1.1 + v.2.1) % 2 := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> (have := congrArg Fin.val h1; omega)

theorem isAcyclic_gridSubdivMixedGraph (n : ℕ) : (gridSubdivMixedGraph n).IsAcyclic := by
  let rk : (Fin n × Fin n) ⊕ GridArcIdx n → ℕ
    | .inl g => if (g.1.1 + g.2.1) % 2 = 0 then 0 else 2
    | .inr _ => 1
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {a b}, Relation.TransGen (gridSubdivMixedGraph n).Arc a b → rk a < rk b := by
    intro a b h; induction h with
    | single hab =>
        rcases hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · simp [rk, e.2.2]
        · have hodd : (e.1.2.1.1 + e.1.2.2.1) % 2 ≠ 0 := by
            have := gridGraph_adj_parity e.2.1; have := e.2.2; omega
          simp [rk, hodd]
    | tail _ hbc ih =>
        rcases hbc with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · simp only [rk, e.2.2, ↓reduceIte] at ih ⊢; omega
        · have hodd : (e.1.2.1.1 + e.1.2.2.1) % 2 ≠ 0 := by
            have := gridGraph_adj_parity e.2.1; have := e.2.2; omega
          simp only [rk, hodd, ↓reduceIte] at ih ⊢; omega
  exact fun x hx ↦ Nat.lt_irrefl _ (hlt hx)

/-- **Proposition 12 (`\label{prop:ndu-cwu-tc-incomparable}`, `paper.tex:668–685`)**: `nd` and `cw`
are each incomparable to their transitive-closure counterparts `nd⁺` and `cw⁺`. -/
theorem prop_ndu_cwu_tc_incomparable :
    ParamIncomparable ndParam (tcParam ndParam) ∧
    ParamIncomparable cwParam (tcParam cwParam) := by
  -- For `G = gridSubdivMixedGraph (6 * m)`: `nd(G) ≤ 2`, `cw(G) ≤ 2`, and `gridGraph (6 * m)`
  -- embeds as an induced subgraph of `U(G⁺)`!
  have hgrid_subdiv : ∀ m : ℕ, 1 ≤ m →
      let G := gridSubdivMixedGraph (6 * m)
      G.neighborhoodDiversity ≤ 2 ∧
      G.cliqueWidth ≤ 2 ∧
      m ≤ G.transitiveClosure.cliqueWidth ∧
      m ≤ G.transitiveClosure.neighborhoodDiversity + 1 := by
    intro m hm G
    let n := 6 * m
    have hAcyc := isAcyclic_gridSubdivMixedGraph n
    -- `U(G)` is the complete bipartite graph between `Fin n × Fin n` and `GridArcIdx n`:
    have hU : G.underlyingGraph = completeBipartiteGraph (Fin n × Fin n) (GridArcIdx n) := by
      ext a b
      simp only [MixedGraph.underlyingGraph_adj, completeBipartiteGraph_adj]
      rcases a with g₁ | e₁ <;> rcases b with g₂ | e₂
      · simp [G, gridSubdivMixedGraph, MixedGraph.edge_iff_edgeGraph_adj,
          MixedGraph.arc_iff_arcGraph_adj, SimpleGraph.fromRel_adj]
      · simp only [Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, iff_true]
        by_cases h1 : g₁ = e₂.1.1
        · subst h1; exact Or.inr (Or.inl (Or.inl ⟨e₂, rfl, rfl⟩))
        · by_cases h2 : g₁ = e₂.1.2
          · subst h2; exact Or.inr (Or.inr (Or.inr ⟨e₂, rfl, rfl⟩))
          · left; exact (SimpleGraph.fromRel_adj _ _ _).mpr
              ⟨by simp, Or.inl ⟨g₁, e₂, rfl, rfl, h1, h2⟩⟩
      · simp only [Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl,
          Bool.false_eq_true, and_self, false_or, iff_true]
        by_cases h1 : g₂ = e₁.1.1
        · subst h1; exact Or.inr (Or.inr (Or.inl ⟨e₁, rfl, rfl⟩))
        · by_cases h2 : g₂ = e₁.1.2
          · subst h2; exact Or.inr (Or.inl (Or.inr ⟨e₁, rfl, rfl⟩))
          · left; exact (SimpleGraph.fromRel_adj _ _ _).mpr
              ⟨by simp, Or.inr ⟨g₂, e₁, rfl, rfl, h1, h2⟩⟩
      · simp [G, gridSubdivMixedGraph, MixedGraph.edge_iff_edgeGraph_adj,
          MixedGraph.arc_iff_arcGraph_adj, SimpleGraph.fromRel_adj]
    -- `nd(G) ≤ 2`: left side and right side are twin classes in `completeBipartiteGraph`:
    have hnd2 : G.neighborhoodDiversity ≤ 2 := by
      change G.underlyingGraph.neighborhoodDiversity ≤ 2
      rw [hU]
      let P : Fin 2 → Set ((Fin n × Fin n) ⊕ GridArcIdx n)
        | 0 => Set.range Sum.inl
        | 1 => Set.range Sum.inr
      refine (SimpleGraph.hasNeighborhoodDiversity_iff.mpr
        ⟨P, SimpleGraph.isTwinPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩).neighborhoodDiversity_le
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
        · obtain ⟨_, rfl⟩ := hxi; obtain ⟨_, h⟩ := hxj; cases h
        · obtain ⟨_, rfl⟩ := hxi; obtain ⟨_, h⟩ := hxj; cases h
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        cases x with
        | inl g => exact ⟨0, g, rfl⟩
        | inr e => exact ⟨1, e, rfl⟩
      · intro i
        rw [SimpleGraph.isTwinClass_iff]
        intro u v hu hv hne
        rw [SimpleGraph.areTwins_iff]
        refine ⟨hne, fun w _ _ ↦ ?_⟩
        fin_cases i
        · obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv; cases w <;> simp
        · obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv; cases w <;> simp
    -- `cw(G) ≤ 2`: build `k₁` vertices of label `0`, `k₂` vertices of label `1`, single `.join 0
    -- 1`:
    have hcw2 : G.cliqueWidth ≤ 2 := by
      have hdisc : ∀ (k : ℕ) (lbl : Fin 2), ∃ (e : SimpleGraph.CwExpr 2) (eqv : e.Vertex ≃ Fin k),
          (∀ x, e.label x = lbl) ∧ (∀ x y, ¬ e.graph.Adj x y) := by
        intro k lbl
        induction k with
        | zero =>
          exact ⟨.empty,
            { toFun := fun x : Empty ↦ x.elim
              invFun := fun j : Fin 0 ↦ Fin.elim0 j
              left_inv := fun x : Empty ↦ x.elim
              right_inv := fun j : Fin 0 ↦ Fin.elim0 j },
            fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
        | succ k ih =>
          obtain ⟨e₀, eqv₀, hl₀, ha₀⟩ := ih
          refine ⟨.union e₀ (.vertex lbl),
            (eqv₀.sumCongr (Equiv.refl Unit)).trans
              { toFun := fun | .inl i => i.castSucc | .inr () => Fin.last k
                invFun := Fin.lastCases (.inr ()) (fun i ↦ .inl i)
                left_inv := fun | .inl _ => by simp | .inr () => by simp
                right_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i },
            fun | .inl x => hl₀ x | .inr () => rfl,
            fun | .inl x, .inl y => ha₀ x y
                | .inl _, .inr _ => fun h ↦ h
                | .inr _, .inl _ => fun h ↦ h
                | .inr x, .inr y => fun h ↦ h.ne (congrArg Sum.inr (Subsingleton.elim x y))⟩
      let _ : Fintype (GridArcIdx n) := Fintype.ofFinite _
      obtain ⟨e₁, eqv₁, hl₁, ha₁⟩ := hdisc (Fintype.card (Fin n × Fin n)) 0
      obtain ⟨e₂, eqv₂, hl₂, ha₂⟩ := hdisc (Fintype.card (GridArcIdx n)) 1
      change G.underlyingGraph.cliqueWidth ≤ 2
      rw [hU]
      refine SimpleGraph.cliqueWidth_le_iff.mpr ⟨.join 0 1 (by decide) (.union e₁ e₂), ⟨{
        toEquiv := (eqv₁.trans (Fintype.equivFin _).symm).sumCongr
          (eqv₂.trans (Fintype.equivFin _).symm)
        map_rel_iff' := fun {x y} ↦ by
          rcases x with x | x <;> rcases y with y | y
          · simp [hl₁ x, hl₁ y, ha₁ x y]
          · simp [hl₁ x, hl₂ y]
          · simp [hl₂ x, hl₁ y]
          · simp [hl₂ x, hl₂ y, ha₂ x y] }⟩⟩
    -- Embed `gridGraph n` as an induced subgraph of `U(G⁺)` via `Sum.inl`:
    have hemb : gridGraph n ↪g G.transitiveClosure.underlyingGraph :=
      { toFun := Sum.inl
        inj' := Sum.inl_injective
        map_rel_iff' := fun {u v} ↦ by
          have hAcycG : G.IsAcyclic := isAcyclic_gridSubdivMixedGraph (6 * m)
          simp only [Function.Embedding.coeFn_mk, MixedGraph.underlyingGraph_adj,
            MixedGraph.transitiveClosure_edge, hAcycG.transitiveClosure_arc_iff]
          have hno_edge : ¬ G.Edge (.inl u) (.inl v) := by
            simp [G, gridSubdivMixedGraph, MixedGraph.edge_iff_edgeGraph_adj,
              SimpleGraph.fromRel_adj]
          simp only [hno_edge, false_and, false_or]
          have htg_grid : ∀ a b : Fin n × Fin n,
              Relation.TransGen G.Arc (.inl a) (.inl b) ↔
                (gridGraph n).Adj a b ∧ (a.1.1 + a.2.1) % 2 = 0 := by
            intro a b
            constructor
            · intro h
              cases h with
              | single hab => rcases hab with ⟨_, _, h2⟩ | ⟨_, h1,
                _⟩ <;> first | cases h1 | cases h2
              | @tail mid _ h1 h2 =>
                rcases h2 with ⟨_, _, h3⟩ | ⟨e, rfl, h3⟩
                · cases h3
                · cases Sum.inl.inj h3
                  cases h1 with
                  | single h1a =>
                    rcases h1a with ⟨e', h4, h5⟩ | ⟨_, h4, _⟩
                    · obtain rfl := Sum.inr.inj h5
                      obtain rfl := Sum.inl.inj h4
                      exact e.2
                    · cases h4
                  | @tail mid2 _ h1a h1b =>
                    rcases h1b with ⟨e', rfl, _⟩ | ⟨_, _, h5⟩
                    · -- `h1a : TransGen G.Arc (.inl a) (.inl e'.1.1)`, impossible (rank 0)!
                      have hrank : ∀ {x y}, Relation.TransGen G.Arc x y →
                          (match x with | .inl g => if (g.1.1 + g.2.1) % 2 =
                            0 then 0 else 2 | .inr _ => 1) <
                          (match y with | .inl g => if (g.1.1 + g.2.1) % 2 =
                            0 then 0 else 2 | .inr _ => 1) := by
                        intro x y h; induction h with
                        | single hab =>
                            rcases hab with ⟨e₀, rfl, rfl⟩ | ⟨e₀, rfl, rfl⟩
                            · simp [e₀.2.2]
                            · have hodd : (e₀.1.2.1.1 + e₀.1.2.2.1) % 2 ≠ 0 := by
                                have := gridGraph_adj_parity e₀.2.1; have := e₀.2.2; omega
                              simp [hodd]
                        | tail _ hbc ih =>
                            rcases hbc with ⟨e₀, rfl, rfl⟩ | ⟨e₀, rfl, rfl⟩
                            · simp only [e₀.2.2, ↓reduceIte] at ih ⊢; omega
                            · have hodd : (e₀.1.2.1.1 + e₀.1.2.2.1) % 2 ≠ 0 := by
                                have := gridGraph_adj_parity e₀.2.1; have := e₀.2.2; omega
                              simp only [hodd, ↓reduceIte] at ih ⊢; omega
                      have hlt := hrank h1a
                      simp only [e'.2.2, ↓reduceIte] at hlt
                      omega
                    · cases h5
            · rintro ⟨hadj, heven⟩
              let e : GridArcIdx n := ⟨(a, b), hadj, heven⟩
              exact Relation.TransGen.head (Or.inl ⟨e, rfl, rfl⟩) (.single (Or.inr ⟨e, rfl, rfl⟩))
          rw [htg_grid u v, htg_grid v u]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact h
            · exact (gridGraph n).adj_symm h
          · intro h
            rcases Nat.mod_two_eq_zero_or_one (u.1.1 + u.2.1) with hu0 | hu1
            · exact Or.inl ⟨h, hu0⟩
            · have hv0 : (v.1.1 + v.2.1) % 2 = 0 := by
                have := gridGraph_adj_parity h; omega
              exact Or.inr ⟨(gridGraph n).adj_symm h, hv0⟩ }
    have hcw_tc : m ≤ G.transitiveClosure.cliqueWidth :=
      (le_cliqueWidth_gridGraph m hm).trans (cliqueWidth_le_of_embedding hemb)
    -- `cw(H) ≤ nd(H) + 1` via `ofSimpleGraph H`:
    have hnd_tc : m ≤ G.transitiveClosure.neighborhoodDiversity + 1 := by
      let H := G.transitiveClosure.underlyingGraph
      have hmnd_eq : (MixedGraph.ofSimpleGraph H).mixedNeighborhoodDiversity =
        H.neighborhoodDiversity := by
        apply le_antisymm
        · -- Every `H.IsTwinPartition` refines `SameMixedType` on `ofSimpleGraph H`:
          obtain ⟨P, hP, _⟩ := H.exists_isTwinPartition_neighborhoodDiversity
          obtain ⟨_, hcov, hcl⟩ := SimpleGraph.isTwinPartition_iff.mp hP
          have hex : ∀ x, ∃ i : Fin H.neighborhoodDiversity, x ∈ P i := fun x ↦ by
            have : x ∈ ⋃ i, P i := by rw [hcov]; trivial
            exact Set.mem_iUnion.mp this
          choose idx hidx using hex
          have hsame : ∀ a b, idx a = idx b → (MixedGraph.ofSimpleGraph H).SameMixedType a b := by
            intro a b hab
            by_cases hne : a = b
            · subst hne; exact MixedGraph.SameMixedType.refl _ _
            · have htw := SimpleGraph.isTwinClass_iff.mp (hcl (idx a)) (hidx a) (hab ▸ hidx b) hne
              refine ⟨?_, ?_, ?_⟩
              · ext w
                simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
                  MixedGraph.ofSimpleGraph_edge]
                by_cases hwa : w = a
                · subst hwa; simp
                · by_cases hwb : w = b
                  · subst hwb; simp
                  · simp only [hwa, hwb, not_false_eq_true, and_true]
                    exact (SimpleGraph.areTwins_iff.mp htw).2 w hwa hwb
              · ext w; simp [MixedGraph.ofSimpleGraph_arc]
              · ext w; simp [MixedGraph.ofSimpleGraph_arc]
          let _ : Fintype (Quotient (MixedGraph.ofSimpleGraph H).mixedTypeSetoid) :=
            Fintype.ofFinite _
          let f : Quotient (MixedGraph.ofSimpleGraph H).mixedTypeSetoid →
            Fin H.neighborhoodDiversity :=
            fun q ↦ idx q.out
          have hfinj : Injective f := fun q₁ q₂ h ↦ by
            rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
            exact Quotient.sound (hsame _ _ h)
          simpa [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card,
            Fintype.card_fin] using
            Fintype.card_le_of_injective f hfinj
        · simpa [MixedGraph.neighborhoodDiversity_eq_underlying] using
            neighborhoodDiversity_le_mixedNeighborhoodDiversity (MixedGraph.ofSimpleGraph H)
      have hcw_le : H.cliqueWidth ≤ H.neighborhoodDiversity + 1 := by
        calc H.cliqueWidth = (MixedGraph.ofSimpleGraph H).cliqueWidth := by
              rw [MixedGraph.cliqueWidth_eq_underlying, MixedGraph.underlyingGraph_ofSimpleGraph]
          _ ≤ (MixedGraph.ofSimpleGraph H).mixedCliqueWidth := cliqueWidth_le_mixedCliqueWidth _
          _ ≤ (MixedGraph.ofSimpleGraph H).mixedNeighborhoodDiversity + 1 :=
              mixedCliqueWidth_le_mixedNeighborhoodDiversity_add_one _
          _ = H.neighborhoodDiversity + 1 := by rw [hmnd_eq]
      exact hcw_tc.trans hcw_le
    exact ⟨hnd2, hcw2, hcw_tc, hnd_tc⟩
  refine ⟨⟨?_, prop_nd_cw_tc_not_upper_bound.2.1⟩, ⟨?_, prop_nd_cw_tc_not_upper_bound.2.2.2⟩⟩
  · refine not_paramBounds_of_family (B := 2) fun ℓ ↦ ?_
    classical
    let m := ℓ + 1
    let _ : Fintype (GridArcIdx (6 * m)) := Fintype.ofFinite _
    have h := hgrid_subdiv m (Nat.succ_pos ℓ)
    refine ⟨_, inferInstance, gridSubdivMixedGraph (6 * m), isAcyclic_gridSubdivMixedGraph _,
      h.1, by rw [tcParam_eq, ndParam_eq]; omega⟩
  · refine not_paramBounds_of_family (B := 2) fun ℓ ↦ ?_
    classical
    let m := max ℓ 1
    let _ : Fintype (GridArcIdx (6 * m)) := Fintype.ofFinite _
    have h := hgrid_subdiv m (le_max_right ℓ 1)
    exact ⟨_, inferInstance, gridSubdivMixedGraph (6 * m), isAcyclic_gridSubdivMixedGraph _,
      h.2.1, (le_max_left ℓ 1).trans h.2.2.1⟩

end Papers.arxiv_2604_15274
