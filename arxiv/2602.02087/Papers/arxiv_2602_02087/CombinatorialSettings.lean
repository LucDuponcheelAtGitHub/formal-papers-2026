module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.BarycentricSpanner
public import PaperLib.Optimization.Combinatorial.Hungarian
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2602_02087.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Combinatorial Bandit Settings, Oracles, and `CombEXP` Exploration Counterexample

This module formalizes the concrete combinatorial bandit settings and exploration counterexample
of Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient Swap Regret Minimization in
Combinatorial Bandits* (`arXiv:2602.02087v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.genKLDivergence`, `Papers.arxiv_2602_02087.IsPolytopeDecomp`,
  `Papers.arxiv_2602_02087.IsPolytopeKLProj`: generalized KL divergence, Carathéodory
  decomposition, and Bregman projection predicates on `scaledActionPolytope`.
- `Papers.arxiv_2602_02087.combExpDAGPaths`, `Papers.arxiv_2602_02087.combExpInitCoord`,
  `Papers.arxiv_2602_02087.combExpLearner`,
  `Papers.arxiv_2602_02087.combExp_externalRegret_lower_bound`,
  `Papers.arxiv_2602_02087.combExp_swapRegret_lower_bound`: $(4n + 1)$-edge DAG path
  counterexample and causal `CombEXP` algorithm incurring $\Omega(T)$ regret when $T \ll 2^n$.
- `Papers.arxiv_2602_02087.mSetActions`, `Papers.arxiv_2602_02087.mSetLinearMaxOracle`,
  `Papers.arxiv_2602_02087.span_mSetActions_eq_top`,
  `Papers.arxiv_2602_02087.mSet_coOccurrenceMatrix_dotProduct_ge`: $m$-sets, greedy LMO, full
  span, and uniform co-occurrence spectral lower bound
  $\Sigma(\mu_{\mathrm{unif}}) \succeq I_d/d$.
- `Papers.arxiv_2602_02087.spanningTreeActions`,
  `Papers.arxiv_2602_02087.spanningTreeLinearMaxOracle`,
  `Papers.arxiv_2602_02087.kForestActions`,
  `Papers.arxiv_2602_02087.kForestLinearMaxOracle`: spanning trees, Kruskal LMO, and
  $k$-forests with greedy truncated-matroid LMO.
- `Papers.arxiv_2602_02087.truncatedPermActions`, `Papers.arxiv_2602_02087.permActions`,
  `Papers.arxiv_2602_02087.truncatedPermLinearMaxOracle`: permutations and truncated
  permutations.

## Source correspondence

- `appendix.tex:667–721`:
  `combExpDAGPaths`, `combExpInitCoord`, `combExpLearner`, `combExp_externalRegret_lower_bound`.
- `6-Applications.tex:9–16` & `appendix.tex:1000–1013`:
  `mSetActions`, `mSetLinearMaxOracle`, `spanningTreeActions`, `spanningTreeLinearMaxOracle`,
  `kForestActions`, `kForestLinearMaxOracle`, `truncatedPermActions`, `permActions`,
  `truncatedPermLinearMaxOracle`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

private theorem isProbDist_uniformAction {d : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) :
    ProbabilityTheory.IsProbDist (fun _ : A ↦ (A.card : ℝ)⁻¹) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  exact ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by simp [hc]⟩

/-- The uniform probability mass function over a nonempty finite action set $A$. -/
@[nolint defsWithUnderscore]
noncomputable def uniformActionPMF {d : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) : PMF A :=
  (isProbDist_uniformAction hA).toPMF
@[simp] theorem toReal_uniformActionPMF_apply {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (M : A) : (uniformActionPMF hA M).toReal = (A.card : ℝ)⁻¹ :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_uniformAction hA) M

/-! ### 1. `CombEXP` Exploration Counterexample on a $(4n + 1)$-Edge DAG -/

/-- Two-bit offset $(x, y) \mapsto 2 \cdot \mathbf{1}_x + \mathbf{1}_y \in \{0, 1, 2, 3\}$
indexing the 4 internal edges between consecutive layers of the `CombEXP` counterexample DAG. -/
@[expose, nolint defsWithUnderscore]
def combExpEdgeOffset (x y : Bool) : ℕ := (if x then 2 else 0) + (if y then 1 else 0)
theorem combExpEdgeOffset_def (x y : Bool) :
    combExpEdgeOffset x y = (if x then 2 else 0) + (if y then 1 else 0) := rfl
private theorem combExpEdgeOffset_lt_four (x y : Bool) : combExpEdgeOffset x y < 4 := by
  cases x <;> cases y <;> decide
private theorem combExpEdgeOffset_eq_iff {x₁ y₁ x₂ y₂ : Bool} :
    combExpEdgeOffset x₁ y₁ = combExpEdgeOffset x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> decide

/-- Incidence vector of the length-$1$ shortcut path $(S, D)$ at edge coordinate $0$. -/
@[expose, nolint defsWithUnderscore]
def combExpShortcutPath (n : ℕ) : Fin (4 * n + 1) → ℝ := Pi.single 0 1
theorem combExpShortcutPath_def (n : ℕ) : combExpShortcutPath n = Pi.single 0 1 := rfl
@[simp] theorem combExpShortcutPath_apply (n : ℕ) (e : Fin (4 * n + 1)) :
    combExpShortcutPath n e = if e = 0 then 1 else 0 := by
  simp [combExpShortcutPath_def, Pi.single_apply]

/-- Incidence vector of the length-$(n + 1)$ $S$-$D$ path encoded by $\sigma : \mathrm{Fin}\,n \to
\mathrm{Bool}$. -/
@[nolint defsWithUnderscore]
def combExpLongPath (n : ℕ) (σ : Fin n → Bool) (e : Fin (4 * n + 1)) : ℝ :=
  if hn : 1 ≤ n then
    if e.1 = 0 then 0 else if e.1 = 1 then (if σ ⟨0, hn⟩ = false then 1 else 0)
    else if e.1 = 2 then (if σ ⟨0, hn⟩ = true then 1 else 0)
    else if hint : 3 ≤ e.1 ∧ e.1 + 2 ≤ 4 * n then
      if combExpEdgeOffset (σ ⟨(e.1 - 3) / 4, by omega⟩) (σ ⟨(e.1 - 3) / 4 + 1, by omega⟩) =
        (e.1 - 3) % 4 then 1 else 0
    else if e.1 + 1 = 4 * n then (if σ ⟨n - 1, by omega⟩ = false then 1 else 0)
    else (if σ ⟨n - 1, by omega⟩ = true then 1 else 0)
  else 0
@[simp] theorem combExpLongPath_zero_coord (n : ℕ) (σ : Fin n → Bool) :
    combExpLongPath n σ 0 = 0 := by simp [combExpLongPath]
private theorem combExpLongPath_internal_apply {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → Bool)
    {s r : ℕ} (hs : s + 1 < n) (hr : r < 4) :
    combExpLongPath n σ ⟨3 + 4 * s + r, by omega⟩ =
      if combExpEdgeOffset (σ ⟨s, by omega⟩) (σ ⟨s + 1, hs⟩) = r then 1 else 0 := by
  have hne : 3 + 4 * s + r ≠ 0 ∧ 3 + 4 * s + r ≠ 1 ∧ 3 + 4 * s + r ≠ 2 := by omega
  have h3 : 3 ≤ 3 + 4 * s + r ∧ (3 + 4 * s + r) + 2 ≤ 4 * n := by omega
  simp only [combExpLongPath, hn, hne.1, hne.2.1, hne.2.2, h3.1, h3.2, and_self, ↓reduceDIte,
    ↓reduceIte]
  rw [show (⟨(3 + 4 * s + r - 3) / 4, _⟩ : Fin n) = ⟨s, by omega⟩ from Fin.ext (by dsimp; omega),
    show (⟨(3 + 4 * s + r - 3) / 4 + 1, _⟩ : Fin n) = ⟨s + 1, hs⟩ from Fin.ext (by dsimp; omega),
    show (3 + 4 * s + r - 3) % 4 = r by omega]

/-- The family of all $2^n + 1$ $S$-$D$ path incidence vectors in the $(4n + 1)$-edge DAG. -/
@[nolint defsWithUnderscore]
noncomputable def combExpDAGPaths (n : ℕ) : Finset (Fin (4 * n + 1) → ℝ) := by
  classical exact insert (combExpShortcutPath n) (Finset.univ.image (combExpLongPath n))
theorem combExpShortcutPath_mem (n : ℕ) : combExpShortcutPath n ∈ combExpDAGPaths n := by
  classical simp [combExpDAGPaths]
theorem combExpLongPath_mem (n : ℕ) (σ : Fin n → Bool) :
    combExpLongPath n σ ∈ combExpDAGPaths n := by classical simp [combExpDAGPaths]
theorem mem_combExpDAGPaths_iff {n : ℕ} {M : Fin (4 * n + 1) → ℝ} :
    M ∈ combExpDAGPaths n ↔
      M = combExpShortcutPath n ∨ ∃ σ : Fin n → Bool, combExpLongPath n σ = M := by
  classical simp [combExpDAGPaths]
theorem combExpShortcutPath_ne_longPath (n : ℕ) (σ : Fin n → Bool) :
    combExpShortcutPath n ≠ combExpLongPath n σ := fun h ↦ by
  have h0 := congr_fun h 0; simp at h0

/-- Distinct boolean choice sequences produce distinct long-path incidence vectors. -/
theorem combExpLongPath_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (combExpLongPath n) := by
  intro σ τ hEq; have hcoord : ∀ k : ℕ, (hk : k < n) → σ ⟨k, hk⟩ = τ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
        intro hk; have h2 := congr_fun hEq ⟨2, by omega⟩
        simp only [combExpLongPath, hn, ↓reduceDIte] at h2; norm_num at h2
        cases hσ : σ ⟨0, hk⟩ <;> cases hτ : τ ⟨0, hk⟩ <;> simp_all
    | succ k ih =>
        intro hk; have hk' : k < n := by omega
        have hr := combExpEdgeOffset_lt_four (σ ⟨k, hk'⟩) true
        have hidx := congr_fun hEq ⟨3 + 4 * k + combExpEdgeOffset (σ ⟨k, hk'⟩) true, by omega⟩
        rw [combExpLongPath_internal_apply hn σ hk hr,
          combExpLongPath_internal_apply hn τ hk hr, ← ih hk'] at hidx
        simp only [combExpEdgeOffset_eq_iff, true_and] at hidx
        cases hσ : σ ⟨k + 1, hk⟩ <;> cases hτ : τ ⟨k + 1, hk⟩ <;> simp_all
  ext ⟨k, hk⟩; exact hcoord k hk

/-- The `CombEXP` counterexample DAG has $2^n + 1$ $S$-$D$ paths. -/
theorem card_combExpDAGPaths {n : ℕ} (hn : 1 ≤ n) : (combExpDAGPaths n).card = 2 ^ n + 1 := by
  classical
  change (insert (combExpShortcutPath n) (Finset.univ.image (combExpLongPath n))).card = _
  have hnm : combExpShortcutPath n ∉ Finset.univ.image (combExpLongPath n) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun σ hEq ↦ combExpShortcutPath_ne_longPath n σ hEq.symm
  rw [Finset.card_insert_of_notMem hnm,
    Finset.card_image_of_injective _ (combExpLongPath_injective hn), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, add_comm]

private theorem sum_combExpLongPath {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → Bool) :
    ∑ e : Fin (4 * n + 1), combExpLongPath n σ e = (n + 1 : ℝ) := by
  let emb : Fin (n - 1) × Fin 4 → Fin (4 * n + 1) :=
    fun p ↦ ⟨3 + 4 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
  let IntE := Finset.univ.image emb; let Bnd : Finset (Fin (4 * n + 1)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4 * n - 1, by omega⟩, ⟨4 * n, by omega⟩}
  have hsplit : (Finset.univ : Finset (Fin (4 * n + 1))) = Bnd ∪ IntE := by
    ext e; simp only [Bnd, IntE, emb, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Prod.exists, Fin.ext_iff, true_iff]
    by_cases h3 : 3 ≤ e.1 ∧ e.1 + 2 ≤ 4 * n
    · have hdm := Nat.div_add_mod (e.1 - 3) 4
      have hlt : (e.1 - 3) / 4 < n - 1 := by
        by_contra! hle; have := Nat.mul_le_mul_left 4 hle; omega
      exact Or.inr ⟨⟨(e.1 - 3) / 4, hlt⟩, ⟨(e.1 - 3) % 4, Nat.mod_lt _ (by omega)⟩,
        ⟨trivial, by dsimp; rw [add_assoc, hdm, Nat.add_sub_of_le h3.1]⟩⟩
    · have := e.2; exact Or.inl (by omega)
  have hdisj : Disjoint Bnd IntE := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [Bnd, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1
    simp only [IntE, emb, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
      Fin.ext_iff] at h2; rcases h2 with ⟨a, b, hab⟩; have := a.2; have := b.2; omega
  have hb : ∑ e ∈ Bnd, combExpLongPath n σ e = 2 := by
    dsimp only [Bnd]; iterate 4 rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega)]
    rw [Finset.sum_singleton]
    have h1 : ¬ (3 ≤ 4 * n - 1 ∧ (4 * n - 1) + 2 ≤ 4 * n) := by omega
    have h2 : ¬ (3 ≤ 4 * n ∧ 4 * n + 2 ≤ 4 * n) := by omega
    simp only [combExpLongPath, hn, ↓reduceDIte, h1, h2, show 4 * n - 1 ≠ 0 by omega,
      show 4 * n - 1 ≠ 1 by omega, show 4 * n - 1 ≠ 2 by omega,
      show (4 * n - 1) + 1 = 4 * n by omega, show 4 * n ≠ 0 by omega,
      show 4 * n ≠ 1 by omega, show 4 * n ≠ 2 by omega, show 4 * n + 1 ≠ 4 * n by omega,
      ↓reduceIte]; norm_num; cases σ ⟨0, hn⟩ <;> cases σ ⟨n - 1, by omega⟩ <;> norm_num
  have hint_sum : ∑ e ∈ IntE, combExpLongPath n σ e = ((n - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_image (fun p _ q _ hpq ↦ by
      simp only [emb, Fin.ext_iff] at hpq; have := p.2.2; have := q.2.2; ext <;> omega)]
    change ∑ p : Fin (n - 1) × Fin 4, _ = _; rw [Fintype.sum_prod_type]
    have hblock (s : Fin (n - 1)) : ∑ r : Fin 4, combExpLongPath n σ (emb (s, r)) = 1 := by
      have hs : s.1 + 1 < n := by have := s.2; omega
      let rS : Fin 4 :=
        ⟨combExpEdgeOffset (σ ⟨s.1, by omega⟩) (σ ⟨s.1 + 1, hs⟩), combExpEdgeOffset_lt_four _ _⟩
      have ht : ∀ r : Fin 4, combExpLongPath n σ (emb (s, r)) = if r = rS then 1 else 0 := by
        intro r; dsimp [emb]; rw [combExpLongPath_internal_apply hn σ hs r.2]
        by_cases hEq : r = rS
        · subst hEq; simp [rS]
        · simp [hEq, show combExpEdgeOffset (σ ⟨s.1, by omega⟩) (σ ⟨s.1 + 1, hs⟩) ≠ r.1 from
            fun h ↦ hEq (Fin.ext h.symm)]
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [hblock]
  change ∑ e ∈ (Finset.univ : Finset (Fin (4 * n + 1))), combExpLongPath n σ e = _
  rw [hsplit, Finset.sum_union hdisj, hb, hint_sum, Nat.cast_sub hn, Nat.cast_one]; ring

/-- `combExpDAGPaths n` is a valid combinatorial action set with size parameter $m = n + 1$. -/
theorem isCombActionSet_combExpDAGPaths {n : ℕ} (hn : 1 ≤ n) :
    IsCombActionSet (n + 1) (combExpDAGPaths n) := by
  rw [isCombActionSet_iff]
  refine ⟨⟨combExpShortcutPath n, combExpShortcutPath_mem n⟩, by omega, fun M hM ↦ ?_⟩
  rcases mem_combExpDAGPaths_iff.mp hM with rfl | ⟨σ, rfl⟩
  · refine ⟨isBinaryVector_iff.mpr fun e ↦ by by_cases h : e = 0 <;> simp [h], ?_⟩
    simp only [combExpShortcutPath_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact ⟨isBinaryVector_iff.mpr fun e ↦ by simp only [combExpLongPath]; split_ifs <;> simp,
      by rw [sum_combExpLongPath hn σ]; push_cast; rfl⟩

private theorem card_bool_fun_restrict {n : ℕ} (S : Finset (Fin n)) (v : Fin n → Bool) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ ∀ i ∈ S, σ i = v i).card = 2 ^ (n - S.card) := by
  let extFn : (↥(Finset.univ \ S) → Bool) → (Fin n → Bool) := fun τ i ↦
    if hi : i ∈ S then v i else τ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hbij : (Finset.univ.filter fun σ : Fin n → Bool ↦ ∀ i ∈ S, σ i = v i).card =
      (Finset.univ : Finset (↥(Finset.univ \ S) → Bool)).card := by
    refine Finset.card_bij (fun σ _ j ↦ σ j.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro σ₁ h₁ σ₂ h₂ hEq; ext i; by_cases hi : i ∈ S
      · rw [(Finset.mem_filter.mp h₁).2 i hi, (Finset.mem_filter.mp h₂).2 i hi]
      · exact congr_fun hEq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
    · intro τ _; refine ⟨extFn τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩, ?_⟩
      · simp [extFn, hi]
      · ext j; simp [extFn, (Finset.mem_sdiff.mp j.2).2]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
private theorem card_bool_fun_coord_eq {n : ℕ} (k₀ : Fin n) (b : Bool) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ σ k₀ = b).card = 2 ^ (n - 1) := by
  simpa using card_bool_fun_restrict {k₀} (fun _ ↦ b)
private theorem card_bool_fun_two_coords_eq {n : ℕ} {k₀ k₁ : Fin n} (hne : k₀ ≠ k₁) (x y : Bool) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ σ k₀ = x ∧ σ k₁ = y).card = 2 ^ (n - 2) := by
  simpa [hne.symm, Finset.card_pair hne] using
    card_bool_fun_restrict {k₀, k₁} (fun i ↦ if i = k₀ then x else y)
private theorem filter_combExpDAGPaths_ne_zero {n : ℕ} {e : Fin (4 * n + 1)} (he0 : e ≠ 0) : by
    classical
    exact (combExpDAGPaths n).filter (fun M ↦ M e = 1) =
      (Finset.univ.filter fun σ : Fin n → Bool ↦ combExpLongPath n σ e = 1).image
        (combExpLongPath n) := by
  classical ext M; rw [Finset.mem_filter, mem_combExpDAGPaths_iff, Finset.mem_image]
  refine ⟨?_, fun ⟨σ, hσ, hEq⟩ ↦ ⟨Or.inr ⟨σ, hEq⟩, hEq ▸ (Finset.mem_filter.mp hσ).2⟩⟩
  rintro ⟨rfl | ⟨σ, rfl⟩, h1⟩
  · simp [he0] at h1
  · exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩

/-- Edge-participation count for the shortcut edge $(S, D)$: used by $1$ path. -/
theorem card_combExpDAGPaths_shortcutEdge (n : ℕ) :
    ((combExpDAGPaths n).filter fun M ↦ M 0 = 1).card = 1 := by
  have heq : (combExpDAGPaths n).filter (fun M ↦ M 0 = 1) = {combExpShortcutPath n} := by
    ext M; rw [Finset.mem_filter, Finset.mem_singleton, mem_combExpDAGPaths_iff]
    refine ⟨?_, fun h ↦ ⟨Or.inl h, by simp [h]⟩⟩; rintro ⟨rfl | ⟨σ, rfl⟩, h0⟩ <;> simp_all
  simp [heq]

/-- Sum of shortcut-edge coordinates across `combExpDAGPaths n` equals $1$. -/
theorem sum_combExpDAGPaths_shortcutEdge (n : ℕ) : ∑ M ∈ combExpDAGPaths n, M 0 = 1 := by
  classical
  change ∑ M ∈ insert (combExpShortcutPath n) (Finset.univ.image (combExpLongPath n)), M 0 = 1
  have hnm : combExpShortcutPath n ∉ Finset.univ.image (combExpLongPath n) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun σ hEq ↦ combExpShortcutPath_ne_longPath n σ hEq.symm
  rw [Finset.sum_insert hnm, Finset.sum_eq_zero (fun M hM ↦ by
    rcases Finset.mem_image.mp hM with ⟨σ, _, rfl⟩; simp), add_zero, combExpShortcutPath_apply]
  simp

/-- Start and end edges (`1`, `2`, `4 * n - 1`, `4 * n`) each participate in $2^{n - 1}$ paths. -/
theorem card_combExpDAGPaths_startEndEdge {n : ℕ} (hn : 1 ≤ n) {e : Fin (4 * n + 1)}
    (he : e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 4 * n - 1 ∨ e.1 = 4 * n) :
    ((combExpDAGPaths n).filter fun M ↦ M e = 1).card = 2 ^ (n - 1) := by
  classical
  have he0 : e ≠ 0 := fun h ↦ by rw [Fin.ext_iff] at h; dsimp at h; omega
  rw [filter_combExpDAGPaths_ne_zero he0,
    Finset.card_image_of_injective _ (combExpLongPath_injective hn)]
  rcases he with h1 | h2 | h3 | h4
  · simp_rw [show ∀ σ, combExpLongPath n σ e = 1 ↔ σ ⟨0, hn⟩ = false from fun σ ↦ by
      simp [combExpLongPath, hn, h1]]; exact card_bool_fun_coord_eq ⟨0, hn⟩ false
  · simp_rw [show ∀ σ, combExpLongPath n σ e = 1 ↔ σ ⟨0, hn⟩ = true from fun σ ↦ by
      simp [combExpLongPath, hn, h2]]; exact card_bool_fun_coord_eq ⟨0, hn⟩ true
  · have hf : ¬ (3 ≤ e.1 ∧ e.1 + 2 ≤ 4 * n) := by omega
    have hn' : e.1 ≠ 0 ∧ e.1 ≠ 1 ∧ e.1 ≠ 2 ∧ e.1 + 1 = 4 * n := by omega
    simp_rw [show ∀ σ, combExpLongPath n σ e = 1 ↔ σ ⟨n - 1, by omega⟩ = false from fun σ ↦ by
      simp [combExpLongPath, hn, hf, hn'.1, hn'.2.1, hn'.2.2.1, hn'.2.2.2]]
    exact card_bool_fun_coord_eq ⟨n - 1, by omega⟩ false
  · have hf : ¬ (3 ≤ e.1 ∧ e.1 + 2 ≤ 4 * n) := by omega
    have hn' : e.1 ≠ 0 ∧ e.1 ≠ 1 ∧ e.1 ≠ 2 ∧ e.1 + 1 ≠ 4 * n := by omega
    simp_rw [show ∀ σ, combExpLongPath n σ e = 1 ↔ σ ⟨n - 1, by omega⟩ = true from fun σ ↦ by
      simp [combExpLongPath, hn, hf, hn'.1, hn'.2.1, hn'.2.2.1, hn'.2.2.2]]
    exact card_bool_fun_coord_eq ⟨n - 1, by omega⟩ true

/-- Internal edges (`3 ≤ e.1 ≤ 4 * n - 2`, when `2 ≤ n`) each participate in $2^{n - 2}$ paths. -/
theorem card_combExpDAGPaths_internalEdge {n : ℕ} (hn : 2 ≤ n) {e : Fin (4 * n + 1)}
    (he3 : 3 ≤ e.1) (he4 : e.1 ≤ 4 * n - 2) :
    ((combExpDAGPaths n).filter fun M ↦ M e = 1).card = 2 ^ (n - 2) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have he0 : e ≠ 0 := fun h ↦ by rw [Fin.ext_iff] at h; dsimp at h; omega
  rw [filter_combExpDAGPaths_ne_zero he0,
    Finset.card_image_of_injective _ (combExpLongPath_injective hn1)]
  let s := (e.1 - 3) / 4; let r := (e.1 - 3) % 4
  have hs : s + 1 < n := by omega
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  let x := decide (2 ≤ r); let y := decide (r % 2 = 1)
  have hxy : combExpEdgeOffset x y = r := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with h | h | h | h <;>
      simp [x, y, combExpEdgeOffset, h]
  have he_eq : e = ⟨3 + 4 * s + r, by omega⟩ := by ext; dsimp [s, r]; omega
  simp_rw [show ∀ σ : Fin n → Bool,
      (combExpLongPath n σ e = 1) ↔ (σ ⟨s, by omega⟩ = x ∧ σ ⟨s + 1, hs⟩ = y) from fun σ ↦ by
    rw [congr_arg (combExpLongPath n σ) he_eq, combExpLongPath_internal_apply hn1 σ hs hr, ← hxy]
    simp [combExpEdgeOffset_eq_iff]]
  exact card_bool_fun_two_coords_eq (by intro h; simp [Fin.ext_iff] at h) x y

/-- Initial coordinate vector
$\mu^0(i) = \frac{1}{(n + 1)|\mathcal{A}|} \sum_{M \in \mathcal{A}} M_i$
of `CombEXP` (`alg:CombEXP`). -/
@[nolint defsWithUnderscore]
noncomputable def combExpInitCoord (n : ℕ) (i : Fin (4 * n + 1)) : ℝ :=
  ((n + 1 : ℝ) * ((combExpDAGPaths n).card : ℝ))⁻¹ * ∑ M ∈ combExpDAGPaths n, M i
theorem combExpInitCoord_def (n : ℕ) :
    combExpInitCoord n = fun i ↦
      ((n + 1 : ℝ) * ((combExpDAGPaths n).card : ℝ))⁻¹ * ∑ M ∈ combExpDAGPaths n, M i := by
  ext i; unfold combExpInitCoord; rfl
@[simp] theorem combExpInitCoord_apply (n : ℕ) (i : Fin (4 * n + 1)) :
    combExpInitCoord n i =
      ((n + 1 : ℝ) * ((combExpDAGPaths n).card : ℝ))⁻¹ * ∑ M ∈ combExpDAGPaths n, M i := by
  unfold combExpInitCoord; rfl

/-- `combExpInitCoord n` belongs to the scaled action polytope $\mathcal{P}$. -/
theorem combExpInitCoord_mem_scaledActionPolytope (n : ℕ) :
    combExpInitCoord n ∈ scaledActionPolytope (n + 1) (combExpDAGPaths n) := by
  rw [mem_scaledActionPolytope_iff]
  have hne : (combExpDAGPaths n).Nonempty := ⟨combExpShortcutPath n, combExpShortcutPath_mem n⟩
  have hcm := (combExpDAGPaths n).centerMass_mem_convexHull (R := ℝ) (w := fun _ ↦ (1 : ℝ))
    (z := id) (fun _ _ ↦ zero_le_one) (by simp [hne.card_pos]) fun _ hM ↦ hM
  refine ⟨(combExpDAGPaths n).centerMass (fun _ ↦ 1) id, mem_actionConvexHull_iff.mpr hcm, ?_⟩
  ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.centerMass, id_eq, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_apply, combExpInitCoord_apply, Nat.cast_add, Nat.cast_one,
    mul_inv_rev]
  ring_nf

/-- Every coordinate of `combExpInitCoord n` is strictly positive when $1 \le n$. -/
theorem combExpInitCoord_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n + 1)) :
    0 < combExpInitCoord n i := by
  rw [combExpInitCoord_apply]
  have hc : (0 : ℝ) < ((combExpDAGPaths n).card : ℝ) := by
    rw [card_combExpDAGPaths hn]; positivity
  refine mul_pos (inv_pos.mpr (mul_pos (by positivity) hc)) ?_
  have hex : ∃ M ∈ combExpDAGPaths n, M i = 1 := by
    have hb := i.2; by_cases h0 : i.1 = 0
    · exact ⟨combExpShortcutPath n, combExpShortcutPath_mem n, by
        simp [show i = 0 from Fin.ext h0]⟩
    · by_cases hse : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 4 * n - 1 ∨ i.1 = 4 * n
      · obtain ⟨M, hM⟩ := Finset.card_pos.mp
          (by rw [card_combExpDAGPaths_startEndEdge hn hse]; positivity)
        exact ⟨M, (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2⟩
      · push Not at hse; obtain ⟨M, hM⟩ := Finset.card_pos.mp (by
          rw [card_combExpDAGPaths_internalEdge (e := i) (by omega) (by omega) (by omega)]
          positivity)
        exact ⟨M, (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2⟩
  rcases hex with ⟨M₀, hM₀, hM₀1⟩
  exact lt_of_lt_of_le (by linarith : (0 : ℝ) < M₀ i)
    (Finset.single_le_sum (fun M hM ↦ ((isCombActionSet_combExpDAGPaths hn).isBinary hM).nonneg i)
      hM₀)

/-- Exponentially small initial shortcut weight $(n + 1)\mu^0(0) = \frac{1}{2^n + 1}$. -/
theorem mul_combExpInitCoord_zero {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℝ) * combExpInitCoord n 0 = 1 / (2 ^ n + 1 : ℝ) := by
  rw [combExpInitCoord_apply, sum_combExpDAGPaths_shortcutEdge, card_combExpDAGPaths hn]
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Every action distribution $p$ decomposing $(n + 1)\mu^0$ assigns probability
$\frac{1}{2^n + 1}$ to `combExpShortcutPath n`. -/
theorem combExp_decomp_shortcut_prob {n : ℕ} (hn : 1 ≤ n) {p : PMF (combExpDAGPaths n)}
    (hp : ∑ M : combExpDAGPaths n, (p M).toReal • M.1 =
      ((n + 1 : ℕ) : ℝ) • combExpInitCoord n) :
    (p ⟨combExpShortcutPath n, combExpShortcutPath_mem n⟩).toReal = 1 / (2 ^ n + 1 : ℝ) := by
  have h0 := congr_fun hp 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_combExpInitCoord_zero hn] at h0
  rw [← h0]; symm
  let Ms : combExpDAGPaths n := ⟨combExpShortcutPath n, combExpShortcutPath_mem n⟩
  refine (Finset.sum_eq_single Ms ?_ (by simp)).trans (by simp [Ms])
  intro M _ hne; rcases mem_combExpDAGPaths_iff.mp M.2 with hshort | ⟨_, hlong⟩
  · exact absurd (Subtype.ext hshort) hne
  · rw [← hlong, combExpLongPath_zero_coord, mul_zero]

/-- Generalized KL divergence
$D_{\mathrm{KL}}(p \| q) = \sum_i (p_i \log(p_i / q_i) - p_i + q_i)$. -/
@[nolint defsWithUnderscore]
noncomputable def genKLDivergence {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (p i * Real.log (p i / q i) - p i + q i)
theorem genKLDivergence_def {d : ℕ} (p q : Fin d → ℝ) :
    genKLDivergence p q = ∑ i : Fin d, (p i * Real.log (p i / q i) - p i + q i) := by
  unfold genKLDivergence; rfl

/-- Predicate stating that `decomp` decomposes scaled polytope vectors into action distributions.
-/
@[nolint defsWithUnderscore]
def IsPolytopeDecomp {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ))
    (decomp : (Fin d → ℝ) → PMF A) : Prop :=
  ∀ q ∈ scaledActionPolytope m A, ∑ M : A, (decomp q M).toReal • M.1 = (m : ℝ) • q

/-- Unfolding formula for `IsPolytopeDecomp`. -/
theorem isPolytopeDecomp_def {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ))
    (decomp : (Fin d → ℝ) → PMF A) :
    IsPolytopeDecomp m A decomp =
      (∀ q ∈ scaledActionPolytope m A, ∑ M : A, (decomp q M).toReal • M.1 = (m : ℝ) • q) := by
  rfl

/-- Characterization of `IsPolytopeDecomp`. -/
@[simp]
theorem isPolytopeDecomp_iff {d m : ℕ} {A : Finset (Fin d → ℝ)}
    {decomp : (Fin d → ℝ) → PMF A} :
    IsPolytopeDecomp m A decomp ↔
      ∀ q ∈ scaledActionPolytope m A, ∑ M : A, (decomp q M).toReal • M.1 = (m : ℝ) • q := by
  rfl

/-- Predicate stating that `proj` is a generalized-KL Bregman projection onto
`scaledActionPolytope m A` for strictly positive dual iterates. -/
@[nolint defsWithUnderscore]
def IsPolytopeKLProj {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ))
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ qtilde : Fin d → ℝ, (∀ i, 0 < qtilde i) →
    proj qtilde ∈ scaledActionPolytope m A ∧
      ∀ p ∈ scaledActionPolytope m A,
        genKLDivergence (proj qtilde) qtilde ≤ genKLDivergence p qtilde

/-- Unfolding formula for `IsPolytopeKLProj`. -/
theorem isPolytopeKLProj_def {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ))
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    IsPolytopeKLProj m A proj =
      (∀ qtilde : Fin d → ℝ, (∀ i, 0 < qtilde i) →
        proj qtilde ∈ scaledActionPolytope m A ∧
          ∀ p ∈ scaledActionPolytope m A,
            genKLDivergence (proj qtilde) qtilde ≤ genKLDivergence p qtilde) := by
  rfl

/-- Characterization of `IsPolytopeKLProj`. -/
@[simp]
theorem isPolytopeKLProj_iff {d m : ℕ} {A : Finset (Fin d → ℝ)}
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} :
    IsPolytopeKLProj m A proj ↔
      ∀ qtilde : Fin d → ℝ, (∀ i, 0 < qtilde i) →
        proj qtilde ∈ scaledActionPolytope m A ∧
          ∀ p ∈ scaledActionPolytope m A,
            genKLDivergence (proj qtilde) qtilde ≤ genKLDivergence p qtilde := by
  rfl

/-- Any generalized-KL projection onto `scaledActionPolytope m A` fixes every strictly positive
point $q \in \mathrm{scaledActionPolytope}\,m\,A$. -/
theorem IsPolytopeKLProj.fixed_of_mem {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {proj : (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : IsPolytopeKLProj m A proj) {q : Fin d → ℝ}
    (hq_mem : q ∈ scaledActionPolytope m A) (hq_pos : ∀ i, 0 < q i) : proj q = q := by
  have ⟨hmem, hmin⟩ := hproj q hq_pos
  have hnn : ∀ i, 0 ≤ proj q i := fun i ↦ by
    rcases mem_scaledActionPolytope_iff.mp hmem with ⟨x, hx, hxeq⟩; rw [← hxeq]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (nonneg_of_mem_actionConvexHull hA hx i)
  have ht_nn : ∀ i : Fin d,
      0 ≤ proj q i * Real.log (proj q i / q i) - proj q i + q i := fun i ↦ by
    rcases eq_or_lt_of_le (hnn i) with hz | hapos
    · simp [← hz, (hq_pos i).le]
    · have hm := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hapos)) hapos.le
      rw [← inv_div, Real.log_inv]
      have : proj q i * (q i / proj q i - 1) = q i - proj q i := by field_simp
      linarith
  have hs : genKLDivergence q q = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [div_self (hq_pos i).ne', Real.log_one]; ring
  have h0 : genKLDivergence (proj q) q = 0 :=
    le_antisymm (by simpa [hs] using hmin q hq_mem) (Finset.sum_nonneg fun i _ ↦ ht_nn i)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ht_nn i).mp h0
  ext i; specialize hall i (Finset.mem_univ i)
  rcases eq_or_lt_of_le (hnn i) with hz | hapos
  · simp [← hz] at hall; linarith [hq_pos i]
  · by_contra hne
    have hba : q i / proj q i ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hapos.ne').mp h).symm
    have hm := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos (hq_pos i) hapos) hba) hapos
    rw [← inv_div, Real.log_inv] at hall
    have : proj q i * (q i / proj q i - 1) = q i - proj q i := by field_simp
    linarith

/-- Existence of a valid decomposition map `IsPolytopeDecomp m A` when $1 \le m$ and
$A \ne \emptyset$. -/
theorem exists_isPolytopeDecomp {d m : ℕ} {A : Finset (Fin d → ℝ)} (hm : 1 ≤ m)
    (hA : A.Nonempty) : ∃ decomp : (Fin d → ℝ) → PMF A, IsPolytopeDecomp m A decomp := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hex : ∀ q : Fin d → ℝ, ∃ p : PMF A,
      q ∈ scaledActionPolytope m A → ∑ M : A, (p M).toReal • M.1 = (m : ℝ) • q := fun q ↦ by
    by_cases hq : q ∈ scaledActionPolytope m A
    · rcases mem_scaledActionPolytope_iff.mp hq with ⟨x, hx, hxeq⟩
      rw [mem_actionConvexHull_iff, A.convexHull_eq] at hx
      rcases hx with ⟨w, hw0, hw1, hwx⟩
      have hd : ProbabilityTheory.IsProbDist (fun M : A ↦ w M.1) :=
        ProbabilityTheory.isProbDist_iff.mpr ⟨fun M ↦ hw0 M.1 M.2, by
          change ∑ M ∈ A.attach, w M.1 = 1; rwa [Finset.sum_attach]⟩
      refine ⟨hd.toPMF, fun _ ↦ ?_⟩; rw [← hxeq, smul_smul, mul_inv_cancel₀ hm0, one_smul]
      simp only [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
      change ∑ M ∈ A.attach, (fun y ↦ w y • y) M.1 = x
      rw [Finset.sum_attach A (fun y ↦ w y • y)]; simpa [Finset.centerMass, hw1] using hwx
    · exact ⟨uniformActionPMF hA, fun h ↦ absurd h hq⟩
  exact ⟨fun q ↦ Classical.choose (hex q), fun q hq ↦ (Classical.choose_spec (hex q)) hq⟩

/-- Existence of a generalized-KL Bregman projection `IsPolytopeKLProj m A`. -/
theorem exists_isPolytopeKLProj {d m : ℕ} {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) :
    ∃ proj : (Fin d → ℝ) → (Fin d → ℝ), IsPolytopeKLProj m A proj := by
  classical
  have hne : (scaledActionPolytope m A).Nonempty := scaledActionPolytope_nonempty hA.nonempty
  have hex : ∀ qt : Fin d → ℝ, ∃ y : Fin d → ℝ, (∀ i, 0 < qt i) →
      y ∈ scaledActionPolytope m A ∧
        ∀ p ∈ scaledActionPolytope m A, genKLDivergence y qt ≤ genKLDivergence p qt := fun qt ↦ by
    by_cases hp : ∀ i, 0 < qt i
    · let f : (Fin d → ℝ) → ℝ := fun p ↦
        ∑ i : Fin d, (p i * Real.log (p i) - p i * Real.log (qt i) - p i + qt i)
      have hc : Continuous f := by unfold f; fun_prop
      obtain ⟨y, hy_mem, hy_min⟩ :=
        (isCompact_scaledActionPolytope A).exists_isMinOn hne hc.continuousOn
      have hfeq : ∀ p ∈ scaledActionPolytope m A, f p = genKLDivergence p qt := fun p hpm ↦ by
        rcases mem_scaledActionPolytope_iff.mp hpm with ⟨x, hx, hxeq⟩
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpi : 0 ≤ p i := by
          rw [← hxeq]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
            (nonneg_of_mem_actionConvexHull hA hx i)
        rcases eq_or_lt_of_le hpi with hz | hgt
        · simp [← hz]
        · rw [Real.log_div hgt.ne' (hp i).ne']; ring
      exact ⟨y, fun _ ↦
        ⟨hy_mem, fun p hpm ↦ by rw [← hfeq y hy_mem, ← hfeq p hpm]; exact hy_min hpm⟩⟩
    · exact ⟨hne.some, fun h ↦ absurd h hp⟩
  exact ⟨fun qt ↦ Classical.choose (hex qt), fun qt hp ↦ (Classical.choose_spec (hex qt)) hp⟩

/-- Recursive iterate $q_t \in \mathcal{P}$ of `CombEXP` (`alg:CombEXP`) after $t$ bandit rounds.
-/
@[nolint defsWithUnderscore]
noncomputable def combExpState (n : ℕ) (γ η : ℝ)
    (decomp : (Fin (4 * n + 1) → ℝ) → PMF (combExpDAGPaths n))
    (proj : (Fin (4 * n + 1) → ℝ) → (Fin (4 * n + 1) → ℝ)) :
    (t : ℕ) → (Fin t → combExpDAGPaths n) → (Fin t → ℝ) → (Fin (4 * n + 1) → ℝ)
  | 0, _, _ => combExpInitCoord n
  | t + 1, hist, rewards =>
      let qPrev := combExpState n γ η decomp proj t
        (fun s ↦ hist s.castSucc) (fun s ↦ rewards s.castSucc)
      let pPrev := decomp ((1 - γ) • qPrev + γ • combExpInitCoord n)
      let rEst := rewardEstimate pPrev (rewards (Fin.last t)) (hist (Fin.last t)).1
      proj (fun i ↦ qPrev i * Real.exp (η * rEst i))

/-- Causal bandit learner implementing Algorithm `CombEXP`. -/
@[nolint defsWithUnderscore]
noncomputable def combExpLearner (n T : ℕ) (γ η : ℝ)
    (decomp : (Fin (4 * n + 1) → ℝ) → PMF (combExpDAGPaths n))
    (proj : (Fin (4 * n + 1) → ℝ) → (Fin (4 * n + 1) → ℝ)) :
    BanditLearner (combExpDAGPaths n) T := fun t hist rewards ↦
  let qt := combExpState n γ η decomp proj t.1 hist rewards
  decomp ((1 - γ) • qt + γ • combExpInitCoord n)

/-- Constant valid reward sequence $R_t = e_0$ assigning reward $1$ solely to the shortcut edge.
-/
@[nolint defsWithUnderscore]
def combExpConstReward (n T : ℕ) : Fin T → Fin (4 * n + 1) → ℝ := fun _ ↦ Pi.single 0 1
theorem combExpConstReward_def (n T : ℕ) :
    combExpConstReward n T = fun _ ↦ Pi.single 0 1 := by
  unfold combExpConstReward; rfl
@[simp] theorem dotProduct_combExpConstReward (n T : ℕ) (t : Fin T) (M : Fin (4 * n + 1) → ℝ) :
    dotProduct (combExpConstReward n T t) M = M 0 := by simp [combExpConstReward_def]

/-- `combExpConstReward n T` is a valid $[0, 1]$-bounded reward sequence on `combExpDAGPaths n`.
-/
theorem isValidRewardSeq_combExpConstReward {n : ℕ} (hn : 1 ≤ n) (T : ℕ) :
    IsValidRewardSeq (combExpDAGPaths n) (combExpConstReward n T) := by
  rw [isValidRewardSeq_iff]; intro t M hM; rw [dotProduct_combExpConstReward]
  have hb := (isCombActionSet_combExpDAGPaths hn).isBinary hM; exact ⟨hb.nonneg 0, hb.le_one 0⟩

/-- Event of trajectories never selecting `combExpShortcutPath n` over horizon $T$. -/
@[nolint defsWithUnderscore]
noncomputable def combExpNoShortcutEvent (n T : ℕ) : Finset (Fin T → combExpDAGPaths n) := by
  classical exact Finset.univ.filter fun ω : Fin T → combExpDAGPaths n ↦
    ∀ t : Fin T, (ω t).1 ≠ combExpShortcutPath n
theorem mem_combExpNoShortcutEvent_iff {n T : ℕ} {ω : Fin T → combExpDAGPaths n} :
    ω ∈ combExpNoShortcutEvent n T ↔ ∀ t : Fin T, (ω t).1 ≠ combExpShortcutPath n := by
  classical simp [combExpNoShortcutEvent]

private theorem sup_combExpConstReward (n T : ℕ) (hA : (combExpDAGPaths n).Nonempty) :
    (combExpDAGPaths n).sup' hA
      (fun Mstar ↦ ∑ t : Fin T, dotProduct (combExpConstReward n T t) Mstar) = (T : ℝ) := by
  refine le_antisymm (Finset.sup'_le _ _ fun M hM ↦ ?_)
    (le_trans (by simp) (Finset.le_sup'
      (f := fun Mstar ↦ ∑ t : Fin T, dotProduct (combExpConstReward n T t) Mstar)
      (combExpShortcutPath_mem n)))
  refine (Finset.sum_le_sum (g := fun _ : Fin T ↦ (1 : ℝ)) fun t _ ↦ ?_).trans_eq (by simp)
  rw [dotProduct_combExpConstReward]
  rcases mem_combExpDAGPaths_iff.mp hM with rfl | ⟨_, rfl⟩ <;> simp

private theorem combExpState_eq_init_of_zero_rewards {n : ℕ} (hn : 1 ≤ n) (γ η : ℝ)
    (decomp : (Fin (4 * n + 1) → ℝ) → PMF (combExpDAGPaths n))
    {proj : (Fin (4 * n + 1) → ℝ) → (Fin (4 * n + 1) → ℝ)}
    (hproj : IsPolytopeKLProj (n + 1) (combExpDAGPaths n) proj) :
    ∀ (t : ℕ) (hist : Fin t → combExpDAGPaths n) (rewards : Fin t → ℝ),
      (∀ s : Fin t, rewards s = 0) →
        combExpState n γ η decomp proj t hist rewards = combExpInitCoord n
  | 0, _, _, _ => rfl
  | t + 1, hist, rewards, hz => by
      simp only [combExpState]
      rw [combExpState_eq_init_of_zero_rewards hn γ η decomp hproj t
        (fun s ↦ hist s.castSucc) (fun s ↦ rewards s.castSucc) (fun s ↦ hz s.castSucc),
        hz (Fin.last t), rewardEstimate_def, zero_smul]
      simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one]
      exact hproj.fixed_of_mem (isCombActionSet_combExpDAGPaths hn)
        (combExpInitCoord_mem_scaledActionPolytope n) (combExpInitCoord_pos hn)

private theorem sum_prod_filter_forall {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    ∀ T : ℕ, (∑ ω ∈ Finset.univ.filter (fun ω : Fin T → α ↦ ∀ t : Fin T, P (ω t)),
      ∏ t : Fin T, f (ω t)) = (∑ a ∈ Finset.univ.filter P, f a) ^ T
  | 0 => by simp
  | T + 1 => by
      let eqv : (α × (Fin T → α)) ≃ (Fin (T + 1) → α) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun ω ↦ (ω 0, Fin.tail ω),
          left_inv := fun p ↦ by ext <;> simp, right_inv := fun ω ↦ Fin.cons_self_tail ω }
      rw [Finset.sum_filter, ← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      have ht : ∀ (a₀ : α) (ω' : Fin T → α),
          (if ∀ t : Fin (T + 1), P (eqv (a₀, ω') t) then
            ∏ t : Fin (T + 1), f (eqv (a₀, ω') t) else 0) = (if P a₀ then f a₀ else 0) *
              (if ∀ t : Fin T, P (ω' t) then ∏ t : Fin T, f (ω' t) else 0) := fun a₀ ω' ↦ by
        simp only [eqv, Equiv.coe_fn_mk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.prod_univ_succ]; split_ifs <;> simp_all
      simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter,
        sum_prod_filter_forall P f T, pow_succ, mul_comm]

private theorem bernoulli_sub_pow_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ T : ℕ, 1 - (T : ℝ) * x ≤ (1 - x) ^ T
  | 0 => by simp
  | T + 1 => by
      have hm := mul_le_mul_of_nonneg_right (bernoulli_sub_pow_ge hx0 hx1 T) (sub_nonneg.mpr hx1)
      rw [← pow_succ] at hm; push_cast
      linarith [mul_nonneg (Nat.cast_nonneg T) (mul_self_nonneg x)]

/-- On any trajectory in `combExpNoShortcutEvent n T`, realized cumulative regret equals $T$. -/
theorem combExp_realizedRegret_eq_horizon {n T : ℕ} (hA : (combExpDAGPaths n).Nonempty)
    {ω : Fin T → combExpDAGPaths n} (hω : ω ∈ combExpNoShortcutEvent n T) :
    (combExpDAGPaths n).sup' hA
        (fun Mstar ↦ ∑ t : Fin T, dotProduct (combExpConstReward n T t) Mstar) -
      ∑ t : Fin T, dotProduct (combExpConstReward n T t) (ω t).1 = (T : ℝ) := by
  have hω' := mem_combExpNoShortcutEvent_iff.mp hω
  have ht : ∑ t : Fin T, dotProduct (combExpConstReward n T t) (ω t).1 = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      rw [dotProduct_combExpConstReward]
      rcases mem_combExpDAGPaths_iff.mp (ω t).2 with hs | ⟨_, hl⟩
      · exact absurd hs (hω' t)
      · rw [← hl, combExpLongPath_zero_coord]
  rw [sup_combExpConstReward n T hA, ht, sub_zero]

/-- Exact probability under `combExpLearner` of `combExpNoShortcutEvent n T`:
$(1 - \frac{1}{2^n + 1})^T$. -/
theorem combExp_noShortcut_prob_eq {n T : ℕ} (hn : 1 ≤ n) (γ η : ℝ)
    {decomp : (Fin (4 * n + 1) → ℝ) → PMF (combExpDAGPaths n)}
    (hdecomp : IsPolytopeDecomp (n + 1) (combExpDAGPaths n) decomp)
    {proj : (Fin (4 * n + 1) → ℝ) → (Fin (4 * n + 1) → ℝ)}
    (hproj : IsPolytopeKLProj (n + 1) (combExpDAGPaths n) proj) :
    (∑ ω ∈ combExpNoShortcutEvent n T,
      (banditTrajectoryPMF (combExpLearner n T γ η decomp proj)
        (combExpConstReward n T) ω).toReal) = (1 - 1 / (2 ^ n + 1 : ℝ)) ^ T := by
  classical
  let p₀ := decomp (combExpInitCoord n)
  have hmix : (1 - γ) • combExpInitCoord n + γ • combExpInitCoord n = combExpInitCoord n := by
    ext i; simp [Pi.smul_apply]; ring
  have ht : ∀ ω ∈ combExpNoShortcutEvent n T,
      (banditTrajectoryPMF (combExpLearner n T γ η decomp proj)
        (combExpConstReward n T) ω).toReal = ∏ t : Fin T, (p₀ (ω t)).toReal := fun ω hω ↦ by
    have hω' := mem_combExpNoShortcutEvent_iff.mp hω
    rw [banditTrajectoryPMF_toReal_apply]; refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hz : ∀ s : Fin t.1,
        dotProduct (combExpConstReward n T ⟨s.1, lt_trans s.2 t.2⟩) (takePrefix t ω s).1 = 0 := by
      intro s; rw [dotProduct_combExpConstReward, takePrefix_apply]
      rcases mem_combExpDAGPaths_iff.mp (ω ⟨s.1, lt_trans s.2 t.2⟩).2 with hs | ⟨_, hl⟩
      · exact absurd hs (hω' ⟨s.1, lt_trans s.2 t.2⟩)
      · rw [← hl, combExpLongPath_zero_coord]
    simp only [banditStepKernel_apply, combExpLearner]
    rw [combExpState_eq_init_of_zero_rewards hn γ η decomp hproj t.1 (takePrefix t ω) _ hz, hmix]
  rw [Finset.sum_congr rfl ht]
  change (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin T → combExpDAGPaths n ↦ ∀ t : Fin T, (ω t).1 ≠ combExpShortcutPath n),
      ∏ t : Fin T, (p₀ (ω t)).toReal) = _
  rw [sum_prod_filter_forall (fun M : combExpDAGPaths n ↦ M.1 ≠ combExpShortcutPath n)
    (fun M ↦ (p₀ M).toReal) T]
  congr 1; let Ms : combExpDAGPaths n := ⟨combExpShortcutPath n, combExpShortcutPath_mem n⟩
  have hf : Finset.univ.filter
      (fun M : combExpDAGPaths n ↦ M.1 ≠ combExpShortcutPath n) = Finset.univ.erase Ms := by
    ext M; simp [Ms, Subtype.ext_iff]
  rw [hf, Finset.sum_erase_eq_sub (Finset.mem_univ Ms), PMF.sum_toReal_eq_one,
    combExp_decomp_shortcut_prob hn (hdecomp (combExpInitCoord n)
      (combExpInitCoord_mem_scaledActionPolytope n))]

/-- Lower bound $1 - \frac{T}{2^n + 1}$ on the probability of `combExpNoShortcutEvent n T`. -/
theorem combExp_noShortcut_prob_ge {n T : ℕ} (hn : 1 ≤ n) (γ η : ℝ)
    {decomp : (Fin (4 * n + 1) → ℝ) → PMF (combExpDAGPaths n)}
    (hdecomp : IsPolytopeDecomp (n + 1) (combExpDAGPaths n) decomp)
    {proj : (Fin (4 * n + 1) → ℝ) → (Fin (4 * n + 1) → ℝ)}
    (hproj : IsPolytopeKLProj (n + 1) (combExpDAGPaths n) proj) :
    1 - (T : ℝ) / (2 ^ n + 1 : ℝ) ≤
      ∑ ω ∈ combExpNoShortcutEvent n T,
        (banditTrajectoryPMF (combExpLearner n T γ η decomp proj)
          (combExpConstReward n T) ω).toReal := by
  rw [combExp_noShortcut_prob_eq hn γ η hdecomp hproj]
  have hx1 : 1 / (2 ^ n + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [one_le_pow₀ (a := (2 : ℝ)) (n := n) (by norm_num)]
  simpa [div_eq_mul_inv] using bernoulli_sub_pow_ge (by positivity) hx1 T

/-- Expected external regret lower bound $\ge T(1 - \frac{T}{2^n + 1})$ for `combExpLearner`
(`appendix.tex:700–701`). -/
theorem combExp_externalRegret_lower_bound {n T : ℕ} (hn : 1 ≤ n) (γ η : ℝ)
    (hA : (combExpDAGPaths n).Nonempty)
    {decomp : (Fin (4 * n + 1) → ℝ) → PMF (combExpDAGPaths n)}
    (hdecomp : IsPolytopeDecomp (n + 1) (combExpDAGPaths n) decomp)
    {proj : (Fin (4 * n + 1) → ℝ) → (Fin (4 * n + 1) → ℝ)}
    (hproj : IsPolytopeKLProj (n + 1) (combExpDAGPaths n) proj) :
    (T : ℝ) * (1 - (T : ℝ) / (2 ^ n + 1 : ℝ)) ≤
      combExternalRegret hA (combExpLearner n T γ η decomp proj) (combExpConstReward n T) := by
  have hR := isValidRewardSeq_combExpConstReward hn T
  rw [combExternalRegret_def, sup_combExpConstReward n T hA]
  let alg := combExpLearner n T γ η decomp proj; let R := combExpConstReward n T
  have hr : (T : ℝ) - ∑ ω : Fin T → combExpDAGPaths n,
        (banditTrajectoryPMF alg R ω).toReal * ∑ t : Fin T, dotProduct (R t) (ω t).1 =
      ∑ ω : Fin T → combExpDAGPaths n, (banditTrajectoryPMF alg R ω).toReal *
        ((T : ℝ) - ∑ t : Fin T, dotProduct (R t) (ω t).1) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hr]; let g : (Fin T → combExpDAGPaths n) → ℝ := fun ω ↦
    (banditTrajectoryPMF alg R ω).toReal * ((T : ℝ) - ∑ t : Fin T, dotProduct (R t) (ω t).1)
  have hs : ∑ ω ∈ combExpNoShortcutEvent n T, g ω ≤ ∑ ω : Fin T → combExpDAGPaths n, g ω :=
    Finset.sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr <|
      (Finset.sum_le_sum fun t _ ↦ hR.le_one t (ω t).2).trans_eq (by simp))
  have heq : ∑ ω ∈ combExpNoShortcutEvent n T, g ω =
      (T : ℝ) * ∑ ω ∈ combExpNoShortcutEvent n T, (banditTrajectoryPMF alg R ω).toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hg := combExp_realizedRegret_eq_horizon hA hω
    rw [sup_combExpConstReward n T hA] at hg; dsimp [g, R]; rw [hg, mul_comm]
  exact (mul_le_mul_of_nonneg_left (combExp_noShortcut_prob_ge hn γ η hdecomp hproj)
    (Nat.cast_nonneg T)).trans (heq.symm.le.trans hs)

/-- Expected swap regret lower bound $\ge T(1 - \frac{T}{2^n + 1})$ for `combExpLearner`. -/
theorem combExp_swapRegret_lower_bound {n T : ℕ} (hn : 1 ≤ n) (γ η : ℝ)
    (hA : (combExpDAGPaths n).Nonempty)
    {decomp : (Fin (4 * n + 1) → ℝ) → PMF (combExpDAGPaths n)}
    (hdecomp : IsPolytopeDecomp (n + 1) (combExpDAGPaths n) decomp)
    {proj : (Fin (4 * n + 1) → ℝ) → (Fin (4 * n + 1) → ℝ)}
    (hproj : IsPolytopeKLProj (n + 1) (combExpDAGPaths n) proj) :
    (T : ℝ) * (1 - (T : ℝ) / (2 ^ n + 1 : ℝ)) ≤
      combSwapRegret hA (combExpLearner n T γ η decomp proj) (combExpConstReward n T) :=
  (combExp_externalRegret_lower_bound hn γ η hA hdecomp hproj).trans
    (combExternalRegret_le_combSwapRegret _ _ _)

/-! ### 2. $m$-Sets, Greedy LMO, Full-Rank Span, and Uniform Co-Occurrence Bound -/

/-- Binary indicator vector $\mathbf{1}_S \in \{0, 1\}^d$ of a subset
$S \subseteq \mathrm{Fin}\,d$. -/
@[nolint defsWithUnderscore]
def mSetIndicator {d : ℕ} (S : Finset (Fin d)) (i : Fin d) : ℝ := if i ∈ S then 1 else 0
theorem mSetIndicator_def {d : ℕ} (S : Finset (Fin d)) :
    mSetIndicator S = fun i ↦ if i ∈ S then 1 else 0 := by
  ext i; unfold mSetIndicator; rfl
@[simp] theorem mSetIndicator_apply {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    mSetIndicator S i = if i ∈ S then 1 else 0 := by
  unfold mSetIndicator; rfl
private theorem mSetIndicator_injective {d : ℕ} : Function.Injective (@mSetIndicator d) := by
  intro S T h; ext i; have hi := congr_fun h i; simp only [mSetIndicator_apply] at hi
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

/-- The $m$-set combinatorial action space $\{M \in \{0, 1\}^d \mid \sum_i M_i = m\}$. -/
@[nolint defsWithUnderscore]
noncomputable def mSetActions (d m : ℕ) : Finset (Fin d → ℝ) := by
  classical exact (Finset.powersetCard m (Finset.univ : Finset (Fin d))).image mSetIndicator
@[simp] theorem mem_mSetActions_iff {d m : ℕ} {M : Fin d → ℝ} :
    M ∈ mSetActions d m ↔ ∃ S : Finset (Fin d), S.card = m ∧ mSetIndicator S = M := by
  classical simp [mSetActions, Finset.mem_powersetCard]

/-- The $m$-set action space has cardinality $\binom{d}{m}$. -/
theorem card_mSetActions (d m : ℕ) : (mSetActions d m).card = Nat.choose d m := by
  classical
  change ((Finset.powersetCard m (Finset.univ : Finset (Fin d))).image mSetIndicator).card = _
  rw [Finset.card_image_of_injective _ mSetIndicator_injective, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- For $1 \le m \le d$, `mSetActions d m` is a uniform combinatorial action set of size $m$. -/
theorem isUniformCombActionSet_mSetActions {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    IsUniformCombActionSet m (mSetActions d m) := by
  rw [isUniformCombActionSet_iff]
  refine ⟨by rw [← Finset.card_pos, card_mSetActions]; exact Nat.choose_pos hmd, hm, hmd,
    fun M hM ↦ ?_⟩
  rcases mem_mSetActions_iff.mp hM with ⟨S, hScard, rfl⟩
  exact ⟨isBinaryVector_iff.mpr fun i ↦ by by_cases h : i ∈ S <;> simp [h],
    by simp [mSetIndicator_apply, hScard]⟩

/-- Explicit greedy linear maximization oracle on `mSetActions d m` selecting the top $m$
coordinates via `Tuple.sort`. -/
@[nolint defsWithUnderscore]
noncomputable def mSetLinearMaxOracle {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    Optimization.LinearMaxOracle d (mSetActions d m : Set (Fin d → ℝ)) where
  maximizer c :=
    mSetIndicator (Finset.univ.map ((Fin.castLEEmb hmd).trans (Tuple.sort (-c ·)).toEmbedding))
  maximizer_mem c := by simp only [Finset.mem_coe, mem_mSetActions_iff]; exact ⟨_, by simp, rfl⟩
  maximizer_spec c x hx := by
    simp only [Finset.mem_coe, mem_mSetActions_iff] at hx; rcases hx with ⟨S, hScard, rfl⟩
    let σ := Tuple.sort (fun i : Fin d ↦ -c i)
    let T : Finset (Fin d) := Finset.univ.map ((Fin.castLEEmb hmd).trans σ.toEmbedding)
    have hTc : T.card = m := by simp [T]
    have hd : ∀ U : Finset (Fin d), dotProduct c (mSetIndicator U) = ∑ i ∈ U, c i := fun U ↦ by
      simp [dotProduct, mSetIndicator_apply]
    change dotProduct c (mSetIndicator S) ≤ dotProduct c (mSetIndicator T); rw [hd S, hd T]
    have ha : Antitone (fun k : Fin d ↦ c (σ k)) :=
      fun _ _ hab ↦ neg_le_neg_iff.mp (Tuple.monotone_sort (-c ·) hab)
    let B := c (σ ⟨m - 1, by omega⟩)
    have hTg : ∀ i ∈ T \ S, B ≤ c i := fun i hi ↦ by
      have hiT := (Finset.mem_sdiff.mp hi).1
      simp only [T, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Fin.castLEEmb_apply, Equiv.toEmbedding_apply] at hiT
      rcases hiT with ⟨k, rfl⟩; have := k.2; exact ha (by simp [Fin.le_iff_val_le_val]; omega)
    have hSl : ∀ j ∈ S \ T, c j ≤ B := fun j hj ↦ by
      have hgm : m ≤ (σ.symm j).1 := by
        by_contra! hlt; exact (Finset.mem_sdiff.mp hj).2 (by
          simp only [T, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
            Fin.castLEEmb_apply, Equiv.toEmbedding_apply]
          exact ⟨⟨(σ.symm j).1, hlt⟩, by simp⟩)
      simpa [σ] using ha (show (⟨m - 1, by omega⟩ : Fin d) ≤ σ.symm j by
        simp [Fin.le_iff_val_le_val]; omega)
    have hcd : (S \ T).card = (T \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S T
      have h2 := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm] at h2; omega
    have hdl : ∑ j ∈ S \ T, c j ≤ ∑ i ∈ T \ S, c i := (Finset.sum_le_sum hSl).trans <|
      (by simp [hcd] : ∑ _ ∈ S \ T, B = ∑ _ ∈ T \ S, B).trans_le (Finset.sum_le_sum hTg)
    have hSs : ∑ i ∈ S, c i = ∑ i ∈ S \ T, c i + ∑ i ∈ S ∩ T, c i := by
      conv_lhs => rw [← Finset.sdiff_union_inter S T]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter S T)
    have hTs : ∑ i ∈ T, c i = ∑ i ∈ T \ S, c i + ∑ i ∈ S ∩ T, c i := by
      conv_lhs => rw [← Finset.sdiff_union_inter T S]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.inter_comm]
    linarith

/-- Whenever $1 \le m < d$ or $m = d = 1$, `mSetActions d m` spans all of $\mathbb{R}^d$. -/
theorem span_mSetActions_eq_top {d m : ℕ} (h : (1 ≤ m ∧ m < d) ∨ (m = 1 ∧ d = 1)) :
    Submodule.span ℝ (mSetActions d m : Set (Fin d → ℝ)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [show x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) ?_
  rcases show m = 1 ∨ (2 ≤ m ∧ m < d) by omega with rfl | ⟨hm2, hmd⟩
  · refine Submodule.subset_span ?_; rw [Finset.mem_coe, mem_mSetActions_iff]
    exact ⟨{i}, by simp, by ext j; simp [mSetIndicator_apply, Pi.single_apply]⟩
  · let W := Submodule.span ℝ (mSetActions d m : Set (Fin d → ℝ))
    have hd : ∀ a b : Fin d, Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) ∈ W := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp
      · have hcr : m - 1 ≤ (Finset.univ \ ({a, b} : Finset (Fin d))).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab]; omega
        obtain ⟨U, hUsub, hUc⟩ := Finset.exists_subset_card_eq hcr
        have haU : a ∉ U := fun ha ↦ by have := hUsub ha; simp at this
        have hbU : b ∉ U := fun hb ↦ by have := hUsub hb; simp at this
        have ham : mSetIndicator (insert a U) ∈ W := Submodule.subset_span
          (by rw [Finset.mem_coe, mem_mSetActions_iff]
              exact ⟨insert a U, by rw [Finset.card_insert_of_notMem haU, hUc]; omega, rfl⟩)
        have hbm : mSetIndicator (insert b U) ∈ W := Submodule.subset_span
          (by rw [Finset.mem_coe, mem_mSetActions_iff]
              exact ⟨insert b U, by rw [Finset.card_insert_of_notMem hbU, hUc]; omega, rfl⟩)
        have hse : mSetIndicator (insert a U) - mSetIndicator (insert b U) =
            Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) := by
          ext j; by_cases hja : j = a
          · subst hja; simp [mSetIndicator_apply, hab, haU]
          · by_cases hjb : j = b
            · subst hjb; simp [mSetIndicator_apply, Ne.symm hab, hbU]
            · simp [mSetIndicator_apply, hja, hjb]
        rw [← hse]; exact Submodule.sub_mem W ham hbm
    obtain ⟨S₀, _, hS₀c⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin d))) (n := m) (by simp; omega)
    have hS₀m : mSetIndicator S₀ ∈ W :=
      Submodule.subset_span (by rw [Finset.mem_coe, mem_mSetActions_iff]; exact ⟨S₀, hS₀c, rfl⟩)
    have hsm : (∑ j ∈ S₀, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) + mSetIndicator S₀ ∈ W :=
      Submodule.add_mem W (Submodule.sum_mem W fun j _ ↦ hd i j) hS₀m
    have hse : (∑ j ∈ S₀, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) +
        mSetIndicator S₀ = (m : ℝ) • Pi.single i (1 : ℝ) := by
      ext k; simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib,
        Finset.sum_const, hS₀c, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.smul_apply,
        smul_eq_mul, mSetIndicator_apply]
      rw [show ∑ x ∈ S₀, (Pi.single x (1 : ℝ) : Fin d → ℝ) k = if k ∈ S₀ then 1 else 0 by
        simp [Pi.single_apply]]; ring
    rw [hse] at hsm; have hm0 : (m : ℝ) ≠ 0 := by positivity
    simpa [smul_smul, hm0] using Submodule.smul_mem W (m : ℝ)⁻¹ hsm

/-- The uniform probability mass function over `mSetActions d m` for $1 \le m \le d$. -/
@[nolint defsWithUnderscore]
noncomputable def mSetUniformPMF {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) : PMF (mSetActions d m) :=
  uniformActionPMF (isUniformCombActionSet_mSetActions hm hmd).nonempty
@[simp] theorem toReal_mSetUniformPMF_apply {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    (M : mSetActions d m) : (mSetUniformPMF hm hmd M).toReal = (Nat.choose d m : ℝ)⁻¹ := by
  rw [mSetUniformPMF, toReal_uniformActionPMF_apply, card_mSetActions]

private theorem sum_mSetActions {d m : ℕ} (g : (Fin d → ℝ) → ℝ) :
    ∑ M : mSetActions d m, g M.1 =
      ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin d)), g (mSetIndicator S) := by
  classical change ∑ M ∈ (mSetActions d m).attach, g M.1 = _; rw [Finset.sum_attach]
  exact Finset.sum_image (fun _ _ _ _ h ↦ mSetIndicator_injective h)
private theorem card_powersetCard_filter_mem_pred {α : Type*} [DecidableEq α] {U : Finset α}
    {k : ℕ} {a : α} (P : Finset α → Prop) [DecidablePred P] (hk : 1 ≤ k) (ha : a ∈ U) :
    ((U.powersetCard k).filter fun S ↦ a ∈ S ∧ P S).card =
      (((U.erase a).powersetCard (k - 1)).filter fun T ↦ P (insert a T)).card := by
  refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    exact ⟨⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
      hS.1.1 (Finset.mem_erase.mp hx).2⟩, by rw [Finset.card_erase_of_mem hS.2.1, hS.1.2]⟩,
      by simpa [Finset.insert_erase hS.2.1] using hS.2.2⟩
  · intro S₁ hS₁ S₂ hS₂ hEq; simp only [Finset.mem_filter] at hS₁ hS₂
    rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, hEq]
  · intro T hT; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have haT : a ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1.1 h)).1 rfl
    refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, true_and]
    exact ⟨⟨Finset.insert_subset ha fun x hx ↦ Finset.mem_of_mem_erase (hT.1.1 hx),
      by rw [Finset.card_insert_of_notMem haT, hT.1.2]; omega⟩, hT.2⟩
private theorem card_powersetCard_filter_mem {α : Type*} [DecidableEq α] {U : Finset α} {k : ℕ}
    {a : α} (hk : 1 ≤ k) (ha : a ∈ U) :
    ((U.powersetCard k).filter fun S ↦ a ∈ S).card = (U.card - 1).choose (k - 1) := by
  simpa [Finset.card_erase_of_mem ha] using card_powersetCard_filter_mem_pred (fun _ ↦ True) hk ha

/-- Diagonal entry $\Sigma(\mu_{\mathrm{unif}})_{i,i} = m / d$ of the uniform $m$-set
co-occurrence matrix. -/
theorem coOccurrenceMatrix_mSetUniformPMF_diag {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) (i : Fin d) :
    coOccurrenceMatrix (mSetUniformPMF hm hmd) i i = (m : ℝ) / (d : ℝ) := by
  have hd1 : 1 ≤ d := hm.trans hmd
  rw [coOccurrenceMatrix_apply]; simp_rw [toReal_mSetUniformPMF_apply, ← Finset.mul_sum]
  rw [sum_mSetActions (fun M ↦ M i * M i)]
  simp_rw [show ∀ S : Finset (Fin d), mSetIndicator S i * mSetIndicator S i =
      if i ∈ S then 1 else 0 from fun S ↦ by by_cases h : i ∈ S <;> simp [h],
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_powersetCard_filter_mem hm (Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin]
  have habs : (d : ℝ) * ((d - 1).choose (m - 1) : ℝ) = (d.choose m : ℝ) * (m : ℝ) := by
    exact_mod_cast (by have h := Nat.add_one_mul_choose_eq (d - 1) (m - 1)
                       rwa [Nat.sub_add_cancel hd1, Nat.sub_add_cancel hm] at h :
      d * (d - 1).choose (m - 1) = d.choose m * m)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hch0 : (d.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmd).ne'
  rw [eq_div_iff hd0]
  calc (d.choose m : ℝ)⁻¹ * ((d - 1).choose (m - 1) : ℝ) * (d : ℝ)
      = (d.choose m : ℝ)⁻¹ * ((d : ℝ) * ((d - 1).choose (m - 1) : ℝ)) := by ring
    _ = (m : ℝ) := by rw [habs, inv_mul_cancel_left₀ hch0]

/-- Off-diagonal entry $\Sigma(\mu_{\mathrm{unif}})_{i,j} = \frac{m(m - 1)}{d(d - 1)}$ of the
uniform $m$-set co-occurrence matrix when $i \ne j$ and $m < d$. -/
theorem coOccurrenceMatrix_mSetUniformPMF_offDiag {d m : ℕ} (hm : 1 ≤ m) (hmd : m < d)
    {i j : Fin d} (hij : i ≠ j) :
    coOccurrenceMatrix (mSetUniformPMF hm hmd.le) i j =
      ((m : ℝ) * ((m : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1)) := by
  have hd2 : 2 ≤ d := by omega
  rw [coOccurrenceMatrix_apply]; simp_rw [toReal_mSetUniformPMF_apply, ← Finset.mul_sum]
  rw [sum_mSetActions (fun M ↦ M i * M j)]
  simp_rw [show ∀ S : Finset (Fin d), mSetIndicator S i * mSetIndicator S j =
      if i ∈ S ∧ j ∈ S then 1 else 0 from fun S ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj],
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  have hch0 : (d.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmd.le).ne'
  by_cases hm1 : m = 1
  · subst hm1
    have hempty : ((Finset.powersetCard 1 (Finset.univ : Finset (Fin d))).filter
        fun S ↦ i ∈ S ∧ j ∈ S) = ∅ := by
      ext S; rw [Finset.mem_filter, Finset.mem_powersetCard]
      simp only [Finset.notMem_empty, iff_false, not_and]; intro hS hi hj
      have h2 := Finset.card_le_card (s := {i, j}) (t := S) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_pair hij, hS.2] at h2; omega
    simp [hempty]
  · have hm2 : 2 ≤ m := by omega
    have hcnt : ((Finset.powersetCard m (Finset.univ : Finset (Fin d))).filter
        fun S ↦ i ∈ S ∧ j ∈ S).card = (d - 2).choose (m - 2) := by
      rw [card_powersetCard_filter_mem_pred (fun S ↦ j ∈ S) hm (Finset.mem_univ i)]
      simp_rw [Finset.mem_insert, hij.symm, false_or]
      rw [card_powersetCard_filter_mem (by omega)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]; rfl
    rw [hcnt]
    have habs1 : (d - 1) * (d - 2).choose (m - 2) = (d - 1).choose (m - 1) * (m - 1) := by
      have h := Nat.add_one_mul_choose_eq (d - 2) (m - 2)
      rwa [show d - 2 + 1 = d - 1 by omega, show m - 2 + 1 = m - 1 by omega] at h
    have habs2 : d * (d - 1).choose (m - 1) = d.choose m * m := by
      have h := Nat.add_one_mul_choose_eq (d - 1) (m - 1)
      rwa [show d - 1 + 1 = d by omega, show m - 1 + 1 = m by omega] at h
    have habs : d * (d - 1) * (d - 2).choose (m - 2) = d.choose m * (m * (m - 1)) := by
      calc d * (d - 1) * (d - 2).choose (m - 2)
          = d * ((d - 1) * (d - 2).choose (m - 2)) := by ring
        _ = (d * (d - 1).choose (m - 1)) * (m - 1) := by rw [habs1]; ring
        _ = d.choose m * (m * (m - 1)) := by rw [habs2]; ring
    have habsR : (d : ℝ) * ((d : ℝ) - 1) * ((d - 2).choose (m - 2) : ℝ) =
        (d.choose m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hc : ((d * (d - 1) * (d - 2).choose (m - 2) : ℕ) : ℝ) =
          ((d.choose m * (m * (m - 1)) : ℕ) : ℝ) := congr_arg Nat.cast habs
      simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_sub (by omega : 1 ≤ m)] using hc
    rw [eq_div_iff (mul_ne_zero hd0 hd1)]
    calc (d.choose m : ℝ)⁻¹ * ((d - 2).choose (m - 2) : ℝ) * ((d : ℝ) * ((d : ℝ) - 1))
        = (d.choose m : ℝ)⁻¹ * ((d : ℝ) * ((d : ℝ) - 1) * ((d - 2).choose (m - 2) : ℝ)) := by ring
      _ = (m : ℝ) * ((m : ℝ) - 1) := by rw [habsR, inv_mul_cancel_left₀ hch0]

/-- Spectral lower bound $\Sigma(\mu_{\mathrm{unif}}) \succeq \frac{1}{d} I_d$ on the uniform
$m$-set co-occurrence matrix when $1 \le m < d$. -/
theorem mSet_coOccurrenceMatrix_dotProduct_ge {d m : ℕ} (hm : 1 ≤ m) (hmd : m < d)
    (x : Fin d → ℝ) :
    ((1 : ℝ) / (d : ℝ)) * dotProduct x x ≤
      dotProduct x (coOccurrenceMatrix (mSetUniformPMF hm hmd.le) *ᵥ x) := by
  let α := (m : ℝ) / (d : ℝ); let β := ((m : ℝ) * ((m : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1))
  have he : ∀ i j : Fin d,
      coOccurrenceMatrix (mSetUniformPMF hm hmd.le) i j = (if i = j then α - β else 0) + β := by
    intro i j; split_ifs with hij
    · subst hij; rw [coOccurrenceMatrix_mSetUniformPMF_diag hm hmd.le i]; ring
    · rw [coOccurrenceMatrix_mSetUniformPMF_offDiag hm hmd hij, zero_add]
  have hq : dotProduct x (coOccurrenceMatrix (mSetUniformPMF hm hmd.le) *ᵥ x) =
      (α - β) * dotProduct x x + β * (∑ i : Fin d, x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, he]
    have hs : ∀ i : Fin d, x i * ∑ j : Fin d, ((if i = j then α - β else 0) + β) * x j =
        (α - β) * (x i * x i) + β * (x i * ∑ j : Fin d, x j) := fun i ↦ by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show ∑ j : Fin d, (if i = j then α - β else 0) * x j = (α - β) * x i by simp [ite_mul]]
      ring
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hq]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmd1 : (m : ℝ) ≤ (d : ℝ) - 1 := by
    have hc : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    push_cast at hc; linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hds : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hbn : 0 ≤ β :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hd0.le hds.le)
  have hc : (1 : ℝ) / (d : ℝ) ≤ α - β := by
    dsimp only [α, β]
    have h1 : (1 : ℝ) / (d : ℝ) = ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1)) := by field_simp
    have h2 : (m : ℝ) / (d : ℝ) - ((m : ℝ) * ((m : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1)) =
        ((m : ℝ) * ((d : ℝ) - (m : ℝ))) / ((d : ℝ) * ((d : ℝ) - 1)) := by field_simp; ring
    rw [h1, h2]; exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hd0 hds).le
  have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  linarith [mul_le_mul_of_nonneg_right hc hxx, mul_nonneg hbn (sq_nonneg (∑ i : Fin d, x i))]

/-! ### 3. Spanning Trees and $k$-Forests (Graphic Matroids) -/

/-- Edge-subset indicator vector in $\mathbb{R}^d$ under edge indexing
`eEquiv : Fin d ≃ G.edgeFinset`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeSetIndicator {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {d : ℕ}
    (eEquiv : Fin d ≃ G.edgeFinset) (F : Finset (Sym2 V)) (i : Fin d) : ℝ :=
  (F : Set (Sym2 V)).indicator 1 (eEquiv i).1
theorem edgeSetIndicator_def {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {d : ℕ}
    (eEquiv : Fin d ≃ G.edgeFinset) (F : Finset (Sym2 V)) :
    edgeSetIndicator eEquiv F = fun i ↦ (F : Set (Sym2 V)).indicator 1 (eEquiv i).1 := by
  ext i; unfold edgeSetIndicator; rfl
@[simp] theorem edgeSetIndicator_apply {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {d : ℕ}
    (eEquiv : Fin d ≃ G.edgeFinset) (F : Finset (Sym2 V)) (i : Fin d) :
    edgeSetIndicator eEquiv F i = (F : Set (Sym2 V)).indicator 1 (eEquiv i).1 := by
  unfold edgeSetIndicator; rfl
private theorem isBinaryVector_edgeSetIndicator {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (eEquiv : Fin d ≃ G.edgeFinset) (F : Finset (Sym2 V)) :
    IsBinaryVector (edgeSetIndicator eEquiv F) := by
  classical rw [isBinaryVector_iff]; intro i
  by_cases h : (eEquiv i).1 ∈ F <;> simp [edgeSetIndicator_apply, Set.indicator, h]
private theorem sum_edgeSetIndicator_of_subset {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (eEquiv : Fin d ≃ G.edgeFinset) {F : Finset (Sym2 V)}
    (hF : F ⊆ G.edgeFinset) : ∑ i : Fin d, edgeSetIndicator eEquiv F i = (F.card : ℝ) := by
  classical
  simp only [edgeSetIndicator_apply]
  rw [Equiv.sum_comp eEquiv (fun e : G.edgeFinset ↦ (F : Set (Sym2 V)).indicator 1 e.1)]
  change ∑ e ∈ G.edgeFinset.attach,
    (fun x : Sym2 V ↦ (F : Set (Sym2 V)).indicator (1 : Sym2 V → ℝ) x) e.1 = _
  rw [Finset.sum_attach G.edgeFinset]
  simp_rw [show ∀ x : Sym2 V, (F : Set (Sym2 V)).indicator (1 : Sym2 V → ℝ) x =
      if x ∈ F then 1 else 0 from fun x ↦ by simp [Set.indicator],
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Spanning-tree combinatorial action set of a finite graph $G$. -/
@[nolint defsWithUnderscore]
noncomputable def spanningTreeActions {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] {d : ℕ}
    (eEquiv : Fin d ≃ G.edgeFinset) : Finset (Fin d → ℝ) := by
  classical exact (G.edgeFinset.powerset.filter fun T' : Finset (Sym2 V) ↦
    G.IsSpanningTree (T' : Set (Sym2 V))).image (edgeSetIndicator eEquiv)
theorem mem_spanningTreeActions_iff {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {d : ℕ}
    (eEquiv : Fin d ≃ G.edgeFinset) {M : Fin d → ℝ} :
    M ∈ spanningTreeActions G eEquiv ↔
      ∃ T' : Finset (Sym2 V), G.IsSpanningTree (T' : Set (Sym2 V)) ∧
        edgeSetIndicator eEquiv T' = M := by
  classical
  simp only [spanningTreeActions, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨T', ⟨_, hT'⟩, hEq⟩ ↦ ⟨T', hT', hEq⟩,
    fun ⟨T', hT', hEq⟩ ↦ ⟨T', ⟨fun _ he ↦ G.mem_edgeFinset.mpr
      ((G.isSpanningTree_iff.mp hT').1 he), hT'⟩, hEq⟩⟩

/-- For any connected graph $G$ on $|V| \ge 2$ vertices, `spanningTreeActions G eEquiv` is a
uniform combinatorial action set of size $|V| - 1$. -/
theorem isUniformCombActionSet_spanningTreeActions {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (eEquiv : Fin d ≃ G.edgeFinset) (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    IsUniformCombActionSet (Fintype.card V - 1) (spanningTreeActions G eEquiv) := by
  rw [isUniformCombActionSet_iff]; have hT₀ := hG.isSpanningTree_kruskalFinset eEquiv
  have hsub₀ : G.kruskalFinset eEquiv ⊆ G.edgeFinset :=
    fun _ he ↦ G.mem_edgeFinset.mpr ((G.isSpanningTree_iff.mp hT₀).1 he)
  have hle_d : Fintype.card V - 1 ≤ d := calc
    Fintype.card V - 1 = (G.kruskalFinset eEquiv).card := hT₀.card_eq.symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub₀
    _ = Fintype.card G.edgeFinset := (Fintype.card_coe _).symm
    _ = d := by simpa using Fintype.card_congr eEquiv.symm
  refine ⟨⟨edgeSetIndicator eEquiv (G.kruskalFinset eEquiv),
    (mem_spanningTreeActions_iff eEquiv).mpr ⟨_, hT₀, rfl⟩⟩, by omega, hle_d, fun M hM ↦ ?_⟩
  rcases (mem_spanningTreeActions_iff eEquiv).mp hM with ⟨T', hT', rfl⟩
  have hsub : T' ⊆ G.edgeFinset :=
    fun _ he ↦ G.mem_edgeFinset.mpr ((G.isSpanningTree_iff.mp hT').1 he)
  exact ⟨isBinaryVector_edgeSetIndicator eEquiv T',
    by rw [sum_edgeSetIndicator_of_subset eEquiv hsub, hT'.card_eq]⟩

/-- Linear maximization oracle on `spanningTreeActions G eEquiv` via Kruskal's algorithm sorting
edges by negated objective weight `-c`. -/
@[nolint defsWithUnderscore]
noncomputable def spanningTreeLinearMaxOracle {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] {d : ℕ} (eEquiv : Fin d ≃ G.edgeFinset) (hG : G.Connected) :
    Optimization.LinearMaxOracle d (spanningTreeActions G eEquiv : Set (Fin d → ℝ)) where
  maximizer c := edgeSetIndicator eEquiv (G.kruskalFinset ((Tuple.sort (-c ·)).trans eEquiv))
  maximizer_mem c := by
    rw [Finset.mem_coe, mem_spanningTreeActions_iff]
    exact ⟨_, hG.isSpanningTree_kruskalFinset _, rfl⟩
  maximizer_spec c x hx := by
    classical
    rw [Finset.mem_coe, mem_spanningTreeActions_iff] at hx
    rcases hx with ⟨T', hT', rfl⟩
    let σ := Tuple.sort (fun i : Fin d ↦ -c i); let τ := σ.trans eEquiv
    let cost : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then -c (eEquiv.symm ⟨e, he⟩) else 0
    have hdot : ∀ U : Finset (Sym2 V), U ⊆ G.edgeFinset →
        dotProduct c (edgeSetIndicator eEquiv U) = -∑ e ∈ U, cost e := fun U hU ↦ by
      simp only [dotProduct, edgeSetIndicator_apply]
      rw [← Equiv.sum_comp eEquiv.symm
        (fun i : Fin d ↦ c i * (U : Set (Sym2 V)).indicator 1 (eEquiv i).1)]
      simp only [Equiv.apply_symm_apply]
      have hterm : ∀ e : G.edgeFinset,
          c (eEquiv.symm e) * (U : Set (Sym2 V)).indicator 1 e.1 =
            if e.1 ∈ U then -cost e.1 else 0 := fun e ↦ by
        have hc : cost e.1 = -c (eEquiv.symm e) := by
          dsimp only [cost]; split_ifs with he
          · rfl
          · exact absurd e.2 he
        by_cases h : e.1 ∈ U
        · simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one, hc, h, neg_neg, ↓reduceIte]
        · simp only [Set.indicator_of_notMem h, mul_zero, h, ↓reduceIte]
      simp_rw [hterm]
      change ∑ e ∈ G.edgeFinset.attach, (fun x : Sym2 V ↦ if x ∈ U then -cost x else 0) e.1 = _
      rw [Finset.sum_attach G.edgeFinset (fun x ↦ if x ∈ U then -cost x else 0),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU,
        Finset.sum_neg_distrib]
    have hmono : Monotone (fun i : Fin d ↦ cost (τ i).1) := fun a b hab ↦ by
      have hv : ∀ i : Fin d, cost (τ i).1 = -c (σ i) := fun i ↦ by
        dsimp only [cost, τ, Equiv.trans_apply]; split_ifs with he
        · simp
        · exact absurd (eEquiv (σ i)).2 he
      change cost (τ a).1 ≤ cost (τ b).1; rw [hv a, hv b]; exact Tuple.monotone_sort (-c ·) hab
    have hTopt := hG.isSpanningTree_kruskalFinset τ
    have hmin := hG.sum_kruskalFinset_le_sum_of_isSpanningTree hmono hT'
    change dotProduct c (edgeSetIndicator eEquiv T') ≤
      dotProduct c (edgeSetIndicator eEquiv (G.kruskalFinset τ))
    rw [hdot T' (fun _ he ↦ G.mem_edgeFinset.mpr ((G.isSpanningTree_iff.mp hT').1 he)),
      hdot _ (fun _ he ↦ G.mem_edgeFinset.mpr ((G.isSpanningTree_iff.mp hTopt).1 he))]
    exact neg_le_neg hmin

/-- The $k$-forest (truncated graphic matroid) combinatorial action set of a graph $G$. -/
@[nolint defsWithUnderscore]
noncomputable def kForestActions {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] {d : ℕ}
    (eEquiv : Fin d ≃ G.edgeFinset) (k : ℕ) : Finset (Fin d → ℝ) := by
  classical exact ((G.edgeFinset.powersetCard k).filter fun F : Finset (Sym2 V) ↦
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic).image (edgeSetIndicator eEquiv)
theorem mem_kForestActions_iff {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {d k : ℕ}
    (eEquiv : Fin d ≃ G.edgeFinset) {M : Fin d → ℝ} :
    M ∈ kForestActions G eEquiv k ↔
      ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ F.card = k ∧
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
        edgeSetIndicator eEquiv F = M := by
  classical
  simp only [kForestActions, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨F, ⟨⟨hs, hc⟩, ha⟩, he⟩ ↦ ⟨F, hs, hc, ha, he⟩,
    fun ⟨F, hs, hc, ha, he⟩ ↦ ⟨F, ⟨⟨hs, hc⟩, ha⟩, he⟩⟩

/-- Whenever $1 \le k$ and `kForestActions G eEquiv k` is nonempty, it forms a uniform
combinatorial action set of size $k$. -/
theorem isUniformCombActionSet_kForestActions {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {d k : ℕ} (eEquiv : Fin d ≃ G.edgeFinset) (hk : 1 ≤ k)
    (hne : (kForestActions G eEquiv k).Nonempty) :
    IsUniformCombActionSet k (kForestActions G eEquiv k) := by
  rw [isUniformCombActionSet_iff]; rcases hne with ⟨M₀, hM₀⟩
  rcases (mem_kForestActions_iff eEquiv).mp hM₀ with ⟨F₀, hsub₀, hcard₀, _, _⟩
  have hkd : k ≤ d := calc
    k = F₀.card := hcard₀.symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub₀
    _ = Fintype.card G.edgeFinset := (Fintype.card_coe _).symm
    _ = d := by simpa using Fintype.card_congr eEquiv.symm
  refine ⟨⟨M₀, hM₀⟩, hk, hkd, fun M hM ↦ ?_⟩
  rcases (mem_kForestActions_iff eEquiv).mp hM with ⟨F, hsub, hcard, _, rfl⟩
  exact ⟨isBinaryVector_edgeSetIndicator eEquiv F,
    by rw [sum_edgeSetIndicator_of_subset eEquiv hsub, hcard]⟩

section

private noncomputable def kForestIndepMatroid {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) : IndepMatroid (Sym2 V) := by
  classical
  exact IndepMatroid.ofFinset (G.edgeFinset : Set (Sym2 V))
    (fun F ↦ F ⊆ G.edgeFinset ∧ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
      F.card ≤ k)
    ⟨Finset.empty_subset _, by simp, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1,
      hJ.2.1.anti (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hIJ)),
      (Finset.card_le_card hIJ).trans hJ.2.2⟩)
    (fun I J hI hJ hIJ ↦ by
      have hGI : G.graphicMatroid.Indep (I : Set (Sym2 V)) :=
        (G.graphicMatroid_indep_iff).mpr ⟨fun _ hx ↦ G.mem_edgeFinset.mp (hI.1 hx), hI.2.1⟩
      have hGJ : G.graphicMatroid.Indep (J : Set (Sym2 V)) :=
        (G.graphicMatroid_indep_iff).mpr ⟨fun _ hx ↦ G.mem_edgeFinset.mp (hJ.1 hx), hJ.2.1⟩
      obtain ⟨e, heJ, heI, hGins⟩ := hGI.augment_finset hGJ hIJ
      rw [G.graphicMatroid_indep_iff] at hGins
      refine ⟨e, heJ, heI, Finset.insert_subset (hJ.1 heJ) hI.1, ?_, ?_⟩
      · simpa only [Finset.coe_insert] using hGins.2
      · rw [Finset.card_insert_of_notMem heI]; have := hJ.2.2; omega)
    (fun _ hI _ he ↦ Finset.mem_coe.mpr (hI.1 he))

private theorem kForestIndepMatroid_indep_finset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) (F : Finset (Sym2 V)) :
    (kForestIndepMatroid G k).matroid.Indep (F : Set (Sym2 V)) ↔
      F ⊆ G.edgeFinset ∧ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
        F.card ≤ k := by
  classical
  rw [IndepMatroid.matroid_indep_iff]; exact IndepMatroid.ofFinset_indep ..

private theorem kForestMatroid_isBase_of_card_eq {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] {k : ℕ} {F : Finset (Sym2 V)} (hsub : F ⊆ G.edgeFinset)
    (hacyc : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) (hcard : F.card = k) :
    (kForestIndepMatroid G k).matroid.IsBase (F : Set (Sym2 V)) := by
  classical
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨(kForestIndepMatroid_indep_finset G k F).mpr ⟨hsub, hacyc, hcard.le⟩, fun J hJ hFJ ↦ ?_⟩
  have hJE : J ⊆ (G.edgeFinset : Set (Sym2 V)) := by
    simpa [kForestIndepMatroid, IndepMatroid.matroid_E] using hJ.subset_ground
  let Jfin : Finset (Sym2 V) := (G.edgeFinset.finite_toSet.subset hJE).toFinset
  have hJcoe : (Jfin : Set (Sym2 V)) = J := Set.Finite.coe_toFinset _
  have hJfin : (kForestIndepMatroid G k).matroid.Indep (Jfin : Set (Sym2 V)) := by rwa [hJcoe]
  have hJcard : Jfin.card ≤ k := ((kForestIndepMatroid_indep_finset G k Jfin).mp hJfin).2.2
  have hFJ' : F ⊆ Jfin := Finset.coe_subset.mp (hJcoe.symm ▸ hFJ)
  rw [← hJcoe, Finset.coe_subset, Finset.eq_of_subset_of_card_le hFJ' (by omega)]

end

/-- Linear maximization oracle on `kForestActions G eEquiv k` via greedy optimization over the
$k$-truncated graphic matroid of $G$. -/
@[nolint defsWithUnderscore]
noncomputable def kForestLinearMaxOracle {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {d k : ℕ} (eEquiv : Fin d ≃ G.edgeFinset) (hne : (kForestActions G eEquiv k).Nonempty) :
    Optimization.LinearMaxOracle d (kForestActions G eEquiv k : Set (Fin d → ℝ)) where
  maximizer c := edgeSetIndicator eEquiv
    ((kForestIndepMatroid G k).matroid.greedyFinsetOn G.edgeFinset
      ((Tuple.sort (-c ·)).trans eEquiv))
  maximizer_mem c := by
    classical
    let M := (kForestIndepMatroid G k).matroid
    let τ := (Tuple.sort (fun i : Fin d ↦ -c i)).trans eEquiv
    let B := M.greedyFinsetOn G.edgeFinset τ
    have hE : M.E ⊆ (G.edgeFinset : Set (Sym2 V)) := by
      simp [M, kForestIndepMatroid, IndepMatroid.matroid_E]
    have hBbase : M.IsBase (B : Set (Sym2 V)) := M.isBase_greedyFinsetOn hE τ
    have hBind : M.Indep (B : Set (Sym2 V)) := hBbase.indep
    obtain ⟨hBsub, hBacyc, hBcard_le⟩ := (kForestIndepMatroid_indep_finset G k B).mp hBind
    have hBcard : B.card = k := by
      rcases hne with ⟨M₀, hM₀⟩
      rcases (mem_kForestActions_iff eEquiv).mp hM₀ with ⟨F₀, hF₀sub, hF₀card, hF₀acyc, _⟩
      by_contra hne_card
      have hlt : B.card < F₀.card := by omega
      have hF₀ind : M.Indep (F₀ : Set (Sym2 V)) :=
        (kForestIndepMatroid_indep_finset G k F₀).mpr ⟨hF₀sub, hF₀acyc, hF₀card.le⟩
      obtain ⟨e, _, heB, hins⟩ := hBind.augment_finset hF₀ind hlt
      have hmax := M.isBase_iff_maximal_indep.mp hBbase
      exact heB (Finset.mem_coe.mp
        (hmax.mem_of_prop_insert (by simpa [Finset.coe_insert] using hins)))
    rw [Finset.mem_coe, mem_kForestActions_iff]
    exact ⟨B, hBsub, hBcard, hBacyc, rfl⟩
  maximizer_spec c x hx := by
    classical
    rw [Finset.mem_coe, mem_kForestActions_iff] at hx
    rcases hx with ⟨F, hFsub, hFcard, hFacyc, rfl⟩
    let M := (kForestIndepMatroid G k).matroid
    let σ := Tuple.sort (fun i : Fin d ↦ -c i); let τ := σ.trans eEquiv
    let w : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then c (eEquiv.symm ⟨e, he⟩) else 0
    have hdot : ∀ U : Finset (Sym2 V), U ⊆ G.edgeFinset →
        dotProduct c (edgeSetIndicator eEquiv U) = ∑ e ∈ U, w e := fun U hU ↦ by
      simp only [dotProduct, edgeSetIndicator_apply]
      rw [← Equiv.sum_comp eEquiv.symm
        (fun i : Fin d ↦ c i * (U : Set (Sym2 V)).indicator 1 (eEquiv i).1)]
      simp only [Equiv.apply_symm_apply]
      have hterm : ∀ e : G.edgeFinset,
          c (eEquiv.symm e) * (U : Set (Sym2 V)).indicator 1 e.1 =
            if e.1 ∈ U then w e.1 else 0 := fun e ↦ by
        have hw : w e.1 = c (eEquiv.symm e) := by
          dsimp only [w]; split_ifs with he
          · rfl
          · exact absurd e.2 he
        by_cases h : e.1 ∈ U
        · simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one, hw, h, ↓reduceIte]
        · simp only [Set.indicator_of_notMem h, mul_zero, h, ↓reduceIte]
      simp_rw [hterm]
      change ∑ e ∈ G.edgeFinset.attach, (fun x : Sym2 V ↦ if x ∈ U then w x else 0) e.1 = _
      rw [Finset.sum_attach G.edgeFinset (fun x ↦ if x ∈ U then w x else 0),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU]
    have hanti : Antitone (fun i : Fin d ↦ w (τ i).1) := fun a b hab ↦ by
      have hv : ∀ i : Fin d, w (τ i).1 = c (σ i) := fun i ↦ by
        dsimp only [w, τ, Equiv.trans_apply]; split_ifs with he
        · simp
        · exact absurd (eEquiv (σ i)).2 he
      change w (τ b).1 ≤ w (τ a).1; rw [hv a, hv b]
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (-c ·) hab)
    have hE : M.E ⊆ (G.edgeFinset : Set (Sym2 V)) := by
      simp [M, kForestIndepMatroid, IndepMatroid.matroid_E]
    have hmax := Matroid.sum_le_sum_greedyFinsetOn_of_isBase hE hanti
      (kForestMatroid_isBase_of_card_eq G hFsub hFacyc hFcard)
    change dotProduct c (edgeSetIndicator eEquiv F) ≤
      dotProduct c (edgeSetIndicator eEquiv (M.greedyFinsetOn G.edgeFinset τ))
    rw [hdot F hFsub, hdot _ (M.greedyFinsetOn_subset G.edgeFinset τ)]
    exact hmax

/-! ### 4. Permutations and Truncated Permutations -/

/-- Flattened binary incidence vector in $\mathbb{R}^{k n}$ of a $k$-truncated permutation
$\sigma : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$. -/
@[nolint defsWithUnderscore]
def truncatedPermVector {k n : ℕ} (σ : Fin k ↪ Fin n) (idx : Fin (k * n)) : ℝ :=
  Optimization.assignmentMatrix σ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
theorem truncatedPermVector_def {k n : ℕ} (σ : Fin k ↪ Fin n) :
    truncatedPermVector σ = fun idx ↦
      Optimization.assignmentMatrix σ (finProdFinEquiv.symm idx).1
        (finProdFinEquiv.symm idx).2 := by
  ext idx; unfold truncatedPermVector; rfl
@[simp] theorem truncatedPermVector_apply {k n : ℕ} (σ : Fin k ↪ Fin n) (idx : Fin (k * n)) :
    truncatedPermVector σ idx =
      Optimization.assignmentMatrix σ (finProdFinEquiv.symm idx).1
        (finProdFinEquiv.symm idx).2 := by
  unfold truncatedPermVector; rfl
private theorem truncatedPermVector_injective {k n : ℕ} :
    Function.Injective (@truncatedPermVector k n) := by
  intro σ τ hEq; ext i; have h := congr_fun hEq (finProdFinEquiv (i, σ i))
  simp only [truncatedPermVector_apply, Equiv.symm_apply_apply,
    Optimization.assignmentMatrix_self] at h
  rw [Optimization.assignmentMatrix_apply] at h; split_ifs at h with hτ
  · exact congr_arg Fin.val hτ.symm
  · norm_num at h

/-- Action set of all $k$-truncated permutations of $n$ items in $\mathbb{R}^{k n}$. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedPermActions (k n : ℕ) : Finset (Fin (k * n) → ℝ) := by
  classical exact Finset.univ.image truncatedPermVector
@[simp] theorem mem_truncatedPermActions_iff {k n : ℕ} {M : Fin (k * n) → ℝ} :
    M ∈ truncatedPermActions k n ↔ ∃ σ : Fin k ↪ Fin n, truncatedPermVector σ = M := by
  classical simp [truncatedPermActions]

/-- Action set of all permutations (perfect bipartite matchings in $K_{n,n}$) in
$\mathbb{R}^{n^2}$. -/
@[nolint defsWithUnderscore]
noncomputable def permActions (n : ℕ) : Finset (Fin (n * n) → ℝ) := truncatedPermActions n n
theorem permActions_def (n : ℕ) : permActions n = truncatedPermActions n n := by
  unfold permActions; rfl

/-- `truncatedPermActions k n` has cardinality $n! / (n - k)!$ (`Nat.descFactorial n k`). -/
theorem card_truncatedPermActions (k n : ℕ) :
    (truncatedPermActions k n).card = Nat.descFactorial n k := by
  classical change (Finset.univ.image (@truncatedPermVector k n)).card = _
  rw [Finset.card_image_of_injective _ truncatedPermVector_injective, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- `permActions n` has cardinality $n!$. -/
theorem card_permActions (n : ℕ) : (permActions n).card = Nat.factorial n := by
  rw [permActions_def, card_truncatedPermActions, Nat.descFactorial_self]

/-- For $1 \le k \le n$, `truncatedPermActions k n` is a uniform combinatorial action set of size
$k$. -/
theorem isUniformCombActionSet_truncatedPermActions {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsUniformCombActionSet k (truncatedPermActions k n) := by
  rw [isUniformCombActionSet_iff]
  refine ⟨⟨truncatedPermVector (Fin.castLEEmb hkn), mem_truncatedPermActions_iff.mpr ⟨_, rfl⟩⟩,
    hk, Nat.le_mul_of_pos_right k (by omega), fun M hM ↦ ?_⟩
  rcases mem_truncatedPermActions_iff.mp hM with ⟨σ, rfl⟩
  refine ⟨isBinaryVector_iff.mpr fun _ ↦
    (Optimization.isFullAssignment_assignmentMatrix σ).zero_or_one _ _, ?_⟩
  simp only [truncatedPermVector_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin k × Fin n ↦ Optimization.assignmentMatrix σ p.1 p.2), Fintype.sum_prod_type]
  simp

/-- For $1 \le n$, `permActions n` is a uniform combinatorial action set of size $n$. -/
theorem isUniformCombActionSet_permActions {n : ℕ} (hn : 1 ≤ n) :
    IsUniformCombActionSet n (permActions n) :=
  isUniformCombActionSet_truncatedPermActions hn le_rfl

/-- Linear maximization oracle on `truncatedPermActions k n` via bipartite assignment
optimization. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedPermLinearMaxOracle {k n : ℕ} (hkn : k ≤ n) :
    Optimization.LinearMaxOracle (k * n) (truncatedPermActions k n : Set (Fin (k * n) → ℝ)) where
  maximizer c := truncatedPermVector (Classical.choose
    (Optimization.exists_isMaxOn_fullAssignment_weight
      (fun i j ↦ c (finProdFinEquiv (i, j))) (by simpa using hkn)))
  maximizer_mem c := by rw [Finset.mem_coe, mem_truncatedPermActions_iff]; exact ⟨_, rfl⟩
  maximizer_spec c x hx := by
    rw [Finset.mem_coe, mem_truncatedPermActions_iff] at hx; rcases hx with ⟨τ, rfl⟩
    let w : Fin k → Fin n → ℝ := fun i j ↦ c (finProdFinEquiv (i, j))
    have hspec := (Classical.choose_spec
      (Optimization.exists_isMaxOn_fullAssignment_weight w (by simpa using hkn))).2
      (Optimization.assignmentMatrix τ) (Optimization.isFullAssignment_assignmentMatrix τ)
    have hdot : ∀ π : Fin k ↪ Fin n, dotProduct c (truncatedPermVector π) =
        ∑ i : Fin k, ∑ j : Fin n, Optimization.assignmentMatrix π i j * w i j := fun π ↦ by
      simp only [dotProduct, truncatedPermVector_apply]
      rw [← Equiv.sum_comp finProdFinEquiv]; simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    change dotProduct c (truncatedPermVector τ) ≤ dotProduct c _
    rw [hdot τ, hdot _]; exact hspec

/-- Linear maximization oracle on `permActions n`. -/
@[nolint defsWithUnderscore]
noncomputable def permLinearMaxOracle (n : ℕ) :
    Optimization.LinearMaxOracle (n * n) (permActions n : Set (Fin (n * n) → ℝ)) :=
  truncatedPermLinearMaxOracle le_rfl

end Papers.arxiv_2602_02087
