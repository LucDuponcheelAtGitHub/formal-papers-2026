module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_09222.HypergraphMatchingLP

/-!
# Logarithmic Chvátal–Gomory Closure Bound for Uniform Hypergraph Matching

This module completes the formalization of Chvátal–Gomory rank bounds for the unweighted
maximum matching problem on `k`-uniform hypergraphs (`TauCeti.UniformHypergraph k V`):

- **Logarithmic Chvátal–Gomory closure containment and integrality gap**:
  two-round merging of disjoint clique subsets (`valid_union_clique_iteratedCGClosure_two`),
  binary-tree hitting-set rank bound (`valid_clique_iteratedCGClosure_of_isHittingSet`),
  `iteratedCGClosure_subset_cliqueLP`, and `hypergraph_matching_cgClosure_integrality_gap`
  showing that `2 * Nat.clog 2 k ≤ 2 + 2 * Real.logb 2 k` rounds of the Chvátal–Gomory closure
  reduce the integrality gap of `matchingLPRelaxation G` to at most `(k + 1) / 2`.
- **Concrete non-vacuity and separation witness**:
  exact LP optimum `3 / 2`, matching number `1`, and Chvátal–Gomory separation of the all-`1/2`
  vector on the triangle graph `TauCeti.UniformHypergraph.complete 2 (Fin 3)`.

## Main declarations

- `Papers.«arxiv-2607.09222».valid_union_clique_iteratedCGClosure_two`,
  `Papers.«arxiv-2607.09222».valid_clique_iteratedCGClosure_of_isHittingSet`,
  `Papers.«arxiv-2607.09222».two_mul_clog_le_two_add_two_mul_logb`,
  `Papers.«arxiv-2607.09222».iteratedCGClosure_subset_cliqueLP`,
  `Papers.«arxiv-2607.09222».hypergraph_matching_cgClosure_integrality_gap`,
  `Papers.«arxiv-2607.09222».sSup_sum_iteratedCGClosure_le`
- `Papers.«arxiv-2607.09222».triangleHypergraph`,
  `Papers.«arxiv-2607.09222».matchingNumber_triangleHypergraph`,
  `Papers.«arxiv-2607.09222».halfVecTriangle`,
  `Papers.«arxiv-2607.09222».halfVecTriangle_mem_matchingLPRelaxation`,
  `Papers.«arxiv-2607.09222».sSup_sum_matchingLPRelaxation_triangle`,
  `Papers.«arxiv-2607.09222».sum_le_one_of_mem_elemCGClosure_triangle`,
  `Papers.«arxiv-2607.09222».halfVecTriangle_notMem_iteratedCGClosure`,
  `Papers.«arxiv-2607.09222».sSup_sum_iteratedCGClosure_triangle`

## Source correspondence

Formalizes Section 4 (`main/hypergraph_matching.tex`, lines 29–56)
and Theorem 2 (`main/introduction.tex`, lines 96–98,
`arXiv:2607.09222v1`):

- Two-round disjoint clique merging and `2 ⌈log₂ r⌉ ≤ 2 + 2 log₂ r` hitting-set rank bound
  (`hypergraph_matching.tex`, lines 29–55): `valid_union_clique_iteratedCGClosure_two`,
  `valid_clique_iteratedCGClosure_of_isHittingSet`, `two_mul_clog_le_two_add_two_mul_logb`.
- Main hypergraph matching closure theorem (Theorem 2, `introduction.tex` line 96,
  `hypergraph_matching.tex` line 18): `iteratedCGClosure_subset_cliqueLP`,
  `hypergraph_matching_cgClosure_integrality_gap`, `sSup_sum_iteratedCGClosure_le`.
-/

public section

namespace Papers.arxiv_2607_09222

open TauCeti

/-! ### Pairwise disjoint clique merging and hitting-set rank bound -/

section CliqueMerging

variable {k : ℕ} {V : Type*}

/-- **Two-round disjoint clique merging.** If `P₀ ⊆ matchingLPRelaxation G` satisfies the clique
inequalities `x(K₁) ≤ 1` and `x(K₂) ≤ 1` for two disjoint subsets `K₁, K₂ ⊆ K` of an
intersecting family `K`, then `x(K₁ ∪ K₂) ≤ 1` is valid on the second Chvátal–Gomory closure
`iteratedCGClosure 2 P₀`. -/
theorem valid_union_clique_iteratedCGClosure_two {G : UniformHypergraph k V}
    {P₀ : Set (G.edges → ℝ)} (hP₀ : P₀ ⊆ matchingLPRelaxation G)
    {K K₁ K₂ : Finset (Finset V)} (hK : IsIntersectingFamily G K)
    (hK₁ : K₁ ⊆ K) (hK₂ : K₂ ⊆ K)
    (hdisj : Disjoint (K₁ : Set (Finset V)) (K₂ : Set (Finset V)))
    (h1 : ∀ y ∈ P₀, (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K₁} y e) ≤ 1)
    (h2 : ∀ y ∈ P₀, (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K₂} y e) ≤ 1) :
    ∀ x ∈ iteratedCGClosure 2 P₀,
      (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ (K₁ : Set (Finset V)) ∪ K₂} x e) ≤ 1 := by
  classical
  by_cases hK₁_empty : K₁ = ∅
  · subst hK₁_empty
    intro x hx
    simpa using h2 x (iteratedCGClosure_subset hx)
  by_cases hK₂_empty : K₂ = ∅
  · subst hK₂_empty
    intro x hx
    simpa using h1 x (iteratedCGClosure_subset hx)
  have hK₁_pos : 0 < K₁.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK₁_empty)
  have hK₂_pos : 0 < K₂.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK₂_empty)
  have hdisj' : ∀ e, ¬ (e ∈ K₁ ∧ e ∈ K₂) := fun e ⟨he₁, he₂⟩ ↦
    Set.disjoint_left.mp hdisj he₁ he₂
  let E₁ : Finset G.edges := Finset.univ.filter fun e : G.edges ↦ e.1 ∈ K₁
  let E₂ : Finset G.edges := Finset.univ.filter fun e : G.edges ↦ e.1 ∈ K₂
  have hE₁_card : E₁.card = K₁.card := by
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    exact ⟨⟨e, hK.1 (hK₁ he)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hE₂_card : E₂.card = K₂.card := by
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    exact ⟨⟨e, hK.1 (hK₂ he)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hsum_E₁ (y : G.edges → ℝ) :
      ∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K₁} y e = ∑ e ∈ E₁, y e := by
    have hterm (e : G.edges) :
        Set.indicator {e : G.edges | e.1 ∈ K₁} y e = if e ∈ E₁ then y e else 0 := by
      by_cases he : e.1 ∈ K₁ <;> simp [E₁, he]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_E₂ (y : G.edges → ℝ) :
      ∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K₂} y e = ∑ e ∈ E₂, y e := by
    have hterm (e : G.edges) :
        Set.indicator {e : G.edges | e.1 ∈ K₂} y e = if e ∈ E₂ then y e else 0 := by
      by_cases he : e.1 ∈ K₂ <;> simp [E₂, he]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hround1 : ∀ x ∈ elemCGClosure P₀, ∀ e₁ ∈ E₁, x e₁ + ∑ e ∈ E₂, x e ≤ 1 := by
    intro x hx e₁ he₁
    have he₁_K₁ : e₁.1 ∈ K₁ := (Finset.mem_filter.mp he₁).2
    let c : G.edges → ℤ := fun e ↦ if e = e₁ ∨ e.1 ∈ K₂ then 1 else 0
    have hcdot (y : G.edges → ℝ) :
        (fun e : G.edges ↦ (c e : ℝ)) ⬝ᵥ y = y e₁ + ∑ e ∈ E₂, y e := by
      have he₁_not_E₂ : e₁ ∉ E₂ := fun hmem ↦
        hdisj' e₁.1 ⟨he₁_K₁, (Finset.mem_filter.mp hmem).2⟩
      have hterm (e : G.edges) :
          (c e : ℝ) * y e = (if e = e₁ then y e else 0) + (if e ∈ E₂ then y e else 0) := by
        by_cases h1e : e = e₁ <;> by_cases h2e : e.1 ∈ K₂
        · exact False.elim (hdisj' e.1 ⟨h1e ▸ he₁_K₁, h2e⟩)
        · subst h1e; simp [c, E₂, h2e]
        · simp [c, E₂, h1e, h2e]
        · simp [c, E₂, h1e, h2e]
      simp only [dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_ite_mem, Finset.univ_inter]
    let β : ℝ := 1 + ((K₂.card : ℝ) - 1) / (K₂.card : ℝ)
    have hvalid : ∀ y ∈ P₀, (fun e : G.edges ↦ (c e : ℝ)) ⬝ᵥ y ≤ β := by
      intro y hy
      have hy_lp := mem_matchingLPRelaxation_iff.mp (hP₀ hy)
      have hpair (e₂ : G.edges) (he₂ : e₂ ∈ E₂) : y e₁ + y e₂ ≤ 1 := by
        have he₂_K₂ : e₂.1 ∈ K₂ := (Finset.mem_filter.mp he₂).2
        have hne : e₁ ≠ e₂ := fun heq ↦ hdisj' e₁.1 ⟨he₁_K₁, heq ▸ he₂_K₂⟩
        obtain ⟨v, hv₁, hv₂⟩ := hK.exists_mem_inter (hK₁ he₁_K₁) (hK₂ he₂_K₂)
        have hsum_le :
            Set.indicator {e : G.edges | v ∈ e.1} y e₁ +
              Set.indicator {e : G.edges | v ∈ e.1} y e₂ ≤
              ∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} y e :=
          Finset.add_le_sum (f := fun e : G.edges ↦ Set.indicator {e' : G.edges | v ∈ e'.1} y e)
            (fun e _ ↦ Set.indicator_nonneg (fun _ _ ↦ hy_lp.1 e) _)
            (Finset.mem_univ e₁) (Finset.mem_univ e₂) hne
        have h1v : Set.indicator {e : G.edges | v ∈ e.1} y e₁ = y e₁ := by simp [hv₁]
        have h2v : Set.indicator {e : G.edges | v ∈ e.1} y e₂ = y e₂ := by simp [hv₂]
        linarith [hy_lp.2 v]
      have havg : (K₂.card : ℝ) * y e₁ + ∑ e ∈ E₂, y e ≤ (K₂.card : ℝ) := by
        calc
          (K₂.card : ℝ) * y e₁ + ∑ e ∈ E₂, y e
            = ∑ e ∈ E₂, (y e₁ + y e) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE₂_card]
          _ ≤ ∑ _e ∈ E₂, (1 : ℝ) := Finset.sum_le_sum fun e he ↦ hpair e he
          _ = (K₂.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hE₂_card]
      have hk₂_pos_r : (0 : ℝ) < (K₂.card : ℝ) := by exact_mod_cast hK₂_pos
      have hk₂_ge : (1 : ℝ) ≤ (K₂.card : ℝ) := by exact_mod_cast hK₂_pos
      have hdiv1 : y e₁ + (1 / (K₂.card : ℝ)) * ∑ e ∈ E₂, y e ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ (K₂.card : ℝ)⁻¹)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hk₂_pos_r.ne', one_mul, ← one_div] at hmul
        exact hmul
      have hsum_le1 : ∑ e ∈ E₂, y e ≤ 1 := hsum_E₂ y ▸ h2 y hy
      have hfrac_nonneg : 0 ≤ ((K₂.card : ℝ) - 1) / (K₂.card : ℝ) := by positivity
      have hdiv2 : ((K₂.card : ℝ) - 1) / (K₂.card : ℝ) * ∑ e ∈ E₂, y e ≤
          ((K₂.card : ℝ) - 1) / (K₂.card : ℝ) :=
        mul_le_of_le_one_right hfrac_nonneg hsum_le1
      have hcomb : y e₁ + (1 / (K₂.card : ℝ) + ((K₂.card : ℝ) - 1) / (K₂.card : ℝ)) *
          ∑ e ∈ E₂, y e ≤ β := by
        linarith
      have hcoeff : 1 / (K₂.card : ℝ) + ((K₂.card : ℝ) - 1) / (K₂.card : ℝ) = 1 := by
        field_simp [hk₂_pos_r.ne']
        ring
      rw [hcoeff, one_mul] at hcomb
      exact (hcdot y).symm ▸ hcomb
    have hfloor : ⌊β⌋ = 1 := by
      rw [Int.floor_eq_iff]
      have hk₂_pos_r : (0 : ℝ) < (K₂.card : ℝ) := by exact_mod_cast hK₂_pos
      have hk₂_ge : (1 : ℝ) ≤ (K₂.card : ℝ) := by exact_mod_cast hK₂_pos
      have hfrac_nonneg : 0 ≤ ((K₂.card : ℝ) - 1) / (K₂.card : ℝ) := by positivity
      have hfrac_lt : ((K₂.card : ℝ) - 1) / (K₂.card : ℝ) < 1 := by
        rw [div_lt_one hk₂_pos_r]
        linarith
      refine ⟨?_, ?_⟩ <;> dsimp only [β] <;> norm_num <;> linarith
    have hx_cut := (mem_elemCGClosure_iff.mp hx).2 c β hvalid
    rw [hcdot x, hfloor, Int.cast_one] at hx_cut
    exact hx_cut
  intro x hx
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedCGClosure_add, iteratedCGClosure_one,
    iteratedCGClosure_one] at hx
  let c : G.edges → ℤ := fun e ↦ if e.1 ∈ K₁ ∨ e.1 ∈ K₂ then 1 else 0
  have hcdot (y : G.edges → ℝ) :
      (fun e : G.edges ↦ (c e : ℝ)) ⬝ᵥ y =
        ∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ (K₁ : Set (Finset V)) ∪ K₂} y e := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1e : e.1 ∈ K₁ <;> by_cases h2e : e.1 ∈ K₂ <;> simp [c, h1e, h2e]
  let β : ℝ := 1 + (K₁.card : ℝ) / ((K₁.card : ℝ) + 1)
  have hvalid₂ : ∀ y ∈ elemCGClosure P₀, (fun e : G.edges ↦ (c e : ℝ)) ⬝ᵥ y ≤ β := by
    intro y hy
    have hy_nonneg : ∀ e : G.edges, 0 ≤ y e :=
      (mem_matchingLPRelaxation_iff.mp (hP₀ (elemCGClosure_subset hy))).1
    have hE₁_nonneg : 0 ≤ ∑ e ∈ E₁, y e := Finset.sum_nonneg fun e _ ↦ hy_nonneg e
    have hE₁_le1 : ∑ e ∈ E₁, y e ≤ 1 := hsum_E₁ y ▸ h1 y (elemCGClosure_subset hy)
    have havg1 : (∑ e ∈ E₁, y e) + (K₁.card : ℝ) * ∑ e ∈ E₂, y e ≤ (K₁.card : ℝ) := by
      calc
        (∑ e ∈ E₁, y e) + (K₁.card : ℝ) * ∑ e ∈ E₂, y e
          = ∑ e ∈ E₁, (y e + ∑ e' ∈ E₂, y e') := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE₁_card]
        _ ≤ ∑ _e ∈ E₁, (1 : ℝ) := Finset.sum_le_sum fun e he ↦ hround1 y hy e he
        _ = (K₁.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hE₁_card]
    have hk₁_pos_r : (0 : ℝ) < (K₁.card : ℝ) := by exact_mod_cast hK₁_pos
    have hdiv : (1 / (K₁.card : ℝ)) * (∑ e ∈ E₁, y e) + ∑ e ∈ E₂, y e ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left havg1 (by positivity : 0 ≤ (K₁.card : ℝ)⁻¹)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hk₁_pos_r.ne', one_mul, ← one_div] at hmul
      exact hmul
    have hscaled : (K₁.card : ℝ) / ((K₁.card : ℝ) + 1) * ∑ e ∈ E₁, y e ≤
        (K₁.card : ℝ) / ((K₁.card : ℝ) + 1) :=
      mul_le_of_le_one_right (by positivity) hE₁_le1
    have hcoeff_ge : 1 ≤ (K₁.card : ℝ) / ((K₁.card : ℝ) + 1) + 1 / (K₁.card : ℝ) := by
      have hk1p : (0 : ℝ) < (K₁.card : ℝ) + 1 := by positivity
      rw [← sub_nonneg]
      have hid : (K₁.card : ℝ) / ((K₁.card : ℝ) + 1) + 1 / (K₁.card : ℝ) - 1 =
          1 / (((K₁.card : ℝ) + 1) * (K₁.card : ℝ)) := by
        field_simp [hk₁_pos_r.ne', hk1p.ne']
        ring
      rw [hid]
      positivity
    have hsum_disj : ∑ e : G.edges,
        Set.indicator {e : G.edges | e.1 ∈ (K₁ : Set (Finset V)) ∪ K₂} y e =
        ∑ e ∈ E₁, y e + ∑ e ∈ E₂, y e := by
      have hterm (e : G.edges) :
          Set.indicator {e : G.edges | e.1 ∈ (K₁ : Set (Finset V)) ∪ K₂} y e =
            (if e ∈ E₁ then y e else 0) + (if e ∈ E₂ then y e else 0) := by
        by_cases h1e : e.1 ∈ K₁ <;> by_cases h2e : e.1 ∈ K₂
        · exact False.elim (hdisj' e.1 ⟨h1e, h2e⟩)
        · simp [E₁, E₂, h1e, h2e]
        · simp [E₁, E₂, h1e, h2e]
        · simp [E₁, E₂, h1e, h2e]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hcdot y, hsum_disj]
    nlinarith
  have hfloor : ⌊β⌋ = 1 := by
    rw [Int.floor_eq_iff]
    have hk₁_pos_r : (0 : ℝ) < (K₁.card : ℝ) := by exact_mod_cast hK₁_pos
    have hfrac_nonneg : 0 ≤ (K₁.card : ℝ) / ((K₁.card : ℝ) + 1) := by positivity
    have hfrac_lt : (K₁.card : ℝ) / ((K₁.card : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    refine ⟨?_, ?_⟩ <;> dsimp only [β] <;> norm_num <;> linarith
  have hx_cut := (mem_elemCGClosure_iff.mp hx).2 c β hvalid₂
  rw [hcdot x, hfloor, Int.cast_one] at hx_cut
  exact hx_cut

private lemma valid_biUnion_clique_iteratedCGClosure [DecidableEq V] {G : UniformHypergraph k V}
    {K : Finset (Finset V)} (hK : IsIntersectingFamily G K) :
    ∀ (s : ℕ) (n : ℕ), n ≤ 2 ^ s → ∀ {P₀ : Set (G.edges → ℝ)},
      P₀ ⊆ matchingLPRelaxation G → ∀ (f : Fin n → Finset (Finset V)),
      (∀ i, f i ⊆ K) →
      (Pairwise fun i j ↦ Disjoint (f i : Set (Finset V)) (f j : Set (Finset V))) →
      (∀ y ∈ P₀, ∀ i, (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ f i} y e) ≤ 1) →
      ∀ x ∈ iteratedCGClosure (2 * s) P₀,
      (∑ e : G.edges, Set.indicator
        {e : G.edges | e.1 ∈ ((Finset.univ : Finset (Fin n)).biUnion f : Finset (Finset V))} x e) ≤
        1 := by
  intro s
  induction s with
  | zero =>
    intro n hn P₀ hP₀ f _hf_sub _hf_disj hf_valid x hx
    rw [pow_zero] at hn
    rw [mul_zero, iteratedCGClosure_zero] at hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · have hbi : (Finset.univ : Finset (Fin 0)).biUnion f = ∅ := by simp
      rw [hbi]
      simp
    · have hbi : (Finset.univ : Finset (Fin 1)).biUnion f = f 0 := by
        ext e
        simp
      rw [hbi]
      exact hf_valid x hx 0
  | succ s ih =>
    intro n hn P₀ hP₀ f hf_sub hf_disj hf_valid x hx
    let n₁ : ℕ := min n (2 ^ s)
    let n₂ : ℕ := n - n₁
    have hn₁_le : n₁ ≤ 2 ^ s := min_le_right n (2 ^ s)
    have hn₂_le : n₂ ≤ 2 ^ s := by
      have : n ≤ 2 ^ s + 2 ^ s := by simpa [pow_succ, mul_two] using hn
      omega
    have hn_eq : n₁ + n₂ = n := Nat.add_sub_cancel' (min_le_left n (2 ^ s))
    let f₁ : Fin n₁ → Finset (Finset V) := fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (min_le_left _ _)⟩
    let f₂ : Fin n₂ → Finset (Finset V) := fun i ↦ f ⟨n₁ + i.1, by omega⟩
    let K₁ : Finset (Finset V) := (Finset.univ : Finset (Fin n₁)).biUnion f₁
    let K₂ : Finset (Finset V) := (Finset.univ : Finset (Fin n₂)).biUnion f₂
    have hK₁_sub : K₁ ⊆ K := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact hf_sub _ hi
    have hK₂_sub : K₂ ⊆ K := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact hf_sub _ hi
    have hdisj₁₂ : Disjoint (K₁ : Set (Finset V)) (K₂ : Set (Finset V)) := by
      rw [Set.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp he₁ with ⟨i, _, hi⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨j, _, hj⟩
      have hj_lt : n₁ + j.1 < n := by omega
      have hi_lt : i.1 < n := lt_of_lt_of_le i.2 (min_le_left _ _)
      have hne : (⟨i.1, hi_lt⟩ : Fin n) ≠ ⟨n₁ + j.1, hj_lt⟩ := by
        intro h
        have hv : i.1 = n₁ + j.1 := congrArg Fin.val h
        have hi_n1 : i.1 < n₁ := i.2
        omega
      exact Set.disjoint_left.mp (hf_disj hne) hi hj
    have ih₁ : ∀ y ∈ iteratedCGClosure (2 * s) P₀,
        (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K₁} y e) ≤ 1 := by
      intro y hy
      exact ih n₁ hn₁_le hP₀ f₁ (fun i ↦ hf_sub _)
        (fun i j hij ↦ hf_disj fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun z hz i ↦ hf_valid z hz _) y hy
    have ih₂ : ∀ y ∈ iteratedCGClosure (2 * s) P₀,
        (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K₂} y e) ≤ 1 := by
      intro y hy
      exact ih n₂ hn₂_le hP₀ f₂ (fun i ↦ hf_sub _)
        (fun i j hij ↦ hf_disj fun h ↦ hij (Fin.ext (by
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega)))
        (fun z hz i ↦ hf_valid z hz _) y hy
    have hx' : x ∈ iteratedCGClosure 2 (iteratedCGClosure (2 * s) P₀) := by
      rw [← iteratedCGClosure_add, show 2 + 2 * s = 2 * (s + 1) by ring]
      exact hx
    have hres := valid_union_clique_iteratedCGClosure_two
      (iteratedCGClosure_subset.trans hP₀) hK hK₁_sub hK₂_sub hdisj₁₂ ih₁ ih₂ x hx'
    have hset : ((Finset.univ : Finset (Fin n)).biUnion f : Set (Finset V)) =
        (K₁ : Set (Finset V)) ∪ K₂ := by
      ext e
      simp only [K₁, K₂, f₁, f₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Set.mem_union]
      constructor
      · rintro ⟨⟨m, hm⟩, hfm⟩
        by_cases hmn₁ : m < n₁
        · exact Or.inl ⟨⟨m, hmn₁⟩, hfm⟩
        · exact Or.inr ⟨⟨m - n₁, by omega⟩, by
            simpa [Nat.add_sub_cancel' (not_lt.mp hmn₁)] using hfm⟩
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact ⟨⟨i.1, lt_of_lt_of_le i.2 (min_le_left _ _)⟩, hi⟩
        · exact ⟨⟨n₁ + j.1, by omega⟩, hj⟩
    have hind :
        {e : G.edges |
          e.1 ∈ ((Finset.univ : Finset (Fin n)).biUnion f : Finset (Finset V))} =
        {e : G.edges | e.1 ∈ (K₁ : Set (Finset V)) ∪ K₂} := by
      ext e
      simp [← hset]
    rw [hind]
    exact hres

/-- **Hitting-set Chvátal rank bound.** If `K` is an intersecting family of `G` admitting a
hitting set `S` with `S.card ≤ r`, then `x(K) ≤ 1` is valid on
`iteratedCGClosure (2 * Nat.clog 2 r) (matchingLPRelaxation G)`. -/
theorem valid_clique_iteratedCGClosure_of_isHittingSet {G : UniformHypergraph k V}
    {K : Finset (Finset V)} {S : Finset V} {r : ℕ}
    (hK : IsIntersectingFamily G K) (hS : IsHittingSet K S) (hr : S.card ≤ r) :
    ∀ x ∈ iteratedCGClosure (2 * Nat.clog 2 r) (matchingLPRelaxation G),
      (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K} x e) ≤ 1 := by
  classical
  let eS : S ≃ Fin S.card := S.equivFin
  let f : Fin S.card → Finset (Finset V) := fun i ↦
    K.filter fun e ↦ (eS.symm i).1 ∈ e ∧ ∀ j : Fin S.card, (eS.symm j).1 ∈ e → i ≤ j
  have hf_sub (i : Fin S.card) : f i ⊆ K := Finset.filter_subset _ _
  have hf_disj : Pairwise fun i j ↦ Disjoint (f i : Set (Finset V)) (f j : Set (Finset V)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact hij (le_antisymm (hi'.2 j hj'.1) (hj'.2 i hi'.1))
  have hf_valid (y : G.edges → ℝ) (hy : y ∈ matchingLPRelaxation G) (i : Fin S.card) :
      (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ f i} y e) ≤ 1 := by
    have hy_lp := mem_matchingLPRelaxation_iff.mp hy
    have hle : (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ f i} y e) ≤
        ∑ e : G.edges, Set.indicator {e : G.edges | (eS.symm i).1 ∈ e.1} y e := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hmem : e.1 ∈ f i
      · have hv : (eS.symm i).1 ∈ e.1 := (Finset.mem_filter.mp hmem).2.1
        simp [hmem, hv]
      · have hnn : 0 ≤ Set.indicator {e' : G.edges | (eS.symm i).1 ∈ e'.1} y e :=
          Set.indicator_nonneg (fun _ _ ↦ hy_lp.1 e) _
        simpa [hmem] using hnn
    exact hle.trans (hy_lp.2 (eS.symm i).1)
  have hbi_eq : (Finset.univ : Finset (Fin S.card)).biUnion f = K := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hf_sub i hi, fun he ↦ ?_⟩
    obtain ⟨v, hve, hvS⟩ := hS e he
    let J : Finset (Fin S.card) := Finset.univ.filter fun j : Fin S.card ↦ (eS.symm j).1 ∈ e
    have hJne : J.Nonempty := ⟨eS ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩
    let i₀ := J.min' hJne
    have hi₀ : i₀ ∈ J := Finset.min'_mem J hJne
    refine ⟨i₀, Finset.mem_filter.mpr ⟨he, (Finset.mem_filter.mp hi₀).2, fun j hj ↦ ?_⟩⟩
    exact Finset.min'_le J j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hn : S.card ≤ 2 ^ Nat.clog 2 r := hr.trans (Nat.le_pow_clog Nat.one_lt_two r)
  intro x hx
  have hres := valid_biUnion_clique_iteratedCGClosure hK (Nat.clog 2 r) S.card hn
    Set.Subset.rfl f hf_sub hf_disj hf_valid x hx
  rwa [hbi_eq] at hres

/-- Upper bound `2 * Nat.clog 2 r ≤ 2 + 2 * Real.logb 2 r` for every `1 ≤ r`. -/
theorem two_mul_clog_le_two_add_two_mul_logb {r : ℕ} (hr : 1 ≤ r) :
    ((2 * Nat.clog 2 r : ℕ) : ℝ) ≤ 2 + 2 * Real.logb 2 r := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · simp
  · have hpos : 0 < Nat.clog 2 r := Nat.clog_pos Nat.one_lt_two hr2
    have hpow : 2 ^ (Nat.clog 2 r).pred < r :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (Nat.pred_lt hpos.ne')
    have hpow_r : (2 : ℝ) ^ ((Nat.clog 2 r - 1 : ℕ) : ℝ) < (r : ℝ) := by
      have : ((2 ^ (Nat.clog 2 r).pred : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hpow
      simpa [Nat.pred_eq_sub_one, Real.rpow_natCast] using this
    have hlog : ((Nat.clog 2 r - 1 : ℕ) : ℝ) < Real.logb 2 r :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hr)).mpr hpow_r
    have hcast : ((Nat.clog 2 r - 1 : ℕ) : ℝ) = (Nat.clog 2 r : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hcast] at hlog
    push_cast
    linarith

end CliqueMerging

/-! ### Logarithmic Chvátal–Gomory closure bound for hypergraph matching -/

section MainTheorem

variable {k : ℕ} {V : Type*}

/-- In any `k`-uniform hypergraph, `2 * Nat.clog 2 k` rounds of Chvátal–Gomory closure on
`matchingLPRelaxation G` are contained in the clique-strengthened relaxation `cliqueLP G`. -/
theorem iteratedCGClosure_subset_cliqueLP (G : UniformHypergraph k V) :
    iteratedCGClosure (2 * Nat.clog 2 k) (matchingLPRelaxation G) ⊆ cliqueLP G := by
  intro x hx
  rw [mem_cliqueLP_iff]
  refine ⟨iteratedCGClosure_subset hx, fun K hK ↦ ?_⟩
  obtain ⟨S, hS, hScard⟩ := hK.exists_isHittingSet_card_le
  exact valid_clique_iteratedCGClosure_of_isHittingSet hK hS hScard x hx

/-- **Logarithmic Chvátal–Gomory closure integrality gap bound for `k`-uniform hypergraph
matching.** For every `k`-uniform hypergraph `G` (`1 ≤ k`), `2 * Nat.clog 2 k` rounds of the
Chvátal–Gomory closure (with `2 * Nat.clog 2 k ≤ 2 + 2 * Real.logb 2 k`) suffice to ensure that
every feasible point satisfies `∑ e, x e ≤ ((k : ℝ) + 1) / 2 * matchingNumber G`. -/
theorem hypergraph_matching_cgClosure_integrality_gap (hk : 1 ≤ k) (G : UniformHypergraph k V) :
    ((2 * Nat.clog 2 k : ℕ) : ℝ) ≤ 2 + 2 * Real.logb 2 k ∧
      ∀ x ∈ iteratedCGClosure (2 * Nat.clog 2 k) (matchingLPRelaxation G),
        ∑ e : G.edges, x e ≤ ((k : ℝ) + 1) / 2 * (matchingNumber G : ℝ) :=
  ⟨two_mul_clog_le_two_add_two_mul_logb hk, fun _ hx ↦
    sum_le_matchingNumber_of_mem_cliqueLP hk (iteratedCGClosure_subset_cliqueLP G hx)⟩

/-- Supremum integrality-gap formulation: for `1 ≤ k`, the optimal value of `∑ e, x e` over
`iteratedCGClosure (2 * Nat.clog 2 k) (matchingLPRelaxation G)` is at most `(k + 1) / 2` times
the integer-hull optimum. -/
theorem sSup_sum_iteratedCGClosure_le (hk : 1 ≤ k) (G : UniformHypergraph k V) :
    sSup ((fun x : G.edges → ℝ ↦ ∑ e, x e) ''
        iteratedCGClosure (2 * Nat.clog 2 k) (matchingLPRelaxation G)) ≤
      ((k : ℝ) + 1) / 2 *
        sSup ((fun x : G.edges → ℝ ↦ ∑ e, x e) '' integerHull (matchingLPRelaxation G)) := by
  rw [sSup_sum_integerHull_eq_matchingNumber hk G]
  have hzero : (0 : G.edges → ℝ) ∈
      iteratedCGClosure (2 * Nat.clog 2 k) (matchingLPRelaxation G) :=
    integerHull_subset_iteratedCGClosure (2 * Nat.clog 2 k) (convex_matchingLPRelaxation G)
      (inter_intPoints_subset_integerHull _ ⟨zero_mem_matchingLPRelaxation G, zero_mem_intPoints⟩)
  refine csSup_le ⟨_, ⟨0, hzero, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hypergraph_matching_cgClosure_integrality_gap hk G).2 x hx

end MainTheorem

/-! ### Non-vacuity and separation witness on the triangle graph $K_3$ -/

section Witnesses

/-- The complete `2`-uniform hypergraph (triangle graph $K_3$) on `Fin 3`. -/
def triangleHypergraph : UniformHypergraph 2 (Fin 3) :=
  UniformHypergraph.complete 2 (Fin 3)

private lemma edges_triangleHypergraph :
    triangleHypergraph.edges = {{0, 1}, {0, 2}, {1, 2}} := by
  ext e
  rw [triangleHypergraph, UniformHypergraph.mem_edges_complete]
  revert e
  decide

/-- The matching number of the triangle graph $K_3$ is `1`. -/
theorem matchingNumber_triangleHypergraph : matchingNumber triangleHypergraph = 1 := by
  refine le_antisymm ?_ ?_
  · rw [matchingNumber_le_iff]
    intro M hM
    rw [UniformHypergraph.isMatching_iff] at hM
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    have h1 := UniformHypergraph.mem_edges_complete.mp (hM.1 he₁)
    have h2 := UniformHypergraph.mem_edges_complete.mp (hM.1 he₂)
    by_contra hne
    have hdisj := hM.2 he₁ he₂ hne
    dsimp only [Function.onFun, id] at hdisj
    have hcard : (e₁ ∪ e₂).card ≤ Fintype.card (Fin 3) :=
      Finset.card_le_univ (e₁ ∪ e₂)
    rw [Finset.card_union_of_disjoint hdisj, h1, h2, Fintype.card_fin] at hcard
    omega
  · have hmem : ({0, 1} : Finset (Fin 3)) ∈ triangleHypergraph.edges := by
      rw [edges_triangleHypergraph]
      simp
    have hmatch : triangleHypergraph.IsMatching {{0, 1}} :=
      isMatching_singleton_iff.mpr hmem
    simpa using card_le_matchingNumber_of_isMatching hmatch

/-- The half-integral vector `fun _ ↦ 1 / 2` on the edges of $K_3$. -/
noncomputable def halfVecTriangle : triangleHypergraph.edges → ℝ := fun _ ↦ 1 / 2

/-- `halfVecTriangle` is feasible for the standard matching LP relaxation of $K_3$. -/
theorem halfVecTriangle_mem_matchingLPRelaxation :
    halfVecTriangle ∈ matchingLPRelaxation triangleHypergraph := by
  rw [mem_matchingLPRelaxation_iff]
  refine ⟨fun _ ↦ by dsimp [halfVecTriangle]; norm_num, fun v ↦ ?_⟩
  have hsum : ∑ e : triangleHypergraph.edges,
      Set.indicator {e : triangleHypergraph.edges | v ∈ e.1} halfVecTriangle e =
      (1 / 2 : ℝ) * (Finset.univ.filter fun e : triangleHypergraph.edges ↦ v ∈ e.1).card := by
    have hterm (e : triangleHypergraph.edges) :
        Set.indicator {e : triangleHypergraph.edges | v ∈ e.1} halfVecTriangle e =
          if v ∈ e.1 then (1 / 2 : ℝ) else 0 := by
      by_cases hv : v ∈ e.1 <;> simp [halfVecTriangle, hv]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdeg : (Finset.univ.filter fun e : triangleHypergraph.edges ↦ v ∈ e.1).card = 2 := by
    have hbi : Finset.univ.filter (fun e : triangleHypergraph.edges ↦ v ∈ e.1) =
        (triangleHypergraph.edges.attach.filter fun e ↦ v ∈ e.1) := by
      ext e
      simp
    have hcard_eq : (triangleHypergraph.edges.attach.filter fun e ↦ v ∈ e.1).card =
        (triangleHypergraph.edges.filter fun e ↦ v ∈ e).card := by
      refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at he ⊢
        exact ⟨e.2, he⟩
      · simp only [Finset.mem_filter] at he
        exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he.2⟩, rfl⟩
    rw [hbi, hcard_eq, edges_triangleHypergraph]
    fin_cases v <;> decide
  rw [hsum, hdeg]
  norm_num

private lemma sum_triangle_le_three_halves {y : triangleHypergraph.edges → ℝ}
    (hy : y ∈ matchingLPRelaxation triangleHypergraph) :
    ∑ e : triangleHypergraph.edges, y e ≤ 3 / 2 := by
  have hy_deg := (mem_matchingLPRelaxation_iff.mp hy).2
  have hsum_v : ∑ v : Fin 3,
      ∑ e : triangleHypergraph.edges, Set.indicator {e : triangleHypergraph.edges | v ∈ e.1} y e ≤
      3 := by
    calc
      ∑ v : Fin 3, ∑ e : triangleHypergraph.edges,
          Set.indicator {e : triangleHypergraph.edges | v ∈ e.1} y e
        ≤ ∑ _v : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hy_deg v
      _ = 3 := by simp
  have hswap : ∑ v : Fin 3, ∑ e : triangleHypergraph.edges,
      Set.indicator {e : triangleHypergraph.edges | v ∈ e.1} y e =
      2 * ∑ e : triangleHypergraph.edges, y e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hterm (v : Fin 3) :
        Set.indicator {e' : triangleHypergraph.edges | v ∈ e'.1} y e =
          if v ∈ e.1 then y e else 0 := by
      by_cases hv : v ∈ e.1 <;> simp [hv]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      triangleHypergraph.edge_card e.1 e.2]
    norm_num
  linarith

/-- Every edge in `triangleHypergraph.edges` has cardinality `2`, and summing vertex constraints
over `Fin 3` bounds `∑ e, x e` by `3 / 2`, so the standard LP optimum on $K_3$ is `3 / 2`. -/
theorem sSup_sum_matchingLPRelaxation_triangle :
    sSup ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
        matchingLPRelaxation triangleHypergraph) = 3 / 2 := by
  have hsum_half : ∑ e : triangleHypergraph.edges, halfVecTriangle e = 3 / 2 := by
    have hcard : triangleHypergraph.edges.card = 3 := by
      rw [edges_triangleHypergraph]
      decide
    simp only [halfVecTriangle, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard,
      nsmul_eq_mul]
    norm_num
  have hbdd : BddAbove ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
      matchingLPRelaxation triangleHypergraph) :=
    bddAbove_sum_matchingLPRelaxation (by norm_num) triangleHypergraph
  refine le_antisymm (csSup_le ⟨_, ⟨_, halfVecTriangle_mem_matchingLPRelaxation, rfl⟩⟩ ?_)
    (hsum_half ▸ le_csSup hbdd ⟨_, halfVecTriangle_mem_matchingLPRelaxation, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact sum_triangle_le_three_halves hx

/-- On $K_3$, the elementary Chvátal–Gomory closure already cuts `∑ e, x e` down to `1`. -/
theorem sum_le_one_of_mem_elemCGClosure_triangle {x : triangleHypergraph.edges → ℝ}
    (hx : x ∈ elemCGClosure (matchingLPRelaxation triangleHypergraph)) :
    ∑ e : triangleHypergraph.edges, x e ≤ 1 := by
  have hvalid : ∀ y ∈ matchingLPRelaxation triangleHypergraph,
      (fun _ : triangleHypergraph.edges ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ y ≤ (3 / 2 : ℝ) := by
    intro y hy
    have hdot : (fun _ : triangleHypergraph.edges ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ y =
        ∑ e : triangleHypergraph.edges, y e := by
      simp [dotProduct]
    rw [hdot]
    exact sum_triangle_le_three_halves hy
  have hcut := (mem_elemCGClosure_iff.mp hx).2 (fun _ ↦ 1) (3 / 2) hvalid
  have hfloor : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdot : (fun _ : triangleHypergraph.edges ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ x =
      ∑ e : triangleHypergraph.edges, x e := by
    simp [dotProduct]
  rw [hdot, hfloor, Int.cast_one] at hcut
  exact hcut

/-- `halfVecTriangle` is separated by `iteratedCGClosure (2 * Nat.clog 2 2)`. -/
theorem halfVecTriangle_notMem_iteratedCGClosure :
    halfVecTriangle ∉
      iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph) := by
  intro hx
  have hle : iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph) ⊆
      elemCGClosure (matchingLPRelaxation triangleHypergraph) := by
    rw [show 2 * Nat.clog 2 2 = 2 from by decide, ← iteratedCGClosure_one]
    exact iteratedCGClosure_antitone _ (by norm_num)
  have hsum_le := sum_le_one_of_mem_elemCGClosure_triangle (hle hx)
  have hcard : triangleHypergraph.edges.card = 3 := by
    rw [edges_triangleHypergraph]
    decide
  have hsum_eq : ∑ e : triangleHypergraph.edges, halfVecTriangle e = 3 / 2 := by
    simp only [halfVecTriangle, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard,
      nsmul_eq_mul]
    norm_num
  linarith

/-- On $K_3$, the `iteratedCGClosure (2 * Nat.clog 2 2)` relaxation achieves the exact integer
matching optimum `1 ≤ ((2 : ℝ) + 1) / 2 * 1`. -/
theorem sSup_sum_iteratedCGClosure_triangle :
    sSup ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
        iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph)) = 1 ∧
      sSup ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
          iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph)) ≤
        ((2 : ℝ) + 1) / 2 * (matchingNumber triangleHypergraph : ℝ) := by
  have hle_one : sSup ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
      iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph)) ≤ 1 := by
    have hzero : (0 : triangleHypergraph.edges → ℝ) ∈
        iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph) :=
      integerHull_subset_iteratedCGClosure _ (convex_matchingLPRelaxation triangleHypergraph)
        (inter_intPoints_subset_integerHull _
          ⟨zero_mem_matchingLPRelaxation triangleHypergraph, zero_mem_intPoints⟩)
    refine csSup_le ⟨_, ⟨0, hzero, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hsub : iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph) ⊆
        elemCGClosure (matchingLPRelaxation triangleHypergraph) := by
      rw [show 2 * Nat.clog 2 2 = 2 from by decide, ← iteratedCGClosure_one]
      exact iteratedCGClosure_antitone _ (by norm_num)
    exact sum_le_one_of_mem_elemCGClosure_triangle (hsub hx)
  have hge_one : 1 ≤ sSup ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
      iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph)) := by
    obtain ⟨x₀, hx₀, hx₀_sum⟩ := exists_mem_integerHull_sum_eq_matchingNumber triangleHypergraph
    rw [matchingNumber_triangleHypergraph, Nat.cast_one] at hx₀_sum
    have hx₀_cg := integerHull_subset_iteratedCGClosure (2 * Nat.clog 2 2)
      (convex_matchingLPRelaxation triangleHypergraph) hx₀
    have hbdd : BddAbove ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
        iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph)) :=
      (bddAbove_sum_matchingLPRelaxation (by norm_num) triangleHypergraph).mono
        (Set.image_mono iteratedCGClosure_subset)
    exact hx₀_sum ▸ le_csSup hbdd ⟨x₀, hx₀_cg, rfl⟩
  have heq : sSup ((fun x : triangleHypergraph.edges → ℝ ↦ ∑ e, x e) ''
      iteratedCGClosure (2 * Nat.clog 2 2) (matchingLPRelaxation triangleHypergraph)) = 1 :=
    le_antisymm hle_one hge_one
  refine ⟨heq, ?_⟩
  rw [heq, matchingNumber_triangleHypergraph, Nat.cast_one]
  norm_num

end Witnesses

end Papers.arxiv_2607_09222
