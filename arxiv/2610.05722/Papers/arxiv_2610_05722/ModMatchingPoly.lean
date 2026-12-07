module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.HeilmannLieb
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Modified Matching Polynomial and Vertex-Deletion Derivative Identities

Formalization of the modified matching polynomial $M_G(x)$ and its vertex-deletion derivative
identities from Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number
of spanning forests of regular graphs* (`arXiv:2610.05722`), Section 2.

## Main declarations

- `Papers.«arxiv-2610.05722».modMatchingPolynomial`,
  `Papers.«arxiv-2610.05722».modMatchingPoly`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly`,
  `Papers.«arxiv-2610.05722».matchingPoly_eval_eq_div_sqrt_two`,
  `Papers.«arxiv-2610.05722».modMatchingPolynomial_isEmpty`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_isEmpty`,
  `Papers.«arxiv-2610.05722».modMatchingPolynomial_card_one`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_card_one`,
  `Papers.«arxiv-2610.05722».modMatchingPolynomial_eq_of_iso`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_eq_of_iso`,
  `Papers.«arxiv-2610.05722».coeff_modMatchingPolynomial`,
  `Papers.«arxiv-2610.05722».modMatchingPolynomial_natDegree`,
  `Papers.«arxiv-2610.05722».modMatchingPolynomial_monic`,
  `Papers.«arxiv-2610.05722».tendsto_modMatchingPoly_div_pow_atTop`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_eq_X_mul_induce_sub_sum_neighbors`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_eq_sum_edgeMatchings`.
- `Papers.«arxiv-2610.05722».derivative_matchingPoly`,
  `Papers.«arxiv-2610.05722».derivative_modMatchingPolynomial`,
  `Papers.«arxiv-2610.05722».hasDerivAt_modMatchingPoly`.
- `Papers.«arxiv-2610.05722».matchingPoly_top_fin_three`,
  `Papers.«arxiv-2610.05722».modMatchingPolynomial_top_fin_three`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_top_fin_three`,
  `Papers.«arxiv-2610.05722».derivative_modMatchingPolynomial_top_fin_three`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`):
lines 194–197 (`modMatchingPolynomial`, `modMatchingPoly`,
`modMatchingPoly_eq_sum_edgeMatchings`), lines 1044–1060 (`derivative_matchingPoly`,
`derivative_modMatchingPolynomial`, `hasDerivAt_modMatchingPoly`).
-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### 1. Modified Matching Polynomial `M_G(x)` -/

section ModMatchingPoly

variable {V W : Type*}

/-- The edge-weighted matching polynomial
`M_G(X) = ∑_{k = 0}^{⌊|V|/2⌋} (-2)^k m_k(G) X^{|V| - 2k}` in `ℝ[X]`. -/
noncomputable def modMatchingPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (Fintype.card V / 2 + 1),
    Polynomial.C ((-2 : ℝ) ^ k * (G.edgeMatchingCount k : ℝ)) *
      Polynomial.X ^ (Fintype.card V - 2 * k)

/-- Definitional unfolding of `modMatchingPolynomial`. -/
theorem modMatchingPolynomial_def [Fintype V] (G : SimpleGraph V) :
    modMatchingPolynomial G = ∑ k ∈ Finset.range (Fintype.card V / 2 + 1),
      Polynomial.C ((-2 : ℝ) ^ k * (G.edgeMatchingCount k : ℝ)) *
        Polynomial.X ^ (Fintype.card V - 2 * k) := by rfl

/-- Evaluation of the modified matching polynomial `M_G(x)` at `x : ℝ`. -/
noncomputable def modMatchingPoly [Fintype V] (G : SimpleGraph V) (x : ℝ) : ℝ :=
  (modMatchingPolynomial G).eval x

/-- Definitional unfolding of `modMatchingPoly`. -/
theorem modMatchingPoly_def [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    modMatchingPoly G x = (modMatchingPolynomial G).eval x := by rfl

/-- Rescaling identity `M_G(x) = (√2)^{|V|} μ(G, x / √2)`. -/
theorem modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : ℝ) :
    modMatchingPoly G x =
      Real.sqrt 2 ^ Fintype.card V * G.matchingPoly.eval (x / Real.sqrt 2) := by
  rw [modMatchingPoly_def, modMatchingPolynomial_def, matchingPoly_eq_sum_edgeMatchingCount,
    eval_finset_sum, eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ Fintype.card V := by rw [Finset.mem_range] at hk; omega
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  calc (-2 : ℝ) ^ k * (G.edgeMatchingCount k : ℝ) * x ^ (Fintype.card V - 2 * k)
      = ((-1 : ℝ) ^ k * (Real.sqrt 2 ^ 2) ^ k) * (G.edgeMatchingCount k : ℝ) *
          (Real.sqrt 2 ^ (Fintype.card V - 2 * k) *
            (x / Real.sqrt 2) ^ (Fintype.card V - 2 * k)) := by
        rw [hs2, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ hs0]; ring
    _ = Real.sqrt 2 ^ Fintype.card V * ((-1 : ℝ) ^ k * (G.edgeMatchingCount k : ℝ) *
          (x / Real.sqrt 2) ^ (Fintype.card V - 2 * k)) := by
        nth_rw 3 [show Fintype.card V = 2 * k + (Fintype.card V - 2 * k) by omega]
        rw [pow_add, pow_mul]; ring

/-- Inverse rescaling identity `μ(G, x) = (√2)⁻¹^{|V|} M_G(√2 * x)`. -/
theorem matchingPoly_eval_eq_div_sqrt_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : ℝ) :
    G.matchingPoly.eval x =
      (Real.sqrt 2)⁻¹ ^ Fintype.card V * modMatchingPoly G (Real.sqrt 2 * x) := by
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly G (Real.sqrt 2 * x),
    mul_div_cancel_left₀ _ hs0, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]

/-- The modified matching polynomial of an empty graph is `1`. -/
@[simp] theorem modMatchingPolynomial_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    modMatchingPolynomial G = 1 := by
  rw [modMatchingPolynomial_def, Fintype.card_eq_zero]; simp

/-- Evaluation of the modified matching polynomial of an empty graph is `1`. -/
@[simp] theorem modMatchingPoly_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (x : ℝ) :
    modMatchingPoly G x = 1 := by
  rw [modMatchingPoly_def, modMatchingPolynomial_isEmpty, Polynomial.eval_one]

/-- The modified matching polynomial of a single-vertex graph is `X`. -/
theorem modMatchingPolynomial_card_one [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V = 1) :
    modMatchingPolynomial G = Polynomial.X := by
  rw [modMatchingPolynomial_def, hV]; simp

/-- Evaluation of the modified matching polynomial of a single-vertex graph at `x` is `x`. -/
theorem modMatchingPoly_card_one [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V = 1)
    (x : ℝ) : modMatchingPoly G x = x := by
  rw [modMatchingPoly_def, modMatchingPolynomial_card_one G hV, Polynomial.eval_X]

/-- Isomorphic finite graphs have equal modified matching polynomials. -/
theorem modMatchingPolynomial_eq_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    modMatchingPolynomial G = modMatchingPolynomial H := by
  rw [modMatchingPolynomial_def, modMatchingPolynomial_def, Fintype.card_congr e.toEquiv]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [e.edgeMatchingCount_eq k]

/-- Isomorphic finite graphs have equal `modMatchingPoly` evaluations. -/
theorem modMatchingPoly_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : ℝ) : modMatchingPoly G x = modMatchingPoly H x := by
  rw [modMatchingPoly_def, modMatchingPoly_def, modMatchingPolynomial_eq_of_iso e]

/-- Coefficient extraction for `modMatchingPolynomial`. -/
theorem coeff_modMatchingPolynomial [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    (modMatchingPolynomial G).coeff m =
      if m ≤ Fintype.card V ∧ Even (Fintype.card V - m) then
        (-2 : ℝ) ^ ((Fintype.card V - m) / 2) *
          (G.edgeMatchingCount ((Fintype.card V - m) / 2) : ℝ)
      else 0 := by
  rw [modMatchingPolynomial_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]; set n := Fintype.card V
  by_cases hm : m ≤ n
  · rcases Nat.even_or_odd (n - m) with ⟨k₀, hk₀⟩ | hodd
    · have hev : m ≤ n ∧ Even (n - m) := ⟨hm, ⟨k₀, hk₀⟩⟩
      simp only [hev, show (n - m) / 2 = k₀ by omega]
      refine (Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_)
        (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim)).trans (by
          simp [show n - 2 * k₀ = m by omega])
      have hk2 : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
      simp [show m ≠ n - 2 * k from fun h ↦ hne (by omega)]
    · have hnot : ¬ (m ≤ n ∧ Even (n - m)) := fun h ↦ Nat.not_even_iff_odd.mpr hodd h.2
      simp only [hnot, ↓reduceIte]; exact Finset.sum_eq_zero fun k hk ↦ by
        have hk2 : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
        simp [show m ≠ n - 2 * k from fun h ↦ Nat.not_even_iff_odd.mpr hodd ⟨k, by omega⟩]
  · simp only [show ¬ (m ≤ n ∧ Even (n - m)) from fun h ↦ hm h.1, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show m ≠ n - 2 * k by omega]

/-- The natural degree of `modMatchingPolynomial G` equals `Fintype.card V`. -/
@[simp] theorem modMatchingPolynomial_natDegree [Fintype V] (G : SimpleGraph V) :
    (modMatchingPolynomial G).natDegree = Fintype.card V :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      simp [coeff_modMatchingPolynomial, not_le.mpr hm])
    (Polynomial.le_natDegree_of_ne_zero (by simp [coeff_modMatchingPolynomial]))

/-- The modified matching polynomial `modMatchingPolynomial G` is monic. -/
@[simp] theorem modMatchingPolynomial_monic [Fintype V] (G : SimpleGraph V) :
    (modMatchingPolynomial G).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, modMatchingPolynomial_natDegree]
  simp [coeff_modMatchingPolynomial]

/-- Asymptotic behavior at infinity: `M_G(x) / x ^ |V| → 1` as `x → ∞`. -/
theorem tendsto_modMatchingPoly_div_pow_atTop [Fintype V] (G : SimpleGraph V) :
    Filter.Tendsto (fun x : ℝ ↦ modMatchingPoly G x / x ^ Fintype.card V)
      Filter.atTop (nhds 1) := by
  have hdeg : (modMatchingPolynomial G).degree =
      (Polynomial.X ^ Fintype.card V : Polynomial ℝ).degree := by
    rw [Polynomial.degree_eq_natDegree (modMatchingPolynomial_monic G).ne_zero,
      Polynomial.degree_X_pow, modMatchingPolynomial_natDegree]
  simpa [modMatchingPoly_def, (modMatchingPolynomial_monic G).leadingCoeff,
    (Polynomial.monic_X_pow (Fintype.card V)).leadingCoeff] using
    Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg

private lemma card_subtype_ne [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun w ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_subtype_ne_pair [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v) (fun w ↦ by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega

/-- Vertex-deletion recurrence for `modMatchingPoly`:
`M_G(x) = x M_{G - v}(x) - 2 ∑_{u ∈ N_G(v)} M_{G - v - u}(x)`. -/
theorem modMatchingPoly_eq_X_mul_induce_sub_sum_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : ℝ) :
    modMatchingPoly G x =
      x * modMatchingPoly (G.induce {w : V | w ≠ v}) x -
        2 * ∑ u ∈ G.neighborFinset v, modMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x := by
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hrec := congrArg (Polynomial.eval (x / Real.sqrt 2))
    (G.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v)
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, eval_finset_sum] at hrec
  rw [modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly, hrec, mul_sub]
  congr 1
  · rw [modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly, card_subtype_ne v,
      show Real.sqrt 2 ^ Fintype.card V = Real.sqrt 2 ^ (Fintype.card V - 1) * Real.sqrt 2 by
        rw [← pow_succ, Nat.sub_add_cancel hn1]]; field_simp [hs0]
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : v ≠ u := ((G.mem_neighborFinset v u).mp hu).ne
    have h2le : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, u, huv⟩
    rw [modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly, card_subtype_ne_pair huv,
      show Real.sqrt 2 ^ Fintype.card V = Real.sqrt 2 ^ 2 * Real.sqrt 2 ^ (Fintype.card V - 2) by
        rw [← pow_add, Nat.add_sub_cancel' h2le], hs2, mul_assoc]

/-- Expansion of `M_G(x)` as a sum over all matchings `M` of `G` with weight `(-2)^{|M|}`. -/
theorem modMatchingPoly_eq_sum_edgeMatchings [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    modMatchingPoly G x =
      ∑ M ∈ @Finset.filter _ (fun M : Finset (Sym2 V) ↦ G.IsEdgeMatching #M M)
          (Classical.decPred _) Finset.univ,
        (-2 : ℝ) ^ #M * x ^ (Fintype.card V - 2 * #M) := by
  classical
  let S := @Finset.filter _ (fun M : Finset (Sym2 V) ↦ G.IsEdgeMatching #M M)
    (Classical.decPred _) Finset.univ
  have hmaps : Set.MapsTo Finset.card (S : Set (Finset (Sym2 V)))
      (Finset.range (Fintype.card V / 2 + 1) : Set ℕ) := fun M hM ↦ Finset.mem_range.mpr
    (by have := (isEdgeMatching_iff_isKMatching.mp (Finset.mem_filter.mp hM).2).card_le; omega)
  rw [modMatchingPoly_def, modMatchingPolynomial_def, eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine ((Finset.sum_fiberwise_of_maps_to hmaps
    (fun M ↦ (-2 : ℝ) ^ #M * x ^ (Fintype.card V - 2 * #M))).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)).symm
  have hfib : S.filter (fun M ↦ #M = k) = G.edgeMatchings k := by
    ext M; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeMatchings_iff]
    exact ⟨fun ⟨hM, hc⟩ ↦ hc ▸ hM, fun hM ↦ ⟨hM.2 ▸ hM, hM.2⟩⟩
  rw [hfib, Finset.sum_congr rfl (fun M hM ↦ by rw [(mem_edgeMatchings_iff.mp hM).2]),
    Finset.sum_const, nsmul_eq_mul, ← G.edgeMatchingCount_eq_card_edgeMatchings]; ring

end ModMatchingPoly

/-! ### 2. Vertex-Deletion Derivative Identities -/

section Derivatives

private lemma isEdgeMatching_map_subtype {V : Type*} (G : SimpleGraph V) (S : Set V)
    {k : ℕ} {N : Finset (Sym2 S)} (hN : (G.induce S).IsEdgeMatching k N) :
    G.IsEdgeMatching k (N.map (Function.Embedding.subtype (· ∈ S)).sym2Map) := by
  classical
  let inc : S ↪ V := Function.Embedding.subtype (· ∈ S)
  rw [isEdgeMatching_iff_card] at hN ⊢
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, by rw [Finset.card_map, hN.2.2]⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    have hadj := hN.1 a ha; induction a using Sym2.ind with | _ x y => exact hadj
  · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp h₂
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw₁)
    obtain ⟨u₂, hu₂, hu_eq⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw₂)
    exact Finset.disjoint_left.mp (hN.2.1 ha₁ ha₂ fun h ↦ hne (congrArg _ h))
      (Sym2.mem_toFinset.mpr hu₁) (Sym2.mem_toFinset.mpr (inc.injective hu_eq ▸ hu₂))

private lemma isEdgeMatching_preimage_subtype {V : Type*} (G : SimpleGraph V) (S : Set V)
    {M : Finset (Sym2 V)} {k : ℕ} (hM : G.IsEdgeMatching k M) (hS : ∀ e ∈ M, ∀ x ∈ e, x ∈ S) :
    (G.induce S).IsEdgeMatching k
      (M.preimage (Function.Embedding.subtype (· ∈ S)).sym2Map
        (Function.Embedding.subtype (· ∈ S)).sym2Map.injective.injOn) ∧
      (M.preimage (Function.Embedding.subtype (· ∈ S)).sym2Map
          (Function.Embedding.subtype (· ∈ S)).sym2Map.injective.injOn).map
        (Function.Embedding.subtype (· ∈ S)).sym2Map = M := by
  classical
  let inc : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hmap : (M.preimage inc.sym2Map inc.sym2Map.injective.injOn).map inc.sym2Map = M := by
    ext e; simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun he ↦ ?_⟩
    induction e using Sym2.ind with | _ a b => exact ⟨s(⟨a, hS _ he a (Sym2.mem_mk_left a b)⟩,
      ⟨b, hS _ he b (Sym2.mem_mk_right a b)⟩), he, rfl⟩
  have hM' := isEdgeMatching_iff_card.mp hM
  refine ⟨isEdgeMatching_iff_card.mpr ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, ?_⟩, hmap⟩
  · have hadj := hM'.1 _ (Finset.mem_preimage.mp he)
    induction e using Sym2.ind with | _ a b => exact hadj
  · exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ Finset.disjoint_left.mp
      (hM'.2.1 (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₂) fun h ↦
        hne (inc.sym2Map.injective h))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨w, Sym2.mem_toFinset.mp hw₁, rfl⟩))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨w, Sym2.mem_toFinset.mp hw₂, rfl⟩))
  · have hc := congrArg Finset.card hmap; rwa [Finset.card_map, hM'.2.2] at hc

private lemma sum_edgeMatchingCount_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    ∑ v : V, (G.induce {w : V | w ≠ v}).edgeMatchingCount k =
      (Fintype.card V - 2 * k) * G.edgeMatchingCount k := by
  classical
  simp_rw [edgeMatchingCount_eq_card_edgeMatchings]
  have hsum_rhs : ∑ M ∈ G.edgeMatchings k, #(Finset.univ \ M.biUnion Sym2.toFinset) =
      (Fintype.card V - 2 * k) * #(G.edgeMatchings k) := by
    have hcongr : ∑ M ∈ G.edgeMatchings k, #(Finset.univ \ M.biUnion Sym2.toFinset) =
        ∑ _M ∈ G.edgeMatchings k, (Fintype.card V - 2 * k) := Finset.sum_congr rfl fun M hM ↦ by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        (isEdgeMatching_iff_isKMatching.mp (mem_edgeMatchings_iff.mp hM)).card_biUnion]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← Finset.card_sigma, ← hsum_rhs, ← Finset.card_sigma]
  refine Finset.card_bij (fun (p : Σ v : V, Finset (Sym2 {w : V | w ≠ v})) _ ↦
      ⟨p.2.map (Function.Embedding.subtype (· ∈ {w : V | w ≠ p.1})).sym2Map, p.1⟩) ?_ ?_ ?_
  · rintro ⟨v, N⟩ hp
    refine Finset.mem_sigma.mpr ⟨mem_edgeMatchings_iff.mpr (isEdgeMatching_map_subtype G
        {w : V | w ≠ v} (mem_edgeMatchings_iff.mp (Finset.mem_sigma.mp hp).2)),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hv ↦ ?_⟩⟩
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv; obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hve); exact y.2 hy
  · rintro ⟨v₁, N₁⟩ _ ⟨v₂, N₂⟩ _ heq
    have hv : v₁ = v₂ := congrArg Sigma.snd heq; subst hv; congr 1
    exact Finset.map_injective _ (congrArg Sigma.fst heq)
  · rintro ⟨M, v⟩ hq; obtain ⟨hM, hv⟩ := Finset.mem_sigma.mp hq
    have hP : ∀ e ∈ M, ∀ x ∈ e, x ∈ {w : V | w ≠ v} := fun e he x hx hxv ↦
      (Finset.mem_sdiff.mp hv).2
        (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr (hxv ▸ hx)⟩)
    obtain ⟨hN, hmap⟩ := isEdgeMatching_preimage_subtype G {w : V | w ≠ v}
      (mem_edgeMatchings_iff.mp hM) hP
    exact ⟨⟨v, _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_edgeMatchings_iff.mpr hN⟩,
      Sigma.ext hmap (heq_of_eq rfl)⟩

private lemma derivative_weightedMatchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : ℝ) :
    (∑ k ∈ Finset.range (Fintype.card V / 2 + 1),
        Polynomial.C (c ^ k * (G.edgeMatchingCount k : ℝ)) *
          Polynomial.X ^ (Fintype.card V - 2 * k)).derivative =
      ∑ v : V, ∑ k ∈ Finset.range (Fintype.card {w : V | w ≠ v} / 2 + 1),
        Polynomial.C (c ^ k * ((G.induce {w : V | w ≠ v}).edgeMatchingCount k : ℝ)) *
          Polynomial.X ^ (Fintype.card {w : V | w ≠ v} - 2 * k) := by
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0; simp [hn0]
  · have hsub_sum : ∀ v : V,
        ∑ k ∈ Finset.range (Fintype.card {w : V | w ≠ v} / 2 + 1),
          Polynomial.C (c ^ k * ((G.induce {w : V | w ≠ v}).edgeMatchingCount k : ℝ)) *
            Polynomial.X ^ (Fintype.card {w : V | w ≠ v} - 2 * k) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          Polynomial.C (c ^ k * ((G.induce {w : V | w ≠ v}).edgeMatchingCount k : ℝ)) *
            Polynomial.X ^ ((n - 1) - 2 * k) := fun v ↦ by
      have hcv : Fintype.card {w : V | w ≠ v} = n - 1 := card_subtype_ne v; rw [hcv]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [edgeMatchingCount_eq_zero_of_gt _ (by rw [hcv]; omega)]; simp
    simp_rw [hsub_sum]; rw [Finset.sum_comm, Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    have hsum_v : ∑ v : V, Polynomial.C (c ^ k *
          ((G.induce {w : V | w ≠ v}).edgeMatchingCount k : ℝ)) *
            Polynomial.X ^ ((n - 1) - 2 * k) =
        Polynomial.C (c ^ k * (((n - 2 * k : ℕ) : ℝ) * (G.edgeMatchingCount k : ℝ))) *
          Polynomial.X ^ ((n - 1) - 2 * k) := by
      rw [← Finset.sum_mul, ← map_sum]; congr 2
      rw [← Finset.mul_sum, ← Nat.cast_sum, sum_edgeMatchingCount_induce_ne G k, Nat.cast_mul]
    rw [hsum_v]; by_cases hkn : n - 2 * k = 0
    · simp [hkn]
    · rw [show n - 2 * k - 1 = (n - 1) - 2 * k by omega, ← mul_assoc, ← Polynomial.C_mul]
      congr 2; ring

/-- Vertex-deletion derivative identity for `SimpleGraph.matchingPoly`:
`d/dx μ(G, x) = ∑ v, μ(G - v, x)`. -/
theorem derivative_matchingPoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.matchingPoly.derivative = ∑ v : V, (G.induce {w : V | w ≠ v}).matchingPoly := by
  rw [matchingPoly_eq_sum_edgeMatchingCount]; simp_rw [matchingPoly_eq_sum_edgeMatchingCount]
  exact derivative_weightedMatchingPoly G (-1)

/-- Vertex-deletion derivative identity for `modMatchingPolynomial`:
`d/dx M_G(x) = ∑ v, M_{G - v}(x)`. -/
theorem derivative_modMatchingPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (modMatchingPolynomial G).derivative =
      ∑ v : V, modMatchingPolynomial (G.induce {w : V | w ≠ v}) := by
  rw [modMatchingPolynomial_def]; simp_rw [modMatchingPolynomial_def]
  exact derivative_weightedMatchingPoly G (-2)

/-- Analytic derivative of `modMatchingPoly` at `x : ℝ`:
`HasDerivAt (M_G) (∑ v, M_{G - v}(x)) x`. -/
theorem hasDerivAt_modMatchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : ℝ) :
    HasDerivAt (modMatchingPoly G)
      (∑ v : V, modMatchingPoly (G.induce {w : V | w ≠ v}) x) x := by
  have hd := (modMatchingPolynomial G).hasDerivAt x
  rw [derivative_modMatchingPolynomial G, eval_finset_sum] at hd
  simpa only [← modMatchingPoly_def] using hd

end Derivatives

/-! ### 3. Concrete Witnesses on `K_3` (`Fin 3`) -/

section Witnesses

private lemma top_fin_three_weighted (c : ℝ) :
    ∑ k ∈ Finset.range (Fintype.card (Fin 3) / 2 + 1),
        Polynomial.C (c ^ k * ((⊤ : SimpleGraph (Fin 3)).edgeMatchingCount k : ℝ)) *
          Polynomial.X ^ (Fintype.card (Fin 3) - 2 * k) =
      Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X := by
  have h1 : (⊤ : SimpleGraph (Fin 3)).edgeMatchingCount 1 = 3 := by
    rw [edgeMatchingCount_one, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  rw [Fintype.card_fin]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, one_mul, edgeMatchingCount_zero, Nat.cast_one,
    map_one, Nat.mul_zero, Nat.sub_zero, pow_one, mul_one, h1, Nat.cast_ofNat, Nat.reduceSub]
  rw [show c * (3 : ℝ) = 3 * c by ring, add_comm]

/-- Exact matching polynomial of `K_3`: `μ(K_3, X) = X^3 - 3 * X`. -/
theorem matchingPoly_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).matchingPoly = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [matchingPoly_eq_sum_edgeMatchingCount, top_fin_three_weighted (-1),
    show (3 : ℝ) * (-1) = -3 by norm_num, map_neg, Polynomial.C_ofNat]; ring

/-- Exact modified matching polynomial of `K_3`: `M_{K_3}(X) = X^3 - 6 * X`. -/
theorem modMatchingPolynomial_top_fin_three :
    modMatchingPolynomial (⊤ : SimpleGraph (Fin 3)) = Polynomial.X ^ 3 - 6 * Polynomial.X := by
  rw [modMatchingPolynomial_def, top_fin_three_weighted (-2),
    show (3 : ℝ) * (-2) = -6 by norm_num, map_neg, Polynomial.C_ofNat]; ring

/-- Exact evaluation of `M_{K_3}` at `x : ℝ`: `M_{K_3}(x) = x^3 - 6 * x`. -/
theorem modMatchingPoly_top_fin_three (x : ℝ) :
    modMatchingPoly (⊤ : SimpleGraph (Fin 3)) x = x ^ 3 - 6 * x := by
  rw [modMatchingPoly_def, modMatchingPolynomial_top_fin_three]; simp

/-- Vertex-deletion derivative witness on `K_3`:
`M_{K_3}'(X) = ∑ v, M_{K_3 - v}(X) = 3X^2 - 6`. -/
theorem derivative_modMatchingPolynomial_top_fin_three :
    ∑ v : Fin 3, modMatchingPolynomial ((⊤ : SimpleGraph (Fin 3)).induce {w : Fin 3 | w ≠ v}) =
      3 * Polynomial.X ^ 2 - 6 := by
  rw [← derivative_modMatchingPolynomial (⊤ : SimpleGraph (Fin 3)),
    modMatchingPolynomial_top_fin_three]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
    Nat.cast_ofNat, Polynomial.C_ofNat, Nat.reduceSub]

end Witnesses

end Papers.arxiv_2610_05722
