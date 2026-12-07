module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00621.Defs

import Papers.arxiv_2601_00621.MultipartiteWalkSeries
import Papers.arxiv_2601_00621.WalkEvaluation

/-!
# Path-Shift Spectral Radius Comparison Inequalities

This module proves the three path-shift inequalities for adjacency spectral radii of complete
joins $H \vee ((\bigcup_i P_{n_i}) \cup T)$ from Section 3 of Wenqian Zhang's
*Some lemmas on spectral radius of graphs: including an application* (`arXiv:2601.00621v3`)
under standard Lean axioms:

- `Papers.«arxiv-2601.00621».graphSpectralRadius_join_pathShiftOne_lt`: shifting one vertex from
  $P_{n_1}$ to $P_{n_2}$ ($n_2 + 2 \le n_1$) strictly decreases
  $\rho(H \vee (P_{n_1} \cup P_{n_2} \cup T))$.
- `Papers.«arxiv-2601.00621».graphSpectralRadius_join_pathShiftTwo_lt`: shifting one vertex from
  each of $P_{n_1}$ and $P_{n_4}$ into $P_{n_2}$ and $P_{n_3}$ ($n_1 \ge n_2 + 2$,
  $n_2 \ge n_3 \ge n_4 \ge 1$, total non-$H$ vertex count $\ge 130$) strictly increases the
  spectral radius.
- `Papers.«arxiv-2601.00621».graphSpectralRadius_join_pathShiftThree_lt`: shifting two vertices
  from $P_{n_1}$ and one vertex from $P_{n_5}$ into $P_{n_2}, P_{n_3}, P_{n_4}$
  ($n_1 \ge n_2 + 3$, $n_2 \ge n_3 \ge n_4 \ge n_5 \ge 1$, total non-$H$ vertex count $\ge 310$)
  strictly increases the spectral radius.

## Main declarations

- `Papers.«arxiv-2601.00621».graphSpectralRadius_join_pathShiftOne_lt`
- `Papers.«arxiv-2601.00621».graphSpectralRadius_join_pathShiftTwo_lt`
- `Papers.«arxiv-2601.00621».graphSpectralRadius_join_pathShiftThree_lt`

## Source correspondence

Corresponds to `Lemmas_on_spectral_radius.tex`
(`arXiv:2601.00621v3`):
- Lines 116–118 and 302–320 (`\label{1-path}`):
  `graphSpectralRadius_join_pathShiftOne_lt` (generalized to allow $n_2 = 0$).
- Lines 121–123 and 326–378 (`\label{2-path}`):
  `graphSpectralRadius_join_pathShiftTwo_lt`.
- Lines 126–128 and 382–438 (`\label{3-path}`):
  `graphSpectralRadius_join_pathShiftThree_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

/-! ### 1. Analytic Bounds, Crossing-Walk Series Comparisons, and Spectral Helpers -/

section Helpers

private lemma exp_051_lt : Real.exp (51 / 100 : ℝ) < 167 / 100 := by
  have h := Real.exp_bound' (x := (51 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 4)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_0403_lt : Real.exp (403 / 1000 : ℝ) < 3 / 2 := by
  have h := Real.exp_bound' (x := (403 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 4)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma spectral_decay_bound {a b c x₀ x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx₀ : 4 < x₀) (hx : x₀ ≤ x)
    (hcheck : a * (x₀ / (x₀ - 1)) * c + b / (x₀ - 4) - x₀ - 1 < 0) :
    a * (x / (x - 1)) * c + b / (x - 4) - x - 1 < 0 := by
  have hrat1 : x / (x - 1) ≤ x₀ / (x₀ - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hrat2 : b / (x - 4) ≤ b / (x₀ - 4) := by
    gcongr
  have hmul : a * (x / (x - 1)) * c ≤ a * (x₀ / (x₀ - 1)) * c := by
    gcongr
  linarith

private lemma two_div_pow_add_two_div_pow_succ_le_crossingWalkSeries {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m) {x : ℝ} (hx : 2 < x) :
    2 / x ^ k + 2 / x ^ (k + 1) ≤
      ∑' s : ℕ, (crossingWalkCount (pathGraph m) ⟨0, by omega⟩ ⟨k, hkm⟩ (s + 1) : ℝ) /
        x ^ (s + 1) := by
  have hx0 : 0 < x := by linarith
  have hsum := summable_crossingWalkCount_pathGraph (n := m) ⟨0, by omega⟩ ⟨k, hkm⟩ hx
  let S : Finset ℕ := {k - 1, k}
  have hne : k - 1 ≠ k := by omega
  have hle := hsum.sum_le_tsum S (fun _ _ ↦ by positivity)
  have hS : 2 / x ^ k + 2 / x ^ (k + 1) ≤
      ∑ s ∈ S,
        (crossingWalkCount (pathGraph m) ⟨0, by omega⟩ ⟨k, hkm⟩ (s + 1) : ℝ) / x ^ (s + 1) := by
    rw [Finset.sum_pair hne]
    have hidx : k - 1 + 1 = k := by omega
    have heq : (2 : ℝ) ≤ (crossingWalkCount (pathGraph m) ⟨0, by omega⟩ ⟨k, hkm⟩ k : ℝ) := by
      rw [crossingWalkCount_pathGraph_self_length_eq_two hk1 hkm]
      norm_num
    have hge : (2 : ℝ) ≤
        (crossingWalkCount (pathGraph m) ⟨0, by omega⟩ ⟨k, hkm⟩ (k + 1) : ℝ) := by
      exact_mod_cast two_le_crossingWalkCount_pathGraph_succ hk1 hkm
    rw [hidx]
    gcongr
  exact hS.trans hle

private lemma mul_crossingWalkSeries_lt_crossingWalkSeries {c b x₀ : ℝ} {m n ℓ : ℕ}
    (hc : 0 < c) (hℓ1 : 2 ≤ ℓ) (hm : 3 ≤ m) (hℓm : ℓ ≤ m - 1) (hℓn : ℓ - 1 < n)
    {ρ : ℝ} (hρ_sqrt : Real.sqrt (m : ℝ) ≤ ρ) (hx₀_lt : x₀ < ρ) (hx₀_ge5 : 5 ≤ x₀)
    (hexp : Real.exp (2 * (ℓ : ℝ) / ρ ^ 2) < b)
    (hdec : c * 5 * (x₀ / (x₀ - 1)) * b + c * 16 / (x₀ - 4) - x₀ - 1 < 0) :
    c * (∑' s : ℕ,
      (crossingWalkCount (pathGraph m) ⟨0, by omega⟩ ⟨ℓ, by omega⟩ (s + 1) : ℝ) /
        ρ ^ (s + 1)) <
      ∑' s : ℕ,
        (crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨ℓ - 1, by omega⟩ (s + 1) : ℝ) /
          ρ ^ (s + 1) := by
  have hρ5 : 5 ≤ ρ := by linarith
  have hρ2 : 2 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 0 < ρ - 1 := by linarith
  have hb : 0 < b := lt_trans (Real.exp_pos _) hexp
  have hup := crossingWalkCount_series_pathGraph_zero_le hm hℓ1 hℓm (max_le hρ_sqrt hρ5)
  have hlow := two_div_pow_add_two_div_pow_succ_le_crossingWalkSeries (m := n) (k := ℓ - 1)
    (by omega) hℓn hρ2
  have hbound := spectral_decay_bound (by positivity : 0 ≤ c * 5)
    (by positivity : 0 ≤ c * 16) hb.le (by linarith : 4 < x₀) hx₀_lt.le hdec
  have hcoef : c * (10 * ρ / (ρ - 1) * Real.exp (2 * (ℓ : ℝ) / ρ ^ 2) + 32 / (ρ - 4)) <
      2 * ρ + 2 := by
    have hcoeff_pos : 0 < 10 * ρ / (ρ - 1) := by positivity
    have hlt1 : 10 * ρ / (ρ - 1) * Real.exp (2 * (ℓ : ℝ) / ρ ^ 2) + 32 / (ρ - 4) <
        10 * ρ / (ρ - 1) * b + 32 / (ρ - 4) := by
      gcongr
    have hlt2 : c * (10 * ρ / (ρ - 1) * b + 32 / (ρ - 4)) < 2 * ρ + 2 := by
      have hmul : 2 * (c * 5 * (ρ / (ρ - 1)) * b + c * 16 / (ρ - 4) - ρ - 1) < 0 := by
        linarith
      linarith [show 2 * (c * 5 * (ρ / (ρ - 1)) * b + c * 16 / (ρ - 4) - ρ - 1) =
        c * (10 * ρ / (ρ - 1) * b + 32 / (ρ - 4)) - (2 * ρ + 2) by ring]
    exact lt_trans (mul_lt_mul_of_pos_left hlt1 hc) hlt2
  have hpow_pos : 0 < 1 / ρ ^ ℓ := by positivity
  have hmid : 1 / ρ ^ ℓ * (2 * ρ + 2) = 2 / ρ ^ (ℓ - 1) + 2 / ρ ^ (ℓ - 1 + 1) := by
    have hpow : ρ ^ ℓ = ρ ^ (ℓ - 1) * ρ := by
      rw [← pow_succ, show ℓ - 1 + 1 = ℓ by omega]
    rw [show ℓ - 1 + 1 = ℓ by omega, hpow]
    field_simp
  calc c * (∑' s : ℕ,
        (crossingWalkCount (pathGraph m) ⟨0, by omega⟩ ⟨ℓ, by omega⟩ (s + 1) : ℝ) /
          ρ ^ (s + 1))
      ≤ c * (1 / ρ ^ ℓ * (10 * ρ / (ρ - 1) * Real.exp (2 * (ℓ : ℝ) / ρ ^ 2) + 32 / (ρ - 4))) :=
        mul_le_mul_of_nonneg_left hup hc.le
    _ = 1 / ρ ^ ℓ *
          (c * (10 * ρ / (ρ - 1) * Real.exp (2 * (ℓ : ℝ) / ρ ^ 2) + 32 / (ρ - 4))) := by ring
    _ < 1 / ρ ^ ℓ * (2 * ρ + 2) := mul_lt_mul_of_pos_left hcoef hpow_pos
    _ = 2 / ρ ^ (ℓ - 1) + 2 / ρ ^ (ℓ - 1 + 1) := hmid
    _ ≤ ∑' s : ℕ,
          (crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨ℓ - 1, by omega⟩ (s + 1) : ℝ) /
            ρ ^ (s + 1) := hlow

private lemma graphSpectralRadius_pathGraph_two_le_one :
    graphSpectralRadius (pathGraph 2) ≤ 1 := by
  have hle : graphSpectralRadius (pathGraph 2) ≤ graphSpectralRadius (⊤ : SimpleGraph (Fin 2)) :=
    graphSpectralRadius_mono le_top
  rwa [graphSpectralRadius_eq_adjSpectralRadius (⊤ : SimpleGraph (Fin 2)),
    SimpleGraph.adjSpectralRadius_top_fin_two] at hle

private lemma two_le_graphSpectralRadius_join_path_sum {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] (H : SimpleGraph V) (T : SimpleGraph W) {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) :
    (2 : ℝ) ≤ graphSpectralRadius (H.join ((pathGraph m₁ ⊕g pathGraph m₂) ⊕g T)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let fFun : Fin 3 → V ⊕ ((Fin m₁ ⊕ Fin m₂) ⊕ W)
    | ⟨0, _⟩ => Sum.inl v₀
    | ⟨1, _⟩ => Sum.inr (Sum.inl (Sum.inl ⟨0, by omega⟩))
    | ⟨2, _⟩ => Sum.inr (Sum.inl (Sum.inl ⟨1, by omega⟩))
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [fFun]
  let f : Copy (completeGraph (Fin 3)) (H.join ((pathGraph m₁ ⊕g pathGraph m₂) ⊕g T)) :=
    { toHom :=
        { toFun := fFun
          map_rel' := by
            intro a b hab
            fin_cases a <;> fin_cases b <;>
              simp_all [fFun, SimpleGraph.join_adj, SimpleGraph.pathGraph_adj] }
      injective' := hf_inj }
  have hle := Copy.graphSpectralRadius_le f
  rwa [graphSpectralRadius_eq_adjSpectralRadius (completeGraph (Fin 3)),
    SimpleGraph.adjSpectralRadius_completeGraph_fin_three] at hle

private lemma graphSpectralRadius_right_lt_join_sum {V U W : Type*}
    [Fintype V] [Fintype U] [Fintype W] [Nonempty V] [Nonempty (U ⊕ W)]
    (H : SimpleGraph V) (A : SimpleGraph U) (T : SimpleGraph W) :
    graphSpectralRadius T < graphSpectralRadius (H.join (A ⊕g T)) := by
  have hle : graphSpectralRadius T ≤ graphSpectralRadius (A ⊕g T) := by
    rw [graphSpectralRadius_sum]
    exact le_max_right _ _
  exact hle.trans_lt (graphSpectralRadius_lt_join_right H (A ⊕g T))

private lemma join_spectralRadius_lower_bounds {N n M k : ℕ} {x₀ ρ : ℝ}
    (hcard : Real.sqrt (N : ℝ) ≤ ρ) (hNM : M ≤ N) (hn : n ≤ N) (hk : k ≤ N)
    (hx₀_nn : 0 ≤ x₀) (hx₀_sq : x₀ ^ 2 < (M : ℝ)) :
    Real.sqrt (n : ℝ) ≤ ρ ∧ x₀ < ρ ∧ (M : ℝ) ≤ ρ ^ 2 ∧ (k : ℝ) ≤ ρ ^ 2 := by
  have hN_sq : (N : ℝ) ≤ ρ ^ 2 := by
    calc (N : ℝ) = Real.sqrt (N : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcard 2
  have hM_le : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNM
  have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have hx₀_lt : x₀ < ρ := by
    have hlt : x₀ < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq hx₀_nn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hx₀_sq hM_le)
    exact lt_of_lt_of_le hlt hcard
  refine ⟨(Real.sqrt_le_sqrt (by exact_mod_cast hn)).trans hcard, hx₀_lt,
    hM_le.trans hN_sq, hk_le.trans hN_sq⟩

end Helpers

/-! ### 2. Single-Vertex Path Shift Inequality -/

section ShiftOne

/-- Shifting one vertex from `pathGraph n₁` to `pathGraph n₂` when `n₂ + 2 ≤ n₁` strictly
decreases the spectral radius of `H.join ((pathGraph n₁ ⊕g pathGraph n₂) ⊕g T)`. -/
theorem graphSpectralRadius_join_pathShiftOne_lt {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] (H : SimpleGraph V) (T : SimpleGraph W) {n₁ n₂ : ℕ} (hn : n₂ + 2 ≤ n₁) :
    graphSpectralRadius (H.join ((pathGraph (n₁ - 1) ⊕g pathGraph (n₂ + 1)) ⊕g T)) <
      graphSpectralRadius (H.join ((pathGraph n₁ ⊕g pathGraph n₂) ⊕g T)) := by
  let K₁ := (pathGraph n₁ ⊕g pathGraph n₂) ⊕g T
  let K₂ := (pathGraph (n₁ - 1) ⊕g pathGraph (n₂ + 1)) ⊕g T
  let ρ₂ := graphSpectralRadius (H.join K₂)
  have hne₁ : Nonempty ((Fin n₁ ⊕ Fin n₂) ⊕ W) := ⟨Sum.inl (Sum.inl ⟨0, by omega⟩)⟩
  have hne₂ : Nonempty ((Fin (n₁ - 1) ⊕ Fin (n₂ + 1)) ⊕ W) := ⟨Sum.inl (Sum.inr 0)⟩
  have hcard : Fintype.card ((Fin n₁ ⊕ Fin n₂) ⊕ W) =
      Fintype.card ((Fin (n₁ - 1) ⊕ Fin (n₂ + 1)) ⊕ W) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsqrt2 : Real.sqrt 2 ≤ ρ₂ := by
    have hle := sqrt_card_le_graphSpectralRadius_join H K₂
    have h2 : (2 : ℝ) ≤ (Fintype.card ((Fin (n₁ - 1) ⊕ Fin (n₂ + 1)) ⊕ W) : ℝ) := by
      norm_cast
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    exact (Real.sqrt_le_sqrt h2).trans hle
  have hρ₂_pos : 0 < ρ₂ := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hT_lt : graphSpectralRadius T < ρ₂ :=
    graphSpectralRadius_right_lt_join_sum H _ T
  have hP_lt : graphSpectralRadius (pathGraph n₁) < ρ₂ ∧
      graphSpectralRadius (pathGraph n₂) < ρ₂ := by
    by_cases hn₁ : n₁ = 2
    · subst hn₁
      have hn₂ : n₂ = 0 := by omega
      subst hn₂
      have h1lt : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      refine ⟨?_, ?_⟩
      · exact lt_of_le_of_lt graphSpectralRadius_pathGraph_two_le_one (lt_of_lt_of_le h1lt hsqrt2)
      · have : IsEmpty (Fin 0) := inferInstance
        simpa using hρ₂_pos
    · have h2le : (2 : ℝ) ≤ ρ₂ := two_le_graphSpectralRadius_join_path_sum H T (by omega)
      exact ⟨(graphSpectralRadius_pathGraph_lt_two n₁).trans_le h2le,
        (graphSpectralRadius_pathGraph_lt_two n₂).trans_le h2le⟩
  have hρK₁ : graphSpectralRadius K₁ < ρ₂ := by
    change graphSpectralRadius ((pathGraph n₁ ⊕g pathGraph n₂) ⊕g T) < ρ₂
    rw [graphSpectralRadius_sum, graphSpectralRadius_sum]
    exact max_lt (max_lt hP_lt.1 hP_lt.2) hT_lt
  have hsum1 : Summable fun k : ℕ ↦ (walkCount K₁ (k + 1) : ℝ) / ρ₂ ^ (k + 1) :=
    summable_walkCount_div_pow K₁ hρK₁
  have hsum2 : Summable fun k : ℕ ↦ (walkCount K₂ (k + 1) : ℝ) / ρ₂ ^ (k + 1) :=
    summable_walkCount_div_pow K₂ (graphSpectralRadius_lt_join_right H K₂)
  have hterm_le : ∀ k : ℕ,
      (walkCount K₂ (k + 1) : ℝ) / ρ₂ ^ (k + 1) ≤ (walkCount K₁ (k + 1) : ℝ) / ρ₂ ^ (k + 1) := by
    intro k
    have hshift := walkCount_pathGraph_sum_eq_add_crossing (n₁ := n₁) (n₂ := n₂) (ℓ := k + 1)
      hn (Nat.succ_pos k)
    have hnat : walkCount K₂ (k + 1) ≤ walkCount K₁ (k + 1) := by
      simp only [K₁, K₂, walkCount_sum] at hshift ⊢
      omega
    gcongr
  have hterm_lt :
      (walkCount K₂ (n₂ + 1) : ℝ) / ρ₂ ^ (n₂ + 1) <
        (walkCount K₁ (n₂ + 1) : ℝ) / ρ₂ ^ (n₂ + 1) := by
    have hshift := walkCount_pathGraph_sum_eq_add_crossing (n₁ := n₁) (n₂ := n₂) (ℓ := n₂ + 1)
      hn (Nat.succ_pos n₂)
    have hcross : crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₂ + 1, by omega⟩ (n₂ + 1) = 2 :=
      crossingWalkCount_pathGraph_self_length_eq_two (Nat.succ_pos n₂) (by omega)
    have hnat : walkCount K₂ (n₂ + 1) < walkCount K₁ (n₂ + 1) := by
      simp only [K₁, K₂, walkCount_sum] at hshift ⊢
      omega
    have hpow : 0 < ρ₂ ^ (n₂ + 1) := pow_pos hρ₂_pos _
    gcongr
  have hws : walkSeries K₂ ρ₂ < walkSeries K₁ ρ₂ := by
    rw [walkSeries_def, walkSeries_def]
    exact hsum2.tsum_lt_tsum hterm_le hterm_lt hsum1
  exact graphSpectralRadius_join_lt_of_walkSeries_lt_at_right hcard hρK₁ hws

end ShiftOne

/-! ### 3. Two-Path Outward Shift Inequality -/

section ShiftTwo

/-- Shifting one vertex from each of `pathGraph n₁` and `pathGraph n₄` into `pathGraph n₂` and
`pathGraph n₃` strictly increases the spectral radius of the join with `H` when
`n₂ + 2 ≤ n₁`, `n₃ ≤ n₂`, `n₄ ≤ n₃`, `1 ≤ n₄`, and `130 ≤ |W| + n₁ + n₂ + n₃ + n₄`. -/
theorem graphSpectralRadius_join_pathShiftTwo_lt {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] (H : SimpleGraph V) (T : SimpleGraph W) {n₁ n₂ n₃ n₄ : ℕ}
    (h12 : n₂ + 2 ≤ n₁) (h23 : n₃ ≤ n₂) (h34 : n₄ ≤ n₃) (h4 : 1 ≤ n₄)
    (hsize : 130 ≤ Fintype.card W + (n₁ + n₂ + n₃ + n₄)) :
    graphSpectralRadius
        (H.join ((((pathGraph n₁ ⊕g pathGraph n₂) ⊕g pathGraph n₃) ⊕g pathGraph n₄) ⊕g T)) <
      graphSpectralRadius
        (H.join ((((pathGraph (n₁ - 1) ⊕g pathGraph (n₂ + 1)) ⊕g pathGraph (n₃ + 1)) ⊕g
          pathGraph (n₄ - 1)) ⊕g T)) := by
  let K₁ := (((pathGraph n₁ ⊕g pathGraph n₂) ⊕g pathGraph n₃) ⊕g pathGraph n₄) ⊕g T
  let K₂ := (((pathGraph (n₁ - 1) ⊕g pathGraph (n₂ + 1)) ⊕g pathGraph (n₃ + 1)) ⊕g
    pathGraph (n₄ - 1)) ⊕g T
  let ρ₁ := graphSpectralRadius (H.join K₁)
  have hne₁ : Nonempty ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) ⊕ W) :=
    ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨0, by omega⟩)))⟩
  have hne₂ : Nonempty ((((Fin (n₁ - 1) ⊕ Fin (n₂ + 1)) ⊕ Fin (n₃ + 1)) ⊕ Fin (n₄ - 1)) ⊕ W) :=
    ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))⟩
  have hcard : Fintype.card ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) ⊕ W) =
      Fintype.card ((((Fin (n₁ - 1) ⊕ Fin (n₂ + 1)) ⊕ Fin (n₃ + 1)) ⊕ Fin (n₄ - 1)) ⊕ W) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hcard_eq : Fintype.card ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) ⊕ W) =
      Fintype.card W + (n₁ + n₂ + n₃ + n₄) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsqrt_card : Real.sqrt ((Fintype.card W + (n₁ + n₂ + n₃ + n₄) : ℕ) : ℝ) ≤ ρ₁ := by
    simpa [hcard_eq] using sqrt_card_le_graphSpectralRadius_join H K₁
  obtain ⟨hsqrt_n1, hx₀_lt, h130_sq, h4_sq⟩ :=
    join_spectralRadius_lower_bounds hsqrt_card hsize (by omega : n₁ ≤ _)
      (by omega : 4 * n₄ + 2 ≤ _) (by norm_num : (0 : ℝ) ≤ 57 / 5) (by norm_num)
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have hρ₁_gt2 : 2 < ρ₁ := by linarith
  have hexp : Real.exp (2 * ((n₄ + 1 : ℕ) : ℝ) / ρ₁ ^ 2) < 167 / 100 := by
    have harg : 2 * ((n₄ + 1 : ℕ) : ℝ) / ρ₁ ^ 2 ≤ 51 / 100 := by
      rw [div_le_iff₀ (sq_pos_of_pos hρ₁_pos)]
      push_cast at h130_sq h4_sq ⊢
      linarith
    exact (Real.exp_le_exp.mpr harg).trans_lt exp_051_lt
  have hT_lt : graphSpectralRadius T < ρ₁ :=
    graphSpectralRadius_right_lt_join_sum H _ T
  have hρK₂ : graphSpectralRadius K₂ < ρ₁ := by
    change graphSpectralRadius ((((pathGraph (n₁ - 1) ⊕g pathGraph (n₂ + 1)) ⊕g
      pathGraph (n₃ + 1)) ⊕g pathGraph (n₄ - 1)) ⊕g T) < ρ₁
    simp only [graphSpectralRadius_sum]
    exact max_lt (max_lt (max_lt (max_lt
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2)
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2))
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2))
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2)) hT_lt
  have hsum1 : Summable fun k : ℕ ↦ (walkCount K₁ (k + 1) : ℝ) / ρ₁ ^ (k + 1) :=
    summable_walkCount_div_pow K₁ (graphSpectralRadius_lt_join_right H K₁)
  have hsum2 : Summable fun k : ℕ ↦ (walkCount K₂ (k + 1) : ℝ) / ρ₁ ^ (k + 1) :=
    summable_walkCount_div_pow K₂ hρK₂
  have hsum_g1 : Summable fun k : ℕ ↦
      (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₄ + 1, by omega⟩ (k + 1) : ℝ) /
        ρ₁ ^ (k + 1) :=
    summable_crossingWalkCount_pathGraph _ _ hρ₁_gt2
  have hsum_g2 : Summable fun k : ℕ ↦
      (crossingWalkCount (pathGraph (n₃ + 1)) ⟨0, by omega⟩ ⟨n₄, by omega⟩ (k + 1) : ℝ) /
        ρ₁ ^ (k + 1) :=
    summable_crossingWalkCount_pathGraph _ _ hρ₁_gt2
  have hpoint : ∀ k : ℕ,
      (walkCount K₁ (k + 1) : ℝ) / ρ₁ ^ (k + 1) +
          (crossingWalkCount (pathGraph (n₃ + 1)) ⟨0, by omega⟩ ⟨n₄, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1) ≤
        (walkCount K₂ (k + 1) : ℝ) / ρ₁ ^ (k + 1) +
          (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₄ + 1, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1) := by
    intro k
    have hs1 := walkCount_pathGraph_sum_eq_add_crossing (n₁ := n₁) (n₂ := n₂) (ℓ := k + 1)
      h12 (Nat.succ_pos k)
    have hs2 := walkCount_pathGraph_sum_eq_add_crossing (n₁ := n₃ + 1) (n₂ := n₄ - 1) (ℓ := k + 1)
      (by omega) (Nat.succ_pos k)
    have hv : (⟨(n₄ - 1) + 1, by omega⟩ : Fin (n₃ + 1)) = ⟨n₄, by omega⟩ :=
      Fin.ext (Nat.sub_add_cancel h4)
    rw [hv] at hs2
    rw [show (n₃ + 1) - 1 = n₃ by omega, show (n₄ - 1) + 1 = n₄ by omega] at hs2
    have hanti : crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₂ + 1, by omega⟩ (k + 1) ≤
        crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₄ + 1, by omega⟩ (k + 1) :=
      crossingWalkCount_pathGraph_zero_anti (by omega) (by omega)
    have hnat : walkCount K₁ (k + 1) +
          crossingWalkCount (pathGraph (n₃ + 1)) ⟨0, by omega⟩ ⟨n₄, by omega⟩ (k + 1) ≤
        walkCount K₂ (k + 1) +
          crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₄ + 1, by omega⟩ (k + 1) := by
      simp only [K₁, K₂, walkCount_sum] at hs1 hs2 ⊢
      omega
    have hreal : (walkCount K₁ (k + 1) : ℝ) +
          (crossingWalkCount (pathGraph (n₃ + 1)) ⟨0, by omega⟩ ⟨n₄, by omega⟩ (k + 1) : ℝ) ≤
        (walkCount K₂ (k + 1) : ℝ) +
          (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₄ + 1, by omega⟩ (k + 1) : ℝ) := by
      exact_mod_cast hnat
    have hpow : 0 < ρ₁ ^ (k + 1) := pow_pos hρ₁_pos _
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hreal hpow.le
  have htsum_le : walkSeries K₁ ρ₁ +
        (∑' k : ℕ,
          (crossingWalkCount (pathGraph (n₃ + 1)) ⟨0, by omega⟩ ⟨n₄, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1)) ≤
      walkSeries K₂ ρ₁ +
        ∑' k : ℕ,
          (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₄ + 1, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1) := by
    rw [walkSeries_def, walkSeries_def, ← hsum1.tsum_add hsum_g2, ← hsum2.tsum_add hsum_g1]
    exact (hsum1.add hsum_g2).tsum_le_tsum hpoint (hsum2.add hsum_g1)
  have hseries_lt :
      (∑' s : ℕ,
        (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₄ + 1, by omega⟩ (s + 1) : ℝ) /
          ρ₁ ^ (s + 1)) <
      ∑' s : ℕ,
        (crossingWalkCount (pathGraph (n₃ + 1)) ⟨0, by omega⟩ ⟨n₄, by omega⟩ (s + 1) : ℝ) /
          ρ₁ ^ (s + 1) := by
    simpa only [one_mul, Nat.add_sub_cancel] using
      mul_crossingWalkSeries_lt_crossingWalkSeries (c := 1) (b := 167 / 100) (x₀ := 57 / 5)
        (m := n₁) (n := n₃ + 1) (ℓ := n₄ + 1)
        one_pos (by omega) (by omega) (by omega) (by omega)
        hsqrt_n1 hx₀_lt (by norm_num) hexp (by norm_num)
  have hws : walkSeries K₁ ρ₁ < walkSeries K₂ ρ₁ := by linarith
  exact graphSpectralRadius_join_lt_of_walkSeries_lt_at_left hcard hρK₂ hws

end ShiftTwo

/-! ### 4. Three-Path Outward Shift Inequality -/

section ShiftThree

/-- Shifting two vertices from `pathGraph n₁` and one vertex from `pathGraph n₅` into
`pathGraph n₂`, `pathGraph n₃`, and `pathGraph n₄` strictly increases the spectral radius of the
join with `H` when `n₂ + 3 ≤ n₁`, `n₃ ≤ n₂`, `n₄ ≤ n₃`, `n₅ ≤ n₄`, `1 ≤ n₅`, and
`310 ≤ |W| + n₁ + n₂ + n₃ + n₄ + n₅`. -/
theorem graphSpectralRadius_join_pathShiftThree_lt {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] (H : SimpleGraph V) (T : SimpleGraph W) {n₁ n₂ n₃ n₄ n₅ : ℕ}
    (h12 : n₂ + 3 ≤ n₁) (h23 : n₃ ≤ n₂) (h34 : n₄ ≤ n₃) (h45 : n₅ ≤ n₄) (h5 : 1 ≤ n₅)
    (hsize : 310 ≤ Fintype.card W + (n₁ + n₂ + n₃ + n₄ + n₅)) :
    graphSpectralRadius
        (H.join (((((pathGraph n₁ ⊕g pathGraph n₂) ⊕g pathGraph n₃) ⊕g pathGraph n₄) ⊕g
          pathGraph n₅) ⊕g T)) <
      graphSpectralRadius
        (H.join (((((pathGraph (n₁ - 2) ⊕g pathGraph (n₂ + 1)) ⊕g pathGraph (n₃ + 1)) ⊕g
          pathGraph (n₄ + 1)) ⊕g pathGraph (n₅ - 1)) ⊕g T)) := by
  let K₁ := ((((pathGraph n₁ ⊕g pathGraph n₂) ⊕g pathGraph n₃) ⊕g pathGraph n₄) ⊕g
    pathGraph n₅) ⊕g T
  let K₂ := ((((pathGraph (n₁ - 2) ⊕g pathGraph (n₂ + 1)) ⊕g pathGraph (n₃ + 1)) ⊕g
    pathGraph (n₄ + 1)) ⊕g pathGraph (n₅ - 1)) ⊕g T
  let ρ₁ := graphSpectralRadius (H.join K₁)
  have hne₁ : Nonempty (((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) ⊕ Fin n₅) ⊕ W) :=
    ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨0, by omega⟩))))⟩
  have hne₂ : Nonempty (((((Fin (n₁ - 2) ⊕ Fin (n₂ + 1)) ⊕ Fin (n₃ + 1)) ⊕ Fin (n₄ + 1)) ⊕
      Fin (n₅ - 1)) ⊕ W) :=
    ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))⟩
  have hcard : Fintype.card (((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) ⊕ Fin n₅) ⊕ W) =
      Fintype.card (((((Fin (n₁ - 2) ⊕ Fin (n₂ + 1)) ⊕ Fin (n₃ + 1)) ⊕ Fin (n₄ + 1)) ⊕
        Fin (n₅ - 1)) ⊕ W) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hcard_eq : Fintype.card (((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄) ⊕ Fin n₅) ⊕ W) =
      Fintype.card W + (n₁ + n₂ + n₃ + n₄ + n₅) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsqrt_card : Real.sqrt ((Fintype.card W + (n₁ + n₂ + n₃ + n₄ + n₅) : ℕ) : ℝ) ≤ ρ₁ := by
    simpa [hcard_eq] using sqrt_card_le_graphSpectralRadius_join H K₁
  obtain ⟨hsqrt_n1, hx₀_lt, h310_sq, h5_sq⟩ :=
    join_spectralRadius_lower_bounds hsqrt_card hsize (by omega : n₁ ≤ _)
      (by omega : 5 * n₅ + 3 ≤ _) (by norm_num : (0 : ℝ) ≤ 88 / 5) (by norm_num)
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have hρ₁_gt2 : 2 < ρ₁ := by linarith
  have hexp : Real.exp (2 * ((n₅ + 1 : ℕ) : ℝ) / ρ₁ ^ 2) < 3 / 2 := by
    have harg : 2 * ((n₅ + 1 : ℕ) : ℝ) / ρ₁ ^ 2 ≤ 403 / 1000 := by
      rw [div_le_iff₀ (sq_pos_of_pos hρ₁_pos)]
      push_cast at h310_sq h5_sq ⊢
      linarith
    exact (Real.exp_le_exp.mpr harg).trans_lt exp_0403_lt
  have hT_lt : graphSpectralRadius T < ρ₁ :=
    graphSpectralRadius_right_lt_join_sum H _ T
  have hρK₂ : graphSpectralRadius K₂ < ρ₁ := by
    change graphSpectralRadius (((((pathGraph (n₁ - 2) ⊕g pathGraph (n₂ + 1)) ⊕g
      pathGraph (n₃ + 1)) ⊕g pathGraph (n₄ + 1)) ⊕g pathGraph (n₅ - 1)) ⊕g T) < ρ₁
    simp only [graphSpectralRadius_sum]
    exact max_lt (max_lt (max_lt (max_lt (max_lt
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2)
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2))
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2))
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2))
      ((graphSpectralRadius_pathGraph_lt_two _).trans hρ₁_gt2)) hT_lt
  have hsum1 : Summable fun k : ℕ ↦ (walkCount K₁ (k + 1) : ℝ) / ρ₁ ^ (k + 1) :=
    summable_walkCount_div_pow K₁ (graphSpectralRadius_lt_join_right H K₁)
  have hsum2 : Summable fun k : ℕ ↦ (walkCount K₂ (k + 1) : ℝ) / ρ₁ ^ (k + 1) :=
    summable_walkCount_div_pow K₂ hρK₂
  have hsum_g1 : Summable fun k : ℕ ↦
      (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) : ℝ) /
        ρ₁ ^ (k + 1) :=
    summable_crossingWalkCount_pathGraph _ _ hρ₁_gt2
  have hsum_g2 : Summable fun k : ℕ ↦
      (crossingWalkCount (pathGraph (n₄ + 1)) ⟨0, by omega⟩ ⟨n₅, by omega⟩ (k + 1) : ℝ) /
        ρ₁ ^ (k + 1) :=
    summable_crossingWalkCount_pathGraph _ _ hρ₁_gt2
  have hpoint : ∀ k : ℕ,
      (walkCount K₁ (k + 1) : ℝ) / ρ₁ ^ (k + 1) +
          (crossingWalkCount (pathGraph (n₄ + 1)) ⟨0, by omega⟩ ⟨n₅, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1) ≤
        (walkCount K₂ (k + 1) : ℝ) / ρ₁ ^ (k + 1) +
          2 * ((crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1)) := by
    intro k
    have hs1 := walkCount_pathGraph_sum_eq_add_crossing (n₁ := n₁) (n₂ := n₂) (ℓ := k + 1)
      (by omega) (Nat.succ_pos k)
    have hs2 := walkCount_pathGraph_sum_eq_add_crossing (n₁ := n₁ - 1) (n₂ := n₃) (ℓ := k + 1)
      (by omega) (Nat.succ_pos k)
    have hs3 := walkCount_pathGraph_sum_eq_add_crossing (n₁ := n₄ + 1) (n₂ := n₅ - 1) (ℓ := k + 1)
      (by omega) (Nat.succ_pos k)
    have hv3 : (⟨(n₅ - 1) + 1, by omega⟩ : Fin (n₄ + 1)) = ⟨n₅, by omega⟩ :=
      Fin.ext (Nat.sub_add_cancel h5)
    rw [show (n₁ - 1) - 1 = n₁ - 2 by omega] at hs2
    rw [hv3] at hs3
    rw [show (n₄ + 1) - 1 = n₄ by omega, show (n₅ - 1) + 1 = n₅ by omega] at hs3
    have hanti1 : crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₂ + 1, by omega⟩ (k + 1) ≤
        crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) :=
      crossingWalkCount_pathGraph_zero_anti (by omega) (by omega)
    have hanti2 :
        crossingWalkCount (pathGraph (n₁ - 1)) ⟨0, by omega⟩ ⟨n₃ + 1, by omega⟩ (k + 1) ≤
          crossingWalkCount (pathGraph (n₁ - 1)) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) :=
      crossingWalkCount_pathGraph_zero_anti (by omega) (by omega)
    have hmono2 :
        crossingWalkCount (pathGraph (n₁ - 1)) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) ≤
          crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) :=
      crossingWalkCount_pathGraph_mono (by omega) (by omega)
    have hnat : walkCount K₁ (k + 1) +
          crossingWalkCount (pathGraph (n₄ + 1)) ⟨0, by omega⟩ ⟨n₅, by omega⟩ (k + 1) ≤
        walkCount K₂ (k + 1) +
          2 * crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) := by
      simp only [K₁, K₂, walkCount_sum] at hs1 hs2 hs3 ⊢
      omega
    have hreal : (walkCount K₁ (k + 1) : ℝ) +
          (crossingWalkCount (pathGraph (n₄ + 1)) ⟨0, by omega⟩ ⟨n₅, by omega⟩ (k + 1) : ℝ) ≤
        (walkCount K₂ (k + 1) : ℝ) +
          2 * (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) : ℝ) := by
      exact_mod_cast hnat
    have hpow : 0 < ρ₁ ^ (k + 1) := pow_pos hρ₁_pos _
    rw [mul_div_assoc', ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hreal hpow.le
  have htsum_le : walkSeries K₁ ρ₁ +
        (∑' k : ℕ,
          (crossingWalkCount (pathGraph (n₄ + 1)) ⟨0, by omega⟩ ⟨n₅, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1)) ≤
      walkSeries K₂ ρ₁ +
        2 * ∑' k : ℕ,
          (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (k + 1) : ℝ) /
            ρ₁ ^ (k + 1) := by
    rw [walkSeries_def, walkSeries_def, ← hsum1.tsum_add hsum_g2, ← tsum_mul_left,
      ← hsum2.tsum_add (hsum_g1.mul_left 2)]
    exact (hsum1.add hsum_g2).tsum_le_tsum hpoint (hsum2.add (hsum_g1.mul_left 2))
  have hseries_lt :
      2 * (∑' s : ℕ,
        (crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₅ + 1, by omega⟩ (s + 1) : ℝ) /
          ρ₁ ^ (s + 1)) <
      ∑' s : ℕ,
        (crossingWalkCount (pathGraph (n₄ + 1)) ⟨0, by omega⟩ ⟨n₅, by omega⟩ (s + 1) : ℝ) /
          ρ₁ ^ (s + 1) := by
    simpa only [Nat.add_sub_cancel] using
      mul_crossingWalkSeries_lt_crossingWalkSeries (c := 2) (b := 3 / 2) (x₀ := 88 / 5)
        (m := n₁) (n := n₄ + 1) (ℓ := n₅ + 1)
        (by norm_num) (by omega) (by omega) (by omega) (by omega)
        hsqrt_n1 hx₀_lt (by norm_num) hexp (by norm_num)
  have hws : walkSeries K₁ ρ₁ < walkSeries K₂ ρ₁ := by linarith
  exact graphSpectralRadius_join_lt_of_walkSeries_lt_at_left hcard hρK₂ hws

end ShiftThree

end Papers.arxiv_2601_00621
