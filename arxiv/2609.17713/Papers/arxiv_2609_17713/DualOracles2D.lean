module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.DualRegion2DSolver

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Convex Optimization Oracles via `DualQ` Directional Derivatives

Provides `oracleVertTimed` (deciding whether a global minimum on `R` lies in `u ≤ u0` or
`u0 ≤ u`) and `oracleLineTimed` (deciding whether a global minimum on `R` lies in
`v ≤ α * u + γ` or `α * u + γ ≤ v`) in `O(rem.length + R.cutsLo.length + R.cutsHi.length + 1)`
elementary steps.
-/

public section

namespace Papers.arxiv_2609_17713

/-! ### `DualQ` Interval Helpers & Convexity Lemmas -/

/-- Nonemptiness test on `Option DualQ × Option DualQ`. -/
@[expose] def nonEmptyBoolDQ : Option DualQ → Option DualQ → Bool
  | some a, some b => decide (a ≤ b)
  | _, _ => true

/-- Pick an element in `Option DualQ × Option DualQ` when nonempty. -/
@[expose] def pickInIntervalDQ : Option DualQ → Option DualQ → DualQ
  | none, none => 0
  | some l, none => l
  | none, some h => h
  | some l, some _ => l

theorem nonEmptyBoolDQ_iff {lo hi : Option DualQ} :
    nonEmptyBoolDQ lo hi = true ↔ ∃ x : DualQ, InInterval lo hi x := by
  cases lo with
  | none =>
      cases hi with
      | none => exact ⟨fun _ ↦ ⟨0, by simp [InInterval_def]⟩, fun _ ↦ rfl⟩
      | some h => exact ⟨fun _ ↦ ⟨h, by simp [InInterval_def]⟩, fun _ ↦ rfl⟩
  | some l =>
      cases hi with
      | none => exact ⟨fun _ ↦ ⟨l, by simp [InInterval_def]⟩, fun _ ↦ rfl⟩
      | some h =>
          simp only [nonEmptyBoolDQ, decide_eq_true_eq]
          constructor
          · intro hlh
            exact ⟨l, fun _ ha ↦ by injection ha with ha'; exact le_of_eq ha'.symm,
              fun _ hb ↦ by injection hb with hb'; exact hb' ▸ hlh⟩
          · rintro ⟨x, hx1, hx2⟩
            exact le_trans (hx1 l rfl) (hx2 h rfl)

theorem inInterval_pickInIntervalDQ {lo hi : Option DualQ}
    (hne : ∃ x : DualQ, InInterval lo hi x) :
    InInterval lo hi (pickInIntervalDQ lo hi) := by
  cases lo with
  | none =>
      cases hi with
      | none => simp [InInterval_def, pickInIntervalDQ]
      | some h => exact ⟨fun _ h' ↦ by simp at h', fun _ h' ↦ by
          injection h' with h''; exact le_of_eq h''⟩
  | some l =>
      cases hi with
      | none => exact ⟨fun _ h' ↦ by injection h' with h''; exact le_of_eq h''.symm,
          fun _ h' ↦ by simp at h'⟩
      | some h =>
          rcases hne with ⟨x, hx1, hx2⟩
          exact ⟨fun _ h' ↦ by injection h' with h''; exact le_of_eq h''.symm,
            fun _ h' ↦ by injection h' with h''; exact h'' ▸ le_trans (hx1 l rfl) (hx2 h rfl)⟩

private lemma evalObj2D_convex (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ))
    {u0 v0 u1 v1 t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    evalObj2D cConst cU cV terms ((1 - t) * u0 + t * u1) ((1 - t) * v0 + t * v1) ≤
      (1 - t) * evalObj2D cConst cU cV terms u0 v0 +
      t * evalObj2D cConst cU cV terms u1 v1 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hsum : ∀ ts : List (ℚ × ℚ × ℚ),
      (ts.map fun a ↦ max 0 (a.1 - a.2.1 * ((1 - t) * u0 + t * u1) -
        a.2.2 * ((1 - t) * v0 + t * v1))).sum ≤
      (1 - t) * (ts.map fun a ↦ max 0 (a.1 - a.2.1 * u0 - a.2.2 * v0)).sum +
      t * (ts.map fun a ↦ max 0 (a.1 - a.2.1 * u1 - a.2.2 * v1)).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hlin : a.1 - a.2.1 * ((1 - t) * u0 + t * u1) - a.2.2 * ((1 - t) * v0 + t * v1) =
            (1 - t) * (a.1 - a.2.1 * u0 - a.2.2 * v0) +
            t * (a.1 - a.2.1 * u1 - a.2.2 * v1) := by ring
        have hterm : max 0 (a.1 - a.2.1 * ((1 - t) * u0 + t * u1) -
            a.2.2 * ((1 - t) * v0 + t * v1)) ≤
            (1 - t) * max 0 (a.1 - a.2.1 * u0 - a.2.2 * v0) +
            t * max 0 (a.1 - a.2.1 * u1 - a.2.2 * v1) := by
          rw [hlin]
          apply max_le
          · positivity
          · exact add_le_add
              (mul_le_mul_of_nonneg_left (le_max_right _ _) h1t)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        linarith [hterm, ih]
  have heq : cConst + cU * ((1 - t) * u0 + t * u1) + cV * ((1 - t) * v0 + t * v1) =
      (1 - t) * (cConst + cU * u0 + cV * v0) + t * (cConst + cU * u1 + cV * v1) := by ring
  have hts := hsum terms
  simp only [evalObj2D_def]
  linarith [hts, heq]

private lemma inIntervalQ_convex {lo hi : Option ℚ} {u0 u1 t : ℚ}
    (h0 : InIntervalQ lo hi u0) (h1 : InIntervalQ lo hi u1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InIntervalQ lo hi ((1 - t) * u0 + t * u1) := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨fun l hl ↦ ?_, fun h hh ↦ ?_⟩
  · have := h0.1 l hl; have := h1.1 l hl; nlinarith
  · have := h0.2 h hh; have := h1.2 h hh; nlinarith

private lemma region2D_convex {R : Region2D} {u0 v0 u1 v1 t : ℚ}
    (h0 : R.InRegion u0 v0) (h1 : R.InRegion u1 v1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    R.InRegion ((1 - t) * u0 + t * u1) ((1 - t) * v0 + t * v1) := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨inIntervalQ_convex h0.1 h1.1 ht0 ht1, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have := h0.2.1 c hc; have := h1.2.1 c hc; nlinarith
  · have := h0.2.2 c hc; have := h1.2.2 c hc; nlinarith

private lemma eval_cut_affine (c : ℚ × ℚ) (u : DualQ) (δ : ℚ) :
    DualQ.eval δ (DualQ.scale c.1 u + ⟨c.2, 0⟩) = c.1 * DualQ.eval δ u + c.2 := by
  rw [DualQ.eval_add, DualQ.eval_scale]
  simp [DualQ.eval_def]

private lemma inRegionDQ_iff_eval {R : Region2D} {u v : DualQ} :
    R.InRegionDQ u v ↔
      ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ →
        R.InRegion (DualQ.eval δ u) (DualQ.eval δ v) := by
  have hev_aff : ∀ (c : ℚ × ℚ) (δ : ℚ),
      DualQ.eval δ (DualQ.scale c.1 u + ⟨c.2, 0⟩) = c.1 * DualQ.eval δ u + c.2 := by
    intro c δ
    rw [DualQ.eval_add, DualQ.eval_scale]
    simp only [DualQ.eval_def, mul_zero, add_zero]
  have hcLo : (∀ c ∈ R.cutsLo, DualQ.scale c.1 u + ⟨c.2, 0⟩ ≤ v) ↔
      ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ →
        ∀ c ∈ R.cutsLo, c.1 * DualQ.eval δ u + c.2 ≤ DualQ.eval δ v := by
    let L := R.cutsLo.map fun c ↦ (DualQ.scale c.1 u + ⟨c.2, 0⟩, v)
    obtain ⟨δ₀, hδ0, hiff⟩ := DualQ.exists_pos_eval_iff L
    constructor
    · intro h
      refine ⟨δ₀, hδ0, fun δ hpos hlt c hc ↦ ?_⟩
      have hp : (DualQ.scale c.1 u + ⟨c.2, 0⟩, v) ∈ L := List.mem_map.mpr ⟨c, hc, rfl⟩
      have h1 := (hiff δ hpos hlt _ hp).2.mp (h c hc)
      rw [hev_aff c δ] at h1
      exact h1
    · rintro ⟨δ₁, hδ1, h⟩ c hc
      let δ := min δ₀ δ₁ / 2
      have hpos : 0 < δ := by positivity
      have hlt0 : δ < δ₀ := lt_of_lt_of_le (half_lt_self (lt_min hδ0 hδ1)) (min_le_left _ _)
      have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ0 hδ1)) (min_le_right _ _)
      have h1 : DualQ.eval δ (DualQ.scale c.1 u + ⟨c.2, 0⟩) ≤ DualQ.eval δ v := by
        rw [hev_aff c δ]; exact h δ hpos hlt1 c hc
      have hp : (DualQ.scale c.1 u + ⟨c.2, 0⟩, v) ∈ L := List.mem_map.mpr ⟨c, hc, rfl⟩
      exact (hiff δ hpos hlt0 _ hp).2.mpr h1
  have hcHi : (∀ c ∈ R.cutsHi, v ≤ DualQ.scale c.1 u + ⟨c.2, 0⟩) ↔
      ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ →
        ∀ c ∈ R.cutsHi, DualQ.eval δ v ≤ c.1 * DualQ.eval δ u + c.2 := by
    let L := R.cutsHi.map fun c ↦ (v, DualQ.scale c.1 u + ⟨c.2, 0⟩)
    obtain ⟨δ₀, hδ0, hiff⟩ := DualQ.exists_pos_eval_iff L
    constructor
    · intro h
      refine ⟨δ₀, hδ0, fun δ hpos hlt c hc ↦ ?_⟩
      have hp : (v, DualQ.scale c.1 u + ⟨c.2, 0⟩) ∈ L := List.mem_map.mpr ⟨c, hc, rfl⟩
      have h1 := (hiff δ hpos hlt _ hp).2.mp (h c hc)
      rw [hev_aff c δ] at h1
      exact h1
    · rintro ⟨δ₁, hδ1, h⟩ c hc
      let δ := min δ₀ δ₁ / 2
      have hpos : 0 < δ := by positivity
      have hlt0 : δ < δ₀ := lt_of_lt_of_le (half_lt_self (lt_min hδ0 hδ1)) (min_le_left _ _)
      have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ0 hδ1)) (min_le_right _ _)
      have h1 : DualQ.eval δ v ≤ DualQ.eval δ (DualQ.scale c.1 u + ⟨c.2, 0⟩) := by
        rw [hev_aff c δ]; exact h δ hpos hlt1 c hc
      have hp : (v, DualQ.scale c.1 u + ⟨c.2, 0⟩) ∈ L := List.mem_map.mpr ⟨c, hc, rfl⟩
      exact (hiff δ hpos hlt0 _ hp).2.mpr h1
  constructor
  · rintro ⟨hi, hl, hh⟩
    obtain ⟨δ₁, h1, hu1⟩ := inIntervalQ_iff_eval.mp hi
    obtain ⟨δ₂, h2, hu2⟩ := hcLo.mp hl
    obtain ⟨δ₃, h3, hu3⟩ := hcHi.mp hh
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min h1 (lt_min h2 h3), fun δ hpos hlt ↦ ⟨?_, ?_, ?_⟩⟩
    · exact hu1 δ hpos (lt_of_lt_of_le hlt (min_le_left _ _))
    · exact hu2 δ hpos (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _)))
    · exact hu3 δ hpos (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _)))
  · rintro ⟨δ₀, hδ0, h⟩
    refine ⟨?_, ?_, ?_⟩
    · exact inIntervalQ_iff_eval.mpr ⟨δ₀, hδ0, fun δ hpos hlt ↦ (h δ hpos hlt).1⟩
    · exact hcLo.mpr ⟨δ₀, hδ0, fun δ hpos hlt ↦ (h δ hpos hlt).2.1⟩
    · exact hcHi.mpr ⟨δ₀, hδ0, fun δ hpos hlt ↦ (h δ hpos hlt).2.2⟩

private lemma inRegionDQ_of_inRegion_segment {R : Region2D} {u0 v0 u1 v1 d : ℚ}
    (h0 : R.InRegion u0 v0) (h1 : R.InRegion u1 v1) (hd : 0 < d) :
    R.InRegionDQ ⟨u0, (u1 - u0) / d⟩ ⟨v0, (v1 - v0) / d⟩ := by
  refine inRegionDQ_iff_eval.mpr ⟨d, hd, fun δ hpos hlt ↦ ?_⟩
  let t := δ / d
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (le_of_lt hlt)
  have hu : DualQ.eval δ ⟨u0, (u1 - u0) / d⟩ = (1 - t) * u0 + t * u1 := by
    simp only [DualQ.eval_def, t]; field_simp [ne_of_gt hd]; ring
  have hv : DualQ.eval δ ⟨v0, (v1 - v0) / d⟩ = (1 - t) * v0 + t * v1 := by
    simp only [DualQ.eval_def, t]; field_simp [ne_of_gt hd]; ring
  rw [hu, hv]
  exact region2D_convex h0 h1 ht0 ht1

private lemma inInterval_liftOpt_of_inIntervalQ {lo hi : Option ℚ} {u0 : ℚ}
    (hu : InIntervalQ lo hi u0) :
    InInterval (liftOptDQ lo) (liftOptDQ hi) ⟨u0, 0⟩ :=
  inInterval_liftOptDQ.mpr ⟨fun l hl ↦ by
      rcases eq_or_lt_of_le (hu.1 l hl) with heq | hlt
      · exact Or.inr ⟨heq, le_rfl⟩
      · exact Or.inl hlt,
    fun h hh ↦ by
      rcases eq_or_lt_of_le (hu.2 h hh) with heq | hlt
      · exact Or.inr ⟨heq, le_rfl⟩
      · exact Or.inl hlt⟩

private lemma inRegion_of_inRegionDQ_pure {R : Region2D} {u v : ℚ}
    (hR : R.InRegion u v) :
    R.InRegionDQ ⟨u, 0⟩ ⟨v, 0⟩ := by
  refine ⟨inInterval_liftOpt_of_inIntervalQ hR.1, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hle := hR.2.1 c hc
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨by simpa using heq, by simp⟩
    · exact Or.inl (by simpa using hlt)
  · have hle := hR.2.2 c hc
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨by simpa using heq, by simp⟩
    · exact Or.inl (by simpa using hlt)

private lemma inIntervalQ_of_inRegionDQ_val {R : Region2D} {u v : DualQ}
    (hR : R.InRegionDQ u v) :
    R.InRegion u.val v.val := by
  refine ⟨⟨fun l hl ↦ ?_, fun h hh ↦ ?_⟩, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hle := (inInterval_liftOptDQ.mp hR.1).1 l hl
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · have hle := (inInterval_liftOptDQ.mp hR.1).2 h hh
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · have hle := hR.2.1 c hc
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt (by simpa using hlt)
    · exact le_of_eq (by simpa using heq)
  · have hle := hR.2.2 c hc
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt (by simpa using hlt)
    · exact le_of_eq (by simpa using heq)

private lemma dualQ_max_zero_val (x : DualQ) : (max (0 : DualQ) x).val = max 0 x.val := by
  by_cases h0 : (0 : DualQ) ≤ x
  · have hv0 : 0 ≤ x.val := by
      rcases h0 with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    rw [max_eq_right h0, max_eq_right hv0]
  · have hlt : x < 0 := lt_of_not_ge h0
    have hv0 : x.val ≤ 0 := by
      rcases hlt with hlt' | ⟨heq, _⟩
      · exact le_of_lt hlt'
      · exact le_of_eq heq
    rw [max_eq_left (le_of_lt hlt), max_eq_left hv0]
    rfl

private lemma evalObj2DDQ_val_general (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ))
    (u v : DualQ) :
    (evalObj2DDQ cConst cU cV terms u v).val = evalObj2D cConst cU cV terms u.val v.val := by
  have hsum : ∀ l : List (ℚ × ℚ × ℚ),
      ((l.map fun t : ℚ × ℚ × ℚ ↦ max (0 : DualQ)
        ((⟨t.1, 0⟩ : DualQ) - DualQ.scale t.2.1 u - DualQ.scale t.2.2 v)).foldl (· + ·) 0).val =
      (l.map fun t : ℚ × ℚ × ℚ ↦ max 0 (t.1 - t.2.1 * u.val - t.2.2 * v.val)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.map_cons, foldl_add_cons, DualQ.add_val, ih, List.map_cons, List.sum_cons,
          dualQ_max_zero_val]
        simp
  have h := hsum terms
  simp only [evalObj2DDQ_def, DualQ.add_val, DualQ.scale_val, evalObj2D_def]
  linarith

private lemma vertSliceTerms_val_eq (cV : ℚ) (terms : List (ℚ × ℚ × ℚ)) (u0 : ℚ) (u : DualQ)
    (hu : u.val = u0) :
    ∀ v : ℚ, (evalObj1D cV (vertSliceTerms terms u) ⟨v, 0⟩).val =
      evalObj2D 0 0 cV terms u0 v := by
  intro v
  have hsum : ∀ l : List (ℚ × ℚ × ℚ),
      ((l.map fun t : ℚ × ℚ × ℚ ↦ max (0 : DualQ)
        (((⟨t.1, 0⟩ : DualQ) - DualQ.scale t.2.1 u) - DualQ.scale t.2.2 ⟨v, 0⟩)).foldl
          (· + ·) 0).val =
      (l.map fun t : ℚ × ℚ × ℚ ↦ max 0 (t.1 - t.2.1 * u0 - t.2.2 * v)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.map_cons, foldl_add_cons, DualQ.add_val, ih, List.map_cons, List.sum_cons,
          dualQ_max_zero_val]
        simp [hu]
  rw [evalObj1D_def, vertSliceTerms_def, List.map_map]
  simp only [Function.comp_def, DualQ.add_val, DualQ.scale_val]
  rw [hsum terms]
  simp [evalObj2D_def]

private lemma lineSliceTerms_val_eq (cU cV α : ℚ) (terms : List (ℚ × ℚ × ℚ)) (γ : DualQ) :
    ∀ u : ℚ, (evalObj1D (cU + cV * α) (lineSliceTerms terms α γ) ⟨u, 0⟩).val =
      evalObj2D 0 cU cV terms u (α * u + γ.val) - cV * γ.val := by
  intro u
  have hsum : ∀ l : List (ℚ × ℚ × ℚ),
      ((l.map fun t : ℚ × ℚ × ℚ ↦ max (0 : DualQ)
        (((⟨t.1, 0⟩ : DualQ) - DualQ.scale t.2.2 γ) -
          DualQ.scale (t.2.1 + t.2.2 * α) ⟨u, 0⟩)).foldl (· + ·) 0).val =
      (l.map fun t : ℚ × ℚ × ℚ ↦ max 0 (t.1 - t.2.1 * u - t.2.2 * (α * u + γ.val))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.map_cons, foldl_add_cons, DualQ.add_val, ih, List.map_cons, List.sum_cons,
          dualQ_max_zero_val]
        have hx : (((⟨a.1, 0⟩ : DualQ) - DualQ.scale a.2.2 γ) -
            DualQ.scale (a.2.1 + a.2.2 * α) ⟨u, 0⟩).val =
            a.1 - a.2.1 * u - a.2.2 * (α * u + γ.val) := by
          simp; ring
        rw [hx]
  have heq : (cU + cV * α) * u = 0 + cU * u + cV * (α * u + γ.val) - cV * γ.val := by ring
  rw [evalObj1D_def, lineSliceTerms_def, List.map_map, DualQ.add_val, DualQ.scale_val]
  simp only [Function.comp_def, evalObj2D_def, zero_add]
  rw [hsum terms]
  linarith [heq]

/-! ### Vertical Dual Oracle (`oracleVertTimed`) -/

/-- Test upper `u`-bound against `u0` for feasibility of `u0 + δ`. -/
@[expose] def optHiAllowsRight (uHi : Option ℚ) (u0 : ℚ) : Bool :=
  match uHi with
  | none => true
  | some h => decide (u0 < h)

/-- Core vertical-oracle computation once `InIntervalQ R.uLo R.uHi u0` holds. -/
@[expose] def oracleVertCoreTimed (cConst cU cV : ℚ) (R : Region2D) (rem : List (ℚ × ℚ × ℚ))
    (u0 : ℚ) : Timed Bool :=
  let u0DQ : DualQ := ⟨u0, 0⟩
  let uPlusDQ : DualQ := ⟨u0, 1⟩
  (R.vBoundsDQTimed u0DQ).bind fun vb0 ↦
    (R.vBoundsDQTimed uPlusDQ).bind fun vbP ↦
      if !(optHiAllowsRight R.uHi u0 && nonEmptyBoolDQ vbP.1 vbP.2) then
        Timed.pure true
      else
        (min1DLexTimed cV (vertSliceTerms rem u0DQ) vb0.1 vb0.2).bind fun res0 ↦
          (min1DLexTimed cV (vertSliceTerms rem uPlusDQ) vbP.1 vbP.2).bind fun resP ↦
            let val0 := ⟨cConst, 0⟩ + DualQ.scale cU u0DQ + res0.2
            let valP := ⟨cConst, 0⟩ + DualQ.scale cU uPlusDQ + resP.2
            Timed.pure (decide (val0 ≤ valP)) |>.tick 1

/-- Vertical 1D-oracle deciding whether a global minimum of `evalObj2D cConst cU cV rem`
over valid `R` lies in `u ≤ u0` (`true`) or `u0 ≤ u` (`false`), in
`O(rem.length + R.cutsLo.length + R.cutsHi.length + 1)` steps. -/
@[expose] def oracleVertTimed (cConst cU cV : ℚ) (R : Region2D) (rem : List (ℚ × ℚ × ℚ))
    (u0 : ℚ) : Timed Bool :=
  let loBad := match R.uLo with | some l => decide (u0 < l) | none => false
  if loBad then Timed.pure false |>.tick 1
  else
    let hiBad := match R.uHi with | some h => decide (h ≤ u0) | none => false
    if hiBad then Timed.pure true |>.tick 1
    else oracleVertCoreTimed cConst cU cV R rem u0

private lemma oracleVertCoreTimed_steps_le (cConst cU cV : ℚ) (R : Region2D)
    (rem : List (ℚ × ℚ × ℚ)) (u0 : ℚ) :
    (oracleVertCoreTimed cConst cU cV R rem u0).steps ≤
      4040 * rem.length + 2 * (R.cutsLo.length + R.cutsHi.length) + 23 := by
  dsimp only [oracleVertCoreTimed]
  simp only [Timed.bind_steps, Region2D.vBoundsDQTimed_steps]
  split_ifs
  · simp [Timed.pure_steps]; omega
  · have h1 := min1DLexTimed_steps_le cV (vertSliceTerms rem ⟨u0, 0⟩)
      (R.vBoundsDQTimed ⟨u0, 0⟩).val.1 (R.vBoundsDQTimed ⟨u0, 0⟩).val.2
    have h2 := min1DLexTimed_steps_le cV (vertSliceTerms rem ⟨u0, 1⟩)
      (R.vBoundsDQTimed ⟨u0, 1⟩).val.1 (R.vBoundsDQTimed ⟨u0, 1⟩).val.2
    have hl1 : (vertSliceTerms rem ⟨u0, 0⟩).length = rem.length := by simp [vertSliceTerms_def]
    have hl2 : (vertSliceTerms rem ⟨u0, 1⟩).length = rem.length := by simp [vertSliceTerms_def]
    rw [hl1] at h1; rw [hl2] at h2
    simp only [Timed.bind_steps, Timed.tick_steps, Timed.pure_steps]
    omega

theorem oracleVertTimed_steps_le (cConst cU cV : ℚ) (R : Region2D) (rem : List (ℚ × ℚ × ℚ))
    (u0 : ℚ) :
    (oracleVertTimed cConst cU cV R rem u0).steps ≤
      4040 * rem.length + 2 * (R.cutsLo.length + R.cutsHi.length) + 23 := by
  have hcore := oracleVertCoreTimed_steps_le cConst cU cV R rem u0
  dsimp only [oracleVertTimed]
  split_ifs
  · simp [Timed.tick_steps, Timed.pure_steps]
  · simp [Timed.tick_steps, Timed.pure_steps]
  · exact hcore

private lemma vBounds_none_lo_iff {R : Region2D} {u : DualQ}
    (hnone : (R.vBoundsDQTimed u).val.1 = none) : R.cutsLo = [] := by
  have haux : ∀ (l : List (ℚ × ℚ)) (x : DualQ),
      l.foldl (fun acc c ↦
        let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
        match acc with | none => some val | some m => some (max m val)) (some x) ≠ none := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons b bs ih =>
        intro x
        simpa [List.foldl_cons] using ih (max x (DualQ.scale b.1 u + ⟨b.2, 0⟩))
  cases hc : R.cutsLo with
  | nil => rfl
  | cons a as =>
      exfalso
      have hne : (R.vBoundsDQTimed u).val.1 ≠ none := by
        simp only [Region2D.vBoundsDQTimed_def, Timed.tick_val, Timed.pure_val, hc,
          List.foldl_cons]
        exact haux as (DualQ.scale a.1 u + ⟨a.2, 0⟩)
      exact hne hnone

private lemma vBounds_none_hi_iff {R : Region2D} {u : DualQ}
    (hnone : (R.vBoundsDQTimed u).val.2 = none) : R.cutsHi = [] := by
  have haux : ∀ (l : List (ℚ × ℚ)) (x : DualQ),
      l.foldl (fun acc c ↦
        let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
        match acc with | none => some val | some m => some (min m val)) (some x) ≠ none := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons b bs ih =>
        intro x
        simpa [List.foldl_cons] using ih (min x (DualQ.scale b.1 u + ⟨b.2, 0⟩))
  cases hc : R.cutsHi with
  | nil => rfl
  | cons a as =>
      exfalso
      have hne : (R.vBoundsDQTimed u).val.2 ≠ none := by
        simp only [Region2D.vBoundsDQTimed_def, Timed.tick_val, Timed.pure_val, hc,
          List.foldl_cons]
        exact haux as (DualQ.scale a.1 u + ⟨a.2, 0⟩)
      exact hne hnone

private lemma oracleVertCoreTimed_spec {cConst cU cV : ℚ} {R : Region2D} (hR : RegionValid R)
    {rem : List (ℚ × ℚ × ℚ)}
    (hbdd : ∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v)
    {u0 : ℚ} (hu0 : InIntervalQ R.uLo R.uHi u0) :
    let b := (oracleVertCoreTimed cConst cU cV R rem u0).val
    (b = true → ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ u₀ ≤ u0) ∧
    (b = false → ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ u0 ≤ u₀) ∧
    (b = true → ∀ u v : ℚ, R.InRegion u v → ∃ u' v' : ℚ,
      R.InRegion u' v' ∧ u' ≤ u0 ∧
      evalObj2D cConst cU cV rem u' v' ≤ evalObj2D cConst cU cV rem u v) ∧
    (b = false → ∀ u v : ℚ, R.InRegion u v → ∃ u' v' : ℚ,
      R.InRegion u' v' ∧ u0 ≤ u' ∧
      evalObj2D cConst cU cV rem u' v' ≤ evalObj2D cConst cU cV rem u v) := by
  obtain ⟨lb, hlb⟩ := hbdd
  obtain ⟨v₀, hv₀⟩ := hR.inInterval_vBounds hu0
  have hvb0_nonemp : ∃ v : DualQ, InInterval (R.vBoundsDQTimed ⟨u0, 0⟩).val.1
      (R.vBoundsDQTimed ⟨u0, 0⟩).val.2 v :=
    ⟨⟨v₀, 0⟩, (R.vBoundsDQTimed_spec ⟨u0, 0⟩ ⟨v₀, 0⟩
      (inInterval_liftOpt_of_inIntervalQ hu0)).mpr (inRegion_of_inRegionDQ_pure hv₀)⟩
  dsimp only [oracleVertCoreTimed]
  simp only [Timed.bind_val]
  by_cases hright : (optHiAllowsRight R.uHi u0 &&
      nonEmptyBoolDQ (R.vBoundsDQTimed ⟨u0, 1⟩).val.1 (R.vBoundsDQTimed ⟨u0, 1⟩).val.2) = true
  · have hcond : (!(optHiAllowsRight R.uHi u0 &&
        nonEmptyBoolDQ (R.vBoundsDQTimed ⟨u0, 1⟩).val.1
          (R.vBoundsDQTimed ⟨u0, 1⟩).val.2)) = false := by rw [hright]; rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Timed.bind_val,
      Timed.tick_val, Timed.pure_val, decide_eq_true_eq]
    rw [Bool.and_eq_true, nonEmptyBoolDQ_iff] at hright
    rcases hright with ⟨hoptHi, hvbP_nonemp⟩
    have huP_int : InInterval (liftOptDQ R.uLo) (liftOptDQ R.uHi) ⟨u0, 1⟩ := by
      refine inInterval_liftOptDQ.mpr ⟨fun l hl ↦ ?_, fun h hh ↦ ?_⟩
      · rcases eq_or_lt_of_le (hu0.1 l hl) with heq | hlt
        · exact Or.inr ⟨heq, by norm_num⟩
        · exact Or.inl hlt
      · have hlt : u0 < h := by
          cases hhi : R.uHi with
          | none => simp [hhi] at hh
          | some h' =>
              rw [hhi] at hh; injection hh with hh'; subst hh'
              simpa [optHiAllowsRight, hhi] using hoptHi
        exact Or.inl hlt
    have hcoerc_lo : ∀ u : DualQ, u.val = u0 →
        (R.vBoundsDQTimed u).val.1 = none →
        (prepTerms1D cV (vertSliceTerms rem u)).val.2.1 ≤ 0 := by
      intro u hu hnone
      have hcuts := vBounds_none_lo_iff hnone
      apply evalObj1D_coercive_lo_of_bdd cV (vertSliceTerms rem u) (lb - cConst - cU * u0)
      refine ⟨v₀, fun v hv ↦ ?_⟩
      have hreg : R.InRegion u0 v := ⟨hu0, fun _ hmem ↦ by simp [hcuts] at hmem,
        fun h hh ↦ le_trans hv (hv₀.2.2 h hh)⟩
      have hlbv := hlb u0 v hreg
      rw [vertSliceTerms_val_eq cV _ u0 u hu v]
      simp only [evalObj2D_def] at hlbv ⊢
      linarith
    have hcoerc_hi : ∀ u : DualQ, u.val = u0 →
        (R.vBoundsDQTimed u).val.2 = none →
        0 ≤ (prepTerms1D cV (vertSliceTerms rem u)).val.2.1 +
          sumW (prepTerms1D cV (vertSliceTerms rem u)).val.2.2 := by
      intro u hu hnone
      have hcuts := vBounds_none_hi_iff hnone
      apply evalObj1D_coercive_hi_of_bdd cV (vertSliceTerms rem u) (lb - cConst - cU * u0)
      refine ⟨v₀, fun v hv ↦ ?_⟩
      have hreg : R.InRegion u0 v := ⟨hu0, fun l hl ↦ le_trans (hv₀.2.1 l hl) hv,
        fun _ hmem ↦ by simp [hcuts] at hmem⟩
      have hlbv := hlb u0 v hreg
      rw [vertSliceTerms_val_eq cV _ u0 u hu v]
      simp only [evalObj2D_def] at hlbv ⊢
      linarith
    obtain ⟨hres0_int, hres0_eval, hres0_min⟩ :=
      min1DLexTimed_spec cV (vertSliceTerms rem ⟨u0, 0⟩)
        (R.vBoundsDQTimed ⟨u0, 0⟩).val.1 (R.vBoundsDQTimed ⟨u0, 0⟩).val.2
        hvb0_nonemp (hcoerc_lo ⟨u0, 0⟩ rfl) (hcoerc_hi ⟨u0, 0⟩ rfl)
    obtain ⟨hresP_int, hresP_eval, hresP_min⟩ :=
      min1DLexTimed_spec cV (vertSliceTerms rem ⟨u0, 1⟩)
        (R.vBoundsDQTimed ⟨u0, 1⟩).val.1 (R.vBoundsDQTimed ⟨u0, 1⟩).val.2
        hvbP_nonemp (hcoerc_lo ⟨u0, 1⟩ rfl) (hcoerc_hi ⟨u0, 1⟩ rfl)
    obtain ⟨res0, hres0_eq⟩ : ∃ r, r = (min1DLexTimed cV (vertSliceTerms rem ⟨u0, 0⟩)
      (R.vBoundsDQTimed ⟨u0, 0⟩).val.1 (R.vBoundsDQTimed ⟨u0, 0⟩).val.2).val := ⟨_, rfl⟩
    obtain ⟨resP, hresP_eq⟩ : ∃ r, r = (min1DLexTimed cV (vertSliceTerms rem ⟨u0, 1⟩)
      (R.vBoundsDQTimed ⟨u0, 1⟩).val.1 (R.vBoundsDQTimed ⟨u0, 1⟩).val.2).val := ⟨_, rfl⟩
    rw [← hres0_eq] at hres0_int hres0_eval hres0_min ⊢
    rw [← hresP_eq] at hresP_int hresP_eval hresP_min ⊢
    set val0 := ⟨cConst, 0⟩ + DualQ.scale cU ⟨u0, 0⟩ + res0.2
    set valP := ⟨cConst, 0⟩ + DualQ.scale cU ⟨u0, 1⟩ + resP.2
    have hregDQ0 : R.InRegionDQ ⟨u0, 0⟩ res0.1 :=
      (R.vBoundsDQTimed_spec ⟨u0, 0⟩ res0.1 (inInterval_liftOpt_of_inIntervalQ hu0)).mp hres0_int
    have hregDQP : R.InRegionDQ ⟨u0, 1⟩ resP.1 :=
      (R.vBoundsDQTimed_spec ⟨u0, 1⟩ resP.1 huP_int).mp hresP_int
    have hval0_eq : val0 = evalObj2DDQ cConst cU cV rem ⟨u0, 0⟩ res0.1 := by
      dsimp only [val0]
      rw [hres0_eval, ← evalObj2DDQ_vert_eq]
    have hvalP_eq : valP = evalObj2DDQ cConst cU cV rem ⟨u0, 1⟩ resP.1 := by
      dsimp only [valP]
      rw [hresP_eval, ← evalObj2DDQ_vert_eq]
    have hv0_rat : R.InRegion u0 res0.1.val := inIntervalQ_of_inRegionDQ_val hregDQ0
    have hval0_rat : val0.val = evalObj2D cConst cU cV rem u0 res0.1.val := by
      rw [hval0_eq, evalObj2DDQ_val_general]
    have hval0_min : ∀ v : ℚ, R.InRegion u0 v →
        val0 ≤ evalObj2DDQ cConst cU cV rem ⟨u0, 0⟩ ⟨v, 0⟩ := by
      intro v hv
      have hv_int : InInterval (R.vBoundsDQTimed ⟨u0, 0⟩).val.1
          (R.vBoundsDQTimed ⟨u0, 0⟩).val.2 ⟨v, 0⟩ :=
        (R.vBoundsDQTimed_spec ⟨u0, 0⟩ ⟨v, 0⟩
          (inInterval_liftOpt_of_inIntervalQ hu0)).mpr (inRegion_of_inRegionDQ_pure hv)
      have hle := DualQ.add_le_add_left (hres0_min ⟨v, 0⟩ hv_int)
        (⟨cConst, 0⟩ + DualQ.scale cU ⟨u0, 0⟩)
      rw [evalObj2DDQ_vert_eq]
      simpa [val0, hres0_eval] using hle
    have hval0_eps : val0.eps = 0 := by
      have hle1 : val0 ≤ evalObj2DDQ cConst cU cV rem ⟨u0, 0⟩ ⟨res0.1.val, 0⟩ :=
        hval0_min res0.1.val hv0_rat
      have heq_val : (evalObj2DDQ cConst cU cV rem ⟨u0, 0⟩ ⟨res0.1.val, 0⟩).val = val0.val := by
        rw [evalObj2DDQ_val_general, ← hval0_rat]
      have heq_eps : (evalObj2DDQ cConst cU cV rem ⟨u0, 0⟩ ⟨res0.1.val, 0⟩).eps = 0 := by
        obtain ⟨δ₀, hδ0, hev⟩ := evalObj2DDQ_eval cConst cU cV rem ⟨u0, 0⟩ ⟨res0.1.val, 0⟩
        have hval := evalObj2DDQ_val_general cConst cU cV rem ⟨u0, 0⟩ ⟨res0.1.val, 0⟩
        have he1 := hev (δ₀ / 2) (by positivity) (half_lt_self hδ0)
        simp only [DualQ.eval_def, mul_zero, add_zero] at he1
        nlinarith
      have hleps : val0.eps ≤ 0 := by
        rcases hle1 with hlt | ⟨_, he⟩
        · linarith
        · linarith
      obtain ⟨δ₁, hδ1, hreg_ev⟩ := inRegionDQ_iff_eval.mp hregDQ0
      obtain ⟨δ₂, hδ2, hobj_ev⟩ := evalObj2DDQ_eval cConst cU cV rem ⟨u0, 0⟩ res0.1
      let δ := min δ₁ δ₂ / 2
      have hpos : 0 < δ := by positivity
      have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ1 hδ2)) (min_le_left _ _)
      have hlt2 : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ1 hδ2)) (min_le_right _ _)
      have hreg_d := hreg_ev δ hpos hlt1
      have hobj_d := hobj_ev δ hpos hlt2
      simp only [DualQ.eval_def, mul_zero, add_zero] at hreg_d hobj_d
      have hle2 := hval0_min (DualQ.eval δ res0.1) hreg_d
      have hval2 : val0.val ≤ evalObj2D cConst cU cV rem u0 (DualQ.eval δ res0.1) := by
        have he2 := evalObj2DDQ_val_general cConst cU cV rem ⟨u0, 0⟩ ⟨DualQ.eval δ res0.1, 0⟩
        rcases hle2 with hlt | ⟨heq, _⟩
        · exact le_of_lt (by simpa [he2] using hlt)
        · exact le_of_eq (by simpa [he2] using heq)
      have hobj_d' : DualQ.eval δ val0 = evalObj2D cConst cU cV rem u0 (DualQ.eval δ res0.1) := by
        rw [hval0_eq]; exact hobj_d
      simp only [DualQ.eval_def] at hval2 hobj_d'
      have hgeeps : 0 ≤ val0.eps := by nlinarith
      exact le_antisymm hleps hgeeps
    have hval0_pure : val0 = ⟨val0.val, 0⟩ := by ext <;> [rfl; exact hval0_eps]
    have hval0_opt : ∀ v : ℚ, R.InRegion u0 v → val0.val ≤ evalObj2D cConst cU cV rem u0 v := by
      intro v hv
      have hle := hval0_min v hv
      have hv_eq := evalObj2DDQ_val_general cConst cU cV rem ⟨u0, 0⟩ ⟨v, 0⟩
      rcases hle with hlt | ⟨heq, _⟩
      · exact le_of_lt (by simpa [hv_eq] using hlt)
      · exact le_of_eq (by simpa [hv_eq] using heq)
    refine ⟨fun _ ↦ ⟨u0, res0.1.val, hv0_rat, le_rfl⟩, fun _ ↦ ⟨u0, res0.1.val, hv0_rat, le_rfl⟩,
        fun hle u v huv ↦ ?_, fun hgt u v huv ↦ ?_⟩
    · by_cases hu_le : u ≤ u0
      · exact ⟨u, v, huv, hu_le, le_rfl⟩
      · have hu_gt : 0 < u - u0 := sub_pos.mpr (lt_of_not_ge hu_le)
        refine ⟨u0, res0.1.val, hv0_rat, le_rfl, ?_⟩
        rw [← hval0_rat]
        let wDQ : DualQ := ⟨res0.1.val, (v - res0.1.val) / (u - u0)⟩
        have hw_regDQ : R.InRegionDQ ⟨u0, 1⟩ wDQ := by
          have h1 : (u - u0) / (u - u0) = 1 := div_self (ne_of_gt hu_gt)
          have hseg := inRegionDQ_of_inRegion_segment hv0_rat huv hu_gt
          have huDQ : (⟨u0, (u - u0) / (u - u0)⟩ : DualQ) = ⟨u0, 1⟩ := by
            ext <;> [rfl; exact h1]
          rw [huDQ] at hseg
          exact hseg
        have hw_int : InInterval (R.vBoundsDQTimed ⟨u0, 1⟩).val.1
            (R.vBoundsDQTimed ⟨u0, 1⟩).val.2 wDQ :=
          (R.vBoundsDQTimed_spec ⟨u0, 1⟩ wDQ huP_int).mpr hw_regDQ
        have hP_le_w : valP ≤ evalObj2DDQ cConst cU cV rem ⟨u0, 1⟩ wDQ := by
          have := DualQ.add_le_add_left (hresP_min wDQ hw_int)
            (⟨cConst, 0⟩ + DualQ.scale cU ⟨u0, 1⟩)
          rw [evalObj2DDQ_vert_eq]
          simpa [valP, hresP_eval] using this
        have h0_le_w : ⟨val0.val, 0⟩ ≤ evalObj2DDQ cConst cU cV rem ⟨u0, 1⟩ wDQ :=
          le_trans (hval0_pure ▸ hle) hP_le_w
        let lhs0 : DualQ := ⟨val0.val, 0⟩
        let rhsW := evalObj2DDQ cConst cU cV rem ⟨u0, 1⟩ wDQ
        obtain ⟨δ₀, hδ0, hiff⟩ := DualQ.exists_pos_eval_iff [(lhs0, rhsW)]
        obtain ⟨δ₁, hδ1, hev⟩ := evalObj2DDQ_eval cConst cU cV rem ⟨u0, 1⟩ wDQ
        let δ := min δ₀ (min δ₁ (u - u0)) / 2
        have hpos : 0 < δ := by positivity
        have hmin_pos : 0 < min δ₀ (min δ₁ (u - u0)) := lt_min hδ0 (lt_min hδ1 hu_gt)
        have hlt0 : δ < δ₀ := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
        have hlt1 : δ < δ₁ :=
          lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hlt_u : δ < u - u0 :=
          lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_right _ _))
        have h0d := (hiff δ hpos hlt0 (lhs0, rhsW) (List.mem_singleton.mpr rfl)).2.mp h0_le_w
        have hevd := hev δ hpos hlt1
        simp only [lhs0, rhsW, DualQ.eval_def, mul_zero, add_zero, mul_one] at h0d hevd
        let t := δ / (u - u0)
        have ht0 : 0 < t := by positivity
        have ht1 : t ≤ 1 := le_of_lt ((div_lt_one hu_gt).mpr hlt_u)
        have hconv_u : u0 + δ = (1 - t) * u0 + t * u := by
          simp only [t]; field_simp [ne_of_gt hu_gt]; ring
        have hconv_v : res0.1.val + δ * ((v - res0.1.val) / (u - u0)) =
            (1 - t) * res0.1.val + t * v := by
          simp only [t]; field_simp [ne_of_gt hu_gt]; ring
        rw [hevd, hconv_u, hconv_v] at h0d
        have hcx := evalObj2D_convex cConst cU cV rem (le_of_lt ht0) ht1
          (u0 := u0) (v0 := res0.1.val) (u1 := u) (v1 := v)
        rw [← hval0_rat] at hcx
        have hle_t : val0.val ≤ (1 - t) * val0.val + t * evalObj2D cConst cU cV rem u v :=
          le_trans h0d hcx
        have hmul : 0 ≤ t * (evalObj2D cConst cU cV rem u v - val0.val) := by linarith
        linarith [nonneg_of_mul_nonneg_right hmul ht0]
    · have hvalP_lt : valP < ⟨val0.val, 0⟩ := by
        rw [← hval0_pure]; exact lt_of_not_ge (decide_eq_false_iff_not.mp hgt)
      obtain ⟨δ₁, hδ1, hregP⟩ := inRegionDQ_iff_eval.mp hregDQP
      obtain ⟨δ₂, hδ2, hevP⟩ := evalObj2DDQ_eval cConst cU cV rem ⟨u0, 1⟩ resP.1
      obtain ⟨δ₃, hδ3, hiffP⟩ := DualQ.exists_pos_eval_iff [(valP, ⟨val0.val, 0⟩)]
      let δ := min δ₁ (min δ₂ δ₃) / 2
      have hpos : 0 < δ := by positivity
      have hmin_pos : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ1 (lt_min hδ2 hδ3)
      have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
      have hlt2 : δ < δ₂ :=
        lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hlt3 : δ < δ₃ :=
        lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_right _ _))
      let u' := u0 + δ
      let v' := DualQ.eval δ resP.1
      have hreg' : R.InRegion u' v' := by
        simpa [u', v', DualQ.eval_def] using hregP δ hpos hlt1
      have hobj' : evalObj2D cConst cU cV rem u' v' = DualQ.eval δ valP := by
        simpa [u', v', DualQ.eval_def, hvalP_eq] using (hevP δ hpos hlt2).symm
      have hlt' : evalObj2D cConst cU cV rem u' v' < val0.val := by
        rw [hobj']
        simpa [DualQ.eval_def] using
          (hiffP δ hpos hlt3 (valP, ⟨val0.val, 0⟩) (List.mem_singleton.mpr rfl)).1.mp hvalP_lt
      by_cases hu_ge : u0 ≤ u
      · exact ⟨u, v, huv, hu_ge, le_rfl⟩
      · refine ⟨u', v', hreg', by dsimp only [u']; linarith, ?_⟩
        have hden : 0 < u' - u := by dsimp only [u']; linarith [lt_of_not_ge hu_ge]
        let t := (u0 - u) / (u' - u)
        have ht0 : 0 < t := by
          have : 0 < u0 - u := sub_pos.mpr (lt_of_not_ge hu_ge)
          positivity
        have ht1 : t < 1 := (div_lt_one hden).mpr (by dsimp only [u']; linarith)
        have hmix_u : (1 - t) * u + t * u' = u0 := by
          simp only [t]; field_simp [ne_of_gt hden]; ring
        let vm := (1 - t) * v + t * v'
        have hmix_reg : R.InRegion u0 vm := by
          rw [← hmix_u]; exact region2D_convex huv hreg' (le_of_lt ht0) (le_of_lt ht1)
        have hmix_min := hval0_opt vm hmix_reg
        have hmix_cx := evalObj2D_convex cConst cU cV rem (le_of_lt ht0) (le_of_lt ht1)
          (u0 := u) (v0 := v) (u1 := u') (v1 := v')
        rw [hmix_u] at hmix_cx
        have h1t : 0 < 1 - t := by linarith
        nlinarith
  · have hcond : (!(optHiAllowsRight R.uHi u0 &&
        nonEmptyBoolDQ (R.vBoundsDQTimed ⟨u0, 1⟩).val.1
          (R.vBoundsDQTimed ⟨u0, 1⟩).val.2)) = true := by
      rw [Bool.not_eq_true']
      exact Bool.eq_false_of_ne_true hright
    simp only [hcond, ↓reduceIte, Timed.pure_val]
    rw [Bool.and_eq_true, not_and, nonEmptyBoolDQ_iff] at hright
    refine ⟨fun _ ↦ ⟨u0, v₀, hv₀, le_rfl⟩, fun h ↦ Bool.noConfusion h,
      fun _ u v huv ↦ ⟨u, v, huv, ?_, le_rfl⟩, fun h ↦ Bool.noConfusion h⟩
    by_contra hlt
    have hu_gt : u0 < u := lt_of_not_ge hlt
    have hoptHi : optHiAllowsRight R.uHi u0 = true := by
      cases hhi : R.uHi with
      | none => rfl
      | some h =>
          have hh := huv.1.2 h hhi
          simp only [optHiAllowsRight, decide_eq_true_eq]
          linarith
    have hw_reg : R.InRegionDQ ⟨u0, 1⟩ ⟨v₀, (v - v₀) / (u - u0)⟩ := by
      have h1 : (u - u0) / (u - u0) = 1 := div_self (ne_of_gt (sub_pos.mpr hu_gt))
      have hseg := inRegionDQ_of_inRegion_segment hv₀ huv (sub_pos.mpr hu_gt)
      have huDQ : (⟨u0, (u - u0) / (u - u0)⟩ : DualQ) = ⟨u0, 1⟩ := by
        ext <;> [rfl; exact h1]
      rw [huDQ] at hseg
      exact hseg
    have huP_int : InInterval (liftOptDQ R.uLo) (liftOptDQ R.uHi) ⟨u0, 1⟩ := by
      refine inInterval_liftOptDQ.mpr ⟨fun l hl ↦ ?_, fun h hh ↦ ?_⟩
      · rcases eq_or_lt_of_le (hu0.1 l hl) with heq | hlt'
        · exact Or.inr ⟨heq, by norm_num⟩
        · exact Or.inl hlt'
      · exact Or.inl (lt_of_lt_of_le hu_gt (huv.1.2 h hh))
    have hvbP := (R.vBoundsDQTimed_spec ⟨u0, 1⟩ ⟨v₀, (v - v₀) / (u - u0)⟩ huP_int).mpr hw_reg
    exact hright hoptHi ⟨_, hvbP⟩

theorem oracleVertTimed_spec {cConst cU cV : ℚ} {R : Region2D} (hR : RegionValid R)
    {rem : List (ℚ × ℚ × ℚ)}
    (hbdd : ∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v)
    (u0 : ℚ) :
    let b := (oracleVertTimed cConst cU cV R rem u0).val
    (b = true → ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ u₀ ≤ u0) ∧
    (b = false → ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ u0 ≤ u₀) ∧
    (b = true → ∀ u v : ℚ, R.InRegion u v → ∃ u' v' : ℚ,
      R.InRegion u' v' ∧ u' ≤ u0 ∧
      evalObj2D cConst cU cV rem u' v' ≤ evalObj2D cConst cU cV rem u v) ∧
    (b = false → ∀ u v : ℚ, R.InRegion u v → ∃ u' v' : ℚ,
      R.InRegion u' v' ∧ u0 ≤ u' ∧
      evalObj2D cConst cU cV rem u' v' ≤ evalObj2D cConst cU cV rem u v) := by
  obtain ⟨uw, hw_int⟩ := hR.1
  obtain ⟨vw, hreg_w⟩ := hR.inInterval_vBounds hw_int
  dsimp only [oracleVertTimed]
  by_cases hlo : (match R.uLo with | some l => decide (u0 < l) | none => false) = true
  · simp only [hlo, ↓reduceIte, Timed.tick_val, Timed.pure_val]
    have hlt_lo : ∀ u v : ℚ, R.InRegion u v → u0 ≤ u := by
      intro u v huv
      cases hrl : R.uLo with
      | none => simp [hrl] at hlo
      | some l =>
          rw [hrl] at hlo; simp only [decide_eq_true_eq] at hlo
          exact le_trans (le_of_lt hlo) (huv.1.1 l hrl)
    refine ⟨(fun hf ↦ by cases hf), (fun _ ↦ ⟨uw, vw, hreg_w, hlt_lo uw vw hreg_w⟩),
      (fun hf ↦ by cases hf), (fun _ u v huv ↦ ⟨u, v, huv, hlt_lo u v huv, le_rfl⟩)⟩
  · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
    by_cases hhi : (match R.uHi with | some h => decide (h ≤ u0) | none => false) = true
    · simp only [hhi, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      have hle_hi : ∀ u v : ℚ, R.InRegion u v → u ≤ u0 := by
        intro u v huv
        cases hrh : R.uHi with
        | none => simp [hrh] at hhi
        | some h =>
            rw [hrh] at hhi; simp only [decide_eq_true_eq] at hhi
            exact le_trans (huv.1.2 h hrh) hhi
      refine ⟨(fun _ ↦ ⟨uw, vw, hreg_w, hle_hi uw vw hreg_w⟩), (fun ht ↦ by cases ht),
        (fun _ u v huv ↦ ⟨u, v, huv, hle_hi u v huv, le_rfl⟩), (fun ht ↦ by cases ht)⟩
    · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
      have hu0_int : InIntervalQ R.uLo R.uHi u0 := by
        refine ⟨fun l hl ↦ ?_, fun h hh ↦ ?_⟩
        · rw [hl] at hlo; simpa [decide_eq_true_eq] using hlo
        · rw [hh] at hhi
          simp only [decide_eq_true_eq, not_le] at hhi
          exact le_of_lt hhi
      exact oracleVertCoreTimed_spec hR hbdd hu0_int

/-! ### Slanted-Line Dual Oracle (`oracleLineTimed`) -/

/-- Slanted-line 1D-oracle deciding whether a global minimum of `evalObj2D cConst cU cV rem`
over valid `R` lies in `v ≤ α * u + γ` (`true`) or `α * u + γ ≤ v` (`false`), in
`O(rem.length + R.cutsLo.length + R.cutsHi.length + 1)` steps. -/
@[expose] def oracleLineTimed (cConst cU cV : ℚ) (R : Region2D) (rem : List (ℚ × ℚ × ℚ))
    (α γ : ℚ) : Timed Bool :=
  let γ0 : DualQ := ⟨γ, 0⟩
  let γP : DualQ := ⟨γ, 1⟩
  (R.lineUBoundsDQTimed α γ0).bind fun ub0 ↦
    if !(nonEmptyBoolDQ ub0.1 ub0.2) then
      R.witnessTimed.map fun (u₀, v₀) ↦ decide (v₀ ≤ α * u₀ + γ)
    else
      (R.lineUBoundsDQTimed α γP).bind fun ubP ↦
        if !(nonEmptyBoolDQ ubP.1 ubP.2) then
          Timed.pure true
        else
          (min1DLexTimed (cU + cV * α) (lineSliceTerms rem α γ0) ub0.1 ub0.2).bind fun res0 ↦
            (min1DLexTimed (cU + cV * α) (lineSliceTerms rem α γP) ubP.1 ubP.2).bind fun resP ↦
              let val0 := ⟨cConst, 0⟩ + DualQ.scale cV γ0 + res0.2
              let valP := ⟨cConst, 0⟩ + DualQ.scale cV γP + resP.2
              Timed.pure (decide (val0 ≤ valP)) |>.tick 1

theorem oracleLineTimed_steps_le (cConst cU cV : ℚ) (R : Region2D) (rem : List (ℚ × ℚ × ℚ))
    (α γ : ℚ) :
    (oracleLineTimed cConst cU cV R rem α γ).steps ≤
      4040 * rem.length + 3 * (R.cutsLo.length + R.cutsHi.length) + 24 := by
  dsimp only [oracleLineTimed]
  simp only [Timed.bind_steps, Region2D.lineUBoundsDQTimed_steps]
  split_ifs
  · have hw := R.witnessTimed_steps_le
    simp only [Timed.map_steps]; omega
  · simp only [Timed.bind_steps, Region2D.lineUBoundsDQTimed_steps]
    split_ifs
    · simp [Timed.pure_steps]; omega
    · have h1 := min1DLexTimed_steps_le (cU + cV * α) (lineSliceTerms rem α ⟨γ, 0⟩)
        (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.1 (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.2
      have h2 := min1DLexTimed_steps_le (cU + cV * α) (lineSliceTerms rem α ⟨γ, 1⟩)
        (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.1 (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.2
      have hl1 : (lineSliceTerms rem α ⟨γ, 0⟩).length = rem.length := by simp [lineSliceTerms_def]
      have hl2 : (lineSliceTerms rem α ⟨γ, 1⟩).length = rem.length := by simp [lineSliceTerms_def]
      rw [hl1] at h1; rw [hl2] at h2
      simp only [Timed.bind_steps, Timed.tick_steps, Timed.pure_steps]
      omega

private lemma lineSlice_coerc_lo {cConst cU cV α : ℚ} {R : Region2D}
    {rem : List (ℚ × ℚ × ℚ)} {lb : ℚ}
    (hlb : ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v)
    (γ : DualQ)
    (hnone : (R.lineUBoundsDQTimed α γ).val.1 = none) :
    (prepTerms1D (cU + cV * α) (lineSliceTerms rem α γ)).val.2.1 ≤ 0 := by
  let x₀ : ℚ := match (R.lineUBoundsDQTimed α γ).val.2 with | none => 0 | some h => h.val - 1
  apply evalObj1D_coercive_lo_of_bdd (cU + cV * α) (lineSliceTerms rem α γ)
    (lb - cConst - cV * γ.val)
  refine ⟨x₀, fun u hu ↦ ?_⟩
  have hu_int : InInterval (R.lineUBoundsDQTimed α γ).val.1
      (R.lineUBoundsDQTimed α γ).val.2 ⟨u, 0⟩ := by
    refine ⟨fun _ h ↦ by simp [hnone] at h, fun h hh ↦ ?_⟩
    have hu_lt : u < h.val := by
      have : x₀ = h.val - 1 := by simp [x₀, hh]
      linarith
    exact Or.inl hu_lt
  have hregDQ := (R.lineUBoundsDQTimed_spec α γ ⟨u, 0⟩).mp hu_int
  have hreg := inIntervalQ_of_inRegionDQ_val hregDQ
  simp only [DualQ.add_val, DualQ.scale_val] at hreg
  have hlbv := hlb u (α * u + γ.val) hreg
  rw [lineSliceTerms_val_eq]
  simp only [evalObj2D_def] at hlbv ⊢
  linarith

private lemma lineSlice_coerc_hi {cConst cU cV α : ℚ} {R : Region2D}
    {rem : List (ℚ × ℚ × ℚ)} {lb : ℚ}
    (hlb : ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v)
    (γ : DualQ)
    (hnone : (R.lineUBoundsDQTimed α γ).val.2 = none) :
    0 ≤ (prepTerms1D (cU + cV * α) (lineSliceTerms rem α γ)).val.2.1 +
      sumW (prepTerms1D (cU + cV * α) (lineSliceTerms rem α γ)).val.2.2 := by
  let x₀ : ℚ := match (R.lineUBoundsDQTimed α γ).val.1 with | none => 0 | some l => l.val + 1
  apply evalObj1D_coercive_hi_of_bdd (cU + cV * α) (lineSliceTerms rem α γ)
    (lb - cConst - cV * γ.val)
  refine ⟨x₀, fun u hu ↦ ?_⟩
  have hu_int : InInterval (R.lineUBoundsDQTimed α γ).val.1
      (R.lineUBoundsDQTimed α γ).val.2 ⟨u, 0⟩ := by
    refine ⟨fun l hl ↦ ?_, fun _ h ↦ by simp [hnone] at h⟩
    have hl_lt : l.val < u := by
      have : x₀ = l.val + 1 := by simp [x₀, hl]
      linarith
    exact Or.inl hl_lt
  have hregDQ := (R.lineUBoundsDQTimed_spec α γ ⟨u, 0⟩).mp hu_int
  have hreg := inIntervalQ_of_inRegionDQ_val hregDQ
  simp only [DualQ.add_val, DualQ.scale_val] at hreg
  have hlbv := hlb u (α * u + γ.val) hreg
  rw [lineSliceTerms_val_eq]
  simp only [evalObj2D_def] at hlbv ⊢
  linarith

theorem oracleLineTimed_spec {cConst cU cV : ℚ} {R : Region2D} (hR : RegionValid R)
    {rem : List (ℚ × ℚ × ℚ)}
    (hbdd : ∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v)
    (α γ : ℚ) :
    let b := (oracleLineTimed cConst cU cV R rem α γ).val
    (b = true → ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ v₀ ≤ α * u₀ + γ) ∧
    (b = false → ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ α * u₀ + γ ≤ v₀) ∧
    (b = true → ∀ u v : ℚ, R.InRegion u v → ∃ u' v' : ℚ,
      R.InRegion u' v' ∧ v' ≤ α * u' + γ ∧
      evalObj2D cConst cU cV rem u' v' ≤ evalObj2D cConst cU cV rem u v) ∧
    (b = false → ∀ u v : ℚ, R.InRegion u v → ∃ u' v' : ℚ,
      R.InRegion u' v' ∧ α * u' + γ ≤ v' ∧
      evalObj2D cConst cU cV rem u' v' ≤ evalObj2D cConst cU cV rem u v) := by
  obtain ⟨lb, hlb⟩ := hbdd
  dsimp only [oracleLineTimed]
  simp only [Timed.bind_val]
  by_cases hub0 : nonEmptyBoolDQ (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.1
      (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.2 = true
  · simp only [hub0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Timed.bind_val]
    have hub0_ne : ∃ u : DualQ, InInterval (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.1
        (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.2 u := nonEmptyBoolDQ_iff.mp hub0
    by_cases hubP : nonEmptyBoolDQ (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.1
        (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.2 = true
    · simp only [hubP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Timed.bind_val,
        Timed.tick_val, Timed.pure_val, decide_eq_true_eq]
      have hubP_ne : ∃ u : DualQ, InInterval (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.1
          (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.2 u := nonEmptyBoolDQ_iff.mp hubP
      obtain ⟨hres0_int, hres0_eval, hres0_min⟩ :=
        min1DLexTimed_spec (cU + cV * α) (lineSliceTerms rem α ⟨γ, 0⟩)
          (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.1 (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.2
          hub0_ne (lineSlice_coerc_lo hlb ⟨γ, 0⟩)
          (lineSlice_coerc_hi hlb ⟨γ, 0⟩)
      obtain ⟨hresP_int, hresP_eval, hresP_min⟩ :=
        min1DLexTimed_spec (cU + cV * α) (lineSliceTerms rem α ⟨γ, 1⟩)
          (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.1 (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.2
          hubP_ne (lineSlice_coerc_lo hlb ⟨γ, 1⟩)
          (lineSlice_coerc_hi hlb ⟨γ, 1⟩)
      obtain ⟨res0, hres0_eq⟩ : ∃ r, r = (min1DLexTimed (cU + cV * α)
          (lineSliceTerms rem α ⟨γ, 0⟩) (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.1
          (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.2).val :=
        ⟨_, rfl⟩
      obtain ⟨resP, hresP_eq⟩ : ∃ r, r = (min1DLexTimed (cU + cV * α)
          (lineSliceTerms rem α ⟨γ, 1⟩) (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.1
          (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.2).val :=
        ⟨_, rfl⟩
      rw [← hres0_eq] at hres0_int hres0_eval hres0_min ⊢
      rw [← hresP_eq] at hresP_int hresP_eval hresP_min ⊢
      set val0 := ⟨cConst, 0⟩ + DualQ.scale cV ⟨γ, 0⟩ + res0.2
      set valP := ⟨cConst, 0⟩ + DualQ.scale cV ⟨γ, 1⟩ + resP.2
      have hregDQ0 : R.InRegionDQ res0.1 (DualQ.scale α res0.1 + ⟨γ, 0⟩) :=
        (R.lineUBoundsDQTimed_spec α ⟨γ, 0⟩ res0.1).mp hres0_int
      have hregDQP : R.InRegionDQ resP.1 (DualQ.scale α resP.1 + ⟨γ, 1⟩) :=
        (R.lineUBoundsDQTimed_spec α ⟨γ, 1⟩ resP.1).mp hresP_int
      have hval0_eq :
          val0 = evalObj2DDQ cConst cU cV rem res0.1 (DualQ.scale α res0.1 + ⟨γ, 0⟩) := by
        dsimp only [val0]
        rw [hres0_eval, ← evalObj2DDQ_line_eq]
      have hvalP_eq :
          valP = evalObj2DDQ cConst cU cV rem resP.1 (DualQ.scale α resP.1 + ⟨γ, 1⟩) := by
        dsimp only [valP]
        rw [hresP_eval, ← evalObj2DDQ_line_eq]
      let u0_star := res0.1.val
      let v0_star := α * u0_star + γ
      have hreg0_rat : R.InRegion u0_star v0_star := by
        have h := inIntervalQ_of_inRegionDQ_val hregDQ0
        simpa [u0_star, v0_star] using h
      have hval0_rat : val0.val = evalObj2D cConst cU cV rem u0_star v0_star := by
        rw [hval0_eq, evalObj2DDQ_val_general]
        simp [u0_star, v0_star]
      have hval0_min : ∀ u : ℚ, R.InRegion u (α * u + γ) →
          val0 ≤ evalObj2DDQ cConst cU cV rem ⟨u, 0⟩ (DualQ.scale α ⟨u, 0⟩ + ⟨γ, 0⟩) := by
        intro u hu
        have huDQ : R.InRegionDQ ⟨u, 0⟩ (DualQ.scale α ⟨u, 0⟩ + ⟨γ, 0⟩) := by
          have : DualQ.scale α ⟨u, 0⟩ + ⟨γ, 0⟩ = ⟨α * u + γ, 0⟩ := by ext <;> simp
          rw [this]; exact inRegion_of_inRegionDQ_pure hu
        have hu_int : InInterval (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.1
            (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.2 ⟨u, 0⟩ :=
          (R.lineUBoundsDQTimed_spec α ⟨γ, 0⟩ ⟨u, 0⟩).mpr huDQ
        have hle := DualQ.add_le_add_left (hres0_min ⟨u, 0⟩ hu_int)
          (⟨cConst, 0⟩ + DualQ.scale cV ⟨γ, 0⟩)
        rw [evalObj2DDQ_line_eq]
        simpa [val0, hres0_eval] using hle
      have hval0_eps : val0.eps = 0 := by
        have hle1 := hval0_min u0_star hreg0_rat
        have heq_eps : (evalObj2DDQ cConst cU cV rem ⟨u0_star, 0⟩
            (DualQ.scale α ⟨u0_star, 0⟩ + ⟨γ, 0⟩)).eps = 0 := by
          obtain ⟨δ₀, hδ0, hev⟩ := evalObj2DDQ_eval cConst cU cV rem ⟨u0_star, 0⟩
            (DualQ.scale α ⟨u0_star, 0⟩ + ⟨γ, 0⟩)
          have h1 := hev (δ₀ / 2) (by positivity) (half_lt_self hδ0)
          simp only [DualQ.eval_def, DualQ.add_val, DualQ.scale_val, DualQ.add_eps,
            DualQ.scale_eps, mul_zero, add_zero] at h1
          have h2 := evalObj2DDQ_val_general cConst cU cV rem ⟨u0_star, 0⟩
            (DualQ.scale α ⟨u0_star, 0⟩ + ⟨γ, 0⟩)
          simp only [DualQ.add_val, DualQ.scale_val] at h2
          nlinarith
        have heq_val : (evalObj2DDQ cConst cU cV rem ⟨u0_star, 0⟩
            (DualQ.scale α ⟨u0_star, 0⟩ + ⟨γ, 0⟩)).val = val0.val := by
          rw [evalObj2DDQ_val_general, hval0_rat]; simp [v0_star]
        have hleps : val0.eps ≤ 0 := by
          rcases hle1 with hlt | ⟨_, he⟩
          · linarith
          · linarith
        obtain ⟨δ₁, hδ1, hreg_ev⟩ := inRegionDQ_iff_eval.mp hregDQ0
        obtain ⟨δ₂, hδ2, hobj_ev⟩ := evalObj2DDQ_eval cConst cU cV rem res0.1
          (DualQ.scale α res0.1 + ⟨γ, 0⟩)
        let δ := min δ₁ δ₂ / 2
        have hpos : 0 < δ := by positivity
        have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ1 hδ2)) (min_le_left _ _)
        have hlt2 : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ1 hδ2)) (min_le_right _ _)
        have hreg_d : R.InRegion (DualQ.eval δ res0.1) (α * DualQ.eval δ res0.1 + γ) := by
          have h := hreg_ev δ hpos hlt1
          rw [DualQ.eval_add, DualQ.eval_scale] at h
          simpa [DualQ.eval_def] using h
        have hobj_d : DualQ.eval δ (evalObj2DDQ cConst cU cV rem res0.1
            (DualQ.scale α res0.1 + ⟨γ, 0⟩)) =
            evalObj2D cConst cU cV rem (DualQ.eval δ res0.1) (α * DualQ.eval δ res0.1 + γ) := by
          have h := hobj_ev δ hpos hlt2
          rw [DualQ.eval_add, DualQ.eval_scale] at h
          simpa [DualQ.eval_def] using h
        have hle2 := hval0_min (DualQ.eval δ res0.1) hreg_d
        have hval2 : val0.val ≤ evalObj2D cConst cU cV rem (DualQ.eval δ res0.1)
            (α * DualQ.eval δ res0.1 + γ) := by
          have he2 := evalObj2DDQ_val_general cConst cU cV rem ⟨DualQ.eval δ res0.1, 0⟩
            (DualQ.scale α ⟨DualQ.eval δ res0.1, 0⟩ + ⟨γ, 0⟩)
          rcases hle2 with hlt | ⟨heq, _⟩
          · exact le_of_lt (by simpa [he2] using hlt)
          · exact le_of_eq (by simpa [he2] using heq)
        have hobj_d' : DualQ.eval δ val0 = evalObj2D cConst cU cV rem (DualQ.eval δ res0.1)
            (α * DualQ.eval δ res0.1 + γ) := by
          rw [hval0_eq]; exact hobj_d
        simp only [DualQ.eval_def] at hval2 hobj_d'
        have hgeeps : 0 ≤ val0.eps := by nlinarith
        exact le_antisymm hleps hgeeps
      have hval0_pure : val0 = ⟨val0.val, 0⟩ := by ext <;> [rfl; exact hval0_eps]
      have hval0_opt : ∀ u : ℚ, R.InRegion u (α * u + γ) →
          val0.val ≤ evalObj2D cConst cU cV rem u (α * u + γ) := by
        intro u hu
        have hle := hval0_min u hu
        have he := evalObj2DDQ_val_general cConst cU cV rem ⟨u, 0⟩ (DualQ.scale α ⟨u, 0⟩ + ⟨γ, 0⟩)
        rcases hle with hlt | ⟨heq, _⟩
        · exact le_of_lt (by simpa [he] using hlt)
        · exact le_of_eq (by simpa [he] using heq)
      refine ⟨fun _ ↦ ⟨u0_star, v0_star, hreg0_rat, le_of_eq rfl⟩,
          fun _ ↦ ⟨u0_star, v0_star, hreg0_rat, le_of_eq rfl⟩,
          fun hle u v huv ↦ ?_, fun hgt u v huv ↦ ?_⟩
      · by_cases hv_le : v ≤ α * u + γ
        · exact ⟨u, v, huv, hv_le, le_rfl⟩
        · have hd : 0 < v - (α * u + γ) := sub_pos.mpr (lt_of_not_ge hv_le)
          refine ⟨u0_star, v0_star, hreg0_rat, le_of_eq rfl, ?_⟩
          rw [← hval0_rat]
          let wDQ : DualQ := ⟨u0_star, (u - u0_star) / (v - (α * u + γ))⟩
          have hvDQ : DualQ.scale α wDQ + ⟨γ, 1⟩ =
              ⟨v0_star, (v - v0_star) / (v - (α * u + γ))⟩ := by
            ext
            · simp [wDQ, v0_star]
            · simp only [DualQ.add_eps, DualQ.scale_eps, wDQ, v0_star]
              field_simp [ne_of_gt hd]; ring
          have hw_regDQ : R.InRegionDQ wDQ (DualQ.scale α wDQ + ⟨γ, 1⟩) := by
            rw [hvDQ]
            exact inRegionDQ_of_inRegion_segment hreg0_rat huv hd
          have hw_int : InInterval (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.1
              (R.lineUBoundsDQTimed α ⟨γ, 1⟩).val.2 wDQ :=
            (R.lineUBoundsDQTimed_spec α ⟨γ, 1⟩ wDQ).mpr hw_regDQ
          have hP_le_w : valP ≤ evalObj2DDQ cConst cU cV rem wDQ (DualQ.scale α wDQ + ⟨γ, 1⟩) := by
            have := DualQ.add_le_add_left (hresP_min wDQ hw_int)
              (⟨cConst, 0⟩ + DualQ.scale cV ⟨γ, 1⟩)
            rw [evalObj2DDQ_line_eq]
            simpa [valP, hresP_eval] using this
          have h0_le_w : ⟨val0.val, 0⟩ ≤ evalObj2DDQ cConst cU cV rem wDQ
              (DualQ.scale α wDQ + ⟨γ, 1⟩) := le_trans (hval0_pure ▸ hle) hP_le_w
          let lhs0 : DualQ := ⟨val0.val, 0⟩
          let rhsW := evalObj2DDQ cConst cU cV rem wDQ (DualQ.scale α wDQ + ⟨γ, 1⟩)
          obtain ⟨δ₀, hδ0, hiff⟩ := DualQ.exists_pos_eval_iff [(lhs0, rhsW)]
          obtain ⟨δ₁, hδ1, hev⟩ := evalObj2DDQ_eval cConst cU cV rem wDQ
            (DualQ.scale α wDQ + ⟨γ, 1⟩)
          let d := v - (α * u + γ)
          let δ := min δ₀ (min δ₁ d) / 2
          have hpos : 0 < δ := by positivity
          have hmin_pos : 0 < min δ₀ (min δ₁ d) := lt_min hδ0 (lt_min hδ1 hd)
          have hlt0 : δ < δ₀ := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
          have hlt1 : δ < δ₁ :=
            lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_left _ _))
          have hlt_d : δ < d :=
            lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_right _ _))
          have h0d := (hiff δ hpos hlt0 (lhs0, rhsW) (List.mem_singleton.mpr rfl)).2.mp h0_le_w
          have hevd := hev δ hpos hlt1
          dsimp only [lhs0, rhsW] at h0d
          rw [hvDQ] at h0d hevd
          simp only [DualQ.eval_def, mul_zero, add_zero] at h0d hevd
          let t := δ / d
          have ht0 : 0 < t := by positivity
          have ht1 : t ≤ 1 := le_of_lt ((div_lt_one hd).mpr hlt_d)
          have hconv_u : wDQ.val + δ * wDQ.eps = (1 - t) * u0_star + t * u := by
            simp only [wDQ, t, d]; field_simp [ne_of_gt hd]; ring
          have hconv_v : v0_star + δ * ((v - v0_star) / (v - (α * u + γ))) =
              (1 - t) * v0_star + t * v := by
            simp only [t, d]; field_simp [ne_of_gt hd]; ring
          rw [hevd, hconv_u, hconv_v] at h0d
          have hcx := evalObj2D_convex cConst cU cV rem (le_of_lt ht0) ht1
            (u0 := u0_star) (v0 := v0_star) (u1 := u) (v1 := v)
          rw [← hval0_rat] at hcx
          have hle_t : val0.val ≤ (1 - t) * val0.val + t * evalObj2D cConst cU cV rem u v :=
            le_trans h0d hcx
          have hmul : 0 ≤ t * (evalObj2D cConst cU cV rem u v - val0.val) := by linarith
          linarith [nonneg_of_mul_nonneg_right hmul ht0]
      · have hvalP_lt : valP < ⟨val0.val, 0⟩ := by
          rw [← hval0_pure]; exact lt_of_not_ge (decide_eq_false_iff_not.mp hgt)
        obtain ⟨δ₁, hδ1, hregP⟩ := inRegionDQ_iff_eval.mp hregDQP
        obtain ⟨δ₂, hδ2, hevP⟩ := evalObj2DDQ_eval cConst cU cV rem resP.1
          (DualQ.scale α resP.1 + ⟨γ, 1⟩)
        obtain ⟨δ₃, hδ3, hiffP⟩ := DualQ.exists_pos_eval_iff [(valP, ⟨val0.val, 0⟩)]
        let δ := min δ₁ (min δ₂ δ₃) / 2
        have hpos : 0 < δ := by positivity
        have hmin_pos : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ1 (lt_min hδ2 hδ3)
        have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
        have hlt2 : δ < δ₂ :=
          lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hlt3 : δ < δ₃ :=
          lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_right _ _))
        let u' := DualQ.eval δ resP.1
        let v' := DualQ.eval δ (DualQ.scale α resP.1 + ⟨γ, 1⟩)
        have hv'_eq : v' = α * u' + γ + δ := by
          simp only [v', u', DualQ.eval_def, DualQ.add_val, DualQ.add_eps,
            DualQ.scale_val, DualQ.scale_eps]
          ring
        have hreg' : R.InRegion u' v' := hregP δ hpos hlt1
        have hobj' : evalObj2D cConst cU cV rem u' v' = DualQ.eval δ valP := by
          simpa [u', v', hvalP_eq] using (hevP δ hpos hlt2).symm
        have hlt' : evalObj2D cConst cU cV rem u' v' < val0.val := by
          rw [hobj']
          simpa [DualQ.eval_def] using
            (hiffP δ hpos hlt3 (valP, ⟨val0.val, 0⟩) (List.mem_singleton.mpr rfl)).1.mp hvalP_lt
        by_cases hv_ge : α * u + γ ≤ v
        · exact ⟨u, v, huv, hv_ge, le_rfl⟩
        · have hd : 0 < α * u + γ - v := sub_pos.mpr (lt_of_not_ge hv_ge)
          refine ⟨u', v', hreg', by linarith [hv'_eq], ?_⟩
          have hden : 0 < α * u + γ - v + δ := by linarith
          let t := (α * u + γ - v) / (α * u + γ - v + δ)
          have ht0 : 0 < t := by positivity
          have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
          let um := (1 - t) * u + t * u'
          let vm := (1 - t) * v + t * v'
          have hmix_reg : R.InRegion um vm :=
            region2D_convex huv hreg' (le_of_lt ht0) (le_of_lt ht1)
          have hmix_line : vm = α * um + γ := by
            simp only [vm, um, hv'_eq, t]
            field_simp [ne_of_gt hden]; ring
          have hmix_min := hval0_opt um (hmix_line ▸ hmix_reg)
          have hmix_cx := evalObj2D_convex cConst cU cV rem (le_of_lt ht0) (le_of_lt ht1)
            (u0 := u) (v0 := v) (u1 := u') (v1 := v')
          change evalObj2D cConst cU cV rem um vm ≤ _ at hmix_cx
          rw [hmix_line] at hmix_cx
          have h1t : 0 < 1 - t := by linarith
          nlinarith
    · simp only [hubP, Bool.not_false, ↓reduceIte, Timed.pure_val]
      let u0DQ := pickInIntervalDQ (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.1
        (R.lineUBoundsDQTimed α ⟨γ, 0⟩).val.2
      have hreg0DQ : R.InRegionDQ u0DQ (DualQ.scale α u0DQ + ⟨γ, 0⟩) :=
        (R.lineUBoundsDQTimed_spec α ⟨γ, 0⟩ u0DQ).mp (inInterval_pickInIntervalDQ hub0_ne)
      obtain ⟨δ₀, hδ0, hreg_ev⟩ := inRegionDQ_iff_eval.mp hreg0DQ
      let u_star := DualQ.eval (δ₀ / 2) u0DQ
      let v_star := α * u_star + γ
      have hreg_star : R.InRegion u_star v_star := by
        have h := hreg_ev (δ₀ / 2) (by positivity) (half_lt_self hδ0)
        rw [DualQ.eval_add, DualQ.eval_scale] at h
        simpa [u_star, v_star, DualQ.eval_def] using h
      refine ⟨fun _ ↦ ⟨u_star, v_star, hreg_star, le_of_eq rfl⟩, fun h ↦ Bool.noConfusion h,
        fun _ u v huv ↦ ⟨u, v, huv, ?_, le_rfl⟩, fun h ↦ Bool.noConfusion h⟩
      by_contra hlt
      have hd : 0 < v - (α * u + γ) := sub_pos.mpr (lt_of_not_ge hlt)
      let wDQ : DualQ := ⟨u_star, (u - u_star) / (v - (α * u + γ))⟩
      have hvDQ : DualQ.scale α wDQ + ⟨γ, 1⟩ =
          ⟨v_star, (v - v_star) / (v - (α * u + γ))⟩ := by
        ext
        · simp [wDQ, v_star]
        · simp only [DualQ.add_eps, DualQ.scale_eps, wDQ, v_star]
          field_simp [ne_of_gt hd]; ring
      have hw_regDQ : R.InRegionDQ wDQ (DualQ.scale α wDQ + ⟨γ, 1⟩) := by
        rw [hvDQ]
        exact inRegionDQ_of_inRegion_segment hreg_star huv hd
      have hw_int := (R.lineUBoundsDQTimed_spec α ⟨γ, 1⟩ wDQ).mpr hw_regDQ
      exact hubP (nonEmptyBoolDQ_iff.mpr ⟨wDQ, hw_int⟩)
  · simp only [hub0, Bool.not_false, ↓reduceIte, Timed.map_val]
    rcases hwt : R.witnessTimed.val with ⟨u₀, v₀⟩
    have hw_reg : R.InRegion u₀ v₀ := by
      have := R.witnessTimed_spec hR
      rw [hwt] at this
      exact this
    by_cases hv0 : v₀ ≤ α * u₀ + γ
    · simp only [hv0, decide_true]
      have hne0 : v₀ ≠ α * u₀ + γ := by
        intro heq
        have hdq : R.InRegionDQ ⟨u₀, 0⟩ (DualQ.scale α ⟨u₀, 0⟩ + ⟨γ, 0⟩) := by
          have : DualQ.scale α ⟨u₀, 0⟩ + ⟨γ, 0⟩ = ⟨v₀, 0⟩ := by ext <;> simp [heq]
          rw [this]; exact inRegion_of_inRegionDQ_pure hw_reg
        exact hub0 (nonEmptyBoolDQ_iff.mpr ⟨⟨u₀, 0⟩, (R.lineUBoundsDQTimed_spec _ _ _).mpr hdq⟩)
      have hv0_lt : v₀ < α * u₀ + γ := lt_of_le_of_ne hv0 hne0
      have hall : ∀ u v : ℚ, R.InRegion u v → v ≤ α * u + γ := by
        intro u v huv
        by_contra hgt
        have h1 : α * u + γ < v := lt_of_not_ge hgt
        have hd0 : 0 < α * u₀ + γ - v₀ := sub_pos.mpr hv0_lt
        have hd1 : 0 < v - (α * u + γ) := sub_pos.mpr h1
        have hden : 0 < (α * u₀ + γ - v₀) + (v - (α * u + γ)) := by linarith
        let t := (α * u₀ + γ - v₀) / ((α * u₀ + γ - v₀) + (v - (α * u + γ)))
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
        let um := (1 - t) * u₀ + t * u
        let vm := (1 - t) * v₀ + t * v
        have hm_reg : R.InRegion um vm :=
          region2D_convex hw_reg huv (le_of_lt ht0) (le_of_lt ht1)
        have hm_eq : vm = α * um + γ := by
          simp only [vm, um, t]
          field_simp [ne_of_gt hden]; ring
        have hdq : R.InRegionDQ ⟨um, 0⟩ (DualQ.scale α ⟨um, 0⟩ + ⟨γ, 0⟩) := by
          have : DualQ.scale α ⟨um, 0⟩ + ⟨γ, 0⟩ = ⟨vm, 0⟩ := by ext <;> simp [hm_eq]
          rw [this]; exact inRegion_of_inRegionDQ_pure hm_reg
        exact hub0 (nonEmptyBoolDQ_iff.mpr ⟨⟨um, 0⟩, (R.lineUBoundsDQTimed_spec _ _ _).mpr hdq⟩)
      refine ⟨fun _ ↦ ⟨u₀, v₀, hw_reg, hv0⟩, fun h ↦ Bool.noConfusion h,
        fun _ u v huv ↦ ⟨u, v, huv, hall u v huv, le_rfl⟩, fun h ↦ Bool.noConfusion h⟩
    · simp only [hv0, decide_false]
      have hv0_gt : α * u₀ + γ < v₀ := lt_of_not_ge hv0
      have hall : ∀ u v : ℚ, R.InRegion u v → α * u + γ ≤ v := by
        intro u v huv
        by_contra hlt
        have h1 : v < α * u + γ := lt_of_not_ge hlt
        have hd0 : 0 < v₀ - (α * u₀ + γ) := sub_pos.mpr hv0_gt
        have hd1 : 0 < α * u + γ - v := sub_pos.mpr h1
        have hden : 0 < (v₀ - (α * u₀ + γ)) + (α * u + γ - v) := by linarith
        let t := (v₀ - (α * u₀ + γ)) / ((v₀ - (α * u₀ + γ)) + (α * u + γ - v))
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
        let um := (1 - t) * u₀ + t * u
        let vm := (1 - t) * v₀ + t * v
        have hm_reg : R.InRegion um vm :=
          region2D_convex hw_reg huv (le_of_lt ht0) (le_of_lt ht1)
        have hm_eq : vm = α * um + γ := by
          simp only [vm, um, t]
          field_simp [ne_of_gt hden]; ring
        have hdq : R.InRegionDQ ⟨um, 0⟩ (DualQ.scale α ⟨um, 0⟩ + ⟨γ, 0⟩) := by
          have : DualQ.scale α ⟨um, 0⟩ + ⟨γ, 0⟩ = ⟨vm, 0⟩ := by ext <;> simp [hm_eq]
          rw [this]; exact inRegion_of_inRegionDQ_pure hm_reg
        exact hub0 (nonEmptyBoolDQ_iff.mpr ⟨⟨um, 0⟩, (R.lineUBoundsDQTimed_spec _ _ _).mpr hdq⟩)
      refine ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ ⟨u₀, v₀, hw_reg, le_of_lt hv0_gt⟩,
        fun h ↦ Bool.noConfusion h, fun _ u v huv ↦ ⟨u, v, huv, hall u v huv, le_rfl⟩⟩

end Papers.arxiv_2609_17713
