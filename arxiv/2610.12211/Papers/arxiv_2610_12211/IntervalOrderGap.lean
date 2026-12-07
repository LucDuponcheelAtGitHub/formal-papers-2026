module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2610_12211.GraphProtocolGap

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constructive Dyadic Interval-Order Entropy Gap for Every Verification Budget

Formalizes the constructive unbounded-gap and logarithmic-tightness counterpart to Proposition 5
(Section 2.2, Appendix I) from `arXiv:2610.12211v1` strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Constructive dyadic interval-order comparability graphs `dyadicIntervalGraph m` ($I_{m+1}$ on
  $(m + 1) 2^m$ vertices) with explicit open-interval realization `dyadicInterval`.
- $H_{\mathrm{K}}(I_{m+1}, q_{\mathrm{unif}}) \le m / 2$ and
  $H_\chi(I_{m+1}, q_{\mathrm{unif}}) \ge \log_2(m + 1) + m / 2 - 2$.
- Isomorphic `dyadicFinGraph m` on `Fin ((m + 1) * 2 ^ m)` with `prop5_unbounded_n0`,
  `prop5_unbounded_every_n`, and $\Omega(\log \log M)$ / $\Omega(\log H_{\mathrm{K}})$
  tightness (`dyadicFinGraph_entropy_gap`, `prop5_dyadic_tightness_n`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

section BasicHelpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  simp only [Real.logb, Real.log_mul hx hy, add_div]

private lemma logb_two_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y := by
  simp only [Real.logb, Real.log_div hx hy, sub_div]

private lemma logb_two_inv (x : ℝ) : Real.logb 2 x⁻¹ = -Real.logb 2 x := by
  simp only [Real.logb, Real.log_inv, neg_div]

private lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']

private lemma logb_two_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

private lemma logb_two_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos hx (p.apply_ne_top x)

private lemma toReal_uniformFintype (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    (PMF.uniformFintype X x).toReal = 1 / (Fintype.card X : ℝ) := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private lemma toReal_pmf_map {Y Z : Type*} [Fintype Y] [DecidableEq Z] (p : PMF Y)
    (g : Y → Z) (z : Z) :
    (p.map g z).toReal = ∑ y ∈ Finset.univ.filter (g · = z), (p y).toReal := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ ↦ by split_ifs <;> simp [p.apply_ne_top], Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by
    by_cases h : g y = z <;> [simp [h]; simp [h, Ne.symm h]]

private lemma xlogb_convex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ x * Real.logb 2 x) := by
  have hconv := Real.convexOn_mul_log.smul (inv_nonneg.mpr log_two_pos.le)
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := hconv.2 hx hy ha hb hab
  simpa only [Pi.smul_apply, smul_eq_mul, Real.logb, div_eq_inv_mul, mul_left_comm, mul_assoc]
    using h2

private lemma xlogb_majorize {a b x y : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hxy : x + y = a + b) :
    x * Real.logb 2 x + y * Real.logb 2 y ≤ a * Real.logb 2 a + b * Real.logb 2 b := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · have hy : y = a := by linarith
    have hx : x = a := by linarith
    rw [hx, hy]
  · have hden : 0 < b - a := sub_pos.mpr hab
    let t : ℝ := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hx_eq : (1 - t) * a + t * b = x := by dsimp [t]; field_simp [hden.ne']; ring
    have hy_eq : t * a + (1 - t) * b = y := by
      have hsum : t * a + (1 - t) * b = a + b - x := by
        dsimp [t]; field_simp [hden.ne']; ring
      linarith [hsum, hxy]
    have hb0 : 0 ≤ b := ha.trans hab.le
    have h1 := xlogb_convex.2 ha hb0 h1t0 ht0 (by ring)
    have h2 := xlogb_convex.2 ha hb0 ht0 h1t0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [hx_eq] at h1; rw [hy_eq] at h2
    linarith

private lemma sum_xlogb_le_xlogb_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i * Real.logb 2 (f i) ≤ (∑ i ∈ s, f i) * Real.logb 2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      have ha0 : 0 ≤ f a := hf a (mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)
      have hmaj := xlogb_majorize (a := 0) (b := f a + ∑ i ∈ s, f i) le_rfl ha0
        (le_add_of_nonneg_right hs0) (zero_add _).symm
      simp only [zero_mul, zero_add] at hmaj
      have ih' := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
      linarith

end BasicHelpers

/-! ### Constructive Dyadic Interval-Order Comparability Graphs `I_k` and Unbounded Gap -/

section DyadicIntervalOrders

/-- Vertex type for the dyadic interval-order comparability graph $I_{m+1}$ (`m = 0` corresponds
to $I_1$ on 1 vertex, and `DyadicVertex m` has $(m + 1) 2^m$ vertices). -/
@[expose] def DyadicVertex : ℕ → Type
  | 0 => PUnit
  | m + 1 => (Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1))

/-- Cardinality `(m + 1) * 2 ^ m` of `DyadicVertex m`. -/
def dyadicCard (m : ℕ) : ℕ := (m + 1) * 2 ^ m

lemma dyadicCard_def (m : ℕ) : dyadicCard m = (m + 1) * 2 ^ m := by rfl

lemma dyadicCard_pos (m : ℕ) : 0 < dyadicCard m := by
  rw [dyadicCard_def]
  exact Nat.mul_pos (Nat.succ_pos m) (pow_pos (by decide : 0 < 2) m)

instance instNeZeroDyadicCard (m : ℕ) : NeZero (dyadicCard m) :=
  ⟨(dyadicCard_pos m).ne'⟩

instance instFintypeDyadicVertex : ∀ m : ℕ, Fintype (DyadicVertex m)
  | 0 => inferInstanceAs (Fintype PUnit)
  | m + 1 => let _ := instFintypeDyadicVertex m
      inferInstanceAs (Fintype ((Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1))))

instance instDecidableEqDyadicVertex : ∀ m : ℕ, DecidableEq (DyadicVertex m)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | m + 1 => let _ := instDecidableEqDyadicVertex m
      inferInstanceAs (DecidableEq ((Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1))))

instance instNonemptyDyadicVertex : ∀ m : ℕ, Nonempty (DyadicVertex m)
  | 0 => ⟨PUnit.unit⟩
  | m + 1 => ⟨Sum.inr ⟨0, pow_pos (by decide : 0 < 2) (m + 1)⟩⟩

/-- Cardinality of `DyadicVertex m` equals `(m + 1) * 2 ^ m`. -/
theorem card_dyadicVertex : ∀ m : ℕ, Fintype.card (DyadicVertex m) = dyadicCard m
  | 0 => by
      change Fintype.card PUnit = dyadicCard 0
      rw [Fintype.card_punit, dyadicCard_def]; norm_num
  | m + 1 => by
      have ih := card_dyadicVertex m
      rw [dyadicCard_def] at ih ⊢
      change Fintype.card ((Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1))) = (m + 1 + 1) * 2 ^ (m + 1)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ih,
        pow_succ']
      ring

/-- Boolean adjacency function for the dyadic interval-order comparability graph `I_{m+1}`. -/
@[expose] def dyadicAdj : (m : ℕ) → DyadicVertex m → DyadicVertex m → Bool
  | 0, _, _ => false
  | m + 1, .inl (b₁, u), .inl (b₂, v) => if b₁ = b₂ then dyadicAdj m u v else true
  | _ + 1, .inr _, _ => false
  | _ + 1, _, .inr _ => false

private lemma dyadicAdj_irrefl : ∀ (m : ℕ) (u : DyadicVertex m), dyadicAdj m u u = false
  | 0, _ => rfl
  | m + 1, .inl (_, u) => by simp [dyadicAdj, dyadicAdj_irrefl m u]
  | _ + 1, .inr _ => rfl

private lemma dyadicAdj_symm :
    ∀ (m : ℕ) (u v : DyadicVertex m), dyadicAdj m u v = dyadicAdj m v u
  | 0, _, _ => rfl
  | m + 1, .inl (b₁, u), .inl (b₂, v) => by
      by_cases h : b₁ = b₂
      · subst h; simp [dyadicAdj, dyadicAdj_symm m u v]
      · simp [dyadicAdj, h, Ne.symm h]
  | _ + 1, .inl _, .inr _ => rfl
  | _ + 1, .inr _, .inl _ => rfl
  | _ + 1, .inr _, .inr _ => rfl

/-- Comparability graph of the dyadic interval order $I_{m+1}$. -/
@[expose] def dyadicIntervalGraph (m : ℕ) : SimpleGraph (DyadicVertex m) where
  Adj u v := dyadicAdj m u v = true
  symm := ⟨fun u v h ↦ by rwa [dyadicAdj_symm]⟩
  loopless := ⟨fun u h ↦ by rw [dyadicAdj_irrefl] at h; exact Bool.false_ne_true h⟩

instance instDecidableRelDyadicIntervalGraphAdj (m : ℕ) :
    DecidableRel (dyadicIntervalGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dyadicAdj m u v = true))

@[simp] lemma dyadicIntervalGraph_zero_adj (u v : DyadicVertex 0) :
    ¬ (dyadicIntervalGraph 0).Adj u v := by
  simp [dyadicIntervalGraph, dyadicAdj]

@[simp] lemma dyadicIntervalGraph_succ_adj_inl_same (m : ℕ) (b : Bool) (u v : DyadicVertex m) :
    (dyadicIntervalGraph (m + 1)).Adj (.inl (b, u)) (.inl (b, v)) ↔
      (dyadicIntervalGraph m).Adj u v := by
  simp [dyadicIntervalGraph, dyadicAdj]

@[simp] lemma dyadicIntervalGraph_succ_adj_inl_diff (m : ℕ) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (u v : DyadicVertex m) :
    (dyadicIntervalGraph (m + 1)).Adj (.inl (b₁, u)) (.inl (b₂, v)) := by
  simp [dyadicIntervalGraph, dyadicAdj, hb]

@[simp] lemma dyadicIntervalGraph_succ_not_adj_inr_left (m : ℕ) (t : Fin (2 ^ (m + 1)))
    (v : DyadicVertex (m + 1)) :
    ¬ (dyadicIntervalGraph (m + 1)).Adj (.inr t) v := by
  cases v <;> simp [dyadicIntervalGraph, dyadicAdj]

@[simp] lemma dyadicIntervalGraph_succ_not_adj_inr_right (m : ℕ) (u : DyadicVertex (m + 1))
    (t : Fin (2 ^ (m + 1))) :
    ¬ (dyadicIntervalGraph (m + 1)).Adj u (.inr t) := by
  cases u <;> simp [dyadicIntervalGraph, dyadicAdj]

/-- Explicit open-interval realization `v ↦ (a, b) ⊆ (0, 1)` of `dyadicIntervalGraph m`. -/
def dyadicInterval : (m : ℕ) → DyadicVertex m → ℝ × ℝ
  | 0, _ => (0, 1)
  | _ + 1, .inr _ => (0, 1)
  | m + 1, .inl (false, u) =>
      let p := dyadicInterval m u
      (p.1 / 2, p.2 / 2)
  | m + 1, .inl (true, u) =>
      let p := dyadicInterval m u
      (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)

/-- Every interval assigned by `dyadicInterval m` is a nonempty subinterval of `(0, 1)`. -/
theorem dyadicInterval_bounds :
    ∀ (m : ℕ) (v : DyadicVertex m),
      0 ≤ (dyadicInterval m v).1 ∧
        (dyadicInterval m v).1 < (dyadicInterval m v).2 ∧
        (dyadicInterval m v).2 ≤ 1
  | 0, _ => ⟨le_rfl, zero_lt_one, le_rfl⟩
  | _ + 1, .inr _ => ⟨le_rfl, zero_lt_one, le_rfl⟩
  | m + 1, .inl (false, u) => by
      obtain ⟨h1, h2, h3⟩ := dyadicInterval_bounds m u
      dsimp only [dyadicInterval]
      constructor <;> [linarith; constructor <;> linarith]
  | m + 1, .inl (true, u) => by
      obtain ⟨h1, h2, h3⟩ := dyadicInterval_bounds m u
      dsimp only [dyadicInterval]
      constructor <;> [linarith; constructor <;> linarith]

private lemma not_disjoint_Ioo_unit {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ¬ Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioo a b) := by
  rw [Set.not_disjoint_iff]
  exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma disjoint_Ioo_scale {a₁ b₁ a₂ b₂ s : ℝ} :
    Disjoint (Set.Ioo (s + a₁ / 2) (s + b₁ / 2)) (Set.Ioo (s + a₂ / 2) (s + b₂ / 2)) ↔
      Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := by
  simp only [Set.disjoint_iff_forall_ne, Set.mem_Ioo]
  constructor
  · intro h x hx y hy hxy
    have hx' : s + a₁ / 2 < s + x / 2 ∧ s + x / 2 < s + b₁ / 2 :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : s + a₂ / 2 < s + y / 2 ∧ s + y / 2 < s + b₂ / 2 :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact absurd (by linarith : s + x / 2 = s + y / 2) (h hx' hy')
  · intro h x hx y hy hxy
    have hx' : a₁ < 2 * (x - s) ∧ 2 * (x - s) < b₁ :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : a₂ < 2 * (y - s) ∧ 2 * (y - s) < b₂ :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact absurd (by linarith : 2 * (x - s) = 2 * (y - s)) (h hx' hy')

/-- Interval-order comparability theorem: two vertices are adjacent in `dyadicIntervalGraph m`
if and only if their realized open intervals are disjoint. -/
theorem dyadicIntervalGraph_adj_iff_disjoint :
    ∀ (m : ℕ) (u v : DyadicVertex m),
      (dyadicIntervalGraph m).Adj u v ↔
        Disjoint (Set.Ioo (dyadicInterval m u).1 (dyadicInterval m u).2)
          (Set.Ioo (dyadicInterval m v).1 (dyadicInterval m v).2)
  | 0, u, v => by
      simp only [dyadicIntervalGraph_zero_adj, false_iff, dyadicInterval]
      exact not_disjoint_Ioo_unit le_rfl zero_lt_one le_rfl
  | m + 1, .inr t, v => by
      simp only [dyadicIntervalGraph_succ_not_adj_inr_left, false_iff, dyadicInterval]
      obtain ⟨h1, h2, h3⟩ := dyadicInterval_bounds (m + 1) v
      exact not_disjoint_Ioo_unit h1 h2 h3
  | m + 1, u, .inr t => by
      simp only [dyadicIntervalGraph_succ_not_adj_inr_right, false_iff, dyadicInterval]
      obtain ⟨h1, h2, h3⟩ := dyadicInterval_bounds (m + 1) u
      intro hdisj
      exact not_disjoint_Ioo_unit h1 h2 h3 hdisj.symm
  | m + 1, .inl (false, u), .inl (false, v) => by
      rw [dyadicIntervalGraph_succ_adj_inl_same, dyadicIntervalGraph_adj_iff_disjoint m u v]
      simpa [dyadicInterval] using (disjoint_Ioo_scale (s := 0)).symm
  | m + 1, .inl (true, u), .inl (true, v) => by
      rw [dyadicIntervalGraph_succ_adj_inl_same, dyadicIntervalGraph_adj_iff_disjoint m u v]
      simpa [dyadicInterval] using (disjoint_Ioo_scale (s := 1 / 2)).symm
  | m + 1, .inl (false, u), .inl (true, v) => by
      refine iff_of_true (dyadicIntervalGraph_succ_adj_inl_diff m (b₁ := false) (b₂ := true)
        (by decide) u v) ?_
      obtain ⟨_, _, hu2⟩ := dyadicInterval_bounds m u
      obtain ⟨hv1, _, _⟩ := dyadicInterval_bounds m v
      rw [Set.disjoint_iff_forall_ne]
      rintro x ⟨_, hx⟩ y ⟨hy, _⟩ rfl
      dsimp only [dyadicInterval] at hx hy
      linarith
  | m + 1, .inl (true, u), .inl (false, v) => by
      refine iff_of_true (dyadicIntervalGraph_succ_adj_inl_diff m (b₁ := true) (b₂ := false)
        (by decide) u v) ?_
      obtain ⟨hu1, _, _⟩ := dyadicInterval_bounds m u
      obtain ⟨_, _, hv2⟩ := dyadicInterval_bounds m v
      rw [Set.disjoint_iff_forall_ne]
      rintro x ⟨hx, _⟩ y ⟨_, hy⟩ rfl
      dsimp only [dyadicInterval] at hx hy
      linarith

/-- Level depth of a vertex in `DyadicVertex m` (`0` for the spanning vertices `.inr _`). -/
def dyadicDepth : {m : ℕ} → DyadicVertex m → ℕ
  | 0, _ => 0
  | _ + 1, .inr _ => 0
  | _ + 1, .inl (_, u) => dyadicDepth u + 1

private def dyadicPathFinset : (m : ℕ) → (Fin m → Bool) → Finset (DyadicVertex m)
  | 0, _ => {PUnit.unit}
  | m + 1, z =>
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ ∪
        (dyadicPathFinset m fun i ↦ z i.succ).map
          ⟨fun u ↦ .inl (z 0, u), fun u v h ↦ by
            exact (Prod.mk.inj (Sum.inl.inj h)).2⟩

private lemma mem_dyadicPathFinset_succ_inl {m : ℕ} (z : Fin (m + 1) → Bool)
    (b : Bool) (u : DyadicVertex m) :
    (.inl (b, u) : DyadicVertex (m + 1)) ∈ dyadicPathFinset (m + 1) z ↔
      z 0 = b ∧ u ∈ dyadicPathFinset m (fun i ↦ z i.succ) := by
  let x : DyadicVertex (m + 1) := Sum.inl (b, u)
  let S₁ : Finset (DyadicVertex (m + 1)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let S₂ : Finset (DyadicVertex (m + 1)) :=
    (dyadicPathFinset m fun i ↦ z i.succ).map
      ⟨fun w ↦ .inl (z 0, w), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
  change x ∈ S₁ ∪ S₂ ↔ _
  rw [Finset.mem_union]
  have h1 : x ∉ S₁ := by
    simp only [S₁, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro t ht
    have hsum : (Sum.inr t : (Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1))) = Sum.inl (b, u) := ht
    cases hsum
  have h2 : x ∈ S₂ ↔ z 0 = b ∧ u ∈ dyadicPathFinset m (fun i ↦ z i.succ) := by
    simp only [S₂, Finset.mem_map]
    constructor
    · rintro ⟨w, hw, hw'⟩
      have heq : (Sum.inl (z 0, w) : (Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1))) =
          Sum.inl (b, u) := hw'
      obtain ⟨hb, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
      exact ⟨hb, hw⟩
    · rintro ⟨hb, hu⟩
      refine ⟨u, hu, ?_⟩
      change (Sum.inl (z 0, u) : (Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1))) = Sum.inl (b, u)
      rw [hb]
  simp only [h1, false_or, h2]

private lemma dyadicPathFinset_isIndep :
    ∀ (m : ℕ) (z : Fin m → Bool),
      (dyadicIntervalGraph m).IsIndepSet (dyadicPathFinset m z : Set (DyadicVertex m))
  | 0, _ => by
      intro x hx y hy hxy _
      rcases x with ⟨⟩; rcases y with ⟨⟩; exact hxy rfl
  | m + 1, z => by
      intro x hx y hy hxy hadj
      rcases x with ⟨b₁, u⟩ | t
      · rcases y with ⟨b₂, v⟩ | t'
        · obtain ⟨hb₁, hu⟩ := (mem_dyadicPathFinset_succ_inl z b₁ u).mp hx
          obtain ⟨hb₂, hv⟩ := (mem_dyadicPathFinset_succ_inl z b₂ v).mp hy
          subst hb₁; subst hb₂
          rw [dyadicIntervalGraph_succ_adj_inl_same] at hadj
          exact dyadicPathFinset_isIndep m (fun i ↦ z i.succ) hu hv
            (fun h ↦ hxy (by subst h; rfl)) hadj
        · exact dyadicIntervalGraph_succ_not_adj_inr_right m _ t' hadj
      · exact dyadicIntervalGraph_succ_not_adj_inr_left m t _ hadj

private def dyadicPathIndSet (m : ℕ) (z : Fin m → Bool) : GraphIndSet (dyadicIntervalGraph m) :=
  ⟨dyadicPathFinset m z, dyadicPathFinset_isIndep m z⟩

private lemma dyadicPath_cover_prob :
    ∀ (m : ℕ) (v : DyadicVertex m),
      ∑ z : Fin m → Bool, ((1 / 2 : ℝ) ^ m) * (if v ∈ dyadicPathFinset m z then 1 else 0) =
        (1 / 2 : ℝ) ^ dyadicDepth v
  | 0, v => by
      have hall (z : Fin 0 → Bool) : v ∈ dyadicPathFinset 0 z := by
        rcases v with ⟨⟩; exact Finset.mem_singleton_self _
      have hcon :
          (∑ z : Fin 0 → Bool, ((1 / 2 : ℝ) ^ 0) * (if v ∈ dyadicPathFinset 0 z then 1 else 0)) =
            ∑ _z : Fin 0 → Bool, (1 : ℝ) :=
        Finset.sum_congr rfl fun z _ ↦ by
          split_ifs with h
          · simp
          · exact absurd (hall z) h
      have hd : dyadicDepth v = 0 := by rcases v with ⟨⟩; rfl
      rw [hcon, hd]
      simp
  | m + 1, v => by
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun z ↦ (z 0, fun i ↦ z i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun z ↦ by ext i; cases i using Fin.cases <;> simp
          right_inv := fun p ↦ by ext <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hcases : (∃ t : Fin (2 ^ (m + 1)), v = Sum.inr t) ∨
          (∃ (b : Bool) (u : DyadicVertex m), v = Sum.inl (b, u)) := by
        rcases v with ⟨b, u⟩ | t
        · exact Or.inr ⟨b, u, rfl⟩
        · exact Or.inl ⟨t, rfl⟩
      rcases hcases with ⟨t, hv⟩ | ⟨b, u, hv⟩
      · have ht (b : Bool) (z' : Fin m → Bool) :
            v ∈ dyadicPathFinset (m + 1) (e.symm (b, z')) := by
          rw [hv]
          let S₁ : Finset (DyadicVertex (m + 1)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
          let S₂ : Finset (DyadicVertex (m + 1)) :=
            (dyadicPathFinset m fun i ↦ (e.symm (b, z')) i.succ).map
              ⟨fun w ↦ .inl ((e.symm (b, z')) 0, w), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
          change (Sum.inr t : DyadicVertex (m + 1)) ∈ S₁ ∪ S₂
          exact Finset.mem_union_left S₂ (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)
        have heq :
            (∑ x : Bool, ∑ y : Fin m → Bool, ((1 / 2 : ℝ) ^ (m + 1)) *
              (if v ∈ dyadicPathFinset (m + 1) (e.symm (x, y)) then 1 else 0)) =
              ∑ _x : Bool, ∑ _y : Fin m → Bool, (1 / 2 : ℝ) ^ (m + 1) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            split_ifs with h
            · rw [mul_one]
            · exact absurd (ht x y) h
        have hd : dyadicDepth v = 0 := by rw [hv]; rfl
        rw [heq, hd]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, pow_zero]
        push_cast; simp [pow_succ']
        have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        field_simp [h2]
      · have hterm (b₀ : Bool) (z' : Fin m → Bool) :
            ((1 / 2 : ℝ) ^ (m + 1)) *
              (if v ∈ dyadicPathFinset (m + 1) (e.symm (b₀, z')) then 1 else 0) =
              (if b₀ = b then (1 / 2 : ℝ) else 0) *
                (((1 / 2 : ℝ) ^ m) * (if u ∈ dyadicPathFinset m z' then 1 else 0)) := by
          have h0 : (e.symm (b₀, z')) 0 = b₀ := rfl
          have hs : (fun i : Fin m ↦ (e.symm (b₀, z')) i.succ) = z' := by
            ext i; simp [e]
          have hmem : v ∈ dyadicPathFinset (m + 1) (e.symm (b₀, z')) ↔
              b₀ = b ∧ u ∈ dyadicPathFinset m z' := by
            rw [hv]
            have hm := mem_dyadicPathFinset_succ_inl (e.symm (b₀, z')) b u
            rwa [h0, hs] at hm
          by_cases h2 : b₀ = b <;> by_cases h3 : u ∈ dyadicPathFinset m z'
          · have h1 : v ∈ dyadicPathFinset (m + 1) (e.symm (b₀, z')) := hmem.mpr ⟨h2, h3⟩
            subst h2
            simp only [h1, h3, ↓reduceIte, mul_one, pow_succ']
          · have h1 : v ∉ dyadicPathFinset (m + 1) (e.symm (b₀, z')) := fun hp ↦
              h3 (hmem.mp hp).2
            simp only [h1, h3, ↓reduceIte, mul_zero]
          · have h1 : v ∉ dyadicPathFinset (m + 1) (e.symm (b₀, z')) := fun hp ↦
              h2 (hmem.mp hp).1
            simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
          · have h1 : v ∉ dyadicPathFinset (m + 1) (e.symm (b₀, z')) := fun hp ↦
              h2 (hmem.mp hp).1
            simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
        have hcon :
            (∑ x : Bool, ∑ y : Fin m → Bool, ((1 / 2 : ℝ) ^ (m + 1)) *
              (if v ∈ dyadicPathFinset (m + 1) (e.symm (x, y)) then 1 else 0)) =
              ∑ x : Bool, ∑ y : Fin m → Bool, (if x = b then (1 / 2 : ℝ) else 0) *
                (((1 / 2 : ℝ) ^ m) * (if u ∈ dyadicPathFinset m y then 1 else 0)) :=
          Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun z' _ ↦ hterm b₀ z'
        have hd : dyadicDepth v = dyadicDepth u + 1 := by rw [hv]; rfl
        rw [hcon, hd]
        rw [Fintype.sum_bool]
        have ih := dyadicPath_cover_prob m u
        cases b
        · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
          rw [← Finset.mul_sum, ih, pow_succ']
        · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, Finset.sum_const_zero, add_zero]
          rw [← Finset.mul_sum, ih, pow_succ']

private lemma two_mul_sum_dyadicDepth :
    ∀ m : ℕ, 2 * ∑ v : DyadicVertex m, (dyadicDepth v : ℝ) = (m : ℝ) * dyadicCard m
  | 0 => by simp [dyadicDepth]
  | m + 1 => by
      have ih := two_mul_sum_dyadicDepth m
      change 2 * ∑ v : (Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1)),
          (dyadicDepth (m := m + 1) v : ℝ) =
        (((m + 1 : ℕ) : ℝ)) * dyadicCard (m + 1)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h1 : ∑ t : Fin (2 ^ (m + 1)),
          (dyadicDepth (m := m + 1) (Sum.inr t) : ℝ) = 0 := by
        simp [dyadicDepth]
      have h2 (b : Bool) : ∑ u : DyadicVertex m,
            (dyadicDepth (m := m + 1) (Sum.inl (b, u)) : ℝ) =
          ∑ u : DyadicVertex m, (dyadicDepth u : ℝ) + dyadicCard m := by
        simp_rw [dyadicDepth, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, card_dyadicVertex, nsmul_eq_mul, mul_one]
      rw [h1, add_zero, Fintype.sum_bool, h2 true, h2 false, dyadicCard_def, dyadicCard_def]
      rw [dyadicCard_def] at ih
      push_cast at ih ⊢
      rw [pow_succ']
      linarith

/-- Upper bound on Körner graph entropy of `dyadicIntervalGraph m` under the uniform prior:
$H_{\mathrm{K}}(I_{m+1}, q_{\mathrm{unif}}) \le m / 2$. -/
theorem kornerEntropy_dyadicIntervalGraph_le (m : ℕ) :
    kornerEntropy (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m)) ≤ (m : ℝ) / 2 := by
  classical
  let a : DyadicVertex m → ℝ := fun v ↦ (1 / 2 : ℝ) ^ dyadicDepth v
  let μ : PMF (GraphIndSet (dyadicIntervalGraph m)) :=
    (PMF.uniformFintype (Fin m → Bool)).map (dyadicPathIndSet m)
  have ha_stab : a ∈ PaperLib.SimpleGraph.stableSetPolytope (dyadicIntervalGraph m) := by
    refine (mem_stableSetPolytope_iff (dyadicIntervalGraph m) a).mpr ⟨μ, fun v ↦ ?_⟩
    simp_rw [μ, toReal_pmf_map]
    have hcon : ∑ I : GraphIndSet (dyadicIntervalGraph m),
          (∑ z ∈ Finset.univ.filter (dyadicPathIndSet m · = I),
            (PMF.uniformFintype (Fin m → Bool) z).toReal) *
          (if v ∈ I.1 then 1 else 0) =
        ∑ I : GraphIndSet (dyadicIntervalGraph m),
          ∑ z ∈ Finset.univ.filter (dyadicPathIndSet m · = I),
            ((PMF.uniformFintype (Fin m → Bool) z).toReal * if v ∈ I.1 then 1 else 0) :=
      Finset.sum_congr rfl fun I _ ↦ Finset.sum_mul _ _ _
    have heq : ∑ I : GraphIndSet (dyadicIntervalGraph m),
          ∑ z ∈ Finset.univ.filter (dyadicPathIndSet m · = I),
            ((PMF.uniformFintype (Fin m → Bool) z).toReal * if v ∈ I.1 then 1 else 0) =
        ∑ z : Fin m → Bool,
          (PMF.uniformFintype (Fin m → Bool) z).toReal *
            if v ∈ dyadicPathFinset m z then 1 else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := dyadicPathIndSet m)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
      have hzI : I = dyadicPathIndSet m z := (Finset.mem_filter.mp hz).2.symm
      rw [hzI]
      rfl
    rw [hcon, heq]
    have hcard : (1 : ℝ) / Fintype.card (Fin m → Bool) = (1 / 2 : ℝ) ^ m := by
      simp [one_div, inv_pow]
    simp_rw [toReal_uniformFintype, hcard]
    exact (dyadicPath_cover_prob m v).symm
  have hapos (v : DyadicVertex m) (_ : v ∈ (PMF.uniformFintype (DyadicVertex m)).support) :
      0 < a v := by
    dsimp [a]; positivity
  refine (kornerEntropy_le_of_mem (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m))
    ha_stab hapos).trans_eq ?_
  have hlog (v : DyadicVertex m) : Real.logb 2 (1 / a v) = (dyadicDepth v : ℝ) := by
    dsimp [a]; rw [one_div, one_div, inv_pow, inv_inv]
    exact logb_two_pow (dyadicDepth v)
  simp_rw [toReal_uniformFintype, card_dyadicVertex, hlog, ← Finset.mul_sum]
  have hM : (dyadicCard m : ℝ) ≠ 0 := by exact_mod_cast (dyadicCard_pos m).ne'
  have hsum := two_mul_sum_dyadicDepth m
  field_simp [hM]; linarith

/-- Explicit `logb 2 M` upper bound on Körner graph entropy of `dyadicIntervalGraph m`. -/
theorem kornerEntropy_dyadicIntervalGraph_le_logb (m : ℕ) :
    kornerEntropy (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m)) ≤
      Real.logb 2 (Fintype.card (DyadicVertex m) : ℝ) :=
  kornerEntropy_le_logb_card (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m))

/-- Lower bound on Körner graph entropy of `dyadicIntervalGraph (m + 1)`:
`(m + 1 : ℝ) / (m + 2) ≤ H_K(I_{m+2}, q_unif)`, hence `1 / 2 ≤ H_K` for every `m ≥ 1`. -/
theorem kornerEntropy_dyadicIntervalGraph_ge (m : ℕ) :
    ((m : ℝ) + 1) / (m + 2) ≤
      kornerEntropy (dyadicIntervalGraph (m + 1)) (PMF.uniformFintype (DyadicVertex (m + 1))) := by
  let G := dyadicIntervalGraph (m + 1)
  let q := PMF.uniformFintype (DyadicVertex (m + 1))
  obtain ⟨⟨a, ha_stab, hapos, hkor⟩, _⟩ := kornerEntropy_isLeast G q
  rw [hkor]
  have hsupp (v : DyadicVertex (m + 1)) : v ∈ q.support := by
    rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
    simp
  have ha_le_one (v : DyadicVertex (m + 1)) : a v ≤ 1 :=
    PaperLib.SimpleGraph.le_one_of_mem_fractionalStableSetPolytope
      (PaperLib.SimpleGraph.stableSetPolytope_subset_fractionalStableSetPolytope G ha_stab) v
  have hterm_nn (v : DyadicVertex (m + 1)) : 0 ≤ (q v).toReal * Real.logb 2 (1 / a v) :=
    mul_nonneg ENNReal.toReal_nonneg
      (logb_two_nonneg_of_one_le ((one_le_div (hapos v (hsupp v))).mpr (ha_le_one v)))
  have hpair (u : DyadicVertex m) :
      (2 : ℝ) ≤ Real.logb 2 (1 / a (.inl (false, u))) +
        Real.logb 2 (1 / a (.inl (true, u))) := by
    have hax : 0 < a (.inl (false, u)) := hapos _ (hsupp _)
    have hay : 0 < a (.inl (true, u)) := hapos _ (hsupp _)
    have hsum : a (.inl (false, u)) + a (.inl (true, u)) ≤ 1 :=
      stableSetPolytope_pair_sum_le_one G ha_stab
        (dyadicIntervalGraph_succ_adj_inl_diff m (by decide) u u)
    have hprod : 4 * (a (.inl (false, u)) * a (.inl (true, u))) ≤ 1 := by
      nlinarith [sq_nonneg (a (.inl (false, u)) - a (.inl (true, u)))]
    have hinv : 4 ≤ 1 / (a (.inl (false, u)) * a (.inl (true, u))) :=
      (le_div_iff₀ (mul_pos hax hay)).mpr (by linarith)
    have hlog := logb_two_le (by norm_num : (0 : ℝ) < 4) hinv
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, logb_two_pow,
      show 1 / (a (.inl (false, u)) * a (.inl (true, u))) =
        (1 / a (.inl (false, u))) * (1 / a (.inl (true, u))) by ring,
      logb_two_mul (one_div_pos.mpr hax).ne' (one_div_pos.mpr hay).ne'] at hlog
    exact_mod_cast hlog
  have hsum_all :
      ∑ v : DyadicVertex (m + 1), Real.logb 2 (1 / a v) ≥ 2 * (dyadicCard m : ℝ) := by
    change 2 * (dyadicCard m : ℝ) ≤
      ∑ v : (Bool × DyadicVertex m) ⊕ Fin (2 ^ (m + 1)), Real.logb 2 (1 / a v)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfin_nn : 0 ≤ ∑ t : Fin (2 ^ (m + 1)), Real.logb 2 (1 / a (.inr t)) :=
      Finset.sum_nonneg fun t _ ↦ logb_two_nonneg_of_one_le
        ((one_le_div (hapos _ (hsupp _))).mpr (ha_le_one _))
    have hpairs : 2 * (dyadicCard m : ℝ) ≤
        ∑ u : DyadicVertex m,
          (Real.logb 2 (1 / a (.inl (true, u))) + Real.logb 2 (1 / a (.inl (false, u)))) := by
      calc 2 * (dyadicCard m : ℝ)
          = ∑ _u : DyadicVertex m, (2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, card_dyadicVertex, nsmul_eq_mul]; ring
        _ ≤ ∑ u : DyadicVertex m,
              (Real.logb 2 (1 / a (.inl (true, u))) + Real.logb 2 (1 / a (.inl (false, u)))) :=
            Finset.sum_le_sum fun u _ ↦ by linarith [hpair u]
    rw [Finset.sum_add_distrib] at hpairs
    linarith
  have hsum_q : ∑ v : DyadicVertex (m + 1), (q v).toReal * Real.logb 2 (1 / a v) =
      (1 / (dyadicCard (m + 1) : ℝ)) * ∑ v : DyadicVertex (m + 1), Real.logb 2 (1 / a v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [toReal_uniformFintype, card_dyadicVertex]
  rw [hsum_q]
  have hM : (0 : ℝ) < dyadicCard (m + 1) := Nat.cast_pos.mpr (dyadicCard_pos (m + 1))
  have hdiv : ((m : ℝ) + 1) / (m + 2) =
      1 / (dyadicCard (m + 1) : ℝ) * (2 * (dyadicCard m : ℝ)) := by
    rw [dyadicCard_def, dyadicCard_def, pow_succ']
    have hm : (m + 2 : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    push_cast
    field_simp [hm, h2]
    ring
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left hsum_all (by positivity)

private def dyadicAugGraph (m B : ℕ) : SimpleGraph (DyadicVertex m ⊕ Fin B) :=
  dyadicIntervalGraph m ⊕g (⊥ : SimpleGraph (Fin B))

private def colorPhi {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ] (c : V → κ) : ℝ :=
  ∑ k : κ, ((Finset.univ.filter (c · = k)).card : ℝ) *
    Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ)

private def dyadicR : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
      2 * dyadicR m +
        ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * Real.logb 2 ((2 ^ (m + 1) - 1 : ℕ) : ℝ)

private lemma colorPhi_dyadicAugGraph_le :
    ∀ (m B : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] (c : DyadicVertex m ⊕ Fin B → κ),
      SimpleGraph.IsProperColoring (dyadicAugGraph m B) c →
      colorPhi c ≤ ((B + 2 ^ (m + 1) - 1 : ℕ) : ℝ) *
        Real.logb 2 ((B + 2 ^ (m + 1) - 1 : ℕ) : ℝ) + dyadicR m
  | 0, B, κ, _, _, c, _ => by
      rw [dyadicR, add_zero]
      refine (sum_xlogb_le_xlogb_sum Finset.univ
        (fun k : κ ↦ ((Finset.univ.filter (c · = k)).card : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _)).trans_eq ?_
      have hcard : ∑ k : κ, (Finset.univ.filter (c · = k)).card = B + 2 ^ (0 + 1) - 1 := by
        have hsum := (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
          (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
        rw [Finset.card_univ, Fintype.card_sum, card_dyadicVertex, dyadicCard_def,
          Fintype.card_fin] at hsum
        omega
      have hsumR : ∑ k : κ, ((Finset.univ.filter (c · = k)).card : ℝ) =
          ((B + 2 ^ (0 + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [hsumR]
  | m + 1, B, κ, _, _, c, hc => by
      classical
      let K₁ : Finset κ :=
        Finset.univ.filter fun k : κ ↦ ∃ u : DyadicVertex m, c (.inl (.inl (true, u))) = k
      let K₀ : Finset κ := Finset.univ \ K₁
      let isoVert : Fin (2 ^ (m + 1)) ⊕ Fin B → DyadicVertex (m + 1) ⊕ Fin B :=
        Sum.elim (fun t ↦ .inl (.inr t)) Sum.inr
      have hiso_inj : Function.Injective isoVert := by
        rintro (t₁ | j₁) (t₂ | j₂) h
        · exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj h))
        · simp [isoVert] at h
        · simp [isoVert] at h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      let S₁ : Finset (Fin (2 ^ (m + 1)) ⊕ Fin B) :=
        Finset.univ.filter fun i ↦ c (isoVert i) ∈ K₁
      let S₀ : Finset (Fin (2 ^ (m + 1)) ⊕ Fin B) :=
        Finset.univ.filter fun i ↦ c (isoVert i) ∉ K₁
      have hS_sum : S₀.card + S₁.card = B + 2 ^ (m + 1) := by
        have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h₀ h₁ ↦ h₀ h₁
        have hunion : S₀ ∪ S₁ = Finset.univ := by
          ext i; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; tauto
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
        omega
      let B₁ := S₁.card
      let B₀ := S₀.card
      let e₁ : Fin B₁ ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
      let e₀ : Fin B₀ ≃ S₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
      let emb₁ : DyadicVertex m ⊕ Fin B₁ → DyadicVertex (m + 1) ⊕ Fin B :=
        Sum.elim (fun u ↦ .inl (.inl (true, u))) fun j ↦ isoVert (e₁ j).1
      let emb₀ : DyadicVertex m ⊕ Fin B₀ → DyadicVertex (m + 1) ⊕ Fin B :=
        Sum.elim (fun u ↦ .inl (.inl (false, u))) fun j ↦ isoVert (e₀ j).1
      have hemb₁_inj : Function.Injective emb₁ := by
        rintro (u₁ | j₁) (u₂ | j₂) h
        · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2
        · exfalso
          simp only [emb₁, Sum.elim_inl, Sum.elim_inr] at h
          rcases h1 : (e₁ j₂).1 with t | j
          · simp only [isoVert, h1, Sum.elim_inl] at h; cases h
          · simp only [isoVert, h1, Sum.elim_inr] at h; cases h
        · exfalso
          simp only [emb₁, Sum.elim_inl, Sum.elim_inr] at h
          rcases h1 : (e₁ j₁).1 with t | j
          · simp only [isoVert, h1, Sum.elim_inl] at h; cases h
          · simp only [isoVert, h1, Sum.elim_inr] at h; cases h
        · exact congrArg Sum.inr (e₁.injective (Subtype.ext (hiso_inj h)))
      have hemb₀_inj : Function.Injective emb₀ := by
        rintro (u₁ | j₁) (u₂ | j₂) h
        · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2
        · exfalso
          simp only [emb₀, Sum.elim_inl, Sum.elim_inr] at h
          rcases h1 : (e₀ j₂).1 with t | j
          · simp only [isoVert, h1, Sum.elim_inl] at h; cases h
          · simp only [isoVert, h1, Sum.elim_inr] at h; cases h
        · exfalso
          simp only [emb₀, Sum.elim_inl, Sum.elim_inr] at h
          rcases h1 : (e₀ j₁).1 with t | j
          · simp only [isoVert, h1, Sum.elim_inl] at h; cases h
          · simp only [isoVert, h1, Sum.elim_inr] at h; cases h
        · exact congrArg Sum.inr (e₀.injective (Subtype.ext (hiso_inj h)))
      have hfalse_not_K₁ (u : DyadicVertex m) : c (.inl (.inl (false, u))) ∉ K₁ := by
        intro hmem
        obtain ⟨u', hu'⟩ := (Finset.mem_filter.mp hmem).2
        have hadj : (dyadicAugGraph (m + 1) B).Adj
            (.inl (.inl (false, u))) (.inl (.inl (true, u'))) :=
          SimpleGraph.sum_adj_inl.mpr (dyadicIntervalGraph_succ_adj_inl_diff m (by decide) u u')
        exact SimpleGraph.isProperColoring_iff.mp hc hadj hu'.symm
      have hemb₁_mem (z : DyadicVertex m ⊕ Fin B₁) : c (emb₁ z) ∈ K₁ := by
        cases z with
        | inl u => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩
        | inr j => exact (Finset.mem_filter.mp (e₁ j).2).2
      have hemb₀_mem (z : DyadicVertex m ⊕ Fin B₀) : c (emb₀ z) ∈ K₀ := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        cases z with
        | inl u => exact hfalse_not_K₁ u
        | inr j => exact (Finset.mem_filter.mp (e₀ j).2).2
      let c₁ : DyadicVertex m ⊕ Fin B₁ → K₁ := fun z ↦ ⟨c (emb₁ z), hemb₁_mem z⟩
      let c₀ : DyadicVertex m ⊕ Fin B₀ → K₀ := fun z ↦ ⟨c (emb₀ z), hemb₀_mem z⟩
      have hc₁ : SimpleGraph.IsProperColoring (dyadicAugGraph m B₁) c₁ := by
        rw [SimpleGraph.isProperColoring_def]
        rintro (u₁ | j₁) (u₂ | j₂) hadj heq
        · rw [dyadicAugGraph, SimpleGraph.sum_adj_inl] at hadj
          have hadj' : (dyadicAugGraph (m + 1) B).Adj (emb₁ (.inl u₁)) (emb₁ (.inl u₂)) :=
            SimpleGraph.sum_adj_inl.mpr
              ((dyadicIntervalGraph_succ_adj_inl_same m true u₁ u₂).mpr hadj)
          exact SimpleGraph.isProperColoring_iff.mp hc hadj' (congrArg Subtype.val heq)
        · exact SimpleGraph.not_adj_sum_inl_inr u₁ j₂ hadj
        · exact SimpleGraph.not_adj_sum_inl_inr u₂ j₁ hadj.symm
        · exact (SimpleGraph.sum_adj_inr.mp hadj)
      have hc₀ : SimpleGraph.IsProperColoring (dyadicAugGraph m B₀) c₀ := by
        rw [SimpleGraph.isProperColoring_def]
        rintro (u₁ | j₁) (u₂ | j₂) hadj heq
        · rw [dyadicAugGraph, SimpleGraph.sum_adj_inl] at hadj
          have hadj' : (dyadicAugGraph (m + 1) B).Adj (emb₀ (.inl u₁)) (emb₀ (.inl u₂)) :=
            SimpleGraph.sum_adj_inl.mpr
              ((dyadicIntervalGraph_succ_adj_inl_same m false u₁ u₂).mpr hadj)
          exact SimpleGraph.isProperColoring_iff.mp hc hadj' (congrArg Subtype.val heq)
        · exact SimpleGraph.not_adj_sum_inl_inr u₁ j₂ hadj
        · exact SimpleGraph.not_adj_sum_inl_inr u₂ j₁ hadj.symm
        · exact (SimpleGraph.sum_adj_inr.mp hadj)
      have hcard₁ (k : K₁) :
          (Finset.univ.filter (c₁ · = k)).card = (Finset.univ.filter (c · = k.1)).card := by
        refine Finset.card_bij (fun z _ ↦ emb₁ z)
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            congrArg Subtype.val (Finset.mem_filter.mp hz).2⟩)
          (fun z₁ _ z₂ _ h ↦ hemb₁_inj h) fun v hv ↦ ?_
        have hcv : c v = k.1 := (Finset.mem_filter.mp hv).2
        have hvK₁ : c v ∈ K₁ := hcv ▸ k.2
        rcases v with ((⟨b, u⟩ | t) | j)
        · cases b
          · exact False.elim (hfalse_not_K₁ u hvK₁)
          · exact ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hcv⟩, rfl⟩
        · have ht : .inl t ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK₁⟩
          refine ⟨.inr (e₁.symm ⟨.inl t, ht⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact Subtype.ext (by simp [c₁, emb₁, isoVert, hcv])
          · simp [emb₁, isoVert]
        · have hj : .inr j ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK₁⟩
          refine ⟨.inr (e₁.symm ⟨.inr j, hj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact Subtype.ext (by simp [c₁, emb₁, isoVert, hcv])
          · simp [emb₁, isoVert]
      have hcard₀ (k : K₀) :
          (Finset.univ.filter (c₀ · = k)).card = (Finset.univ.filter (c · = k.1)).card := by
        refine Finset.card_bij (fun z _ ↦ emb₀ z)
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            congrArg Subtype.val (Finset.mem_filter.mp hz).2⟩)
          (fun z₁ _ z₂ _ h ↦ hemb₀_inj h) fun v hv ↦ ?_
        have hcv : c v = k.1 := (Finset.mem_filter.mp hv).2
        have hvK₀ : c v ∉ K₁ := hcv ▸ (Finset.mem_sdiff.mp k.2).2
        rcases v with ((⟨b, u⟩ | t) | j)
        · cases b
          · exact ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hcv⟩, rfl⟩
          · exact False.elim (hvK₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩))
        · have ht : .inl t ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK₀⟩
          refine ⟨.inr (e₀.symm ⟨.inl t, ht⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact Subtype.ext (by simp [c₀, emb₀, isoVert, hcv])
          · simp [emb₀, isoVert]
        · have hj : .inr j ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK₀⟩
          refine ⟨.inr (e₀.symm ⟨.inr j, hj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact Subtype.ext (by simp [c₀, emb₀, isoVert, hcv])
          · simp [emb₀, isoVert]
      have hphi_split : colorPhi c = colorPhi c₀ + colorPhi c₁ := by
        have hK_split :
            ∑ k : κ, ((Finset.univ.filter (c · = k)).card : ℝ) *
                Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ) =
              ∑ k ∈ K₀, ((Finset.univ.filter (c · = k)).card : ℝ) *
                  Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ) +
                ∑ k ∈ K₁, ((Finset.univ.filter (c · = k)).card : ℝ) *
                  Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ K₁)]
        rw [colorPhi, hK_split, colorPhi, colorPhi]
        congr 1
        · rw [← Finset.sum_coe_sort K₀ (fun k : κ ↦ ((Finset.univ.filter (c · = k)).card : ℝ) *
              Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcard₀]
        · rw [← Finset.sum_coe_sort K₁ (fun k : κ ↦ ((Finset.univ.filter (c · = k)).card : ℝ) *
              Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcard₁]
      have ih₀ := colorPhi_dyadicAugGraph_le m B₀ c₀ hc₀
      have ih₁ := colorPhi_dyadicAugGraph_le m B₁ c₁ hc₁
      have hpow1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
      have ha_le_x : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) ≤ ((B₀ + 2 ^ (m + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ^ (m + 1) - 1 ≤ B₀ + 2 ^ (m + 1) - 1)
      have hx_le_b : ((B₀ + 2 ^ (m + 1) - 1 : ℕ) : ℝ) ≤ ((B + 2 ^ (m + 2) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : B₀ + 2 ^ (m + 1) - 1 ≤ B + 2 ^ (m + 2) - 1)
      have hxy_ab : ((B₀ + 2 ^ (m + 1) - 1 : ℕ) : ℝ) + ((B₁ + 2 ^ (m + 1) - 1 : ℕ) : ℝ) =
          ((2 ^ (m + 1) - 1 : ℕ) : ℝ) + ((B + 2 ^ (m + 2) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega :
          (B₀ + 2 ^ (m + 1) - 1) + (B₁ + 2 ^ (m + 1) - 1) =
            (2 ^ (m + 1) - 1) + (B + 2 ^ (m + 2) - 1))
      have hmaj := xlogb_majorize (Nat.cast_nonneg _) ha_le_x hx_le_b hxy_ab
      rw [hphi_split, dyadicR]
      linarith

private lemma two_pow_sub_one_xlogb_le (j : ℕ) (hj : 1 ≤ j) :
    ((2 ^ j - 1 : ℕ) : ℝ) * Real.logb 2 ((2 ^ j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j * (j : ℝ) := by
  have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hle_pow : ((2 ^ j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast (Nat.sub_le (2 ^ j) 1)
  have hpos : (0 : ℝ) < ((2 ^ j - 1 : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    exact_mod_cast (by omega : 0 < 2 ^ j - 1)
  have hlog : Real.logb 2 ((2 ^ j - 1 : ℕ) : ℝ) ≤ j :=
    (logb_two_le hpos hle_pow).trans_eq (logb_two_pow j)
  have h1 : ((2 ^ j - 1 : ℕ) : ℝ) * Real.logb 2 ((2 ^ j - 1 : ℕ) : ℝ) ≤
      ((2 ^ j - 1 : ℕ) : ℝ) * (j : ℝ) :=
    mul_le_mul_of_nonneg_left hlog hpos.le
  have h2 : ((2 ^ j - 1 : ℕ) : ℝ) * (j : ℝ) ≤ (2 : ℝ) ^ j * (j : ℝ) :=
    mul_le_mul_of_nonneg_right hle_pow (Nat.cast_nonneg j)
  exact h1.trans h2

private lemma dyadicR_le :
    ∀ m : ℕ, dyadicR m ≤ ((m * (m + 1) : ℕ) : ℝ) / 2 * (2 : ℝ) ^ m
  | 0 => by simp [dyadicR]
  | m + 1 => by
      have ih := dyadicR_le m
      have hterm := two_pow_sub_one_xlogb_le (m + 1) (Nat.succ_pos m)
      rw [dyadicR]
      calc 2 * dyadicR m +
            ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * Real.logb 2 ((2 ^ (m + 1) - 1 : ℕ) : ℝ)
          ≤ 2 * (((m * (m + 1) : ℕ) : ℝ) / 2 * (2 : ℝ) ^ m) +
              (2 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) := add_le_add (by linarith) hterm
        _ = (((m + 1) * (m + 2) : ℕ) : ℝ) / 2 * (2 : ℝ) ^ (m + 1) := by
            push_cast
            rw [pow_succ']
            ring

/-- Lower bound on chromatic entropy of `dyadicIntervalGraph m` under the uniform prior:
$H_\chi(I_{m+1}, q_{\mathrm{unif}}) \ge \log_2(m + 1) + m / 2 - 2$. -/
theorem chromaticEntropy_dyadicIntervalGraph_ge (m : ℕ) :
    Real.logb 2 ((m : ℝ) + 1) + (m : ℝ) / 2 - 2 ≤
      chromaticEntropy (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m)) := by
  obtain ⟨c, hc, hce⟩ :=
    chromaticEntropy_attained (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m))
  rw [hce, coloringEntropy_uniform_eq]
  let cAug : DyadicVertex m ⊕ Fin 0 → DyadicVertex m := Sum.elim c Fin.elim0
  have hcAug : SimpleGraph.IsProperColoring (dyadicAugGraph m 0) cAug := by
    rw [SimpleGraph.isProperColoring_def]
    rintro (u | i) (v | j) hadj
    · rw [dyadicAugGraph, SimpleGraph.sum_adj_inl] at hadj
      exact SimpleGraph.isProperColoring_iff.mp hc hadj
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  have hphi_eq :
      ∑ k : DyadicVertex m,
          ((Finset.univ.filter (c · = k)).card : ℝ) *
            Real.logb 2 ((Finset.univ.filter (c · = k)).card : ℝ) =
        colorPhi cAug := by
    rw [colorPhi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcard : (Finset.univ.filter (c · = k)).card = (Finset.univ.filter (cAug · = k)).card := by
      refine Finset.card_bij (fun v _ ↦ Sum.inl v)
        (fun v hv ↦ by simpa [cAug] using hv) (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
      rintro (v | i) hv
      · exact ⟨v, by simpa [cAug] using hv, rfl⟩
      · exact Fin.elim0 i
    rw [hcard]
  have hbound : colorPhi cAug ≤
      ((0 + 2 ^ (m + 1) - 1 : ℕ) : ℝ) * Real.logb 2 ((0 + 2 ^ (m + 1) - 1 : ℕ) : ℝ) +
        dyadicR m :=
    colorPhi_dyadicAugGraph_le m 0 cAug hcAug
  have htop : colorPhi cAug ≤ (dyadicCard m : ℝ) * (((m : ℝ) + 4) / 2) := by
    have ht1 := two_pow_sub_one_xlogb_le (m + 1) (Nat.succ_pos m)
    have ht2 := dyadicR_le m
    simp only [Nat.zero_add] at hbound
    calc colorPhi cAug
        ≤ (2 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) +
            ((m * (m + 1) : ℕ) : ℝ) / 2 * (2 : ℝ) ^ m := by linarith
      _ = (dyadicCard m : ℝ) * (((m : ℝ) + 4) / 2) := by
          rw [dyadicCard_def]; push_cast; rw [pow_succ']; ring
  have hM_pos : (0 : ℝ) < Fintype.card (DyadicVertex m) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : colorPhi cAug / (Fintype.card (DyadicVertex m) : ℝ) ≤ ((m : ℝ) + 4) / 2 := by
    rw [card_dyadicVertex] at hM_pos ⊢
    exact (div_le_iff₀ hM_pos).mpr (by linarith)
  have hlogM : Real.logb 2 (Fintype.card (DyadicVertex m) : ℝ) =
      Real.logb 2 ((m : ℝ) + 1) + (m : ℝ) := by
    rw [card_dyadicVertex, dyadicCard_def]
    push_cast
    rw [logb_two_mul (by positivity) (pow_ne_zero m (by norm_num)), logb_two_pow]
  rw [hphi_eq, hlogM]
  linarith

/-- Explicit logarithmic chromatic-vs-Körner entropy gap on `dyadicIntervalGraph m`:
$\log_2(m + 1) - 2 \le H_\chi(I_{m+1}, q_{\mathrm{unif}}) - H_{\mathrm{K}}(I_{m+1},
q_{\mathrm{unif}})$. -/
theorem dyadic_entropy_gap_ge (m : ℕ) :
    Real.logb 2 ((m : ℝ) + 1) - 2 ≤
      chromaticEntropy (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m)) -
        kornerEntropy (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m)) := by
  have h1 := chromaticEntropy_dyadicIntervalGraph_ge m
  have h2 := kornerEntropy_dyadicIntervalGraph_le m
  linarith

private noncomputable def dyadicEquiv (m : ℕ) : DyadicVertex m ≃ Fin (dyadicCard m) :=
  Fintype.equivFinOfCardEq (card_dyadicVertex m)

/-- Constructive dyadic interval-order comparability graph on `Fin (dyadicCard m)`. -/
def dyadicFinGraph (m : ℕ) : SimpleGraph (Fin (dyadicCard m)) :=
  (dyadicIntervalGraph m).comap (dyadicEquiv m).symm

private def dyadicFinIso (m : ℕ) : dyadicIntervalGraph m ≃g dyadicFinGraph m where
  toEquiv := dyadicEquiv m
  map_rel_iff' := by
    intro u v
    simp [dyadicFinGraph]

private lemma map_uniformFintype_dyadicEquiv (m : ℕ) :
    (PMF.uniformFintype (DyadicVertex m)).map (dyadicFinIso m) =
      PMF.uniformFintype (Fin (dyadicCard m)) := by
  ext i
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
  classical
  have heq : ∑ a : DyadicVertex m,
        (if i = (dyadicFinIso m) a then PMF.uniformFintype (DyadicVertex m) a else 0) =
      PMF.uniformFintype (DyadicVertex m) ((dyadicFinIso m).symm i) := by
    rw [Finset.sum_eq_single ((dyadicFinIso m).symm i)]
    · simp
    · intro a _ ha
      have hne : i ≠ (dyadicFinIso m) a := fun h ↦
        ha ((dyadicFinIso m).toEquiv.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (heq.trans ?_)
  · by_cases h : i = (dyadicFinIso m) a <;> simp [h]
  · rw [PMF.uniformFintype_apply, card_dyadicVertex]

/-- Entropy gap and $\Omega(\log \log M)$ / $\Omega(\log H_{\mathrm{K}})$ logarithmic tightness on
`dyadicFinGraph m` for all `m ≥ 1` (`M = (m + 1) * 2 ^ m`). -/
theorem dyadicFinGraph_entropy_gap (m : ℕ) (hm : 1 ≤ m) :
    let G := dyadicFinGraph m
    let q := PMF.uniformFintype (Fin (dyadicCard m))
    let M : ℕ := dyadicCard m
    Real.logb 2 ((m : ℝ) + 1) - 2 ≤ chromaticEntropy G q - kornerEntropy G q ∧
      1 / 2 ≤ kornerEntropy G q ∧
      kornerEntropy G q ≤ (m : ℝ) / 2 ∧
      kornerEntropy G q ≤ Real.logb 2 (M : ℝ) ∧
      Real.logb 2 (Real.logb 2 (M : ℝ)) - 3 ≤ chromaticEntropy G q - kornerEntropy G q ∧
      Real.logb 2 (kornerEntropy G q) - 1 ≤ chromaticEntropy G q - kornerEntropy G q := by
  dsimp only
  have hchi : chromaticEntropy (dyadicFinGraph m) (PMF.uniformFintype (Fin (dyadicCard m))) =
      chromaticEntropy (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m)) := by
    rw [← map_uniformFintype_dyadicEquiv m]
    exact chromaticEntropy_iso (dyadicFinIso m) _
  have hkor : kornerEntropy (dyadicFinGraph m) (PMF.uniformFintype (Fin (dyadicCard m))) =
      kornerEntropy (dyadicIntervalGraph m) (PMF.uniformFintype (DyadicVertex m)) := by
    rw [← map_uniformFintype_dyadicEquiv m]
    exact kornerEntropy_iso (dyadicFinIso m) _
  have hgap := dyadic_entropy_gap_ge m
  have hkle := kornerEntropy_dyadicIntervalGraph_le m
  have hklog := kornerEntropy_dyadicIntervalGraph_le_logb m
  rw [card_dyadicVertex] at hklog
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hkge := kornerEntropy_dyadicIntervalGraph_ge k
  have hhalf : (1 / 2 : ℝ) ≤ ((k : ℝ) + 1) / (k + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_half : (1 / 2 : ℝ) ≤
      kornerEntropy (dyadicFinGraph (k + 1)) (PMF.uniformFintype (Fin (dyadicCard (k + 1)))) := by
    rw [hkor]; exact hhalf.trans hkge
  have hM_ge_four : (4 : ℝ) ≤ (dyadicCard (k + 1) : ℝ) := by
    rw [dyadicCard_def]
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
    exact_mod_cast (by nlinarith : 4 ≤ (k + 1 + 1) * 2 ^ (k + 1))
  have hlogM_pos : 0 < Real.logb 2 (dyadicCard (k + 1) : ℝ) := by
    have hlog4 := logb_two_le (by norm_num : (0 : ℝ) < 4) hM_ge_four
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, logb_two_pow] at hlog4
    linarith
  have hM_le_pow : (dyadicCard (k + 1) : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1)) := by
    rw [dyadicCard_def]
    have h1 : k + 1 + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hmul : (k + 1 + 1) * 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 1) :=
      Nat.mul_le_mul_right _ h1
    rw [← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by ring] at hmul
    exact_mod_cast hmul
  have hlogM_le : Real.logb 2 (dyadicCard (k + 1) : ℝ) ≤ 2 * (((k + 1 : ℕ) : ℝ) + 1) := by
    have hposM : (0 : ℝ) < dyadicCard (k + 1) := Nat.cast_pos.mpr (dyadicCard_pos (k + 1))
    have hl := (logb_two_le hposM hM_le_pow).trans_eq (logb_two_pow (2 * (k + 1)))
    push_cast at hl ⊢
    linarith
  have hloglog : Real.logb 2 (Real.logb 2 (dyadicCard (k + 1) : ℝ)) - 1 ≤
      Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) := by
    have hdiv : Real.logb 2 (dyadicCard (k + 1) : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    have hl := logb_two_le (half_pos hlogM_pos) hdiv
    rwa [logb_two_div hlogM_pos.ne' (by norm_num),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hl
  have hlogHK : Real.logb 2 (kornerEntropy (dyadicFinGraph (k + 1))
        (PMF.uniformFintype (Fin (dyadicCard (k + 1))))) + 1 ≤
      Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) := by
    have hposHK : 0 < kornerEntropy (dyadicFinGraph (k + 1))
        (PMF.uniformFintype (Fin (dyadicCard (k + 1)))) := by linarith
    have hHK2 : 2 * kornerEntropy (dyadicFinGraph (k + 1))
        (PMF.uniformFintype (Fin (dyadicCard (k + 1)))) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      have : kornerEntropy (dyadicFinGraph (k + 1))
          (PMF.uniformFintype (Fin (dyadicCard (k + 1)))) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by
        rw [hkor]; exact hkle
      linarith
    have hl := logb_two_le (mul_pos (by norm_num) hposHK) hHK2
    rwa [logb_two_mul (by norm_num) hposHK.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), add_comm] at hl
  refine ⟨by rw [hchi, hkor]; exact hgap, hk_half, by rw [hkor]; exact hkle,
    by rw [hkor]; exact hklog, ?_, ?_⟩
  · rw [hchi, hkor]; linarith
  · rw [hchi, hkor]
    change Real.logb 2 (kornerEntropy (dyadicIntervalGraph (k + 1))
        (PMF.uniformFintype (DyadicVertex (k + 1)))) - 1 ≤
      chromaticEntropy (dyadicIntervalGraph (k + 1))
        (PMF.uniformFintype (DyadicVertex (k + 1))) -
        kornerEntropy (dyadicIntervalGraph (k + 1))
          (PMF.uniformFintype (DyadicVertex (k + 1)))
    change Real.logb 2 (kornerEntropy (dyadicFinGraph (k + 1))
        (PMF.uniformFintype (Fin (dyadicCard (k + 1))))) + 1 ≤
      Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) at hlogHK
    rw [hkor] at hlogHK
    have hgap1 : Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) - 2 ≤
        chromaticEntropy (dyadicIntervalGraph (k + 1))
          (PMF.uniformFintype (DyadicVertex (k + 1))) -
          kornerEntropy (dyadicIntervalGraph (k + 1))
            (PMF.uniformFintype (DyadicVertex (k + 1))) := hgap
    linarith [hgap1, hlogHK]

/-- Tight logarithmic gap at arbitrary verification budget `n`: for every `m ≥ 1` and every
zero-error binary-reply protocol `t` with `t.vdepth ≤ n` on the paired graph problem of
`dyadicFinGraph m`, the call excess over $\mathcal{R}_n$ is at least $\log_2(m+1) - 2 - n$,
which is $\Omega(\log \log M) - n$ and $\Omega(\log H_{\mathrm{K}}) - n$. -/
theorem prop5_dyadic_tightness_n (n m : ℕ) (hm : 1 ≤ m)
    (t : Proto (Fin (dyadicCard m) × Fin (n + 1))
      (GraphIndSet (dyadicFinGraph m) × Fin (n + 1)) Bool)
    (hv : t.vdepth ≤ n)
    (hzero : t.pAcc (pairIndAcc (dyadicFinGraph m)) exactVerifier
      (pairPrior (PMF.uniformFintype (Fin (dyadicCard m))) n) = 1) :
    let G := dyadicFinGraph m
    let q := PMF.uniformFintype (Fin (dyadicCard m))
    let qPair := pairPrior q n
    let excess := t.pEcalls (pairIndAcc G) exactVerifier qPair - Rn (pairIndAcc G) n qPair 1
    Real.logb 2 ((m : ℝ) + 1) - 2 - n ≤ excess ∧
      Real.logb 2 (Real.logb 2 (dyadicCard m : ℝ)) - 3 - n ≤ excess ∧
      Real.logb 2 (kornerEntropy G q) - 1 - n ≤ excess ∧
      kornerEntropy G q ≤ Real.logb 2 (dyadicCard m : ℝ) := by
  have hdy := dyadicFinGraph_entropy_gap m hm
  have hpair := prop5_pair_gap (dyadicFinGraph m) n
    (PMF.uniformFintype (Fin (dyadicCard m))) t hv hzero
  exact ⟨by linarith [hdy.1], by linarith [hdy.2.2.2.2.1], by linarith [hdy.2.2.2.2.2],
    hdy.2.2.2.1⟩

/-- Unboundedness at `n = 0` without external axioms: for every `B : ℝ` there exists a graph `G`
on `Fin M` (`NeZero M`) such that under the uniform prior, `H_χ - H_K > B` and every zero-error
binary-reply protocol with `vdepth = 0` has `E[Q] - R₀(q, 1) > B`. -/
theorem prop5_unbounded_n0 (B : ℝ) :
    ∃ (M : ℕ) (_ : NeZero M) (G : SimpleGraph (Fin M)),
      B < chromaticEntropy G (PMF.uniformFintype (Fin M)) -
          kornerEntropy G (PMF.uniformFintype (Fin M)) ∧
        ∀ t : Proto (Fin M) (GraphIndSet G) Bool,
          t.vdepth = 0 →
          t.pAcc (graphIndAcc G) exactVerifier (PMF.uniformFintype (Fin M)) = 1 →
          B < t.pEcalls (graphIndAcc G) exactVerifier (PMF.uniformFintype (Fin M)) -
            Rn (graphIndAcc G) 0 (PMF.uniformFintype (Fin M)) 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (B + 3)
  let m : ℕ := 2 ^ k
  have hm : 1 ≤ m := Nat.one_le_two_pow
  refine ⟨dyadicCard m, inferInstance, dyadicFinGraph m, ?_, ?_⟩
  · have hdy := (dyadicFinGraph_entropy_gap m hm).1
    have hlog : (k : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hl := logb_two_le hpos (by linarith : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k + 1)
      rw [logb_two_pow] at hl
      simpa [m] using hl
    linarith
  · intro t hv hzero
    have hdy := (dyadicFinGraph_entropy_gap m hm).1
    have hlog : (k : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hl := logb_two_le hpos (by linarith : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k + 1)
      rw [logb_two_pow] at hl
      simpa [m] using hl
    have hgap :=
      prop5_n0_gap (dyadicFinGraph m) (PMF.uniformFintype (Fin (dyadicCard m))) t hv hzero
    linarith

/-- Unboundedness for every `n : ℕ` without external axioms: for every `n` and `B`, there exists a
graph `G` on `Fin M` (`NeZero M`) such that for the paired problem `Θ = Fin M × Fin (n + 1)` with
uniform prior, every zero-error binary-reply protocol with `vdepth ≤ n` has `E[Q] - Rₙ > B`. -/
theorem prop5_unbounded_every_n (n : ℕ) (B : ℝ) :
    ∃ (M : ℕ) (_ : NeZero M) (G : SimpleGraph (Fin M)),
      ∀ t : Proto (Fin M × Fin (n + 1)) (GraphIndSet G × Fin (n + 1)) Bool,
        t.vdepth ≤ n →
        t.pAcc (pairIndAcc G) exactVerifier (pairPrior (PMF.uniformFintype (Fin M)) n) = 1 →
        B < t.pEcalls (pairIndAcc G) exactVerifier (pairPrior (PMF.uniformFintype (Fin M)) n) -
          Rn (pairIndAcc G) n (pairPrior (PMF.uniformFintype (Fin M)) n) 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (B + n + 3)
  let m : ℕ := 2 ^ k
  have hm : 1 ≤ m := Nat.one_le_two_pow
  refine ⟨dyadicCard m, inferInstance, dyadicFinGraph m, fun t hv hzero ↦ ?_⟩
  have htight := (prop5_dyadic_tightness_n n m hm t hv hzero).1
  have hlog : (k : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hl := logb_two_le hpos (by linarith : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k + 1)
    rw [logb_two_pow] at hl
    simpa [m] using hl
  linarith

end DyadicIntervalOrders

end Papers.arxiv_2610_12211

end
