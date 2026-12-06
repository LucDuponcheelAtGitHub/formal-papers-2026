module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Miyazaki, Eion Mulrenin, Cosmin
   Pohoata, Michael Zheng, "Improved Ramsey bounds for generalized Schur equations",
   arXiv:2605.15147, https://arxiv.org/abs/2605.15147v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Dist
public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2605_15147.Defs
import Papers.arxiv_2605_15147.LocalColoringLemma

/-!
# Ramsey Bounds for Balanced Generalized Schur Equations

This module formalizes Section 3 of Miyazaki, Mulrenin, Pohoata, and Zheng (`arXiv:2605.15147`),
proving the upper bounds `(balancedSchurNumber m r : ℝ) ≤ (2 * m + 1 : ℝ) ^ r *
(r.factorial : ℝ) ^ (1 / (m : ℝ)) + 1` and `(generalSchurNumber a b r : ℝ) ≤
(2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) + 1` (for `b < a ≤ 2 * b` with
`b = (a - b) * m + w`, `w < a - b`, `1 ≤ m`) via the auxiliary difference edge labeling on
`↥(Finset.Icc 1 N)`, signed charge sets `B_t(a)`, and the sharpened local edge-coloring bound.
All definitions and theorems hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_15147.diffEdgeLabeling`: the difference edge labeling of the complete graph
  on `↥(Finset.Icc 1 N)` induced by `c : ↥(Finset.Icc 1 N) → Fin r`, with `diffEdgeLabeling_def`,
  `diffEdgeLabeling_get`, `isLocalEdgeColoring_diffEdgeLabeling`, and
  `labelGraph_diffEdgeLabeling_adj`.
- `Papers.arxiv_2605_15147.chargeSet`: the signed charge representation sets `B_t(a)`, together
  with `metricBall_subset_iUnion_chargeSet`,
  `isIndepSet_chargeSet_of_not_hasBalancedSchurSolution`,
  `colorable_induce_metricBall_diffEdgeLabeling`, and
  `chromaticNumber_induce_metricBall_diffEdgeLabeling_le`.
- `Papers.arxiv_2605_15147.le_of_not_hasMonoBalancedSchur` and
  `Papers.arxiv_2605_15147.balancedSchurNumber_le`: upper bounds for balanced generalized Schur
  equations.
- `Papers.arxiv_2605_15147.one_le_quotient_iff_le_two_mul`,
  `Papers.arxiv_2605_15147.le_of_not_hasMonoSchurEq`,
  `Papers.arxiv_2605_15147.generalSchurNumber_le`,
  `Papers.arxiv_2605_15147.generalSchurNumber_le_of_le_two_mul`, and
  `Papers.arxiv_2605_15147.generalSchurNumber_twelve_nine_le`: padded generalized Schur bounds
  and the `(a, b) = (12, 9)` specialization.
- `Papers.arxiv_2605_15147.exists_coloring_four_two_not_hasMonoBalancedSchur_one` and
  `Papers.arxiv_2605_15147.exists_twelve_nine_parameters_and_bound`: non-vacuity witnesses.

## Source correspondence

- Theorem 1.1 (lines 227–236 and proof in Section 3, lines 442–509):
  `le_of_not_hasMonoBalancedSchur` and `balancedSchurNumber_le`.
- Corollary 1.2 (lines 247–262 and proof in Section 3,
  lines 513–522): `one_le_quotient_iff_le_two_mul`, `le_of_not_hasMonoSchurEq`,
  `generalSchurNumber_le`, `generalSchurNumber_le_of_le_two_mul`, and
  `generalSchurNumber_twelve_nine_le`.
- Section 3 auxiliary difference coloring and Claims 1–2 (lines 445–503): `diffEdgeLabeling`,
  `chargeSet`, `metricBall_subset_iUnion_chargeSet`,
  `isIndepSet_chargeSet_of_not_hasBalancedSchurSolution`, and
  `chromaticNumber_induce_metricBall_diffEdgeLabeling_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15147

open SimpleGraph

section DiffEdgeLabeling

/-- For distinct elements `u ≠ v` of `Finset.Icc 1 N`, their distance `Nat.dist u.1 v.1` lies in
`Finset.Icc 1 N`. -/
lemma dist_mem_Icc_of_ne {N : ℕ} {u v : ↥(Finset.Icc 1 N)} (huv : u ≠ v) :
    Nat.dist u.1 v.1 ∈ Finset.Icc 1 N := by
  have hu : 1 ≤ u.1 ∧ u.1 ≤ N := Finset.mem_Icc.mp u.2
  have hv : 1 ≤ v.1 ∧ v.1 ≤ N := Finset.mem_Icc.mp v.2
  have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
  rw [Finset.mem_Icc]
  by_cases hle : u.1 ≤ v.1
  · rw [Nat.dist_eq_sub_of_le hle]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_not_ge hle)]
    omega

/-- Auxiliary difference edge labeling of the complete graph on `↥(Finset.Icc 1 N)` assigning to
each edge `{u, v}` (`u ≠ v`) the color of `Nat.dist u.1 v.1` under `c`. -/
@[nolint defsWithUnderscore]
def diffEdgeLabeling {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) :
    TopEdgeLabeling ↥(Finset.Icc 1 N) (Fin r) :=
  EdgeLabeling.mk
    (fun u v huv ↦ c ⟨Nat.dist u.1 v.1, dist_mem_Icc_of_ne huv⟩)
    (fun u v _ ↦ by
      congr 1
      exact Subtype.ext (Nat.dist_comm v.1 u.1))

/-- Definitional expansion of `diffEdgeLabeling`. -/
lemma diffEdgeLabeling_def {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) :
    diffEdgeLabeling c =
      EdgeLabeling.mk
        (fun u v huv ↦ c ⟨Nat.dist u.1 v.1, dist_mem_Icc_of_ne huv⟩)
        (fun u v _ ↦ by
          congr 1
          exact Subtype.ext (Nat.dist_comm v.1 u.1)) := by
  rfl

/-- Evaluation of `diffEdgeLabeling` on a pair of distinct vertices `u ≠ v` in
`↥(Finset.Icc 1 N)`. -/
@[simp, grind =]
lemma diffEdgeLabeling_get {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r)
    (u v : ↥(Finset.Icc 1 N)) (huv : u ≠ v) :
    (diffEdgeLabeling c).get u v huv = c ⟨Nat.dist u.1 v.1, dist_mem_Icc_of_ne huv⟩ := by
  rw [diffEdgeLabeling_def, EdgeLabeling.get_mk]

/-- Since `diffEdgeLabeling c` takes colors in `Fin r`, it is an `r`-local edge coloring. -/
theorem isLocalEdgeColoring_diffEdgeLabeling {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) :
    (diffEdgeLabeling c).IsLocalEdgeColoring r :=
  EdgeLabeling.isLocalEdgeColoring_fin (diffEdgeLabeling c)

/-- Two vertices `u, v : ↥(Finset.Icc 1 N)` are adjacent in the color-`j` subgraph of
`diffEdgeLabeling c` if and only if `u ≠ v` and `Nat.dist u.1 v.1 ∈ colorClass c j`. -/
theorem labelGraph_diffEdgeLabeling_adj {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r)
    (j : Fin r) (u v : ↥(Finset.Icc 1 N)) :
    ((diffEdgeLabeling c).labelGraph j).Adj u v ↔
      u ≠ v ∧ Nat.dist u.1 v.1 ∈ colorClass c j := by
  rw [TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨huv, hget⟩
    rw [diffEdgeLabeling_get] at hget
    exact ⟨huv, mem_colorClass_iff.mpr ⟨dist_mem_Icc_of_ne huv, hget⟩⟩
  · rintro ⟨huv, hmem⟩
    obtain ⟨_, hc⟩ := mem_colorClass_iff.mp hmem
    refine ⟨huv, ?_⟩
    rw [diffEdgeLabeling_get]
    exact hc

end DiffEdgeLabeling

section ChargeSets

/-- Signed charge set `B_t(a)` consisting of all `x : ↥(Finset.Icc 1 N)` representable from `a`
using `p` positive steps and `q` negative steps in `colorClass c j` with `p + q ≤ m` and net
charge `(p : ℤ) - (q : ℤ) = t`. -/
@[nolint defsWithUnderscore]
def chargeSet {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (j : Fin r) (m : ℕ)
    (a : ↥(Finset.Icc 1 N)) (t : ℤ) : Set ↥(Finset.Icc 1 N) :=
  {x : ↥(Finset.Icc 1 N) |
    ∃ (p q : ℕ) (u : Fin p → ℕ) (v : Fin q → ℕ),
      (∀ i, u i ∈ colorClass c j) ∧
      (∀ k, v k ∈ colorClass c j) ∧
      p + q ≤ m ∧
      (p : ℤ) - (q : ℤ) = t ∧
      (x.1 : ℤ) = (a.1 : ℤ) + (∑ i, (u i : ℤ)) - (∑ k, (v k : ℤ))}

/-- Definitional expansion of `chargeSet`. -/
lemma chargeSet_def {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (j : Fin r) (m : ℕ)
    (a : ↥(Finset.Icc 1 N)) (t : ℤ) :
    chargeSet c j m a t =
      {x : ↥(Finset.Icc 1 N) |
        ∃ (p q : ℕ) (u : Fin p → ℕ) (v : Fin q → ℕ),
          (∀ i, u i ∈ colorClass c j) ∧
          (∀ k, v k ∈ colorClass c j) ∧
          p + q ≤ m ∧
          (p : ℤ) - (q : ℤ) = t ∧
          (x.1 : ℤ) = (a.1 : ℤ) + (∑ i, (u i : ℤ)) - (∑ k, (v k : ℤ))} := by
  rfl

/-- Membership characterization for `chargeSet`. -/
@[simp, grind =]
lemma mem_chargeSet_iff {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {j : Fin r} {m : ℕ}
    {a x : ↥(Finset.Icc 1 N)} {t : ℤ} :
    x ∈ chargeSet c j m a t ↔
      ∃ (p q : ℕ) (u : Fin p → ℕ) (v : Fin q → ℕ),
        (∀ i, u i ∈ colorClass c j) ∧
        (∀ k, v k ∈ colorClass c j) ∧
        p + q ≤ m ∧
        (p : ℤ) - (q : ℤ) = t ∧
        (x.1 : ℤ) = (a.1 : ℤ) + (∑ i, (u i : ℤ)) - (∑ k, (v k : ℤ)) := by
  rfl

private lemma walk_charge_representation {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r)
    (j : Fin r) {w z : ↥(Finset.Icc 1 N)}
    (P : ((diffEdgeLabeling c).labelGraph j).Walk w z) :
    ∃ (p q : ℕ) (u : Fin p → ℕ) (v : Fin q → ℕ),
      (∀ i, u i ∈ colorClass c j) ∧
      (∀ k, v k ∈ colorClass c j) ∧
      p + q = P.length ∧
      (z.1 : ℤ) = (w.1 : ℤ) + (∑ i, (u i : ℤ)) - (∑ k, (v k : ℤ)) := by
  induction P with
  | nil =>
    exact ⟨0, 0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k, rfl, by simp⟩
  | @cons w y z hadj rest ih =>
    obtain ⟨p₀, q₀, u₀, v₀, hu₀, hv₀, hpq₀, hsum₀⟩ := ih
    obtain ⟨hwy, hdist_mem⟩ := (labelGraph_diffEdgeLabeling_adj c j w y).mp hadj
    have hwy_val : w.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hwy
    rcases lt_or_gt_of_ne hwy_val with hlt | hgt
    · let d : ℕ := Nat.dist w.1 y.1
      have hd_eq : d = y.1 - w.1 := Nat.dist_eq_sub_of_le hlt.le
      refine ⟨p₀ + 1, q₀, Fin.cons d u₀, v₀, Fin.cases hdist_mem hu₀, hv₀, ?_, ?_⟩
      · simp [Walk.length_cons, ← hpq₀]
        omega
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hy_int : (y.1 : ℤ) = (w.1 : ℤ) + (d : ℤ) := by omega
        omega
    · let d : ℕ := Nat.dist w.1 y.1
      have hd_eq : d = w.1 - y.1 := by
        change Nat.dist w.1 y.1 = w.1 - y.1
        rw [Nat.dist_comm]
        exact Nat.dist_eq_sub_of_le hgt.le
      refine ⟨p₀, q₀ + 1, u₀, Fin.cons d v₀, hu₀, Fin.cases hdist_mem hv₀, ?_, ?_⟩
      · simp [Walk.length_cons, ← hpq₀]
        omega
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hy_int : (y.1 : ℤ) = (w.1 : ℤ) - (d : ℤ) := by omega
        omega

/-- Every monochromatic closed `m`-ball around `a` in `(diffEdgeLabeling c).labelGraph j` is
covered by the `2 * m + 1` charge sets `chargeSet c j m a t` for `t ∈ [-m, m]`. -/
theorem metricBall_subset_iUnion_chargeSet {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r)
    (j : Fin r) (m : ℕ) (a : ↥(Finset.Icc 1 N)) :
    ((diffEdgeLabeling c).labelGraph j).metricBall a m ⊆
      ⋃ t ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), chargeSet c j m a t := by
  intro x hx
  obtain ⟨P, hlen⟩ := mem_metricBall_iff_exists_walk.mp hx
  obtain ⟨p, q, u, v, hu, hv, hpq, hsum⟩ := walk_charge_representation c j P
  have hpq_le : p + q ≤ m := hpq.trans_le hlen
  let t : ℤ := (p : ℤ) - (q : ℤ)
  have ht_mem : t ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  exact Set.mem_iUnion₂.mpr ⟨t, ht_mem, mem_chargeSet_iff.mpr ⟨p, q, u, v, hu, hv, hpq_le, rfl,
    hsum⟩⟩

private lemma not_adj_chargeSet_of_lt {N r m : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {j : Fin r}
    (hm : ¬ HasBalancedSchurSolution (colorClass c j) m)
    {a x y : ↥(Finset.Icc 1 N)} {t : ℤ}
    (hx : x ∈ chargeSet c j m a t) (hy : y ∈ chargeSet c j m a t)
    (hyx : y.1 < x.1) (hadj : ((diffEdgeLabeling c).labelGraph j).Adj x y) : False := by
  obtain ⟨_, hdist_mem⟩ := (labelGraph_diffEdgeLabeling_adj c j x y).mp hadj
  let d : ℕ := Nat.dist x.1 y.1
  have hd_eq : d = x.1 - y.1 := by
    change Nat.dist x.1 y.1 = x.1 - y.1
    rw [Nat.dist_comm]
    exact Nat.dist_eq_sub_of_le hyx.le
  obtain ⟨p₁, q₁, u₁, v₁, hu₁, hv₁, hpq₁, ht₁, hx_eq⟩ := mem_chargeSet_iff.mp hx
  obtain ⟨p₂, q₂, u₂, v₂, hu₂, hv₂, hpq₂, ht₂, hy_eq⟩ := mem_chargeSet_iff.mp hy
  let s : ℕ := p₁ + q₂
  have hs_eq : q₁ + p₂ = s := by omega
  have hs_le : s ≤ m := by omega
  let z_mid : Fin (q₁ + p₂) → ℕ := Fin.addCases v₁ u₂
  let z_cast : Fin s → ℕ := fun i ↦ z_mid (Fin.cast hs_eq.symm i)
  let z_lhs : Fin (s + 1) → ℕ := Fin.cons d z_cast
  let w_rhs : Fin (p₁ + q₂) → ℕ := Fin.addCases u₁ v₂
  have hz_mid_mem : ∀ i : Fin (q₁ + p₂), z_mid i ∈ colorClass c j := by
    dsimp only [z_mid]
    exact Fin.addCases (fun k ↦ by rw [Fin.addCases_left]; exact hv₁ k)
      (fun k ↦ by rw [Fin.addCases_right]; exact hu₂ k)
  have hz_mem : ∀ i : Fin (s + 1), z_lhs i ∈ colorClass c j :=
    Fin.cases hdist_mem (fun i ↦ hz_mid_mem (Fin.cast hs_eq.symm i))
  have hw_mem : ∀ i : Fin (p₁ + q₂), w_rhs i ∈ colorClass c j := by
    dsimp only [w_rhs]
    exact Fin.addCases (fun k ↦ by rw [Fin.addCases_left]; exact hu₁ k)
      (fun k ↦ by rw [Fin.addCases_right]; exact hv₂ k)
  have hsum_cast : ∑ i : Fin s, z_cast i = ∑ k : Fin q₁, v₁ k + ∑ i : Fin p₂, u₂ i := by
    have hbij : ∑ i : Fin s, z_cast i = ∑ i : Fin (q₁ + p₂), z_mid i :=
      Fintype.sum_equiv (Fin.castOrderIso hs_eq.symm).toEquiv z_cast z_mid (fun _ ↦ rfl)
    rw [hbij]
    dsimp only [z_mid]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  have hsum_lhs : ∑ i : Fin (s + 1), z_lhs i =
      d + (∑ k : Fin q₁, v₁ k + ∑ i : Fin p₂, u₂ i) := by
    rw [Fin.sum_univ_succ]
    simp only [z_lhs, Fin.cons_zero, Fin.cons_succ, hsum_cast]
  have hsum_rhs : ∑ i : Fin (p₁ + q₂), w_rhs i = ∑ i : Fin p₁, u₁ i + ∑ k : Fin q₂, v₂ k := by
    dsimp only [w_rhs]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  have hsum_int : ((d + (∑ k : Fin q₁, v₁ k + ∑ i : Fin p₂, u₂ i) : ℕ) : ℤ) =
      ((∑ i : Fin p₁, u₁ i + ∑ k : Fin q₂, v₂ k : ℕ) : ℤ) := by
    have hd_int : (d : ℤ) = (x.1 : ℤ) - (y.1 : ℤ) := by omega
    push_cast
    omega
  have hsum_nat : ∑ i : Fin (s + 1), z_lhs i = ∑ i : Fin s, w_rhs i := by
    change ∑ i : Fin (s + 1), z_lhs i = ∑ i : Fin (p₁ + q₂), w_rhs i
    rw [hsum_lhs, hsum_rhs]
    exact_mod_cast hsum_int
  have hsol_s : HasBalancedSchurSolution (colorClass c j) s :=
    hasBalancedSchurSolution_iff.mpr
      (hasSchurEqSolution_iff.mpr ⟨z_lhs, w_rhs, hz_mem, hw_mem, hsum_nat⟩)
  exact hm (hsol_s.mono_param hs_le)

/-- If `colorClass c j` avoids the `m`-balanced Schur equation, then every charge set
`chargeSet c j m a t` is independent in `(diffEdgeLabeling c).labelGraph j`. -/
theorem isIndepSet_chargeSet_of_not_hasBalancedSchurSolution {N r : ℕ}
    (c : ↥(Finset.Icc 1 N) → Fin r) (j : Fin r) {m : ℕ}
    (hm : ¬ HasBalancedSchurSolution (colorClass c j) m)
    (a : ↥(Finset.Icc 1 N)) (t : ℤ) :
    ((diffEdgeLabeling c).labelGraph j).IsIndepSet (chargeSet c j m a t) := by
  intro x hx y hy hne hadj
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hxy | hyx
  · exact not_adj_chargeSet_of_lt hm hy hx hxy hadj.symm
  · exact not_adj_chargeSet_of_lt hm hx hy hyx hadj

/-- If `c` avoids monochromatic `m`-balanced Schur solutions, then every monochromatic closed
`m`-ball in `(diffEdgeLabeling c).labelGraph j` induces a `(2 * m + 1)`-colorable subgraph. -/
theorem colorable_induce_metricBall_diffEdgeLabeling {N r m : ℕ}
    (c : ↥(Finset.Icc 1 N) → Fin r) (havoid : ¬ HasMonoBalancedSchur c m)
    (a : ↥(Finset.Icc 1 N)) (j : Fin r) :
    (((diffEdgeLabeling c).labelGraph j).induce
      (((diffEdgeLabeling c).labelGraph j).metricBall a m)).Colorable (2 * m + 1) := by
  classical
  let G := (diffEdgeLabeling c).labelGraph j
  have hnot_j : ¬ HasBalancedSchurSolution (colorClass c j) m := fun hj ↦
    havoid (hasMonoBalancedSchur_iff.mpr
      (hasMonoSchurEq_iff.mpr ⟨j, hasBalancedSchurSolution_iff.mp hj⟩))
  have hcov := metricBall_subset_iUnion_chargeSet c j m a
  have hex : ∀ x : ↥(G.metricBall a m),
      ∃ t : ℤ, t ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) ∧ x.1 ∈ chargeSet c j m a t := by
    intro x
    simpa only [Set.mem_iUnion, exists_prop] using hcov x.2
  let chargeOf : ↥(G.metricBall a m) → ℤ := fun x ↦ Classical.choose (hex x)
  have hcharge_Icc : ∀ x, chargeOf x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
    fun x ↦ (Classical.choose_spec (hex x)).1
  have hcharge_mem : ∀ x, x.1 ∈ chargeSet c j m a (chargeOf x) :=
    fun x ↦ (Classical.choose_spec (hex x)).2
  have hidx_lt : ∀ x, (chargeOf x + (m : ℤ)).toNat < 2 * m + 1 := by
    intro x
    have hIcc := Finset.mem_Icc.mp (hcharge_Icc x)
    omega
  refine ⟨Coloring.mk (fun x ↦ ⟨(chargeOf x + (m : ℤ)).toNat, hidx_lt x⟩) ?_⟩
  intro x y hadj heq
  have hval := congrArg Fin.val heq
  dsimp only at hval
  have hxIcc := Finset.mem_Icc.mp (hcharge_Icc x)
  have hyIcc := Finset.mem_Icc.mp (hcharge_Icc y)
  have ht_eq : chargeOf x = chargeOf y := by omega
  have hy_mem : y.1 ∈ chargeSet c j m a (chargeOf x) := ht_eq ▸ hcharge_mem y
  have hadjG : G.Adj x.1 y.1 := hadj
  exact isIndepSet_chargeSet_of_not_hasBalancedSchurSolution c j hnot_j a (chargeOf x)
    (hcharge_mem x) hy_mem hadjG.ne hadjG

/-- If `c` avoids monochromatic `m`-balanced Schur solutions, then every monochromatic closed
`m`-ball in `(diffEdgeLabeling c).labelGraph j` induces a subgraph of chromatic number at most
`2 * m + 1`. -/
theorem chromaticNumber_induce_metricBall_diffEdgeLabeling_le {N r m : ℕ}
    (c : ↥(Finset.Icc 1 N) → Fin r) (havoid : ¬ HasMonoBalancedSchur c m)
    (a : ↥(Finset.Icc 1 N)) (j : Fin r) :
    (((diffEdgeLabeling c).labelGraph j).induce
      (((diffEdgeLabeling c).labelGraph j).metricBall a m)).chromaticNumber ≤ 2 * m + 1 := by
  have hcol := chromaticNumber_le_iff_colorable.mpr
    (colorable_induce_metricBall_diffEdgeLabeling c havoid a j)
  simpa using hcol

end ChargeSets

section BalancedUpperBounds

/-- **Upper Bound for Colorings Avoiding Balanced Schur Equations**: if `1 ≤ m` and
`c : ↥(Finset.Icc 1 N) → Fin r` avoids monochromatic solutions to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m`, then
`(N : ℝ) ≤ (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ))`. -/
theorem le_of_not_hasMonoBalancedSchur {m r N : ℕ} (hm : 1 ≤ m)
    {c : ↥(Finset.Icc 1 N) → Fin r} (hc : ¬ HasMonoBalancedSchur c m) :
    (N : ℝ) ≤ (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  have hχ : 2 ≤ 2 * m + 1 := by omega
  have hcard : Fintype.card ↥(Finset.Icc 1 N) = N := by
    simp [Nat.card_Icc]
  have hbound := card_le_of_isLocalEdgeColoring_factorial (q := r) (ℓ := m) (χ := 2 * m + 1)
    hm hχ (diffEdgeLabeling c) (isLocalEdgeColoring_diffEdgeLabeling c) (fun a j ↦
      chromaticNumber_le_iff_colorable.mpr
        (colorable_induce_metricBall_diffEdgeLabeling c hc a j))
  rw [hcard] at hbound
  simpa using hbound

/-- **Balanced Generalized Schur Number Bound**: for all `1 ≤ m` and `r : ℕ`,
`(balancedSchurNumber m r : ℝ) ≤ (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) + 1`. -/
theorem balancedSchurNumber_le {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (balancedSchurNumber m r : ℝ) ≤
      (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) + 1 := by
  rw [balancedSchurNumber_cast_le_add_one_iff hm]
  rintro N ⟨c, hc⟩
  exact le_of_not_hasMonoBalancedSchur hm hc

end BalancedUpperBounds

section GeneralBalancedCorollary

private lemma quotient_eq_div {a b m w : ℕ} (hba : b < a)
    (hbw : b = (a - b) * m + w) (hw : w < a - b) :
    m = b / (a - b) := by
  have hd : 0 < a - b := Nat.sub_pos_of_lt hba
  calc m = ((a - b) * m + w) / (a - b) := by
        rw [Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr hw), add_zero]
    _ = b / (a - b) := by rw [← hbw]

/-- Equivalence of the quotient threshold `1 ≤ m` and `a ≤ 2 * b` for positive integers `b < a`
with Euclidean division `b = (a - b) * m + w` and `w < a - b`. -/
theorem one_le_quotient_iff_le_two_mul {a b m w : ℕ} (hba : b < a)
    (hbw : b = (a - b) * m + w) (hw : w < a - b) :
    1 ≤ m ↔ a ≤ 2 * b := by
  have hd_pos : 0 < a - b := Nat.sub_pos_of_lt hba
  rw [quotient_eq_div hba hbw hw, Nat.le_div_iff_mul_le hd_pos, one_mul]
  omega

/-- Division-form interval bound for colorings avoiding `(a, b)` Schur solutions when `b < a` and
`a ≤ 2 * b`. -/
theorem le_of_not_hasMonoSchurEq_of_le_two_mul {a b r N : ℕ} (hba : b < a) (hab : a ≤ 2 * b)
    {c : ↥(Finset.Icc 1 N) → Fin r} (hc : ¬ HasMonoSchurEq c a b) :
    (N : ℝ) ≤
      (2 * ((b / (a - b) : ℕ) : ℝ) + 1) ^ r *
        (r.factorial : ℝ) ^ (1 / ((b / (a - b) : ℕ) : ℝ)) := by
  let d : ℕ := a - b
  let m : ℕ := b / d
  let w : ℕ := b % d
  have hd : 1 ≤ d := by omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hdiv : d * m + w = b := Nat.div_add_mod b d
  have ha_eq : (m + 1) * d + w = a := by
    calc (m + 1) * d + w = d * m + w + d := by ring
      _ = b + (a - b) := by rw [hdiv]
      _ = a := Nat.add_sub_of_le hba.le
  have hb_eq : m * d + w = b := by
    calc m * d + w = d * m + w := by ring
      _ = b := hdiv
  have hnot_bal : ¬ HasMonoBalancedSchur c m := by
    intro hbal
    rw [hasMonoBalancedSchur_iff] at hbal
    have hpad := hbal.pad (Nat.le_add_left 1 m) (t := d) (w := w) hd
    rw [ha_eq, hb_eq] at hpad
    exact hc hpad
  exact le_of_not_hasMonoBalancedSchur hm hnot_bal

/-- **Generalized Schur Number Bound (Division Form)**: for positive integers `b < a` with
`a ≤ 2 * b` and any `r : ℕ`, `(generalSchurNumber a b r : ℝ) ≤
(2 * ((b / (a - b) : ℕ) : ℝ) + 1) ^ r * (r.factorial : ℝ) ^ (1 / ((b / (a - b) : ℕ) : ℝ)) + 1`. -/
theorem generalSchurNumber_le_of_le_two_mul {a b : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hab : a ≤ 2 * b) (r : ℕ) :
    (generalSchurNumber a b r : ℝ) ≤
      (2 * ((b / (a - b) : ℕ) : ℝ) + 1) ^ r *
        (r.factorial : ℝ) ^ (1 / ((b / (a - b) : ℕ) : ℝ)) + 1 := by
  have ha : 1 ≤ a := (lt_of_le_of_lt hb hba).le
  rw [generalSchurNumber_cast_le_add_one_iff ha hb]
  rintro N ⟨c, hc⟩
  exact le_of_not_hasMonoSchurEq_of_le_two_mul hba hab hc

/-- **Generalized Schur Number Bound (Euclidean Division Form)**: for positive integers `b < a`
with `b = (a - b) * m + w`, `w < a - b`, `1 ≤ m`, and any `r : ℕ`,
`(generalSchurNumber a b r : ℝ) ≤ (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) + 1`. -/
theorem generalSchurNumber_le {a b m w : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hbw : b = (a - b) * m + w) (hw : w < a - b) (hm : 1 ≤ m) (r : ℕ) :
    (generalSchurNumber a b r : ℝ) ≤
      (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) + 1 := by
  have hab : a ≤ 2 * b := (one_le_quotient_iff_le_two_mul hba hbw hw).mp hm
  have hm_eq : m = b / (a - b) := quotient_eq_div hba hbw hw
  rw [hm_eq]
  exact generalSchurNumber_le_of_le_two_mul hb hba hab r

/-- **Upper Bound for Colorings Avoiding `(a, b)` Generalized Schur Equations**: for positive
integers `b < a` with `b = (a - b) * m + w`, `w < a - b`, and `1 ≤ m`, any `r`-coloring of `[N]`
avoiding monochromatic solutions to `x₁ + ⋯ + x_a = y₁ + ⋯ + y_b` satisfies
`(N : ℝ) ≤ (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ))`. -/
theorem le_of_not_hasMonoSchurEq {a b m w r N : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hbw : b = (a - b) * m + w) (hw : w < a - b) (hm : 1 ≤ m)
    {c : ↥(Finset.Icc 1 N) → Fin r} (hc : ¬ HasMonoSchurEq c a b) :
    (N : ℝ) ≤ (2 * m + 1 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  have ha : 1 ≤ a := (lt_of_le_of_lt hb hba).le
  exact (generalSchurNumber_cast_le_add_one_iff ha hb).mp
    (generalSchurNumber_le hb hba hbw hw hm r) N ⟨c, hc⟩

/-- Specialization of `generalSchurNumber_le` to `(a, b) = (12, 9)` (`d = 3, m = 3, w = 0`):
`(generalSchurNumber 12 9 r : ℝ) ≤ 7 ^ r * (r.factorial : ℝ) ^ (1 / (3 : ℝ)) + 1`. -/
theorem generalSchurNumber_twelve_nine_le (r : ℕ) :
    (generalSchurNumber 12 9 r : ℝ) ≤ 7 ^ r * (r.factorial : ℝ) ^ (1 / (3 : ℝ)) + 1 := by
  have h := generalSchurNumber_le (a := 12) (b := 9) (m := 3) (w := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) r
  norm_num at h
  exact h

end GeneralBalancedCorollary

section Witnesses

/-- Non-vacuity witness on `[4]` with `2` colors (`m = 1`): the classic `2`-coloring `{1, 4}` vs
`{2, 3}` of `Finset.Icc 1 4` avoids `x₁ + x₂ = y₁`, induces monochromatic `1`-balls of chromatic
number at most `3`, and satisfies `(4 : ℝ) ≤ (2 * 1 + 1) ^ 2 * (2!)^{1/1}`. -/
theorem exists_coloring_four_two_not_hasMonoBalancedSchur_one :
    ∃ c : ↥(Finset.Icc 1 4) → Fin 2,
      ¬ HasMonoBalancedSchur c 1 ∧
      (∀ (a : ↥(Finset.Icc 1 4)) (j : Fin 2),
        (((diffEdgeLabeling c).labelGraph j).induce
          (((diffEdgeLabeling c).labelGraph j).metricBall a 1)).chromaticNumber ≤ 3) ∧
      (4 : ℝ) ≤ (2 * (1 : ℕ) + 1 : ℝ) ^ (2 : ℕ) * ((2 : ℕ).factorial : ℝ) ^ (1 / (1 : ℝ)) := by
  let c : ↥(Finset.Icc 1 4) → Fin 2 := fun x ↦ if x.1 = 1 ∨ x.1 = 4 then 0 else 1
  have hc : ¬ HasMonoBalancedSchur c 1 := by
    rw [hasMonoBalancedSchur_iff, hasMonoSchurEq_iff_tuple]
    decide
  refine ⟨c, hc, fun a j ↦ ?_,
    by simpa using le_of_not_hasMonoBalancedSchur (N := 4) (by decide) hc⟩
  have hcol := chromaticNumber_induce_metricBall_diffEdgeLabeling_le (m := 1) c hc a j
  norm_num at hcol
  exact hcol

/-- Non-vacuity witness instantiating the generalized Schur bound on `(a, b) = (12, 9)` with
Euclidean parameters `(m, w) = (3, 0)` and nontrivial lower bound `2 ≤ generalSchurNumber 12 9 1`.
-/
theorem exists_twelve_nine_parameters_and_bound :
    (1 : ℕ) ≤ 9 ∧ (9 : ℕ) < 12 ∧ (9 : ℕ) = (12 - 9) * 3 + 0 ∧ (0 : ℕ) < 12 - 9 ∧
      (1 : ℕ) ≤ 3 ∧ 2 ≤ generalSchurNumber 12 9 1 ∧
      ∀ r : ℕ,
        (generalSchurNumber 12 9 r : ℝ) ≤ 7 ^ r * (r.factorial : ℝ) ^ (1 / (3 : ℝ)) + 1 := by
  have hnot1 : ¬ ForcesMonoSchurEq 12 9 1 1 := by
    intro h
    rw [forcesMonoSchurEq_iff] at h
    have hc0 := h (fun _ ↦ 0)
    rw [hasMonoSchurEq_iff] at hc0
    obtain ⟨_, hsol⟩ := hc0
    obtain ⟨x, y, hx, hy, hsum⟩ := hasSchurEqSolution_iff.mp hsol
    have hx1 : ∀ i : Fin 12, x i = 1 := fun i ↦ by
      have h1 := pos_of_mem_colorClass (hx i)
      have h2 := le_of_mem_colorClass (hx i)
      omega
    have hy1 : ∀ k : Fin 9, y k = 1 := fun k ↦ by
      have h1 := pos_of_mem_colorClass (hy k)
      have h2 := le_of_mem_colorClass (hy k)
      omega
    simp only [hx1, hy1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum
    omega
  have hgt1 : 1 < generalSchurNumber 12 9 1 :=
    (lt_generalSchurNumber_iff (by decide) (by decide)).mpr hnot1
  exact ⟨by decide, by decide, by decide, by decide, by decide, by omega,
    generalSchurNumber_twelve_nine_le⟩

end Witnesses

end Papers.arxiv_2605_15147
