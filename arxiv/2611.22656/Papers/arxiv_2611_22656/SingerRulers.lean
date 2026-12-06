module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther Notik, "Golomb rulers with real
   marks: the real and integer optima agree up to ten marks", arXiv:2611.22656,
   https://arxiv.org/abs/2611.22656v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Singer
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2611_22656.Basic

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Singer Rulers and Chamber Optimality (`sec:singer`)

This module formalizes Section 7 of Esther Notik, *Golomb rulers with
real marks: the real and integer optima agree up to ten marks*
(`main.tex`, `arXiv:2611.22656v1`).

## Main declarations

- **Cyclic cutting of `(v, n, 1)`-difference sets**: `diffSetCutSet`, `diffSetCutRuler`,
  `diffSetCutRuler_marks_lt`, `length_diffSetCutRuler_lt`, `length_diffSetCutRuler_le`,
  `cyclicGapAt`, `cyclicGapAt_pos`, `length_add_cyclicGapAt`,
  `length_diffSetCutRuler_eq_sub_cyclicGapAt`, `cyclicGapAt_eq_val_sub_of_one_lt`.
- **Shortest-cut and Singer rulers**: `shortestDiffSetCutStart`, `shortestDiffSetCutRuler`,
  `singerRuler`, `singerRuler_length_le_cut`, `cyclicGapAt_le_singerRuler`,
  `length_singerRuler_lt`.
- **$n = 10$ optimal ruler as a `(91, 10, 1)`-difference set**:
  `isDifferenceSet_optTen_zmod_ninetyOne`, `optTenRuler`, `optTenRuler_marks`,
  `optTenRuler_length`.
- **Chamber optimality, dual certificates, and small witnesses**: `IsUniqueChamberShortest`,
  `SingerChamberOptimality`, `isUniqueChamberShortest_of_dualCertificate`,
  `isUniqueChamberShortest_of_le_one`, `isUniqueChamberShortest_length_one`,
  `singerTwoRuler`, `singerThreeRuler`,
  `isUniqueChamberShortest_singerTwoRuler`, `isUniqueChamberShortest_singerThreeRuler`,
  `isUniqueChamberShortest_singerRuler_two`, `isUniqueChamberShortest_singerRuler_three`,
  `singerChamberOptimality_conj_form`.

## Source correspondence

- Section 7: `diffSetCutRuler`, `cyclicGapAt`, `singerRuler`,
  `singerRuler_length_le_cut`, `isDifferenceSet_optTen_zmod_ninetyOne`, `optTenRuler`.
- Conjecture 1: `IsUniqueChamberShortest`,
  `SingerChamberOptimality`, `singerChamberOptimality_conj_form`,
  `isUniqueChamberShortest_singerRuler_two`, `isUniqueChamberShortest_singerRuler_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Golomb

open scoped Matrix

private lemma intRuler_length_eq_last {n : ℕ} (r : IntGolombRuler n) (hn : 0 < n) :
    r.length = r.marks ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  have hdef : r.length =
      if h : 0 < n then r.marks ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0 := rfl
  rw [hdef]
  simp only [hn, ↓reduceDIte]

/-! ### Cyclic cutting of `(v, n, 1)` difference sets into integer Golomb rulers -/

/-- The set of shifted integer representatives `(x - d₀).val ∈ [0, v)` of a subset
`D ⊆ ZMod v` starting at `d₀`. -/
def diffSetCutSet {v : ℕ} (D : Finset (ZMod v)) (d₀ : ZMod v) : Finset ℕ :=
  D.image fun x ↦ (x - d₀).val

@[simp]
theorem card_diffSetCutSet {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (d₀ : ZMod v) :
    (diffSetCutSet D d₀).card = D.card := by
  refine Finset.card_image_of_injective D fun a b hab ↦ ?_
  exact sub_left_inj.mp (ZMod.val_injective v hab)

theorem zero_mem_diffSetCutSet {v : ℕ} {D : Finset (ZMod v)} {d₀ : ZMod v}
    (hd₀ : d₀ ∈ D) : 0 ∈ diffSetCutSet D d₀ :=
  Finset.mem_image.mpr ⟨d₀, hd₀, by simp⟩

theorem lt_of_mem_diffSetCutSet {v : ℕ} [NeZero v] {D : Finset (ZMod v)} {d₀ : ZMod v}
    {m : ℕ} (hm : m ∈ diffSetCutSet D d₀) : m < v := by
  rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
  exact ZMod.val_lt _

/-- Cutting a `(v, n, 1)`-difference set `D ⊆ ZMod v` at a starting element `d₀ ∈ D` yields an
`n`-mark integer Golomb ruler in `[0, v)`. -/
def diffSetCutRuler {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) : IntGolombRuler n where
  marks := (diffSetCutSet D d₀).orderEmbOfFin (by rw [card_diffSetCutSet, hD.card])
  zero_mark hn := by
    have hmem : 0 ∈ diffSetCutSet D d₀ := zero_mem_diffSetCutSet hd₀
    have hrange : 0 ∈ Set.range
        ((diffSetCutSet D d₀).orderEmbOfFin (by rw [card_diffSetCutSet, hD.card])) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hmem
    rcases hrange with ⟨j, hj⟩
    have hj' : (⟨0, hn⟩ : Fin n) ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le j.1)
    have hmono := ((diffSetCutSet D d₀).orderEmbOfFin
      (by rw [card_diffSetCutSet, hD.card])).monotone hj'
    rw [hj] at hmono
    exact Nat.le_zero.mp hmono
  strictMono :=
    ((diffSetCutSet D d₀).orderEmbOfFin (by rw [card_diffSetCutSet, hD.card])).strictMono
  diff_inj i j k l hij hkl hne heq := by
    let e := (diffSetCutSet D d₀).orderEmbOfFin (by rw [card_diffSetCutSet, hD.card])
    have hi_mem : e i ∈ diffSetCutSet D d₀ := (diffSetCutSet D d₀).orderEmbOfFin_mem _ i
    have hj_mem : e j ∈ diffSetCutSet D d₀ := (diffSetCutSet D d₀).orderEmbOfFin_mem _ j
    have hk_mem : e k ∈ diffSetCutSet D d₀ := (diffSetCutSet D d₀).orderEmbOfFin_mem _ k
    have hl_mem : e l ∈ diffSetCutSet D d₀ := (diffSetCutSet D d₀).orderEmbOfFin_mem _ l
    rcases Finset.mem_image.mp hi_mem with ⟨b, hbD, hbe⟩
    rcases Finset.mem_image.mp hj_mem with ⟨a, haD, hae⟩
    rcases Finset.mem_image.mp hk_mem with ⟨d, hdD, hde⟩
    rcases Finset.mem_image.mp hl_mem with ⟨c, hcD, hce⟩
    have hij_lt : e i < e j := e.strictMono hij
    have hkl_lt : e k < e l := e.strictMono hkl
    have hab_ne : a ≠ b := fun hab ↦ by rw [hab, hbe] at hae; exact hij_lt.ne hae
    have hcd_ne : c ≠ d := fun hcd ↦ by rw [hcd, hde] at hce; exact hkl_lt.ne hce
    have hcast : ((e j - e i : ℕ) : ZMod v) = ((e l - e k : ℕ) : ZMod v) :=
      congrArg Nat.cast heq
    rw [Nat.cast_sub hij_lt.le, Nat.cast_sub hkl_lt.le,
      ← hae, ← hbe, ← hce, ← hde,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    have hdiff_eq : a - b = c - d := by linear_combination hcast
    have hab_off : (a, b) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨haD, hbD, hab_ne⟩
    have hcd_off : (c, d) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨hcD, hdD, hcd_ne⟩
    have hpair : (a, b) = (c, d) :=
      Finset.IsDifferenceSet.injOn_sub_of_one hD hab_off hcd_off hdiff_eq
    have hac : a = c := congrArg Prod.fst hpair
    have hbd : b = d := congrArg Prod.snd hpair
    have hjl : j = l := e.injective (by rw [← hae, ← hce, hac])
    have hik : i = k := e.injective (by rw [← hbe, ← hde, hbd])
    exact hne (Prod.ext hik hjl)

theorem diffSetCutRuler_marks_mem {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) (i : Fin n) :
    (diffSetCutRuler hD d₀ hd₀).marks i ∈ diffSetCutSet D d₀ :=
  (diffSetCutSet D d₀).orderEmbOfFin_mem _ i

theorem diffSetCutRuler_marks_lt {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) (i : Fin n) :
    (diffSetCutRuler hD d₀ hd₀).marks i < v :=
  lt_of_mem_diffSetCutSet (diffSetCutRuler_marks_mem hD d₀ hd₀ i)

theorem length_diffSetCutRuler_lt {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    (diffSetCutRuler hD d₀ hd₀).length < v := by
  have hn : 0 < n := by
    rw [← hD.card]
    exact Finset.card_pos.mpr ⟨d₀, hd₀⟩
  rw [intRuler_length_eq_last _ hn]
  exact diffSetCutRuler_marks_lt hD d₀ hd₀ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

theorem length_diffSetCutRuler_le {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    (diffSetCutRuler hD d₀ hd₀).length ≤ v - 1 :=
  Nat.le_sub_one_of_lt (length_diffSetCutRuler_lt hD d₀ hd₀)

theorem mem_diffSetCutSet_le_length {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) {m : ℕ}
    (hm : m ∈ diffSetCutSet D d₀) : m ≤ (diffSetCutRuler hD d₀ hd₀).length := by
  have hn : 0 < n := hD.card ▸ Finset.card_pos.mpr ⟨d₀, hd₀⟩
  let e := (diffSetCutSet D d₀).orderEmbOfFin (by rw [card_diffSetCutSet, hD.card])
  have hmem_range : m ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr hm
  rcases hmem_range with ⟨j, rfl⟩
  have hj_le : j ≤ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)
  have hmono : e j ≤ e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := e.monotone hj_le
  rw [intRuler_length_eq_last _ hn]
  exact hmono

private lemma sup_diffSetCutSet_eq_length {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    (diffSetCutSet D d₀).sup id = (diffSetCutRuler hD d₀ hd₀).length := by
  have hn : 0 < n := hD.card ▸ Finset.card_pos.mpr ⟨d₀, hd₀⟩
  refine le_antisymm (Finset.sup_le fun m hm ↦ mem_diffSetCutSet_le_length hD d₀ hd₀ hm) ?_
  have hlast_mem : (diffSetCutRuler hD d₀ hd₀).length ∈ diffSetCutSet D d₀ := by
    rw [intRuler_length_eq_last _ hn]
    exact diffSetCutRuler_marks_mem hD d₀ hd₀ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  exact Finset.le_sup (f := id) hlast_mem

/-- The cyclic gap in `ZMod v` immediately preceding `d₀ ∈ D`. -/
def cyclicGapAt {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) : ℕ :=
  v - (diffSetCutRuler hD d₀ hd₀).length

theorem cyclicGapAt_pos {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    0 < cyclicGapAt hD d₀ hd₀ :=
  Nat.sub_pos_of_lt (length_diffSetCutRuler_lt hD d₀ hd₀)

theorem length_add_cyclicGapAt {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    (diffSetCutRuler hD d₀ hd₀).length + cyclicGapAt hD d₀ hd₀ = v :=
  Nat.add_sub_cancel' (length_diffSetCutRuler_lt hD d₀ hd₀).le

theorem length_diffSetCutRuler_eq_sub_cyclicGapAt {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    (diffSetCutRuler hD d₀ hd₀).length = v - cyclicGapAt hD d₀ hd₀ := by
  have h := length_add_cyclicGapAt hD d₀ hd₀
  omega

theorem cyclicGapAt_eq_val_sub_of_one_lt {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (hn : 1 < n) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    ∃ d_prev ∈ D, d_prev ≠ d₀ ∧
      (diffSetCutRuler hD d₀ hd₀).length = (d_prev - d₀).val ∧
      cyclicGapAt hD d₀ hd₀ = (d₀ - d_prev).val ∧
      ∀ x ∈ D, x ≠ d₀ → cyclicGapAt hD d₀ hd₀ ≤ (d₀ - x).val := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hlen : (diffSetCutRuler hD d₀ hd₀).length = (diffSetCutRuler hD d₀ hd₀).marks last :=
    intRuler_length_eq_last _ (by omega)
  have hmem := diffSetCutRuler_marks_mem hD d₀ hd₀ last
  rcases Finset.mem_image.mp hmem with ⟨d_prev, hd_prev, hval⟩
  have hpos_last : 0 < (diffSetCutRuler hD d₀ hd₀).marks last := by
    rw [← (diffSetCutRuler hD d₀ hd₀).zero_mark (by omega)]
    exact (diffSetCutRuler hD d₀ hd₀).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hne : d_prev ≠ d₀ := by
    intro heq
    rw [heq, sub_self, ZMod.val_zero] at hval
    omega
  have hsub_ne : d_prev - d₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg_val : (d₀ - d_prev).val = v - (d_prev - d₀).val := by
    have hneg : d₀ - d_prev = -(d_prev - d₀) := by ring
    rw [hneg, ZMod.neg_val]
    simp [hsub_ne]
  have hgap : cyclicGapAt hD d₀ hd₀ = (d₀ - d_prev).val := by
    rw [cyclicGapAt, hlen, ← hval, hneg_val]
  refine ⟨d_prev, hd_prev, hne, by rw [hlen, hval], hgap, fun x hxD hxne ↦ ?_⟩
  have hx_le : (x - d₀).val ≤ (diffSetCutRuler hD d₀ hd₀).length :=
    mem_diffSetCutSet_le_length hD d₀ hd₀ (Finset.mem_image.mpr ⟨x, hxD, rfl⟩)
  have hx_sub_ne : x - d₀ ≠ 0 := sub_ne_zero.mpr hxne
  have hx_neg_val : (d₀ - x).val = v - (x - d₀).val := by
    have hneg : d₀ - x = -(x - d₀) := by ring
    rw [hneg, ZMod.neg_val]
    simp [hx_sub_ne]
  rw [cyclicGapAt, hx_neg_val]
  exact Nat.sub_le_sub_left hx_le v

/-! ### Shortest-cut rulers and Singer rulers -/

/-- A starting element `d₀ ∈ D` minimizing `(diffSetCutRuler hD d₀ hd₀).length`, i.e.,
maximizing the cyclic gap immediately preceding `d₀`. -/
noncomputable def shortestDiffSetCutStart {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (hn : 0 < n) : ZMod v :=
  by classical
  have hne : D.Nonempty := Finset.card_pos.mp (hD.card ▸ hn)
  exact (Finset.exists_min_image D (fun d₀ ↦ (diffSetCutSet D d₀).sup id) hne).choose

theorem shortestDiffSetCutStart_mem {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (hn : 0 < n) :
    shortestDiffSetCutStart hD hn ∈ D := by
  classical
  have hne : D.Nonempty := Finset.card_pos.mp (hD.card ▸ hn)
  exact (Finset.exists_min_image D (fun d₀ ↦ (diffSetCutSet D d₀).sup id) hne).choose_spec.1

/-- The shortest Golomb ruler obtained by cutting a `(v, n, 1)`-difference set `D` at a largest
cyclic gap. -/
noncomputable def shortestDiffSetCutRuler {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (hn : 0 < n) : IntGolombRuler n :=
  diffSetCutRuler hD (shortestDiffSetCutStart hD hn) (shortestDiffSetCutStart_mem hD hn)

theorem shortestDiffSetCutRuler_length_le {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (hn : 0 < n) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) :
    (shortestDiffSetCutRuler hD hn).length ≤ (diffSetCutRuler hD d₀ hd₀).length := by
  classical
  have hne : D.Nonempty := Finset.card_pos.mp (hD.card ▸ hn)
  have hmin := (Finset.exists_min_image D (fun d ↦ (diffSetCutSet D d).sup id) hne).choose_spec.2
    d₀ hd₀
  change (diffSetCutSet D (shortestDiffSetCutStart hD hn)).sup id ≤
    (diffSetCutSet D d₀).sup id at hmin
  rw [sup_diffSetCutSet_eq_length hD _ (shortestDiffSetCutStart_mem hD hn),
    sup_diffSetCutSet_eq_length hD d₀ hd₀] at hmin
  exact hmin

/-- The canonical Singer ruler associated to a prime power `m` and coprime multiplier `t` modulo
`m ^ 2 + m + 1`, obtained by cutting `t • (Finset.singerDifferenceSet m)` at a largest gap. -/
noncomputable def singerRuler {m t : ℕ} (hm : IsPrimePow m)
    (ht : Nat.Coprime t (m ^ 2 + m + 1)) : IntGolombRuler (m + 1) :=
  shortestDiffSetCutRuler (Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht)
    (Nat.succ_pos m)

/-- Cutting `t • (Finset.singerDifferenceSet m)` at any starting element produces a Golomb ruler
at least as long as `singerRuler hm ht`. -/
theorem singerRuler_length_le_cut {m t : ℕ} (hm : IsPrimePow m)
    (ht : Nat.Coprime t (m ^ 2 + m + 1)) (d₀ : ZMod (m ^ 2 + m + 1))
    (hd₀ : d₀ ∈ (Finset.singerDifferenceSet m).image (t • ·)) :
    (singerRuler hm ht).length ≤
      (diffSetCutRuler
        (Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht) d₀ hd₀).length :=
  shortestDiffSetCutRuler_length_le (Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht)
    (Nat.succ_pos m) d₀ hd₀

/-- Equivalently, the cyclic gap preceding the cut point of `singerRuler hm ht` is at least the
cyclic gap preceding any element `d₀` of `t • (Finset.singerDifferenceSet m)`. -/
theorem cyclicGapAt_le_singerRuler {m t : ℕ} (hm : IsPrimePow m)
    (ht : Nat.Coprime t (m ^ 2 + m + 1)) (d₀ : ZMod (m ^ 2 + m + 1))
    (hd₀ : d₀ ∈ (Finset.singerDifferenceSet m).image (t • ·)) :
    cyclicGapAt (Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht) d₀ hd₀ ≤
      cyclicGapAt (Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht)
        (shortestDiffSetCutStart
          (Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht) (Nat.succ_pos m))
        (shortestDiffSetCutStart_mem
          (Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht) (Nat.succ_pos m)) := by
  let hD := Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht
  exact Nat.sub_le_sub_left (shortestDiffSetCutRuler_length_le hD (Nat.succ_pos m) d₀ hd₀) _

theorem length_singerRuler_lt {m t : ℕ} (hm : IsPrimePow m)
    (ht : Nat.Coprime t (m ^ 2 + m + 1)) :
    (singerRuler hm ht).length < m ^ 2 + m + 1 := by
  let hD := Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht
  exact length_diffSetCutRuler_lt hD (shortestDiffSetCutStart hD (Nat.succ_pos m))
    (shortestDiffSetCutStart_mem hD (Nat.succ_pos m))

/-! ### The `n = 10` optimal ruler as a `(91, 10, 1)` Singer difference set -/

private lemma isDifferenceSet_one_of_surj {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {v k : ℕ} {D : Finset G} (hv : Fintype.card G = v) (hk : D.card = k)
    (hmul : k * (k - 1) = v - 1)
    (hsurj : ∀ d : G, d ≠ 0 → ∃ a ∈ D, ∃ b ∈ D, a - b = d) :
    D.IsDifferenceSet v k 1 := by
  classical
  refine Finset.isDifferenceSet_iff.mpr ⟨hv, hk, fun d hd ↦ ?_⟩
  have hsub : D.offDiag.image (fun p : G × G ↦ p.1 - p.2) ⊆
      (Finset.univ : Finset G).erase 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact Finset.mem_erase.mpr
      ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2, Finset.mem_univ _⟩
  have hsup : (Finset.univ : Finset G).erase 0 ⊆
      D.offDiag.image (fun p : G × G ↦ p.1 - p.2) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hx0, _⟩
    rcases hsurj x hx0 with ⟨a, ha, b, hb, hab⟩
    have hne : a ≠ b := fun heq ↦ hx0 (by rw [← hab, heq, sub_self])
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, hab⟩
  have heq_img : D.offDiag.image (fun p : G × G ↦ p.1 - p.2) =
      (Finset.univ : Finset G).erase 0 :=
    Finset.Subset.antisymm hsub hsup
  have himg : (D.offDiag.image fun p : G × G ↦ p.1 - p.2).card = v - 1 := by
    rw [heq_img, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hv]
  have hoff : D.offDiag.card = v - 1 := by
    rw [Finset.offDiag_card, hk, ← Nat.mul_sub_one, hmul]
  have hinj : Set.InjOn (fun p : G × G ↦ p.1 - p.2) (D.offDiag : Set (G × G)) :=
    Finset.injOn_of_card_image_eq (himg.trans hoff.symm)
  have hd_mem : d ∈ D.offDiag.image (fun p : G × G ↦ p.1 - p.2) := by
    rw [heq_img]; exact Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩
  rcases Finset.mem_image.mp hd_mem with ⟨p, hp, hpd⟩
  have hfilt : (D ×ˢ D).filter (fun q : G × G ↦ q.1 - q.2 = d) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, hqd⟩
      have hq_ne : q.1 ≠ q.2 := fun heq ↦ hd (by rw [← hqd, heq, sub_self])
      exact hinj (Finset.mem_offDiag.mpr ⟨hq1, hq2, hq_ne⟩) hp (hqd.trans hpd.symm)
    · rintro rfl
      exact ⟨⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩, hpd⟩
  rw [hfilt, Finset.card_singleton]

private lemma optTen_surj :
    ∀ d : ZMod 91, d ≠ 0 →
      ∃ a ∈ ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset (ZMod 91)),
        ∃ b ∈ ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset (ZMod 91)), a - b = d := by
  decide

/-- The optimal `10`-mark Golomb ruler `{0, 1, 6, 10, 23, 26, 34, 41, 53, 55}` is a
`(91, 10, 1)`-difference set in `ZMod 91`. -/
theorem isDifferenceSet_optTen_zmod_ninetyOne :
    ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset (ZMod 91)).IsDifferenceSet 91 10 1 :=
  isDifferenceSet_one_of_surj (ZMod.card 91) (by decide) (by decide) optTen_surj

private lemma diffSetCutRuler_marks_eq_of_strictMono {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v n 1) (d₀ : ZMod v) (hd₀ : d₀ ∈ D) (g : Fin n → ℕ)
    (hg_mono : StrictMono g) (hg_mem : ∀ i, g i ∈ diffSetCutSet D d₀) :
    (diffSetCutRuler hD d₀ hd₀).marks = g := by
  ext i
  exact (congrFun ((diffSetCutSet D d₀).orderEmbOfFin_unique
    (by rw [card_diffSetCutSet, hD.card]) hg_mem hg_mono) i).symm

/-- The optimal `10`-mark integer Golomb ruler `{0, 1, 6, 10, 23, 26, 34, 41, 53, 55}` realized as
the cyclic cut of the `(91, 10, 1)`-difference set at `0`. -/
def optTenRuler : IntGolombRuler 10 :=
  diffSetCutRuler isDifferenceSet_optTen_zmod_ninetyOne 0 (by decide)

theorem optTenRuler_marks :
    optTenRuler.marks = ![0, 1, 6, 10, 23, 26, 34, 41, 53, 55] :=
  diffSetCutRuler_marks_eq_of_strictMono isDifferenceSet_optTen_zmod_ninetyOne 0 (by decide)
    ![0, 1, 6, 10, 23, 26, 34, 41, 53, 55] (by decide) (by decide)

theorem optTenRuler_length : optTenRuler.length = 55 := by
  rw [intRuler_length_eq_last optTenRuler (by decide), optTenRuler_marks]
  rfl

/-! ### Chamber optimality predicate, conjecture, dual certificates, and small witnesses -/

/-- A real $1$-separated ruler `r` is the *unique shortest point* of its chamber if in every
valid chamber containing `r.gaps`, every gap vector `g` has total length at least `r.length`, with
equality only when `g = r.gaps`. -/
def IsUniqueChamberShortest {n : ℕ} (r : RealSeparatedRuler n) : Prop :=
  ∀ σ, IsValidChamberSign n σ → r.gaps ∈ chamber n σ →
    ∀ g ∈ chamber n σ, r.length ≤ ∑ t, g t ∧ (∑ t, g t = r.length → g = r.gaps)

/-- **Conjecture 1**: for every prime power `m` and every
multiplier `t` coprime to `m ^ 2 + m + 1`, the Singer ruler `singerRuler hm ht` is the unique
shortest point of its chamber. -/
def SingerChamberOptimality : Prop :=
  ∀ (m t : ℕ) (hm : IsPrimePow m) (ht : Nat.Coprime t (m ^ 2 + m + 1)),
    IsUniqueChamberShortest (singerRuler hm ht).toRealRuler

theorem singerChamberOptimality_conj_form :
    SingerChamberOptimality ↔
      ∀ (m t : ℕ) (hm : IsPrimePow m) (ht : Nat.Coprime t (m ^ 2 + m + 1)),
        IsUniqueChamberShortest (singerRuler hm ht).toRealRuler :=
  Iff.rfl

/-- **Dual certificate criterion**: if `n - 1` tight chamber rows `e i ∈ relationSet n` with
signs `s i ∈ {1, -1}` and strictly positive multipliers `y i > 0` satisfy
`∑ i, y i * s i • e i = (1, ..., 1)` and have nonzero determinant, then `r` is the unique
shortest point of its chamber. -/
theorem isUniqueChamberShortest_of_dualCertificate {n : ℕ} (r : RealSeparatedRuler n)
    (e : Fin (n - 1) → (Fin (n - 1) → ℤ)) (s : Fin (n - 1) → ℤ) (y : Fin (n - 1) → ℝ)
    (he : ∀ i, e i ∈ relationSet n)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hy : ∀ i, 0 < y i)
    (htight : ∀ i, (s i : ℝ) * ∑ t, (e i t : ℝ) * r.gaps t = 1)
    (hcomb : ∀ t, ∑ i, y i * (s i : ℝ) * (e i t : ℝ) = 1)
    (hdet : (Matrix.of fun i t : Fin (n - 1) ↦ e i t).det ≠ 0) :
    IsUniqueChamberShortest r := by
  intro σ hσ hr_ch g hg_ch
  have hσ_eq : ∀ i, σ (e i) = s i := fun i ↦ by
    have hge := hr_ch (e i) (he i)
    rcases hσ.2.1 (e i) (he i) with h1 | h1 <;> rcases hs i with h2 | h2
    · rw [h1, h2]
    · exfalso
      have ht := htight i
      rw [h1, Int.cast_one, one_mul] at hge
      rw [h2, Int.cast_neg, Int.cast_one, neg_one_mul] at ht
      linarith
    · exfalso
      have ht := htight i
      rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul] at hge
      rw [h2, Int.cast_one, one_mul] at ht
      linarith
    · rw [h1, h2]
  have hsum_eq : ∀ w : Fin (n - 1) → ℝ,
      ∑ t, w t = ∑ i, y i * ((σ (e i) : ℝ) * ∑ t, (e i t : ℝ) * w t) := fun w ↦ by
    calc
      ∑ t, w t = ∑ t, (∑ i, y i * (s i : ℝ) * (e i t : ℝ)) * w t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hcomb t, one_mul]
      _ = ∑ t, ∑ i, y i * ((s i : ℝ) * ((e i t : ℝ) * w t)) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, ∑ t, y i * ((s i : ℝ) * ((e i t : ℝ) * w t)) := Finset.sum_comm
      _ = ∑ i, y i * ((σ (e i) : ℝ) * ∑ t, (e i t : ℝ) * w t) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, hσ_eq i]
  have hlen : r.length = ∑ i, y i := by
    rw [← r.sum_gaps_eq_length, hsum_eq r.gaps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσ_eq i, htight i, mul_one]
  have hge : r.length ≤ ∑ t, g t := by
    rw [hlen, hsum_eq g]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact le_mul_of_one_le_right (hy i).le (hg_ch (e i) (he i))
  refine ⟨hge, fun heq ↦ ?_⟩
  have hdiff_sum : ∑ i, y i * ((σ (e i) : ℝ) * ∑ t, (e i t : ℝ) * g t - 1) = 0 := by
    have h0 : ∑ t, g t - r.length = 0 := sub_eq_zero.mpr heq
    rw [hsum_eq g, hlen] at h0
    simpa [mul_sub, Finset.sum_sub_distrib] using h0
  have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
      y i * ((σ (e i) : ℝ) * ∑ t, (e i t : ℝ) * g t - 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hy i).le (sub_nonneg.mpr (hg_ch (e i) (he i)))).mp hdiff_sum
  let Mℤ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := Matrix.of fun i t ↦ e i t
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Mℤ.map Int.cast
  have hM_mul : M *ᵥ (g - r.gaps) = 0 := by
    ext i
    have hi := mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i))
    have hgap1 : (σ (e i) : ℝ) * ∑ t, (e i t : ℝ) * g t = 1 := by
      rcases hi with hy0 | hg1
      · exfalso; exact (hy i).ne' hy0
      · exact sub_eq_zero.mp hg1
    have hgap2 : (σ (e i) : ℝ) * ∑ t, (e i t : ℝ) * r.gaps t = 1 := by
      rw [hσ_eq i]; exact htight i
    have hs_ne : (σ (e i) : ℝ) ≠ 0 := by
      rw [hσ_eq i]
      rcases hs i with h1 | h1 <;> rw [h1] <;> norm_num
    have hrow : ∑ t, (e i t : ℝ) * g t = ∑ t, (e i t : ℝ) * r.gaps t :=
      mul_left_cancel₀ hs_ne (hgap1.trans hgap2.symm)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.map_apply, Mℤ, Matrix.of_apply,
      Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hrow
  have hdet_real : M.det ≠ 0 := by
    have hmap : M.det = (Mℤ.det : ℝ) := by
      simpa [M] using (RingHom.map_det (Int.castRingHom ℝ) Mℤ).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr hdet
  have hsub0 : g - r.gaps = 0 := by
    have hinv := congrArg (M⁻¹ *ᵥ ·) hM_mul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (Ne.isUnit hdet_real),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  exact sub_eq_zero.mp hsub0

theorem isUniqueChamberShortest_of_le_one {n : ℕ} (hn : n ≤ 1) (r : RealSeparatedRuler n) :
    IsUniqueChamberShortest r := by
  intro _ _ _ g _
  have h0 : n - 1 = 0 := by omega
  have hsub : ∀ w : Fin (n - 1) → ℝ, w = r.gaps := fun w ↦
    funext fun i ↦ Fin.elim0 (h0 ▸ i)
  rw [hsub g]
  exact ⟨le_of_eq r.sum_gaps_eq_length.symm, fun _ ↦ rfl⟩

private lemma gaps_apply_eq_of_ind {n : ℕ} (r : RealSeparatedRuler n) (t : Fin (n - 1))
    (hind : intervalIndicator (n - 1) t.1 (t.1 + 1) = Pi.single t 1) :
    r.gaps t = r.marks ⟨t.1 + 1, by omega⟩ - r.marks ⟨t.1, by omega⟩ := by
  have hi_le : (⟨t.1, by omega⟩ : Fin n) ≤ ⟨t.1 + 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_succ _)
  have hsum := r.sum_indicator_gaps_eq_diff hi_le
  change ∑ s : Fin (n - 1), (intervalIndicator (n - 1) t.1 (t.1 + 1) s : ℝ) * r.gaps s =
    r.marks ⟨t.1 + 1, by omega⟩ - r.marks ⟨t.1, by omega⟩ at hsum
  rw [hind] at hsum
  simpa [Pi.single_apply] using hsum

private lemma gaps_three_eq (r : RealSeparatedRuler 3) :
    r.gaps = ![r.marks 1 - r.marks 0, r.marks 2 - r.marks 1] := by
  ext t
  fin_cases t <;> dsimp only
  · exact gaps_apply_eq_of_ind r 0 (by decide)
  · exact gaps_apply_eq_of_ind r 1 (by decide)

private lemma gaps_four_eq (r : RealSeparatedRuler 4) :
    r.gaps = ![r.marks 1 - r.marks 0, r.marks 2 - r.marks 1, r.marks 3 - r.marks 2] := by
  ext t
  fin_cases t <;> dsimp only
  · exact gaps_apply_eq_of_ind r 0 (by decide)
  · exact gaps_apply_eq_of_ind r 1 (by decide)
  · exact gaps_apply_eq_of_ind r 2 (by decide)

private lemma isUniqueChamberShortest_natCert {n : ℕ} (r : RealSeparatedRuler n)
    (g₀ : Fin (n - 1) → ℕ) (hg : ∀ t, r.gaps t = (g₀ t : ℝ))
    (e : Fin (n - 1) → (Fin (n - 1) → ℤ)) (s : Fin (n - 1) → ℤ) (y : Fin (n - 1) → ℕ)
    (he : ∀ i, e i ∈ relationSet n) (hs : ∀ i, s i = 1 ∨ s i = -1) (hy : ∀ i, 0 < y i)
    (htight : ∀ i, s i * ∑ t, e i t * (g₀ t : ℤ) = 1)
    (hcomb : ∀ t, ∑ i, (y i : ℤ) * s i * e i t = 1)
    (hdet : (Matrix.of fun i t : Fin (n - 1) ↦ e i t).det ≠ 0) :
    IsUniqueChamberShortest r := by
  refine isUniqueChamberShortest_of_dualCertificate r e s (fun i ↦ (y i : ℝ)) he hs
    (fun i ↦ Nat.cast_pos.mpr (hy i)) (fun i ↦ ?_) (fun t ↦ ?_) hdet
  · simp_rw [hg]
    exact_mod_cast htight i
  · exact_mod_cast hcomb t

theorem isUniqueChamberShortest_length_one (r : RealSeparatedRuler 2) (hlen : r.length = 1) :
    IsUniqueChamberShortest r := by
  refine isUniqueChamberShortest_natCert r ![1] (fun t ↦ ?_)
    ![![1]] ![1] ![1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  fin_cases t
  have hsum := r.sum_gaps_eq_length
  rw [Fin.sum_univ_one] at hsum
  simp [hsum, hlen]

/-- The `m = 2` Singer ruler `{0, 1, 3}` from `Finset.isDifferenceSet_zero_one_three_zmod_seven`. -/
def singerTwoRuler : IntGolombRuler 3 :=
  diffSetCutRuler Finset.isDifferenceSet_zero_one_three_zmod_seven 0 (by decide)

theorem singerTwoRuler_marks : singerTwoRuler.marks = ![0, 1, 3] :=
  diffSetCutRuler_marks_eq_of_strictMono Finset.isDifferenceSet_zero_one_three_zmod_seven 0
    (by decide) ![0, 1, 3] (by decide) (by decide)

private lemma isUniqueChamberShortest_three_of_gaps (r : RealSeparatedRuler 3)
    (hr : r.gaps = ![1, 2] ∨ r.gaps = ![2, 1]) :
    IsUniqueChamberShortest r := by
  rcases hr with h | h
  · exact isUniqueChamberShortest_natCert r ![1, 2]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![1, 0], ![1, -1]] ![1, -1] ![2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isUniqueChamberShortest_natCert r ![2, 1]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![0, 1], ![1, -1]] ![1, 1] ![2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `m = 2` Singer ruler `{0, 1, 3}` is the unique shortest point of its chamber. -/
theorem isUniqueChamberShortest_singerTwoRuler :
    IsUniqueChamberShortest singerTwoRuler.toRealRuler := by
  refine isUniqueChamberShortest_three_of_gaps _ (Or.inl ?_)
  rw [gaps_three_eq]
  change ![(singerTwoRuler.marks 1 : ℝ) - (singerTwoRuler.marks 0 : ℝ),
    (singerTwoRuler.marks 2 : ℝ) - (singerTwoRuler.marks 1 : ℝ)] = ![1, 2]
  rw [singerTwoRuler_marks]
  ext t
  fin_cases t <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
    Nat.cast_one, sub_zero] <;> norm_num

/-- The `m = 3` Singer ruler `{0, 1, 4, 6}` from
`Finset.isDifferenceSet_zero_one_four_six_zmod_thirteen`. -/
def singerThreeRuler : IntGolombRuler 4 :=
  diffSetCutRuler Finset.isDifferenceSet_zero_one_four_six_zmod_thirteen 0 (by decide)

theorem singerThreeRuler_marks : singerThreeRuler.marks = ![0, 1, 4, 6] :=
  diffSetCutRuler_marks_eq_of_strictMono Finset.isDifferenceSet_zero_one_four_six_zmod_thirteen 0
    (by decide) ![0, 1, 4, 6] (by decide) (by decide)

private lemma isUniqueChamberShortest_four_of_gaps (r : RealSeparatedRuler 4)
    (hr : r.gaps = ![1, 3, 2] ∨ r.gaps = ![2, 3, 1] ∨
      r.gaps = ![1, 2, 4] ∨ r.gaps = ![2, 1, 4] ∨
      r.gaps = ![4, 1, 2] ∨ r.gaps = ![4, 2, 1]) :
    IsUniqueChamberShortest r := by
  rcases hr with h | h | h | h | h | h
  · exact isUniqueChamberShortest_natCert r ![1, 3, 2]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![1, 0, 0], ![1, 0, -1], ![0, 1, -1]] ![1, -1, 1] ![3, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isUniqueChamberShortest_natCert r ![2, 3, 1]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![0, 0, 1], ![1, 0, -1], ![1, -1, 0]] ![1, 1, -1] ![3, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isUniqueChamberShortest_natCert r ![1, 2, 4]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![1, 0, 0], ![1, -1, 0], ![1, 1, -1]] ![1, -1, -1] ![4, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isUniqueChamberShortest_natCert r ![2, 1, 4]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![0, 1, 0], ![1, -1, 0], ![1, 1, -1]] ![1, 1, -1] ![4, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isUniqueChamberShortest_natCert r ![4, 1, 2]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![0, 1, 0], ![0, 1, -1], ![1, -1, -1]] ![1, -1, 1] ![4, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isUniqueChamberShortest_natCert r ![4, 2, 1]
      (fun t ↦ by rw [h]; fin_cases t <;> simp)
      ![![0, 0, 1], ![0, 1, -1], ![1, -1, -1]] ![1, 1, 1] ![4, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `m = 3` Singer ruler `{0, 1, 4, 6}` is the unique shortest point of its chamber. -/
theorem isUniqueChamberShortest_singerThreeRuler :
    IsUniqueChamberShortest singerThreeRuler.toRealRuler := by
  refine isUniqueChamberShortest_four_of_gaps _ (Or.inl ?_)
  rw [gaps_four_eq]
  change ![(singerThreeRuler.marks 1 : ℝ) - (singerThreeRuler.marks 0 : ℝ),
    (singerThreeRuler.marks 2 : ℝ) - (singerThreeRuler.marks 1 : ℝ),
    (singerThreeRuler.marks 3 : ℝ) - (singerThreeRuler.marks 2 : ℝ)] = ![1, 3, 2]
  rw [singerThreeRuler_marks]
  ext t
  fin_cases t <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Nat.cast_zero, Nat.cast_one, sub_zero] <;> norm_num

private lemma exists_cut_length_three_of_isDifferenceSet_seven {D : Finset (ZMod 7)}
    (hD : D.IsDifferenceSet 7 3 1) :
    ∃ d₀ ∈ D, ∀ (hd₀ : d₀ ∈ D), (diffSetCutRuler hD d₀ hd₀).length = 3 := by
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by rw [hD.card]; decide)
  let r := diffSetCutRuler hD d₀ hd₀
  have hlen_lt : r.length < 7 := length_diffSetCutRuler_lt hD d₀ hd₀
  have hlen_eq : r.length = r.marks 2 := intRuler_length_eq_last r (by decide)
  have hm0 : r.marks 0 = 0 := r.zero_mark (by decide)
  have h01 : r.marks 0 < r.marks 1 := r.strictMono (by decide)
  have h12 : r.marks 1 < r.marks 2 := r.strictMono (by decide)
  rw [hm0] at h01
  have hmem1 := diffSetCutRuler_marks_mem hD d₀ hd₀ 1
  have hmem2 := diffSetCutRuler_marks_mem hD d₀ hd₀ 2
  change r.marks 1 ∈ diffSetCutSet D d₀ at hmem1
  change r.marks 2 ∈ diffSetCutSet D d₀ at hmem2
  rcases Finset.mem_image.mp hmem1 with ⟨a₁, ha₁, ha₁_val⟩
  rcases Finset.mem_image.mp hmem2 with ⟨a₂, ha₂, ha₂_val⟩
  have hne01 : a₁ ≠ d₀ := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at ha₁_val; omega
  have hne02 : a₂ ≠ d₀ := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at ha₂_val; omega
  have hne12 : a₂ ≠ a₁ := fun h ↦ by rw [h, ha₁_val] at ha₂_val; exact h12.ne ha₂_val
  have h01_m : (a₁, d₀) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₁, hd₀, hne01⟩
  have h12_m : (a₂, a₁) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₂, ha₁, hne12⟩
  have h20_m : (d₀, a₂) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨hd₀, ha₂, hne02.symm⟩
  have inj := Finset.IsDifferenceSet.injOn_sub_of_one hD
  have hdistinct :
      a₁ - d₀ ≠ a₂ - a₁ ∧ a₂ - a₁ ≠ d₀ - a₂ ∧ a₁ - d₀ ≠ d₀ - a₂ :=
    ⟨fun heq ↦ hne01 (congrArg Prod.snd (inj h01_m h12_m heq)).symm,
     fun heq ↦ hne02 (congrArg Prod.fst (inj h12_m h20_m heq)),
     fun heq ↦ hne02 (congrArg Prod.snd (inj h01_m h20_m heq)).symm⟩
  let g₀ := r.marks 1
  let g₁ := r.marks 2 - r.marks 1
  let g₂ := 7 - r.marks 2
  have hg₀_val : g₀ = (a₁ - d₀).val := ha₁_val.symm
  have hg₁_val : g₁ = (a₂ - a₁).val := by
    have h1 : ((r.marks 2 - r.marks 1 : ℕ) : ZMod 7) = a₂ - a₁ := by
      rw [Nat.cast_sub h12.le, ← ha₂_val, ← ha₁_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hlt : r.marks 2 - r.marks 1 < 7 := by omega
    rw [show g₁ = r.marks 2 - r.marks 1 from rfl, ← ZMod.val_natCast_of_lt hlt, h1]
  have hg₂_val : g₂ = (d₀ - a₂).val := by
    have hneg : d₀ - a₂ = -(a₂ - d₀) := by ring
    rw [hneg, ZMod.neg_val]
    have hsub_ne : a₂ - d₀ ≠ 0 := sub_ne_zero.mpr hne02
    simp [hsub_ne, ha₂_val, g₂]
  have hg_ne : g₀ ≠ g₁ ∧ g₁ ≠ g₂ ∧ g₀ ≠ g₂ :=
    ⟨fun h ↦ hdistinct.1 (ZMod.val_injective 7 (hg₀_val.symm.trans (h.trans hg₁_val))),
     fun h ↦ hdistinct.2.1 (ZMod.val_injective 7 (hg₁_val.symm.trans (h.trans hg₂_val))),
     fun h ↦ hdistinct.2.2 (ZMod.val_injective 7 (hg₀_val.symm.trans (h.trans hg₂_val)))⟩
  have hD_eq : ({d₀, a₁, a₂} : Finset (ZMod 7)) = D := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hd₀
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ha₁
        · rw [Finset.mem_singleton.mp hy]; exact ha₂
    · have hc : ({d₀, a₁, a₂} : Finset (ZMod 7)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hne12.symm
        · simp [hne01.symm, hne02.symm]
      rw [hc, hD.card]
  have hmax : g₀ = 4 ∨ g₁ = 4 ∨ g₂ = 4 := by omega
  rcases hmax with hg0 | hg1 | hg2
  · refine ⟨a₁, ha₁, fun ha₁' ↦ ?_⟩
    have hge_a₀ : 4 ≤ cyclicGapAt hD a₁ ha₁' := by
      obtain ⟨d_prev, hd_prev, hd_ne, _, hgap_eq, _⟩ :=
        cyclicGapAt_eq_val_sub_of_one_lt hD (by decide) a₁ ha₁'
      rw [hgap_eq]
      have hmem : d_prev ∈ ({d₀, a₁, a₂} : Finset (ZMod 7)) := by rwa [hD_eq]
      rcases Finset.mem_insert.mp hmem with h_eq | hmem
      · rw [h_eq, ← hg₀_val]; omega
      · rcases Finset.mem_insert.mp hmem with h_eq | hmem
        · exact absurd h_eq hd_ne
        · rw [Finset.mem_singleton.mp hmem]
          have hneg : a₁ - a₂ = -(a₂ - a₁) := by ring
          rw [hneg, ZMod.neg_val]; simp [sub_ne_zero.mpr hne12, ← hg₁_val]; omega
    have hcut_le : (diffSetCutRuler hD a₁ ha₁').length ≤ 3 := by
      rw [length_diffSetCutRuler_eq_sub_cyclicGapAt]; omega
    have htri := length_ge_tri (diffSetCutRuler hD a₁ ha₁').toRealRuler
    rw [IntGolombRuler.length_toRealRuler] at htri
    have hge3 : 3 ≤ (diffSetCutRuler hD a₁ ha₁').length := by
      have : (3 : ℝ) ≤ ((diffSetCutRuler hD a₁ ha₁').length : ℝ) := by linarith
      exact_mod_cast this
    omega
  · refine ⟨a₂, ha₂, fun ha₂' ↦ ?_⟩
    have hge_a₁ : 4 ≤ cyclicGapAt hD a₂ ha₂' := by
      obtain ⟨d_prev, hd_prev, hd_ne, _, hgap_eq, _⟩ :=
        cyclicGapAt_eq_val_sub_of_one_lt hD (by decide) a₂ ha₂'
      rw [hgap_eq]
      have hmem : d_prev ∈ ({d₀, a₁, a₂} : Finset (ZMod 7)) := by rwa [hD_eq]
      rcases Finset.mem_insert.mp hmem with h_eq | hmem
      · rw [h_eq]
        have hneg : a₂ - d₀ = -(d₀ - a₂) := by ring
        rw [hneg, ZMod.neg_val]; simp [sub_ne_zero.mpr hne02.symm, ← hg₂_val]; omega
      · rcases Finset.mem_insert.mp hmem with h_eq | hmem
        · rw [h_eq, ← hg₁_val]; omega
        · exact absurd (Finset.mem_singleton.mp hmem) hd_ne
    have hcut_le : (diffSetCutRuler hD a₂ ha₂').length ≤ 3 := by
      rw [length_diffSetCutRuler_eq_sub_cyclicGapAt]; omega
    have htri := length_ge_tri (diffSetCutRuler hD a₂ ha₂').toRealRuler
    rw [IntGolombRuler.length_toRealRuler] at htri
    have hge3 : 3 ≤ (diffSetCutRuler hD a₂ ha₂').length := by
      have : (3 : ℝ) ≤ ((diffSetCutRuler hD a₂ ha₂').length : ℝ) := by linarith
      exact_mod_cast this
    omega
  · refine ⟨d₀, hd₀, fun hd₀' ↦ ?_⟩
    have hlen' : (diffSetCutRuler hD d₀ hd₀').length = r.length := rfl
    rw [hlen', hlen_eq]; omega

/-- For every multiplier `t` coprime to `7`, the `m = 2` Singer ruler is the unique shortest
point of its chamber. -/
theorem isUniqueChamberShortest_singerRuler_two {t : ℕ}
    (ht : Nat.Coprime t (2 ^ 2 + 2 + 1)) :
    IsUniqueChamberShortest (singerRuler (by decide : IsPrimePow 2) ht).toRealRuler := by
  have hm : IsPrimePow 2 := by decide
  have hD := Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht
  obtain ⟨d₀, hd₀, hd₀_len⟩ := exists_cut_length_three_of_isDifferenceSet_seven hD
  have hle : (singerRuler hm ht).length ≤ 3 :=
    (singerRuler_length_le_cut hm ht d₀ hd₀).trans (hd₀_len hd₀).le
  have htri := length_ge_tri (singerRuler hm ht).toRealRuler
  rw [IntGolombRuler.length_toRealRuler] at htri
  have hge : 3 ≤ (singerRuler hm ht).length := by
    have : (3 : ℝ) ≤ ((singerRuler hm ht).length : ℝ) := by linarith
    exact_mod_cast this
  have hlen3 : (singerRuler hm ht).length = 3 := le_antisymm hle hge
  have hm0 : (singerRuler hm ht).marks 0 = 0 := (singerRuler hm ht).zero_mark (by decide)
  have hm2 : (singerRuler hm ht).marks 2 = 3 := by
    change (singerRuler hm ht).marks
      ⟨2 + 1 - 1, Nat.sub_lt (Nat.succ_pos 2) Nat.zero_lt_one⟩ = 3
    rw [← intRuler_length_eq_last (singerRuler hm ht) (by decide)]
    exact hlen3
  have h01 : (singerRuler hm ht).marks 0 < (singerRuler hm ht).marks 1 :=
    (singerRuler hm ht).strictMono (by decide)
  have h12 : (singerRuler hm ht).marks 1 < (singerRuler hm ht).marks 2 :=
    (singerRuler hm ht).strictMono (by decide)
  have hm1 : (singerRuler hm ht).marks 1 = 1 ∨ (singerRuler hm ht).marks 1 = 2 := by omega
  refine isUniqueChamberShortest_three_of_gaps _ ?_
  rcases hm1 with h1 | h1
  · left
    rw [gaps_three_eq]
    change ![((singerRuler hm ht).marks 1 : ℝ) - ((singerRuler hm ht).marks 0 : ℝ),
      ((singerRuler hm ht).marks 2 : ℝ) - ((singerRuler hm ht).marks 1 : ℝ)] = ![1, 2]
    rw [hm0, h1, hm2]
    ext i
    fin_cases i <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] <;>
      norm_num
  · right
    rw [gaps_three_eq]
    change ![((singerRuler hm ht).marks 1 : ℝ) - ((singerRuler hm ht).marks 0 : ℝ),
      ((singerRuler hm ht).marks 2 : ℝ) - ((singerRuler hm ht).marks 1 : ℝ)] = ![2, 1]
    rw [hm0, h1, hm2]
    ext i
    fin_cases i <;> simp only [Nat.cast_zero, Nat.cast_ofNat, sub_zero] <;> norm_num

private lemma not_distinct_cyclic_sums_thirteen (g₀ g₁ g₂ g₃ : ℕ)
    (h1 : 1 ≤ g₀) (h2 : 1 ≤ g₁) (h3 : 1 ≤ g₂) (h4 : 1 ≤ g₃)
    (hle0 : g₀ ≤ 5) (hle1 : g₁ ≤ 5) (hle2 : g₂ ≤ 5) (hle3 : g₃ ≤ 5)
    (hsum : g₀ + g₁ + g₂ + g₃ = 13)
    (hne :
      g₀ ≠ g₁ ∧ g₀ ≠ g₂ ∧ g₀ ≠ g₃ ∧
      g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧
      g₀ + g₁ ≠ g₀ ∧ g₀ + g₁ ≠ g₁ ∧
      g₀ + g₁ ≠ g₂ ∧ g₀ + g₁ ≠ g₃ ∧
      g₁ + g₂ ≠ g₀ ∧ g₁ + g₂ ≠ g₁ ∧
      g₁ + g₂ ≠ g₂ ∧ g₁ + g₂ ≠ g₃ ∧
      g₂ + g₃ ≠ g₀ ∧ g₂ + g₃ ≠ g₁ ∧
      g₂ + g₃ ≠ g₂ ∧ g₂ + g₃ ≠ g₃ ∧
      g₃ + g₀ ≠ g₀ ∧ g₃ + g₀ ≠ g₁ ∧
      g₃ + g₀ ≠ g₂ ∧ g₃ + g₀ ≠ g₃) :
    False := by
  omega

private lemma exists_cut_length_le_seven_of_isDifferenceSet_thirteen {D : Finset (ZMod 13)}
    (hD : D.IsDifferenceSet 13 4 1) :
    ∃ d₀ ∈ D, ∀ (hd₀ : d₀ ∈ D), (diffSetCutRuler hD d₀ hd₀).length ≤ 7 := by
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by rw [hD.card]; decide)
  let r := diffSetCutRuler hD d₀ hd₀
  have hlen_lt : r.length < 13 := length_diffSetCutRuler_lt hD d₀ hd₀
  have hlen_eq : r.length = r.marks 3 := intRuler_length_eq_last r (by decide)
  have hm0 : r.marks 0 = 0 := r.zero_mark (by decide)
  have h01 : r.marks 0 < r.marks 1 := r.strictMono (by decide)
  have h12 : r.marks 1 < r.marks 2 := r.strictMono (by decide)
  have h23 : r.marks 2 < r.marks 3 := r.strictMono (by decide)
  rw [hm0] at h01
  have hmem1 := diffSetCutRuler_marks_mem hD d₀ hd₀ 1
  have hmem2 := diffSetCutRuler_marks_mem hD d₀ hd₀ 2
  have hmem3 := diffSetCutRuler_marks_mem hD d₀ hd₀ 3
  change r.marks 1 ∈ diffSetCutSet D d₀ at hmem1
  change r.marks 2 ∈ diffSetCutSet D d₀ at hmem2
  change r.marks 3 ∈ diffSetCutSet D d₀ at hmem3
  rcases Finset.mem_image.mp hmem1 with ⟨a₁, ha₁, ha₁_val⟩
  rcases Finset.mem_image.mp hmem2 with ⟨a₂, ha₂, ha₂_val⟩
  rcases Finset.mem_image.mp hmem3 with ⟨a₃, ha₃, ha₃_val⟩
  have hne01 : a₁ ≠ d₀ := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at ha₁_val; omega
  have hne02 : a₂ ≠ d₀ := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at ha₂_val; omega
  have hne03 : a₃ ≠ d₀ := fun h ↦ by rw [h, sub_self, ZMod.val_zero] at ha₃_val; omega
  have hne12 : a₂ ≠ a₁ := fun h ↦ by rw [h, ha₁_val] at ha₂_val; exact h12.ne ha₂_val
  have hne13 : a₃ ≠ a₁ := fun h ↦ by
    rw [h, ha₁_val] at ha₃_val; exact (h12.trans h23).ne ha₃_val
  have hne23 : a₃ ≠ a₂ := fun h ↦ by rw [h, ha₂_val] at ha₃_val; exact h23.ne ha₃_val
  let g₀ := r.marks 1
  let g₁ := r.marks 2 - r.marks 1
  let g₂ := r.marks 3 - r.marks 2
  let g₃ := 13 - r.marks 3
  have hg₀_val : g₀ = (a₁ - d₀).val := ha₁_val.symm
  have hg₁_val : g₁ = (a₂ - a₁).val := by
    have h1 : ((r.marks 2 - r.marks 1 : ℕ) : ZMod 13) = a₂ - a₁ := by
      rw [Nat.cast_sub h12.le, ← ha₂_val, ← ha₁_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have hlt : r.marks 2 - r.marks 1 < 13 := by omega
    rw [show g₁ = r.marks 2 - r.marks 1 from rfl, ← ZMod.val_natCast_of_lt hlt, h1]
  have hg₂_val : g₂ = (a₃ - a₂).val := by
    have h1 : ((r.marks 3 - r.marks 2 : ℕ) : ZMod 13) = a₃ - a₂ := by
      rw [Nat.cast_sub h23.le, ← ha₃_val, ← ha₂_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have hlt : r.marks 3 - r.marks 2 < 13 := by omega
    rw [show g₂ = r.marks 3 - r.marks 2 from rfl, ← ZMod.val_natCast_of_lt hlt, h1]
  have hg₃_val : g₃ = (d₀ - a₃).val := by
    have hneg : d₀ - a₃ = -(a₃ - d₀) := by ring
    rw [hneg, ZMod.neg_val]; simp [sub_ne_zero.mpr hne03, ha₃_val, g₃]
  have hD_eq : ({d₀, a₁, a₂, a₃} : Finset (ZMod 13)) = D := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hd₀
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ha₁
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ha₂
          · rw [Finset.mem_singleton.mp hy]; exact ha₃
    · have hc : ({d₀, a₁, a₂, a₃} : Finset (ZMod 13)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hne23.symm
        · simp [hne12.symm, hne13.symm]
        · simp [hne01.symm, hne02.symm, hne03.symm]
      rw [hc, hD.card]
  by_cases hbig : 6 ≤ g₀ ∨ 6 ≤ g₁ ∨ 6 ≤ g₂ ∨ 6 ≤ g₃
  · rcases hbig with h0 | h1 | h2 | h3
    · refine ⟨a₁, ha₁, fun ha₁' ↦ ?_⟩
      obtain ⟨d_prev, hd_prev, hd_ne, _, hgap_eq, _⟩ :=
        cyclicGapAt_eq_val_sub_of_one_lt hD (by decide) a₁ ha₁'
      have hge6 : 6 ≤ cyclicGapAt hD a₁ ha₁' := by
        rw [hgap_eq]
        have hmem : d_prev ∈ ({d₀, a₁, a₂, a₃} : Finset (ZMod 13)) := by rwa [hD_eq]
        rcases Finset.mem_insert.mp hmem with h_eq | hmem
        · rw [h_eq, ← hg₀_val]; exact h0
        · rcases Finset.mem_insert.mp hmem with h_eq | hmem
          · exact absurd h_eq hd_ne
          · rcases Finset.mem_insert.mp hmem with h_eq | hmem
            · rw [h_eq]
              have hneg : a₁ - a₂ = -(a₂ - a₁) := by ring
              rw [hneg, ZMod.neg_val]; simp [sub_ne_zero.mpr hne12, ← hg₁_val]; omega
            · rw [Finset.mem_singleton.mp hmem]
              have h13 : ((r.marks 3 - r.marks 1 : ℕ) : ZMod 13) = a₃ - a₁ := by
                rw [Nat.cast_sub (h12.trans h23).le, ← ha₃_val, ← ha₁_val,
                  ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
              have hval13 : (a₃ - a₁).val = r.marks 3 - r.marks 1 := by
                rw [← h13, ZMod.val_natCast_of_lt (by omega)]
              have hneg : a₁ - a₃ = -(a₃ - a₁) := by ring
              rw [hneg, ZMod.neg_val]; simp [sub_ne_zero.mpr hne13, hval13]; omega
      rw [length_diffSetCutRuler_eq_sub_cyclicGapAt]; omega
    · refine ⟨a₂, ha₂, fun ha₂' ↦ ?_⟩
      obtain ⟨d_prev, hd_prev, hd_ne, _, hgap_eq, _⟩ :=
        cyclicGapAt_eq_val_sub_of_one_lt hD (by decide) a₂ ha₂'
      have hge6 : 6 ≤ cyclicGapAt hD a₂ ha₂' := by
        rw [hgap_eq]
        have hmem : d_prev ∈ ({d₀, a₁, a₂, a₃} : Finset (ZMod 13)) := by rwa [hD_eq]
        rcases Finset.mem_insert.mp hmem with h_eq | hmem
        · rw [h_eq, ha₂_val]; dsimp only [g₀, g₁] at h1; omega
        · rcases Finset.mem_insert.mp hmem with h_eq | hmem
          · rw [h_eq, ← hg₁_val]; exact h1
          · rcases Finset.mem_insert.mp hmem with h_eq | hmem
            · exact absurd h_eq hd_ne
            · rw [Finset.mem_singleton.mp hmem]
              have hneg : a₂ - a₃ = -(a₃ - a₂) := by ring
              rw [hneg, ZMod.neg_val]; simp [sub_ne_zero.mpr hne23, ← hg₂_val]; omega
      rw [length_diffSetCutRuler_eq_sub_cyclicGapAt]; omega
    · refine ⟨a₃, ha₃, fun ha₃' ↦ ?_⟩
      obtain ⟨d_prev, hd_prev, hd_ne, _, hgap_eq, _⟩ :=
        cyclicGapAt_eq_val_sub_of_one_lt hD (by decide) a₃ ha₃'
      have hge6 : 6 ≤ cyclicGapAt hD a₃ ha₃' := by
        rw [hgap_eq]
        have hmem : d_prev ∈ ({d₀, a₁, a₂, a₃} : Finset (ZMod 13)) := by rwa [hD_eq]
        rcases Finset.mem_insert.mp hmem with h_eq | hmem
        · rw [h_eq, ha₃_val]; dsimp only [g₀, g₁, g₂] at h2; omega
        · rcases Finset.mem_insert.mp hmem with h_eq | hmem
          · rw [h_eq]
            have h13 : ((r.marks 3 - r.marks 1 : ℕ) : ZMod 13) = a₃ - a₁ := by
              rw [Nat.cast_sub (h12.trans h23).le, ← ha₃_val, ← ha₁_val,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
            rw [← h13, ZMod.val_natCast_of_lt (by omega)]; omega
          · rcases Finset.mem_insert.mp hmem with h_eq | hmem
            · rw [h_eq, ← hg₂_val]; exact h2
            · exact absurd (Finset.mem_singleton.mp hmem) hd_ne
      rw [length_diffSetCutRuler_eq_sub_cyclicGapAt]; omega
    · refine ⟨d₀, hd₀, fun hd₀' ↦ ?_⟩
      have hlen' : (diffSetCutRuler hD d₀ hd₀').length = r.length := rfl
      rw [hlen', hlen_eq]; omega
  · exfalso
    push Not at hbig
    have inj := Finset.IsDifferenceSet.injOn_sub_of_one hD
    have h01_m : (a₁, d₀) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₁, hd₀, hne01⟩
    have h12_m : (a₂, a₁) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₂, ha₁, hne12⟩
    have h23_m : (a₃, a₂) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₃, ha₂, hne23⟩
    have h30_m : (d₀, a₃) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨hd₀, ha₃, hne03.symm⟩
    have h02_m : (a₂, d₀) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₂, hd₀, hne02⟩
    have h13_m : (a₃, a₁) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₃, ha₁, hne13⟩
    have h20_m : (d₀, a₂) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨hd₀, ha₂, hne02.symm⟩
    have h31_m : (a₁, a₃) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₁, ha₃, hne13.symm⟩
    have hv02 : g₀ + g₁ = (a₂ - d₀).val := by
      rw [ha₂_val]; dsimp only [g₀, g₁]; omega
    have hv13 : g₁ + g₂ = (a₃ - a₁).val := by
      have h13 : ((r.marks 3 - r.marks 1 : ℕ) : ZMod 13) = a₃ - a₁ := by
        rw [Nat.cast_sub (h12.trans h23).le, ← ha₃_val, ← ha₁_val,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [show g₁ + g₂ = r.marks 3 - r.marks 1 by omega,
        ← h13, ZMod.val_natCast_of_lt (by omega)]
    have hv20 : g₂ + g₃ = (d₀ - a₂).val := by
      have hneg : d₀ - a₂ = -(a₂ - d₀) := by ring
      rw [hneg, ZMod.neg_val]; simp [sub_ne_zero.mpr hne02, ha₂_val, g₂, g₃]; omega
    have hv31 : g₃ + g₀ = (a₁ - a₃).val := by
      have h1 : ((g₃ + g₀ : ℕ) : ZMod 13) = a₁ - a₃ := by
        have hsum13 : g₃ + g₀ = 13 - (r.marks 3 - r.marks 1) := by omega
        rw [hsum13, Nat.cast_sub (by omega), show ((13 : ℕ) : ZMod 13) = 0 by decide,
          zero_sub, Nat.cast_sub (h12.trans h23).le, ← ha₃_val, ← ha₁_val,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have hv31_eq : ((g₃ + g₀ : ℕ) : ZMod 13).val = g₃ + g₀ :=
        ZMod.val_natCast_of_lt (by omega)
      rw [← hv31_eq, h1]
    have diff_ne : ∀ {p q : ZMod 13 × ZMod 13} {u v : ℕ},
        p ∈ D.offDiag → q ∈ D.offDiag → p ≠ q →
        u = (p.1 - p.2).val → v = (q.1 - q.2).val → u ≠ v := fun hp hq hpq hu hv huv ↦
      hpq (inj hp hq (ZMod.val_injective 13 (hu.symm.trans (huv.trans hv))))
    refine not_distinct_cyclic_sums_thirteen g₀ g₁ g₂ g₃ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    refine ⟨diff_ne h01_m h12_m ?_ hg₀_val hg₁_val,
      diff_ne h01_m h23_m ?_ hg₀_val hg₂_val,
      diff_ne h01_m h30_m ?_ hg₀_val hg₃_val,
      diff_ne h12_m h23_m ?_ hg₁_val hg₂_val,
      diff_ne h12_m h30_m ?_ hg₁_val hg₃_val,
      diff_ne h23_m h30_m ?_ hg₂_val hg₃_val,
      diff_ne h02_m h01_m ?_ hv02 hg₀_val,
      diff_ne h02_m h12_m ?_ hv02 hg₁_val,
      diff_ne h02_m h23_m ?_ hv02 hg₂_val,
      diff_ne h02_m h30_m ?_ hv02 hg₃_val,
      diff_ne h13_m h01_m ?_ hv13 hg₀_val,
      diff_ne h13_m h12_m ?_ hv13 hg₁_val,
      diff_ne h13_m h23_m ?_ hv13 hg₂_val,
      diff_ne h13_m h30_m ?_ hv13 hg₃_val,
      diff_ne h20_m h01_m ?_ hv20 hg₀_val,
      diff_ne h20_m h12_m ?_ hv20 hg₁_val,
      diff_ne h20_m h23_m ?_ hv20 hg₂_val,
      diff_ne h20_m h30_m ?_ hv20 hg₃_val,
      diff_ne h31_m h01_m ?_ hv31 hg₀_val,
      diff_ne h31_m h12_m ?_ hv31 hg₁_val,
      diff_ne h31_m h23_m ?_ hv31 hg₂_val,
      diff_ne h31_m h30_m ?_ hv31 hg₃_val⟩ <;>
      simp [hne01, hne01.symm, hne02, hne02.symm, hne03, hne03.symm,
        hne12, hne12.symm, hne13, hne13.symm, hne23, hne23.symm]

private lemma valid_four_diffset_triples :
    ∀ t ∈ (Finset.Icc 1 5 ×ˢ Finset.Icc 2 6 ×ˢ ({6, 7} : Finset ℕ)),
      let x₁ := t.1
      let x₂ := t.2.1
      let x₃ := t.2.2
      (x₁ < x₂ ∧ x₂ < x₃ ∧
        x₁ ≠ x₂ - x₁ ∧ x₁ ≠ x₃ - x₂ ∧ x₁ ≠ x₃ - x₁ ∧
        x₂ - x₁ ≠ x₃ - x₂ ∧ x₂ - x₁ ≠ x₂ ∧ x₂ - x₁ ≠ x₃ - x₁ ∧
        x₃ - x₂ ≠ x₂ ∧ x₃ - x₂ ≠ x₃ - x₁ ∧ x₂ ≠ x₃ - x₁ ∧
        x₂ + x₃ ≠ 13 ∧ x₃ + (x₃ - x₁) ≠ 13) →
      (x₁, x₂, x₃) = (1, 4, 6) ∨ (x₁, x₂, x₃) = (2, 5, 6) ∨
      (x₁, x₂, x₃) = (1, 3, 7) ∨ (x₁, x₂, x₃) = (2, 3, 7) ∨
      (x₁, x₂, x₃) = (4, 5, 7) ∨ (x₁, x₂, x₃) = (4, 6, 7) := by
  decide

/-- For every multiplier `t` coprime to `13`, the `m = 3` Singer ruler is the unique shortest
point of its chamber. -/
theorem isUniqueChamberShortest_singerRuler_three {t : ℕ}
    (ht : Nat.Coprime t (3 ^ 2 + 3 + 1)) :
    IsUniqueChamberShortest (singerRuler Nat.prime_three.isPrimePow ht).toRealRuler := by
  have hm : IsPrimePow 3 := Nat.prime_three.isPrimePow
  have hD := Finset.isDifferenceSet_singerDifferenceSet_nsmul hm ht
  obtain ⟨d₀, hd₀, hd₀_len⟩ := exists_cut_length_le_seven_of_isDifferenceSet_thirteen hD
  let c₀ := shortestDiffSetCutStart hD (Nat.succ_pos 3)
  have hc₀ := shortestDiffSetCutStart_mem hD (Nat.succ_pos 3)
  let r := singerRuler hm ht
  have hle : r.length ≤ 7 := (singerRuler_length_le_cut hm ht d₀ hd₀).trans (hd₀_len hd₀)
  have htri := length_ge_tri r.toRealRuler
  rw [IntGolombRuler.length_toRealRuler] at htri
  have hge : 6 ≤ r.length := by
    have : (6 : ℝ) ≤ (r.length : ℝ) := by linarith
    exact_mod_cast this
  have hm0 : r.marks 0 = 0 := r.zero_mark (by decide)
  have hm3 : r.marks 3 = 6 ∨ r.marks 3 = 7 := by
    have hlast : r.length = r.marks 3 := intRuler_length_eq_last r (by decide)
    omega
  have h01 : 0 < r.marks 1 := by
    simpa [hm0] using r.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : r.marks 1 < r.marks 2 := r.strictMono (by decide)
  have h23 : r.marks 2 < r.marks 3 := r.strictMono (by decide)
  have hmem1 := diffSetCutRuler_marks_mem hD c₀ hc₀ 1
  have hmem2 := diffSetCutRuler_marks_mem hD c₀ hc₀ 2
  have hmem3 := diffSetCutRuler_marks_mem hD c₀ hc₀ 3
  change r.marks 1 ∈ diffSetCutSet _ c₀ at hmem1
  change r.marks 2 ∈ diffSetCutSet _ c₀ at hmem2
  change r.marks 3 ∈ diffSetCutSet _ c₀ at hmem3
  rcases Finset.mem_image.mp hmem1 with ⟨a₁, ha₁, ha₁_val⟩
  rcases Finset.mem_image.mp hmem2 with ⟨a₂, ha₂, ha₂_val⟩
  rcases Finset.mem_image.mp hmem3 with ⟨a₃, ha₃, ha₃_val⟩
  have hne01 : a₁ ≠ c₀ := fun h ↦ by
    rw [h, sub_self, ZMod.val_zero] at ha₁_val; omega
  have hne02 : a₂ ≠ c₀ := fun h ↦ by
    rw [h, sub_self, ZMod.val_zero] at ha₂_val; omega
  have hne03 : a₃ ≠ c₀ := fun h ↦ by
    rw [h, sub_self, ZMod.val_zero] at ha₃_val; omega
  have hne13 : a₃ ≠ a₁ := fun h ↦ by
    rw [h, ha₁_val] at ha₃_val; exact (h12.trans h23).ne ha₃_val
  have h23_sum : r.marks 2 + r.marks 3 ≠ 13 := by
    intro hsum
    have hcast : a₂ - c₀ = c₀ - a₃ := by
      have h1 : (r.marks 2 : ZMod 13) = ((13 - r.marks 3 : ℕ) : ZMod 13) := by
        rw [show r.marks 2 = 13 - r.marks 3 by omega]
      have hsub1 : (r.marks 2 : ZMod 13) = a₂ - c₀ := by
        rw [← ha₂_val, ZMod.natCast_zmod_val]
      have hsub2 : ((13 - r.marks 3 : ℕ) : ZMod 13) = c₀ - a₃ := by
        rw [Nat.cast_sub (by omega), show ((13 : ℕ) : ZMod 13) = 0 by decide, zero_sub,
          ← ha₃_val, ZMod.natCast_zmod_val]; ring
      rw [hsub1, hsub2] at h1; exact h1
    have hpair := Finset.IsDifferenceSet.injOn_sub_of_one hD
      (x₁ := (a₂, c₀)) (x₂ := (c₀, a₃))
      (Finset.mem_offDiag.mpr ⟨ha₂, hc₀, hne02⟩)
      (Finset.mem_offDiag.mpr ⟨hc₀, ha₃, hne03.symm⟩) hcast
    exact hne02 (congrArg Prod.fst hpair)
  have h13_sum : r.marks 3 + (r.marks 3 - r.marks 1) ≠ 13 := by
    intro hsum
    have hcast : a₃ - a₁ = c₀ - a₃ := by
      have h1 : ((r.marks 3 - r.marks 1 : ℕ) : ZMod 13) = ((13 - r.marks 3 : ℕ) : ZMod 13) := by
        rw [show r.marks 3 - r.marks 1 = 13 - r.marks 3 by omega]
      have hsub1 : ((r.marks 3 - r.marks 1 : ℕ) : ZMod 13) = a₃ - a₁ := by
        rw [Nat.cast_sub (h12.trans h23).le, ← ha₃_val, ← ha₁_val,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have hsub2 : ((13 - r.marks 3 : ℕ) : ZMod 13) = c₀ - a₃ := by
        rw [Nat.cast_sub (by omega), show ((13 : ℕ) : ZMod 13) = 0 by decide, zero_sub,
          ← ha₃_val, ZMod.natCast_zmod_val]; ring
      rw [hsub1, hsub2] at h1; exact h1
    have hpair := Finset.IsDifferenceSet.injOn_sub_of_one hD
      (x₁ := (a₃, a₁)) (x₂ := (c₀, a₃))
      (Finset.mem_offDiag.mpr ⟨ha₃, ha₁, hne13⟩)
      (Finset.mem_offDiag.mpr ⟨hc₀, ha₃, hne03.symm⟩) hcast
    exact hne03 (congrArg Prod.fst hpair)
  have hmem : (r.marks 1, r.marks 2, r.marks 3) ∈
      Finset.Icc 1 5 ×ˢ Finset.Icc 2 6 ×ˢ ({6, 7} : Finset ℕ) := by
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have diff_ne : ∀ {i j k l : Fin 4}, i < j → k < l → (i, j) ≠ (k, l) →
      r.marks j - r.marks i ≠ r.marks l - r.marks k :=
    fun {i j k l} hij hkl hne ↦ r.diff_inj i j k l hij hkl hne
  have hcond : r.marks 1 < r.marks 2 ∧ r.marks 2 < r.marks 3 ∧
      r.marks 1 ≠ r.marks 2 - r.marks 1 ∧
      r.marks 1 ≠ r.marks 3 - r.marks 2 ∧
      r.marks 1 ≠ r.marks 3 - r.marks 1 ∧
      r.marks 2 - r.marks 1 ≠ r.marks 3 - r.marks 2 ∧
      r.marks 2 - r.marks 1 ≠ r.marks 2 ∧
      r.marks 2 - r.marks 1 ≠ r.marks 3 - r.marks 1 ∧
      r.marks 3 - r.marks 2 ≠ r.marks 2 ∧
      r.marks 3 - r.marks 2 ≠ r.marks 3 - r.marks 1 ∧
      r.marks 2 ≠ r.marks 3 - r.marks 1 ∧
      r.marks 2 + r.marks 3 ≠ 13 ∧
      r.marks 3 + (r.marks 3 - r.marks 1) ≠ 13 := by
    refine ⟨h12, h23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h23_sum, h13_sum⟩
    · simpa [hm0] using diff_ne (i := 0) (j := 1) (k := 1) (l := 2)
        (by decide) (by decide) (by decide)
    · simpa [hm0] using diff_ne (i := 0) (j := 1) (k := 2) (l := 3)
        (by decide) (by decide) (by decide)
    · simpa [hm0] using diff_ne (i := 0) (j := 1) (k := 1) (l := 3)
        (by decide) (by decide) (by decide)
    · exact diff_ne (i := 1) (j := 2) (k := 2) (l := 3) (by decide) (by decide) (by decide)
    · simpa [hm0] using diff_ne (i := 1) (j := 2) (k := 0) (l := 2)
        (by decide) (by decide) (by decide)
    · exact diff_ne (i := 1) (j := 2) (k := 1) (l := 3) (by decide) (by decide) (by decide)
    · simpa [hm0] using diff_ne (i := 2) (j := 3) (k := 0) (l := 2)
        (by decide) (by decide) (by decide)
    · exact diff_ne (i := 2) (j := 3) (k := 1) (l := 3) (by decide) (by decide) (by decide)
    · simpa [hm0] using diff_ne (i := 0) (j := 2) (k := 1) (l := 3)
        (by decide) (by decide) (by decide)
  have hcases := valid_four_diffset_triples (r.marks 1, r.marks 2, r.marks 3) hmem hcond
  refine isUniqueChamberShortest_four_of_gaps r.toRealRuler ?_
  have gap_eq : ∀ a b c : ℕ, r.marks 1 = a → r.marks 2 = b → r.marks 3 = c →
      ∀ (a' b' c' : ℝ), (a : ℝ) = a' → (b : ℝ) - a = b' → (c : ℝ) - b = c' →
      r.toRealRuler.gaps = ![a', b', c'] := by
    intro a b c ha hb hc a' b' c' haa hba hcb
    rw [gaps_four_eq r.toRealRuler]
    change ![(r.marks 1 : ℝ) - (r.marks 0 : ℝ),
      (r.marks 2 : ℝ) - (r.marks 1 : ℝ),
      (r.marks 3 : ℝ) - (r.marks 2 : ℝ)] = ![a', b', c']
    rw [hm0, ha, hb, hc]
    ext t
    fin_cases t
    · simpa using haa
    · simpa using hba
    · simpa using hcb
  rcases hcases with h | h | h | h | h | h <;>
    rcases Prod.mk.inj h with ⟨h1, h23'⟩ <;> rcases Prod.mk.inj h23' with ⟨h2, h3⟩
  · exact Or.inl (gap_eq 1 4 6 h1 h2 h3 1 3 2 (by norm_num) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inl (gap_eq 2 5 6 h1 h2 h3 2 3 1 (by norm_num) (by norm_num) (by norm_num)))
  · exact Or.inr (Or.inr (Or.inl
      (gap_eq 1 3 7 h1 h2 h3 1 2 4 (by norm_num) (by norm_num) (by norm_num))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (gap_eq 2 3 7 h1 h2 h3 2 1 4 (by norm_num) (by norm_num) (by norm_num)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (gap_eq 4 5 7 h1 h2 h3 4 1 2 (by norm_num) (by norm_num) (by norm_num))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (gap_eq 4 6 7 h1 h2 h3 4 2 1 (by norm_num) (by norm_num) (by norm_num))))))

end Golomb
