module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Farhat, Mehrak Shirkhani,
   "Pair-Defensive Silver Colourings of Hypercubes", arXiv:2609.38993,
   https://arxiv.org/abs/2609.38993. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_38993.PairBound

import Mathlib.Tactic.FinCases

/-!
# Binary-Linear Constructions, Dimension Lift, and Four Dyadic Families

Formalizes the binary-linear and one-parity constructions, explicit `Q_5` and `Q_7` colourings,
dimension-lift monotonicity, and the four dyadic families for `σ_2(Q_d)` from *Pair-Defensive
Silver Colourings of Hypercubes* (`arXiv:2609.38993v1`) under standard Lean axioms.

## Source correspondence

- Theorem 3.4: `binaryLinearColoring`,
  `isDefensiveSilver_binaryLinearColoring_evenParity_iff`,
  `isDefensiveSilver_binaryLinearColoring_oddParity_iff`,
  `isDefensiveSilver_binaryLinearColoring_both_iff`,
  `two_mul_two_pow_sub_three_le_of_binaryLinearColoring`,
  `exists_binaryLinearLabels_two_mul_two_pow_sub_three`.
- Example 3.5: `q5LinearLabels`, `binaryLinearColoring_q5LinearLabels_apply`,
  `isDefensiveSilver_q5LinearLabels_evenParity`, `isDefensiveSilver_q5LinearLabels_oddParity`,
  `defensiveSilverCube_five_two`.
- Example 3.6: `oneParityLinearColoring`, `q7Labels`, `q7Coloring`,
  `isDefensiveSilver_q7Coloring`, `defensiveSilverCube_seven_two`.
- Proposition 3.7: `foldCube`, `IsDefensiveSilver.comp_foldCube_evenParity`,
  `IsDefensiveSilver.comp_foldCube_oddParity`, `defensiveSilverCube_le_succ`.
- Theorem 3.8: `exists_oneParityLinearLabels_two_mul_two_pow_sub_one`,
  `defensiveSilverCube_two_mul_two_pow_sub_three`,
  `defensiveSilverCube_two_mul_two_pow_sub_two`,
  `defensiveSilverCube_two_mul_two_pow_sub_one`,
  `defensiveSilverCube_two_mul_two_pow`, `defensiveSilverCube_dyadic`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section PrivateHelpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma f2_add_self {h : ℕ} (v : Fin h → ZMod 2) : v + v = 0 := by
  ext i; exact zmod2_add_self (v i)

private lemma f2_add_cancel_left {h : ℕ} (u v : Fin h → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, f2_add_self, zero_add]

private lemma f2_add_eq_zero_iff {h : ℕ} {u v : Fin h → ZMod 2} : u + v = 0 ↔ u = v :=
  ⟨fun huv ↦ by simpa [f2_add_cancel_left] using (congrArg (u + ·) huv).symm,
   fun huv ↦ huv ▸ f2_add_self u⟩

private lemma f2_eq_zero_of_add_eq_self {h : ℕ} {a b : Fin h → ZMod 2} (hab : a + b = a) :
    b = 0 :=
  add_left_cancel (hab.trans (add_zero a).symm)

private lemma card_f2_vec (h : ℕ) : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma card_f2_nonzero (h : ℕ) :
    (Finset.univ.filter fun v : Fin h → ZMod 2 ↦ v ≠ 0).card = 2 ^ h - 1 := by
  have heq : (Finset.univ.filter fun v : Fin h → ZMod 2 ↦ v ≠ 0) = Finset.univ.erase 0 := by
    ext v; simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_f2_vec]

private lemma card_subtype_f2_nonzero (h : ℕ) :
    Fintype.card {v : Fin h → ZMod 2 // v ≠ 0} = 2 ^ h - 1 := by
  rw [Fintype.card_subtype, card_f2_nonzero]

private lemma flipCoord_injective {d : ℕ} (j : Fin d) : Injective (flipCoord j) :=
  Function.Involutive.injective (flipCoord_self j)

private lemma flipCoord_inj_coord {d : ℕ} {j₁ j₂ : Fin d} {x : Fin d → Bool}
    (h : flipCoord j₁ x = flipCoord j₂ x) : j₁ = j₂ := by
  by_contra hne
  have hval := congrFun h j₁
  rw [flipCoord_apply_self, @flipCoord_apply_ne d j₂ j₁ hne] at hval
  exact Bool.not_ne_self (x j₁) hval

private lemma setDefends_two_of_singleton_and_pair {V α : Type*} {G : SimpleGraph V}
    {I : Set V} {c : V → α} {i : α}
    (h1 : ∀ x ∈ I, ∃ z ∈ G.closedNeighborSet x, c z = i)
    (h2 : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      ∃ zx ∈ G.closedNeighborSet x, c zx = i ∧
        ∃ zy ∈ G.closedNeighborSet y, c zy = i ∧ zx ≠ zy) :
    SetDefends G I 2 (c ⁻¹' {i}) := by
  classical
  rw [setDefends_iff]
  intro S hSI hSk
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with hc0 | hc1 | hc2
  · rw [Finset.card_eq_zero.mp hc0]
    exact ⟨fun x ↦ isEmptyElim (Finset.notMem_empty x.1 x.2),
      fun x ↦ isEmptyElim (Finset.notMem_empty x.1 x.2),
      fun x ↦ isEmptyElim (Finset.notMem_empty x.1 x.2)⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨z, hzN, hzC⟩ := h1 x (hSI (Finset.mem_singleton_self x))
    refine ⟨fun _ ↦ ⟨z, hzC⟩, fun a b _ ↦ Subtype.ext ?_, fun a ↦ ?_⟩
    · exact (Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm
    · simpa [Finset.mem_singleton.mp a.2] using hzN
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨zx, hzxN, hzxC, zy, hzyN, hzyC, hzxy⟩ :=
      h2 x (hSI (Finset.mem_insert_self x {y}))
        y (hSI (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hxy
    refine ⟨fun u ↦ if u.1 = x then ⟨zx, hzxC⟩ else ⟨zy, hzyC⟩, fun u v huv ↦ ?_, fun u ↦ ?_⟩
    · have hval := congrArg (Subtype.val : c ⁻¹' {i} → V) huv
      rcases (by simpa using u.2 : u.1 = x ∨ u.1 = y) with hu | hu <;>
        rcases (by simpa using v.2 : v.1 = x ∨ v.1 = y) with hv | hv
      · exact Subtype.ext (hu.trans hv.symm)
      · simp only [hu, hv, hxy.symm, ↓reduceIte] at hval; exact (hzxy hval).elim
      · simp only [hu, hv, hxy.symm, ↓reduceIte] at hval; exact (hzxy hval.symm).elim
      · exact Subtype.ext (hu.trans hv.symm)
    · rcases (by simpa using u.2 : u.1 = x ∨ u.1 = y) with hu | hu
      · simp only [hu, ↓reduceIte]; exact hzxN
      · simp only [hu, hxy.symm, ↓reduceIte]; exact hzyN

private lemma defensiveSilverCube_two_le {d : ℕ} (hd : 1 ≤ d) :
    defensiveSilverCube d 2 ≤ (d + 3) / 2 :=
  defensiveSilverCube_le_pair_bound hd (by decide)

end PrivateHelpers

section BinaryLinearCriterion

/-- Binary-linear colouring `c(x) = ∑ j, x_j λ_j` of the `d`-cube `Q_d` with colours in
`𝔽₂^h` (`Fin h → ZMod 2`), determined by coordinate labels `lam : Fin d → (Fin h → ZMod 2)`. -/
def binaryLinearColoring {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2))
    (x : Fin d → Bool) : Fin h → ZMod 2 :=
  ∑ j : Fin d, if x j then lam j else 0

/-- Unapplied unfolding equation for `binaryLinearColoring`. -/
theorem binaryLinearColoring_def {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2)) :
    binaryLinearColoring lam = fun x ↦ ∑ j : Fin d, if x j then lam j else 0 := by rfl

/-- Pointwise evaluation of `binaryLinearColoring`. -/
@[simp, grind =]
theorem binaryLinearColoring_apply {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2))
    (x : Fin d → Bool) :
    binaryLinearColoring lam x = ∑ j : Fin d, if x j then lam j else 0 := by rfl

/-- The all-false vertex receives colour `0` under any binary-linear colouring. -/
theorem binaryLinearColoring_false {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2)) :
    binaryLinearColoring lam (fun _ ↦ false) = 0 := by simp

/-- Flipping coordinate `j` shifts `binaryLinearColoring lam x` by `lam j` in `𝔽₂^h`. -/
theorem binaryLinearColoring_flipCoord {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2))
    (j : Fin d) (x : Fin d → Bool) :
    binaryLinearColoring lam (flipCoord j x) = binaryLinearColoring lam x + lam j := by
  rw [binaryLinearColoring_apply, binaryLinearColoring_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (if flipCoord j x i then lam i else 0) =
      ∑ i ∈ Finset.univ.erase j, (if x i then lam i else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [flipCoord_apply_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, flipCoord_apply_self]
  cases x j
  · simp [add_comm]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [add_right_comm, f2_add_self, zero_add]

private lemma binaryLinearColoring_core_iff {d h : ℕ} (hh : 1 ≤ h) {I : Set (Fin d → Bool)}
    (hI_indep : (hypercubeGraph d).IsIndepSet I)
    (hI_nonempty : 1 ≤ d → I.Nonempty)
    (hI_flip2 : ∀ {x : Fin d → Bool} {r s : Fin d}, r ≠ s → x ∈ I →
      flipCoord s (flipCoord r x) ∈ I)
    (lam : Fin d → (Fin h → ZMod 2)) :
    IsDefensiveSilver (hypercubeGraph d) I 2 (binaryLinearColoring lam) ↔
      (∀ j : Fin d, lam j ≠ 0) ∧
      (∀ v : Fin h → ZMod 2, v ≠ 0 → ∃ j : Fin d, lam j = v) ∧
      (Finset.univ.filter fun v : Fin h → ZMod 2 ↦
        v ≠ 0 ∧ (Finset.univ.filter fun j : Fin d ↦ lam j = v).card = 1).card ≤ 1 := by
  classical
  constructor
  · intro hc
    have hd : 1 ≤ d := by
      by_contra hd0
      obtain rfl : d = 0 := by omega
      have hle := Fintype.card_le_of_surjective _ hc.surjective
      rw [card_f2_vec, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero] at hle
      have h2 : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
      omega
    obtain ⟨x₀, hx₀⟩ := hI_nonempty hd
    have hcond1 : ∀ j : Fin d, lam j ≠ 0 := fun j hj0 ↦ by
      have hne := hc.proper (adj_flipCoord (fun _ ↦ false) j)
      rw [binaryLinearColoring_flipCoord, hj0, add_zero] at hne
      exact hne rfl
    have hcond2 : ∀ v : Fin h → ZMod 2, v ≠ 0 → ∃ j : Fin d, lam j = v := fun v hv ↦ by
      obtain ⟨f, _, hfmem⟩ := hc.defends (binaryLinearColoring lam x₀ + v) {x₀}
        (by simp [hx₀]) (by simp)
      have hcz : binaryLinearColoring lam (f ⟨x₀, by simp⟩).1 =
          binaryLinearColoring lam x₀ + v := (f ⟨x₀, by simp⟩).2
      have hzN := hfmem ⟨x₀, by simp⟩
      rw [mem_closedNeighborSet] at hzN
      rcases hzN with hzx | hadj
      · rw [hzx] at hcz
        exact (hv (f2_eq_zero_of_add_eq_self hcz.symm)).elim
      · obtain ⟨j, hj⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
        change (f ⟨x₀, by simp⟩).1 = flipCoord j x₀ at hj
        rw [hj, binaryLinearColoring_flipCoord] at hcz
        exact ⟨j, add_left_cancel hcz⟩
    have hcond3 : (Finset.univ.filter fun v : Fin h → ZMod 2 ↦
        v ≠ 0 ∧ (Finset.univ.filter fun j : Fin d ↦ lam j = v).card = 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra huv
      obtain ⟨_, hu_nz, hu_one⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hv_nz, hv_one⟩ := Finset.mem_filter.mp hv
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hu_one
      obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hv_one
      have hr_mem : r ∈ Finset.univ.filter (fun j ↦ lam j = u) :=
        hr_eq ▸ Finset.mem_singleton_self r
      have hs_mem : s ∈ Finset.univ.filter (fun j ↦ lam j = v) :=
        hs_eq ▸ Finset.mem_singleton_self s
      have hlam_r : lam r = u := (Finset.mem_filter.mp hr_mem).2
      have hlam_s : lam s = v := (Finset.mem_filter.mp hs_mem).2
      have hr_u : ∀ j, lam j = u → j = r := fun j hj ↦ Finset.mem_singleton.mp
        (hr_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hs_u : ∀ j, lam j = v → j = s := fun j hj ↦ Finset.mem_singleton.mp
        (hs_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hrs : r ≠ s := fun heq ↦ huv (hlam_r.symm.trans (heq ▸ hlam_s))
      let y₀ := flipCoord s (flipCoord r x₀)
      have hxy₀ : x₀ ≠ y₀ := fun heq ↦ by
        have hd2 : hammingDist x₀ y₀ = 2 := hammingDist_flipCoord_flipCoord hrs x₀
        rw [← heq, hammingDist_self] at hd2; omega
      have hsub : (({x₀, y₀} : Finset (Fin d → Bool)) : Set (Fin d → Bool)) ⊆ I := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hx₀
        · exact Finset.mem_singleton.mp hw ▸ hI_flip2 hrs hx₀
      obtain ⟨f, hfinj, hfmem⟩ :=
        hc.defends (binaryLinearColoring lam x₀ + u) {x₀, y₀} hsub Finset.card_le_two
      have honly : ∀ w : ({x₀, y₀} : Finset (Fin d → Bool)), (f w).1 = flipCoord r x₀ := fun w ↦ by
        have hcw : binaryLinearColoring lam (f w).1 = binaryLinearColoring lam x₀ + u := (f w).2
        have hwN := hfmem w
        rcases Finset.mem_insert.mp w.2 with hw0 | hw0
        · rw [hw0, mem_closedNeighborSet] at hwN
          rcases hwN with hzw | hadj
          · rw [hzw] at hcw
            exact (hu_nz (f2_eq_zero_of_add_eq_self hcw.symm)).elim
          · obtain ⟨j, hj⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
            change (f w).1 = flipCoord j x₀ at hj
            rw [hj, binaryLinearColoring_flipCoord] at hcw
            rw [hj, hr_u j (add_left_cancel hcw)]
        · replace hw0 : w.1 = y₀ := Finset.mem_singleton.mp hw0
          rw [hw0, mem_closedNeighborSet] at hwN
          have hcy₀ : binaryLinearColoring lam y₀ = binaryLinearColoring lam x₀ + u + v := by
            simp only [y₀]; rw [binaryLinearColoring_flipCoord, binaryLinearColoring_flipCoord,
              hlam_r, hlam_s]
          rcases hwN with hzw | hadj
          · rw [hzw, hcy₀] at hcw
            exact (hv_nz (f2_eq_zero_of_add_eq_self hcw)).elim
          · obtain ⟨j, hj⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
            change (f w).1 = flipCoord j y₀ at hj
            rw [hj, binaryLinearColoring_flipCoord, hcy₀, add_assoc] at hcw
            have hlj : lam j = v := (f2_add_eq_zero_iff.mp (f2_eq_zero_of_add_eq_self hcw)).symm
            rw [hj, hs_u j hlj]; simp [y₀]
      let ux : ({x₀, y₀} : Finset (Fin d → Bool)) := ⟨x₀, Finset.mem_insert_self x₀ {y₀}⟩
      let uy : ({x₀, y₀} : Finset (Fin d → Bool)) :=
        ⟨y₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self y₀)⟩
      exact hxy₀ (congrArg Subtype.val (hfinj (Subtype.ext ((honly ux).trans (honly uy).symm))))
    exact ⟨hcond1, hcond2, hcond3⟩
  · rintro ⟨hcond1, hcond2, hcond3⟩
    have hsingle : ∀ (i : Fin h → ZMod 2) (x : Fin d → Bool),
        ∃ z ∈ (hypercubeGraph d).closedNeighborSet x, binaryLinearColoring lam z = i := fun i x ↦ by
      by_cases hcx : binaryLinearColoring lam x = i
      · exact ⟨x, self_mem_closedNeighborSet _ x, hcx⟩
      · obtain ⟨j, hj⟩ := hcond2 (binaryLinearColoring lam x + i)
          (fun h0 ↦ hcx (f2_add_eq_zero_iff.mp h0))
        refine ⟨flipCoord j x, Or.inr (adj_flipCoord x j), ?_⟩
        rw [binaryLinearColoring_flipCoord, hj, f2_add_cancel_left]
    refine ⟨hI_indep, fun x y hadj heq ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
      change binaryLinearColoring lam x = binaryLinearColoring lam (flipCoord j x) at heq
      rw [binaryLinearColoring_flipCoord] at heq
      exact hcond1 j (f2_eq_zero_of_add_eq_self heq.symm)
    · obtain ⟨z, _, hz⟩ := hsingle i (fun _ ↦ false); exact ⟨z, hz⟩
    · refine setDefends_two_of_singleton_and_pair (fun x _ ↦ hsingle i x) ?_
      intro x hxI y hyI hxy
      obtain ⟨zx, hzxN, hzxC⟩ := hsingle i x
      obtain ⟨zy, hzyN, hzyC⟩ := hsingle i y
      by_cases hz : zx ≠ zy
      · exact ⟨zx, hzxN, hzxC, zy, hzyN, hzyC, hz⟩
      · push Not at hz; subst hz
        rw [mem_closedNeighborSet] at hzxN hzyN
        have hadj_x : (hypercubeGraph d).Adj x zx := hzxN.resolve_left fun hzx_eq ↦ by
          rw [hzx_eq] at hzyN
          exact hzyN.elim hxy (hI_indep hyI hxI hxy.symm)
        have hadj_y : (hypercubeGraph d).Adj y zx := hzyN.resolve_left fun hzx_eq ↦ by
          rw [hzx_eq] at hzxN
          exact hzxN.elim (fun h ↦ hxy h.symm) (hI_indep hxI hyI hxy)
        obtain ⟨r, hr⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj_x
        obtain ⟨s, hs⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj_y
        change zx = flipCoord r x at hr; change zx = flipCoord s y at hs
        have hrs : r ≠ s := fun heq ↦ hxy (flipCoord_injective r (hr.symm.trans (heq ▸ hs)))
        have hci_x : binaryLinearColoring lam x + lam r = i := by
          rw [← binaryLinearColoring_flipCoord, ← hr, hzxC]
        have hci_y : binaryLinearColoring lam y + lam s = i := by
          rw [← binaryLinearColoring_flipCoord, ← hs, hzyC]
        by_cases hlam_eq : lam r = lam s
        · refine ⟨flipCoord s x, Or.inr (adj_flipCoord x s), ?_, zx, Or.inr hadj_y, hzyC, ?_⟩
          · rw [binaryLinearColoring_flipCoord, ← hlam_eq, hci_x]
          · rw [hr]; exact fun heq ↦ hrs (flipCoord_inj_coord heq).symm
        · have htwo : 1 < (Finset.univ.filter fun j : Fin d ↦ lam j = lam r).card ∨
              1 < (Finset.univ.filter fun j : Fin d ↦ lam j = lam s).card := by
            by_contra hnb; push Not at hnb
            have hpr : 1 ≤ (Finset.univ.filter fun j : Fin d ↦ lam j = lam r).card :=
              Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
            have hps : 1 ≤ (Finset.univ.filter fun j : Fin d ↦ lam j = lam s).card :=
              Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
            exact hlam_eq (Finset.card_le_one.mp hcond3 (lam r)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond1 r, by omega⟩) (lam s)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond1 s, by omega⟩))
          rcases htwo with hgt_r | hgt_s
          · obtain ⟨r₁, hr₁, r₂, hr₂, hr₁₂⟩ := Finset.one_lt_card.mp hgt_r
            obtain ⟨r', hr'_ne, hr'_lam⟩ : ∃ r' : Fin d, r' ≠ r ∧ lam r' = lam r :=
              if h1 : r₁ = r then ⟨r₂, fun h2 ↦ hr₁₂ (h1.trans h2.symm),
                (Finset.mem_filter.mp hr₂).2⟩
              else ⟨r₁, h1, (Finset.mem_filter.mp hr₁).2⟩
            refine ⟨flipCoord r' x, Or.inr (adj_flipCoord x r'), ?_, zx, Or.inr hadj_y, hzyC, ?_⟩
            · rw [binaryLinearColoring_flipCoord, hr'_lam, hci_x]
            · rw [hr]; exact fun heq ↦ hr'_ne (flipCoord_inj_coord heq)
          · obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ := Finset.one_lt_card.mp hgt_s
            obtain ⟨s', hs'_ne, hs'_lam⟩ : ∃ s' : Fin d, s' ≠ s ∧ lam s' = lam s :=
              if h1 : s₁ = s then ⟨s₂, fun h2 ↦ hs₁₂ (h1.trans h2.symm),
                (Finset.mem_filter.mp hs₂).2⟩
              else ⟨s₁, h1, (Finset.mem_filter.mp hs₁).2⟩
            refine ⟨zx, Or.inr hadj_x, hzxC, flipCoord s' y, Or.inr (adj_flipCoord y s'), ?_, ?_⟩
            · rw [binaryLinearColoring_flipCoord, hs'_lam, hci_y]
            · rw [hs]; exact fun heq ↦ hs'_ne (flipCoord_inj_coord heq.symm)

/-- Binary-linear criterion for attacked `evenParity d`: `binaryLinearColoring lam` is a proper,
surjective, pair-defensive colouring of `Q_d` with respect to `evenParity d` iff no label is zero,
every nonzero vector in `𝔽₂^h` occurs among the labels, and at most one nonzero vector occurs
exactly once. -/
theorem isDefensiveSilver_binaryLinearColoring_evenParity_iff {d h : ℕ} (hh : 1 ≤ h)
    (lam : Fin d → (Fin h → ZMod 2)) :
    IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 (binaryLinearColoring lam) ↔
      (∀ j : Fin d, lam j ≠ 0) ∧
      (∀ v : Fin h → ZMod 2, v ≠ 0 → ∃ j : Fin d, lam j = v) ∧
      (Finset.univ.filter fun v : Fin h → ZMod 2 ↦
        v ≠ 0 ∧ (Finset.univ.filter fun j : Fin d ↦ lam j = v).card = 1).card ≤ 1 := by
  refine binaryLinearColoring_core_iff hh (hypercubeGraph_isIndepSet_evenParity d)
    (fun _ ↦ ⟨fun _ ↦ false, by simp [mem_evenParity]⟩) (fun {_ _ _} _ hx ↦ ?_) lam
  rw [mem_evenParity, even_hammingDist_flipCoord_iff, odd_hammingDist_flipCoord_iff]
  exact mem_evenParity.mp hx

/-- Binary-linear criterion for attacked `oddParity d`: `binaryLinearColoring lam` is a proper,
surjective, pair-defensive colouring of `Q_d` with respect to `oddParity d` iff the same three
multiplicity conditions hold on `lam`. -/
theorem isDefensiveSilver_binaryLinearColoring_oddParity_iff {d h : ℕ} (hh : 1 ≤ h)
    (lam : Fin d → (Fin h → ZMod 2)) :
    IsDefensiveSilver (hypercubeGraph d) (oddParity d) 2 (binaryLinearColoring lam) ↔
      (∀ j : Fin d, lam j ≠ 0) ∧
      (∀ v : Fin h → ZMod 2, v ≠ 0 → ∃ j : Fin d, lam j = v) ∧
      (Finset.univ.filter fun v : Fin h → ZMod 2 ↦
        v ≠ 0 ∧ (Finset.univ.filter fun j : Fin d ↦ lam j = v).card = 1).card ≤ 1 := by
  refine binaryLinearColoring_core_iff hh (hypercubeGraph_isIndepSet_oddParity d)
    (fun hd ↦ ⟨flipCoord ⟨0, hd⟩ (fun _ ↦ false), ?_⟩) (fun {_ _ _} _ hx ↦ ?_) lam
  · rw [mem_oddParity, odd_hammingDist_flipCoord_iff]; simp
  · rw [mem_oddParity, odd_hammingDist_flipCoord_iff, even_hammingDist_flipCoord_iff]
    exact mem_oddParity.mp hx

/-- Combined binary-linear criterion with respect to either parity class of `Q_d`. -/
theorem isDefensiveSilver_binaryLinearColoring_both_iff {d h : ℕ} (hh : 1 ≤ h)
    (lam : Fin d → (Fin h → ZMod 2)) :
    (IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 (binaryLinearColoring lam) ∧
      IsDefensiveSilver (hypercubeGraph d) (oddParity d) 2 (binaryLinearColoring lam)) ↔
      (∀ j : Fin d, lam j ≠ 0) ∧
      (∀ v : Fin h → ZMod 2, v ≠ 0 → ∃ j : Fin d, lam j = v) ∧
      (Finset.univ.filter fun v : Fin h → ZMod 2 ↦
        v ≠ 0 ∧ (Finset.univ.filter fun j : Fin d ↦ lam j = v).card = 1).card ≤ 1 := by
  rw [isDefensiveSilver_binaryLinearColoring_evenParity_iff hh,
    isDefensiveSilver_binaryLinearColoring_oddParity_iff hh, and_self]

/-- Minimum dimension lower bound `2 * 2^h - 3 ≤ d` for any binary-linear pair-defensive colouring
of `Q_d` with `2^h` colours (`h ≥ 1`). -/
theorem two_mul_two_pow_sub_three_le_of_binaryLinearColoring {d h : ℕ} (hh : 1 ≤ h)
    {lam : Fin d → (Fin h → ZMod 2)}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 (binaryLinearColoring lam)) :
    2 * 2 ^ h - 3 ≤ d := by
  classical
  obtain ⟨hcond1, hcond2, hcond3⟩ :=
    (isDefensiveSilver_binaryLinearColoring_evenParity_iff hh lam).mp hc
  let NZ : Finset (Fin h → ZMod 2) := Finset.univ.filter (· ≠ 0)
  let mult : (Fin h → ZMod 2) → ℕ := fun v ↦ (Finset.univ.filter fun j : Fin d ↦ lam j = v).card
  have hsum_d : ∑ v ∈ NZ, mult v = d := by
    have hfib := (Finset.card_eq_sum_card_fiberwise (f := lam) (s := Finset.univ) (t := NZ)
      fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond1 j⟩).symm
    simpa [mult] using hfib
  have hsum_ineq : 2 * NZ.card ≤ d + (NZ.filter fun v ↦ mult v = 1).card := by
    have h1 : ∑ _v ∈ NZ, 2 ≤ ∑ v ∈ NZ, (mult v + if mult v = 1 then 1 else 0) :=
      Finset.sum_le_sum fun v hv ↦ by
        obtain ⟨j, hj⟩ := hcond2 v (Finset.mem_filter.mp hv).2
        have : 1 ≤ mult v := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        split_ifs <;> omega
    have hL : (∑ _v ∈ NZ, 2) = 2 * NZ.card := by simp [mul_comm]
    have hR : (∑ v ∈ NZ, (mult v + if mult v = 1 then 1 else 0)) =
        d + (NZ.filter fun v ↦ mult v = 1).card := by
      rw [Finset.sum_add_distrib, hsum_d, ← Finset.card_filter]
    omega
  have hfilt_eq : (NZ.filter fun v ↦ mult v = 1) =
      Finset.univ.filter (fun v : Fin h → ZMod 2 ↦ v ≠ 0 ∧ mult v = 1) := by
    ext v; simp [NZ]
  have h1le : (NZ.filter fun v ↦ mult v = 1).card ≤ 1 := hfilt_eq ▸ hcond3
  have hNZ_card : NZ.card = 2 ^ h - 1 := card_f2_nonzero h
  have h2pow : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
  omega

/-- Attainment of the minimum binary-linear dimension `d = 2 * 2^h - 3` for every `h ≥ 1`: using
one nonzero vector once and every other nonzero vector twice yields a pair-defensive colouring
with respect to both parity classes. -/
theorem exists_binaryLinearLabels_two_mul_two_pow_sub_three {h : ℕ} (hh : 1 ≤ h) :
    ∃ lam : Fin (2 * 2 ^ h - 3) → (Fin h → ZMod 2),
      IsDefensiveSilver (hypercubeGraph (2 * 2 ^ h - 3)) (evenParity (2 * 2 ^ h - 3)) 2
        (binaryLinearColoring lam) ∧
      IsDefensiveSilver (hypercubeGraph (2 * 2 ^ h - 3)) (oddParity (2 * 2 ^ h - 3)) 2
        (binaryLinearColoring lam) := by
  classical
  have h2pow : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
  let e : Fin (2 ^ h - 1) ≃ {v : Fin h → ZMod 2 // v ≠ 0} :=
    (Fintype.equivFinOfCardEq (card_subtype_f2_nonzero h)).symm
  let lam : Fin (2 * 2 ^ h - 3) → (Fin h → ZMod 2) :=
    fun i ↦ (e ⟨(i.1 + 1) / 2, by omega⟩).1
  refine ⟨lam, (isDefensiveSilver_binaryLinearColoring_both_iff hh lam).mpr ⟨?_, ?_, ?_⟩⟩
  · exact fun j ↦ (e ⟨(j.1 + 1) / 2, by omega⟩).2
  · intro v hv
    let k : Fin (2 ^ h - 1) := e.symm ⟨v, hv⟩
    have hk_lt : k.1 < 2 ^ h - 1 := k.2
    have hev : (e k).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    by_cases hk0 : k.1 = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hk_eq : (⟨(0 + 1) / 2, by omega⟩ : Fin (2 ^ h - 1)) = k := Fin.ext hk0.symm
      dsimp only [lam]; rw [hk_eq, hev]
    · refine ⟨⟨2 * k.1 - 1, by omega⟩, ?_⟩
      have hk_eq : (⟨(2 * k.1 - 1 + 1) / 2, by omega⟩ : Fin (2 ^ h - 1)) = k :=
        Fin.ext (by dsimp; omega)
      dsimp only [lam]; rw [hk_eq, hev]
  · have hsub : (Finset.univ.filter fun v : Fin h → ZMod 2 ↦
        v ≠ 0 ∧ (Finset.univ.filter fun j : Fin (2 * 2 ^ h - 3) ↦ lam j = v).card = 1) ⊆
        {(e ⟨0, by omega⟩).1} := by
      intro v hv_mem
      obtain ⟨_, hv_nz, hv_card⟩ := Finset.mem_filter.mp hv_mem
      let k : Fin (2 ^ h - 1) := e.symm ⟨v, hv_nz⟩
      have hk_lt : k.1 < 2 ^ h - 1 := k.2
      have hev : (e k).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv_nz⟩)
      by_cases hk0 : k.1 = 0
      · rw [Finset.mem_singleton, ← hev]
        exact congrArg (fun idx ↦ (e idx).1) (Fin.ext hk0)
      · exfalso
        let i₁ : Fin (2 * 2 ^ h - 3) := ⟨2 * k.1 - 1, by omega⟩
        let i₂ : Fin (2 * 2 ^ h - 3) := ⟨2 * k.1, by omega⟩
        have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
        have hm₁ : i₁ ∈ Finset.univ.filter (fun j ↦ lam j = v) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hk_eq : (⟨(i₁.1 + 1) / 2, by omega⟩ : Fin (2 ^ h - 1)) = k :=
            Fin.ext (by dsimp [i₁]; omega)
          dsimp only [lam]; rw [hk_eq, hev]
        have hm₂ : i₂ ∈ Finset.univ.filter (fun j ↦ lam j = v) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hk_eq : (⟨(i₂.1 + 1) / 2, by omega⟩ : Fin (2 ^ h - 1)) = k :=
            Fin.ext (by dsimp [i₂]; omega)
          dsimp only [lam]; rw [hk_eq, hev]
        have hle2 : 2 ≤ (Finset.univ.filter fun j ↦ lam j = v).card :=
          (Finset.card_pair hi₁₂).symm.le.trans <| Finset.card_le_card fun j hj ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact hm₁
            · exact Finset.mem_singleton.mp hj ▸ hm₂
        omega
    exact (Finset.card_le_card hsub).trans (by simp)

end BinaryLinearCriterion

section ExplicitQ5Example

/-- Explicit binary-linear coordinate labels `(1,0), (1,0), (0,1), (1,1), (1,1)` in `𝔽₂^2` for
`Q_5`. -/
def q5LinearLabels : Fin 5 → Fin 2 → ZMod 2 :=
  ![![1, 0], ![1, 0], ![0, 1], ![1, 1], ![1, 1]]

/-- Unapplied definition of `q5LinearLabels`. -/
theorem q5LinearLabels_def :
    q5LinearLabels = ![![1, 0], ![1, 0], ![0, 1], ![1, 1], ![1, 1]] := by rfl

/-- Pointwise evaluation of `q5LinearLabels`. -/
@[simp, grind =]
theorem q5LinearLabels_apply (j : Fin 5) (k : Fin 2) :
    q5LinearLabels j k = (![![1, 0], ![1, 0], ![0, 1], ![1, 1], ![1, 1]] :
      Fin 5 → Fin 2 → ZMod 2) j k := by rfl

/-- Explicit modulo-`2` coordinate formula `(x_1 + x_2 + x_4 + x_5, x_3 + x_4 + x_5)` for the
binary-linear colouring of `Q_5` associated with `q5LinearLabels`. -/
theorem binaryLinearColoring_q5LinearLabels_apply (x : Fin 5 → Bool) :
    binaryLinearColoring q5LinearLabels x 0 =
      (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
        (if x 3 then 1 else 0) + (if x 4 then 1 else 0) ∧
    binaryLinearColoring q5LinearLabels x 1 =
      (if x 2 then 1 else 0) + (if x 3 then 1 else 0) + (if x 4 then 1 else 0) := by
  rw [binaryLinearColoring_apply, Fin.sum_univ_five]
  constructor <;> (cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide)

/-- The `Q_5` binary-linear colouring with labels `q5LinearLabels` is pair-defensive with respect
to `evenParity 5`. -/
theorem isDefensiveSilver_q5LinearLabels_evenParity :
    IsDefensiveSilver (hypercubeGraph 5) (evenParity 5) 2
      (binaryLinearColoring q5LinearLabels) := by
  rw [isDefensiveSilver_binaryLinearColoring_evenParity_iff (by omega) q5LinearLabels]
  decide

/-- The `Q_5` binary-linear colouring with labels `q5LinearLabels` is also pair-defensive with
respect to `oddParity 5`. -/
theorem isDefensiveSilver_q5LinearLabels_oddParity :
    IsDefensiveSilver (hypercubeGraph 5) (oddParity 5) 2
      (binaryLinearColoring q5LinearLabels) := by
  rw [isDefensiveSilver_binaryLinearColoring_oddParity_iff (by omega),
    ← isDefensiveSilver_binaryLinearColoring_evenParity_iff (by omega)]
  exact isDefensiveSilver_q5LinearLabels_evenParity

/-- Exact pair-defensive silver number of the `5`-cube: `σ_2(Q_5) = 4`. -/
theorem defensiveSilverCube_five_two : defensiveSilverCube 5 2 = 4 := by
  apply le_antisymm (defensiveSilverCube_two_le (by omega))
  rw [defensiveSilverCube_def]
  have hle := le_defensiveSilverNumber_of_isDefensiveSilver
    isDefensiveSilver_q5LinearLabels_evenParity
  rwa [card_f2_vec 2] at hle

end ExplicitQ5Example

section OneParityConstructionAndQ7

/-- One-parity linear `(2^h + 1)`-colouring of `Q_d` with colour carrier
`Option (Fin h → ZMod 2)`: every even vertex receives colour `none` (`∞`), while every odd vertex
`x` receives colour `some (binaryLinearColoring lam x)`. -/
def oneParityLinearColoring {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2))
    (x : Fin d → Bool) : Option (Fin h → ZMod 2) :=
  if Even (hammingDist x (fun _ ↦ false)) then none else some (binaryLinearColoring lam x)

/-- Unapplied unfolding equation for `oneParityLinearColoring`. -/
theorem oneParityLinearColoring_def {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2)) :
    oneParityLinearColoring lam = fun x ↦
      if Even (hammingDist x (fun _ ↦ false)) then none
      else some (binaryLinearColoring lam x) := by rfl

/-- Pointwise evaluation of `oneParityLinearColoring`. -/
@[simp, grind =]
theorem oneParityLinearColoring_apply {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2))
    (x : Fin d → Bool) :
    oneParityLinearColoring lam x =
      if Even (hammingDist x (fun _ ↦ false)) then none
      else some (binaryLinearColoring lam x) := by rfl

/-- On `evenParity d`, `oneParityLinearColoring` assigns the extra colour `none` (`∞`). -/
theorem oneParityLinearColoring_of_mem_evenParity {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2))
    {x : Fin d → Bool} (hx : x ∈ evenParity d) :
    oneParityLinearColoring lam x = none := by
  rw [oneParityLinearColoring_apply]
  have hx' : Even (hammingDist x (fun _ ↦ false)) := mem_evenParity.mp hx
  simp only [hx', ↓reduceIte]

/-- On `oddParity d`, `oneParityLinearColoring` agrees with `some ∘ binaryLinearColoring lam`. -/
theorem oneParityLinearColoring_of_mem_oddParity {d h : ℕ} (lam : Fin d → (Fin h → ZMod 2))
    {x : Fin d → Bool} (hx : x ∈ oddParity d) :
    oneParityLinearColoring lam x = some (binaryLinearColoring lam x) := by
  rw [oneParityLinearColoring_apply]
  have hx' : ¬ Even (hammingDist x (fun _ ↦ false)) :=
    Nat.not_even_iff_odd.mpr (mem_oddParity.mp hx)
  simp only [hx', ↓reduceIte]

/-- Sufficient criterion for `oneParityLinearColoring lam` to be pair-defensive on `evenParity d`:
if `0` occurs among `lam` and every nonzero vector in `𝔽₂^h` occurs at least twice among `lam`,
then `oneParityLinearColoring lam` is an `(evenParity d, 2, 2^h + 1)`-defensive silver colouring
of `Q_d`. -/
theorem isDefensiveSilver_oneParityLinearColoring {d h : ℕ} {lam : Fin d → (Fin h → ZMod 2)}
    {j₀ : Fin d} (hj₀ : lam j₀ = 0)
    (htwo : ∀ v : Fin h → ZMod 2, v ≠ 0 →
      2 ≤ (Finset.univ.filter fun j : Fin d ↦ lam j = v).card) :
    IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 (oneParityLinearColoring lam) := by
  classical
  have hflip_odd : ∀ {x : Fin d → Bool}, x ∈ evenParity d → ∀ j : Fin d,
      oneParityLinearColoring lam (flipCoord j x) =
        some (binaryLinearColoring lam x + lam j) := fun hx j ↦ by
    have hodd : flipCoord j _ ∈ oddParity d :=
      mem_oddParity.mpr ((odd_hammingDist_flipCoord_iff j _).mpr (mem_evenParity.mp hx))
    rw [oneParityLinearColoring_of_mem_oddParity lam hodd, binaryLinearColoring_flipCoord]
  have hsingle_some : ∀ (v : Fin h → ZMod 2) {x : Fin d → Bool}, x ∈ evenParity d →
      ∃ z ∈ (hypercubeGraph d).closedNeighborSet x,
        oneParityLinearColoring lam z = some v := fun v {x} hx ↦ by
    by_cases hw : binaryLinearColoring lam x + v = 0
    · refine ⟨flipCoord j₀ x, Or.inr (adj_flipCoord x j₀), ?_⟩
      rw [hflip_odd hx j₀, hj₀, add_zero, f2_add_eq_zero_iff.mp hw]
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (htwo _ hw))
      refine ⟨flipCoord j x, Or.inr (adj_flipCoord x j), ?_⟩
      rw [hflip_odd hx j, (Finset.mem_filter.mp hj).2, f2_add_cancel_left]
  refine ⟨hypercubeGraph_isIndepSet_evenParity d, fun x y hadj heq ↦ ?_, ?_, ?_⟩
  · rcases (isBipartiteWith_evenParity_oddParity d).mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [oneParityLinearColoring_of_mem_evenParity lam hx,
        oneParityLinearColoring_of_mem_oddParity lam hy] at heq; cases heq
    · rw [oneParityLinearColoring_of_mem_oddParity lam hx,
        oneParityLinearColoring_of_mem_evenParity lam hy] at heq; cases heq
  · rintro (_ | v)
    · exact ⟨fun _ ↦ false, oneParityLinearColoring_of_mem_evenParity lam
        (by simp [mem_evenParity])⟩
    · obtain ⟨z, _, hz⟩ := hsingle_some v (x := fun _ ↦ false) (by simp [mem_evenParity])
      exact ⟨z, hz⟩
  · rintro (_ | v)
    · rw [setDefends_iff]
      intro S hSI _
      exact ⟨fun x ↦ ⟨x.1, oneParityLinearColoring_of_mem_evenParity lam (hSI x.2)⟩,
        fun _ _ hab ↦ Subtype.ext
          (congrArg (Subtype.val : (oneParityLinearColoring lam ⁻¹' {none}) → _) hab),
        fun x ↦ self_mem_closedNeighborSet _ x.1⟩
    · refine setDefends_two_of_singleton_and_pair (fun x hx ↦ hsingle_some v hx) ?_
      intro x hx y hy hxy
      have htwo_avoid : ∀ {u : Fin d → Bool}, u ∈ evenParity d →
          binaryLinearColoring lam u + v ≠ 0 → ∀ w : Fin d → Bool,
            ∃ zu ∈ (hypercubeGraph d).closedNeighborSet u,
              oneParityLinearColoring lam zu = some v ∧ zu ≠ w := fun {u} hu hwu w ↦ by
        obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ :=
          Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) (htwo _ hwu))
        have hz₁₂ : flipCoord j₁ u ≠ flipCoord j₂ u := fun heq ↦ hj₁₂ (flipCoord_inj_coord heq)
        by_cases h1 : flipCoord j₁ u ≠ w
        · refine ⟨flipCoord j₁ u, Or.inr (adj_flipCoord u j₁), ?_, h1⟩
          rw [hflip_odd hu j₁, (Finset.mem_filter.mp hj₁).2, f2_add_cancel_left]
        · push Not at h1
          refine ⟨flipCoord j₂ u, Or.inr (adj_flipCoord u j₂), ?_,
            fun heq ↦ hz₁₂ (h1.trans heq.symm)⟩
          rw [hflip_odd hu j₂, (Finset.mem_filter.mp hj₂).2, f2_add_cancel_left]
      by_cases hwx : binaryLinearColoring lam x + v = 0
      · by_cases hwy : binaryLinearColoring lam y + v = 0
        · refine ⟨flipCoord j₀ x, Or.inr (adj_flipCoord x j₀), ?_,
            flipCoord j₀ y, Or.inr (adj_flipCoord y j₀), ?_,
            fun heq ↦ hxy (flipCoord_injective j₀ heq)⟩
          · rw [hflip_odd hx j₀, hj₀, add_zero, f2_add_eq_zero_iff.mp hwx]
          · rw [hflip_odd hy j₀, hj₀, add_zero, f2_add_eq_zero_iff.mp hwy]
        · obtain ⟨zx, hzxN, hzxC⟩ := hsingle_some v hx
          obtain ⟨zy, hzyN, hzyC, hne⟩ := htwo_avoid hy hwy zx
          exact ⟨zx, hzxN, hzxC, zy, hzyN, hzyC, hne.symm⟩
      · obtain ⟨zy, hzyN, hzyC⟩ := hsingle_some v hy
        obtain ⟨zx, hzxN, hzxC, hne⟩ := htwo_avoid hx hwx zy
        exact ⟨zx, hzxN, hzxC, zy, hzyN, hzyC, hne⟩

/-- Explicit coordinate labels `0, (1,0), (1,0), (0,1), (0,1), (1,1), (1,1)` in `𝔽₂^2` for the
`5`-colour construction on `Q_7`. -/
def q7Labels : Fin 7 → Fin 2 → ZMod 2 :=
  ![![0, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]]

/-- Unapplied definition of `q7Labels`. -/
theorem q7Labels_def :
    q7Labels = ![![0, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] := by rfl

/-- Pointwise evaluation of `q7Labels`. -/
@[simp, grind =]
theorem q7Labels_apply (j : Fin 7) (k : Fin 2) :
    q7Labels j k = (![![0, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]] :
      Fin 7 → Fin 2 → ZMod 2) j k := by rfl

/-- The explicit `5`-colouring of `Q_7` assigning `none` (`∞`) to `evenParity 7` and
`some (binaryLinearColoring q7Labels x)` to `oddParity 7`. -/
def q7Coloring (x : Fin 7 → Bool) : Option (Fin 2 → ZMod 2) :=
  oneParityLinearColoring q7Labels x

/-- Unapplied definition of `q7Coloring`. -/
theorem q7Coloring_def : q7Coloring = oneParityLinearColoring q7Labels := by rfl

/-- Pointwise evaluation of `q7Coloring`. -/
@[simp, grind =]
theorem q7Coloring_apply (x : Fin 7 → Bool) :
    q7Coloring x = oneParityLinearColoring q7Labels x := by rfl

/-- `q7Coloring` is an `(evenParity 7, 2, 5)`-defensive silver colouring of `Q_7`. -/
theorem isDefensiveSilver_q7Coloring :
    IsDefensiveSilver (hypercubeGraph 7) (evenParity 7) 2 q7Coloring := by
  rw [q7Coloring_def]
  exact isDefensiveSilver_oneParityLinearColoring (j₀ := 0) (by decide) (by decide)

/-- Exact pair-defensive silver number of the `7`-cube: `σ_2(Q_7) = 5`. -/
theorem defensiveSilverCube_seven_two : defensiveSilverCube 7 2 = 5 := by
  apply le_antisymm (defensiveSilverCube_two_le (by omega))
  rw [defensiveSilverCube_def]
  have hle := le_defensiveSilverNumber_of_isDefensiveSilver isDefensiveSilver_q7Coloring
  rwa [Fintype.card_option, card_f2_vec 2] at hle

end OneParityConstructionAndQ7

section DimensionLift

/-- Folding map `φ : V(Q_{d+1}) → V(Q_d)` sending `(x, t)` (with `x = Fin.init v` and
`t = v (Fin.last d)`) to `x + t e₁` (`flipCoord ⟨0, hd⟩ x` when `t = true`, else `x`). -/
def foldCube {d : ℕ} (hd : 1 ≤ d) (v : Fin (d + 1) → Bool) : Fin d → Bool :=
  if v (Fin.last d) then flipCoord ⟨0, hd⟩ (Fin.init v) else Fin.init v

/-- Unapplied unfolding equation for `foldCube`. -/
theorem foldCube_def {d : ℕ} (hd : 1 ≤ d) :
    foldCube hd = fun v : Fin (d + 1) → Bool ↦
      if v (Fin.last d) then flipCoord ⟨0, hd⟩ (Fin.init v) else Fin.init v := by rfl

/-- Pointwise evaluation of `foldCube`. -/
@[simp, grind =]
theorem foldCube_apply {d : ℕ} (hd : 1 ≤ d) (v : Fin (d + 1) → Bool) :
    foldCube hd v =
      if v (Fin.last d) then flipCoord ⟨0, hd⟩ (Fin.init v) else Fin.init v := by rfl

private def liftCubeVertex {d : ℕ} (hd : 1 ≤ d) (z : Fin d → Bool) (t : Bool) :
    Fin (d + 1) → Bool :=
  Fin.snoc (if t then flipCoord ⟨0, hd⟩ z else z) t

private lemma foldCube_liftCubeVertex {d : ℕ} (hd : 1 ≤ d) (z : Fin d → Bool) (t : Bool) :
    foldCube hd (liftCubeVertex hd z t) = z := by
  simp only [foldCube_apply, liftCubeVertex, Fin.snoc_last, Fin.init_snoc]
  cases t <;> simp

private lemma liftCubeVertex_last {d : ℕ} (hd : 1 ≤ d) (z : Fin d → Bool) (t : Bool) :
    liftCubeVertex hd z t (Fin.last d) = t := by simp [liftCubeVertex]

private lemma liftCubeVertex_foldCube_self {d : ℕ} (hd : 1 ≤ d) (u : Fin (d + 1) → Bool) :
    liftCubeVertex hd (foldCube hd u) (u (Fin.last d)) = u := by
  simp only [liftCubeVertex, foldCube_apply]
  cases hlast : u (Fin.last d) <;> simpa [hlast] using Fin.snoc_init_self u

private lemma hammingDist_false_snoc {d : ℕ} (y : Fin d → Bool) (t : Bool) :
    hammingDist (Fin.snoc y t : Fin (d + 1) → Bool) (fun _ ↦ false) =
      hammingDist y (fun _ ↦ false) + if t then 1 else 0 := by
  rw [hammingDist, hammingDist]
  have hbij : (Finset.univ.filter fun j : Fin (d + 1) ↦
        (Fin.snoc y t : Fin (d + 1) → Bool) j ≠ false) =
      (Finset.univ.filter fun i : Fin d ↦ y i ≠ false).map
        ⟨Fin.castSucc, Fin.castSucc_injective d⟩ ∪
        if t then {Fin.last d} else ∅ := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · cases t <;> simp [Fin.castSucc_ne_last]
    · cases t <;> simp [Fin.snoc_castSucc, Fin.castSucc_ne_last i]
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin d ↦ y i ≠ false).map
        ⟨Fin.castSucc, Fin.castSucc_injective d⟩)
      (if t then ({Fin.last d} : Finset (Fin (d + 1))) else ∅) := by
    rw [Finset.disjoint_right]
    intro j hj; cases t
    · simp at hj
    · simp only [↓reduceIte, Finset.mem_singleton] at hj; subst hj; simp [Fin.castSucc_ne_last]
  rw [hbij, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  cases t <;> simp

/-- Preimage of `evenParity d` under `foldCube hd` is `evenParity (d + 1)`. -/
@[simp]
theorem preimage_foldCube_evenParity {d : ℕ} (hd : 1 ≤ d) :
    foldCube hd ⁻¹' evenParity d = evenParity (d + 1) := by
  ext v
  simp only [Set.mem_preimage, mem_evenParity]
  conv_rhs => rw [← Fin.snoc_init_self v, hammingDist_false_snoc]
  rw [foldCube_apply]
  cases v (Fin.last d)
  · simp
  · simp only [↓reduceIte]
    rw [even_hammingDist_flipCoord_iff, Nat.even_add_one, Nat.not_even_iff_odd]

/-- Preimage of `oddParity d` under `foldCube hd` is `oddParity (d + 1)`. -/
@[simp]
theorem preimage_foldCube_oddParity {d : ℕ} (hd : 1 ≤ d) :
    foldCube hd ⁻¹' oddParity d = oddParity (d + 1) := by
  rw [oddParity_eq_compl_evenParity, oddParity_eq_compl_evenParity, Set.preimage_compl,
    preimage_foldCube_evenParity]

/-- `foldCube hd` preserves hypercube adjacency (`Q_{d+1} → Q_d`). -/
theorem foldCube_adj {d : ℕ} (hd : 1 ≤ d) {u v : Fin (d + 1) → Bool}
    (hadj : (hypercubeGraph (d + 1)).Adj u v) :
    (hypercubeGraph d).Adj (foldCube hd u) (foldCube hd v) := by
  obtain ⟨j, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  change (hypercubeGraph d).Adj (foldCube hd u) (foldCube hd (flipCoord j u))
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hinit : Fin.init (flipCoord (Fin.last d) u) = Fin.init u := by
      ext k; exact flipCoord_apply_ne (Fin.castSucc_ne_last k) u
    rw [foldCube_apply, foldCube_apply, hinit, flipCoord_apply_self]
    cases u (Fin.last d)
    · exact adj_flipCoord (Fin.init u) ⟨0, hd⟩
    · exact (adj_flipCoord (Fin.init u) ⟨0, hd⟩).symm
  · have hlast : flipCoord i.castSucc u (Fin.last d) = u (Fin.last d) :=
      flipCoord_apply_ne (Fin.castSucc_ne_last i).symm u
    have hinit : Fin.init (flipCoord i.castSucc u) = flipCoord i (Fin.init u) := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [Fin.init]
      · simp [Fin.init, hki]
    rw [foldCube_apply, foldCube_apply, hlast, hinit]
    cases u (Fin.last d)
    · exact adj_flipCoord (Fin.init u) i
    · simp only [↓reduceIte]
      rw [flipCoord_comm ⟨0, hd⟩ i (Fin.init u)]
      exact adj_flipCoord (flipCoord ⟨0, hd⟩ (Fin.init u)) i

private lemma liftCubeVertex_mem_closedNeighborSet {d : ℕ} (hd : 1 ≤ d)
    {u : Fin (d + 1) → Bool} {z : Fin d → Bool}
    (hz : z ∈ (hypercubeGraph d).closedNeighborSet (foldCube hd u)) :
    liftCubeVertex hd z (u (Fin.last d)) ∈ (hypercubeGraph (d + 1)).closedNeighborSet u := by
  rw [mem_closedNeighborSet] at hz
  rcases hz with rfl | hadj
  · rw [liftCubeVertex_foldCube_self]; exact self_mem_closedNeighborSet _ u
  · obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    change liftCubeVertex hd (flipCoord i (foldCube hd u)) (u (Fin.last d)) ∈ _
    have heq : liftCubeVertex hd (flipCoord i (foldCube hd u)) (u (Fin.last d)) =
        flipCoord i.castSucc u := by
      conv_rhs => rw [← liftCubeVertex_foldCube_self hd u]
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [liftCubeVertex_last, flipCoord_apply_ne (Fin.castSucc_ne_last i).symm,
          liftCubeVertex_last]
      · simp only [liftCubeVertex, Fin.snoc_castSucc]
        by_cases hki : k = i
        · subst hki; rw [flipCoord_apply_self]
          cases u (Fin.last d)
          · simp
          · simp only [↓reduceIte, Fin.snoc_castSucc]
            rw [flipCoord_comm ⟨0, hd⟩ k (foldCube hd u), flipCoord_apply_self]
        · rw [flipCoord_apply_ne (fun h ↦ hki (Fin.castSucc_injective d h))]
          cases u (Fin.last d)
          · simp [hki]
          · simp only [↓reduceIte, Fin.snoc_castSucc]
            rw [flipCoord_comm ⟨0, hd⟩ i (foldCube hd u), flipCoord_apply_ne hki]
    rw [heq]; exact Or.inr (adj_flipCoord u i.castSucc)

private lemma comp_foldCube_core {α : Type*} {d k : ℕ} (hd : 1 ≤ d) {I : Set (Fin d → Bool)}
    {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) I k c) :
    IsDefensiveSilver (hypercubeGraph (d + 1)) (foldCube hd ⁻¹' I) k (c ∘ foldCube hd) where
  indep _ hx _ hy _ hadj := hc.indep hx hy (foldCube_adj hd hadj).ne (foldCube_adj hd hadj)
  proper _ _ hadj := hc.proper (foldCube_adj hd hadj)
  surjective := hc.surjective.comp fun z ↦
    ⟨liftCubeVertex hd z false, foldCube_liftCubeVertex hd z false⟩
  defends i S hSI hSk := by
    classical
    let P : Finset (Fin d → Bool) := S.image (foldCube hd)
    have hPI : (P : Set (Fin d → Bool)) ⊆ I := fun p hp ↦ by
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hp; exact hSI huS
    obtain ⟨f, hfinj, hfmem⟩ := hc.defends i P hPI (Finset.card_image_le.trans hSk)
    let g : S → (c ∘ foldCube hd) ⁻¹' {i} := fun u ↦
      let p : P := ⟨foldCube hd u.1, Finset.mem_image_of_mem (foldCube hd) u.2⟩
      ⟨liftCubeVertex hd (f p).1 (u.1 (Fin.last d)), by
        change c (foldCube hd (liftCubeVertex hd (f p).1 (u.1 (Fin.last d)))) = i
        rw [foldCube_liftCubeVertex]; exact (f p).2⟩
    refine ⟨g, fun u v huv ↦ ?_, fun u ↦ liftCubeVertex_mem_closedNeighborSet hd
      (hfmem ⟨foldCube hd u.1, Finset.mem_image_of_mem _ u.2⟩)⟩
    have hval := congrArg (Subtype.val : (c ∘ foldCube hd) ⁻¹' {i} → _) huv
    have hlast : u.1 (Fin.last d) = v.1 (Fin.last d) := by
      have h1 := congrFun hval (Fin.last d)
      dsimp only [g] at h1
      rwa [liftCubeVertex_last, liftCubeVertex_last] at h1
    have hfold : (f ⟨foldCube hd u.1, Finset.mem_image_of_mem _ u.2⟩).1 =
        (f ⟨foldCube hd v.1, Finset.mem_image_of_mem _ v.2⟩).1 := by
      have h1 := congrArg (foldCube hd) hval
      dsimp only [g] at h1
      rwa [foldCube_liftCubeVertex, foldCube_liftCubeVertex] at h1
    have hp_eq := congrArg Subtype.val (hfinj (Subtype.ext hfold))
    dsimp only at hp_eq
    refine Subtype.ext ?_
    rw [← liftCubeVertex_foldCube_self hd u.1, ← liftCubeVertex_foldCube_self hd v.1, hp_eq, hlast]

/-- Lifting an `(evenParity d, k, |α|)`-defensive silver colouring along `foldCube hd` yields an
`(evenParity (d + 1), k, |α|)`-defensive silver colouring of `Q_{d+1}`. -/
theorem IsDefensiveSilver.comp_foldCube_evenParity {α : Type*} {d k : ℕ} (hd : 1 ≤ d)
    {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) k c) :
    IsDefensiveSilver (hypercubeGraph (d + 1)) (evenParity (d + 1)) k (c ∘ foldCube hd) := by
  rw [← preimage_foldCube_evenParity hd]; exact comp_foldCube_core hd hc

/-- Lifting an `(oddParity d, k, |α|)`-defensive silver colouring along `foldCube hd` yields an
`(oddParity (d + 1), k, |α|)`-defensive silver colouring of `Q_{d+1}`. -/
theorem IsDefensiveSilver.comp_foldCube_oddParity {α : Type*} {d k : ℕ} (hd : 1 ≤ d)
    {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (oddParity d) k c) :
    IsDefensiveSilver (hypercubeGraph (d + 1)) (oddParity (d + 1)) k (c ∘ foldCube hd) := by
  rw [← preimage_foldCube_oddParity hd]; exact comp_foldCube_core hd hc

/-- Dimension-lift monotonicity: for every `d ≥ 1` and `k : ℕ` (in particular every `k ≥ 1`),
`σ_k(Q_d) ≤ σ_k(Q_{d+1})`. -/
theorem defensiveSilverCube_le_succ {d k : ℕ} (hd : 1 ≤ d) :
    defensiveSilverCube d k ≤ defensiveSilverCube (d + 1) k := by
  rw [defensiveSilverCube_def, defensiveSilverCube_def]
  refine defensiveSilverNumber_le_of_forall _ _ fun q ⟨c, hc⟩ ↦ ?_
  have hle := le_defensiveSilverNumber_of_isDefensiveSilver (hc.comp_foldCube_evenParity hd)
  rwa [Fintype.card_fin] at hle

end DimensionLift

section FourDyadicFamilies

/-- General one-parity `(2^h + 1)`-colouring attainment in dimension `2 * 2^h - 1` (`h ≥ 1`):
assigning one zero label and two copies of every nonzero vector in `𝔽₂^h` yields an
`(evenParity (2 * 2^h - 1), 2, 2^h + 1)`-defensive silver colouring. -/
theorem exists_oneParityLinearLabels_two_mul_two_pow_sub_one {h : ℕ} (hh : 1 ≤ h) :
    ∃ lam : Fin (2 * 2 ^ h - 1) → (Fin h → ZMod 2),
      IsDefensiveSilver (hypercubeGraph (2 * 2 ^ h - 1)) (evenParity (2 * 2 ^ h - 1)) 2
        (oneParityLinearColoring lam) := by
  classical
  have h2pow : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
  let e : Fin (2 ^ h - 1) ≃ {v : Fin h → ZMod 2 // v ≠ 0} :=
    (Fintype.equivFinOfCardEq (card_subtype_f2_nonzero h)).symm
  let lam : Fin (2 * 2 ^ h - 1) → (Fin h → ZMod 2) := fun i ↦
    if hi : i.1 = 0 then 0 else (e ⟨(i.1 - 1) / 2, by omega⟩).1
  refine ⟨lam, isDefensiveSilver_oneParityLinearColoring (j₀ := ⟨0, by omega⟩) (by simp [lam]) ?_⟩
  intro v hv
  let k : Fin (2 ^ h - 1) := e.symm ⟨v, hv⟩
  have hk_lt : k.1 < 2 ^ h - 1 := k.2
  have hev : (e k).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  let i₁ : Fin (2 * 2 ^ h - 1) := ⟨2 * k.1 + 1, by omega⟩
  let i₂ : Fin (2 * 2 ^ h - 1) := ⟨2 * k.1 + 2, by omega⟩
  have hi₁₂ : i₁ ≠ i₂ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [i₁, i₂] at this; omega
  have hm₁ : i₁ ∈ Finset.univ.filter (fun j ↦ lam j = v) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne0 : i₁.1 ≠ 0 := by dsimp [i₁]; omega
    simp only [lam, hne0, ↓reduceDIte]
    have hk_eq : (⟨(i₁.1 - 1) / 2, by omega⟩ : Fin (2 ^ h - 1)) = k :=
      Fin.ext (by dsimp [i₁]; omega)
    rw [hk_eq, hev]
  have hm₂ : i₂ ∈ Finset.univ.filter (fun j ↦ lam j = v) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne0 : i₂.1 ≠ 0 := by dsimp [i₂]; omega
    simp only [lam, hne0, ↓reduceDIte]
    have hk_eq : (⟨(i₂.1 - 1) / 2, by omega⟩ : Fin (2 ^ h - 1)) = k :=
      Fin.ext (by dsimp [i₂]; omega)
    rw [hk_eq, hev]
  exact (Finset.card_pair hi₁₂).symm.le.trans <| Finset.card_le_card fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hm₁
    · exact Finset.mem_singleton.mp hj ▸ hm₂

/-- First dyadic family (`h ≥ 1`): `σ_2(Q_{2 · 2^h - 3}) = 2^h`. -/
theorem defensiveSilverCube_two_mul_two_pow_sub_three {h : ℕ} (hh : 1 ≤ h) :
    defensiveSilverCube (2 * 2 ^ h - 3) 2 = 2 ^ h := by
  have h2pow : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
  apply le_antisymm
  · have hle := defensiveSilverCube_two_le (d := 2 * 2 ^ h - 3) (by omega); omega
  · obtain ⟨lam, hc, _⟩ := exists_binaryLinearLabels_two_mul_two_pow_sub_three hh
    rw [defensiveSilverCube_def]
    have hge := le_defensiveSilverNumber_of_isDefensiveSilver hc
    rwa [card_f2_vec h] at hge

/-- Second dyadic family (`h ≥ 1`): `σ_2(Q_{2 · 2^h - 2}) = 2^h`. -/
theorem defensiveSilverCube_two_mul_two_pow_sub_two {h : ℕ} (hh : 1 ≤ h) :
    defensiveSilverCube (2 * 2 ^ h - 2) 2 = 2 ^ h := by
  have h2pow : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
  apply le_antisymm
  · have hle := defensiveSilverCube_two_le (d := 2 * 2 ^ h - 2) (by omega); omega
  · calc 2 ^ h = defensiveSilverCube (2 * 2 ^ h - 3) 2 :=
          (defensiveSilverCube_two_mul_two_pow_sub_three hh).symm
      _ ≤ defensiveSilverCube ((2 * 2 ^ h - 3) + 1) 2 :=
          defensiveSilverCube_le_succ (by omega)
      _ = defensiveSilverCube (2 * 2 ^ h - 2) 2 := by congr 1; omega

/-- Third dyadic family (`h ≥ 1`): `σ_2(Q_{2 · 2^h - 1}) = 2^h + 1`. -/
theorem defensiveSilverCube_two_mul_two_pow_sub_one {h : ℕ} (hh : 1 ≤ h) :
    defensiveSilverCube (2 * 2 ^ h - 1) 2 = 2 ^ h + 1 := by
  have h2pow : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
  apply le_antisymm
  · have hle := defensiveSilverCube_two_le (d := 2 * 2 ^ h - 1) (by omega); omega
  · obtain ⟨lam, hc⟩ := exists_oneParityLinearLabels_two_mul_two_pow_sub_one hh
    rw [defensiveSilverCube_def]
    have hge := le_defensiveSilverNumber_of_isDefensiveSilver hc
    rwa [Fintype.card_option, card_f2_vec h] at hge

/-- Fourth dyadic family (`h ≥ 1`): `σ_2(Q_{2 · 2^h}) = 2^h + 1`. -/
theorem defensiveSilverCube_two_mul_two_pow {h : ℕ} (hh : 1 ≤ h) :
    defensiveSilverCube (2 * 2 ^ h) 2 = 2 ^ h + 1 := by
  have h2pow : 2 ≤ 2 ^ h := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hh)
  apply le_antisymm
  · have hle := defensiveSilverCube_two_le (d := 2 * 2 ^ h) (by omega); omega
  · calc 2 ^ h + 1 = defensiveSilverCube (2 * 2 ^ h - 1) 2 :=
          (defensiveSilverCube_two_mul_two_pow_sub_one hh).symm
      _ ≤ defensiveSilverCube ((2 * 2 ^ h - 1) + 1) 2 :=
          defensiveSilverCube_le_succ (by omega)
      _ = defensiveSilverCube (2 * 2 ^ h) 2 := by congr 1; omega

/-- Four dyadic families: for `q = 2^h ≥ 2` (`h ≥ 1`),
`σ_2(Q_{2q - 3}) = σ_2(Q_{2q - 2}) = q` and `σ_2(Q_{2q - 1}) = σ_2(Q_{2q}) = q + 1`. -/
theorem defensiveSilverCube_dyadic {h : ℕ} (hh : 1 ≤ h) :
    defensiveSilverCube (2 * 2 ^ h - 3) 2 = 2 ^ h ∧
    defensiveSilverCube (2 * 2 ^ h - 2) 2 = 2 ^ h ∧
    defensiveSilverCube (2 * 2 ^ h - 1) 2 = 2 ^ h + 1 ∧
    defensiveSilverCube (2 * 2 ^ h) 2 = 2 ^ h + 1 :=
  ⟨defensiveSilverCube_two_mul_two_pow_sub_three hh,
   defensiveSilverCube_two_mul_two_pow_sub_two hh,
   defensiveSilverCube_two_mul_two_pow_sub_one hh,
   defensiveSilverCube_two_mul_two_pow hh⟩

end FourDyadicFamilies

end Papers.arxiv_2609_38993

end
