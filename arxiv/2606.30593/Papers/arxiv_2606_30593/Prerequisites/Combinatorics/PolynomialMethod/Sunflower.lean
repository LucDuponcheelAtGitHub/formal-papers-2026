module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization; shared prerequisite from arXiv:2408.02328
   imported by arxiv:2606.30593) from: Ernie Croot, Vsevolod F. Lev, Péter Pál Pach, "Past and
   future of the cap set problem", arXiv:2408.02328, https://arxiv.org/abs/2408.02328v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CapSet
public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Polynomial-Method Bounds for `3`-Sunflower-Free Set Families

This module formalizes polynomial-method and slice-rank upper bounds for finite `3`-sunflower-free
set families on `Fin n`, together with the `2 / 2 ^ (2 / 3)` lower-bound counterexample:

1. **`Finset.IsThreeSunflowerFree` and bridge to `PaperLib.Sunflower.IsSunflower`**:
   for a finite family `ℱ : Finset (Finset α)`, `ℱ.IsThreeSunflowerFree` asserts that no three
   distinct members `A, B, C ∈ ℱ` satisfy `A ∩ B = A ∩ C` and `A ∩ B = B ∩ C`. We provide the
   unfolding API (`Finset.isThreeSunflowerFree_def`, `Finset.isThreeSunflowerFree_iff`), closure
   under inclusion (`Finset.IsThreeSunflowerFree.mono`), degenerate cases, equivalence transport,
   and `Finset.isThreeSunflowerFree_iff_not_exists_sunflower` linking directly to
   `PaperLib.Sunflower.IsSunflower`.
2. **Alon–Shpilka–Umans cap-set reduction**:
   partitioning `[2 * m]` into `m` pairs `{(j, 0), (j, 1)}` and fibering `ℱ` by the coordinates
   where both elements belong to `S` maps each fiber injectively into a cap set in
   `Fin (m - #J) → ZMod 3`. Summing via `Finset.prod_one_add` yields
   `Finset.card_le_of_isThreeSunflowerFree_of_capSet_bound` and the unconditional specialization
   `Finset.card_le_of_isThreeSunflowerFree_capSet` from the Ellenberg–Gijswijt cap-set bound.
3. **Naslund–Sawin direct slice-rank bound over `ℚ` and Erdős–Szemerédi corollary**:
   using `sunflowerMonomialCount n` (with `sunflowerMonomialCount_eq_sum_choose` and the `q = 1/2`
   Chernoff bound `sunflowerMonomialCount_pow_three_le` / `sunflowerMonomialCount_le_rpow`),
   applying `HasSliceRankLe.diag_card_le` over `ℚ` to
   `∏ i, (2 - 1_{i ∈ A} - 1_{i ∈ B} - 1_{i ∈ C})` on each `k`-uniform slice yields
   `Finset.IsThreeSunflowerFree.card_le_three_mul_sunflowerMonomialCount_of_sized` and
   `Finset.card_le_naslund_sawin`:
   `(#ℱ : ℝ) ≤ 3 * ((n : ℝ) + 1) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n`.
   Elementary binomial lower bounds then deduce the asymptotic form
   `Finset.exists_naslund_sawin_asymptotic` and the Erdős–Szemerédi bound
   `Finset.exists_erdos_szemeredi_of_isThreeSunflowerFree`.
4. **Refutation of the `2 / 2 ^ (2 / 3)` claim and concrete witnesses**:
   transporting `Finset.partiteTransversalFamily k 2` along `finProdFinEquiv` yields, for every
   `k ≥ 1`, a `3`-sunflower-free family `ℱ` on `Fin (2 * k)` of cardinality `2 ^ k` exceeding
   `(2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (((2 * k : ℕ) : ℝ) * (1 + ε))` for every `ε < 1 / 2`
   (including `ε = 0` and `ε = 1 / 100`), alongside concrete positive and negative witnesses on
   `Fin 2` and `Fin 4`.

## Main declarations

* `Finset.IsThreeSunflowerFree`, `Finset.isThreeSunflowerFree_def`,
  `Finset.isThreeSunflowerFree_iff`, `Finset.IsThreeSunflowerFree.mono`,
  `Finset.isThreeSunflowerFree_empty`, `Finset.isThreeSunflowerFree_singleton`,
  `Finset.isThreeSunflowerFree_iff_not_exists_sunflower`,
  `Finset.IsThreeSunflowerFree.image_map_equiv`
* `Finset.card_le_of_isThreeSunflowerFree_of_capSet_bound`,
  `Finset.card_le_of_isThreeSunflowerFree_of_capSet_bound_two_mul`,
  `Finset.card_le_of_isThreeSunflowerFree_capSet`
* `sunflowerMonomialCount`, `sunflowerMonomialCount_def`, `sunflowerMonomialCount_zero`,
  `sunflowerMonomialCount_one`, `sunflowerMonomialCount_eq_sum_choose`,
  `sunflowerMonomialCount_pow_three_le`, `sunflowerMonomialCount_le_rpow`
* `Finset.IsThreeSunflowerFree.card_le_three_mul_sunflowerMonomialCount_of_sized`,
  `Finset.card_le_naslund_sawin`, `Finset.exists_naslund_sawin_asymptotic`,
  `Finset.exists_erdos_szemeredi_of_isThreeSunflowerFree`
* `Finset.exists_isThreeSunflowerFree_gt_two_div_rpow_of_lt`,
  `Finset.exists_isThreeSunflowerFree_gt_two_div_rpow`,
  `Finset.exists_isThreeSunflowerFree_gt_two_div_rpow_slack`
* `Finset.isThreeSunflowerFree_finTwo_witness`,
  `Finset.not_isThreeSunflowerFree_finFour_witness`,
  `Finset.not_isThreeSunflowerFree_finFour_uniform_witness`

## Source correspondence

* Alon, Shpilka, and Umans (2013), *On sunflowers and matrix multiplication*,
  Comput. Complexity 22 (`Finset.card_le_of_isThreeSunflowerFree_of_capSet_bound`).
* Naslund and Sawin (2017), *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5
  (`Finset.IsThreeSunflowerFree.card_le_three_mul_sunflowerMonomialCount_of_sized`,
  `Finset.card_le_naslund_sawin`, `Finset.exists_naslund_sawin_asymptotic`).
* Erdős and Szemerédi (1978), *Combinatorial properties of systems of sets*,
  J. Comb. Theory Ser. A 24 (`Finset.exists_erdos_szemeredi_of_isThreeSunflowerFree`).
* Croot, Lev, and Pach (2024), *Past and future of the cap set problem* (`arXiv:2408.02328v1`),
  Section 4 (`Finset.card_le_of_isThreeSunflowerFree_capSet`,
  `Finset.exists_isThreeSunflowerFree_gt_two_div_rpow`).
-/

@[expose] public section

/-! ### 1. `Finset.IsThreeSunflowerFree` and Bridge to `PaperLib.Sunflower.IsSunflower` -/

namespace Finset

section Basic

variable {α : Type*} [DecidableEq α]

/-- A finite family `ℱ : Finset (Finset α)` is *`3`-sunflower-free* if it contains no three
pairwise distinct members `A, B, C ∈ ℱ` whose pairwise intersections all coincide. -/
def IsThreeSunflowerFree (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ,
    A ≠ B → B ≠ C → A ≠ C → A ∩ B = A ∩ C → A ∩ B = B ∩ C → False

/-- Definitional equality unfolding `Finset.IsThreeSunflowerFree`. -/
theorem isThreeSunflowerFree_def (ℱ : Finset (Finset α)) :
    ℱ.IsThreeSunflowerFree =
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ,
        A ≠ B → B ≠ C → A ≠ C → A ∩ B = A ∩ C → A ∩ B = B ∩ C → False) :=
  rfl

/-- Elementwise characterization of `Finset.IsThreeSunflowerFree`. -/
@[simp, grind =]
theorem isThreeSunflowerFree_iff (ℱ : Finset (Finset α)) :
    ℱ.IsThreeSunflowerFree ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ,
        A ≠ B → B ≠ C → A ≠ C → A ∩ B = A ∩ C → A ∩ B = B ∩ C → False :=
  Iff.rfl

/-- Being `3`-sunflower-free is downward closed under inclusion of families. -/
@[gcongr]
theorem IsThreeSunflowerFree.mono {ℱ 𝒢 : Finset (Finset α)} (h𝒢ℱ : 𝒢 ⊆ ℱ)
    (hℱ : ℱ.IsThreeSunflowerFree) : 𝒢.IsThreeSunflowerFree :=
  fun A hA B hB C hC hAB hBC hAC h1 h2 ↦
    hℱ A (h𝒢ℱ hA) B (h𝒢ℱ hB) C (h𝒢ℱ hC) hAB hBC hAC h1 h2

/-- The empty family is `3`-sunflower-free. -/
theorem isThreeSunflowerFree_empty : (∅ : Finset (Finset α)).IsThreeSunflowerFree :=
  fun _ hA ↦ absurd hA (notMem_empty _)

/-- Every singleton family is `3`-sunflower-free. -/
theorem isThreeSunflowerFree_singleton (A : Finset α) :
    ({A} : Finset (Finset α)).IsThreeSunflowerFree := by
  intro X hX Y hY Z _ hXY
  rw [mem_singleton] at hX hY
  exact absurd (hX.trans hY.symm) hXY

/-- A finite family `ℱ` is `3`-sunflower-free if and only if it contains no `3`-element
subfamily that is a sunflower in the sense of `PaperLib.Sunflower.IsSunflower`. -/
theorem isThreeSunflowerFree_iff_not_exists_sunflower (ℱ : Finset (Finset α)) :
    ℱ.IsThreeSunflowerFree ↔
      ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = 3 ∧ PaperLib.Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  constructor
  · rintro hℱ ⟨𝒮, h𝒮ℱ, hcard, hsun⟩
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hcard
    obtain ⟨core, hcore⟩ := PaperLib.Sunflower.isSunflower_iff.mp hsun
    have hA : A ∈ ℱ := h𝒮ℱ (mem_insert_self A _)
    have hB : B ∈ ℱ := h𝒮ℱ (mem_insert_of_mem (mem_insert_self B _))
    have hC : C ∈ ℱ := h𝒮ℱ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self C)))
    have hcAB : A ∩ B = core := hcore (by simp) (by simp) hAB
    have hcAC : A ∩ C = core := hcore (by simp) (by simp) hAC
    have hcBC : B ∩ C = core := hcore (by simp) (by simp) hBC
    exact hℱ A hA B hB C hC hAB hBC hAC (hcAB.trans hcAC.symm) (hcAB.trans hcBC.symm)
  · intro hno A hA B hB C hC hAB hBC hAC h1 h2
    refine hno ⟨{A, B, C}, ?_, ?_, ?_⟩
    · intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa only [mem_singleton] using hBC
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hAB, hAC⟩
    · refine PaperLib.Sunflower.isSunflower_iff.mpr ⟨A ∩ B, fun X hX Y hY hXY ↦ ?_⟩
      simp only [mem_coe, mem_insert, mem_singleton] at hX hY
      change X ∩ Y = A ∩ B
      rcases hX with hXA | hXB | hXC <;> rcases hY with hYA | hYB | hYC
      · exact absurd (hXA.trans hYA.symm) hXY
      · rw [hXA, hYB]
      · rw [hXA, hYC, ← h1]
      · rw [hXB, hYA, inter_comm]
      · exact absurd (hXB.trans hYB.symm) hXY
      · rw [hXB, hYC, ← h2]
      · rw [hXC, hYA, inter_comm, ← h1]
      · rw [hXC, hYB, inter_comm, ← h2]
      · exact absurd (hXC.trans hYC.symm) hXY

/-- Transporting a `3`-sunflower-free family along an equivalence `e : α ≃ β` preserves
`3`-sunflower-freeness. -/
theorem IsThreeSunflowerFree.image_map_equiv {β : Type*} [DecidableEq β]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsThreeSunflowerFree) (e : α ≃ β) :
    (ℱ.image (Finset.map e.toEmbedding)).IsThreeSunflowerFree := by
  intro A' hA' B' hB' C' hC' hAB' hBC' hAC' h1' h2'
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hC'
  have hinj : Function.Injective (Finset.map e.toEmbedding) := map_injective e.toEmbedding
  have hAB : A ≠ B := fun h ↦ hAB' (congrArg _ h)
  have hBC : B ≠ C := fun h ↦ hBC' (congrArg _ h)
  have hAC : A ≠ C := fun h ↦ hAC' (congrArg _ h)
  have hinter : ∀ X Y : Finset α,
      X.map e.toEmbedding ∩ Y.map e.toEmbedding = (X ∩ Y).map e.toEmbedding := by
    intro X Y
    ext b
    simp only [mem_inter, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, haeq⟩⟩
      have heq : a₂ = a₁ := e.injective haeq
      exact ⟨a₂, ⟨heq ▸ ha₁, ha₂⟩, haeq⟩
    · rintro ⟨a, ⟨haX, haY⟩, rfl⟩
      exact ⟨⟨a, haX, rfl⟩, ⟨a, haY, rfl⟩⟩
  rw [hinter A B, hinter A C] at h1'
  rw [hinter A B, hinter B C] at h2'
  exact hℱ A hA B hB C hC hAB hBC hAC (hinj h1') (hinj h2')

end Basic

end Finset

/-! ### 2. Alon–Shpilka–Umans Cap-Set Reduction -/

section AlonShpilkaUmans

private lemma zmod3_add_add_eq_zero_of_eq_left :
    ∀ a c : ZMod 3, a + a + c = 0 → a = c := by
  decide

private lemma zmod3_triple_eq_of_eq₁₂ {d : ℕ} {x y z : Fin d → ZMod 3}
    (h : x + y + z = 0) (hxy : x = y) : x = y ∧ y = z := by
  subst hxy
  exact ⟨rfl, funext fun t ↦ zmod3_add_add_eq_zero_of_eq_left (x t) (z t) (congrFun h t)⟩

private lemma zmod3_triple_eq_of_eq₂₃ {d : ℕ} {x y z : Fin d → ZMod 3}
    (h : x + y + z = 0) (hyz : y = z) : x = y ∧ y = z := by
  subst hyz
  have h' : y + y + x = 0 := by simpa [add_assoc, add_comm, add_left_comm] using h
  have hyx : y = x := funext fun t ↦ zmod3_add_add_eq_zero_of_eq_left (y t) (x t) (congrFun h' t)
  exact ⟨hyx.symm, rfl⟩

private lemma zmod3_triple_eq_of_eq₁₃ {d : ℕ} {x y z : Fin d → ZMod 3}
    (h : x + y + z = 0) (hxz : x = z) : x = y ∧ y = z := by
  subst hxz
  have h' : x + x + y = 0 := by simpa [add_assoc, add_comm, add_left_comm] using h
  have hxy : x = y := funext fun t ↦ zmod3_add_add_eq_zero_of_eq_left (x t) (y t) (congrFun h' t)
  exact ⟨hxy, hxy.symm⟩

private def pairCode (b0 b1 : Bool) : ZMod 3 :=
  if b0 then 1 else if b1 then 2 else 0

private lemma pairCode_inj {a0 a1 b0 b1 : Bool}
    (ha : ¬ (a0 && a1)) (hb : ¬ (b0 && b1)) (h : pairCode a0 a1 = pairCode b0 b1) :
    a0 = b0 ∧ a1 = b1 := by
  revert a0 a1 b0 b1 ha hb h
  decide

private lemma pairCode_sum_zero_inter {a0 a1 b0 b1 c0 c1 : Bool}
    (ha : ¬ (a0 && a1)) (hb : ¬ (b0 && b1)) (hc : ¬ (c0 && c1))
    (hsum : pairCode a0 a1 + pairCode b0 b1 + pairCode c0 c1 = 0) :
    (a0 && b0) = (a0 && c0) ∧ (a0 && b0) = (b0 && c0) ∧
      (a1 && b1) = (a1 && c1) ∧ (a1 && b1) = (b1 && c1) := by
  revert a0 a1 b0 b1 c0 c1 ha hb hc hsum
  decide

private lemma card_le_of_isThreeSunflowerFree_prod_finTwo {m : ℕ} {C c : ℝ}
    (hcap : ∀ k ≤ m, ∀ A : Finset (Fin k → ZMod 3),
      A.IsCapSet → (A.card : ℝ) ≤ C * c ^ k)
    {ℱ : Finset (Finset (Fin m × Fin 2))} (hℱ : ℱ.IsThreeSunflowerFree) :
    (ℱ.card : ℝ) ≤ C * (1 + c) ^ m := by
  classical
  let fullPairs : Finset (Fin m × Fin 2) → Finset (Fin m) :=
    fun S ↦ Finset.univ.filter fun j : Fin m ↦ (j, 0) ∈ S ∧ (j, 1) ∈ S
  let encodePair : Finset (Fin m × Fin 2) → Fin m → ZMod 3 :=
    fun S j ↦ pairCode (decide ((j, 0) ∈ S)) (decide ((j, 1) ∈ S))
  have hfiber_le : ∀ J : Finset (Fin m),
      ((ℱ.filter fun S ↦ fullPairs S = J).card : ℝ) ≤ C * c ^ (m - J.card) := by
    intro J
    let ℱJ := ℱ.filter fun S ↦ fullPairs S = J
    let K : Finset (Fin m) := Finset.univ \ J
    have hK_card : K.card = m - J.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
    let eK : Fin (m - J.card) ≃ {j : Fin m // j ∈ K} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hK_card])).symm
    let encode : Finset (Fin m × Fin 2) → Fin (m - J.card) → ZMod 3 :=
      fun S t ↦ encodePair S (eK t).1
    have hmem_full : ∀ S ∈ ℱJ, ∀ j ∈ J, (j, 0) ∈ S ∧ (j, 1) ∈ S := by
      intro S hS j hj
      have hj' : j ∈ fullPairs S := by rwa [(Finset.mem_filter.mp hS).2]
      exact (Finset.mem_filter.mp hj').2
    have hnot_both : ∀ S ∈ ℱJ, ∀ j ∈ K, ¬ ((j, 0) ∈ S ∧ (j, 1) ∈ S) := by
      intro S hS j hjK hboth
      have hj_full : j ∈ fullPairs S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hboth⟩
      rw [(Finset.mem_filter.mp hS).2] at hj_full
      exact (Finset.mem_sdiff.mp hjK).2 hj_full
    have hnot_both_bool : ∀ S ∈ ℱJ, ∀ j ∈ K,
        ¬ (decide ((j, 0) ∈ S) && decide ((j, 1) ∈ S)) := fun S hS j hjK ↦ by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hnot_both S hS j hjK
    have hinj : Set.InjOn encode ℱJ := by
      intro S₁ hS₁ S₂ hS₂ hEq
      ext ⟨j, b⟩
      by_cases hj : j ∈ J
      · have hm₁ := hmem_full S₁ hS₁ j hj
        have hm₂ := hmem_full S₂ hS₂ j hj
        fin_cases b <;> simp [hm₁, hm₂]
      · have hjK : j ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        let t : Fin (m - J.card) := eK.symm ⟨j, hjK⟩
        have ht : (eK t).1 = j := congrArg Subtype.val (eK.apply_symm_apply ⟨j, hjK⟩)
        have heq_j : encodePair S₁ j = encodePair S₂ j := by
          simpa [encode, ht] using congrFun hEq t
        obtain ⟨h0, h1⟩ :=
          pairCode_inj (hnot_both_bool S₁ hS₁ j hjK) (hnot_both_bool S₂ hS₂ j hjK) heq_j
        fin_cases b
        · simpa using congrArg (· = true) h0
        · simpa using congrArg (· = true) h1
    have hcapA : (ℱJ.image encode).IsCapSet := by
      rw [Finset.isCapSet_iff]
      intro x hx y hy z hz hxyz
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hz
      by_cases hAB : A = B
      · exact zmod3_triple_eq_of_eq₁₂ hxyz (congrArg encode hAB)
      · by_cases hBC : B = C'
        · exact zmod3_triple_eq_of_eq₂₃ hxyz (congrArg encode hBC)
        · by_cases hAC : A = C'
          · exact zmod3_triple_eq_of_eq₁₃ hxyz (congrArg encode hAC)
          · exfalso
            have hcoord_inter : ∀ j : Fin m, ∀ b : Fin 2,
                ((j, b) ∈ A ∩ B ↔ (j, b) ∈ A ∩ C') ∧
                  ((j, b) ∈ A ∩ B ↔ (j, b) ∈ B ∩ C') := by
              intro j b
              by_cases hj : j ∈ J
              · have hmA := hmem_full A hA j hj
                have hmB := hmem_full B hB j hj
                have hmC := hmem_full C' hC' j hj
                fin_cases b <;> simp [hmA, hmB, hmC]
              · have hjK : j ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
                let t : Fin (m - J.card) := eK.symm ⟨j, hjK⟩
                have ht : (eK t).1 = j := congrArg Subtype.val (eK.apply_symm_apply ⟨j, hjK⟩)
                have hsumj : encodePair A j + encodePair B j + encodePair C' j = 0 := by
                  simpa [encode, ht] using congrFun hxyz t
                obtain ⟨h01, h02, h11, h12⟩ := pairCode_sum_zero_inter
                  (hnot_both_bool A hA j hjK) (hnot_both_bool B hB j hjK)
                  (hnot_both_bool C' hC' j hjK) hsumj
                fin_cases b
                · exact ⟨by simpa [Finset.mem_inter, Bool.and_eq_true, decide_eq_true_eq] using
                      congrArg (· = true) h01,
                    by simpa [Finset.mem_inter, Bool.and_eq_true, decide_eq_true_eq] using
                      congrArg (· = true) h02⟩
                · exact ⟨by simpa [Finset.mem_inter, Bool.and_eq_true, decide_eq_true_eq] using
                      congrArg (· = true) h11,
                    by simpa [Finset.mem_inter, Bool.and_eq_true, decide_eq_true_eq] using
                      congrArg (· = true) h12⟩
            have h1 : A ∩ B = A ∩ C' := by
              ext ⟨j, b⟩; exact (hcoord_inter j b).1
            have h2 : A ∩ B = B ∩ C' := by
              ext ⟨j, b⟩; exact (hcoord_inter j b).2
            exact hℱ A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
              C' (Finset.mem_filter.mp hC').1 hAB hBC hAC h1 h2
    have hcard_eq : ℱJ.card = (ℱJ.image encode).card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    exact hcap (m - J.card) (Nat.sub_le m J.card) (ℱJ.image encode) hcapA
  have hpart : ℱ.card = ∑ J : Finset (Fin m), (ℱ.filter fun S ↦ fullPairs S = J).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hsum_le : (ℱ.card : ℝ) ≤ ∑ J : Finset (Fin m), C * c ^ (m - J.card) := by
    rw [hpart, Nat.cast_sum]
    exact Finset.sum_le_sum fun J _ ↦ hfiber_le J
  have hsdiff_self : ∀ X : Finset (Fin m), Finset.univ \ (Finset.univ \ X) = X := fun X ↦ by
    ext i
    simp
  have hbinom : ∑ J : Finset (Fin m), c ^ (m - J.card) = (1 + c) ^ m := by
    have hbij : ∑ J : Finset (Fin m), c ^ (m - J.card) =
        ∑ K ∈ (Finset.univ : Finset (Fin m)).powerset, c ^ K.card := by
      refine Finset.sum_bij (fun J _ ↦ Finset.univ \ J)
        (fun J _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun J₁ _ J₂ _ h ↦ by simpa [hsdiff_self] using congrArg (Finset.univ \ ·) h)
        (fun K _ ↦ ⟨Finset.univ \ K, Finset.mem_univ _, hsdiff_self K⟩)
        (fun J _ ↦ by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
            Fintype.card_fin])
    rw [hbij]
    have hprod := Finset.prod_one_add (f := fun _ : Fin m ↦ c) Finset.univ
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod.symm
  calc (ℱ.card : ℝ)
      ≤ ∑ J : Finset (Fin m), C * c ^ (m - J.card) := hsum_le
    _ = C * ∑ J : Finset (Fin m), c ^ (m - J.card) := (Finset.mul_sum _ _ _).symm
    _ = C * (1 + c) ^ m := by rw [hbinom]

private lemma card_le_of_isThreeSunflowerFree_two_mul {m : ℕ} {C c : ℝ}
    (hcap : ∀ k ≤ m, ∀ A : Finset (Fin k → ZMod 3),
      A.IsCapSet → (A.card : ℝ) ≤ C * c ^ k)
    {ℱ : Finset (Finset (Fin (2 * m)))} (hℱ : ℱ.IsThreeSunflowerFree) :
    (ℱ.card : ℝ) ≤ C * (1 + c) ^ m := by
  let e : Fin (2 * m) ≃ Fin m × Fin 2 :=
    (finProdFinEquiv.trans (finCongr (mul_comm m 2))).symm
  let ℱ' : Finset (Finset (Fin m × Fin 2)) := ℱ.image (Finset.map e.toEmbedding)
  have hcard : ℱ.card = ℱ'.card :=
    (Finset.card_image_of_injective ℱ (Finset.map_injective e.toEmbedding)).symm
  rw [hcard]
  exact card_le_of_isThreeSunflowerFree_prod_finTwo hcap (hℱ.image_map_equiv e)

private lemma card_le_of_isThreeSunflowerFree_last_flag {m : ℕ} {C c : ℝ}
    (hcap : ∀ k ≤ m, ∀ A : Finset (Fin k → ZMod 3),
      A.IsCapSet → (A.card : ℝ) ≤ C * c ^ k)
    {ℱ : Finset (Finset (Fin (2 * m + 1)))} (hℱ : ℱ.IsThreeSunflowerFree) (flag : Bool) :
    ((ℱ.filter fun S ↦ decide (Fin.last (2 * m) ∈ S) = flag).card : ℝ) ≤
      C * (1 + c) ^ m := by
  classical
  let last : Fin (2 * m + 1) := Fin.last (2 * m)
  let ℱf := ℱ.filter fun S ↦ decide (last ∈ S) = flag
  let proj : Finset (Fin (2 * m + 1)) → Finset (Fin (2 * m)) :=
    fun S ↦ Finset.univ.filter fun i : Fin (2 * m) ↦ i.castSucc ∈ S
  have hinj : Set.InjOn proj ℱf := by
    intro A hA B hB hEq
    have hfl : decide (last ∈ A) = decide (last ∈ B) :=
      (Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm
    ext x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [decide_eq_decide] at hfl
      exact hfl
    · simpa [proj] using Finset.ext_iff.mp hEq i
  have hfree : (ℱf.image proj).IsThreeSunflowerFree := by
    intro A' hA' B' hB' C' hC' hAB' hBC' hAC' h1' h2'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨C', hC'', rfl⟩ := Finset.mem_image.mp hC'
    have hAB : A ≠ B := fun h ↦ hAB' (congrArg proj h)
    have hBC : B ≠ C' := fun h ↦ hBC' (congrArg proj h)
    have hAC : A ≠ C' := fun h ↦ hAC' (congrArg proj h)
    have hflA : decide (last ∈ A) = flag := (Finset.mem_filter.mp hA).2
    have hflB : decide (last ∈ B) = flag := (Finset.mem_filter.mp hB).2
    have hflC : decide (last ∈ C') = flag := (Finset.mem_filter.mp hC'').2
    have hAB_last : last ∈ A ↔ last ∈ B := by
      rw [← decide_eq_decide]; exact hflA.trans hflB.symm
    have hAC_last : last ∈ A ↔ last ∈ C' := by
      rw [← decide_eq_decide]; exact hflA.trans hflC.symm
    have h1 : A ∩ B = A ∩ C' := by
      ext x
      refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · simp only [Finset.mem_inter]
        tauto
      · simpa [proj] using Finset.ext_iff.mp h1' i
    have h2 : A ∩ B = B ∩ C' := by
      ext x
      refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · simp only [Finset.mem_inter]
        tauto
      · simpa [proj] using Finset.ext_iff.mp h2' i
    exact hℱ A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
      C' (Finset.mem_filter.mp hC'').1 hAB hBC hAC h1 h2
  rw [← Finset.card_image_of_injOn hinj]
  exact card_le_of_isThreeSunflowerFree_two_mul hcap hfree

namespace Finset

/-- **Alon–Shpilka–Umans Cap-Set Reduction**: if every cap set `A ⊆ Fin k → ZMod 3` with
`k ≤ n / 2` satisfies `(#A : ℝ) ≤ C * c ^ k` (`0 ≤ C`, `0 ≤ c`), then every `3`-sunflower-free
family `ℱ` on `Fin n` satisfies
`(#ℱ : ℝ) ≤ (if Even n then C else 2 * C) * (1 + c) ^ ((n : ℝ) / 2)`. -/
theorem card_le_of_isThreeSunflowerFree_of_capSet_bound {n : ℕ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hcap : ∀ k ≤ n / 2, ∀ A : Finset (Fin k → ZMod 3),
      A.IsCapSet → (A.card : ℝ) ≤ C * c ^ k)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsThreeSunflowerFree) :
    (ℱ.card : ℝ) ≤ (if Even n then C else 2 * C) * (1 + c) ^ ((n : ℝ) / 2) := by
  classical
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have heven : Even (2 * m) := ⟨m, two_mul m⟩
    have hpow : (1 + c) ^ (((2 * m : ℕ) : ℝ) / 2) = (1 + c) ^ m := by
      have hhalf : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      rw [hhalf, Real.rpow_natCast]
    simp only [heven, ↓reduceIte, hpow]
    exact card_le_of_isThreeSunflowerFree_two_mul (fun k hk ↦ hcap k (by omega)) hℱ
  · have hnot : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    simp only [hnot, ↓reduceIte]
    have hcap_m : ∀ k ≤ m, ∀ A : Finset (Fin k → ZMod 3),
        A.IsCapSet → (A.card : ℝ) ≤ C * c ^ k := fun k hk ↦ hcap k (by omega)
    have hle_t := card_le_of_isThreeSunflowerFree_last_flag hcap_m hℱ true
    have hle_f := card_le_of_isThreeSunflowerFree_last_flag hcap_m hℱ false
    have hsplit : ℱ.card =
        (ℱ.filter fun S ↦ decide (Fin.last (2 * m) ∈ S) = true).card +
          (ℱ.filter fun S ↦ decide (Fin.last (2 * m) ∈ S) = false).card := by
      simpa only [Bool.not_eq_true] using (Finset.card_filter_add_card_filter_not
        (s := ℱ) (fun S ↦ decide (Fin.last (2 * m) ∈ S) = true)).symm
    have hpow_le : (1 + c) ^ m ≤ (1 + c) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast
      linarith
    calc (ℱ.card : ℝ)
        = ((ℱ.filter fun S ↦ decide (Fin.last (2 * m) ∈ S) = true).card : ℝ) +
            ((ℱ.filter fun S ↦ decide (Fin.last (2 * m) ∈ S) = false).card : ℝ) := by
          rw [hsplit, Nat.cast_add]
      _ ≤ C * (1 + c) ^ m + C * (1 + c) ^ m := add_le_add hle_t hle_f
      _ = 2 * C * (1 + c) ^ m := by ring
      _ ≤ 2 * C * (1 + c) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith)

/-- Uniform-prefactor corollary of `Finset.card_le_of_isThreeSunflowerFree_of_capSet_bound`
with prefactor `2 * C`. -/
theorem card_le_of_isThreeSunflowerFree_of_capSet_bound_two_mul {n : ℕ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hcap : ∀ k ≤ n / 2, ∀ A : Finset (Fin k → ZMod 3),
      A.IsCapSet → (A.card : ℝ) ≤ C * c ^ k)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsThreeSunflowerFree) :
    (ℱ.card : ℝ) ≤ 2 * C * (1 + c) ^ ((n : ℝ) / 2) := by
  refine (card_le_of_isThreeSunflowerFree_of_capSet_bound hC hc hcap hℱ).trans ?_
  have hpre : (if Even n then C else 2 * C) ≤ 2 * C := by split_ifs <;> linarith
  exact mul_le_mul_of_nonneg_right hpre (Real.rpow_nonneg (by linarith) _)

/-- Unconditional Alon–Shpilka–Umans upper bound obtained by plugging the Ellenberg–Gijswijt
cap-set bound (`Finset.IsCapSet.card_le_three_mul_capSetMonomialCount` and
`capSetMonomialCount_pow_three_le`) into
`Finset.card_le_of_isThreeSunflowerFree_of_capSet_bound`. -/
theorem card_le_of_isThreeSunflowerFree_capSet {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsThreeSunflowerFree) :
    (ℱ.card : ℝ) ≤
      (if Even n then (3 : ℝ) else 6) *
        (1 + (117649 / 5625 : ℝ) ^ (1 / 3 : ℝ)) ^ ((n : ℝ) / 2) := by
  let c : ℝ := (117649 / 5625 : ℝ) ^ (1 / 3 : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hc3 : c ^ 3 = 117649 / 5625 := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcap : ∀ k ≤ n / 2, ∀ A : Finset (Fin k → ZMod 3),
      A.IsCapSet → (A.card : ℝ) ≤ 3 * c ^ k := by
    intro k _ A hA
    have h1 : (A.card : ℝ) ≤ 3 * (capSetMonomialCount k : ℝ) := by
      exact_mod_cast hA.card_le_three_mul_capSetMonomialCount
    have h2 : (capSetMonomialCount k : ℝ) ^ 3 ≤ (c ^ k) ^ 3 := by
      have hq : (((capSetMonomialCount k : ℚ) ^ 3 : ℚ) : ℝ) ≤
          (((117649 / 5625 : ℚ) ^ k : ℚ) : ℝ) :=
        Rat.cast_le.mpr (capSetMonomialCount_pow_three_le k)
      have hcast : (capSetMonomialCount k : ℝ) ^ 3 ≤ (117649 / 5625 : ℝ) ^ k := by
        simpa only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using hq
      rwa [← hc3, ← pow_mul, mul_comm 3 k, pow_mul] at hcast
    have h3 : (capSetMonomialCount k : ℝ) ≤ c ^ k :=
      le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h2
    linarith
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
    card_le_of_isThreeSunflowerFree_of_capSet_bound (by positivity : (0 : ℝ) ≤ 3) hc_nonneg hcap hℱ

end Finset

end AlonShpilkaUmans

/-! ### 3. Naslund–Sawin Direct Slice-Rank Bound over `ℚ` and Erdős–Szemerédi Corollary -/

section NaslundSawin

/-- Number of binary monomials in `n` variables of total degree at most `n / 3`. -/
def sunflowerMonomialCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun α : Fin n → Fin 2 ↦ (∑ i : Fin n, (α i : ℕ)) ≤ n / 3).card

/-- Definitional equality unfolding `sunflowerMonomialCount`. -/
theorem sunflowerMonomialCount_def (n : ℕ) :
    sunflowerMonomialCount n =
      (Finset.univ.filter fun α : Fin n → Fin 2 ↦ (∑ i : Fin n, (α i : ℕ)) ≤ n / 3).card :=
  rfl

@[simp]
theorem sunflowerMonomialCount_zero : sunflowerMonomialCount 0 = 1 := by
  decide

@[simp]
theorem sunflowerMonomialCount_one : sunflowerMonomialCount 1 = 1 := by
  decide

/-- Binomial-sum formula for `sunflowerMonomialCount n`. -/
theorem sunflowerMonomialCount_eq_sum_choose (n : ℕ) :
    sunflowerMonomialCount n = ∑ j ∈ Finset.range (n / 3 + 1), n.choose j := by
  classical
  let e : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun α ↦ Finset.univ.filter fun i : Fin n ↦ α i = 1
      invFun := fun S i ↦ if i ∈ S then 1 else 0
      left_inv := fun α ↦ by
        ext i
        have hi := (α i).2
        by_cases h : α i = 1 <;> simp [h]
        omega
      right_inv := fun S ↦ by
        ext i
        by_cases h : i ∈ S <;> simp [h] }
  have hdeg : ∀ α : Fin n → Fin 2, (∑ i : Fin n, (α i : ℕ)) = (e α).card := by
    intro α
    have hterm : ∀ i : Fin n, (α i : ℕ) = if α i = 1 then 1 else 0 := by
      intro i
      have hi := (α i).2
      rcases (by omega : (α i : ℕ) = 0 ∨ (α i : ℕ) = 1) with h0 | h1
      · have hne : α i ≠ 1 := fun he ↦ by simp [he] at h0
        simp [h0, hne]
      · have heq : α i = 1 := Fin.ext h1
        simp [heq]
    simp_rw [hterm]
    rw [← Finset.card_filter]
    rfl
  have hbij : sunflowerMonomialCount n =
      (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ n / 3).card := by
    rw [sunflowerMonomialCount_def]
    refine Finset.card_bij (fun α _ ↦ e α)
      (fun α hα ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdeg α ▸ (Finset.mem_filter.mp hα).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun S hS ↦ ⟨e.symm S, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hdeg (e.symm S)] using (Finset.mem_filter.mp hS).2⟩,
        e.apply_symm_apply S⟩)
  have hbi : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ n / 3) =
      (Finset.range (n / 3 + 1)).biUnion
        (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨j, hj, heq⟩ ↦ heq ▸ hj⟩
  rw [hbij, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSi hSj
    exact hij (hSi.symm.trans hSj)

/-- Rational Chernoff bound at `q = 1 / 2`:
`(sunflowerMonomialCount n : ℚ) ^ 3 ≤ (27 / 4 : ℚ) ^ n`. -/
theorem sunflowerMonomialCount_pow_three_le (n : ℕ) :
    (sunflowerMonomialCount n : ℚ) ^ 3 ≤ (27 / 4 : ℚ) ^ n := by
  let q : ℚ := 1 / 2
  have hq_pos : (0 : ℚ) < q := by norm_num [q]
  have hq_le : q ≤ 1 := by norm_num [q]
  let Mlow : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun α : Fin n → Fin 2 ↦ (∑ i : Fin n, (α i : ℕ)) ≤ n / 3
  have hsum_all : ∑ α : Fin n → Fin 2, q ^ (∑ i : Fin n, (α i : ℕ)) = (3 / 2 : ℚ) ^ n := by
    have h1 : ∀ α : Fin n → Fin 2,
        q ^ (∑ i : Fin n, (α i : ℕ)) = ∏ i : Fin n, q ^ (α i : ℕ) :=
      fun α ↦ (Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (α i : ℕ)) q).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin 2) ↦ q ^ (a : ℕ))]
    have hcoord : ∑ a : Fin 2, q ^ (a : ℕ) = 3 / 2 := by
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, q]
      norm_num
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_low : (sunflowerMonomialCount n : ℚ) ^ 3 * q ^ n ≤ ((3 / 2 : ℚ) ^ n) ^ 3 := by
    have hmul : (sunflowerMonomialCount n : ℚ) ^ 3 * q ^ n =
        ∑ α ∈ Mlow, ∑ β ∈ Mlow, ∑ γ ∈ Mlow, q ^ n := by
      simp [Mlow, sunflowerMonomialCount_def, pow_three, mul_assoc]
    rw [hmul, ← hsum_all]
    have hrhs : (∑ α : Fin n → Fin 2, q ^ (∑ i : Fin n, (α i : ℕ))) ^ 3 =
        ∑ α : Fin n → Fin 2, ∑ β : Fin n → Fin 2, ∑ γ : Fin n → Fin 2,
          q ^ (∑ i : Fin n, (α i : ℕ)) * q ^ (∑ i : Fin n, (β i : ℕ)) *
            q ^ (∑ i : Fin n, (γ i : ℕ)) := by
      simp_rw [pow_three, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hrhs]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        by positivity)).trans' ?_
    refine Finset.sum_le_sum fun α hα ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun β hβ ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
        (fun _ _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hα_le := (Finset.mem_filter.mp hα).2
    have hβ_le := (Finset.mem_filter.mp hβ).2
    have hγ_le := (Finset.mem_filter.mp hγ).2
    have htot : (∑ i : Fin n, (α i : ℕ)) + (∑ i : Fin n, (β i : ℕ)) +
        (∑ i : Fin n, (γ i : ℕ)) ≤ n := by omega
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hq_pos.le hq_le htot
  have hrhs_eq : ((3 / 2 : ℚ) ^ n) ^ 3 = (27 / 4 : ℚ) ^ n * q ^ n := by
    rw [← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]
    norm_num [q]
  rw [hrhs_eq] at hsum_low
  exact le_of_mul_le_mul_right hsum_low (by positivity)

/-- Real exponential upper bound on `sunflowerMonomialCount n`. -/
theorem sunflowerMonomialCount_le_rpow (n : ℕ) :
    (sunflowerMonomialCount n : ℝ) ≤ (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  have hcast : (sunflowerMonomialCount n : ℝ) ^ 3 ≤ (27 / 4 : ℝ) ^ n := by
    have hq : (((sunflowerMonomialCount n : ℚ) ^ 3 : ℚ) : ℝ) ≤
        (((27 / 4 : ℚ) ^ n : ℚ) : ℝ) :=
      Rat.cast_le.mpr (sunflowerMonomialCount_pow_three_le n)
    simpa only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using hq
  have hcube : (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 27 / 4 := by
    rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrhs : ((3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n) ^ 3 = (27 / 4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm n 3, pow_mul, hcube]
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
  rwa [hrhs]

private def sfTerm (a b c : ℚ) : Fin 4 → ℚ
  | 0 => 2
  | 1 => -a
  | 2 => -b
  | 3 => -c

private def sfDeg₁ : Fin 4 → Fin 2
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0

private def sfDeg₂ : Fin 4 → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0

private def sfDeg₃ : Fin 4 → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1

private def sfCoeff4 : Fin 4 → ℚ
  | 0 => 2 | 1 => -1 | 2 => -1 | 3 => -1

private lemma sfDeg_sum_le (s : Fin 4) :
    (sfDeg₁ s : ℕ) + (sfDeg₂ s : ℕ) + (sfDeg₃ s : ℕ) ≤ 1 := by
  fin_cases s <;> decide

private lemma sfTerm_eq (s : Fin 4) (a b c : ℚ) :
    sfTerm a b c s =
      sfCoeff4 s * a ^ (sfDeg₁ s : ℕ) * b ^ (sfDeg₂ s : ℕ) * c ^ (sfDeg₃ s : ℕ) := by
  fin_cases s <;> simp [sfTerm, sfCoeff4, sfDeg₁, sfDeg₂, sfDeg₃]

private lemma two_sub_add_eq_sum_fin4 (a b c : ℚ) :
    2 - a - b - c = ∑ s : Fin 4, sfTerm a b c s := by
  simp only [Fin.sum_univ_four, sfTerm]
  ring

private lemma sunflowerTensor_hasSliceRankLe {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    HasSliceRankLe
      (fun A B C : {S : Finset (Fin n) // S ∈ ℱ} ↦
        ∏ i : Fin n,
          ((2 : ℚ) - (if i ∈ A.1 then 1 else 0) -
            (if i ∈ B.1 then 1 else 0) - (if i ∈ C.1 then 1 else 0)))
      (3 * sunflowerMonomialCount n) := by
  classical
  let I := {S : Finset (Fin n) // S ∈ ℱ}
  let proj₁ : (Fin n → Fin 4) → Fin n → Fin 2 := fun φ i ↦ sfDeg₁ (φ i)
  let proj₂ : (Fin n → Fin 4) → Fin n → Fin 2 := fun φ i ↦ sfDeg₂ (φ i)
  let proj₃ : (Fin n → Fin 4) → Fin n → Fin 2 := fun φ i ↦ sfDeg₃ (φ i)
  let degSum : (Fin n → Fin 2) → ℕ := fun μ ↦ ∑ i : Fin n, (μ i : ℕ)
  let Ω : Finset (Fin n → Fin 4) := Finset.univ
  let Ω₁ := Ω.filter fun φ ↦ degSum (proj₁ φ) ≤ n / 3
  let Ω₂ := Ω.filter fun φ ↦ ¬ (degSum (proj₁ φ) ≤ n / 3) ∧ degSum (proj₂ φ) ≤ n / 3
  let Ω₃ := Ω.filter fun φ ↦ ¬ (degSum (proj₁ φ) ≤ n / 3) ∧ ¬ (degSum (proj₂ φ) ≤ n / 3)
  have hΩ₃_deg : ∀ φ ∈ Ω₃, degSum (proj₃ φ) ≤ n / 3 := fun φ hφ ↦ by
    have hcond := (Finset.mem_filter.mp hφ).2
    have htot : degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ) ≤ n :=
      calc degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ)
          = ∑ i : Fin n, ((sfDeg₁ (φ i) : ℕ) + (sfDeg₂ (φ i) : ℕ) + (sfDeg₃ (φ i) : ℕ)) := by
            simp only [degSum, proj₁, proj₂, proj₃, ← Finset.sum_add_distrib]
        _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ sfDeg_sum_le (φ i)
        _ = n := by simp
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext φ
    simp only [Ω₁, Ω₂, Ω₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : degSum (proj₁ φ) ≤ n / 3 <;>
      by_cases h2 : degSum (proj₂ φ) ≤ n / 3 <;> simp [h1, h2]
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun φ h1 h23 ↦ by
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hle
    · exact (Finset.mem_filter.mp h3).2.1 hle
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun φ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  let Mlow : Finset (Fin n → Fin 2) := Finset.univ.filter fun μ ↦ degSum μ ≤ n / 3
  let eM : Fin (sunflowerMonomialCount n) ≃ {μ // μ ∈ Mlow} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let mon : (Fin n → Fin 2) → I → ℚ :=
    fun μ S ↦ ∏ i : Fin n, (if i ∈ S.1 then (1 : ℚ) else 0) ^ (μ i : ℕ)
  let cProd : (Fin n → Fin 4) → ℚ := fun φ ↦ ∏ i : Fin n, sfCoeff4 (φ i)
  have hfiber : ∀ (S : Finset (Fin n → Fin 4)) (p : (Fin n → Fin 4) → Fin n → Fin 2)
      (hp : ∀ φ ∈ S, p φ ∈ Mlow) (u : I) (r : (Fin n → Fin 4) → ℚ),
      ∑ φ ∈ S, mon (p φ) u * r φ =
        ∑ a : Fin (sunflowerMonomialCount n),
          mon (eM a).1 u * ∑ φ ∈ S.filter (fun φ ↦ p φ = (eM a).1), r φ := by
    intro S p hp u r
    rw [← Finset.sum_fiberwise_of_maps_to hp, ← Finset.sum_coe_sort Mlow, ← Equiv.sum_comp eM]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
  rw [hasSliceRankLe_def]
  refine ⟨sunflowerMonomialCount n, sunflowerMonomialCount n, sunflowerMonomialCount n,
    by omega,
    (fun a A ↦ mon (eM a).1 A),
    (fun a B C ↦ ∑ φ ∈ Ω₁.filter (fun φ ↦ proj₁ φ = (eM a).1),
      cProd φ * mon (proj₂ φ) B * mon (proj₃ φ) C),
    (fun b B ↦ mon (eM b).1 B),
    (fun b A C ↦ ∑ φ ∈ Ω₂.filter (fun φ ↦ proj₂ φ = (eM b).1),
      cProd φ * mon (proj₁ φ) A * mon (proj₃ φ) C),
    (fun c C ↦ mon (eM c).1 C),
    (fun c A B ↦ ∑ φ ∈ Ω₃.filter (fun φ ↦ proj₃ φ = (eM c).1),
      cProd φ * mon (proj₁ φ) A * mon (proj₂ φ) B), ?_⟩
  intro A B C
  dsimp only
  have hT_expand :
      (∏ i : Fin n, ((2 : ℚ) - (if i ∈ A.1 then 1 else 0) -
        (if i ∈ B.1 then 1 else 0) - (if i ∈ C.1 then 1 else 0))) =
      ∑ φ ∈ Ω, cProd φ * mon (proj₁ φ) A * mon (proj₂ φ) B * mon (proj₃ φ) C := by
    simp only [two_sub_add_eq_sum_fin4, sfTerm_eq]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    simp only [cProd, mon, proj₁, proj₂, proj₃, ← Finset.prod_mul_distrib]
  rw [hT_expand, hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc]
  congr 1
  · congr 1
    · calc ∑ φ ∈ Ω₁, cProd φ * mon (proj₁ φ) A * mon (proj₂ φ) B * mon (proj₃ φ) C
          = ∑ φ ∈ Ω₁, mon (proj₁ φ) A * (cProd φ * mon (proj₂ φ) B * mon (proj₃ φ) C) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₁ proj₁
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩) A _
    · calc ∑ φ ∈ Ω₂, cProd φ * mon (proj₁ φ) A * mon (proj₂ φ) B * mon (proj₃ φ) C
          = ∑ φ ∈ Ω₂, mon (proj₂ φ) B * (cProd φ * mon (proj₁ φ) A * mon (proj₃ φ) C) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₂ proj₂
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.2⟩)
            B _
  · calc ∑ φ ∈ Ω₃, cProd φ * mon (proj₁ φ) A * mon (proj₂ φ) B * mon (proj₃ φ) C
        = ∑ φ ∈ Ω₃, mon (proj₃ φ) C * (cProd φ * mon (proj₁ φ) A * mon (proj₂ φ) B) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := hfiber Ω₃ proj₃
          (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ₃_deg φ hφ⟩) C _

namespace Finset

/-- **Naslund–Sawin Uniform Bound**: every `k`-uniform `3`-sunflower-free family `ℱ` on `Fin n`
has cardinality at most `3 * sunflowerMonomialCount n`. -/
theorem IsThreeSunflowerFree.card_le_three_mul_sunflowerMonomialCount_of_sized {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsThreeSunflowerFree)
    (hk : (ℱ : Set (Finset (Fin n))).Sized k) :
    ℱ.card ≤ 3 * sunflowerMonomialCount n := by
  classical
  let I := {S : Finset (Fin n) // S ∈ ℱ}
  let T : I → I → I → ℚ := fun A B C ↦
    ∏ i : Fin n, ((2 : ℚ) - (if i ∈ A.1 then 1 else 0) -
      (if i ∈ B.1 then 1 else 0) - (if i ∈ C.1 then 1 else 0))
  have hdiag : ∀ A : I, T A A A ≠ 0 := fun A ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by split_ifs <;> norm_num
  have hoff : ∀ A B C : I, T A B C ≠ 0 → A = B ∧ B = C := by
    intro A B C hne
    have hcoord : ∀ i : Fin n,
        ((2 : ℚ) - (if i ∈ A.1 then 1 else 0) -
          (if i ∈ B.1 then 1 else 0) - (if i ∈ C.1 then 1 else 0)) ≠ 0 :=
      fun i hi ↦ hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hmem_all : ∀ i : Fin n,
        (i ∈ A.1 ∧ i ∈ B.1 → i ∈ C.1) ∧
        (i ∈ A.1 ∧ i ∈ C.1 → i ∈ B.1) ∧
        (i ∈ B.1 ∧ i ∈ C.1 → i ∈ A.1) := by
      intro i
      have hi := hcoord i
      by_cases ha : i ∈ A.1 <;> by_cases hb : i ∈ B.1 <;> by_cases hc : i ∈ C.1
      all_goals simp only [ha, hb, hc, ↓reduceIte, sub_zero] at hi
      all_goals (first | (norm_num at hi; done) | simp [ha, hb, hc])
    have h1 : A.1 ∩ B.1 = A.1 ∩ C.1 := by
      ext i
      simp only [Finset.mem_inter]
      have hi := hmem_all i
      tauto
    have h2 : A.1 ∩ B.1 = B.1 ∩ C.1 := by
      ext i
      simp only [Finset.mem_inter]
      have hi := hmem_all i
      tauto
    have hsub_eq : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ∩ Y = X → X = Y := by
      intro X hX Y hY hXY
      have hsub : X ⊆ Y := fun i hi ↦ (Finset.mem_inter.mp (hXY ▸ hi)).2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hk hX, hk hY])
    by_cases hAB : A.1 = B.1
    · have hAC_inter : A.1 ∩ C.1 = A.1 := by rw [← h1, hAB, Finset.inter_self]
      have hAC : A.1 = C.1 := hsub_eq A.1 A.2 C.1 C.2 hAC_inter
      exact ⟨Subtype.ext hAB, Subtype.ext (hAB.symm.trans hAC)⟩
    · by_cases hBC : B.1 = C.1
      · have hAB_inter : B.1 ∩ A.1 = B.1 := by
          rw [Finset.inter_comm, h2, hBC, Finset.inter_self]
        exact absurd (hsub_eq B.1 B.2 A.1 A.2 hAB_inter).symm hAB
      · by_cases hAC : A.1 = C.1
        · have hAB_inter : A.1 ∩ B.1 = A.1 := by rw [h1, hAC, Finset.inter_self]
          exact absurd (hsub_eq A.1 A.2 B.1 B.2 hAB_inter) hAB
        · exact absurd (hℱ A.1 A.2 B.1 B.2 C.1 C.2 hAB hBC hAC h1 h2) id
  simpa only [I, Fintype.card_coe] using
    (sunflowerTensor_hasSliceRankLe ℱ).diag_card_le hdiag hoff

/-- **Naslund–Sawin Theorem**: every `3`-sunflower-free family `ℱ` on `Fin n` satisfies
`(#ℱ : ℝ) ≤ 3 * ((n : ℝ) + 1) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n`. -/
theorem card_le_naslund_sawin {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) :
    (ℱ.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  have hsum_nat : ℱ.card ≤ 3 * (n + 1) * sunflowerMonomialCount n := by
    calc ℱ.card
        = ∑ k ∈ Finset.Iic (Fintype.card (Fin n)), (ℱ.slice k).card :=
          (Finset.sum_card_slice ℱ).symm
      _ ≤ ∑ _k ∈ Finset.Iic (Fintype.card (Fin n)), 3 * sunflowerMonomialCount n :=
          Finset.sum_le_sum fun k _ ↦
            (hℱ.mono Finset.slice_subset).card_le_three_mul_sunflowerMonomialCount_of_sized
              Finset.sized_slice
      _ = 3 * (n + 1) * sunflowerMonomialCount n := by
          simp only [Finset.sum_const, Fintype.card_fin, Nat.card_Iic, smul_eq_mul]
          ring
  have hcast : (ℱ.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * (sunflowerMonomialCount n : ℝ) := by
    exact_mod_cast hsum_nat
  exact hcast.trans (mul_le_mul_of_nonneg_left (sunflowerMonomialCount_le_rpow n) (by positivity))

private lemma one_add_pow_ge_choose_two {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n := by
  have hbin : (1 + δ) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * δ ^ k := by
    rw [add_comm 1 δ, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm : (n.choose 2 : ℝ) * δ ^ 2 ≤ (1 + δ) ^ n := by
    rw [hbin]
    exact Finset.single_le_sum (f := fun k ↦ (n.choose k : ℝ) * δ ^ k)
      (fun k _ ↦ by positivity) hmem
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by simp; ring⟩
      exact Nat.mul_div_cancel' hdvd
    have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hsub : (n - 1 : ℕ) + 1 = n := by omega
      have hreal : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul]
        congr 1
        have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
        linarith
      rw [← hreal]
      exact_mod_cast h2
    linarith
  rwa [← hchoose]

private lemma linear_lt_one_add_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 3 * ((n : ℝ) + 1) < (1 + δ) ^ n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (12 / δ ^ 2)
  refine ⟨max M 3, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right M 3) hn
  have hnM : M ≤ n := le_trans (le_max_left M 3) hn
  have hnR : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
  have hn_gt : 12 / δ ^ 2 < (n : ℝ) := lt_of_lt_of_le hM hnR
  have hnδ : 12 < (n : ℝ) * δ ^ 2 := by
    rwa [div_lt_iff₀ (sq_pos_of_pos hδ)] at hn_gt
  have hn1 : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hpos_half : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hlt_quad : 3 * ((n : ℝ) + 1) < ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 := by
    calc 3 * ((n : ℝ) + 1)
        = (12 * (((n : ℝ) + 1) / 2)) / 2 := by ring
      _ < ((n : ℝ) * δ ^ 2 * (((n : ℝ) + 1) / 2)) / 2 := by gcongr
      _ ≤ ((n : ℝ) * δ ^ 2 * ((n : ℝ) - 1)) / 2 := by gcongr
      _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 := by ring
  exact hlt_quad.trans_le (one_add_pow_ge_choose_two hδ.le (by omega))

/-- **Asymptotic Naslund–Sawin Bound**: for every `ε > 0`, for all sufficiently large `n`, every
`3`-sunflower-free family `ℱ` on `Fin n` satisfies
`(#ℱ : ℝ) < (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ ((n : ℝ) * (1 + ε))`. -/
theorem exists_naslund_sawin_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℱ : Finset (Finset (Fin n)),
      ℱ.IsThreeSunflowerFree →
        (ℱ.card : ℝ) < (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ ((n : ℝ) * (1 + ε)) := by
  intro ε hε
  let B : ℝ := 3 / (2 : ℝ) ^ (2 / 3 : ℝ)
  have hB_pos : 0 < B := by positivity
  have h2lt3 : (2 : ℝ) ^ (2 / 3 : ℝ) < 3 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hB_gt_one : 1 < B := (one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ))).mpr h2lt3
  let δ : ℝ := B ^ ε - 1
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hB_gt_one hε)
  obtain ⟨N₀, _, hN₀⟩ := linear_lt_one_add_pow hδ_pos
  refine ⟨N₀, fun n hn ℱ hℱ ↦ ?_⟩
  have hns : (ℱ.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * B ^ n := card_le_naslund_sawin hℱ
  have hlin : 3 * ((n : ℝ) + 1) < (B ^ ε) ^ n := by
    simpa [δ, add_sub_cancel] using hN₀ n hn
  have hrpow_id : B ^ ((n : ℝ) * (1 + ε)) = (B ^ ε) ^ n * B ^ n := by
    have hmul : (n : ℝ) * (1 + ε) = ε * (n : ℝ) + (n : ℝ) := by ring
    rw [hmul, Real.rpow_add hB_pos, Real.rpow_mul hB_pos.le,
      Real.rpow_natCast, Real.rpow_natCast]
  calc (ℱ.card : ℝ)
      ≤ 3 * ((n : ℝ) + 1) * B ^ n := hns
    _ < (B ^ ε) ^ n * B ^ n := mul_lt_mul_of_pos_right hlin (pow_pos hB_pos n)
    _ = B ^ ((n : ℝ) * (1 + ε)) := hrpow_id.symm

/-- **Erdős–Szemerédi Corollary**: there exist `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`,
every `3`-sunflower-free family `ℱ` on `Fin n` satisfies
`(#ℱ : ℝ) < (2 : ℝ) ^ n * Real.exp (-c * Real.sqrt (n : ℝ))`. -/
theorem exists_erdos_szemeredi_of_isThreeSunflowerFree :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℱ : Finset (Finset (Fin n)),
      ℱ.IsThreeSunflowerFree → (ℱ.card : ℝ) < (2 : ℝ) ^ n * Real.exp (-c * Real.sqrt (n : ℝ)) := by
  let B : ℝ := 3 / (2 : ℝ) ^ (2 / 3 : ℝ)
  have hB2_le : B / 2 ≤ 19 / 20 := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
    have hB3 : B ^ 3 = 27 / 4 := by
      dsimp only [B]
      rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [div_pow, hB3]
    norm_num
  have hδ : 0 < (1 / 38 : ℝ) := by norm_num
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := linear_lt_one_add_pow hδ
  refine ⟨1 / 40, by norm_num, N₀, fun n hn ℱ hℱ ↦ ?_⟩
  have hns : (ℱ.card : ℝ) ≤ 3 * ((n : ℝ) + 1) * B ^ n := card_le_naslund_sawin hℱ
  have h39_38 : 3 * ((n : ℝ) + 1) < (39 / 38 : ℝ) ^ n := by
    have h := hN₀ n hn
    rwa [show (1 : ℝ) + 1 / 38 = 39 / 38 by norm_num] at h
  have h38_39 : 3 * ((n : ℝ) + 1) * (38 / 39 : ℝ) ^ n < 1 := by
    have hinv : (38 / 39 : ℝ) ^ n = ((39 / 38 : ℝ) ^ n)⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [hinv, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact h39_38
  have hexp_step : (39 / 40 : ℝ) ≤ Real.exp (-(1 / 40 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 40 : ℝ))]
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    refine (Real.sqrt_le_iff).mpr ⟨by linarith, ?_⟩
    nlinarith
  have hexp_le : (39 / 40 : ℝ) ^ n ≤ Real.exp (-(1 / 40 : ℝ) * Real.sqrt (n : ℝ)) := by
    calc (39 / 40 : ℝ) ^ n
        ≤ (Real.exp (-(1 / 40 : ℝ))) ^ n := pow_le_pow_left₀ (by norm_num) hexp_step n
      _ = Real.exp ((n : ℝ) * -(1 / 40 : ℝ)) := (Real.exp_nat_mul _ n).symm
      _ ≤ Real.exp (-(1 / 40 : ℝ) * Real.sqrt (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
  have hB2_pow : (B / 2) ^ n ≤ (38 / 39 : ℝ) ^ n * (39 / 40 : ℝ) ^ n := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    linarith
  have hBn : B ^ n = (2 : ℝ) ^ n * (B / 2) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc (ℱ.card : ℝ)
      ≤ 3 * ((n : ℝ) + 1) * B ^ n := hns
    _ = (2 : ℝ) ^ n * (3 * ((n : ℝ) + 1) * (B / 2) ^ n) := by rw [hBn]; ring
    _ ≤ (2 : ℝ) ^ n * (3 * ((n : ℝ) + 1) * ((38 / 39 : ℝ) ^ n * (39 / 40 : ℝ) ^ n)) := by
        gcongr
    _ = (2 : ℝ) ^ n * ((3 * ((n : ℝ) + 1) * (38 / 39 : ℝ) ^ n) * (39 / 40 : ℝ) ^ n) := by
        ring
    _ < (2 : ℝ) ^ n * (1 * (39 / 40 : ℝ) ^ n) := by gcongr
    _ = (2 : ℝ) ^ n * (39 / 40 : ℝ) ^ n := by rw [one_mul]
    _ ≤ (2 : ℝ) ^ n * Real.exp (-(1 / 40 : ℝ) * Real.sqrt (n : ℝ)) := by gcongr

end Finset

end NaslundSawin

/-! ### 4. Transversal Counterexamples and Concrete Witnesses -/

namespace Finset

section ErratumAndWitnesses

/-- **Transversal lower bound refuting base `2 / 2 ^ (2 / 3)` (parametric slack form)**: for
every `k ≥ 1` and `ε < 1 / 2`, transporting `Finset.partiteTransversalFamily k 2` along
`finProdFinEquiv` produces a `3`-sunflower-free family `ℱ` on `Fin (2 * k)` of cardinality `2 ^ k`
strictly exceeding `(2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (((2 * k : ℕ) : ℝ) * (1 + ε))`. -/
theorem exists_isThreeSunflowerFree_gt_two_div_rpow_of_lt {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hε : ε < 1 / 2) :
    ∃ ℱ : Finset (Finset (Fin (2 * k))),
      ℱ.IsThreeSunflowerFree ∧ #ℱ = 2 ^ k ∧
        (2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (((2 * k : ℕ) : ℝ) * (1 + ε)) < (#ℱ : ℝ) := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (mul_comm k 2))
  let ℱ₀ : Finset (Finset (Fin k × Fin 2)) := PaperLib.Finset.partiteTransversalFamily k 2
  let ℱ : Finset (Finset (Fin (2 * k))) := ℱ₀.image (Finset.map e.toEmbedding)
  have hfree₀ : ℱ₀.IsThreeSunflowerFree :=
    (isThreeSunflowerFree_iff_not_exists_sunflower ℱ₀).mpr
      (PaperLib.Finset.not_exists_sunflower_partiteTransversalFamily hk)
  have hfree : ℱ.IsThreeSunflowerFree := hfree₀.image_map_equiv e
  have hcard : #ℱ = 2 ^ k := by
    rw [card_image_of_injOn (map_injective e.toEmbedding).injOn]
    exact PaperLib.Finset.card_partiteTransversalFamily k 2
  have hbase : 2 / (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (2 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) by
      norm_num, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp_lt : (1 / 3 : ℝ) * (((2 * k : ℕ) : ℝ) * (1 + ε)) < (k : ℝ) := by
    have hk_eq : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hk_eq]
    nlinarith
  have hlt : (2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (((2 * k : ℕ) : ℝ) * (1 + ε)) < (#ℱ : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hbase,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt
  exact ⟨ℱ, hfree, hcard, hlt⟩

/-- **Transversal lower bound refuting base `2 / 2 ^ (2 / 3)` (`ε = 0`)**: for every `k ≥ 1`,
there exists a `3`-sunflower-free family `ℱ` on `Fin (2 * k)` of cardinality `2 ^ k` strictly
exceeding `(2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ ((2 * k : ℕ) : ℝ)`. -/
theorem exists_isThreeSunflowerFree_gt_two_div_rpow {k : ℕ} (hk : 1 ≤ k) :
    ∃ ℱ : Finset (Finset (Fin (2 * k))),
      ℱ.IsThreeSunflowerFree ∧ #ℱ = 2 ^ k ∧
        (2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ ((2 * k : ℕ) : ℝ) < (#ℱ : ℝ) := by
  simpa using exists_isThreeSunflowerFree_gt_two_div_rpow_of_lt hk (by norm_num : (0 : ℝ) < 1 / 2)

/-- **Transversal lower bound refuting base `2 / 2 ^ (2 / 3)` (`ε = 1 / 100`)**: for every
`k ≥ 1`, there exists a `3`-sunflower-free family `ℱ` on `Fin (2 * k)` of cardinality `2 ^ k`
strictly exceeding `(2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (((2 * k : ℕ) : ℝ) * (1 + 1 / 100))`. -/
theorem exists_isThreeSunflowerFree_gt_two_div_rpow_slack {k : ℕ} (hk : 1 ≤ k) :
    ∃ ℱ : Finset (Finset (Fin (2 * k))),
      ℱ.IsThreeSunflowerFree ∧ #ℱ = 2 ^ k ∧
        (2 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (((2 * k : ℕ) : ℝ) * (1 + 1 / 100)) < (#ℱ : ℝ) :=
  exists_isThreeSunflowerFree_gt_two_div_rpow_of_lt hk (by norm_num : (1 / 100 : ℝ) < 1 / 2)

/-- Concrete positive witness for `Finset.IsThreeSunflowerFree`: `{{0}, {1}, {0, 1}}` on `Fin 2`
is `3`-sunflower-free because its pairwise intersections `∅, {0}, {1}` are all distinct. -/
theorem isThreeSunflowerFree_finTwo_witness :
    ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset (Finset (Fin 2))).IsThreeSunflowerFree := by
  rw [isThreeSunflowerFree_iff]
  decide

/-- Concrete negative witness for `Finset.IsThreeSunflowerFree`: `{{0, 1}, {0, 2}, {0}}` on
`Fin 4` is not `3`-sunflower-free because all three pairwise intersections equal `{0}`. -/
theorem not_isThreeSunflowerFree_finFour_witness :
    ¬ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0}} :
      Finset (Finset (Fin 4))).IsThreeSunflowerFree := by
  intro h
  exact h {0, 1} (by simp) {0, 2} (by simp) {0} (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete `2`-uniform negative witness for `Finset.IsThreeSunflowerFree`:
`{{0, 1}, {0, 2}, {0, 3}}` on `Fin 4` is not `3`-sunflower-free. -/
theorem not_isThreeSunflowerFree_finFour_uniform_witness :
    ¬ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}} :
      Finset (Finset (Fin 4))).IsThreeSunflowerFree := by
  intro h
  exact h {0, 1} (by simp) {0, 2} (by simp) {0, 3} (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end ErratumAndWitnesses

end Finset
