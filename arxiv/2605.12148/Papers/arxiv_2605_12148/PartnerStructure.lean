module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, Denis Krotov, Minjia Shi,
   Wenhao Song, "Closed Expressions for the Weight Distributions of Codes Associated with
   Perfect Codes", arXiv:2605.12148v1, https://arxiv.org/abs/2605.12148v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12148.ParityAndBounds
public import Papers.arxiv_2605_12148.PerfectAndExtendedWD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering Bounds, Partner Structure of NP1CCs and ENP1CCs, and Type A Characterization

This module proves the Struik and van Wee sphere-covering bounds, the covering-multiplicity
equality analysis for NP1CCs, the unique-partner theorem of Boyvalenkov–Etzion–Rifa (2025) for
NP1CCs, the unique-partner lemma for ENP1CCs, and the characterization of Type A NP1CCs as unions
of even and odd translates of extended `1`-perfect codes under standard Lean axioms.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  Eq. (2) (`WD_PC_AR.tex:200–204`), Eq. (3) (`WD_PC_AR.tex:207–210`), NP1CC unique-partner
  theorem and midwords (`WD_PC_AR.tex:217–221`), Lemma 2 for ENP1CCs (`WD_PC_AR.tex:243–246`),
  and Lemma 3 (`WD_PC_AR.tex:250–254`).
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. Binary Hamming Ball Helpers and Struik / van Wee Bounds -/

private theorem zmod2_add_self_local {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

private theorem zmod2_add_cancel_local {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self_local, zero_add]

private theorem hammingDist_eq_hammingNorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm_sub]; congr 1; ext i
  exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (x i) (y i)

private theorem hammingNorm_pi_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i 1) = 1 := by
  have h : (Finset.univ.filter fun j ↦ Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) j ≠ 0) =
      {i} := by ext j; rcases eq_or_ne j i with rfl | hne <;> simp [*]
  rw [hammingNorm, h, Finset.card_singleton]

private theorem hammingNorm_add_single_one_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ZMod 2) (i : ι) :
    hammingNorm (u + Pi.single (M := fun _ ↦ ZMod 2) i 1) =
      if u i = 0 then hammingNorm u + 1 else hammingNorm u - 1 := by
  simp only [hammingNorm, Finset.card_filter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ if u j ≠ 0 then 1 else 0) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
        (if (u + Pi.single (M := fun _ ↦ ZMod 2) i 1) j ≠ 0 then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.univ.erase i, if u j ≠ 0 then 1 else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]; simp only [Pi.add_apply, Pi.single_eq_same]
  generalize ∑ j ∈ Finset.univ.erase i, (if u j ≠ 0 then (1 : ℕ) else 0) = s
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 (u i) with h | h <;> rw [h]
  · simp [h10, Nat.add_comm]
  · simp [h10, h11]

private theorem hammingDist_add_single_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x c : ι → ZMod 2) (i : ι) :
    hammingDist (x + Pi.single (M := fun _ ↦ ZMod 2) i 1) c =
      if x i = c i then hammingDist x c + 1 else hammingDist x c - 1 := by
  rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add, add_right_comm,
    hammingNorm_add_single_one_local]
  have hiff : (x + c) i = 0 ↔ x i = c i := by
    simp only [Pi.add_apply]; exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) (x i) (c i)
  simp only [hiff]

private theorem add_single_injective {ι : Type*} [DecidableEq ι] (z : ι → ZMod 2) :
    Function.Injective fun i : ι ↦ z + Pi.single (M := fun _ ↦ ZMod 2) i 1 := by
  intro i j hij; by_contra hne
  have h := congrFun (add_left_cancel hij) i
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h

private theorem mem_hammingBall_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z y : ι → ZMod 2} :
    y ∈ TauCeti.hammingBall z 1 ↔ y = z ∨ ∃ i : ι, y = z + Pi.single (M := fun _ ↦ ZMod 2) i 1 := by
  rw [TauCeti.mem_hammingBall, Nat.le_one_iff_eq_zero_or_eq_one]
  refine ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (hammingDist_eq_zero.mp h0).symm)
    fun h1 ↦ Or.inr ((TauCeti.hammingDist_eq_one_iff_exists_single z y).mp h1), ?_⟩
  rintro (rfl | ⟨i, rfl⟩)
  · exact Or.inl (hammingDist_self _)
  · exact Or.inr ((TauCeti.hammingDist_eq_one_iff_exists_single z _).mpr ⟨i, rfl⟩)

private theorem card_hammingBall_one {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    (TauCeti.hammingBall z 1).card = Fintype.card ι + 1 := by
  rw [TauCeti.card_hammingBall, TauCeti.hammingBallVolume_def, ZMod.card,
    Finset.sum_range_succ, Finset.sum_range_one]; simp [Nat.add_comm]

private theorem card_hammingBall_one_inter_hammingBall {ι : Type*} [Fintype ι]
    {R : ℕ} (hR : 1 ≤ R) (z c : ι → ZMod 2) (hzc : R ≤ hammingDist z c) :
    (TauCeti.hammingBall z 1 ∩ TauCeti.hammingBall c R).card =
      if hammingDist z c ≤ R + 1 then R + 1 else 0 := by
  classical
  split_ifs with hle
  · let D : Finset ι := Finset.univ.filter fun i ↦ z i ≠ c i
    have hD : D.card = hammingDist z c := rfl
    rcases (by omega : hammingDist z c = R ∨ hammingDist z c = R + 1) with hdz | hdz
    · have heq : TauCeti.hammingBall z 1 ∩ TauCeti.hammingBall c R =
          insert z (D.image fun i ↦ z + Pi.single (M := fun _ ↦ ZMod 2) i 1) := by
        ext y; rw [Finset.mem_inter, mem_hammingBall_one_iff]
        simp only [TauCeti.mem_hammingBall, Finset.mem_insert, Finset.mem_image, D,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hy, hyc⟩ ↦ hy.elim Or.inl fun ⟨i, hi⟩ ↦ Or.inr ⟨i, ?_, hi.symm⟩, ?_⟩
        · rw [hi, hammingDist_comm, hammingDist_add_single_right, hdz] at hyc
          by_contra hzi; simp [hzi] at hyc
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨Or.inl rfl, by rw [hammingDist_comm, hdz]⟩
          · refine ⟨Or.inr ⟨i, rfl⟩, ?_⟩
            rw [hammingDist_comm, hammingDist_add_single_right, hdz]
            split_ifs with hzi
            · exact absurd hzi hi
            · omega
      have hnot : z ∉ D.image fun i ↦ z + Pi.single (M := fun _ ↦ ZMod 2) i 1 := by
        rw [Finset.mem_image]; rintro ⟨i, -, h⟩; have h' := congrFun h i; simp at h'
      rw [heq, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (add_single_injective z), hD, hdz]
    · have heq : TauCeti.hammingBall z 1 ∩ TauCeti.hammingBall c R =
          D.image fun i ↦ z + Pi.single (M := fun _ ↦ ZMod 2) i 1 := by
        ext y; rw [Finset.mem_inter, mem_hammingBall_one_iff]
        simp only [TauCeti.mem_hammingBall, Finset.mem_image, D, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨fun ⟨hy, hyc⟩ ↦ ?_, fun ⟨i, hi, hy⟩ ↦ ⟨Or.inr ⟨i, hy.symm⟩, by
          subst hy; rw [hammingDist_comm, hammingDist_add_single_right, hdz]
          split_ifs with hzi
          · exact absurd hzi hi
          · omega⟩⟩
        rcases hy with rfl | ⟨i, rfl⟩
        · rw [hammingDist_comm, hdz] at hyc; omega
        · rw [hammingDist_comm, hammingDist_add_single_right, hdz] at hyc
          refine ⟨i, ?_, rfl⟩; by_contra hzi; simp [hzi] at hyc
      rw [heq, Finset.card_image_of_injective _ (add_single_injective z), hD, hdz]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyz, hyc⟩
    rw [TauCeti.mem_hammingBall] at hyz hyc; rw [hammingDist_comm c y] at hyc
    have := hammingDist_triangle z y c; omega

private theorem sum_card_filter_hammingDist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cfin : Finset (ι → ZMod 2)) (R : ℕ) :
    ∑ x : ι → ZMod 2, (Cfin.filter fun c ↦ hammingDist x c ≤ R).card =
      Cfin.card * ∑ i ∈ Finset.range (R + 1), (Fintype.card ι).choose i := by
  simp_rw [Finset.card_filter, Finset.sum_comm (s := Finset.univ) (t := Cfin)]
  have hball : ∀ c : ι → ZMod 2,
      (∑ x : ι → ZMod 2, if hammingDist x c ≤ R then (1 : ℕ) else 0) =
        ∑ i ∈ Finset.range (R + 1), (Fintype.card ι).choose i := fun c ↦ by
    have h1 : (∑ x : ι → ZMod 2, if hammingDist x c ≤ R then (1 : ℕ) else 0) =
        (TauCeti.hammingBall c R).card := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext x
      simp [TauCeti.mem_hammingBall, hammingDist_comm]
    rw [h1, TauCeti.card_hammingBall, TauCeti.hammingBallVolume_def, ZMod.card]; simp
  simp [hball]

private theorem sum_ball_one_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Zfin : Finset (ι → ZMod 2)) {α : Type*} [AddCommMonoid α] (g : (ι → ZMod 2) → α) :
    ∑ z ∈ Zfin, ∑ x ∈ TauCeti.hammingBall z 1, g x =
      ∑ x : ι → ZMod 2, (TauCeti.hammingBall x 1 ∩ Zfin).card • g x := by
  have h1 : ∀ z, (∑ x ∈ TauCeti.hammingBall z 1, g x) =
      ∑ x : ι → ZMod 2, if x ∈ TauCeti.hammingBall z 1 then g x else 0 := fun z ↦ by
    rw [← Finset.sum_filter]; congr 1; ext x; simp
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const]; congr 2; ext z
  simp [TauCeti.mem_hammingBall, hammingDist_comm, and_comm]

private theorem card_hammingBall_one_inter_far_le {n R : ℕ} (hR : 1 ≤ R) (hn : R + 1 ≤ n)
    (Cfin : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2)
    (hx : 2 ≤ (Cfin.filter fun c ↦ hammingDist x c ≤ R).card) :
    (TauCeti.hammingBall x 1 ∩
      Finset.univ.filter fun z ↦ ∀ c ∈ Cfin, R ≤ hammingDist z c).card ≤ n - R := by
  let Zfin : Finset (Fin n → ZMod 2) := Finset.univ.filter fun z ↦ ∀ c ∈ Cfin, R ≤ hammingDist z c
  obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp hx
  rw [Finset.mem_filter] at hc₁ hc₂
  let D₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ c₁ i
  let D₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ c₂ i
  have hD₁ : D₁.card = hammingDist x c₁ := rfl
  have hD₂ : D₂.card = hammingDist x c₂ := rfl
  have hDne : D₁ ≠ D₂ := fun heq ↦ hcne (funext fun i ↦ by
    have h := Finset.ext_iff.mp heq i
    simp only [D₁, D₂, Finset.mem_filter, Finset.mem_univ, true_and] at h
    generalize x i = a at h; generalize c₁ i = b₁ at h ⊢; generalize c₂ i = b₂ at h ⊢
    revert a b₁ b₂ h; decide)
  have hU_add : D₁.card = D₂.card → D₁.card + 1 ≤ (D₁ ∪ D₂).card := fun h12 ↦ by
    by_cases hsub : D₁ ⊆ D₂
    · exact absurd (Finset.eq_of_subset_of_card_le hsub h12.symm.le) hDne
    · obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hsub
      have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_left D₂ hi1, Finset.subset_union_right⟩)
      rw [Finset.card_insert_of_notMem hi2, ← h12] at hcard; exact hcard
  have hcompl : ((D₁ ∪ D₂)ᶜ).card = n - (D₁ ∪ D₂).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hi_mem : ∀ z i, x + Pi.single (M := fun _ ↦ ZMod 2) i 1 = z → z ∈ Zfin →
      i ∈ (D₁ ∪ D₂)ᶜ := fun z i hzx hz ↦ by
    rw [Finset.mem_filter] at hz
    have hzc₁ := hz.2 c₁ hc₁.1; have hzc₂ := hz.2 c₂ hc₂.1
    rw [← hzx, hammingDist_add_single_right] at hzc₁ hzc₂
    have hi₁ : x i = c₁ i := by by_contra h; simp [h] at hzc₁; omega
    have hi₂ : x i = c₂ i := by by_contra h; simp [h] at hzc₂; omega
    simp [D₁, D₂, ← hi₁, ← hi₂]
  by_cases hxZ : x ∈ Zfin
  · rw [Finset.mem_filter] at hxZ
    have h1 : D₁.card = R := by have := hxZ.2 c₁ hc₁.1; omega
    have h2 : D₂.card = R := by have := hxZ.2 c₂ hc₂.1; omega
    have hU : R + 1 ≤ (D₁ ∪ D₂).card := h1 ▸ hU_add (h1.trans h2.symm)
    have hsub : TauCeti.hammingBall x 1 ∩ Zfin ⊆
        insert x (((D₁ ∪ D₂)ᶜ).image fun i ↦ x + Pi.single (M := fun _ ↦ ZMod 2) i 1) := by
      intro z hz; rcases Finset.mem_inter.mp hz with ⟨hz1, hzZ⟩
      rcases mem_hammingBall_one_iff.mp hz1 with rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi_mem _ i rfl hzZ, rfl⟩)
    calc (TauCeti.hammingBall x 1 ∩ Zfin).card
        ≤ (((D₁ ∪ D₂)ᶜ).image fun i ↦ x + Pi.single (M := fun _ ↦ ZMod 2) i 1).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      _ ≤ n - R := by
          rw [Finset.card_image_of_injective _ (add_single_injective x), hcompl]; omega
  · by_cases hfar : hammingDist x c₁ + 2 ≤ R ∨ hammingDist x c₂ + 2 ≤ R
    · have hemp : TauCeti.hammingBall x 1 ∩ Zfin = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hz1, hzZ⟩
        rw [TauCeti.mem_hammingBall] at hz1; rw [Finset.mem_filter] at hzZ
        have htri₁ := hammingDist_triangle z x c₁; have htri₂ := hammingDist_triangle z x c₂
        have hz₁ := hzZ.2 c₁ hc₁.1; have hz₂ := hzZ.2 c₂ hc₂.1
        rw [hammingDist_comm z x] at htri₁ htri₂; rcases hfar with h | h <;> omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hU : R ≤ (D₁ ∪ D₂).card := by
        rcases (by rw [hD₁]; omega : D₁.card = R - 1 ∨ D₁.card = R) with h1 | h1
        · rcases (by rw [hD₂]; omega : D₂.card = R - 1 ∨ D₂.card = R) with h2 | h2
          · have := hU_add (h1.trans h2.symm); omega
          · exact h2 ▸ Finset.card_le_card Finset.subset_union_right
        · exact h1 ▸ Finset.card_le_card Finset.subset_union_left
      have hsub : TauCeti.hammingBall x 1 ∩ Zfin ⊆
          ((D₁ ∪ D₂)ᶜ).image fun i ↦ x + Pi.single (M := fun _ ↦ ZMod 2) i 1 := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hz1, hzZ⟩
        rcases mem_hammingBall_one_iff.mp hz1 with rfl | ⟨i, rfl⟩
        · exact absurd hzZ hxZ
        · exact Finset.mem_image.mpr ⟨i, hi_mem _ i rfl hzZ, rfl⟩
      calc (TauCeti.hammingBall x 1 ∩ Zfin).card
          ≤ (((D₁ ∪ D₂)ᶜ).image fun i ↦ x + Pi.single (M := fun _ ↦ ZMod 2) i 1).card :=
            Finset.card_le_card hsub
        _ ≤ n - R := by
            rw [Finset.card_image_of_injective _ (add_single_injective x), hcompl]; omega

private theorem ceil_div_succ_eq_nat_div_add_one {n R : ℕ} :
    Int.ceil ((n + 1 : ℚ) / (R + 1 : ℚ)) = ((n / (R + 1) : ℕ) : ℤ) + 1 := by
  rw [Int.ceil_eq_iff]; let q : ℕ := n / (R + 1)
  have hRpos : (0 : ℚ) < (R + 1 : ℚ) := by positivity
  have hdm : q * (R + 1) + n % (R + 1) = n := by simpa [mul_comm] using Nat.div_add_mod n (R + 1)
  have hmod : n % (R + 1) < R + 1 := Nat.mod_lt n (by omega)
  have h1 : (q : ℚ) * (R + 1 : ℚ) < (n + 1 : ℚ) := by
    exact_mod_cast (by omega : q * (R + 1) < n + 1)
  have h2 : (n + 1 : ℚ) ≤ ((q : ℚ) + 1) * (R + 1 : ℚ) := by
    have hmul : (q + 1) * (R + 1) = q * (R + 1) + (R + 1) := by ring
    exact_mod_cast (by omega : n + 1 ≤ (q + 1) * (R + 1))
  rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
  exact ⟨by rw [add_sub_cancel_right, lt_div_iff₀ hRpos]; exact h1,
    by rw [div_le_iff₀ hRpos]; exact h2⟩

/-- Struik's improved sphere-covering bound. -/
theorem eq_struik {n R : ℕ} (hR : 1 ≤ R) (hn : R + 1 ≤ n)
    {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) (hcov : TauCeti.coveringRadius C ≤ R) :
    (Nat.card C : ℚ) * ((∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)) -
      ((n.choose R : ℚ) / ((n / (R + 1) : ℕ) : ℚ)) *
        ((Int.ceil ((n + 1 : ℚ) / (R + 1 : ℚ)) : ℚ) - (n + 1 : ℚ) / (R + 1 : ℚ))) ≥
      (2 ^ n : ℚ) := by
  classical
  have hfin := Set.toFinite C; let Cfin := hfin.toFinset
  have hCcard : Cfin.card = Nat.card C := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset, Nat.card_coe_set_eq]
  let f : (Fin n → ZMod 2) → ℕ := fun x ↦ (Cfin.filter fun c ↦ hammingDist x c ≤ R).card
  have hf_pos : ∀ x, 1 ≤ f x := fun x ↦ by
    obtain ⟨c, hc, hxc⟩ := (TauCeti.coveringRadius_le_iff hC).mp hcov x
    rw [TauCeti.mem_hammingBall, hammingDist_comm] at hxc
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hc, hxc⟩⟩
  let Zfin : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun z ↦ ∀ c ∈ Cfin, R ≤ hammingDist z c
  have hZ_lb : (2 ^ n : ℚ) - (Nat.card C : ℚ) * (∑ i ∈ Finset.range R, (n.choose i : ℚ)) ≤
      (Zfin.card : ℚ) := by
    have hcompl_sub : Zfinᶜ ⊆ Cfin.biUnion fun c ↦ TauCeti.hammingBall c (R - 1) := fun z hz ↦ by
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_le, Zfin] at hz
      obtain ⟨c, hc, hzc⟩ := hz
      exact Finset.mem_biUnion.mpr ⟨c, hc, TauCeti.mem_hammingBall.mpr
        (by rw [hammingDist_comm]; omega)⟩
    have hbc : ∀ c : Fin n → ZMod 2,
        (TauCeti.hammingBall c (R - 1)).card = ∑ i ∈ Finset.range R, n.choose i := fun c ↦ by
      rw [TauCeti.card_hammingBall, TauCeti.hammingBallVolume_def, ZMod.card,
        Fintype.card_fin, Nat.sub_add_cancel hR]; simp
    have hcompl_le : (Zfinᶜ).card ≤ Nat.card C * ∑ i ∈ Finset.range R, n.choose i :=
      (Finset.card_le_card hcompl_sub).trans
        (Finset.card_biUnion_le.trans (by simp [hbc, hCcard]))
    have hsum_Z : Zfin.card + (Zfinᶜ).card = 2 ^ n := by
      rw [Finset.card_add_card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hq : (2 ^ n : ℚ) ≤ (Zfin.card : ℚ) + (Nat.card C : ℚ) *
        (∑ i ∈ Finset.range R, (n.choose i : ℚ)) := by
      exact_mod_cast (by linarith [hcompl_le, hsum_Z] :
        2 ^ n ≤ Zfin.card + Nat.card C * ∑ i ∈ Finset.range R, n.choose i)
    linarith
  have hball1 : ∀ z : Fin n → ZMod 2, (TauCeti.hammingBall z 1).card = n + 1 := fun z ↦ by
    simpa [Fintype.card_fin] using card_hammingBall_one z
  have hceil := ceil_div_succ_eq_nat_div_add_one (n := n) (R := R)
  let q : ℕ := n / (R + 1); let δ : ℚ := (R + 1 : ℚ) * ((q : ℚ) + 1) - (n + 1 : ℚ)
  have hδ_nonneg : 0 ≤ δ := by
    have hdm : q * (R + 1) + n % (R + 1) = n := by simpa [mul_comm] using Nat.div_add_mod n (R + 1)
    have hmod : n % (R + 1) < R + 1 := Nat.mod_lt n (by omega)
    have hmul : (q + 1) * (R + 1) = q * (R + 1) + (R + 1) := by ring
    have hmulq : (n + 1 : ℚ) ≤ ((q : ℚ) + 1) * (R + 1 : ℚ) := by
      exact_mod_cast (by omega : n + 1 ≤ (q + 1) * (R + 1))
    dsimp [δ]; linarith
  have hZ_step : ∀ z ∈ Zfin, δ ≤ ∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℚ) - 1) := by
    intro z hz; rw [Finset.mem_filter] at hz
    have hdvd : (R + 1) ∣ ∑ x ∈ TauCeti.hammingBall z 1, f x := by
      have hswap : ∑ x ∈ TauCeti.hammingBall z 1, f x =
          ∑ c ∈ Cfin, (TauCeti.hammingBall z 1 ∩ TauCeti.hammingBall c R).card := by
        simp only [f, Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext x
        simp [TauCeti.mem_hammingBall, hammingDist_comm]
      rw [hswap]; refine Finset.dvd_sum fun c hc ↦ ?_
      rw [card_hammingBall_one_inter_hammingBall hR z c (hz.2 c hc)]
      split_ifs <;> [exact dvd_refl _; exact dvd_zero _]
    rcases hdvd with ⟨m, hm⟩
    have hm_lb : n + 1 ≤ (R + 1) * m := by
      have h1 : (TauCeti.hammingBall z 1).card ≤ ∑ x ∈ TauCeti.hammingBall z 1, f x := by
        rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x _ ↦ hf_pos x
      rw [hball1 z, hm] at h1; exact h1
    have hm_ceil : q + 1 ≤ m := by
      by_contra hlt
      have h1 : (R + 1) * m ≤ (R + 1) * q := Nat.mul_le_mul_left (R + 1) (by omega)
      have h2 : (R + 1) * q ≤ n := by simpa [mul_comm] using Nat.mul_div_le n (R + 1)
      omega
    have hsum_q : (∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℚ) - 1)) =
        ((R + 1 : ℚ) * (m : ℚ)) - (n + 1 : ℚ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hball1 z]
      have hfm : (∑ x ∈ TauCeti.hammingBall z 1, (f x : ℚ)) = (R + 1 : ℚ) * (m : ℚ) := by
        exact_mod_cast hm
      push_cast at hfm ⊢; linarith
    rw [hsum_q]; have hmq : (q : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast hm_ceil
    dsimp [δ]; nlinarith
  have hterm_ub : ∀ x : Fin n → ZMod 2,
      ((TauCeti.hammingBall x 1 ∩ Zfin).card : ℚ) * ((f x : ℚ) - 1) ≤
        ((n : ℚ) - (R : ℚ)) * ((f x : ℚ) - 1) := fun x ↦ by
    by_cases hx2 : 2 ≤ f x
    · have hnat : ((TauCeti.hammingBall x 1 ∩ Zfin).card : ℚ) ≤ ((n - R : ℕ) : ℚ) := by
        exact_mod_cast card_hammingBall_one_inter_far_le hR hn Cfin x hx2
      rw [Nat.cast_sub (by omega)] at hnat
      have hfx0 : (0 : ℚ) ≤ (f x : ℚ) - 1 := by
        have : (1 : ℚ) ≤ (f x : ℚ) := by exact_mod_cast hf_pos x
        linarith
      nlinarith
    · have hfx1 : f x = 1 := by have := hf_pos x; omega
      simp [hfx1]
  have hsum_f_total : (∑ x : Fin n → ZMod 2, ((f x : ℚ) - 1)) =
      (Nat.card C : ℚ) * (∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)) - (2 ^ n : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot := sum_card_filter_hammingDist_le Cfin R
    simp only [Fintype.card_fin, hCcard] at htot
    have htotq : (∑ x : Fin n → ZMod 2, (f x : ℚ)) =
        (Nat.card C : ℚ) * (∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)) := by exact_mod_cast htot
    rw [htotq]; norm_num
  have hchain : ((2 ^ n : ℚ) - (Nat.card C : ℚ) * (∑ i ∈ Finset.range R, (n.choose i : ℚ))) * δ ≤
      ((n : ℚ) - (R : ℚ)) *
        ((Nat.card C : ℚ) * (∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)) - (2 ^ n : ℚ)) := by
    calc ((2 ^ n : ℚ) - (Nat.card C : ℚ) * (∑ i ∈ Finset.range R, (n.choose i : ℚ))) * δ
        ≤ (Zfin.card : ℚ) * δ := mul_le_mul_of_nonneg_right hZ_lb hδ_nonneg
      _ = ∑ _z ∈ Zfin, δ := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ Zfin, ∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℚ) - 1) := Finset.sum_le_sum hZ_step
      _ = ∑ x : Fin n → ZMod 2, ((TauCeti.hammingBall x 1 ∩ Zfin).card : ℚ) * ((f x : ℚ) - 1) := by
          simpa [nsmul_eq_mul] using sum_ball_one_comm Zfin fun x ↦ ((f x : ℚ) - 1)
      _ ≤ ∑ x : Fin n → ZMod 2, ((n : ℚ) - (R : ℚ)) * ((f x : ℚ) - 1) :=
          Finset.sum_le_sum fun x _ ↦ hterm_ub x
      _ = ((n : ℚ) - (R : ℚ)) *
          ((Nat.card C : ℚ) * (∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)) - (2 ^ n : ℚ)) := by
          rw [← Finset.mul_sum, hsum_f_total]
  have hqpos : 0 < q := Nat.div_pos hn (by omega)
  have hqq : (q : ℚ) ≠ 0 := by positivity
  have hRqq : (R + 1 : ℚ) ≠ 0 := by positivity
  have hsum_split : (∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)) =
      (∑ i ∈ Finset.range R, (n.choose i : ℚ)) + (n.choose R : ℚ) := Finset.sum_range_succ _ R
  have hceil_cast : (Int.ceil ((n + 1 : ℚ) / (R + 1 : ℚ)) : ℚ) = (q : ℚ) + 1 := by
    rw [hceil]; push_cast; rfl
  change (2 ^ n : ℚ) ≤ (Nat.card C : ℚ) * _
  rw [hceil_cast]
  have hgoal_mul : (R + 1 : ℚ) * (q : ℚ) * (2 ^ n : ℚ) ≤
      (R + 1 : ℚ) * (q : ℚ) * ((Nat.card C : ℚ) *
        ((∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)) -
          ((n.choose R : ℚ) / (q : ℚ)) * ((q : ℚ) + 1 - (n + 1 : ℚ) / (R + 1 : ℚ)))) := by
    let M : ℚ := Nat.card C
    let V : ℚ := ∑ i ∈ Finset.range (R + 1), (n.choose i : ℚ)
    let B : ℚ := n.choose R
    have hcoeff : (R + 1 : ℚ) * (q : ℚ) * (M * (V - (B / (q : ℚ)) *
        ((q : ℚ) + 1 - (n + 1 : ℚ) / (R + 1 : ℚ)))) =
        M * ((R + 1 : ℚ) * (q : ℚ) * V - B * δ) := by
      dsimp [δ]; field_simp [hqq, hRqq]
    have hδ_id : (n : ℚ) - (R : ℚ) + δ = (R + 1 : ℚ) * (q : ℚ) := by dsimp [δ]; ring
    have hchain' : (2 ^ n - M * (V - B)) * δ ≤ ((n : ℚ) - (R : ℚ)) * (M * V - 2 ^ n) := by
      have hV : (∑ i ∈ Finset.range R, (n.choose i : ℚ)) = V - B := by
        dsimp [V, B]; linarith [hsum_split]
      simpa [M, V, B, hV] using hchain
    have hstep : M * B * δ ≤ (M * V - 2 ^ n) * ((n : ℚ) - (R : ℚ) + δ) := by linarith [hchain']
    rw [hδ_id] at hstep; rw [hcoeff]; linarith
  exact le_of_mul_le_mul_left hgoal_mul (by positivity)

/-- Van Wee's bound: for even `n ≥ 2` and covering radius `≤ 1`,
`2 ^ n ≤ n * Nat.card C`. -/
theorem eq_vanWee {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) (hcov : TauCeti.coveringRadius C ≤ 1) :
    2 ^ n ≤ n * Nat.card C := by
  have hs := eq_struik (by decide : 1 ≤ 1) hn hC hcov
  have hfac := struik_factor_even_radius_one heven hn
  norm_num only at hs; rw [hfac] at hs
  exact_mod_cast (by linarith : (2 ^ n : ℚ) ≤ (n : ℚ) * (Nat.card C : ℚ))

/-! ### 2. Covering Multiplicity, Equality Analysis, and BER25 Unique-Partner Theorem -/

/-- Covering multiplicity `|{c ∈ C | d(x, c) ≤ 1}|` of a word `x` with respect to `C`. -/
noncomputable def coveringMultiplicity {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) : ℕ :=
  ({c ∈ C | hammingDist x c ≤ 1}).ncard

theorem coveringMultiplicity_def {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    coveringMultiplicity C x = ({c ∈ C | hammingDist x c ≤ 1}).ncard := by rfl

@[simp]
theorem coveringMultiplicity_codeTranslate {ι : Type*} [Fintype ι]
    (u : ι → ZMod 2) (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    coveringMultiplicity (codeTranslate u C) x = coveringMultiplicity C (u + x) := by
  rw [coveringMultiplicity_def, coveringMultiplicity_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquiv (translateEquiv u) fun c ↦ ?_)
  simp [mem_codeTranslate]

private theorem coveringMultiplicity_eq_card_filter {ι : Type*} [Fintype ι]
    (Cfin : Finset (ι → ZMod 2)) (x : ι → ZMod 2) :
    coveringMultiplicity (Cfin : Set (ι → ZMod 2)) x =
      (Cfin.filter fun c ↦ hammingDist x c ≤ 1).card := by
  rw [coveringMultiplicity_def,
    show {c ∈ (Cfin : Set (ι → ZMod 2)) | hammingDist x c ≤ 1} =
      ((Cfin.filter fun c ↦ hammingDist x c ≤ 1) : Set (ι → ZMod 2)) by ext c; simp,
    Set.ncard_coe_finset]

private theorem np1cc_multiplicity_summary {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) :
    (∀ x, coveringMultiplicity C x = 1 ∨ coveringMultiplicity C x = 2) ∧
    (∀ z ∉ C, ∃! x, hammingDist z x ≤ 1 ∧ coveringMultiplicity C x = 2) ∧
    ({x : Fin (2 ^ r) → ZMod 2 | coveringMultiplicity C x = 2}).ncard = Nat.card C := by
  classical
  rcases isNP1CC_def r C ▸ hC with ⟨hr, hcov, hcard⟩
  have hfin := Set.toFinite C; let Cfin := hfin.toFinset
  have hCcoe : (Cfin : Set (Fin (2 ^ r) → ZMod 2)) = C := hfin.coe_toFinset
  have hCcard : Cfin.card = Nat.card C := by
    rw [← Set.ncard_coe_finset, hCcoe, Nat.card_coe_set_eq]
  have hCne : C.Nonempty := by
    have hpos : 0 < Nat.card C := by rw [hcard]; positivity
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨x, hx⟩
  let f : (Fin (2 ^ r) → ZMod 2) → ℕ := coveringMultiplicity C
  have hf_eq : ∀ x, f x = (Cfin.filter fun c ↦ hammingDist x c ≤ 1).card := fun x ↦ by
    simpa [f, hCcoe] using coveringMultiplicity_eq_card_filter Cfin x
  have hf_pos : ∀ x, 1 ≤ f x := fun x ↦ by
    obtain ⟨c, hc, hxc⟩ := (TauCeti.coveringRadius_le_iff hCne).mp hcov.le x
    rw [TauCeti.mem_hammingBall, hammingDist_comm] at hxc
    rw [hf_eq]; exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hc, hxc⟩⟩
  have hball1 : ∀ z : Fin (2 ^ r) → ZMod 2, (TauCeti.hammingBall z 1).card = 2 ^ r + 1 := fun z ↦ by
    simpa [Fintype.card_fin] using card_hammingBall_one z
  have hpow_mul : 2 ^ r * Nat.card C = 2 ^ (2 ^ r) := by
    rw [hcard, ← pow_add, Nat.add_sub_cancel' Nat.lt_two_pow_self.le]
  have hf_tot : (∑ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1)) = (Nat.card C : ℤ) := by
    have hnat := sum_card_filter_hammingDist_le Cfin 1
    simp only [Fintype.card_fin, Finset.sum_range_succ, Nat.choose_zero_right,
      Nat.choose_one_right, hCcard] at hnat
    have hsum_f : (∑ x : Fin (2 ^ r) → ZMod 2, (f x : ℤ)) =
        (Nat.card C : ℤ) * (1 + ((2 : ℤ) ^ r)) := by
      have h1 : ∑ x : Fin (2 ^ r) → ZMod 2, f x = Nat.card C * (1 + 2 ^ r) := by
        simpa [hf_eq] using hnat
      exact_mod_cast h1
    rw [Finset.sum_sub_distrib, hsum_f, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hpm : (2 : ℤ) ^ r * (Nat.card C : ℤ) = ((2 ^ (2 ^ r) : ℕ) : ℤ) := by
      exact_mod_cast hpow_mul
    linarith
  let Zfin : Finset (Fin (2 ^ r) → ZMod 2) := Finset.univ.filter fun z ↦ z ∉ C
  have hZ_card : (Zfin.card : ℤ) = ((2 : ℤ) ^ r - 1) * (Nat.card C : ℤ) := by
    have h1 : Zfin.card + Cfin.card = 2 ^ (2 ^ r) := by
      have hdisj : Disjoint Zfin Cfin := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_filter.mp hz1).2 (hfin.mem_toFinset.mp hz2)
      have hunion : Zfin ∪ Cfin = Finset.univ := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Zfin]
        by_cases hzC : z ∈ C
        · exact iff_of_true (Or.inr (hfin.mem_toFinset.mpr hzC)) trivial
        · exact iff_of_true (Or.inl hzC) trivial
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hpm : (2 : ℤ) ^ r * (Nat.card C : ℤ) = ((2 ^ (2 ^ r) : ℕ) : ℤ) := by
      exact_mod_cast hpow_mul
    have h1z : (Zfin.card : ℤ) + (Nat.card C : ℤ) = ((2 ^ (2 ^ r) : ℕ) : ℤ) := by
      rw [← hCcard]; exact_mod_cast h1
    linarith
  have hZ_sum_ge : ∀ z ∈ Zfin, (1 : ℤ) ≤ ∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1) := by
    intro z hz; rw [Finset.mem_filter] at hz
    have h2 : 2 ∣ ∑ x ∈ TauCeti.hammingBall z 1, f x := by
      have hswap : ∑ x ∈ TauCeti.hammingBall z 1, f x =
          ∑ c ∈ Cfin, (TauCeti.hammingBall z 1 ∩ TauCeti.hammingBall c 1).card := by
        simp only [hf_eq, Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext x
        simp [TauCeti.mem_hammingBall, hammingDist_comm]
      rw [hswap]; refine Finset.dvd_sum fun c hc ↦ ?_
      have hzc : 1 ≤ hammingDist z c := by
        by_contra h0
        have hzc0 : z = c := hammingDist_eq_zero.mp (by omega)
        exact hz.2 (hzc0 ▸ hfin.mem_toFinset.mp hc)
      rw [card_hammingBall_one_inter_hammingBall le_rfl z c hzc]
      split_ifs <;> [exact dvd_refl _; exact dvd_zero _]
    have hev : Even (2 ^ r) := (Nat.even_pow' (by omega : r ≠ 0)).mpr ⟨1, rfl⟩
    have hodd : Odd (∑ x ∈ TauCeti.hammingBall z 1, (f x - 1)) := by
      have hsub : (∑ x ∈ TauCeti.hammingBall z 1, (f x - 1)) + (TauCeti.hammingBall z 1).card =
          ∑ x ∈ TauCeti.hammingBall z 1, f x := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hf_pos x)
      rw [hball1 z] at hsub
      rcases h2 with ⟨k, hk⟩; rcases hev with ⟨m, hm⟩; exact ⟨k - m - 1, by omega⟩
    have hpos_nat : 1 ≤ ∑ x ∈ TauCeti.hammingBall z 1, (f x - 1) := by
      rcases hodd with ⟨k, hk⟩; omega
    have hcast : ((∑ x ∈ TauCeti.hammingBall z 1, (f x - 1) : ℕ) : ℤ) =
        ∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1) := by
      push_cast; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Int.ofNat_sub (hf_pos x), Nat.cast_one]
    rw [← hcast]; exact_mod_cast hpos_nat
  have hball_compl_eq : ∀ x, ((TauCeti.hammingBall x 1 ∩ Zfin).card : ℤ) =
      (2 : ℤ) ^ r + 1 - (f x : ℤ) := fun x ↦ by
    let Cball := Cfin.filter fun c ↦ hammingDist x c ≤ 1
    have hdisj : Disjoint (TauCeti.hammingBall x 1 ∩ Zfin) Cball :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_filter.mp (Finset.mem_inter.mp hz1).2).2
          (hfin.mem_toFinset.mp (Finset.mem_filter.mp hz2).1)
    have hunion : TauCeti.hammingBall x 1 ∩ Zfin ∪ Cball = TauCeti.hammingBall x 1 := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, TauCeti.mem_hammingBall, Zfin, Cball]
      refine ⟨fun hz ↦ hz.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.2), fun h1 ↦ ?_⟩
      by_cases hzC : z ∈ C
      · exact Or.inr ⟨hfin.mem_toFinset.mpr hzC, h1⟩
      · exact Or.inl ⟨h1, hzC⟩
    have hcard_u := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hball1 x, ← hf_eq x] at hcard_u
    have hcast : ((TauCeti.hammingBall x 1 ∩ Zfin).card : ℤ) + (f x : ℤ) = (2 : ℤ) ^ r + 1 := by
      exact_mod_cast hcard_u
    linarith
  have hpoly_nonneg : ∀ x, 0 ≤ ((f x : ℤ) - 1) * ((f x : ℤ) - 2) := fun x ↦ by
    have := hf_pos x
    rcases (by omega : f x = 1 ∨ 2 ≤ f x) with h | h
    · simp [h]
    · have : (2 : ℤ) ≤ (f x : ℤ) := by exact_mod_cast h
      nlinarith
  have hsum_zero :
      (∑ z ∈ Zfin, ((∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1)) - 1)) +
        (∑ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1) * ((f x : ℤ) - 2)) = 0 := by
    have hdouble : (∑ z ∈ Zfin, ∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1)) =
        ∑ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1) * ((2 : ℤ) ^ r + 1 - (f x : ℤ)) := by
      rw [sum_ball_one_comm Zfin fun x ↦ ((f x : ℤ) - 1)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [nsmul_eq_mul, mul_comm, hball_compl_eq x]
    have hpoly_id : (∑ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1) * ((2 : ℤ) ^ r + 1 - (f x : ℤ))) +
        (∑ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1) * ((f x : ℤ) - 2)) =
        ((2 : ℤ) ^ r - 1) * (Nat.card C : ℤ) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ x, ((f x : ℤ) - 1) * ((2 : ℤ) ^ r + 1 - (f x : ℤ)) +
          ((f x : ℤ) - 1) * ((f x : ℤ) - 2) = ((2 : ℤ) ^ r - 1) * ((f x : ℤ) - 1) :=
        fun x ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum, hf_tot]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hdouble, hZ_card]
    linarith [hpoly_id]
  have hz1 : ∑ z ∈ Zfin, ((∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1)) - 1) = 0 := by
    have hnn1 : 0 ≤ ∑ z ∈ Zfin, ((∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1)) - 1) :=
      Finset.sum_nonneg fun z hz ↦ sub_nonneg.mpr (hZ_sum_ge z hz)
    have hnn2 : 0 ≤ ∑ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1) * ((f x : ℤ) - 2) :=
      Finset.sum_nonneg fun x _ ↦ hpoly_nonneg x
    linarith
  have hz2 : ∑ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1) * ((f x : ℤ) - 2) = 0 := by linarith
  have h12 : ∀ x, f x = 1 ∨ f x = 2 := fun x ↦ by
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hpoly_nonneg y).mp hz2 x
      (Finset.mem_univ x)
    rcases mul_eq_zero.mp hx0 with h | h <;> omega
  have hZ1 : ∀ z ∉ C, ∑ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1) = 1 := fun z hz ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ sub_nonneg.mpr (hZ_sum_ge y hy)).mp
      hz1 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
    linarith
  refine ⟨h12, fun z hz ↦ ?_, ?_⟩
  · let S := (TauCeti.hammingBall z 1).filter fun x ↦ f x = 2
    have hScard : (S.card : ℤ) = 1 := by
      have hterm : ∀ x ∈ TauCeti.hammingBall z 1, ((f x : ℤ) - 1) = if f x = 2 then 1 else 0 :=
        fun x _ ↦ by rcases h12 x with h | h <;> simp [h]
      rw [← hZ1 z hz, Finset.sum_congr rfl hterm, ← Finset.sum_filter]; simp [S]
    obtain ⟨x, hxS⟩ := Finset.card_eq_one.mp (by exact_mod_cast hScard : S.card = 1)
    refine ⟨x, ?_, fun y ⟨hyz, hyf⟩ ↦ ?_⟩
    · have hxmem : x ∈ S := hxS ▸ Finset.mem_singleton_self x
      rwa [Finset.mem_filter, TauCeti.mem_hammingBall] at hxmem
    · have hymem : y ∈ S := Finset.mem_filter.mpr ⟨TauCeti.mem_hammingBall.mpr hyz, hyf⟩
      rw [hxS, Finset.mem_singleton] at hymem; exact hymem
  · let X₂ : Finset (Fin (2 ^ r) → ZMod 2) := Finset.univ.filter fun x ↦ f x = 2
    have hX₂_set : {x : Fin (2 ^ r) → ZMod 2 | coveringMultiplicity C x = 2} = (X₂ : Set _) := by
      ext x; simp [X₂, f]
    have hX₂_card : (X₂.card : ℤ) = (Nat.card C : ℤ) := by
      have hterm : ∀ x : Fin (2 ^ r) → ZMod 2, ((f x : ℤ) - 1) = if f x = 2 then 1 else 0 :=
        fun x ↦ by rcases h12 x with h | h <;> simp [h]
      rw [← hf_tot, Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_filter]; simp [X₂]
    rw [hX₂_set, Set.ncard_coe_finset]; exact_mod_cast hX₂_card

/-- Every word has covering multiplicity `1` or `2` with respect to an NP1CC `C`. -/
theorem coveringMultiplicity_eq_one_or_two_of_isNP1CC {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (x : Fin (2 ^ r) → ZMod 2) :
    coveringMultiplicity C x = 1 ∨ coveringMultiplicity C x = 2 :=
  (np1cc_multiplicity_summary hC).1 x

/-- Every non-codeword of an NP1CC `C` has a unique word at distance `≤ 1` with covering
multiplicity `2`. -/
theorem existsUnique_coveringMultiplicity_two_of_not_mem_isNP1CC {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C)
    {z : Fin (2 ^ r) → ZMod 2} (hz : z ∉ C) :
    ∃! x : Fin (2 ^ r) → ZMod 2, hammingDist z x ≤ 1 ∧ coveringMultiplicity C x = 2 :=
  (np1cc_multiplicity_summary hC).2.1 z hz

/-- The number of words with covering multiplicity `2` in an NP1CC `C` equals `Nat.card C`. -/
theorem ncard_coveringMultiplicity_eq_two_of_isNP1CC {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C) :
    ({x : Fin (2 ^ r) → ZMod 2 | coveringMultiplicity C x = 2}).ncard = Nat.card C :=
  (np1cc_multiplicity_summary hC).2.2

/-- Whenever `d(c, c') = 2`, there are exactly two midwords `x` with `d(c, x) = d(c', x) = 1`. -/
theorem ncard_midwords_eq_two {ι : Type*} [Fintype ι] {c c' : ι → ZMod 2}
    (hdist : hammingDist c c' = 2) :
    ({x : ι → ZMod 2 | IsMidwordOfPair c c' x}).ncard = 2 := by
  classical
  have hnorm : hammingNorm (c + c') = 2 := by rwa [← hammingDist_eq_hammingNorm_add]
  obtain ⟨i₁, i₂, hne, heq⟩ := TauCeti.eq_single_add_single_of_hammingNorm_eq_two hnorm
  have hset : {x : ι → ZMod 2 | IsMidwordOfPair c c' x} =
      ({c + Pi.single (M := fun _ ↦ ZMod 2) i₁ 1,
        c + Pi.single (M := fun _ ↦ ZMod 2) i₂ 1} : Set (ι → ZMod 2)) := by
    ext x; rw [Set.mem_ofPred_eq, isMidwordOfPair_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hcx, hc'x⟩
      obtain ⟨k, rfl⟩ := (TauCeti.hammingDist_eq_one_iff_exists_single c x).mp hcx
      have hnorm' : hammingNorm ((c + c') + Pi.single (M := fun _ ↦ ZMod 2) k 1) = 1 := by
        rwa [add_right_comm, ← hammingDist_eq_hammingNorm_add, hammingDist_comm]
      rw [heq, hammingNorm_add_single_one_local, ← heq, hnorm] at hnorm'
      have hnz : (Pi.single (M := fun _ ↦ ZMod 2) i₁ (1 : ZMod 2) +
          Pi.single (M := fun _ ↦ ZMod 2) i₂ 1) k ≠ 0 := by
        rw [← heq]; by_contra hz; simp [hz] at hnorm'
      by_cases hk1 : k = i₁
      · exact Or.inl (hk1 ▸ rfl)
      · by_cases hk2 : k = i₂
        · exact Or.inr (hk2 ▸ rfl)
        · exfalso; apply hnz; simp [Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2]
    · rintro (rfl | rfl)
      · refine ⟨hdist, (TauCeti.hammingDist_eq_one_iff_exists_single c _).mpr ⟨i₁, rfl⟩, ?_⟩
        rw [hammingDist_comm, hammingDist_eq_hammingNorm_add, add_right_comm c _ c', heq,
          add_assoc, add_comm (Pi.single i₂ 1), ← add_assoc, zmod2_add_self_local, zero_add,
          hammingNorm_pi_single_one]
      · refine ⟨hdist, (TauCeti.hammingDist_eq_one_iff_exists_single c _).mpr ⟨i₂, rfl⟩, ?_⟩
        rw [hammingDist_comm, hammingDist_eq_hammingNorm_add, add_right_comm c _ c', heq,
          add_assoc, zmod2_add_self_local, add_zero, hammingNorm_pi_single_one]
  rw [hset, Set.ncard_pair (fun h ↦ hne (add_single_injective c h))]

private theorem exists_partner_of_isNP1CC {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) {c : Fin (2 ^ r) → ZMod 2} (hc : c ∈ C) :
    ∃ c' ∈ C, hammingDist c c' = 1 ∨ hammingDist c c' = 2 := by
  classical
  let C' := codeTranslate c C
  have hC' : IsNP1CC r C' := isNP1CC_codeTranslate.mpr hC
  have hr : 2 ≤ r := (isNP1CC_def r C ▸ hC).1
  have h0 : (0 : Fin (2 ^ r) → ZMod 2) ∈ C' := by
    simpa [C', mem_codeTranslate, zmod2_add_self_local] using hc
  by_contra hnone
  have hno12 : ∀ c' ∈ C', hammingNorm c' ≠ 1 ∧ hammingNorm c' ≠ 2 := fun c' hc' ↦ by
    have hmem : c + c' ∈ C := by simpa [C', mem_codeTranslate] using hc'
    have hdist : hammingDist c (c + c') = hammingNorm c' := by
      rw [hammingDist_eq_hammingNorm_add, zmod2_add_cancel_local]
    exact ⟨fun h1 ↦ hnone ⟨c + c', hmem, Or.inl (hdist.trans h1)⟩,
      fun h2 ↦ hnone ⟨c + c', hmem, Or.inr (hdist.trans h2)⟩⟩
  have hf0 : coveringMultiplicity C' 0 = 1 := by
    have heq : {c' ∈ C' | hammingDist (0 : Fin (2 ^ r) → ZMod 2) c' ≤ 1} = {0} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hammingDist_zero_left]
      exact ⟨fun ⟨hyC, hy1⟩ ↦ hammingNorm_eq_zero.mp (by have := (hno12 y hyC).1; omega),
        fun hy ↦ hy ▸ ⟨h0, by simp⟩⟩
    rw [coveringMultiplicity_def, heq, Set.ncard_singleton]
  let W₁ : Finset (Fin (2 ^ r) → ZMod 2) := Finset.univ.filter fun z ↦ hammingNorm z = 1
  let W₂ : Finset (Fin (2 ^ r) → ZMod 2) := Finset.univ.filter fun x ↦ hammingNorm x = 2
  let S₂ : Finset (Fin (2 ^ r) → ZMod 2) := W₂.filter fun x ↦ coveringMultiplicity C' x = 2
  have hfW₁ : ∀ z ∈ W₁, coveringMultiplicity C' z = 1 := fun z hz ↦ by
    rw [Finset.mem_filter] at hz
    have heq : {c' ∈ C' | hammingDist z c' ≤ 1} = {0} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hyC, hy1⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨h0, by simp [hz.2]⟩⟩
      have htri : hammingNorm y ≤ 2 := by
        rw [← hammingDist_zero_left]
        calc hammingDist 0 y ≤ hammingDist 0 z + hammingDist z y := hammingDist_triangle 0 z y
          _ ≤ 1 + 1 := by rw [hammingDist_zero_left, hz.2]; omega
      exact hammingNorm_eq_zero.mp (by have := hno12 y hyC; omega)
    rw [coveringMultiplicity_def, heq, Set.ncard_singleton]
  have hS₂_card : 2 * S₂.card = W₁.card := by
    have hL : ∀ z ∈ W₁, (S₂.filter fun x ↦ hammingDist z x ≤ 1).card = 1 := fun z hz ↦ by
      have hz1 : hammingNorm z = 1 := (Finset.mem_filter.mp hz).2
      obtain ⟨x, ⟨hxz, hxf⟩, huniq⟩ := existsUnique_coveringMultiplicity_two_of_not_mem_isNP1CC hC'
        (fun h ↦ (hno12 z h).1 hz1)
      have hx2 : hammingNorm x = 2 := by
        have htri : hammingNorm x ≤ 2 := by
          rw [← hammingDist_zero_left]
          calc hammingDist 0 x ≤ hammingDist 0 z + hammingDist z x := hammingDist_triangle 0 z x
            _ ≤ 1 + 1 := by rw [hammingDist_zero_left, hz1]; omega
        have hx0 : x ≠ 0 := fun h ↦ by rw [h, hf0] at hxf; omega
        have hx1 : hammingNorm x ≠ 1 := fun h ↦ by
          have := hfW₁ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); omega
        have : hammingNorm x ≠ 0 := fun h ↦ hx0 (hammingNorm_eq_zero.mp h)
        omega
      refine Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy ↦ ?_⟩⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, hxf⟩, hxz⟩
      · simp only [S₂, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact huniq y ⟨hy.2, hy.1.2⟩
    have hR : ∀ x ∈ S₂, (W₁.filter fun z ↦ hammingDist z x ≤ 1).card = 2 := fun x hx ↦ by
      simp only [S₂, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨i₁, i₂, hne, rfl⟩ := TauCeti.eq_single_add_single_of_hammingNorm_eq_two hx.1
      have heq : W₁.filter (fun z ↦ hammingDist z
          (Pi.single (M := fun _ ↦ ZMod 2) i₁ 1 + Pi.single i₂ 1) ≤ 1) =
          {Pi.single (M := fun _ ↦ ZMod 2) i₁ 1, Pi.single i₂ 1} := by
        ext z; simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hz1, hzx⟩
          obtain ⟨k, rfl⟩ := TauCeti.eq_single_of_hammingNorm_eq_one hz1
          have hne_eq : Pi.single (M := fun _ ↦ ZMod 2) k (1 : ZMod 2) ≠
              Pi.single i₁ 1 + Pi.single i₂ 1 := fun h ↦ by
            have := congrArg hammingNorm h; rw [hammingNorm_pi_single_one, hx.1] at this; omega
          have hd1 : hammingDist (Pi.single (M := fun _ ↦ ZMod 2) k (1 : ZMod 2))
              (Pi.single i₁ 1 + Pi.single i₂ 1) = 1 :=
            le_antisymm hzx (Nat.pos_of_ne_zero (fun h0 ↦ hne_eq (hammingDist_eq_zero.mp h0)))
          rw [hammingDist_eq_hammingNorm_add, add_comm] at hd1
          by_cases hk1 : k = i₁
          · exact Or.inl (hk1 ▸ rfl)
          · by_cases hk2 : k = i₂
            · exact Or.inr (hk2 ▸ rfl)
            · exfalso; rw [hammingNorm_add_single_one_local,
                ite_eq_left_iff.mpr (fun h ↦ by
                  simp [Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2] at h), hx.1] at hd1
              omega
        · rintro (rfl | rfl)
          · refine ⟨hammingNorm_pi_single_one i₁, ?_⟩
            rw [hammingDist_eq_hammingNorm_add, ← add_assoc, zmod2_add_self_local, zero_add,
              hammingNorm_pi_single_one]
          · refine ⟨hammingNorm_pi_single_one i₂, ?_⟩
            rw [hammingDist_eq_hammingNorm_add, add_left_comm, zmod2_add_self_local, add_zero,
              hammingNorm_pi_single_one]
      rw [heq, Finset.card_pair]; intro h; apply hne
      have := congrFun h i₁; simp [Pi.single_eq_of_ne hne] at this
    calc 2 * S₂.card = ∑ _x ∈ S₂, 2 := by simp [mul_comm]
      _ = ∑ x ∈ S₂, (W₁.filter fun z ↦ hammingDist z x ≤ 1).card := (Finset.sum_congr rfl hR).symm
      _ = ∑ x ∈ S₂, ∑ z ∈ W₁, if hammingDist z x ≤ 1 then 1 else 0 := by
          simp_rw [Finset.card_filter]
      _ = ∑ z ∈ W₁, ∑ x ∈ S₂, if hammingDist z x ≤ 1 then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ W₁, (S₂.filter fun x ↦ hammingDist z x ≤ 1).card := by simp_rw [Finset.card_filter]
      _ = ∑ _z ∈ W₁, 1 := Finset.sum_congr rfl hL
      _ = W₁.card := by simp
  have hW_card : ∀ k, (Finset.univ.filter fun z : Fin (2 ^ r) → ZMod 2 ↦ hammingNorm z = k).card =
      (2 ^ r).choose k := fun k ↦ by
    have hsp : Finset.univ.filter (fun z : Fin (2 ^ r) → ZMod 2 ↦ hammingNorm z = k) =
        TauCeti.hammingSphere 0 k := by
      ext z; simp [TauCeti.mem_hammingSphere, hammingDist_zero_left]
    rw [hsp, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, ZMod.card,
      Fintype.card_fin]; simp
  have hpow_id : (2 ^ r).choose 2 + 2 ^ (r - 1) = 2 ^ (2 * r - 1) := by
    have hr1 : 1 ≤ r := by omega
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr1]
    have hch : (2 ^ r).choose 2 = 2 ^ (r - 1) * (2 ^ r - 1) := by
      rw [Nat.choose_two_right, h2r, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have h1le : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    calc (2 ^ r).choose 2 + 2 ^ (r - 1) = 2 ^ (r - 1) * (2 ^ r - 1) + 2 ^ (r - 1) * 1 := by
          rw [hch, mul_one]
      _ = 2 ^ (r - 1) * 2 ^ r := by rw [← mul_add, Nat.sub_add_cancel h1le]
      _ = 2 ^ (2 * r - 1) := by rw [← pow_add]; congr 1; omega
  have hsum_lhs : ∑ x ∈ W₂, coveringMultiplicity C' x = 2 ^ (2 * r - 1) := by
    have hterm : ∀ x ∈ W₂, coveringMultiplicity C' x = 1 + if x ∈ S₂ then 1 else 0 := fun x hx ↦ by
      rcases coveringMultiplicity_eq_one_or_two_of_isNP1CC hC' x with h | h
      · have hnot : x ∉ S₂ := fun hm ↦ by rw [(Finset.mem_filter.mp hm).2] at h; omega
        simp [h, hnot]
      · split_ifs with hs
        · rw [h]
        · exact absurd (Finset.mem_filter.mpr ⟨hx, h⟩) hs
    have hfilt : (W₂.filter fun x ↦ x ∈ S₂) = S₂ := by
      ext x; simp only [Finset.mem_filter, S₂, and_iff_right_iff_imp]
      exact fun h ↦ h.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, ← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, hW_card 2]
    have hS₂_val : S₂.card = 2 ^ (r - 1) := by
      have h1 : W₁.card = 2 ^ r := by rw [hW_card 1, Nat.choose_one_right]
      have : 2 * S₂.card = 2 * 2 ^ (r - 1) := by
        rw [hS₂_card, h1, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    rw [hS₂_val]; exact hpow_id
  have hfin' := Set.toFinite C'; let C'fin := hfin'.toFinset
  have hC'coe : (C'fin : Set (Fin (2 ^ r) → ZMod 2)) = C' := hfin'.coe_toFinset
  have hsum_rhs : 3 ∣ ∑ x ∈ W₂, coveringMultiplicity C' x := by
    have hswap : ∑ x ∈ W₂, coveringMultiplicity C' x =
        ∑ c' ∈ C'fin, (W₂.filter fun x ↦ hammingDist x c' ≤ 1).card := by
      have heq : ∀ x,
          coveringMultiplicity C' x = (C'fin.filter fun c' ↦ hammingDist x c' ≤ 1).card :=
        fun x ↦ by rw [← hC'coe, coveringMultiplicity_eq_card_filter]
      simp_rw [heq, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]; refine Finset.dvd_sum fun c' hc' ↦ ?_
    have hc'C : c' ∈ C' := hfin'.mem_toFinset.mp hc'
    by_cases h3 : hammingNorm c' = 3
    · have heq : W₂.filter (fun x ↦ hammingDist x c' ≤ 1) =
          (Finset.univ.filter fun k : Fin (2 ^ r) ↦ c' k ≠ 0).image
            fun k ↦ c' + Pi.single (M := fun _ ↦ ZMod 2) k 1 := by
        ext x; simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hx2, hxc⟩
          have hne : c' ≠ x := fun h ↦ by rw [← h, h3] at hx2; omega
          have h1 : hammingDist c' x = 1 := le_antisymm (hammingDist_comm c' x ▸ hxc)
            (Nat.pos_of_ne_zero (fun h0 ↦ hne (hammingDist_eq_zero.mp h0)))
          obtain ⟨k, rfl⟩ := (TauCeti.hammingDist_eq_one_iff_exists_single c' x).mp h1
          rw [hammingNorm_add_single_one_local, h3] at hx2
          refine ⟨k, ?_, rfl⟩; by_contra hk0; simp [hk0] at hx2
        · rintro ⟨k, hk, rfl⟩
          refine ⟨by rw [hammingNorm_add_single_one_local,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk), h3], ?_⟩
          rw [hammingDist_comm, (TauCeti.hammingDist_eq_one_iff_exists_single c' _).mpr ⟨k, rfl⟩]
      rw [heq, Finset.card_image_of_injective _ (add_single_injective c')]
      have hnorm3 : (Finset.univ.filter fun k : Fin (2 ^ r) ↦ c' k ≠ 0).card = 3 := h3
      rw [hnorm3]
    · have hemp : W₂.filter (fun x ↦ hammingDist x c' ≤ 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hx0 : hammingDist 0 x = 2 := by rw [hammingDist_zero_left]; exact hx.1
        have htri1 : hammingNorm c' ≤ 3 := by
          rw [← hammingDist_zero_left]
          calc hammingDist 0 c' ≤ hammingDist 0 x + hammingDist x c' := hammingDist_triangle 0 x c'
            _ ≤ 2 + 1 := by rw [hx0]; omega
        have htri2 : 1 ≤ hammingNorm c' := by
          have := hammingDist_triangle 0 c' x
          rw [hammingDist_zero_left, hx.1, hammingDist_comm c' x] at this
          omega
        have := hno12 c' hc'C; omega
      rw [hemp, Finset.card_empty]; exact dvd_zero _
  rw [hsum_lhs] at hsum_rhs
  exact absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow hsum_rhs) (by decide)

/-- In an NP1CC `C`, every codeword `c ∈ C` has `#{c' ∈ C | d(c, c') ∈ {1, 2}} = 1`. -/
theorem ncard_partners_eq_one_of_isNP1CC {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) {c : Fin (2 ^ r) → ZMod 2} (hc : c ∈ C) :
    ({c' ∈ C | hammingDist c c' = 1 ∨ hammingDist c c' = 2}).ncard = 1 := by
  classical
  have hfin := Set.toFinite C; let Cfin := hfin.toFinset
  have hCcoe : (Cfin : Set (Fin (2 ^ r) → ZMod 2)) = C := hfin.coe_toFinset
  have hCcard : Cfin.card = Nat.card C := by
    rw [← Set.ncard_coe_finset, hCcoe, Nat.card_coe_set_eq]
  let X₂ : Finset (Fin (2 ^ r) → ZMod 2) :=
    Finset.univ.filter fun x ↦ coveringMultiplicity C x = 2
  have hX₂_card : X₂.card = Cfin.card := by
    have hset : {x : Fin (2 ^ r) → ZMod 2 | coveringMultiplicity C x = 2} = (X₂ : Set _) := by
      ext x; simp [X₂]
    have h := ncard_coveringMultiplicity_eq_two_of_isNP1CC hC
    rw [hset, Set.ncard_coe_finset, ← hCcard] at h; exact h
  let P : (Fin (2 ^ r) → ZMod 2) → Finset (Fin (2 ^ r) → ZMod 2) :=
    fun c₁ ↦ Cfin.filter fun c' ↦ hammingDist c₁ c' = 1 ∨ hammingDist c₁ c' = 2
  let M : (Fin (2 ^ r) → ZMod 2) → (Fin (2 ^ r) → ZMod 2) → Finset (Fin (2 ^ r) → ZMod 2) :=
    fun c₁ c₂ ↦ Finset.univ.filter fun x ↦ hammingDist c₁ x ≤ 1 ∧ hammingDist c₂ x ≤ 1
  have hM_card : ∀ c₁ c₂, hammingDist c₁ c₂ = 1 ∨ hammingDist c₁ c₂ = 2 → (M c₁ c₂).card = 2 := by
    intro c₁ c₂ h12; rcases h12 with h1 | h2
    · have heq : M c₁ c₂ = {c₁, c₂} := by
        ext x; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx1, hx2⟩; by_contra hne; push Not at hne
          have h1' : hammingDist c₁ x = 1 :=
            le_antisymm hx1 (Nat.pos_of_ne_zero (fun h0 ↦ hne.1 (hammingDist_eq_zero.mp h0).symm))
          have h2' : hammingDist c₂ x = 1 :=
            le_antisymm hx2 (Nat.pos_of_ne_zero (fun h0 ↦ hne.2 (hammingDist_eq_zero.mp h0).symm))
          obtain ⟨i, hi⟩ := (TauCeti.hammingDist_eq_one_iff_exists_single c₁ x).mp h1'
          obtain ⟨j, hj⟩ := (TauCeti.hammingDist_eq_one_iff_exists_single c₂ x).mp h2'
          have hadd : c₁ + c₂ = Pi.single (M := fun _ ↦ ZMod 2) i 1 + Pi.single j 1 := by
            ext a
            have ha1 := congrFun hi a; have ha2 := congrFun hj a
            simp only [Pi.add_apply] at ha1 ha2 ⊢
            generalize c₁ a = p at ha1 ⊢; generalize c₂ a = q at ha2 ⊢
            generalize x a = t at ha1 ha2
            generalize (Pi.single i (1 : ZMod 2) : Fin (2 ^ r) → ZMod 2) a = u at ha1 ⊢
            generalize (Pi.single j (1 : ZMod 2) : Fin (2 ^ r) → ZMod 2) a = v at ha2 ⊢
            revert p q t u v ha1 ha2; decide
          have hd : hammingDist c₁ c₂ =
              hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i 1 + Pi.single j 1) := by
            rw [hammingDist_eq_hammingNorm_add, hadd]
          by_cases hij : i = j
          · rw [hij, zmod2_add_self_local, hammingNorm_zero] at hd; omega
          · have h0 : Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) j = 0 :=
              Pi.single_eq_of_ne (Ne.symm hij) 1
            rw [hammingNorm_add_single_one_local,
              ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), hammingNorm_pi_single_one] at hd
            omega
        · rintro (rfl | rfl)
          · exact ⟨by simp, by rw [hammingDist_comm, h1]⟩
          · exact ⟨by rw [h1], by simp⟩
      rw [heq, Finset.card_pair (fun h ↦ by subst h; simp at h1)]
    · have hset : {x : Fin (2 ^ r) → ZMod 2 | IsMidwordOfPair c₁ c₂ x} = (M c₁ c₂ : Set _) := by
        ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ,
          true_and, isMidwordOfPair_def]
        refine ⟨fun ⟨_, h⟩ ↦ ⟨h.1.le, h.2.le⟩, fun ⟨hx1, hx2⟩ ↦
          ⟨h2, le_antisymm hx1 ?_, le_antisymm hx2 ?_⟩⟩
        · by_contra h0; have : c₁ = x := hammingDist_eq_zero.mp (by omega)
          subst this; rw [hammingDist_comm] at hx2; omega
        · by_contra h0; have : c₂ = x := hammingDist_eq_zero.mp (by omega)
          subst this; omega
      have hn2 := ncard_midwords_eq_two h2
      rwa [hset, Set.ncard_coe_finset] at hn2
  have hrow : ∀ c₁ ∈ Cfin, (X₂.filter fun x ↦ hammingDist c₁ x ≤ 1).card = 2 * (P c₁).card := by
    intro c₁ hc₁
    have hbiU : X₂.filter (fun x ↦ hammingDist c₁ x ≤ 1) = (P c₁).biUnion (M c₁) := by
      ext x; simp only [X₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        P, M]
      constructor
      · rintro ⟨hx2, hcx⟩
        rw [← hCcoe, coveringMultiplicity_eq_card_filter] at hx2
        have hlt : 1 < (Cfin.filter fun c₂ ↦ hammingDist x c₂ ≤ 1).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
        rw [Finset.mem_filter] at ha hb
        obtain ⟨c₂, hc₂C, hxc₂, hne⟩ : ∃ c₂ ∈ Cfin, hammingDist x c₂ ≤ 1 ∧ c₂ ≠ c₁ := by
          by_cases h : a = c₁
          · exact ⟨b, hb.1, hb.2, fun hb1 ↦ hab (h.trans hb1.symm)⟩
          · exact ⟨a, ha.1, ha.2, h⟩
        have htri : hammingDist c₁ c₂ ≤ 2 := by
          calc hammingDist c₁ c₂ ≤ hammingDist c₁ x + hammingDist x c₂ :=
              hammingDist_triangle c₁ x c₂
            _ ≤ 1 + 1 := by omega
        have hpos : 1 ≤ hammingDist c₁ c₂ :=
          Nat.pos_of_ne_zero (fun h0 ↦ hne (hammingDist_eq_zero.mp h0).symm)
        refine ⟨c₂, ⟨hc₂C, by omega⟩, hcx, by rwa [hammingDist_comm]⟩
      · rintro ⟨c₂, ⟨hc₂C, h12⟩, hx1, hx2⟩
        have hne : c₁ ≠ c₂ := fun h ↦ by subst h; simp at h12
        have hle2 : 2 ≤ coveringMultiplicity C x := by
          rw [← hCcoe, coveringMultiplicity_eq_card_filter]
          have hsub : ({c₁, c₂} : Finset _) ⊆ Cfin.filter fun d ↦ hammingDist x d ≤ 1 := by
            intro d hd; rw [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hc₁, by rwa [hammingDist_comm]⟩
            · exact Finset.mem_filter.mpr ⟨hc₂C, by rwa [hammingDist_comm]⟩
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        have hle' := coveringMultiplicity_eq_one_or_two_of_isNP1CC hC x
        exact ⟨by omega, hx1⟩
    have hpdisj : (P c₁ : Set (Fin (2 ^ r) → ZMod 2)).PairwiseDisjoint (M c₁) := by
      intro d₁ hd₁ d₂ hd₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_coe, P, Finset.mem_filter] at hd₁ hd₂
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      have h3 : 3 ≤ coveringMultiplicity C x := by
        rw [← hCcoe, coveringMultiplicity_eq_card_filter]
        have hne1 : c₁ ≠ d₁ := fun h ↦ by subst h; simp at hd₁
        have hne2 : c₁ ≠ d₂ := fun h ↦ by subst h; simp at hd₂
        have hsub : insert c₁ ({d₁, d₂} : Finset _) ⊆ Cfin.filter fun d ↦ hammingDist x d ≤ 1 := by
          intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hc₁, by rw [hammingDist_comm]; exact hx1.1⟩
          · exact Finset.mem_filter.mpr ⟨hd₁.1, by rw [hammingDist_comm]; exact hx1.2⟩
          · exact Finset.mem_filter.mpr ⟨hd₂.1, by rw [hammingDist_comm]; exact hx2.2⟩
        have hnot : c₁ ∉ ({d₁, d₂} : Finset _) := by simp [hne1, hne2]
        have hcard3 : (insert c₁ ({d₁, d₂} : Finset _)).card = 3 := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne]
        exact hcard3 ▸ Finset.card_le_card hsub
      have h12 := coveringMultiplicity_eq_one_or_two_of_isNP1CC hC x; omega
    rw [hbiU, Finset.card_biUnion hpdisj]
    have hconst : ∀ c₂ ∈ P c₁, (M c₁ c₂).card = 2 := fun c₂ hc₂ ↦
      hM_card c₁ c₂ (Finset.mem_filter.mp hc₂).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_P : ∑ c₁ ∈ Cfin, (P c₁).card = Cfin.card := by
    have hdouble : ∑ c₁ ∈ Cfin, (X₂.filter fun x ↦ hammingDist c₁ x ≤ 1).card = 2 * X₂.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have hinner : ∀ x ∈ X₂, (∑ c₁ ∈ Cfin, if hammingDist c₁ x ≤ 1 then 1 else 0) = 2 := by
        intro x hx; rw [Finset.mem_filter] at hx
        have heq := hx.2
        rw [← hCcoe, coveringMultiplicity_eq_card_filter] at heq
        rw [← Finset.card_filter, show (Cfin.filter fun c₁ ↦ hammingDist c₁ x ≤ 1) =
          Cfin.filter fun c₁ ↦ hammingDist x c₁ ≤ 1 by ext c₁; simp [hammingDist_comm], heq]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : 2 * ∑ c₁ ∈ Cfin, (P c₁).card = 2 * Cfin.card := by
      calc 2 * ∑ c₁ ∈ Cfin, (P c₁).card = ∑ c₁ ∈ Cfin, 2 * (P c₁).card := Finset.mul_sum _ _ _
        _ = ∑ c₁ ∈ Cfin, (X₂.filter fun x ↦ hammingDist c₁ x ≤ 1).card :=
            (Finset.sum_congr rfl hrow).symm
        _ = 2 * Cfin.card := by rw [hdouble, hX₂_card]
    omega
  have hP_pos : ∀ c₁ ∈ Cfin, 1 ≤ (P c₁).card := fun c₁ hc₁ ↦ by
    obtain ⟨c₂, hc₂, h12⟩ := exists_partner_of_isNP1CC hC (hfin.mem_toFinset.mp hc₁)
    exact Finset.card_pos.mpr ⟨c₂, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hc₂, h12⟩⟩
  have hsum0 : ∑ c₁ ∈ Cfin, ((P c₁).card - 1) = 0 := by
    have hsub : (∑ c₁ ∈ Cfin, ((P c₁).card - 1)) + Cfin.card = ∑ c₁ ∈ Cfin, (P c₁).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c₁ hc₁ ↦ Nat.sub_add_cancel (hP_pos c₁ hc₁)
    omega
  have hP_eq : (P c).card = 1 := by
    have h0 := Finset.sum_eq_zero_iff.mp hsum0 c (hfin.mem_toFinset.mpr hc)
    have h1 := hP_pos c (hfin.mem_toFinset.mpr hc); omega
  have hset : {c' ∈ C | hammingDist c c' = 1 ∨ hammingDist c c' = 2} = (P c : Set _) := by
    ext c'; simp only [Set.mem_ofPred_eq, Finset.mem_coe, P, Finset.mem_filter]
    exact and_congr_left fun _ ↦ hfin.mem_toFinset.symm
  rwa [hset, Set.ncard_coe_finset]

/-- Unique-partner theorem of Boyvalenkov–Etzion–Rifa (2025): in an NP1CC `C`, every codeword `c`
has a unique partner `c' ∈ C` with `d(c, c') ∈ {1, 2}`, and `d(c, c'') ≥ 3` for all other
codewords `c'' ∈ C \ {c, c'}`. -/
theorem existsUnique_partner_of_isNP1CC {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) {c : Fin (2 ^ r) → ZMod 2} (hc : c ∈ C) :
    (∃! c' : Fin (2 ^ r) → ZMod 2,
        c' ∈ C ∧ (hammingDist c c' = 1 ∨ hammingDist c c' = 2)) ∧
      ∀ c' c'' : Fin (2 ^ r) → ZMod 2,
        c' ∈ C → (hammingDist c c' = 1 ∨ hammingDist c c' = 2) →
        c'' ∈ C → c'' ≠ c → c'' ≠ c' → 3 ≤ hammingDist c c'' := by
  obtain ⟨c', hc'⟩ := Set.ncard_eq_one.mp (ncard_partners_eq_one_of_isNP1CC hC hc)
  have hc'mem : c' ∈ C ∧ (hammingDist c c' = 1 ∨ hammingDist c c' = 2) := by
    have : c' ∈ ({c' ∈ C | hammingDist c c' = 1 ∨ hammingDist c c' = 2} : Set _) := by
      rw [hc']; exact Set.mem_singleton c'
    exact this
  have huniq : ∀ y, y ∈ C ∧ (hammingDist c y = 1 ∨ hammingDist c y = 2) → y = c' := by
    intro y hy
    have : y ∈ ({c' ∈ C | hammingDist c c' = 1 ∨ hammingDist c c' = 2} : Set _) := hy
    rw [hc', Set.mem_singleton_iff] at this; exact this
  refine ⟨⟨c', hc'mem, huniq⟩, fun c₁ c₂ hc₁ h12 hc₂ hne₁ hne₂ ↦ ?_⟩
  by_contra hlt
  have hd_pos : 1 ≤ hammingDist c c₂ :=
    Nat.pos_of_ne_zero (fun h0 ↦ hne₁ (hammingDist_eq_zero.mp h0).symm)
  have h21 : c₂ = c' := huniq c₂ ⟨hc₂, by omega⟩
  have h11 : c₁ = c' := huniq c₁ ⟨hc₁, h12⟩
  exact hne₂ (h21.trans h11.symm)

/-! ### 3. Lemma 2 (ENP1CC Partners) and Lemma 3 (Type A NP1CC Characterization) -/

private theorem even_hammingDist_of_same_parity {ι : Type*} [Fintype ι] {u v : ι → ZMod 2}
    (h : wordParity u = wordParity v) : Even (hammingDist u v) := by
  rw [hammingDist_eq_hammingNorm_add, ← wordParity_eq_zero_iff_even, wordParity_add, h]
  exact CharTwo.add_self_eq_zero _

/-- Lemma 2 (`arXiv:2605.12148v1`, `WD_PC_AR.tex:243–246`): in an ENP1CC `C_star`, every codeword
`c ∈ C_star` has a unique partner `c' ∈ C_star` at distance `2`, and `d(c, c'') ≥ 4` for all
`c'' ∈ C_star \ {c, c'}`. -/
theorem existsUnique_partner_of_isENP1CC {r : ℕ} {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) {c : Fin (2 ^ r + 1) → ZMod 2} (hc : c ∈ C_star) :
    (∃! c' : Fin (2 ^ r + 1) → ZMod 2, c' ∈ C_star ∧ hammingDist c c' = 2) ∧
      ∀ c' c'' : Fin (2 ^ r + 1) → ZMod 2,
        c' ∈ C_star → hammingDist c c' = 2 →
        c'' ∈ C_star → c'' ≠ c → c'' ≠ c' → 4 ≤ hammingDist c c'' := by
  have haux : ∀ {C : Set (Fin (2 ^ r) → ZMod 2)}
      (ext : (Fin (2 ^ r) → ZMod 2) → Fin (2 ^ r + 1) → ZMod 2),
      IsNP1CC r C → Function.Injective ext → C_star = ext '' C →
      (∀ a b, hammingDist (ext a) (ext b) =
        hammingDist a b + if wordParity a = wordParity b then 0 else 1) →
      (∀ a b, Even (hammingDist (ext a) (ext b))) →
      (∃! c' : Fin (2 ^ r + 1) → ZMod 2, c' ∈ C_star ∧ hammingDist c c' = 2) ∧
        ∀ c' c'' : Fin (2 ^ r + 1) → ZMod 2, c' ∈ C_star → hammingDist c c' = 2 →
          c'' ∈ C_star → c'' ≠ c → c'' ≠ c' → 4 ≤ hammingDist c c'' := by
    intro C ext hC hinj hCeq hdist heven
    subst hCeq
    rcases hc with ⟨a, ha, rfl⟩
    obtain ⟨⟨a', ⟨ha', ha12⟩, hauniq⟩, ha3⟩ := existsUnique_partner_of_isNP1CC hC ha
    have hiff : ∀ b : Fin (2 ^ r) → ZMod 2,
        hammingDist (ext a) (ext b) = 2 ↔ hammingDist a b = 1 ∨ hammingDist a b = 2 := fun b ↦ by
      have hd := hdist a b; rcases heven a b with ⟨k, hk⟩
      split_ifs at hd <;> omega
    refine ⟨⟨ext a', ⟨⟨a', ha', rfl⟩, (hiff a').mpr ha12⟩, ?_⟩, ?_⟩
    · rintro _ ⟨⟨b, hb, rfl⟩, hb2⟩
      exact congrArg ext (hauniq b ⟨hb, (hiff b).mp hb2⟩)
    · rintro _ _ ⟨b₁, hb₁, rfl⟩ hb₁2 ⟨b₂, hb₂, rfl⟩ hne1 hne2
      have hb₃ : 3 ≤ hammingDist a b₂ := ha3 b₁ b₂ hb₁ ((hiff b₁).mp hb₁2) hb₂
        (fun h ↦ hne1 (congrArg ext h)) (fun h ↦ hne2 (congrArg ext h))
      have hd := hdist a b₂; rcases heven a b₂ with ⟨k, hk⟩
      split_ifs at hd <;> omega
  rcases isENP1CC_def r C_star ▸ hC_star with ⟨C, hC, rfl | rfl⟩
  · refine haux evenExtendWord hC evenExtendWord_injective (evenExtendCode_def C)
      (fun a b ↦ by rw [evenExtendWord_def, evenExtendWord_def, hammingDist_snoc])
      (fun a b ↦ even_hammingDist_of_same_parity (by
        rw [wordParity_eq_zero_iff_even.mpr (even_hammingNorm_evenExtendWord a),
          wordParity_eq_zero_iff_even.mpr (even_hammingNorm_evenExtendWord b)]))
  · refine haux oddExtendWord hC oddExtendWord_injective (oddExtendCode_def C)
      (fun a b ↦ by
        rw [oddExtendWord_def, oddExtendWord_def, hammingDist_snoc]
        have hiff : wordParity a + 1 = wordParity b + 1 ↔ wordParity a = wordParity b := by
          generalize wordParity a = p; generalize wordParity b = q; revert p q; decide
        simp only [hiff])
      (fun a b ↦ even_hammingDist_of_same_parity (by
        rw [wordParity_eq_one_iff_odd.mpr (odd_hammingNorm_oddExtendWord a),
          wordParity_eq_one_iff_odd.mpr (odd_hammingNorm_oddExtendWord b)]))

private theorem hammingDist_comp_equiv_local {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (x y : β → ZMod 2) : hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  simp only [hammingDist, Function.comp_apply]
  exact Finset.card_bij (fun a _ ↦ e a) (fun _ ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩)

private theorem hammingNorm_comp_equiv_local {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (x : β → ZMod 2) : hammingNorm (x ∘ e) = hammingNorm x := by
  simpa using hammingDist_comp_equiv_local e x 0

/-- Lemma 3: for `2 ≤ r`, an NP1CC of length `2 ^ r` is of Type A if and
only if it is the union of an even translate of an extended `1`-perfect code and an odd translate
of an extended `1`-perfect code. -/
theorem lem_TypeA {r : ℕ} (hr : 2 ≤ r) {C : Set (Fin (2 ^ r) → ZMod 2)} :
    (IsNP1CC r C ∧ IsTypeANP1CC C) ↔
      ∃ E₀ E₁ : Set (Fin (2 ^ r) → ZMod 2),
        IsEvenTranslateExtendedPerfectCode r E₀ ∧
          IsOddTranslateExtendedPerfectCode r E₁ ∧ C = E₀ ∪ E₁ := by
  classical
  have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
  have hpow_half : 2 ^ (2 ^ r - r) = 2 * 2 ^ (2 ^ r - r - 1) := by
    rw [mul_comm, ← pow_succ]; congr 1; omega
  constructor
  · rintro ⟨hC, hA⟩
    let E₀ : Set (Fin (2 ^ r) → ZMod 2) := {c ∈ C | Even (hammingNorm c)}
    let E₁ : Set (Fin (2 ^ r) → ZMod 2) := {c ∈ C | Odd (hammingNorm c)}
    have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun c hc₀ hc₁ ↦
      (Nat.not_even_iff_odd.mpr hc₁.2) hc₀.2
    have hUnion : C = E₀ ∪ E₁ := by
      ext c; simp only [E₀, E₁, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hc ↦ (Nat.even_or_odd (hammingNorm c)).elim (fun h ↦ Or.inl ⟨hc, h⟩)
        (fun h ↦ Or.inr ⟨hc, h⟩), fun h ↦ h.elim And.left And.left⟩
    have hpartner : ∀ c ∈ C, ∃! c' ∈ C, hammingDist c c' = 1 := fun c hc ↦ by
      obtain ⟨⟨c', ⟨hc', h12⟩, huniq⟩, -⟩ := existsUnique_partner_of_isNP1CC hC hc
      have hc1 : hammingDist c c' = 1 :=
        ((isTypeANP1CC_def C).mp hA) ((areNP1CCPartners_def C c c').mpr ⟨hc, hc', h12⟩)
      exact ⟨c', ⟨hc', hc1⟩, fun y ⟨hyC, hy1⟩ ↦ huniq y ⟨hyC, Or.inl hy1⟩⟩
    have hflip : ∀ c c' : Fin (2 ^ r) → ZMod 2,
        hammingDist c c' = 1 → (Even (hammingNorm c) ↔ Odd (hammingNorm c')) := by
      intro c c' h1
      have hw : wordParity (c + c') = 1 := wordParity_eq_one_iff_odd.mpr
        (by rw [← hammingDist_eq_hammingNorm_add, h1]; exact ⟨0, rfl⟩)
      rw [wordParity_add] at hw
      rw [← wordParity_eq_zero_iff_even, ← wordParity_eq_one_iff_odd]
      generalize wordParity c = p at hw ⊢; generalize wordParity c' = q at hw ⊢
      revert p q hw; decide
    let partner : E₀ → E₁ := fun ⟨c, hc⟩ ↦
      let h := (hpartner c hc.1).exists
      ⟨h.choose, h.choose_spec.1, (hflip c h.choose h.choose_spec.2).mp hc.2⟩
    let partnerInv : E₁ → E₀ := fun ⟨c, hc⟩ ↦
      let h := (hpartner c hc.1).exists
      ⟨h.choose, h.choose_spec.1,
        (hflip h.choose c (hammingDist_comm c _ ▸ h.choose_spec.2)).mpr hc.2⟩
    have hbij : Nat.card E₀ = Nat.card E₁ := by
      refine Nat.card_congr
        { toFun := partner, invFun := partnerInv, left_inv := ?_, right_inv := ?_ }
      · rintro ⟨c, hc⟩; apply Subtype.ext
        let c₁ := (hpartner c hc.1).exists.choose
        have hc₁ : c₁ ∈ C ∧ hammingDist c c₁ = 1 := (hpartner c hc.1).exists.choose_spec
        exact ((hpartner c₁ hc₁.1).unique ((hpartner c₁ hc₁.1).exists.choose_spec)
          ⟨hc.1, hammingDist_comm c c₁ ▸ hc₁.2⟩)
      · rintro ⟨c, hc⟩; apply Subtype.ext
        let c₁ := (hpartner c hc.1).exists.choose
        have hc₁ : c₁ ∈ C ∧ hammingDist c c₁ = 1 := (hpartner c hc.1).exists.choose_spec
        exact ((hpartner c₁ hc₁.1).unique ((hpartner c₁ hc₁.1).exists.choose_spec)
          ⟨hc.1, hammingDist_comm c c₁ ▸ hc₁.2⟩)
    have hcard_sum : Nat.card E₀ + Nat.card E₁ = 2 ^ (2 ^ r - r) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        ← Set.ncard_union_eq hdisj (Set.toFinite E₀) (Set.toFinite E₁), ← hUnion,
        ← Nat.card_coe_set_eq]
      exact (isNP1CC_def r C ▸ hC).2.2
    have hcard0 : Nat.card E₀ = 2 ^ (2 ^ r - r - 1) := by omega
    have hcard1 : Nat.card E₁ = 2 ^ (2 ^ r - r - 1) := by omega
    have h2le : 2 ≤ 2 ^ (2 ^ r - r - 1) := by
      have h2r_aux : ∀ m, 2 ≤ m → m + 2 ≤ 2 ^ m := fun m hm ↦ by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ k _ ih => have := @Nat.one_le_two_pow k; rw [pow_succ]; omega
      have h2r : r + 2 ≤ 2 ^ r := h2r_aux r hr
      exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hmin0 : 4 ≤ E₀.hammingMinDist := by
      have hnt : E₀.Nontrivial :=
        Set.one_lt_ncard_iff_nontrivial.mp (Nat.card_coe_set_eq E₀ ▸ by omega)
      rw [Set.le_hammingMinDist_iff hnt]; intro u hu v hv huv
      have hev : Even (hammingDist u v) := even_hammingDist_of_same_parity
        (by rw [wordParity_eq_zero_iff_even.mpr hu.2, wordParity_eq_zero_iff_even.mpr hv.2])
      have hpos : 0 < hammingDist u v :=
        Nat.pos_of_ne_zero (fun h0 ↦ huv (hammingDist_eq_zero.mp h0))
      have hne2 : hammingDist u v ≠ 2 := fun h2 ↦ by
        have hp : AreNP1CCPartners C u v := (areNP1CCPartners_def C u v).mpr ⟨hu.1, hv.1, Or.inr h2⟩
        have h1 : hammingDist u v = 1 := ((isTypeANP1CC_def C).mp hA) hp
        omega
      rcases hev with ⟨k, hk⟩; omega
    have hmin1 : 4 ≤ E₁.hammingMinDist := by
      have hnt : E₁.Nontrivial :=
        Set.one_lt_ncard_iff_nontrivial.mp (Nat.card_coe_set_eq E₁ ▸ by omega)
      rw [Set.le_hammingMinDist_iff hnt]; intro u hu v hv huv
      have hev : Even (hammingDist u v) := even_hammingDist_of_same_parity
        (by rw [wordParity_eq_one_iff_odd.mpr hu.2, wordParity_eq_one_iff_odd.mpr hv.2])
      have hpos : 0 < hammingDist u v :=
        Nat.pos_of_ne_zero (fun h0 ↦ huv (hammingDist_eq_zero.mp h0))
      have hne2 : hammingDist u v ≠ 2 := fun h2 ↦ by
        have hp : AreNP1CCPartners C u v := (areNP1CCPartners_def C u v).mpr ⟨hu.1, hv.1, Or.inr h2⟩
        have h1 : hammingDist u v = 1 := ((isTypeANP1CC_def C).mp hA) hp
        omega
      rcases hev with ⟨k, hk⟩; omega
    exact ⟨E₀, E₁,
      isEvenTranslateExtendedPerfectCode_iff.mpr
        ((isExtendedPerfectCode_iff_even_minDist hr).mpr ⟨hcard0, fun _ h ↦ h.2, hmin0⟩),
      (isOddTranslateExtendedPerfectCode_iff_odd_minDist hr).mpr ⟨hcard1, fun _ h ↦ h.2, hmin1⟩,
      hUnion⟩
  · rintro ⟨E₀, E₁, hE₀, hE₁, rfl⟩
    have hE₀ext := isEvenTranslateExtendedPerfectCode_iff.mp hE₀
    have ⟨hcard0, hev0, hmin0⟩ := (isExtendedPerfectCode_iff_even_minDist hr).mp hE₀ext
    have ⟨hcard1, hodd1, hmin1⟩ := (isOddTranslateExtendedPerfectCode_iff_odd_minDist hr).mp hE₁
    have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun c hc₀ hc₁ ↦
      (Nat.not_even_iff_odd.mpr (hodd1 c hc₁)) (hev0 c hc₀)
    have hcard : Nat.card (E₀ ∪ E₁ : Set _) = 2 ^ (2 ^ r - r) := by
      rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard0, hcard1, ← two_mul, ← hpow_half]
    have hne : (E₀ ∪ E₁).Nonempty := by
      have hpos : 0 < Nat.card (E₀ ∪ E₁ : Set _) := by rw [hcard]; positivity
      obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨x, hx⟩
    have hcov_le : TauCeti.coveringRadius (E₀ ∪ E₁) ≤ 1 := by
      rw [TauCeti.coveringRadius_le_iff hne]; intro y
      let y' := y ∘ finPredSuccEquiv r
      let u := punctureLastWord y'
      have hy_re : y = y' ∘ (finPredSuccEquiv r).symm := by ext i; simp [y']
      by_cases hyev : Even (hammingNorm y)
      · rcases isOddTranslateExtendedPerfectCode_iff_oddExtend.mp hE₁ with ⟨P₁, hP₁, hE₁eq⟩
        obtain ⟨p, hp, hup⟩ := (TauCeti.isPerfectCode_iff.mp hP₁).2 u
        rw [TauCeti.mem_hammingBall] at hup
        refine ⟨oddExtendWord p ∘ (finPredSuccEquiv r).symm,
          Or.inr (hE₁eq ▸ ⟨oddExtendWord p, oddExtendCode_def P₁ ▸ ⟨p, hp, rfl⟩, rfl⟩), ?_⟩
        have hy'ev : Even (hammingNorm y') :=
          (hammingNorm_comp_equiv_local (finPredSuccEquiv r) y).symm ▸ hyev
        rw [TauCeti.mem_hammingBall, hy_re, hammingDist_comp_equiv_local,
          mem_even_code_iff_snoc.mp hy'ev, evenExtendWord_def, oddExtendWord_def,
          hammingDist_snoc]
        change (hammingDist p u +
          if wordParity p + 1 = wordParity u then 0 else 1) ≤ 1
        rcases (by omega : hammingDist p u = 0 ∨ hammingDist p u = 1) with h0 | h1
        · have hu : p = u := hammingDist_eq_zero.mp h0
          rw [h0, hu]; simp
        · have hw : wordParity u ≠ wordParity p := fun heq ↦ by
            have hev := even_hammingDist_of_same_parity heq
            rw [hammingDist_comm, h1] at hev; exact absurd hev (by decide)
          have hpar : wordParity p + 1 = wordParity u := by
            generalize wordParity u = a at hw ⊢; generalize wordParity p = b at hw ⊢
            revert a b hw; decide
          rw [h1, hpar]; simp
      · rcases isExtendedPerfectCode_def r E₀ ▸ hE₀ext with ⟨P₀, hP₀, hE₀eq⟩
        obtain ⟨p, hp, hup⟩ := (TauCeti.isPerfectCode_iff.mp hP₀).2 u
        rw [TauCeti.mem_hammingBall] at hup
        refine ⟨evenExtendWord p ∘ (finPredSuccEquiv r).symm,
          Or.inl (hE₀eq ▸ ⟨evenExtendWord p, evenExtendCode_def P₀ ▸ ⟨p, hp, rfl⟩, rfl⟩), ?_⟩
        have hy'odd : Odd (hammingNorm y') :=
          (hammingNorm_comp_equiv_local (finPredSuccEquiv r) y).symm ▸
            (Nat.not_even_iff_odd.mp hyev)
        rw [TauCeti.mem_hammingBall, hy_re, hammingDist_comp_equiv_local,
          mem_odd_code_iff_snoc.mp hy'odd, oddExtendWord_def, evenExtendWord_def,
          hammingDist_snoc]
        change (hammingDist p u +
          if wordParity p = wordParity u + 1 then 0 else 1) ≤ 1
        rcases (by omega : hammingDist p u = 0 ∨ hammingDist p u = 1) with h0 | h1
        · have hu : p = u := hammingDist_eq_zero.mp h0
          rw [h0, hu]; simp
        · have hw : wordParity u ≠ wordParity p := fun heq ↦ by
            have hev := even_hammingDist_of_same_parity heq
            rw [hammingDist_comm, h1] at hev; exact absurd hev (by decide)
          have hpar : wordParity p = wordParity u + 1 := by
            generalize wordParity u = a at hw ⊢; generalize wordParity p = b at hw ⊢
            revert a b hw; decide
          rw [h1, hpar]; simp
    have hcov_ne : TauCeti.coveringRadius (E₀ ∪ E₁) ≠ 0 := by
      intro h0
      have hcov0 := sphere_covering_bound_binary hne h0.le
      rw [zero_add, Finset.sum_range_one, Nat.choose_zero_right, mul_one, hcard] at hcov0
      have hlt : 2 ^ (2 ^ r - r) < 2 ^ (2 ^ r) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    refine ⟨(isNP1CC_def r (E₀ ∪ E₁)).mpr
      ⟨hr, le_antisymm hcov_le (Nat.pos_of_ne_zero hcov_ne), hcard⟩, ?_⟩
    rw [isTypeANP1CC_def]; intro c c' hp
    rcases (areNP1CCPartners_def (E₀ ∪ E₁) c c').mp hp with ⟨hc, hc', h1 | h2⟩
    · exact h1
    · exfalso
      have hne : c ≠ c' := fun h ↦ by subst h; simp at h2
      have hpar : wordParity c = wordParity c' := by
        have hw : wordParity (c + c') = 0 := wordParity_eq_zero_iff_even.mpr
          (by rw [← hammingDist_eq_hammingNorm_add, h2]; exact ⟨1, rfl⟩)
        rw [wordParity_add] at hw
        generalize wordParity c = a at hw ⊢; generalize wordParity c' = b at hw ⊢
        revert a b hw; decide
      rcases hc with hc₀ | hc₁ <;> rcases hc' with hc'₀ | hc'₁
      · have := hmin0.trans (Set.hammingMinDist_le hc₀ hc'₀ hne); omega
      · have h0 := wordParity_eq_zero_iff_even.mpr (hev0 c hc₀)
        have h1 := wordParity_eq_one_iff_odd.mpr (hodd1 c' hc'₁)
        rw [hpar, h1] at h0; revert h0; decide
      · have h1 := wordParity_eq_one_iff_odd.mpr (hodd1 c hc₁)
        have h0 := wordParity_eq_zero_iff_even.mpr (hev0 c' hc'₀)
        rw [hpar, h0] at h1; revert h1; decide
      · have := hmin1.trans (Set.hammingMinDist_le hc₁ hc'₁ hne); omega

end Papers.arxiv_2605_12148
