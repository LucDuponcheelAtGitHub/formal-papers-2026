module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22836.Defs

import Papers.arxiv_2610_22836.LocalEnergy

/-!
# Global Scale-Dependent Four-Point Approximate Additive Energy for $n + \log n$

Global scale-dependent approximate additive energy estimates (`arXiv:2610.22836v2`) for
$a_n = n + \log n$:

- **Global scale-dependent energy bound**
  (`Papers.arxiv_2610_22836.exists_card_approxEnergySet_le`):
  for $N \ge 2$ and $0 < \gamma \le 1$, $\#\mathcal{E}_N(\gamma) \ll N^2 + \gamma N^3 \log^2(2N)$,
  proved via adjacent $\gamma$-bin Cauchy–Schwarz, $\ell^2$ Minkowski summation over dyadic boxes,
  and dyadic geometric series estimates.
- **Critical scale $2/N$** (`Papers.arxiv_2610_22836.exists_card_approxEnergySet_two_div_le`):
  $\#\mathcal{E}_N(2/N) \ll N^2 \log^2(2N)$ for $N \ge 2$.

## Main declarations

- `Papers.arxiv_2610_22836.exists_card_approxEnergySet_le`: uniform scale-dependent four-point
  bound $\#\mathcal{E}_N(\gamma) \le C (N^2 + \gamma N^3 \log^2(2N))$.
- `Papers.arxiv_2610_22836.exists_card_approxEnergySet_two_div_le`: critical-scale bound
  $\#\mathcal{E}_N(2/N) \le C N^2 \log^2(2N)$.

## Source correspondence

- `energy`, `eq:energy-bound`, `eq:intro-energy`:
  `Papers.arxiv_2610_22836.exists_card_approxEnergySet_le`.
- `eq:critical-energy`: `Papers.arxiv_2610_22836.exists_card_approxEnergySet_two_div_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22836

/-! ### Global scale-dependent energy bound and critical scale $2/N$ -/

private lemma sqrt_sum_sq_finset_sum_le {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (a : ι → κ → ℝ) (ha : ∀ i ∈ I, ∀ k ∈ S, 0 ≤ a i k) :
    Real.sqrt (∑ k ∈ S, (∑ i ∈ I, a i k) ^ 2) ≤
      ∑ i ∈ I, Real.sqrt (∑ k ∈ S, a i k ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i₀ J hi₀ ih =>
    have haJ : ∀ i ∈ J, ∀ k ∈ S, 0 ≤ a i k := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hai₀ : ∀ k ∈ S, 0 ≤ a i₀ k := ha i₀ (Finset.mem_insert_self i₀ J)
    rw [Finset.sum_insert hi₀]
    set y : κ → ℝ := fun k ↦ ∑ j ∈ J, a j k
    have hy : ∀ k ∈ S, 0 ≤ y k := fun k hk ↦ Finset.sum_nonneg fun j hj ↦ haJ j hj k hk
    set X : ℝ := ∑ k ∈ S, a i₀ k ^ 2
    set Y : ℝ := ∑ k ∈ S, y k ^ 2
    have hX_nonneg : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs_sq : (∑ k ∈ S, a i₀ k * y k) ^ 2 ≤ (Real.sqrt X * Real.sqrt Y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hX_nonneg, Real.sq_sqrt hY_nonneg]
      exact Finset.sum_mul_sq_le_sq_mul_sq S (a i₀) y
    have hcs_nonneg : 0 ≤ ∑ k ∈ S, a i₀ k * y k :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (hai₀ k hk) (hy k hk)
    have hcs : ∑ k ∈ S, a i₀ k * y k ≤ Real.sqrt X * Real.sqrt Y := by
      have habs := abs_le_of_sq_le_sq' hcs_sq (by positivity)
      exact habs.2
    have hstep : Real.sqrt (∑ k ∈ S, (a i₀ k + y k) ^ 2) ≤ Real.sqrt X + Real.sqrt Y := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hexp : ∑ k ∈ S, (a i₀ k + y k) ^ 2 =
          X + 2 * (∑ k ∈ S, a i₀ k * y k) + Y := by
        have hpt : ∀ k ∈ S, (a i₀ k + y k) ^ 2 = a i₀ k ^ 2 + (2 * (a i₀ k * y k) + y k ^ 2) :=
          fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        dsimp only [X, Y]
        ring
      have hrhs : (Real.sqrt X + Real.sqrt Y) ^ 2 =
          X + 2 * (Real.sqrt X * Real.sqrt Y) + Y := by
        calc (Real.sqrt X + Real.sqrt Y) ^ 2
            = Real.sqrt X ^ 2 + 2 * (Real.sqrt X * Real.sqrt Y) + Real.sqrt Y ^ 2 := by ring
          _ = X + 2 * (Real.sqrt X * Real.sqrt Y) + Y := by
              rw [Real.sq_sqrt hX_nonneg, Real.sq_sqrt hY_nonneg]
      linarith
    have heq_lhs : (∑ k ∈ S, (∑ i ∈ insert i₀ J, a i k) ^ 2) =
        ∑ k ∈ S, (a i₀ k + y k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_insert hi₀]
    rw [heq_lhs]
    exact hstep.trans (add_le_add_right (ih haJ) _)

private noncomputable def gapBinIdx (γ : ℝ) (p : ℕ × ℕ) : ℕ :=
  ⌊gapNAddLog p.2 (p.1 : ℝ) / γ⌋₊

private noncomputable def globalGapBin (N : ℕ) (γ : ℝ) (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N).filter
    fun p ↦ gapBinIdx γ p = k

private noncomputable def boxGapBin (N P H : ℕ) (γ : ℝ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico P (2 * P) ×ˢ Finset.Ico H (2 * H)).filter
    fun p ↦ p.1 + p.2 ≤ N ∧ gapBinIdx γ p = k

private lemma gapBinIdx_lt_bound {N : ℕ} {γ : ℝ} (hγ0 : 0 < γ) {p : ℕ × ℕ}
    (hp : p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N) :
    gapBinIdx γ p < ⌊2 * (N : ℝ) / γ⌋₊ + 1 := by
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  have hn_ge : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr hp.1.1.1
  have hp2_le : (p.2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hp.1.2.2
  have hgap_le : gapNAddLog p.2 (p.1 : ℝ) ≤ 2 * (N : ℝ) :=
    (gapNAddLog_le_two_mul hn_ge).trans (by linarith)
  have hdiv_le : gapNAddLog p.2 (p.1 : ℝ) / γ ≤ 2 * (N : ℝ) / γ :=
    div_le_div_of_nonneg_right hgap_le hγ0.le
  exact Nat.lt_succ_of_le (Nat.floor_mono hdiv_le)

private lemma card_posEnergySet_le_three_mul_sum_sq (N : ℕ) {γ : ℝ} (hγ0 : 0 < γ) :
    ((posEnergySet N γ).card : ℝ) ≤
      3 * ∑ k ∈ Finset.range (⌊2 * (N : ℝ) / γ⌋₊ + 2), ((globalGapBin N γ k).card : ℝ) ^ 2 := by
  set M := ⌊2 * (N : ℝ) / γ⌋₊ + 1
  set B := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N
  let sameU := (Finset.range M).biUnion fun k ↦ globalGapBin N γ k ×ˢ globalGapBin N γ k
  let upU := (Finset.range M).biUnion fun k ↦ globalGapBin N γ k ×ˢ globalGapBin N γ (k + 1)
  let downU := (Finset.range M).biUnion fun k ↦ globalGapBin N γ (k + 1) ×ˢ globalGapBin N γ k
  have hinj_card : (posEnergySet N γ).card ≤ (sameU ∪ (upU ∪ downU)).card := by
    let φ : ℕ × ℕ × ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun q ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
    have hφ_inj : Function.Injective φ := by
      rintro ⟨n₁, h₁, m₁, y₁⟩ ⟨n₂, h₂, m₂, y₂⟩ heq
      simp only [φ, Prod.mk.injEq] at heq ⊢
      tauto
    rw [← Finset.card_image_of_injective _ hφ_inj]
    refine Finset.card_le_card ?_
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [mem_posEnergySet] at hq
    obtain ⟨hn, hh₁, hnh₁, hm, hh₂, hmh₂, hgap⟩ := hq
    have hp₁ : (q.1, q.2.1) ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hn, by omega⟩, ⟨hh₁, by omega⟩⟩, hnh₁⟩
    have hp₂ : (q.2.2.1, q.2.2.2) ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hm, by omega⟩, ⟨hh₂, by omega⟩⟩, hmh₂⟩
    set k₁ := gapBinIdx γ (q.1, q.2.1)
    set k₂ := gapBinIdx γ (q.2.2.1, q.2.2.2)
    have hk₁_lt : k₁ < M := gapBinIdx_lt_bound hγ0 hp₁
    have hk₂_lt : k₂ < M := gapBinIdx_lt_bound hγ0 hp₂
    set y₁ := gapNAddLog q.2.1 (q.1 : ℝ) / γ
    set y₂ := gapNAddLog q.2.2.2 (q.2.2.1 : ℝ) / γ
    have hy₁_pos : 0 < y₁ :=
      div_pos ((Nat.cast_pos.mpr hh₁).trans (lt_gapNAddLog hh₁ (Nat.cast_pos.mpr hn))) hγ0
    have hy₂_pos : 0 < y₂ :=
      div_pos ((Nat.cast_pos.mpr hh₂).trans (lt_gapNAddLog hh₂ (Nat.cast_pos.mpr hm))) hγ0
    have hy_diff : |y₁ - y₂| < 1 := by
      dsimp only [y₁, y₂]
      rw [← sub_div, abs_div, abs_of_pos hγ0, div_lt_one hγ0]
      exact hgap
    obtain ⟨hdiff_lo, hdiff_hi⟩ := abs_lt.mp hy_diff
    have hk₁_le : (k₁ : ℝ) ≤ y₁ := Nat.floor_le hy₁_pos.le
    have hy₁_lt : y₁ < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one y₁
    have hk₂_le : (k₂ : ℝ) ≤ y₂ := Nat.floor_le hy₂_pos.le
    have hy₂_lt : y₂ < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one y₂
    have hk12_real : (k₁ : ℝ) < (k₂ : ℝ) + 2 := by linarith
    have hk21_real : (k₂ : ℝ) < (k₁ : ℝ) + 2 := by linarith
    have hk12 : k₁ < k₂ + 2 := by exact_mod_cast hk12_real
    have hk21 : k₂ < k₁ + 2 := by exact_mod_cast hk21_real
    have hcases : k₂ = k₁ ∨ k₂ = k₁ + 1 ∨ k₁ = k₂ + 1 := by omega
    have hmem_bin : ∀ (p : ℕ × ℕ) (k : ℕ),
        p ∈ globalGapBin N γ k ↔ p ∈ B ∧ gapBinIdx γ p = k :=
      fun _ _ ↦ Finset.mem_filter
    simp only [sameU, upU, downU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_product, hmem_bin, φ]
    rcases hcases with hsame | hup | hdown
    · exact Or.inl ⟨k₁, hk₁_lt, ⟨hp₁, rfl⟩, ⟨hp₂, hsame⟩⟩
    · exact Or.inr (Or.inl ⟨k₁, hk₁_lt, ⟨hp₁, rfl⟩, ⟨hp₂, hup⟩⟩)
    · exact Or.inr (Or.inr ⟨k₂, hk₂_lt, ⟨hp₁, hdown⟩, ⟨hp₂, rfl⟩⟩)
  have hcard_union : (sameU ∪ (upU ∪ downU)).card ≤
      sameU.card + upU.card + downU.card := by
    calc (sameU ∪ (upU ∪ downU)).card
        ≤ sameU.card + (upU ∪ downU).card := Finset.card_union_le _ _
      _ ≤ sameU.card + (upU.card + downU.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = sameU.card + upU.card + downU.card := by omega
  have hsame_le : sameU.card ≤ ∑ k ∈ Finset.range M, (globalGapBin N γ k).card ^ 2 := by
    calc sameU.card
        ≤ ∑ k ∈ Finset.range M, (globalGapBin N γ k ×ˢ globalGapBin N γ k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range M, (globalGapBin N γ k).card ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.card_product, sq]
  have hup_le : upU.card ≤
      ∑ k ∈ Finset.range M, (globalGapBin N γ k).card * (globalGapBin N γ (k + 1)).card := by
    calc upU.card
        ≤ ∑ k ∈ Finset.range M, (globalGapBin N γ k ×ˢ globalGapBin N γ (k + 1)).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range M, (globalGapBin N γ k).card * (globalGapBin N γ (k + 1)).card := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.card_product _ _
  have hdown_le : downU.card ≤
      ∑ k ∈ Finset.range M, (globalGapBin N γ k).card * (globalGapBin N γ (k + 1)).card := by
    calc downU.card
        ≤ ∑ k ∈ Finset.range M, (globalGapBin N γ (k + 1) ×ˢ globalGapBin N γ k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range M, (globalGapBin N γ k).card * (globalGapBin N γ (k + 1)).card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.card_product, mul_comm]
  have hnat_bound : (posEnergySet N γ).card ≤
      (∑ k ∈ Finset.range M, (globalGapBin N γ k).card ^ 2) +
        2 * ∑ k ∈ Finset.range M, (globalGapBin N γ k).card * (globalGapBin N γ (k + 1)).card := by
    have := hinj_card.trans hcard_union
    omega
  have hreal_bound : ((posEnergySet N γ).card : ℝ) ≤
      (∑ k ∈ Finset.range M, ((globalGapBin N γ k).card : ℝ) ^ 2) +
        2 * ∑ k ∈ Finset.range M,
          ((globalGapBin N γ k).card : ℝ) * ((globalGapBin N γ (k + 1)).card : ℝ) := by
    exact_mod_cast hnat_bound
  have h2ab : 2 * (∑ k ∈ Finset.range M,
        ((globalGapBin N γ k).card : ℝ) * ((globalGapBin N γ (k + 1)).card : ℝ)) ≤
      (∑ k ∈ Finset.range M, ((globalGapBin N γ k).card : ℝ) ^ 2) +
        (∑ k ∈ Finset.range M, ((globalGapBin N γ (k + 1)).card : ℝ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      linarith [sq_nonneg (((globalGapBin N γ k).card : ℝ) -
        ((globalGapBin N γ (k + 1)).card : ℝ))]
  have hsub0 : (∑ k ∈ Finset.range M, ((globalGapBin N γ k).card : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.range (M + 1), ((globalGapBin N γ k).card : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
      fun _ _ _ ↦ sq_nonneg _
  have hsub1 : (∑ k ∈ Finset.range M, ((globalGapBin N γ (k + 1)).card : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.range (M + 1), ((globalGapBin N γ k).card : ℝ) ^ 2 := by
    have hshift := Finset.sum_range_succ' (fun k ↦ ((globalGapBin N γ k).card : ℝ) ^ 2) M
    have h0 : 0 ≤ ((globalGapBin N γ 0).card : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hM_eq : M + 1 = ⌊2 * (N : ℝ) / γ⌋₊ + 2 := rfl
  rw [← hM_eq]
  linarith

private lemma globalGapBin_card_eq_sum_boxGapBin (N k : ℕ) (γ : ℝ) :
    (globalGapBin N γ k).card =
      ∑ x ∈ dyadicPowers N ×ˢ dyadicPowers N, (boxGapBin N x.1 x.2 γ k).card := by
  have hdisj :
      ((dyadicPowers N ×ˢ dyadicPowers N : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun x ↦ boxGapBin N x.1 x.2 γ k) := by
    rintro ⟨P₁, H₁⟩ hx₁ ⟨P₂, H₂⟩ hx₂ hne
    rw [Finset.mem_coe, Finset.mem_product] at hx₁ hx₂
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [boxGapBin, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    by_cases hP : P₁ = P₂
    · subst hP
      have hH : H₁ ≠ H₂ := fun h ↦ hne (h ▸ rfl)
      have hd := pairwiseDisjoint_Ico_dyadicPowers N hx₁.2 hx₂.2 hH
      rw [Function.onFun, Finset.disjoint_left] at hd
      exact hd hp₁.1.2 hp₂.1.2
    · have hd := pairwiseDisjoint_Ico_dyadicPowers N hx₁.1 hx₂.1 hP
      rw [Function.onFun, Finset.disjoint_left] at hd
      exact hd hp₁.1.1 hp₂.1.1
  have hbiUnion : (dyadicPowers N ×ˢ dyadicPowers N).biUnion
      (fun x ↦ boxGapBin N x.1 x.2 γ k) = globalGapBin N γ k := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_product, globalGapBin, boxGapBin, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨P, H⟩, ⟨hP, hH⟩, ⟨⟨hp1a, _⟩, ⟨hp2a, _⟩⟩, hsum, hbin⟩
      have hP1 : 1 ≤ P := one_le_of_mem_dyadicPowers hP
      have hH1 : 1 ≤ H := one_le_of_mem_dyadicPowers hH
      exact ⟨⟨⟨⟨hP1.trans hp1a, by omega⟩, ⟨hH1.trans hp2a, by omega⟩⟩, hsum⟩, hbin⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, hsum⟩, hbin⟩
      have hm1 : p.1 ∈ (dyadicPowers N).biUnion
          (fun P ↦ (Finset.Ico P (2 * P)).filter (· ≤ N)) := by
        rw [biUnion_dyadicPowers_Ico_filter]
        exact Finset.mem_Icc.mpr hp1
      have hm2 : p.2 ∈ (dyadicPowers N).biUnion
          (fun H ↦ (Finset.Ico H (2 * H)).filter (· ≤ N)) := by
        rw [biUnion_dyadicPowers_Ico_filter]
        exact Finset.mem_Icc.mpr hp2
      rw [Finset.mem_biUnion] at hm1 hm2
      obtain ⟨P, hP, hpP⟩ := hm1
      obtain ⟨H, hH, hpH⟩ := hm2
      rw [Finset.mem_filter, Finset.mem_Ico] at hpP hpH
      exact ⟨(P, H), ⟨hP, hH⟩, ⟨hpP.1, hpH.1⟩, hsum, hbin⟩
  rw [← hbiUnion, Finset.card_biUnion hdisj]

private lemma sum_sq_boxGapBin_le_localEnergySet (N P H : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (L : ℕ) :
    (∑ k ∈ Finset.range L, ((boxGapBin N P H γ k).card : ℝ) ^ 2) ≤
      ((localEnergySet P H γ).card : ℝ) := by
  have hdisj : (Finset.range L : Set ℕ).PairwiseDisjoint
      (fun k ↦ boxGapBin N P H γ k ×ˢ boxGapBin N P H γ k) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p₁, _⟩ hp₁ hp₂
    simp only [Finset.mem_product, boxGapBin, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.1.2.2.symm.trans hp₂.1.2.2)
  let U := (Finset.range L).biUnion fun k ↦ boxGapBin N P H γ k ×ˢ boxGapBin N P H γ k
  have hU_card : U.card = ∑ k ∈ Finset.range L, (boxGapBin N P H γ k).card ^ 2 := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_product, sq]
  let ψ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ := fun x ↦ (x.1.1, x.1.2, x.2.1, x.2.2)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨n₁, h₁⟩, ⟨m₁, y₁⟩⟩ ⟨⟨n₂, h₂⟩, ⟨m₂, y₂⟩⟩ heq
    simp only [ψ, Prod.mk.injEq] at heq ⊢
    tauto
  have hsub : U.image ψ ⊆ localEnergySet P H γ := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := hq
    simp only [U, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, boxGapBin,
      Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨k, -, ⟨⟨hp1P, hp1H⟩, _, hk₁⟩, ⟨⟨hp2P, hp2H⟩, _, hk₂⟩⟩ := hp
    rw [mem_localEnergySet]
    refine ⟨hp1P.1, hp1P.2, hp1H.1, hp1H.2, hp2P.1, hp2P.2, hp2H.1, hp2H.2, ?_⟩
    rcases Nat.eq_zero_or_pos P with rfl | hP_pos
    · omega
    rcases Nat.eq_zero_or_pos H with rfl | hH_pos
    · omega
    have hp1_1 : 1 ≤ p₁.1 := hP_pos.trans_le hp1P.1
    have hp1_2 : 1 ≤ p₁.2 := hH_pos.trans_le hp1H.1
    have hp2_1 : 1 ≤ p₂.1 := hP_pos.trans_le hp2P.1
    have hp2_2 : 1 ≤ p₂.2 := hH_pos.trans_le hp2H.1
    have hy₁_pos : 0 < gapNAddLog p₁.2 (p₁.1 : ℝ) / γ :=
      div_pos ((Nat.cast_pos.mpr hp1_2).trans
        (lt_gapNAddLog hp1_2 (Nat.cast_pos.mpr hp1_1))) hγ0
    have hy₂_pos : 0 < gapNAddLog p₂.2 (p₂.1 : ℝ) / γ :=
      div_pos ((Nat.cast_pos.mpr hp2_2).trans
        (lt_gapNAddLog hp2_2 (Nat.cast_pos.mpr hp2_1))) hγ0
    have h1_lo : (k : ℝ) ≤ gapNAddLog p₁.2 (p₁.1 : ℝ) / γ :=
      hk₁ ▸ Nat.floor_le hy₁_pos.le
    have h1_hi : gapNAddLog p₁.2 (p₁.1 : ℝ) / γ < (k : ℝ) + 1 :=
      hk₁ ▸ Nat.lt_floor_add_one _
    have h2_lo : (k : ℝ) ≤ gapNAddLog p₂.2 (p₂.1 : ℝ) / γ :=
      hk₂ ▸ Nat.floor_le hy₂_pos.le
    have h2_hi : gapNAddLog p₂.2 (p₂.1 : ℝ) / γ < (k : ℝ) + 1 :=
      hk₂ ▸ Nat.lt_floor_add_one _
    have habs_div : |gapNAddLog p₁.2 (p₁.1 : ℝ) / γ - gapNAddLog p₂.2 (p₂.1 : ℝ) / γ| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hγ0, div_le_one hγ0] at habs_div
    exact habs_div
  have hcard_le : U.card ≤ (localEnergySet P H γ).card := by
    rw [← Finset.card_image_of_injective U hψ_inj]
    exact Finset.card_le_card hsub
  rw [hU_card] at hcard_le
  exact_mod_cast hcard_le

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 := by ring
  rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hprod : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  linarith

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  refine (Real.sqrt_eq_iff_eq_sq (pow_nonneg hx n)
    (pow_nonneg (Real.sqrt_nonneg x) n)).mpr ?_
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]

private lemma sum_dyadicPowers_sqrt_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ P ∈ dyadicPowers M, Real.sqrt (P : ℝ)) ≤ 4 * Real.sqrt (M : ℝ) := by
  rw [sum_dyadicPowers hM]
  set K := Nat.log 2 M
  have h2K_le : (2 : ℝ) ^ K ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hM)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_le_two : Real.sqrt 2 ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
  have hterm : ∀ k ∈ Finset.range (K + 1),
      Real.sqrt ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k := by
    intro k _
    rw [Nat.cast_pow, Nat.cast_ofNat, sqrt_pow_of_nonneg zero_le_two]
  rw [Finset.sum_congr rfl hterm]
  have hgeom := geom_sum_mul (Real.sqrt 2) (K + 1)
  have hmul : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
    nlinarith [hsqrt2_sq]
  have hsum_eq : (∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k) =
      (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (K + 1) - 1) := by
    calc (∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k)
        = ((∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k) * (Real.sqrt 2 - 1)) *
            (Real.sqrt 2 + 1) := by
          rw [mul_assoc, mul_comm (Real.sqrt 2 - 1), hmul, mul_one]
      _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (K + 1) - 1) := by
          rw [hgeom, mul_comm]
  have hpowK : (Real.sqrt 2) ^ K ≤ Real.sqrt (M : ℝ) := by
    rw [← sqrt_pow_of_nonneg zero_le_two]
    exact Real.sqrt_le_sqrt h2K_le
  have hpow_nonneg : 0 ≤ (Real.sqrt 2) ^ K := by positivity
  rw [hsum_eq, pow_succ]
  calc (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ K * Real.sqrt 2 - 1)
      ≤ (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ K * Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (Real.sqrt 2 ^ 2 + Real.sqrt 2) * (Real.sqrt 2) ^ K := by ring
    _ = (2 + Real.sqrt 2) * (Real.sqrt 2) ^ K := by rw [hsqrt2_sq]
    _ ≤ 4 * (Real.sqrt 2) ^ K :=
        mul_le_mul_of_nonneg_right (by linarith) hpow_nonneg
    _ ≤ 4 * Real.sqrt (M : ℝ) := by linarith

private lemma sum_dyadicPowers_id_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ P ∈ dyadicPowers M, (P : ℝ)) ≤ 2 * (M : ℝ) := by
  rw [sum_dyadicPowers hM]
  set K := Nat.log 2 M
  have h2K_le : (2 : ℝ) ^ K ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hM)
  have hterm : ∀ k ∈ Finset.range (K + 1), ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k :=
    fun k _ ↦ by push_cast; rfl
  rw [Finset.sum_congr rfl hterm]
  have hgeom := geom_sum_mul (2 : ℝ) (K + 1)
  rw [pow_succ] at hgeom
  linarith

private lemma sum_dyadicPowers_mul_sqrt_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ P ∈ dyadicPowers M, (P : ℝ) * Real.sqrt (P : ℝ)) ≤
      4 * (M : ℝ) * Real.sqrt (M : ℝ) := by
  rw [sum_dyadicPowers hM]
  set K := Nat.log 2 M
  have h2K_le : (2 : ℝ) ^ K ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hM)
  have hsqrt2_ge_one : 1 ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt2_le_two : Real.sqrt 2 ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
  set q : ℝ := 2 * Real.sqrt 2
  have hterm : ∀ k ∈ Finset.range (K + 1),
      ((2 ^ k : ℕ) : ℝ) * Real.sqrt ((2 ^ k : ℕ) : ℝ) = q ^ k := by
    intro k _
    rw [Nat.cast_pow, Nat.cast_ofNat, sqrt_pow_of_nonneg zero_le_two, ← mul_pow]
  rw [Finset.sum_congr rfl hterm]
  have hgeom := geom_sum_mul q (K + 1)
  have hq_sub : 1 ≤ q - 1 := by dsimp only [q]; linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (K + 1), q ^ k :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg (by dsimp only [q]; positivity) k
  have hsum_le : (∑ k ∈ Finset.range (K + 1), q ^ k) ≤ q ^ (K + 1) - 1 := by
    calc (∑ k ∈ Finset.range (K + 1), q ^ k)
        ≤ (∑ k ∈ Finset.range (K + 1), q ^ k) * (q - 1) :=
          le_mul_of_one_le_right hsum_nonneg hq_sub
      _ = q ^ (K + 1) - 1 := hgeom
  have hpowK : q ^ K ≤ (M : ℝ) * Real.sqrt (M : ℝ) := by
    dsimp only [q]
    rw [mul_pow, ← sqrt_pow_of_nonneg zero_le_two]
    exact mul_le_mul h2K_le (Real.sqrt_le_sqrt h2K_le) (by positivity) (by positivity)
  have hq_le_four : q ≤ 4 := by dsimp only [q]; linarith
  have hpowK_nonneg : 0 ≤ q ^ K := by dsimp only [q]; positivity
  rw [pow_succ] at hsum_le
  nlinarith

private lemma sqrt_localEnergySet_le {P H : ℕ} {γ : ℝ}
    (hP : 1 ≤ P) (hH : 1 ≤ H) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Real.sqrt ((localEnergySet P H γ).card : ℝ) ≤
      3 * Real.sqrt (P : ℝ) * Real.sqrt (H : ℝ) +
        7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (P : ℝ) +
        7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (H : ℝ) := by
  have h1 := Real.sqrt_le_sqrt (card_localEnergySet_le hP hH hγ0 hγ1)
  have h2 := sqrt_add_le_sqrt_add_sqrt
    (by positivity : 0 ≤ 5 * (P : ℝ) * (H : ℝ))
    (by positivity : 0 ≤ 40 * γ * (P : ℝ) ^ 2 * ((P : ℝ) + (H : ℝ)))
  have hterm1 : Real.sqrt (5 * (P : ℝ) * (H : ℝ)) ≤
      3 * Real.sqrt (P : ℝ) * Real.sqrt (H : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : (3 * Real.sqrt (P : ℝ) * Real.sqrt (H : ℝ)) ^ 2 =
        9 * (Real.sqrt (P : ℝ) ^ 2) * (Real.sqrt (H : ℝ) ^ 2) := by ring
    rw [hsq, Real.sq_sqrt (Nat.cast_nonneg P), Real.sq_sqrt (Nat.cast_nonneg H)]
    have hPH : 0 ≤ (P : ℝ) * (H : ℝ) := by positivity
    linarith
  have hterm2 : Real.sqrt (40 * γ * (P : ℝ) ^ 2 * ((P : ℝ) + (H : ℝ))) ≤
      7 * Real.sqrt γ * (P : ℝ) * (Real.sqrt (P : ℝ) + Real.sqrt (H : ℝ)) := by
    calc Real.sqrt (40 * γ * (P : ℝ) ^ 2 * ((P : ℝ) + (H : ℝ)))
        ≤ Real.sqrt (49 * γ * (P : ℝ) ^ 2 * ((P : ℝ) + (H : ℝ))) := by
          refine Real.sqrt_le_sqrt ?_
          have hnonneg : 0 ≤ γ * (P : ℝ) ^ 2 * ((P : ℝ) + (H : ℝ)) := by positivity
          linarith
      _ = 7 * Real.sqrt γ * (P : ℝ) * Real.sqrt ((P : ℝ) + (H : ℝ)) := by
          refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
          have hsq : (7 * Real.sqrt γ * (P : ℝ) * Real.sqrt ((P : ℝ) + (H : ℝ))) ^ 2 =
              49 * (Real.sqrt γ ^ 2) * (P : ℝ) ^ 2 * (Real.sqrt ((P : ℝ) + (H : ℝ)) ^ 2) := by
            ring
          rw [hsq, Real.sq_sqrt hγ0.le, Real.sq_sqrt (by positivity)]
      _ ≤ 7 * Real.sqrt γ * (P : ℝ) * (Real.sqrt (P : ℝ) + Real.sqrt (H : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sqrt_add_le_sqrt_add_sqrt (Nat.cast_nonneg P) (Nat.cast_nonneg H))
            (by positivity)
  linarith

private lemma half_le_log_two_mul {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hle : (2 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  exact hlog2_half.trans (Real.log_le_log zero_lt_two hle)

private lemma sum_dyadicPowers_sqrt_localEnergySet_le {N : ℕ} {γ : ℝ}
    (hN1 : 1 ≤ N) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ x ∈ dyadicPowers N ×ˢ dyadicPowers N,
      Real.sqrt ((localEnergySet x.1 x.2 γ).card : ℝ)) ≤
      48 * (N : ℝ) +
        196 * Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog2N_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (N : ℝ)) := half_le_log_two_mul hN1
  rw [Finset.sum_product]
  have hpt : ∀ P ∈ dyadicPowers N,
      (∑ H ∈ dyadicPowers N, Real.sqrt ((localEnergySet P H γ).card : ℝ)) ≤
        3 * Real.sqrt (P : ℝ) * (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) +
          7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (P : ℝ) * ((dyadicPowers N).card : ℝ) +
          7 * Real.sqrt γ * (P : ℝ) * (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) := by
    intro P hP
    calc (∑ H ∈ dyadicPowers N, Real.sqrt ((localEnergySet P H γ).card : ℝ))
        ≤ ∑ H ∈ dyadicPowers N,
            (3 * Real.sqrt (P : ℝ) * Real.sqrt (H : ℝ) +
              7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (P : ℝ) +
              7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (H : ℝ)) :=
          Finset.sum_le_sum fun H hH ↦
            sqrt_localEnergySet_le (one_le_of_mem_dyadicPowers hP)
              (one_le_of_mem_dyadicPowers hH) hγ0 hγ1
      _ = 3 * Real.sqrt (P : ℝ) * (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) +
            7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (P : ℝ) * ((dyadicPowers N).card : ℝ) +
            7 * Real.sqrt γ * (P : ℝ) * (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hS_sqrt := sum_dyadicPowers_sqrt_le hN1
  have hS_id := sum_dyadicPowers_id_le hN1
  have hS_mul := sum_dyadicPowers_mul_sqrt_le hN1
  have hS_card := card_dyadicPowers_le_three_mul_log hN1
  have hsum_P :
      (∑ P ∈ dyadicPowers N, ∑ H ∈ dyadicPowers N,
          Real.sqrt ((localEnergySet P H γ).card : ℝ)) ≤
        3 * (∑ P ∈ dyadicPowers N, Real.sqrt (P : ℝ)) *
            (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) +
          7 * Real.sqrt γ * (∑ P ∈ dyadicPowers N, (P : ℝ) * Real.sqrt (P : ℝ)) *
            ((dyadicPowers N).card : ℝ) +
          7 * Real.sqrt γ * (∑ P ∈ dyadicPowers N, (P : ℝ)) *
            (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) := by
    calc (∑ P ∈ dyadicPowers N, ∑ H ∈ dyadicPowers N,
            Real.sqrt ((localEnergySet P H γ).card : ℝ))
        ≤ ∑ P ∈ dyadicPowers N,
            (3 * Real.sqrt (P : ℝ) * (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) +
              7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (P : ℝ) * ((dyadicPowers N).card : ℝ) +
              7 * Real.sqrt γ * (P : ℝ) * (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = 3 * (∑ P ∈ dyadicPowers N, Real.sqrt (P : ℝ)) *
            (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) +
          7 * Real.sqrt γ * (∑ P ∈ dyadicPowers N, (P : ℝ) * Real.sqrt (P : ℝ)) *
            ((dyadicPowers N).card : ℝ) +
          7 * Real.sqrt γ * (∑ P ∈ dyadicPowers N, (P : ℝ)) *
            (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            · simp_rw [show ∀ P : ℕ, 7 * Real.sqrt γ * (P : ℝ) * Real.sqrt (P : ℝ) *
                  ((dyadicPowers N).card : ℝ) =
                (7 * Real.sqrt γ) * ((P : ℝ) * Real.sqrt (P : ℝ)) *
                  ((dyadicPowers N).card : ℝ) from fun _ ↦ by ring]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hA : 3 * (∑ P ∈ dyadicPowers N, Real.sqrt (P : ℝ)) *
      (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) ≤ 48 * (N : ℝ) := by
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_nonneg
    have h0 : 0 ≤ ∑ P ∈ dyadicPowers N, Real.sqrt (P : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    nlinarith
  have hB : 7 * Real.sqrt γ * (∑ P ∈ dyadicPowers N, (P : ℝ) * Real.sqrt (P : ℝ)) *
      ((dyadicPowers N).card : ℝ) ≤
      84 * Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) := by
    have h1 : (∑ P ∈ dyadicPowers N, (P : ℝ) * Real.sqrt (P : ℝ)) *
        ((dyadicPowers N).card : ℝ) ≤
        (4 * (N : ℝ) * Real.sqrt (N : ℝ)) * (3 * Real.log (2 * (N : ℝ))) :=
      mul_le_mul hS_mul hS_card (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7 * Real.sqrt γ)
    linarith
  have hC : 7 * Real.sqrt γ * (∑ P ∈ dyadicPowers N, (P : ℝ)) *
      (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) ≤
      112 * Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) := by
    have h1 : (∑ P ∈ dyadicPowers N, (P : ℝ)) *
        (∑ H ∈ dyadicPowers N, Real.sqrt (H : ℝ)) ≤
        (2 * (N : ℝ)) * (4 * Real.sqrt (N : ℝ)) :=
      mul_le_mul hS_id hS_sqrt
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7 * Real.sqrt γ)
    have h3 : 0 ≤ Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) := by positivity
    nlinarith
  linarith

/-- Uniform scale-dependent approximate additive energy bound: there exists an absolute constant
$C > 0$ such that for every integer $N \ge 2$ and real $0 < \gamma \le 1$,
$\#\mathcal{E}_N(\gamma) \le C (N^2 + \gamma N^3 \log^2(2N))$. -/
theorem exists_card_approxEnergySet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ((approxEnergySet N γ).card : ℝ) ≤
        C * ((N : ℝ) ^ 2 + γ * (N : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) ^ 2) := by
  refine ⟨500000, by norm_num, ?_⟩
  intro N hN γ hγ0 hγ1
  have hN1 : 1 ≤ N := by omega
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set L := ⌊2 * (N : ℝ) / γ⌋₊ + 2
  have hmink : Real.sqrt (∑ k ∈ Finset.range L, ((globalGapBin N γ k).card : ℝ) ^ 2) ≤
      ∑ x ∈ dyadicPowers N ×ˢ dyadicPowers N,
        Real.sqrt ((localEnergySet x.1 x.2 γ).card : ℝ) := by
    have hsum_eq : (∑ k ∈ Finset.range L, ((globalGapBin N γ k).card : ℝ) ^ 2) =
        ∑ k ∈ Finset.range L,
          (∑ x ∈ dyadicPowers N ×ˢ dyadicPowers N, ((boxGapBin N x.1 x.2 γ k).card : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [globalGapBin_card_eq_sum_boxGapBin, Nat.cast_sum]
    rw [hsum_eq]
    refine (sqrt_sum_sq_finset_sum_le (dyadicPowers N ×ˢ dyadicPowers N) (Finset.range L)
      (fun x k ↦ ((boxGapBin N x.1 x.2 γ k).card : ℝ))
      (fun _ _ _ _ ↦ Nat.cast_nonneg _)).trans ?_
    exact Finset.sum_le_sum fun x _ ↦
      Real.sqrt_le_sqrt (sum_sq_boxGapBin_le_localEnergySet N x.1 x.2 hγ0 L)
  have hdyadic_sum := sum_dyadicPowers_sqrt_localEnergySet_le hN1 hγ0 hγ1
  have hsum_sq_le : (∑ k ∈ Finset.range L, ((globalGapBin N γ k).card : ℝ) ^ 2) ≤
      (48 * (N : ℝ) +
        196 * Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ))) ^ 2 :=
    (Real.sqrt_le_iff.mp (hmink.trans hdyadic_sum)).2
  have hsq_expand :
      (48 * (N : ℝ) +
          196 * Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ))) ^ 2 ≤
        2 * 48 ^ 2 * (N : ℝ) ^ 2 +
          2 * 196 ^ 2 * γ * (N : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) ^ 2 := by
    set A := 48 * (N : ℝ)
    set B := 196 * Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ))
    have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
      have : 0 ≤ (A - B) ^ 2 := sq_nonneg (A - B)
      linarith
    have hB_sq : B ^ 2 = 196 ^ 2 * γ * (N : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) ^ 2 := by
      dsimp only [B]
      have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
      have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_nonneg
      calc (196 * Real.sqrt γ * (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ))) ^ 2
          = 196 ^ 2 * (Real.sqrt γ ^ 2) * (N : ℝ) ^ 2 * (Real.sqrt (N : ℝ) ^ 2) *
              Real.log (2 * (N : ℝ)) ^ 2 := by ring
        _ = 196 ^ 2 * γ * (N : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) ^ 2 := by
            rw [hsqγ, hsqN]
            ring
    have hA_sq : A ^ 2 = 48 ^ 2 * (N : ℝ) ^ 2 := by dsimp only [A]; ring
    linarith
  have hpos_le := card_posEnergySet_le_three_mul_sum_sq N hγ0
  rw [card_approxEnergySet_eq_sq_add_two_mul hγ0 hγ1]
  push_cast
  have hterm_nonneg : 0 ≤ γ * (N : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) ^ 2 := by positivity
  have hN2_nonneg : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
  linarith

/-- Critical-scale approximate additive energy bound: there exists an absolute constant $C > 0$
such that for every integer $N \ge 2$,
$\#\mathcal{E}_N(2/N) \le C N^2 \log^2(2N)$. -/
theorem exists_card_approxEnergySet_two_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) ≤
        C * ((N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_card_approxEnergySet_le
  refine ⟨6 * C₀, by positivity, ?_⟩
  intro N hN
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hγ0 : 0 < 2 / (N : ℝ) := div_pos zero_lt_two hN_pos
  have hγ1 : 2 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN_ge
  have hmain := hC₀ N hN (2 / (N : ℝ)) hγ0 hγ1
  have hlog2N_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (N : ℝ)) := half_le_log_two_mul (by omega)
  have hlog2N_sq : (1 / 4 : ℝ) ≤ Real.log (2 * (N : ℝ)) ^ 2 := by nlinarith
  have hsimp : (2 / (N : ℝ)) * (N : ℝ) ^ 3 = 2 * (N : ℝ) ^ 2 := by
    field_simp [hN_pos.ne']
  rw [hsimp] at hmain
  have hN2_le : (N : ℝ) ^ 2 ≤ 4 * ((N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ^ 2) := by
    have hN2_nonneg : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  calc ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)
      ≤ C₀ * ((N : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ^ 2) := hmain
    _ ≤ C₀ * (6 * ((N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le
    _ = 6 * C₀ * ((N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ^ 2) := by ring

end Papers.arxiv_2610_22836
