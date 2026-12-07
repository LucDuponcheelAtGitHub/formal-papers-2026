module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Largest Circle Enclosing
   Exactly $n$ Interior Lattice Points. II", arXiv:2609.16081 (v1),
   https://arxiv.org/abs/2609.16081. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.PythagoreanTriples
public import Papers.arxiv_2609_16081.Defs
public import Papers.arxiv_2609_16081.VolumeBounds
public import Papers.arxiv_2609_16081.Perturbation
public import Papers.arxiv_2609_16081.MainTheorems
public import Papers.arxiv_2609_16081.PlanarCriteria
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Planar $O(\sqrt{n})$ MAC Criterion, Mirror Symmetries, and Pythagorean Radii

This module formalizes Section 3.4 (Theorem 9) and Section 5
(Table 3 and Section 5.3) of Jianqiang Zhao,
*"Largest Circle Enclosing Exactly $n$ Interior Lattice Points. II"* (`arXiv:2609.16081v1`):

- **Improved $O(\sqrt{n})$ MAC criterion** (`isMAC_iff_forall_Ico_maxLatticeRadius_le`,
  Theorem 9): for $n \ge 1$ and
  $k = \lfloor(\sqrt{n} - \sqrt{2\pi})^2\rfloor$, $n$ is MAC iff $\rho_n \ge \rho_\ell$ for all
  $k \le \ell < n$.
- **Mirror symmetries and Pythagorean radii** (Table 3 and Section 5.3): horizontal,
  vertical, and diagonal reflection symmetries of decorations on $\Delta$, and the $4$-fold /
  $12$-decoration lower bounds on origin-centered circles of Pythagorean hypotenuse radius.

## Main declarations

- `isMAC_iff_forall_Ico_maxLatticeRadius_le`
- `mem_decorations_horizontal_mirror`, `mem_decorations_vertical_mirror`,
  `mem_decorations_diagonal_mirror`
- `four_dvd_card_decorations_origin_nat`, `twelve_le_card_decorations_of_pythagoreanTriple`

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`):
  - Section 3.4, Theorem 9.
  - Section 5.2, Table 3.
  - Section 5.3, Pythagorean triple decoration counts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16081

open Metric

/-! ### 1. Improved $O(\sqrt{n})$ MAC criterion (Theorem 9) -/

/-- Planar Theorem: for every positive integer `n ≥ 1` and
`k = ⌊(√n - √(2π))^2⌋₊`, `n` is a MAC number if and only if `ρ_n ≥ ρ_l` for all `k ≤ l < n`. -/
theorem isMAC_iff_forall_Ico_maxLatticeRadius_le {n : ℕ} (hn : 1 ≤ n) :
    IsMAC n ↔
      ∀ l ∈ Set.Ico ⌊(√(n : ℝ) - √(2 * Real.pi)) ^ 2⌋₊ n,
        maxLatticeRadius 2 l ≤ maxLatticeRadius 2 n := by
  classical
  let k : ℕ := ⌊(√(n : ℝ) - √(2 * Real.pi)) ^ 2⌋₊
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · intro hmac l hl
    have hln : l ≤ n := (Set.mem_Ico.mp hl).2.le
    calc maxLatticeRadius 2 l
        ≤ lubor 2 l := by
          refine csSup_le (Set.insert_nonempty _ _) ?_
          rintro r (rfl | ⟨c', hc', _⟩)
          · exact (lubor_pos le_rfl).le
          · exact le_csSup (enclosingRadii_bddAbove le_rfl) ⟨c', hc'⟩
      _ ≤ lubor 2 n := lubor_monotone le_rfl hln
      _ = maxLatticeRadius 2 n := (isMAC_iff_maxLatticeRadius_eq_lubor n).mp hmac |>.symm
  · intro hmax
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact isMAC_one.1
    · have hk_le_n : k ≤ n := by
        have hfloor : (k : ℝ) ≤ (√(n : ℝ) - √(2 * Real.pi)) ^ 2 := Nat.floor_le (sq_nonneg _)
        have hpi4 : 2 * Real.pi < 4 * (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith [Real.pi_lt_four]
        have hsqrt_le : √(2 * Real.pi) ≤ 2 * √(n : ℝ) := by
          have h1 : √(2 * Real.pi) ≤ √(4 * (n : ℝ)) := Real.sqrt_le_sqrt hpi4.le
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at h1
          exact h1
        have hdiff_lo : -√(n : ℝ) ≤ √(n : ℝ) - √(2 * Real.pi) := by linarith
        have hdiff_hi : √(n : ℝ) - √(2 * Real.pi) ≤ √(n : ℝ) := by
          linarith [Real.sqrt_nonneg (2 * Real.pi)]
        have habs : |√(n : ℝ) - √(2 * Real.pi)| ≤ √(n : ℝ) :=
          abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩
        have hsq_le : (√(n : ℝ) - √(2 * Real.pi)) ^ 2 ≤ (n : ℝ) := by
          calc (√(n : ℝ) - √(2 * Real.pi)) ^ 2
              = |√(n : ℝ) - √(2 * Real.pi)| ^ 2 := (sq_abs _).symm
            _ ≤ √(n : ℝ) ^ 2 := by nlinarith [abs_nonneg (√(n : ℝ) - √(2 * Real.pi))]
            _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        exact_mod_cast le_trans hfloor hsq_le
      by_cases hk_mac : IsMAC k
      · by_contra hnot_n
        let S : Finset ℕ := (Finset.Icc k n).filter (fun m ↦ IsMAC m)
        have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk_le_n⟩, hk_mac⟩
        have hS_ne : S.Nonempty := ⟨k, hk_mem⟩
        let m := S.max' hS_ne
        have hm_mem := Finset.max'_mem S hS_ne
        have hm_le_n : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).2
        have hm_mac : IsMAC m := (Finset.mem_filter.mp hm_mem).2
        have hm_lt_n : m < n := lt_of_le_of_ne hm_le_n (fun heq ↦ hnot_n (heq ▸ hm_mac))
        have hm_ge_k : k ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
        have hnon_mn : ∀ j : ℕ, m < j → j ≤ n → ¬ IsMAC j := by
          intro j hmj hjn hj_mac
          have hle_m := Finset.le_max' S j (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_trans hm_ge_k hmj.le, hjn⟩, hj_mac⟩)
          omega
        have hlub_eq : lubor 2 n = lubor 2 m :=
          lubor_eq_of_non_dmac_interval le_rfl hm_mac hm_lt_n hnon_mn
        have hrho_m : maxLatticeRadius 2 m ≤ maxLatticeRadius 2 n :=
          hmax m ⟨hm_ge_k, hm_lt_n⟩
        have hlt_n := maxLatticeRadius_two_lt_lubor_of_not_isMAC hnot_n
        rw [(isMAC_iff_maxLatticeRadius_eq_lubor m).mp hm_mac, ← hlub_eq] at hrho_m
        linarith
      · have hk2 : 2 ≤ k := by
          by_contra hlt2
          push Not at hlt2
          interval_cases k
          · exact hk_mac (isDMAC_zero le_rfl).1
          · exact hk_mac isMAC_one.1
        have h2pi_le_n : √(2 * Real.pi) ≤ √(n : ℝ) := by
          by_contra hgt
          push Not at hgt
          have hsqrt2_le : √2 ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn2)
          have h2pi_lt_2sqrt2 : √(2 * Real.pi) < 2 * √2 := by
            have h1 : √(2 * Real.pi) < √8 :=
              Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
            have h8 : √8 = 2 * √2 := by
              rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), hsqrt4]
            linarith
          have hdiff_pos : 0 < √(2 * Real.pi) - √(n : ℝ) := sub_pos.mpr hgt
          have hdiff_lt : √(2 * Real.pi) - √(n : ℝ) < √2 := by linarith
          have hsq_lt : (√(n : ℝ) - √(2 * Real.pi)) ^ 2 < 2 := by
            calc (√(n : ℝ) - √(2 * Real.pi)) ^ 2
                = (√(2 * Real.pi) - √(n : ℝ)) ^ 2 := by ring
              _ < √2 ^ 2 := by nlinarith
              _ = 2 := Real.sq_sqrt (by norm_num)
          have hk_le_real : (k : ℝ) ≤ (√(n : ℝ) - √(2 * Real.pi)) ^ 2 :=
            Nat.floor_le (sq_nonneg _)
          have h2_le_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        let S₀ : Finset ℕ := (Finset.range k).filter (fun m ↦ IsMAC m)
        have h0_mem : 0 ∈ S₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), (isDMAC_zero le_rfl).1⟩
        have hS₀_ne : S₀.Nonempty := ⟨0, h0_mem⟩
        let m := S₀.max' hS₀_ne
        have hm_mem := Finset.max'_mem S₀ hS₀_ne
        have hm_lt_k : m < k := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
        have hm_mac : IsMAC m := (Finset.mem_filter.mp hm_mem).2
        have hnon_mk : ∀ j : ℕ, m < j → j ≤ k → ¬ IsMAC j := by
          intro j hmj hjk hj_mac
          rcases eq_or_lt_of_le hjk with rfl | hlt
          · exact hk_mac hj_mac
          · have hle := Finset.le_max' S₀ j
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hj_mac⟩)
            omega
        have hlub_mk : lubor 2 k = lubor 2 m :=
          lubor_eq_of_non_dmac_interval le_rfl hm_mac hm_lt_k hnon_mk
        have hsqrt_k : √(k : ℝ) ≤ √(n : ℝ) - √(2 * Real.pi) := by
          rw [← Real.sqrt_sq (sub_nonneg.mpr h2pi_le_n)]
          exact Real.sqrt_le_sqrt (Nat.floor_le (sq_nonneg _))
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hsqrt_pi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr hpi_pos
        have hlub_k_lt_n : lubor 2 k < lubor 2 n := by
          have hk_ub := (lubor_two_bounds k).2
          have hn_lb := (lubor_two_bounds n).1
          rw [Real.sqrt_div (Nat.cast_nonneg k)] at hk_ub
          rw [Real.sqrt_div (Nat.cast_nonneg n)] at hn_lb
          have hdiv : √(k : ℝ) / √Real.pi ≤ (√(n : ℝ) - √(2 * Real.pi)) / √Real.pi :=
            div_le_div_of_nonneg_right hsqrt_k hsqrt_pi_pos.le
          have h2pi_eq : √(2 * Real.pi) / √Real.pi = √2 := by
            rw [Real.sqrt_mul (by norm_num), mul_div_cancel_right₀ _ hsqrt_pi_pos.ne']
          have hsub_div : (√(n : ℝ) - √(2 * Real.pi)) / √Real.pi + √2 =
              √(n : ℝ) / √Real.pi := by
            rw [sub_div, h2pi_eq]; ring
          linarith
        have hrho_m_lt_n : maxLatticeRadius 2 m < lubor 2 n := by
          rw [(isMAC_iff_maxLatticeRadius_eq_lubor m).mp hm_mac, ← hlub_mk]
          exact hlub_k_lt_n
        by_contra hnot_n
        let S₁ : Finset ℕ := (Finset.Icc m n).filter (fun j ↦ IsMAC j)
        have hm_mem₁ : m ∈ S₁ := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_trans hm_lt_k.le hk_le_n⟩, hm_mac⟩
        have hS₁_ne : S₁.Nonempty := ⟨m, hm_mem₁⟩
        let m' := S₁.max' hS₁_ne
        have hm'_mem := Finset.max'_mem S₁ hS₁_ne
        have hm'_le_n : m' ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm'_mem).1).2
        have hm'_mac : IsMAC m' := (Finset.mem_filter.mp hm'_mem).2
        have hm'_lt_n : m' < n := lt_of_le_of_ne hm'_le_n (fun heq ↦ hnot_n (heq ▸ hm'_mac))
        have hm'_ge_m : m ≤ m' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm'_mem).1).1
        have hnon_m'n : ∀ j : ℕ, m' < j → j ≤ n → ¬ IsMAC j := by
          intro j hm'j hjn hj_mac
          have hle_m' := Finset.le_max' S₁ j (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_trans hm'_ge_m hm'j.le, hjn⟩, hj_mac⟩)
          omega
        have hlub_m'n : lubor 2 n = lubor 2 m' :=
          lubor_eq_of_non_dmac_interval le_rfl hm'_mac hm'_lt_n hnon_m'n
        have hm'_gt_k : k < m' := by
          by_contra hle_k
          push Not at hle_k
          rcases eq_or_lt_of_le hle_k with hm'k | hlt_k
          · exact hk_mac (hm'k ▸ hm'_mac)
          · have hle_m : m' ≤ m := Finset.le_max' S₀ m' (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hlt_k, hm'_mac⟩)
            have hm'm : m' = m := le_antisymm hle_m hm'_ge_m
            rw [hm'm] at hlub_m'n
            linarith
        have hrho_m' : maxLatticeRadius 2 m' ≤ maxLatticeRadius 2 n :=
          hmax m' ⟨hm'_gt_k.le, hm'_lt_n⟩
        have hlt_n := maxLatticeRadius_two_lt_lubor_of_not_isMAC hnot_n
        rw [(isMAC_iff_maxLatticeRadius_eq_lubor m').mp hm'_mac, ← hlub_m'n] at hrho_m'
        linarith

/-! ### 2. Mirror symmetries (Table 3) and Pythagorean radii (Section 5.3) -/

private lemma norm_sub_eq_of_coord_sq {p q c : EuclideanSpace ℝ (Fin 2)}
    (hcoord : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) :
    ‖p - c‖ = ‖q - c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact hcoord

/-- Horizontal mirror symmetry (Table 3): when `c 1 = 0` or `c 1 = 1/2`,
`![x, y]` is a decoration iff `![x, (if c 1 = 0 then 0 else 1) - y]` is a decoration. -/
lemma mem_decorations_horizontal_mirror {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hc1 : c 1 = 0 ∨ c 1 = 1 / 2) (x y : ℤ) :
    (![x, y] : Fin 2 → ℤ) ∈ decorations 2 c r ↔
      (![x, (if c 1 = 0 then 0 else 1) - y] : Fin 2 → ℤ) ∈ decorations 2 c r := by
  rw [mem_decorations, mem_sphere, mem_decorations, mem_sphere, dist_eq_norm, dist_eq_norm,
    norm_sub_eq_of_coord_sq]
  simp only [latticePoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hc1 with h0 | hh
  · simp [h0]
  · simp [hh]; ring_nf

/-- Vertical mirror symmetry (Table 3): when `c 0 = 0` or `c 0 = 1/2`,
`![x, y]` is a decoration iff `![(if c 0 = 0 then 0 else 1) - x, y]` is a decoration. -/
lemma mem_decorations_vertical_mirror {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hc0 : c 0 = 0 ∨ c 0 = 1 / 2) (x y : ℤ) :
    (![x, y] : Fin 2 → ℤ) ∈ decorations 2 c r ↔
      (![(if c 0 = 0 then 0 else 1) - x, y] : Fin 2 → ℤ) ∈ decorations 2 c r := by
  rw [mem_decorations, mem_sphere, mem_decorations, mem_sphere, dist_eq_norm, dist_eq_norm,
    norm_sub_eq_of_coord_sq]
  simp only [latticePoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hc0 with h0 | hh
  · simp [h0]
  · simp [hh]; ring_nf

/-- Diagonal (`45°` slant) mirror symmetry (Table 3): when `c 0 = c 1`,
`![x, y]` is a decoration iff `![y, x]` is a decoration. -/
lemma mem_decorations_diagonal_mirror {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hc01 : c 0 = c 1) (x y : ℤ) :
    (![x, y] : Fin 2 → ℤ) ∈ decorations 2 c r ↔
      (![y, x] : Fin 2 → ℤ) ∈ decorations 2 c r := by
  rw [mem_decorations, mem_sphere, mem_decorations, mem_sphere, dist_eq_norm, dist_eq_norm,
    norm_sub_eq_of_coord_sq]
  simp only [latticePoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hc01]; ring_nf

/-- Section 5.3: For any positive integer `R ≥ 1`, the number of lattice points on the circle
centered at `(0, 0)` of radius `R` is divisible by `4` (via 4-fold rotational symmetry). -/
theorem four_dvd_card_decorations_origin_nat {R : ℕ} (hR : 1 ≤ R) :
    4 ∣ (decorations 2 0 (R : ℝ)).card := by
  let D := decorations 2 0 (R : ℝ)
  have hmem_iff : ∀ z : Fin 2 → ℤ, z ∈ D ↔ z 0 ^ 2 + z 1 ^ 2 = (R : ℤ) ^ 2 := by
    intro z
    simp only [D, mem_decorations, mem_sphere, dist_zero_right,
      ← sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg R), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, latticePoint_apply, Real.norm_eq_abs, sq_abs]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  let Q₁ := D.filter (fun z ↦ 0 < z 0 ∧ 0 ≤ z 1)
  let Q₂ := D.filter (fun z ↦ z 0 ≤ 0 ∧ 0 < z 1)
  let Q₃ := D.filter (fun z ↦ z 0 < 0 ∧ z 1 ≤ 0)
  let Q₄ := D.filter (fun z ↦ 0 ≤ z 0 ∧ z 1 < 0)
  have hno0 : (![0, 0] : Fin 2 → ℤ) ∉ D := by
    rw [hmem_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hR1 : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
    intro h0
    nlinarith
  have hrot12 : Q₁.card = Q₂.card := by
    refine Finset.card_bij (fun z _ ↦ ![-z 1, z 0]) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzD, hx, hy⟩ := Finset.mem_filter.mp hz
      rw [hmem_iff] at hzD
      refine Finset.mem_filter.mpr ⟨(hmem_iff _).mpr (by simp; linarith), ?_⟩
      simp; omega
    · intro z₁ _ z₂ _ heq
      have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
      simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1]
    · intro w hw
      obtain ⟨hwD, hx, hy⟩ := Finset.mem_filter.mp hw
      rw [hmem_iff] at hwD
      refine ⟨![w 1, -w 0], Finset.mem_filter.mpr ⟨(hmem_iff _).mpr (by simp; linarith), ?_⟩, ?_⟩
      · simp; omega
      · ext i; fin_cases i <;> simp
  have hrot23 : Q₂.card = Q₃.card := by
    refine Finset.card_bij (fun z _ ↦ ![-z 1, z 0]) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzD, hx, hy⟩ := Finset.mem_filter.mp hz
      rw [hmem_iff] at hzD
      refine Finset.mem_filter.mpr ⟨(hmem_iff _).mpr (by simp; linarith), ?_⟩
      simp; omega
    · intro z₁ _ z₂ _ heq
      have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
      simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1]
    · intro w hw
      obtain ⟨hwD, hx, hy⟩ := Finset.mem_filter.mp hw
      rw [hmem_iff] at hwD
      refine ⟨![w 1, -w 0], Finset.mem_filter.mpr ⟨(hmem_iff _).mpr (by simp; linarith), ?_⟩, ?_⟩
      · simp; omega
      · ext i; fin_cases i <;> simp
  have hrot34 : Q₃.card = Q₄.card := by
    refine Finset.card_bij (fun z _ ↦ ![-z 1, z 0]) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzD, hx, hy⟩ := Finset.mem_filter.mp hz
      rw [hmem_iff] at hzD
      refine Finset.mem_filter.mpr ⟨(hmem_iff _).mpr (by simp; linarith), ?_⟩
      simp; omega
    · intro z₁ _ z₂ _ heq
      have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
      simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1]
    · intro w hw
      obtain ⟨hwD, hx, hy⟩ := Finset.mem_filter.mp hw
      rw [hmem_iff] at hwD
      refine ⟨![w 1, -w 0], Finset.mem_filter.mpr ⟨(hmem_iff _).mpr (by simp; linarith), ?_⟩, ?_⟩
      · simp; omega
      · ext i; fin_cases i <;> simp
  have hunion : D = Q₁ ∪ (Q₂ ∪ (Q₃ ∪ Q₄)) := by
    ext z
    simp only [Q₁, Q₂, Q₃, Q₄, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hzD
      have hne0 : z ≠ ![0, 0] := fun heq ↦ hno0 (heq ▸ hzD)
      have hor : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra hboth; push Not at hboth; apply hne0; ext i; fin_cases i <;> simp [hboth]
      rcases lt_trichotomy (z 0) 0 with h0 | h0 | h0 <;>
        rcases lt_trichotomy (z 1) 0 with h1 | h1 | h1 <;>
        simp_all <;> omega
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Q₁ (Q₂ ∪ (Q₃ ∪ Q₄)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Q₁, Q₂, Q₃, Q₄, Finset.mem_union, Finset.mem_filter] at hz1 hz2
    omega
  have hd2 : Disjoint Q₂ (Q₃ ∪ Q₄) := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    simp only [Q₂, Q₃, Q₄, Finset.mem_union, Finset.mem_filter] at hz2 hz3
    omega
  have hd3 : Disjoint Q₃ Q₄ := by
    rw [Finset.disjoint_left]; intro z hz3 hz4
    simp only [Q₃, Q₄, Finset.mem_filter] at hz3 hz4
    omega
  have hcard_eq : D.card = 4 * Q₁.card := by
    rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3, hrot12, hrot23, hrot34]
    ring
  exact ⟨Q₁.card, hcard_eq⟩

/-- Section 5.3: Whenever `(a, b, R)` is a Pythagorean triple with `a ≠ 0` and `b ≠ 0`, the circle
centered at `(0, 0)` of radius `R` contains at least `12` decorations (`(±R, 0), (0, ±R)` plus the
`8` signed permutations `(±a, ±b), (±b, ±a)`). -/
theorem twelve_le_card_decorations_of_pythagoreanTriple {a b R : ℤ}
    (htrip : PythagoreanTriple a b R) (ha : a ≠ 0) (hb : b ≠ 0) (hR : 1 ≤ R) :
    12 ≤ (decorations 2 0 (R : ℝ)).card := by
  have hmem_iff : ∀ z : Fin 2 → ℤ, z ∈ decorations 2 0 (R : ℝ) ↔ z 0 ^ 2 + z 1 ^ 2 = R ^ 2 := by
    intro z
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ R)
    simp only [mem_decorations, mem_sphere, dist_zero_right,
      ← sq_eq_sq₀ (norm_nonneg _) hR0, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, latticePoint_apply, Real.norm_eq_abs, sq_abs]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hpyth : a ^ 2 + b ^ 2 = R ^ 2 := by
    have ht : a * a + b * b = R * R := htrip
    linear_combination ht
  let S : Finset (Fin 2 → ℤ) :=
    {![R, 0], ![-R, 0], ![0, R], ![0, -R],
     ![a, b], ![a, -b], ![-a, b], ![-a, -b],
     ![b, a], ![b, -a], ![-b, a], ![-b, -a]}
  have hsub : S ⊆ decorations 2 0 (R : ℝ) := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [hmem_iff]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> linarith
  have hno_sq2 : ¬ ∃ u v : ℕ, 0 < u ∧ 2 * u ^ 2 = v ^ 2 := by
    rintro ⟨u, v, hu, huv⟩
    induction u using Nat.strong_induction_on generalizing v with
    | ind u ih =>
      have hv2 : 2 ∣ v ^ 2 := ⟨u ^ 2, huv.symm⟩
      have hv : 2 ∣ v := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hv2
      rcases hv with ⟨v', rfl⟩
      have hu2 : 2 ∣ u ^ 2 := ⟨v' ^ 2, by linarith⟩
      have hu_div : 2 ∣ u := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hu2
      rcases hu_div with ⟨u', rfl⟩
      exact ih u' (by omega) v' (by omega) (by linarith)
  have hab_ne : a ≠ b ∧ a ≠ -b := by
    constructor
    · rintro rfl
      have hnat : a.natAbs ^ 2 + a.natAbs ^ 2 = R.natAbs ^ 2 := by
        have h2 : (a.natAbs : ℤ) ^ 2 + (a.natAbs : ℤ) ^ 2 = (R.natAbs : ℤ) ^ 2 := by
          simp only [Int.natAbs_sq]; exact hpyth
        exact_mod_cast h2
      exact hno_sq2 ⟨a.natAbs, R.natAbs, Int.natAbs_pos.mpr ha, by omega⟩
    · rintro rfl
      have hnat : b.natAbs ^ 2 + b.natAbs ^ 2 = R.natAbs ^ 2 := by
        have h2 : (b.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 = (R.natAbs : ℤ) ^ 2 := by
          simp only [Int.natAbs_sq]; linarith
        exact_mod_cast h2
      exact hno_sq2 ⟨b.natAbs, R.natAbs, Int.natAbs_pos.mpr hb, by omega⟩
  have hcard_S : S.card = 12 := by
    have haR : a ≠ R ∧ a ≠ -R := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · subst h
        have h0 : b ^ 2 = 0 := by linarith
        exact hb (sq_eq_zero_iff.mp h0)
      · subst h
        have h0 : b ^ 2 = 0 := by linarith
        exact hb (sq_eq_zero_iff.mp h0)
    have hbR : b ≠ R ∧ b ≠ -R := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · subst h
        have h0 : a ^ 2 = 0 := by linarith
        exact ha (sq_eq_zero_iff.mp h0)
      · subst h
        have h0 : a ^ 2 = 0 := by linarith
        exact ha (sq_eq_zero_iff.mp h0)
    have hpair_ne : ∀ x₁ y₁ x₂ y₂ : ℤ,
        (![x₁, y₁] : Fin 2 → ℤ) = ![x₂, y₂] → x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ h
      exact ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩
    dsimp [S]
    repeat (
      rw [Finset.card_insert_of_notMem]
      swap
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        repeat' constructor
        all_goals (intro h; obtain ⟨h0, h1⟩ := hpair_ne _ _ _ _ h; omega))
    rw [Finset.card_singleton]
  calc 12 = S.card := hcard_S.symm
    _ ≤ (decorations 2 0 (R : ℝ)).card := Finset.card_le_card hsub

end Papers.arxiv_2609_16081
