module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity
public import Papers.arxiv_2610_39637.LowerBanachConstruction

/-!
# Exact Lower Banach Density Thresholds `1 / 2` and `3 / 4` for Unrestricted Sumsets

This module completes the formalization of Section 7 (`sections/kr.tex`) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), proving parts (b) and (c) of the logarithmic-drift rotation theorem,
answering both parts of Question 5.2 of Kousek and Radić (2025) negatively, and establishing the
exact lower Banach density suprema `1 / 2` (both for `t ≥ 0` and for `t ≥ 1`) and `3 / 4`:

* **Sumset avoidance (`thm_kr_main_b`, `thm_kr_main_c`, `thm_kr_main`)**: when
  `κ log 2 ≡ 1 / 2 (mod 1)` and `0 < δ < 1 / 4`, `krSetE α κ δ` contains no shifted unrestricted
  sumset `B + B + t` (`t : ℤ`, `B : Set ℕ` infinite), and `krSetA α κ δ` contains no unshifted
  sumset `B + B` (`B : Set ℕ` infinite).
* **Comparison with lower natural density (`lowerBanachDensityNat_le_lowerNaturalDensity`)**:
  taking `M = 1` identifies `[1, 1 + N)` with `[1, N]`, yielding
  `lowerBanachDensityNat A ≤ Dynamics.lowerNaturalDensity A`.
* **Kousek–Radić upper bounds on `lowerBanachDensityNat`**: combining
  `lowerBanachDensityNat_le_lowerNaturalDensity` with
  `Nat.kousek_radic_unrestricted_sumset_shift_of_one_half_lt` and
  `Nat.kousek_radic_unrestricted_sumset_of_three_quarters_lt` shows that `lowerBanachDensityNat A >
  1 / 2` forces `B + B + t ⊆ A` both for `t ≤ 1` and (via `C = {b - 1 | b ∈ B, b ≥ 2}` when
  `t = 0`) for `t ≥ 1`, while `lowerBanachDensityNat A > 3 / 4` forces `B + B ⊆ A`.
* **Negative resolution of Question 5.2 and exact suprema (`question_5_2_negative`,
  `sSup_lowerBanachDensityNat_no_sumset_nonneg_shift`,
  `sSup_lowerBanachDensityNat_no_sumset_pos_shift`,
  `sSup_lowerBanachDensityNat_no_sumset`, `cor_kr_main`)**: explicit counterexamples at
  `δ = 1 / 24` (`d_*(E) = 5 / 12 > 1 / 3`, `d_*(A') = 17 / 24 > 2 / 3`) and exact threshold
  identities `= 1 / 2` and `= 3 / 4`.

## Main declarations

* `Papers.arxiv_2610_39637.thm_kr_main_b`,
  `Papers.arxiv_2610_39637.not_int_sumset_shift_subset_krSetE`,
  `Papers.arxiv_2610_39637.thm_kr_main_c`, `Papers.arxiv_2610_39637.thm_kr_main`: sumset
  avoidance of `krSetE` and `krSetA` and full main theorem of Section 7.
* `Papers.arxiv_2610_39637.lowerBanachDensityNat_le_lowerNaturalDensity`,
  `Papers.arxiv_2610_39637.exists_sumset_shift_le_one_of_one_half_lt_lowerBanachDensityNat`,
  `Papers.arxiv_2610_39637.exists_sumset_pos_shift_of_one_half_lt_lowerBanachDensityNat`,
  `Papers.arxiv_2610_39637.exists_sumset_of_three_quarters_lt_lowerBanachDensityNat`: bridge to
  `Dynamics.lowerNaturalDensity` and Kousek–Radić sumset consequences above `1 / 2` and `3 / 4`.
* `Papers.arxiv_2610_39637.question_5_2_negative`,
  `Papers.arxiv_2610_39637.sSup_lowerBanachDensityNat_no_sumset_nonneg_shift`,
  `Papers.arxiv_2610_39637.sSup_lowerBanachDensityNat_no_sumset_pos_shift`,
  `Papers.arxiv_2610_39637.sSup_lowerBanachDensityNat_no_sumset`,
  `Papers.arxiv_2610_39637.cor_kr_main`: negative answers to Question 5.2 and exact suprema
  `= 1 / 2` and `= 3 / 4`.

## Source correspondence

* `sections/kr.tex` (`\label{KR:sec:main}`, lines 27–68, 128–166):
  * `\label{KR:thm:main}` (`\label{KR:it:E}`, lines 36–50, 128–161):
    `thm_kr_main_b`, `not_int_sumset_shift_subset_krSetE`, `thm_kr_main_c`, `thm_kr_main`.
  * `\label{KR:cor:main}` (lines 52–68): `lowerBanachDensityNat_le_lowerNaturalDensity`,
    `exists_sumset_shift_le_one_of_one_half_lt_lowerBanachDensityNat`,
    `exists_sumset_pos_shift_of_one_half_lt_lowerBanachDensityNat`,
    `exists_sumset_of_three_quarters_lt_lowerBanachDensityNat`, `question_5_2_negative`,
    `sSup_lowerBanachDensityNat_no_sumset_nonneg_shift`,
    `sSup_lowerBanachDensityNat_no_sumset_pos_shift`,
    `sSup_lowerBanachDensityNat_no_sumset`, `cor_kr_main`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Sumset Avoidance of `krSetE` and `krSetA` -/

section SumsetAvoidance

private lemma abs_log_sub_log_two_le {u v : ℝ} (hv : 0 < v) (huv : v ≤ u) :
    |Real.log u - Real.log v - Real.log 2| ≤ |u - 2 * v| / v := by
  have hu : 0 < u := lt_of_lt_of_le hv huv
  have hz : 0 < u / (2 * v) := by positivity
  have heq : Real.log u - Real.log v - Real.log 2 = Real.log (u / (2 * v)) := by
    rw [Real.log_div hu.ne' (by positivity), Real.log_mul two_ne_zero hv.ne']
    ring
  rw [heq]
  have h1 := Real.log_le_sub_one_of_pos hz
  have h2 := Real.one_sub_inv_le_log_of_pos hz
  have he1 : u / (2 * v) - 1 = (u - 2 * v) / (2 * v) := by field_simp
  have he2 : 1 - (u / (2 * v))⁻¹ = (u - 2 * v) / u := by field_simp
  rw [he1] at h1
  rw [he2] at h2
  have h3 : (u - 2 * v) / (2 * v) ≤ |u - 2 * v| / v := by
    rw [div_le_div_iff₀ (by positivity) hv]
    nlinarith [le_abs_self (u - 2 * v), abs_nonneg (u - 2 * v)]
  have h4 : -(|u - 2 * v| / v) ≤ (u - 2 * v) / u := by
    rw [neg_le, ← neg_div, div_le_div_iff₀ hu hv]
    nlinarith [neg_abs_le (u - 2 * v), abs_nonneg (u - 2 * v)]
  rw [abs_le]
  constructor <;> linarith

/-- **Shifted sumset avoidance of `krSetE α κ δ`**: if `κ log 2 ≡ 1 / 2 (mod 1)` and `δ > 0`, then
for every integer `t : ℤ` and every infinite subset `B : Set ℕ`, not every sum `b + b' + t`
(`b, b' ∈ B`) lies in `(↑) '' krSetE α κ δ`. -/
theorem thm_kr_main_b (α : ℝ) {κ δ : ℝ} (hκ2 : ∃ k : ℤ, κ * Real.log 2 = 1 / 2 + (k : ℝ))
    (hδ : 0 < δ) (t : ℤ) {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ b ∈ B, ∀ b' ∈ B, ∃ n ∈ krSetE α κ δ, (n : ℤ) = (b : ℤ) + (b' : ℤ) + t := by
  intro hBB
  obtain ⟨k, hk⟩ := hκ2
  let η : ℝ := 2 * δ
  have hη0 : 0 < η := by dsimp only [η]; linarith
  let N : ℕ := ⌈2 / η⌉₊ + 1
  have hN0 : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hNη : 1 / (N : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hN0]
    have hceil := Nat.le_ceil (2 / η)
    have h2 : 2 / η < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    rw [div_lt_iff₀ hη0] at h2
    linarith
  let bin : ℕ → ℕ := fun b ↦ ⌊Int.fract ((b : ℝ) * α) * (N : ℝ)⌋₊
  have hbin_lt : ∀ b : ℕ, bin b < N := fun b ↦ by
    dsimp only [bin]
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hN0.le)]
    have hlt1 := Int.fract_lt_one ((b : ℝ) * α)
    nlinarith
  have hbin_close : ∀ b b' : ℕ, bin b = bin b' →
      |Int.fract ((b : ℝ) * α) - Int.fract ((b' : ℝ) * α)| < η / 2 := by
    intro b b' hbb
    have h1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((b : ℝ) * α)) hN0.le)
    have h2 := Nat.lt_floor_add_one (Int.fract ((b : ℝ) * α) * (N : ℝ))
    have h3 := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((b' : ℝ) * α)) hN0.le)
    have h4 := Nat.lt_floor_add_one (Int.fract ((b' : ℝ) * α) * (N : ℝ))
    have hbb' : (⌊Int.fract ((b : ℝ) * α) * (N : ℝ)⌋₊ : ℝ) =
        (⌊Int.fract ((b' : ℝ) * α) * (N : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast hbb
    have h5 : |Int.fract ((b : ℝ) * α) - Int.fract ((b' : ℝ) * α)| * (N : ℝ) < 1 := by
      rw [show |Int.fract ((b : ℝ) * α) - Int.fract ((b' : ℝ) * α)| * (N : ℝ) =
          |(Int.fract ((b : ℝ) * α) - Int.fract ((b' : ℝ) * α)) * (N : ℝ)| by
        rw [abs_mul, abs_of_pos hN0], abs_lt, sub_mul]
      constructor <;> linarith
    have h6 : |Int.fract ((b : ℝ) * α) - Int.fract ((b' : ℝ) * α)| < 1 / (N : ℝ) := by
      rwa [lt_div_iff₀ hN0]
    linarith
  obtain ⟨j, -, hj⟩ : ∃ j < N, {b ∈ B | bin b = j}.Infinite := by
    by_contra hcon
    push Not at hcon
    apply hB
    refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun j hj ↦ hcon j hj).subset ?_
    intro b hb
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨bin b, hbin_lt b, hb, rfl⟩
  obtain ⟨b', ⟨hb'B, hb'j⟩⟩ := hj.nonempty
  let D : ℝ := 2 * (b' : ℝ) + (t : ℝ)
  let T : ℕ := ⌈2 * |κ| * |D| / η + |(t : ℝ)|⌉₊ + b'
  obtain ⟨b, ⟨hbB, hbj⟩, hbT⟩ := hj.exists_gt T
  have hbT' : 2 * |κ| * |D| / η + |(t : ℝ)| < (b : ℝ) - (b' : ℝ) := by
    have hceil := Nat.le_ceil (2 * |κ| * |D| / η + |(t : ℝ)|)
    have h2 : (T : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hbT
    dsimp only [T] at h2
    push_cast at h2
    linarith
  have hbb' : (b' : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by dsimp only [T] at hbT; omega)
  obtain ⟨n₁, hn₁E, hn₁⟩ := hBB b hbB b hbB
  obtain ⟨n₂, hn₂E, hn₂⟩ := hBB b hbB b' hb'B
  have hn₁E' := mem_krSetE_iff.mp hn₁E
  have hn₂E' := mem_krSetE_iff.mp hn₂E
  have hn₁R : (n₁ : ℝ) = 2 * (b : ℝ) + (t : ℝ) := by
    have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hn₁
    push_cast at hcast
    linarith
  have hn₂R : (n₂ : ℝ) = (b : ℝ) + (b' : ℝ) + (t : ℝ) := by
    have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hn₂
    push_cast at hcast
    linarith
  have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂E'.1
  have hn₁₂ : (n₂ : ℝ) ≤ (n₁ : ℝ) := by rw [hn₁R, hn₂R]; linarith
  let r : ℝ := κ * (Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) - Real.log 2)
  have hr_lt : |r| < η / 2 := by
    have h1 := abs_log_sub_log_two_le hn₂pos hn₁₂
    have he1 : (n₁ : ℝ) - 2 * (n₂ : ℝ) = -D := by rw [hn₁R, hn₂R]; dsimp only [D]; ring
    rw [he1, abs_neg] at h1
    have h2 : |r| ≤ |κ| * (|D| / (n₂ : ℝ)) := by
      dsimp only [r]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)
    have h3 : 2 * |κ| * |D| / η < (n₂ : ℝ) := by
      rw [hn₂R]
      have hneg := neg_abs_le (t : ℝ)
      linarith
    rw [div_lt_iff₀ hη0] at h3
    have h4 : |κ| * (|D| / (n₂ : ℝ)) < η / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hn₂pos]
      linarith
    linarith
  let d : ℝ := Int.fract ((b : ℝ) * α) - Int.fract ((b' : ℝ) * α)
  have hd_lt : |d| < η / 2 := hbin_close b b' (by rw [hbj, hb'j])
  let x : ℝ := Int.fract (krPhase α κ n₁)
  let y : ℝ := Int.fract (krPhase α κ n₂)
  have hxE : x ∈ Set.Ico 0 (1 / 2 - 2 * δ) := hn₁E'.2
  have hyE : y ∈ Set.Ico 0 (1 / 2 - 2 * δ) := hn₂E'.2
  let J : ℤ := ⌊(b : ℝ) * α⌋ - ⌊(b' : ℝ) * α⌋ - k - ⌊krPhase α κ n₁⌋ + ⌊krPhase α κ n₂⌋
  have hJeq : x - y + 1 / 2 = d - r + (J : ℝ) := by
    have he1 := Int.self_sub_floor (krPhase α κ n₁)
    have he2 := Int.self_sub_floor (krPhase α κ n₂)
    have he3 := Int.self_sub_floor ((b : ℝ) * α)
    have he4 := Int.self_sub_floor ((b' : ℝ) * α)
    have hφ : krPhase α κ n₁ - krPhase α κ n₂ =
        ((b : ℝ) - (b' : ℝ)) * α - κ * (Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ)) := by
      rw [krPhase_def, krPhase_def, hn₁R, hn₂R]
      ring
    dsimp only [x, y, d, r, J]
    rw [← he1, ← he2, ← he3, ← he4]
    push_cast
    linarith [hφ, hk]
  have hJ0 : (0 : ℝ) < (J : ℝ) := by
    rw [abs_lt] at hr_lt hd_lt
    dsimp only [η] at hr_lt hd_lt
    linarith [hxE.1, hxE.2, hyE.1, hyE.2]
  have hJ1 : (J : ℝ) < 1 := by
    rw [abs_lt] at hr_lt hd_lt
    dsimp only [η] at hr_lt hd_lt
    linarith [hxE.1, hxE.2, hyE.1, hyE.2]
  have hJ_pos : (0 : ℤ) < J := by exact_mod_cast hJ0
  have hJ_lt : J < (1 : ℤ) := by exact_mod_cast hJ1
  omega

/-- Pointwise integer-sumset form of `thm_kr_main_b`: for every `t : ℤ` and infinite `B : Set ℕ`,
`(↑B : Set ℤ) + (↑B : Set ℤ) + {t} ⊈ (↑(krSetE α κ δ) : Set ℤ)`. -/
theorem not_int_sumset_shift_subset_krSetE (α : ℝ) {κ δ : ℝ}
    (hκ2 : ∃ k : ℤ, κ * Real.log 2 = 1 / 2 + (k : ℝ)) (hδ : 0 < δ) (t : ℤ) {B : Set ℕ}
    (hB : B.Infinite) :
    ¬ ((Nat.cast '' B : Set ℤ) + (Nat.cast '' B : Set ℤ) + ({t} : Set ℤ) ⊆
      (Nat.cast '' krSetE α κ δ : Set ℤ)) := by
  intro hsub
  refine thm_kr_main_b α hκ2 hδ t hB fun b hb b' hb' ↦ ?_
  have hin : (b : ℤ) + (b' : ℤ) + t ∈
      (Nat.cast '' B : Set ℤ) + (Nat.cast '' B : Set ℤ) + ({t} : Set ℤ) :=
    Set.add_mem_add (Set.add_mem_add ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩) (Set.mem_singleton t)
  obtain ⟨n, hn, hneq⟩ := hsub hin
  exact ⟨n, hn, hneq⟩

/-- **Unshifted sumset avoidance of `krSetA α κ δ`**: if `κ log 2 ≡ 1 / 2 (mod 1)` and `δ > 0`,
then for every infinite subset `B : Set ℕ`, `B + B ⊈ krSetA α κ δ`. -/
theorem thm_kr_main_c (α : ℝ) {κ δ : ℝ} (hκ2 : ∃ k : ℤ, κ * Real.log 2 = 1 / 2 + (k : ℝ))
    (hδ : 0 < δ) {B : Set ℕ} (hB : B.Infinite) :
    ¬ (B + B ⊆ krSetA α κ δ) := by
  intro hsub
  have hparity : ∀ s : ℕ, {b ∈ B | b % 2 = s}.Infinite → False := by
    intro s hinf
    let C : Set ℕ := {k : ℕ | 2 * k + s ∈ B}
    have hCinf : C.Infinite := by
      intro hfin
      apply hinf
      refine (hfin.image (fun k : ℕ ↦ 2 * k + s)).subset ?_
      rintro b ⟨hb, hbs⟩
      refine ⟨b / 2, ?_, by dsimp only; omega⟩
      dsimp only [C]
      rw [Set.mem_ofPred_eq, show 2 * (b / 2) + s = b by omega]
      exact hb
    refine thm_kr_main_b α hκ2 hδ (s : ℤ) hCinf fun c₁ hc₁ c₂ hc₂ ↦ ?_
    have hsum_mem : (2 * c₁ + s) + (2 * c₂ + s) ∈ krSetA α κ δ :=
      hsub (Set.add_mem_add hc₁ hc₂)
    rcases mem_krSetA_iff.mp hsum_mem with ⟨r, hr⟩ | ⟨m, hm, hm2⟩
    · omega
    · refine ⟨m, hm, ?_⟩
      have hmeq : m = c₁ + c₂ + s := by omega
      rw [hmeq]
      push_cast
      ring
  have hunion : B = {b ∈ B | b % 2 = 0} ∪ {b ∈ B | b % 2 = 1} := by
    ext b
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hb ↦ ?_, ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exact Or.inl ⟨hb, h0⟩
      · exact Or.inr ⟨hb, h1⟩
    · rintro (⟨hb, -⟩ | ⟨hb, -⟩) <;> exact hb
  rw [hunion] at hB
  rcases Set.infinite_union.mp hB with h0 | h1
  · exact hparity 0 h0
  · exact hparity 1 h1

/-- **Full Logarithmic-Drift Rotation Construction**: for irrational `α`, `κ > 0` with
`κ log 2 ≡ 1 / 2 (mod 1)`, and `0 < δ < 1 / 4`, (a) `krSetE α κ δ` has uniform and lower/upper
Banach density `1 / 2 - 2 * δ` while `krSetA α κ δ` has uniform and lower/upper Banach density
`3 / 4 - δ`; (b) `krSetE α κ δ` avoids `B + B + t` for all `t : ℤ` and infinite `B : Set ℕ`; and
(c) `krSetA α κ δ` avoids `B + B` for all infinite `B : Set ℕ`. -/
theorem thm_kr_main {α κ δ : ℝ} (hα : Irrational α) (hκ : 0 < κ)
    (hκ2 : ∃ k : ℤ, κ * Real.log 2 = 1 / 2 + (k : ℝ)) (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ((∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, 1 ≤ M → H₀ ≤ H →
        |((krSetE α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (1 / 2 - 2 * δ) * (H : ℝ)| ≤
          ε * (H : ℝ)) ∧
      lowerBanachDensityNat (krSetE α κ δ) = 1 / 2 - 2 * δ ∧
      Dynamics.upperBanachDensityNat (krSetE α κ δ) = 1 / 2 - 2 * δ ∧
      (∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ M H : ℕ, 1 ≤ M → H₀ ≤ H →
        |((krSetA α κ δ ∩ Set.Ico M (M + H)).ncard : ℝ) - (3 / 4 - δ) * (H : ℝ)| ≤
          ε * (H : ℝ)) ∧
      lowerBanachDensityNat (krSetA α κ δ) = 3 / 4 - δ ∧
      Dynamics.upperBanachDensityNat (krSetA α κ δ) = 3 / 4 - δ) ∧
    (∀ (t : ℤ) (B : Set ℕ), B.Infinite →
      ¬ ((Nat.cast '' B : Set ℤ) + (Nat.cast '' B : Set ℤ) + ({t} : Set ℤ) ⊆
        (Nat.cast '' krSetE α κ δ : Set ℤ))) ∧
    (∀ B : Set ℕ, B.Infinite → ¬ (B + B ⊆ krSetA α κ δ)) :=
  ⟨thm_kr_main_a hα hκ hδ hδ',
    fun t _ hB ↦ not_int_sumset_shift_subset_krSetE α hκ2 hδ t hB,
    fun _ hB ↦ thm_kr_main_c α hκ2 hδ hB⟩

end SumsetAvoidance

/-! ### 2. Lower Natural Density Bridge and Kousek–Radić Upper Bounds -/

section KousekRadicUpperBounds

/-- Taking `M = 1` identifies `[1, 1 + N)` with `[1, N]`, bounding `minPosNatIntervalCount A N`
above by `Dynamics.prefixCardIcc A N`. -/
theorem minPosNatIntervalCount_le_prefixCardIcc (A : Set ℕ) (N : ℕ) :
    minPosNatIntervalCount A N ≤ Dynamics.prefixCardIcc A N := by
  refine (minPosNatIntervalCount_le_ncard le_rfl N).trans_eq ?_
  rw [Dynamics.prefixCardIcc_def]
  congr 2
  ext x
  simp only [Set.mem_Ico, Set.mem_Icc]
  omega

/-- **Lower Banach density never exceeds lower natural density**:
`lowerBanachDensityNat A ≤ Dynamics.lowerNaturalDensity A` for every `A : Set ℕ`. -/
theorem lowerBanachDensityNat_le_lowerNaturalDensity (A : Set ℕ) :
    lowerBanachDensityNat A ≤ Dynamics.lowerNaturalDensity A := by
  have hlim := tendsto_minPosNatIntervalCount_div A
  rw [← hlim.liminf_eq, Dynamics.lowerNaturalDensity_def]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ ?_)
    (Filter.isBoundedUnder_of ⟨0, fun N ↦ by positivity⟩)
    (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div A)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (minPosNatIntervalCount_le_prefixCardIcc A N)) (Nat.cast_nonneg N)

/-- If `1 / 2 < lowerBanachDensityNat A`, then `A` contains `B + B + {t}` for some infinite
`B ⊆ posNatSet` and some shift `t ≤ 1`. -/
theorem exists_sumset_shift_le_one_of_one_half_lt_lowerBanachDensityNat {A : Set ℕ}
    (hA : (1 : ℝ) / 2 < lowerBanachDensityNat A) :
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℕ, t ≤ 1 ∧ B + B + ({t} : Set ℕ) ⊆ A := by
  have hld : (1 : ℝ) / 2 < Dynamics.lowerNaturalDensity A :=
    hA.trans_le (lowerBanachDensityNat_le_lowerNaturalDensity A)
  obtain ⟨B, hB_inf, hB_pos, t, ht, hsum⟩ :=
    Nat.kousek_radic_unrestricted_sumset_shift_of_one_half_lt hld
  refine ⟨B, fun b hb ↦ mem_posNatSet_iff.mpr (hB_pos b hb), hB_inf, t, ht, ?_⟩
  rintro _ ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, _, rfl, rfl⟩
  exact hsum b₁ hb₁ b₂ hb₂

/-- If `1 / 2 < lowerBanachDensityNat A`, then `A` also contains `B + B + {t}` for some infinite
`B ⊆ posNatSet` and some *positive* shift `t ≥ 1` (replacing `B` by `{b - 1 | b ∈ B, 2 ≤ b}` and
`t = 0` by `t = 2` when `B + B ⊆ A`). -/
theorem exists_sumset_pos_shift_of_one_half_lt_lowerBanachDensityNat {A : Set ℕ}
    (hA : (1 : ℝ) / 2 < lowerBanachDensityNat A) :
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℕ, 1 ≤ t ∧ B + B + ({t} : Set ℕ) ⊆ A := by
  obtain ⟨B, hB_pos, hB_inf, t, ht, hsum⟩ :=
    exists_sumset_shift_le_one_of_one_half_lt_lowerBanachDensityNat hA
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · let B₂ : Set ℕ := B \ ({0, 1} : Set ℕ)
    have hB₂_inf : B₂.Infinite := hB_inf.sdiff (Set.toFinite ({0, 1} : Set ℕ))
    have hB₂_ge : ∀ b ∈ B₂, 2 ≤ b := by
      rintro b ⟨_, hb01⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb01
      omega
    let C : Set ℕ := (· - 1) '' B₂
    have hinj : Set.InjOn (· - 1 : ℕ → ℕ) B₂ := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := hB₂_ge b₁ hb₁
      have h2 := hB₂_ge b₂ hb₂
      dsimp only at heq
      omega
    refine ⟨C, ?_, hB₂_inf.image hinj, 2, by omega, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      have hb2 := hB₂_ge b hb
      exact mem_posNatSet_iff.mpr (by dsimp only; omega)
    · rintro _ ⟨_, ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩, _, rfl, rfl⟩
      have hb1_ge := hB₂_ge b₁ hb₁
      have hb2_ge := hB₂_ge b₂ hb₂
      have hmem0 : b₁ + b₂ + 0 ∈ B + B + ({0} : Set ℕ) :=
        Set.add_mem_add (Set.add_mem_add hb₁.1 hb₂.1) (Set.mem_singleton 0)
      have hmemA := hsum hmem0
      dsimp only
      rwa [show (b₁ - 1) + (b₂ - 1) + 2 = b₁ + b₂ + 0 by omega]
  · exact ⟨B, hB_pos, hB_inf, 1, le_rfl, hsum⟩

/-- If `3 / 4 < lowerBanachDensityNat A`, then `A` contains `B + B` for some infinite
`B ⊆ posNatSet`. -/
theorem exists_sumset_of_three_quarters_lt_lowerBanachDensityNat {A : Set ℕ}
    (hA : (3 : ℝ) / 4 < lowerBanachDensityNat A) :
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ B + B ⊆ A := by
  have hld : (3 : ℝ) / 4 < Dynamics.lowerNaturalDensity A :=
    hA.trans_le (lowerBanachDensityNat_le_lowerNaturalDensity A)
  obtain ⟨B, hB_inf, hB_pos, hsum⟩ :=
    Nat.kousek_radic_unrestricted_sumset_of_three_quarters_lt hld
  refine ⟨B, fun b hb ↦ mem_posNatSet_iff.mpr (hB_pos b hb), hB_inf, ?_⟩
  rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  exact hsum b₁ hb₁ b₂ hb₂

end KousekRadicUpperBounds

/-! ### 3. Negative Answers to Question 5.2 and Exact Lower Banach Density Suprema -/

section ExactThresholdsAndQuestion52

private lemma kr_kappa_pos : 0 < 1 / (2 * Real.log 2) := by
  have hlog := Real.log_pos one_lt_two
  positivity

private lemma kr_kappa_spec :
    ∃ k : ℤ, (1 / (2 * Real.log 2)) * Real.log 2 = 1 / 2 + (k : ℝ) := by
  refine ⟨0, ?_⟩
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  simp

private lemma not_nat_sumset_shift_subset_krSetE (α : ℝ) {κ δ : ℝ}
    (hκ2 : ∃ k : ℤ, κ * Real.log 2 = 1 / 2 + (k : ℝ)) (hδ : 0 < δ) (t : ℕ) {B : Set ℕ}
    (hB : B.Infinite) :
    ¬ (B + B + ({t} : Set ℕ) ⊆ krSetE α κ δ) := by
  intro hsub
  refine thm_kr_main_b α hκ2 hδ (t : ℤ) hB fun b hb b' hb' ↦ ?_
  have hin : b + b' + t ∈ B + B + ({t} : Set ℕ) :=
    Set.add_mem_add (Set.add_mem_add hb hb') (Set.mem_singleton t)
  exact ⟨b + b' + t, hsub hin, by push_cast; ring⟩

/-- **Negative answers to both parts of Question 5.2 of Kousek and Radić (2025)**:
(1) there exists `A ⊆ posNatSet` with `1 / 3 < lowerBanachDensityNat A` containing no `B + B + {t}`
for any infinite `B ⊆ posNatSet` and any `t : ℕ` (in particular any `t ≥ 1`); and
(2) there exists `A ⊆ posNatSet` with `2 / 3 < lowerBanachDensityNat A` containing no `B + B` for
any infinite `B ⊆ posNatSet`. -/
theorem question_5_2_negative :
    (∃ A : Set ℕ, A ⊆ posNatSet ∧ (1 : ℝ) / 3 < lowerBanachDensityNat A ∧
      ∀ (t : ℕ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite → ¬ (B + B + ({t} : Set ℕ) ⊆ A)) ∧
    (∃ A : Set ℕ, A ⊆ posNatSet ∧ (2 : ℝ) / 3 < lowerBanachDensityNat A ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A)) := by
  have hδ : (0 : ℝ) < 1 / 24 := by norm_num
  have hδ' : (1 : ℝ) / 24 < 1 / 4 := by norm_num
  obtain ⟨_, hdE, _, _, hdA, _⟩ := thm_kr_main_a irrational_sqrt_two kr_kappa_pos hδ hδ'
  refine ⟨⟨krSetE (Real.sqrt 2) (1 / (2 * Real.log 2)) (1 / 24),
      krSetE_subset_posNatSet _ _ _, ?_, ?_⟩,
    ⟨krSetA (Real.sqrt 2) (1 / (2 * Real.log 2)) (1 / 24),
      krSetA_subset_posNatSet _ _ _, ?_, ?_⟩⟩
  · rw [hdE]
    norm_num
  · intro t B _ hB
    exact not_nat_sumset_shift_subset_krSetE (Real.sqrt 2) kr_kappa_spec hδ t hB
  · rw [hdA]
    norm_num
  · intro B _ hB
    exact thm_kr_main_c (Real.sqrt 2) kr_kappa_spec hδ hB

/-- **Exact lower Banach density threshold `1 / 2` for shifted unrestricted sumsets (`t ≥ 0`)**:
`\sup \{lowerBanachDensityNat A | A ⊆ posNatSet, ∀ t ≥ 0, ∀ infinite B ⊆ posNatSet, B + B + t ⊈ A\}
= 1 / 2`. -/
theorem sSup_lowerBanachDensityNat_no_sumset_nonneg_shift :
    sSup (lowerBanachDensityNat '' {A : Set ℕ | A ⊆ posNatSet ∧
      ∀ (t : ℕ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite →
        ¬ (B + B + ({t} : Set ℕ) ⊆ A)}) = 1 / 2 := by
  let S : Set (Set ℕ) := {A : Set ℕ | A ⊆ posNatSet ∧
    ∀ (t : ℕ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite → ¬ (B + B + ({t} : Set ℕ) ⊆ A)}
  have hne : (lowerBanachDensityNat '' S).Nonempty := by
    refine Set.Nonempty.image lowerBanachDensityNat ⟨∅, Set.empty_subset _, ?_⟩
    intro t B _ hB hsub
    obtain ⟨b, hb⟩ := hB.nonempty
    exact Set.notMem_empty (b + b + t)
      (hsub (Set.add_mem_add (Set.add_mem_add hb hb) (Set.mem_singleton t)))
  have hupper : ∀ A ∈ S, lowerBanachDensityNat A ≤ 1 / 2 := by
    intro A hA
    by_contra hgt
    push Not at hgt
    obtain ⟨B, hB_pos, hB_inf, t, _, hsum⟩ :=
      exists_sumset_shift_le_one_of_one_half_lt_lowerBanachDensityNat hgt
    exact hA.2 t B hB_pos hB_inf hsum
  have hbdd : BddAbove (lowerBanachDensityNat '' S) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact hupper A hA
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨A, hA, rfl⟩
    exact hupper A hA
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min ε (1 / 4) / 4
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hδ' : δ < 1 / 4 := by dsimp only [δ]; linarith [min_le_right ε (1 / 4)]
    let A : Set ℕ := krSetE (Real.sqrt 2) (1 / (2 * Real.log 2)) δ
    have hA_mem : A ∈ S := ⟨krSetE_subset_posNatSet _ _ _,
      fun t _ _ hB ↦ not_nat_sumset_shift_subset_krSetE (Real.sqrt 2) kr_kappa_spec hδ t hB⟩
    obtain ⟨_, hdE, _, _, _, _⟩ := thm_kr_main_a irrational_sqrt_two kr_kappa_pos hδ hδ'
    have hle_sup : lowerBanachDensityNat A ≤ sSup (lowerBanachDensityNat '' S) :=
      le_csSup hbdd ⟨A, hA_mem, rfl⟩
    have h2δ : 2 * δ ≤ ε := by dsimp only [δ]; linarith [min_le_left ε (1 / 4)]
    change (1 : ℝ) / 2 ≤ sSup (lowerBanachDensityNat '' S) + ε
    dsimp only [A] at hle_sup
    rw [hdE] at hle_sup
    linarith

/-- **Exact lower Banach density threshold `1 / 2` for positively shifted sumsets (`1 ≤ t`)**:
restricting shifts to `t ≥ 1` (`t ∈ posNatSet`) leaves the supremum equal to `1 / 2`. -/
theorem sSup_lowerBanachDensityNat_no_sumset_pos_shift :
    sSup (lowerBanachDensityNat '' {A : Set ℕ | A ⊆ posNatSet ∧
      ∀ t : ℕ, 1 ≤ t → ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite →
        ¬ (B + B + ({t} : Set ℕ) ⊆ A)}) = 1 / 2 := by
  let S₀ : Set (Set ℕ) := {A : Set ℕ | A ⊆ posNatSet ∧
    ∀ (t : ℕ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite → ¬ (B + B + ({t} : Set ℕ) ⊆ A)}
  let S₁ : Set (Set ℕ) := {A : Set ℕ | A ⊆ posNatSet ∧
    ∀ t : ℕ, 1 ≤ t → ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite →
      ¬ (B + B + ({t} : Set ℕ) ⊆ A)}
  have hsub : S₀ ⊆ S₁ := fun A hA ↦ ⟨hA.1, fun t _ B hB_pos hB_inf ↦ hA.2 t B hB_pos hB_inf⟩
  have hupper : ∀ A ∈ S₁, lowerBanachDensityNat A ≤ 1 / 2 := by
    intro A hA
    by_contra hgt
    push Not at hgt
    obtain ⟨B, hB_pos, hB_inf, t, ht, hsum⟩ :=
      exists_sumset_pos_shift_of_one_half_lt_lowerBanachDensityNat hgt
    exact hA.2 t ht B hB_pos hB_inf hsum
  have hbdd₁ : BddAbove (lowerBanachDensityNat '' S₁) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact hupper A hA
  have hne₀ : (lowerBanachDensityNat '' S₀).Nonempty := by
    refine Set.Nonempty.image lowerBanachDensityNat ⟨∅, Set.empty_subset _, ?_⟩
    intro t B _ hB hsub_empty
    obtain ⟨b, hb⟩ := hB.nonempty
    exact Set.notMem_empty (b + b + t)
      (hsub_empty (Set.add_mem_add (Set.add_mem_add hb hb) (Set.mem_singleton t)))
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne₀.mono (Set.image_mono hsub)) ?_
    rintro _ ⟨A, hA, rfl⟩
    exact hupper A hA
  · rw [← sSup_lowerBanachDensityNat_no_sumset_nonneg_shift]
    exact csSup_le_csSup hbdd₁ hne₀ (Set.image_mono hsub)

/-- **Exact lower Banach density threshold `3 / 4` for unshifted unrestricted sumsets**:
`\sup \{lowerBanachDensityNat A | A ⊆ posNatSet, ∀ infinite B ⊆ posNatSet, B + B ⊈ A\} = 3 / 4`. -/
theorem sSup_lowerBanachDensityNat_no_sumset :
    sSup (lowerBanachDensityNat '' {A : Set ℕ | A ⊆ posNatSet ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A)}) = 3 / 4 := by
  let S : Set (Set ℕ) := {A : Set ℕ | A ⊆ posNatSet ∧
    ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A)}
  have hne : (lowerBanachDensityNat '' S).Nonempty := by
    refine Set.Nonempty.image lowerBanachDensityNat ⟨∅, Set.empty_subset _, ?_⟩
    intro B _ hB hsub
    obtain ⟨b, hb⟩ := hB.nonempty
    exact Set.notMem_empty (b + b) (hsub (Set.add_mem_add hb hb))
  have hupper : ∀ A ∈ S, lowerBanachDensityNat A ≤ 3 / 4 := by
    intro A hA
    by_contra hgt
    push Not at hgt
    obtain ⟨B, hB_pos, hB_inf, hsum⟩ :=
      exists_sumset_of_three_quarters_lt_lowerBanachDensityNat hgt
    exact hA.2 B hB_pos hB_inf hsum
  have hbdd : BddAbove (lowerBanachDensityNat '' S) := by
    refine ⟨3 / 4, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact hupper A hA
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨A, hA, rfl⟩
    exact hupper A hA
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min ε (1 / 8) / 2
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hδ' : δ < 1 / 4 := by dsimp only [δ]; linarith [min_le_right ε (1 / 8)]
    let A : Set ℕ := krSetA (Real.sqrt 2) (1 / (2 * Real.log 2)) δ
    have hA_mem : A ∈ S := ⟨krSetA_subset_posNatSet _ _ _,
      fun _ _ hB ↦ thm_kr_main_c (Real.sqrt 2) kr_kappa_spec hδ hB⟩
    obtain ⟨_, _, _, _, hdA, _⟩ := thm_kr_main_a irrational_sqrt_two kr_kappa_pos hδ hδ'
    have hle_sup : lowerBanachDensityNat A ≤ sSup (lowerBanachDensityNat '' S) :=
      le_csSup hbdd ⟨A, hA_mem, rfl⟩
    have hδ_le : δ ≤ ε := by dsimp only [δ]; linarith [min_le_left ε (1 / 8)]
    change (3 : ℝ) / 4 ≤ sSup (lowerBanachDensityNat '' S) + ε
    dsimp only [A] at hle_sup
    rw [hdA] at hle_sup
    linarith

/-- **Complete Resolution of Question 5.2 and Exact Lower Banach Density Thresholds**:
both parts of Question 5.2 of Kousek and Radić (2025) have negative answers, the supremum of
`lowerBanachDensityNat A` over `A ⊆ posNatSet` avoiding `B + B + {t}` equals `1 / 2` both for
`t ≥ 0` and for `t ≥ 1`, and the supremum of `lowerBanachDensityNat A` over `A ⊆ posNatSet`
avoiding `B + B` equals `3 / 4`. -/
theorem cor_kr_main :
    ((∃ A : Set ℕ, A ⊆ posNatSet ∧ (1 : ℝ) / 3 < lowerBanachDensityNat A ∧
        ∀ (t : ℕ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite → ¬ (B + B + ({t} : Set ℕ) ⊆ A)) ∧
      (∃ A : Set ℕ, A ⊆ posNatSet ∧ (2 : ℝ) / 3 < lowerBanachDensityNat A ∧
        ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A))) ∧
    sSup (lowerBanachDensityNat '' {A : Set ℕ | A ⊆ posNatSet ∧
      ∀ (t : ℕ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite →
        ¬ (B + B + ({t} : Set ℕ) ⊆ A)}) = 1 / 2 ∧
    sSup (lowerBanachDensityNat '' {A : Set ℕ | A ⊆ posNatSet ∧
      ∀ t : ℕ, 1 ≤ t → ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite →
        ¬ (B + B + ({t} : Set ℕ) ⊆ A)}) = 1 / 2 ∧
    sSup (lowerBanachDensityNat '' {A : Set ℕ | A ⊆ posNatSet ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ (B + B ⊆ A)}) = 3 / 4 :=
  ⟨question_5_2_negative, sSup_lowerBanachDensityNat_no_sumset_nonneg_shift,
    sSup_lowerBanachDensityNat_no_sumset_pos_shift, sSup_lowerBanachDensityNat_no_sumset⟩

end ExactThresholdsAndQuestion52

end Papers.arxiv_2610_39637
