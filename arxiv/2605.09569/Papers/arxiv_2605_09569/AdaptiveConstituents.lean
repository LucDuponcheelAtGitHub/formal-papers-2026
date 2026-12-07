module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_09569.Model
public import Papers.arxiv_2605_09569.TruncatedChiSq
public import Papers.arxiv_2605_09569.UpperBoundTests

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic Sparsity Grids, Subset Error Bounds, and Adaptive Constituent Tests

Develops the dyadic sparsity grid `dyadicGrid`, lower and upper dyadic covering lemmas, finite
maxima of binary tests `finsetMaxTest`, subset-compatible Type II error bounds (`s₁' ≤ s₁`), and
the adaptive Bonferroni linear and adaptive truncated $\chi^2$ constituent lemmas of Appendix B.6.1
and B.6.2 (`arXiv:2605.09569v2`) under standard Lean axioms.

## Main declarations

* Dyadic grid & covering: `dyadicGrid`, `exists_mem_dyadicGrid_le`, `exists_mem_dyadicGrid_ge`,
  `exists_mem_dyadicGrid_ge_of_two_mul_le`, `choose_mono_left_of_two_mul_le`, `le_choose_of_lt`.
* Finite test maxima & subset Type II bounds: `finsetMaxTest`, `isBinaryTest_finsetMaxTest`,
  `prob_finsetMaxTest_null_le`, `prob_finsetMaxTest_alt_le`, `prob_maxLinTest₁_alt_le_of_subset`,
  `prob_maxTruncChiSqTest₁_alt_le_of_subset`, `prob_maxTruncChiSqTest₁_ge_alt_le_of_subset`.
* Adaptive Bonferroni linear test (`\ref{lem_ub_ada_maxlinear}`): `adaMaxLinCutoff`,
  `adaMaxLinTest₁`, `adaMaxLinTest₂`, `prob_adaMaxLinTest₁_null_le`, `lem_ub_ada_maxlinear`,
  `lem_ub_ada_maxlinear₂`.
* Adaptive truncated $\chi^2$ test (`\ref{lem_ub_ada_linear}`): `adaTruncChiSqGridLiteral`,
  `adaTruncChiSqTest₁Literal`, `lem_ub_ada_linear_literal_S2_counterexample`,
  `adaTruncChiSqGrid`, `adaTruncChiSqTest₁`, `adaTruncChiSqTest₂`,
  `prob_adaTruncChiSqTest₁_null_le`, `lem_ub_ada_linear`, `lem_ub_ada_linear₂`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 3.1 (`\Omega`) and
Appendix B.6.1–B.6.2.

## Formalization Notes

In Appendix B.6.2 (`\label{lem_ub_ada_linear}`, lines 2139–2144 of `arXiv:2605.09569v2`), the
statement writes $S_2 = \{s_2 : c s_2^2 \le d_2,\ s_2 \ge 3\}$ and $C = (\log(1+c))^{-1}$, whereas
line 2171 of its proof sums over $\{1, 2\} \subseteq S_2$ and Lemmas 14, 15, and 17 use
$C = (\log(1+c))^{-1} \lor 2$. At $d_1 = d_2 = 8$, $s_1 = 1$, $s_2^* = 3$, $c = 8/9$, and
$\alpha = 1/2$, the filtered dyadic grid under $s_2 \ge 3$ is empty, so the literal test has risk
$1 > \alpha$ (`lem_ub_ada_linear_literal_S2_counterexample`). Replacing the grid filter by
$1 \le s_2$ and setting $C = \max ((\log(1+c))^{-1}) 2$ yields the sharp repaired bound
(`lem_ub_ada_linear`).
-/

public section

namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

/-! ### 1. Dyadic Sparsity Grid and Covering Lemmas -/
section DyadicGrid

/-- One-dimensional dyadic sparsity grid $\Omega(d) = \{\lfloor d / 2^m \rfloor :
0 \le m \le \lfloor \log_2 d \rfloor\}$. -/
def dyadicGrid (d : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 d + 1)).image (fun m ↦ d / 2 ^ m)

lemma dyadicGrid_def (d : ℕ) :
    dyadicGrid d = (Finset.range (Nat.log 2 d + 1)).image (fun m ↦ d / 2 ^ m) := (rfl)

@[simp, grind =] lemma mem_dyadicGrid_iff {d s : ℕ} :
    s ∈ dyadicGrid d ↔ ∃ m ≤ Nat.log 2 d, d / 2 ^ m = s := by
  simp only [dyadicGrid_def, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

lemma dyadicGrid_nonempty (d : ℕ) : (dyadicGrid d).Nonempty :=
  ⟨d, mem_dyadicGrid_iff.mpr ⟨0, Nat.zero_le _, by simp⟩⟩

lemma card_dyadicGrid_le (d : ℕ) : (dyadicGrid d).card ≤ Nat.log 2 d + 1 := by
  rw [dyadicGrid_def]; exact Finset.card_image_le.trans (by simp)

lemma self_mem_dyadicGrid (d : ℕ) : d ∈ dyadicGrid d :=
  mem_dyadicGrid_iff.mpr ⟨0, Nat.zero_le _, by simp⟩

private lemma div_two_pow_log_eq_one {d : ℕ} (hd : 1 ≤ d) : d / 2 ^ Nat.log 2 d = 1 := by
  have hlo : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hhi : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hp : 0 < 2 ^ Nat.log 2 d := Nat.pos_of_ne_zero (by positivity)
  have h1 : 1 ≤ d / 2 ^ Nat.log 2 d := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have h2 : d / 2 ^ Nat.log 2 d < 2 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ, mul_comm] using hhi)
  omega

lemma one_mem_dyadicGrid {d : ℕ} (hd : 1 ≤ d) : 1 ∈ dyadicGrid d :=
  mem_dyadicGrid_iff.mpr ⟨Nat.log 2 d, le_rfl, div_two_pow_log_eq_one hd⟩

lemma pos_of_mem_dyadicGrid {d s : ℕ} (hd : 1 ≤ d) (hs : s ∈ dyadicGrid d) : 1 ≤ s := by
  obtain ⟨m, hm, rfl⟩ := mem_dyadicGrid_iff.mp hs
  have hpow : 2 ^ m ≤ 2 ^ Nat.log 2 d := Nat.pow_le_pow_right (by norm_num) hm
  have hlo : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)

lemma le_of_mem_dyadicGrid {d s : ℕ} (hs : s ∈ dyadicGrid d) : s ≤ d := by
  obtain ⟨m, -, rfl⟩ := mem_dyadicGrid_iff.mp hs
  exact Nat.div_le_self d (2 ^ m)

/-- Binomial coefficients $\binom{d}{s}$ are nondecreasing in $s$ on $s \le s' \le \lfloor d/2
\rfloor$. -/
theorem choose_mono_left_of_two_mul_le {d s s' : ℕ} (hss' : s ≤ s') (h2 : 2 * s' ≤ d) :
    d.choose s ≤ d.choose s' := by
  induction hss' with
  | refl => exact le_rfl
  | @step k hsk ih =>
    refine (ih (by omega)).trans ?_
    have hmul : d.choose (k + 1) * (k + 1) = d.choose k * (d - k) :=
      Nat.choose_succ_right_eq d k
    have hle : d.choose k * (k + 1) ≤ d.choose (k + 1) * (k + 1) := by
      rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hle (by omega)

/-- For every interior sparsity $1 \le s < d$, $d \le \binom{d}{s}$. -/
theorem le_choose_of_lt {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s < d) : d ≤ d.choose s := by
  rcases le_or_gt (2 * s) d with h2 | h2
  · simpa using choose_mono_left_of_two_mul_le hs1 h2
  · have hsymm : d.choose s = d.choose (d - s) := (Nat.choose_symm (by omega)).symm
    rw [hsymm]
    simpa using choose_mono_left_of_two_mul_le (s := 1) (s' := d - s) (by omega) (by omega)

/-- **Lower dyadic covering** ($s^-$): every $1 \le s \le d$ dominates a dyadic point
$s' \in \Omega(d)$ with $1 \le s' \le s \le 2 s'$. -/
theorem exists_mem_dyadicGrid_le {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    ∃ s' ∈ dyadicGrid d, 1 ≤ s' ∧ s' ≤ s ∧ s ≤ 2 * s' := by
  classical
  have hd : 1 ≤ d := hs1.trans hsd
  have hex : ∃ m, m ≤ Nat.log 2 d ∧ d / 2 ^ m ≤ s :=
    ⟨Nat.log 2 d, le_rfl, (div_two_pow_log_eq_one hd).trans_le hs1⟩
  let m := Nat.find hex
  obtain ⟨hm_le, hm_s⟩ : m ≤ Nat.log 2 d ∧ d / 2 ^ m ≤ s := Nat.find_spec hex
  have hmem : d / 2 ^ m ∈ dyadicGrid d := mem_dyadicGrid_iff.mpr ⟨m, hm_le, rfl⟩
  refine ⟨d / 2 ^ m, hmem, pos_of_mem_dyadicGrid hd hmem, hm_s, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmp
  · rw [hm0, pow_zero, Nat.div_one]; omega
  · have hmin := Nat.find_min hex (show m - 1 < Nat.find hex from Nat.sub_lt hmp zero_lt_one)
    have hgt : s < d / 2 ^ (m - 1) := not_le.mp fun h ↦ hmin ⟨by omega, h⟩
    have hdiv : d / 2 ^ m = (d / 2 ^ (m - 1)) / 2 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

/-- **Upper dyadic covering** ($s^+$): every $1 \le s \le d$ is dominated by a dyadic point
$s' \in \Omega(d)$ with $s \le s' \le d$ and $s' \le 2 s$. -/
theorem exists_mem_dyadicGrid_ge {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    ∃ s' ∈ dyadicGrid d, s ≤ s' ∧ s' ≤ d ∧ s' ≤ 2 * s := by
  classical
  have hd : 1 ≤ d := hs1.trans hsd
  let L := Nat.log 2 d
  have hex : ∃ k, k ≤ L ∧ s ≤ d / 2 ^ (L - k) := ⟨L, le_rfl, by simpa [L] using hsd⟩
  let k := Nat.find hex
  obtain ⟨hk_le, hk_s⟩ : k ≤ L ∧ s ≤ d / 2 ^ (L - k) := Nat.find_spec hex
  let m := L - k
  have hm_le : m ≤ L := Nat.sub_le L k
  have hmem : d / 2 ^ m ∈ dyadicGrid d := mem_dyadicGrid_iff.mpr ⟨m, hm_le, rfl⟩
  refine ⟨d / 2 ^ m, hmem, hk_s, le_of_mem_dyadicGrid hmem, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkp
  · have hmL : m = L := by dsimp [m]; rw [hk0, Nat.sub_zero]
    rw [hmL, div_two_pow_log_eq_one hd]; omega
  · have hmin := Nat.find_min hex (show k - 1 < Nat.find hex from Nat.sub_lt hkp zero_lt_one)
    have hlt : d / 2 ^ (L - (k - 1)) < s := not_le.mp fun h ↦ hmin ⟨by omega, h⟩
    have hdiv : d / 2 ^ (L - (k - 1)) = (d / 2 ^ m) / 2 := by
      rw [show L - (k - 1) = m + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

/-- When $1 \le s$ and $2 s \le d$, the upper dyadic witness $s^+ \in \Omega(d)$ also satisfies
$2 s^+ \le d$ and $\binom{d}{s} \le \binom{d}{s^+}$. -/
theorem exists_mem_dyadicGrid_ge_of_two_mul_le {d s : ℕ} (hs1 : 1 ≤ s) (h2 : 2 * s ≤ d) :
    ∃ s' ∈ dyadicGrid d, s ≤ s' ∧ 2 * s' ≤ d ∧ s' ≤ 2 * s ∧ d.choose s ≤ d.choose s' := by
  classical
  have hsd : s ≤ d := by omega
  let L := Nat.log 2 d
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hex : ∃ k, k ≤ L ∧ s ≤ d / 2 ^ (L - k) := ⟨L, le_rfl, by simpa [L] using hsd⟩
  let k := Nat.find hex
  obtain ⟨hk_le, hk_s⟩ : k ≤ L ∧ s ≤ d / 2 ^ (L - k) := Nat.find_spec hex
  have hk_lt_L : k ≤ L - 1 := by
    have hspec1 : L - 1 ≤ L ∧ s ≤ d / 2 ^ (L - (L - 1)) :=
      ⟨by omega, by rw [show L - (L - 1) = 1 by omega, pow_one]; omega⟩
    exact Nat.find_min' hex hspec1
  let m := L - k
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ L := Nat.sub_le L k
  have hmem : d / 2 ^ m ∈ dyadicGrid d := mem_dyadicGrid_iff.mpr ⟨m, hm_le, rfl⟩
  have h2s' : 2 * (d / 2 ^ m) ≤ d := by
    have hpow : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    have hle : d / 2 ^ m ≤ d / 2 := Nat.div_le_div_left hpow (by norm_num)
    omega
  have hub : d / 2 ^ m ≤ 2 * s := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · have hmL : m = L := by dsimp [m]; rw [hk0, Nat.sub_zero]
      rw [hmL, div_two_pow_log_eq_one (by omega)]; omega
    · have hmin := Nat.find_min hex (show k - 1 < Nat.find hex from Nat.sub_lt hkp zero_lt_one)
      have hlt : d / 2 ^ (L - (k - 1)) < s := not_le.mp fun h ↦ hmin ⟨by omega, h⟩
      have hdiv : d / 2 ^ (L - (k - 1)) = (d / 2 ^ m) / 2 := by
        rw [show L - (k - 1) = m + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
      omega
  exact ⟨d / 2 ^ m, hmem, hk_s, h2s', hub, choose_mono_left_of_two_mul_le hk_s h2s'⟩

end DyadicGrid

/-! ### 2. Finite Maximum of Binary Tests -/
section FinsetMaxTest

private lemma measurable_finset_sup'_local {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable fun x ↦ s.sup' hs (fun b ↦ f b x) := by
  classical revert hs hf
  induction s using Finset.cons_induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    intro hs hf; rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact (funext fun x ↦ by simp : (fun x ↦ (Finset.cons a ∅ ha).sup' hs (f · x)) = f a) ▸
        hf a (Finset.mem_cons_self a _)
    · exact (funext fun x ↦ by rw [Finset.sup'_cons hs'] :
        (fun x ↦ (Finset.cons a s ha).sup' hs (f · x)) =
          fun x ↦ max (f a x) (s.sup' hs' (f · x))) ▸
        (hf a (Finset.mem_cons_self a _)).max (ih hs' fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Pointwise maximum $\max_{k \in I} F_k(Y)$ of a finite family of binary tests, defaulting to
the constant-$0$ non-rejecting test when $I = \emptyset$. -/
noncomputable def finsetMaxTest {ι : Type*} {d₁ d₂ : ℕ} (I : Finset ι)
    (F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  if h : I.Nonempty then fun Y ↦ I.sup' h (fun k ↦ F k Y) else 0

lemma finsetMaxTest_def {ι : Type*} {d₁ d₂ : ℕ} (I : Finset ι)
    (F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) :
    finsetMaxTest I F = if h : I.Nonempty then fun Y ↦ I.sup' h (fun k ↦ F k Y) else 0 := (rfl)

@[simp] lemma finsetMaxTest_empty {ι : Type*} {d₁ d₂ : ℕ}
    (F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) : finsetMaxTest (∅ : Finset ι) F = 0 := by
  simp [finsetMaxTest_def]

lemma finsetMaxTest_comp_transpose {ι : Type*} {d₁ d₂ : ℕ} (I : Finset ι)
    (F : ι → Matrix (Fin d₂) (Fin d₁) ℝ → ℝ) :
    finsetMaxTest I (fun k (Y : Matrix (Fin d₁) (Fin d₂) ℝ) ↦ F k Yᵀ) =
      fun Y ↦ finsetMaxTest I F Yᵀ := by
  ext Y; simp only [finsetMaxTest_def]; split_ifs <;> rfl

lemma isBinaryTest_finsetMaxTest {ι : Type*} {d₁ d₂ : ℕ} (I : Finset ι)
    (F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) (hF : ∀ k ∈ I, IsBinaryTest (F k)) :
    IsBinaryTest (finsetMaxTest I F) := by
  rw [finsetMaxTest_def]
  split_ifs with hne
  · refine isBinaryTest_iff.mpr ⟨measurable_finset_sup'_local I hne F fun k hk ↦
      (hF k hk).measurable, fun Y ↦ ?_⟩
    by_cases hex : ∃ k ∈ I, F k Y = 1
    · obtain ⟨k₀, hk₀, h1⟩ := hex
      refine Or.inr (le_antisymm (Finset.sup'_le hne _ fun k hk ↦ ?_) ?_)
      · rcases (isBinaryTest_iff.mp (hF k hk)).2 Y with h0 | h1' <;> linarith
      · exact h1 ▸ Finset.le_sup' (fun k ↦ F k Y) hk₀
    · push Not at hex
      refine Or.inl (le_antisymm (Finset.sup'_le hne _ fun k hk ↦ ?_) ?_)
      · rcases (isBinaryTest_iff.mp (hF k hk)).2 Y with h0 | h1'
        · exact h0.le
        · exact absurd h1' (hex k hk)
      · obtain ⟨k₀, hk₀⟩ := hne
        rcases (isBinaryTest_iff.mp (hF k₀ hk₀)).2 Y with h0 | h1'
        · exact h0 ▸ Finset.le_sup' (fun k ↦ F k Y) hk₀
        · exact absurd h1' (hex k₀ hk₀)
  · exact isBinaryTest_const_zero

lemma measurable_finsetMaxTest {ι : Type*} {d₁ d₂ : ℕ} (I : Finset ι)
    (F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) (hF : ∀ k ∈ I, Measurable (F k)) :
    Measurable (finsetMaxTest I F) := by
  rw [finsetMaxTest_def]; split_ifs with hne
  exacts [measurable_finset_sup'_local I hne F hF, measurable_const]

lemma finsetMaxTest_eq_one_iff {ι : Type*} {d₁ d₂ : ℕ} {I : Finset ι}
    {F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (hF : ∀ k ∈ I, IsBinaryTest (F k))
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    finsetMaxTest I F Y = 1 ↔ ∃ k ∈ I, F k Y = 1 := by
  rw [finsetMaxTest_def]
  split_ifs with hne
  · constructor
    · intro hsup
      by_contra hex; push Not at hex
      have hle : I.sup' hne (fun k ↦ F k Y) ≤ 0 := Finset.sup'_le hne _ fun k hk ↦ by
        rcases (isBinaryTest_iff.mp (hF k hk)).2 Y with h0 | h1
        · exact h0.le
        · exact absurd h1 (hex k hk)
      linarith
    · rintro ⟨k₀, hk₀, h1⟩
      refine le_antisymm (Finset.sup'_le hne _ fun k hk ↦ ?_) (h1 ▸ Finset.le_sup' (F · Y) hk₀)
      rcases (isBinaryTest_iff.mp (hF k hk)).2 Y with h0 | h1' <;> linarith
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.notMem_empty, false_and,
      exists_false, Pi.zero_apply, zero_ne_one]

lemma finsetMaxTest_eq_zero_iff {ι : Type*} {d₁ d₂ : ℕ} {I : Finset ι}
    {F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (hF : ∀ k ∈ I, IsBinaryTest (F k))
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    finsetMaxTest I F Y = 0 ↔ ∀ k ∈ I, F k Y = 0 := by
  rcases (isBinaryTest_iff.mp (isBinaryTest_finsetMaxTest I F hF)).2 Y with h0 | h1
  · simp only [h0, true_iff]
    intro k hk; rcases (isBinaryTest_iff.mp (hF k hk)).2 Y with hk0 | hk1
    · exact hk0
    · have := (finsetMaxTest_eq_one_iff hF Y).mpr ⟨k, hk, hk1⟩; linarith
  · simp only [h1, one_ne_zero, false_iff, not_forall]
    obtain ⟨k, hk, hk1⟩ := (finsetMaxTest_eq_one_iff hF Y).mp h1
    exact ⟨k, hk, by linarith⟩

/-- Union bound on the null Type I error of `finsetMaxTest`. -/
theorem prob_finsetMaxTest_null_le {ι : Type*} {d₁ d₂ : ℕ} (I : Finset ι)
    (F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) (hF : ∀ k ∈ I, IsBinaryTest (F k)) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | finsetMaxTest I F Y = 1} ≤
      ∑ k ∈ I, (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | F k Y = 1} := by
  have heq : {Y | finsetMaxTest I F Y = 1} = ⋃ k ∈ I, {Y | F k Y = 1} := by
    ext Y; simp [finsetMaxTest_eq_one_iff hF]
  rw [heq]; exact measureReal_biUnion_finset_le I _

/-- Monotonicity bound on the alternative Type II error of `finsetMaxTest` at any grid member
`k₀ ∈ I`. -/
theorem prob_finsetMaxTest_alt_le {ι : Type*} {d₁ d₂ : ℕ} {I : Finset ι}
    {F : ι → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (hF : ∀ k ∈ I, IsBinaryTest (F k))
    {k₀ : ι} (hk₀ : k₀ ∈ I) (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (obsLaw X).real {Y | finsetMaxTest I F Y = 0} ≤ (obsLaw X).real {Y | F k₀ Y = 0} :=
  measureReal_mono fun Y hY ↦ (finsetMaxTest_eq_zero_iff hF Y).mp hY k₀ hk₀

end FinsetMaxTest

/-! ### 3. Subset-Compatible Type II Error Bounds (`s₁' ≤ s₁`) -/
section SubsetErrorBounds

private lemma prob_le_le_inv_sq_of_hasLaw_local {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {m h : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (hm : h < m) :
    P.real {ω | Z ω ≤ h} ≤ 1 / (m - h) ^ 2 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmean : P[Z] = m := by rw [hZ.integral_eq, integral_id_gaussianReal]
  have hvar : Var[Z; P] = 1 := by rw [hZ.variance_eq, variance_id_gaussianReal]; simp
  have hsub : {ω | Z ω ≤ h} ⊆ {ω | m - h ≤ |Z ω - P[Z]|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hmean, abs_sub_comm]
    exact (by linarith : m - h ≤ m - Z ω).trans (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq (hZ.memLp (memLp_id_gaussianReal 2)) (sub_pos.mpr hm)
  rw [hvar] at hcheb
  exact (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb)

private lemma entry_nonneg_local {d₁ d₂ : ℕ} {S₁ : Finset (Fin d₁)} {S₂ : Finset (Fin d₂)}
    {μ : ℝ} (hμ : 0 ≤ μ) {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hX : X ∈ submatrixClassOn S₁ S₂ μ)
    (i : Fin d₁) (j : Fin d₂) : 0 ≤ X i j := by
  rw [mem_submatrixClassOn_iff] at hX; by_cases hij : i ∈ S₁ ∧ j ∈ S₂
  exacts [hμ.trans (hX.1 i hij.1 j hij.2), (hX.2 i j hij).symm.le]

/-- Subset-compatible Type II error bound for `maxLinTest₁ s₁' h` when `1 ≤ s₁' ≤ s₁ ≤ d₁`. -/
theorem prob_maxLinTest₁_alt_le_of_subset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁' : 1 ≤ s₁') (hsub_s : s₁' ≤ s₁) (_hd₁ : s₁ ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hh : h < μ * ((s₁' : ℝ) * s₂) / √((s₁' : ℝ) * d₂)) :
    (obsLaw X).real {Y | maxLinTest₁ s₁' h Y = 0} ≤
      1 / (μ * ((s₁' : ℝ) * s₂) / √((s₁' : ℝ) * d₂) - h) ^ 2 := by
  rw [mem_submatrixClass_iff] at hX; obtain ⟨S₁, S₂, hS₁, hS₂, hOn⟩ := hX
  obtain ⟨J₁, hJS, hJ₁⟩ := Finset.exists_subset_card_eq (hS₁ ▸ hsub_s)
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (hJ₁ ▸ hs₁')
  have hOn' := hOn; rw [mem_submatrixClassOn_iff] at hOn
  have hsum : (s₁' : ℝ) * s₂ * μ ≤ ∑ i ∈ J₁, ∑ j : Fin d₂, X i j := by
    calc (s₁' : ℝ) * s₂ * μ = ∑ _i ∈ J₁, ∑ _j ∈ S₂, μ := by
          simp [Finset.sum_const, nsmul_eq_mul, hJ₁, hS₂]; ring
      _ ≤ ∑ i ∈ J₁, ∑ j ∈ S₂, X i j :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hOn.1 i (hJS hi) j hj
      _ ≤ ∑ i ∈ J₁, ∑ j : Fin d₂, X i j := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₂)
            fun j _ _ ↦ entry_nonneg_local hμ.le hOn' i j
  have hm : μ * ((s₁' : ℝ) * s₂) / √((s₁' : ℝ) * d₂) ≤ submatrixLinearStat J₁ X := by
    rw [submatrixLinearStat_apply, hJ₁]
    calc μ * ((s₁' : ℝ) * s₂) / √((s₁' : ℝ) * d₂)
        = (√((s₁' : ℝ) * d₂))⁻¹ * ((s₁' : ℝ) * s₂ * μ) := by ring
      _ ≤ (√((s₁' : ℝ) * d₂))⁻¹ * ∑ i ∈ J₁, ∑ j, X i j := by gcongr
  have hev : {Y : Matrix (Fin d₁) (Fin d₂) ℝ | maxLinTest₁ s₁' h Y = 0} ⊆
      {Y | submatrixLinearStat J₁ Y ≤ h} := fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, maxLinTest₁_eq_zero_iff] at hY ⊢
    exact (submatrixLinearStat_le_maxLinStat₁ hJ₁ Y).trans hY
  exact (measureReal_mono hev).trans ((prob_le_le_inv_sq_of_hasLaw_local
    (hasLaw_submatrixLinearStat X hJ₁_ne (hs₂.trans hd₂)) (hh.trans_le hm)).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos (sub_pos.mpr hh)) (by gcongr)))

/-- Subset-compatible `1 / h ^ 2` Type II bound for `maxLinTest₁ s₁' h` (`1 ≤ s₁' ≤ s₁ ≤ d₁`). -/
theorem prob_maxLinTest₁_alt_le_inv_sq_of_subset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁' : 1 ≤ s₁') (hsub_s : s₁' ≤ s₁) (hd₁ : s₁ ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hh_pos : 0 < h) (hh : 2 * h ≤ μ * ((s₁' : ℝ) * s₂) / √((s₁' : ℝ) * d₂)) :
    (obsLaw X).real {Y | maxLinTest₁ s₁' h Y = 0} ≤ 1 / h ^ 2 :=
  (prob_maxLinTest₁_alt_le_of_subset hs₁' hsub_s hd₁ hs₂ hd₂ hμ hX (by linarith)).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos hh_pos) (by nlinarith))

/-- Subset-compatible Type II error bound for `maxTruncChiSqTest₁ s₁' τ h` (`1 ≤ s₁' ≤ s₁ ≤ d₁`).
-/
theorem prob_maxTruncChiSqTest₁_alt_le_of_subset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁' : 1 ≤ s₁') (hsub_s : s₁' ≤ s₁) (_hd₁ : s₁ ≤ d₁)
    (hs₂ : 1 ≤ s₂) (_hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hτ : 1 ≤ τ)
    (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ) (hm_τ : 3 * τ ≤ μ * √(s₁' : ℝ))
    (hh : 2 * h ≤ (s₁' : ℝ) * s₂ * μ ^ 2 / 2) :
    (obsLaw X).real {Y | maxTruncChiSqTest₁ s₁' τ h Y = 0} ≤
      576 / ((s₁' : ℝ) * s₂ * μ ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₁' : ℝ) * s₂ * μ ^ 2) ^ 2 := by
  rw [mem_submatrixClass_iff] at hX; obtain ⟨S₁, S₂, hS₁, hS₂, hOn⟩ := hX
  obtain ⟨J₁, hJS, hJ₁⟩ := Finset.exists_subset_card_eq (hS₁ ▸ hsub_s)
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (hJ₁ ▸ hs₁')
  have hs₁'p : (0 : ℝ) < s₁' := Nat.cast_pos.mpr hs₁'
  rw [mem_submatrixClassOn_iff] at hOn
  let m : Fin d₂ → ℝ := fun j ↦ submatrixColMean J₁ j X
  let q : ℝ := μ * √(s₁' : ℝ)
  have hZ : ∀ j, HasLaw (fun Y ↦ submatrixColMean J₁ j Y) (gaussianReal (m j) 1) (obsLaw X) :=
    fun j ↦ hasLaw_submatrixColMean X hJ₁_ne j
  have hmq : ∀ j ∈ S₂, q ≤ m j := fun j hj ↦ by
    dsimp [m, q]; rw [submatrixColMean_apply, hJ₁]
    have hsum : (s₁' : ℝ) * μ ≤ ∑ i ∈ J₁, X i j :=
      (by simp [Finset.sum_const, nsmul_eq_mul, hJ₁] : (s₁' : ℝ) * μ = ∑ _i ∈ J₁, μ).trans_le
        (Finset.sum_le_sum fun i hi ↦ hOn.1 i (hJS hi) j hj)
    calc μ * √(s₁' : ℝ) = (√(s₁' : ℝ))⁻¹ * ((s₁' : ℝ) * μ) := by
          rw [inv_mul_eq_div, eq_div_iff (Real.sqrt_ne_zero'.mpr hs₁'p)]
          nlinarith [Real.sq_sqrt hs₁'p.le]
      _ ≤ (√(s₁' : ℝ))⁻¹ * ∑ i ∈ J₁, X i j := by gcongr
  have hmτ : ∀ j ∈ S₂, 3 * τ ≤ |m j| := fun j hj ↦ (hm_τ.trans (hmq j hj)).trans (le_abs_self _)
  have hm0 : ∀ j ∉ S₂, m j = 0 := fun j hj ↦ by
    dsimp [m]; rw [submatrixColMean_apply, Finset.sum_eq_zero fun i _ ↦ hOn.2 i j fun h ↦ hj h.2,
      mul_zero]
  let T : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
    fun Y ↦ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y)
  let A : ℝ := ∑ j ∈ S₂, m j ^ 2
  let A₀ : ℝ := (s₁' : ℝ) * s₂ * μ ^ 2
  have hA₀_eq : A₀ = (s₂ : ℝ) * q ^ 2 := by
    dsimp [A₀, q]; rw [mul_pow, Real.sq_sqrt hs₁'p.le]; ring
  have hA₀p : 0 < A₀ := by dsimp [A₀]; positivity
  have hA₀A : A₀ ≤ A := (by simp [hA₀_eq, hS₂] : A₀ = ∑ _j ∈ S₂, q ^ 2).trans_le
    (Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (by positivity) (hmq j hj) 2)
  have hAp : 0 < A := hA₀p.trans_le hA₀A
  have hE : A / 2 ≤ (obsLaw X)[T] := lgs_lemma6 hZ hτ S₂ hmτ hm0
  have hE_half : 0 < (obsLaw X)[T] / 2 := by linarith
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  have hV : variance T (obsLaw X) ≤ 36 * A + 36 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) := by
    have h7 := lgs_lemma7 (iIndepFun_submatrixColMean X J₁) hZ hτ S₂ hmτ hm0
    have : (d₂ : ℝ) - S₂.card ≤ d₂ := by linarith [show (0 : ℝ) ≤ S₂.card by positivity]
    have : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by positivity
    nlinarith
  have hev : {Y : Matrix (Fin d₁) (Fin d₂) ℝ | maxTruncChiSqTest₁ s₁' τ h Y = 0} ⊆
      {Y | (obsLaw X)[T] / 2 ≤ |T Y - (obsLaw X)[T]|} := fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, maxTruncChiSqTest₁_eq_zero_iff] at hY ⊢
    have hTY : T Y ≤ h := (sum_truncSqTerm_le_maxTruncChiSqStat₁ hJ₁ τ Y).trans hY
    rw [abs_sub_comm]
    exact (by linarith : (obsLaw X)[T] / 2 ≤ (obsLaw X)[T] - h).trans
      ((by linarith : (obsLaw X)[T] - h ≤ (obsLaw X)[T] - T Y).trans (le_abs_self _))
  have hT_mem : MemLp T 2 (obsLaw X) :=
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_truncSqTerm (hZ j) τ
  have hch := ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq hT_mem hE_half)
  refine (measureReal_mono hev).trans (hch.trans ?_)
  have : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) := by positivity
  calc variance T (obsLaw X) / ((obsLaw X)[T] / 2) ^ 2
      ≤ (36 * A + 36 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ)) / (A ^ 2 / 16) :=
        div_le_div₀ (by positivity) hV (by positivity) (by nlinarith)
    _ = 576 / A + 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / A ^ 2 := by
        field_simp [hAp.ne']; ring
    _ ≤ 576 / A₀ + 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / A₀ ^ 2 := by gcongr

/-- Subset-compatible Type II error bound for `maxTruncChiSqTest₁Ge s₁' τ h` (`1 ≤ s₁' ≤ s₁ ≤ d₁`).
-/
theorem prob_maxTruncChiSqTest₁_ge_alt_le_of_subset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁' : 1 ≤ s₁') (hsub_s : s₁' ≤ s₁) (hd₁ : s₁ ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hτ : 1 ≤ τ)
    (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ) (hm_τ : 3 * τ ≤ μ * √(s₁' : ℝ))
    (hh : 2 * h ≤ (s₁' : ℝ) * s₂ * μ ^ 2 / 2) :
    (obsLaw X).real {Y | maxTruncChiSqTest₁Ge s₁' τ h Y = 0} ≤
      576 / ((s₁' : ℝ) * s₂ * μ ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₁' : ℝ) * s₂ * μ ^ 2) ^ 2 :=
  (measureReal_mono fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, maxTruncChiSqTest₁Ge_eq_zero_iff,
      maxTruncChiSqTest₁_eq_zero_iff] at hY ⊢; exact hY.le).trans
    (prob_maxTruncChiSqTest₁_alt_le_of_subset hs₁' hsub_s hd₁ hs₂ hd₂ hμ hτ hX hm_τ hh)

end SubsetErrorBounds

/-! ### 4. Adaptive Bonferroni Linear Test (`\ref{lem_ub_ada_maxlinear}`) -/
section AdaptiveMaxLinear

private lemma one_lt_logb_two_of_three_le {d : ℕ} (hd : 3 ≤ d) : 1 < Real.logb 2 (d : ℝ) := by
  have hd2 : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  simpa using Real.logb_lt_logb one_lt_two two_pos hd2

private lemma nat_log_two_le_logb {d : ℕ} (hd : 1 ≤ d) :
    (Nat.log 2 d : ℝ) ≤ Real.logb 2 (d : ℝ) := by
  have hpow : ((2 : ℝ) ^ Nat.log 2 d) ≤ d := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  simpa [Real.logb_pow] using Real.logb_le_logb_of_le one_lt_two (by positivity) hpow

private lemma logb_two_le_self (d : ℕ) : Real.logb 2 (d : ℝ) ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hlt : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast d.lt_two_pow_self.le
  simpa [Real.logb_pow] using Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hd) hlt

private lemma two_mul_log_two_gt_one : 1 < 2 * Real.log 2 := by
  have h : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog; linarith

/-- Adaptive Bonferroni linear cutoff
$h(s_1) = C_h \sqrt{2 \log(e \binom{d_1}{s_1} \log_2 d_1)}$. -/
noncomputable def adaMaxLinCutoff (C_h : ℝ) (s₁ d₁ : ℕ) : ℝ :=
  C_h * √(2 * Real.log (Real.exp 1 * d₁.choose s₁ * Real.logb 2 d₁))

lemma adaMaxLinCutoff_def (C_h : ℝ) (s₁ d₁ : ℕ) : adaMaxLinCutoff C_h s₁ d₁ =
    C_h * √(2 * Real.log (Real.exp 1 * d₁.choose s₁ * Real.logb 2 d₁)) := (rfl)

/-- Adaptive Bonferroni-corrected linear test
$\Delta^{\mathrm{ada}}_{\mathrm{max-lin}, 1} = \max_{s_1 \in \Omega_1}
\mathbf{1}(t_{\mathrm{max-lin}, 1}(s_1) > h(s_1))$. -/
noncomputable def adaMaxLinTest₁ (d₁ d₂ : ℕ) (C_h : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  finsetMaxTest (dyadicGrid d₁) (fun s₁ ↦ maxLinTest₁ s₁ (adaMaxLinCutoff C_h s₁ d₁))

lemma adaMaxLinTest₁_def (d₁ d₂ : ℕ) (C_h : ℝ) : adaMaxLinTest₁ d₁ d₂ C_h =
    finsetMaxTest (dyadicGrid d₁) (fun s₁ ↦ maxLinTest₁ s₁ (adaMaxLinCutoff C_h s₁ d₁)) := (rfl)

lemma isBinaryTest_adaMaxLinTest₁ (d₁ d₂ : ℕ) (C_h : ℝ) :
    IsBinaryTest (adaMaxLinTest₁ d₁ d₂ C_h) :=
  isBinaryTest_finsetMaxTest _ _ fun s₁ _ ↦ isBinaryTest_maxLinTest₁ s₁ _

@[fun_prop] lemma measurable_adaMaxLinTest₁ (d₁ d₂ : ℕ) (C_h : ℝ) :
    Measurable (adaMaxLinTest₁ d₁ d₂ C_h) :=
  (isBinaryTest_adaMaxLinTest₁ d₁ d₂ C_h).measurable

/-- Transpose-dual adaptive Bonferroni-corrected linear test
$\Delta^{\mathrm{ada}}_{\mathrm{max-lin}, 2}$. -/
noncomputable def adaMaxLinTest₂ (d₁ d₂ : ℕ) (C_h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  adaMaxLinTest₁ d₂ d₁ C_h Yᵀ

lemma adaMaxLinTest₂_def (d₁ d₂ : ℕ) (C_h : ℝ) :
    adaMaxLinTest₂ d₁ d₂ C_h = fun Y ↦ adaMaxLinTest₁ d₂ d₁ C_h Yᵀ := (rfl)

lemma isBinaryTest_adaMaxLinTest₂ (d₁ d₂ : ℕ) (C_h : ℝ) :
    IsBinaryTest (adaMaxLinTest₂ d₁ d₂ C_h) :=
  isBinaryTest_comp_transpose (isBinaryTest_adaMaxLinTest₁ d₂ d₁ C_h)

@[fun_prop] lemma measurable_adaMaxLinTest₂ (d₁ d₂ : ℕ) (C_h : ℝ) :
    Measurable (adaMaxLinTest₂ d₁ d₂ C_h) :=
  (isBinaryTest_adaMaxLinTest₂ d₁ d₂ C_h).measurable

lemma testRisk_adaMaxLinTest₂ {s₁ s₂ d₁ d₂ : ℕ} {μ C_h : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (adaMaxLinTest₂ d₁ d₂ C_h) =
      testRisk s₂ s₁ d₂ d₁ μ (adaMaxLinTest₁ d₂ d₁ C_h) :=
  adaMaxLinTest₂_def d₁ d₂ C_h ▸ testRisk_comp_transpose _ (measurable_adaMaxLinTest₁ d₂ d₁ C_h)

/-- Null Type I error bound for `adaMaxLinTest₁` whenever $d_1 \ge 3$, $d_2 \ge 1$,
$\beta \in (0, 1]$, and $1 + \log(1 / \beta) \le C_h^2$. -/
theorem prob_adaMaxLinTest₁_null_le {d₁ d₂ : ℕ} {C_h β : ℝ} (hd₁ : 3 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hCh0 : 0 ≤ C_h) (hCh : 1 + Real.log (1 / β) ≤ C_h ^ 2) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | adaMaxLinTest₁ d₁ d₂ C_h Y = 1} ≤ β := by
  have hd₁1 : 1 ≤ d₁ := by omega
  have hlb : 1 < Real.logb 2 (d₁ : ℝ) := one_lt_logb_two_of_three_le hd₁
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogβ_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ).mpr hβ1)
  have hcard_le : ((dyadicGrid d₁).card : ℝ) ≤ Real.exp 1 * Real.logb 2 (d₁ : ℝ) := by
    have hc : ((dyadicGrid d₁).card : ℝ) ≤ (Nat.log 2 d₁ : ℝ) + 1 := by
      exact_mod_cast card_dyadicGrid_le d₁
    have hn := nat_log_two_le_logb hd₁1
    nlinarith
  rw [adaMaxLinTest₁_def]
  refine (prob_finsetMaxTest_null_le _ _ fun s₁ _ ↦ isBinaryTest_maxLinTest₁ s₁ _).trans ?_
  have hterm : ∀ s₁ ∈ dyadicGrid d₁,
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | maxLinTest₁ s₁ (adaMaxLinCutoff C_h s₁ d₁) Y = 1} ≤
        β / (Real.exp 1 * Real.logb 2 (d₁ : ℝ)) := by
    intro s₁ hs₁
    have hs₁1 : 1 ≤ s₁ := pos_of_mem_dyadicGrid hd₁1 hs₁
    have hs₁d : s₁ ≤ d₁ := le_of_mem_dyadicGrid hs₁
    have hch1 : (1 : ℝ) ≤ d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hs₁d
    let A := Real.exp 1 * d₁.choose s₁ * Real.logb 2 (d₁ : ℝ)
    have hA_ge_e : Real.exp 1 ≤ A := by
      dsimp [A]; rw [mul_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos 1).le (one_le_mul_of_one_le_of_one_le hch1 hlb.le)
    have hA_pos : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA_ge_e
    let L := Real.log A
    have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hA_ge_e
    have hh_nn : 0 ≤ adaMaxLinCutoff C_h s₁ d₁ := by rw [adaMaxLinCutoff_def]; positivity
    refine (prob_maxLinTest₁_null_le hs₁1 hs₁d hd₂ hh_nn).trans ?_
    have hsq : L + Real.log (1 / β) ≤ (adaMaxLinCutoff C_h s₁ d₁) ^ 2 / 2 := by
      rw [adaMaxLinCutoff_def, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hexp : Real.exp (-(adaMaxLinCutoff C_h s₁ d₁) ^ 2 / 2) ≤ A⁻¹ * β := by
      have h1 : Real.exp (-(adaMaxLinCutoff C_h s₁ d₁) ^ 2 / 2) ≤
          Real.exp (-(L + Real.log (1 / β))) := Real.exp_le_exp.mpr (by linarith)
      refine h1.trans_eq ?_
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hA_pos, Real.exp_neg,
        Real.exp_log (by positivity), one_div, inv_inv]
    calc (d₁.choose s₁ : ℝ) * Real.exp (-(adaMaxLinCutoff C_h s₁ d₁) ^ 2 / 2)
        ≤ (d₁.choose s₁ : ℝ) * (A⁻¹ * β) := by gcongr
      _ = β / (Real.exp 1 * Real.logb 2 (d₁ : ℝ)) := by
          dsimp [A]; field_simp [(by linarith : (0 : ℝ) < d₁.choose s₁).ne',
            (Real.exp_pos 1).ne', (by linarith : (0 : ℝ) < Real.logb 2 d₁).ne']
  calc ∑ s₁ ∈ dyadicGrid d₁, (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | maxLinTest₁ s₁ (adaMaxLinCutoff C_h s₁ d₁) Y = 1}
      ≤ ∑ _s₁ ∈ dyadicGrid d₁, β / (Real.exp 1 * Real.logb 2 (d₁ : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((dyadicGrid d₁).card : ℝ) * (β / (Real.exp 1 * Real.logb 2 (d₁ : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp 1 * Real.logb 2 (d₁ : ℝ)) * (β / (Real.exp 1 * Real.logb 2 (d₁ : ℝ))) := by
        gcongr
    _ = β := mul_div_cancel₀ β (by positivity)

/-- **Adaptive Bonferroni Linear Test Risk Bound** (`\ref{lem_ub_ada_maxlinear}`, Lemma 15). -/
theorem lem_ub_ada_maxlinear {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_h > 0, ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      3 ≤ d₁ → 1 ≤ s₁ → s₁ ≤ d₁ - 1 → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      C_μ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * Real.log (Real.exp 1 * d₁.choose s₁)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (adaMaxLinTest₁ d₁ d₂ C_h) ≤ α := by
  have hlog2α : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  set C_h := max √(1 + Real.log (2 / α)) √(1 / α)
  set C_μ := 112 * C_h ^ 2
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  have hCh_sq1 : 1 + Real.log (2 / α) ≤ C_h ^ 2 := by
    have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_max_left √(1 + Real.log (2 / α)) √(1 / α)) 2
    rwa [Real.sq_sqrt (by positivity)] at hm
  have hCh_sq2 : 1 / α ≤ C_h ^ 2 := by
    have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_max_right √(1 + Real.log (2 / α)) √(1 / α)) 2
    rwa [Real.sq_sqrt (by positivity)] at hm
  refine ⟨C_h, hCh_pos, C_μ, by positivity,
    fun {s₁ s₂ d₁ d₂ μ} hd₁ hs₁ hs₁_lt hs₂ hd₂ hμ hcond ↦ ?_⟩
  have hs₁d : s₁ ≤ d₁ := by omega
  refine testRisk_le_of_sum_le hs₁d hd₂ fun X hX ↦ ?_
  have hCh_null : 1 + Real.log (1 / (α / 2)) ≤ C_h ^ 2 := by rw [one_div_div]; exact hCh_sq1
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | adaMaxLinTest₁ d₁ d₂ C_h Y = 1} ≤ α / 2 :=
    prob_adaMaxLinTest₁_null_le hd₁ (hs₂.trans hd₂) (by positivity) (by linarith) hCh_pos.le
      hCh_null
  obtain ⟨s₁', hs₁'_mem, hs₁'_ge, hs₁'_d, hs₁'_2⟩ := exists_mem_dyadicGrid_ge hs₁ hs₁d
  have hch_s1_ge_d1 : d₁ ≤ d₁.choose s₁ := le_choose_of_lt hs₁ (by omega)
  have hlog_lb_le : Real.log (Real.logb 2 (d₁ : ℝ)) ≤ Real.log (d₁.choose s₁ : ℝ) :=
    Real.log_le_log (zero_lt_one.trans (one_lt_logb_two_of_three_le hd₁))
      ((logb_two_le_self d₁).trans (by exact_mod_cast hch_s1_ge_d1))
  have hlog_ch_s1' : Real.log (d₁.choose s₁' : ℝ) ≤ 6 * Real.log (d₁.choose s₁ : ℝ) := by
    rcases le_or_gt (2 * s₁) d₁ with h2s | h2s
    · have hd1s1 : (2 : ℝ) ≤ (d₁ : ℝ) / s₁ :=
        (le_div_iff₀ (Nat.cast_pos.mpr hs₁)).mpr (by exact_mod_cast h2s)
      have hlog2_le : Real.log 2 ≤ Real.log ((d₁ : ℝ) / s₁) := Real.log_le_log two_pos hd1s1
      have h1_le : 1 ≤ 2 * Real.log ((d₁ : ℝ) / s₁) := by linarith [two_mul_log_two_gt_one]
      have hup := log_choose_le_mul_log_exp_mul_div hs₁'_d
      have hs₁'p : (0 : ℝ) < s₁' := Nat.cast_pos.mpr (hs₁.trans hs₁'_ge)
      have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
      have hdiv_le : Real.exp 1 * d₁ / s₁' ≤ Real.exp 1 * ((d₁ : ℝ) / s₁) := by
        rw [mul_div_assoc]; gcongr
      have hlog_up : Real.log (Real.exp 1 * d₁ / s₁') ≤ 1 + Real.log ((d₁ : ℝ) / s₁) := by
        refine (Real.log_le_log (by positivity) hdiv_le).trans_eq ?_
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have hs₁'_cast : (s₁' : ℝ) ≤ 2 * s₁ := by exact_mod_cast hs₁'_2
      calc Real.log (d₁.choose s₁' : ℝ)
          ≤ (s₁' : ℝ) * (1 + Real.log ((d₁ : ℝ) / s₁)) :=
            hup.trans (mul_le_mul_of_nonneg_left hlog_up hs₁'p.le)
        _ ≤ (2 * (s₁ : ℝ)) * (3 * Real.log ((d₁ : ℝ) / s₁)) :=
            mul_le_mul hs₁'_cast (by linarith)
              (by linarith [Real.log_nonneg (one_le_two.trans hd1s1)]) (by positivity)
        _ = 6 * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁)) := by ring
        _ ≤ 6 * Real.log (d₁.choose s₁ : ℝ) :=
            mul_le_mul_of_nonneg_left (mul_log_div_le_log_choose hs₁ hs₁d) (by norm_num)
    · obtain ⟨m, hm, rfl⟩ := mem_dyadicGrid_iff.mp hs₁'_mem
      have hm0 : m = 0 := by
        by_contra hne
        have hpow : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hne)
        have hle : d₁ / 2 ^ m ≤ d₁ / 2 := Nat.div_le_div_left hpow (by norm_num)
        omega
      rw [hm0, pow_zero, Nat.div_one, Nat.choose_self, Nat.cast_one, Real.log_one]
      exact mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d₁.choose s₁)))
  set L := Real.log (Real.exp 1 * d₁.choose s₁)
  have hch_s1_pos : (0 : ℝ) < d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hs₁d
  have hL_eq : L = 1 + Real.log (d₁.choose s₁ : ℝ) := by
    dsimp [L]; rw [Real.log_mul (Real.exp_pos 1).ne' hch_s1_pos.ne', Real.log_exp]
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log (d₁.choose s₁ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d₁.choose s₁))
    linarith
  have hch_s1'_pos : (0 : ℝ) < d₁.choose s₁' := by exact_mod_cast Nat.choose_pos hs₁'_d
  have hlb_pos : 0 < Real.logb 2 (d₁ : ℝ) := zero_lt_one.trans (one_lt_logb_two_of_three_le hd₁)
  have hlog_tot : Real.log (Real.exp 1 * d₁.choose s₁' * Real.logb 2 (d₁ : ℝ)) ≤ 7 * L := by
    rw [Real.log_mul (by positivity) hlb_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hch_s1'_pos.ne', Real.log_exp, hL_eq]
    have : 0 ≤ Real.log (d₁.choose s₁ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d₁.choose s₁))
    linarith
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d₁.choose s₁' * Real.logb 2 (d₁ : ℝ)) := by
    have h1 : (1 : ℝ) ≤ d₁.choose s₁' := by exact_mod_cast Nat.choose_pos hs₁'_d
    have h2 : 1 ≤ Real.logb 2 (d₁ : ℝ) := (one_lt_logb_two_of_three_le hd₁).le
    have hprod : Real.exp 1 ≤ Real.exp 1 * d₁.choose s₁' * Real.logb 2 (d₁ : ℝ) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos 1).le (one_le_mul_of_one_le_of_one_le h1 h2)
    simpa using Real.log_le_log (Real.exp_pos 1) hprod
  set h' := adaMaxLinCutoff C_h s₁' d₁
  have hh'_pos : 0 < h' := by dsimp [h']; rw [adaMaxLinCutoff_def]; positivity
  have hh'_sq_lo : 2 / α ≤ h' ^ 2 := by
    dsimp [h']; rw [adaMaxLinCutoff_def, mul_pow, Real.sq_sqrt (by positivity)]
    calc 2 / α = (1 / α) * 2 := by ring
      _ ≤ C_h ^ 2 * (2 * Real.log (Real.exp 1 * d₁.choose s₁' * Real.logb 2 (d₁ : ℝ))) :=
        mul_le_mul hCh_sq2 (by linarith [hlog_ge1]) zero_le_two (sq_nonneg C_h)
  have hh'_sq_hi : (2 * h') ^ 2 ≤ 56 * C_h ^ 2 * L := by
    dsimp [h']; rw [adaMaxLinCutoff_def, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [hlog_tot, sq_nonneg C_h]
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₁'p : (0 : ℝ) < s₁' := Nat.cast_pos.mpr (hs₁.trans hs₁'_ge)
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hd₂)
  have hm_ge : 2 * h' ≤ μ * ((s₁ : ℝ) * s₂) / √((s₁' : ℝ) * d₂) := by
    have hmul := mul_le_mul_of_nonneg_right hcond
      (by positivity : 0 ≤ (s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((s₁' : ℝ) * d₂))
    have hlhs : 56 * C_h ^ 2 * L ≤
        C_μ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * L) *
          ((s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((s₁' : ℝ) * d₂)) := by
      have hs_rat : (1 / 2 : ℝ) ≤ (s₁ : ℝ) / s₁' := by
        rw [div_le_div_iff₀ two_pos hs₁'p]
        have : (s₁' : ℝ) ≤ 2 * s₁ := by exact_mod_cast hs₁'_2
        linarith
      have hsimpl : C_μ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * L) *
          ((s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((s₁' : ℝ) * d₂)) = C_μ * L * ((s₁ : ℝ) / s₁') := by
        field_simp [hs₁p.ne', hs₁'p.ne', hs₂p.ne', hd₂p.ne']
      rw [hsimpl]
      have h1 : C_μ * L * (1 / 2 : ℝ) ≤ C_μ * L * ((s₁ : ℝ) / s₁') :=
        mul_le_mul_of_nonneg_left hs_rat (by positivity)
      dsimp [C_μ] at h1; linarith
    have hrhs : μ ^ 2 * ((s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((s₁' : ℝ) * d₂)) =
        (μ * ((s₁ : ℝ) * s₂) / √((s₁' : ℝ) * d₂)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq_le : (2 * h') ^ 2 ≤ (μ * ((s₁ : ℝ) * s₂) / √((s₁' : ℝ) * d₂)) ^ 2 := by linarith
    nlinarith [show 0 ≤ μ * ((s₁ : ℝ) * s₂) / √((s₁' : ℝ) * d₂) by positivity]
  have halt : (obsLaw X).real {Y | adaMaxLinTest₁ d₁ d₂ C_h Y = 0} ≤ α / 2 := by
    rw [adaMaxLinTest₁_def]
    refine (prob_finsetMaxTest_alt_le (fun s _ ↦ isBinaryTest_maxLinTest₁ s _) hs₁'_mem X).trans ?_
    refine (prob_maxLinTest₁_alt_le_inv_sq_of_superset hs₁ hs₁'_ge hs₁'_d hs₂ hd₂ hμ hX hh'_pos
      hm_ge).trans ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos hh'_pos) two_pos]
    have := mul_le_mul_of_nonneg_left hh'_sq_lo hα0.le
    rw [mul_div_cancel₀ 2 hα0.ne'] at this; linarith
  linarith

/-- **Transpose-Dual Adaptive Bonferroni Linear Test Risk Bound** (`adaMaxLinTest₂`). -/
theorem lem_ub_ada_maxlinear₂ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_h > 0, ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      3 ≤ d₂ → 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ - 1 → 0 < μ →
      C_μ * ((d₁ : ℝ) / ((s₂ : ℝ) * s₁ ^ 2) * Real.log (Real.exp 1 * d₂.choose s₂)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (adaMaxLinTest₂ d₁ d₂ C_h) ≤ α := by
  obtain ⟨C_h, hCh, C_μ, hCμ, hmain⟩ := lem_ub_ada_maxlinear hα0 hα1
  refine ⟨C_h, hCh, C_μ, hCμ, fun hd₂ hs₁ hd₁ hs₂ hs₂_lt hμ hcond ↦ ?_⟩
  rw [testRisk_adaMaxLinTest₂]; exact hmain hd₂ hs₂ hs₂_lt hs₁ hd₁ hμ hcond

end AdaptiveMaxLinear

/-! ### 5. Adaptive Truncated $\chi^2$ Test: Literal-$S_2$ Counterexample and Sharp Repair -/
section AdaptiveTruncChiSq

/-- Literal filtered dyadic grid $\Omega_{2,\mathrm{lit}} = \{s_2 \in \Omega(d_2) :
c s_2^2 \le d_2 \land 3 \le s_2\}$ from the statement of Lemma 16 (`arXiv:2605.09569v2` L2139). -/
noncomputable def adaTruncChiSqGridLiteral (c : ℝ) (d₂ : ℕ) : Finset ℕ := by
  classical exact (dyadicGrid d₂).filter (fun s₂ ↦ c * (s₂ : ℝ) ^ 2 ≤ d₂ ∧ 3 ≤ s₂)

lemma adaTruncChiSqGridLiteral_def (c : ℝ) (d₂ : ℕ) :
    adaTruncChiSqGridLiteral c d₂ =
      by classical exact (dyadicGrid d₂).filter (fun s₂ ↦ c * (s₂ : ℝ) ^ 2 ≤ d₂ ∧ 3 ≤ s₂) := (rfl)

@[simp, grind =] lemma mem_adaTruncChiSqGridLiteral_iff {c : ℝ} {d₂ s₂ : ℕ} :
    s₂ ∈ adaTruncChiSqGridLiteral c d₂ ↔
      s₂ ∈ dyadicGrid d₂ ∧ c * (s₂ : ℝ) ^ 2 ≤ d₂ ∧ 3 ≤ s₂ := by
  classical simp [adaTruncChiSqGridLiteral_def]

/-- Literal adaptive truncated $\chi^2$ test constructed over `adaTruncChiSqGridLiteral` with
$C = (\log(1+c))^{-1}$ (`arXiv:2605.09569v2` L2139–2144). -/
noncomputable def adaTruncChiSqTest₁Literal (c C_h : ℝ) (d₁ d₂ : ℕ) :
    Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  finsetMaxTest (adaTruncChiSqGridLiteral c d₂) fun s₂ ↦
    truncChiSqTest₁Ge (tauTruncChiSq₁ (Real.log (1 + c))⁻¹ s₂ d₂)
      (C_h * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))

lemma adaTruncChiSqTest₁Literal_def (c C_h : ℝ) (d₁ d₂ : ℕ) :
    adaTruncChiSqTest₁Literal c C_h d₁ d₂ =
      finsetMaxTest (adaTruncChiSqGridLiteral c d₂) fun s₂ ↦
        truncChiSqTest₁Ge (tauTruncChiSq₁ (Real.log (1 + c))⁻¹ s₂ d₂)
          (C_h * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := (rfl)

lemma isBinaryTest_adaTruncChiSqTest₁Literal (c C_h : ℝ) (d₁ d₂ : ℕ) :
    IsBinaryTest (adaTruncChiSqTest₁Literal c C_h d₁ d₂) :=
  isBinaryTest_finsetMaxTest _ _ fun _ _ ↦ isBinaryTest_truncChiSqTest₁Ge _ _

/-- **Genuine-carrier counterexample to the literal $S_2$ filter in Lemma 16**: at $\alpha = 1/2$,
$c = 8/9$, $d_1 = d_2 = 8$, $s_1 = 1$, $s_2 = 3$, all hypotheses of Lemma 16 hold, yet
`adaTruncChiSqGridLiteral (8 / 9) 8 = ∅` and the testing risk equals $1 > \alpha$ for every
$C_h \in \mathbb{R}$ and $\mu > 0$. -/
theorem lem_ub_ada_linear_literal_S2_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 8 / 9 ∧
      (8 / 9 : ℝ) ≤ (8 : ℝ) / (3 : ℝ) ^ 2 ∧ (3 : ℕ) ≤ 3 ∧
      adaTruncChiSqGridLiteral (8 / 9) 8 = ∅ ∧
      (∀ (C_h μ : ℝ),
        testRisk 1 3 8 8 μ (adaTruncChiSqTest₁Literal (8 / 9) C_h 8 8) = 1) ∧
      ¬ (∃ C_h > (0 : ℝ), ∃ C_μ > (0 : ℝ), ∀ (μ : ℝ), 0 < μ →
        C_μ * ((8 : ℝ) / (1 : ℝ) ^ 2 * Real.log (1 + (8 : ℝ) / (3 : ℝ) ^ 2)) ≤ μ ^ 2 →
        testRisk 1 3 8 8 μ (adaTruncChiSqTest₁Literal (8 / 9) C_h 8 8) ≤ 1 / 2) := by
  have hempty : adaTruncChiSqGridLiteral (8 / 9) 8 = ∅ := by
    ext s₂
    simp only [mem_adaTruncChiSqGridLiteral_iff, mem_dyadicGrid_iff, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨m, hm, rfl⟩ hcr h3
    have hlog8 : Nat.log 2 8 = 3 := by decide
    rw [hlog8] at hm
    interval_cases m <;> norm_num at *
  have hrisk : ∀ C_h μ : ℝ,
      testRisk 1 3 8 8 μ (adaTruncChiSqTest₁Literal (8 / 9) C_h 8 8) = 1 := fun C_h μ ↦ by
    rw [adaTruncChiSqTest₁Literal_def, hempty, finsetMaxTest_empty, testRisk_def]
    have h0 : {Y : Matrix (Fin 8) (Fin 8) ℝ | (0 : Matrix (Fin 8) (Fin 8) ℝ → ℝ) Y = 1} = ∅ := by
      ext Y; simp
    have h1 : ∀ X : Matrix (Fin 8) (Fin 8) ℝ,
        (obsLaw X).real {Y | (0 : Matrix (Fin 8) (Fin 8) ℝ → ℝ) Y = 0} = 1 := fun X ↦ by
      simp [probReal_univ]
    have : Nonempty (submatrixClass 1 3 8 8 μ) :=
      (submatrixClass_nonempty (by decide) (by decide) μ).to_subtype
    rw [h0, measureReal_empty, zero_add]
    simp_rw [h1, ciSup_const]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, hempty, hrisk, ?_⟩
  rintro ⟨C_h, -, C_μ, hCμ, hclaim⟩
  let R := C_μ * ((8 : ℝ) / (1 : ℝ) ^ 2 * Real.log (1 + (8 : ℝ) / (3 : ℝ) ^ 2))
  have hR : 0 ≤ R := mul_nonneg hCμ.le (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  let μ₀ := √R + 1
  have hμ₀_sq : R ≤ μ₀ ^ 2 := by
    calc R = (√R) ^ 2 := (Real.sq_sqrt hR).symm
      _ ≤ μ₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [μ₀]; linarith) 2
  have hle := hclaim μ₀ (by dsimp [μ₀]; positivity) hμ₀_sq
  rw [hrisk C_h μ₀] at hle; norm_num at hle

/-- Repaired dyadic candidate grid $\Omega_2 = \{s_2 \in \Omega(d_2) : c s_2^2 \le d_2 \land
1 \le s_2\}$ including $\{1, 2\} \subseteq S_2$ as used on line 2171 of the proof of Lemma 16. -/
noncomputable def adaTruncChiSqGrid (c : ℝ) (d₂ : ℕ) : Finset ℕ := by
  classical exact (dyadicGrid d₂).filter (fun s₂ ↦ c * (s₂ : ℝ) ^ 2 ≤ d₂ ∧ 1 ≤ s₂)

lemma adaTruncChiSqGrid_def (c : ℝ) (d₂ : ℕ) : adaTruncChiSqGrid c d₂ =
    by classical exact (dyadicGrid d₂).filter (fun s₂ ↦ c * (s₂ : ℝ) ^ 2 ≤ d₂ ∧ 1 ≤ s₂) := (rfl)

@[simp, grind =] lemma mem_adaTruncChiSqGrid_iff {c : ℝ} {d₂ s₂ : ℕ} :
    s₂ ∈ adaTruncChiSqGrid c d₂ ↔ s₂ ∈ dyadicGrid d₂ ∧ c * (s₂ : ℝ) ^ 2 ≤ d₂ ∧ 1 ≤ s₂ := by
  classical simp [adaTruncChiSqGrid_def]

/-- Repaired adaptive truncated $\chi^2$ test $\Delta^{\mathrm{ada}}_{\mathrm{trunc}-\chi^2, 1}$
scanning `adaTruncChiSqGrid c d₂` with threshold constant $C = (\log(1+c))^{-1} \lor 2$. -/
noncomputable def adaTruncChiSqTest₁ (c C_h : ℝ) (d₁ d₂ : ℕ) :
    Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  finsetMaxTest (adaTruncChiSqGrid c d₂) fun s₂ ↦
    truncChiSqTest₁Ge (tauTruncChiSq₁ (max (Real.log (1 + c))⁻¹ 2) s₂ d₂)
      (C_h * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))

lemma adaTruncChiSqTest₁_def (c C_h : ℝ) (d₁ d₂ : ℕ) :
    adaTruncChiSqTest₁ c C_h d₁ d₂ =
      finsetMaxTest (adaTruncChiSqGrid c d₂) fun s₂ ↦
        truncChiSqTest₁Ge (tauTruncChiSq₁ (max (Real.log (1 + c))⁻¹ 2) s₂ d₂)
          (C_h * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := (rfl)

lemma isBinaryTest_adaTruncChiSqTest₁ (c C_h : ℝ) (d₁ d₂ : ℕ) :
    IsBinaryTest (adaTruncChiSqTest₁ c C_h d₁ d₂) :=
  isBinaryTest_finsetMaxTest _ _ fun _ _ ↦ isBinaryTest_truncChiSqTest₁Ge _ _

@[fun_prop] lemma measurable_adaTruncChiSqTest₁ (c C_h : ℝ) (d₁ d₂ : ℕ) :
    Measurable (adaTruncChiSqTest₁ c C_h d₁ d₂) :=
  (isBinaryTest_adaTruncChiSqTest₁ c C_h d₁ d₂).measurable

/-- Transpose-dual adaptive truncated $\chi^2$ test
$\Delta^{\mathrm{ada}}_{\mathrm{trunc}-\chi^2, 2}$. -/
noncomputable def adaTruncChiSqTest₂ (c C_h : ℝ) (d₁ d₂ : ℕ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  adaTruncChiSqTest₁ c C_h d₂ d₁ Yᵀ

lemma adaTruncChiSqTest₂_def (c C_h : ℝ) (d₁ d₂ : ℕ) :
    adaTruncChiSqTest₂ c C_h d₁ d₂ = fun Y ↦ adaTruncChiSqTest₁ c C_h d₂ d₁ Yᵀ := (rfl)

lemma isBinaryTest_adaTruncChiSqTest₂ (c C_h : ℝ) (d₁ d₂ : ℕ) :
    IsBinaryTest (adaTruncChiSqTest₂ c C_h d₁ d₂) :=
  isBinaryTest_comp_transpose (isBinaryTest_adaTruncChiSqTest₁ c C_h d₂ d₁)

@[fun_prop] lemma measurable_adaTruncChiSqTest₂ (c C_h : ℝ) (d₁ d₂ : ℕ) :
    Measurable (adaTruncChiSqTest₂ c C_h d₁ d₂) :=
  (isBinaryTest_adaTruncChiSqTest₂ c C_h d₁ d₂).measurable

lemma testRisk_adaTruncChiSqTest₂ {s₁ s₂ d₁ d₂ : ℕ} {μ c C_h : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (adaTruncChiSqTest₂ c C_h d₁ d₂) =
      testRisk s₂ s₁ d₂ d₁ μ (adaTruncChiSqTest₁ c C_h d₂ d₁) :=
  adaTruncChiSqTest₂_def c C_h d₁ d₂ ▸
    testRisk_comp_transpose _ (measurable_adaTruncChiSqTest₁ c C_h d₂ d₁)

private lemma one_add_pow_succ_le_one_add_four_pow_mul {c' : ℝ} (hc0 : 0 ≤ c') (hc1 : c' ≤ 1)
    (k : ℕ) : (1 + c') ^ (k + 1) ≤ 1 + (4 : ℝ) ^ k * c' := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc (1 + c') ^ (k + 2) = (1 + c') ^ (k + 1) * (1 + c') := by rw [pow_succ]
      _ ≤ (1 + (4 : ℝ) ^ k * c') * (1 + c') := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (1 + (4 : ℝ) ^ k + (4 : ℝ) ^ k * c') * c' := by ring
      _ ≤ 1 + ((4 : ℝ) ^ k + (4 : ℝ) ^ k + (4 : ℝ) ^ k * 1) * c' := by gcongr
      _ ≤ 1 + (4 : ℝ) ^ (k + 1) * c' := by rw [pow_succ]; nlinarith

private lemma sum_range_pow_succ_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ (k + 1) ≤ 2 * q := by
  induction N with
  | zero => simp [hq0]
  | succ n ih =>
    have hstep : (1 - q) * ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) = q * (1 - q ^ (n + 1)) := by
      clear ih
      induction n with
      | zero => simp; ring
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm]; ring
    have h1 : (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) ≤ q :=
      calc (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), q ^ (k + 1)
          ≤ (1 - q) * ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ = q * (1 - q ^ (n + 1)) := hstep
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hq0 (n + 1)]) hq0
        _ = q := mul_one q
    linarith

/-- Null Type I error bound for `adaTruncChiSqTest₁ c C_h d₁ d₂` whenever $c > 0$, $d_1 \ge 1$,
$\beta \in (0, 1)$, and $18 \max(K'^{-1}, \log(2/\beta)/K') \le C_h$ where
$K' = \log(1 + \min(c, 1))$. -/
theorem prob_adaTruncChiSqTest₁_null_le {c C_h β : ℝ} {d₁ d₂ : ℕ} (hc : 0 < c) (hd₁ : 1 ≤ d₁)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hCh : 18 * max (Real.log (1 + min c 1))⁻¹
      (Real.log (2 / β) / Real.log (1 + min c 1)) ≤ C_h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | adaTruncChiSqTest₁ c C_h d₁ d₂ Y = 1} ≤ β := by
  classical
  set c' := min c 1
  have hc'0 : 0 < c' := lt_min hc zero_lt_one
  have hc'1 : c' ≤ 1 := min_le_right c 1
  have hc'c : c' ≤ c := min_le_left c 1
  set K' := Real.log (1 + c')
  have hK' : 0 < K' := Real.log_pos (by linarith)
  have hlog2β : 0 < Real.log (2 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (by positivity) hCh
  set B := C_h / 18
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBK1 : 1 ≤ B * K' := by
    have h1 : K'⁻¹ ≤ B := by
      dsimp [B]; linarith [le_max_left K'⁻¹ (Real.log (2 / β) / K')]
    calc (1 : ℝ) = K'⁻¹ * K' := (inv_mul_cancel₀ hK'.ne').symm
      _ ≤ B * K' := mul_le_mul_of_nonneg_right h1 hK'.le
  have hBK_β : Real.log (2 / β) ≤ B * K' := by
    have h1 : Real.log (2 / β) / K' ≤ B := by
      dsimp [B]; linarith [le_max_right K'⁻¹ (Real.log (2 / β) / K')]
    calc Real.log (2 / β) = Real.log (2 / β) / K' * K' := (div_mul_cancel₀ _ hK'.ne').symm
      _ ≤ B * K' := mul_le_mul_of_nonneg_right h1 hK'.le
  set C := max (Real.log (1 + c))⁻¹ 2
  let g : ℕ → ℝ := fun s₂ ↦
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | truncChiSqTest₁Ge (tauTruncChiSq₁ C s₂ d₂)
        (C_h * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) Y = 1}
  rw [adaTruncChiSqTest₁_def]
  refine (prob_finsetMaxTest_null_le _ _ fun _ _ ↦ isBinaryTest_truncChiSqTest₁Ge _ _).trans ?_
  let P : ℕ → Prop := fun s₂ ↦ c * (s₂ : ℝ) ^ 2 ≤ d₂ ∧ 1 ≤ s₂
  let I_m := (Finset.range (Nat.log 2 d₂ + 1)).filter (fun m ↦ P (d₂ / 2 ^ m))
  have hgrid_eq : adaTruncChiSqGrid c d₂ = I_m.image (fun m ↦ d₂ / 2 ^ m) := by
    rw [adaTruncChiSqGrid_def, dyadicGrid_def, Finset.filter_image]
  have hsum_im : ∑ s₂ ∈ adaTruncChiSqGrid c d₂, g s₂ ≤ ∑ m ∈ I_m, g (d₂ / 2 ^ m) := by
    rw [hgrid_eq]; exact Finset.sum_image_le_of_nonneg fun _ _ ↦ measureReal_nonneg
  rcases I_m.eq_empty_or_nonempty with hempty | hne
  · exact hsum_im.trans (by simp [hempty, hβ0.le])
  set m₁ := I_m.min' hne
  have hm₁_mem : m₁ ∈ I_m := Finset.min'_mem I_m hne
  obtain ⟨_, hs_star_c, hs_star_1⟩ : m₁ ∈ Finset.range (Nat.log 2 d₂ + 1) ∧ P (d₂ / 2 ^ m₁) := by
    simpa [I_m] using hm₁_mem
  set s_star := d₂ / 2 ^ m₁
  have hs_star_p : (0 : ℝ) < s_star := Nat.cast_pos.mpr hs_star_1
  set q := Real.exp (-(B * K'))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq_β : q ≤ β / 2 := by
    dsimp [q]
    calc Real.exp (-(B * K')) ≤ Real.exp (-Real.log (2 / β)) := Real.exp_le_exp.mpr (by linarith)
      _ = β / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hq_half : q ≤ 1 / 2 := hq_β.trans (by linarith)
  have hterm : ∀ m ∈ I_m, g (d₂ / 2 ^ m) ≤ q ^ (m - m₁ + 1) := by
    intro m hm
    obtain ⟨_, hsm_c, hsm_1⟩ : m ∈ Finset.range (Nat.log 2 d₂ + 1) ∧ P (d₂ / 2 ^ m) := by
      simpa [I_m] using hm
    have hm₁_le : m₁ ≤ m := Finset.min'_le I_m m hm
    let k := m - m₁
    let sm := d₂ / 2 ^ m
    have hsmp : (0 : ℝ) < sm := Nat.cast_pos.mpr hsm_1
    have hsm_ge1 : (1 : ℝ) ≤ sm := by exact_mod_cast hsm_1
    have hsm_div : sm = s_star / 2 ^ k := by
      dsimp [sm, s_star]
      rw [show m = m₁ + k by omega, pow_add, ← Nat.div_div_eq_div_mul]
    have hsm_cast_le : (sm : ℝ) ≤ (s_star : ℝ) / (2 : ℝ) ^ k := by
      rw [hsm_div]; simpa using (Nat.cast_div_le (m := s_star) (n := 2 ^ k) (α := ℝ))
    let r := (d₂ : ℝ) / (sm : ℝ) ^ 2
    have hcr : c ≤ r := (le_div_iff₀ (sq_pos_of_pos hsmp)).mpr hsm_c
    have hc_star : c ≤ (d₂ : ℝ) / (s_star : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hs_star_p)).mpr hs_star_c
    have h4kr : (4 : ℝ) ^ k * c ≤ r := by
      have hsm_sq : (sm : ℝ) ^ 2 ≤ (s_star : ℝ) ^ 2 / (4 : ℝ) ^ k := by
        calc (sm : ℝ) ^ 2 ≤ ((s_star : ℝ) / (2 : ℝ) ^ k) ^ 2 :=
              pow_le_pow_left₀ hsmp.le hsm_cast_le 2
          _ = (s_star : ℝ) ^ 2 / (4 : ℝ) ^ k := by
              rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      calc (4 : ℝ) ^ k * c ≤ (4 : ℝ) ^ k * ((d₂ : ℝ) / (s_star : ℝ) ^ 2) := by gcongr
        _ = (d₂ : ℝ) / ((s_star : ℝ) ^ 2 / (4 : ℝ) ^ k) := by
            field_simp [hs_star_p.ne']
        _ ≤ (d₂ : ℝ) / (sm : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg d₂) (sq_pos_of_pos hsmp) hsm_sq
    let M := Real.log (1 + r)
    have hM_lo : ((k + 1 : ℕ) : ℝ) * K' ≤ M := by
      have hpow_le : (1 + c') ^ (k + 1) ≤ 1 + r :=
        (one_add_pow_succ_le_one_add_four_pow_mul hc'0.le hc'1 k).trans
          (by linarith [mul_le_mul_of_nonneg_left hc'c (by positivity : (0 : ℝ) ≤ 4 ^ k)])
      simpa [M, K', Real.log_pow] using Real.log_le_log (by positivity) hpow_le
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_lo
    let u := min (B ^ 2 * M ^ 2) (B * sm * M)
    have hu_nn : 0 ≤ u := le_min (by positivity) (by positivity)
    set τ := tauTruncChiSq₁ C sm d₂
    have hτ1 : 1 ≤ τ := one_le_tauTruncChiSq₁ hc hcr (le_max_left _ _)
    have hexp_τ : Real.exp (-τ ^ 2 / 2) ≤ (1 + r)⁻¹ :=
      exp_neg_half_sq_tauTruncChiSq₁_le (le_max_right _ _) sm d₂
    have hsqrt_u : √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) ≤ (sm : ℝ) * B * M := by
      have hu1 : u ≤ B ^ 2 * M ^ 2 := min_le_left _ _
      have hd_le : (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u ≤ ((sm : ℝ) * B * M) ^ 2 :=
        calc (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u
            ≤ (d₂ : ℝ) * (1 + r)⁻¹ * (B ^ 2 * M ^ 2) := by gcongr
          _ = ((sm : ℝ) * B * M) ^ 2 * (r / (1 + r)) := by dsimp [r]; field_simp [hsmp.ne']
          _ ≤ ((sm : ℝ) * B * M) ^ 2 * 1 := by
              gcongr
              exact (div_le_one (by positivity)).mpr (by linarith [show 0 ≤ r by positivity])
          _ = ((sm : ℝ) * B * M) ^ 2 := mul_one _
      exact (Real.sqrt_le_sqrt hd_le).trans_eq (Real.sqrt_sq (by positivity))
    have hh_null : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ C_h * sm * M := by
      have hu2 : u ≤ B * sm * M := min_le_right _ _
      dsimp [B] at hsqrt_u hu2; linarith
    have hu_ge : (B * K') * ((k + 1 : ℕ) : ℝ) ≤ u := by
      have h1 : (B * K') * ((k + 1 : ℕ) : ℝ) ≤ B * sm * M := by
        calc (B * K') * ((k + 1 : ℕ) : ℝ) = B * 1 * (((k + 1 : ℕ) : ℝ) * K') := by ring
          _ ≤ B * sm * M := by gcongr
      have h2 : (B * K') * ((k + 1 : ℕ) : ℝ) ≤ B ^ 2 * M ^ 2 := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hprod1 : 1 ≤ (B * K') * ((k + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hBK1 hk1
        calc (B * K') * ((k + 1 : ℕ) : ℝ)
            ≤ ((B * K') * ((k + 1 : ℕ) : ℝ)) ^ 2 := le_self_pow₀ hprod1 (by norm_num)
          _ = B ^ 2 * (((k + 1 : ℕ) : ℝ) * K') ^ 2 := by ring
          _ ≤ B ^ 2 * M ^ 2 := by gcongr
      exact le_min h2 h1
    refine (prob_truncChiSqTest₁_ge_null_le hd₁ hτ1 hu_nn hh_null).trans ?_
    calc Real.exp (-u) ≤ Real.exp (-((B * K') * ((k + 1 : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = q ^ (k + 1) := by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_k : ∑ m ∈ I_m, q ^ (m - m₁ + 1) ≤
      ∑ k ∈ Finset.range (Nat.log 2 d₂ + 1), q ^ (k + 1) := by
    have hinj : Set.InjOn (fun m ↦ m - m₁) I_m := fun a ha b hb (hab : a - m₁ = b - m₁) ↦ by
      have ha1 : m₁ ≤ a := Finset.min'_le I_m a ha
      have hb1 : m₁ ≤ b := Finset.min'_le I_m b hb
      omega
    have himg_sub : I_m.image (fun m ↦ m - m₁) ⊆ Finset.range (Nat.log 2 d₂ + 1) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hmr : m < Nat.log 2 d₂ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_range.mpr (by omega)
    calc ∑ m ∈ I_m, q ^ (m - m₁ + 1)
        = ∑ k ∈ I_m.image (fun m ↦ m - m₁), q ^ (k + 1) :=
          (Finset.sum_image (f := fun k ↦ q ^ (k + 1)) hinj).symm
      _ ≤ ∑ k ∈ Finset.range (Nat.log 2 d₂ + 1), q ^ (k + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
  calc ∑ s₂ ∈ adaTruncChiSqGrid c d₂, g s₂
      ≤ ∑ m ∈ I_m, g (d₂ / 2 ^ m) := hsum_im
    _ ≤ ∑ m ∈ I_m, q ^ (m - m₁ + 1) := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range (Nat.log 2 d₂ + 1), q ^ (k + 1) := hsum_k
    _ ≤ 2 * q := sum_range_pow_succ_le_two_mul hq0 hq_half _
    _ ≤ β := by linarith

/-- **Adaptive Truncated $\chi^2$ Test Risk Bound** (`\ref{lem_ub_ada_linear}`, sharp repair of
Lemma 16). Holds for all $1 \le s_2 \le d_2$ (and in particular for $3 \le s_2$). -/
theorem lem_ub_ada_linear {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C_h > 0, ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ → c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 →
      C_μ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (adaTruncChiSqTest₁ c C_h d₁ d₂) ≤ α := by
  obtain ⟨K, hK, hK_eq⟩ : ∃ K > 0, K = Real.log (1 + c) :=
    ⟨Real.log (1 + c), Real.log_pos (by linarith only [hc]), rfl⟩
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = max (Real.log (1 + c))⁻¹ 2 := ⟨_, rfl⟩
  have hC2 : 2 ≤ C := hC_eq ▸ le_max_right _ _
  have hC_inv : (Real.log (1 + c))⁻¹ ≤ C := hC_eq ▸ le_max_left _ _
  have hCp : 0 < C := by linarith only [hC2]
  obtain ⟨C_h, hCh_pos, hCh_ge⟩ : ∃ C_h > 0,
      18 * max (Real.log (1 + min c 1))⁻¹ (Real.log (2 / (α / 2)) / Real.log (1 + min c 1)) ≤ C_h :=
    have hK' : 0 < Real.log (1 + min c 1) :=
      Real.log_pos (by linarith [lt_min hc zero_lt_one])
    have hlog4α : 0 < Real.log (2 / (α / 2)) :=
      Real.log_pos (by rw [one_lt_div (by positivity)]; linarith only [hα0, hα1])
    ⟨18 * max (Real.log (1 + min c 1))⁻¹ (Real.log (2 / (α / 2)) / Real.log (1 + min c 1)),
      by positivity, le_rfl⟩
  obtain ⟨C_μ, hCμ_1, hCμ_36C, hCμ_16Ch, hCμ_t1, hCμ_t2⟩ :
      ∃ C_μ : ℝ, 1 ≤ C_μ ∧ 36 * C ≤ C_μ ∧ 16 * C_h ≤ C_μ ∧
        2304 / (α * K) ≤ C_μ ∧ 36864 * (C * √C) / (α * √K) ≤ C_μ :=
    ⟨max (max 1 (max (36 * C) (16 * C_h)))
        (max (2304 / (α * K)) (36864 * (C * √C) / (α * √K))),
      (le_max_left _ _).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hCμ_pos : 0 < C_μ := zero_lt_one.trans_le hCμ_1
  refine ⟨C_h, hCh_pos, C_μ, hCμ_pos,
    fun {s₁ s₂ d₁ d₂ μ} hs₁ hd₁ hs₂ hd₂ hμ hcd hcond ↦
      testRisk_le_of_sum_le hd₁ hd₂ fun X hX ↦ ?_⟩
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | adaTruncChiSqTest₁ c C_h d₁ d₂ Y = 1} ≤ α / 2 :=
    prob_adaTruncChiSqTest₁_null_le hc (hs₁.trans hd₁) (half_pos hα0) (by linarith only [hα0, hα1])
      hCh_ge
  obtain ⟨s₂', hs₂'_dyad, hs₂'_1, hs₂'_le, hs₂'_2⟩ := exists_mem_dyadicGrid_le hs₂ hd₂
  have hs₂'p : (0 : ℝ) < s₂' := Nat.cast_pos.mpr hs₂'_1
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hd₁)
  have hs'_le_cast : (s₂' : ℝ) ≤ s₂ := by exact_mod_cast hs₂'_le
  have hs₂'_c : c * (s₂' : ℝ) ^ 2 ≤ (d₂ : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₂'p.le hs'_le_cast 2) hc.le).trans
      ((le_div_iff₀ (sq_pos_of_pos hs₂p)).mp hcd)
  have hs₂'_mem : s₂' ∈ adaTruncChiSqGrid c d₂ :=
    mem_adaTruncChiSqGrid_iff.mpr ⟨hs₂'_dyad, hs₂'_c, hs₂'_1⟩
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = (d₂ : ℝ) / (s₂ : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨r', hr'_eq⟩ : ∃ r' : ℝ, r' = (d₂ : ℝ) / (s₂' : ℝ) ^ 2 := ⟨_, rfl⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hc (hr_eq ▸ hcd)
  have hcr' : c ≤ r' := hr'_eq ▸ (le_div_iff₀ (sq_pos_of_pos hs₂'p)).mpr hs₂'_c
  have hr'_pos : 0 < r' := lt_of_lt_of_le hc hcr'
  have hrr' : r ≤ r' := by rw [hr_eq, hr'_eq]; gcongr
  have hr'_4r : r' ≤ 4 * r := by
    rw [hr_eq, hr'_eq]
    have h2 : (s₂ : ℝ) ^ 2 ≤ 4 * (s₂' : ℝ) ^ 2 := by
      have hs2_le : (s₂ : ℝ) ≤ 2 * s₂' := by exact_mod_cast hs₂'_2
      nlinarith only [hs2_le, hs₂p]
    rw [show 4 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) = (d₂ : ℝ) / ((s₂ : ℝ) ^ 2 / 4) by field_simp]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg d₂) (by positivity) (by linarith only [h2])
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = Real.log (1 + r) := ⟨_, rfl⟩
  obtain ⟨M', hM'_eq⟩ : ∃ M' : ℝ, M' = Real.log (1 + r') := ⟨_, rfl⟩
  have hKM : K ≤ M := by
    rw [hK_eq, hM_eq]
    exact Real.log_le_log (by linarith only [hc]) (by linarith only [hr_eq ▸ hcd])
  have hMM' : M ≤ M' := by
    rw [hM_eq, hM'_eq]; exact Real.log_le_log (by linarith only [hr_pos]) (by linarith only [hrr'])
  have hM'_4M : M' ≤ 4 * M := by
    rw [hM_eq, hM'_eq]
    exact (Real.log_le_log (by linarith only [hr'_pos]) (by linarith only [hr'_4r])).trans
      (log_one_add_mul_le_mul_log_one_add hr_pos.le (by norm_num))
  have hM'p : 0 < M' := (hK.trans_le hKM).trans_le hMM'
  have hMp : 0 < M := hK.trans_le hKM
  obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = tauTruncChiSq₁ C s₂' d₂ := ⟨_, rfl⟩
  obtain ⟨h, hh_eq⟩ : ∃ h : ℝ, h = C_h * s₂' * M' := ⟨_, rfl⟩
  have hτ1 : 1 ≤ τ := hτ_eq ▸ one_le_tauTruncChiSq₁ hc (hr'_eq ▸ hcr') hC_inv
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
  have hexp_τ : Real.exp (-τ ^ 2 / 2) ≤ (1 + r')⁻¹ :=
    hτ_eq ▸ hr'_eq ▸ exp_neg_half_sq_tauTruncChiSq₁_le hC2 s₂' d₂
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = μ * ((s₁ : ℝ) / √(d₁ : ℝ)) := ⟨_, rfl⟩
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_sq : C_μ * M ≤ q ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcond (by positivity : 0 ≤ (s₁ : ℝ) ^ 2 / d₁)
    rw [← hr_eq, ← hM_eq] at hmul
    rw [show C_μ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * M) * ((s₁ : ℝ) ^ 2 / d₁) = C_μ * M from by
        field_simp [hs₁p.ne', hd₁p.ne'],
      show μ ^ 2 * ((s₁ : ℝ) ^ 2 / d₁) = q ^ 2 from by
        rw [hq_eq, mul_pow, div_pow, Real.sq_sqrt hd₁p.le]] at hmul
    exact hmul
  have hq_sq_M' : C_μ / 4 * M' ≤ q ^ 2 := by
    have h1 : C_μ * M' ≤ C_μ * (4 * M) := mul_le_mul_of_nonneg_left hM'_4M hCμ_pos.le
    linarith only [h1, hq_sq]
  have hτ_sq : τ ^ 2 = C * M' := by
    rw [hτ_eq, tauTruncChiSq₁_def, ← hr'_eq, ← hM'_eq, Real.sq_sqrt (mul_nonneg hCp.le hM'p.le)]
  have hm_τ : 3 * τ ≤ q := by
    have h1 : (3 * τ) ^ 2 ≤ q ^ 2 := by
      rw [mul_pow, hτ_sq]
      nlinarith only [hq_sq_M', hCμ_36C, hM'p]
    nlinarith only [h1, hτ0, hq_nn]
  have hh_alt : 2 * h ≤ (s₂ : ℝ) * q ^ 2 / 2 := by
    have hh_le : h ≤ 4 * C_h * s₂ * M := by
      rw [hh_eq]
      calc C_h * s₂' * M' ≤ C_h * s₂ * (4 * M) := by gcongr
        _ = 4 * C_h * s₂ * M := by ring
    have hsq_s2 : C_μ * ((s₂ : ℝ) * M) ≤ (s₂ : ℝ) * q ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hq_sq hs₂p.le
      linarith only [h1]
    have h16 : 16 * C_h * ((s₂ : ℝ) * M) ≤ C_μ * ((s₂ : ℝ) * M) :=
      mul_le_mul_of_nonneg_right hCμ_16Ch (mul_nonneg hs₂p.le hMp.le)
    linarith only [hh_le, hsq_s2, h16]
  have hterm1 : 576 / ((s₂ : ℝ) * q ^ 2) ≤ α / 4 := by
    have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
    have hden : C_μ * K ≤ (s₂ : ℝ) * q ^ 2 :=
      calc C_μ * K = 1 * (C_μ * K) := (one_mul _).symm
        _ ≤ (s₂ : ℝ) * (C_μ * M) := mul_le_mul hs₂1 (by gcongr) (by positivity) hs₂p.le
        _ ≤ (s₂ : ℝ) * q ^ 2 := by gcongr
    refine (div_le_div_of_nonneg_left (by norm_num) (mul_pos hCμ_pos hK) hden).trans ?_
    rw [div_le_div_iff₀ (mul_pos hCμ_pos hK) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left hCμ_t1 (mul_pos hα0 hK).le
    rw [mul_div_cancel₀ _ (mul_pos hα0 hK).ne'] at hm
    linarith only [hm]
  have hterm2 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
      α / 4 := by
    have hτ3 : τ ^ 3 = (C * √C) * (M' * √M') := by
      rw [pow_succ, hτ_sq, hτ_eq, tauTruncChiSq₁_def, ← hr'_eq, ← hM'_eq, Real.sqrt_mul hCp.le]
      ring
    have hd₂_le : (d₂ : ℝ) ≤ r' * (s₂ : ℝ) ^ 2 := by
      have hd_eq : (d₂ : ℝ) = r' * (s₂' : ℝ) ^ 2 := by rw [hr'_eq]; field_simp [hs₂'p.ne']
      rw [hd_eq]; gcongr
    have hnum : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) ≤
        576 * (C * √C) * (M' * √M') * (s₂ : ℝ) ^ 2 := by
      calc 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ)
          ≤ 576 * ((C * √C) * (M' * √M')) * (1 + r')⁻¹ * (r' * (s₂ : ℝ) ^ 2) := by
            rw [hτ3]; gcongr
        _ = 576 * (C * √C) * (M' * √M') * (s₂ : ℝ) ^ 2 * (r' / (1 + r')) := by ring
        _ ≤ 576 * (C * √C) * (M' * √M') * (s₂ : ℝ) ^ 2 * 1 := by
            gcongr
            exact (div_le_one (by linarith only [hr'_pos])).mpr (by linarith only [hr'_pos])
        _ = _ := mul_one _
    have hden_lo : (C_μ / 4 * (s₂ : ℝ) * M') ^ 2 ≤ ((s₂ : ℝ) * q ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 := mul_le_mul_of_nonneg_left hq_sq_M' hs₂p.le
      linarith only [h1]
    have hsqM' : √M' ≠ 0 := (Real.sqrt_pos.mpr hM'p).ne'
    have hstep1 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
        9216 * (C * √C) / (C_μ ^ 2 * √M') := by
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden_lo).trans_eq ?_
      field_simp [hs₂p.ne', hCμ_pos.ne', hM'p.ne', hsqM']
      rw [Real.sq_sqrt hM'p.le]; ring
    have hden2 : C_μ * √K ≤ C_μ ^ 2 * √M' :=
      mul_le_mul (le_self_pow₀ hCμ_1 (by norm_num)) (Real.sqrt_le_sqrt (hKM.trans hMM'))
        (Real.sqrt_nonneg _) (by positivity)
    refine hstep1.trans
      ((div_le_div_of_nonneg_left (by positivity) (mul_pos hCμ_pos (Real.sqrt_pos.mpr hK))
        hden2).trans ?_)
    have hαK : 0 < α * √K := mul_pos hα0 (Real.sqrt_pos.mpr hK)
    rw [div_le_div_iff₀ (mul_pos hCμ_pos (Real.sqrt_pos.mpr hK)) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left hCμ_t2 hαK.le
    rw [mul_div_cancel₀ _ hαK.ne'] at hm
    linarith only [hm]
  have halt : (obsLaw X).real {Y | adaTruncChiSqTest₁ c C_h d₁ d₂ Y = 0} ≤ α / 2 := by
    rw [adaTruncChiSqTest₁_def]
    refine (prob_finsetMaxTest_alt_le (fun _ _ ↦ isBinaryTest_truncChiSqTest₁Ge _ _)
      hs₂'_mem X).trans ?_
    rw [← hC_eq, ← hr'_eq, ← hM'_eq, ← hτ_eq, ← hh_eq]
    have h1 := prob_truncChiSqTest₁_ge_alt_le hs₁ hd₁ hs₂ hd₂ hμ hτ1 hX
      (by rwa [← hq_eq]) (by rwa [← hq_eq])
    rw [← hq_eq] at h1
    linarith only [h1, hterm1, hterm2]
  linarith only [hnull, halt]

/-- **Transpose-Dual Adaptive Truncated $\chi^2$ Test Risk Bound** (`adaTruncChiSqTest₂`). -/
theorem lem_ub_ada_linear₂ {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C_h > 0, ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ → c ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 →
      C_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (adaTruncChiSqTest₂ c C_h d₁ d₂) ≤ α := by
  obtain ⟨C_h, hCh, C_μ, hCμ, hmain⟩ := lem_ub_ada_linear hα0 hα1 hc
  refine ⟨C_h, hCh, C_μ, hCμ, fun hs₁ hd₁ hs₂ hd₂ hμ hcd hcond ↦ ?_⟩
  rw [testRisk_adaTruncChiSqTest₂]; exact hmain hs₂ hd₂ hs₁ hd₁ hμ hcd hcond

end AdaptiveTruncChiSq

end Papers.arxiv_2605_09569
