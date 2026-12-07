module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irom Shashikanta Singh, Yumnam Mahendra
   Singh, "$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following
   Airplane Navigation", arXiv:2603.10556v1, https://arxiv.org/abs/2603.10556v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10556.Defs
public import Papers.arxiv_2603_10556.SFContraction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Examples and Section 2 Counterexamples for $S^F$-Contractions

Formalizes Examples 1–3 of Sections 1–2 in `arXiv:2603.10556v1`, together with counterexamples and
repairs for Example 1, Example 3, Lemma 7, and Lemma 8. Examples 4–6 of Section 3 appear in
`BianchiniExamples.lean`.

## Main declarations

- `ex1Dist`, `not_triangle_ex1Dist`, `not_isSuperMetric_ex1Dist`, `isSuperMetric_ex1Dist_Icc`:
  Example 1 (`sn-article.tex:331-342`), disproving the super-metric property on $[0, \infty)$
  and recording the $s = 4$ super-metric on $[0, 1]$.
- `ex2Seq`, `Ex2Carrier`, `ex2S`, `ex2T`, `not_isSBContraction_ex2T`, `isSFContractionWith_ex2T`:
  Example 2 (`sn-article.tex:402-484`), separating $S^F$-contractions from $S^B$-contractions.
- `Ex3Carrier`, `ex3Dist`, `ex3T`, `ex3S`, `ex3Omega`, `not_isSuperMetric_ex3Dist`,
  `ex3_contraction_ineq`, `ex3_iterate_tendsto_zero`: Example 3 (`sn-article.tex:638-804`),
  disproving the super-metric claim while verifying the contraction inequality and orbit limit.
- `exists_isSFContraction_not_isAsymptoticallyRegular`,
  `exists_isAsymptoticallyRegular_not_convergent`: counterexamples to Lemmas 7 and 8.

## Source correspondence

- `sn-article.tex`:
  - Section 1 (`L331-342`): Example 1.
  - Section 2 (`L402-484`, `L506-595`, `L638-804`): Examples 2–3, Lemmas 7 and 8.

## Implementation notes

- Example 1 (`sn-article.tex:332`) states $W = [0, \infty)$ instead of $W = [0, 1]$: for any
  $s \in \mathbb{R}$, taking $\zeta = 2s + 4$, $x_n = 1/(n+1)$, $y_n = 0$ violates the
  super-metric triangle inequality (`not_isSuperMetric_ex1Dist`), whereas $W = [0, 1]$ holds
  with $s = 4$ (`isSuperMetric_ex1Dist_Icc`).
- Example 3 (`sn-article.tex:649`) claims $([0, 1], \eth, s)$ is a super-metric space, which
  fails at $\zeta = 0$, $x_n = 1/(n+2)^2$, $y_n = 1/2$ (`not_isSuperMetric_ex3Dist`).
- Lemma 7 (`sn-article.tex:506`) and Lemma 8 (`sn-article.tex:547`) fail without uniformity /
  summability hypotheses (`exists_isSFContraction_not_isAsymptoticallyRegular`,
  `exists_isAsymptoticallyRegular_not_convergent`).
-/

public section

open Filter Function Set PaperLib
open scoped Topology

namespace Papers.arxiv_2603_10556

/-! ### Example 1 (`sn-article.tex:331-342`) -/

section Example1

/-- Piecewise distance on $W = [0, \infty)$ in Example 1 (`sn-article.tex:334-339`). -/
@[expose]
noncomputable def ex1Dist (x y : Set.Ici (0 : ℝ)) : ℝ :=
  if x = y then 0
  else if x.1 ≠ 0 ∧ y.1 ≠ 0 then (x.1 + y.1) / (1 + x.1 + y.1)
  else max (x.1 / 2) (y.1 / 2)

/-- Unfolding identity for `ex1Dist`. -/
lemma ex1Dist_def (x y : Set.Ici (0 : ℝ)) :
    ex1Dist x y =
      if x = y then 0
      else if x.1 ≠ 0 ∧ y.1 ≠ 0 then (x.1 + y.1) / (1 + x.1 + y.1)
      else max (x.1 / 2) (y.1 / 2) := rfl

/-- Evaluation formula for `ex1Dist`. -/
@[simp, grind =]
lemma ex1Dist_apply (x y : Set.Ici (0 : ℝ)) :
    ex1Dist x y =
      if x = y then 0
      else if x.1 ≠ 0 ∧ y.1 ≠ 0 then (x.1 + y.1) / (1 + x.1 + y.1)
      else max (x.1 / 2) (y.1 / 2) := rfl

/-- Example 1 violates the ordinary triangle inequality at $1/10$, $2/10$, and $0$. -/
theorem not_triangle_ex1Dist :
    ∃ x y z : Set.Ici (0 : ℝ), ex1Dist x z + ex1Dist z y < ex1Dist x y := by
  let a : Set.Ici (0 : ℝ) := ⟨1 / 10, by norm_num⟩
  let b : Set.Ici (0 : ℝ) := ⟨2 / 10, by norm_num⟩
  let z : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have haz : a ≠ z := by intro h; have := congrArg Subtype.val h; norm_num [a, z] at this
  have hzb : z ≠ b := by intro h; have := congrArg Subtype.val h; norm_num [z, b] at this
  have hab : a ≠ b := by intro h; have := congrArg Subtype.val h; norm_num [a, b] at this
  refine ⟨a, b, z, ?_⟩
  simp only [ex1Dist_apply, haz, hzb, hab, ↓reduceIte]
  norm_num [a, b, z]

/-- Erratum disproof for Example 1 (`sn-article.tex:332`): on $W = [0, \infty)$, `ex1Dist` is
not a super-metric for any $s \in \mathbb{R}$, as witnessed by $\zeta = 2s + 4$,
$x_n = 1/(n + 1)$, and $y_n = 0$. -/
theorem not_isSuperMetric_ex1Dist : ∀ s : ℝ, ¬ SuperMetric.IsSuperMetric s ex1Dist := by
  intro s hd
  have hs1 : 1 ≤ s := hd.one_le
  let ζ : Set.Ici (0 : ℝ) := ⟨2 * s + 4, Set.mem_Ici.mpr (by linarith)⟩
  let x : ℕ → Set.Ici (0 : ℝ) := fun n ↦
    ⟨1 / ((n : ℝ) + 1), Set.mem_Ici.mpr (by positivity)⟩
  let y : ℕ → Set.Ici (0 : ℝ) := fun _ ↦ ⟨0, le_rfl⟩
  have hxy : Tendsto (fun n ↦ ex1Dist (x n) (y n)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / 2) atTop (nhds 0) := by
      simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    refine h0.congr fun n ↦ ?_
    have hne : x n ≠ y n := by
      intro h
      have hval : 1 / ((n : ℝ) + 1) = 0 := congrArg Subtype.val h
      exact absurd hval (by positivity)
    simp only [ex1Dist_apply, hne, ↓reduceIte, y, ne_eq, not_true_eq_false, and_false, zero_div]
    exact (max_eq_left (by positivity)).symm
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ex1Dist (x n) ζ) := by
    refine ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    have hxpos : (x n).1 ≠ 0 := by dsimp [x]; positivity
    have hζpos : ζ.1 ≠ 0 := by dsimp [ζ]; linarith
    have hne : x n ≠ ζ := by
      intro h
      have hval := congrArg Subtype.val h
      have h1 : (x n).1 ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by positivity)
      dsimp [ζ] at hval
      linarith
    simp only [ex1Dist_apply, hne, ↓reduceIte, hxpos, hζpos, ne_eq, not_false_eq_true, and_self]
    change (1 / ((n : ℝ) + 1) + (2 * s + 4)) / (1 + 1 / ((n : ℝ) + 1) + (2 * s + 4)) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨hbdd_y, hlim⟩ := hd.2.2.2.2 ζ x y hxy hbdd
  have hy_eq : (fun n ↦ ex1Dist (y n) ζ) = fun _ ↦ s + 2 := by
    ext n
    have hne : y n ≠ ζ := by
      intro h
      have hval := congrArg Subtype.val h
      dsimp [y, ζ] at hval
      linarith
    simp only [ex1Dist_apply, hne, ↓reduceIte, y, ne_eq, not_true_eq_false, false_and, zero_div]
    rw [max_eq_right (by dsimp [ζ]; linarith)]
    dsimp [ζ]
    ring
  have hlim_y : limsup (fun n ↦ ex1Dist (y n) ζ) atTop = s + 2 := by
    rw [hy_eq, limsup_const]
  have hlim_x : limsup (fun n ↦ ex1Dist (x n) ζ) atTop ≤ 1 := by
    refine limsup_le_of_le ⟨0, fun a ha ↦ ?_⟩ ?_
    · obtain ⟨n, hn⟩ := eventually_atTop.mp ha
      exact (hd.nonneg _ _).trans (hn n le_rfl)
    · refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
      have hxpos : (x n).1 ≠ 0 := by dsimp [x]; positivity
      have hζpos : ζ.1 ≠ 0 := by dsimp [ζ]; linarith
      have hne : x n ≠ ζ := by
        intro h
        have hval := congrArg Subtype.val h
        have h1 : (x n).1 ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)
        dsimp [ζ] at hval
        linarith
      simp only [ex1Dist_apply, hne, ↓reduceIte, hxpos, hζpos, ne_eq, not_false_eq_true, and_self]
      change (1 / ((n : ℝ) + 1) + (2 * s + 4)) / (1 + 1 / ((n : ℝ) + 1) + (2 * s + 4)) ≤ 1
      rw [div_le_one (by positivity)]
      linarith
  have hmul : s * limsup (fun n ↦ ex1Dist (x n) ζ) atTop ≤ s * 1 :=
    mul_le_mul_of_nonneg_left hlim_x (by linarith)
  linarith

/-- Repair for Example 1 (`\cite{super metric}`): restricted to $W = [0, 1]$,
`SuperMetric.karapinarKhojastehDist` is a super-metric with scaling constant $s = 4$. -/
theorem isSuperMetric_ex1Dist_Icc :
    SuperMetric.IsSuperMetric 4 SuperMetric.karapinarKhojastehDist :=
  SuperMetric.isSuperMetric_karapinarKhojastehDist

end Example1

/-! ### Example 2 (`sn-article.tex:402-484`) -/

section Example2

/-- Sequence $\xi_{n+1} = \sum_{k=1}^{n+1} k^3 = \left(\frac{(n+1)(n+2)}{2}\right)^2$ in
Example 2 (`sn-article.tex:406`). -/
@[expose]
noncomputable def ex2Seq (n : ℕ) : ℝ :=
  (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2

/-- Unfolding identity for `ex2Seq`. -/
lemma ex2Seq_def (n : ℕ) : ex2Seq n = (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 := rfl

/-- Evaluation formula for `ex2Seq`. -/
@[simp, grind =]
lemma ex2Seq_apply (n : ℕ) : ex2Seq n = (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 := rfl

private lemma ex2Seq_zero : ex2Seq 0 = 1 := by norm_num [ex2Seq]

private lemma ex2Seq_strictMono : StrictMono ex2Seq := by
  intro m n hmn
  have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have h1 : 0 < ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by positivity
  have h2 : ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 < ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
    nlinarith
  exact sq_lt_sq.mpr (by rw [abs_of_pos h1, abs_of_pos (h1.trans h2)]; exact h2)

private lemma one_le_ex2Seq (n : ℕ) : 1 ≤ ex2Seq n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ex2Seq_zero ▸ (ex2Seq_strictMono hn).le

private lemma ex2Seq_succ_sub (n : ℕ) : ex2Seq (n + 1) - ex2Seq n = ((n : ℝ) + 2) ^ 3 := by
  simp only [ex2Seq_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Subspace $W = \{\xi_n : n \ge 1\} \subset \mathbb{R}$ in Example 2. -/
noncomputable abbrev Ex2Carrier := Set.range ex2Seq

/-- The $n$-th sequence element as a point of `Ex2Carrier`. -/
@[expose]
noncomputable def ex2Elem (n : ℕ) : Ex2Carrier := ⟨ex2Seq n, ⟨n, rfl⟩⟩

private lemma ex2Elem_injective : Injective ex2Elem := by
  intro m n h
  exact ex2Seq_strictMono.injective (congrArg Subtype.val h)

private lemma ex2Elem_choose (x : Ex2Carrier) : ex2Elem x.2.choose = x :=
  Subtype.ext x.2.choose_spec

private lemma choose_ex2Elem (n : ℕ) : (ex2Elem n).2.choose = n :=
  ex2Elem_injective (ex2Elem_choose (ex2Elem n))

/-- Constant auxiliary function $S(\xi, \zeta) = 1$ in Example 2 (`sn-article.tex:417`). -/
@[expose]
noncomputable def ex2S (_ _ : Ex2Carrier) : Ex2Carrier := ex2Elem 0

/-- Backward shift $\Upsilon(\xi_1) = \xi_1$, $\Upsilon(\xi_{n+1}) = \xi_n$ in Example 2
(`sn-article.tex:420-421`). -/
@[expose]
noncomputable def ex2T (x : Ex2Carrier) : Ex2Carrier :=
  ex2Elem (x.2.choose - 1)

private lemma ex2T_ex2Elem (n : ℕ) : ex2T (ex2Elem n) = ex2Elem (n - 1) := by
  simp only [ex2T, choose_ex2Elem]

private lemma auxSum_ex2S (m n : ℕ) :
    auxSum (dist : Ex2Carrier → Ex2Carrier → ℝ) ex2S (ex2Elem m) (ex2Elem n) =
      (ex2Seq m - 1) + (ex2Seq n - 1) := by
  simp only [auxSum_apply, ex2S, Subtype.dist_eq, Real.dist_eq, ex2Elem, ex2Seq_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_ex2Seq m)),
    abs_of_nonneg (sub_nonneg.mpr (one_le_ex2Seq n))]

/-- Step 1 of Example 2 (`sn-article.tex:427-442`): `ex2T` is not an $S^B$-contraction. -/
theorem not_isSBContraction_ex2T :
    ¬ IsSBContraction (dist : Ex2Carrier → Ex2Carrier → ℝ) ex2S ex2T := by
  rintro ⟨β, hβ0, hβ1, hle⟩
  let N : ℕ := Nat.ceil (8 * β / (1 - β)) + 4
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hN_ge : 8 * β / (1 - β) ≤ (N : ℝ) := by
    have hceil : 8 * β / (1 - β) ≤ (Nat.ceil (8 * β / (1 - β)) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (8 * β / (1 - β)) : ℝ) ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    exact hceil.trans hcast
  have hineq := hle (ex2Elem (N + 1)) (ex2Elem 0)
  rw [ex2T_ex2Elem, ex2T_ex2Elem] at hineq
  simp only [Nat.add_sub_cancel, Nat.zero_sub, auxSum_ex2S, ex2Seq_zero, sub_self, add_zero]
    at hineq
  have hdiff := ex2Seq_succ_sub N
  have hseq_lb : ((N : ℝ) + 2) ^ 4 ≤ 8 * (ex2Seq N - 1) := by
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by
      have hcn : (0 : ℝ) ≤ (Nat.ceil (8 * β / (1 - β)) : ℝ) := Nat.cast_nonneg _
      dsimp [N]; push_cast; linarith
    have h8 : 8 * (ex2Seq N - 1) = 2 * ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 2) ^ 2 - 8 := by
      simp only [ex2Seq_apply]; ring
    have hsq : ((N : ℝ) + 2) ^ 2 + 8 ≤ 2 * ((N : ℝ) + 1) ^ 2 := by nlinarith
    have hpos2 : 0 ≤ ((N : ℝ) + 2) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hsq hpos2
    linarith [show (((N : ℝ) + 2) ^ 2 + 8) * ((N : ℝ) + 2) ^ 2 =
      ((N : ℝ) + 2) ^ 4 + 8 * ((N : ℝ) + 2) ^ 2 by ring,
      show (36 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 by nlinarith]
  have hβN : 8 * β ≤ (1 - β) * (N : ℝ) := (div_le_iff₀' h1β).mp hN_ge
  have hN2 : 8 * β < (1 - β) * ((N : ℝ) + 2) := by nlinarith
  have hcube : β * ((N : ℝ) + 2) ^ 3 < (1 - β) * (ex2Seq N - 1) := by
    have hpos3 : 0 < ((N : ℝ) + 2) ^ 3 := pow_pos (by positivity) 3
    have hm1 : 8 * β * ((N : ℝ) + 2) ^ 3 < ((1 - β) * ((N : ℝ) + 2)) * ((N : ℝ) + 2) ^ 3 :=
      mul_lt_mul_of_pos_right hN2 hpos3
    have hm2 : (1 - β) * ((N : ℝ) + 2) ^ 4 ≤ (1 - β) * (8 * (ex2Seq N - 1)) :=
      mul_le_mul_of_nonneg_left hseq_lb h1β.le
    linarith [show ((1 - β) * ((N : ℝ) + 2)) * ((N : ℝ) + 2) ^ 3 = (1 - β) * ((N : ℝ) + 2) ^ 4 by
      ring, show 8 * β * ((N : ℝ) + 2) ^ 3 = 8 * (β * ((N : ℝ) + 2) ^ 3) by ring,
      show (1 - β) * (8 * (ex2Seq N - 1)) = 8 * ((1 - β) * (ex2Seq N - 1)) by ring]
  have hβdiff : β * (ex2Seq (N + 1) - 1) = β * (ex2Seq N - 1) + β * ((N : ℝ) + 2) ^ 3 := by
    linear_combination β * hdiff
  have h1β_eq : (1 - β) * (ex2Seq N - 1) = (ex2Seq N - 1) - β * (ex2Seq N - 1) := by ring
  linarith

/-- Step 2 of Example 2 (`sn-article.tex:447-483`): `ex2T` is an $(S^F, 27)$-contraction with
$F(t) = \ln t + t$. -/
theorem isSFContractionWith_ex2T :
    IsSFContractionWith (dist : Ex2Carrier → Ex2Carrier → ℝ) ex2S wardowskiF2 27 ex2T := by
  refine ⟨isWardowskiFunction_wardowskiF2, by norm_num, fun x y hne ↦ ?_⟩
  rw [← ex2Elem_choose x, ← ex2Elem_choose y] at hne ⊢
  generalize x.2.choose = m at hne ⊢
  generalize y.2.choose = n at hne ⊢
  wlog hnm : n ≤ m generalizing m n
  · have hne' : auxSum (dist : Ex2Carrier → Ex2Carrier → ℝ) ex2S
        (ex2T (ex2Elem n)) (ex2T (ex2Elem m)) ≠ 0 := by
      simp only [auxSum_apply, add_comm] at hne ⊢
      exact hne
    have hres := this n m hne' (le_of_not_ge hnm)
    simp only [auxSum_apply, add_comm] at hres ⊢
    exact hres
  rw [ex2T_ex2Elem, ex2T_ex2Elem, auxSum_ex2S] at hne ⊢
  rw [auxSum_ex2S]
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm0 : m - 1 = 0 := by omega
    have hn0 : n - 1 = 0 := by omega
    simp [hm0, hn0] at hne
  have hm1 : 1 ≤ m := by omega
  have hA_pos : 0 < (ex2Seq (m - 1) - 1) + (ex2Seq (n - 1) - 1) := by
    have h1 : 1 < ex2Seq (m - 1) := ex2Seq_zero ▸ ex2Seq_strictMono (by omega)
    linarith [one_le_ex2Seq (n - 1)]
  have hdiff_m : ex2Seq m - ex2Seq (m - 1) = (((m - 1 : ℕ) : ℝ) + 2) ^ 3 := by
    have h := ex2Seq_succ_sub (m - 1)
    rwa [Nat.sub_add_cancel hm1] at h
  have hstep27 : 27 + ((ex2Seq (m - 1) - 1) + (ex2Seq (n - 1) - 1)) ≤
      (ex2Seq m - 1) + (ex2Seq n - 1) := by
    have hm1_ge : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
    have hm_ge3 : (3 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 2 := by linarith
    have h27 : (27 : ℝ) ≤ (((m - 1 : ℕ) : ℝ) + 2) ^ 3 := by
      nlinarith [sq_nonneg (((m - 1 : ℕ) : ℝ) + 2)]
    have hn_mono : ex2Seq (n - 1) ≤ ex2Seq n := ex2Seq_strictMono.monotone (Nat.sub_le n 1)
    linarith
  have hB_pos : 0 < (ex2Seq m - 1) + (ex2Seq n - 1) := by linarith
  refine ⟨hB_pos.ne', ?_⟩
  simp only [wardowskiF2_apply]
  have hlog : Real.log ((ex2Seq (m - 1) - 1) + (ex2Seq (n - 1) - 1)) ≤
      Real.log ((ex2Seq m - 1) + (ex2Seq n - 1)) :=
    Real.log_le_log hA_pos (by linarith)
  linarith

end Example2

/-! ### Example 3 (`sn-article.tex:638-804`) -/

section Example3

/-- Ambient interval $W = [0, 1]$ in Example 3 (`sn-article.tex:639`). -/
abbrev Ex3Carrier := Set.Icc (0 : ℝ) 1

/-- Piecewise distance $\eth$ on $[0, 1]$ in Example 3 (`sn-article.tex:641-647`), symmetrized
off the diagonal. -/
@[expose]
noncomputable def ex3Dist (x y : Ex3Carrier) : ℝ :=
  if x = y then 0
  else if x.1 = 0 then y.1
  else if y.1 = 0 then x.1
  else if x.1 = 1 then 1 - y.1 / 2
  else if y.1 = 1 then 1 - x.1 / 2
  else x.1 * y.1

/-- Unfolding identity for `ex3Dist`. -/
lemma ex3Dist_def (x y : Ex3Carrier) :
    ex3Dist x y =
      if x = y then 0
      else if x.1 = 0 then y.1
      else if y.1 = 0 then x.1
      else if x.1 = 1 then 1 - y.1 / 2
      else if y.1 = 1 then 1 - x.1 / 2
      else x.1 * y.1 := rfl

private lemma ex3Dist_self (x : Ex3Carrier) : ex3Dist x x = 0 := by simp [ex3Dist]

private lemma ex3Dist_zero_left {y : Ex3Carrier} (hy0 : y.1 ≠ 0) :
    ex3Dist ⟨0, le_rfl, zero_le_one⟩ y = y.1 := by
  have hne : (⟨0, le_rfl, zero_le_one⟩ : Ex3Carrier) ≠ y := fun h ↦
    hy0 (congrArg Subtype.val h).symm
  unfold ex3Dist
  simp only [hne, ↓reduceIte]

private lemma ex3Dist_zero_right {x : Ex3Carrier} (hx0 : x.1 ≠ 0) :
    ex3Dist x ⟨0, le_rfl, zero_le_one⟩ = x.1 := by
  have hne : x ≠ (⟨0, le_rfl, zero_le_one⟩ : Ex3Carrier) := fun h ↦
    hx0 (congrArg Subtype.val h)
  unfold ex3Dist
  simp only [hne, hx0, ↓reduceIte]

private lemma ex3Dist_one_left {y : Ex3Carrier} (hy0 : y.1 ≠ 0) (hy1 : y.1 ≠ 1) :
    ex3Dist ⟨1, zero_le_one, le_rfl⟩ y = 1 - y.1 / 2 := by
  have hne : (⟨1, zero_le_one, le_rfl⟩ : Ex3Carrier) ≠ y := fun h ↦
    hy1 (congrArg Subtype.val h).symm
  unfold ex3Dist
  simp only [hne, one_ne_zero, hy0, ↓reduceIte]

private lemma ex3Dist_one_right {x : Ex3Carrier} (hx0 : x.1 ≠ 0) (hx1 : x.1 ≠ 1) :
    ex3Dist x ⟨1, zero_le_one, le_rfl⟩ = 1 - x.1 / 2 := by
  have hne : x ≠ (⟨1, zero_le_one, le_rfl⟩ : Ex3Carrier) := fun h ↦
    hx1 (congrArg Subtype.val h)
  unfold ex3Dist
  simp only [hne, hx0, one_ne_zero, hx1, ↓reduceIte]

private lemma ex3Dist_open {x y : Ex3Carrier} (hxy : x ≠ y)
    (hx0 : x.1 ≠ 0) (hx1 : x.1 ≠ 1) (hy0 : y.1 ≠ 0) (hy1 : y.1 ≠ 1) :
    ex3Dist x y = x.1 * y.1 := by
  unfold ex3Dist
  simp only [hxy, hx0, hy0, hx1, hy1, ↓reduceIte]

/-- Self-map $\Upsilon(\xi) = \xi / 4$ on $[0, 1)$, $\Upsilon(1) = 1 / 8$ in Example 3
(`sn-article.tex:653-655`). -/
@[expose]
noncomputable def ex3T (x : Ex3Carrier) : Ex3Carrier :=
  if x.1 < 1 then ⟨x.1 / 4, by linarith [x.2.1], by linarith [x.2.2]⟩
  else ⟨1 / 8, by norm_num, by norm_num⟩

/-- Midpoint auxiliary function $S(\xi, \zeta) = (\xi + \zeta) / 2$ in Example 3
(`sn-article.tex:659`). -/
@[expose]
noncomputable def ex3S (x y : Ex3Carrier) : Ex3Carrier :=
  ⟨(x.1 + y.1) / 2, by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩

/-- Contraction margin $\omega_0 = \frac{4\sqrt{2}}{\sqrt{5}} - 1$ in Example 3
(`sn-article.tex:782`). -/
@[expose]
noncomputable def ex3Omega : ℝ := 4 * Real.sqrt 2 / Real.sqrt 5 - 1

/-- Positivity of $\omega_0 = \frac{4\sqrt{2}}{\sqrt{5}} - 1$. -/
theorem ex3Omega_pos : 0 < ex3Omega := by
  dsimp [ex3Omega]
  rw [sub_pos, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 2]

/-- Erratum disproof for Example 3 (`sn-article.tex:649`): `ex3Dist` is not a super-metric for
any $s \in \mathbb{R}$, as witnessed by $\zeta = 0$, $x_n = 1/(n+2)^2$, and $y_n = 1/2$. -/
theorem not_isSuperMetric_ex3Dist : ∀ s : ℝ, ¬ SuperMetric.IsSuperMetric s ex3Dist := by
  intro s hd
  let ζ : Ex3Carrier := ⟨0, le_rfl, zero_le_one⟩
  let x : ℕ → Ex3Carrier := fun n ↦
    ⟨1 / ((n : ℝ) + 2) ^ 2, Set.mem_Icc.mpr ⟨by positivity,
      div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩⟩
  let y : ℕ → Ex3Carrier := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  have hx_lt_y : ∀ n : ℕ, (x n).1 < (y n).1 := fun n ↦ by
    dsimp [x, y]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hx_pos : ∀ n : ℕ, 0 < (x n).1 := fun n ↦ by dsimp [x]; positivity
  have hx_lt_one : ∀ n : ℕ, (x n).1 < 1 := fun n ↦ (hx_lt_y n).trans (by norm_num)
  have h1_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun n ↦ ?_
    dsimp [Function.comp_def]
    push_cast
    ring
  have hxy : Tendsto (fun n ↦ ex3Dist (x n) (y n)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2 * (1 / 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * (1 / ((n : ℝ) + 2))) atTop
          (nhds 0) := by
        simpa only [zero_mul] using h1_tend.mul h1_tend
      simpa only [zero_mul, one_div, mul_inv_rev, sq] using hsq.mul_const (1 / 2 : ℝ)
    refine h0.congr fun n ↦ ?_
    have hne : x n ≠ y n := fun h ↦ (hx_lt_y n).ne (congrArg Subtype.val h)
    rw [ex3Dist_open hne (hx_pos n).ne' (hx_lt_one n).ne (by norm_num) (by norm_num)]
  have hxζ : Tendsto (fun n ↦ ex3Dist (x n) ζ) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) atTop (nhds 0) := by
      simpa only [zero_mul, sq, one_div, mul_inv_rev] using h1_tend.mul h1_tend
    refine h0.congr fun n ↦ ?_
    exact (ex3Dist_zero_right (hx_pos n).ne').symm
  have hyζ := hd.tendsto_right_of_tendsto_zero hxy hxζ
  have hy_const : (fun n ↦ ex3Dist (y n) ζ) = fun _ ↦ (1 / 2 : ℝ) := by
    ext n
    exact ex3Dist_zero_right (by norm_num)
  rw [hy_const] at hyζ
  exact absurd (tendsto_nhds_unique hyζ tendsto_const_nhds) (by norm_num)

private lemma ex3_case_zero_open {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ex3Omega + wardowskiF3 (y * (4 + y) / 32) ≤ wardowskiF3 (y * (1 + y) / 2) := by
  simp only [ex3Omega, wardowskiF3_apply]
  have h1y_pos : 0 < 1 + y := by linarith
  have h4y_pos : 0 < 4 + y := by linarith
  have hL_eq : Real.sqrt (y * (4 + y) / 32) =
      Real.sqrt y * Real.sqrt (4 + y) / (4 * Real.sqrt 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hy0.le,
      show (32 : ℝ) = 16 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR_eq : Real.sqrt (y * (1 + y) / 2) =
      Real.sqrt y * Real.sqrt (1 + y) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hy0.le]
  rw [hL_eq, hR_eq]
  have hsqrt_y : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsqrt_1y : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr h1y_pos
  have hsqrt_4y : 0 < Real.sqrt (4 + y) := Real.sqrt_pos.mpr h4y_pos
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq1y : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt h1y_pos.le
  have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
  have h_goal : 4 / Real.sqrt 5 - 1 / Real.sqrt 2 ≤
      4 / (Real.sqrt y * Real.sqrt (4 + y)) - 1 / (Real.sqrt y * Real.sqrt (1 + y)) := by
    have hg1_gt1 : 1 < 4 / Real.sqrt 5 - 1 / Real.sqrt 2 := by
      have h5_lt : Real.sqrt 5 < 9 / 4 := by nlinarith [Real.sqrt_nonneg 5]
      have h2_gt : 7 / 5 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      have h1 : 16 / 9 < 4 / Real.sqrt 5 := by
        rw [div_lt_div_iff₀ (by norm_num) hsqrt_5]; linarith
      have h2 : 1 / Real.sqrt 2 < 5 / 7 := by
        rw [div_lt_div_iff₀ hsqrt_2 (by norm_num)]; linarith
      linarith
    have hsub_y : (1 - y) / 2 < (1 - Real.sqrt y) * (4 / Real.sqrt 5 - 1 / Real.sqrt 2) := by
      have hsy_lt1 : Real.sqrt y < 1 := by nlinarith [Real.sqrt_nonneg y]
      have h1 : (1 - y) / 2 < 1 - Real.sqrt y := by nlinarith
      nlinarith
    have hdiff_g : (4 / Real.sqrt 5 - 1 / Real.sqrt 2) -
        (4 / Real.sqrt (4 + y) - 1 / Real.sqrt (1 + y)) < (1 - y) / 2 := by
      have h4y_lt5 : Real.sqrt (4 + y) < Real.sqrt 5 :=
        Real.sqrt_lt_sqrt h4y_pos.le (by linarith)
      have h1y_gt1 : 1 < Real.sqrt (1 + y) := by
        have := Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 + y)
        rwa [Real.sqrt_one] at this
      have h2_gt1 : 1 < Real.sqrt 2 := by
        have := Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
        rwa [Real.sqrt_one] at this
      have hterm1 : 0 < 4 / Real.sqrt (4 + y) - 4 / Real.sqrt 5 := by
        rw [sub_pos]; exact div_lt_div_of_pos_left (by norm_num) hsqrt_4y h4y_lt5
      have hterm2 : 1 / Real.sqrt (1 + y) - 1 / Real.sqrt 2 < (1 - y) / 2 := by
        have hid : 1 / Real.sqrt (1 + y) - 1 / Real.sqrt 2 =
            (1 - y) / (Real.sqrt (1 + y) * Real.sqrt 2 * (Real.sqrt 2 + Real.sqrt (1 + y))) := by
          field_simp
          nlinarith
        have hden : 2 < Real.sqrt (1 + y) * Real.sqrt 2 * (Real.sqrt 2 + Real.sqrt (1 + y)) := by
          have h12 : 1 < Real.sqrt (1 + y) * Real.sqrt 2 := by nlinarith
          have hsum2 : 2 < Real.sqrt 2 + Real.sqrt (1 + y) := by linarith
          nlinarith
        rw [hid, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hpos_rhs : (4 / Real.sqrt 5 - 1 / Real.sqrt 2) * Real.sqrt y <
        4 / Real.sqrt (4 + y) - 1 / Real.sqrt (1 + y) := by nlinarith
    have hrew : 4 / (Real.sqrt y * Real.sqrt (4 + y)) - 1 / (Real.sqrt y * Real.sqrt (1 + y)) =
        (4 / Real.sqrt (4 + y) - 1 / Real.sqrt (1 + y)) / Real.sqrt y := by ring
    rw [hrew, le_div_iff₀ hsqrt_y]
    exact hpos_rhs.le
  have hmul2 : Real.sqrt 2 * (4 / Real.sqrt 5 - 1 / Real.sqrt 2) ≤
      Real.sqrt 2 *
        (4 / (Real.sqrt y * Real.sqrt (4 + y)) - 1 / (Real.sqrt y * Real.sqrt (1 + y))) :=
    mul_le_mul_of_nonneg_left h_goal hsqrt_2.le
  have h_lhs_eq : Real.sqrt 2 * (4 / Real.sqrt 5 - 1 / Real.sqrt 2) =
      4 * Real.sqrt 2 / Real.sqrt 5 - 1 := by
    rw [mul_sub, mul_one_div, div_self hsqrt_2.ne']; ring
  have h_rhs_eq : Real.sqrt 2 *
      (4 / (Real.sqrt y * Real.sqrt (4 + y)) - 1 / (Real.sqrt y * Real.sqrt (1 + y))) =
      -1 / (Real.sqrt y * Real.sqrt (1 + y) / Real.sqrt 2) -
        -1 / (Real.sqrt y * Real.sqrt (4 + y) / (4 * Real.sqrt 2)) := by
    field_simp
    ring
  linarith

private lemma ex3_case_open_open {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hy1 : y < 1)
    (hxy : x < y) :
    ex3Omega + wardowskiF3 ((x + y) ^ 2 / 32) ≤ wardowskiF3 ((x + y) ^ 2 / 2) := by
  simp only [ex3Omega, wardowskiF3_apply]
  have hs_pos : 0 < x + y := by linarith
  have hs_lt2 : x + y < 2 := by linarith
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hL : Real.sqrt ((x + y) ^ 2 / 32) = (x + y) / (4 * Real.sqrt 2) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs_pos.le,
      show (32 : ℝ) = 16 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR : Real.sqrt ((x + y) ^ 2 / 2) = (x + y) / Real.sqrt 2 := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs_pos.le]
  rw [hL, hR]
  have hdiff : -1 / ((x + y) / Real.sqrt 2) - -1 / ((x + y) / (4 * Real.sqrt 2)) =
      3 * Real.sqrt 2 / (x + y) := by field_simp; ring
  have hlb : 3 * Real.sqrt 2 / 2 ≤ 3 * Real.sqrt 2 / (x + y) :=
    div_le_div_of_nonneg_left (by positivity) hs_pos hs_lt2.le
  have h5_gt2 : 2 < Real.sqrt 5 := by
    have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 5]
  have h2_le2 : Real.sqrt 2 ≤ 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have h5_bound : 4 * Real.sqrt 2 / Real.sqrt 5 ≤ 4 * Real.sqrt 2 / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h5_gt2.le
  linarith

private lemma ex3_case_zero_one :
    ex3Omega + wardowskiF3 (9 / 128) ≤ wardowskiF3 (5 / 4) := by
  simp only [ex3Omega, wardowskiF3_apply]
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hL : Real.sqrt (9 / 128) = 3 / (8 * Real.sqrt 2) := by
    rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (128 : ℝ) = 64 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR : Real.sqrt (5 / 4) = Real.sqrt 5 / 2 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hL, hR]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_gt : 7 / 5 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h5_gt : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h1 : (4 * Real.sqrt 2 + 2) / Real.sqrt 5 < 4 := by
    rw [div_lt_iff₀ hsqrt_5]; linarith
  have h2 : -1 / (3 / (8 * Real.sqrt 2)) = -(8 * Real.sqrt 2 / 3) := by field_simp
  have h3 : -1 / (Real.sqrt 5 / 2) = -(2 / Real.sqrt 5) := by field_simp
  rw [h2, h3]
  have h4 : (4 * Real.sqrt 2 + 2) / Real.sqrt 5 = 4 * Real.sqrt 2 / Real.sqrt 5 + 2 / Real.sqrt 5 :=
    by ring
  linarith

private lemma ex3_case_open_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ex3Omega + wardowskiF3 ((1 + 2 * x) ^ 2 / 128) ≤
      wardowskiF3 ((3 + x + 2 * x ^ 2) / 4) := by
  simp only [ex3Omega, wardowskiF3_apply]
  have h12x : 0 < 1 + 2 * x := by linarith
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hL : Real.sqrt ((1 + 2 * x) ^ 2 / 128) = (1 + 2 * x) / (8 * Real.sqrt 2) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h12x.le,
      show (128 : ℝ) = 64 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hL]
  have hL_lt : -1 / ((1 + 2 * x) / (8 * Real.sqrt 2)) < -(8 * Real.sqrt 2 / 3) := by
    have hrew : -1 / ((1 + 2 * x) / (8 * Real.sqrt 2)) = -(8 * Real.sqrt 2 / (1 + 2 * x)) := by
      field_simp
    rw [hrew, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left (by positivity) h12x (by linarith)
  have hR_gt : -(2 / Real.sqrt 3) < -1 / Real.sqrt ((3 + x + 2 * x ^ 2) / 4) := by
    have hsqrt_gt : Real.sqrt 3 / 2 < Real.sqrt ((3 + x + 2 * x ^ 2) / 4) := by
      rw [← show Real.sqrt (3 / 4) = Real.sqrt 3 / 2 by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    have hrew : -1 / Real.sqrt ((3 + x + 2 * x ^ 2) / 4) =
        -(1 / Real.sqrt ((3 + x + 2 * x ^ 2) / 4)) := by ring
    rw [hrew, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) hsqrt_3]
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_gt : 7 / 5 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h3_gt : 17 / 10 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have h5_gt : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5_b : 4 * Real.sqrt 2 / Real.sqrt 5 < 3 := by rw [div_lt_iff₀ hsqrt_5]; linarith
  have h3_b : 2 / Real.sqrt 3 < 20 / 17 := by
    rw [div_lt_div_iff₀ hsqrt_3 (by norm_num)]; linarith
  linarith

/-- Contraction inequality in Example 3 (`sn-article.tex:669-785`) for all pairs with nonzero
post-image auxiliary sum. -/
theorem ex3_contraction_ineq (x y : Ex3Carrier)
    (hne : auxSum ex3Dist ex3S (ex3T x) (ex3T y) ≠ 0) :
    ex3Omega + wardowskiF3 (auxSum ex3Dist ex3S (ex3T x) (ex3T y)) ≤
      wardowskiF3 (auxSum ex3Dist ex3S x y) := by
  have hxy_ne : x ≠ y := by
    rintro rfl
    apply hne
    have hS : ex3S (ex3T x) (ex3T x) = ex3T x := by ext; dsimp [ex3S]; ring
    simp [auxSum_apply, hS, ex3Dist_self]
  wlog hlt : x.1 < y.1 generalizing x y
  · have hgt : y.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hxy_ne (Subtype.ext h.symm)
    have hS1 : ex3S x y = ex3S y x := by ext; dsimp [ex3S]; ring
    have hS2 : ex3S (ex3T x) (ex3T y) = ex3S (ex3T y) (ex3T x) := by ext; dsimp [ex3S]; ring
    have haux1 : auxSum ex3Dist ex3S x y = auxSum ex3Dist ex3S y x := by
      simp only [auxSum_apply, hS1]; ring
    have haux2 : auxSum ex3Dist ex3S (ex3T x) (ex3T y) = auxSum ex3Dist ex3S (ex3T y) (ex3T x) := by
      simp only [auxSum_apply, hS2]; ring
    have hne' : auxSum ex3Dist ex3S (ex3T y) (ex3T x) ≠ 0 := by rwa [← haux2]
    rw [haux1, haux2]
    exact this y x hne' hxy_ne.symm hgt
  have hx1 : x.1 < 1 := lt_of_lt_of_le hlt y.2.2
  by_cases hx0 : x.1 = 0
  · have hx_eq : x = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hx0
    subst hx_eq
    by_cases hy1 : y.1 = 1
    · have hy_eq : y = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hy1
      subst hy_eq
      have hS_eq : ex3S ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩ =
          ⟨1 / 2, by norm_num, by norm_num⟩ := by ext; dsimp [ex3S]; norm_num
      have hT0 : ex3T ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
        ext; simp [ex3T]
      have hT1 : ex3T ⟨1, zero_le_one, le_rfl⟩ = ⟨1 / 8, by norm_num, by norm_num⟩ := by
        ext; simp [ex3T]
      have hTS_eq : ex3S ⟨0, le_rfl, zero_le_one⟩ ⟨1 / 8, by norm_num, by norm_num⟩ =
          ⟨1 / 16, by norm_num, by norm_num⟩ := by ext; dsimp [ex3S]; norm_num
      have hR : auxSum ex3Dist ex3S ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩ = 5 / 4 := by
        rw [auxSum_apply, hS_eq, ex3Dist_zero_left (by norm_num),
          ex3Dist_one_left (by norm_num) (by norm_num)]
        norm_num
      have hL : auxSum ex3Dist ex3S (ex3T ⟨0, le_rfl, zero_le_one⟩)
          (ex3T ⟨1, zero_le_one, le_rfl⟩) = 9 / 128 := by
        rw [auxSum_apply, hT0, hT1, hTS_eq, ex3Dist_zero_left (by norm_num),
          ex3Dist_open (by intro h; have := congrArg Subtype.val h; norm_num at this)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      rw [hR, hL]
      exact ex3_case_zero_one
    · have hy0 : 0 < y.1 := hlt
      have hy_lt1 : y.1 < 1 := lt_of_le_of_ne y.2.2 hy1
      let m1 : Ex3Carrier := ⟨y.1 / 2, by linarith, by linarith⟩
      have hS_eq : ex3S ⟨0, le_rfl, zero_le_one⟩ y = m1 := by ext; dsimp [ex3S, m1]; ring
      have hT0 : ex3T ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩ := by ext; simp [ex3T]
      let ty : Ex3Carrier := ⟨y.1 / 4, by linarith, by linarith⟩
      have hTy : ex3T y = ty := by ext; simp [ex3T, hy_lt1, ty]
      let m2 : Ex3Carrier := ⟨y.1 / 8, by linarith, by linarith⟩
      have hTS_eq : ex3S ⟨0, le_rfl, zero_le_one⟩ ty = m2 := by ext; dsimp [ex3S, ty, m2]; ring
      have hR : auxSum ex3Dist ex3S ⟨0, le_rfl, zero_le_one⟩ y = y.1 * (1 + y.1) / 2 := by
        rw [auxSum_apply, hS_eq, ex3Dist_zero_left (by dsimp [m1]; linarith),
          ex3Dist_open (by intro h; have := congrArg Subtype.val h; dsimp [m1] at this; linarith)
            hy0.ne' hy_lt1.ne (by dsimp [m1]; linarith) (by dsimp [m1]; linarith)]
        dsimp [m1]; ring
      have hL : auxSum ex3Dist ex3S (ex3T ⟨0, le_rfl, zero_le_one⟩) (ex3T y) =
          y.1 * (4 + y.1) / 32 := by
        rw [auxSum_apply, hT0, hTy, hTS_eq, ex3Dist_zero_left (by dsimp [m2]; linarith),
          ex3Dist_open
            (by intro h; have := congrArg Subtype.val h; dsimp [ty, m2] at this; linarith)
            (by dsimp [ty]; linarith) (by dsimp [ty]; linarith)
            (by dsimp [m2]; linarith) (by dsimp [m2]; linarith)]
        dsimp [ty, m2]; ring
      rw [hR, hL]
      exact ex3_case_zero_open hy0 hy_lt1
  · have hx_pos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
    by_cases hy1 : y.1 = 1
    · have hy_eq : y = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hy1
      subst hy_eq
      let m1 : Ex3Carrier := ⟨(x.1 + 1) / 2, by linarith, by linarith⟩
      have hS_eq : ex3S x ⟨1, zero_le_one, le_rfl⟩ = m1 := by ext; dsimp [ex3S, m1]
      let tx : Ex3Carrier := ⟨x.1 / 4, by linarith, by linarith⟩
      have hTx : ex3T x = tx := by ext; simp [ex3T, hx1, tx]
      have hT1 : ex3T ⟨1, zero_le_one, le_rfl⟩ = ⟨1 / 8, by norm_num, by norm_num⟩ := by
        ext; simp [ex3T]
      have hx_half : x.1 ≠ 1 / 2 := by
        intro hhalf
        apply hne
        have heq_tx : ex3T x = ex3T ⟨1, zero_le_one, le_rfl⟩ := by
          ext; simp [ex3T, hhalf]; norm_num
        have hS : ex3S (ex3T x) (ex3T ⟨1, zero_le_one, le_rfl⟩) = ex3T x := by
          ext; rw [heq_tx]; dsimp [ex3S]; ring
        rw [auxSum_apply, hS, heq_tx, ex3Dist_self, add_zero]
      let m2 : Ex3Carrier := ⟨(1 + 2 * x.1) / 16, by linarith, by linarith⟩
      have hTS_eq : ex3S tx ⟨1 / 8, by norm_num, by norm_num⟩ = m2 := by
        ext; dsimp [ex3S, tx, m2]; ring
      have hR : auxSum ex3Dist ex3S x ⟨1, zero_le_one, le_rfl⟩ =
          (3 + x.1 + 2 * x.1 ^ 2) / 4 := by
        rw [auxSum_apply, hS_eq,
          ex3Dist_open (by intro h; have := congrArg Subtype.val h; dsimp [m1] at this; linarith)
            hx_pos.ne' hx1.ne (by dsimp [m1]; linarith) (by dsimp [m1]; linarith),
          ex3Dist_one_left (by dsimp [m1]; linarith) (by dsimp [m1]; linarith)]
        dsimp [m1]; ring
      have hL : auxSum ex3Dist ex3S (ex3T x) (ex3T ⟨1, zero_le_one, le_rfl⟩) =
          (1 + 2 * x.1) ^ 2 / 128 := by
        rw [auxSum_apply, hTx, hT1, hTS_eq,
          ex3Dist_open
            (by intro h; have := congrArg Subtype.val h; dsimp [tx, m2] at this; apply hx_half
                linarith)
            (by dsimp [tx]; linarith) (by dsimp [tx]; linarith)
            (by dsimp [m2]; linarith) (by dsimp [m2]; linarith),
          ex3Dist_open
            (by intro h; have := congrArg Subtype.val h; dsimp [m2] at this; apply hx_half
                linarith)
            (by norm_num) (by norm_num) (by dsimp [m2]; linarith) (by dsimp [m2]; linarith)]
        dsimp [tx, m2]; ring
      rw [hR, hL]
      exact ex3_case_open_one hx_pos hx1
    · have hy_pos : 0 < y.1 := hx_pos.trans hlt
      have hy_lt1 : y.1 < 1 := lt_of_le_of_ne y.2.2 hy1
      let m1 : Ex3Carrier := ⟨(x.1 + y.1) / 2, by linarith, by linarith⟩
      have hS_eq : ex3S x y = m1 := by ext; dsimp [ex3S, m1]
      let tx : Ex3Carrier := ⟨x.1 / 4, by linarith, by linarith⟩
      let ty : Ex3Carrier := ⟨y.1 / 4, by linarith, by linarith⟩
      have hTx : ex3T x = tx := by ext; simp [ex3T, hx1, tx]
      have hTy : ex3T y = ty := by ext; simp [ex3T, hy_lt1, ty]
      let m2 : Ex3Carrier := ⟨(x.1 + y.1) / 8, by linarith, by linarith⟩
      have hTS_eq : ex3S tx ty = m2 := by ext; dsimp [ex3S, tx, ty, m2]; ring
      have hR : auxSum ex3Dist ex3S x y = (x.1 + y.1) ^ 2 / 2 := by
        rw [auxSum_apply, hS_eq,
          ex3Dist_open (by intro h; have := congrArg Subtype.val h; dsimp [m1] at this; linarith)
            hx_pos.ne' hx1.ne (by dsimp [m1]; linarith) (by dsimp [m1]; linarith),
          ex3Dist_open (by intro h; have := congrArg Subtype.val h; dsimp [m1] at this; linarith)
            hy_pos.ne' hy_lt1.ne (by dsimp [m1]; linarith) (by dsimp [m1]; linarith)]
        dsimp [m1]; ring
      have hL : auxSum ex3Dist ex3S (ex3T x) (ex3T y) = (x.1 + y.1) ^ 2 / 32 := by
        rw [auxSum_apply, hTx, hTy, hTS_eq,
          ex3Dist_open
            (by intro h; have := congrArg Subtype.val h; dsimp [tx, m2] at this; linarith)
            (by dsimp [tx]; linarith) (by dsimp [tx]; linarith)
            (by dsimp [m2]; linarith) (by dsimp [m2]; linarith),
          ex3Dist_open
            (by intro h; have := congrArg Subtype.val h; dsimp [ty, m2] at this; linarith)
            (by dsimp [ty]; linarith) (by dsimp [ty]; linarith)
            (by dsimp [m2]; linarith) (by dsimp [m2]; linarith)]
        dsimp [tx, ty, m2]; ring
      rw [hR, hL]
      exact ex3_case_open_open hx_pos hy_pos hy_lt1 hlt

private lemma ex3T_iterate_bound (u : Ex3Carrier) (n : ℕ) :
    (ex3T^[n + 1] u).1 ≤ (1 / 4 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp only [zero_add, iterate_one, pow_zero, ex3T]
    split_ifs <;> linarith [u.2.2]
  | succ k ih =>
    rw [iterate_succ_apply' ex3T (k + 1) u]
    have hlt1 : (ex3T^[k + 1] u).1 < 1 := by
      have hp : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rcases eq_or_lt_of_le ih with heq | hlt
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [zero_add, iterate_one, ex3T]
          split_ifs <;> linarith [u.2.2]
        · have : (1 / 4 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk0
          linarith
      · exact hlt.trans_le hp
    simp only [ex3T, hlt1, ↓reduceIte, pow_succ]
    linarith

private lemma ex3Dist_zero_bound (u : Ex3Carrier) (k : ℕ) :
    0 ≤ ex3Dist (ex3T^[k + 1] u) ⟨0, le_rfl, zero_le_one⟩ ∧
      ex3Dist (ex3T^[k + 1] u) ⟨0, le_rfl, zero_le_one⟩ ≤ (1 / 4 : ℝ) ^ k := by
  have hb := ex3T_iterate_bound u k
  by_cases h0 : (ex3T^[k + 1] u).1 = 0
  · have heq : ex3T^[k + 1] u = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
    rw [heq, ex3Dist_self]
    exact ⟨le_rfl, pow_nonneg (by norm_num) k⟩
  · rw [ex3Dist_zero_right h0]
    exact ⟨(ex3T^[k + 1] u).2.1, hb⟩

/-- Orbit convergence to $0$ in Example 3 (`sn-article.tex:787-803`). -/
theorem ex3_iterate_tendsto_zero (u : Ex3Carrier) :
    SuperMetric.ConvergesTo ex3Dist (fun n ↦ ex3T^[n] u) ⟨0, le_rfl, zero_le_one⟩ := by
  rw [SuperMetric.convergesTo_iff]
  have hgeom : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n - 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_sub_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm]
    exact (ex3Dist_zero_bound u k).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm]
    simp only [Nat.add_sub_cancel]
    exact (ex3Dist_zero_bound u k).2

end Example3

/-! ### Errata Counterexamples for Lemmas 7 and 8 -/

section ErrataCounterexamples

private def asymPt (n : ℕ) : ℕ := 2 * n

private def asymMid (m n : ℕ) : ℕ :=
  2 * ((min m n + max m n) * (min m n + max m n + 1) + min m n) + 1

private lemma asymPt_ne_asymMid (k m n : ℕ) : asymPt k ≠ asymMid m n := by
  dsimp [asymPt, asymMid]; omega

private lemma asymPt_injective : Injective asymPt := fun _ _ h ↦ by
  dsimp [asymPt] at h; omega

private lemma asymMid_inj {m1 n1 m2 n2 : ℕ} (h1 : m1 ≠ n1) (h2 : m2 ≠ n2)
    (heq : asymMid m1 n1 = asymMid m2 n2) :
    (m1 = m2 ∧ n1 = n2) ∨ (m1 = n2 ∧ n1 = m2) := by
  set a1 := min m1 n1
  set b1 := max m1 n1
  set s1 := a1 + b1
  set a2 := min m2 n2
  set b2 := max m2 n2
  set s2 := a2 + b2
  have ha1 : a1 < s1 := by dsimp [s1, a1, b1]; omega
  have ha2 : a2 < s2 := by dsimp [s2, a2, b2]; omega
  have hraw : s1 * (s1 + 1) + a1 = s2 * (s2 + 1) + a2 := by
    have hmul : 2 * (s1 * (s1 + 1) + a1) + 1 = 2 * (s2 * (s2 + 1) + a2) + 1 := heq
    omega
  have hs_eq : s1 = s2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : s1 + 1 ≤ s2 := hlt
      nlinarith
    · have : s2 + 1 ≤ s1 := hgt
      nlinarith
  have ha_eq : a1 = a2 := by rw [hs_eq] at hraw; omega
  have hb_eq : b1 = b2 := by
    have : a1 + b1 = a2 + b2 := hs_eq
    omega
  dsimp [a1, b1, a2, b2] at ha_eq hb_eq
  omega

private def IsAsymEdge (x y : ℕ) : Prop :=
  ∃ m n : ℕ, m ≠ n ∧
    ((x = asymPt m ∧ y = asymMid m n) ∨ (y = asymPt m ∧ x = asymMid m n))

private lemma isAsymEdge_symm {x y : ℕ} (h : IsAsymEdge x y) : IsAsymEdge y x := by
  obtain ⟨m, n, hmn, h1 | h2⟩ := h
  · exact ⟨m, n, hmn, Or.inr h1⟩
  · exact ⟨m, n, hmn, Or.inl h2⟩

private lemma isAsymEdge_unique {x y m1 n1 m2 n2 : ℕ} (h1 : m1 ≠ n1) (h2 : m2 ≠ n2)
    (e1 : (x = asymPt m1 ∧ y = asymMid m1 n1) ∨ (y = asymPt m1 ∧ x = asymMid m1 n1))
    (e2 : (x = asymPt m2 ∧ y = asymMid m2 n2) ∨ (y = asymPt m2 ∧ x = asymMid m2 n2)) :
    min m1 n1 = min m2 n2 := by
  rcases e1 with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩ <;> rcases e2 with ⟨hx2, hy2⟩ | ⟨hy2, hx2⟩
  · have hm : m1 = m2 := asymPt_injective (hx1.symm.trans hx2)
    rcases asymMid_inj h1 h2 (hy1.symm.trans hy2) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hm]
    · rw [min_comm]
  · exact absurd (hx1.symm.trans hx2) (asymPt_ne_asymMid _ _ _)
  · exact absurd (hy1.symm.trans hy2) (asymPt_ne_asymMid _ _ _)
  · have hm : m1 = m2 := asymPt_injective (hy1.symm.trans hy2)
    rcases asymMid_inj h1 h2 (hx1.symm.trans hx2) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hm]
    · rw [min_comm]

private noncomputable def asymEdgeRank (x y : ℕ) : ℕ := by
  classical
  exact if h : IsAsymEdge x y then min h.choose h.choose_spec.choose else 0

private lemma asymEdgeRank_eq_of_witness {x y m n : ℕ} (hmn : m ≠ n)
    (he : (x = asymPt m ∧ y = asymMid m n) ∨ (y = asymPt m ∧ x = asymMid m n)) :
    asymEdgeRank x y = min m n := by
  classical
  have h : IsAsymEdge x y := ⟨m, n, hmn, he⟩
  simp only [asymEdgeRank, h, ↓reduceDIte]
  exact isAsymEdge_unique h.choose_spec.choose_spec.1 hmn h.choose_spec.choose_spec.2 he

private lemma asymEdgeRank_symm (x y : ℕ) : asymEdgeRank x y = asymEdgeRank y x := by
  classical
  simp only [asymEdgeRank]
  split_ifs with h1 h2 h2
  · have he2 : (x = asymPt h2.choose ∧ y = asymMid h2.choose h2.choose_spec.choose) ∨
        (y = asymPt h2.choose ∧ x = asymMid h2.choose h2.choose_spec.choose) := by
      rcases h2.choose_spec.choose_spec.2 with a | b
      · exact Or.inr a
      · exact Or.inl b
    exact isAsymEdge_unique h1.choose_spec.choose_spec.1 h2.choose_spec.choose_spec.1
      h1.choose_spec.choose_spec.2 he2
  · exact absurd (isAsymEdge_symm h1) h2
  · exact absurd (isAsymEdge_symm h2) h1
  · rfl

private noncomputable def asymDist (x y : ℕ) : ℝ := by
  classical
  exact if x = y then 0
    else if IsAsymEdge x y then (1 / 2 : ℝ) ^ (asymEdgeRank x y + 1)
    else 1

private lemma asymDist_nonneg (x y : ℕ) : 0 ≤ asymDist x y := by
  classical
  unfold asymDist
  split_ifs <;> positivity

private lemma asymDist_eq_zero_iff (x y : ℕ) : asymDist x y = 0 ↔ x = y := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [asymDist, h]⟩
  by_contra hne
  unfold asymDist at h
  split_ifs at h with h1
  · have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (asymEdgeRank x y + 1) := by positivity
    linarith
  · exact one_ne_zero h

private lemma asymDist_symm (x y : ℕ) : asymDist x y = asymDist y x := by
  classical
  unfold asymDist
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte, asymEdgeRank_symm x y]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (isAsymEdge_symm h1) h2
    · exact absurd (isAsymEdge_symm h2) h1
    · rfl

private lemma asymDist_pt_mid {m n : ℕ} (hmn : m ≠ n) :
    asymDist (asymPt m) (asymMid m n) = (1 / 2 : ℝ) ^ (min m n + 1) := by
  classical
  have hne : asymPt m ≠ asymMid m n := asymPt_ne_asymMid m m n
  have he : IsAsymEdge (asymPt m) (asymMid m n) := ⟨m, n, hmn, Or.inl ⟨rfl, rfl⟩⟩
  unfold asymDist
  simp only [hne, ↓reduceIte, he, asymEdgeRank_eq_of_witness hmn (Or.inl ⟨rfl, rfl⟩)]

private lemma asymDist_pt_pt {m n : ℕ} (hmn : m ≠ n) :
    asymDist (asymPt m) (asymPt n) = 1 := by
  classical
  have hne : asymPt m ≠ asymPt n := fun h ↦ hmn (asymPt_injective h)
  have hnot : ¬ IsAsymEdge (asymPt m) (asymPt n) := by
    rintro ⟨a, b, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact absurd h (asymPt_ne_asymMid _ _ _)
  unfold asymDist
  simp only [hne, ↓reduceIte, hnot]

private lemma asymDist_eq_one_of_ne {u ζ : ℕ} (hne : u ≠ ζ) (hnot : ¬ IsAsymEdge u ζ) :
    asymDist u ζ = 1 := by
  classical
  unfold asymDist
  simp only [hne, ↓reduceIte, hnot]

private lemma asymMid_gt_of_ne {m n : ℕ} (hmn : m ≠ n) : m < asymMid m n := by
  have hs1 : 1 ≤ min m n + max m n := by omega
  have hm_le : m ≤ min m n + max m n := by omega
  have hprod : min m n + max m n ≤ (min m n + max m n) * (min m n + max m n + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  dsimp [asymMid]
  omega

private lemma asymDist_isSuperMetric : SuperMetric.IsSuperMetric 1 asymDist := by
  classical
  refine ⟨le_rfl, asymDist_nonneg, asymDist_eq_zero_iff, asymDist_symm, ?_⟩
  intro ζ x y hxy hbdd
  have hε_pos : 0 < (1 / 2 : ℝ) ^ (ζ + 1) := by positivity
  have hev : ∀ᶠ k in atTop, asymDist (y k) ζ = asymDist (x k) ζ := by
    filter_upwards [hxy.eventually (gt_mem_nhds hε_pos)] with k hk
    by_cases heq : x k = y k
    · rw [heq]
    · unfold asymDist at hk
      simp only [heq, ↓reduceIte] at hk
      split_ifs at hk with hedge
      · have hrank : ζ < asymEdgeRank (x k) (y k) := by
          by_contra hle
          have hle1 : asymEdgeRank (x k) (y k) + 1 ≤ ζ + 1 := by omega
          have hpow : (1 / 2 : ℝ) ^ (ζ + 1) ≤
              (1 / 2 : ℝ) ^ (asymEdgeRank (x k) (y k) + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hle1
          linarith
        obtain ⟨m, n, hmn, hw⟩ := hedge
        rw [asymEdgeRank_eq_of_witness hmn hw] at hrank
        have hm_gt : ζ < m := lt_of_lt_of_le hrank (min_le_left m n)
        have hpt_gt : ζ < asymPt m := by dsimp [asymPt]; omega
        have hmid_gt : ζ < asymMid m n := lt_trans hm_gt (asymMid_gt_of_ne hmn)
        have hx_gt : ζ < x k := by rcases hw with ⟨hx, _⟩ | ⟨_, hx⟩ <;> rw [hx] <;> assumption
        have hy_gt : ζ < y k := by rcases hw with ⟨_, hy⟩ | ⟨hy, _⟩ <;> rw [hy] <;> assumption
        have hx_not : ¬ IsAsymEdge (x k) ζ := by
          rintro ⟨m', n', hmn', ⟨hx', hζ'⟩ | ⟨hζ', hx'⟩⟩
          · rcases hw with ⟨hx, _⟩ | ⟨_, hx⟩
            · have hm' : m' = m := asymPt_injective (hx'.symm.trans hx)
              have := asymMid_gt_of_ne hmn'
              dsimp [asymPt] at *; omega
            · exact asymPt_ne_asymMid _ _ _ (hx'.symm.trans hx)
          · rcases hw with ⟨hx, _⟩ | ⟨_, hx⟩
            · exact asymPt_ne_asymMid _ _ _ (hx.symm.trans hx')
            · rcases asymMid_inj hmn hmn' (hx.symm.trans hx') with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
              · dsimp [asymPt] at hζ'; omega
              · have hn_gt : ζ < n := lt_of_lt_of_le hrank (min_le_right m n)
                dsimp [asymPt] at hζ'; omega
        have hy_not : ¬ IsAsymEdge (y k) ζ := by
          rintro ⟨m', n', hmn', ⟨hy', hζ'⟩ | ⟨hζ', hy'⟩⟩
          · rcases hw with ⟨_, hy⟩ | ⟨hy, _⟩
            · exact asymPt_ne_asymMid _ _ _ (hy'.symm.trans hy)
            · have hm' : m' = m := asymPt_injective (hy'.symm.trans hy)
              have := asymMid_gt_of_ne hmn'
              dsimp [asymPt] at *; omega
          · rcases hw with ⟨_, hy⟩ | ⟨hy, _⟩
            · rcases asymMid_inj hmn hmn' (hy.symm.trans hy') with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
              · dsimp [asymPt] at hζ'; omega
              · have hn_gt : ζ < n := lt_of_lt_of_le hrank (min_le_right m n)
                dsimp [asymPt] at hζ'; omega
            · exact asymPt_ne_asymMid _ _ _ (hy.symm.trans hy')
        rw [asymDist_eq_one_of_ne hy_gt.ne' hy_not, asymDist_eq_one_of_ne hx_gt.ne' hx_not]
      · exfalso
        have hpow1 : (1 / 2 : ℝ) ^ (ζ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
  obtain ⟨B, hB⟩ := hbdd
  rw [Filter.eventually_map, eventually_atTop] at hB
  obtain ⟨N₁, hN₁⟩ := hB
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
  refine ⟨⟨B, eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ ?_⟩⟩, ?_⟩
  · dsimp only [Set.mem_ofPred_eq]
    rw [hN₂ k ((le_max_right _ _).trans hk)]
    exact hN₁ k ((le_max_left _ _).trans hk)
  · rw [limsup_congr hev, one_mul]

private def asymT (x : ℕ) : ℕ := asymPt (x / 2 + 1)

private def asymS (x y : ℕ) : ℕ :=
  if x = y then x
  else if x % 2 = 0 ∧ y % 2 = 0 then asymMid (x / 2) (y / 2)
  else asymPt (x + y + 1)

private lemma asym_auxSum_pt_pt {m n : ℕ} (hmn : m ≠ n) :
    auxSum asymDist asymS (asymPt m) (asymPt n) = (1 / 2 : ℝ) ^ (min m n) := by
  have hne : asymPt m ≠ asymPt n := fun h ↦ hmn (asymPt_injective h)
  have hS : asymS (asymPt m) (asymPt n) = asymMid m n := by
    unfold asymS asymPt
    have hne2 : 2 * m ≠ 2 * n := by omega
    have hmod : (2 * m) % 2 = 0 ∧ (2 * n) % 2 = 0 := by omega
    have hdiv1 : (2 * m) / 2 = m := by omega
    have hdiv2 : (2 * n) / 2 = n := by omega
    simp only [hne2, ↓reduceIte, hmod, and_self, hdiv1, hdiv2]
  have hmid_comm : asymMid m n = asymMid n m := by simp only [asymMid, min_comm, max_comm]
  rw [auxSum_apply, hS, asymDist_pt_mid hmn, hmid_comm, asymDist_pt_mid (Ne.symm hmn),
    min_comm n m, pow_succ']
  ring

private lemma asym_auxSum_odd {x y : ℕ} (hxy : x ≠ y) (hnot : ¬ (x % 2 = 0 ∧ y % 2 = 0)) :
    auxSum asymDist asymS x y = 2 := by
  have hS : asymS x y = asymPt (x + y + 1) := by
    unfold asymS
    simp only [hxy, ↓reduceIte, hnot]
  have hx_not : ¬ IsAsymEdge x (asymPt (x + y + 1)) := by
    rintro ⟨a, b, hab, ⟨_, h⟩ | ⟨h, hx⟩⟩
    · exact asymPt_ne_asymMid _ _ _ h
    · have ha : a = x + y + 1 := asymPt_injective h.symm
      have := asymMid_gt_of_ne hab
      omega
  have hy_not : ¬ IsAsymEdge y (asymPt (x + y + 1)) := by
    rintro ⟨a, b, hab, ⟨_, h⟩ | ⟨h, hy⟩⟩
    · exact asymPt_ne_asymMid _ _ _ h
    · have ha : a = x + y + 1 := asymPt_injective h.symm
      have := asymMid_gt_of_ne hab
      omega
  rw [auxSum_apply, hS, asymDist_eq_one_of_ne (by simp only [asymPt]; omega) hx_not,
    asymDist_eq_one_of_ne (by simp only [asymPt]; omega) hy_not]
  norm_num

/-- Erratum counterexample for Lemma 7 (`sn-article.tex:506-546`): there exists
a non-uniform super-metric space $(\mathbb{N}, d, 1)$ and an $S^F$-contraction $T : \mathbb{N} \to
\mathbb{N}$ that is not asymptotically regular. -/
theorem exists_isSFContraction_not_isAsymptoticallyRegular :
    ∃ (s : ℝ) (d : ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ) (F : ℝ → ℝ) (T : ℕ → ℕ),
      SuperMetric.IsSuperMetric s d ∧ IsSFContraction d S F T ∧ ¬ IsAsymptoticallyRegular d T := by
  refine ⟨1, asymDist, asymS, wardowskiF1, asymT, asymDist_isSuperMetric, ?_, ?_⟩
  · refine (isSFContraction_iff).mpr ⟨Real.log 2,
      (isSFContractionWith_log_iff asymDist_isSuperMetric).mpr
        ⟨Real.log_pos (by norm_num), fun x y ↦ ?_⟩⟩
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    by_cases hT : asymT x = asymT y
    · rw [auxSum_apply, hT]
      have hS : asymS (asymT y) (asymT y) = asymT y := by simp [asymS]
      rw [hS, (asymDist_eq_zero_iff _ _).mpr rfl, add_zero]
      exact mul_nonneg (by norm_num) (auxSum_nonneg asymDist_isSuperMetric asymS x y)
    · have hxy : x ≠ y := fun h ↦ hT (congrArg asymT h)
      have hdiv_ne : x / 2 + 1 ≠ y / 2 + 1 := fun h ↦ hT (congrArg asymPt h)
      rw [asymT, asymT, asym_auxSum_pt_pt hdiv_ne]
      by_cases heven : x % 2 = 0 ∧ y % 2 = 0
      · have hx_eq : x = asymPt (x / 2) := by dsimp [asymPt]; omega
        have hy_eq : y = asymPt (y / 2) := by dsimp [asymPt]; omega
        have hxy_div : x / 2 ≠ y / 2 := by omega
        conv_rhs => rw [hx_eq, hy_eq, asym_auxSum_pt_pt hxy_div]
        have hmin : min (x / 2 + 1) (y / 2 + 1) = min (x / 2) (y / 2) + 1 := by omega
        rw [hmin, pow_succ']
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (min (x / 2) (y / 2))]
      · rw [asym_auxSum_odd hxy heven]
        have hmin_ge1 : 1 ≤ min (x / 2 + 1) (y / 2 + 1) := by omega
        calc (1 / 2 : ℝ) ^ min (x / 2 + 1) (y / 2 + 1)
            ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin_ge1
          _ ≤ (2 : ℝ)⁻¹ * 2 := by norm_num
  · intro hreg
    have h0 := hreg (asymPt 0)
    rw [isAsymptoticallyRegularAt_iff] at h0
    have hiter : ∀ n : ℕ, asymT^[n] (asymPt 0) = asymPt n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ih]
        dsimp [asymT, asymPt]
        omega
    have hconst : (fun n ↦ asymDist (asymT^[n] (asymPt 0)) (asymT^[n + 1] (asymPt 0))) =
        fun _ ↦ 1 := by
      ext n
      rw [hiter n, hiter (n + 1)]
      exact asymDist_pt_pt (by omega)
    rw [hconst] at h0
    exact absurd (tendsto_nhds_unique tendsto_const_nhds h0) one_ne_zero

private noncomputable def sqrtNatDist (m n : ℕ) : ℝ :=
  |Real.sqrt m - Real.sqrt n|

private lemma sqrtNatDist_nonneg (m n : ℕ) : 0 ≤ sqrtNatDist m n := abs_nonneg _

private lemma sqrtNatDist_eq_zero_iff (m n : ℕ) : sqrtNatDist m n = 0 ↔ m = n := by
  simp only [sqrtNatDist, abs_eq_zero, sub_eq_zero, Real.sqrt_inj (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), Nat.cast_inj]

private lemma sqrtNatDist_symm (m n : ℕ) : sqrtNatDist m n = sqrtNatDist n m := abs_sub_comm _ _

private lemma sqrtNatDist_triangle (a b c : ℕ) :
    sqrtNatDist a c ≤ sqrtNatDist a b + sqrtNatDist b c :=
  abs_sub_le _ _ _

private lemma sqrtNatDist_isSuperMetric : SuperMetric.IsSuperMetric 1 sqrtNatDist := by
  refine ⟨le_rfl, sqrtNatDist_nonneg, sqrtNatDist_eq_zero_iff, sqrtNatDist_symm, ?_⟩
  intro ζ x y hxy hbdd
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hxy.eventually (gt_mem_nhds zero_lt_one))
  have hbdd_y : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ sqrtNatDist (y n) ζ) := by
    refine ⟨B + 1, eventually_atTop.mpr ⟨max N₀ N₁, fun n hn ↦ ?_⟩⟩
    calc sqrtNatDist (y n) ζ
        ≤ sqrtNatDist (y n) (x n) + sqrtNatDist (x n) ζ := sqrtNatDist_triangle _ _ _
      _ = sqrtNatDist (x n) (y n) + sqrtNatDist (x n) ζ := by rw [sqrtNatDist_symm]
      _ ≤ 1 + B := add_le_add (hN₁ n ((le_max_right _ _).trans hn)).le
          (hN₀ n ((le_max_left _ _).trans hn))
      _ = B + 1 := add_comm _ _
  refine ⟨hbdd_y, ?_⟩
  rw [one_mul]
  simp only [limsup_eq]
  refine le_csInf ⟨B, hB⟩ fun a ha ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine csInf_le ⟨0, fun r hr ↦ ?_⟩ ?_
  · obtain ⟨n, hn⟩ := eventually_atTop.mp hr
    exact (sqrtNatDist_nonneg _ _).trans (hn n le_rfl)
  · filter_upwards [ha, hxy.eventually (gt_mem_nhds hε)] with n h1 h2
    calc sqrtNatDist (y n) ζ
        ≤ sqrtNatDist (y n) (x n) + sqrtNatDist (x n) ζ := sqrtNatDist_triangle _ _ _
      _ = sqrtNatDist (x n) (y n) + sqrtNatDist (x n) ζ := by rw [sqrtNatDist_symm]
      _ ≤ ε + a := add_le_add h2.le h1
      _ = a + ε := add_comm _ _

private lemma sqrtNatDist_isComplete : SuperMetric.IsComplete sqrtNatDist := by
  intro x hx
  have hx' := (sqrtNatDist_isSuperMetric.isCauchySeq_iff_forall_lt.mp hx).2
  obtain ⟨N, hN⟩ := hx' 1 zero_lt_one
  let B : ℕ := Nat.ceil (Real.sqrt (x N) + 1) ^ 2
  have hle_B : ∀ n ≥ N, x n ≤ B := fun n hn ↦ by
    have hd : |Real.sqrt (x n) - Real.sqrt (x N)| < 1 := hN n hn N le_rfl
    have hsqrt_le : Real.sqrt (x n) ≤ Real.sqrt (x N) + 1 := by
      linarith [(le_abs_self (Real.sqrt (x n) - Real.sqrt (x N))).trans_lt hd]
    have hceil : Real.sqrt (x n) ≤ (Nat.ceil (Real.sqrt (x N) + 1) : ℝ) :=
      hsqrt_le.trans (Nat.le_ceil _)
    have hsq : (x n : ℝ) ≤ (B : ℝ) := by
      dsimp [B]; push_cast
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (x n)), Real.sqrt_nonneg (x n)]
    exact_mod_cast hsq
  let M : ℕ := max B ((Finset.range (N + 1)).sup x)
  have hx_le_M : ∀ n : ℕ, x n ≤ M := fun n ↦ by
    by_cases hn : n ≤ N
    · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · exact (hle_B n (le_of_not_ge hn)).trans (le_max_left _ _)
  let ε₀ : ℝ := Real.sqrt (M + 1) - Real.sqrt M
  have hε₀_pos : 0 < ε₀ :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_self M))
  have hgap : ∀ a b : ℕ, a ≤ M → b ≤ M → a ≠ b → ε₀ ≤ sqrtNatDist a b := by
    intro a b ha hb hab
    wlog hlt : a < b generalizing a b
    · rw [sqrtNatDist_symm]
      exact this b a hb ha hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    have h1 : Real.sqrt (a + 1) ≤ Real.sqrt b :=
      Real.sqrt_le_sqrt (by exact_mod_cast hlt)
    have hstep_ge : ε₀ ≤ Real.sqrt (a + 1) - Real.sqrt a := by
      have hpos_a : 0 < Real.sqrt (a + 1) + Real.sqrt a := by
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < a + 1 by positivity), Real.sqrt_nonneg a]
      have hpos_M : 0 < Real.sqrt (M + 1) + Real.sqrt M := by
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < M + 1 by positivity), Real.sqrt_nonneg M]
      have hid_a : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ a + 1 by positivity),
          Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) a)]
      have hid_M : ε₀ * (Real.sqrt (M + 1) + Real.sqrt M) = 1 := by
        dsimp [ε₀]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ M + 1 by positivity),
          Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)]
      have hsum_le : Real.sqrt (a + 1) + Real.sqrt a ≤ Real.sqrt (M + 1) + Real.sqrt M :=
        add_le_add (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ ha))
          (Real.sqrt_le_sqrt (by exact_mod_cast ha))
      nlinarith
    have hsub_nonneg : 0 ≤ Real.sqrt b - Real.sqrt a :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hlt.le))
    dsimp [sqrtNatDist]
    rw [abs_sub_comm, abs_of_nonneg hsub_nonneg]
    linarith
  obtain ⟨N₂, hN₂⟩ := hx' ε₀ hε₀_pos
  refine ⟨x N₂, ?_⟩
  rw [SuperMetric.convergesTo_iff]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₂, fun n hn ↦ ?_⟩)
  have heq : x n = x N₂ := by
    by_contra hne
    exact not_lt_of_ge (hgap (x n) (x N₂) (hx_le_M n) (hx_le_M N₂) hne) (hN₂ n hn N₂ le_rfl)
  dsimp only
  rw [heq, (sqrtNatDist_eq_zero_iff _ _).mpr rfl]

/-- Erratum counterexample for Lemma 8 (`sn-article.tex:547-595`): there
exists a complete super-metric space $(\mathbb{N}, d, 1)$ and an asymptotically regular map
$T : \mathbb{N} \to \mathbb{N}$ whose Picard orbit diverges. -/
theorem exists_isAsymptoticallyRegular_not_convergent :
    ∃ (s : ℝ) (d : ℕ → ℕ → ℝ) (T : ℕ → ℕ) (x₀ : ℕ),
      SuperMetric.IsSuperMetric s d ∧ SuperMetric.IsComplete d ∧
        IsAsymptoticallyRegular d T ∧
        ∀ l : ℕ, ¬ SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l := by
  refine ⟨1, sqrtNatDist, (· + 1), 0, sqrtNatDist_isSuperMetric, sqrtNatDist_isComplete,
    fun x₀ ↦ ?_, fun l hl ↦ ?_⟩
  · rw [isAsymptoticallyRegularAt_iff]
    have hiter : ∀ n : ℕ, ((· + 1) : ℕ → ℕ)^[n] x₀ = x₀ + n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih]; omega
    have hbound : ∀ n : ℕ, 1 ≤ n →
        sqrtNatDist (((· + 1) : ℕ → ℕ)^[n] x₀) (((· + 1) : ℕ → ℕ)^[n + 1] x₀) ≤
          1 / Real.sqrt n := fun n hn ↦ by
      rw [hiter n, hiter (n + 1)]
      dsimp [sqrtNatDist]
      rw [show (x₀ + (n + 1) : ℕ) = x₀ + n + 1 by omega]
      have hpos : 0 < Real.sqrt (x₀ + n + 1 : ℕ) + Real.sqrt (x₀ + n : ℕ) := by
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < (x₀ + n + 1 : ℕ) by positivity),
          Real.sqrt_nonneg (x₀ + n : ℕ)]
      have hsub : 0 ≤ Real.sqrt (x₀ + n + 1 : ℕ) - Real.sqrt (x₀ + n : ℕ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (x₀ + n)))
      rw [abs_sub_comm, abs_of_nonneg hsub]
      have hsq1 : Real.sqrt (x₀ + n + 1 : ℕ) * Real.sqrt (x₀ + n + 1 : ℕ) = (x₀ + n + 1 : ℕ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hsq2 : Real.sqrt (x₀ + n : ℕ) * Real.sqrt (x₀ + n : ℕ) = (x₀ + n : ℕ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hid : (Real.sqrt (x₀ + n + 1 : ℕ) - Real.sqrt (x₀ + n : ℕ)) *
          (Real.sqrt (x₀ + n + 1 : ℕ) + Real.sqrt (x₀ + n : ℕ)) = 1 := by
        calc (Real.sqrt (x₀ + n + 1 : ℕ) - Real.sqrt (x₀ + n : ℕ)) *
              (Real.sqrt (x₀ + n + 1 : ℕ) + Real.sqrt (x₀ + n : ℕ))
            = Real.sqrt (x₀ + n + 1 : ℕ) * Real.sqrt (x₀ + n + 1 : ℕ) -
                Real.sqrt (x₀ + n : ℕ) * Real.sqrt (x₀ + n : ℕ) := by ring
          _ = ((x₀ + n + 1 : ℕ) : ℝ) - ((x₀ + n : ℕ) : ℝ) := by rw [hsq1, hsq2]
          _ = 1 := by push_cast; ring
      have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hle_sum : Real.sqrt n ≤ Real.sqrt (x₀ + n + 1 : ℕ) + Real.sqrt (x₀ + n : ℕ) := by
        have h1 : Real.sqrt n ≤ Real.sqrt (x₀ + n : ℕ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_left n x₀)
        linarith [Real.sqrt_nonneg (x₀ + n + 1 : ℕ)]
      rw [le_div_iff₀ hsqrt_n]
      nlinarith
    have h0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (eventually_atTop.mpr ⟨0, fun n _ ↦ sqrtNatDist_nonneg _ _⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ hbound n hn⟩)
  · rw [SuperMetric.convergesTo_iff] at hl
    have hiter : ∀ n : ℕ, ((· + 1) : ℕ → ℕ)^[n] 0 = n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', ih]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds zero_lt_one))
    let M : ℕ := max N (Nat.ceil (Real.sqrt l + 1) ^ 2 + 1)
    have hd := hN M (le_max_left _ _)
    rw [hiter M] at hd
    dsimp [sqrtNatDist] at hd
    have hsqrt_lt : Real.sqrt M < Real.sqrt l + 1 := by
      linarith [(le_abs_self (Real.sqrt M - Real.sqrt l)).trans_lt hd]
    have hceil : Real.sqrt M < (Nat.ceil (Real.sqrt l + 1) : ℝ) :=
      hsqrt_lt.trans_le (Nat.le_ceil _)
    have hsq : (M : ℝ) < (Nat.ceil (Real.sqrt l + 1) ^ 2 : ℕ) := by
      push_cast
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M), Real.sqrt_nonneg M]
    have hM_lt : M < Nat.ceil (Real.sqrt l + 1) ^ 2 := by exact_mod_cast hsq
    have hM_ge : Nat.ceil (Real.sqrt l + 1) ^ 2 + 1 ≤ M := le_max_right _ _
    omega

end ErrataCounterexamples

end Papers.arxiv_2603_10556
