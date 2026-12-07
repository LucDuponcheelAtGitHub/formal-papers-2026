module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawon Pratiher, "A Simple Trigonometric
   Classification of Quintic Roots", arXiv:2603.28352v1, https://arxiv.org/abs/2603.28352v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2603_28352.Reduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exterior Root Analysis and Critical-Point Bounds for the Reduced Quintic

Formalizes Sections 2.5 and 3 of Sawon Pratiher, *"A Simple Trigonometric Classification of
Quintic Roots"* (`arXiv:2603.28352`): third-derivative positivity outside $[-u, u]$, the bound of at
most three roots on each exterior half-line $(u, \infty)$ and $(-\infty, -u)$, intermediate-value
detection of exterior roots from boundary signs of $f(0)$ and $f(\pi)$, generic exterior root
counting under the at-most-one-root-per-half-line and non-vanishing boundary assumptions, the
critical-point quartic $g(x) = 80 x^4 - 60 x^2 + 2 \alpha x + (\beta + 5)$, the upper bounds of
four interior critical points in $(0, \pi)$ and five zeros in $[0, \pi]$, and the global amplitude
bound $|f(\theta) - \gamma| \le |\alpha| + |\beta| + 1$.

## Main declarations

* `Papers.«arxiv-2603.28352».derivative_three_depressedQuintic`,
  `Papers.«arxiv-2603.28352».eval_derivative_three_depressedQuintic_pos`: explicit formula
  $P'''(t) = 60 t^2 + 6 m$ and strict positivity $P'''(t) > 0$ for $|t| > u$ when $m < 0$.
* `Papers.«arxiv-2603.28352».card_roots_Ioi_depressedQuintic_le_three`,
  `Papers.«arxiv-2603.28352».card_roots_Iio_depressedQuintic_le_three`,
  `Papers.«arxiv-2603.28352».ncard_rootSet_Ioi_depressedQuintic_le_three`,
  `Papers.«arxiv-2603.28352».ncard_rootSet_Iio_depressedQuintic_le_three`: Rolle-type upper bound of
  at most three roots (counted with or without multiplicity) on each exterior half-line
  $(u, \infty)$ and $(-\infty, -u)$.
* `Papers.«arxiv-2603.28352».exists_root_Ioi_of_quinticTrigF_zero_lt_zero`,
  `Papers.«arxiv-2603.28352».exists_root_Iio_of_quinticTrigF_pi_gt_zero`: unconditional
  intermediate-value existence of exterior roots when $f(0) < 0$ or $f(\pi) > 0$.
* `Papers.«arxiv-2603.28352».counterexample_exterior_right_pos_f_zero`,
  `Papers.«arxiv-2603.28352».counterexample_exterior_left_neg_f_pi`,
  `Papers.«arxiv-2603.28352».counterexample_exterior_boundary_zero`: explicit counterexamples at
  $m = -5$, $n = 0$, $p = -336$, $q = \pm 702$ (where $f(0) = 11 > 0$ or $f(\pi) = -11 < 0$ yet
  two exterior roots exist) and at $(m, n, p, q) = (-5, 0, -116, 240)$ (where $f(0) = 0$ yet a
  unique exterior root $t = 3 > 2$ exists).
* `Papers.«arxiv-2603.28352».exteriorPosRootCount`,
  `Papers.«arxiv-2603.28352».exteriorNegRootCount`, `Papers.«arxiv-2603.28352».exteriorRootCount`,
  `Papers.«arxiv-2603.28352».exteriorPosRootCount_eq_one_iff_of_le_one`,
  `Papers.«arxiv-2603.28352».exteriorNegRootCount_eq_one_iff_of_le_one`,
  `Papers.«arxiv-2603.28352».exteriorRootCount_eq_indicators`: generic exterior root counts in
  terms of the boundary indicators $\mathbf{1}_{f(0) < 0}$ and $\mathbf{1}_{f(\pi) > 0}$.
* `Papers.«arxiv-2603.28352».hasDerivAt_trigF`, `Papers.«arxiv-2603.28352».deriv_trigF`,
  `Papers.«arxiv-2603.28352».sin_five_mul_eq`, `Papers.«arxiv-2603.28352».critPoly`,
  `Papers.«arxiv-2603.28352».deriv_trigF_eq_neg_sin_mul_eval_critPoly`,
  `Papers.«arxiv-2603.28352».deriv_trigF_eq_zero_iff`: derivative of $f(\theta)$, Chebyshev-II
  factorization $\sin(5\theta) = \sin\theta \cdot U_4(\cos\theta)$, and reduction of interior
  critical points in $(0, \pi)$ to roots of the critical-point quartic $g(\cos\theta) = 0$.
* `Papers.«arxiv-2603.28352».critSet_trigF_finite`,
  `Papers.«arxiv-2603.28352».ncard_critSet_trigF_le_four`,
  `Papers.«arxiv-2603.28352».zeroSet_trigF_finite`,
  `Papers.«arxiv-2603.28352».ncard_zeroSet_trigF_le_five`: finiteness and upper bounds of at most
  four critical points in $(0, \pi)$ and at most five zeros in $[0, \pi]$.
* `Papers.«arxiv-2603.28352».abs_trigF_sub_gamma_le`: global bound
  $|f(\theta) - \gamma| \le |\alpha| + |\beta| + 1$.

## Source correspondence

`arXiv:2603.28352`:

* Section 2.5 (`\label{lem:Pppp}`, `\label{cor:ext_bound}`, `\label{prop:exterior}`,
  `\label{eq:Next}`): `derivative_three_depressedQuintic`,
  `eval_derivative_three_depressedQuintic_pos`, `card_roots_Ioi_depressedQuintic_le_three`,
  `card_roots_Iio_depressedQuintic_le_three`, `finite_rootSet_Ioi_depressedQuintic`,
  `ncard_rootSet_Ioi_depressedQuintic_le_three`, `finite_rootSet_Iio_depressedQuintic`,
  `ncard_rootSet_Iio_depressedQuintic_le_three`, `exists_root_Ioi_of_quinticTrigF_zero_lt_zero`,
  `exists_root_Iio_of_quinticTrigF_pi_gt_zero`, `counterexample_exterior_right_pos_f_zero`,
  `counterexample_exterior_left_neg_f_pi`, `counterexample_exterior_boundary_zero`,
  `exteriorPosRootCount`, `exteriorNegRootCount`, `exteriorRootCount`,
  `exteriorPosRootCount_eq_one_iff_of_le_one`, `exteriorNegRootCount_eq_one_iff_of_le_one`,
  `exteriorRootCount_eq_indicators`.
* Section 3 (`\label{eq:fprime}`, `\label{eq:gx}`, `\label{prop:crit_count}`,
  `\label{lem:fbound}`): `hasDerivAt_trigF`, `deriv_trigF`, `sin_five_mul_eq`, `critPoly`,
  `deriv_trigF_eq_neg_sin_mul_eval_critPoly`, `deriv_trigF_eq_zero_iff`, `critSet_trigF_finite`,
  `ncard_critSet_trigF_le_four`, `zeroSet_trigF_finite`, `ncard_zeroSet_trigF_le_five`,
  `abs_trigF_sub_gamma_le`.
-/

public section

namespace Papers.arxiv_2603_28352

open Polynomial

/-! ### Auxiliary Rolle-type Zero-Counting Helpers -/

private lemma sort_getElem_mono (S : Finset ℝ) {u v : ℕ}
    (hu : u < (S.sort (· ≤ ·)).length) (hv : v < (S.sort (· ≤ ·)).length) (huv : u ≤ v) :
    (S.sort (· ≤ ·))[u] ≤ (S.sort (· ≤ ·))[v] := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 (S.pairwise_sort (· ≤ ·))) u v hu hv hlt

private lemma count_bind_replicate_eq_zero {S : Finset ℝ} {x : ℝ} (hx : x ∉ S) (f : ℝ → ℕ) :
    Multiset.count x (S.val.bind fun r ↦ Multiset.replicate (f r) r) = 0 := by
  rw [Multiset.count_bind]
  change ∑ b ∈ S, Multiset.count x (Multiset.replicate (f b) b) = 0
  exact Finset.sum_eq_zero fun y hy ↦ by
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
    simp [Multiset.count_replicate, hyx]

private lemma exists_injOn_deriv_zero_between {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) {S : Finset ℝ}
    (hS_sub : ∀ x ∈ S, x ∈ Set.Icc a b) (hS_zero : ∀ x ∈ S, f x = 0) :
    ∃ g : Fin (S.card - 1) → ℝ, Function.Injective g ∧
      ∀ i, g i ∈ Set.Ioo a b ∧ deriv f (g i) = 0 ∧ g i ∉ S := by
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_pair : L.Pairwise (· < ·) := by
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij ↦ ?_
    have hne : L[i] ≠ L[j] := (List.nodup_iff_injective_getElem.1 (S.sort_nodup (· ≤ ·))).ne
      (Fin.ne_of_val_ne (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij.ne)
    exact lt_of_le_of_ne (sort_getElem_mono S hi hj hij.le) hne
  have hspec : ∀ i : Fin (S.card - 1),
      ∃ c ∈ Set.Ioo (L[i.1]'(by rw [hL_len]; omega)) (L[i.1 + 1]'(by rw [hL_len]; omega)),
        deriv f c = 0 := by
    intro i
    have hi0 : i.1 < L.length := by rw [hL_len]; omega
    have hi1 : i.1 + 1 < L.length := by rw [hL_len]; omega
    have hx₀_mem : L[i.1] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi0)
    have hx₁_mem : L[i.1 + 1] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi1)
    have hlt : L[i.1] < L[i.1 + 1] :=
      (List.pairwise_iff_getElem.1 hL_pair) i.1 (i.1 + 1) hi0 hi1 (by omega)
    have hsub : Set.Icc L[i.1] L[i.1 + 1] ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hS_sub _ hx₀_mem).1 (hS_sub _ hx₁_mem).2
    exact exists_deriv_eq_zero hlt (hcont.mono hsub)
      ((hS_zero _ hx₀_mem).trans (hS_zero _ hx₁_mem).symm)
  refine ⟨fun i ↦ (hspec i).choose, ?_, fun i ↦ ?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hi1 : i.1 + 1 < L.length := by rw [hL_len]; omega
      have hj0 : j.1 < L.length := by rw [hL_len]; omega
      have h1 := (hspec i).choose_spec.1.2
      have h2 := (hspec j).choose_spec.1.1
      have h3 : L[i.1 + 1] ≤ L[j.1] := sort_getElem_mono S hi1 hj0 (Nat.succ_le_of_lt hlt)
      linarith
    · rfl
    · have hj1 : j.1 + 1 < L.length := by rw [hL_len]; omega
      have hi0 : i.1 < L.length := by rw [hL_len]; omega
      have h1 := (hspec j).choose_spec.1.2
      have h2 := (hspec i).choose_spec.1.1
      have h3 : L[j.1 + 1] ≤ L[i.1] := sort_getElem_mono S hj1 hi0 (Nat.succ_le_of_lt hgt)
      linarith
  · have hc := (hspec i).choose_spec
    have hi0 : i.1 < L.length := by rw [hL_len]; omega
    have hi1 : i.1 + 1 < L.length := by rw [hL_len]; omega
    have hx₀_mem : L[i.1] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi0)
    have hx₁_mem : L[i.1 + 1] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi1)
    refine ⟨⟨lt_of_le_of_lt (hS_sub _ hx₀_mem).1 hc.1.1,
      lt_of_lt_of_le hc.1.2 (hS_sub _ hx₁_mem).2⟩, hc.2, fun hmem ↦ ?_⟩
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hmem)
    rcases le_or_gt k i.1 with hle | hgt
    · have hmono : L[k] ≤ L[i.1] := sort_getElem_mono S hk hi0 hle
      linarith [hc.1.1]
    · have hmono : L[i.1 + 1] ≤ L[k] := sort_getElem_mono S hi1 hk (Nat.succ_le_of_lt hgt)
      linarith [hc.1.2]

private lemma card_roots_filter_le_derivative_succ {P : ℝ[X]} (hP' : derivative P ≠ 0)
    {I : Set ℝ} [DecidablePred (· ∈ I)] (hconv : Set.OrdConnected I) :
    (P.roots.filter (· ∈ I)).card ≤ ((derivative P).roots.filter (· ∈ I)).card + 1 := by
  classical
  have hP : P ≠ 0 := by rintro rfl; simp at hP'
  let M := P.roots.filter (· ∈ I)
  let S := M.toFinset
  by_cases hS0 : S.card = 0
  · have hM0 : M = 0 := by rw [← Multiset.toFinset_eq_empty]; exact Finset.card_eq_zero.1 hS0
    simp [M, hM0]
  · have hS_pos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.2 hS0
    have hS_mem : ∀ x ∈ S, x ∈ I ∧ P.eval x = 0 := by
      intro x hx
      have hxM : x ∈ M := Multiset.mem_toFinset.1 hx
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def] at hxM
      exact ⟨hxM.2, hxM.1⟩
    let L := S.sort (· ≤ ·)
    have hL_len : L.length = S.card := Finset.length_sort _
    have h0_lt : 0 < L.length := by rw [hL_len]; omega
    have hlast_lt : S.card - 1 < L.length := by rw [hL_len]; omega
    have ha_mem : L[0] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem h0_lt)
    have hb_mem : L[S.card - 1] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hlast_lt)
    have hS_Icc : ∀ x ∈ S, x ∈ Set.Icc L[0] L[S.card - 1] := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hx)
      have hk_le : k ≤ S.card - 1 := by rw [hL_len] at hk; omega
      exact ⟨sort_getElem_mono S h0_lt hk (Nat.zero_le k), sort_getElem_mono S hk hlast_lt hk_le⟩
    obtain ⟨g, hginj, hgprop⟩ := exists_injOn_deriv_zero_between
      P.differentiable.continuous.continuousOn hS_Icc (fun x hx ↦ (hS_mem x hx).2)
    let T : Finset ℝ := Finset.univ.image g
    have hT_card : T.card = S.card - 1 := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
    have hT_prop : ∀ c ∈ T, c ∈ I ∧ (derivative P).eval c = 0 ∧ c ∉ S := by
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨hIoo, hderiv, hnotS⟩ := hgprop i
      have hIab : Set.Icc L[0] L[S.card - 1] ⊆ I :=
        hconv.out (hS_mem _ ha_mem).1 (hS_mem _ hb_mem).1
      refine ⟨hIab (Set.Ioo_subset_Icc_self hIoo), ?_, hnotS⟩
      rw [← P.deriv]; exact hderiv
    let M₁ := S.val.bind fun r ↦ Multiset.replicate (rootMultiplicity r P - 1) r
    let M₂ := T.val
    have hle_roots : M₁ + M₂ ≤ (derivative P).roots.filter (· ∈ I) := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_add, Multiset.count_filter]
      by_cases hxS : x ∈ S
      · have hxI : x ∈ I := (hS_mem x hxS).1
        have hxT : x ∉ T := fun hxT ↦ (hT_prop x hxT).2.2 hxS
        have hc2 : Multiset.count x M₂ = 0 := Multiset.count_eq_zero.2 (by simpa [M₂] using hxT)
        have hc1 : Multiset.count x M₁ = rootMultiplicity x P - 1 := by
          rw [Multiset.count_bind]
          change ∑ b ∈ S, Multiset.count x (Multiset.replicate (rootMultiplicity b P - 1) b) = _
          rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Multiset.count_replicate, hyx])
            (fun h ↦ (h hxS).elim)]
          simp
        rw [hc1, hc2, add_zero, ite_eq_left hxI, count_roots, le_rootMultiplicity_iff hP']
        exact pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd P x)
      · have hc1 : Multiset.count x M₁ = 0 := count_bind_replicate_eq_zero hxS _
        by_cases hxT : x ∈ T
        · have hxI : x ∈ I := (hT_prop x hxT).1
          have hc2 : Multiset.count x M₂ = 1 := Multiset.count_eq_one_of_mem T.nodup hxT
          rw [hc1, hc2, zero_add, ite_eq_left hxI, count_roots,
            le_rootMultiplicity_iff hP', pow_one]
          exact dvd_iff_isRoot.2 (hT_prop x hxT).2.1
        · have hc2 : Multiset.count x M₂ = 0 := Multiset.count_eq_zero.2 (by simpa [M₂] using hxT)
          simp [hc1, hc2]
    have hcard_le := Multiset.card_le_card hle_roots
    rw [Multiset.card_add] at hcard_le
    have hM₁_card : M₁.card + S.card = M.card := by
      have hM_sum : M.card = ∑ r ∈ S, rootMultiplicity r P := by
        rw [← Multiset.toFinset_sum_count_eq M]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrI : r ∈ I := (hS_mem r hr).1
        simp [M, hrI, count_roots]
      rw [hM_sum, Multiset.card_bind]
      change (∑ r ∈ S, (Multiset.replicate (rootMultiplicity r P - 1) r).card) + S.card = _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Multiset.card_replicate]
      have hpos : 1 ≤ rootMultiplicity r P := (rootMultiplicity_pos hP).2 (hS_mem r hr).2
      omega
    have hM₂_card : M₂.card = S.card - 1 := hT_card
    change M.card ≤ ((derivative P).roots.filter (· ∈ I)).card + 1
    omega

/-! ### Section 2.5: Third-Derivative Positivity and Exterior Root Analysis -/

/-- Explicit formula for the third derivative of `depressedQuintic m n p q`:
$P'''(t) = 60 t^2 + 6 m$. -/
theorem derivative_three_depressedQuintic (m n p q : ℝ) :
    derivative (derivative (derivative (depressedQuintic m n p q))) =
      C 60 * X ^ 2 + C (6 * m) := by
  ext k
  simp only [depressedQuintic_def, coeff_derivative, coeff_add, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C]
  split_ifs <;> first | contradiction | omega | (subst_vars; ring)

/-- For $m < 0$, the third derivative $P'''(t)$ is strictly positive whenever $|t| > u$. -/
theorem eval_derivative_three_depressedQuintic_pos {m : ℝ} (hm : m < 0) (n p q t : ℝ)
    (ht : scaleU m < |t|) :
    0 < (derivative (derivative (derivative (depressedQuintic m n p q)))).eval t := by
  rw [derivative_three_depressedQuintic, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
  have hu : 0 < scaleU m := scaleU_pos hm
  have hsq : scaleU m ^ 2 < t ^ 2 := by
    have h1 : scaleU m ^ 2 < |t| ^ 2 := by nlinarith
    rwa [sq_abs] at h1
  rw [scaleU_sq hm.le] at hsq
  linarith

private lemma derivative_depressedQuintic_ne_zero (m n p q : ℝ) :
    derivative (depressedQuintic m n p q) ≠ 0 := by
  rw [derivative_ne_zero, natDegree_depressedQuintic]; omega

private lemma derivative_two_depressedQuintic_ne_zero (m n p q : ℝ) :
    derivative (derivative (depressedQuintic m n p q)) ≠ 0 := by
  rw [derivative_ne_zero, natDegree_derivative, natDegree_depressedQuintic]; omega

private lemma derivative_three_depressedQuintic_ne_zero (m n p q : ℝ) :
    derivative (derivative (derivative (depressedQuintic m n p q))) ≠ 0 := by
  rw [derivative_ne_zero, natDegree_derivative, natDegree_derivative, natDegree_depressedQuintic]
  omega

private lemma card_roots_filter_depressedQuintic_le_three {m : ℝ} (hm : m < 0) (n p q : ℝ)
    {I : Set ℝ} [DecidablePred (· ∈ I)] (hconv : Set.OrdConnected I)
    (hI : ∀ t ∈ I, scaleU m < |t|) :
    ((depressedQuintic m n p q).roots.filter (· ∈ I)).card ≤ 3 := by
  let P₀ := depressedQuintic m n p q
  let P₁ := derivative P₀
  let P₂ := derivative P₁
  let P₃ := derivative P₂
  have h3 : (P₃.roots.filter (· ∈ I)).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro t ht htI
    have heval : P₃.eval t = 0 :=
      (mem_roots (derivative_three_depressedQuintic_ne_zero m n p q)).1 ht
    have hpos := eval_derivative_three_depressedQuintic_pos hm n p q t (hI t htI)
    linarith
  have h2 : (P₂.roots.filter (· ∈ I)).card ≤ (P₃.roots.filter (· ∈ I)).card + 1 :=
    card_roots_filter_le_derivative_succ (derivative_three_depressedQuintic_ne_zero m n p q) hconv
  have h1 : (P₁.roots.filter (· ∈ I)).card ≤ (P₂.roots.filter (· ∈ I)).card + 1 :=
    card_roots_filter_le_derivative_succ (derivative_two_depressedQuintic_ne_zero m n p q) hconv
  have h0 : (P₀.roots.filter (· ∈ I)).card ≤ (P₁.roots.filter (· ∈ I)).card + 1 :=
    card_roots_filter_le_derivative_succ (derivative_depressedQuintic_ne_zero m n p q) hconv
  change (P₀.roots.filter (· ∈ I)).card ≤ 3
  omega

/-- For $m < 0$, `depressedQuintic m n p q` has at most three roots (counted with multiplicity)
in $(u, \infty)$. -/
theorem card_roots_Ioi_depressedQuintic_le_three {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    ((depressedQuintic m n p q).roots.filter (fun t ↦ scaleU m < t)).card ≤ 3 := by
  refine card_roots_filter_depressedQuintic_le_three (I := Set.Ioi (scaleU m)) hm n p q
    Set.ordConnected_Ioi fun t ht ↦ ?_
  rw [abs_of_pos (lt_trans (scaleU_pos hm) ht)]
  exact ht

/-- For $m < 0$, `depressedQuintic m n p q` has at most three roots (counted with multiplicity)
in $(-\infty, -u)$. -/
theorem card_roots_Iio_depressedQuintic_le_three {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    ((depressedQuintic m n p q).roots.filter (fun t ↦ t < -scaleU m)).card ≤ 3 := by
  refine card_roots_filter_depressedQuintic_le_three (I := Set.Iio (-scaleU m)) hm n p q
    Set.ordConnected_Iio fun t ht ↦ ?_
  have hu : 0 < scaleU m := scaleU_pos hm
  have htneg : t < 0 := by linarith [show t < -scaleU m from ht]
  have hpos : scaleU m < -t := by linarith [show t < -scaleU m from ht]
  rw [abs_of_neg htneg]
  exact hpos

private lemma rootSet_Ioi_eq_toFinset (m n p q : ℝ) [DecidablePred (fun t : ℝ ↦ scaleU m < t)] :
    {t ∈ Set.Ioi (scaleU m) | (depressedQuintic m n p q).eval t = 0} =
      ↑(((depressedQuintic m n p q).roots.filter (fun t ↦ scaleU m < t)).toFinset) := by
  ext t
  simp [mem_roots (monic_depressedQuintic m n p q).ne_zero, and_comm]

private lemma rootSet_Iio_eq_toFinset (m n p q : ℝ) [DecidablePred (fun t : ℝ ↦ t < -scaleU m)] :
    {t ∈ Set.Iio (-scaleU m) | (depressedQuintic m n p q).eval t = 0} =
      ↑(((depressedQuintic m n p q).roots.filter (fun t ↦ t < -scaleU m)).toFinset) := by
  ext t
  simp [mem_roots (monic_depressedQuintic m n p q).ne_zero, and_comm]

/-- The set of distinct roots of `depressedQuintic m n p q` in $(u, \infty)$ is finite. -/
theorem finite_rootSet_Ioi_depressedQuintic (m n p q : ℝ) :
    {t ∈ Set.Ioi (scaleU m) | (depressedQuintic m n p q).eval t = 0}.Finite := by
  classical
  rw [rootSet_Ioi_eq_toFinset]
  exact Finset.finite_toSet _

/-- For $m < 0$, `depressedQuintic m n p q` has at most three distinct roots in $(u, \infty)$. -/
theorem ncard_rootSet_Ioi_depressedQuintic_le_three {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    {t ∈ Set.Ioi (scaleU m) | (depressedQuintic m n p q).eval t = 0}.ncard ≤ 3 := by
  classical
  rw [rootSet_Ioi_eq_toFinset, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots_Ioi_depressedQuintic_le_three hm n p q)

/-- The set of distinct roots of `depressedQuintic m n p q` in $(-\infty, -u)$ is finite. -/
theorem finite_rootSet_Iio_depressedQuintic (m n p q : ℝ) :
    {t ∈ Set.Iio (-scaleU m) | (depressedQuintic m n p q).eval t = 0}.Finite := by
  classical
  rw [rootSet_Iio_eq_toFinset]
  exact Finset.finite_toSet _

/-- For $m < 0$, `depressedQuintic m n p q` has at most three distinct roots in $(-\infty, -u)$. -/
theorem ncard_rootSet_Iio_depressedQuintic_le_three {m : ℝ} (hm : m < 0) (n p q : ℝ) :
    {t ∈ Set.Iio (-scaleU m) | (depressedQuintic m n p q).eval t = 0}.ncard ≤ 3 := by
  classical
  rw [rootSet_Iio_eq_toFinset, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots_Iio_depressedQuintic_le_three hm n p q)

private lemma abs_mul_pow_le_abs_mul_pow_four {a R : ℝ} (hR : 1 ≤ R) {k : ℕ} (hk : k ≤ 4) :
    |a * R ^ k| ≤ |a| * R ^ 4 := by
  rw [abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ R by linarith)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hk) (abs_nonneg a)

private lemma exists_gt_eval_depressedQuintic_pos (m n p q x : ℝ) :
    ∃ R > x, 0 < (depressedQuintic m n p q).eval R := by
  let B := |m| + |n| + |p| + |q| + 1
  let R := max (x + 1) B
  have hB : 1 ≤ B := by
    have : 0 ≤ |m| + |n| + |p| + |q| := by positivity
    linarith
  have hR : 1 ≤ R := le_trans hB (le_max_right _ _)
  refine ⟨R, lt_of_lt_of_le (lt_add_one x) (le_max_left _ _), ?_⟩
  rw [eval_depressedQuintic]
  have hm := (neg_abs_le (m * R ^ 3)).trans'
    (neg_le_neg (abs_mul_pow_le_abs_mul_pow_four hR (by omega : 3 ≤ 4)))
  have hn := (neg_abs_le (n * R ^ 2)).trans'
    (neg_le_neg (abs_mul_pow_le_abs_mul_pow_four hR (by omega : 2 ≤ 4)))
  have hp := (neg_abs_le (p * R ^ 1)).trans'
    (neg_le_neg (abs_mul_pow_le_abs_mul_pow_four hR (by omega : 1 ≤ 4)))
  have hq := (neg_abs_le (q * R ^ 0)).trans'
    (neg_le_neg (abs_mul_pow_le_abs_mul_pow_four hR (by omega : 0 ≤ 4)))
  rw [pow_one] at hp
  rw [pow_zero, mul_one] at hq
  have h5 : B * R ^ 4 ≤ R ^ 5 := by
    rw [show R ^ 5 = R * R ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hR4 : 0 < R ^ 4 := by positivity
  nlinarith

private lemma exists_lt_eval_depressedQuintic_neg (m n p q x : ℝ) :
    ∃ L < x, (depressedQuintic m n p q).eval L < 0 := by
  let B := |m| + |n| + |p| + |q| + 1
  let R := max (-x + 1) B
  have hB : 1 ≤ B := by
    have : 0 ≤ |m| + |n| + |p| + |q| := by positivity
    linarith
  have hR : 1 ≤ R := le_trans hB (le_max_right _ _)
  have hR_gt : -x < R := lt_of_lt_of_le (lt_add_one (-x)) (le_max_left _ _)
  refine ⟨-R, by linarith, ?_⟩
  rw [eval_depressedQuintic]
  have hm : m * (-R) ^ 3 ≤ |m| * R ^ 4 := (le_abs_self _).trans
    (by simpa using abs_mul_pow_le_abs_mul_pow_four (a := -m) hR (by omega : 3 ≤ 4))
  have hn : n * (-R) ^ 2 ≤ |n| * R ^ 4 := (le_abs_self _).trans
    (by simpa using abs_mul_pow_le_abs_mul_pow_four (a := n) hR (by omega : 2 ≤ 4))
  have hp : p * (-R) ≤ |p| * R ^ 4 := (le_abs_self _).trans
    (by simpa using abs_mul_pow_le_abs_mul_pow_four (a := -p) hR (by omega : 1 ≤ 4))
  have hq : q ≤ |q| * R ^ 4 := (le_abs_self _).trans
    (by simpa using abs_mul_pow_le_abs_mul_pow_four (a := q) hR (by omega : 0 ≤ 4))
  have h5 : B * R ^ 4 ≤ R ^ 5 := by
    rw [show R ^ 5 = R * R ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hR4 : 0 < R ^ 4 := by positivity
  rw [show (-R) ^ 5 = -R ^ 5 by ring]
  nlinarith

/-- For $m < 0$, if $f(0) < 0$ then `depressedQuintic m n p q` has at least one root in
$(u, \infty)$. -/
theorem exists_root_Ioi_of_quinticTrigF_zero_lt_zero {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hf0 : quinticTrigF m n p q 0 < 0) :
    ∃ t > scaleU m, (depressedQuintic m n p q).eval t = 0 := by
  have hPu : (depressedQuintic m n p q).eval (scaleU m) < 0 :=
    (quinticTrigF_zero_lt_zero_iff hm n p q).1 hf0
  obtain ⟨R, huR, hPR⟩ := exists_gt_eval_depressedQuintic_pos m n p q (scaleU m)
  obtain ⟨t, ht, hPt⟩ := intermediate_value_Icc huR.le
    (depressedQuintic m n p q).differentiable.continuous.continuousOn ⟨hPu.le, hPR.le⟩
  refine ⟨t, lt_of_le_of_ne ht.1 fun heq ↦ ?_, hPt⟩
  rw [← heq] at hPt
  linarith

/-- For $m < 0$, if $f(\pi) > 0$ then `depressedQuintic m n p q` has at least one root in
$(-\infty, -u)$. -/
theorem exists_root_Iio_of_quinticTrigF_pi_gt_zero {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hfpi : 0 < quinticTrigF m n p q Real.pi) :
    ∃ t < -scaleU m, (depressedQuintic m n p q).eval t = 0 := by
  have hPmu : 0 < (depressedQuintic m n p q).eval (-scaleU m) :=
    (quinticTrigF_pi_gt_zero_iff hm n p q).1 hfpi
  obtain ⟨L, hLu, hPL⟩ := exists_lt_eval_depressedQuintic_neg m n p q (-scaleU m)
  obtain ⟨t, ht, hPt⟩ := intermediate_value_Icc hLu.le
    (depressedQuintic m n p q).differentiable.continuous.continuousOn ⟨hPL.le, hPmu.le⟩
  refine ⟨t, lt_of_le_of_ne ht.2 fun heq ↦ ?_, hPt⟩
  rw [heq] at hPt
  linarith

private lemma scaleU_neg_five : scaleU (-5) = 2 := by
  rw [scaleU_def]
  norm_num

private lemma exists_root_Ioo_of_eval_mul_neg {P : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hneg : P.eval a * P.eval b < 0) : ∃ t ∈ Set.Ioo a b, P.eval t = 0 := by
  have hcont : ContinuousOn (fun t ↦ P.eval t) (Set.Icc a b) :=
    P.differentiable.continuous.continuousOn
  obtain ⟨t, ht, hPt⟩ := (by
    rcases lt_or_ge (P.eval a) 0 with ha | ha
    · exact intermediate_value_Icc hab hcont ⟨ha.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab hcont ⟨by nlinarith, ha⟩ :
    ∃ t ∈ Set.Icc a b, P.eval t = 0)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h ↦ ?_, lt_of_le_of_ne ht.2 fun h ↦ ?_⟩, hPt⟩
  · have : P.eval a = 0 := h ▸ hPt; rw [this] at hneg; simp at hneg
  · have : P.eval b = 0 := h ▸ hPt; rw [this] at hneg; simp at hneg

/-- Counterexample showing that $P$ can have exterior roots in $(u, \infty)$ even when
$f(0) > 0$: for $(m, n, p, q) = (-5, 0, -336, 702)$ we have $u = 2$ and $f(0) = 11 > 0$, yet $P$
has two distinct roots in $(2, 4) \subset (u, \infty)$. -/
theorem counterexample_exterior_right_pos_f_zero :
    (-5 : ℝ) < 0 ∧
      0 < quinticTrigF (-5) 0 (-336) 702 0 ∧
      ∃ t₁ t₂ : ℝ, scaleU (-5) < t₁ ∧ t₁ < t₂ ∧
        (depressedQuintic (-5) 0 (-336) 702).eval t₁ = 0 ∧
        (depressedQuintic (-5) 0 (-336) 702).eval t₂ = 0 := by
  let P := depressedQuintic (-5) 0 (-336) 702
  have hP2 : P.eval 2 = 22 := by simp [P, eval_depressedQuintic]; norm_num
  have hP3 : P.eval 3 = -198 := by simp [P, eval_depressedQuintic]; norm_num
  have hP4 : P.eval 4 = 62 := by simp [P, eval_depressedQuintic]; norm_num
  have hf0 : 0 < quinticTrigF (-5) 0 (-336) 702 0 := by
    rw [quinticTrigF_zero (by norm_num : (-5 : ℝ) < 0), scaleU_neg_five]
    change 0 < 16 * P.eval 2 / 2 ^ 5
    rw [hP2]; norm_num
  obtain ⟨t₁, ht₁, hPt₁⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (2 : ℝ) ≤ 3)
    (by rw [hP2, hP3]; norm_num)
  obtain ⟨t₂, ht₂, hPt₂⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (3 : ℝ) ≤ 4)
    (by rw [hP3, hP4]; norm_num)
  refine ⟨by norm_num, hf0, t₁, t₂, ?_, lt_trans ht₁.2 ht₂.1, hPt₁, hPt₂⟩
  rw [scaleU_neg_five]; exact ht₁.1

/-- Counterexample showing that $P$ can have exterior roots in $(-\infty, -u)$ even when
$f(\pi) < 0$: for $(m, n, p, q) = (-5, 0, -336, -702)$ we have $-u = -2$ and $f(\pi) = -11 < 0$,
yet $P$ has two distinct roots in $(-4, -2) \subset (-\infty, -u)$. -/
theorem counterexample_exterior_left_neg_f_pi :
    (-5 : ℝ) < 0 ∧
      quinticTrigF (-5) 0 (-336) (-702) Real.pi < 0 ∧
      ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ t₂ < -scaleU (-5) ∧
        (depressedQuintic (-5) 0 (-336) (-702)).eval t₁ = 0 ∧
        (depressedQuintic (-5) 0 (-336) (-702)).eval t₂ = 0 := by
  let P := depressedQuintic (-5) 0 (-336) (-702)
  have hPm4 : P.eval (-4) = -62 := by simp [P, eval_depressedQuintic]; norm_num
  have hPm3 : P.eval (-3) = 198 := by simp [P, eval_depressedQuintic]; norm_num
  have hPm2 : P.eval (-2) = -22 := by simp [P, eval_depressedQuintic]; norm_num
  have hfpi : quinticTrigF (-5) 0 (-336) (-702) Real.pi < 0 := by
    rw [quinticTrigF_pi (by norm_num : (-5 : ℝ) < 0), scaleU_neg_five]
    change 16 * P.eval (-2) / 2 ^ 5 < 0
    rw [hPm2]; norm_num
  obtain ⟨t₁, ht₁, hPt₁⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (-4 : ℝ) ≤ -3)
    (by rw [hPm4, hPm3]; norm_num)
  obtain ⟨t₂, ht₂, hPt₂⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (-3 : ℝ) ≤ -2)
    (by rw [hPm3, hPm2]; norm_num)
  refine ⟨by norm_num, hfpi, t₁, t₂, lt_trans ht₁.2 ht₂.1, ?_, hPt₁, hPt₂⟩
  rw [scaleU_neg_five]; exact ht₂.2

/-- Number of roots (counted with multiplicity) of `depressedQuintic m n p q` in $(u, \infty)$. -/
noncomputable def exteriorPosRootCount (m n p q : ℝ) : ℕ :=
  ((depressedQuintic m n p q).roots.filter (fun t ↦ scaleU m < t)).card

/-- Number of roots (counted with multiplicity) of `depressedQuintic m n p q` in
$(-\infty, -u)$. -/
noncomputable def exteriorNegRootCount (m n p q : ℝ) : ℕ :=
  ((depressedQuintic m n p q).roots.filter (fun t ↦ t < -scaleU m)).card

/-- Total number of exterior roots (counted with multiplicity) of `depressedQuintic m n p q`
outside $[-u, u]$. -/
noncomputable def exteriorRootCount (m n p q : ℝ) : ℕ :=
  exteriorPosRootCount m n p q + exteriorNegRootCount m n p q

/-- Boundary example at $(m, n, p, q) = (-5, 0, -116, 240)$ where
$P(t) = (t - 2)(t - 3)(t^3 + 5t^2 + 14t + 40)$ has $f(0) = 0$ (not strictly negative) yet has a
unique root $t = 3$ in $(2, \infty)$. -/
theorem counterexample_exterior_boundary_zero :
    (-5 : ℝ) < 0 ∧
      quinticTrigF (-5) 0 (-116) 240 0 = 0 ∧
      exteriorPosRootCount (-5) 0 (-116) 240 = 1 := by
  let P := depressedQuintic (-5) 0 (-116) 240
  let R : ℝ[X] := X ^ 3 + C 5 * X ^ 2 + C 14 * X + C 40
  have hP_fac : P = (X - C 2) * ((X - C 3) * R) := by
    simp only [P, R, depressedQuintic_def, mul_add, sub_mul, mul_sub]
    ring_nf
    ext k
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C, coeff_mul_C]
    split_ifs <;> norm_num
  have hP2 : P.eval 2 = 0 := by simp [hP_fac]
  have hf0 : quinticTrigF (-5) 0 (-116) 240 0 = 0 := by
    rw [quinticTrigF_zero (by norm_num : (-5 : ℝ) < 0), scaleU_neg_five]
    change 16 * P.eval 2 / 2 ^ 5 = 0
    simp [hP2]
  have hR_ne : R ≠ 0 := fun h ↦ by
    have := congrArg (fun Q : ℝ[X] ↦ Q.eval 0) h
    simp [R] at this
  have hP_ne : P ≠ 0 := (monic_depressedQuintic (-5) 0 (-116) 240).ne_zero
  have hroots : P.roots = {2, 3} + R.roots := by
    rw [hP_fac, roots_mul (by rw [← hP_fac]; exact hP_ne), roots_X_sub_C,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero 3) hR_ne), roots_X_sub_C,
      ← add_assoc, Multiset.singleton_add]
    rfl
  have hR_filt : R.roots.filter (fun t ↦ (2 : ℝ) < t) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro t ht ht2
    have heval : R.eval t = 0 := (mem_roots hR_ne).1 ht
    simp only [R, eval_add, eval_mul, eval_C, eval_pow, eval_X] at heval
    nlinarith
  refine ⟨by norm_num, hf0, ?_⟩
  change (P.roots.filter (fun t ↦ scaleU (-5) < t)).card = 1
  rw [scaleU_neg_five, hroots, Multiset.filter_add, hR_filt, add_zero, Multiset.insert_eq_cons,
    Multiset.filter_cons_of_neg (a := (2 : ℝ)) (s := {3}) (by norm_num),
    Multiset.filter_singleton, ite_eq_left (by norm_num : (2 : ℝ) < 3), Multiset.card_singleton]

private lemma exists_eval_neg_near_simple_root {P : ℝ[X]} (hP : P ≠ 0) {t₁ a b : ℝ}
    (ha : a < t₁) (hb : t₁ < b) (hPt₁ : P.eval t₁ = 0) (hmult : rootMultiplicity t₁ P = 1) :
    ∃ x ∈ Set.Ioo a b, P.eval x < 0 := by
  obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.2 hPt₁
  have hQt₁ : Q.eval t₁ ≠ 0 := by
    intro hQ0
    obtain ⟨Q', hQQ'⟩ := dvd_iff_isRoot.2 hQ0
    have h2le : 2 ≤ rootMultiplicity t₁ P :=
      (le_rootMultiplicity_iff hP).2 ⟨Q', by rw [hPQ, hQQ']; ring⟩
    omega
  rcases lt_trichotomy (Q.eval t₁) 0 with hQneg | hQzero | hQpos
  · obtain ⟨δ, hδpos, hδball⟩ :=
      Metric.continuousAt_iff.1 Q.differentiable.continuous.continuousAt
        (-Q.eval t₁ / 2) (by linarith)
    let δ' := min (δ / 2) ((b - t₁) / 2)
    have hδ'pos : 0 < δ' := lt_min (by positivity) (by linarith)
    have hδ'le : δ' ≤ (b - t₁) / 2 := min_le_right _ _
    have hQ_right : Q.eval (t₁ + δ') < 0 := by
      have hdist : dist (Q.eval (t₁ + δ')) (Q.eval t₁) < -Q.eval t₁ / 2 := by
        refine hδball ?_
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ'pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    refine ⟨t₁ + δ', ⟨by linarith, by linarith⟩, ?_⟩
    rw [hPQ, eval_mul, eval_sub, eval_X, eval_C]
    nlinarith
  · exact (hQt₁ hQzero).elim
  · obtain ⟨δ, hδpos, hδball⟩ :=
      Metric.continuousAt_iff.1 Q.differentiable.continuous.continuousAt
        (Q.eval t₁ / 2) (by linarith)
    let δ' := min (δ / 2) ((t₁ - a) / 2)
    have hδ'pos : 0 < δ' := lt_min (by positivity) (by linarith)
    have hδ'le : δ' ≤ (t₁ - a) / 2 := min_le_right _ _
    have hQ_left : 0 < Q.eval (t₁ - δ') := by
      have hdist : dist (Q.eval (t₁ - δ')) (Q.eval t₁) < Q.eval t₁ / 2 := by
        refine hδball ?_
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ'pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    refine ⟨t₁ - δ', ⟨by linarith, by linarith⟩, ?_⟩
    rw [hPQ, eval_mul, eval_sub, eval_X, eval_C]
    nlinarith

/-- In the generic case where $(u, \infty)$ contains at most one root and $f(0) \ne 0$,
$N_{\mathrm{ext}}^+ = 1$ if and only if $f(0) < 0$. -/
theorem exteriorPosRootCount_eq_one_iff_of_le_one {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hle : exteriorPosRootCount m n p q ≤ 1) (hf0 : quinticTrigF m n p q 0 ≠ 0) :
    exteriorPosRootCount m n p q = 1 ↔ quinticTrigF m n p q 0 < 0 := by
  let P := depressedQuintic m n p q
  have hP : P ≠ 0 := (monic_depressedQuintic m n p q).ne_zero
  constructor
  · intro hcnt
    by_contra hnot
    have hPu : 0 < P.eval (scaleU m) :=
      (quinticTrigF_zero_gt_zero_iff hm n p q).1 (lt_of_le_of_ne (le_of_not_gt hnot) hf0.symm)
    obtain ⟨t₁, ht₁_eq⟩ := Multiset.card_eq_one.1 hcnt
    have ht₁_mem : t₁ ∈ P.roots.filter (fun t ↦ scaleU m < t) := by simp [P, ht₁_eq]
    rw [Multiset.mem_filter, mem_roots hP, IsRoot.def] at ht₁_mem
    obtain ⟨hPt₁, hut₁⟩ := ht₁_mem
    have hmult : rootMultiplicity t₁ P = 1 := by
      have h1 : Multiset.count t₁ (P.roots.filter (fun t ↦ scaleU m < t)) = 1 := by simp [P, ht₁_eq]
      simpa [Multiset.count_filter, hut₁, count_roots] using h1
    obtain ⟨x, hx, hPx⟩ := exists_eval_neg_near_simple_root hP hut₁ (lt_add_one t₁) hPt₁ hmult
    rcases lt_or_gt_of_ne (show x ≠ t₁ from fun h ↦ by rw [h, hPt₁] at hPx; linarith) with hlt | hgt
    · obtain ⟨t₀, ht₀, hPt₀⟩ := intermediate_value_Icc' hx.1.le
        P.differentiable.continuous.continuousOn ⟨hPx.le, hPu.le⟩
      have ht₀_gt : scaleU m < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦ by rw [← h] at hPt₀; linarith
      have ht₀_mem : t₀ ∈ P.roots.filter (fun t ↦ scaleU m < t) := by
        rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨hPt₀, ht₀_gt⟩
      rw [ht₁_eq, Multiset.mem_singleton] at ht₀_mem
      linarith [ht₀.2]
    · obtain ⟨R, hRgt, hPR⟩ := exists_gt_eval_depressedQuintic_pos m n p q x
      obtain ⟨t₂, ht₂, hPt₂⟩ := intermediate_value_Icc hRgt.le
        P.differentiable.continuous.continuousOn ⟨hPx.le, hPR.le⟩
      have ht₂_gt : x < t₂ := lt_of_le_of_ne ht₂.1 fun h ↦ by rw [← h] at hPt₂; linarith
      have ht₂_mem : t₂ ∈ P.roots.filter (fun t ↦ scaleU m < t) := by
        rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨hPt₂, by linarith⟩
      rw [ht₁_eq, Multiset.mem_singleton] at ht₂_mem
      linarith
  · intro hf0_lt
    obtain ⟨t, hut, hPt⟩ := exists_root_Ioi_of_quinticTrigF_zero_lt_zero hm hf0_lt
    have ht_mem : t ∈ P.roots.filter (fun t ↦ scaleU m < t) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨hPt, hut⟩
    have hpos : 1 ≤ exteriorPosRootCount m n p q := Multiset.card_pos_iff_exists_mem.2 ⟨t, ht_mem⟩
    omega

/-- In the generic case where $(-\infty, -u)$ contains at most one root and $f(\pi) \ne 0$,
$N_{\mathrm{ext}}^- = 1$ if and only if $f(\pi) > 0$. -/
theorem exteriorNegRootCount_eq_one_iff_of_le_one {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hle : exteriorNegRootCount m n p q ≤ 1) (hfpi : quinticTrigF m n p q Real.pi ≠ 0) :
    exteriorNegRootCount m n p q = 1 ↔ 0 < quinticTrigF m n p q Real.pi := by
  let P := depressedQuintic m n p q
  have hP : P ≠ 0 := (monic_depressedQuintic m n p q).ne_zero
  constructor
  · intro hcnt
    by_contra hnot
    have hPmu : P.eval (-scaleU m) < 0 :=
      (quinticTrigF_pi_lt_zero_iff hm n p q).1 (lt_of_le_of_ne (le_of_not_gt hnot) hfpi)
    obtain ⟨t₁, ht₁_eq⟩ := Multiset.card_eq_one.1 hcnt
    have ht₁_mem : t₁ ∈ P.roots.filter (fun t ↦ t < -scaleU m) := by simp [P, ht₁_eq]
    rw [Multiset.mem_filter, mem_roots hP, IsRoot.def] at ht₁_mem
    obtain ⟨hPt₁, ht₁u⟩ := ht₁_mem
    have hmult : rootMultiplicity t₁ P = 1 := by
      have h1 : Multiset.count t₁ (P.roots.filter (fun t ↦ t < -scaleU m)) = 1 := by
        simp [P, ht₁_eq]
      simpa [Multiset.count_filter, ht₁u, count_roots] using h1
    obtain ⟨x, hx, hPx⟩ := exists_eval_neg_near_simple_root (P := -P) (neg_ne_zero.2 hP)
      (sub_one_lt t₁) ht₁u (by simp [hPt₁])
      (by rw [← count_roots, roots_neg, count_roots]; exact hmult)
    simp only [eval_neg, neg_lt_zero] at hPx
    rcases lt_or_gt_of_ne (show x ≠ t₁ from fun h ↦ by rw [h, hPt₁] at hPx; linarith) with hlt | hgt
    · obtain ⟨L, hLlt, hPL⟩ := exists_lt_eval_depressedQuintic_neg m n p q x
      obtain ⟨t₀, ht₀, hPt₀⟩ := intermediate_value_Icc hLlt.le
        P.differentiable.continuous.continuousOn ⟨hPL.le, hPx.le⟩
      have ht₀_lt : t₀ < x := lt_of_le_of_ne ht₀.2 fun h ↦ by rw [h] at hPt₀; linarith
      have ht₀_mem : t₀ ∈ P.roots.filter (fun t ↦ t < -scaleU m) := by
        rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨hPt₀, by linarith⟩
      rw [ht₁_eq, Multiset.mem_singleton] at ht₀_mem
      linarith
    · obtain ⟨t₂, ht₂, hPt₂⟩ := intermediate_value_Icc' hx.2.le
        P.differentiable.continuous.continuousOn ⟨hPmu.le, hPx.le⟩
      have ht₂_lt : t₂ < -scaleU m := lt_of_le_of_ne ht₂.2 fun h ↦ by rw [h] at hPt₂; linarith
      have ht₂_mem : t₂ ∈ P.roots.filter (fun t ↦ t < -scaleU m) := by
        rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨hPt₂, ht₂_lt⟩
      rw [ht₁_eq, Multiset.mem_singleton] at ht₂_mem
      linarith [ht₂.1]
  · intro hfpi_gt
    obtain ⟨t, htu, hPt⟩ := exists_root_Iio_of_quinticTrigF_pi_gt_zero hm hfpi_gt
    have ht_mem : t ∈ P.roots.filter (fun t ↦ t < -scaleU m) := by
      rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]; exact ⟨hPt, htu⟩
    have hpos : 1 ≤ exteriorNegRootCount m n p q := Multiset.card_pos_iff_exists_mem.2 ⟨t, ht_mem⟩
    omega

/-- Generic exterior root count formula: when each exterior half-line contains at most one root
and $f(0), f(\pi) \ne 0$, the total exterior root count equals
$\mathbf{1}_{f(0) < 0} + \mathbf{1}_{f(\pi) > 0}$. -/
theorem exteriorRootCount_eq_indicators {m : ℝ} (hm : m < 0) {n p q : ℝ}
    (hpos : exteriorPosRootCount m n p q ≤ 1) (hneg : exteriorNegRootCount m n p q ≤ 1)
    (hf0 : quinticTrigF m n p q 0 ≠ 0) (hfpi : quinticTrigF m n p q Real.pi ≠ 0) :
    exteriorRootCount m n p q =
      (if quinticTrigF m n p q 0 < 0 then 1 else 0) +
        (if 0 < quinticTrigF m n p q Real.pi then 1 else 0) := by
  have h1 : exteriorPosRootCount m n p q = if quinticTrigF m n p q 0 < 0 then 1 else 0 := by
    split_ifs with h
    · exact (exteriorPosRootCount_eq_one_iff_of_le_one hm hpos hf0).2 h
    · have hne : exteriorPosRootCount m n p q ≠ 1 := fun h1 ↦
        h ((exteriorPosRootCount_eq_one_iff_of_le_one hm hpos hf0).1 h1)
      omega
  have h2 : exteriorNegRootCount m n p q = if 0 < quinticTrigF m n p q Real.pi then 1 else 0 := by
    split_ifs with h
    · exact (exteriorNegRootCount_eq_one_iff_of_le_one hm hneg hfpi).2 h
    · have hne : exteriorNegRootCount m n p q ≠ 1 := fun h1 ↦
        h ((exteriorNegRootCount_eq_one_iff_of_le_one hm hneg hfpi).1 h1)
      omega
  rw [exteriorRootCount, h1, h2]

/-! ### Section 3: Critical-Point Analysis and Global Bound -/

/-- The reduced trigonometric function `trigF α β γ` is differentiable everywhere with derivative
$f'(\theta) = -2\alpha \cos\theta \sin\theta - \beta \sin\theta - 5 \sin(5\theta)$. -/
theorem hasDerivAt_trigF (α β γ θ : ℝ) :
    HasDerivAt (trigF α β γ)
      (-2 * α * Real.cos θ * Real.sin θ - β * Real.sin θ - 5 * Real.sin (5 * θ)) θ := by
  have h1 : HasDerivAt (fun t ↦ α * Real.cos t ^ 2)
      (α * (2 * Real.cos θ ^ (2 - 1) * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).pow 2).const_mul α
  have h2 : HasDerivAt (fun t ↦ β * Real.cos t) (β * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul β
  have h5 : HasDerivAt (fun t : ℝ ↦ 5 * t) (5 * 1) θ := (hasDerivAt_id θ).const_mul 5
  have h3 : HasDerivAt (fun t ↦ Real.cos (5 * t)) (-Real.sin (5 * θ) * (5 * 1)) θ :=
    (Real.hasDerivAt_cos (5 * θ)).comp θ h5
  have h4 : HasDerivAt (fun _ : ℝ ↦ γ) 0 θ := hasDerivAt_const θ γ
  have hsum := ((h1.add h2).add h3).add h4
  have hfn : ((fun t ↦ α * Real.cos t ^ 2) + (fun t ↦ β * Real.cos t) +
      (fun t ↦ Real.cos (5 * t)) + (fun _ : ℝ ↦ γ)) = trigF α β γ := by
    ext t
    simp [trigF_def]
  rw [hfn] at hsum
  convert hsum using 1
  ring

/-- Pointwise derivative formula
$f'(\theta) = -2\alpha \cos\theta \sin\theta - \beta \sin\theta - 5 \sin(5\theta)$. -/
theorem deriv_trigF (α β γ θ : ℝ) :
    deriv (trigF α β γ) θ =
      -2 * α * Real.cos θ * Real.sin θ - β * Real.sin θ - 5 * Real.sin (5 * θ) :=
  (hasDerivAt_trigF α β γ θ).deriv

/-- Quintuple-angle sine factorization via the degree-four Chebyshev polynomial of the second
kind: $\sin(5\theta) = \sin\theta \cdot (16 \cos^4\theta - 12 \cos^2\theta + 1)$. -/
theorem sin_five_mul_eq (θ : ℝ) :
    Real.sin (5 * θ) = Real.sin θ * (16 * Real.cos θ ^ 4 - 12 * Real.cos θ ^ 2 + 1) := by
  have h3 : Real.sin (3 * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    calc
      (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ
        = (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ ^ 2 * Real.cos θ := by ring
      _ = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by rw [hsin2]; ring
  rw [show 5 * θ = 3 * θ + 2 * θ by ring, Real.sin_add, h3, hc3, Real.sin_two_mul, Real.cos_two_mul]
  ring

/-- The critical-point quartic polynomial
$g(X) = 80 X^4 - 60 X^2 + 2\alpha X + (\beta + 5)$. -/
noncomputable def critPoly (α β : ℝ) : ℝ[X] :=
  C 80 * X ^ 4 - C 60 * X ^ 2 + C (2 * α) * X + C (β + 5)

theorem critPoly_def (α β : ℝ) :
    critPoly α β = C 80 * X ^ 4 - C 60 * X ^ 2 + C (2 * α) * X + C (β + 5) := by
  simp [critPoly]

/-- Every critical-point quartic polynomial `critPoly α β` has degree `4`. -/
@[simp]
theorem natDegree_critPoly (α β : ℝ) : (critPoly α β).natDegree = 4 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_) ?_
  · simp only [critPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h4 : k ≠ 4 := by omega
    have h2 : k ≠ 2 := by omega
    have h1 : (1 : ℕ) ≠ k := by omega
    have h0 : k ≠ 0 := by omega
    simp [h4, h2, h1, h0]
  · simp [critPoly, coeff_X_pow, coeff_C_mul]

/-- Every critical-point quartic polynomial `critPoly α β` is nonzero. -/
theorem critPoly_ne_zero (α β : ℝ) : critPoly α β ≠ 0 := fun h ↦ by
  have hdeg := congrArg natDegree h
  simp at hdeg

@[simp, grind =]
theorem eval_critPoly (α β x : ℝ) :
    (critPoly α β).eval x = 80 * x ^ 4 - 60 * x ^ 2 + 2 * α * x + (β + 5) := by
  simp [critPoly]

/-- Factorization of $f'(\theta)$ in terms of $\sin\theta$ and `critPoly α β`:
$f'(\theta) = -\sin\theta \cdot g(\cos\theta)$. -/
theorem deriv_trigF_eq_neg_sin_mul_eval_critPoly (α β γ θ : ℝ) :
    deriv (trigF α β γ) θ = -Real.sin θ * (critPoly α β).eval (Real.cos θ) := by
  rw [deriv_trigF, sin_five_mul_eq, eval_critPoly]
  ring

/-- For $\theta \in (0, \pi)$, $f'(\theta) = 0$ if and only if $\cos\theta$ is a root of the
critical-point quartic `critPoly α β`. -/
theorem deriv_trigF_eq_zero_iff {α β γ θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (trigF α β γ) θ = 0 ↔ (critPoly α β).eval (Real.cos θ) = 0 := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [deriv_trigF_eq_neg_sin_mul_eval_critPoly, mul_eq_zero, neg_eq_zero]
  simp [hsin]

private lemma mapsTo_cos_critSet (α β γ : ℝ) [DecidableEq ℝ] :
    Set.MapsTo Real.cos {θ ∈ Set.Ioo 0 Real.pi | deriv (trigF α β γ) θ = 0}
      ↑((critPoly α β).roots.toFinset) := by
  intro θ hθ
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (critPoly_ne_zero α β), IsRoot.def]
  exact (deriv_trigF_eq_zero_iff hθ.1).1 hθ.2

/-- The set of critical points of `trigF α β γ` in $(0, \pi)$ is finite. -/
theorem critSet_trigF_finite (α β γ : ℝ) :
    {θ ∈ Set.Ioo 0 Real.pi | deriv (trigF α β γ) θ = 0}.Finite := by
  classical
  exact (Finset.finite_toSet _).of_injOn (mapsTo_cos_critSet α β γ)
    (Real.injOn_cos.mono fun _ h ↦ Set.Ioo_subset_Icc_self h.1)

/-- The function `trigF α β γ` has at most four critical points in $(0, \pi)$. -/
theorem ncard_critSet_trigF_le_four (α β γ : ℝ) :
    {θ ∈ Set.Ioo 0 Real.pi | deriv (trigF α β γ) θ = 0}.ncard ≤ 4 := by
  classical
  calc
    {θ ∈ Set.Ioo 0 Real.pi | deriv (trigF α β γ) θ = 0}.ncard
      ≤ (↑((critPoly α β).roots.toFinset) : Set ℝ).ncard :=
        Set.ncard_le_ncard_of_injOn Real.cos (mapsTo_cos_critSet α β γ)
          (Real.injOn_cos.mono fun _ h ↦ Set.Ioo_subset_Icc_self h.1) (Finset.finite_toSet _)
    _ = (critPoly α β).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (critPoly α β).roots.card := Multiset.toFinset_card_le _
    _ ≤ (critPoly α β).natDegree := card_roots' _
    _ = 4 := natDegree_critPoly α β

private lemma card_finset_subset_zeroSet_trigF_le_five (α β γ : ℝ) {S : Finset ℝ}
    (hS : ↑S ⊆ {θ ∈ Set.Icc 0 Real.pi | trigF α β γ θ = 0}) : S.card ≤ 5 := by
  have hcont : ContinuousOn (trigF α β γ) (Set.Icc 0 Real.pi) :=
    fun θ _ ↦ (hasDerivAt_trigF α β γ θ).continuousAt.continuousWithinAt
  obtain ⟨g, hginj, hgprop⟩ := exists_injOn_deriv_zero_between hcont
    (fun θ hθ ↦ (hS hθ).1) (fun θ hθ ↦ (hS hθ).2)
  let C := {θ ∈ Set.Ioo 0 Real.pi | deriv (trigF α β γ) θ = 0}
  let G : Set ℝ := ↑(Finset.univ.image g)
  have hG_sub : G ⊆ C := by
    intro c hc
    simp only [G, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨i, rfl⟩ := hc
    exact ⟨(hgprop i).1, (hgprop i).2.1⟩
  have hG_card : G.ncard = S.card - 1 := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hginj, Finset.card_fin]
  have hle : S.card - 1 ≤ 4 := by
    rw [← hG_card]
    exact (Set.ncard_le_ncard hG_sub (critSet_trigF_finite α β γ)).trans
      (ncard_critSet_trigF_le_four α β γ)
  omega

/-- The set of zeros of `trigF α β γ` in $[0, \pi]$ is finite. -/
theorem zeroSet_trigF_finite (α β γ : ℝ) :
    {θ ∈ Set.Icc 0 Real.pi | trigF α β γ θ = 0}.Finite := by
  by_contra hinf
  obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf 6
  have hle := card_finset_subset_zeroSet_trigF_le_five α β γ hS_sub
  omega

/-- The function `trigF α β γ` has at most five zeros in $[0, \pi]$. -/
theorem ncard_zeroSet_trigF_le_five (α β γ : ℝ) :
    {θ ∈ Set.Icc 0 Real.pi | trigF α β γ θ = 0}.ncard ≤ 5 := by
  have hfin := zeroSet_trigF_finite α β γ
  have hcard : hfin.toFinset.card ≤ 5 :=
    card_finset_subset_zeroSet_trigF_le_five α β γ (by simp)
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact hcard

/-- Global amplitude bound for `trigF α β γ`:
$|f(\theta) - \gamma| \le |\alpha| + |\beta| + 1$ for all $\theta \in \mathbb{R}$. -/
theorem abs_trigF_sub_gamma_le (α β γ θ : ℝ) :
    |trigF α β γ θ - γ| ≤ |α| + |β| + 1 := by
  rw [show trigF α β γ θ - γ = α * Real.cos θ ^ 2 + β * Real.cos θ + Real.cos (5 * θ) by
    rw [trigF_def]; ring]
  have hcos1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hcos5 : |Real.cos (5 * θ)| ≤ 1 := Real.abs_cos_le_one (5 * θ)
  have hcos_sq : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
  have h1 : |α| * |Real.cos θ| ^ 2 ≤ |α| := by
    simpa using mul_le_mul_of_nonneg_left hcos_sq (abs_nonneg α)
  have h2 : |β| * |Real.cos θ| ≤ |β| := by
    simpa using mul_le_mul_of_nonneg_left hcos1 (abs_nonneg β)
  calc
    |α * Real.cos θ ^ 2 + β * Real.cos θ + Real.cos (5 * θ)|
      ≤ |α * Real.cos θ ^ 2| + |β * Real.cos θ| + |Real.cos (5 * θ)| := by
        linarith [abs_add_le (α * Real.cos θ ^ 2 + β * Real.cos θ) (Real.cos (5 * θ)),
          abs_add_le (α * Real.cos θ ^ 2) (β * Real.cos θ)]
    _ = |α| * |Real.cos θ| ^ 2 + |β| * |Real.cos θ| + |Real.cos (5 * θ)| := by
        rw [abs_mul, abs_pow, abs_mul]
    _ ≤ |α| + |β| + 1 := by linarith

end Papers.arxiv_2603_28352
