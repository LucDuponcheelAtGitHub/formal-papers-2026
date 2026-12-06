module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19132.ExtremalBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Introductory Quadrinomial Unit-Circle Loci and Extreme Factorizations

This module formalizes the Section 1 introductory results (`main.tex` lines 58–94) of Dmitrishin,
Gray, and Stokolos, *Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of
Chebyshev Polynomials of the Second Kind* (`arXiv:2602.19132v1`), in Lean with standard axioms:

1. **Exact unit-circle parameter ranges for $p(z)$ and $q(z)$**: for $3 \le N$,
   `allRootsOnUnitCircle_quadrinomialQ_iff` proves that
   $q(z) = 1 + \kappa(z - z^{N - 1}) - z^N$ has all zeros on the unit circle iff
   $-\frac{N}{N - 2} \le \kappa \le 1$ ($N$ odd) or $|\kappa| \le \frac{N}{N - 2}$ ($N$ even),
   and `allRootsOnUnitCircle_quadrinomialP_iff` proves that
   $p(z) = 1 + \kappa(z + z^{N - 1}) + z^N$ has all zeros on the unit circle iff
   $-1 \le \kappa \le 1$ ($N$ even) or $-1 \le \kappa \le \frac{N}{N - 2}$ ($N$ odd).
2. **Four extreme factorizations of $q(z)$**: explicit unit-circle quadratic factorizations in
   terms of the positive zeros $\nu_j^{(1)}$ of $U_{N - 2}'$ and $\mu_j = \nu_j^{(0)}$ of
   $U_{N - 2}$ for $\kappa = -\frac{N}{N - 2}$ ($N$ odd and $N$ even), $\kappa = \frac{N}{N - 2}$
   ($N$ even), and $\kappa = 1$ ($N$ odd), together with the disproof and counterexample for the
   sign discrepancy in case (iii) (`main.tex` line 87).

## Main declarations

* `Papers.arxiv_2602_19132.allRootsOnUnitCircle_quadrinomialQ_iff`
* `Papers.arxiv_2602_19132.allRootsOnUnitCircle_quadrinomialP_iff`
* `Papers.arxiv_2602_19132.quadrinomialQ_neg_extremal_eq_prod_of_odd`
* `Papers.arxiv_2602_19132.quadrinomialQ_neg_extremal_eq_prod_of_even`
* `Papers.arxiv_2602_19132.quadrinomialQ_pos_extremal_eq_prod_of_even`
* `Papers.arxiv_2602_19132.quadrinomialQ_even_extremal_pos_ne_paper_plus_sign`
* `Papers.arxiv_2602_19132.quadrinomialQ_one_eq_prod_of_odd`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Section 1 (lines 58–94):
  - Quadrinomial unit-circle root range for $p(z)$ (lines 62–66):
    `allRootsOnUnitCircle_quadrinomialP_iff`.
  - Quadrinomial unit-circle root range for $q(z)$ (lines 67–71):
    `allRootsOnUnitCircle_quadrinomialQ_iff`.
  - Extreme factorizations (i)–(iv) of $q(z)$ (lines 72–93):
    `quadrinomialQ_neg_extremal_eq_prod_of_odd`, `quadrinomialQ_neg_extremal_eq_prod_of_even`,
    `quadrinomialQ_pos_extremal_eq_prod_of_even`, `quadrinomialQ_one_eq_prod_of_odd`, and
    `quadrinomialQ_even_extremal_pos_ne_paper_plus_sign` /
    `quadrinomialQ_six_extremal_pos_ne_paper_plus_sign`.

## Formalization Notes

* **Section 1, factorization (iii) of $q(z)$ for even $N$ and $\kappa = \frac{N}{N - 2}$
  (`main.tex` line 87, `arXiv:2602.19132v1`)**: line 87 writes
  $q(z) = (1 - z)(1 + z)^3 \prod_{j = 1}^{(N - 4) / 2} (1 + z^2 + 2z\gamma_j)$ with
  $\gamma_j = 1 - 2(\nu_j^{(1)})^2$. Because $N$ is even, $q_\kappa(z) = q_{-\kappa}(-z)$, so
  substituting $z \mapsto -z$ into case (ii) flips the linear coefficient inside each quadratic
  factor to $1 + z^2 - 2z\gamma_j$ (`quadrinomialQ_pos_extremal_eq_prod_of_even`). The
  `+ 2z\gamma_j` expression has linear coefficient $4 - \frac{N}{N - 2} \ne \frac{N}{N - 2}$ for
  every even $N \ge 6$ (`quadrinomialQ_even_extremal_pos_ne_paper_plus_sign`), e.g.
  $\frac{5}{2} \ne \frac{3}{2}$ at $N = 6$ (`quadrinomialQ_six_extremal_pos_ne_paper_plus_sign`).
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

/-! ### Section 1: Endpoint Nonnegativity and Local Sign Helpers for `trigSinSum` -/

private lemma eval_pos_on_Ioo_neg_one_one {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < Q.eval x := by
  have hne : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, Q.eval y ≠ 0 := fun y hy hev ↦ by
    have haeval : Polynomial.aeval (y : ℂ) Q = 0 := by
      rw [Polynomial.aeval_def, ← Complex.coe_algebraMap, Polynomial.eval₂_hom, hev, map_zero]
    have hnorm : |y| = 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hQ (y : ℂ) haeval
    have hlt : |y| < 1 := abs_lt.mpr ⟨hy.1, hy.2⟩
    linarith
  by_contra hle
  rw [not_lt] at hle
  have hneq : Q.eval x ≠ 0 := hne x hx
  have hneg : Q.eval x < 0 := lt_of_le_of_ne hle hneq
  rcases le_or_gt 0 x with hx0 | hx0
  · have hivt : (0 : ℝ) ∈ Set.Icc (Q.eval x) (Q.eval 0) := ⟨hneg.le, hQ0.le⟩
    obtain ⟨r, hr_mem, hr_eval⟩ :=
      intermediate_value_Icc' hx0 (Polynomial.continuous Q).continuousOn hivt
    exact hne r ⟨by linarith [hr_mem.1], by linarith [hr_mem.2, hx.2]⟩ hr_eval
  · have hivt : (0 : ℝ) ∈ Set.Icc (Q.eval x) (Q.eval 0) := ⟨hneg.le, hQ0.le⟩
    obtain ⟨r, hr_mem, hr_eval⟩ :=
      intermediate_value_Icc hx0.le (Polynomial.continuous Q).continuousOn hivt
    exact hne r ⟨by linarith [hr_mem.1, hx.1], by linarith [hr_mem.2]⟩ hr_eval

private lemma eval_neg_one_nonneg_of_pos_zero {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) : 0 ≤ Q.eval (-1) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Q.eval x) (nhdsWithin (-1) (Set.Ioo (-1) 1))
      (nhds (Q.eval (-1))) :=
    (Polynomial.continuous Q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : (-1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
  have : (nhdsWithin (-1 : ℝ) (Set.Ioo (-1) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun _ hx ↦
    (eval_pos_on_Ioo_neg_one_one hQ0 hQ hx).le)

private lemma eval_one_nonneg_of_pos_zero {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) : 0 ≤ Q.eval 1 := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Q.eval x) (nhdsWithin 1 (Set.Ioo (-1) 1))
      (nhds (Q.eval 1)) :=
    (Polynomial.continuous Q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : (1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]; exact ⟨by norm_num, le_rfl⟩
  have : (nhdsWithin (1 : ℝ) (Set.Ioo (-1) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun _ hx ↦
    (eval_pos_on_Ioo_neg_one_one hQ0 hQ hx).le)

private lemma exists_pos_Ioo_of_hasDerivAt_pos_zero {f : ℝ → ℝ} {d b : ℝ} (hb : 0 < b)
    (hf0 : f 0 = 0) (hd : HasDerivAt f d 0) (hdpos : 0 < d) :
    ∃ a ∈ Set.Ioo 0 b, 0 < f a := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ (f t - f 0) / (t - 0)) (nhdsWithin 0 {0}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ slope_def_field f 0 t
  have hpos_ev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < (f t - f 0) / (t - 0) :=
    (ht.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).eventually (lt_mem_nhds hdpos)
  obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ :=
    ((hpos_ev.and (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)).and
      (nhdsWithin_le_nhds (gt_mem_nhds hb))).exists
  rw [hf0, sub_zero, sub_zero, div_pos_iff_of_pos_right ha2] at ha1
  exact ⟨a, ⟨ha2, ha3⟩, ha1⟩

private lemma exists_mul_pos_Ioo_left_pi {f : ℝ → ℝ} {d s b : ℝ} (hb : b < Real.pi)
    (hfpi : f Real.pi = 0) (hd : HasDerivAt f d Real.pi) (hs : 0 < (-s) * d) :
    ∃ c ∈ Set.Ioo b Real.pi, 0 < s * f c := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ (f t - f Real.pi) / (t - Real.pi))
      (nhdsWithin Real.pi {Real.pi}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ slope_def_field f Real.pi t
  have ht_mul : Filter.Tendsto (fun t : ℝ ↦ (-s) * ((f t - f Real.pi) / (t - Real.pi)))
      (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds ((-s) * d)) :=
    (tendsto_const_nhds.mul ht).mono_left (nhdsWithin_mono Real.pi fun _ ht ↦ ne_of_lt ht)
  have hpos_ev := ht_mul.eventually (lt_mem_nhds hs)
  obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ :=
    ((hpos_ev.and (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)).and
      (nhdsWithin_le_nhds (lt_mem_nhds hb))).exists
  have hcneg : 0 < Real.pi - c := sub_pos.mpr hc2
  have heq : (-s) * ((f c - f Real.pi) / (c - Real.pi)) = (s * f c) / (Real.pi - c) := by
    rw [hfpi, sub_zero]
    have hne : c - Real.pi ≠ 0 := sub_ne_zero.mpr hc2.ne
    have hne2 : Real.pi - c ≠ 0 := hcneg.ne'
    field_simp [hne, hne2]
    ring
  rw [heq, div_pos_iff_of_pos_right hcneg] at hc1
  exact ⟨c, ⟨hc3, hc2⟩, hc1⟩

private lemma exists_root_Ioo_of_mul_pos {f : ℝ → ℝ} (hcont : Continuous f) {a b s : ℝ}
    (hab : a < b) (ha : 0 < s * f a) (hb : 0 < (-s) * f b) :
    ∃ u ∈ Set.Ioo a b, f u = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at ha
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have hfa : f a < 0 := by nlinarith
    have hfb : 0 < f b := by nlinarith
    obtain ⟨u, hu, hfu⟩ :=
      intermediate_value_Ioo hab.le hcont.continuousOn ⟨hfa, hfb⟩
    exact ⟨u, hu, hfu⟩
  · have hfa : 0 < f a := by nlinarith
    have hfb : f b < 0 := by nlinarith
    obtain ⟨u, hu, hfu⟩ :=
      intermediate_value_Ioo' hab.le hcont.continuousOn ⟨hfb, hfa⟩
    exact ⟨u, hu, hfu⟩

private lemma sin_nat_mul_pi_add (k : ℕ) (x : ℝ) :
    Real.sin ((k : ℝ) * Real.pi + x) = (-1 : ℝ) ^ k * Real.sin x := by
  rw [Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

private lemma sin_nat_mul_pi_add_half (k : ℕ) :
    Real.sin ((k : ℝ) * Real.pi + Real.pi / 2) = (-1 : ℝ) ^ k := by
  rw [sin_nat_mul_pi_add, Real.sin_pi_div_two, mul_one]

/-! ### Section 2: Quadrinomial Symmetry Bridges and Unit-Circle Range Characterizations -/

private lemma quadrinomialP_eval_zero (N : ℕ) (hN : 3 ≤ N) (κ : ℝ) :
    (quadrinomialP N κ).eval 0 = 1 := by
  rw [quadrinomialP_def]
  simp [zero_pow (by omega : N - 1 ≠ 0), zero_pow (by omega : N ≠ 0)]

private lemma quadrinomialQ_eval_zero (N : ℕ) (hN : 3 ≤ N) (κ : ℝ) :
    (quadrinomialQ N κ).eval 0 = 1 := by
  rw [quadrinomialQ_def]
  simp [zero_pow (by omega : N - 1 ≠ 0), zero_pow (by omega : N ≠ 0)]

/-- Symmetry reflection for `quadrinomialQ`: when `Even N` and `1 ≤ N`,
`(quadrinomialQ N (-κ)).comp (-X) = quadrinomialQ N κ`. -/
theorem quadrinomialQ_comp_neg_X_of_even {N : ℕ} (hN : 1 ≤ N) (heven : Even N) (κ : ℝ) :
    (quadrinomialQ N (-κ)).comp (-Polynomial.X) = quadrinomialQ N κ := by
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hodd : Odd (N - 1) := ⟨m - 1, by omega⟩
  have hevN : Even N := ⟨m, hm⟩
  rw [quadrinomialQ_def, quadrinomialQ_def, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.X_pow_comp, Polynomial.X_pow_comp,
    hodd.neg_pow (Polynomial.X : ℝ[X]), hevN.neg_pow (Polynomial.X : ℝ[X]), Polynomial.C_neg]
  ring

/-- Odd-degree bridge relating `quadrinomialP` and `quadrinomialQ`: when `Odd N` and `1 ≤ N`,
`(quadrinomialQ N (-κ)).comp (-X) = quadrinomialP N κ`. -/
theorem quadrinomialQ_comp_neg_X_of_odd {N : ℕ} (hN : 1 ≤ N) (hodd : Odd N) (κ : ℝ) :
    (quadrinomialQ N (-κ)).comp (-Polynomial.X) = quadrinomialP N κ := by
  obtain ⟨m, hm⟩ := hodd
  have hev1 : Even (N - 1) := ⟨m, by omega⟩
  have hoddN : Odd N := ⟨m, hm⟩
  rw [quadrinomialQ_def, quadrinomialP_def, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.X_pow_comp, Polynomial.X_pow_comp,
    hev1.neg_pow (Polynomial.X : ℝ[X]), hoddN.neg_pow (Polynomial.X : ℝ[X]), Polynomial.C_neg]
  ring

private lemma allRootsOnUnitCircle_s1_intermediate {M : ℕ} (hM : 1 ≤ M) {γ₁ : ℝ}
    (h1 : 1 < γ₁) (h2 : γ₁ < ((M + 2 : ℕ) : ℝ) / (M : ℝ)) :
    AllRootsOnUnitCircle (antisymmetricReciprocalPoly M 1 (fun j ↦ if j = 0 then 1 else γ₁)) := by
  let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else γ₁
  let P : ℝ[X] := antisymmetricReciprocalPoly M 1 γ
  let S : ℝ → ℝ := trigSinSum M 1 γ
  have hP0 : P ≠ 0 := antisymmetricReciprocalPoly_ne_zero M 1 (by simp [γ])
  have hdegP : P.natDegree = M + 2 := natDegree_antisymmetricReciprocalPoly M 1 (by simp [γ])
  have hS_eq : ∀ t : ℝ, S t =
      Real.sin ((((M + 2 : ℕ) : ℝ) / 2) * t) - γ₁ * Real.sin (((M : ℝ) / 2) * t) := by
    intro t
    simp only [S, trigSinSum_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, one_mul, pow_one, Nat.cast_zero, sub_zero, Nat.cast_one, neg_one_mul, γ,
      ↓reduceIte, one_ne_zero]
    rw [show (((M + 1 + 1 : ℕ) : ℝ) / 2 - 1) = (M : ℝ) / 2 by push_cast; ring,
      show (((M + 1 + 1 : ℕ) : ℝ) / 2) = ((M + 2 : ℕ) : ℝ) / 2 by push_cast; ring]
    ring
  have hS_deriv : ∀ t : ℝ, HasDerivAt S
      ((((M + 2 : ℕ) : ℝ) / 2) * Real.cos ((((M + 2 : ℕ) : ℝ) / 2) * t) -
        γ₁ * ((M : ℝ) / 2) * Real.cos (((M : ℝ) / 2) * t)) t := by
    intro t
    have hsin1 : HasDerivAt (fun u : ℝ ↦ Real.sin ((((M + 2 : ℕ) : ℝ) / 2) * u))
        (Real.cos ((((M + 2 : ℕ) : ℝ) / 2) * t) * (((M + 2 : ℕ) : ℝ) / 2)) t :=
      (Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul _)
    have hsin2 : HasDerivAt (fun u : ℝ ↦ γ₁ * Real.sin (((M : ℝ) / 2) * u))
        (γ₁ * (Real.cos (((M : ℝ) / 2) * t) * ((M : ℝ) / 2))) t :=
      ((Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul _)).const_mul γ₁
    convert hsin1.sub hsin2 using 1
    · ext u; exact hS_eq u
    · ring
  have hS0 : S 0 = 0 := by simp [hS_eq]
  have hd0_pos : 0 < ((M + 2 : ℕ) : ℝ) / 2 * Real.cos ((((M + 2 : ℕ) : ℝ) / 2) * 0) -
      γ₁ * ((M : ℝ) / 2) * Real.cos (((M : ℝ) / 2) * 0) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [mul_zero, mul_zero, Real.cos_zero, mul_one, mul_one]
    have hlt := (lt_div_iff₀ hMpos).mp h2
    linarith
  have hm1 : 1 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity 1 := by
    refine (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hP0)).mpr ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
      show (1 : ℂ) = algebraMap ℝ ℂ 1 from (map_one _).symm, Polynomial.eval₂_hom,
      eval_one_antisymmetricReciprocalPoly, map_zero]
  let m : ℕ := (M - 1) / 2
  let node : ℕ → ℝ := fun k ↦ 2 * ((k + 1 : ℕ) : ℝ) * Real.pi / (M : ℝ)
  have hnode_mem : ∀ k < m, node k ∈ Set.Ioo 0 Real.pi := fun k hk ↦ by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hk_lt : 2 * (k + 1) < M := by omega
    refine ⟨div_pos (mul_pos (mul_pos (by norm_num) (by positivity)) Real.pi_pos) hMpos, ?_⟩
    rw [div_lt_iff₀ hMpos]
    have hk_real : (2 * ((k + 1 : ℕ) : ℝ)) < (M : ℝ) := by exact_mod_cast hk_lt
    nlinarith [Real.pi_pos]
  have hnode_mono : ∀ k, node k < node (k + 1) := fun k ↦ by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp only [node]
    gcongr
    norm_num
  have hnode_sign : ∀ k < m, 0 < (-1 : ℝ) ^ (k + 1) * S (node k) := fun k hk ↦ by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1arg : ((M : ℝ) / 2) * node k = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp only [node]; field_simp [hM0]
    have h2arg : (((M + 2 : ℕ) : ℝ) / 2) * node k = ((k + 1 : ℕ) : ℝ) * Real.pi + node k := by
      dsimp only [node]; push_cast; field_simp [hM0]
    rw [hS_eq, h1arg, h2arg, Real.sin_nat_mul_pi, mul_zero, sub_zero, sin_nat_mul_pi_add,
      ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul (k + 1)).neg_one_pow, one_mul]
    have hmem := hnode_mem k hk
    exact Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
  have hcont : Continuous S := continuous_trigSinSum M 1 γ
  have hbuild_mid : ∀ k, k < m → k ≠ 0 →
      ∃ u ∈ Set.Ioo (node (k - 1)) (node k), S u = 0 := fun k hk hk0 ↦ by
    have hs1 : 0 < (-1 : ℝ) ^ k * S (node (k - 1)) := by
      simpa [show k - 1 + 1 = k by omega] using hnode_sign (k - 1) (by omega)
    have hs2 : 0 < (-(-1 : ℝ) ^ k) * S (node k) := by
      simpa [pow_succ, mul_neg, neg_mul] using hnode_sign k hk
    have hlt : node (k - 1) < node k := by
      simpa [show k - 1 + 1 = k by omega] using hnode_mono (k - 1)
    exact exists_root_Ioo_of_mul_pos hcont hlt hs1 hs2
  rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm_eq : m = r - 1 := by omega
    have hr1 : 1 ≤ r := by omega
    have hmn1 : 1 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) := by
      refine (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hP0)).mpr ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
        show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval₂_hom,
        eval_neg_one_antisymmetricReciprocalPoly_of_odd ⟨r - 1, by omega⟩ γ, map_zero]
    have hSpi : S Real.pi = 0 := by
      rw [hS_eq, hr]
      have harg1 : (((r + r + 2 : ℕ) : ℝ) / 2) * Real.pi = ((r + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      have harg2 : ((r + r : ℕ) : ℝ) / 2 * Real.pi = (r : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg1, harg2, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero]
    obtain ⟨k0, rfl⟩ := Nat.exists_eq_add_of_le hr1
    have hd_pi : HasDerivAt S ((-1 : ℝ) ^ k0 *
        ((((M + 2 : ℕ) : ℝ) / 2) + γ₁ * ((M : ℝ) / 2))) Real.pi := by
      have hc1 : Real.cos ((((M + 2 : ℕ) : ℝ) / 2) * Real.pi) = (-1 : ℝ) ^ (k0 + 2) := by
        rw [show (((M + 2 : ℕ) : ℝ) / 2) * Real.pi = ((k0 + 2 : ℕ) : ℝ) * Real.pi by
          rw [hr]; push_cast; ring, Real.cos_nat_mul_pi]
      have hc2 : Real.cos (((M : ℝ) / 2) * Real.pi) = (-1 : ℝ) ^ (1 + k0) := by
        rw [show ((M : ℝ) / 2) * Real.pi = ((1 + k0 : ℕ) : ℝ) * Real.pi by
          rw [hr]; push_cast; ring, Real.cos_nat_mul_pi]
      have hp1 : (-1 : ℝ) ^ (k0 + 2) = (-1 : ℝ) ^ k0 := by rw [pow_add]; norm_num
      have hp2 : (-1 : ℝ) ^ (1 + k0) = -(-1 : ℝ) ^ k0 := by rw [pow_add]; ring
      convert hS_deriv Real.pi using 1
      rw [hc1, hc2, hp1, hp2]
      ring
    have hS_step : ∃ u : Fin (1 + k0) → ℝ,
        (∀ i : Fin (1 + k0), u i ∈ Set.Ioo 0 Real.pi ∧ S (u i) = 0) ∧
        Function.Injective u := by
      by_cases hk0 : k0 = 0
      · subst hk0
        obtain ⟨a, ha_mem, ha_pos⟩ := exists_pos_Ioo_of_hasDerivAt_pos_zero Real.pi_pos hS0
          (hS_deriv 0) hd0_pos
        have hs_pi : 0 < (-(-1 : ℝ)) * ((-1 : ℝ) ^ 0 *
            ((((M + 2 : ℕ) : ℝ) / 2) + γ₁ * ((M : ℝ) / 2))) := by
          simp only [pow_zero, one_mul, neg_neg]
          positivity
        obtain ⟨c, hc_mem, hc_neg⟩ := exists_mul_pos_Ioo_left_pi ha_mem.2 hSpi hd_pi hs_pi
        obtain ⟨u0, hu0_mem, hu0_eq⟩ := exists_root_Ioo_of_mul_pos hcont hc_mem.1 (s := 1)
          (by simpa using ha_pos) (by simpa using hc_neg)
        refine ⟨fun _ ↦ u0, fun _ ↦ ⟨⟨ha_mem.1.trans hu0_mem.1, hu0_mem.2.trans hc_mem.2⟩,
          hu0_eq⟩, fun i j _ ↦ Fin.ext (by omega)⟩
      · have hm_pos : 0 < m := by omega
        obtain ⟨a, ha_mem, ha_pos⟩ := exists_pos_Ioo_of_hasDerivAt_pos_zero
          (hnode_mem 0 hm_pos).1 hS0 (hS_deriv 0) hd0_pos
        have hnode_last : node (m - 1) < Real.pi := (hnode_mem (m - 1) (by omega)).2
        have hs_pi : 0 < (-(-1 : ℝ) ^ (1 + k0)) * ((-1 : ℝ) ^ k0 *
            ((((M + 2 : ℕ) : ℝ) / 2) + γ₁ * ((M : ℝ) / 2))) := by
          have hp : (-(-1 : ℝ) ^ (1 + k0)) * (-1 : ℝ) ^ k0 = 1 := by
            have hsq : (-1 : ℝ) ^ k0 * (-1 : ℝ) ^ k0 = 1 := by
              rw [← pow_add, ← two_mul, (even_two_mul k0).neg_one_pow]
            rw [neg_mul, pow_add, pow_one]
            linear_combination hsq
          rw [← mul_assoc, hp, one_mul]
          positivity
        obtain ⟨c, hc_mem, hc_neg⟩ := exists_mul_pos_Ioo_left_pi hnode_last hSpi hd_pi hs_pi
        obtain ⟨u0, hu0_mem, hu0_eq⟩ := exists_root_Ioo_of_mul_pos hcont ha_mem.2 (s := 1)
          (by simpa using ha_pos) (by simpa using hnode_sign 0 hm_pos)
        have hsn_last : 0 < (-1 : ℝ) ^ k0 * S (node (m - 1)) := by
          simpa [show m - 1 + 1 = k0 by omega] using hnode_sign (m - 1) (by omega)
        have hc_neg' : 0 < (-(-1 : ℝ) ^ k0) * S c := by
          rw [pow_add, pow_one] at hc_neg
          simpa [mul_neg, neg_mul] using hc_neg
        obtain ⟨ulast, hulast_mem, hulast_eq⟩ :=
          exists_root_Ioo_of_mul_pos hcont hc_mem.1 hsn_last hc_neg'
        have hulast_mem' : ulast ∈ Set.Ioo (node (k0 - 1)) c := by
          simpa [show m - 1 = k0 - 1 by omega] using hulast_mem
        have hmid_fn : ∀ i : Fin (1 + k0), i.val ≠ 0 → i.val ≠ k0 →
            ∃ u ∈ Set.Ioo (node (i.val - 1)) (node i.val), S u = 0 := fun i hi0 hil ↦
          hbuild_mid i.val (by omega) hi0
        choose umid humid_mem humid_eq using fun i : {i : Fin (1 + k0) // i.val ≠ 0 ∧ i.val ≠ k0} ↦
          hmid_fn i.1 i.2.1 i.2.2
        let u : Fin (1 + k0) → ℝ := fun i ↦
          if h0 : i.val = 0 then u0
          else if hl : i.val = k0 then ulast
          else umid ⟨i, h0, hl⟩
        have hu_bounds : ∀ i : Fin (1 + k0),
            (if i.val = 0 then 0 else node (i.val - 1)) < u i ∧
            u i < (if i.val = k0 then Real.pi else node i.val) ∧
            S (u i) = 0 := by
          intro i
          dsimp only [u]
          by_cases h0 : i.val = 0
          · have hne : i.val ≠ k0 := by omega
            rw [dite_eq_left h0, ite_eq_left h0, ite_eq_right hne, h0]
            exact ⟨ha_mem.1.trans hu0_mem.1, hu0_mem.2, hu0_eq⟩
          · by_cases hl : i.val = k0
            · rw [dite_eq_right h0, dite_eq_left hl, ite_eq_right h0, ite_eq_left hl, hl]
              exact ⟨hulast_mem'.1, hulast_mem'.2.trans hc_mem.2, hulast_eq⟩
            · rw [dite_eq_right h0, dite_eq_right hl, ite_eq_right h0, ite_eq_right hl]
              have hm := humid_mem ⟨i, h0, hl⟩
              exact ⟨hm.1, hm.2, humid_eq ⟨i, h0, hl⟩⟩
        have hu_strict : StrictMono u := by
          intro i j hij
          have hni := (hu_bounds i).2.1
          have hnj := (hu_bounds j).1
          have hi_ne : i.val ≠ k0 := by omega
          have hj_ne : j.val ≠ 0 := by omega
          simp only [hi_ne, ↓reduceIte] at hni
          simp only [hj_ne, ↓reduceIte] at hnj
          have hmono_node : node i.val ≤ node (j.val - 1) := by
            by_cases heq : i.val = j.val - 1
            · rw [heq]
            · have hlt : i.val < j.val - 1 := by omega
              have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
              dsimp only [node]
              gcongr
          linarith
        refine ⟨u, fun i ↦ ?_, hu_strict.injective⟩
        have hb := hu_bounds i
        have hlo : 0 ≤ (if i.val = 0 then 0 else node (i.val - 1)) := by
          split_ifs with h0
          · exact le_rfl
          · exact (hnode_mem (i.val - 1) (by omega)).1.le
        have hhi : (if i.val = k0 then Real.pi else node i.val) ≤ Real.pi := by
          split_ifs with hl
          · exact le_rfl
          · exact (hnode_mem i.val (by omega)).2.le
        exact ⟨⟨hlo.trans_lt hb.1, hb.2.1.trans_le hhi⟩, hb.2.2⟩
    obtain ⟨u, hu_mem, hu_inj⟩ := hS_step
    let U : Finset ℂ := Finset.univ.image (fun i : Fin (1 + k0) ↦ Complex.exp (Complex.I * u i))
    have hU_sub : U ⊆ upperOpenSemicircleRoots P := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact (exp_I_mul_mem_upperOpenSemicircleRoots_iff M 1 (by simp [γ]) (hu_mem i).1).mpr
        (hu_mem i).2
    have hU_card : U.card = 1 + k0 := by
      rw [Finset.card_image_of_injective _ fun i j hij ↦
        hu_inj (injOn_Ioo_exp_I_mul (hu_mem i).1 (hu_mem j).1 hij), Finset.card_fin]
    have hU_mult : 1 + k0 ≤ ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
      calc 1 + k0 = ∑ _ ∈ U, (1 : ℕ) := by simp [hU_card]
        _ ≤ ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
            exact one_le_rootMultiplicity_exp_I_mul M 1 (by simp [γ]) (hu_mem i).2
    dsimp only [P, γ] at hP0 hm1 hmn1 hU_mult hdegP
    exact allRootsOnUnitCircle_of_semicircle_mult_le hP0 hm1 hmn1 hU_sub (by rw [hdegP]; omega)
  · have hm_eq : m = r := by omega
    have hSpi : (-1 : ℝ) ^ (r + 1) * S Real.pi = 1 + γ₁ := by
      rw [hS_eq, hr]
      have harg1 : (((2 * r + 1 + 2 : ℕ) : ℝ) / 2) * Real.pi =
          ((r + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
      have harg2 : (((2 * r + 1 : ℕ) : ℝ) / 2) * Real.pi =
          (r : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
      rw [harg1, harg2, sin_nat_mul_pi_add_half, sin_nat_mul_pi_add_half]
      have hp1 : (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (r + 1) = 1 := by
        rw [← pow_add, ← two_mul, (even_two_mul (r + 1)).neg_one_pow]
      have hp2 : (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ r = -1 := by
        rw [← pow_add, show r + 1 + r = 2 * r + 1 by omega, Odd.neg_one_pow ⟨r, rfl⟩]
      linear_combination hp1 - γ₁ * hp2
    have hS_step : ∃ u : Fin (r + 1) → ℝ,
        (∀ i : Fin (r + 1), u i ∈ Set.Ioo 0 Real.pi ∧ S (u i) = 0) ∧
        Function.Injective u := by
      by_cases hr0 : r = 0
      · subst hr0
        obtain ⟨a, ha_mem, ha_pos⟩ := exists_pos_Ioo_of_hasDerivAt_pos_zero Real.pi_pos hS0
          (hS_deriv 0) hd0_pos
        have hpi_neg : S Real.pi < 0 := by
          rw [pow_one, neg_one_mul] at hSpi; linarith
        obtain ⟨u0, hu0_mem, hu0_eq⟩ := exists_root_Ioo_of_mul_pos hcont ha_mem.2 (s := 1)
          (by simpa using ha_pos) (by simpa using hpi_neg)
        refine ⟨fun _ ↦ u0, fun _ ↦ ⟨⟨ha_mem.1.trans hu0_mem.1, hu0_mem.2⟩, hu0_eq⟩,
          fun i j _ ↦ Fin.ext (by omega)⟩
      · have hm_pos : 0 < m := by omega
        obtain ⟨a, ha_mem, ha_pos⟩ := exists_pos_Ioo_of_hasDerivAt_pos_zero
          (hnode_mem 0 hm_pos).1 hS0 (hS_deriv 0) hd0_pos
        have hnode_last : node (m - 1) < Real.pi := (hnode_mem (m - 1) (by omega)).2
        obtain ⟨u0, hu0_mem, hu0_eq⟩ := exists_root_Ioo_of_mul_pos hcont ha_mem.2 (s := 1)
          (by simpa using ha_pos) (by simpa using hnode_sign 0 hm_pos)
        have hsn_last : 0 < (-1 : ℝ) ^ r * S (node (m - 1)) := by
          simpa [show m - 1 + 1 = r by omega] using hnode_sign (m - 1) (by omega)
        have hpi_sign : 0 < (-(-1 : ℝ) ^ r) * S Real.pi := by
          rw [pow_succ, mul_neg] at hSpi
          linarith
        obtain ⟨ulast, hulast_mem, hulast_eq⟩ :=
          exists_root_Ioo_of_mul_pos hcont hnode_last hsn_last hpi_sign
        have hulast_mem' : ulast ∈ Set.Ioo (node (r - 1)) Real.pi := by
          simpa [hm_eq] using hulast_mem
        have hmid_fn : ∀ i : Fin (r + 1), i.val ≠ 0 → i.val ≠ r →
            ∃ u ∈ Set.Ioo (node (i.val - 1)) (node i.val), S u = 0 := fun i hi0 hil ↦
          hbuild_mid i.val (by omega) hi0
        choose umid humid_mem humid_eq using fun i : {i : Fin (r + 1) // i.val ≠ 0 ∧ i.val ≠ r} ↦
          hmid_fn i.1 i.2.1 i.2.2
        let u : Fin (r + 1) → ℝ := fun i ↦
          if h0 : i.val = 0 then u0
          else if hl : i.val = r then ulast
          else umid ⟨i, h0, hl⟩
        have hu_bounds : ∀ i : Fin (r + 1),
            (if i.val = 0 then 0 else node (i.val - 1)) < u i ∧
            u i < (if i.val = r then Real.pi else node i.val) ∧
            S (u i) = 0 := by
          intro i
          dsimp only [u]
          by_cases h0 : i.val = 0
          · have hne : i.val ≠ r := by omega
            rw [dite_eq_left h0, ite_eq_left h0, ite_eq_right hne, h0]
            exact ⟨ha_mem.1.trans hu0_mem.1, hu0_mem.2, hu0_eq⟩
          · by_cases hl : i.val = r
            · rw [dite_eq_right h0, dite_eq_left hl, ite_eq_right h0, ite_eq_left hl, hl]
              exact ⟨hulast_mem'.1, hulast_mem'.2, hulast_eq⟩
            · rw [dite_eq_right h0, dite_eq_right hl, ite_eq_right h0, ite_eq_right hl]
              have hm := humid_mem ⟨i, h0, hl⟩
              exact ⟨hm.1, hm.2, humid_eq ⟨i, h0, hl⟩⟩
        have hu_strict : StrictMono u := by
          intro i j hij
          have hni := (hu_bounds i).2.1
          have hnj := (hu_bounds j).1
          have hi_ne : i.val ≠ r := by omega
          have hj_ne : j.val ≠ 0 := by omega
          simp only [hi_ne, ↓reduceIte] at hni
          simp only [hj_ne, ↓reduceIte] at hnj
          have hmono_node : node i.val ≤ node (j.val - 1) := by
            by_cases heq : i.val = j.val - 1
            · rw [heq]
            · have hlt : i.val < j.val - 1 := by omega
              have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
              dsimp only [node]
              gcongr
          linarith
        refine ⟨u, fun i ↦ ?_, hu_strict.injective⟩
        have hb := hu_bounds i
        have hlo : 0 ≤ (if i.val = 0 then 0 else node (i.val - 1)) := by
          split_ifs with h0
          · exact le_rfl
          · exact (hnode_mem (i.val - 1) (by omega)).1.le
        have hhi : (if i.val = r then Real.pi else node i.val) ≤ Real.pi := by
          split_ifs with hl
          · exact le_rfl
          · exact (hnode_mem i.val (by omega)).2.le
        exact ⟨⟨hlo.trans_lt hb.1, hb.2.1.trans_le hhi⟩, hb.2.2⟩
    obtain ⟨u, hu_mem, hu_inj⟩ := hS_step
    let U : Finset ℂ := Finset.univ.image (fun i : Fin (r + 1) ↦ Complex.exp (Complex.I * u i))
    have hU_sub : U ⊆ upperOpenSemicircleRoots P := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact (exp_I_mul_mem_upperOpenSemicircleRoots_iff M 1 (by simp [γ]) (hu_mem i).1).mpr
        (hu_mem i).2
    have hU_card : U.card = r + 1 := by
      rw [Finset.card_image_of_injective _ fun i j hij ↦
        hu_inj (injOn_Ioo_exp_I_mul (hu_mem i).1 (hu_mem j).1 hij), Finset.card_fin]
    have hU_mult : r + 1 ≤ ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
      calc r + 1 = ∑ _ ∈ U, (1 : ℕ) := by simp [hU_card]
        _ ≤ ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
            exact one_le_rootMultiplicity_exp_I_mul M 1 (by simp [γ]) (hu_mem i).2
    dsimp only [P, γ] at hP0 hm1 hU_mult hdegP
    exact allRootsOnUnitCircle_of_semicircle_mult_le hP0 hm1 (Nat.zero_le _) hU_sub
      (by rw [hdegP]; omega)

/-- **Unit-Circle Parameter Range for `quadrinomialQ`** (`3 ≤ N`):
all complex zeros of $q(z) = 1 + \kappa(z - z^{N - 1}) - z^N$ lie on the unit circle if and only
if $-\frac{N}{N - 2} \le \kappa \le 1$ ($N$ odd) or
$-\frac{N}{N - 2} \le \kappa \le \frac{N}{N - 2}$ ($N$ even). -/
theorem allRootsOnUnitCircle_quadrinomialQ_iff {N : ℕ} (hN : 3 ≤ N) (κ : ℝ) :
    AllRootsOnUnitCircle (quadrinomialQ N κ) ↔
      -((N : ℝ) / ((N - 2 : ℕ) : ℝ)) ≤ κ ∧
        κ ≤ (if Odd N then (1 : ℝ) else (N : ℝ) / ((N - 2 : ℕ) : ℝ)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hM : 1 ≤ M := by omega
  have hM_sub : M + 2 - 2 = M := rfl
  have hrat : ((M + 2 : ℕ) : ℝ) / (M : ℝ) = extremalGamma M 1 1 := by
    simp [extremalGamma_def]; ring
  rw [hM_sub]
  constructor
  · intro hcircle
    have hbound : |κ| ≤ ((M + 2 : ℕ) : ℝ) / (M : ℝ) := by
      rw [hrat]
      rw [quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly] at hcircle
      have h := abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle hM (by simp) hcircle (le_refl 1)
      simpa using h
    refine ⟨(abs_le.mp hbound).1, ?_⟩
    split_ifs with hodd
    · have h0 : 0 < (quadrinomialQ (M + 2) κ).eval 0 := by
        rw [quadrinomialQ_eval_zero _ (by omega)]; norm_num
      have hn1 : 0 ≤ (quadrinomialQ (M + 2) κ).eval (-1) :=
        eval_neg_one_nonneg_of_pos_zero h0 hcircle
      obtain ⟨m, hm⟩ := hodd
      have hp1 : (-1 : ℝ) ^ (M + 2 - 1) = 1 := Even.neg_one_pow ⟨m, by omega⟩
      have hp2 : (-1 : ℝ) ^ (M + 2) = -1 := Odd.neg_one_pow ⟨m, hm⟩
      have hev : (quadrinomialQ (M + 2) κ).eval (-1) = 2 * (1 - κ) := by
        rw [quadrinomialQ_def]
        simp only [eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow, hp1, hp2]
        ring
      linarith
    · exact (abs_le.mp hbound).2
  · rintro ⟨hlo, hhi⟩
    have hneg_case : ∀ x : ℝ, -(((M + 2 : ℕ) : ℝ) / (M : ℝ)) ≤ x → x ≤ 1 →
        AllRootsOnUnitCircle (quadrinomialQ (M + 2) x) := by
      intro x hx1 hx2
      by_cases hx_abs : |x| ≤ 1
      · exact allRootsOnUnitCircle_quadrinomialQ_of_abs_le_one (by omega) hx_abs
      · have hx_lt : x < -1 := by
          rw [not_le, lt_abs] at hx_abs
          rcases hx_abs with h | h <;> linarith
        by_cases hx_eq : x = -(((M + 2 : ℕ) : ℝ) / (M : ℝ))
        · subst hx_eq
          rw [quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly]
          have hext : antisymmetricReciprocalPoly M 1 (fun j ↦ if j = 0 then 1 else
              -(-(((M + 2 : ℕ) : ℝ) / (M : ℝ)))) = extremalAntisymmetricPoly M 1 := by
            rw [extremalAntisymmetricPoly_def, antisymmetricReciprocalPoly_def,
              antisymmetricReciprocalPoly_def]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rcases eq_or_ne j 0 with rfl | hj0
            · simp
            · have hj1 : j = 1 := by omega
              subst hj1
              rw [extremalGamma_def]
              simp only [pow_one, one_ne_zero, ↓reduceIte, neg_neg, neg_mul, one_mul, map_neg]
              congr 1
              simp only [Nat.choose_self, Nat.choose_one_right, Nat.cast_one, one_mul]
          rw [hext]
          exact allRootsOnUnitCircle_extremalAntisymmetricPoly hM
        · have hx_gt : -(((M + 2 : ℕ) : ℝ) / (M : ℝ)) < x := lt_of_le_of_ne hx1 (Ne.symm hx_eq)
          rw [quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly]
          exact allRootsOnUnitCircle_s1_intermediate hM (by linarith) (by linarith)
    split_ifs at hhi with hodd
    · exact hneg_case κ hlo hhi
    · have heven : Even (M + 2) := Nat.not_odd_iff_even.mp hodd
      by_cases hk1 : κ ≤ 1
      · exact hneg_case κ hlo hk1
      · rw [not_le] at hk1
        rw [← quadrinomialQ_comp_neg_X_of_even (by omega) heven κ,
          allRootsOnUnitCircle_comp_neg_X_iff]
        exact hneg_case (-κ) (by linarith) (by linarith)

/-- **Unit-Circle Parameter Range for `quadrinomialP`** (`3 ≤ N`):
all complex zeros of $p(z) = 1 + \kappa(z + z^{N - 1}) + z^N$ lie on the unit circle if and only
if $-1 \le \kappa \le 1$ ($N$ even) or $-1 \le \kappa \le \frac{N}{N - 2}$ ($N$ odd). -/
theorem allRootsOnUnitCircle_quadrinomialP_iff {N : ℕ} (hN : 3 ≤ N) (κ : ℝ) :
    AllRootsOnUnitCircle (quadrinomialP N κ) ↔
      -1 ≤ κ ∧ κ ≤ (if Even N then (1 : ℝ) else (N : ℝ) / ((N - 2 : ℕ) : ℝ)) := by
  by_cases heven : Even N
  · simp only [heven, ↓reduceIte]
    constructor
    · intro hcircle
      have h0 : 0 < (quadrinomialP N κ).eval 0 := by
        rw [quadrinomialP_eval_zero N hN]; norm_num
      have h1 : 0 ≤ (quadrinomialP N κ).eval 1 := eval_one_nonneg_of_pos_zero h0 hcircle
      have hn1 : 0 ≤ (quadrinomialP N κ).eval (-1) := eval_neg_one_nonneg_of_pos_zero h0 hcircle
      obtain ⟨m, hm⟩ := heven
      have hp1 : (-1 : ℝ) ^ (N - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
      have hp2 : (-1 : ℝ) ^ N = 1 := Even.neg_one_pow ⟨m, hm⟩
      have hev1 : (quadrinomialP N κ).eval 1 = 2 * (1 + κ) := by
        rw [quadrinomialP_def]; simp; ring
      have hevn1 : (quadrinomialP N κ).eval (-1) = 2 * (1 - κ) := by
        rw [quadrinomialP_def]
        simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow, hp1, hp2]
        ring
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact allRootsOnUnitCircle_quadrinomialP_of_abs_le_one hN (abs_le.mpr ⟨h1, h2⟩)
  · have hodd : Odd N := Nat.not_even_iff_odd.mp heven
    simp only [heven, ↓reduceIte, ← quadrinomialQ_comp_neg_X_of_odd (by omega : 1 ≤ N) hodd κ,
      allRootsOnUnitCircle_comp_neg_X_iff, allRootsOnUnitCircle_quadrinomialQ_iff hN (-κ),
      hodd, ↓reduceIte]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Extreme Factorizations of `quadrinomialQ` and Sign Erratum Repair -/

private lemma chebyshevDerivPosRoot_congr {a b s : ℕ} (hab : a = b)
    {i : Fin ((a - s) / 2)} {j : Fin ((b - s) / 2)} (hij : i.val = j.val) :
    chebyshevDerivPosRoot a s i = chebyshevDerivPosRoot b s j := by
  subst hab
  congr 1
  exact Fin.ext hij

/-- Extreme factorization **(i)** of $q(z)$ for odd $N \ge 3$ and $\kappa = -\frac{N}{N - 2}$:
$$q(z) = (1 - z)^3 \prod_{j = 1}^{(N - 3) / 2} \big(1 + z^2 + 2z (1 - 2(\nu_j^{(1)})^2)\big),$$
where $\nu_j^{(1)}$ are the positive roots of $U_{N - 2}'$. -/
theorem quadrinomialQ_neg_extremal_eq_prod_of_odd {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    quadrinomialQ N (-((N : ℝ) / ((N - 2 : ℕ) : ℝ))) =
      (1 - Polynomial.X) ^ 3 *
        ∏ j : Fin ((N - 3) / 2),
          (1 + Polynomial.X ^ 2 +
            2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (N - 2) 1
              (j.cast (by omega)) ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hodd_m : Odd m := by obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
  have hne_even : ¬ Even m := Nat.not_even_iff_odd.mpr hodd_m
  have h1 := one_sub_X_cubed_mul_normalizedJoukowskyPoly_one_eq_prod hm
  simp only [hne_even, ↓reduceIte, mul_one] at h1
  have hq : quadrinomialQ (m + 2) (-(((m + 2 : ℕ) : ℝ) / (m : ℝ))) =
      1 - Polynomial.X ^ (m + 2) - C (((m + 2 : ℕ) : ℝ) / (m : ℝ)) *
        (Polynomial.X - Polynomial.X ^ (m + 1)) := by
    rw [quadrinomialQ_def, show m + 2 - 1 = m + 1 from rfl, Polynomial.C_neg]
    ring
  conv_lhs => rw [show m + 2 - 2 = m from rfl, hq, h1]
  refine congrArg ((1 - Polynomial.X) ^ 3 * ·) ?_
  have hdiv : (m - 1) / 2 = (m + 2 - 3) / 2 := by omega
  refine Fintype.prod_equiv (finCongr hdiv) _ _ fun j ↦ ?_
  have hcr : chebyshevDerivPosRoot (m + 2 - 2) 1
      ((finCongr hdiv j).cast (by omega)) = chebyshevDerivPosRoot m 1 j :=
    chebyshevDerivPosRoot_congr (rfl : m + 2 - 2 = m) rfl
  rw [hcr]
  ring

/-- Extreme factorization **(ii)** of $q(z)$ for even $N \ge 4$ and $\kappa = -\frac{N}{N - 2}$:
$$q(z) = (1 + z)(1 - z)^3
  \prod_{j = 1}^{(N - 4) / 2} \big(1 + z^2 + 2z (1 - 2(\nu_j^{(1)})^2)\big),$$
where $\nu_j^{(1)}$ are the positive roots of $U_{N - 2}'$. -/
theorem quadrinomialQ_neg_extremal_eq_prod_of_even {N : ℕ} (hN : 4 ≤ N) (heven : Even N) :
    quadrinomialQ N (-((N : ℝ) / ((N - 2 : ℕ) : ℝ))) =
      (1 + Polynomial.X) * (1 - Polynomial.X) ^ 3 *
        ∏ j : Fin ((N - 4) / 2),
          (1 + Polynomial.X ^ 2 +
            2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (N - 2) 1
              (j.cast (by have := Nat.even_iff.mp heven; omega)) ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  have heven_m : Even m := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
  have h1 := one_sub_X_cubed_mul_normalizedJoukowskyPoly_one_eq_prod (by omega : 1 ≤ m)
  simp only [heven_m, ↓reduceIte] at h1
  have hq : quadrinomialQ (m + 2) (-(((m + 2 : ℕ) : ℝ) / (m : ℝ))) =
      1 - Polynomial.X ^ (m + 2) - C (((m + 2 : ℕ) : ℝ) / (m : ℝ)) *
        (Polynomial.X - Polynomial.X ^ (m + 1)) := by
    rw [quadrinomialQ_def, show m + 2 - 1 = m + 1 from rfl, Polynomial.C_neg]
    ring
  have hdiv : (m - 1) / 2 = (m + 2 - 4) / 2 := by
    have := Nat.even_iff.mp heven
    omega
  conv_lhs =>
    rw [show m + 2 - 2 = m from rfl, hq, h1,
      mul_comm ((1 - Polynomial.X) ^ 3) (1 + Polynomial.X)]
  refine congrArg ((1 + Polynomial.X) * (1 - Polynomial.X) ^ 3 * ·) ?_
  refine Fintype.prod_equiv (finCongr hdiv) _ _ fun j ↦ ?_
  have hcr : chebyshevDerivPosRoot (m + 2 - 2) 1
      ((finCongr hdiv j).cast (by have := Nat.even_iff.mp heven; omega)) =
      chebyshevDerivPosRoot m 1 j :=
    chebyshevDerivPosRoot_congr (rfl : m + 2 - 2 = m) rfl
  rw [hcr]
  ring

/-- Sharp repaired extreme factorization **(iii)** of $q(z)$ for even $N \ge 4$ and
$\kappa = \frac{N}{N - 2}$:
$$q(z) = (1 - z)(1 + z)^3
  \prod_{j = 1}^{(N - 4) / 2} \big(1 + z^2 - 2z (1 - 2(\nu_j^{(1)})^2)\big).$$
(Note the minus sign `- 2z \gamma_j` inside each quadratic factor, obtained from $q_\kappa(z) =
q_{-\kappa}(-z)$.) -/
theorem quadrinomialQ_pos_extremal_eq_prod_of_even {N : ℕ} (hN : 4 ≤ N) (heven : Even N) :
    quadrinomialQ N ((N : ℝ) / ((N - 2 : ℕ) : ℝ)) =
      (1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 *
        ∏ j : Fin ((N - 4) / 2),
          (1 + Polynomial.X ^ 2 -
            2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (N - 2) 1
              (j.cast (by have := Nat.even_iff.mp heven; omega)) ^ 2)) := by
  rw [← quadrinomialQ_comp_neg_X_of_even (by omega) heven,
    quadrinomialQ_neg_extremal_eq_prod_of_even hN heven,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, Polynomial.prod_comp]
  have hfront :
      (1 + -Polynomial.X : ℝ[X]) * (1 - -Polynomial.X) ^ 3 =
        (1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 := by ring
  rw [hfront]
  refine congrArg ((1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 * ·)
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.mul_comp,
    Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.C_comp, neg_sq]
  ring

/-- Universal refutation of the `+ 2 z \gamma_j` sign in factorization (iii) (`main.tex` line 87)
for every even $N \ge 6$: comparing `[z^1]` shows the `+ 2 z \gamma_j` product has linear
coefficient $4 - \frac{N}{N - 2} \ne \frac{N}{N - 2}$. -/
theorem quadrinomialQ_even_extremal_pos_ne_paper_plus_sign {N : ℕ} (hN : 6 ≤ N)
    (heven : Even N) :
    quadrinomialQ N ((N : ℝ) / ((N - 2 : ℕ) : ℝ)) ≠
      (1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 *
        ∏ j : Fin ((N - 4) / 2),
          (1 + Polynomial.X ^ 2 +
            2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (N - 2) 1
              (j.cast (by have := Nat.even_iff.mp heven; omega)) ^ 2)) := by
  intro heq
  let P : ℝ[X] := ∏ j : Fin ((N - 4) / 2),
    (1 + Polynomial.X ^ 2 +
      2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (N - 2) 1
        (j.cast (by have := Nat.even_iff.mp heven; omega)) ^ 2))
  let Qneg : ℝ[X] := (1 + Polynomial.X) * (1 - Polynomial.X) ^ 3 * P
  let Qpaper : ℝ[X] := (1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 * P
  have heq' : quadrinomialQ N ((N : ℝ) / ((N - 2 : ℕ) : ℝ)) = Qpaper := heq
  have hQneg : Qneg = quadrinomialQ N (-((N : ℝ) / ((N - 2 : ℕ) : ℝ))) :=
    (quadrinomialQ_neg_extremal_eq_prod_of_even (by omega) heven).symm
  have hdiff : Qpaper - Qneg = 4 * Polynomial.X * ((1 - Polynomial.X ^ 2) * P) := by
    dsimp only [Qpaper, Qneg]; ring
  have hP0 : P.coeff 0 = 1 := by
    dsimp only [P]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_prod]
  have hdiff_c1 : (Qpaper - Qneg).coeff 1 = 4 := by
    have h4 : (4 : ℝ[X]) = Polynomial.C 4 := (Polynomial.C_ofNat 4).symm
    rw [hdiff, h4, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.mul_coeff_zero, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.coeff_X_pow, ite_eq_right (by decide : (0 : ℕ) ≠ 2), hP0]
    norm_num
  have hq_c1 : ∀ κ : ℝ, (quadrinomialQ N κ).coeff 1 = κ := fun κ ↦ by
    rw [quadrinomialQ_def]
    have hc1 : (1 : ℝ[X]).coeff 1 = 0 := by rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    have hcX : (Polynomial.X : ℝ[X]).coeff 1 = 1 := by simp
    have hcN1 : (Polynomial.X ^ (N - 1) : ℝ[X]).coeff 1 = 0 := by
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    have hcN : (Polynomial.X ^ N : ℝ[X]).coeff 1 = 0 := by
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, hc1, hcX, hcN1, hcN]
    ring
  have hc_eq := congrArg (fun R : ℝ[X] ↦ R.coeff 1) heq'
  rw [hq_c1] at hc_eq
  have hc_diff : (Qpaper - Qneg).coeff 1 = Qpaper.coeff 1 - Qneg.coeff 1 :=
    Polynomial.coeff_sub _ _ 1
  rw [hdiff_c1, hQneg, hq_c1] at hc_diff
  have hN2pos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_sub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : 2 * ((N : ℝ) / ((N - 2 : ℕ) : ℝ)) = 4 := by linarith
  rw [hN_sub, mul_div_assoc', div_eq_iff (by linarith)] at h2
  linarith

/-- Concrete $N = 6$ counterexample to factorization (iii)'s `+2z\gamma_j` sign (`main.tex` line
87): $U_4'(x) = 8x(8x^2 - 3)$ has positive root $\nu_1 = \sqrt{3/8}$, $\gamma_1 = 1/4$, and
$(1 - z)(1 + z)^3(1 + z^2 + \frac{1}{2}z)$ has $[z^1] = \frac{5}{2} \ne \frac{3}{2} =
[z^1] q_{3/2}(z)$. -/
theorem quadrinomialQ_six_extremal_pos_ne_paper_plus_sign :
    let γ₁ : ℝ := 1 - 2 * chebyshevDerivPosRoot 4 1 ⟨0, by decide⟩ ^ 2
    γ₁ = 1 / 4 ∧
      quadrinomialQ 6 (3 / 2 : ℝ) =
        (1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 *
          (1 + Polynomial.X ^ 2 - 2 * Polynomial.X * C γ₁) ∧
      quadrinomialQ 6 (3 / 2 : ℝ) ≠
        (1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 *
          (1 + Polynomial.X ^ 2 + 2 * Polynomial.X * C γ₁) := by
  intro γ₁
  have hev6 : Even 6 := ⟨3, rfl⟩
  have hpos := quadrinomialQ_pos_extremal_eq_prod_of_even (N := 6) (by decide) hev6
  have hne := quadrinomialQ_even_extremal_pos_ne_paper_plus_sign (N := 6) (by decide) hev6
  have h32 : ((6 : ℕ) : ℝ) / ((6 - 2 : ℕ) : ℝ) = 3 / 2 := by norm_num
  have hprod_eq : ∏ j : Fin ((6 - 4) / 2),
        (1 + Polynomial.X ^ 2 -
          2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (6 - 2) 1
            (j.cast (by have := Nat.even_iff.mp hev6; omega)) ^ 2)) =
      1 + Polynomial.X ^ 2 - 2 * Polynomial.X * C γ₁ := by
    rw [Fin.prod_univ_one]; rfl
  have hprod_eq' : ∏ j : Fin ((6 - 4) / 2),
        (1 + Polynomial.X ^ 2 +
          2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (6 - 2) 1
            (j.cast (by have := Nat.even_iff.mp hev6; omega)) ^ 2)) =
      1 + Polynomial.X ^ 2 + 2 * Polynomial.X * C γ₁ := by
    rw [Fin.prod_univ_one]; rfl
  rw [h32, hprod_eq] at hpos
  rw [h32, hprod_eq'] at hne
  have hc := congrArg (fun R : ℝ[X] ↦ R.coeff 1) hpos
  have hql : (quadrinomialQ 6 (3 / 2 : ℝ)).coeff 1 = 3 / 2 := by
    rw [quadrinomialQ_def]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  have hqr : ((1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 *
      (1 + Polynomial.X ^ 2 - 2 * Polynomial.X * C γ₁)).coeff 1 = 2 - 2 * γ₁ := by
    have hcoeff_sum : ∀ A B : ℝ[X],
        (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 := fun A B ↦ by
      rw [Polynomial.coeff_mul]
      simp [Finset.Nat.sum_antidiagonal_succ]
    rw [hcoeff_sum]
    have ha : ((1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 : ℝ[X]) =
        1 + 2 * Polynomial.X - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4 := by ring
    have hb : (1 + Polynomial.X ^ 2 - 2 * Polynomial.X * C γ₁ : ℝ[X]) =
        1 + Polynomial.X ^ 2 - C (2 * γ₁) * Polynomial.X := by
      rw [C_mul, C_ofNat]; ring
    have ha0 : ((1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 : ℝ[X]).coeff 0 = 1 := by
      rw [ha]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    have ha1 : ((1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 : ℝ[X]).coeff 1 = 2 := by
      rw [ha]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    have hb0 : (1 + Polynomial.X ^ 2 - 2 * Polynomial.X * C γ₁ : ℝ[X]).coeff 0 = 1 := by
      rw [hb]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      norm_num
    have hb1 : (1 + Polynomial.X ^ 2 - 2 * Polynomial.X * C γ₁ : ℝ[X]).coeff 1 = -2 * γ₁ := by
      rw [hb]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      norm_num
    rw [ha0, ha1, hb0, hb1]
    ring
  rw [hql, hqr] at hc
  exact ⟨by linarith, hpos, hne⟩

/-- Extreme factorization **(iv)** of $q(z)$ for odd $N \ge 3$ and $\kappa = 1$:
$$q(z) = (1 - z)(1 + z)^2
  \prod_{j = 1}^{(N - 3) / 2} \big(1 + z^2 + 2z (1 - 2(\nu_j^{(0)})^2)\big),$$
where $\mu_j = \nu_j^{(0)}$ are the positive roots of $U_{N - 2}$. -/
theorem quadrinomialQ_one_eq_prod_of_odd {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    quadrinomialQ N 1 =
      (1 - Polynomial.X) * (1 + Polynomial.X) ^ 2 *
        ∏ j : Fin ((N - 3) / 2),
          (1 + Polynomial.X ^ 2 +
            2 * Polynomial.X * C (1 - 2 * chebyshevDerivPosRoot (N - 2) 0
              (j.cast (by have := Nat.odd_iff.mp hodd; omega)) ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hodd_m : Odd m := by obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
  have hfac : quadrinomialQ (m + 2) 1 = (1 + Polynomial.X) * (1 - Polynomial.X ^ (m + 1)) := by
    rw [quadrinomialQ_def, Polynomial.C_1, show m + 2 - 1 = m + 1 from rfl]; ring
  rw [hfac, one_sub_X_pow_succ_eq_prod m]
  simp only [hodd_m, ↓reduceIte]
  have hdiv : m / 2 = (m + 2 - 3) / 2 := by
    have := Nat.odd_iff.mp hodd
    omega
  have hp : ((1 + Polynomial.X) * ((1 - Polynomial.X) * (1 + Polynomial.X)) : ℝ[X]) =
      (1 - Polynomial.X) * (1 + Polynomial.X) ^ 2 := by ring
  rw [← mul_assoc, hp]
  refine congrArg (((1 - Polynomial.X : ℝ[X]) * (1 + Polynomial.X) ^ 2) * ·) ?_
  refine Fintype.prod_equiv (finCongr hdiv) _ _ fun j ↦ ?_
  have hcr : chebyshevDerivPosRoot (m + 2 - 2) 0
      ((finCongr hdiv j).cast (by have := Nat.odd_iff.mp hodd; omega)) =
      chebyshevDerivPosRoot m 0 j :=
    chebyshevDerivPosRoot_congr (rfl : m + 2 - 2 = m) rfl
  rw [hcr]
  ring

end

end Papers.arxiv_2602_19132
